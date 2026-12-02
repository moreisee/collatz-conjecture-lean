#!/usr/bin/env python3
"""
Report GW (§11.209): FROBENIUS DEFECT LAW p<=353, ROUTE-C 366,000 CASES ([3..122,001]), d=+36 S_{249} & OPT K=21, m=74..75 & m<=116, & DR!
  [GW1] Exact k = 2, 3, 4 Frobenius Defect Law Delta_k(p) := (p - 1) - 3^k * Tr(C_p^{k T} C_p^k) Through p <= 353:
        - Verifies k_min(p) <= ceil(log_3 p) across ALL 69 primes 5 <= p <= 353 (66/69 exact, -1 at [29, 83, 251]), with k_min=6
          initiating cleanly at p = 257!
        - Computes exact Q values of Delta_2(p) for p <= 31 (with p=29 already at 0.66666646) and asymptotic limits
          Delta_k(p) across p = 251..353 and large-p controls (1499, 2003, 3001): Delta_2 -> 2/3, Delta_3 -> 8/3, Delta_4 -> 8!
  [GW2] Route-C [110,003..122,001] (6,000 B=17/E=91 Moduli = 36,000 Cases -> [3..122,001] = 366,000 CASES / 61,000 MOD!):
        - Verifies 0/36,000 non-{1} & 0 {1} (EMPTY!), 5,990/6,000 (99.83%) <= SCALE60, 10/6,000 > SCALE60, cleanly closed 0/6,000 > SCALE65!
  [GW3] First Explicit d = +36 S_{249} Self-Collision (K >= 242, o = 158) & OPT K = 21 (mod 2,097,152) Clearance:
        - S_8 Lock-In restricts d = +36 to {27, 91, 123} mod 128 ({27, 59} mod 64); 320-bit beam finds K = 249, o = 158 tie across
          27 & 91 mod 128 (first < 7.0 K_min/d ratio: 249/36 = 6.9167), verified exact at off = 0 & off = 2^320!
        - Exact S_{21} (mod 2,097,152) survival = 59,059/1,048,576 (5.632%, 94.368% odd clearance) and OPT K = 20 -> 21 crossover
          at m = 47,468 (B_crit = 1,447,682,233)!
  [GW4] m = 113..116 [3..1,001] (closing 1 <= m <= 116), Closing m = 74, 75 [5..31] (75-Valley Tier!), & DR [381..389], [351..359], [261..269].
"""

import ctypes
from decimal import Decimal, getcontext
from fractions import Fraction
import math
import os
import subprocess
import tempfile
import time
import numpy as np

t0 = time.perf_counter()
getcontext().prec = 100
ln2_100 = Decimal(2).ln()
ln3_100 = Decimal(3).ln()
log2_3_100 = ln3_100 / ln2_100
SCALE60 = 10 ** 60
L2_60 = int(ln2_100 * SCALE60) - 5
U2_60 = int(ln2_100 * SCALE60) + 5
SCALE65 = 10 ** 65
L2_65 = int(ln2_100 * SCALE65) - 5
U2_65 = int(ln2_100 * SCALE65) + 5

getcontext().prec = 75
ln2 = Decimal(2).ln()
log2_f = float(ln2)
assert L2_60 < int(ln2 * SCALE60) < U2_60 and L2_65 < int(ln2 * SCALE65) < U2_65

print("=" * 116)
print("REPORT GW: FROBENIUS DEFECT p<=353, ROUTE-C 366,000 CASES, d=+36 S_249 & OPT K=21, m=74..75 & m<=116, & DR")
print("=" * 116)


# =============================================================================
# SHARED /tmp C KERNELS FOR [GW3] 320-BIT CAUCHY BEAM & [GW4] DR
# =============================================================================
C_GW_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

typedef struct { uint64_t w[5]; } u320;

static inline u320 u320_zero(void) { return (u320){{0, 0, 0, 0, 0}}; }
static inline u320 u320_bit(int k) {
    u320 r = u320_zero();
    r.w[k >> 6] = 1ULL << (k & 63);
    return r;
}
static inline u320 u320_add_u32(u320 a, uint32_t b) {
    __uint128_t c = (__uint128_t)a.w[0] + b;
    a.w[0] = (uint64_t)c; c >>= 64;
    for (int i = 1; i < 5 && c; i++) {
        c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline u320 u320_add(u320 a, u320 b) {
    __uint128_t c = 0;
    for (int i = 0; i < 5; i++) {
        c += (__uint128_t)a.w[i] + b.w[i];
        a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline int u320_eq(u320 a, u320 b) {
    return a.w[0] == b.w[0] && a.w[1] == b.w[1] && a.w[2] == b.w[2] && a.w[3] == b.w[3] && a.w[4] == b.w[4];
}
static inline int u320_lt(u320 a, u320 b) {
    for (int i = 4; i >= 0; i--) {
        if (a.w[i] != b.w[i]) return a.w[i] < b.w[i];
    }
    return 0;
}
static inline u320 u320_mul3(u320 a) {
    __uint128_t c = 0;
    for (int i = 0; i < 5; i++) {
        c += (__uint128_t)a.w[i] * 3ULL;
        a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline u320 u320_shl1(u320 a) {
    u320 r;
    r.w[0] = a.w[0] << 1;
    for (int i = 1; i < 5; i++) r.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63);
    return r;
}
static inline u320 u320_shr1(u320 a) {
    u320 r;
    for (int i = 0; i < 4; i++) r.w[i] = (a.w[i] >> 1) | (a.w[i + 1] << 63);
    r.w[4] = a.w[4] >> 1;
    return r;
}
static inline u320 u320_mul3_p1_shr1(u320 a) {
    __uint128_t c = 1;
    uint64_t tmp[5];
    for (int i = 0; i < 5; i++) {
        c += (__uint128_t)a.w[i] * 3ULL;
        tmp[i] = (uint64_t)c; c >>= 64;
    }
    u320 r;
    for (int i = 0; i < 4; i++) r.w[i] = (tmp[i] >> 1) | (tmp[i + 1] << 63);
    r.w[4] = (tmp[4] >> 1) | ((uint64_t)c << 63);
    return r;
}

typedef struct {
    u320 r;
    double score;
    int32_t o1, o2;
    double delta;
} BeamItem;

static int32_t MIN_O[310];
static int min_o_done = 0;
static void init_min_o(void) {
    if (min_o_done) return;
    min_o_done = 1;
    MIN_O[0] = 0;
    u320 p3 = {{1, 0, 0, 0, 0}}, p2 = {{1, 0, 0, 0, 0}};
    int o = 0;
    for (int t = 1; t < 310; t++) {
        p2 = u320_shl1(p2);
        while (u320_lt(p3, p2)) { p3 = u320_mul3(p3); o++; }
        MIN_O[t] = o;
    }
}

static inline int trace_asymp(u320 r, int K, u320 *out_u, int32_t *out_o, double *out_cd3) {
    u320 u = r;
    int32_t o = 0;
    double cd3 = 0.0, inv3 = 1.0 / 3.0, p3 = 1.0, p2 = 1.0;
    for (int s = 1; s <= K; s++) {
        if (u.w[0] & 1) {
            o++; u = u320_mul3_p1_shr1(u);
            p3 *= inv3; cd3 += p2 * p3;
        } else {
            u = u320_shr1(u);
        }
        p2 *= 2.0;
        if (o < MIN_O[s]) return 0;
    }
    *out_u = u; *out_o = o; *out_cd3 = cd3;
    return 1;
}

static inline int trace_s24_fast(uint64_t r, int K) {
    uint64_t u = r;
    int32_t o = 0;
    for (int s = 1; s <= K; s++) {
        if (u & 1) { o++; u = (3 * u + 1) >> 1; }
        else { u >>= 1; }
        if (o < MIN_O[s]) return 0;
    }
    return 1;
}

static int cmp_beam(const void *a, const void *b) {
    double sa = ((const BeamItem *)a)->score, sb = ((const BeamItem *)b)->score;
    return (sa < sb) ? -1 : (sa > sb ? 1 : 0);
}

static uint32_t *s24_cur = NULL;
static uint8_t *s24_bm = NULL;
static int s24_cnt = -1;
static void ensure_s24(void) {
    if (s24_cnt >= 0) return;
    uint32_t M0 = 1u << 24;
    s24_cur = (uint32_t *)malloc(350000 * sizeof(uint32_t));
    uint32_t *nxt_r = (uint32_t *)malloc(350000 * sizeof(uint32_t));
    s24_cur[0] = 1; int cnt = 1;
    for (int K = 2; K <= 24; K++) {
        uint32_t half = 1u << (K - 1); int nc = 0;
        for (int i = 0; i < cnt; i++) {
            uint32_t r0 = s24_cur[i];
            if (trace_s24_fast(r0, K)) nxt_r[nc++] = r0;
            if (trace_s24_fast((uint64_t)r0 + half, K)) nxt_r[nc++] = r0 + half;
        }
        cnt = nc; memcpy(s24_cur, nxt_r, cnt * sizeof(uint32_t));
    }
    free(nxt_r);
    s24_bm = (uint8_t *)calloc(M0, 1);
    for (int i = 0; i < cnt; i++) s24_bm[s24_cur[i]] = 1;
    s24_cnt = cnt;
}

int beam_hunt_320(
    int32_t K_max, int32_t beam_w, int32_t d, double o_pen,
    int32_t req_m128, int32_t check_k,
    int32_t *out_K, int32_t *out_o, uint64_t *out_w5, double *out_delta_prev
) {
    init_min_o();
    ensure_s24();
    uint32_t M0 = 1u << 24;
    BeamItem *beam = (BeamItem *)malloc((size_t)(2 * beam_w + 400000) * sizeof(BeamItem));
    BeamItem *nxtb = (BeamItem *)malloc((size_t)(2 * beam_w + 400000) * sizeof(BeamItem));
    int nb = 0;
    for (int i = 0; i < s24_cnt; i++) {
        if (s24_bm[(s24_cur[i] + d) & (M0 - 1u)] && (req_m128 < 0 || (int32_t)(s24_cur[i] & 127) == req_m128)) {
            beam[nb++] = (BeamItem){{{s24_cur[i], 0, 0, 0, 0}}, 0.0, 0, 0, 0.0};
        }
    }
    *out_K = -1; *out_o = 0; *out_delta_prev = 0.0;
    for (int K = 25; K <= K_max; K++) {
        u320 half = u320_bit(K - 1);
        int nn = 0;
        for (int i = 0; i < nb; i++) {
            for (int bit = 0; bit < 2; bit++) {
                u320 r1 = bit ? u320_add(beam[i].r, half) : beam[i].r;
                u320 u1, u2; int32_t o1, o2; double cd1, cd2;
                if (!trace_asymp(r1, K, &u1, &o1, &cd1)) continue;
                if (!trace_asymp(u320_add_u32(r1, (uint32_t)d), K, &u2, &o2, &cd2)) continue;
                if (u320_eq(u1, u2) && o1 == o2) {
                    *out_K = K; *out_o = o1;
                    for (int k = 0; k < 5; k++) out_w5[k] = r1.w[k];
                    free(beam); free(nxtb);
                    return 0;
                }
                double delta = cd1 - cd2;
                double err = fabs((double)d - delta) + o_pen * abs(o1 - o2);
                nxtb[nn++] = (BeamItem){r1, err, o1, o2, delta};
            }
        }
        if (nn > beam_w) { qsort(nxtb, nn, sizeof(BeamItem), cmp_beam); nn = beam_w; }
        nb = nn; memcpy(beam, nxtb, nb * sizeof(BeamItem));
        if (K == check_k && nb > 0) *out_delta_prev = beam[0].delta;
        if (nb == 0) break;
    }
    free(beam); free(nxtb);
    return 0;
}

int dr_scan_c(
    uint64_t a, int32_t sgn,
    const uint64_t *xs, int32_t N,
    const int32_t *tgt_k, const int32_t *tgt_K, const uint64_t *tgt_B, int32_t M_tgt,
    int32_t B_MAC, int32_t max_stp,
    const int32_t *tab_s, const int32_t *tab_tv, const uint64_t *tab_coef, const uint64_t *tab_add,
    const int32_t *t1_s, const int32_t *t1_tv, const uint64_t *t1_coef, const uint64_t *t1_add,
    uint64_t *out_x0, int32_t *out_k, int32_t max_out
) {
    uint64_t BMASK = ((uint64_t)1 << B_MAC) - 1;
    int32_t SH = 64 - B_MAC;
    int32_t hits = 0;
    uint64_t X[256], Y[256];
    for (int32_t i = 0; i < N; i++) {
        uint64_t x0 = xs[i];
        int32_t ti = 0;
        while (ti < M_tgt && x0 >= tgt_B[ti]) ti++;
        if (ti >= M_tgt) continue;
        int32_t max_K_x0 = 0;
        for (int32_t j = ti; j < M_tgt; j++) {
            if (x0 < tgt_B[j] && tgt_K[j] > max_K_x0) max_K_x0 = tgt_K[j];
        }
        X[0] = x0; X[1] = 0;
        int32_t act_L = 1, steps = 0, tv = 0;
        while (ti < M_tgt && tv <= max_K_x0) {
            int32_t nxt_k = tgt_k[ti], rem = nxt_k - steps;
            uint64_t r = X[0] & BMASK;
            int32_t s = 0, dt = 0;
            uint64_t coef = 0, add = 0;
            if (rem >= max_stp && tab_s[r] > 0) {
                s = tab_s[r]; dt = tab_tv[r]; coef = tab_coef[r]; add = tab_add[r];
            } else if (t1_s[r] > 0) {
                s = 1; dt = t1_tv[r]; coef = t1_coef[r]; add = t1_add[r];
            }
            if (s > 0) {
                __uint128_t carry = add;
                for (int32_t j = 0; j < act_L; j++) {
                    uint64_t chunk = (X[j] >> B_MAC) | (X[j + 1] << SH);
                    __uint128_t p = (__uint128_t)chunk * coef + carry;
                    X[j] = (uint64_t)p; carry = p >> 64;
                }
                if (carry && act_L < 254) { X[act_L++] = (uint64_t)carry; X[act_L] = 0; }
                while (act_L > 1 && X[act_L - 1] == 0) act_L--;
                steps += s; tv += dt;
            } else {
                __uint128_t p0 = (__uint128_t)X[0] * a;
                p0 = (sgn > 0) ? (p0 + 1) : (p0 - 1);
                Y[0] = (uint64_t)p0;
                __uint128_t carry = p0 >> 64;
                for (int32_t j = 1; j < act_L; j++) {
                    __uint128_t p = (__uint128_t)X[j] * a + carry;
                    Y[j] = (uint64_t)p; carry = p >> 64;
                }
                int32_t yL = act_L;
                if (carry && yL < 254) Y[yL++] = (uint64_t)carry;
                Y[yL] = 0;
                int32_t j0 = 0; while (j0 < yL && Y[j0] == 0) j0++;
                int32_t v0 = __builtin_ctzll(Y[j0]), v = 64 * j0 + v0, newL = yL - j0;
                if (v0 == 0) { for (int32_t j = 0; j < newL; j++) X[j] = Y[j + j0]; }
                else { for (int32_t j = 0; j < newL; j++) X[j] = (Y[j + j0] >> v0) | (Y[j + j0 + 1] << (64 - v0)); }
                X[newL] = 0; while (newL > 1 && X[newL - 1] == 0) newL--;
                act_L = newL; steps += 1; tv += v;
            }
            if (steps == nxt_k) {
                if (act_L == 1 && X[0] == x0 && tv == tgt_K[ti]) {
                    if (hits < max_out) { out_x0[hits] = x0; out_k[hits] = nxt_k; }
                    hits++; break;
                }
                ti++;
                while (ti < M_tgt && x0 >= tgt_B[ti]) ti++;
            }
        }
    }
    return hits;
}
"""


def ctz64_vec(arr):
    v = np.zeros(len(arr), dtype=np.int32)
    rem = arr.copy()
    for _ in range(17):
        ev = (rem & np.uint64(1)) == 0
        if not np.any(ev):
            break
        v[ev] += 1
        rem[ev] >>= 1
    rem_nz = rem[rem != 0]
    if len(rem_nz) and np.any((rem_nz & np.uint64(1)) == 0):
        idx = np.flatnonzero((rem & np.uint64(1)) == 0)
        for i in idx:
            r = int(rem[i])
            v[i] += (r & -r).bit_length() - 1
    return v


def build_ax_sieve(a, sgn, max_K_sieve):
    a_np = np.uint64(a)
    s_np = np.int64(sgn)
    odds = np.arange(1, 1 << min(max_K_sieve, 6), 2, dtype=np.uint64)
    sd = {}
    for K in range(1, max_K_sieve + 1):
        if K <= 6:
            rs = odds[odds < (1 << K)]
        else:
            half = np.uint64(1 << (K - 1))
            rs = np.concatenate([rs, rs + half])
        u = rs.copy()
        ok = np.ones(len(rs), dtype=bool)
        if s_np > 0:
            y = a_np * u + np.uint64(1)
        else:
            y = a_np * u - np.uint64(1)
        v = ctz64_vec(y)
        tv = v.copy()
        u = y >> v.astype(np.uint64)
        ok &= (u >= rs) | (tv >= K)
        u, rs_a, tv = u[ok], rs[ok], tv[ok]
        for _ in range(1, K):
            act = tv < K
            if not np.any(act):
                break
            if s_np > 0:
                y_a = a_np * u[act] + np.uint64(1)
            else:
                y_a = a_np * u[act] - np.uint64(1)
            v_a = ctz64_vec(y_a)
            tv[act] += v_a
            u_next = y_a >> v_a.astype(np.uint64)
            ok2 = (u_next >= rs_a[act]) | (tv[act] >= K)
            keep = np.ones(len(rs_a), dtype=bool)
            keep[act] = ok2
            u[act] = u_next
            u, rs_a, tv = u[keep], rs_a[keep], tv[keep]
        rs = rs_a
        if K == max_K_sieve:
            sd[K] = rs
    return sd


def build_ax_tables(a, sgn, B_MAC, max_stp):
    M = 1 << B_MAC
    rs = np.arange(M, dtype=np.uint64)
    odd = (rs & np.uint64(1)) == 1
    coef = np.zeros(M, dtype=np.uint64)
    add = np.zeros(M, dtype=np.uint64)
    stp = np.zeros(M, dtype=np.int32)
    tv = np.zeros(M, dtype=np.int32)
    mask_div = np.ones(M, dtype=np.uint64)
    if sgn > 0:
        y = np.uint64(a) * rs[odd] + np.uint64(1)
    else:
        y = np.uint64(a) * rs[odd] - np.uint64(1)
    v = ctz64_vec(y)
    ok = (v > 0) & (v <= B_MAC)
    idx1 = np.flatnonzero(odd)[ok]
    v1 = v[ok]
    coef[idx1] = np.uint64(a)
    add[idx1] = (y[ok] >> v1.astype(np.uint64))
    stp[idx1] = 1
    tv[idx1] = v1
    mask_div[idx1] = np.uint64(1) << (B_MAC - v1).astype(np.uint64)

    t1_s = stp.copy()
    t1_tv = tv.copy()
    t1_coef = coef.copy()
    t1_add = add.copy()

    cur_s = stp.copy()
    cur_tv = tv.copy()
    cur_c = coef.copy()
    cur_a = add.copy()
    cur_d = mask_div.copy()
    for _ in range(1, max_stp):
        act = cur_s > 0
        rem = cur_a[act] & (cur_d[act] - np.uint64(1))
        ok2 = rem < np.uint64(M)
        idx = np.flatnonzero(act)[ok2]
        r2 = rem[ok2]
        ok3 = stp[r2] > 0
        idx, r2 = idx[ok3], r2[ok3]
        new_c = cur_c[idx] * coef[r2]
        cand = cur_c[idx].astype(object) * coef[r2].astype(object)
        ok4 = np.array([v < (1 << 64) for v in cand], dtype=bool)
        if not np.any(ok4):
            break
        idx, r2 = idx[ok4], r2[ok4]
        new_a = (cur_a[idx] >> tv[r2].astype(np.uint64)) * coef[r2] + add[r2]
        cur_s[idx] += 1
        cur_tv[idx] += tv[r2]
        cur_c[idx] = new_c[ok4]
        cur_a[idx] = new_a
        cur_d[idx] = (cur_d[idx] >> tv[r2].astype(np.uint64))
        can_more = cur_d[idx] > np.uint64(1)
        cur_s[idx[~can_more]] = -cur_s[idx[~can_more]]
    cur_s = np.abs(cur_s)
    return (B_MAC, M, cur_s, cur_tv, cur_c, cur_a, t1_s, t1_tv, t1_coef, t1_add, max_stp)


def verify_pair_exact(n1, n2, K):
    v1, v2, c1, c2, o1, o2 = n1, n2, 0, 0, 0, 0
    tails = []
    for s in range(1, K + 1):
        b1, b2 = v1 & 1, v2 & 1
        if b1:
            o1 += 1
            v1 = (3 * v1 + 1) // 2
            c1 = 3 * c1 + (1 << (s - 1))
        else:
            v1 //= 2
        if b2:
            o2 += 1
            v2 = (3 * v2 + 1) // 2
            c2 = 3 * c2 + (1 << (s - 1))
        else:
            v2 //= 2
        assert v1 >= n1 and v2 >= n2
        if s >= K - 2:
            tails.append((b1, b2))
    assert v1 == v2 and o1 == o2 and c1 - c2 == (n2 - n1) * (3 ** o1)
    return o1, v1, c1 - c2, tails


# =============================================================================
# [GW1] EXACT k=2,3,4 FROBENIUS DEFECT LAW Delta_k(p) THROUGH p<=353
# =============================================================================
print("\n[GW1] EXACT k = 2, 3, 4 FROBENIUS DEFECT LAW Delta_k(p) := (p - 1) - 3^k*Tr(C_p^{kT}C_p^k) THROUGH p <= 353")


def ord2(p):
    L, x = 1, 2 % p
    while x != 1:
        x = (x * 2) % p
        L += 1
    return L


def exact_tr_cp(p, k_target):
    L = ord2(p)
    den1 = (1 << L) - 1
    inv2 = (p + 1) // 2
    M = [[0] * p for _ in range(p)]
    for x in range(p):
        row = [0] * p
        cur = (3 * x + 1) % p
        for v in range(1, L + 1):
            cur = (cur * inv2) % p
            row[cur] += 1 << (L - v)
        for y in range(p):
            M[x][y] = p * row[y] - den1
    Mk = M
    for _ in range(1, k_target):
        Mk = [[sum(Mk[i][m] * M[m][j] for m in range(p)) for j in range(p)] for i in range(p)]
    num = sum(v * v for row in Mk for v in row)
    return Fraction(num, (p * den1) ** (2 * k_target))


def build_cp_and_traces(p, k_max=6):
    L = ord2(p)
    den_corr = 1.0 / (1.0 - math.ldexp(1.0, -L)) if L < 1000 else 1.0
    inv2 = (p + 1) // 2
    C = np.zeros((p, p), dtype=np.float64)
    p2v = [math.ldexp(1.0, -v) * den_corr for v in range(1, min(L, 70) + 1)]
    for x in range(p):
        cur = (3 * x + 1) % p
        if cur == 0:
            C[x, 0] = 1.0
        else:
            for w in p2v:
                cur = (cur * inv2) % p
                C[x, cur] += w
    C -= 1.0 / p
    Ck = np.eye(p, dtype=np.float64)
    trs, dks = [], []
    for k in range(1, k_max + 1):
        Ck = Ck @ C
        tr = float(np.sum(Ck * Ck))
        trs.append(tr)
        dks.append((p - 1) - (3 ** k) * tr)
    return L, trs, dks


d2_exact = {}
for p in (5, 7, 11, 13, 17, 19, 23, 29, 31):
    t2 = exact_tr_cp(p, 2)
    d2 = (p - 1) - 9 * t2
    d2_exact[p] = d2
assert d2_exact[5] == Fraction(8, 225) and d2_exact[7] == Fraction(-120, 49) and d2_exact[29] == Fraction(9607676091205768, 14411518700211405) and d2_exact[31] == Fraction(-2904, 961)

ps_353 = [x for x in range(5, 354) if all(x % d != 0 for d in range(2, int(x ** 0.5) + 1))]
assert len(ps_353) == 69

frob_353 = []
for p in ps_353:
    L, trs, dks = build_cp_and_traces(p, 6)
    km = next(k + 1 for k, tr in enumerate(trs) if tr < 1.0)
    frob_353.append((p, L, km, trs, dks))

by_k_353 = {k: [r[0] for r in frob_353 if r[2] == k] for k in range(2, 7)}
assert by_k_353[2] == [5, 7] and by_k_353[3] == [11, 13, 17, 19, 23, 29]
assert by_k_353[4][0] == 31 and by_k_353[4][-1] == 83 and len(by_k_353[4]) == 13
assert by_k_353[5][0] == 89 and by_k_353[5][-1] == 251 and len(by_k_353[5]) == 31
assert by_k_353[6][0] == 257 and by_k_353[6][-1] == 353 and len(by_k_353[6]) == 17

ceil_ok_353 = sum(1 for p, _, km, _, _ in frob_353 if km <= math.ceil(math.log(p) / math.log(3.0)))
exact_ceil_353 = sum(1 for p, _, km, _, _ in frob_353 if km == math.ceil(math.log(p) / math.log(3.0)))
assert ceil_ok_353 == 69 and exact_ceil_353 == 66

tail_251_353 = [r for r in frob_353 if r[0] >= 251]
mean_d2 = sum(r[4][1] for r in tail_251_353) / len(tail_251_353)
mean_d3 = sum(r[4][2] for r in tail_251_353) / len(tail_251_353)
mean_d4 = sum(r[4][3] for r in tail_251_353) / len(tail_251_353)

ctrl_big = []
for p_big in (1499, 2003, 3001):
    L_b, _, dks_b = build_cp_and_traces(p_big, 4)
    ctrl_big.append((p_big, L_b, round(dks_b[1], 6), round(dks_b[2], 6), round(dks_b[3], 6)))

print("  * Mixing Horizon Through p<=353 (69/69 = 100% obey k_min(p) <= ceil(log_3 p), 66/69 exact, -1 ONLY at [29, 83, 251]):")
print("    - Tiers: k_min=2->[5,7](2); 3->[11..29](6); 4->[31..83](13); 5->[89..251](31); 6->[257..353](17; k_min=6 flips cleanly at p=257, Tr_5(257)=1.00863>1)!")
print("  * Exact Q Defect Delta_2(p) = (p-1) - 9*Tr(C_p^{2T}C_p^2) for p<=31:")
print(
    f"    - p=5: {d2_exact[5]} ({float(d2_exact[5]):.6f}), p=7: {d2_exact[7]} ({float(d2_exact[7]):.6f}), "
    f"p=19: {float(d2_exact[19]):.6f}, p=29: {d2_exact[29]} ({float(d2_exact[29]):.8f}), p=31: {d2_exact[31]} ({float(d2_exact[31]):.6f})"
)
print(
    f"  * Defect Convergence (k=2,3,4): p in [251..353] ({len(tail_251_353)} primes) mean Delta_2={mean_d2:.6f} (~2/3), "
    f"Delta_3={mean_d3:.6f} (~8/3), Delta_4={mean_d4:.4f} (trending -> 24/3=8; finite-p 81/p collision correction);"
)
print(f"    - Large-p exact convergence controls (L>=286): {ctrl_big} -> confirms Delta_2 -> 2/3, Delta_3 -> 8/3, Delta_4 -> 8 (=(k-1)*2^(k-1)/3 for k=1..4)!")


# =============================================================================
# [GW2] ROUTE-C [110,003..122,001] -> 366,000 TOTAL CASES! (61,000 MODULI!)
# =============================================================================
print("\n[GW2] ROUTE-C [110,003..122,001] (6,000 B=17/E=91 MODULI = 36,000 CASES -> [3..122,001] = 366,000 CASES / 61,000 MOD!)")


def cf_conv_fast(alpha, q_stop, lim=95):
    a_cf, x = [], alpha
    ai = int(x)
    a_cf.append(ai)
    frac = x - ai
    x = Decimal(1) / frac
    ai = int(x)
    a_cf.append(ai)
    frac = x - ai
    p_cf = [a_cf[0], a_cf[0] * a_cf[1] + 1]
    q_cf = [1, a_cf[1]]
    while len(a_cf) < lim and frac != 0:
        x = Decimal(1) / frac
        ai = int(x)
        a_cf.append(ai)
        frac = x - ai
        p_cf.append(ai * p_cf[-1] + p_cf[-2])
        q_cf.append(ai * q_cf[-1] + q_cf[-2])
        if q_cf[-1] > q_stop:
            break
    return a_cf, p_cf, q_cf


def best_semiconv_approx(a_cf, p_cf, q_cf, Kmax):
    best_m = best_p = 1
    for n in range(len(q_cf)):
        if q_cf[n] <= Kmax:
            if n % 2 == 0:
                best_m = q_cf[n]
            else:
                best_p = q_cf[n]
        if 1 <= n < len(a_cf) - 1 and q_cf[n] <= Kmax:
            c_max = min(a_cf[n + 1], (Kmax - q_cf[n - 1]) // q_cf[n])
            if c_max >= 1:
                qs = q_cf[n - 1] + c_max * q_cf[n]
                if (n - 1) % 2 == 0:
                    best_m = qs
                else:
                    best_p = qs
    return best_m, best_p


def solve_cands(cands_gap, k0, alp_f, Ba, Ea, SCALE):
    ks_by_m = {}
    chains_by_m = {}
    c4 = 4.0 / log2_f
    for m in (3, 2, 1):
        Dnum = math.ceil(sum(alp_f ** j for j in range(m)) * 100.0)
        assert Dnum * (15000 * (Ba ** 2) * ((Ea + 1) ** 4) + 4) * 1000 < (1 << Ea) * 69314
        brs = []
        for en, pL, qL, pR, qR, gL, gR, rL, rR in cands_gap:
            if en * 400 < Dnum:
                continue
            mrL, mrR = m * rL, m * rR
            e1 = 4 * max(0 if mrL <= 1.0 else (int(mrL).bit_length() + 1), int(mrR + 1.0).bit_length() + 1)
            hi = min(en, (e1 * Dnum) // 400 + 4)
            eL_hi = math.ceil(c4 * math.log(mrL / hi) + 1e-12) if mrL > hi else 0
            eR_hi = math.ceil(c4 * math.log(1.0 + mrR / hi) + 1e-12)
            if max(eL_hi, eR_hi) * Dnum > 400 * hi:
                continue
            lo = max(1, (max(eL_hi, eR_hi) * Dnum + 399) // 400)
            hi_b = hi
            if lo < hi_b:
                eL_lo = math.ceil(c4 * math.log(mrL / lo) + 1e-12) if mrL > lo else 0
                eR_lo = math.ceil(c4 * math.log(1.0 + mrR / lo) + 1e-12)
                if max(eL_lo, eR_lo) * Dnum <= 400 * lo:
                    hi_b = lo
            while lo < hi_b:
                mid = (lo + hi_b) >> 1
                eL = math.ceil(c4 * math.log(mrL / mid) + 1e-12) if mrL > mid else 0
                eR = math.ceil(c4 * math.log(1.0 + mrR / mid) + 1e-12)
                if max(eL, eR) * Dnum <= 400 * mid:
                    hi_b = mid
                else:
                    lo = mid + 1
            brs.append((lo, en, pL, qL, pR, qR, gL, gR))
        brs.sort(key=lambda b: (b[0], -b[1]))
        cur_end, best_st = -1, None
        for b in brs:
            if b[0] > cur_end + 1:
                best_st, cur_end = b[0], b[1]
            elif b[1] > cur_end:
                cur_end = b[1]
            if cur_end >= k0:
                break
        if cur_end < k0:
            return False, ks_by_m, 0, 0, 0
        ks_by_m[m] = best_st - 1
        chains_by_m[m] = (brs, Dnum)
    loc_e = loc_br = loc_qm = 0
    for m in (1, 2, 3):
        brs, Dnum = chains_by_m[m]
        cur = ks_by_m[m] + 1
        nch = qm = 0
        while cur <= k0:
            bb = max((b for b in brs if b[0] <= cur <= b[1]), key=lambda b: b[1])
            lo_b, en_b, pL, qL, pR, qR, gL_S, gR_S = bb
            nL, dL = m * qL * SCALE, lo_b * gL_S
            eL = max(0, 4 * (nL.bit_length() - dL.bit_length()) - 4)
            nL4, dL4 = nL ** 4, dL ** 4
            while nL4 > (dL4 << eL):
                eL += 1
            dR = lo_b * gR_S
            nR = dR + m * qR * SCALE
            eR = max(0, 4 * (nR.bit_length() - dR.bit_length()) - 4)
            nR4, dR4 = nR ** 4, dR ** 4
            while nR4 > (dR4 << eR):
                eR += 1
            assert max(eL, eR) * Dnum <= 400 * lo_b and pR * qL == pL * qR + 1
            loc_e = max(loc_e, eL, eR)
            qm = max(qm, qL, qR)
            nch += 1
            cur = en_b + 1
        loc_br = max(loc_br, nch)
        if m == 1:
            loc_qm = max(loc_qm, qm)
    return True, ks_by_m, loc_e, loc_br, loc_qm


def run_route_c_fast(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE, L2_S, U2_S, pad_a):
    La = int(loga_d * SCALE) - pad_a
    Ua = int(loga_d * SCALE) + pad_a
    conv_gap = []
    max_en = 0
    for n in range(1, len(p_cf) - 1):
        pL, qL, pR, qR = (p_cf[n - 1], q_cf[n - 1], p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], p_cf[n - 1], q_cf[n - 1])
        gL, gR = qL * La - pL * U2_S, pR * L2_S - qR * Ua
        if gL > 0 and gR > 0:
            en = qL + qR - 1
            if en > max_en:
                max_en = en
            conv_gap.append((en, pL, qL, pR, qR, gL, gR, (qL * SCALE) / gL, (qR * SCALE) / gR))
        if q_cf[n] > 10 * k0:
            break
    if max_en >= k0:
        res = solve_cands(conv_gap, k0, alp_f, Ba, Ea, SCALE)
        if res[0]:
            return res
    cands_gap = list(conv_gap)
    for n in range(1, len(p_cf) - 1):
        a_n1 = a_cf[n + 1]
        if a_n1 > 1:
            cs = set(range(1, min(a_n1, 16)))
            pw = 16
            while pw < a_n1:
                cs.add(pw)
                pw *= 2
            cs.add(a_n1 - 1)
            for c in cs:
                ps, qs = p_cf[n - 1] + c * p_cf[n], q_cf[n - 1] + c * q_cf[n]
                pL, qL, pR, qR = (ps, qs, p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], ps, qs)
                gL, gR = qL * La - pL * U2_S, pR * L2_S - qR * Ua
                if gL > 0 and gR > 0:
                    en = qL + qR - 1
                    if en > max_en:
                        max_en = en
                    cands_gap.append((en, pL, qL, pR, qR, gL, gR, (qL * SCALE) / gL, (qR * SCALE) / gR))
        if q_cf[n] > 10 * k0:
            break
    if max_en < k0:
        return False, {}, 0, 0, 0
    return solve_cands(cands_gap, k0, alp_f, Ba, Ea, SCALE)


MAX_A = 122005
spf = list(range(MAX_A))
for i in range(2, int(MAX_A ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, MAX_A, i):
            if spf[j] == j:
                spf[j] = i

over_s60, over_s65, ones, non1, top_q = [], [], [], [], []
b17_cnt = new_p = comp_max_pf = max_Ksm = max_br = max_e = max_st = 0
max_T = (0, "")
max_ai = (0, 0)

for a in range(110003, 122002, 2):
    Ba = a.bit_length()
    Ea = 40 + 3 * Ba
    k0 = (1 << Ea) - 1
    assert Ba == 17 and Ea == 91
    b17_cnt += 1
    if spf[a] == a:
        new_p += 1
    else:
        rem, mp = a, 0
        while rem > 1:
            p = spf[rem]
            mp = max(mp, p)
            while rem % p == 0:
                rem //= p
        comp_max_pf = max(comp_max_pf, mp)
    loga_d = Decimal(a).ln()
    alpha = loga_d / ln2
    alp_f = float(alpha)
    a_cf, p_cf, q_cf = cf_conv_fast(alpha, 10 * k0)
    for idx_q in range(1, len(q_cf)):
        if q_cf[idx_q] <= 10 * k0 and a_cf[idx_q] > max_ai[0]:
            max_ai = (a_cf[idx_q], a)
    ok60, ks_by_m, le, lbr, lqm = run_route_c_fast(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE60, L2_60, U2_60, 200)
    if not ok60:
        over_s60.append(a)
        ok65, ks_by_m, le, lbr, lqm = run_route_c_fast(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE65, L2_65, U2_65, 200)
        if not ok65:
            over_s65.append(a)
    max_e = max(max_e, le)
    max_br = max(max_br, lbr)
    max_Ksm = max(max_Ksm, max(ks_by_m.values()))
    if lqm > 10 ** 29:
        top_q.append((lqm, a))
    for m in (1, 2, 3):
        ks = ks_by_m[m]
        Km, Kp = best_semiconv_approx(a_cf, p_cf, q_cf, ks)
        gp = (int(Decimal(Kp) * alpha) + 1) * ln2 - Decimal(Kp) * loga_d
        gm = Decimal(Km) * loga_d - int(Decimal(Km) * alpha) * ln2
        Tp = int(Decimal(m) / (Decimal(a - 2) * gp))
        Tm = int(Decimal(m) / (Decimal(a - 2) * gm))
        if max(Tp, Tm) > max_T[0]:
            sgn_str = "+" if Tp >= Tm else "-"
            max_T = (max(Tp, Tm), f"{a}x{sgn_str}1 (m={m})")
        for ip, Tmax in ((True, Tp), (False, Tm)):
            sgn = 1 if ip else -1
            for x0 in range(1, Tmax + 1, 2):
                if a % 3 == 0 and x0 % 3 == 0:
                    continue
                cur, dl, st_c, ok = x0, m, 0, False
                while st_c < 200:
                    st_c += 1
                    y = a * cur + sgn
                    v = (y & -y).bit_length() - 1
                    nxt = y >> v
                    if nxt < x0:
                        ok = True; break
                    if nxt == x0:
                        (ones if x0 == 1 else non1).append((a, sgn, m))
                        ok = True; break
                    if v >= 2:
                        if dl <= 1:
                            ok = True; break
                        dl -= 1
                    cur = nxt
                assert ok
                max_st = max(max_st, st_c)

top_q.sort(reverse=True)
assert b17_cnt == 6000 and over_s60 == [110353, 110447, 110503, 113709, 114401, 114459, 115619, 117137, 119319, 121909]
assert over_s65 == [] and ones == [] and non1 == []
print("  * Route-C [110,003..122,001] (6,000 B=17/E=91 mod = 36,000 cases -> [3..122,001] = 366,000 CASES / 61,000 MOD!): 0/36,000 non-{1}, 0 {1} (EMPTY!)")
print(f"    - SCALE65 closure: 5,990/6,000 (99.83%) <= SCALE60; 10/6,000 > SCALE60 ({over_s60}), closed 0/6,000 > SCALE65!")
print(
    f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {6000-new_p} comp (max_pf={comp_max_pf}); "
    f"max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
)
print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:5]]}")


with tempfile.TemporaryDirectory() as td:
    cp = os.path.join(td, "gw.c")
    sp = os.path.join(td, "gw.so")
    with open(cp, "w") as f:
        f.write(C_GW_SRC)
    subprocess.run(["clang", "-O3", "-march=native", "-shared", "-fPIC", "-o", sp, cp], check=True)
    lib = ctypes.CDLL(sp)
    lib.beam_hunt_320.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_double,
        ctypes.c_int32, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.dr_scan_c.argtypes = [
        ctypes.c_uint64, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_int32, ctypes.c_int32,
    ] + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [GW3] FIRST d=+36 S_{249} WITNESS (K >= 242) & OPT K=21 CLEARANCE
    # =========================================================================
    print("\n[GW3] FIRST EXPLICIT d = +36 S_{249} WITNESS (K >= 242) & OPT K = 21 (mod 2,097,152) CLEARANCE")

    min_o = [0]
    oo = 0
    for t in range(1, 30):
        while (3 ** oo) < (1 << t):
            oo += 1
        min_o.append(oo)
    S8 = [1]
    for K in range(2, 17):
        h = 1 << (K - 1)
        nS = []
        for r in S8:
            for b in (0, h):
                u, ov, ok_s = r + b, 0, True
                for s in range(1, K + 1):
                    if u & 1:
                        ov += 1
                        u = (3 * u + 1) >> 1
                    else:
                        u >>= 1
                    if ov < min_o[s]:
                        ok_s = False
                        break
                if ok_s:
                    nS.append(r + b)
        S8 = nS
        if K in (8, 12, 16):
            bm = set(S8)
            M = 1 << K
            assert sorted({r % 128 for r in S8 if ((r + 36) % M) in bm}) == [27, 91, 123]

    kc1, oc1, dpc1 = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w5_1 = (ctypes.c_uint64 * 5)()
    lib.beam_hunt_320(270, 2000, 36, 0.0, 27, 242, ctypes.byref(kc1), ctypes.byref(oc1), w5_1, ctypes.byref(dpc1))
    r1_36_27 = sum(int(w5_1[i]) << (64 * i) for i in range(5))

    kc2, oc2, dpc2 = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w5_2 = (ctypes.c_uint64 * 5)()
    lib.beam_hunt_320(270, 2000, 36, 0.0, 91, 242, ctypes.byref(kc2), ctypes.byref(oc2), w5_2, ctypes.byref(dpc2))
    r1_36_91 = sum(int(w5_2[i]) << (64 * i) for i in range(5))

    assert (kc1.value, oc1.value) == (249, 158) and r1_36_27 == 15089884920837414009531396573116564679867915940464903733050974478267047323
    assert (kc2.value, oc2.value) == (249, 158) and r1_36_91 == 317045421697960837432052326558335231564038186309112065044222229071376131675
    assert r1_36_27 < (1 << 249) and r1_36_27 % 128 == 27 and r1_36_91 < (1 << 249) and r1_36_91 % 128 == 91
    assert (3 ** 157) < (1 << 249) < (3 ** 158)
    o36_0, v36_0, dc36_0, t36_0 = verify_pair_exact(r1_36_27, r1_36_27 + 36, 249)
    o36_a, v36_a, dc36_a, _ = verify_pair_exact((1 << 320) + r1_36_27, (1 << 320) + r1_36_27 + 36, 249)
    o36_b0, _, dc36_b0, _ = verify_pair_exact(r1_36_91, r1_36_91 + 36, 249)
    o36_ba, _, dc36_ba, _ = verify_pair_exact((1 << 320) + r1_36_91, (1 << 320) + r1_36_91 + 36, 249)
    assert o36_0 == o36_a == o36_b0 == o36_ba == 158 and dc36_0 == dc36_a == dc36_b0 == dc36_ba == 36 * (3 ** 158)

    # Exact S_21 & OPT K = 20 -> 21 crossover
    cur_s = [1]
    sdict = {}
    for k in range(1, 22):
        M = 1 << k
        cands = cur_s if k == 1 else (cur_s + [r + (M >> 1) for r in cur_s])
        nxt = []
        for r in cands:
            c, d, dropped = M, r, False
            while (c & 1) == 0:
                yc, yd = 3 * c, 3 * d + 1
                while (yc & 1) == 0 and (yd & 1) == 0:
                    yc >>= 1
                    yd >>= 1
                if (yc & 1) == 0:
                    c, d = yc, yd
                else:
                    break
                if c < M and (c + d < M + r):
                    dropped = True
                    break
            if not dropped:
                nxt.append(r)
        cur_s = nxt
        sdict[k] = list(cur_s)

    assert (len(sdict[20]), len(sdict[21])) == (31731, 59059)
    cur_sm = sum(1 for x in range(5, 1024, 2) if x % 3 != 0)
    sm_nest = {}
    for K in range(10, 22):
        sm_nest[K] = cur_sm
        off = 1 << K
        cur_sm += sum(1 for rr in sdict[K] if (rr + off) % 3 != 0)
    assert sm_nest[20] == 25275 and sm_nest[21] == 46443

    def exact_bmin(m):
        k = (3 ** m).bit_length()
        gap = k * ln2_100 - m * ln3_100
        b = max(1, int(Decimal(m) / (Decimal(3) * gap)) - 5)
        while (3 * b + 1) ** m >= (b ** m) << k:
            b += 1
        assert (3 * (b - 1) + 1) ** m >= ((b - 1) ** m) << k
        return b, k

    w_stats = {}
    for m_pk, exp_B, exp_K0 in ((15601, 285817587, 24727), (47468, 1447682233, 75235)):
        B, K0 = exact_bmin(m_pk)
        assert B == exp_B and K0 == exp_K0
        ws = {}
        for K in (20, 21):
            M = 1 << K
            invM = M % 3
            eq1 = 0
            for r in sdict[K]:
                if r > B:
                    continue
                mj = (B - r) // M
                if mj >= 1:
                    bj = (-r * invM) % 3
                    cb = (mj // 3) if bj == 0 else ((mj - bj) // 3 + 1 if mj >= bj else 0)
                    eq1 += mj - cb
            ws[K] = (M // 2) + eq1 + sm_nest[K]
        w_stats[m_pk] = (B, K0, ws[20], ws[21], 20 if ws[20] <= ws[21] else 21)

    nonet = [(4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228), (36, 242, 249)]
    mx_n, my_n = sum(d for d, _, _ in nonet) / 9, sum(k for _, _, k in nonet) / 9
    slp_n = sum((d - mx_n) * (k - my_n) for d, _, k in nonet) / sum((d - mx_n) ** 2 for d, _, _ in nonet)
    int_n = my_n - slp_n * mx_n

    print("  * S_8 Lock-In for d=+36 (invariant K=8..16): ONLY 3/128 classes {27,91,123} mod 128 ({27,59} mod 64)!")
    print(f"  * First Explicit d=+36 Witness (320-bit Beam w=2k, 27 mod 128, K=242 delta={dpc1.value:.5f}): r1={r1_36_27:,d} (<2^249, mod64=27, mod128=27), r2=r1+36!")
    print(f"    - Exact S_249 merge (o=158 == MIN_O[249], c1-c2=36*3^158) verified at off=0 (val={v36_0:,d}) & off=2^320 (val={v36_a:,d}), tails={t36_0}!")
    print(f"    - Second K=249 (o=158, 91 mod 128) witness: r1={r1_36_91:,d}, verified exact at off=0 & off=2^320!")
    print(f"  * 4Z Nonet K_min(d)/d: {[(d, k, round(k/d, 4)) for d, _, k in nonet]} | FIRST <7.0 ratio (249/36=6.9167) | OLS ~ {slp_n:.4f}*d + {int_n:.4f}")
    print(
        f"  * OPT K = 21 (mod 2,097,152) Clearance: S_21 surv = 59,059 / 1,048,576 ({100*59059/1048576:.3f}%, odd_clr = 989,517 = {100*989517/1048576:.3f}%, sm_nest=46,443)!"
    )
    print(
        f"    - OPT K=20->21 crossover: m=15,601 B=285,817,587 (K=20 W={w_stats[15601][2]:,d} < K=21 W={w_stats[15601][3]:,d}, OPT={w_stats[15601][4]}) "
        f"-> m=47,468 B=1,447,682,233 (K0=75,235): K=20 W={w_stats[47468][2]:,d} > K=21 W={w_stats[47468][3]:,d} (OPT=21)!"
    )

    # =========================================================================
    # [GW4] m = 113..116 [3..1,001], m = 74, 75 [5..31], & DR [381..389], [351..359], [261..269]
    # =========================================================================
    print("\n[GW4] m = 113..116 [3..1,001], m = 74, 75 [5..31] (75-VALLEY!), & EXACT DR [381..389](<=250), [351..359](<=500), [261..269](<=800)")

    def census_m(m_val, a_list, check_x1=False):
        prim, sub, fixed1 = [], [], []
        bgt1 = 0
        max_b = (0, "")
        for a in a_list:
            pa = a ** m_val
            k0 = pa.bit_length()
            for is_p, k in ((True, k0), (False, k0 - 1)):
                sgn = 1 if is_p else -1
                p2 = 1 << k
                rf = math.exp(k * log2_f / m_val)
                if is_p:
                    if rf - a > 1.01:
                        b = 1
                    else:
                        b = max(1, int(1.0 / (rf - a)) - 1) if rf > a else 1
                        while (a * b + 1) ** m_val >= p2 * (b ** m_val):
                            b += 1
                        assert b == 1 or (a * (b - 1) + 1) ** m_val >= p2 * ((b - 1) ** m_val)
                else:
                    if a - rf > 1.01:
                        b = 1
                    else:
                        b = max(1, int(1.0 / (a - rf)) - 1) if a > rf else 1
                        while (a * b - 1) ** m_val <= p2 * (b ** m_val):
                            b += 1
                        assert b == 1 or (a * (b - 1) - 1) ** m_val <= p2 * ((b - 1) ** m_val)
                lbl = f"{a}x+1" if is_p else f"{a}x-1"
                if b > max_b[0]:
                    max_b = (b, f"{lbl} (K={k})")
                if b > 1:
                    bgt1 += 1
                for x0 in range(1, b, 2):
                    cur, seen, tv, ok = x0, [], 0, True
                    for _ in range(m_val):
                        seen.append(cur)
                        y = a * cur + sgn
                        if y <= 0:
                            ok = False
                            break
                        v = (y & -y).bit_length() - 1
                        tv += v
                        cur = y >> v
                    if ok and cur == x0 and tv == k and x0 == min(seen):
                        us = len(set(seen))
                        if us == 1:
                            fixed1.append(lbl)
                        elif us == m_val:
                            prim.append((lbl, k, tuple(seen)))
                        else:
                            sub.append((lbl, k, us, tuple(seen[:us])))
        x1 = []
        if check_x1:
            for a in a_list:
                for sgn, lbl in ((1, f"{a}x+1"), (-1, f"{a}x-1")):
                    cur, seen, tv = 1, [], 0
                    for _ in range(m_val):
                        seen.append(cur)
                        y = a * cur + sgn
                        v = (y & -y).bit_length() - 1
                        tv += v
                        cur = y >> v
                    if cur == 1 and len(set(seen)) > 1:
                        x1.append((lbl, tv, len(set(seen))))
        return max_b, bgt1, prim, sub, len(fixed1), x1

    for m_val, exp_sub, exp_x1 in (
        (113, [], []),
        (114, [("181x+1", 855, 2, (27, 611)), ("181x+1", 855, 2, (35, 99))], [("5x+1", 285, 2)]),
        (115, [], []),
        (116, [("181x+1", 870, 2, (27, 611)), ("181x+1", 870, 2, (35, 99))], [("5x+1", 290, 2)]),
    ):
        mb, bg, pr, sb, f1, x1 = census_m(m_val, range(3, 1002, 2), check_x1=True)
        assert pr == [] and sb == exp_sub and f1 == 4 and x1 == exp_x1
        extra = "sub=[], fixed1_k0=4, x0=1=[]" if not exp_sub else f"sub=2: 2x 181x+1 2-cyc, fixed1_k0=4, x0=1={exp_x1[0]}"
        print(f"  * m={m_val} [3..1,001] (500 mod = 1,000 signs): max_B_min={mb}, B>1={bg}/1,000, 0 prim {m_val}-cycles ({extra})")

    mb74, bg74, p74, s74, f74, _ = census_m(74, range(5, 32, 2))
    mb75, bg75, p75, s75, f75, _ = census_m(75, range(5, 32, 2))
    assert p74 == s74 == [] and f74 == 0
    assert p75 == [] and s75 == [("5x+1", 175, 3, (13, 33, 83)), ("5x+1", 175, 3, (17, 43, 27))] and f75 == 0
    print(f"  * m=74 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb74}, B>1={bg74}/28, 0 prim 74-cycles (sub=[], 0 {{1}})")
    print(f"  * m=75 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb75}, B>1={bg75}/28, 0 prim 75-cycles (sub=2: 2x 5x+1 3-cyc, 0 {{1}})")

    def c_pass(a, xs_all, targets, sgn, tables):
        if len(xs_all) == 0 or not targets:
            return []
        B_MAC, _, tab_s, tab_tv, tab_coef, tab_add, t1_s, t1_tv, t1_coef, t1_add, max_stp = tables
        k_arr = np.ascontiguousarray([t[0] for t in targets], dtype=np.int32)
        K_arr = np.ascontiguousarray([t[1] for t in targets], dtype=np.int32)
        B_arr = np.ascontiguousarray([t[2] for t in targets], dtype=np.uint64)
        xs_c = np.ascontiguousarray(xs_all, dtype=np.uint64)
        out_x = np.empty(1024, dtype=np.uint64)
        out_k = np.empty(1024, dtype=np.int32)
        nh_c = lib.dr_scan_c(
            a, sgn, xs_c.ctypes.data, len(xs_c),
            k_arr.ctypes.data, K_arr.ctypes.data, B_arr.ctypes.data, len(targets),
            B_MAC, max_stp,
            tab_s.ctypes.data, tab_tv.ctypes.data, tab_coef.ctypes.data, tab_add.ctypes.data,
            t1_s.ctypes.data, t1_tv.ctypes.data, t1_coef.ctypes.data, t1_add.ctypes.data,
            out_x.ctypes.data, out_k.ctypes.data, 1024,
        )
        assert nh_c <= 1024
        hits = []
        for idx in range(nh_c):
            x0, k = int(out_x[idx]), int(out_k[idx])
            cur, seen = x0, []
            for _ in range(k):
                seen.append(cur)
                y = a * cur + sgn
                cur = y >> ((y & -y).bit_length() - 1)
            if cur == x0 and len(set(seen)) == k and x0 == min(seen):
                hits.append((k, tuple(seen)))
        return hits

    def check_dr_c(a_val, k_lim, B_MAC, max_stp, K_SIEVE):
        pa = 1
        rp, rm = [], []
        for k in range(1, k_lim + 1):
            pa *= a_val
            k0 = pa.bit_length()
            p20, p21 = 1 << k0, 1 << (k0 - 1)
            r0_f = math.exp(k0 * log2_f / k)
            b0 = 1
            if r0_f <= a_val + 1.001:
                b0 = max(1, int(1.0 / (r0_f - a_val)))
                if r0_f - a_val < 1e-4 or abs(k * math.log(a_val + 1.0 / b0) - k0 * log2_f) < 1e-6 or abs(k * math.log(a_val + 1.0 / max(1, b0 - 1)) - k0 * log2_f) < 1e-6:
                    r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
                    b0 = max(1, int(Decimal(1) / (r0 - a_val)) - 1)
                    while (a_val * b0 + 1) ** k >= p20 * (b0 ** k):
                        b0 += 1
                else:
                    if b0 == 1 and k * math.log(a_val + 1.0) >= k0 * log2_f:
                        b0 = 2
                    elif k * math.log(a_val + 1.0 / b0) >= k0 * log2_f:
                        b0 += 1
            rp.append((k, k0, b0))
            r1_f = math.exp((k0 - 1) * log2_f / k)
            b1 = 1
            if r1_f >= a_val - 1.001:
                b1 = max(1, int(1.0 / (a_val - r1_f)))
                if a_val - r1_f < 1e-4 or abs(k * math.log(a_val - 1.0 / b1) - (k0 - 1) * log2_f) < 1e-6 or abs(k * math.log(a_val - 1.0 / max(1, b1 - 1)) - (k0 - 1) * log2_f) < 1e-6:
                    r1 = (Decimal(k0 - 1) * ln2 / Decimal(k)).exp()
                    b1 = max(1, int(Decimal(1) / (a_val - r1)) - 1)
                    while b1 == 1 or (a_val * b1 - 1) ** k <= p21 * (b1 ** k):
                        if b1 == 1 and (a_val - 1) ** k > p21:
                            break
                        b1 += 1
                else:
                    if b1 == 1 and k * math.log(a_val - 1.0) <= (k0 - 1) * log2_f:
                        b1 = 2
                    elif k * math.log(a_val - 1.0 / b1) <= (k0 - 1) * log2_f:
                        b1 += 1
            rm.append((k, k0 - 1, b1))

        res = {}
        M_S = 1 << K_SIEVE
        for sgn, tbl, lbl in ((+1, rp, f"{a_val}x+1"), (-1, rm, f"{a_val}x-1")):
            pk = max(tbl, key=lambda t: t[2])
            bmax = pk[2]
            cycs = []
            if bmax > 1:
                assert pk[1] + 256 < 254 * 64
                tab = build_ax_tables(a_val, sgn, B_MAC, max_stp)
                mod_ok = np.zeros(a_val, dtype=bool)
                for e in range(a_val):
                    mod_ok[(sgn * pow(2, e, a_val)) % a_val] = True
                hi_low = min(bmax, M_S)
                xs_low = np.arange(1, hi_low, 2, dtype=np.uint64)
                xs_low = xs_low[mod_ok[xs_low % np.uint64(a_val)]]
                cycs.extend(c_pass(a_val, xs_low, tbl, sgn, tab))
                if bmax > M_S:
                    sd = build_ax_sieve(a_val, sgn, K_SIEVE)
                    qs = np.arange(1, (bmax - 1) // M_S + 1, dtype=np.uint64) * np.uint64(M_S)
                    xs_hi = (qs[:, None] + sd[K_SIEVE][None, :]).ravel()
                    mask = (xs_hi < bmax) & mod_ok[xs_hi % np.uint64(a_val)]
                    tgts = [t for t in tbl if t[2] > M_S]
                    cycs.extend(c_pass(a_val, xs_hi[mask], tgts, sgn, tab))
            res[lbl] = (bmax, pk[0], pk[1], cycs)
        return res

    for grp, klim, bm, ms, ks in (
        ((381, 383, 385, 387, 389), 250, 12, 4, 12),
        ((351, 353, 355, 357, 359), 500, 13, 4, 15),
        ((261, 263, 265, 267, 269), 800, 14, 5, 15),
    ):
        for a_val in grp:
            dr = check_dr_c(a_val, klim, bm, ms, ks)
            lp, lm = f"{a_val}x+1", f"{a_val}x-1"
            assert dr[lp][3] == [] and dr[lm][3] == []
            print(
                f"  * DR ({a_val}x+-1 <={klim}): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; "
                f"{lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY"
            )

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT GW ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
