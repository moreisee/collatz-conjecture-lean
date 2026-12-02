#!/usr/bin/env python3
"""
Report GV (§11.208): FROBENIUS LAW 5<=p<=251, ROUTE-C 330,000 CASES ([3..110,001]), K<=300 LADDER & d=+32 S_{228}, m=72..73 & m<=112, & DR!
  [GV1] Exact Universal k = 1 Trace Identity & 3^k * Tr(C_p^{k T} C_p^k) / (p - 1) Across ALL 52 Primes 5 <= p <= 251:
        - Proves & verifies exact Q identity Tr(C_p^T C_p) == ((p - 1) / 3) * (2^L + 1) / (2^L - 1) (52/52 exact Q, float err <= 2.842e-14),
          explaining the (2/3)*(2^L-2)/(2^L-1) gap vs (p/3)*R - 1 from the 3x+1 == 0 absorbing row having ||row||_2^2 = 1.
        - Measures c_k(p) := 3^k * Tr(C_p^{k T} C_p^k) / (p - 1) for k = 1..6 across 5 <= p <= 251: confirms 52/52 (100%)
          satisfy k_min(p) <= ceil(log_3 p) (49/52 exact, 3 boundary drops at p = 29, 83, 251) and c_k(p) -> 1 cleanly!
  [GV2] Route-C [100,003..110,001] (5,000 B=17/E=91 Moduli = 30,000 Cases -> [3..110,001] = 330,000 CASES / 55,000 MOD!):
        - Verifies 0/30,000 non-{1} & 0 {1} (EMPTY!), 4,996/5,000 (99.92%) <= SCALE60, 4/5,000 > SCALE60
          ([102187, 107379, 108005, 109417]), cleanly closed 0/5,000 > SCALE65!
  [GV3] Analytic 4Z Crossing Ladder (K = 2..300, d = 4..44) & First Explicit d = +32 S_{228} Self-Collision (K >= 216, o >= 137):
        - Extends crossing ladder to K = 300 ({4..44}), S_8 Lock-In {31,63,71,79,95,123,127} mod 128, and captures explicit
          d = +32 S_{228} (o = 145, MIN_O[228] = 144) witnesses verified exact at off = 0 & off = 2^300!
  [GV4] m = 109..112 [3..1,001] (closing 1 <= m <= 112), Closing m = 72, 73 [5..31], & DR [371..379](<=250), [341..349](<=500), [251..259](<=800).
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
print("REPORT GV: FROBENIUS LAW 5<=p<=251, ROUTE-C 330,000 CASES, K<=300 LADDER & d=+32 S_228, m=72..73 & m<=112, & DR")
print("=" * 116)


# =============================================================================
# SHARED /tmp C KERNELS FOR [GV3] 320-BIT CAUCHY BEAM & [GV4] DR
# =============================================================================
C_GV_SRC = r"""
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
# [GV1] EXACT k=1 FROBENIUS IDENTITY & c_k(p) LAW ACROSS ALL 52 PRIMES 5<=p<=251
# =============================================================================
print("\n[GV1] EXACT UNIVERSAL k = 1 TRACE IDENTITY & c_k(p) := 3^k*Tr(C_p^{kT}C_p^k)/(p-1) ACROSS ALL 52 PRIMES 5 <= p <= 251")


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


# Exact Q Lean cross-checks (p=5,7,11) & transition boundaries for p<=31
assert exact_tr_cp(5, 2) == Fraction(892, 2025)
assert exact_tr_cp(7, 2) == Fraction(46, 49)
assert exact_tr_cp(11, 4) == Fraction(78083320586765726, 937785744311804091)
for p_chk, k_prev, k_cur in ((7, 1, 2), (11, 2, 3), (29, 2, 3), (31, 3, 4)):
    assert exact_tr_cp(p_chk, k_prev) >= 1 and exact_tr_cp(p_chk, k_cur) < 1

ps_251 = [x for x in range(5, 252) if all(x % d != 0 for d in range(2, int(x ** 0.5) + 1))]
assert len(ps_251) == 52

max_err_true = 0.0
max_err_row_sum = 0.0
frob_rows = []
c_by_k = {k: [] for k in range(1, 7)}

for p in ps_251:
    L = ord2(p)
    den1 = (1 << L) - 1
    den1_f = float(den1)
    inv2 = (p + 1) // 2
    C = np.zeros((p, p), dtype=np.float64)
    sum_row_sq = 0
    for x in range(p):
        row_d = {}
        cur = (3 * x + 1) % p
        for v in range(1, L + 1):
            cur = (cur * inv2) % p
            w = 1 << (L - v)
            row_d[cur] = row_d.get(cur, 0) + w
            C[x, cur] += w / den1_f
        sum_row_sq += sum(w * w for w in row_d.values())
    # Exact Q k=1 verification across ALL 52/52 primes (3x+1==0 adds +1 to Tr(P^T P), canceled by -1 centering!)
    tr1_exact = Fraction(sum_row_sq, den1 * den1) - 1
    id_true = Fraction((p - 1) * ((1 << L) + 1), 3 * den1)
    assert tr1_exact == id_true
    if p <= 31:
        assert exact_tr_cp(p, 1) == id_true

    C -= (1.0 / p)
    max_err_row_sum = max(max_err_row_sum, float(np.max(np.abs(C.sum(axis=0)))), float(np.max(np.abs(C.sum(axis=1)))))
    Ck = np.eye(p, dtype=np.float64)
    km = None
    ck_row = []
    for k in range(1, 7):
        Ck = Ck @ C
        tr = float(np.sum(Ck * Ck))
        ck = (3 ** k) * tr / (p - 1)
        ck_row.append(ck)
        c_by_k[k].append((p, L, tr, ck))
        if k == 1:
            max_err_true = max(max_err_true, abs(tr - float(id_true)))
        if km is None and tr < 1.0:
            km = k
    frob_rows.append((p, L, km, ck_row))

assert max_err_true < 1e-13 and max_err_row_sum < 1e-13
by_k = {k: [r[0] for r in frob_rows if r[2] == k] for k in (2, 3, 4, 5)}
assert by_k[2] == [5, 7] and by_k[3] == [11, 13, 17, 19, 23, 29]
assert by_k[4][0] == 31 and by_k[4][-1] == 83 and len(by_k[4]) == 13
assert by_k[5][0] == 89 and by_k[5][-1] == 251 and len(by_k[5]) == 31
ceil_ok = sum(1 for p, _, km, _ in frob_rows if km <= math.ceil(math.log(p) / math.log(3.0)))
exact_ceil = sum(1 for p, _, km, _ in frob_rows if km == math.ceil(math.log(p) / math.log(3.0)))
diff_primes = [(p, L, km, math.ceil(math.log(p) / math.log(3.0)),
                round([t for pp, _, t, _ in c_by_k[km] if pp == p][0], 6))
               for (p, L, km, _) in frob_rows if km != math.ceil(math.log(p) / math.log(3.0))]
assert ceil_ok == 52 and exact_ceil == 49 and [x[0] for x in diff_primes] == [29, 83, 251]

l2s = [math.log2(r[0]) for r in frob_rows]
kms = [r[2] for r in frob_rows]
ml, mk = sum(l2s) / 52, sum(kms) / 52
slope_k = sum((x - ml) * (y - mk) for x, y in zip(l2s, kms)) / sum((x - ml) ** 2 for x in l2s)
int_k = mk - slope_k * ml

c251 = [c_by_k[k][-1][3] for k in range(1, 7)]
c2_slope_p251 = (1.0 - c251[1]) * 251
c3_slope_p251 = (1.0 - c251[2]) * 251
print("  * Exact Q k=1 Identity (52/52 exact Q, float err <= %.3e, doubly-stoch err <= %.3e):" % (max_err_true, max_err_row_sum))
print("    - Tr(C_p^T C_p) == ((p - 1) / 3) * (2^L + 1) / (2^L - 1) EXACTLY across ALL 52 primes 5 <= p <= 251 (c_1(p) = (2^L+1)/(2^L-1) -> 1)!")
print("    - Absorbing row 3x+1==0 mod p has Tr_row = 1 (vs R/3), so Tr(P_p^T P_p) = ((p-1)/3)*R + 1; centering -1 cancels +1 (delta vs (p/3)*R-1 is (2/3)*(2^L-2)/(2^L-1))!")
print(f"  * Universal Mixing Law (52/52 = 100%): k_min(p) <= ceil(log_3 p) across ALL 52 primes 5 <= p <= 251 ({exact_ceil}/52 exact, -1 at {diff_primes})!")
print(f"    - Tiers: k_min=2->[5,7](2); k_min=3->[11..29](6); k_min=4->[31..83](13); k_min=5->[89..251](31) | OLS k_min ~ {slope_k:.4f}*log_2 p + {int_k:.4f}")
print(
    f"  * Asymptotic c_k(p) := 3^k*Tr(C_p^{{kT}}C_p^k)/(p-1) -> 1: at p=251 c_1..c_6={[round(v, 6) for v in c251]} "
    f"((1-c_2)*p={c2_slope_p251:.4f}->2/3, (1-c_3)*p={c3_slope_p251:.4f}->8/3; p=251 k=5 trace={c_by_k[5][-1][2]:.6f}<1)!"
)


# =============================================================================
# [GV2] ROUTE-C [100,003..110,001] -> 330,000 TOTAL CASES! (55,000 MODULI!)
# =============================================================================
print("\n[GV2] ROUTE-C [100,003..110,001] (5,000 B=17/E=91 MODULI = 30,000 CASES -> [3..110,001] = 330,000 CASES / 55,000 MOD!)")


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


MAX_A = 110005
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

for a in range(100003, 110002, 2):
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
assert b17_cnt == 5000 and over_s60 == [102187, 107379, 108005, 109417] and over_s65 == [] and ones == [] and non1 == []
print("  * Route-C [100,003..110,001] (5,000 B=17/E=91 mod = 30,000 cases -> [3..110,001] = 330,000 CASES / 55,000 MOD!): 0/30,000 non-{1}, 0 {1} (EMPTY!)")
print(f"    - SCALE65 closure: 4,996/5,000 (99.92%) <= SCALE60; 4/5,000 > SCALE60 ({over_s60}), closed 0/5,000 > SCALE65!")
print(
    f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {5000-new_p} comp (max_pf={comp_max_pf}); "
    f"max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
)
print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:5]]}")


with tempfile.TemporaryDirectory() as td:
    cp = os.path.join(td, "gv.c")
    sp = os.path.join(td, "gv.so")
    with open(cp, "w") as f:
        f.write(C_GV_SRC)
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
    # [GV3] ANALYTIC 4Z CROSSING LADDER (K=2..300) & FIRST d=+32 S_{228} WITNESS
    # =========================================================================
    print("\n[GV3] ANALYTIC 4Z CROSSING LADDER (K = 2..300) & FIRST EXPLICIT d = +32 S_{228} WITNESS (K >= 216, o >= 137)")

    min_o = [0]
    oo = 0
    for t in range(1, 305):
        while (3 ** oo) < (1 << t):
            oo += 1
        min_o.append(oo)
    p3 = [1]
    for _ in range(305):
        p3.append(p3[-1] * 3)
    p2 = [1 << k for k in range(305)]

    crossings = {}
    next_m = 4
    bnd300 = None
    for K in range(2, 301):
        best_r = 0.0
        best_o = 0
        for o_val in range(min_o[K], K + 1):
            num = 0
            cur_o1 = 0
            for t in range(1, K + 1):
                req = min_o[t]
                r2 = o_val - (K - t)
                if r2 > req:
                    req = r2
                if cur_o1 < req:
                    num = num * 3 + (p2[t - 1] - p2[cur_o1])
                    cur_o1 += 1
            ratio = num / p3[o_val]
            if ratio > best_r:
                best_r, best_o = ratio, o_val
        while best_r >= next_m:
            crossings[next_m] = (K, round(best_r, 5), best_o)
            next_m += 4
        if K == 300:
            bnd300 = (K, round(best_r, 5), best_o)

    assert crossings == {
        4: (32, 4.16448, 21), 8: (58, 8.05672, 37), 12: (85, 12.14698, 54), 16: (110, 16.05234, 70),
        20: (137, 20.11358, 87), 24: (163, 24.02623, 104), 28: (189, 28.08721, 120),
        32: (216, 32.11073, 137), 36: (242, 36.00666, 154), 40: (268, 40.05112, 170), 44: (294, 44.01397, 186),
    } and bnd300 == (300, 44.856, 190)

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
            assert sorted({r % 128 for r in S8 if ((r + 32) % M) in bm}) == [31, 63, 71, 79, 95, 123, 127]

    kc1, oc1, dpc1 = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w5_1 = (ctypes.c_uint64 * 5)()
    lib.beam_hunt_320(250, 2000, 32, 0.0, -1, 216, ctypes.byref(kc1), ctypes.byref(oc1), w5_1, ctypes.byref(dpc1))
    r1_32a = sum(int(w5_1[i]) << (64 * i) for i in range(5))

    kc2, oc2, dpc2 = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w5_2 = (ctypes.c_uint64 * 5)()
    lib.beam_hunt_320(250, 2000, 32, 0.0, 95, 216, ctypes.byref(kc2), ctypes.byref(oc2), w5_2, ctypes.byref(dpc2))
    r1_32b = sum(int(w5_2[i]) << (64 * i) for i in range(5))

    assert (kc1.value, oc1.value) == (228, 145) and r1_32a == 268110310415666258168556724542129648129563185180404946408800980900831
    assert (kc2.value, oc2.value) == (228, 145) and r1_32b == 429325917349158626081482268444590433059790617718766386974817449745375
    assert r1_32a < (1 << 228) and r1_32a % 128 == 95 and r1_32a % 64 == 31 and (3 ** 143) < (1 << 228) < (3 ** 144) < (3 ** 145)
    o32_0, v32_0, dc32_0, t32_0 = verify_pair_exact(r1_32a, r1_32a + 32, 228)
    o32_a, v32_a, dc32_a, t32_a = verify_pair_exact((1 << 300) + r1_32a, (1 << 300) + r1_32a + 32, 228)
    o32_b0, v32_b0, dc32_b0, _ = verify_pair_exact(r1_32b, r1_32b + 32, 228)
    o32_ba, v32_ba, dc32_ba, _ = verify_pair_exact((1 << 300) + r1_32b, (1 << 300) + r1_32b + 32, 228)
    assert o32_0 == o32_a == o32_b0 == o32_ba == 145 and dc32_0 == dc32_a == dc32_b0 == dc32_ba == 32 * (3 ** 145)

    octet = [(4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228)]
    mx_o, my_o = sum(d for d, _, _ in octet) / 8, sum(k for _, _, k in octet) / 8
    slp_o = sum((d - mx_o) * (k - my_o) for d, _, k in octet) / sum((d - mx_o) ** 2 for d, _, _ in octet)
    int_o = my_o - slp_o * mx_o

    print(f"  * Analytic 4Z Crossing Ladder (K=2..300): {crossings}; K=300 bound={bnd300}")
    print("    - Unconditional theorems: d>=32 impossible <=215, d>=36 impossible <=241, d>=40 impossible <=267, d>=44 impossible <=293, d>=48 impossible <=300!")
    print("  * S_8 Lock-In for d=+32 (invariant K=8..16): ONLY 7/128 classes {31,63,71,79,95,123,127} mod 128 ({7,15,31,59,63} mod 64)!")
    print(f"  * First Explicit d=+32 Witness (320-bit Beam w=2k, 95 mod 128, K=216 delta={dpc1.value:.5f}): r1={r1_32a:,d} (<2^228, mod64=31, mod128=95), r2=r1+32!")
    print(f"    - Exact S_228 merge (o=145, MIN_O[228]=144, c1-c2=32*3^145) verified at off=0 (val={v32_0:,d}) & off=2^300 (val={v32_a:,d}), tails={t32_0}!")
    print(f"    - Second K=228 (o=145, 95 mod 128) witness: r1={r1_32b:,d}, verified exact at off=0 & off=2^300!")
    print(f"  * 4Z Octet K_min(d)/d: {[(d, k, round(k/d, 4)) for d, _, k in octet]} | OLS K_min(d) ~ {slp_o:.4f}*d + {int_o:.4f}")

    # =========================================================================
    # [GV4] m = 109..112 [3..1,001], m = 72, 73 [5..31], & DR [371..379], [341..349], [251..259]
    # =========================================================================
    print("\n[GV4] m = 109..112 [3..1,001], m = 72, 73 [5..31] (CLOSED!), & EXACT DR [371..379](<=250), [341..349](<=500), [251..259](<=800)")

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
        (109, [], []),
        (110, [("181x+1", 825, 2, (27, 611)), ("181x+1", 825, 2, (35, 99))], [("5x+1", 275, 2)]),
        (111, [], []),
        (112, [("181x+1", 840, 2, (27, 611)), ("181x+1", 840, 2, (35, 99))], [("5x+1", 280, 2)]),
    ):
        mb, bg, pr, sb, f1, x1 = census_m(m_val, range(3, 1002, 2), check_x1=True)
        assert pr == [] and sb == exp_sub and f1 == 4 and x1 == exp_x1
        extra = "sub=[], fixed1_k0=4, x0=1=[]" if not exp_sub else f"sub=2: 2x 181x+1 2-cyc, fixed1_k0=4, x0=1={exp_x1[0]}"
        print(f"  * m={m_val} [3..1,001] (500 mod = 1,000 signs): max_B_min={mb}, B>1={bg}/1,000, 0 prim {m_val}-cycles ({extra})")

    mb72, bg72, p72, s72, f72, _ = census_m(72, range(5, 32, 2))
    mb73, bg73, p73, s73, f73, _ = census_m(73, range(5, 32, 2))
    assert p72 == [] and s72 == [("5x+1", 168, 3, (13, 33, 83)), ("5x+1", 168, 3, (17, 43, 27))] and f72 == 0
    assert p73 == s73 == [] and f73 == 0
    print(f"  * m=72 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb72}, B>1={bg72}/28, 0 prim 72-cycles (sub=2: 2x 5x+1 3-cyc, 0 {{1}})")
    print(f"  * m=73 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb73}, B>1={bg73}/28, 0 prim 73-cycles (sub=[], 0 {{1}})")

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
        ((371, 373, 375, 377, 379), 250, 12, 4, 12),
        ((341, 343, 345, 347, 349), 500, 13, 4, 15),
        ((251, 253, 255, 257, 259), 800, 14, 5, 15),
    ):
        for a_val in grp:
            dr = check_dr_c(a_val, klim, bm, ms, ks)
            lp, lm = f"{a_val}x+1", f"{a_val}x-1"
            exp_p = [(1, (1,))] if a_val == 255 else []
            exp_m = [(1, (1,))] if a_val == 257 else []
            assert dr[lp][3] == exp_p and dr[lm][3] == exp_m
            sp_st = "{1} ONLY" if exp_p else "EMPTY"
            sm_st = "{1} ONLY" if exp_m else "EMPTY"
            print(
                f"  * DR ({a_val}x+-1 <={klim}): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) {sp_st}; "
                f"{lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) {sm_st}"
            )

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT GV ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
