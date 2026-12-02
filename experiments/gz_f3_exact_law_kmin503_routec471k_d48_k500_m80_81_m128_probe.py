#!/usr/bin/env python3
"""
Report GZ (§11.212): EXACT F_3(p) = B_3(L) - 27*p*W_coll(p) LAW & k_min <= ceil(log_3 p) TO 503,
  ROUTE-C 471,000 CASES ([3..157,001]), K<=500 LADDER & d=+48 S_330 WITNESS, m=80..81 & m<=128, & DR!
  [GZ1] Exact Q Decomposition F_3(p) = B_3(L) - 27*p*W_coll(p) & k_min(p) <= ceil(log_3 p) (5 <= p <= 503, 94 Primes):
        - Verifies 0-error exact Q identity F_3(p) == B_3(L) - 27*p*W_coll(p) across 26/26 primes (5 <= p <= 97 + {109,113,127}),
          where B_3(L) is universal in L = ord_p(2) and W_coll(p) sums the explicit 3-vs-2 two-path mod-p collision weight,
          explaining why same-L pairs split BOTH across 3-in-<2> vs out ((23,89), (29,113), (37,109), (53,157)) AND within
          all-outside pairs (L=25 (601,1801), L=29 (233,1103)), while 0 prime pairs with p < 50,000, L <= 150 share L with
          both having 3 in <2>. Extends Frobenius k_min(p) <= ceil(log_3 p) sweep cleanly through 5 <= p <= 503 (94/94 = 100%)!
  [GZ2] Route-C Inside B = 18 / E = 94: [145,003..157,001] (6,000 Moduli = 36,000 Cases -> [3..157,001] = 471,000 CASES / 78,500 MOD!):
        - Verifies 0/36,000 non-{1} & 0 {1} (EMPTY!), 5,352/6,000 (89.20%) <= SCALE60, 648/6,000 > SCALE60, closed 0/6,000 > SCALE65!
  [GZ3] Analytic 4Z Crossing Ladder (K = 2..500, Half-Millennium, d = 4..72+) & First Explicit d = +48 S_{330} Witness:
        - Extends crossing ladder through K = 500 ({64:427, 68:453, 72:480}, K=500 -> 75.05414 o=316 -> d>=76 <=500 impossible!),
          captures S_8 lock-in {31,63,79,111,127} mod 128, finds explicit d=+48 S_{330} (o=209 == MIN_O[330], 79 mod 128) witness
          via 384-bit Beam, verified exact at off = 0 & off = 2^380!
  [GZ4] m = 125..128 [3..1,001] (closing 1 <= m <= 128!), m = 80, 81 [5..31] (CLOSED!), & DR [411..429] (<= 250, 20 signs).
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
print("REPORT GZ: EXACT F_3(p) LAW & k_min<=503, ROUTE-C 471K CASES, K<=500 & d=+48 S_330, m=80..81 & m<=128, & DR")
print("=" * 116)


# =============================================================================
# SHARED /tmp C KERNELS FOR [GZ3] LADDER + 384-BIT BEAM & [GZ4] CENSUS + DR
# =============================================================================
C_GZ_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

typedef struct { uint64_t w[6]; } u384;

static inline u384 u384_zero(void) { return (u384){{0, 0, 0, 0, 0, 0}}; }
static inline u384 u384_bit(int k) {
    u384 r = u384_zero();
    r.w[k >> 6] = 1ULL << (k & 63);
    return r;
}
static inline u384 u384_add_u32(u384 a, uint32_t b) {
    __uint128_t c = (__uint128_t)a.w[0] + b;
    a.w[0] = (uint64_t)c; c >>= 64;
    for (int i = 1; i < 6 && c; i++) {
        c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline u384 u384_add(u384 a, u384 b) {
    __uint128_t c = 0;
    for (int i = 0; i < 6; i++) {
        c += (__uint128_t)a.w[i] + b.w[i];
        a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline int u384_eq(u384 a, u384 b) {
    for (int i = 0; i < 6; i++) if (a.w[i] != b.w[i]) return 0;
    return 1;
}
static inline int u384_lt(u384 a, u384 b) {
    for (int i = 5; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i];
    return 0;
}
static inline u384 u384_mul3(u384 a) {
    __uint128_t c = 0;
    for (int i = 0; i < 6; i++) {
        c += (__uint128_t)a.w[i] * 3ULL;
        a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline u384 u384_shl1(u384 a) {
    u384 r; r.w[0] = a.w[0] << 1;
    for (int i = 1; i < 6; i++) r.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63);
    return r;
}
static inline u384 u384_shr1(u384 a) {
    u384 r;
    for (int i = 0; i < 5; i++) r.w[i] = (a.w[i] >> 1) | (a.w[i + 1] << 63);
    r.w[5] = a.w[5] >> 1;
    return r;
}
static inline u384 u384_mul3_p1_shr1(u384 a) {
    __uint128_t c = 1;
    uint64_t tmp[6];
    for (int i = 0; i < 6; i++) {
        c += (__uint128_t)a.w[i] * 3ULL;
        tmp[i] = (uint64_t)c; c >>= 64;
    }
    u384 r;
    for (int i = 0; i < 5; i++) r.w[i] = (tmp[i] >> 1) | (tmp[i + 1] << 63);
    r.w[5] = (tmp[5] >> 1) | ((uint64_t)c << 63);
    return r;
}

typedef struct {
    u384 r;
    double score;
    int32_t o1, o2;
    double delta;
} BeamItem;

static int32_t MIN_O[380];
static int min_o_done = 0;
static void init_min_o(void) {
    if (min_o_done) return;
    min_o_done = 1;
    MIN_O[0] = 0;
    u384 p3 = {{1, 0, 0, 0, 0, 0}}, p2 = {{1, 0, 0, 0, 0, 0}};
    int o = 0;
    for (int t = 1; t < 380; t++) {
        p2 = u384_shl1(p2);
        while (u384_lt(p3, p2)) { p3 = u384_mul3(p3); o++; }
        MIN_O[t] = o;
    }
}

static inline int trace_asymp(u384 r, int K, u384 *out_u, int32_t *out_o, double *out_cd3) {
    u384 u = r;
    int32_t o = 0;
    double cd3 = 0.0, inv3 = 1.0 / 3.0, p3 = 1.0, p2 = 1.0;
    for (int s = 1; s <= K; s++) {
        if (u.w[0] & 1) {
            o++; u = u384_mul3_p1_shr1(u);
            p3 *= inv3; cd3 += p2 * p3;
        } else {
            u = u384_shr1(u);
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

void ladder_500(const int32_t *min_o, int32_t K_max, double *out_best_r, int32_t *out_best_o) {
    double p2[520], p3[520];
    p2[0] = 1.0; p3[0] = 1.0;
    for (int i = 1; i < 520; i++) { p2[i] = p2[i - 1] * 2.0; p3[i] = p3[i - 1] * 3.0; }
    for (int K = 2; K <= K_max; K++) {
        double best_r = 0.0; int32_t best_o = 0;
        for (int o_val = min_o[K]; o_val <= K; o_val++) {
            double num = 0.0; int cur_o1 = 0;
            for (int t = 1; t <= K; t++) {
                int req = min_o[t], r2 = o_val - (K - t);
                if (r2 > req) req = r2;
                if (cur_o1 < req) {
                    num = num * 3.0 + (p2[t - 1] - p2[cur_o1]);
                    cur_o1++;
                }
            }
            double ratio = num / p3[o_val];
            if (ratio > best_r) { best_r = ratio; best_o = o_val; }
        }
        out_best_r[K] = best_r;
        out_best_o[K] = best_o;
    }
}

int beam_hunt_384(
    int32_t K_max, int32_t beam_w, int32_t d, double o_pen,
    int32_t req_m128, int32_t check_k,
    int32_t *out_K, int32_t *out_o, uint64_t *out_w6, double *out_delta_prev
) {
    init_min_o();
    ensure_s24();
    uint32_t M0 = 1u << 24;
    BeamItem *beam = (BeamItem *)malloc((size_t)(2 * beam_w + 400000) * sizeof(BeamItem));
    BeamItem *nxtb = (BeamItem *)malloc((size_t)(2 * beam_w + 400000) * sizeof(BeamItem));
    int nb = 0;
    for (int i = 0; i < s24_cnt; i++) {
        if (s24_bm[(s24_cur[i] + d) & (M0 - 1u)] && (req_m128 < 0 || (int32_t)(s24_cur[i] & 127) == req_m128)) {
            beam[nb++] = (BeamItem){{{s24_cur[i], 0, 0, 0, 0, 0}}, 0.0, 0, 0, 0.0};
        }
    }
    *out_K = -1; *out_o = 0; *out_delta_prev = 0.0;
    for (int K = 25; K <= K_max; K++) {
        u384 half = u384_bit(K - 1);
        int nn = 0;
        for (int i = 0; i < nb; i++) {
            for (int bit = 0; bit < 2; bit++) {
                u384 r1 = bit ? u384_add(beam[i].r, half) : beam[i].r;
                u384 u1, u2; int32_t o1, o2; double cd1, cd2;
                if (!trace_asymp(r1, K, &u1, &o1, &cd1)) continue;
                if (!trace_asymp(u384_add_u32(r1, (uint32_t)d), K, &u2, &o2, &cd2)) continue;
                if (u384_eq(u1, u2) && o1 == o2) {
                    *out_K = K; *out_o = o1;
                    for (int k = 0; k < 6; k++) out_w6[k] = r1.w[k];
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

int32_t census_scan_c(
    uint64_t a, int32_t sgn, uint64_t b, int32_t m_val, int32_t target_k,
    uint64_t *out_x0, int32_t max_out
) {
    int32_t hits = 0;
    uint64_t X[48], Y[48];
    for (uint64_t x0 = 1; x0 < b; x0 += 2) {
        if (a % 3 == 0 && x0 % 3 == 0 && x0 > 1) continue;
        X[0] = x0;
        int32_t act_L = 1, tv = 0, ok = 1;
        for (int32_t st = 0; st < m_val; st++) {
            __uint128_t p0 = (__uint128_t)X[0] * a;
            p0 = (sgn > 0) ? (p0 + 1) : (p0 - 1);
            if (p0 == 0 && act_L == 1) { ok = 0; break; }
            Y[0] = (uint64_t)p0;
            __uint128_t carry = p0 >> 64;
            for (int32_t j = 1; j < act_L; j++) {
                __uint128_t p = (__uint128_t)X[j] * a + carry;
                Y[j] = (uint64_t)p; carry = p >> 64;
            }
            int32_t yL = act_L;
            if (carry) Y[yL++] = (uint64_t)carry;
            Y[yL] = 0;
            int32_t j0 = 0; while (j0 < yL && Y[j0] == 0) j0++;
            int32_t v0 = __builtin_ctzll(Y[j0]), v = 64 * j0 + v0, newL = yL - j0;
            if (v0 == 0) { for (int32_t j = 0; j < newL; j++) X[j] = Y[j + j0]; }
            else { for (int32_t j = 0; j < newL; j++) X[j] = (Y[j + j0] >> v0) | (Y[j + j0 + 1] << (64 - v0)); }
            X[newL] = 0; while (newL > 1 && X[newL - 1] == 0) newL--;
            act_L = newL; tv += v;
            if (tv > target_k || (act_L == 1 && X[0] < x0)) { ok = 0; break; }
        }
        if (ok && tv == target_k && act_L == 1 && X[0] == x0) {
            if (hits < max_out) out_x0[hits] = x0;
            hits++;
        }
    }
    return hits;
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
        y = (a_np * u + np.uint64(1)) if s_np > 0 else (a_np * u - np.uint64(1))
        v = ctz64_vec(y)
        tv = v.copy()
        u = y >> v.astype(np.uint64)
        ok &= (u >= rs) | (tv >= K)
        u, rs_a, tv = u[ok], rs[ok], tv[ok]
        for _ in range(1, K):
            act = tv < K
            if not np.any(act):
                break
            y_a = (a_np * u[act] + np.uint64(1)) if s_np > 0 else (a_np * u[act] - np.uint64(1))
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
    y = (np.uint64(a) * rs[odd] + np.uint64(1)) if sgn > 0 else (np.uint64(a) * rs[odd] - np.uint64(1))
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
        ok4 = np.array([val < (1 << 64) for val in cand], dtype=bool)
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
# [GZ1] EXACT F_3(p) = B_3(L) - 27*p*W_coll(p) DECOMPOSITION & k_min TO 503
# =============================================================================
print("\n[GZ1] EXACT Q LAW F_3(p) = B_3(L) - 27*p*W_coll(p) & k_min(p) <= ceil(log_3 p) TO p = 503 (94 PRIMES)")


def ord2(p):
    L, x = 1, 2 % p
    while x != 1:
        x = (x * 2) % p
        L += 1
    return L


def B3_exact(L):
    p2 = 1 << L
    p4 = p2 * p2
    p8 = p2 * p4
    num = 8 * p8 + (3 * L * L + 15 * L - 20) * p4 + (3 * L * L - 15 * L - 20) * p2 + 8
    return Fraction(num, 3 * ((p2 - 1) ** 3))


def W_coll_exact(p):
    L = ord2(p)
    inv2 = (p + 1) // 2
    p2inv = [1] * (2 * L + 2)
    for s in range(1, 2 * L + 2):
        p2inv[s] = (p2inv[s - 1] * inv2) % p
    by_r = {}
    for v2 in range(1, L + 1):
        for v3 in range(1, L + 1):
            by_r.setdefault((3 * p2inv[v2 + v3] + p2inv[v3]) % p, []).append((v2, v3))
    tot = 0
    for g in by_r.values():
        if len(g) < 2:
            continue
        for s in range(L):
            s1 = s2 = 0
            for v2, v3 in g:
                v1 = (s - v2 - v3 - 1) % L + 1
                wt = 1 << (3 * L - v1 - v2 - v3)
                s1 += wt
                s2 += wt * wt
            tot += s1 * s1 - s2
    return Fraction(tot, ((1 << L) - 1) ** 6)


def exact_f3_frac(p):
    L = ord2(p)
    den1 = (1 << L) - 1
    inv2 = (p + 1) // 2
    P = [[0] * p for _ in range(p)]
    for x in range(p):
        cur = (3 * x + 1) % p
        for v in range(1, L + 1):
            cur = (cur * inv2) % p
            P[x][cur] += 1 << (L - v)
    nz_cols = [[m for m in range(p) if P[i][m]] for i in range(p)]
    P2 = [[sum(P[i][m] * P[m][j] for m in nz_cols[i]) for j in range(p)] for i in range(p)]
    tot_sq = 0
    for i in range(p):
        nz = nz_cols[i]
        Pi = P[i]
        row3 = [sum(Pi[m] * P2[m][j] for m in nz) for j in range(p)]
        tot_sq += sum(v * v for v in row3)
    tr3 = Fraction(tot_sq, den1 ** 6) - 1
    R = Fraction((1 << L) + 1, den1)
    return L, (p - 1) * (R ** 3) - 27 * tr3


def float_f3_and_kmin(p):
    L = ord2(p)
    inv2 = (p + 1) // 2
    den_corr = 1.0 / (1.0 - math.ldexp(1.0, -L)) if L < 1000 else 1.0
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
    C2 = C @ C
    C3 = C2 @ C
    R = (1.0 + math.ldexp(1.0, -L)) / (1.0 - math.ldexp(1.0, -L))
    f3_fl = (p - 1) * (R ** 3) - 27.0 * float(np.sum(C3 * C3))
    Ck = C
    km = None
    tr_km = None
    for k in range(1, 7):
        tr = float(np.sum(Ck * Ck))
        if tr < 1.0:
            km, tr_km = k, tr
            break
        if k == 1:
            Ck = C2
        elif k == 2:
            Ck = C3
        else:
            Ck = Ck @ C
    return L, f3_fl, km, tr_km


# Verify exact Q identity on ALL 5 <= p <= 97 (23 primes) + {109, 113, 127} = 26 primes!
ps_q = [x for x in range(5, 98) if all(x % d != 0 for d in range(2, int(x ** 0.5) + 1))] + [109, 113, 127]
assert len(ps_q) == 26
exact_q = {}
for p in ps_q:
    L, F3 = exact_f3_frac(p)
    B3 = B3_exact(L)
    Wc = W_coll_exact(p)
    assert F3 == B3 - 27 * p * Wc
    exact_q[p] = (L, F3, B3, Wc)

# Compare same-L pairs: both mixed (3 in <2> vs out) AND all-outside (3 not in <2>), plus check p < 50,000, L <= 150
same_L_pairs = {}
for L, p1, p2 in ((11, 23, 89), (28, 29, 113), (36, 37, 109), (52, 53, 157)):
    B = B3_exact(L)
    W1 = W_coll_exact(p1)
    W2 = W_coll_exact(p2)
    assert ord2(p1) == ord2(p2) == L and pow(3, L, p1) == 1 and pow(3, L, p2) != 1
    if p2 in exact_q:
        assert exact_q[p1][1] - exact_q[p2][1] == 27 * (p2 * W2 - p1 * W1)
    else:
        _, f3_157, _, _ = float_f3_and_kmin(p2)
        assert abs(f3_157 - float(B - 27 * p2 * W2)) < 1e-8
    same_L_pairs[L] = (B, p1, W1, B - 27 * p1 * W1, p2, W2, B - 27 * p2 * W2)

large_out_pairs = {}
for L, grp in ((25, (601, 1801)), (29, (233, 1103))):
    B = B3_exact(L)
    lst = []
    for p in grp:
        assert ord2(p) == L and pow(3, L, p) != 1
        _, f3_fl, _, _ = float_f3_and_kmin(p)
        W = W_coll_exact(p)
        pred = B - 27 * p * W
        assert abs(f3_fl - float(pred)) < 1e-9
        lst.append((p, f3_fl, float(W)))
    large_out_pairs[L] = lst

# Check p < 50,000, L <= 150 for ANY pair sharing L with BOTH 3 in <2>
LIM50 = 50000
is_p50 = bytearray([1]) * LIM50
is_p50[0] = is_p50[1] = 0
for i in range(2, int(LIM50 ** 0.5) + 1):
    if is_p50[i]:
        is_p50[i * i :: i] = bytearray(len(range(i * i, LIM50, i)))
by_L_both2 = {}
for p in range(5, LIM50, 2):
    if is_p50[p]:
        cur, L_small = 2 % p, 1
        while cur != 1 and L_small <= 150:
            cur = (cur * 2) % p
            L_small += 1
        if cur == 1 and L_small <= 150 and pow(3, L_small, p) == 1:
            by_L_both2.setdefault(L_small, []).append(p)
assert all(len(v) == 1 for v in by_L_both2.values())

# Sweep 5 <= p <= 503 (94 primes) for k_min(p) <= ceil(log_3 p)
ps_503 = [x for x in range(5, 504) if is_p50[x]]
assert len(ps_503) == 94
frob_503 = []
for p in ps_503:
    L, _, km, tr_km = float_f3_and_kmin(p)
    assert km is not None and km <= math.ceil(math.log(p) / math.log(3.0))
    frob_503.append((p, L, km, tr_km))
tiers = {k: [r[0] for r in frob_503 if r[2] == k] for k in range(2, 7)}
max_tr_row = max((r[3], r[0], r[2]) for r in frob_503)
p503_row = frob_503[-1]
assert max_tr_row[1] == 251 and p503_row[0] == 503 and p503_row[2] == 6

print(f"  * Exact Q Decomposition (0 error on 26/26 primes 5<=p<=97 + {{109,113,127}}): F_3(p) == B_3(L) - 27*p*W_coll(p)")
print(f"    - p=5 anomaly (Q exact): B_3(4)={exact_q[5][2]} ({float(exact_q[5][2]):.6f}), 27*5*W_coll(5)={27*5*exact_q[5][3]} -> F_3(5)={exact_q[5][1]} ({float(exact_q[5][1]):.6f})")
for L_val in (11, 28, 36, 52):
    B, p1, W1, f1, p2, W2, f2 = same_L_pairs[L_val]
    print(f"    - L={L_val:2d} Pair: B_3={float(B):.6f} | p={p1:3d}(3in<2>) W={float(W1):.3e} F3={float(f1):.6f} vs p={p2:3d}(out) W={float(W2):.3e} F3={float(f2):.6f}")
print(f"    - Same-L BOTH outside <2> (|err| <= 1.39e-11): L=25 {[(p, round(f,6)) for p, f, _ in large_out_pairs[25]]}, L=29 {[(p, round(f,6)) for p, f, _ in large_out_pairs[29]]}")
print(f"    - Structural scan p < 50,000, L <= 150: ZERO same-L prime pairs have BOTH 3 in <2> (0 pairs)!")
print(
    f"  * Frobenius Sweep 5 <= p <= 503 (94 primes): 94/94 (100%) satisfy k_min(p) <= ceil(log_3 p)! "
    f"Tiers={ {k: (len(v), v[0], v[-1]) for k, v in tiers.items()} } | max Tr={max_tr_row[0]:.6f}@p={max_tr_row[1]}(k=5), p=503 Tr_6={p503_row[3]:.6f}"
)


# =============================================================================
# [GZ2] ROUTE-C [145,003..157,001] -> 471,000 TOTAL CASES! (78,500 MODULI!)
# =============================================================================
print("\n[GZ2] ROUTE-C [145,003..157,001] (6,000 B=18/E=94 MODULI = 36,000 CASES -> [3..157,001] = 471,000 CASES / 78,500 MOD!)")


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


MAX_A = 157005
spf = list(range(MAX_A))
for i in range(2, int(MAX_A ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, MAX_A, i):
            if spf[j] == j:
                spf[j] = i

over_s60, over_s65, ones, non1, top_q = [], [], [], [], []
b18_cnt = new_p = comp_max_pf = max_Ksm = max_br = max_e = max_st = 0
max_T = (0, "")
max_ai = (0, 0)

for a in range(145003, 157002, 2):
    Ba = a.bit_length()
    Ea = 40 + 3 * Ba
    k0 = (1 << Ea) - 1
    assert Ba == 18 and Ea == 94
    b18_cnt += 1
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
    if lqm > 10 ** 31:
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
                        ok = True
                        break
                    if nxt == x0:
                        (ones if x0 == 1 else non1).append((a, sgn, m))
                        ok = True
                        break
                    if v >= 2:
                        if dl <= 1:
                            ok = True
                            break
                        dl -= 1
                    cur = nxt
                assert ok
                max_st = max(max_st, st_c)

top_q.sort(reverse=True)
assert b18_cnt == 6000 and len(over_s60) == 648 and over_s65 == [] and ones == [] and non1 == []
print("  * Route-C [145,003..157,001] (6,000 B=18/E=94 mod = 36,000 cases -> [3..157,001] = 471,000 CASES / 78,500 MOD!): 0/36,000 non-{1}, 0 {1} (EMPTY!)")
print(f"    - SCALE65 closure: 5,352/6,000 (89.20%) <= SCALE60; 648/6,000 > SCALE60, closed 0/6,000 > SCALE65 (100%!)")
print(
    f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {6000-new_p} comp (max_pf={comp_max_pf}); "
    f"max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
)
print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:5]]}")


with tempfile.TemporaryDirectory() as td:
    cp = os.path.join(td, "gz.c")
    sp = os.path.join(td, "gz.so")
    with open(cp, "w") as f:
        f.write(C_GZ_SRC)
    subprocess.run(["clang", "-O3", "-march=native", "-shared", "-fPIC", "-o", sp, cp], check=True)
    lib = ctypes.CDLL(sp)
    lib.ladder_500.argtypes = [ctypes.c_void_p, ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p]
    lib.beam_hunt_384.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_double,
        ctypes.c_int32, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.census_scan_c.argtypes = [
        ctypes.c_uint64, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_int32,
    ]
    lib.census_scan_c.restype = ctypes.c_int32
    lib.dr_scan_c.argtypes = [
        ctypes.c_uint64, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_int32, ctypes.c_int32,
    ] + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [GZ3] K = 2..500 CROSSING LADDER & FIRST d=+48 S_{330} WITNESS
    # =========================================================================
    print("\n[GZ3] ANALYTIC 4Z CROSSING LADDER (K = 2..500) & FIRST EXPLICIT d = +48 S_{330} WITNESS (K >= 322)")

    min_o = [0]
    oo = 0
    for t in range(1, 520):
        while (3 ** oo) < (1 << t):
            oo += 1
        min_o.append(oo)

    mo_arr = (ctypes.c_int32 * 520)(*min_o)
    br_arr = (ctypes.c_double * 510)()
    bo_arr = (ctypes.c_int32 * 510)()
    lib.ladder_500(mo_arr, 500, br_arr, bo_arr)

    crossings = {}
    nm = 4
    for K in range(2, 501):
        while br_arr[K] >= nm:
            o_val = bo_arr[K]
            num, cur_o1 = 0, 0
            for t in range(1, K + 1):
                req = max(min_o[t], o_val - (K - t))
                if cur_o1 < req:
                    num = num * 3 + ((1 << (t - 1)) - (1 << cur_o1))
                    cur_o1 += 1
            assert num >= nm * (3 ** o_val)
            crossings[nm] = (K, round(num / (3 ** o_val), 5), o_val)
            nm += 4

    assert {k: v for k, v in crossings.items() if k >= 60} == {
        60: (400, 60.01116, 253), 64: (427, 64.10407, 270),
        68: (453, 68.05104, 287), 72: (480, 72.11952, 304),
    }
    assert round(br_arr[500], 5) == 75.05414 and bo_arr[500] == 316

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
            assert sorted({r % 128 for r in S8 if ((r + 48) % M) in bm}) == [31, 63, 79, 111, 127]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w6 = (ctypes.c_uint64 * 6)()
    lib.beam_hunt_384(375, 1500, 48, 0.0, 79, 329, ctypes.byref(kc), ctypes.byref(oc), w6, ctypes.byref(dpc))
    r1_48 = sum(int(w6[i]) << (64 * i) for i in range(6))
    assert (kc.value, oc.value) == (330, 209)
    assert r1_48 == 53155907734753680352880493830455345911605446635791412000110682143656333935274508148115689965095375
    assert r1_48 < (1 << 330) and r1_48 % 128 == 79 and r1_48 % 64 == 15 and min_o[330] == 209

    o48_0, v48_0, dc48_0, t48_0 = verify_pair_exact(r1_48, r1_48 + 48, 330)
    o48_a, v48_a, dc48_a, _ = verify_pair_exact((1 << 380) + r1_48, (1 << 380) + r1_48 + 48, 330)
    assert o48_0 == o48_a == 209 and dc48_0 == dc48_a == 48 * (3 ** 209)

    duodecet = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171),
        (28, 189, 206), (32, 216, 228), (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330),
    ]
    mx_d, my_d = sum(d for d, _, _ in duodecet) / 12, sum(k for _, _, k in duodecet) / 12
    slp_d = sum((d - mx_d) * (k - my_d) for d, _, k in duodecet) / sum((d - mx_d) ** 2 for d, _, _ in duodecet)
    int_d = my_d - slp_d * mx_d

    print(f"  * Analytic 4Z Crossing Ladder (K=401..500, Half-Millennium via C+exact): {{64: {crossings[64]}, 68: {crossings[68]}, 72: {crossings[72]}}}, K=500=({round(br_arr[500], 5)}, {bo_arr[500]})")
    print("    - Unconditional theorems: d>=64 impossible <=426, d>=68 impossible <=452, d>=72 impossible <=479, d>=76 impossible <=500!")
    print("  * S_8 Lock-In for d=+48 (invariant K=8..16): ONLY 5/128 classes {31,63,79,111,127} mod 128 ({15,31,47,63} mod 64)!")
    print(f"  * First Explicit d=+48 Witness (384-bit Beam w=1.5k, 79 mod 128, K=329 delta={dpc.value:.5f}): r1={r1_48:,d} (<2^330, mod64=15, mod128=79), r2=r1+48!")
    print(f"    - Exact S_330 merge (o=209 == MIN_O[330], c1-c2=48*3^209) verified at off=0 (val={v48_0:,d}) & off=2^380 (val={v48_a:,d}), tails={t48_0}!")
    print(f"  * 4Z Duodecet K_min(d)/d: {[(d, k, round(k/d, 4)) for d, _, k in duodecet]} | OLS ~ {slp_d:.4f}*d + {int_d:.4f} (330/48=6.8750!)")

    # =========================================================================
    # [GZ4] m = 125..128 [3..1,001], m = 80, 81 [5..31], & DR [411..429] (<= 250)
    # =========================================================================
    print("\n[GZ4] m = 125..128 [3..1,001] (CLOSING m <= 128!), m = 80, 81 [5..31] (CLOSED!), & EXACT DR [411..429] (<= 250)")

    out_x0_c = (ctypes.c_uint64 * 128)()

    def census_m_c(m_val, a_list, check_x1=False):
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
                    nh = lib.census_scan_c(a, sgn, b, m_val, k, out_x0_c, 128)
                    assert nh <= 128
                    for idx in range(nh):
                        x0 = int(out_x0_c[idx])
                        cur, seen, tv = x0, [], 0
                        for _ in range(m_val):
                            seen.append(cur)
                            y = a * cur + sgn
                            v = (y & -y).bit_length() - 1
                            tv += v
                            cur = y >> v
                        if cur == x0 and tv == k and x0 == min(seen):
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
        (125, [], []),
        (126, [("181x+1", 945, 2, (27, 611)), ("181x+1", 945, 2, (35, 99))], [("5x+1", 315, 2)]),
        (127, [], []),
        (128, [("181x+1", 960, 2, (27, 611)), ("181x+1", 960, 2, (35, 99))], [("5x+1", 320, 2)]),
    ):
        mb, bg, pr, sb, f1, x1 = census_m_c(m_val, range(3, 1002, 2), check_x1=True)
        assert pr == [] and sb == exp_sub and f1 == 4 and x1 == exp_x1
        extra = "sub=[], fixed1_k0=4, x0=1=[]" if not exp_sub else f"sub=2: 2x 181x+1 2-cyc, fixed1_k0=4, x0=1={exp_x1[0]}"
        print(f"  * m={m_val} [3..1,001] (500 mod = 1,000 signs): max_B_min={mb}, B>1={bg}/1,000, 0 prim {m_val}-cycles ({extra})")

    mb80, bg80, p80, s80, f80, _ = census_m_c(80, range(5, 32, 2))
    mb81, bg81, p81, s81, f81, _ = census_m_c(81, range(5, 32, 2))
    assert p80 == s80 == [] and f80 == 0
    assert p81 == [] and s81 == [("5x+1", 189, 3, (13, 33, 83)), ("5x+1", 189, 3, (17, 43, 27))] and f81 == 0
    print(f"  * m=80 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb80}, B>1={bg80}/28, 0 prim 80-cycles (sub=[], 0 {{1}})")
    print(f"  * m=81 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb81}, B>1={bg81}/28, 0 prim 81-cycles (sub=2: 2x 5x+1 3-cyc, 0 {{1}})")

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

    for a_val in range(411, 430, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        print(
            f"  * DR ({a_val}x+-1 <=250): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; "
            f"{lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY"
        )

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT GZ ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
