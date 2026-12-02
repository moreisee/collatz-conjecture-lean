#!/usr/bin/env python3
"""
Report HA (§11.213): W_coll(p) ANATOMY & k_min <= ceil(log_3 p) TO p = 1,009, ROUTE-C 500,004 CASES ([3..166,669]),
  K <= 600 LADDER & d = +52 S_363 WITNESS (416-BIT BEAM), m = 82..83 & m <= 132, & DR [431..449]!
  [HA1] Exact W_coll(p) Arithmetic Anatomy, B_3(L) -> 8/3 Closed-Form Remainder, & k_min(p) <= ceil(log_3 p) to 1,009 (167 Primes):
        - Decomposes W_coll(p) into 4 disjoint mechanisms: W_zero (-3 in <2>, r = 0), W_swap (2^A + 2^B == 2^B + 2^A when 3 in <2>),
          W_diag (2^A + 2^A doubling when 3 in <2>), & W_acc (additive 2^d(3*2^{-v2}+1) == 3*2^{-v2'}+1 coset collisions);
          discovers universal Z-identity (v2=2, v2'=L-1) in 7*<2> (100% of W_coll for p=31,127; 66.28% for p=89 -> W_coll > 0 always!).
        - Proves exact closed-form B_3(L) - 8/3 = ((3L^2+15L+4)*4^L + (3L^2-15L-44)*2^L + 16)/(3*(2^L-1)^3) -> 0 (~L^2 * 2^{-L}).
        - Sweeps ALL 167 primes 5 <= p <= 1,009: 167/167 (100%) satisfy k_min(p) <= ceil(log_3 p) across tiers k = 2..7 (even
          p in [733..761] > 3^6 stay at k_min=6 with max Tr=0.997716@p=761; k=7 starts at p=769!), and F_3(p) > 0 for 166/166 p >= 7!
  [HA2] Route-C [157,003..166,669] (4,834 B=18/E=94 Mod = 29,004 Cases -> [3..166,669] = 500,004 CASES / 83,334 MODULI!):
        - Crosses half a million Route-C cases via C-accelerated solve_lo_batch_c + exact integer 4th-power proofs:
          0/29,004 non-{1}, 0 {1} (EMPTY!), 4,385/4,834 (90.71%) <= SCALE60, 449/4,834 > SCALE60, 0/4,834 > SCALE65 (100% closed!).
  [HA3] Analytic 4Z Crossing Ladder (K = 501..600, d = 76..88+) & First Explicit d = +52 S_{363} Witness (448 >= 416-bit Beam):
        - Crossing ladder {76:(506,76.03483,320), 80:(533,80.07932,337), 84:(560,84.11408,354), 88:(585,88.0611,370)},
          K=600 -> (90.31255, 379) (d >= 92 impossible <= 600!); S_8 lock-in {27,103,123} mod 128 ({27,39,59} mod 64);
          first explicit d=+52 witness at K=363 (o=230 == MIN_O[363], 27 mod 128, 363/52=6.9808), verified exact at off=0 & off=2^410!
  [HA4] m = 129..132 [3..1,001] (closing 1 <= m <= 132!), m = 82, 83 [5..31] (CLOSED!), & DR [431..449] (<= 250, 20 signs).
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
c4_global = 4.0 / log2_f
assert L2_60 < int(ln2 * SCALE60) < U2_60 and L2_65 < int(ln2 * SCALE65) < U2_65

print("=" * 116)
print("REPORT HA: W_coll ANATOMY & k_min<=1009, ROUTE-C 500,004 CASES, K<=600 & d=+52 S_363, m=82..83 & m<=132, & DR")
print("=" * 116)


# =============================================================================
# SHARED /tmp C KERNELS FOR [HA2] ROUTE-C LO SOLVER, [HA3] LADDER+448-BEAM, [HA4] CENSUS+DR
# =============================================================================
C_HA_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

void solve_lo_batch_c(
    int32_t N, const double *rL, const double *rR, const double *en_cap,
    double c4, int32_t m, int32_t Dnum, int32_t *out_lo
) {
    for (int32_t i = 0; i < N; i++) {
        double en = en_cap[i];
        if (en * 400.0 < (double)Dnum) { out_lo[i] = -1; continue; }
        double mrL = m * rL[i], mrR = m * rR[i];
        int32_t bL = 0;
        if (mrL > 1.0) { int exp; frexp(mrL, &exp); bL = exp + 1; }
        int32_t bR = 0;
        { int exp; frexp(mrR + 1.0, &exp); bR = exp + 1; }
        int32_t e1 = 4 * (bL > bR ? bL : bR);
        double hi_d = (double)((e1 * Dnum) / 400 + 4);
        int32_t hi = (en < hi_d) ? (int32_t)en : (int32_t)hi_d;
        if (hi <= 0) { out_lo[i] = -1; continue; }
        int32_t eL_hi = (mrL > hi) ? (int32_t)ceil(c4 * log(mrL / hi) + 1e-12) : 0;
        int32_t eR_hi = (int32_t)ceil(c4 * log(1.0 + mrR / hi) + 1e-12);
        int32_t em_hi = (eL_hi > eR_hi) ? eL_hi : eR_hi;
        if ((int64_t)em_hi * Dnum > (int64_t)400 * hi) { out_lo[i] = -1; continue; }
        int32_t lo = ((em_hi * Dnum + 399) / 400);
        if (lo < 1) lo = 1;
        int32_t hi_b = hi;
        if (lo < hi_b) {
            int32_t eL_lo = (mrL > lo) ? (int32_t)ceil(c4 * log(mrL / lo) + 1e-12) : 0;
            int32_t eR_lo = (int32_t)ceil(c4 * log(1.0 + mrR / lo) + 1e-12);
            int32_t em_lo = (eL_lo > eR_lo) ? eL_lo : eR_lo;
            if ((int64_t)em_lo * Dnum <= (int64_t)400 * lo) hi_b = lo;
        }
        while (lo < hi_b) {
            int32_t mid = (lo + hi_b) >> 1;
            int32_t eL = (mrL > mid) ? (int32_t)ceil(c4 * log(mrL / mid) + 1e-12) : 0;
            int32_t eR = (int32_t)ceil(c4 * log(1.0 + mrR / mid) + 1e-12);
            int32_t em = (eL > eR) ? eL : eR;
            if ((int64_t)em * Dnum <= (int64_t)400 * mid) hi_b = mid;
            else lo = mid + 1;
        }
        out_lo[i] = lo;
    }
}

typedef struct { uint64_t w[7]; } u448;

static inline u448 u448_zero(void) { return (u448){{0, 0, 0, 0, 0, 0, 0}}; }
static inline u448 u448_bit(int k) {
    u448 r = u448_zero();
    r.w[k >> 6] = 1ULL << (k & 63);
    return r;
}
static inline u448 u448_add_u32(u448 a, uint32_t b) {
    __uint128_t c = (__uint128_t)a.w[0] + b;
    a.w[0] = (uint64_t)c; c >>= 64;
    for (int i = 1; i < 7 && c; i++) {
        c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline u448 u448_add(u448 a, u448 b) {
    __uint128_t c = 0;
    for (int i = 0; i < 7; i++) {
        c += (__uint128_t)a.w[i] + b.w[i];
        a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline int u448_eq(u448 a, u448 b) {
    for (int i = 0; i < 7; i++) if (a.w[i] != b.w[i]) return 0;
    return 1;
}
static inline int u448_lt(u448 a, u448 b) {
    for (int i = 6; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i];
    return 0;
}
static inline u448 u448_mul3(u448 a) {
    __uint128_t c = 0;
    for (int i = 0; i < 7; i++) {
        c += (__uint128_t)a.w[i] * 3ULL;
        a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline u448 u448_shl1(u448 a) {
    u448 r; r.w[0] = a.w[0] << 1;
    for (int i = 1; i < 7; i++) r.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63);
    return r;
}
static inline u448 u448_shr1(u448 a) {
    u448 r;
    for (int i = 0; i < 6; i++) r.w[i] = (a.w[i] >> 1) | (a.w[i + 1] << 63);
    r.w[6] = a.w[6] >> 1;
    return r;
}
static inline u448 u448_mul3_p1_shr1(u448 a) {
    __uint128_t c = 1;
    uint64_t tmp[7];
    for (int i = 0; i < 7; i++) {
        c += (__uint128_t)a.w[i] * 3ULL;
        tmp[i] = (uint64_t)c; c >>= 64;
    }
    u448 r;
    for (int i = 0; i < 6; i++) r.w[i] = (tmp[i] >> 1) | (tmp[i + 1] << 63);
    r.w[6] = (tmp[6] >> 1) | ((uint64_t)c << 63);
    return r;
}

typedef struct {
    u448 r;
    double score;
    int32_t o1, o2;
    double delta;
} BeamItem;

static int32_t MIN_O[450];
static int min_o_done = 0;
static void init_min_o(void) {
    if (min_o_done) return;
    min_o_done = 1;
    MIN_O[0] = 0;
    u448 p3 = {{1, 0, 0, 0, 0, 0, 0}}, p2 = {{1, 0, 0, 0, 0, 0, 0}};
    int o = 0;
    for (int t = 1; t < 450; t++) {
        p2 = u448_shl1(p2);
        while (u448_lt(p3, p2)) { p3 = u448_mul3(p3); o++; }
        MIN_O[t] = o;
    }
}

static inline int trace_asymp(u448 r, int K, u448 *out_u, int32_t *out_o, double *out_cd3) {
    u448 u = r;
    int32_t o = 0;
    double cd3 = 0.0, inv3 = 1.0 / 3.0, p3 = 1.0, p2 = 1.0;
    for (int s = 1; s <= K; s++) {
        if (u.w[0] & 1) {
            o++; u = u448_mul3_p1_shr1(u);
            p3 *= inv3; cd3 += p2 * p3;
        } else {
            u = u448_shr1(u);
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

void ladder_600(const int32_t *min_o, int32_t K_max, double *out_best_r, int32_t *out_best_o) {
    double p2[620], p3[620];
    p2[0] = 1.0; p3[0] = 1.0;
    for (int i = 1; i < 620; i++) { p2[i] = p2[i - 1] * 2.0; p3[i] = p3[i - 1] * 3.0; }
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

int beam_hunt_448(
    int32_t K_max, int32_t beam_w, int32_t d, double o_pen,
    int32_t req_m128, int32_t check_k,
    int32_t *out_K, int32_t *out_o, uint64_t *out_w7, double *out_delta_prev
) {
    init_min_o();
    ensure_s24();
    uint32_t M0 = 1u << 24;
    BeamItem *beam = (BeamItem *)malloc((size_t)(2 * beam_w + 400000) * sizeof(BeamItem));
    BeamItem *nxtb = (BeamItem *)malloc((size_t)(2 * beam_w + 400000) * sizeof(BeamItem));
    int nb = 0;
    for (int i = 0; i < s24_cnt; i++) {
        if (s24_bm[(s24_cur[i] + d) & (M0 - 1u)] && (req_m128 < 0 || (int32_t)(s24_cur[i] & 127) == req_m128)) {
            beam[nb++] = (BeamItem){{{s24_cur[i], 0, 0, 0, 0, 0, 0}}, 0.0, 0, 0, 0.0};
        }
    }
    *out_K = -1; *out_o = 0; *out_delta_prev = 0.0;
    for (int K = 25; K <= K_max; K++) {
        u448 half = u448_bit(K - 1);
        int nn = 0;
        for (int i = 0; i < nb; i++) {
            for (int bit = 0; bit < 2; bit++) {
                u448 r1 = bit ? u448_add(beam[i].r, half) : beam[i].r;
                u448 u1, u2; int32_t o1, o2; double cd1, cd2;
                if (!trace_asymp(r1, K, &u1, &o1, &cd1)) continue;
                if (!trace_asymp(u448_add_u32(r1, (uint32_t)d), K, &u2, &o2, &cd2)) continue;
                if (u448_eq(u1, u2) && o1 == o2) {
                    *out_K = K; *out_o = o1;
                    for (int k = 0; k < 7; k++) out_w7[k] = r1.w[k];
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
# [HA1] EXACT W_coll(p) ANATOMY, B_3(L) -> 8/3 CLOSED FORM, & k_min TO p = 1,009
# =============================================================================
print("\n[HA1] W_coll(p) ARITHMETIC ANATOMY, B_3(L) -> 8/3, F_3 > 0 (p>=7), & k_min(p) <= ceil(log_3 p) TO p = 1,009")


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


def W_coll_anatomy(p):
    L = ord2(p)
    inv2 = (p + 1) // 2
    den1 = (1 << L) - 1
    in2 = (pow(3, L, p) == 1)
    ind3 = None
    if in2:
        cur = 1
        for e in range(L):
            if cur == 3 % p:
                ind3 = e
                break
            cur = (cur * 2) % p
    p2inv = [1] * (2 * L + 2)
    for s in range(1, 2 * L + 2):
        p2inv[s] = (p2inv[s - 1] * inv2) % p
    by_r = {}
    for v2 in range(1, L + 1):
        for v3 in range(1, L + 1):
            by_r.setdefault((3 * p2inv[v2 + v3] + p2inv[v3]) % p, []).append((v2, v3))
    w_tot = w_zero = w_swap = w_diag = w_acc = w_univ7 = 0
    for r, g in by_r.items():
        if len(g) < 2:
            continue
        for i in range(len(g)):
            v2, v3 = g[i]
            for j in range(i + 1, len(g)):
                v2p, v3p = g[j]
                pw = 0
                for s in range(L):
                    v1 = (s - v2 - v3 - 1) % L + 1
                    v1p = (s - v2p - v3p - 1) % L + 1
                    pw += 2 * (1 << (6 * L - v1 - v2 - v3 - v1p - v2p - v3p))
                w_tot += pw
                if r != 0 and {v2, v2p} == {2, L - 1}:
                    w_univ7 += pw
                if r == 0:
                    w_zero += pw
                elif in2:
                    A, B = (ind3 - v2 - v3) % L, (-v3) % L
                    Ap, Bp = (ind3 - v2p - v3p) % L, (-v3p) % L
                    if A == Bp and B == Ap:
                        w_swap += pw
                    elif A == B or Ap == Bp:
                        w_diag += pw
                    else:
                        w_acc += pw
                else:
                    w_acc += pw
    den6 = den1 ** 6
    return (
        L, in2, ind3,
        Fraction(w_tot, den6), Fraction(w_zero, den6), Fraction(w_swap, den6),
        Fraction(w_diag, den6), Fraction(w_acc, den6), Fraction(w_univ7, den6),
    )


# 1. Exact B_3(L) - 8/3 remainder verification for L = 3..60
for L in (3, 4, 10, 11, 20, 25, 29, 36, 52, 60):
    p2 = 1 << L
    p4 = p2 * p2
    rem = Fraction((3 * L * L + 15 * L + 4) * p4 + (3 * L * L - 15 * L - 44) * p2 + 16, 3 * ((p2 - 1) ** 3))
    assert B3_exact(L) - Fraction(8, 3) == rem and rem > 0

# 2. W_coll(p) anatomy + universal (v2=2, v2'=L-1) 7*<2> identity
anat = {}
for p in (5, 7, 17, 23, 29, 31, 41, 73, 89, 113, 127, 233, 601, 1103, 1801):
    res = W_coll_anatomy(p)
    L, in2, ind3, wt, wz, ws, wd, wa, w7 = res
    assert wt == wz + ws + wd + wa and wt > 0
    if p != 7:
        # Universal 4*(3*2^{-2}+1) = 7 == 3*2^{-(L-1)}+1 mod p guarantees nonzero collision for ALL p != 7!
        assert w7 > 0 and (4 * (3 * pow((p + 1) // 2, 2, p) + 1) - (3 * pow((p + 1) // 2, L - 1, p) + 1)) % p == 0
    anat[p] = res

assert anat[5][4] + anat[5][5] + anat[5][6] == anat[5][3] and anat[5][7] == 0
assert anat[7][4] == anat[7][3]
assert anat[31][8] == anat[31][3] and anat[127][8] == anat[127][3]
assert anat[89][8] / anat[89][3] > Fraction(66, 100)

# 3. Full Frobenius sweep 5 <= p <= 1,009 (167 primes) + F_3(p) positivity check
is_p1010 = bytearray([1]) * 1010
is_p1010[0] = is_p1010[1] = 0
for i in range(2, int(1010 ** 0.5) + 1):
    if is_p1010[i]:
        is_p1010[i * i :: i] = bytearray(len(range(i * i, 1010, i)))
ps_1009 = [x for x in range(5, 1010) if is_p1010[x]]
assert len(ps_1009) == 167

frob_1009 = []
for p in ps_1009:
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
    Ck = C
    km = tr_km = f3_val = None
    R = (1.0 + math.ldexp(1.0, -L)) / (1.0 - math.ldexp(1.0, -L))
    for k in range(1, 8):
        cf = Ck.ravel()
        tr = float(np.dot(cf, cf))
        if k == 3:
            f3_val = (p - 1) * (R ** 3) - 27.0 * tr
        if km is None and tr < 1.0:
            km, tr_km = k, tr
        if km is not None and k >= 3:
            break
        Ck = Ck @ C
    assert km is not None and km <= math.ceil(math.log(p) / math.log(3.0))
    frob_1009.append((p, L, km, tr_km, f3_val))

tiers_1009 = {k: [r[0] for r in frob_1009 if r[2] == k] for k in range(2, 8)}
neg_f3 = [r[0] for r in frob_1009 if r[4] <= 0.0]
min_f3_ge7 = min((r[4], r[0]) for r in frob_1009 if r[0] >= 7)
max_tr_1009 = max((r[3], r[0], r[2]) for r in frob_1009)
p_gt_729 = [(r[0], r[2], round(r[3], 6)) for r in frob_1009 if r[0] > 729]
assert neg_f3 == [5] and min_f3_ge7[1] == 13 and max_tr_1009[1] == 761 and tiers_1009[7][0] == 769

print("  * B_3(L) -> 8/3 Exact Law: B_3(L) - 8/3 = ((3L^2+15L+4)*4^L + (3L^2-15L-44)*2^L + 16)/(3*(2^L-1)^3) ~ L^2 * 2^{-L} -> 0")
print(
    f"  * W_coll(p) 4-Part Anatomy (W_zero + W_swap + W_diag + W_acc; universal (v2=2, v2'=L-1) in 7*<2> proves W_coll(p) > 0 for ALL p >= 5):"
)
for p in (5, 7, 23, 31, 89, 127, 233, 601, 1103, 1801):
    L, in2, ind3, wt, wz, ws, wd, wa, w7 = anat[p]
    sh7 = 100.0 * float(w7 / wt)
    print(f"    - p={p:4d}(L={L:2d}, 3in2={str(in2):5s}): W={float(wt):.4e} | zero={float(wz):.2e} swap={float(ws):.2e} diag={float(wd):.2e} acc={float(wa):.2e} | univ7={sh7:6.2f}%")
print(
    f"  * Frobenius Sweep 5 <= p <= 1,009 (167 primes): 167/167 (100%) satisfy k_min(p) <= ceil(log_3 p)! F_3(p) > 0 for 166/166 p >= 7 (min={min_f3_ge7[0]:.6f}@p=13, sole dip p=5)"
)
print(
    f"    - Tiers={ {k: (len(v), v[0], v[-1]) for k, v in tiers_1009.items()} } | 40 primes > 729: first 6 ({[r[0] for r in p_gt_729[:6]]}) stay at k=6 (max Tr={max_tr_1009[0]:.6f}@p=761), k=7 starts at p=769, p=1009 Tr_7={frob_1009[-1][3]:.6f}"
)


with tempfile.TemporaryDirectory() as td:
    cp = os.path.join(td, "ha.c")
    sp = os.path.join(td, "ha.so")
    with open(cp, "w") as f:
        f.write(C_HA_SRC)
    subprocess.run(["clang", "-O3", "-march=native", "-shared", "-fPIC", "-o", sp, cp], check=True)
    lib = ctypes.CDLL(sp)
    lib.solve_lo_batch_c.argtypes = [
        ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_double, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p,
    ]
    lib.ladder_600.argtypes = [ctypes.c_void_p, ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p]
    lib.beam_hunt_448.argtypes = [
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
    # [HA2] ROUTE-C [157,003..166,669] -> 500,004 TOTAL CASES! (83,334 MODULI!)
    # =========================================================================
    print("\n[HA2] ROUTE-C [157,003..166,669] (4,834 B=18/E=94 MODULI = 29,004 CASES -> [3..166,669] = 500,004 CASES / 83,334 MOD!)")

    rL_buf = (ctypes.c_double * 2048)()
    rR_buf = (ctypes.c_double * 2048)()
    en_buf = (ctypes.c_double * 2048)()
    lo_buf = (ctypes.c_int32 * 2048)()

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

    def solve_cands_c(cands_gap, k0, alp_f, Ba, Ea, SCALE):
        n = len(cands_gap)
        assert n <= 2048
        for idx, (en, pL, qL, pR, qR, gL, gR, rL, rR) in enumerate(cands_gap):
            rL_buf[idx] = rL
            rR_buf[idx] = rR
            en_buf[idx] = float(en) if en < 100000000 else 1e8
        ks_by_m = {}
        chains_by_m = {}
        for m in (3, 2, 1):
            Dnum = math.ceil(sum(alp_f ** j for j in range(m)) * 100.0)
            assert Dnum * (15000 * (Ba ** 2) * ((Ea + 1) ** 4) + 4) * 1000 < (1 << Ea) * 69314
            lib.solve_lo_batch_c(n, rL_buf, rR_buf, en_buf, c4_global, m, Dnum, lo_buf)
            brs = []
            for idx in range(n):
                lo = lo_buf[idx]
                if lo > 0:
                    en, pL, qL, pR, qR, gL, gR, _, _ = cands_gap[idx]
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
            res = solve_cands_c(conv_gap, k0, alp_f, Ba, Ea, SCALE)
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
        return solve_cands_c(cands_gap, k0, alp_f, Ba, Ea, SCALE)

    MAX_A = 166675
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

    for a in range(157003, 166670, 2):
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
    assert b18_cnt == 4834 and len(over_s60) == 449 and over_s65 == [] and ones == [] and non1 == []
    print("  * Route-C [157,003..166,669] (4,834 B=18/E=94 mod = 29,004 cases -> [3..166,669] = 500,004 CASES / 83,334 MOD!): 0/29,004 non-{1}, 0 {1} (EMPTY!)")
    print(f"    - SCALE65 closure: 4,385/4,834 (90.71%) <= SCALE60; 449/4,834 > SCALE60, closed 0/4,834 > SCALE65 (100%!)")
    print(
        f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {4834-new_p} comp (max_pf={comp_max_pf}); "
        f"max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
    )
    print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:5]]}")

    # =========================================================================
    # [HA3] K = 2..600 CROSSING LADDER & FIRST d = +52 S_{363} WITNESS (448-BIT)
    # =========================================================================
    print("\n[HA3] ANALYTIC 4Z CROSSING LADDER (K = 2..600) & FIRST EXPLICIT d = +52 S_{363} WITNESS (K >= 348)")

    min_o = [0]
    oo = 0
    for t in range(1, 620):
        while (3 ** oo) < (1 << t):
            oo += 1
        min_o.append(oo)

    mo_arr = (ctypes.c_int32 * 620)(*min_o)
    br_arr = (ctypes.c_double * 610)()
    bo_arr = (ctypes.c_int32 * 610)()
    lib.ladder_600(mo_arr, 600, br_arr, bo_arr)

    crossings = {}
    nm = 4
    for K in range(2, 601):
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

    assert {k: v for k, v in crossings.items() if k >= 76} == {
        76: (506, 76.03483, 320), 80: (533, 80.07932, 337),
        84: (560, 84.11408, 354), 88: (585, 88.0611, 370),
    }
    assert round(br_arr[600], 5) == 90.31255 and bo_arr[600] == 379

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
            assert sorted({r % 128 for r in S8 if ((r + 52) % M) in bm}) == [27, 103, 123]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w7 = (ctypes.c_uint64 * 7)()
    lib.beam_hunt_448(416, 1500, 52, 0.0, -1, 348, ctypes.byref(kc), ctypes.byref(oc), w7, ctypes.byref(dpc))
    r1_52 = sum(int(w7[i]) << (64 * i) for i in range(7))
    assert (kc.value, oc.value) == (363, 230)
    assert r1_52 == 6516776564636337523036790092365483026900767617998323937773919039751797807919651789988149800958306041248636571
    assert r1_52 < (1 << 363) and r1_52 % 128 == 27 and r1_52 % 64 == 27 and min_o[363] == 230

    o52_0, v52_0, dc52_0, t52_0 = verify_pair_exact(r1_52, r1_52 + 52, 363)
    o52_a, v52_a, dc52_a, _ = verify_pair_exact((1 << 410) + r1_52, (1 << 410) + r1_52 + 52, 363)
    assert o52_0 == o52_a == 230 and dc52_0 == dc52_a == 52 * (3 ** 230)

    tridecet = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171),
        (28, 189, 206), (32, 216, 228), (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330), (52, 348, 363),
    ]
    mx_t, my_t = sum(d for d, _, _ in tridecet) / 13, sum(k for _, _, k in tridecet) / 13
    slp_t = sum((d - mx_t) * (k - my_t) for d, _, k in tridecet) / sum((d - mx_t) ** 2 for d, _, _ in tridecet)
    int_t = my_t - slp_t * mx_t

    print(f"  * Analytic 4Z Crossing Ladder (K=501..600 via C+exact): {{76: {crossings[76]}, 80: {crossings[80]}, 84: {crossings[84]}, 88: {crossings[88]}}}, K=600=({round(br_arr[600], 5)}, {bo_arr[600]})")
    print("    - Unconditional theorems: d>=76 impossible <=505, d>=80 impossible <=532, d>=84 impossible <=559, d>=88 impossible <=584, d>=92 impossible <=600!")
    print("  * S_8 Lock-In for d=+52 (invariant K=8..16): ONLY 3/128 classes {27,103,123} mod 128 ({27,39,59} mod 64)!")
    print(f"  * First Explicit d=+52 Witness (448>=416-bit Beam w=1.5k, 27 mod 128, K=348 delta={dpc.value:.5f}): r1={r1_52:,d} (<2^363, mod64=27, mod128=27), r2=r1+52!")
    print(f"    - Exact S_363 merge (o=230 == MIN_O[363], c1-c2=52*3^230) verified at off=0 (val={v52_0:,d}) & off=2^410 (val={v52_a:,d}), tails={t52_0}!")
    print(f"  * 4Z Tridecet K_min(d)/d: {[(d, k, round(k/d, 4)) for d, _, k in tridecet]} | OLS ~ {slp_t:.4f}*d + {int_t:.4f} (363/52=6.9808!)")

    # =========================================================================
    # [HA4] m = 129..132 [3..1,001], m = 82, 83 [5..31], & DR [431..449] (<= 250)
    # =========================================================================
    print("\n[HA4] m = 129..132 [3..1,001] (CLOSING m <= 132!), m = 82, 83 [5..31] (CLOSED!), & EXACT DR [431..449] (<= 250)")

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
        (129, [], []),
        (130, [("181x+1", 975, 2, (27, 611)), ("181x+1", 975, 2, (35, 99))], [("5x+1", 325, 2)]),
        (131, [], []),
        (132, [("181x+1", 990, 2, (27, 611)), ("181x+1", 990, 2, (35, 99))], [("5x+1", 330, 2)]),
    ):
        mb, bg, pr, sb, f1, x1 = census_m_c(m_val, range(3, 1002, 2), check_x1=True)
        assert pr == [] and sb == exp_sub and f1 == 4 and x1 == exp_x1
        extra = "sub=[], fixed1_k0=4, x0=1=[]" if not exp_sub else f"sub=2: 2x 181x+1 2-cyc, fixed1_k0=4, x0=1={exp_x1[0]}"
        print(f"  * m={m_val} [3..1,001] (500 mod = 1,000 signs): max_B_min={mb}, B>1={bg}/1,000, 0 prim {m_val}-cycles ({extra})")

    mb82, bg82, p82, s82, f82, _ = census_m_c(82, range(5, 32, 2))
    mb83, bg83, p83, s83, f83, _ = census_m_c(83, range(5, 32, 2))
    assert p82 == s82 == [] and f82 == 0 and p83 == s83 == [] and f83 == 0
    print(f"  * m=82 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb82}, B>1={bg82}/28, 0 prim 82-cycles (sub=[], 0 {{1}})")
    print(f"  * m=83 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb83}, B>1={bg83}/28, 0 prim 83-cycles (sub=[], 0 {{1}})")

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

    for a_val in range(431, 450, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        print(
            f"  * DR ({a_val}x+-1 <=250): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; "
            f"{lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY"
        )

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT HA ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
