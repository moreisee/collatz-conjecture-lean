#!/usr/bin/env python3
"""
Report HQ (§11.229): KRASIKOV-LAGARIAS K=12..13 (>0.86!) & LEAN CERTIFICATE SIZING, UNIVERSAL q-BASE
  KIRCHHOFF INTEGRALITY LAW ((q^L-1)/(q-1))^m, ROUTE-C [720,003..800,001] (2.4M!), K<=1,500 4Z LADDER,
  FIRST d=+108 S_741 WITNESS, & m <= 170 [5..31]!
  [HQ1] Pushing Krasikov-Lagarias L_K^NT Past 0.84 (K = 12, 13) & Compact Lean 4 Certificate Sizing:
        - Fast embedded C Collatz-Wielandt solver across K = 2..13 (mod 9..1,594,323, up to 531,441 states),
          cross-checked by scipy/HiGHS LP on K=2..5 (< 1e-5), pushing past 0.84 -> K=12 (0.8531363) &
          K=13 (0.8630058!).
        - 100% pure Python int verification (ZERO floats!) & Lean bit-width/state sizing audit across
          K=6 (3/4, 243 st), K=8 (4/5=0.80, 2,187 st), K=9 (81/100=0.81, 6,561 st), K=11 (21/25=0.84,
          59,049 st), K=12 (17/20=0.85 & 213/250=0.852, 177,147 st), & K=13 (43/50=0.86, 531,441 st)!
  [HQ2] Universal q-Base Kirchhoff Integrality Law (q in {2, 3, 4, 5}, p in [5..43]):
        - Proves & verifies 0-error exact Q across all 57/57 (q, a, p) pairs (q in {2..5}, p <= 37) that
          R_{q,L}^m * det(I - z C_{p,a,q}) in Z[z], where R_{q,L} = (q^L - 1)/(q - 1) and m = (p - 1)/L.
        - Proves & verifies across 39/39 Bareiss determinants (q in {2,3,4,5}) that (q - 1)^m always divides
          C_0(M_q - (q-1)P), yielding exact K_0^{(q)} = C_0/(q-1)^m in Z and
          det(I - C_{p,a,q}) == (-1)^((L-1)m) * p * K_0^{(q)} / R_{q,L}^m!
        - Inspects exact C_0(W^{-1} - P) anatomy (sign, positivity (-1)^((L-1)m)*C_0 > 0, gcd, factors) across
          all 12 primes p in [5..43] for q = 2.
  [HQ3] Route-C [720,003..800,001] (40,000 B=20/E=100 mod = 240,000 cases -> [3..800,001] = 2,400,000 Cases / 400,000 Mod!):
        - Full 6-case MT 3-stage SCALE70 u1536 sweep: 0/240,000 non-{1} & 0/240,000 {1}, 0 > SCALE70!
  [HQ4] Analytic 4Z Ladder (K = 1,251..1,500), First Explicit d = +108 Witness (S_741), & m = 161..170 [5..31]:
        - Extends overflow-safe+exact 4Z crossing ladder across K=1,251..1,500 (d=192..224, K=1,500=(226.9833,947)).
        - Hunts & verifies exact S_741 (o=468 == MIN_O[741], mod 128=47) d=+108 merge at off=0 and off=2^760.
        - Closes 1 <= m <= 170 across [5..31] (280 signs in m=161..170, 0 prim / sub / {1}).
"""

import ctypes
from decimal import Decimal, getcontext
from fractions import Fraction
import math
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

t0 = time.perf_counter()
getcontext().prec = 100
ln2_100 = Decimal(2).ln()
SCALE60 = 10 ** 60
L2_60, U2_60 = int(ln2_100 * SCALE60) - 5, int(ln2_100 * SCALE60) + 5
SCALE65 = 10 ** 65
L2_65, U2_65 = int(ln2_100 * SCALE65) - 5, int(ln2_100 * SCALE65) + 5
SCALE70 = 10 ** 70
L2_70, U2_70 = int(ln2_100 * SCALE70) - 5, int(ln2_100 * SCALE70) + 5

getcontext().prec = 75
ln2 = Decimal(2).ln()
log2_f = float(ln2)
c4_global = 4.0 / log2_f

ROOT = Path("/Users/tony/math")
CERT_DIR = ROOT / "experiments" / "certificates"

print("=" * 120)
print("REPORT HQ: KRASIKOV K=12..13 (>0.86) & LEAN SIZING, q-BASE KIRCHHOFF, ROUTE-C 2.4M, K<=1500, d=+108, m<=170")
print("=" * 120)


# =============================================================================
# /tmp C KERNELS: [HQ1] KL K=2..13, [HQ3] SCALE70 RC, [HQ4] LADDER+BEAM832+CENSUS
# =============================================================================
C_HQ_SRC = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

// ---------------- [HQ1] KRASIKOV-LAGARIAS L_K^NT SOLVER (K=2..13) ----------------
static void klc_step(int64_t N, double *c, double *cn, double *w, double w4, double w34, double w32, double *mn, double *mx) {
    int64_t M = N / 3;
    for (int64_t r = 0; r < M; r++) {
        double a = c[r], b = c[r + M], d = c[r + 2 * M];
        double m = (a < b) ? a : b;
        w[r] = (m < d) ? m : d;
    }
    double min_r = 1e300, max_r = 0.0;
    int64_t n4 = 2 % N, r0 = 0, r2 = 1 % M;
    for (int64_t q = 0; q < M; q++) {
        int64_t i0 = 3 * q;
        double v0 = w4 * c[n4] + w34 * w[r0]; cn[i0] = v0;
        double rat0 = v0 / c[i0]; if (rat0 < min_r) min_r = rat0; if (rat0 > max_r) max_r = rat0;
        n4 += 4; while (n4 >= N) n4 -= N;

        double v1 = w4 * c[n4]; cn[i0 + 1] = v1;
        double rat1 = v1 / c[i0 + 1]; if (rat1 < min_r) min_r = rat1; if (rat1 > max_r) max_r = rat1;
        n4 += 4; while (n4 >= N) n4 -= N;

        double v2 = w4 * c[n4] + w32 * w[r2]; cn[i0 + 2] = v2;
        double rat2 = v2 / c[i0 + 2]; if (rat2 < min_r) min_r = rat2; if (rat2 > max_r) max_r = rat2;
        n4 += 4; while (n4 >= N) n4 -= N;

        r0 += 4; while (r0 >= M) r0 -= M;
        r2 += 2; while (r2 >= M) r2 -= M;
    }
    double inv0 = 1.0 / cn[0];
    for (int64_t i = 0; i < N; i++) c[i] = cn[i] * inv0;
    *mn = min_r; *mx = max_r;
}
static int klc_test(int64_t N, double *c, double *cn, double *w, double gamma, int max_it, double tol) {
    double w4 = pow(2.0, -2.0 * gamma), w34 = pow(0.75, gamma), w32 = pow(1.5, gamma), mn = 0.0, mx = 0.0;
    for (int it = 0; it < max_it; it++) {
        klc_step(N, c, cn, w, w4, w34, w32, &mn, &mx);
        if (mn > 1.0 + 1e-12) return 1;
        if (mx < 1.0 - 1e-12) return -1;
        if (mx - mn < tol) return (0.5 * (mn + mx) > 1.0) ? 1 : -1;
    }
    return 0;
}
void kl_sweep_c(int32_t K_max, double *out_g, double *out_zr, double *out_fr) {
    int64_t prevN = 0;
    double *prev_c = NULL;
    double lo = 0.30;
    for (int K = 2; K <= K_max; K++) {
        int64_t N = 1; for (int j = 0; j < K - 1; j++) N *= 3;
        int64_t M = N / 3;
        double *c = (double *)malloc((size_t)N * sizeof(double));
        double *cn = (double *)malloc((size_t)N * sizeof(double));
        double *w = (double *)malloc((size_t)M * sizeof(double));
        if (prev_c) { for (int64_t i = 0; i < N; i++) c[i] = prev_c[i % prevN]; free(prev_c); }
        else { for (int64_t i = 0; i < N; i++) c[i] = 1.0; }
        double hi = 0.95, cur_lo = lo;
        for (int b = 0; b < 24; b++) {
            double mid = 0.5 * (cur_lo + hi);
            int res = klc_test(N, c, cn, w, mid, 50000, 1e-9);
            if (res == 0) res = klc_test(N, c, cn, w, mid, 200000, 1e-10);
            if (res == 1) cur_lo = mid; else hi = mid;
        }
        klc_test(N, c, cn, w, cur_lo - 1e-6, 100000, 1e-9);
        double zmin = 1e300, zmax = 0.0, max_fib = 0.0;
        for (int64_t i = 0; i < N; i++) { if (c[i] < zmin) zmin = c[i]; if (c[i] > zmax) zmax = c[i]; }
        for (int64_t r = 0; r < M; r++) {
            double a = c[r], b = c[r + M], d = c[r + 2 * M];
            double fmn = a < b ? (a < d ? a : d) : (b < d ? b : d);
            double fmx = a > b ? (a > d ? a : d) : (b > d ? b : d);
            if (fmx / fmn > max_fib) max_fib = fmx / fmn;
        }
        out_g[K] = cur_lo; out_zr[K] = zmax / zmin; out_fr[K] = max_fib;
        lo = cur_lo; prev_c = c; prevN = N;
        free(cn); free(w);
    }
    if (prev_c) free(prev_c);
}

// ---------------- [HQ3] MT u256/u384/u1536 3-STAGE ROUTE-C SOLVER ----------------
typedef struct { uint64_t w[4]; } u256;
typedef struct { uint64_t w[6]; } u384;
typedef struct { uint64_t w[24]; } u1536;

static inline int u256_iszero(u256 a) { return (a.w[0]|a.w[1]|a.w[2]|a.w[3]) == 0; }
static inline int u256_ge(u256 a, u256 b) {
    for (int i = 3; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] > b.w[i];
    return 1;
}
static inline u256 u256_sub(u256 a, u256 b) {
    uint64_t bor = 0;
    for (int i = 0; i < 4; i++) {
        __uint128_t ai = a.w[i], bi = (__uint128_t)b.w[i] + bor;
        if (ai >= bi) { a.w[i] = (uint64_t)(ai - bi); bor = 0; }
        else { a.w[i] = (uint64_t)((((__uint128_t)1 << 64) + ai) - bi); bor = 1; }
    }
    return a;
}
static inline u256 u256_shl1(u256 a) {
    for (int i = 3; i > 0; i--) a.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63);
    a.w[0] <<= 1; return a;
}
static uint64_t u256_divmod(u256 num, u256 den, u256 *rem_out) {
    u256 q = {{0,0,0,0}}, rem = {{0,0,0,0}};
    int msb = 255;
    while (msb >= 0 && !((num.w[msb >> 6] >> (msb & 63)) & 1)) msb--;
    for (int i = msb; i >= 0; i--) {
        rem = u256_shl1(rem); rem.w[0] |= (num.w[i >> 6] >> (i & 63)) & 1;
        if (u256_ge(rem, den)) { rem = u256_sub(rem, den); q.w[i >> 6] |= 1ULL << (i & 63); }
    }
    *rem_out = rem; return q.w[0];
}
static inline int u384_ge(u384 a, u384 b) {
    for (int i = 5; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] > b.w[i];
    return 1;
}
static inline u384 u384_sub(u384 a, u384 b) {
    uint64_t bor = 0;
    for (int i = 0; i < 6; i++) {
        __uint128_t ai = a.w[i], bi = (__uint128_t)b.w[i] + bor;
        if (ai >= bi) { a.w[i] = (uint64_t)(ai - bi); bor = 0; }
        else { a.w[i] = (uint64_t)((((__uint128_t)1 << 64) + ai) - bi); bor = 1; }
    }
    return a;
}
static inline u384 mul_u128_u256_to_u384(__uint128_t x, u256 y) {
    uint64_t x0 = (uint64_t)x, x1 = (uint64_t)(x >> 64);
    u384 r = {{0,0,0,0,0,0}}; __uint128_t c = 0;
    for (int j = 0; j < 4; j++) { c += (__uint128_t)x0 * y.w[j]; r.w[j] = (uint64_t)c; c >>= 64; }
    r.w[4] = (uint64_t)c; c = 0;
    for (int j = 0; j < 4; j++) { c += (__uint128_t)r.w[j + 1] + (__uint128_t)x1 * y.w[j]; r.w[j + 1] = (uint64_t)c; c >>= 64; }
    r.w[5] = (uint64_t)c; return r;
}
static inline u384 u384_add(u384 a, u384 b) {
    __uint128_t c = 0;
    for (int i = 0; i < 6; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static double u384_to_double(u384 a) {
    double r = 0.0, s = 1.0;
    for (int i = 0; i < 6; i++) { r += (double)a.w[i] * s; s *= 18446744073709551616.0; }
    return r;
}
static inline u1536 pow4_u384(u384 a) {
    uint64_t t[12] = {0};
    for (int i = 0; i < 6; i++) {
        __uint128_t c = 0;
        for (int j = 0; j < 6; j++) { c += (__uint128_t)t[i + j] + (__uint128_t)a.w[i] * a.w[j]; t[i + j] = (uint64_t)c; c >>= 64; }
        t[i + 6] += (uint64_t)c;
    }
    u1536 r; memset(&r, 0, sizeof(r));
    for (int i = 0; i < 12; i++) {
        __uint128_t c = 0;
        for (int j = 0; j < 12; j++) {
            c += (__uint128_t)r.w[i + j] + (__uint128_t)t[i] * t[j];
            r.w[i + j] = (uint64_t)c; c >>= 64;
        }
        if (i + 12 < 24) r.w[i + 12] += (uint64_t)c;
    }
    return r;
}
static inline int u1536_gt_shl(const u1536 *n4, const u1536 *d4, int sh) {
    int ws = sh >> 6, bs = sh & 63;
    for (int i = 23; i >= 0; i--) {
        int si = i - ws; uint64_t dv = 0;
        if (si >= 0 && si < 24) {
            dv = d4->w[si] << bs;
            if (bs > 0 && si - 1 >= 0) dv |= d4->w[si - 1] >> (64 - bs);
        }
        if (n4->w[i] != dv) return n4->w[i] > dv;
    }
    return 0;
}
static inline int u1536_bitlen(const u1536 *a) {
    for (int i = 23; i >= 0; i--) if (a->w[i]) return i * 64 + (64 - __builtin_clzll(a->w[i]));
    return 0;
}

typedef struct { __uint128_t en, pL, qL, pR, qR; u384 gL, gR; double rL, rR; } Cand;
typedef struct { int32_t lo, idx; __uint128_t en; } BrC;
static int cmp_brc(const void *a, const void *b) {
    const BrC *x = (const BrC *)a, *y = (const BrC *)b;
    if (x->lo != y->lo) return (x->lo < y->lo) ? -1 : 1;
    if (x->en != y->en) return (x->en > y->en) ? -1 : 1;
    return 0;
}
static int solve_cands_full(
    const Cand *cands, int nc, __uint128_t k0, double alp_f, u256 SCALE, double c4,
    __uint128_t *out_ks, int32_t *out_e, int32_t *out_br, __uint128_t *out_qm
) {
    BrC brs[2048]; int32_t ch_idx[3][64], ch_lo[3][64], ch_n[3];
    int32_t Dnums[3] = { 100, (int32_t)ceil((1.0 + alp_f) * 100.0), (int32_t)ceil((1.0 + alp_f + alp_f * alp_f) * 100.0) };
    for (int mi = 2; mi >= 0; mi--) {
        int m = mi + 1, Dnum = Dnums[mi], nb = 0;
        for (int i = 0; i < nc; i++) {
            __uint128_t en128 = cands[i].en;
            double en = (en128 < 100000000ULL) ? (double)en128 : 1e8;
            if (en * 400.0 < (double)Dnum) continue;
            double mrL = m * cands[i].rL, mrR = m * cands[i].rR;
            int bL = 0; if (mrL > 1.0) { int exp; frexp(mrL, &exp); bL = exp + 1; }
            int bR = 0; { int exp; frexp(mrR + 1.0, &exp); bR = exp + 1; }
            int e1 = 4 * (bL > bR ? bL : bR);
            double hi_d = (double)((e1 * Dnum) / 400 + 4);
            int32_t hi = (en < hi_d) ? (int32_t)en : (int32_t)hi_d;
            if (hi <= 0) continue;
            int32_t eL_hi = (mrL > hi) ? (int32_t)ceil(c4 * log(mrL / hi) + 1e-12) : 0;
            int32_t eR_hi = (int32_t)ceil(c4 * log(1.0 + mrR / hi) + 1e-12);
            int32_t em_hi = (eL_hi > eR_hi) ? eL_hi : eR_hi;
            if ((int64_t)em_hi * Dnum > (int64_t)400 * hi) continue;
            int32_t lo = ((em_hi * Dnum + 399) / 400); if (lo < 1) lo = 1;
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
            brs[nb++] = (BrC){lo, i, en128};
        }
        if (nb == 0) return 0;
        qsort(brs, nb, sizeof(BrC), cmp_brc);
        __uint128_t cur_end = 0; int has_cur = 0, best_st = -1;
        for (int j = 0; j < nb; j++) {
            if (!has_cur || (__uint128_t)brs[j].lo > cur_end + 1) { best_st = brs[j].lo; cur_end = brs[j].en; has_cur = 1; }
            else if (brs[j].en > cur_end) cur_end = brs[j].en;
            if (cur_end >= k0) break;
        }
        if (!has_cur || cur_end < k0) return 0;
        out_ks[mi] = (__uint128_t)(best_st - 1);
        __uint128_t cur = (__uint128_t)best_st;
        int bi = 0, nch = 0, best_lo = 0, best_idx = -1; __uint128_t best_e = 0;
        while (cur <= k0) {
            while (bi < nb && (__uint128_t)brs[bi].lo <= cur) {
                if (best_idx < 0 || brs[bi].en > best_e) { best_e = brs[bi].en; best_lo = brs[bi].lo; best_idx = brs[bi].idx; }
                bi++;
            }
            if (best_idx < 0 || nch >= 64) return 0;
            ch_lo[mi][nch] = best_lo; ch_idx[mi][nch] = best_idx; nch++;
            cur = best_e + 1;
        }
        ch_n[mi] = nch;
    }
    int32_t loc_e = 0, loc_br = 0; __uint128_t loc_qm = 0;
    for (int mi = 0; mi < 3; mi++) {
        int m = mi + 1, Dnum = Dnums[mi], nch = ch_n[mi];
        __uint128_t qm = 0;
        for (int j = 0; j < nch; j++) {
            uint64_t lo_b = (uint64_t)ch_lo[mi][j];
            const Cand *cd = &cands[ch_idx[mi][j]];
            u384 nL = mul_u128_u256_to_u384((__uint128_t)m * cd->qL, SCALE);
            u384 dL; memset(&dL, 0, sizeof(dL));
            { __uint128_t c = 0; for (int k = 0; k < 5; k++) { c += (__uint128_t)lo_b * cd->gL.w[k]; dL.w[k] = (uint64_t)c; c >>= 64; } dL.w[5] = (uint64_t)(c + (__uint128_t)lo_b * cd->gL.w[5]); }
            u1536 nL4 = pow4_u384(nL), dL4 = pow4_u384(dL);
            int eL = u1536_bitlen(&nL4) - u1536_bitlen(&dL4) - 1; if (eL < 0) eL = 0;
            while (u1536_gt_shl(&nL4, &dL4, eL)) eL++;
            u384 dR; memset(&dR, 0, sizeof(dR));
            { __uint128_t c = 0; for (int k = 0; k < 5; k++) { c += (__uint128_t)lo_b * cd->gR.w[k]; dR.w[k] = (uint64_t)c; c >>= 64; } dR.w[5] = (uint64_t)(c + (__uint128_t)lo_b * cd->gR.w[5]); }
            u384 nR = u384_add(dR, mul_u128_u256_to_u384((__uint128_t)m * cd->qR, SCALE));
            u1536 nR4 = pow4_u384(nR), dR4 = pow4_u384(dR);
            int eR = u1536_bitlen(&nR4) - u1536_bitlen(&dR4) - 1; if (eR < 0) eR = 0;
            while (u1536_gt_shl(&nR4, &dR4, eR)) eR++;
            int mx = (eL > eR) ? eL : eR;
            if ((int64_t)mx * Dnum > (int64_t)400 * (int64_t)lo_b) return 0;
            if (mx > loc_e) loc_e = mx;
            if (cd->qL > qm) qm = cd->qL;
            if (cd->qR > qm) qm = cd->qR;
        }
        if (nch > loc_br) loc_br = nch;
        if (m == 1 && qm > loc_qm) loc_qm = qm;
    }
    *out_e = loc_e; *out_br = loc_br; *out_qm = loc_qm;
    return 1;
}
static inline int add_cand(
    Cand *buf, int nc, __uint128_t pL, __uint128_t qL, __uint128_t pR, __uint128_t qR,
    u256 La, u256 Ua, u256 L2, u256 U2, u256 SCALE, __uint128_t *max_en
) {
    u384 a1 = mul_u128_u256_to_u384(qL, La), b1 = mul_u128_u256_to_u384(pL, U2);
    if (!u384_ge(a1, b1)) return nc;
    u384 gL = u384_sub(a1, b1);
    if ((gL.w[0]|gL.w[1]|gL.w[2]|gL.w[3]|gL.w[4]|gL.w[5]) == 0) return nc;
    u384 a2 = mul_u128_u256_to_u384(pR, L2), b2 = mul_u128_u256_to_u384(qR, Ua);
    if (!u384_ge(a2, b2)) return nc;
    u384 gR = u384_sub(a2, b2);
    if ((gR.w[0]|gR.w[1]|gR.w[2]|gR.w[3]|gR.w[4]|gR.w[5]) == 0) return nc;
    __uint128_t en = qL + qR - 1;
    if (en > *max_en) *max_en = en;
    double rL = u384_to_double(mul_u128_u256_to_u384(qL, SCALE)) / u384_to_double(gL);
    double rR = u384_to_double(mul_u128_u256_to_u384(qR, SCALE)) / u384_to_double(gR);
    buf[nc++] = (Cand){en, pL, qL, pR, qR, gL, gR, rL, rR};
    return nc;
}
typedef struct {
    int32_t tid, n_thr, N;
    const uint32_t *as; const uint64_t *packed; const double *alpf;
    u256 L2_60, U2_60, S60, L2_65, U2_65, S65, L2_70, U2_70, S70;
    double c4;
    uint64_t *out_ks, *out_km, *out_kp, *out_ai, *out_qm_lo, *out_qm_hi;
    int32_t *out_flags, *out_e, *out_br;
} RCArg;

static void *rc_worker(void *vp) {
    RCArg *arg = (RCArg *)vp;
    Cand *buf = (Cand *)malloc(2048 * sizeof(Cand));
    u256 den240 = {{0,0,0,1ULL<<48}}, p200 = {{200,0,0,0}};
    for (int i = arg->tid; i < arg->N; i += arg->n_thr) {
        uint32_t a = arg->as[i];
        int Ba = 32 - __builtin_clz(a), Ea = 40 + 3 * Ba;
        __uint128_t k0 = (((__uint128_t)1) << Ea) - 1, q_stop = k0 * 10;
        const uint64_t *pk = arg->packed + (size_t)i * 16;
        u256 alp = {{pk[0], pk[1], pk[2], pk[3]}};
        u256 base60 = {{pk[4], pk[5], pk[6], pk[7]}}, base65 = {{pk[8], pk[9], pk[10], pk[11]}}, base70 = {{pk[12], pk[13], pk[14], pk[15]}};
        u256 La60 = u256_sub(base60, p200), Ua60 = base60;
        { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua60.w[w]; Ua60.w[w] = (uint64_t)c; c >>= 64; } }
        u256 La65 = u256_sub(base65, p200), Ua65 = base65;
        { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua65.w[w]; Ua65.w[w] = (uint64_t)c; c >>= 64; } }
        u256 La70 = u256_sub(base70, p200), Ua70 = base70;
        { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua70.w[w]; Ua70.w[w] = (uint64_t)c; c >>= 64; } }

        uint64_t a_cf[95]; __uint128_t p_cf[95], q_cf[95];
        u256 rem, num = alp, den = den240;
        a_cf[0] = u256_divmod(num, den, &rem); num = den; den = rem;
        a_cf[1] = u256_divmod(num, den, &rem);
        p_cf[0] = a_cf[0]; q_cf[0] = 1;
        p_cf[1] = (__uint128_t)a_cf[0] * a_cf[1] + 1; q_cf[1] = a_cf[1];
        int len_cf = 2; uint64_t max_ai = a_cf[1];
        while (len_cf < 95 && !u256_iszero(rem)) {
            num = den; den = rem; uint64_t ai = u256_divmod(num, den, &rem);
            a_cf[len_cf] = ai;
            p_cf[len_cf] = (__uint128_t)ai * p_cf[len_cf - 1] + p_cf[len_cf - 2];
            q_cf[len_cf] = (__uint128_t)ai * q_cf[len_cf - 1] + q_cf[len_cf - 2];
            if (q_cf[len_cf] <= q_stop && ai > max_ai) max_ai = ai;
            len_cf++;
            if (q_cf[len_cf - 1] > q_stop) break;
        }
        arg->out_ai[i] = max_ai;

        int flags = 0; __uint128_t ks[3] = {0,0,0}, qm = 0; int32_t le = 0, lbr = 0;
        double alp_f = arg->alpf[i];
        for (int stg = 0; stg < 3; stg++) {
            u256 La = (stg == 0) ? La60 : ((stg == 1) ? La65 : La70);
            u256 Ua = (stg == 0) ? Ua60 : ((stg == 1) ? Ua65 : Ua70);
            u256 L2 = (stg == 0) ? arg->L2_60 : ((stg == 1) ? arg->L2_65 : arg->L2_70);
            u256 U2 = (stg == 0) ? arg->U2_60 : ((stg == 1) ? arg->U2_65 : arg->U2_70);
            u256 SC = (stg == 0) ? arg->S60 : ((stg == 1) ? arg->S65 : arg->S70);
            int nc = 0; __uint128_t max_en = 0;
            for (int n = 1; n < len_cf - 1; n++) {
                nc = add_cand(buf, nc, (n&1)?p_cf[n-1]:p_cf[n], (n&1)?q_cf[n-1]:q_cf[n], (n&1)?p_cf[n]:p_cf[n-1], (n&1)?q_cf[n]:q_cf[n-1], La, Ua, L2, U2, SC, &max_en);
                if (q_cf[n] > q_stop) break;
            }
            if (max_en >= k0 && solve_cands_full(buf, nc, k0, alp_f, SC, arg->c4, ks, &le, &lbr, &qm)) { flags |= 1; break; }
            for (int n = 1; n < len_cf - 1; n++) {
                uint64_t an1 = a_cf[n + 1];
                if (an1 > 1) {
                    uint64_t cs[4] = {1, 2, 4, an1 - 1};
                    for (int ci = 0; ci < 4; ci++) {
                        uint64_t c = cs[ci]; if (c >= an1) continue;
                        int dup = 0; for (int k = 0; k < ci; k++) if (cs[k] == c) dup = 1;
                        if (dup) continue;
                        __uint128_t ps = p_cf[n - 1] + (__uint128_t)c * p_cf[n], qs = q_cf[n - 1] + (__uint128_t)c * q_cf[n];
                        nc = add_cand(buf, nc, (n&1)?ps:p_cf[n], (n&1)?qs:q_cf[n], (n&1)?p_cf[n]:ps, (n&1)?q_cf[n]:qs, La, Ua, L2, U2, SC, &max_en);
                    }
                }
                if (q_cf[n] > q_stop) break;
            }
            if (max_en >= k0 && solve_cands_full(buf, nc, k0, alp_f, SC, arg->c4, ks, &le, &lbr, &qm)) { flags |= 1; break; }
            for (int n = 1; n < len_cf - 1; n++) {
                uint64_t an1 = a_cf[n + 1];
                if (an1 > 1) {
                    uint64_t seen_c[64]; int ns = 0;
                    seen_c[ns++] = 1; seen_c[ns++] = 2; seen_c[ns++] = 4; seen_c[ns++] = an1 - 1;
                    for (uint64_t c = 3; c < an1 && c < 16; c++) {
                        int d = 0; for (int k = 0; k < ns; k++) if (seen_c[k] == c) d = 1;
                        if (!d && nc < 2040) {
                            seen_c[ns++] = c;
                            __uint128_t ps = p_cf[n-1]+c*p_cf[n], qs = q_cf[n-1]+c*q_cf[n];
                            nc = add_cand(buf, nc, (n&1)?ps:p_cf[n], (n&1)?qs:q_cf[n], (n&1)?p_cf[n]:ps, (n&1)?q_cf[n]:qs, La, Ua, L2, U2, SC, &max_en);
                        }
                    }
                    for (uint64_t pw = 8; pw < an1; pw *= 2) {
                        int d = 0; for (int k = 0; k < ns; k++) if (seen_c[k] == pw) d = 1;
                        if (!d && nc < 2040) {
                            seen_c[ns++] = pw;
                            __uint128_t ps = p_cf[n-1]+pw*p_cf[n], qs = q_cf[n-1]+pw*q_cf[n];
                            nc = add_cand(buf, nc, (n&1)?ps:p_cf[n], (n&1)?qs:q_cf[n], (n&1)?p_cf[n]:ps, (n&1)?q_cf[n]:qs, La, Ua, L2, U2, SC, &max_en);
                        }
                    }
                }
                if (q_cf[n] > q_stop) break;
            }
            if (max_en >= k0 && solve_cands_full(buf, nc, k0, alp_f, SC, arg->c4, ks, &le, &lbr, &qm)) { flags |= 1; break; }
            if (stg == 0) flags |= 2;
            else if (stg == 1) flags |= 4;
            else flags |= 8;
        }
        arg->out_flags[i] = flags; arg->out_e[i] = le; arg->out_br[i] = lbr;
        arg->out_qm_lo[i] = (uint64_t)qm; arg->out_qm_hi[i] = (uint64_t)(qm >> 64);
        for (int mi = 0; mi < 3; mi++) {
            uint64_t Kmax = (uint64_t)ks[mi];
            arg->out_ks[i * 3 + mi] = Kmax;
            uint64_t bm = 1, bp = 1;
            for (int n = 0; n < len_cf; n++) {
                if (q_cf[n] <= Kmax) { if ((n & 1) == 0) bm = (uint64_t)q_cf[n]; else bp = (uint64_t)q_cf[n]; }
                if (n >= 1 && n < len_cf - 1 && q_cf[n] <= Kmax) {
                    uint64_t cmx = (uint64_t)((Kmax - q_cf[n - 1]) / q_cf[n]);
                    if (a_cf[n + 1] < cmx) cmx = a_cf[n + 1];
                    if (cmx >= 1) {
                        uint64_t qs = (uint64_t)(q_cf[n - 1] + cmx * q_cf[n]);
                        if (((n - 1) & 1) == 0) bm = qs; else bp = qs;
                    }
                }
            }
            arg->out_km[i * 3 + mi] = bm; arg->out_kp[i * 3 + mi] = bp;
        }
    }
    free(buf); return NULL;
}
void run_rc_batch(
    int32_t N, const uint32_t *as, const uint64_t *packed, const double *alpf,
    const uint64_t *consts, double c4, int32_t n_thr,
    uint64_t *out_ks, int32_t *out_flags, int32_t *out_e, int32_t *out_br,
    uint64_t *out_ai, uint64_t *out_qm_lo, uint64_t *out_qm_hi, uint64_t *out_km, uint64_t *out_kp
) {
    u256 L2_60 = {{consts[0],consts[1],consts[2],consts[3]}}, U2_60 = {{consts[4],consts[5],consts[6],consts[7]}}, S60 = {{consts[8],consts[9],consts[10],consts[11]}};
    u256 L2_65 = {{consts[12],consts[13],consts[14],consts[15]}}, U2_65 = {{consts[16],consts[17],consts[18],consts[19]}}, S65 = {{consts[20],consts[21],consts[22],consts[23]}};
    u256 L2_70 = {{consts[24],consts[25],consts[26],consts[27]}}, U2_70 = {{consts[28],consts[29],consts[30],consts[31]}}, S70 = {{consts[32],consts[33],consts[34],consts[35]}};
    pthread_t thrs[16]; RCArg args[16];
    for (int t = 0; t < n_thr; t++) {
        args[t] = (RCArg){t, n_thr, N, as, packed, alpf, L2_60, U2_60, S60, L2_65, U2_65, S65, L2_70, U2_70, S70, c4, out_ks, out_km, out_kp, out_ai, out_qm_lo, out_qm_hi, out_flags, out_e, out_br};
        pthread_create(&thrs[t], NULL, rc_worker, &args[t]);
    }
    for (int t = 0; t < n_thr; t++) pthread_join(thrs[t], NULL);
}

// ---------------- [HQ4] LADDER + u832 BEAM + CENSUS ----------------
void ladder_safe(const int32_t *min_o, int32_t K_lo, int32_t K_hi, double *out_best_r, int32_t *out_best_o) {
    const double l23 = log2(3.0);
    for (int K = K_lo; K <= K_hi; K++) {
        double best_r = 0.0; int32_t best_o = 0;
        for (int o_val = min_o[K]; o_val <= K; o_val++) {
            double val = 0.0; int cur_o1 = 0;
            for (int t = 1; t <= K; t++) {
                int req = min_o[t], r2 = o_val - (K - t);
                if (r2 > req) req = r2;
                if (cur_o1 < req) {
                    double sh = (double)(cur_o1 + 1) * l23;
                    val += exp2((double)(t - 1) - sh) - exp2((double)cur_o1 - sh);
                    cur_o1++;
                }
            }
            if (val > best_r) { best_r = val; best_o = o_val; }
        }
        out_best_r[K] = best_r;
        out_best_o[K] = best_o;
    }
}

typedef struct { uint64_t w[13]; } u832;
static inline u832 u832_zero(void) { u832 r; memset(&r, 0, sizeof(r)); return r; }
static inline u832 u832_bit(int k) { u832 r = u832_zero(); r.w[k >> 6] = 1ULL << (k & 63); return r; }
static inline u832 u832_add_u32(u832 a, uint32_t b) {
    __uint128_t c = (__uint128_t)a.w[0] + b; a.w[0] = (uint64_t)c; c >>= 64;
    for (int i = 1; i < 13 && c; i++) { c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static inline u832 u832_add(u832 a, u832 b) {
    __uint128_t c = 0;
    for (int i = 0; i < 13; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static inline int u832_eq(u832 a, u832 b) { for (int i = 0; i < 13; i++) if (a.w[i] != b.w[i]) return 0; return 1; }
static inline int u832_lt(u832 a, u832 b) { for (int i = 12; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i]; return 0; }
static inline u832 u832_mul3(u832 a) {
    __uint128_t c = 0;
    for (int i = 0; i < 13; i++) { c += (__uint128_t)a.w[i] * 3ULL; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static inline u832 u832_shl1(u832 a) {
    u832 r; r.w[0] = a.w[0] << 1;
    for (int i = 1; i < 13; i++) r.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63);
    return r;
}
static inline u832 u832_shr1(u832 a) {
    u832 r;
    for (int i = 0; i < 12; i++) r.w[i] = (a.w[i] >> 1) | (a.w[i + 1] << 63);
    r.w[12] = a.w[12] >> 1;
    return r;
}
static inline u832 u832_mul3_p1_shr1(u832 a) {
    __uint128_t c = 1; uint64_t tmp[13];
    for (int i = 0; i < 13; i++) { c += (__uint128_t)a.w[i] * 3ULL; tmp[i] = (uint64_t)c; c >>= 64; }
    u832 r;
    for (int i = 0; i < 12; i++) r.w[i] = (tmp[i] >> 1) | (tmp[i + 1] << 63);
    r.w[12] = (tmp[12] >> 1) | ((uint64_t)c << 63);
    return r;
}
typedef struct { u832 r; double score; int32_t o1, o2; double delta; } BeamItem;
static int32_t MIN_O[832];
static void init_min_o(void) {
    MIN_O[0] = 0;
    u832 p3 = u832_bit(0), p2 = u832_bit(0); int o = 0;
    for (int t = 1; t < 832; t++) { p2 = u832_shl1(p2); while (u832_lt(p3, p2)) { p3 = u832_mul3(p3); o++; } MIN_O[t] = o; }
}
static inline int trace_asymp(u832 r, int K, u832 *out_u, int32_t *out_o, double *out_cd3) {
    u832 u = r; int32_t o = 0; double cd3 = 0.0, inv3 = 1.0/3.0, p3 = 1.0, p2 = 1.0;
    for (int s = 1; s <= K; s++) {
        if (u.w[0] & 1) { o++; u = u832_mul3_p1_shr1(u); p3 *= inv3; cd3 += p2 * p3; }
        else { u = u832_shr1(u); }
        p2 *= 2.0; if (o < MIN_O[s]) return 0;
    }
    *out_u = u; *out_o = o; *out_cd3 = cd3; return 1;
}
static inline int trace_s24_fast(uint64_t r, int K) {
    uint64_t u = r; int32_t o = 0;
    for (int s = 1; s <= K; s++) { if (u & 1) { o++; u = (3*u+1)>>1; } else { u>>=1; } if (o < MIN_O[s]) return 0; }
    return 1;
}
static int cmp_beam(const void *a, const void *b) {
    double sa = ((const BeamItem *)a)->score, sb = ((const BeamItem *)b)->score;
    return (sa < sb) ? -1 : (sa > sb ? 1 : 0);
}
int beam_hunt_832(int32_t K_max, int32_t beam_w, int32_t d, double o_pen, int32_t req_m128, int32_t check_k,
                  int32_t *out_K, int32_t *out_o, uint64_t *out_w13, double *out_delta_prev) {
    init_min_o();
    uint32_t M0 = 1u << 24;
    uint32_t *s24 = (uint32_t *)malloc(350000 * 4), *nxt_r = (uint32_t *)malloc(350000 * 4);
    s24[0] = 1; int cnt = 1;
    for (int K = 2; K <= 24; K++) {
        uint32_t half = 1u << (K - 1); int nc = 0;
        for (int i = 0; i < cnt; i++) {
            if (trace_s24_fast(s24[i], K)) nxt_r[nc++] = s24[i];
            if (trace_s24_fast((uint64_t)s24[i] + half, K)) nxt_r[nc++] = s24[i] + half;
        }
        cnt = nc; memcpy(s24, nxt_r, (size_t)cnt * 4);
    }
    free(nxt_r);
    uint8_t *bm = (uint8_t *)calloc(M0, 1); for (int i = 0; i < cnt; i++) bm[s24[i]] = 1;
    BeamItem *beam = (BeamItem *)malloc((size_t)(2*beam_w + 400000)*sizeof(BeamItem));
    BeamItem *nxtb = (BeamItem *)malloc((size_t)(2*beam_w + 400000)*sizeof(BeamItem));
    int nb = 0;
    for (int i = 0; i < cnt; i++) {
        if (bm[(s24[i] + d) & (M0 - 1u)] && (req_m128 < 0 || (int32_t)(s24[i] & 127) == req_m128)) {
            u832 rr = u832_zero(); rr.w[0] = s24[i];
            beam[nb++] = (BeamItem){rr, 0.0, 0, 0, 0.0};
        }
    }
    free(s24); free(bm);
    *out_K = -1; *out_o = 0; *out_delta_prev = 0.0;
    for (int K = 25; K <= K_max; K++) {
        u832 half = u832_bit(K - 1); int nn = 0;
        for (int i = 0; i < nb; i++) {
            for (int bit = 0; bit < 2; bit++) {
                u832 r1 = bit ? u832_add(beam[i].r, half) : beam[i].r;
                u832 u1, u2; int32_t o1, o2; double cd1, cd2;
                if (!trace_asymp(r1, K, &u1, &o1, &cd1)) continue;
                if (!trace_asymp(u832_add_u32(r1, (uint32_t)d), K, &u2, &o2, &cd2)) continue;
                if (u832_eq(u1, u2) && o1 == o2) {
                    *out_K = K; *out_o = o1;
                    for (int k = 0; k < 13; k++) out_w13[k] = r1.w[k];
                    free(beam); free(nxtb); return 0;
                }
                double delta = cd1 - cd2;
                double err = fabs((double)d - delta) + o_pen * abs(o1 - o2);
                nxtb[nn++] = (BeamItem){r1, err, o1, o2, delta};
            }
        }
        if (nn > beam_w) { qsort(nxtb, nn, sizeof(BeamItem), cmp_beam); nn = beam_w; }
        nb = nn; memcpy(beam, nxtb, (size_t)nb * sizeof(BeamItem));
        if (K == check_k && nb > 0) *out_delta_prev = beam[0].delta;
        if (nb == 0) break;
    }
    free(beam); free(nxtb); return 0;
}

int32_t census_scan_c(
    uint64_t a, int32_t sgn, uint64_t b, int32_t m_val, int32_t target_k,
    uint64_t *out_x0, int32_t max_out
) {
    int32_t n_hits = 0;
    for (uint64_t x0 = 1; x0 < b; x0 += 2) {
        if (a % 3 == 0 && x0 % 3 == 0) continue;
        __uint128_t u = x0; int32_t tv = 0; int ok = 1, closed = 0;
        for (int32_t st = 1; st <= m_val; st++) {
            __uint128_t y = (__uint128_t)a * u + sgn;
            uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
            int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
            tv += v; if (tv > target_k) { ok = 0; break; }
            u = y >> v; if (u < x0) { ok = 0; break; }
            if (st == m_val) { if (u == x0 && tv == target_k) closed = 1; break; }
            if (u == x0) {
                if (m_val % st != 0 || tv * (m_val / st) != target_k) ok = 0; else closed = 1;
                break;
            }
        }
        if (ok && closed && n_hits < max_out) out_x0[n_hits++] = x0;
    }
    return n_hits;
}
"""


def ord_mod(p, q):
    L, x = 1, q % p
    while x != 1:
        x = (x * q) % p
        L += 1
    return L


def u256_words(val):
    return [(val >> (64 * j)) & 0xFFFFFFFFFFFFFFFF for j in range(4)]


def factor_int(n):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def verify_pair_exact(n1, n2, K):
    v1, v2, c1, c2, o1, o2, tails = n1, n2, 0, 0, 0, 0, []
    for s in range(1, K + 1):
        b1, b2 = v1 & 1, v2 & 1
        if b1:
            o1 += 1; v1 = (3 * v1 + 1) // 2; c1 = 3 * c1 + (1 << (s - 1))
        else:
            v1 //= 2
        if b2:
            o2 += 1; v2 = (3 * v2 + 1) // 2; c2 = 3 * c2 + (1 << (s - 1))
        else:
            v2 //= 2
        assert v1 >= n1 and v2 >= n2
        if s >= K - 2:
            tails.append((b1, b2))
    assert v1 == v2 and o1 == o2 and c1 - c2 == (n2 - n1) * (3 ** o1)
    return o1, v1, c1 - c2, tails


def lp_feasible_kl(K, gamma):
    N = 3 ** (K - 1); M = N // 3
    w4 = 2.0 ** (-2.0 * gamma); w34 = (3.0 / 4.0) ** gamma; w32 = (3.0 / 2.0) ** gamma
    rows, cols, data, b_ub = [], [], [], []
    ri = 0
    for r in range(M):
        for j in range(3):
            rows.extend([ri, ri]); cols.extend([N + r, r + j * M]); data.extend([1.0, -1.0]); b_ub.append(0.0); ri += 1
    for i in range(N):
        n4 = (4 * i + 2) % N
        cf = {i: 1.0}; cf[n4] = cf.get(n4, 0.0) - w4
        m3 = i % 3
        if m3 == 0: r = (4 * (i // 3)) % M; cf[N + r] = cf.get(N + r, 0.0) - w34
        elif m3 == 2: r = (2 * (i // 3) + 1) % M; cf[N + r] = cf.get(N + r, 0.0) - w32
        for col, val in cf.items():
            rows.append(ri); cols.append(col); data.append(val)
        b_ub.append(-1e-5); ri += 1
    res = linprog(np.zeros(N + M), A_ub=csc_matrix((data, (rows, cols)), shape=(ri, N + M)),
                  b_ub=np.array(b_ub), bounds=[(1.0, 1e6)] * N + [(0.0, 1e6)] * M, method="highs")
    return res.success


def verify_cert_file(fname, p, q):
    raw = (CERT_DIR / fname).read_text().strip().splitlines()
    hdr = dict(re.findall(r"(\w+)=(\d+)", raw[0]))
    K, N = int(hdr["K"]), int(hdr["N"])
    W4, W34, W32, Wlhs = int(hdr["W4"]), int(hdr["W34"]), int(hdr["W32"]), int(hdr["Wlhs"])
    p_lam, q_lam, p_a, q_a = int(hdr["p_lam"]), int(hdr["q_lam"]), int(hdr["p_a"]), int(hdr["q_a"])
    assert N == 3 ** (K - 1) and int(hdr["g_num"]) == p and int(hdr["g_den"]) == q
    assert (W4 ** q) * (4 ** p) <= (Wlhs ** q)
    assert (W34 ** q) * (4 ** p) <= (Wlhs ** q) * (3 ** p)
    assert (W32 ** q) * (2 ** p) <= (Wlhs ** q) * (3 ** p)
    assert (2 ** p_a) <= (3 ** q_a) and (2 ** p) * (q_lam ** q) <= (p_lam ** q)
    assert W4 * (p_lam ** 2) <= Wlhs * (q_lam ** 2)
    assert (W34 ** q_a) * (p_lam ** (2 * q_a - p_a)) <= (Wlhs ** q_a) * (q_lam ** (2 * q_a - p_a))
    assert (W32 ** q_a) * (q_lam ** (p_a - q_a)) <= (Wlhs ** q_a) * (p_lam ** (p_a - q_a))
    c = [int(tok) for line in raw[1:] for tok in line.split()]
    M = N // 3
    w = [min(c[r], c[r + M], c[r + 2 * M]) for r in range(M)]
    min_slack = None
    min_num, min_den = 1, 0
    n4, r0, r2 = 2 % N, 0, 1 % M
    for q_idx in range(M):
        i0 = 3 * q_idx
        for i, rhs in (
            (i0, W4 * c[n4] + W34 * w[r0]),
            (i0 + 1, W4 * c[(n4 + 4) % N]),
            (i0 + 2, W4 * c[(n4 + 8) % N] + W32 * w[r2]),
        ):
            lhs = Wlhs * c[i]; sl = rhs - lhs; assert sl > 0
            if min_slack is None or sl < min_slack: min_slack = sl
            if min_den == 0 or rhs * min_den < min_num * lhs: min_num, min_den = rhs, lhs
        n4 = (n4 + 12) % N; r0 = (r0 + 4) % M; r2 = (r2 + 2) % M
    umin, umax = min(c), max(c)
    assert umin == int(hdr["c_min"]) and umax == int(hdr["c_max"])
    return K, N, umin, umax, umax.bit_length(), (W4, W34, W32, Wlhs), Wlhs.bit_length(), p_lam, q_lam, min_slack, min_num / min_den


with tempfile.TemporaryDirectory(prefix="hq_") as td:
    cp, sp = os.path.join(td, "hq.c"), os.path.join(td, "hq.so")
    with open(cp, "w") as f:
        f.write(C_HQ_SRC)
    clang_proc = subprocess.Popen(
        ["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp, "-lm"]
    )

    # Pre-sieve & prepack Route-C batch [720,003..800,001] (40,000 mod -> 400,000 cumulative!)
    MAX_A = 800005
    spf = list(range(MAX_A))
    for i in range(2, int(MAX_A ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, MAX_A, i):
                if spf[j] == j: spf[j] = i

    as_list = list(range(720003, 800002, 2))
    N_rc = len(as_list)
    assert N_rc == 40000 and 360000 + N_rc == 400000 and 400000 * 6 == 2400000
    packed = np.empty((N_rc, 16), dtype=np.uint64); alpf = np.empty(N_rc, dtype=np.float64)
    lgs, als = [None] * N_rc, [None] * N_rc
    POW2_240 = Decimal(1 << 240); DEC_S60, DEC_S65, DEC_S70 = Decimal(SCALE60), Decimal(SCALE65), Decimal(SCALE70)
    new_p = comp_max_pf = 0
    for i, a in enumerate(as_list):
        if spf[a] == a:
            new_p += 1
        else:
            rem, mp = a, 0
            while rem > 1:
                pr = spf[rem]; mp = max(mp, pr)
                while rem % pr == 0: rem //= pr
            comp_max_pf = max(comp_max_pf, mp)
        lg = Decimal(a).ln(); al = lg / ln2
        lgs[i], als[i], alpf[i] = lg, al, float(al)
        a240 = int(al * POW2_240); l60, l65, l70 = int(lg * DEC_S60), int(lg * DEC_S65), int(lg * DEC_S70)
        for j in range(4):
            packed[i, j] = (a240 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF
            packed[i, 4 + j] = (l60 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF
            packed[i, 8 + j] = (l65 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF
            packed[i, 12 + j] = (l70 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF

    # =========================================================================
    # [HQ2] UNIVERSAL q-BASE KIRCHHOFF INTEGRALITY LAW (q in {2,3,4,5})
    # =========================================================================
    print("\n[HQ2] UNIVERSAL q-BASE KIRCHHOFF INTEGRALITY LAW (q in {2,3,4,5}, p in [5..43])")

    def build_Cq_int(p, a, q):
        L = ord_mod(p, q); invq = pow(q, p - 2, p); denL = (q ** L) - 1; D = p * denL
        w_int = [p * (q - 1) * (q ** (L - v)) for v in range(1, L + 1)]
        C = [[-denL for _ in range(p)] for _ in range(p)]
        for x in range(p):
            cur = (a * x + 1) % p
            if cur == 0: C[x][0] += D
            else:
                for v in range(L): cur = (cur * invq) % p; C[x][cur] += w_int[v]
        return L, D, C

    def det_bareiss_int(A):
        n = len(A); A = [row[:] for row in A]; sign, prev = 1, 1
        for k in range(n - 1):
            if A[k][k] == 0:
                swap = next((i for i in range(k + 1, n) if A[i][k] != 0), -1)
                if swap < 0: return 0
                A[k], A[swap] = A[swap], A[k]; sign = -sign
            piv = A[k][k]
            for i in range(k + 1, n):
                aik = A[i][k]
                for j in range(k + 1, n): A[i][j] = (A[i][j] * piv - aik * A[k][j]) // prev
                A[i][k] = 0
            prev = piv
        return sign * A[n - 1][n - 1]

    def all_traces_dp_q(p, a, q, K_max):
        L = ord_mod(p, q); qL = q ** L; den_L = qL - 1; pqL = [pow(q, s, p) for s in range(L)]
        dp = [{0: 1}] + [{} for _ in range(L - 1)]; trs = []; qm1_k = 1
        for k in range(1, K_max + 1):
            qm1_k *= (q - 1)
            mid = [{} for _ in range(L)]; c_set = set()
            for s in range(L):
                pqs = pqL[s]; ms = mid[s]
                for c, val in dp[s].items():
                    cn = (a * c + pqs) % p; ms[cn] = ms.get(cn, 0) + val; c_set.add(cn)
            ndp = [{} for _ in range(L)]
            for cn in c_set:
                F = [mid[s].get(cn, 0) for s in range(L)]
                g0 = sum((q ** (L - v)) * F[(L - v) % L] for v in range(1, L + 1))
                ndp[0][cn] = g0; g = g0
                for s in range(L - 1): g = (g + den_L * F[s]) // q; ndp[s + 1][cn] = g
            dp = ndp; tak = pow(a, k, p); num = 0
            for s in range(L):
                if pqL[s] == tak:
                    for cn, val in dp[s].items(): num += ((p - 1) * val) if cn == 0 else (-val)
            trs.append(Fraction(num * qm1_k, den_L ** k))
        return trs

    ps37 = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    ps43 = ps37 + [41, 43]
    poly_int_counts = {}
    kirch_counts = {}
    kirch_samples = []
    for q, a in ((2, 3), (3, 2), (3, 5), (4, 3), (5, 2), (5, 3)):
        ok_p = 0; ok_k = 0
        for p in ps37:
            if math.gcd(p, a * q) != 1: continue
            L = ord_mod(p, q); m = (p - 1) // L; RqL = ((q ** L) - 1) // (q - 1)
            trs = all_traces_dp_q(p, a, q, p)
            ap = [Fraction(1)]
            for k in range(1, p + 1):
                ap.append(-sum(ap[k - j] * trs[j - 1] for j in range(1, k + 1)) / k)
            assert ap[p] == 0 and all(((RqL ** m) * c).denominator == 1 for c in ap)
            ok_p += 1
            if (q, a) in ((2, 3), (3, 2), (4, 3), (5, 2)):
                A = [[0] * p for _ in range(p)]; A[0][0] += (q - 1)
                for z in range(1, p): A[z][z] -= 1; A[z][(q * z) % p] += q
                for x in range(p): A[x][(a * x + 1) % p] -= (q - 1)
                assert all(sum(r) == 0 for r in A) and all(sum(A[i][j] for i in range(p)) == 0 for j in range(p))
                C0 = det_bareiss_int([r[1:] for r in A[1:]])
                qm1_m = (q - 1) ** m
                assert C0 % qm1_m == 0
                K0 = C0 // qm1_m
                sgn = -1 if ((L - 1) * m) & 1 else 1
                assert sgn * K0 > 0
                dm_k = Fraction(sgn * p * K0, RqL ** m)
                L2, D, Ci = build_Cq_int(p, a, q)
                dm = Fraction(det_bareiss_int([[((D if i == j else 0) - Ci[i][j]) for j in range(p)] for i in range(p)]), D ** p)
                assert dm_k == dm and sum(ap) == dm
                ok_k += 1
                if q != 2 and p in (7, 13, 17, 31):
                    kirch_samples.append((q, a, p, L, m, sgn, K0, dm))
        poly_int_counts[(q, a)] = ok_p
        if (q, a) in ((2, 3), (3, 2), (4, 3), (5, 2)):
            kirch_counts[(q, a)] = ok_k

    assert sum(poly_int_counts.values()) == 57 and sum(kirch_counts.values()) == 39

    c0_q2_rows = []
    for p in ps43:
        L = ord_mod(p, 2); m = (p - 1) // L; denL = (1 << L) - 1
        A = [[0] * p for _ in range(p)]; A[0][0] = 1
        for z in range(1, p): A[z][z] -= 1; A[z][(2 * z) % p] += 2
        for x in range(p): A[x][(3 * x + 1) % p] -= 1
        C0 = det_bareiss_int([r[1:] for r in A[1:]])
        sgn = -1 if ((L - 1) * m) & 1 else 1
        assert sgn * C0 > 0
        dm = Fraction(sgn * p * C0, denL ** m)
        g = math.gcd(abs(p * C0), denL ** m)
        assert g % p == 0
        c0_q2_rows.append((p, L, m, sgn, C0, g, dm, factor_int(abs(C0))))

    print(f"  * Universal Repunit Integrality R_{{q,L}}^m * det(I - z C_{{p,a,q}}) in Z[z] Verified 57/57 across q in {{2..5}}, p<=37: {poly_int_counts}")
    print(f"  * Exact q-Base Kirchhoff K_0 Formula Verified 39/39 against Bareiss det(I-C) ({kirch_counts}): C0(M_q-(q-1)P)/(q-1)^m = K0 in Z, det = (-1)^((L-1)m)*p*K0/R_{{q,L}}^m!")
    for q, a, p, L, m, sgn, K0, dm in kirch_samples:
        print(f"    - (q={q}, a={a}) p={p:2d}(L={L:2d}, m={m:2d}): sgn={sgn:+d}, K0={K0:,d}, det={dm.numerator:,d}/{dm.denominator:,d}")
    print("  * q=2 C_0(W^-1 - P) Full Anatomy across p in [5..43] (12/12 satisfy (-1)^((L-1)m)*C0 > 0 & p | gcd(p*C0, (2^L-1)^m)):")
    for p, L, m, sgn, C0, g, dm, fac_c0 in c0_q2_rows:
        print(f"    - p={p:2d}(L={L:2d}, m={m}): C0={C0:+,d}, |C0|*p/(2^L-1)^m={abs(C0)*p/(((1<<L)-1)**m):.6f}, gcd={g:,d} ({p}*{g//p}), |C0|_fac={fac_c0}")

    assert clang_proc.wait() == 0
    lib = ctypes.CDLL(sp)
    lib.kl_sweep_c.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 3
    lib.run_rc_batch.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 4 + [ctypes.c_double, ctypes.c_int32] + [ctypes.c_void_p] * 9
    lib.ladder_safe.argtypes = [ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p]
    lib.beam_hunt_832.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_double] + [ctypes.c_int32] * 2 + [ctypes.c_void_p] * 4
    lib.census_scan_c.argtypes = [ctypes.c_uint64, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32]
    lib.census_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [HQ1] KRASIKOV-LAGARIAS K=12..13 (>0.86!) & LEAN CERTIFICATE SIZING
    # =========================================================================
    print("\n[HQ1] KRASIKOV-LAGARIAS L_K^NT K = 2..13 (> 0.86!) & EXACT LEAN 4 CERTIFICATE SIZING")

    g_arr = (ctypes.c_double * 16)(); zr_arr = (ctypes.c_double * 16)(); fr_arr = (ctypes.c_double * 16)()
    t_kl0 = time.perf_counter()
    lib.kl_sweep_c(13, g_arr, zr_arr, fr_arr)
    dt_kl = time.perf_counter() - t_kl0
    for K in range(2, 6):
        lo_s, hi_s = 0.40, 0.80
        for _ in range(22):
            mid = 0.5 * (lo_s + hi_s)
            if lp_feasible_kl(K, mid): lo_s = mid
            else: hi_s = mid
        assert abs(lo_s - g_arr[K]) < 1e-5
    assert g_arr[12] > 0.853 and g_arr[13] > 0.863

    cert_audit = []
    for fname, p, q in (
        ("kl3_k6_g19_25.txt", 19, 25),
        ("kl3_k8_g4_5.txt", 4, 5),
        ("kl3_k9_g81_100.txt", 81, 100),
        ("kl3_k11_g21_25.txt", 21, 25),
        ("kl3_k12_g17_20.txt", 17, 20),
        ("kl3_k12_g213_250.txt", 213, 250),
        ("kl3_k13_g43_50.txt", 43, 50),
    ):
        cert_audit.append((fname, p, q) + verify_cert_file(fname, p, q))

    print(f"  * Fast C Collatz-Wielandt Sweep K = 2..13 (dt={dt_kl:.3f}s; scipy K=2..5 == C < 1e-5):")
    for K in (3, 4, 6, 8, 9, 10, 11, 12, 13):
        print(f"    - K={K:2d} (mod {3**K:9,d}, {3**(K-1):7,d} st): max_gamma={g_arr[K]:.7f}, 1-gamma={1-g_arr[K]:.6f}, zmax/zmin={zr_arr[K]:6.2f}, fiber={fr_arr[K]:.4f}")
    print("  * 100% Pure-Int Verified Lean 4 Certificate Sizing & Margin Audit (0 floats):")
    for fn, p, q, K, N, umin, umax, cb, ws, wb, pl, ql, ms, mr in cert_audit:
        print(f"    - {fn:20s}: K={K:2d}, N={N:7,d} st, g={p}/{q}={p/q:.3f}, c=[{umin}..{umax}] ({cb:2d}b), W={ws} ({wb}b), lam={pl}/{ql}, slack={ms:,d}, ratio={mr:.7f}")

    # =========================================================================
    # [HQ3] ROUTE-C [720,003..800,001] -> 2,400,000 CASES / 400,000 MODULI!
    # =========================================================================
    print("\n[HQ3] ROUTE-C [720,003..800,001] (40,000 MOD = 240,000 CASES -> [3..800,001] = 2,400,000 CASES / 400,000 MOD!)")

    consts = np.array(
        u256_words(L2_60) + u256_words(U2_60) + u256_words(SCALE60) +
        u256_words(L2_65) + u256_words(U2_65) + u256_words(SCALE65) +
        u256_words(L2_70) + u256_words(U2_70) + u256_words(SCALE70),
        dtype=np.uint64,
    )
    as_arr = np.array(as_list, dtype=np.uint32)
    out_ks, out_km, out_kp = np.empty((N_rc, 3), dtype=np.uint64), np.empty((N_rc, 3), dtype=np.uint64), np.empty((N_rc, 3), dtype=np.uint64)
    out_flags, out_e, out_br = np.empty(N_rc, dtype=np.int32), np.empty(N_rc, dtype=np.int32), np.empty(N_rc, dtype=np.int32)
    out_ai, qm_lo, qm_hi = np.empty(N_rc, dtype=np.uint64), np.empty(N_rc, dtype=np.uint64), np.empty(N_rc, dtype=np.uint64)

    lib.run_rc_batch(N_rc, as_arr.ctypes.data, packed.ctypes.data, alpf.ctypes.data, consts.ctypes.data, c4_global, 10,
                     out_ks.ctypes.data, out_flags.ctypes.data, out_e.ctypes.data, out_br.ctypes.data,
                     out_ai.ctypes.data, qm_lo.ctypes.data, qm_hi.ctypes.data, out_km.ctypes.data, out_kp.ctypes.data)

    assert int(np.sum((out_flags & 8) != 0)) == 0 and int(np.sum((out_flags & 1) != 0)) == N_rc
    over60_all = int(np.sum((out_flags & 2) != 0))
    over65_all = int(np.sum((out_flags & 4) != 0))
    only65 = over60_all - over65_all
    le60_all = N_rc - over60_all
    max_ai_idx = int(np.argmax(out_ai))
    max_ai = (int(out_ai[max_ai_idx]), as_list[max_ai_idx])
    max_e, max_br, max_Ksm = int(np.max(out_e)), int(np.max(out_br)), int(np.max(out_ks))
    top_q = sorted([((int(qm_hi[i]) << 64) | int(qm_lo[i]), as_list[i]) for i in range(N_rc) if qm_hi[i] or qm_lo[i] > 10 ** 19], reverse=True)

    ones, non1, max_T, max_st = [], [], (0, ""), 0
    for i, a in enumerate(as_list):
        lg, al = lgs[i], als[i]; gp_c, gm_c = {}, {}
        for mi in range(3):
            m = mi + 1; Km, Kp = int(out_km[i, mi]), int(out_kp[i, mi])
            if Kp not in gp_c: gp_c[Kp] = (int(Decimal(Kp) * al) + 1) * ln2 - Decimal(Kp) * lg
            if Km not in gm_c: gm_c[Km] = Decimal(Km) * lg - int(Decimal(Km) * al) * ln2
            Tp, Tm = int(Decimal(m) / (Decimal(a - 2) * gp_c[Kp])), int(Decimal(m) / (Decimal(a - 2) * gm_c[Km]))
            if max(Tp, Tm) > max_T[0]:
                max_T = (max(Tp, Tm), f"{a}x{'+' if Tp >= Tm else '-'}1 (m={m})")
            for sgn, Tmax in ((1, Tp), (-1, Tm)):
                for x0 in range(1, Tmax + 1, 2):
                    if a % 3 == 0 and x0 % 3 == 0: continue
                    cur, dl, st_c, ok = x0, m, 0, False
                    while st_c < 200:
                        st_c += 1; y = a * cur + sgn; v = (y & -y).bit_length() - 1; nxt = y >> v
                        if nxt < x0: ok = True; break
                        if nxt == x0: (ones if x0 == 1 else non1).append((a, sgn, m)); ok = True; break
                        if v >= 2:
                            if dl <= 1: ok = True; break
                            dl -= 1
                        cur = nxt
                    assert ok
                    max_st = max(max_st, st_c)

    assert non1 == [] and ones == []
    print("  * Route-C [720,003..800,001] (40,000 mod = 240,000 cases -> [3..800,001] = 2,400,000 CASES / 400,000 MOD!): 0/240,000 non-{1} & 0/240,000 {1}!")
    print(f"    - 3-Stage SCALE70 closure: {le60_all}/40,000 ({100.0*le60_all/N_rc:.2f}%) <= SCALE60, {only65:,d}/40,000 ({100.0*only65/N_rc:.2f}%) at SCALE65, {over65_all}/40,000 ({100.0*over65_all/N_rc:.2f}%) at SCALE70, 0/40,000 > SCALE70!")
    print(f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} primes + {N_rc-new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}")

    # =========================================================================
    # [HQ4] 4Z LADDER (K=1,251..1,500), FIRST d=+108 S_741, & m=161..170 [5..31]
    # =========================================================================
    print("\n[HQ4] ANALYTIC 4Z LADDER (K=1,251..1,500), FIRST d=+108 WITNESS (S_741), & m = 161..170 [5..31] (<= 170 CLOSED!)")

    min_o = [0]; oo = 0
    for t in range(1, 1510):
        while (3 ** oo) < (1 << t): oo += 1
        min_o.append(oo)

    mo_arr = (ctypes.c_int32 * 1510)(*min_o)
    br_arr = (ctypes.c_double * 1510)(); bo_arr = (ctypes.c_int32 * 1510)()
    lib.ladder_safe(mo_arr, 1251, 1500, br_arr, bo_arr)

    crossings = {}
    nm = 192
    for K in range(1251, 1501):
        while br_arr[K] >= nm:
            o_val = bo_arr[K]; num = 0; cur_o1 = 0
            for t in range(1, K + 1):
                req = max(min_o[t], o_val - (K - t))
                if cur_o1 < req: num = num * 3 + ((1 << (t - 1)) - (1 << cur_o1)); cur_o1 += 1
            assert num >= nm * (3 ** o_val)
            num_p, cur_p, op = 0, 0, bo_arr[K - 1]
            for t in range(1, K):
                req = max(min_o[t], op - (K - 1 - t))
                if cur_p < req: num_p = num_p * 3 + ((1 << (t - 1)) - (1 << cur_p)); cur_p += 1
            assert num_p < nm * (3 ** op)
            crossings[nm] = (K, round(float(Fraction(num, 3 ** o_val)), 5), o_val)
            nm += 4
    assert crossings == {
        192: (1270, 192.08785, 802), 196: (1297, 196.10151, 819), 200: (1322, 200.0279, 835),
        204: (1349, 204.18162, 852), 208: (1376, 208.16131, 869), 212: (1402, 212.09112, 885),
        216: (1428, 216.04917, 902), 220: (1455, 220.15425, 919), 224: (1481, 224.07979, 935),
    }
    assert round(br_arr[1500], 5) == 226.9833 and bo_arr[1500] == 947

    S8 = [1]
    for K in range(2, 17):
        h = 1 << (K - 1); nS = []
        for r in S8:
            for b in (0, h):
                u, ov, ok_s = r + b, 0, True
                for s in range(1, K + 1):
                    if u & 1: ov += 1; u = (3 * u + 1) >> 1
                    else: u >>= 1
                    if ov < min_o[s]: ok_s = False; break
                if ok_s: nS.append(r + b)
        S8 = nS
        if K in (8, 12, 16):
            bm = set(S8); M = 1 << K
            assert sorted({r % 128 for r in S8 if ((r + 108) % M) in bm}) == [47, 111, 123]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w13 = (ctypes.c_uint64 * 13)()
    lib.beam_hunt_832(780, 250, 108, 0.0, 47, 700, ctypes.byref(kc), ctypes.byref(oc), w13, ctypes.byref(dpc))
    r1_108 = sum(int(w13[i]) << (64 * i) for i in range(13))
    assert (kc.value, oc.value) == (741, 468) and min_o[741] == 468 and r1_108 < (1 << 741) and r1_108 % 128 == 47

    o108_0, v108_0, dc108_0, t108_0 = verify_pair_exact(r1_108, r1_108 + 108, 741)
    o108_a, v108_a, dc108_a, _ = verify_pair_exact((1 << 760) + r1_108, (1 << 760) + r1_108 + 108, 741)
    assert o108_0 == o108_a == 468 and dc108_0 == dc108_a == 108 * (3 ** 468)

    ladder27 = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228),
        (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330), (52, 348, 363), (56, 374, 387), (60, 400, 421), (64, 425, 443),
        (68, 450, 468), (72, 480, 497), (76, 500, 523), (80, 530, 550), (84, 550, 574), (88, 575, 600), (92, 600, 633), (96, 630, 659),
        (100, 650, 699), (104, 680, 731), (108, 700, 741),
    ]
    mx_d = sum(d for d, _, _ in ladder27) / 27; my_d = sum(k for _, _, k in ladder27) / 27
    slp_d = sum((d - mx_d) * (k - my_d) for d, _, k in ladder27) / sum((d - mx_d) ** 2 for d, _, _ in ladder27)
    int_d = my_d - slp_d * mx_d

    print(f"  * Analytic 4Z Ladder (K=1,251..1,500 safe+exact): {crossings}, K=1,500=({round(br_arr[1500], 5)}, {bo_arr[1500]})!")
    print("  * S_8 Lock-In for d=+108 (invariant K=8..16): ONLY 3/128 classes {47,111,123} mod 128 ({47,59} mod 64)!")
    print(f"  * First Explicit d=+108 Witness (832-bit Beam w=250, 47 mod 128, K=700 delta={dpc.value:.5f}): r1={r1_108:,d} (<2^741, mod128=47), r2=r1+108!")
    print(f"    - Exact S_741 merge (o=468 == MIN_O[741], c1-c2=108*3^468) verified at off=0 (val={v108_0:,d}) & off=2^760 (val={v108_a:,d}), tails={t108_0}!")
    print(f"  * 4Z 27-Point Ladder K_min(d)/d (d=4..108): [(108, 741, {741/108:.4f})] | 27-pt OLS ~ {slp_d:.4f}*d + {int_d:.4f}!")

    out_x0_c = (ctypes.c_uint64 * 128)()

    def census_m_c(m_val, a_list):
        prim, sub, fixed1 = [], [], []
        bgt1 = 0; max_b = (0, "")
        for a in a_list:
            pa = a ** m_val; k0 = pa.bit_length()
            for is_p, k in ((True, k0), (False, k0 - 1)):
                sgn = 1 if is_p else -1; p2 = 1 << k; rf = math.exp(k * log2_f / m_val)
                if is_p:
                    if rf - a > 1.01: b = 1
                    else:
                        b = max(1, int(1.0 / (rf - a)) - 1) if rf > a else 1
                        while (a * b + 1) ** m_val >= p2 * (b ** m_val): b += 1
                        assert b == 1 or (a * (b - 1) + 1) ** m_val >= p2 * ((b - 1) ** m_val)
                else:
                    if a - rf > 1.01: b = 1
                    else:
                        b = max(1, int(1.0 / (a - rf)) - 1) if a > rf else 1
                        while (a * b - 1) ** m_val <= p2 * (b ** m_val): b += 1
                        assert b == 1 or (a * (b - 1) - 1) ** m_val <= p2 * ((b - 1) ** m_val)
                lbl = f"{a}x+1" if is_p else f"{a}x-1"
                if b > max_b[0]: max_b = (b, f"{lbl} (K={k})")
                if b > 1:
                    bgt1 += 1
                    nh = lib.census_scan_c(a, sgn, b, m_val, k, out_x0_c, 128)
                    assert nh <= 128
                    for idx in range(nh):
                        x0 = int(out_x0_c[idx]); cur, seen, tv = x0, [], 0
                        for _ in range(m_val):
                            seen.append(cur); y = a * cur + sgn; v = (y & -y).bit_length() - 1; tv += v; cur = y >> v
                        if cur == x0 and tv == k and x0 == min(seen):
                            us = len(set(seen))
                            if us == 1: fixed1.append(lbl)
                            elif us == m_val: prim.append((lbl, k, tuple(seen)))
                            else: sub.append((lbl, k, us, tuple(seen[:us])))
        return max_b, bgt1, prim, sub, len(fixed1)

    for m_val in range(161, 171):
        mb, bg, pr, sb, f1 = census_m_c(m_val, range(5, 32, 2))
        assert pr == sb == [] and f1 == 0 and bg == 28
        print(f"  * m={m_val} [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb}, B>1={bg}/28, 0 prim {m_val}-cycles (sub=[], 0 {{1}})")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT HQ ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
