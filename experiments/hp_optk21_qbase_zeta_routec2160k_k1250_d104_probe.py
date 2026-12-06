#!/usr/bin/env python3
"""
Report HP (§11.228): OPT K = 21/22 BEYOND-47,467 & KRASIKOV-LAGARIAS LP BLUEPRINT, q-BASE Q[z^s] ZETA
  & KIRCHHOFF COFACTOR INTEGRALITY, ROUTE-C [666,671..720,001] (2.16M!), K<=1250 4Z LADDER, d=+104 S_731,
  & m <= 160 [5..31]!
  [HP1] OPT K = 21 (mod 2,097,152) & OPT K = 22 (mod 4,194,304) Beyond-47,467 Blueprint + Krasikov-Lagarias LP:
        - Exact CF convergents/upper-side record approximations of log_2(3) (q_9=15,601, semiconvergent
          47,468, q_11=79,335, q_13=190,537, q_15=10,781,274), exact B(m), S_21 (59,059/1,048,576, 94.368% clr,
          sm_nest=46,443) vs S_22 (105,670/2,097,152, 94.961% clr, sm_nest=85,814), Wave 1 [286.26M..339.74M],
          exact OPT K = 21 -> 22 crossover block B_cross, and leaf counts up to B(47,468) = 1.448B.
        - Exact Krasikov-Lagarias L_K^NT LP sweep across K = 2..11 (mod 9..177,147; scipy/HiGHS cross-check
          on K=2..5 + C Collatz-Wielandt K=2..11), showing mod 27 (0.6112622), mod 81 (0.6891089), and
          K=7..11 (0.7825687..0.8417566), plus 100% exact int-verified rational certificates across K=3..11!
  [HP2] q-Base s-Fold Zeta Symmetry det(I - z C_{p,a,q}) in Q[z^s] (q in {3,4,5}) & Kirchhoff Integrality Law:
        - Proves & verifies 0-error exact Q s-fold zeta symmetry across q in {3, 4, 5} & power-block law
          det(I - C)^s == det(I - C^s).
        - Proves & verifies across all 12 primes p in {5..43} that W^{-1} = 2S - I gives the exact Kirchhoff
          cofactor formula det(I - C_p) == (-1)^((L-1)m) * p * C_0(W^-1 - P) / (2^L - 1)^m (m = (p-1)/L)
          and (2^L - 1)^m * det(I - z C_p) in Z[z], factoring every den(det(I - C_p)) with 0 extra primes!
  [HP3] Route-C [666,671..720,001] -> 2,160,000 Cumulative Cases / 360,000 Odd Moduli:
        - Sweeps 26,666 B=20/E=100 moduli (159,996 cases) via MT 3-stage SCALE70 u1536 solver: 0 non-{1}, 0 {1}.
  [HP4] Analytic 4Z Ladder (K = 1,001..1,250), First Explicit d = +104 Witness (S_731), & m = 151..160 [5..31]:
        - Extends overflow-safe+exact 4Z crossing ladder across K=1,001..1,250 (d=152..188, K=1,250=(189.09586,790)).
        - Hunts & verifies exact S_731 (o=462 == MIN_O[731]) d=+104 merge at off=0 and off=2^760 (26-pt ladder).
        - Closes 1 <= m <= 160 across [5..31] (280 signs in m=151..160, 0 prim / sub / {1}).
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
getcontext().prec = 140
ln2_140 = Decimal(2).ln()
ln3_140 = Decimal(3).ln()
SCALE60 = 10 ** 60
L2_60, U2_60 = int(ln2_140 * SCALE60) - 5, int(ln2_140 * SCALE60) + 5
SCALE65 = 10 ** 65
L2_65, U2_65 = int(ln2_140 * SCALE65) - 5, int(ln2_140 * SCALE65) + 5
SCALE70 = 10 ** 70
L2_70, U2_70 = int(ln2_140 * SCALE70) - 5, int(ln2_140 * SCALE70) + 5

getcontext().prec = 75
ln2 = Decimal(2).ln()
log2_f = float(ln2)
c4_global = 4.0 / log2_f

ROOT = Path("/Users/tony/math")
CERT_DIR = ROOT / "experiments" / "certificates"

print("=" * 120)
print("REPORT HP: OPT K=21/22 & KL LP, q-BASE Q[z^s] ZETA & KIRCHHOFF DENOM, ROUTE-C 2.16M, K<=1250, d=+104, m<=160")
print("=" * 120)


# =============================================================================
# /tmp C KERNELS: [HP1] S_21/S_22 + KL K=2..11, [HP3] SCALE70 RC, [HP4] LADDER+BEAM832+CENSUS
# =============================================================================
C_HP_SRC = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

// ---------------- [HP1A] S_21 & S_22 BUILDER ----------------
static inline int survives_2adic(uint32_t M, uint32_t r) {
    uint64_t c = M, d = r;
    while ((c & 1ULL) == 0ULL) {
        uint64_t yc = 3ULL * c, yd = 3ULL * d + 1ULL;
        uint64_t both = yc | yd;
        int tz = __builtin_ctzll(both);
        yc >>= tz; yd >>= tz;
        if ((yc & 1ULL) == 0ULL) { c = yc; d = yd; } else break;
        if (c < M && (c + d < (uint64_t)M + r)) return 0;
    }
    return 1;
}
int32_t build_S21_S22(uint32_t *s21, int32_t *n21, uint32_t *s22, int32_t *n22, uint32_t *sm21, uint32_t *sm22) {
    uint32_t *cur = (uint32_t *)malloc(120000 * 4), *nxt = (uint32_t *)malloc(120000 * 4);
    cur[0] = 1; int n = 1;
    uint32_t cur_sm = 0;
    for (uint32_t x = 5; x < 1024; x += 2) if (x % 3) cur_sm++;
    for (int k = 2; k <= 22; k++) {
        uint32_t M = 1u << k, h = M >> 1;
        int nn = 0;
        for (int i = 0; i < n; i++) {
            uint32_t r0 = cur[i], r1 = r0 + h;
            if (survives_2adic(M, r0)) nxt[nn++] = r0;
            if (survives_2adic(M, r1)) nxt[nn++] = r1;
        }
        n = nn;
        memcpy(cur, nxt, (size_t)n * 4);
        if (k == 21) { *n21 = n; memcpy(s21, cur, (size_t)n * 4); *sm21 = cur_sm; }
        if (k >= 10 && k <= 21) {
            for (int i = 0; i < n; i++) if ((cur[i] + M) % 3) cur_sm++;
        }
        if (k == 22) { *n22 = n; memcpy(s22, cur, (size_t)n * 4); *sm22 = cur_sm; }
    }
    free(cur); free(nxt);
    return 0;
}

// ---------------- [HP1B] KRASIKOV-LAGARIAS L_K^NT SOLVER (K=2..11) ----------------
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
void kl_sweep_c(int32_t K_max, double *out_g, double *out_zr, double *out_fr, double *out_c_k3, double *out_c_k4) {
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
        if (K == 3 && out_c_k3) memcpy(out_c_k3, c, (size_t)N * sizeof(double));
        if (K == 4 && out_c_k4) memcpy(out_c_k4, c, (size_t)N * sizeof(double));
        lo = cur_lo; prev_c = c; prevN = N;
        free(cn); free(w);
    }
    if (prev_c) free(prev_c);
}

// ---------------- [HP3] MT u256/u384/u1536 3-STAGE ROUTE-C SOLVER ----------------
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

// ---------------- [HP4] LADDER + u832 BEAM + CENSUS ----------------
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


def exact_bmin(m_val):
    K0 = (3 ** m_val).bit_length()
    gap = Decimal(K0) * ln2_140 - Decimal(m_val) * ln3_140
    b = max(1, int(Decimal(m_val) / (Decimal(3) * gap)) - 5)
    while (3 * b + 1) ** m_val >= (b ** m_val) << K0:
        b += 1
    assert (3 * (b - 1) + 1) ** m_val >= ((b - 1) ** m_val) << K0
    return b, K0


def lp_feasible_kl(K, gamma, return_c=False):
    N = 3 ** (K - 1); M = N // 3
    w4 = 2.0 ** (-2.0 * gamma); w34 = (3.0 / 4.0) ** gamma; w32 = (3.0 / 2.0) ** gamma
    rows, cols, data, b_ub = [], [], [], []
    ri = 0
    for r in range(M):
        for j in range(3):
            rows.extend([ri, ri]); cols.extend([N + r, r + j * M]); data.extend([1.0, -1.0]); b_ub.append(0.0); ri += 1
    if return_c:
        for i in range(N):
            n4 = (4 * i + 2) % N
            cf = {i: 1.0, N + M: 1.0}; cf[n4] = cf.get(n4, 0.0) - w4
            m3 = i % 3
            if m3 == 0: r = (4 * (i // 3)) % M; cf[N + r] = cf.get(N + r, 0.0) - w34
            elif m3 == 2: r = (2 * (i // 3) + 1) % M; cf[N + r] = cf.get(N + r, 0.0) - w32
            for col, val in cf.items(): rows.append(ri); cols.append(col); data.append(val)
            b_ub.append(0.0); ri += 1
        c_obj = np.zeros(N + M + 1); c_obj[-1] = -1.0
        res = linprog(c_obj, A_ub=csc_matrix((data, (rows, cols)), shape=(ri, N + M + 1)),
                      b_ub=np.array(b_ub), bounds=[(1.0, 10.0)] * N + [(0.0, 10.0)] * M + [(0.0, 5.0)], method="highs")
        return res.success and res.x[-1] > 1e-4, (res.x[:N] if res.success else None)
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


def verify_kl_exact_int(K, p, q, W4, W34, W32, Wlhs, c):
    N = 3 ** (K - 1); M = N // 3
    assert len(c) == N and min(c) > 0
    assert (W4 ** q) * (4 ** p) <= (Wlhs ** q)
    assert (W34 ** q) * (4 ** p) <= (Wlhs ** q) * (3 ** p)
    assert (W32 ** q) * (2 ** p) <= (Wlhs ** q) * (3 ** p)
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
            lhs = Wlhs * c[i]
            sl = rhs - lhs
            assert sl > 0
            if min_slack is None or sl < min_slack: min_slack = sl
            if min_den == 0 or rhs * min_den < min_num * lhs: min_num, min_den = rhs, lhs
        n4 = (n4 + 12) % N; r0 = (r0 + 4) % M; r2 = (r2 + 2) % M
    return min(c), max(c), min_slack, min_num / min_den


def verify_cert_file(fname, p, q):
    raw = (CERT_DIR / fname).read_text().strip().splitlines()
    hdr = dict(re.findall(r"(\w+)=(\d+)", raw[0]))
    K, N = int(hdr["K"]), int(hdr["N"])
    assert N == 3 ** (K - 1) and int(hdr["g_num"]) == p and int(hdr["g_den"]) == q
    c = [int(tok) for line in raw[1:] for tok in line.split()]
    umin, umax, ms, mr = verify_kl_exact_int(K, p, q, int(hdr["W4"]), int(hdr["W34"]), int(hdr["W32"]), int(hdr["Wlhs"]), c)
    assert umin == int(hdr["c_min"]) and umax == int(hdr["c_max"])
    return K, N, umin, umax, ms, mr


with tempfile.TemporaryDirectory(prefix="hp_") as td:
    cp, sp = os.path.join(td, "hp.c"), os.path.join(td, "hp.so")
    with open(cp, "w") as f:
        f.write(C_HP_SRC)
    clang_proc = subprocess.Popen(
        ["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp, "-lm"]
    )

    # Pre-sieve & prepack Route-C batch [666,671..720,001] (26,666 odd moduli -> 360,000 cumulative!)
    MAX_A = 720005
    spf = list(range(MAX_A))
    for i in range(2, int(MAX_A ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, MAX_A, i):
                if spf[j] == j: spf[j] = i

    as_list = list(range(666671, 720002, 2))
    N_rc = len(as_list)
    assert N_rc == 26666 and 333334 + N_rc == 360000 and 360000 * 6 == 2160000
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
    # [HP2] q-BASE Q[z^s] ZETA SYMMETRY & KIRCHHOFF COFACTOR DENOMINATOR LAW
    # =========================================================================
    print("\n[HP2] q-BASE s-FOLD Q[z^s] ZETA SYMMETRY (q in {3,4,5}) & KIRCHHOFF INTEGRALITY LAW (p in {5..43})")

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

    def int_matmul(A, B):
        n = len(A); BT = [[B[j][i] for j in range(n)] for i in range(n)]
        return [[sum(ai * bj for ai, bj in zip(row, col)) for col in BT] for row in A]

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

    q_zeta_rows = []
    q_pow_rows = []
    q_cases = [
        (3, 2, (7, 13, 19, 31)),
        (3, 5, (7, 19, 37)),
        (4, 3, (7, 13, 17, 19, 31, 43)),
        (5, 2, (11, 13, 19, 29)),
        (5, 3, (13, 19, 31)),
    ]
    for q, a, plist in q_cases:
        for p in plist:
            L = ord_mod(p, q); oa = ord_mod(p, a); G = math.lcm(L, oa); s = G // L
            trs = all_traces_dp_q(p, a, q, p)
            for k in range(1, p + 1):
                if k % s != 0: assert trs[k - 1] == 0
            ap = [Fraction(1)]
            for k in range(1, p + 1):
                ap.append(-sum(ap[k - j] * trs[j - 1] for j in range(1, k + 1)) / k)
            assert ap[p] == 0 and all(ap[k] == 0 for k in range(1, p + 1) if k % s != 0)
            deg_zs = max(k // s for k in range(p + 1) if ap[k] != 0)
            L2, D, Ci = build_Cq_int(p, a, q); assert L2 == L
            dm = Fraction(det_bareiss_int([[((D if i == j else 0) - Ci[i][j]) for j in range(p)] for i in range(p)]), D ** p)
            assert sum(ap) == dm
            if (q, a, p) in ((3, 2, 13), (3, 5, 37), (4, 3, 7), (4, 3, 17), (4, 3, 31), (5, 2, 11), (5, 2, 13), (5, 3, 31)):
                Ds = D ** s
                Cs = [[1 if i == j else 0 for j in range(p)] for i in range(p)]
                base, e = Ci, s
                while e:
                    if e & 1: Cs = int_matmul(Cs, base)
                    e >>= 1
                    if e: base = int_matmul(base, base)
                dms = Fraction(det_bareiss_int([[((Ds if i == j else 0) - Cs[i][j]) for j in range(p)] for i in range(p)]), Ds ** p)
                assert dm ** s == dms
                q_pow_rows.append((q, a, p, s, float(dms)))
            q_zeta_rows.append((q, a, p, L, oa, s, deg_zs, trs[s - 1], dm))

    assert len(q_zeta_rows) == 20 and len(q_pow_rows) == 8

    # Exact Q Kirchhoff cofactor formula & (2^L - 1)^m * det(I - z C_p) in Z[z] across p in {5..43}
    ps43 = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
    det_rows = []
    poly_z_ok = 0
    for p in ps43:
        L = ord_mod(p, 2); m = (p - 1) // L; denL = (1 << L) - 1
        A = [[0] * p for _ in range(p)]
        A[0][0] = 1
        for z in range(1, p): A[z][z] -= 1; A[z][(2 * z) % p] += 2
        for x in range(p): A[x][(3 * x + 1) % p] -= 1
        assert all(sum(row) == 0 for row in A) and all(sum(A[i][j] for i in range(p)) == 0 for j in range(p))
        C0 = det_bareiss_int([row[1:] for row in A[1:]])
        sgn_w = -1 if ((L - 1) * m) & 1 else 1
        dm_kirch = Fraction(sgn_w * p * C0, denL ** m)
        L_i, D, Ci = build_Cq_int(p, 3, 2); assert L_i == L
        dm = Fraction(det_bareiss_int([[((D if i == j else 0) - Ci[i][j]) for j in range(p)] for i in range(p)]), D ** p)
        assert dm == dm_kirch
        rem = dm.denominator
        k_div = 1
        while (denL ** k_div) % rem != 0: k_div += 1
        assert k_div <= m
        fac_d = factor_int(rem); fac_denL = factor_int(denL)
        assert set(fac_d.keys()).issubset(set(fac_denL.keys()))
        assert fac_d.get(p, 0) <= m - 1
        if p <= 31:
            trs = all_traces_dp_q(p, 3, 2, p)
            ap = [Fraction(1)]
            for k in range(1, p + 1):
                ap.append(-sum(ap[k - j] * trs[j - 1] for j in range(1, k + 1)) / k)
            assert all(((denL ** m) * c).denominator == 1 for c in ap)
            poly_z_ok += 1
        det_rows.append((p, L, m, k_div, dm, fac_d, denL, fac_denL, C0))

    print(f"  * Verified 0-Error Exact Q s-Fold Symmetry det(I - z C_{{p,a,q}}) in Q[z^s] across 20/20 (q in {{3,4,5}}, p<=43) & det^s==det(C^s) on 8/8:")
    for q, a, p, L, oa, s, dz, trs_v, dm in q_zeta_rows:
        if s >= 2 or (q, p) in ((3, 7), (4, 13)):
            print(f"    - (q={q}, a={a}) p={p:2d}(L={L:2d}, ord_a={oa:2d} -> s={s:2d}): Q[z^{s}] deg {dz:2d}/{p}, Tr(C^{s})={float(trs_v):+.7f}, det={float(dm):.7f}")
    print(f"    - Power-block det(I-C)^s == det(I-C^s) verified exact Q on {[(q,a,p,s,round(d,7)) for q,a,p,s,d in q_pow_rows]}")
    print(f"  * Exact Kirchhoff Cofactor Theorem Proved & Verified 12/12 (5<=p<=43): det(I-C_p) == (-1)^((L-1)m) * p * C0(W^-1 - P) / (2^L - 1)^m")
    print(f"    - All 12/12 satisfy den | (2^L-1)^m (k<=m, 0 primes outside 2^L-1) & v_p(den)<=m-1; (2^L-1)^m * det(I-z C_p) in Z[z] verified 9/9 (p<=31):")
    for p, L, m, kd, dm, fd, dL, fdL, c0 in det_rows:
        print(f"    - p={p:2d}(L={L:2d}, m={m}): k={kd}/{m}, det={dm.numerator:,d}/{dm.denominator:,d}, den_fac={fd} | (2^L-1)_fac={fdL}")

    assert clang_proc.wait() == 0
    lib = ctypes.CDLL(sp)
    lib.build_S21_S22.argtypes = [ctypes.c_void_p] * 6
    lib.kl_sweep_c.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 5
    lib.run_rc_batch.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 4 + [ctypes.c_double, ctypes.c_int32] + [ctypes.c_void_p] * 9
    lib.ladder_safe.argtypes = [ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p]
    lib.beam_hunt_832.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_double] + [ctypes.c_int32] * 2 + [ctypes.c_void_p] * 4
    lib.census_scan_c.argtypes = [ctypes.c_uint64, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32]
    lib.census_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [HP1] OPT K = 21/22 BEYOND-47,467 BLUEPRINT & KRASIKOV-LAGARIAS LP
    # =========================================================================
    print("\n[HP1] OPT K = 21 (mod 2^21) & OPT K = 22 (mod 2^22) BEYOND-47,467 BLUEPRINT + KRASIKOV-LAGARIAS LP")

    # 1. Exact log2(3) CF convergents & upper-side record approximations
    alpha_d = ln3_140 / ln2_140
    p0, q0, p1, q1, rem = 0, 1, 1, 0, alpha_d
    convs, best_upper, best_gap = [], [], Decimal(10)
    for idx in range(16):
        ai = int(rem)
        for j in range(1, ai + 1):
            pj, qj = p0 + j * p1, q0 + j * q1
            gap = Decimal(pj) * ln2_140 - Decimal(qj) * ln3_140
            if gap > 0 and gap < best_gap:
                best_gap = gap
                best_upper.append((idx, j, pj, qj, gap))
        p2, q2 = ai * p1 + p0, ai * q1 + q0
        p0, q0, p1, q1 = p1, q1, p2, q2
        convs.append((idx, ai, p1, q1))
        rem = Decimal(1) / (rem - ai)

    assert convs[9] == (9, 23, 24727, 15601) and convs[11] == (11, 2, 125743, 79335) and convs[13] == (13, 1, 301994, 190537) and convs[15] == (15, 1, 17087915, 10781274)
    upper_targets = [
        ("q_9", 15601, 24727, True),
        ("semiconv(q_9+q_10) [q8_up]", 47468, 75235, True),
        ("q_11 [q9_up]", 79335, 125743, True),
        ("q_13 [q10_up]", 190537, 301994, False),
        ("q_15 [q11_up]", 10781274, 17087915, False),
    ]
    b_table = []
    for lbl, mv, k0v, do_ex in upper_targets:
        if do_ex:
            bv, kv = exact_bmin(mv)
            assert kv == k0v
        else:
            gap = Decimal(k0v) * ln2_140 - Decimal(mv) * ln3_140
            bv = int(Decimal(mv) / (Decimal(3) * gap)) + 1
        b_table.append((lbl, mv, k0v, bv))
    assert b_table[0][3] == 285817587 and b_table[1][3] == 1447682233 and b_table[2][3] == 7216102493

    # 2. Exact S_21 & S_22 arrays + per-block leaves & W_{21} vs W_{22} crossover
    s21_arr = (ctypes.c_uint32 * 70000)(); s22_arr = (ctypes.c_uint32 * 130000)()
    n21_c, n22_c, sm21_c, sm22_c = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_uint32(), ctypes.c_uint32()
    lib.build_S21_S22(s21_arr, ctypes.byref(n21_c), s22_arr, ctypes.byref(n22_c), ctypes.byref(sm21_c), ctypes.byref(sm22_c))
    n21, n22, sm21, sm22 = n21_c.value, n22_c.value, sm21_c.value, sm22_c.value
    assert (n21, sm21, n22, sm22) == (59059, 46443, 105670, 85814)
    s21_np = np.frombuffer(s21_arr, dtype=np.uint32, count=n21).astype(np.int64)
    s22_np = np.frombuffer(s22_arr, dtype=np.uint32, count=n22).astype(np.int64)

    def leaves_upto(s_np, K, B):
        M = 1 << K; invM = M % 3
        sub = s_np[s_np <= B]
        if len(sub) == 0: return 0
        mj = (B - sub) // M
        pos = mj >= 1
        mj_p = mj[pos]; r_p = sub[pos]
        bj = (-r_p * invM) % 3
        cb = np.where(bj == 0, mj_p // 3, np.where(mj_p >= bj, (mj_p - bj) // 3 + 1, 0))
        return int(np.sum(mj_p - cb))

    def W_mod(s_np, K, sm_n, B):
        lv = leaves_upto(s_np, K, B)
        return (1 << (K - 1)) + lv + sm_n, lv

    # Find exact crossover block B_cross(21->22) where W_22 <= W_21
    b_lo, b_hi = 285817587, 1447682233
    while b_lo < b_hi:
        mid = (b_lo + b_hi) // 2
        if W_mod(s22_np, 22, sm22, mid)[0] <= W_mod(s21_np, 21, sm21, mid)[0]:
            b_hi = mid
        else:
            b_lo = mid + 1
    B_cross = b_lo
    W21_cr, L21_cr = W_mod(s21_np, 21, sm21, B_cross)
    W22_cr, L22_cr = W_mod(s22_np, 22, sm22, B_cross)
    assert W22_cr <= W21_cr and W_mod(s22_np, 22, sm22, B_cross - 1)[0] > W_mod(s21_np, 21, sm21, B_cross - 1)[0]

    # Exact block slices in 2^21 blocks from 286,261,248 to B(47,468) = 1,447,682,233
    B_47467_ce = 273 * (1 << 20)  # 286,261,248 = 136.5 * 2^21
    B_wave1_hi = 162 * (1 << 21) - 1  # 339,738,623 (q_21 in [137..161] + half-block)
    B_47468 = b_table[1][3]
    lv21_till_286 = leaves_upto(s21_np, 21, B_47467_ce - 1)
    lv21_wave1 = leaves_upto(s21_np, 21, B_wave1_hi) - lv21_till_286
    lv21_total = leaves_upto(s21_np, 21, B_47468)
    lv22_till_cr = leaves_upto(s22_np, 22, B_cross - 1)
    lv22_total = leaves_upto(s22_np, 22, B_47468)
    W21_47468, _ = W_mod(s21_np, 21, sm21, B_47468)
    W22_47468, _ = W_mod(s22_np, 22, sm22, B_47468)
    assert W21_47468 == 28234905 and W22_47468 == 26427488

    # 3. Krasikov-Lagarias L_K^NT (K = 2..11) + scipy cross-check + exact int certificate verification
    g_arr = (ctypes.c_double * 16)(); zr_arr = (ctypes.c_double * 16)(); fr_arr = (ctypes.c_double * 16)()
    ck3_arr = (ctypes.c_double * 9)(); ck4_arr = (ctypes.c_double * 27)()
    lib.kl_sweep_c(11, g_arr, zr_arr, fr_arr, ck3_arr, ck4_arr)
    for K in range(2, 6):
        lo_s, hi_s = 0.40, 0.80
        for _ in range(22):
            mid = 0.5 * (lo_s + hi_s)
            if lp_feasible_kl(K, mid): lo_s = mid
            else: hi_s = mid
        assert abs(lo_s - g_arr[K]) < 1e-5

    # Construct ultra-compact integer vectors for K=3 (mod 27, 9 states, 3/5=0.60), K=4 (mod 81, 27 states, 2/3), K=6 (mod 729, 3/4)
    def build_tiny_int_cert(K, p, q, scale):
        ok, c_flt = lp_feasible_kl(K, p / q, return_c=True)
        assert ok
        Wlhs = 10000
        W4 = int(math.floor(Wlhs * (2.0 ** (-2.0 * p / q))))
        W34 = int(math.floor(Wlhs * ((3.0 / 4.0) ** (p / q))))
        W32 = int(math.floor(Wlhs * ((3.0 / 2.0) ** (p / q))))
        c_int = [max(1, int(round(scale * float(x)))) for x in c_flt]
        umin, umax, ms, mr = verify_kl_exact_int(K, p, q, W4, W34, W32, Wlhs, c_int)
        return W4, W34, W32, Wlhs, c_int, ms, mr

    tiny_k3 = build_tiny_int_cert(3, 3, 5, 50.0)
    tiny_k4 = build_tiny_int_cert(4, 2, 3, 100.0)
    tiny_k6 = build_tiny_int_cert(6, 3, 4, 200.0)

    cert_checks = []
    for fname, p, q in (
        ("kl3_k3_g61_100.txt", 61, 100),
        ("kl3_k4_g17_25.txt", 17, 25),
        ("kl3_k6_g19_25.txt", 19, 25),
        ("kl3_k8_g4_5.txt", 4, 5),
        ("kl3_k9_g81_100.txt", 81, 100),
        ("kl3_k11_g21_25.txt", 21, 25),
    ):
        cert_checks.append((fname, p, q) + verify_cert_file(fname, p, q))

    print("  * Exact Upper-Approximation Chain of log_2(3) (2^K0 > 3^m) & Exact B(m):")
    for lbl, mv, k0v, bv in b_table:
        print(f"    - {lbl:26s}: m={mv:10,d}, K0={k0v:10,d}, B={bv:,d}")
    print(f"  * S_21 vs S_22 Comparison: S_21={n21:,d}/1,048,576 ({100*n21/1048576:.3f}%, odd_clr={100*(1048576-n21)/1048576:.3f}%, sm_nest={sm21:,d}) | S_22={n22:,d}/2,097,152 ({100*n22/2097152:.3f}%, odd_clr={100*(2097152-n22)/2097152:.3f}%, sm_nest={sm22:,d})")
    print(f"    - Exact OPT K=21->22 Crossover: B_cross={B_cross:,d} (q_21={B_cross/(1<<21):.2f}, W_21={W21_cr:,d} == W_22={W22_cr:,d}); below B_cross OPT=21, above OPT=22!")
    print(f"    - Beyond-47,467 Plan [286,261,248 .. B(47,468)={B_47468:,d}]:")
    print(f"      * Wave 1 [286,261,248 .. {B_wave1_hi:,d}] (half+q_21 in [137..161], ~340M): leaves_21={lv21_wave1:,d} (OPT=21!)")
    print(f"      * Post-47,467 leaves_21([286.26M..1.448B])={lv21_total - lv21_till_286:,d} vs leaves_22={lv22_total - leaves_upto(s22_np, 22, B_47467_ce-1):,d} (cum W_21={W21_47468:,d} vs W_22={W22_47468:,d}, saves {W21_47468-W22_47468:,d} work!)")
    print("  * Krasikov-Lagarias L_K^NT LP Sweep (K=2..11, mod 9..177,147; scipy K=2..5 == C to <1e-5):")
    for K in range(2, 12):
        print(f"    - K={K:2d} (mod {3**K:6,d}, {3**(K-1):5,d} st): max_gamma={g_arr[K]:.7f}, 1-gamma={1-g_arr[K]:.6f}, zmax/zmin={zr_arr[K]:5.2f}, fiber={fr_arr[K]:.4f}")
    print(f"  * Exact Int Certificates for @setup-2 Wave 1/2 (100% pure int verified, 0 floats):")
    print(f"    - Tiny K=3 (mod 27, 9 st, gamma=3/5): W=(W4={tiny_k3[0]}, W34={tiny_k3[1]}, W32={tiny_k3[2]}, Wlhs={tiny_k3[3]}), c={tiny_k3[4]}, min_slack={tiny_k3[5]:,d}, min_ratio={tiny_k3[6]:.6f}")
    print(f"    - Tiny K=4 (mod 81, 27 st, gamma=2/3): W=(W4={tiny_k4[0]}, W34={tiny_k4[1]}, W32={tiny_k4[2]}, Wlhs={tiny_k4[3]}), umin..umax={min(tiny_k4[4])}..{max(tiny_k4[4])}, min_slack={tiny_k4[5]:,d}, min_ratio={tiny_k4[6]:.6f}")
    print(f"    - Tiny K=6 (mod 729, 243 st, gamma=3/4): W=(W4={tiny_k6[0]}, W34={tiny_k6[1]}, W32={tiny_k6[2]}, Wlhs={tiny_k6[3]}), umin..umax={min(tiny_k6[4])}..{max(tiny_k6[4])}, min_slack={tiny_k6[5]:,d}, min_ratio={tiny_k6[6]:.6f}")
    for fn, p, q, K, N, umin, umax, ms, mr in cert_checks:
        print(f"    - {fn:20s}: K={K:2d} ({N:5,d} st), gamma={p}/{q}={p/q:.3f}, c in [{umin}..{umax}], min_slack={ms:,d}, min_ratio={mr:.7f} PASS!")

    # =========================================================================
    # [HP3] ROUTE-C [666,671..720,001] -> 2,160,000 CASES / 360,000 MODULI!
    # =========================================================================
    print("\n[HP3] ROUTE-C [666,671..720,001] (26,666 MOD = 159,996 CASES -> [3..720,001] = 2,160,000 CASES / 360,000 MOD!)")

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
    s70_as = [as_list[i] for i in range(N_rc) if (out_flags[i] & 4) != 0]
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
    print("  * Route-C [666,671..720,001] (26,666 mod = 159,996 cases -> [3..720,001] = 2,160,000 CASES / 360,000 MOD!): 0/159,996 non-{1} & 0/159,996 {1}!")
    print(f"    - 3-Stage SCALE70 closure: {le60_all}/26,666 ({100.0*le60_all/N_rc:.2f}%) <= SCALE60, {only65:,d}/26,666 ({100.0*only65/N_rc:.2f}%) at SCALE65, {over65_all}/26,666 ({100.0*over65_all/N_rc:.2f}%) at SCALE70, 0/26,666 > SCALE70!")
    if len(s70_as) <= 10:
        print(f"    - SCALE70 moduli: {s70_as}")
    print(f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} primes + {N_rc-new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}")

    # =========================================================================
    # [HP4] 4Z LADDER (K=1,001..1,250), FIRST d=+104 S_731, & m=151..160 [5..31]
    # =========================================================================
    print("\n[HP4] ANALYTIC 4Z LADDER (K=1,001..1,250), FIRST d=+104 WITNESS (S_731), & m = 151..160 [5..31] (<= 160 CLOSED!)")

    min_o = [0]; oo = 0
    for t in range(1, 1260):
        while (3 ** oo) < (1 << t): oo += 1
        min_o.append(oo)

    mo_arr = (ctypes.c_int32 * 1260)(*min_o)
    br_arr = (ctypes.c_double * 1260)(); bo_arr = (ctypes.c_int32 * 1260)()
    lib.ladder_safe(mo_arr, 1001, 1250, br_arr, bo_arr)

    crossings = {}
    nm = 152
    for K in range(1001, 1251):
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
        152: (1007, 152.01382, 636), 156: (1033, 156.02889, 653), 160: (1059, 160.0279, 669),
        164: (1086, 164.14262, 686), 168: (1112, 168.03489, 702), 172: (1139, 172.12497, 719),
        176: (1164, 176.03016, 735), 180: (1191, 180.09123, 752), 184: (1217, 184.0037, 769),
        188: (1243, 188.06451, 785),
    }
    assert round(br_arr[1250], 5) == 189.09586 and bo_arr[1250] == 790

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
            assert sorted({r % 128 for r in S8 if ((r + 104) % M) in bm}) == [63, 95, 103, 127]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w13 = (ctypes.c_uint64 * 13)()
    lib.beam_hunt_832(760, 250, 104, 0.0, 95, 680, ctypes.byref(kc), ctypes.byref(oc), w13, ctypes.byref(dpc))
    r1_104 = sum(int(w13[i]) << (64 * i) for i in range(13))
    assert (kc.value, oc.value) == (731, 462) and min_o[731] == 462 and r1_104 < (1 << 731) and r1_104 % 128 == 95

    o104_0, v104_0, dc104_0, t104_0 = verify_pair_exact(r1_104, r1_104 + 104, 731)
    o104_a, v104_a, dc104_a, _ = verify_pair_exact((1 << 760) + r1_104, (1 << 760) + r1_104 + 104, 731)
    assert o104_0 == o104_a == 462 and dc104_0 == dc104_a == 104 * (3 ** 462)

    ladder26 = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228),
        (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330), (52, 348, 363), (56, 374, 387), (60, 400, 421), (64, 425, 443),
        (68, 450, 468), (72, 480, 497), (76, 500, 523), (80, 530, 550), (84, 550, 574), (88, 575, 600), (92, 600, 633), (96, 630, 659),
        (100, 650, 699), (104, 680, 731),
    ]
    mx_d = sum(d for d, _, _ in ladder26) / 26; my_d = sum(k for _, _, k in ladder26) / 26
    slp_d = sum((d - mx_d) * (k - my_d) for d, _, k in ladder26) / sum((d - mx_d) ** 2 for d, _, _ in ladder26)
    int_d = my_d - slp_d * mx_d

    print(f"  * Analytic 4Z Ladder (K=1,001..1,250 safe+exact): {crossings}, K=1,250=({round(br_arr[1250], 5)}, {bo_arr[1250]})!")
    print(f"  * S_8 Lock-In for d=+104 (invariant K=8..16): ONLY 4/128 classes {{63,95,103,127}} mod 128 ({{31,39,63}} mod 64)!")
    print(f"  * First Explicit d=+104 Witness (832-bit Beam w=250, 95 mod 128, K=680 delta={dpc.value:.5f}): r1={r1_104:,d} (<2^731, mod128=95), r2=r1+104!")
    print(f"    - Exact S_731 merge (o=462 == MIN_O[731], c1-c2=104*3^462) verified at off=0 (val={v104_0:,d}) & off=2^760 (val={v104_a:,d}), tails={t104_0}!")
    print(f"  * 4Z 26-Point Ladder K_min(d)/d (d=4..104): [(104, 731, {731/104:.4f})] | 26-pt OLS ~ {slp_d:.4f}*d + {int_d:.4f}!")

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

    for m_val in range(151, 161):
        mb, bg, pr, sb, f1 = census_m_c(m_val, range(5, 32, 2))
        assert pr == sb == [] and f1 == 0 and bg == 28
        print(f"  * m={m_val} [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb}, B>1={bg}/28, 0 prim {m_val}-cycles (sub=[], 0 {{1}})")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT HP ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
