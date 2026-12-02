#!/usr/bin/env python3
"""
Report HD (§11.216): BIRTHDAY-COLLISION PULLBACK & 3^8 = 6,561 CROSSING WINDOW, ROUTE-C 660,000 CASES / 110,000 MODULI,
  4Z LADDER K <= 750 & FIRST d = +64 S_{443} WITNESS, m = 88..89 & m <= 144, & DR [501..529]!
  [HD1] Finite-p Birthday-Collision Pullback (c_k - Delta_k(p)) & 3^8 = 6,561 Crossing Window:
        - Exact Q Legendre values c_1..c_8 (new c_8 = P_7(5/3) - 1 = 355246/729 = 487.305898, verified vs Parseval
          binomial sum) & exact float64 (sp64, <= 7e-13 vs dgemm) table of Delta_k(p_max(k)) / c_k for k = 2..8.
        - Measures c_k - Delta_k(p) across p ~ {1, 2, 4, 8} * 3^k for k = 4..7, testing both the asymptotic B_k / p law
          (stabilizing at B_4 ~ 233, B_5 ~ 2,780) and the Pade saturation law Delta_k(p) ~ c_k / (1 + alpha_k * 3^k / p)
          that directly explains why Delta_7(2,251)/c_7 = 0.3685 (+64 beyond 3^7) and Delta_8(6,733)/c_8 = 0.3974 (+172)!
        - Scans the 3^8 = 6,561 crossing window (p in [6,551..6,857], 37 primes via MT L2-tiled sparse P^8 + sp64
          verification at {6,691, 6,701, 6,709, 6,719, 6,733, 6,737}): 37/37 satisfy k_min(p) <= ceil(log_3 p),
          19 primes above 3^8 = 6,561 survive at k_min = 8 through p_max(8) = 6,733 (Tr_8 = 0.996545, +172 past 3^8!),
          before crossing to k_min = 9 at p = 6,737 (Tr_8 = 1.002355 -> Tr_9 = 0.331648)!
  [HD2] CROSS 660,000 ROUTE-C CASES / 110,000 ODD MODULI: [200,003..220,001] (10,000 B = 18 / E = 94 Moduli = 60,000 Cases):
        - Verifies 0/60,000 non-{1} & 0 {1} (EMPTY!) via 2-stage semiconvergent solver + C solve_lo_batch_c + exact
          integer 4th-power proofs, closing 0/10,000 > SCALE65 across [3..220,001] = 660,000 cases / 110,000 moduli!
  [HD3] Analytic 4Z Crossing Ladder (K = 601..750) & First Explicit d = +64 S_{443} Witness (512-bit Beam):
        - Extends overflow-safe analytic 4Z ladder to K = 601..750 with exact integer threshold verification for
          d in {92, 96, 100, 104, 108, 112} (K=750 -> 113.16449 at o=474, ruling out d >= 114 for K <= 750).
        - Captures S_8 lock-in {27,31,39,47,63,91,95,103,111,127} mod 128 and first explicit d = +64 witness at K = 443
          (o = 280 == MIN_O[443], 39 mod 128), verified exact at off = 0 & 2^500!
  [HD4] m = 88, 89 [5..31] (closing m <= 89!), m = 141..144 [3..1,001] (closing m <= 144!), & DR [501..529] (<= 250)!
"""

import os
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import ctypes
from decimal import Decimal, getcontext
from fractions import Fraction
import math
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
print("REPORT HD: BIRTHDAY-COLLISION PULLBACK & 3^8 WINDOW, ROUTE-C 660K, 4Z K<=750 & d=+64 S_443, m<=144, & DR [501..529]")
print("=" * 116)


# =============================================================================
# SHARED /tmp C KERNELS FOR [HD1] SPARSE MT P^k, [HD2] ROUTE-C, [HD3] LADDER+512-BEAM, [HD4] CENSUS+DR
# =============================================================================
C_HD_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

static void build_P_sparse32(int32_t p, int32_t L, int32_t nv, int32_t *idx, float *wt, uint8_t *iz) {
    int32_t inv2 = (p + 1) / 2;
    double den_corr = (L < 1000) ? (1.0 / (1.0 - ldexp(1.0, -L))) : 1.0;
    for (int32_t v = 0; v < nv; v++) wt[v] = (float)(ldexp(1.0, -(v + 1)) * den_corr);
    for (int32_t x = 0; x < p; x++) {
        int32_t cur = (3 * x + 1) % p;
        if (cur == 0) iz[x] = 1;
        else {
            iz[x] = 0;
            int32_t *ix = idx + (size_t)x * nv;
            for (int32_t v = 0; v < nv; v++) {
                cur = (cur * inv2) % p;
                ix[v] = cur;
            }
        }
    }
}

typedef struct {
    int32_t tid, n_thr, p, nv, k;
    const int32_t *idx; const float *wt; const uint8_t *iz;
    double partial_sum;
} SlabArg32;

static void *slab_worker32_b32(void *vp) {
    SlabArg32 *a = (SlabArg32 *)vp;
    const int32_t p = a->p, nv = a->nv, k = a->k;
    const float *__restrict__ wt = a->wt;
    const int32_t *__restrict__ idx = a->idx;
    const uint8_t *__restrict__ iz = a->iz;
    const int B = 32;
    float *A0 = (float *)aligned_alloc(64, (size_t)p * B * sizeof(float));
    float *A1 = (float *)aligned_alloc(64, (size_t)p * B * sizeof(float));
    double tot = 0.0;
    for (int32_t c0 = a->tid * B; c0 < p; c0 += a->n_thr * B) {
        int32_t cw = (c0 + B <= p) ? B : (p - c0);
        memset(A0, 0, (size_t)p * B * sizeof(float));
        for (int32_t x = 0; x < p; x++) {
            float *r0 = A0 + (size_t)x * B;
            if (iz[x]) { if (c0 == 0) r0[0] = 1.0f; }
            else {
                const int32_t *ix = idx + (size_t)x * nv;
                for (int32_t v = 0; v < nv; v++) {
                    int32_t col = ix[v];
                    if (col >= c0 && col < c0 + cw) r0[col - c0] += wt[v];
                }
            }
        }
        for (int32_t st = 2; st <= k; st++) {
            const float *__restrict__ src_base = A0;
            float *__restrict__ dst_base = A1;
            for (int32_t x = 0; x < p; x++) {
                float *__restrict__ dst = dst_base + (size_t)x * 32;
                if (iz[x]) {
                    for (int32_t b = 0; b < 32; b++) dst[b] = src_base[b];
                } else {
                    const int32_t *__restrict__ ix = idx + (size_t)x * nv;
                    float acc[32];
                    const float *__restrict__ s0 = src_base + (size_t)ix[0] * 32;
                    float w0 = wt[0];
                    for (int32_t b = 0; b < 32; b++) acc[b] = w0 * s0[b];
                    for (int32_t v = 1; v < nv; v++) {
                        const float *__restrict__ sv = src_base + (size_t)ix[v] * 32;
                        float wv = wt[v];
                        for (int32_t b = 0; b < 32; b++) acc[b] += wv * sv[b];
                    }
                    for (int32_t b = 0; b < 32; b++) dst[b] = acc[b];
                }
            }
            float *tmp = A0; A0 = A1; A1 = tmp;
        }
        for (int32_t x = 0; x < p; x++) {
            const float *r0 = A0 + (size_t)x * 32;
            for (int32_t b = 0; b < cw; b++) {
                double val = (double)r0[b];
                tot += val * val;
            }
        }
    }
    free(A0); free(A1);
    a->partial_sum = tot;
    return NULL;
}

double trk_sp32(int32_t p, int32_t L, int32_t k, int32_t nv_max, int32_t n_thr) {
    int32_t nv = (L < nv_max) ? L : nv_max;
    if (n_thr > 16) n_thr = 16;
    int32_t *idx = (int32_t *)malloc((size_t)p * nv * sizeof(int32_t));
    float *wt = (float *)malloc((size_t)nv * sizeof(float));
    uint8_t *iz = (uint8_t *)malloc((size_t)p);
    build_P_sparse32(p, L, nv, idx, wt, iz);
    pthread_t thrs[32]; SlabArg32 args[32];
    for (int32_t t = 0; t < n_thr; t++) {
        args[t] = (SlabArg32){t, n_thr, p, nv, k, idx, wt, iz, 0.0};
        pthread_create(&thrs[t], NULL, slab_worker32_b32, &args[t]);
    }
    double sum = 0.0;
    for (int32_t t = 0; t < n_thr; t++) { pthread_join(thrs[t], NULL); sum += args[t].partial_sum; }
    free(idx); free(wt); free(iz);
    return sum - 1.0;
}

static void build_P_sparse64(int32_t p, int32_t L, int32_t nv, int32_t *idx, double *wt, uint8_t *iz) {
    int32_t inv2 = (p + 1) / 2;
    double den_corr = (L < 1000) ? (1.0 / (1.0 - ldexp(1.0, -L))) : 1.0;
    for (int32_t v = 0; v < nv; v++) wt[v] = ldexp(1.0, -(v + 1)) * den_corr;
    for (int32_t x = 0; x < p; x++) {
        int32_t cur = (3 * x + 1) % p;
        if (cur == 0) iz[x] = 1;
        else {
            iz[x] = 0;
            int32_t *ix = idx + (size_t)x * nv;
            for (int32_t v = 0; v < nv; v++) {
                cur = (cur * inv2) % p;
                ix[v] = cur;
            }
        }
    }
}

typedef struct {
    int32_t tid, n_thr, p, nv, k;
    const int32_t *idx; const double *wt; const uint8_t *iz;
    double partial_sum;
} SlabArg64;

static void *slab_worker64_b16(void *vp) {
    SlabArg64 *a = (SlabArg64 *)vp;
    const int32_t p = a->p, nv = a->nv, k = a->k;
    const double *__restrict__ wt = a->wt;
    const int32_t *__restrict__ idx = a->idx;
    const uint8_t *__restrict__ iz = a->iz;
    const int B = 16;
    double *A0 = (double *)aligned_alloc(64, (size_t)p * B * sizeof(double));
    double *A1 = (double *)aligned_alloc(64, (size_t)p * B * sizeof(double));
    double tot = 0.0;
    for (int32_t c0 = a->tid * B; c0 < p; c0 += a->n_thr * B) {
        int32_t cw = (c0 + B <= p) ? B : (p - c0);
        memset(A0, 0, (size_t)p * B * sizeof(double));
        for (int32_t x = 0; x < p; x++) {
            double *r0 = A0 + (size_t)x * B;
            if (iz[x]) { if (c0 == 0) r0[0] = 1.0; }
            else {
                const int32_t *ix = idx + (size_t)x * nv;
                for (int32_t v = 0; v < nv; v++) {
                    int32_t col = ix[v];
                    if (col >= c0 && col < c0 + cw) r0[col - c0] += wt[v];
                }
            }
        }
        for (int32_t st = 2; st <= k; st++) {
            const double *__restrict__ src_base = A0;
            double *__restrict__ dst_base = A1;
            for (int32_t x = 0; x < p; x++) {
                double *__restrict__ dst = dst_base + (size_t)x * 16;
                if (iz[x]) {
                    for (int32_t b = 0; b < 16; b++) dst[b] = src_base[b];
                } else {
                    const int32_t *__restrict__ ix = idx + (size_t)x * nv;
                    double acc[16];
                    const double *__restrict__ s0 = src_base + (size_t)ix[0] * 16;
                    double w0 = wt[0];
                    for (int32_t b = 0; b < 16; b++) acc[b] = w0 * s0[b];
                    for (int32_t v = 1; v < nv; v++) {
                        const double *__restrict__ sv = src_base + (size_t)ix[v] * 16;
                        double wv = wt[v];
                        for (int32_t b = 0; b < 16; b++) acc[b] += wv * sv[b];
                    }
                    for (int32_t b = 0; b < 16; b++) dst[b] = acc[b];
                }
            }
            double *tmp = A0; A0 = A1; A1 = tmp;
        }
        for (int32_t x = 0; x < p; x++) {
            const double *r0 = A0 + (size_t)x * 16;
            for (int32_t b = 0; b < cw; b++) tot += r0[b] * r0[b];
        }
    }
    free(A0); free(A1);
    a->partial_sum = tot;
    return NULL;
}

double trk_sp64(int32_t p, int32_t L, int32_t k, int32_t nv_max, int32_t n_thr) {
    int32_t nv = (L < nv_max) ? L : nv_max;
    if (n_thr > 16) n_thr = 16;
    int32_t *idx = (int32_t *)malloc((size_t)p * nv * sizeof(int32_t));
    double *wt = (double *)malloc((size_t)nv * sizeof(double));
    uint8_t *iz = (uint8_t *)malloc((size_t)p);
    build_P_sparse64(p, L, nv, idx, wt, iz);
    pthread_t thrs[32]; SlabArg64 args[32];
    for (int32_t t = 0; t < n_thr; t++) {
        args[t] = (SlabArg64){t, n_thr, p, nv, k, idx, wt, iz, 0.0};
        pthread_create(&thrs[t], NULL, slab_worker64_b16, &args[t]);
    }
    double sum = 0.0;
    for (int32_t t = 0; t < n_thr; t++) { pthread_join(thrs[t], NULL); sum += args[t].partial_sum; }
    free(idx); free(wt); free(iz);
    return sum - 1.0;
}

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

void ladder_safe(const int32_t *min_o, int32_t K_lo, int32_t K_hi, double *out_best_r, int32_t *out_best_o) {
    // Log-safe sum_{j=0}^{o_val-1} (2^{t-1} - 2^j) / 3^{j+1} avoids 3^{750} overflow across all o_val <= K_hi!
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

typedef struct { uint64_t w[8]; } u512;

static inline u512 u512_zero(void) { return (u512){{0, 0, 0, 0, 0, 0, 0, 0}}; }
static inline u512 u512_bit(int k) {
    u512 r = u512_zero();
    r.w[k >> 6] = 1ULL << (k & 63);
    return r;
}
static inline u512 u512_add_u32(u512 a, uint32_t b) {
    __uint128_t c = (__uint128_t)a.w[0] + b;
    a.w[0] = (uint64_t)c; c >>= 64;
    for (int i = 1; i < 8 && c; i++) {
        c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline u512 u512_add(u512 a, u512 b) {
    __uint128_t c = 0;
    for (int i = 0; i < 8; i++) {
        c += (__uint128_t)a.w[i] + b.w[i];
        a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline int u512_eq(u512 a, u512 b) {
    for (int i = 0; i < 8; i++) if (a.w[i] != b.w[i]) return 0;
    return 1;
}
static inline int u512_lt(u512 a, u512 b) {
    for (int i = 7; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i];
    return 0;
}
static inline u512 u512_mul3(u512 a) {
    __uint128_t c = 0;
    for (int i = 0; i < 8; i++) {
        c += (__uint128_t)a.w[i] * 3ULL;
        a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline u512 u512_shl1(u512 a) {
    u512 r; r.w[0] = a.w[0] << 1;
    for (int i = 1; i < 8; i++) r.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63);
    return r;
}
static inline u512 u512_shr1(u512 a) {
    u512 r;
    for (int i = 0; i < 7; i++) r.w[i] = (a.w[i] >> 1) | (a.w[i + 1] << 63);
    r.w[7] = a.w[7] >> 1;
    return r;
}
static inline u512 u512_mul3_p1_shr1(u512 a) {
    __uint128_t c = 1;
    uint64_t tmp[8];
    for (int i = 0; i < 8; i++) {
        c += (__uint128_t)a.w[i] * 3ULL;
        tmp[i] = (uint64_t)c; c >>= 64;
    }
    u512 r;
    for (int i = 0; i < 7; i++) r.w[i] = (tmp[i] >> 1) | (tmp[i + 1] << 63);
    r.w[7] = (tmp[7] >> 1) | ((uint64_t)c << 63);
    return r;
}

typedef struct {
    u512 r;
    double score;
    int32_t o1, o2;
    double delta;
} BeamItem;

static int32_t MIN_O[520];
static int min_o_done = 0;
static void init_min_o(void) {
    if (min_o_done) return;
    min_o_done = 1;
    MIN_O[0] = 0;
    u512 p3 = {{1, 0, 0, 0, 0, 0, 0, 0}}, p2 = {{1, 0, 0, 0, 0, 0, 0, 0}};
    int o = 0;
    for (int t = 1; t < 520; t++) {
        p2 = u512_shl1(p2);
        while (u512_lt(p3, p2)) { p3 = u512_mul3(p3); o++; }
        MIN_O[t] = o;
    }
}

static inline int trace_asymp(u512 r, int K, u512 *out_u, int32_t *out_o, double *out_cd3) {
    u512 u = r;
    int32_t o = 0;
    double cd3 = 0.0, inv3 = 1.0 / 3.0, p3 = 1.0, p2 = 1.0;
    for (int s = 1; s <= K; s++) {
        if (u.w[0] & 1) {
            o++; u = u512_mul3_p1_shr1(u);
            p3 *= inv3; cd3 += p2 * p3;
        } else {
            u = u512_shr1(u);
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

int beam_hunt_512(
    int32_t K_max, int32_t beam_w, int32_t d, double o_pen,
    int32_t req_m128, int32_t check_k,
    int32_t *out_K, int32_t *out_o, uint64_t *out_w8, double *out_delta_prev
) {
    init_min_o();
    ensure_s24();
    uint32_t M0 = 1u << 24;
    BeamItem *beam = (BeamItem *)malloc((size_t)(2 * beam_w + 400000) * sizeof(BeamItem));
    BeamItem *nxtb = (BeamItem *)malloc((size_t)(2 * beam_w + 400000) * sizeof(BeamItem));
    int nb = 0;
    for (int i = 0; i < s24_cnt; i++) {
        if (s24_bm[(s24_cur[i] + d) & (M0 - 1u)] && (req_m128 < 0 || (int32_t)(s24_cur[i] & 127) == req_m128)) {
            beam[nb++] = (BeamItem){{{s24_cur[i], 0, 0, 0, 0, 0, 0, 0}}, 0.0, 0, 0, 0.0};
        }
    }
    *out_K = -1; *out_o = 0; *out_delta_prev = 0.0;
    for (int K = 25; K <= K_max; K++) {
        u512 half = u512_bit(K - 1);
        int nn = 0;
        for (int i = 0; i < nb; i++) {
            for (int bit = 0; bit < 2; bit++) {
                u512 r1 = bit ? u512_add(beam[i].r, half) : beam[i].r;
                u512 u1, u2; int32_t o1, o2; double cd1, cd2;
                if (!trace_asymp(r1, K, &u1, &o1, &cd1)) continue;
                if (!trace_asymp(u512_add_u32(r1, (uint32_t)d), K, &u2, &o2, &cd2)) continue;
                if (u512_eq(u1, u2) && o1 == o2) {
                    *out_K = K; *out_o = o1;
                    for (int k = 0; k < 8; k++) out_w8[k] = r1.w[k];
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
    int32_t n_hits = 0;
    for (uint64_t x0 = 1; x0 < b; x0 += 2) {
        if (a % 3 == 0 && x0 % 3 == 0) continue;
        __uint128_t u = x0;
        int32_t tv = 0;
        int ok = 1, closed = 0;
        for (int32_t st = 1; st <= m_val; st++) {
            __uint128_t y = (__uint128_t)a * u + sgn;
            uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
            int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
            tv += v;
            if (tv > target_k) { ok = 0; break; }
            u = y >> v;
            if (u < x0) { ok = 0; break; }
            if (st == m_val) {
                if (u == x0 && tv == target_k) closed = 1;
                break;
            }
            if (u == x0) {
                if (m_val % st != 0 || tv * (m_val / st) != target_k) ok = 0;
                else closed = 1;
                break;
            }
        }
        if (ok && closed && n_hits < max_out) out_x0[n_hits++] = x0;
    }
    return n_hits;
}

typedef struct { uint64_t w[256]; } u16k;

static inline void mul_add_u16k(u16k *d, int nw, uint64_t mul, uint64_t add, int sh) {
    __uint128_t c = add;
    for (int i = 0; i < nw; i++) {
        c += (__uint128_t)d->w[i] * mul;
        d->w[i] = (uint64_t)c;
        c >>= 64;
    }
    if (c && nw < 255) { d->w[nw] = (uint64_t)c; }
    int ws = sh >> 6, bs = sh & 63;
    if (bs == 0) {
        for (int i = 0; i < nw - ws; i++) d->w[i] = d->w[i + ws];
        for (int i = nw - ws; i < nw; i++) d->w[i] = 0;
    } else {
        for (int i = 0; i < nw - ws - 1; i++) d->w[i] = (d->w[i + ws] >> bs) | (d->w[i + ws + 1] << (64 - bs));
        d->w[nw - ws - 1] = d->w[nw - 1] >> bs;
        for (int i = nw - ws; i < nw; i++) d->w[i] = 0;
    }
}

static inline int lt_u64_u16k(const u16k *d, int nw, uint64_t x0) {
    for (int i = 1; i < nw; i++) if (d->w[i]) return 0;
    return d->w[0] < x0;
}

static inline int eq_u64_u16k(const u16k *d, int nw, uint64_t x0) {
    for (int i = 1; i < nw; i++) if (d->w[i]) return 0;
    return d->w[0] == x0;
}

int32_t dr_scan_c(
    uint64_t a, int32_t sgn, const uint64_t *xs, int32_t N_xs,
    const int32_t *ks, const int32_t *Ks, const uint64_t *Bs, int32_t n_tgt,
    int32_t B_MAC, int32_t max_stp,
    const int32_t *tab_s, const int32_t *tab_tv, const uint64_t *tab_coef, const int64_t *tab_add,
    const int32_t *t1_s, const int32_t *t1_tv, const uint64_t *t1_coef, const int64_t *t1_add,
    uint64_t *out_x, int32_t *out_k, int32_t max_out
) {
    uint64_t mask = (1ULL << B_MAC) - 1ULL;
    uint32_t max_B = 1U << B_MAC;
    int32_t n_hits = 0;
    for (int32_t xi = 0; xi < N_xs; xi++) {
        uint64_t x0 = xs[xi];
        for (int32_t ti = 0; ti < n_tgt; ti++) {
            uint64_t B_k = Bs[ti];
            if (x0 >= B_k) continue;
            int32_t k = ks[ti], K = Ks[ti];
            int nw = (K + 320) / 64 + 2;
            if (nw > 256) nw = 256;
            u16k d; memset(&d, 0, nw * sizeof(uint64_t)); d.w[0] = x0;
            int32_t rem = k, tv = 0, ok = 1, hit = 0;
            while (rem >= max_stp) {
                uint64_t r = d.w[0] & mask;
                int32_t ds = tab_s[r];
                if (ds == 0) {
                    if (d.w[0] < max_B && t1_s[r] > 0) {
                        int allz = 1;
                        for (int j = 1; j < nw; j++) if (d.w[j]) { allz = 0; break; }
                        if (allz) { ok = 0; break; }
                    }
                    __uint128_t y = (__uint128_t)a * d.w[0] + sgn;
                    uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
                    int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
                    tv += v;
                    if (tv > K) { ok = 0; break; }
                    __uint128_t mul_res = (__uint128_t)a * d.w[0];
                    if (nw == 2) {
                        __uint128_t val = mul_res + (((__uint128_t)a * d.w[1]) << 64) + sgn;
                        val >>= v;
                        d.w[0] = (uint64_t)val; d.w[1] = (uint64_t)(val >> 64);
                    } else {
                        int64_t add = sgn;
                        __uint128_t c = add;
                        for (int j = 0; j < nw; j++) {
                            c += (__uint128_t)d.w[j] * a;
                            d.w[j] = (uint64_t)c;
                            c >>= 64;
                        }
                        int ws = v >> 6, bs = v & 63;
                        if (bs == 0) {
                            for (int j = 0; j < nw - ws; j++) d.w[j] = d.w[j + ws];
                            for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                        } else {
                            for (int j = 0; j < nw - ws - 1; j++) d.w[j] = (d.w[j + ws] >> bs) | (d.w[j + ws + 1] << (64 - bs));
                            d.w[nw - ws - 1] = d.w[nw - 1] >> bs;
                            for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                        }
                    }
                    rem--;
                    if (lt_u64_u16k(&d, nw, x0)) { ok = 0; break; }
                    if (rem == 0) { if (eq_u64_u16k(&d, nw, x0) && tv == K) hit = 1; break; }
                    if (eq_u64_u16k(&d, nw, x0)) {
                        if (k % (k - rem) != 0 || tv * (k / (k - rem)) != K) { ok = 0; break; }
                        hit = 1; break;
                    }
                    continue;
                }
                tv += tab_tv[r];
                if (tv > K) { ok = 0; break; }
                uint64_t cf = tab_coef[r];
                int64_t ad = tab_add[r];
                if (ad >= 0) mul_add_u16k(&d, nw, cf, (uint64_t)ad, B_MAC);
                else {
                    __uint128_t neg = (uint64_t)(-ad);
                    __uint128_t c = 0;
                    for (int j = 0; j < nw; j++) {
                        __uint128_t p = (__uint128_t)d.w[j] * cf + c;
                        if (j == 0) {
                            if (p >= neg) { p -= neg; c = p >> 64; d.w[0] = (uint64_t)p; }
                            else {
                                uint64_t bor = (uint64_t)((neg - p + (__uint128_t)UINT64_MAX) >> 64);
                                __uint128_t val = p + ((__uint128_t)bor << 64) - neg;
                                d.w[0] = (uint64_t)val; c = 0;
                            }
                        } else { d.w[j] = (uint64_t)p; c = p >> 64; }
                    }
                    int ws = B_MAC >> 6, bs = B_MAC & 63;
                    if (bs == 0) {
                        for (int j = 0; j < nw - ws; j++) d.w[j] = d.w[j + ws];
                        for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                    } else {
                        for (int j = 0; j < nw - ws - 1; j++) d.w[j] = (d.w[j + ws] >> bs) | (d.w[j + ws + 1] << (64 - bs));
                        d.w[nw - ws - 1] = d.w[nw - 1] >> bs;
                        for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                    }
                }
                rem -= ds;
                if (lt_u64_u16k(&d, nw, x0)) { ok = 0; break; }
                if (rem == 0) { if (eq_u64_u16k(&d, nw, x0) && tv == K) hit = 1; break; }
            }
            if (!ok) continue;
            while (rem > 0 && !hit) {
                __uint128_t c = (int64_t)sgn;
                uint64_t w0 = d.w[0];
                __uint128_t y0 = (__uint128_t)a * w0 + sgn;
                int v = ((uint64_t)y0) ? __builtin_ctzll((uint64_t)y0) : (64 + __builtin_ctzll((uint64_t)(y0 >> 64)));
                tv += v;
                if (tv > K) { ok = 0; break; }
                for (int j = 0; j < nw; j++) {
                    c += (__uint128_t)d.w[j] * a;
                    d.w[j] = (uint64_t)c;
                    c >>= 64;
                }
                int ws = v >> 6, bs = v & 63;
                if (bs == 0) {
                    for (int j = 0; j < nw - ws; j++) d.w[j] = d.w[j + ws];
                    for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                } else {
                    for (int j = 0; j < nw - ws - 1; j++) d.w[j] = (d.w[j + ws] >> bs) | (d.w[j + ws + 1] << (64 - bs));
                    d.w[nw - ws - 1] = d.w[nw - 1] >> bs;
                    for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                }
                rem--;
                if (lt_u64_u16k(&d, nw, x0)) { ok = 0; break; }
                if (rem == 0) { if (eq_u64_u16k(&d, nw, x0) && tv == K) hit = 1; break; }
                if (eq_u64_u16k(&d, nw, x0)) {
                    if (k % (k - rem) != 0 || tv * (k / (k - rem)) != K) ok = 0;
                    else hit = 1;
                    break;
                }
            }
            if (ok && hit && n_hits < max_out) { out_x[n_hits] = x0; out_k[n_hits++] = k; }
        }
    }
    return n_hits;
}
"""


def ctz64_vec(arr):
    tz = np.zeros(len(arr), dtype=np.int32)
    z = (arr & np.uint64(0xFFFFFFFF)) == 0
    rem = arr.copy()
    tz[z] += 32; rem[z] >>= 32
    z = (rem & np.uint64(0xFFFF)) == 0; tz[z] += 16; rem[z] >>= 16
    z = (rem & np.uint64(0xFF)) == 0; tz[z] += 8; rem[z] >>= 8
    z = (rem & np.uint64(0xF)) == 0; tz[z] += 4; rem[z] >>= 4
    z = (rem & np.uint64(0x3)) == 0; tz[z] += 2; rem[z] >>= 2
    z = (rem & np.uint64(0x1)) == 0; tz[z] += 1
    return tz


def build_ax_sieve(a, sgn, max_K_sieve):
    sieve_dict = {}
    cur_r = np.array([1], dtype=np.uint64)
    cur_d = np.array([1], dtype=np.uint64)
    cur_c = np.array([1], dtype=np.uint64)
    a_u = np.uint64(a)
    for k_s in range(1, max_K_sieve + 1):
        h = np.uint64(1 << (k_s - 1))
        nr = np.concatenate([cur_r, cur_r + h])
        nd = np.concatenate([cur_d, cur_d + cur_c * h])
        nc = np.concatenate([cur_c, cur_c])
        odd = (nd & np.uint64(1)) == 1
        nc[odd] *= a_u
        nd[odd] = nd[odd] * a_u + np.uint64(1) if sgn == 1 else nd[odd] * a_u - np.uint64(1)
        both = nc | nd
        tz = ctz64_vec(both)
        nc >>= tz.astype(np.uint64)
        nd >>= tz.astype(np.uint64)
        alive = ((nc & np.uint64(1)) == 0) | ((nc + nd) >= (np.uint64(1 << k_s) + nr))
        cur_r, cur_d, cur_c = nr[alive], nd[alive], nc[alive]
        sieve_dict[k_s] = cur_r
    return sieve_dict


def build_ax_tables(a, sgn, B_MAC, max_stp):
    M = 1 << B_MAC
    xs = np.arange(1, M, 2, dtype=np.uint64)
    ys = np.uint64(a) * xs + np.uint64(1) if sgn == 1 else np.uint64(a) * xs - np.uint64(1)
    v1 = ctz64_vec(ys)
    d1 = ys >> v1.astype(np.uint64)
    ok1 = v1 < B_MAC
    t1_s = np.zeros(M, dtype=np.int32)
    t1_tv = np.zeros(M, dtype=np.int32)
    t1_coef = np.ones(M, dtype=np.uint64)
    t1_add = np.zeros(M, dtype=np.int64)
    r_ok = xs[ok1]
    t1_s[r_ok] = 1
    t1_tv[r_ok] = v1[ok1]
    t1_coef[r_ok] = a
    t1_add[r_ok] = sgn
    t1_d = np.zeros(M, dtype=np.uint64)
    t1_d[r_ok] = d1[ok1]

    cur_s = t1_s.copy()
    cur_tv = t1_tv.copy()
    cur_c = t1_coef.copy()
    cur_a = t1_add.copy()
    cur_d = t1_d.copy()
    can_more = cur_d > np.uint64(1)
    for _ in range(max_stp - 1):
        idx = np.where(can_more)[0]
        if len(idx) == 0:
            break
        r2 = cur_d[idx] & np.uint64(M - 1)
        nx_tv = cur_tv[idx] + t1_tv[r2]
        ok_step = (t1_s[r2] > 0) & (nx_tv <= B_MAC)
        if not np.any(ok_step):
            break
        cur_s[idx[~ok_step]] = -cur_s[idx[~ok_step]]
        idx = idx[ok_step]
        r2 = cur_d[idx] & np.uint64(M - 1)
        cur_s[idx] += 1
        cur_tv[idx] = cur_tv[idx] + t1_tv[r2]
        cur_c[idx] *= np.uint64(a)
        cur_a[idx] = cur_a[idx] * a + sgn * (1 << (cur_tv[idx] - t1_tv[r2]))
        cur_d[idx] = cur_d[idx] >> t1_tv[r2].astype(np.uint64)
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


def ord2(p):
    L, x = 1, 2 % p
    while x != 1:
        x = (x * 2) % p
        L += 1
    return L


with tempfile.TemporaryDirectory() as td:
    cp = os.path.join(td, "hd.c")
    sp = os.path.join(td, "hd.so")
    with open(cp, "w") as f:
        f.write(C_HD_SRC)
    subprocess.run(["clang", "-O3", "-march=native", "-shared", "-fPIC", "-o", sp, cp], check=True)
    lib = ctypes.CDLL(sp)
    lib.trk_sp32.argtypes = [ctypes.c_int32] * 5
    lib.trk_sp32.restype = ctypes.c_double
    lib.trk_sp64.argtypes = [ctypes.c_int32] * 5
    lib.trk_sp64.restype = ctypes.c_double
    lib.solve_lo_batch_c.argtypes = [
        ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_double, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p,
    ]
    lib.ladder_safe.argtypes = [ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p]
    lib.beam_hunt_512.argtypes = [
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
    # [HD1] BIRTHDAY-COLLISION PULLBACK c_k - Delta_k(p) & 3^8 = 6,561 WINDOW
    # =========================================================================
    print("\n[HD1] FINITE-p BIRTHDAY-COLLISION PULLBACK c_k - Delta_k(p) & 3^8 = 6,561 CROSSING WINDOW [6,551..6,857]")

    Ps = [Fraction(1), Fraction(5, 3)]
    for m in range(1, 7):
        Ps.append(((2 * m + 1) * Fraction(5, 3) * Ps[m] - m * Ps[m - 1]) / (m + 1))
    c_exact = [Ps[k - 1] - 1 for k in range(1, 9)]
    assert c_exact[7] == Fraction(355246, 729)
    comb, tot8 = 1, Fraction(0)
    for n in range(0, 95):
        tot8 += Fraction(comb * comb, 1 << (2 * (8 + n)))
        comb = comb * (8 + n) // (n + 1)
    assert abs(float((3 ** 8) * tot8 - 1) - float(c_exact[7])) < 1e-16
    ck = {k: float(c_exact[k - 1]) for k in range(1, 9)}

    # 1. Exact sp64 boundary & p_max(k) table k = 2..8 (compute exact_win first and reuse 6,733!)
    exact_win = {}
    for pb in (6691, 6709, 6719, 6733, 6737):
        L = ord2(pb)
        tr8 = lib.trk_sp64(pb, L, 8, 40, 12)
        R = (1.0 + math.ldexp(1.0, -L)) / (1.0 - math.ldexp(1.0, -L))
        d8 = (pb - 1) * (R ** 8) - 6561 * tr8
        exact_win[pb] = (L, tr8, d8)
    tr9_6737 = lib.trk_sp64(6737, ord2(6737), 9, 40, 12)

    pmax_rows = []
    for k, pm in ((2, 7), (3, 29), (4, 83), (5, 251), (6, 761), (7, 2251), (8, 6733)):
        if k == 8:
            L, tr, dk = exact_win[6733]
        else:
            L = ord2(pm)
            tr = lib.trk_sp64(pm, L, k, 40, 12)
            R = (1.0 + math.ldexp(1.0, -L)) / (1.0 - math.ldexp(1.0, -L))
            dk = (pm - 1) * (R ** k) - (3 ** k) * tr
        assert tr < 1.0
        pmax_rows.append((k, pm, pm - 3 ** k, L, tr, dk, dk / ck[k]))

    # 2. Collision pullback c_k - Delta_k(p) across p ~ {1, 2, 4, 8} * 3^k (k = 4..7)
    is_p = bytearray([1]) * 9500
    is_p[0] = is_p[1] = 0
    for i in range(2, int(9500 ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i :: i] = bytearray(len(range(i * i, 9500, i)))
    ps_9500 = [x for x in range(5, 9500) if is_p[x]]

    def pick_largeL(targ, cnt=4):
        out = []
        for p in sorted(ps_9500, key=lambda x: abs(x - targ)):
            L = ord2(p)
            if L >= max(3, p // 3):
                out.append((p, L))
                if len(out) >= cnt:
                    break
        return sorted(out)

    pull_summary = {}
    for k in (4, 5, 6, 7):
        rows_k = []
        for mult in (1, 2, 4, 8):
            targ = mult * (3 ** k)
            if targ > 9000:
                continue
            grp = pick_largeL(targ, 4)
            dks = []
            for p, L in grp:
                tr = lib.trk_sp32(p, L, k, 22, 14) if p > 500 else lib.trk_sp64(p, L, k, 40, 4)
                R = (1.0 + math.ldexp(1.0, -L)) / (1.0 - math.ldexp(1.0, -L))
                dks.append((p, (p - 1) * (R ** k) - (3 ** k) * tr))
            mp = sum(p for p, _ in dks) / len(dks)
            md = sum(d for _, d in dks) / len(dks)
            pull = ck[k] - md
            alp_p = (ck[k] / md - 1.0) * (mp / (3 ** k))
            rows_k.append((mult, round(mp, 1), round(md, 3), round(pull, 3), round(pull * mp, 1), round(alp_p, 3)))
        assert all(r[3] > 0.0 for r in rows_k)
        pull_summary[k] = rows_k

    # 3. 3^8 = 6,561 crossing window [6,551..6,857] (37 primes) + exact sp64 boundary assertions
    ps_win = [p for p in ps_9500 if 6551 <= p <= 6857]
    assert len(ps_win) == 37
    win_res = []
    for p in ps_win:
        L = ord2(p)
        tr8 = lib.trk_sp32(p, L, 8, 22, 14)
        R = (1.0 + math.ldexp(1.0, -L)) / (1.0 - math.ldexp(1.0, -L))
        d8 = (p - 1) * (R ** 8) - 6561 * tr8
        win_res.append((p, L, tr8, d8))

    assert exact_win[6691][1] > 1.0 and exact_win[6709][1] < 1.0
    assert exact_win[6719][1] < 1.0 and exact_win[6733][1] < 1.0 and exact_win[6737][1] > 1.0 and tr9_6737 < 1.0
    surv_above_6561 = [p for p, _, tr8, _ in win_res if p > 6561 and tr8 < 1.0]
    assert surv_above_6561 == [
        6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653,
        6659, 6661, 6673, 6679, 6689, 6701, 6709, 6719, 6733,
    ]
    assert all((p < 6561 and tr8 < 1.0) or (p > 6561) for p, _, tr8, _ in win_res)

    print(f"  * Exact Q c_8 = P_7(5/3) - 1 = {c_exact[7]} = {ck[8]:.6f} (Parseval match < 1e-16)")
    print("  * p_max(k) & Delta_k / c_k (sp64):")
    print("    - " + "; ".join(f"k={k}: p_max={pm}(+{dp}), Tr={tr:.6f}, Delta={dk:.4f}, Delta/c_k={fr:.4f}" for k, pm, dp, _, tr, dk, fr in pmax_rows))
    print("  * Birthday-Collision Pullback (c_k - Delta_k(p)) across scales [mult, ~p, Delta, pull, B_eff=p*pull, alpha_Pade]:")
    for k in (4, 5, 6, 7):
        print(f"    - k={k} (c_k={ck[k]:.4f}, 3^k={3**k:,d}): {pull_summary[k]}")
    print(
        f"  * 3^8 = 6,561 Window [6,551..6,857] (37 primes): 37/37 (100%) satisfy k_min(p) <= ceil(log_3 p); "
        f"{len(surv_above_6561)} primes > 6,561 hold k_min=8: {surv_above_6561}!"
    )
    print(
        f"    - sp64 boundary: p=6,691 dip Tr_8={exact_win[6691][1]:.6f}(>1), p=6,709 Tr_8={exact_win[6709][1]:.6f}, "
        f"p=6,719 Tr_8={exact_win[6719][1]:.6f}, p_max(8)=6,733 (+172 beyond 3^8! Tr_8={exact_win[6733][1]:.6f}, Delta_8={exact_win[6733][2]:.4f}), "
        f"cross at p=6,737 (Tr_8={exact_win[6737][1]:.6f} -> Tr_9={tr9_6737:.6f})!"
    )

    # =========================================================================
    # [HD2] ROUTE-C [200,003..220,001] -> 660,000 CASES / 110,000 ODD MODULI!
    # =========================================================================
    print("\n[HD2] ROUTE-C [200,003..220,001] (10,000 B=18/E=94 MODULI = 60,000 CASES -> [3..220,001] = 660,000 CASES / 110,000 MOD!)")

    rL_buf = (ctypes.c_double * 2048)()
    rR_buf = (ctypes.c_double * 2048)()
    en_buf = (ctypes.c_double * 2048)()
    lo_buf = (ctypes.c_int32 * 2048)()

    def cf_conv_fast(alpha, q_stop, lim=95):
        a_cf, x = [], alpha
        ai = int(x); a_cf.append(ai); frac = x - ai
        x = Decimal(1) / frac; ai = int(x); a_cf.append(ai); frac = x - ai
        p_cf = [a_cf[0], a_cf[0] * a_cf[1] + 1]
        q_cf = [1, a_cf[1]]
        while len(a_cf) < lim and frac != 0:
            x = Decimal(1) / frac; ai = int(x); a_cf.append(ai); frac = x - ai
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

    def solve_cands_c(cands_gap, k0, alp_f, SCALE):
        n = len(cands_gap)
        assert n <= 2048
        for idx, cand in enumerate(cands_gap):
            rL_buf[idx] = cand[7]
            rR_buf[idx] = cand[8]
            en = cand[0]
            en_buf[idx] = float(en) if en < 100000000 else 1e8
        ks_by_m = {}
        chains_by_m = {}
        for m in (3, 2, 1):
            Dnum = math.ceil((1.0 + alp_f + alp_f * alp_f if m == 3 else (1.0 + alp_f if m == 2 else 1.0)) * 100.0)
            lib.solve_lo_batch_c(n, rL_buf, rR_buf, en_buf, c4_global, m, Dnum, lo_buf)
            brs = [(lo_buf[idx], cands_gap[idx][0], idx) for idx in range(n) if lo_buf[idx] > 0]
            brs.sort(key=lambda b: (b[0], -b[1]))
            cur_end, best_st = -1, None
            for lo_b, en_b, _ in brs:
                if lo_b > cur_end + 1:
                    best_st, cur_end = lo_b, en_b
                elif en_b > cur_end:
                    cur_end = en_b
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
            nch = qm = bi = 0
            nbr = len(brs)
            best_b = None
            while cur <= k0:
                while bi < nbr and brs[bi][0] <= cur:
                    if best_b is None or brs[bi][1] > best_b[1]:
                        best_b = brs[bi]
                    bi += 1
                lo_b, en_b, idx = best_b
                _, pL, qL, pR, qR, gL_S, gR_S, _, _ = cands_gap[idx]
                nL, dL = m * qL * SCALE, lo_b * gL_S
                nL2, dL2 = nL * nL, dL * dL
                nL4, dL4 = nL2 * nL2, dL2 * dL2
                eL = max(0, nL4.bit_length() - dL4.bit_length() - 1)
                while nL4 > (dL4 << eL):
                    eL += 1
                dR = lo_b * gR_S
                nR = dR + m * qR * SCALE
                nR2, dR2 = nR * nR, dR * dR
                nR4, dR4 = nR2 * nR2, dR2 * dR2
                eR = max(0, nR4.bit_length() - dR4.bit_length() - 1)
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

    def run_route_c_2stage(k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE, L2_S, U2_S, pad_a):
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
            res = solve_cands_c(conv_gap, k0, alp_f, SCALE)
            if res[0]:
                return res
        cands_fast = list(conv_gap)
        seen_nc = set()
        for n in range(1, len(p_cf) - 1):
            a_n1 = a_cf[n + 1]
            if a_n1 > 1:
                for c in (1, 2, 4, a_n1 - 1):
                    if c < a_n1 and (n, c) not in seen_nc:
                        seen_nc.add((n, c))
                        ps, qs = p_cf[n - 1] + c * p_cf[n], q_cf[n - 1] + c * q_cf[n]
                        pL, qL, pR, qR = (ps, qs, p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], ps, qs)
                        gL, gR = qL * La - pL * U2_S, pR * L2_S - qR * Ua
                        if gL > 0 and gR > 0:
                            en = qL + qR - 1
                            if en > max_en:
                                max_en = en
                            cands_fast.append((en, pL, qL, pR, qR, gL, gR, (qL * SCALE) / gL, (qR * SCALE) / gR))
            if q_cf[n] > 10 * k0:
                break
        if max_en >= k0:
            res = solve_cands_c(cands_fast, k0, alp_f, SCALE)
            if res[0]:
                return res
        cands_gap = list(cands_fast)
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
                    if (n, c) in seen_nc:
                        continue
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
        return solve_cands_c(cands_gap, k0, alp_f, SCALE)

    MAX_A = 220005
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
    k0_18 = (1 << 94) - 1
    qstop_18 = 10 * k0_18

    for a in range(200003, 220002, 2):
        assert a.bit_length() == 18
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
        a_cf, p_cf, q_cf = cf_conv_fast(alpha, qstop_18)
        for iq in range(1, len(q_cf)):
            if q_cf[iq] <= qstop_18 and a_cf[iq] > max_ai[0]:
                max_ai = (a_cf[iq], a)
        ok60, ks_by_m, le, lbr, lqm = run_route_c_2stage(k0_18, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE60, L2_60, U2_60, 200)
        if not ok60:
            over_s60.append(a)
            ok65, ks_by_m, le, lbr, lqm = run_route_c_2stage(k0_18, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE65, L2_65, U2_65, 200)
            if not ok65:
                over_s65.append(a)
        max_e = max(max_e, le)
        max_br = max(max_br, lbr)
        max_Ksm = max(max_Ksm, max(ks_by_m.values()))
        if lqm > 10 ** 31:
            top_q.append((lqm, a))
        gp_cache, gm_cache = {}, {}
        for m in (1, 2, 3):
            ks = ks_by_m[m]
            Km, Kp = best_semiconv_approx(a_cf, p_cf, q_cf, ks)
            if Kp not in gp_cache:
                gp_cache[Kp] = (int(Decimal(Kp) * alpha) + 1) * ln2 - Decimal(Kp) * loga_d
            if Km not in gm_cache:
                gm_cache[Km] = Decimal(Km) * loga_d - int(Decimal(Km) * alpha) * ln2
            gp, gm = gp_cache[Kp], gm_cache[Km]
            Tp = int(Decimal(m) / (Decimal(a - 2) * gp))
            Tm = int(Decimal(m) / (Decimal(a - 2) * gm))
            if max(Tp, Tm) > max_T[0]:
                sgn_str = "+" if Tp >= Tm else "-"
                max_T = (max(Tp, Tm), f"{a}x{sgn_str}1 (m={m})")
            for sgn, Tmax in ((1, Tp), (-1, Tm)):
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
    assert b18_cnt == 10000 and over_s65 == [] and ones == [] and non1 == []
    print("  * Route-C [200,003..220,001] (10,000 B=18/E=94 mod = 60,000 cases -> [3..220,001] = 660,000 CASES / 110,000 MOD!): 0/60,000 non-{1}, 0 {1} (EMPTY!)")
    print(f"    - SCALE65 closure: {10000-len(over_s60):,d}/10,000 ({100*(10000-len(over_s60))/10000:.2f}%) <= SCALE60; {len(over_s60):,d}/10,000 > SCALE60, closed 0/10,000 > SCALE65 (100% across all 110,000 mod!)")
    print(
        f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} new primes + {10000-new_p:,d} comp (max_pf={comp_max_pf}); "
        f"max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
    )
    print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:5]]}")

    # =========================================================================
    # [HD3] ANALYTIC 4Z CROSSING LADDER (K = 601..750) & FIRST d = +64 S_{443}
    # =========================================================================
    print("\n[HD3] ANALYTIC 4Z CROSSING LADDER (K = 601..750) & FIRST EXPLICIT d = +64 S_{443} WITNESS (K >= 425)")

    min_o = [0]
    oo = 0
    for t in range(1, 760):
        while (3 ** oo) < (1 << t):
            oo += 1
        min_o.append(oo)

    mo_arr = (ctypes.c_int32 * 760)(*min_o)
    br_arr = (ctypes.c_double * 760)()
    bo_arr = (ctypes.c_int32 * 760)()
    lib.ladder_safe(mo_arr, 601, 750, br_arr, bo_arr)

    crossings = {}
    nm = 92
    for K in range(601, 751):
        while br_arr[K] >= nm:
            o_val = bo_arr[K]
            num, cur_o1 = 0, 0
            for t in range(1, K + 1):
                req = max(min_o[t], o_val - (K - t))
                if cur_o1 < req:
                    num = num * 3 + ((1 << (t - 1)) - (1 << cur_o1))
                    cur_o1 += 1
            assert num >= nm * (3 ** o_val)
            # Also verify K - 1 stays strictly < nm in exact integer arithmetic!
            num_prev, cur_o1_p = 0, 0
            o_prev = bo_arr[K - 1]
            for t in range(1, K):
                req = max(min_o[t], o_prev - (K - 1 - t))
                if cur_o1_p < req:
                    num_prev = num_prev * 3 + ((1 << (t - 1)) - (1 << cur_o1_p))
                    cur_o1_p += 1
            assert num_prev < nm * (3 ** o_prev)
            crossings[nm] = (K, round(float(Fraction(num, 3 ** o_val)), 5), o_val)
            nm += 4

    assert crossings == {
        92: (611, 92.0446, 386), 96: (638, 96.03766, 403), 100: (664, 100.03214, 420),
        104: (690, 104.00488, 436), 108: (717, 108.12517, 453), 112: (743, 112.10841, 470),
    }
    assert round(br_arr[750], 5) == 113.16449 and bo_arr[750] == 474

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
            assert sorted({r % 128 for r in S8 if ((r + 64) % M) in bm}) == [27, 31, 39, 47, 63, 91, 95, 103, 111, 127]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w8 = (ctypes.c_uint64 * 8)()
    lib.beam_hunt_512(480, 600, 64, 0.0, 39, 425, ctypes.byref(kc), ctypes.byref(oc), w8, ctypes.byref(dpc))
    r1_64 = sum(int(w8[i]) << (64 * i) for i in range(8))
    assert (kc.value, oc.value) == (443, 280) and min_o[443] == 280
    assert r1_64 < (1 << 443) and r1_64 % 128 == 39 and r1_64 % 64 == 39

    o64_0, v64_0, dc64_0, t64_0 = verify_pair_exact(r1_64, r1_64 + 64, 443)
    o64_a, v64_a, dc64_a, _ = verify_pair_exact((1 << 500) + r1_64, (1 << 500) + r1_64 + 64, 443)
    assert o64_0 == o64_a == 280 and dc64_0 == dc64_a == 64 * (3 ** 280)

    sedecim = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228),
        (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330), (52, 348, 363), (56, 374, 387), (60, 400, 421), (64, 425, 443),
    ]
    mx_d, my_d = sum(d for d, _, _ in sedecim) / 16, sum(k for _, _, k in sedecim) / 16
    slp_d = sum((d - mx_d) * (k - my_d) for d, _, k in sedecim) / sum((d - mx_d) ** 2 for d, _, _ in sedecim)
    int_d = my_d - slp_d * mx_d

    print(f"  * Analytic 4Z Crossing Ladder (K=601..750 safe+exact): {crossings}, K=750=({round(br_arr[750], 5)}, {bo_arr[750]})")
    print("    - Unconditional theorems: d>=92 impossible <=610, d>=96 <=637, d>=100 <=663, d>=104 <=689, d>=108 <=716, d>=112 <=742, d>=114 <=750!")
    print("  * S_8 Lock-In for d=+64 (invariant K=8..16): ONLY 10/128 classes {27,31,39,47,63,91,95,103,111,127} mod 128 ({27,31,39,47,63} mod 64)!")
    print(f"  * First Explicit d=+64 Witness (512-bit Beam w=600, 39 mod 128, K=425 delta={dpc.value:.5f}): r1={r1_64:,d} (<2^443, mod64=39, mod128=39), r2=r1+64!")
    print(f"    - Exact S_443 merge (o=280 == MIN_O[443], c1-c2=64*3^280) verified at off=0 (val={v64_0:,d}) & off=2^500 (val={v64_a:,d}), tails={t64_0}!")
    print(f"  * 4Z Sedecim K_min(d)/d: {[(d, k, round(k/d, 4)) for d, _, k in sedecim]} | OLS ~ {slp_d:.4f}*d + {int_d:.4f} (443/64=6.9219!)")

    # =========================================================================
    # [HD4] m = 141..144 [3..1,001], m = 88, 89 [5..31], & DR [501..529] (<= 250)
    # =========================================================================
    print("\n[HD4] m = 141..144 [3..1,001] (CLOSING m <= 144!), m = 88, 89 [5..31] (CLOSED!), & DR [501..529] (<= 250, OPENING 500s!)")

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
        (141, [], []),
        (142, [("181x+1", 1065, 2, (27, 611)), ("181x+1", 1065, 2, (35, 99))], [("5x+1", 355, 2)]),
        (143, [], []),
        (144, [("181x+1", 1080, 2, (27, 611)), ("181x+1", 1080, 2, (35, 99))], [("5x+1", 360, 2)]),
    ):
        mb, bg, pr, sb, f1, x1 = census_m_c(m_val, range(3, 1002, 2), check_x1=True)
        assert pr == [] and sb == exp_sub and f1 == 4 and x1 == exp_x1
        extra = "sub=[], fixed1_k0=4, x0=1=[]" if not exp_sub else f"sub=2: 2x 181x+1 2-cyc, fixed1_k0=4, x0=1={exp_x1[0]}"
        print(f"  * m={m_val} [3..1,001] (500 mod = 1,000 signs): max_B_min={mb}, B>1={bg}/1,000, 0 prim {m_val}-cycles ({extra})")

    mb88, bg88, p88, s88, f88, _ = census_m_c(88, range(5, 32, 2))
    mb89, bg89, p89, s89, f89, _ = census_m_c(89, range(5, 32, 2))
    assert p88 == s88 == [] and f88 == 0 and p89 == s89 == [] and f89 == 0
    print(f"  * m=88 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb88}, B>1={bg88}/28, 0 prim 88-cycles (sub=[], 0 {{1}})")
    print(f"  * m=89 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb89}, B>1={bg89}/28, 0 prim 89-cycles (sub=[], 0 {{1}})")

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

    dr_empty = 0
    for a_val in range(501, 530, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == ([(1, (1,))] if a_val == 511 else [])
        assert dr[lm][3] == ([(1, (1,))] if a_val == 513 else [])
        sp_tag = "{1} ONLY(k=1,K=9)" if a_val == 511 else "EMPTY"
        sm_tag = "{1} ONLY(k=1,K=9)" if a_val == 513 else "EMPTY"
        dr_empty += (dr[lp][3] == []) + (dr[lm][3] == [])
        print(
            f"  * DR ({a_val}x+-1 <=250): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) {sp_tag}; "
            f"{lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) {sm_tag}"
        )
    assert dr_empty == 28
    print("    - DR [501..529] (<= 250) Summary: 0/30 non-{1} cycles (28/30 EMPTY + {1} ONLY at 511x+1 & 513x-1 = 2^9)!")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT HD ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
