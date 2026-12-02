#!/usr/bin/env python3
"""
Report HC (§11.215): LEGENDRE P_{k-1}(5/3) 3^7 CROSSING & k_min <= ceil(log_3 p) TO p = 2,357,
  ROUTE-C 600,000 CASES / 100,000 MODULI ([3..200,001]), 47,467 4-WAVE BLUEPRINT & d=+60 S_421, m<=140, & DR<=499!
  [HC1] Legendre P_{k-1}(5/3) Mechanism, Exact Q k=4 Discrepancies, & 3^7 = 2,187 Crossing (5 <= p <= 2,357, 348 Primes):
        - Verifies finite-L Negative-Binomial collision formula & exact Q k = 4 values F_4(p) vs c_4 = 218/27 for p in {5..23}
          (incl. p = 19 dip -1.220123 and p = 7 boost 10.101505).
        - Multi-threaded CBLAS Sweep across all 348 primes 5 <= p <= 2,357 (+ exact float64 boundary verification at
          {2,243, 2,251, 2,267}): 348/348 (100%) satisfy k_min(p) <= ceil(log_3 p)! Confirms 8 primes above 3^7 = 2,187
          survive at k_min = 7 through p_max(7) = 2,251 (float64 Tr_7 = 0.999414 < 1, +64 above 2,187!), with k_min = 8
          starting at consecutive prime p = 2,267 (Tr_7 = 1.003650 > 1 -> Tr_8 = 0.331767).
  [HC2] CROSS 600,000 ROUTE-C CASES / 100,000 ODD MODULI: [184,003..200,001] (8,000 B = 18 / E = 94 Moduli = 48,000 Cases):
        - Verifies 0/48,000 non-{1} & 0 {1} (EMPTY!) via 2-stage semiconvergent solver + C solve_lo_batch_c + exact
          integer 4th-power proofs, closing 0/8,000 > SCALE65 across [3..200,001] = 600,000 cases / 100,000 moduli!
  [HC3] 47,467 Odd-Step 4-Wave OPT K = 20 Blueprint (q in [77..272]) & First Explicit d = +60 S_{421} Witness (512-bit Beam):
        - Scans exact leaves, max_st_adv, and valley floors (80,740,352 -> 286,261,248 > B(47,467) = 285,817,587) for all
          4 balanced sub-waves + binPow specs for m in {20,000, 30,000, 41,000, 47,467}; captures S_8 lock-in {31,63,95} mod 128
          and first explicit d = +60 witness at K = 421 (o = 266 == MIN_O[421], 31 mod 128), verified exact at off = 0 & 2^470!
  [HC4] m = 137..140 [3..1,001] (closing 1 <= m <= 140!), m = 86, 87 [5..31] (CLOSED!), & DR [471..499] (<= 250, closing <= 499!).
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
ln3_100 = Decimal(3).ln()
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
print("REPORT HC: LEGENDRE 3^7 CROSSING <= 2,357, ROUTE-C 600K CASES, 47,467 4-WAVE & d=+60 S_421, m<=140, & DR<=499")
print("=" * 116)


# =============================================================================
# SHARED /tmp C KERNELS FOR [HC1] CBLAS MT, [HC2] ROUTE-C, [HC3] WAVES+512-BEAM, [HC4] CENSUS+DR
# =============================================================================
C_HC_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>

static void build_C32_c(int32_t p, int32_t L, float *C) {
    float invp = 1.0f / (float)p;
    int32_t nv = (L < 32) ? L : 32;
    int32_t inv2 = (p + 1) / 2;
    double den_corr = (L < 1000) ? (1.0 / (1.0 - ldexp(1.0, -L))) : 1.0;
    float p2v[32];
    for (int32_t v = 0; v < nv; v++) p2v[v] = (float)(ldexp(1.0, -(v + 1)) * den_corr);
    for (int32_t i = 0; i < p * p; i++) C[i] = -invp;
    for (int32_t x = 0; x < p; x++) {
        float *Cx = C + x * p;
        int32_t cur = (3 * x + 1) % p;
        if (cur == 0) Cx[0] += 1.0f;
        else {
            for (int32_t v = 0; v < nv; v++) {
                cur = (cur * inv2) % p;
                Cx[cur] += p2v[v];
            }
        }
    }
}

void build_C64_c(int32_t p, int32_t L, double *C) {
    double invp = 1.0 / (double)p;
    int32_t nv = (L < 64) ? L : 64;
    int32_t inv2 = (p + 1) / 2;
    double den_corr = (L < 1000) ? (1.0 / (1.0 - ldexp(1.0, -L))) : 1.0;
    double p2v[64];
    for (int32_t v = 0; v < nv; v++) p2v[v] = ldexp(1.0, -(v + 1)) * den_corr;
    for (int32_t i = 0; i < p * p; i++) C[i] = -invp;
    for (int32_t x = 0; x < p; x++) {
        double *Cx = C + x * p;
        int32_t cur = (3 * x + 1) % p;
        if (cur == 0) Cx[0] += 1.0;
        else {
            for (int32_t v = 0; v < nv; v++) {
                cur = (cur * inv2) % p;
                Cx[cur] += p2v[v];
            }
        }
    }
}

typedef struct {
    int32_t tid, n_threads, n_p;
    const int32_t *primes, *Ls;
    int32_t *out_km;
    double *out_tr;
} WorkerArg;

static void *frob_worker(void *vp) {
    WorkerArg *wa = (WorkerArg *)vp;
    size_t sz = (size_t)2400 * 2400 * sizeof(float);
    float *C = (float *)malloc(sz);
    float *C2 = (float *)malloc(sz);
    float *C3 = (float *)malloc(sz);
    float *W = (float *)malloc(sz);
    float *Z = (float *)malloc(sz);

    for (int32_t pi = wa->tid; pi < wa->n_p; pi += wa->n_threads) {
        int32_t p = wa->primes[pi], L = wa->Ls[pi];
        build_C32_c(p, L, C);
        int32_t n2 = p * p;
        cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, p, p, p, 1.0f, C, p, C, p, 0.0f, C2, p);
        float tr2 = cblas_sdot(n2, C2, 1, C2, 1);
        if (tr2 < 1.0f) { wa->out_km[pi] = 2; wa->out_tr[pi] = tr2; continue; }
        cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, p, p, p, 1.0f, C2, p, C, p, 0.0f, C3, p);
        float tr3 = cblas_sdot(n2, C3, 1, C3, 1);
        if (tr3 < 1.0f) { wa->out_km[pi] = 3; wa->out_tr[pi] = tr3; continue; }
        if (p <= 280) {
            cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, p, p, p, 1.0f, C2, p, C2, p, 0.0f, W, p);
            float tr4 = cblas_sdot(n2, W, 1, W, 1);
            if (tr4 < 1.0f) { wa->out_km[pi] = 4; wa->out_tr[pi] = tr4; continue; }
            cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, p, p, p, 1.0f, W, p, C, p, 0.0f, Z, p);
            float tr5 = cblas_sdot(n2, Z, 1, Z, 1);
            if (tr5 < 1.0f) { wa->out_km[pi] = 5; wa->out_tr[pi] = tr5; continue; }
            cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, p, p, p, 1.0f, C3, p, C3, p, 0.0f, W, p);
            float tr6 = cblas_sdot(n2, W, 1, W, 1);
            wa->out_km[pi] = 6; wa->out_tr[pi] = tr6;
        } else if (p <= 820) {
            cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, p, p, p, 1.0f, C3, p, C3, p, 0.0f, W, p);
            float tr6 = cblas_sdot(n2, W, 1, W, 1);
            if (tr6 < 1.0f) { wa->out_km[pi] = 6; wa->out_tr[pi] = tr6; continue; }
            cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, p, p, p, 1.0f, W, p, C, p, 0.0f, Z, p);
            float tr7 = cblas_sdot(n2, Z, 1, Z, 1);
            wa->out_km[pi] = 7; wa->out_tr[pi] = tr7;
        } else {
            cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, p, p, p, 1.0f, C2, p, C2, p, 0.0f, W, p);
            cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, p, p, p, 1.0f, W, p, C3, p, 0.0f, Z, p);
            float tr7 = cblas_sdot(n2, Z, 1, Z, 1);
            if (tr7 < 1.0f) { wa->out_km[pi] = 7; wa->out_tr[pi] = tr7; }
            else {
                cblas_sgemm(CblasRowMajor, CblasNoTrans, CblasNoTrans, p, p, p, 1.0f, Z, p, C, p, 0.0f, W, p);
                float tr8 = cblas_sdot(n2, W, 1, W, 1);
                wa->out_km[pi] = 8; wa->out_tr[pi] = tr8;
            }
        }
    }
    free(C); free(C2); free(C3); free(W); free(Z);
    return NULL;
}

void frob_2357_mt(int32_t n_p, const int32_t *primes, const int32_t *Ls, int32_t *out_km, double *out_tr, int32_t n_thr) {
    pthread_t thrs[16];
    WorkerArg args[16];
    for (int32_t t = 0; t < n_thr; t++) {
        args[t] = (WorkerArg){t, n_thr, n_p, primes, Ls, out_km, out_tr};
        pthread_create(&thrs[t], NULL, frob_worker, &args[t]);
    }
    for (int32_t t = 0; t < n_thr; t++) pthread_join(thrs[t], NULL);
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

int32_t build_s20_c(uint32_t *out_r, int32_t *out_sm20) {
    uint32_t *cur = (uint32_t *)malloc(60000 * sizeof(uint32_t));
    uint32_t *nxt = (uint32_t *)malloc(60000 * sizeof(uint32_t));
    cur[0] = 1; int cnt = 1;
    int32_t cur_sm = 0;
    for (uint32_t x = 5; x < 1024; x += 2) if (x % 3 != 0) cur_sm++;
    for (int k = 2; k <= 20; k++) {
        uint32_t M = 1u << k, half = M >> 1;
        int nc = 0;
        for (int pass = 0; pass < 2; pass++) {
            uint32_t off = pass ? half : 0;
            for (int i = 0; i < cnt; i++) {
                uint32_t r = cur[i] + off;
                uint64_t c = M, d = r;
                int drop = 0;
                while ((c & 1ULL) == 0) {
                    uint64_t yc = 3ULL * c, yd = 3ULL * d + 1ULL;
                    int tz = __builtin_ctzll(yc | yd);
                    yc >>= tz; yd >>= tz;
                    if ((yc & 1ULL) == 0) { c = yc; d = yd; }
                    else break;
                    if (c < M && (c + d < (uint64_t)M + r)) { drop = 1; break; }
                }
                if (!drop) nxt[nc++] = r;
            }
        }
        cnt = nc; memcpy(cur, nxt, cnt * sizeof(uint32_t));
        if (k >= 10 && k < 20) {
            uint32_t off = 1u << k;
            for (int i = 0; i < cnt; i++) if ((cur[i] + off) % 3 != 0) cur_sm++;
        }
    }
    *out_sm20 = cur_sm;
    memcpy(out_r, cur, cnt * sizeof(uint32_t));
    free(cur); free(nxt);
    return cnt;
}

void wave_syr_stats_c(
    int32_t q_lo, int32_t q_hi, int32_t n20, const uint32_t *s20,
    int64_t *out_cnt, int32_t *out_max_st, int32_t *out_max_v, uint64_t *out_arg_x
) {
    uint64_t M = 1ULL << 20;
    int64_t cnt = 0;
    int32_t mx_st = 0, mx_v = 0;
    uint64_t argx = 0;
    for (int32_t q = q_lo; q <= q_hi; q++) {
        uint64_t base = (uint64_t)q * M;
        for (int32_t i = 0; i < n20; i++) {
            uint64_t x0 = base + s20[i];
            if (x0 % 3ULL == 0) continue;
            cnt++;
            __uint128_t u = x0;
            int32_t st = 0;
            while (u >= x0) {
                st++;
                __uint128_t y = 3 * u + 1;
                int32_t v = (uint64_t)y ? __builtin_ctzll((uint64_t)y) : (64 + __builtin_ctzll((uint64_t)(y >> 64)));
                if (v > mx_v) mx_v = v;
                u = y >> v;
            }
            if (st > mx_st) { mx_st = st; argx = x0; }
        }
    }
    *out_cnt = cnt; *out_max_st = mx_st; *out_max_v = mx_v; *out_arg_x = argx;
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


def ord2(p):
    L, x = 1, 2 % p
    while x != 1:
        x = (x * 2) % p
        L += 1
    return L


with tempfile.TemporaryDirectory() as td:
    cp = os.path.join(td, "hc.c")
    sp = os.path.join(td, "hc.so")
    with open(cp, "w") as f:
        f.write(C_HC_SRC)
    subprocess.run(["clang", "-O3", "-march=native", "-framework", "Accelerate", "-shared", "-fPIC", "-o", sp, cp], check=True)
    lib = ctypes.CDLL(sp)
    lib.build_C64_c.argtypes = [ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p]
    lib.frob_2357_mt.argtypes = [ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32]
    lib.solve_lo_batch_c.argtypes = [
        ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_double, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p,
    ]
    lib.build_s20_c.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
    lib.build_s20_c.restype = ctypes.c_int32
    lib.wave_syr_stats_c.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_void_p] * 5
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
    # [HC1] LEGENDRE P_{k-1}(5/3) MECHANISM, k=4 EXACT Q, & 3^7 CROSSING TO 2,357
    # =========================================================================
    print("\n[HC1] LEGENDRE P_{k-1}(5/3) EXACT k=4 Q DISCREPANCY, 3^7 = 2,187 CROSSING, & k_min <= ceil(log_3 p) TO 2,357 (348 PRIMES)")

    def exact_f4_frac(p):
        L = ord2(p)
        den1 = (1 << L) - 1
        inv2 = (p + 1) // 2
        P = [[0] * p for _ in range(p)]
        for x in range(p):
            cur = (3 * x + 1) % p
            for v in range(1, L + 1):
                cur = (cur * inv2) % p
                P[x][cur] += 1 << (L - v)
        A = P
        for _ in range(3):
            A = [[sum(A[i][m] * P[m][j] for m in range(p)) for j in range(p)] for i in range(p)]
        tot_sq = sum(v * v for row in A for v in row)
        tr4 = Fraction(tot_sq, den1 ** 8) - 1
        R = Fraction((1 << L) + 1, den1)
        return L, (p - 1) * (R ** 4) - 81 * tr4

    c4_asym = Fraction(218, 27)
    f4_q = {p: exact_f4_frac(p) for p in (5, 7, 11, 13, 17, 19, 23)}
    assert f4_q[5][1] == Fraction(-3952, 9375) and f4_q[7][1] == Fraction(169776, 16807)
    assert f4_q[19][1] < 0 and f4_q[23][1] == Fraction(6336533921151353616, 3198742053207795623)

    is_p = bytearray([1]) * 2358
    is_p[0] = is_p[1] = 0
    for i in range(2, int(2358 ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i :: i] = bytearray(len(range(i * i, 2358, i)))
    ps_2357 = [x for x in range(5, 2358) if is_p[x]]
    Ls_2357 = [ord2(p) for p in ps_2357]
    assert len(ps_2357) == 348

    p_arr = np.ascontiguousarray(ps_2357, dtype=np.int32)
    L_arr = np.ascontiguousarray(Ls_2357, dtype=np.int32)
    km_arr = np.empty(348, dtype=np.int32)
    tr_arr = np.empty(348, dtype=np.float64)
    lib.frob_2357_mt(348, p_arr.ctypes.data, L_arr.ctypes.data, km_arr.ctypes.data, tr_arr.ctypes.data, 4)

    # Double-check the exact 3^7 = 2,187 boundary primes {2,243, 2,251, 2,267} in IEEE-754 float64!
    f64_2251 = {}
    for pb in (2243, 2251, 2267):
        Lb = ord2(pb)
        Cb = np.empty((pb, pb), dtype=np.float64)
        lib.build_C64_c(pb, Lb, Cb.ctypes.data)
        C2 = Cb @ Cb
        C3 = C2 @ Cb
        C4 = C2 @ C2
        C7 = C4 @ C3
        C8 = C7 @ Cb
        f64_2251[pb] = (float(np.dot(C7.ravel(), C7.ravel())), float(np.dot(C8.ravel(), C8.ravel())))
    assert f64_2251[2251][0] < 1.0 and f64_2251[2267][0] > 1.0 and f64_2251[2267][1] < 1.0

    tiers_2357 = {k: [] for k in range(2, 9)}
    for i, p in enumerate(ps_2357):
        km = int(km_arr[i])
        assert km <= math.ceil(math.log(p) / math.log(3.0))
        tiers_2357[km].append(p)
    assert tiers_2357[7][-1] == 2251 and tiers_2357[8][0] == 2267
    above_2187 = [p for p in tiers_2357[7] if p > 2187]
    assert above_2187 == [2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251]

    print(
        f"  * Exact Q k = 4 Discrepancies (c_4 = 218/27 = {float(c4_asym):.6f}): "
        + ", ".join(f"p={p}(L={f4_q[p][0]}): F4={float(f4_q[p][1]):.6f}(gap={float(c4_asym - f4_q[p][1]):+.4f})" for p in (5, 7, 11, 13, 17, 19, 23))
    )
    print(f"    - Exact p=5 F4={f4_q[5][1]}, p=7 F4={f4_q[7][1]}, p=19 dip F4={float(f4_q[19][1]):.6f} (< 0!), p=23 F4={f4_q[23][1]}")
    print(
        f"  * Frobenius Sweep 5 <= p <= 2,357 (348 primes, 4-thr CBLAS): 348/348 (100%) satisfy k_min(p) <= ceil(log_3 p)!"
    )
    print(
        f"    - Tiers={{k:(cnt,min,max)}}: { {k: (len(v), v[0], v[-1]) for k, v in tiers_2357.items()} }"
    )
    print(
        f"    - Exact 3^7 = 2,187 crossing (float64 verified!): 8 primes {above_2187} survive > 2,187 at k=7; "
        f"p_max(7) = 2,251 (Tr_7 = {f64_2251[2251][0]:.6f} < 1, +64 beyond 3^7!), k=8 starts at consecutive prime p = 2,267 (Tr_7 = {f64_2251[2267][0]:.6f} -> Tr_8 = {f64_2251[2267][1]:.6f})!"
    )

    # =========================================================================
    # [HC2] ROUTE-C [184,003..200,001] -> 600,000 CASES / 100,000 ODD MODULI!
    # =========================================================================
    print("\n[HC2] ROUTE-C [184,003..200,001] (8,000 B=18/E=94 MODULI = 48,000 CASES -> [3..200,001] = 600,000 CASES / 100,000 MOD!)")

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
        for idx, cand in enumerate(cands_gap):
            rL_buf[idx] = cand[7]
            rR_buf[idx] = cand[8]
            en = cand[0]
            en_buf[idx] = float(en) if en < 100000000 else 1e8
        ks_by_m = {}
        chains_by_m = {}
        for m in (3, 2, 1):
            Dnum = math.ceil(sum(alp_f ** j for j in range(m)) * 100.0)
            assert Dnum * (15000 * (Ba ** 2) * ((Ea + 1) ** 4) + 4) * 1000 < (1 << Ea) * 69314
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

    def run_route_c_2stage(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE, L2_S, U2_S, pad_a):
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
            res = solve_cands_c(cands_fast, k0, alp_f, Ba, Ea, SCALE)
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
        return solve_cands_c(cands_gap, k0, alp_f, Ba, Ea, SCALE)

    MAX_A = 200005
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

    for a in range(184003, 200002, 2):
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
        ok60, ks_by_m, le, lbr, lqm = run_route_c_2stage(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE60, L2_60, U2_60, 200)
        if not ok60:
            over_s60.append(a)
            ok65, ks_by_m, le, lbr, lqm = run_route_c_2stage(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE65, L2_65, U2_65, 200)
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
    assert b18_cnt == 8000 and over_s65 == [] and ones == [] and non1 == []
    print("  * Route-C [184,003..200,001] (8,000 B=18/E=94 mod = 48,000 cases -> [3..200,001] = 600,000 CASES / 100,000 MOD!): 0/48,000 non-{1}, 0 {1} (EMPTY!)")
    print(f"    - SCALE65 closure: {8000-len(over_s60):,d}/8,000 ({100*(8000-len(over_s60))/8000:.2f}%) <= SCALE60; {len(over_s60):,d}/8,000 > SCALE60, closed 0/8,000 > SCALE65 (100% across all 100,000 mod!)")
    print(
        f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} new primes + {8000-new_p:,d} comp (max_pf={comp_max_pf}); "
        f"max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
    )
    print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:5]]}")

    # =========================================================================
    # [HC3] 47,467 4-WAVE OPT K=20 BLUEPRINT & FIRST d = +60 S_{421} WITNESS
    # =========================================================================
    print("\n[HC3] 47,467 ODD-STEP 4-WAVE OPT K = 20 BLUEPRINT (q in [77..272]) & FIRST EXPLICIT d = +60 S_{421} WITNESS (K >= 400)")

    s20_buf = (ctypes.c_uint32 * 40000)()
    sm20_c = ctypes.c_int32()
    n20 = lib.build_s20_c(s20_buf, ctypes.byref(sm20_c))
    assert n20 == 31731 and sm20_c.value == 25275
    assert 273 * (1 << 20) == 286261248 > 285817587

    waves_out = []
    tot_w_leaves = 0
    for q_lo, q_hi in ((77, 124), (125, 173), (174, 222), (223, 272)):
        cnt, mx_st, mx_v, argx = ctypes.c_int64(), ctypes.c_int32(), ctypes.c_int32(), ctypes.c_uint64()
        lib.wave_syr_stats_c(q_lo, q_hi, n20, s20_buf, ctypes.byref(cnt), ctypes.byref(mx_st), ctypes.byref(mx_v), ctypes.byref(argx))
        tot_w_leaves += cnt.value
        waves_out.append((q_lo, q_hi, cnt.value, q_lo * (1 << 20), (q_hi + 1) * (1 << 20), mx_st.value, argx.value, mx_v.value))
    assert tot_w_leaves == 4146181

    binpow_specs = []
    for m_val in (20000, 30000, 41000, 47467):
        K0 = (3 ** m_val).bit_length()
        gap = K0 * ln2_100 - m_val * ln3_100
        b = max(1, int(Decimal(m_val) / (Decimal(3) * gap)) - 5)
        while (3 * b + 1) ** m_val >= (b ** m_val) << K0:
            b += 1
        assert (3 * (b - 1) + 1) ** m_val >= ((b - 1) ** m_val) << K0
        binpow_specs.append((m_val, K0, b, (K0 - 1).bit_length()))

    min_o = [0]
    oo = 0
    for t in range(1, 520):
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
            assert sorted({r % 128 for r in S8 if ((r + 60) % M) in bm}) == [31, 63, 95]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w8 = (ctypes.c_uint64 * 8)()
    lib.beam_hunt_512(480, 600, 60, 0.0, 31, 400, ctypes.byref(kc), ctypes.byref(oc), w8, ctypes.byref(dpc))
    r1_60 = sum(int(w8[i]) << (64 * i) for i in range(8))
    assert (kc.value, oc.value) == (421, 266) and min_o[421] == 266
    assert r1_60 < (1 << 421) and r1_60 % 128 == 31 and r1_60 % 64 == 31

    o60_0, v60_0, dc60_0, t60_0 = verify_pair_exact(r1_60, r1_60 + 60, 421)
    o60_a, v60_a, dc60_a, _ = verify_pair_exact((1 << 470) + r1_60, (1 << 470) + r1_60 + 60, 421)
    assert o60_0 == o60_a == 266 and dc60_0 == dc60_a == 60 * (3 ** 266)

    quindecet = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228),
        (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330), (52, 348, 363), (56, 374, 387), (60, 400, 421),
    ]
    mx_d, my_d = sum(d for d, _, _ in quindecet) / 15, sum(k for _, _, k in quindecet) / 15
    slp_d = sum((d - mx_d) * (k - my_d) for d, _, k in quindecet) / sum((d - mx_d) ** 2 for d, _, _ in quindecet)
    int_d = my_d - slp_d * mx_d

    print(f"  * 4-Wave OPT K = 20 (mod 1,048,576) Plan (q in [77..272], 273*2^20 = 286,261,248 > B(47,467) = 285,817,587, tot_leaves={tot_w_leaves:,d}):")
    for ql, qh, lv, fl, ce, mst, ax, mv in waves_out:
        print(f"    - Wave q in [{ql:3d}..{qh:3d}]: leaves={lv:,d}, floor={fl:,d}->{ce:,d}, max_st_adv={mst}@{ax:,d}, max_v={mv}")
    print(f"    - binPow chunks: {[(m, f'K0={k:,d}', f'B={b:,d}', f'binPow={bp}') for m, k, b, bp in binpow_specs]}")
    print("  * S_8 Lock-In for d=+60 (invariant K=8..16): ONLY 3/128 classes {31,63,95} mod 128 ({31,63} mod 64)!")
    print(f"  * First Explicit d=+60 Witness (512>=480-bit Beam w=600, 31 mod 128, K=400 delta={dpc.value:.5f}): r1={r1_60:,d} (<2^421, mod64=31, mod128=31), r2=r1+60!")
    print(f"    - Exact S_421 merge (o=266 == MIN_O[421], c1-c2=60*3^266) verified at off=0 (val={v60_0:,d}) & off=2^470 (val={v60_a:,d}), tails={t60_0}!")
    print(f"  * 4Z Quindecet K_min(d)/d: {[(d, k, round(k/d, 4)) for d, _, k in quindecet]} | OLS ~ {slp_d:.4f}*d + {int_d:.4f} (421/60=7.0167!)")

    # =========================================================================
    # [HC4] m = 137..140 [3..1,001], m = 86, 87 [5..31], & DR [471..499] (<= 250)
    # =========================================================================
    print("\n[HC4] m = 137..140 [3..1,001] (CLOSING m <= 140!), m = 86, 87 [5..31] (CLOSED!), & DR [471..499] (<= 250, CLOSES <= 499!)")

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
        (137, [], []),
        (138, [("181x+1", 1035, 2, (27, 611)), ("181x+1", 1035, 2, (35, 99))], [("5x+1", 345, 2)]),
        (139, [], []),
        (140, [("181x+1", 1050, 2, (27, 611)), ("181x+1", 1050, 2, (35, 99))], [("5x+1", 350, 2)]),
    ):
        mb, bg, pr, sb, f1, x1 = census_m_c(m_val, range(3, 1002, 2), check_x1=True)
        assert pr == [] and sb == exp_sub and f1 == 4 and x1 == exp_x1
        extra = "sub=[], fixed1_k0=4, x0=1=[]" if not exp_sub else f"sub=2: 2x 181x+1 2-cyc, fixed1_k0=4, x0=1={exp_x1[0]}"
        print(f"  * m={m_val} [3..1,001] (500 mod = 1,000 signs): max_B_min={mb}, B>1={bg}/1,000, 0 prim {m_val}-cycles ({extra})")

    mb86, bg86, p86, s86, f86, _ = census_m_c(86, range(5, 32, 2))
    mb87, bg87, p87, s87, f87, _ = census_m_c(87, range(5, 32, 2))
    assert p86 == s86 == [] and f86 == 0
    assert p87 == [] and s87 == [("5x+1", 203, 3, (13, 33, 83)), ("5x+1", 203, 3, (17, 43, 27))] and f87 == 0
    print(f"  * m=86 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb86}, B>1={bg86}/28, 0 prim 86-cycles (sub=[], 0 {{1}})")
    print(f"  * m=87 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb87}, B>1={bg87}/28, 0 prim 87-cycles (sub=2: 2x 5x+1 3-cyc, 0 {{1}})")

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

    for a_val in range(471, 500, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        print(
            f"  * DR ({a_val}x+-1 <=250): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; "
            f"{lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY"
        )

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT HC ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
