#!/usr/bin/env python3
"""
Report HT (§11.232): THREE MILLION (3,000,000) ROUTE-C MILESTONE, KRASIKOV K = 15 PROBE (> 0.88!),
  K = 14 PURE-INT DUAL (u, w) + KLParams (0.87), LEAF-RETENTION & 4-STEP LPs, d = +120 (S_820), & DOUBLE-CENTURY m <= 200!
  [HT1] Krasikov-Lagarias L_K^NT K = 15 Probe (4,782,969 states), Asymptotics (K = 3..15), K = 14 (0.87) Blueprint, & Structural LPs:
        - 8-thread spin-barrier Collatz-Wielandt sweep through K = 15 (mod 3^15 = 14,348,907, 4,782,969 states):
          crosses 0.88 (gamma(15) = 0.8812483, zmax/zmin = 516.32) and tests Stretch(1) vs Sat asymptotics on K = 3..15.
        - Verifies pure-int dual (u, w) certificates + exact KLParams (t0 = 65, rho = 377/373, mu = 433/429) for
          K = 14 (87/100 = 0.87, 1,594,323 states, klCheckSub_slack = 33,552) + finite-x_0 thresholds.
        - Scipy HiGHS LP audit (K = 3..5): proves 1-step == 2-step == full-3^K (s=5 mod 9, 3|r retention) to <1e-7
          while 4-step (mod 16) compression strictly loses gamma via premature min3 Jensen projection!
  [HT2] THREE MILLION (3,000,000) Route-C Cases [960,003..1,000,001] (20,000 mod = 120,000 cases -> 500,000 mod):
        - Full 6-case MT u1536 SCALE70 closure: 0/120,000 non-{1} & 0/120,000 {1}, 0 > SCALE70 across all 3,000,000 cases!
  [HT3] 30-Point d = +120 S_820 Witness & DOUBLE-CENTURY m = 191..200 [5..31] (1 <= m <= 200 [5..31] CLOSED!):
        - S_8..S_16 lock-in {39,47,71,79,103,111} mod 128; O(K) beam captures S_820 (o = 518 == MIN_O[820], mod 128 = 47),
          exact c1 - c2 = 120 * 3^518 merge verified at off = 0 and off = 2^845; 30-pt ladder OLS through d = 120.
        - Closes m = 191..200 [5..31] (28 signs each -> 0 prim / sub / {1}, DOUBLE-CENTURY 1 <= m <= 200 CLOSED!).
"""

import ctypes
from decimal import Decimal, getcontext
import math
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import numpy as np
from scipy.optimize import linprog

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
print("REPORT HT: ROUTE-C 3.00M (500K MOD!), KRASIKOV K=15 (>0.88!), K=14 DUAL+KLPARAMS, d=+120 (S_820), & m<=200")
print("=" * 120)


# =============================================================================
# /tmp C KERNELS: [HT1] 8T-CW K=2..15 + K=14 DUAL/KLP, [HT2] RC SCALE70, [HT3] INC BEAM + CENSUS
# =============================================================================
C_HT_SRC = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>

#define NT 8
typedef struct {
    atomic_int arr1, gen1;
    double *c, *cn, *w;
    int64_t N, M;
    double w4, w34, w32, mn_g, mx_g, inv0;
    double loc_mn[NT], loc_mx[NT];
    volatile int stop, max_it;
    double tol;
    volatile int out_res;
} KLPool;

static inline void spin_wait(atomic_int *arr, atomic_int *gen) {
    int g = atomic_load_explicit(gen, memory_order_relaxed);
    if (atomic_fetch_add_explicit(arr, 1, memory_order_acq_rel) == NT - 1) {
        atomic_store_explicit(arr, 0, memory_order_relaxed);
        atomic_fetch_add_explicit(gen, 1, memory_order_release);
    } else {
        while (atomic_load_explicit(gen, memory_order_acquire) == g) {}
    }
}

typedef struct { int tid; KLPool *p; } KLWArg;
static void *kl_worker(void *vp) {
    KLWArg *wa = (KLWArg *)vp;
    int tid = wa->tid; KLPool *p = wa->p;
    int64_t N = p->N, M = p->M;
    int64_t r_lo = (M * tid) / NT, r_hi = (M * (tid + 1)) / NT;
    int64_t i_lo = (N * tid) / NT, i_hi = (N * (tid + 1)) / NT;
    double *c = p->c, *cn = p->cn, *w = p->w;
    double w4 = p->w4, w34 = p->w34, w32 = p->w32;
    for (int it = 0; it < p->max_it; it++) {
        for (int64_t r = r_lo; r < r_hi; r++) {
            double a = c[r], b = c[r + M], d = c[r + 2 * M];
            double m = a < b ? a : b; w[r] = m < d ? m : d;
        }
        spin_wait(&p->arr1, &p->gen1);
        double lmn = 1e300, lmx = 0.0;
        int64_t n4 = (2 + 12 * r_lo) % N, r0 = (4 * r_lo) % M, r2 = (1 + 2 * r_lo) % M;
        for (int64_t q = r_lo; q < r_hi; q++) {
            int64_t i0 = 3 * q;
            double v0 = w4 * c[n4] + w34 * w[r0]; cn[i0] = v0;
            double rt0 = v0 / c[i0]; if (rt0 < lmn) lmn = rt0; if (rt0 > lmx) lmx = rt0;
            n4 += 4; if (n4 >= N) n4 -= N;
            double v1 = w4 * c[n4]; cn[i0 + 1] = v1;
            double rt1 = v1 / c[i0 + 1]; if (rt1 < lmn) lmn = rt1; if (rt1 > lmx) lmx = rt1;
            n4 += 4; if (n4 >= N) n4 -= N;
            double v2 = w4 * c[n4] + w32 * w[r2]; cn[i0 + 2] = v2;
            double rt2 = v2 / c[i0 + 2]; if (rt2 < lmn) lmn = rt2; if (rt2 > lmx) lmx = rt2;
            n4 += 4; if (n4 >= N) n4 -= N;
            r0 += 4; if (r0 >= M) r0 -= M;
            r2 += 2; if (r2 >= M) r2 -= M;
        }
        p->loc_mn[tid] = lmn; p->loc_mx[tid] = lmx;
        spin_wait(&p->arr1, &p->gen1);
        if (tid == 0) {
            double mn = 1e300, mx = 0.0;
            for (int t = 0; t < NT; t++) {
                if (p->loc_mn[t] < mn) mn = p->loc_mn[t];
                if (p->loc_mx[t] > mx) mx = p->loc_mx[t];
            }
            p->inv0 = 1.0 / cn[0];
            p->mn_g = mn; p->mx_g = mx;
            if (mn > 1.0 + 1e-12) { p->stop = 1; p->out_res = 1; }
            else if (mx < 1.0 - 1e-12) { p->stop = 1; p->out_res = -1; }
            else if (mx - mn < p->tol) { p->stop = 1; p->out_res = (0.5 * (mn + mx) > 1.0) ? 1 : -1; }
        }
        spin_wait(&p->arr1, &p->gen1);
        double inv0 = p->inv0;
        for (int64_t i = i_lo; i < i_hi; i++) c[i] = cn[i] * inv0;
        if (p->stop) break;
        spin_wait(&p->arr1, &p->gen1);
    }
    return NULL;
}

static void klc_step64(int64_t N, double *c, double *cn, double *w, double w4, double w34, double w32, double *mn, double *mx) {
    int64_t M = N / 3;
    for (int64_t r = 0; r < M; r++) { double a=c[r], b=c[r+M], d=c[r+2*M]; double m=a<b?a:b; w[r]=m<d?m:d; }
    double min_r=1e300, max_r=0.0; int64_t n4=2%N, r0=0, r2=1%M;
    for (int64_t q = 0; q < M; q++) {
        int64_t i0 = 3 * q;
        double v0=w4*c[n4]+w34*w[r0]; cn[i0]=v0; double rt0=v0/c[i0]; if(rt0<min_r)min_r=rt0; if(rt0>max_r)max_r=rt0; n4+=4; while(n4>=N)n4-=N;
        double v1=w4*c[n4]; cn[i0+1]=v1; double rt1=v1/c[i0+1]; if(rt1<min_r)min_r=rt1; if(rt1>max_r)max_r=rt1; n4+=4; while(n4>=N)n4-=N;
        double v2=w4*c[n4]+w32*w[r2]; cn[i0+2]=v2; double rt2=v2/c[i0+2]; if(rt2<min_r)min_r=rt2; if(rt2>max_r)max_r=rt2; n4+=4; while(n4>=N)n4-=N;
        r0+=4; while(r0>=M)r0-=M; r2+=2; while(r2>=M)r2-=M;
    }
    double inv0=1.0/cn[0]; for(int64_t i=0;i<N;i++) c[i]=cn[i]*inv0; *mn=min_r; *mx=max_r;
}
static int klc_test(int64_t N, double *c, double *cn, double *w, double gamma, int max_it, double tol) {
    if (N >= 100000) {
        KLPool p; memset(&p, 0, sizeof(p));
        p.c=c; p.cn=cn; p.w=w; p.N=N; p.M=N/3; p.max_it=max_it; p.tol=tol;
        p.w4=pow(2.0,-2.0*gamma); p.w34=pow(0.75,gamma); p.w32=pow(1.5,gamma);
        pthread_t th[NT]; KLWArg wa[NT];
        for (int t=0; t<NT; t++) { wa[t]=(KLWArg){t,&p}; pthread_create(&th[t], NULL, kl_worker, &wa[t]); }
        for (int t=0; t<NT; t++) pthread_join(th[t], NULL);
        return p.out_res;
    }
    double w4=pow(2.0,-2.0*gamma), w34=pow(0.75,gamma), w32=pow(1.5,gamma), mn=0.0, mx=0.0;
    for(int it=0;it<max_it;it++){klc_step64(N,c,cn,w,w4,w34,w32,&mn,&mx);if(mn>1.0+1e-12)return 1;if(mx<1.0-1e-12)return -1;if(mx-mn<tol)return(0.5*(mn+mx)>1.0)?1:-1;}
    return 0;
}
void kl_sweep_15_mt(double *out_g, double *out_zr) {
    int64_t prevN = 0; double *prev_c = NULL; double lo = 0.30;
    for (int K = 2; K <= 15; K++) {
        int64_t N = 1; for (int j = 0; j < K - 1; j++) N *= 3;
        int64_t M = N / 3;
        double *c = (double *)malloc((size_t)N * 8), *cn = (double *)malloc((size_t)N * 8), *w = (double *)malloc((size_t)M * 8);
        if (prev_c) { for (int64_t i = 0; i < N; i++) c[i] = prev_c[i % prevN]; free(prev_c); }
        else { for (int64_t i = 0; i < N; i++) c[i] = 1.0; }
        double hi = (K < 15) ? 0.92 : 0.895, cur_lo = lo;
        int nbins = (K < 15) ? 24 : 21;
        for (int b = 0; b < nbins; b++) {
            double mid = 0.5 * (cur_lo + hi);
            int res = klc_test(N, c, cn, w, mid, 50000, 1e-9);
            if (res == 0) res = klc_test(N, c, cn, w, mid, 200000, 1e-10);
            if (res == 1) cur_lo = mid; else hi = mid;
        }
        klc_test(N, c, cn, w, cur_lo - 1e-6, 100000, 1e-9);
        double zmin = 1e300, zmax = 0.0;
        for (int64_t i = 0; i < N; i++) { if (c[i] < zmin) zmin = c[i]; if (c[i] > zmax) zmax = c[i]; }
        out_g[K] = cur_lo; out_zr[K] = zmax / zmin;
        lo = cur_lo; prev_c = c; prevN = N;
        free(cn); free(w);
    }
    if (prev_c) free(prev_c);
}

int check_k14_dual(const char *path, int64_t W4, int64_t W34, int64_t W32, int64_t Wlhs,
                   int64_t kw4, int64_t kw34, int64_t kw32, int64_t kwlhs, int32_t m1_iters,
                   int64_t *out_sl, int64_t *out_uw_rng, double *out_rats) {
    FILE *f = fopen(path, "r"); if (!f) return -1;
    int ch; while ((ch = fgetc(f)) != EOF && ch != '\n') {}
    int64_t N = 1594323, M = 531441;
    int64_t *u = (int64_t *)malloc((size_t)N * 8), *wu = (int64_t *)malloc((size_t)M * 8);
    for (int64_t i = 0; i < N; i++) { long long v; if (fscanf(f, "%lld", &v) != 1) { fclose(f); free(u); free(wu); return -2; } u[i] = v; }
    fclose(f);
    int64_t umin = u[0], umax = u[0];
    for (int64_t i = 0; i < N; i++) { if (u[i] < umin) umin = u[i]; if (u[i] > umax) umax = u[i]; }
    for (int64_t r = 0; r < M; r++) {
        int64_t a = u[r], b = u[r+M], d = u[r+2*M]; int64_t m = a < b ? a : b; wu[r] = m < d ? m : d;
    }
    __int128 u_sl = ((__int128)1 << 120), k_sl = ((__int128)1 << 120);
    double u_rat = 1e300;
    int64_t n4 = 2 % N, r0 = 0, r2 = 1 % M;
    for (int64_t q = 0; q < M; q++) {
        int64_t i0 = 3 * q, n4a = (n4 + 4) % N, n4b = (n4 + 8) % N;
        __int128 rv[3] = { (__int128)W4*u[n4]+(__int128)W34*wu[r0], (__int128)W4*u[n4a], (__int128)W4*u[n4b]+(__int128)W32*wu[r2] };
        __int128 kv[3] = { (__int128)kw4*u[n4]+(__int128)kw34*wu[r0], (__int128)kw4*u[n4a], (__int128)kw4*u[n4b]+(__int128)kw32*wu[r2] };
        for (int s = 0; s < 3; s++) {
            __int128 sl = rv[s] - (__int128)Wlhs * u[i0+s]; if (sl <= 0) { free(u); free(wu); return -3; }
            if (sl < u_sl) u_sl = sl;
            double rt = (double)rv[s] / (double)((__int128)Wlhs * u[i0+s]); if (rt < u_rat) u_rat = rt;
            __int128 ksl = kv[s] - (__int128)kwlhs * u[i0+s]; if (ksl <= 0) { free(u); free(wu); return -5; }
            if (ksl < k_sl) k_sl = ksl;
        }
        n4 = (n4 + 12) % N; r0 = (r0 + 4) % M; r2 = (r2 + 2) % M;
    }
    free(u); free(wu);
    double *c = (double *)malloc((size_t)N * 8), *cn = (double *)malloc((size_t)N * 8), *wd = (double *)malloc((size_t)M * 8);
    for (int64_t i = 0; i < N; i++) c[i] = 1.0;
    for (int it = 0; it < m1_iters; it++) {
        for (int64_t r = 0; r < M; r++) {
            double a = c[r], b = c[r+M], d = c[r+2*M]; double m = a < b ? a : b; wd[r] = m < d ? m : d;
        }
        int64_t n4i = 2 % N, r0i = 0, r2i = 1 % M;
        for (int64_t q = 0; q < M; q++) {
            int64_t i0 = 3 * q;
            cn[i0] = 0.25*c[n4i] + 0.75*wd[r0i]; n4i += 4; if (n4i >= N) n4i -= N;
            cn[i0+1] = 0.25*c[n4i]; n4i += 4; if (n4i >= N) n4i -= N;
            cn[i0+2] = 0.25*c[n4i] + 1.5*wd[r2i]; n4i += 4; if (n4i >= N) n4i -= N;
            r0i += 4; if (r0i >= M) r0i -= M; r2i += 2; if (r2i >= M) r2i -= M;
        }
        double sum_c = 0.0; for (int64_t i = 0; i < N; i++) { c[i] = 0.5*c[i] + 0.5*cn[i]; sum_c += c[i]; }
        double inv = (double)N / sum_c; for (int64_t i = 0; i < N; i++) c[i] *= inv;
    }
    double mn_v = 1e300; for (int64_t i = 0; i < N; i++) if (c[i] < mn_v) mn_v = c[i];
    int64_t *w = (int64_t *)malloc((size_t)N * 8), *ww = (int64_t *)malloc((size_t)M * 8);
    int64_t wmin = (int64_t)1e18, wmax = 0;
    for (int64_t i = 0; i < N; i++) {
        w[i] = (int64_t)llround(1000.0 * c[i] / mn_v);
        if (w[i] < wmin) wmin = w[i]; if (w[i] > wmax) wmax = w[i];
    }
    free(c); free(cn); free(wd);
    for (int64_t r = 0; r < M; r++) {
        int64_t a = w[r], b = w[r+M], d = w[r+2*M]; int64_t m = a < b ? a : b; ww[r] = m < d ? m : d;
    }
    int64_t w_sl = (1LL<<60); double w_rat = 0.0;
    n4 = 2 % N; r0 = 0; r2 = 1 % M;
    for (int64_t q = 0; q < M; q++) {
        int64_t i0 = 3 * q;
        int64_t rv[3] = {w[n4]+3*ww[r0], w[(n4+4)%N], w[(n4+8)%N]+6*ww[r2]};
        for (int s = 0; s < 3; s++) {
            int64_t sl = 4*w[i0+s] - rv[s]; if (sl <= 0) { free(w); free(ww); return -4; }
            if (sl < w_sl) w_sl = sl;
            double rt = (double)rv[s] / (double)(4*w[i0+s]); if (rt > w_rat) w_rat = rt;
        }
        n4 = (n4 + 12) % N; r0 = (r0 + 4) % M; r2 = (r2 + 2) % M;
    }
    free(w); free(ww);
    out_sl[0] = (int64_t)u_sl; out_sl[1] = (int64_t)k_sl; out_sl[2] = w_sl;
    out_uw_rng[0] = umin; out_uw_rng[1] = umax; out_uw_rng[2] = wmin; out_uw_rng[3] = wmax;
    out_rats[0] = u_rat; out_rats[1] = w_rat;
    return 0;
}

// ---------------- [HT2] MT u256/u384/u1536 3-STAGE ROUTE-C SOLVER ----------------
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

// ---------------- [HT3] O(K) INCREMENTAL u896 BEAM + CENSUS ----------------
typedef struct { uint64_t w[14]; } u896;
static inline u896 u896_zero(void) { u896 r; memset(&r, 0, sizeof(r)); return r; }
static inline u896 u896_bit(int k) { u896 r = u896_zero(); r.w[k >> 6] = 1ULL << (k & 63); return r; }
static inline u896 u896_add_u32(u896 a, uint32_t b) {
    __uint128_t c = (__uint128_t)a.w[0] + b; a.w[0] = (uint64_t)c; c >>= 64;
    for (int i = 1; i < 14 && c; i++) { c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static inline u896 u896_add(u896 a, u896 b) {
    __uint128_t c = 0;
    for (int i = 0; i < 14; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static inline int u896_eq(u896 a, u896 b) { for (int i = 0; i < 14; i++) if (a.w[i] != b.w[i]) return 0; return 1; }
static inline int u896_lt(u896 a, u896 b) { for (int i = 13; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i]; return 0; }
static inline u896 u896_mul3(u896 a) {
    __uint128_t c = 0;
    for (int i = 0; i < 14; i++) { c += (__uint128_t)a.w[i] * 3ULL; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static inline u896 u896_shl1(u896 a) {
    u896 r; r.w[0] = a.w[0] << 1;
    for (int i = 1; i < 14; i++) r.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63);
    return r;
}
static inline u896 u896_shr1(u896 a) {
    u896 r;
    for (int i = 0; i < 13; i++) r.w[i] = (a.w[i] >> 1) | (a.w[i + 1] << 63);
    r.w[13] = a.w[13] >> 1;
    return r;
}
static inline u896 u896_mul3_p1_shr1(u896 a) {
    __uint128_t c = 1; uint64_t tmp[14];
    for (int i = 0; i < 14; i++) { c += (__uint128_t)a.w[i] * 3ULL; tmp[i] = (uint64_t)c; c >>= 64; }
    u896 r;
    for (int i = 0; i < 13; i++) r.w[i] = (tmp[i] >> 1) | (tmp[i + 1] << 63);
    r.w[13] = (tmp[13] >> 1) | ((uint64_t)c << 63);
    return r;
}
static int32_t MIN_O[896];
static u896 POW3[600];
static void init_tables(void) {
    MIN_O[0] = 0; u896 p3 = u896_bit(0), p2 = u896_bit(0); int o = 0;
    for (int t = 1; t < 896; t++) { p2 = u896_shl1(p2); while (u896_lt(p3, p2)) { p3 = u896_mul3(p3); o++; } MIN_O[t] = o; }
    POW3[0] = u896_bit(0);
    for (int i = 1; i < 600; i++) POW3[i] = u896_mul3(POW3[i - 1]);
}
typedef struct { u896 r, u1, u2; double score, cd1, cd2, delta; int32_t o1, o2; } IncBeam;
static int cmp_inc(const void *a, const void *b) {
    double sa = ((const IncBeam *)a)->score, sb = ((const IncBeam *)b)->score;
    return (sa < sb) ? -1 : (sa > sb ? 1 : 0);
}
static inline int trace_s24_fast(uint64_t r, int K) {
    uint64_t u = r; int32_t o = 0;
    for (int s = 1; s <= K; s++) { if (u & 1) { o++; u = (3*u+1)>>1; } else { u>>=1; } if (o < MIN_O[s]) return 0; }
    return 1;
}
static inline void trace_init24(u896 r, int K, u896 *out_u, int32_t *out_o, double *out_cd3) {
    u896 u = r; int32_t o = 0; double cd3 = 0.0, inv3 = 1.0/3.0, p3 = 1.0, p2 = 1.0;
    for (int s = 1; s <= K; s++) {
        if (u.w[0] & 1) { o++; u = u896_mul3_p1_shr1(u); p3 *= inv3; cd3 += p2 * p3; }
        else { u = u896_shr1(u); }
        p2 *= 2.0;
    }
    *out_u = u; *out_o = o; *out_cd3 = cd3;
}
int beam_hunt_inc(int32_t K_max, int32_t beam_w, int32_t d, double o_pen, int32_t req_m128, int32_t check_k,
                  int32_t *out_K, int32_t *out_o, uint64_t *out_w14, double *out_delta_prev) {
    init_tables();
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
    IncBeam *beam = (IncBeam *)malloc((size_t)(2*beam_w + 400000)*sizeof(IncBeam));
    IncBeam *nxtb = (IncBeam *)malloc((size_t)(2*beam_w + 400000)*sizeof(IncBeam));
    int nb = 0;
    for (int i = 0; i < cnt; i++) {
        if (bm[(s24[i] + d) & (M0 - 1u)] && (req_m128 < 0 || (int32_t)(s24[i] & 127) == req_m128)) {
            u896 rr = u896_zero(); rr.w[0] = s24[i];
            u896 u1, u2; int32_t o1, o2; double cd1, cd2;
            trace_init24(rr, 24, &u1, &o1, &cd1);
            trace_init24(u896_add_u32(rr, (uint32_t)d), 24, &u2, &o2, &cd2);
            beam[nb++] = (IncBeam){rr, u1, u2, 0.0, cd1, cd2, cd1 - cd2, o1, o2};
        }
    }
    free(s24); free(bm);
    *out_K = -1; *out_o = 0; *out_delta_prev = 0.0;
    double p2 = exp2(24.0);
    for (int K = 25; K <= K_max; K++) {
        u896 half = u896_bit(K - 1); int nn = 0;
        for (int i = 0; i < nb; i++) {
            const IncBeam *cur = &beam[i];
            for (int bit = 0; bit < 2; bit++) {
                u896 r1 = bit ? u896_add(cur->r, half) : cur->r;
                u896 u1 = bit ? u896_add(cur->u1, POW3[cur->o1]) : cur->u1;
                u896 u2 = bit ? u896_add(cur->u2, POW3[cur->o2]) : cur->u2;
                int32_t o1 = cur->o1, o2 = cur->o2;
                double cd1 = cur->cd1, cd2 = cur->cd2;
                if (u1.w[0] & 1) { o1++; u1 = u896_mul3_p1_shr1(u1); cd1 += p2 / pow(3.0, (double)o1); }
                else { u1 = u896_shr1(u1); }
                if (o1 < MIN_O[K]) continue;
                if (u2.w[0] & 1) { o2++; u2 = u896_mul3_p1_shr1(u2); cd2 += p2 / pow(3.0, (double)o2); }
                else { u2 = u896_shr1(u2); }
                if (o2 < MIN_O[K]) continue;
                if (u896_eq(u1, u2) && o1 == o2) {
                    *out_K = K; *out_o = o1;
                    for (int k = 0; k < 14; k++) out_w14[k] = r1.w[k];
                    free(beam); free(nxtb); return 0;
                }
                double delta = cd1 - cd2;
                double err = fabs((double)d - delta) + o_pen * abs(o1 - o2);
                nxtb[nn++] = (IncBeam){r1, u1, u2, err, cd1, cd2, delta, o1, o2};
            }
        }
        p2 *= 2.0;
        if (nn > beam_w) { qsort(nxtb, nn, sizeof(IncBeam), cmp_inc); nn = beam_w; }
        nb = nn; memcpy(beam, nxtb, (size_t)nb * sizeof(IncBeam));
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


def u256_words(val):
    return [(val >> (64 * j)) & 0xFFFFFFFFFFFFFFFF for j in range(4)]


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


def lp_compare_variants(K):
    def run_bin(fn):
        lo, hi = 0.25, 0.90
        for _ in range(28):
            mid = 0.5 * (lo + hi)
            if fn(K, mid): lo = mid
            else: hi = mid
        return lo

    def lp_std2(KK, g):
        N = 3 ** (KK - 1); M = N // 3; nv = N + M + 1; it = N + M
        A = []; b = []
        for r in range(M):
            for j in range(3):
                row = np.zeros(nv); row[N + r] = 1.0; row[r + j * M] = -1.0; A.append(row); b.append(0.0)
        w4, w34, w32 = 4.0 ** (-g), 0.75 ** g, 1.5 ** g
        n4, r0, r2 = 2 % N, 0, 1 % M
        for q in range(M):
            i0 = 3 * q
            row = np.zeros(nv); row[i0] = 1.0; row[it] = 1.0; row[n4] -= w4; row[N + r0] -= w34; A.append(row); b.append(0.0)
            row = np.zeros(nv); row[i0 + 1] = 1.0; row[it] = 1.0; row[(n4 + 4) % N] -= w4; A.append(row); b.append(0.0)
            row = np.zeros(nv); row[i0 + 2] = 1.0; row[it] = 1.0; row[(n4 + 8) % N] -= w4; row[N + r2] -= w32; A.append(row); b.append(0.0)
            n4 = (n4 + 12) % N; r0 = (r0 + 4) % M; r2 = (r2 + 2) % M
        c = np.zeros(nv); c[it] = -1.0
        res = linprog(c, A_ub=np.array(A), b_ub=np.array(b), bounds=[(1.0, 1e4)] * N + [(0.0, 1e4)] * M + [(-10.0, 10.0)], method="highs")
        return res.success and (-res.fun > 1e-8)

    def lp_full3k(KK, g):
        N = 3 ** KK; M = 3 ** (KK - 1); nv = N + M + 1; it = N + M
        A = []; b = []
        for r in range(M):
            for j in range(3):
                row = np.zeros(nv); row[N + r] = 1.0; row[r + j * M] = -1.0; A.append(row); b.append(0.0)
        w2, w32 = 2.0 ** (-g), 1.5 ** g
        for s in range(N):
            row = np.zeros(nv); row[s] = 1.0
            if s % 3 != 0: row[it] = 1.0
            row[(2 * s) % N] -= w2
            if s % 3 == 2: row[N + (((2 * s - 1) // 3) % M)] -= w32
            A.append(row); b.append(0.0)
        c = np.zeros(nv); c[it] = -1.0
        bnds = [((0.0 if r % 3 == 0 else 1.0), 1e4) for r in range(N)] + [(0.0, 1e4)] * M + [(-10.0, 10.0)]
        res = linprog(c, A_ub=np.array(A), b_ub=np.array(b), bounds=bnds, method="highs")
        return res.success and (-res.fun > 1e-8)

    def lp_4step(KK, g):
        N = 3 ** (KK - 1); M = N // 3; nv = N + 2 * M + 1; it = N + 2 * M
        A = []; b = []
        for r in range(M):
            for t in range(3):
                row = np.zeros(nv); row[N + r] = 1.0; row[r + t * M] = -1.0; A.append(row); b.append(0.0)
                row = np.zeros(nv); row[N + M + r] = 1.0; row[(4 * (r + t * M) + 2) % N] = -1.0; A.append(row); b.append(0.0)
        w16, w316, w38, w34, w32 = 16.0 ** (-g), (3.0 / 16.0) ** g, (3.0 / 8.0) ** g, 0.75 ** g, 1.5 ** g
        for i in range(N):
            row = np.zeros(nv); row[i] = 1.0; row[it] = 1.0; row[(16 * i + 10) % N] -= w16
            if i % 3 == 0:
                r1 = (4 * (i // 3)) % M; row[N + r1] -= w34; row[N + M + r1] -= w316
            elif i % 3 == 2:
                r3 = (2 * (i // 3) + 1) % M; row[N + r3] -= w32; row[N + M + r3] -= w38
            A.append(row); b.append(0.0)
        c = np.zeros(nv); c[it] = -1.0
        res = linprog(c, A_ub=np.array(A), b_ub=np.array(b), bounds=[(1.0, 1e4)] * N + [(0.0, 1e4)] * (2 * M) + [(-10.0, 10.0)], method="highs")
        return res.success and (-res.fun > 1e-8)

    return run_bin(lp_std2), run_bin(lp_full3k), run_bin(lp_4step)


with tempfile.TemporaryDirectory(prefix="ht_") as td:
    cp, sp = os.path.join(td, "ht.c"), os.path.join(td, "ht.so")
    with open(cp, "w") as f:
        f.write(C_HT_SRC)
    clang_proc = subprocess.Popen(
        ["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp, "-lm"]
    )

    # Pre-sieve & prepack Route-C batch [960,003..1,000,001] (20,000 mod -> 500,000 cumulative -> 3,000,000 CASES!)
    MAX_A = 1000005
    spf = list(range(MAX_A))
    for i in range(2, int(MAX_A ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, MAX_A, i):
                if spf[j] == j: spf[j] = i

    as_list = list(range(960003, 1000002, 2))
    N_rc = len(as_list)
    assert N_rc == 20000 and 480000 + N_rc == 500000 and 500000 * 6 == 3000000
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

    assert clang_proc.wait() == 0
    lib = ctypes.CDLL(sp)
    lib.kl_sweep_15_mt.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
    lib.check_k14_dual.argtypes = [ctypes.c_char_p] + [ctypes.c_int64] * 8 + [ctypes.c_int32] + [ctypes.c_void_p] * 3
    lib.check_k14_dual.restype = ctypes.c_int32
    lib.run_rc_batch.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 4 + [ctypes.c_double, ctypes.c_int32] + [ctypes.c_void_p] * 9
    lib.beam_hunt_inc.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_double] + [ctypes.c_int32] * 2 + [ctypes.c_void_p] * 4
    lib.census_scan_c.argtypes = [ctypes.c_uint64, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32]
    lib.census_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [HT1] K = 15 PROBE (> 0.88!), K=3..15 ASYMP, K = 14 DUAL+KLPARAMS, & STRUCTURAL LPs
    # =========================================================================
    print("\n[HT1] KRASIKOV K = 15 PROBE (> 0.88!), K=3..15 ASYMPTOTICS, K = 14 (0.87) DUAL+KLPARAMS, & STRUCTURAL LPs")

    # 1. 8-thread spin-barrier KL K = 2..15 sweep
    g15, zr15 = (ctypes.c_double * 17)(), (ctypes.c_double * 17)()
    t_kl = time.perf_counter()
    lib.kl_sweep_15_mt(g15, zr15)
    dt_kl15 = time.perf_counter() - t_kl
    assert g15[15] > 0.881 and g15[14] > 0.872

    ks_all = np.array(list(range(3, 16)), dtype=np.float64)
    gs_all = np.array([g15[int(k)] for k in ks_all], dtype=np.float64)
    gaps_all = 1.0 - gs_all
    r15_ratio = (1.0 - g15[15]) / (1.0 - g15[14])
    fit_res = {}
    for wname, lo_k in (("K=3..15", 3), ("K=6..15", 6)):
        mask = ks_all >= lo_k
        xk, yk, gk = ks_all[mask], gaps_all[mask], gs_all[mask]
        lx, ly = np.log(xk), np.log(yk)
        beta, lap = np.polyfit(lx, ly, 1); A_p = math.exp(lap); beta = -beta
        rmse_p = math.sqrt(float(np.mean((yk - A_p * (xk ** (-beta))) ** 2)))
        lr, lae = np.polyfit(xk, ly, 1); rho_e = math.exp(lr); A_e = math.exp(lae)
        rmse_e = math.sqrt(float(np.mean((yk - A_e * (rho_e ** xk)) ** 2)))
        best_s = (1e9, 0.0, 0.0)
        for gi in np.linspace(0.90, 0.9995, 2000):
            dy = gi - gk
            if np.any(dy <= 0): continue
            lrs, ic = np.polyfit(xk, np.log(dy), 1)
            As, rs = math.exp(ic), math.exp(lrs)
            err = math.sqrt(float(np.mean((gk - (gi - As * (rs ** xk))) ** 2)))
            if err < best_s[0]: best_s = (err, gi, rs)
        best_st = (1e9, 0.0, 0.0)
        for al in np.linspace(0.3, 1.3, 500):
            xka = xk ** al
            sl, ic = np.polyfit(xka, ly, 1)
            err = math.sqrt(float(np.mean((yk - math.exp(ic) * np.exp(sl * xka)) ** 2)))
            if err < best_st[0]: best_st = (err, al, -sl)
        fit_res[wname] = (
            (beta, rmse_p), (rho_e, rmse_e),
            (best_s[1], best_s[2], best_s[0]), (best_st[1], best_st[2], best_st[0])
        )

    # 2. Pure-int Dual (u, w) + KLParams (t0=65) for K = 14 (87/100 = 0.87, 1,594,323 states)
    fp14 = CERT_DIR / "kl3_k14_g87_100.txt"
    hdr14 = dict(re.findall(r"(\w+)=(\d+)", fp14.open().readline()))
    p14, q14 = 87, 100
    W4_14, W34_14, W32_14, Wl_14 = int(hdr14["W4"]), int(hdr14["W34"]), int(hdr14["W32"]), int(hdr14["Wlhs"])
    pl14, ql14, pa14, qa14 = int(hdr14["p_lam"]), int(hdr14["q_lam"]), int(hdr14["p_a"]), int(hdr14["q_a"])
    assert int(hdr14["K"]) == 14 and int(hdr14["N"]) == 3 ** 13
    assert (W4_14 ** q14) * (4 ** p14) <= (Wl_14 ** q14) and (W34_14 ** q14) * (4 ** p14) <= (Wl_14 ** q14) * (3 ** p14)
    assert (W32_14 ** q14) * (2 ** p14) <= (Wl_14 ** q14) * (3 ** p14) and (2 ** pa14) <= (3 ** qa14)
    assert (2 ** p14) * (ql14 ** q14) <= (pl14 ** q14) and W4_14 * (pl14 ** 2) <= Wl_14 * (ql14 ** 2)
    assert (W34_14 ** qa14) * (pl14 ** (2 * qa14 - pa14)) <= (Wl_14 ** qa14) * (ql14 ** (2 * qa14 - pa14))
    assert (W32_14 ** qa14) * (ql14 ** (pa14 - qa14)) <= (Wl_14 ** qa14) * (pl14 ** (pa14 - qa14))

    rN14, rD14, mN14, mD14, d4_14, d34_14, d32_14, kt0_14 = 377, 373, 433, 429, 130, 27, 38, 65
    assert (rN14 ** p14) * (mD14 ** q14) <= (mN14 ** q14) * (rD14 ** p14)
    assert 4 * (rD14 ** d4_14) <= (rN14 ** d4_14) and 4 * (rD14 ** d34_14) <= 3 * (rN14 ** d34_14) and 2 * (rN14 ** d32_14) <= 3 * (rD14 ** d32_14)
    assert 2 * (rD14 ** kt0_14) <= (rN14 ** kt0_14) and (rN14 ** kt0_14) < 3 * (rD14 ** kt0_14)
    kw4_14 = (Wl_14 * (mD14 ** d4_14)) // (mN14 ** d4_14)
    kw34_14 = (Wl_14 * (mD14 ** d34_14)) // (mN14 ** d34_14)
    kw32_14 = (Wl_14 * (mN14 ** d32_14)) // (mD14 ** d32_14)
    assert kw4_14 * (mN14 ** d4_14) <= Wl_14 * (mD14 ** d4_14) and kw34_14 * (mN14 ** d34_14) <= Wl_14 * (mD14 ** d34_14) and kw32_14 * (mD14 ** d32_14) <= Wl_14 * (mN14 ** d32_14)

    sl14, rng14, rts14 = (ctypes.c_int64 * 3)(), (ctypes.c_int64 * 4)(), (ctypes.c_double * 2)()
    rc14 = lib.check_k14_dual(str(fp14).encode(), W4_14, W34_14, W32_14, Wl_14, kw4_14, kw34_14, kw32_14, Wl_14, 300, sl14, rng14, rts14)
    assert rc14 == 0 and sl14[1] > 0 and sl14[2] > 0 and rts14[1] < 1.0
    eta14 = rts14[0] - 1.0
    x0_nat14 = math.ceil(3.0 / (1.0 - (1.0 + eta14) ** (-100.0 / 87.0)))
    x0_cons14 = math.ceil(4.0 / (1.0 - (1.0 + eta14) ** (-100.0 / 87.0)))
    assert x0_cons14 < 25000
    c_eng14 = float((Decimal(rN14) ** (-Decimal(87) / Decimal(100))) / (Decimal(Wl_14 * (d4_14 + d34_14) * int(rng14[1])) * (Decimal(mN14) ** kt0_14)))

    # 3. Structural LP audit across K = 3, 4, 5
    lp_rows = []
    for Klp in (3, 4, 5):
        g_s2, g_f3, g_s4 = lp_compare_variants(Klp)
        assert abs(g_s2 - g_f3) < 1e-6 and g_s4 < g_s2 - 0.03
        lp_rows.append((Klp, round(g_s2, 7), round(g_f3, 7), round(g_s4, 7)))

    print(f"  * 8-Thread KL K=2..15 Sweep (dt={dt_kl15:.3f}s): K=15 (mod 14,348,907, 4,782,969 st) BREAKS 0.88 -> gamma(15)={g15[15]:.7f}!")
    print(f"    - K=15 stats: 1-gamma={1-g15[15]:.6f}, r_15=(1-g15)/(1-g14)={r15_ratio:.4f}, zmax/zmin={zr15[15]:.2f}")
    for wn in ("K=3..15", "K=6..15"):
        pw, ex, sat, st = fit_res[wn]
        print(f"    - [{wn}] Pow(A/K^b): b={pw[0]:.4f}, RMSE={pw[1]:.2e} | Exp(g_inf=1): rho={ex[0]:.5f}, RMSE={ex[1]:.2e} | Sat(g_inf<1): g_inf={sat[0]:.4f}, r={sat[1]:.5f}, RMSE={sat[2]:.2e} | Stretch(1): a={st[0]:.3f}, RMSE={st[2]:.2e}")
    print(f"  * K=14 (1,594,323 st, g=87/100=0.87) Pure-Int Dual (u, w) + KLParams (t0=65): 0 floats in __int128 checks!")
    print(f"    - u in [{rng14[0]}..{rng14[1]}] eta_int={eta14:.7f} | w in [{rng14[2]}..{rng14[3]}] sl_4w={sl14[2]}, M1(w)/w={rts14[1]:.7f} (<1)")
    print(f"    - Finite-x0: x0_nat={x0_nat14:,d}, x0_cons={x0_cons14:,d} < 25,000 | KLParams: rho=377/373, mu=433/429, W=({kw4_14},{kw34_14},{kw32_14}), klCheckSub_sl={sl14[1]:,d}, EngineA_c={c_eng14:.3e}")
    print(f"  * Structural LP Audit (scipy HiGHS K=3..5, (K, 2-step U_K, full-3^K w/ 3|r & s=5 mod 9, 4-step mod-16)): {lp_rows}")

    # =========================================================================
    # [HT2] ROUTE-C [960,003..1,000,001] -> 3,000,000 CASES / 500,000 MODULI!!
    # =========================================================================
    print("\n[HT2] ROUTE-C [960,003..1,000,001] (20,000 MOD = 120,000 CASES -> [3..1,000,001] = 3,000,000 CASES / 500,000 MOD!)")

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
    print("  * Route-C [960,003..1,000,001] (20,000 mod = 120,000 cases -> [3..1,000,001] = 3,000,000 CASES / 500,000 MOD!): 0/120,000 non-{1} & 0/120,000 {1}!")
    print(f"    - 3-Stage SCALE70 closure: {le60_all}/20,000 ({100.0*le60_all/N_rc:.2f}%) <= SCALE60, {only65:,d}/20,000 ({100.0*only65/N_rc:.2f}%) at SCALE65, {over65_all}/20,000 ({100.0*over65_all/N_rc:.2f}%) at SCALE70, 0/20,000 > SCALE70!")
    print(f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} primes + {N_rc-new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}")

    # =========================================================================
    # [HT3] 30-PT d=+120 WITNESS (S_820) & DOUBLE-CENTURY m = 191..200 [5..31]
    # =========================================================================
    print("\n[HT3] 30-PT d=+120 WITNESS (S_820) & DOUBLE-CENTURY m = 191..200 [5..31] (1 <= m <= 200 CLOSED!)")

    min_o = [0]; oo = 0
    for t in range(1, 860):
        while (3 ** oo) < (1 << t): oo += 1
        min_o.append(oo)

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
            assert sorted({r % 128 for r in S8 if ((r + 120) % M) in bm}) == [39, 47, 71, 79, 103, 111]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w14 = (ctypes.c_uint64 * 14)()
    lib.beam_hunt_inc(880, 300, 120, 0.0, 47, 790, ctypes.byref(kc), ctypes.byref(oc), w14, ctypes.byref(dpc))
    r1_120 = sum(int(w14[i]) << (64 * i) for i in range(14))
    assert (kc.value, oc.value) == (820, 518) and min_o[820] == 518 and r1_120 < (1 << 820) and r1_120 % 128 == 47

    o120_0, v120_0, dc120_0, t120_0 = verify_pair_exact(r1_120, r1_120 + 120, 820)
    o120_a, v120_a, dc120_a, _ = verify_pair_exact((1 << 845) + r1_120, (1 << 845) + r1_120 + 120, 820)
    assert o120_0 == o120_a == 518 and dc120_0 == dc120_a == 120 * (3 ** 518)

    ladder30 = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228),
        (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330), (52, 348, 363), (56, 374, 387), (60, 400, 421), (64, 425, 443),
        (68, 450, 468), (72, 480, 497), (76, 500, 523), (80, 530, 550), (84, 550, 574), (88, 575, 600), (92, 600, 633), (96, 630, 659),
        (100, 650, 699), (104, 680, 731), (108, 700, 741), (112, 725, 761), (116, 760, 786), (120, 790, 820),
    ]
    mx_d = sum(d for d, _, _ in ladder30) / 30; my_d = sum(k for _, _, k in ladder30) / 30
    slp_d = sum((d - mx_d) * (k - my_d) for d, _, k in ladder30) / sum((d - mx_d) ** 2 for d, _, _ in ladder30)
    int_d = my_d - slp_d * mx_d

    print("  * S_8 Lock-In for d=+120 (invariant K=8..16): ONLY 6/128 classes {39,47,71,79,103,111} mod 128 ({39,47} mod 64)!")
    print(f"  * First Explicit d=+120 Witness (O(K) Beam w=300, 47 mod 128, K=790 delta={dpc.value:.5f}): r1={r1_120:,d} (<2^820, mod128=47), r2=r1+120!")
    print(f"    - Exact S_820 merge (o=518 == MIN_O[820], c1-c2=120*3^518) verified at off=0 (val={v120_0:,d}) & off=2^845 (val={v120_a:,d}), tails={t120_0}!")
    print(f"  * 4Z 30-Point Ladder K_min(d)/d (d=4..120): [(120, 820, {820/120:.4f})] | 30-pt OLS ~ {slp_d:.4f}*d + {int_d:.4f}!")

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

    for m_val in range(191, 201):
        mb, bg, pr, sb, f1 = census_m_c(m_val, range(5, 32, 2))
        assert pr == sb == [] and f1 == 0 and bg == 28
        print(f"  * m={m_val} [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb}, B>1={bg}/28, 0 prim {m_val}-cycles (sub=[], 0 {{1}})")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT HT ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
