#!/usr/bin/env python3
"""
Report HU (§11.233): KRASIKOV K = 16 (~0.8893), GENERALIZED 5x + 1 & 7x + 1 BASIN-OF-1 EXPONENTS
  (gamma_5(8) = 0.4495 > log2/log5!), TINY LEAN-READY 5x + 1 INT CERTS, ROUTE-C 3.18M ACROSS 2^20,
  d = +124 (S_845), & SECOND-MILLENNIUM DR [1,001..1,049] (<= 250)!
  [HU1] Krasikov-Lagarias K = 16 (14,348,907 st) & Generalized 5x+1 / 7x+1 Basin-of-1 Exponents:
        - 8-thread spin-barrier CW sweep through K = 16 (mod 3^16 = 43,046,721, 14,348,907 st):
          gamma_3(16) = 0.8892670 (zmax/zmin = 793.05), re-fitting [K=6..16] asymptotics (Sat g_inf drifts to 0.946+).
        - Formulates & verifies exact a-adic L_K^NT for 5x+1 (ord_5(2)=4, 4x compression to 5^{K-1} states,
          K=2..8 -> gamma_5(8) = 0.4494756 > log(2)/log(5) = 0.43068!) & 7x+1 (ord_7(2)=3, quadratic-residue
          splitting {1,2,4} vs {3,5,6}, K=2..6 -> gamma_7(6) = 0.2588253, rho(M(1)) < 1), verifies max_err == 0
          on ReachesOne_a, and exports tiny Lean-ready pure-int 5x+1 certs at K=2 (1/4, 5 st) & K=3 (7/25, 29/100, 25 st)!
  [HU2] Route-C [1,000,003..1,060,001] CROSSING 2^20 = 1,048,576 (30,000 mod = 180,000 cases -> 3,180,000 / 530,000 mod):
        - Full 6-case MT u1536 SCALE70 sweep across the B=20 -> B=21 boundary at 2^20 = 1,048,576
          (explicitly checking 1,048,575+ and 1,048,577- {1} hits + 0/180,000 non-{1}, 0 > SCALE70!).
  [HU3] First Explicit d = +124 Witness (S_845) & Second-Millennium DR [1,001..1,049] (<= 250):
        - S_8 lock-in {31,95,127} mod 128; O(K) beam finds S_845 (o = 534 == MIN_O[845], mod 128 = 31)
          verified at off = 0 and off = 2^870; 31-pt 4Z ladder OLS through d = 124.
        - DR [1,001..1,049] (<= 250) (25 mod = 50 signs, u16k fast C tables -> 50/50 EMPTY!).
"""

import ctypes
from decimal import Decimal, getcontext
import math
import os
from pathlib import Path
import subprocess
import tempfile
import time
import numpy as np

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

print("=" * 120)
print("REPORT HU: KRASIKOV K=16, 5x+1/7x+1 BASIN-OF-1 EXPONENTS, ROUTE-C 3.18M ACROSS 2^20, d=+124 (S_845), & DR [1001..1049]")
print("=" * 120)


# =============================================================================
# /tmp C KERNELS: [HU1] 8T-CW K=2..16 + ax+1 + AUDIT, [HU2] RC SCALE70, [HU3] INC BEAM + u16k DR
# =============================================================================
C_HU_SRC = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>

#define NT 8
typedef struct {
    atomic_int arr1, gen1;
    double *c, *cn, *w;
    int64_t N, M;
    double w4, w34, w32, inv0;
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
    for (int64_t r = 0; r < M; r++) { double a=c[r], b=c[r+M], d=c[r+2*M], m=a<b?a:b; w[r]=m<d?m:d; }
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
void kl_sweep_16_mt(double *out_g, double *out_zr) {
    int64_t prevN = 0; double *prev_c = NULL; double lo = 0.30;
    for (int K = 2; K <= 16; K++) {
        int64_t N = 1; for (int j = 0; j < K - 1; j++) N *= 3; int64_t M = N / 3;
        double *c = (double *)malloc((size_t)N * 8), *cn = (double *)malloc((size_t)N * 8), *w = (double *)malloc((size_t)M * 8);
        if (prev_c) { for (int64_t i = 0; i < N; i++) c[i] = prev_c[i % prevN]; free(prev_c); }
        else { for (int64_t i = 0; i < N; i++) c[i] = 1.0; }
        double hi = (K < 15) ? 0.92 : (K == 15 ? 0.892 : 0.896), cur_lo = lo;
        int nbins = (K < 16) ? 22 : 18;
        for (int b = 0; b < nbins; b++) {
            double mid = 0.5 * (cur_lo + hi);
            double tol = (K == 16 && b < 9) ? 1e-6 : 1e-7;
            int res = klc_test(N, c, cn, w, mid, 40000, tol);
            if (res == 0) res = klc_test(N, c, cn, w, mid, 150000, 1e-8);
            if (res == 1) cur_lo = mid; else hi = mid;
        }
        klc_test(N, c, cn, w, cur_lo - 1e-6, 80000, 1e-7);
        double zmin = 1e300, zmax = 0.0;
        for (int64_t i = 0; i < N; i++) { if (c[i] < zmin) zmin = c[i]; if (c[i] > zmax) zmax = c[i]; }
        out_g[K] = cur_lo; out_zr[K] = zmax / zmin;
        lo = cur_lo; prev_c = c; prevN = N;
        free(cn); free(w);
    }
    if (prev_c) free(prev_c);
}

static int kl_ax_test(int32_t a, int32_t ord2, int32_t inv2_a, int64_t N, double *c, double *cn, double *w, double gamma, int max_it, double tol, double *out_mn, double *out_mx) {
    int64_t M = N / a; int64_t p2o = 1LL << ord2;
    int64_t step_mul = (p2o * inv2_a - 1) / a, m0_off = (2 * inv2_a - 1) / a;
    double w_main = pow((double)p2o, -gamma);
    double ws[8]; for (int t = 0; t < ord2; t++) ws[t] = pow((double)a / (double)(1 << (t + 1)), gamma);
    int8_t thit[8]; for (int m = 0; m < a; m++) {
        thit[m] = -1;
        if (m != 0) for (int t = 0; t < ord2; t++) if ((((1 << t) * m) % a) == inv2_a) { thit[m] = (int8_t)t; break; }
    }
    double mn = 0.0, mx = 0.0;
    for (int it = 0; it < max_it; it++) {
        for (int64_t r = 0; r < M; r++) {
            double v = c[r]; for (int j = 1; j < a; j++) { double x = c[r + j * M]; if (x < v) v = x; }
            w[r] = v;
        }
        mn = 1e300; mx = 0.0;
        for (int64_t i = 0; i < N; i++) {
            double v = w_main * c[(p2o * i + step_mul) % N];
            int64_t m0 = 2 * i + m0_off;
            int8_t th = thit[m0 % a];
            if (th >= 0) {
                int64_t r0 = ((((1LL << th) * m0) - inv2_a) / a) % M;
                v += ws[th] * w[r0];
            }
            cn[i] = v;
            double rt = v / c[i]; if (rt < mn) mn = rt; if (rt > mx) mx = rt;
        }
        double inv0 = 1.0 / cn[0]; for (int64_t i = 0; i < N; i++) c[i] = cn[i] * inv0;
        if (tol > 0.0) {
            if (mn > 1.0 + 1e-12) { *out_mn=mn; *out_mx=mx; return 1; }
            if (mx < 1.0 - 1e-12) { *out_mn=mn; *out_mx=mx; return -1; }
            if (mx - mn < tol) { *out_mn=mn; *out_mx=mx; return (0.5*(mn+mx)>1.0)?1:-1; }
        }
    }
    *out_mn = mn; *out_mx = mx; return 0;
}
void kl_ax_sweep(int32_t a, int32_t K_max, double *out_g, double *out_zr, double *out_rho1) {
    int32_t ord2 = (a == 5) ? 4 : 3, inv2_a = (a + 1) / 2;
    int64_t prevN = 0; double *prev_c = NULL; double lo = 0.0;
    for (int K = 2; K <= K_max; K++) {
        int64_t N = 1; for (int j = 0; j < K - 1; j++) N *= a; int64_t M = N / a;
        double *c = (double*)malloc((size_t)N*8), *cn = (double*)malloc((size_t)N*8), *w = (double*)malloc((size_t)M*8);
        if (prev_c) { for (int64_t i = 0; i < N; i++) c[i] = prev_c[i % prevN]; free(prev_c); }
        else { for (int64_t i = 0; i < N; i++) c[i] = 1.0; }
        double hi = 0.70, cur_lo = lo, mn, mx;
        for (int b = 0; b < 24; b++) {
            double mid = 0.5 * (cur_lo + hi);
            int res = kl_ax_test(a, ord2, inv2_a, N, c, cn, w, mid, 50000, 1e-9, &mn, &mx);
            if (res == 0) res = kl_ax_test(a, ord2, inv2_a, N, c, cn, w, mid, 200000, 1e-10, &mn, &mx);
            if (res == 1) cur_lo = mid; else hi = mid;
        }
        kl_ax_test(a, ord2, inv2_a, N, c, cn, w, cur_lo - 1e-6, 100000, 1e-9, &mn, &mx);
        double zmin = 1e300, zmax = 0.0; for (int64_t i = 0; i < N; i++) { if (c[i] < zmin) zmin = c[i]; if (c[i] > zmax) zmax = c[i]; }
        out_g[K] = cur_lo; out_zr[K] = zmax / zmin;
        double *c1 = (double*)malloc((size_t)N*8); for (int64_t i = 0; i < N; i++) c1[i] = 1.0;
        kl_ax_test(a, ord2, inv2_a, N, c1, cn, w, 1.0, 2000, -1.0, &mn, &mx);
        out_rho1[K] = 0.5 * (mn + mx); free(c1);
        lo = cur_lo; prev_c = c; prevN = N; free(cn); free(w);
    }
    if (prev_c) free(prev_c);
}
int audit_ax_identities(int32_t a, int32_t maxK, int32_t X, int64_t *out_max_err, int32_t *out_cnt) {
    int32_t Y = (a * X + 1) / 2;
    uint8_t *reach = (uint8_t *)calloc((size_t)Y + 1, 1); reach[1] = 1; int cnt = 1;
    for (int32_t n = 2; n <= Y; n++) {
        uint64_t u = (uint64_t)n;
        for (int st = 0; st < 250; st++) {
            if (u <= (uint64_t)n && u > 1 && !reach[u]) break;
            if (u == 1 || (u < (uint64_t)n && reach[u])) { reach[n] = 1; break; }
            if (u & 1ULL) { if (u > 1000000000000ULL) break; u = ((uint64_t)a * u + 1ULL) >> 1; } else u >>= 1;
        }
        if (reach[n]) cnt++;
    }
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int32_t n = 2; n <= Y; n++) if (!reach[n]) {
            uint64_t nxt = (n & 1) ? (((uint64_t)a * n + 1ULL) >> 1) : ((uint64_t)n >> 1);
            if (nxt <= (uint64_t)Y && reach[nxt]) { reach[n] = 1; changed = 1; cnt++; }
        }
    }
    int64_t *D=(int64_t*)calloc(3000,8), *O=(int64_t*)calloc(3000,8), *Dy=(int64_t*)calloc(3000,8), *Da=(int64_t*)calloc(3000,8);
    int64_t m_err = 0;
    for (int K = 2; K <= maxK; K++) {
        int M = 1; for (int j = 0; j < K; j++) M *= a; int M1 = M / a;
        int inv2 = (M + 1) / 2, inv2_a = (a + 1) / 2;
        memset(D,0,(size_t)M*8); memset(O,0,(size_t)M*8); memset(Dy,0,(size_t)M*8); memset(Da,0,(size_t)M*8);
        for (int n = 1; n <= X; n++) if (reach[n]) { int r = n % M; D[r]++; if (n & 1) O[r]++; }
        for (int n = 1; n <= X / 2; n++) if (reach[n]) Dy[n % M]++;
        for (int n = 1; n <= Y; n++) if (reach[n]) Da[n % M]++;
        for (int r = 1; r < M; r++) if (r % a) {
            int64_t d1 = llabs(D[r] - (Dy[(int)(((int64_t)r * inv2) % M)] + O[r])); if (d1 > m_err) m_err = d1;
            if (r % a == inv2_a) {
                int r0 = ((2 * r - 1) / a) % M1;
                if (r0 % a != 0) {
                    int64_t os = 0; for (int j = 0; j < a; j++) os += O[r0 + j * M1];
                    int64_t d2 = llabs(Da[r] - os); if (d2 > m_err) m_err = d2;
                }
            }
        }
    }
    free(D); free(O); free(Dy); free(Da); free(reach);
    *out_max_err = m_err; *out_cnt = cnt; return 0;
}

// ---------------- [HU2] MT u256/u384/u1536 3-STAGE ROUTE-C SOLVER ----------------
typedef struct { uint64_t w[4]; } u256;
typedef struct { uint64_t w[6]; } u384;
typedef struct { uint64_t w[24]; } u1536;

static inline int u256_iszero(u256 a) { return (a.w[0]|a.w[1]|a.w[2]|a.w[3]) == 0; }
static inline int u256_ge(u256 a, u256 b) { for (int i=3;i>=0;i--) if(a.w[i]!=b.w[i]) return a.w[i]>b.w[i]; return 1; }
static inline u256 u256_sub(u256 a, u256 b) {
    uint64_t bor=0;
    for(int i=0;i<4;i++){__uint128_t ai=a.w[i],bi=(__uint128_t)b.w[i]+bor;if(ai>=bi){a.w[i]=(uint64_t)(ai-bi);bor=0;}else{a.w[i]=(uint64_t)((((__uint128_t)1<<64)+ai)-bi);bor=1;}}
    return a;
}
static inline u256 u256_shl1(u256 a) { for(int i=3;i>0;i--)a.w[i]=(a.w[i]<<1)|(a.w[i-1]>>63);a.w[0]<<=1;return a; }
static uint64_t u256_divmod(u256 num, u256 den, u256 *rem_out) {
    u256 q={{0,0,0,0}}, rem={{0,0,0,0}}; int msb=255; while(msb>=0 && !((num.w[msb>>6]>>(msb&63))&1)) msb--;
    for(int i=msb;i>=0;i--){rem=u256_shl1(rem);rem.w[0]|=(num.w[i>>6]>>(i&63))&1;if(u256_ge(rem,den)){rem=u256_sub(rem,den);q.w[i>>6]|=1ULL<<(i&63);}}
    *rem_out=rem; return q.w[0];
}
static inline int u384_ge(u384 a, u384 b) { for(int i=5;i>=0;i--) if(a.w[i]!=b.w[i]) return a.w[i]>b.w[i]; return 1; }
static inline u384 u384_sub(u384 a, u384 b) {
    uint64_t bor=0;
    for(int i=0;i<6;i++){__uint128_t ai=a.w[i],bi=(__uint128_t)b.w[i]+bor;if(ai>=bi){a.w[i]=(uint64_t)(ai-bi);bor=0;}else{a.w[i]=(uint64_t)((((__uint128_t)1<<64)+ai)-bi);bor=1;}}
    return a;
}
static inline u384 mul_u128_u256_to_u384(__uint128_t x, u256 y) {
    uint64_t x0=(uint64_t)x, x1=(uint64_t)(x>>64); u384 r={{0,0,0,0,0,0}}; __uint128_t c=0;
    for(int j=0;j<4;j++){c+=(__uint128_t)x0*y.w[j];r.w[j]=(uint64_t)c;c>>=64;} r.w[4]=(uint64_t)c; c=0;
    for(int j=0;j<4;j++){c+=(__uint128_t)r.w[j+1]+(__uint128_t)x1*y.w[j];r.w[j+1]=(uint64_t)c;c>>=64;} r.w[5]=(uint64_t)c; return r;
}
static inline u384 u384_add(u384 a, u384 b) { __uint128_t c=0; for(int i=0;i<6;i++){c+=(__uint128_t)a.w[i]+b.w[i];a.w[i]=(uint64_t)c;c>>=64;} return a; }
static double u384_to_double(u384 a) { double r=0.0,s=1.0; for(int i=0;i<6;i++){r+=(double)a.w[i]*s;s*=18446744073709551616.0;} return r; }
static inline u1536 pow4_u384(u384 a) {
    uint64_t t[12]={0};
    for(int i=0;i<6;i++){__uint128_t c=0;for(int j=0;j<6;j++){c+=(__uint128_t)t[i+j]+(__uint128_t)a.w[i]*a.w[j];t[i+j]=(uint64_t)c;c>>=64;}t[i+6]+=(uint64_t)c;}
    u1536 r; memset(&r,0,sizeof(r));
    for(int i=0;i<12;i++){__uint128_t c=0;for(int j=0;j<12;j++){c+=(__uint128_t)r.w[i+j]+(__uint128_t)t[i]*t[j];r.w[i+j]=(uint64_t)c;c>>=64;}if(i+12<24)r.w[i+12]+=(uint64_t)c;}
    return r;
}
static inline int u1536_gt_shl(const u1536 *n4, const u1536 *d4, int sh) {
    int ws=sh>>6, bs=sh&63;
    for(int i=23;i>=0;i--){int si=i-ws;uint64_t dv=0;if(si>=0&&si<24){dv=d4->w[si]<<bs;if(bs>0&&si-1>=0)dv|=d4->w[si-1]>>(64-bs);}if(n4->w[i]!=dv)return n4->w[i]>dv;}
    return 0;
}
static inline int u1536_bitlen(const u1536 *a) { for(int i=23;i>=0;i--)if(a->w[i])return i*64+(64-__builtin_clzll(a->w[i])); return 0; }

typedef struct { __uint128_t en, pL, qL, pR, qR; u384 gL, gR; double rL, rR; } Cand;
typedef struct { int32_t lo, idx; __uint128_t en; } BrC;
static int cmp_brc(const void *a, const void *b) {
    const BrC *x=(const BrC*)a, *y=(const BrC*)b;
    if(x->lo!=y->lo) return (x->lo<y->lo)?-1:1; if(x->en!=y->en) return (x->en>y->en)?-1:1; return 0;
}
static int solve_cands_full(
    const Cand *cands, int nc, __uint128_t k0, double alp_f, u256 SCALE, double c4,
    __uint128_t *out_ks, int32_t *out_e, int32_t *out_br, __uint128_t *out_qm
) {
    BrC brs[2048]; int32_t ch_idx[3][64], ch_lo[3][64], ch_n[3];
    int32_t Dnums[3] = { 100, (int32_t)ceil((1.0+alp_f)*100.0), (int32_t)ceil((1.0+alp_f+alp_f*alp_f)*100.0) };
    for (int mi = 2; mi >= 0; mi--) {
        int m = mi + 1, Dnum = Dnums[mi], nb = 0;
        for (int i = 0; i < nc; i++) {
            __uint128_t en128 = cands[i].en; double en = (en128 < 100000000ULL) ? (double)en128 : 1e8;
            if (en * 400.0 < (double)Dnum) continue;
            double mrL = m * cands[i].rL, mrR = m * cands[i].rR;
            int bL=0; if(mrL>1.0){int exp;frexp(mrL,&exp);bL=exp+1;} int bR=0;{int exp;frexp(mrR+1.0,&exp);bR=exp+1;}
            int e1=4*(bL>bR?bL:bR); double hi_d=(double)((e1*Dnum)/400+4); int32_t hi=(en<hi_d)?(int32_t)en:(int32_t)hi_d;
            if (hi <= 0) continue;
            int32_t eL_hi=(mrL>hi)?(int32_t)ceil(c4*log(mrL/hi)+1e-12):0, eR_hi=(int32_t)ceil(c4*log(1.0+mrR/hi)+1e-12);
            int32_t em_hi=(eL_hi>eR_hi)?eL_hi:eR_hi; if((int64_t)em_hi*Dnum > (int64_t)400*hi) continue;
            int32_t lo=((em_hi*Dnum+399)/400); if(lo<1)lo=1; int32_t hi_b=hi;
            if (lo < hi_b) {
                int32_t eL_lo=(mrL>lo)?(int32_t)ceil(c4*log(mrL/lo)+1e-12):0, eR_lo=(int32_t)ceil(c4*log(1.0+mrR/lo)+1e-12);
                int32_t em_lo=(eL_lo>eR_lo)?eL_lo:eR_lo; if((int64_t)em_lo*Dnum<=(int64_t)400*lo) hi_b=lo;
            }
            while (lo < hi_b) {
                int32_t mid=(lo+hi_b)>>1;
                int32_t eL=(mrL>mid)?(int32_t)ceil(c4*log(mrL/mid)+1e-12):0, eR=(int32_t)ceil(c4*log(1.0+mrR/mid)+1e-12);
                int32_t em=(eL>eR)?eL:eR; if((int64_t)em*Dnum<=(int64_t)400*mid) hi_b=mid; else lo=mid+1;
            }
            brs[nb++] = (BrC){lo, i, en128};
        }
        if (nb == 0) return 0; qsort(brs, nb, sizeof(BrC), cmp_brc);
        __uint128_t cur_end=0; int has_cur=0, best_st=-1;
        for(int j=0;j<nb;j++){if(!has_cur||(__uint128_t)brs[j].lo>cur_end+1){best_st=brs[j].lo;cur_end=brs[j].en;has_cur=1;}else if(brs[j].en>cur_end)cur_end=brs[j].en;if(cur_end>=k0)break;}
        if (!has_cur || cur_end < k0) return 0; out_ks[mi] = (__uint128_t)(best_st - 1);
        __uint128_t cur=(__uint128_t)best_st; int bi=0, nch=0, best_lo=0, best_idx=-1; __uint128_t best_e=0;
        while (cur <= k0) {
            while(bi<nb && (__uint128_t)brs[bi].lo<=cur){if(best_idx<0||brs[bi].en>best_e){best_e=brs[bi].en;best_lo=brs[bi].lo;best_idx=brs[bi].idx;}bi++;}
            if(best_idx<0||nch>=64) return 0; ch_lo[mi][nch]=best_lo; ch_idx[mi][nch]=best_idx; nch++; cur=best_e+1;
        }
        ch_n[mi] = nch;
    }
    int32_t loc_e=0, loc_br=0; __uint128_t loc_qm=0;
    for (int mi = 0; mi < 3; mi++) {
        int m=mi+1, Dnum=Dnums[mi], nch=ch_n[mi]; __uint128_t qm=0;
        for (int j = 0; j < nch; j++) {
            uint64_t lo_b=(uint64_t)ch_lo[mi][j]; const Cand *cd=&cands[ch_idx[mi][j]];
            u384 nL=mul_u128_u256_to_u384((__uint128_t)m*cd->qL,SCALE), dL; memset(&dL,0,sizeof(dL));
            {__uint128_t c=0;for(int k=0;k<5;k++){c+=(__uint128_t)lo_b*cd->gL.w[k];dL.w[k]=(uint64_t)c;c>>=64;}dL.w[5]=(uint64_t)(c+(__uint128_t)lo_b*cd->gL.w[5]);}
            u1536 nL4=pow4_u384(nL), dL4=pow4_u384(dL);
            int eL=u1536_bitlen(&nL4)-u1536_bitlen(&dL4)-1; if(eL<0)eL=0; while(u1536_gt_shl(&nL4,&dL4,eL))eL++;
            u384 dR; memset(&dR,0,sizeof(dR));
            {__uint128_t c=0;for(int k=0;k<5;k++){c+=(__uint128_t)lo_b*cd->gR.w[k];dR.w[k]=(uint64_t)c;c>>=64;}dR.w[5]=(uint64_t)(c+(__uint128_t)lo_b*cd->gR.w[5]);}
            u384 nR=u384_add(dR,mul_u128_u256_to_u384((__uint128_t)m*cd->qR,SCALE)); u1536 nR4=pow4_u384(nR), dR4=pow4_u384(dR);
            int eR=u1536_bitlen(&nR4)-u1536_bitlen(&dR4)-1; if(eR<0)eR=0; while(u1536_gt_shl(&nR4,&dR4,eR))eR++;
            int mx=(eL>eR)?eL:eR; if((int64_t)mx*Dnum>(int64_t)400*(int64_t)lo_b)return 0;
            if(mx>loc_e)loc_e=mx; if(cd->qL>qm)qm=cd->qL; if(cd->qR>qm)qm=cd->qR;
        }
        if(nch>loc_br)loc_br=nch; if(m==1&&qm>loc_qm)loc_qm=qm;
    }
    *out_e=loc_e; *out_br=loc_br; *out_qm=loc_qm; return 1;
}
static inline int add_cand(
    Cand *buf, int nc, __uint128_t pL, __uint128_t qL, __uint128_t pR, __uint128_t qR,
    u256 La, u256 Ua, u256 L2, u256 U2, u256 SCALE, __uint128_t *max_en
) {
    u384 a1=mul_u128_u256_to_u384(qL,La), b1=mul_u128_u256_to_u384(pL,U2); if(!u384_ge(a1,b1))return nc;
    u384 gL=u384_sub(a1,b1); if((gL.w[0]|gL.w[1]|gL.w[2]|gL.w[3]|gL.w[4]|gL.w[5])==0)return nc;
    u384 a2=mul_u128_u256_to_u384(pR,L2), b2=mul_u128_u256_to_u384(qR,Ua); if(!u384_ge(a2,b2))return nc;
    u384 gR=u384_sub(a2,b2); if((gR.w[0]|gR.w[1]|gR.w[2]|gR.w[3]|gR.w[4]|gR.w[5])==0)return nc;
    __uint128_t en=qL+qR-1; if(en>*max_en)*max_en=en;
    double rL=u384_to_double(mul_u128_u256_to_u384(qL,SCALE))/u384_to_double(gL);
    double rR=u384_to_double(mul_u128_u256_to_u384(qR,SCALE))/u384_to_double(gR);
    buf[nc++]=(Cand){en,pL,qL,pR,qR,gL,gR,rL,rR}; return nc;
}
typedef struct {
    int32_t tid, n_thr, N; const uint32_t *as; const uint64_t *packed; const double *alpf;
    u256 L2_60, U2_60, S60, L2_65, U2_65, S65, L2_70, U2_70, S70; double c4;
    uint64_t *out_ks, *out_km, *out_kp, *out_ai, *out_qm_lo, *out_qm_hi; int32_t *out_flags, *out_e, *out_br;
} RCArg;
static void *rc_worker(void *vp) {
    RCArg *arg=(RCArg*)vp; Cand *buf=(Cand*)malloc(2048*sizeof(Cand));
    u256 den240={{0,0,0,1ULL<<48}}, p200={{200,0,0,0}};
    for (int i = arg->tid; i < arg->N; i += arg->n_thr) {
        uint32_t a=arg->as[i]; int Ba=32-__builtin_clz(a), Ea=40+3*Ba;
        __uint128_t k0=(((__uint128_t)1)<<Ea)-1, q_stop=k0*10;
        const uint64_t *pk=arg->packed+(size_t)i*16; u256 alp={{pk[0],pk[1],pk[2],pk[3]}};
        u256 base60={{pk[4],pk[5],pk[6],pk[7]}}, base65={{pk[8],pk[9],pk[10],pk[11]}}, base70={{pk[12],pk[13],pk[14],pk[15]}};
        u256 La60=u256_sub(base60,p200), Ua60=base60; {__uint128_t c=200;for(int w=0;w<4&&c;w++){c+=Ua60.w[w];Ua60.w[w]=(uint64_t)c;c>>=64;}}
        u256 La65=u256_sub(base65,p200), Ua65=base65; {__uint128_t c=200;for(int w=0;w<4&&c;w++){c+=Ua65.w[w];Ua65.w[w]=(uint64_t)c;c>>=64;}}
        u256 La70=u256_sub(base70,p200), Ua70=base70; {__uint128_t c=200;for(int w=0;w<4&&c;w++){c+=Ua70.w[w];Ua70.w[w]=(uint64_t)c;c>>=64;}}
        uint64_t a_cf[95]; __uint128_t p_cf[95], q_cf[95]; u256 rem, num=alp, den=den240;
        a_cf[0]=u256_divmod(num,den,&rem); num=den; den=rem; a_cf[1]=u256_divmod(num,den,&rem);
        p_cf[0]=a_cf[0]; q_cf[0]=1; p_cf[1]=(__uint128_t)a_cf[0]*a_cf[1]+1; q_cf[1]=a_cf[1];
        int len_cf=2; uint64_t max_ai=a_cf[1];
        while (len_cf < 95 && !u256_iszero(rem)) {
            num=den; den=rem; uint64_t ai=u256_divmod(num,den,&rem); a_cf[len_cf]=ai;
            p_cf[len_cf]=(__uint128_t)ai*p_cf[len_cf-1]+p_cf[len_cf-2]; q_cf[len_cf]=(__uint128_t)ai*q_cf[len_cf-1]+q_cf[len_cf-2];
            if(q_cf[len_cf]<=q_stop && ai>max_ai)max_ai=ai; len_cf++; if(q_cf[len_cf-1]>q_stop)break;
        }
        arg->out_ai[i]=max_ai; int flags=0; __uint128_t ks[3]={0,0,0}, qm=0; int32_t le=0, lbr=0; double alp_f=arg->alpf[i];
        for (int stg = 0; stg < 3; stg++) {
            u256 La=(stg==0)?La60:((stg==1)?La65:La70), Ua=(stg==0)?Ua60:((stg==1)?Ua65:Ua70);
            u256 L2=(stg==0)?arg->L2_60:((stg==1)?arg->L2_65:arg->L2_70), U2=(stg==0)?arg->U2_60:((stg==1)?arg->U2_65:arg->U2_70), SC=(stg==0)?arg->S60:((stg==1)?arg->S65:arg->S70);
            int nc=0; __uint128_t max_en=0;
            for(int n=1;n<len_cf-1;n++){nc=add_cand(buf,nc,(n&1)?p_cf[n-1]:p_cf[n],(n&1)?q_cf[n-1]:q_cf[n],(n&1)?p_cf[n]:p_cf[n-1],(n&1)?q_cf[n]:q_cf[n-1],La,Ua,L2,U2,SC,&max_en);if(q_cf[n]>q_stop)break;}
            if(max_en>=k0 && solve_cands_full(buf,nc,k0,alp_f,SC,arg->c4,ks,&le,&lbr,&qm)){flags|=1;break;}
            for(int n=1;n<len_cf-1;n++){uint64_t an1=a_cf[n+1];if(an1>1){uint64_t cs[4]={1,2,4,an1-1};for(int ci=0;ci<4;ci++){uint64_t c=cs[ci];if(c>=an1)continue;int dup=0;for(int k=0;k<ci;k++)if(cs[k]==c)dup=1;if(dup)continue;__uint128_t ps=p_cf[n-1]+(__uint128_t)c*p_cf[n],qs=q_cf[n-1]+(__uint128_t)c*q_cf[n];nc=add_cand(buf,nc,(n&1)?ps:p_cf[n],(n&1)?qs:q_cf[n],(n&1)?p_cf[n]:ps,(n&1)?q_cf[n]:qs,La,Ua,L2,U2,SC,&max_en);}}if(q_cf[n]>q_stop)break;}
            if(max_en>=k0 && solve_cands_full(buf,nc,k0,alp_f,SC,arg->c4,ks,&le,&lbr,&qm)){flags|=1;break;}
            for(int n=1;n<len_cf-1;n++){uint64_t an1=a_cf[n+1];if(an1>1){uint64_t seen_c[64];int ns=0;seen_c[ns++]=1;seen_c[ns++]=2;seen_c[ns++]=4;seen_c[ns++]=an1-1;for(uint64_t c=3;c<an1&&c<16;c++){int d=0;for(int k=0;k<ns;k++)if(seen_c[k]==c)d=1;if(!d&&nc<2040){seen_c[ns++]=c;__uint128_t ps=p_cf[n-1]+c*p_cf[n],qs=q_cf[n-1]+c*q_cf[n];nc=add_cand(buf,nc,(n&1)?ps:p_cf[n],(n&1)?qs:q_cf[n],(n&1)?p_cf[n]:ps,(n&1)?q_cf[n]:qs,La,Ua,L2,U2,SC,&max_en);}}for(uint64_t pw=8;pw<an1;pw*=2){int d=0;for(int k=0;k<ns;k++)if(seen_c[k]==pw)d=1;if(!d&&nc<2040){seen_c[ns++]=pw;__uint128_t ps=p_cf[n-1]+pw*p_cf[n],qs=q_cf[n-1]+pw*q_cf[n];nc=add_cand(buf,nc,(n&1)?ps:p_cf[n],(n&1)?qs:q_cf[n],(n&1)?p_cf[n]:ps,(n&1)?q_cf[n]:qs,La,Ua,L2,U2,SC,&max_en);}}}if(q_cf[n]>q_stop)break;}
            if(max_en>=k0 && solve_cands_full(buf,nc,k0,alp_f,SC,arg->c4,ks,&le,&lbr,&qm)){flags|=1;break;}
            if(stg==0)flags|=2; else if(stg==1)flags|=4; else flags|=8;
        }
        arg->out_flags[i]=flags; arg->out_e[i]=le; arg->out_br[i]=lbr;
        arg->out_qm_lo[i]=(uint64_t)qm; arg->out_qm_hi[i]=(uint64_t)(qm>>64);
        for(int mi=0;mi<3;mi++){uint64_t Kmax=(uint64_t)ks[mi];arg->out_ks[i*3+mi]=Kmax;uint64_t bm=1,bp=1;for(int n=0;n<len_cf;n++){if(q_cf[n]<=Kmax){if((n&1)==0)bm=(uint64_t)q_cf[n];else bp=(uint64_t)q_cf[n];}if(n>=1&&n<len_cf-1&&q_cf[n]<=Kmax){uint64_t cmx=(uint64_t)((Kmax-q_cf[n-1])/q_cf[n]);if(a_cf[n+1]<cmx)cmx=a_cf[n+1];if(cmx>=1){uint64_t qs=(uint64_t)(q_cf[n-1]+cmx*q_cf[n]);if(((n-1)&1)==0)bm=qs;else bp=qs;}}}arg->out_km[i*3+mi]=bm;arg->out_kp[i*3+mi]=bp;}
    }
    free(buf); return NULL;
}
void run_rc_batch(
    int32_t N, const uint32_t *as, const uint64_t *packed, const double *alpf,
    const uint64_t *consts, double c4, int32_t n_thr,
    uint64_t *out_ks, int32_t *out_flags, int32_t *out_e, int32_t *out_br,
    uint64_t *out_ai, uint64_t *out_qm_lo, uint64_t *out_qm_hi, uint64_t *out_km, uint64_t *out_kp
) {
    u256 L2_60={{consts[0],consts[1],consts[2],consts[3]}}, U2_60={{consts[4],consts[5],consts[6],consts[7]}}, S60={{consts[8],consts[9],consts[10],consts[11]}};
    u256 L2_65={{consts[12],consts[13],consts[14],consts[15]}}, U2_65={{consts[16],consts[17],consts[18],consts[19]}}, S65={{consts[20],consts[21],consts[22],consts[23]}};
    u256 L2_70={{consts[24],consts[25],consts[26],consts[27]}}, U2_70={{consts[28],consts[29],consts[30],consts[31]}}, S70={{consts[32],consts[33],consts[34],consts[35]}};
    pthread_t thrs[16]; RCArg args[16];
    for(int t=0;t<n_thr;t++){args[t]=(RCArg){t,n_thr,N,as,packed,alpf,L2_60,U2_60,S60,L2_65,U2_65,S65,L2_70,U2_70,S70,c4,out_ks,out_km,out_kp,out_ai,out_qm_lo,out_qm_hi,out_flags,out_e,out_br};pthread_create(&thrs[t],NULL,rc_worker,&args[t]);}
    for(int t=0;t<n_thr;t++)pthread_join(thrs[t],NULL);
}

// ---------------- [HU3] O(K) INCREMENTAL u896 BEAM + u16k DIRECT RETURN ----------------
typedef struct { uint64_t w[14]; } u896;
static inline u896 u896_zero(void) { u896 r; memset(&r, 0, sizeof(r)); return r; }
static inline u896 u896_bit(int k) { u896 r = u896_zero(); r.w[k >> 6] = 1ULL << (k & 63); return r; }
static inline u896 u896_add_u32(u896 a, uint32_t b) { __uint128_t c=(__uint128_t)a.w[0]+b; a.w[0]=(uint64_t)c; c>>=64; for(int i=1;i<14&&c;i++){c+=a.w[i];a.w[i]=(uint64_t)c;c>>=64;} return a; }
static inline u896 u896_add(u896 a, u896 b) { __uint128_t c=0; for(int i=0;i<14;i++){c+=(__uint128_t)a.w[i]+b.w[i];a.w[i]=(uint64_t)c;c>>=64;} return a; }
static inline int u896_eq(u896 a, u896 b) { for(int i=0;i<14;i++) if(a.w[i]!=b.w[i]) return 0; return 1; }
static inline int u896_lt(u896 a, u896 b) { for(int i=13;i>=0;i--) if(a.w[i]!=b.w[i]) return a.w[i]<b.w[i]; return 0; }
static inline u896 u896_mul3(u896 a) { __uint128_t c=0; for(int i=0;i<14;i++){c+=(__uint128_t)a.w[i]*3ULL;a.w[i]=(uint64_t)c;c>>=64;} return a; }
static inline u896 u896_shl1(u896 a) { u896 r; r.w[0]=a.w[0]<<1; for(int i=1;i<14;i++) r.w[i]=(a.w[i]<<1)|(a.w[i-1]>>63); return r; }
static inline u896 u896_shr1(u896 a) { u896 r; for(int i=0;i<13;i++) r.w[i]=(a.w[i]>>1)|(a.w[i+1]<<63); r.w[13]=a.w[13]>>1; return r; }
static inline u896 u896_mul3_p1_shr1(u896 a) { __uint128_t c=1; uint64_t tmp[14]; for(int i=0;i<14;i++){c+=(__uint128_t)a.w[i]*3ULL;tmp[i]=(uint64_t)c;c>>=64;} u896 r; for(int i=0;i<13;i++) r.w[i]=(tmp[i]>>1)|(tmp[i+1]<<63); r.w[13]=(tmp[13]>>1)|((uint64_t)c<<63); return r; }
static int32_t MIN_O[896]; static u896 POW3[600];
static void init_tables(void) {
    MIN_O[0]=0; u896 p3=u896_bit(0),p2=u896_bit(0); int o=0;
    for(int t=1;t<896;t++){p2=u896_shl1(p2);while(u896_lt(p3,p2)){p3=u896_mul3(p3);o++;} MIN_O[t]=o;}
    POW3[0]=u896_bit(0); for(int i=1;i<600;i++) POW3[i]=u896_mul3(POW3[i-1]);
}
typedef struct { u896 r, u1, u2; double score, cd1, cd2, delta; int32_t o1, o2; } IncBeam;
static int cmp_inc(const void *a, const void *b) { double sa=((const IncBeam*)a)->score, sb=((const IncBeam*)b)->score; return (sa<sb)?-1:(sa>sb?1:0); }
static inline int trace_s24_fast(uint64_t r, int K) { uint64_t u=r; int32_t o=0; for(int s=1;s<=K;s++){if(u&1){o++;u=(3*u+1)>>1;}else{u>>=1;}if(o<MIN_O[s])return 0;} return 1; }
static inline void trace_init24(u896 r, int K, u896 *out_u, int32_t *out_o, double *out_cd3) {
    u896 u=r; int32_t o=0; double cd3=0.0,inv3=1.0/3.0,p3=1.0,p2=1.0;
    for(int s=1;s<=K;s++){if(u.w[0]&1){o++;u=u896_mul3_p1_shr1(u);p3*=inv3;cd3+=p2*p3;}else{u=u896_shr1(u);}p2*=2.0;}
    *out_u=u; *out_o=o; *out_cd3=cd3;
}
int beam_hunt_inc(int32_t K_max, int32_t beam_w, int32_t d, double o_pen, int32_t req_m128, int32_t check_k,
                  int32_t *out_K, int32_t *out_o, uint64_t *out_w14, double *out_delta_prev) {
    init_tables(); uint32_t M0=1u<<24;
    uint32_t *s24=(uint32_t*)malloc(350000*4), *nxt_r=(uint32_t*)malloc(350000*4);
    s24[0]=1; int cnt=1;
    for(int K=2;K<=24;K++){uint32_t half=1u<<(K-1);int nc=0;for(int i=0;i<cnt;i++){if(trace_s24_fast(s24[i],K))nxt_r[nc++]=s24[i];if(trace_s24_fast((uint64_t)s24[i]+half,K))nxt_r[nc++]=s24[i]+half;}cnt=nc;memcpy(s24,nxt_r,(size_t)cnt*4);}
    free(nxt_r);
    uint8_t *bm=(uint8_t*)calloc(M0,1); for(int i=0;i<cnt;i++) bm[s24[i]]=1;
    IncBeam *beam=(IncBeam*)malloc((size_t)(2*beam_w+400000)*sizeof(IncBeam));
    IncBeam *nxtb=(IncBeam*)malloc((size_t)(2*beam_w+400000)*sizeof(IncBeam));
    int nb=0;
    for(int i=0;i<cnt;i++){
        if(bm[(s24[i]+d)&(M0-1u)] && (req_m128<0 || (int32_t)(s24[i]&127)==req_m128)){
            u896 rr=u896_zero(); rr.w[0]=s24[i]; u896 u1,u2; int32_t o1,o2; double cd1,cd2;
            trace_init24(rr,24,&u1,&o1,&cd1); trace_init24(u896_add_u32(rr,(uint32_t)d),24,&u2,&o2,&cd2);
            beam[nb++]=(IncBeam){rr,u1,u2,0.0,cd1,cd2,cd1-cd2,o1,o2};
        }
    }
    free(s24); free(bm); *out_K=-1; *out_o=0; *out_delta_prev=0.0; double p2=exp2(24.0);
    for(int K=25;K<=K_max;K++){
        u896 half=u896_bit(K-1); int nn=0;
        for(int i=0;i<nb;i++){
            const IncBeam *cur=&beam[i];
            for(int bit=0;bit<2;bit++){
                u896 r1=bit?u896_add(cur->r,half):cur->r;
                u896 u1=bit?u896_add(cur->u1,POW3[cur->o1]):cur->u1;
                u896 u2=bit?u896_add(cur->u2,POW3[cur->o2]):cur->u2;
                int32_t o1=cur->o1, o2=cur->o2; double cd1=cur->cd1, cd2=cur->cd2;
                if(u1.w[0]&1){o1++;u1=u896_mul3_p1_shr1(u1);cd1+=p2/pow(3.0,(double)o1);}else{u1=u896_shr1(u1);}
                if(o1<MIN_O[K]) continue;
                if(u2.w[0]&1){o2++;u2=u896_mul3_p1_shr1(u2);cd2+=p2/pow(3.0,(double)o2);}else{u2=u896_shr1(u2);}
                if(o2<MIN_O[K]) continue;
                if(u896_eq(u1,u2) && o1==o2){*out_K=K;*out_o=o1;for(int k=0;k<14;k++)out_w14[k]=r1.w[k];free(beam);free(nxtb);return 0;}
                double delta=cd1-cd2, err=fabs((double)d-delta)+o_pen*abs(o1-o2);
                nxtb[nn++]=(IncBeam){r1,u1,u2,err,cd1,cd2,delta,o1,o2};
            }
        }
        p2*=2.0; if(nn>beam_w){qsort(nxtb,nn,sizeof(IncBeam),cmp_inc);nn=beam_w;}
        nb=nn; memcpy(beam,nxtb,(size_t)nb*sizeof(IncBeam));
        if(K==check_k && nb>0) *out_delta_prev=beam[0].delta;
        if(nb==0) break;
    }
    free(beam); free(nxtb); return 0;
}

typedef struct { uint64_t w[256]; } u16k;
static inline void mul_add_u16k(u16k *d, int nw, uint64_t mul, uint64_t add, int sh) {
    __uint128_t c = add;
    for (int i = 0; i < nw; i++) { c += (__uint128_t)d->w[i] * mul; d->w[i] = (uint64_t)c; c >>= 64; }
    if (c && nw < 255) d->w[nw] = (uint64_t)c;
    int ws = sh >> 6, bs = sh & 63;
    if (bs == 0) { for (int i = 0; i < nw - ws; i++) d->w[i] = d->w[i + ws]; for (int i = nw - ws; i < nw; i++) d->w[i] = 0; }
    else { for (int i = 0; i < nw - ws - 1; i++) d->w[i] = (d->w[i + ws] >> bs) | (d->w[i + ws + 1] << (64 - bs)); d->w[nw - ws - 1] = d->w[nw - 1] >> bs; for (int i = nw - ws; i < nw; i++) d->w[i] = 0; }
}
static inline int lt_u64_u16k(const u16k *d, int nw, uint64_t x0) { for (int i = 1; i < nw; i++) if (d->w[i]) return 0; return d->w[0] < x0; }
static inline int eq_u64_u16k(const u16k *d, int nw, uint64_t x0) { for (int i = 1; i < nw; i++) if (d->w[i]) return 0; return d->w[0] == x0; }
int32_t dr_scan_c(
    uint64_t a, int32_t sgn, const uint64_t *xs, int32_t N_xs,
    const int32_t *ks, const int32_t *Ks, const uint64_t *Bs, int32_t n_tgt,
    int32_t B_MAC, int32_t max_stp,
    const int32_t *tab_s, const int32_t *tab_tv, const uint64_t *tab_coef, const int64_t *tab_add,
    const int32_t *t1_s, const int32_t *t1_tv, const uint64_t *t1_coef, const int64_t *t1_add,
    uint64_t *out_x, int32_t *out_k, int32_t max_out
) {
    (void)t1_tv; (void)t1_coef; (void)t1_add;
    uint64_t mask = (1ULL << B_MAC) - 1ULL; uint32_t max_B = 1U << B_MAC; int32_t n_hits = 0;
    for (int32_t xi = 0; xi < N_xs; xi++) {
        uint64_t x0 = xs[xi];
        for (int32_t ti = 0; ti < n_tgt; ti++) {
            uint64_t B_k = Bs[ti]; if (x0 >= B_k) continue;
            int32_t k = ks[ti], K = Ks[ti]; int nw = (K + 320) / 64 + 2; if (nw > 256) nw = 256;
            u16k d; memset(&d, 0, (size_t)nw * 8); d.w[0] = x0;
            int32_t rem = k, tv = 0, ok = 1, hit = 0;
            while (rem >= max_stp) {
                uint64_t r = d.w[0] & mask; int32_t ds = tab_s[r];
                if (ds == 0) {
                    if (d.w[0] < max_B && t1_s[r] > 0) { int allz=1; for(int j=1;j<nw;j++)if(d.w[j]){allz=0;break;} if(allz){ok=0;break;} }
                    __uint128_t y = (__uint128_t)a * d.w[0] + sgn; uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
                    int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
                    tv += v; if (tv > K) { ok = 0; break; }
                    if (nw == 2) { __uint128_t val = (__uint128_t)a*d.w[0] + (((__uint128_t)a*d.w[1])<<64) + sgn; val >>= v; d.w[0]=(uint64_t)val; d.w[1]=(uint64_t)(val>>64); }
                    else {
                        __uint128_t c = (__uint128_t)d.w[0]*a + sgn; d.w[0]=(uint64_t)c; c>>=64;
                        for(int j=1;j<nw;j++){c+=(__uint128_t)d.w[j]*a;d.w[j]=(uint64_t)c;c>>=64;}
                        int ws=v>>6,bs=v&63;
                        if(bs==0){for(int j=0;j<nw-ws;j++)d.w[j]=d.w[j+ws];for(int j=nw-ws;j<nw;j++)d.w[j]=0;}
                        else{for(int j=0;j<nw-ws-1;j++)d.w[j]=(d.w[j+ws]>>bs)|(d.w[j+ws+1]<<(64-bs));d.w[nw-ws-1]=d.w[nw-1]>>bs;for(int j=nw-ws;j<nw;j++)d.w[j]=0;}
                    }
                    rem--; if(rem==0){if(tv==K && eq_u64_u16k(&d,nw,x0))hit=1;ok=0;break;}
                    if(lt_u64_u16k(&d,nw,x0)){ok=0;break;}
                } else {
                    int32_t dv=tab_tv[r]; uint64_t c_m=tab_coef[r]; int64_t add_v=tab_add[r];
                    tv += dv; if (tv > K) { ok = 0; break; }
                    if (nw == 2) { __uint128_t lo=(__uint128_t)d.w[0]*c_m+add_v, val=lo+(((__uint128_t)d.w[1]*c_m)<<64); val>>=dv; d.w[0]=(uint64_t)val; d.w[1]=(uint64_t)(val>>64); }
                    else {
                        if(add_v>=0) mul_add_u16k(&d,nw,c_m,(uint64_t)add_v,dv);
                        else {
                            __uint128_t c=(__uint128_t)d.w[0]*c_m-(uint64_t)(-add_v); d.w[0]=(uint64_t)c; c>>=64;
                            for(int j=1;j<nw;j++){c+=(__uint128_t)d.w[j]*c_m;d.w[j]=(uint64_t)c;c>>=64;}
                            int ws=dv>>6,bs=dv&63;
                            if(bs==0){for(int j=0;j<nw-ws;j++)d.w[j]=d.w[j+ws];for(int j=nw-ws;j<nw;j++)d.w[j]=0;}
                            else{for(int j=0;j<nw-ws-1;j++)d.w[j]=(d.w[j+ws]>>bs)|(d.w[j+ws+1]<<(64-bs));d.w[nw-ws-1]=d.w[nw-1]>>bs;for(int j=nw-ws;j<nw;j++)d.w[j]=0;}
                        }
                    }
                    rem -= ds; if(rem==0){if(tv==K && eq_u64_u16k(&d,nw,x0))hit=1;ok=0;break;}
                    if(lt_u64_u16k(&d,nw,x0)){ok=0;break;}
                }
            }
            while (ok && rem > 0) {
                uint64_t r = d.w[0] & mask;
                if (d.w[0] < max_B && t1_s[r] > 0) { int allz=1; for(int j=1;j<nw;j++)if(d.w[j]){allz=0;break;} if(allz){ok=0;break;} }
                __uint128_t y = (__uint128_t)a * d.w[0] + sgn; uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
                int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
                tv += v; if (tv > K) { ok = 0; break; }
                if (nw == 2) { __uint128_t val=(__uint128_t)a*d.w[0]+(((__uint128_t)a*d.w[1])<<64)+sgn; val>>=v; d.w[0]=(uint64_t)val; d.w[1]=(uint64_t)(val>>64); }
                else {
                    __uint128_t c=(__uint128_t)d.w[0]*a+sgn; d.w[0]=(uint64_t)c; c>>=64;
                    for(int j=1;j<nw;j++){c+=(__uint128_t)d.w[j]*a;d.w[j]=(uint64_t)c;c>>=64;}
                    int ws=v>>6,bs=v&63;
                    if(bs==0){for(int j=0;j<nw-ws;j++)d.w[j]=d.w[j+ws];for(int j=nw-ws;j<nw;j++)d.w[j]=0;}
                    else{for(int j=0;j<nw-ws-1;j++)d.w[j]=(d.w[j+ws]>>bs)|(d.w[j+ws+1]<<(64-bs));d.w[nw-ws-1]=d.w[nw-1]>>bs;for(int j=nw-ws;j<nw;j++)d.w[j]=0;}
                }
                rem--; if(rem==0){if(tv==K && eq_u64_u16k(&d,nw,x0))hit=1;ok=0;break;}
                if(lt_u64_u16k(&d,nw,x0)){ok=0;break;}
            }
            if (hit && n_hits < max_out) { out_x[n_hits] = x0; out_k[n_hits] = k; n_hits++; }
        }
    }
    return n_hits;
}
"""


def u256_words(val):
    return [(val >> (64 * j)) & 0xFFFFFFFFFFFFFFFF for j in range(4)]


def ctz64_vec(arr):
    tz = np.zeros(len(arr), dtype=np.int32)
    z = (arr & np.uint64(0xFFFFFFFF)) == 0; rem = arr.copy()
    tz[z] += 32; rem[z] >>= 32
    z = (rem & np.uint64(0xFFFF)) == 0; tz[z] += 16; rem[z] >>= 16
    z = (rem & np.uint64(0xFF)) == 0; tz[z] += 8; rem[z] >>= 8
    z = (rem & np.uint64(0xF)) == 0; tz[z] += 4; rem[z] >>= 4
    z = (rem & np.uint64(0x3)) == 0; tz[z] += 2; rem[z] >>= 2
    z = (rem & np.uint64(0x1)) == 0; tz[z] += 1
    return tz


def build_ax_sieve(a, sgn, max_K_sieve):
    sieve_dict = {}
    cur_r, cur_d, cur_c = np.array([1], dtype=np.uint64), np.array([1], dtype=np.uint64), np.array([1], dtype=np.uint64)
    a_u = np.uint64(a)
    for k_s in range(1, max_K_sieve + 1):
        h = np.uint64(1 << (k_s - 1))
        nr = np.concatenate([cur_r, cur_r + h])
        nd = np.concatenate([cur_d, cur_d + cur_c * h])
        nc = np.concatenate([cur_c, cur_c])
        odd = (nd & np.uint64(1)) == 1
        nc[odd] *= a_u
        nd[odd] = nd[odd] * a_u + np.uint64(1) if sgn == 1 else nd[odd] * a_u - np.uint64(1)
        both = nc | nd; tz = ctz64_vec(both)
        nc >>= tz.astype(np.uint64); nd >>= tz.astype(np.uint64)
        alive = ((nc & np.uint64(1)) == 0) | ((nc + nd) >= (np.uint64(1 << k_s) + nr))
        cur_r, cur_d, cur_c = nr[alive], nd[alive], nc[alive]
        sieve_dict[k_s] = cur_r
    return sieve_dict


def build_ax_tables(a, sgn, B_MAC, max_stp):
    M = 1 << B_MAC; xs = np.arange(1, M, 2, dtype=np.uint64)
    ys = np.uint64(a) * xs + np.uint64(1) if sgn == 1 else np.uint64(a) * xs - np.uint64(1)
    v1 = ctz64_vec(ys); d1 = ys >> v1.astype(np.uint64); ok1 = v1 < B_MAC
    t1_s, t1_tv = np.zeros(M, dtype=np.int32), np.zeros(M, dtype=np.int32)
    t1_coef, t1_add = np.ones(M, dtype=np.uint64), np.zeros(M, dtype=np.int64)
    r_ok = xs[ok1]; t1_s[r_ok] = 1; t1_tv[r_ok] = v1[ok1]; t1_coef[r_ok] = a; t1_add[r_ok] = sgn
    t1_d = np.zeros(M, dtype=np.uint64); t1_d[r_ok] = d1[ok1]
    cur_s, cur_tv, cur_c, cur_a, cur_d = t1_s.copy(), t1_tv.copy(), t1_coef.copy(), t1_add.copy(), t1_d.copy()
    can_more = cur_d > np.uint64(1)
    for _ in range(max_stp - 1):
        idx = np.where(can_more)[0]
        if len(idx) == 0: break
        r2 = cur_d[idx] & np.uint64(M - 1); nx_tv = cur_tv[idx] + t1_tv[r2]
        ok_step = (t1_s[r2] > 0) & (nx_tv <= B_MAC)
        if not np.any(ok_step): break
        cur_s[idx[~ok_step]] = -cur_s[idx[~ok_step]]; idx = idx[ok_step]; r2 = cur_d[idx] & np.uint64(M - 1)
        cur_s[idx] += 1; cur_tv[idx] = cur_tv[idx] + t1_tv[r2]; cur_c[idx] *= np.uint64(a)
        cur_a[idx] = cur_a[idx] * a + sgn * (1 << (cur_tv[idx] - t1_tv[r2]))
        cur_d[idx] = cur_d[idx] >> t1_tv[r2].astype(np.uint64); can_more = cur_d[idx] > np.uint64(1)
        cur_s[idx[~can_more]] = -cur_s[idx[~can_more]]
    return (B_MAC, M, np.abs(cur_s), cur_tv, cur_c, cur_a, t1_s, t1_tv, t1_coef, t1_add, max_stp)


def verify_pair_exact(n1, n2, K):
    v1, v2, c1, c2, o1, o2, tails = n1, n2, 0, 0, 0, 0, []
    for s in range(1, K + 1):
        b1, b2 = v1 & 1, v2 & 1
        if b1: o1 += 1; v1 = (3 * v1 + 1) // 2; c1 = 3 * c1 + (1 << (s - 1))
        else: v1 //= 2
        if b2: o2 += 1; v2 = (3 * v2 + 1) // 2; c2 = 3 * c2 + (1 << (s - 1))
        else: v2 //= 2
        assert v1 >= n1 and v2 >= n2
        if s >= K - 2: tails.append((b1, b2))
    assert v1 == v2 and o1 == o2 and c1 - c2 == (n2 - n1) * (3 ** o1)
    return o1, v1, c1 - c2, tails


def make_verify_5x_int_cert(K, p_g, q_g, scale):
    N = 5 ** (K - 1); M = N // 5; g = p_g / q_g; inv2_5, p2o = 3, 16
    step_mul, m0_off = (p2o * inv2_5 - 1) // 5, (2 * inv2_5 - 1) // 5
    w16_f = 16.0 ** (-g); ws_f = [(5.0 / (1 << (t + 1))) ** g for t in range(4)]
    thit = {m: next(t for t in range(4) if (((1 << t) * m) % 5) == 3) for m in range(1, 5)}
    c = [1.0] * N
    for _ in range(400):
        w = [min(c[r + j * M] for j in range(5)) for r in range(M)]
        cn = [w16_f * c[(16 * i + step_mul) % N] + (ws_f[thit[(2 * i + m0_off) % 5]] * w[((((1 << thit[(2 * i + m0_off) % 5]) * (2 * i + m0_off)) - 3) // 5) % M] if (2 * i + m0_off) % 5 else 0.0) for i in range(N)]
        s = sum(cn) / N; c = [0.5 * c[i] + 0.5 * cn[i] / s for i in range(N)]
    mn_c = min(c); u = [int(round(scale * v / mn_c)) for v in c]
    wl = 100000; w16_i = int(wl * w16_f)
    while (w16_i ** q_g) * (16 ** p_g) > (wl ** q_g): w16_i -= 1
    assert (w16_i ** q_g) * (16 ** p_g) <= (wl ** q_g)
    ws_i = []
    for t in range(4):
        p2s = 1 << (t + 1); val = int(wl * ((5.0 / p2s) ** g))
        while (val ** q_g) * (p2s ** p_g) > (wl ** q_g) * (5 ** p_g): val -= 1
        assert (val ** q_g) * (p2s ** p_g) <= (wl ** q_g) * (5 ** p_g)
        ws_i.append(val)
    wu = [min(u[r + j * M] for j in range(5)) for r in range(M)]
    min_sl = 10 ** 30; min_rat = 1e9
    for i in range(N):
        rhs = w16_i * u[(16 * i + step_mul) % N]
        m0 = 2 * i + m0_off; ma = m0 % 5
        if ma != 0:
            th = thit[ma]; r0 = ((((1 << th) * m0) - 3) // 5) % M
            rhs += ws_i[th] * wu[r0]
        sl = rhs - wl * u[i]; assert sl > 0
        if sl < min_sl: min_sl = sl
        min_rat = min(min_rat, rhs / (wl * u[i]))
    return K, N, p_g, q_g, wl, w16_i, ws_i, (min(u), max(u), min_sl, min_rat, u)


with tempfile.TemporaryDirectory(prefix="hu_") as td:
    cp, sp = os.path.join(td, "hu.c"), os.path.join(td, "hu.so")
    with open(cp, "w") as f:
        f.write(C_HU_SRC)
    clang_proc = subprocess.Popen(
        ["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp, "-lm"]
    )

    # Pre-sieve & prepack Route-C batch [1,000,003..1,060,001] (30,000 mod -> 530,000 cumulative across 2^20 = 1,048,576!)
    MAX_A = 1060005
    spf = list(range(MAX_A))
    for i in range(2, int(MAX_A ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, MAX_A, i):
                if spf[j] == j: spf[j] = i

    as_list = list(range(1000003, 1060002, 2))
    N_rc = len(as_list)
    assert N_rc == 30000 and 500000 + N_rc == 530000 and 530000 * 6 == 3180000
    assert (1 << 20) - 1 in as_list and (1 << 20) + 1 in as_list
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
    lib.kl_sweep_16_mt.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
    lib.kl_ax_sweep.argtypes = [ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
    lib.audit_ax_identities.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_void_p] * 2
    lib.run_rc_batch.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 4 + [ctypes.c_double, ctypes.c_int32] + [ctypes.c_void_p] * 9
    lib.beam_hunt_inc.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_double] + [ctypes.c_int32] * 2 + [ctypes.c_void_p] * 4
    lib.dr_scan_c.argtypes = [ctypes.c_uint64, ctypes.c_int32] + [ctypes.c_void_p] * 5 + [ctypes.c_int32] * 3 + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [HU1] KRASIKOV K = 16 (14,348,907 st), ASYMP K=6..16, & 5x+1 / 7x+1 BASIN-OF-1
    # =========================================================================
    print("\n[HU1] KRASIKOV K = 16 (14,348,907 st), K=6..16 ASYMPTOTICS, & 5x+1 / 7x+1 BASIN-OF-1 EXPONENTS")

    g16, zr16 = (ctypes.c_double * 18)(), (ctypes.c_double * 18)()
    t_kl = time.perf_counter()
    lib.kl_sweep_16_mt(g16, zr16)
    dt_kl16 = time.perf_counter() - t_kl
    assert abs(g16[16] - 0.8892670) < 2e-5 and g16[15] > 0.881

    ks_all = np.array(list(range(6, 17)), dtype=np.float64)
    gs_all = np.array([g16[int(k)] for k in ks_all], dtype=np.float64)
    gaps_all = 1.0 - gs_all
    r16_ratio = (1.0 - g16[16]) / (1.0 - g16[15])
    lx, ly = np.log(ks_all), np.log(gaps_all)
    beta_p, lap_p = np.polyfit(lx, ly, 1); beta_p = -beta_p
    rmse_p = math.sqrt(float(np.mean((gaps_all - math.exp(lap_p) * (ks_all ** (-beta_p))) ** 2)))
    lr_e, la_e = np.polyfit(ks_all, ly, 1); rho_e = math.exp(lr_e)
    rmse_e = math.sqrt(float(np.mean((gaps_all - math.exp(la_e) * (rho_e ** ks_all)) ** 2)))
    best_sat = (1e9, 0.0, 0.0)
    for gi in np.linspace(0.90, 0.9995, 2000):
        dy = gi - gs_all
        if np.any(dy <= 0): continue
        lrs, ic = np.polyfit(ks_all, np.log(dy), 1)
        err = math.sqrt(float(np.mean((gs_all - (gi - math.exp(ic) * (math.exp(lrs) ** ks_all))) ** 2)))
        if err < best_sat[0]: best_sat = (err, gi, math.exp(lrs))
    best_st = (1e9, 0.0, 0.0)
    for al in np.linspace(0.3, 1.3, 500):
        xka = ks_all ** al
        sl, ic = np.polyfit(xka, ly, 1)
        err = math.sqrt(float(np.mean((gaps_all - math.exp(ic) * np.exp(sl * xka)) ** 2)))
        if err < best_st[0]: best_st = (err, al, -sl)

    # Exact 5x+1 & 7x+1 disjointness audit + KL CW sweep + Lean-ready K=2,3 integer certs
    ax_audit = {}
    for a_v, mK_a, X_a in ((5, 4, 100000), (7, 3, 100000)):
        me, cnt = ctypes.c_int64(), ctypes.c_int32()
        lib.audit_ax_identities(a_v, mK_a, X_a, ctypes.byref(me), ctypes.byref(cnt))
        assert me.value == 0
        ax_audit[a_v] = (me.value, cnt.value)

    ax_sweeps = {}
    for a_v, Km_a in ((5, 8), (7, 6)):
        ga, zra, r1a = (ctypes.c_double * 12)(), (ctypes.c_double * 12)(), (ctypes.c_double * 12)()
        lib.kl_ax_sweep(a_v, Km_a, ga, zra, r1a)
        assert all(r1a[k] < 1.0 for k in range(2, Km_a + 1))
        ax_sweeps[a_v] = [(k, a_v ** k, a_v ** (k - 1), ga[k], r1a[k], zra[k]) for k in range(2, Km_a + 1)]
    assert ax_sweeps[5][-1][3] > math.log(2) / math.log(5)  # K=8 (0.4494756) strictly > log(2)/log(5) (0.43068)!

    c5_k2 = make_verify_5x_int_cert(2, 1, 4, 200)
    c5_k3_7_25 = make_verify_5x_int_cert(3, 7, 25, 400)
    c5_k3_29_100 = make_verify_5x_int_cert(3, 29, 100, 1000)

    print(f"  * 8-Thread KL K=2..16 Sweep (dt={dt_kl16:.3f}s): K=16 (mod 43,046,721, 14,348,907 st) -> gamma(16)={g16[16]:.7f} (zmax/zmin={zr16[16]:.2f})!")
    print(f"    - K=16 stats: 1-gamma={1-g16[16]:.6f}, r_16=(1-g16)/(1-g15)={r16_ratio:.4f}")
    print(f"    - [K=6..16] Pow(A/K^b): b={beta_p:.4f}, RMSE={rmse_p:.2e} | Exp(g_inf=1): rho={rho_e:.5f}, RMSE={rmse_e:.2e} | Sat(g_inf<1): g_inf={best_sat[1]:.4f}, r={best_sat[2]:.5f}, RMSE={best_sat[0]:.2e} | Stretch(1): a={best_st[1]:.3f}, RMSE={best_st[0]:.2e}")
    print(f"  * Generalized ax+1 Exact Partition Audit (X=100,000, closed ReachesOne_a): a=5 (K=2..4, cnt={ax_audit[5][1]}) max_err={ax_audit[5][0]}; a=7 (K=2..3, cnt={ax_audit[7][1]}) max_err={ax_audit[7][0]}!")
    print(f"  * 5x+1 Basin-of-1 Exponents (mod 5^K, 4-step 5^(K-1) st, log2/log5={math.log(2)/math.log(5):.5f}): K=7 (0.4328) & K=8 (0.4495) BEAT log2/log5!")
    for k, md, st, gm, r1, zr in ax_sweeps[5]:
        print(f"    - 5x+1 K={k} (mod {md:7,d}, {st:6,d} st): gamma_5={gm:.7f}, rho(M_K(1))={r1:.7f} (<1), zr={zr:.2f}")
    print(f"  * 7x+1 Basin-of-1 Exponents (mod 7^K, 3-step {{1,2,4}} QR orbit 7^(K-1) st, log2/log7={math.log(2)/math.log(7):.5f}):")
    for k, md, st, gm, r1, zr in ax_sweeps[7]:
        print(f"    - 7x+1 K={k} (mod {md:7,d}, {st:6,d} st): gamma_7={gm:.7f}, rho(M_K(1))={r1:.7f} (<1), zr={zr:.2f}")
    print(f"  * Lean-Ready Pure-Int 5x+1 Certs (0 floats): K=2 (g=1/4, 5 st, wl=100000, w16={c5_k2[5]}, ws={c5_k2[6]}, sl={c5_k2[7][2]:,d}, u={c5_k2[7][4]}) | K=3 (25 st, g=7/25 sl={c5_k3_7_25[7][2]:,d}; g=29/100 sl={c5_k3_29_100[7][2]:,d})")

    # =========================================================================
    # [HU2] ROUTE-C [1,000,003..1,060,001] CROSSING 2^20 -> 3,180,000 CASES / 530,000 MOD!
    # =========================================================================
    print("\n[HU2] ROUTE-C [1,000,003..1,060,001] CROSSING 2^20=1,048,576 (30,000 MOD = 180,000 CASES -> 3,180,000 CASES / 530,000 MOD!)")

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

    assert non1 == [] and ones == [((1 << 20) - 1, 1, 1), ((1 << 20) - 1, 1, 2), ((1 << 20) - 1, 1, 3), ((1 << 20) + 1, -1, 1), ((1 << 20) + 1, -1, 2), ((1 << 20) + 1, -1, 3)]
    print("  * Route-C [1,000,003..1,060,001] (30,000 mod = 180,000 cases -> [3..1,060,001] = 3,180,000 CASES / 530,000 MOD!): 0/180,000 non-{1} & 6/180,000 {1} ONLY (1,048,575+ & 1,048,577-)!")
    print(f"    - 3-Stage SCALE70 closure: {le60_all}/30,000 ({100.0*le60_all/N_rc:.2f}%) <= SCALE60, {only65:,d}/30,000 ({100.0*only65/N_rc:.2f}%) at SCALE65, {over65_all}/30,000 ({100.0*over65_all/N_rc:.2f}%) at SCALE70, 0/30,000 > SCALE70!")
    print(f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} primes + {N_rc-new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}")

    # =========================================================================
    # [HU3] FIRST d=+124 WITNESS (S_845) & SECOND-MILLENNIUM DR [1,001..1,049] (<= 250)
    # =========================================================================
    print("\n[HU3] FIRST d=+124 WITNESS (S_845) & SECOND-MILLENNIUM DR [1,001..1,049] (<= 250)")

    min_o = [0]; oo = 0
    for t in range(1, 900):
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
            assert sorted({r % 128 for r in S8 if ((r + 124) % M) in bm}) == [31, 95, 127]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w14 = (ctypes.c_uint64 * 14)()
    lib.beam_hunt_inc(895, 300, 124, 0.0, 31, 815, ctypes.byref(kc), ctypes.byref(oc), w14, ctypes.byref(dpc))
    r1_124 = sum(int(w14[i]) << (64 * i) for i in range(14))
    assert (kc.value, oc.value) == (845, 534) and min_o[845] == 534 and r1_124 < (1 << 845) and r1_124 % 128 == 31

    o124_0, v124_0, dc124_0, t124_0 = verify_pair_exact(r1_124, r1_124 + 124, 845)
    o124_a, v124_a, dc124_a, _ = verify_pair_exact((1 << 870) + r1_124, (1 << 870) + r1_124 + 124, 845)
    assert o124_0 == o124_a == 534 and dc124_0 == dc124_a == 124 * (3 ** 534)

    ladder31 = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228),
        (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330), (52, 348, 363), (56, 374, 387), (60, 400, 421), (64, 425, 443),
        (68, 450, 468), (72, 480, 497), (76, 500, 523), (80, 530, 550), (84, 550, 574), (88, 575, 600), (92, 600, 633), (96, 630, 659),
        (100, 650, 699), (104, 680, 731), (108, 700, 741), (112, 725, 761), (116, 760, 786), (120, 790, 820), (124, 815, 845),
    ]
    mx_d = sum(d for d, _, _ in ladder31) / 31; my_d = sum(k for _, _, k in ladder31) / 31
    slp_d = sum((d - mx_d) * (k - my_d) for d, _, k in ladder31) / sum((d - mx_d) ** 2 for d, _, _ in ladder31)
    int_d = my_d - slp_d * mx_d

    print("  * S_8 Lock-In for d=+124 (invariant K=8..16): ONLY 3/128 classes {31,95,127} mod 128 ({31,63} mod 64)!")
    print(f"  * First Explicit d=+124 Witness (O(K) Beam w=300, 31 mod 128, K=815 delta={dpc.value:.5f}): r1={r1_124:,d} (<2^845, mod128=31), r2=r1+124!")
    print(f"    - Exact S_845 merge (o=534 == MIN_O[845], c1-c2=124*3^534) verified at off=0 (val={v124_0:,d}) & off=2^870 (val={v124_a:,d}), tails={t124_0}!")
    print(f"  * 4Z 31-Point Ladder K_min(d)/d (d=4..124): [(124, 845, {845/124:.4f})] | 31-pt OLS ~ {slp_d:.4f}*d + {int_d:.4f}!")

    def c_pass(a, xs_all, targets, sgn, tables):
        if len(xs_all) == 0 or not targets: return []
        B_MAC, _, tab_s, tab_tv, tab_coef, tab_add, t1_s, t1_tv, t1_coef, t1_add, max_stp = tables
        k_arr = np.ascontiguousarray([t[0] for t in targets], dtype=np.int32)
        K_arr = np.ascontiguousarray([t[1] for t in targets], dtype=np.int32)
        B_arr = np.ascontiguousarray([t[2] for t in targets], dtype=np.uint64)
        xs_c = np.ascontiguousarray(xs_all, dtype=np.uint64)
        out_x, out_k = np.empty(1024, dtype=np.uint64), np.empty(1024, dtype=np.int32)
        nh_c = lib.dr_scan_c(a, sgn, xs_c.ctypes.data, len(xs_c), k_arr.ctypes.data, K_arr.ctypes.data, B_arr.ctypes.data, len(targets),
                             B_MAC, max_stp, tab_s.ctypes.data, tab_tv.ctypes.data, tab_coef.ctypes.data, tab_add.ctypes.data,
                             t1_s.ctypes.data, t1_tv.ctypes.data, t1_coef.ctypes.data, t1_add.ctypes.data, out_x.ctypes.data, out_k.ctypes.data, 1024)
        assert nh_c <= 1024
        hits = []
        for idx in range(nh_c):
            x0, k = int(out_x[idx]), int(out_k[idx]); cur, seen = x0, []
            for _ in range(k):
                seen.append(cur); y = a * cur + sgn; cur = y >> ((y & -y).bit_length() - 1)
            if cur == x0 and len(set(seen)) == k and x0 == min(seen): hits.append((k, tuple(seen)))
        return hits

    def check_dr_c(a_val, k_lim, B_MAC, max_stp, K_SIEVE):
        pa = 1; rp, rm = [], []
        for k in range(1, k_lim + 1):
            pa *= a_val; k0 = pa.bit_length(); p20, p21 = 1 << k0, 1 << (k0 - 1)
            r0_f = math.exp(k0 * log2_f / k); b0 = 1
            if r0_f <= a_val + 1.001:
                b0 = max(1, int(1.0 / (r0_f - a_val)))
                if r0_f - a_val < 1e-4 or abs(k * math.log(a_val + 1.0 / b0) - k0 * log2_f) < 1e-6 or abs(k * math.log(a_val + 1.0 / max(1, b0 - 1)) - k0 * log2_f) < 1e-6:
                    r0 = (Decimal(k0) * ln2 / Decimal(k)).exp(); b0 = max(1, int(Decimal(1) / (r0 - a_val)) - 1)
                    while (a_val * b0 + 1) ** k >= p20 * (b0 ** k): b0 += 1
                else:
                    if b0 == 1 and k * math.log(a_val + 1.0) >= k0 * log2_f: b0 = 2
                    elif k * math.log(a_val + 1.0 / b0) >= k0 * log2_f: b0 += 1
            rp.append((k, k0, b0))
            r1_f = math.exp((k0 - 1) * log2_f / k); b1 = 1
            if r1_f >= a_val - 1.001:
                b1 = max(1, int(1.0 / (a_val - r1_f)))
                if a_val - r1_f < 1e-4 or abs(k * math.log(a_val - 1.0 / b1) - (k0 - 1) * log2_f) < 1e-6 or abs(k * math.log(a_val - 1.0 / max(1, b1 - 1)) - (k0 - 1) * log2_f) < 1e-6:
                    r1 = (Decimal(k0 - 1) * ln2 / Decimal(k)).exp(); b1 = max(1, int(Decimal(1) / (a_val - r1)) - 1)
                    while b1 == 1 or (a_val * b1 - 1) ** k <= p21 * (b1 ** k):
                        if b1 == 1 and (a_val - 1) ** k > p21: break
                        b1 += 1
                else:
                    if b1 == 1 and k * math.log(a_val - 1.0) <= (k0 - 1) * log2_f: b1 = 2
                    elif k * math.log(a_val - 1.0 / b1) <= (k0 - 1) * log2_f: b1 += 1
            rm.append((k, k0 - 1, b1))

        res = {}; M_S = 1 << K_SIEVE
        for sgn, tbl, lbl in ((+1, rp, f"{a_val}x+1"), (-1, rm, f"{a_val}x-1")):
            pk = max(tbl, key=lambda t: t[2]); bmax = pk[2]; cycs = []
            if bmax > 1:
                assert pk[1] + 256 < 254 * 64
                tab = build_ax_tables(a_val, sgn, B_MAC, max_stp)
                mod_ok = np.zeros(a_val, dtype=bool)
                for e in range(a_val): mod_ok[(sgn * pow(2, e, a_val)) % a_val] = True
                hi_low = min(bmax, M_S)
                xs_low = np.arange(1, hi_low, 2, dtype=np.uint64)
                xs_low = xs_low[mod_ok[xs_low % np.uint64(a_val)]]
                cycs.extend(c_pass(a_val, xs_low, tbl, sgn, tab))
                if bmax > M_S:
                    sd = build_ax_sieve(a_val, sgn, K_SIEVE)
                    qs = np.arange(1, (bmax - 1) // M_S + 1, dtype=np.uint64) * np.uint64(M_S)
                    xs_hi = (qs[:, None] + sd[K_SIEVE][None, :]).ravel()
                    mask = (xs_hi < bmax) & mod_ok[xs_hi % np.uint64(a_val)]
                    cycs.extend(c_pass(a_val, xs_hi[mask], [t for t in tbl if t[2] > M_S], sgn, tab))
            res[lbl] = (bmax, pk[0], pk[1], cycs)
        return res

    dr_max_p, dr_max_m = (0, ""), (0, "")
    for a_val in range(1001, 1050, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        if dr[lp][0] > dr_max_p[0]: dr_max_p = (dr[lp][0], f"{lp}(k={dr[lp][1]},K={dr[lp][2]})")
        if dr[lm][0] > dr_max_m[0]: dr_max_m = (dr[lm][0], f"{lm}(k={dr[lm][1]},K={dr[lm][2]})")
        print(f"  * DR ({a_val}x+-1 <=250): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; {lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY")
    print(f"  * DR [1,001..1,049] (<= 250) Summary: 50/50 signs EMPTY (closing [21..1,049] = 1,030 signs!), max+={dr_max_p}, max-={dr_max_m}")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT HU ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
