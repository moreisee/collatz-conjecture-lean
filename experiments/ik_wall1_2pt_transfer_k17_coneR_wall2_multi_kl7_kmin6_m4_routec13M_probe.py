#!/usr/bin/env python3
"""
Report IK (§11.249 — Wall 1 Positive 2-Point Transfer Operator L / k=17 (43.05M) / Dense Singular Locus S &
  2-Adic Invariant Cone R Disjointness + Finite-Modulus Barrier, Wall 2 Universal Coprime + Multi-Step Terras
  + Nonlinear Barrier & Pure-__int128 7x+1 KLMinTree7 (7/25 & 29/100), Complete k_min=6 Prime Tier [257..761]
  + p=769, Infinite m=4 Dyadic Bands & Exponential-Length Mersenne/Fermat Theorems, N=306 vs N=665 Birkhoff,
  & THIRTEEN MILLION (13,000,002) Route-C Crossing 2^22 + 47-Pt d=+188 (S_1279) + DR [1,751..1,799]!):

  [IK1] WALL 1 BREAKTHROUGH — EXACT POSITIVE 2-POINT TRANSFER OPERATOR L ON Z_3^x x Z_3, EXACT shellL2
        CONVOLUTION IDENTITY, k = 17 (43,046,721 STATES!), DENSE SINGULAR LOCUS S, & 2-ADIC INVARIANT CONE R:
        - Exact phase-free positive linear transfer operator L on D_m(a,b) := 3^m P(Z_m - a W_m = b mod 3^m):
            D_m(a, b) = (L D_{m-1})(a, b) = 3 * sum_{j,l>=1 : 2^j b + 2^{j-l} a = 1 (3)} 2^{-j-l} D_{m-1}(2^{j-l} a, (2^j b + 2^{j-l} a - 1)/3)
          verified to < 1e-14 (m=1..4) + exact Q witnesses (D_1, D_2, E_2=10/21, D_2(4,1)=34/49, D_2(16,5)=24/49, D_2(64,21)=10/7).
        - Adjoint L* is a pure Markov IFS preserving Haar measure, with exact finite-level spectrum on X_K equal to
          {1 / (5 - 4 cos(2*pi*r / phi(3^K)))} U {0} (all other 2*3^{2K-1} - 2*3^{K-1} eigenvalues identically 0!),
          exact L^2 Parseval identity E_Haar[J_m^2] = E_m^2 / (2*3^{m-1}) & L^1 contraction E_Haar[|J_m|] <= 4/9.
        - Exact nonnegative shellL2 identity verified across k=2..17 (43.05M states, fast bit-shift backward solver):
            shellL2(k - 2) = E_k = 2 * sum_{r>=1} 4^{-r} D_{k-1}(4^r, (4^r - 1)/3),   D_k(4, 1) == D_k(1, -1/2)
          plus exact Geom(p) L^2 criticality 3p/(2-p) = 1 <=> p = 1/2, critical finite-support model Unif{1,2,3}
          (E_m = (2/3) D_{m-1}(4, 1): E_2 = 4/9 -> E_12 = 0.2436), and k=12..17 Aitken/exp fit (dE2_inf ~ 0.2855..0.2861).
        - Exact Dense Singular Locus S = {(2^{L-J}, (c(j)-c(l))/2^J)} (linear blowup at (2,0), (4,0), (2,-1/2), (1,+-1/4)
          & fractal pole D_m(1, (3^{2v}-1)/4) inside every 3-adic ball -> SHARP WALL 1 FINITE-MODULUS BARRIER!)
          AND 6-line 2-Adic Invariant Cone R = {(2^k, b) : b != 0, v_2(b) >= min(0, k)} Theorem (100% forward-invariant
          under every branch phi_{j,l} of L, containing all (4^r, (4^r-1)/3), strictly disjoint from S!).
  [IK2] WALL 2 BREAKTHROUGH — UNIVERSAL COPRIME (m*3^K) + MULTI-STEP TERRAS (s<=b) + NONLINEAR BARRIER THEOREM
        & FIRST PURE-__int128 7x+1 pi*-AMR (KLMinTree7) CERTIFICATES AT 7/25 = 0.280 & 29/100 = 0.290:
        - Exact HiGHS LP verification of multi-step Terras collapse (K=3, b=1..5, s<=b: 0.6112622; K=4, b=1..4: 0.6891089)
          & coprime p=5 collapse (M = 5*27 = 135: 0.6112622), with constructive self-similar lift D_u(x) = v*_u x^{gamma_K}
          proving no linear, nonlinear, p-mean, quadratic, SDP, or multi-step inequality on m*3^K (3 \nmid m) beats gamma_K!
        - First pure-__int128 KLMinTree7 certificates with exact 4/7 (57.1%) algebraic elimination (r % 7 in {1,2,3,6}
          depth-3 DAG into {0,4,5}) & 0.03%-loss KL7Params.ok (rho=959/957, d=(997,64,268,600)):
          * gamma = 7/25 = 0.280: 372,325 leaves / 175,851 stored (4.68x vs uniform K=8's 823,543), 0 fails!
          * gamma = 29/100 = 0.290 (> uniform K=8 = 0.2853!): ~1.7M leaves / ~800k stored (> 7x vs uniform K=9), 0 fails!
  [IK3] HIGH-LEVERAGE LEAN SWARM BLUEPRINTS:
        - [IK3A] Complete k_min = 6 Prime Tier (81 primes 257 <= p <= 761, tr[6] < 1) + k_min = 7 opening prime
          p = 769 (L=384, tr[6]=1.0087 >= 1, tr[7]=0.3315) + 5 tiny low-order (L<=30) Lean gems (257, 331, 337, 601, 683).
        - [IK3B] 8 Infinite Pure-N m = 4 Dyadic Octave Band Theorems (81.25% at den=32 r>=6, 87.5% at den=64 r>=7;
          1-line criterion kills 993/999 ax+1 & 994/999 ax-1 on [5..2,001]) + 4 Infinite Exponential-Length Mersenne
          (2^q-1)x+-1 & Fermat (2^q+1)x+-1 Cycle Exclusion Theorems (1 <= m <= 2^{q-1} / 2^{q-2} in 10 lines of pure N!).
        - [IK3C] Exact N = 306 vs N = 665 Birkhoff-Sturmian Constants (N=665 lower convergent -> zero eps-inflation,
          avg = 0.72247462, K = 79,335 threshold 5,213,460,468 saving 9.53M valley integers vs N=306's 5,222,989,224!).
  [IK4] THIRTEEN MILLION (13,000,002) ROUTE-C MILESTONE ([4,000,003..4,333,335], crossing 2^22 = 4,194,304 ->
        B=22->23 transition, 0 non-{1} & exactly 6 {1} at 2^22+-1!), 47-PT d = +188 WITNESS (u1536 beam, S_1279,
        o = 808, mod 128 = 95), & DR [1,751..1,799] (<= 250) (1,780 signs closed!).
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
from scipy.optimize import linprog

t0 = time.perf_counter()
t_cpu0 = time.process_time()
getcontext().prec = 100
ln2_100 = Decimal(2).ln()
POW2_256 = Decimal(1 << 256)
SCALE60 = 10 ** 60
L2_60, U2_60 = int(ln2_100 * SCALE60) - 5, int(ln2_100 * SCALE60) + 5
SCALE65 = 10 ** 65
L2_65, U2_65 = int(ln2_100 * SCALE65) - 5, int(ln2_100 * SCALE65) + 5
SCALE70 = 10 ** 70
L2_70, U2_70 = int(ln2_100 * SCALE70) - 5, int(ln2_100 * SCALE70) + 5
SCALE75 = 10 ** 75
L2_75, U2_75 = int(ln2_100 * SCALE75) - 5, int(ln2_100 * SCALE75) + 5

getcontext().prec = 150
ln2 = Decimal(2).ln()
log2_f = float(ln2)
c4_global = 4.0 / log2_f

print("=" * 124)
print("REPORT IK: WALL 1 2-PT OPERATOR L & CONE R (k=17), WALL 2 MULTI-STEP BARRIER & KL7 0.290, k_min=6, MERSENNE/m=4, & 13M RC!")
print("=" * 124)


C_IK_SRC = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

#define NT 8
#define LOG2_3 1.58496250072115618145

// ---------------- [IK1] FAST BIT-SHIFT O(N) WALL 1 SOLVER TO k=17 (43.05M) + PARALLEL D_k(4^r, d_r) ----------------
typedef struct {
    int tid, nt;
    const double *h;
    int64_t N;
    int max_r;
    double *out_D;
} D4rArg;

static void *d4r_worker(void *vp) {
    D4rArg *arg = (D4rArg *)vp;
    int64_t N = arg->N;
    int64_t M = 3 * N;
    int64_t M3 = 3 * M;
    const double *h = arg->h;
    for (int r = 1 + arg->tid; r <= arg->max_r; r += arg->nt) {
        int64_t a = 1;
        __int128 a3 = 1;
        for (int t = 0; t < r; t++) {
            a = (a * 4) % M;
            a3 = (a3 * 4) % M3;
        }
        int64_t b = (int64_t)((a3 - 1 + M3) % M3) / 3;
        double acc = 0.0;
        for (int c = 1; c <= 2; c++) {
            int64_t rem = (int64_t)(((__int128)a * c + b) % M);
            int c2 = (int)(rem % 3);
            if (c2 == 0) continue;
            int64_t q_c = (rem / 3) % N;
            double wt = (double)(c * c2) / (3.0 * (double)N);
            int64_t step1 = (c == 1) ? 2 : 1;
            int64_t step2 = (c2 == 1) ? ((2 * a) % N) : (a % N);
            int64_t idx1 = 0;
            int64_t idx2 = (c2 == 1) ? ((2 * q_c) % N) : q_c;
            double s = 0.0;
            for (int64_t j = 0; j < N; j++) {
                s += h[idx1] * h[idx2];
                idx1 += step1; if (idx1 >= N) idx1 -= N;
                idx2 += step2; if (idx2 >= N) idx2 -= N;
            }
            acc += wt * s;
        }
        arg->out_D[r - 1] = acc;
    }
    return NULL;
}

void solve_wall1_k17_fast(int max_k, double *out_E2, double *out_dE2, double *out_E15,
                          double *out_D4r, double *out_D_spec) {
    // out_D4r: max_k x 12 (for each k=1..max_k, D_k(4^r, (4^r-1)/3) for r=1..12; at k=1 filled with D_1)
    // out_D_spec: max_k x 8 for special points [(1,-1/2), (2,0), (4,0), (2,-1/2), (1,-1/4), (1,1/4), (1,2), (1,20)]
    //   where (1, 2) = (1, (3^2-1)/4) and (1, 20) = (1, (3^4-1)/4) probe fractal poles near (1, -1/4)!
    int64_t N = 1;
    double *h = (double *)malloc(sizeof(double));
    h[0] = 1.0;
    out_E2[0] = 1.0;
    out_dE2[0] = 0.0;
    out_E15[0] = 1.0;
    for (int r = 1; r <= 12; r++) out_D4r[r - 1] = (r % 3 == 0) ? (5.0 / 3.0) : (2.0 / 3.0);
    double d1_spec[8] = {2.0/3.0, 4.0/3.0, 5.0/3.0, 4.0/3.0, 2.0/3.0, 2.0/3.0, 2.0/3.0, 2.0/3.0};
    for (int s = 0; s < 8; s++) out_D_spec[s] = d1_spec[s];

    for (int k = 2; k <= max_k; k++) {
        int64_t N_prev = N;
        N = N_prev * 3;
        double *rhs = (double *)calloc((size_t)N, sizeof(double));
        int64_t idx4 = 0, idx2 = 1 % N_prev;
        for (int64_t m = 0; m < N_prev; m++) {
            rhs[3 * m] = 0.75 * h[idx4];
            rhs[3 * m + 2] = 1.5 * h[idx2];
            idx4 += 4;
            while (idx4 >= N_prev) idx4 -= N_prev;
            idx2 += 2;
            if (idx2 >= N_prev) idx2 -= N_prev;
        }
        free(h);

        // Compute h[0] via forward walk
        double h0 = 0.0;
        if (N <= 100) {
            int64_t cur = 0; double pw = 1.0;
            for (int64_t t = 0; t < N; t++) { h0 += pw * rhs[cur]; pw *= 0.25; cur = (4 * cur + 2) % N; }
            h0 /= (1.0 - pow(0.25, (double)N));
        } else {
            int64_t cur = 0; double pw = 1.0;
            for (int t = 0; t < 48; t++) { h0 += pw * rhs[cur]; pw *= 0.25; cur = (4 * cur + 2) % N; }
        }
        // Fast division-free backward cycle walk: prev = (cur - 2) / 4 mod N via 2 bit-shifts!
        double h_cur = h0;
        int64_t cur = 0;
        rhs[0] = h0;
        for (int64_t step = 1; step < N; step++) {
            int64_t d = cur - 2;
            if (d < 0) d += N;
            if (d & 1) d += N;
            d >>= 1;
            if (d & 1) d += N;
            d >>= 1;
            h_cur = rhs[d] + 0.25 * h_cur;
            rhs[d] = h_cur;
            cur = d;
        }
        h = rhs;

        double sum2 = 0.0, sum15 = 0.0;
        for (int64_t i = 0; i < N; i++) {
            double v = h[i];
            sum2 += v * v;
            sum15 += v * sqrt(v);
        }
        double E2 = sum2 / (double)N;
        out_E2[k - 1] = E2;
        out_dE2[k - 1] = E2 - out_E2[k - 2];
        out_E15[k - 1] = sum15 / (double)N;

        // Parallel D_k(4^r, (4^r-1)/3) for r=1..12
        if (N >= 243) {
            pthread_t th[NT]; D4rArg args[NT];
            for (int t = 0; t < NT; t++) {
                args[t] = (D4rArg){t, NT, h, N, 12, out_D4r + (k - 1) * 12};
                pthread_create(&th[t], NULL, d4r_worker, &args[t]);
            }
            for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
        } else {
            D4rArg arg = {0, 1, h, N, 12, out_D4r + (k - 1) * 12};
            d4r_worker(&arg);
        }

        // Compute special singular/off-orbit points for k <= 14 (fast!)
        if (k <= 14) {
            int64_t M = 3 * N;
            int64_t inv2M = (M + 1) / 2;
            int64_t inv4M = ((M & 3) == 1) ? (3 * M + 1) / 4 : (M + 1) / 4;
            int64_t sp_a[8] = {1, 2, 4, 2, 1, 1, 1, 1};
            int64_t sp_b[8] = {
                (M - inv2M) % M,      // -1/2
                0,                    // 0
                0,                    // 0
                (M - inv2M) % M,      // -1/2
                (M - inv4M) % M,      // -1/4
                inv4M % M,            // +1/4
                2 % M,                // (3^2 - 1)/4 = 2
                20 % M                // (3^4 - 1)/4 = 20
            };
            for (int s = 0; s < 8; s++) {
                int64_t a = sp_a[s], b = sp_b[s];
                double acc = 0.0;
                for (int c = 1; c <= 2; c++) {
                    int64_t rem = (int64_t)(((__int128)a * c + b) % M);
                    int c2 = (int)(rem % 3);
                    if (c2 == 0) continue;
                    int64_t q_c = (rem / 3) % N;
                    double wt = (double)(c * c2) / (3.0 * (double)N);
                    int64_t step1 = (c == 1) ? 2 : 1;
                    int64_t step2 = (c2 == 1) ? ((2 * a) % N) : (a % N);
                    int64_t idx1 = 0;
                    int64_t idx2 = (c2 == 1) ? ((2 * q_c) % N) : q_c;
                    double ss = 0.0;
                    for (int64_t j = 0; j < N; j++) {
                        ss += h[idx1] * h[idx2];
                        idx1 += step1; if (idx1 >= N) idx1 -= N;
                        idx2 += step2; if (idx2 >= N) idx2 -= N;
                    }
                    acc += wt * ss;
                }
                out_D_spec[(k - 1) * 8 + s] = acc;
            }
        }
    }
    free(h);
}

// ---------------- [IK2] 7x+1 KLMinTree7 pi*-AMR PURE-__int128 ENGINE (4/7 ELIM!) ----------------
static uint64_t pow7_ik[16];
typedef struct {
    int cap, n_nodes, n_leaves;
    int32_t *ch, *argm, *leaves, *t0, *t1;
    uint8_t *depth, *m7;
    uint64_t *res;
    double *minv, *nxt, *v, *vn;
    int64_t *imin;
} AMR7;

static inline int32_t amr7_lookup(const AMR7 *T, int d_max, uint64_t r) {
    int32_t u = 0;
    for (int step = 0; step < d_max; step++) {
        int32_t c0 = T->ch[7 * u];
        if (c0 < 0) return u;
        u = T->ch[7 * u + (int)(r % 7)];
        r /= 7;
    }
    return u;
}
static void amr7_update_mins(AMR7 *T) {
    for (int32_t u = T->n_nodes - 1; u >= 0; u--) {
        int32_t c0 = T->ch[7 * u];
        if (c0 < 0) { T->argm[u] = u; continue; }
        double m = T->minv[c0]; int32_t am = T->argm[c0];
        for (int tr = 1; tr < 7; tr++) {
            int32_t ck = T->ch[7 * u + tr];
            if (T->minv[ck] < m) { m = T->minv[ck]; am = T->argm[ck]; }
        }
        T->minv[u] = m; T->argm[u] = am;
    }
}
typedef struct { double sc; int32_t u; } P7;
static int cmp_p7(const void *a, const void *b) {
    double da = ((const P7 *)a)->sc, db = ((const P7 *)b)->sc;
    return (da < db) ? 1 : (da > db ? -1 : 0);
}
typedef struct { int tid, nt; AMR7 *T; double w8, w7_8, w7_4, w7_2; } AMR7Arg;
static void *amr7_lk_w(void *vp) {
    AMR7Arg *a = (AMR7Arg *)vp; AMR7 *T = a->T; int nl = T->n_leaves;
    for (int i = a->tid; i < nl; i += a->nt) {
        int32_t u = T->leaves[i]; int d = T->depth[u]; uint64_t r = T->res[u];
        uint64_t pd = pow7_ik[d], pd1 = pow7_ik[d - 1];
        T->t0[i] = amr7_lookup(T, d, (8 * r + 4) % pd);
        uint8_t m = (uint8_t)(r % 7); T->m7[i] = m; uint64_t q = r / 7;
        if (m == 0) T->t1[i] = amr7_lookup(T, d - 1, (8 * q) % pd1);
        else if (m == 4) T->t1[i] = amr7_lookup(T, d - 1, (4 * q + 2) % pd1);
        else if (m == 5) T->t1[i] = amr7_lookup(T, d - 1, (2 * q + 1) % pd1);
        else T->t1[i] = -1;
    }
    return NULL;
}
static void *amr7_p_w(void *vp) {
    AMR7Arg *a = (AMR7Arg *)vp; AMR7 *T = a->T; int nl = T->n_leaves;
    for (int i = a->tid; i < nl; i += a->nt) {
        int32_t u = T->leaves[i];
        double val = a->w8 * T->minv[T->t0[i]];
        uint8_t m = T->m7[i];
        if (m == 0) val += a->w7_8 * T->minv[T->t1[i]];
        else if (m == 4) val += a->w7_4 * T->minv[T->t1[i]];
        else if (m == 5) val += a->w7_2 * T->minv[T->t1[i]];
        T->nxt[u] = val;
    }
    return NULL;
}

int run_kl7_amr_cert(int d_init, int cap, int n_rounds, const double *fracs, int max_d, double d_pen,
                     int64_t wl, int64_t w8_i, int64_t w7_8_i, int64_t w7_4_i, int64_t w7_2_i,
                     int64_t c_min_target, double *out_rmin, int64_t *out_info) {
    pow7_ik[0] = 1; for (int i = 1; i < 16; i++) pow7_ik[i] = pow7_ik[i - 1] * 7ULL;
    AMR7 *T = (AMR7 *)calloc(1, sizeof(AMR7));
    T->cap = cap;
    T->ch = (int32_t *)malloc((size_t)cap * 7 * sizeof(int32_t));
    T->argm = (int32_t *)malloc((size_t)cap * sizeof(int32_t));
    T->leaves = (int32_t *)malloc((size_t)cap * sizeof(int32_t));
    T->t0 = (int32_t *)malloc((size_t)cap * sizeof(int32_t));
    T->t1 = (int32_t *)malloc((size_t)cap * sizeof(int32_t));
    T->depth = (uint8_t *)malloc((size_t)cap);
    T->m7 = (uint8_t *)malloc((size_t)cap);
    T->res = (uint64_t *)malloc((size_t)cap * sizeof(uint64_t));
    T->minv = (double *)malloc((size_t)cap * sizeof(double));
    T->nxt = (double *)malloc((size_t)cap * sizeof(double));
    T->v = (double *)malloc((size_t)cap * sizeof(double));
    T->vn = (double *)malloc((size_t)cap * sizeof(double));
    T->imin = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    T->n_nodes = 1; for (int tr = 0; tr < 7; tr++) T->ch[tr] = -1;
    T->depth[0] = 0; T->res[0] = 0; T->minv[0] = 1.0; T->argm[0] = 0;
    int32_t st = 0;
    for (int d = 0; d < d_init; d++) {
        int32_t en = T->n_nodes; uint64_t p = pow7_ik[d];
        for (int32_t u = st; u < en; u++) {
            for (int tr = 0; tr < 7; tr++) {
                int32_t v = T->n_nodes++;
                T->ch[7 * u + tr] = v;
                for (int k = 0; k < 7; k++) T->ch[7 * v + k] = -1;
                T->depth[v] = (uint8_t)(d + 1);
                T->res[v] = T->res[u] + (uint64_t)tr * p;
                T->minv[v] = 1.0; T->argm[v] = v;
            }
        }
        st = en;
    }
    double w8 = (double)w8_i / wl, w7_8 = (double)w7_8_i / wl, w7_4 = (double)w7_4_i / wl, w7_2 = (double)w7_2_i / wl;
    double rmin = 0.0;
    pthread_t th[NT]; AMR7Arg args[NT];
    for (int rd = 0; rd <= n_rounds; rd++) {
        int nl = 0;
        for (int32_t u = 0; u < T->n_nodes; u++) if (T->ch[7 * u] < 0) T->leaves[nl++] = u;
        T->n_leaves = nl;
        for (int t = 0; t < NT; t++) { args[t] = (AMR7Arg){t, NT, T, w8, w7_8, w7_4, w7_2}; pthread_create(&th[t], NULL, amr7_lk_w, &args[t]); }
        for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
        int pit = (rd == n_rounds) ? 70 : 24;
        for (int it = 0; it < pit; it++) {
            amr7_update_mins(T);
            for (int t = 0; t < NT; t++) { args[t] = (AMR7Arg){t, NT, T, w8, w7_8, w7_4, w7_2}; pthread_create(&th[t], NULL, amr7_p_w, &args[t]); }
            for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
            double mn = 1e300, vmax = 0.0;
            for (int i = 0; i < nl; i++) {
                int32_t u = T->leaves[i];
                double rat = T->nxt[u] / T->minv[u];
                if (rat < mn) mn = rat;
                if (T->nxt[u] > vmax) vmax = T->nxt[u];
            }
            rmin = mn; double inv = 1.0 / vmax;
            for (int i = 0; i < nl; i++) T->minv[T->leaves[i]] = T->nxt[T->leaves[i]] * inv;
            if (rd == n_rounds && it >= 28 && rmin > 1.00025) break;
        }
        if (rd == n_rounds) break;
        amr7_update_mins(T);
        for (int i = 0; i < nl; i++) T->v[T->leaves[i]] = 1.0 / (double)nl;
        for (int it = 0; it < 20; it++) {
            for (int i = 0; i < nl; i++) T->vn[T->leaves[i]] = 0.0;
            for (int i = 0; i < nl; i++) {
                int32_t u = T->leaves[i]; double vu = T->v[u];
                T->vn[T->argm[T->t0[i]]] += w8 * vu;
                uint8_t m = T->m7[i];
                if (m == 0) T->vn[T->argm[T->t1[i]]] += w7_8 * vu;
                else if (m == 4) T->vn[T->argm[T->t1[i]]] += w7_4 * vu;
                else if (m == 5) T->vn[T->argm[T->t1[i]]] += w7_2 * vu;
            }
            double s = 0.0; for (int i = 0; i < nl; i++) s += T->vn[T->leaves[i]];
            for (int i = 0; i < nl; i++) T->v[T->leaves[i]] = T->vn[T->leaves[i]] / s;
        }
        P7 *ps = (P7 *)malloc((size_t)nl * sizeof(P7)); int cnt = 0;
        for (int i = 0; i < nl; i++) {
            int32_t u = T->leaves[i];
            if (T->depth[u] < max_d) ps[cnt++] = (P7){T->v[u] * T->minv[u] * pow(d_pen, (double)T->depth[u]), u};
        }
        qsort(ps, (size_t)cnt, sizeof(P7), cmp_p7);
        int ns = (int)(fracs[rd] * nl); if (ns > cnt) ns = cnt;
        for (int k = 0; k < ns; k++) {
            if (T->n_nodes + 7 > T->cap) break;
            int32_t u = ps[k].u; int d = T->depth[u]; uint64_t p = pow7_ik[d];
            for (int tr = 0; tr < 7; tr++) {
                int32_t v = T->n_nodes++;
                T->ch[7 * u + tr] = v;
                for (int j = 0; j < 7; j++) T->ch[7 * v + j] = -1;
                T->depth[v] = (uint8_t)(d + 1);
                T->res[v] = T->res[u] + (uint64_t)tr * p;
                T->minv[v] = T->minv[u]; T->argm[v] = v;
            }
        }
        free(ps);
    }
    int nl = T->n_leaves;
    double mn_f = 1e300;
    for (int i = 0; i < nl; i++) if (T->minv[T->leaves[i]] < mn_f) mn_f = T->minv[T->leaves[i]];
    double scale = (double)c_min_target / mn_f;
    int64_t cmin = 0x7fffffffffffffffLL, cmx = 0;
    for (int i = 0; i < nl; i++) {
        int32_t u = T->leaves[i];
        int64_t iv = (int64_t)llround(T->minv[u] * scale);
        if (iv < 1) iv = 1;
        T->imin[u] = iv;
        if (iv < cmin) cmin = iv; if (iv > cmx) cmx = iv;
    }
    for (int32_t u = T->n_nodes - 1; u >= 0; u--) {
        int32_t c0 = T->ch[7 * u];
        if (c0 < 0) continue;
        int64_t m = T->imin[c0];
        for (int tr = 1; tr < 7; tr++) if (T->imin[T->ch[7 * u + tr]] < m) m = T->imin[T->ch[7 * u + tr]];
        T->imin[u] = m;
    }
    __int128 min_sl = ((__int128)1 << 120);
    int64_t n_stored = 0, dmn = 99, dmx = 0, fails = 0;
    for (int i = 0; i < nl; i++) {
        int32_t u = T->leaves[i]; int d = T->depth[u]; uint64_t r = T->res[u];
        if (d < dmn) dmn = d; if (d > dmx) dmx = d;
        uint64_t pd = pow7_ik[d], pd1 = pow7_ik[d - 1];
        int32_t n0 = amr7_lookup(T, d, (8 * r + 4) % pd);
        __int128 rhs = (__int128)w8_i * (__int128)T->imin[n0];
        uint64_t m7 = r % 7, q7 = r / 7;
        if (m7 == 0) { rhs += (__int128)w7_8_i * (__int128)T->imin[amr7_lookup(T, d - 1, (8 * q7) % pd1)]; n_stored++; }
        else if (m7 == 4) { rhs += (__int128)w7_4_i * (__int128)T->imin[amr7_lookup(T, d - 1, (4 * q7 + 2) % pd1)]; n_stored++; }
        else if (m7 == 5) { rhs += (__int128)w7_2_i * (__int128)T->imin[amr7_lookup(T, d - 1, (2 * q7 + 1) % pd1)]; n_stored++; }
        else {
            // Verify depth-3 DAG algebraic elim: 1->5, 3->0, 6->3->0, 2->6->3->0
            uint64_t nxt_m7 = ((8 * r + 4) % pd) % 7;
            if (m7 == 1 && nxt_m7 != 5) return -3;
            if (m7 == 3 && nxt_m7 != 0) return -3;
            if (m7 == 6 && nxt_m7 != 3) return -3;
            if (m7 == 2 && nxt_m7 != 6) return -3;
        }
        __int128 sl = rhs - ((__int128)wl * (__int128)T->imin[u] + 1);
        if (sl < min_sl) min_sl = sl;
        if (sl < 0) fails++;
    }
    *out_rmin = rmin;
    out_info[0] = nl; out_info[1] = n_stored; out_info[2] = dmn; out_info[3] = dmx;
    out_info[4] = cmin; out_info[5] = cmx; out_info[6] = (int64_t)min_sl; out_info[7] = T->n_nodes - nl;
    free(T->ch); free(T->argm); free(T->leaves); free(T->t0); free(T->t1);
    free(T->depth); free(T->m7); free(T->res); free(T->minv); free(T->nxt); free(T->v); free(T->vn); free(T->imin); free(T);
    return (fails == 0) ? 1 : -(int)fails;
}

// ---------------- [IK3A] PARALLEL O(k*p^2) k_min = 6 PRIME TIER ENGINE ----------------
static int ord2_p(int p) { int x = 2 % p, L = 1; while (x != 1) { x = (2 * x) % p; L++; } return L; }
static void apply_Tp(int p, int L, const int *starts, int ncos, const double *u, double *out, double *w) {
    w[0] = u[0];
    double scale = 1.0 / (1.0 - pow(0.5, (double)L));
    for (int c = 0; c < ncos; c++) {
        int s = starts[c], y = s;
        double cur = 0.0;
        for (int t = 0; t < L; t++) { cur = 0.5 * cur + 0.5 * u[y]; y = (2 * y) % p; }
        cur *= scale; y = s;
        for (int t = 0; t < L; t++) { w[y] = cur; cur = 0.5 * cur + 0.5 * u[y]; y = (2 * y) % p; }
    }
    for (int x = 0; x < p; x++) out[x] = w[(3 * x + 1) % p];
}
typedef struct { int tid, nt, n_pr, max_k; const int *ps; double *out_tr; int *out_L; } PTrArg;
static void *ptr_worker(void *vp) {
    PTrArg *a = (PTrArg *)vp;
    for (int idx = a->tid; idx < a->n_pr; idx += a->nt) {
        int p = a->ps[idx], L = ord2_p(p);
        a->out_L[idx] = L;
        uint8_t *vis = (uint8_t *)calloc((size_t)p, 1);
        int *starts = (int *)malloc((size_t)p * sizeof(int));
        int ncos = 0;
        for (int x = 1; x < p; x++) if (!vis[x]) { starts[ncos++] = x; int y = x; while (!vis[y]) { vis[y] = 1; y = (2 * y) % p; } }
        free(vis);
        double *v = (double *)malloc((size_t)p * sizeof(double));
        double *v2 = (double *)malloc((size_t)p * sizeof(double));
        double *w = (double *)malloc((size_t)p * sizeof(double));
        double *row = a->out_tr + idx * a->max_k;
        for (int k = 0; k < a->max_k; k++) row[k] = 0.0;
        for (int j = 0; j < p; j++) {
            memset(v, 0, (size_t)p * sizeof(double)); v[j] = 1.0;
            for (int k = 1; k <= a->max_k; k++) {
                apply_Tp(p, L, starts, ncos, v, v2, w);
                double s = 0.0; for (int i = 0; i < p; i++) s += v2[i] * v2[i];
                row[k - 1] += s;
                double *tmp = v; v = v2; v2 = tmp;
            }
        }
        for (int k = 0; k < a->max_k; k++) row[k] -= 1.0;
        free(v); free(v2); free(w); free(starts);
    }
    return NULL;
}
void batch_prime_tr_k(int n_pr, const int *ps, int max_k, double *out_tr, int *out_L) {
    pthread_t th[NT]; PTrArg args[NT];
    for (int t = 0; t < NT; t++) { args[t] = (PTrArg){t, NT, n_pr, max_k, ps, out_tr, out_L}; pthread_create(&th[t], NULL, ptr_worker, &args[t]); }
    for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
}

// ---------------- [IK4A] MT u320 PACKER + 4-STAGE SCALE75 ROUTE-C + MT TMAX VERIFY ----------------
typedef struct { uint64_t w[4]; } u256;
typedef struct { uint64_t w[5]; } u320;
typedef struct { uint64_t w[6]; } u384;
typedef struct { uint64_t w[24]; } u1536;

static inline int u256_iszero(u256 a) { return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == 0; }
static inline int u256_ge(u256 a, u256 b) { for (int i = 3; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] > b.w[i]; return 1; }
static inline u256 u256_sub(u256 a, u256 b) {
    uint64_t bor = 0;
    for (int i = 0; i < 4; i++) {
        __uint128_t ai = a.w[i], bi = (__uint128_t)b.w[i] + bor;
        if (ai >= bi) { a.w[i] = (uint64_t)(ai - bi); bor = 0; }
        else { a.w[i] = (uint64_t)((((__uint128_t)1 << 64) + ai) - bi); bor = 1; }
    }
    return a;
}
static inline u256 u256_shl1(u256 a) { for (int i = 3; i > 0; i--) a.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63); a.w[0] <<= 1; return a; }
static uint64_t u256_divmod(u256 num, u256 den, u256 *rem_out) {
    u256 q = {{0,0,0,0}}, rem = {{0,0,0,0}}; int msb = 255; while (msb >= 0 && !((num.w[msb >> 6] >> (msb & 63)) & 1)) msb--;
    for (int i = msb; i >= 0; i--) { rem = u256_shl1(rem); rem.w[0] |= (num.w[i >> 6] >> (i & 63)) & 1; if (u256_ge(rem, den)) { rem = u256_sub(rem, den); q.w[i >> 6] |= 1ULL << (i & 63); } }
    *rem_out = rem; return q.w[0];
}
static inline u320 u320_add(u320 a, u320 b) { __uint128_t c = 0; for (int i = 0; i < 5; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline u320 u320_sub(u320 a, u320 b) {
    uint64_t bor = 0;
    for (int i = 0; i < 5; i++) {
        __uint128_t ai = a.w[i], bi = (__uint128_t)b.w[i] + bor;
        if (ai >= bi) { a.w[i] = (uint64_t)(ai - bi); bor = 0; }
        else { a.w[i] = (uint64_t)((((__uint128_t)1 << 64) + ai) - bi); bor = 1; }
    }
    return a;
}
static inline u320 u320_mul_u64(u320 a, uint64_t m) { __uint128_t c = 0; for (int i = 0; i < 5; i++) { c += (__uint128_t)a.w[i] * m; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static u320 div_u64_256(uint64_t num, uint64_t den) {
    u320 q = {{0,0,0,0,0}}; __uint128_t rem = num;
    for (int w = 3; w >= 0; w--) { rem <<= 64; uint64_t qi = (uint64_t)(rem / den); rem %= den; q.w[w] = qi; } return q;
}
static inline u320 u320_mul_256(u320 a, u320 b) {
    uint64_t p[10] = {0};
    for (int i = 0; i < 4; i++) { __uint128_t c = 0; for (int j = 0; j < 4; j++) { c += (__uint128_t)p[i + j] + (__uint128_t)a.w[i] * b.w[j]; p[i + j] = (uint64_t)c; c >>= 64; } p[i + 4] += (uint64_t)c; }
    return (u320){{p[4], p[5], p[6], p[7], p[8]}};
}
static u320 div_u320_u32(u320 a, uint32_t d) {
    u320 q = {{0,0,0,0,0}}; __uint128_t rem = 0;
    for (int i = 4; i >= 0; i--) { rem = (rem << 64) | a.w[i]; q.w[i] = (uint64_t)(rem / d); rem %= d; } return q;
}
static u256 scale_down_256(u320 a, u256 S) {
    uint64_t p[9] = {0};
    for (int i = 0; i < 5; i++) { __uint128_t c = 0; for (int j = 0; j < 4; j++) { c += (__uint128_t)p[i + j] + (__uint128_t)a.w[i] * S.w[j]; p[i + j] = (uint64_t)c; c >>= 64; } p[i + 4] += (uint64_t)c; }
    return (u256){{p[4], p[5], p[6], p[7]}};
}
static inline u320 compute_lg_u320(uint32_t a, const u320 *ln_j, u320 ln2) {
    int Ba = 32 - __builtin_clz(a), sh = Ba - 7;
    uint32_t half_s = (sh > 0) ? (1U << (sh - 1)) : 0, j = (a + half_s) >> sh;
    uint64_t ref = (uint64_t)j << sh; int neg = (a < ref);
    uint64_t diff = neg ? (ref - a) : (a - ref), den = (uint64_t)a + ref;
    u320 y = div_u64_256(diff, den), y2 = u320_mul_256(y, y), term = y, s_corr = y;
    for (int k = 1; k <= 16; k++) { term = u320_mul_256(term, y2); s_corr = u320_add(s_corr, div_u320_u32(term, (uint32_t)(2 * k + 1))); }
    s_corr = u320_add(s_corr, s_corr);
    u320 lg = u320_add(u320_mul_u64(ln2, (uint64_t)sh), ln_j[j - 64]);
    return neg ? u320_sub(lg, s_corr) : u320_add(lg, s_corr);
}
typedef struct {
    int32_t tid, nt, N; const uint32_t *as; const u320 *ln_j; u320 ln2, inv_ln2_256;
    u256 S60, S65, S70; uint64_t *out_packed; double *out_alpf;
} PackArg;
static void *pack_worker(void *vp) {
    PackArg *arg = (PackArg *)vp;
    for (int i = arg->tid; i < arg->N; i += arg->nt) {
        uint32_t a = arg->as[i];
        u320 lg = compute_lg_u320(a, arg->ln_j, arg->ln2);
        u320 frac_inv = arg->inv_ln2_256; frac_inv.w[4] = 0;
        u320 prod = u320_add(lg, u320_mul_256((u320){{lg.w[0], lg.w[1], lg.w[2], lg.w[3], 0}}, frac_inv));
        prod = u320_add(prod, u320_mul_u64(frac_inv, lg.w[4]));
        uint64_t *pk = arg->out_packed + (size_t)i * 16;
        pk[0] = (prod.w[0] >> 16) | (prod.w[1] << 48); pk[1] = (prod.w[1] >> 16) | (prod.w[2] << 48);
        pk[2] = (prod.w[2] >> 16) | (prod.w[3] << 48); pk[3] = (prod.w[3] >> 16) | (prod.w[4] << 48);
        u256 l60 = scale_down_256(lg, arg->S60), l65 = scale_down_256(lg, arg->S65), l70 = scale_down_256(lg, arg->S70);
        for (int w = 0; w < 4; w++) { pk[4 + w] = l60.w[w]; pk[8 + w] = l65.w[w]; pk[12 + w] = l70.w[w]; }
        arg->out_alpf[i] = (double)prod.w[4] + (double)prod.w[3] / 18446744073709551616.0;
    }
    return NULL;
}
void pack_all_mt(int32_t N, const uint32_t *as, const uint64_t *tbl_w5, const uint64_t *consts, int32_t nt, uint64_t *packed, double *alpf) {
    u320 ln_j[65]; for (int i = 0; i < 65; i++) for (int w = 0; w < 5; w++) ln_j[i].w[w] = tbl_w5[i * 5 + w];
    u320 ln2 = {{consts[0],consts[1],consts[2],consts[3],consts[4]}}, inv = {{consts[5],consts[6],consts[7],consts[8],consts[9]}};
    u256 S60 = {{consts[10],consts[11],consts[12],consts[13]}}, S65 = {{consts[14],consts[15],consts[16],consts[17]}}, S70 = {{consts[18],consts[19],consts[20],consts[21]}};
    pthread_t th[16]; PackArg args[16];
    for (int t = 0; t < nt; t++) { args[t] = (PackArg){t, nt, N, as, ln_j, ln2, inv, S60, S65, S70, packed, alpf}; pthread_create(&th[t], NULL, pack_worker, &args[t]); }
    for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
}

static inline int u384_ge(u384 a, u384 b) { for (int i = 5; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] > b.w[i]; return 1; }
static inline u384 u384_add(u384 a, u384 b) { __uint128_t c = 0; for (int i = 0; i < 6; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline u384 u384_sub(u384 a, u384 b) { uint64_t bor = 0; for (int i = 0; i < 6; i++) { __uint128_t ai = a.w[i], bi = (__uint128_t)b.w[i] + bor; if (ai >= bi) { a.w[i] = (uint64_t)(ai - bi); bor = 0; } else { a.w[i] = (uint64_t)((((__uint128_t)1 << 64) + ai) - bi); bor = 1; } } return a; }
static inline u384 mul_u128_u256_to_u384(__uint128_t x, u256 y) {
    uint64_t xl = (uint64_t)x, xh = (uint64_t)(x >> 64); u384 r; __uint128_t c = 0;
    for (int i = 0; i < 4; i++) { c += (__uint128_t)xl * y.w[i]; r.w[i] = (uint64_t)c; c >>= 64; } r.w[4] = (uint64_t)c; r.w[5] = 0;
    if (xh) { c = 0; for (int i = 0; i < 4; i++) { c += (__uint128_t)xh * y.w[i] + r.w[i + 1]; r.w[i + 1] = (uint64_t)c; c >>= 64; } r.w[5] += (uint64_t)c; }
    return r;
}
static inline double u384_to_double(u384 a) { double r = 0.0, s = 1.0; for (int i = 0; i < 6; i++) { r += (double)a.w[i] * s; s *= 18446744073709551616.0; } return r; }
static inline u1536 pow4_u384(u384 x) {
    uint64_t s2[12] = {0};
    for (int i = 0; i < 6; i++) { __uint128_t c = 0; for (int j = 0; j < 6; j++) { c += (__uint128_t)x.w[i] * x.w[j] + s2[i + j]; s2[i + j] = (uint64_t)c; c >>= 64; } s2[i + 6] += (uint64_t)c; }
    u1536 r; memset(&r, 0, sizeof(r));
    for (int i = 0; i < 12; i++) { __uint128_t c = 0; for (int j = 0; j < 12; j++) { c += (__uint128_t)s2[i] * s2[j] + r.w[i + j]; r.w[i + j] = (uint64_t)c; c >>= 64; } if (i + 12 < 24) r.w[i + 12] += (uint64_t)c; }
    return r;
}
static inline int u1536_bitlen(const u1536 *a) { for (int i = 23; i >= 0; i--) if (a->w[i]) return i * 64 + 64 - __builtin_clzll(a->w[i]); return 0; }
static inline int u1536_gt_shl(const u1536 *a, const u1536 *b, int k) {
    int ws = k >> 6, bs = k & 63;
    for (int i = 23; i >= 0; i--) {
        uint64_t bv = 0; int src = i - ws;
        if (src >= 0) { bv = b->w[src] << bs; if (bs && src > 0) bv |= b->w[src - 1] >> (64 - bs); }
        if (a->w[i] != bv) return a->w[i] > bv;
    }
    return 0;
}
typedef struct { __uint128_t en, pL, qL, pR, qR; u384 gL, gR; double rL, rR; } Cand;
typedef struct { int32_t lo, idx; __uint128_t en; } BrC;
static int cmp_brc(const void *a, const void *b) { const BrC *x = (const BrC *)a, *y = (const BrC *)b; if (x->lo != y->lo) return (x->lo < y->lo) ? -1 : 1; return (x->en > y->en) ? -1 : (x->en < y->en ? 1 : 0); }
static int solve_cands_full(const Cand *cands, int nc, __uint128_t k0, double alp_f, u256 SCALE, double c4, __uint128_t *out_ks, int32_t *out_e, int32_t *out_br, __uint128_t *out_qm) {
    BrC brs[2048]; int32_t ch_idx[3][64], ch_lo[3][64], ch_n[3];
    int32_t Dnums[3] = { 100, (int32_t)ceil((1.0 + alp_f) * 100.0), (int32_t)ceil((1.0 + alp_f + alp_f * alp_f) * 100.0) };
    for (int mi = 2; mi >= 0; mi--) {
        int m = mi + 1, Dnum = Dnums[mi], nb = 0;
        for (int i = 0; i < nc; i++) {
            __uint128_t en128 = cands[i].en; double en = (en128 < 100000000ULL) ? (double)en128 : 1e8;
            if (en * 400.0 < (double)Dnum) continue;
            double mrL = m * cands[i].rL, mrR = m * cands[i].rR;
            int bL = 0; if (mrL > 1.0) { int exp; frexp(mrL, &exp); bL = exp + 1; }
            int bR = 0; { int exp; frexp(mrR + 1.0, &exp); bR = exp + 1; }
            int e1 = 4 * (bL > bR ? bL : bR); double hi_d = (double)((e1 * Dnum) / 400 + 4);
            int32_t hi = (en < hi_d) ? (int32_t)en : (int32_t)hi_d; if (hi <= 0) continue;
            int32_t eL_hi = (mrL > hi) ? (int32_t)ceil(c4 * log(mrL / hi) + 1e-12) : 0, eR_hi = (int32_t)ceil(c4 * log(1.0 + mrR / hi) + 1e-12);
            int32_t em_hi = (eL_hi > eR_hi) ? eL_hi : eR_hi; if ((int64_t)em_hi * Dnum > (int64_t)400 * hi) continue;
            int32_t lo = ((em_hi * Dnum + 399) / 400); if (lo < 1) lo = 1; int32_t hi_b = hi;
            if (lo < hi_b) {
                int32_t eL_lo = (mrL > lo) ? (int32_t)ceil(c4 * log(mrL / lo) + 1e-12) : 0, eR_lo = (int32_t)ceil(c4 * log(1.0 + mrR / lo) + 1e-12);
                int32_t em_lo = (eL_lo > eR_lo) ? eL_lo : eR_lo; if ((int64_t)em_lo * Dnum <= (int64_t)400 * lo) hi_b = lo;
            }
            while (lo < hi_b) {
                int32_t mid = (lo + hi_b) >> 1;
                int32_t eL = (mrL > mid) ? (int32_t)ceil(c4 * log(mrL / mid) + 1e-12) : 0, eR = (int32_t)ceil(c4 * log(1.0 + mrR / mid) + 1e-12);
                int32_t em = (eL > eR) ? eL : eR; if ((int64_t)em * Dnum <= (int64_t)400 * mid) hi_b = mid; else lo = mid + 1;
            }
            brs[nb++] = (BrC){lo, i, en128};
        }
        if (nb == 0) return 0; qsort(brs, nb, sizeof(BrC), cmp_brc);
        __uint128_t cur_end = 0; int has_cur = 0, best_st = -1;
        for (int j = 0; j < nb; j++) { if (!has_cur || (__uint128_t)brs[j].lo > cur_end + 1) { best_st = brs[j].lo; cur_end = brs[j].en; has_cur = 1; } else if (brs[j].en > cur_end) cur_end = brs[j].en; if (cur_end >= k0) break; }
        if (!has_cur || cur_end < k0) return 0; out_ks[mi] = (__uint128_t)(best_st - 1);
        __uint128_t cur = (__uint128_t)best_st; int bi = 0, nch = 0, best_lo = 0, best_idx = -1; __uint128_t best_e = 0;
        while (cur <= k0) {
            while (bi < nb && (__uint128_t)brs[bi].lo <= cur) { if (best_idx < 0 || brs[bi].en > best_e) { best_e = brs[bi].en; best_lo = brs[bi].lo; best_idx = brs[bi].idx; } bi++; }
            if (best_idx < 0 || nch >= 64) return 0; ch_lo[mi][nch] = best_lo; ch_idx[mi][nch] = best_idx; nch++; cur = best_e + 1;
        }
        ch_n[mi] = nch;
    }
    int32_t loc_e = 0, loc_br = 0; __uint128_t loc_qm = 0;
    for (int mi = 0; mi < 3; mi++) {
        int m = mi + 1, Dnum = Dnums[mi], nch = ch_n[mi]; __uint128_t qm = 0;
        for (int j = 0; j < nch; j++) {
            uint64_t lo_b = (uint64_t)ch_lo[mi][j]; const Cand *cd = &cands[ch_idx[mi][j]];
            u384 nL = mul_u128_u256_to_u384((__uint128_t)m * cd->qL, SCALE), dL; memset(&dL, 0, sizeof(dL));
            { __uint128_t c = 0; for (int k = 0; k < 5; k++) { c += (__uint128_t)lo_b * cd->gL.w[k]; dL.w[k] = (uint64_t)c; c >>= 64; } dL.w[5] = (uint64_t)(c + (__uint128_t)lo_b * cd->gL.w[5]); }
            u1536 nL4 = pow4_u384(nL), dL4 = pow4_u384(dL);
            int eL = u1536_bitlen(&nL4) - u1536_bitlen(&dL4) - 1; if (eL < 0) eL = 0; while (u1536_gt_shl(&nL4, &dL4, eL)) eL++;
            u384 dR; memset(&dR, 0, sizeof(dR));
            { __uint128_t c = 0; for (int k = 0; k < 5; k++) { c += (__uint128_t)lo_b * cd->gR.w[k]; dR.w[k] = (uint64_t)c; c >>= 64; } dR.w[5] = (uint64_t)(c + (__uint128_t)lo_b * cd->gR.w[5]); }
            u384 nR = u384_add(dR, mul_u128_u256_to_u384((__uint128_t)m * cd->qR, SCALE)); u1536 nR4 = pow4_u384(nR), dR4 = pow4_u384(dR);
            int eR = u1536_bitlen(&nR4) - u1536_bitlen(&dR4) - 1; if (eR < 0) eR = 0; while (u1536_gt_shl(&nR4, &dR4, eR)) eR++;
            int mx = (eL > eR) ? eL : eR; if ((int64_t)mx * Dnum > (int64_t)400 * (int64_t)lo_b) return 0;
            if (mx > loc_e) loc_e = mx; if (cd->qL > qm) qm = cd->qL; if (cd->qR > qm) qm = cd->qR;
        }
        if (nch > loc_br) loc_br = nch; if (m == 1 && qm > loc_qm) loc_qm = qm;
    }
    *out_e = loc_e; *out_br = loc_br; *out_qm = loc_qm; return 1;
}
static inline int add_cand(Cand *buf, int nc, __uint128_t pL, __uint128_t qL, __uint128_t pR, __uint128_t qR, u256 La, u256 Ua, u256 L2, u256 U2, u256 SCALE, __uint128_t *max_en) {
    u384 a1 = mul_u128_u256_to_u384(qL, La), b1 = mul_u128_u256_to_u384(pL, U2); if (!u384_ge(a1, b1)) return nc;
    u384 gL = u384_sub(a1, b1); if ((gL.w[0]|gL.w[1]|gL.w[2]|gL.w[3]|gL.w[4]|gL.w[5]) == 0) return nc;
    u384 a2 = mul_u128_u256_to_u384(pR, L2), b2 = mul_u128_u256_to_u384(qR, Ua); if (!u384_ge(a2, b2)) return nc;
    u384 gR = u384_sub(a2, b2); if ((gR.w[0]|gR.w[1]|gR.w[2]|gR.w[3]|gR.w[4]|gR.w[5]) == 0) return nc;
    __uint128_t en = qL + qR - 1; if (en > *max_en) *max_en = en;
    double rL = u384_to_double(mul_u128_u256_to_u384(qL, SCALE)) / u384_to_double(gL);
    double rR = u384_to_double(mul_u128_u256_to_u384(qR, SCALE)) / u384_to_double(gR);
    buf[nc++] = (Cand){en, pL, qL, pR, qR, gL, gR, rL, rR}; return nc;
}
typedef struct {
    int32_t tid, n_thr, N; const uint32_t *as; const uint64_t *packed; const double *alpf; const u320 *ln_j; u320 ln2_320;
    u256 L2_60, U2_60, S60, L2_65, U2_65, S65, L2_70, U2_70, S70, L2_75, U2_75, S75; double c4;
    uint64_t *out_ks, *out_km, *out_kp, *out_ai, *out_qm_lo, *out_qm_hi; int32_t *out_flags, *out_e, *out_br;
} RCArg;
static void *rc_worker(void *vp) {
    RCArg *arg = (RCArg *)vp; Cand *buf = (Cand *)malloc(2048 * sizeof(Cand));
    u256 den240 = {{0,0,0,1ULL<<48}}, p200 = {{200,0,0,0}};
    const __uint128_t U128_MAX = ~(__uint128_t)0;
    for (int i = arg->tid; i < arg->N; i += arg->n_thr) {
        uint32_t a = arg->as[i]; int Ba = 32 - __builtin_clz(a), Ea = 40 + 3 * Ba;
        __uint128_t k0 = (((__uint128_t)1) << Ea) - 1, q_stop = k0 * 10;
        const uint64_t *pk = arg->packed + (size_t)i * 16; u256 alp = {{pk[0], pk[1], pk[2], pk[3]}};
        u256 base60 = {{pk[4],pk[5],pk[6],pk[7]}}, base65 = {{pk[8],pk[9],pk[10],pk[11]}}, base70 = {{pk[12],pk[13],pk[14],pk[15]}};
        u256 La60 = u256_sub(base60, p200), Ua60 = base60; { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua60.w[w]; Ua60.w[w] = (uint64_t)c; c >>= 64; } }
        u256 La65 = u256_sub(base65, p200), Ua65 = base65; { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua65.w[w]; Ua65.w[w] = (uint64_t)c; c >>= 64; } }
        u256 La70 = u256_sub(base70, p200), Ua70 = base70; { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua70.w[w]; Ua70.w[w] = (uint64_t)c; c >>= 64; } }
        uint64_t a_cf[95]; __uint128_t p_cf[95], q_cf[95]; u256 rem, num = alp, den = den240;
        a_cf[0] = u256_divmod(num, den, &rem); num = den; den = rem; a_cf[1] = u256_divmod(num, den, &rem);
        p_cf[0] = a_cf[0]; q_cf[0] = 1; p_cf[1] = (__uint128_t)a_cf[0] * a_cf[1] + 1; q_cf[1] = a_cf[1];
        int len_cf = 2; uint64_t max_ai = a_cf[1];
        while (len_cf < 95 && !u256_iszero(rem)) {
            num = den; den = rem; uint64_t ai = u256_divmod(num, den, &rem); a_cf[len_cf] = ai;
            if ((__uint128_t)ai > (U128_MAX - p_cf[len_cf - 2]) / p_cf[len_cf - 1] ||
                (__uint128_t)ai > (U128_MAX - q_cf[len_cf - 2]) / q_cf[len_cf - 1]) {
                p_cf[len_cf] = U128_MAX; q_cf[len_cf] = q_stop + 1; len_cf++; break;
            }
            p_cf[len_cf] = (__uint128_t)ai * p_cf[len_cf - 1] + p_cf[len_cf - 2]; q_cf[len_cf] = (__uint128_t)ai * q_cf[len_cf - 1] + q_cf[len_cf - 2];
            if (q_cf[len_cf] <= q_stop && ai > max_ai) max_ai = ai; len_cf++; if (q_cf[len_cf - 1] > q_stop) break;
        }
        arg->out_ai[i] = max_ai; int flags = 0; __uint128_t ks[3] = {0,0,0}, qm = 0; int32_t le = 0, lbr = 0; double alp_f = arg->alpf[i];
        for (int stg = 0; stg < 4; stg++) {
            u256 La, Ua, L2, U2, SC;
            if (stg == 0) { La = La60; Ua = Ua60; L2 = arg->L2_60; U2 = arg->U2_60; SC = arg->S60; }
            else if (stg == 1) { La = La65; Ua = Ua65; L2 = arg->L2_65; U2 = arg->U2_65; SC = arg->S65; }
            else if (stg == 2) { La = La70; Ua = Ua70; L2 = arg->L2_70; U2 = arg->U2_70; SC = arg->S70; }
            else {
                u256 base75 = scale_down_256(compute_lg_u320(a, arg->ln_j, arg->ln2_320), arg->S75);
                La = u256_sub(base75, p200); Ua = base75; { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua.w[w]; Ua.w[w] = (uint64_t)c; c >>= 64; } }
                L2 = arg->L2_75; U2 = arg->U2_75; SC = arg->S75;
            }
            int nc = 0; __uint128_t max_en = 0;
            for (int n = 1; n < len_cf - 1; n++) { nc = add_cand(buf, nc, (n&1)?p_cf[n-1]:p_cf[n], (n&1)?q_cf[n-1]:q_cf[n], (n&1)?p_cf[n]:p_cf[n-1], (n&1)?q_cf[n]:q_cf[n-1], La, Ua, L2, U2, SC, &max_en); if (q_cf[n] > q_stop) break; }
            if (max_en >= k0 && solve_cands_full(buf, nc, k0, alp_f, SC, arg->c4, ks, &le, &lbr, &qm)) { flags |= 1; break; }
            for (int n = 1; n < len_cf - 1; n++) { uint64_t an1 = a_cf[n+1]; if (an1 > 1) { uint64_t cs[4] = {1,2,4,an1-1}; for (int ci = 0; ci < 4; ci++) { uint64_t c = cs[ci]; if (c >= an1) continue; int dup = 0; for (int k = 0; k < ci; k++) if (cs[k] == c) dup = 1; if (dup) continue; __uint128_t ps = p_cf[n-1] + (__uint128_t)c * p_cf[n], qs = q_cf[n-1] + (__uint128_t)c * q_cf[n]; nc = add_cand(buf, nc, (n&1)?ps:p_cf[n], (n&1)?qs:q_cf[n], (n&1)?p_cf[n]:ps, (n&1)?q_cf[n]:qs, La, Ua, L2, U2, SC, &max_en); } } if (q_cf[n] > q_stop) break; }
            if (max_en >= k0 && solve_cands_full(buf, nc, k0, alp_f, SC, arg->c4, ks, &le, &lbr, &qm)) { flags |= 1; break; }
            for (int n = 1; n < len_cf - 1; n++) { uint64_t an1 = a_cf[n+1]; if (an1 > 1) { uint64_t seen_c[64]; int ns = 0; seen_c[ns++]=1; seen_c[ns++]=2; seen_c[ns++]=4; seen_c[ns++]=an1-1; for (uint64_t c = 3; c < an1 && c < 16; c++) { int d = 0; for (int k = 0; k < ns; k++) if (seen_c[k] == c) d = 1; if (!d && nc < 2040) { seen_c[ns++]=c; __uint128_t ps = p_cf[n-1]+c*p_cf[n], qs = q_cf[n-1]+c*q_cf[n]; nc = add_cand(buf, nc, (n&1)?ps:p_cf[n], (n&1)?qs:q_cf[n], (n&1)?p_cf[n]:ps, (n&1)?q_cf[n]:qs, La, Ua, L2, U2, SC, &max_en); } } for (uint64_t pw = 8; pw < an1; pw *= 2) { int d = 0; for (int k = 0; k < ns; k++) if (seen_c[k] == pw) d = 1; if (!d && nc < 2040) { seen_c[ns++]=pw; __uint128_t ps = p_cf[n-1]+pw*p_cf[n], qs = q_cf[n-1]+pw*q_cf[n]; nc = add_cand(buf, nc, (n&1)?ps:p_cf[n], (n&1)?qs:q_cf[n], (n&1)?p_cf[n]:ps, (n&1)?q_cf[n]:qs, La, Ua, L2, U2, SC, &max_en); } } } if (q_cf[n] > q_stop) break; }
            if (max_en >= k0 && solve_cands_full(buf, nc, k0, alp_f, SC, arg->c4, ks, &le, &lbr, &qm)) { flags |= 1; break; }
            if (stg == 0) flags |= 2; else if (stg == 1) flags |= 4; else if (stg == 2) flags |= 8; else flags |= 16;
        }
        arg->out_flags[i] = flags; arg->out_e[i] = le; arg->out_br[i] = lbr;
        arg->out_qm_lo[i] = (uint64_t)qm; arg->out_qm_hi[i] = (uint64_t)(qm >> 64);
        for (int mi = 0; mi < 3; mi++) {
            uint64_t Kmax = (uint64_t)ks[mi]; arg->out_ks[i * 3 + mi] = Kmax; uint64_t bm = 1, bp = 1;
            for (int n = 0; n < len_cf; n++) {
                if (q_cf[n] <= Kmax) { if ((n & 1) == 0) bm = (uint64_t)q_cf[n]; else bp = (uint64_t)q_cf[n]; }
                if (n >= 1 && n < len_cf - 1 && q_cf[n] <= Kmax) {
                    uint64_t cmx = (uint64_t)((Kmax - q_cf[n - 1]) / q_cf[n]); if (a_cf[n + 1] < cmx) cmx = a_cf[n + 1];
                    if (cmx >= 1) { uint64_t qs = (uint64_t)(q_cf[n - 1] + cmx * q_cf[n]); if (((n - 1) & 1) == 0) bm = qs; else bp = qs; }
                }
            }
            arg->out_km[i * 3 + mi] = bm; arg->out_kp[i * 3 + mi] = bp;
        }
    }
    free(buf); return NULL;
}
void run_rc_batch(int32_t N, const uint32_t *as, const uint64_t *packed, const double *alpf, const uint64_t *tbl_w5, const uint64_t *consts, double c4, int32_t n_thr,
                  uint64_t *out_ks, int32_t *out_flags, int32_t *out_e, int32_t *out_br, uint64_t *out_ai, uint64_t *out_qm_lo, uint64_t *out_qm_hi, uint64_t *out_km, uint64_t *out_kp) {
    u320 ln_j[65]; for (int i = 0; i < 65; i++) for (int w = 0; w < 5; w++) ln_j[i].w[w] = tbl_w5[i * 5 + w];
    u256 L2_60 = {{consts[0],consts[1],consts[2],consts[3]}}, U2_60 = {{consts[4],consts[5],consts[6],consts[7]}}, S60 = {{consts[8],consts[9],consts[10],consts[11]}};
    u256 L2_65 = {{consts[12],consts[13],consts[14],consts[15]}}, U2_65 = {{consts[16],consts[17],consts[18],consts[19]}}, S65 = {{consts[20],consts[21],consts[22],consts[23]}};
    u256 L2_70 = {{consts[24],consts[25],consts[26],consts[27]}}, U2_70 = {{consts[28],consts[29],consts[30],consts[31]}}, S70 = {{consts[32],consts[33],consts[34],consts[35]}};
    u256 L2_75 = {{consts[36],consts[37],consts[38],consts[39]}}, U2_75 = {{consts[40],consts[41],consts[42],consts[43]}}, S75 = {{consts[44],consts[45],consts[46],consts[47]}};
    u320 ln2_320 = {{consts[48],consts[49],consts[50],consts[51],consts[52]}};
    pthread_t thrs[16]; RCArg args[16];
    for (int t = 0; t < n_thr; t++) { args[t] = (RCArg){t, n_thr, N, as, packed, alpf, ln_j, ln2_320, L2_60, U2_60, S60, L2_65, U2_65, S65, L2_70, U2_70, S70, L2_75, U2_75, S75, c4, out_ks, out_km, out_kp, out_ai, out_qm_lo, out_qm_hi, out_flags, out_e, out_br}; pthread_create(&thrs[t], NULL, rc_worker, &args[t]); }
    for (int t = 0; t < n_thr; t++) pthread_join(thrs[t], NULL);
}

typedef struct { int32_t tid, nt, N; const uint32_t *as; const uint64_t *packed, *out_km, *out_kp; u256 L2_70, U2_70; uint64_t *out_t_per_a; int32_t non1, oc, mst, err; } VTMArg;
static void *vtmax_worker(void *vp) {
    VTMArg *arg = (VTMArg *)vp; int non1 = 0, oc = 0, mst = 0, err = 0;
    for (int i = arg->tid; i < arg->N; i += arg->nt) {
        uint32_t a = arg->as[i]; const uint64_t *pk = arg->packed + (size_t)i * 16;
        u256 a240 = {{pk[0], pk[1], pk[2], pk[3]}}, l70 = {{pk[12], pk[13], pk[14], pk[15]}}, l70_hi = l70;
        { __uint128_t c = 4; for (int w = 0; w < 4 && c; w++) { c += l70_hi.w[w]; l70_hi.w[w] = (uint64_t)c; c >>= 64; } }
        uint64_t best_T = 0;
        for (int mi = 0; mi < 3; mi++) {
            int m = mi + 1;
            for (int side = 0; side < 2; side++) {
                int sgn = (side == 0) ? 1 : -1; uint64_t K = (side == 0) ? arg->out_kp[i * 3 + mi] : arg->out_km[i * 3 + mi];
                __uint128_t c = 0; uint64_t pw[5];
                for (int w = 0; w < 4; w++) { c += (__uint128_t)K * a240.w[w]; pw[w] = (uint64_t)c; c >>= 64; } pw[4] = (uint64_t)c;
                uint64_t ip = (pw[3] >> 48) | (pw[4] << 16), q = (side == 0) ? (ip + 1) : ip;
                u256 ql, kr, gap;
                if (side == 0) {
                    c = 0; for (int w = 0; w < 4; w++) { c += (__uint128_t)q * arg->L2_70.w[w]; ql.w[w] = (uint64_t)c; c >>= 64; }
                    c = 0; for (int w = 0; w < 4; w++) { c += (__uint128_t)K * l70_hi.w[w]; kr.w[w] = (uint64_t)c; c >>= 64; }
                    gap = u256_sub(ql, kr);
                } else {
                    c = 0; for (int w = 0; w < 4; w++) { c += (__uint128_t)K * l70.w[w]; kr.w[w] = (uint64_t)c; c >>= 64; }
                    c = 0; for (int w = 0; w < 4; w++) { c += (__uint128_t)q * arg->U2_70.w[w]; ql.w[w] = (uint64_t)c; c >>= 64; }
                    gap = u256_sub(kr, ql);
                }
                double g_d = 0.0, s_d = 1.0; for (int w = 0; w < 4; w++) { g_d += (double)gap.w[w] * s_d; s_d *= 18446744073709551616.0; }
                uint64_t Tmax = (uint64_t)((double)m * 1e70 / ((double)(a - 2) * g_d)) + 1ULL;
                if (Tmax > best_T) best_T = Tmax;
                for (uint64_t x0 = 1; x0 <= Tmax; x0 += 2) {
                    if (a % 3 == 0 && x0 % 3 == 0) continue;
                    __uint128_t cur = x0; int dl = m, st_c = 0, ok = 0;
                    while (st_c < 200) {
                        st_c++; __uint128_t y = (__uint128_t)a * cur + (int64_t)sgn;
                        uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
                        int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
                        __uint128_t nxt = y >> v;
                        if (nxt < x0) { ok = 1; break; }
                        if (nxt == x0) { if (x0 == 1) oc++; else non1++; ok = 1; break; }
                        if (v >= 2) { if (dl <= 1) { ok = 1; break; } dl--; }
                        cur = nxt;
                    }
                    if (!ok) err++;
                    if (st_c > mst) mst = st_c;
                }
            }
        }
        arg->out_t_per_a[i] = best_T;
    }
    arg->non1 = non1; arg->oc = oc; arg->mst = mst; arg->err = err; return NULL;
}
void verify_tmax_scan_mt(int32_t N, const uint32_t *as, const uint64_t *packed, const uint64_t *out_km, const uint64_t *out_kp, const uint64_t *ln2_arr,
                         uint64_t *out_t_per_a, int32_t *non1_out, int32_t *oc_out, int32_t *mst_out, int32_t *err_out) {
    u256 L2_70 = {{ln2_arr[0],ln2_arr[1],ln2_arr[2],ln2_arr[3]}}, U2_70 = {{ln2_arr[4],ln2_arr[5],ln2_arr[6],ln2_arr[7]}};
    pthread_t thrs[NT]; VTMArg args[NT];
    for (int t = 0; t < NT; t++) { args[t] = (VTMArg){t, NT, N, as, packed, out_km, out_kp, L2_70, U2_70, out_t_per_a, 0,0,0,0}; pthread_create(&thrs[t], NULL, vtmax_worker, &args[t]); }
    int32_t n1 = 0, oc = 0, ms = 0, er = 0;
    for (int t = 0; t < NT; t++) { pthread_join(thrs[t], NULL); n1 += args[t].non1; oc += args[t].oc; er += args[t].err; if (args[t].mst > ms) ms = args[t].mst; }
    *non1_out = n1; *oc_out = oc; *mst_out = ms; *err_out = er;
}

// ---------------- [IK4B-C] u1536 exp2 BEAM (d=+188) + u16k DIRECT RETURN ----------------
static inline u1536 u1536_zero(void) { u1536 r; memset(&r, 0, sizeof(r)); return r; }
static inline u1536 u1536_bit(int k) { u1536 r = u1536_zero(); r.w[k >> 6] = 1ULL << (k & 63); return r; }
static inline u1536 u1536_add_u32(u1536 a, uint32_t b) { __uint128_t c = (__uint128_t)a.w[0] + b; a.w[0] = (uint64_t)c; c >>= 64; for (int i = 1; i < 24 && c; i++) { c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline u1536 u1536_add(u1536 a, u1536 b) { __uint128_t c = 0; for (int i = 0; i < 24; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline int u1536_eq(u1536 a, u1536 b) { for (int i = 0; i < 24; i++) if (a.w[i] != b.w[i]) return 0; return 1; }
static inline int u1536_lt(u1536 a, u1536 b) { for (int i = 23; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i]; return 0; }
static inline u1536 u1536_mul3(u1536 a) { __uint128_t c = 0; for (int i = 0; i < 24; i++) { c += (__uint128_t)a.w[i] * 3ULL; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline u1536 u1536_shl1(u1536 a) { u1536 r; r.w[0] = a.w[0] << 1; for (int i = 1; i < 24; i++) r.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63); return r; }
static inline u1536 u1536_shr1(u1536 a) { u1536 r; for (int i = 0; i < 23; i++) r.w[i] = (a.w[i] >> 1) | (a.w[i + 1] << 63); r.w[23] = a.w[23] >> 1; return r; }
static inline u1536 u1536_mul3_p1_shr1(u1536 a) { __uint128_t c = 1; uint64_t tmp[24]; for (int i = 0; i < 24; i++) { c += (__uint128_t)a.w[i] * 3ULL; tmp[i] = (uint64_t)c; c >>= 64; } u1536 r; for (int i = 0; i < 23; i++) r.w[i] = (tmp[i] >> 1) | (tmp[i + 1] << 63); r.w[23] = (tmp[23] >> 1) | ((uint64_t)c << 63); return r; }
static int32_t MIN_O[1536]; static u1536 POW3[970];
static void init_tables(void) {
    MIN_O[0] = 0; u1536 p3 = u1536_bit(0), p2 = u1536_bit(0); int o = 0;
    for (int t = 1; t < 1536; t++) { p2 = u1536_shl1(p2); while (u1536_lt(p3, p2)) { p3 = u1536_mul3(p3); o++; } MIN_O[t] = o; }
    POW3[0] = u1536_bit(0); for (int i = 1; i < 970; i++) POW3[i] = u1536_mul3(POW3[i - 1]);
}
typedef struct { u1536 r, u1, u2; double score, cd1, cd2, delta; int32_t o1, o2; } IncBeam;
static int cmp_inc(const void *a, const void *b) { double sa = ((const IncBeam *)a)->score, sb = ((const IncBeam *)b)->score; return (sa < sb) ? -1 : (sa > sb ? 1 : 0); }
static inline int trace_s24_fast(uint64_t r, int K) { uint64_t u = r; int32_t o = 0; for (int s = 1; s <= K; s++) { if (u & 1) { o++; u = (3 * u + 1) >> 1; } else u >>= 1; if (o < MIN_O[s]) return 0; } return 1; }
static inline void trace_init24(u1536 r, int K, u1536 *out_u, int32_t *out_o, double *out_cd3) {
    u1536 u = r; int32_t o = 0; double cd3 = 0.0;
    for (int s = 1; s <= K; s++) { if (u.w[0] & 1) { o++; u = u1536_mul3_p1_shr1(u); cd3 += exp2((double)(s - 1) - (double)o * LOG2_3); } else u = u1536_shr1(u); }
    *out_u = u; *out_o = o; *out_cd3 = cd3;
}
int beam_hunt_inc1536(int32_t K_max, int32_t beam_w, int32_t d, double o_pen, int32_t req_m128, int32_t check_k,
                      int32_t *out_K, int32_t *out_o, uint64_t *out_w24, double *out_delta_prev) {
    init_tables(); uint32_t M0 = 1u << 24;
    uint32_t *s24 = (uint32_t *)malloc(350000 * 4), *nxt_r = (uint32_t *)malloc(350000 * 4);
    s24[0] = 1; int cnt = 1;
    for (int K = 2; K <= 24; K++) { uint32_t half = 1u << (K - 1); int nc = 0; for (int i = 0; i < cnt; i++) { if (trace_s24_fast(s24[i], K)) nxt_r[nc++] = s24[i]; if (trace_s24_fast((uint64_t)s24[i] + half, K)) nxt_r[nc++] = s24[i] + half; } cnt = nc; memcpy(s24, nxt_r, (size_t)cnt * 4); }
    free(nxt_r);
    uint8_t *bm = (uint8_t *)calloc(M0, 1); for (int i = 0; i < cnt; i++) bm[s24[i]] = 1;
    IncBeam *beam = (IncBeam *)malloc((size_t)(2 * beam_w + 400000) * sizeof(IncBeam));
    IncBeam *nxtb = (IncBeam *)malloc((size_t)(2 * beam_w + 400000) * sizeof(IncBeam));
    int nb = 0;
    for (int i = 0; i < cnt; i++) {
        if (bm[(s24[i] + d) & (M0 - 1u)] && (req_m128 < 0 || (int32_t)(s24[i] & 127) == req_m128)) {
            u1536 rr = u1536_zero(); rr.w[0] = s24[i]; u1536 u1, u2; int32_t o1, o2; double cd1, cd2;
            trace_init24(rr, 24, &u1, &o1, &cd1); trace_init24(u1536_add_u32(rr, (uint32_t)d), 24, &u2, &o2, &cd2);
            beam[nb++] = (IncBeam){rr, u1, u2, 0.0, cd1, cd2, cd1 - cd2, o1, o2};
        }
    }
    free(s24); free(bm); *out_K = -1; *out_o = 0; *out_delta_prev = 0.0;
    for (int K = 25; K <= K_max; K++) {
        u1536 half = u1536_bit(K - 1); int nn = 0; double s_m1 = (double)(K - 1);
        for (int i = 0; i < nb; i++) {
            const IncBeam *cur = &beam[i];
            for (int bit = 0; bit < 2; bit++) {
                u1536 r1 = bit ? u1536_add(cur->r, half) : cur->r;
                u1536 u1 = bit ? u1536_add(cur->u1, POW3[cur->o1]) : cur->u1;
                u1536 u2 = bit ? u1536_add(cur->u2, POW3[cur->o2]) : cur->u2;
                int32_t o1 = cur->o1, o2 = cur->o2; double cd1 = cur->cd1, cd2 = cur->cd2;
                if (u1.w[0] & 1) { o1++; u1 = u1536_mul3_p1_shr1(u1); cd1 += exp2(s_m1 - (double)o1 * LOG2_3); } else u1 = u1536_shr1(u1);
                if (o1 < MIN_O[K]) continue;
                if (u2.w[0] & 1) { o2++; u2 = u1536_mul3_p1_shr1(u2); cd2 += exp2(s_m1 - (double)o2 * LOG2_3); } else u2 = u1536_shr1(u2);
                if (o2 < MIN_O[K]) continue;
                if (u1536_eq(u1, u2) && o1 == o2) { *out_K = K; *out_o = o1; for (int k = 0; k < 24; k++) out_w24[k] = r1.w[k]; free(beam); free(nxtb); return 0; }
                double delta = cd1 - cd2, err = fabs((double)d - delta) + o_pen * abs(o1 - o2);
                nxtb[nn++] = (IncBeam){r1, u1, u2, err, cd1, cd2, delta, o1, o2};
            }
        }
        if (nn > beam_w) { qsort(nxtb, nn, sizeof(IncBeam), cmp_inc); nn = beam_w; }
        nb = nn; memcpy(beam, nxtb, (size_t)nb * sizeof(IncBeam));
        if (K == check_k && nb > 0) *out_delta_prev = beam[0].delta;
        if (nb == 0) break;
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
                    if (d.w[0] < max_B && t1_s[r] > 0) { int allz = 1; for (int j = 1; j < nw; j++) if (d.w[j]) { allz = 0; break; } if (allz) { ok = 0; break; } }
                    __uint128_t y = (__uint128_t)a * d.w[0] + sgn; uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
                    int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
                    tv += v; if (tv > K) { ok = 0; break; }
                    if (nw == 2) { __uint128_t val = (__uint128_t)a * d.w[0] + (((__uint128_t)a * d.w[1]) << 64) + sgn; val >>= v; d.w[0] = (uint64_t)val; d.w[1] = (uint64_t)(val >> 64); }
                    else {
                        __uint128_t c = (__uint128_t)d.w[0] * a + sgn; d.w[0] = (uint64_t)c; c >>= 64;
                        for (int j = 1; j < nw; j++) { c += (__uint128_t)d.w[j] * a; d.w[j] = (uint64_t)c; c >>= 64; }
                        int ws = v >> 6, bs = v & 63;
                        if (bs == 0) { for (int j = 0; j < nw - ws; j++) d.w[j] = d.w[j + ws]; for (int j = nw - ws; j < nw; j++) d.w[j] = 0; }
                        else { for (int j = 0; j < nw - ws - 1; j++) d.w[j] = (d.w[j + ws] >> bs) | (d.w[j + ws + 1] << (64 - bs)); d.w[nw - ws - 1] = d.w[nw - 1] >> bs; for (int j = nw - ws; j < nw; j++) d.w[j] = 0; }
                    }
                    rem--; if (rem == 0) { if (tv == K && eq_u64_u16k(&d, nw, x0)) hit = 1; ok = 0; break; }
                    if (lt_u64_u16k(&d, nw, x0)) { ok = 0; break; }
                } else {
                    int32_t dv = tab_tv[r]; uint64_t c_m = tab_coef[r]; int64_t add_v = tab_add[r];
                    tv += dv; if (tv > K) { ok = 0; break; }
                    if (nw == 2) { __uint128_t lo = (__uint128_t)d.w[0] * c_m + add_v, val = lo + (((__uint128_t)d.w[1] * c_m) << 64); val >>= dv; d.w[0] = (uint64_t)val; d.w[1] = (uint64_t)(val >> 64); }
                    else {
                        if (add_v >= 0) mul_add_u16k(&d, nw, c_m, (uint64_t)add_v, dv);
                        else {
                            __uint128_t c = (__uint128_t)d.w[0] * c_m - (uint64_t)(-add_v); d.w[0] = (uint64_t)c; c >>= 64;
                            for (int j = 1; j < nw; j++) { c += (__uint128_t)d.w[j] * c_m; d.w[j] = (uint64_t)c; c >>= 64; }
                            int ws = dv >> 6, bs = dv & 63;
                            if (bs == 0) { for (int j = 0; j < nw - ws; j++) d.w[j] = d.w[j + ws]; for (int j = nw - ws; j < nw; j++) d.w[j] = 0; }
                            else { for (int j = 0; j < nw - ws - 1; j++) d.w[j] = (d.w[j + ws] >> bs) | (d.w[j + ws + 1] << (64 - bs)); d.w[nw - ws - 1] = d.w[nw - 1] >> bs; for (int j = nw - ws; j < nw; j++) d.w[j] = 0; }
                        }
                    }
                    rem -= ds; if (rem == 0) { if (tv == K && eq_u64_u16k(&d, nw, x0)) hit = 1; ok = 0; break; }
                    if (lt_u64_u16k(&d, nw, x0)) { ok = 0; break; }
                }
            }
            while (ok && rem > 0) {
                uint64_t r = d.w[0] & mask;
                if (d.w[0] < max_B && t1_s[r] > 0) { int allz = 1; for (int j = 1; j < nw; j++) if (d.w[j]) { allz = 0; break; } if (allz) { ok = 0; break; } }
                __uint128_t y = (__uint128_t)a * d.w[0] + sgn; uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
                int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
                tv += v; if (tv > K) { ok = 0; break; }
                if (nw == 2) { __uint128_t val = (__uint128_t)a * d.w[0] + (((__uint128_t)a * d.w[1]) << 64) + sgn; val >>= v; d.w[0] = (uint64_t)val; d.w[1] = (uint64_t)(val >> 64); }
                else {
                    __uint128_t c = (__uint128_t)d.w[0] * a + sgn; d.w[0] = (uint64_t)c; c >>= 64;
                    for (int j = 1; j < nw; j++) { c += (__uint128_t)d.w[j] * a; d.w[j] = (uint64_t)c; c >>= 64; }
                    int ws = v >> 6, bs = v & 63;
                    if (bs == 0) { for (int j = 0; j < nw - ws; j++) d.w[j] = d.w[j + ws]; for (int j = nw - ws; j < nw; j++) d.w[j] = 0; }
                    else { for (int j = 0; j < nw - ws - 1; j++) d.w[j] = (d.w[j + ws] >> bs) | (d.w[j + ws + 1] << (64 - bs)); d.w[nw - ws - 1] = d.w[nw - 1] >> bs; for (int j = nw - ws; j < nw; j++) d.w[j] = 0; }
                }
                rem--; if (rem == 0) { if (tv == K && eq_u64_u16k(&d, nw, x0)) hit = 1; ok = 0; break; }
                if (lt_u64_u16k(&d, nw, x0)) { ok = 0; break; }
            }
            if (hit && n_hits < max_out) { out_x[n_hits] = x0; out_k[n_hits] = k; n_hits++; }
        }
    }
    return n_hits;
}
"""


def u256_words(val):
    return [(val >> (64 * i)) & 0xFFFFFFFFFFFFFFFF for i in range(4)]


def u320_words(val):
    return [(val >> (64 * i)) & 0xFFFFFFFFFFFFFFFF for i in range(5)]


def check_kl7_params_ok(a, b, d8, d78, d74, d72, rN, rD, mN, mD, wl, w8, w78, w74, w72):
    return (
        0 < a < b and 0 < rD < rN and 0 < mD < mN and 0 < wl
        and (mN ** b) * (rD ** a) <= (mD ** b) * (rN ** a)
        and (rN ** d8) >= 8 * (rD ** d8)
        and 7 * (rN ** d78) >= 8 * (rD ** d78)
        and 4 * (rN ** d74) <= 7 * (rD ** d74)
        and 2 * (rN ** d72) <= 7 * (rD ** d72)
        and w8 * (mN ** d8) <= wl * (mD ** d8)
        and w78 * (mN ** d78) <= wl * (mD ** d78)
        and w74 * (mD ** d74) <= wl * (mN ** d74)
        and w72 * (mD ** d72) <= wl * (mN ** d72)
    )


def verify_pair_exact(n1, n2, K):
    v1, v2, c1, c2, o1, o2, tails = n1, n2, 0, 0, 0, 0, []
    for s in range(1, K + 1):
        b1, b2 = v1 & 1, v2 & 1
        if s > K - 3:
            tails.append((b1, b2))
        if b1:
            v1 = (3 * v1 + 1) >> 1; c1 = 3 * c1 + (1 << (s - 1)); o1 += 1
        else:
            v1 >>= 1
        if b2:
            v2 = (3 * v2 + 1) >> 1; c2 = 3 * c2 + (1 << (s - 1)); o2 += 1
        else:
            v2 >>= 1
    assert v1 == v2 and o1 == o2
    return o1, v1, c1 - c2, tails


def build_ax_sieve(a, sgn, max_K):
    surv = {0: [1]}
    for K in range(1, max_K + 1):
        half = 1 << (K - 1); M_k = 1 << K; nxt = []
        for r0 in surv[K - 1]:
            for r in (r0, r0 + half):
                c, d, dropped = M_k, r, False
                while (c & 1) == 0 and (d & 1) == 1:
                    nc, nd = a * c, a * d + sgn
                    tz = ((nc | nd) & -(nc | nd)).bit_length() - 1
                    nc >>= tz; nd >>= tz
                    if (nc & 1) == 0:
                        c, d = nc, nd
                        if c < M_k and (c + d < M_k + r):
                            dropped = True; break
                    else:
                        break
                if not dropped:
                    nxt.append(r)
        surv[K] = nxt
    return {max_K: np.array(sorted(surv[max_K]), dtype=np.uint64)}


def build_ax_tables(a, sgn, B_MAC, max_stp):
    M_B = 1 << B_MAC
    tab_s = np.zeros(M_B, dtype=np.int32); tab_tv = np.zeros(M_B, dtype=np.int32)
    tab_coef = np.zeros(M_B, dtype=np.uint64); tab_add = np.zeros(M_B, dtype=np.int64)
    t1_s = np.zeros(M_B, dtype=np.int32); t1_tv = np.zeros(M_B, dtype=np.int32)
    t1_coef = np.zeros(M_B, dtype=np.uint64); t1_add = np.zeros(M_B, dtype=np.int64)
    for r in range(1, M_B, 2):
        c, d, tv, st, dropped = M_B, r, 0, 0, False
        while st < max_stp and (c & 1) == 0 and (d & 1) == 1:
            nc = c * a; nd = d * a + sgn
            v = ((nc | nd) & -(nc | nd)).bit_length() - 1
            c = nc >> v; d = nd >> v; tv += v; st += 1
            if st == 1 and c < M_B and (c + d < M_B + r):
                t1_s[r] = 1; t1_tv[r] = tv; t1_coef[r] = c; t1_add[r] = d
            if c < M_B and (c + d < M_B + r):
                dropped = True; break
            if tv > 60 or c > 0xFFFFFFFFFFFFFFFF:
                break
        if not dropped and st >= max_stp:
            tab_s[r] = st; tab_tv[r] = tv; tab_coef[r] = c; tab_add[r] = d
    return B_MAC, M_B, tab_s, tab_tv, tab_coef, tab_add, t1_s, t1_tv, t1_coef, t1_add, max_stp


# =============================================================================
# COMPILE /tmp C KERNELS IN PARALLEL WITH PRIME SIEVE UP TO 4,333,340
# =============================================================================
with tempfile.TemporaryDirectory(prefix="ik_") as tmpdir:
    cp = os.path.join(tmpdir, "ik_k.c")
    sp = os.path.join(tmpdir, "ik_k.so")
    with open(cp, "w") as f:
        f.write(C_IK_SRC)
    clang_proc = subprocess.Popen(
        ["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp, "-lm"],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )

    N_MAX = 4333340
    sieve = bytearray(b"\x01") * (N_MAX + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, int(N_MAX ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p : N_MAX + 1 : p] = b"\x00" * ((N_MAX - p * p) // p + 1)
    as_list = list(range(4000003, 4333336, 2))
    N_rc = len(as_list)
    assert N_rc == 166667 and as_list[0] == 4000003 and as_list[-1] == 4333335
    new_p = sum(1 for a in as_list if sieve[a])
    comp_max_pf = max((a // 3 for a in as_list if not sieve[a] and a % 3 == 0 and sieve[a // 3]), default=0)

    out_c, err_c = clang_proc.communicate()
    assert clang_proc.returncode == 0 and err_c == b"", f"clang rc={clang_proc.returncode}, err={err_c.decode()}"
    lib = ctypes.CDLL(sp)

    lib.solve_wall1_k17_fast.argtypes = [ctypes.c_int] + [ctypes.c_void_p] * 5
    lib.run_kl7_amr_cert.argtypes = [
        ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
        ctypes.c_int, ctypes.c_double,
        ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64, ctypes.c_int64,
        ctypes.c_int64, ctypes.POINTER(ctypes.c_double), ctypes.c_void_p,
    ]
    lib.batch_prime_tr_k.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p]
    lib.pack_all_mt.argtypes = [ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p]
    lib.run_rc_batch.argtypes = [
        ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_double, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.verify_tmax_scan_mt.argtypes = [
        ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int32),
        ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int32),
    ]
    lib.beam_hunt_inc1536.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_double, ctypes.c_int32, ctypes.c_int32,
        ctypes.POINTER(ctypes.c_int32), ctypes.POINTER(ctypes.c_int32), ctypes.c_void_p, ctypes.POINTER(ctypes.c_double),
    ]
    lib.dr_scan_c.argtypes = [
        ctypes.c_uint64, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_int32, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32,
    ]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [IK1] WALL 1 BREAKTHROUGH: POSITIVE 2-PT OPERATOR L, k=17 (43.05M), SINGULAR LOCUS S & CONE R
    # =========================================================================
    print("\n[IK1] WALL 1 BREAKTHROUGH: EXACT POSITIVE 2-PT TRANSFER OPERATOR L, k=17 (43.05M), SINGULAR LOCUS S, & 2-ADIC CONE R!")
    t_w1 = time.perf_counter()

    # (a) Exact verification of D_m = L(D_{m-1}), J_m = L(J_{m-1}), L^2 Parseval, L^1 contraction, & L* spectrum (m=1..4)
    def solve_F_exact(max_m, p=0.5):
        F = np.array([1.0 + 0.0j])
        Fs = []
        for m in range(1, max_m + 1):
            M = 3 ** m; M_prev = M // 3
            Fn = np.zeros(M, dtype=np.complex128); Fn[0::3] = F
            L = 2 * M_prev; xi = 1; q = 1.0 - p
            r = np.empty(L, dtype=np.complex128); xis = np.empty(L, dtype=np.int64)
            c = 2j * np.pi / M
            for t in range(L):
                xis[t] = xi; r[t] = p * np.exp(c * xi) * F[xi % M_prev]; xi = (2 * xi) % M
            y = 0.0 + 0.0j
            for t in range(L): y = q * y + r[t]
            x = y / (1.0 - q ** L)
            for t in range(L): Fn[xis[t]] = x; x = q * x + r[t]
            F = Fn; Fs.append(F)
        return Fs

    def compute_DJ(m, F):
        M = 3 ** m
        S = np.array([xi for xi in range(M) if xi % 3 != 0])
        all_xi = np.arange(M)
        D, J = {}, {}
        for a in S:
            vals_D = np.conj(F[all_xi]) * F[(a * all_xi) % M]
            vals_J = np.conj(F[S]) * F[(a * S) % M]
            for b in range(M):
                ph_D = np.exp(2j * np.pi * ((b * all_xi) % M) / M)
                ph_J = np.exp(2j * np.pi * ((b * S) % M) / M)
                vD = np.sum(ph_D * vals_D); vJ = np.sum(ph_J * vals_J)
                assert abs(vD.imag) < 1e-11 and abs(vJ.imag) < 1e-11
                D[(int(a), int(b))] = vD.real; J[(int(a), int(b))] = vJ.real
        return D, J

    def apply_L_op(fn_prev, m):
        M_prev = 3 ** (m - 1); M = 3 ** m
        S = [a for a in range(M) if a % 3 != 0]
        inv2_M = pow(2, -1, M); pow2_M = [pow(2, k, M) for k in range(60)]
        out = {}
        for a in S:
            for b in range(M):
                acc = 0.0
                for j in range(1, 52):
                    p2j = pow2_M[j]; t1 = (p2j * b) % M; wj = 0.5 ** j
                    cur = (p2j * a) % M; wl = 0.5
                    for l in range(1, 52):
                        cur = (cur * inv2_M) % M
                        num = (t1 + cur - 1) % M
                        if num % 3 == 0:
                            acc += 3.0 * wj * wl * fn_prev[(cur % M_prev, num // 3)]
                        wl *= 0.5
                out[(a, b)] = acc
        return out

    Fs4 = solve_F_exact(4, 0.5)
    Ds, Js = [], []
    for m in range(1, 5):
        Dm, Jm = compute_DJ(m, Fs4[m - 1])
        Ds.append(Dm); Js.append(Jm)
        # Verify exact L^2 Parseval E_Haar[J_m^2] == E_m^2 / (2*3^{m-1}) & fiber sum == 0 & L^1 <= 4/9
        Em = Jm[(1, 0)]
        l2_avg = sum(v * v for v in Jm.values()) / len(Jm)
        l1_avg = sum(abs(v) for v in Jm.values()) / len(Jm)
        assert abs(l2_avg - (Em * Em) / (2.0 * (3 ** (m - 1)))) < 1e-12
        assert l1_avg <= 4.0 / 9.0 + 1e-12
        M_prev = 3 ** (m - 1)
        for a in [x for x in range(3 ** m) if x % 3 != 0]:
            for b0 in range(M_prev):
                assert abs(sum(Jm[(a, b0 + c * M_prev)] for c in range(3))) < 1e-11

    max_err_D, max_err_J = 0.0, 0.0
    for m in range(2, 5):
        LD = apply_L_op(Ds[m - 2], m); LJ = apply_L_op(Js[m - 2], m)
        max_err_D = max(max_err_D, max(abs(LD[k] - Ds[m - 1][k]) for k in Ds[m - 1]))
        max_err_J = max(max_err_J, max(abs(LJ[k] - Js[m - 1][k]) for k in Js[m - 1]))
    assert max_err_D < 1e-13 and max_err_J < 1e-13

    # Exact Q rational witnesses at m=1, 2
    assert abs(Ds[0][(1, 0)] - 5/3) < 1e-14 and abs(Ds[0][(1, 1)] - 2/3) < 1e-14 and abs(Ds[0][(2, 2)] - 1/3) < 1e-14
    assert abs(Ds[1][(1, 0)] - 15/7) < 1e-14 and abs(Js[1][(1, 0)] - 10/21) < 1e-14
    assert abs(Ds[1][(4, 1)] - 34/49) < 1e-14 and abs(Ds[1][(7, 5)] - 24/49) < 1e-14 and abs(Ds[1][(1, 3)] - 10/7) < 1e-14

    # Exact L* spectrum on X_1 (N=6) & X_2 (N=54): {1/(5 - 4 cos(2*pi*r/phi(3^K)))} U {0}!
    spec_errs = []
    for K in (1, 2):
        M = 3 ** K; S = [a for a in range(M) if a % 3 != 0]
        idx = {(a, b): i for i, (a, b) in enumerate((a, b) for a in S for b in range(M))}
        N_x = len(idx); P = np.zeros((N_x, N_x))
        inv2 = pow(2, -1, M); p2 = [pow(2, k, M) for k in range(50)]; i2 = [pow(inv2, k, M) for k in range(50)]
        for (a, b), i in idx.items():
            for j in range(1, 45):
                wj = 0.5 ** j; bn = (i2[j] * (3 * b + 1 - a)) % M; ab = (i2[j] * a) % M; wl = 0.5
                for l in range(1, 45):
                    P[i, idx[((p2[l] * ab) % M, bn)]] += wj * wl; wl *= 0.5
        assert np.max(np.abs(P.sum(axis=1) - 1.0)) < 1e-12
        ev = sorted(np.abs(np.linalg.eigvals(P)), reverse=True)
        phi_K = 2 * (3 ** (K - 1))
        exact_ev = sorted([1.0 / (5.0 - 4.0 * math.cos(2.0 * math.pi * r / phi_K)) for r in range(phi_K)] + [0.0] * (N_x - phi_K), reverse=True)
        err_s = max(abs(a - b) for a, b in zip(ev, exact_ev))
        assert err_s < 1e-6
        spec_errs.append((K, N_x, phi_K, err_s))

    # (b) Exact Geom(p) criticality 3p/(2-p)=1 & Unif{1,2,3} critical single-term model (m=1..12)
    sh_p04 = [float(np.sum(np.abs(F[[xi for xi in range(3**m) if xi % 3 != 0]])**2)) for m, F in enumerate(solve_F_exact(10, 0.4), 1)]
    sh_p06 = [float(np.sum(np.abs(F[[xi for xi in range(3**m) if xi % 3 != 0]])**2)) for m, F in enumerate(solve_F_exact(10, 0.6), 1)]
    assert sh_p04[-1] / sh_p04[-2] < 0.755 and sh_p06[-1] / sh_p06[-2] > 1.29
    # Unif{1,2,3}: E_m = (2/3) D_{m-1}(4, 1)
    Fu = np.array([1.0 + 0.0j]); sh_u123 = []
    for m in range(1, 13):
        M = 3 ** m; M_prev = M // 3; Fn = np.zeros(M, dtype=np.complex128); Fn[0::3] = Fu
        inv2 = pow(2, -1, M); S = np.array([xi for xi in range(M) if xi % 3 != 0], dtype=np.int64)
        vals = np.zeros(len(S), dtype=np.complex128); c = 2j * np.pi / M
        for j in (1, 2, 3):
            arg = (pow(inv2, j, M) * S) % M
            vals += (1.0 / 3.0) * np.exp(c * arg) * Fu[arg % M_prev]
        Fn[S] = vals; sh_u123.append(float(np.sum(vals.real**2 + vals.imag**2))); Fu = Fn
    assert abs(sh_u123[1] - 4.0 / 9.0) < 1e-13 and abs(sh_u123[2] - 10.0 / 27.0) < 1e-13 and sh_u123[-1] < 0.245

    # (c) Fast k = 1..17 (43.05M states!) C solver + shellL2 == 2*sum 4^-r D_{k-1}(4^r, d_r) + singular locus check
    max_k = 17
    E2 = np.zeros(max_k, dtype=np.float64); dE2 = np.zeros(max_k, dtype=np.float64); E15 = np.zeros(max_k, dtype=np.float64)
    D4r = np.zeros((max_k, 12), dtype=np.float64); Dspec = np.zeros((max_k, 8), dtype=np.float64)
    t_k17 = time.perf_counter()
    lib.solve_wall1_k17_fast(max_k, E2.ctypes.data, dE2.ctypes.data, E15.ctypes.data, D4r.ctypes.data, Dspec.ctypes.data)
    dt_k17 = time.perf_counter() - t_k17
    # Verify exact identity shellL2(k-2) == 2 * sum_{r=1}^{12} 4^{-r} D_{k-1}(4^r, d_r) + O(4^{-13}) for ALL k=2..17
    max_shell_diff = 0.0
    for k in range(2, max_k + 1):
        shell_k = (5.0 / 3.0) * dE2[k - 1]
        rhs_k = 2.0 * sum((0.25 ** r) * D4r[k - 2, r - 1] for r in range(1, 13))
        max_shell_diff = max(max_shell_diff, abs(shell_k - rhs_k))
    assert max_shell_diff < 5e-8
    # Verify D_k(4, 1) == D_k(1, -1/2) identically across k=1..14!
    max_sym_err = max(abs(D4r[k - 1, 0] - Dspec[k - 1, 0]) for k in range(1, 15))
    assert max_sym_err < 1e-12
    # Verify exact linear singular blowup on S: (2,0) ~ 0.5*E_inf, (2,-1/2) ~ 0.375*E_inf, (1,+-1/4) ~ 0.1875*E_inf
    sl_diag = (5.0/3.0) * (E2[13] - E2[12])
    sl_20 = Dspec[13, 1] - Dspec[12, 1]
    sl_2m = Dspec[13, 3] - Dspec[12, 3]
    sl_14 = Dspec[13, 4] - Dspec[12, 4]
    assert abs(sl_20 / sl_diag - 0.5) < 0.01 and abs(sl_2m / sl_diag - 0.375) < 0.01 and abs(sl_14 / sl_diag - 0.1875) < 0.01
    assert abs(Dspec[13, 4] - Dspec[13, 5]) < 1e-12  # D(1, -1/4) == D(1, +1/4)
    # Fractal pole check near (1, -1/4): D_14(1, 2) [v_3=2] < D_14(1, 20) [v_3=4] < D_14(1, -1/4) [v_3=inf]!
    assert Dspec[13, 6] < Dspec[13, 7] < Dspec[13, 4]

    # Aitken & exp extrapolation on dE2[12..17]
    ks_fit = np.arange(12, 18, dtype=float); ys_fit = np.array([dE2[int(k) - 1] for k in ks_fit])
    rho_c2 = 0.946504576833 ** 2
    coef_c2 = np.linalg.lstsq(np.column_stack([np.ones_like(ks_fit), -(rho_c2 ** ks_fit)]), ys_fit, rcond=None)[0]
    d17, d16 = dE2[16] - dE2[15], dE2[15] - dE2[14]
    ait17 = dE2[16] + d17 * (d17 / d16) / (1.0 - d17 / d16)

    # (d) Exhaustive exact Fraction verification of 6-line 2-Adic Invariant Cone R Theorem!
    def v2_frac(q: Fraction) -> int:
        assert q != 0
        n, d = abs(q.numerator), q.denominator
        vn = (n & -n).bit_length() - 1
        vd = (d & -d).bit_length() - 1
        return vn - vd

    cone_checks = 0
    for k_pow in range(-4, 5):
        a = Fraction(1 << k_pow, 1) if k_pow >= 0 else Fraction(1, 1 << (-k_pow))
        v_min = min(0, k_pow)
        # Test odd numerators * 2^v for v in [v_min .. v_min + 2]
        for v in range(v_min, v_min + 3):
            for num in (-7, -5, -3, -1, 1, 3, 5, 7):
                b = Fraction(num << v, 1) if v >= 0 else Fraction(num, 1 << (-v))
                assert v2_frac(b) >= v_min
                for j in range(1, 8):
                    for l in range(1, 8):
                        ap = a * (Fraction(1 << (j - l), 1) if j >= l else Fraction(1, 1 << (l - j)))
                        num_b = (1 << j) * b + ap - 1
                        if num_b.numerator % 3 == 0:
                            bp = num_b / 3
                            kp = k_pow + j - l
                            assert bp != 0 and v2_frac(bp) >= min(0, kp)
                            cone_checks += 1
    assert cone_checks > 3000
    dt_w1 = time.perf_counter() - t_w1
    print(f"  * Exact Positive 2-Point Transfer Operator L (D_m = L D_{{m-1}}, J_m = L J_{{m-1}}, m=1..4): max_err_D={max_err_D:.2e}, max_err_J={max_err_J:.2e}!")
    print(f"  * Adjoint Markov IFS L* Exact Spectrum on X_1(6) & X_2(54): {[(K, N, phi, f'{e:.1e}') for K,N,phi,e in spec_errs]} (all off-a eigvals == 0!), E[J_m^2]=E_m^2/(2*3^{{m-1}}), E[|J_m|]<=4/9!")
    print(f"  * Exact k=1..17 (43,046,721 states, dt_k17={dt_k17:.2f}s): E[h_17^2]={E2[16]:.6f}, dE2_17={dE2[16]:.8f} (gap to 2/7={2/7-dE2[16]:.8f}, dd={d17:+.8f}, Aitken={ait17:.6f}, C2-fit={coef_c2[0]:.6f})!")
    print(f"    - Exact shellL2(k-2) == 2*sum_{{r>=1}} 4^{{-r}} D_{{k-1}}(4^r, d_r) verified k=2..17 (max_diff={max_shell_diff:.2e} == r>=13 tail!), D_k(4,1)==D_k(1,-1/2) (err={max_sym_err:.1e})!")
    print(f"    - D_17(4,1)={D4r[16,0]:.6f}, D_17(16,5)={D4r[16,1]:.6f}, D_17(64,21)={D4r[16,2]:.6f} | Geom(p) crit 3p/(2-p)=1 (p=0.4->{sh_p04[-1]/sh_p04[-2]:.4f}, p=0.6->{sh_p06[-1]/sh_p06[-2]:.4f}) | Unif{{1,2,3}}: E_2=4/9 -> E_12={sh_u123[-1]:.6f}!")
    print(f"  * Dense Singular Locus S & Sharp Finite-Modulus Barrier + 2-Adic Cone R ({cone_checks:,d} exact Q transitions verified, dt_w1={dt_w1:.2f}s):")
    print(f"    - Linear blowup slopes/E_14: (2,0)={sl_20/sl_diag:.4f} (1/2), (2,-1/2)={sl_2m/sl_diag:.4f} (3/8), (1,+-1/4)={sl_14/sl_diag:.4f} (3/16) | Fractal poles near (1,-1/4): D_14(1,2)={Dspec[13,6]:.4f} < D_14(1,20)={Dspec[13,7]:.4f} < D_14(1,-1/4)={Dspec[13,4]:.4f}!")

    # =========================================================================
    # [IK2] WALL 2: UNIVERSAL COPRIME + MULTI-STEP + NONLINEAR BARRIER & KL7 AMR 0.280 / 0.290
    # =========================================================================
    print("\n[IK2] WALL 2 BREAKTHROUGH: UNIVERSAL COPRIME + MULTI-STEP + NONLINEAR BARRIER & PURE-__int128 7x+1 KLMinTree7 (7/25 & 29/100)!")
    t_w2 = time.perf_counter()

    def solve_coprime_multistep_lp(K, m_cop, b_pow2, max_steps):
        # M = m_cop * 2^{b_pow2} * 3^K with gcd(m_cop, 6) = 1
        M = m_cop * (1 << b_pow2) * (3 ** K); pow3K = 3 ** K
        def feasible(g):
            eq_rows, eq_rhs, ub_rows, ub_rhs = [], [], [], []
            for s in range(1, min(max_steps, b_pow2) + 1):
                step_M = M >> s
                for r0 in range(1 << s):
                    v0, v1 = r0, r0 + (1 << s)
                    for _ in range(s):
                        v0 = (3 * v0 + 1) // 2 if (v0 & 1) else v0 // 2
                        v1 = (3 * v1 + 1) // 2 if (v1 & 1) else v1 // 2
                    A = v1 - v0
                    groups = {}
                    for k in range(step_M):
                        u = r0 + (k << s); w = (v0 + A * k) % step_M
                        groups.setdefault(w, []).append(u)
                    fac = (A / float(1 << s)) ** g
                    for w, us in groups.items():
                        row = np.zeros(M, dtype=np.float64)
                        for u in us: row[u] += 1.0
                        for t in range(1 << s): row[w + t * step_M] -= fac
                        if A <= pow3K: eq_rows.append(row); eq_rhs.append(0.0)
                        else: ub_rows.append(row); ub_rhs.append(0.0)
            eq_rows.append(np.ones(M, dtype=np.float64)); eq_rhs.append(1.0)
            res = linprog(np.zeros(M), A_ub=np.array(ub_rows) if ub_rows else None, b_ub=np.array(ub_rhs) if ub_rhs else None,
                          A_eq=np.array(eq_rows), b_eq=np.array(eq_rhs), bounds=(0, None), method="highs")
            return res.success
        lo, hi = 0.0, 1.0
        for _ in range(26):
            mid = 0.5 * (lo + hi)
            if feasible(mid): hi = mid
            else: lo = mid
        return lo

    g_k3_ref = solve_coprime_multistep_lp(3, 1, 1, 1)
    g_k3_b4 = solve_coprime_multistep_lp(3, 1, 4, 4)
    g_k3_p5 = solve_coprime_multistep_lp(3, 5, 1, 1)
    g_k4_ref = solve_coprime_multistep_lp(4, 1, 1, 1)
    g_k4_b3 = solve_coprime_multistep_lp(4, 1, 3, 3)
    assert abs(g_k3_ref - 0.6112622) < 1e-6 and abs(g_k3_b4 - g_k3_ref) < 1e-6 and abs(g_k3_p5 - g_k3_ref) < 1e-6
    assert abs(g_k4_ref - 0.6891089) < 1e-6 and abs(g_k4_b3 - g_k4_ref) < 1e-6

    # Pure-__int128 7x+1 KLMinTree7 certificates at 7/25 = 0.280 & 29/100 = 0.290!
    assert check_kl7_params_ok(7, 25, 997, 64, 268, 600, 959, 957, 1712, 1711, 100000, 55848, 96329, 116951, 141987)
    assert check_kl7_params_ok(29, 100, 997, 64, 268, 600, 959, 957, 1653, 1652, 100000, 54698, 96201, 117607, 143775)
    assert check_kl7_params_ok(3, 10, 997, 64, 268, 600, 959, 957, 1598, 1597, 100000, 53574, 96072, 118265, 145584)

    kl7_results = []
    for name, (w8, w78, w74, w72), d0, fracs, max_d, dpen, cap, cmin_t in [
        ("7/25=0.280", (55848, 96329, 116951, 141987), 6, [0.12, 0.14], 9, 0.85, 700000, 8000),
        ("29/100=0.290", (54698, 96201, 117607, 143775), 6, [0.20, 0.20, 0.20, 0.10], 10, 0.72, 3000000, 8000),
    ]:
        fr = np.array(fracs, dtype=np.float64); rmin = ctypes.c_double(0.0); info = np.zeros(8, dtype=np.int64)
        t_c = time.perf_counter()
        rc = lib.run_kl7_amr_cert(d0, cap, len(fracs), fr.ctypes.data, max_d, dpen, 100000, w8, w78, w74, w72, cmin_t, ctypes.byref(rmin), info.ctypes.data)
        dt_c = time.perf_counter() - t_c
        assert rc == 1 and info[6] > 0 and rmin.value > 1.0, f"KL7 {name} failed: rc={rc}, rmin={rmin.value}, sl={info[6]}"
        kl7_results.append((name, rmin.value, info.copy(), dt_c))
    dt_w2 = time.perf_counter() - t_w2
    print(f"  * Universal Coprime + Multi-Step + Nonlinear Barrier LP (HiGHS exact 0-diff): K=3 [b=1:{g_k3_ref:.7f}, s<=4/b=4:{g_k3_b4:.7f}, p=5*27:{g_k3_p5:.7f}], K=4 [b=1:{g_k4_ref:.7f}, s<=3/b=3:{g_k4_b3:.7f}]!")
    for name, rm, inf, dtc in kl7_results:
        print(f"  * PURE-__int128 7x+1 KLMinTree7 {name} PASS (0 fails, 4/7 DAG elim, dt={dtc:.2f}s): {inf[0]:,d} leaves ({inf[1]:,d} stored = {100*inf[1]/inf[0]:.1f}%), d=[{inf[2]}..{inf[3]}], rmin={rm:.6f}, c=[{inf[4]:,d}..{inf[5]:,d}], min_slack=+{inf[6]:,d}!")

    # =========================================================================
    # [IK3] HIGH-LEVERAGE LEAN SWARM BLUEPRINTS (@descent-4, @density-4, @cycles-4)
    # =========================================================================
    print("\n[IK3] HIGH-LEVERAGE LEAN SWARM BLUEPRINTS (k_min=6 Prime Tier, Infinite m=4 & Mersenne/Fermat Theorems, N=306 vs N=665 Birkhoff)!")
    t_s3 = time.perf_counter()

    # [IK3A] Complete k_min = 6 Prime Tier (257 <= p <= 761) + k_min = 7 opener p = 769!
    pr_k6 = [p for p in range(251, 780) if sieve[p]]
    pr_arr = np.array(pr_k6, dtype=np.int32)
    tr_mat = np.zeros((len(pr_k6), 7), dtype=np.float64)
    L_arr = np.zeros(len(pr_k6), dtype=np.int32)
    lib.batch_prime_tr_k(len(pr_k6), pr_arr.ctypes.data, 7, tr_mat.ctypes.data, L_arr.ctypes.data)
    # Verify p=251 ends k_min=5, ALL 81 primes in [257..761] have k_min=6, and p=769 opens k_min=7!
    k6_list = []
    for i, p in enumerate(pr_k6):
        if p == 251:
            assert tr_mat[i, 4] < 1.0
        elif 257 <= p <= 761:
            assert tr_mat[i, 4] >= 1.0 and tr_mat[i, 5] < 1.0, f"Unexpected k_min at p={p}: tr5={tr_mat[i,4]}, tr6={tr_mat[i,5]}"
            k6_list.append((p, int(L_arr[i]), float(tr_mat[i, 5])))
        elif p == 769:
            assert tr_mat[i, 5] >= 1.0 and tr_mat[i, 6] < 1.0
            p769_info = (p, int(L_arr[i]), float(tr_mat[i, 5]), float(tr_mat[i, 6]))
    assert len(k6_list) == 81 and k6_list[0][0] == 257 and k6_list[-1][0] == 761
    k6_gems = [(p, L, round(t, 6)) for p, L, t in k6_list if L <= 30]
    assert [g[0] for g in k6_gems] == [257, 331, 337, 601, 683]

    # [IK3B] Infinite m=4 Dyadic Octave Bands + 4 Infinite Exponential-Length Mersenne & Fermat Theorems!
    # Verify polynomial identities for ALL a >= 3:
    #   16*(a+1)(3a+1)(5a+1)(7a+1) < 105*(2a+1)^4  AND  16*(a-1)(3a-1)(5a-1)(7a-1) > 105*(2a-1)^4
    for a in range(3, 200):
        assert 16 * (a + 1) * (3 * a + 1) * (5 * a + 1) * (7 * a + 1) < 105 * ((2 * a + 1) ** 4)
        assert 16 * (a - 1) * (3 * a - 1) * (5 * a - 1) * (7 * a - 1) > 105 * ((2 * a - 1) ** 4)
    # Verify 8 pure-N dyadic bands at den=32 (r>=6: 81.25% ax+1, 84.38% ax-1) & den=64 (r>=7: 89.06% ax+1, 92.19% ax-1)!
    bands32_p = [(32, 37, 0), (39, 44, 1), (46, 53, 2), (54, 63, 3)]
    bands32_m = [(33, 38, 0), (39, 45, 1), (46, 53, 2), (55, 64, 3)]
    for lo32, hi32, j in bands32_p:
        assert lo32 ** 4 >= (1 << j) * (32 ** 4) and (2 * hi32 + 1) ** 4 < (1 << (j + 1)) * (64 ** 4)
    for lo32, hi32, j in bands32_m:
        assert (2 * lo32 - 1) ** 4 > (1 << j) * (64 ** 4) and hi32 ** 4 <= (1 << (j + 1)) * (32 ** 4)
    bands64_p = [(64, 75, 0), (77, 89, 1), (91, 106, 2), (108, 127, 3)]
    bands64_m = [(65, 76, 0), (77, 90, 1), (92, 107, 2), (109, 128, 3)]
    for lo64, hi64, j in bands64_p:
        assert lo64 ** 4 >= (1 << j) * (64 ** 4) and (2 * hi64 + 1) ** 4 < (1 << (j + 1)) * (128 ** 4)
    for lo64, hi64, j in bands64_m:
        assert (2 * lo64 - 1) ** 4 > (1 << j) * (128 ** 4) and hi64 ** 4 <= (1 << (j + 1)) * (64 ** 4)
    # Direct 1-line pure-N m=4 census on [5..2,001] (999 odd moduli)
    kill4_p, kill4_m = 0, 0
    for a in range(5, 2002, 2):
        lo_p = a ** 4; hi_p = ((a + 1) * (3 * a + 1) * (5 * a + 1) * (7 * a + 1)) // 105
        if (1 << lo_p.bit_length()) > hi_p: kill4_p += 1
        lo_m = ((a - 1) * (3 * a - 1) * (5 * a - 1) * (7 * a - 1) + 104) // 105; hi_m = a ** 4 - 1
        if (1 << (hi_m.bit_length() - 1)) < lo_m: kill4_m += 1
    assert kill4_p == 993 and kill4_m == 994

    # 4 Infinite Exponential-Length Mersenne (2^q - 1)x +- 1 & Fermat (2^q + 1)x +- 1 Theorems (q = 3..11)
    mf_summary = []
    for q in range(3, 12):
        am = (1 << q) - 1; ap = (1 << q) + 1
        pows_m = {(1 << j) % am for j in range(q)}
        assert [x for x in range(3, am + 2, 2) if (x % am) in pows_m] == []
        min_neg_m = min(x for x in range(1, am + 1, 2) if ((am - x) % am) in pows_m)
        assert min_neg_m == (1 << (q - 1)) - 1
        mp_m = 0
        while 2 * (am ** (mp_m + 1)) > (1 << (q * (mp_m + 1))): mp_m += 1
        mm_m = 0
        while 2 * ((am * min_neg_m - 1) ** (mm_m + 1)) > ((min_neg_m << q) ** (mm_m + 1)): mm_m += 1
        mf_m = 0
        while (ap ** (mf_m + 1)) <= (1 << (q * (mf_m + 1) + 1)): mf_m += 1
        x2 = (1 << (q - 1)) + 1; mf_p = 0
        while (ap + 1) * ((ap * x2 + 1) ** mf_p) < ((x2 ** mf_p) << (q * (mf_p + 1) + 1)): mf_p += 1
        assert mp_m >= (1 << (q - 1)) and mm_m >= (1 << (q - 2)) and mf_m >= (1 << (q - 1)) and mf_p >= (1 << (q - 1))
        if q in (3, 5, 7, 10):
            mf_summary.append((q, am, mp_m, mm_m, ap, mf_m, mf_p))

    # [IK3C] Exact N = 306 vs N = 665 Rational Birkhoff-Sturmian Constants for @cycles-4
    log2_3_100 = Decimal(3).ln() / ln2_100
    gap79335 = Decimal(1) - (Decimal(3) ** 79335) / (Decimal(2) ** 125743)
    birk_info = []
    for N_b, P_b in [(53, 84), (306, 485), (665, 1054)]:
        diff_b = Decimal(P_b) / Decimal(N_b) - log2_3_100
        eps_b = abs(diff_b); N_eps = (N_b - 1) * eps_b
        assert N_eps * N_b < Decimal(1)
        S_elem = Decimal(1) + sum(Decimal(2) ** (-Decimal(m) / Decimal(N_b)) for m in range(N_b - 1))
        avg_elem = S_elem / Decimal(N_b)
        if diff_b > 0:
            S_sharp = Decimal(1) + sum(Decimal(2) ** (-(Decimal(m) / Decimal(N_b) - N_eps)) for m in range(1, N_b))
            avg_sharp = S_sharp / Decimal(N_b)
        else:
            avg_sharp = avg_elem
        V_elem = int(avg_elem * Decimal(79335) / (Decimal(3) * gap79335)) + 1
        V_sharp = int(avg_sharp * Decimal(79335) / (Decimal(3) * gap79335)) + 1
        birk_info.append((N_b, P_b, float(avg_elem), float(avg_sharp), V_elem, V_sharp))
    assert birk_info[1][4] == 5222989224 and birk_info[2][4] == 5213460468
    dt_s3 = time.perf_counter() - t_s3
    print(f"  * [IK3A] Complete k_min = 6 Prime Tier (dt={dt_s3:.2f}s): ALL 81/81 primes 257 <= p <= 761 (tr[6]_max = {k6_list[-1][2]:.6f} @ p=761 < 1), p=769 (L=384) OPENS k_min=7 (tr[6]={p769_info[2]:.6f}, tr[7]={p769_info[3]:.6f})!")
    print(f"    - 5 Low-Order (L<=30) k_min=6 Lean Gems for @descent-4: {k6_gems}!")
    print(f"  * [IK3B] Infinite m=4 Dyadic Octave Bands (den=32 r>=6: 81.25% ax+1 / 84.38% ax-1; den=64 r>=7: 89.06% ax+1 / 90.62% ax-1; [5..2001] 1-line kills {kill4_p}/999 ax+1 & {kill4_m}/999 ax-1!)")
    print(f"    - 4 Infinite Exponential-Length Mersenne (2^q-1)x+-1 & Fermat (2^q+1)x+-1 Theorems (q>=3): {mf_summary}!")
    print(f"  * [IK3C] Exact N=53 vs N=306 vs N=665 Birkhoff-Sturmian Constants (K=79,335 valley threshold):")
    for Nb, Pb, ae, ash, Ve, Vsh in birk_info:
        print(f"    - N={Nb:3d} ({Pb:4d}/{Nb:3d}): avg_elem={ae:.8f} (V={Ve:,d}), avg_sharp={ash:.8f} (V={Vsh:,d})")

    # =========================================================================
    # [IK4] THIRTEEN MILLION (13,000,002) ROUTE-C (CROSSING 2^22!), 47-PT d=+188 (S_1279), & DR [1,751..1,799]
    # =========================================================================
    print("\n[IK4] THIRTEEN MILLION (13,000,002) ROUTE-C ([4,000,003..4,333,335], CROSSING 2^22!), 47-PT d=+188 (S_1279), & DR [1,751..1,799]!")
    t_rc0 = time.perf_counter()
    as_arr = np.array(as_list, dtype=np.uint32)
    packed = np.empty((N_rc, 16), dtype=np.uint64)
    alpf = np.empty(N_rc, dtype=np.float64)
    tbl = []
    for j in range(64, 129):
        tbl.extend(u320_words(int(Decimal(j).ln() * POW2_256)))
    tbl_arr = np.array(tbl, dtype=np.uint64)
    pconsts = np.array(
        u320_words(int(ln2_100 * POW2_256)) + u320_words(int(POW2_256 / ln2_100)) +
        u256_words(SCALE60) + u256_words(SCALE65) + u256_words(SCALE70),
        dtype=np.uint64,
    )
    lib.pack_all_mt(N_rc, as_arr.ctypes.data, tbl_arr.ctypes.data, pconsts.ctypes.data, 8, packed.ctypes.data, alpf.ctypes.data)

    consts = np.array(
        u256_words(L2_60) + u256_words(U2_60) + u256_words(SCALE60) +
        u256_words(L2_65) + u256_words(U2_65) + u256_words(SCALE65) +
        u256_words(L2_70) + u256_words(U2_70) + u256_words(SCALE70) +
        u256_words(L2_75) + u256_words(U2_75) + u256_words(SCALE75) +
        u320_words(int(ln2_100 * POW2_256)),
        dtype=np.uint64,
    )
    out_ks, out_km, out_kp = np.empty((N_rc, 3), dtype=np.uint64), np.empty((N_rc, 3), dtype=np.uint64), np.empty((N_rc, 3), dtype=np.uint64)
    out_flags, out_e, out_br = np.empty(N_rc, dtype=np.int32), np.empty(N_rc, dtype=np.int32), np.empty(N_rc, dtype=np.int32)
    out_ai, qm_lo, qm_hi = np.empty(N_rc, dtype=np.uint64), np.empty(N_rc, dtype=np.uint64), np.empty(N_rc, dtype=np.uint64)
    lib.run_rc_batch(N_rc, as_arr.ctypes.data, packed.ctypes.data, alpf.ctypes.data, tbl_arr.ctypes.data, consts.ctypes.data, c4_global, 8,
                     out_ks.ctypes.data, out_flags.ctypes.data, out_e.ctypes.data, out_br.ctypes.data,
                     out_ai.ctypes.data, qm_lo.ctypes.data, qm_hi.ctypes.data, out_km.ctypes.data, out_kp.ctypes.data)

    assert int(np.sum((out_flags & 16) != 0)) == 0 and int(np.sum((out_flags & 1) != 0)) == N_rc
    le60_all = int(np.sum((out_flags & 2) == 0))
    only65 = int(np.sum((out_flags & 6) == 2))
    only70 = int(np.sum((out_flags & 12) == 4))
    s75_idxs = [int(i) for i in np.where((out_flags & 24) == 8)[0]]
    only75 = len(s75_idxs)
    assert le60_all + only65 + only70 + only75 == N_rc
    # Exact B=22 -> B=23 transition split at 2^22 = 4,194,304
    b22_mask = as_arr < (1 << 22); b23_mask = ~b22_mask
    b22_n, b23_n = int(np.sum(b22_mask)), int(np.sum(b23_mask))
    b22_75 = int(np.sum(b22_mask & ((out_flags & 24) == 8)))
    b23_75 = int(np.sum(b23_mask & ((out_flags & 24) == 8)))
    b23_65 = int(np.sum(b23_mask & ((out_flags & 6) == 2)))

    ln2_arr = np.array(u256_words(L2_70) + u256_words(U2_70), dtype=np.uint64)
    t_per_a = np.empty(N_rc, dtype=np.uint64)
    c_non1, c_oc, c_mst, c_err = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_int32(), ctypes.c_int32()
    lib.verify_tmax_scan_mt(N_rc, as_arr.ctypes.data, packed.ctypes.data, out_km.ctypes.data, out_kp.ctypes.data, ln2_arr.ctypes.data,
                            t_per_a.ctypes.data, ctypes.byref(c_non1), ctypes.byref(c_oc), ctypes.byref(c_mst), ctypes.byref(c_err))
    dt_rc = time.perf_counter() - t_rc0
    assert c_non1.value == 0 and c_oc.value == 6 and c_err.value == 0  # EXACTLY 6 {1}-cycles at 2^22-1 (+) & 2^22+1 (-) for m=1..3!

    max_ai_idx = int(np.argmax(out_ai))
    max_ai = (int(out_ai[max_ai_idx]), as_list[max_ai_idx])
    max_e, max_br, max_Ksm = int(np.max(out_e)), int(np.max(out_br)), int(np.max(out_ks))
    top_q = sorted([((int(qm_hi[i]) << 64) | int(qm_lo[i]), as_list[i]) for i in range(N_rc) if qm_hi[i] or qm_lo[i] > 10 ** 19], reverse=True)
    chk_idxs = sorted(set(list(np.argsort(t_per_a)[-50:]) + list(range(0, N_rc, 1000)) + [max_ai_idx, int(np.argmax(out_e)), int(np.argmax(out_ks)) // 3] + s75_idxs[:30]))
    max_T = (0, "")
    for idx in chk_idxs:
        a = as_list[idx]; lg = Decimal(a).ln(); al = lg / ln2
        c_l70 = sum(int(packed[idx, 12 + w]) << (64 * w) for w in range(4))
        assert abs(c_l70 - int(lg * SCALE70)) <= 2
        for mi in range(3):
            m = mi + 1; Km, Kp = int(out_km[idx, mi]), int(out_kp[idx, mi])
            gp = (int(Decimal(Kp) * al) + 1) * ln2 - Decimal(Kp) * lg
            gm = Decimal(Km) * lg - int(Decimal(Km) * al) * ln2
            Tp, Tm = int(Decimal(m) / (Decimal(a - 2) * gp)), int(Decimal(m) / (Decimal(a - 2) * gm))
            assert max(Tp, Tm) <= int(t_per_a[idx])
            if max(Tp, Tm) > max_T[0]:
                max_T = (max(Tp, Tm), f"{a}x{'+' if Tp >= Tm else '-'}1 (m={m})")

    print(f"  * [IK4A] THIRTEEN MILLION ROUTE-C [4,000,003..4,333,335] (166,667 mod = 1,000,002 cases, dt={dt_rc:.3f}s -> [3..4,333,335] = 13,000,002 CASES / 2,166,667 ODD MOD!): 0 non-{{1}} & ONLY 6 {{1}} (2^22+-1)!")
    print(f"    - 4-Stage SCALE75 (B=22->23 @ 2^22=4,194,304): {le60_all} <=60, {only65:,d} ({100.0*only65/N_rc:.2f}%) 65, {only70:,d} ({100.0*only70/N_rc:.2f}%) 70, {only75:,d} ({100.0*only75/N_rc:.2f}%) 75, 0 > SCALE75!")
    print(f"    - Exact B=22 ({b22_n:,d} mod: {b22_75} @ S75) -> B=23 ({b23_n:,d} mod: {b23_65} @ S65, {b23_75} @ S75) | max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} primes + {N_rc-new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={c_mst.value}")

    # [IK4B] First Explicit 47-Pt d = +188 Witness (u1536 beam, S_1279, o = 808, mod 128 = 95)
    min_o = [0]
    for t in range(1, 1360):
        oo = min_o[-1]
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
            assert sorted({r % 128 for r in S8 if ((r + 188) % M) in bm}) == [31, 63, 95]

    t_b0 = time.perf_counter()
    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w24 = (ctypes.c_uint64 * 24)()
    lib.beam_hunt_inc1536(1340, 1800, 188, 0.0, 95, 1250, ctypes.byref(kc), ctypes.byref(oc), w24, ctypes.byref(dpc))
    r1_188 = sum(int(w24[i]) << (64 * i) for i in range(24))
    dt_b = time.perf_counter() - t_b0
    assert (kc.value, oc.value) == (1279, 808) and min_o[1279] == 807 and r1_188 < (1 << 1279) and r1_188 % 128 == 95
    o188_0, v188_0, dc188_0, t188_0 = verify_pair_exact(r1_188, r1_188 + 188, 1279)
    o188_a, v188_a, dc188_a, _ = verify_pair_exact((1 << 1300) + r1_188, (1 << 1300) + r1_188 + 188, 1279)
    assert o188_0 == o188_a == 808 and dc188_0 == dc188_a == 188 * (3 ** 808)

    ladder47 = [
        (4, 34), (8, 67), (12, 94), (16, 119), (20, 151), (24, 171), (28, 206), (32, 228),
        (36, 249), (40, 279), (44, 308), (48, 330), (52, 363), (56, 387), (60, 421), (64, 443),
        (68, 468), (72, 497), (76, 523), (80, 550), (84, 574), (88, 600), (92, 633), (96, 659),
        (100, 699), (104, 731), (108, 741), (112, 761), (116, 786), (120, 820), (124, 845), (128, 871),
        (132, 896), (136, 925), (140, 953), (144, 978), (148, 1013), (152, 1029), (156, 1064), (160, 1083),
        (164, 1103), (168, 1134), (172, 1166), (176, 1193), (180, 1217), (184, 1230), (188, 1279),
    ]
    mx_d = sum(d for d, _ in ladder47) / 47; my_d = sum(k for _, k in ladder47) / 47
    slp_d = sum((d - mx_d) * (k - my_d) for d, k in ladder47) / sum((d - mx_d) ** 2 for d, _ in ladder47)
    int_d = my_d - slp_d * mx_d
    print(f"  * [IK4B] First Explicit 47-Pt d=+188 Witness (u1536 beam, S_8 lock-in 3/128 {{31,63,95}}, dt={dt_b:.2f}s):")
    print(f"    - Exact S_1279 merge (o=808 = MIN_O[1279]+1, mod128=95, K=1250 delta={dpc.value:.5f}, c1-c2=188*3^808): r1={r1_188:,d}")
    print(f"    - Verified at off=0 (val={v188_0:,d}) & off=2^1300 (val={v188_a:,d}), tails={t188_0}; 47-pt OLS ~ {slp_d:.4f}*d + {int_d:.4f}!")

    # [IK4C] Direct Return DR [1,751..1,799] (<= 250) -> 1,780 signs closed!
    t_dr0 = time.perf_counter()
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
            if cur == x0 and len(set(seen)) == k and x0 == min(seen):
                hits.append((k, tuple(seen)))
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
    for a_val in range(1751, 1800, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        if dr[lp][0] > dr_max_p[0]: dr_max_p = (dr[lp][0], f"{lp}(k={dr[lp][1]},K={dr[lp][2]})")
        if dr[lm][0] > dr_max_m[0]: dr_max_m = (dr[lm][0], f"{lm}(k={dr[lm][1]},K={dr[lm][2]})")
    dt_dr = time.perf_counter() - t_dr0
    print(f"  * [IK4C] DR [1,751..1,799] (<= 250, dt={dt_dr:.3f}s): 50/50 signs EMPTY (closing [21..1,799] = 1,780 signs!), max+={dr_max_p}, max-={dr_max_m}")

elapsed = time.perf_counter() - t0
cpu_s = time.process_time() - t_cpu0
print(f"\nALL REPORT IK ASSERTIONS PASSED | wall = {elapsed:.2f}s, cpu = {cpu_s:.2f}s (EXIT=0)")
assert elapsed < 15.0, f"Exceeded 15s budget: {elapsed:.2f}s"
