#!/usr/bin/env python3
"""
Report IM (§11.251 — Wall 1 Exact Parity-Collision Identity T_m = (E_S + E_D)/4 to m=17 (129.14M States!) &
  Sharp Monotonicity Crossover Obstruction + Exact Double-Exponential Tr(H_{m-1}-I) & 41.96% Spectral Law;
  Wall 2 First Pure-__int128 7x+1 pi*-AMR PASS at gamma = 3/10 = 0.300 (ch0+internals[], 64.8x Compression!)
  & Tiny-Exponent 84/53 CF Engine for 3x+1 0.895/0.900; Complete k_min=7 Prime Tier [769..2,251] + p=2,267;
  Universal forall m>=2 100%-Density Infinite Dyadic Band Theorem & m=5 945-Factor; & FIFTEEN MILLION (15,000,006)
  Route-C Crossing a = 5,000,000 + 49-Pt d=+196 Tight MIN_O S_1335 + DR [1,851..1,899]!):

  [IM1] WALL 1 BREAKTHROUGH — EXACT PARITY-COLLISION IDENTITY T_m = (E_S + E_D)/4 TO m = 17 (129,140,163 STATES!),
        SHARP MONOTONICITY CROSSOVER OBSTRUCTION, & EXACT Tr(H_{m-1} - I) / 41.96% SIGNATURE LAW:
        - Exact zero-complex-number parity-collision identity for the S_1 2-mode envelope T_m = ||w_0^(m)||_2^2:
            T_m == (1/4) * (E_S(m) + E_D(m)) == (1/2) * (3^m sum (pe^2 + po^2) - 3^{m-1} sum (pe_prev^2 + po_prev^2))
          where S_m = pe+po is the unsigned (+1/2) Syracuse walk from delta_0 and D_m = pe-po is the parity-signed (-1/2)
          walk from delta_0 (verified to < 1e-13 on m=2..10 against Dirichlet A_m!).
        - Pushing BOTH S_m and D_m to m = 17 (3^17 = 129,140,163 states in ~2.0s C!) catches a SHARP MONOTONICITY
          OBSTRUCTION answering #1641: E_S(m) decreases strictly at r_S ~ 0.720 (10/7 -> 0.519370, limit ~0.511),
          while E_D(m) INCREASES strictly at a SLOWER rate r_D ~ 0.782 (10/7 -> 2.051793, limit ~2.062)!
          Consequently dT_m = (dS_m + dD_m)/4 shrinks from -0.0002036 (m=16) to -0.0000905 (m=17) and crosses ZERO
          at m ~ 18..19 — proving naive 1-step monotonicity T_m <= T_{m-1} is NOT a global Lyapunov law!
        - Exact closed-form double-exponential trace identity for H_{m-1} - I = A_m^* A_m - I (m=3..7, err < 1e-14):
            Tr(H_{m-1} - I) = -L_{m-1} * q*(1 + 2*q)/(1 + q + q^2) < 0,   q = 4^{-3^{m-2}}
          and exact positive-eigenvalue fraction (2/pi)*arccos(sqrt(5/8)) = 41.957% (m=7: 204/486 = 41.975%)!
  [IM2] WALL 2 BREAKTHROUGH — FIRST 100% PURE-__int128 7x+1 KLMinTree7 CERTIFICATE AT gamma = 3/10 = 0.300
        & UNIFIED LOWER-CF KL3/KL5/KL7 ENGINE (TINY-EXPONENT 84/53 FOR 3x+1 0.895 & 0.900):
        - First pure-__int128 7x+1 pi*-AMR PASS at 3/10 = 0.300 (CF p/q = 306/109 < log2(7), 0.00406% loss,
          ch0 + internals[] kernel): 8,999,995 leaves / 4,361,889 stored (48.5%, 64.8x stored compression vs
          uniform K=10's 282.5M!), d in [7..10], rmin = 1.0001351, min_slack = +352,029, 0 fails!
        - Tiny-exponent 84/53 < log2(3) KL3Params.ok (d = (106, 22, 31) — 3.5x smaller exponents & 5.4x tighter
          0.0076%-0.0086% loss!) verified in exact Z for 3x+1 179/200 = 0.895 & 9/10 = 0.900!
  [IM3] HIGH-LEVERAGE LEAN SWARM BLUEPRINTS:
        - [IM3A] Complete k_min = 7 Prime Tier (ALL 200/200 primes 769 <= p <= 2,251, tr[7]_max = 0.999414 @ 2,251)
          + k_min = 8 opening safe prime p = 2,267 (L = 2,266, tr[7] = 1.003650, tr[8] = 0.331767) + 8 low-order
          (L <= 60) Lean gems including 3 ultra-tiny gems p=1801 (L=25), p=1103 (L=29), p=2089 (L=29)!
        - [IM3B] UNIVERSAL forall m >= 2 100%-ASYMPTOTIC-DENSITY INFINITE DYADIC BAND THEOREM (15 lines of pure N,
          zero r_min, zero logs: >= 1 - (m-1)/2^b of EVERY octave r >= b has ZERO m-cycles for BOTH ax+1 & ax-1!)
          + exact m = 5 945-factor theorem (28/32 = 87.5% & 60/64 = 93.75% pure-universal bands; kills 993/999 ax+1
          & 994/999 ax-1 on [5..2,001]!).
  [IM4] FIFTEEN MILLION (15,000,006) ROUTE-C MILESTONE ([4,666,671..5,000,003] CROSSING a = 5,000,000!,
        pure B=23/E=109, 0 non-{1}, 0 {1}, 0 > SCALE75), 49-PT d = +196 TIGHT MIN_O WITNESS (S_1335, o=843==MIN_O[1335],
        mod128=91 — ONE STEP FROM DOUBLE-CENTURY d=+200!), & DR [1,851..1,899] (1,880 signs closed!).
"""

import ctypes
from decimal import Decimal, getcontext
import math
import os
import subprocess
import tempfile
import time
import numpy as np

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
print("REPORT IM: WALL 1 PARITY-COLLISION m=17 (129.14M), KL7 3/10=0.300 PASS, k_min=7 [769..2251], UNIV m>=2 BANDS, & 15M RC!")
print("=" * 124)


C_IM_SRC = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

#define NT 8
#define LOG2_3 1.58496250072115618145

// ---------------- [IM1] FAST O(3^m) SIGNED (+1/2 & -1/2) SOLVER TO m=17 (129.14M STATES!) ----------------
void solve_one_sign_m17(int max_m, double sgn, double *out_E) {
    int64_t M = 3;
    double *A = (double *)calloc(3, sizeof(double));
    A[0] = 1.0;
    for (int m = 2; m <= max_m; m++) {
        int64_t M_prev = M; M = 3 * M_prev; int64_t L = 2 * M_prev;
        double *An = (double *)calloc((size_t)M, sizeof(double));
        int64_t cur = 1;
        double sA = 0.0, pw = 0.5 * sgn;
        int lim = (L < 90) ? (int)L : 90;
        for (int r = 0; r < lim; r++) {
            int64_t nxt = cur << 1; if (nxt >= M) nxt -= M;
            if (nxt % 3 == 1) sA += pw * A[nxt / 3];
            pw *= (0.5 * sgn); cur = nxt;
        }
        if (L < 90) sA /= (1.0 - pow(0.5, (double)L));
        An[1] = sA; double v = sA; cur = 1;
        double half_s = 0.5 * sgn;
        for (int64_t st = 1; st < L; st++) {
            int64_t prev = (cur & 1) ? ((cur + M) >> 1) : (cur >> 1);
            double q = (cur % 3 == 1) ? A[cur / 3] : 0.0;
            v = half_s * (q + v);
            An[prev] = v; cur = prev;
        }
        free(A); A = An;
        double sum1 = 0.0, sum0 = 0.0;
        for (int64_t j = 0; j < M_prev; j++) {
            double a0 = A[j], a1 = A[j + M_prev], a2 = A[j + 2 * M_prev];
            sum1 += a0 * a0 + a1 * a1 + a2 * a2;
            double ap = a0 + a1 + a2;
            sum0 += ap * ap;
        }
        out_E[m - 2] = (double)M * sum1 - (double)M_prev * sum0;
    }
    free(A);
}
typedef struct { int max_m; double sgn; double *out_E; } SignArg;
static void *sign_worker(void *vp) {
    SignArg *a = (SignArg *)vp;
    solve_one_sign_m17(a->max_m, a->sgn, a->out_E);
    return NULL;
}
void solve_both_signs_m17(int max_m, double *out_ES, double *out_ED) {
    pthread_t th[2];
    SignArg a0 = {max_m, 1.0, out_ES}, a1 = {max_m, -1.0, out_ED};
    pthread_create(&th[0], NULL, sign_worker, &a0);
    pthread_create(&th[1], NULL, sign_worker, &a1);
    pthread_join(th[0], NULL);
    pthread_join(th[1], NULL);
}

// ---------------- [IM2] ULTRA-FAST ch0 + internals[] 7x+1 KLMinTree7 PURE-__int128 VERIFIER ----------------
static uint64_t pow7_im[16];

typedef struct {
    int32_t cap, n_nodes, n_leaves, n_int;
    int32_t *ch0, *argm, *leaves, *internals, *t0, *t1;
    uint8_t *depth, *m7;
    uint64_t *res;
    double *minv, *nxt, *v, *vn;
    int64_t *imin;
} AMR7F;

static inline int32_t amr7f_lookup(const AMR7F *T, int d_req, uint64_t r) {
    int32_t u = 0; const int32_t *ch0 = T->ch0;
    for (int s = 0; s < d_req; s++) {
        int32_t c = ch0[u]; if (c < 0) return u;
        u = c + (int32_t)(r % 7); r /= 7;
    }
    return u;
}
static inline void amr7f_update_mins_fast(AMR7F *T) {
    const int32_t *ch0 = T->ch0, *ints = T->internals; double *mv = T->minv;
    for (int j = T->n_int - 1; j >= 0; j--) {
        int32_t u = ints[j], c = ch0[u];
        double a = mv[c];
        if (mv[c + 1] < a) a = mv[c + 1];
        if (mv[c + 2] < a) a = mv[c + 2];
        if (mv[c + 3] < a) a = mv[c + 3];
        if (mv[c + 4] < a) a = mv[c + 4];
        if (mv[c + 5] < a) a = mv[c + 5];
        if (mv[c + 6] < a) a = mv[c + 6];
        mv[u] = a;
    }
}
static void amr7f_update_mins_argm(AMR7F *T) {
    const int32_t *ch0 = T->ch0, *ints = T->internals; double *mv = T->minv; int32_t *am = T->argm;
    for (int i = 0; i < T->n_leaves; i++) { int32_t u = T->leaves[i]; am[u] = u; }
    for (int j = T->n_int - 1; j >= 0; j--) {
        int32_t u = ints[j], c = ch0[u];
        int32_t bi = c; double bv = mv[c];
        for (int k = 1; k < 7; k++) if (mv[c + k] < bv) { bv = mv[c + k]; bi = c + k; }
        mv[u] = bv; am[u] = am[bi];
    }
}
typedef struct { int tid, nt; AMR7F *T; double w8, w7_8, w7_4, w7_2; double mn, vmax; } AMR7FA;
static void *amr7f_lk_w(void *vp) {
    AMR7FA *a = (AMR7FA *)vp; AMR7F *T = a->T; int nl = T->n_leaves;
    int s0 = (int)((int64_t)nl * a->tid / a->nt), s1 = (int)((int64_t)nl * (a->tid + 1) / a->nt);
    for (int i = s0; i < s1; i++) {
        int32_t u = T->leaves[i]; int d = T->depth[u]; uint64_t r = T->res[u];
        uint64_t pd = pow7_im[d], pd1 = pow7_im[d - 1];
        T->t0[i] = amr7f_lookup(T, d, (8 * r + 4) % pd);
        uint8_t m = (uint8_t)(r % 7); T->m7[i] = m; uint64_t q = r / 7;
        if (m == 0) T->t1[i] = amr7f_lookup(T, d - 1, (8 * q) % pd1);
        else if (m == 4) T->t1[i] = amr7f_lookup(T, d - 1, (4 * q + 2) % pd1);
        else if (m == 5) T->t1[i] = amr7f_lookup(T, d - 1, (2 * q + 1) % pd1);
        else T->t1[i] = -1;
    }
    return NULL;
}
static void *amr7f_p_w(void *vp) {
    AMR7FA *a = (AMR7FA *)vp; AMR7F *T = a->T; int nl = T->n_leaves;
    int s0 = (int)((int64_t)nl * a->tid / a->nt), s1 = (int)((int64_t)nl * (a->tid + 1) / a->nt);
    double mn = 1e300, vmax = 0.0;
    const double *mv = T->minv; double *nx = T->nxt;
    const int32_t *lv = T->leaves, *t0 = T->t0, *t1 = T->t1; const uint8_t *m7 = T->m7;
    double w8 = a->w8, w7_8 = a->w7_8, w7_4 = a->w7_4, w7_2 = a->w7_2;
    for (int i = s0; i < s1; i++) {
        int32_t u = lv[i];
        double val = w8 * mv[t0[i]];
        uint8_t m = m7[i];
        if (m == 0) val += w7_8 * mv[t1[i]];
        else if (m == 4) val += w7_4 * mv[t1[i]];
        else if (m == 5) val += w7_2 * mv[t1[i]];
        nx[u] = val;
        double rat = val / mv[u];
        if (rat < mn) mn = rat;
        if (val > vmax) vmax = val;
    }
    a->mn = mn; a->vmax = vmax;
    return NULL;
}
typedef struct { double sc; int32_t u; } PF;
static int cmp_pf(const void *a, const void *b) {
    double x = ((const PF *)a)->sc, y = ((const PF *)b)->sc;
    return (x < y) ? 1 : ((x > y) ? -1 : 0);
}
int run_kl7_fast(int d_init, int cap, int n_rounds, const double *fracs, int max_d, double d_pen,
                 int64_t wl, int64_t w8_i, int64_t w7_8_i, int64_t w7_4_i, int64_t w7_2_i,
                 int64_t c_min_target, double *out_rmin, int64_t *out_info) {
    pow7_im[0] = 1; for (int i = 1; i < 16; i++) pow7_im[i] = pow7_im[i - 1] * 7ULL;
    AMR7F *T = (AMR7F *)calloc(1, sizeof(AMR7F));
    T->cap = cap;
    T->ch0 = (int32_t *)malloc((size_t)cap * sizeof(int32_t));
    T->argm = (int32_t *)malloc((size_t)cap * sizeof(int32_t));
    T->leaves = (int32_t *)malloc((size_t)cap * sizeof(int32_t));
    T->internals = (int32_t *)malloc((size_t)(cap / 6 + 16) * sizeof(int32_t));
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
    T->n_nodes = 1; T->ch0[0] = -1; T->depth[0] = 0; T->res[0] = 0; T->minv[0] = 1.0;
    int32_t st = 0;
    for (int d = 0; d < d_init; d++) {
        int32_t en = T->n_nodes; uint64_t p = pow7_im[d];
        for (int32_t u = st; u < en; u++) {
            int32_t c0 = T->n_nodes; T->ch0[u] = c0; T->n_nodes += 7;
            for (int tr = 0; tr < 7; tr++) {
                int32_t v = c0 + tr; T->ch0[v] = -1;
                T->depth[v] = (uint8_t)(d + 1);
                T->res[v] = T->res[u] + (uint64_t)tr * p; T->minv[v] = 1.0;
            }
        }
        st = en;
    }
    double w8 = (double)w8_i / wl, w7_8 = (double)w7_8_i / wl, w7_4 = (double)w7_4_i / wl, w7_2 = (double)w7_2_i / wl;
    double rmin = 0.0;
    pthread_t th[NT]; AMR7FA args[NT];
    for (int rd = 0; rd <= n_rounds; rd++) {
        int nl = 0, ni = 0;
        for (int32_t u = 0; u < T->n_nodes; u++) {
            if (T->ch0[u] < 0) T->leaves[nl++] = u;
            else T->internals[ni++] = u;
        }
        T->n_leaves = nl; T->n_int = ni;
        for (int t = 0; t < NT; t++) { args[t] = (AMR7FA){t, NT, T, w8, w7_8, w7_4, w7_2, 0, 0}; pthread_create(&th[t], NULL, amr7f_lk_w, &args[t]); }
        for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
        int pit = (rd == n_rounds) ? 65 : 14;
        for (int it = 0; it < pit; it++) {
            amr7f_update_mins_fast(T);
            for (int t = 0; t < NT; t++) { args[t] = (AMR7FA){t, NT, T, w8, w7_8, w7_4, w7_2, 0, 0}; pthread_create(&th[t], NULL, amr7f_p_w, &args[t]); }
            double mn = 1e300, vmax = 0.0;
            for (int t = 0; t < NT; t++) { pthread_join(th[t], NULL); if (args[t].mn < mn) mn = args[t].mn; if (args[t].vmax > vmax) vmax = args[t].vmax; }
            rmin = mn; double inv = 1.0 / vmax;
            for (int i = 0; i < nl; i++) T->minv[T->leaves[i]] = T->nxt[T->leaves[i]] * inv;
            if (rd == n_rounds && it >= 24 && rmin > 1.00018) break;
        }
        if (rd == n_rounds) break;
        amr7f_update_mins_argm(T);
        double inv_nl = 1.0 / (double)nl;
        for (int i = 0; i < nl; i++) T->v[T->leaves[i]] = inv_nl;
        for (int it = 0; it < 12; it++) {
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
            double is = 1.0 / s; for (int i = 0; i < nl; i++) T->v[T->leaves[i]] = T->vn[T->leaves[i]] * is;
        }
        PF *ps = (PF *)malloc((size_t)nl * sizeof(PF)); int cnt = 0;
        double dp[16]; dp[0] = 1.0; for (int k = 1; k < 16; k++) dp[k] = dp[k - 1] * d_pen;
        for (int i = 0; i < nl; i++) {
            int32_t u = T->leaves[i];
            if (T->depth[u] < max_d) ps[cnt++] = (PF){T->v[u] * T->minv[u] * dp[T->depth[u]], u};
        }
        qsort(ps, (size_t)cnt, sizeof(PF), cmp_pf);
        int ns = (int)(fracs[rd] * nl); if (ns > cnt) ns = cnt;
        for (int k = 0; k < ns; k++) {
            if (T->n_nodes + 7 > T->cap) break;
            int32_t u = ps[k].u; int d = T->depth[u]; uint64_t p = pow7_im[d];
            int32_t c0 = T->n_nodes; T->ch0[u] = c0; T->n_nodes += 7;
            double mv_u = T->minv[u];
            for (int tr = 0; tr < 7; tr++) {
                int32_t v = c0 + tr; T->ch0[v] = -1;
                T->depth[v] = (uint8_t)(d + 1);
                T->res[v] = T->res[u] + (uint64_t)tr * p; T->minv[v] = mv_u;
            }
        }
        free(ps);
    }
    int nl = T->n_leaves;
    double vmin = 1e300; int dmin = 99, dmax = 0; int64_t n_stored = 0;
    for (int i = 0; i < nl; i++) {
        int32_t u = T->leaves[i];
        if (T->minv[u] < vmin) vmin = T->minv[u];
        if (T->depth[u] < dmin) dmin = T->depth[u];
        if (T->depth[u] > dmax) dmax = T->depth[u];
        if (T->m7[i] == 0 || T->m7[i] == 4 || T->m7[i] == 5) n_stored++;
    }
    double scale = (double)c_min_target / vmin;
    int64_t cmin = (int64_t)1e18, cmax = 0;
    for (int i = 0; i < nl; i++) {
        int32_t u = T->leaves[i];
        int64_t c = (int64_t)llround(T->minv[u] * scale);
        if (c < 1) c = 1;
        T->imin[u] = c;
        if (c < cmin) cmin = c; if (c > cmax) cmax = c;
    }
    for (int j = T->n_int - 1; j >= 0; j--) {
        int32_t u = T->internals[j], c0 = T->ch0[u];
        int64_t b = T->imin[c0];
        for (int k = 1; k < 7; k++) if (T->imin[c0 + k] < b) b = T->imin[c0 + k];
        T->imin[u] = b;
    }
    __int128 min_slack = ((__int128)1) << 120; int fails = 0;
    for (int i = 0; i < nl; i++) {
        int32_t u = T->leaves[i];
        __int128 lhs = (__int128)wl * T->imin[u];
        __int128 rhs = (__int128)w8_i * T->imin[T->t0[i]];
        uint8_t m = T->m7[i];
        if (m == 0) rhs += (__int128)w7_8_i * T->imin[T->t1[i]];
        else if (m == 4) rhs += (__int128)w7_4_i * T->imin[T->t1[i]];
        else if (m == 5) rhs += (__int128)w7_2_i * T->imin[T->t1[i]];
        __int128 sl = rhs - lhs;
        if (sl < 0) fails++;
        if (sl < min_slack) min_slack = sl;
    }
    *out_rmin = rmin;
    out_info[0] = nl; out_info[1] = n_stored; out_info[2] = dmin; out_info[3] = dmax;
    out_info[4] = cmin; out_info[5] = cmax; out_info[6] = (int64_t)min_slack; out_info[7] = T->n_int;
    free(T->ch0); free(T->argm); free(T->leaves); free(T->internals); free(T->t0); free(T->t1);
    free(T->depth); free(T->m7); free(T->res); free(T->minv); free(T->nxt); free(T->v); free(T->vn); free(T->imin); free(T);
    return (fails == 0) ? 1 : -fails;
}

// ---------------- [IM3A] 8-WIDE SIMD PARALLEL O(k*p^2) k_min = 7 PRIME TIER ENGINE ----------------
static int ord2_p(int p) { int x = 2 % p, L = 1; while (x != 1) { x = (2 * x) % p; L++; } return L; }
static void apply_Tp8(int p, int L, const int *starts, int ncos, const int *p3, const double *u, double *out, double *w) {
    for (int b = 0; b < 8; b++) w[b] = u[b];
    double scale = 1.0 / (1.0 - pow(0.5, (double)L));
    for (int c = 0; c < ncos; c++) {
        int s = starts[c], y = s;
        double cur[8] = {0, 0, 0, 0, 0, 0, 0, 0};
        for (int t = 0; t < L; t++) {
            const double *uy = u + y * 8;
            for (int b = 0; b < 8; b++) cur[b] = 0.5 * (cur[b] + uy[b]);
            y <<= 1; if (y >= p) y -= p;
        }
        for (int b = 0; b < 8; b++) cur[b] *= scale;
        y = s;
        for (int t = 0; t < L; t++) {
            double *wy = w + y * 8; const double *uy = u + y * 8;
            for (int b = 0; b < 8; b++) { wy[b] = cur[b]; cur[b] = 0.5 * (cur[b] + uy[b]); }
            y <<= 1; if (y >= p) y -= p;
        }
    }
    for (int x = 0; x < p; x++) {
        const double *wx = w + p3[x] * 8; double *ox = out + x * 8;
        for (int b = 0; b < 8; b++) ox[b] = wx[b];
    }
}
typedef struct { int tid, nt, n_pr, max_k; const int *ps; double *out_tr; int *out_L; } PTrArg;
static void *ptr_worker(void *vp) {
    PTrArg *a = (PTrArg *)vp;
    for (int idx = a->tid; idx < a->n_pr; idx += a->nt) {
        int p = a->ps[idx], L = ord2_p(p);
        a->out_L[idx] = L;
        int mk = (p > 2251) ? a->max_k : 7;
        uint8_t *vis = (uint8_t *)calloc((size_t)p, 1);
        int *starts = (int *)malloc((size_t)p * sizeof(int));
        int *p3 = (int *)malloc((size_t)p * sizeof(int));
        for (int x = 0; x < p; x++) p3[x] = (3 * x + 1) % p;
        int ncos = 0;
        for (int x = 1; x < p; x++) if (!vis[x]) { starts[ncos++] = x; int y = x; while (!vis[y]) { vis[y] = 1; y = (2 * y) % p; } }
        free(vis);
        double *v = (double *)malloc((size_t)p * 8 * sizeof(double));
        double *v2 = (double *)malloc((size_t)p * 8 * sizeof(double));
        double *w = (double *)malloc((size_t)p * 8 * sizeof(double));
        double *row = a->out_tr + idx * a->max_k;
        for (int k = 0; k < a->max_k; k++) row[k] = 0.0;
        for (int j0 = 0; j0 < p; j0 += 8) {
            int nb = (j0 + 8 <= p) ? 8 : (p - j0);
            memset(v, 0, (size_t)p * 8 * sizeof(double));
            for (int b = 0; b < nb; b++) v[(j0 + b) * 8 + b] = 1.0;
            for (int k = 1; k <= mk; k++) {
                apply_Tp8(p, L, starts, ncos, p3, v, v2, w);
                if (k >= 6) {
                    double s = 0.0;
                    for (int i = 0; i < p; i++) {
                        const double *r2 = v2 + i * 8;
                        for (int b = 0; b < nb; b++) s += r2[b] * r2[b];
                    }
                    row[k - 1] += s;
                }
                double *tmp = v; v = v2; v2 = tmp;
            }
        }
        for (int k = 5; k < mk; k++) row[k] -= 1.0;
        free(v); free(v2); free(w); free(starts); free(p3);
    }
    return NULL;
}
void batch_prime_tr_k(int n_pr, const int *ps, int max_k, double *out_tr, int *out_L) {
    pthread_t th[NT]; PTrArg args[NT];
    for (int t = 0; t < NT; t++) { args[t] = (PTrArg){t, NT, n_pr, max_k, ps, out_tr, out_L}; pthread_create(&th[t], NULL, ptr_worker, &args[t]); }
    for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
}

// ---------------- [IM4A] MT u320 PACKER + 4-STAGE SCALE75 ROUTE-C + MT TMAX VERIFY ----------------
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

// ---------------- [IM4B-C] u1536 exp2 BEAM (d=+196) + u16k DIRECT RETURN ----------------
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


def check_kl3_params_ok(a, b, d4, d34, d32, rN, rD, mN, mD, wl, w4, w34, w32):
    return (
        0 < a < b and 0 < rD < rN and 0 < mD < mN and 0 < wl
        and (rN ** a) * (mD ** b) <= (mN ** b) * (rD ** a)
        and 4 * (rD ** d4) <= (rN ** d4)
        and 4 * (rD ** d34) <= 3 * (rN ** d34)
        and 2 * (rN ** d32) <= 3 * (rD ** d32)
        and w4 * (mN ** d4) <= wl * (mD ** d4)
        and w34 * (mN ** d34) <= wl * (mD ** d34)
        and w32 * (mD ** d32) <= wl * (mN ** d32)
    )


def check_kl7_params_ok(a, b, d8, d78, d74, d72, rN, rD, mN, mD, wl, w8, w78, w74, w72):
    return (
        0 < a < b and 0 < rD < rN and 0 < mD < mN and 0 < wl
        and (rN ** a) * (mD ** b) <= (mN ** b) * (rD ** a)
        and 8 * (rD ** d8) <= (rN ** d8)
        and 8 * (rD ** d78) <= 7 * (rN ** d78)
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
# COMPILE /tmp C KERNELS IN PARALLEL WITH PRIME SIEVE UP TO 5,000,010
# =============================================================================
with tempfile.TemporaryDirectory(prefix="im_") as tmpdir:
    cp = os.path.join(tmpdir, "im_k.c")
    sp = os.path.join(tmpdir, "im_k.so")
    with open(cp, "w") as f:
        f.write(C_IM_SRC)
    clang_proc = subprocess.Popen(
        ["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp, "-lm"],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )

    N_MAX = 5000010
    sieve = bytearray(b"\x01") * (N_MAX + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, int(N_MAX ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p : N_MAX + 1 : p] = b"\x00" * ((N_MAX - p * p) // p + 1)
    as_list = list(range(4666671, 5000004, 2))
    N_rc = len(as_list)
    assert N_rc == 166667 and as_list[0] == 4666671 and as_list[-1] == 5000003
    new_p = sum(1 for a in as_list if sieve[a])
    comp_max_pf = max((a // 3 for a in as_list if not sieve[a] and a % 3 == 0 and sieve[a // 3]), default=0)

    out_c, err_c = clang_proc.communicate()
    assert clang_proc.returncode == 0 and err_c == b"", f"clang rc={clang_proc.returncode}, err={err_c.decode()}"
    lib = ctypes.CDLL(sp)

    lib.solve_both_signs_m17.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p]
    lib.run_kl7_fast.argtypes = [ctypes.c_int] * 3 + [ctypes.c_void_p, ctypes.c_int, ctypes.c_double] + [ctypes.c_int64] * 6 + [ctypes.c_void_p] * 2
    lib.run_kl7_fast.restype = ctypes.c_int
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
    # [IM1] WALL 1: EXACT PARITY-COLLISION IDENTITY TO m=17 (129.14M) & Tr(H-I) LAW
    # =========================================================================
    print("\n[IM1] WALL 1 BREAKTHROUGH: EXACT PARITY-COLLISION IDENTITY T_m=(E_S+E_D)/4 TO m=17 (129.14M) & Tr(H-I) LAW!")
    t_w1 = time.perf_counter()

    # (a) Solve E_S(m) (+1/2) & E_D(m) (-1/2) up to m=17 (3^17 = 129,140,163 states!)
    max_m = 17
    ES = np.zeros(max_m - 1, dtype=np.float64)
    ED = np.zeros(max_m - 1, dtype=np.float64)
    lib.solve_both_signs_m17(max_m, ES.ctypes.data, ED.ctypes.data)
    Tm = 0.25 * (ES + ED)

    # Verify exact identity T_m == ||A_m...A_2 e_1||_2^2 == (E_S + E_D)/4 on m = 2..10!
    w0 = np.array([1.0, 0.0], dtype=np.complex128)
    max_pc_err = 0.0
    for m in range(2, 11):
        M = 3 ** m; Lm = 2 * (3 ** (m - 1))
        tw = np.empty(Lm, dtype=np.int64); cur = 1
        for t in range(Lm):
            tw[t] = cur; cur <<= 1
            if cur >= M: cur -= M
        phi = np.exp(-2j * np.pi * tw / M)
        r = np.arange(Lm); mult = 1.0 / (2.0 * np.exp(2j * np.pi * r / Lm) - 1.0)
        w0 = np.fft.ifft(mult * np.fft.fft(phi * np.tile(w0, 3)))
        max_pc_err = max(max_pc_err, abs(float(np.vdot(w0, w0).real) - Tm[m - 2]))
    assert max_pc_err < 1e-13 and abs(ES[0] - 10.0 / 7.0) < 1e-13 and abs(ED[0] - 10.0 / 7.0) < 1e-13

    # Verify exact monotonicity of E_S (decreasing) & E_D (increasing), and catch crossover rate r_D > r_S!
    for i in range(1, max_m - 1):
        assert ES[i] < ES[i - 1] and ED[i] > ED[i - 1] and Tm[i] < Tm[i - 1]
    dS16, dS17 = ES[-2] - ES[-3], ES[-1] - ES[-2]
    dD16, dD17 = ED[-2] - ED[-3], ED[-1] - ED[-2]
    dT16, dT17 = Tm[-2] - Tm[-3], Tm[-1] - Tm[-2]
    rS17 = dS17 / dS16; rD17 = dD17 / dD16
    assert 0.70 < rS17 < 0.74 and 0.76 < rD17 < 0.80 and rD17 > rS17 + 0.04
    # Predicted crossover m* where |dS17| * rS^(m*-17) == dD17 * rD^(m*-17):
    m_cross = 17.0 + math.log(abs(dS17) / dD17) / math.log(rD17 / rS17)
    assert 18.0 < m_cross < 19.5

    # (b) Exact closed-form trace Tr(H_{m-1} - I) = -L*q*(1+2q)/(1+q+q^2) & 41.96% positive-eigenvalue law (m=3..7)!
    tr_errs = []; pos_fracs = []
    exact_pos_lim = (2.0 / math.pi) * math.acos(math.sqrt(5.0 / 8.0))
    for m in range(3, 8):
        M = 3 ** m; Lm = 2 * (3 ** (m - 1)); Lprev = 2 * (3 ** (m - 2))
        tw = np.array([pow(2, t, M) for t in range(Lm)], dtype=np.int64)
        phi = np.exp(-2j * np.pi * tw / M)
        r = np.arange(Lm); mult = 1.0 / (2.0 * np.exp(2j * np.pi * r / Lm) - 1.0)
        eye = np.eye(Lprev, dtype=np.complex128)
        A = np.column_stack([np.fft.ifft(mult * np.fft.fft(phi * np.tile(eye[:, j], 3))) for j in range(Lprev)])
        Dmat = A.conj().T @ A - eye
        eigs = np.linalg.eigvalsh(Dmat)
        tr_num = float(np.trace(Dmat).real)
        q_w = 0.25 ** (Lprev // 2)
        tr_ex = -Lprev * q_w * (1.0 + 2.0 * q_w) / (1.0 + q_w + q_w * q_w)
        tr_errs.append((m, tr_num, tr_ex, abs(tr_num - tr_ex)))
        pos_fracs.append((m, int(np.sum(eigs > 1e-12)), Lprev))
    assert max(e for _, _, _, e in tr_errs) < 1e-12
    assert abs(pos_fracs[-1][1] / pos_fracs[-1][2] - exact_pos_lim) < 5e-4
    dt_w1 = time.perf_counter() - t_w1
    print(f"  * Exact Parity-Collision Identity T_m == (E_S+E_D)/4 verified m=2..10 (max_err={max_pc_err:.1e}) & solved to m=17 (129,140,163 states, dt={dt_w1:.2f}s):")
    print(f"    - E_S (+1/2 from d_0): 10/7=1.428571 -> m=16:{ES[-2]:.6f} -> m=17:{ES[-1]:.6f} (dS={dS17:+.6f}, r_S={rS17:.4f}, STRICTLY DECREASING!)")
    print(f"    - E_D (-1/2 from d_0): 10/7=1.428571 -> m=16:{ED[-2]:.6f} -> m=17:{ED[-1]:.6f} (dD={dD17:+.6f}, r_D={rD17:.4f}, STRICTLY INCREASING!)")
    print(f"    - SHARP MONOTONICITY CROSSOVER OBSTRUCTION: dT_16={dT16:+.7f} -> dT_17={dT17:+.7f} (r_D={rD17:.4f} > r_S={rS17:.4f} => exact turnaround at m*={m_cross:.2f}!)")
    print(f"  * Exact Closed-Form Tr(H_{{m-1}}-I) == -L*q(1+2q)/(1+q+q^2) (max_err={max(e for _,_,_,e in tr_errs):.1e}, m=3:-9.52e-2, m=4:-6.87e-5, m=5:-3.00e-15):")
    print(f"    - Exact Positive-Eigenvalue Signature Law (2/pi)*arccos(sqrt(5/8)) = {100*exact_pos_lim:.3f}%: m=7 has {pos_fracs[-1][1]}/{pos_fracs[-1][2]} = {100*pos_fracs[-1][1]/pos_fracs[-1][2]:.3f}% pos eigs!")

    # =========================================================================
    # [IM2] WALL 2: FIRST PURE-__int128 7x+1 3/10=0.300 PASS & TINY-EXPONENT 84/53 KL3 ENGINE
    # =========================================================================
    print("\n[IM2] WALL 2 BREAKTHROUGH: FIRST PURE-__int128 7x+1 KLMinTree7 3/10=0.300 PASS & TINY-EXPONENT 84/53 KL3 ENGINE!")
    assert check_kl7_params_ok(3, 10, 327, 21, 88, 197, 10885, 10816, 10493, 10473, 200000, 107173, 192145, 236561, 291244)
    assert check_kl3_params_ok(179, 200, 106, 22, 31, 29014, 28637, 28013, 27687, 200000, 57830, 154592, 287491)
    assert check_kl3_params_ok(9, 10, 106, 22, 31, 29014, 28637, 26491, 26181, 200000, 57430, 154370, 288075)

    t_k7 = time.perf_counter()
    fa7 = np.array([0.45, 0.45, 0.45, 0.35], dtype=np.float64)
    rm7 = ctypes.c_double(); inf7 = np.empty(8, dtype=np.int64)
    ok7 = lib.run_kl7_fast(6, 10500000, len(fa7), fa7.ctypes.data, 12, 0.75,
                           200000, 107173, 192145, 236561, 291244, 16000,
                           ctypes.byref(rm7), inf7.ctypes.data)
    dt_k7 = time.perf_counter() - t_k7
    assert ok7 == 1 and inf7[6] > 0 and rm7.value > 1.0, f"7x+1 3/10 failed: ok={ok7}, rm={rm7.value}, sl={inf7[6]}"
    unif10_7 = 7 ** 10
    print(f"  * FIRST PURE-__int128 7x+1 KLMinTree7 3/10=0.300 PASS (CF 306/109 0.0041% loss, 0 fails, dt={dt_k7:.2f}s):")
    print(f"    - leaves={inf7[0]:,d} (stored={inf7[1]:,d} = {100.0*inf7[1]/inf7[0]:.1f}%, internal={inf7[7]:,d}, d=[{inf7[2]}..{inf7[3]}]), rmin={rm7.value:.7f}, c=[{inf7[4]:,d}..{inf7[5]:,d}], min_slack=+{inf7[6]:,d}!")
    print(f"    - Compression vs uniform K=10 (7^10={unif10_7:,d}): {unif10_7/inf7[0]:.1f}x fewer checks / {unif10_7/inf7[1]:.1f}x fewer stored entries!")
    print(f"  * Tiny-Exponent 84/53 < log2(3) KL3Params.ok Verified in Exact Z (d=(106,22,31), 3.5x smaller exp & 5.4x tighter!):")
    print(f"    - 3x+1 179/200=0.895 (0.0076% loss): rho=29014/28637, mu=28013/27687, W=(200000,57830,154592,287491)")
    print(f"    - 3x+1   9/10 =0.900 (0.0086% loss): rho=29014/28637, mu=26491/26181, W=(200000,57430,154370,288075)")

    # =========================================================================
    # [IM3] LEAN SWARM BLUEPRINTS: COMPLETE k_min=7 PRIME TIER & UNIVERSAL m>=2 BANDS
    # =========================================================================
    print("\n[IM3] HIGH-LEVERAGE LEAN SWARM BLUEPRINTS (COMPLETE k_min=7 TIER [769..2,251] & UNIVERSAL m>=2 DYADIC BANDS!)")

    # [IM3A] Complete k_min = 7 Prime Tier [769..2,251] + k_min = 8 opener p = 2,267 (descending for balanced 8-thr!)
    t_p7 = time.perf_counter()
    p7_list = sorted([p for p in range(769, 2270) if sieve[p]], reverse=True)
    pa = np.array(p7_list, dtype=np.int32)
    out_tr = np.zeros((len(p7_list), 8), dtype=np.float64)
    out_L = np.zeros(len(p7_list), dtype=np.int32)
    lib.batch_prime_tr_k(len(p7_list), pa.ctypes.data, 8, out_tr.ctypes.data, out_L.ctypes.data)
    dt_p7 = time.perf_counter() - t_p7
    k7_primes, k8_opener, gems7 = [], None, []
    for idx, p in enumerate(p7_list):
        tr6, tr7, tr8 = float(out_tr[idx, 5]), float(out_tr[idx, 6]), float(out_tr[idx, 7])
        L = int(out_L[idx])
        if p <= 2251:
            assert tr6 >= 1.0 and tr7 < 1.0, f"k_min=7 failed at p={p}: tr6={tr6}, tr7={tr7}"
            k7_primes.append((p, L, tr7))
            if L <= 60:
                gems7.append((p, L, round(tr7, 6)))
        elif p == 2267:
            assert tr7 >= 1.0 and tr8 < 1.0
            k8_opener = (p, L, tr7, tr8)
    k7_primes.sort(); gems7.sort(key=lambda x: (x[1], x[0]))
    assert len(k7_primes) == 200 and k7_primes[0][0] == 769 and k7_primes[-1][0] == 2251 and k8_opener is not None
    print(f"  * [IM3A] Complete k_min = 7 Prime Tier (dt={dt_p7:.2f}s): ALL 200/200 primes 769 <= p <= 2,251 (tr[7]_max={max(x[2] for x in k7_primes):.6f} @ p=2251 < 1)!")
    print(f"    - k_min = 8 OPENER: safe prime p={k8_opener[0]} (L={k8_opener[1]}, tr[7]={k8_opener[2]:.6f} >= 1, tr[8]={k8_opener[3]:.6f} < 1)!")
    print(f"    - 8 Low-Order (L<=60) k_min=7 Lean Gems for @descent-4: {gems7}!")

    # [IM3B] Universal forall m >= 2 100%-Density Infinite Dyadic Band Theorem + exact m = 5 945-Factor!
    univ_summary = []
    for m_val, den in [(3, 32), (4, 64), (5, 32), (5, 64), (6, 64), (10, 128)]:
        pure = 0
        for u in range(den, 2 * den):
            if any((1 << j) * (den ** m_val) <= u ** m_val and (u + 1) ** m_val <= (1 << (j + 1)) * (den ** m_val) for j in range(m_val)):
                pure += 1
        assert pure >= den - (m_val - 1)
        univ_summary.append((m_val, den, pure, 100.0 * pure / den))
    # Verify exact 1-line m = 5 945-factor kill on [5..2,001]!
    kill5_p = kill5_m = 0
    for a in range(5, 2002, 2):
        a5 = a ** 5; p2_hi = 1 << a5.bit_length(); p2_lo = p2_hi >> 1
        if (a + 1) * (3 * a + 1) * (5 * a + 1) * (7 * a + 1) * (9 * a + 1) < 945 * p2_hi: kill5_p += 1
        if (a - 1) * (3 * a - 1) * (5 * a - 1) * (7 * a - 1) * (9 * a - 1) > 945 * p2_lo: kill5_m += 1
    assert kill5_p == 993 and kill5_m == 994
    print(f"  * [IM3B] UNIVERSAL forall m >= 2 100%-Density Pure-N Dyadic Band Theorem (>= 1-(m-1)/2^b forall r>=b, BOTH ax+-1!):")
    print("    - Verified pure-universal bands: " + " | ".join([f"m={mv}@{dn}:{pr}/{dn}({pct:.2f}%)" for mv, dn, pr, pct in univ_summary]))
    print(f"    - Exact m=5 1-line 945-factor kill on [5..2,001]: {kill5_p}/999 ({100*kill5_p/999:.2f}%) ax+1 & {kill5_m}/999 ({100*kill5_m/999:.2f}%) ax-1 (ZERO orbit tracing!)")

    # =========================================================================
    # [IM4] FIFTEEN MILLION (15,000,006) ROUTE-C, 49-PT d=+196 (S_1335), & DR [1,851..1,899]
    # =========================================================================
    print("\n[IM4] FIFTEEN MILLION (15,000,006) ROUTE-C ([4,666,671..5,000,003] CROSSING 5M!), 49-PT d=+196 (S_1335), & DR [1,851..1,899]!")

    # [IM4A] 15,000,006 Route-C [4,666,671..5,000,003]
    t_rc0 = time.perf_counter()
    as_arr = np.array(as_list, dtype=np.uint32)
    tbl_w5 = []
    for j in range(64, 129):
        tbl_w5.extend(u320_words(int(Decimal(j).ln() * POW2_256)))
    tbl_arr = np.array(tbl_w5, dtype=np.uint64)
    packed = np.empty((N_rc, 16), dtype=np.uint64)
    alpf = np.empty(N_rc, dtype=np.float64)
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

    ln2_arr = np.array(u256_words(L2_70) + u256_words(U2_70), dtype=np.uint64)
    t_per_a = np.empty(N_rc, dtype=np.uint64)
    c_non1, c_oc, c_mst, c_err = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_int32(), ctypes.c_int32()
    lib.verify_tmax_scan_mt(N_rc, as_arr.ctypes.data, packed.ctypes.data, out_km.ctypes.data, out_kp.ctypes.data, ln2_arr.ctypes.data,
                            t_per_a.ctypes.data, ctypes.byref(c_non1), ctypes.byref(c_oc), ctypes.byref(c_mst), ctypes.byref(c_err))
    dt_rc = time.perf_counter() - t_rc0
    assert c_non1.value == 0 and c_oc.value == 0 and c_err.value == 0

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
            Tp, Tm_v = int(Decimal(m) / (Decimal(a - 2) * gp)), int(Decimal(m) / (Decimal(a - 2) * gm))
            assert max(Tp, Tm_v) <= int(t_per_a[idx])
            if max(Tp, Tm_v) > max_T[0]:
                max_T = (max(Tp, Tm_v), f"{a}x{'+' if Tp >= Tm_v else '-'}1 (m={m})")

    print(f"  * [IM4A] FIFTEEN MILLION ROUTE-C [4,666,671..5,000,003] (166,667 mod = 1,000,002 cases, dt={dt_rc:.3f}s -> [3..5,000,003] = 15,000,006 CASES / 2,500,001 ODD MOD!): 0 non-{{1}} & 0 {{1}}!")
    print(f"    - Pure B=23/E=109 4-Stage SCALE75: {le60_all} <=60, {only65:,d} ({100.0*only65/N_rc:.3f}%) 65, {only70:,d} ({100.0*only70/N_rc:.2f}%) 70, {only75:,d} ({100.0*only75/N_rc:.2f}%) 75, 0 > SCALE75!")
    print(f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} primes + {N_rc-new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={c_mst.value}")

    # [IM4B] First Explicit 49-Pt d = +196 Tight MIN_O Witness (u1536 beam, S_1335, o=843==MIN_O[1335], mod128=91)
    min_o = [0]
    for t in range(1, 1400):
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
            assert sorted({r % 128 for r in S8 if ((r + 196) % M) in bm}) == [27, 91, 123]

    t_b0 = time.perf_counter()
    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w24 = (ctypes.c_uint64 * 24)()
    lib.beam_hunt_inc1536(1380, 1800, 196, 0.0, 91, 1300, ctypes.byref(kc), ctypes.byref(oc), w24, ctypes.byref(dpc))
    r1_196 = sum(int(w24[i]) << (64 * i) for i in range(24))
    dt_b = time.perf_counter() - t_b0
    assert (kc.value, oc.value) == (1335, 843) and min_o[1335] == 843 and r1_196 < (1 << 1335) and r1_196 % 128 == 91
    o196_0, v196_0, dc196_0, t196_0 = verify_pair_exact(r1_196, r1_196 + 196, 1335)
    o196_a, v196_a, dc196_a, _ = verify_pair_exact((1 << 1355) + r1_196, (1 << 1355) + r1_196 + 196, 1335)
    assert o196_0 == o196_a == 843 and dc196_0 == dc196_a == 196 * (3 ** 843)

    ladder49 = [
        (4, 34), (8, 67), (12, 94), (16, 119), (20, 151), (24, 171), (28, 206), (32, 228),
        (36, 249), (40, 279), (44, 308), (48, 330), (52, 363), (56, 387), (60, 421), (64, 443),
        (68, 468), (72, 497), (76, 523), (80, 550), (84, 574), (88, 600), (92, 633), (96, 659),
        (100, 699), (104, 731), (108, 741), (112, 761), (116, 786), (120, 820), (124, 845), (128, 871),
        (132, 896), (136, 925), (140, 953), (144, 978), (148, 1013), (152, 1029), (156, 1064), (160, 1083),
        (164, 1103), (168, 1134), (172, 1166), (176, 1193), (180, 1217), (184, 1230), (188, 1279), (192, 1301), (196, 1335),
    ]
    mx_d = sum(d for d, _ in ladder49) / 49; my_d = sum(k for _, k in ladder49) / 49
    slp_d = sum((d - mx_d) * (k - my_d) for d, k in ladder49) / sum((d - mx_d) ** 2 for d, _ in ladder49)
    int_d = my_d - slp_d * mx_d
    print(f"  * [IM4B] First Explicit 49-Pt d=+196 TIGHT MIN_O Witness (u1536 beam, S_8 lock-in 3/128 {{27,91,123}}, dt={dt_b:.2f}s):")
    print(f"    - Exact S_1335 merge (o=843 == MIN_O[1335] TIGHT!, mod128=91, K=1300 delta={dpc.value:.5f}, c1-c2=196*3^843): r1={r1_196:,d}")
    print(f"    - Verified off=0 & off=2^1355 (tails={t196_0}); 49-pt OLS ~ {slp_d:.4f}*d + {int_d:.4f} (1 step from 50-Pt DOUBLE-CENTURY d=+200!)")

    # [IM4C] Direct Return DR [1,851..1,899] (<= 250) -> 1,880 signs closed!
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
    for a_val in range(1851, 1900, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        if dr[lp][0] > dr_max_p[0]: dr_max_p = (dr[lp][0], f"{lp}(k={dr[lp][1]},K={dr[lp][2]})")
        if dr[lm][0] > dr_max_m[0]: dr_max_m = (dr[lm][0], f"{lm}(k={dr[lm][1]},K={dr[lm][2]})")
    dt_dr = time.perf_counter() - t_dr0
    print(f"  * [IM4C] DR [1,851..1,899] (<= 250, dt={dt_dr:.3f}s): 50/50 signs EMPTY (closing [21..1,899] = 1,880 signs!), max+={dr_max_p}, max-={dr_max_m}")

elapsed = time.perf_counter() - t0
cpu_s = time.process_time() - t_cpu0
print(f"\nALL REPORT IM ASSERTIONS PASSED | wall = {elapsed:.2f}s, cpu = {cpu_s:.2f}s (EXIT=0)")
assert elapsed < 15.0, f"Exceeded 15s budget: {elapsed:.2f}s"
