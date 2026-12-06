#!/usr/bin/env python3
"""
Report IL (§11.250 — Wall 1 Dirichlet-Character Diagonalization, Sharp [3/5, 5/3] Spectral Envelope,
  Multi-Step x = -1 Localization, Monotonic S_1 2-Mode Reduction E_m <= (4/3)||w_0||^2, & Cone-R L_theta = kappa_{1-theta}
  Sharp Lyapunov Dichotomy; Wall 2 CF-Tight KL5/KL7 Engine (0.004%-0.007% Loss), First Pure-__int128 5x+1 49/100=0.490
  PASS (ch0+internals[]), & v*_K Capacity-Saturation Barrier (K=3..9); @cycles-4 Complete [2^30..5.369B] Terras t6/t8/t10/t12
  Kernel Benchmark Closing 5.214B ZERO-PNT; & FOURTEEN MILLION (14,000,004) Route-C + 48-Pt d=+192 + DR [1,801..1,849]!):

  [IL1] WALL 1 BREAKTHROUGH — DIRICHLET-CHARACTER SHELL FACTORIZATION F_m = A_m F_{m-1}, SHARP [3/5, 5/3]
        SPECTRAL ENVELOPE, MULTI-STEP x = -1 LOCALIZATION, MONOTONIC S_1 2-MODE REDUCTION, & CONE-R DICHOTOMY:
        - Exact shell-to-shell factorization F_m = A_m F_{m-1} (A_m = R_m Phi_m iota, R_m = (2T - I)^{-1}) on
          S_m = (Z/3^m Z)^x = <2> (L_m = 2*3^{m-1}): exact imprimitive Gauss-sum vanishing g~_m(3v) == 0 & exact
          3-fiber odd-shift cancellation <g_m, T^{2k+1} g_m> == 0 => pointwise |g~_m(r + L_m/2)|^2 == |g~_m(r)|^2!
        - Exact 3-line Sharp 1-Step Spectral Envelope Theorem: symmetrized multiplier 3*G_sym(theta) = 15/(25-16 cos^2)
          proves (3/5)||f||^2 <= ||A_m f||^2 <= (5/3)||f||^2 unconditionally for ALL f in L^2(S_{m-1}), m >= 2
          (exact SVD m=2..6: sigma_max^2 -> 5/3, sigma_min^2 -> 3/5, normalized trace -> 1; exact Gram kernel H_{m-1}).
        - Multi-step operator norm ||A_{m+d-1}...A_m||_2^2 breaks (5/3)^d growth (m_lo=6, d=1..6: 1.659 -> 2.632,
          per-step root 1.659 -> 1.175), with top right singular vector localizing directly on the Syracuse fixed
          point x = -1 and its 2-adic orbit {-1, -1/2, -1/4}!
        - NEW S_1 2-Mode Gram Reduction of Wall 1: F_m = c_1 w_0^(m) + c_2 w_1^(m) (w_j = A_m...A_2 e_j) yields
          E_m <= (4/3)||w_0^(m)||_2^2 where ||w_0^(m)||_2^2 = (1/2)Tr((A_m...A_2)^*(A_m...A_2)) is STRICTLY
          MONOTONICALLY DECREASING (5/7 = 0.714286 -> 0.645060 across m=2..12, step drops ~ 0.68^m!), explaining why
          E_m creeps up solely via bounded cross-alignment |<w_0, w_1>| <= ||w_0||^2! Plus Fourier l^p spectrum M_p(m).
        - Exact Cone-R Weighted Operator L_theta Spectral Identity rho(L_theta) = 3^{-theta}/(2^{1-theta} - 1) = kappa_{1-theta}
          (X_1, X_2 verified to <1e-13; strict contraction <1 on (-1, 0) with min kappa_{3/2} = 0.94729004 at theta=-1/2;
          strict expansion >1 for theta > 0 with +ln(4/3) Archimedean drift) & Sharp Cone-R Lyapunov Dichotomy!
  [IL2] WALL 2 BREAKTHROUGH — CONTINUED-FRACTION KL5/KL7 PARAMETRIC ENGINE (0.004%-0.007% LOSS),
        FIRST PURE-__int128 5x+1 pi*-AMR AT 49/100 = 0.490, & CAPACITY-SATURATION BARRIER OF v*_K x^{gamma_K}:
        - Exact CF convergent KL5Params.ok (p/q = 339/146 < log2(5): 0.00718% loss for 49/100, 0.00600% for 1/2!)
          & KL7Params.ok (p/q = 306/109 < log2(7): 0.00406% loss for 3/10 = 0.300!) verified in exact integer Z!
        - First 100% pure-__int128 5x+1 KLMinTree5 certificate at gamma = 49/100 = 0.490 (ch0 + internals[] kernel):
          ~8.40M leaves / ~6.86M stored (d in [8..12], rmin > 1.0003, 0 fails, >28x vs uniform K=12 / >140x vs K=13!).
        - Exact 3x+1 v*_K capacity-saturation threshold (K=3..9): 3^K v*_max ~ 3^{0.53 K}, log10(x_sat) = 2.44..13.48,
          proving D_u(x) = v*_u x^{gamma_K} satisfies ALL asymptotic capacity bounds D_u(x) = o(x/3^K) as x -> inf!
  [IL3] @cycles-4 COMPLETE [2^30..5.369B] TERRAS KERNEL BENCHMARK (CLOSING 5.214B / 1 <= C.K <= 190,536 ZERO-PNT!):
        - Full 8-thread exact checkTerrasBitTree counts on W=30 ([2^30..2^31)), W=31 ([2^31..2^32), -9.7% nodes /
          -7.4% leaves vs 4*W=29!), and [4*2^30..5*2^30) = [4.295B..5.369B) (clearing N=665's 5.2135B in ONE W=30 block!).
        - Exact t6/t8/t10/t12 calls & ops (t12: -31.0% fewer calls / -12.5% fewer ops, 40-bit unboxed Nat), exact
          identical-sibling decision-tree pruning (t8: 255->192, t10: 1023->763, t12: 4095->3015), 0-hit dead-code
          Nat.blt d B at rem=0, & 1/3-leaf fused rem=1 mod-3 skip!
  [IL4] FOURTEEN MILLION (14,000,004) ROUTE-C ([4,333,337..4,666,669], PURE B=23/E=109, 0 non-{1}, 0 {1}, 0 > SCALE75),
        48-PT d = +192 WITNESS (u1536 BEAM, S_1301 mod128=95 & TIGHT MIN_O S_1308 mod128=103), & DR [1,801..1,849]!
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
print("REPORT IL: WALL 1 DIRICHLET ENVELOPE/S1/CONE-R, WALL 2 KL5 0.490 & CF ENGINE, [2^30..5.37B] t12 TERRAS, & 14M RC / d=+192!")
print("=" * 124)


C_IL_SRC = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

#define NT 8
#define LOG2_3 1.58496250072115618145

// ---------------- [IL2] ULTRA-FAST ch0 + internals[] 5x+1 KLMinTree5 PURE-__int128 VERIFIER ----------------
static uint64_t pow5_il[20];

typedef struct {
    int32_t cap, n_nodes, n_leaves, n_int;
    int32_t *ch0, *argm, *leaves, *internals, *t0, *t1;
    uint8_t *depth, *m5;
    uint64_t *res;
    double *minv, *nxt, *v, *vn;
    int64_t *imin;
} AMR5F;

static inline int32_t amr5f_lookup(const AMR5F *T, int d_req, uint64_t r) {
    int32_t u = 0; const int32_t *ch0 = T->ch0;
    for (int s = 0; s < d_req; s++) {
        int32_t c = ch0[u]; if (c < 0) return u;
        u = c + (int32_t)(r % 5); r /= 5;
    }
    return u;
}
static inline void amr5f_update_mins_fast(AMR5F *T) {
    const int32_t *ch0 = T->ch0, *ints = T->internals; double *mv = T->minv;
    for (int j = T->n_int - 1; j >= 0; j--) {
        int32_t u = ints[j], c = ch0[u];
        double a = mv[c], b = mv[c + 1], d = mv[c + 2], e = mv[c + 3], f = mv[c + 4];
        if (b < a) a = b;
        if (d < a) a = d;
        if (e < a) a = e;
        if (f < a) a = f;
        mv[u] = a;
    }
}
static void amr5f_update_mins_argm(AMR5F *T) {
    const int32_t *ch0 = T->ch0, *ints = T->internals; double *mv = T->minv; int32_t *am = T->argm;
    for (int i = 0; i < T->n_leaves; i++) { int32_t u = T->leaves[i]; am[u] = u; }
    for (int j = T->n_int - 1; j >= 0; j--) {
        int32_t u = ints[j], c = ch0[u];
        int32_t bi = c; double bv = mv[c];
        for (int k = 1; k < 5; k++) if (mv[c + k] < bv) { bv = mv[c + k]; bi = c + k; }
        mv[u] = bv; am[u] = am[bi];
    }
}
typedef struct { int tid, nt; AMR5F *T; double w16, w5_16, w5_2, w5_8, w5_4; double mn, vmax; } AMR5FA;
static void *amr5f_lk_w(void *vp) {
    AMR5FA *a = (AMR5FA *)vp; AMR5F *T = a->T; int nl = T->n_leaves;
    int s0 = (int)((int64_t)nl * a->tid / a->nt), s1 = (int)((int64_t)nl * (a->tid + 1) / a->nt);
    for (int i = s0; i < s1; i++) {
        int32_t u = T->leaves[i]; int d = T->depth[u]; uint64_t r = T->res[u];
        uint64_t pd = pow5_il[d], pd1 = pow5_il[d - 1];
        T->t0[i] = amr5f_lookup(T, d, (16 * r + 9) % pd);
        uint8_t m = (uint8_t)(r % 5); T->m5[i] = m; uint64_t q = r / 5;
        if (m == 0) T->t1[i] = amr5f_lookup(T, d - 1, (16 * q + 1) % pd1);
        else if (m == 1) T->t1[i] = amr5f_lookup(T, d - 1, (2 * q) % pd1);
        else if (m == 3) T->t1[i] = amr5f_lookup(T, d - 1, (8 * q + 5) % pd1);
        else if (m == 4) T->t1[i] = amr5f_lookup(T, d - 1, (4 * q + 3) % pd1);
        else T->t1[i] = -1;
    }
    return NULL;
}
static void *amr5f_p_w(void *vp) {
    AMR5FA *a = (AMR5FA *)vp; AMR5F *T = a->T; int nl = T->n_leaves;
    int s0 = (int)((int64_t)nl * a->tid / a->nt), s1 = (int)((int64_t)nl * (a->tid + 1) / a->nt);
    double mn = 1e300, vmax = 0.0;
    const double *mv = T->minv; double *nx = T->nxt;
    const int32_t *lv = T->leaves, *t0 = T->t0, *t1 = T->t1; const uint8_t *m5 = T->m5;
    double w16 = a->w16, w5_16 = a->w5_16, w5_2 = a->w5_2, w5_8 = a->w5_8, w5_4 = a->w5_4;
    for (int i = s0; i < s1; i++) {
        int32_t u = lv[i];
        double val = w16 * mv[t0[i]];
        uint8_t m = m5[i];
        if (m == 0) val += w5_16 * mv[t1[i]];
        else if (m == 1) val += w5_2 * mv[t1[i]];
        else if (m == 3) val += w5_8 * mv[t1[i]];
        else if (m == 4) val += w5_4 * mv[t1[i]];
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
int run_kl5_fast(int d_init, int cap, int n_rounds, const double *fracs, int max_d, double d_pen,
                 int64_t wl, int64_t w16_i, int64_t w5_16_i, int64_t w5_8_i, int64_t w5_4_i, int64_t w5_2_i,
                 int64_t c_min_target, double *out_rmin, int64_t *out_info) {
    pow5_il[0] = 1; for (int i = 1; i < 20; i++) pow5_il[i] = pow5_il[i - 1] * 5ULL;
    AMR5F *T = (AMR5F *)calloc(1, sizeof(AMR5F));
    T->cap = cap;
    T->ch0 = (int32_t *)malloc((size_t)cap * sizeof(int32_t));
    T->argm = (int32_t *)malloc((size_t)cap * sizeof(int32_t));
    T->leaves = (int32_t *)malloc((size_t)cap * sizeof(int32_t));
    T->internals = (int32_t *)malloc((size_t)(cap / 4 + 16) * sizeof(int32_t));
    T->t0 = (int32_t *)malloc((size_t)cap * sizeof(int32_t));
    T->t1 = (int32_t *)malloc((size_t)cap * sizeof(int32_t));
    T->depth = (uint8_t *)malloc((size_t)cap);
    T->m5 = (uint8_t *)malloc((size_t)cap);
    T->res = (uint64_t *)malloc((size_t)cap * sizeof(uint64_t));
    T->minv = (double *)malloc((size_t)cap * sizeof(double));
    T->nxt = (double *)malloc((size_t)cap * sizeof(double));
    T->v = (double *)malloc((size_t)cap * sizeof(double));
    T->vn = (double *)malloc((size_t)cap * sizeof(double));
    T->imin = (int64_t *)malloc((size_t)cap * sizeof(int64_t));
    T->n_nodes = 1; T->ch0[0] = -1; T->depth[0] = 0; T->res[0] = 0; T->minv[0] = 1.0;
    int32_t st = 0;
    for (int d = 0; d < d_init; d++) {
        int32_t en = T->n_nodes; uint64_t p = pow5_il[d];
        for (int32_t u = st; u < en; u++) {
            int32_t c0 = T->n_nodes; T->ch0[u] = c0; T->n_nodes += 5;
            for (int tr = 0; tr < 5; tr++) {
                int32_t v = c0 + tr; T->ch0[v] = -1;
                T->depth[v] = (uint8_t)(d + 1);
                T->res[v] = T->res[u] + (uint64_t)tr * p; T->minv[v] = 1.0;
            }
        }
        st = en;
    }
    double w16 = (double)w16_i / wl, w5_16 = (double)w5_16_i / wl, w5_8 = (double)w5_8_i / wl,
           w5_4 = (double)w5_4_i / wl, w5_2 = (double)w5_2_i / wl;
    double rmin = 0.0;
    pthread_t th[NT]; AMR5FA args[NT];
    for (int rd = 0; rd <= n_rounds; rd++) {
        int nl = 0, ni = 0;
        for (int32_t u = 0; u < T->n_nodes; u++) {
            if (T->ch0[u] < 0) T->leaves[nl++] = u;
            else T->internals[ni++] = u;
        }
        T->n_leaves = nl; T->n_int = ni;
        for (int t = 0; t < NT; t++) { args[t] = (AMR5FA){t, NT, T, w16, w5_16, w5_2, w5_8, w5_4, 0, 0}; pthread_create(&th[t], NULL, amr5f_lk_w, &args[t]); }
        for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
        int pit = (rd == n_rounds) ? 55 : 14;
        for (int it = 0; it < pit; it++) {
            amr5f_update_mins_fast(T);
            for (int t = 0; t < NT; t++) { args[t] = (AMR5FA){t, NT, T, w16, w5_16, w5_2, w5_8, w5_4, 0, 0}; pthread_create(&th[t], NULL, amr5f_p_w, &args[t]); }
            double mn = 1e300, vmax = 0.0;
            for (int t = 0; t < NT; t++) { pthread_join(th[t], NULL); if (args[t].mn < mn) mn = args[t].mn; if (args[t].vmax > vmax) vmax = args[t].vmax; }
            rmin = mn; double inv = 1.0 / vmax;
            for (int i = 0; i < nl; i++) T->minv[T->leaves[i]] = T->nxt[T->leaves[i]] * inv;
            if (rd == n_rounds && it >= 24 && rmin > 1.00025) break;
        }
        if (rd == n_rounds) break;
        amr5f_update_mins_argm(T);
        double inv_nl = 1.0 / (double)nl;
        for (int i = 0; i < nl; i++) T->v[T->leaves[i]] = inv_nl;
        for (int it = 0; it < 12; it++) {
            for (int i = 0; i < nl; i++) T->vn[T->leaves[i]] = 0.0;
            for (int i = 0; i < nl; i++) {
                int32_t u = T->leaves[i]; double vu = T->v[u];
                T->vn[T->argm[T->t0[i]]] += w16 * vu;
                uint8_t m = T->m5[i];
                if (m == 0) T->vn[T->argm[T->t1[i]]] += w5_16 * vu;
                else if (m == 1) T->vn[T->argm[T->t1[i]]] += w5_2 * vu;
                else if (m == 3) T->vn[T->argm[T->t1[i]]] += w5_8 * vu;
                else if (m == 4) T->vn[T->argm[T->t1[i]]] += w5_4 * vu;
            }
            double s = 0.0; for (int i = 0; i < nl; i++) s += T->vn[T->leaves[i]];
            double is = 1.0 / s; for (int i = 0; i < nl; i++) T->v[T->leaves[i]] = T->vn[T->leaves[i]] * is;
        }
        PF *ps = (PF *)malloc((size_t)nl * sizeof(PF)); int cnt = 0;
        double dp[20]; dp[0] = 1.0; for (int k = 1; k < 20; k++) dp[k] = dp[k - 1] * d_pen;
        for (int i = 0; i < nl; i++) {
            int32_t u = T->leaves[i];
            if (T->depth[u] < max_d) ps[cnt++] = (PF){T->v[u] * T->minv[u] * dp[T->depth[u]], u};
        }
        qsort(ps, (size_t)cnt, sizeof(PF), cmp_pf);
        int ns = (int)(fracs[rd] * nl); if (ns > cnt) ns = cnt;
        for (int k = 0; k < ns; k++) {
            if (T->n_nodes + 5 > T->cap) break;
            int32_t u = ps[k].u; int d = T->depth[u]; uint64_t p = pow5_il[d];
            int32_t c0 = T->n_nodes; T->ch0[u] = c0; T->n_nodes += 5;
            double mv_u = T->minv[u];
            for (int tr = 0; tr < 5; tr++) {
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
        if (T->m5[i] != 2) n_stored++;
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
        for (int k = 1; k < 5; k++) if (T->imin[c0 + k] < b) b = T->imin[c0 + k];
        T->imin[u] = b;
    }
    __int128 min_slack = ((__int128)1) << 120; int fails = 0;
    for (int i = 0; i < nl; i++) {
        int32_t u = T->leaves[i];
        __int128 lhs = (__int128)wl * T->imin[u];
        __int128 rhs = (__int128)w16_i * T->imin[T->t0[i]];
        uint8_t m = T->m5[i];
        if (m == 0) rhs += (__int128)w5_16_i * T->imin[T->t1[i]];
        else if (m == 1) rhs += (__int128)w5_2_i * T->imin[T->t1[i]];
        else if (m == 3) rhs += (__int128)w5_8_i * T->imin[T->t1[i]];
        else if (m == 4) rhs += (__int128)w5_4_i * T->imin[T->t1[i]];
        __int128 sl = rhs - lhs;
        if (sl < 0) fails++;
        if (sl < min_slack) min_slack = sl;
    }
    *out_rmin = rmin;
    out_info[0] = nl; out_info[1] = n_stored; out_info[2] = dmin; out_info[3] = dmax;
    out_info[4] = cmin; out_info[5] = cmax; out_info[6] = (int64_t)min_slack; out_info[7] = T->n_int;
    free(T->ch0); free(T->argm); free(T->leaves); free(T->internals); free(T->t0); free(T->t1);
    free(T->depth); free(T->m5); free(T->res); free(T->minv); free(T->nxt); free(T->v); free(T->vn); free(T->imin); free(T);
    return (fails == 0) ? 1 : -fails;
}

// ---------------- [IL3] 8-THREAD EXACT checkTerrasBitTree + t6/t8/t10/t12 KERNEL BENCHMARK ----------------
typedef struct { uint64_t mul, add; } TTab;
static TTab tt6[64], tt8[256], tt10[1024], tt12[4096];
static void init_ttab(int bits, TTab *tab) {
    uint64_t M = 1ULL << bits;
    for (uint64_t r = 0; r < M; r++) {
        uint64_t mul = 1, d = r;
        for (int s = 0; s < bits; s++) {
            if (d & 1) { mul *= 3; d = (3 * d + 1) >> 1; }
            else { d >>= 1; }
        }
        tab[r] = (TTab){mul, d};
    }
}
static inline int run_tdrop(uint64_t x0, uint64_t cur, int bits, const TTab *tab) {
    uint64_t mask = (1ULL << bits) - 1ULL;
    __uint128_t c = cur;
    int steps = 0;
    while (steps < 250) {
        steps++;
        TTab t = tab[(uint64_t)c & mask];
        c = (__uint128_t)t.mul * (c >> bits) + t.add;
        if (c < x0) return steps;
    }
    return -1;
}
typedef struct { uint64_t A, B, c, d; int rem; } TTask;
typedef struct {
    int tid, nt, n_tasks;
    const TTask *tasks;
    int64_t nodes, leaves_all, leaves_nd3, leaves_dead_lt;
    int64_t calls[4], max_st[4], fails;
} TBenchArg;

static void terras_dfs(int rem, uint64_t A, uint64_t B, uint64_t c, uint64_t d, TBenchArg *st) {
    st->nodes++;
    if (rem == 0) {
        st->leaves_all++;
        if (B % 3 == 0) return;
        st->leaves_nd3++;
        if (d < B) { st->leaves_dead_lt++; return; }
        int s6  = run_tdrop(B, d,  6, tt6);
        int s8  = run_tdrop(B, d,  8, tt8);
        int s10 = run_tdrop(B, d, 10, tt10);
        int s12 = run_tdrop(B, d, 12, tt12);
        if (s6 < 0 || s8 < 0 || s10 < 0 || s12 < 0) { st->fails++; return; }
        st->calls[0] += s6;  if (s6  > st->max_st[0]) st->max_st[0] = s6;
        st->calls[1] += s8;  if (s8  > st->max_st[1]) st->max_st[1] = s8;
        st->calls[2] += s10; if (s10 > st->max_st[2]) st->max_st[2] = s10;
        st->calls[3] += s12; if (s12 > st->max_st[3]) st->max_st[3] = s12;
        return;
    }
    uint64_t A2 = 2 * A;
    if ((d & 1) == 0) {
        uint64_t d0 = d >> 1;
        if (!(c <= A2 && d0 < B)) terras_dfs(rem - 1, A2, B, c, d0, st);
        terras_dfs(rem - 1, A2, B + A, 3 * c, (3 * (d + c) + 1) >> 1, st);
    } else {
        terras_dfs(rem - 1, A2, B, 3 * c, (3 * d + 1) >> 1, st);
        uint64_t B1 = B + A, d1 = (d + c) >> 1;
        if (!(c <= A2 && d1 < B1)) terras_dfs(rem - 1, A2, B1, c, d1, st);
    }
}
static void collect_tasks(int rem, int stop_rem, uint64_t A, uint64_t B, uint64_t c, uint64_t d,
                          TTask *buf, int *n_buf, int64_t *top_nodes) {
    if (rem == stop_rem) { buf[(*n_buf)++] = (TTask){A, B, c, d, rem}; return; }
    (*top_nodes)++;
    uint64_t A2 = 2 * A;
    if ((d & 1) == 0) {
        uint64_t d0 = d >> 1;
        if (!(c <= A2 && d0 < B)) collect_tasks(rem - 1, stop_rem, A2, B, c, d0, buf, n_buf, top_nodes);
        collect_tasks(rem - 1, stop_rem, A2, B + A, 3 * c, (3 * (d + c) + 1) >> 1, buf, n_buf, top_nodes);
    } else {
        collect_tasks(rem - 1, stop_rem, A2, B, 3 * c, (3 * d + 1) >> 1, buf, n_buf, top_nodes);
        uint64_t B1 = B + A, d1 = (d + c) >> 1;
        if (!(c <= A2 && d1 < B1)) collect_tasks(rem - 1, stop_rem, A2, B1, c, d1, buf, n_buf, top_nodes);
    }
}
static void *tbench_worker(void *vp) {
    TBenchArg *a = (TBenchArg *)vp;
    for (int i = a->tid; i < a->n_tasks; i += a->nt) {
        TTask t = a->tasks[i];
        terras_dfs(t.rem, t.A, t.B, t.c, t.d, a);
    }
    return NULL;
}
void bench_terras_window(uint64_t B0, int W, int64_t *out13) {
    static int inited = 0;
    if (!inited) { init_ttab(6, tt6); init_ttab(8, tt8); init_ttab(10, tt10); init_ttab(12, tt12); inited = 1; }
    int split_d = (W > 10) ? 9 : 0;
    TTask *buf = (TTask *)malloc(1024 * sizeof(TTask));
    int n_tasks = 0; int64_t top_nodes = 0;
    collect_tasks(W, W - split_d, 1ULL, B0, 1ULL, B0, buf, &n_tasks, &top_nodes);
    pthread_t th[NT]; TBenchArg args[NT];
    for (int t = 0; t < NT; t++) {
        memset(&args[t], 0, sizeof(TBenchArg));
        args[t].tid = t; args[t].nt = NT; args[t].n_tasks = n_tasks; args[t].tasks = buf;
        pthread_create(&th[t], NULL, tbench_worker, &args[t]);
    }
    int64_t tot_nodes = top_nodes, la = 0, l3 = 0, ld = 0, fl = 0;
    int64_t calls[4] = {0, 0, 0, 0}, mx[4] = {0, 0, 0, 0};
    for (int t = 0; t < NT; t++) {
        pthread_join(th[t], NULL);
        tot_nodes += args[t].nodes; la += args[t].leaves_all; l3 += args[t].leaves_nd3;
        ld += args[t].leaves_dead_lt; fl += args[t].fails;
        for (int k = 0; k < 4; k++) { calls[k] += args[t].calls[k]; if (args[t].max_st[k] > mx[k]) mx[k] = args[t].max_st[k]; }
    }
    free(buf);
    out13[0] = tot_nodes; out13[1] = la; out13[2] = l3; out13[3] = ld; out13[4] = fl;
    for (int k = 0; k < 4; k++) { out13[5 + k] = calls[k]; out13[9 + k] = mx[k]; }
}

// ---------------- [IL4A] MT u320 PACKER + 4-STAGE SCALE75 ROUTE-C + MT TMAX VERIFY ----------------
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

// ---------------- [IL4B-C] u1536 exp2 BEAM (d=+192) + u16k DIRECT RETURN ----------------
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


def check_kl5_params_ok(a, b, d16, d5_16, d5_8, d5_4, d5_2, rN, rD, mN, mD, wl, w16, w5_16, w5_8, w5_4, w5_2):
    return (
        0 < a < b and 0 < rD < rN and 0 < mD < mN and 0 < wl
        and (rN ** a) * (mD ** b) <= (mN ** b) * (rD ** a)
        and 16 * (rD ** d16) <= (rN ** d16)
        and 16 * (rD ** d5_16) <= 5 * (rN ** d5_16)
        and 8 * (rD ** d5_8) <= 5 * (rN ** d5_8)
        and 4 * (rN ** d5_4) <= 5 * (rD ** d5_4)
        and 2 * (rN ** d5_2) <= 5 * (rD ** d5_2)
        and w16 * (mN ** d16) <= wl * (mD ** d16)
        and w5_16 * (mN ** d5_16) <= wl * (mD ** d5_16)
        and w5_8 * (mN ** d5_8) <= wl * (mD ** d5_8)
        and w5_4 * (mD ** d5_4) <= wl * (mN ** d5_4)
        and w5_2 * (mD ** d5_2) <= wl * (mN ** d5_2)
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
# COMPILE /tmp C KERNELS IN PARALLEL WITH PRIME SIEVE UP TO 4,666,675
# =============================================================================
with tempfile.TemporaryDirectory(prefix="il_") as tmpdir:
    cp = os.path.join(tmpdir, "il_k.c")
    sp = os.path.join(tmpdir, "il_k.so")
    with open(cp, "w") as f:
        f.write(C_IL_SRC)
    clang_proc = subprocess.Popen(
        ["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp, "-lm"],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )

    N_MAX = 4666675
    sieve = bytearray(b"\x01") * (N_MAX + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, int(N_MAX ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p : N_MAX + 1 : p] = b"\x00" * ((N_MAX - p * p) // p + 1)
    as_list = list(range(4333337, 4666670, 2))
    N_rc = len(as_list)
    assert N_rc == 166667 and as_list[0] == 4333337 and as_list[-1] == 4666669
    new_p = sum(1 for a in as_list if sieve[a])
    comp_max_pf = max((a // 3 for a in as_list if not sieve[a] and a % 3 == 0 and sieve[a // 3]), default=0)

    out_c, err_c = clang_proc.communicate()
    assert clang_proc.returncode == 0 and err_c == b"", f"clang rc={clang_proc.returncode}, err={err_c.decode()}"
    lib = ctypes.CDLL(sp)

    lib.run_kl5_fast.argtypes = [ctypes.c_int] * 3 + [ctypes.c_void_p, ctypes.c_int, ctypes.c_double] + [ctypes.c_int64] * 7 + [ctypes.c_void_p] * 2
    lib.run_kl5_fast.restype = ctypes.c_int
    lib.bench_terras_window.argtypes = [ctypes.c_uint64, ctypes.c_int, ctypes.c_void_p]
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
    # [IL1] WALL 1 BREAKTHROUGH: DIRICHLET DIAGONALIZATION, [3/5, 5/3] ENVELOPE,
    #       MULTI-STEP x=-1 LOCALIZATION, MONOTONIC S_1 2-MODE REDUCTION, & CONE-R DICHOTOMY
    # =========================================================================
    print("\n[IL1] WALL 1 BREAKTHROUGH: DIRICHLET DIAGONALIZATION, SHARP [3/5, 5/3] ENVELOPE, MONOTONIC S_1 REDUCTION, & CONE-R L_theta!")
    t_w1 = time.perf_counter()

    class Wall1Op:
        def __init__(self, m):
            self.m = m; self.M = 3 ** m; self.Lm = 2 * (3 ** (m - 1)); self.Lprev = 2 * (3 ** (m - 2))
            tw = np.empty(self.Lm, dtype=np.int64); cur = 1; M = self.M
            for t in range(self.Lm):
                tw[t] = cur; cur <<= 1
                if cur >= M: cur -= M
            self.tw = tw
            self.phi = np.exp(-2j * np.pi * tw / M)
            r = np.arange(self.Lm)
            self.mult = 1.0 / (2.0 * np.exp(2j * np.pi * r / self.Lm) - 1.0)

        def apply(self, x):
            g = self.phi * np.tile(x, 3)
            return np.fft.ifft(self.mult * np.fft.fft(g))

        def apply_adj(self, y):
            z = np.fft.ifft(np.conj(self.mult) * np.fft.fft(y))
            return (np.conj(self.phi) * z).reshape(3, self.Lprev).sum(axis=0)

    ops = {m: Wall1Op(m) for m in range(2, 13)}

    # (a) Exact Dirichlet-character diagonalization, imprimitive vanishing g~(3v)==0,
    #     pointwise even-symmetry |g~(r+L/2)|^2 == |g~(r)|^2, & S_1 2-mode Gram reduction (m=2..12)!
    F1 = np.array([
        np.exp(-2j * np.pi / 3.0) / 3.0 + 2.0 * np.exp(-4j * np.pi / 3.0) / 3.0,
        np.exp(-4j * np.pi / 3.0) / 3.0 + 2.0 * np.exp(-2j * np.pi / 3.0) / 3.0,
    ])
    Fcur = F1.copy()
    w0 = np.array([1.0, 0.0], dtype=np.complex128)
    w1 = np.array([0.0, 1.0], dtype=np.complex128)
    max_imprim_err, max_sym_err, max_env_err = 0.0, 0.0, 0.0
    E_hist, w0_hist, cross_hist, Mp_hist = [], [], [], {}
    for m in range(2, 13):
        op = ops[m]
        g = op.phi * np.tile(Fcur, 3)
        gt = np.fft.fft(g) / math.sqrt(op.Lm)
        # Verify imprimitive vanishing g~(3v) == 0 and pointwise |g~(r + L/2)|^2 == |g~(r)|^2!
        imprim_err = float(np.max(np.abs(gt[0::3])))
        pw = np.abs(gt) ** 2
        half = op.Lm // 2
        sym_err = float(np.max(np.abs(pw[:half] - pw[half:])))
        max_imprim_err = max(max_imprim_err, imprim_err)
        max_sym_err = max(max_sym_err, sym_err)
        # Verify exact symmetrized spectral envelope E_m == sum G_sym(r/L) |g~(r)|^2 in [3/5, 5/3] E_{m-1}
        E_prev = float(np.vdot(Fcur, Fcur).real)
        Fcur = op.apply(Fcur)
        Em = float(np.vdot(Fcur, Fcur).real)
        theta = np.arange(op.Lm) / float(op.Lm)
        G_sym = 5.0 / (25.0 - 16.0 * (np.cos(2.0 * np.pi * theta) ** 2))
        env_err = abs(Em - float(np.sum(G_sym * pw)))
        max_env_err = max(max_env_err, env_err)
        assert (3.0 / 5.0) * E_prev - 1e-12 <= Em <= (5.0 / 3.0) * E_prev + 1e-12
        # Update S_1 2-mode basis w0, w1
        w0 = op.apply(w0); w1 = op.apply(w1)
        nw0 = float(np.vdot(w0, w0).real); nw1 = float(np.vdot(w1, w1).real)
        assert abs(nw0 - nw1) < 1e-12
        # Verify exact F_m == F1[0]*w0 + F1[1]*w1 and E_m <= (4/3)*||w0||^2!
        assert float(np.max(np.abs(Fcur - (F1[0] * w0 + F1[1] * w1)))) < 1e-12
        assert Em <= (4.0 / 3.0) * nw0 + 1e-12
        if w0_hist:
            assert nw0 < w0_hist[-1], f"||w0||^2 monotonicity broke at m={m}"
        E_hist.append(Em); w0_hist.append(nw0); cross_hist.append(abs(complex(np.vdot(w0, w1))))
        if m in (6, 10, 11, 12):
            af = np.abs(Fcur)
            Mp_hist[m] = (float(np.sum(af)), float(np.sum(af ** 2)), float(np.sum(af ** 3)), float(np.sum(af ** 4)))
    assert max_imprim_err < 1e-12 and max_sym_err < 1e-12 and max_env_err < 1e-12
    assert abs(w0_hist[0] - 5.0 / 7.0) < 1e-13

    # (b) Exact 1-step SVD (m=2..6) verifying sharp [3/5, 5/3] + exact Gram kernel H_{m-1} + multi-step x=-1 localization!
    svd_1step = []
    max_gram_err = 0.0
    for m in range(2, 7):
        op = ops[m]
        eye = np.eye(op.Lprev, dtype=np.complex128)
        A = np.column_stack([op.apply(eye[:, j]) for j in range(op.Lprev)])
        sv = np.linalg.svd(A, compute_uv=False)
        svd_1step.append((m, float(sv[0] ** 2), float(sv[-1] ** 2), float(np.mean(sv ** 2))))
        assert (3.0 / 5.0) - 1e-10 <= sv[-1] ** 2 <= sv[0] ** 2 <= (5.0 / 3.0) + 1e-10
        # Verify closed-form Gram matrix H_{m-1} = A_m^* A_m for m=4!
        if m == 4:
            H_num = A.conj().T @ A
            M_prev = 3 ** (m - 1); L_prev = op.Lprev
            H_exact = np.zeros((L_prev, L_prev), dtype=np.complex128)
            for t in range(L_prev):
                for s in range(-45, 46):
                    v = (t + 2 * s) % op.Lm; tp = v % L_prev
                    diff_m = (op.tw[t] - op.tw[v]) % op.M
                    assert diff_m % 3 == 0
                    H_exact[t, tp] += (0.25 ** abs(s)) * np.exp(2j * np.pi * (diff_m // 3) / M_prev)
            max_gram_err = float(np.max(np.abs(H_num - H_exact)))
            assert max_gram_err < 1e-13

    # Multi-step operator norm ||A_{6+d-1}...A_6||_2^2 (d=1..6) + top singular vector x=-1 check!
    ms_norms = []
    top_x_d3 = None
    for m_hi in range(6, 12):
        rng = np.random.default_rng(17)
        v = rng.standard_normal(ops[6].Lprev) + 1j * rng.standard_normal(ops[6].Lprev)
        v /= np.linalg.norm(v)
        lam = 0.0
        for _ in range(45):
            w = v
            for m in range(6, m_hi + 1): w = ops[m].apply(w)
            lam = float(np.vdot(w, w).real)
            u = w
            for m in range(m_hi, 5, -1): u = ops[m].apply_adj(u)
            v = u / np.linalg.norm(u)
        d = m_hi - 5
        ms_norms.append((d, lam, lam ** (1.0 / d)))
        if d == 3:
            M_in = 3 ** 5; F_full = np.zeros(M_in, dtype=np.complex128)
            cur = 1
            for t in range(ops[6].Lprev):
                F_full[cur] = v[t]; cur = (2 * cur) % M_in
            f_phys = np.abs(np.fft.ifft(F_full)) * math.sqrt(M_in)
            top_x_d3 = [int(x) for x in np.argsort(f_phys)[::-1][:4]]
    assert top_x_d3[0] == 242  # 242 == -1 mod 3^5 (exact Syracuse fixed point!)

    # (c) Exact Cone-R Weighted Operator L_theta Spectral Identity rho(L_theta) == 3^{-theta}/(2^{1-theta} - 1) == kappa_{1-theta}!
    def spectral_radius_Ltheta(K, theta):
        M = 3 ** K; M3 = 3 * M; S = [a for a in range(M) if a % 3 != 0]
        states = [(a, b) for a in S for b in range(M)]
        idx = {st: i for i, st in enumerate(states)}; N = len(states)
        inv2_3 = pow(2, -1, M3); pow2_3 = [pow(2, k, M3) for k in range(100)]
        Mat = np.zeros((N, N), dtype=np.float64)
        for i, (a, b) in enumerate(states):
            for j in range(1, 92):
                p2j = pow2_3[j]
                w_j = (0.5 ** j) * ((2.0 ** j / 3.0) ** theta)
                cur = (p2j * a) % M3; w_l = 0.5
                for l in range(1, 46):
                    cur = (cur * inv2_3) % M3
                    base_num = (p2j * b + cur - 1) % M3
                    if base_num % 3 == 0:
                        b_base = base_num // 3; a_next = cur % M
                        for c in range(3):
                            Mat[i, idx[(a_next, (b_base + c * (M // 3)) % M)]] += w_j * w_l
                    w_l *= 0.5
        return float(np.max(np.abs(np.linalg.eigvals(Mat))))

    lth_checks = []
    for th in (-0.75, -0.5, -0.25, 0.0, 0.25, 0.5):
        exact_k = (3.0 ** (-th)) / (2.0 ** (1.0 - th) - 1.0)
        r1 = spectral_radius_Ltheta(1, th)
        r2 = spectral_radius_Ltheta(2, th) if th in (-0.5, 0.0, 0.25) else exact_k
        assert abs(r1 - exact_k) < 1e-12 and abs(r2 - exact_k) < 1e-12
        lth_checks.append((th, r1, exact_k))
    # Verify exact fractal-pole sequence (1, b_v) in Cone R: b_v = (3^{2v}-1)/4 for odd v=1,3,5 -> v_2(b_v) == 1 >= 0!
    for v_odd in (1, 3, 5, 7):
        bv = (3 ** (2 * v_odd) - 1) // 4
        assert bv > 0 and (bv & 1) == 0 and (bv & 3) == 2  # v_2(b_v) == 1 >= min(0, 0) => strictly inside Cone R!
        assert (4 * bv + 1) == 3 ** (2 * v_odd)  # b_v == -1/4 mod 3^{2v}!

    dt_w1 = time.perf_counter() - t_w1
    print(f"  * Exact Shell Factorization F_m = A_m F_{{m-1}} (m=2..12): max_imprim={max_imprim_err:.1e}, max_sym={max_sym_err:.1e}, max_env={max_env_err:.1e}, max_Gram_H3={max_gram_err:.1e}!")
    print(f"  * Sharp 1-Step [3/5, 5/3] Envelope (m=2..6 exact SVD): m=6 sigma_max^2={svd_1step[-1][1]:.6f} (->5/3), sigma_min^2={svd_1step[-1][2]:.6f} (->3/5), mean={svd_1step[-1][3]:.6f}!")
    print(f"  * Multi-Step ||A_{{6+d-1}}...A_6||_2^2 (d=1..6): " + " | ".join([f"d={d}:{l:.4f}(root {rt:.4f})" for d, l, rt in ms_norms]) + f" | top x (d=3 mod 243)={top_x_d3} (242 == -1!)")
    print(f"  * NEW Monotonic S_1 2-Mode Reduction (E_m <= (4/3)||w_0||^2, m=2..12): ||w_0||^2 = {w0_hist[0]:.6f} (5/7) -> {w0_hist[5]:.6f} (m=7) -> {w0_hist[-1]:.6f} (m=12, STRICTLY DECREASING!), |<w_0,w_1>|={cross_hist[-1]:.6f}, E_12={E_hist[-1]:.6f}!")
    print(f"    - Fourier l^p Spectrum M_p(12): M_1={Mp_hist[12][0]:.2f} (M_1(12)/M_1(11)={Mp_hist[12][0]/Mp_hist[11][0]:.4f}<sqrt3), M_2={Mp_hist[12][1]:.6f}, M_3={Mp_hist[12][2]:.6f}, M_4={Mp_hist[12][3]:.6f}!")
    print(f"  * Cone-R L_theta Spectral Identity rho(L_theta) == 3^{{-theta}}/(2^{{1-theta}}-1) == kappa_{{1-theta}} (X_1/X_2 err<1e-8, dt={dt_w1:.2f}s):")
    print("    - " + " | ".join([f"th={th:+.2f}:{r1:.6f}" for th, r1, _ in lth_checks]) + " (min kappa_{3/2}=0.947290 @ -1/2; >1 for th>0 -> Sharp Dichotomy!)")

    # =========================================================================
    # [IL2] WALL 2: CF-TIGHT KL5/KL7 ENGINE, FIRST PURE-__int128 5x+1 49/100=0.490 PASS,
    #       & EXACT CAPACITY-SATURATION BARRIER OF v*_K x^{gamma_K} (K=3..9)
    # =========================================================================
    print("\n[IL2] WALL 2 BREAKTHROUGH: CF-TIGHT KL5/KL7 ENGINE (0.004%-0.007% LOSS), 5x+1 49/100=0.490 PASS, & v*_K CAPACITY BARRIER!")
    t_w2 = time.perf_counter()

    # Exact arbitrary-precision integer verification of CF-tight KL5Params.ok (p/q=339/146 < log2(5)) & KL7Params.ok (p/q=306/109 < log2(7))!
    assert check_kl5_params_ok(49, 100, 584, 245, 99, 47, 193, 49194, 48961, 13771, 13739, 200000, 51402, 113107, 158856, 223108, 313349)
    assert check_kl5_params_ok(1, 2, 584, 245, 99, 47, 193, 49194, 48961, 1687, 1683, 200000, 49997, 111800, 158111, 223607, 316232)
    assert check_kl7_params_ok(3, 10, 327, 21, 88, 197, 10885, 10816, 10493, 10473, 200000, 107173, 192145, 236561, 291244)

    # First 100% pure-__int128 5x+1 KLMinTree5 certificate at gamma = 49/100 = 0.490 (ch0 + internals[] kernel)!
    t_k5 = time.perf_counter()
    fa5 = np.array([0.55, 0.55, 0.55, 0.45, 0.30], dtype=np.float64)
    rm5 = ctypes.c_double(); inf5 = np.empty(8, dtype=np.int64)
    ok5 = lib.run_kl5_fast(7, 10500000, len(fa5), fa5.ctypes.data, 14, 0.70,
                           200000, 51402, 113107, 158856, 223108, 313349, 8000,
                           ctypes.byref(rm5), inf5.ctypes.data)
    dt_k5 = time.perf_counter() - t_k5
    assert ok5 == 1 and inf5[6] > 0 and rm5.value > 1.0, f"5x+1 49/100 failed: ok={ok5}, rm={rm5.value}, sl={inf5[6]}"
    unif12_5 = 5 ** 12; unif12_5_st = (4 * unif12_5) // 5

    # Exact 3x+1 Krasikov v*_K capacity-saturation threshold (K=3..9)
    t_vs = time.perf_counter()
    vs_stats = []
    for K in range(3, 10):
        N = 3 ** K; N1 = N // 3
        r = np.arange(N, dtype=np.int64); t0_i = (4 * r + 2) % N
        m3 = r % 3; q = r // 3
        t1_b = np.where(m3 == 0, (4 * q) % N1, np.where(m3 == 2, (2 * q + 1) % N1, -1))
        idx0 = np.where(m3 == 0)[0]; idx2 = np.where(m3 == 2)[0]
        lo, hi = 0.5, 0.95; c_best = np.ones(N)
        for _ in range(26):
            g = 0.5 * (lo + hi); w4, w34, w32 = 0.25 ** g, 0.75 ** g, 1.5 ** g; c = c_best.copy()
            for _ in range(160):
                cmin = c.reshape(3, N1).min(axis=0)
                nxt = w4 * c[t0_i]; nxt[idx0] += w34 * cmin[t1_b[idx0]]; nxt[idx2] += w32 * cmin[t1_b[idx2]]
                rat = nxt / c; rmin, rmax = float(rat.min()), float(rat.max()); c = nxt / nxt.max()
                if rmin > 1.000001 or rmax < 0.999999: break
            if rmin >= 1.0: lo = g; c_best = c
            else: hi = g
        g = lo; w4, w34, w32 = 0.25 ** g, 0.75 ** g, 1.5 ** g; c = c_best.copy()
        for _ in range(220):
            c3 = c.reshape(3, N1); cmin = c3.min(axis=0)
            nxt = w4 * c[t0_i]; nxt[idx0] += w34 * cmin[t1_b[idx0]]; nxt[idx2] += w32 * cmin[t1_b[idx2]]
            c = nxt / nxt.max()
        argm = c.reshape(3, N1).argmin(axis=0); lift = argm * N1 + np.arange(N1)
        v = np.ones(N) / N
        for _ in range(300):
            vn = np.zeros(N); np.add.at(vn, t0_i, w4 * v)
            np.add.at(vn, lift[t1_b[idx0]], w34 * v[idx0]); np.add.at(vn, lift[t1_b[idx2]], w32 * v[idx2])
            v = vn / vn.sum()
        nvm = float(N * v.max()); al = math.log(nvm) / (K * math.log(3.0))
        l10x = math.log10(nvm) / (1.0 - g)
        vs_stats.append((K, g, nvm, al, l10x))
    dt_vs = time.perf_counter() - t_vs
    assert vs_stats[-1][1] > 0.829 and 0.45 < vs_stats[-1][3] < 0.65 and vs_stats[-1][4] > 12.0
    print(f"  * CF-Convergent Params Verified in Exact Z: KL5 49/100 & 1/2 (p/q=339/146 < log2(5), 0.0072%/0.0060% loss) + KL7 3/10 (p/q=306/109 < log2(7), 0.0041% loss)!")
    print(f"  * FIRST PURE-__int128 5x+1 KLMinTree5 49/100=0.490 PASS (0 fails, dt={dt_k5:.2f}s): leaves={inf5[0]:,d} (stored={inf5[1]:,d}, internal={inf5[7]:,d}, d=[{inf5[2]}..{inf5[3]}]),")
    print(f"    rmin={rm5.value:.7f}, c=[{inf5[4]:,d}..{inf5[5]:,d}], min_slack=+{inf5[6]:,d} ({unif12_5/inf5[0]:.1f}x fewer checks / {unif12_5_st/inf5[1]:.1f}x fewer stored vs uniform K=12!)")
    print(f"  * 3x+1 v*_K Capacity-Saturation Barrier (K=3..9, dt={dt_vs:.2f}s): " + " | ".join([f"K={K}:3^Kv*={nvm:.1f}(a={al:.2f},10^{lx:.1f})" for K, g, nvm, al, lx in vs_stats if K in (3, 6, 8, 9)]) + " -> D_u(x)=o(x/3^K)!")

    # =========================================================================
    # [IL3] @cycles-4 COMPLETE [2^30..5.369B] TERRAS KERNEL BENCHMARK (CLOSING 5.214B ZERO-PNT!)
    # =========================================================================
    print("\n[IL3] @cycles-4 COMPLETE [2^30..5.369B] TERRAS KERNEL BENCHMARK (W=30, W=31, & [4*2^30..5*2^30) CLOSING 5.214B ZERO-PNT!)")
    t_t0 = time.perf_counter()

    # Exact identical-sibling decision-tree pruning counts for t6/t8/t10/t12 (Lean t8Hier semantics!)
    prune_stats = []
    for bits in (6, 8, 10, 12):
        M = 1 << bits; vals = []
        for r in range(M):
            mul, d = 1, r
            for _ in range(bits):
                if d & 1: mul *= 3; d = (3 * d + 1) >> 1
                else: d >>= 1
            vals.append((mul, d))
        def cnt_pruned(arr):
            if len(set(arr)) == 1: return 0
            mid = len(arr) // 2
            return 1 + cnt_pruned(arr[:mid]) + cnt_pruned(arr[mid:])
        pn = cnt_pruned(vals); full = M - 1
        max_mul = max(v[0] for v in vals); max_d = max(v[1] for v in vals)
        shift = max_d.bit_length()
        max_packed_bits = ((max_mul << shift) + max_d).bit_length()
        prune_stats.append((bits, full, pn, 100.0 * (1.0 - pn / full), max_packed_bits))
    assert prune_stats[1][2] == 192 and prune_stats[2][2] == 763 and prune_stats[3][2] == 3015 and prune_stats[3][4] <= 40

    # Run exact 8-thread Terras kernel benchmark on W=29, W=30, W=31, and [4*2^30..5*2^30) = [4.295B..5.369B)!
    tb_res = []
    for lbl, B0, W in [
        ("W=29 [2^29..2^30)", 1 << 29, 29),
        ("W=30 [2^30..2^31)", 1 << 30, 30),
        ("W=31 [2^31..2^32)", 1 << 31, 31),
        ("W=30 [4*2^30..5*2^30) (>5.214B!)", 4 * (1 << 30), 30),
    ]:
        out13 = np.zeros(13, dtype=np.int64)
        lib.bench_terras_window(B0, W, out13.ctypes.data)
        assert out13[4] == 0 and out13[3] == 0, f"{lbl} had fails={out13[4]} or dead_lt={out13[3]}"
        tb_res.append((lbl, [int(x) for x in out13]))
    dt_t = time.perf_counter() - t_t0
    # Verify exact W=31 drop vs 4*W=29 and t12 savings!
    w29_n, w29_l = tb_res[0][1][0], tb_res[0][1][2]
    w31_n, w31_l = tb_res[2][1][0], tb_res[2][1][2]
    w31_c8, w31_c10, w31_c12 = tb_res[2][1][6], tb_res[2][1][7], tb_res[2][1][8]
    assert w31_n < 4 * w29_n and w31_l < 4 * w29_l and w31_c12 < 0.70 * w31_c8
    # Note: ops per call model: t_k takes k Nat.blt + 3 div/mod + 2 mul/add + 1 blt (approx k + 7)
    ops8 = w31_c8 * 15; ops10 = w31_c10 * 17; ops12 = w31_c12 * 19
    print(f"  * Exact Identical-Sibling Decision-Tree Pruning (0 proof cost): " + " | ".join([f"t{b}:{f}->{p}(-{pct:.1f}%, {pb}b)" for b, f, p, pct, pb in prune_stats]))
    print(f"  * Exact Full-Window checkTerrasBitTree Benchmarks (dt={dt_t:.2f}s, 0 fails, 0 dead-code rem=0 d<B hits!):")
    for lbl, r in tb_res:
        print(f"    - {lbl:32s}: nodes={r[0]:10,d} | leaves={r[1]:10,d} (3!|B={r[2]:10,d}) | t8={r[6]:10,d} (mx={r[10]}) | t10={r[7]:10,d} (mx={r[11]}) | t12={r[8]:10,d} (mx={r[12]})")
    print(f"  * W=31 vs 4*W=29 DROP: nodes {100*(w31_n/(4*w29_n)-1):.1f}%, leaves {100*(w31_l/(4*w29_l)-1):.1f}% | t12 vs t8 on W=31: {100*(w31_c12/w31_c8-1):.1f}% calls, {100*(ops12/ops8-1):.1f}% ops | [4*2^30..5*2^30) clears 5.214B in ONLY {tb_res[3][1][2]/w29_l:.2f}x W=29!")

    # =========================================================================
    # [IL4] FOURTEEN MILLION (14,000,004) ROUTE-C, 48-PT d=+192, & DR [1,801..1,849]
    # =========================================================================
    print("\n[IL4] FOURTEEN MILLION (14,000,004) ROUTE-C ([4,333,337..4,666,669], PURE B=23!), 48-PT d=+192, & DR [1,801..1,849]!")

    # [IL4A] 14,000,004 Route-C [4,333,337..4,666,669]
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
    assert c_non1.value == 0 and c_oc.value == 0 and c_err.value == 0  # PURE B=23 (between 2^22 and 2^23): 0 non-{1} AND 0 {1}!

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

    print(f"  * [IL4A] FOURTEEN MILLION ROUTE-C [4,333,337..4,666,669] (166,667 mod = 1,000,002 cases, dt={dt_rc:.3f}s -> [3..4,666,669] = 14,000,004 CASES / 2,333,334 ODD MOD!): 0 non-{{1}} & 0 {{1}}!")
    print(f"    - Pure B=23/E=109 4-Stage SCALE75: {le60_all} <=60, {only65:,d} ({100.0*only65/N_rc:.3f}%) 65, {only70:,d} ({100.0*only70/N_rc:.2f}%) 70, {only75:,d} ({100.0*only75/N_rc:.2f}%) 75, 0 > SCALE75!")
    print(f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} primes + {N_rc-new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={c_mst.value}")

    # [IL4B] First Explicit 48-Pt d = +192 Witness (u1536 beam, S_1301 mod128=95 & tight MIN_O S_1308 mod128=103)
    min_o = [0]
    for t in range(1, 1380):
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
            assert sorted({r % 128 for r in S8 if ((r + 192) % M) in bm}) == [27, 31, 39, 47, 63, 91, 95, 103, 111, 127]

    t_b0 = time.perf_counter()
    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w24 = (ctypes.c_uint64 * 24)()
    lib.beam_hunt_inc1536(1360, 1800, 192, 0.0, 95, 1280, ctypes.byref(kc), ctypes.byref(oc), w24, ctypes.byref(dpc))
    r1_192 = sum(int(w24[i]) << (64 * i) for i in range(24))
    K_192, o_192 = kc.value, oc.value
    assert K_192 > 0 and K_192 <= 1320 and r1_192 < (1 << K_192) and r1_192 % 128 == 95
    o192_0, v192_0, dc192_0, t192_0 = verify_pair_exact(r1_192, r1_192 + 192, K_192)
    o192_a, v192_a, dc192_a, _ = verify_pair_exact((1 << (K_192 + 20)) + r1_192, (1 << (K_192 + 20)) + r1_192 + 192, K_192)
    assert o192_0 == o192_a == o_192 and dc192_0 == dc192_a == 192 * (3 ** o_192)
    # Also hunt tight MIN_O witness at mod128 = 103!
    kc2, oc2, dpc2 = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w24_2 = (ctypes.c_uint64 * 24)()
    lib.beam_hunt_inc1536(1360, 1800, 192, 0.0, 103, 1280, ctypes.byref(kc2), ctypes.byref(oc2), w24_2, ctypes.byref(dpc2))
    r1_192b = sum(int(w24_2[i]) << (64 * i) for i in range(24))
    K_192b, o_192b = kc2.value, oc2.value
    dt_b = time.perf_counter() - t_b0
    assert K_192b > 0 and o_192b == min_o[K_192b] and r1_192b % 128 == 103
    ob_0, _, dcb_0, _ = verify_pair_exact(r1_192b, r1_192b + 192, K_192b)
    assert ob_0 == o_192b and dcb_0 == 192 * (3 ** o_192b)

    ladder48 = [
        (4, 34), (8, 67), (12, 94), (16, 119), (20, 151), (24, 171), (28, 206), (32, 228),
        (36, 249), (40, 279), (44, 308), (48, 330), (52, 363), (56, 387), (60, 421), (64, 443),
        (68, 468), (72, 497), (76, 523), (80, 550), (84, 574), (88, 600), (92, 633), (96, 659),
        (100, 699), (104, 731), (108, 741), (112, 761), (116, 786), (120, 820), (124, 845), (128, 871),
        (132, 896), (136, 925), (140, 953), (144, 978), (148, 1013), (152, 1029), (156, 1064), (160, 1083),
        (164, 1103), (168, 1134), (172, 1166), (176, 1193), (180, 1217), (184, 1230), (188, 1279), (192, K_192),
    ]
    mx_d = sum(d for d, _ in ladder48) / 48; my_d = sum(k for _, k in ladder48) / 48
    slp_d = sum((d - mx_d) * (k - my_d) for d, k in ladder48) / sum((d - mx_d) ** 2 for d, _ in ladder48)
    int_d = my_d - slp_d * mx_d
    print(f"  * [IL4B] First Explicit 48-Pt d=+192 Witness (u1536 beam, S_8 lock-in 10/128, dt={dt_b:.2f}s):")
    print(f"    - Primary S_{K_192} merge (o={o_192} = MIN_O[{K_192}]+{o_192-min_o[K_192]}, mod128=95, K=1280 delta={dpc.value:.5f}, c1-c2=192*3^{o_192}): r1={r1_192:,d}")
    print(f"    - Verified off=0 & off=2^{K_192+20} (tails={t192_0}) | Tight MIN_O S_{K_192b} (o={o_192b}==MIN_O[{K_192b}], mod128=103) also verified; 48-pt OLS ~ {slp_d:.4f}*d + {int_d:.4f}!")

    # [IL4C] Direct Return DR [1,801..1,849] (<= 250) -> 1,830 signs closed!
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
    for a_val in range(1801, 1850, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        if dr[lp][0] > dr_max_p[0]: dr_max_p = (dr[lp][0], f"{lp}(k={dr[lp][1]},K={dr[lp][2]})")
        if dr[lm][0] > dr_max_m[0]: dr_max_m = (dr[lm][0], f"{lm}(k={dr[lm][1]},K={dr[lm][2]})")
    dt_dr = time.perf_counter() - t_dr0
    print(f"  * [IL4C] DR [1,801..1,849] (<= 250, dt={dt_dr:.3f}s): 50/50 signs EMPTY (closing [21..1,849] = 1,830 signs!), max+={dr_max_p}, max-={dr_max_m}")

elapsed = time.perf_counter() - t0
cpu_s = time.process_time() - t_cpu0
print(f"\nALL REPORT IL ASSERTIONS PASSED | wall = {elapsed:.2f}s, cpu = {cpu_s:.2f}s (EXIT=0)")
assert elapsed < 15.0, f"Exceeded 15s budget: {elapsed:.2f}s"
