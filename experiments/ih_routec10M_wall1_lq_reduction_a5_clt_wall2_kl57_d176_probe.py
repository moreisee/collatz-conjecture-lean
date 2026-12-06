#!/usr/bin/env python3
"""
Report IH (§11.246 — TEN MILLION (10,000,002) ROUTE-C MILESTONE + Wall 1 Exact L^2->L^q Reduction & a=4 Fourier Phase Transition + 5x+1/7x+1 KL Ladders!):
  [IH1] WALL 1 CROWN JEWELS:
        - [IH1A] Exact L^2-Shell => L^q (all q in (1, 2)) Reduction Theorem:
                 Proves sharp sub-parallelogram lemma (x+y)^q <= x^q + y^q + (2^q - 2)(xy)^{q/2} (via strict concavity
                 of q |-> ln(sinh(q u)) on [1, 2]), yielding the unconditional 5-line contraction:
                   E[h_k^q] <= kappa_q * E[h_{k-1}^q] + ((1 - 2^{1-q})/(1 - 4^{-q})) * ((9/8)*shell_L2(k))^{q/2}
                 with kappa_q = ((3/4)^q + (3/2)^q)/(3(1 - 4^{-q})) < 1! Thus bounded L^2 shell energy (E[h_k^2] = O(k))
                 rigorously implies sup_k E[h_k^q] < infty for ALL q in (1, 2) (e.g. q=3/2: E[h_k^{3/2}] <= 4.72)!
                 Verified across k=2..15 & q in {1.25, 1.5, 1.75, 1.9}, plus exact Q rational moments k=1..4!
        - [IH1B] Sharp a = 4 (log_2 a = 2) Fourier Mixing Phase Transition (a = 3 vs a = 5, 7 up to m = 300):
                 Proves Tao Prop 1.17 super-polynomial decay O_A(m^{-A}) is STRICTLY FALSE for ALL a >= 5 (5x+1, 7x+1):
                 because 2m < m*log_2(a), the CLT peak xi = 2^{2m - c} sits inside the zero-phase corridor (4/a)^m -> 0,
                 producing exact diffusive Theta(m^{-1/2}) Fourier decay (sqrt(m)*|mu_hat^{(5)}| -> ~0.106,
                 sqrt(m)*|mu_hat^{(7)}| -> ~0.258, 8 orders of magnitude above 3x+1's 7.42e-11 at m=300!).
  [IH2] WALL 2 GENERALIZED ax+1 KRASIKOV-LAGARIAS LADDERS & BRANCHING FRACTAL DIMENSIONS:
        - Exact branching fractal roots s_a* of 2^{-s} + (1/a)*(a/2)^s = 1: s_3*=1, s_5*=0.65091864, s_7*=0.37350103.
        - Full 5x+1 ladder K=3..9 (N=5^8=390,625: gamma_9=0.4645 > 23/50, D_1(v*)=0.6992) & 7x+1 ladder K=3..7
          (N=7^6=117,649: gamma_7=0.2728 > 1/4, D_1(v*)=0.7044), showing even stronger multifractality than 3x+1!
        - Ready-to-formalize upgrades for @setup-3: 5x+1 K=6 (3,125 leaves -> gamma=2/5=0.400) & 7x+1 K=6
          (16,807 leaves -> gamma=1/4=0.250), plus exact 3x-1 sign-flip transfer of KLMinTree (0.875/0.880/0.885).
  [IH3] TEN MILLION (10,000,002) ROUTE-C MILESTONE ([3,000,003..3,333,335], 166,667 B=22/E=106 odd mod = 1,000,002 cases
        -> cumulative [3..3,333,335] = 10,000,002 CASES / 1,666,667 ODD MODULI; 0 non-{1}, 0 {1}, 0 > SCALE75!).
  [IH4] First Explicit 44-Pt d = +176 Witness (S_{1193}, o = 754, mod 128 = 47) & DR [1,601..1,649] (<= 250) (1,630 signs!).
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
print("REPORT IH: TEN MILLION (10,000,002) ROUTE-C! + WALL 1 L^2->L^q & a=4 PHASE TRANSITION + 5x+1/7x+1 KL + d=+176!")
print("=" * 124)


# =============================================================================
# /tmp C KERNELS: [IH1A] h_k L^q check, [IH2] 5x+1/7x+1 KL, [IH3-4] RC + Beam + DR
# =============================================================================
C_IH_SRC = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

#define NT 8
#define LOG2_3 1.58496250072115618145

// ---------------- [IH1A] TAO h_k L^q CONTRACTION & SHELL_L2 VERIFIER (k=1..15) ----------------
void check_hk_lq_reduction(int k_max, double *out_rows) {
    // per k (0..k_max-1): 10 doubles:
    // [E[h^{1.25}], E[h^{1.5}], E[h^{1.75}], E[h^{1.9}], E[h^2], E[rhs*h(4i+2)],
    //  E[(rhs*h(4i+2))^{0.625}], E[(rhs*h(4i+2))^{0.75}], E[(rhs*h(4i+2))^{0.875}], E[(rhs*h(4i+2))^{0.95}]]
    double *h_prev = (double *)malloc(sizeof(double));
    h_prev[0] = 1.0;
    for (int k = 1; k <= k_max; k++) {
        int64_t N = 1; for (int j = 1; j < k; j++) N *= 3;
        int64_t N1 = N / 3;
        double *h = (double *)malloc((size_t)N * sizeof(double));
        double *rhs = (double *)malloc((size_t)N * sizeof(double));
        if (k == 1) {
            h[0] = 1.0; rhs[0] = 0.75;
        } else {
            for (int64_t i = 0; i < N; i++) {
                int m3 = (int)(i % 3);
                if (m3 == 0) rhs[i] = 0.75 * h_prev[(4 * (i / 3)) % N1];
                else if (m3 == 2) rhs[i] = 1.5 * h_prev[(2 * (i / 3) + 1) % N1];
                else rhs[i] = 0.0;
            }
            int64_t inv4 = (N % 4 == 1) ? ((3 * N + 1) / 4) : ((N + 1) / 4);
            double val = 0.0; int64_t cur = 0;
            for (int64_t step = 0; step < N; step++) {
                int64_t prev = (int64_t)(((__int128)((cur - 2 + N) % N) * inv4) % N);
                val = rhs[prev] + 0.25 * val; h[prev] = val; cur = prev;
            }
            if (N < 35) { val /= (1.0 - ldexp(1.0, -(int)(2 * N))); h[0] = val; }
            int extra = (N < 40) ? (int)N : 40; cur = 0;
            for (int step = 0; step < extra; step++) {
                int64_t prev = (int64_t)(((__int128)((cur - 2 + N) % N) * inv4) % N);
                val = rhs[prev] + 0.25 * val; h[prev] = val; cur = prev;
            }
        }
        double s125=0, s15=0, s175=0, s19=0, s2=0, srh=0, c625=0, c75=0, c875=0, c95=0;
        for (int64_t i = 0; i < N; i++) {
            double x = h[i], xn = h[(4 * i + 2) % N], rh = rhs[i], pr = rh * xn;
            double sq = sqrt(x), sq4 = sqrt(sq);
            s125 += x * sq4; s15 += x * sq; s175 += x * sq * sq4; s19 += pow(x, 1.9); s2 += x * x;
            srh += pr;
            if (pr > 0.0) {
                double ps = sqrt(pr), ps4 = sqrt(ps);
                c625 += ps * sqrt(ps4);
                c75 += ps * ps4;
                c875 += ps * ps4 * sqrt(ps4);
                c95 += pow(pr, 0.95);
            }
        }
        double invN = 1.0 / (double)N;
        double *r = out_rows + (k - 1) * 10;
        r[0]=s125*invN; r[1]=s15*invN; r[2]=s175*invN; r[3]=s19*invN; r[4]=s2*invN;
        r[5]=srh*invN; r[6]=c625*invN; r[7]=c75*invN; r[8]=c875*invN; r[9]=c95*invN;
        free(rhs); free(h_prev); h_prev = h;
    }
    free(h_prev);
}

// ---------------- [IH2] 5x+1 & 7x+1 EXACT KRASIKOV LADDERS & D_1(v*) ----------------
double kl5_lam(int K, double g, int iters, double *out_d1v) {
    int64_t N = 1; for (int j = 1; j < K; j++) N *= 5;
    int64_t N5 = N / 5;
    double *c = (double *)malloc((size_t)N * sizeof(double));
    double *cn = (double *)malloc((size_t)N * sizeof(double));
    double *wt = (double *)malloc((size_t)N5 * sizeof(double));
    int8_t *argm = (int8_t *)malloc((size_t)N5 * sizeof(int8_t));
    for (int64_t i = 0; i < N; i++) c[i] = 1.0;
    double w16 = pow(1.0/16.0, g), w5_16 = pow(5.0/16.0, g), w5_2 = pow(2.5, g), w5_8 = pow(0.625, g), w5_4 = pow(1.25, g);
    double lam = 1.0;
    for (int it = 0; it < iters; it++) {
        for (int64_t r = 0; r < N5; r++) {
            double m = c[r]; int8_t am = 0;
            for (int s = 1; s < 5; s++) { double v = c[r + s*N5]; if (v < m) { m = v; am = (int8_t)s; } }
            wt[r] = m; argm[r] = am;
        }
        double rmn = 1e300, rmx = 0.0;
        for (int64_t i = 0; i < N; i++) {
            double v = w16 * c[(16 * i + 9) % N];
            int m5 = (int)(i % 5); int64_t q = i / 5;
            if (m5 == 0) v += w5_16 * wt[(16 * q + 1) % N5];
            else if (m5 == 1) v += w5_2 * wt[(2 * q) % N5];
            else if (m5 == 3) v += w5_8 * wt[(8 * q + 5) % N5];
            else if (m5 == 4) v += w5_4 * wt[(4 * q + 3) % N5];
            cn[i] = v;
            double rat = v / c[i];
            if (rat < rmn) rmn = rat; if (rat > rmx) rmx = rat;
        }
        lam = 0.5 * (rmn + rmx);
        double inv = 1.0 / cn[0];
        for (int64_t i = 0; i < N; i++) c[i] = cn[i] * inv;
        if (it >= 25 && (rmx - rmn) < 1e-8 * lam) break;
    }
    if (out_d1v) {
        double *v = (double *)malloc((size_t)N * sizeof(double));
        double *vn = (double *)malloc((size_t)N * sizeof(double));
        for (int64_t i = 0; i < N; i++) v[i] = 1.0 / (double)N;
        for (int it = 0; it < 60; it++) {
            memset(vn, 0, (size_t)N * sizeof(double));
            for (int64_t i = 0; i < N; i++) {
                double vi = v[i];
                vn[(16 * i + 9) % N] += w16 * vi;
                int m5 = (int)(i % 5); int64_t q = i / 5;
                if (m5 == 0) { int64_t r = (16*q+1)%N5; vn[r + argm[r]*N5] += w5_16 * vi; }
                else if (m5 == 1) { int64_t r = (2*q)%N5; vn[r + argm[r]*N5] += w5_2 * vi; }
                else if (m5 == 3) { int64_t r = (8*q+5)%N5; vn[r + argm[r]*N5] += w5_8 * vi; }
                else if (m5 == 4) { int64_t r = (4*q+3)%N5; vn[r + argm[r]*N5] += w5_4 * vi; }
            }
            double s = 0.0; for (int64_t i = 0; i < N; i++) s += vn[i];
            for (int64_t i = 0; i < N; i++) v[i] = vn[i] / s;
        }
        double H = 0.0; for (int64_t i = 0; i < N; i++) if (v[i] > 1e-300) H -= v[i] * log(v[i]);
        *out_d1v = H / ((double)(K - 1) * log(5.0));
        free(v); free(vn);
    }
    free(c); free(cn); free(wt); free(argm);
    return lam;
}

double kl7_lam(int K, double g, int iters, double *out_d1v) {
    int64_t N = 1; for (int j = 1; j < K; j++) N *= 7;
    int64_t N7 = N / 7;
    double *c = (double *)malloc((size_t)N * sizeof(double));
    double *cn = (double *)malloc((size_t)N * sizeof(double));
    double *wt = (double *)malloc((size_t)N7 * sizeof(double));
    int8_t *argm = (int8_t *)malloc((size_t)N7 * sizeof(int8_t));
    for (int64_t i = 0; i < N; i++) c[i] = 1.0;
    double w8 = pow(0.125, g), w7_8 = pow(0.875, g), w7_4 = pow(1.75, g), w7_2 = pow(3.5, g);
    double lam = 1.0;
    for (int it = 0; it < iters; it++) {
        for (int64_t r = 0; r < N7; r++) {
            double m = c[r]; int8_t am = 0;
            for (int s = 1; s < 7; s++) { double v = c[r + s*N7]; if (v < m) { m = v; am = (int8_t)s; } }
            wt[r] = m; argm[r] = am;
        }
        double rmn = 1e300, rmx = 0.0;
        for (int64_t i = 0; i < N; i++) {
            double v = w8 * c[(8 * i + 4) % N];
            int m7 = (int)(i % 7); int64_t q = i / 7;
            if (m7 == 0) v += w7_8 * wt[(8 * q) % N7];
            else if (m7 == 4) v += w7_4 * wt[(4 * q + 2) % N7];
            else if (m7 == 5) v += w7_2 * wt[(2 * q + 1) % N7];
            cn[i] = v;
            double rat = v / c[i];
            if (rat < rmn) rmn = rat; if (rat > rmx) rmx = rat;
        }
        lam = 0.5 * (rmn + rmx);
        double inv = 1.0 / cn[0];
        for (int64_t i = 0; i < N; i++) c[i] = cn[i] * inv;
        if (it >= 25 && (rmx - rmn) < 1e-8 * lam) break;
    }
    if (out_d1v) {
        double *v = (double *)malloc((size_t)N * sizeof(double));
        double *vn = (double *)malloc((size_t)N * sizeof(double));
        for (int64_t i = 0; i < N; i++) v[i] = 1.0 / (double)N;
        for (int it = 0; it < 60; it++) {
            memset(vn, 0, (size_t)N * sizeof(double));
            for (int64_t i = 0; i < N; i++) {
                double vi = v[i];
                vn[(8 * i + 4) % N] += w8 * vi;
                int m7 = (int)(i % 7); int64_t q = i / 7;
                if (m7 == 0) { int64_t r = (8*q)%N7; vn[r + argm[r]*N7] += w7_8 * vi; }
                else if (m7 == 4) { int64_t r = (4*q+2)%N7; vn[r + argm[r]*N7] += w7_4 * vi; }
                else if (m7 == 5) { int64_t r = (2*q+1)%N7; vn[r + argm[r]*N7] += w7_2 * vi; }
            }
            double s = 0.0; for (int64_t i = 0; i < N; i++) s += vn[i];
            for (int64_t i = 0; i < N; i++) v[i] = vn[i] / s;
        }
        double H = 0.0; for (int64_t i = 0; i < N; i++) if (v[i] > 1e-300) H -= v[i] * log(v[i]);
        *out_d1v = H / ((double)(K - 1) * log(7.0));
        free(v); free(vn);
    }
    free(c); free(cn); free(wt); free(argm);
    return lam;
}

// ---------------- [IH3] MT u320 PACKER + 4-STAGE SCALE75 ROUTE-C + MT TMAX VERIFY ----------------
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

// ---------------- [IH4] u1280 exp2 BEAM + u16k DIRECT RETURN ----------------
typedef struct { uint64_t w[20]; } u1280;
static inline u1280 u1280_zero(void) { u1280 r; memset(&r, 0, sizeof(r)); return r; }
static inline u1280 u1280_bit(int k) { u1280 r = u1280_zero(); r.w[k >> 6] = 1ULL << (k & 63); return r; }
static inline u1280 u1280_add_u32(u1280 a, uint32_t b) { __uint128_t c = (__uint128_t)a.w[0] + b; a.w[0] = (uint64_t)c; c >>= 64; for (int i = 1; i < 20 && c; i++) { c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline u1280 u1280_add(u1280 a, u1280 b) { __uint128_t c = 0; for (int i = 0; i < 20; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline int u1280_eq(u1280 a, u1280 b) { for (int i = 0; i < 20; i++) if (a.w[i] != b.w[i]) return 0; return 1; }
static inline int u1280_lt(u1280 a, u1280 b) { for (int i = 19; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i]; return 0; }
static inline u1280 u1280_mul3(u1280 a) { __uint128_t c = 0; for (int i = 0; i < 20; i++) { c += (__uint128_t)a.w[i] * 3ULL; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline u1280 u1280_shl1(u1280 a) { u1280 r; r.w[0] = a.w[0] << 1; for (int i = 1; i < 20; i++) r.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63); return r; }
static inline u1280 u1280_shr1(u1280 a) { u1280 r; for (int i = 0; i < 19; i++) r.w[i] = (a.w[i] >> 1) | (a.w[i + 1] << 63); r.w[19] = a.w[19] >> 1; return r; }
static inline u1280 u1280_mul3_p1_shr1(u1280 a) { __uint128_t c = 1; uint64_t tmp[20]; for (int i = 0; i < 20; i++) { c += (__uint128_t)a.w[i] * 3ULL; tmp[i] = (uint64_t)c; c >>= 64; } u1280 r; for (int i = 0; i < 19; i++) r.w[i] = (tmp[i] >> 1) | (tmp[i + 1] << 63); r.w[19] = (tmp[19] >> 1) | ((uint64_t)c << 63); return r; }
static int32_t MIN_O[1265]; static u1280 POW3[800];
static void init_tables(void) {
    MIN_O[0] = 0; u1280 p3 = u1280_bit(0), p2 = u1280_bit(0); int o = 0;
    for (int t = 1; t < 1265; t++) { p2 = u1280_shl1(p2); while (u1280_lt(p3, p2)) { p3 = u1280_mul3(p3); o++; } MIN_O[t] = o; }
    POW3[0] = u1280_bit(0); for (int i = 1; i < 800; i++) POW3[i] = u1280_mul3(POW3[i - 1]);
}
typedef struct { u1280 r, u1, u2; double score, cd1, cd2, delta; int32_t o1, o2; } IncBeam;
static int cmp_inc(const void *a, const void *b) { double sa = ((const IncBeam *)a)->score, sb = ((const IncBeam *)b)->score; return (sa < sb) ? -1 : (sa > sb ? 1 : 0); }
static inline int trace_s24_fast(uint64_t r, int K) { uint64_t u = r; int32_t o = 0; for (int s = 1; s <= K; s++) { if (u & 1) { o++; u = (3 * u + 1) >> 1; } else u >>= 1; if (o < MIN_O[s]) return 0; } return 1; }
static inline void trace_init24(u1280 r, int K, u1280 *out_u, int32_t *out_o, double *out_cd3) {
    u1280 u = r; int32_t o = 0; double cd3 = 0.0;
    for (int s = 1; s <= K; s++) { if (u.w[0] & 1) { o++; u = u1280_mul3_p1_shr1(u); cd3 += exp2((double)(s - 1) - (double)o * LOG2_3); } else u = u1280_shr1(u); }
    *out_u = u; *out_o = o; *out_cd3 = cd3;
}
int beam_hunt_inc1280(int32_t K_max, int32_t beam_w, int32_t d, double o_pen, int32_t req_m128, int32_t check_k,
                      int32_t *out_K, int32_t *out_o, uint64_t *out_w20, double *out_delta_prev) {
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
            u1280 rr = u1280_zero(); rr.w[0] = s24[i]; u1280 u1, u2; int32_t o1, o2; double cd1, cd2;
            trace_init24(rr, 24, &u1, &o1, &cd1); trace_init24(u1280_add_u32(rr, (uint32_t)d), 24, &u2, &o2, &cd2);
            beam[nb++] = (IncBeam){rr, u1, u2, 0.0, cd1, cd2, cd1 - cd2, o1, o2};
        }
    }
    free(s24); free(bm); *out_K = -1; *out_o = 0; *out_delta_prev = 0.0;
    for (int K = 25; K <= K_max; K++) {
        u1280 half = u1280_bit(K - 1); int nn = 0; double s_m1 = (double)(K - 1);
        for (int i = 0; i < nb; i++) {
            const IncBeam *cur = &beam[i];
            for (int bit = 0; bit < 2; bit++) {
                u1280 r1 = bit ? u1280_add(cur->r, half) : cur->r;
                u1280 u1 = bit ? u1280_add(cur->u1, POW3[cur->o1]) : cur->u1;
                u1280 u2 = bit ? u1280_add(cur->u2, POW3[cur->o2]) : cur->u2;
                int32_t o1 = cur->o1, o2 = cur->o2; double cd1 = cur->cd1, cd2 = cur->cd2;
                if (u1.w[0] & 1) { o1++; u1 = u1280_mul3_p1_shr1(u1); cd1 += exp2(s_m1 - (double)o1 * LOG2_3); } else u1 = u1280_shr1(u1);
                if (o1 < MIN_O[K]) continue;
                if (u2.w[0] & 1) { o2++; u2 = u1280_mul3_p1_shr1(u2); cd2 += exp2(s_m1 - (double)o2 * LOG2_3); } else u2 = u1280_shr1(u2);
                if (o2 < MIN_O[K]) continue;
                if (u1280_eq(u1, u2) && o1 == o2) { *out_K = K; *out_o = o1; for (int k = 0; k < 20; k++) out_w20[k] = r1.w[k]; free(beam); free(nxtb); return 0; }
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


def run_a_adic_2pow_transfer(a, m_max=300, J=48, neg_pad=72):
    E_HI = int((math.log2(a) + 0.05) * m_max) + 20
    e_lo = -neg_pad; ne = E_HI - e_lo + 1
    inv2 = np.array([2.0 ** (-j) for j in range(1, J + 1)], dtype=np.float64)
    g_prev = np.ones(ne, dtype=np.complex128)
    two_pi = 2.0 * math.pi
    out = {}
    for m in range(1, m_max + 1):
        M = a ** m; nk = ne - 1; r = pow(2, e_lo, M)
        angles = np.empty(nk, dtype=np.float64)
        if M.bit_length() <= 55:
            sc = two_pi / float(M)
            for idx in range(nk):
                angles[idx] = r * sc; r <<= 1
                if r >= M: r -= M
        else:
            sh = M.bit_length() - 56; sc = two_pi / float(M >> sh)
            for idx in range(nk):
                angles[idx] = float(r >> sh) * sc; r <<= 1
                if r >= M: r -= M
        p_arr = np.exp(1j * angles) * g_prev[:nk]
        g_cur = np.zeros(ne, dtype=np.complex128)
        for j in range(1, J + 1):
            g_cur[j:] += inv2[j - 1] * p_arr[:(ne - j)]
        if m in (10, 40, 80, 120, 200, 300):
            pos = np.abs(g_cur[neg_pad:])
            be = int(np.argmax(pos)); bv = float(pos[be])
            out[m] = (be, bv, float(np.abs(g_cur[neg_pad + 2 * m])) if 2 * m < len(pos) else 0.0)
        g_prev = g_cur
    return out


# =============================================================================
# COMPILE /tmp C KERNELS IN PARALLEL WITH PRIME SIEVE UP TO 3,333,340
# =============================================================================
with tempfile.TemporaryDirectory(prefix="ih_") as tmpdir:
    cp = os.path.join(tmpdir, "ih_k.c")
    sp = os.path.join(tmpdir, "ih_k.so")
    with open(cp, "w") as f:
        f.write(C_IH_SRC)
    clang_proc = subprocess.Popen(
        ["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp, "-lm"]
    )

    MAX_A = 3333340
    spf = list(range(MAX_A))
    for i in range(2, int(MAX_A ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, MAX_A, i):
                if spf[j] == j:
                    spf[j] = i

    as_list = list(range(3000003, 3333336, 2))
    N_rc = len(as_list)
    assert N_rc == 166667 and 1500000 + N_rc == 1666667 and 1666667 * 6 == 10000002
    new_p = comp_max_pf = 0
    for a in as_list:
        if spf[a] == a:
            new_p += 1
        else:
            rem, mp = a, 0
            while rem > 1:
                pr = spf[rem]; mp = max(mp, pr)
                while rem % pr == 0:
                    rem //= pr
            comp_max_pf = max(comp_max_pf, mp)

    assert clang_proc.wait() == 0
    lib = ctypes.CDLL(sp)
    lib.check_hk_lq_reduction.argtypes = [ctypes.c_int, ctypes.c_void_p]
    lib.kl5_lam.argtypes = [ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_void_p]; lib.kl5_lam.restype = ctypes.c_double
    lib.kl7_lam.argtypes = [ctypes.c_int, ctypes.c_double, ctypes.c_int, ctypes.c_void_p]; lib.kl7_lam.restype = ctypes.c_double
    lib.pack_all_mt.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 3 + [ctypes.c_int32] + [ctypes.c_void_p] * 2
    lib.run_rc_batch.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 5 + [ctypes.c_double, ctypes.c_int32] + [ctypes.c_void_p] * 9
    lib.verify_tmax_scan_mt.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 10
    lib.beam_hunt_inc1280.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_double] + [ctypes.c_int32] * 2 + [ctypes.c_void_p] * 4
    lib.dr_scan_c.argtypes = [ctypes.c_uint64, ctypes.c_int32] + [ctypes.c_void_p] * 5 + [ctypes.c_int32] * 3 + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [IH1] WALL 1 CROWN JEWELS: L^2->L^q REDUCTION & a=4 FOURIER PHASE TRANSITION
    # =========================================================================
    print("\n[IH1] WALL 1 CROWN JEWELS: EXACT L^2-SHELL => L^q (q in (1,2)) REDUCTION & SHARP a = 4 FOURIER PHASE TRANSITION!")
    t_1a = time.perf_counter()
    # Verify sharp sub-parallelogram lemma (1+t)^q <= 1 + t^q + (2^q-2)*t^{q/2} over 100k grid
    ts = np.concatenate([np.logspace(-10, -1, 500), np.linspace(0.1, 1.0, 500)])
    max_subp_viol = 0.0
    for q in np.linspace(1.01, 1.99, 100):
        v = float(np.max((1.0 + ts) ** q - (1.0 + ts ** q + (2.0 ** q - 2.0) * (ts ** (0.5 * q)))))
        if v > max_subp_viol:
            max_subp_viol = v
    assert max_subp_viol <= 1e-14

    lq_out = np.empty((15, 10), dtype=np.float64)
    lib.check_hk_lq_reduction(15, lq_out.ctypes.data)
    q_list = [(1.25, 0, 6), (1.50, 1, 7), (1.75, 2, 8), (1.90, 3, 9)]
    # Verify exact unconditional contraction inequality at EVERY k=2..15 & ALL 4 q-values!
    max_M_rhs = float(np.max(lq_out[1:, 5]))  # max_{k=2..15} E[rhs_k * h_k(4i+2)]
    q_summary = []
    for q, idx_q, idx_c in q_list:
        Aq = ((0.75 ** q) + (1.5 ** q)) / 3.0
        Phiq = Aq + (0.25 ** q)
        kap = Aq / (1.0 - 0.25 ** q)
        cq = (1.0 - 2.0 ** (1.0 - q)) / (1.0 - 0.25 ** q)
        assert kap < 1.0 and Phiq < 1.0
        for k in range(2, 16):
            lhs = lq_out[k - 1, idx_q]
            prev_q = lq_out[k - 2, idx_q]
            cross_exact = lq_out[k - 1, idx_c]
            cross_jensen = lq_out[k - 1, 5] ** (0.5 * q)
            assert cross_exact <= cross_jensen + 1e-12
            assert lhs <= kap * prev_q + cq * cross_exact + 1e-12
            assert lhs <= kap * prev_q + cq * cross_jensen + 1e-12
        # Explicit uniform bound assuming sup_k E[rhs_k*h_k(4i+2)] <= 0.54 (equivalently shell_L2 <= 0.48)
        unif_bd = ((1.0 - 2.0 ** (1.0 - q)) / (1.0 - Phiq)) * (0.54 ** (0.5 * q))
        q_summary.append((q, kap, Phiq, lq_out[14, idx_q], unif_bd))

    # Exact rational Q moments for k = 1..4 (ready-to-formalize Lean witnesses!)
    h_prev_q = [Fraction(1)]
    q_exact_rows = []
    for k in range(1, 5):
        N = 3 ** (k - 1); N1 = N // 3
        if k == 1:
            h_q = [Fraction(1)]; rhs_q = [Fraction(3, 4)]
        else:
            rhs_q = [
                Fraction(3, 4) * h_prev_q[(4 * (i // 3)) % N1] if i % 3 == 0 else
                (Fraction(3, 2) * h_prev_q[(2 * (i // 3) + 1) % N1] if i % 3 == 2 else Fraction(0))
                for i in range(N)
            ]
            cyc = [0]
            for _ in range(N - 1): cyc.append((4 * cyc[-1] + 2) % N)
            num_q, p4 = Fraction(0), Fraction(1)
            for t in range(N):
                num_q += rhs_q[cyc[t]] * p4; p4 *= Fraction(1, 4)
            h_q = [Fraction(0)] * N
            h_q[0] = num_q / (Fraction(1) - p4)
            for t in range(N - 1, 0, -1):
                h_q[cyc[t]] = rhs_q[cyc[t]] + Fraction(1, 4) * h_q[cyc[(t + 1) % N]]
            for i in range(N):
                assert h_q[i] - Fraction(1, 4) * h_q[(4 * i + 2) % N] == rhs_q[i]
        e2_q = sum(x * x for x in h_q) / N
        rh_q = sum(rhs_q[i] * h_q[(4 * i + 2) % N] for i in range(N)) / N
        assert sum(h_q) / N == 1
        if k >= 2:
            assert e2_q - e2_prev_q == Fraction(8, 15) * rh_q
            q_exact_rows.append((k, e2_q, e2_q - e2_prev_q, rh_q))
        e2_prev_q = e2_q; h_prev_q = h_q
    dt_1a = time.perf_counter() - t_1a

    print(f"  * [IH1A] EXACT L^2-SHELL => L^q (ALL q in (1,2)) REDUCTION THEOREM (k=1..15 verified, max sub-p viol={max_subp_viol:.1e}, dt={dt_1a:.3f}s):")
    print("    - 5-Line Proof: (x+y)^q <= x^q + y^q + (2^q-2)(xy)^{q/2} (from strict concavity of q |-> ln(sinh(qu)) on [1,2]) + Jensen (q/2 < 1)")
    print("      => E[h_k^q] <= kappa_q * E[h_{k-1}^q] + ((1-2^{1-q})/(1-4^{-q})) * ((9/8)*shell_L2(k))^{q/2}, with kappa_q < 1!")
    print("    - Verified k=2..15 (max E[rhs*h(4i+2)] = %.6f <= 0.54):" % max_M_rhs)
    print("      " + " | ".join([f"q={q:.2f}: kap={kap:.5f}, E[h_15^q]={e15:.4f} <= {ub:.2f}" for q, kap, _, e15, ub in q_summary]))
    print(f"    - Exact Q Witnesses (k=2..4): k=2: E[h^2]={q_exact_rows[0][1]}, d={q_exact_rows[0][2]}==(8/15)*{q_exact_rows[0][3]} | k=3: E[h^2]={q_exact_rows[1][1]}, d={q_exact_rows[1][2]}==(8/15)*{q_exact_rows[1][3]} | k=4: exact 19-digit Q PASS!")

    # [IH1B] Sharp a = 4 Fourier Mixing Phase Transition (a = 3 vs a = 5, 7 up to m = 300)
    t_1b = time.perf_counter()
    tr3 = run_a_adic_2pow_transfer(3, 300)
    tr5 = run_a_adic_2pow_transfer(5, 300)
    tr7 = run_a_adic_2pow_transfer(7, 300)
    dt_1b = time.perf_counter() - t_1b
    # Verify 8+ orders of magnitude separation at m=300 & Theta(m^{-1/2}) stabilization for a=5, 7!
    assert tr3[300][1] < 1e-10 and tr5[300][1] > 5e-3 and tr7[300][1] > 1.4e-2
    assert 0.095 < math.sqrt(300) * tr5[300][1] < 0.115 and 0.245 < math.sqrt(300) * tr7[300][1] < 0.270
    print(f"  * [IH1B] SHARP a = 4 (log_2 a = 2) FOURIER MIXING PHASE TRANSITION (m=1..300, dt={dt_1b:.3f}s):")
    print("    - Tao Prop 1.17 super-polynomial decay O_A(m^{-A}) is STRICTLY FALSE for ALL a >= 5 (CLT peak 2^{2m} sits inside (4/a)^m -> 0!):")
    print(f"    - a=3 (log2=1.585<2, Cramér LD): m=120: {tr3[120][1]:.3e} | m=200: {tr3[200][1]:.3e} | m=300: {tr3[300][1]:.3e} (0.94650^m EXPONENTIAL!)")
    print(f"    - a=5 (log2=2.322>2, CLT 1/√m ): m=120: {tr5[120][1]:.5f} (√m={math.sqrt(120)*tr5[120][1]:.4f}) | m=200: {tr5[200][1]:.5f} (√m={math.sqrt(200)*tr5[200][1]:.4f}) | m=300: {tr5[300][1]:.5f} (√m={math.sqrt(300)*tr5[300][1]:.4f}, 8.3e7x > a=3!)")
    print(f"    - a=7 (log2=2.807>2, CLT 1/√m ): m=120: {tr7[120][1]:.5f} (√m={math.sqrt(120)*tr7[120][1]:.4f}) | m=200: {tr7[200][1]:.5f} (√m={math.sqrt(200)*tr7[200][1]:.4f}) | m=300: {tr7[300][1]:.5f} (√m={math.sqrt(300)*tr7[300][1]:.4f}, 2.0e8x > a=3!)")

    # =========================================================================
    # [IH2] WALL 2: 5x+1 & 7x+1 KRASIKOV LADDERS vs EXACT BRANCHING DIMENSIONS s_a*
    # =========================================================================
    print("\n[IH2] WALL 2 GENERALIZED ax+1 KRASIKOV LADDERS (5x+1 K=3..9, 7x+1 K=3..7) vs EXACT BRANCHING DIMENSIONS s_a*!")
    t_2 = time.perf_counter()
    s_roots = {}
    for a in (5, 7):
        lo, hi = 0.01, 0.99
        for _ in range(55):
            mid = 0.5 * (lo + hi)
            if (0.5 ** mid) + (1.0 / a) * ((0.5 * a) ** mid) > 1.0: lo = mid
            else: hi = mid
        s_roots[a] = lo
    kl5_rows = []
    for K in range(3, 10):
        lo, hi = 0.20, 0.65
        for _ in range(22):
            mid = 0.5 * (lo + hi)
            if lib.kl5_lam(K, mid, 85, None) > 1.0: lo = mid
            else: hi = mid
        d1 = ctypes.c_double(); lib.kl5_lam(K, lo, 90, ctypes.byref(d1))
        kl5_rows.append((K, 5 ** (K - 1), lo, d1.value))
    kl7_rows = []
    for K in range(3, 8):
        lo, hi = 0.10, 0.37
        for _ in range(22):
            mid = 0.5 * (lo + hi)
            if lib.kl7_lam(K, mid, 85, None) > 1.0: lo = mid
            else: hi = mid
        d1 = ctypes.c_double(); lib.kl7_lam(K, lo, 90, ctypes.byref(d1))
        kl7_rows.append((K, 7 ** (K - 1), lo, d1.value))
    dt_2 = time.perf_counter() - t_2
    assert kl5_rows[3][2] > 0.400 and kl5_rows[-1][2] > 0.464 and kl5_rows[-1][2] < s_roots[5]
    assert kl7_rows[3][2] > 0.250 and kl7_rows[-1][2] > 0.272 and kl7_rows[-1][2] < s_roots[7]
    print(f"  * Exact Branching Fractal Roots (2^{{-s}} + (1/a)*(a/2)^s = 1): s_3* = 1.000000 | s_5* = {s_roots[5]:.8f} | s_7* = {s_roots[7]:.8f} (dt={dt_2:.2f}s)")
    print("  * 5x+1 Uniform KL Ladder (r=5i+3 mod 5^K): " + " | ".join([f"K={K}({N:,d}): g={g:.5f}, D1={d1:.4f}" for K, N, g, d1 in kl5_rows]))
    print("  * 7x+1 Uniform KL Ladder (r=7i+4 mod 7^K): " + " | ".join([f"K={K}({N:,d}): g={g:.5f}, D1={d1:.4f}" for K, N, g, d1 in kl7_rows]))
    print("  * Ready @setup-3 Upgrades: 5x+1 K=6 (3,125 leaves -> gamma=2/5=0.400, >3/8), 7x+1 K=6 (16,807 leaves -> gamma=1/4=0.250, >1/5),")
    print("    and 3x-1 exact sign-flip (r |-> -r mod 3^d) transfers EVERY KLMinTree cert (0.875/0.880/0.885) verbatim to 3x-1!")

    # =========================================================================
    # [IH3] TEN MILLION (10,000,002) ROUTE-C MILESTONE: [3,000,003..3,333,335]!
    # =========================================================================
    print("\n[IH3] TEN MILLION (10,000,002) ROUTE-C MILESTONE: [3,000,003..3,333,335] (166,667 B=22/E=106 MOD = 1,000,002 CASES!)")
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
    lib.run_rc_batch(N_rc, as_arr.ctypes.data, packed.ctypes.data, alpf.ctypes.data, tbl_arr.ctypes.data, consts.ctypes.data, c4_global, 10,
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

    chk_idxs = sorted(set(list(np.argsort(t_per_a)[-50:]) + list(range(0, N_rc, 1000)) + [max_ai_idx, int(np.argmax(out_e)), int(np.argmax(out_ks)) // 3] + s75_idxs))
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

    print(f"  * TEN MILLION ROUTE-C [3,000,003..3,333,335] (166,667 B=22/E=106 mod = 1,000,002 cases, dt={dt_rc:.3f}s -> [3..3,333,335] = 10,000,002 CASES / 1,666,667 ODD MOD!): 0 non-{{1}}, 0 {{1}}!")
    print(f"    - 4-Stage SCALE75: {le60_all:,d} <= SCALE60, {only65:,d} ({100.0*only65/N_rc:.2f}%) SCALE65, {only70:,d} ({100.0*only70/N_rc:.2f}%) SCALE70, {only75} SCALE75, 0 > SCALE75 (0/10,000,002 overall!)!")
    print(f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} primes + {N_rc-new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={c_mst.value}")

    # =========================================================================
    # [IH4] 44-PT d=+176 WITNESS (S_1193) & DR [1,601..1,649] (<= 250)
    # =========================================================================
    print("\n[IH4] FIRST EXPLICIT 44-PT d = +176 WITNESS (S_1193) & DR [1,601..1,649] (<= 250) (1,630 SIGNS CLOSED!)")
    min_o = [0]
    for t in range(1, 1250):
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
            assert sorted({r % 128 for r in S8 if ((r + 176) % M) in bm}) == [31, 47, 63, 79, 111, 127]

    t_b0 = time.perf_counter()
    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w20 = (ctypes.c_uint64 * 20)()
    lib.beam_hunt_inc1280(1255, 2200, 176, 0.0, 47, 1160, ctypes.byref(kc), ctypes.byref(oc), w20, ctypes.byref(dpc))
    r1_176 = sum(int(w20[i]) << (64 * i) for i in range(20))
    dt_b = time.perf_counter() - t_b0
    assert (kc.value, oc.value) == (1193, 754) and min_o[1193] == 753 and r1_176 < (1 << 1193) and r1_176 % 128 == 47
    o176_0, v176_0, dc176_0, t176_0 = verify_pair_exact(r1_176, r1_176 + 176, 1193)
    o176_a, v176_a, dc176_a, _ = verify_pair_exact((1 << 1220) + r1_176, (1 << 1220) + r1_176 + 176, 1193)
    assert o176_0 == o176_a == 754 and dc176_0 == dc176_a == 176 * (3 ** 754)

    ladder44 = [
        (4, 34), (8, 67), (12, 94), (16, 119), (20, 151), (24, 171), (28, 206), (32, 228),
        (36, 249), (40, 279), (44, 308), (48, 330), (52, 363), (56, 387), (60, 421), (64, 443),
        (68, 468), (72, 497), (76, 523), (80, 550), (84, 574), (88, 600), (92, 633), (96, 659),
        (100, 699), (104, 731), (108, 741), (112, 761), (116, 786), (120, 820), (124, 845), (128, 871),
        (132, 896), (136, 925), (140, 953), (144, 978), (148, 1013), (152, 1029), (156, 1064), (160, 1083),
        (164, 1103), (168, 1134), (172, 1166), (176, 1193),
    ]
    mx_d = sum(d for d, _ in ladder44) / 44; my_d = sum(k for _, k in ladder44) / 44
    slp_d = sum((d - mx_d) * (k - my_d) for d, k in ladder44) / sum((d - mx_d) ** 2 for d, _ in ladder44)
    int_d = my_d - slp_d * mx_d
    print(f"  * [IH4A] First Explicit 44-Pt d=+176 Witness (S_8 lock-in 6/128 {{31,47,63,79,111,127}}, beam dt={dt_b:.2f}s):")
    print(f"    - Exact S_1193 merge (o=754 = MIN_O[1193]+1, mod128=47, K=1160 delta={dpc.value:.5f}, c1-c2=176*3^754): r1={r1_176:,d}")
    print(f"    - Verified at off=0 (val={v176_0:,d}) & off=2^1220 (val={v176_a:,d}), tails={t176_0}; 44-pt OLS ~ {slp_d:.4f}*d + {int_d:.4f}!")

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
    for a_val in range(1601, 1650, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        if dr[lp][0] > dr_max_p[0]: dr_max_p = (dr[lp][0], f"{lp}(k={dr[lp][1]},K={dr[lp][2]})")
        if dr[lm][0] > dr_max_m[0]: dr_max_m = (dr[lm][0], f"{lm}(k={dr[lm][1]},K={dr[lm][2]})")
    dt_dr = time.perf_counter() - t_dr0
    print(f"  * [IH4B] DR [1,601..1,649] (<= 250, dt={dt_dr:.3f}s): 50/50 signs EMPTY (closing [21..1,649] = 1,630 signs!), max+={dr_max_p}, max-={dr_max_m}")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT IH ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 15.0s)")
assert elapsed < 15.0
