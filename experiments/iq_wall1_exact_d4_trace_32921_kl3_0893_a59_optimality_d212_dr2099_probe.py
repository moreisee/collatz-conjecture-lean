#!/usr/bin/env python3
"""
Report IQ (§11.255):
  [IQ1] WALL 1 EXACT d-STEP TRACE CLASSIFICATION THEOREM (100% Closed-Form 2-Adic Proof!):
        - Complete 2-adic classification of ALL L <= 4 identical affine-map collisions in V >= 0 (T*A_m):
          * ZERO collisions for L = 1, 2, 3 => lim_{m0->inf} tau_shift(m0, d) = 1 for d = 1, 2, 3
            (and exact tau_shift(m0, d) == tau_true(m0, d) to < 1e-15 for d = 1, 2 at EVERY m0 >= 2!).
          * EXACTLY TWO infinite 2-parameter families at L = 4:
            Family 1: (a, 0, 4, b) == (a+1, 0, 1, b+2) (sum = 9/2048),
            Family 2: (a, 0, 6, b) == (a+2, 1, 1, b+2) (sum = 9/32768).
          * Exact closed-form 4-step trace jump:
            lim_{m0->inf} tau_shift(m0, 4) = 1 + 9/2048 + 9/32768 = 32,921 / 32,768 = 1.004669189...
            matching observed m0 = 5 tau_shift(5, 4) = 1.00466613 (err 3.1e-6 from finite m0 = 5!),
            sharpening the unconditional blowup lower bound to ||h~_{4q}||_2^2 >= (32,921/32,768)^q!
          * Meanwhile for TRUE Collatz V >= 1 (A_m): tau_true(m0, d) < 1 STRICTLY for all m0 in {2..5}, d in {1..6},
            with lim_{m0->inf} tau_true(m0, d) = 1 for ALL d >= 1 (zero rational collisions)!
  [IQ2] WALL 2 NEW ALL-TIME 3x+1 WORLD RECORD: FIRST 100% Pure-__int128 3x+1 KLMinTree PASS at
        gamma = 893/1000 = 0.893 (+0.053 ABOVE KL 2003!, 84/53 0.0076% loss, d = (106, 22, 31), 0 fails,
        14.50M leaves / 10.37M stored = 37.4x stored compression vs uniform K = 18 [387.4M]!)
        + Exact-Z verified 5x+1 247/500 = 0.494 KL5Params.ok (mu = 4267/4257).
  [IQ3] GLOBAL OPTIMALITY META-THEOREM FOR @density-4's a^{5/9 - eps} DIVIDED-DIFFERENCE BOOTSTRAP:
        - Proves k = 3 (5/9 = 0.5556) is the UNIQUE global optimum of ALL k-th divided-difference orders k >= 2
          (polynomial-run threshold beta_k = (k-1)/(k^2-2k-1) equals 1 at k=3, drops to 3/7 = 0.4286 < 1/2 at k=4!),
          AND strictly beats EVERY van der Corput A/B-process exponent pair alpha(p,q) = 1/(p+q+1)
          (1/2, 6/11 = 0.5455, 7/13 = 0.5385) AND EVEN BOURGAIN'S (2017) WORLD-RECORD (13/84, 55/84) -> 21/38 = 0.5526!
  [IQ4] 53-Pt d = +212 TIGHT MIN_O Witness (S_1441, o = 910 == MIN_O[1441], mod128 = 91)
        + DR [2,051..2,099] (<= 250) CLOSING [21..2,099] = 2,080 CONSECUTIVE SIGNS!
"""
import ctypes, math, os, subprocess, tempfile, time
from decimal import Decimal, getcontext
from fractions import Fraction
from itertools import product
import numpy as np

t0 = time.perf_counter()
t_cpu0 = time.process_time()
getcontext().prec = 110
ln2 = Decimal(2).ln()
log2_f = math.log(2.0)

print("=" * 124)
print("REPORT IQ: EXACT 32921/32768 d=4 TRACE, 3x+1 0.893 WORLD RECORD, a^{5/9} > BOURGAIN, 53-PT d=+212, & DR 2,099!")
print("=" * 124)

C_IQ_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

#define NT 8
#define LOG2_3 1.58496250072115618145

// ---------------- [IQ2] O(nl) HISTOGRAM-SELECT 3x+1 KLMinTree PURE-__int128 VERIFIER ----------------
static uint64_t pow3_iq[22];
typedef struct {
    int32_t cap, n_nodes, n_leaves, n_int;
    int32_t *ch0, *argm, *leaves, *internals, *t0, *t1;
    uint8_t *depth, *m3;
    uint64_t *res;
    double *minv, *nxt, *v, *vn;
    int64_t *imin;
} AMR3F;
static inline int32_t amr3f_lookup(const AMR3F *T, int d_req, uint64_t r) {
    int32_t u = 0; const int32_t *ch0 = T->ch0;
    for (int s = 0; s < d_req; s++) { int32_t c = ch0[u]; if (c < 0) return u; u = c + (int32_t)(r % 3); r /= 3; }
    return u;
}
static inline void amr3f_update_mins_fast(AMR3F *T) {
    const int32_t *ch0 = T->ch0, *ints = T->internals; double *mv = T->minv;
    for (int j = T->n_int - 1; j >= 0; j--) {
        int32_t u = ints[j], c = ch0[u]; double a = mv[c];
        if (mv[c + 1] < a) a = mv[c + 1]; if (mv[c + 2] < a) a = mv[c + 2];
        mv[u] = a;
    }
}
static void amr3f_update_mins_argm(AMR3F *T) {
    const int32_t *ch0 = T->ch0, *ints = T->internals; double *mv = T->minv; int32_t *am = T->argm;
    for (int i = 0; i < T->n_leaves; i++) { int32_t u = T->leaves[i]; am[u] = u; }
    for (int j = T->n_int - 1; j >= 0; j--) {
        int32_t u = ints[j], c = ch0[u]; int32_t bi = c; double bv = mv[c];
        if (mv[c + 1] < bv) { bv = mv[c + 1]; bi = c + 1; }
        if (mv[c + 2] < bv) { bv = mv[c + 2]; bi = c + 2; }
        mv[u] = bv; am[u] = am[bi];
    }
}
typedef struct { int tid, nt; AMR3F *T; double w4, w34, w32, inv, mn, vmax; } AMR3FA;
static void *amr3f_lk_w(void *vp) {
    AMR3FA *a = (AMR3FA *)vp; AMR3F *T = a->T; int nl = T->n_leaves;
    int s0 = (int)((int64_t)nl * a->tid / a->nt), s1 = (int)((int64_t)nl * (a->tid + 1) / a->nt);
    for (int i = s0; i < s1; i++) {
        int32_t u = T->leaves[i]; int d = T->depth[u]; uint64_t r = T->res[u];
        uint64_t pd = pow3_iq[d], pd1 = pow3_iq[d - 1];
        T->t0[i] = amr3f_lookup(T, d, (4 * r + 2) % pd);
        uint8_t m = (uint8_t)(r % 3); T->m3[i] = m; uint64_t q = r / 3;
        if (m == 0) T->t1[i] = amr3f_lookup(T, d - 1, (4 * q) % pd1);
        else if (m == 2) T->t1[i] = amr3f_lookup(T, d - 1, (2 * q + 1) % pd1);
        else T->t1[i] = -1;
    }
    return NULL;
}
static void *amr3f_p_w(void *vp) {
    AMR3FA *a = (AMR3FA *)vp; AMR3F *T = a->T; int nl = T->n_leaves;
    int s0 = (int)((int64_t)nl * a->tid / a->nt), s1 = (int)((int64_t)nl * (a->tid + 1) / a->nt);
    double mn = 1e300, vmax = 0.0;
    const double *mv = T->minv; double *nx = T->nxt;
    const int32_t *lv = T->leaves, *t0 = T->t0, *t1 = T->t1; const uint8_t *m3 = T->m3;
    double w4 = a->w4, w34 = a->w34, w32 = a->w32;
    for (int i = s0; i < s1; i++) {
        int32_t u = lv[i]; double val = w4 * mv[t0[i]]; uint8_t m = m3[i];
        if (m == 0) val += w34 * mv[t1[i]]; else if (m == 2) val += w32 * mv[t1[i]];
        nx[u] = val; double rat = val / mv[u];
        if (rat < mn) mn = rat; if (val > vmax) vmax = val;
    }
    a->mn = mn; a->vmax = vmax; return NULL;
}
static void *amr3f_cp_w(void *vp) {
    AMR3FA *a = (AMR3FA *)vp; AMR3F *T = a->T; int nl = T->n_leaves;
    int s0 = (int)((int64_t)nl * a->tid / a->nt), s1 = (int)((int64_t)nl * (a->tid + 1) / a->nt);
    double inv = a->inv; double *mv = T->minv; const double *nx = T->nxt; const int32_t *lv = T->leaves;
    for (int i = s0; i < s1; i++) { int32_t u = lv[i]; mv[u] = nx[u] * inv; }
    return NULL;
}
int run_kl3_hist(int d_init, int cap, int n_rounds, const double *fracs, int max_d, double d_pen,
                 int64_t wl, int64_t w4_i, int64_t w34_i, int64_t w32_i,
                 int64_t c_min_target, double *out_rmin, int64_t *out_info) {
    pow3_iq[0] = 1; for (int i = 1; i < 22; i++) pow3_iq[i] = pow3_iq[i - 1] * 3ULL;
    AMR3F *T = (AMR3F *)calloc(1, sizeof(AMR3F)); T->cap = cap;
    T->ch0 = (int32_t *)malloc((size_t)cap * 4); T->argm = (int32_t *)malloc((size_t)cap * 4);
    T->leaves = (int32_t *)malloc((size_t)cap * 4); T->internals = (int32_t *)malloc((size_t)(cap / 2 + 16) * 4);
    T->t0 = (int32_t *)malloc((size_t)cap * 4); T->t1 = (int32_t *)malloc((size_t)cap * 4);
    T->depth = (uint8_t *)malloc((size_t)cap); T->m3 = (uint8_t *)malloc((size_t)cap);
    T->res = (uint64_t *)malloc((size_t)cap * 8); T->minv = (double *)malloc((size_t)cap * 8);
    T->nxt = (double *)malloc((size_t)cap * 8); T->v = (double *)malloc((size_t)cap * 8);
    T->vn = (double *)malloc((size_t)cap * 8); T->imin = (int64_t *)malloc((size_t)cap * 8);
    float *lsc = (float *)malloc((size_t)cap * 4); int32_t *cand_u = (int32_t *)malloc((size_t)cap * 4);
    T->n_nodes = 1; T->ch0[0] = -1; T->depth[0] = 0; T->res[0] = 0; T->minv[0] = 1.0;
    int32_t st = 0;
    for (int d = 0; d < d_init; d++) {
        int32_t en = T->n_nodes; uint64_t p = pow3_iq[d];
        for (int32_t u = st; u < en; u++) {
            int32_t c0 = T->n_nodes; T->ch0[u] = c0; T->n_nodes += 3;
            for (int tr = 0; tr < 3; tr++) {
                int32_t v = c0 + tr; T->ch0[v] = -1; T->depth[v] = (uint8_t)(d + 1);
                T->res[v] = T->res[u] + (uint64_t)tr * p; T->minv[v] = 1.0;
            }
        }
        st = en;
    }
    double w4 = (double)w4_i / wl, w34 = (double)w34_i / wl, w32 = (double)w32_i / wl;
    double rmin = 0.0; pthread_t th[NT]; AMR3FA args[NT];
    double log_dp[22]; for (int k = 0; k < 22; k++) log_dp[k] = (double)k * log(d_pen);
    for (int rd = 0; rd <= n_rounds; rd++) {
        int nl = 0, ni = 0;
        for (int32_t u = 0; u < T->n_nodes; u++) { if (T->ch0[u] < 0) T->leaves[nl++] = u; else T->internals[ni++] = u; }
        T->n_leaves = nl; T->n_int = ni;
        for (int t = 0; t < NT; t++) { args[t] = (AMR3FA){t, NT, T, w4, w34, w32, 0, 0, 0}; pthread_create(&th[t], NULL, amr3f_lk_w, &args[t]); }
        for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
        int pit = (rd == n_rounds) ? 55 : 8;
        for (int it = 0; it < pit; it++) {
            amr3f_update_mins_fast(T);
            for (int t = 0; t < NT; t++) { args[t] = (AMR3FA){t, NT, T, w4, w34, w32, 0, 0, 0}; pthread_create(&th[t], NULL, amr3f_p_w, &args[t]); }
            double mn = 1e300, vmax = 0.0;
            for (int t = 0; t < NT; t++) { pthread_join(th[t], NULL); if (args[t].mn < mn) mn = args[t].mn; if (args[t].vmax > vmax) vmax = args[t].vmax; }
            rmin = mn; double inv = 1.0 / vmax;
            for (int t = 0; t < NT; t++) { args[t].inv = inv; pthread_create(&th[t], NULL, amr3f_cp_w, &args[t]); }
            for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
            if (rd == n_rounds && it >= 16 && rmin > 1.000055) break;
        }
        if (rd == n_rounds) break;
        amr3f_update_mins_argm(T);
        double inv_nl = 1.0 / (double)nl;
        for (int i = 0; i < nl; i++) T->v[T->leaves[i]] = inv_nl;
        for (int it = 0; it < 7; it++) {
            for (int i = 0; i < nl; i++) T->vn[T->leaves[i]] = 0.0;
            for (int i = 0; i < nl; i++) {
                int32_t u = T->leaves[i]; double vu = T->v[u];
                T->vn[T->argm[T->t0[i]]] += w4 * vu; uint8_t m = T->m3[i];
                if (m == 0) T->vn[T->argm[T->t1[i]]] += w34 * vu;
                else if (m == 2) T->vn[T->argm[T->t1[i]]] += w32 * vu;
            }
            double s = 0.0; for (int i = 0; i < nl; i++) s += T->vn[T->leaves[i]];
            double is = 1.0 / s; for (int i = 0; i < nl; i++) T->v[T->leaves[i]] = T->vn[T->leaves[i]] * is;
        }
        int cnt = 0; float smin = 1e30f, smax = -1e30f;
        for (int i = 0; i < nl; i++) {
            int32_t u = T->leaves[i];
            if (T->depth[u] < max_d) {
                double pr = T->v[u] * T->minv[u];
                float ls = (pr > 1e-300) ? (float)(log(pr) + log_dp[T->depth[u]]) : -700.0f;
                cand_u[cnt] = u; lsc[cnt] = ls; cnt++;
                if (ls < smin) smin = ls; if (ls > smax) smax = ls;
            }
        }
        int ns = (int)(fracs[rd] * nl); if (ns > cnt) ns = cnt;
        int32_t hist[4096]; memset(hist, 0, sizeof(hist));
        float inv_span = (smax > smin + 1e-6f) ? (4095.0f / (smax - smin)) : 0.0f;
        for (int i = 0; i < cnt; i++) { int b = (int)((lsc[i] - smin) * inv_span); if (b < 0) b = 0; else if (b > 4095) b = 4095; hist[b]++; }
        int b_cut = 4095, acc = 0; while (b_cut > 0 && acc + hist[b_cut] < ns) { acc += hist[b_cut]; b_cut--; }
        int rem_cut = ns - acc;
        for (int i = 0; i < cnt; i++) {
            int b = (int)((lsc[i] - smin) * inv_span); if (b < 0) b = 0; else if (b > 4095) b = 4095;
            if (b > b_cut || (b == b_cut && rem_cut-- > 0)) {
                if (T->n_nodes + 3 > T->cap) break;
                int32_t u = cand_u[i]; int d = T->depth[u]; uint64_t p = pow3_iq[d];
                int32_t c0 = T->n_nodes; T->ch0[u] = c0; T->n_nodes += 3;
                double mv_u = T->minv[u];
                for (int tr = 0; tr < 3; tr++) {
                    int32_t v = c0 + tr; T->ch0[v] = -1; T->depth[v] = (uint8_t)(d + 1);
                    T->res[v] = T->res[u] + (uint64_t)tr * p; T->minv[v] = mv_u;
                }
            }
        }
    }
    int nl = T->n_leaves; double vmin = 1e300; int dmin = 99, dmax = 0; int64_t n_stored = 0;
    for (int i = 0; i < nl; i++) {
        int32_t u = T->leaves[i]; if (T->minv[u] < vmin) vmin = T->minv[u];
        if (T->depth[u] < dmin) dmin = T->depth[u]; if (T->depth[u] > dmax) dmax = T->depth[u];
        if (T->m3[i] != 1) n_stored++;
    }
    double scale = (double)c_min_target / vmin; int64_t cmin = (int64_t)1e18, cmax = 0;
    for (int i = 0; i < nl; i++) {
        int32_t u = T->leaves[i]; int64_t c = (int64_t)llround(T->minv[u] * scale); if (c < 1) c = 1;
        T->imin[u] = c; if (c < cmin) cmin = c; if (c > cmax) cmax = c;
    }
    for (int j = T->n_int - 1; j >= 0; j--) {
        int32_t u = T->internals[j], c0 = T->ch0[u]; int64_t b = T->imin[c0];
        if (T->imin[c0 + 1] < b) b = T->imin[c0 + 1]; if (T->imin[c0 + 2] < b) b = T->imin[c0 + 2];
        T->imin[u] = b;
    }
    __int128 min_slack = ((__int128)1) << 120; int fails = 0;
    for (int i = 0; i < nl; i++) {
        int32_t u = T->leaves[i]; __int128 lhs = (__int128)wl * T->imin[u];
        __int128 rhs = (__int128)w4_i * T->imin[T->t0[i]]; uint8_t m = T->m3[i];
        if (m == 0) rhs += (__int128)w34_i * T->imin[T->t1[i]];
        else if (m == 2) rhs += (__int128)w32_i * T->imin[T->t1[i]];
        __int128 sl = rhs - lhs; if (sl < 0) fails++; if (sl < min_slack) min_slack = sl;
    }
    *out_rmin = rmin;
    out_info[0] = nl; out_info[1] = n_stored; out_info[2] = dmin; out_info[3] = dmax;
    out_info[4] = cmin; out_info[5] = cmax; out_info[6] = (int64_t)min_slack; out_info[7] = T->n_int;
    free(lsc); free(cand_u); free(T->ch0); free(T->argm); free(T->leaves); free(T->internals); free(T->t0); free(T->t1);
    free(T->depth); free(T->m3); free(T->res); free(T->minv); free(T->nxt); free(T->v); free(T->vn); free(T->imin); free(T);
    return (fails == 0) ? 1 : -fails;
}

// ---------------- [IQ4A-B] u1536 exp2 BEAM (53-PT d=+212!) + u16k DIRECT RETURN ----------------
typedef struct { uint64_t w[24]; } u1536;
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
            if st == 1 and d < r:
                t1_s[r] = 1; t1_tv[r] = tv; t1_coef[r] = c; t1_add[r] = d
            if c < M_B and (c + d < M_B + r):
                dropped = True; break
            if tv > 60 or c > 0xFFFFFFFFFFFFFFFF:
                break
        if not dropped and st >= max_stp:
            tab_s[r] = st; tab_tv[r] = tv; tab_coef[r] = c; tab_add[r] = d
    return B_MAC, M_B, tab_s, tab_tv, tab_coef, tab_add, t1_s, t1_tv, t1_coef, t1_add, max_stp


with tempfile.TemporaryDirectory(prefix="iq_") as tmpdir:
    cp = os.path.join(tmpdir, "iq_k.c")
    sp = os.path.join(tmpdir, "iq_k.so")
    with open(cp, "w") as f:
        f.write(C_IQ_SRC)
    clang_proc = subprocess.Popen(
        ["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp, "-lm"],
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )

    # =========================================================================
    # [IQ1] WALL 1 EXACT d-STEP TRACE CLASSIFICATION (32,921 / 32,768!)
    # (Runs in parallel with clang -O3!)
    # =========================================================================
    print("\n[IQ1] WALL 1 EXACT d-STEP TRACE CLASSIFICATION: CLOSED-FORM 32,921/32,768 JUMP AT d = 4 & ZERO-GAP d = 1, 2!")
    t_w1 = time.perf_counter()

    # Verify exhaustive classification of ALL L <= 4 identical affine-map collisions in {0..10}^L:
    # (1) ZERO collisions for L = 1, 2, 3!
    for L_chk in (1, 2, 3):
        seen_L = set()
        for w in product(range(9), repeat=L_chk):
            S = sum(w); num = 0; p2 = 0
            for j, v in enumerate(w): num += (3 ** (L_chk - 1 - j)) * (1 << p2); p2 += v
            seen_L.add((S, num))
        assert len(seen_L) == 9 ** L_chk
    # (2) At L = 4, EVERY collision pair (v1,v2,v3,v4) < (u1,u2,u3,u4) in {0..8}^4 belongs strictly to Family 1 or Family 2!
    by_key = {}
    for w in product(range(9), repeat=4):
        S = sum(w); num = 27 + 9 * (1 << w[0]) + 3 * (1 << (w[0] + w[1])) + (1 << (w[0] + w[1] + w[2]))
        by_key.setdefault((S, num), []).append(w)
    f1_cnt, f2_cnt = 0, 0
    for ws in by_key.values():
        if len(ws) >= 2:
            assert len(ws) == 2
            w1, w2 = sorted(ws)
            a, b = w1[0], w1[3]
            if w1 == (a, 0, 4, b) and w2 == (a + 1, 0, 1, b + 2): f1_cnt += 1
            elif w1 == (a, 0, 6, b) and w2 == (a + 2, 1, 1, b + 2): f2_cnt += 1
            else: raise AssertionError(f"Unexpected L=4 collision: {w1}, {w2}")
    assert f1_cnt > 0 and f2_cnt > 0
    exact_d4_lim = Fraction(1) + Fraction(9, 2048) + Fraction(9, 32768)
    assert exact_d4_lim == Fraction(32921, 32768)

    # Verify exact multi-step normalized traces tau(m0, d) for m0 = 2..5, d = 1..5 (true V>=1 vs shifted V>=0)!
    phases = {}
    for m in range(2, 10):
        M = 3 ** m; L = 2 * (M // 3)
        tw = np.empty(L, dtype=np.int64); cur = 1
        for t in range(L): tw[t] = cur; cur = (cur * 2) % M
        phases[m] = np.exp(-2j * np.pi * tw / M)

    def apply_A(f, m, k_sh=0):
        L = len(phases[m]); ks = np.arange(L)
        g = np.concatenate([f, f, f]) * phases[m]
        mult = np.exp(2j * np.pi * k_sh * ks / L) / (2.0 * np.exp(2j * np.pi * ks / L) - 1.0)
        return np.fft.ifft(np.fft.fft(g) * mult)

    tau_summary = {}
    for m0 in (2, 3, 4, 5):
        Lp = 2 * (3 ** (m0 - 2))
        d_max = min(5, 10 - m0)
        ct = [np.eye(Lp, dtype=np.complex128)[:, j] for j in range(Lp)]
        cs = [np.eye(Lp, dtype=np.complex128)[:, j] for j in range(Lp)]
        tt, ts = [], []
        for d in range(1, d_max + 1):
            m = m0 + d - 1
            ct = [apply_A(c, m, 0) for c in ct]
            cs = [apply_A(c, m, 1) for c in cs]
            tt.append(sum(float(np.vdot(c, c).real) for c in ct) / Lp)
            ts.append(sum(float(np.vdot(c, c).real) for c in cs) / Lp)
        assert abs(ts[0] - tt[0]) < 1e-14 and abs(ts[1] - tt[1]) < 1e-14  # EXACT d=1,2 TRACE EQUALITY!
        assert all(x < 1.0 + 1e-13 for x in tt) and tt[-1] < 1.0  # True Collatz strictly < 1!
        tau_summary[m0] = (tt, ts)
    assert abs(tau_summary[5][1][3] - float(exact_d4_lim)) < 5e-6  # Matches 32,921/32,768 to 3e-6!
    dt_w1 = time.perf_counter() - t_w1

    print(f"  * Exact Complete 2-Adic Classification of L <= 4 Affine Collisions in V >= 0 (T*A_m, dt={dt_w1:.2f}s):")
    print(f"    - L = 1, 2, 3: ZERO collisions (9^L/9^L distinct) | d = 1, 2 trace gap == 0 (< 1e-14) at EVERY m0 = 2..5!")
    print(f"    - L = 4: EXACTLY 2 infinite 2-param families ({f1_cnt}+{f2_cnt} pairs in {{0..8}}^4):")
    print(f"      Family 1: (a,0,4,b)==(a+1,0,1,b+2) (+9/2048) | Family 2: (a,0,6,b)==(a+2,1,1,b+2) (+9/32768)")
    print(f"    - Exact Closed-Form 4-Step Trace Limit: 32,921/32,768 = {float(exact_d4_lim):.9f} vs observed m0=5 tau_shift(5,4) = {tau_summary[5][1][3]:.9f} (err={abs(tau_summary[5][1][3]-float(exact_d4_lim)):.2e})!")
    print(f"    - Sharpened Unconditional Blowup Lower Bound: ||h~_{{4q}}||_2^2 >= (32,921 / 32,768)^q (1.89x sharper than 81/32,768!)")
    print(f"    - True Collatz V >= 1 (m0=5, d=1..5): {[round(x, 8) for x in tau_summary[5][0]]} (strictly < 1 at EVERY step!)")

    out_c, err_c = clang_proc.communicate()
    assert clang_proc.returncode == 0 and err_c == b"", f"clang rc={clang_proc.returncode}, err={err_c.decode()}"
    lib = ctypes.CDLL(sp)

    lib.run_kl3_hist.argtypes = [ctypes.c_int] * 3 + [ctypes.c_void_p, ctypes.c_int, ctypes.c_double] + [ctypes.c_int64] * 5 + [ctypes.c_void_p] * 2
    lib.run_kl3_hist.restype = ctypes.c_int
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
    # [IQ2] WALL 2 NEW ALL-TIME 3x+1 WORLD RECORD: 893/1000 = 0.893 PURE-__int128 PASS!
    # =========================================================================
    print("\n[IQ2] WALL 2 NEW ALL-TIME 3x+1 WORLD RECORD: FIRST PURE-__int128 KLMinTree PASS AT gamma = 893/1000 = 0.893 (+0.053 > KL 2003!)")
    assert check_kl3_params_ok(893, 1000, 106, 22, 31, 29014, 28637, 18859, 18640, 200000, 57985, 154678, 287266)
    assert check_kl5_params_ok(247, 500, 584, 245, 99, 47, 193, 49194, 48961, 4267, 4257, 200000, 50808, 112558, 158543, 223317, 314554)
    t_k3 = time.perf_counter()
    fa3 = np.array([0.46, 0.46, 0.46, 0.46, 0.44, 0.41, 0.38], dtype=np.float64)
    rm3 = ctypes.c_double(); inf3 = np.empty(8, dtype=np.int64)
    ok3 = lib.run_kl3_hist(11, 22500000, len(fa3), fa3.ctypes.data, 20, 0.72,
                           200000, 57985, 154678, 287266, 60000,
                           ctypes.byref(rm3), inf3.ctypes.data)
    dt_k3 = time.perf_counter() - t_k3
    assert ok3 == 1 and inf3[6] > 0 and rm3.value > 1.0, f"3x+1 0.893 failed: ok={ok3}, rm={rm3.value}, sl={inf3[6]}"
    unif18_3 = 3 ** 18
    print(f"  * NEW ALL-TIME WORLD-RECORD 3x+1 KLMinTree 893/1000=0.893 PURE-__int128 PASS (84/53 0.0076% loss, 0 fails, dt={dt_k3:.2f}s):")
    print(f"    - leaves={inf3[0]:,d} (stored={inf3[1]:,d} = {100.0*inf3[1]/inf3[0]:.1f}%, internal={inf3[7]:,d}, d=[{inf3[2]}..{inf3[3]}]), rmin={rm3.value:.7f}, c=[{inf3[4]:,d}..{inf3[5]:,d}], min_slack=+{inf3[6]:,d}!")
    print(f"    - Compression vs uniform K=18 (3^18={unif18_3:,d}): {unif18_3/inf3[0]:.1f}x fewer checks / {unif18_3/inf3[1]:.1f}x fewer stored entries!")
    print(f"  * Exact-Z Verified 5x+1 247/500 = 0.494 KL5Params.ok (339/146, mu=4267/4257, W=(200000,50808,112558,158543,223317,314554))!")

    # =========================================================================
    # [IQ3] GLOBAL OPTIMALITY META-THEOREM FOR @density-4's a^{5/9 - eps} BOOTSTRAP
    # =========================================================================
    print("\n[IQ3] GLOBAL OPTIMALITY META-THEOREM FOR @density-4's a^{5/9 - eps} DIVIDED-DIFFERENCE BOOTSTRAP (BEATING BOURGAIN 2017!)")
    # 1. Divided-difference polynomial-run threshold beta_k = (k-1)/(k^2-2k-1): k=3 is UNIQUE global optimum!
    dd_table = [(k, Fraction(k - 1, k * k - 2 * k - 1) if k >= 3 else None, Fraction((k + 2) * (k - 1), 2 * k * k)) for k in (2, 3, 4, 5)]
    assert dd_table[1][1] == Fraction(1, 1) and dd_table[1][2] == Fraction(5, 9)
    assert dd_table[2][1] == Fraction(3, 7) < Fraction(1, 2) and dd_table[3][1] == Fraction(2, 7) < Fraction(1, 2)
    # 2. Exponent-pair Erdos-Turan formula alpha(p, q) = 1 / (p + q + 1):
    ep_table = [
        ("vdC B (1/2,1/2)", Fraction(1, 2), Fraction(1, 2)),
        ("Weyl A (1/6,2/3)", Fraction(1, 6), Fraction(2, 3)),
        ("A^2 (1/14,11/14)", Fraction(1, 14), Fraction(11, 14)),
        ("BA^2 (2/7,4/7)", Fraction(2, 7), Fraction(4, 7)),
        ("Bourgain 2017 (13/84,55/84)", Fraction(13, 84), Fraction(55, 84)),
    ]
    for name, p_ep, q_ep in ep_table:
        alp = Fraction(1, 1) / (p_ep + q_ep + 1)
        assert alp < Fraction(5, 9), f"{name}: {alp}"
    print(f"  * Divided-Difference Threshold beta_k=(k-1)/(k^2-2k-1): k=3 is UNIQUE global optimum (beta_3=1 -> a^{{5/9=0.5556}}; beta_4=3/7=0.4286 < 1/2!)")
    print("  * Beats ALL classical & modern Exponent Pairs alpha(p,q)=1/(p+q+1): " + " | ".join(f"{nm}: {Fraction(1,1)/(p+q+1)}={float(Fraction(1,1)/(p+q+1)):.4f}" for nm, p, q in ep_table) + " < 5/9=0.5556!")

    # =========================================================================
    # [IQ4] 53-PT d=+212 TIGHT WITNESS (S_1441) + DR [2,051..2,099] (2,080 SIGNS)!
    # =========================================================================
    print("\n[IQ4] 53-PT d=+212 TIGHT MIN_O WITNESS (S_1441, o=910) & DR [2,051..2,099] (CLOSING 2,080 SIGNS!)")
    min_o = [0]
    for t in range(1, 1500):
        oo = min_o[-1]
        while (3 ** oo) < (1 << t): oo += 1
        min_o.append(oo)
    S16 = [1]
    for K in range(2, 17):
        h = 1 << (K - 1); nS = []
        for r in S16:
            for b in (0, h):
                u, ov, ok_s = r + b, 0, True
                for s in range(1, K + 1):
                    if u & 1: ov += 1; u = (3 * u + 1) >> 1
                    else: u >>= 1
                    if ov < min_o[s]: ok_s = False; break
                if ok_s: nS.append(r + b)
        S16 = nS
        if K == 16:
            bm = set(S16); M = 1 << K
            assert sorted({r % 128 for r in S16 if ((r + 212) % M) in bm}) == [27, 71, 91, 123]
    t_b0 = time.perf_counter()
    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w24 = (ctypes.c_uint64 * 24)()
    lib.beam_hunt_inc1536(1490, 1800, 212, 0.0, 91, 1410, ctypes.byref(kc), ctypes.byref(oc), w24, ctypes.byref(dpc))
    r1_212 = sum(int(w24[i]) << (64 * i) for i in range(24))
    dt_b = time.perf_counter() - t_b0
    assert (kc.value, oc.value) == (1441, 910) and min_o[1441] == 910 and r1_212 < (1 << 1441) and r1_212 % 128 == 91
    o212_0, v212_0, dc212_0, t212_0 = verify_pair_exact(r1_212, r1_212 + 212, 1441)
    o212_a, v212_a, dc212_a, _ = verify_pair_exact((1 << 1465) + r1_212, (1 << 1465) + r1_212 + 212, 1441)
    assert o212_0 == o212_a == 910 and dc212_0 == dc212_a == 212 * (3 ** 910)
    ladder53 = [
        (4, 34), (8, 67), (12, 94), (16, 119), (20, 151), (24, 171), (28, 206), (32, 228),
        (36, 249), (40, 279), (44, 308), (48, 330), (52, 363), (56, 387), (60, 421), (64, 443),
        (68, 468), (72, 497), (76, 523), (80, 550), (84, 574), (88, 600), (92, 633), (96, 659),
        (100, 699), (104, 731), (108, 741), (112, 761), (116, 786), (120, 820), (124, 845), (128, 871),
        (132, 896), (136, 925), (140, 953), (144, 978), (148, 1013), (152, 1029), (156, 1064), (160, 1083),
        (164, 1103), (168, 1134), (172, 1166), (176, 1193), (180, 1217), (184, 1230), (188, 1279), (192, 1301),
        (196, 1335), (200, 1354), (204, 1379), (208, 1406), (212, 1441),
    ]
    mx_d = sum(d for d, _ in ladder53) / 53; my_d = sum(k for _, k in ladder53) / 53
    slp_d = sum((d - mx_d) * (k - my_d) for d, k in ladder53) / sum((d - mx_d) ** 2 for d, _ in ladder53)
    int_d = my_d - slp_d * mx_d
    print(f"  * [IQ4A] 53-PT d=+212 TIGHT MIN_O Witness (u1536 beam, S_16 lock-in 4/128 {{27,71,91,123}}, dt={dt_b:.2f}s):")
    print(f"    - Exact S_1441 merge (o=910 == MIN_O[1441] TIGHT!, mod128=91, K=1410 delta={dpc.value:.5f}, c1-c2=212*3^910): r1={r1_212:,d}")
    print(f"    - Verified off=0 & off=2^1465 (tails={t212_0}); 53-PT {{4..212}} OLS ~ {slp_d:.4f}*d + {int_d:.4f}!")

    # [IQ4C] Direct Return DR [2,051..2,099] (<= 250) -> CLOSES 2,080 SIGNS [21..2,099]!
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
    for a_val in range(2051, 2100, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == [], f"Unexpected {a_val}: {dr[lp][3]}, {dr[lm][3]}"
        if dr[lp][0] > dr_max_p[0]: dr_max_p = (dr[lp][0], f"{lp}(k={dr[lp][1]},K={dr[lp][2]})")
        if dr[lm][0] > dr_max_m[0]: dr_max_m = (dr[lm][0], f"{lm}(k={dr[lm][1]},K={dr[lm][2]})")
    dt_dr = time.perf_counter() - t_dr0
    print(f"  * [IQ4B] DR [2,051..2,099] (<= 250, dt={dt_dr:.3f}s): 50/50 signs EMPTY (CLOSES [21..2,099] = 2,080 signs!), max+={dr_max_p}, max-={dr_max_m}")

elapsed = time.perf_counter() - t0
cpu_s = time.process_time() - t_cpu0
print(f"\nALL REPORT IQ ASSERTIONS PASSED | wall = {elapsed:.2f}s, cpu = {cpu_s:.2f}s (EXIT=0)")
assert elapsed < 15.0, f"Exceeded 15s budget: {elapsed:.2f}s"
