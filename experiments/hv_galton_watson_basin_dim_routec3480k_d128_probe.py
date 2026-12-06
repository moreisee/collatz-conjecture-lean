#!/usr/bin/env python3
"""
Report HV (§11.234): TESTING THE a^{gamma - 1} = 2^gamma - 1 GALTON-WATSON BRANCHING-DIMENSION LAW
  (a in {3, 4, 5, 7, 9, 11}, 5e7 8-THREAD EMPIRICAL CENSUS, & KL K=10/8/7/6),
  3,480,000 ROUTE-C CASES (50k B=21/E=103 MOD, 0 > SCALE70), d = +128 (S_871), & DR [1,051..1,099] (<= 250)!
  [HV1] Branching-Dimension Law a^{gamma - 1} = 2^gamma - 1 (phase transition at a_c = 4, crossover at ~7.285):
        - Solves exact theoretical roots gamma_a^* for a in {3, 4, 5, 7, 9, 11}.
        - Runs 8-thread Brent forward census up to X = 50,000,000 (5e7!) + bounded BFS <= 10^7 cross-check,
          comparing pi_1^{(a)}(X), pi_1^{odd}(X), and pi_{all_cyc}^{(a)}(X) (5x+1 cycle split {1, 13, 17}!),
          verifying empirical decade slopes converge to gamma_a^* (~0.650 for 5x+1) vs log(2)/log(a).
        - Runs 8-thread division-free KL sweeps: 5x+1 K=2..10 (5^9=1,953,125 st -> 0.477419),
          7x+1 K=2..8 (7^7=823,543 st -> 0.285268), 9x+1 K=2..7, 11x+1 K=2..6 + max_err==0 audits.
  [HV2] Route-C [1,060,003..1,160,001] (50,000 B=21/E=103 mod = 300,000 cases -> 3,480,000 cases / 580,000 mod):
        - 8-thread C 256-bit atanh ln(a) packer (verified <= 1 ULP vs Decimal) + MT u1536 SCALE70 solver
          + MT interval Tmax verification + Python Decimal cross-checks (0 non-{1}, 0 {1}, 0 > SCALE70!).
  [HV3] First d = +128 (2^7) Explicit Witness (u1024, S_871) & DR [1,051..1,099] (<= 250):
        - Invariant S_8..S_16 lock-in {27, 31, 63, 103, 111, 127} mod 128; u1024 O(K) beam captures S_871
          (o = 550 == MIN_O[871], mod 128 = 31) verified exact at off = 0 and off = 2^900; 32-pt 4Z OLS.
        - DR [1,051..1,099] (<= 250) (25 mod = 50 signs -> 50/50 EMPTY, closing [21..1,099] = 1,080 signs!).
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
getcontext().prec = 100
ln2_100 = Decimal(2).ln()
POW2_256 = Decimal(1 << 256)
POW2_240 = Decimal(1 << 240)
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

print("=" * 124)
print("REPORT HV: a^{gamma-1}=2^gamma-1 BRANCHING-DIMENSION LAW (5e7 + KL), ROUTE-C 3.48M (50k B=21), d=+128 (S_871), & DR [1051..1099]")
print("=" * 124)


# =============================================================================
# /tmp C KERNELS: [HV1] KL-MT + AUDIT + BRENT-5e7, [HV2] PACK-u320 + RC-u1536, [HV3] u1024-BEAM + u16k-DR
# =============================================================================
C_HV_SRC = r"""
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
    int32_t a, ord2, inv2_a;
    int64_t p2o, step_mul, m0_off;
    double w_main, ws[32];
    int8_t thit[32];
    double loc_mn[NT], loc_mx[NT], inv0;
    volatile int stop, max_it, out_res;
    double tol;
} AXPool;

static inline void spin_wait(atomic_int *arr, atomic_int *gen) {
    int g = atomic_load_explicit(gen, memory_order_relaxed);
    if (atomic_fetch_add_explicit(arr, 1, memory_order_acq_rel) == NT - 1) {
        atomic_store_explicit(arr, 0, memory_order_relaxed);
        atomic_fetch_add_explicit(gen, 1, memory_order_release);
    } else {
        while (atomic_load_explicit(gen, memory_order_acquire) == g) {}
    }
}

typedef struct { int tid; AXPool *p; } AXWArg;
static void *ax_worker_opt(void *vp) {
    AXWArg *wa = (AXWArg *)vp; int tid = wa->tid; AXPool *p = wa->p;
    int64_t N = p->N, M = p->M;
    int32_t a = p->a, inv2_a = p->inv2_a;
    int64_t p2o = p->p2o;
    int64_t r_lo = (M * tid) / NT, r_hi = (M * (tid + 1)) / NT;
    int64_t i_lo = (N * tid) / NT, i_hi = (N * (tid + 1)) / NT;
    double *c = p->c, *cn = p->cn, *w = p->w;
    double w_main = p->w_main;
    int64_t r0_init[32], r0_step[32];
    int ma0 = (int)((2 * i_lo + p->m0_off) % a);
    for (int ph = 0; ph < a; ph++) {
        int ma = (ma0 + 2 * ph) % a;
        int8_t th = p->thit[ma];
        if (th >= 0) {
            int64_t m0 = 2 * (i_lo + ph) + p->m0_off;
            r0_init[ph] = ((((1LL << th) * m0) - inv2_a) / a) % M;
            r0_step[ph] = (2LL << th) % M;
        } else { r0_init[ph] = 0; r0_step[ph] = 0; }
    }
    for (int it = 0; it < p->max_it; it++) {
        for (int64_t r = r_lo; r < r_hi; r++) {
            double v = c[r];
            for (int j = 1; j < a; j++) { double x = c[r + j * M]; if (x < v) v = x; }
            w[r] = v;
        }
        spin_wait(&p->arr1, &p->gen1);
        double lmn = 1e300, lmx = 0.0;
        int64_t idx_c = (p2o * i_lo + p->step_mul) % N;
        int64_t r0_cur[32]; memcpy(r0_cur, r0_init, (size_t)a * 8);
        int ph = 0, ma = ma0;
        for (int64_t i = i_lo; i < i_hi; i++) {
            double v = w_main * c[idx_c];
            int8_t th = p->thit[ma];
            if (th >= 0) {
                int64_t r0 = r0_cur[ph];
                v += p->ws[th] * w[r0];
                r0 += r0_step[ph]; if (r0 >= M) r0 -= M;
                r0_cur[ph] = r0;
            }
            cn[i] = v;
            double rt = v / c[i]; if (rt < lmn) lmn = rt; if (rt > lmx) lmx = rt;
            idx_c += p2o; if (idx_c >= N) idx_c %= N;
            ph++; ma += 2;
            if (ph == a) ph = 0;
            if (ma >= a) ma -= a;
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

static int ax_test_mt(int32_t a, int32_t ord2, int32_t inv2_a, int64_t N, double *c, double *cn, double *w, double gamma, int max_it, double tol, double *out_mn, double *out_mx) {
    int64_t M = N / a; int64_t p2o = 1LL << ord2;
    int64_t step_mul = (p2o * inv2_a - 1) / a, m0_off = (2 * inv2_a - 1) / a;
    double w_main = pow((double)p2o, -gamma);
    double ws[32]; for (int t = 0; t < ord2; t++) ws[t] = pow((double)a / (double)(1 << (t + 1)), gamma);
    int8_t thit[32]; for (int m = 0; m < a; m++) {
        thit[m] = -1;
        if (m != 0) for (int t = 0; t < ord2; t++) if ((((1 << t) * m) % a) == inv2_a) { thit[m] = (int8_t)t; break; }
    }
    if (N >= 15000) {
        AXPool p; memset(&p, 0, sizeof(p));
        p.c=c; p.cn=cn; p.w=w; p.N=N; p.M=M; p.a=a; p.ord2=ord2; p.inv2_a=inv2_a;
        p.p2o=p2o; p.step_mul=step_mul; p.m0_off=m0_off; p.w_main=w_main;
        memcpy(p.ws, ws, sizeof(ws)); memcpy(p.thit, thit, sizeof(thit));
        p.max_it=max_it; p.tol=tol;
        pthread_t th[NT]; AXWArg wa[NT];
        for (int t = 0; t < NT; t++) { wa[t] = (AXWArg){t, &p}; pthread_create(&th[t], NULL, ax_worker_opt, &wa[t]); }
        for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
        *out_mn = 0; *out_mx = 0;
        for (int t = 0; t < NT; t++) { if (t==0 || p.loc_mn[t] < *out_mn) *out_mn = p.loc_mn[t]; if (p.loc_mx[t] > *out_mx) *out_mx = p.loc_mx[t]; }
        return p.out_res;
    }
    double mn=0, mx=0;
    for (int it = 0; it < max_it; it++) {
        for (int64_t r = 0; r < M; r++) { double v = c[r]; for (int j = 1; j < a; j++) { double x = c[r + j * M]; if (x < v) v = x; } w[r] = v; }
        mn = 1e300; mx = 0.0;
        for (int64_t i = 0; i < N; i++) {
            double v = w_main * c[(p2o * i + step_mul) % N];
            int64_t m0 = 2 * i + m0_off; int8_t th = thit[m0 % a];
            if (th >= 0) v += ws[th] * w[((((1LL << th) * m0) - inv2_a) / a) % M];
            cn[i] = v; double rt = v / c[i]; if (rt < mn) mn = rt; if (rt > mx) mx = rt;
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

void kl_ax_sweep_mt(int32_t a, int32_t ord2, int32_t K_max, double *out_g, double *out_zr, double *out_rho1) {
    int32_t inv2_a = (a + 1) / 2;
    int64_t prevN = 0; double *prev_c = NULL; double lo = 0.0;
    for (int K = 2; K <= K_max; K++) {
        int64_t N = 1; for (int j = 0; j < K - 1; j++) N *= a; int64_t M = N / a;
        double *c = (double*)malloc((size_t)N*8), *cn = (double*)malloc((size_t)N*8), *w = (double*)malloc((size_t)M*8);
        if (prev_c) { for (int64_t i = 0; i < N; i++) c[i] = prev_c[i % prevN]; free(prev_c); }
        else { for (int64_t i = 0; i < N; i++) c[i] = 1.0; }
        double hi = 0.70, cur_lo = lo, mn, mx;
        int nbins = (N >= 1000000) ? 18 : 22;
        for (int b = 0; b < nbins; b++) {
            double mid = 0.5 * (cur_lo + hi);
            double tol = (N >= 1000000 && b < 9) ? 1e-6 : 1e-7;
            int res = ax_test_mt(a, ord2, inv2_a, N, c, cn, w, mid, 40000, tol, &mn, &mx);
            if (res == 0) res = ax_test_mt(a, ord2, inv2_a, N, c, cn, w, mid, 150000, 1e-8, &mn, &mx);
            if (res == 1) cur_lo = mid; else hi = mid;
        }
        ax_test_mt(a, ord2, inv2_a, N, c, cn, w, cur_lo - 1e-6, 60000, 1e-7, &mn, &mx);
        double zmin = 1e300, zmax = 0.0; for (int64_t i = 0; i < N; i++) { if (c[i] < zmin) zmin = c[i]; if (c[i] > zmax) zmax = c[i]; }
        out_g[K] = cur_lo; out_zr[K] = zmax / zmin;
        double *c1 = (double*)malloc((size_t)N*8); for (int64_t i = 0; i < N; i++) c1[i] = 1.0;
        ax_test_mt(a, ord2, inv2_a, N, c1, cn, w, 1.0, 200, -1.0, &mn, &mx);
        out_rho1[K] = 0.5 * (mn + mx); free(c1);
        lo = cur_lo; prev_c = c; prevN = N; free(cn); free(w);
    }
    if (prev_c) free(prev_c);
}

int audit_ax_identities(int32_t a, int32_t maxK, int32_t X, int64_t *out_max_err, int32_t *out_cnt, int32_t *out_self1) {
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
    int inv2_a = (a + 1) / 2;
    *out_self1 = reach[inv2_a] ? 1 : 0;
    int64_t maxM = 1; for (int j = 0; j < maxK; j++) maxM *= a;
    int64_t *D=(int64_t*)calloc((size_t)maxM,8), *O=(int64_t*)calloc((size_t)maxM,8), *Dy=(int64_t*)calloc((size_t)maxM,8), *Da=(int64_t*)calloc((size_t)maxM,8);
    int64_t m_err = 0;
    for (int K = 2; K <= maxK; K++) {
        int M = 1; for (int j = 0; j < K; j++) M *= a; int M1 = M / a;
        int inv2 = (M + 1) / 2;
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
                    int64_t adj = (r == inv2_a && !reach[inv2_a]) ? 1 : 0;
                    int64_t d2 = llabs((Da[r] + adj) - os); if (d2 > m_err) m_err = d2;
                }
            }
        }
    }
    free(D); free(O); free(Dy); free(Da); free(reach);
    *out_max_err = m_err; *out_cnt = cnt; return 0;
}

typedef struct {
    int32_t tid, nt, a, max_odd_steps;
    int64_t X, memN;
    const uint8_t *st;
    const int64_t *cyc_mins; int32_t n_cycs;
    uint8_t *odd_res;
    int64_t cap_u, cap_s, max_stp_hit;
} OddArg;

static void *odd_worker_brent(void *vp) {
    OddArg *arg = (OddArg*)vp;
    int32_t a = arg->a, max_stp = arg->max_odd_steps;
    int64_t X = arg->X, memN = arg->memN;
    const uint8_t *st = arg->st;
    const int64_t *cyc_mins = arg->cyc_mins;
    int32_t n_cycs = arg->n_cycs;
    uint8_t *odd_res = arg->odd_res;
    uint64_t u_lim = (UINT64_MAX - 1ULL) / (uint64_t)a;
    int64_t total_odds = (X + 1) / 2;
    int64_t i_lo = (total_odds * arg->tid) / arg->nt, i_hi = (total_odds * (arg->tid + 1)) / arg->nt;
    int64_t cu = 0, cs = 0, mhit = 0;
    for (int64_t idx = i_lo; idx < i_hi; idx++) {
        int64_t m = 2 * idx + 1;
        if (m <= memN && st[m] != 0) { odd_res[idx] = st[m]; continue; }
        uint64_t u = (uint64_t)m, tort = u, pwr = 1, lam = 0;
        uint8_t res = 254;
        for (int s = 1; s <= max_stp; s++) {
            if (u <= (uint64_t)memN) {
                uint8_t k = st[u];
                if (k != 0 && k != 254) { res = k; if (s > mhit) mhit = s; break; }
            }
            if (u > u_lim) { cu++; res = 254; break; }
            u = (uint64_t)a * u + 1ULL; u >>= __builtin_ctzll(u);
            if (u == tort) {
                uint64_t mn = u, v = u;
                do { v = (uint64_t)a * v + 1ULL; v >>= __builtin_ctzll(v); if (v < mn) mn = v; } while (v != u);
                int hit = 0;
                for (int q = 0; q < n_cycs; q++) if ((uint64_t)cyc_mins[q] == mn) { res = (uint8_t)(1 + q); hit = 1; break; }
                if (!hit) res = 63;
                break;
            }
            if (++lam == pwr) { tort = u; pwr <<= 1; lam = 0; }
            if (s == max_stp) cs++;
        }
        odd_res[idx] = res;
    }
    arg->cap_u = cu; arg->cap_s = cs; arg->max_stp_hit = mhit;
    return NULL;
}

void run_fast_census_brent(int32_t a, int64_t X, int64_t memN, int32_t max_odd_steps,
                           const int64_t *chk_x, int32_t n_chk,
                           int64_t *out_odd1, int64_t *out_all1, int64_t *out_allcyc,
                           int64_t *out_c2, int64_t *out_c3, int32_t *out_n_cycs, int64_t *out_cycs,
                           int64_t *out_cu, int64_t *out_cs, int64_t *out_mhit) {
    uint8_t *st = (uint8_t *)calloc((size_t)(memN + 1), 1);
    st[1] = 1;
    int64_t cyc_mins[64]; int32_t n_cycs = 1; cyc_mins[0] = 1;
    int64_t path[1024];
    uint64_t u_lim = (UINT64_MAX - 1ULL) / (uint64_t)a;
    for (int64_t n = 3; n <= memN; n += 2) {
        if (st[n] != 0) continue;
        uint64_t u = (uint64_t)n; int plen = 0; uint8_t res = 254;
        for (int k = 0; k < max_odd_steps; k++) {
            if (u <= (uint64_t)memN) {
                uint8_t cs = st[u];
                if (cs != 0) { res = cs; break; }
                int found = 0;
                for (int j = plen - 1; j >= 0; j--) {
                    if (path[j] == (int64_t)u) {
                        int64_t mn = (int64_t)u;
                        for (int q = j + 1; q < plen; q++) if (path[q] < mn) mn = path[q];
                        int cidx = -1;
                        for (int q = 0; q < n_cycs; q++) if (cyc_mins[q] == mn) { cidx = q; break; }
                        if (cidx < 0 && n_cycs < 60) { cidx = n_cycs; cyc_mins[n_cycs++] = mn; }
                        res = (uint8_t)(1 + cidx); found = 1; break;
                    }
                }
                if (found) break;
                if (plen < 1024) path[plen++] = (int64_t)u;
            }
            if (u > u_lim) { res = 254; break; }
            u = (uint64_t)a * u + 1ULL; u >>= __builtin_ctzll(u);
        }
        if (res != 254) for (int j = 0; j < plen; j++) if (st[path[j]] == 0) st[path[j]] = res;
    }
    int64_t total_odds = (X + 1) / 2;
    uint8_t *odd_res = (uint8_t *)malloc((size_t)total_odds);
    pthread_t th[NT]; OddArg args[NT];
    for (int t = 0; t < NT; t++) {
        args[t] = (OddArg){t, NT, a, max_odd_steps, X, memN, st, cyc_mins, n_cycs, odd_res, 0, 0, 0};
        pthread_create(&th[t], NULL, odd_worker_brent, &args[t]);
    }
    int64_t tcu = 0, tcs = 0, tmh = 0;
    for (int t = 0; t < NT; t++) {
        pthread_join(th[t], NULL); tcu += args[t].cap_u; tcs += args[t].cap_s;
        if (args[t].max_stp_hit > tmh) tmh = args[t].max_stp_hit;
    }
    for (int ci = 0; ci < n_chk; ci++) {
        int64_t xk = chk_x[ci], odd1 = 0, cnt[64] = {0}, max_idx = (xk - 1) / 2;
        for (int64_t idx = 0; idx <= max_idx; idx++) {
            uint8_t r = odd_res[idx];
            if (r >= 1 && r < 60) {
                int64_t m = 2 * idx + 1;
                int mult = 64 - __builtin_clzll((uint64_t)(xk / m));
                if (r == 1) odd1++;
                cnt[r] += mult;
            }
        }
        out_odd1[ci] = odd1; out_all1[ci] = cnt[1];
        int64_t tot = 0; for (int q = 1; q <= n_cycs; q++) tot += cnt[q];
        out_allcyc[ci] = tot;
        out_c2[ci] = (n_cycs >= 2) ? cnt[2] : 0;
        out_c3[ci] = (n_cycs >= 3) ? cnt[3] : 0;
    }
    *out_n_cycs = n_cycs; for (int i = 0; i < n_cycs; i++) out_cycs[i] = cyc_mins[i];
    *out_cu = tcu; *out_cs = tcs; *out_mhit = tmh;
    free(st); free(odd_res);
}

int64_t bfs_bounded_chk(int32_t a, int64_t seed, int64_t X, const int64_t *chk_x, int32_t n_chk, int64_t *out_cnt) {
    uint8_t *vis = (uint8_t *)calloc((size_t)(X + 1), 1);
    int64_t *q = (int64_t *)malloc(500000 * 8); int64_t qh = 0, qt = 0;
    vis[seed] = 1; q[qt++] = seed;
    while (qh < qt) {
        int64_t y = q[qh++], e = 2 * y;
        if (e <= X && !vis[e]) { vis[e] = 1; q[qt++] = e; }
        if ((2 * y - 1) % a == 0) {
            int64_t o = (2 * y - 1) / a;
            if (o >= 1 && o <= X && (o & 1) && !vis[o]) { vis[o] = 1; q[qt++] = o; }
        }
    }
    int64_t c = 0; int ci = 0;
    for (int64_t n = 1; n <= X; n++) {
        if (vis[n]) c++;
        if (ci < n_chk && n == chk_x[ci]) { out_cnt[ci] = c; ci++; }
    }
    free(vis); free(q); return qt;
}

// ---------------- [HV2] MT u320 PACKER + u256/u384/u1536 ROUTE-C + MT TMAX VERIFY ----------------
typedef struct { uint64_t w[4]; } u256;
typedef struct { uint64_t w[5]; } u320;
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
static inline u320 u320_add(u320 a, u320 b) { __uint128_t c=0; for(int i=0;i<5;i++){c+=(__uint128_t)a.w[i]+b.w[i];a.w[i]=(uint64_t)c;c>>=64;} return a; }
static inline u320 u320_sub(u320 a, u320 b) { uint64_t bor=0; for(int i=0;i<5;i++){__uint128_t ai=a.w[i],bi=(__uint128_t)b.w[i]+bor;if(ai>=bi){a.w[i]=(uint64_t)(ai-bi);bor=0;}else{a.w[i]=(uint64_t)((((__uint128_t)1<<64)+ai)-bi);bor=1;}} return a; }
static inline u320 u320_mul_u64(u320 a, uint64_t m) { __uint128_t c=0; for(int i=0;i<5;i++){c+=(__uint128_t)a.w[i]*m;a.w[i]=(uint64_t)c;c>>=64;} return a; }
static u320 div_u64_256(uint64_t num, uint64_t den) {
    u320 q={{0,0,0,0,0}}; __uint128_t rem=num;
    for(int w=3;w>=0;w--){rem<<=64;uint64_t qi=(uint64_t)(rem/den);rem%=den;q.w[w]=qi;} return q;
}
static inline u320 u320_mul_256(u320 a, u320 b) {
    uint64_t p[10]={0};
    for(int i=0;i<4;i++){__uint128_t c=0;for(int j=0;j<4;j++){c+=(__uint128_t)p[i+j]+(__uint128_t)a.w[i]*b.w[j];p[i+j]=(uint64_t)c;c>>=64;}p[i+4]+=(uint64_t)c;}
    return (u320){{p[4],p[5],p[6],p[7],p[8]}};
}
static u320 div_u320_u32(u320 a, uint32_t d) {
    u320 q={{0,0,0,0,0}}; __uint128_t rem=0;
    for(int i=4;i>=0;i--){rem=(rem<<64)|a.w[i];q.w[i]=(uint64_t)(rem/d);rem%=d;} return q;
}
static u256 scale_down_256(u320 a, u256 S) {
    uint64_t p[9]={0};
    for(int i=0;i<5;i++){__uint128_t c=0;for(int j=0;j<4;j++){c+=(__uint128_t)p[i+j]+(__uint128_t)a.w[i]*S.w[j];p[i+j]=(uint64_t)c;c>>=64;}p[i+4]+=(uint64_t)c;}
    return (u256){{p[4],p[5],p[6],p[7]}};
}

typedef struct {
    int32_t tid, nt, N; const uint32_t *as; const u320 *ln_j; u320 ln2, inv_ln2_256;
    u256 S60, S65, S70; uint64_t *out_packed; double *out_alpf;
} PackArg;
static void *pack_worker(void *vp) {
    PackArg *arg=(PackArg*)vp;
    for (int i=arg->tid; i<arg->N; i+=arg->nt) {
        uint32_t a=arg->as[i]; int Ba=32-__builtin_clz(a), sh=Ba-7;
        uint32_t half_s=(sh>0)?(1U<<(sh-1)):0, j=(a+half_s)>>sh;
        uint64_t ref=(uint64_t)j<<sh; int neg=(a<ref);
        uint64_t diff=neg?(ref-a):(a-ref), den=(uint64_t)a+ref;
        u320 y=div_u64_256(diff,den), y2=u320_mul_256(y,y), term=y, s_corr=y;
        for(int k=1;k<=16;k++){term=u320_mul_256(term,y2);s_corr=u320_add(s_corr,div_u320_u32(term,(uint32_t)(2*k+1)));}
        s_corr=u320_add(s_corr,s_corr);
        u320 lg=u320_add(u320_mul_u64(arg->ln2,(uint64_t)sh),arg->ln_j[j-64]);
        lg=neg?u320_sub(lg,s_corr):u320_add(lg,s_corr);
        u320 frac_inv=arg->inv_ln2_256; frac_inv.w[4]=0;
        u320 prod=u320_add(lg,u320_mul_256((u320){{lg.w[0],lg.w[1],lg.w[2],lg.w[3],0}},frac_inv));
        prod=u320_add(prod,u320_mul_u64(frac_inv,lg.w[4]));
        uint64_t *pk=arg->out_packed+(size_t)i*16;
        pk[0]=(prod.w[0]>>16)|(prod.w[1]<<48); pk[1]=(prod.w[1]>>16)|(prod.w[2]<<48);
        pk[2]=(prod.w[2]>>16)|(prod.w[3]<<48); pk[3]=(prod.w[3]>>16)|(prod.w[4]<<48);
        u256 l60=scale_down_256(lg,arg->S60), l65=scale_down_256(lg,arg->S65), l70=scale_down_256(lg,arg->S70);
        for(int w=0;w<4;w++){pk[4+w]=l60.w[w];pk[8+w]=l65.w[w];pk[12+w]=l70.w[w];}
        arg->out_alpf[i]=(double)prod.w[4]+(double)prod.w[3]/18446744073709551616.0;
    }
    return NULL;
}
void pack_all_mt(int32_t N, const uint32_t *as, const uint64_t *tbl_w5, const uint64_t *consts, int32_t nt, uint64_t *packed, double *alpf) {
    u320 ln_j[65]; for(int i=0;i<65;i++) for(int w=0;w<5;w++) ln_j[i].w[w]=tbl_w5[i*5+w];
    u320 ln2={{consts[0],consts[1],consts[2],consts[3],consts[4]}}, inv={{consts[5],consts[6],consts[7],consts[8],consts[9]}};
    u256 S60={{consts[10],consts[11],consts[12],consts[13]}}, S65={{consts[14],consts[15],consts[16],consts[17]}}, S70={{consts[18],consts[19],consts[20],consts[21]}};
    pthread_t th[16]; PackArg args[16];
    for(int t=0;t<nt;t++){args[t]=(PackArg){t,nt,N,as,ln_j,ln2,inv,S60,S65,S70,packed,alpf};pthread_create(&th[t],NULL,pack_worker,&args[t]);}
    for(int t=0;t<nt;t++) pthread_join(th[t],NULL);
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

void verify_tmax_scan(int32_t N, const uint32_t *as, const uint64_t *packed, const uint64_t *out_km, const uint64_t *out_kp,
                      const uint64_t *ln2_w8, uint64_t *out_t_per_a,
                      int32_t *out_non1, int32_t *out_ones_cnt, int32_t *out_max_st, int32_t *out_err) {
    u256 L2_70={{ln2_w8[0],ln2_w8[1],ln2_w8[2],ln2_w8[3]}}, U2_70={{ln2_w8[4],ln2_w8[5],ln2_w8[6],ln2_w8[7]}};
    int non1=0, ones_cnt=0, err=0, max_st=0;
    for (int i = 0; i < N; i++) {
        uint32_t a=as[i]; const uint64_t *pk=packed+(size_t)i*16;
        u256 a240={{pk[0],pk[1],pk[2],pk[3]}}, l70={{pk[12],pk[13],pk[14],pk[15]}}, l70_hi=l70;
        {__uint128_t c=4;for(int w=0;w<4&&c;w++){c+=l70_hi.w[w];l70_hi.w[w]=(uint64_t)c;c>>=64;}}
        uint64_t best_T = 0;
        for (int mi = 0; mi < 3; mi++) {
            int m=mi+1;
            for (int side = 0; side < 2; side++) {
                int sgn=(side==0)?1:-1; uint64_t K=(side==0)?out_kp[i*3+mi]:out_km[i*3+mi];
                __uint128_t c=0; uint64_t pw[5];
                for(int w=0;w<4;w++){c+=(__uint128_t)K*a240.w[w];pw[w]=(uint64_t)c;c>>=64;} pw[4]=(uint64_t)c;
                uint64_t ip=(pw[3]>>48)|(pw[4]<<16), q=(side==0)?(ip+1):ip;
                u256 ql, kr, gap;
                if (side == 0) {
                    c=0;for(int w=0;w<4;w++){c+=(__uint128_t)q*L2_70.w[w];ql.w[w]=(uint64_t)c;c>>=64;}
                    c=0;for(int w=0;w<4;w++){c+=(__uint128_t)K*l70_hi.w[w];kr.w[w]=(uint64_t)c;c>>=64;}
                    gap=u256_sub(ql,kr);
                } else {
                    c=0;for(int w=0;w<4;w++){c+=(__uint128_t)K*l70.w[w];kr.w[w]=(uint64_t)c;c>>=64;}
                    c=0;for(int w=0;w<4;w++){c+=(__uint128_t)q*U2_70.w[w];ql.w[w]=(uint64_t)c;c>>=64;}
                    gap=u256_sub(kr,ql);
                }
                double g_d=0.0, s_d=1.0; for(int w=0;w<4;w++){g_d+=(double)gap.w[w]*s_d;s_d*=18446744073709551616.0;}
                uint64_t Tmax=(uint64_t)((double)m*1e70/((double)(a-2)*g_d))+1ULL;
                if(Tmax>best_T) best_T=Tmax;
                for (uint64_t x0 = 1; x0 <= Tmax; x0 += 2) {
                    if (a % 3 == 0 && x0 % 3 == 0) continue;
                    __uint128_t cur=x0; int dl=m, st_c=0, ok=0;
                    while (st_c < 200) {
                        st_c++; __uint128_t y=(__uint128_t)a*cur+sgn;
                        uint64_t lo=(uint64_t)y, hi=(uint64_t)(y>>64);
                        int v=lo?__builtin_ctzll(lo):(64+__builtin_ctzll(hi));
                        __uint128_t nxt=y>>v;
                        if(nxt<x0){ok=1;break;}
                        if(nxt==x0){if(x0==1)ones_cnt++;else non1++;ok=1;break;}
                        if(v>=2){if(dl<=1){ok=1;break;}dl--;}
                        cur=nxt;
                    }
                    if(!ok) err++; if(st_c>max_st) max_st=st_c;
                }
            }
        }
        out_t_per_a[i] = best_T;
    }
    *out_non1=non1; *out_ones_cnt=ones_cnt; *out_max_st=max_st; *out_err=err;
}

// ---------------- [HV3] O(K) INCREMENTAL u1024 BEAM + u16k DIRECT RETURN ----------------
typedef struct { uint64_t w[16]; } u1024;
static inline u1024 u1024_zero(void) { u1024 r; memset(&r, 0, sizeof(r)); return r; }
static inline u1024 u1024_bit(int k) { u1024 r=u1024_zero(); r.w[k>>6]=1ULL<<(k&63); return r; }
static inline u1024 u1024_add_u32(u1024 a, uint32_t b) { __uint128_t c=(__uint128_t)a.w[0]+b; a.w[0]=(uint64_t)c; c>>=64; for(int i=1;i<16&&c;i++){c+=a.w[i];a.w[i]=(uint64_t)c;c>>=64;} return a; }
static inline u1024 u1024_add(u1024 a, u1024 b) { __uint128_t c=0; for(int i=0;i<16;i++){c+=(__uint128_t)a.w[i]+b.w[i];a.w[i]=(uint64_t)c;c>>=64;} return a; }
static inline int u1024_eq(u1024 a, u1024 b) { for(int i=0;i<16;i++) if(a.w[i]!=b.w[i]) return 0; return 1; }
static inline int u1024_lt(u1024 a, u1024 b) { for(int i=15;i>=0;i--) if(a.w[i]!=b.w[i]) return a.w[i]<b.w[i]; return 0; }
static inline u1024 u1024_mul3(u1024 a) { __uint128_t c=0; for(int i=0;i<16;i++){c+=(__uint128_t)a.w[i]*3ULL;a.w[i]=(uint64_t)c;c>>=64;} return a; }
static inline u1024 u1024_shl1(u1024 a) { u1024 r; r.w[0]=a.w[0]<<1; for(int i=1;i<16;i++) r.w[i]=(a.w[i]<<1)|(a.w[i-1]>>63); return r; }
static inline u1024 u1024_shr1(u1024 a) { u1024 r; for(int i=0;i<15;i++) r.w[i]=(a.w[i]>>1)|(a.w[i+1]<<63); r.w[15]=a.w[15]>>1; return r; }
static inline u1024 u1024_mul3_p1_shr1(u1024 a) { __uint128_t c=1; uint64_t tmp[16]; for(int i=0;i<16;i++){c+=(__uint128_t)a.w[i]*3ULL;tmp[i]=(uint64_t)c;c>>=64;} u1024 r; for(int i=0;i<15;i++) r.w[i]=(tmp[i]>>1)|(tmp[i+1]<<63); r.w[15]=(tmp[15]>>1)|((uint64_t)c<<63); return r; }
static int32_t MIN_O[1024]; static u1024 POW3[640];
static void init_tables(void) {
    MIN_O[0]=0; u1024 p3=u1024_bit(0), p2=u1024_bit(0); int o=0;
    for(int t=1;t<1024;t++){p2=u1024_shl1(p2);while(u1024_lt(p3,p2)){p3=u1024_mul3(p3);o++;}MIN_O[t]=o;}
    POW3[0]=u1024_bit(0); for(int i=1;i<640;i++) POW3[i]=u1024_mul3(POW3[i-1]);
}
typedef struct { u1024 r, u1, u2; double score, cd1, cd2, delta; int32_t o1, o2; } IncBeam;
static int cmp_inc(const void *a, const void *b) { double sa=((const IncBeam*)a)->score, sb=((const IncBeam*)b)->score; return (sa<sb)?-1:(sa>sb?1:0); }
static inline int trace_s24_fast(uint64_t r, int K) { uint64_t u=r; int32_t o=0; for(int s=1;s<=K;s++){if(u&1){o++;u=(3*u+1)>>1;}else{u>>=1;}if(o<MIN_O[s])return 0;} return 1; }
static inline void trace_init24(u1024 r, int K, u1024 *out_u, int32_t *out_o, double *out_cd3) {
    u1024 u=r; int32_t o=0; double cd3=0.0,inv3=1.0/3.0,p3=1.0,p2=1.0;
    for(int s=1;s<=K;s++){if(u.w[0]&1){o++;u=u1024_mul3_p1_shr1(u);p3*=inv3;cd3+=p2*p3;}else{u=u1024_shr1(u);}p2*=2.0;}
    *out_u=u; *out_o=o; *out_cd3=cd3;
}
int beam_hunt_inc(int32_t K_max, int32_t beam_w, int32_t d, double o_pen, int32_t req_m128, int32_t check_k,
                  int32_t *out_K, int32_t *out_o, uint64_t *out_w16, double *out_delta_prev) {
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
            u1024 rr=u1024_zero(); rr.w[0]=s24[i]; u1024 u1,u2; int32_t o1,o2; double cd1,cd2;
            trace_init24(rr,24,&u1,&o1,&cd1); trace_init24(u1024_add_u32(rr,(uint32_t)d),24,&u2,&o2,&cd2);
            beam[nb++]=(IncBeam){rr,u1,u2,0.0,cd1,cd2,cd1-cd2,o1,o2};
        }
    }
    free(s24); free(bm); *out_K=-1; *out_o=0; *out_delta_prev=0.0; double p2=exp2(24.0);
    for(int K=25;K<=K_max;K++){
        u1024 half=u1024_bit(K-1); int nn=0;
        for(int i=0;i<nb;i++){
            const IncBeam *cur=&beam[i];
            for(int bit=0;bit<2;bit++){
                u1024 r1=bit?u1024_add(cur->r,half):cur->r;
                u1024 u1=bit?u1024_add(cur->u1,POW3[cur->o1]):cur->u1;
                u1024 u2=bit?u1024_add(cur->u2,POW3[cur->o2]):cur->u2;
                int32_t o1=cur->o1, o2=cur->o2; double cd1=cur->cd1, cd2=cur->cd2;
                if(u1.w[0]&1){o1++;u1=u1024_mul3_p1_shr1(u1);cd1+=p2/pow(3.0,(double)o1);}else{u1=u1024_shr1(u1);}
                if(o1<MIN_O[K]) continue;
                if(u2.w[0]&1){o2++;u2=u1024_mul3_p1_shr1(u2);cd2+=p2/pow(3.0,(double)o2);}else{u2=u1024_shr1(u2);}
                if(o2<MIN_O[K]) continue;
                if(u1024_eq(u1,u2) && o1==o2){*out_K=K;*out_o=o1;for(int k=0;k<16;k++)out_w16[k]=r1.w[k];free(beam);free(nxtb);return 0;}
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


def u320_words(val):
    return [(val >> (64 * j)) & 0xFFFFFFFFFFFFFFFF for j in range(5)]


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


def solve_gw_root(a):
    if a <= 4:
        return 1.0
    lo, hi = 1e-6, 1.0 - 1e-12
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if (a ** (mid - 1.0)) - ((2.0 ** mid) - 1.0) > 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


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


with tempfile.TemporaryDirectory(prefix="hv_") as td:
    cp, sp = os.path.join(td, "hv.c"), os.path.join(td, "hv.so")
    with open(cp, "w") as f:
        f.write(C_HV_SRC)
    clang_proc = subprocess.Popen(
        ["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp, "-lm"]
    )

    # Overlap SPF prime sieve up to 1,160,005 with clang compilation
    MAX_A = 1160005
    spf = list(range(MAX_A))
    for i in range(2, int(MAX_A ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, MAX_A, i):
                if spf[j] == j: spf[j] = i

    as_list = list(range(1060003, 1160002, 2))
    N_rc = len(as_list)
    assert N_rc == 50000 and 530000 + N_rc == 580000 and 580000 * 6 == 3480000
    new_p = comp_max_pf = 0
    for a in as_list:
        if spf[a] == a:
            new_p += 1
        else:
            rem, mp = a, 0
            while rem > 1:
                pr = spf[rem]; mp = max(mp, pr)
                while rem % pr == 0: rem //= pr
            comp_max_pf = max(comp_max_pf, mp)

    assert clang_proc.wait() == 0
    lib = ctypes.CDLL(sp)
    lib.kl_ax_sweep_mt.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_void_p] * 3
    lib.audit_ax_identities.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_void_p] * 3
    lib.run_fast_census_brent.argtypes = [ctypes.c_int32, ctypes.c_int64, ctypes.c_int64, ctypes.c_int32] + [ctypes.c_void_p] * 11
    lib.bfs_bounded_chk.argtypes = [ctypes.c_int32, ctypes.c_int64, ctypes.c_int64] + [ctypes.c_void_p] * 3
    lib.bfs_bounded_chk.restype = ctypes.c_int64
    lib.pack_all_mt.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 3 + [ctypes.c_int32] + [ctypes.c_void_p] * 2
    lib.run_rc_batch.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 4 + [ctypes.c_double, ctypes.c_int32] + [ctypes.c_void_p] * 9
    lib.verify_tmax_scan.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 10
    lib.beam_hunt_inc.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_double] + [ctypes.c_int32] * 2 + [ctypes.c_void_p] * 4
    lib.dr_scan_c.argtypes = [ctypes.c_uint64, ctypes.c_int32] + [ctypes.c_void_p] * 5 + [ctypes.c_int32] * 3 + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [HV1] a^{gamma-1} = 2^gamma - 1 BRANCHING-DIMENSION LAW (5e7 CENSUS + KL)
    # =========================================================================
    print("\n[HV1] TESTING THE a^{gamma-1} = 2^gamma - 1 BRANCHING-DIMENSION LAW (a in {3,4,5,7,9,11}, X = 50,000,000 & KL)")

    lo_c, hi_c = 7.0, 8.0
    for _ in range(80):
        mid_c = 0.5 * (lo_c + hi_c)
        g_log = math.log(2.0) / math.log(mid_c)
        if (mid_c ** (g_log - 1.0)) - (2.0 ** g_log - 1.0) > 0:
            lo_c = mid_c
        else:
            hi_c = mid_c
    a_cross = 0.5 * (lo_c + hi_c)
    assert 7.2 < a_cross < 7.4

    gw_roots = {}
    for a_v in (3, 4, 5, 7, 9, 11):
        gs = solve_gw_root(a_v)
        l2la = math.log(2.0) / math.log(a_v)
        gw_roots[a_v] = (gs, l2la)
        if a_v > 4:
            assert abs((a_v ** (gs - 1.0)) - (2.0 ** gs - 1.0)) < 1e-12
    assert abs(gw_roots[5][0] - 0.650918639898) < 1e-9 and abs(gw_roots[7][0] - 0.373501034431) < 1e-9
    assert gw_roots[5][0] > gw_roots[5][1] and gw_roots[7][0] > gw_roots[7][1]
    assert gw_roots[9][0] < gw_roots[9][1] and gw_roots[11][0] < gw_roots[11][1]

    print(f"  * Exact Galton-Watson Equation a^(gamma-1) = 2^gamma - 1 (phase transition a_c=4, GW vs log2/loga crossover a_cross={a_cross:.4f}):")
    for a_v in (3, 4, 5, 7, 9, 11):
        gs, l2la = gw_roots[a_v]
        rel = ">" if gs > l2la else "<"
        note = "unique root (ln3 < 2 ln2, full density)" if a_v == 3 else ("CRITICAL THRESHOLD ln4 = 2 ln2!" if a_v == 4 else f"{rel} log2/log{a_v}={l2la:.6f}")
        print(f"    - a={a_v:2d}: gamma_{a_v}^* = {gs:.7f} ({note})")

    ax_audit = {}
    for a_v, mK_a, X_a in ((5, 4, 50000), (7, 3, 50000), (9, 3, 50000), (11, 3, 50000)):
        me, cnt, s1 = ctypes.c_int64(), ctypes.c_int32(), ctypes.c_int32()
        lib.audit_ax_identities(a_v, mK_a, X_a, ctypes.byref(me), ctypes.byref(cnt), ctypes.byref(s1))
        assert me.value == 0 and s1.value == (1 if a_v in (5, 7) else 0)
        ax_audit[a_v] = (me.value, cnt.value, s1.value)
    print("  * Exact ax+1 Partition Disjointness Audit (X=50,000, hit-1 sink adj when self1=0):", ", ".join(f"a={av} (self1={ax_audit[av][2]}, max_err=0, cnt={ax_audit[av][1]})" for av in (5, 7, 9, 11)))

    # 8-thread Brent forward census up to X = 50,000,000 + BFS <= 10^7 cross-check!
    chks = [10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7, 30000000, 50000000]
    chk_arr = (ctypes.c_int64 * len(chks))(*chks)
    bfs_chks = chks[:5]
    bfs_chk_arr = (ctypes.c_int64 * len(bfs_chks))(*bfs_chks)
    print("  * 8-Thread Forward Brent Census through X = 50,000,000 (5e7, cs == 0) vs BFS(<= 10^7) & GW Slope gamma_a^*:")
    for a_v in (5, 7, 9, 11):
        t_c0 = time.perf_counter()
        o1, a1, ac, c2, c3, cycs = [(ctypes.c_int64 * len(chks))() for _ in range(5)] + [(ctypes.c_int64 * 64)()]
        nc, cu, cs, mh = ctypes.c_int32(), ctypes.c_int64(), ctypes.c_int64(), ctypes.c_int64()
        lib.run_fast_census_brent(a_v, 50000000, 500000, 800, chk_arr, len(chks), o1, a1, ac, c2, c3, ctypes.byref(nc), cycs, ctypes.byref(cu), ctypes.byref(cs), ctypes.byref(mh))
        dt_c = time.perf_counter() - t_c0
        assert cs.value == 0
        bfs_c = (ctypes.c_int64 * len(bfs_chks))()
        lib.bfs_bounded_chk(a_v, 1, 10000000, bfs_chk_arr, len(bfs_chks), bfs_c)
        for j in range(len(bfs_chks)):
            assert bfs_c[j] <= a1[j]
        cyc_list = [int(cycs[j]) for j in range(nc.value)]
        assert cyc_list == ([1, 13, 17] if a_v == 5 else [1])
        sl_1_10m_50m = math.log(a1[6] / a1[4]) / math.log(50000000 / 10000000)
        sl_a_10m_50m = math.log(ac[6] / ac[4]) / math.log(50000000 / 10000000)
        sl_1_1m_10m = math.log(a1[4] / a1[3]) / math.log(10.0)
        sl_o_10m_50m = math.log(o1[6] / o1[4]) / math.log(5.0)
        print(f"    - a={a_v:2d} (dt={dt_c:.3f}s, cycs={cyc_list}, max_hit_odd_stp={mh.value}, BFS<=1e7={bfs_c[4]:,d}/{a1[4]:,d}):")
        if a_v == 5:
            assert abs(sl_a_10m_50m - gw_roots[5][0]) < 0.003
            sh1, sh2, sh3 = 100.0 * a1[6] / ac[6], 100.0 * c2[6] / ac[6], 100.0 * c3[6] / ac[6]
            print(f"      1e6->1e7->5e7: pi_1=({a1[3]:,d}, {a1[4]:,d}, {a1[6]:,d}) [dec_1={sl_1_1m_10m:.4f} -> {sl_1_10m_50m:.4f}], pi_all=({ac[3]:,d}, {ac[4]:,d}, {ac[6]:,d}) [dec_all={sl_a_10m_50m:.4f} vs g5*={gw_roots[5][0]:.4f}!]")
            print(f"      odd_1(1e7->5e7)=({o1[4]:,d}->{o1[6]:,d}, slope={sl_o_10m_50m:.4f}) | 5e7 cycle split: {{1}}={a1[6]:,d}({sh1:.2f}%), {{13}}={c2[6]:,d}({sh2:.2f}%), {{17}}={c3[6]:,d}({sh3:.2f}%)")
        else:
            print(f"      1e5->1e6->1e7->5e7: pi_1=({a1[2]:,d}, {a1[3]:,d}, {a1[4]:,d}, {a1[6]:,d}) [dec_1={sl_1_1m_10m:.4f} -> {sl_1_10m_50m:.4f}], odd_1=({o1[2]:,d}, {o1[3]:,d}, {o1[4]:,d}, {o1[6]:,d}) [odd_slope={sl_o_10m_50m:.4f}, log(pi_1)/log(5e7)={math.log(a1[6])/math.log(5e7):.4f}, log(odd)/log(5e7)={math.log(o1[6])/math.log(5e7):.4f} vs g*={gw_roots[a_v][0]:.4f}]")

    # 8-thread Optimized KL Sweeps: a=5 K=2..10, a=7 K=2..8, a=9 K=2..7, a=11 K=2..6
    print("  * 8-Thread Optimized KL Sweeps (a^K, rho(M_K(1)) < 1) & 1/K Extrapolations toward gamma_a^*:")
    for a_v, ord2, Km in ((5, 4, 10), (7, 3, 8), (9, 6, 7), (11, 10, 6)):
        t_k0 = time.perf_counter()
        ga, zra, r1a = (ctypes.c_double * 15)(), (ctypes.c_double * 15)(), (ctypes.c_double * 15)()
        lib.kl_ax_sweep_mt(a_v, ord2, Km, ga, zra, r1a)
        dt_k = time.perf_counter() - t_k0
        assert all(r1a[k] < 1.0 for k in range(2, Km + 1))
        ks_f = np.array(list(range(Km - 3, Km + 1)), dtype=np.float64)
        gs_f = np.array([ga[int(k)] for k in ks_f], dtype=np.float64)
        g_invk = float(np.polyfit(1.0 / ks_f, gs_f, 1)[1])
        pts_str = ", ".join(f"K={k}:{ga[k]:.6f}(rho1={r1a[k]:.4f})" for k in range(max(2, Km - 2), Km + 1))
        if a_v == 5:
            assert ga[10] > 0.477 and ga[10] > gw_roots[5][1]
        print(f"    - a={a_v:2d} K=2..{Km:2d} ({a_v**(Km-1):9,d} st, dt={dt_k:.3f}s): {pts_str} | zr={zra[Km]:.1f} | 1/K_last4->{g_invk:.4f} (g*={gw_roots[a_v][0]:.4f})")

    # =========================================================================
    # [HV2] ROUTE-C [1,060,003..1,160,001] (50k B=21/E=103 -> 3.48M CASES / 580k MOD)
    # =========================================================================
    print("\n[HV2] ROUTE-C [1,060,003..1,160,001] (50,000 B=21/E=103 MOD = 300,000 CASES -> 3,480,000 CASES / 580,000 MOD!)")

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
        u256_words(L2_70) + u256_words(U2_70) + u256_words(SCALE70),
        dtype=np.uint64,
    )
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

    ln2_arr = np.array(u256_words(L2_70) + u256_words(U2_70), dtype=np.uint64)
    t_per_a = np.empty(N_rc, dtype=np.uint64)
    c_non1, c_oc, c_mst, c_err = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_int32(), ctypes.c_int32()
    lib.verify_tmax_scan(N_rc, as_arr.ctypes.data, packed.ctypes.data, out_km.ctypes.data, out_kp.ctypes.data, ln2_arr.ctypes.data,
                         t_per_a.ctypes.data, ctypes.byref(c_non1), ctypes.byref(c_oc), ctypes.byref(c_mst), ctypes.byref(c_err))
    dt_rc = time.perf_counter() - t_rc0
    assert c_non1.value == 0 and c_oc.value == 0 and c_err.value == 0

    max_ai_idx = int(np.argmax(out_ai))
    max_ai = (int(out_ai[max_ai_idx]), as_list[max_ai_idx])
    max_e, max_br, max_Ksm = int(np.max(out_e)), int(np.max(out_br)), int(np.max(out_ks))
    top_q = sorted([((int(qm_hi[i]) << 64) | int(qm_lo[i]), as_list[i]) for i in range(N_rc) if qm_hi[i] or qm_lo[i] > 10 ** 19], reverse=True)

    # Exact 75-digit Decimal cross-check on top-50 T_max candidates + 150 evenly spaced samples + all extremals
    chk_idxs = sorted(set(list(np.argsort(t_per_a)[-50:]) + list(range(0, N_rc, 333)) + [max_ai_idx, int(np.argmax(out_e)), int(np.argmax(out_ks)) // 3]))
    max_T = (0, "")
    for idx in chk_idxs:
        a = as_list[idx]
        lg = Decimal(a).ln(); al = lg / ln2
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

    print(f"  * Route-C [1,060,003..1,160,001] (50,000 mod = 300,000 cases, dt={dt_rc:.3f}s -> [3..1,160,001] = 3,480,000 CASES / 580,000 MOD!): 0/300,000 non-{{1}} & 0/300,000 {{1}}!")
    print(f"    - 3-Stage SCALE70 closure (B=21 / E=103): {le60_all}/50,000 ({100.0*le60_all/N_rc:.2f}%) <= SCALE60, {only65:,d}/50,000 ({100.0*only65/N_rc:.2f}%) at SCALE65, {over65_all:,d}/50,000 ({100.0*over65_all/N_rc:.2f}%) at SCALE70, 0/50,000 > SCALE70!")
    print(f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} primes + {N_rc-new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={c_mst.value}")

    # =========================================================================
    # [HV3] FIRST d=+128 (2^7!) WITNESS (S_871) & DR [1,051..1,099] (<= 250)
    # =========================================================================
    print("\n[HV3] FIRST d=+128 (2^7!) WITNESS (S_871) & DR [1,051..1,099] (<= 250)")

    min_o = [0]; oo = 0
    for t in range(1, 1024):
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
            assert sorted({r % 128 for r in S8 if ((r + 128) % M) in bm}) == [27, 31, 63, 103, 111, 127]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w16 = (ctypes.c_uint64 * 16)()
    lib.beam_hunt_inc(960, 1500, 128, 0.0, 31, 840, ctypes.byref(kc), ctypes.byref(oc), w16, ctypes.byref(dpc))
    r1_128 = sum(int(w16[i]) << (64 * i) for i in range(16))
    assert (kc.value, oc.value) == (871, 550) and min_o[871] == 550 and r1_128 < (1 << 871) and r1_128 % 128 == 31

    o128_0, v128_0, dc128_0, t128_0 = verify_pair_exact(r1_128, r1_128 + 128, 871)
    o128_a, v128_a, dc128_a, _ = verify_pair_exact((1 << 900) + r1_128, (1 << 900) + r1_128 + 128, 871)
    assert o128_0 == o128_a == 550 and dc128_0 == dc128_a == 128 * (3 ** 550)

    ladder32 = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228),
        (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330), (52, 348, 363), (56, 374, 387), (60, 400, 421), (64, 425, 443),
        (68, 450, 468), (72, 480, 497), (76, 500, 523), (80, 530, 550), (84, 550, 574), (88, 575, 600), (92, 600, 633), (96, 630, 659),
        (100, 650, 699), (104, 680, 731), (108, 700, 741), (112, 725, 761), (116, 760, 786), (120, 790, 820), (124, 815, 845), (128, 840, 871),
    ]
    mx_d = sum(d for d, _, _ in ladder32) / 32; my_d = sum(k for _, _, k in ladder32) / 32
    slp_d = sum((d - mx_d) * (k - my_d) for d, _, k in ladder32) / sum((d - mx_d) ** 2 for d, _, _ in ladder32)
    int_d = my_d - slp_d * mx_d

    print("  * S_8 Lock-In for d=+128 (2^7, invariant K=8..16): 6/128 classes {27,31,63,103,111,127} mod 128!")
    print(f"  * First Explicit d=+128 Witness (u1024 Beam w=1500, 31 mod 128, K=840 delta={dpc.value:.5f}): r1={r1_128:,d} (<2^871, mod128=31), r2=r1+128!")
    print(f"    - Exact S_871 merge (o=550 == MIN_O[871], c1-c2=128*3^550) verified at off=0 (val={v128_0:,d}) & off=2^900 (val={v128_a:,d}), tails={t128_0}!")
    print(f"  * 4Z 32-Point Ladder K_min(d)/d (d=4..128): [(128, 871, {871/128:.4f})] | 32-pt OLS ~ {slp_d:.4f}*d + {int_d:.4f}!")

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
    for a_val in range(1051, 1100, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        if dr[lp][0] > dr_max_p[0]: dr_max_p = (dr[lp][0], f"{lp}(k={dr[lp][1]},K={dr[lp][2]})")
        if dr[lm][0] > dr_max_m[0]: dr_max_m = (dr[lm][0], f"{lm}(k={dr[lm][1]},K={dr[lm][2]})")
        print(f"  * DR ({a_val}x+-1 <=250): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; {lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY")
    print(f"  * DR [1,051..1,099] (<= 250) Summary: 50/50 signs EMPTY (closing [21..1,099] = 1,080 signs!), max+={dr_max_p}, max-={dr_max_m}")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT HV ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
