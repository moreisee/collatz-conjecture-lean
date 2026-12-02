#!/usr/bin/env python3
"""
Report GK (§11.197):
  [GK1] Hunting the Very First Non-Dropping Collisions Across [1..1,000,000] x t=1..100 & Global S_K Phase Transition K=33->34:
        (a) Finite [1..1,000,000] x t=1..100 (128-bit C sieve in /tmp): 0 collisions for t=1..5; earliest collision at
            t=6: (a=47, b=143=3a+2, val=182); across t=6..100 total 10,463 distinct pairs / 67,173 instances (45 triples):
            67,113 with delta_o=1 (67,112 b=3a+2 + unique t=39 (325,883, 977,659=3a+10)), 49 delta_o=2 starting t=18
            (42,623, 383,615=9a+8), and UNIQUE delta_o=0 (S_K-type) pair (311,291, 311,295=a+4) merging at t=56, o=36,
            val=648,425 (asymptotically surviving through S_56 and S_66 at off=2^68!).
        (b) Global S_K extension (K0-jump C kernel in /tmp): K=33 (|S_33|=82,694,966) still has col_both=0 & col_cur=0;
            EXACT FIRST GLOBAL S_K MERGERS UNLOCK AT K_min=34 (|S_34|=151,917,636): col_both=5, col_cur=5, ALL 5/5 with
            d=+4, o=22, r1 === 59 (mod 64), extracted live and verified in exact Python arithmetic!
  [GK2] Route-C [42,003..46,001] (B=16/E=88, 2,000 Moduli = 12,000 Cases -> [3..46,001] = 138,000 CASES!):
        0/12,000 nontrivial cycles (0 {1}), 1,886/2,000 (94.30%) > SCALE55 closed 0/2,000 > SCALE60!
  [GK3] Unbounded m = 58 [23..31] ([5..31] Closure!), m = 59 [5..21], & Exact DR [261..269](<=250), [231..239](<=500),
        [141..149](<=800) (30/30 EMPTY, zero {1}!).
  [GK4] Complete m = 69, 70, 71, 72 [3..1,001] (Closing 1 <= m <= 72 Across ALL [3..1,001]!).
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
SCALE55 = 10 ** 55
L2_55 = 6931471805599453094172321214581765680755001343602552536
U2_55 = 6931471805599453094172321214581765680755001343602552551
SCALE60 = 10 ** 60
L2_60 = int(ln2_100 * SCALE60) - 5
U2_60 = int(ln2_100 * SCALE60) + 5

getcontext().prec = 75
ln2 = Decimal(2).ln()
log2_f = float(ln2)
assert L2_60 < int(ln2 * SCALE60) < U2_60

print("=" * 114)
print("REPORT GK: [1..1M] x t<=100 & GLOBAL S_33->S_34 TRANSITION, ROUTE-C 138K, m=58 CLOSURE/m=59, DR, & m=69..72")
print("=" * 114)


# =============================================================================
# SHARED /tmp C KERNELS FOR [GK1] & [GK3] DR
# =============================================================================
C_GK_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

static inline uint64_t mix64(uint64_t x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static inline uint64_t hash128(__uint128_t x) {
    uint64_t lo = (uint64_t)x, hi = (uint64_t)(x >> 64);
    lo ^= lo >> 30; lo *= 0xbf58476d1ce4e5b9ULL;
    hi ^= hi >> 27; hi *= 0x94d049bb133111ebULL;
    uint64_t z = lo ^ (hi * 0x9e3779b97f4a7c15ULL);
    return z ^ (z >> 31);
}

typedef struct { __uint128_t val; uint32_t n0; int32_t o; int32_t next; } Node1M;

/* stats indices:
   0:dist_pairs 1:inst_tot 2:triple_ev 3:first_t 4:first_a 5:first_b 6:first_val
   7:do0_cnt 8:do1_cnt 9:do1_non3 10:do2_cnt 11:do2_non9_8 12:other_cnt
   13:do0_t 14:do0_a 15:do0_b 16:do0_o 17:do0_val
   18:non3_t 19:non3_a 20:non3_b 21:non3_val
   22:do2_t 23:do2_a 24:do2_b 25:do2_val
   26:max_t_col0 (last t with 0 col before first_t)
*/
int hunt_1m_c(uint32_t N, int32_t T_max, int64_t *st, int32_t *out_alive_marks) {
    memset(st, 0, 27 * sizeof(int64_t));
    st[3] = 999999;
    st[13] = st[18] = st[22] = 999999;
    uint32_t *n0s = (uint32_t *)malloc(N * sizeof(uint32_t));
    __uint128_t *cur = (__uint128_t *)malloc(N * sizeof(__uint128_t));
    int32_t *os = (int32_t *)malloc(N * sizeof(int32_t));
    int32_t alive = 0;
    for (uint32_t n = 1; n <= N; n++) { n0s[alive] = n; cur[alive] = n; os[alive] = 0; alive++; }
    int32_t *head = (int32_t *)malloc((1u << 21) * sizeof(int32_t));
    Node1M *nodes = (Node1M *)malloc(N * sizeof(Node1M));
    uint64_t *pair_ht = (uint64_t *)calloc(1u << 20, sizeof(uint64_t));
    uint32_t pm = (1u << 20) - 1u;

    for (int t = 1; t <= T_max; t++) {
        int32_t na = 0;
        for (int32_t i = 0; i < alive; i++) {
            __uint128_t v = cur[i]; int32_t o = os[i];
            if (v & 1) { v = (3 * v + 1) >> 1; o++; } else v >>= 1;
            if (v >= (__uint128_t)n0s[i]) { n0s[na] = n0s[i]; cur[na] = v; os[na] = o; na++; }
        }
        alive = na;
        if (t == 1) out_alive_marks[0] = alive;
        if (t == 5) out_alive_marks[1] = alive;
        if (t == 6) out_alive_marks[2] = alive;
        if (t == 56) out_alive_marks[3] = alive;
        if (t == 100) out_alive_marks[4] = alive;
        if (alive <= 1) continue;
        uint32_t hbits = 10;
        while ((1u << hbits) < (uint32_t)alive * 2u) hbits++;
        uint32_t hmask = (1u << hbits) - 1u;
        memset(head, -1, (size_t)(hmask + 1u) * sizeof(int32_t));
        int32_t t_cols = 0;
        for (int32_t i = 0; i < alive; i++) {
            uint32_t h = (uint32_t)(hash128(cur[i]) & hmask);
            int32_t matches = 0;
            for (int32_t idx = head[h]; idx != -1; idx = nodes[idx].next) {
                if (nodes[idx].val == cur[i]) {
                    matches++; t_cols++; st[1]++;
                    uint32_t a = nodes[idx].n0, b = n0s[i];
                    int32_t oa = nodes[idx].o, ob = os[i];
                    if (a > b) { uint32_t ta = a; a = b; b = ta; int32_t to = oa; oa = ob; ob = to; }
                    if (t < st[3] || (t == st[3] && a < (uint32_t)st[4])) {
                        st[3] = t; st[4] = a; st[5] = b; st[6] = (int64_t)(uint64_t)cur[i];
                    }
                    int32_t d = oa - ob;
                    if (d == 0) {
                        st[7]++;
                        if (t < st[13]) { st[13] = t; st[14] = a; st[15] = b; st[16] = oa; st[17] = (int64_t)(uint64_t)cur[i]; }
                    } else if (d == 1) {
                        st[8]++;
                        if (b != 3u * a + 2u) {
                            st[9]++;
                            if (t < st[18]) { st[18] = t; st[19] = a; st[20] = b; st[21] = (int64_t)(uint64_t)cur[i]; }
                        }
                    } else if (d == 2) {
                        st[10]++;
                        if (b != 9u * a + 8u) st[11]++;
                        if (t < st[22]) { st[22] = t; st[23] = a; st[24] = b; st[25] = (int64_t)(uint64_t)cur[i]; }
                    } else {
                        st[12]++;
                    }
                    uint64_t key = ((uint64_t)a << 21) | (uint64_t)b;
                    uint32_t ph = (uint32_t)(((key * 0x9e3779b97f4a7c15ULL) >> 44) & pm);
                    while (pair_ht[ph] != 0 && pair_ht[ph] != key) ph = (ph + 1u) & pm;
                    if (pair_ht[ph] == 0) { pair_ht[ph] = key; st[0]++; }
                }
            }
            if (matches >= 2) st[2]++;
            nodes[i] = (Node1M){cur[i], n0s[i], os[i], head[h]};
            head[h] = i;
        }
        if (t_cols == 0 && st[3] == 999999) st[26] = t;
    }
    free(n0s); free(cur); free(os); free(head); free(nodes); free(pair_ht);
    return 0;
}

typedef struct { uint32_t r0; int32_t o0; uint64_t pow3o; uint64_t c0; } S0Rec;

#define NSHARD 256
typedef struct {
    int32_t K, K0, n0_cnt;
    uint32_t q_lo, q_hi;
    uint64_t off, off_hi;
    const S0Rec *s0;
    int32_t scnt[NSHARD], scap[NSHARD];
    uint64_t *sbuf[NSHARD];
} BuildArg;

static void *build_worker(void *arg) {
    BuildArg *a = (BuildArg *)arg;
    int32_t K = a->K, K0 = a->K0, n0_cnt = a->n0_cnt;
    uint64_t off = a->off, off_hi = a->off_hi;
    const S0Rec *s0 = a->s0;
    int32_t est = (int32_t)(((double)(a->q_hi - a->q_lo) * n0_cnt) / NSHARD * 0.30) + 4096;
    if (K >= 34 && est < 45000) est = 45000;
    for (int s = 0; s < NSHARD; s++) {
        a->scap[s] = est; a->scnt[s] = 0;
        a->sbuf[s] = (uint64_t *)malloc((size_t)est * sizeof(uint64_t));
    }
    for (uint32_t q = a->q_lo; q < a->q_hi; q++) {
        uint64_t base = (uint64_t)q << K0;
        uint64_t m = off_hi + (uint64_t)q;
        for (int32_t ii = 0; ii < n0_cnt; ii++) {
            uint64_t n0 = off + (base | (uint64_t)s0[ii].r0);
            uint64_t cur = s0[ii].pow3o * m + s0[ii].c0;
            int32_t o = s0[ii].o0, dr = (cur < n0);
            if (!dr) {
                for (int32_t s = K0; s < K; s++) {
                    if (cur & 1ULL) { o++; cur = (3ULL * cur + 1ULL) >> 1; }
                    else cur >>= 1;
                    if (cur < n0) { dr = 1; break; }
                }
            }
            if (!dr) {
                int sh = (int)(mix64(cur) & (NSHARD - 1));
                int32_t c = a->scnt[sh];
                if (c == a->scap[sh]) {
                    a->scap[sh] = (a->scap[sh] * 3) / 2 + 1024;
                    a->sbuf[sh] = (uint64_t *)realloc(a->sbuf[sh], (size_t)a->scap[sh] * sizeof(uint64_t));
                }
                a->sbuf[sh][c] = (cur << 6) | (uint64_t)o;
                a->scnt[sh] = c + 1;
            }
        }
    }
    return NULL;
}

typedef struct {
    int32_t shard, nthreads;
    const BuildArg *bargs;
    int64_t col_cur, col_both;
    uint64_t hit_cur[16];
    int32_t nhit;
} CheckArg;

static void *check_worker(void *arg) {
    CheckArg *c = (CheckArg *)arg;
    int sh = c->shard, nt = c->nthreads;
    int32_t tot = 0;
    for (int t = 0; t < nt; t++) tot += c->bargs[t].scnt[sh];
    if (tot <= 1) { c->col_cur = c->col_both = 0; c->nhit = 0; return NULL; }
    uint32_t hbits = 12;
    while ((1u << hbits) < (uint32_t)tot * 2u) hbits++;
    uint32_t hmask = (1u << hbits) - 1u;
    uint64_t *ht = (uint64_t *)calloc((size_t)(hmask + 1u), sizeof(uint64_t));
    int64_t cc = 0, cb = 0; int32_t nh = 0;
    for (int t = 0; t < nt; t++) {
        const uint64_t *it = c->bargs[t].sbuf[sh];
        int32_t cnt = c->bargs[t].scnt[sh];
        for (int32_t i = 0; i < cnt; i++) {
            uint64_t packed = it[i];
            uint64_t cur = packed >> 6;
            uint32_t h = (uint32_t)((mix64(cur) >> 8) & hmask);
            while (ht[h] != 0) {
                uint64_t prev = ht[h];
                if ((prev >> 6) == cur) {
                    cc++;
                    if (prev == packed) cb++;
                    if (nh < 16) c->hit_cur[nh++] = cur;
                }
                h = (h + 1u) & hmask;
            }
            ht[h] = packed;
        }
    }
    c->col_cur = cc; c->col_both = cb; c->nhit = nh;
    free(ht);
    return NULL;
}

typedef struct {
    int32_t K, K0, n0_cnt, n_tgt;
    uint32_t q_lo, q_hi;
    uint64_t off, off_hi;
    const S0Rec *s0;
    const uint64_t *tgts;
    uint64_t rec_r[64], rec_cur[64];
    int32_t rec_o[64], nrec;
} FindArg;

static void *find_worker(void *arg) {
    FindArg *a = (FindArg *)arg;
    int32_t K = a->K, K0 = a->K0, n0_cnt = a->n0_cnt, nt = a->n_tgt;
    uint64_t off = a->off, off_hi = a->off_hi;
    const S0Rec *s0 = a->s0;
    a->nrec = 0;
    for (uint32_t q = a->q_lo; q < a->q_hi; q++) {
        uint64_t base = (uint64_t)q << K0;
        uint64_t m = off_hi + (uint64_t)q;
        for (int32_t ii = 0; ii < n0_cnt; ii++) {
            uint64_t r = base | (uint64_t)s0[ii].r0;
            uint64_t n0 = off + r;
            uint64_t cur = s0[ii].pow3o * m + s0[ii].c0;
            int32_t o = s0[ii].o0, dr = (cur < n0);
            if (!dr) {
                for (int32_t s = K0; s < K; s++) {
                    if (cur & 1ULL) { o++; cur = (3ULL * cur + 1ULL) >> 1; }
                    else cur >>= 1;
                    if (cur < n0) { dr = 1; break; }
                }
            }
            if (!dr) {
                for (int j = 0; j < nt; j++) {
                    if (cur == a->tgts[j] && a->nrec < 64) {
                        int k = a->nrec++;
                        a->rec_r[k] = r; a->rec_cur[k] = cur; a->rec_o[k] = o;
                    }
                }
            }
        }
    }
    return NULL;
}

int check_inj_mt64_jump(
    int32_t K, int32_t nthreads, uint64_t off,
    int64_t *out_n_sk, int64_t *out_cb, int64_t *out_cc,
    uint64_t *out_r, uint64_t *out_cur, int32_t *out_o, int32_t *out_nrec, int32_t max_rec
) {
    int32_t K0 = (K >= 22) ? 22 : K;
    uint32_t M0 = 1u << K0;
    S0Rec *s0 = (S0Rec *)malloc(262144 * sizeof(S0Rec));
    int32_t n0_cnt = 0;
    uint64_t pow3[25]; pow3[0] = 1;
    for (int i = 1; i <= K0; i++) pow3[i] = pow3[i - 1] * 3ULL;
    for (uint32_t r = 0; r < M0; r++) {
        uint64_t n0 = off + r, cur = n0; int dr = 0;
        for (int s = 0; s < K0; s++) { cur = (cur & 1ULL) ? ((3ULL * cur + 1ULL) >> 1) : (cur >> 1); if (cur < n0) { dr = 1; break; } }
        if (!dr) {
            uint64_t c0 = r; int32_t o0 = 0;
            for (int s = 0; s < K0; s++) {
                if (c0 & 1ULL) { o0++; c0 = (3ULL * c0 + 1ULL) >> 1; }
                else c0 >>= 1;
            }
            s0[n0_cnt++] = (S0Rec){r, o0, pow3[o0], c0};
        }
    }
    uint32_t nq = 1u << (K - K0);
    if (nthreads > (int32_t)nq) nthreads = (int32_t)nq;
    if (nthreads < 1) nthreads = 1;
    BuildArg bargs[16]; pthread_t bth[16];
    uint32_t chunk = (nq + (uint32_t)nthreads - 1u) / (uint32_t)nthreads;
    uint64_t off_hi = off >> K0;
    for (int t = 0; t < nthreads; t++) {
        uint32_t qlo = (uint32_t)t * chunk, qhi = qlo + chunk;
        if (qhi > nq) qhi = nq;
        bargs[t].K = K; bargs[t].K0 = K0; bargs[t].n0_cnt = n0_cnt;
        bargs[t].q_lo = qlo; bargs[t].q_hi = qhi; bargs[t].off = off; bargs[t].off_hi = off_hi; bargs[t].s0 = s0;
        pthread_create(&bth[t], NULL, build_worker, &bargs[t]);
    }
    int64_t tot_sk = 0;
    for (int t = 0; t < nthreads; t++) {
        pthread_join(bth[t], NULL);
        for (int s = 0; s < NSHARD; s++) tot_sk += bargs[t].scnt[s];
    }
    CheckArg cargs[NSHARD]; pthread_t cth[NSHARD];
    int batch = 16;
    for (int b = 0; b < NSHARD; b += batch) {
        int lim = (b + batch <= NSHARD) ? batch : (NSHARD - b);
        for (int k = 0; k < lim; k++) {
            cargs[b + k] = (CheckArg){b + k, nthreads, bargs, 0, 0, {0}, 0};
            pthread_create(&cth[b + k], NULL, check_worker, &cargs[b + k]);
        }
        for (int k = 0; k < lim; k++) pthread_join(cth[b + k], NULL);
    }
    int64_t cc = 0, cb = 0;
    uint64_t tgts[64]; int32_t n_tgt = 0;
    for (int s = 0; s < NSHARD; s++) {
        cc += cargs[s].col_cur; cb += cargs[s].col_both;
        for (int j = 0; j < cargs[s].nhit && n_tgt < 64; j++) tgts[n_tgt++] = cargs[s].hit_cur[j];
    }
    for (int t = 0; t < nthreads; t++) for (int s = 0; s < NSHARD; s++) free(bargs[t].sbuf[s]);

    int32_t nr = 0;
    if (n_tgt > 0 && max_rec > 0) {
        FindArg fargs[16]; pthread_t fth[16];
        for (int t = 0; t < nthreads; t++) {
            uint32_t qlo = (uint32_t)t * chunk, qhi = qlo + chunk;
            if (qhi > nq) qhi = nq;
            fargs[t].K = K; fargs[t].K0 = K0; fargs[t].n0_cnt = n0_cnt; fargs[t].n_tgt = n_tgt;
            fargs[t].q_lo = qlo; fargs[t].q_hi = qhi; fargs[t].off = off; fargs[t].off_hi = off_hi;
            fargs[t].s0 = s0; fargs[t].tgts = tgts;
            pthread_create(&fth[t], NULL, find_worker, &fargs[t]);
        }
        for (int t = 0; t < nthreads; t++) {
            pthread_join(fth[t], NULL);
            for (int j = 0; j < fargs[t].nrec && nr < max_rec; j++) {
                out_r[nr] = fargs[t].rec_r[j];
                out_cur[nr] = fargs[t].rec_cur[j];
                out_o[nr] = fargs[t].rec_o[j];
                nr++;
            }
        }
    }
    free(s0);
    *out_n_sk = tot_sk; *out_cb = cb; *out_cc = cc; *out_nrec = nr;
    return 0;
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
        rem[ev] >>= np.uint64(1)
    still = (rem & np.uint64(1)) == 0
    if np.any(still):
        v[still] = 64
    return v


def build_ax_sieve(a, sgn, max_K_sieve):
    s_dict = {}
    cur_s = np.array([1], dtype=np.uint64)
    au = np.uint64(a)
    for K in range(1, max_K_sieve + 1):
        M = np.uint64(1 << K)
        cands = cur_s if K == 1 else np.concatenate([cur_s, cur_s + (M >> np.uint64(1))])
        N = len(cands)
        c = np.full(N, M, dtype=np.uint64)
        d = cands.copy()
        r = cands.copy()
        keep = np.ones(N, dtype=bool)
        idx = np.arange(N)
        while len(idx) > 0:
            yc = au * c[idx]
            yd = (au * d[idx] + np.uint64(1)) if sgn > 0 else (au * d[idx] - np.uint64(1))
            while True:
                be = ((yc & np.uint64(1)) == 0) & ((yd & np.uint64(1)) == 0)
                if not np.any(be):
                    break
                yc[be] >>= np.uint64(1)
                yd[be] >>= np.uint64(1)
            st = (yc & np.uint64(1)) == 0
            if not np.any(st):
                break
            idx_s = idx[st]
            yc_s, yd_s = yc[st], yd[st]
            c[idx_s], d[idx_s] = yc_s, yd_s
            dr = (yc_s < M) & ((yc_s + yd_s) < (M + r[idx_s]))
            if np.any(dr):
                keep[idx_s[dr]] = False
                idx = idx_s[~dr]
            else:
                idx = idx_s
        cur_s = cands[keep]
        s_dict[K] = cur_s
    return s_dict


def build_ax_tables(a, sgn, B_MAC, max_stp):
    assert (a ** max_stp) * (1 << (B_MAC - max_stp)) < (1 << 64)
    N_MAC = 1 << B_MAC
    tab_s = np.zeros(N_MAC, dtype=np.int32)
    tab_tv = np.zeros(N_MAC, dtype=np.int32)
    tab_coef = np.ones(N_MAC, dtype=np.uint64)
    tab_add = np.zeros(N_MAC, dtype=np.uint64)
    t1_s = np.zeros(N_MAC, dtype=np.int32)
    t1_tv = np.zeros(N_MAC, dtype=np.int32)
    t1_coef = np.ones(N_MAC, dtype=np.uint64)
    t1_add = np.zeros(N_MAC, dtype=np.uint64)
    odds = np.arange(1, N_MAC, 2, dtype=np.uint64)
    xc = odds.copy()
    tv = np.zeros(len(odds), dtype=np.int32)
    best_s = np.zeros(len(odds), dtype=np.int32)
    best_tv = np.zeros(len(odds), dtype=np.int32)
    best_xc = np.zeros(len(odds), dtype=np.uint64)
    alive = np.ones(len(odds), dtype=bool)
    au = np.uint64(a)
    for stp in range(1, max_stp + 1):
        idx_al = np.nonzero(alive)[0]
        if len(idx_al) == 0:
            break
        y = (au * xc[idx_al] + np.uint64(1)) if sgn > 0 else (au * xc[idx_al] - np.uint64(1))
        v = ctz64_vec(y)
        ntv = tv[idx_al] + v
        ok = ntv < B_MAC
        if not np.all(ok):
            alive[idx_al[~ok]] = False
        idx_ok = idx_al[ok]
        if len(idx_ok) == 0:
            break
        nx = y[ok] >> v[ok].astype(np.uint64)
        xc[idx_ok] = nx
        tv[idx_ok] = ntv[ok]
        best_s[idx_ok] = stp
        best_tv[idx_ok] = ntv[ok]
        best_xc[idx_ok] = nx
        if stp == 1:
            r_ok = odds[idx_ok]
            t1_s[r_ok] = 1
            t1_tv[r_ok] = ntv[ok]
            t1_coef[r_ok] = np.uint64(a) << (B_MAC - ntv[ok]).astype(np.uint64)
            t1_add[r_ok] = nx
    done_m = best_s > 0
    r_dm = odds[done_m]
    p_a = np.array([a ** int(s) for s in range(max_stp + 1)], dtype=np.uint64)
    tab_s[r_dm] = best_s[done_m]
    tab_tv[r_dm] = best_tv[done_m]
    tab_coef[r_dm] = p_a[best_s[done_m]] << (B_MAC - best_tv[done_m]).astype(np.uint64)
    tab_add[r_dm] = best_xc[done_m]
    return B_MAC, N_MAC - 1, tab_s, tab_tv, tab_coef, tab_add, t1_s, t1_tv, t1_coef, t1_add, max_stp


def tc_steps(n, K):
    v = n
    o = 0
    for s in range(1, K + 1):
        if v & 1:
            o += 1
            v = (3 * v + 1) // 2
        else:
            v //= 2
        if v < n:
            return False, s, v, o
    return True, K, v, o


with tempfile.TemporaryDirectory() as td:
    cp = os.path.join(td, "gk.c")
    sp = os.path.join(td, "gk.so")
    with open(cp, "w") as f:
        f.write(C_GK_SRC)
    subprocess.run(["clang", "-O3", "-march=native", "-shared", "-fPIC", "-lpthread", "-o", sp, cp], check=True)
    lib = ctypes.CDLL(sp)
    lib.hunt_1m_c.argtypes = [ctypes.c_uint32, ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p]
    lib.check_inj_mt64_jump.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32,
    ]
    lib.dr_scan_c.argtypes = [
        ctypes.c_uint64, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_int32, ctypes.c_int32,
    ] + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [GK1] COLLISION HUNT ACROSS [1..1,000,000] x t=1..100 & GLOBAL S_33->S_34
    # =========================================================================
    print("\n[GK1] COLLISION HUNT ON [1..1,000,000] x t = 1..100 & GLOBAL S_K PHASE TRANSITION K = 33 -> 34")
    st = np.zeros(27, dtype=np.int64)
    alive_m = np.zeros(5, dtype=np.int32)
    lib.hunt_1m_c(1000000, 100, st.ctypes.data, alive_m.ctypes.data)

    assert tuple(alive_m) == (500000, 125001, 125001, 2129, 190)
    assert st[26] == 5 and st[3] == 6 and st[4] == 47 and st[5] == 143 and st[6] == 182
    assert st[0] == 10463 and st[1] == 67173 and st[2] == 45
    assert st[7] == 11 and st[8] == 67113 and st[9] == 1 and st[10] == 49 and st[11] == 4 and st[12] == 0
    assert (st[13], st[14], st[15], st[16], st[17]) == (56, 311291, 311295, 36, 648425)
    assert (st[18], st[19], st[20], st[21]) == (39, 325883, 977659, 1506782)
    assert (st[22], st[23], st[24], st[25]) == (18, 42623, 383615, 777701)

    # Verify (47, 143) at t=6, (325883, 977659) at t=39, and (311291, 311295) at t=56..66 & off=2^68!
    ok47, _, v47, o47 = tc_steps(47, 6)
    ok143, _, v143, o143 = tc_steps(143, 6)
    assert ok47 and ok143 and v47 == v143 == 182 and o47 == 5 and o143 == 4
    assert tc_steps(47, 53)[0] and tc_steps(47, 54)[:3] == (False, 54, 46)
    assert not tc_steps(143, 7)[0]  # tau(47) == 54, tau(143) == 7 > 6!
    ok311a, _, v311a, o311a = tc_steps(311291, 56)
    ok311b, _, v311b, o311b = tc_steps(311295, 56)
    assert ok311a and ok311b and v311a == v311b == 648425 and o311a == o311b == 36
    # Asymptotic S_56 & S_66 check at off=2^68 (drops at t=67)!
    off68 = 1 << 68
    assert tc_steps(off68 + 311291, 66)[2] == tc_steps(off68 + 311295, 66)[2]
    assert tc_steps(off68 + 311291, 67) == (False, 67, (tc_steps(off68 + 311291, 66)[2]) // 2, 42)
    assert tc_steps(off68 + 311295, 67)[0] is False

    print("  * Finite [1..1,000,000] x t=1..100: 0 collisions for t=1..5; FIRST COLLISION at t=6: (a=47, b=143=3a+2, val=182, tau=54,7)")
    print(f"    - Survivors alive at t=(1,5,6,56,100): {tuple(int(x) for x in alive_m)}; totals: {st[0]:,d} distinct pairs / {st[1]:,d} step-instances ({st[2]} triples)")
    print(f"    - By delta_o: delta_o=1: {st[8]:,d} ({st[8]-st[9]:,d} b=3a+2 + 1 b=3a+10 at t=39: (325,883, 977,659)); delta_o=2: {st[10]} ({st[10]-st[11]} 9a+8 starting t=18: (42,623, 383,615) + {st[11]} 9a+16)")
    print("    - UNIQUE delta_o=0 (S_K-type) in [1..1M]: (311,291, 311,295=a+4) [11 inst t=56..66], first at t=56 (o=36, val=648,425); exact S_56 & S_66 at off=2^68!")

    # [GK1b] Global S_33 -> S_34 transition!
    out_r = np.zeros(64, dtype=np.uint64)
    out_c = np.zeros(64, dtype=np.uint64)
    out_o = np.zeros(64, dtype=np.int32)
    ns, cb, cc, nr = ctypes.c_int64(), ctypes.c_int64(), ctypes.c_int64(), ctypes.c_int32()

    lib.check_inj_mt64_jump(33, 16, 1 << 35, ctypes.byref(ns), ctypes.byref(cb), ctypes.byref(cc), None, None, None, ctypes.byref(nr), 0)
    assert ns.value == 82694966 and cb.value == 0 and cc.value == 0
    ns33 = ns.value

    lib.check_inj_mt64_jump(34, 16, 1 << 36, ctypes.byref(ns), ctypes.byref(cb), ctypes.byref(cc), out_r.ctypes.data, out_c.ctypes.data, out_o.ctypes.data, ctypes.byref(nr), 64)
    assert ns.value == 151917636 and cb.value == 5 and cc.value == 5 and nr.value == 10
    by_cur = {}
    for idx in range(nr.value):
        by_cur.setdefault(int(out_c[idx]), []).append((int(out_r[idx]), int(out_o[idx])))
    s34_pairs = []
    off36 = 1 << 36
    for cur_v, items in sorted(by_cur.items()):
        assert len(items) == 2
        items.sort()
        (r1, o1), (r2, o2) = items
        assert r2 == r1 + 4 and o1 == o2 == 22 and r1 % 64 == 59
        ok1, _, v1, oo1 = tc_steps(off36 + r1, 34)
        ok2, _, v2, oo2 = tc_steps(off36 + r2, 34)
        assert ok1 and ok2 and v1 == v2 == cur_v and oo1 == oo2 == 22
        assert tc_steps((1 << 50) + r1, 34)[2] == tc_steps((1 << 50) + r2, 34)[2]
        s34_pairs.append((r1, r2, cur_v))
    s34_pairs.sort()
    assert [p[0] for p in s34_pairs] == [5348744187, 7435082747, 11843133435, 15231450875, 15257926651]
    print(f"  * Global S_K K=33->34 Transition: K=33 |S_33|={ns33:,d} col_both=0 col_cur=0 -> FIRST UNLOCK AT K_min=34!")
    print(f"    - K=34 (|S_34|={ns.value:,d}): col_both=5, col_cur=5, ALL 5/5 d=+4, o=22, r1===59 (mod 64): {[p[0] for p in s34_pairs]}")

    # =========================================================================
    # [GK2] ROUTE-C [42,003..46,001] -> 138,000 TOTAL CASES!
    # =========================================================================
    print("\n[GK2] ROUTE-C [42,003..46,001] (B=16/E=88, 2,000 MODULI = 12,000 CASES -> [3..46,001] = 138,000 CASES!)")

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

    def solve_cands(cands_gap, k0, alp_f, Ba, Ea, SCALE):
        ks_by_m = {}
        chains_by_m = {}
        c4 = 4.0 / log2_f
        for m in (3, 2, 1):
            Dnum = math.ceil(sum(alp_f ** j for j in range(m)) * 100.0)
            assert Dnum * (15000 * (Ba ** 2) * ((Ea + 1) ** 4) + 4) * 1000 < (1 << Ea) * 69314
            brs = []
            for en, pL, qL, pR, qR, gL, gR, rL, rR in cands_gap:
                if en * 400 < Dnum:
                    continue
                mrL = m * rL
                mrR = m * rR
                e1 = 4 * max(0 if mrL <= 1.0 else (int(mrL).bit_length() + 1), int(mrR + 1.0).bit_length() + 1)
                hi = min(en, (e1 * Dnum) // 400 + 4)
                eL_hi = math.ceil(c4 * math.log(mrL / hi) + 1e-12) if mrL > hi else 0
                eR_hi = math.ceil(c4 * math.log(1.0 + mrR / hi) + 1e-12)
                if max(eL_hi, eR_hi) * Dnum > 400 * hi:
                    continue
                lo = max(1, (max(eL_hi, eR_hi) * Dnum + 399) // 400)
                hi_b = hi
                if lo < hi_b:
                    eL_lo = math.ceil(c4 * math.log(mrL / lo) + 1e-12) if mrL > lo else 0
                    eR_lo = math.ceil(c4 * math.log(1.0 + mrR / lo) + 1e-12)
                    if max(eL_lo, eR_lo) * Dnum <= 400 * lo:
                        hi_b = lo
                while lo < hi_b:
                    mid = (lo + hi_b) >> 1
                    eL = math.ceil(c4 * math.log(mrL / mid) + 1e-12) if mrL > mid else 0
                    eR = math.ceil(c4 * math.log(1.0 + mrR / mid) + 1e-12)
                    if max(eL, eR) * Dnum <= 400 * mid:
                        hi_b = mid
                    else:
                        lo = mid + 1
                brs.append((lo, en, pL, qL, pR, qR, gL, gR))
            brs.sort(key=lambda b: (b[0], -b[1]))
            cur_end, best_st = -1, None
            for b in brs:
                if b[0] > cur_end + 1:
                    best_st, cur_end = b[0], b[1]
                elif b[1] > cur_end:
                    cur_end = b[1]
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
            nch = qm = 0
            while cur <= k0:
                bb = max((b for b in brs if b[0] <= cur <= b[1]), key=lambda b: b[1])
                lo_b, en_b, pL, qL, pR, qR, gL_S, gR_S = bb
                nL = m * qL * SCALE
                dL = lo_b * gL_S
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

    def run_route_c_fast(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE, L2_S, U2_S, pad_a):
        La = int(loga_d * SCALE) - pad_a
        Ua = int(loga_d * SCALE) + pad_a
        conv_gap = []
        max_en = 0
        for n in range(1, len(p_cf) - 1):
            pL, qL, pR, qR = (p_cf[n - 1], q_cf[n - 1], p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], p_cf[n - 1], q_cf[n - 1])
            gL = qL * La - pL * U2_S
            gR = pR * L2_S - qR * Ua
            if gL > 0 and gR > 0:
                en = qL + qR - 1
                if en > max_en:
                    max_en = en
                conv_gap.append((en, pL, qL, pR, qR, gL, gR, (qL * SCALE) / gL, (qR * SCALE) / gR))
            if q_cf[n] > 10 * k0:
                break
        if max_en >= k0:
            res = solve_cands(conv_gap, k0, alp_f, Ba, Ea, SCALE)
            if res[0]:
                return res
        cands_gap = list(conv_gap)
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
                    ps = p_cf[n - 1] + c * p_cf[n]
                    qs = q_cf[n - 1] + c * q_cf[n]
                    pL, qL, pR, qR = (ps, qs, p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], ps, qs)
                    gL = qL * La - pL * U2_S
                    gR = pR * L2_S - qR * Ua
                    if gL > 0 and gR > 0:
                        en = qL + qR - 1
                        if en > max_en:
                            max_en = en
                        cands_gap.append((en, pL, qL, pR, qR, gL, gR, (qL * SCALE) / gL, (qR * SCALE) / gR))
            if q_cf[n] > 10 * k0:
                break
        if max_en < k0:
            return False, {}, 0, 0, 0
        return solve_cands(cands_gap, k0, alp_f, Ba, Ea, SCALE)

    MAX_A = 46002
    spf = list(range(MAX_A))
    for i in range(2, int(MAX_A ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, MAX_A, i):
                if spf[j] == j:
                    spf[j] = i

    over_s55, over_s60, ones, non1, top_q = [], [], [], [], []
    new_p = comp_max_pf = max_Ksm = max_br = max_e = max_st = 0
    max_T = (0, "")
    max_ai = (0, 0)

    for a in range(42003, 46002, 2):
        Ba = a.bit_length()
        Ea = 40 + 3 * Ba
        k0 = (1 << Ea) - 1
        assert Ba == 16 and Ea == 88
        if spf[a] == a:
            new_p += 1
        else:
            rem = a
            mp = 0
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
        ok55, ks_by_m, le, lbr, lqm = run_route_c_fast(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE55, L2_55, U2_55, 200)
        if not ok55:
            over_s55.append(a)
            ok60, ks_by_m, le, lbr, lqm = run_route_c_fast(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE60, L2_60, U2_60, 200)
            if not ok60:
                over_s60.append(a)
        max_e = max(max_e, le)
        max_br = max(max_br, lbr)
        max_Ksm = max(max_Ksm, max(ks_by_m.values()))
        if lqm > 10 ** 29:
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
    assert len(over_s55) == 1886 and over_s60 == [] and ones == [] and non1 == []
    print("  * Route-C [42,003..46,001] (B=16/E=88, 2,000 mod = 12,000 cases -> [3..46,001] = 138,000 CASES!): 0/12,000 cycles (EMPTY!), 0 {1} hits")
    print("    - E=88 SCALE60 closure: 114/2,000 <= SCALE55; 1,886/2,000 (94.30%) > SCALE55 ALL closed 0/2,000 > SCALE60!")
    print(
        f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {2000-new_p} comp (max_pf={comp_max_pf}); "
        f"max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
    )
    print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:6]]}")

    # =========================================================================
    # [GK3] m = 58 [23..31] CLOSURE, m = 59 [5..21], & DR [261..269], [231..239], [141..149]
    # =========================================================================
    print("\n[GK3] UNBOUNDED m = 58 [23..31] CLOSURE, m = 59 [5..21], & EXACT DR [261..269](<=250), [231..239](<=500), [141..149](<=800)")

    def bmin_exact(a, m_target, k, is_p):
        p2 = 1 << k
        r = (Decimal(k) * ln2 / Decimal(m_target)).exp()
        b = max(1, int(Decimal(1) / ((r - Decimal(a)) if is_p else (Decimal(a) - r))) - 1)
        if is_p:
            while (a * b + 1) ** m_target >= p2 * (b ** m_target):
                b += 1
        else:
            while (a * b - 1) ** m_target <= p2 * (b ** m_target):
                b += 1
        return b

    def unbounded_m_sweep(a_list, m_target):
        prim, sub, fixed1 = [], [], []
        max_b = (0, "")
        bgt1 = 0
        for a in a_list:
            pa = a ** m_target
            k0 = pa.bit_length()
            for is_p, k in ((True, k0), (False, k0 - 1)):
                sgn = 1 if is_p else -1
                b = bmin_exact(a, m_target, k, is_p)
                lbl = f"{a}x+1" if is_p else f"{a}x-1"
                if b > max_b[0]:
                    max_b = (b, f"{lbl} (K={k})")
                if b > 1:
                    bgt1 += 1
                for x0 in range(1, b, 2):
                    cur, seen, tv, ok = x0, [], 0, True
                    for _ in range(m_target):
                        seen.append(cur)
                        y = a * cur + sgn
                        if y <= 0:
                            ok = False
                            break
                        v = (y & -y).bit_length() - 1
                        tv += v
                        cur = y >> v
                    if ok and cur == x0 and tv == k and x0 == min(seen):
                        us = len(set(seen))
                        if us == 1:
                            fixed1.append(lbl)
                        elif us == m_target:
                            prim.append((lbl, tuple(seen)))
                        else:
                            sub.append((lbl, us, tuple(seen[:us])))
        return max_b, bgt1, prim, sub, fixed1

    mb58, bg58, p58, s58, f58 = unbounded_m_sweep(range(23, 32, 2), 58)
    mb59, bg59, p59, s59, f59 = unbounded_m_sweep(range(5, 22, 2), 59)
    assert p58 == [] and s58 == [] and f58 == [] and p59 == [] and s59 == [] and f59 == []
    print(f"  * m=58 [23..31] (5 moduli -> [5..31] closure!): max_B_min={mb58}, B>1={bg58}, 0 primitive 58-cycles (sub=[], 0 {{1}})")
    print(f"  * m=59 [5..21]  (9 moduli = 18 signs):       max_B_min={mb59}, B>1={bg59}, 0 primitive 59-cycles (sub=[], 0 {{1}})")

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

    for grp, klim, bm, ms, ks in (
        ((261, 263, 265, 267, 269), 250, 12, 4, 12),
        ((231, 233, 235, 237, 239), 500, 13, 4, 15),
        ((141, 143, 145, 147, 149), 800, 14, 5, 15),
    ):
        for a_val in grp:
            dr = check_dr_c(a_val, klim, bm, ms, ks)
            lp, lm = f"{a_val}x+1", f"{a_val}x-1"
            assert dr[lp][3] == [] and dr[lm][3] == []
            print(
                f"  * DR ({a_val}x+-1 <={klim}): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; "
                f"{lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY"
            )


# =============================================================================
# [GK4] COMPLETE m = 69, 70, 71, 72 [3..1,001] (CLOSING 1 <= m <= 72 ON [3..1,001]!)
# =============================================================================
print("\n[GK4] COMPLETE m = 69, 70, 71, 72 [3..1,001] (1,000 SIGNS EACH -> CLOSING 1 <= m <= 72 ON [3..1,001]!)")


def census_m(m_val, max_a):
    prim, sub, fixed1 = [], [], []
    bgt1 = 0
    max_b = (0, "")
    for a in range(3, max_a + 1, 2):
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
            for x0 in range(1, b, 2):
                cur, seen, tv, ok = x0, [], 0, True
                for _ in range(m_val):
                    seen.append(cur)
                    y = a * cur + sgn
                    if y <= 0:
                        ok = False
                        break
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if ok and cur == x0 and tv == k and x0 == min(seen):
                    us = len(set(seen))
                    if us == 1:
                        fixed1.append(lbl)
                    elif us == m_val:
                        prim.append((lbl, k, tuple(seen)))
                    else:
                        sub.append((lbl, k, us, tuple(seen[:us])))
    x1 = []
    for a in range(3, max_a + 1, 2):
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


mb69, bg69, p69, s69, f69, x69 = census_m(69, 1001)
mb70, bg70, p70, s70, f70, x70 = census_m(70, 1001)
mb71, bg71, p71, s71, f71, x71 = census_m(71, 1001)
mb72, bg72, p72, s72, f72, x72 = census_m(72, 1001)

assert p69 == [] and len(s69) == 2 and f69 == 6 and x69 == []
assert p70 == [] and len(s70) == 3 and f70 == 6 and x70 == [("5x+1", 175, 2)]
assert p71 == [] and s71 == [] and f71 == 6 and x71 == []
assert p72 == [] and len(s72) == 4 and f72 == 6 and x72 == [("5x+1", 180, 2)]

print(f"  * m=69 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb69}, B>1={bg69}/1,000, 0 prim 69-cycles (sub=2: 2x 5x+1 3-cyc, fixed1_k0={f69}, x0=1=[])")
print(f"  * m=70 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb70}, B>1={bg70}/1,000, 0 prim 70-cycles (sub=3: 3x-1 7-cyc + 2x 181x+1 2-cyc, fixed1_k0={f70}, x0=1=('5x+1',175,2))")
print(f"  * m=71 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb71}, B>1={bg71}/1,000, 0 prim 71-cycles (sub=[], fixed1_k0={f71}, x0=1=[])")
print(f"  * m=72 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb72}, B>1={bg72}/1,000, 0 prim 72-cycles (sub=4: 2x 5x+1 3-cyc + 2x 181x+1 2-cyc, fixed1_k0={f72}, x0=1=('5x+1',180,2))")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT GK ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
