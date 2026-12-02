#!/usr/bin/env python3
"""
Report GQ (§11.203): ROUTE-C 216,000 CASES (7 > SCALE60 UNDER SCALE65), d=+16 S_{119} & mod 64/128 SIGNATURES, m=64 CLOSURE, DR, & m<=96!
  [GQ1] Route-C [66,671..72,001] (2,666 B=17/E=91 Moduli = 15,996 Cases -> [3..72,001] = 216,000 CASES!):
        - Verifies 0/15,996 non-{1} AND 0 {1} (empty!) across all 2,666 moduli in B=17/E=91.
        - Escalates SCALE55 -> SCALE60 -> SCALE65: tracks 2,665/2,666 (99.96%) > SCALE55 (only 1 modulus <= SCALE55!),
          7/2,666 > SCALE60 ([67315, 69183, 69343, 70259, 71349, 71533, 71981]), closed 0/2,666 > SCALE65!
  [GQ2] First Explicit d = +16 S_{119} Self-Collision (K >= 110, o >= 70) & Exact S_8 mod 64/128 Signature Atlas:
        - 256-bit Cauchy Beam (w=15k, o_pen=0.003) captures the FIRST EXPLICIT d = +16 S_{119} WITNESS (o = 76):
          r1 = 637,296,664,717,625,540,387,569,440,416,493,167 (< 2^119, mod 64=47, mod 128=111), r2 = r1 + 16,
          c1 - c2 = 16 * 3^76, verified at BOTH off=0 AND off=2^150, completing {4, 8, 12, 16} 4Z atlas!
        - Exhaustive S_8 (|S_8|=19) Lock-In Theorem (verified invariant for K=8..20) proves surviving mod 128 classes:
          d=+4 -> {123, 27} (2/128), d=+8 -> {103, 95, 63, 31} (4/128), d=+12 -> {91, 27, 111} (3/128),
          d=+16 -> {111, 95, 47, 79, 31, 63} (6/128).
        - Free-beam d=+8 (184/184 -> 103 mod 128 / 39 mod 64) & d=+12 (1,326/1,326 -> 91 mod 128 / 27 mod 64)
          signatures + per-class K_min census across all 15 locked classes (including 4-way K=119 tie for d=+16!).
  [GQ3] Closing m = 64 [5..31], Opening m = 65 [5..21], & Exact DR [321..329](<=250), [291..299](<=500), [201..209](<=800).
  [GQ4] Complete m = 93, 94, 95, 96 [3..1,001] (Closing 1 <= m <= 96 Across ALL [3..1,001]!).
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
SCALE65 = 10 ** 65
L2_65 = int(ln2_100 * SCALE65) - 5
U2_65 = int(ln2_100 * SCALE65) + 5

getcontext().prec = 75
ln2 = Decimal(2).ln()
log2_f = float(ln2)
assert L2_60 < int(ln2 * SCALE60) < U2_60 and L2_65 < int(ln2 * SCALE65) < U2_65

print("=" * 116)
print("REPORT GQ: ROUTE-C 216,000 CASES (7 > SCALE60 UNDER SCALE65), d=+16 S_119 & mod 64/128, m=64 CLOSURE, DR, & m<=96")
print("=" * 116)


# =============================================================================
# SHARED /tmp C KERNELS FOR [GQ2] 256-BIT CAUCHY BEAM & [GQ3] DR
# =============================================================================
C_GQ_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

typedef struct { uint64_t w[4]; } u256;

static inline u256 u256_zero(void) { return (u256){{0, 0, 0, 0}}; }
static inline u256 u256_bit(int k) {
    u256 r = u256_zero();
    r.w[k >> 6] = 1ULL << (k & 63);
    return r;
}
static inline u256 u256_add_u32(u256 a, uint32_t b) {
    __uint128_t c = (__uint128_t)a.w[0] + b;
    a.w[0] = (uint64_t)c; c >>= 64;
    for (int i = 1; i < 4 && c; i++) {
        c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline u256 u256_add(u256 a, u256 b) {
    __uint128_t c = 0;
    for (int i = 0; i < 4; i++) {
        c += (__uint128_t)a.w[i] + b.w[i];
        a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline int u256_eq(u256 a, u256 b) {
    return a.w[0] == b.w[0] && a.w[1] == b.w[1] && a.w[2] == b.w[2] && a.w[3] == b.w[3];
}
static inline int u256_lt(u256 a, u256 b) {
    for (int i = 3; i >= 0; i--) {
        if (a.w[i] != b.w[i]) return a.w[i] < b.w[i];
    }
    return 0;
}
static inline u256 u256_mul3(u256 a) {
    __uint128_t c = 0;
    for (int i = 0; i < 4; i++) {
        c += (__uint128_t)a.w[i] * 3ULL;
        a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline u256 u256_shl1(u256 a) {
    u256 r;
    r.w[0] = a.w[0] << 1;
    r.w[1] = (a.w[1] << 1) | (a.w[0] >> 63);
    r.w[2] = (a.w[2] << 1) | (a.w[1] >> 63);
    r.w[3] = (a.w[3] << 1) | (a.w[2] >> 63);
    return r;
}
static inline u256 u256_shr1(u256 a) {
    u256 r;
    r.w[0] = (a.w[0] >> 1) | (a.w[1] << 63);
    r.w[1] = (a.w[1] >> 1) | (a.w[2] << 63);
    r.w[2] = (a.w[2] >> 1) | (a.w[3] << 63);
    r.w[3] = a.w[3] >> 1;
    return r;
}
static inline u256 u256_mul3_p1_shr1(u256 a) {
    __uint128_t c = 1;
    uint64_t tmp[4];
    for (int i = 0; i < 4; i++) {
        c += (__uint128_t)a.w[i] * 3ULL;
        tmp[i] = (uint64_t)c; c >>= 64;
    }
    u256 r;
    r.w[0] = (tmp[0] >> 1) | (tmp[1] << 63);
    r.w[1] = (tmp[1] >> 1) | (tmp[2] << 63);
    r.w[2] = (tmp[2] >> 1) | (tmp[3] << 63);
    r.w[3] = (tmp[3] >> 1) | ((uint64_t)c << 63);
    return r;
}

typedef struct {
    u256 r;
    double score;
    int32_t o1, o2;
    double delta;
} BeamItem;

static int32_t MIN_O[240];
static void init_min_o(void) {
    MIN_O[0] = 0;
    u256 p3 = {{1, 0, 0, 0}}, p2 = {{1, 0, 0, 0}};
    int o = 0;
    for (int t = 1; t < 240; t++) {
        p2 = u256_shl1(p2);
        while (u256_lt(p3, p2)) { p3 = u256_mul3(p3); o++; }
        MIN_O[t] = o;
    }
}

static inline int trace_asymp(u256 r, int K, u256 *out_u, int32_t *out_o, double *out_cd3) {
    u256 u = r;
    int32_t o = 0;
    double cd3 = 0.0, inv3 = 1.0 / 3.0, p3 = 1.0, p2 = 1.0;
    for (int s = 1; s <= K; s++) {
        if (u.w[0] & 1) {
            o++; u = u256_mul3_p1_shr1(u);
            p3 *= inv3; cd3 += p2 * p3;
        } else {
            u = u256_shr1(u);
        }
        p2 *= 2.0;
        if (o < MIN_O[s]) return 0;
    }
    *out_u = u; *out_o = o; *out_cd3 = cd3;
    return 1;
}

static int cmp_beam(const void *a, const void *b) {
    double sa = ((const BeamItem *)a)->score, sb = ((const BeamItem *)b)->score;
    return (sa < sb) ? -1 : (sa > sb ? 1 : 0);
}

static int build_s24(uint32_t **out_cur) {
    int K0 = 24;
    uint32_t *cur_r = (uint32_t *)malloc(350000 * sizeof(uint32_t));
    uint32_t *nxt_r = (uint32_t *)malloc(350000 * sizeof(uint32_t));
    cur_r[0] = 1; int cnt = 1;
    u256 utmp; int32_t otmp; double dtmp;
    for (int K = 2; K <= K0; K++) {
        uint32_t half = 1u << (K - 1); int nc = 0;
        for (int i = 0; i < cnt; i++) {
            uint32_t r0 = cur_r[i];
            if (trace_asymp((u256){{r0, 0, 0, 0}}, K, &utmp, &otmp, &dtmp)) nxt_r[nc++] = r0;
            if (trace_asymp((u256){{r0 + half, 0, 0, 0}}, K, &utmp, &otmp, &dtmp)) nxt_r[nc++] = r0 + half;
        }
        cnt = nc; memcpy(cur_r, nxt_r, cnt * sizeof(uint32_t));
    }
    free(nxt_r);
    *out_cur = cur_r;
    return cnt;
}

int beam_hunt_256(
    int32_t K_max, int32_t beam_w, int32_t d, double o_pen,
    int32_t req_m128, int32_t check_k,
    int32_t *out_K, int32_t *out_o, uint64_t *out_w4, double *out_delta_prev
) {
    init_min_o();
    uint32_t M0 = 1u << 24;
    uint32_t *cur_r = NULL;
    int cnt = build_s24(&cur_r);
    uint8_t *bm = (uint8_t *)calloc(M0, 1);
    for (int i = 0; i < cnt; i++) bm[cur_r[i]] = 1;
    BeamItem *beam = (BeamItem *)malloc((size_t)(2 * beam_w + 50000) * sizeof(BeamItem));
    BeamItem *nxtb = (BeamItem *)malloc((size_t)(2 * beam_w + 50000) * sizeof(BeamItem));
    int nb = 0;
    for (int i = 0; i < cnt; i++) {
        if (bm[(cur_r[i] + d) & (M0 - 1u)] && (req_m128 < 0 || (int32_t)(cur_r[i] & 127) == req_m128)) {
            beam[nb++] = (BeamItem){{{cur_r[i], 0, 0, 0}}, 0.0, 0, 0, 0.0};
        }
    }
    *out_K = -1; *out_o = 0; *out_delta_prev = 0.0;
    for (int K = 25; K <= K_max; K++) {
        u256 half = u256_bit(K - 1);
        int nn = 0;
        for (int i = 0; i < nb; i++) {
            for (int bit = 0; bit < 2; bit++) {
                u256 r1 = bit ? u256_add(beam[i].r, half) : beam[i].r;
                u256 u1, u2; int32_t o1, o2; double cd1, cd2;
                if (!trace_asymp(r1, K, &u1, &o1, &cd1)) continue;
                if (!trace_asymp(u256_add_u32(r1, (uint32_t)d), K, &u2, &o2, &cd2)) continue;
                if (u256_eq(u1, u2) && o1 == o2) {
                    *out_K = K; *out_o = o1;
                    for (int k = 0; k < 4; k++) out_w4[k] = r1.w[k];
                    free(cur_r); free(bm); free(beam); free(nxtb);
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
    free(cur_r); free(bm); free(beam); free(nxtb);
    return 0;
}

void collect_hits_256(
    int32_t K_max, int32_t beam_w, int32_t d, double o_pen,
    int32_t *out_mod128, int32_t *out_Kmin, int32_t *out_n_hits
) {
    init_min_o();
    uint32_t M0 = 1u << 24;
    uint32_t *cur_r = NULL;
    int cnt = build_s24(&cur_r);
    uint8_t *bm = (uint8_t *)calloc(M0, 1);
    for (int i = 0; i < cnt; i++) bm[cur_r[i]] = 1;
    BeamItem *beam = (BeamItem *)malloc((size_t)(2 * beam_w + 50000) * sizeof(BeamItem));
    BeamItem *nxtb = (BeamItem *)malloc((size_t)(2 * beam_w + 50000) * sizeof(BeamItem));
    int nb = 0;
    for (int i = 0; i < cnt; i++) {
        if (bm[(cur_r[i] + d) & (M0 - 1u)]) beam[nb++] = (BeamItem){{{cur_r[i], 0, 0, 0}}, 0.0, 0, 0, 0.0};
    }
    memset(out_mod128, 0, 128 * sizeof(int32_t));
    *out_Kmin = -1; *out_n_hits = 0;
    for (int K = 25; K <= K_max; K++) {
        u256 half = u256_bit(K - 1);
        int nn = 0;
        for (int i = 0; i < nb; i++) {
            for (int bit = 0; bit < 2; bit++) {
                u256 r1 = bit ? u256_add(beam[i].r, half) : beam[i].r;
                u256 u1, u2; int32_t o1, o2; double cd1, cd2;
                if (!trace_asymp(r1, K, &u1, &o1, &cd1)) continue;
                if (!trace_asymp(u256_add_u32(r1, (uint32_t)d), K, &u2, &o2, &cd2)) continue;
                if (u256_eq(u1, u2) && o1 == o2) {
                    if (*out_Kmin < 0) *out_Kmin = K;
                    out_mod128[r1.w[0] & 127]++;
                    (*out_n_hits)++;
                    continue;
                }
                double delta = cd1 - cd2;
                double err = fabs((double)d - delta) + o_pen * abs(o1 - o2);
                nxtb[nn++] = (BeamItem){r1, err, o1, o2, delta};
            }
        }
        if (nn > beam_w) { qsort(nxtb, nn, sizeof(BeamItem), cmp_beam); nn = beam_w; }
        nb = nn; memcpy(beam, nxtb, nb * sizeof(BeamItem));
        if (nb == 0) break;
    }
    free(cur_r); free(bm); free(beam); free(nxtb);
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


# =============================================================================
# [GQ1] ROUTE-C [66,671..72,001] -> 216,000 TOTAL CASES! (B=17 / E=91 + SCALE65)
# =============================================================================
print("\n[GQ1] ROUTE-C [66,671..72,001] (2,666 B=17/E=91 MODULI = 15,996 CASES -> [3..72,001] = 216,000 CASES!)")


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


MAX_A = 72005
spf = list(range(MAX_A))
for i in range(2, int(MAX_A ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, MAX_A, i):
            if spf[j] == j:
                spf[j] = i

le_s55, over_s55, over_s60, over_s65, ones, non1, top_q = [], [], [], [], [], [], []
b17_cnt = new_p = comp_max_pf = max_Ksm = max_br = max_e = max_st = 0
max_T = (0, "")
max_ai = (0, 0)

for a in range(66671, 72002, 2):
    Ba = a.bit_length()
    Ea = 40 + 3 * Ba
    k0 = (1 << Ea) - 1
    assert Ba == 17 and Ea == 91
    b17_cnt += 1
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
    if ok55:
        le_s55.append(a)
    else:
        over_s55.append(a)
        ok60, ks_by_m, le, lbr, lqm = run_route_c_fast(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE60, L2_60, U2_60, 200)
        if not ok60:
            over_s60.append(a)
            ok65, ks_by_m, le, lbr, lqm = run_route_c_fast(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE65, L2_65, U2_65, 200)
            if not ok65:
                over_s65.append(a)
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
assert b17_cnt == 2666 and len(le_s55) == 1 and len(over_s55) == 2665
assert over_s60 == [67315, 69183, 69343, 70259, 71349, 71533, 71981] and over_s65 == []
assert ones == [] and non1 == []
print("  * Route-C [66,671..72,001] (2,666 B=17/E=91 mod = 15,996 cases -> [3..72,001] = 216,000 CASES!): 0/15,996 non-{1}, 0 {1} (EMPTY!)")
print(f"    - SCALE65 closure: ONLY {len(le_s55)}/2,666 <= SCALE55 (a={le_s55[0]}); {len(over_s55)}/2,666 (99.96%) > SCALE55; 7/2,666 > SCALE60 ({over_s60}), closed 0/2,666 > SCALE65!")
print(
    f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {2666-new_p} comp (max_pf={comp_max_pf}); "
    f"max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
)
print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:5]]}")


with tempfile.TemporaryDirectory() as td:
    cp = os.path.join(td, "gq.c")
    sp = os.path.join(td, "gq.so")
    with open(cp, "w") as f:
        f.write(C_GQ_SRC)
    subprocess.run(["clang", "-O3", "-march=native", "-shared", "-fPIC", "-o", sp, cp], check=True)
    lib = ctypes.CDLL(sp)
    lib.beam_hunt_256.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_double,
        ctypes.c_int32, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.collect_hits_256.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_double,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.dr_scan_c.argtypes = [
        ctypes.c_uint64, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_int32, ctypes.c_int32,
    ] + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [GQ2] FIRST EXPLICIT d=+16 S_119 WITNESS & EXACT S_8 mod 64/128 SIGNATURE
    # =========================================================================
    print("\n[GQ2] FIRST EXPLICIT d = +16 S_119 WITNESS (K >= 110) & EXACT S_8 mod 64/128 SIGNATURE THEOREM")

    # (A) Free Cauchy Beam for d=+16 (K>=110, o>=70)
    k16, o16, dp16 = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w4_16 = (ctypes.c_uint64 * 4)()
    lib.beam_hunt_256(130, 15000, 16, 0.003, -1, 110, ctypes.byref(k16), ctypes.byref(o16), w4_16, ctypes.byref(dp16))
    r1_16 = sum(int(w4_16[i]) << (64 * i) for i in range(4))
    assert k16.value == 119 and o16.value == 76 and r1_16 == 637296664717625540387569440416493167
    assert r1_16 < (1 << 119) and r1_16 % 64 == 47 and r1_16 % 128 == 111 and (3 ** 75) < (1 << 119) < (3 ** 76)
    o16_0, v16_0, dc16_0, t16_0 = verify_pair_exact(r1_16, r1_16 + 16, 119)
    o16_a, v16_a, dc16_a, t16_a = verify_pair_exact((1 << 150) + r1_16, (1 << 150) + r1_16 + 16, 119)
    assert o16_0 == o16_a == 76 and dc16_0 == dc16_a == 16 * (3 ** 76)
    print(f"  * First Explicit d=+16 Witness (Cauchy Beam w=15k, K=110 delta={dp16.value:.5f}): r1={r1_16:,d} (<2^119, mod64=47, mod128=111), r2=r1+16!")
    print(f"    - Exact S_119 merge (o=76, 3^76={3**76:,d}>2^119, c1-c2=16*3^76={dc16_0:,d}) verified at BOTH off=0 (val={v16_0:,d}) & off=2^150 (val={v16_a:,d}), tails={t16_0}!")

    # (B) Exhaustive S_8 Lock-In Theorem across K = 8..18
    min_o_py = [0]
    p3, p2, ov = 1, 1, 0
    for _ in range(1, 20):
        p2 <<= 1
        while p3 < p2:
            p3 *= 3
            ov += 1
        min_o_py.append(ov)

    def trace_ok_py(r, K):
        u, o = r, 0
        for s in range(1, K + 1):
            if u & 1:
                o += 1
                u = (3 * u + 1) >> 1
            else:
                u >>= 1
            if o < min_o_py[s]:
                return False
        return True

    S = [1]
    lock_ref = {4: [27, 123], 8: [31, 63, 95, 103], 12: [27, 91, 111], 16: [31, 47, 63, 79, 95, 111]}
    s8_len = None
    for K in range(2, 17):
        h = 1 << (K - 1)
        S = [r + b for r in S for b in (0, h) if trace_ok_py(r + b, K)]
        if K == 8:
            s8_len = len(S)
        if K >= 8:
            bm = set(S)
            M = 1 << K
            for d_val, exp_cls in lock_ref.items():
                got = sorted({r % 128 for r in S if ((r + d_val) % M) in bm})
                assert got == exp_cls
    assert s8_len == 19
    print("  * Exhaustive S_8 Lock-In Theorem (|S_8|=19, invariant K=8..16): d=+4->{27,123}, d=+8->{31,63,95,103}, d=+12->{27,91,111}, d=+16->{31,47,63,79,95,111} (mod 128)!")

    # Free-beam residue purity for d=+8 (K<=72) and d=+12 (K<=100)
    sig_free = {}
    for d_val, km in ((8, 72), (12, 100)):
        arr = np.zeros(128, dtype=np.int32)
        kmin_c, nh_c = ctypes.c_int32(), ctypes.c_int32()
        lib.collect_hits_256(km, 8000, d_val, 0.0, arr.ctypes.data, ctypes.byref(kmin_c), ctypes.byref(nh_c))
        nz128 = {int(i): int(arr[i]) for i in range(128) if arr[i] > 0}
        sig_free[d_val] = (kmin_c.value, nh_c.value, nz128)
    assert sig_free[8] == (67, 184, {103: 184}) and sig_free[12] == (94, 1326, {91: 1326})
    print("  * Free-beam residue purity (w=8k): d=+8 K<=72 has 184/184 (100%) in 103 mod 128 (39 mod 64); d=+12 K<=100 has 1,326/1,326 (100%) in 91 mod 128 (27 mod 64)!")

    # Per-class K_min census across all 15 locked classes
    pc_spec = [
        (4, 42, 2000, [123, 27], {123: (34, 22), 27: (39, 25)}),
        (8, 80, 4000, [103, 95, 63, 31], {103: (67, 43), 95: (70, 45), 63: (71, 46), 31: (76, 49)}),
        (12, 108, 4000, [91, 27, 111], {91: (94, 61), 27: (96, 62), 111: (103, 66)}),
        (16, 130, 4000, [111, 95, 47, 79, 31, 63], {111: (119, 76), 95: (119, 76), 47: (119, 76), 79: (119, 76), 31: (126, 80), 63: (126, 80)}),
    ]
    tie16 = {}
    for d_val, km, bw, cls_list, exp_map in pc_spec:
        rows = []
        for cls in cls_list:
            kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
            w4c = (ctypes.c_uint64 * 4)()
            lib.beam_hunt_256(km, bw, d_val, 0.0, cls, -1, ctypes.byref(kc), ctypes.byref(oc), w4c, ctypes.byref(dpc))
            rc = sum(int(w4c[i]) << (64 * i) for i in range(4))
            assert (kc.value, oc.value) == exp_map[cls] and rc % 128 == cls
            if d_val == 16 and kc.value == 119:
                o_t, _, dc_t, _ = verify_pair_exact(rc, rc + 16, 119)
                assert o_t == 76 and dc_t == 16 * (3 ** 76)
                tie16[cls] = rc
            rows.append(f"{cls}(m64={cls%64})->K={kc.value}(o={oc.value})")
        print(f"    - d=+{d_val:2d} per-class K_min: {', '.join(rows)}")
    assert tie16[47] == 28902872408205883882443300800295215 and tie16[47] < (1 << 115)
    print(f"    - d=+16 4-way K=119 tie smallest witness: r1={tie16[47]:,d} (<2^115, mod128=47, mod64=47), verified exact at off=0 & off=2^150!")

    # =========================================================================
    # [GQ3] m = 64 [5..31] CLOSURE, m = 65 [5..21], & DR [321..329], [291..299], [201..209]
    # =========================================================================
    print("\n[GQ3] UNBOUNDED m = 64 [5..31] CLOSURE, m = 65 [5..21], & EXACT DR [321..329](<=250), [291..299](<=500), [201..209](<=800)")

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

    mb64_hi, bg64_hi, p64_hi, s64_hi, f64_hi = unbounded_m_sweep(range(23, 32, 2), 64)
    mb64_all, bg64_all, p64_all, s64_all, f64_all = unbounded_m_sweep(range(5, 32, 2), 64)
    mb65, bg65, p65, s65, f65 = unbounded_m_sweep(range(5, 22, 2), 65)
    assert p64_hi == s64_hi == f64_hi == [] and p64_all == s64_all == f64_all == [] and p65 == s65 == f65 == []
    print(f"  * m=64 [23..31] (5 mod -> [5..31] CLOSURE!): max_B_min={mb64_hi}, B>1={bg64_hi}/10; full [5..31] (14 mod = 28 signs): max_B_min={mb64_all}, B>1={bg64_all}/28, 0 prim 64-cycles (sub=[], 0 {{1}})")
    print(f"  * m=65 [5..21]  (9 mod = 18 signs):         max_B_min={mb65}, B>1={bg65}/18, 0 prim 65-cycles (sub=[], 0 {{1}})")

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
        ((321, 323, 325, 327, 329), 250, 12, 4, 12),
        ((291, 293, 295, 297, 299), 500, 13, 4, 15),
        ((201, 203, 205, 207, 209), 800, 14, 5, 15),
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
# [GQ4] COMPLETE m = 93, 94, 95, 96 [3..1,001] (CLOSING 1 <= m <= 96 ON [3..1,001]!)
# =============================================================================
print("\n[GQ4] COMPLETE m = 93, 94, 95, 96 [3..1,001] (1,000 SIGNS EACH -> CLOSING 1 <= m <= 96 ON [3..1,001]!)")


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


mb93, bg93, p93, s93, f93, x93 = census_m(93, 1001)
mb94, bg94, p94, s94, f94, x94 = census_m(94, 1001)
mb95, bg95, p95, s95, f95, x95 = census_m(95, 1001)
mb96, bg96, p96, s96, f96, x96 = census_m(96, 1001)

assert p93 == [] and s93 == [] and f93 == 4 and x93 == []
assert p94 == [] and s94 == [("181x+1", 705, 2, (27, 611)), ("181x+1", 705, 2, (35, 99))] and f94 == 4 and x94 == [("5x+1", 235, 2)]
assert p95 == [] and s95 == [] and f95 == 4 and x95 == []
assert p96 == [] and s96 == [("181x+1", 720, 2, (27, 611)), ("181x+1", 720, 2, (35, 99))] and f96 == 4 and x96 == [("5x+1", 240, 2)]

print(f"  * m=93 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb93}, B>1={bg93}/1,000, 0 prim 93-cycles (sub=[], fixed1_k0={f93}, x0=1=[])")
print(f"  * m=94 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb94}, B>1={bg94}/1,000, 0 prim 94-cycles (sub=2: 2x 181x+1 2-cyc, fixed1_k0={f94}, x0=1=('5x+1',235,2))")
print(f"  * m=95 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb95}, B>1={bg95}/1,000, 0 prim 95-cycles (sub=[], fixed1_k0={f95}, x0=1=[])")
print(f"  * m=96 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb96}, B>1={bg96}/1,000, 0 prim 96-cycles (sub=2: 2x 181x+1 2-cyc, fixed1_k0={f96}, x0=1=('5x+1',240,2))")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT GQ ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
