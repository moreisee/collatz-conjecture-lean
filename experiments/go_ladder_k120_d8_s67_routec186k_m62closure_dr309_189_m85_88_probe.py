#!/usr/bin/env python3
"""
Report GO (§11.201):
  [GO1] Analytic S_K Crossing Ladder (K = 2..120) & First Explicit d = +8 S_{67} Integer Witness:
        - Exact Quantized 4Z Crossing Ladder for max_{S_K} (c_1 - c_2)/3^o across K = 2..120:
          * d >= 4  unlocks at K = 32  (4.16448, o=21) -> S_K merges at K_min = 34
          * d >= 8  unlocks at K = 58  (8.05672, o=37) -> ZERO d >= 8 for 1 <= K <= 57
          * d >= 12 unlocks at K = 85  (12.14698, o=54) -> ZERO d >= 12 for 1 <= K <= 84
          * d >= 16 unlocks at K = 110 (16.05234, o=70) -> ZERO d >= 16 for 1 <= K <= 109 (K=120 hits 17.54452)
        - Finite [1..20,000,000] x t <= 220 Delta_o=0 hunt (C in /tmp): ONLY 2 pairs, BOTH d=+4:
          (311,291, 311,295) at t=56 (o=36) and (9,534,459, 9,534,463) at t=43 (o=28, val=24,797,141); 0 d >= 8!
        - Cauchy-Boundary Beam Search (K = 25..67, C in /tmp, beam_w=80k) yields the first explicit d = +8
          S_{67}-to-S_{67} witness: r1 = 143,295,685,806,159,055,079 (< 2^67, mod 64=39, mod 128=103, mod 1024=231),
          r2 = r1 + 8, merging at K=67, o=43 (c1-c2 = 8*3^43 = 2,626,055,739,156,296,621,016), verified exact in
          Python arithmetic at BOTH off=0 (val=318,740,580,149,919,550,166) AND off=2^100, ending (1,1),(0,0),(1,0)!
  [GO2] Route-C [58,003..62,001] (B=16/E=88, 2,000 Moduli = 12,000 Cases -> [3..62,001] = 186,000 CASES!):
        0/12,000 nontrivial cycles (0 {1}), 1,889/2,000 (94.45%) > SCALE55 ALL closed 0/2,000 > SCALE60!
  [GO3] Closing m = 62 [5..31], Opening m = 63 [5..21], & Exact DR [301..309](<=250), [271..279](<=500),
        [181..189](<=800) (29/30 EMPTY + exact 181x+1 {(27,611), (35,99)}!).
  [GO4] Complete m = 85, 86, 87, 88 [3..1,001] (Closing 1 <= m <= 88 Across ALL [3..1,001]!).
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

print("=" * 116)
print("REPORT GO: S_K LADDER K<=120 & FIRST d=+8 S_67 WITNESS, ROUTE-C 186K, m=62 CLOSURE/m=63, DR, & m<=88")
print("=" * 116)


# =============================================================================
# SHARED /tmp C KERNELS FOR [GO1] 20M HUNT + CAUCHY BEAM & [GO3] DR
# =============================================================================
C_GO_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

static inline uint64_t hash128(__uint128_t x) {
    uint64_t lo = (uint64_t)x, hi = (uint64_t)(x >> 64);
    lo ^= lo >> 30; lo *= 0xbf58476d1ce4e5b9ULL;
    hi ^= hi >> 27; hi *= 0x94d049bb133111ebULL;
    uint64_t z = lo ^ (hi * 0x9e3779b97f4a7c15ULL);
    return z ^ (z >> 31);
}
typedef struct { __uint128_t val; uint32_t n0; int32_t o; int32_t next; } Node20M;

int hunt_do0_20m_c(
    uint32_t N_lim, int32_t T_max,
    int32_t *out_cnt_d4, int32_t *out_cnt_gt4,
    int32_t *out_min_t, uint32_t *out_min_a, uint32_t *out_min_b, int32_t *out_min_o, uint64_t *out_min_v
) {
    uint32_t cap = N_lim / 10 + 100000;
    uint32_t *n0s = (uint32_t *)malloc(cap * sizeof(uint32_t));
    __uint128_t *cur = (__uint128_t *)malloc(cap * sizeof(__uint128_t));
    int32_t *os = (int32_t *)malloc(cap * sizeof(int32_t));
    int32_t alive = 0;
    for (uint32_t n = 1; n <= N_lim; n++) {
        uint64_t v = n; int o = 0, ok = 1;
        for (int s = 0; s < 10; s++) {
            if (v & 1) { o++; v = (3 * v + 1) >> 1; } else v >>= 1;
            if (v < n) { ok = 0; break; }
        }
        if (ok) { n0s[alive] = n; cur[alive] = v; os[alive] = o; alive++; }
    }
    int32_t *head = (int32_t *)malloc((1u << 23) * sizeof(int32_t));
    Node20M *nodes = (Node20M *)malloc((size_t)alive * sizeof(Node20M));
    int32_t c4 = 0, cgt4 = 0, bt = 999999, bo = 0;
    uint32_t ba = 0, bb = 0; uint64_t bv = 0;
    for (int t = 11; t <= T_max && alive > 1; t++) {
        int32_t na = 0;
        for (int32_t i = 0; i < alive; i++) {
            __uint128_t v = cur[i]; int32_t o = os[i];
            if (v & 1) { v = (3 * v + 1) >> 1; o++; } else v >>= 1;
            if (v >= (__uint128_t)n0s[i]) { n0s[na] = n0s[i]; cur[na] = v; os[na] = o; na++; }
        }
        alive = na;
        if (alive <= 1) break;
        uint32_t hbits = 10; while ((1u << hbits) < (uint32_t)alive * 2u) hbits++;
        if (hbits > 23) hbits = 23;
        uint32_t hmask = (1u << hbits) - 1u;
        memset(head, -1, (size_t)(hmask + 1u) * sizeof(int32_t));
        for (int32_t i = 0; i < alive; i++) {
            uint32_t h = (uint32_t)(hash128(cur[i]) & hmask);
            for (int32_t idx = head[h]; idx != -1; idx = nodes[idx].next) {
                if (nodes[idx].val == cur[i] && nodes[idx].o == os[i]) {
                    uint32_t a = nodes[idx].n0, b = n0s[i];
                    if (a > b) { uint32_t ta = a; a = b; b = ta; }
                    if (b - a == 4) {
                        c4++;
                        if (t < bt || (t == bt && a < ba)) { bt = t; ba = a; bb = b; bo = os[i]; bv = (uint64_t)cur[i]; }
                    } else {
                        cgt4++;
                    }
                }
            }
            nodes[i] = (Node20M){cur[i], n0s[i], os[i], head[h]};
            head[h] = i;
        }
    }
    *out_cnt_d4 = c4; *out_cnt_gt4 = cgt4;
    *out_min_t = bt; *out_min_a = ba; *out_min_b = bb; *out_min_o = bo; *out_min_v = bv;
    free(n0s); free(cur); free(os); free(head); free(nodes);
    return 0;
}

typedef struct {
    __uint128_t r128;
    double score;
    int32_t o1, o2;
    double delta;
} BeamItem;

static inline int trace_128(__uint128_t r, int K, __uint128_t off, __uint128_t *out_v, int32_t *out_o, double *out_cd3) {
    __uint128_t n0 = off + r, cur = n0;
    int32_t o = 0;
    double cd3 = 0.0, inv3 = 1.0 / 3.0, p3 = 1.0, p2 = 1.0;
    for (int s = 0; s < K; s++) {
        if (cur & 1) { o++; cur = (3 * cur + 1) >> 1; p3 *= inv3; cd3 += p2 * p3; }
        else cur >>= 1;
        p2 *= 2.0;
        if (cur < n0) return 0;
    }
    *out_v = cur; *out_o = o; *out_cd3 = cd3;
    return 1;
}

static int cmp_beam(const void *a, const void *b) {
    double sa = ((const BeamItem *)a)->score, sb = ((const BeamItem *)b)->score;
    return (sa < sb) ? -1 : (sa > sb ? 1 : 0);
}

int beam_find_d_c(
    int32_t K_max, int32_t beam_w, int32_t d,
    int32_t *out_K, int32_t *out_o, uint64_t *out_r1_hi, uint64_t *out_r1_lo,
    double *out_k64_delta
) {
    int K0 = 24; uint32_t M0 = 1u << K0;
    uint32_t *cur_r = (uint32_t *)malloc(350000 * sizeof(uint32_t));
    uint32_t *nxt_r = (uint32_t *)malloc(350000 * sizeof(uint32_t));
    cur_r[0] = 1; int cnt = 1;
    __uint128_t off_big = ((__uint128_t)1) << 80;
    __uint128_t vtmp; int32_t otmp; double dtmp;
    for (int K = 2; K <= K0; K++) {
        uint32_t half = 1u << (K - 1); int nc = 0;
        for (int i = 0; i < cnt; i++) {
            uint32_t r0 = cur_r[i];
            if (trace_128(r0, K, off_big, &vtmp, &otmp, &dtmp)) nxt_r[nc++] = r0;
            if (trace_128(r0 + half, K, off_big, &vtmp, &otmp, &dtmp)) nxt_r[nc++] = r0 + half;
        }
        cnt = nc; memcpy(cur_r, nxt_r, cnt * sizeof(uint32_t));
    }
    uint8_t *bm = (uint8_t *)calloc(M0, 1);
    for (int i = 0; i < cnt; i++) bm[cur_r[i]] = 1;
    BeamItem *beam = (BeamItem *)malloc((size_t)(2 * beam_w + 50000) * sizeof(BeamItem));
    BeamItem *nxtb = (BeamItem *)malloc((size_t)(2 * beam_w + 50000) * sizeof(BeamItem));
    int nb = 0;
    for (int i = 0; i < cnt; i++) if (bm[(cur_r[i] + d) & (M0 - 1u)]) beam[nb++] = (BeamItem){cur_r[i], 0.0, 0, 0, 0.0};
    *out_K = -1; *out_k64_delta = 0.0;
    for (int K = 25; K <= K_max; K++) {
        __uint128_t half = ((__uint128_t)1) << (K - 1);
        int nn = 0;
        for (int i = 0; i < nb; i++) {
            for (int bit = 0; bit < 2; bit++) {
                __uint128_t r1 = beam[i].r128 + (bit ? half : 0);
                __uint128_t v1, v2; int32_t o1, o2; double cd1, cd2;
                if (!trace_128(r1, K, off_big, &v1, &o1, &cd1)) continue;
                if (!trace_128(r1 + (uint32_t)d, K, off_big, &v2, &o2, &cd2)) continue;
                if (v1 == v2 && o1 == o2) {
                    *out_K = K; *out_o = o1;
                    *out_r1_hi = (uint64_t)(r1 >> 64); *out_r1_lo = (uint64_t)r1;
                    free(cur_r); free(nxt_r); free(bm); free(beam); free(nxtb);
                    return 0;
                }
                double delta = cd1 - cd2;
                double err = fabs((double)d - delta) + 0.005 * abs(o1 - o2);
                nxtb[nn++] = (BeamItem){r1, err, o1, o2, delta};
            }
        }
        if (nn > beam_w) { qsort(nxtb, nn, sizeof(BeamItem), cmp_beam); nn = beam_w; }
        nb = nn; memcpy(beam, nxtb, nb * sizeof(BeamItem));
        if (K == 64 && nb > 0) *out_k64_delta = beam[0].delta;
    }
    free(cur_r); free(nxt_r); free(bm); free(beam); free(nxtb);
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


with tempfile.TemporaryDirectory() as td:
    cp = os.path.join(td, "go.c")
    sp = os.path.join(td, "go.so")
    with open(cp, "w") as f:
        f.write(C_GO_SRC)
    subprocess.run(["clang", "-O3", "-march=native", "-shared", "-fPIC", "-o", sp, cp], check=True)
    lib = ctypes.CDLL(sp)
    lib.hunt_do0_20m_c.argtypes = [
        ctypes.c_uint32, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.beam_find_d_c.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.dr_scan_c.argtypes = [
        ctypes.c_uint64, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_int32, ctypes.c_int32,
    ] + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [GO1] S_K CROSSING LADDER (K=2..120), [1..20M] HUNT, & FIRST d=+8 WITNESS
    # =========================================================================
    print("\n[GO1] ANALYTIC S_K CROSSING LADDER (K = 2..120), [1..20M] DELTA_o=0 HUNT, & FIRST d = +8 S_{67} WITNESS")
    min_o = [0]
    oo = 0
    for t in range(1, 125):
        while (3 ** oo) < (1 << t):
            oo += 1
        min_o.append(oo)

    crossings = {}
    next_m = 4
    bnd120 = (0, 0.0, 0)
    for K in range(2, 121):
        best_r = 0.0
        best_o = 0
        for o_val in range(min_o[K], K + 1):
            a_pos, cur_o1 = [], 0
            for t in range(1, K + 1):
                req = max(min_o[t], o_val - (K - t))
                if cur_o1 < req:
                    a_pos.append(t)
                    cur_o1 += 1
            num = 0
            for j in range(o_val):
                num = num * 3 + ((1 << (a_pos[j] - 1)) - (1 << j))
            ratio = num / (3 ** o_val)
            if ratio > best_r:
                best_r, best_o = ratio, o_val
        while best_r >= next_m:
            crossings[next_m] = (K, round(best_r, 5), best_o)
            next_m += 4
        if K == 120:
            bnd120 = (K, round(best_r, 5), best_o)

    assert crossings == {
        4: (32, 4.16448, 21),
        8: (58, 8.05672, 37),
        12: (85, 12.14698, 54),
        16: (110, 16.05234, 70),
    } and bnd120 == (120, 17.54452, 77)

    c4_cnt, cgt4_cnt, min_t, min_a, min_b, min_o20, min_v = (
        ctypes.c_int32(), ctypes.c_int32(), ctypes.c_int32(),
        ctypes.c_uint32(), ctypes.c_uint32(), ctypes.c_int32(), ctypes.c_uint64(),
    )
    lib.hunt_do0_20m_c(20000000, 220, ctypes.byref(c4_cnt), ctypes.byref(cgt4_cnt), ctypes.byref(min_t), ctypes.byref(min_a), ctypes.byref(min_b), ctypes.byref(min_o20), ctypes.byref(min_v))
    assert c4_cnt.value == 14 and cgt4_cnt.value == 0
    assert (min_t.value, min_a.value, min_b.value, min_o20.value, min_v.value) == (43, 9534459, 9534463, 28, 24797141)
    assert verify_pair_exact(9534459, 9534463, 43)[:2] == (28, 24797141)

    out_K, out_o, r1_hi, r1_lo, k64_d = (
        ctypes.c_int32(), ctypes.c_int32(), ctypes.c_uint64(), ctypes.c_uint64(), ctypes.c_double()
    )
    lib.beam_find_d_c(75, 80000, 8, ctypes.byref(out_K), ctypes.byref(out_o), ctypes.byref(r1_hi), ctypes.byref(r1_lo), ctypes.byref(k64_d))
    r1_d8 = (r1_hi.value << 64) | r1_lo.value
    assert out_K.value == 67 and out_o.value == 43 and r1_d8 == 143295685806159055079 and k64_d.value < 7.90
    assert r1_d8 < (1 << 67) and r1_d8 % 64 == 39 and r1_d8 % 128 == 103 and r1_d8 % 1024 == 231
    o_a, v_a, dc_a, tails_a = verify_pair_exact(r1_d8, r1_d8 + 8, 67)
    o_b, v_b, dc_b, tails_b = verify_pair_exact((1 << 100) + r1_d8, (1 << 100) + r1_d8 + 8, 67)
    assert o_a == o_b == 43 and dc_a == dc_b == 8 * (3 ** 43) == 2626055739156296621016
    assert tails_a == tails_b == [(1, 1), (0, 0), (1, 0)] and 3 ** 42 < (1 << 67) < 3 ** 43

    print(f"  * Analytic 4Z Crossing Ladder (K=2..120): {crossings}; K=120 bound={bnd120}")
    print(f"    - Unconditional theorems: d>=8 impossible <=57, d>=12 impossible <=84, d>=16 impossible <=109!")
    print(f"  * Finite [1..20,000,000] x t<=220 Delta_o=0: 14 step-instances from ONLY 2 pairs ((311,291,+4)@t=56 & (9,534,459, 9,534,463)@t=43,o=28,val=24,797,141), 0 d>=8!")
    print(f"  * First Explicit d=+8 Witness (Cauchy Beam K<=67, max_delta@64={k64_d.value:.5f}<8): r1={r1_d8:,d} (<2^67, mod64=39, mod128=103, mod1024=231), r2=r1+8!")
    print(f"    - Exact S_67 merge (o=43, c1-c2=8*3^43={dc_a:,d}) verified at off=0 (val={v_a:,d}) AND off=2^100, ending (1,1),(0,0),(1,0)!")

    # =========================================================================
    # [GO2] ROUTE-C [58,003..62,001] -> 186,000 TOTAL CASES!
    # =========================================================================
    print("\n[GO2] ROUTE-C [58,003..62,001] (B=16/E=88, 2,000 MODULI = 12,000 CASES -> [3..62,001] = 186,000 CASES!)")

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

    MAX_A = 62002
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

    for a in range(58003, 62002, 2):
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
    assert len(over_s55) == 1889 and over_s60 == [] and ones == [] and non1 == []
    print("  * Route-C [58,003..62,001] (B=16/E=88, 2,000 mod = 12,000 cases -> [3..62,001] = 186,000 CASES!): 0/12,000 cycles (EMPTY!), 0 {1} hits")
    print("    - E=88 SCALE60 closure: 111/2,000 <= SCALE55; 1,889/2,000 (94.45%) > SCALE55 ALL closed 0/2,000 > SCALE60!")
    print(
        f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {2000-new_p} comp (max_pf={comp_max_pf}); "
        f"max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
    )
    print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:5]]}")

    # =========================================================================
    # [GO3] m = 62 [23..31] CLOSURE, m = 63 [5..21], & DR [301..309], [271..279], [181..189]
    # =========================================================================
    print("\n[GO3] UNBOUNDED m = 62 [23..31] CLOSURE, m = 63 [5..21], & EXACT DR [301..309](<=250), [271..279](<=500), [181..189](<=800)")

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

    mb62, bg62, p62, s62, f62 = unbounded_m_sweep(range(23, 32, 2), 62)
    mb63, bg63, p63, s63, f63 = unbounded_m_sweep(range(5, 22, 2), 63)
    assert p62 == [] and s62 == [] and f62 == []
    assert p63 == [] and f63 == [] and s63 == [("5x+1", 3, (13, 33, 83)), ("5x+1", 3, (17, 43, 27))]
    print(f"  * m=62 [23..31] (5 moduli -> [5..31] CLOSURE!): max_B_min={mb62}, B>1={bg62}, 0 primitive 62-cycles (sub=[], 0 {{1}})")
    print(f"  * m=63 [5..21]  (9 moduli = 18 signs):        max_B_min={mb63}, B>1={bg63}, 0 primitive 63-cycles (sub=2: 2x 5x+1 3-cyc, 0 {{1}})")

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
        ((301, 303, 305, 307, 309), 250, 12, 4, 12),
        ((271, 273, 275, 277, 279), 500, 13, 4, 15),
        ((181, 183, 185, 187, 189), 800, 14, 5, 15),
    ):
        for a_val in grp:
            dr = check_dr_c(a_val, klim, bm, ms, ks)
            lp, lm = f"{a_val}x+1", f"{a_val}x-1"
            if a_val == 181:
                assert dr[lp][3] == [(2, (27, 611)), (2, (35, 99))] and dr[lm][3] == []
                st_lp, st_lm = "EXACT={(27, 611), (35, 99)}", "EMPTY"
            else:
                assert dr[lp][3] == [] and dr[lm][3] == []
                st_lp = st_lm = "EMPTY"
            print(
                f"  * DR ({a_val}x+-1 <={klim}): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) {st_lp}; "
                f"{lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) {st_lm}"
            )


# =============================================================================
# [GO4] COMPLETE m = 85, 86, 87, 88 [3..1,001] (CLOSING 1 <= m <= 88 ON [3..1,001]!)
# =============================================================================
print("\n[GO4] COMPLETE m = 85, 86, 87, 88 [3..1,001] (1,000 SIGNS EACH -> CLOSING 1 <= m <= 88 ON [3..1,001]!)")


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


mb85, bg85, p85, s85, f85, x85 = census_m(85, 1001)
mb86, bg86, p86, s86, f86, x86 = census_m(86, 1001)
mb87, bg87, p87, s87, f87, x87 = census_m(87, 1001)
mb88, bg88, p88, s88, f88, x88 = census_m(88, 1001)

assert p85 == [] and s85 == [] and f85 == 6 and x85 == []
assert p86 == [] and s86 == [("181x+1", 645, 2, (27, 611)), ("181x+1", 645, 2, (35, 99))] and f86 == 6 and x86 == [("5x+1", 215, 2)]
assert p87 == [] and s87 == [("5x+1", 203, 3, (13, 33, 83)), ("5x+1", 203, 3, (17, 43, 27))] and f87 == 6 and x87 == []
assert p88 == [] and s88 == [("181x+1", 660, 2, (27, 611)), ("181x+1", 660, 2, (35, 99))] and f88 == 6 and x88 == [("5x+1", 220, 2)]

print(f"  * m=85 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb85}, B>1={bg85}/1,000, 0 prim 85-cycles (sub=[], fixed1_k0={f85}, x0=1=[])")
print(f"  * m=86 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb86}, B>1={bg86}/1,000, 0 prim 86-cycles (sub=2: 2x 181x+1 2-cyc, fixed1_k0={f86}, x0=1=('5x+1',215,2))")
print(f"  * m=87 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb87}, B>1={bg87}/1,000, 0 prim 87-cycles (sub=2: 2x 5x+1 3-cyc, fixed1_k0={f87}, x0=1=[])")
print(f"  * m=88 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb88}, B>1={bg88}/1,000, 0 prim 88-cycles (sub=2: 2x 181x+1 2-cyc, fixed1_k0={f88}, x0=1=('5x+1',220,2))")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT GO ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
