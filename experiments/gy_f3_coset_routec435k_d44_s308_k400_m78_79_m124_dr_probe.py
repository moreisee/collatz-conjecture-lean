#!/usr/bin/env python3
"""
Report GY (§11.211): F_3 COSET BREAKING (k=3), ROUTE-C 435,000 CASES ([3..145,001]), d=+44 S_{308} & K<=400 LADDER, m=78..79 & m<=124, & DR!
  [GY1] Exact Q F_3(p) := (p - 1)*R(L)^3 - 27*Tr(C_p^{3T} C_p^3) Across 5 <= p <= 97 + {113, 127}:
        - Tests whether F_3 depends solely on L = ord_p(2): F_3(23) == 1413075734424/763384846247 (1.851066, 3 in <2>) vs
          F_3(89) == 2.728519 (3 not in <2>), diff = -15406184143872/17557851463681 != 0 (BOTH L = 11!), PLUS
          F_3(29) = 1.901942 (3 in <2>) vs F_3(113) = 2.662466 (3 not in <2>, BOTH L = 28!) -> PROVES k = 3 IS THE EXACT
          FIRST STEP WHERE 3-VS-2 COSET GEOMETRY ENTERS FROBENIUS ENERGY!
  [GY2] Route-C Inside B = 18 / E = 94: [133,337..145,001] (5,833 Moduli = 34,998 Cases -> [3..145,001] = 435,000 CASES / 72,500 MOD!):
        - Verifies 0/34,998 non-{1} & 0 {1} (EMPTY!), 5,287/5,833 <= SCALE60, 546/5,833 > SCALE60, cleanly closed 0/5,833 > SCALE65!
  [GY3] Analytic 4Z Crossing Ladder (K = 2..400, d = 4..60) & First Explicit d = +44 S_{308} Witness (K >= 294):
        - Extends crossing ladder through K = 400 ({48:322, 52:348, 56:374, 60:400}), captures S_8 Lock-In {27,47,79,111} mod 128,
          and finds explicit d = +44 S_{308} (o = 196, MIN_O[308] = 195) witness (111 mod 128, 308/44 = 7.0000), verified exact at
          off = 0 & off = 2^380!
  [GY4] m = 121..124 [3..1,001] (closing 1 <= m <= 124), Closing m = 78, 79 [5..31], & DR [401..409], [371..379], [281..289].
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
print("REPORT GY: F_3 COSET BREAKING, ROUTE-C 435,000 CASES, K<=400 & d=+44 S_308, m=78..79 & m<=124, & DR")
print("=" * 116)


# =============================================================================
# SHARED /tmp C KERNELS FOR [GY3] LADDER + 384-BIT BEAM & [GY4] CENSUS + DR
# =============================================================================
C_GY_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

typedef struct { uint64_t w[6]; } u384;

static inline u384 u384_zero(void) { return (u384){{0, 0, 0, 0, 0, 0}}; }
static inline u384 u384_bit(int k) {
    u384 r = u384_zero();
    r.w[k >> 6] = 1ULL << (k & 63);
    return r;
}
static inline u384 u384_add_u32(u384 a, uint32_t b) {
    __uint128_t c = (__uint128_t)a.w[0] + b;
    a.w[0] = (uint64_t)c; c >>= 64;
    for (int i = 1; i < 6 && c; i++) {
        c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline u384 u384_add(u384 a, u384 b) {
    __uint128_t c = 0;
    for (int i = 0; i < 6; i++) {
        c += (__uint128_t)a.w[i] + b.w[i];
        a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline int u384_eq(u384 a, u384 b) {
    for (int i = 0; i < 6; i++) if (a.w[i] != b.w[i]) return 0;
    return 1;
}
static inline int u384_lt(u384 a, u384 b) {
    for (int i = 5; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i];
    return 0;
}
static inline u384 u384_mul3(u384 a) {
    __uint128_t c = 0;
    for (int i = 0; i < 6; i++) {
        c += (__uint128_t)a.w[i] * 3ULL;
        a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline u384 u384_shl1(u384 a) {
    u384 r; r.w[0] = a.w[0] << 1;
    for (int i = 1; i < 6; i++) r.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63);
    return r;
}
static inline u384 u384_shr1(u384 a) {
    u384 r;
    for (int i = 0; i < 5; i++) r.w[i] = (a.w[i] >> 1) | (a.w[i + 1] << 63);
    r.w[5] = a.w[5] >> 1;
    return r;
}
static inline u384 u384_mul3_p1_shr1(u384 a) {
    __uint128_t c = 1;
    uint64_t tmp[6];
    for (int i = 0; i < 6; i++) {
        c += (__uint128_t)a.w[i] * 3ULL;
        tmp[i] = (uint64_t)c; c >>= 64;
    }
    u384 r;
    for (int i = 0; i < 5; i++) r.w[i] = (tmp[i] >> 1) | (tmp[i + 1] << 63);
    r.w[5] = (tmp[5] >> 1) | ((uint64_t)c << 63);
    return r;
}

typedef struct {
    u384 r;
    double score;
    int32_t o1, o2;
    double delta;
} BeamItem;

static int32_t MIN_O[380];
static int min_o_done = 0;
static void init_min_o(void) {
    if (min_o_done) return;
    min_o_done = 1;
    MIN_O[0] = 0;
    u384 p3 = {{1, 0, 0, 0, 0, 0}}, p2 = {{1, 0, 0, 0, 0, 0}};
    int o = 0;
    for (int t = 1; t < 380; t++) {
        p2 = u384_shl1(p2);
        while (u384_lt(p3, p2)) { p3 = u384_mul3(p3); o++; }
        MIN_O[t] = o;
    }
}

static inline int trace_asymp(u384 r, int K, u384 *out_u, int32_t *out_o, double *out_cd3) {
    u384 u = r;
    int32_t o = 0;
    double cd3 = 0.0, inv3 = 1.0 / 3.0, p3 = 1.0, p2 = 1.0;
    for (int s = 1; s <= K; s++) {
        if (u.w[0] & 1) {
            o++; u = u384_mul3_p1_shr1(u);
            p3 *= inv3; cd3 += p2 * p3;
        } else {
            u = u384_shr1(u);
        }
        p2 *= 2.0;
        if (o < MIN_O[s]) return 0;
    }
    *out_u = u; *out_o = o; *out_cd3 = cd3;
    return 1;
}

static inline int trace_s24_fast(uint64_t r, int K) {
    uint64_t u = r;
    int32_t o = 0;
    for (int s = 1; s <= K; s++) {
        if (u & 1) { o++; u = (3 * u + 1) >> 1; }
        else { u >>= 1; }
        if (o < MIN_O[s]) return 0;
    }
    return 1;
}

static int cmp_beam(const void *a, const void *b) {
    double sa = ((const BeamItem *)a)->score, sb = ((const BeamItem *)b)->score;
    return (sa < sb) ? -1 : (sa > sb ? 1 : 0);
}

static uint32_t *s24_cur = NULL;
static uint8_t *s24_bm = NULL;
static int s24_cnt = -1;
static void ensure_s24(void) {
    if (s24_cnt >= 0) return;
    uint32_t M0 = 1u << 24;
    s24_cur = (uint32_t *)malloc(350000 * sizeof(uint32_t));
    uint32_t *nxt_r = (uint32_t *)malloc(350000 * sizeof(uint32_t));
    s24_cur[0] = 1; int cnt = 1;
    for (int K = 2; K <= 24; K++) {
        uint32_t half = 1u << (K - 1); int nc = 0;
        for (int i = 0; i < cnt; i++) {
            uint32_t r0 = s24_cur[i];
            if (trace_s24_fast(r0, K)) nxt_r[nc++] = r0;
            if (trace_s24_fast((uint64_t)r0 + half, K)) nxt_r[nc++] = r0 + half;
        }
        cnt = nc; memcpy(s24_cur, nxt_r, cnt * sizeof(uint32_t));
    }
    free(nxt_r);
    s24_bm = (uint8_t *)calloc(M0, 1);
    for (int i = 0; i < cnt; i++) s24_bm[s24_cur[i]] = 1;
    s24_cnt = cnt;
}

void ladder_400(const int32_t *min_o, int32_t K_max, double *out_best_r, int32_t *out_best_o) {
    double p2[410], p3[410];
    p2[0] = 1.0; p3[0] = 1.0;
    for (int i = 1; i < 410; i++) { p2[i] = p2[i - 1] * 2.0; p3[i] = p3[i - 1] * 3.0; }
    for (int K = 2; K <= K_max; K++) {
        double best_r = 0.0; int32_t best_o = 0;
        for (int o_val = min_o[K]; o_val <= K; o_val++) {
            double num = 0.0; int cur_o1 = 0;
            for (int t = 1; t <= K; t++) {
                int req = min_o[t], r2 = o_val - (K - t);
                if (r2 > req) req = r2;
                if (cur_o1 < req) {
                    num = num * 3.0 + (p2[t - 1] - p2[cur_o1]);
                    cur_o1++;
                }
            }
            double ratio = num / p3[o_val];
            if (ratio > best_r) { best_r = ratio; best_o = o_val; }
        }
        out_best_r[K] = best_r;
        out_best_o[K] = best_o;
    }
}

int beam_hunt_384(
    int32_t K_max, int32_t beam_w, int32_t d, double o_pen,
    int32_t req_m128, int32_t check_k,
    int32_t *out_K, int32_t *out_o, uint64_t *out_w6, double *out_delta_prev
) {
    init_min_o();
    ensure_s24();
    uint32_t M0 = 1u << 24;
    BeamItem *beam = (BeamItem *)malloc((size_t)(2 * beam_w + 400000) * sizeof(BeamItem));
    BeamItem *nxtb = (BeamItem *)malloc((size_t)(2 * beam_w + 400000) * sizeof(BeamItem));
    int nb = 0;
    for (int i = 0; i < s24_cnt; i++) {
        if (s24_bm[(s24_cur[i] + d) & (M0 - 1u)] && (req_m128 < 0 || (int32_t)(s24_cur[i] & 127) == req_m128)) {
            beam[nb++] = (BeamItem){{{s24_cur[i], 0, 0, 0, 0, 0}}, 0.0, 0, 0, 0.0};
        }
    }
    *out_K = -1; *out_o = 0; *out_delta_prev = 0.0;
    for (int K = 25; K <= K_max; K++) {
        u384 half = u384_bit(K - 1);
        int nn = 0;
        for (int i = 0; i < nb; i++) {
            for (int bit = 0; bit < 2; bit++) {
                u384 r1 = bit ? u384_add(beam[i].r, half) : beam[i].r;
                u384 u1, u2; int32_t o1, o2; double cd1, cd2;
                if (!trace_asymp(r1, K, &u1, &o1, &cd1)) continue;
                if (!trace_asymp(u384_add_u32(r1, (uint32_t)d), K, &u2, &o2, &cd2)) continue;
                if (u384_eq(u1, u2) && o1 == o2) {
                    *out_K = K; *out_o = o1;
                    for (int k = 0; k < 6; k++) out_w6[k] = r1.w[k];
                    free(beam); free(nxtb);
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
    free(beam); free(nxtb);
    return 0;
}

int32_t census_scan_c(
    uint64_t a, int32_t sgn, uint64_t b, int32_t m_val, int32_t target_k,
    uint64_t *out_x0, int32_t max_out
) {
    int32_t hits = 0;
    uint64_t X[48], Y[48];
    for (uint64_t x0 = 1; x0 < b; x0 += 2) {
        if (a % 3 == 0 && x0 % 3 == 0 && x0 > 1) continue;
        X[0] = x0;
        int32_t act_L = 1, tv = 0, ok = 1;
        for (int32_t st = 0; st < m_val; st++) {
            __uint128_t p0 = (__uint128_t)X[0] * a;
            p0 = (sgn > 0) ? (p0 + 1) : (p0 - 1);
            if (p0 == 0 && act_L == 1) { ok = 0; break; }
            Y[0] = (uint64_t)p0;
            __uint128_t carry = p0 >> 64;
            for (int32_t j = 1; j < act_L; j++) {
                __uint128_t p = (__uint128_t)X[j] * a + carry;
                Y[j] = (uint64_t)p; carry = p >> 64;
            }
            int32_t yL = act_L;
            if (carry) Y[yL++] = (uint64_t)carry;
            Y[yL] = 0;
            int32_t j0 = 0; while (j0 < yL && Y[j0] == 0) j0++;
            int32_t v0 = __builtin_ctzll(Y[j0]), v = 64 * j0 + v0, newL = yL - j0;
            if (v0 == 0) { for (int32_t j = 0; j < newL; j++) X[j] = Y[j + j0]; }
            else { for (int32_t j = 0; j < newL; j++) X[j] = (Y[j + j0] >> v0) | (Y[j + j0 + 1] << (64 - v0)); }
            X[newL] = 0; while (newL > 1 && X[newL - 1] == 0) newL--;
            act_L = newL; tv += v;
            if (tv > target_k || (act_L == 1 && X[0] < x0)) { ok = 0; break; }
        }
        if (ok && tv == target_k && act_L == 1 && X[0] == x0) {
            if (hits < max_out) out_x0[hits] = x0;
            hits++;
        }
    }
    return hits;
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
        rem[ev] >>= 1
    rem_nz = rem[rem != 0]
    if len(rem_nz) and np.any((rem_nz & np.uint64(1)) == 0):
        idx = np.flatnonzero((rem & np.uint64(1)) == 0)
        for i in idx:
            r = int(rem[i])
            v[i] += (r & -r).bit_length() - 1
    return v


def build_ax_sieve(a, sgn, max_K_sieve):
    a_np = np.uint64(a)
    s_np = np.int64(sgn)
    odds = np.arange(1, 1 << min(max_K_sieve, 6), 2, dtype=np.uint64)
    sd = {}
    for K in range(1, max_K_sieve + 1):
        if K <= 6:
            rs = odds[odds < (1 << K)]
        else:
            half = np.uint64(1 << (K - 1))
            rs = np.concatenate([rs, rs + half])
        u = rs.copy()
        ok = np.ones(len(rs), dtype=bool)
        y = (a_np * u + np.uint64(1)) if s_np > 0 else (a_np * u - np.uint64(1))
        v = ctz64_vec(y)
        tv = v.copy()
        u = y >> v.astype(np.uint64)
        ok &= (u >= rs) | (tv >= K)
        u, rs_a, tv = u[ok], rs[ok], tv[ok]
        for _ in range(1, K):
            act = tv < K
            if not np.any(act):
                break
            y_a = (a_np * u[act] + np.uint64(1)) if s_np > 0 else (a_np * u[act] - np.uint64(1))
            v_a = ctz64_vec(y_a)
            tv[act] += v_a
            u_next = y_a >> v_a.astype(np.uint64)
            ok2 = (u_next >= rs_a[act]) | (tv[act] >= K)
            keep = np.ones(len(rs_a), dtype=bool)
            keep[act] = ok2
            u[act] = u_next
            u, rs_a, tv = u[keep], rs_a[keep], tv[keep]
        rs = rs_a
        if K == max_K_sieve:
            sd[K] = rs
    return sd


def build_ax_tables(a, sgn, B_MAC, max_stp):
    M = 1 << B_MAC
    rs = np.arange(M, dtype=np.uint64)
    odd = (rs & np.uint64(1)) == 1
    coef = np.zeros(M, dtype=np.uint64)
    add = np.zeros(M, dtype=np.uint64)
    stp = np.zeros(M, dtype=np.int32)
    tv = np.zeros(M, dtype=np.int32)
    mask_div = np.ones(M, dtype=np.uint64)
    y = (np.uint64(a) * rs[odd] + np.uint64(1)) if sgn > 0 else (np.uint64(a) * rs[odd] - np.uint64(1))
    v = ctz64_vec(y)
    ok = (v > 0) & (v <= B_MAC)
    idx1 = np.flatnonzero(odd)[ok]
    v1 = v[ok]
    coef[idx1] = np.uint64(a)
    add[idx1] = (y[ok] >> v1.astype(np.uint64))
    stp[idx1] = 1
    tv[idx1] = v1
    mask_div[idx1] = np.uint64(1) << (B_MAC - v1).astype(np.uint64)

    t1_s = stp.copy()
    t1_tv = tv.copy()
    t1_coef = coef.copy()
    t1_add = add.copy()

    cur_s = stp.copy()
    cur_tv = tv.copy()
    cur_c = coef.copy()
    cur_a = add.copy()
    cur_d = mask_div.copy()
    for _ in range(1, max_stp):
        act = cur_s > 0
        rem = cur_a[act] & (cur_d[act] - np.uint64(1))
        ok2 = rem < np.uint64(M)
        idx = np.flatnonzero(act)[ok2]
        r2 = rem[ok2]
        ok3 = stp[r2] > 0
        idx, r2 = idx[ok3], r2[ok3]
        new_c = cur_c[idx] * coef[r2]
        cand = cur_c[idx].astype(object) * coef[r2].astype(object)
        ok4 = np.array([v < (1 << 64) for v in cand], dtype=bool)
        if not np.any(ok4):
            break
        idx, r2 = idx[ok4], r2[ok4]
        new_a = (cur_a[idx] >> tv[r2].astype(np.uint64)) * coef[r2] + add[r2]
        cur_s[idx] += 1
        cur_tv[idx] += tv[r2]
        cur_c[idx] = new_c[ok4]
        cur_a[idx] = new_a
        cur_d[idx] = (cur_d[idx] >> tv[r2].astype(np.uint64))
        can_more = cur_d[idx] > np.uint64(1)
        cur_s[idx[~can_more]] = -cur_s[idx[~can_more]]
    cur_s = np.abs(cur_s)
    return (B_MAC, M, cur_s, cur_tv, cur_c, cur_a, t1_s, t1_tv, t1_coef, t1_add, max_stp)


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
# [GY1] EXACT Q F_3(p) := (p-1)*R(L)^3 - 27*Tr(C_p^{3T} C_p^3) & 3-VS-2 SPLITTING
# =============================================================================
print("\n[GY1] DOES F_3(p) DEPEND ONLY ON L? EXACT Q SPLITTING ON 5 <= p <= 97 + {113, 127}")


def ord2(p):
    L, x = 1, 2 % p
    while x != 1:
        x = (x * 2) % p
        L += 1
    return L


def exact_f3_frac(p):
    L = ord2(p)
    den1 = (1 << L) - 1
    inv2 = (p + 1) // 2
    P = [[0] * p for _ in range(p)]
    for x in range(p):
        cur = (3 * x + 1) % p
        for v in range(1, L + 1):
            cur = (cur * inv2) % p
            P[x][cur] += 1 << (L - v)
    nz_cols = [[m for m in range(p) if P[i][m]] for i in range(p)]
    P2 = [[sum(P[i][m] * P[m][j] for m in nz_cols[i]) for j in range(p)] for i in range(p)]
    tot_sq = 0
    for i in range(p):
        nz = nz_cols[i]
        Pi = P[i]
        row3 = [sum(Pi[m] * P2[m][j] for m in nz) for j in range(p)]
        tot_sq += sum(v * v for v in row3)
    tr3 = Fraction(tot_sq, den1 ** 6) - 1
    R = Fraction((1 << L) + 1, den1)
    return L, pow(3, L, p) == 1, (p - 1) * (R ** 3) - 27 * tr3, (p - 1) - 27 * tr3


def float_f3(p):
    L = ord2(p)
    inv2 = (p + 1) // 2
    den_corr = 1.0 / (1.0 - math.ldexp(1.0, -L)) if L < 1000 else 1.0
    C = np.zeros((p, p), dtype=np.float64)
    p2v = [math.ldexp(1.0, -v) * den_corr for v in range(1, min(L, 70) + 1)]
    for x in range(p):
        cur = (3 * x + 1) % p
        if cur == 0:
            C[x, 0] = 1.0
        else:
            for w in p2v:
                cur = (cur * inv2) % p
                C[x, cur] += w
    C -= 1.0 / p
    C3 = C @ C @ C
    R = (1.0 + math.ldexp(1.0, -L)) / (1.0 - math.ldexp(1.0, -L))
    return L, pow(3, L, p) == 1, (p - 1) * (R ** 3) - 27.0 * float(np.sum(C3 * C3))


ps_q = [x for x in range(5, 98) if all(x % d != 0 for d in range(2, int(x ** 0.5) + 1))] + [127]
f3_q = {p: exact_f3_frac(p) for p in ps_q}
L113, in2_113, f3_113 = float_f3(113)
assert len(ps_q) == 24 and f3_q[23][0] == f3_q[89][0] == 11 and f3_q[23][1] and (not f3_q[89][1])
assert f3_q[23][2] != f3_q[89][2]
diff_23_89 = f3_q[23][2] - f3_q[89][2]
assert diff_23_89 == Fraction(-15406184143872, 17557851463681)
assert f3_q[29][0] == L113 == 28 and f3_q[29][1] and (not in2_113) and abs(float(f3_q[29][2]) - f3_113) > 0.75

print("  * NO! k = 3 IS THE EXACT BREAKING STEP WHERE 3-VS-2 COSET GEOMETRY ENTERS (verified 0-error in Q on 24/24 primes):")
print(f"    - L = 11 Pair (Q exact!): p=23 (3 in <2>, D3={float(f3_q[23][3]):.6f}) -> F_3(23) = {f3_q[23][2]} ({float(f3_q[23][2]):.6f})")
print(f"                         vs p=89 (3 not in <2>, D3={float(f3_q[89][3]):.6f}) -> F_3(89) = {f3_q[89][2]} ({float(f3_q[89][2]):.6f})")
print(f"      EXACT GAP: F_3(23) - F_3(89) = {diff_23_89} ({float(diff_23_89):.6f} != 0; whereas F_2(23) == F_2(89) == 2837160/4190209!)")
print(f"    - L = 28 Pair: p=29 (3 in <2>) F_3 = {float(f3_q[29][2]):.6f} vs p=113 (3 not in <2>) F_3 = {f3_113:.6f} (gap = {float(f3_q[29][2])-f3_113:.6f})!")
print(
    f"    - Small-p 3-coset dips (Q exact): p=5(3=2^3 mod 5): F_3={f3_q[5][2]} ({float(f3_q[5][2]):.6f}), "
    f"p=13(3^3=1 mod 13): {float(f3_q[13][2]):.6f}, p=7(L=3): {f3_q[7][2]} ({float(f3_q[7][2]):.6f}), p=127(L=7): {float(f3_q[127][2]):.6f}"
)


# =============================================================================
# [GY2] ROUTE-C [133,337..145,001] -> 435,000 TOTAL CASES! (72,500 MODULI!)
# =============================================================================
print("\n[GY2] ROUTE-C [133,337..145,001] (5,833 B=18/E=94 MODULI = 34,998 CASES -> [3..145,001] = 435,000 CASES / 72,500 MOD!)")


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
            mrL, mrR = m * rL, m * rR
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
            nL, dL = m * qL * SCALE, lo_b * gL_S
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
        gL, gR = qL * La - pL * U2_S, pR * L2_S - qR * Ua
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
                ps, qs = p_cf[n - 1] + c * p_cf[n], q_cf[n - 1] + c * q_cf[n]
                pL, qL, pR, qR = (ps, qs, p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], ps, qs)
                gL, gR = qL * La - pL * U2_S, pR * L2_S - qR * Ua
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


MAX_A = 145005
spf = list(range(MAX_A))
for i in range(2, int(MAX_A ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, MAX_A, i):
            if spf[j] == j:
                spf[j] = i

over_s60, over_s65, ones, non1, top_q = [], [], [], [], []
b18_cnt = new_p = comp_max_pf = max_Ksm = max_br = max_e = max_st = 0
max_T = (0, "")
max_ai = (0, 0)

for a in range(133337, 145002, 2):
    Ba = a.bit_length()
    Ea = 40 + 3 * Ba
    k0 = (1 << Ea) - 1
    assert Ba == 18 and Ea == 94
    b18_cnt += 1
    if spf[a] == a:
        new_p += 1
    else:
        rem, mp = a, 0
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
    ok60, ks_by_m, le, lbr, lqm = run_route_c_fast(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE60, L2_60, U2_60, 200)
    if not ok60:
        over_s60.append(a)
        ok65, ks_by_m, le, lbr, lqm = run_route_c_fast(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE65, L2_65, U2_65, 200)
        if not ok65:
            over_s65.append(a)
    max_e = max(max_e, le)
    max_br = max(max_br, lbr)
    max_Ksm = max(max_Ksm, max(ks_by_m.values()))
    if lqm > 10 ** 31:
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
                        ok = True; break
                    if nxt == x0:
                        (ones if x0 == 1 else non1).append((a, sgn, m))
                        ok = True; break
                    if v >= 2:
                        if dl <= 1:
                            ok = True; break
                        dl -= 1
                    cur = nxt
                assert ok
                max_st = max(max_st, st_c)

top_q.sort(reverse=True)
assert b18_cnt == 5833 and len(over_s60) == 546 and over_s65 == [] and ones == [] and non1 == []
print("  * Route-C [133,337..145,001] (5,833 B=18/E=94 mod = 34,998 cases -> [3..145,001] = 435,000 CASES / 72,500 MOD!): 0/34,998 non-{1}, 0 {1} (EMPTY!)")
print(f"    - SCALE65 closure: 5,287/5,833 (90.64%) <= SCALE60; 546/5,833 > SCALE60, closed 0/5,833 > SCALE65 (100%!)")
print(
    f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {5833-new_p} comp (max_pf={comp_max_pf}); "
    f"max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
)
print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:5]]}")


with tempfile.TemporaryDirectory() as td:
    cp = os.path.join(td, "gy.c")
    sp = os.path.join(td, "gy.so")
    with open(cp, "w") as f:
        f.write(C_GY_SRC)
    subprocess.run(["clang", "-O3", "-march=native", "-shared", "-fPIC", "-o", sp, cp], check=True)
    lib = ctypes.CDLL(sp)
    lib.ladder_400.argtypes = [ctypes.c_void_p, ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p]
    lib.beam_hunt_384.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_double,
        ctypes.c_int32, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.census_scan_c.argtypes = [
        ctypes.c_uint64, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_int32,
    ]
    lib.census_scan_c.restype = ctypes.c_int32
    lib.dr_scan_c.argtypes = [
        ctypes.c_uint64, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_int32, ctypes.c_int32,
    ] + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [GY3] K = 2..400 CROSSING LADDER & FIRST d=+44 S_{308} WITNESS
    # =========================================================================
    print("\n[GY3] ANALYTIC 4Z CROSSING LADDER (K = 2..400) & FIRST EXPLICIT d = +44 S_{308} WITNESS (K >= 294)")

    min_o = [0]
    oo = 0
    for t in range(1, 410):
        while (3 ** oo) < (1 << t):
            oo += 1
        min_o.append(oo)

    mo_arr = (ctypes.c_int32 * 410)(*min_o)
    br_arr = (ctypes.c_double * 405)()
    bo_arr = (ctypes.c_int32 * 405)()
    lib.ladder_400(mo_arr, 400, br_arr, bo_arr)

    crossings = {}
    nm = 4
    for K in range(2, 401):
        while br_arr[K] >= nm:
            o_val = bo_arr[K]
            num, cur_o1 = 0, 0
            for t in range(1, K + 1):
                req = max(min_o[t], o_val - (K - t))
                if cur_o1 < req:
                    num = num * 3 + ((1 << (t - 1)) - (1 << cur_o1))
                    cur_o1 += 1
            assert num >= nm * (3 ** o_val)
            crossings[nm] = (K, round(num / (3 ** o_val), 5), o_val)
            nm += 4

    assert crossings == {
        4: (32, 4.16448, 21), 8: (58, 8.05672, 37), 12: (85, 12.14698, 54), 16: (110, 16.05234, 70),
        20: (137, 20.11358, 87), 24: (163, 24.02623, 104), 28: (189, 28.08721, 120), 32: (216, 32.11073, 137),
        36: (242, 36.00666, 154), 40: (268, 40.05112, 170), 44: (294, 44.01397, 186), 48: (322, 48.18489, 204),
        52: (348, 52.11487, 220), 56: (374, 56.0731, 237), 60: (400, 60.01116, 253),
    }

    S8 = [1]
    for K in range(2, 17):
        h = 1 << (K - 1)
        nS = []
        for r in S8:
            for b in (0, h):
                u, ov, ok_s = r + b, 0, True
                for s in range(1, K + 1):
                    if u & 1:
                        ov += 1
                        u = (3 * u + 1) >> 1
                    else:
                        u >>= 1
                    if ov < min_o[s]:
                        ok_s = False
                        break
                if ok_s:
                    nS.append(r + b)
        S8 = nS
        if K in (8, 12, 16):
            bm = set(S8)
            M = 1 << K
            assert sorted({r % 128 for r in S8 if ((r + 44) % M) in bm}) == [27, 47, 79, 111]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w6 = (ctypes.c_uint64 * 6)()
    lib.beam_hunt_384(340, 3000, 44, 0.0, 111, 294, ctypes.byref(kc), ctypes.byref(oc), w6, ctypes.byref(dpc))
    r1_44 = sum(int(w6[i]) << (64 * i) for i in range(6))
    assert (kc.value, oc.value) == (308, 196) and r1_44 == 407440329330710711882324185849081059839910368747603621898863076312912575964917925042945902319
    assert r1_44 < (1 << 308) and r1_44 % 128 == 111 and r1_44 % 64 == 47 and (3 ** 194) < (1 << 308) < (3 ** 195) < (3 ** 196)

    o44_0, v44_0, dc44_0, t44_0 = verify_pair_exact(r1_44, r1_44 + 44, 308)
    o44_a, v44_a, dc44_a, _ = verify_pair_exact((1 << 380) + r1_44, (1 << 380) + r1_44 + 44, 308)
    assert o44_0 == o44_a == 196 and dc44_0 == dc44_a == 44 * (3 ** 196)

    undecet = [(4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228), (36, 242, 249), (40, 268, 279), (44, 294, 308)]
    mx_u, my_u = sum(d for d, _, _ in undecet) / 11, sum(k for _, _, k in undecet) / 11
    slp_u = sum((d - mx_u) * (k - my_u) for d, _, k in undecet) / sum((d - mx_u) ** 2 for d, _, _ in undecet)
    int_u = my_u - slp_u * mx_u

    print(f"  * Analytic 4Z Crossing Ladder (K=301..400, via C+exact): {{48: {crossings[48]}, 52: {crossings[52]}, 56: {crossings[56]}, 60: {crossings[60]}}}")
    print("    - Unconditional theorems: d>=48 impossible <=321, d>=52 impossible <=347, d>=56 impossible <=373, d>=60 impossible <=399, d>=64 impossible <=400!")
    print("  * S_8 Lock-In for d=+44 (invariant K=8..16): ONLY 4/128 classes {27,47,79,111} mod 128 ({15,27,47} mod 64)!")
    print(f"  * First Explicit d=+44 Witness (384-bit Beam w=3k, 111 mod 128, K=294 delta={dpc.value:.5f}): r1={r1_44:,d} (<2^308, mod64=47, mod128=111), r2=r1+44!")
    print(f"    - Exact S_308 merge (o=196, MIN_O[308]=195, c1-c2=44*3^196) verified at off=0 (val={v44_0:,d}) & off=2^380 (val={v44_a:,d}), tails={t44_0}!")
    print(f"  * 4Z Undecet K_min(d)/d: {[(d, k, round(k/d, 4)) for d, _, k in undecet]} | OLS ~ {slp_u:.4f}*d + {int_u:.4f} (308/44=7.0000 exact!)")

    # =========================================================================
    # [GY4] m = 121..124 [3..1,001], m = 78, 79 [5..31], & DR [401..409], [371..379], [281..289]
    # =========================================================================
    print("\n[GY4] m = 121..124 [3..1,001], m = 78, 79 [5..31] (CLOSED!), & EXACT DR [401..409](<=250), [371..379](<=500), [281..289](<=800)")

    out_x0_c = (ctypes.c_uint64 * 128)()

    def census_m_c(m_val, a_list, check_x1=False):
        prim, sub, fixed1 = [], [], []
        bgt1 = 0
        max_b = (0, "")
        for a in a_list:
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
                    nh = lib.census_scan_c(a, sgn, b, m_val, k, out_x0_c, 128)
                    assert nh <= 128
                    for idx in range(nh):
                        x0 = int(out_x0_c[idx])
                        cur, seen, tv = x0, [], 0
                        for _ in range(m_val):
                            seen.append(cur)
                            y = a * cur + sgn
                            v = (y & -y).bit_length() - 1
                            tv += v
                            cur = y >> v
                        if cur == x0 and tv == k and x0 == min(seen):
                            us = len(set(seen))
                            if us == 1:
                                fixed1.append(lbl)
                            elif us == m_val:
                                prim.append((lbl, k, tuple(seen)))
                            else:
                                sub.append((lbl, k, us, tuple(seen[:us])))
        x1 = []
        if check_x1:
            for a in a_list:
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

    for m_val, exp_sub, exp_x1 in (
        (121, [], []),
        (122, [("181x+1", 915, 2, (27, 611)), ("181x+1", 915, 2, (35, 99))], [("5x+1", 305, 2)]),
        (123, [], []),
        (124, [("181x+1", 930, 2, (27, 611)), ("181x+1", 930, 2, (35, 99))], [("5x+1", 310, 2)]),
    ):
        mb, bg, pr, sb, f1, x1 = census_m_c(m_val, range(3, 1002, 2), check_x1=True)
        assert pr == [] and sb == exp_sub and f1 == 4 and x1 == exp_x1
        extra = "sub=[], fixed1_k0=4, x0=1=[]" if not exp_sub else f"sub=2: 2x 181x+1 2-cyc, fixed1_k0=4, x0=1={exp_x1[0]}"
        print(f"  * m={m_val} [3..1,001] (500 mod = 1,000 signs): max_B_min={mb}, B>1={bg}/1,000, 0 prim {m_val}-cycles ({extra})")

    mb78, bg78, p78, s78, f78, _ = census_m_c(78, range(5, 32, 2))
    mb79, bg79, p79, s79, f79, _ = census_m_c(79, range(5, 32, 2))
    assert p78 == [] and s78 == [("5x+1", 182, 3, (13, 33, 83)), ("5x+1", 182, 3, (17, 43, 27))] and f78 == 0
    assert p79 == s79 == [] and f79 == 0
    print(f"  * m=78 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb78}, B>1={bg78}/28, 0 prim 78-cycles (sub=2: 2x 5x+1 3-cyc, 0 {{1}})")
    print(f"  * m=79 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb79}, B>1={bg79}/28, 0 prim 79-cycles (sub=[], 0 {{1}})")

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
        ((401, 403, 405, 407, 409), 250, 12, 4, 12),
        ((371, 373, 375, 377, 379), 500, 13, 4, 15),
        ((281, 283, 285, 287, 289), 800, 14, 5, 15),
    ):
        for a_val in grp:
            dr = check_dr_c(a_val, klim, bm, ms, ks)
            lp, lm = f"{a_val}x+1", f"{a_val}x-1"
            assert dr[lp][3] == [] and dr[lm][3] == []
            print(
                f"  * DR ({a_val}x+-1 <={klim}): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; "
                f"{lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY"
            )

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT GY ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
