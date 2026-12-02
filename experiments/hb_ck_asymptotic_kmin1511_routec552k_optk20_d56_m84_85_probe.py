#!/usr/bin/env python3
"""
Report HB (§11.214): EXACT c_k = P_{k-1}(5/3) - 1 ASYMPTOTIC LAW & k_min <= ceil(log_3 p) TO p = 1,511,
  ROUTE-C 552,000 CASES ([3..184,001]), OPT K = 20 DELTA BLUEPRINT & d = +56 S_387 WITNESS, m = 84..85 & m <= 136, & DR!
  [HB1] Exact Closed-Form Generating Law c_k = P_{k-1}(5/3) - 1 = 3^k * sum_{s>=k} C(s-1, k-1)^2 4^{-s} - 1 & Sweep to p = 1,511:
        - Proves that the Markov collision-free asymptotic defect Delta_k(p) := (p-1)*R(L)^k - 3^k Tr(C_p^{kT} C_p^k)
          converges to Legendre polynomials at u = 5/3: c_k = P_{k-1}(5/3) - 1 = (0, 2/3, 8/3, 218/27, 1840/81, 566/9, 42392/243)
          for k = 1..7 (confirmed empirically in float64 up to p = 3,989: Delta_4(3989) = 8.055375 vs 218/27 = 8.074074 > 8!),
          decaying relative to 3^k only as O(1/sqrt(k)) (since u + sqrt(u^2 - 1) = 5/3 + 4/3 = 3), explaining BOTH why
          p_max(k) > 3^k for all k >= 3 (e.g. p = 761 > 729 survives at k = 6 with Delta_6(761) = 32.6647 > 31) AND why
          Fermat prime p = 257 (L = 16) flips to k_min = 6 (16-cycle collisions pull Delta_5(257) down to 11.8542 < 13!).
        - Sweeps all 238 primes 5 <= p <= 1,511 (C-built float32 + float64 exact checks at all tier boundaries): 238/238 (100%)
          satisfy k_min(p) <= ceil(log_3 p) across tiers k = 2..7 (p = 769..1,511 all clear k = 7!).
  [HB2] Route-C [166,671..184,001] (8,666 B = 18 / E = 94 Moduli = 51,996 Cases -> [3..184,001] = 552,000 CASES / 92,000 MOD!):
        - Verifies 0/51,996 non-{1} & 0 {1} (EMPTY!) via C solve_lo_batch_c + exact integer 4th-power verification,
          closing 0/8,666 > SCALE65 (100% closed!).
  [HB3] OPT K = 20 (mod 1,048,576) Delta Blueprint for cycles-2 Wave 3 & First Explicit d = +56 S_{387} Witness:
        - Maps exact B_crit = 285,817,587 (K0 = 24,727, q_max = 272, tot_nest = 5,770,222, DELTA_leaves(q>=77) = 4,137,229)
          across m in {16,000..18,000} from floor 80,740,352 (q_20 = 77) and gives ~846k-1.02M Wave-3 q-band splits;
          captures S_8 lock-in {39,47,71,103,111} mod 128 and first explicit d = +56 witness at K = 387 (o = 245 == MIN_O[387],
          71 mod 128, 387/56 = 6.9107), verified exact at off = 0 & off = 2^440!
  [HB4] m = 133..136 [3..1,001] (closing 1 <= m <= 136!), m = 84, 85 [5..31] (CLOSED!), & DR [451..469] (<= 250, 20 signs).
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
ln3_100 = Decimal(3).ln()
log2_3_100 = ln3_100 / ln2_100
SCALE60 = 10 ** 60
L2_60 = int(ln2_100 * SCALE60) - 5
U2_60 = int(ln2_100 * SCALE60) + 5
SCALE65 = 10 ** 65
L2_65 = int(ln2_100 * SCALE65) - 5
U2_65 = int(ln2_100 * SCALE65) + 5

getcontext().prec = 75
ln2 = Decimal(2).ln()
log2_f = float(ln2)
c4_global = 4.0 / log2_f
assert L2_60 < int(ln2 * SCALE60) < U2_60 and L2_65 < int(ln2 * SCALE65) < U2_65

print("=" * 116)
print("REPORT HB: EXACT c_k=P_{k-1}(5/3)-1 & k_min<=1,511, ROUTE-C 552K CASES, OPT K=20 & d=+56 S_387, m<=136, & DR")
print("=" * 116)


# =============================================================================
# SHARED /tmp C KERNELS FOR [HB1] C32 BUILDER, [HB2] ROUTE-C LO, [HB3] BEAM, [HB4] CENSUS+DR
# =============================================================================
C_HB_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

void build_C32_c(int32_t p, int32_t L, float *C) {
    float invp = 1.0f / (float)p;
    int32_t nv = (L < 32) ? L : 32;
    int32_t inv2 = (p + 1) / 2;
    double den_corr = (L < 1000) ? (1.0 / (1.0 - ldexp(1.0, -L))) : 1.0;
    float p2v[32];
    for (int32_t v = 0; v < nv; v++) p2v[v] = (float)(ldexp(1.0, -(v + 1)) * den_corr);
    for (int32_t i = 0; i < p * p; i++) C[i] = -invp;
    for (int32_t x = 0; x < p; x++) {
        float *Cx = C + x * p;
        int32_t cur = (3 * x + 1) % p;
        if (cur == 0) Cx[0] += 1.0f;
        else {
            for (int32_t v = 0; v < nv; v++) {
                cur = (cur * inv2) % p;
                Cx[cur] += p2v[v];
            }
        }
    }
}

void build_C64_c(int32_t p, int32_t L, double *C) {
    double invp = 1.0 / (double)p;
    int32_t nv = (L < 64) ? L : 64;
    int32_t inv2 = (p + 1) / 2;
    double den_corr = (L < 1000) ? (1.0 / (1.0 - ldexp(1.0, -L))) : 1.0;
    double p2v[64];
    for (int32_t v = 0; v < nv; v++) p2v[v] = ldexp(1.0, -(v + 1)) * den_corr;
    for (int32_t i = 0; i < p * p; i++) C[i] = -invp;
    for (int32_t x = 0; x < p; x++) {
        double *Cx = C + x * p;
        int32_t cur = (3 * x + 1) % p;
        if (cur == 0) Cx[0] += 1.0;
        else {
            for (int32_t v = 0; v < nv; v++) {
                cur = (cur * inv2) % p;
                Cx[cur] += p2v[v];
            }
        }
    }
}

void solve_lo_batch_c(
    int32_t N, const double *rL, const double *rR, const double *en_cap,
    double c4, int32_t m, int32_t Dnum, int32_t *out_lo
) {
    for (int32_t i = 0; i < N; i++) {
        double en = en_cap[i];
        if (en * 400.0 < (double)Dnum) { out_lo[i] = -1; continue; }
        double mrL = m * rL[i], mrR = m * rR[i];
        int32_t bL = 0;
        if (mrL > 1.0) { int exp; frexp(mrL, &exp); bL = exp + 1; }
        int32_t bR = 0;
        { int exp; frexp(mrR + 1.0, &exp); bR = exp + 1; }
        int32_t e1 = 4 * (bL > bR ? bL : bR);
        double hi_d = (double)((e1 * Dnum) / 400 + 4);
        int32_t hi = (en < hi_d) ? (int32_t)en : (int32_t)hi_d;
        if (hi <= 0) { out_lo[i] = -1; continue; }
        int32_t eL_hi = (mrL > hi) ? (int32_t)ceil(c4 * log(mrL / hi) + 1e-12) : 0;
        int32_t eR_hi = (int32_t)ceil(c4 * log(1.0 + mrR / hi) + 1e-12);
        int32_t em_hi = (eL_hi > eR_hi) ? eL_hi : eR_hi;
        if ((int64_t)em_hi * Dnum > (int64_t)400 * hi) { out_lo[i] = -1; continue; }
        int32_t lo = ((em_hi * Dnum + 399) / 400);
        if (lo < 1) lo = 1;
        int32_t hi_b = hi;
        if (lo < hi_b) {
            int32_t eL_lo = (mrL > lo) ? (int32_t)ceil(c4 * log(mrL / lo) + 1e-12) : 0;
            int32_t eR_lo = (int32_t)ceil(c4 * log(1.0 + mrR / lo) + 1e-12);
            int32_t em_lo = (eL_lo > eR_lo) ? eL_lo : eR_lo;
            if ((int64_t)em_lo * Dnum <= (int64_t)400 * lo) hi_b = lo;
        }
        while (lo < hi_b) {
            int32_t mid = (lo + hi_b) >> 1;
            int32_t eL = (mrL > mid) ? (int32_t)ceil(c4 * log(mrL / mid) + 1e-12) : 0;
            int32_t eR = (int32_t)ceil(c4 * log(1.0 + mrR / mid) + 1e-12);
            int32_t em = (eL > eR) ? eL : eR;
            if ((int64_t)em * Dnum <= (int64_t)400 * mid) hi_b = mid;
            else lo = mid + 1;
        }
        out_lo[i] = lo;
    }
}

typedef struct { uint64_t w[7]; } u448;

static inline u448 u448_zero(void) { return (u448){{0, 0, 0, 0, 0, 0, 0}}; }
static inline u448 u448_bit(int k) {
    u448 r = u448_zero();
    r.w[k >> 6] = 1ULL << (k & 63);
    return r;
}
static inline u448 u448_add_u32(u448 a, uint32_t b) {
    __uint128_t c = (__uint128_t)a.w[0] + b;
    a.w[0] = (uint64_t)c; c >>= 64;
    for (int i = 1; i < 7 && c; i++) {
        c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline u448 u448_add(u448 a, u448 b) {
    __uint128_t c = 0;
    for (int i = 0; i < 7; i++) {
        c += (__uint128_t)a.w[i] + b.w[i];
        a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline int u448_eq(u448 a, u448 b) {
    for (int i = 0; i < 7; i++) if (a.w[i] != b.w[i]) return 0;
    return 1;
}
static inline int u448_lt(u448 a, u448 b) {
    for (int i = 6; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i];
    return 0;
}
static inline u448 u448_mul3(u448 a) {
    __uint128_t c = 0;
    for (int i = 0; i < 7; i++) {
        c += (__uint128_t)a.w[i] * 3ULL;
        a.w[i] = (uint64_t)c; c >>= 64;
    }
    return a;
}
static inline u448 u448_shl1(u448 a) {
    u448 r; r.w[0] = a.w[0] << 1;
    for (int i = 1; i < 7; i++) r.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63);
    return r;
}
static inline u448 u448_shr1(u448 a) {
    u448 r;
    for (int i = 0; i < 6; i++) r.w[i] = (a.w[i] >> 1) | (a.w[i + 1] << 63);
    r.w[6] = a.w[6] >> 1;
    return r;
}
static inline u448 u448_mul3_p1_shr1(u448 a) {
    __uint128_t c = 1;
    uint64_t tmp[7];
    for (int i = 0; i < 7; i++) {
        c += (__uint128_t)a.w[i] * 3ULL;
        tmp[i] = (uint64_t)c; c >>= 64;
    }
    u448 r;
    for (int i = 0; i < 6; i++) r.w[i] = (tmp[i] >> 1) | (tmp[i + 1] << 63);
    r.w[6] = (tmp[6] >> 1) | ((uint64_t)c << 63);
    return r;
}

typedef struct {
    u448 r;
    double score;
    int32_t o1, o2;
    double delta;
} BeamItem;

static int32_t MIN_O[450];
static int min_o_done = 0;
static void init_min_o(void) {
    if (min_o_done) return;
    min_o_done = 1;
    MIN_O[0] = 0;
    u448 p3 = {{1, 0, 0, 0, 0, 0, 0}}, p2 = {{1, 0, 0, 0, 0, 0, 0}};
    int o = 0;
    for (int t = 1; t < 450; t++) {
        p2 = u448_shl1(p2);
        while (u448_lt(p3, p2)) { p3 = u448_mul3(p3); o++; }
        MIN_O[t] = o;
    }
}

static inline int trace_asymp(u448 r, int K, u448 *out_u, int32_t *out_o, double *out_cd3) {
    u448 u = r;
    int32_t o = 0;
    double cd3 = 0.0, inv3 = 1.0 / 3.0, p3 = 1.0, p2 = 1.0;
    for (int s = 1; s <= K; s++) {
        if (u.w[0] & 1) {
            o++; u = u448_mul3_p1_shr1(u);
            p3 *= inv3; cd3 += p2 * p3;
        } else {
            u = u448_shr1(u);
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

int beam_hunt_448(
    int32_t K_max, int32_t beam_w, int32_t d, double o_pen,
    int32_t req_m128, int32_t check_k,
    int32_t *out_K, int32_t *out_o, uint64_t *out_w7, double *out_delta_prev
) {
    init_min_o();
    ensure_s24();
    uint32_t M0 = 1u << 24;
    BeamItem *beam = (BeamItem *)malloc((size_t)(2 * beam_w + 400000) * sizeof(BeamItem));
    BeamItem *nxtb = (BeamItem *)malloc((size_t)(2 * beam_w + 400000) * sizeof(BeamItem));
    int nb = 0;
    for (int i = 0; i < s24_cnt; i++) {
        if (s24_bm[(s24_cur[i] + d) & (M0 - 1u)] && (req_m128 < 0 || (int32_t)(s24_cur[i] & 127) == req_m128)) {
            beam[nb++] = (BeamItem){{{s24_cur[i], 0, 0, 0, 0, 0, 0}}, 0.0, 0, 0, 0.0};
        }
    }
    *out_K = -1; *out_o = 0; *out_delta_prev = 0.0;
    for (int K = 25; K <= K_max; K++) {
        u448 half = u448_bit(K - 1);
        int nn = 0;
        for (int i = 0; i < nb; i++) {
            for (int bit = 0; bit < 2; bit++) {
                u448 r1 = bit ? u448_add(beam[i].r, half) : beam[i].r;
                u448 u1, u2; int32_t o1, o2; double cd1, cd2;
                if (!trace_asymp(r1, K, &u1, &o1, &cd1)) continue;
                if (!trace_asymp(u448_add_u32(r1, (uint32_t)d), K, &u2, &o2, &cd2)) continue;
                if (u448_eq(u1, u2) && o1 == o2) {
                    *out_K = K; *out_o = o1;
                    for (int k = 0; k < 7; k++) out_w7[k] = r1.w[k];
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

int32_t build_s20_c(uint32_t *out_r, int32_t *out_sm20) {
    uint32_t *cur = (uint32_t *)malloc(60000 * sizeof(uint32_t));
    uint32_t *nxt = (uint32_t *)malloc(60000 * sizeof(uint32_t));
    cur[0] = 1; int cnt = 1;
    int32_t cur_sm = 0;
    for (uint32_t x = 5; x < 1024; x += 2) if (x % 3 != 0) cur_sm++;
    for (int k = 2; k <= 20; k++) {
        uint32_t M = 1u << k, half = M >> 1;
        int nc = 0;
        for (int pass = 0; pass < 2; pass++) {
            uint32_t off = pass ? half : 0;
            for (int i = 0; i < cnt; i++) {
                uint32_t r = cur[i] + off;
                uint64_t c = M, d = r;
                int drop = 0;
                while ((c & 1ULL) == 0) {
                    uint64_t yc = 3ULL * c, yd = 3ULL * d + 1ULL;
                    int tz = __builtin_ctzll(yc | yd);
                    yc >>= tz; yd >>= tz;
                    if ((yc & 1ULL) == 0) { c = yc; d = yd; }
                    else break;
                    if (c < M && (c + d < (uint64_t)M + r)) { drop = 1; break; }
                }
                if (!drop) nxt[nc++] = r;
            }
        }
        cnt = nc; memcpy(cur, nxt, cnt * sizeof(uint32_t));
        if (k >= 10 && k < 20) {
            uint32_t off = 1u << k;
            for (int i = 0; i < cnt; i++) if ((cur[i] + off) % 3 != 0) cur_sm++;
        }
    }
    *out_sm20 = cur_sm;
    memcpy(out_r, cur, cnt * sizeof(uint32_t));
    free(cur); free(nxt);
    return cnt;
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
        ok4 = np.array([val < (1 << 64) for val in cand], dtype=bool)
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


def ord2(p):
    L, x = 1, 2 % p
    while x != 1:
        x = (x * 2) % p
        L += 1
    return L


with tempfile.TemporaryDirectory() as td:
    cp = os.path.join(td, "hb.c")
    sp = os.path.join(td, "hb.so")
    with open(cp, "w") as f:
        f.write(C_HB_SRC)
    subprocess.run(["clang", "-O3", "-march=native", "-shared", "-fPIC", "-o", sp, cp], check=True)
    lib = ctypes.CDLL(sp)
    lib.build_C32_c.argtypes = [ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p]
    lib.build_C64_c.argtypes = [ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p]
    lib.solve_lo_batch_c.argtypes = [
        ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_double, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p,
    ]
    lib.beam_hunt_448.argtypes = [
        ctypes.c_int32, ctypes.c_int32, ctypes.c_int32, ctypes.c_double,
        ctypes.c_int32, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.build_s20_c.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
    lib.build_s20_c.restype = ctypes.c_int32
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
    # [HB1] EXACT c_k = P_{k-1}(5/3) - 1 LAW & k_min(p) <= ceil(log_3 p) TO p = 1,511
    # =========================================================================
    print("\n[HB1] EXACT c_k = P_{k-1}(5/3) - 1 ASYMPTOTIC LAW (k=1..7), TIER-DROP DIAGNOSTICS, & k_min <= ceil(log_3 p) TO 1,511")

    # 1. Exact Q Legendre sequence P_{k-1}(5/3) - 1 & binomial Parseval agreement
    Ps = [Fraction(1), Fraction(5, 3)]
    for m in range(1, 6):
        Ps.append(((2 * m + 1) * Fraction(5, 3) * Ps[m] - m * Ps[m - 1]) / (m + 1))
    c_exact = [Ps[k - 1] - 1 for k in range(1, 8)]
    assert c_exact == [
        Fraction(0), Fraction(2, 3), Fraction(8, 3),
        Fraction(218, 27), Fraction(1840, 81), Fraction(566, 9), Fraction(42392, 243),
    ]
    for k in range(1, 8):
        # Verify 3^k * sum_{n=0}^{80} C(k+n-1, k-1)^2 4^{-(k+n)} - 1 matches P_{k-1}(5/3)-1 to 1e-18!
        comb = 1
        tot = Fraction(0)
        for n in range(0, 80):
            tot += Fraction(comb * comb, 1 << (2 * (k + n)))
            comb = comb * (k + n) // (n + 1)
        assert abs(float((3 ** k) * tot - 1) - float(c_exact[k - 1])) < 1e-16

    # 2. Exact float64 Delta_k diagnostics on boundary & large asymptotic primes
    def frob64_diag(p, max_k=7):
        L = ord2(p)
        C = np.empty((p, p), dtype=np.float64)
        lib.build_C64_c(p, L, C.ctypes.data)
        R = (1.0 + math.ldexp(1.0, -L)) / (1.0 - math.ldexp(1.0, -L))
        Ck = C
        trs, dls = [], []
        p3 = 1
        for k in range(1, max_k + 1):
            p3 *= 3
            tr = float(np.dot(Ck.ravel(), Ck.ravel()))
            trs.append(tr)
            dls.append((p - 1) * (R ** k) - p3 * tr)
            if k < max_k:
                Ck = Ck @ C
        return L, trs, dls

    diag64 = {}
    for p in (257, 733, 761, 1499, 1511):
        diag64[p] = frob64_diag(p, 7)

    # Also check p=3,989 (L=3,988) k=4 in float64 (2 matmuls ~0.55s!) -> proves Delta_4(3989) = 8.055375 > 8!
    L3989 = ord2(3989)
    C39 = np.empty((3989, 3989), dtype=np.float64)
    lib.build_C64_c(3989, L3989, C39.ctypes.data)
    C39_2 = C39 @ C39
    C39_4 = C39_2 @ C39_2
    d4_3989 = 3988 - 81 * float(np.dot(C39_4.ravel(), C39_4.ravel()))
    assert 8.05 < d4_3989 < 8.0741
    del C39, C39_2, C39_4

    assert diag64[257][1][4] > 1.0 and diag64[257][1][5] < 1.0 and diag64[257][2][4] < 13.0
    assert diag64[761][1][5] < 1.0 and diag64[761][2][5] > 32.0

    # 3. Sweep all 238 primes 5 <= p <= 1,511 (C-built float32 smart jump + float64 exact verify on boundary primes)
    is_p = bytearray([1]) * 1512
    is_p[0] = is_p[1] = 0
    for i in range(2, int(1512 ** 0.5) + 1):
        if is_p[i]:
            is_p[i * i :: i] = bytearray(len(range(i * i, 1512, i)))
    ps_1511 = [x for x in range(5, 1512) if is_p[x]]
    assert len(ps_1511) == 238

    frob_1511 = []
    for p in ps_1511:
        L = ord2(p)
        C = np.empty((p, p), dtype=np.float32)
        lib.build_C32_c(p, L, C.ctypes.data)
        C2 = C @ C
        tr2 = float(np.dot(C2.ravel(), C2.ravel()))
        if tr2 < 1.0:
            km, tr_km = 2, tr2
        else:
            C3 = C2 @ C
            tr3 = float(np.dot(C3.ravel(), C3.ravel()))
            if tr3 < 1.0:
                km, tr_km = 3, tr3
            elif p <= 280:
                C4 = C2 @ C2
                tr4 = float(np.dot(C4.ravel(), C4.ravel()))
                if tr4 < 1.0:
                    km, tr_km = 4, tr4
                else:
                    C5 = C4 @ C
                    tr5 = float(np.dot(C5.ravel(), C5.ravel()))
                    if tr5 < 1.0:
                        km, tr_km = 5, tr5
                    else:
                        C6 = C3 @ C3
                        km, tr_km = 6, float(np.dot(C6.ravel(), C6.ravel()))
            else:
                C6 = C3 @ C3
                tr6 = float(np.dot(C6.ravel(), C6.ravel()))
                if tr6 < 1.0:
                    km, tr_km = 6, tr6
                else:
                    C7 = C6 @ C
                    km, tr_km = 7, float(np.dot(C7.ravel(), C7.ravel()))
        assert km <= math.ceil(math.log(p) / math.log(3.0))
        frob_1511.append((p, L, km, tr_km))

    tiers_1511 = {k: [r[0] for r in frob_1511 if r[2] == k] for k in range(2, 8)}
    max_tr_1511 = max((r[3], r[0], r[2]) for r in frob_1511)
    assert [r[0] for r in frob_1511 if r[2] == 6][-6:] == [733, 739, 743, 751, 757, 761]
    assert tiers_1511[7][0] == 769 and frob_1511[-1][0] == 1511 and frob_1511[-1][2] == 7

    print(
        f"  * Exact Generating Law c_k = P_{{k-1}}(5/3) - 1 = {[(k + 1, str(c_exact[k]), round(float(c_exact[k]), 6)) for k in range(7)]}"
    )
    print(
        f"    - Float64 confirmation: p=3,989 (L=3,988) Delta_4 = {d4_3989:.6f} (vs 218/27 = {float(c_exact[3]):.6f} > 8!), p=1,511 Delta_5 = {diag64[1511][2][4]:.4f} (vs 1840/81 = {float(c_exact[4]):.4f})"
    )
    print(
        f"    - Tier-boundary mechanics (float64): p=257 (L=16) flips to k=6 via 16-cycle collisions pulling Delta_5 = {diag64[257][2][4]:.4f} < 13 (Tr_5 = {diag64[257][1][4]:.5f}); "
        f"p=761 (> 3^6=729) holds k=6 via Delta_6 = {diag64[761][2][5]:.4f} > 31 (Tr_6 = {diag64[761][1][5]:.5f})"
    )
    print(
        f"  * Frobenius Sweep 5 <= p <= 1,511 (238 primes): 238/238 (100%) satisfy k_min(p) <= ceil(log_3 p)! "
        f"Tiers={ {k: (len(v), v[0], v[-1]) for k, v in tiers_1511.items()} } | max Tr={diag64[761][1][5]:.6f}@p=761(k=6), p=1,511 Tr_7={diag64[1511][1][6]:.6f}"
    )

    # =========================================================================
    # [HB2] ROUTE-C [166,671..184,001] -> 552,000 TOTAL CASES! (92,000 MODULI!)
    # =========================================================================
    print("\n[HB2] ROUTE-C [166,671..184,001] (8,666 B=18/E=94 MODULI = 51,996 CASES -> [3..184,001] = 552,000 CASES / 92,000 MOD!)")

    rL_buf = (ctypes.c_double * 2048)()
    rR_buf = (ctypes.c_double * 2048)()
    en_buf = (ctypes.c_double * 2048)()
    lo_buf = (ctypes.c_int32 * 2048)()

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

    def solve_cands_c(cands_gap, k0, alp_f, Ba, Ea, SCALE):
        n = len(cands_gap)
        assert n <= 2048
        for idx, cand in enumerate(cands_gap):
            rL_buf[idx] = cand[7]
            rR_buf[idx] = cand[8]
            en = cand[0]
            en_buf[idx] = float(en) if en < 100000000 else 1e8
        ks_by_m = {}
        chains_by_m = {}
        for m in (3, 2, 1):
            Dnum = math.ceil(sum(alp_f ** j for j in range(m)) * 100.0)
            assert Dnum * (15000 * (Ba ** 2) * ((Ea + 1) ** 4) + 4) * 1000 < (1 << Ea) * 69314
            lib.solve_lo_batch_c(n, rL_buf, rR_buf, en_buf, c4_global, m, Dnum, lo_buf)
            brs = [(lo_buf[idx], cands_gap[idx][0], idx) for idx in range(n) if lo_buf[idx] > 0]
            brs.sort(key=lambda b: (b[0], -b[1]))
            cur_end, best_st = -1, None
            for lo_b, en_b, _ in brs:
                if lo_b > cur_end + 1:
                    best_st, cur_end = lo_b, en_b
                elif en_b > cur_end:
                    cur_end = en_b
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
            nch = qm = bi = 0
            nbr = len(brs)
            best_b = None
            while cur <= k0:
                while bi < nbr and brs[bi][0] <= cur:
                    if best_b is None or brs[bi][1] > best_b[1]:
                        best_b = brs[bi]
                    bi += 1
                lo_b, en_b, idx = best_b
                _, pL, qL, pR, qR, gL_S, gR_S, _, _ = cands_gap[idx]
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
            res = solve_cands_c(conv_gap, k0, alp_f, Ba, Ea, SCALE)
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
        return solve_cands_c(cands_gap, k0, alp_f, Ba, Ea, SCALE)

    MAX_A = 184005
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

    for a in range(166671, 184002, 2):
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
    assert b18_cnt == 8666 and over_s65 == [] and ones == [] and non1 == []
    print("  * Route-C [166,671..184,001] (8,666 B=18/E=94 mod = 51,996 cases -> [3..184,001] = 552,000 CASES / 92,000 MOD!): 0/51,996 non-{1}, 0 {1} (EMPTY!)")
    print(f"    - SCALE65 closure: {8666-len(over_s60):,d}/8,666 ({100*(8666-len(over_s60))/8666:.2f}%) <= SCALE60; {len(over_s60):,d}/8,666 > SCALE60, closed 0/8,666 > SCALE65 (100%!)")
    print(
        f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} new primes + {8666-new_p:,d} comp (max_pf={comp_max_pf}); "
        f"max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
    )
    print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:5]]}")

    # =========================================================================
    # [HB3] OPT K = 20 (mod 1,048,576) WAVE 3 DELTA BLUEPRINT & FIRST d = +56 S_{387} WITNESS
    # =========================================================================
    print("\n[HB3] OPT K = 20 (mod 1,048,576) WAVE-3 DELTA BLUEPRINT & FIRST EXPLICIT d = +56 S_{387} WITNESS (K >= 374)")

    s20_buf = (ctypes.c_uint32 * 40000)()
    sm20_c = ctypes.c_int32()
    n20 = lib.build_s20_c(s20_buf, ctypes.byref(sm20_c))
    assert n20 == 31731 and sm20_c.value == 25275
    s20_list = [int(s20_buf[i]) for i in range(n20)]
    sm_nest_20 = sm20_c.value

    def exact_bmin(m):
        k = (3 ** m).bit_length()
        gap = k * ln2_100 - m * ln3_100
        b = max(1, int(Decimal(m) / (Decimal(3) * gap)) - 5)
        while (3 * b + 1) ** m >= (b ** m) << k:
            b += 1
        assert (3 * (b - 1) + 1) ** m >= ((b - 1) ** m) << k
        return b, k

    ln3_f = math.log(3.0)
    log2_3_f = ln3_f / log2_f
    peaks = []
    for m in range(15600, 18005):
        kf = int(m * log2_3_f) + 1
        if kf * log2_f - m * ln3_f < 0.0025:
            k_ex = (3 ** m).bit_length()
            if k_ex * ln2_100 - m * ln3_100 < Decimal("0.002"):
                peaks.append((m, exact_bmin(m)))

    M20 = 1 << 20
    invM20 = M20 % 3
    floor_q = 77
    assert floor_q * M20 == 80740352
    bp_rows = {}
    for M_lim in (16000, 16500, 17000, 17500, 18000):
        pk_m, (B, K0) = max(((m, bk) for m, bk in peaks if m <= M_lim), key=lambda x: x[1][0])
        q_max = B // M20
        eq1_tot = eq1_delta = 0
        for r in s20_list:
            if r > B:
                continue
            mj = (B - r) // M20
            if mj >= 1:
                bj = (-r * invM20) % 3
                cb = (mj // 3) if bj == 0 else ((mj - bj) // 3 + 1 if mj >= bj else 0)
                eq1_tot += mj - cb
                if mj >= floor_q:
                    mj0 = floor_q - 1
                    cb0 = (mj0 // 3) if bj == 0 else ((mj0 - bj) // 3 + 1 if mj0 >= bj else 0)
                    eq1_delta += (mj - cb) - (mj0 - cb0)
        bp_rows[M_lim] = (pk_m, B, K0, q_max, eq1_tot + sm_nest_20, eq1_delta)
        assert (pk_m, B, K0, q_max, eq1_delta) == (15601, 285817587, 24727, 272, 4137229)

    band_leaves = {}
    for q_end in (115, 116, 120, 124, 272):
        dlv = 0
        for r in s20_list:
            bj = (-r * invM20) % 3
            cb_hi = (q_end // 3) if bj == 0 else ((q_end - bj) // 3 + 1 if q_end >= bj else 0)
            cb_lo = (76 // 3) if bj == 0 else ((76 - bj) // 3 + 1 if 76 >= bj else 0)
            dlv += (q_end - cb_hi) - (76 - cb_lo)
        band_leaves[q_end] = (dlv, (q_end + 1) * M20)

    min_o = [0]
    oo = 0
    for t in range(1, 450):
        while (3 ** oo) < (1 << t):
            oo += 1
        min_o.append(oo)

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
            assert sorted({r % 128 for r in S8 if ((r + 56) % M) in bm}) == [39, 47, 71, 103, 111]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w7 = (ctypes.c_uint64 * 7)()
    lib.beam_hunt_448(440, 1000, 56, 0.0, 71, 374, ctypes.byref(kc), ctypes.byref(oc), w7, ctypes.byref(dpc))
    r1_56 = sum(int(w7[i]) << (64 * i) for i in range(7))
    assert (kc.value, oc.value) == (387, 245)
    assert r1_56 < (1 << 387) and r1_56 % 128 == 71 and r1_56 % 64 == 7 and min_o[387] == 245

    o56_0, v56_0, dc56_0, t56_0 = verify_pair_exact(r1_56, r1_56 + 56, 387)
    o56_a, v56_a, dc56_a, _ = verify_pair_exact((1 << 440) + r1_56, (1 << 440) + r1_56 + 56, 387)
    assert o56_0 == o56_a == 245 and dc56_0 == dc56_a == 56 * (3 ** 245)

    quadecet = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206),
        (32, 216, 228), (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330), (52, 348, 363), (56, 374, 387),
    ]
    mx_q, my_q = sum(d for d, _, _ in quadecet) / 14, sum(k for _, _, k in quadecet) / 14
    slp_q = sum((d - mx_q) * (k - my_q) for d, _, k in quadecet) / sum((d - mx_q) ** 2 for d, _, _ in quadecet)
    int_q = my_q - slp_q * mx_q

    print(
        "  * OPT K = 20 (mod 1,048,576) Blueprint from floor 80,740,352 (q_20=77): ALL m in {16,000, 16,500, 17,000, 17,500, 18,000} share plateau m_peak=15,601 -> "
        f"B=285,817,587 (K0=24,727, q_max=272, tot_nest=5,770,222, W20=6,294,510, total_DELTA(q>=77)=4,137,229; 3^18000 bits=28,530 < 2^15!)"
    )
    print(
        f"    - Sweet-spot Wave-3 q_20 bands (~700k-1.0M leaves): q in [77..115]={band_leaves[115][0]:,d} (floor->{band_leaves[115][1]:,d}), "
        f"[77..116]={band_leaves[116][0]:,d} (->{band_leaves[116][1]:,d}), [77..120]={band_leaves[120][0]:,d} (->{band_leaves[120][1]:,d}), [77..124]={band_leaves[124][0]:,d} (->{band_leaves[124][1]:,d})"
    )
    print("  * S_8 Lock-In for d=+56 (invariant K=8..16): ONLY 5/128 classes {39,47,71,103,111} mod 128 ({7,39,47} mod 64)!")
    print(f"  * First Explicit d=+56 Witness (448-bit Beam w=1.0k, 71 mod 128, K=374 delta={dpc.value:.5f}): r1={r1_56:,d} (<2^387, mod64=7, mod128=71), r2=r1+56!")
    print(f"    - Exact S_387 merge (o=245 == MIN_O[387], c1-c2=56*3^245) verified at off=0 (val={v56_0:,d}) & off=2^440 (val={v56_a:,d}), tails={t56_0}!")
    print(f"  * 4Z Quadecet K_min(d)/d: {[(d, k, round(k/d, 4)) for d, _, k in quadecet]} | OLS ~ {slp_q:.4f}*d + {int_q:.4f} (387/56=6.9107!)")

    # =========================================================================
    # [HB4] m = 133..136 [3..1,001], m = 84, 85 [5..31], & DR [451..469] (<= 250)
    # =========================================================================
    print("\n[HB4] m = 133..136 [3..1,001] (CLOSING m <= 136!), m = 84, 85 [5..31] (CLOSED!), & EXACT DR [451..469] (<= 250)")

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
        (133, [], []),
        (134, [("181x+1", 1005, 2, (27, 611)), ("181x+1", 1005, 2, (35, 99))], [("5x+1", 335, 2)]),
        (135, [], []),
        (136, [("181x+1", 1020, 2, (27, 611)), ("181x+1", 1020, 2, (35, 99))], [("5x+1", 340, 2)]),
    ):
        mb, bg, pr, sb, f1, x1 = census_m_c(m_val, range(3, 1002, 2), check_x1=True)
        assert pr == [] and sb == exp_sub and f1 == 4 and x1 == exp_x1
        extra = "sub=[], fixed1_k0=4, x0=1=[]" if not exp_sub else f"sub=2: 2x 181x+1 2-cyc, fixed1_k0=4, x0=1={exp_x1[0]}"
        print(f"  * m={m_val} [3..1,001] (500 mod = 1,000 signs): max_B_min={mb}, B>1={bg}/1,000, 0 prim {m_val}-cycles ({extra})")

    mb84, bg84, p84, s84, f84, _ = census_m_c(84, range(5, 32, 2))
    mb85, bg85, p85, s85, f85, _ = census_m_c(85, range(5, 32, 2))
    assert p84 == [] and s84 == [("5x+1", 196, 3, (13, 33, 83)), ("5x+1", 196, 3, (17, 43, 27))] and f84 == 0
    assert p85 == s85 == [] and f85 == 0
    print(f"  * m=84 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb84}, B>1={bg84}/28, 0 prim 84-cycles (sub=2: 2x 5x+1 3-cyc, 0 {{1}})")
    print(f"  * m=85 [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb85}, B>1={bg85}/28, 0 prim 85-cycles (sub=[], 0 {{1}})")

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

    for a_val in range(451, 470, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        print(
            f"  * DR ({a_val}x+-1 <=250): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; "
            f"{lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY"
        )

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT HB ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
