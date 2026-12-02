#!/usr/bin/env python3
"""
Report HH (§11.220): FOURIER PHASE-INTERFERENCE FACTORIZATION & HAAGERUP-LARSEN 1/sqrt(3) SPECTRAL LAW,
  ONE-MILLION ROUTE-C MILESTONE (1,000,002 CASES / 166,667 MODULI: [305,003..333,335]), FIRST d = +80
  EXPLICIT WITNESS (S_{550}, 20-POINT VIGESIMAL 4Z LADDER), m = 101..105 & m <= 164, & DR [651..699]!
  [HH1] Fourier Phase-Interference Factorization Chat_p = M_L . D_c & 1/sqrt(3) Circular/Single-Ring Spectral Law:
        - Explicitly verifies Fourier factorization C_p = M_L . D_c in spatial & DFT bases across (31, 73, 127):
          turning off +1 (3x + 0, D_c = I) preserves exact unit-circle eigenvalues rho(C_p^{3x+0}) = 1.000000
          with g unit-modulus eigenvalues across <2>-cosets, whereas turning on +1 injects additive phase twists
          D_c = diag(exp(2pi i eta / (3p))), shattering rho = 1 down to the Haagerup-Larsen single-ring
          outer radius r_out = sqrt((1/L) sum mu_j(L)) = sqrt((1/3)(2^L+1)/(2^L-1)) -> 1/sqrt(3) = 0.577350
          (with inner radius r_in = [(1/L) sum 1/mu_j(L)]^{-1/2} = 1/sqrt(5) = 0.447214!).
        - Measures full radial eigenvalue distributions (rho, p99, p95, median, min, frac in <= 1/sqrt(3),
          and frac in annulus [1/sqrt(5), 1/sqrt(3)]) on {31, 73, 127, 257, 503, 683, 1009, 2003, 8191} AND
          scans ALL 28 primes <= 10,000 with L <= 35 (incl. all 7 s=1 primes where 3 in <2>!).
  [HH2] ONE-MILLION ROUTE-C MILESTONE (1,000,002 CASES / 166,667 ODD MODULI!):
        - Sweeps [305,003..333,335] (14,167 B=19/E=97 moduli = 85,002 cases -> [3..333,335] = 1,000,002 cases /
          166,667 odd moduli!): 0/85,002 non-{1} & 0/85,002 {1}, 0/14,167 > SCALE65 (0/166,667 across 1,000,002!).
  [HH3] First Explicit d = +80 Witness & 20-Point Vigesimal 4Z Ladder (S_{550}, 640-bit Beam):
        - Captures S_8 lock-in {31, 47, 79, 95, 111, 127} mod 128 ({15, 31, 47, 63} mod 64) & first explicit
          d = +80 witness at K = 550 (o = 348 == MIN_O[550], 95 mod 128, 550/80 = 6.8750), verified exact at
          off = 0 & off = 2^{590}!
  [HH4] High-m & DR Extensions: m = 101..105 [5..31] (entering 2nd century, 0 prim/{1}/sub),
        m = 161..164 [3..1,001] (closing 1 <= m <= 164!), & DR [651..699] (<= 250) (50/50 EMPTY, closing [21..699]!).
"""

import os
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

import ctypes
from decimal import Decimal, getcontext
import math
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
c4_global = 4.0 / log2_f
assert L2_60 < int(ln2 * SCALE60) < U2_60 and L2_65 < int(ln2 * SCALE65) < U2_65

print("=" * 120)
print("REPORT HH: FOURIER 1/sqrt(3) LAW, 1,000,002 ROUTE-C CASES ([305,003..333,335]), d=+80 S_550, m=101..105/<=164, DR<=699")
print("=" * 120)


# =============================================================================
# SHARED /tmp C KERNELS FOR [HH2] MT u384/u1408 ROUTE-C, [HH3] u640-BEAM, [HH4] CENSUS+DR
# =============================================================================
C_HH_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

// ---------------- [HH2] MT u256/u384/u1408 EXACT ROUTE-C SOLVER ----------------
typedef struct { uint64_t w[4]; } u256;
typedef struct { uint64_t w[6]; } u384;
typedef struct { uint64_t w[22]; } u1408;

static inline int u256_iszero(u256 a) { return (a.w[0]|a.w[1]|a.w[2]|a.w[3]) == 0; }
static inline int u256_ge(u256 a, u256 b) {
    for (int i = 3; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] > b.w[i];
    return 1;
}
static inline u256 u256_sub(u256 a, u256 b) {
    uint64_t bor = 0;
    for (int i = 0; i < 4; i++) {
        __uint128_t ai = a.w[i], bi = (__uint128_t)b.w[i] + bor;
        if (ai >= bi) { a.w[i] = (uint64_t)(ai - bi); bor = 0; }
        else { a.w[i] = (uint64_t)((((__uint128_t)1 << 64) + ai) - bi); bor = 1; }
    }
    return a;
}
static inline u256 u256_shl1(u256 a) {
    for (int i = 3; i > 0; i--) a.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63);
    a.w[0] <<= 1; return a;
}
static uint64_t u256_divmod(u256 num, u256 den, u256 *rem_out) {
    u256 q = {{0,0,0,0}}, rem = {{0,0,0,0}};
    int msb = 255;
    while (msb >= 0 && !((num.w[msb >> 6] >> (msb & 63)) & 1)) msb--;
    for (int i = msb; i >= 0; i--) {
        rem = u256_shl1(rem); rem.w[0] |= (num.w[i >> 6] >> (i & 63)) & 1;
        if (u256_ge(rem, den)) { rem = u256_sub(rem, den); q.w[i >> 6] |= 1ULL << (i & 63); }
    }
    *rem_out = rem; return q.w[0];
}
static inline int u384_ge(u384 a, u384 b) {
    for (int i = 5; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] > b.w[i];
    return 1;
}
static inline u384 u384_sub(u384 a, u384 b) {
    uint64_t bor = 0;
    for (int i = 0; i < 6; i++) {
        __uint128_t ai = a.w[i], bi = (__uint128_t)b.w[i] + bor;
        if (ai >= bi) { a.w[i] = (uint64_t)(ai - bi); bor = 0; }
        else { a.w[i] = (uint64_t)((((__uint128_t)1 << 64) + ai) - bi); bor = 1; }
    }
    return a;
}
static inline u384 mul_u128_u256_to_u384(__uint128_t x, u256 y) {
    uint64_t x0 = (uint64_t)x, x1 = (uint64_t)(x >> 64);
    u384 r = {{0,0,0,0,0,0}}; __uint128_t c = 0;
    for (int j = 0; j < 4; j++) { c += (__uint128_t)x0 * y.w[j]; r.w[j] = (uint64_t)c; c >>= 64; }
    r.w[4] = (uint64_t)c; c = 0;
    for (int j = 0; j < 4; j++) { c += (__uint128_t)r.w[j + 1] + (__uint128_t)x1 * y.w[j]; r.w[j + 1] = (uint64_t)c; c >>= 64; }
    r.w[5] = (uint64_t)c; return r;
}
static inline u384 u384_add(u384 a, u384 b) {
    __uint128_t c = 0;
    for (int i = 0; i < 6; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static double u384_to_double(u384 a) {
    double r = 0.0, s = 1.0;
    for (int i = 0; i < 6; i++) { r += (double)a.w[i] * s; s *= 18446744073709551616.0; }
    return r;
}
static inline u1408 pow4_u384(u384 a) {
    uint64_t t[12] = {0};
    for (int i = 0; i < 6; i++) {
        __uint128_t c = 0;
        for (int j = 0; j < 6; j++) { c += (__uint128_t)t[i + j] + (__uint128_t)a.w[i] * a.w[j]; t[i + j] = (uint64_t)c; c >>= 64; }
        t[i + 6] += (uint64_t)c;
    }
    u1408 r; memset(&r, 0, sizeof(r));
    for (int i = 0; i < 11; i++) {
        __uint128_t c = 0;
        for (int j = 0; j < 11; j++) { c += (__uint128_t)r.w[i + j] + (__uint128_t)t[i] * t[j]; r.w[i + j] = (uint64_t)c; c >>= 64; }
        r.w[i + 11] += (uint64_t)c;
    }
    return r;
}
static inline int u1408_gt_shl(const u1408 *n4, const u1408 *d4, int sh) {
    int ws = sh >> 6, bs = sh & 63;
    for (int i = 21; i >= 0; i--) {
        int si = i - ws; uint64_t dv = 0;
        if (si >= 0 && si < 22) {
            dv = d4->w[si] << bs;
            if (bs > 0 && si - 1 >= 0) dv |= d4->w[si - 1] >> (64 - bs);
        }
        if (n4->w[i] != dv) return n4->w[i] > dv;
    }
    return 0;
}
static inline int u1408_bitlen(const u1408 *a) {
    for (int i = 21; i >= 0; i--) if (a->w[i]) return i * 64 + (64 - __builtin_clzll(a->w[i]));
    return 0;
}

typedef struct { __uint128_t en, pL, qL, pR, qR; u384 gL, gR; double rL, rR; } Cand;
typedef struct { int32_t lo, idx; __uint128_t en; } BrC;
static int cmp_brc(const void *a, const void *b) {
    const BrC *x = (const BrC *)a, *y = (const BrC *)b;
    if (x->lo != y->lo) return (x->lo < y->lo) ? -1 : 1;
    if (x->en != y->en) return (x->en > y->en) ? -1 : 1;
    return 0;
}

static int solve_cands_full(
    const Cand *cands, int nc, __uint128_t k0, double alp_f, u256 SCALE, double c4,
    __uint128_t *out_ks, int32_t *out_e, int32_t *out_br, __uint128_t *out_qm
) {
    BrC brs[2048]; int32_t ch_idx[3][64], ch_lo[3][64], ch_n[3];
    int32_t Dnums[3] = { 100, (int32_t)ceil((1.0 + alp_f) * 100.0), (int32_t)ceil((1.0 + alp_f + alp_f * alp_f) * 100.0) };
    for (int mi = 2; mi >= 0; mi--) {
        int m = mi + 1, Dnum = Dnums[mi], nb = 0;
        for (int i = 0; i < nc; i++) {
            __uint128_t en128 = cands[i].en;
            double en = (en128 < 100000000ULL) ? (double)en128 : 1e8;
            if (en * 400.0 < (double)Dnum) continue;
            double mrL = m * cands[i].rL, mrR = m * cands[i].rR;
            int bL = 0; if (mrL > 1.0) { int exp; frexp(mrL, &exp); bL = exp + 1; }
            int bR = 0; { int exp; frexp(mrR + 1.0, &exp); bR = exp + 1; }
            int e1 = 4 * (bL > bR ? bL : bR);
            double hi_d = (double)((e1 * Dnum) / 400 + 4);
            int32_t hi = (en < hi_d) ? (int32_t)en : (int32_t)hi_d;
            if (hi <= 0) continue;
            int32_t eL_hi = (mrL > hi) ? (int32_t)ceil(c4 * log(mrL / hi) + 1e-12) : 0;
            int32_t eR_hi = (int32_t)ceil(c4 * log(1.0 + mrR / hi) + 1e-12);
            int32_t em_hi = (eL_hi > eR_hi) ? eL_hi : eR_hi;
            if ((int64_t)em_hi * Dnum > (int64_t)400 * hi) continue;
            int32_t lo = ((em_hi * Dnum + 399) / 400); if (lo < 1) lo = 1;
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
            brs[nb++] = (BrC){lo, i, en128};
        }
        if (nb == 0) return 0;
        qsort(brs, nb, sizeof(BrC), cmp_brc);
        __uint128_t cur_end = 0; int has_cur = 0, best_st = -1;
        for (int j = 0; j < nb; j++) {
            if (!has_cur || (__uint128_t)brs[j].lo > cur_end + 1) { best_st = brs[j].lo; cur_end = brs[j].en; has_cur = 1; }
            else if (brs[j].en > cur_end) cur_end = brs[j].en;
            if (cur_end >= k0) break;
        }
        if (!has_cur || cur_end < k0) return 0;
        out_ks[mi] = (__uint128_t)(best_st - 1);
        __uint128_t cur = (__uint128_t)best_st;
        int bi = 0, nch = 0, best_lo = 0, best_idx = -1; __uint128_t best_e = 0;
        while (cur <= k0) {
            while (bi < nb && (__uint128_t)brs[bi].lo <= cur) {
                if (best_idx < 0 || brs[bi].en > best_e) { best_e = brs[bi].en; best_lo = brs[bi].lo; best_idx = brs[bi].idx; }
                bi++;
            }
            if (best_idx < 0 || nch >= 64) return 0;
            ch_lo[mi][nch] = best_lo; ch_idx[mi][nch] = best_idx; nch++;
            cur = best_e + 1;
        }
        ch_n[mi] = nch;
    }
    int32_t loc_e = 0, loc_br = 0; __uint128_t loc_qm = 0;
    for (int mi = 0; mi < 3; mi++) {
        int m = mi + 1, Dnum = Dnums[mi], nch = ch_n[mi];
        __uint128_t qm = 0;
        for (int j = 0; j < nch; j++) {
            uint64_t lo_b = (uint64_t)ch_lo[mi][j];
            const Cand *cd = &cands[ch_idx[mi][j]];
            u384 nL = mul_u128_u256_to_u384((__uint128_t)m * cd->qL, SCALE);
            u384 dL; memset(&dL, 0, sizeof(dL));
            { __uint128_t c = 0; for (int k = 0; k < 5; k++) { c += (__uint128_t)lo_b * cd->gL.w[k]; dL.w[k] = (uint64_t)c; c >>= 64; } dL.w[5] = (uint64_t)(c + (__uint128_t)lo_b * cd->gL.w[5]); }
            u1408 nL4 = pow4_u384(nL), dL4 = pow4_u384(dL);
            int eL = u1408_bitlen(&nL4) - u1408_bitlen(&dL4) - 1; if (eL < 0) eL = 0;
            while (u1408_gt_shl(&nL4, &dL4, eL)) eL++;

            u384 dR; memset(&dR, 0, sizeof(dR));
            { __uint128_t c = 0; for (int k = 0; k < 5; k++) { c += (__uint128_t)lo_b * cd->gR.w[k]; dR.w[k] = (uint64_t)c; c >>= 64; } dR.w[5] = (uint64_t)(c + (__uint128_t)lo_b * cd->gR.w[5]); }
            u384 nR = u384_add(dR, mul_u128_u256_to_u384((__uint128_t)m * cd->qR, SCALE));
            u1408 nR4 = pow4_u384(nR), dR4 = pow4_u384(dR);
            int eR = u1408_bitlen(&nR4) - u1408_bitlen(&dR4) - 1; if (eR < 0) eR = 0;
            while (u1408_gt_shl(&nR4, &dR4, eR)) eR++;

            int mx = (eL > eR) ? eL : eR;
            if ((int64_t)mx * Dnum > (int64_t)400 * (int64_t)lo_b) return 0;
            if (mx > loc_e) loc_e = mx;
            if (cd->qL > qm) qm = cd->qL;
            if (cd->qR > qm) qm = cd->qR;
        }
        if (nch > loc_br) loc_br = nch;
        if (m == 1 && qm > loc_qm) loc_qm = qm;
    }
    *out_e = loc_e; *out_br = loc_br; *out_qm = loc_qm;
    return 1;
}

static inline int add_cand(
    Cand *buf, int nc, __uint128_t pL, __uint128_t qL, __uint128_t pR, __uint128_t qR,
    u256 La, u256 Ua, u256 L2, u256 U2, u256 SCALE, __uint128_t *max_en
) {
    u384 a1 = mul_u128_u256_to_u384(qL, La), b1 = mul_u128_u256_to_u384(pL, U2);
    if (!u384_ge(a1, b1)) return nc;
    u384 gL = u384_sub(a1, b1);
    if ((gL.w[0]|gL.w[1]|gL.w[2]|gL.w[3]|gL.w[4]|gL.w[5]) == 0) return nc;
    u384 a2 = mul_u128_u256_to_u384(pR, L2), b2 = mul_u128_u256_to_u384(qR, Ua);
    if (!u384_ge(a2, b2)) return nc;
    u384 gR = u384_sub(a2, b2);
    if ((gR.w[0]|gR.w[1]|gR.w[2]|gR.w[3]|gR.w[4]|gR.w[5]) == 0) return nc;
    __uint128_t en = qL + qR - 1;
    if (en > *max_en) *max_en = en;
    double rL = u384_to_double(mul_u128_u256_to_u384(qL, SCALE)) / u384_to_double(gL);
    double rR = u384_to_double(mul_u128_u256_to_u384(qR, SCALE)) / u384_to_double(gR);
    buf[nc++] = (Cand){en, pL, qL, pR, qR, gL, gR, rL, rR};
    return nc;
}

typedef struct {
    int32_t tid, n_thr, N;
    const uint32_t *as; const uint64_t *packed; const double *alpf;
    u256 L2_60, U2_60, S60, L2_65, U2_65, S65;
    double c4;
    uint64_t *out_ks, *out_km, *out_kp, *out_ai, *out_qm_lo, *out_qm_hi;
    int32_t *out_flags, *out_e, *out_br;
} RCArg;

static void *rc_worker(void *vp) {
    RCArg *arg = (RCArg *)vp;
    Cand *buf = (Cand *)malloc(2048 * sizeof(Cand));
    u256 den240 = {{0,0,0,1ULL<<48}}, p200 = {{200,0,0,0}};
    for (int i = arg->tid; i < arg->N; i += arg->n_thr) {
        uint32_t a = arg->as[i];
        int Ba = 32 - __builtin_clz(a), Ea = 40 + 3 * Ba;
        __uint128_t k0 = (((__uint128_t)1) << Ea) - 1, q_stop = k0 * 10;
        const uint64_t *pk = arg->packed + (size_t)i * 12;
        u256 alp = {{pk[0], pk[1], pk[2], pk[3]}};
        u256 base60 = {{pk[4], pk[5], pk[6], pk[7]}}, base65 = {{pk[8], pk[9], pk[10], pk[11]}};
        u256 La60 = u256_sub(base60, p200), Ua60 = base60;
        { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua60.w[w]; Ua60.w[w] = (uint64_t)c; c >>= 64; } }
        u256 La65 = u256_sub(base65, p200), Ua65 = base65;
        { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua65.w[w]; Ua65.w[w] = (uint64_t)c; c >>= 64; } }

        uint64_t a_cf[95]; __uint128_t p_cf[95], q_cf[95];
        u256 rem, num = alp, den = den240;
        a_cf[0] = u256_divmod(num, den, &rem); num = den; den = rem;
        a_cf[1] = u256_divmod(num, den, &rem);
        p_cf[0] = a_cf[0]; q_cf[0] = 1;
        p_cf[1] = (__uint128_t)a_cf[0] * a_cf[1] + 1; q_cf[1] = a_cf[1];
        int len_cf = 2; uint64_t max_ai = a_cf[1];
        while (len_cf < 95 && !u256_iszero(rem)) {
            num = den; den = rem; uint64_t ai = u256_divmod(num, den, &rem);
            a_cf[len_cf] = ai;
            p_cf[len_cf] = (__uint128_t)ai * p_cf[len_cf - 1] + p_cf[len_cf - 2];
            q_cf[len_cf] = (__uint128_t)ai * q_cf[len_cf - 1] + q_cf[len_cf - 2];
            if (q_cf[len_cf] <= q_stop && ai > max_ai) max_ai = ai;
            len_cf++;
            if (q_cf[len_cf - 1] > q_stop) break;
        }
        arg->out_ai[i] = max_ai;

        int flags = 0; __uint128_t ks[3] = {0,0,0}, qm = 0; int32_t le = 0, lbr = 0;
        double alp_f = arg->alpf[i];
        for (int stg = 0; stg < 2; stg++) {
            u256 La = (stg == 0) ? La60 : La65, Ua = (stg == 0) ? Ua60 : Ua65;
            u256 L2 = (stg == 0) ? arg->L2_60 : arg->L2_65, U2 = (stg == 0) ? arg->U2_60 : arg->U2_65;
            u256 SC = (stg == 0) ? arg->S60 : arg->S65;
            int nc = 0; __uint128_t max_en = 0;
            for (int n = 1; n < len_cf - 1; n++) {
                nc = add_cand(buf, nc, (n&1)?p_cf[n-1]:p_cf[n], (n&1)?q_cf[n-1]:q_cf[n], (n&1)?p_cf[n]:p_cf[n-1], (n&1)?q_cf[n]:q_cf[n-1], La, Ua, L2, U2, SC, &max_en);
                if (q_cf[n] > q_stop) break;
            }
            if (max_en >= k0 && solve_cands_full(buf, nc, k0, alp_f, SC, arg->c4, ks, &le, &lbr, &qm)) { flags |= 1; break; }
            for (int n = 1; n < len_cf - 1; n++) {
                uint64_t an1 = a_cf[n + 1];
                if (an1 > 1) {
                    uint64_t cs[4] = {1, 2, 4, an1 - 1};
                    for (int ci = 0; ci < 4; ci++) {
                        uint64_t c = cs[ci]; if (c >= an1) continue;
                        int dup = 0; for (int k = 0; k < ci; k++) if (cs[k] == c) dup = 1;
                        if (dup) continue;
                        __uint128_t ps = p_cf[n - 1] + (__uint128_t)c * p_cf[n], qs = q_cf[n - 1] + (__uint128_t)c * q_cf[n];
                        nc = add_cand(buf, nc, (n&1)?ps:p_cf[n], (n&1)?qs:q_cf[n], (n&1)?p_cf[n]:ps, (n&1)?q_cf[n]:qs, La, Ua, L2, U2, SC, &max_en);
                    }
                }
                if (q_cf[n] > q_stop) break;
            }
            if (max_en >= k0 && solve_cands_full(buf, nc, k0, alp_f, SC, arg->c4, ks, &le, &lbr, &qm)) { flags |= 1; break; }
            for (int n = 1; n < len_cf - 1; n++) {
                uint64_t an1 = a_cf[n + 1];
                if (an1 > 1) {
                    uint64_t seen_c[64]; int ns = 0;
                    seen_c[ns++] = 1; seen_c[ns++] = 2; seen_c[ns++] = 4; seen_c[ns++] = an1 - 1;
                    for (uint64_t c = 3; c < an1 && c < 16; c++) {
                        int d = 0; for (int k = 0; k < ns; k++) if (seen_c[k] == c) d = 1;
                        if (!d && nc < 2040) {
                            seen_c[ns++] = c;
                            __uint128_t ps = p_cf[n-1]+c*p_cf[n], qs = q_cf[n-1]+c*q_cf[n];
                            nc = add_cand(buf, nc, (n&1)?ps:p_cf[n], (n&1)?qs:q_cf[n], (n&1)?p_cf[n]:ps, (n&1)?q_cf[n]:qs, La, Ua, L2, U2, SC, &max_en);
                        }
                    }
                    for (uint64_t pw = 8; pw < an1; pw *= 2) {
                        int d = 0; for (int k = 0; k < ns; k++) if (seen_c[k] == pw) d = 1;
                        if (!d && nc < 2040) {
                            seen_c[ns++] = pw;
                            __uint128_t ps = p_cf[n-1]+pw*p_cf[n], qs = q_cf[n-1]+pw*q_cf[n];
                            nc = add_cand(buf, nc, (n&1)?ps:p_cf[n], (n&1)?qs:q_cf[n], (n&1)?p_cf[n]:ps, (n&1)?q_cf[n]:qs, La, Ua, L2, U2, SC, &max_en);
                        }
                    }
                }
                if (q_cf[n] > q_stop) break;
            }
            if (max_en >= k0 && solve_cands_full(buf, nc, k0, alp_f, SC, arg->c4, ks, &le, &lbr, &qm)) { flags |= 1; break; }
            if (stg == 0) flags |= 2;
            else flags |= 4;
        }
        arg->out_flags[i] = flags; arg->out_e[i] = le; arg->out_br[i] = lbr;
        arg->out_qm_lo[i] = (uint64_t)qm; arg->out_qm_hi[i] = (uint64_t)(qm >> 64);
        for (int mi = 0; mi < 3; mi++) {
            uint64_t Kmax = (uint64_t)ks[mi];
            arg->out_ks[i * 3 + mi] = Kmax;
            uint64_t bm = 1, bp = 1;
            for (int n = 0; n < len_cf; n++) {
                if (q_cf[n] <= Kmax) { if ((n & 1) == 0) bm = (uint64_t)q_cf[n]; else bp = (uint64_t)q_cf[n]; }
                if (n >= 1 && n < len_cf - 1 && q_cf[n] <= Kmax) {
                    uint64_t cmx = (uint64_t)((Kmax - q_cf[n - 1]) / q_cf[n]);
                    if (a_cf[n + 1] < cmx) cmx = a_cf[n + 1];
                    if (cmx >= 1) {
                        uint64_t qs = (uint64_t)(q_cf[n - 1] + cmx * q_cf[n]);
                        if (((n - 1) & 1) == 0) bm = qs; else bp = qs;
                    }
                }
            }
            arg->out_km[i * 3 + mi] = bm; arg->out_kp[i * 3 + mi] = bp;
        }
    }
    free(buf); return NULL;
}

void run_rc_batch(
    int32_t N, const uint32_t *as, const uint64_t *packed, const double *alpf,
    const uint64_t *consts, double c4, int32_t n_thr,
    uint64_t *out_ks, int32_t *out_flags, int32_t *out_e, int32_t *out_br,
    uint64_t *out_ai, uint64_t *out_qm_lo, uint64_t *out_qm_hi, uint64_t *out_km, uint64_t *out_kp
) {
    u256 L2_60 = {{consts[0],consts[1],consts[2],consts[3]}}, U2_60 = {{consts[4],consts[5],consts[6],consts[7]}}, S60 = {{consts[8],consts[9],consts[10],consts[11]}};
    u256 L2_65 = {{consts[12],consts[13],consts[14],consts[15]}}, U2_65 = {{consts[16],consts[17],consts[18],consts[19]}}, S65 = {{consts[20],consts[21],consts[22],consts[23]}};
    pthread_t thrs[16]; RCArg args[16];
    for (int t = 0; t < n_thr; t++) {
        args[t] = (RCArg){t, n_thr, N, as, packed, alpf, L2_60, U2_60, S60, L2_65, U2_65, S65, c4, out_ks, out_km, out_kp, out_ai, out_qm_lo, out_qm_hi, out_flags, out_e, out_br};
        pthread_create(&thrs[t], NULL, rc_worker, &args[t]);
    }
    for (int t = 0; t < n_thr; t++) pthread_join(thrs[t], NULL);
}

// ---------------- [HH3] u640 640-BIT BEAM FOR d = +80 ----------------
typedef struct { uint64_t w[10]; } u640;
static inline u640 u640_zero(void) { return (u640){{0,0,0,0,0,0,0,0,0,0}}; }
static inline u640 u640_bit(int k) { u640 r = u640_zero(); r.w[k >> 6] = 1ULL << (k & 63); return r; }
static inline u640 u640_add_u32(u640 a, uint32_t b) {
    __uint128_t c = (__uint128_t)a.w[0] + b; a.w[0] = (uint64_t)c; c >>= 64;
    for (int i = 1; i < 10 && c; i++) { c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static inline u640 u640_add(u640 a, u640 b) {
    __uint128_t c = 0;
    for (int i = 0; i < 10; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static inline int u640_eq(u640 a, u640 b) { for (int i = 0; i < 10; i++) if (a.w[i] != b.w[i]) return 0; return 1; }
static inline int u640_lt(u640 a, u640 b) { for (int i = 9; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i]; return 0; }
static inline u640 u640_mul3(u640 a) {
    __uint128_t c = 0;
    for (int i = 0; i < 10; i++) { c += (__uint128_t)a.w[i] * 3ULL; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static inline u640 u640_shl1(u640 a) {
    u640 r; r.w[0] = a.w[0] << 1;
    for (int i = 1; i < 10; i++) r.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63);
    return r;
}
static inline u640 u640_shr1(u640 a) {
    u640 r;
    for (int i = 0; i < 9; i++) r.w[i] = (a.w[i] >> 1) | (a.w[i + 1] << 63);
    r.w[9] = a.w[9] >> 1;
    return r;
}
static inline u640 u640_mul3_p1_shr1(u640 a) {
    __uint128_t c = 1; uint64_t tmp[10];
    for (int i = 0; i < 10; i++) { c += (__uint128_t)a.w[i] * 3ULL; tmp[i] = (uint64_t)c; c >>= 64; }
    u640 r;
    for (int i = 0; i < 9; i++) r.w[i] = (tmp[i] >> 1) | (tmp[i + 1] << 63);
    r.w[9] = (tmp[9] >> 1) | ((uint64_t)c << 63);
    return r;
}
typedef struct { u640 r; double score; int32_t o1, o2; double delta; } BeamItem;
static int32_t MIN_O[660]; static int min_o_done = 0;
static void init_min_o(void) {
    if (min_o_done) return; min_o_done = 1; MIN_O[0] = 0;
    u640 p3 = {{1,0,0,0,0,0,0,0,0,0}}, p2 = {{1,0,0,0,0,0,0,0,0,0}}; int o = 0;
    for (int t = 1; t < 660; t++) { p2 = u640_shl1(p2); while (u640_lt(p3, p2)) { p3 = u640_mul3(p3); o++; } MIN_O[t] = o; }
}
static inline int trace_asymp(u640 r, int K, u640 *out_u, int32_t *out_o, double *out_cd3) {
    u640 u = r; int32_t o = 0; double cd3 = 0.0, inv3 = 1.0/3.0, p3 = 1.0, p2 = 1.0;
    for (int s = 1; s <= K; s++) {
        if (u.w[0] & 1) { o++; u = u640_mul3_p1_shr1(u); p3 *= inv3; cd3 += p2 * p3; }
        else { u = u640_shr1(u); }
        p2 *= 2.0; if (o < MIN_O[s]) return 0;
    }
    *out_u = u; *out_o = o; *out_cd3 = cd3; return 1;
}
static inline int trace_s24_fast(uint64_t r, int K) {
    uint64_t u = r; int32_t o = 0;
    for (int s = 1; s <= K; s++) { if (u & 1) { o++; u = (3*u+1)>>1; } else { u>>=1; } if (o < MIN_O[s]) return 0; }
    return 1;
}
static int cmp_beam(const void *a, const void *b) {
    double sa = ((const BeamItem *)a)->score, sb = ((const BeamItem *)b)->score;
    return (sa < sb) ? -1 : (sa > sb ? 1 : 0);
}
int beam_hunt_640(int32_t K_max, int32_t beam_w, int32_t d, double o_pen, int32_t req_m128, int32_t check_k,
                  int32_t *out_K, int32_t *out_o, uint64_t *out_w10, double *out_delta_prev) {
    init_min_o();
    uint32_t M0 = 1u << 24;
    uint32_t *s24 = malloc(350000 * 4), *nxt_r = malloc(350000 * 4);
    s24[0] = 1; int cnt = 1;
    for (int K = 2; K <= 24; K++) {
        uint32_t half = 1u << (K - 1); int nc = 0;
        for (int i = 0; i < cnt; i++) {
            if (trace_s24_fast(s24[i], K)) nxt_r[nc++] = s24[i];
            if (trace_s24_fast((uint64_t)s24[i] + half, K)) nxt_r[nc++] = s24[i] + half;
        }
        cnt = nc; memcpy(s24, nxt_r, cnt * 4);
    }
    free(nxt_r);
    uint8_t *bm = calloc(M0, 1); for (int i = 0; i < cnt; i++) bm[s24[i]] = 1;
    BeamItem *beam = malloc((size_t)(2*beam_w + 400000)*sizeof(BeamItem));
    BeamItem *nxtb = malloc((size_t)(2*beam_w + 400000)*sizeof(BeamItem));
    int nb = 0;
    for (int i = 0; i < cnt; i++) {
        if (bm[(s24[i] + d) & (M0 - 1u)] && (req_m128 < 0 || (int32_t)(s24[i] & 127) == req_m128))
            beam[nb++] = (BeamItem){{{s24[i],0,0,0,0,0,0,0,0,0}}, 0.0, 0, 0, 0.0};
    }
    free(s24); free(bm);
    *out_K = -1; *out_o = 0; *out_delta_prev = 0.0;
    for (int K = 25; K <= K_max; K++) {
        u640 half = u640_bit(K - 1); int nn = 0;
        for (int i = 0; i < nb; i++) {
            for (int bit = 0; bit < 2; bit++) {
                u640 r1 = bit ? u640_add(beam[i].r, half) : beam[i].r;
                u640 u1, u2; int32_t o1, o2; double cd1, cd2;
                if (!trace_asymp(r1, K, &u1, &o1, &cd1)) continue;
                if (!trace_asymp(u640_add_u32(r1, (uint32_t)d), K, &u2, &o2, &cd2)) continue;
                if (u640_eq(u1, u2) && o1 == o2) {
                    *out_K = K; *out_o = o1;
                    for (int k = 0; k < 10; k++) out_w10[k] = r1.w[k];
                    free(beam); free(nxtb); return 0;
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
    free(beam); free(nxtb); return 0;
}

// ---------------- [HH4] CENSUS & DIRECT RETURN ----------------
int32_t census_scan_c(
    uint64_t a, int32_t sgn, uint64_t b, int32_t m_val, int32_t target_k,
    uint64_t *out_x0, int32_t max_out
) {
    int32_t n_hits = 0;
    for (uint64_t x0 = 1; x0 < b; x0 += 2) {
        if (a % 3 == 0 && x0 % 3 == 0) continue;
        __uint128_t u = x0; int32_t tv = 0; int ok = 1, closed = 0;
        for (int32_t st = 1; st <= m_val; st++) {
            __uint128_t y = (__uint128_t)a * u + sgn;
            uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
            int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
            tv += v; if (tv > target_k) { ok = 0; break; }
            u = y >> v; if (u < x0) { ok = 0; break; }
            if (st == m_val) { if (u == x0 && tv == target_k) closed = 1; break; }
            if (u == x0) {
                if (m_val % st != 0 || tv * (m_val / st) != target_k) ok = 0; else closed = 1;
                break;
            }
        }
        if (ok && closed && n_hits < max_out) out_x0[n_hits++] = x0;
    }
    return n_hits;
}

typedef struct { uint64_t w[256]; } u16k;
static inline void mul_add_u16k(u16k *d, int nw, uint64_t mul, uint64_t add, int sh) {
    __uint128_t c = add;
    for (int i = 0; i < nw; i++) { c += (__uint128_t)d->w[i] * mul; d->w[i] = (uint64_t)c; c >>= 64; }
    if (c && nw < 255) { d->w[nw] = (uint64_t)c; }
    int ws = sh >> 6, bs = sh & 63;
    if (bs == 0) {
        for (int i = 0; i < nw - ws; i++) d->w[i] = d->w[i + ws];
        for (int i = nw - ws; i < nw; i++) d->w[i] = 0;
    } else {
        for (int i = 0; i < nw - ws - 1; i++) d->w[i] = (d->w[i + ws] >> bs) | (d->w[i + ws + 1] << (64 - bs));
        d->w[nw - ws - 1] = d->w[nw - 1] >> bs;
        for (int i = nw - ws; i < nw; i++) d->w[i] = 0;
    }
}
static inline int lt_u64_u16k(const u16k *d, int nw, uint64_t x0) {
    for (int i = 1; i < nw; i++) if (d->w[i]) return 0;
    return d->w[0] < x0;
}
static inline int eq_u64_u16k(const u16k *d, int nw, uint64_t x0) {
    for (int i = 1; i < nw; i++) if (d->w[i]) return 0;
    return d->w[0] == x0;
}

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
            u16k d; memset(&d, 0, nw * sizeof(uint64_t)); d.w[0] = x0;
            int32_t rem = k, tv = 0, ok = 1, hit = 0;
            while (rem >= max_stp) {
                uint64_t r = d.w[0] & mask; int32_t ds = tab_s[r];
                if (ds == 0) {
                    if (d.w[0] < max_B && t1_s[r] > 0) {
                        int allz = 1; for (int j = 1; j < nw; j++) if (d.w[j]) { allz = 0; break; }
                        if (allz) { ok = 0; break; }
                    }
                    __uint128_t y = (__uint128_t)a * d.w[0] + sgn;
                    uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
                    int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
                    tv += v; if (tv > K) { ok = 0; break; }
                    __uint128_t mul_res = (__uint128_t)a * d.w[0];
                    if (nw == 2) {
                        __uint128_t val = mul_res + (((__uint128_t)a * d.w[1]) << 64) + sgn;
                        val >>= v; d.w[0] = (uint64_t)val; d.w[1] = (uint64_t)(val >> 64);
                    } else {
                        __uint128_t c = (int64_t)sgn;
                        for (int j = 0; j < nw; j++) { c += (__uint128_t)d.w[j] * a; d.w[j] = (uint64_t)c; c >>= 64; }
                        int ws = v >> 6, bs = v & 63;
                        if (bs == 0) {
                            for (int j = 0; j < nw - ws; j++) d.w[j] = d.w[j + ws];
                            for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                        } else {
                            for (int j = 0; j < nw - ws - 1; j++) d.w[j] = (d.w[j + ws] >> bs) | (d.w[j + ws + 1] << (64 - bs));
                            d.w[nw - ws - 1] = d.w[nw - 1] >> bs;
                            for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                        }
                    }
                    rem--; if (lt_u64_u16k(&d, nw, x0)) { ok = 0; break; }
                    if (rem == 0) { if (eq_u64_u16k(&d, nw, x0) && tv == K) hit = 1; break; }
                    if (eq_u64_u16k(&d, nw, x0)) {
                        if (k % (k - rem) != 0 || tv * (k / (k - rem)) != K) ok = 0; else hit = 1;
                        break;
                    }
                    continue;
                }
                tv += tab_tv[r]; if (tv > K) { ok = 0; break; }
                uint64_t cf = tab_coef[r]; int64_t ad = tab_add[r];
                if (ad >= 0) mul_add_u16k(&d, nw, cf, (uint64_t)ad, B_MAC);
                else {
                    __uint128_t neg = (uint64_t)(-ad), c = 0;
                    for (int j = 0; j < nw; j++) {
                        __uint128_t p = (__uint128_t)d.w[j] * cf + c;
                        if (j == 0) {
                            if (p >= neg) { p -= neg; c = p >> 64; d.w[0] = (uint64_t)p; }
                            else {
                                uint64_t bor = (uint64_t)((neg - p + (__uint128_t)UINT64_MAX) >> 64);
                                __uint128_t val = p + ((__uint128_t)bor << 64) - neg;
                                d.w[0] = (uint64_t)val; c = 0;
                            }
                        } else { d.w[j] = (uint64_t)p; c = p >> 64; }
                    }
                    int ws = B_MAC >> 6, bs = B_MAC & 63;
                    if (bs == 0) {
                        for (int j = 0; j < nw - ws; j++) d.w[j] = d.w[j + ws];
                        for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                    } else {
                        for (int j = 0; j < nw - ws - 1; j++) d.w[j] = (d.w[j + ws] >> bs) | (d.w[j + ws + 1] << (64 - bs));
                        d.w[nw - ws - 1] = d.w[nw - 1] >> bs;
                        for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                    }
                }
                rem -= ds; if (lt_u64_u16k(&d, nw, x0)) { ok = 0; break; }
                if (rem == 0) { if (eq_u64_u16k(&d, nw, x0) && tv == K) hit = 1; break; }
            }
            if (!ok) continue;
            while (rem > 0 && !hit) {
                __uint128_t c = (int64_t)sgn, y0 = (__uint128_t)a * d.w[0] + sgn;
                int v = ((uint64_t)y0) ? __builtin_ctzll((uint64_t)y0) : (64 + __builtin_ctzll((uint64_t)(y0 >> 64)));
                tv += v; if (tv > K) { ok = 0; break; }
                for (int j = 0; j < nw; j++) { c += (__uint128_t)d.w[j] * a; d.w[j] = (uint64_t)c; c >>= 64; }
                int ws = v >> 6, bs = v & 63;
                if (bs == 0) {
                    for (int j = 0; j < nw - ws; j++) d.w[j] = d.w[j + ws];
                    for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                } else {
                    for (int j = 0; j < nw - ws - 1; j++) d.w[j] = (d.w[j + ws] >> bs) | (d.w[j + ws + 1] << (64 - bs));
                    d.w[nw - ws - 1] = d.w[nw - 1] >> bs;
                    for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                }
                rem--; if (lt_u64_u16k(&d, nw, x0)) { ok = 0; break; }
                if (rem == 0) { if (eq_u64_u16k(&d, nw, x0) && tv == K) hit = 1; break; }
                if (eq_u64_u16k(&d, nw, x0)) {
                    if (k % (k - rem) != 0 || tv * (k / (k - rem)) != K) ok = 0; else hit = 1;
                    break;
                }
            }
            if (ok && hit && n_hits < max_out) { out_x[n_hits] = x0; out_k[n_hits++] = k; }
        }
    }
    return n_hits;
}
"""


def ctz64_vec(arr):
    tz = np.zeros(len(arr), dtype=np.int32)
    z = (arr & np.uint64(0xFFFFFFFF)) == 0
    rem = arr.copy()
    tz[z] += 32; rem[z] >>= 32
    z = (rem & np.uint64(0xFFFF)) == 0; tz[z] += 16; rem[z] >>= 16
    z = (rem & np.uint64(0xFF)) == 0; tz[z] += 8; rem[z] >>= 8
    z = (rem & np.uint64(0xF)) == 0; tz[z] += 4; rem[z] >>= 4
    z = (rem & np.uint64(0x3)) == 0; tz[z] += 2; rem[z] >>= 2
    z = (rem & np.uint64(0x1)) == 0; tz[z] += 1
    return tz


def build_ax_sieve(a, sgn, max_K_sieve):
    sieve_dict = {}
    cur_r = np.array([1], dtype=np.uint64)
    cur_d = np.array([1], dtype=np.uint64)
    cur_c = np.array([1], dtype=np.uint64)
    a_u = np.uint64(a)
    for k_s in range(1, max_K_sieve + 1):
        h = np.uint64(1 << (k_s - 1))
        nr = np.concatenate([cur_r, cur_r + h])
        nd = np.concatenate([cur_d, cur_d + cur_c * h])
        nc = np.concatenate([cur_c, cur_c])
        odd = (nd & np.uint64(1)) == 1
        nc[odd] *= a_u
        nd[odd] = nd[odd] * a_u + np.uint64(1) if sgn == 1 else nd[odd] * a_u - np.uint64(1)
        both = nc | nd
        tz = ctz64_vec(both)
        nc >>= tz.astype(np.uint64)
        nd >>= tz.astype(np.uint64)
        alive = ((nc & np.uint64(1)) == 0) | ((nc + nd) >= (np.uint64(1 << k_s) + nr))
        cur_r, cur_d, cur_c = nr[alive], nd[alive], nc[alive]
        sieve_dict[k_s] = cur_r
    return sieve_dict


def build_ax_tables(a, sgn, B_MAC, max_stp):
    M = 1 << B_MAC
    xs = np.arange(1, M, 2, dtype=np.uint64)
    ys = np.uint64(a) * xs + np.uint64(1) if sgn == 1 else np.uint64(a) * xs - np.uint64(1)
    v1 = ctz64_vec(ys)
    d1 = ys >> v1.astype(np.uint64)
    ok1 = v1 < B_MAC
    t1_s = np.zeros(M, dtype=np.int32)
    t1_tv = np.zeros(M, dtype=np.int32)
    t1_coef = np.ones(M, dtype=np.uint64)
    t1_add = np.zeros(M, dtype=np.int64)
    r_ok = xs[ok1]
    t1_s[r_ok] = 1
    t1_tv[r_ok] = v1[ok1]
    t1_coef[r_ok] = a
    t1_add[r_ok] = sgn
    t1_d = np.zeros(M, dtype=np.uint64)
    t1_d[r_ok] = d1[ok1]

    cur_s = t1_s.copy()
    cur_tv = t1_tv.copy()
    cur_c = t1_coef.copy()
    cur_a = t1_add.copy()
    cur_d = t1_d.copy()
    can_more = cur_d > np.uint64(1)
    for _ in range(max_stp - 1):
        idx = np.where(can_more)[0]
        if len(idx) == 0:
            break
        r2 = cur_d[idx] & np.uint64(M - 1)
        nx_tv = cur_tv[idx] + t1_tv[r2]
        ok_step = (t1_s[r2] > 0) & (nx_tv <= B_MAC)
        if not np.any(ok_step):
            break
        cur_s[idx[~ok_step]] = -cur_s[idx[~ok_step]]
        idx = idx[ok_step]
        r2 = cur_d[idx] & np.uint64(M - 1)
        cur_s[idx] += 1
        cur_tv[idx] = cur_tv[idx] + t1_tv[r2]
        cur_c[idx] *= np.uint64(a)
        cur_a[idx] = cur_a[idx] * a + sgn * (1 << (cur_tv[idx] - t1_tv[r2]))
        cur_d[idx] = cur_d[idx] >> t1_tv[r2].astype(np.uint64)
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


def u256_words(val):
    return [(val >> (64 * j)) & 0xFFFFFFFFFFFFFFFF for j in range(4)]


# =============================================================================
# [HH1] FOURIER PHASE-INTERFERENCE FACTORIZATION & HAAGERUP-LARSEN 1/sqrt(3) LAW
# =============================================================================
print("\n[HH1] FOURIER PHASE-INTERFERENCE FACTORIZATION C_p = M_L . D_c & 1/sqrt(3) CIRCULAR/SINGLE-RING SPECTRAL LAW")

INV_SQRT3 = 1.0 / math.sqrt(3.0)
INV_SQRT5 = 1.0 / math.sqrt(5.0)


def dft_radial_spec(p, with_shift1=True):
    L = ord2(p)
    den = 1.0 / (1.0 - math.ldexp(1.0, -L)) if L < 1000 else 1.0
    nv = min(L, 56)
    w_by_mod = np.zeros(L, dtype=np.float64)
    for v_idx in range(nv):
        w_by_mod[(v_idx + 1) % L] += math.ldexp(1.0, -(v_idx + 1)) * den

    inv2 = (p + 1) // 2
    orb_id = np.full(p, -1, dtype=np.int32)
    pos_in_orb = np.empty(p, dtype=np.int32)
    orbs = []
    for x in range(1, p):
        if orb_id[x] == -1:
            oid = len(orbs)
            el = np.empty(L, dtype=np.int64)
            cur = x
            for a in range(L):
                orb_id[cur] = oid
                pos_in_orb[cur] = a
                el[a] = cur
                cur = (cur * inv2) % p
            orbs.append(el)
    g = len(orbs)
    inv3 = pow(3, -1, p)
    twopi_p = 2.0 * math.pi / p
    shifts_idx = (np.arange(L)[:, None] - np.arange(L)[None, :]) % L

    vis = np.zeros(g, dtype=bool)
    chains = []
    chain_of_orb = {}
    for o0 in range(g):
        if vis[o0]:
            continue
        ci = len(chains)
        ch = []
        co = o0
        while not vis[co]:
            vis[co] = True
            chain_of_orb[co] = ci
            nxt_val = int((3 * orbs[co][0]) % p)
            no = int(orb_id[nxt_val])
            sh = int(pos_in_orb[nxt_val])
            D = np.exp(1j * twopi_p * ((orbs[no] * inv3) % p)) if with_shift1 else np.ones(L, dtype=np.complex128)
            ch.append((co, D[:, None] * w_by_mod[(shifts_idx - sh) % L]))
            co = no
        chains.append(ch)

    # Deduplicate conjugate chains cleanly while preserving radial counts:
    keep = []
    seen_ci = set()
    for ci, ch in enumerate(chains):
        neg_ci = chain_of_orb[int(orb_id[p - int(orbs[ch[0][0]][0])])]
        if neg_ci in seen_ci:
            continue
        seen_ci.add(ci)
        mult = 1 if neg_ci == ci else 2
        keep.append((ch, mult))

    mags = []
    for ch, mult in keep:
        s = len(ch)
        P = np.eye(L, dtype=np.complex128)
        for _, A in ch:
            P = A @ P
        evs = np.linalg.eigvals(P)
        rs = (np.abs(evs) ** (1.0 / s)).tolist()
        mags.extend(rs * (s * mult))
    mags_arr = np.sort(np.array(mags, dtype=np.float64))
    assert len(mags_arr) == p - 1
    return L, g, len(chains), len(chains[0]), mags_arr


# 1. Explicit spatial 3x+0 (D_c = I) vs 3x+1 factorization check on {31, 73, 127}:
fact_errs = []
for p in (31, 73, 127):
    L = ord2(p)
    inv2 = (p + 1) // 2
    den = 1.0 / (1.0 - math.ldexp(1.0, -L))
    P0 = np.full((p, p), -1.0 / p, dtype=np.float64)
    P1 = np.full((p, p), -1.0 / p, dtype=np.float64)
    for x in range(p):
        c0 = (3 * x) % p
        if c0 == 0:
            P0[x, 0] += 1.0
        else:
            for v in range(L):
                c0 = (c0 * inv2) % p
                P0[x, c0] += math.ldexp(1.0, -(v + 1)) * den
        c1 = (3 * x + 1) % p
        if c1 == 0:
            P1[x, 0] += 1.0
        else:
            for v in range(L):
                c1 = (c1 * inv2) % p
                P1[x, c1] += math.ldexp(1.0, -(v + 1)) * den
    e0_sp = np.sort(np.abs(np.linalg.eigvals(P0)))[1:]
    e1_sp = np.sort(np.abs(np.linalg.eigvals(P1)))[1:]
    _, g, _, _, m0_dft = dft_radial_spec(p, with_shift1=False)
    _, _, _, _, m1_dft = dft_radial_spec(p, with_shift1=True)
    assert np.max(np.abs(e0_sp - m0_dft)) < 1e-10 and np.max(np.abs(e1_sp - m1_dft)) < 2e-14
    assert int(np.sum(m0_dft > 0.999999)) == g and abs(m0_dft[-1] - 1.0) < 1e-12
    fact_errs.append((p, g, f"{np.max(np.abs(e0_sp - m0_dft)):.2e}", f"{np.max(np.abs(e1_sp - m1_dft)):.2e}"))

# 2. Single-Ring Haar-Unitary Outer/Inner Radius Identities:
sr_errs = []
for L_sr in (8, 16, 32, 64, 128, 256):
    mus = [1.0 / (5.0 - 4.0 * math.cos(2.0 * math.pi * j / L_sr)) for j in range(L_sr)]
    r_out = math.sqrt(sum(mus) / L_sr)
    r_in = (sum(1.0 / m for m in mus) / L_sr) ** -0.5
    exp_out = math.sqrt(((1.0 + math.ldexp(1.0, -L_sr)) / (1.0 - math.ldexp(1.0, -L_sr))) / 3.0)
    assert abs(r_out - exp_out) < 1e-13 and abs(r_in - INV_SQRT5) < 1e-14
    sr_errs.append((L_sr, round(r_in, 6), round(r_out, 6)))

# 3. Radial Distribution across 9 Primes {31, 73, 127, 257, 503, 683, 1009, 2003, 8191}:
rad_rows = []
for p in (31, 73, 127, 257, 503, 683, 1009, 2003, 8191):
    L, g, d, s, m0 = dft_radial_spec(p, with_shift1=False)
    _, _, _, _, m1 = dft_radial_spec(p, with_shift1=True)
    n_unit = int(np.sum(m0 > 0.999999))
    assert n_unit == g and abs(float(m0[-1]) - 1.0) < 1e-12
    rad_rows.append((
        p, L, g, d, s, n_unit,
        float(m1[-1]), float(np.percentile(m1, 99)), float(np.percentile(m1, 95)),
        float(np.median(m1)), float(m1[0]),
        100.0 * float(np.mean(m1 <= INV_SQRT3)),
        100.0 * float(np.mean((m1 >= INV_SQRT5) & (m1 <= INV_SQRT3))),
    ))

# 4. ALL 28 primes <= 10,000 with L <= 35 (incl. all 7 s=1 primes where 3 in <2>!):
is_p = [True] * 10001
is_p[0] = is_p[1] = False
for i in range(2, 101):
    if is_p[i]:
        for j in range(i * i, 10001, i):
            is_p[j] = False

smallL_28 = [p for p in range(11, 10000) if is_p[p] and ord2(p) <= 35]
assert len(smallL_28) == 28
s1_only = []
scan28 = []
for p in smallL_28:
    L, g, d, s, m1 = dft_radial_spec(p, with_shift1=True)
    if s == 1:
        s1_only.append((p, L))
    scan28.append((p, L, g, d, s, float(m1[-1]), 100.0 * float(np.mean(m1 <= INV_SQRT3))))
assert s1_only == [(11, 10), (13, 12), (19, 18), (23, 11), (29, 28), (47, 23), (71, 35)]
mean_rho_28 = sum(r[5] for r in scan28) / len(scan28)
max_28 = max(scan28, key=lambda r: r[5])
min_28 = min(scan28, key=lambda r: r[5])
assert abs(mean_rho_28 - INV_SQRT3) < 0.003

print(f"  * Fourier Factorization C_p = M_L . D_c (3x+0 D_c=I < 1e-10 vs 3x+1 D_c < 2e-14): {fact_errs}")
print(f"  * Haagerup-Larsen Single-Ring Bounds: r_in = 1/sqrt(5) = {INV_SQRT5:.6f}, r_out -> 1/sqrt(3) = {INV_SQRT3:.6f} ({sr_errs[-1]})")
print("  * Full Radial Distribution across 9 primes (3x+0 rho=1.000000 on g eigenvalues -> 3x+1 shattered to 1/sqrt(3)):")
for r in rad_rows:
    print(
        f"    - p={r[0]:4d}(L={r[1]:3d},g={r[2]:3d},d={r[3]},s={r[4]:2d}): 3x+0 #1={r[5]:3d} -> "
        f"3x+1 rho={r[6]:.6f}, p99={r[7]:.6f}, p95={r[8]:.6f}, med={r[9]:.6f}, min={r[10]:.6f}, "
        f"<=1/sqrt3={r[11]:6.2f}%, ann={r[12]:6.2f}%"
    )
print(
    f"  * Exhaustive ALL 28 primes <= 10,000 with L <= 35 (all 7 s=1 primes where 3 in <2>: {s1_only}): "
    f"mean rho = {mean_rho_28:.6f} (1/sqrt(3) = {INV_SQRT3:.6f}, diff = {mean_rho_28 - INV_SQRT3:+.6f}), "
    f"range = [{min_28[5]:.6f}@{min_28[0]}(L={min_28[1]}), {max_28[5]:.6f}@{max_28[0]}(L={max_28[1]})]"
)
print("    - All 28 primes: " + "; ".join(f"{r[0]}(L={r[1]},s={r[4]}):{r[5]:.6f}" for r in scan28))


with tempfile.TemporaryDirectory() as td:
    cp = os.path.join(td, "hh.c")
    sp = os.path.join(td, "hh.so")
    with open(cp, "w") as f:
        f.write(C_HH_SRC)
    subprocess.run(["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp], check=True)
    lib = ctypes.CDLL(sp)
    lib.run_rc_batch.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 4 + [ctypes.c_double, ctypes.c_int32] + [ctypes.c_void_p] * 9
    lib.beam_hunt_640.argtypes = [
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
    # [HH2] ONE-MILLION ROUTE-C MILESTONE: [305,003..333,335] -> 1,000,002 CASES!
    # =========================================================================
    print("\n[HH2] ONE-MILLION ROUTE-C MILESTONE: [305,003..333,335] (14,167 B=19/E=97 MOD = 85,002 CASES -> [3..333,335] = 1,000,002 CASES / 166,667 MOD!)")

    MAX_A = 333340
    spf = list(range(MAX_A))
    for i in range(2, int(MAX_A ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, MAX_A, i):
                if spf[j] == j:
                    spf[j] = i

    as_list = list(range(305003, 333336, 2))
    N_rc = len(as_list)
    assert N_rc == 14167 and 152500 + N_rc == 166667 and 166667 * 6 == 1000002
    packed = np.empty((N_rc, 12), dtype=np.uint64)
    alpf = np.empty(N_rc, dtype=np.float64)
    lgs, als = [None] * N_rc, [None] * N_rc
    POW2_240 = Decimal(1 << 240)
    DEC_S60, DEC_S65 = Decimal(SCALE60), Decimal(SCALE65)
    new_p = comp_max_pf = 0

    for i, a in enumerate(as_list):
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
        lg = Decimal(a).ln()
        al = lg / ln2
        lgs[i], als[i], alpf[i] = lg, al, float(al)
        a240 = int(al * POW2_240)
        l60 = int(lg * DEC_S60)
        l65 = int(lg * DEC_S65)
        for j in range(4):
            packed[i, j] = (a240 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF
            packed[i, 4 + j] = (l60 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF
            packed[i, 8 + j] = (l65 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF

    consts = np.array(
        u256_words(L2_60) + u256_words(U2_60) + u256_words(SCALE60) +
        u256_words(L2_65) + u256_words(U2_65) + u256_words(SCALE65),
        dtype=np.uint64,
    )
    as_arr = np.array(as_list, dtype=np.uint32)
    out_ks = np.empty((N_rc, 3), dtype=np.uint64)
    out_km = np.empty((N_rc, 3), dtype=np.uint64)
    out_kp = np.empty((N_rc, 3), dtype=np.uint64)
    out_flags = np.empty(N_rc, dtype=np.int32)
    out_e = np.empty(N_rc, dtype=np.int32)
    out_br = np.empty(N_rc, dtype=np.int32)
    out_ai = np.empty(N_rc, dtype=np.uint64)
    qm_lo = np.empty(N_rc, dtype=np.uint64)
    qm_hi = np.empty(N_rc, dtype=np.uint64)

    lib.run_rc_batch(
        N_rc, as_arr.ctypes.data, packed.ctypes.data, alpf.ctypes.data, consts.ctypes.data, c4_global, 10,
        out_ks.ctypes.data, out_flags.ctypes.data, out_e.ctypes.data, out_br.ctypes.data,
        out_ai.ctypes.data, qm_lo.ctypes.data, qm_hi.ctypes.data, out_km.ctypes.data, out_kp.ctypes.data,
    )

    assert int(np.sum((out_flags & 4) != 0)) == 0 and int(np.sum((out_flags & 1) != 0)) == N_rc
    over60_all = int(np.sum((out_flags & 2) != 0))
    le60_all = N_rc - over60_all
    max_ai_idx = int(np.argmax(out_ai))
    max_ai = (int(out_ai[max_ai_idx]), as_list[max_ai_idx])
    max_e = int(np.max(out_e))
    max_br = int(np.max(out_br))
    max_Ksm = int(np.max(out_ks))
    top_q = sorted(
        [((int(qm_hi[i]) << 64) | int(qm_lo[i]), as_list[i]) for i in range(N_rc) if qm_hi[i] or qm_lo[i] > 10 ** 19],
        reverse=True,
    )

    ones, non1 = [], []
    max_T = (0, "")
    max_st = 0
    for i, a in enumerate(as_list):
        lg, al = lgs[i], als[i]
        gp_c, gm_c = {}, {}
        for mi in range(3):
            m = mi + 1
            Km, Kp = int(out_km[i, mi]), int(out_kp[i, mi])
            if Kp not in gp_c:
                gp_c[Kp] = (int(Decimal(Kp) * al) + 1) * ln2 - Decimal(Kp) * lg
            if Km not in gm_c:
                gm_c[Km] = Decimal(Km) * lg - int(Decimal(Km) * al) * ln2
            Tp = int(Decimal(m) / (Decimal(a - 2) * gp_c[Kp]))
            Tm = int(Decimal(m) / (Decimal(a - 2) * gm_c[Km]))
            if max(Tp, Tm) > max_T[0]:
                max_T = (max(Tp, Tm), f"{a}x{'+' if Tp >= Tm else '-'}1 (m={m})")
            for sgn, Tmax in ((1, Tp), (-1, Tm)):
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

    assert non1 == [] and ones == []
    print(
        f"  * Route-C [305,003..333,335] (14,167 B=19/E=97 mod = 85,002 cases -> [3..333,335] = 1,000,002 CASES / 166,667 MOD!): "
        f"0/85,002 non-{{1}} & 0/85,002 {{1}}!"
    )
    print(
        f"    - SCALE65 closure: {le60_all:,d}/14,167 ({100.0 * le60_all / N_rc:.2f}%) <= SCALE60 ({over60_all:,d} > SCALE60, "
        f"{100.0 * over60_all / N_rc:.2f}% needing SCALE65), closed 0/14,167 > SCALE65 (0/166,667 across 1,000,002 cases!)"
    )
    print(
        f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, "
        f"{new_p:,d} new primes + {N_rc - new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, "
        f"max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
    )
    print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:5]]}")

    # =========================================================================
    # [HH3] FIRST EXPLICIT d = +80 WITNESS & 20-POINT VIGESIMAL 4Z LADDER
    # =========================================================================
    print("\n[HH3] FIRST EXPLICIT d = +80 WITNESS (S_{550}, 640-BIT BEAM, 20-POINT VIGESIMAL 4Z LADDER)")

    min_o = [0]
    oo = 0
    for t in range(1, 640):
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
            assert sorted({r % 128 for r in S8 if ((r + 80) % M) in bm}) == [31, 47, 79, 95, 111, 127]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w10 = (ctypes.c_uint64 * 10)()
    lib.beam_hunt_640(580, 600, 80, 0.0, 95, 530, ctypes.byref(kc), ctypes.byref(oc), w10, ctypes.byref(dpc))
    r1_80 = sum(int(w10[i]) << (64 * i) for i in range(10))
    assert (kc.value, oc.value) == (550, 348) and min_o[550] == 348
    assert r1_80 < (1 << 550) and r1_80 % 128 == 95 and r1_80 % 64 == 31

    o80_0, v80_0, dc80_0, t80_0 = verify_pair_exact(r1_80, r1_80 + 80, 550)
    o80_a, v80_a, dc80_a, _ = verify_pair_exact((1 << 590) + r1_80, (1 << 590) + r1_80 + 80, 550)
    assert o80_0 == o80_a == 348 and dc80_0 == dc80_a == 80 * (3 ** 348)

    vigesimal = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228),
        (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330), (52, 348, 363), (56, 374, 387), (60, 400, 421), (64, 425, 443),
        (68, 450, 468), (72, 480, 497), (76, 500, 523), (80, 530, 550),
    ]
    mx_d = sum(d for d, _, _ in vigesimal) / 20
    my_d = sum(k for _, _, k in vigesimal) / 20
    slp_d = sum((d - mx_d) * (k - my_d) for d, _, k in vigesimal) / sum((d - mx_d) ** 2 for d, _, _ in vigesimal)
    int_d = my_d - slp_d * mx_d

    print("  * S_8 Lock-In for d=+80 (invariant K=8..16): ONLY 6/128 classes {31,47,79,95,111,127} mod 128 ({15,31,47,63} mod 64)!")
    print(f"  * First Explicit d=+80 Witness (640-bit Beam w=600, 95 mod 128, K=530 delta={dpc.value:.5f}): r1={r1_80:,d} (<2^550, mod64=31, mod128=95), r2=r1+80!")
    print(f"    - Exact S_550 merge (o=348 == MIN_O[550], c1-c2=80*3^348) verified at off=0 (val={v80_0:,d}) & off=2^590 (val={v80_a:,d}), tails={t80_0}!")
    print(f"  * 4Z 20-Point Vigesimal Ladder K_min(d)/d (d=4..80): [(80, 550, {550/80:.4f})] | 20-pt OLS ~ {slp_d:.4f}*d + {int_d:.4f} (550/80=6.8750!)")

    # =========================================================================
    # [HH4] m = 101..105 [5..31], m = 161..164 [3..1,001], & DR [651..699] (<= 250)
    # =========================================================================
    print("\n[HH4] m = 101..105 [5..31] (ENTERING 2ND CENTURY!), m = 161..164 [3..1,001] (CLOSING m <= 164!), & DR [651..699] (<= 250)")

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

    for m_val in (101, 102, 103, 104, 105):
        mb, bg, pr, sb, f1, _ = census_m_c(m_val, range(5, 32, 2))
        assert pr == sb == [] and f1 == 0 and bg == 28
        print(f"  * m={m_val} [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb}, B>1={bg}/28, 0 prim {m_val}-cycles (sub=[], 0 {{1}})")

    for m_val, exp_sub, exp_x1 in (
        (161, [], []),
        (162, [("181x+1", 1215, 2, (27, 611)), ("181x+1", 1215, 2, (35, 99))], [("5x+1", 405, 2)]),
        (163, [], []),
        (164, [("181x+1", 1230, 2, (27, 611)), ("181x+1", 1230, 2, (35, 99))], [("5x+1", 410, 2)]),
    ):
        mb, bg, pr, sb, f1, x1 = census_m_c(m_val, range(3, 1002, 2), check_x1=True)
        assert pr == [] and sb == exp_sub and f1 == 4 and x1 == exp_x1
        extra = "sub=[], fixed1_k0=4, x0=1=[]" if not exp_sub else f"sub=2: 2x 181x+1 2-cyc, fixed1_k0=4, x0=1={exp_x1[0]}"
        print(f"  * m={m_val} [3..1,001] (500 mod = 1,000 signs): max_B_min={mb}, B>1={bg}/1,000, 0 prim {m_val}-cycles ({extra})")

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

    for a_val in range(651, 700, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        print(
            f"  * DR ({a_val}x+-1 <=250): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; "
            f"{lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY"
        )

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT HH ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
