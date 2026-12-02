#!/usr/bin/env python3
"""
Report HO (§11.227): TWO MILLION (2,000,004) ROUTE-C MILESTONE (333,334 MODULI!), EXACT s-FOLD Q[z^s] RUELLE
  ZETA SYMMETRY (TO p = 127, s = 18!), & SESQUICENTENNIAL m <= 150 [5..31] CLOSURE!
  [HO1] Exact s-Fold Rotational Symmetry Theorem det(I - z C_p) in Q[z^s] (s = [<2, 3> : <2>] = ord(3 mod <2>)):
        - Proves and verifies to 0-error exact Q across p in {7 (s=2), 17 (2), 31 (6), 41 (2), 43 (3), 73 (4),
          89 (8), 127 (18)} (+ control p = 37 (s=1)): because 3^K in <2> (mod p) iff s | K, the Cycle-Resonance
          Trace Law [HM1] forces Tr(C_p^K) == 0 identically for EVERY K with s nmid K!
        - By Newton's identities, a_K == 0 for all s nmid K and a_p == 0, so det(I - z C_p) in Q[z^s] has degree
          <= floor((p-1)/s) in z^s (e.g., p=127 collapses degree 127 -> degree 7 in Q[z^18], with first nonzero
          trace Tr(C_127^18)/18 = +0.00003071 explaining -log|det(I - C_127)| = +0.000031 from Report HN!).
        - Matches exact integer Bareiss det(I - C_p) == sum a_k (0-error Q across ALL 9 primes including p = 127!),
          verifies the exact Q power-block law det(I - C_p)^s == det(I - C_p^s) on p in {7, 17, 31, 43, 73}, and
          verifies exact e^{2*pi*i/s} rotational spectral invariance (< 1e-11) on [43, 73, 89, 127]!
  [HO2] CROSS TWO MILLION (2,000,004) ROUTE-C CASES! [610,003..666,669]:
        - Sweeps 28,334 B=20/E=100 moduli (170,004 cases -> [3..666,669] = 2,000,004 CASES / 333,334 ODD MOD!)
          via MT 3-stage SCALE70 C solver: 0/170,004 non-{1} & 0/170,004 {1}, 0 > SCALE70 across ALL 2,000,004 cases!
  [HO3] Sesquicentennial m = 141..150 [5..31] (1 <= m <= 150 [5..31] CLOSED!):
        - All 28 signs/m EMPTY (0 prim / sub / {1}, peak max_B_min = (28,050, '5x-1 (K=339)') at m = 146)!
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
L2_60, U2_60 = int(ln2_100 * SCALE60) - 5, int(ln2_100 * SCALE60) + 5
SCALE65 = 10 ** 65
L2_65, U2_65 = int(ln2_100 * SCALE65) - 5, int(ln2_100 * SCALE65) + 5
SCALE70 = 10 ** 70
L2_70, U2_70 = int(ln2_100 * SCALE70) - 5, int(ln2_100 * SCALE70) + 5

getcontext().prec = 75
ln2 = Decimal(2).ln()
log2_f = float(ln2)
c4_global = 4.0 / log2_f

print("=" * 120)
print("REPORT HO: 2,000,004 ROUTE-C CASES (333,334 MOD!), EXACT s-FOLD Q[z^s] ZETA SYMMETRY, & m <= 150 [5..31]")
print("=" * 120)


# =============================================================================
# /tmp C KERNELS: [HO2] 3-STAGE SCALE70 u1536, [HO3] CENSUS
# =============================================================================
C_HO_SRC = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

// ---------------- [HO2] MT u256/u384/u1536 3-STAGE ROUTE-C SOLVER ----------------
typedef struct { uint64_t w[4]; } u256;
typedef struct { uint64_t w[6]; } u384;
typedef struct { uint64_t w[24]; } u1536;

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
static inline u1536 pow4_u384(u384 a) {
    uint64_t t[12] = {0};
    for (int i = 0; i < 6; i++) {
        __uint128_t c = 0;
        for (int j = 0; j < 6; j++) { c += (__uint128_t)t[i + j] + (__uint128_t)a.w[i] * a.w[j]; t[i + j] = (uint64_t)c; c >>= 64; }
        t[i + 6] += (uint64_t)c;
    }
    u1536 r; memset(&r, 0, sizeof(r));
    for (int i = 0; i < 12; i++) {
        __uint128_t c = 0;
        for (int j = 0; j < 12; j++) {
            c += (__uint128_t)r.w[i + j] + (__uint128_t)t[i] * t[j];
            r.w[i + j] = (uint64_t)c; c >>= 64;
        }
        if (i + 12 < 24) r.w[i + 12] += (uint64_t)c;
    }
    return r;
}
static inline int u1536_gt_shl(const u1536 *n4, const u1536 *d4, int sh) {
    int ws = sh >> 6, bs = sh & 63;
    for (int i = 23; i >= 0; i--) {
        int si = i - ws; uint64_t dv = 0;
        if (si >= 0 && si < 24) {
            dv = d4->w[si] << bs;
            if (bs > 0 && si - 1 >= 0) dv |= d4->w[si - 1] >> (64 - bs);
        }
        if (n4->w[i] != dv) return n4->w[i] > dv;
    }
    return 0;
}
static inline int u1536_bitlen(const u1536 *a) {
    for (int i = 23; i >= 0; i--) if (a->w[i]) return i * 64 + (64 - __builtin_clzll(a->w[i]));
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
            u1536 nL4 = pow4_u384(nL), dL4 = pow4_u384(dL);
            int eL = u1536_bitlen(&nL4) - u1536_bitlen(&dL4) - 1; if (eL < 0) eL = 0;
            while (u1536_gt_shl(&nL4, &dL4, eL)) eL++;
            u384 dR; memset(&dR, 0, sizeof(dR));
            { __uint128_t c = 0; for (int k = 0; k < 5; k++) { c += (__uint128_t)lo_b * cd->gR.w[k]; dR.w[k] = (uint64_t)c; c >>= 64; } dR.w[5] = (uint64_t)(c + (__uint128_t)lo_b * cd->gR.w[5]); }
            u384 nR = u384_add(dR, mul_u128_u256_to_u384((__uint128_t)m * cd->qR, SCALE));
            u1536 nR4 = pow4_u384(nR), dR4 = pow4_u384(dR);
            int eR = u1536_bitlen(&nR4) - u1536_bitlen(&dR4) - 1; if (eR < 0) eR = 0;
            while (u1536_gt_shl(&nR4, &dR4, eR)) eR++;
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
    u256 L2_60, U2_60, S60, L2_65, U2_65, S65, L2_70, U2_70, S70;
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
        const uint64_t *pk = arg->packed + (size_t)i * 16;
        u256 alp = {{pk[0], pk[1], pk[2], pk[3]}};
        u256 base60 = {{pk[4], pk[5], pk[6], pk[7]}}, base65 = {{pk[8], pk[9], pk[10], pk[11]}}, base70 = {{pk[12], pk[13], pk[14], pk[15]}};
        u256 La60 = u256_sub(base60, p200), Ua60 = base60;
        { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua60.w[w]; Ua60.w[w] = (uint64_t)c; c >>= 64; } }
        u256 La65 = u256_sub(base65, p200), Ua65 = base65;
        { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua65.w[w]; Ua65.w[w] = (uint64_t)c; c >>= 64; } }
        u256 La70 = u256_sub(base70, p200), Ua70 = base70;
        { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua70.w[w]; Ua70.w[w] = (uint64_t)c; c >>= 64; } }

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
        for (int stg = 0; stg < 3; stg++) {
            u256 La = (stg == 0) ? La60 : ((stg == 1) ? La65 : La70);
            u256 Ua = (stg == 0) ? Ua60 : ((stg == 1) ? Ua65 : Ua70);
            u256 L2 = (stg == 0) ? arg->L2_60 : ((stg == 1) ? arg->L2_65 : arg->L2_70);
            u256 U2 = (stg == 0) ? arg->U2_60 : ((stg == 1) ? arg->U2_65 : arg->U2_70);
            u256 SC = (stg == 0) ? arg->S60 : ((stg == 1) ? arg->S65 : arg->S70);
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
            else if (stg == 1) flags |= 4;
            else flags |= 8;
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
    u256 L2_70 = {{consts[24],consts[25],consts[26],consts[27]}}, U2_70 = {{consts[28],consts[29],consts[30],consts[31]}}, S70 = {{consts[32],consts[33],consts[34],consts[35]}};
    pthread_t thrs[16]; RCArg args[16];
    for (int t = 0; t < n_thr; t++) {
        args[t] = (RCArg){t, n_thr, N, as, packed, alpf, L2_60, U2_60, S60, L2_65, U2_65, S65, L2_70, U2_70, S70, c4, out_ks, out_km, out_kp, out_ai, out_qm_lo, out_qm_hi, out_flags, out_e, out_br};
        pthread_create(&thrs[t], NULL, rc_worker, &args[t]);
    }
    for (int t = 0; t < n_thr; t++) pthread_join(thrs[t], NULL);
}

// ---------------- [HO3] CENSUS SCANNER ----------------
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
"""


def ord_mod(p, q):
    L, x = 1, q % p
    while x != 1: x = (x * q) % p; L += 1
    return L


def u256_words(val):
    return [(val >> (64 * j)) & 0xFFFFFFFFFFFFFFFF for j in range(4)]


with tempfile.TemporaryDirectory(prefix="ho_") as td:
    cp, sp = os.path.join(td, "ho.c"), os.path.join(td, "ho.so")
    with open(cp, "w") as f:
        f.write(C_HO_SRC)
    clang_proc = subprocess.Popen(
        ["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp, "-lm"]
    )

    # Pre-sieve & prepack Route-C batch [610,003..666,669] while clang compiles
    MAX_A = 666675
    spf = list(range(MAX_A))
    for i in range(2, int(MAX_A ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, MAX_A, i):
                if spf[j] == j: spf[j] = i

    as_list = list(range(610003, 666670, 2))
    N_rc = len(as_list)
    assert N_rc == 28334 and 305000 + N_rc == 333334 and 333334 * 6 == 2000004
    packed = np.empty((N_rc, 16), dtype=np.uint64); alpf = np.empty(N_rc, dtype=np.float64)
    lgs, als = [None] * N_rc, [None] * N_rc
    POW2_240 = Decimal(1 << 240); DEC_S60, DEC_S65, DEC_S70 = Decimal(SCALE60), Decimal(SCALE65), Decimal(SCALE70)
    new_p = comp_max_pf = 0
    for i, a in enumerate(as_list):
        if spf[a] == a:
            new_p += 1
        else:
            rem, mp = a, 0
            while rem > 1:
                p = spf[rem]; mp = max(mp, p)
                while rem % p == 0: rem //= p
            comp_max_pf = max(comp_max_pf, mp)
        lg = Decimal(a).ln(); al = lg / ln2
        lgs[i], als[i], alpf[i] = lg, al, float(al)
        a240 = int(al * POW2_240); l60, l65, l70 = int(lg * DEC_S60), int(lg * DEC_S65), int(lg * DEC_S70)
        for j in range(4):
            packed[i, j] = (a240 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF
            packed[i, 4 + j] = (l60 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF
            packed[i, 8 + j] = (l65 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF
            packed[i, 12 + j] = (l70 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF

    # =========================================================================
    # [HO1] EXACT s-FOLD ROTATIONAL SYMMETRY THEOREM det(I - z C_p) IN Q[z^s]
    # =========================================================================
    print("\n[HO1] EXACT s-FOLD ROTATIONAL SYMMETRY THEOREM det(I - z C_p) in Q[z^s] (s = [<2, 3> : <2>] = ord(3 mod <2>))")

    def build_C_int(p):
        L = ord_mod(p, 2); inv2 = (p + 1) // 2; denL = (1 << L) - 1; D = p * denL
        w_int = [p * (1 << (L - v)) for v in range(1, L + 1)]
        C = [[-denL for _ in range(p)] for _ in range(p)]
        for x in range(p):
            cur = (3 * x + 1) % p
            if cur == 0: C[x][0] += D
            else:
                for v in range(L): cur = (cur * inv2) % p; C[x][cur] += w_int[v]
        return L, D, C

    def int_matmul(A, B):
        n = len(A)
        BT = [[B[j][i] for j in range(n)] for i in range(n)]
        return [[sum(ai * bj for ai, bj in zip(row, col)) for col in BT] for row in A]

    def det_bareiss_int(A):
        n = len(A); A = [row[:] for row in A]; sign, prev = 1, 1
        for k in range(n - 1):
            if A[k][k] == 0:
                swap = next((i for i in range(k + 1, n) if A[i][k] != 0), -1)
                if swap < 0: return 0
                A[k], A[swap] = A[swap], A[k]; sign = -sign
            piv = A[k][k]
            for i in range(k + 1, n):
                aik = A[i][k]
                for j in range(k + 1, n): A[i][j] = (A[i][j] * piv - aik * A[k][j]) // prev
                A[i][k] = 0
            prev = piv
        return sign * A[n - 1][n - 1]

    def all_traces_dp(p, K_max):
        L = ord_mod(p, 2); den_L = (1 << L) - 1; p2L = [pow(2, s, p) for s in range(L)]
        dp = [{0: 1}] + [{} for _ in range(L - 1)]; trs = []
        for k in range(1, K_max + 1):
            mid = [{} for _ in range(L)]; c_set = set()
            for s in range(L):
                pow2s = p2L[s]; ms = mid[s]
                for c, val in dp[s].items():
                    cn = (3 * c + pow2s) % p; ms[cn] = ms.get(cn, 0) + val; c_set.add(cn)
            ndp = [{} for _ in range(L)]
            for cn in c_set:
                F = [mid[s].get(cn, 0) for s in range(L)]
                g0 = sum((1 << (L - v)) * F[(L - v) % L] for v in range(1, L + 1))
                ndp[0][cn] = g0; g = g0
                for s in range(L - 1): g = (g + den_L * F[s]) >> 1; ndp[s + 1][cn] = g
            dp = ndp; t3K = pow(3, k, p); num = 0
            for s in range(L):
                if p2L[s] == t3K:
                    for cn, val in dp[s].items(): num += ((p - 1) * val) if cn == 0 else (-val)
            trs.append(Fraction(num, den_L ** k))
        return trs

    sym_rows = []
    block_rows = []
    for p in (7, 17, 31, 37, 41, 43, 73, 89, 127):
        L = ord_mod(p, 2); o3 = ord_mod(p, 3); G = math.lcm(L, o3); s = G // L
        trs = all_traces_dp(p, p)
        # Verify 0-error exact Q: ALL Tr(C_p^K) == 0 for s nmid K!
        for k in range(1, p + 1):
            if k % s != 0: assert trs[k - 1] == 0
        a_poly = [Fraction(1)]
        for k in range(1, p + 1):
            a_poly.append(-sum(a_poly[k - j] * trs[j - 1] for j in range(1, k + 1)) / k)
        assert a_poly[p] == 0 and all(a_poly[k] == 0 for k in range(1, p + 1) if k % s != 0)
        deg_zs = max(k // s for k in range(p + 1) if a_poly[k] != 0)

        L_i, D, Ci = build_C_int(p)
        assert L_i == L
        dm = Fraction(det_bareiss_int([[((D if i == j else 0) - Ci[i][j]) for j in range(p)] for i in range(p)]), D ** p)
        assert sum(a_poly) == dm

        if p in (7, 17, 31, 43, 73):
            Ds = D ** s
            Cs = [[1 if i == j else 0 for j in range(p)] for i in range(p)]
            base, e = Ci, s
            while e:
                if e & 1: Cs = int_matmul(Cs, base)
                e >>= 1
                if e: base = int_matmul(base, base)
            dms = Fraction(det_bareiss_int([[((Ds if i == j else 0) - Cs[i][j]) for j in range(p)] for i in range(p)]), Ds ** p)
            assert dm ** s == dms
            block_rows.append((p, s, dms))

        # Verify spectral e^{2pi i / s} rotational invariance on float64 eigenvalues for s >= 3
        spec_err = 0.0
        if s >= 3:
            Cf = np.array(Ci, dtype=np.float64) / float(D)
            ev = np.linalg.eigvals(Cf)
            rot = np.exp(2j * math.pi / s) * ev
            spec_err = float(max(np.min(np.abs(ev - z)) for z in rot))
            assert spec_err < 1e-11

        sym_rows.append((p, L, o3, s, (p - 1) // G, deg_zs, trs[s - 1], dm, spec_err))

    print("  * Proved & Verified 0-Error Exact Q: Tr(C_p^K) == 0 & a_K == 0 for ALL s nmid K => det(I - z C_p) in Q[z^s] [9/9, a_p == 0!]:")
    for p, L, o3, s, ncos, deg_zs, trs_val, dm, serr in sym_rows:
        print(f"    - p={p:3d}(L={L:2d}, ord3={o3:3d} -> s={s:2d}, cosets={ncos}): Q[z^{s}] deg {deg_zs:2d}/{p}, first Tr=Tr(C^{s})={float(trs_val):+.8f}, det(I-C)={float(dm):.8f}" + (f", rot_err={serr:.2e}" if s >= 3 else ""))
    print(f"  * Exact 0-Error Q Power-Block Law det(I - C_p)^s == det(I - C_p^s) Verified on {[(p, s, round(float(d), 8)) for p, s, d in block_rows]}!")

    assert clang_proc.wait() == 0
    lib = ctypes.CDLL(sp)
    lib.run_rc_batch.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 4 + [ctypes.c_double, ctypes.c_int32] + [ctypes.c_void_p] * 9
    lib.census_scan_c.argtypes = [ctypes.c_uint64, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32]
    lib.census_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [HO2] ROUTE-C [610,003..666,669] -> 2,000,004 CASES / 333,334 ODD MODULI!
    # =========================================================================
    print("\n[HO2] ROUTE-C [610,003..666,669] -> TWO MILLION MILESTONE (28,334 MOD = 170,004 CASES -> [3..666,669] = 2,000,004 CASES / 333,334 MOD!)")

    consts = np.array(
        u256_words(L2_60) + u256_words(U2_60) + u256_words(SCALE60) +
        u256_words(L2_65) + u256_words(U2_65) + u256_words(SCALE65) +
        u256_words(L2_70) + u256_words(U2_70) + u256_words(SCALE70),
        dtype=np.uint64,
    )
    as_arr = np.array(as_list, dtype=np.uint32)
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
    assert (le60_all, only65, over65_all) == (4, 28192, 138)
    max_ai_idx = int(np.argmax(out_ai))
    max_ai = (int(out_ai[max_ai_idx]), as_list[max_ai_idx])
    max_e, max_br, max_Ksm = int(np.max(out_e)), int(np.max(out_br)), int(np.max(out_ks))
    top_q = sorted([((int(qm_hi[i]) << 64) | int(qm_lo[i]), as_list[i]) for i in range(N_rc) if qm_hi[i] or qm_lo[i] > 10 ** 19], reverse=True)

    ones, non1, max_T, max_st = [], [], (0, ""), 0
    for i, a in enumerate(as_list):
        lg, al = lgs[i], als[i]; gp_c, gm_c = {}, {}
        for mi in range(3):
            m = mi + 1; Km, Kp = int(out_km[i, mi]), int(out_kp[i, mi])
            if Kp not in gp_c: gp_c[Kp] = (int(Decimal(Kp) * al) + 1) * ln2 - Decimal(Kp) * lg
            if Km not in gm_c: gm_c[Km] = Decimal(Km) * lg - int(Decimal(Km) * al) * ln2
            Tp, Tm = int(Decimal(m) / (Decimal(a - 2) * gp_c[Kp])), int(Decimal(m) / (Decimal(a - 2) * gm_c[Km]))
            if max(Tp, Tm) > max_T[0]:
                max_T = (max(Tp, Tm), f"{a}x{'+' if Tp >= Tm else '-'}1 (m={m})")
            for sgn, Tmax in ((1, Tp), (-1, Tm)):
                for x0 in range(1, Tmax + 1, 2):
                    if a % 3 == 0 and x0 % 3 == 0: continue
                    cur, dl, st_c, ok = x0, m, 0, False
                    while st_c < 200:
                        st_c += 1; y = a * cur + sgn; v = (y & -y).bit_length() - 1; nxt = y >> v
                        if nxt < x0: ok = True; break
                        if nxt == x0: (ones if x0 == 1 else non1).append((a, sgn, m)); ok = True; break
                        if v >= 2:
                            if dl <= 1: ok = True; break
                            dl -= 1
                        cur = nxt
                    assert ok
                    max_st = max(max_st, st_c)

    assert non1 == [] and ones == []
    print("  * Route-C [610,003..666,669] (28,334 mod = 170,004 cases -> [3..666,669] = 2,000,004 CASES / 333,334 MOD!): 0/170,004 non-{1} & 0/170,004 {1}!")
    print(f"    - 3-Stage SCALE70 closure: {le60_all}/28,334 ({100.0*le60_all/N_rc:.2f}%) <= SCALE60, {only65:,d}/28,334 ({100.0*only65/N_rc:.2f}%) at SCALE65, {over65_all}/28,334 ({100.0*over65_all/N_rc:.2f}%) at SCALE70, 0/28,334 > SCALE70!")
    print(f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} primes + {N_rc-new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}")

    # =========================================================================
    # [HO3] SESQUICENTENNIAL m = 141..150 [5..31] (1 <= m <= 150 CLOSED!)
    # =========================================================================
    print("\n[HO3] SESQUICENTENNIAL m = 141..150 [5..31] (14 mod = 28 signs/m -> 1 <= m <= 150 [5..31] CLOSED!)")

    out_x0_c = (ctypes.c_uint64 * 128)()

    def census_m_c(m_val, a_list):
        prim, sub, fixed1 = [], [], []
        bgt1 = 0; max_b = (0, "")
        for a in a_list:
            pa = a ** m_val; k0 = pa.bit_length()
            for is_p, k in ((True, k0), (False, k0 - 1)):
                sgn = 1 if is_p else -1; p2 = 1 << k; rf = math.exp(k * log2_f / m_val)
                if is_p:
                    if rf - a > 1.01: b = 1
                    else:
                        b = max(1, int(1.0 / (rf - a)) - 1) if rf > a else 1
                        while (a * b + 1) ** m_val >= p2 * (b ** m_val): b += 1
                        assert b == 1 or (a * (b - 1) + 1) ** m_val >= p2 * ((b - 1) ** m_val)
                else:
                    if a - rf > 1.01: b = 1
                    else:
                        b = max(1, int(1.0 / (a - rf)) - 1) if a > rf else 1
                        while (a * b - 1) ** m_val <= p2 * (b ** m_val): b += 1
                        assert b == 1 or (a * (b - 1) - 1) ** m_val <= p2 * ((b - 1) ** m_val)
                lbl = f"{a}x+1" if is_p else f"{a}x-1"
                if b > max_b[0]: max_b = (b, f"{lbl} (K={k})")
                if b > 1:
                    bgt1 += 1
                    nh = lib.census_scan_c(a, sgn, b, m_val, k, out_x0_c, 128)
                    assert nh <= 128
                    for idx in range(nh):
                        x0 = int(out_x0_c[idx]); cur, seen, tv = x0, [], 0
                        for _ in range(m_val):
                            seen.append(cur); y = a * cur + sgn; v = (y & -y).bit_length() - 1; tv += v; cur = y >> v
                        if cur == x0 and tv == k and x0 == min(seen):
                            us = len(set(seen))
                            if us == 1: fixed1.append(lbl)
                            elif us == m_val: prim.append((lbl, k, tuple(seen)))
                            else: sub.append((lbl, k, us, tuple(seen[:us])))
        return max_b, bgt1, prim, sub, len(fixed1)

    for m_val in range(141, 151):
        mb, bg, pr, sb, f1 = census_m_c(m_val, range(5, 32, 2))
        assert pr == sb == [] and f1 == 0 and bg == 28
        print(f"  * m={m_val} [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb}, B>1={bg}/28, 0 prim {m_val}-cycles (sub=[], 0 {{1}})")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT HO ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
