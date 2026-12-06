#!/usr/bin/env python3
"""
Report HZ (§11.238): FIVE MILLION (5,000,004) ROUTE-C MILESTONE (833,334 ODD MODULI!),
  TIGHT K = 16 (14.35M ST, 0.888!) KLParams, LEAN 4 FINITE-x_0 BLUEPRINT FOR 5x+1 (3/8) & 7x+1 (1/5),
  FIRST d = +144 (12^2) WITNESS (S_978), & DR [1,251..1,299] (<= 250)!
  [HZ1] FIVE MILLION (5,000,004) ROUTE-C MILESTONE [1,500,003..1,666,669] (83,334 B=21/E=103 mod = 500,004 cases):
        - Cumulative [3..1,666,669] = 5,000,004 CASES / 833,334 ODD MODULI!
        - Full 4-stage SCALE75 u1536 MT solver + MT verify_tmax_scan + Decimal checks (0 non-{1}, 0 {1}, 0 > SCALE75!).
  [HZ2] Tight K = 16 (14,348,907 st) KLParams (0.888!) + Complete 5x+1 (K=5, 3/8) & 7x+1 (K=4, 1/5) Lean Blueprint:
        - Warm-starts K = 16 from kl3_k15_g22_25.txt in 8T C: checks g = 111/125 = 0.888 (mu = 1061/1051,
          rho = 2734/2705, t0 = 65, sl > 0) + M_1(w) + finite x_0 + EngineA_c!
        - Audits raw ax+1 ord2-step weighted difference inequality across 32,001 rational q in [0..4000] (bad = 0!)
          and outputs complete zero-gap discrete-Mellin KLParams + weights for 5x+1 (K=5, g=3/8) and 7x+1 (K=4, g=1/5).
  [HZ3] First Explicit d = +144 (12^2) Witness (u1024 beam, S_8 lock-in {31, 47, 63, 95, 111} mod 128, 36-pt ladder)
        & DR [1,251..1,299] (<= 250) (25 mod = 50 signs -> 50/50 EMPTY, closing [21..1,299] = 1,280 signs!).
"""

import ctypes
from decimal import Decimal, getcontext
import hashlib
import math
import os
from pathlib import Path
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

ROOT = Path("/Users/tony/math")
CERT_DIR = ROOT / "experiments" / "certificates"

print("=" * 124)
print("REPORT HZ: 5,000,004 ROUTE-C CASES (833,334 MOD!), K=16 (0.888) KLParams, 5x+1/7x+1 LEAN BLUEPRINT, d=+144, & DR [1251..1299]")
print("=" * 124)


# =============================================================================
# /tmp C KERNELS: [HZ1] PACK+RC-u1536+TMAX-MT, [HZ2] K=16-MT + 5x/7x AUDIT, [HZ3] u1024-BEAM + u16k-DR
# =============================================================================
C_HZ_SRC = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>

#define NT 8
static inline void spin_wait(atomic_int *arr, atomic_int *gen) {
    int g = atomic_load_explicit(gen, memory_order_relaxed);
    if (atomic_fetch_add_explicit(arr, 1, memory_order_acq_rel) == NT - 1) {
        atomic_store_explicit(arr, 0, memory_order_relaxed);
        atomic_fetch_add_explicit(gen, 1, memory_order_release);
    } else {
        while (atomic_load_explicit(gen, memory_order_acquire) == g) {}
    }
}

// ---------------- [HZ1] MT u320 PACKER + 4-STAGE SCALE75 ROUTE-C + MT TMAX VERIFY ----------------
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
    uint64_t x0 = (uint64_t)x, x1 = (uint64_t)(x >> 64); u384 r = {{0,0,0,0,0,0}}; __uint128_t c = 0;
    for (int j = 0; j < 4; j++) { c += (__uint128_t)x0 * y.w[j]; r.w[j] = (uint64_t)c; c >>= 64; } r.w[4] = (uint64_t)c; c = 0;
    for (int j = 0; j < 4; j++) { c += (__uint128_t)r.w[j + 1] + (__uint128_t)x1 * y.w[j]; r.w[j + 1] = (uint64_t)c; c >>= 64; } r.w[5] = (uint64_t)c; return r;
}
static inline u384 u384_add(u384 a, u384 b) { __uint128_t c = 0; for (int i = 0; i < 6; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static double u384_to_double(u384 a) { double r = 0.0, s = 1.0; for (int i = 0; i < 6; i++) { r += (double)a.w[i] * s; s *= 18446744073709551616.0; } return r; }
static inline u1536 pow4_u384(u384 a) {
    uint64_t t[12] = {0};
    for (int i = 0; i < 6; i++) { __uint128_t c = 0; for (int j = 0; j < 6; j++) { c += (__uint128_t)t[i + j] + (__uint128_t)a.w[i] * a.w[j]; t[i + j] = (uint64_t)c; c >>= 64; } t[i + 6] += (uint64_t)c; }
    u1536 r; memset(&r, 0, sizeof(r));
    for (int i = 0; i < 12; i++) { __uint128_t c = 0; for (int j = 0; j < 12; j++) { c += (__uint128_t)r.w[i + j] + (__uint128_t)t[i] * t[j]; r.w[i + j] = (uint64_t)c; c >>= 64; } if (i + 12 < 24) r.w[i + 12] += (uint64_t)c; }
    return r;
}
static inline int u1536_gt_shl(const u1536 *n4, const u1536 *d4, int sh) {
    int ws = sh >> 6, bs = sh & 63;
    for (int i = 23; i >= 0; i--) {
        int si = i - ws; uint64_t dv = 0;
        if (si >= 0 && si < 24) { dv = d4->w[si] << bs; if (bs > 0 && si - 1 >= 0) dv |= d4->w[si - 1] >> (64 - bs); }
        if (n4->w[i] != dv) return n4->w[i] > dv;
    }
    return 0;
}
static inline int u1536_bitlen(const u1536 *a) { for (int i = 23; i >= 0; i--) if (a->w[i]) return i * 64 + (64 - __builtin_clzll(a->w[i])); return 0; }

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
            __uint128_t en128 = cands[i].en; double en = (en128 < 100000000ULL) ? (double)en128 : 1e8;
            if (en * 400.0 < (double)Dnum) continue;
            double mrL = m * cands[i].rL, mrR = m * cands[i].rR;
            int bL = 0; if (mrL > 1.0) { int exp; frexp(mrL, &exp); bL = exp + 1; }
            int bR = 0; { int exp; frexp(mrR + 1.0, &exp); bR = exp + 1; }
            int e1 = 4 * (bL > bR ? bL : bR); double hi_d = (double)((e1 * Dnum) / 400 + 4);
            int32_t hi = (en < hi_d) ? (int32_t)en : (int32_t)hi_d;
            if (hi <= 0) continue;
            int32_t eL_hi = (mrL > hi) ? (int32_t)ceil(c4 * log(mrL / hi) + 1e-12) : 0;
            int32_t eR_hi = (int32_t)ceil(c4 * log(1.0 + mrR / hi) + 1e-12);
            int32_t em_hi = (eL_hi > eR_hi) ? eL_hi : eR_hi;
            if ((int64_t)em_hi * Dnum > (int64_t)400 * hi) continue;
            int32_t lo = ((em_hi * Dnum + 399) / 400); if (lo < 1) lo = 1; int32_t hi_b = hi;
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
                if ((int64_t)em * Dnum <= (int64_t)400 * mid) hi_b = mid; else lo = mid + 1;
            }
            brs[nb++] = (BrC){lo, i, en128};
        }
        if (nb == 0) return 0; qsort(brs, nb, sizeof(BrC), cmp_brc);
        __uint128_t cur_end = 0; int has_cur = 0, best_st = -1;
        for (int j = 0; j < nb; j++) {
            if (!has_cur || (__uint128_t)brs[j].lo > cur_end + 1) { best_st = brs[j].lo; cur_end = brs[j].en; has_cur = 1; }
            else if (brs[j].en > cur_end) cur_end = brs[j].en;
            if (cur_end >= k0) break;
        }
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
static inline int add_cand(
    Cand *buf, int nc, __uint128_t pL, __uint128_t qL, __uint128_t pR, __uint128_t qR,
    u256 La, u256 Ua, u256 L2, u256 U2, u256 SCALE, __uint128_t *max_en
) {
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
void run_rc_batch(
    int32_t N, const uint32_t *as, const uint64_t *packed, const double *alpf, const uint64_t *tbl_w5,
    const uint64_t *consts, double c4, int32_t n_thr,
    uint64_t *out_ks, int32_t *out_flags, int32_t *out_e, int32_t *out_br,
    uint64_t *out_ai, uint64_t *out_qm_lo, uint64_t *out_qm_hi, uint64_t *out_km, uint64_t *out_kp
) {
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

typedef struct {
    int32_t tid, nt, N; const uint32_t *as; const uint64_t *packed, *out_km, *out_kp;
    u256 L2_70, U2_70; uint64_t *out_t_per_a; int32_t non1, oc, mst, err;
} VTMArg;
static void *vtmax_worker(void *vp) {
    VTMArg *arg = (VTMArg *)vp;
    int non1 = 0, oc = 0, mst = 0, err = 0;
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
                        st_c++; __uint128_t y = (__uint128_t)a * cur + sgn;
                        uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
                        int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
                        __uint128_t nxt = y >> v;
                        if (nxt < x0) { ok = 1; break; }
                        if (nxt == x0) { if (x0 == 1) oc++; else non1++; ok = 1; break; }
                        if (v >= 2) { if (dl <= 1) { ok = 1; break; } dl--; }
                        cur = nxt;
                    }
                    if (!ok) err++; if (st_c > mst) mst = st_c;
                }
            }
        }
        arg->out_t_per_a[i] = best_T;
    }
    arg->non1 = non1; arg->oc = oc; arg->mst = mst; arg->err = err;
    return NULL;
}
void verify_tmax_scan_mt(int32_t N, const uint32_t *as, const uint64_t *packed, const uint64_t *out_km, const uint64_t *out_kp,
                         const uint64_t *ln2_w8, uint64_t *out_t_per_a,
                         int32_t *out_non1, int32_t *out_ones_cnt, int32_t *out_max_st, int32_t *out_err) {
    u256 L2_70 = {{ln2_w8[0],ln2_w8[1],ln2_w8[2],ln2_w8[3]}}, U2_70 = {{ln2_w8[4],ln2_w8[5],ln2_w8[6],ln2_w8[7]}};
    pthread_t th[NT]; VTMArg args[NT];
    for (int t = 0; t < NT; t++) { args[t] = (VTMArg){t, NT, N, as, packed, out_km, out_kp, L2_70, U2_70, out_t_per_a, 0, 0, 0, 0}; pthread_create(&th[t], NULL, vtmax_worker, &args[t]); }
    int non1 = 0, oc = 0, mst = 0, err = 0;
    for (int t = 0; t < NT; t++) { pthread_join(th[t], NULL); non1 += args[t].non1; oc += args[t].oc; if (args[t].mst > mst) mst = args[t].mst; err += args[t].err; }
    *out_non1 = non1; *out_ones_cnt = oc; *out_max_st = mst; *out_err = err;
}

// ---------------- [HZ2] K = 16 (14.35M) MT KLParams + ax+1 ZERO-GAP AUDIT ----------------
typedef struct {
    atomic_int arr1, gen1;
    double *c, *cn, *w;
    int64_t N, M;
    double w4, w34, w32, inv0, mn, mx;
    double lmn[NT], lmx[NT];
    int max_it; double tol; volatile int stop;
} KL16Pool;
typedef struct { int tid; KL16Pool *p; } W16;
static void *kl16_worker(void *vp) {
    W16 *wa = (W16 *)vp; int tid = wa->tid; KL16Pool *p = wa->p;
    int64_t N = p->N, M = p->M;
    int64_t rlo = (M * tid) / NT, rhi = (M * (tid + 1)) / NT, ilo = (N * tid) / NT, ihi = (N * (tid + 1)) / NT;
    double *c = p->c, *cn = p->cn, *w = p->w, w4 = p->w4, w34 = p->w34, w32 = p->w32;
    for (int it = 0; it < p->max_it; it++) {
        for (int64_t r = rlo; r < rhi; r++) { double a = c[r], b = c[r + M], d = c[r + 2 * M]; double m = a < b ? a : b; w[r] = m < d ? m : d; }
        spin_wait(&p->arr1, &p->gen1);
        double mn = 1e300, mx = 0.0;
        int64_t n4 = (2 + 12 * rlo) % N, r0 = (4 * rlo) % M, r2 = (1 + 2 * rlo) % M;
        for (int64_t q = rlo; q < rhi; q++) {
            int64_t i0 = 3 * q;
            double v0 = w4 * c[n4] + w34 * w[r0]; cn[i0] = v0; n4 += 4; if (n4 >= N) n4 -= N;
            double v1 = w4 * c[n4]; cn[i0 + 1] = v1; n4 += 4; if (n4 >= N) n4 -= N;
            double v2 = w4 * c[n4] + w32 * w[r2]; cn[i0 + 2] = v2; n4 += 4; if (n4 >= N) n4 -= N;
            double rt0 = v0 / c[i0], rt1 = v1 / c[i0 + 1], rt2 = v2 / c[i0 + 2];
            if (rt0 < mn) mn = rt0; if (rt1 < mn) mn = rt1; if (rt2 < mn) mn = rt2;
            if (rt0 > mx) mx = rt0; if (rt1 > mx) mx = rt1; if (rt2 > mx) mx = rt2;
            r0 += 4; if (r0 >= M) r0 -= M; r2 += 2; if (r2 >= M) r2 -= M;
        }
        p->lmn[tid] = mn; p->lmx[tid] = mx;
        spin_wait(&p->arr1, &p->gen1);
        if (tid == 0) {
            double gmn = 1e300, gmx = 0.0;
            for (int t = 0; t < NT; t++) { if (p->lmn[t] < gmn) gmn = p->lmn[t]; if (p->lmx[t] > gmx) gmx = p->lmx[t]; }
            p->inv0 = 1.0 / cn[0]; p->mn = gmn; p->mx = gmx;
            if (gmx - gmn < p->tol) p->stop = 1;
        }
        spin_wait(&p->arr1, &p->gen1);
        double inv0 = p->inv0; for (int64_t i = ilo; i < ihi; i++) c[i] = cn[i] * inv0;
        if (p->stop) break;
        spin_wait(&p->arr1, &p->gen1);
    }
    return NULL;
}
int check_k16_warm_mt(const char *k15_path, double g, int32_t max_it, int32_t m1_iters,
                      int64_t kw4, int64_t kw34, int64_t kw32, int64_t kwl, int64_t scale,
                      int64_t *out_sl, int64_t *out_rng, double *out_rats) {
    int64_t N15 = 4782969, N16 = 14348907, M16 = 4782969;
    FILE *f = fopen(k15_path, "rb"); if (!f) return -1;
    fseek(f, 0, SEEK_END); size_t fsz = (size_t)ftell(f); fseek(f, 0, SEEK_SET);
    char *buf = (char *)malloc(fsz + 1); size_t rd = fread(buf, 1, fsz, f); fclose(f); buf[rd] = 0;
    double *c = (double *)malloc((size_t)N16 * 8), *cn = (double *)malloc((size_t)N16 * 8), *w = (double *)malloc((size_t)M16 * 8);
    char *p = buf; while (*p && *p != 10) p++; if (*p == 10) p++;
    for (int64_t i = 0; i < N15; i++) {
        while (*p && (*p < 48 || *p > 57)) p++;
        int64_t v = 0; while (*p >= 48 && *p <= 57) { v = v * 10 + (*p - 48); p++; }
        c[i] = (double)v; c[i + N15] = (double)v; c[i + 2 * N15] = (double)v;
    }
    free(buf);
    KL16Pool kp; memset(&kp, 0, sizeof(kp));
    kp.c = c; kp.cn = cn; kp.w = w; kp.N = N16; kp.M = M16;
    kp.w4 = pow(2.0, -2.0 * g); kp.w34 = pow(0.75, g); kp.w32 = pow(1.5, g);
    kp.max_it = max_it; kp.tol = 1e-7;
    pthread_t th[NT]; W16 wa[NT];
    for (int t = 0; t < NT; t++) { wa[t] = (W16){t, &kp}; pthread_create(&th[t], NULL, kl16_worker, &wa[t]); }
    for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
    double cm = 1e300; for (int64_t i = 0; i < N16; i++) if (c[i] < cm) cm = c[i];
    int64_t *u = (int64_t *)malloc((size_t)N16 * 8), *wu = (int64_t *)malloc((size_t)M16 * 8);
    int64_t umn = (1LL << 60), umx = 0;
    for (int64_t i = 0; i < N16; i++) { u[i] = llround((double)scale * c[i] / cm); if (u[i] < umn) umn = u[i]; if (u[i] > umx) umx = u[i]; }
    for (int64_t r = 0; r < M16; r++) { int64_t a = u[r], b = u[r + M16], d = u[r + 2 * M16]; int64_t m = a < b ? a : b; wu[r] = m < d ? m : d; }
    __int128 ksl = ((__int128)1 << 120); double urat = 1e300;
    int64_t n4 = 2 % N16, r0 = 0, r2 = 1 % M16;
    for (int64_t q = 0; q < M16; q++) {
        int64_t i0 = 3 * q, n4a = (n4 + 4) % N16, n4b = (n4 + 8) % N16;
        __int128 kv[3] = { (__int128)kw4 * u[n4] + (__int128)kw34 * wu[r0], (__int128)kw4 * u[n4a], (__int128)kw4 * u[n4b] + (__int128)kw32 * wu[r2] };
        for (int s = 0; s < 3; s++) {
            __int128 sl = kv[s] - (__int128)kwl * u[i0 + s]; if (sl < ksl) ksl = sl;
            double rt = (double)kv[s] / (double)((__int128)kwl * u[i0 + s]); if (rt < urat) urat = rt;
        }
        n4 = (n4 + 12) % N16; r0 = (r0 + 4) % M16; r2 = (r2 + 2) % M16;
    }
    free(u); free(wu);
    // Re-use c/cn/w for M1(w) check!
    for (int64_t i = 0; i < N16; i++) c[i] = 1.0;
    memset(&kp, 0, sizeof(kp));
    kp.c = c; kp.cn = cn; kp.w = w; kp.N = N16; kp.M = M16;
    kp.w4 = 0.25; kp.w34 = 0.75; kp.w32 = 1.5; kp.max_it = m1_iters; kp.tol = 1e-8;
    for (int t = 0; t < NT; t++) { wa[t] = (W16){t, &kp}; pthread_create(&th[t], NULL, kl16_worker, &wa[t]); }
    for (int t = 0; t < NT; t++) pthread_join(th[t], NULL);
    double mn_v = 1e300; for (int64_t i = 0; i < N16; i++) if (c[i] < mn_v) mn_v = c[i];
    int64_t *wi = (int64_t *)malloc((size_t)N16 * 8), *ww = (int64_t *)malloc((size_t)M16 * 8);
    int64_t wmn = (1LL << 60), wmx = 0;
    for (int64_t i = 0; i < N16; i++) { wi[i] = llround(1000.0 * c[i] / mn_v); if (wi[i] < wmn) wmn = wi[i]; if (wi[i] > wmx) wmx = wi[i]; }
    free(c); free(cn); free(w);
    for (int64_t r = 0; r < M16; r++) { int64_t a = wi[r], b = wi[r + M16], d = wi[r + 2 * M16]; int64_t m = a < b ? a : b; ww[r] = m < d ? m : d; }
    int64_t w_sl = (1LL << 60); double w_rat = 0.0; n4 = 2 % N16; r0 = 0; r2 = 1 % M16;
    for (int64_t q = 0; q < M16; q++) {
        int64_t i0 = 3 * q, n4a = (n4 + 4) % N16, n4b = (n4 + 8) % N16;
        int64_t rv[3] = { wi[n4] + 3 * ww[r0], wi[n4a], wi[n4b] + 6 * ww[r2] };
        for (int s = 0; s < 3; s++) {
            int64_t sl = 4 * wi[i0 + s] - rv[s]; if (sl < w_sl) w_sl = sl;
            double rt = (double)rv[s] / (double)(4 * wi[i0 + s]); if (rt > w_rat) w_rat = rt;
        }
        n4 = (n4 + 12) % N16; r0 = (r0 + 4) % M16; r2 = (r2 + 2) % M16;
    }
    free(wi); free(ww);
    out_sl[0] = (int64_t)ksl; out_sl[1] = w_sl;
    out_rng[0] = umn; out_rng[1] = umx; out_rng[2] = wmn; out_rng[3] = wmx;
    out_rats[0] = urat; out_rats[1] = w_rat;
    return 0;
}

int audit_raw_ax_diff(int32_t a, int32_t ord2, int32_t K, const int64_t *u, int32_t Xmax, int64_t *out_min_diff) {
    int32_t inv2_a = (a + 1) / 2, p2o = 1 << ord2;
    int64_t N = 1; for (int i = 0; i < K - 1; i++) N *= a; int64_t M = N / a, MK = N * a;
    int32_t step_mul = (p2o * inv2_a - 1) / a, m0_off = (2 * inv2_a - 1) / a;
    int thit[16]; for (int m = 0; m < a; m++) { thit[m] = -1; if (m) for (int t = 0; t < ord2; t++) if ((((1 << t) * m) % a) == inv2_a) { thit[m] = t; break; } }
    int32_t Y = a * Xmax + 10;
    uint8_t *reach = (uint8_t *)calloc((size_t)(Y + 1), 1); reach[1] = 1; int chg = 1;
    while (chg) { chg = 0; for (int32_t n = 2; n <= Y; n++) if (!reach[n]) { int64_t nxt = (n & 1) ? (((int64_t)a * n + 1) / 2) : (n / 2); if (nxt <= Y && reach[nxt]) { reach[n] = 1; chg = 1; } } }
    int32_t *pref = (int32_t *)calloc((size_t)(Y + 1) * MK, 4);
    for (int32_t n = 1; n <= Y; n++) { memcpy(pref + (size_t)n * MK, pref + (size_t)(n - 1) * MK, (size_t)MK * 4); if (reach[n]) pref[(size_t)n * MK + (n % MK)]++; }
    int64_t *wu = (int64_t *)malloc((size_t)M * 8);
    for (int64_t r = 0; r < M; r++) { int64_t mn = u[r]; for (int j = 1; j < a; j++) if (u[r + j * M] < mn) mn = u[r + j * M]; wu[r] = mn; }
    int bad = 0; int64_t mdiff = (1LL << 60);
    for (int32_t q8 = 0; q8 <= 8 * Xmax; q8++) {
        int32_t qp = q8 / 8, qp2o = q8 / (8 * p2o);
        __int128 rhs = 0, lhs = 0;
        for (int64_t i = 0; i < N; i++) {
            int64_t r = a * i + inv2_a;
            rhs += (__int128)u[i] * pref[(size_t)qp * MK + r];
            lhs += (__int128)u[(p2o * i + step_mul) % N] * pref[(size_t)qp2o * MK + r];
            int64_t m0 = 2 * i + m0_off; int th = thit[m0 % a];
            if (th >= 0) {
                int64_t r0 = ((((1LL << th) * m0) - inv2_a) / a) % M;
                int32_t qy = (a * q8) / (8 * (1 << (th + 1)));
                lhs += (__int128)wu[r0] * pref[(size_t)qy * MK + r];
            }
        }
        if (lhs > rhs) bad++;
        if ((int64_t)(rhs - lhs) < mdiff) mdiff = (int64_t)(rhs - lhs);
    }
    free(reach); free(pref); free(wu); *out_min_diff = mdiff; return bad;
}

// ---------------- [HZ3] O(K) INCREMENTAL u1024 BEAM + u16k DIRECT RETURN ----------------
typedef struct { uint64_t w[16]; } u1024;
static inline u1024 u1024_zero(void) { u1024 r; memset(&r, 0, sizeof(r)); return r; }
static inline u1024 u1024_bit(int k) { u1024 r = u1024_zero(); r.w[k >> 6] = 1ULL << (k & 63); return r; }
static inline u1024 u1024_add_u32(u1024 a, uint32_t b) { __uint128_t c = (__uint128_t)a.w[0] + b; a.w[0] = (uint64_t)c; c >>= 64; for (int i = 1; i < 16 && c; i++) { c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline u1024 u1024_add(u1024 a, u1024 b) { __uint128_t c = 0; for (int i = 0; i < 16; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline int u1024_eq(u1024 a, u1024 b) { for (int i = 0; i < 16; i++) if (a.w[i] != b.w[i]) return 0; return 1; }
static inline int u1024_lt(u1024 a, u1024 b) { for (int i = 15; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i]; return 0; }
static inline u1024 u1024_mul3(u1024 a) { __uint128_t c = 0; for (int i = 0; i < 16; i++) { c += (__uint128_t)a.w[i] * 3ULL; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline u1024 u1024_shl1(u1024 a) { u1024 r; r.w[0] = a.w[0] << 1; for (int i = 1; i < 16; i++) r.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63); return r; }
static inline u1024 u1024_shr1(u1024 a) { u1024 r; for (int i = 0; i < 15; i++) r.w[i] = (a.w[i] >> 1) | (a.w[i + 1] << 63); r.w[15] = a.w[15] >> 1; return r; }
static inline u1024 u1024_mul3_p1_shr1(u1024 a) { __uint128_t c = 1; uint64_t tmp[16]; for (int i = 0; i < 16; i++) { c += (__uint128_t)a.w[i] * 3ULL; tmp[i] = (uint64_t)c; c >>= 64; } u1024 r; for (int i = 0; i < 15; i++) r.w[i] = (tmp[i] >> 1) | (tmp[i + 1] << 63); r.w[15] = (tmp[15] >> 1) | ((uint64_t)c << 63); return r; }
static int32_t MIN_O[1024]; static u1024 POW3[650];
static void init_tables(void) {
    MIN_O[0] = 0; u1024 p3 = u1024_bit(0), p2 = u1024_bit(0); int o = 0;
    for (int t = 1; t < 1024; t++) { p2 = u1024_shl1(p2); while (u1024_lt(p3, p2)) { p3 = u1024_mul3(p3); o++; } MIN_O[t] = o; }
    POW3[0] = u1024_bit(0); for (int i = 1; i < 650; i++) POW3[i] = u1024_mul3(POW3[i - 1]);
}
typedef struct { u1024 r, u1, u2; double score, cd1, cd2, delta; int32_t o1, o2; } IncBeam;
static int cmp_inc(const void *a, const void *b) { double sa = ((const IncBeam *)a)->score, sb = ((const IncBeam *)b)->score; return (sa < sb) ? -1 : (sa > sb ? 1 : 0); }
static inline int trace_s24_fast(uint64_t r, int K) { uint64_t u = r; int32_t o = 0; for (int s = 1; s <= K; s++) { if (u & 1) { o++; u = (3 * u + 1) >> 1; } else u >>= 1; if (o < MIN_O[s]) return 0; } return 1; }
static inline void trace_init24(u1024 r, int K, u1024 *out_u, int32_t *out_o, double *out_cd3) {
    u1024 u = r; int32_t o = 0; double cd3 = 0.0, inv3 = 1.0 / 3.0, p3 = 1.0, p2 = 1.0;
    for (int s = 1; s <= K; s++) { if (u.w[0] & 1) { o++; u = u1024_mul3_p1_shr1(u); p3 *= inv3; cd3 += p2 * p3; } else u = u1024_shr1(u); p2 *= 2.0; }
    *out_u = u; *out_o = o; *out_cd3 = cd3;
}
int beam_hunt_inc(int32_t K_max, int32_t beam_w, int32_t d, double o_pen, int32_t req_m128, int32_t check_k,
                  int32_t *out_K, int32_t *out_o, uint64_t *out_w16, double *out_delta_prev) {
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
            u1024 rr = u1024_zero(); rr.w[0] = s24[i]; u1024 u1, u2; int32_t o1, o2; double cd1, cd2;
            trace_init24(rr, 24, &u1, &o1, &cd1); trace_init24(u1024_add_u32(rr, (uint32_t)d), 24, &u2, &o2, &cd2);
            beam[nb++] = (IncBeam){rr, u1, u2, 0.0, cd1, cd2, cd1 - cd2, o1, o2};
        }
    }
    free(s24); free(bm); *out_K = -1; *out_o = 0; *out_delta_prev = 0.0; double p2 = exp2(24.0);
    for (int K = 25; K <= K_max; K++) {
        u1024 half = u1024_bit(K - 1); int nn = 0;
        for (int i = 0; i < nb; i++) {
            const IncBeam *cur = &beam[i];
            for (int bit = 0; bit < 2; bit++) {
                u1024 r1 = bit ? u1024_add(cur->r, half) : cur->r;
                u1024 u1 = bit ? u1024_add(cur->u1, POW3[cur->o1]) : cur->u1;
                u1024 u2 = bit ? u1024_add(cur->u2, POW3[cur->o2]) : cur->u2;
                int32_t o1 = cur->o1, o2 = cur->o2; double cd1 = cur->cd1, cd2 = cur->cd2;
                if (u1.w[0] & 1) { o1++; u1 = u1024_mul3_p1_shr1(u1); cd1 += p2 / pow(3.0, (double)o1); } else u1 = u1024_shr1(u1);
                if (o1 < MIN_O[K]) continue;
                if (u2.w[0] & 1) { o2++; u2 = u1024_mul3_p1_shr1(u2); cd2 += p2 / pow(3.0, (double)o2); } else u2 = u1024_shr1(u2);
                if (o2 < MIN_O[K]) continue;
                if (u1024_eq(u1, u2) && o1 == o2) { *out_K = K; *out_o = o1; for (int k = 0; k < 16; k++) out_w16[k] = r1.w[k]; free(beam); free(nxtb); return 0; }
                double delta = cd1 - cd2, err = fabs((double)d - delta) + o_pen * abs(o1 - o2);
                nxtb[nn++] = (IncBeam){r1, u1, u2, err, cd1, cd2, delta, o1, o2};
            }
        }
        p2 *= 2.0; if (nn > beam_w) { qsort(nxtb, nn, sizeof(IncBeam), cmp_inc); nn = beam_w; }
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


# =============================================================================
# HELPER FUNCTIONS (PURE-PYTHON VERIFIERS + TABLE BUILDERS)
# =============================================================================
def u256_words(val):
    return [(val >> (64 * w)) & 0xFFFFFFFFFFFFFFFF for w in range(4)]


def u320_words(val):
    return [(val >> (64 * w)) & 0xFFFFFFFFFFFFFFFF for w in range(5)]


def ctz64_vec(arr):
    lsb = arr & (-arr)
    out = np.zeros_like(arr, dtype=np.int32)
    rem = lsb
    for b in range(64):
        m = rem & 1
        if np.any(m):
            out = np.where((out == 0) & (m != 0), b, out)
        rem >>= 1
        if not np.any(rem): break
    return out


def build_ax_sieve(a, sgn, max_K_sieve):
    surv = {0: np.array([1], dtype=np.uint64)}
    for K in range(1, max_K_sieve + 1):
        half = np.uint64(1 << (K - 1))
        M_k = np.uint64(1 << K)
        cands = np.concatenate([surv[K - 1], surv[K - 1] + half])
        cs = np.full(len(cands), M_k, dtype=np.uint64); ds = cands.copy(); ks = np.zeros(len(cands), dtype=np.int32)
        alive = np.ones(len(cands), dtype=bool)
        for _ in range(K):
            act = alive & ((cs & 1) == 0) & ((ds & 1) == 1)
            if not np.any(act): break
            idxs = np.where(act)[0]
            nc = cs[idxs] * np.uint64(a); nd = ds[idxs] * np.uint64(a) + np.int64(sgn)
            vs = ctz64_vec(nc | nd); nc >>= vs; nd >>= vs
            cs[idxs] = nc; ds[idxs] = nd; ks[idxs] += vs
            drop = ((cs < M_k) & ((ks > 0) & ((cs + nd) < (M_k + cands[idxs])))) | (cs == 0)
            alive[idxs[drop]] = False
        surv[K] = np.sort(cands[alive])
    return surv


def build_ax_tables(a, sgn, B_MAC, max_stp):
    M_B = 1 << B_MAC
    tab_s = np.zeros(M_B, dtype=np.int32); tab_tv = np.zeros(M_B, dtype=np.int32)
    tab_coef = np.ones(M_B, dtype=np.uint64); tab_add = np.zeros(M_B, dtype=np.int64)
    t1_s = np.zeros(M_B, dtype=np.int32); t1_tv = np.zeros(M_B, dtype=np.int32)
    t1_coef = np.ones(M_B, dtype=np.uint64); t1_add = np.zeros(M_B, dtype=np.int64)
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
            if tv > 60 or c > 0xFFFFFFFFFFFFFFFF: break
        if not dropped and st >= max_stp:
            tab_s[r] = st; tab_tv[r] = tv; tab_coef[r] = c; tab_add[r] = d
    return B_MAC, M_B, tab_s, tab_tv, tab_coef, tab_add, t1_s, t1_tv, t1_coef, t1_add, max_stp


def verify_pair_exact(n1, n2, K):
    v1, v2, c1, c2, o1, o2, tails = n1, n2, 0, 0, 0, 0, []
    for s in range(1, K + 1):
        b1, b2 = v1 & 1, v2 & 1
        if s > K - 3: tails.append((b1, b2))
        if b1: v1 = (3 * v1 + 1) >> 1; c1 = 3 * c1 + (1 << (s - 1)); o1 += 1
        else: v1 >>= 1
        if b2: v2 = (3 * v2 + 1) >> 1; c2 = 3 * c2 + (1 << (s - 1)); o2 += 1
        else: v2 >>= 1
    assert v1 == v2 and o1 == o2
    return o1, v1, c1 - c2, tails


def check_klp3_int(p, q, rN, rD, mN, mD, Wl=100000, d4=130, d34=27, d32=38, t0=65):
    assert 4 * (rD ** d4) <= rN ** d4 and 4 * (rD ** d34) <= 3 * (rN ** d34) and 2 * (rN ** d32) <= 3 * (rD ** d32)
    assert 2 * (rD ** t0) <= rN ** t0 and rN ** t0 < 3 * (rD ** t0)
    assert (rN ** p) * (mD ** q) <= (mN ** q) * (rD ** p)
    kw4 = (Wl * (mD ** d4)) // (mN ** d4)
    kw34 = (Wl * (mD ** d34)) // (mN ** d34)
    kw32 = (Wl * (mN ** d32)) // (mD ** d32)
    assert kw4 * (mN ** d4) <= Wl * (mD ** d4) and kw34 * (mN ** d34) <= Wl * (mD ** d34) and kw32 * (mD ** d32) <= Wl * (mN ** d32)
    return kw4, kw34, kw32


def build_ax_blueprint(a, ord2, K, p_g, q_g, scale, rN, rD, t0, mN, mD, wl=100000):
    N = a ** (K - 1); M = N // a; g = p_g / q_g
    inv2_a = (a + 1) // 2; p2o = 1 << ord2
    step_mul, m0_off = (p2o * inv2_a - 1) // a, (2 * inv2_a - 1) // a
    w_m = float(p2o) ** (-g); ws = [(float(a) / (1 << (t + 1))) ** g for t in range(ord2)]
    thit = {m: next(t for t in range(ord2) if (((1 << t) * m) % a) == inv2_a) for m in range(1, a) if any((((1 << t) * m) % a) == inv2_a for t in range(ord2))}
    c = [1.0] * N
    for _ in range(900):
        w = [min(c[r + j * M] for j in range(a)) for r in range(M)]
        cn = []
        for i in range(N):
            v = w_m * c[(p2o * i + step_mul) % N]; m0 = 2 * i + m0_off; ma = m0 % a
            if ma in thit: v += ws[thit[ma]] * w[((((1 << thit[ma]) * m0) - inv2_a) // a) % M]
            cn.append(v)
        s = sum(cn) / N; c = [0.5 * c[i] + 0.5 * cn[i] / s for i in range(N)]
    mn = min(c); u = [int(round(scale * v / mn)) for v in c]
    wu = [min(u[r + j * M] for j in range(a)) for r in range(M)]
    rho = rN / rD
    assert inv2_a * (rD ** t0) <= rN ** t0 and rN ** t0 < (inv2_a + 1) * (rD ** t0)
    assert (rN ** p_g) * (mD ** q_g) <= (mN ** q_g) * (rD ** p_g)
    d_m = math.ceil(math.log(p2o) / math.log(rho))
    while rN ** d_m < p2o * (rD ** d_m): d_m += 1
    d_ts = []
    for t in range(ord2):
        p2s = 1 << (t + 1)
        if a < p2s:
            d = math.ceil(math.log(p2s / a) / math.log(rho))
            while a * (rN ** d) < p2s * (rD ** d): d += 1
        else:
            d = math.floor(math.log(a / p2s) / math.log(rho))
            while p2s * (rN ** d) > a * (rD ** d): d -= 1
        d_ts.append(d)
    kw_m = (wl * (mD ** d_m)) // (mN ** d_m); assert kw_m * (mN ** d_m) <= wl * (mD ** d_m)
    kw_ts = []
    for t, d in enumerate(d_ts):
        p2s = 1 << (t + 1)
        if a < p2s:
            kw = (wl * (mD ** d)) // (mN ** d); assert kw * (mN ** d) <= wl * (mD ** d)
        else:
            kw = (wl * (mN ** d)) // (mD ** d); assert kw * (mD ** d) <= wl * (mN ** d)
        kw_ts.append(kw)
    ksl, krat = 10 ** 30, 1e9
    for i in range(N):
        rhs = kw_m * u[(p2o * i + step_mul) % N]
        m0 = 2 * i + m0_off; ma = m0 % a
        if ma in thit: rhs += kw_ts[thit[ma]] * wu[((((1 << thit[ma]) * m0) - inv2_a) // a) % M]
        ksl = min(ksl, rhs - wl * u[i]); krat = min(krat, rhs / (wl * u[i]))
    assert ksl > 0
    cmx, umn = max(u), min(u)
    d_contr_sum = d_m + sum(d for t, d in enumerate(d_ts) if a < (1 << (t + 1)))
    c_crisp = float((Decimal(rN) / Decimal(rD)) ** (-Decimal(p_g) / Decimal(q_g)) / (Decimal(wl * d_contr_sum * cmx) * ((Decimal(mN) / Decimal(mD)) ** t0)))
    c_nat_d = (Decimal(rN) ** (-Decimal(p_g) / Decimal(q_g))) / (Decimal(wl * d_contr_sum * cmx) * (Decimal(mN) ** t0))
    eta = krat - 1.0
    fin_x0 = math.ceil(p2o / (1.0 - (1.0 + eta) ** (-1.0 / g)))
    sha = hashlib.sha256((",".join(str(x) for x in u)).encode()).hexdigest()[:8]
    return {
        "N": N, "M": M, "u": np.array(u, dtype=np.int64), "umn": umn, "cmx": cmx,
        "bits": cmx.bit_length(), "d_m": d_m, "d_ts": d_ts, "kw_m": kw_m, "kw_ts": kw_ts,
        "sl": ksl, "krat": krat, "c_crisp": c_crisp, "c_nat_d": c_nat_d,
        "x0_grid": inv2_a + 1, "fin_x0": fin_x0, "sha": sha, "u_head": u[:10],
    }


# =============================================================================
# COMPILE /tmp C KERNELS IN PARALLEL WITH PRIME SIEVE UP TO 1,666,675
# =============================================================================
with tempfile.TemporaryDirectory(prefix="hz_") as tmpdir:
    cp = os.path.join(tmpdir, "hz.c")
    sp = os.path.join(tmpdir, "hz.so")
    with open(cp, "w") as f:
        f.write(C_HZ_SRC)
    clang_proc = subprocess.Popen(
        ["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp, "-lm"]
    )

    MAX_A = 1666676
    spf = list(range(MAX_A))
    for i in range(2, int(MAX_A ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, MAX_A, i):
                if spf[j] == j: spf[j] = i

    as_list = list(range(1500003, 1666670, 2))
    N_rc = len(as_list)
    assert N_rc == 83334 and 750000 + N_rc == 833334 and 833334 * 6 == 5000004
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
    lib.pack_all_mt.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 3 + [ctypes.c_int32] + [ctypes.c_void_p] * 2
    lib.run_rc_batch.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 5 + [ctypes.c_double, ctypes.c_int32] + [ctypes.c_void_p] * 9
    lib.verify_tmax_scan_mt.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 10
    lib.check_k16_warm_mt.argtypes = [ctypes.c_char_p, ctypes.c_double, ctypes.c_int32, ctypes.c_int32] + [ctypes.c_int64] * 5 + [ctypes.c_void_p] * 3
    lib.audit_raw_ax_diff.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_void_p, ctypes.c_int32, ctypes.c_void_p]
    lib.beam_hunt_inc.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_double] + [ctypes.c_int32] * 2 + [ctypes.c_void_p] * 4
    lib.dr_scan_c.argtypes = [ctypes.c_uint64, ctypes.c_int32] + [ctypes.c_void_p] * 5 + [ctypes.c_int32] * 3 + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [HZ1] FIVE MILLION (5,000,004) ROUTE-C MILESTONE: [1,500,003..1,666,669]
    # =========================================================================
    print("\n[HZ1] FIVE MILLION (5,000,004) ROUTE-C MILESTONE: [1,500,003..1,666,669] (83,334 MOD = 500,004 CASES -> 5,000,004 CASES / 833,334 ODD MOD!)")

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

    chk_idxs = sorted(set(list(np.argsort(t_per_a)[-50:]) + list(range(0, N_rc, 500)) + [max_ai_idx, int(np.argmax(out_e)), int(np.argmax(out_ks)) // 3] + s75_idxs))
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

    print(f"  * 5,000,004 ROUTE-C MILESTONE [1,500,003..1,666,669] (83,334 mod = 500,004 cases, dt={dt_rc:.3f}s -> [3..1,666,669] = 5,000,004 CASES / 833,334 ODD MOD!): 0/500,004 non-{{1}} & 0/500,004 {{1}}!")
    print(f"    - 4-Stage SCALE75 closure (B=21 / E=103): {le60_all}/83,334 ({100.0*le60_all/N_rc:.2f}%) <= SCALE60, {only65:,d}/83,334 ({100.0*only65/N_rc:.2f}%) at SCALE65, {only70:,d}/83,334 ({100.0*only70/N_rc:.2f}%) at SCALE70, {only75}/83,334 ({[as_list[i] for i in s75_idxs]}) at SCALE75, 0/83,334 > SCALE75 (0/5,000,004 overall!)!")
    print(f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} primes + {N_rc-new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={c_mst.value}")

    # =========================================================================
    # [HZ2] TIGHT K=16 (14.35M) KLParams (0.888!) + 5x+1 (3/8) & 7x+1 (1/5) LEAN 4 BLUEPRINT
    # =========================================================================
    print("\n[HZ2] TIGHT K = 16 (14,348,907 ST, 0.888!) KLParams & COMPLETE 5x+1 (3/8) / 7x+1 (1/5) LEAN 4 FINITE-x_0 BLUEPRINT")

    fp15 = CERT_DIR / "kl3_k15_g22_25.txt"
    kw16_888 = check_klp3_int(111, 125, 2734, 2705, 1061, 1051)
    sl16, rng16, rts16 = (ctypes.c_int64 * 2)(), (ctypes.c_int64 * 4)(), (ctypes.c_double * 2)()
    t_k16 = time.perf_counter()
    assert lib.check_k16_warm_mt(str(fp15).encode(), 0.888, 900, 120, kw16_888[0], kw16_888[1], kw16_888[2], 100000, 10000, sl16, rng16, rts16) == 0
    dt_k16 = time.perf_counter() - t_k16
    assert sl16[0] > 0 and sl16[1] > 0 and rts16[1] < 1.0
    eta16 = rts16[0] - 1.0
    x0_nat16 = math.ceil(3.0 / (1.0 - (1.0 + eta16) ** (-125.0 / 111.0)))
    x0_cons16 = math.ceil(4.0 / (1.0 - (1.0 + eta16) ** (-125.0 / 111.0)))
    assert x0_cons16 < 25000
    c_eng16 = float((Decimal(2734) ** (-Decimal(111) / Decimal(125))) / (Decimal(100000 * (130 + 27) * int(rng16[1])) * (Decimal(1061) ** 65)))
    print(f"  * K=16 PUSH g=111/125=0.888 (mod 3^16=43,046,721, 14,348,907 st, dt={dt_k16:.3f}s, rho=2734/2705, mu=1061/1051, t0=65):")
    print(f"    - Pure-int W={kw16_888}, u in [{rng16[0]:,d}..{rng16[1]:,d}] ({int(rng16[1]).bit_length()}b), klCheckSub_sl={sl16[0]:,d}, M1(w)/w={rts16[1]:.7f} (sl_4w={sl16[1]}, w=[{rng16[2]}..{rng16[3]:,d}])")
    print(f"    - Finite-x0: x0_nat={x0_nat16:,d}, x0_cons={x0_cons16:,d} < 25,000 | EngineA_c={c_eng16:.3e} (X>=1)")

    print("  * Lean 4 Zero-Gap Discrete-Mellin KLParams Blueprints for 5x+1 (K=5, g=3/8) & 7x+1 (K=4, g=1/5):")
    ax_cfgs = [
        (5, 4, 5, 3, 8, 1000, 377, 373, 103, 1252, 1247, "high-slack"),
        (5, 4, 5, 3, 8, 1000, 46, 45, 50, 1340, 1329, "compact-exp"),
        (7, 3, 4, 1, 5, 1000, 377, 373, 130, 469, 468, "high-slack"),
        (7, 3, 4, 1, 5, 1000, 46, 45, 64, 1367, 1361, "compact-exp"),
    ]
    audited_pairs = set()
    for a_v, ord2_v, K_v, pg, qg, sc, rN, rD, t0_v, mN, mD, tag in ax_cfgs:
        bp = build_ax_blueprint(a_v, ord2_v, K_v, pg, qg, sc, rN, rD, t0_v, mN, mD)
        if (a_v, K_v, sc) not in audited_pairs:
            md = ctypes.c_int64()
            bad = lib.audit_raw_ax_diff(a_v, ord2_v, K_v, bp["u"].ctypes.data, 4000, ctypes.byref(md))
            assert bad == 0 and md.value >= 0
            audited_pairs.add((a_v, K_v, sc))
        print(f"    - {a_v}x+1 K={K_v} ({bp['N']}st, g={pg}/{qg}={pg/qg:.3f}, {tag}): rho={rN}/{rD}, t0={t0_v} (x0_grid={bp['x0_grid']}), mu={mN}/{mD}, d_m={bp['d_m']}, d_ts={bp['d_ts']}")
        print(f"      wl=100000, kw_m={bp['kw_m']}, kw_ts={bp['kw_ts']}, u=[{bp['umn']}..{bp['cmx']}] ({bp['bits']}b, sha8={bp['sha']}), u[0..9]={bp['u_head']}")
        print(f"      klCheckSub_sl={bp['sl']:,d}, krat={bp['krat']:.6f}, EngineA_c={bp['c_crisp']:.3e} (NatC={bp['c_nat_d']:.3e}, X>=1), fin_x0={bp['fin_x0']:,d}, raw_diff_32001q_bad=0")

    # =========================================================================
    # [HZ3] FIRST d=+144 (12^2) WITNESS (S_978) & DR [1,251..1,299] (<= 250)
    # =========================================================================
    print("\n[HZ3] FIRST d=+144 (12^2) WITNESS (S_978, 36-PT 4Z LADDER) & DR [1,251..1,299] (<= 250)")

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
            assert sorted({r % 128 for r in S8 if ((r + 144) % M) in bm}) == [31, 47, 63, 95, 111]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w16 = (ctypes.c_uint64 * 16)()
    lib.beam_hunt_inc(1022, 1200, 144, 0.0, 95, 950, ctypes.byref(kc), ctypes.byref(oc), w16, ctypes.byref(dpc))
    r1_144 = sum(int(w16[i]) << (64 * i) for i in range(16))
    assert (kc.value, oc.value) == (978, 618) and min_o[978] == 618 and r1_144 < (1 << 978) and r1_144 % 128 == 95

    o144_0, v144_0, dc144_0, t144_0 = verify_pair_exact(r1_144, r1_144 + 144, 978)
    o144_a, v144_a, dc144_a, _ = verify_pair_exact((1 << 1005) + r1_144, (1 << 1005) + r1_144 + 144, 978)
    assert o144_0 == o144_a == 618 and dc144_0 == dc144_a == 144 * (3 ** 618)

    ladder36 = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228),
        (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330), (52, 348, 363), (56, 374, 387), (60, 400, 421), (64, 425, 443),
        (68, 450, 468), (72, 480, 497), (76, 500, 523), (80, 530, 550), (84, 550, 574), (88, 575, 600), (92, 600, 633), (96, 630, 659),
        (100, 650, 699), (104, 680, 731), (108, 700, 741), (112, 725, 761), (116, 760, 786), (120, 790, 820), (124, 815, 845), (128, 840, 871),
        (132, 870, 896), (136, 900, 925), (140, 925, 953), (144, 950, 978),
    ]
    mx_d = sum(d for d, _, _ in ladder36) / 36; my_d = sum(k for _, _, k in ladder36) / 36
    slp_d = sum((d - mx_d) * (k - my_d) for d, _, k in ladder36) / sum((d - mx_d) ** 2 for d, _, _ in ladder36)
    int_d = my_d - slp_d * mx_d

    print("  * S_8 Lock-In for d=+144 (invariant K=8..16): 5/128 classes {31,47,63,95,111} mod 128!")
    print(f"  * First Explicit d=+144 (12^2) Witness (u1024 Beam w=1200, 95 mod 128, K=950 delta={dpc.value:.5f}): r1={r1_144:,d} (<2^978, mod128=95), r2=r1+144!")
    print(f"    - Exact S_978 merge (o=618 == MIN_O[978], c1-c2=144*3^618) verified at off=0 (val={v144_0:,d}) & off=2^1005 (val={v144_a:,d}), tails={t144_0}!")
    print(f"  * 4Z 36-Point Ladder K_min(d)/d (d=4..144): [(144, 978, {978/144:.4f})] | 36-pt OLS ~ {slp_d:.4f}*d + {int_d:.4f}!")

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
    for a_val in range(1251, 1300, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        if dr[lp][0] > dr_max_p[0]: dr_max_p = (dr[lp][0], f"{lp}(k={dr[lp][1]},K={dr[lp][2]})")
        if dr[lm][0] > dr_max_m[0]: dr_max_m = (dr[lm][0], f"{lm}(k={dr[lm][1]},K={dr[lm][2]})")
        print(f"  * DR ({a_val}x+-1 <=250): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; {lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY")
    print(f"  * DR [1,251..1,299] (<= 250) Summary: 50/50 signs EMPTY (closing [21..1,299] = 1,280 signs!), max+={dr_max_p}, max-={dr_max_m}")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT HZ ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
