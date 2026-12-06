#!/usr/bin/env python3
"""
Report IA (§11.239): TERRAS BALLOT-DECAY K^{-3/2} * 0.965907^K LAW (K = 1..24),
  OPT K = 23/24 SURVIVAL CROSSOVER BLUEPRINT, 5,550,000 ROUTE-C CASES (925,000 ODD MODULI!),
  FIRST d = +148 WITNESS (S_1013 >= K=1,000!), & DR [1,301..1,349] (<= 250)!
  [IA1] Terras Stopping-Time Ballot Decay Law (|S_K| for K = 1..24) & OPT K = 23/24 Crossover:
        - Exact survivor counts |S_K| (Terras compressed-step 3^{o_s} >= 2^s for s = 1..K) and
          static S_K^{2adic} across K = 1..24 via 8-thread /tmp/ C, proving DropOrAdv == S_K^{Terras}!
        - Tests |S_K| / (2^{K-1} * rho_T^K) (rho_T = 2^{H_2(log_3 2) - 1} = 0.965907...) against
          C * K^{-3/2} vs K^{-1/2} on K = 1..24 AND via exact Terras-bijection DP to K = 2,000!
        - Computes exact OPT K = 22 -> 23 and OPT K = 23 -> 24 crossover valley thresholds B_cross
          and W_K work comparisons up to B(79,335) = 7,216,102,493.
  [IA2] Route-C [1,666,671..1,850,001] (91,666 B=21/E=103 mod = 549,996 cases):
        - Cumulative [3..1,850,001] = 5,550,000 CASES / 925,000 ODD MODULI!
        - Full 4-stage SCALE75 u1536 MT solver + MT verify_tmax_scan + Decimal checks.
  [IA3] First Explicit d = +148 Witness (S_8 lock-in {27, 91, 103} mod 128, u1152 beam -> S_1013!)
        + 37-pt 4Z ladder & DR [1,301..1,349] (<= 250) (25 mod = 50 signs -> closing [21..1,349] = 1,330!).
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

print("=" * 124)
print("REPORT IA: TERRAS BALLOT K^{-3/2}*0.965907^K (K=1..24), OPT K=23/24, 5.55M ROUTE-C, d=+148 (S_1013), & DR [1301..1349]")
print("=" * 124)


# =============================================================================
# /tmp C KERNELS: [IA1] 8T S_1..S_24 & OPT-K, [IA2] PACK+RC-u1536+TMAX-MT, [IA3] u1152-BEAM + u16k-DR
# =============================================================================
C_IA_SRC = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

#define NT 8

// ---------------- [IA1] 8-THREAD TERRAS & 2-ADIC SURVIVOR SIEVE (K = 1..24) ----------------
static int min_o32[32];
static void init_mo32(void) {
    min_o32[0] = 0; __uint128_t p3 = 1, p2 = 1; int o = 0;
    for (int s = 1; s < 32; s++) { p2 <<= 1; while (p3 < p2) { p3 *= 3; o++; } min_o32[s] = o; }
}
static inline int survives_terras_exact(uint32_t r, int K) {
    uint32_t u = r; int o = 0;
    for (int s = 1; s <= K; s++) {
        if (u & 1u) { o++; u = (3u * u + 1u) >> 1; } else { u >>= 1; }
        if (o < min_o32[s]) return 0;
    }
    return 1;
}
static inline int survives_2adic_exact(uint64_t M, uint64_t r) {
    uint64_t c = M, d = r;
    while ((c & 1ULL) == 0ULL) {
        uint64_t yc = 3ULL * c, yd = 3ULL * d + 1ULL;
        uint64_t both = yc | yd; int tz = __builtin_ctzll(both); yc >>= tz; yd >>= tz;
        if ((yc & 1ULL) == 0ULL) { c = yc; d = yd; } else break;
        if (c < M && (c + d < M + r)) return 0;
    }
    return 1;
}
static inline int syr_drop_or_adv(uint64_t M, uint64_t r, int K) {
    uint64_t c = M, d = r;
    for (int f = 0; f < K; f++) {
        if ((c & 1ULL) || !(d & 1ULL)) break;
        uint64_t c1 = (3ULL * c) >> 1, d1 = (3ULL * d + 1ULL) >> 1;
        if (c1 & 1ULL) break;
        if (d1 & 1ULL) { c = c1; d = d1; }
        else {
            uint64_t cn = c1 >> 1, dn = d1 >> 1;
            int tz = __builtin_ctzll(cn | dn); cn >>= tz; dn >>= tz;
            if (cn <= M && cn + dn < M + r) return 0;
            c = cn; d = dn;
        }
    }
    return 1;
}

typedef struct {
    int tid, mode, n15;
    const uint32_t *base15;
    uint64_t cnt[25], adv[25], sm_add[25];
    uint32_t *sets[25];
    uint64_t set_n[25], set_cap[25];
} SurvArg;

static void *surv_worker(void *vp) {
    SurvArg *arg = (SurvArg *)vp;
    uint32_t *cur = (uint32_t *)malloc(200000 * 4), *nxt = (uint32_t *)malloc(200000 * 4);
    for (int K = 21; K <= 24; K++) {
        arg->set_cap[K] = 80000;
        arg->sets[K] = (uint32_t *)malloc(arg->set_cap[K] * 4);
        arg->set_n[K] = 0;
    }
    for (int idx = arg->tid; idx < arg->n15; idx += NT) {
        cur[0] = arg->base15[idx]; uint64_t c = 1;
        for (uint64_t i = 0; i < c; i++) if ((cur[i] + (1u << 15)) % 3u) arg->sm_add[16]++;
        for (int K = 16; K <= 24; K++) {
            uint64_t M = 1ULL << K, half = M >> 1, nc = 0;
            for (uint64_t i = 0; i < c; i++) {
                for (int b = 0; b < 2; b++) {
                    uint32_t r = cur[i] + (b ? (uint32_t)half : 0u);
                    int ok = (arg->mode == 0) ? survives_terras_exact(r, K) : survives_2adic_exact(M, r);
                    if (ok) {
                        nxt[nc++] = r;
                        if (arg->mode == 1 && syr_drop_or_adv(M, r, K)) arg->adv[K]++;
                        if (K >= 21) {
                            if (arg->set_n[K] == arg->set_cap[K]) {
                                arg->set_cap[K] *= 2;
                                arg->sets[K] = (uint32_t *)realloc(arg->sets[K], arg->set_cap[K] * 4);
                            }
                            arg->sets[K][arg->set_n[K]++] = r;
                        }
                    }
                }
            }
            c = nc; memcpy(cur, nxt, (size_t)c * 4);
            arg->cnt[K] += c;
            if (K < 24) {
                uint32_t off = 1u << K;
                for (uint64_t i = 0; i < c; i++) if ((cur[i] + off) % 3u) arg->sm_add[K + 1]++;
            }
        }
    }
    free(cur); free(nxt); return NULL;
}

static int cmp_u32(const void *a, const void *b) {
    uint32_t va = *(const uint32_t *)a, vb = *(const uint32_t *)b;
    return (va < vb) ? -1 : (va > vb ? 1 : 0);
}

void build_s1_s24_mt(
    uint64_t *n_terras, uint64_t *sm_terras, uint64_t *n_2adic, uint64_t *sm_2adic, uint64_t *n_adv,
    uint32_t *s_terras_out, uint64_t *off_t, uint32_t *s_2adic_out, uint64_t *off_2
) {
    init_mo32();
    uint64_t base_sm = 0;
    for (uint32_t x = 5; x < (1u << 10); x += 2) if (x % 3u) base_sm++;
    for (int mode = 0; mode < 2; mode++) {
        uint64_t *n_out = (mode == 0) ? n_terras : n_2adic;
        uint64_t *sm_out = (mode == 0) ? sm_terras : sm_2adic;
        uint32_t *s_out = (mode == 0) ? s_terras_out : s_2adic_out;
        uint64_t *off_out = (mode == 0) ? off_t : off_2;
        uint32_t *cur = (uint32_t *)malloc(16384 * 4), *nxt = (uint32_t *)malloc(16384 * 4);
        cur[0] = 1; uint64_t c = 1, cum_sm = base_sm; n_out[1] = 1;
        if (mode == 1) n_adv[1] = 1;
        for (int K = 2; K <= 15; K++) {
            uint64_t M = 1ULL << K, half = M >> 1, nc = 0;
            for (uint64_t i = 0; i < c; i++) {
                for (int b = 0; b < 2; b++) {
                    uint32_t r = cur[i] + (b ? (uint32_t)half : 0u);
                    int ok = (mode == 0) ? survives_terras_exact(r, K) : survives_2adic_exact(M, r);
                    if (ok) { nxt[nc++] = r; if (mode == 1 && syr_drop_or_adv(M, r, K)) n_adv[K]++; }
                }
            }
            c = nc; memcpy(cur, nxt, (size_t)c * 4); n_out[K] = c;
            if (K == 10) sm_out[10] = cum_sm;
            if (K >= 10 && K < 15) {
                uint32_t off = 1u << K;
                for (uint64_t i = 0; i < c; i++) if ((cur[i] + off) % 3u) cum_sm++;
                sm_out[K + 1] = cum_sm;
            }
        }
        pthread_t thrs[NT]; SurvArg args[NT];
        for (int t = 0; t < NT; t++) {
            memset(&args[t], 0, sizeof(SurvArg));
            args[t].tid = t; args[t].mode = mode; args[t].n15 = (int)c; args[t].base15 = cur;
            pthread_create(&thrs[t], NULL, surv_worker, &args[t]);
        }
        for (int t = 0; t < NT; t++) pthread_join(thrs[t], NULL);
        for (int K = 16; K <= 24; K++) {
            uint64_t tot = 0, add_s = 0, adv_s = 0;
            for (int t = 0; t < NT; t++) { tot += args[t].cnt[K]; add_s += args[t].sm_add[K]; adv_s += args[t].adv[K]; }
            n_out[K] = tot; cum_sm += add_s; sm_out[K] = cum_sm;
            if (mode == 1) n_adv[K] = adv_s;
        }
        uint64_t pos = 0;
        for (int K = 21; K <= 24; K++) {
            off_out[K - 21] = pos;
            uint64_t kp0 = pos;
            for (int t = 0; t < NT; t++) {
                memcpy(s_out + pos, args[t].sets[K], (size_t)args[t].set_n[K] * 4);
                pos += args[t].set_n[K];
                free(args[t].sets[K]);
            }
            qsort(s_out + kp0, (size_t)(pos - kp0), 4, cmp_u32);
        }
        off_out[4] = pos;
        free(cur); free(nxt);
    }
}

// ---------------- [IA2] MT u320 PACKER + 4-STAGE SCALE75 ROUTE-C + MT TMAX VERIFY ----------------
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
static inline u384 u384_add(u384 a, u384 b) { __uint128_t c = 0; for (int i = 0; i < 6; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline u384 u384_sub(u384 a, u384 b) { uint64_t bor = 0; for (int i = 0; i < 6; i++) { __uint128_t ai = a.w[i], bi = (__uint128_t)b.w[i] + bor; if (ai >= bi) { a.w[i] = (uint64_t)(ai - bi); bor = 0; } else { a.w[i] = (uint64_t)((((__uint128_t)1 << 64) + ai) - bi); bor = 1; } } return a; }
static inline u384 mul_u128_u256_to_u384(__uint128_t x, u256 y) {
    uint64_t xl = (uint64_t)x, xh = (uint64_t)(x >> 64); u384 r; __uint128_t c = 0;
    for (int i = 0; i < 4; i++) { c += (__uint128_t)xl * y.w[i]; r.w[i] = (uint64_t)c; c >>= 64; } r.w[4] = (uint64_t)c; r.w[5] = 0;
    if (xh) { c = 0; for (int i = 0; i < 4; i++) { c += (__uint128_t)xh * y.w[i] + r.w[i + 1]; r.w[i + 1] = (uint64_t)c; c >>= 64; } r.w[5] += (uint64_t)c; }
    return r;
}
static inline double u384_to_double(u384 a) { double r = 0.0, s = 1.0; for (int i = 0; i < 6; i++) { r += (double)a.w[i] * s; s *= 18446744073709551616.0; } return r; }
static inline u1536 pow4_u384(u384 x) {
    uint64_t s2[12] = {0};
    for (int i = 0; i < 6; i++) { __uint128_t c = 0; for (int j = 0; j < 6; j++) { c += (__uint128_t)x.w[i] * x.w[j] + s2[i + j]; s2[i + j] = (uint64_t)c; c >>= 64; } s2[i + 6] += (uint64_t)c; }
    u1536 r; memset(&r, 0, sizeof(r));
    for (int i = 0; i < 12; i++) { __uint128_t c = 0; for (int j = 0; j < 12; j++) { c += (__uint128_t)s2[i] * s2[j] + r.w[i + j]; r.w[i + j] = (uint64_t)c; c >>= 64; } if (i + 12 < 24) r.w[i + 12] += (uint64_t)c; }
    return r;
}
static inline int u1536_bitlen(const u1536 *a) { for (int i = 23; i >= 0; i--) if (a->w[i]) return i * 64 + 64 - __builtin_clzll(a->w[i]); return 0; }
static inline int u1536_gt_shl(const u1536 *a, const u1536 *b, int k) {
    int ws = k >> 6, bs = k & 63;
    for (int i = 23; i >= 0; i--) {
        uint64_t bv = 0; int src = i - ws;
        if (src >= 0) { bv = b->w[src] << bs; if (bs && src > 0) bv |= b->w[src - 1] >> (64 - bs); }
        if (a->w[i] != bv) return a->w[i] > bv;
    }
    return 0;
}
typedef struct { __uint128_t en, pL, qL, pR, qR; u384 gL, gR; double rL, rR; } Cand;
typedef struct { int32_t lo, idx; __uint128_t en; } BrC;
static int cmp_brc(const void *a, const void *b) { const BrC *x = (const BrC *)a, *y = (const BrC *)b; if (x->lo != y->lo) return (x->lo < y->lo) ? -1 : 1; return (x->en > y->en) ? -1 : (x->en < y->en ? 1 : 0); }
static int solve_cands_full(const Cand *cands, int nc, __uint128_t k0, double alp_f, u256 SCALE, double c4, __uint128_t *out_ks, int32_t *out_e, int32_t *out_br, __uint128_t *out_qm) {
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
            int32_t hi = (en < hi_d) ? (int32_t)en : (int32_t)hi_d; if (hi <= 0) continue;
            int32_t eL_hi = (mrL > hi) ? (int32_t)ceil(c4 * log(mrL / hi) + 1e-12) : 0, eR_hi = (int32_t)ceil(c4 * log(1.0 + mrR / hi) + 1e-12);
            int32_t em_hi = (eL_hi > eR_hi) ? eL_hi : eR_hi; if ((int64_t)em_hi * Dnum > (int64_t)400 * hi) continue;
            int32_t lo = ((em_hi * Dnum + 399) / 400); if (lo < 1) lo = 1; int32_t hi_b = hi;
            if (lo < hi_b) {
                int32_t eL_lo = (mrL > lo) ? (int32_t)ceil(c4 * log(mrL / lo) + 1e-12) : 0, eR_lo = (int32_t)ceil(c4 * log(1.0 + mrR / lo) + 1e-12);
                int32_t em_lo = (eL_lo > eR_lo) ? eL_lo : eR_lo; if ((int64_t)em_lo * Dnum <= (int64_t)400 * lo) hi_b = lo;
            }
            while (lo < hi_b) {
                int32_t mid = (lo + hi_b) >> 1;
                int32_t eL = (mrL > mid) ? (int32_t)ceil(c4 * log(mrL / mid) + 1e-12) : 0, eR = (int32_t)ceil(c4 * log(1.0 + mrR / mid) + 1e-12);
                int32_t em = (eL > eR) ? eL : eR; if ((int64_t)em * Dnum <= (int64_t)400 * mid) hi_b = mid; else lo = mid + 1;
            }
            brs[nb++] = (BrC){lo, i, en128};
        }
        if (nb == 0) return 0; qsort(brs, nb, sizeof(BrC), cmp_brc);
        __uint128_t cur_end = 0; int has_cur = 0, best_st = -1;
        for (int j = 0; j < nb; j++) { if (!has_cur || (__uint128_t)brs[j].lo > cur_end + 1) { best_st = brs[j].lo; cur_end = brs[j].en; has_cur = 1; } else if (brs[j].en > cur_end) cur_end = brs[j].en; if (cur_end >= k0) break; }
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
static inline int add_cand(Cand *buf, int nc, __uint128_t pL, __uint128_t qL, __uint128_t pR, __uint128_t qR, u256 La, u256 Ua, u256 L2, u256 U2, u256 SCALE, __uint128_t *max_en) {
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
void run_rc_batch(int32_t N, const uint32_t *as, const uint64_t *packed, const double *alpf, const uint64_t *tbl_w5, const uint64_t *consts, double c4, int32_t n_thr,
                  uint64_t *out_ks, int32_t *out_flags, int32_t *out_e, int32_t *out_br, uint64_t *out_ai, uint64_t *out_qm_lo, uint64_t *out_qm_hi, uint64_t *out_km, uint64_t *out_kp) {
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

typedef struct { int32_t tid, nt, N; const uint32_t *as; const uint64_t *packed, *out_km, *out_kp; u256 L2_70, U2_70; uint64_t *out_t_per_a; int32_t non1, oc, mst, err; } VTMArg;
static void *vtmax_worker(void *vp) {
    VTMArg *arg = (VTMArg *)vp; int non1 = 0, oc = 0, mst = 0, err = 0;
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
                        st_c++; __uint128_t y = (__uint128_t)a * cur + (int64_t)sgn;
                        uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
                        int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
                        __uint128_t nxt = y >> v;
                        if (nxt < x0) { ok = 1; break; }
                        if (nxt == x0) { if (x0 == 1) oc++; else non1++; ok = 1; break; }
                        if (v >= 2) { if (dl <= 1) { ok = 1; break; } dl--; }
                        cur = nxt;
                    }
                    if (!ok) err++;
                    if (st_c > mst) mst = st_c;
                }
            }
        }
        arg->out_t_per_a[i] = best_T;
    }
    arg->non1 = non1; arg->oc = oc; arg->mst = mst; arg->err = err; return NULL;
}
void verify_tmax_scan_mt(int32_t N, const uint32_t *as, const uint64_t *packed, const uint64_t *out_km, const uint64_t *out_kp, const uint64_t *ln2_arr,
                         uint64_t *out_t_per_a, int32_t *non1_out, int32_t *oc_out, int32_t *mst_out, int32_t *err_out) {
    u256 L2_70 = {{ln2_arr[0],ln2_arr[1],ln2_arr[2],ln2_arr[3]}}, U2_70 = {{ln2_arr[4],ln2_arr[5],ln2_arr[6],ln2_arr[7]}};
    pthread_t thrs[NT]; VTMArg args[NT];
    for (int t = 0; t < NT; t++) { args[t] = (VTMArg){t, NT, N, as, packed, out_km, out_kp, L2_70, U2_70, out_t_per_a, 0,0,0,0}; pthread_create(&thrs[t], NULL, vtmax_worker, &args[t]); }
    int32_t n1 = 0, oc = 0, ms = 0, er = 0;
    for (int t = 0; t < NT; t++) { pthread_join(thrs[t], NULL); n1 += args[t].non1; oc += args[t].oc; er += args[t].err; if (args[t].mst > ms) ms = args[t].mst; }
    *non1_out = n1; *oc_out = oc; *mst_out = ms; *err_out = er;
}

// ---------------- [IA3] O(K) INCREMENTAL u1152 BEAM + u16k DIRECT RETURN ----------------
typedef struct { uint64_t w[18]; } u1152;
static inline u1152 u1152_zero(void) { u1152 r; memset(&r, 0, sizeof(r)); return r; }
static inline u1152 u1152_bit(int k) { u1152 r = u1152_zero(); r.w[k >> 6] = 1ULL << (k & 63); return r; }
static inline u1152 u1152_add_u32(u1152 a, uint32_t b) { __uint128_t c = (__uint128_t)a.w[0] + b; a.w[0] = (uint64_t)c; c >>= 64; for (int i = 1; i < 18 && c; i++) { c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline u1152 u1152_add(u1152 a, u1152 b) { __uint128_t c = 0; for (int i = 0; i < 18; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline int u1152_eq(u1152 a, u1152 b) { for (int i = 0; i < 18; i++) if (a.w[i] != b.w[i]) return 0; return 1; }
static inline int u1152_lt(u1152 a, u1152 b) { for (int i = 17; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i]; return 0; }
static inline u1152 u1152_mul3(u1152 a) { __uint128_t c = 0; for (int i = 0; i < 18; i++) { c += (__uint128_t)a.w[i] * 3ULL; a.w[i] = (uint64_t)c; c >>= 64; } return a; }
static inline u1152 u1152_shl1(u1152 a) { u1152 r; r.w[0] = a.w[0] << 1; for (int i = 1; i < 18; i++) r.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63); return r; }
static inline u1152 u1152_shr1(u1152 a) { u1152 r; for (int i = 0; i < 17; i++) r.w[i] = (a.w[i] >> 1) | (a.w[i + 1] << 63); r.w[17] = a.w[17] >> 1; return r; }
static inline u1152 u1152_mul3_p1_shr1(u1152 a) { __uint128_t c = 1; uint64_t tmp[18]; for (int i = 0; i < 18; i++) { c += (__uint128_t)a.w[i] * 3ULL; tmp[i] = (uint64_t)c; c >>= 64; } u1152 r; for (int i = 0; i < 17; i++) r.w[i] = (tmp[i] >> 1) | (tmp[i + 1] << 63); r.w[17] = (tmp[17] >> 1) | ((uint64_t)c << 63); return r; }
static int32_t MIN_O[1140]; static u1152 POW3[725];
static void init_tables(void) {
    MIN_O[0] = 0; u1152 p3 = u1152_bit(0), p2 = u1152_bit(0); int o = 0;
    for (int t = 1; t < 1140; t++) { p2 = u1152_shl1(p2); while (u1152_lt(p3, p2)) { p3 = u1152_mul3(p3); o++; } MIN_O[t] = o; }
    POW3[0] = u1152_bit(0); for (int i = 1; i < 725; i++) POW3[i] = u1152_mul3(POW3[i - 1]);
}
typedef struct { u1152 r, u1, u2; double score, cd1, cd2, delta; int32_t o1, o2; } IncBeam;
static int cmp_inc(const void *a, const void *b) { double sa = ((const IncBeam *)a)->score, sb = ((const IncBeam *)b)->score; return (sa < sb) ? -1 : (sa > sb ? 1 : 0); }
static inline int trace_s24_fast(uint64_t r, int K) { uint64_t u = r; int32_t o = 0; for (int s = 1; s <= K; s++) { if (u & 1) { o++; u = (3 * u + 1) >> 1; } else u >>= 1; if (o < MIN_O[s]) return 0; } return 1; }
static inline void trace_init24(u1152 r, int K, u1152 *out_u, int32_t *out_o, double *out_cd3) {
    u1152 u = r; int32_t o = 0; double cd3 = 0.0, inv3 = 1.0 / 3.0, p3 = 1.0, p2 = 1.0;
    for (int s = 1; s <= K; s++) { if (u.w[0] & 1) { o++; u = u1152_mul3_p1_shr1(u); p3 *= inv3; cd3 += p2 * p3; } else u = u1152_shr1(u); p2 *= 2.0; }
    *out_u = u; *out_o = o; *out_cd3 = cd3;
}
int beam_hunt_inc1152(int32_t K_max, int32_t beam_w, int32_t d, double o_pen, int32_t req_m128, int32_t check_k,
                      int32_t *out_K, int32_t *out_o, uint64_t *out_w18, double *out_delta_prev) {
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
            u1152 rr = u1152_zero(); rr.w[0] = s24[i]; u1152 u1, u2; int32_t o1, o2; double cd1, cd2;
            trace_init24(rr, 24, &u1, &o1, &cd1); trace_init24(u1152_add_u32(rr, (uint32_t)d), 24, &u2, &o2, &cd2);
            beam[nb++] = (IncBeam){rr, u1, u2, 0.0, cd1, cd2, cd1 - cd2, o1, o2};
        }
    }
    free(s24); free(bm); *out_K = -1; *out_o = 0; *out_delta_prev = 0.0; double p2 = exp2(24.0);
    for (int K = 25; K <= K_max; K++) {
        u1152 half = u1152_bit(K - 1); int nn = 0;
        for (int i = 0; i < nb; i++) {
            const IncBeam *cur = &beam[i];
            for (int bit = 0; bit < 2; bit++) {
                u1152 r1 = bit ? u1152_add(cur->r, half) : cur->r;
                u1152 u1 = bit ? u1152_add(cur->u1, POW3[cur->o1]) : cur->u1;
                u1152 u2 = bit ? u1152_add(cur->u2, POW3[cur->o2]) : cur->u2;
                int32_t o1 = cur->o1, o2 = cur->o2; double cd1 = cur->cd1, cd2 = cur->cd2;
                if (u1.w[0] & 1) { o1++; u1 = u1152_mul3_p1_shr1(u1); cd1 += p2 / pow(3.0, (double)o1); } else u1 = u1152_shr1(u1);
                if (o1 < MIN_O[K]) continue;
                if (u2.w[0] & 1) { o2++; u2 = u1152_mul3_p1_shr1(u2); cd2 += p2 / pow(3.0, (double)o2); } else u2 = u1152_shr1(u2);
                if (o2 < MIN_O[K]) continue;
                if (u1152_eq(u1, u2) && o1 == o2) { *out_K = K; *out_o = o1; for (int k = 0; k < 18; k++) out_w18[k] = r1.w[k]; free(beam); free(nxtb); return 0; }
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


def u256_words(val):
    return [(val >> (64 * i)) & 0xFFFFFFFFFFFFFFFF for i in range(4)]


def u320_words(val):
    return [(val >> (64 * i)) & 0xFFFFFFFFFFFFFFFF for i in range(5)]


def build_ax_sieve(a, sgn, max_K):
    min_o = [0]
    oo = 0
    for t in range(1, max_K + 1):
        while (a ** oo) < (1 << t):
            oo += 1
        min_o.append(oo)
    surv = {0: np.array([1], dtype=np.uint64)}
    for K in range(1, max_K + 1):
        if K == 1:
            surv[1] = np.array([1], dtype=np.uint64)
            continue
        half = np.uint64(1 << (K - 1))
        cands = np.concatenate([surv[K - 1], surv[K - 1] + half])
        u = cands.copy()
        ov = np.zeros(len(cands), dtype=np.int32)
        alive = np.ones(len(cands), dtype=bool)
        for s in range(1, K + 1):
            odd = alive & ((u & np.uint64(1)) == np.uint64(1))
            ev = alive & ~odd
            ov[odd] += 1
            u[odd] = (np.uint64(a) * u[odd] + np.int64(sgn)) >> np.uint64(1)
            u[ev] >>= np.uint64(1)
            alive &= (ov >= min_o[s])
        surv[K] = np.sort(cands[alive])
    return surv


def build_ax_tables(a, sgn, B_MAC, max_stp):
    M_B = 1 << B_MAC
    tab_s = np.zeros(M_B, dtype=np.int32)
    tab_tv = np.zeros(M_B, dtype=np.int32)
    tab_coef = np.zeros(M_B, dtype=np.uint64)
    tab_add = np.zeros(M_B, dtype=np.int64)
    t1_s = np.zeros(M_B, dtype=np.int32)
    t1_tv = np.zeros(M_B, dtype=np.int32)
    t1_coef = np.zeros(M_B, dtype=np.uint64)
    t1_add = np.zeros(M_B, dtype=np.int64)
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


# =============================================================================
# COMPILE /tmp C KERNELS IN PARALLEL WITH PRIME SIEVE UP TO 1,850,005
# =============================================================================
with tempfile.TemporaryDirectory(prefix="ia_") as tmpdir:
    cp = os.path.join(tmpdir, "ia.c")
    sp = os.path.join(tmpdir, "ia.so")
    with open(cp, "w") as f:
        f.write(C_IA_SRC)
    clang_proc = subprocess.Popen(
        ["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp, "-lm"]
    )

    MAX_A = 1850006
    spf = list(range(MAX_A))
    for i in range(2, int(MAX_A ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, MAX_A, i):
                if spf[j] == j: spf[j] = i

    as_list = list(range(1666671, 1850002, 2))
    N_rc = len(as_list)
    assert N_rc == 91666 and 833334 + N_rc == 925000 and 925000 * 6 == 5550000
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
    lib.build_s1_s24_mt.argtypes = [ctypes.c_void_p] * 9
    lib.pack_all_mt.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 3 + [ctypes.c_int32] + [ctypes.c_void_p] * 2
    lib.run_rc_batch.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 5 + [ctypes.c_double, ctypes.c_int32] + [ctypes.c_void_p] * 9
    lib.verify_tmax_scan_mt.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 10
    lib.beam_hunt_inc1152.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_double] + [ctypes.c_int32] * 2 + [ctypes.c_void_p] * 4
    lib.dr_scan_c.argtypes = [ctypes.c_uint64, ctypes.c_int32] + [ctypes.c_void_p] * 5 + [ctypes.c_int32] * 3 + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [IA1] TERRAS BALLOT-DECAY K^{-3/2} * 0.965907^K (K=1..24) & OPT K=23/24
    # =========================================================================
    print("\n[IA1] TERRAS STOPPING-TIME BALLOT DECAY LAW (K = 1..24) & OPT K = 23/24 CROSSOVER BLUEPRINT")

    t_s0 = time.perf_counter()
    nt_c = (ctypes.c_uint64 * 26)(); smt_c = (ctypes.c_uint64 * 26)()
    n2_c = (ctypes.c_uint64 * 26)(); sm2_c = (ctypes.c_uint64 * 26)(); nadv_c = (ctypes.c_uint64 * 26)()
    s_t_buf = np.empty(700000, dtype=np.uint32); off_t = (ctypes.c_uint64 * 6)()
    s_2_buf = np.empty(800000, dtype=np.uint32); off_2 = (ctypes.c_uint64 * 6)()
    lib.build_s1_s24_mt(nt_c, smt_c, n2_c, sm2_c, nadv_c, s_t_buf.ctypes.data, off_t, s_2_buf.ctypes.data, off_2)
    dt_s24 = time.perf_counter() - t_s0

    # Independent exact Terras bijection DP (K = 1..2,000) to cross-check 8T C on K=1..24 & asymptotic C*K^{-3/2}
    min_o_dp = [0]; oo = 0
    for s in range(1, 2005):
        while 3 ** oo < (1 << s): oo += 1
        min_o_dp.append(oo)
    dp_int = {1: 1}; dp_exact = {1: 1}
    for s in range(2, 25):
        ndp = {}; mk = min_o_dp[s]
        for o, cnt in dp_int.items():
            if o >= mk: ndp[o] = ndp.get(o, 0) + cnt
            if o + 1 >= mk: ndp[o + 1] = ndp.get(o + 1, 0) + cnt
        dp_int = ndp; dp_exact[s] = sum(dp_int.values())
    for K in range(1, 25):
        assert int(nt_c[K]) == dp_exact[K]
        assert int(nadv_c[K]) == int(nt_c[K])
    assert (int(nt_c[21]), int(nt_c[22]), int(nt_c[23]), int(nt_c[24])) == (46611, 93222, 168807, 286581)
    assert (int(n2_c[21]), int(n2_c[22]), int(n2_c[23]), int(n2_c[24])) == (59059, 105670, 198892, 367699)

    p_log32 = math.log(2.0) / math.log(3.0)
    H2 = -(p_log32 * math.log2(p_log32) + (1.0 - p_log32) * math.log2(1.0 - p_log32))
    rho_T = 2.0 ** (H2 - 1.0)
    assert abs(rho_T - 0.965906553) < 1e-8

    dp_flt = {1: 1.0 / rho_T}; rTs = {1: 1.0 / rho_T}
    scale_dp = 0.5 / rho_T
    for K in range(2, 2001):
        ndp = {}; mk = min_o_dp[K]
        for o, val in dp_flt.items():
            if o >= mk: ndp[o] = ndp.get(o, 0.0) + val * scale_dp
            if o + 1 >= mk: ndp[o + 1] = ndp.get(o + 1, 0.0) + val * scale_dp
        dp_flt = ndp; rTs[K] = sum(dp_flt.values())
    assert abs(rTs[24] - int(nt_c[24]) / ((1 << 23) * (rho_T ** 24))) < 1e-10

    def ols_slope(ks):
        xs = [math.log(k) for k in ks]; ys = [math.log(rTs[k]) for k in ks]
        mx = sum(xs) / len(xs); my = sum(ys) / len(ys)
        return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)

    sl_2_24 = ols_slope(range(2, 25))
    sl_12_24 = ols_slope(range(12, 25))
    sl_24_100 = ols_slope(range(24, 101))
    sl_100_500 = ols_slope(range(100, 501))
    sl_500_2k = ols_slope(range(500, 2001))
    assert -1.52 < sl_500_2k < -1.42 and sl_12_24 < -0.90
    cv_05_2k = np.std([rTs[k] * (k ** 0.5) for k in range(500, 2001)]) / np.mean([rTs[k] * (k ** 0.5) for k in range(500, 2001)])
    cv_15_2k = np.std([rTs[k] * (k ** 1.5) for k in range(500, 2001)]) / np.mean([rTs[k] * (k ** 1.5) for k in range(500, 2001)])
    assert cv_15_2k < 0.03 and cv_05_2k > 10.0 * cv_15_2k

    print(f"  * 8-Thread C S_1..S_24 Exact Sieve (dt={dt_s24:.3f}s, DropOrAdv == S_K^Terras across ALL K=1..24!):")
    print(f"    - Stirling-Chernoff-Ballot Base: p=log_3(2)={p_log32:.9f}, H_2(p)={H2:.9f}, rho_T=2^{{H_2-1}}={rho_T:.9f}")
    print("      K | |S_K|(Terras) | |S_K|/2^{K-1} | |S_K|/2^K  | r_T(K)=dens/rho^K | r_T*K^{0.5} | r_T*K^{1.5} | r_T*(K+18)^{1.5} | |S_K|(2adic)")
    for K in range(1, 25):
        stK = int(nt_c[K]); s2K = int(n2_c[K]); odd_tot = 1 << (K - 1)
        d_odd = stK / odd_tot; d_all = stK / (1 << K); rT = d_odd / (rho_T ** K)
        print(f"     {K:2d} | {stK:13,d} |   {d_odd:.7f} | {d_all:.7f} |         {rT:.7f} |    {rT*(K**0.5):.6f} |    {rT*(K**1.5):8.5f} |         {rT*((K+18)**1.5):8.4f} | {s2K:12,d}")

    print(f"    - Ballot Law Test (C*K^{{-3/2}} vs K^{{-1/2}}): K^{{-1/2}} REJECTED (r_T*K^{{0.5}} drops {rTs[1]:.4f} -> {rTs[24]*(24**0.5):.4f} on K=1..24 -> {rTs[2000]*(2000**0.5):.6f} @ K=2000)!")
    print(f"      * Log-log OLS slope of r_T(K): [2..24]={sl_2_24:.4f}, [12..24]={sl_12_24:.4f}, [24..100]={sl_24_100:.4f}, [100..500]={sl_100_500:.4f}, [500..2,000]={sl_500_2k:.4f} -> -3/2 (-1.5000)!")
    print(f"      * Shifted ballot law r_T*(K+18)^{{1.5}} = ({rTs[16]*(34**1.5):.3f} @16, {rTs[24]*(42**1.5):.3f} @24, {rTs[100]*(118**1.5):.3f} @100, {rTs[400]*(418**1.5):.3f} @400, {rTs[2000]*(2018**1.5):.3f} @2000) | K=500..2000 C={rTs[2000]*(2000**1.5):.4f} (CV_3/2={cv_15_2k:.4f} << CV_1/2={cv_05_2k:.4f})!")

    def leaves_upto(s_np, K, B):
        M = 1 << K; invM = M % 3
        sub = s_np[s_np <= B]
        if len(sub) == 0: return 0
        mj = (B - sub) // M; pos = mj >= 1; mj_p = mj[pos]; r_p = sub[pos]
        bj = (-r_p * invM) % 3
        cb = np.where(bj == 0, mj_p // 3, np.where(mj_p >= bj, (mj_p - bj) // 3 + 1, 0))
        return int(np.sum(mj_p - cb))

    def W_mod(s_np, K, sm_n, B):
        return (1 << (K - 1)) + leaves_upto(s_np, K, B) + sm_n

    def find_B_cross(s1, K1, sm1, s2, K2, sm2, blo, bhi):
        while blo < bhi:
            mid = (blo + bhi) // 2
            if W_mod(s2, K2, sm2, mid) <= W_mod(s1, K1, sm1, mid): bhi = mid
            else: blo = mid + 1
        assert W_mod(s2, K2, sm2, blo) <= W_mod(s1, K1, sm1, blo)
        assert W_mod(s2, K2, sm2, blo - 1) > W_mod(s1, K1, sm1, blo - 1)
        return blo, W_mod(s1, K1, sm1, blo), W_mod(s2, K2, sm2, blo)

    s2_sets = {K: s_2_buf[int(off_2[K - 21]):int(off_2[K - 20])].astype(np.int64) for K in range(21, 25)}
    st_sets = {K: s_t_buf[int(off_t[K - 21]):int(off_t[K - 20])].astype(np.int64) for K in range(21, 25)}

    bc2_21_22, w2_21a, w2_22a = find_B_cross(s2_sets[21], 21, int(sm2_c[21]), s2_sets[22], 22, int(sm2_c[22]), 285000000, 1500000000)
    bc2_22_23, w2_22b, w2_23b = find_B_cross(s2_sets[22], 22, int(sm2_c[22]), s2_sets[23], 23, int(sm2_c[23]), 200000000, 10000000000)
    bc2_23_24, w2_23c, w2_24c = find_B_cross(s2_sets[23], 23, int(sm2_c[23]), s2_sets[24], 24, int(sm2_c[24]), 500000000, 10000000000)
    assert bc2_21_22 == 534162587

    bct_22_23, wt_22b, wt_23b = find_B_cross(st_sets[22], 22, int(smt_c[22]), st_sets[23], 23, int(smt_c[23]), 200000000, 10000000000)
    bct_23_24, wt_23c, wt_24c = find_B_cross(st_sets[23], 23, int(smt_c[23]), st_sets[24], 24, int(smt_c[24]), 500000000, 10000000000)
    bct_21_24, wt_21d, wt_24d = find_B_cross(st_sets[21], 21, int(smt_c[21]), st_sets[24], 24, int(smt_c[24]), 500000000, 10000000000)

    B_47468, B_79335 = 1447682233, 7216102493
    print("  * OPT K = 22 -> 23 -> 24 Crossover Valley Blueprint (Static-2adic vs Terras/DropOrAdv):")
    print(f"    - Static-2adic (S_21=59,059, S_22=105,670, S_23=198,892, S_24=367,699 | sm=[46443, 85814, 156283, 288896]):")
    print(f"      * B_cross(21->22) = {bc2_21_22:,d} (q_21={bc2_21_22/(1<<21):.2f}, W={w2_21a:,d}) [matches Report HP!]")
    print(f"      * B_cross(22->23) = {bc2_22_23:,d} (q_22={bc2_22_23/(1<<22):.2f}, q_23={bc2_22_23/(1<<23):.2f}, W_22={w2_22b:,d} == W_23={w2_23b:,d})")
    print(f"      * B_cross(23->24) = {bc2_23_24:,d} (q_23={bc2_23_24/(1<<23):.2f}, q_24={bc2_23_24/(1<<24):.2f}, W_23={w2_23c:,d} == W_24={w2_24c:,d})")
    w_47468 = {K: W_mod(s2_sets[K], K, int(sm2_c[K]), B_47468) for K in (21, 22, 23, 24)}
    w_79335 = {K: W_mod(s2_sets[K], K, int(sm2_c[K]), B_79335) for K in (21, 22, 23, 24)}
    assert min(w_47468, key=w_47468.get) == 22 and min(w_79335, key=w_79335.get) == 24
    print(f"      * Convergent targets: @B(47,468)={B_47468:,d} OPT=22 (W22={w_47468[22]:,d} < W23={w_47468[23]:,d}) | @B(79,335)={B_79335:,d} OPT=24 (W24={w_79335[24]:,d} < W23={w_79335[23]:,d} < W22={w_47468[22] if False else w_79335[22]:,d})")
    print(f"    - Terras/DropOrAdv (S_21=46,611, S_22=93,222=2*S_21, S_23=168,807, S_24=286,581 | sm=[39653, 70716, 132875, 245448]):")
    print(f"      * B_cross(22->23) = {bct_22_23:,d} (q_22={bct_22_23/(1<<22):.2f}, W_22={wt_22b:,d} == W_23={wt_23b:,d})")
    print(f"      * B_cross(23->24) = {bct_23_24:,d} (q_23={bct_23_24/(1<<23):.2f}, W_23={wt_23c:,d} == W_24={wt_24c:,d})")
    print(f"      * Parity-doubling shortcut (since S_22 == 2*S_21): B_cross(21->24) = {bct_21_24:,d} (q_21={bct_21_24/(1<<21):.2f}, W_21={wt_21d:,d} == W_24={wt_24d:,d})")

    # =========================================================================
    # [IA2] 5,550,000 ROUTE-C CASES (925,000 ODD MODULI!): [1,666,671..1,850,001]
    # =========================================================================
    print("\n[IA2] 5,550,000 ROUTE-C CASES (925,000 MOD!): [1,666,671..1,850,001] (91,666 B=21/E=103 MOD = 549,996 CASES)")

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

    print(f"  * 5,550,000 ROUTE-C [1,666,671..1,850,001] (91,666 mod = 549,996 cases, dt={dt_rc:.3f}s -> [3..1,850,001] = 5,550,000 CASES / 925,000 ODD MOD!): 0/549,996 non-{{1}} & 0/549,996 {{1}}!")
    print(f"    - 4-Stage SCALE75 closure (B=21 / E=103): {le60_all}/91,666 ({100.0*le60_all/N_rc:.2f}%) <= SCALE60, {only65:,d}/91,666 ({100.0*only65/N_rc:.2f}%) at SCALE65, {only70:,d}/91,666 ({100.0*only70/N_rc:.2f}%) at SCALE70, {only75}/91,666 ({[as_list[i] for i in s75_idxs]}) at SCALE75, 0/91,666 > SCALE75 (0/5,550,000 overall!)!")
    print(f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} primes + {N_rc-new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={c_mst.value}")

    # =========================================================================
    # [IA3] FIRST d=+148 WITNESS (S_1013 >= K=1,000!) & DR [1,301..1,349] (<= 250)
    # =========================================================================
    print("\n[IA3] FIRST d = +148 WITNESS (S_1013 >= K=1,000, 37-PT 4Z LADDER) & DR [1,301..1,349] (<= 250)")

    min_o = [0]; oo = 0
    for t in range(1, 1080):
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
            assert sorted({r % 128 for r in S8 if ((r + 148) % M) in bm}) == [27, 91, 103]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w18 = (ctypes.c_uint64 * 18)()
    lib.beam_hunt_inc1152(1100, 1800, 148, 0.0, 103, 980, ctypes.byref(kc), ctypes.byref(oc), w18, ctypes.byref(dpc))
    r1_148 = sum(int(w18[i]) << (64 * i) for i in range(18))
    assert (kc.value, oc.value) == (1013, 640) and min_o[1013] == 640 and r1_148 < (1 << 1013) and r1_148 % 128 == 103

    o148_0, v148_0, dc148_0, t148_0 = verify_pair_exact(r1_148, r1_148 + 148, 1013)
    o148_a, v148_a, dc148_a, _ = verify_pair_exact((1 << 1040) + r1_148, (1 << 1040) + r1_148 + 148, 1013)
    assert o148_0 == o148_a == 640 and dc148_0 == dc148_a == 148 * (3 ** 640)

    ladder37 = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228),
        (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330), (52, 348, 363), (56, 374, 387), (60, 400, 421), (64, 425, 443),
        (68, 450, 468), (72, 480, 497), (76, 500, 523), (80, 530, 550), (84, 550, 574), (88, 575, 600), (92, 600, 633), (96, 630, 659),
        (100, 650, 699), (104, 680, 731), (108, 700, 741), (112, 725, 761), (116, 760, 786), (120, 790, 820), (124, 815, 845), (128, 840, 871),
        (132, 870, 896), (136, 900, 925), (140, 925, 953), (144, 950, 978), (148, 980, 1013),
    ]
    mx_d = sum(d for d, _, _ in ladder37) / 37; my_d = sum(k for _, _, k in ladder37) / 37
    slp_d = sum((d - mx_d) * (k - my_d) for d, _, k in ladder37) / sum((d - mx_d) ** 2 for d, _, _ in ladder37)
    int_d = my_d - slp_d * mx_d

    print("  * S_8 Lock-In for d=+148 (invariant K=8..16): 3/128 classes {27,91,103} mod 128!")
    print(f"  * First Explicit d=+148 Witness >= K=1,000 (u1152 Beam w=1800, 103 mod 128, K=980 delta={dpc.value:.5f}): r1={r1_148:,d} (<2^1013, mod128=103), r2=r1+148!")
    print(f"    - Exact S_1013 merge (o=640 == MIN_O[1013], c1-c2=148*3^640) verified at off=0 (val={v148_0:,d}) & off=2^1040 (val={v148_a:,d}), tails={t148_0}!")
    print(f"  * 4Z 37-Point Ladder K_min(d)/d (d=4..148): [(148, 1013, {1013/148:.4f})] | 37-pt OLS ~ {slp_d:.4f}*d + {int_d:.4f}!")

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
    for a_val in range(1301, 1350, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        if dr[lp][0] > dr_max_p[0]: dr_max_p = (dr[lp][0], f"{lp}(k={dr[lp][1]},K={dr[lp][2]})")
        if dr[lm][0] > dr_max_m[0]: dr_max_m = (dr[lm][0], f"{lm}(k={dr[lm][1]},K={dr[lm][2]})")
        print(f"  * DR ({a_val}x+-1 <=250): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; {lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY")
    print(f"  * DR [1,301..1,349] (<= 250) Summary: 50/50 signs EMPTY (closing [21..1,349] = 1,330 signs!), max+={dr_max_p}, max-={dr_max_m}")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT IA ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
