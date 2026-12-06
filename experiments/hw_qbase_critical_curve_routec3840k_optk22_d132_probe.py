#!/usr/bin/env python3
"""
Report HW (§11.235): UNIVERSAL q-BASE CRITICAL CURVE a_c(q) = q^{q/(q-1)} & BRANCHING LAW
  a^{gamma - 1} = (q^gamma - 1)/(q - 1) ((q=3: 5, 7, 8) vs (q=5: 7, 8, 11) + a=7 CROSSING),
  5x+1 & 7x+1 PURE-INT LEAN KL CERTS (K=4,5), 3.84M ROUTE-C (60k B=21/E=103), d = +132 (S_896), & DR [1,101..1,149]!
  [HW1] Universal q-Base Law a^{gamma-1} = (q^gamma-1)/(q-1) & Critical Curve a_c(q) = q^{q/(q-1)}:
        - Computes critical curve a_c(q) for q in {2, 3, 4, 5} (4, 5.1962, 6.3496, 7.4767) and exact
          non-trivial roots gamma_{a,q}^* across q in {2, 3, 5}.
        - Runs exact 5e6 census for balanced symmetric (a x + c_x)/q^v (q=3: c_x in {-1,+1} for a=5,7,8;
          q=5: c_x in {-2,-1,+1,+2} for a=7,8,11), plus literal (ax+1)/3^v contrast at 1e6:
          proves a = 7 flips from fractal (q=2: 0.3735, q=3: 0.5586) to FULL DENSITY at q=5 (7 < 7.4767 -> 99.7%!)!
        - Computes & audits pure-int Lean-ready KL certificates (0 floats):
          5x+1 K=4 (125 st: gamma=83/250 & 333/1000, proving 1/3 misses by 9.7e-5) & K=5 (625 st: 1/3 & 3/8),
          and 7x+1 K=4 (343 st: gamma=1/5 & 21/100).
  [HW2] Route-C [1,160,003..1,280,001] (60,000 B=21/E=103 mod = 360,000 cases -> 3,840,000 cases / 640,000 mod):
        - 8T C 256-bit atanh ln(a) packer + MT u1536 SCALE70 solver + MT Tmax scan + Decimal checks.
  [HW3] First Explicit d = +132 Witness (u1024, S_896) & DR [1,101..1,149] (<= 250):
        - Invariant S_8..S_16 lock-in {27, 91, 123} mod 128; u1024 O(K) beam finds S_896
          (o=566 == MIN_O[896], mod128=91) verified at off=0 and off=2^920; 33-pt 4Z OLS.
        - DR [1,101..1,149] (<= 250) (25 mod = 50 signs -> 50/50 EMPTY, closing [21..1,149] = 1,130 signs!).
"""

import ctypes
from decimal import Decimal, getcontext
import hashlib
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
print("REPORT HW: UNIVERSAL q-BASE CRITICAL CURVE (q=3,5), LEAN 5x/7x CERTS, 3.84M ROUTE-C (60k B=21), d=+132 (S_896), & DR [1101..1149]")
print("=" * 124)


# =============================================================================
# /tmp C KERNELS: [HW1] q-BASE CENSUS, [HW2] PACK-u320 + RC-u1536, [HW3] u1024-BEAM + u16k-DR
# =============================================================================
C_HW_SRC = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

// ---------------- [HW1] UNIVERSAL q-BASE CENSUS ----------------
// mode 0 = balanced symmetric shift c_x in [-(q-1)/2 .. +(q-1)/2] (subcritical & near-critical sequential st[X])
// mode 2 = literal (a*x + 1)/q^v (no residue shift)
void run_q_seq_census(int32_t a, int32_t q, int32_t mode, int64_t X, int32_t max_steps,
                      const int64_t *chk_x, int32_t n_chk,
                      int64_t *out_c1, int64_t *out_call, int32_t *out_nc, int64_t *out_cycs, int64_t *out_cs) {
    uint8_t *st = (uint8_t *)calloc((size_t)(X + 1), 1);
    int64_t cycs[32]; int32_t nc = 0;
    int64_t path[2048];
    int64_t cnt[32] = {0}, cs = 0; int ci = 0;
    int32_t halfq = q / 2;
    uint64_t u_lim = (UINT64_MAX - (uint64_t)q) / (uint64_t)a;
    for (int64_t n = 1; n <= X; n++) {
        uint8_t s;
        if (n % q == 0) {
            s = st[n / q];
            st[n] = s;
        } else {
            s = st[n];
            if (s == 0) {
                uint64_t u = (uint64_t)n; int plen = 0; uint8_t res = 254; int hit_lim = 0;
                for (int k = 0; k < max_steps; k++) {
                    if (u <= (uint64_t)X) {
                        uint8_t kst = st[u];
                        if (kst != 0) { res = kst; break; }
                        int hit = 0;
                        for (int j = plen - 1; j >= 0; j--) {
                            if (path[j] == (int64_t)u) {
                                int64_t mn = (int64_t)u;
                                for (int p = j + 1; p < plen; p++) if (path[p] < mn) mn = path[p];
                                int cidx = -1;
                                for (int p = 0; p < nc; p++) if (cycs[p] == mn) { cidx = p; break; }
                                if (cidx < 0 && nc < 30) { cidx = nc; cycs[nc++] = mn; }
                                res = (uint8_t)(1 + cidx); hit = 1; break;
                            }
                        }
                        if (hit) break;
                        if (plen < 2048) path[plen++] = (int64_t)u;
                    }
                    if (u % (uint64_t)q == 0) {
                        u /= (uint64_t)q;
                    } else {
                        if (u > u_lim) { hit_lim = 1; res = 254; break; }
                        uint64_t y = (uint64_t)a * u;
                        if (mode == 0) {
                            int32_t rem = (int32_t)(y % (uint64_t)q);
                            int32_t c = (rem <= halfq) ? (-rem) : (q - rem);
                            y = (uint64_t)((int64_t)y + c);
                        } else {
                            y += 1ULL;
                        }
                        while (y % (uint64_t)q == 0) y /= (uint64_t)q;
                        u = y;
                    }
                    if (k == max_steps - 1) cs++;
                }
                if (res != 254 || hit_lim) {
                    for (int j = 0; j < plen; j++) if (st[path[j]] == 0) st[path[j]] = res;
                }
                s = res;
            }
        }
        if (s >= 1 && s <= nc) cnt[s]++;
        if (ci < n_chk && n == chk_x[ci]) {
            int64_t tot = 0, c1 = 0;
            for (int j = 1; j <= nc; j++) {
                tot += cnt[j];
                if (cycs[j - 1] == 1) c1 = cnt[j];
            }
            out_c1[ci] = c1; out_call[ci] = tot; ci++;
        }
    }
    *out_nc = nc; for (int i = 0; i < nc; i++) out_cycs[i] = cycs[i];
    *out_cs = cs; free(st);
}

// Fast 8-thread q-base census for supercritical high-escape regimes (q=3: a=7,8; q=5: a=11)!
typedef struct {
    int32_t tid, nt, a, q, halfq, max_steps;
    int64_t X, memN;
    const uint8_t *st;
    const int64_t *cycs; int32_t nc;
    uint8_t *res_arr; int64_t cs;
} QMTArg;

static void *q_mt_worker(void *vp) {
    QMTArg *arg = (QMTArg *)vp;
    int32_t a = arg->a, q = arg->q, halfq = arg->halfq, max_stp = arg->max_steps;
    int64_t X = arg->X, memN = arg->memN;
    const uint8_t *st = arg->st; const int64_t *cycs = arg->cycs; int32_t nc = arg->nc;
    uint8_t *res_arr = arg->res_arr;
    uint64_t u_lim = (UINT64_MAX - (uint64_t)q) / (uint64_t)a;
    int64_t n_lo = 1 + ((X * arg->tid) / arg->nt), n_hi = (X * (arg->tid + 1)) / arg->nt;
    int64_t cs = 0;
    for (int64_t n = n_lo; n <= n_hi; n++) {
        if (n % q == 0) continue;
        if (n <= memN && st[n] != 0) { res_arr[n] = st[n]; continue; }
        uint64_t u = (uint64_t)n, tort = u, pwr = 1, lam = 0;
        uint8_t res = 254;
        for (int s = 1; s <= max_stp; s++) {
            if (u <= (uint64_t)memN) { uint8_t k = st[u]; if (k != 0 && k != 254) { res = k; break; } }
            if (u % (uint64_t)q == 0) u /= (uint64_t)q;
            else {
                if (u > u_lim) { res = 254; break; }
                uint64_t y = (uint64_t)a * u; int32_t rem = (int32_t)(y % (uint64_t)q);
                int32_t c = (rem <= halfq) ? (-rem) : (q - rem);
                y = (uint64_t)((int64_t)y + c); while (y % (uint64_t)q == 0) y /= (uint64_t)q; u = y;
            }
            if (u == tort) {
                uint64_t mn = u, v = u;
                do {
                    if (v % (uint64_t)q == 0) v /= (uint64_t)q;
                    else {
                        uint64_t y = (uint64_t)a * v; int32_t rem = (int32_t)(y % (uint64_t)q);
                        int32_t c = (rem <= halfq) ? (-rem) : (q - rem);
                        y = (uint64_t)((int64_t)y + c); while (y % (uint64_t)q == 0) y /= (uint64_t)q; v = y;
                    }
                    if (v < mn) mn = v;
                } while (v != u);
                int hit = 0; for (int j = 0; j < nc; j++) if ((uint64_t)cycs[j] == mn) { res = (uint8_t)(1 + j); hit = 1; break; }
                if (!hit) res = 63; break;
            }
            if (++lam == pwr) { tort = u; pwr <<= 1; lam = 0; }
            if (s == max_stp) cs++;
        }
        res_arr[n] = res;
    }
    arg->cs = cs; return NULL;
}

void run_q_mt_census(int32_t a, int32_t q, int64_t X, int64_t memN, int32_t max_steps,
                     const int64_t *chk_x, int32_t n_chk,
                     int64_t *out_c1, int64_t *out_call, int32_t *out_nc, int64_t *out_cycs, int64_t *out_cs) {
    uint8_t *st = (uint8_t *)calloc((size_t)(memN + 1), 1);
    int64_t cycs[32]; int32_t nc = 0; int64_t path[1024]; int32_t halfq = q / 2;
    uint64_t u_lim = (UINT64_MAX - (uint64_t)q) / (uint64_t)a;
    for (int64_t n = 1; n <= memN; n++) {
        if (st[n] != 0) continue;
        if (n % q == 0) { st[n] = st[n / q]; continue; }
        uint64_t u = (uint64_t)n; int plen = 0; uint8_t res = 254;
        for (int k = 0; k < max_steps; k++) {
            if (u <= (uint64_t)memN) {
                if (st[u] != 0) { res = st[u]; break; }
                int hit = 0;
                for (int j = plen - 1; j >= 0; j--) {
                    if (path[j] == (int64_t)u) {
                        int64_t mn = (int64_t)u; for (int p = j + 1; p < plen; p++) if (path[p] < mn) mn = path[p];
                        int cidx = -1; for (int p = 0; p < nc; p++) if (cycs[p] == mn) { cidx = p; break; }
                        if (cidx < 0 && nc < 30) { cidx = nc; cycs[nc++] = mn; }
                        res = (uint8_t)(1 + cidx); hit = 1; break;
                    }
                }
                if (hit) break;
                if (plen < 1024) path[plen++] = (int64_t)u;
            }
            if (u % (uint64_t)q == 0) u /= (uint64_t)q;
            else {
                if (u > u_lim) { res = 254; break; }
                uint64_t y = (uint64_t)a * u; int32_t rem = (int32_t)(y % (uint64_t)q);
                int32_t c = (rem <= halfq) ? (-rem) : (q - rem);
                y = (uint64_t)((int64_t)y + c); while (y % (uint64_t)q == 0) y /= (uint64_t)q; u = y;
            }
        }
        if (res != 254) for (int j = 0; j < plen; j++) if (st[path[j]] == 0) st[path[j]] = res;
    }
    uint8_t *res_arr = (uint8_t *)calloc((size_t)(X + 1), 1);
    pthread_t th[8]; QMTArg args[8];
    for (int t = 0; t < 8; t++) {
        args[t] = (QMTArg){t, 8, a, q, halfq, max_steps, X, memN, st, cycs, nc, res_arr, 0};
        pthread_create(&th[t], NULL, q_mt_worker, &args[t]);
    }
    int64_t tcs = 0;
    for (int t = 0; t < 8; t++) { pthread_join(th[t], NULL); tcs += args[t].cs; }
    int idx1 = -1; for (int i = 0; i < nc; i++) if (cycs[i] == 1) idx1 = 1 + i;
    for (int ci = 0; ci < n_chk; ci++) {
        int64_t xk = chk_x[ci], c1 = 0, call = 0;
        for (int64_t n = 1; n <= xk; n++) {
            if (n % q == 0) continue;
            uint8_t r = res_arr[n];
            if (r >= 1 && r <= nc) {
                int mult = 1; int64_t t = n * q;
                while (t <= xk) { mult++; if (t > xk / q) break; t *= q; }
                call += mult;
                if (r == idx1) c1 += mult;
            }
        }
        out_c1[ci] = c1; out_call[ci] = call;
    }
    *out_nc = nc; for (int i = 0; i < nc; i++) out_cycs[i] = cycs[i];
    *out_cs = tcs; free(st); free(res_arr);
}

// ---------------- [HW2] MT u320 PACKER + u256/u384/u1536 ROUTE-C + MT TMAX VERIFY ----------------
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
static inline u320 compute_lg_u320(uint32_t a, const u320 *ln_j, u320 ln2) {
    int Ba=32-__builtin_clz(a), sh=Ba-7;
    uint32_t half_s=(sh>0)?(1U<<(sh-1)):0, j=(a+half_s)>>sh;
    uint64_t ref=(uint64_t)j<<sh; int neg=(a<ref);
    uint64_t diff=neg?(ref-a):(a-ref), den=(uint64_t)a+ref;
    u320 y=div_u64_256(diff,den), y2=u320_mul_256(y,y), term=y, s_corr=y;
    for(int k=1;k<=16;k++){term=u320_mul_256(term,y2);s_corr=u320_add(s_corr,div_u320_u32(term,(uint32_t)(2*k+1)));}
    s_corr=u320_add(s_corr,s_corr);
    u320 lg=u320_add(u320_mul_u64(ln2,(uint64_t)sh),ln_j[j-64]);
    return neg?u320_sub(lg,s_corr):u320_add(lg,s_corr);
}
typedef struct {
    int32_t tid, n_thr, N; const uint32_t *as; const uint64_t *packed; const double *alpf; const u320 *ln_j; u320 ln2_320;
    u256 L2_60, U2_60, S60, L2_65, U2_65, S65, L2_70, U2_70, S70, L2_75, U2_75, S75; double c4;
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
        for (int stg = 0; stg < 4; stg++) {
            u256 La, Ua, L2, U2, SC;
            if (stg == 0) { La=La60; Ua=Ua60; L2=arg->L2_60; U2=arg->U2_60; SC=arg->S60; }
            else if (stg == 1) { La=La65; Ua=Ua65; L2=arg->L2_65; U2=arg->U2_65; SC=arg->S65; }
            else if (stg == 2) { La=La70; Ua=Ua70; L2=arg->L2_70; U2=arg->U2_70; SC=arg->S70; }
            else {
                u256 base75 = scale_down_256(compute_lg_u320(a, arg->ln_j, arg->ln2_320), arg->S75);
                La=u256_sub(base75,p200); Ua=base75; {__uint128_t c=200;for(int w=0;w<4&&c;w++){c+=Ua.w[w];Ua.w[w]=(uint64_t)c;c>>=64;}}
                L2=arg->L2_75; U2=arg->U2_75; SC=arg->S75;
            }
            int nc=0; __uint128_t max_en=0;
            for(int n=1;n<len_cf-1;n++){nc=add_cand(buf,nc,(n&1)?p_cf[n-1]:p_cf[n],(n&1)?q_cf[n-1]:q_cf[n],(n&1)?p_cf[n]:p_cf[n-1],(n&1)?q_cf[n]:q_cf[n-1],La,Ua,L2,U2,SC,&max_en);if(q_cf[n]>q_stop)break;}
            if(max_en>=k0 && solve_cands_full(buf,nc,k0,alp_f,SC,arg->c4,ks,&le,&lbr,&qm)){flags|=1;break;}
            for(int n=1;n<len_cf-1;n++){uint64_t an1=a_cf[n+1];if(an1>1){uint64_t cs[4]={1,2,4,an1-1};for(int ci=0;ci<4;ci++){uint64_t c=cs[ci];if(c>=an1)continue;int dup=0;for(int k=0;k<ci;k++)if(cs[k]==c)dup=1;if(dup)continue;__uint128_t ps=p_cf[n-1]+(__uint128_t)c*p_cf[n],qs=q_cf[n-1]+(__uint128_t)c*q_cf[n];nc=add_cand(buf,nc,(n&1)?ps:p_cf[n],(n&1)?qs:q_cf[n],(n&1)?p_cf[n]:ps,(n&1)?q_cf[n]:qs,La,Ua,L2,U2,SC,&max_en);}}if(q_cf[n]>q_stop)break;}
            if(max_en>=k0 && solve_cands_full(buf,nc,k0,alp_f,SC,arg->c4,ks,&le,&lbr,&qm)){flags|=1;break;}
            for(int n=1;n<len_cf-1;n++){uint64_t an1=a_cf[n+1];if(an1>1){uint64_t seen_c[64];int ns=0;seen_c[ns++]=1;seen_c[ns++]=2;seen_c[ns++]=4;seen_c[ns++]=an1-1;for(uint64_t c=3;c<an1&&c<16;c++){int d=0;for(int k=0;k<ns;k++)if(seen_c[k]==c)d=1;if(!d&&nc<2040){seen_c[ns++]=c;__uint128_t ps=p_cf[n-1]+c*p_cf[n],qs=q_cf[n-1]+c*q_cf[n];nc=add_cand(buf,nc,(n&1)?ps:p_cf[n],(n&1)?qs:q_cf[n],(n&1)?p_cf[n]:ps,(n&1)?q_cf[n]:qs,La,Ua,L2,U2,SC,&max_en);}}for(uint64_t pw=8;pw<an1;pw*=2){int d=0;for(int k=0;k<ns;k++)if(seen_c[k]==pw)d=1;if(!d&&nc<2040){seen_c[ns++]=pw;__uint128_t ps=p_cf[n-1]+pw*p_cf[n],qs=q_cf[n-1]+pw*q_cf[n];nc=add_cand(buf,nc,(n&1)?ps:p_cf[n],(n&1)?qs:q_cf[n],(n&1)?p_cf[n]:ps,(n&1)?q_cf[n]:qs,La,Ua,L2,U2,SC,&max_en);}}}if(q_cf[n]>q_stop)break;}
            if(max_en>=k0 && solve_cands_full(buf,nc,k0,alp_f,SC,arg->c4,ks,&le,&lbr,&qm)){flags|=1;break;}
            if(stg==0)flags|=2; else if(stg==1)flags|=4; else if(stg==2)flags|=8; else flags|=16;
        }
        arg->out_flags[i]=flags; arg->out_e[i]=le; arg->out_br[i]=lbr;
        arg->out_qm_lo[i]=(uint64_t)qm; arg->out_qm_hi[i]=(uint64_t)(qm>>64);
        for(int mi=0;mi<3;mi++){uint64_t Kmax=(uint64_t)ks[mi];arg->out_ks[i*3+mi]=Kmax;uint64_t bm=1,bp=1;for(int n=0;n<len_cf;n++){if(q_cf[n]<=Kmax){if((n&1)==0)bm=(uint64_t)q_cf[n];else bp=(uint64_t)q_cf[n];}if(n>=1&&n<len_cf-1&&q_cf[n]<=Kmax){uint64_t cmx=(uint64_t)((Kmax-q_cf[n-1])/q_cf[n]);if(a_cf[n+1]<cmx)cmx=a_cf[n+1];if(cmx>=1){uint64_t qs=(uint64_t)(q_cf[n-1]+cmx*q_cf[n]);if(((n-1)&1)==0)bm=qs;else bp=qs;}}}arg->out_km[i*3+mi]=bm;arg->out_kp[i*3+mi]=bp;}
    }
    free(buf); return NULL;
}
void run_rc_batch(
    int32_t N, const uint32_t *as, const uint64_t *packed, const double *alpf, const uint64_t *tbl_w5,
    const uint64_t *consts, double c4, int32_t n_thr,
    uint64_t *out_ks, int32_t *out_flags, int32_t *out_e, int32_t *out_br,
    uint64_t *out_ai, uint64_t *out_qm_lo, uint64_t *out_qm_hi, uint64_t *out_km, uint64_t *out_kp
) {
    u320 ln_j[65]; for(int i=0;i<65;i++) for(int w=0;w<5;w++) ln_j[i].w[w]=tbl_w5[i*5+w];
    u256 L2_60={{consts[0],consts[1],consts[2],consts[3]}}, U2_60={{consts[4],consts[5],consts[6],consts[7]}}, S60={{consts[8],consts[9],consts[10],consts[11]}};
    u256 L2_65={{consts[12],consts[13],consts[14],consts[15]}}, U2_65={{consts[16],consts[17],consts[18],consts[19]}}, S65={{consts[20],consts[21],consts[22],consts[23]}};
    u256 L2_70={{consts[24],consts[25],consts[26],consts[27]}}, U2_70={{consts[28],consts[29],consts[30],consts[31]}}, S70={{consts[32],consts[33],consts[34],consts[35]}};
    u256 L2_75={{consts[36],consts[37],consts[38],consts[39]}}, U2_75={{consts[40],consts[41],consts[42],consts[43]}}, S75={{consts[44],consts[45],consts[46],consts[47]}};
    u320 ln2_320={{consts[48],consts[49],consts[50],consts[51],consts[52]}};
    pthread_t thrs[16]; RCArg args[16];
    for(int t=0;t<n_thr;t++){args[t]=(RCArg){t,n_thr,N,as,packed,alpf,ln_j,ln2_320,L2_60,U2_60,S60,L2_65,U2_65,S65,L2_70,U2_70,S70,L2_75,U2_75,S75,c4,out_ks,out_km,out_kp,out_ai,out_qm_lo,out_qm_hi,out_flags,out_e,out_br};pthread_create(&thrs[t],NULL,rc_worker,&args[t]);}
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

// ---------------- [HW3] O(K) INCREMENTAL u1024 BEAM + u16k DIRECT RETURN ----------------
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


def solve_q_root(a, q):
    ac = q ** (q / (q - 1.0))
    if a <= ac:
        return 1.0
    lo, hi = 1e-6, 1.0 - 1e-12
    for _ in range(100):
        m = 0.5 * (lo + hi)
        if (a ** (m - 1.0)) - ((q ** m - 1.0) / (q - 1.0)) > 0:
            lo = m
        else:
            hi = m
    return 0.5 * (lo + hi)


def make_verify_ax_int_cert(a, ord2, K, p_g, q_g, scale, wl=100000):
    N = a ** (K - 1); M = N // a; g = p_g / q_g
    inv2_a = (a + 1) // 2; p2o = 1 << ord2
    step_mul, m0_off = (p2o * inv2_a - 1) // a, (2 * inv2_a - 1) // a
    w_main_f = float(p2o) ** (-g)
    ws_f = [(float(a) / (1 << (t + 1))) ** g for t in range(ord2)]
    thit = {m: next(t for t in range(ord2) if (((1 << t) * m) % a) == inv2_a) for m in range(1, a) if any((((1 << t) * m) % a) == inv2_a for t in range(ord2))}
    c = [1.0] * N
    for _ in range(700):
        w = [min(c[r + j * M] for j in range(a)) for r in range(M)]
        cn = []
        for i in range(N):
            v = w_main_f * c[(p2o * i + step_mul) % N]
            m0 = 2 * i + m0_off; ma = m0 % a
            if ma in thit:
                th = thit[ma]; r0 = ((((1 << th) * m0) - inv2_a) // a) % M
                v += ws_f[th] * w[r0]
            cn.append(v)
        s = sum(cn) / N
        c = [0.5 * c[i] + 0.5 * cn[i] / s for i in range(N)]
    mn_c = min(c); u = [int(round(scale * v / mn_c)) for v in c]
    w_main_i = int(wl * w_main_f)
    while (w_main_i ** q_g) * (p2o ** p_g) > (wl ** q_g): w_main_i -= 1
    assert (w_main_i ** q_g) * (p2o ** p_g) <= (wl ** q_g)
    ws_i = {}
    for t in range(ord2):
        p2s = 1 << (t + 1); val = int(wl * ((float(a) / p2s) ** g))
        while (val ** q_g) * (p2s ** p_g) > (wl ** q_g) * (a ** p_g): val -= 1
        assert (val ** q_g) * (p2s ** p_g) <= (wl ** q_g) * (a ** p_g)
        ws_i[t] = val
    wu = [min(u[r + j * M] for j in range(a)) for r in range(M)]
    min_sl = 10 ** 30; min_rat = 1e9
    for i in range(N):
        rhs = w_main_i * u[(p2o * i + step_mul) % N]
        m0 = 2 * i + m0_off; ma = m0 % a
        if ma in thit:
            th = thit[ma]; r0 = ((((1 << th) * m0) - inv2_a) // a) % M
            rhs += ws_i[th] * wu[r0]
        sl = rhs - wl * u[i]
        if sl < min_sl: min_sl = sl
        min_rat = min(min_rat, rhs / (wl * u[i]))
    u_sha8 = hashlib.sha256((",".join(str(x) for x in u)).encode()).hexdigest()[:8]
    return K, N, p_g, q_g, wl, w_main_i, [ws_i[t] for t in range(ord2)], min(u), max(u), min_sl, min_rat, u_sha8, u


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


with tempfile.TemporaryDirectory(prefix="hw_") as td:
    cp, sp = os.path.join(td, "hw.c"), os.path.join(td, "hw.so")
    with open(cp, "w") as f:
        f.write(C_HW_SRC)
    clang_proc = subprocess.Popen(
        ["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp, "-lm"]
    )

    # Overlap SPF prime sieve up to 1,280,005 with clang compilation
    MAX_A = 1280005
    spf = list(range(MAX_A))
    for i in range(2, int(MAX_A ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, MAX_A, i):
                if spf[j] == j: spf[j] = i

    as_list = list(range(1160003, 1280002, 2))
    N_rc = len(as_list)
    assert N_rc == 60000 and 580000 + N_rc == 640000 and 640000 * 6 == 3840000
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
    lib.run_q_seq_census.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_int64] + [ctypes.c_int32] + [ctypes.c_void_p] * 6
    lib.run_q_mt_census.argtypes = [ctypes.c_int32] * 2 + [ctypes.c_int64] * 2 + [ctypes.c_int32] + [ctypes.c_void_p] * 6
    lib.pack_all_mt.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 3 + [ctypes.c_int32] + [ctypes.c_void_p] * 2
    lib.run_rc_batch.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 5 + [ctypes.c_double, ctypes.c_int32] + [ctypes.c_void_p] * 9
    lib.verify_tmax_scan.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 10
    lib.beam_hunt_inc.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_double] + [ctypes.c_int32] * 2 + [ctypes.c_void_p] * 4
    lib.dr_scan_c.argtypes = [ctypes.c_uint64, ctypes.c_int32] + [ctypes.c_void_p] * 5 + [ctypes.c_int32] * 3 + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [HW1] UNIVERSAL q-BASE LAW a^{gamma-1} = (q^gamma-1)/(q-1) & LEAN 5x/7x CERTS
    # =========================================================================
    print("\n[HW1] UNIVERSAL q-BASE CRITICAL CURVE a_c(q) = q^{q/(q-1)} & BRANCHING LAW a^{gamma-1} = (q^gamma-1)/(q-1)")
    ac_vals = {q: q ** (q / (q - 1.0)) for q in (2, 3, 4, 5)}
    print("  * Critical Curve a_c(q) = q^{q/(q-1)}:", ", ".join(f"q={q}: a_c={ac_vals[q]:.4f}" for q in (2, 3, 4, 5)))
    assert abs(ac_vals[3] - 5.19615242) < 1e-6 and abs(ac_vals[5] - 7.47674391) < 1e-6

    chks_q = [10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6, 5000000]
    chk_q_arr = (ctypes.c_int64 * len(chks_q))(*chks_q)
    a7_across = {}
    print("  * Exact 5,000,000 (5e6) Symmetric-Balanced q-Base Census (cs == 0) vs Universal Root gamma_{a,q}^*:")
    for q_v, a_v, use_seq, ms_q, mem_q in (
        (3, 5, True, 6000, 0),
        (3, 7, False, 2000, 300000),
        (3, 8, False, 2000, 300000),
        (5, 7, True, 2000, 0),
        (5, 8, False, 4000, 1200000),
        (5, 11, False, 2000, 300000),
    ):
        t_q0 = time.perf_counter()
        c1, call, cy = (ctypes.c_int64 * 5)(), (ctypes.c_int64 * 5)(), (ctypes.c_int64 * 32)()
        nc, cs = ctypes.c_int32(), ctypes.c_int64()
        if use_seq:
            lib.run_q_seq_census(a_v, q_v, 0, 5000000, ms_q, chk_q_arr, 5, c1, call, ctypes.byref(nc), cy, ctypes.byref(cs))
        else:
            lib.run_q_mt_census(a_v, q_v, 5000000, mem_q, ms_q, chk_q_arr, 5, c1, call, ctypes.byref(nc), cy, ctypes.byref(cs))
        dt_q = time.perf_counter() - t_q0
        assert cs.value == 0
        g_th = solve_q_root(a_v, q_v)
        cy_list = [int(cy[i]) for i in range(nc.value)]
        sl_1m_5m = math.log(call[4] / call[3]) / math.log(5.0)
        sl_100k_5m = math.log(call[4] / call[2]) / math.log(50.0)
        frac_5m = 100.0 * call[4] / 5000000.0
        reg = "SUBCRITICAL (full density)" if a_v < ac_vals[q_v] else "SUPERCRITICAL (fractal)"
        if a_v == 7:
            a7_across[q_v] = (g_th, frac_5m, sl_1m_5m, int(call[4]))
        assert abs(sl_1m_5m - g_th) < 0.015
        print(f"    - q={q_v} a={a_v:2d} ({reg}, theory={g_th:.5f}, dt={dt_q:.3f}s, cycs={cy_list}): 1e5->1e6->5e6: pi_all=({call[2]:,d}, {call[3]:,d}, {call[4]:,d}) ({frac_5m:.3f}%@5M) | slopes: 1M->5M={sl_1m_5m:.4f}, 1e5->5e6={sl_100k_5m:.4f} (pi_1@5M={c1[4]:,d})")

    # Literal (ax+1)/3^v contrast at X = 1,000,000 (showing unshifted 2 mod 3 traps v=0!)
    chk_1m = (ctypes.c_int64 * 4)(10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6)
    lit_out = []
    for a_v in (5, 7, 8):
        c1, call, cy = (ctypes.c_int64 * 4)(), (ctypes.c_int64 * 4)(), (ctypes.c_int64 * 32)()
        nc, cs = ctypes.c_int32(), ctypes.c_int64()
        lib.run_q_seq_census(a_v, 3, 2, 1000000, 1000, chk_1m, 4, c1, call, ctypes.byref(nc), cy, ctypes.byref(cs))
        lit_out.append((a_v, int(call[3]), [int(cy[i]) for i in range(nc.value)]))
    print(f"  * a=7 Phase-Transition Sweep Across q={{2,3,5}}: q=2 (7>4.000: g*=0.3735, 583/10^7) -> q=3 (7>5.196: g*={a7_across[3][0]:.5f}, emp_slope={a7_across[3][2]:.4f}, {a7_across[3][1]:.3f}%@5M) -> q=5 (7<7.477: FULL DENSITY g*={a7_across[5][0]:.1f}, emp_slope={a7_across[5][2]:.4f}, {a7_across[5][1]:.2f}%@5M!)")
    print(f"  * Literal Unshifted (ax+1)/3^v vs Balanced Contrast (X=1e6): " + ", ".join(f"a={av}: all={cnt:,d} cycs={cl}" for av, cnt, cl in lit_out) + " (x=2 mod 3 stalls at v=0 in unshifted 5x+1/7x+1!)")

    # Compact Lean-ready pure-int 5x+1 & 7x+1 certificates (0 floats!)
    c5_k4_83 = make_verify_ax_int_cert(5, 4, 4, 83, 250, 2000)
    c5_k4_333 = make_verify_ax_int_cert(5, 4, 4, 333, 1000, 10000)
    c5_k5_1_3 = make_verify_ax_int_cert(5, 4, 5, 1, 3, 2000)
    c5_k5_3_8 = make_verify_ax_int_cert(5, 4, 5, 3, 8, 5000)
    c7_k4_1_5 = make_verify_ax_int_cert(7, 3, 4, 1, 5, 1000)
    c7_k4_21 = make_verify_ax_int_cert(7, 3, 4, 21, 100, 2000)
    assert all(x[9] > 0 for x in (c5_k4_83, c5_k4_333, c5_k5_1_3, c5_k5_3_8, c7_k4_1_5, c7_k4_21))
    print("  * Lean-Ready Pure-Int 5x+1 & 7x+1 KL Certificates (0 floats, exact rational pow bounds + min_sl > 0):")
    for lbl, cr in [
        ("5x+1", c5_k4_83), ("5x+1", c5_k4_333),
        ("5x+1", c5_k5_1_3), ("5x+1", c5_k5_3_8),
        ("7x+1", c7_k4_1_5), ("7x+1", c7_k4_21),
    ]:
        print(f"    - {lbl} K={cr[0]} ({cr[1]:3,d} st) g={cr[2]}/{cr[3]}: wl={cr[4]}, w_main={cr[5]}, ws={cr[6]}, u in [{cr[7]}..{cr[8]}], min_sl={cr[9]:,d}, min_rat={cr[10]:.6f}, u_sha8={cr[11]}")
    print("    - Note: 5x+1 K=4 exact CW optimum is gamma_5(4)=0.3332367 (9.7e-5 below 1/3 -> certifies 333/1000 cleanly; 1/3 opens with 6.5% slack at K=5, 625 st)!")

    # =========================================================================
    # [HW2] ROUTE-C [1,160,003..1,280,001] (60k B=21/E=103 -> 3.84M CASES / 640k MOD)
    # =========================================================================
    print("\n[HW2] ROUTE-C [1,160,003..1,280,001] (60,000 B=21/E=103 MOD = 360,000 CASES -> 3,840,000 CASES / 640,000 MOD!)")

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
    assert [as_list[i] for i in s75_idxs] == [1217749]

    # Exact 150-digit Decimal verify on SCALE75 milestone a=1,217,749!
    a_s75 = 1217749
    lg_s75 = Decimal(a_s75).ln(); al_s75 = lg_s75 / ln2
    xv, ps, qs, cfs = al_s75, [int(al_s75)], [1], [int(al_s75)]
    xv = xv - ps[0]
    while qs[-1] <= ((1 << (40 + 3 * a_s75.bit_length())) - 1) * 10:
        xv = Decimal(1) / xv; aiv = int(xv); cfs.append(aiv)
        ps.append(aiv * ps[-1] + (ps[-2] if len(ps) >= 2 else 1))
        qs.append(aiv * qs[-1] + (qs[-2] if len(qs) >= 2 else 0))
        xv = xv - aiv
    assert cfs[-1] == 1179288 and qs[-2] * (int(lg_s75 * SCALE70) - 200) - ps[-2] * (int(ln2_100 * SCALE70) + 5) < 0
    assert qs[-2] * (int(lg_s75 * SCALE75) - 200) - ps[-2] * (int(ln2_100 * SCALE75) + 5) > 0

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

    chk_idxs = sorted(set(list(np.argsort(t_per_a)[-50:]) + list(range(0, N_rc, 400)) + [max_ai_idx, int(np.argmax(out_e)), int(np.argmax(out_ks)) // 3]))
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

    print(f"  * Route-C [1,160,003..1,280,001] (60,000 mod = 360,000 cases, dt={dt_rc:.3f}s -> [3..1,280,001] = 3,840,000 CASES / 640,000 MOD!): 0/360,000 non-{{1}} & 0/360,000 {{1}}!")
    print(f"    - 4-Stage SCALE75 closure (B=21 / E=103): {le60_all}/60,000 ({100.0*le60_all/N_rc:.2f}%) <= SCALE60, {only65:,d}/60,000 ({100.0*only65/N_rc:.2f}%) at SCALE65, {only70:,d}/60,000 ({100.0*only70/N_rc:.2f}%) at SCALE70, {only75}/60,000 FIRST SCALE75 MILESTONE (a=1,217,749), 0/60,000 > SCALE75!")
    s75_i = s75_idxs[0]
    print(f"    - FIRST >SCALE70 -> SCALE75 WITNESS (out of 640,000 mod / 3.84M cases): a=1,217,749 (n=66, q_66={qs[-2]:.3e}, a_67=1,179,288, |q_66*al-p_66|={float(abs(qs[-2]*al_s75-ps[-2])):.3e} -> S70+-200 FAILS, S75+-200 CLOSES K_sm={list(map(int, out_ks[s75_i]))}, e={out_e[s75_i]}, br={out_br[s75_i]})!")
    print(f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} primes + {N_rc-new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={c_mst.value}")

    # =========================================================================
    # [HW3] FIRST d=+132 WITNESS (S_896) & DR [1,101..1,149] (<= 250)
    # =========================================================================
    print("\n[HW3] FIRST d=+132 WITNESS (S_896) & DR [1,101..1,149] (<= 250)")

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
            assert sorted({r % 128 for r in S8 if ((r + 132) % M) in bm}) == [27, 91, 123]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w16 = (ctypes.c_uint64 * 16)()
    lib.beam_hunt_inc(1000, 1200, 132, 0.0, 91, 870, ctypes.byref(kc), ctypes.byref(oc), w16, ctypes.byref(dpc))
    r1_132 = sum(int(w16[i]) << (64 * i) for i in range(16))
    assert (kc.value, oc.value) == (896, 566) and min_o[896] == 566 and r1_132 < (1 << 896) and r1_132 % 128 == 91

    o132_0, v132_0, dc132_0, t132_0 = verify_pair_exact(r1_132, r1_132 + 132, 896)
    o132_a, v132_a, dc132_a, _ = verify_pair_exact((1 << 920) + r1_132, (1 << 920) + r1_132 + 132, 896)
    assert o132_0 == o132_a == 566 and dc132_0 == dc132_a == 132 * (3 ** 566)

    ladder33 = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228),
        (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330), (52, 348, 363), (56, 374, 387), (60, 400, 421), (64, 425, 443),
        (68, 450, 468), (72, 480, 497), (76, 500, 523), (80, 530, 550), (84, 550, 574), (88, 575, 600), (92, 600, 633), (96, 630, 659),
        (100, 650, 699), (104, 680, 731), (108, 700, 741), (112, 725, 761), (116, 760, 786), (120, 790, 820), (124, 815, 845), (128, 840, 871),
        (132, 870, 896),
    ]
    mx_d = sum(d for d, _, _ in ladder33) / 33; my_d = sum(k for _, _, k in ladder33) / 33
    slp_d = sum((d - mx_d) * (k - my_d) for d, _, k in ladder33) / sum((d - mx_d) ** 2 for d, _, _ in ladder33)
    int_d = my_d - slp_d * mx_d

    print("  * S_8 Lock-In for d=+132 (invariant K=8..16): ONLY 3/128 classes {27,91,123} mod 128!")
    print(f"  * First Explicit d=+132 Witness (u1024 Beam w=1200, 91 mod 128, K=870 delta={dpc.value:.5f}): r1={r1_132:,d} (<2^896, mod128=91), r2=r1+132!")
    print(f"    - Exact S_896 merge (o=566 == MIN_O[896], c1-c2=132*3^566) verified at off=0 (val={v132_0:,d}) & off=2^920 (val={v132_a:,d}), tails={t132_0}!")
    print(f"  * 4Z 33-Point Ladder K_min(d)/d (d=4..132): [(132, 896, {896/132:.4f})] | 33-pt OLS ~ {slp_d:.4f}*d + {int_d:.4f}!")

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
    for a_val in range(1101, 1150, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        if dr[lp][0] > dr_max_p[0]: dr_max_p = (dr[lp][0], f"{lp}(k={dr[lp][1]},K={dr[lp][2]})")
        if dr[lm][0] > dr_max_m[0]: dr_max_m = (dr[lm][0], f"{lm}(k={dr[lm][1]},K={dr[lm][2]})")
        print(f"  * DR ({a_val}x+-1 <=250): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; {lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY")
    print(f"  * DR [1,101..1,149] (<= 250) Summary: 50/50 signs EMPTY (closing [21..1,149] = 1,130 signs!), max+={dr_max_p}, max-={dr_max_m}")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT HW ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
