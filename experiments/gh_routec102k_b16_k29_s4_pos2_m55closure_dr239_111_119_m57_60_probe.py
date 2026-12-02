#!/usr/bin/env python3
"""
Report GH (§11.194):
  [GH1] Route-C [30,003..34,001] (2,000 Moduli = 12,000 Cases -> [3..34,001] = 102,000 CASES! Crossing 2^15 = 32,768!):
        Closes ALL B=15/E=85 ([3..32,767] = 98,298 cases, 48/1,383 > SCALE55, 0 > SCALE60) and steps into B=16/E=88
        ([32,769..34,001] = 3,702 cases, 579/617 = 93.84% > SCALE55 yet 0/617 > SCALE60, max_q = 1.017e+30 > 10^30!).
        ONLY {1} cycles at 32767+ & 32769- (m=1,2,3, s=15), 0 nontrivial cycles!
  [GH2] Global ZMod(2^29) Scan (536,870,912 Residues, |S_29| = 6,385,637, /tmp/ C Kernel):
        THREE HISTORIC UNLOCKS AT K_min = 29:
          (1) Unique singular s* = 4 witness unlocks: r = 15,586,239 (31m32), d = -16, p = 15,586,223 (15m32), tau = 8;
          (2) 3-way triple {r-47, r-16, r} pushes max_d = 47 & max(c_{r-d}/3^o) = 48.9670 at the same r = 15,586,239;
          (3) FIRST-EVER +d > 0 COALESCENCE IN HISTORY (broken +d=0 symmetry of K=1..28!):
              4 exact d = +2 pairs (p = r+2, o = 19, tau_p = 2, (r%32, p%32) = (7, 9)) unlock at K = 29!
  [GH3] Unbounded m = 55 [21..31] ([5..31] Closure), m = 56 [5..21], & Exact Finite-Orbit DR
        [231..239](<=250), [201..209](<=500), [111..119](<=800) (30/30 EMPTY, C helpers in /tmp only).
  [GH4] Complete m = 57, 58, 59, 60 [3..1,001] (Closing 1 <= m <= 60 Across ALL [3..1,001]!).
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

print("=" * 112)
print("REPORT GH: ROUTE-C 102K (CROSSING 2^15 B=16), K=29 s*=4 & FIRST +d=+2 UNLOCKS, m=55 CLOSURE/m=56, DR, & m=57..60")
print("=" * 112)


# =============================================================================
# [GH1] ROUTE-C [30,003..34,001] -> 102,000 TOTAL CASES!
# =============================================================================
print("\n[GH1] ROUTE-C [30,003..34,001] (B=15 -> 16 / E=85 -> 88, 2,000 MODULI = 12,000 CASES -> [3..34,001] = 102,000 CASES!)")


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


def run_route_c_scale(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE, L2_S, U2_S, pad_a):
    La = int(loga_d * SCALE) - pad_a
    Ua = int(loga_d * SCALE) + pad_a
    cands_gap = []
    for n in range(1, len(p_cf) - 1):
        pL, qL, pR, qR = (p_cf[n - 1], q_cf[n - 1], p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], p_cf[n - 1], q_cf[n - 1])
        gL = qL * La - pL * U2_S
        gR = pR * L2_S - qR * Ua
        if gL > 0 and gR > 0:
            cands_gap.append((qL + qR - 1, pL, qL, pR, qR, gL, gR, (qL * SCALE) / gL, (qR * SCALE) / gR))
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
                    cands_gap.append((qL + qR - 1, pL, qL, pR, qR, gL, gR, (qL * SCALE) / gL, (qR * SCALE) / gR))
        if q_cf[n] > 10 * k0:
            break
    ks_by_m = {}
    loc_e = loc_br = loc_qm = 0
    c4 = 4.0 / log2_f
    for m in (1, 2, 3):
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
            return False, ks_by_m, loc_e, loc_br, loc_qm
        ks = best_st - 1
        ks_by_m[m] = ks
        cur = ks + 1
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


MAX_A = 34002
spf = list(range(MAX_A))
for i in range(2, int(MAX_A ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, MAX_A, i):
            if spf[j] == j:
                spf[j] = i

over_s55_b15, over_s60_b15 = [], []
over_s55_b16, over_s60_b16 = [], []
ones, non1, top_q = [], [], []
new_p = comp_max_pf = max_Ksm = max_br = max_e = max_st = 0
max_T = (0, "")
max_ai = (0, 0)

for a in range(30003, 34002, 2):
    Ba = a.bit_length()
    Ea = 40 + 3 * Ba
    k0 = (1 << Ea) - 1
    assert (Ba == 15 and Ea == 85) if a <= 32767 else (Ba == 16 and Ea == 88)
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
    ok55, ks_by_m, le, lbr, lqm = run_route_c_scale(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE55, L2_55, U2_55, 200)
    if not ok55:
        (over_s55_b15 if Ba == 15 else over_s55_b16).append(a)
        ok60, ks_by_m, le, lbr, lqm = run_route_c_scale(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE60, L2_60, U2_60, 200)
        if not ok60:
            (over_s60_b15 if Ba == 15 else over_s60_b16).append(a)
    max_e = max(max_e, le)
    max_br = max(max_br, lbr)
    max_Ksm = max(max_Ksm, max(ks_by_m.values()))
    if lqm > 10 ** 28:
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
                cur, dl, st, ok = x0, m, 0, False
                while st < 200:
                    st += 1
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
                max_st = max(max_st, st)

top_q.sort(reverse=True)
assert len(over_s55_b15) == 48 and over_s60_b15 == []
assert len(over_s55_b16) == 579 and over_s60_b16 == []
assert ones == [(32767, 1, 1), (32767, 1, 2), (32767, 1, 3), (32769, -1, 1), (32769, -1, 2), (32769, -1, 3)]
assert non1 == []
print("  * Route-C [30,003..34,001] (2,000 mod = 12,000 cases -> [3..34,001] = 102,000 CASES!): 0/11,994 non-{1} cycles (EMPTY!), 6 {1} hits at (32767+, 32769-, m=1..3)")
print("    - B=15/E=85 COMPLETE [30,003..32,767] ([3..32,767] = 98,298 cases): 1,335/1,383 <= SCALE55; 48/1,383 > SCALE55 closed 0 > SCALE60")
print("    - B=16/E=88 OPENED [32,769..34,001] (617 mod = 3,702 cases): 38/617 <= SCALE55; 579/617 (93.84%) > SCALE55 ALL closed 0/617 > SCALE60!")
print(
    f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]} (>10^30!), {new_p} new primes + {2000-new_p} comp (max_pf={comp_max_pf}); "
    f"max K_sm={max_Ksm}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
)
print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:6]]}")


# =============================================================================
# SHARED /tmp C KERNEL FOR [GH2] GLOBAL K=29 & [GH3] DR SWEEPS
# =============================================================================
C_GH_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

typedef struct { uint64_t cur; uint32_t r; int32_t o; int32_t next; } SkCompact;
static inline uint64_t mix64(uint64_t cur, int32_t o) {
    uint64_t x = cur ^ ((uint64_t)o * 0x9e3779b97f4a7c15ULL);
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

typedef struct {
    int32_t K, K1, K2, min_o;
    uint32_t p_lo, p_hi, mask1, mask2, hmask;
    uint64_t bmask, off;
    const SkCompact *sk; const int32_t *head; const uint64_t *bloom; const uint64_t *p3_tab;
    const uint8_t *o_tab1, *o_tab2; const uint32_t *rem_tab1, *rem_tab2;
    int32_t nh, neg_hits, eq_err, max_d, max_sstar;
    uint32_t min_r_s[8]; int32_t min_d_s[8], min_tp_s[8];
    double min_cr_s[8], min_cp_s[8], max_cp_all;
    uint32_t max_cp_r, max_cp_d; int32_t max_cp_tp;
    uint64_t s_cnt[8], d_cnt[128];
    int32_t npos;
    uint32_t pos_r[16], pos_p[16]; int32_t pos_tp[16], pos_o[16];
    double pos_cr[16], pos_cp[16];
} ThreadArg;

static void *worker(void *arg) {
    ThreadArg *t = (ThreadArg *)arg;
    int32_t K = t->K, K1 = t->K1, K2 = t->K2, min_o = t->min_o;
    uint32_t mask1 = t->mask1, mask2 = t->mask2, hmask = t->hmask;
    uint64_t bmask = t->bmask, off = t->off;
    const SkCompact *sk = t->sk; const int32_t *head = t->head; const uint64_t *bloom = t->bloom;
    const uint64_t *p3_tab = t->p3_tab; const uint8_t *o_tab1 = t->o_tab1, *o_tab2 = t->o_tab2;
    const uint32_t *rem_tab1 = t->rem_tab1, *rem_tab2 = t->rem_tab2;
    for (uint32_t p = t->p_lo; p < t->p_hi; p++) {
        uint64_t n0 = off + p;
        uint32_t r1 = (uint32_t)(n0 & mask1); int32_t o1 = o_tab1[r1];
        uint64_t x1 = (n0 >> K1) * p3_tab[o1] + rem_tab1[r1];
        uint32_t r2 = (uint32_t)(x1 & mask2); int32_t o = o1 + o_tab2[r2];
        if (o < min_o) continue;
        uint64_t cur = (x1 >> K2) * p3_tab[o_tab2[r2]] + rem_tab2[r2];
        uint64_t mh = mix64(cur, o), bh = mh & bmask;
        if (!((bloom[bh >> 6] >> (bh & 63)) & 1ULL)) continue;
        uint32_t h = (uint32_t)(mh & hmask);
        int has_match = 0;
        for (int32_t idx = head[h]; idx != -1; idx = sk[idx].next) {
            if (sk[idx].cur == cur && sk[idx].o == o && sk[idx].r != p) { has_match = 1; break; }
        }
        if (!has_match) continue;
        uint64_t c_p = 0, p3_p = 1ULL, cur2 = n0; int32_t tp = K + 1;
        double p3f = 1.0, cop_p = 0.0;
        for (int32_t s = 0; s < K; s++) {
            if (cur2 & 1ULL) {
                p3_p *= 3ULL; c_p = c_p * 3ULL + (1ULL << s); p3f *= 3.0;
                cop_p += (double)(1ULL << s) / p3f; cur2 = (3ULL * cur2 + 1ULL) >> 1;
            } else cur2 >>= 1;
            if (cur2 < n0 && tp > K) tp = s + 1;
        }
        for (int32_t idx = head[h]; idx != -1; idx = sk[idx].next) {
            if (sk[idx].cur == cur && sk[idx].o == o && sk[idx].r != p) {
                uint32_t r = sk[idx].r;
                uint64_t rn0 = off + r, rc = rn0, c_r = 0, p3_r = 1ULL;
                double p3rf = 1.0, cop_r = 0.0;
                for (int32_t s = 0; s < K; s++) {
                    if (rc & 1ULL) {
                        p3_r *= 3ULL; c_r = c_r * 3ULL + (1ULL << s); p3rf *= 3.0;
                        cop_r += (double)(1ULL << s) / p3rf; rc = (3ULL * rc + 1ULL) >> 1;
                    } else rc >>= 1;
                }
                if (r > p) {
                    uint64_t d = (uint64_t)(r - p);
                    if (p3_r != p3_p || (unsigned __int128)c_p != (unsigned __int128)c_r + (unsigned __int128)d * p3_p) t->eq_err++;
                    int32_t ss = __builtin_ctz((uint32_t)d);
                    t->nh++;
                    if ((int32_t)d > t->max_d) t->max_d = (int32_t)d;
                    if (ss > t->max_sstar) t->max_sstar = ss;
                    if (ss < 8) {
                        t->s_cnt[ss]++;
                        if (r < t->min_r_s[ss]) {
                            t->min_r_s[ss] = r; t->min_d_s[ss] = (int32_t)d; t->min_tp_s[ss] = tp;
                            t->min_cr_s[ss] = cop_r; t->min_cp_s[ss] = cop_p;
                        }
                    }
                    if (d < 128) t->d_cnt[d]++;
                    if (cop_p > t->max_cp_all) {
                        t->max_cp_all = cop_p; t->max_cp_r = r; t->max_cp_d = (uint32_t)d; t->max_cp_tp = tp;
                    }
                } else {
                    uint64_t d = (uint64_t)(p - r);
                    if (p3_r != p3_p || (unsigned __int128)c_r != (unsigned __int128)c_p + (unsigned __int128)d * p3_p) t->eq_err++;
                    if (t->npos < 16) {
                        int k = t->npos++;
                        t->pos_r[k] = r; t->pos_p[k] = p; t->pos_tp[k] = tp; t->pos_o[k] = o;
                        t->pos_cr[k] = cop_r; t->pos_cp[k] = cop_p;
                    }
                    t->neg_hits++;
                }
            }
        }
    }
    return NULL;
}

int global_sk_sum(
    int32_t K, int32_t nthreads, uint64_t off,
    int32_t *out_sk_cnt, int32_t *out_min_o, double *out_max_cop,
    int32_t *out_nh, int32_t *out_neg, int32_t *out_bad_pref, int32_t *out_eq_err,
    int32_t *out_max_d, int32_t *out_max_ss,
    double *out_max_cp, uint32_t *out_max_cp_r, uint32_t *out_max_cp_d, int32_t *out_max_cp_tp,
    uint64_t *out_s_cnt, uint64_t *out_d_cnt,
    uint32_t *out_min_r_s, int32_t *out_min_d_s, int32_t *out_min_tp_s, double *out_min_cr_s, double *out_min_cp_s,
    uint32_t *out_pos_r, uint32_t *out_pos_p, int32_t *out_pos_tp, int32_t *out_pos_o, double *out_pos_cr, double *out_pos_cp
) {
    uint32_t M = 1u << K;
    int32_t K0 = (K >= 18) ? 18 : K; uint32_t M0 = 1u << K0;
    uint32_t *s0 = malloc(16384 * 4); int32_t n0_cnt = 0;
    for (uint32_t r = 0; r < M0; r++) {
        uint64_t n0 = off + r, cur = n0; int dr = 0;
        for (int s = 0; s < K0; s++) { cur = (cur&1ULL)?((3ULL*cur+1ULL)>>1):(cur>>1); if(cur<n0){dr=1;break;} }
        if (!dr) s0[n0_cnt++] = r;
    }
    uint32_t hbits = (K >= 29) ? 24u : ((K >= 27) ? 23u : 21u);
    uint32_t hmask = (1u << hbits) - 1u;
    size_t sk_cap = (K >= 29) ? 7200000 : 4000000;
    SkCompact *sk = malloc(sk_cap * sizeof(SkCompact));
    int32_t *head = malloc((size_t)(hmask + 1u) * 4);
    memset(head, -1, (size_t)(hmask + 1u) * 4);
    uint32_t bbits = (K >= 29) ? 28u : ((K >= 27) ? 27u : 26u);
    uint64_t *bloom = calloc(1u << (bbits - 6u), 8), bmask = (1ULL << bbits) - 1ULL;
    int32_t n_sk = 0, min_o = K + 1, bad_prefix = 0; double max_cop = 0.0;
    uint32_t nq = 1u << (K - K0);
    for (uint32_t q = 0; q < nq; q++) {
        uint32_t base = q << K0;
        for (int32_t ii = 0; ii < n0_cnt; ii++) {
            uint32_t r = base | s0[ii]; uint64_t n0 = off + r, cur = n0, p3 = 1ULL;
            int32_t o = 0, dr = 0, bad_p = 0; double p3f = 1.0, cop = 0.0;
            for (int s = 0; s < K; s++) {
                if (cur & 1ULL) { o++; p3*=3ULL; if(p3<=(1ULL<<(s+1))) bad_p=1; p3f*=3.0; cop+=(double)(1ULL<<s)/p3f; cur=(3ULL*cur+1ULL)>>1; }
                else cur >>= 1;
                if (cur < n0) { dr = 1; break; }
            }
            if (!dr) {
                if (bad_p) bad_prefix++;
                if (o < min_o) min_o = o;
                if (cop > max_cop) max_cop = cop;
                uint64_t mh = mix64(cur, o); uint32_t h = (uint32_t)(mh & hmask); uint64_t bh = mh & bmask;
                bloom[bh >> 6] |= (1ULL << (bh & 63));
                sk[n_sk] = (SkCompact){cur, r, o, head[h]}; head[h] = n_sk++;
            }
        }
    }
    int32_t K1 = K / 2, K2 = K - K1; uint32_t M1 = 1u << K1, M2 = 1u << K2;
    uint64_t p3_tab[32]; p3_tab[0] = 1ULL; for (int i = 1; i < 32; i++) p3_tab[i] = p3_tab[i - 1] * 3ULL;
    uint8_t *o_tab1 = malloc(M1), *o_tab2 = malloc(M2);
    uint32_t *rem_tab1 = malloc(M1 * 4), *rem_tab2 = malloc(M2 * 4);
    for (uint32_t x0 = 0; x0 < M1; x0++) { uint64_t x = x0; int o = 0; for(int s=0;s<K1;s++){if(x&1){o++;x=(3*x+1)>>1;}else x>>=1;} o_tab1[x0]=o; rem_tab1[x0]=x; }
    for (uint32_t x0 = 0; x0 < M2; x0++) { uint64_t x = x0; int o = 0; for(int s=0;s<K2;s++){if(x&1){o++;x=(3*x+1)>>1;}else x>>=1;} o_tab2[x0]=o; rem_tab2[x0]=x; }
    ThreadArg args[16]; pthread_t th[16]; uint32_t chunk = (M + nthreads - 1) / nthreads;
    for (int t = 0; t < nthreads; t++) {
        memset(&args[t], 0, sizeof(ThreadArg));
        args[t].K=K; args[t].K1=K1; args[t].K2=K2; args[t].min_o=min_o;
        args[t].p_lo=(uint32_t)t*chunk; args[t].p_hi=args[t].p_lo+chunk; if(args[t].p_hi>M) args[t].p_hi=M;
        args[t].mask1=M1-1u; args[t].mask2=M2-1u; args[t].hmask=hmask; args[t].bmask=bmask; args[t].off=off;
        args[t].sk=sk; args[t].head=head; args[t].bloom=bloom; args[t].p3_tab=p3_tab;
        args[t].o_tab1=o_tab1; args[t].o_tab2=o_tab2; args[t].rem_tab1=rem_tab1; args[t].rem_tab2=rem_tab2;
        for (int s = 0; s < 8; s++) args[t].min_r_s[s] = 0xFFFFFFFFu;
        pthread_create(&th[t], NULL, worker, &args[t]);
    }
    int32_t tot_nh=0, neg_h=0, eq_e=0, max_d=0, max_ss=0, max_cp_tp=0, npos=0;
    double max_cp=0.0; uint32_t max_cp_r=0, max_cp_d=0;
    memset(out_s_cnt, 0, 8 * 8); memset(out_d_cnt, 0, 128 * 8);
    for (int s = 0; s < 8; s++) out_min_r_s[s] = 0xFFFFFFFFu;
    for (int t = 0; t < nthreads; t++) {
        pthread_join(th[t], NULL);
        tot_nh+=args[t].nh; neg_h+=args[t].neg_hits; eq_e+=args[t].eq_err;
        if(args[t].max_d>max_d) max_d=args[t].max_d;
        if(args[t].max_sstar>max_ss) max_ss=args[t].max_sstar;
        if(args[t].max_cp_all>max_cp){max_cp=args[t].max_cp_all;max_cp_r=args[t].max_cp_r;max_cp_d=args[t].max_cp_d;max_cp_tp=args[t].max_cp_tp;}
        for(int s=0;s<8;s++){
            out_s_cnt[s]+=args[t].s_cnt[s];
            if(args[t].min_r_s[s]<out_min_r_s[s]){
                out_min_r_s[s]=args[t].min_r_s[s];out_min_d_s[s]=args[t].min_d_s[s];
                out_min_tp_s[s]=args[t].min_tp_s[s];out_min_cr_s[s]=args[t].min_cr_s[s];out_min_cp_s[s]=args[t].min_cp_s[s];
            }
        }
        for(int d=0;d<128;d++) out_d_cnt[d]+=args[t].d_cnt[d];
        for(int k=0;k<args[t].npos;k++){
            if(npos<16){
                out_pos_r[npos]=args[t].pos_r[k]; out_pos_p[npos]=args[t].pos_p[k];
                out_pos_tp[npos]=args[t].pos_tp[k]; out_pos_o[npos]=args[t].pos_o[k];
                out_pos_cr[npos]=args[t].pos_cr[k]; out_pos_cp[npos]=args[t].pos_cp[k];
                npos++;
            }
        }
    }
    *out_sk_cnt=n_sk; *out_min_o=min_o; *out_max_cop=max_cop; *out_nh=tot_nh;
    *out_neg=neg_h; *out_bad_pref=bad_prefix; *out_eq_err=eq_e; *out_max_d=max_d; *out_max_ss=max_ss;
    *out_max_cp=max_cp; *out_max_cp_r=max_cp_r; *out_max_cp_d=max_cp_d; *out_max_cp_tp=max_cp_tp;
    free(o_tab1); free(rem_tab1); free(o_tab2); free(rem_tab2); free(s0); free(sk); free(head); free(bloom);
    return npos;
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


with tempfile.TemporaryDirectory() as td:
    cp = os.path.join(td, "gh.c")
    sp = os.path.join(td, "gh.so")
    with open(cp, "w") as f:
        f.write(C_GH_SRC)
    subprocess.run(["clang", "-O3", "-march=native", "-shared", "-fPIC", "-lpthread", "-o", sp, cp], check=True)
    lib = ctypes.CDLL(sp)
    lib.global_sk_sum.argtypes = [ctypes.c_int32, ctypes.c_int32, ctypes.c_uint64] + [ctypes.c_void_p] * 26
    lib.global_sk_sum.restype = ctypes.c_int32
    lib.dr_scan_c.argtypes = [
        ctypes.c_uint64, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_int32, ctypes.c_int32,
    ] + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [GH2] GLOBAL ZMod(2^29): s*=4 (d=16), d=47, AND FIRST +d=+2 IN HISTORY!
    # =========================================================================
    print("\n[GH2] GLOBAL ZMod(2^29) SCAN (536,870,912 RESIDUES): s*=4 UNLOCK, d=47 TRIPLE, & FIRST +d=+2 COALESCENCES!")
    s_cnt = np.empty(8, dtype=np.uint64)
    d_cnt = np.empty(128, dtype=np.uint64)
    min_r_s = np.empty(8, dtype=np.uint32)
    min_d_s = np.empty(8, dtype=np.int32)
    min_tp_s = np.empty(8, dtype=np.int32)
    min_cr_s = np.empty(8, dtype=np.float64)
    min_cp_s = np.empty(8, dtype=np.float64)
    pos_r = np.empty(16, dtype=np.uint32)
    pos_p = np.empty(16, dtype=np.uint32)
    pos_tp = np.empty(16, dtype=np.int32)
    pos_o = np.empty(16, dtype=np.int32)
    pos_cr = np.empty(16, dtype=np.float64)
    pos_cp = np.empty(16, dtype=np.float64)
    sk_cnt, min_o, nh, neg_h, bad_p, eq_e, max_d, max_ss, max_cp_tp = [ctypes.c_int32() for _ in range(9)]
    max_cop, max_cp = ctypes.c_double(), ctypes.c_double()
    max_cp_r, max_cp_d = ctypes.c_uint32(), ctypes.c_uint32()

    npos = lib.global_sk_sum(
        29, 14, 1 << 32,
        ctypes.byref(sk_cnt), ctypes.byref(min_o), ctypes.byref(max_cop),
        ctypes.byref(nh), ctypes.byref(neg_h), ctypes.byref(bad_p), ctypes.byref(eq_e),
        ctypes.byref(max_d), ctypes.byref(max_ss),
        ctypes.byref(max_cp), ctypes.byref(max_cp_r), ctypes.byref(max_cp_d), ctypes.byref(max_cp_tp),
        s_cnt.ctypes.data, d_cnt.ctypes.data,
        min_r_s.ctypes.data, min_d_s.ctypes.data, min_tp_s.ctypes.data, min_cr_s.ctypes.data, min_cp_s.ctypes.data,
        pos_r.ctypes.data, pos_p.ctypes.data, pos_tp.ctypes.data, pos_o.ctypes.data, pos_cr.ctypes.data, pos_cp.ctypes.data,
    )
    assert bad_p.value == 0 and eq_e.value == 0
    assert sk_cnt.value == 6385637 and min_o.value == 19 and nh.value == 1223526 and neg_h.value == 4 and npos == 4
    assert max_d.value == 47 and max_ss.value == 4
    ss29 = {s: int(s_cnt[s]) for s in range(8) if s_cnt[s] > 0}
    d29 = {d: int(d_cnt[d]) for d in range(1, 128) if d_cnt[d] > 0}
    assert ss29 == {0: 1180369, 1: 33823, 2: 8632, 3: 701, 4: 1}
    assert int(min_r_s[4]) == 15586239 and int(min_d_s[4]) == 16 and int(min_tp_s[4]) == 8

    pos_list = sorted((int(pos_r[i]), int(pos_p[i]), int(pos_p[i] - pos_r[i]), int(pos_o[i]), int(pos_tp[i]), float(pos_cr[i]), float(pos_cp[i])) for i in range(npos))
    assert [x[2] for x in pos_list] == [2, 2, 2, 2]
    assert all(x[3] == 19 and x[4] == 2 and (x[0] % 32, x[1] % 32) == (7, 9) for x in pos_list)

    print(
        f"  * K=29 (min_o=19, E=10): |S_29|={sk_cnt.value:,d}, -d_pairs={nh.value:,d}, +d_pairs={neg_h.value} (FIRST +d UNLOCK!), "
        f"bad_prefix={bad_p.value}, eq_err={eq_e.value}"
    )
    print(f"    - s*={ss29}, max_d={max_d.value}, max(c_r/3^o|S_29)={max_cop.value:.4f}, max(c_{{r-d}}/3^o)={max_cp.value:.4f} (at r={max_cp_r.value:,d}, d={max_cp_d.value}, tau={max_cp_tp.value})")
    print(f"    - UNIQUE s*=4 witness: r={int(min_r_s[4]):,d} (31m32), d=-16, p={int(min_r_s[4]-16):,d} (15m32), tau={int(min_tp_s[4])}, c_r/3^o={min_cr_s[4]:.4f}, c_p/3^o={min_cp_s[4]:.4f} (forms 3-way triple {{r-47, r-16, r}}!)")
    print(f"    - d_dist={d29}")
    print(f"    - ALL 4 FIRST-EVER +d=+2 WITNESSES (r, p=r+2, o, tau_p, cr/3^o, cp/3^o): {[(r, p, d, o, tp, round(cr, 4), round(cp, 4)) for r, p, d, o, tp, cr, cp in pos_list]}")

    # =========================================================================
    # [GH3] m = 55 [21..31] CLOSURE, m = 56 [5..21], & DR [231..239], [201..209], [111..119]
    # =========================================================================
    print("\n[GH3] UNBOUNDED m = 55 [21..31] CLOSURE, m = 56 [5..21], & EXACT DR [231..239](<=250), [201..209](<=500), [111..119](<=800)")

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

    mb55, bg55, p55, s55, f55 = unbounded_m_sweep(range(21, 32, 2), 55)
    mb56, bg56, p56, s56, f56 = unbounded_m_sweep(range(5, 22, 2), 56)
    assert p55 == [] and s55 == [] and f55 == [] and p56 == [] and s56 == [] and f56 == []
    print(f"  * m=55 [21..31] (6 moduli -> [5..31] closure!): max_B_min={mb55}, B>1={bg55}, 0 primitive 55-cycles (sub=[], 0 {{1}})")
    print(f"  * m=56 [5..21]  (9 moduli = 18 signs):       max_B_min={mb56}, B>1={bg56}, 0 primitive 56-cycles (sub=[], 0 {{1}})")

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
        ((231, 233, 235, 237, 239), 250, 12, 4, 12),
        ((201, 203, 205, 207, 209), 500, 13, 4, 15),
        ((111, 113, 115, 117, 119), 800, 14, 5, 15),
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
# [GH4] COMPLETE m = 57, 58, 59, 60 [3..1,001] (CLOSING 1 <= m <= 60 ON [3..1,001]!)
# =============================================================================
print("\n[GH4] COMPLETE m = 57, 58, 59, 60 [3..1,001] (1,000 SIGNS EACH -> CLOSING 1 <= m <= 60 ON [3..1,001]!)")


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


mb57, bg57, p57, s57, f57, x57 = census_m(57, 1001)
mb58, bg58, p58, s58, f58, x58 = census_m(58, 1001)
mb59, bg59, p59, s59, f59, x59 = census_m(59, 1001)
mb60, bg60, p60, s60, f60, x60 = census_m(60, 1001)

assert p57 == [] and s57 == [("5x+1", 133, 3, (13, 33, 83)), ("5x+1", 133, 3, (17, 43, 27))] and f57 == 6 and x57 == []
assert p58 == [] and s58 == [("181x+1", 435, 2, (27, 611)), ("181x+1", 435, 2, (35, 99))] and f58 == 6 and x58 == [("5x+1", 145, 2)]
assert p59 == [] and s59 == [] and f59 == 6 and x59 == []
assert p60 == [] and len(s60) == 4 and f60 == 6 and x60 == [("5x+1", 150, 2)]

print(f"  * m=57 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb57}, B>1={bg57}/1,000, 0 prim 57-cycles (sub=2: 2x 5x+1 3-cyc, fixed1_k0={f57}, x0=1=[])")
print(f"  * m=58 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb58}, B>1={bg58}/1,000, 0 prim 58-cycles (sub=2: 2x 181x+1 2-cyc, fixed1_k0={f58}, x0=1=('5x+1',145,2))")
print(f"  * m=59 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb59}, B>1={bg59}/1,000, 0 prim 59-cycles (sub=[], fixed1_k0={f59}, x0=1=[])")
print(f"  * m=60 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb60}, B>1={bg60}/1,000, 0 prim 60-cycles (sub=4: 2x 5x+1 3-cyc + 2x 181x+1 2-cyc, fixed1_k0={f60}, x0=1=('5x+1',150,2))")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT GH ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
