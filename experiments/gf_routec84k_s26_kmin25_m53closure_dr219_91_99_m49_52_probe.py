#!/usr/bin/env python3
"""
Report GF (§11.192):
  [GF1] Route-C [26,003..28,001] (B=15/E=85, 1,000 Moduli = 6,000 Cases -> [3..28,001] = 84,000 CASES!):
        0/6,000 nontrivial cycles (0 {1}), 46/1,000 > SCALE55 closed 0/1,000 > SCALE60.
  [GF2] Global ZMod(2^K) Scan K = 22..26: Pinpointing Exact K_min = 25 Threshold Where s* = 3 & d in [8..15] Unlock!
        Fast S_18-sieved + macro-LUT + 8MB-Bloom C kernel (< 1.1s total for K=22..26 globally):
        K=22,23,24 all stay at s*<=2 (max_d=7), while K_min = 25 unlocks s*=3 (d=8, 33 pairs; 65 at K=26) & d<=15,
        |S_25| = 2*|S_24| = 573,162 (3^16 > 2^25), and linear O(K) max(c_r/3^o | S_K) continues cleanly through K=26.
  [GF3] Unbounded m = 53 [21..31] ([5..31] Closure), m = 54 [5..21], & Exact Finite-Orbit DR
        [211..219](<=250), [181..189](<=500, capturing 181x+1 k=2 cycles (27,611) & (35,99)!), [91..99](<=800).
  [GF4] Complete m = 49, 50, 51, 52 [3..1,001] (Closing 1 <= m <= 52 Across ALL [3..1,001]!).
"""

from collections import Counter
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

print("=" * 110)
print("REPORT GF: ROUTE-C 84K, GLOBAL K=22..26 (K_min=25 UNLOCK!), m=53 CLOSURE/m=54, DR 211/181/91..99, & m=49..52")
print("=" * 110)


# =============================================================================
# [GF1] ROUTE-C [26,003..28,001] -> 84,000 TOTAL CASES!
# =============================================================================
print("\n[GF1] ROUTE-C [26,003..28,001] (B=15/E=85, 1,000 MODULI = 6,000 CASES -> [3..28,001] = 84,000 CASES!)")


def cf_conv_fast(alpha, q_stop, lim=90):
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


MAX_A = 28002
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

for a in range(26003, 28002, 2):
    Ba = a.bit_length()
    Ea = 40 + 3 * Ba
    k0 = (1 << Ea) - 1
    assert Ba == 15 and Ea == 85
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
        over_s55.append(a)
        ok60, ks_by_m, le, lbr, lqm = run_route_c_scale(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE60, L2_60, U2_60, 200)
        if not ok60:
            over_s60.append(a)
    max_e = max(max_e, le)
    max_br = max(max_br, lbr)
    max_Ksm = max(max_Ksm, max(ks_by_m.values()))
    if lqm > 10 ** 27:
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
assert len(over_s55) == 46 and over_s60 == [] and ones == [] and non1 == []
print("  * Route-C [26,003..28,001] (B=15/E=85, 1,000 mod = 6,000 cases -> [3..28,001] = 84,000 CASES!): 0/6,000 cycles (EMPTY!), 0 {1} hits")
print("    - E=85 SCALE60 closure: 954/1,000 <= SCALE55; 46/1,000 > SCALE55 closed 0/1,000 > SCALE60")
print(
    f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {1000-new_p} comp (max_pf={comp_max_pf}); "
    f"max K_sm={max_Ksm}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
)
print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:6]]}")


# =============================================================================
# SHARED /tmp C KERNEL FOR [GF2] GLOBAL K=22..26 & [GF3] DR SWEEPS
# =============================================================================
C_GF_SRC = r"""
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint64_t cur;
    uint64_t c_val;
    uint64_t p3;
    uint32_t r;
    int32_t o;
    int32_t next;
    double cop;
    uint8_t br;
} SkRec;

static inline uint64_t mix64(uint64_t cur, int32_t o) {
    uint64_t x = cur ^ ((uint64_t)o * 0x9e3779b97f4a7c15ULL);
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

int global_sk_fast(
    int32_t K,
    int32_t *out_d, int32_t *out_sstar, int32_t *out_tp, uint32_t *out_r,
    double *out_cop_r, double *out_cop_p, uint8_t *out_br, uint8_t *out_bp, int32_t max_out,
    int32_t *out_sk_cnt, double *out_max_cop, int32_t *out_min_o,
    int32_t *out_neg_hits, int32_t *out_bad_prefix, int32_t *out_eq_err
) {
    uint32_t M = 1u << K;
    uint64_t off = 1ULL << 29;
    int32_t K0 = (K >= 18) ? 18 : K;
    uint32_t M0 = 1u << K0;
    uint32_t *s0 = (uint32_t *)malloc((size_t)16384 * sizeof(uint32_t));
    int32_t n0_cnt = 0;
    for (uint32_t r = 0; r < M0; r++) {
        uint64_t n0 = off + r, cur = n0;
        int dropped = 0;
        for (int32_t s = 0; s < K0; s++) {
            cur = (cur & 1ULL) ? ((3ULL * cur + 1ULL) >> 1) : (cur >> 1);
            if (cur < n0) { dropped = 1; break; }
        }
        if (!dropped) s0[n0_cnt++] = r;
    }

    uint32_t hmask = (1u << 21) - 1u;
    SkRec *sk = (SkRec *)malloc((size_t)1200000 * sizeof(SkRec));
    int32_t *head = (int32_t *)malloc((size_t)(hmask + 1u) * sizeof(int32_t));
    memset(head, -1, (size_t)(hmask + 1u) * sizeof(int32_t));
    uint32_t bwords = 1u << 20;
    uint64_t *bloom = (uint64_t *)calloc(bwords, sizeof(uint64_t));
    uint64_t bmask = (1ULL << 26) - 1ULL;

    int32_t n_sk = 0, min_o = K + 1, bad_prefix = 0;
    double max_cop = 0.0;
    uint32_t nq = 1u << (K - K0);
    for (uint32_t q = 0; q < nq; q++) {
        uint32_t base = q << K0;
        for (int32_t ii = 0; ii < n0_cnt; ii++) {
            uint32_t r = base | s0[ii];
            uint64_t n0 = off + r, cur = n0, c_val = 0, p3 = 1ULL;
            int32_t o = 0, dropped = 0, bad_p = 0;
            double p3f = 1.0, cop = 0.0;
            uint8_t bs = 0;
            for (int32_t s = 0; s < K; s++) {
                uint8_t bit = (uint8_t)(cur & 1ULL);
                if (s < 8) bs |= (bit << s);
                if (bit) {
                    o++; p3 *= 3ULL; c_val = c_val * 3ULL + (1ULL << s);
                    if (p3 <= (1ULL << (s + 1))) bad_p = 1;
                    p3f *= 3.0; cop += (double)(1ULL << s) / p3f;
                    cur = (3ULL * cur + 1ULL) >> 1;
                } else {
                    cur >>= 1;
                }
                if (cur < n0) { dropped = 1; break; }
            }
            if (!dropped) {
                if (bad_p) bad_prefix++;
                if (o < min_o) min_o = o;
                if (cop > max_cop) max_cop = cop;
                uint64_t mh = mix64(cur, o);
                uint32_t h = (uint32_t)(mh & hmask);
                uint64_t bh = mh & bmask;
                bloom[bh >> 6] |= (1ULL << (bh & 63));
                sk[n_sk].cur = cur; sk[n_sk].c_val = c_val; sk[n_sk].p3 = p3;
                sk[n_sk].r = r; sk[n_sk].o = o; sk[n_sk].cop = cop;
                sk[n_sk].br = bs; sk[n_sk].next = head[h];
                head[h] = n_sk++;
            }
        }
    }
    *out_sk_cnt = n_sk;
    *out_max_cop = max_cop;
    *out_min_o = min_o;
    *out_bad_prefix = bad_prefix;

    int32_t K1 = K / 2, K2 = K - K1;
    uint32_t M1 = 1u << K1, M2 = 1u << K2;
    uint64_t p3_tab[32];
    p3_tab[0] = 1ULL;
    for (int i = 1; i < 32; i++) p3_tab[i] = p3_tab[i - 1] * 3ULL;

    uint8_t *o_tab1 = (uint8_t *)malloc(M1);
    uint32_t *rem_tab1 = (uint32_t *)malloc(M1 * sizeof(uint32_t));
    for (uint32_t x0 = 0; x0 < M1; x0++) {
        uint64_t x = x0; int o = 0;
        for (int s = 0; s < K1; s++) { if (x & 1ULL) { o++; x = (3ULL * x + 1ULL) >> 1; } else x >>= 1; }
        o_tab1[x0] = (uint8_t)o; rem_tab1[x0] = (uint32_t)x;
    }
    uint8_t *o_tab2 = (uint8_t *)malloc(M2);
    uint32_t *rem_tab2 = (uint32_t *)malloc(M2 * sizeof(uint32_t));
    for (uint32_t x0 = 0; x0 < M2; x0++) {
        uint64_t x = x0; int o = 0;
        for (int s = 0; s < K2; s++) { if (x & 1ULL) { o++; x = (3ULL * x + 1ULL) >> 1; } else x >>= 1; }
        o_tab2[x0] = (uint8_t)o; rem_tab2[x0] = (uint32_t)x;
    }

    int32_t nh = 0, neg_hits = 0, eq_err = 0;
    uint32_t mask1 = M1 - 1u, mask2 = M2 - 1u;
    for (uint32_t p = 0; p < M; p++) {
        uint64_t n0 = off + p;
        uint32_t r1 = (uint32_t)(n0 & mask1);
        int32_t o1 = o_tab1[r1];
        uint64_t x1 = (n0 >> K1) * p3_tab[o1] + rem_tab1[r1];
        uint32_t r2 = (uint32_t)(x1 & mask2);
        int32_t o = o1 + o_tab2[r2];
        if (o < min_o) continue;
        uint64_t cur = (x1 >> K2) * p3_tab[o_tab2[r2]] + rem_tab2[r2];
        uint64_t mh = mix64(cur, o);
        uint64_t bh = mh & bmask;
        if (!((bloom[bh >> 6] >> (bh & 63)) & 1ULL)) continue;
        uint32_t h = (uint32_t)(mh & hmask);
        int has_match = 0;
        for (int32_t idx = head[h]; idx != -1; idx = sk[idx].next) {
            if (sk[idx].cur == cur && sk[idx].o == o && sk[idx].r != p) { has_match = 1; break; }
        }
        if (!has_match) continue;
        uint64_t c_val = 0, p3 = 1ULL, cur2 = n0;
        int32_t tp = K + 1;
        double p3f = 1.0, cop = 0.0;
        uint8_t bs = 0;
        for (int32_t s = 0; s < K; s++) {
            uint8_t bit = (uint8_t)(cur2 & 1ULL);
            if (s < 8) bs |= (bit << s);
            if (bit) {
                p3 *= 3ULL; c_val = c_val * 3ULL + (1ULL << s);
                p3f *= 3.0; cop += (double)(1ULL << s) / p3f;
                cur2 = (3ULL * cur2 + 1ULL) >> 1;
            } else cur2 >>= 1;
            if (cur2 < n0 && tp > K) tp = s + 1;
        }
        for (int32_t idx = head[h]; idx != -1; idx = sk[idx].next) {
            if (sk[idx].cur == cur && sk[idx].o == o && sk[idx].r != p) {
                if (sk[idx].r > p) {
                    uint64_t d = (uint64_t)(sk[idx].r - p);
                    if (sk[idx].p3 != p3 || c_val != sk[idx].c_val + d * p3) eq_err++;
                    if (nh < max_out) {
                        out_d[nh] = (int32_t)d;
                        out_sstar[nh] = __builtin_ctz((uint32_t)d);
                        out_tp[nh] = tp;
                        out_r[nh] = sk[idx].r;
                        out_cop_r[nh] = sk[idx].cop;
                        out_cop_p[nh] = cop;
                        out_br[nh] = sk[idx].br;
                        out_bp[nh] = bs;
                    }
                    nh++;
                } else {
                    neg_hits++;
                }
            }
        }
    }
    *out_neg_hits = neg_hits;
    *out_eq_err = eq_err;
    free(o_tab1); free(rem_tab1); free(o_tab2); free(rem_tab2);
    free(s0); free(sk); free(head); free(bloom);
    return nh;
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
        X[0] = x0;
        X[1] = 0;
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
                    X[j] = (uint64_t)p;
                    carry = p >> 64;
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
                    Y[j] = (uint64_t)p;
                    carry = p >> 64;
                }
                int32_t yL = act_L;
                if (carry && yL < 254) Y[yL++] = (uint64_t)carry;
                Y[yL] = 0;
                int32_t j0 = 0;
                while (j0 < yL && Y[j0] == 0) j0++;
                int32_t v0 = __builtin_ctzll(Y[j0]), v = 64 * j0 + v0, newL = yL - j0;
                if (v0 == 0) {
                    for (int32_t j = 0; j < newL; j++) X[j] = Y[j + j0];
                } else {
                    for (int32_t j = 0; j < newL; j++) {
                        X[j] = (Y[j + j0] >> v0) | (Y[j + j0 + 1] << (64 - v0));
                    }
                }
                X[newL] = 0;
                while (newL > 1 && X[newL - 1] == 0) newL--;
                act_L = newL; steps += 1; tv += v;
            }
            if (steps == nxt_k) {
                if (act_L == 1 && X[0] == x0 && tv == tgt_K[ti]) {
                    if (hits < max_out) { out_x0[hits] = x0; out_k[hits] = nxt_k; }
                    hits++;
                    break;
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
    cp = os.path.join(td, "gf.c")
    sp = os.path.join(td, "gf.so")
    with open(cp, "w") as f:
        f.write(C_GF_SRC)
    subprocess.run(["clang", "-O3", "-march=native", "-shared", "-fPIC", "-o", sp, cp], check=True)
    lib = ctypes.CDLL(sp)
    lib.global_sk_fast.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 8 + [ctypes.c_int32] + [ctypes.c_void_p] * 6
    lib.global_sk_fast.restype = ctypes.c_int32
    lib.dr_scan_c.argtypes = [
        ctypes.c_uint64, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32,
        ctypes.c_int32, ctypes.c_int32,
    ] + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    # =========================================================================
    # [GF2] GLOBAL K = 22..26: EXACT K_min = 25 THRESHOLD FOR s* = 3 & d in [8..15]
    # =========================================================================
    print("\n[GF2] GLOBAL ZMod(2^K) SCAN K = 22..26: PINPOINTING EXACT K_min = 25 THRESHOLD FOR s* = 3 & d in [8..15]")
    max_out = 250000
    od = np.empty(max_out, dtype=np.int32)
    oss = np.empty(max_out, dtype=np.int32)
    otp = np.empty(max_out, dtype=np.int32)
    or_ = np.empty(max_out, dtype=np.uint32)
    ocr = np.empty(max_out, dtype=np.float64)
    ocp = np.empty(max_out, dtype=np.float64)
    obr = np.empty(max_out, dtype=np.uint8)
    obp = np.empty(max_out, dtype=np.uint8)
    sk_cnt = ctypes.c_int32()
    max_cop = ctypes.c_double()
    min_o = ctypes.c_int32()
    neg_h = ctypes.c_int32()
    bad_pref = ctypes.c_int32()
    eq_err = ctypes.c_int32()

    gf2_stats = {}
    for K in (22, 23, 24, 25, 26):
        nh = lib.global_sk_fast(
            K, od.ctypes.data, oss.ctypes.data, otp.ctypes.data, or_.ctypes.data,
            ocr.ctypes.data, ocp.ctypes.data, obr.ctypes.data, obp.ctypes.data, max_out,
            ctypes.byref(sk_cnt), ctypes.byref(max_cop), ctypes.byref(min_o),
            ctypes.byref(neg_h), ctypes.byref(bad_pref), ctypes.byref(eq_err),
        )
        assert nh <= max_out and neg_h.value == 0 and bad_pref.value == 0 and eq_err.value == 0
        ds = Counter(od[:nh].tolist())
        ss = Counter(oss[:nh].tolist())
        dt = Counter("drops<=s*+1" if otp[i] <= oss[i] + 1 else "drops_later" for i in range(nh))
        max_d = int(np.max(od[:nh]))
        ubK = sum((1 << (int(m * math.log2(3)) - 1)) / (3 ** m) for m in range(1, K + 1) if int(m * math.log2(3)) - 1 < K)
        max_cp = float(np.max(ocp[:nh]))
        assert max_cop.value < ubK < 0.5 * K
        s2_m16 = Counter((int(or_[i]) % 16, int(or_[i] - od[i]) % 16) for i in range(nh) if oss[i] == 2)
        s3_det = Counter((int(or_[i]) % 16, int(or_[i] - od[i]) % 16, int(or_[i]) % 32, int(or_[i] - od[i]) % 32, (int(obr[i]) >> 3) & 1, (int(obp[i]) >> 3) & 1, int(otp[i])) for i in range(nh) if oss[i] == 3)
        gf2_stats[K] = (sk_cnt.value, min_o.value, nh, max_d, dict(sorted(ss.items())), dict(sorted(ds.items())), max_cop.value, ubK, max_cp)
        print(
            f"  * K={K:2d} (|S_K|={sk_cnt.value:9,d}, pairs={nh:7,d}, +d=0): s*={dict(sorted(ss.items()))}, max_d={max_d} | "
            f"d={dict(sorted(ds.items()))}"
        )
        print(
            f"    - drop={dict(dt)}, max(c_r/3^o|S_K)={max_cop.value:.4f} ({max_cop.value/K:.4f}*K <= ubK={ubK:.4f}), "
            f"min_o={min_o.value}, max(c_{{r-d}}/3^o)={max_cp:.4f}"
        )
        print(f"    - s*=2 mod16={dict(sorted(s2_m16.items()))}")
        if s3_det:
            print(f"    - s*=3 (r%16,p%16,r%32,p%32,p3[r],p3[p],tau)={dict(sorted(s3_det.items()))}")

    assert gf2_stats[22][3] == 7 and gf2_stats[23][3] == 7 and gf2_stats[24][3] == 7
    assert gf2_stats[24][4] == {0: 53313, 1: 1158, 2: 178}
    assert gf2_stats[25][0] == 2 * gf2_stats[24][0] == 573162
    assert gf2_stats[25][2] == 110248 and gf2_stats[25][3] == 15
    assert gf2_stats[25][4] == {0: 107029, 1: 2620, 2: 566, 3: 33}
    assert gf2_stats[26][0] == 1037374 and gf2_stats[26][2] == 199517 and gf2_stats[26][3] == 15
    assert gf2_stats[26][4] == {0: 193284, 1: 5043, 2: 1125, 3: 65}

    # =========================================================================
    # [GF3] m = 53 [21..31] CLOSURE, m = 54 [5..21], & DR [211..219], [181..189], [91..99]
    # =========================================================================
    print("\n[GF3] UNBOUNDED m = 53 [21..31] CLOSURE, m = 54 [5..21], & EXACT DR [211..219](<=250), [181..189](<=500), [91..99](<=800)")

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

    mb53, bg53, p53, s53, f53 = unbounded_m_sweep(range(21, 32, 2), 53)
    mb54, bg54, p54, s54, f54 = unbounded_m_sweep(range(5, 22, 2), 54)
    assert p53 == [] and s53 == [] and f53 == []
    assert p54 == [] and s54 == [("5x+1", 3, (13, 33, 83)), ("5x+1", 3, (17, 43, 27))] and f54 == []
    print(f"  * m=53 [21..31] (6 moduli -> [5..31] closure!): max_B_min={mb53}, B>1={bg53}, 0 primitive 53-cycles (sub=[], 0 {{1}})")
    print(f"  * m=54 [5..21]  (9 moduli = 18 signs):       max_B_min={mb54}, B>1={bg54}, 0 primitive 54-cycles (sub=2: 2x 5x+1 3-cyc, 0 {{1}})")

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
        nh = lib.dr_scan_c(
            a, sgn, xs_c.ctypes.data, len(xs_c),
            k_arr.ctypes.data, K_arr.ctypes.data, B_arr.ctypes.data, len(targets),
            B_MAC, max_stp,
            tab_s.ctypes.data, tab_tv.ctypes.data, tab_coef.ctypes.data, tab_add.ctypes.data,
            t1_s.ctypes.data, t1_tv.ctypes.data, t1_coef.ctypes.data, t1_add.ctypes.data,
            out_x.ctypes.data, out_k.ctypes.data, 1024,
        )
        assert nh <= 1024
        hits = []
        for idx in range(nh):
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
        ((211, 213, 215, 217, 219), 250, 12, 4, 12),
        ((181, 183, 185, 187, 189), 500, 13, 4, 15),
        ((91, 93, 95, 97, 99), 800, 14, 5, 15),
    ):
        for a_val in grp:
            dr = check_dr_c(a_val, klim, bm, ms, ks)
            lp, lm = f"{a_val}x+1", f"{a_val}x-1"
            if a_val == 181:
                assert dr[lp][3] == [(2, (27, 611)), (2, (35, 99))] and dr[lm][3] == []
                st_lp = f"2 CYCLES={dr[lp][3]}"
            else:
                assert dr[lp][3] == [] and dr[lm][3] == []
                st_lp = "EMPTY"
            print(
                f"  * DR ({a_val}x+-1 <={klim}): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) {st_lp}; "
                f"{lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY"
            )


# =============================================================================
# [GF4] COMPLETE m = 49, 50, 51, 52 [3..1,001] (CLOSING 1 <= m <= 52 ON [3..1,001]!)
# =============================================================================
print("\n[GF4] COMPLETE m = 49, 50, 51, 52 [3..1,001] (1,000 SIGNS EACH -> CLOSING 1 <= m <= 52 ON [3..1,001]!)")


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


mb49, bg49, p49, s49, f49, x49 = census_m(49, 1001)
mb50, bg50, p50, s50, f50, x50 = census_m(50, 1001)
mb51, bg51, p51, s51, f51, x51 = census_m(51, 1001)
mb52, bg52, p52, s52, f52, x52 = census_m(52, 1001)

assert p49 == [] and s49 == [("3x-1", 77, 7, (17, 25, 37, 55, 41, 61, 91))] and f49 == 6 and x49 == []
assert p50 == [] and s50 == [("181x+1", 375, 2, (27, 611)), ("181x+1", 375, 2, (35, 99))] and f50 == 6 and x50 == [("5x+1", 125, 2)]
assert p51 == [] and s51 == [("5x+1", 119, 3, (13, 33, 83)), ("5x+1", 119, 3, (17, 43, 27))] and f51 == 6 and x51 == []
assert p52 == [] and s52 == [("181x+1", 390, 2, (27, 611)), ("181x+1", 390, 2, (35, 99))] and f52 == 6 and x52 == [("5x+1", 130, 2)]

print(f"  * m=49 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb49}, B>1={bg49}/1,000, 0 prim 49-cycles (sub=1: 3x-1 7-cyc, fixed1_k0={f49}, x0=1=[])")
print(f"  * m=50 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb50}, B>1={bg50}/1,000, 0 prim 50-cycles (sub=2: 2x 181x+1 2-cyc, fixed1_k0={f50}, x0=1=('5x+1',125,2))")
print(f"  * m=51 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb51}, B>1={bg51}/1,000, 0 prim 51-cycles (sub=2: 2x 5x+1 3-cyc, fixed1_k0={f51}, x0=1=[])")
print(f"  * m=52 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb52}, B>1={bg52}/1,000, 0 prim 52-cycles (sub=2: 2x 181x+1 2-cyc, fixed1_k0={f52}, x0=1=('5x+1',130,2))")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT GF ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
