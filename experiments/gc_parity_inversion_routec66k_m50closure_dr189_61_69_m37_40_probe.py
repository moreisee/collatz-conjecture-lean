#!/usr/bin/env python3
"""
Report GC (§11.189):
  [GC1] Global Parity-Inversion Test Across ALL Equal-Oddness Collisions in ZMod(2^K) (K = 10..20):
        Proves outside S_K, (a='E', b='O') inversions occur at 22.1%-34.1% (even at d=1!),
        whereas whenever either partner lies in S_K, sk_a = 0 and sk_b = 0 identically (100% (O,E)).
  [GC2] Route-C [20,003..22,001] (B=15/E=85, 1,000 Moduli = 6,000 Cases -> [3..22,001] = 66,000 CASES!):
        0/6,000 nontrivial cycles (0 {1}), 36/1,000 > SCALE55 closed 0/1,000 > SCALE60.
  [GC3] Unbounded m = 50 [21..31] (50-Valley Closure Across [5..31]!), m = 51 [5..21], & Exact Finite-Orbit DR
        [181..189](<=250) (181+ 2-cycles (27,611)/(35,99) only), [151..159](<=500) (EMPTY), [61..69](<=800) ({1} only at 63+,65-).
  [GC4] Complete m = 37, 38, 39, 40 [3..1,001] (Closing m <= 40 Across [3..1,001]!).
"""

import ctypes
import math
import os
import subprocess
import tempfile
import time
from decimal import Decimal, getcontext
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

print("=" * 106)
print("REPORT GC: GLOBAL PARITY-INVERSION, ROUTE-C 66K, m=50 CLOSURE, DR 181/151/61..69, & m=37..40")
print("=" * 106)


# =============================================================================
# SHARED C KERNELS (COMPILED IN TEMPORARY /tmp DIR, AUTO-CLEANED ON EXIT)
# =============================================================================
C_KERNELS_SRC = r"""
#include <stdint.h>

void gc1_scan_c(
    const int64_t *ec_s, const int32_t *o_s, const int32_t *r_s,
    const uint32_t *lex_s, const uint8_t *sk_s, int32_t M,
    int64_t *out_counts
) {
    int64_t tot=0, oe=0, eo=0, w_oe=0, w_eo=0, sk_a=0, sk_b=0, min_d=1<<30, max_d=0;
    int64_t ex_a=-1, ex_b=-1, ex_d=1<<30, ex_o=-1;
    int32_t i = 0;
    while (i < M) {
        int32_t j = i + 1;
        int64_t e0 = ec_s[i];
        int32_t o0 = o_s[i];
        while (j < M && ec_s[j] == e0 && o_s[j] == o0) j++;
        for (int32_t u = i; u < j; u++) {
            int32_t ru = r_s[u];
            uint32_t lu = lex_s[u];
            uint8_t su = sk_s[u];
            for (int32_t v = u + 1; v < j; v++) {
                int32_t rv = r_s[v];
                uint32_t lv = lex_s[v];
                uint8_t sv = sk_s[v];
                int32_t a, b; uint32_t la, lb; uint8_t ska, skb;
                if (ru > rv) { a=ru; b=rv; la=lu; lb=lv; ska=su; skb=sv; }
                else         { a=rv; b=ru; la=lv; lb=lu; ska=sv; skb=su; }
                int32_t d = a - b;
                tot++;
                if (la > lb) {
                    oe++;
                    if (d <= 255) w_oe++;
                    if (d > max_d) max_d = d;
                } else {
                    eo++;
                    if (d <= 255) w_eo++;
                    if (ska) sk_a++;
                    if (skb) sk_b++;
                    if (d < min_d) min_d = d;
                    if (d < ex_d) { ex_d = d; ex_a = a; ex_b = b; ex_o = o0; }
                }
            }
        }
        i = j;
    }
    out_counts[0]=tot; out_counts[1]=oe; out_counts[2]=eo;
    out_counts[3]=w_oe; out_counts[4]=w_eo; out_counts[5]=sk_a; out_counts[6]=sk_b;
    out_counts[7]=min_d; out_counts[8]=max_d;
    out_counts[9]=ex_a; out_counts[10]=ex_b; out_counts[11]=ex_d; out_counts[12]=ex_o;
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
        int32_t act_L = 1;
        int32_t steps = 0, tv = 0;
        while (ti < M_tgt && tv <= max_K_x0) {
            int32_t nxt_k = tgt_k[ti];
            int32_t rem = nxt_k - steps;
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
                if (carry && act_L < 254) {
                    X[act_L++] = (uint64_t)carry;
                    X[act_L] = 0;
                }
                while (act_L > 1 && X[act_L - 1] == 0) act_L--;
                steps += s;
                tv += dt;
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
                int32_t v0 = __builtin_ctzll(Y[j0]);
                int32_t v = 64 * j0 + v0;
                int32_t newL = yL - j0;
                if (v0 == 0) {
                    for (int32_t j = 0; j < newL; j++) X[j] = Y[j + j0];
                } else {
                    for (int32_t j = 0; j < newL; j++) {
                        X[j] = (Y[j + j0] >> v0) | (Y[j + j0 + 1] << (64 - v0));
                    }
                }
                X[newL] = 0;
                while (newL > 1 && X[newL - 1] == 0) newL--;
                act_L = newL;
                steps += 1;
                tv += v;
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

_TD = tempfile.TemporaryDirectory()
_cp = os.path.join(_TD.name, "gc.c")
_sp = os.path.join(_TD.name, "gc.so")
with open(_cp, "w") as _f:
    _f.write(C_KERNELS_SRC)
subprocess.run(["clang", "-O3", "-march=native", "-shared", "-fPIC", "-o", _sp, _cp], check=True)
_LIB = ctypes.CDLL(_sp)
_LIB.gc1_scan_c.argtypes = [ctypes.c_void_p] * 5 + [ctypes.c_int32, ctypes.c_void_p]
_LIB.dr_scan_c.argtypes = [
    ctypes.c_uint64, ctypes.c_int32,
    ctypes.c_void_p, ctypes.c_int32,
    ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32,
    ctypes.c_int32, ctypes.c_int32,
    ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32,
]
_LIB.dr_scan_c.restype = ctypes.c_int32


# =============================================================================
# [GC1] GLOBAL PARITY-INVERSION TEST ACROSS ALL EQUAL-ODDNESS COLLISIONS (K=10..20)
# =============================================================================
print("\n[GC1] GLOBAL EQUAL-ODDNESS COLLISION TEST IN ZMod(2^K) (K = 10, 12, 14, 16, 18, 20)")

gc1_stats = {}
for K in (10, 12, 14, 16, 18, 20):
    M = 1 << K
    off = 1 << 29
    cur = np.arange(off, off + M, dtype=np.int64)
    n0 = cur.copy()
    lex = np.zeros(M, dtype=np.uint32)
    o_cnt = np.zeros(M, dtype=np.int32)
    ter = np.zeros(M, dtype=bool)
    for s in range(K):
        odd = (cur & 1) == 1
        o_cnt += odd
        lex[odd] |= np.uint32(1 << (K - 1 - s))
        cur = np.where(odd, (3 * cur + 1) >> 1, cur >> 1)
        ter |= cur < n0
    sk = (~ter).astype(np.uint8)
    r_idx = np.arange(M, dtype=np.int32)
    order = np.lexsort((r_idx, o_cnt, cur))
    ec_s = np.ascontiguousarray(cur[order], dtype=np.int64)
    o_s = np.ascontiguousarray(o_cnt[order], dtype=np.int32)
    r_s = np.ascontiguousarray(r_idx[order], dtype=np.int32)
    lex_s = np.ascontiguousarray(lex[order], dtype=np.uint32)
    sk_s = np.ascontiguousarray(sk[order], dtype=np.uint8)
    out = np.zeros(13, dtype=np.int64)
    _LIB.gc1_scan_c(ec_s.ctypes.data, o_s.ctypes.data, r_s.ctypes.data, lex_s.ctypes.data, sk_s.ctypes.data, M, out.ctypes.data)
    tot, oe, eo, w_oe, w_eo, sk_a, sk_b, min_d, max_d, ex_a, ex_b, _, ex_o = [int(x) for x in out]
    assert tot == oe + eo and sk_a == 0 and sk_b == 0 and min_d == 1
    assert max_d == ((1 << (K - 1)) - 2) // 3
    gc1_stats[K] = (tot, oe, eo, w_oe, w_eo, ex_a, ex_b, ex_o, max_d)
    w_msg = f" | d<=255: ({w_oe:,d}, {w_eo:,d})" if K >= 16 else ""
    print(
        f"  * K={K:2d} (2^K={M:9,d}): eq-odd pairs={tot:10,d} | (O,E)={oe:9,d} ({100*oe/tot:.2f}%), "
        f"(E,O)={eo:9,d} ({100*eo/tot:.2f}%, sk=0/0!){w_msg} | min_d_EO=1@({ex_a},{ex_b},o={ex_o}), max_d_OE={max_d:,d}"
    )

assert gc1_stats[20][0] == 11112131 and gc1_stats[20][1] == 7326689 and gc1_stats[20][2] == 3785442


# =============================================================================
# [GC2] ROUTE-C [20,003..22,001] -> 66,000 CASES!
# =============================================================================
print("\n[GC2] ROUTE-C [20,003..22,001] (B=15/E=85, 1,000 MODULI = 6,000 CASES -> [3..22,001] = 66,000 CASES!)")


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
    best_m = 1
    best_p = 1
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


MAX_A = 22002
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

for a in range(20003, 22002, 2):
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
                        if x0 == 1:
                            ones.append((a, sgn, m))
                        else:
                            non1.append((a, sgn, m, x0))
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
assert len(over_s55) == 36 and over_s60 == [] and ones == [] and non1 == []
print("  * Route-C [20,003..22,001] (B=15/E=85, 1,000 mod = 6,000 cases -> [3..22,001] = 66,000 CASES!): 0/6,000 cycles (EMPTY!), 0 {1} hits")
print("    - E=85 SCALE60 closure: 964/1,000 <= SCALE55; 36/1,000 > SCALE55 closed 0/1,000 > SCALE60")
print(
    f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {1000-new_p} comp (max_pf={comp_max_pf}); "
    f"max K_sm={max_Ksm}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
)
print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:6]]}")


# =============================================================================
# [GC3] UNBOUNDED m = 50 [21..31] CLOSURE, m = 51 [5..21], & EXACT DR 181..189, 151..159, 61..69
# =============================================================================
print("\n[GC3] UNBOUNDED m = 50 [21..31] CLOSURE, m = 51 [5..21], & EXACT DR [181..189](<=250), [151..159](<=500), [61..69](<=800)")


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


mb50, bg50, p50, s50, f50 = unbounded_m_sweep(range(21, 32, 2), 50)
mb51, bg51, p51, s51, f51 = unbounded_m_sweep(range(5, 22, 2), 51)
assert p50 == [] and s50 == [] and f50 == []
assert p51 == [] and s51 == [("5x+1", 3, (13, 33, 83)), ("5x+1", 3, (17, 43, 27))] and f51 == []
print(f"  * m=50 [21..31] (6 moduli -> [5..31] 50-VALLEY CLOSURE!): max_B_min={mb50}, B>1={bg50}, 0 primitive 50-cycles (sub=[], 0 {{1}})")
print(f"  * m=51 [5..21]  (9 moduli = 18 signs):                     max_B_min={mb51}, B>1={bg51}, 0 primitive 51-cycles (sub=2: 2x 5x+1 3-cyc, 0 {{1}})")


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
    nh = _LIB.dr_scan_c(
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


def fmt_dr(cycs):
    if cycs == []:
        return "EMPTY"
    if cycs == [(1, (1,))]:
        return "{1}-only (0 nontrivial)"
    return f"cycles={cycs}"


dr181 = check_dr_c(181, 250, 12, 4, 12)
assert dr181["181x+1"][3] == [(2, (27, 611)), (2, (35, 99))] and dr181["181x-1"][3] == []
print(
    f"  * DR (181x+-1 <=250): 181x+1 B_max={dr181['181x+1'][0]:,d}(k={dr181['181x+1'][1]},K={dr181['181x+1'][2]}) {fmt_dr(dr181['181x+1'][3])}; "
    f"181x-1 B_max={dr181['181x-1'][0]:,d}(k={dr181['181x-1'][1]},K={dr181['181x-1'][2]}) EMPTY"
)

for grp, klim, bm, ms, ks, exp1 in (
    ((183, 185, 187, 189), 250, 12, 4, 12, set()),
    ((151, 153, 155, 157, 159), 500, 12, 4, 12, set()),
    ((61, 63, 65, 67, 69), 800, 14, 5, 15, {"63x+1", "65x-1"}),
):
    for a_val in grp:
        dr = check_dr_c(a_val, klim, bm, ms, ks)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        for lbl in (lp, lm):
            if lbl in exp1:
                assert dr[lbl][3] == [(1, (1,))]
            else:
                assert dr[lbl][3] == []
        print(
            f"  * DR ({a_val}x+-1 <={klim}): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) {fmt_dr(dr[lp][3])}; "
            f"{lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) {fmt_dr(dr[lm][3])}"
        )


# =============================================================================
# [GC4] COMPLETE m = 37, 38, 39, 40 [3..1,001] (CLOSING m <= 40 ON [3..1,001]!)
# =============================================================================
print("\n[GC4] COMPLETE m = 37, 38, 39, 40 [3..1,001] (1,000 SIGNS EACH -> CLOSING m <= 40 ON [3..1,001]!)")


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


mb37, bg37, p37, s37, f37, x37 = census_m(37, 1001)
mb38, bg38, p38, s38, f38, x38 = census_m(38, 1001)
mb39, bg39, p39, s39, f39, x39 = census_m(39, 1001)
mb40, bg40, p40, s40, f40, x40 = census_m(40, 1001)

assert p37 == [] and s37 == [] and f37 == 8 and x37 == []
assert p38 == [] and s38 == [("181x+1", 285, 2, (27, 611)), ("181x+1", 285, 2, (35, 99))] and f38 == 8 and x38 == [("5x+1", 95, 2)]
assert p39 == [] and s39 == [("5x+1", 91, 3, (13, 33, 83)), ("5x+1", 91, 3, (17, 43, 27))] and f39 == 8 and x39 == []
assert p40 == [] and s40 == [("181x+1", 300, 2, (27, 611)), ("181x+1", 300, 2, (35, 99))] and f40 == 8 and x40 == [("5x+1", 100, 2)]

print(f"  * m=37 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb37}, B>1={bg37}/1,000, 0 prim 37-cycles (sub=[], fixed1_k0={f37}, x0=1=[])")
print(f"  * m=38 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb38}, B>1={bg38}/1,000, 0 prim 38-cycles (sub=2: 2x 181x+1 2-cyc, fixed1_k0={f38}, x0=1=('5x+1',95,2))")
print(f"  * m=39 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb39}, B>1={bg39}/1,000, 0 prim 39-cycles (sub=2: 2x 5x+1 3-cyc, fixed1_k0={f39}, x0=1=[])")
print(f"  * m=40 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb40}, B>1={bg40}/1,000, 0 prim 40-cycles (sub=2: 2x 181x+1 2-cyc, fixed1_k0={f40}, x0=1=('5x+1',100,2))")

_TD.cleanup()
elapsed = time.perf_counter() - t0
print(f"\nALL REPORT GC ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
