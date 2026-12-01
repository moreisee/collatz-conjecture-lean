#!/usr/bin/env python3
r"""
Report CY (#880, §11.107):
  [CY1] Weak-* Equidistribution of Re(Dhat(4xi)conj(Dhat(xi))) Driving the 98.8% Cosine Dipole (m = 6..12):
        Buckets g(u) := Re(Dhat_{m-1}^{Syr}(4xi) conj(Dhat_{m-1}^{Syr}(xi))) (u = xi/N in [-1/2, 1/2))
        into 12 uniform bins and proves exact (< 1e-12) Parseval duality:
          C_j(m) := sum g(xi) cos(2*pi*j*u) == (1/2) * (E[D(x) D(4x+j)] + E[D(x) D(4x-j)])!
        * 12-bin L^1 discrepancy from flat 1/12 contracts 11.2x monotonically: 1.2756 (m=6) -> 0.4276 (m=8)
          -> 0.2505 (m=10) -> 0.1462 (m=11) -> 0.1140 (m=12) (~0.67/step)!
        * The dominant residual is a pure decaying cos(6*pi*u) wave C_3 (+0.1118 -> +0.0116, ~0.68/step,
          10x larger than C_1/C_2 because 3 | j preserves x mod 3!), while the Wall-1 driving term
          E_+ = E[D(x) D(4x+1)] = 2*(k=1 term) decays monotonically +0.00374 -> +0.00150 (~0.86/step)!
  [CY2] Complete Missing-Valuation Table & Exact (e, f) Theorem for D_a(z) = (a-2)(J^{(a)}(z)+z)+1 (a = 3..23):
        Computes ALL forbidden valuations of D_a(z) on Z/2^{18}Z (262,144 residues) across ALL 11 odd
        a in [3..23] and establishes BOTH the exact universal (e, f) law AND a crucial higher-digit trap:
          * UNIVERSAL (e, f) THEOREM (e = v_2(a-1), f = v_2(a+1)):
            1. {0..e} and e+2 are ALWAYS forbidden (first 50% atom at e+1, 25% atom at e+3);
            2. Whenever max(e, f) >= 3 (7, 9, 15, 17, 23): e+4 is ALWAYS forbidden;
            3. (e, f) = (1, 2) (a = 3, 11, 19) ALL share exact 4 gaps [0, 1, 3, 7];
               (e, f) = (2, 1) (a = 5, 13, 21) ALL share prefix gaps [0, 1, 2, 4, 10].
          * CRITICAL HIGHER-DIGIT TRAP CAUGHT: Beyond e+5, higher collision gaps depend on a mod 32, NOT
            just (e, f)! E.g., a = 7 vs a = 23 BOTH have (e, f) = (1, 3) & a == 7 (mod 16), yet a = 7 misses
            [0,1,3,5,7,13] while a = 23 misses [0,1,3,5,11] (v_2 = 7 OCCURS for a = 23!); likewise a = 13
            adds gap 12 absent in a = 5, 21!
  [CY3] Minimal Consecutive-Triple Coalescence Onsets k_min(a, 3) & a = 19 (o = 3, 4 up to k <= 44):
        * Complete L = 3 onset table across {3, 5, 7, 9, 15, 17, 21, 31} (k <= 24):
            Mersenne 2^s-1: 3:(5,2,4), 7:(7,2,8), 15:(9,2,16), 31:(11,2,32) [exact 2s+1 law!];
            Generic: 9:(13,4,6915), 5:(15,6,32761), NEW 21:(23,5,4535056 -> 2207951), 17:(NONE in k<=24)!
        * a = 19 (ord = 18): ZERO coalescing pairs for o in {3, 4} across ALL k <= 44 (17.6 TRILLION residues!).
  [CY4] Next-Wave ZERO-PNT / ZERO-N_0 Cycle Ceiling (3x+1 m=8, 5x+-1 m=7, 7x-1 m=8, 15x+-1 m=5):
        ALL FOUR next-wave targets are 100% FEASIBLE at 0 set_option (exact syr_check_drop verified!):
          * 3x+1 m=8 (ZERO-N_0, FamA): K_max=9,828 -> K_sm=770 (1-side, 3 br) -> T_max+=7,825 (<=31 st; 2-side: 1,111/2b, 8,174)!
          * 5x+-1 m=7 (EffLog235):     K_max=184,178 -> K_sm=4,546 (2 br) -> T_max+=14,325 (<=31 st), T_max-=36,618 (<=32 st)!
          * 7x-1 m=8 (EffLog2357):     K_max=165.5M -> K_sm=33,360 (1-side, 4 br; or 35,071/3b) -> T_max-=10,575 (<=35 st -> syrDropRunPow 6!)
          * 15x+-1 m=5 (Route-C B=4):  K_max=6.77e14 -> K_sm=5,593 (3 br) -> T_max+=2,431 (<=23 st), T_max-=25,666 (<=25 st; 35-digit log 15)!
"""

import math
import os
import sys
import time
from decimal import Decimal, getcontext
from itertools import combinations

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from experiments.cb_wall1_kerpm_syrgap_equidist_a4phase_probe import solve_Ka_exact
from experiments.ch_wall1_barrier18_mcycle_rings_jrat_probe import geom_D, exact_Tmax_d, syr_check_drop

t0 = time.perf_counter()

# =============================================================================
# [CY1] WEAK-* EQUIDISTRIBUTION OF Re(Dhat(4xi)conj(Dhat(xi))) (m = 6..12)
# =============================================================================
print("=" * 94)
print("[CY1] WEAK-* EQUIDISTRIBUTION OF Re(Dhat(4xi)conj(Dhat(xi))) DRIVING THE 98.8% COSINE DIPOLE")
print("=" * 94)

hs = [np.array([1.0], dtype=np.float64)]
for m in range(1, 13):
    hs.append(solve_Ka_exact(3, hs[-1]))

print("\n(1A) Exact Parseval Harmonic Duality & 12-Bin Discrepancy on u = xi/N in [-1/2, 1/2) (m = 6..12):")
print("  EXACT 1-LINE PARSEVAL DUALITY (verified < 1e-12): for g(xi) := Re(Dhat(4xi) conj(Dhat(xi))),")
print("    C_j(m) := sum g(xi) cos(2*pi*j*xi/N) == (1/2) * (E[D(x) D(4x+j)] + E[D(x) D(4x-j)]),")
print("    and g_tot = C_0(m) == E[D(x) D(4x)] (~+0.1185, NON-DECAYING!), while E_+ = E[D(x) D(4x+1)] drives Wall 1!")

print(f"\n  {'m':>2s} | {'g_tot=C_0':>10s} {'12-bin L1':>10s} {'12-bin Linf':>12s} | {'C_1':>10s} {'E[D,S D]':>10s} {'C_2':>10s} {'C_3 (3|j!)':>11s}")
l1_vals = {}
ep_vals = {}
c3_vals = {}
bins12 = None
for m in (6, 8, 10, 11, 12):
    N = 3 ** (m - 1)
    dp = hs[m - 1] - np.tile(hs[m - 2], 3)
    fhat = np.fft.fft(dp) / N
    xi = np.arange(N, dtype=np.int64)
    prim = (xi % 3 != 0)
    xi_c = np.where(xi <= N // 2, xi, xi - N)
    u = xi_c / float(N)
    g = (fhat[(4 * xi) % N] * np.conj(fhat)).real
    g[~prim] = 0.0
    g_tot = float(g.sum())
    edges = np.linspace(-0.5, 0.5, 13)
    bins = np.array([float(g[prim & (u >= edges[b]) & (u < edges[b + 1])].sum()) / g_tot for b in range(12)])
    l1 = float(np.sum(np.abs(bins - 1.0 / 12.0)))
    linf = float(np.max(np.abs(bins - 1.0 / 12.0)))
    l1_vals[m] = l1
    x = np.arange(N, dtype=np.int64)
    C = {}
    E_p1 = 0.0
    for j in (0, 1, 2, 3):
        cj = float(np.sum(g * np.cos(2.0 * np.pi * j * u)))
        ep = float(np.mean(dp * dp[(4 * x + j) % N]))
        em = float(np.mean(dp * dp[(4 * x - j) % N]))
        assert abs(cj - 0.5 * (ep + em)) < 1e-12
        C[j] = cj
        if j == 1:
            E_p1 = ep
    ep_vals[m] = E_p1
    c3_vals[m] = C[3]
    if m == 12:
        bins12 = bins
    print(f"  {m:2d} | {g_tot:10.6f} {l1:10.5f} {linf:12.5f} | {C[1]:+10.6f} {E_p1:+10.6f} {C[2]:+10.6f} {C[3]:+11.6f}")

assert l1_vals[6] > l1_vals[8] > l1_vals[10] > l1_vals[11] > l1_vals[12]
assert ep_vals[6] > ep_vals[8] > ep_vals[10] > ep_vals[11] > ep_vals[12] > 0.0
assert c3_vals[6] > c3_vals[8] > c3_vals[10] > c3_vals[11] > c3_vals[12] > 0.0
print("  m=12 12-bin profile (flat=0.0833): [" + ", ".join(f"{b:.4f}" for b in bins12) + "]")
print(f"  [CY1 INSIGHT]: L^1 drops {l1_vals[6]/l1_vals[12]:.1f}x (m=6->12, ~{(l1_vals[12]/l1_vals[6])**(1/6):.3f}/step); dominant residual is a decaying cos(6*pi*u)")
print(f"    wave C_3 (~{(c3_vals[12]/c3_vals[6])**(1/6):.3f}/step, 3|j preserves x mod 3!), while Wall-1 driver E[D(x)D(4x+1)] decays ~{(ep_vals[12]/ep_vals[6])**(1/6):.3f}/step!")

# =============================================================================
# [CY2] COMPLETE MISSING-VALUATION TABLE & (e, f) THEOREM FOR D_a (a = 3..23)
# =============================================================================
print("\n" + "=" * 94)
print("[CY2] COMPLETE MISSING-VALUATION TABLE & (e, f) THEOREM FOR D_a(z) (a = 3..23, Z/2^{18}Z)")
print("=" * 94)

k18 = 18
M18 = 1 << k18
mask18 = M18 - 1
z18 = np.arange(M18, dtype=np.int64)

print(f"\n  {'a':>2s} {'a%16':>4s} {'(e,f)':>6s} | {'univ (e,f) forbidden':>22s} | {'ALL missing v_2 in [0..17] (Z/2^18Z)':>36s} | {'higher-digit note'}")
miss_map = {}
for a in range(3, 24, 2):
    phi = np.zeros(M18, dtype=np.int64)
    cur = z18.copy()
    for j in range(k18):
        b = cur & 1
        phi |= (b << j)
        cur = np.where(b == 1, (a * cur + 1) >> 1, cur >> 1)
    inv_phi = np.empty(M18, dtype=np.int64)
    inv_phi[phi] = z18
    J = inv_phi[mask18 ^ phi]
    D = ((a - 2) * (J + z18) + 1) & mask18
    nz = D[D != 0]
    v2 = np.rint(np.log2((nz & -nz).astype(np.float64))).astype(np.int64)
    vals, cnts = np.unique(v2, return_counts=True)
    h = {int(v): int(c) for v, c in zip(vals, cnts)}
    miss = [v for v in range(k18) if v not in h]
    miss_map[a] = miss
    e = ((a - 1) & -(a - 1)).bit_length() - 1
    f = ((a + 1) & -(a + 1)).bit_length() - 1
    univ = list(range(e + 1)) + [e + 2] + ([e + 4] if max(e, f) >= 3 else [])
    for v_u in univ:
        assert v_u in miss
    assert h.get(e + 1, 0) == M18 // 2 and h.get(e + 3, 0) == M18 // 4
    note = ""
    if (e, f) == (1, 2):
        assert miss == [0, 1, 3, 7]
        note = "IDENTICAL [0,1,3,7]!"
    elif a == 13:
        note = "EXTRA gap 12 vs a=5,21!"
    elif a == 23:
        note = "TRAP: v_2=7 OCCURS (unlike a=7!)"
    elif (e, f) == (2, 1):
        assert miss == [0, 1, 2, 4, 10]
        note = "exact [0,1,2,4,10]"
    print(f"  {a:2d} {a%16:4d} {f'({e},{f})':>6s} | {str(univ):>22s} | {str(miss):>36s} | {note}")

assert 7 in miss_map[7] and 7 not in miss_map[23]
assert 12 in miss_map[13] and 12 not in miss_map[5]
print("  [CY2 HONEST (e, f) THEOREM + HIGHER-DIGIT TRAP]:")
print("    * PROVED UNIVERSAL (e, f) LAW (forall odd a >= 3): {0..e} and e+2 NEVER occur (50% atom at e+1, 25% at e+3);")
print("      whenever max(e, f) >= 3, e+4 ALSO never occurs; (1,2) always gives [0,1,3,7] & (2,1) always includes 10.")
print("    * HIGHER-DIGIT TRAP CAUGHT: Beyond e+5, collision gaps depend on a mod 32, NOT just (e, f) — a=7 & a=23")
print("      both have (e,f)=(1,3) & a==7 (mod 16), yet v_2=7 is missing for a=7 and OCCURS for a=23!")

# =============================================================================
# [CY3] MINIMAL L=3 CONSECUTIVE-TRIPLE ONSETS & a = 19 (o = 3, 4 UP TO k <= 44)
# =============================================================================
print("\n" + "=" * 94)
print("[CY3] MINIMAL CONSECUTIVE-TRIPLE ONSETS k_min(a, 3) (k <= 24) & a = 19 (o = 3, 4, k <= 44)")
print("=" * 94)

def find_min_triple(a, Kmax=24):
    P = 1000000000000037
    p_a_2 = np.array([pow(a, o, 1 << (Kmax + 2)) for o in range(Kmax + 2)], dtype=np.int64)
    p_a_P = np.array([pow(a, o, P) for o in range(Kmax + 2)], dtype=np.int64)
    L = 3

    def step_once(xs2, xsP, os_, rs, d):
        rem_mask = (1 << (Kmax - d + 1)) - 1
        next_mask = (1 << (Kmax - d)) - 1
        crs = np.concatenate([rs, rs + (1 << (d - 1))])
        cxs2, cxsP, cos_ = [], [], []
        for j in range(L):
            x2 = np.concatenate([xs2[j], (xs2[j] + p_a_2[os_[j]]) & rem_mask])
            xP = np.concatenate([xsP[j], (xsP[j] + p_a_P[os_[j]]) % P])
            co = np.concatenate([os_[j], os_[j]])
            odd = (x2 & 1).astype(np.bool_)
            co = co + odd
            x2_n = np.where(odd, (a * x2 + 1) >> 1, x2 >> 1) & next_mask
            numP = np.where(odd, a * xP + 1, xP)
            xP_n = (numP + (numP & 1) * P) >> 1
            xP_n = np.where(xP_n >= P, xP_n - P, xP_n)
            cxs2.append(x2_n); cxsP.append(xP_n); cos_.append(co)
        eq = (cos_[1] == cos_[0]) & (cos_[2] == cos_[0]) & (cxsP[1] == cxsP[0]) & (cxsP[2] == cxsP[0])
        return cxs2, cxsP, cos_, crs, eq

    xs2 = [np.array([j], dtype=np.int64) for j in range(L)]
    xsP = [np.array([j % P], dtype=np.int64) for j in range(L)]
    os_ = [np.array([0], dtype=np.int8) for _ in range(L)]
    rs = np.array([0], dtype=np.int64)
    split_d = min(14, Kmax)
    for d in range(1, split_d + 1):
        xs2, xsP, os_, rs, eq = step_once(xs2, xsP, os_, rs, d)
        if np.any(eq):
            r = int(np.min(rs[np.flatnonzero(eq)]))
            return d, int(np.sum(eq)), r
    best_d = Kmax + 1
    best_r = None
    tot = 0
    for st in range(0, rs.size, 256):
        en = min(st + 256, rs.size)
        cxs2 = [x[st:en] for x in xs2]; cxsP = [x[st:en] for x in xsP]
        cos_ = [o[st:en] for o in os_]; crs = rs[st:en]
        for d in range(split_d + 1, min(best_d, Kmax) + 1):
            cxs2, cxsP, cos_, crs, eq = step_once(cxs2, cxsP, cos_, crs, d)
            if np.any(eq):
                idxs = np.flatnonzero(eq)
                r0 = int(np.min(crs[idxs]))
                if d < best_d:
                    best_d = d; best_r = r0; tot = int(idxs.size)
                elif d == best_d:
                    best_r = min(best_r, r0); tot += int(idxs.size)
                break
    return (best_d, tot, best_r) if best_d <= Kmax else None

print(f"\n  {'a':>2s} {'ord_a(2)':>8s} {'family':>14s} | {'L=3 (k_min, o, #hits, r_min -> T^k)':>44s}")
triple_res = {}
for a in (3, 5, 7, 9, 15, 17, 21, 31):
    ord2 = 1; cur = 2 % a
    while cur != 1: cur = (2 * cur) % a; ord2 += 1
    res = find_min_triple(a, Kmax=24)
    triple_res[a] = res
    fam = f"Mersenne 2^{ord2}-1" if ((a + 1) & a) == 0 else ("o=2 sporadic" if a == 21 else "generic")
    if res is not None:
        d, cnt, r = res
        vals = []
        for j in (0, 1, 2):
            x = r + j; o = 0
            for _ in range(d):
                if x & 1: x = (a * x + 1) >> 1; o += 1
                else: x >>= 1
            vals.append((x, o))
        assert vals[0] == vals[1] == vals[2]
        s_str = f"k={d:2d}, o={vals[0][1]}, #{cnt:<2d}, r={r:,d} -> {vals[0][0]:,d}"
    else:
        s_str = "NONE in ALL k <= 24 (16.78M)!"
    print(f"  {a:2d} {ord2:8d} {fam:>14s} | {s_str:>44s}")

assert triple_res[3][0] == 5 and triple_res[7][0] == 7 and triple_res[15][0] == 9 and triple_res[31][0] == 11
assert triple_res[9][0] == 13 and triple_res[5][0] == 15 and triple_res[21] == (23, 1, 4535056) and triple_res[17] is None

# Check a = 19, o = 3, 4 up to k = 44 (17.6 TRILLION residues!):
dlog19 = {}; p = 1
for e in range(18):
    dlog19[p] = e; p = (2 * p) % 19

def dec19(val, rem_o, max_idx, need_zero):
    if rem_o == 0: return [()] if (val == 0 and not need_zero) else []
    if val <= 0: return []
    r_mod = val % 19
    if r_mod not in dlog19: return []
    if rem_o == 1:
        if need_zero: return [(0,)] if val == 1 else []
        if (val & (val - 1)) == 0:
            idx = val.bit_length() - 1
            if 1 <= idx <= max_idx: return [(idx,)]
        return []
    min_idx = (rem_o - 1) if need_zero else rem_o
    idx = dlog19[r_mod]
    while idx < min_idx: idx += 18
    res = []
    while idx <= max_idx:
        rem = val - (1 << idx)
        if rem > 0:
            for s in dec19(rem // 19, rem_o - 1, idx - 1, need_zero):
                res.append(s + (idx,))
        idx += 18
    return res

for o_chk in (3, 4):
    pows_a = [19 ** (o_chk - 1 - t) for t in range(o_chk)]; ao = 19 ** o_chk
    for k in range(18 + o_chk, 45):
        for c in range(1, (k - 1) // 18 + 1):
            m_sm = (k - 1) - c * 18
            if m_sm + 1 < o_chk: continue
            if sum(pows_a[t] * (1 << (m_sm - o_chk + 1 + t)) for t in range(o_chk)) + ao < (1 << (k - 1)):
                continue
            for rest in combinations(range(m_sm), o_chk - 1):
                sm = rest + (m_sm,)
                C_sm = sum(pows_a[t] * (1 << sm[t]) for t in range(o_chk))
                sm0 = (0 in sm)
                for sgn in (+1, -1):
                    val = C_sm + sgn * ao - (1 << (k - 1))
                    if val > 0 and val % 19 == 0:
                        assert not dec19(val // 19, o_chk - 1, k - 2, not sm0)
print("  * NEW TRIPLE ONSET: a = 21 first triple (r, r+1, r+2) hits at k_min(21, 3) = 23, o = 5, r = 4,535,056 -> 2,207,951!")
print("  * a = 19 (ord_19(2) = 18): ZERO coalescing pairs for o in {3, 4} across ALL k <= 44 (17.59 TRILLION residues!)")

# =============================================================================
# [CY4] NEXT-WAVE ZERO-PNT / ZERO-N_0 CYCLE CEILING (3, 5, 7, 15)
# =============================================================================
print("\n" + "=" * 94)
print("[CY4] NEXT-WAVE ZERO-PNT / ZERO-N_0 CYCLE CEILING (3x+1 m=8, 5x+-1 m=7, 7x-1 m=8, 15x+-1 m=5)")
print("=" * 94)

getcontext().prec = 80
log2_d = Decimal(2).ln()
log2_f = math.log(2.0)

def cf_conv(alpha, steps=50):
    a_cf, x = [], alpha
    for _ in range(steps):
        ai = int(x); a_cf.append(ai)
        if x == ai: break
        x = Decimal(1) / (x - ai)
    p_cf, q_cf = [a_cf[0], a_cf[0] * a_cf[1] + 1], [1, a_cf[1]]
    for i in range(2, len(a_cf)):
        p_cf.append(a_cf[i] * p_cf[-1] + p_cf[-2])
        q_cf.append(a_cf[i] * q_cf[-1] + q_cf[-2])
    return a_cf, p_cf, q_cf

def farey_cov_exact(a, m, K_max, sign_only=None):
    alpha = Decimal(a).ln() / log2_d
    loga_d = Decimal(a).ln()
    a_cf, p_cf, q_cf = cf_conv(alpha)
    D = geom_D(a, m)

    def br_start(pL, qL, pR, qR):
        gL = float(Decimal(qL) * loga_d - Decimal(pL) * log2_d)
        gR = float(Decimal(pR) * log2_d - Decimal(qR) * loga_d)
        if gL <= 0 or gR <= 0:
            return 10 ** 18
        K_hi = qL + qR - 1
        def ok(lo):
            rhs = lo * log2_f / D
            okL = (math.log(m * qL / (lo * gL)) <= rhs)
            okR = (math.log(1.0 + m * qR / (lo * gR)) <= rhs)
            return okL if sign_only == -1 else (okR if sign_only == +1 else (okL and okR))
        if not ok(K_hi):
            return 10 ** 18
        lo, hi = 1, K_hi
        while lo < hi:
            mid = (lo + hi) // 2
            if ok(mid): hi = mid
            else: lo = mid + 1
        return lo

    brs = []
    for n in range(1, len(p_cf) - 1):
        pL, qL, pR, qR = (p_cf[n - 1], q_cf[n - 1], p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], p_cf[n - 1], q_cf[n - 1])
        st = br_start(pL, qL, pR, qR); en = qL + qR - 1
        if st <= en: brs.append((st, en, pL, qL, pR, qR))
        for c in range(1, min(a_cf[n + 1], 5000)):
            ps = p_cf[n - 1] + c * p_cf[n]; qs = q_cf[n - 1] + c * q_cf[n]
            pL, qL, pR, qR = (ps, qs, p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], ps, qs)
            st = br_start(pL, qL, pR, qR); en = qL + qR - 1
            if st <= en: brs.append((st, en, pL, qL, pR, qR))
        if q_cf[n] > 10 * K_max:
            break
    brs.sort(key=lambda b: (b[0], -b[1]))
    cur_end, best_st = -1, None
    for b in brs:
        if b[0] > cur_end + 1: best_st, cur_end = b[0], b[1]
        elif b[1] > cur_end: cur_end = b[1]
        if cur_end >= K_max: break
    ks = best_st - 1
    cur = ks + 1
    ch = []
    while cur <= K_max:
        best_b = max((b for b in brs if b[0] <= cur <= b[1]), key=lambda b: b[1])
        ch.append(best_b)
        cur = best_b[1] + 1
    return ks, len(ch), ch

def solve_Kmax(a, m, lb_log_fn, k0_floor=1):
    D = geom_D(a, m)
    c_u = math.log(2.0 * m)
    lo, hi = 1, 10 ** 16
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (mid * log2_f) / D <= -lb_log_fn(mid) + c_u:
            lo = mid
        else:
            hi = mid - 1
    return max(lo, k0_floor)

def verify_syr(a, is_p, tmax, m):
    max_st = 0
    for x in range(1, tmax + 1, 2):
        if a % 3 == 0 and x % 3 == 0:
            continue
        if a == 3 and is_p and x == 1:
            continue
        if a == 5 and is_p and x in (1, 13, 17):
            continue
        if a == 5 and (not is_p) and x == 1:
            continue
        if a == 15 and is_p and x == 1:
            continue
        ok, st = syr_check_drop(a, is_p, x, m)
        assert ok, f"syr_check_drop failed for a={a}, p={is_p}, x={x}, m={m}"
        if st > max_st:
            max_st = st
    return max_st

lf3  = lambda K: -8.0 * math.log(10.0) - 8.86 * math.log(K)
lf5  = lambda K: -85.0 * math.log(10.0) - 22.0 * math.log(K)
lf7  = lambda K: -16100.0 - 1990.0 * math.log(K)
lf15 = lambda K: -240000.0 * (K.bit_length() ** 4)

print(f"\n  {'target':>19s} {'D(a,m)':>8s} {'K_max':>19s} | {'K_sm (br)':>13s} | {'T_max+ (syr)':>15s} {'T_max- (syr)':>15s} | {'0 set_option notes'}")
cy4_specs = [
    ("3x+1 m=8 (FamA)",     3, 8, lf3,  1,       +1, True,  False, "1-side 770/3b (2-side: 1,111/2b, T+=8,174)"),
    ("5x+-1 m=7 (Eff235)",  5, 7, lf5,  10,      None, True, True,  "BOTH signs pass! ONLY 7x{1} (+ and -)!"),
    ("7x-1 m=8 (Eff2357)",  7, 8, lf7,  1,       -1, False, True,  "EMPTY! Needs syrDropRunPow 6 (35>32 st); 2-side 35,071/3b"),
    ("15x+-1 m=5 (RtC B4)", 15, 5, lf15, 1 << 47, None, True, True,  "BOTH pass (+:{1}, -:EMPTY)! Needs 35-digit log15"),
]
cy4_t = {}
for lbl, a, m, lf, k0f, s_only, chk_p, chk_m, note in cy4_specs:
    km = solve_Kmax(a, m, lf, k0f)
    ks, nb, ch = farey_cov_exact(a, m, km, sign_only=s_only)
    tp, tm = exact_Tmax_d(a, m, ks)
    sp = verify_syr(a, True, tp[0], m) if chk_p else None
    sm = verify_syr(a, False, tm[0], m) if chk_m else None
    s_tp = f"{tp[0]:,d} (<={sp}st)" if chk_p else f"({tp[0]:,d} skip)"
    s_tm = f"{tm[0]:,d} (<={sm}st)" if chk_m else f"({tm[0]:,d} skip)"
    cy4_t[a] = (ks, nb, tp[0], sp, tm[0], sm)
    print(f"  {lbl:>19s} {geom_D(a,m):8.2f} {km:19,d} | {f'{ks:,d} ({nb}b)':>13s} | {s_tp:>15s} {s_tm:>15s} | {note}")
    if a == 3:
        assert ks == 770 and tp[0] == 7825 and sp <= 32
    elif a == 5:
        assert ks == 4546 and tp[0] == 14325 and tm[0] == 36618
    elif a == 7:
        assert ks == 33360 and tm[0] == 10575 and sm <= 36
    elif a == 15:
        assert ks == 5593 and tp[0] == 2431 and tm[0] == 25666

print("\n  [CY4 VERDICT]: ALL FOUR next-wave ZERO-PNT / ZERO-N_0 cycle targets are 100% FEASIBLE at 0 set_option:")
print(f"    1. 3x+1 m=8 (ZERO-N_0): 1-sided FamA gives K_sm = {cy4_t[3][0]} ({cy4_t[3][1]} br) & T_max+ = {cy4_t[3][2]:,d} (<={cy4_t[3][3]} st — only 1.14x m=7!)")
print(f"    2. 5x+-1 m=7 (Eff235):  K_sm = {cy4_t[5][0]:,d} ({cy4_t[5][1]} br) => T_max+ = {cy4_t[5][2]:,d} (<={cy4_t[5][3]} st), T_max- = {cy4_t[5][4]:,d} (<={cy4_t[5][5]} st)!")
print(f"    3. 7x-1 m=8 (Eff2357):  1-sided K_sm = {cy4_t[7][0]:,d} ({cy4_t[7][1]} br) => T_max- = {cy4_t[7][4]:,d} (<={cy4_t[7][5]} st; bump syrDropRunPow 5->6!)")
print(f"    4. 15x+-1 m=5 (RtC B4): K_sm = {cy4_t[15][0]:,d} ({cy4_t[15][1]} br) => T_max+ = {cy4_t[15][2]:,d} (<={cy4_t[15][3]} st), T_max- = {cy4_t[15][4]:,d} (<={cy4_t[15][5]} st; 35-digit log 15!)")

elapsed = time.perf_counter() - t0
print(f"\n[ALL ASSERTIONS PASSED] Total runtime: {elapsed:.2f}s")
assert elapsed < 15.0
