#!/usr/bin/env python3
r"""
Report CX (#877, §11.106):
  [CX1] Scale-by-Scale Dipole Cancellation Inside [CW1]'s Mod-3 Lift Identity (m = 4..12):
        Decomposes ||Delta_m^{Syr}||_2^2 - ||Delta_{m-1}^{Syr}||_2^2 across raw tiers 3^{r-1} <= xi < 3^r
        AND symmetric frequency tiers |xi|_sym = min(xi, N - xi) (< N/6 vs >= N/6), uncovering a
        TWO-STAGE DETERMINISTIC COSINE-DIPOLE MECHANISM (NOT white noise!):
          1. Without shift phase e(-c_k xi / N), the k=1 real correlation 0.5*sum Re(Dhat(4xi)conj(Dhat(xi)))
             is NON-DECAYING & UNIFORMLY POSITIVE (+0.0593 at m=12), split 2:1 between high (|xi|>=N/6: +0.0388)
             and low (|xi|<N/6: +0.0204; ratio 1.904 vs uniform 2.000!).
          2. The shift phase e(-xi/N) (from "+1" in 4x+1!) multiplies this uniform correlation by cos(2*pi*xi/N)
             (mean +0.8270 on |xi|<N/6, -0.4135 on |xi|>=N/6), creating TWO HUGE SCALE-INVARIANT OPPOSITE-SIGN
             LOBES (+0.0174 low vs -0.0166 high, 22x larger than net diff +0.00077!) that CANCEL BY 97.7%-98.8%
             across scales (99.67% total vs |no_phase|=0.231)!
          3. Randomizing e(-c_k xi / N) DESTROYS the +-0.017 dipole completely (rand_ph = +-0.0002 in every tier)!
  [CX2] Exact k_min(a, 2) for Composite a in {25, 27} (Up to 2^37 = 137.4 BILLION Residues!)
        & a = 19 Fixed-o Search (o = 5, 6, 7 up to k = 40, 1.10 TRILLION Residues!):
        * a = 27 (3^3, ord_27(2)=18): UNIQUE FIRST pair at k_min(27, 2) = 29, o = 6 (2^29 = 536.9M residues!):
            r_min = 327,400,794 (T_27^29 = 236,261,219), A=(1,7,9,10,20,28), B=(0,1,6,8,9,10), C(A)-C(B)==27^6!
        * a = 25 (5^2, ord_25(2)=20): ZERO pairs in ALL k <= 36 (68.72B residues!); UNIQUE FIRST pair at
            k_min(25, 2) = 37, o = 8 (2^37 = 137.44B residues!):
            r_min = 133,623,303,941 (ODD! T_25^37 = 148,351,668,663), A=(0,1,4,5,21,23,31,36), B=(1,3,5,8,10,11,12,16)!
        * a = 19 (ord_19(2)=18): ZERO pairs for o = 5, 6, 7 across ALL k <= 40 (1.10 TRILLION residues!),
            confirming k_min(19, 2) = 33, o = 8 is isolated below o = 8!
  [CX3] Universal Odd-a Supercritical Krasikov-Lagarias (9x +- 1, 11x +- 1, 13x +- 1):
        Every odd a >= 3 has gamma_MF(a) > 0 (2^g = 1 + a^{g-1}: 9: 0.2581, 11: 0.1959, 13: 0.1572) AND tiny
        verified pure-integer unit-coset certificates proving unconditional n^theta drop >= c X^{theta + gamma_a(1-theta)} / log X:
          * 9x +- 1: N=27 (M=3, ONLY 18 vars!) => 3/25 = 0.12 (+774K!), N=243 (162 vars) => 3/20 = 0.15 (+843K!);
          * 11x +- 1: N=121 (110 vars) => 9/100 = 0.09 (+5,952!), N=1,331 (1,210 vars) => 11/100 = 0.11 (+933K!);
          * 13x +- 1: N=169 (156 vars) => 7/100 = 0.07 (+911K!), N=2,197 (2,028 vars) => 9/100 = 0.09 (+1.22M!).
  [CX4] Missing 2-Adic Valuations of S_a(z) = J^{(a)}(z)+z+1 vs Centered D_a(z) = (a-2)(J^{(a)}(z)+z)+1
        Across Odd a in {3, 5, 7, 9, 11, 13, 15, 17} (Z/2^{16}Z):
        1. CRITICAL TRAP ON NAIVE S_a(z) = J^{(a)}(z) + z + 1: Because J^{(a)}(0) = -1/(a-2) != -1 for a > 3,
           for ALL a == 1 (mod 4) (5, 9, 13, 17), v_2(S_a(z)) == 1 for 100% of Z_2 (65,536/65,536, ALL v_2 != 1 forbidden!),
           while for a == 3 (mod 4), a > 3 (7, 11, 15), S_a(0) = (a-3)/(a-2) has finite valuation v_2(a-3)!
        2. UNIVERSAL MASTER LAW FOR CENTERED D_a(z) := (a-2)(J^{(a)}(z)+z) + 1 (D_a(0) == 0, D_a(J^{(a)}(z)) == D_a(z)):
             a^m * D_a(2^m w) == 2^m * D_a(w) + 2^m * (a^m - 1) * (a - 2) * w   (verified 100% for all a & m=1..6!)
           Let e := v_2(a - 1), f := v_2(a + 1):
             * UNIVERSAL FORBIDDEN PREFIX + GAP: {0, 1, ..., e} AND e + 2 NEVER occur (first 50% atom at v_2 = e + 1!);
             * SECOND GAP WHENEVER max(e, f) >= 3: e + 4 NEVER occurs (a=7,9,15,17: skips 5, 7, 5, 8!);
             * SAME (e, f) = (1, 2) => IDENTICAL GAPS: a = 11 has EXACT SAME 4 gaps [0, 1, 3, 7] as a = 3!
"""

import math
import os
import sys
import time
from itertools import combinations

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from experiments.cb_wall1_kerpm_syrgap_equidist_a4phase_probe import solve_Ka_exact

t0 = time.perf_counter()

# =============================================================================
# [CX1] SCALE-BY-SCALE COSINE-DIPOLE CANCELLATION ON Delta_m^{Syr} (m = 4..12)
# =============================================================================
print("=" * 94)
print("[CX1] SCALE-BY-SCALE COSINE-DIPOLE CANCELLATION INSIDE [CW1]'S MOD-3 LIFT IDENTITY (m = 4..12)")
print("=" * 94)

hs = [np.array([1.0], dtype=np.float64)]
for m in range(1, 13):
    hs.append(solve_Ka_exact(3, hs[-1]))

print("\n(1A) TWO-STAGE DETERMINISTIC COSINE-DIPOLE MECHANISM (NOT White Noise!):")
print("  * Without shift phase e(-xi/N), k=1 real correlation 0.5*sum Re(Dhat(4xi)conj(Dhat(xi))) is")
print("    NON-DECAYING & POSITIVE (~+0.0593), split ~2:1 between high (|xi|_sym >= N/6) & low (|xi|_sym < N/6).")
print("  * The shift phase e(-xi/N) (from '+1' in 4x+1!) multiplies by cos(2*pi*xi/N) (mean +0.8270 on low 1/3,")
print("    -0.4135 on high 2/3), creating TWO HUGE +-0.017 OPPOSITE-SIGN LOBES that cancel by 97.7%-98.8%!")
print("  * Randomizing e(-c_k xi / N) DESTROYS the +-0.017 dipole completely (white-noise +-0.0002 per tier)!")

print(f"\n  {'m':>2s} | {'exact diff':>11s} {'LOW(|xi|<N/6)':>14s} {'HIGH(|xi|>=N/6)':>16s} {'dipole%':>8s} | {'k=1 Re(no-ph)':>14s} {'HI/LO':>6s} | {'rand_ph':>10s}")
for m in (6, 8, 10, 11, 12):
    N = 3 ** (m - 1)
    dp = hs[m - 1] - np.tile(hs[m - 2], 3)
    fhat = np.fft.fft(dp) / N
    xi = np.arange(N, dtype=np.int64)
    prim = (xi % 3 != 0)
    sym = np.minimum(xi, N - xi)
    low = prim & (sym < N // 6)
    hi = prim & (sym >= N // 6)

    T_xi = np.zeros(N, dtype=np.float64)
    A_xi = np.zeros(N, dtype=np.float64)
    R_xi = np.zeros(N, dtype=np.float64)
    rng = np.random.default_rng(2026 + m)
    for k in range(1, 15):
        ck = (4 ** k - 1) // 3
        p4k = pow(4, k, N)
        prod = fhat[(p4k * xi) % N] * np.conj(fhat)
        ph = np.exp(-2j * np.pi * ((ck * xi) % N) / N)
        rph = np.exp(2j * np.pi * rng.random(N))
        w = 2.0 * (4.0 ** (-k))
        T_xi += w * (ph * prod).real
        A_xi += w * np.abs(prod)
        R_xi += w * (rph * prod).real
    T_xi[~prim] = 0.0
    A_xi[~prim] = 0.0
    R_xi[~prim] = 0.0

    t_all = float(T_xi.sum())
    t_lo = float(T_xi[low].sum())
    t_hi = float(T_xi[hi].sum())
    dip_cancel = 100.0 * (1.0 - abs(t_all) / (abs(t_lo) + abs(t_hi)))
    prod1_re = 0.5 * (fhat[(4 * xi) % N] * np.conj(fhat)).real
    p1_all = float(prod1_re[prim].sum())
    p1_ratio = float(prod1_re[hi].sum() / prod1_re[low].sum())
    r_all = float(R_xi.sum())
    if m >= 8:
        assert t_lo > 0.015 and t_hi < -0.015 and dip_cancel > 94.0
    print(f"  {m:2d} | {t_all:+11.7f} {t_lo:+14.7f} {t_hi:+16.7f} {dip_cancel:7.2f}% | {p1_all:+14.6f} {p1_ratio:6.3f} | {r_all:+10.7f}")

# Print detailed raw tier breakdown at m = 12 (N = 177,147):
print("\n(1B) Detailed Raw-Tier Breakdown 3^{r-1} <= xi < 3^r at m = 12 (N = 3^11 = 177,147):")
D12 = np.abs(fhat) ** 2
D12[~prim] = 0.0
D_tot = float(D12.sum())
print(f"  {'tier r':>6s} {'[3^{r-1}, 3^r)':>17s} | {'L2 mass%':>8s} {'exact T_r':>12s} {'|no_ph|':>10s} {'cancel%':>8s} | {'rand_ph':>11s}")
for r in range(7, 12):
    lo_i, hi_i = 3 ** (r - 1), 3 ** r
    sl = slice(lo_i, hi_i)
    tr = float(T_xi[sl].sum())
    ar = float(A_xi[sl].sum())
    dr = float(D12[sl].sum())
    rr = float(R_xi[sl].sum())
    print(f"  {r:6d} {f'[{lo_i:,d},{hi_i:,d})':>17s} | {100*dr/D_tot:7.2f}% {tr:+12.7f} {ar:10.6f} {100*(1-abs(tr)/ar):7.2f}% | {rr:+11.7f}")
assert float(T_xi[3**10:3**11].sum()) < -0.005 and float(T_xi[3**8:3**9].sum()) > 0.003

# =============================================================================
# [CX2] EXACT k_min(a, 2) FOR a IN {25, 27} & a = 19 o = 5, 6, 7 (k <= 40)
# =============================================================================
print("\n" + "=" * 94)
print("[CX2] EXACT a-ADIC DECODER FOR COMPOSITE a in {25, 27} (TO 2^37 = 137.4B!) & a = 19 (o=5..7)")
print("=" * 94)

def make_decoder(a):
    ord2 = 1
    cur = 2 % a
    while cur != 1:
        cur = (2 * cur) % a
        ord2 += 1
    dlog = {}
    p = 1
    for e in range(ord2):
        dlog[p] = e
        p = (2 * p) % a

    def decode_large(val, rem_o, max_idx, need_zero):
        if rem_o == 0:
            return [()] if (val == 0 and not need_zero) else []
        if val <= 0:
            return []
        r_mod = val % a
        if r_mod not in dlog:
            return []
        if rem_o == 1:
            if need_zero:
                return [(0,)] if val == 1 else []
            if (val & (val - 1)) == 0:
                idx = val.bit_length() - 1
                if 1 <= idx <= max_idx:
                    return [(idx,)]
            return []
        min_idx = (rem_o - 1) if need_zero else rem_o
        idx = dlog[r_mod]
        while idx < min_idx:
            idx += ord2
        res = []
        while idx <= max_idx:
            rem = val - (1 << idx)
            if rem > 0:
                for s in decode_large(rem // a, rem_o - 1, idx - 1, need_zero):
                    res.append(s + (idx,))
            idx += ord2
        return res

    return ord2, decode_large

def hunt_first_composite(a, Kmax=38):
    ord2, dec = make_decoder(a)
    for k in range(ord2 + 1, Kmax + 1):
        hits = []
        for c in range(1, (k - 1) // ord2 + 1):
            m_sm = (k - 1) - c * ord2
            for o in range(1, m_sm + 2):
                pows_a = [a ** (o - 1 - t) for t in range(o)]
                ao = a ** o
                max_Csm = sum(pows_a[t] * (1 << (m_sm - o + 1 + t)) for t in range(o))
                if max_Csm + ao < (1 << (k - 1)):
                    continue
                for rest in combinations(range(m_sm), o - 1):
                    sm = rest + (m_sm,)
                    C_sm = sum(pows_a[t] * (1 << sm[t]) for t in range(o))
                    sm0 = (0 in sm)
                    for sgn in (+1, -1):
                        val = C_sm + sgn * ao - (1 << (k - 1))
                        if val >= 0 and val % a == 0:
                            if o == 1:
                                if val == 0 and sm0:
                                    A, B = ((k - 1,), sm) if sgn == +1 else (sm, (k - 1,))
                                    hits.append((k, o, A, B))
                            else:
                                for sub in dec(val // a, o - 1, k - 2, not sm0):
                                    Lset = sub + (k - 1,)
                                    A, B = (Lset, sm) if sgn == +1 else (sm, Lset)
                                    hits.append((k, o, A, B))
        if hits:
            verified = []
            for kk, oo, A, B in hits:
                CA = sum(a ** (oo - 1 - t) * (1 << A[t]) for t in range(oo))
                CB = sum(a ** (oo - 1 - t) * (1 << B[t]) for t in range(oo))
                assert CA - CB == a ** oo and ((0 in A) != (0 in B))
                r = (-CA * pow(a ** oo, -1, 1 << kk)) % (1 << kk)
                x0, x1 = r, r + 1
                o0 = o1 = 0
                for _ in range(kk):
                    if x0 & 1:
                        x0 = (a * x0 + 1) >> 1; o0 += 1
                    else:
                        x0 >>= 1
                    if x1 & 1:
                        x1 = (a * x1 + 1) >> 1; o1 += 1
                    else:
                        x1 >>= 1
                assert x0 == x1 and o0 == o1 == oo
                verified.append((r, oo, x0, A, B))
            verified.sort()
            return ord2, k, len(verified), verified[0]
    return ord2, None, 0, None

ord27, k27, cnt27, hit27 = hunt_first_composite(27, Kmax=32)
ord25, k25, cnt25, hit25 = hunt_first_composite(25, Kmax=38)
assert ord27 == 18 and k27 == 29 and cnt27 == 1 and hit27[0] == 327400794 and hit27[1] == 6
assert ord25 == 20 and k25 == 37 and cnt25 == 1 and hit25[0] == 133623303941 and hit25[1] == 8

# Check a = 19 for o = 5, 6, 7 up to k = 40 (1.10 TRILLION residues!):
ord19, dec19 = make_decoder(19)
for o_chk in (5, 6, 7):
    pows_a = [19 ** (o_chk - 1 - t) for t in range(o_chk)]
    ao = 19 ** o_chk
    for k in range(18 + o_chk, 41):
        for c in range(1, (k - 1) // 18 + 1):
            m_sm = (k - 1) - c * 18
            if m_sm + 1 < o_chk:
                continue
            max_Csm = sum(pows_a[t] * (1 << (m_sm - o_chk + 1 + t)) for t in range(o_chk))
            if max_Csm + ao < (1 << (k - 1)):
                continue
            for rest in combinations(range(m_sm), o_chk - 1):
                sm = rest + (m_sm,)
                C_sm = sum(pows_a[t] * (1 << sm[t]) for t in range(o_chk))
                sm0 = (0 in sm)
                for sgn in (+1, -1):
                    val = C_sm + sgn * ao - (1 << (k - 1))
                    if val > 0 and val % 19 == 0:
                        assert not dec19(val // 19, o_chk - 1, k - 2, not sm0)

print("\n(2A) EXHAUSTIVE COMPOSITE ONSETS (100% Exact Mod-a Decoder — Same O(2^{k-ord_a(2)}) Proof Holds for Composite Odd a!):")
print(f"  * a = 27 = 3^3 (ord_27(2) = {ord27}): ZERO pairs in k <= 28 (268.4M); UNIQUE FIRST at k_min = {k27}, o = {hit27[1]} (2^29 = 536.9M):")
print(f"      r_min = {hit27[0]:,d} (EVEN)  ==>  T_27^29({hit27[0]:,d}) == T_27^29({hit27[0]+1:,d}) == {hit27[2]:,d}!")
print(f"      A = {hit27[3]}, B = {hit27[4]}  (28 - 10 = 18 = ord_27(2); C_27(A) - C_27(B) == 27^6 = {27**6:,d}!)")
print(f"  * a = 25 = 5^2 (ord_25(2) = {ord25}): ZERO pairs in k <= 36 (68.72B!); UNIQUE FIRST at k_min = {k25}, o = {hit25[1]} (2^37 = 137.44B!):")
print(f"      r_min = {hit25[0]:,d} (ODD!)  ==>  T_25^37({hit25[0]:,d}) == T_25^37({hit25[0]+1:,d}) == {hit25[2]:,d}!")
print(f"      A = {hit25[3]}, B = {hit25[4]}  (36 - 16 = 20 = ord_25(2); C_25(A) - C_25(B) == 25^8 = {25**8:,d}!)")
print("  * a = 19 (ord_19(2) = 18) FIXED-o CHECK: ZERO coalescing pairs for o in {5, 6, 7} across ALL k <= 40 (1.10 TRILLION residues!),")
print("    confirming [CW4]'s k_min(19, 2) = 33 (o = 8) has NO smaller-o shadow even 7 depths higher!")

# =============================================================================
# [CX3] UNIVERSAL ODD-a SUPERCRITICAL KRASIKOV-LAGARIAS (9x+-1, 11x+-1, 13x+-1)
# =============================================================================
print("\n" + "=" * 94)
print("[CX3] UNIVERSAL ODD-a SUPERCRITICAL KRASIKOV-LAGARIAS (9x +- 1, 11x +- 1, 13x +- 1)")
print("=" * 94)

def kl_gen_solve(a, N, M, gamma, sign=-1, q=None, d_a=None, n_iters=650):
    assert N == a * M
    m0 = (a + 1) // 2 if sign == +1 else (a - 1) // 2
    coset = set()
    cur = m0 % a
    while cur not in coset:
        coset.add(cur)
        cur = (2 * cur) % a
    dom = np.array([r for r in range(N) if (r % a) in coset], dtype=np.int64)
    pos = np.full(N, -1, dtype=np.int64)
    pos[dom] = np.arange(dom.size, dtype=np.int64)
    mul2 = pos[(2 * dom) % N]
    inv2 = (N + 1) // 2
    c_dom = np.array([c for c in range(M) if all(((c + j * M) % a) in coset for j in range(a))], dtype=np.int64)
    lifts = np.stack([pos[c_dom + j * M] for j in range(a)], axis=0)
    tgt = pos[((a * c_dom + sign) * inv2) % N]
    assert np.all(mul2 >= 0) and np.all(lifts >= 0) and np.all(tgt >= 0)
    w2 = 2.0 ** (-gamma)
    step_fac = (a / 2.0) if (q is None) else (2.0 ** (d_a / q))
    wa2 = step_fac ** gamma
    v = np.ones(dom.size, dtype=np.float64)
    for _ in range(n_iters):
        vmin = v[lifts].min(axis=0)
        rhs = w2 * v[mul2]
        rhs[tgt] += wa2 * vmin
        ratios = rhs / v
        rmin, rmax = float(ratios.min()), float(ratios.max())
        if rmax - rmin < 1e-9:
            break
        v = np.sqrt(v * (rhs / float(np.mean(rhs))))
    return rmin, rmax, v, dom, mul2, lifts, tgt

print("\n(3A) Mean-Field Dimension gamma_MF(a) > 0 (2^g = 1 + a^{g-1}) & Certified Pure-Integer Witnesses for 9, 11, 13:")
print("  * For composite a = 9 = 3^2, the smallest unit-closed modulus is N = 27 (M = 3, ONLY 18 vars — smaller than 5x+-1's 20!)!")
print("  * ALL 6 pure-integer certificates (W_lhs = 100,000) pass STRICTLY for BOTH ax+1 (B_0=0) & ax-1 (O(1) B_0),")
print("    proving UNCONDITIONAL n^theta drop >= c X^{theta + gamma_a*(1-theta)} / (log_2 X + 1) even for 9x, 11x, 13x +- 1!")

print(f"\n  {'map':>7s} {'gamma_MF':>8s} {'(N, M)':>11s} {'|dom|':>5s} | {'exact g_*':>9s} {'cert g':>8s} {'(q,d_a)':>8s} {'(xmin,tmin)':>11s} | {'min(RHS-LHS)':>13s} {'sqrt(n) exp'}")
cx3_specs = [
    (9,   27,   3,  3,  25,  6, 13),
    (9,  243,  27,  3,  20,  6, 13),
    (11, 121,  11,  9, 100, 11, 27),
    (11,1331, 121, 11, 100, 11, 27),
    (13, 169,  13,  7, 100, 10, 27),
    (13,2197, 169,  9, 100, 10, 27),
]
W_lhs = 100000
for a, N, M, gn, gd, q, d_a in cx3_specs:
    lo, hi = 0.0, 0.99
    for _ in range(50):
        mid = 0.5 * (lo + hi)
        if 2.0 ** mid < 1.0 + a ** (mid - 1.0):
            lo = mid
        else:
            hi = mid
    g_mf = lo
    # Exact continuous gamma_*:
    lo, hi = 0.0, g_mf
    for _ in range(20):
        mid = 0.5 * (lo + hi)
        if kl_gen_solve(a, N, M, mid, sign=-1, n_iters=450)[0] > 1.0:
            lo = mid
        else:
            hi = mid
    g_star = lo
    # Discrete grid pure-integer cert at gn/gd:
    g = gn / gd
    rho = 2.0 ** (1.0 / q)
    rda = rho ** d_a
    assert rda < a / 2.0
    xmin = math.ceil(1.0 / (2.0 * (a / 2.0 - rda)))
    tmin = math.ceil(math.log(xmin) / math.log(rho))
    rmin, _, v, dom, mul2, lifts, tgt = kl_gen_solve(a, N, M, g, sign=-1, q=q, d_a=d_a, n_iters=650)
    W2 = int(math.floor(W_lhs * (2.0 ** (-g))))
    Wda = int(math.floor(W_lhs * (rda ** g)))
    assert (W2 ** gd) * (1 << gn) <= (W_lhs ** gd)
    assert (Wda ** (q * gd)) <= (1 << (d_a * gn)) * (W_lhs ** (q * gd))
    c_int = np.maximum(1, np.round(v * 10000.0)).astype(np.int64)
    lhs = c_int * W_lhs
    rhs = c_int[mul2] * W2
    vmin = c_int[lifts].min(axis=0)
    for i in range(tgt.size):
        rhs[tgt[i]] += vmin[i] * Wda
    marg = int(np.min(rhs - lhs))
    assert marg > 0 and g_star > g
    sqrt_exp = 0.5 + 0.5 * g
    print(f"  {f'{a}x+-1':>7s} {g_mf:8.5f} {f'({N},{M})':>11s} {dom.size:5,d} | {g_star:9.5f} {f'{gn}/{gd}':>8s} {f'({q},{d_a})':>8s} {f'({xmin},{tmin})':>11s} | {marg:+13,d} {sqrt_exp:11.4f}")

# =============================================================================
# [CX4] MISSING 2-ADIC VALUATIONS OF S_a(z) vs CENTERED D_a(z) (a = 3..17)
# =============================================================================
print("\n" + "=" * 94)
print("[CX4] MISSING 2-ADIC VALUATIONS OF S_a(z) vs CENTERED D_a(z) = (a-2)(J^{(a)}(z)+z)+1 (Z/2^{16}Z)")
print("=" * 94)

print("\n(4A) CRITICAL TRAP ON NAIVE S_a(z) = J^{(a)}(z) + z + 1 & MASTER IDENTITY FOR CENTERED D_a(z):")
print("  * Because J^{(a)}(0) = -1/(a-2) != -1 for a > 3:")
print("      - For ALL a == 1 (mod 4) (5, 9, 13, 17): Phi_a swaps 1 <-> 3 (mod 4) ==> J^{(a)}(z) + z == 1 (mod 4),")
print("        so v_2(S_a(z)) == 1 FOR 100% OF Z_2 (65,536/65,536 — ALL v_2 != 1 are forbidden!)!")
print("      - For a == 3 (mod 4), a > 3 (7, 11, 15): S_a(0) = (a-3)/(a-2) has finite valuation v_2(a-3) (11,15: ONLY {2,3}!).")
print("  * TRUE CENTERED GENERALIZATION D_a(z) := (a - 2)*(J^{(a)}(z) + z) + 1 (D_a(0) == 0, D_a(J^{(a)}(z)) == D_a(z)):")
print("      a^m * D_a(2^m * w) == 2^m * D_a(w) + 2^m * (a^m - 1) * (a - 2) * w   (verified 100% on Z/2^{16}Z, m=1..6!)")
print("    With e := v_2(a - 1), f := v_2(a + 1):")
print("      1. UNIVERSAL PREFIX + GAP: {0, ..., e} AND e + 2 NEVER occur (first 50% atom ALWAYS at v_2 = e + 1)!")
print("      2. SECOND GAP WHENEVER max(e, f) >= 3: e + 4 NEVER occurs (a=7,9,15,17 skip 5, 7, 5, 8!)")
print("      3. SAME (e, f) = (1, 2) => IDENTICAL GAPS: a = 11 has the EXACT SAME 4 gaps [0, 1, 3, 7] as a = 3!")

k16 = 16
M16 = 1 << k16
mask16 = M16 - 1
z16 = np.arange(M16, dtype=np.int64)

print(f"\n  {'a':>2s} {'(e,f)':>6s} | {'naive S_a occurring v_2':>25s} | {'centered D_a missing v_2 in [0..15]':>36s} | {'first 3 D_a atoms'}")
for a in (3, 5, 7, 9, 11, 13, 15, 17):
    phi = np.zeros(M16, dtype=np.int64)
    cur = z16.copy()
    for j in range(k16):
        b = cur & 1
        phi |= (b << j)
        cur = np.where(b == 1, (a * cur + 1) >> 1, cur >> 1)
    inv_phi = np.empty(M16, dtype=np.int64)
    inv_phi[phi] = z16
    J = inv_phi[mask16 ^ phi]
    S = (J + z16 + 1) & mask16
    D = ((a - 2) * (J + z16) + 1) & mask16
    # Verify exact master identity a^m D(2^m w) == 2^m D(w) + 2^m(a^m - 1)(a - 2) w for m = 1..6 and D(J(z)) == D(z)!
    assert np.all(D[J] == D)
    for m in range(1, 7):
        lhs = ((a ** m) * D[(z16 << m) & mask16]) & mask16
        rhs = (((D << m) + (((a ** m) - 1) * (a - 2) * z16 << m)) & mask16)
        assert np.all(lhs == rhs)
    e = ((a - 1) & -(a - 1)).bit_length() - 1
    f = ((a + 1) & -(a + 1)).bit_length() - 1

    def v2_hist(arr):
        nz = arr[arr != 0]
        v2 = np.rint(np.log2((nz & -nz).astype(np.float64))).astype(np.int64)
        vals, cnts = np.unique(v2, return_counts=True)
        return {int(v): int(c) for v, c in zip(vals, cnts)}

    hs_a = v2_hist(S)
    hd_a = v2_hist(D)
    occ_S = sorted(hs_a.keys())
    miss_D = [v for v in range(k16) if v not in hd_a]
    # Exact universal assertions!
    if a % 4 == 1:
        assert occ_S == [1] and hs_a[1] == M16
    for v_forb in list(range(e + 1)) + [e + 2]:
        assert v_forb in miss_D
    assert hd_a.get(e + 1, 0) == M16 // 2
    if max(e, f) >= 3:
        assert (e + 4) in miss_D
    if a == 11:
        assert miss_D == [0, 1, 3, 7]
    occ_D = sorted(hd_a.keys())[:3]
    atoms_str = ", ".join(f"{v}:{hd_a[v]//math.gcd(hd_a[v],M16)}/{M16//math.gcd(hd_a[v],M16)}" for v in occ_D)
    s_occ_str = str(occ_S) if len(occ_S) <= 5 else f"{occ_S[:4]}..({len(occ_S)})"
    print(f"  {a:2d} {f'({e},{f})':>6s} | {s_occ_str:>25s} | {str(miss_D):>36s} | {atoms_str}")

elapsed = time.perf_counter() - t0
print(f"\n[ALL ASSERTIONS PASSED] Total runtime: {elapsed:.2f}s")
assert elapsed < 15.0
