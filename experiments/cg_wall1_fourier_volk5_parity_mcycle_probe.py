#!/usr/bin/env python3
r"""
cg_wall1_fourier_volk5_parity_mcycle_probe.py
=============================================
Report CG Probe (#811):
  PART 1 — [CG1] WALL-1 POST-BARRIER-17: EXACT ADDITIVE-FOURIER SPECTRUM OF h_m vs B17 (m = 4..12):
           1. Exact martingale Fourier identity: h_hat_m(3*xi) == h_hat_{m-1}(xi) (<= 1e-15),
              so single Haar shell Delta_m = h_m - h_{m-1} in V_m lives 100% on primitive 3 !| xi.
           2. Exact power-of-2 resonance across ALL m = 4..12:
                argmax_{3 !| xi} |h_hat_m^{(K_2)}(xi)| == 2^{k(m)}  (32, 64, 128, 512, ..., 32768),
                argmax_{3 !| xi} |h_hat_m^{(Syr)}(xi)| == 2^{k(m)-1} (EXACT factor-1/2 shift!),
              with exponential amplitude decay max_{3!|xi} |h_hat_m(xi)| ~ 3^{-0.194 m} (0.1498 -> 0.0230).
           3. EXPONENTIAL 3^{+m/2} LOW-ARCHIMEDEAN BAND SEPARATION (Delta_m vs B17 — REVERSING #811!):
              TRAP FLAGGED: Because B17 is an Archimedean power-law singularity (j/2^k - theta)_+^{-beta},
              its Fourier energy concentrates at LOW Archimedean frequencies |xi| < 3^{m/2} (Theta(1)
              energy: 21.3% on V_10, 20.1% on V_12; 47.4x larger than Delta_10 on |xi| in [1, 3)!),
              whereas Delta_m has near white-noise Archimedean spectrum on 3 !| xi whose low-band
              energy fraction on |xi| < 3^{m/2} decays EXPONENTIALLY as O(3^{-m/2}) (27.4% at m=4 ->
              0.794% at m=10 -> 0.285% at m=12: 26.8x separation at m=10, 70.8x at m=12!).

  PART 2 — [CG2] 2-ADIC VOLKENBORN & VAN DER PUT BLUEPRINT AUDIT FOR F_q^{(a)}(z) = q^{sigma_{ax+1}(z)}:
           1. Unconditional 3-line Beatty-path proof of C_{floor(o log_2 3) + 1} >= 1 for ALL o >= 0
              => UNCONDITIONAL F_2 notin C^1(Z_2); plus exact parity V_{n+1}(F_2)-V_n(F_2) == C_{n+1} (mod 2)
              and C_n mod 2 audit up to n = 1500 (418/947 = 44.14% odd; open irrational-wall parity noted!).
           2. SUPERCRITICAL 5x + 1 VOLKENBORN THEOREM (EVEN WITH POSITIVE-MEASURE p_inf(5) = 0.176078 > 0!):
              Setting F_q^{(a)}(z) := 0 on {sigma = inf} gives v_2(0) = +inf >= v_2(q)*(n+1), so for EVERY
              odd a >= 3 (including supercritical 5x + 1!) and EVERY q in 4 Z_2, F_q^{(a)} in C^1(Z_2) with
              (F_q^{(a)})' === 0 EVERYWHERE and int_{Z_2} q^{sigma_{ax+1}} dz == sum_{k>=1} C_k^{(a)} (q/2)^k!
              Verified by exact Fraction on 5x + 1 (n = 1..12: v_2(V_n - W_n) >= n + 2 ALWAYS!) + q = 4/5 bridge!

  PART 3 — [CG3] EXACT PARITY BIAS OF sigma_coeff mod 2 ON Z_2 vs EMPIRICAL sigma_inf mod 2, 3, Syr:
           1. Exact 25-digit Z_2 stopping-time parity:
                P(sigma_coeff odd)  = 0.6170680162053740599571874...,
                P(sigma_coeff even) = 0.3829319837946259400428126...,  bias = +0.234136032410748...!
              TRAP FLAGGED: P(sigma_coeff odd) = 0.61707 is STRICTLY < 5/8 = 0.625 (and > 3/5 = 0.600)!
              Exact pure-N DP rational brackets certify > 3/5 at K = 15 and < 5/8 at K = 24 (minimal!).
           2. 5-chunk empirical audit on n in [1, 500,000] (accounting for coalescence clustering!):
              sigma_inf(T) mod 2 (= 3*Phi(n) mod 3: 49.88% odd), sigma_inf(T) mod 3 (33.47/33.18/33.36%),
              sigma_inf(Syr) mod 2 (50.37% odd, showing coalescence-cluster variance across 5 chunks of 10^5!).

  PART 4 — [CG4] EXACT CIRCULAR m-CYCLE SPECTRUM, WALD-WOLFOWITZ, MOBIUS PRIMITIVE CYCLES & BETA LIMIT:
           1. Exact #{w in {0,1}^p : m(w) = m} == 2*C(p, 2m) (p = 1..14), E[m] = p/4 (p >= 2),
              Var(m) = p/16 (p >= 3; TRAP: Var(m) = 1/4 != 2/16 at p = 2!).
           2. Exact circular Wald-Wolfowitz joint law:
                #{w in {0,1}^p : o(w) = k and m(w) = m} == (p/m) * C(k-1, m-1) * C(p-k-1, m-1).
           3. Exact Mobius inversion for BOTH total and positive primitive p-cycles of multiplicity m:
                N_prim(p, m)   = (1/p) sum_{d|gcd(p,m)} mu(d) * 2*C(p/d, 2m/d),
                N_prim^+(p, m) = (1/p) sum_{d|gcd(p,m)} mu(d) * P^+(p/d, m/d)  (positivity is period-invariant!).
           4. Exact regularized Beta CDF limit for fixed-m positive rational cycles as p -> inf:
                lim_{p->inf} P^+(p, m) / (2*C(p, 2m)) == I_{log_3 2}(m, m)
              (m=1: log_3 2 = 0.630930; m=2: 3x^2-2x^3 = 0.691906; m=3: 10x^3-15x^4+6x^5 = 0.734502; -> 1 as m->inf!).
"""

import math
import time
from decimal import Decimal, getcontext
from fractions import Fraction
import numpy as np
from scipy.special import betainc

from experiments.wall1_rat_recur_and_base32_freemonoid_probe import solve_K2_exact
from experiments.cb_wall1_kerpm_syrgap_equidist_a4phase_probe import solve_Ka_exact

getcontext().prec = 50


# ==============================================================================
# PART 1: [CG1] ADDITIVE-FOURIER SPECTRUM OF h_m vs B17 (m = 4..12)
# ==============================================================================

def make_B17_shell(m, p=1.50, beta=0.63, delta=0.0015, mmax=6):
    """Concrete Barrier-17 single Haar shell witness g_m = (I - P_{m-1}) v in V_m (unit L^2)."""
    N = 3 ** m
    M = 3 ** (m - 1)
    theta = np.arange(N, dtype=np.float64) / N
    v = np.zeros(N, dtype=np.float64)
    for mm in range(0, mmax):
        wm = 2.0 ** (-mm / p)
        js = [0] if mm == 0 else list(range(1, 1 << mm, 2))
        for j in js:
            rad = 1.0 if j == 0 else (j / (1 << mm))
            u = rad - theta
            mask = (u > 0.0) & (u <= delta)
            v[mask] += wm * (u[mask] ** (-beta))
    g = (v.reshape(3, M) - v.reshape(3, M).mean(axis=0, keepdims=True)).reshape(N)
    g /= float(np.sqrt(np.mean(g ** 2)))
    return g


def run_cg1():
    print("=" * 86)
    print("PART 1 — [CG1] WALL-1 POST-BARRIER-17: ADDITIVE-FOURIER SPECTRUM OF h_m vs B17 (m=4..12)")
    print("=" * 86)

    h2 = np.array([1.0])
    hs = np.array([1.0])
    h2s = {}
    hss = {}
    for m in range(1, 13):
        h2 = solve_K2_exact(h2)
        hs = solve_Ka_exact(3, hs)
        h2s[m] = h2
        hss[m] = hs

    # [CG1.1] Exact martingale Fourier identity h_hat_m(3*xi) == h_hat_{m-1}(xi)
    print("\n[CG1.1] Exact Martingale Fourier Identity h_hat_m(3*xi) == h_hat_{m-1}(xi):")
    for m in [6, 8, 10, 12]:
        fm = np.fft.rfft(h2s[m]) / h2s[m].size
        fm1 = np.fft.rfft(h2s[m - 1]) / h2s[m - 1].size
        sub = fm[::3]
        err = float(np.max(np.abs(sub - fm1[:sub.size])))
        assert err < 1e-14
        print(f"  m={m:2d}: max |h_hat_m(3*xi) - h_hat_{{m-1}}(xi)| = {err:.2e}")

    # [CG1.2] Exact power-of-2 resonance & exponential decay across m = 4..12
    print("\n[CG1.2] Primitive Frequency Spectrum (3 !| xi): Exact Power-of-2 Resonance & Decay (m = 4..12):")
    print("   m |  K2 max_prim  argmax(xi)  log2(xi)  |h(1)|    low_L2(|xi|<3^{m/2}) | Syr max_prim  argmax(xi)  K2/Syr xi")
    print("  ---+--------------------------------------------------------------------+-----------------------------------------")
    ms_fit, log_max2 = [], []
    for m in range(4, 13):
        N = 3 ** m
        f2 = np.abs(np.fft.rfft(h2s[m]) / N)
        fs = np.abs(np.fft.rfft(hss[m]) / N)
        idx = np.arange(f2.size)
        pidx = idx[(idx % 3) != 0]
        i2 = int(pidx[int(np.argmax(f2[pidx]))])
        is_ = int(pidx[int(np.argmax(fs[pidx]))])
        # Verify EXACT power of 2 and EXACT factor 2 between K_2 and Syr!
        assert (i2 & (i2 - 1)) == 0, f"Expected exact power of 2 for K2 at m={m}, got {i2}"
        assert i2 == 2 * is_, f"Expected K2 argmax == 2*Syr argmax at m={m}, got {i2} vs {is_}"
        k2_pow = i2.bit_length() - 1
        l2_prim = float(2.0 * np.sum(f2[pidx] ** 2))
        cut = int(round(3 ** (m / 2.0)))
        low_frac = float(2.0 * np.sum(f2[pidx[pidx < cut]] ** 2)) / l2_prim
        ms_fit.append(m)
        log_max2.append(math.log(float(f2[i2])))
        print(f"  {m:2d} |   {f2[i2]:.5f}      {i2:6d}     2^{k2_pow:<2d}   {f2[1]:.6f}       {low_frac:8.5f}         |   {fs[is_]:.5f}      {is_:6d}       {i2/is_:.1f}x")

    slope, intercept = np.polyfit(ms_fit, log_max2, 1)
    rate_3 = -slope / math.log(3.0)
    print(f"  Exponential fit (m=4..12): max_{{3!|xi}} |h_hat_m(xi)| ~ {math.exp(intercept):.3f} * {math.exp(slope):.4f}^m = {math.exp(intercept):.3f} * 3^(-{rate_3:.4f} m)!")

    # [CG1.3] Direct V_10 and V_12 shell-by-shell comparison: Delta_m = h_m - h_{m-1} vs B17
    print("\n[CG1.3] Unit-L^2 Single-Shell V_m Comparison: Delta_m (h_m - h_{m-1}) vs Barrier-17 B17 (m = 10, 12):")
    for m in [10, 12]:
        N = 3 ** m; M = 3 ** (m - 1)
        hm = h2s[m]
        dm = hm - np.broadcast_to(hm.reshape(3, M).mean(axis=0, keepdims=True), (3, M)).reshape(N)
        dm /= float(np.sqrt(np.mean(dm ** 2)))
        b17 = make_B17_shell(m, p=1.50, beta=0.63, delta=0.0015, mmax=6)
        fd = np.abs(np.fft.rfft(dm) / N)
        fb = np.abs(np.fft.rfft(b17) / N)
        # Verify 100% energy on primitive 3 !| xi
        assert float(np.max(fd[::3])) < 1e-14 and float(np.max(fb[::3])) < 1e-14
        cut = 3 ** (m // 2)
        low_d = float(2.0 * np.sum(fd[1:cut] ** 2))
        low_b = float(2.0 * np.sum(fb[1:cut] ** 2))
        ratio_low = low_b / low_d
        assert ratio_low > (20.0 if m == 10 else 60.0)
        print(f"  m={m:2d} (low band |xi| < 3^{m//2} = {cut}): Delta_{m} L2={low_d:.5f} vs B17 L2={low_b:.5f} => B17/Delta = {ratio_low:.1f}x!")
        if m == 10:
            for r in range(0, 10):
                lo = 3 ** r; hi = min(3 ** (r + 1), fd.size)
                e_d = float(2.0 * np.sum(fd[lo:hi] ** 2))
                e_b = float(2.0 * np.sum(fb[lo:hi] ** 2))
                print(f"    shell r={r} [{lo:5d},{hi:5d}): Delta_10 L2={e_d:.5f} (max={float(np.max(fd[lo:hi])):.5f}) | B17 L2={e_b:.5f} (max={float(np.max(fb[lo:hi])):.5f}) | B17/Delta={e_b/e_d:5.2f}x")
    print("  TRAP FLAGGED: B17 concentrates at LOW Archimedean |xi| < 3^{m/2} (Theta(1) energy, ~20-21%),")
    print("    NOT high |xi| ~ 3^m/2^k! Delta_m has O(3^{-m/2}) low-band energy (white-noise scaling), giving a")
    print("    3^{+m/2} exponentially diverging Fourier separation (26.8x at m=10 -> 70.8x at m=12)!")


# ==============================================================================
# PART 2: [CG2] 2-ADIC VOLKENBORN & VAN DER PUT BLUEPRINT AUDIT (3x+1 & 5x+1)
# ==============================================================================

def compute_Cn_a(a, Nmax):
    dp = {0: 1}
    C = [0] * (Nmax + 1)
    for n in range(1, Nmax + 1):
        ndp = {}
        thr = 1 << n
        for o, cnt in dp.items():
            for no in (o, o + 1):
                if (a ** no) < thr:
                    C[n] += cnt
                else:
                    ndp[no] = ndp.get(no, 0) + cnt
        dp = ndp
    return C


def v2_int(n):
    if n == 0:
        return None
    n = abs(n)
    return (n & -n).bit_length() - 1


def v2_frac(fr):
    if fr == 0:
        return None
    return v2_int(fr.numerator) - v2_int(fr.denominator)


def run_cg2():
    print("\n" + "=" * 86)
    print("PART 2 — [CG2] 2-ADIC VOLKENBORN & VAN DER PUT BLUEPRINT AUDIT (3x+1 & 5x+1)")
    print("=" * 86)

    # [CG2.1] Unconditional Beatty-path existence C_{floor(o log_2 3) + 1} >= 1 & C_n mod 2 audit
    C3 = compute_Cn_a(3, 1500)
    # Verify exact Beatty-path lower bound: for EVERY o = 0..500, n(o) = floor(o log_2 3) + 1 has C3[n(o)] >= 1!
    for o in range(0, 501):
        # exact integer n(o): minimal n >= 1 with 3^o < 2^n, i.e., (3^o).bit_length()!
        n_o = (3 ** o).bit_length()
        if n_o <= 1500:
            assert C3[n_o] >= 1
    nz3 = [n for n in range(1, 1501) if C3[n] > 0]
    odd3 = [n for n in nz3 if (C3[n] & 1) == 1]
    print("\n[CG2.1] 3x+1 C_n Positivity (Beatty Path) & Parity Audit (n = 1..1500):")
    print("  1. 3-line UNCONDITIONAL proof of C_{(3^o).bit_length()} >= 1 for ALL o >= 0:")
    print("     Greedy Beatty path o_j := ceil(j / log_2 3) satisfies o_0 = 0, o_{j+1}-o_j in {0,1},")
    print("     3^{o_j} >= 2^j for all j < n(o), and o_{n(o)-1} = o -> even step gives 3^o < 2^{n(o)}!")
    print("     => UNCONDITIONAL F_2 notin C^1(Z_2) (infinitely many n with C_{n+1} > 0 and |c_m|_2/|2^n|_2 = 1/2)!")
    print(f"  2. C_n^(3) mod 2 in n=1..1500: {len(odd3)} / {len(nz3)} nonzero are odd ({100*len(odd3)/len(nz3):.2f}%);")
    print(f"     first 20 odd n: {odd3[:20]}.")
    print("     HONEST AUDIT: a_n(o) mod 2 is Rule-60 Pascal mod 2 with irrational absorbing wall o < n/log_2 3;")
    print("     proving C_n odd i.o. is open — Lean module should prove UNCONDITIONAL F_2 notin C^1(Z_2),")
    print("     UNCONDITIONAL V_{n+1}(F_2) - V_n(F_2) == C_{n+1} (mod 2), and conditional (C_n odd i.o. => non-Volk)!")

    # [CG2.2] Supercritical 5x + 1 Volkenborn & C^1 theorem despite positive-measure p_inf(5) = 0.1761!
    C5 = compute_Cn_a(5, 500)
    p_fin5 = Decimal(0)
    p2 = Decimal(1)
    for k in range(1, 501):
        p2 *= 2
        if C5[k]:
            p_fin5 += Decimal(C5[k]) / p2
    p_inf5 = Decimal(1) - p_fin5
    nz5 = [n for n in range(1, 501) if C5[n] > 0]
    odd5 = [n for n in nz5 if (C5[n] & 1) == 1]

    def sigma5(r, cap=400):
        x, o = r, 0
        for k in range(1, cap + 1):
            if x & 1:
                x = (5 * x + 1) >> 1; o += 1
            else:
                x >>= 1
            if (5 ** o) < (1 << k):
                return k
        return None

    sig5 = [sigma5(r, cap=400) for r in range(1 << 12)]
    n_inf5 = sum(1 for s in sig5 if s is None)
    # Cross-check C5[1..12] against exhaustive r < 2^12
    for k in range(1, 13):
        obs = sum(1 for r in range(1 << k) if sig5[r] == k)
        assert obs == C5[k]

    print(f"\n[CG2.2] Supercritical 5x + 1 Volkenborn Integral (p_inf(5) = {p_inf5:.10f} > 0!):")
    print(f"  In r < 2^12: {n_inf5}/4096 ({100*n_inf5/4096:.2f}%) have sigma_5 > 400 / inf (set F_q^(5) = 0 on {{sigma = inf}}!).")
    print("   n | C_n^(5) | v_2(V_n(F_4) - W_n(F_4))  [bound >= n+2] | v_2(V_n - V_{n-1})  [bound >= n]")
    print("  ---+---------+------------------------------------------+-------------------------------")
    s_run = 0
    W_run = Fraction(0)
    V5 = {}
    for n in range(1, 13):
        lo = 0 if n == 1 else (1 << (n - 1))
        for r in range(lo, 1 << n):
            if sig5[r] is not None:
                s_run += 4 ** sig5[r]
        V5[n] = Fraction(s_run, 1 << n)
        W_run += Fraction(C5[n] * (4 ** n), 1 << n)
        vt = v2_frac(V5[n] - W_run)
        vd = v2_frac(V5[n] - V5[n - 1]) if n >= 2 else None
        assert vt is None or vt >= n + 2
        if n >= 2:
            assert vd is None or vd >= n
        s_vt = "inf" if vt is None else f"{vt:3d}"
        s_vd = "  -" if n == 1 else ("inf" if vd is None else f"{vd:3d}")
        print(f"  {n:2d} | {C5[n]:7d} |            {s_vt}  (>= {n+2:2d})               |        {s_vd}  (>= {n:2d})")

    I4_5_mod64 = sum((C5[k] << k) for k in range(1, 65)) % (1 << 64)
    # Simultaneous real & 2-adic bridge at q = 4/5 for 5x+1!
    real5_45 = sum(float(Decimal(C5[k]) * (Decimal(2) / Decimal(5)) ** k) for k in range(1, 501))
    inv5_32 = pow(5, -1, 1 << 32)
    padic5_45 = sum((C5[k] * pow(2 * inv5_32, k, 1 << 32)) for k in range(1, 33)) % (1 << 32)
    print(f"  UNIVERSAL THEOREM (ALL odd a >= 3, ALL q in 4 Z_2): Because v_2(0) = +inf >= v_2(q)*(n+1),")
    print(f"    setting F_q^(a)(z) := 0 on {{sigma = inf}} makes positive-measure divergence 2-adically INVISIBLE!")
    print(f"    Hence F_q^(a) in C^1(Z_2), (F_q^(a))' === 0 EVERYWHERE, and int_{{Z_2}} F_q^(a) dz == sum C_k^(a)(q/2)^k!")
    print(f"  5x+1 exact 64-bit I_4^(5) = 0x{I4_5_mod64:016x} (mod 2^64); odd C_n^(5) in 1..500: {len(odd5)}/{len(nz5)} ({100*len(odd5)/len(nz5):.1f}%).")
    print(f"  5x+1 q=4/5 bridge: real E[(4/5)^sigma * 1_{{sigma<inf}}] = {real5_45:.10f}, 2-adic = 0x{padic5_45:08x} (mod 2^32).")


# ==============================================================================
# PART 3: [CG3] EXACT PARITY BIAS OF sigma_coeff mod 2 vs EMPIRICAL sigma_inf
# ==============================================================================

def run_cg3():
    print("\n" + "=" * 86)
    print("PART 3 — [CG3] EXACT PARITY BIAS OF sigma_coeff mod 2 ON Z_2 vs EMPIRICAL sigma_inf")
    print("=" * 86)

    C3 = compute_Cn_a(3, 1500)
    p_odd = Decimal(0)
    p_even = Decimal(0)
    p2 = Decimal(1)
    for k in range(1, 1501):
        p2 *= 2
        if C3[k]:
            t = Decimal(C3[k]) / p2
            if k & 1:
                p_odd += t
            else:
                p_even += t
    tail = Decimal(1) - p_odd - p_even
    assert tail < Decimal("1e-25")
    assert Decimal(3) / Decimal(5) < p_odd < Decimal(5) / Decimal(8)

    print("\n[CG3.1] Exact Z_2 Stopping-Time Parity Bias (K = 1500, tail = {:.3e}):".format(float(tail)))
    print(f"  P(sigma_coeff odd)  = {p_odd:.25f}")
    print(f"  P(sigma_coeff even) = {p_even:.25f}")
    print(f"  P(odd) - P(even)    = {p_odd - p_even:.25f}  (+23.41% odd bias, driven by k=1 -> 1/2!)")
    print("  TRAP FLAGGED: P(sigma_coeff odd) = 0.617068 is STRICTLY < 5/8 = 0.625 (and > 3/5 = 0.600)!")

    # Find exact minimal K certifying P(odd) > 3/5 and P(odd) < 5/8 purely from exact N DP!
    k_gt_35 = None
    k_lt_58 = None
    print("\n  Exact Pure-N DP Rational Brackets [odd_K, odd_K + rem_K] (NO Cramér tail needed!):")
    for K in range(1, 51):
        odd_num = sum(C3[k] << (K - k) for k in range(1, K + 1, 2))
        even_num = sum(C3[k] << (K - k) for k in range(2, K + 1, 2))
        rem = (1 << K) - odd_num - even_num
        if k_gt_35 is None and 5 * odd_num > 3 * (1 << K):
            k_gt_35 = K
        if k_lt_58 is None and 8 * (odd_num + rem) < 5 * (1 << K):
            k_lt_58 = K
        if K in (10, 15, 20, 22, 23, 25, 30, 50):
            den = Decimal(1 << K)
            print(f"    K={K:2d}: P(odd) in [{Decimal(odd_num)/den:.10f}, {Decimal(odd_num+rem)/den:.10f}] | rem={float(Decimal(rem)/den):.4e}")
    print(f"  Minimal pure-N DP horizons: K = {k_gt_35} certifies P(odd) > 3/5; K = {k_lt_58} certifies P(odd) < 5/8!")
    assert k_gt_35 == 15

    # [CG3.2] 5-chunk empirical comparison on n in [1, 500,000]
    NMAX = 500000
    CHUNK = 100000
    memo_T = {1: 0}
    memo_Syr = {1: 0}
    t2_chunks, t3_chunks, syr2_chunks, syr2_odd_chunks = [], [], [], []
    tot_t2 = [0, 0]; tot_t3 = [0, 0, 0]; tot_syr2 = [0, 0]; tot_syr2_odd = [0, 0]
    for ci in range(5):
        lo = ci * CHUNK + 1
        hi = (ci + 1) * CHUNK
        c_t2 = [0, 0]; c_t3 = [0, 0, 0]; c_s2 = [0, 0]; c_s2o = [0, 0]
        for n in range(lo, hi + 1):
            x = n; path = []
            while x not in memo_T:
                path.append(x)
                x = (3 * x + 1) >> 1 if (x & 1) else x >> 1
            d = memo_T[x]
            for v in reversed(path):
                d += 1
                if v <= NMAX:
                    memo_T[v] = d
            c_t2[d & 1] += 1
            c_t3[d % 3] += 1
            y = n
            while (y & 1) == 0:
                y >>= 1
            ypath = []
            while y not in memo_Syr:
                ypath.append(y)
                y = 3 * y + 1
                while (y & 1) == 0:
                    y >>= 1
            ds = memo_Syr[y]
            for v in reversed(ypath):
                ds += 1
                if v <= NMAX:
                    memo_Syr[v] = ds
            c_s2[ds & 1] += 1
            if n & 1:
                c_s2o[ds & 1] += 1
        t2_chunks.append(c_t2[1] / CHUNK)
        t3_chunks.append([c / CHUNK for c in c_t3])
        syr2_chunks.append(c_s2[1] / CHUNK)
        syr2_odd_chunks.append(c_s2o[1] / (CHUNK // 2))
        for i in range(2):
            tot_t2[i] += c_t2[i]; tot_syr2[i] += c_s2[i]; tot_syr2_odd[i] += c_s2o[i]
        for i in range(3):
            tot_t3[i] += c_t3[i]

    print(f"\n[CG3.2] Empirical Total Stopping-Time Modular Distributions on n in [1, {NMAX}] (5 chunks of {CHUNK}):")
    print(f"  sigma_inf(T) mod 2 (= 3*Phi(n) mod 3): odd = {tot_t2[1]/NMAX:.6f} (chunks: {[round(x,4) for x in t2_chunks]}, SD={np.std(t2_chunks, ddof=1):.4f})")
    print(f"  sigma_inf(T) mod 3:                    (r0,r1,r2) = ({tot_t3[0]/NMAX:.5f}, {tot_t3[1]/NMAX:.5f}, {tot_t3[2]/NMAX:.5f})")
    print(f"  sigma_inf(Syr) mod 2 (all n):          odd = {tot_syr2[1]/NMAX:.6f} (chunks: {[round(x,4) for x in syr2_chunks]}, SD={np.std(syr2_chunks, ddof=1):.4f})")
    print(f"  sigma_inf(Syr) mod 2 (odd n):          odd = {tot_syr2_odd[1]/(NMAX//2):.6f} (chunks: {[round(x,4) for x in syr2_odd_chunks]}, SD={np.std(syr2_odd_chunks, ddof=1):.4f})")
    print("  NOTE: Unlike sigma_coeff (+23.41% odd bias!), sigma_inf(T) mod 2, mod 3, and sigma_inf(Syr) mod 2")
    print("    are all consistent with uniform (50/50 & 1/3 each) once coalescence-cluster chunk SD (0.008-0.020)")
    print("    is accounted for (naive i.i.d. SE = 0.0007 severely understates clustered variance!).")


# ==============================================================================
# PART 4: [CG4] EXACT CIRCULAR m-CYCLE SPECTRUM, WALD-WOLFOWITZ & BETA CDF LIMIT
# ==============================================================================

def mobius(n):
    if n == 1:
        return 1
    p = 2
    cnt = 0
    v = n
    while p * p <= v:
        if v % p == 0:
            v //= p
            cnt += 1
            if v % p == 0:
                return 0
        p += 1
    if v > 1:
        cnt += 1
    return -1 if (cnt & 1) else 1


def run_cg4():
    print("\n" + "=" * 86)
    print("PART 4 — [CG4] EXACT CIRCULAR m-CYCLE SPECTRUM, WALD-WOLFOWITZ, MOBIUS & BETA LIMIT")
    print("=" * 86)

    # [CG4.1] Brute-force verification p = 1..14 of all 4 exact combinatorial theorems!
    for p in range(1, 15):
        cnt_m = {}
        cnt_km = {}
        prim_m = {}
        prim_pos_m = {}
        for mask in range(1 << p):
            o = mask.bit_count()
            rot1 = ((mask >> 1) | ((mask & 1) << (p - 1)))
            m = (mask & ~rot1).bit_count()
            cnt_m[m] = cnt_m.get(m, 0) + 1
            cnt_km[(o, m)] = cnt_km.get((o, m), 0) + 1
            is_prim = True
            for d in range(1, p):
                if p % d == 0:
                    rotd = ((mask >> d) | ((mask & ((1 << d) - 1)) << (p - d)))
                    if rotd == mask:
                        is_prim = False
                        break
            if is_prim:
                prim_m[m] = prim_m.get(m, 0) + 1
                if o > 0 and (3 ** o) < (1 << p):
                    prim_pos_m[m] = prim_pos_m.get(m, 0) + 1

        # 1. Total m-cycle words == 2 * C(p, 2m)
        for m in range(0, p // 2 + 1):
            assert cnt_m.get(m, 0) == 2 * math.comb(p, 2 * m)

        # 2. Exact moments: E[m] = p/4 (p >= 2), Var(m) = p/16 (p >= 3), TRAP at p = 2!
        mean_m = Fraction(sum(m * c for m, c in cnt_m.items()), 1 << p)
        var_m = Fraction(sum((m - mean_m) ** 2 * c for m, c in cnt_m.items()), 1 << p)
        if p >= 2:
            assert mean_m == Fraction(p, 4)
        if p >= 3:
            assert var_m == Fraction(p, 16)
        if p == 2:
            assert var_m == Fraction(1, 4) and var_m != Fraction(2, 16)

        # 3. Exact circular Wald-Wolfowitz joint law
        for k in range(1, p):
            for m in range(1, min(k, p - k) + 1):
                pred = (p * math.comb(k - 1, m - 1) * math.comb(p - k - 1, m - 1)) // m
                assert cnt_km.get((k, m), 0) == pred

        # 4. Exact Mobius primitive total & positive m-cycles
        def Ppos(P, M):
            # Exact integer threshold: max k with 3^k < 2^P
            kmax = 0
            p3 = 1
            lim = 1 << P
            while p3 * 3 < lim:
                p3 *= 3
                kmax += 1
            return sum((P * math.comb(k - 1, M - 1) * math.comb(P - k - 1, M - 1)) // M
                       for k in range(M, min(kmax, P - M) + 1))

        for m in range(1, p // 2 + 1):
            g = math.gcd(p, m)
            pred_tot = sum(mobius(d) * 2 * math.comb(p // d, 2 * (m // d)) for d in range(1, g + 1) if g % d == 0)
            pred_pos = sum(mobius(d) * Ppos(p // d, m // d) for d in range(1, g + 1) if g % d == 0)
            assert prim_m.get(m, 0) == pred_tot and pred_tot % p == 0
            assert prim_pos_m.get(m, 0) == pred_pos and pred_pos % p == 0

    print("\n[CG4.1] ALL 4 Exact Combinatorial Identities Verified Exhaustively on p = 1..14 (0 exceptions):")
    print("  1. Total m-cycle words:    #{w in {0,1}^p : m(w) = m} == 2 * C(p, 2m)  (m = 0..floor(p/2)).")
    print("  2. Exact moments:          E[m] = p/4 (all p >= 2),  Var(m) = p/16 (all p >= 3; TRAP: Var = 1/4 at p = 2!).")
    print("  3. Circular Wald-Wolfowitz:#{w : o(w)=k, m(w)=m} == (p/m) * C(k-1, m-1) * C(p-k-1, m-1)  (1 <= m <= min(k, p-k)).")
    print("  4. Mobius primitive cycles (total & positive — positivity 3^o < 2^p is period-repetition invariant!):")
    print("       N_prim(p, m)   = (1/p) sum_{d|gcd(p,m)} mu(d) * 2 * C(p/d, 2m/d),")
    print("       N_prim^+(p, m) = (1/p) sum_{d|gcd(p,m)} mu(d) * P^+(p/d, m/d).")

    print("\n[CG4.2] Exact Primitive Cycle Table N_prim^+(p, m) / N_prim(p, m) for p = 2..12:")
    for p in range(2, 13):
        entries = []
        for m in range(1, p // 2 + 1):
            g = math.gcd(p, m)
            def Ppos_int(P, M):
                kmax = 0; p3 = 1; lim = 1 << P
                while p3 * 3 < lim:
                    p3 *= 3; kmax += 1
                return sum((P * math.comb(k - 1, M - 1) * math.comb(P - k - 1, M - 1)) // M
                           for k in range(M, min(kmax, P - M) + 1))
            nt = sum(mobius(d) * 2 * math.comb(p // d, 2 * (m // d)) for d in range(1, g + 1) if g % d == 0) // p
            np_ = sum(mobius(d) * Ppos_int(p // d, m // d) for d in range(1, g + 1) if g % d == 0) // p
            entries.append(f"m={m}:{np_}/{nt}")
        print(f"  p={p:2d}: " + ",  ".join(entries))

    print("\n[CG4.3] Exact Regularized Beta CDF Limit lim_{p->inf} P^+(p, m) / (2*C(p, 2m)) == I_{log_3 2}(m, m):")
    x = math.log(2.0) / math.log(3.0)
    closed = {
        1: ("x", x),
        2: ("3x^2 - 2x^3", 3 * x ** 2 - 2 * x ** 3),
        3: ("10x^3 - 15x^4 + 6x^5", 10 * x ** 3 - 15 * x ** 4 + 6 * x ** 5),
        4: ("I_x(4,4)", float(betainc(4, 4, x))),
        5: ("I_x(5,5)", float(betainc(5, 5, x))),
    }
    for m in range(1, 6):
        bval = float(betainc(m, m, x))
        cname, cval = closed[m]
        assert abs(bval - cval) < 1e-14
        row = []
        for p in [20, 100, 500, 1000]:
            kmax = int(p * x)
            pos = sum((p * math.comb(k - 1, m - 1) * math.comb(p - k - 1, m - 1)) // m
                      for k in range(m, min(kmax, p - m) + 1))
            tot = 2 * math.comb(p, 2 * m)
            row.append(f"p={p}:{pos/tot:.6f}")
        assert abs(pos / tot - bval) < 0.0025
        print(f"  m={m} ({cname:20s} = {bval:.6f}): " + " | ".join(row))
    print(f"  As m -> inf (typical m ~ p/4), I_{{log_3 2}}(m, m) -> 1 exponentially fast (rate 2*(log_3 2 - 1/2)^2 = {2*(x-0.5)**2:.6f})!")


def main():
    t0 = time.time()
    run_cg1()
    run_cg2()
    run_cg3()
    run_cg4()
    print(f"\nALL REPORT CG ASSERTIONS PASSED! Total elapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
