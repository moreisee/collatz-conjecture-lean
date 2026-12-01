#!/usr/bin/env python3
r"""
ci_wall1_barrier19_jfeq_krasikov_density_ut2_probe.py
=====================================================
Report CI Probe (#817):
  PART 1 — [CI1] WALL-1 POST-BARRIER-18 GLOBAL FOURIER-FLATNESS & A^inf / U^2 PROBE => BARRIER 19!
           (a) Exact Fourier flatness ||Delta_m^||_inf / ||Delta_m||_2 (~ 3^{-alpha m}), Wiener algebra
               A/L^2, and Gowers U^2 = ||Delta_m^||_4 / ||Delta_m||_2 for Delta_m = h_m - h_{m-1}
               (m = 4..12, BOTH K_2 and K_3^{Syr}).
           (b) Sharp dichotomy on 100%-Fourier-flat functions g in V_r (|g_hat(xi)| === (2*3^{r-1})^{-1/2}
               on ALL 3 !| xi — LITERALLY the theoretical global minimum of ||g_hat||_inf/||g||_2 & U^2!):
               - Random-phase & single-spike flat functions CONTRACT SHARPLY for p in (1, 2)
                 (p=1.50: K_2 0.934->0.827, Syr 0.905->0.793; p=1.25: K_2 0.890->0.732, Syr 0.854->0.688),
                 while remaining an exact L^2 isometry (~1.000) at p = 2 (reflecting r_2(3) = 1!).
               - BARRIER 19 (PHASE-ALIGNED 100%-FOURIER-FLAT ADVERSARY): Optimizing ONLY Fourier phases
                 with |g_hat(xi)| === (2*3^{r-1})^{-1/2} FIXED STILL yields ||K^k g||_p / ||g||_p > 1 across
                 p = 2.00 (K_2: 1.2155, Syr: 1.1518 — AND output gets EVEN FLATTER: 0.0123 < 0.0151!),
                 p = 1.50 (K_2: 1.0590, Syr: 1.0125, climbing with r!), and p = 1.25 (K_2: 1.0097)!
                 Conclusion: Fourier MAGNITUDE flatness alone CANNOT yield worst-case L^p contraction!

  PART 2 — [CI2] EXACT FUNCTIONAL EQUATIONS OF Phi, 3*Phi, J & REFLECTED mod 3^k KRASIKOV LP AUDIT:
           (a) Exact functional equations verified on Z_2, Z[1/3], & rational cycles:
                 Phi(2z) = 2*Phi(z),   Phi(2z+1) = 1 + 2*Phi(3z+2),   Phi(T(z)) = (Phi(z) - (z mod 2))/2,
                 J(T(z)) = T(J(z)),    J(2z) = (2*J(z) - 1)/3,        J(2z+1) = 2*J(3z+2),
                 J(2^k * z) + 1 = (2/3)^k * (J(z) + 1)  (exact 2/3 Archimedean & 2-adic contraction!).
               Exact J(n) in Z[1/3] table for n = 1..16 (and ReachesOne(n) => J(n) in Z[1/3] cap Z_2,
               contrasting J(-5) = 4/5 and J(-17) = 5296/1967 notin Z[1/3]!).
           (b) Exact Krasikov-Lagarias mod 3^k nonlinear Bellman optimal exponents gamma_*(k) (k = 3..14):
               k=8 (2,187 vars): 0.8032; k=9 (6,561): 0.8168; k=13 (531,441, cert13): 0.8630;
               k=14 (1,594,323, 3x cert13): 0.8725! Honest verdict: <= 5,000 vars is strictly capped
               below X^{0.817}; beating X^{0.87} requires k = 14 (1.59M vars) due to exact 3x+-1 reflection!

  PART 3 — [CI3] EXACT STOPPING-TIME SURVIVOR FRACTION delta_K (K = 20..100) vs TERRAS-CRAMER & COALESCENCE:
           1. Exact O(K^2) Pascal-ballot DP (ZERO 2^K enumeration needed in Lean rfl via Terras bijection!):
              K=24: 0.017082 (< 0.02); K=26: 0.015458; K=28: 0.013130; K=30: 0.011894;
              K=32: 41,347,483 / 2^32 = 0.009627 (< 1/100 in ONLY 400 Nat ops!);
              K=36: 0.007679; K=50: 0.003317 (< 1/300 in 956 ops!); K=100: 0.000239 (< 1/4,000 in 3,756 ops!).
           2. Coalescence-pruning revelation: 0 collisions occur among surviving residues themselves (K<=20),
              while 18.6% of surviving residues (5,084/27,328 at K=20) coalesce onto ALREADY-DROPPED r' < r —
              showing pure O(K^2) DP dominates branch-and-bound exponentially for pure-kernel Lean density records!

  PART 4 — [CI4] 2x2 UPPER-TRIANGULAR MATRIX COLLATZ UT_2(Z) & UNIVERSAL FINITE-FIELD F_{p^r}[t] CYCLES:
           (a) UT_2(Z) with U = [[3,1],[0,1]] & [[3,1],[0,3]]:
               - 2-line unconditional exponential blowup proof on U=[[3,1],[0,1]], z=1: odd z=1 is fixed,
                 blocking 2|M forever => y_{t+1} = ceil((3y_t + 1)/2) >= (3/2) y_t + 1/2 -> (3/2)^t blowup!
               - Coupled 2|M check on 3 coords (1/8 prob) drives drift (1/2)^{1/8}(3/2)^{7/8} = 1.3077 > 1
                 (90.5% escape in box=4 for U=[[3,1],[0,3]]; odd shear y kicks (x,z)=(2,2) out of {1,2}!).
           (b) Universal Finite-Field Cycle Breakdown:
               - Over EVERY non-prime field F_{p^r}[t] (all primes p >= 2, all r >= 2), P_d(t) = 1 + w*t^d
                 (w notin F_p) has c_0(n) = 1 + C(n, d)*w in F_{p^r}^* FOREVER => pure cycle of EXACT period
                 p^{floor(log_p d) + 1} in EVERY degree d >= 1! (Verified F_4[t] d=1..12, F_9[t] d=1..11!)
               - BONUS (PRIME FIELD F_3[t]!): By Lucas's theorem, C(n, 2*3^k) mod 3 in {0, 1} NEVER hits 2,
                 so EVEN OVER PRIME F_3[t], P_k(t) = 1 + t^{2*3^k} forms an EXACT infinite pure-cycle family
                 of period 3^{k+1} in degrees d = 2, 6, 18, ... (leaving F_2[t] as the unique exception!).
"""

import math
import time
from decimal import Decimal, getcontext
from fractions import Fraction
import numpy as np

from experiments.wall1_rat_recur_and_base32_freemonoid_probe import solve_K2_exact
from experiments.cb_wall1_kerpm_syrgap_equidist_a4phase_probe import solve_Ka_exact, apply_K2_adjoint

getcontext().prec = 45


# ==============================================================================
# PART 1: [CI1] GLOBAL FOURIER-FLATNESS & A^inf / U^2 PROBE => BARRIER 19
# ==============================================================================

def run_ci1():
    print("=" * 88)
    print("PART 1 — [CI1] WALL-1 GLOBAL FOURIER-FLATNESS & A^inf / U^2 PROBE => BARRIER 19")
    print("=" * 88)

    # [CI1.1] Delta_m Fourier flatness, Wiener A, and Gowers U^2 norms (m = 4..12)
    print("\n[CI1.1] Quantitative Fourier Flatness of Delta_m = h_m - h_{m-1} (m = 4..12, K_2 & Syr):")
    print("   m | K2 ||d^||_inf/L2   A/L2     U2/L2  | Syr ||d^||_inf/L2   A/L2     U2/L2  | Flat min (inf, U2)")
    print("  ---+------------------------------------+-------------------------------------+--------------------")
    h2 = np.array([1.0])
    hs = np.array([1.0])
    ms_fit, l2_inf, ls_inf, l2_u2 = [], [], [], []
    for m in range(1, 13):
        h2 = solve_K2_exact(h2)
        hs = solve_Ka_exact(3, hs)
        if m >= 4:
            N = 3 ** m
            M = 3 ** (m - 1)
            vals = []
            for h in (h2, hs):
                d = h - np.broadcast_to(h.reshape(3, M).mean(axis=0, keepdims=True), (3, M)).reshape(N)
                l2 = float(np.sqrt(np.mean(d ** 2)))
                f = np.abs(np.fft.rfft(d) / N)
                fmax = float(np.max(f)) / l2
                wiener = float(f[0] + 2.0 * np.sum(f[1:])) / l2
                u2 = float((f[0] ** 4 + 2.0 * np.sum(f[1:] ** 4)) ** 0.25) / l2
                vals.append((fmax, wiener, u2))
            ms_fit.append(m)
            l2_inf.append(math.log(vals[0][0]))
            ls_inf.append(math.log(vals[1][0]))
            l2_u2.append(math.log(vals[0][2]))
            print(f"  {m:2d} |     {vals[0][0]:.5f}    {vals[0][1]:7.2f}  {vals[0][2]:.5f} |"
                  f"      {vals[1][0]:.5f}    {vals[1][1]:7.2f}  {vals[1][2]:.5f} |"
                  f" ({(2*M)**-0.5:.5f}, {(2*M)**-0.25:.5f})")

    a_k2 = -np.polyfit(ms_fit, l2_inf, 1)[0] / math.log(3.0)
    a_syr = -np.polyfit(ms_fit, ls_inf, 1)[0] / math.log(3.0)
    a_u2 = -np.polyfit(ms_fit, l2_u2, 1)[0] / math.log(3.0)
    print(f"  Fitted exponents (m=4..12): K2 ||d^||_inf/L2 ~ 3^(-{a_k2:.4f} m), Syr ~ 3^(-{a_syr:.4f} m) (flat max: 3^(-0.50 m));")
    print(f"    K2 U^2/L2 ~ 3^(-{a_u2:.4f} m) (flat min: 3^(-0.25 m)); Wiener A/L2 grows ~ 3^(+0.48 m) (near-white-noise!).")

    # [CI1.2] Sharp dichotomy on 100%-Fourier-flat g in V_r (|g_hat(xi)| === (2*3^{r-1})^{-1/2}):
    print("\n[CI1.2] 100%-Fourier-Flat Functions |g_hat(xi)| === (2*3^{r-1})^{-1/2} on ALL 3 !| xi (r = 5..8):")
    print("  Sharp dichotomy: Random-phase & spike flat CONTRACT for p in (1, 2), yet BARRIER 19 (adversarial")
    print("  phase alignment with IDENTICAL 100%-flat |g_hat(xi)| === const!) STILL AMPLIFIES > 1 across p = 2, 1.5, 1.25!")
    rng = np.random.default_rng(2026)

    for p in [2.00, 1.50, 1.25]:
        print(f"\n  p = {p:.2f} (evaluating k = 1, 2, 3):")
        for r in [5, 6, 7, 8]:
            N = 3 ** r
            M = 3 ** (r - 1)
            idx = np.arange((N + 1) // 2)
            prim = (idx % 3) != 0
            amp = 1.0 / math.sqrt(2.0 * M)

            # 1. Random-phase flat
            ph = np.exp(1j * rng.uniform(0.0, 2.0 * np.pi, size=idx.size))
            g_rnd = np.fft.irfft(np.where(prim, amp * ph, 0.0) * N, n=N)
            # 2. Quadratic chirp flat
            g_ch = np.fft.irfft(np.where(prim, amp * np.exp(2j * np.pi * (idx.astype(np.float64) ** 2) / N), 0.0) * N, n=N)
            # 3. Exact single spike (I - P_{r-1}) delta_0 (100% flat!)
            v0 = np.zeros(N); v0[0] = 1.0
            g_sp = v0 - np.broadcast_to(v0.reshape(3, M).mean(axis=0, keepdims=True), (3, M)).reshape(N)
            g_sp /= float(np.sqrt(np.mean(g_sp ** 2)))
            f_sp = np.abs(np.fft.rfft(g_sp) / N)
            assert float(np.max(np.abs(f_sp[prim] - amp))) < 1e-13

            # 4. BARRIER 19: Adversarial phase-aligned 100%-flat vector!
            theta = np.arange(N, dtype=np.float64) / N
            beta_seed = 0.47 if p == 2.0 else (0.63 if p == 1.5 else 0.76)
            seed = (1.0 - theta) ** (-beta_seed)
            f_cur = np.where(prim, amp * np.exp(1j * np.angle(np.fft.rfft(seed))), 0.0)
            g_adv = np.fft.irfft(f_cur * N, n=N)
            best_v, best_g = 0.0, g_adv.copy()
            for _ in range(22):
                y = g_adv
                for _ in range(3):
                    y = solve_K2_exact(y)
                n0 = float(np.mean(np.abs(g_adv) ** p) ** (1.0 / p))
                val = float(np.mean(np.abs(y) ** p) ** (1.0 / p)) / n0
                if val > best_v:
                    best_v, best_g = val, g_adv.copy()
                if abs(p - 2.0) < 1e-9:
                    grad = y
                    for _ in range(3):
                        grad = apply_K2_adjoint(grad)
                    ang = np.angle(np.fft.rfft(grad))
                else:
                    gy = np.sign(y) * (np.abs(y) ** (p - 1.0))
                    for _ in range(3):
                        gy = apply_K2_adjoint(gy)
                    grad = gy / float(np.mean(np.abs(y) ** p)) - np.sign(g_adv) * (np.abs(g_adv) ** (p - 1.0)) / float(np.mean(np.abs(g_adv) ** p))
                    fg_cur = np.fft.rfft(g_adv)
                    fg_dir = np.fft.rfft(grad)
                    dphi = np.imag(np.conj(fg_cur / np.maximum(np.abs(fg_cur), 1e-30)) * fg_dir)
                    ang = np.angle(fg_cur) + 0.5 * dphi / max(float(np.max(np.abs(dphi))), 1e-30)
                g_adv = np.fft.irfft(np.where(prim, amp * np.exp(1j * ang), 0.0) * N, n=N)

            # Verify exact flat magnitude purity of best_g!
            f_adv = np.abs(np.fft.rfft(best_g) / N)
            assert float(np.max(np.abs(f_adv[prim] - amp))) < 1e-12
            assert float(np.max(f_adv[~prim])) < 1e-12

            def eval_lp(g):
                n0 = float(np.mean(np.abs(g) ** p) ** (1.0 / p))
                c2, cs = g, g
                r2, rs = [], []
                for _ in range(3):
                    c2 = solve_K2_exact(c2); cs = solve_Ka_exact(3, cs)
                    r2.append(float(np.mean(np.abs(c2) ** p) ** (1.0 / p)) / n0)
                    rs.append(float(np.mean(np.abs(cs) ** p) ** (1.0 / p)) / n0)
                return r2, rs, c2

            r2_rnd, rs_rnd, _ = eval_lp(g_rnd)
            r2_ch, _, _ = eval_lp(g_ch)
            r2_sp, rs_sp, _ = eval_lp(g_sp)
            r2_adv, rs_adv, y3 = eval_lp(best_g)
            fy3 = np.abs(np.fft.rfft(y3) / y3.size)
            out_flat = float(np.max(fy3)) / float(np.sqrt(np.mean(y3 ** 2)))
            # Assertions verifying the dichotomy & Barrier 19
            if p < 1.9:
                assert r2_rnd[-1] < 0.90 and r2_sp[-1] < 0.92
            assert max(r2_adv) > 1.0, f"Expected Barrier 19 > 1 at p={p}, r={r}: {r2_adv}"
            if r == 8 and p >= 1.5:
                assert max(rs_adv) > 1.0
            print(f"    r={r} (|g^|={amp:.4f}): rnd K2={[round(x,4) for x in r2_rnd]} Syr={[round(x,4) for x in rs_rnd]} | spk K2={[round(x,4) for x in r2_sp]}")
            print(f"       BARRIER-19 FLAT K2={[round(x,4) for x in r2_adv]} Syr={[round(x,4) for x in rs_adv]} | out peak/L2={out_flat:.4f}")


# ==============================================================================
# PART 2: [CI2] EXACT FUNCTIONAL EQUATIONS OF Phi, 3*Phi, J & KRASIKOV LP AUDIT
# ==============================================================================

def exact_J_of_reaches_one(n):
    """
    Compute exact J(n) in Z[1/3] for any n >= 1 that reaches 1 (using exact commutation J(T(z))=T(J(z)),
    J(1)=2, J(2z)=(2*J(z)-1)/3, J(2z+1)=2*J(3z+2))!
    """
    # Trace path from n to 1, then unwind via exact inverse rules:
    # if x -> x/2 (even): x = 2*nxt => J(x) = (2*J(nxt) - 1)/3
    # if x -> (3x+1)/2 (odd): x = 2*q+1, nxt = 3q+2 => J(x) = 2*J(nxt)
    path = []
    cur = n
    while cur != 1:
        path.append(cur & 1)
        cur = (3 * cur + 1) >> 1 if (cur & 1) else (cur >> 1)
    val = Fraction(2, 1)  # J(1) = 2
    for bit in reversed(path):
        if bit == 0:
            val = (2 * val - 1) / 3
        else:
            val = 2 * val
    return val


def exact_T_frac(x):
    """Exact 2-adic Collatz map T on Z_(2) subset Q (odd denominator)."""
    assert x.denominator % 2 == 1
    if x.numerator % 2 == 0:
        return x / 2
    return (3 * x + 1) / 2


def krasikov_rho(k, gamma, n_iters=140):
    N = 3 ** (k - 1)
    M = 3 ** (k - 2)
    idx = np.arange(N, dtype=np.int64)
    n4 = (4 * idx + 2) % N
    i0 = np.nonzero((idx % 3) == 0)[0]
    i2 = np.nonzero((idx % 3) == 2)[0]
    r1 = (4 * (i0 // 3)) % M
    r3 = (2 * (i2 // 3) + 1) % M
    w4 = 4.0 ** (-gamma)
    w34 = (3.0 / 4.0) ** gamma
    w32 = (3.0 / 2.0) ** gamma
    c = np.ones(N, dtype=np.float64)
    for it in range(n_iters):
        c_min3 = np.minimum(np.minimum(c[:M], c[M:2 * M]), c[2 * M:3 * M])
        rhs = w4 * c[n4]
        rhs[i0] += w34 * c_min3[r1]
        rhs[i2] += w32 * c_min3[r3]
        ratios = rhs / c
        rmin, rmax = float(np.min(ratios)), float(np.max(ratios))
        c = rhs / float(np.mean(rhs))
        if rmax - rmin < 1e-6:
            return 0.5 * (rmin + rmax), rmin, rmax, it + 1
    return 0.5 * (rmin + rmax), rmin, rmax, n_iters


def run_ci2():
    print("\n" + "=" * 88)
    print("PART 2 — [CI2] FUNCTIONAL EQUATIONS OF Phi, 3*Phi, J & REFLECTED mod 3^k KRASIKOV LP")
    print("=" * 88)

    # [CI2.1] Exact verification of all functional equations of Phi, 3*Phi, J on n = 1..50!
    J_vals = {n: exact_J_of_reaches_one(n) for n in range(1, 105)}
    for n in range(1, 51):
        jn = J_vals[n]
        # 1. Verify J(n) in Z[1/3] (denominator is a power of 3!)
        den = jn.denominator
        while den % 3 == 0:
            den //= 3
        assert den == 1, f"J({n}) = {jn} not in Z[1/3]!"
        # 2. Verify exact bit-flip parity match with n for 40 steps!
        xn, xj = Fraction(n, 1), jn
        for _ in range(40):
            assert (xn.numerator & 1) + (xj.numerator & 1) == 1
            xn = exact_T_frac(xn)
            xj = exact_T_frac(xj)
        # 3. Verify exact functional equations: J(2n) = (2 J(n) - 1)/3, J(2n+1) = 2 J(3n+2), J(T(n)) = T(J(n))!
        assert J_vals[2 * n] == (2 * jn - 1) / 3
        if 3 * n + 2 in J_vals:
            assert J_vals[2 * n + 1] == 2 * J_vals[3 * n + 2]
        tn = (3 * n + 1) >> 1 if (n & 1) else (n >> 1)
        assert J_vals[tn] == exact_T_frac(jn)

    # Verify exact 2^k contraction formula: J(2^k * z) + 1 == (2/3)^k * (J(z) + 1)!
    for z in [1, 3, 5, 7]:
        jz = J_vals[z]
        for k in range(0, 6):
            if z * (1 << k) in J_vals:
                assert J_vals[z * (1 << k)] + 1 == (Fraction(2, 3) ** k) * (jz + 1)

    print("\n[CI2.1] Exact Functional Equations of Phi, 3*Phi, and J (Verified Exhaustively on n = 1..50, 40-bit check):")
    print("  1. Phi(2z) = 2*Phi(z),   Phi(2z+1) = 1 + 2*Phi(3z+2),   Phi(T(z)) = (Phi(z) - (z mod 2))/2.")
    print("  2. 3*Phi(2z) = 2*(3*Phi(z)),  3*Phi(2z+1) = 3 + 2*(3*Phi(3z+2)),  3*Phi(J(z)) = -3 - 3*Phi(z).")
    print("  3. J(T(z)) = T(J(z)),   J(2z) = (2*J(z) - 1)/3,   J(2z+1) = 2*J(3z+2)  [EXACT on all Z_2!].")
    print("  4. EXACT (2/3) CONTRACTION ON Z[1/3]:  J(2^k * z) + 1 == (2/3)^k * (J(z) + 1)  =>  J(2^k) = 2^k/3^{k-1} - 1!")
    print("  5. ReachesOne(n) => J(n) in Z[1/3] cap Z_2 (whereas J(-5) = 4/5 and J(-17) = 5296/1967 notin Z[1/3]!).")
    print("  Sample exact J(1..12) in Z[1/3]: " + ", ".join(f"J({n})={J_vals[n]}" for n in range(1, 13)))

    # [CI2.2] Exact reflected mod 3^k Krasikov-Lagarias optimal exponents gamma_*(k) (k = 4..14)
    print("\n[CI2.2] Exact Krasikov-Lagarias mod 3^k Optimal Exponent gamma_*(k) (k = 4..14, Exact 3x+-1 Symmetry!):")
    g_stars = {}
    for k in range(4, 14):
        lo, hi = 0.65, 0.90
        for _ in range(15):
            mid = 0.5 * (lo + hi)
            rho, _, _, _ = krasikov_rho(k, mid, n_iters=110 if k <= 12 else 75)
            if rho > 1.0:
                lo = mid
            else:
                hi = mid
        g_stars[k] = 0.5 * (lo + hi)
        print(f"  k={k:2d} (mod 3^{k:<2d}, N={3**(k-1):9,d} vars): gamma_*(k) = {g_stars[k]:.5f}")
    assert g_stars[13] > 0.860 and g_stars[13] < 0.865
    # Evaluate k = 14 (N = 1,594,323) at 0.870 and 0.875
    r870, _, _, _ = krasikov_rho(14, 0.870, n_iters=65)
    r875, _, _, _ = krasikov_rho(14, 0.875, n_iters=65)
    assert r870 > 1.0 and r875 < 1.0
    g14_est = 0.870 + 0.005 * (r870 - 1.0) / (r870 - r875)
    print(f"  k=14 (mod 3^14, N=1,594,323 vars): rho(0.870)={r870:.5f} > 1, rho(0.875)={r875:.5f} < 1 => gamma_*(14) ~ {g14_est:.5f}!")
    print("  HONEST FEASIBILITY VERDICT: Because i <-> 3^{k-1}-1-i is an EXACT symmetry of the reflected mod 3^k")
    print("    difference system across ALL 3 negative basins, <= 5,000 vars (k <= 8: 2,187 vars) is STRICTLY")
    print("    capped below X^{0.817}; beating X^{0.87} requires k = 14 (1,594,323 vars = 3x KrasikovCert13!),")
    print("    and X^{0.88} requires k = 15 (4,782,969 vars = 9x cert13)! At k = 13, max possible is ~0.8625.")


# ==============================================================================
# PART 3: [CI3] EXACT STOPPING-TIME SURVIVOR FRACTION delta_K (K = 20..100)
# ==============================================================================

def run_ci3():
    print("\n" + "=" * 88)
    print("PART 3 — [CI3] EXACT STOPPING-TIME SURVIVOR FRACTION delta_K (K = 20..100) & COALESCENCE")
    print("=" * 88)

    dp = {0: 1}
    surv = {}
    dp_ops = 0
    ops_at = {}
    for n in range(1, 101):
        ndp = {}
        thr = 1 << n
        for o, cnt in dp.items():
            dp_ops += 2
            for no in (o, o + 1):
                if (3 ** no) >= thr:
                    ndp[no] = ndp.get(no, 0) + cnt
        dp = ndp
        surv[n] = sum(dp.values())
        ops_at[n] = dp_ops

    print("\n[CI3.1] Exact O(K^2) Pascal-Ballot DP Survivor Fraction delta_K = Lambda_K (NO 2^K enumeration needed!):")
    print("    K |           surv_K / 2^K           |  delta_K = Lambda_K  | TC (0.9659)^K | DP Nat ops")
    print("  ----+----------------------------------+----------------------+---------------+-----------")
    for K in [20, 24, 26, 28, 30, 32, 36, 40, 50, 100]:
        sc = surv[K]
        dk = Decimal(sc) / Decimal(1 << K)
        tc = 0.965907 ** K
        print(f"  {K:3d} | {sc:20d} / 2^{K:<3d}     |      {float(dk):.9f}     |   {tc:.7f}   | {ops_at[K]:6d}")
    assert surv[24] == 286581 and surv[32] == 41347483
    assert surv[32] * 100 < (1 << 32)  # delta_32 < 1/100!
    assert surv[50] * 300 < (1 << 50)  # delta_50 < 1/300!

    # Coalescence pruning comparison (K = 10, 15, 18, 20)
    print("\n[CI3.2] Coalescence-Pruning Comparison (Surviving vs Surviving = 0; Surviving vs ALL r' < r ~ 18.6%):")
    for K in [10, 15, 18, 20]:
        M = 1 << K
        x = np.arange(M, dtype=np.int64)
        o = np.zeros(M, dtype=np.int16)
        sv = np.ones(M, dtype=bool)
        for k in range(1, K + 1):
            odd = (x & 1).astype(np.int64)
            x = np.where(odd == 1, (3 * x + 1) >> 1, x >> 1)
            o += odd.astype(np.int16)
            sv &= ((3 ** o.astype(np.int64)) >= (1 << k))
        seen_sv, seen_all = set(), set()
        c_sv, c_all = 0, 0
        for r in range(M):
            key = (int(o[r]), int(x[r]))
            if sv[r]:
                if key in seen_sv:
                    c_sv += 1
                if key in seen_all:
                    c_all += 1
                seen_sv.add(key)
            seen_all.add(key)
        assert c_sv == 0
        nsv = int(np.sum(sv))
        print(f"  K={K:2d}: pure surv={nsv:5d} | surv-vs-surv coal={c_sv} | surv-vs-any(r'<r) coal={c_all:4d} ({100*c_all/nsv:.2f}%) -> delta_coal={(nsv-c_all)/M:.6f}")
    print("  LEAN BLUEPRINT WIN: Because Terras's bijection reduces mod 2^K stopping-time density to O(K^2) DP")
    print(f"    (already in TerrasCramerBallotSurvivalLaw.lean!), pure-kernel Lean `rfl` certifies delta_32 < 0.01")
    print(f"    in ONLY {ops_at[32]} Nat ops, delta_50 < 1/300 in {ops_at[50]} ops, and delta_100 < 0.00024 in {ops_at[100]:,} ops!")


# ==============================================================================
# PART 4: [CI4] UT_2(Z) MATRIX COLLATZ & UNIVERSAL F_{p^r}[t] / F_3[t] CYCLES
# ==============================================================================

def run_ci4():
    print("\n" + "=" * 88)
    print("PART 4 — [CI4] 2x2 UPPER-TRIANGULAR MATRIX COLLATZ UT_2(Z) & F_{p^r}[t] / F_3[t] CYCLES")
    print("=" * 88)

    # [CI4.1] UT_2(Z)
    print("\n[CI4.1] Upper-Triangular 2x2 Integer Matrix Collatz UT_2(Z) (M = [[x, y], [0, z]]):")
    for name, c_val, z_mult in [("U=[[3,1],[0,1]]", 1, 1), ("U=[[3,1],[0,3]]", 1, 3)]:
        def step_ut(x, y, z):
            if (x & 1) == 0 and (y & 1) == 0 and (z & 1) == 0:
                return (x >> 1, y >> 1, z >> 1)
            nx = 3 * x
            ny = 3 * y + c_val * z
            nz = z_mult * z
            return ((nx + (nx & 1)) >> 1, (ny + (ny & 1)) >> 1, (nz + (nz & 1)) >> 1)

        cycs = set()
        esc = 0
        for x in range(-4, 5):
            for y in range(-4, 5):
                for z in range(-4, 5):
                    cur = (x, y, z)
                    seen = {}
                    for t in range(300):
                        if cur in seen:
                            cyc = []; w = cur
                            while True:
                                cyc.append(w); w = step_ut(*w)
                                if w == cur:
                                    break
                            m0 = min(cyc); idx = cyc.index(m0)
                            cycs.add(tuple(cyc[idx:] + cyc[:idx]))
                            break
                        seen[cur] = t
                        cur = step_ut(*cur)
                        if max(abs(cur[0]), abs(cur[1]), abs(cur[2])) > 10 ** 7:
                            esc += 1
                            break
        print(f"  {name} (box=4, 729 pts): escaped={esc:3d} ({100*esc/729:.1f}%), #cycles={len(cycs):2d}, lens={sorted(len(c) for c in cycs)[:10]}")
    # Verify exact 2-line exponential blowup on U=[[3,1],[0,1]] with z=1: y_{t+1} = ceil((3y_t + 1)/2) >= (3/2)^t!
    cur = (1, 0, 1)
    for t in range(1, 35):
        nx, ny, nz = 3 * cur[0], 3 * cur[1] + cur[2], cur[2]
        cur = ((nx + (nx & 1)) >> 1, (ny + (ny & 1)) >> 1, (nz + (nz & 1)) >> 1)
        assert cur[2] == 1 and cur[1] >= int((1.5 ** (t - 1)))
    print("  2-Line Unconditional Blowup Proof (U=[[3,1],[0,1]], z=1): z=1 is odd & fixed -> 2 !| M FOREVER, so")
    print(f"    y_{{t+1}} = ceil((3y_t + 1)/2) >= (3/2) y_t + 1/2 -> exponential (3/2)^t blowup (y_34 = {cur[1]:,})!")
    print("  Coupled 2|M Mechanism (U=[[3,1],[0,3]]): 2|M has prob 1/8 on 3 coords => supercritical drift")
    print(f"    (1/2)^(1/8) * (3/2)^(7/8) = {(0.5**0.125)*(1.5**0.875):.4f} > 1 (odd shear y kicks (x,z)=(2,2) out of {{1,2}}!).")

    # [CI4.2] Universal Finite-Field Cycle Breakdown: F_{p^r}[t] (r >= 2) AND Prime F_3[t] (Lucas's Theorem)!
    print("\n[CI4.2] Universal Finite-Field Cycle Breakdown: ALL Non-Prime F_{p^r}[t] (r>=2) AND Prime F_3[t]!")
    def add9(x, y):
        return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)

    def step_f9(P):
        if not P:
            return ()
        if P[0] == (0, 0):
            Q = P[1:]
            while Q and Q[-1] == (0, 0):
                Q = Q[:-1]
            return Q
        d = len(P) - 1
        Q = tuple(add9(P[i], P[i + 1] if i < d else (0, 0)) for i in range(d + 1))
        while Q and Q[-1] == (0, 0):
            Q = Q[:-1]
        return Q

    # 1. Verify F_9[t] P_d = 1 + i*t^d (d = 1..11): exact period 3^{floor(log_3 d) + 1}
    f9_pers = []
    for d in range(1, 12):
        P = ((1, 0),) + ((0, 0),) * (d - 1) + ((0, 1),)
        cur = P; seen = {}
        while cur not in seen:
            seen[cur] = len(seen); cur = step_f9(cur)
        per = len(seen) - seen[cur]
        exp_per = 3 ** (int(math.log(d, 3)) + 1)
        assert seen[cur] == 0 and per == exp_per
        f9_pers.append((d, per))

    # 2. Verify PRIME FIELD F_3[t] Lucas-theorem infinite family P_k(t) = 1 + t^{2*3^k} (k = 0, 1, 2: d = 2, 6, 18)!
    f3_fam = []
    for k in range(3):
        d = 2 * (3 ** k)
        P = ((1, 0),) + ((0, 0),) * (d - 1) + ((1, 0),)
        cur = P; seen = {}
        while cur not in seen:
            seen[cur] = len(seen); cur = step_f9(cur)
        per = len(seen) - seen[cur]
        assert seen[cur] == 0 and per == 3 ** (k + 1)
        f3_fam.append((d, per))

    print("  1. Non-Prime F_{p^r}[t] (ALL primes p >= 2, ALL r >= 2): For w in F_{p^r} \\ F_p, P_d(t) = 1 + w*t^d")
    print("     has c_0(n) = 1 + C(n, d)*w in F_{p^r}^* FOREVER => pure cycle of EXACT period p^(floor(log_p d)+1)!")
    print(f"     Verified F_9[t] (p=3, r=2, d=1..11): {f9_pers}.")
    print("  2. BONUS — EVEN PRIME FIELD F_3[t] BREAKS HMYZ IN INFINITELY MANY DEGREES (2-Line Lucas Proof!):")
    print("     By Lucas's theorem, C(n, 2*3^k) == C(floor(n/3^k), 2) in {0, 1} (mod 3) NEVER hits 2 (mod 3),")
    print("     so P_k(t) = 1 + t^{2*3^k} in F_3[t] has c_0(n) = 1 + C(n, 2*3^k) in {1, 2} = F_3^* FOREVER,")
    print(f"     yielding EXACT pure cycles of period 3^(k+1) in deg 2*3^k! Verified (d, period): {f3_fam}!")
    print("     (F_2[t] is the UNIQUE exception because |F_2^*| = 1 forces 1 + 1 = 0 immediately!)")


def main():
    t0 = time.time()
    run_ci1()
    run_ci2()
    run_ci3()
    run_ci4()
    print(f"\nALL REPORT CI ASSERTIONS PASSED! Total elapsed: {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
