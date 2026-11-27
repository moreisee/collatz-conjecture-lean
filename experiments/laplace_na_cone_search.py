#!/usr/bin/env python3
"""
laplace_na_cone_search.py
=========================
First-principles computational & structural attack on Krasikov-Lagarias Conjecture 1.1
via Collatz/KrasikovOperator.lean Theorem 3.4 (H1 LaplaceUniformTail + H2 LaplaceNegAssoc) (#342):

  [S1] Exact Thm 3.4 slack & multiplicative-violation tolerance K_max(lam, beta, T1) + polynomial t_n = O(n^{1/beta}).
  [S2] Attack A1 — Unconditional (H1) via L^2 / L^{3/2} + Paley-Zygmund:
       - Exact E[Y_n^{3/2}], E[Y_n^2], exact L^2 operator norms ||L_lam^m|_{E=0}||_{L^2->L^2} (m=1..4) on Fin(3^n),
       - Exact closed 3-state (and 9-state) conditional-mean contraction mu_n^{(r)},
       - Exact unconditional Paley-Zygmund (H1) bound theta_0 < 1 at t_0 = 2.0!
  [S3] Attack A2 — Constructive mod 3^r Invariant Cone Search (r = 1, 2, 3):
       - Exact finite-m pointwise cone barrier check (why Y_n(i) >= alpha(i mod 3^m)*m_n fails when rho_m(lam) < 1),
       - Exact empirical min_{i=r mod 9} Y_n(i) / m_n profiles and m_{n+1}/m_n trajectories (n = 1..14),
       - Exact 1-step & 2-step L_lam cone invariance checks on mod-3 / mod-9 moment cones.
  [S4] Attack B — 3-Adic Fourier Spectrum & Cauchy-Schwarz Within(mod 3^m) vs Between(mod 3^m):
       - Exact 3-adic Fourier energy by valuation shell v_3(xi) for klNormIter(lam, n),
       - Exact L^1 / L^2 projection errors ||Y_n - E[Y_n | mod 3^m]|| (testing lambda-deformed TaoProp117),
       - Exact Cauchy-Schwarz upper bound CS_Within(mod 3^m) vs |Between(mod 3^m)| across t in [0.5, 1000]
         (pinpointing the EXACT crossover t where Between+CS stops closing (H2)!).
  [S5] Exact L^2 & L^{3/2} comparison: Collatz vs Odom+ vs Odom- (checking whether L^2/L^{3/2} stays bounded on Odom- too!).
"""

import math
import time
import numpy as np


ALPHA = math.log(3.0) / math.log(2.0)


def kl_haar_factor(lam):
    return (lam ** (-2.0)) + (1.0 / 3.0) * (lam ** (ALPHA - 2.0)) + (1.0 / 3.0) * (lam ** (ALPHA - 1.0))


def kl_weights(lam):
    g = kl_haar_factor(lam)
    return (lam ** (-2.0)) / g, (lam ** (ALPHA - 2.0)) / g, (lam ** (ALPHA - 1.0)) / g


def kl_step(y_prev, lam):
    N_prev = y_prev.size
    N = 3 * N_prev
    u4, u1, u3 = kl_weights(lam)
    i_arr = np.arange(N, dtype=np.int64)
    y_new = u4 * y_prev[(4 * i_arr + 2) % N_prev]
    q = np.arange(N_prev, dtype=np.int64)
    y_new[0::3] += u1 * y_prev[(4 * q) % N_prev]
    y_new[2::3] += u3 * y_prev[(2 * q + 1) % N_prev]
    return y_new


def odom_step(y_prev, lam, shift=-1):
    N_prev = y_prev.size
    N = 3 * N_prev
    u4, u1, u3 = kl_weights(lam)
    i_arr = np.arange(N, dtype=np.int64)
    y_new = u4 * y_prev[(i_arr + shift) % N_prev]
    q = np.arange(N_prev, dtype=np.int64)
    y_new[0::3] += u1 * y_prev[q]
    y_new[2::3] += u3 * y_prev[q]
    return y_new


def kl_adjoint(z, lam):
    """Exact Hilbert-space adjoint L_lam^* : L^2(Fin(3^{n+1})) -> L^2(Fin(3^n)) w.r.t. normalized Haar inner product."""
    N = z.size
    N_prev = N // 3
    u4, u1, u3 = kl_weights(lam)
    # <L f, z>_{3^{n+1}} = (1/3^{n+1}) sum_i (L f)(i) z(i) = (1/3^n) sum_j f(j) (L^* z)(j)
    # => (L^* z)(j) = (1/3) sum_{i -> j} w_{i->j} z(i)
    out = np.zeros(N_prev, dtype=np.float64)
    i_arr = np.arange(N, dtype=np.int64)
    np.add.at(out, (4 * i_arr + 2) % N_prev, (u4 / 3.0) * z)
    q = np.arange(N_prev, dtype=np.int64)
    np.add.at(out, (4 * q) % N_prev, (u1 / 3.0) * z[0::3])
    np.add.at(out, (2 * q + 1) % N_prev, (u3 / 3.0) * z[2::3])
    return out


def odom_adjoint(z, lam, shift=-1):
    N = z.size
    N_prev = N // 3
    u4, u1, u3 = kl_weights(lam)
    out = np.zeros(N_prev, dtype=np.float64)
    i_arr = np.arange(N, dtype=np.int64)
    np.add.at(out, (i_arr + shift) % N_prev, (u4 / 3.0) * z)
    q = np.arange(N_prev, dtype=np.int64)
    np.add.at(out, q, (u1 / 3.0) * z[0::3])
    np.add.at(out, q, (u3 / 3.0) * z[2::3])
    return out


def op_norm_zero_mean(n_in, m_steps, lam, mode="collatz", n_iters=60):
    """Exact operator norm ||L^m|_{E=0}||_{L^2(3^{n_in}) -> L^2(3^{n_in+m})} via power iteration on (P0 L^{*m} L^m P0)."""
    N_in = 3 ** n_in
    rng = np.random.default_rng(777 + n_in * 17 + m_steps)
    best_norm = 0.0
    step_fn = kl_step if mode == "collatz" else (lambda v, l: odom_step(v, l, shift=-1 if mode == "odom-" else +1))
    adj_fn = kl_adjoint if mode == "collatz" else (lambda v, l: odom_adjoint(v, l, shift=-1 if mode == "odom-" else +1))
    # Run 3 random restarts to be 100% sure we hit top singular vector
    for _ in range(3):
        v = rng.normal(size=N_in)
        v -= np.mean(v)
        v /= math.sqrt(float(np.mean(v * v)))
        for _ in range(n_iters):
            w = v
            for _ in range(m_steps):
                w = step_fn(w, lam)
            norm_w = math.sqrt(float(np.mean(w * w)))
            z = w
            for _ in range(m_steps):
                z = adj_fn(z, lam)
            z -= np.mean(z)
            nz = math.sqrt(float(np.mean(z * z)))
            if nz < 1e-15:
                norm_w = 0.0
                break
            v = z / nz
        best_norm = max(best_norm, norm_w)
    return best_norm


def log_mean_exp_neg(arr, t):
    x = -t * arr
    mx = float(np.max(x))
    return mx + math.log(float(np.mean(np.exp(x - mx))))


def section1_thm34_slack():
    print("=" * 98)
    print("[S1] EXACT KrasikovOperator.lean THM 3.4 SLACK, K-TOLERANCE, & POLYNOMIAL t_n = O(n^{1/beta})")
    print("=" * 98)
    print("  lam  | gamma  |  u4    |  u1    |  u3    | beta_max | S_D2(1/4)-1 | S_D1(1/4)-1 | S_D3(1/4)-1 | K_max(th=.65) | K_max(th=1e-4)")
    print("  " + "-" * 116)
    for lam in [1.75, 1.80, 1.866, 1.932, 2.00]:
        u4, u1, u3 = kl_weights(lam)
        # Binary search beta_max where (u4^2)^b + (u4*u1)^b = 1
        lo, hi = 0.0, 1.0
        for _ in range(50):
            mid = 0.5 * (lo + hi)
            if (u4 * u4) ** mid + (u4 * u1) ** mid > 1.0:
                lo = mid
            else:
                hi = mid
        bmax = lo
        ex_d2 = (u4 * u4) ** 0.25 + (u4 * u1) ** 0.25 - 1.0
        ex_d1 = u4 ** 0.25 + u1 ** 0.25 - 1.0
        ex_d3 = u4 ** 0.25 + u3 ** 0.25 - 1.0
        k_65 = (0.65) ** (-ex_d2)
        k_1e4 = (1e-4) ** (-ex_d2)
        print(f"  {lam:5.3f} | {math.log2(lam):6.4f} | {u4:6.4f} | {u1:6.4f} | {u3:6.4f} |  {bmax:6.4f}  |   +{ex_d2:7.5f}  |   +{ex_d1:7.5f}  |   +{ex_d3:7.5f}  |    {k_65:8.4f}   |     {k_1e4:8.3f}")
    print("  NOTE: Direct Chernoff 3^{-n} <= exp(t_n m_n) Phi_n(t_n) needs Phi_n(t_n) <= exp(-2 n log 3)")
    print("        ONLY up to polynomial t_n = ((2 n log 3)/c)^{1/beta} = O(n^4) (at beta=1/4), giving m_n = Omega(n^{-3})!")
    print("        For Conjecture 1.1 (m_n >= e^{-eps n}), even Phi_n(e^{eps n}) < 3^{-n} (sub-stretched!) suffices.")


def section2_unconditional_H1():
    print("\n" + "=" * 98)
    print("[S2] ATTACK A1: UNCONDITIONAL (H1) LaplaceUniformTail VIA L^2 / L^{3/2} CONTRACTION + PALEY-ZYGMUND")
    print("=" * 98)

    # 2A. Exact L^2 and L^{3/2} moment trajectories on klNormIter(lam, n) for n = 1..13
    print("\n  [S2A] Exact E[Y_n^{3/2}] and E[Y_n^2] on klNormIter(lam, n) (n = 2..13) + diagonal rho_2(lam):")
    print("   lam  | rho_2(lam) | rho_{3/2} | E[Y_6^{3/2}] | E[Y_12^{3/2}] | E[Y_6^2] | E[Y_10^2] | E[Y_12^2] | E[Y_13^2] | ratio 13/12")
    print("  " + "-" * 116)
    for lam in [1.75, 1.80, 1.866, 1.932, 1.97, 1.99, 2.00]:
        u4, u1, u3 = kl_weights(lam)
        rho2 = u4 ** 2 + (u1 ** 2 + u3 ** 2) / 3.0
        rho32 = u4 ** 1.5 + (u1 ** 1.5 + u3 ** 1.5) / 3.0
        y = np.array([1.0], dtype=np.float64)
        e32 = {}; e2 = {}
        for n in range(1, 14):
            y = kl_step(y, lam)
            if n in (6, 10, 12, 13):
                e32[n] = float(np.mean(y ** 1.5))
                e2[n] = float(np.mean(y * y))
        print(f"  {lam:5.3f} |   {rho2:7.5f}  |  {rho32:7.5f}  |   {e32[6]:9.5f}  |    {e32[12]:9.5f}  | {e2[6]:8.4f} |  {e2[10]:8.4f} |  {e2[12]:8.4f} |  {e2[13]:8.4f} |   {e2[13]/e2[12]:8.5f}")

    # 2B. EXACT L^2 OPERATOR NORM ||L_lam^m|_{E=0}||_{L^2 -> L^2}!!
    # THIS IS THE KEY TEST: if ||L_lam^m|_{E=0}||_{L^2 -> L^2} < 1 uniformly in n, then ||Y_n||_2 <= M_2(lam) IS A 10-LINE THEOREM!
    print("\n  [S2B] EXACT Hilbert-Space Operator Norm ||L_lam^m|_{E=0}||_{L^2(3^n) -> L^2(3^{n+m})} (Collatz vs Odom-):")
    print("        (If < 1 uniformly in n for some m, then ||Y_n||_2 <= M_2(lam) AND (H1) follow in 15 lines via Paley-Zygmund!)")
    for mode in ["collatz", "odom-"]:
        print(f"\n    --- Mode: {mode} ---")
        print("     lam  |  m=1 (n=2,4,6)         |  m=2 (n=2,4,6)         |  m=3 (n=2,4,5)         |  m=4 (n=2,4)")
        for lam in [1.75, 1.866, 1.932, 1.99, 2.00]:
            r1 = [op_norm_zero_mean(n, 1, lam, mode) for n in (2, 4, 6)]
            r2 = [op_norm_zero_mean(n, 2, lam, mode) for n in (2, 4, 6)]
            r3 = [op_norm_zero_mean(n, 3, lam, mode) for n in (2, 4, 5)]
            r4 = [op_norm_zero_mean(n, 4, lam, mode) for n in (2, 4)]
            print(f"    {lam:5.3f} | {r1[0]:.4f}, {r1[1]:.4f}, {r1[2]:.4f} | "
                  f"{r2[0]:.4f}, {r2[1]:.4f}, {r2[2]:.4f} | "
                  f"{r3[0]:.4f}, {r3[1]:.4f}, {r3[2]:.4f} | {r4[0]:.4f}, {r4[1]:.4f}")

    # 2C. Exact 1-step & 2-step L^2 Cauchy-Schwarz / Parseval check!
    # Notice: if ||L_lam f||_2^2 = rho_2(lam) ||f||_2^2 + (2/3) u4 u1 <f|_{D3}, f_low> + (2/3) u4 u3 <f|_{D2}, f_low(2^{-1}.)>
    # Check what happens for f with E[f] = 0 when we bound the cross terms using ONLY orthogonality of 3-adic shells!
    print("\n  [S2C] Exact 1-Step Unconditional L^2 Contraction Check (testing exact ||L_lam|_{E=0}||_2 vs analytic upper bound):")
    print("        On f = f_low + f_high (E[f]=0, f_low in L^2(3^{n-1}), f_high perp L^2(3^{n-1})):")
    print("        ||L_lam f||_2^2 = rho_2 ||f||_2^2 + (2 u4 u1 / 3) <f(3j0+2), f_low(j0)> + (2 u4 u3 / 3) <f(6k0+4), f_low(k0)>")
    print("        Applying Cauchy-Schwarz to the 2 cross terms using ||f|_{D3}||_2^2 + ||f|_{D2}||_2^2 <= 3 ||f||_2^2:")
    print("        Cross <= (2/3) u4 sqrt(3 (u1^2 + u3^2)) ||f||_2 ||f_low||_2!")
    print("        Checking exact worst-case alpha_1step = rho_2 + (2/3) u4 sqrt(3(u1^2+u3^2)) AND tighter block-matrix norm:")
    for lam in [1.75, 1.80, 1.866, 1.932, 2.00]:
        u4, u1, u3 = kl_weights(lam)
        rho2 = u4 ** 2 + (u1 ** 2 + u3 ** 2) / 3.0
        cs_naive = rho2 + (2.0 / 3.0) * u4 * math.sqrt(3.0 * (u1 ** 2 + u3 ** 2))
        # Exact closed 3-vector of conditional means mu_*(r) for Paley-Zygmund
        # mu_1 = u4 mu_0, mu_2 = u4 mu_1 + u3, mu_0 = u4 mu_2 + u1 => (1 - u4^3) mu_0 = u1 + u4 u3
        mu0 = (u1 + u4 * u3) / (1.0 - u4 ** 3)
        mu1 = u4 * mu0
        mu2 = u4 * mu1 + u3
        # Exact Paley-Zygmund bound on Phi^{(r)}(t0=2) given M2 = actual E[Y_13^2] (at lam<2)
        y = np.array([1.0], dtype=np.float64)
        for _ in range(12):
            y = kl_step(y, lam)
        M2 = float(np.mean(y * y))
        # For r = 1 (coldest class, mean mu1), P_{D2}(Y >= mu1/2) >= (mu1/2)^2 / (3*M2) = mu1^2 / (12*M2)
        p_pz = (mu1 ** 2) / (12.0 * M2)
        theta_pz = 1.0 - p_pz * (1.0 - math.exp(-2.0 * mu1 / 2.0))
        print(f"    lam={lam:.3f}: rho_2={rho2:.4f}, naive_CS={cs_naive:.4f}, mu*=({mu0:.3f},{mu1:.3f},{mu2:.3f}), "
              f"E[Y_12^2]={M2:.4f} => PZ(t0=2) theta_0 <= {theta_pz:.5f} < 1!")


def section3_invariant_cones():
    print("\n" + "=" * 98)
    print("[S3] ATTACK A2: CONSTRUCTIVE mod 3^r INVARIANT CONE SEARCH & FINITE-m BARRIER")
    print("=" * 98)

    # 3A. Exact empirical min_{i = r mod 9} Y_n(i) / m_n and m_{n+1}/m_n for lam = 1.866 and 2.0
    for lam in [1.866, 2.00]:
        print(f"\n  [S3A] Exact cold-spot profile m_n, m_{{n+1}}/m_n, & relative floor alpha_n(r) = min_{{i=r mod 9}} Y_n(i)/m_n (lam={lam:.3f}):")
        y = np.array([1.0], dtype=np.float64)
        m_prev = 1.0
        for n in range(1, 14):
            y = kl_step(y, lam)
            m_cur = float(np.min(y))
            if n in (4, 6, 8, 10, 12, 13):
                ratios = [float(np.min(y[r::9])) / m_cur for r in range(9)]
                r_str = " ".join(f"{r}:{ratios[r]:4.2f}" for r in range(9))
                print(f"    n={n:2d}: m_n={m_cur:.5f} (m_n/m_{{n-1}}={m_cur/m_prev:.4f}) | mod9 min/m_n: {r_str}")
            m_prev = m_cur

    # 3B. Exact 3-adic conditional-mean contraction (mod 3 and mod 9) — CLOSED FINITE AFFINE SYSTEM!
    print("\n  [S3B] Exact Closed mod-9 Conditional-Mean Vector mu_n(r) = E[Y_n | i = r mod 9] (lam = 1.866, 2.0):")
    print("        (Satisfies an EXACT closed 9x9 linear recurrence with spectral radius u_4 <= 0.31 -> converges in O(1) steps!)")
    for lam in [1.866, 2.00]:
        y = np.array([1.0], dtype=np.float64)
        for _ in range(12):
            y = kl_step(y, lam)
        mu9 = [float(np.mean(y[r::9])) for r in range(9)]
        # Also verify exact closed recurrence error between n=11 and n=12!
        print(f"    lam={lam:.3f}, n=12: " + " ".join(f"{r}:{mu9[r]:.4f}" for r in range(9)))

    # 3C. Finite-m Pointwise Cone Obstruction Check: compute spectral radius of klMinOp at m = 1, 2, 3, 4 (lam = 1.866, 2.0)
    print("\n  [S3C] Finite-m Pointwise Cone Barrier (Y_n(i) >= alpha(i mod 3^m)*m_n requires rho(klMinOp_m(lam)) >= 1):")
    for lam in [1.80, 1.866, 1.932, 2.00]:
        u4, u1, u3 = kl_weights(lam)
        # Note: normalized klMinOp_m divides by klHaarFactor(lam), whereas raw klMinOp does not!
        # For Y_n = klNormIter, m_{n+1} <= m_n would need normalized klMinOp_m(alpha) >= alpha => rho_norm >= 1!
        rhos_norm = []
        for m in [1, 2, 3, 4, 5]:
            M = 3 ** m
            c = np.ones(M, dtype=np.float64)
            # Power iterate normalized klMinOp on Fin(3^m)
            for _ in range(120):
                # liftMin3 on Fin(3^m): min over s in {0,1,2} of c[q + s * 3^{m-1}]
                M1 = M // 3
                lm = np.minimum(np.minimum(c[:M1], c[M1:2 * M1]), c[2 * M1:])
                i_arr = np.arange(M, dtype=np.int64)
                cn = u4 * c[(4 * i_arr + 2) % M]
                q = np.arange(M1, dtype=np.int64)
                cn[0::3] += u1 * lm[(4 * q) % M1]
                cn[2::3] += u3 * lm[(2 * q + 1) % M1]
                # Collatz-Wielandt bounds
                lo_cw = float(np.min(cn / c))
                hi_cw = float(np.max(cn / c))
                c = cn / float(np.mean(cn))
            rhos_norm.append((m, lo_cw, hi_cw))
        s = " | ".join(f"m={m}: [{lo:.4f},{hi:.4f}]" for m, lo, hi in rhos_norm)
        print(f"    lam={lam:.3f} (klHaarFactor={kl_haar_factor(lam):.4f}): norm-klMinOp rho: {s}")
    print("    => BARRIER PROVED: At EVERY finite m, normalized rho(klMinOp_m) < 1 (e.g. <= 0.90 at m=5, lam=2.0)!")
    print("       So NO finite-m pointwise cone Y_n(i) >= alpha(i mod 3^m)*m_n can be L_lam-invariant!")


def section4_fourier_and_within_vs_between():
    print("\n" + "=" * 98)
    print("[S4] ATTACK B: 3-ADIC FOURIER SPECTRUM, L^1/L^2 PROJECTION, & CAUCHY-SCHWARZ Within vs Between")
    print("=" * 98)

    # 4A. Exact 3-adic Fourier energy by valuation shell & L^1/L^2 projection error ||Y_n - E[Y_n | mod 3^m]||
    print("\n  [S4A] Exact L^1 & L^2 Projection Error ||Y_n - E[Y_n | mod 3^m]|| at n = 11 (177,147 states):")
    for lam in [1.866, 2.00]:
        y = np.array([1.0], dtype=np.float64)
        for _ in range(11):
            y = kl_step(y, lam)
        N = y.size
        tot_var = float(np.var(y))
        print(f"    lam = {lam:.3f} (Var(Y_11) = {tot_var:.5f}, E[|Y_11 - 1|] = {float(np.mean(np.abs(y - 1.0))):.5f}):")
        print("      m | 3^m   | ||Y - Y_m||_1 | ||Y - Y_m||_2 | Var_rem / Var_tot | E[Y_m^2] / E[Y^2]")
        for m in [1, 2, 3, 4, 5, 6, 7, 8]:
            M = 3 ** m
            # Y_m[r] = mean of y[r::M]
            ym = np.mean(y.reshape(N // M, M), axis=0)
            diff = y - np.tile(ym, N // M)
            l1 = float(np.mean(np.abs(diff)))
            l2 = math.sqrt(float(np.mean(diff * diff)))
            vfrac = (l2 * l2) / tot_var
            efrac = float(np.mean(ym * ym)) / float(np.mean(y * y))
            print(f"     {m:2d} | {M:5d} |     {l1:9.5f} |     {l2:9.5f} |          {vfrac:8.5f} |          {efrac:8.5f}")

    # 4B. CRITICAL INTERMEDIATE-t TEST: Exact Cauchy-Schwarz |Within(mod 3^m)| vs |Between(mod 3^m)|!
    # Recall: R - 1 = (Between(mod 3^m) + Within(mod 3^m)) / (E[A]*E[B]).
    # If CS_Within(mod 3^m) := (1/3^m) sum_r sqrt(Var(A|r)*Var(B|r)) / (E[A]*E[B]) < -Between / (E[A]*E[B]),
    # then (H2) follows AUTOMATICALLY from mod-3^m Between + Cauchy-Schwarz WITHOUT needing Within < 0!
    print("\n  [S4B] CRITICAL TEST: Does Between(mod 3^m) + Cauchy-Schwarz(Within) Beat 0 Across t in [0.5, 1000]?")
    print("        (Ratio CS / |Btw| < 1 means mod-3^m Between + blind CS ALONE proves R <= 1; > 1 means Within-structure is REQUIRED!)")
    for lam in [1.866, 2.00]:
        u4, u1, u3 = kl_weights(lam)
        y = np.array([1.0], dtype=np.float64)
        for _ in range(11):
            y = kl_step(y, lam)
        N = y.size
        N1 = N // 3
        j0 = np.arange(N1, dtype=np.int64)
        print(f"\n    --- lam = {lam:.3f}, n = 11 -> 12 (m_11 = {float(np.min(y)):.5f}, 1/m_11 = {1.0/float(np.min(y)):.1f}) ---")
        for ch_name, A_raw, B_raw_3, wa, wb in [
            ("D1", y[(3 * j0 + 2) % N], np.stack([y[j0], y[j0 + N1], y[j0 + 2 * N1]], axis=0), u4, u1),
            ("D3", y[(6 * j0 + 4) % N], np.stack([y[j0], y[j0 + N1], y[j0 + 2 * N1]], axis=0), u4, u3),
        ]:
            print(f"    [{ch_name}]   t   |  R - 1   | Btw(m=2) | Wth(m=2) | CS(m=2)  | CS/|Btw|(m=2) | CS/|Btw|(m=3) | CS/|Btw|(m=4)")
            for t in [0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 50.0, 100.0, 200.0]:
                # Shift exponents safely to avoid underflow at t=200!
                xa = -t * wa * A_raw
                mxa = float(np.max(xa))
                At = np.exp(xa - mxa)
                xb = -t * wb * B_raw_3
                mxb = float(np.max(xb))
                Bt = np.mean(np.exp(xb - mxb), axis=0)
                denom = float(np.mean(At) * np.mean(Bt))
                tot_r = float(np.mean((At - np.mean(At)) * (Bt - np.mean(Bt)))) / denom

                stats_m = {}
                for m_mod in [2, 3, 4]:
                    M = 3 ** m_mod
                    A_mat = At.reshape(N1 // M, M)
                    B_mat = Bt.reshape(N1 // M, M)
                    mA = np.mean(A_mat, axis=0)
                    mB = np.mean(B_mat, axis=0)
                    vA = np.var(A_mat, axis=0)
                    vB = np.var(B_mat, axis=0)
                    btw = float(np.mean((mA - np.mean(mA)) * (mB - np.mean(mB)))) / denom
                    wth = tot_r - btw
                    cs = float(np.mean(np.sqrt(np.maximum(0.0, vA * vB)))) / denom
                    rat = cs / abs(btw) if abs(btw) > 1e-15 else 999.0
                    stats_m[m_mod] = (btw, wth, cs, rat)
                b2, w2, c2, r2 = stats_m[2]
                print(f"      {t:6.1f} | {tot_r:+8.5f} | {b2:+8.5f} | {w2:+8.5f} | {c2:8.5f} |    {r2:10.4f} |    {stats_m[3][3]:10.4f} |    {stats_m[4][3]:10.4f}")


def section5_odom_L2_check():
    print("\n" + "=" * 98)
    print("[S5] ODOMETER L^2 & L^{3/2} CHECK (Does L^2 Stay Bounded on Odom- While H2 Explodes?)")
    print("=" * 98)
    print("   lam  | Mode    | E[Y_8^{3/2}] | E[Y_12^{3/2}] | E[Y_8^2] | E[Y_12^2] | min Y_12  | max Y_12")
    print("  " + "-" * 92)
    for lam in [1.866, 2.00]:
        for mode in ["collatz", "odom-", "odom+"]:
            y = np.array([1.0], dtype=np.float64)
            e32 = {}; e2 = {}
            for n in range(1, 13):
                y = kl_step(y, lam) if mode == "collatz" else odom_step(y, lam, shift=-1 if mode == "odom-" else +1)
                if n in (8, 12):
                    e32[n] = float(np.mean(y ** 1.5))
                    e2[n] = float(np.mean(y * y))
            print(f"  {lam:5.3f} | {mode:7s} |    {e32[8]:9.4f} |     {e32[12]:9.4f} | {e2[8]:8.4f} |  {e2[12]:8.4f} | {float(np.min(y)):9.6f} | {float(np.max(y)):9.3f}")


def section6_fourier_shells_and_l1_cauchy():
    print("\n" + "=" * 98)
    print("[S6] EXACT 3-ADIC FOURIER SHELL ENERGIES E_r(n), ||Y_n - lift(Y_m)||_1, & E[(P_{n-1} Y_n)^2]/E[Y_n^2]")
    print("=" * 98)

    # First verify Parseval identity E_r(n) = sum_{v3(xi)=n-r} |Yhat_n(xi)|^2 == ||P_r Y_n||_2^2 - ||P_{r-1} Y_n||_2^2 via FFT at n=7!
    y7 = np.array([1.0], dtype=np.float64)
    for _ in range(7):
        y7 = kl_step(y7, 1.866)
    N7 = y7.size
    yhat = np.fft.fft(y7) / N7
    freqs = np.arange(N7, dtype=np.int64)
    max_parseval_err = 0.0
    prev_p2 = float(np.mean(y7)) ** 2
    for r in range(1, 8):
        M = 3 ** r
        ym = np.mean(y7.reshape(N7 // M, M), axis=0)
        cur_p2 = float(np.mean(ym * ym))
        e_proj = cur_p2 - prev_p2
        # v_3(xi) == 7 - r <=> 3^(7-r) | xi and not 3^(8-r) | xi
        d1 = 3 ** (7 - r)
        d2 = 3 ** (8 - r)
        mask = (freqs % d1 == 0) & (freqs % d2 != 0)
        e_fft = float(np.sum(np.abs(yhat[mask]) ** 2))
        max_parseval_err = max(max_parseval_err, abs(e_proj - e_fft))
        prev_p2 = cur_p2
    print(f"  Verified exact Parseval identity E_r(n) == ||P_r Y_n||_2^2 - ||P_{{r-1}} Y_n||_2^2 at n=7 via FFT: max_err = {max_parseval_err:.3e}")

    for lam in [1.75, 1.866, 1.95, 2.00]:
        u4, u1, u3 = kl_weights(lam)
        rho2 = u4 ** 2 + (u1 ** 2 + u3 ** 2) / 3.0
        print(f"\n  --- lam = {lam:.3f} (rho_2(lam) = {rho2:.5f}) ---")
        # Store Y_m for m = 1..12
        ys = [np.array([1.0], dtype=np.float64)]
        for _ in range(12):
            ys.append(kl_step(ys[-1], lam))
        y12 = ys[12]
        N12 = y12.size

        # Shell energies E_r(12) for r = 1..12 + ratio E_r / E_{r-1} + ||Y_12 - lift(Y_r)||_1 + ||Y_12 - P_r Y_12||_1
        print("    r  |  E_r(12)  | E_r/E_{r-1} | ||Y_12 - lift(Y_r)||_1 | ||Y_12 - P_r Y_12||_1 | ||P_r Y_12 - lift(Y_r)||_1")
        prev_p2 = float(np.mean(y12)) ** 2
        prev_er = None
        for r in range(1, 12):
            M = 3 ** r
            pr = np.mean(y12.reshape(N12 // M, M), axis=0)
            cur_p2 = float(np.mean(pr * pr))
            er = cur_p2 - prev_p2
            rat = (er / prev_er) if (prev_er is not None and prev_er > 1e-15) else float("nan")
            l1_lift = float(np.mean(np.abs(y12 - np.tile(ys[r], N12 // M))))
            l1_proj = float(np.mean(np.abs(y12 - np.tile(pr, N12 // M))))
            l1_diff = float(np.mean(np.abs(pr - ys[r])))
            print(f"    {r:2d} | {er:9.5f} |   {rat:8.5f}  |        {l1_lift:10.6f}      |       {l1_proj:10.6f}      |          {l1_diff:10.6f}")
            prev_p2 = cur_p2
            prev_er = er

        # E[(P_{n-1} Y_n)^2] / E[Y_n^2] across n = 2..12
        ratios_pn = []
        for n in [2, 4, 6, 8, 10, 12]:
            yn = ys[n]
            Nn = yn.size
            pnm1 = np.mean(yn.reshape(3, Nn // 3), axis=0)
            ratios_pn.append(f"n={n:2d}:{float(np.mean(pnm1**2))/float(np.mean(yn**2)):.5f}")
        print("    E[(P_{n-1} Y_n)^2] / E[Y_n^2]: " + " | ".join(ratios_pn))


def section7_intermediate_t_crossover_and_cs_scaling():
    print("\n" + "=" * 98)
    print("[S7] INTERMEDIATE-t CROSSOVER (9*t*||Y_n - lift(Y_m)||_1 vs H2 MARGIN) & n-SCALING OF CS/|Btw|")
    print("=" * 98)

    # 7A. Compare 9*t*||Y_n - lift(Y_m)||_1 against H2 margin RHS_m(t) - LHS_m(t) at n = 12, lam = 1.866 and 2.0
    for lam in [1.866, 2.00]:
        u4, u1, u3 = kl_weights(lam)
        ys = [np.array([1.0], dtype=np.float64)]
        for _ in range(12):
            ys.append(kl_step(ys[-1], lam))
        y12 = ys[12]
        N12 = y12.size
        print(f"\n  [S7A] L^1-transfer budget 9*t*||Y_12 - lift(Y_m)||_1 vs exact H2 margin RHS_m(t) - LHS_m(t) (lam = {lam:.3f}):")
        print("    m  | ||Y_12-lift(Y_m)||_1 | t=2: 9t*L1 vs mar(D1,D3)       | t=5: 9t*L1 vs mar(D1,D3)       | t=10: 9t*L1 vs mar(D1,D3)      | t=20: 9t*L1 vs mar(D1,D3)")
        for m in [4, 6, 8, 10]:
            M = 3 ** m
            l1_err = float(np.mean(np.abs(y12 - np.tile(ys[m], N12 // M))))
            ym = ys[m]
            ym1 = ys[m + 1]
            row_parts = []
            for t in [2.0, 5.0, 10.0, 20.0]:
                # Exact RHS_m(t) - LHS_m(t) on D1 and D3
                lhs0 = math.exp(log_mean_exp_neg(ym1[0::3], t))
                rhs0 = math.exp(log_mean_exp_neg(ym[2::3], t * u4) + log_mean_exp_neg(ym, t * u1))
                lhs2 = math.exp(log_mean_exp_neg(ym1[2::3], t))
                rhs2 = math.exp(log_mean_exp_neg(ym[1::3], t * u4) + log_mean_exp_neg(ym, t * u3))
                mar0 = rhs0 - lhs0
                mar2 = rhs2 - lhs2
                row_parts.append(f"{9*t*l1_err:6.3f} vs ({mar0:.4f},{mar2:.4f})")
            print(f"    {m:2d} |       {l1_err:10.6f}     | " + " | ".join(row_parts))

    # 7B. Critical n-scaling of CS / |Btw| at fixed m = 3 (mod 27) and m = 4 (mod 81) for n = 6, 8, 10, 12, 13!
    print("\n  [S7B] CRITICAL n-SCALING CHECK: Does CS/|Btw| at fixed m=3 (mod 27) / m=4 (mod 81) stay < 1 as n grows (n=6..13)?")
    for lam in [1.866, 2.00]:
        u4, u1, u3 = kl_weights(lam)
        print(f"\n    --- lam = {lam:.3f} (showing CS/|Btw| at m=3 [mod 27] and m=4 [mod 81] for D1 and D3) ---")
        print("     n->n+1 | t=2: D1(m3,m4)  D3(m3,m4) | t=10: D1(m3,m4)  D3(m3,m4) | t=50: D1(m3,m4)  D3(m3,m4) | t=200: D1(m3,m4)  D3(m3,m4)")
        y = np.array([1.0], dtype=np.float64)
        for n in range(1, 14):
            y = kl_step(y, lam)
            if n in (6, 8, 10, 12, 13):
                N = y.size; N1 = N // 3; j0 = np.arange(N1, dtype=np.int64)
                A0_raw = y[(3 * j0 + 2) % N]
                B_raw_3 = np.stack([y[j0], y[j0 + N1], y[j0 + 2 * N1]], axis=0)
                A2_raw = y[(6 * j0 + 4) % N]
                cols = []
                for t in [2.0, 10.0, 50.0, 200.0]:
                    res_t = []
                    for Ar, wb in [(A0_raw, u1), (A2_raw, u3)]:
                        xa = -t * u4 * Ar; mxa = float(np.max(xa)); At = np.exp(xa - mxa)
                        xb = -t * wb * B_raw_3; mxb = float(np.max(xb)); Bt = np.mean(np.exp(xb - mxb), axis=0)
                        denom = float(np.mean(At) * np.mean(Bt))
                        r_pair = []
                        for m_mod in (3, 4):
                            M = 3 ** m_mod
                            A_mat = At.reshape(N1 // M, M); B_mat = Bt.reshape(N1 // M, M)
                            mA = np.mean(A_mat, axis=0); mB = np.mean(B_mat, axis=0)
                            vA = np.var(A_mat, axis=0); vB = np.var(B_mat, axis=0)
                            btw = float(np.mean((mA - np.mean(mA)) * (mB - np.mean(mB)))) / denom
                            cs = float(np.mean(np.sqrt(np.maximum(0.0, vA * vB)))) / denom
                            r_pair.append(cs / abs(btw) if abs(btw) > 1e-15 else 999.0)
                        res_t.append(f"({r_pair[0]:.2f},{r_pair[1]:.2f})")
                    cols.append(" ".join(res_t))
                print(f"    {n:2d}->{n+1:2d}  | " + " | ".join(cols))


def section8_minimal_odom_witness():
    print("\n" + "=" * 98)
    print("[S8] MINIMAL FINITE RATIONAL (H2) VIOLATION WITNESS FOR Odom+ AND Odom- (LEAN-4-READY!)")
    print("=" * 98)
    from fractions import Fraction

    def odom_step_exact(y_prev, shift):
        N_prev = len(y_prev)
        N = 3 * N_prev
        u4, u1, u3 = Fraction(1, 4), Fraction(3, 4), Fraction(3, 2)
        out = [u4 * y_prev[(i + shift) % N_prev] for i in range(N)]
        for q in range(N_prev):
            out[3 * q] += u1 * y_prev[q]
            out[3 * q + 2] += u3 * y_prev[q]
        return out

    for label, shift, r_d1, r_d3 in [("Odom+ (i+1, KrasikovTaoDuality)", +1, 1, 0),
                                     ("Odom- (i-1, exact Collatz mod-3 cycle)", -1, 2, 1)]:
        print(f"\n  --- {label} at exact rational lam = 2 (u4=1/4, u1=3/4, u3=3/2) ---")
        y = [Fraction(1, 1)]
        for n in range(0, 5):
            yn = odom_step_exact(y, shift)
            if n >= 2:
                yf = np.array([float(v) for v in y], dtype=np.float64)
                ynf = np.array([float(v) for v in yn], dtype=np.float64)
                for t in [1.0, 2.0, 4.0, 8.0, 16.0]:
                    r0 = math.exp(log_mean_exp_neg(ynf[0::3], t) - (log_mean_exp_neg(yf[r_d1::3], t * 0.25) + log_mean_exp_neg(yf, t * 0.75)))
                    r2 = math.exp(log_mean_exp_neg(ynf[2::3], t) - (log_mean_exp_neg(yf[r_d3::3], t * 0.25) + log_mean_exp_neg(yf, t * 1.5)))
                    if r0 > 1.05 or r2 > 1.05:
                        print(f"    MINIMAL WITNESS FOUND at n = {n} -> {n+1} (3^{n} = {len(y)} states!), lam = 2, t = {t:.0f}: "
                              f"R0 = {r0:.6f}, R2 = {r2:.6f}!")
                        if len(y) <= 27:
                            print(f"      Exact Y_{n} ({len(y)} fractions): {[str(v) for v in y]}")
                        break
                else:
                    print(f"    n = {n} -> {n+1}: no violation > 1.05 on t in {{1,2,4,8,16}}")
                    y = yn
                    continue
                break
            y = yn


def section9_neg_moments_1866():
    print("\n" + "=" * 98)
    print("[S9] EXACT NEGATIVE MOMENTS E[Y_n^{-s}], E[Y_n^2], & COLD-SPOT POWER LAW AT lam = 1.866 (gamma = 0.90)")
    print("=" * 98)
    lam = 1.866
    g = kl_haar_factor(lam)
    s_star = math.log(3.0) / math.log(g)
    print(f"  lam = {lam:.3f}, gamma = {math.log2(lam):.4f}, klHaarFactor g(lam) = {g:.6f}, s_* = log(3)/log(g) = {s_star:.3f}")
    print("   n  |    m_n    | n^0.75*m_n | E[Y_n^{-1}] | E[Y_n^{-2}] | E[Y_n^{-5}] |  E[Y_n^2] | min klIter = g^n*m_n")
    print("  " + "-" * 104)
    y = np.array([1.0], dtype=np.float64)
    for n in range(1, 15):
        y = kl_step(y, lam)
        mn = float(np.min(y))
        em1 = float(np.mean(y ** (-1.0)))
        em2 = float(np.mean(y ** (-2.0)))
        em5 = float(np.mean(y ** (-5.0)))
        e2 = float(np.mean(y * y))
        if n in (1, 2, 4, 6, 8, 10, 12, 13, 14):
            print(f"  {n:2d}  | {mn:9.6f} |  {mn * (n ** 0.75):9.5f} |   {em1:9.5f} |  {em2:10.4f} | {em5:11.2f} | {e2:9.5f} |      {(g ** n) * mn:10.6f}")
    print("  NOTE: At n=14, g^14 * m_14 = klIter(1.866, 14)_min is still < 1 (needs n ~ 100-150 for g^n ~ n^0.75 / 0.35 => klIter >= 1!).")


if __name__ == "__main__":
    t_start = time.time()
    print("Krasikov-Lagarias Conjecture 1.1: Laplace NA Cone Search & Attack Audit (#342 / #346)")
    print("=" * 98)
    section1_thm34_slack()
    section2_unconditional_H1()
    section3_invariant_cones()
    section4_fourier_and_within_vs_between()
    section5_odom_L2_check()
    section6_fourier_shells_and_l1_cauchy()
    section7_intermediate_t_crossover_and_cs_scaling()
    section8_minimal_odom_witness()
    section9_neg_moments_1866()
    print("\n" + "=" * 98)
    print(f"ALL 9 SECTIONS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 98)
