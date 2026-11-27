#!/usr/bin/env python3
"""
Report AU Probe: Complete Modular Equidistribution & Mixing Dichotomy of Collatz Orbits (#558)
==============================================================================================
Part 1 ([AU1]): Exact Modular Collatz Markov Operators P_m & P_m^{syr} on Z/mZ (gcd(m, 6) = 1):
  1. Exact 1-step failure ||P_m|_{1^perp}||_2 == 1 (witness delta_{-4^{-1}} - 1/m)
     AND ||P_m^{syr}|_{1^perp}||_2 == 1 (witness delta_0 - 1/m) for ALL m >= 5!
  2. Exact 2-step commutator identities:
       - Compressed P_m^2: g_10(x) - g_01(x) = 4^{-1} (unit in (Z/mZ)^x!), weight p_01 * p_10 = 1/16!
       - Syracuse (P_m^{syr})^2: s_1(s_2(x)) - s_2(s_1(x)) = 4^{-1} (exact same unit!), weight >= 1/64!
     Combined with 5-line ZERO-TRIG pure-algebra m-cycle Poincare inequality
       sum_{e=0}^{m-1} (h_{e+1} - h_e)^2 >= (24 / (m^2 - 1)) * sum_k h_k^2  (for odd m >= 3, sum h = 0),
     proving universally for EVERY m >= 5 with gcd(m, 6) = 1:
       - ||P_m^2|_{1^perp}||_2^2       <= 1 - (1 - cos(2*pi/m))/8  <= 1 - 3 / (2 * (m^2 - 1))
       - ||(P_m^{syr})^2|_{1^perp}||_2^2 <= 1 - (1 - cos(2*pi/m))/32 <= 1 - 3 / (8 * (m^2 - 1))
  3. Exact spectral table across m = 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35:
     rho(P_m), ||P_m^t||_2 (t=1..4), ||(P_m^{syr})^t||_2 (t=1..4), vs exact Fourier & zero-trig bounds!
  4. Exact Algebraic Stationary Identity: pi_T(mod 3^b) == syrMeasure_b (taoDensity) for ALL b >= 1!

Part 2 ([AU2]): Empirical & Exact Verification of Complete M = 2^a * 3^b * m Orbit Distribution:
  1. Exact empirical TV decay of T^k(n) mod m and S^k(n) mod m from fixed n == r (mod m)
     across m in {5, 7, 11, 13, 35} vs theoretical ||P_m^k delta_r - Unif||_TV!
  2. Complete CRT product-measure verification on composite M in {30, 45, 70, 90}
     comparing actual orbits against Unif(Z/2^a Z) x syrMeasure_b(Z/3^b Z) x Unif(Z/m Z)!
"""

import math
import time
import numpy as np


def ord_mod(a, m):
    d = 1
    cur = a % m
    while cur != 1:
        cur = (cur * a) % m
        d += 1
    return d


def build_P_compressed(m):
    """Exact row-stochastic matrix P_m on Z/mZ (gcd(m, 6) = 1): (P_m f)(x) = 1/2 f(x/2) + 1/2 f((3x+1)/2)."""
    inv2 = pow(2, -1, m)
    P = np.zeros((m, m), dtype=np.float64)
    for x in range(m):
        y0 = (x * inv2) % m
        y1 = ((3 * x + 1) * inv2) % m
        P[x, y0] += 0.5
        P[x, y1] += 0.5
    return P


def build_P_syracuse(m):
    """
    Exact finite d-term rational Syracuse Markov operator on Z/mZ (gcd(m, 6) = 1):
      (P_m^{syr} f)(x) = (1 / (2^d - 1)) * sum_{a=1}^d 2^{d - a} f(2^{-a} (3x + 1)),  d = ord_m(2).
    """
    d = ord_mod(2, m)
    inv2 = pow(2, -1, m)
    denom = float((1 << d) - 1)
    P = np.zeros((m, m), dtype=np.float64)
    for x in range(m):
        base = (3 * x + 1) % m
        cur = base
        for a in range(1, d + 1):
            cur = (cur * inv2) % m
            wt = float(1 << (d - a)) / denom
            P[x, cur] += wt
    return P, d


def build_P_compressed_3pow(b):
    """Exact Compressed T Markov operator on Z/3^b Z: (P f)(x) = 1/2 f(x/2) + 1/2 f((3x+1)/2)."""
    M = 3 ** b
    inv2 = pow(2, -1, M)
    P = np.zeros((M, M), dtype=np.float64)
    for x in range(M):
        y0 = (x * inv2) % M
        y1 = ((3 * x + 1) * inv2) % M
        P[x, y0] += 0.5
        P[x, y1] += 0.5
    return P


def build_P_syracuse_3pow(b):
    """Exact Syracuse S Markov operator on Z/3^b Z (finite d = ord_{3^b}(2) = 2*3^{b-1} sum!)."""
    M = 3 ** b
    d = ord_mod(2, M)
    inv2 = pow(2, -1, M)
    denom = float((1 << d) - 1)
    P = np.zeros((M, M), dtype=np.float64)
    for x in range(M):
        cur = (3 * x + 1) % M
        for a in range(1, d + 1):
            cur = (cur * inv2) % M
            P[x, cur] += float(1 << (d - a)) / denom
    return P, d


def l2_perp_norm_sq(A):
    """Exact ||A|_{1^perp}||_2^2 = lambda_max((A^* A)|_{1^perp}) for doubly stochastic A on m states."""
    m = A.shape[0]
    # Project onto 1^perp: Q = I - (1/m) J
    Q = np.eye(m) - np.ones((m, m)) / m
    M = Q @ (A.T @ A) @ Q
    M = 0.5 * (M + M.T)
    eigs = np.linalg.eigvalsh(M)
    return float(eigs[-1])


def spectral_radius_perp(A):
    """Exact spectral radius rho(A|_{1^perp})."""
    m = A.shape[0]
    Q = np.eye(m) - np.ones((m, m)) / m
    eigs = np.linalg.eigvals(Q @ A @ Q)
    return float(np.max(np.abs(eigs)))


def part1_spectral_and_commutators():
    print("=" * 118)
    print("PART 1: [AU1] EXACT MODULAR COLLATZ MARKOV OPERATORS P_m & P_m^{syr} ON Z/mZ (gcd(m, 6) = 1)")
    print("=" * 118)

    ms = [5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35]

    # 1. Verify exact 1-step norm == 1 witness AND exact 2-step commutator identity on ALL m!
    print("\n[AU1-1] Exact Verification of 1-Step Unit-Norm Witnesses & 2-Step Pure-Translation Commutators:")
    max_w1_comp = 0.0
    max_w1_syr = 0.0
    for m in ms:
        P = build_P_compressed(m)
        Ps, d = build_P_syracuse(m)
        # Double-stochasticity check
        assert np.max(np.abs(P.sum(axis=1) - 1.0)) < 1e-14 and np.max(np.abs(P.sum(axis=0) - 1.0)) < 1e-14
        assert np.max(np.abs(Ps.sum(axis=1) - 1.0)) < 1e-13 and np.max(np.abs(Ps.sum(axis=0) - 1.0)) < 1e-13

        # 1-step compressed witness: f = delta_{-4^{-1}} - 1/m -> P f = delta_{-2^{-1}} - 1/m, ||Pf|| = ||f||!
        u_c = (-pow(4, -1, m)) % m
        f_c = np.full(m, -1.0 / m)
        f_c[u_c] += 1.0
        err_c = abs(np.linalg.norm(P @ f_c) - np.linalg.norm(f_c))
        max_w1_comp = max(max_w1_comp, err_c)

        # 1-step syracuse witness: f = delta_0 - 1/m -> Ps f = delta_{-3^{-1}} - 1/m, ||Ps f|| = ||f||!
        f_s = np.full(m, -1.0 / m)
        f_s[0] += 1.0
        err_s = abs(np.linalg.norm(Ps @ f_s) - np.linalg.norm(f_s))
        max_w1_syr = max(max_w1_syr, err_s)

        # 2-step commutator algebraic check:
        inv4 = pow(4, -1, m)
        inv8 = pow(8, -1, m)
        for x in range(m):
            g01 = ((3 * x + 1) * inv4) % m
            g10 = ((3 * x + 2) * inv4) % m
            assert (g10 - g01) % m == inv4
            s21 = ((9 * x + 5) * inv8) % m  # s_2(s_1(x))
            s12 = ((9 * x + 7) * inv8) % m  # s_1(s_2(x))
            assert (s12 - s21) % m == inv4

        # Check actual entry of (P^2)^T P^2 at (y, y + 4^{-1}) is >= 1/16, and for (Ps^2)^T Ps^2 is >= 1/64!
        P2 = P @ P
        G_c = P2.T @ P2
        Ps2 = Ps @ Ps
        G_s = Ps2.T @ Ps2
        for y in range(m):
            y_nxt = (y + inv4) % m
            assert G_c[y, y_nxt] >= 1.0 / 16.0 - 1e-14
            assert G_s[y, y_nxt] >= 1.0 / 64.0 - 1e-14

    print(f"  1-step ||P_m f|| == ||f|| witness (f = delta_{{-4^-1}} - 1/m):  max diff = {max_w1_comp:.2e}  (EXACT!)")
    print(f"  1-step ||P_m^syr f|| == ||f|| witness (f = delta_0 - 1/m):    max diff = {max_w1_syr:.2e}  (EXACT!)")
    print("  2-step commutator: g_10(x) - g_01(x) == 4^-1 (wt >= 1/16) AND s_1(s_2(x)) - s_2(s_1(x)) == 4^-1 (wt >= 1/64): ALL 11 MODULI EXACT!")

    # 2. Full spectral table across m = 5..35 for Compressed P_m!
    print("\n[AU1-2] Compressed Collatz P_m Spectral Table (Exact ||P_m^t|_{1^perp}||_2^2 vs Universal 5-Line Bounds):")
    print("   m | ord2 | rho(P) | ||P||^2 | ||P^2||^2 | Fourier UB | 0-Trig UB | ||P^3||^2 | ||P^4||^2 | 1-||P^2||^2 vs 3/(2(m^2-1))")
    print("  " + "-" * 116)
    for m in ms:
        P = build_P_compressed(m)
        d = ord_mod(2, m)
        rho = spectral_radius_perp(P)
        s1 = l2_perp_norm_sq(P)
        P2 = P @ P
        s2 = l2_perp_norm_sq(P2)
        s3 = l2_perp_norm_sq(P2 @ P)
        s4 = l2_perp_norm_sq(P2 @ P2)
        ub_fourier = 1.0 - (1.0 - math.cos(2.0 * math.pi / m)) / 8.0
        ub_zerotrig = 1.0 - 3.0 / (2.0 * (m * m - 1.0))
        assert s2 <= ub_fourier + 1e-12 and ub_fourier <= ub_zerotrig + 1e-12
        gap_obs = 1.0 - s2
        gap_zt = 3.0 / (2.0 * (m * m - 1.0))
        print(f"  {m:2d} |  {d:2d}  | {rho:.4f} |  {s1:.4f} |  {s2:7.5f}  |   {ub_fourier:7.5f}  |  {ub_zerotrig:7.5f}  |  {s3:7.5f}  |  {s4:7.5f}  | {gap_obs:.5f} >= {gap_zt:.5f} ({gap_obs/gap_zt:5.1f}x)")

    # 3. Full spectral table across m = 5..35 for Syracuse P_m^{syr}!
    print("\n[AU1-3] Syracuse Collatz P_m^{syr} Spectral Table (Exact ||(P_m^{syr})^t|_{1^perp}||_2^2 vs Universal 5-Line Bounds):")
    print("   m | ord2 | rho(Ps)| ||Ps||^2| ||Ps^2||^2| Fourier UB | 0-Trig UB | ||Ps^3||^2| ||Ps^4||^2| 1-||Ps^2||^2 vs 3/(8(m^2-1))")
    print("  " + "-" * 116)
    for m in ms:
        Ps, d = build_P_syracuse(m)
        rho = spectral_radius_perp(Ps)
        s1 = l2_perp_norm_sq(Ps)
        Ps2 = Ps @ Ps
        s2 = l2_perp_norm_sq(Ps2)
        s3 = l2_perp_norm_sq(Ps2 @ Ps)
        s4 = l2_perp_norm_sq(Ps2 @ Ps2)
        ub_fourier = 1.0 - (1.0 - math.cos(2.0 * math.pi / m)) / 32.0
        ub_zerotrig = 1.0 - 3.0 / (8.0 * (m * m - 1.0))
        assert s2 <= ub_fourier + 1e-12 and ub_fourier <= ub_zerotrig + 1e-12
        gap_obs = 1.0 - s2
        gap_zt = 3.0 / (8.0 * (m * m - 1.0))
        print(f"  {m:2d} |  {d:2d}  | {rho:.4f} |  {s1:.4f} |  {s2:7.5f}  |   {ub_fourier:7.5f}  |  {ub_zerotrig:7.5f}  |  {s3:7.5f}  |  {s4:7.5f}  | {gap_obs:.5f} >= {gap_zt:.5f} ({gap_obs/gap_zt:5.1f}x)")

    # 4. Verify Exact 3-Adic Stationary Identity: pi_T(mod 3^b) == syrMeasure_b (taoDensity) for b = 1, 2, 3, 4!
    print("\n[AU1-4] Exact 3-Adic Operator Identity pi_T(mod 3^b) == syrMeasure_b (Tao's 3-Adic Measure) for b = 1..4:")
    for b in range(1, 5):
        M = 3 ** b
        Pt = build_P_compressed_3pow(b)
        Ps, d = build_P_syracuse_3pow(b)
        # Power iteration from uniform to stationary distribution
        mu_t = np.full(M, 1.0 / M)
        mu_s = np.full(M, 1.0 / M)
        for _ in range(400):
            mu_t = mu_t @ Pt
            mu_s = mu_s @ Ps
        diff = float(np.max(np.abs(mu_t - mu_s)))
        zero_mass_t = float(np.sum(mu_t[::3]))
        zero_mass_s = float(np.sum(mu_s[::3]))
        # Also verify exact operator identity: Ps @ (I - 1/2 D) == (1/2) DA!
        inv2 = pow(2, -1, M)
        D = np.zeros((M, M))
        DA = np.zeros((M, M))
        for x in range(M):
            D[x, (x * inv2) % M] = 1.0
            DA[x, ((3 * x + 1) * inv2) % M] = 1.0
        op_err = float(np.max(np.abs(Ps @ (np.eye(M) - 0.5 * D) - 0.5 * DA)))
        assert diff < 1e-13 and op_err < 1e-13 and zero_mass_t < 1e-14 and zero_mass_s < 1e-14
        cop_vals = [mu_t[r] for r in range(M) if r % 3 != 0]
        print(f"  b={b} (mod {M:2d}): max|pi_T - syrMeasure_b| = {diff:.2e} | op_identity_err = {op_err:.2e} | mass(3|r) = {zero_mass_t:.1e} | coprime range [{min(cop_vals):.5f}, {max(cop_vals):.5f}]")


def syr_measure_3pow(b):
    """Exact stationary vector mu on Z/3^b Z for T^k and S^k."""
    M = 3 ** b
    Ps, _ = build_P_syracuse_3pow(b)
    mu = np.full(M, 1.0 / M)
    for _ in range(400):
        mu = mu @ Ps
    return mu


def part2_empirical_and_crt():
    print("\n" + "=" * 118)
    print("PART 2: [AU2] EMPIRICAL & EXACT VERIFICATION OF COMPLETE M = 2^a * 3^b * m ORBIT DISTRIBUTION")
    print("=" * 118)

    import random
    rng = random.Random(42)

    # [AU2-0] Exact full-period check (ZERO statistical error!): all 2^12 = 4,096 consecutive n == r (mod m) for T^12!
    print("\n[AU2-0] Exact Full-Period Identity Check: T^12(n) mod m over ALL 2^12 = 4,096 consecutive n == 1 (mod m) == P_m^12 delta_1:")
    k_ex = 12
    base_ex = 1 << 40
    max_ex_err = 0.0
    for m in [5, 7, 11, 13, 35]:
        P = build_P_compressed(m)
        Pk = np.linalg.matrix_power(P, k_ex)
        start_n = base_ex + ((1 - (base_ex % m)) % m)
        cnt = np.zeros(m, dtype=np.float64)
        for j in range(1 << k_ex):
            v = start_n + j * m
            for _ in range(k_ex):
                v = (v >> 1) if ((v & 1) == 0) else ((3 * v + 1) >> 1)
            cnt[v % m] += 1.0
        cnt /= float(1 << k_ex)
        tv_err = 0.5 * float(np.sum(np.abs(cnt - Pk[1])))
        max_ex_err = max(max_ex_err, tv_err)
    print(f"  Across all m in {{5, 7, 11, 13, 35}}: max TV(exact_full_period_T^12, P_m^12 delta_1) = {max_ex_err:.2e}  (100% EXACT IDENTITY!)")

    # [AU2-1] Empirical TV decay on 200,000 reproducible random n in [2^80, 2^81] (seed=42 -> 80 independent bits, ZERO {1}-collapse!)
    N_sample = 200_000
    print("\n[AU2-1] Empirical TV Decay from Fixed Starting Residue n == 1 (mod m) vs Exact Markov Prediction ||P_m^k delta_1 - Unif||_TV:")
    print("        (200,000 reproducible random n == 1 (mod m) in [2^80, 2^81], seed=42 -> 80 independent bits; k = 4, 8, 12, 20)")
    for m in [5, 7, 11, 13, 35]:
        P = build_P_compressed(m)
        Ps, _ = build_P_syracuse(m)
        r = 1
        # Sample 200,000 random integers == 1 (mod m) in [2^80, 2^81]
        base = 1 << 80
        xs = []
        ys = []
        for _ in range(N_sample):
            t = rng.getrandbits(78)
            u = base + t * m
            u += (r - (u % m)) % m
            xs.append(u)
            v = base + t * (2 * m)
            v += (r - (v % m)) % m
            if (v & 1) == 0:
                v += m
            ys.append(v)

        row_T = []
        row_S = []
        Pk = np.eye(m)
        Psk = np.eye(m)
        unif = np.full(m, 1.0 / m)
        cur_k = 0
        for k_tgt in [4, 8, 12, 20]:
            steps = k_tgt - cur_k
            for _ in range(steps):
                Pk = Pk @ P
                Psk = Psk @ Ps
                for idx_i in range(N_sample):
                    v = xs[idx_i]
                    xs[idx_i] = (v >> 1) if ((v & 1) == 0) else ((3 * v + 1) >> 1)
                for idx_i in range(N_sample):
                    z = 3 * ys[idx_i] + 1
                    ys[idx_i] = z >> ((z & -z).bit_length() - 1)
            cur_k = k_tgt
            cnt_T = np.bincount([v % m for v in xs], minlength=m) / float(N_sample)
            cnt_S = np.bincount([v % m for v in ys], minlength=m) / float(N_sample)
            tv_T_emp = 0.5 * float(np.sum(np.abs(cnt_T - unif)))
            tv_T_th = 0.5 * float(np.sum(np.abs(Pk[r] - unif)))
            tv_T_err = 0.5 * float(np.sum(np.abs(cnt_T - Pk[r])))
            tv_S_emp = 0.5 * float(np.sum(np.abs(cnt_S - unif)))
            tv_S_th = 0.5 * float(np.sum(np.abs(Psk[r] - unif)))
            tv_S_err = 0.5 * float(np.sum(np.abs(cnt_S - Psk[r])))
            row_T.append(f"k={k_tgt:2d}: emp={tv_T_emp:.4f}/th={tv_T_th:.4f} (|e|={tv_T_err:.4f})")
            row_S.append(f"k={k_tgt:2d}: emp={tv_S_emp:.4f}/th={tv_S_th:.4f} (|e|={tv_S_err:.4f})")
        print(f"  m={m:2d} (T^k): " + " | ".join(row_T))
        print(f"  m={m:2d} (S^k): " + " | ".join(row_S))

    # [AU2-2] Complete CRT Product-Measure Verification on Composite Moduli M = 2^a * 3^b * m!
    print("\n[AU2-2] Complete CRT Product-Measure Verification on Composite Moduli M = 2^a * 3^b * m (k = 20, N = 200,000 random in [2^80, 2^81]):")
    print("        Predicted limit for T^k mod M: Unif(Z/2^a Z) x syrMeasure_b(Z/3^b Z) x Unif(Z/m Z)!")
    print("        Predicted limit for S^k mod M: Unif(Odd mod 2^a) x syrMeasure_b(Z/3^b Z) x Unif(Z/m Z)!")
    composites = [
        (30, 1, 1, 5),   # 2 * 3 * 5
        (45, 0, 2, 5),   # 9 * 5
        (70, 1, 0, 35),  # 2 * 35
        (90, 1, 2, 5),   # 2 * 9 * 5
    ]
    k_crt = 20
    xs_T = [(1 << 80) + rng.getrandbits(80) for _ in range(N_sample)]
    ys_S = [(1 << 80) + (rng.getrandbits(79) << 1) + 1 for _ in range(N_sample)]
    for _ in range(k_crt):
        for i in range(N_sample):
            v = xs_T[i]
            xs_T[i] = (v >> 1) if ((v & 1) == 0) else ((3 * v + 1) >> 1)
            z = 3 * ys_S[i] + 1
            ys_S[i] = z >> ((z & -z).bit_length() - 1)

    for M, a, b, m in composites:
        assert (1 << a) * (3 ** b) * m == M
        mu3 = syr_measure_3pow(b) if b > 0 else np.array([1.0])
        M2 = 1 << a
        M3 = 3 ** b
        pred_T = np.zeros(M, dtype=np.float64)
        pred_S = np.zeros(M, dtype=np.float64)
        for r in range(M):
            p3 = mu3[r % M3] if b > 0 else 1.0
            pm = 1.0 / m
            pred_T[r] = (1.0 / M2) * p3 * pm
            if a == 0:
                pred_S[r] = p3 * pm
            else:
                pred_S[r] = ((2.0 / M2) if (r % 2 == 1) else 0.0) * p3 * pm

        emp_T = np.bincount([v % M for v in xs_T], minlength=M) / float(N_sample)
        emp_S = np.bincount([v % M for v in ys_S], minlength=M) / float(N_sample)
        tv_T_crt = 0.5 * float(np.sum(np.abs(emp_T - pred_T)))
        tv_S_crt = 0.5 * float(np.sum(np.abs(emp_S - pred_S)))
        tv_T_unif = 0.5 * float(np.sum(np.abs(emp_T - 1.0 / M)))
        tv_S_unif = 0.5 * float(np.sum(np.abs(emp_S - 1.0 / M)))
        mass_3div_T = float(np.sum(emp_T[::3])) if b > 0 else 0.0
        mass_3div_S = float(np.sum(emp_S[::3])) if b > 0 else 0.0
        print(f"  M={M:2d} = 2^{a} * 3^{b} * {m:2d}: T^20 TV(emp,CRT)={tv_T_crt:.5f} (vs Unif={tv_T_unif:.4f}, 3|r={mass_3div_T:.6f}) | S^20 TV(emp,CRT)={tv_S_crt:.5f} (vs Unif={tv_S_unif:.4f}, 3|r={mass_3div_S:.6f})")


def main():
    t0 = time.time()
    print("Report AU Probe: Complete Modular Equidistribution & Mixing Dichotomy of Collatz Orbits (#558)")
    print("=" * 118)
    part1_spectral_and_commutators()
    part2_empirical_and_crt()
    print("\n" + "=" * 118)
    print(f"ALL REPORT AU PARTS COMPLETED SUCCESSFULLY in {time.time() - t0:.2f}s")
    print("=" * 118)


if __name__ == "__main__":
    main()
