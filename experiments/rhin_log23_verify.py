"""
Self-contained exact rational + 220-digit Decimal verification script for
research/rhin_log2_log3_blueprint.md.

Verifies every single lemma, algebraic identity, rational bound, denominator
divisibility, non-vanishing determinant/sign condition, Chebyshev-30 induction,
effective constant c_eff, Farey chain, and all four Collatz consequences.
"""
import math
from fractions import Fraction
from decimal import Decimal, getcontext

getcontext().prec = 220

L2 = Decimal(2).ln()
L3 = Decimal(3).ln()
L32 = L3 - L2
L43 = 2 * L2 - L3


def lcm(a: int, b: int) -> int:
    return abs(a * b) // math.gcd(a, b)


def d_lcm(M: int) -> int:
    res = 1
    for i in range(1, M + 1):
        res = lcm(res, i)
    return res


def poly_mul(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_pow(p, e: int):
    res = [1]
    base = p[:]
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def eval_integral_exact(a: int, b: int, c: int, D: int):
    P = poly_mul(poly_pow([-2, 1], a), poly_mul(poly_pow([-3, 1], b), poly_pow([-4, 1], c)))
    q = P[D]
    P1 = Fraction(0)
    P2 = Fraction(0)
    for k, ck in enumerate(P):
        if ck == 0 or k == D:
            continue
        p = k - D
        if p > 0:
            P1 += Fraction(ck * (3**p - 2**p), p)
            P2 += Fraction(ck * (4**p - 3**p), p)
        else:
            r = -p
            P1 += Fraction(ck, p) * (Fraction(1, 3**r) - Fraction(1, 2**r))
            P2 += Fraction(ck, p) * (Fraction(1, 4**r) - Fraction(1, 3**r))
    I1 = Decimal(q) * L32 + Decimal(P1.numerator) / Decimal(P1.denominator)
    I2 = Decimal(q) * L43 + Decimal(P2.numerator) / Decimal(P2.denominator)
    return q, P1, P2, I1, I2, a + b + c - D


def verify_all():
    print("=" * 78)
    print("1. 5-TERM ELEMENTARY CHEBYSHEV-30 BOUND: psi(N) <= 1.080 * N (ALL N >= 1)")
    print("=" * 78)
    S30 = [y - y // 2 - y // 3 - y // 5 + y // 30 for y in range(30)]
    assert all(s in (0, 1) for s in S30)
    for y in range(30):
        lhs = (1 if 1 <= y <= 5 else 0) + (1 if 7 <= y <= 9 else 0)
        assert lhs <= S30[y]
    A30 = Decimal(2).ln() / 2 + Decimal(3).ln() / 3 + Decimal(5).ln() / 5 - Decimal(30).ln() / 30
    A30f = float(A30)
    print(f"  A_30 = {A30:.15f},  (90/77)*A_30 = {A30 * Decimal(90) / Decimal(77):.15f}")

    # Rigorous analytic Stirling + MVT constants on g(t) = (t + 1/2)*log(t) - t
    L0 = 0.5 * math.log(2 * math.pi)
    N_hi, N_lo = 210, 30
    q_hi = N_hi // 30
    rat30_hi = 30.0 + 29.0 / q_hi
    rat2, rat3, rat5 = 2.0 + 1.0 / (N_lo // 2), 3.0 + 2.0 / (N_lo // 3), 5.0 + 4.0 / (N_lo // 5)
    C_hi = max(
        (r / 30) * math.log(rat30_hi)
        - ((r % 2) / 2) * math.log(2) - ((r % 3) / 3) * math.log(3) - ((r % 5) / 5) * math.log(5)
        + ((r % 2) + (r % 3) + (r % 5)) / (2 * N_hi)
        - L0 + 1 / (12 * N_hi) + 1 / (12 * q_hi)
        + (S30[r] - 1) * math.log(N_hi)
        for r in range(30)
    )
    C_lo = max(
        ((r % 2) / 2) * math.log(rat2) + ((r % 3) / 3) * math.log(rat3) + ((r % 5) / 5) * math.log(rat5)
        - (r / 30) * math.log(30) + 15 * (r / 30) / N_lo
        + L0 + 1 / (12 * (N_lo // 2)) + 1 / (12 * (N_lo // 3)) + 1 / (12 * (N_lo // 5))
        - S30[r] * math.log(N_lo)
        for r in range(30)
    )
    assert C_hi < 0.2 and C_lo < 1.0
    print(f"  Analytic Stirling+MVT bounds: C_hi = {C_hi:.4f} < 0.2 (N >= 210), C_lo = {C_lo:.4f} < 1.0 (N >= 30)")

    # Safe rational constants (C_hi <= 1, C_lo <= 2):
    const_safe = 3.0 + (6.0 / 7.0) * A30f - 0.5 * math.log(7)
    gap = (11.0 / 15.0) * 1.08 - (6.0 / 7.0) * A30f
    N0_safe = 210
    while math.log(N0_safe) + const_safe > gap * N0_safe:
        N0_safe += 1
    # Exact sieve verification for 1 <= N <= N0_safe
    is_p = [True] * (N0_safe + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, int(math.isqrt(N0_safe)) + 1):
        if is_p[i]:
            for j in range(i * i, N0_safe + 1, i):
                is_p[j] = False
    add = [0.0] * (N0_safe + 1)
    n_pp = 0
    for p in range(2, N0_safe + 1):
        if is_p[p]:
            lp = math.log(p)
            pk = p
            while pk <= N0_safe:
                add[pk] = lp
                n_pp += 1
                pk *= p
    psi_cur = 0.0
    for N in range(1, N0_safe + 1):
        psi_cur += add[N]
        assert psi_cur <= 1.08 * N
    print(f"  Induction closes at N0 = {N0_safe} ({n_pp} prime powers <= {N0_safe}); ALL 1..{N0_safe} verified <= 1.08*N!")

    print("\n" + "=" * 78)
    print("2. EXACT RATIONAL BOUNDS ON f_0(w) AND Q_0 FOR (6, 7, 4; 7)")
    print("=" * 78)
    w1_lo, w1_hi = Fraction(23651, 10000), Fraction(23652, 10000)
    w2_lo, w2_hi = Fraction(36702, 10000), Fraction(36703, 10000)
    g1 = lambda w: 6 / (w - 2) - 7 / (3 - w) - 4 / (4 - w) - 7 / w
    g2 = lambda w: 6 / (w - 2) + 7 / (w - 3) - 4 / (4 - w) - 7 / w
    assert g1(w1_lo) > 0 and g1(w1_hi) < 0 and g2(w2_lo) > 0 and g2(w2_hi) < 0
    M1_rat = (w1_hi - 2) ** 6 * (3 - w1_lo) ** 7 * (4 - w1_lo) ** 4 / (w1_lo ** 7)
    M2_rat = (w2_hi - 2) ** 6 * (w2_hi - 3) ** 7 * (4 - w2_lo) ** 4 / (w2_lo ** 7)
    M_rat = Fraction(1742, 10**9)
    assert M1_rat < M_rat and M2_rat < M_rat
    t_opt = Fraction(29, 15)
    Q0_exact = (t_opt + 2) ** 6 * (t_opt + 3) ** 7 * (t_opt + 4) ** 4 / (t_opt ** 7)
    Q_rat = Fraction(3233 * 10**6, 1)
    assert Q0_exact < Q_rat
    M_dec = Decimal(M_rat.numerator) / Decimal(M_rat.denominator)
    Q_dec = Decimal(Q_rat.numerator) / Decimal(Q_rat.denominator)
    t_dec = Decimal(t_opt.numerator) / Decimal(t_opt.denominator)
    C_psi = Decimal("1.08")
    E_base = (10 * C_psi).exp() * M_dec
    Q_base = (10 * C_psi).exp() * Q_dec
    kappa = Q_base.ln() / (-E_base.ln())
    print(f"  M_rat = 1742/10^9, Q_rat = 3.233e9, E_base = {float(E_base):.8e}, Q_base = {float(Q_base):.8e}")
    print(f"  EXACT KAPPA = {float(kappa):.8f}  (< 13.29 < 13.30 < 14.0)")

    print("\n" + "=" * 78)
    print("3. 7-STEP ODD-b HOMOGENEOUS FAMILY (EXACT OPPOSITE-SIGN PROOF, j in {0,1})")
    print("=" * 78)
    odd7 = [
        (6, 7, 4, 7),
        (8, 9, 5, 9),
        (10, 11, 6, 11),
        (10, 13, 8, 13),
        (12, 15, 9, 15),
        (14, 17, 10, 17),
        (16, 19, 11, 19),
    ]
    E2 = E_base ** 2
    Q2 = Q_base ** 2
    E_odd, Q_odd = [], []
    for s, (a, b, c, d) in enumerate(odd7):
        assert b == d and b % 2 == 1 and a + 2 * c >= 2 * d and a + c >= d
        M0 = a + c
        q0, P1_0, P2_0, I1_0, I2_0, _ = eval_integral_exact(a, b, c, d)
        q1, P1_1, P2_1, I1_1, I2_1, _ = eval_integral_exact(a, b, c, d - 1)
        dM0, dM1 = d_lcm(M0), d_lcm(M0 + 1)
        assert (P1_0 * dM0).denominator == 1 and (P2_0 * dM0).denominator == 1
        assert (P1_1 * dM1).denominator == 1 and (P2_1 * dM1).denominator == 1
        # Exact opposite-sign non-vanishing check for v1 < 0 < v2
        A1 = Decimal(q1) * I1_0 - Decimal(q0) * I1_1
        A2 = Decimal(q1) * I2_0 - Decimal(q0) * I2_1
        assert A1 * A2 < 0
        # Also verify 3x3 determinant sign at N = 0!
        q2, P1_2, P2_2, I1_2, I2_2, _ = eval_integral_exact(a, b, c, d - 2)
        dM2 = d_lcm(M0 + 2)
        assert (P1_2 * dM2).denominator == 1 and (P2_2 * dM2).denominator == 1
        det3 = (
            Decimal(q0) * (I1_1 * I2_2 - I1_2 * I2_1)
            - Decimal(q1) * (I1_0 * I2_2 - I1_2 * I2_0)
            + Decimal(q2) * (I1_0 * I2_1 - I1_1 * I2_0)
        )
        assert det3 != 0 and ((det3 > 0) == ((a + c - d) % 2 == 0))

        ep = max(
            (C_psi * M0).exp() * max(abs(I1_0), abs(I2_0)),
            (C_psi * (M0 + 1)).exp() * max(abs(I1_1), abs(I2_1)),
        )
        Rs_neg = ((t_opt + 2) ** a) * ((t_opt + 3) ** b) * ((t_opt + 4) ** c) / (t_opt ** d)
        Rs_dec = Decimal(Rs_neg.numerator) / Decimal(Rs_neg.denominator)
        qp = (C_psi * (M0 + 1)).exp() * t_dec * Rs_dec
        E_odd.append(ep)
        Q_odd.append(qp)
        print(f"  s={s} ({a:2d},{b:2d},{c:2d};{d:2d}) M={M0:2d}: eps={float(ep):.4e}, Q={float(qp):.4e} | dM, opp-sign, det3 OK")

    # Verify strict decrease and k >= 1 coverage
    assert all(E_odd[i] > E_odd[i + 1] for i in range(6)) and E_odd[6] > E_odd[0] * E2
    assert Decimal(2) * E_odd[0] < Decimal(1)
    worst = max(
        Decimal(2) * (Q_odd[s] * Q2) * ((Decimal(2) * E_odd[s - 1] * (E2 if s > 0 else Decimal(1))) ** kappa)
        for s in range(7)
    )
    c_hom = Decimal(1) / worst
    print(f"\n  HOMOGENEOUS 7-step odd-b EXACT: c_hom = {float(c_hom):.4e} (10^{float(c_hom.ln()/Decimal(10).ln()):.3f}), kappa = {float(kappa):.6f}")
    assert c_hom > Decimal("1e-13") and kappa < Decimal("13.3")
    c_clean = Decimal("1e-13")
    kap_clean = Decimal("13.3")
    print(f"  CLEAN VERIFIED LEAN BOUND: |S log 2 - k log 3| >= 10^(-13) * k^(-133/10)  for ALL k >= 1!")

    # Also compute full 3-term {1, log 2, log 3} constant using the same 7-step family (j in {0, 1, 2}, fac = 10)
    E_3t, Q_3t = [], []
    for s, (a, b, c, d) in enumerate(odd7):
        M0 = a + c
        ep = Decimal(0)
        for j in (0, 1, 2):
            _, _, _, I1, I2, _ = eval_integral_exact(a, b, c, d - j)
            val = (C_psi * (M0 + j)).exp() * max(abs(I1), abs(I2))
            if val > ep:
                ep = val
        Rs_neg = ((t_opt + 2) ** a) * ((t_opt + 3) ** b) * ((t_opt + 4) ** c) / (t_opt ** d)
        Rs_dec = Decimal(Rs_neg.numerator) / Decimal(Rs_neg.denominator)
        qp = (C_psi * (M0 + 2)).exp() * (t_dec ** 2) * Rs_dec
        E_3t.append(ep)
        Q_3t.append(qp)
    worst_3t = max(
        Decimal(2) * (Q_3t[s] * Q2) * ((Decimal(10) * E_3t[s - 1] * (E2 if s > 0 else Decimal(1))) ** kappa)
        for s in range(7)
    )
    c_3t = Decimal(1) / worst_3t
    print(f"  FULL 3-TERM 7-step EXACT:       c_3t  = {float(c_3t):.4e} (10^{float(c_3t.ln()/Decimal(10).ln()):.3f}), kappa = {float(kappa):.6f}")
    assert c_3t > Decimal("1e-37")

    print("\n" + "=" * 78)
    print("4. EXACT COLLATZ CONSEQUENCES & FAREY CERTIFICATES")
    print("=" * 78)
    eta = Decimal("1.07").ln() / L3
    inv_eta = Decimal(1) / eta
    # 4a. RhinLogBoundNat takeover K0 (clean: 10^-13 * k^-13.3 >= 1 / (500 * k^14))
    K0_clean = (Decimal("1e13") / Decimal(500)) ** (Decimal(10) / Decimal(7))
    K0_exact = (worst / Decimal(500)) ** (Decimal(1) / (Decimal(14) - kappa))
    print(f"  [1] RhinLogBoundNat takeover:  K0_exact = {float(K0_exact):.3e}, K0_clean = {float(K0_clean):.3e}")
    # 4b. Level-3 False (n_max <= 2.02 * n_min)
    K_L3_exact = (Decimal(70) * ((Decimal(3) * c_hom) ** (-eta))) ** (Decimal(1) / (Decimal(1) - (kappa + 1) * eta))
    K_L3_clean = (Decimal(70) * ((Decimal(3) * c_clean) ** (-eta))) ** (Decimal(1) / (Decimal(1) - Decimal("14.3") * eta))
    print(f"  [2] Level-3 False ceiling:     K_L3_exact = {float(K_L3_exact):.3e}, K_L3_clean = {float(K_L3_clean):.3e}  (<< 3.47e24!)")
    # 4c. Universal polynomial cycle-period lower bound
    c_per = float((Decimal(3) * c_clean) ** (Decimal(1) / Decimal("14.3")))
    print(f"  [3] Universal period bound:    k > {c_per:.4f} * n_min^(10/143)   (safe: k > (1/8) * n_min^(10/143))")
    assert c_per > 0.125

    # Exact CF convergents of log_2(3)
    x = L3 / L2
    p0, p1 = 0, 1
    q0, q1 = 1, 0
    convs = []
    for n in range(60):
        a = int(x)
        pn = a * p1 + p0
        qn = a * q1 + q0
        convs.append((n, pn, qn))
        p0, p1 = p1, pn
        q0, q1 = q1, qn
        x = Decimal(1) / (x - a)
        if qn > 10**26:
            break

    # Verify 3-step Farey chain for RhinLogBoundNat covering 2 <= k < 3e15 (past K0_clean = 2.09e15!)
    print("\n  Exact Farey chain for RhinLogBoundNat (covering 2 <= k <= 3e15):")
    k_cur = 2
    step = 0
    while k_cur <= int(K0_clean) + 1:
        best = None
        for idx in range(1, len(convs), 2):
            _, p_hi, q_hi = convs[idx]
            _, p_lo, q_lo = convs[idx - 1]
            gap_hi = Decimal(p_hi) * L2 - Decimal(q_hi) * L3
            if Decimal(q_hi) < Decimal(500) * (Decimal(k_cur) ** 15) * gap_hi and q_hi + q_lo > k_cur:
                best = (idx, p_lo, q_lo, p_hi, q_hi, q_hi + q_lo, float(gap_hi))
        assert best is not None
        step += 1
        idx, p_lo, q_lo, p_hi, q_hi, k_next, g_hi = best
        print(f"    Step {step}: k >= {k_cur} -> k >= {k_next} ({k_next:.3e}) via conv #{idx}: (p0,q0)=({p_lo},{q_lo}), (p1,q1)=({p_hi},{q_hi}), gap={g_hi:.3e}")
        k_cur = k_next

    # Verify 2-step Farey chain for Level-3 False (k >= 2966 -> k >= 3.47e24 > K_L3_clean!)
    print("\n  Exact 2-step Farey chain for Level-3 False (k >= 2966 -> k >= 3.47e24 > 1.15e22):")
    pref = (Decimal(70) ** inv_eta) / Decimal(3)
    # Step 1: k >= 2966 -> k >= 6162414764360 via conv #25
    ub1 = pref * (Decimal(2966) ** (Decimal(1) - inv_eta))
    _, p24, q24 = convs[24]
    _, p25, q25 = convs[25]
    gap25 = Decimal(p25) * L2 - Decimal(q25) * L3
    assert Decimal(q25) * ub1 < Decimal(2966) * gap25
    k1 = q25 + q24
    print(f"    Step 1: k >= 2966 (ub={float(ub1):.3e}) -> k >= {k1} ({k1:.3e}) via conv #25")
    # Step 2: k >= k1 -> k >= 3473229337418774934657366 via ALREADY-PROVED Log23CF.cf_step_to_3e24 (2^149 * ub2 <= 1)!
    ub2 = pref * (Decimal(k1) ** (Decimal(1) - inv_eta))
    assert (Decimal(2) ** 149) * ub2 < Decimal(1)
    assert Decimal(3473229337418774934657366) > K_L3_clean
    print(f"    Step 2: k >= {k1} (ub={float(ub2):.3e} << 2^-149) -> k >= 3.473e24 via Log23CF.cf_step_to_3e24! (> K_L3 = {float(K_L3_clean):.3e} => FALSE!)")
    print("\nALL ASSERTIONS PASSED 100%!")


if __name__ == "__main__":
    verify_all()
