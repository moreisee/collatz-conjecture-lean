#!/usr/bin/env python3
r"""
fusscatalan_wald_and_hurwitz_probe.py
=====================================
Report BK Probe (#657):
  PART 1 — [BK1] Blueprint Audit for Collatz/FussCatalanStoppingTimeAndWald.lean:
           1. Exact Fuss-Catalan / Raney stopping time sigma_d(w) := min {k >= 1 : d * o_k(w) < k} on Fin(2^k) (d = 2, 3, 4):
              - Critical parity catch: (2^d n + 1)/2 is NOT integer-valued on odd n; instead sigma_d majorizes EVERY odd-a
                map T_{a, 1} with a < 2^d (a = 3 dominated by d = 2 Catalan; a = 5, 7 dominated by d = 3 golden-ratio Fuss-Catalan!).
              - Exact Fuss-Catalan distribution P(sigma_d = d*m + 1) == C(d*m, m) / (((d - 1)*m + 1) * 2^{d*m + 1}),
              - Exact d = 2 telescoping tail P(sigma_2 > 2m + 1) == C(2m + 1, m) / 2^{2m + 1} (pure-combinatorial Terras proof!),
              - Exact stopping probability p_d = (1/2)(1 + p_d^d) (p_2 = 1, p_3 = phi^{-1}, p_4 = 0.543689...) & exact
                expectation E[sigma_d * 1_{fin}] == p_d / (1 - (d/2) p_d^{d-1}) (d = 3: exact 1 + 1/sqrt(5), cond: 1 + 3/sqrt(5)!).
           2. Exact finite-horizon Optional Stopping, Wald's 1st & 2nd Identities, 3x + 1 Mean-Overshoot Identity,
              Doob Maximal L^2 Inequality, & Azuma-Hoeffding Maximal Bound on Fin(2^N) (exact Fraction checks, N = 1..12;
              3x + 1 DP up to N = 200 converging to E[sigma] = 3.4926...).
  PART 2 — [BK2] Non-Commutative Hurwitz & Lipschitz Quaternion Collatz (pi = 1 + i, H_H / P_2 ~= F_4):
           1. Lipschitz vs Hurwitz norm-parity dichotomy: on H_L, (1+i)|_L q <=> (1+i)|_R q <=> Even(a+b) & Even(c+d)
              (quotient F_2[eps]/(eps^2), 1+j has even norm 2 yet 1+j notin (1+i)H_L!), whereas on Hurwitz H_H,
              (1+i)|_L q <=> (1+i)|_R q <=> 2 | N(q) and H_H / P_2 ~= F_4 = {0, 1, w, w^2} (all 3 nonzero reps are units!).
           2. Exact (1+i)-adic F_4-shift bijection Phi_4 : H_H / P_2^4 -> F_4^4 (256/256) for T_{1,L/R}, T_{j,L/R}, T_{3,L/R}.
           3. Unconditional 3-line global Lyapunov box N(q) <= 5 (313 Hurwitz quaternions; (sqrt(N)+1)^2/2 < N for N >= 6)
              revealing a STARK NON-COMMUTATIVE LEFT-vs-RIGHT PHASE SPLIT at u = j:
              T_{j, L} converges GLOBALLY to unique fixed point {0} ([1]), while T_{j, R} splits into 3 cycles ([1, 4, 4])!
"""

import math
import time
from fractions import Fraction


# ==============================================================================
# PART 1: [BK1] FUSS-CATALAN STOPPING TIME, WALD'S IDENTITIES, & DOOB/AZUMA
# ==============================================================================

def part1_fusscatalan_and_wald():
    print("=" * 130)
    print("PART 1: [BK1] BLUEPRINT AUDIT FOR Collatz/FussCatalanStoppingTimeAndWald.lean (FUSS-CATALAN, WALD, DOOB, AZUMA)")
    print("=" * 130)

    # 1. Exact Fuss-Catalan distribution on Fin(2^N) (d = 2, 3, 4; N = 12), d = 2 telescoping tail, & algebraic roots p_d!
    print("\n  1. Exact Fuss-Catalan Stopping Time sigma_d(w) = min{k >= 1 : d * o_k(w) < k} (d = 2, 3, 4, 5):")
    print("     - PARITY CATCH: (2^d n + 1)/2 is NOT an integer on odd n; sigma_d is the exact Terras majorant for ALL odd a < 2^d")
    print("       (sigma^{(3x+1)} <= sigma_2 pointwise -> Catalan proof of Terras density-1; sigma^{(5x+1)}, sigma^{(7x+1)} <= sigma_3 -> p >= phi^{-1}!).")
    N_fc = 12
    M_fc = 1 << N_fc
    for d in [2, 3, 4]:
        counts = [0] * (N_fc + 2)
        for w in range(M_fc):
            o = 0
            st = N_fc + 1
            for k in range(1, N_fc + 1):
                o += (w >> (k - 1)) & 1
                if d * o < k:
                    st = k
                    break
            counts[st] += 1
        for k in range(1, N_fc + 1):
            if (k - 1) % d != 0:
                assert counts[k] == 0
            else:
                m = (k - 1) // d
                fc = math.comb(d * m, m) // ((d - 1) * m + 1)
                assert Fraction(counts[k], M_fc) == Fraction(fc, 1 << k)
        if d == 2:
            for m in range(6):
                tail = Fraction(sum(counts[2 * m + 2:]), M_fc)
                assert tail == Fraction(math.comb(2 * m + 1, m), 1 << (2 * m + 1))

    # Algebraic stopping probability p_d = (1/2)(1 + p_d^d) & exact expectation E[sigma_d * 1_{fin}] = p_d / (1 - (d/2) p_d^{d-1})!
    print("     - VERIFIED EXACTLY (Fin 2^12, exact Fraction): P(sigma_d = d*m + 1) == C(d*m, m) / (((d - 1)*m + 1) * 2^{d*m + 1}) for d = 2, 3, 4!")
    print("     - VERIFIED EXACTLY (d = 2 telescoping tail): P(sigma_2 > 2m + 1) == C(2m + 1, m) / 2^{2m + 1} (<= 1/sqrt(pi*m)) for m = 0..5!")
    print("     d |   p_d (root of p=(1+p^d)/2)  | E[sigma_d * 1_fin] (series == formula) | E[sigma_d | fin]       | Terras majorant")
    print("    " + "-" * 114)
    for d in [2, 3, 4, 5]:
        if d == 2:
            print(f"     {d} | 1.0000000000 (exact 1)         | +infinity (diverges like sum m^-1/2)   | +infinity              | 3x+1 (a=3 < 4)")
            continue
        # Solve p = (1 + p^d)/2 in (1/2, 1)
        lo, hi = 0.5, 1.0 - 1e-12
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if 0.5 * (1.0 + mid ** d) > mid:
                lo = mid
            else:
                hi = mid
        pd = 0.5 * (lo + hi)
        s_p = 0.0
        s_e = 0.0
        for m in range(180):
            k = d * m + 1
            pr = (math.comb(d * m, m) // ((d - 1) * m + 1)) / (2.0 ** k)
            s_p += pr
            s_e += k * pr
        e_form = pd / (1.0 - 0.5 * d * (pd ** (d - 1)))
        assert abs(s_p - pd) < 1e-12 and abs(s_e - e_form) < 1e-11
        if d == 3:
            phi_inv = (math.sqrt(5) - 1.0) / 2.0
            assert abs(pd - phi_inv) < 1e-12
            assert abs(e_form - (1.0 + 1.0 / math.sqrt(5))) < 1e-12
            assert abs(e_form / pd - (1.0 + 3.0 / math.sqrt(5))) < 1e-12
            tag_p = f"{pd:.10f} (exact phi^-1)"
            tag_c = f"{e_form/pd:.10f} (1+3/sqrt5)"
            maj = "5x+1, 7x+1 (< 8)"
        else:
            tag_p = f"{pd:.10f}               "
            tag_c = f"{e_form/pd:.10f}            "
            maj = f"odd a < {1 << d}"
        print(f"     {d} | {tag_p} | {e_form:.10f} (err {abs(s_e - e_form):.1e})         | {tag_c} | {maj}")

    # 2. Exact Wald 1st & 2nd Identities, Doob Maximal L^2 Inequality, & Azuma-Hoeffding on Fin(2^N) (N = 1..12)!
    print("\n  2. Exact Finite-Horizon Wald's 1st & 2nd Identities, Doob Maximal L^2, & Azuma-Hoeffding on Fin(2^N) (EXACT Fractions, N = 1..12):")
    # Test Wald 1 & 2 on THREE distinct adapted stopping times: (a) 3x+1 sigma ^ N, (b) Catalan sigma_2 ^ N, (c) Fuss-Catalan sigma_3 ^ N!
    for N in range(1, 13):
        M = 1 << N
        for kind in ("3x+1", "d=2", "d=3"):
            sum_tau = 0
            sum_o = 0
            sum_dev2_4 = 0  # 4 * (o_tau - tau/2)^2 = (2 o_tau - tau)^2!
            for w in range(M):
                o = 0
                tau = N
                for k in range(1, N + 1):
                    o += (w >> (k - 1)) & 1
                    cond = (3 ** o < (1 << k)) if kind == "3x+1" else ((2 if kind == "d=2" else 3) * o < k)
                    if cond:
                        tau = k
                        break
                sum_tau += tau
                sum_o += o
                diff = 2 * o - tau
                sum_dev2_4 += diff * diff
            # Exact Wald 1: E[o_tau] == (1/2) E[tau]  <=>  2 * sum_o == sum_tau!
            assert 2 * sum_o == sum_tau, f"Wald 1 failed at N={N}, {kind}"
            # Exact Wald 2: E[(o_tau - tau/2)^2] == (1/4) E[tau]  <=>  sum (2 o_tau - tau)^2 == sum_tau!
            assert sum_dev2_4 == sum_tau, f"Wald 2 failed at N={N}, {kind}"
    print("     - WALD 1 (E[o_tau] == (1/2) E[tau]) & WALD 2 (E[(o_tau - tau/2)^2] == (1/4) E[tau]):")
    print("       VERIFIED WITH EXACT ZERO ERROR (exact integer sums!) across N = 1..12 for ALL 3 stopping times (3x+1, d=2, d=3)!")

    # Exact Doob L^2 maximal ratio & Azuma-Hoeffding maximal check for N = 2, 4, 6, 8, 10, 12!
    print("\n     Exact Doob Maximal L^2 Ratio E[(max_{j<=N} |M_j|)^2] / E[M_N^2] (<= 4) & Azuma-Hoeffding Check (M_j = o_j - j/2):")
    print("       N  | E[M_N^2] (=N/4) | E[(max|M_j|)^2] | Doob ratio (<=4) | max_lam P(max|M_j|>=lam) / (2 exp(-2 lam^2/N))")
    print("     " + "-" * 102)
    for N in [2, 4, 6, 8, 10, 12]:
        M = 1 << N
        max_abs2_sum = 0  # sum of (2 * max|M_j|)^2 = max|2 o_j - j|^2
        max_hist = [0] * (N + 1)
        for w in range(M):
            cur = 0
            mx = 0
            for k in range(1, N + 1):
                cur += 1 if ((w >> (k - 1)) & 1) else -1
                ac = abs(cur)
                if ac > mx:
                    mx = ac
            max_abs2_sum += mx * mx
            max_hist[mx] += 1
        e_mn2 = Fraction(N, 4)
        e_max2 = Fraction(max_abs2_sum, 4 * M)
        ratio = e_max2 / e_mn2
        assert ratio <= 4
        # Check Azuma-Hoeffding for all lam = s / 2 (s = 1..N): P(max |2 o_j - j| >= s) <= 2 exp(-s^2 / (2 N))!
        worst_az = 0.0
        for s in range(1, N + 1):
            tail_p = sum(max_hist[s:]) / M
            az_b = 2.0 * math.exp(-(s * s) / (2.0 * N))
            assert tail_p <= az_b + 1e-15
            worst_az = max(worst_az, tail_p / az_b)
        print(f"      {N:2d}  | {float(e_mn2):15.4f} | {float(e_max2):15.5f} |      {float(ratio):7.5f}     |                    {worst_az:7.5f} (<= 1)")

    # 3. Exact 3x + 1 Stopping-Time Mean-Overshoot Identity DP (N = 1..200)!
    print("\n  3. Exact 3x + 1 Mean-Overshoot Identity E[sigma ^ N] == (2/log(4/3)) * E[log(2^{sigma^N} / 3^{o_{sigma^N}})] (DP, N = 1..200):")
    dp = {0: 1}
    e_sig = 0.0
    e_log = 0.0
    rows = []
    for N in range(1, 201):
        new_dp = {}
        for o, cnt in dp.items():
            if 3 ** o < (1 << N):
                p = cnt / (1 << N)
                e_sig += N * p
                e_log += math.log((1 << N) / (3 ** o)) * p
            else:
                new_dp[o] = new_dp.get(o, 0) + cnt
            new_dp[o + 1] = new_dp.get(o + 1, 0) + cnt
        dp = new_dp
        if N in (4, 8, 12, 20, 40, 80, 120, 200):
            p_tail = sum(dp.values()) / (1 << N)
            trunc_e = e_sig + N * p_tail
            trunc_log = e_log + sum(math.log((1 << N) / (3 ** o)) * cnt / (1 << N) for o, cnt in dp.items())
            rhs = (2.0 / math.log(4.0 / 3.0)) * trunc_log
            assert abs(trunc_e - rhs) < 1e-11
            rows.append(f"N={N}: {trunc_e:.6f} (tail={p_tail:.2e})")
    print("     - " + " | ".join(rows[:4]))
    print("     - " + " | ".join(rows[4:]) + "  => lim E[sigma] = 3.4926... (exact identity err < 1e-11!)")


# ==============================================================================
# PART 2: [BK2] NON-COMMUTATIVE HURWITZ & LIPSCHITZ QUATERNION COLLATZ (pi=1+i)
# ==============================================================================

def h_mul(x, y):
    """Hurwitz quaternion product (stored as 2*(a,b,c,d) in Z^4 with all 4 entries same parity)."""
    a, b, c, d = x
    e, f, g, h = y
    return (
        (a * e - b * f - c * g - d * h) // 2,
        (a * f + b * e + c * h - d * g) // 2,
        (a * g - b * h + c * e + d * f) // 2,
        (a * h + b * g - c * f + d * e) // 2,
    )


def h_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def h_norm(x):
    return (x[0] * x[0] + x[1] * x[1] + x[2] * x[2] + x[3] * x[3]) // 4


def h_fmt(x):
    if x[0] % 2 == 0:
        return f"({x[0]//2},{x[1]//2},{x[2]//2},{x[3]//2})"
    return f"({x[0]},{x[1]},{x[2]},{x[3]})/2"


def part2_hurwitz_quaternion_collatz():
    print("\n" + "=" * 130)
    print("PART 2: [BK2] NON-COMMUTATIVE LIPSCHITZ & HURWITZ QUATERNION COLLATZ (pi = 1 + i, Norm 2, Index 4, H_H/P_2 ~= F_4)")
    print("=" * 130)

    pi = (2, 2, 0, 0)       # 1 + i
    pi_bar = (2, -2, 0, 0)  # 1 - i
    w = (1, 1, 1, 1)        # (1 + i + j + k)/2
    w2 = (-1, 1, 1, 1)      # (-1 + i + j + k)/2 = w^2 = w - 1
    assert h_mul(w, w) == w2 and h_mul(w, w2) == (-2, 0, 0, 0)  # w^3 = -1
    reps = [(0, 0, 0, 0), (2, 0, 0, 0), w, w2]

    def div_L_H(q):
        p = h_mul(pi_bar, q)
        if all(v % 2 == 0 for v in p):
            res = tuple(v // 2 for v in p)
            if len({v % 2 for v in res}) == 1:
                return res
        return None

    def div_R_H(q):
        p = h_mul(q, pi_bar)
        if all(v % 2 == 0 for v in p):
            res = tuple(v // 2 for v in p)
            if len({v % 2 for v in res}) == 1:
                return res
        return None

    # 1. Lipschitz vs Hurwitz norm-parity dichotomy!
    # Lipschitz (1 + j) = (2, 0, 2, 0): N = 2 (even!), yet (1-i)(1+j)/2 = (1-i+j-k)/2 in H_H \ H_L!
    one_plus_j = (2, 0, 2, 0)
    assert h_norm(one_plus_j) == 2
    assert div_L_H(one_plus_j) == (1, -1, 1, -1)  # half-integer (NOT Lipschitz!)
    assert div_R_H(one_plus_j) == (1, -1, 1, 1)   # DIFFERENT half-integer quotient!

    # Generate full Lyapunov box N(q) <= 5 (and N(q) <= 10 for expansive u = 3)
    box5 = []
    box10 = []
    for a in range(-6, 7):
        for b in range(-6, 7):
            if (a - b) % 2 != 0:
                continue
            for c in range(-6, 7):
                if (a - c) % 2 != 0:
                    continue
                for d in range(-6, 7):
                    if (a - d) % 2 != 0:
                        continue
                    q = (a, b, c, d)
                    nq = h_norm(q)
                    if nq <= 10:
                        box10.append(q)
                        if nq <= 5:
                            box5.append(q)
    units24 = [q for q in box5 if h_norm(q) == 1]
    assert len(units24) == 24 and len(box5) == 313 and len(box10) == 1081

    # Verify norm-parity divisibility & unique F_4 coset on ALL 1081 Hurwitz quaternions!
    for q in box10:
        ev = (h_norm(q) % 2 == 0)
        assert (div_L_H(q) is not None) == ev == (div_R_H(q) is not None)
        assert sum(1 for r in reps if h_norm(h_add(q, r)) % 2 == 0) == 1
    print("\n  1. Lipschitz vs Hurwitz Norm-Parity & Residue-Field Dichotomy:")
    print(f"     - Lipschitz H_L = Z[i,j,k]: (1+i)|_L q <=> (1+i)|_R q <=> Even(a+b) & Even(c+d) (index 4, H_L/P_2 ~= F_2[eps]/(eps^2));")
    print(f"       1 + j has EVEN norm 2 yet (1+i)^{{-1}}(1+j) = {h_fmt(div_L_H(one_plus_j))} != {h_fmt(div_R_H(one_plus_j))} = (1+j)(1+i)^{{-1}} (both in H_H \\ H_L!).")
    print(f"     - Hurwitz H_H = Z[i,j,k,w]: VERIFIED across all {len(box10)} elements (N<=10, {len(units24)} units): (1+i)|_L q <=> (1+i)|_R q <=> 2 | N(q),")
    print(f"       and H_H / P_2 ~= F_4 = {{0, 1, w, w^2}} (exact finite field; all 3 nonzero reps have norm 1!).")

    def make_T(u_val, side):
        def T(q):
            if h_norm(q) % 2 == 0:
                return div_L_H(q) if side == "L" else div_R_H(q)
            uq = h_mul(u_val, q) if side == "L" else h_mul(q, u_val)
            for r in reps[1:]:
                s = h_add(uq, r)
                if h_norm(s) % 2 == 0:
                    return div_L_H(s) if side == "L" else div_R_H(s)
        return T

    # 2. Exact (1+i)-adic F_4^4 bijection on H_H / P_2^4 (256 elements)!
    pi_pows = [(2, 0, 0, 0)]
    for _ in range(4):
        pi_pows.append(h_mul(pi_pows[-1], pi))
    elems256 = [
        h_add(h_add(a0, h_mul(a1, pi_pows[1])), h_add(h_mul(a2, pi_pows[2]), h_mul(a3, pi_pows[3])))
        for a0 in reps for a1 in reps for a2 in reps for a3 in reps
    ]
    for u_val in [(2, 0, 0, 0), (0, 0, 2, 0), w, (6, 0, 0, 0)]:
        for side in ("L", "R"):
            T = make_T(u_val, side)
            words = set()
            for q in elems256:
                cur = q
                wd = []
                for _ in range(4):
                    for ri, r in enumerate(reps):
                        if h_norm(h_add(cur, r)) % 2 == 0:
                            wd.append(ri)
                            break
                    cur = T(cur)
                words.add(tuple(wd))
            assert len(words) == 256
    print("\n  2. Exact Non-Commutative (1 + i)-Adic F_4-Shift Bijection:")
    print("     - VERIFIED 256/256 BIJECTIVE (Phi_4 : H_H / P_2^4 -> F_4^4) for ALL 8 maps T_{u, L/R} (u in {1, j, w, 3})!")

    # 3. Unconditional Global Lyapunov Contraction Box (N <= 5, 313 pts) & Non-Commutative Left-vs-Right Phase Split!
    print("\n  3. Unconditional Global Contraction (N >= 6 => N(T(q)) < N(q)) & STARK Non-Commutative Left-vs-Right Phase Split:")
    # Verify strict norm decrease on all 768 elements with 6 <= N(q) <= 10 for u in {1, j, w}!
    for u_val in [(2, 0, 0, 0), (0, 0, 2, 0), w]:
        for side in ("L", "R"):
            T = make_T(u_val, side)
            for q in box10:
                if h_norm(q) >= 6:
                    assert h_norm(T(q)) < h_norm(q)

    def classify_box(T, pts):
        cycs = set()
        esc = 0
        for q in pts:
            cur = q
            seen = {}
            ok = False
            for step in range(200):
                if cur in seen:
                    c = []
                    z = cur
                    while True:
                        c.append(z)
                        z = T(z)
                        if z == cur:
                            break
                    m_idx = c.index(min(c))
                    cyc_ord = tuple(c[m_idx:] + c[:m_idx])
                    for ii in range(len(cyc_ord)):
                        assert T(cyc_ord[ii]) == cyc_ord[(ii + 1) % len(cyc_ord)]
                    cycs.add(cyc_ord)
                    ok = True
                    break
                seen[cur] = step
                cur = T(cur)
                if h_norm(cur) > 10000:
                    break
            if not ok:
                esc += 1
        return sorted(cycs, key=lambda c: (len(c), c[0])), esc

    for name, u_val, pts in [
        ("u = 1 (central unit)", (2, 0, 0, 0), box5),
        ("u = j (non-central!)", (0, 0, 2, 0), box5),
        ("u = w (order-6 unit)", w, box5),
        ("u = 3 (expansive!)", (6, 0, 0, 0), box10),
    ]:
        cL, eL = classify_box(make_T(u_val, "L"), pts)
        cR, eR = classify_box(make_T(u_val, "R"), pts)
        print(f"     {name:22s}: T_L -> {len(cL)} cycs {[len(c) for c in cL]} (esc={eL}/{len(pts)}) | T_R -> {len(cR)} cycs {[len(c) for c in cR]} (esc={eR}/{len(pts)})")
        if name.startswith("u = j"):
            assert [len(c) for c in cL] == [1] and [len(c) for c in cR] == [1, 4, 4]
            for idx_c, cyc in enumerate(cR[1:], 1):
                print(f"       * T_{{j, R}} unit 4-cycle #{idx_c} (all N=1): " + " -> ".join(h_fmt(z) for z in cyc))
    print("     -> UNCONDITIONAL INFINITE-RING PHASE SPLIT: For ALL q in H_H (since N>=6 strictly contracts into the 313-pt box N<=5):")
    print("        T_{j, L} converges GLOBALLY to unique fixed point {0}, whereas T_{j, R} splits globally into {0} + TWO unit 4-cycles!")


def main():
    t0 = time.time()
    print("Report BK Probe: Fuss-Catalan Stopping Time, Wald/Doob/Azuma, & Non-Commutative Hurwitz Quaternion Collatz (#657)")
    print("=" * 130)
    part1_fusscatalan_and_wald()
    part2_hurwitz_quaternion_collatz()
    print("\n" + "=" * 130)
    print(f"ALL REPORT BK VERIFICATIONS PASSED in {time.time() - t0:.2f}s")
    print("=" * 130)


if __name__ == "__main__":
    main()
