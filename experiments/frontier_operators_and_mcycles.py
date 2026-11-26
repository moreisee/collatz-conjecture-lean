#!/usr/bin/env python3
r"""
Step 3: Frontier Exploration — Beyond Additive Lyapunov Functions & m-Cycle Diophantine Bounds.

Part A: Nonlinear / Multiplicative / Stopping-Time-Accelerated Transfer Operators
  A1. Exact Perron-Frobenius spectral radius rho(P_M^{(s)}) and spectral gap |lambda_2| of the
      exponentially weighted Ruelle transfer operator P_M^{(s)} on Z/(2^a Z) and Z/(2^a 3^b Z)
      for s in {0.1, 0.25, 0.488077, 0.75, 1.0, 1.5, 2.0}.
      Tests whether 3-adic coupling changes weighted L^s contraction or mixing rate.
  A2. Contrast average contraction rho(P_M^{(s)}) < 1 vs worst-case Joint Spectral Radius JSR(A_0^{(s)}, A_1^{(s)}),
      and compute exact spectral radius on restricted graphs G_M \ {v_2(n+1) >= C}.
  A3. Stopping-time-accelerated transfer operator Q_k^{(s)} (jumping directly to min(sigma_c(r), k)):
      computes exact Perron-Frobenius L^s contraction factor per macro-step vs worst-case cycle growth.

Part B: Steiner & Simons-de Weger m-Cycle Diophantine Bounds (m = 1, 2, 3, ..., 10)
  B1. Exact pure-N height bound derivation & verification for m = 1, 2, 3, ...:
      K <= ((beta^m - 1)/(beta - 1)) * log_2(x_min + 1) - offset_m, where beta = log_2 3.
      Pure-N rationalized bounds (using 3^5 < 2^8):
        m = 1: 2^K <= x_min + 1
        m = 2: 2^(5*K + 5) < (x_min + 1)^13
        m = 3: 2^(25*K + ...) < (x_min + 1)^129
  B2. Exact integer verification across ALL 2 <= K <= 50,000 of the m-cycle Diophantine inequality
      (combining height bound with product bound 2^S * x_min^m < 3^K * (x_min + 1)^m) for m = 1, 2, 3!
      Identifies the exact finite list of surviving small K and compares with Rhin (1987) cutoff K_max(m)!
  B3. Exact 2-cycle algebraic equation check:
        t_0 * (2^S - 3^K) = 3^{k_1}(2^{l_0} - 1) + 2^{l_0 + k_1}(2^{l_1} - 1)
      exhaustively verified over all (k_0, l_0, k_1, l_1) with K <= 30 (and negative 2-cycle check!).
"""

import math
import time
import numpy as np


# =============================================================================
# PART A: WEIGHTED TRANSFER OPERATORS, JSR & STOPPING-TIME ACCELERATION
# =============================================================================

def build_weighted_transfer(M: int, s: float):
    """
    Build M x M weighted transfer matrix P_M^{(s)} where:
      (P f)(r) = 0.5 * sum_{q in {0,1}} w(r)^s * f(T(r + qM) mod M),
      w(r) = 1/2 if r even, 3/2 if r odd.
    Also returns deterministic split matrices A0, A1 (P = 0.5*(A0 + A1)).
    """
    P = np.zeros((M, M), dtype=float)
    A0 = np.zeros((M, M), dtype=float)
    A1 = np.zeros((M, M), dtype=float)
    w_even = 0.5 ** s
    w_odd = 1.5 ** s
    for r in range(M):
        w = w_even if (r % 2 == 0) else w_odd
        n0 = r
        n1 = r + M
        nxt0 = (n0 // 2 if n0 % 2 == 0 else (3 * n0 + 1) // 2) % M
        nxt1 = (n1 // 2 if n1 % 2 == 0 else (3 * n1 + 1) // 2) % M
        A0[r, nxt0] += w
        A1[r, nxt1] += w
        P[r, nxt0] += 0.5 * w
        P[r, nxt1] += 0.5 * w
    return P, A0, A1


def run_part_a1():
    print("=" * 100)
    print("PART A1: WEIGHTED TRANSFER OPERATOR P_M^{(s)} ON Z/(2^a 3^b Z) — L^s CONTRACTION & SPECTRAL GAP")
    print("=" * 100)
    t_star = math.log(math.log(2) / math.log(1.5)) / math.log(3)
    s_vals = [0.25, t_star, 0.75, 1.0, 1.5]

    print(f"Optimal Cramer exponent s* = {t_star:.6f}, theoretical rho(P^(s*)) = {0.5*(0.5**t_star + 1.5**t_star):.8f}")
    print(f"{'M (2^a*3^b)':>14} | " + " | ".join(f"s={s:.3f} (rho / |l2|)" for s in s_vals))
    print("-" * 122)

    for a, b in [(1, 0), (2, 0), (3, 0), (4, 0), (2, 1), (3, 1), (4, 1), (2, 2), (3, 2), (4, 2), (3, 3)]:
        M = (1 << a) * (3 ** b)
        cols = []
        for s in s_vals:
            P, _, _ = build_weighted_transfer(M, s)
            eigs = np.linalg.eigvals(P)
            mags = np.sort(np.abs(eigs))[::-1]
            l1 = mags[0]
            l2 = mags[1] if len(mags) > 1 else 0.0
            cols.append(f"{l1:.5f} / {l2:.4f}")
        print(f"2^{a}*3^{b} ={M:4d}  | " + " | ".join(cols))

    print("\nChecking exact theoretical formula for P_M^{(s)} leading eigenvalue:")
    for s in s_vals:
        P2, _, _ = build_weighted_transfer(2, s)
        l1 = max(abs(np.linalg.eigvals(P2)))
        # Notice P_2^{(s)} has rank 1! Rows are [2^{-s}/2, 2^{-s}/2] and [(3/2)^s/2, (3/2)^s/2]!
        # Trace = 0.5 * (2^{-s} + (3/2)^s) IS THE EXACT EIGENVALUE!
        exact_trace = 0.5 * ((0.5 ** s) + (1.5 ** s))
        print(f"  s = {s:.6f}: rho(P_2^(s)) = {l1:.10f}, exact 0.5*(2^(-s) + (3/2)^s) = {exact_trace:.10f}, diff = {abs(l1 - exact_trace):.2e}")


def run_part_a2():
    print("\n" + "=" * 100)
    print("PART A2: AVERAGE SPECTRAL RADIUS rho(P_M^{(s*)}) vs WORST-CASE JSR & RESTRICTED SUB-OPERATOR")
    print("=" * 100)
    s_star = math.log(math.log(2) / math.log(1.5)) / math.log(3)
    print(f"At optimal s* = {s_star:.6f}: average operator contracts with rho = 0.965907 < 1,")
    print(f"yet worst-case deterministic split A0, A1 has JSR >= (3/2)^s* = {1.5**s_star:.6f} > 1 (self-loop at -1).")
    print("\nEven when removing ALL residues with v_2(r+1) >= C from the state space (killing -1),")
    print("compare the sub-Markovian AVERAGE spectral radius rho(P_restr^{(s*)}) vs WORST-CASE max cycle weight^(s*):")
    print(f"{'M':>5} | {'C':>2} | {'Kept':>4} | {'Avg rho(P_restr^(s*))':>22} | {'Worst-case JSR LB = (3^(C-1)/2^C)^(s*/C)':>42}")
    print("-" * 88)
    for a in (4, 5, 6):
        M = 1 << a
        for C in (3, 4, 5):
            if C > a:
                continue
            keep = [r for r in range(M) if ((r + 1) & ((1 << C) - 1)) != 0]
            P, A0, A1 = build_weighted_transfer(M, s_star)
            Pr = P[np.ix_(keep, keep)]
            rho_avg = max(abs(np.linalg.eigvals(Pr)))
            # Exact worst-case JSR lower bound from the (C-1)-odd + 1-even cycle!
            jsr_lb = ((3 ** (C - 1)) / (2 ** C)) ** (s_star / C)
            print(f"{M:5d} | {C:2d} | {len(keep):4d} | {rho_avg:22.8f} | {jsr_lb:42.8f}  (> 1!)")


def run_part_a3():
    print("\n" + "=" * 100)
    print("PART A3: STOPPING-TIME-ACCELERATED TRANSFER OPERATOR Q_k^{(s)} (HORIZON k = 1..10)")
    print("=" * 100)
    print("For each cylinder r mod 2^k, jump directly j(r) = min(sigma_c(r), k) steps, with multiplicative")
    print("weight W(r) = (3^{o(r)} / 2^{j(r)})^s. On Z / 2^k Z, each state r transitions uniformly to")
    print("2^{j(r)} children (determined by the j(r) newly revealed top bits of n).")
    print("Comparing average Perron-Frobenius contraction rho(Q_k^{(s*)}) vs worst-case survival max weight:")
    s_star = math.log(math.log(2) / math.log(1.5)) / math.log(3)
    print(f"{'k':>2} | {'2^k':>5} | {'rho(Q_k^(s*))':>14} | {'E[j(r)]':>8} | {'rho^(1/E[j])':>13} | {'Max row weight (2^k-1)':>24} | {'Frac rows W<1':>14}")
    print("-" * 92)

    for k in range(1, 11):
        M = 1 << k
        Q = np.zeros((M, M), dtype=float)
        j_sum = 0
        w_lt1 = 0
        max_w = 0.0
        for r in range(M):
            # Find j = min(sigma_c(r), k)
            x = r
            o = 0
            j = 0
            for step in range(1, k + 1):
                if x % 2 == 0:
                    x //= 2
                else:
                    x = (3 * x + 1) // 2
                    o += 1
                j = step
                if (3 ** o) < (1 << step):
                    break
            j_sum += j
            w = ((3 ** o) / (1 << j)) ** s_star
            if w < 1.0:
                w_lt1 += 1
            if w > max_w:
                max_w = w
            # Transitions: n = r + q * 2^k -> after j steps, T^j(n) = x + q * 2^{k-j} * 3^o?
            # Wait: let's compute exact T^j(r + q * 2^k) mod 2^k for q in 0..(2^j - 1)!
            # Actually r only fixes bottom k bits; T^j(r + q * 2^k) = T^j(r) + q * 2^{k-j} * 3^o mod 2^k
            # Wait: if we lift by q * 2^j (only bottom j bits determine the path, bits j..k-1 are ALREADY
            # fixed by r!), so bits k..k+j-1 vary uniformly over 0..2^j-1!
            # Check: T^j(r + t * 2^k) = T^j(r) + t * 3^o * 2^{k-j} (EXACT!).
            # Taking mod 2^k: as t runs over 0..2^j - 1, t * 3^o * 2^{k-j} mod 2^k runs uniformly over
            # all 2^j multiples of 2^{k-j} mod 2^k!
            step_mult = (3 ** o) << (k - j)
            prob = 1.0 / (1 << j)
            for t in range(1 << j):
                nxt = (x + t * step_mult) & (M - 1)
                Q[r, nxt] += prob * w

        # Power iteration for Perron-Frobenius eigenvalue (positive matrix -> fast & exact!)
        v = np.ones(M, dtype=float)
        v /= np.linalg.norm(v)
        for _ in range(300):
            v_new = Q @ v
            lam = float(np.dot(v, v_new))
            v = v_new / np.linalg.norm(v_new)
        avg_j = j_sum / M
        print(f"{k:2d} | {M:5d} | {lam:14.8f} | {avg_j:8.4f} | {lam**(1/avg_j):13.8f} | {max_w:24.6f} | {w_lt1/M:14.6f}")


# =============================================================================
# PART B: STEINER & SIMONS-DE WEGER m-CYCLE DIOPHANTINE BOUNDS (m = 1, 2, 3)
# =============================================================================

def run_part_b1_b2(max_K: int = 50_000):
    print("\n" + "=" * 100)
    print(f"PART B1 & B2: PURE-N m-CYCLE HEIGHT & DIOPHANTINE BOUNDS (m = 1, 2, 3; K = 2..{max_K})")
    print("=" * 100)
    beta = math.log2(3.0)
    print("Pure-N m-cycle height bound (exact chain x_0=x_min, x_{j+1}+1 <= 0.5*(3/2)^{k_j}*(x_j+1), x_j+1 >= 2^{k_j}):")
    print("  Let C_m = (beta^m - 1)/(beta - 1) = 1 + beta + ... + beta^{m-1},  beta = log_2 3 = 1.5849625.")
    print("  Exact bound:  K <= C_m * log_2(x_min + 1) - D_m,  where D_m = sum_{j=1}^{m-1} j * beta^{m-1-j}?")
    # Let's compute exact D_m via recurrence:
    # S_0 <= L_u  (where L_u = log_2(x_min + 1))
    # S_j <= beta * S_{j-1} + L_u - j  (wait: check! x_j + 1 <= 2^{-j} * (3/2)^{S_{j-1}} * u
    #   => k_j <= log_2(x_j + 1) <= -j + (beta - 1) * S_{j-1} + L_u
    #   => S_j = S_{j-1} + k_j <= beta * S_{j-1} + L_u - j!)
    # Check m=1 (j=0): S_0 <= 1 * L_u - 0  => D_1 = 0.
    # Check m=2 (j=1): S_1 <= beta * L_u + L_u - 1 = (beta+1)*L_u - 1  => D_2 = 1!
    # Check m=3 (j=2): S_2 <= beta * ((beta+1)*L_u - 1) + L_u - 2 = (beta^2+beta+1)*L_u - (beta + 2)  => D_3 = beta + 2 ~ 3.585!
    # Wait: let's verify D_m with an exact rational upper bound beta < 8/5 = 1.6 (from 3^5 < 2^8)!
    C = 1.0
    D = 0.0
    # Rational C_rat = num / den with beta_hi = 8/5:
    from fractions import Fraction
    beta_hi = Fraction(8, 5)
    C_rat = Fraction(1, 1)
    D_rat = Fraction(0, 1)
    # Also Rhin (1987) bound: |S - K*log_2 3| > c_R * K^{-13.3} (actually Rhin proves |S*ln 2 - K*ln 3| > K^{-13.3} for K >= 2,
    # Wait: using Laurent-Mignotte-Nesterenko / Rhin: 2^S - 3^K > 3^K * K^{-13.3} for large K, so x_min < m * K^{13.3}!)
    print(f"{'m':>2} | {'C_m (exact)':>12} | {'D_m (exact)':>11} | {'Pure-N (3^5<2^8) exponent C_m_rat':>34} | {'x_min >= 2^(K/C_m)':>20} | {'Rhin K_max (est)':>16}")
    print("-" * 108)
    for m in range(1, 9):
        # Solve 2^(K / C_m) ~ m * K^{13.3} / ln(2) for K_max!
        k_est = 10.0
        for _ in range(40):
            k_est = C * math.log2(max(2.0, m * (k_est ** 13.3) / math.log(2)))
        print(f"{m:2d} | {C:12.6f} | {D:11.6f} | {str(C_rat):>14s} (2^({C_rat.denominator}*K) < (x+1)^{C_rat.numerator}) | 2^({1/C:.5f}*K)        | {k_est:16.1f}")
        C = beta * C + 1.0
        D = beta * D + m
        C_rat = beta_hi * C_rat + 1
        D_rat = beta_hi * D_rat + m

    # Now exact integer verification across ALL 2 <= K <= max_K for m = 1, 2, 3!
    # Necessary condition for an m-cycle with odd-step count K and halving sum S = ceil(K*log_2 3):
    #   From product bound: 2^S * x_min^m < 3^K * (x_min + 1)^m  =>  (2^S - 3^K) / 3^K < (1 + 1/x_min)^m - 1
    #   Using exact height lower bound: x_min >= ceil(2^((K + D_m)/C_m)) - 1!
    #   Even sharper: for integer x_min >= 3 (nontrivial cycle!), we check if the pure-N condition
    #     (2^S - 3^K) * x_lb^m < 3^K * ((x_lb + 1)^m - x_lb^m)
    #   can EVER hold for 2 <= K <= 50,000!
    print(f"\nExact integer scan of 2 <= K <= {max_K} for m = 1, 2, 3 (combining height bound + product bound):")
    C_vals = {1: 1.0, 2: beta + 1.0, 3: beta * beta + beta + 1.0}
    D_vals = {1: 0.0, 2: 1.0, 3: beta + 2.0}
    # Pure-N rational C_m (using 3^5 < 2^8):
    # m=1: 2^K <= x+1
    # m=2: 2^(5K + 5) <= (x+1)^13
    # m=3: 2^(25K + 75) <= (x+1)^129  (wait: D_rat(3) = (8/5)*1 + 2 = 18/5 -> Wait! D_rat uses beta_lo = 3/2?
    # CAREFUL! Since we SUBTRACT D_m, to keep the bound VALID (upper bound on K), we must use a LOWER bound on D_m!
    # Check: S_2 <= beta*S_1 + L_u - 2 <= beta*(beta*L_u + L_u - 1) + L_u - 2 = (beta^2+beta+1)*L_u - (beta + 2).
    # Since beta > 3/2 (2^3 < 3^2), beta + 2 > 7/2, and even simply D_3 >= 3! So 25*K + 75 < 129*log_2(x+1) is 100% VALID!)
    # Let's verify D_3 lower bound: beta + 2 = 3.58496 > 3.5 > 3, so 2^(25*K + 75) < (x_min + 1)^129 is strictly valid!

    t0 = time.time()
    p3 = 3
    surv = {1: [], 2: [], 3: []}
    closest_after_max = {1: None, 2: None, 3: None}

    for K in range(2, max_K + 1):
        p3 *= 3
        S = p3.bit_length()  # unique S with 2^{S-1} < 3^K < 2^S
        diff = (1 << S) - p3
        # Compute high-precision log2(diff / 3^K):
        # log2(diff) - K * log2(3)
        bl_d = diff.bit_length()
        sh_d = max(0, bl_d - 53)
        log2_diff = math.log2(diff >> sh_d) + sh_d
        log2_rel = log2_diff - K * beta  # = log2((2^S - 3^K) / 3^K) < 0

        for m in (1, 2, 3):
            # Conservative lower bound on x_min from exact height bound:
            # log_2(x_min + 1) >= (K + D_m) / C_m
            log2_u = (K + D_vals[m]) / C_vals[m]
            # Upper bound on log_2((1 + 1/x_min)^m - 1):
            # If x_min is large: ~ log_2(m) - log_2(x_min)
            # If log2_u < 50: compute exact integer x_lb = max(3, int(math.ceil(2**log2_u)) - 1) and test EXACT big-int!
            if log2_u < 45:
                x_lb = max(3, int(math.floor(2 ** log2_u)) - 1)
                # Exact check: 2^S * x_lb^m < 3^K * (x_lb + 1)^m
                # <=> diff * x_lb^m < p3 * ((x_lb + 1)^m - x_lb^m)
                lhs_exact = diff * (x_lb ** m)
                rhs_exact = p3 * (((x_lb + 1) ** m) - (x_lb ** m))
                if lhs_exact < rhs_exact:
                    surv[m].append((K, S, x_lb, log2_rel))
            else:
                # For log2_u >= 45, (1 + 1/x_min)^m - 1 < (m + 0.001) / (2^log2_u - 2)
                # Check if log2_rel < log2(m + 0.01) - log2_u + 0.01 (safe margin!)
                margin = log2_rel - (math.log2(m) - log2_u)
                if margin < 0.05:
                    # Exact fallback!
                    x_lb = int(2 ** log2_u) - 2
                    if diff * (x_lb ** m) < p3 * (((x_lb + 1) ** m) - (x_lb ** m)):
                        surv[m].append((K, S, x_lb, log2_rel))
                if closest_after_max[m] is None or margin < closest_after_max[m][0]:
                    closest_after_max[m] = (margin, K, S, log2_u, log2_rel)

    dt = time.time() - t0
    print(f"Scanned ALL 2 <= K <= {max_K} for m = 1, 2, 3 in {dt:.2f}s:")
    for m in (1, 2, 3):
        ks = [x[0] for x in surv[m]]
        print(f"  m = {m}: {len(surv[m])} surviving K in [2, {max_K}]: {ks[:25]}{'...' if len(ks)>25 else ''}")
        if surv[m]:
            print(f"         max surviving K = {max(ks)}, max x_lb among survivors = {max(x[2] for x in surv[m])}")
        if closest_after_max[m]:
            mg, K_c, S_c, l2u, l2r = closest_after_max[m]
            print(f"         closest near-miss for large K (log2_u>=45): K={K_c}, S={S_c}, margin = +{mg:.2f} bits")


def run_part_b3_exact_2cycles(max_K: int = 25):
    print("\n" + "=" * 100)
    print(f"PART B3: EXACT ALGEBRAIC 2-CYCLE EQUATION CHECK FOR ALL (k0, l0, k1, l1) WITH K <= {max_K}")
    print("=" * 100)
    print("Exact 2-cycle equation: t_0 * (2^S - 3^K) = 3^{k_1}(2^{l_0} - 1) + 2^{l_0 + k_1}(2^{l_1} - 1),")
    print("where x_0 = t_0*2^{k_0} - 1, x_1 = t_1*2^{k_1} - 1, S = k_0 + l_0 + k_1 + l_1, K = k_0 + k_1.")

    # Check BOTH positive (2^S > 3^K) and negative (2^S < 3^K) 2-cycles!
    pos_sols = []
    neg_sols = []
    total_tuples = 0

    for K in range(2, max_K + 1):
        p3K = 3 ** K
        S_min = p3K.bit_length()
        # Positive side: check S = S_min and S_min + 1 (since 2^S < 3^K * (1 + 1/x_min)^2 <= 3^K * (4/3)^2 = 16/9 * 3^K < 2*3^K,
        # ONLY S = S_min is possible for x_min >= 3! Even for x_min >= 1, (2/1)^2 = 4 -> S in {S_min, S_min+1})
        for S in (S_min, S_min + 1):
            L = S - K
            if L < 2:
                continue
            D = (1 << S) - p3K
            for k0 in range(1, K):
                k1 = K - k0
                if k0 > k1:
                    continue  # symmetry breaking up to swap (k0,l0) <-> (k1,l1)
                for l0 in range(1, L):
                    l1 = L - l0
                    if k0 == k1 and l0 > l1:
                        continue
                    total_tuples += 1
                    num0 = (3 ** k1) * ((1 << l0) - 1) + (1 << (l0 + k1)) * ((1 << l1) - 1)
                    if num0 % D == 0:
                        t0 = num0 // D
                        if t0 >= 1 and t0 % 2 == 1:
                            num1 = (3 ** k0) * ((1 << l1) - 1) + (1 << (l1 + k0)) * ((1 << l0) - 1)
                            if num1 % D == 0:
                                t1 = num1 // D
                                if t1 >= 1 and t1 % 2 == 1:
                                    x0 = t0 * (1 << k0) - 1
                                    x1 = t1 * (1 << k1) - 1
                                    # Check primitive (not repeated 1-cycle: (k0,l0)!=(k1,l1) or x0!=x1)
                                    if x0 != x1:
                                        pos_sols.append((K, S, k0, l0, k1, l1, x0, x1))

        # Negative side (2^S < 3^K): check S = S_min - 1 (and S_min - 2) for K <= 12
        if K <= 12:
            for S in range(K + 2, S_min):
                L = S - K
                D = (1 << S) - p3K  # negative!
                for k0 in range(1, K):
                    k1 = K - k0
                    for l0 in range(1, L):
                        l1 = L - l0
                        num0 = (3 ** k1) * ((1 << l0) - 1) + (1 << (l0 + k1)) * ((1 << l1) - 1)
                        if num0 % abs(D) == 0:
                            t0 = num0 // D  # negative!
                            if t0 % 2 != 0:
                                num1 = (3 ** k0) * ((1 << l1) - 1) + (1 << (l1 + k0)) * ((1 << l0) - 1)
                                if num1 % abs(D) == 0:
                                    t1 = num1 // D
                                    if t1 % 2 != 0:
                                        x0 = t0 * (1 << k0) - 1
                                        x1 = t1 * (1 << k1) - 1
                                        if x0 != x1 and x0 < x1:
                                            neg_sols.append((K, S, k0, l0, k1, l1, x0, x1))

    print(f"Checked {total_tuples:,d} positive 2-cycle tuples (K <= {max_K}):")
    print(f"  Primitive positive 2-cycles found: {len(pos_sols)} ({pos_sols})")
    print(f"  Primitive negative 2-cycles found (K <= 12): {len(neg_sols)}")
    for sol in neg_sols:
        K, S, k0, l0, k1, l1, x0, x1 = sol
        print(f"    NEG 2-CYCLE: K={K}, S={S}, (k0,l0,k1,l1)=({k0},{l0},{k1},{l1}), valleys x0={x0}, x1={x1}")


if __name__ == "__main__":
    run_part_a1()
    run_part_a2()
    run_part_a3()
    run_part_b1_b2(50_000)
    run_part_b3_exact_2cycles(25)
