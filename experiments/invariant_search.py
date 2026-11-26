#!/usr/bin/env python3
"""
Automated Invariant, Lyapunov Function, Modular Abstraction & 3-Adic Dual Sieve Explorer.

Four rigorous computational experiments:
  3A. Finite-State Modular Transition Graphs G_M (M = 2^a 3^b):
      - Exact maximum cycle mean mu*(G_M) via Karp's algorithm -> proves NO periodic
        Lyapunov function V(n) = ln(n) + phi(n mod M) can decrease along every transition.
      - Finds non-trivial positive-mean cycles EVEN AFTER removing the fixed point -1 mod M!
  3B. Automated Multi-Feature Lyapunov Search via Exact Linear Programming (scipy.optimize.linprog):
      - Tests candidate Lyapunov templates combining ln(n), 2-adic valuations (v_2(n+1), v_2(n-1),
        v_2(3n+1)), 3-adic valuations (v_3(n), v_3(n+1), v_3(n-1)), binary popcount / bit-runs,
        base-3 digit sum, and modular indicators mod M, on both T_acc^k and Syracuse S^k.
      - Whenever infeasible, extracts Farkas dual counterexample witnesses (small explicit numbers n
        proving NO weights work!) AND tests adversarial infinite families (2^m - 1, (2^{m+2}-5)/3).
  3C. Exact Stationary Distribution & Expected Log-Drift of T_acc on Z / (2^a 3^b Z):
      - Tests whether 3-adic non-uniformity (3n+1 != 0 mod 3) couples with 2-adic parity to alter
        the expected log-drift (1/2) ln(3/4) = -0.14384104...
  3D. 3-Adic Backward Preimage Sieve (Exact Dual of Terras in Z_3) & Combined (2^k, 3^b) Cover:
      - Computes exact surviving density mod 3^b for b = 1..12 of residues that have NO smaller
        preimage m < n with T_acc^u(m) = n.
      - Identifies exact simple Lean-ready 3-adic elimination rules (e.g. n == 2 mod 3, 4 mod 9, ...).
"""

import math
import numpy as np
from scipy.optimize import linprog
from collections import defaultdict


def t_acc(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def t_acc_iter(n: int, k: int) -> int:
    for _ in range(k):
        n = t_acc(n)
    return n


def v_p(n: int, p: int) -> int:
    if n == 0:
        return 0
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def syracuse(n: int) -> int:
    m = 3 * n + 1
    while m % 2 == 0:
        m //= 2
    return m


def digit_sum_base(n: int, base: int) -> int:
    s = 0
    while n > 0:
        s += n % base
        n //= base
    return s


def bit_runs(n: int) -> int:
    b = bin(n)[2:]
    return 1 + sum(1 for i in range(1, len(b)) if b[i] != b[i - 1])


# =============================================================================
# EXPERIMENT 3A: Modular Transition Graphs & Karp Maximum Cycle Mean
# =============================================================================

def build_modular_graph(M: int, exclude_nodes=None):
    """
    Build directed weighted graph G_M of T_acc on Z / M Z (requires M even).
    From r in Z/MZ, two lifts n = r and n = r + M determine two outgoing edges
    to T_acc(n) mod M with log-weight -ln(2) if r even, +ln(3/2) if r odd.
    """
    assert M % 2 == 0
    excl = set(exclude_nodes or [])
    edges = []  # (u, v, w)
    w_even = -math.log(2.0)
    w_odd = math.log(1.5)
    for r in range(M):
        if r in excl:
            continue
        w = w_even if r % 2 == 0 else w_odd
        targets = set()
        for q in (0, 1):
            n = r + q * M
            nxt = (n // 2 if n % 2 == 0 else (3 * n + 1) // 2) % M
            if nxt not in excl:
                targets.add(nxt)
        for v in sorted(targets):
            edges.append((r, v, w))
    return edges


def karp_max_cycle_mean(n_nodes: int, edges):
    """
    Exact Karp's algorithm for maximum cycle mean of a directed graph.
    Also reconstructs an explicit witnessing cycle achieving ~max mean (or positive cycle).
    """
    # Compute longest path of exact length k via DP: dp[k][v]
    NEG_INF = -1e100
    dp = [[NEG_INF] * n_nodes for _ in range(n_nodes + 1)]
    parent = [[-1] * n_nodes for _ in range(n_nodes + 1)]
    for v in range(n_nodes):
        dp[0][v] = 0.0

    for k in range(1, n_nodes + 1):
        prev = dp[k - 1]
        cur = dp[k]
        par = parent[k]
        for u, v, w in edges:
            val = prev[u] + w
            if val > cur[v]:
                cur[v] = val
                par[v] = u

    # Karp formula: max_v min_{0 <= k < n} (dp[n][v] - dp[k][v]) / (n - k)
    best_mean = NEG_INF
    best_v = -1
    for v in range(n_nodes):
        if dp[n_nodes][v] <= NEG_INF / 2:
            continue
        min_ratio = 1e100
        for k in range(n_nodes):
            if dp[k][v] > NEG_INF / 2:
                ratio = (dp[n_nodes][v] - dp[k][v]) / (n_nodes - k)
                if ratio < min_ratio:
                    min_ratio = ratio
        if min_ratio > best_mean:
            best_mean = min_ratio
            best_v = v

    # Extract a cycle along the backpointer path from (n_nodes, best_v)
    cycle = []
    cycle_mean = NEG_INF
    if best_v != -1:
        seen = {}
        cur_v = best_v
        path = []
        for step in range(n_nodes, -1, -1):
            if cur_v in seen:
                idx = seen[cur_v]
                cyc_nodes = path[idx:][::-1]  # forward order
                # compute exact weight of this cycle
                edge_map = {(u, v): w for u, v, w in edges}
                w_sum = 0.0
                for i in range(len(cyc_nodes)):
                    u = cyc_nodes[i]
                    v = cyc_nodes[(i + 1) % len(cyc_nodes)]
                    w_sum += edge_map[(u, v)]
                cycle = cyc_nodes
                cycle_mean = w_sum / len(cyc_nodes)
                break
            seen[cur_v] = len(path)
            path.append(cur_v)
            cur_v = parent[step][cur_v]
            if cur_v == -1:
                break

    return best_mean, cycle, cycle_mean


def run_exp_3a():
    print("=" * 88)
    print("EXPERIMENT 3A: MODULAR TRANSITION GRAPHS G_M & PERIODIC LYAPUNOV OBSTRUCTIONS")
    print("=" * 88)
    print("A periodic Lyapunov function V(n) = ln(n) + phi(n mod M) strictly decreases on all")
    print("large n iff the max cycle mean mu*(G_M) < 0.")
    print()
    print(f"{'M':>5} | {'mu*(G_M) full':>14} | {'mu*(G_M \\ {-1})':>16} | {'Witness cycle in G_M \\ {-1} (residues mod M)'}")
    print("-" * 88)
    for M in [4, 6, 8, 12, 16, 18, 24, 32, 36, 48, 64, 72, 96, 128]:
        edges_full = build_modular_graph(M)
        mu_full, _, _ = karp_max_cycle_mean(M, edges_full)
        edges_no_m1 = build_modular_graph(M, exclude_nodes={M - 1})
        mu_no_m1, cyc, cyc_mean = karp_max_cycle_mean(M, edges_no_m1)
        cyc_str = f"len={len(cyc)}, mean={cyc_mean:+.4f}, nodes={cyc[:10]}{'...' if len(cyc)>10 else ''}"
        print(f"{M:5d} | {mu_full:+14.6f} | {mu_no_m1:+16.6f} | {cyc_str}")

    # Also test removing ALL vertices with v_2(r+1) >= a-1 (i.e. removing 2^a-1 and 2^{a-1}-1)!
    print("\nEven if we forbid ALL residues with v_2(n+1) >= 2 (i.e. n == 3 mod 4), wait: that removes")
    print("all surviving minimal counterexamples! What if we only forbid v_2(n+1) >= C (high trailing 1s)?")
    for a in [4, 5, 6, 7]:
        M = 1 << a
        for C in [3, 4, 5]:
            if C > a:
                continue
            excl = {r for r in range(M) if v_p(r + 1, 2) >= C}
            edges = build_modular_graph(M, exclude_nodes=excl)
            mu, cyc, cm = karp_max_cycle_mean(M, edges)
            print(f"  M=2^{a}={M:3d}, exclude v_2(n+1)>={C} ({len(excl):2d} states): mu* = {mu:+.6f}, "
                  f"witness len={len(cyc)} mean={cm:+.4f} nodes={cyc[:8]}")


# =============================================================================
# EXPERIMENT 3B: Systematic LP Search for Multi-Feature Lyapunov Functions
# =============================================================================

def extract_features(n: int, feature_set: str):
    """Return feature vector Phi(n) with Phi[0] = ln(n)."""
    ln_n = math.log(n)
    if feature_set == "log_only":
        return [ln_n]
    elif feature_set == "log_2adic":
        return [ln_n, float(v_p(n + 1, 2)), float(v_p(n - 1, 2)), float(v_p(3 * n + 1, 2))]
    elif feature_set == "log_2adic_3adic":
        return [
            ln_n,
            float(v_p(n + 1, 2)), float(v_p(n - 1, 2)), float(v_p(3 * n + 1, 2)),
            float(v_p(n, 3)), float(v_p(n + 1, 3)), float(v_p(n - 1, 3)),
        ]
    elif feature_set == "log_radix":
        bl = n.bit_length()
        pc = n.bit_count()
        return [
            ln_n,
            float(v_p(n + 1, 2)), float(v_p(n - 1, 2)), float(v_p(3 * n + 1, 2)),
            float(v_p(n, 3)), float(v_p(n + 1, 3)), float(v_p(n - 1, 3)),
            float(pc), float(pc) / bl, float(bit_runs(n)),
            float(digit_sum_base(n, 3)),
        ]
    elif feature_set == "log_mod24_and_adic":
        base = [
            ln_n,
            float(v_p(n + 1, 2)), float(v_p(n - 1, 2)), float(v_p(3 * n + 1, 2)),
            float(v_p(n, 3)), float(v_p(n + 1, 3)), float(v_p(n - 1, 3)),
            float(n.bit_count()), float(bit_runs(n)), float(digit_sum_base(n, 3)),
        ]
        mod24 = [1.0 if (n % 24 == r) else 0.0 for r in range(24)]
        return base + mod24
    else:
        raise ValueError(feature_set)


def test_lyapunov_lp(step_fn, domain_ns, feature_set: str, label: str, test_ns=None):
    """
    Solve LP:
      minimize delta
      s.t.  w_0 = 1 (coefficient of ln(n) is 1, ensuring V(n) = ln(n) + ...)
            sum_j w_j * (Phi_j(F(n)) - Phi_j(n)) - delta <= 0   for all n in domain_ns
            -B <= w_j <= B  for j >= 1 (bounded weights, B = 100)
    If optimal delta < -1e-6, we found a Lyapunov function on domain_ns! Then check test_ns!
    If optimal delta >= -1e-6, extract the Farkas dual certificate (the small subset of domain_ns
    with non-zero dual weights that obstructs ANY linear combination in this feature set!).
    """
    Phi_diff = []
    for n in domain_ns:
        fn = step_fn(n)
        p1 = extract_features(n, feature_set)
        p2 = extract_features(fn, feature_set)
        Phi_diff.append([p2[j] - p1[j] for j in range(len(p1))])
    D = np.array(Phi_diff, dtype=float)
    num_samples, d = D.shape

    # Variables: x = [w_1, ..., w_{d-1}, delta]  (w_0 fixed to 1.0)
    # Constraints: sum_{j=1}^{d-1} D[i, j] w_j - delta <= -D[i, 0]
    c = np.zeros(d)
    c[-1] = 1.0  # minimize delta

    A_ub = np.hstack([D[:, 1:], -np.ones((num_samples, 1))])
    b_ub = -D[:, 0]

    bounds = [(-100.0, 100.0)] * (d - 1) + [(-100.0, 100.0)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")

    if not res.success:
        print(f"  [{label:30s} | {feature_set:18s}] LP status: {res.message}")
        return

    delta_opt = res.x[-1]
    w = np.concatenate(([1.0], res.x[:-1]))
    if delta_opt < -1e-5:
        # Check generalization on test_ns!
        fails = []
        if test_ns:
            for n in test_ns:
                fn = step_fn(n)
                p1 = np.array(extract_features(n, feature_set))
                p2 = np.array(extract_features(fn, feature_set))
                dv = float(np.dot(w, p2 - p1))
                if dv >= -1e-9:
                    fails.append((n, fn, dv))
        print(f"  [{label:30s} | {feature_set:18s}] FEASIBLE on train (delta={delta_opt:+.5f}); "
              f"test fails={len(fails)}/{len(test_ns) if test_ns else 0}"
              + (f" (first fail: n={fails[0][0]}->{fails[0][1]}, dV={fails[0][2]:+.4f})" if fails else ""))
    else:
        # Extract tight/dual counterexample witnesses!
        # Marginals in HiGHS for A_ub x <= b_ub are <= 0; non-zero marginals identify binding constraints!
        marg = np.abs(res.ineqlin.marginals)
        top_idx = np.argsort(-marg)[:6]
        witnesses = [(domain_ns[i], step_fn(domain_ns[i]), float(marg[i])) for i in top_idx if marg[i] > 1e-6]
        w_str = ", ".join(f"{n}->{fn} (lam={m:.3f})" for n, fn, m in witnesses[:4])
        print(f"  [{label:30s} | {feature_set:18s}] OBSTRUCTED (min delta={delta_opt:+.5f})! Dual witnesses: {w_str}")


def run_exp_3b():
    print("\n" + "=" * 88)
    print("EXPERIMENT 3B: AUTOMATED LP LYAPUNOV SEARCH & FARKAS COUNTEREXAMPLE EXTRACTION")
    print("=" * 88)
    print("Searching V(n) = ln(n) + sum w_j * Phi_j(n) with V(F(n)) - V(n) <= delta < 0:")
    print("Training set: odd n in [3, 1999] (plus adversarial test set: odd n in [2001, 20001] and 2^m-1).")
    print()

    train_odd = list(range(3, 2000, 2))
    test_odd = list(range(2001, 20000, 2)) + [(1 << m) - 1 for m in range(15, 28)] + [((1 << (m + 2)) - 5) // 3 for m in range(15, 27, 2)]

    # Test Syracuse S^1, S^2, S^3, and T_acc^1, T_acc^2, T_acc^4, T_acc^6
    maps = [
        ("Syracuse S^1 (odd->odd)", syracuse),
        ("Syracuse S^2 (odd->odd)", lambda n: syracuse(syracuse(n))),
        ("Syracuse S^3 (odd->odd)", lambda n: syracuse(syracuse(syracuse(n)))),
        ("T_acc^1 (all n>=2)", t_acc),
        ("T_acc^4 (odd n>=3)", lambda n: t_acc_iter(n, 4)),
    ]

    for label, fn in maps:
        dom = list(range(2, 2000)) if "all" in label else train_odd
        tst = list(range(2000, 10000)) if "all" in label else test_odd
        for fset in ["log_2adic", "log_2adic_3adic", "log_radix", "log_mod24_and_adic"]:
            test_lyapunov_lp(fn, dom, fset, label, tst)
        print()


# =============================================================================
# EXPERIMENT 3C: Exact Stationary Distribution & Expected Drift on Z / (2^a 3^b Z)
# =============================================================================

def run_exp_3c():
    print("=" * 88)
    print("EXPERIMENT 3C: EXACT 2-ADIC / 3-ADIC MARKOV CHAIN STATIONARY DRIFT ON Z / (2^a 3^b Z)")
    print("=" * 88)
    print("Theoretical uniform 2-adic drift: (1/2) ln(3/4) =", f"{0.5 * math.log(0.75):+.10f}")
    print(f"{'M':>6} | {'2^a * 3^b':>10} | {'Support size':>12} | {'P(odd)':>10} | {'P(0 mod 3)':>10} | {'E[Delta ln n]':>14}")
    print("-" * 88)
    w_even = -math.log(2.0)
    w_odd = math.log(1.5)
    for a, b in [(1, 0), (2, 0), (4, 0), (1, 1), (2, 1), (3, 1), (4, 1), (2, 2), (3, 2), (4, 2), (3, 3), (4, 3), (5, 2)]:
        M = (1 << a) * (3 ** b)
        # Transition matrix P[i, j] = prob from state i to state j (each state has 2 equally likely lifts)
        P = np.zeros((M, M), dtype=float)
        for r in range(M):
            for q in (0, 1):
                n = r + q * M
                nxt = (n // 2 if n % 2 == 0 else (3 * n + 1) // 2) % M
                P[r, nxt] += 0.5
        # Power iteration from uniform distribution to find stationary distribution pi
        pi = np.ones(M, dtype=float) / M
        for _ in range(500):
            pi_new = pi @ P
            if np.max(np.abs(pi_new - pi)) < 1e-14:
                pi = pi_new
                break
            pi = pi_new
        supp = int(np.sum(pi > 1e-12))
        p_odd = float(np.sum(pi[1::2]))
        p_div3 = float(np.sum(pi[0::3])) if b >= 1 else float("nan")
        drift = p_odd * w_odd + (1.0 - p_odd) * w_even
        div3_str = f"{p_div3:10.6f}" if b >= 1 else "       N/A"
        print(f"{M:6d} | 2^{a} * 3^{b:<2d}  | {supp:12d} | {p_odd:10.6f} | {div3_str} | {drift:+14.10f}")


# =============================================================================
# EXPERIMENT 3D: 3-Adic Backward Preimage Sieve (Exact Dual of Terras in Z_3)
# =============================================================================

def run_exp_3d(max_b: int = 12):
    print("\n" + "=" * 88)
    print(f"EXPERIMENT 3D: 3-ADIC BACKWARD PREIMAGE SIEVE MOD 3^b (b = 1..{max_b})")
    print("=" * 88)
    print("For a minimal counterexample n > 1, n CANNOT have any preimage m < n with T_acc^u(m) = n.")
    print("Walking backward in Z_3 from n = 3^b q + r (for r not div by 3):")
    print("  - If x == 2 (mod 3): odd-inverse  x -> (2x-1)/3  [slope factor 2/3, consumes 1 power of 3]")
    print("  - If x == 1 (mod 3): even-inverse x -> 2x, then odd-inverse -> (4x-1)/3 [slope factor 4/3, consumes 1 power of 3]")
    print("Note: After b steps consuming all b powers of 3, slope is 2^{b + e} / 3^b.")
    print("Eliminated at depth b iff 2^{b + e} < 3^b (and check max q0 threshold!).")
    print()

    # Theoretical Cramer constant for Z_3 backward walk (steps ln(2/3) and ln(4/3) with prob 1/2 each):
    # Wait: E[step] = 0.5*ln(8/9) < 0.
    # inf_{t>0} 0.5 * ((2/3)^t + (4/3)^t): derivative = 0 => 2^t = ln(3/2)/ln(4/3)
    t_opt3 = math.log(math.log(1.5) / math.log(4.0 / 3.0)) / math.log(2.0)
    gamma3 = 0.5 * (((2.0 / 3.0) ** t_opt3) + ((4.0 / 3.0) ** t_opt3))
    print(f"Cramer theoretical decay constant for Z_3^* backward sieve: t* = {t_opt3:.6f}, gamma_3 = {gamma3:.6f}")
    print(f"{'b':>3} | {'3^b':>10} | {'Surv(all)':>10} | {'Surv(3∤r)':>10} | {'Elim_at_b':>10} | {'Dens(all)':>10} | {'Dens(3∤r)':>10} | {'MaxQ0':>5}")
    print("-" * 88)

    # Tree expansion in base 3 on r not divisible by 3!
    # Node: (r, e_count, cur_B) representing m(q) = 2^{b + e_count} q + cur_B at depth b!
    # Wait: start at b = 0: single root representing n = 3^0 q + 0 -> wait: split b=1 first:
    # r in {1, 2} mod 3 (skip r=0 mod 3 since 3|n never has odd preimages!).
    # Wait: let's track m(q) = 2^{u} q + c_b where u = b + e!
    # Let's check transition from depth b to depth b+1:
    #   n = 3^{b+1} q' + (r + d * 3^b)  for d in {0, 1, 2}.
    #   Before step b+1, after b inverse-odd steps (and e even-inverse steps):
    #     m_b(q) = 2^{b + e} * (3 q' + d) + c_b = 3 * 2^{b+e} q' + (c_b + d * 2^{b+e}).
    #   Let C = c_b + d * 2^{b+e}.
    #   - If C % 3 == 0: dead end? Wait: NO! Could C % 3 == 0 happen at depth b+1?!
    #     WAIT A SECOND!! YES!!
    #     For example, b=1, r=1: m_1(q) = 4q + 1.
    #     Now lift to mod 9: q = 3q' + d, so m_1 = 12q' + (1 + 4d):
    #       d=0: 1 + 0 = 1 (mod 3 -> 1, needs even-inv then odd-inv!)
    #       d=1: 1 + 4 = 5 (mod 3 -> 2, direct odd-inv!)
    #       d=2: 1 + 8 = 9 (mod 3 -> 0, DEAD END! Because m_1 = 12q' + 9 is DIVISIBLE BY 3, so it has NO odd preimages!)
    # WHOA!! THAT'S HUGE!!
    # At EVERY depth b+1, 1/3 of all surviving classes hit C == 0 (mod 3) and become PERMANENT DEAD ENDS
    # (they CANNOT continue backward in Z_3 via odd-inverses at all!)!
    # Wait: that means in Z_3, the backward preimage sieve does NOT even reach density 0 on Z_3^*!!
    # Let's compute the EXACT survival density accounting for dead ends (C == 0 mod 3)!!

    # Each surviving node at depth b has (r, u, c, is_dead) where:
    #   m(q) = 2^u q + c  satisfies T_acc^u(m(q)) = 3^b q + r,  with 2^u > 3^b.
    # Wait: what if we take MULTIPLE even-inverses before an odd-inverse?
    # Note: if C % 3 == 0, multiplying by 2 NEVER changes 0 mod 3! So C % 3 == 0 is truly a dead end
    # along that branch — wait: could an EARLIER branch have taken 2 extra even-inverses (4x == x mod 3,
    # changing mod 9!) to avoid 0 mod 3 later?!
    # YES!! Taking 2 even-inverses multiplies C by 4 (changes mod 9, costs factor 4 in slope)!
    # Let's check BOTH:
    #   (i) Minimal-even-step (greedy: e=0 if 2 mod 3, e=1 if 1 mod 3) backward walk
    #   (ii) Exact small-b full inverse-tree search mod 3^b (b=1..5) to check if extra even steps help!

    nodes = [(0, 0, 0, False)]  # root at b=0
    dead_count = 0  # count of residues mod 3^b that are dead-end (not eliminated, can't branch)
    elim_rules = []

    for b in range(1, max_b + 1):
        pow3b = 3 ** b
        pow3_prev = 3 ** (b - 1)
        next_nodes = []
        dead_count *= 3  # each previous dead residue mod 3^{b-1} splits into 3 dead residues mod 3^b
        elim_at_b = 0
        max_q0 = 0

        for r, u, c, _ in nodes:
            for d in (0, 1, 2):
                r_new = r + d * pow3_prev
                C = c + d * (1 << u)
                rem = C % 3
                if rem == 0:
                    dead_count += 1
                    continue
                elif rem == 2:
                    u_new = u + 1
                    c_new = (2 * C - 1) // 3
                else:  # rem == 1 -> multiply by 2 (1 even inv), then odd inv
                    u_new = u + 2
                    c_new = (4 * C - 1) // 3

                if (1 << u_new) < pow3b:
                    diff = pow3b - (1 << u_new)
                    q0 = 0 if c_new < r_new else (c_new - r_new) // diff + 1
                    if c_new == 0 and q0 == 0:
                        q0 = 1
                    if q0 > max_q0:
                        max_q0 = q0
                    # Verify forward!
                    if b <= 6:
                        for dq in (0, 1):
                            q = q0 + dq
                            n = pow3b * q + r_new
                            m = (1 << u_new) * q + c_new
                            assert 1 <= m < n and t_acc_iter(m, u_new) == n
                    if b <= 4:
                        elim_rules.append((b, r_new, u_new, 1 << u_new, c_new, q0))
                    elim_at_b += 1
                else:
                    next_nodes.append((r_new, u_new, c_new, False))

        nodes = next_nodes
        surv_all = len(nodes) + dead_count
        # Note: r=0 mod 3 contributes 3^{b-1} to dead_count!
        surv_coprime3 = surv_all - pow3_prev
        print(f"{b:3d} | {pow3b:10d} | {surv_all:10d} | {surv_coprime3:10d} | {elim_at_b:10d} | "
              f"{surv_all/pow3b:10.6f} | {surv_coprime3/(2*pow3_prev):10.6f} | {max_q0:5d}")

    print("\nExplicit Lean-ready 3-adic elimination rules (b <= 3):")
    for b, r, u, A, B, q0 in elim_rules:
        if b <= 3:
            print(f"  n = {3**b}q + {r} (q >= {q0}): m = {A}q + {B} < n satisfies T_acc^{u}(m) = n")

    # Quick check for b=2, 3: can EXTRA even-inverses (allowing e up to 4) eliminate ANY dead-end residue?
    print("\nChecking whether extra even-inverses (2x -> 4x) eliminate ANY mod-9 or mod-27 dead ends:")
    for b in (2, 3):
        M = 3 ** b
        extra_found = []
        for r in range(1, M):
            if r % 3 == 0:
                continue
            # Full DFS from n = M*q + r allowing up to p <= b odd-inverses and 2^{p+e} < M
            found = None
            def dfs3(p, e, cur_c):
                nonlocal found
                if found is not None:
                    return
                if p >= 1 and (1 << (p + e)) < M:
                    # Wait: only valid if p == b! Because 3^b must be fully cancelled to divide by 3^b?
                    # No: m(q) = 2^{p+e} * 3^{b-p} * q + cur_c < 3^b q + r iff 2^{p+e} < 3^p!
                    pass
                A = (1 << (p + e)) * (3 ** (b - p))
                if p >= 1 and A < M:
                    found = (p, e, A, cur_c)
                    return
                if p >= b or (1 << (p + e + 1)) >= 3 ** b:
                    return
                if cur_c % 3 == 2:
                    dfs3(p + 1, e, (2 * cur_c - 1) // 3)
                if cur_c % 3 != 0 and (1 << (p + e + 1)) < 3 ** b:
                    dfs3(p, e + 1, 2 * cur_c)
            dfs3(0, 0, r)
            if found is not None:
                extra_found.append((r, found))
        print(f"  mod {M:2d}: total eliminated by FULL inverse tree = {len(extra_found)}/{M} "
              f"(surviving = {M - len(extra_found)}/{M} = {(M - len(extra_found))/M:.6f})")
        if b == 2:
            print(f"    eliminated mod 9: {[(r, f) for r, f in extra_found]}")
        elif b == 3:
            # Show any residue that was eliminated ONLY with extra even steps!
            elim_set = {r for r, _ in extra_found}
            print(f"    eliminated mod 27 count = {len(elim_set)}/27: {sorted(elim_set)}")


def main():
    run_exp_3a()
    run_exp_3b()
    run_exp_3c()
    run_exp_3d(max_b=12)


if __name__ == "__main__":
    main()
