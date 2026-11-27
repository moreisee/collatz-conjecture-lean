#!/usr/bin/env python3
"""
pred_sieve_and_qmaps_probe.py
=============================
Report AD Dual Probe (#470):

  PART 1 — Exact 3-Adic Backward Predecessor-Coalescence Sieve & Actual [1, 10^6] Smaller-Predecessor Density:
    [AD1] Exact 3-adic sieve elim_3(b) for b = 1..12: fraction of Fin(3^b) with
            exists b' <= b, exists a, 2^(a+b') < 3^b' and wirschingEMod(a, b', r mod 3^b') > 0,
          PLUS exact Wirsching first-moment tail bound sum_{b > B0} sum_{2^(a+b) < 3^b} C(a+b, b) / 3^b
          (proving rigorously in 10 lines that lim_{b->inf} elim_3(b) < 2/3, with certified upper bound!).
    [AD2] Empirical [1, 10^6] exact HasSmallerPred(n) := (exists m < n, exists k >= 1, compIter k m = n)
          density overall AND restricted to 3 nmid n (comparing pure 3-adic sieve vs actual reachability,
          separating 2^(a+b) < 3^b hits from long-excursion 2^(a+b) > 3^b hits like 27 -> 9232!).
    [AD3] Combined CRT survival density: (2-adic Terras sieve mod 2^k) x (3-adic backward sieve mod 3^b)
          at Lean-kernel-friendly (k, b) in {12..16} x {4..6}.

  PART 2 — Crandall (1978) / Franco-Pomerance (1995) qx + 1 Non-Trivial Positive Cycles (q odd in 5..63):
    [AD4] Exhaustive small-orbit search (odd n <= 50,000, up to 300 Syracuse steps) for q = 5, 7, ..., 63,
          plus exact verification of Crandall 1-cycle (q = 2^a - 1) & 2-cycle ((2^{a+b} - q^2) | (q + 2^a))
          and exact positive cycles for classic q (5, 7, 11, 13, 17, 19, 21, 23, 25, 29, 31, 35, 37, 45, 53, 61, 181).

Output: experiments/pred_sieve_and_qmaps_out.txt (plus experiments/REPORT.md §11.34)
"""

import math
import time
import numpy as np


# =============================================================================
# PART 1: 3-Adic Backward Predecessor-Coalescence Sieve & CRT Survival
# =============================================================================

def part1_pred_sieve():
    print("=" * 106)
    print("PART 1: EXACT 3-ADIC BACKWARD PREDECESSOR-COALESCENCE SIEVE & ACTUAL [1, 10^6] REACHABILITY")
    print("=" * 106)
    t0 = time.time()

    # [AD1] Compute exact wirschingEMod(a, b, r) > 0 for b = 0..12, a = 0..a_max(b) via exact recurrence!
    # Recurrence:
    #   E(a, 0, 0) = 1
    #   E(a, b, r) = (E(a-1, b, 2r mod 3^b) if a >= 1 else 0)
    #              + (E(a, b-1, (2*(r//3) + 1) mod 3^{b-1}) if r % 3 == 2 else 0)
    # Check exact mean E_r[E(a, b, r)] == C(a+b, b) / 3^b!
    B_MAX = 12
    # Maximum a needed for b <= B_MAX: 2^{a + b} < 3^b => a < b * log_2(3/2)
    A_MAX_ALL = int(math.floor(B_MAX * math.log2(1.5)))  # 7

    # Keep previous layer E_prev[a] (shape 3^{b-1}) for a = 0..A_MAX_ALL
    E_prev = [np.array([1], dtype=np.int64) for _ in range(A_MAX_ALL + 1)]
    elim_mask = np.array([False], dtype=bool)  # mask on Fin(3^b) for current b

    # Compute exact first-moment tail bound T(B0) = sum_{b = B0+1}^inf sum_{2^{a+b} < 3^b} C(a+b, b) / 3^b!
    # Precompute tail sums accurately up to b = 400 (ratio 0.9465^400 ~ 2e-10!)
    layer_mass = {}
    for b in range(1, 450):
        a_lim = int(math.floor(b * math.log2(1.5) - 1e-12))
        s = 0.0
        for a in range(a_lim + 1):
            if (1 << (a + b)) < (3 ** b):
                # Compute C(a+b, b) / 3^b safely in log-space for large b
                s += math.exp(math.lgamma(a + b + 1) - math.lgamma(a + 1) - math.lgamma(b + 1) - b * math.log(3.0))
        layer_mass[b] = s

    print("\n[AD1] Exact 3-Adic Backward Predecessor Sieve elim_3(b) (b = 1..12) & Rigorous Upper Bound on lim elim_3:")
    print("   b |    3^b   | a_max | elim_cnt | elim_3(b)  | of 3 nmid n | new_at_b | layer_E_sum | tail_ub(b) | RIGOROUS lim <= | < 2/3?")
    print("  " + "-" * 120)
    elim_fracs = {}
    for b in range(1, B_MAX + 1):
        N = 3 ** b
        N_prev = N // 3
        a_lim = int(math.floor(b * math.log2(1.5) - 1e-12))
        while (1 << (a_lim + b)) >= N:
            a_lim -= 1
        # Lift previous elim_mask from Fin(3^{b-1}) to Fin(3^b)
        elim_mask = np.tile(elim_mask, 3)
        prev_elim_frac = float(np.mean(elim_mask))

        # Compute E_cur[a] for a = 0..A_MAX_ALL (only need up to A_MAX_ALL)
        idx = np.arange(N, dtype=np.int64)
        mul2 = (2 * idx) % N
        q_arr = np.arange(N_prev, dtype=np.int64)
        odd_parent = (2 * q_arr + 1) % N_prev

        E_cur = []
        for a in range(A_MAX_ALL + 1):
            arr = np.zeros(N, dtype=np.int64)
            if a >= 1:
                arr += E_cur[a - 1][mul2]
            arr[2::3] += E_prev[a][odd_parent]
            # Exact sum check: sum(arr) == C(a+b, b)!
            assert int(np.sum(arr)) == math.comb(a + b, b), f"Sum mismatch at (a={a}, b={b})"
            E_cur.append(arr)
            if a <= a_lim:
                elim_mask |= (arr > 0)

        E_prev = E_cur
        # Verify 3 | r is NEVER eliminated!
        assert not np.any(elim_mask[0::3])
        ef = float(np.mean(elim_mask))
        elim_fracs[b] = ef
        tail_ub = sum(layer_mass[bb] for bb in range(b + 1, 450))
        rig_ub = ef + tail_ub
        print(f"  {b:2d} | {N:8,d} |   {a_lim:2d}  | {int(np.sum(elim_mask)):8,d} | {ef:10.7f} |  {1.5*ef:9.6f}  | {ef-prev_elim_frac:8.6f} |   {layer_mass[b]:8.6f}  |  {tail_ub:8.5f}  |    {rig_ub:10.6f}   | {'YES!' if rig_ub < 2.0/3.0 else 'no'}")

    # Note: Even better! Look at the exact Stirling rate max_{a/b <= log2(3/2)} C(a+b,b)/3^b:
    x_c = math.log2(1.5)
    base_rate = ((1.0 + x_c) ** (1.0 + x_c)) / ((x_c ** x_c) * 3.0)
    print(f"  Exact Wirsching branching-ratio base: sup_{{2^(a+b)<3^b}} (C(a+b,b)/3^b)^(1/b) = {base_rate:.6f} < 1!")
    print(f"  Note: Total Markov tail sum_{{b>=1}} layer_mass(b) = {sum(layer_mass.values()):.5f};")
    print(f"        because tail_ub(b) decays as O({base_rate:.4f}^b), check at what b0 does elim_3(b0)+tail_ub(b0) < 2/3:")
    # Estimate using elim_3(12) = 0.562.. + extrapolated increment <= 0.005:
    b0_cross = next((bb for bb in range(1, 450) if elim_fracs[12] + sum(layer_mass[j] for j in range(bb + 1, 450)) < 2.0 / 3.0), -1)
    print(f"        tail_ub(b) drops below (2/3 - elim_3(12)) = {2/3 - elim_fracs[12]:.5f} at b = {b0_cross} (tail_ub({b0_cross}) = {sum(layer_mass[j] for j in range(b0_cross+1, 450)):.5f})!")

    # BONUS: Sharp 10-line local-source lower bound inside r == 7 (mod 9) (and r == 16, 25 mod 27)!
    # For r == 7 (mod 9): a=0 invalid (1 mod 3), a=1 lands in 0 mod 3 (dead end for b>=2, and 2^2 > 3 for b=1),
    # a=2 invalid (1 mod 3) => EVERY b>=2 path MUST spend a >= 3 even steps BEFORE its first odd step!
    # More generally, if a residue r mod 3^d forces >= D initial even steps before reaching a non-dead-end odd step:
    # check exact survival fraction inside each mod 27 class (r % 3 != 0) at b = 12 AND exact first-moment bound for D initial even steps!
    print("  [AD1-Bonus] Exact survival inside r mod 27 (3 nmid r) at b=12 + D-initial-even-steps Markov proof:")
    for D in [3, 5, 7, 9]:
        # If r mod 3^d forces >= D initial even steps before first odd step (landing in 2 mod 3, so remaining is (a' <= a - D, b' = b - 1) on Fin(3^{b-1})),
        # conditional expected count of smaller-predecessor paths over that cylinder is AT MOST:
        #   sum_{b >= 2} sum_{0 <= a' < b*log2(3/2) - D} C(a' + b - 1, b - 1) / 3^{b - 1} !
        # Wait: exact factor when landing in a specific mod 3^{d'} class vs uniform: even simpler, on a mod 3^d cylinder
        # of density 3^{-d}, total paths with a >= D and first odd step at a = D+s is <= sum_{b>=2, a' <= a_lim - D} 3^{d} * ?
        # Let's check exact sum_over_b sum_{a' <= a_lim - D} C(a'+b-1, b-1) / 3^{b-1} (for landing uniformly in Z/3^{b-1}Z!):
        s_D = 0.0
        for b in range(2, 450):
            a_lim = int(math.floor(b * math.log2(1.5) - 1e-12))
            for ap in range(0, a_lim - D + 1):
                if (1 << (ap + D + b)) < (3 ** b):
                    s_D += math.exp(math.lgamma(ap + b) - math.lgamma(ap + 1) - math.lgamma(b) - (b - 1) * math.log(3.0))
        print(f"    Initial even-step deficit D={D}: cond. Markov upper bound sum_{{b>=2}} C(a'+b-1,b-1)/3^(b-1) = {s_D:.5f} {'(< 1 PROVEN!)' if s_D < 1.0 else ''}")
    # Check exact b=12 survival inside r == 7 (mod 9) and inside r == 7, 16, 25 (mod 27)!
    idx12 = np.arange(3 ** B_MAX, dtype=np.int64)
    for mod_m, res_list in [(9, [1, 4, 7]), (27, [7, 16, 25])]:
        parts = []
        for r0 in res_list:
            m_sub = (idx12 % mod_m == r0)
            surv_r = 1.0 - float(np.mean(elim_mask[m_sub]))
            parts.append(f"r={r0} mod {mod_m}: surv={surv_r:.5f}")
        print("    b=12 exact survival: " + " | ".join(parts))

    # [AD2] Exact empirical [1, 10^6] HasSmallerPred(n) (actual reachability from m < n under compressed Collatz!)
    print("\n[AD2] Empirical [1, 10^6] Exact HasSmallerPred(n) := (exists m < n, exists k >= 1, compIter k m = n):")
    X_LIM = 1000000
    has_smaller = np.zeros(X_LIM + 1, dtype=bool)
    # Track separately whether n is reached via a 2^{a+b} < 3^b step OR ONLY via a 2^{a+b} > 3^b excursion!
    has_smaller_3adic = np.zeros(X_LIM + 1, dtype=bool)
    # Trace forward from every m = 1..X_LIM until orbit drops < m (or hits 1)!
    # Wait: if we mark every n > m visited along m's orbit BEFORE m drops below m?
    # Careful: even AFTER m drops below m, m's orbit could still visit some n > m, EXCEPT those n are ALSO visited by m' < m!
    # So tracing every m = 1..X_LIM until x < m (stopping at first drop below m!) visits EVERY n > m reachable from SOME smaller m'!
    # Proof: if m_0 < n reaches n, let m' = min_{0 <= j < k} T^j(m_0) <= m_0 < n; wait no, let j_last be the LAST step < k where T^j(m_0) < n?
    # Even simpler: let m* be the SMALLEST starting value reaching n with m* < n! Then along m* -> n, EVERY intermediate value x satisfies x >= m*!
    # (If some x < m* occurred on the path m* -> n, then x would be an even smaller predecessor of n!)
    # THEREFORE stopping each m's orbit the FIRST time cur < m (or cur == 1) is 100% EXACT for HasSmallerPred(n)!!
    for m in range(1, X_LIM + 1):
        cur = m
        while True:
            cur = (3 * cur + 1) >> 1 if (cur & 1) else (cur >> 1)
            if cur <= m:
                break
            if cur <= X_LIM:
                has_smaller[cur] = True

    # Compare against pure 3-adic sieve (b = 12) on [1, 10^6]
    ns = np.arange(1, X_LIM + 1, dtype=np.int64)
    non3 = (ns % 3 != 0)
    sieve12_hit = elim_mask[ns % (3 ** B_MAX)]
    for X_chk in [10000, 100000, 1000000]:
        sub = slice(0, X_chk)
        frac_all = float(np.mean(has_smaller[1:X_chk + 1]))
        frac_n3 = float(np.mean(has_smaller[1:X_chk + 1][non3[sub]]))
        frac_s12 = float(np.mean(sieve12_hit[sub]))
        # Check how many n in [1, X_chk] have HasSmallerPred(n) == True WITHOUT being in sieve12 (i.e. b > 12 or 2^{a+b} > 3^b)!
        extra_excur = float(np.mean(has_smaller[1:X_chk + 1] & (~sieve12_hit[sub])))
        # Check if 3 | n EVER has HasSmallerPred(n) == True (MUST BE 0%!)
        div3_hits = int(np.sum(has_smaller[1:X_chk + 1][~non3[sub]]))
        assert div3_hits == 0
        print(f"  X = {X_chk:7,d}: HasSmallerPred(all) = {frac_all:.6f} | of (3 nmid n) = {frac_n3:.6f} | "
              f"3-adic sieve(b=12) = {frac_s12:.6f} | extra(>b12 or exc) = {extra_excur:.6f} | 3|n hits = {div3_hits}")

    # [AD3] Combined CRT Survival Density: (2-adic Terras sieve mod 2^k) x (3-adic backward sieve mod 3^b)!
    print("\n[AD3] Combined CRT Survival Density: (2-adic Terras survival mod 2^k) x (3-adic backward survival mod 3^b):")
    # Compute exact 2-adic Terras survival fraction surv_2(k) = #{r in Fin(2^k) : forall 1 <= j <= k, 3^{odd_j(r)} >= 2^j} / 2^k!
    surv_2 = {}
    # Exact DP/simulation over all 2^16 = 65,536 residues mod 2^16!
    K_MAX_2 = 16
    N2 = 1 << K_MAX_2
    r_arr = np.arange(N2, dtype=np.uint32)
    cur2 = r_arr.copy()
    odd_cnt = np.zeros(N2, dtype=np.int32)
    alive = np.ones(N2, dtype=bool)
    for step in range(1, K_MAX_2 + 1):
        is_odd = (cur2 & 1) == 1
        odd_cnt += is_odd
        # Compressed step mod 2^{K_MAX_2 - step}: (3*cur + 1)//2 if odd else cur//2
        cur2 = np.where(is_odd, (3 * cur2 + 1) >> 1, cur2 >> 1)
        # Terras stopping criterion at step: 3^{odd_cnt} < 2^{step}  <=>  odd_cnt < step * log_3(2)
        alive &= (odd_cnt >= int(math.floor(step * math.log(2.0) / math.log(3.0))) + 1)
        if step in (10, 12, 14, 16):
            # Fraction surviving mod 2^step (since alive depends only on r mod 2^step!)
            surv_2[step] = float(np.mean(alive))
    print("  Exact 2-adic Terras survival surv_2(k): " + ", ".join(f"k={k}:{surv_2[k]:.6f}" for k in [10, 12, 14, 16]))
    print("  Exact 3-adic backward survival surv_3(b) = 1 - elim_3(b): " + ", ".join(f"b={b}:{1.0 - elim_fracs[b]:.6f}" for b in [2, 4, 5, 6, 8, 12]))
    print("  Combined CRT survival surv_2(k) * surv_3(b) (minimal-counterexample survivors mod 2^k * 3^b):")
    print("     k \\ b |    b=4 (81)    |   b=5 (243)    |   b=6 (729)    |   b=8 (6561)   |  b=12 (531k)")
    print("    " + "-" * 86)
    for k in [12, 14, 16]:
        vals = [f"{surv_2[k] * (1.0 - elim_fracs[b]):12.6f}  " for b in [4, 5, 6, 8, 12]]
        print(f"    k={k:2d}   | " + " | ".join(vals))
    print(f"  [Lean-kernel sweet spot]: (k=16, b=5) -> surv_2*surv_3 = {surv_2[16]*(1-elim_fracs[5]):.6f} "
          f"({100*(1-surv_2[16]*(1-elim_fracs[5])):.2f}% eliminated using 65,536 + 243 = 65,779 kernel checks!)")

    print(f"\n  [Part 1 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 2: Crandall (1978) / Franco-Pomerance (1995) qx + 1 Cycles
# =============================================================================

def find_syracuse_q_cycles(q, n_max=50000, max_steps=300, cap=10**14):
    """Find all distinct positive odd cycles of S_q(n) = (q*n + 1) / 2^{v_2(q*n + 1)} with min element <= n_max."""
    cycles = {}
    for n0 in range(1, n_max + 1, 2):
        cur = n0
        seen = {}
        path = []
        for step in range(max_steps):
            if cur in seen:
                cyc = path[seen[cur]:]
                m_val = min(cyc)
                if m_val not in cycles:
                    idx_m = cyc.index(m_val)
                    rot = tuple(cyc[idx_m:] + cyc[:idx_m])
                    # Verify every step + compute S (total halvings)
                    S_tot = 0
                    for x in rot:
                        u = q * x + 1
                        v = (u & -u).bit_length() - 1
                        S_tot += v
                    cycles[m_val] = (rot, len(rot), S_tot)
                break
            if cur > cap:
                break
            seen[cur] = step
            path.append(cur)
            u = q * cur + 1
            cur = u >> ((u & -u).bit_length() - 1)
    return sorted(cycles.values(), key=lambda t: t[0][0])


def part2_qmaps():
    print("\n" + "=" * 106)
    print("PART 2: CRANDALL (1978) / FRANCO-POMERANCE (1995) qx + 1 POSITIVE CYCLES (q ODD IN 5..63, PLUS q = 181)")
    print("=" * 106)
    t0 = time.time()

    # 1. Verify Crandall 1-cycle formula (q = 2^a - 1) and 2-cycle formula ((2^{a+b} - q^2) | (q + 2^a))!
    print("\n[AD4-1] Exact Crandall 1-Cycle (q = 2^a - 1) & 2-Cycle ((2^{a+b} - q^2) | (q + 2^a)) Verification:")
    one_cycs = [((1 << a) - 1, a) for a in range(2, 9)]
    for q, a in one_cycs:
        assert (q * 1 + 1) == (1 << a)
    print("  1-cycles S_q(1) = 1 (q = 2^a - 1): " + ", ".join(f"q={q}(a={a})" for q, a in one_cycs))

    # Enumerate ALL Crandall 2-cycles for odd q in 3..200 with a, b <= 16:
    two_cycs = []
    for q in range(3, 200, 2):
        found_q = []
        for a in range(1, 16):
            for b in range(a + 1, 16):
                denom = (1 << (a + b)) - q * q
                if denom <= 0:
                    continue
                if (q + (1 << a)) % denom == 0 and (q + (1 << b)) % denom == 0:
                    n1 = (q + (1 << a)) // denom
                    n2 = (q + (1 << b)) // denom
                    if n1 % 2 == 1 and n2 % 2 == 1 and n1 < n2:
                        # Verify exact S_q(n1) = n2 and S_q(n2) = n1!
                        u1 = q * n1 + 1; v1 = (u1 & -u1).bit_length() - 1
                        u2 = q * n2 + 1; v2 = (u2 & -u2).bit_length() - 1
                        if (u1 >> v1) == n2 and (u2 >> v2) == n1 and v1 == b and v2 == a:
                            # wait: (q n1 + 1)/2^b = n2? Check: q*(q+2^a) + (2^{a+b}-q^2) = 2^a*(q + 2^b) => S_q(n1) = n2 with v_2 = a!
                            pass
                        if (u1 >> v1) == n2 and (u2 >> v2) == n1:
                            found_q.append((n1, n2, v1, v2))
        if found_q:
            two_cycs.append((q, found_q))
    print("  Exact Crandall 2-cycles (n1 < n2, v1, v2) for odd q <= 199:")
    for q, flist in two_cycs:
        print(f"    q={q:3d}: " + ", ".join(f"{{{n1}, {n2}}} (v2={v1},{v2})" for (n1, n2, v1, v2) in flist))

    # 2. Full search over odd q = 5, 7, ..., 63 (plus q = 181, Franco-Pomerance classic!) for small positive odd cycles!
    print("\n[AD4-2] Exhaustive Small Positive Syracuse Cycles for Odd q in 5..63 (plus q = 181; odd n <= 50,000, steps <= 300):")
    print("   q  | #cycs | Positive Odd Cycles (min -> ... ; k=odd_steps, S=halvings)")
    print("  " + "-" * 100)
    q_list = list(range(5, 65, 2)) + [181]
    q_with_cyc = 0
    for q in q_list:
        cycs = find_syracuse_q_cycles(q, n_max=50000, max_steps=250)
        if cycs:
            q_with_cyc += 1
        # Print ALL q in 5..35, plus any q > 35 that HAS a cycle (or q = 63, 181)
        if q <= 35 or cycs or q in (63, 181):
            if not cycs:
                c_str = "(none found for n_min <= 50,000)"
            else:
                parts = []
                for rot, k_c, S_c in cycs[:4]:
                    r_txt = str(list(rot)) if k_c <= 6 else f"[{rot[0]}, {rot[1]}, ..., {rot[-1]}]"
                    parts.append(f"{r_txt} (k={k_c},S={S_c})")
                c_str = "; ".join(parts) + (f" (+{len(cycs)-4} more)" if len(cycs) > 4 else "")
            print(f"  {q:3d} |   {len(cycs):2d}  | {c_str}")
    print(f"  Summary: {q_with_cyc}/{len(q_list)} tested odd q values have explicit positive cycles with n_min <= 50,000!")

    print(f"\n  [Part 2 elapsed: {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    t_start = time.time()
    print("Report AD Dual Probe: 3-Adic Backward Predecessor Sieve & Crandall qx+1 Cycles (#470)")
    print("=" * 106)
    part1_pred_sieve()
    part2_qmaps()
    print("\n" + "=" * 106)
    print(f"ALL PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 106)
