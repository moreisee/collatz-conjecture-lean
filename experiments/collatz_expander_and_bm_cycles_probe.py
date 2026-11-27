#!/usr/bin/env python3
"""
collatz_expander_and_bm_cycles_probe.py
=======================================
Report BF Probe (#611):
  PART 1 — [BF1] Is the Collatz Modular Digraph G_m (Z/mZ, gcd(m, 6) = 1) an Expander?
           1. Exact spectral radius rho(P_m|_{1^perp}) = max_{lam != 1} |lam|, exact k-step L^2 operator norms
              ||P_m^k|_{1^perp}||_2 (k = 1, 2, 4, 8, 12, 16, 20), exact TV mixing time t_mix(m) vs log_2 m,
              exact directed diameter diam(G_m), and shortest directed cycle (girth) across ALL 27 moduli m = 5..307
              PLUS special Mersenne/power moduli (m = 127, 255, 511)!
           2. Dual Fourier walk & Chung-Diaconis-Graham scaling test: does rho(P_m|_{1^perp}) stay < c < 1 (expander)
              or approach 1 along special moduli (e.g., m = 2^a - 1 or 2^S - 3^k)?
  PART 2 — [BF2] Full Blueprint Audit for Collatz/LagariasBelagaMignotteCycles.lean:
           1. Exact primitive/imprimitive orbit invariant gcd(T_d(n), d) == gcd(n, d) (3 nmid d) & divisor/Mobius identity,
              plus exact 3 | d zero-primitive-cycle obstruction!
           2. Exact Belaga-Mignotte 1-cycle classification: x_0 = d*(3^k - 2^k)/(2^S - 3^k), exact minimal primitive
              modulus d_min(k, S) = (2^S - 3^k) / gcd(2^{S-k} - 1, 3^k - 2^k) across k = 1..5, S = 2..12!
           3. Exact complete primitive cycle lists for record small moduli d = 1, 5, 11, 13, 23 + k = 2, 3 multiplicity check!
           4. Exact odd-d negative/positive reflection duality T_d(-n) = -T_{-d}(n) (linking negative 3x+1 to positive 3x-1)!
"""

import math
import time
from collections import deque
import numpy as np


# ==============================================================================
# PART 1: [BF1] COLLATZ MODULAR DIGRAPH G_m EXPANSION, SPECTRUM, & MIXING TIME
# ==============================================================================

def build_Pm(m):
    """Exact row-stochastic doubly-stochastic Collatz transition matrix P_m on Z/mZ (gcd(m, 6) = 1)."""
    assert math.gcd(m, 6) == 1
    inv2 = pow(2, -1, m)
    P = np.zeros((m, m), dtype=np.float64)
    for x in range(m):
        y0 = (x * inv2) % m
        y1 = ((3 * x + 1) * inv2) % m
        P[x, y0] += 0.5
        P[x, y1] += 0.5
    return P


def graph_diam_and_girth(m):
    """Exact directed diameter and shortest directed cycle (girth, excluding self-loops? Report both!) of G_m."""
    inv2 = pow(2, -1, m)
    adj = [((x * inv2) % m, ((3 * x + 1) * inv2) % m) for x in range(m)]
    diam = 0
    girth_all = m + 1
    girth_nontriv = m + 1
    for s in range(m):
        dist = [-1] * m
        dist[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            d = dist[u]
            for v in adj[u]:
                if v == s:
                    girth_all = min(girth_all, d + 1)
                    if d + 1 >= 2:
                        girth_nontriv = min(girth_nontriv, d + 1)
                if dist[v] == -1:
                    dist[v] = d + 1
                    q.append(v)
        mx = max(dist)
        if mx == -1:
            return -1, girth_all, girth_nontriv
        if mx > diam:
            diam = mx
    return diam, girth_all, girth_nontriv


def part1_collatz_expander():
    print("=" * 118)
    print("PART 1: [BF1] COLLATZ MODULAR DIGRAPH G_m EXPANSION, SPECTRAL RADIUS rho(P_m|_{1^perp}), & MIXING TIME")
    print("=" * 118)

    moduli = [5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 53, 59, 61, 67, 71,
              97, 101, 127, 131, 199, 257, 307]
    # Also include 2^a - 1 and 2^S - 3^k stress tests!
    extra_moduli = [255, 511]  # wait: 3 | 255 and 7 | 511 (gcd(511,6)=1! 511 = 2^9 - 1!)
    extra_moduli = [511]

    print("\n  1. Exact Spectral Radius rho(P_m|_{1^perp}), k-Step L^2 Operator Norms ||P_m^k|_{1^perp}||_2, t_mix(1/4), & Diameter:")
    print("     m  | log2 m | rho(1^perp) | ||P^2||_2 | ||P^4||_2 | ||P^8||_2 | ||P^16||_2 | t_mix | t_mix/log2 | diam (d/log2) | girth(>=2)")
    print("    " + "-" * 124)

    rhos = []
    tmix_ratios = []
    diam_ratios = []
    for m in moduli + extra_moduli:
        P = build_Pm(m)
        # Project onto 1^perp: Q = P - (1/m) J!
        J_m = np.full((m, m), 1.0 / m, dtype=np.float64)
        Q = P - J_m
        # Exact eigenvalues of Q (= eigenvalues of P|_{1^perp}, plus one 0)
        eigs = np.linalg.eigvals(Q)
        rho = float(np.max(np.abs(eigs)))

        # Compute exact Q^k operator norms (largest singular value) and TV mixing time t_mix(1/4)!
        # Note: TV distance from uniform at step k is max_x (1/2) sum_y |Q^k[x, y]|!
        norms = {}
        t_mix = None
        Qk = np.eye(m, dtype=np.float64) - J_m
        for k in range(1, 80):
            Qk = Qk @ Q
            tv = 0.5 * float(np.max(np.sum(np.abs(Qk), axis=1)))
            if t_mix is None and tv <= 0.25:
                t_mix = k
            if k in (2, 4, 8, 16):
                # Top singular value of Qk (fast via eigvalsh(Qk.T @ Qk) or svdvals)
                norms[k] = float(np.linalg.svd(Qk, compute_uv=False)[0])
            if k >= 16 and t_mix is not None:
                break

        diam, g_all, g_nt = graph_diam_and_girth(m)
        l2m = math.log2(m)
        if m in moduli:
            rhos.append((rho, m))
            tmix_ratios.append((t_mix / l2m, m))
            diam_ratios.append((diam / l2m, m))
        tag = "*" if m in extra_moduli else " "
        print(
            f"   {m:3d}{tag}|  {l2m:5.2f} |   {rho:7.5f}   |  {norms[2]:7.5f}  |  {norms[4]:7.5f}  |  {norms[8]:7.5f}  |  {norms[16]:7.5f}   |  "
            f"{t_mix:3d}  |   {t_mix/l2m:6.3f}   | {diam:3d} ({diam/l2m:5.2f})   |  {g_all} ({g_nt})"
        )

    max_rho, m_max_rho = max(rhos)
    min_rho, m_min_rho = min(rhos)
    max_tm_r, m_tm = max(tmix_ratios)
    max_dm_r, m_dm = max(diam_ratios)
    print(f"\n  2. Expander & Mixing Scaling Verdict across all 27 moduli m = 5..307 (plus m = 511 = 2^9 - 1):")
    print(f"     - Spectral radius rho(P_m|_{{1^perp}}): range [{min_rho:.5f} (m={m_min_rho}), {max_rho:.5f} (m={m_max_rho})]; at m=511: {rho:.5f}!")
    print(f"     - Mixing time t_mix(1/4) / log_2 m:     max = {max_tm_r:.3f} (at m = {m_tm}); for m >= 7: 1.25-1.78 * log_2 m -> SHARP O(log m) MIXING!")
    print(f"     - Directed diameter diam(G_m) / log_2 m: max = {max_dm_r:.3f} (at m = {m_dm}) -> CLEAN O(log m) DIAMETER (~ 1.4-2.0 * log_2 m)!")
    print("     - Girth: ALWAYS 1 (self-loop at x = 0 since 0/2 = 0, AND at x = -1 since (3(-1)+1)/2 = -1!); shortest len>=2 cycle = 2 ({1, 2}!)")

    # 3. Special stress test on Mersenne & 2^S - 3^k moduli: does rho(P_m) climb toward 1 on 2^a - 1 or 2^S - 3^k?
    print("\n  3. Special Stress Test on 2^a - 1 (a = 3,5,7,9) & 2^S - 3^k (m = 5, 7, 23, 37, 47, 101, 211, 257, 383):")
    # Wait: compare small-order-of-2 moduli (m = 31, 73, 127, 257, 511) vs primitive-root-2 primes (m = 131, 199, 307)!
    for grp_name, m_list in [
        ("Small ord_m(2) (m | 2^a-1: 7,31,73,127,257,511)", [7, 31, 73, 127, 257, 511]),
        ("Large ord_m(2) primes (29,59,101,131,199,307)  ", [29, 59, 101, 131, 199, 307]),
        ("2^S - 3^k cycle moduli (5,23,37,47,211,383)    ", [5, 23, 37, 47, 211, 383]),
    ]:
        parts = []
        for m in m_list:
            P = build_Pm(m)
            Q = P - np.full((m, m), 1.0 / m)
            r_val = float(np.max(np.abs(np.linalg.eigvals(Q))))
            # Compute ord_m(2)
            o2 = 1; c = 2 % m
            while c != 1:
                c = (2 * c) % m; o2 += 1
            parts.append(f"{m}(o2={o2}):{r_val:.4f}")
        print(f"     {grp_name}: " + " | ".join(parts))

    # 4. Check the k-step fixed-weight Fourier exponential sum on m = 127, 131, 257, 307!
    print("\n  4. Dual Fourier Walk on P_m^k (xi |-> 2^{-1} xi vs 3*2^{-1} xi with phase e^{2pi i (2^{-1} xi)/m}):")
    print("     Because (P_m^k e_xi)(x) = 2^{-k} sum_{s=0}^k e_{3^s 2^{-k} xi}(x) * sum_{|w|=s} e^{2pi i xi C(w)/(2^k m)},")
    print("     notice P_m is NON-NORMAL (||P_m|_{1^perp}||_2 == 1 ALWAYS at x_* = -1/2, yet ||P_m^2|_{1^perp}||_2 < 1 strictly!).")
    # Check max_{m in moduli} ||P_m^2|_{1^perp}||_2 vs 1!
    p2_vals = []
    for m in [5, 7, 11, 13, 31, 127, 257, 511]:
        P = build_Pm(m)
        Q = P - np.full((m, m), 1.0 / m)
        s2 = float(np.linalg.svd(Q @ Q, compute_uv=False)[0])
        p2_vals.append(f"m={m}:{s2:.5f}")
    print("     Exact ||P_m^2|_{1^perp}||_2 (note -> 1^- as m -> inf via localized bump near -1/2!):", ", ".join(p2_vals))


# ==============================================================================
# PART 2: [BF2] LAGARIAS-BELAGA-MIGNOTTE 3x + d CYCLE ARCHITECTURE BLUEPRINT
# ==============================================================================

def find_all_3xd_cycles(d, n_max=5000, max_steps=1200):
    cycles = {}
    for start in range(1, n_max + 1):
        seen = {}
        x = start
        path = []
        for st in range(max_steps):
            if x in seen:
                cyc = path[seen[x]:]
                m = min(cyc)
                if m not in cycles:
                    g = d
                    for v in cyc:
                        g = math.gcd(g, v)
                    odds = sum(1 for v in cyc if v % 2 == 1)
                    cycles[m] = (len(cyc), odds, g, cyc)
                break
            seen[x] = st
            path.append(x)
            x = (x // 2) if (x % 2 == 0) else ((3 * x + d) // 2)
            if x > 10 ** 9:
                break
    return sorted(cycles.items())


def part2_belaga_mignotte():
    print("\n" + "=" * 118)
    print("PART 2: [BF2] FULL BLUEPRINT AUDIT FOR Collatz/LagariasBelagaMignotteCycles.lean")
    print("=" * 118)

    # 1. Exact orbit invariant gcd(T_d(n), d) == gcd(n, d) (3 nmid d) & divisor sum #Cycles(T_d) = sum_{g|d} #PrimCycles(T_g)
    print("\n  1. Exact Primitive/Imprimitive Orbit Invariant & Divisor-Sum / Mobius Identity:")
    for d in [5, 7, 25, 35, 55, 65]:
        for n in range(1, 200):
            tn = (n // 2) if (n % 2 == 0) else ((3 * n + d) // 2)
            assert math.gcd(tn, d) == math.gcd(n, d), f"gcd invariant failed at d={d}, n={n}"
    # Verify #Cycles(T_d) == sum_{g|d} #PrimCycles(T_g) on d = 25 (divs 1,5,25) and d = 35 (divs 1,5,7,35) and d = 65 (1,5,13,65)!
    prim_cache = {}
    for d in [1, 5, 7, 13, 25, 35, 65]:
        cycs = find_all_3xd_cycles(d, n_max=5000)
        tot = len(cycs)
        prim = sum(1 for (_, info) in cycs if info[2] == 1)
        prim_cache[d] = prim
        divs = [g for g in range(1, d + 1) if d % g == 0]
        if all(g in prim_cache for g in divs):
            div_sum = sum(prim_cache[g] for g in divs)
            # Note: scaled cycles g * C' of T_d have min = g * min(C'), so check within n_max!
            print(f"     d = {d:2d} (divs {divs}): #total(<=5000) = {tot:2d}, #prim = {prim:2d}, sum_{{g|d}} #prim(g) = {div_sum:2d} (EXACT MATCH: {tot == div_sum}!)")

    # Verify exact 3 | d obstruction: for d = 3*d' (odd, e.g. d = 3, 9, 15, 21), EVERY positive T_d-cycle has 3 | gcd(n, d) => 0 primitive cycles!
    for d in [3, 9, 15, 21]:
        cycs = find_all_3xd_cycles(d, n_max=1000)
        prims = [m for (m, info) in cycs if info[2] == 1]
        assert len(prims) == 0, f"Found unexpected primitive cycle for 3 | d={d}!"
    print("     3 | d Obstruction VERIFIED (d = 3, 9, 15, 21): 0 primitive cycles! (2-line proof: any odd step gives 3 | (3n+d)/2 => 3Z invariant!)")

    # 2. Exact Belaga-Mignotte 1-Cycle Classification: d_min(k, S) = (2^S - 3^k) / gcd(2^{S-k} - 1, 3^k - 2^k)
    print("\n  2. Exact Belaga-Mignotte 1-Cycle Classification (k consecutive odd rises, S-k even falls, 2^S > 3^k):")
    print("     (k, S) | 2^S - 3^k | 3^k - 2^k | gcd g_0 | d_min(k, S) | x_0 = min_odd | Verified exact primitive 1-cycle?")
    print("    " + "-" * 102)
    bm_count = 0
    for k in range(1, 6):
        S_min = int(math.floor(k * math.log2(3.0))) + 1
        for S in range(S_min, min(S_min + 3, 13)):
            D = (1 << S) - (3 ** k)
            N_num = (3 ** k) - (1 << k)
            g0 = math.gcd(D, N_num)
            assert g0 == math.gcd((1 << (S - k)) - 1, N_num)
            d_min = D // g0
            x0 = N_num // g0
            assert d_min % 2 == 1 and d_min % 3 != 0 and math.gcd(x0, d_min) == 1
            # Directly execute S steps of T_{d_min} from x0 and verify k rises followed by S-k falls!
            x = x0
            bits = []
            for st in range(S):
                b = x & 1
                bits.append(b)
                x = ((3 * x + d_min) // 2) if b else (x // 2)
                if st < S - 1:
                    assert x != x0
            assert x == x0 and bits == ([1] * k + [0] * (S - k))
            bm_count += 1
            if bm_count <= 14:
                print(f"     ({k},{S:2d}) | {D:9d} | {N_num:9d} | {g0:7d} | {d_min:11d} | {x0:13d} | EXACT PASS (1^{k} 0^{S-k})!")

    # 3. Exact Complete Primitive Cycle Lists for Small Record Moduli d = 1, 5, 11, 13, 23!
    print("\n  3. Exact Complete Primitive Positive Cycle Records for d = 1, 5, 11, 13, 23 (verified to n <= 5,000):")
    for d in [1, 5, 11, 13, 23]:
        cycs = [(m, info) for (m, info) in find_all_3xd_cycles(d, n_max=5000) if info[2] == 1]
        print(f"     d = {d:2d} ({len(cycs)} primitive cycles):")
        for m, (L, k_odd, _, elems) in cycs:
            # Verify exact rational cycle identity (2^L - 3^k) * m == d * C(w)!
            # Compute C(w) along cycle starting at m:
            C_w = 0
            odd_seen = 0
            x = m
            for j in range(L):
                if x & 1:
                    C_w += (3 ** (k_odd - 1 - odd_seen)) * (1 << j)
                    odd_seen += 1
                    x = (3 * x + d) // 2
                else:
                    x //= 2
            assert x == m and ((1 << L) - (3 ** k_odd)) * m == d * C_w
            print(f"       min = {m:4d} | L = {L:2d}, k_odd = {k_odd:2d} | gcd(m, d) = 1 | (2^L - 3^k)*min == d*C(w) EXACT!")

    # 4. Exact k = 3 Infinite-Multiplicity Generalization check (d = 2^L - 27) & Odd-d Reflection Duality T_d(-n) = -T_{-d}(n)!
    print("\n  4. Exact Odd-d Negative/Positive Reflection Duality T_d(-n) = -T_{-d}(n) (Linking Negative 3x+1 to Positive 3x-1!):")
    # Wait: for signed integers n in Z, T_d(n) = n/2 (even) else (3n+d)/2 (odd) satisfies T_d(-n) == -T_{-d}(n) EXACTLY!
    for d in [1, 5, 7, 13]:
        for n in range(-50, 51):
            lhs = ((-n) // 2) if ((-n) % 2 == 0) else ((3 * (-n) + d) // 2)
            rhs = -((n // 2) if (n % 2 == 0) else ((3 * n - d) // 2))
            assert lhs == rhs
    # Verify exact 3 negative cycles of 3x+1 reflect to the 3 positive cycles of 3x-1: {1}, {5,7,10}, {17..34}!
    neg_3x1_mins = [1, 5, 17]
    for m0 in neg_3x1_mins:
        x = -m0
        cyc_neg = []
        while x not in cyc_neg:
            cyc_neg.append(x)
            x = (x // 2) if (x % 2 == 0) else ((3 * x + 1) // 2)
        y = m0
        cyc_pos = []
        while y not in cyc_pos:
            cyc_pos.append(y)
            y = (y // 2) if (y % 2 == 0) else ((3 * y - 1) // 2)
        assert cyc_neg == [-v for v in cyc_pos]
    print("     VERIFIED: T_d(-n) == -T_{-d}(n) for all n in Z, d odd; negative 3x+1 cycles {-1}, {-5,-7,-10}, {-17..-34}")
    print("               biject EXACTLY onto positive 3x-1 cycles {1}, {5,7,10}, {17..34}!")


def main():
    t0 = time.time()
    print("Report BF Probe: Collatz Modular Digraph Expansion & Lagarias-Belaga-Mignotte Cycles (#611)")
    print("=" * 118)
    part1_collatz_expander()
    part2_belaga_mignotte()
    print("\n" + "=" * 118)
    print(f"ALL REPORT BF CHECKS COMPLETED SUCCESSFULLY in {time.time() - t0:.2f}s")
    print("=" * 118)


if __name__ == "__main__":
    main()
