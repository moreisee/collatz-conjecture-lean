#!/usr/bin/env python3
"""
Follow-up verification script for three questions:
1. Exact structure of stationary distribution pi_M on Z/(2^a 3^b Z) (uniform vs non-uniform on Z/3^b Z^*).
2. Asymptotic decay fit of Terras vs Coalescence survival densities for k=1..30.
3. Combined (2^k * 3^b) sieve: does extra 3-adic modulus unlock EXTRA j>=1 coalescences
   beyond the CRT product of pure 2^k coalescence and pure 3^b (j=0) backward sieves?
"""

import math
import numpy as np


def check_stationary_uniformity():
    print("=== 1. Stationary Distribution Structure on Z / (2^a 3^b Z) ===")
    for a, b in [(2, 1), (3, 1), (2, 2), (3, 2), (3, 3), (4, 2)]:
        M = (1 << a) * (3 ** b)
        P = np.zeros((M, M), dtype=float)
        for r in range(M):
            for q in (0, 1):
                n = r + q * M
                nxt = (n // 2 if n % 2 == 0 else (3 * n + 1) // 2) % M
                P[r, nxt] += 0.5
        pi = np.ones(M) / M
        for _ in range(1000):
            pi_new = pi @ P
            if np.max(np.abs(pi_new - pi)) < 1e-15:
                pi = pi_new
                break
            pi = pi_new
        supp = pi[pi > 1e-12]
        # Marginal mod 2^a and marginal mod 3^b
        m2 = np.zeros(1 << a)
        m3 = np.zeros(3 ** b)
        for r in range(M):
            m2[r % (1 << a)] += pi[r]
            m3[r % (3 ** b)] += pi[r]
        print(f"M=2^{a}*3^{b}={M:3d}: supp={len(supp):3d}, min(pi_supp)={supp.min():.6f}, max(pi_supp)={supp.max():.6f}, "
              f"ratio={supp.max()/supp.min():.4f}, max|m2 - unif|={np.max(np.abs(m2 - 1/(1<<a))):.2e}")
        if b == 2 and a == 2:
            print("  mod 9 marginal:", [round(float(x), 6) for x in m3])
        if b == 3 and a == 3:
            print("  mod 27 non-zero marginals min/max:", round(float(m3[m3 > 1e-12].min()), 6), round(float(m3.max()), 6))


def check_decay_fits():
    print("\n=== 2. Asymptotic Decay Fit of k=1..30 Sieve Densities ===")
    # Read sieve_k30.txt
    terras = []
    coal = []
    mode = None
    with open("/Users/tony/math/experiments/sieve_k30.txt") as f:
        for line in f:
            if "Terras/Everett" in line:
                mode = "terras"
                continue
            if "Minimal-Counterexample" in line:
                mode = "coal"
                continue
            if "|" in line and not line.strip().startswith("k"):
                parts = [p.strip() for p in line.split("|")]
                if parts[0].isdigit():
                    k = int(parts[0])
                    surv = int(parts[2])
                    dens = surv / (1 << k)
                    if mode == "terras":
                        terras.append((k, surv, dens))
                    elif mode == "coal":
                        coal.append((k, surv, dens))

    # Fit log(D(k) * sqrt(k)) = c + k * log(gamma) over k = 10..30 (only at active drop steps for Terras)
    t_opt = math.log(math.log(2) / math.log(1.5)) / math.log(3)
    gamma_theory = 0.5 * ((1.5 ** t_opt) + (0.5 ** t_opt))

    for name, data in [("Terras (k=12..30)", terras[11:]), ("Coalescence (k=12..30)", coal[11:])]:
        ks = np.array([x[0] for x in data], dtype=float)
        ds = np.array([x[2] for x in data], dtype=float)
        # Pure exponential fit log(D) = a + b*k
        b_exp, a_exp = np.polyfit(ks, np.log(ds), 1)
        # Cramer form log(D * sqrt(k)) = a + b*k
        b_cram, a_cram = np.polyfit(ks, np.log(ds * np.sqrt(ks)), 1)
        print(f"  {name:24s}: pure exp base={math.exp(b_exp):.6f} | Cramer-form gamma={math.exp(b_cram):.6f} (theory Terras={gamma_theory:.6f})")

    # Ratio Coal / Terras at key k
    print("  Ratio Surviving(Coal) / Surviving(Terras):")
    for k in [6, 8, 10, 12, 16, 20, 24, 28, 30]:
        dt = terras[k - 1][2]
        dc = coal[k - 1][2]
        print(f"    k={k:2d}: Terras={dt:.6f}, Coal={dc:.6f}, ratio={dc/dt:.4f}")


def check_combined_2k_3b():
    print("\n=== 3. Combined (2^k * 3^b) Minimal-Counterexample Sieve ===")
    print("Testing whether extra 3^b modulus enables MORE j>=1 coalescences than CRT product!")

    def t_acc_iter(n, steps):
        for _ in range(steps):
            n = n // 2 if n % 2 == 0 else (3 * n + 1) // 2
        return n

    def has_smaller_preimage(M, r, o_eff, b_val, max_e):
        """
        From y(q) = 3^{o_eff} * q + b_val (where n = M*q + r, M = 2^k * 3^b),
        check if inverse steps (p <= o_eff odd-inv, e even-inv) reach A' < M
        (or A' == M and B' < r), where A' = 2^{p+e} * 3^{o_eff - p}.
        Note: for j < k, y(q) = 2^{k-j} * 3^{o_j + b} q + b_val!
        Wait: let's just check at exact step j (where we pass slope factor s2 = 2^{k-j}, s3 = 3^{o_j + b})!
        """
        found = False
        def dfs(p, e, cur_b, s2_pow, s3_pow):
            nonlocal found
            if found:
                return
            if p >= 1:
                A_prime = (1 << (s2_pow + p + e)) * (3 ** (s3_pow - p))
                if A_prime < M or (A_prime == M and cur_b < r):
                    found = True
                    return
            if p >= s3_pow:
                return
            # Lower bound on achievable A' by doing all remaining odd-inverses with 0 more even-inverses:
            # 2^{s2_pow + s3_pow + e}
            if (1 << (s2_pow + s3_pow + e)) > M:
                return
            if cur_b % 3 == 2:
                dfs(p + 1, e, (2 * cur_b - 1) // 3, s2_pow, s3_pow)
            if not found and cur_b % 3 != 0 and e < max_e and (1 << (s2_pow + s3_pow + e + 1)) <= M:
                dfs(p, e + 1, 2 * cur_b, s2_pow, s3_pow)

        dfs(0, 0, b_val, 0, o_eff)
        return found

    for k, b in [(4, 1), (5, 1), (6, 1), (8, 1), (4, 2), (6, 2), (8, 2)]:
        M = (1 << k) * (3 ** b)
        surv_combined = 0
        # Also count CRT product: survives pure 2^k coal AND survives pure 3^b (j=0)
        # Compute pure 2^k surviving set
        surv2 = set()
        for r2 in range(1 << k):
            # run k steps
            B = r2
            o = 0
            elim = False
            for j in range(1, k + 1):
                if B % 2 == 0:
                    B //= 2
                else:
                    B = (3 * B + 1) // 2
                    o += 1
                if (3 ** o) < (1 << j):
                    elim = True
                    break
                if o >= 1:
                    # check coalescence at step j with M_j = 2^j, r_j = r2 % 2^j, b_j = t_acc_iter(r_j, j)
                    rj = r2 & ((1 << j) - 1)
                    bj = t_acc_iter(rj, j)
                    if has_smaller_preimage(1 << j, rj, o, bj, j):
                        elim = True
                        break
            if not elim:
                surv2.add(r2)

        # Pure 3^b surviving set at j=0
        surv3 = set()
        for r3 in range(3 ** b):
            if r3 % 3 == 0:
                surv3.add(r3)
            elif not has_smaller_preimage(3 ** b, r3, b, r3, 2 * b):
                surv3.add(r3)

        crt_surv = len(surv2) * len(surv3)

        # Now full combined check mod M = 2^k * 3^b:
        # Check j = 0..k with exact affine state y_j(q) = 2^{k-j} * 3^{o_j + b} q + b_j!
        # Wait: at step j, n = M*q + r = 2^j * (2^{k-j} 3^b q + r // 2^j) + (r % 2^j),
        # actually simpler: track exact (s2_pow, s3_pow, B_val) starting from (k, b, r)!
        extra_elim_examples = []
        for r in range(M):
            s2_pow = k
            s3_pow = b
            B = r
            elim = False
            # j = 0 check
            if has_smaller_preimage(M, r, b, r, 2 * b):  # wait: s2_pow = k here!
                pass
            # Let's write inline general checker with s2_pow!
            def check_state(s2p, s3p, cur_B):
                found = False
                def dfs(p, e, cb):
                    nonlocal found
                    if found:
                        return
                    if p >= 1:
                        Ap = (1 << (s2p + p + e)) * (3 ** (s3p - p))
                        if Ap < M or (Ap == M and cb < r):
                            found = True
                            return
                    if p >= s3p:
                        return
                    if (1 << (s2p + s3p + e)) > M:
                        return
                    if cb % 3 == 2:
                        dfs(p + 1, e, (2 * cb - 1) // 3)
                    if not found and cb % 3 != 0 and (1 << (s2p + s3p + e + 1)) <= M:
                        dfs(p, e + 1, 2 * cb)
                dfs(0, 0, cur_B)
                return found

            if check_state(s2_pow, s3_pow, B):
                elim = True
            else:
                for j in range(1, k + 1):
                    if B % 2 == 0:
                        B //= 2
                        s2_pow -= 1
                    else:
                        B = (3 * B + 1) // 2
                        s2_pow -= 1
                        s3_pow += 1
                    # Drop check: 2^{s2_pow} * 3^{s3_pow} < M
                    if (1 << s2_pow) * (3 ** s3_pow) < M:
                        elim = True
                        break
                    if check_state(s2_pow, s3_pow, B):
                        elim = True
                        break
            if not elim:
                surv_combined += 1
            elif (r % (1 << k)) in surv2 and (r % (3 ** b)) in surv3:
                if len(extra_elim_examples) < 3:
                    extra_elim_examples.append(r)

        print(f"  k={k}, b={b} (M={M:4d}): CRT_indep={crt_surv:4d}/{M} ({crt_surv/M:.5f}) | "
              f"Combined={surv_combined:4d}/{M} ({surv_combined/M:.5f}) | "
              f"Extra_coupled_elims={crt_surv - surv_combined:3d} (e.g. {extra_elim_examples})")


if __name__ == "__main__":
    check_stationary_uniformity()
    check_decay_fits()
    check_combined_2k_3b()
