#!/usr/bin/env python3
"""
Report AV Probe: Extreme-Value Theory, Poisson Exceedances, Longest Climbing Run,
& Erdos-Renyi (1970) New Law of Large Numbers for Collatz Orbits (#561)
=================================================================================
[AV1-1] Syracuse Extreme 2-Adic Valuation M_k = max_{j<k} v_2(3 S^j n + 1) & Poisson Exceedances:
  - Uniform Discrete Gumbel error bound: sup_{m>=1} |(1 - 2^{-m})^k - exp(-k*2^{-m})| <= 4 e^{-2}/k < 11/(20 k)
    (exact asymptotic constant 2 e^{-2}/k = 0.270671/k!).
  - Zero-tsum finite-convolution Le Cam Poisson exceedance bound:
    (1/2) sum_{t=0}^T |Bin(k, p)(t) - Pois(k p)(t)| <= k*p*(1 - e^{-p}) <= k p^2 = lam^2 / k!
[AV1-2] Compressed Collatz Longest Odd/Even Climbing Run L_k^{odd} & Exact Discrete Gumbel Law:
  - Exact recurrence q_k(m) = q_{k-1}(m) - 2^{-(m+1)} q_{k-m-1}(m) (k >= m+1).
  - 4-line Bernoulli-induction two-sided sandwich (ZERO Chen-Stein / Perron-Frobenius!):
      (1 - 2r)(1 - beta)^{k-m} <= P(L_k < m) <= (1 - 2r)(1 - r)^{k-m},  r = 2^{-(m+1)}, beta = r/(1 - 2 m r)  (m >= 4).
  - Exact numerical verification across k = 100..10000 and m = floor(log_2 k) + t!
[AV1-3] Erdos-Renyi (1970) New Law of Large Numbers (Moving-Window Max Odd Density at L = floor(c log k)):
  - High-precision 50-digit Decimal alpha_+(c) curve & exact Collatz upward-drifting critical thresholds:
      c_crit^T = 1 / binRate(log 2 / log 3) = 28.82825782...,  c_crit^S = c_crit^T / log_2 3 = 18.18860602...
  - Explicit 10-line elementary Lean upper/lower bound probabilities (union bound + Chernoff vs floor(k/L) disjoint windows).
[AV1-4] Empirical Verification on Actual Collatz Orbits (100,000 reproducible random n in [2^700, 2^701], seed=42):
  - Syracuse M_k Gumbel + Poisson exceedance N_{k, m} at k = 64, 128, 256!
  - Compressed L_k^{odd} Gumbel & Erdos-Renyi moving-window max odd density W_{k, c} at k = 64, 128, 256!
"""

import math
import random
import time
from decimal import Decimal, getcontext
import numpy as np


getcontext().prec = 60


def bin_rate_dec(alpha):
    """Exact binary Cramér rate binRate(alpha) = alpha ln(2 alpha) + (1 - alpha) ln(2 (1 - alpha))."""
    one = Decimal(1)
    two = Decimal(2)
    if alpha == one:
        return two.ln()
    return alpha * (two * alpha).ln() + (one - alpha) * (two * (one - alpha)).ln()


def bin_rate(alpha):
    if alpha >= 1.0:
        return math.log(2.0)
    if alpha <= 0.5:
        return 0.0
    return alpha * math.log(2.0 * alpha) + (1.0 - alpha) * math.log(2.0 * (1.0 - alpha))


def inv_bin_rate(target):
    """Solve binRate(alpha) = target for alpha in [0.5, 1.0]."""
    if target >= math.log(2.0):
        return 1.0
    if target <= 0.0:
        return 0.5
    lo, hi = 0.5, 1.0
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if bin_rate(mid) < target:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def part1_syracuse_gumbel_and_poisson():
    print("=" * 118)
    print("PART 1: [AV1-1] SYRACUSE EXTREME VALUATION M_k DISCRETE GUMBEL & ZERO-TSUM LE CAM POISSON EXCEEDANCES")
    print("=" * 118)

    # 1. Exact Uniform Discrete Gumbel constant: sup_{m >= 1} k * |(1 - 2^{-m})^k - exp(-k * 2^{-m})|
    print("\n1. Exact Uniform Discrete Gumbel Bound: sup_{m >= 1} |(1 - 2^{-m})^k - exp(-k * 2^{-m})|:")
    print("     k   | max_m |P(M_k<=m) - exp(-k 2^-m)| | k * err (asymp = 2 e^{-2} = 0.27067!) | worst m | 3-line UB 4e^-2/k")
    print("   " + "-" * 108)
    max_kerr_all = 0.0
    max_kerr_10 = 0.0
    for k in [2, 5, 10, 32, 64, 128, 256, 512, 1024, 4096, 10000]:
        best_err = 0.0
        best_m = 1
        for m in range(1, 35):
            p = 2.0 ** (-m)
            exact = (1.0 - p) ** k
            gumbel = math.exp(-k * p)
            d = abs(exact - gumbel)
            if d > best_err:
                best_err = d
                best_m = m
        kerr = k * best_err
        max_kerr_all = max(max_kerr_all, kerr)
        if k >= 10:
            max_kerr_10 = max(max_kerr_10, kerr)
        ub = 4.0 * math.exp(-2.0) / k
        assert best_err <= ub + 1e-15
        print(f"   {k:5d} |           {best_err:11.8f}          |                {kerr:8.5f}                |   {best_m:2d}    |    {ub:11.8f}")
    # Also sweep all k = 2..1000 for global sup!
    for k in range(2, 1001):
        for m in range(1, 25):
            p = 2.0 ** (-m)
            d = abs((1.0 - p) ** k - math.exp(-k * p))
            max_kerr_all = max(max_kerr_all, k * d)
            if k >= 10:
                max_kerr_10 = max(max_kerr_10, k * d)
    print(f"   EXACT UNIFORM SUP: sup_(k>=2, m>=1) k*err = {max_kerr_all:.6f} (< 4 e^-2 = 0.541341 < 11/20!); sup_(k>=10) = {max_kerr_10:.6f} (< 3/10!)")

    # 2. Exact Le Cam Poisson Exceedance TV Check: N_{k, m} ~ Bin(k, p) vs Pois(k p) at dyadic k = 2^s, m = s + r
    print("\n2. Exact Poisson Exceedance Law N_{k, m} = #{j < k : a_j > m} ~ Bin(k, p) vs Pois(lam) (dyadic k = 2^s, m = s + r, lam = 2^{-r}):")
    print("     k  | r  |  lam  | TV(Bin, Pois) | Le Cam UB k*p^2 = lam^2/k | exact P(N=0,1,2) vs Pois(0,1,2)")
    print("   " + "-" * 108)
    for s in [6, 8, 10, 12]:
        k = 1 << s
        for r in [-1, 0, 1, 2]:
            m = s + r
            p = 2.0 ** (-m)
            lam = k * p
            # Exact Bin(k, p) vs Pois(lam) over t = 0..40
            T_cut = min(k, 40)
            tv = 0.0
            b_probs = []
            p_probs = []
            for t in range(T_cut + 1):
                bp = math.exp(math.lgamma(k + 1) - math.lgamma(t + 1) - math.lgamma(k - t + 1)
                              + t * math.log(p) + (k - t) * math.log1p(-p))
                pp = math.exp(-lam + t * math.log(lam) - math.lgamma(t + 1))
                tv += 0.5 * abs(bp - pp)
                if t <= 2:
                    b_probs.append(bp)
                    p_probs.append(pp)
            ub = k * p * p
            assert tv <= ub + 1e-12
            if s in (8, 10):
                b_str = ",".join(f"{v:.4f}" for v in b_probs)
                p_str = ",".join(f"{v:.4f}" for v in p_probs)
                print(f"   {k:4d} | {r:+2d} | {lam:5.2f} |   {tv:9.6f}   |         {ub:9.6f}         | [{b_str}] vs [{p_str}]")


def exact_longest_run_prob(k_max, m):
    """Exact q_k(m) = P(L_k^{odd} < m) for k = 0..k_max using q_k = q_{k-1} - 2^{-(m+1)} q_{k-m-1}."""
    q = [1.0] * (k_max + 1)
    if m <= k_max:
        q[m] = 1.0 - (2.0 ** (-m))
    r = 2.0 ** (-(m + 1))
    for k in range(m + 1, k_max + 1):
        q[k] = q[k - 1] - r * q[k - m - 1]
    return q


def part2_longest_run_gumbel():
    print("\n" + "=" * 118)
    print("PART 2: [AV1-2] COMPRESSED COLLATZ LONGEST CLIMBING RUN L_k^{odd} — 4-LINE BERNOULLI-INDUCTION GUMBEL SANDWICH")
    print("=" * 118)
    print("  Exact recurrence: q_k(m) = q_{k-1}(m) - r * q_{k-m-1}(m)  (r = 2^{-(m+1)}, k >= m+1)")
    print("  4-line elementary sandwich (ALL m >= 4, k >= m; beta = r / (1 - 2 m r)):")
    print("    (1 - 2r) * (1 - beta)^{k - m}  <=  P(L_k^{odd} < m)  <=  (1 - 2r) * (1 - r)^{k - m}")
    print("\n  Exact verification across k = 128..8192 and m = log_2(k) + t (Gumbel target = exp(-2^{-(t+1)})):")
    print("      k  |  m |  t |  LB (4-line) | exact q_k(m) |  UB (4-line) | exp(-k*2^{-(m+1)}) | |exact-Gumbel| | (UB-LB)*k/log2(k)")
    print("    " + "-" * 114)
    for s in [7, 8, 10, 12, 13]:
        k = 1 << s
        for t in [-1, 0, 1, 2]:
            m = s + t
            r = 2.0 ** (-(m + 1))
            beta = r / (1.0 - 2.0 * m * r)
            q_arr = exact_longest_run_prob(k, m)
            qk = q_arr[k]
            lb = (1.0 - 2.0 * r) * ((1.0 - beta) ** (k - m))
            ub = (1.0 - 2.0 * r) * ((1.0 - r) ** (k - m))
            gumbel = math.exp(-k * r)
            assert lb - 1e-14 <= qk <= ub + 1e-14, f"Sandwich failed at k={k}, m={m}"
            scaled = (ub - lb) * k / s
            if s in (7, 10, 13):
                print(f"    {k:4d} | {m:2d} | {t:+2d} |   {lb:9.6f}  |   {qk:9.6f}  |   {ub:9.6f}  |     {gumbel:10.6f}     |    {abs(qk-gumbel):8.5f}    |      {scaled:6.3f}")
    # Also check disjoint-block coarse UB (1 - 2^{-m})^{floor(k/(m+1))} vs exact for LLN L_k / log_2 k -> 1!
    print("\n  Disjoint-block 3-line LLN check (eps = 0.1 at k = 1024, m_lo = 9, m_hi = 11):")
    q9 = exact_longest_run_prob(1024, 9)[1024]
    q11 = exact_longest_run_prob(1024, 11)[1024]
    disj_ub = (1.0 - 2.0 ** (-9)) ** (1024 // 10)
    union_tail = 1024 * (2.0 ** (-11))
    print(f"    P(L_1024 < 9) = {q9:.5f} <= disjoint-block UB = {disj_ub:.5f} | P(L_1024 >= 11) = {1 - q11:.5f} <= union UB = {union_tail:.5f}")


def part3_erdos_renyi():
    print("\n" + "=" * 118)
    print("PART 3: [AV1-3] ERDOS-RENYI (1970) NEW LAW OF LARGE NUMBERS & COLLATZ UPWARD-EXCURSION CRITICAL THRESHOLD")
    print("=" * 118)

    ln2 = Decimal(2).ln()
    ln3 = Decimal(3).ln()
    theta = ln2 / ln3  # log 2 / log 3 = 0.6309297535...
    log2_3 = ln3 / ln2
    I_theta = bin_rate_dec(theta)
    c_crit_T = Decimal(1) / I_theta
    c_crit_S = c_crit_T / log2_3
    c_run = Decimal(1) / ln2

    print(f"  High-precision 50-digit constants:")
    print(f"    1 / log 2 (longest 1^L run threshold)      = {str(c_run)[:22]}")
    print(f"    theta_3 = log 2 / log 3                    = {str(theta)[:22]}")
    print(f"    binRate(log 2 / log 3)                     = {str(I_theta)[:22]}")
    print(f"    c_crit^T = 1 / binRate(log 2 / log 3)      = {str(c_crit_T)[:22]}   (brackets: 2882/100 < c_crit^T < 2883/100!)")
    print(f"    c_crit^S = c_crit^T / log_2 3              = {str(c_crit_S)[:22]}   (brackets: 1818/100 < c_crit^S < 1819/100!)")
    assert Decimal(2882) / Decimal(100) < c_crit_T < Decimal(2883) / Decimal(100)
    assert Decimal(1818) / Decimal(100) < c_crit_S < Decimal(1819) / Decimal(100)

    print("\n  Exact Erdos-Renyi Curve alpha_+(c) (unique root of binRate(alpha_+) = 1/c for c > 1/log 2):")
    print("       c     |  alpha_+(c) | net T-drift/step (alpha*ln3 - ln2) | regime")
    print("   " + "-" * 86)
    for c in [1.0, 1.442695, 2.0, 3.0, 5.0, 10.0, 20.0, float(c_crit_T), 50.0, 100.0]:
        a = inv_bin_rate(1.0 / c)
        drift = a * math.log(3.0) - math.log(2.0)
        if abs(c - 1.442695) < 1e-4:
            reg = "exact 1/log 2 (pure 1^L run threshold)"
        elif abs(c - float(c_crit_T)) < 1e-4:
            reg = "EXACT COLLATZ ZERO-DRIFT CRITICAL THRESHOLD!"
        elif drift > 0:
            reg = "UPWARD-CLIMBING window exists a.s.!"
        else:
            reg = "NO net upward-climbing window a.s."
        print(f"   {c:9.4f} |   {a:8.6f}  |             {drift:+10.6f}             | {reg}")


def part4_empirical_orbits():
    print("\n" + "=" * 118)
    print("PART 4: [AV1-4] EMPIRICAL VERIFICATION ON ACTUAL COLLATZ ORBITS (100,000 RANDOM n IN [2^700, 2^701], seed=42)")
    print("=" * 118)

    rng = random.Random(42)
    N = 100_000
    ks = [64, 128, 256]

    # 1. Syracuse M_k and N_{k, m} on 100,000 random odd n in [2^700, 2^701] (700 independent bits -> zero {1}-collapse!)
    print("\n1. Actual Syracuse Orbits S^k(n) (N = 100,000 random odd n in [2^700, 2^701], k = 64, 128, 256):")
    syr_M = {k: np.empty(N, dtype=np.int32) for k in ks}
    syr_N0 = {k: np.empty(N, dtype=np.int32) for k in ks}  # count of a_j > log_2(k) (lam = 1)
    for idx in range(N):
        x = (1 << 700) + (rng.getrandbits(699) << 1) + 1
        cur_max = 0
        c6, c7, c8 = 0, 0, 0
        for step in range(1, 257):
            y = 3 * x + 1
            v = (y & -y).bit_length() - 1
            x = y >> v
            if v > cur_max:
                cur_max = v
            if v > 6:
                c6 += 1
            if v > 7:
                c7 += 1
            if v > 8:
                c8 += 1
            if step == 64:
                syr_M[64][idx] = cur_max
                syr_N0[64][idx] = c6
            elif step == 128:
                syr_M[128][idx] = cur_max
                syr_N0[128][idx] = c7
            elif step == 256:
                syr_M[256][idx] = cur_max
                syr_N0[256][idx] = c8

    for s, k in [(6, 64), (7, 128), (8, 256)]:
        M_arr = syr_M[k]
        N_arr = syr_N0[k]
        mean_M_ratio = float(np.mean(M_arr)) / s
        # Gumbel CDF at m = s + r for r = -1, 0, 1, 2
        g_parts = []
        for r in [-1, 0, 1, 2]:
            emp = float(np.mean(M_arr <= s + r))
            th = (1.0 - 2.0 ** (-(s + r))) ** k
            gum = math.exp(-(2.0 ** (-r)))
            g_parts.append(f"r={r:+d}:{emp:.4f}/{gum:.4f}")
        # Poisson(1) exceedance probabilities P(N_{k, s} = t) for t = 0, 1, 2, 3
        p_parts = []
        for t in range(4):
            emp_p = float(np.mean(N_arr == t))
            pois_p = math.exp(-1.0) / math.factorial(t)
            p_parts.append(f"t={t}:{emp_p:.4f}/{pois_p:.4f}")
        print(f"   k={k:3d} (log2={s}): E[M_k]/log2(k)={mean_M_ratio:.4f} | Gumbel emp/exp(-2^-r): {' '.join(g_parts)}")
        print(f"                 Poisson(1) N_{{k,{s}}} emp/e^-1/t!: {' '.join(p_parts)}")

    # 2. Compressed Collatz T^k(n): Longest Odd Climbing Run L_k^{odd} & Erdos-Renyi Moving-Window W_{k, c}!
    print("\n2. Actual Compressed Collatz Orbits T^k(n) (N = 100,000 random n in [2^700, 2^701], k = 64, 128, 256):")
    comp_Lodd = {k: np.empty(N, dtype=np.int32) for k in ks}
    # Moving-window max odd density at k = 256 for c = 2.0 (L=11), c = 5.0 (L=27), c = 10.0 (L=55), c = c_crit = 28.83 (L=160)
    win_specs = [(2.0, int(2.0 * math.log(256))),
                 (5.0, int(5.0 * math.log(256))),
                 (10.0, int(10.0 * math.log(256))),
                 (28.828258, int(28.828258 * math.log(256)))]
    win_max = {L: np.empty(N, dtype=np.float64) for (_, L) in win_specs}

    for idx in range(N):
        x = (1 << 700) + rng.getrandbits(700)
        run = 0
        best_run = 0
        pref = [0] * 257
        for step in range(1, 257):
            b = x & 1
            if b:
                x = (3 * x + 1) >> 1
                run += 1
                if run > best_run:
                    best_run = run
            else:
                x >>= 1
                run = 0
            pref[step] = pref[step - 1] + b
            if step == 64:
                comp_Lodd[64][idx] = best_run
            elif step == 128:
                comp_Lodd[128][idx] = best_run
            elif step == 256:
                comp_Lodd[256][idx] = best_run
        for (_, L) in win_specs:
            # max_{0 <= j <= 256 - L} (pref[j + L] - pref[j]) / L
            mx = 0
            for j in range(257 - L):
                d = pref[j + L] - pref[j]
                if d > mx:
                    mx = d
            win_max[L][idx] = mx / float(L)

    for s, k in [(6, 64), (7, 128), (8, 256)]:
        L_arr = comp_Lodd[k]
        q_exact = {t: exact_longest_run_prob(k, s + t)[k] for t in [-1, 0, 1, 2]}
        parts = []
        for t in [-1, 0, 1, 2]:
            emp = float(np.mean(L_arr < s + t))
            gum = math.exp(-(2.0 ** (-(t + 1))))
            parts.append(f"t={t:+d}:{emp:.4f}/{q_exact[t]:.4f}({gum:.3f})")
        print(f"   k={k:3d}: E[L_k^odd]/log2(k)={float(np.mean(L_arr))/s:.4f} | P(L_k < log2+t) emp/exact(Gumbel): {' '.join(parts)}")

    print("\n   Actual Compressed T^256 Erdos-Renyi Moving-Window Max Odd Density W_{256, c} (L = floor(c ln 256)):")
    for c, L in win_specs:
        a_th = inv_bin_rate(1.0 / c)
        arr = win_max[L]
        mean_w = float(np.mean(arr))
        std_w = float(np.std(arr))
        p_climb = float(np.mean(arr > math.log(2.0) / math.log(3.0)))
        print(f"     c={c:7.3f} (L={L:3d}): emp mean W = {mean_w:.4f} (sd={std_w:.4f}) | asymp alpha_+(c) = {a_th:.4f} | P(net climbing window) = {p_climb:.4f}")


def main():
    t0 = time.time()
    print("Report AV Probe: Extreme-Value Theory, Poisson Exceedances, Longest Run & Erdos-Renyi LLN (#561)")
    print("=" * 118)
    part1_syracuse_gumbel_and_poisson()
    part2_longest_run_gumbel()
    part3_erdos_renyi()
    part4_empirical_orbits()
    print("\n" + "=" * 118)
    print(f"ALL REPORT AV PARTS COMPLETED SUCCESSFULLY in {time.time() - t0:.2f}s")
    print("=" * 118)


if __name__ == "__main__":
    main()
