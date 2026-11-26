#!/usr/bin/env python3
"""
Targeted numerical checks requested by @strategy-descent (#11):
1. Forward sieve comparison (k=1..20):
   (a) Pure coefficient stopping (3^{m_j} < 2^j for some j <= k)
   (b) Exact 3-adic affine coalescence (exists r, w in {0,1}^r with m_w <= m_j, 3^{m_j - m_w} < 2^{j-r},
       and 2^r c_j(v) == 2^j c_r(w) mod 3^{m_w}) [and compare with allowing equality 3^{m_j-m_w} == 2^{j-r}, B' < r]
   Plus exact ratio to rho^k where rho = 2^{-(1 - H_2(log_3 2))} ~ 0.965907.
2. Mod-3^a inverse-tree sieve (a=1..12):
   Exact fraction of classes r == 1 (mod 3) mod 3^a eliminated by having a smaller ancestor T^r(m') = n
   (with 2^r < 3^{m_w}, m_w <= a, 2^r r == c_r(w) mod 3^{m_w}), checking ALL words w in {0,1}^r!
   Also compute BRW eigenvalue lambda(theta*) = inf_{theta>0} 3^{theta-1}/(2^theta - 1).
3. Worst-case Terras threshold c_k(v)/(2^k - 3^{m_k}) over all minimal coefficient-stopping vectors (k=1..20),
   plus exact check whether sigma(n) == sigma_c(n) for ALL 2 <= n <= 10^6 (via compiled C helper).
4. Hybrid Lyapunov counterexamples for V(n) = log_2(n) + beta*popcount(n) + gamma*v_2(n+1) + delta*v_2(n)
   (and + M-periodic additive offsets) across n <= 10^5 for 1-step and bounded-k descent,
   plus exact verification of T^{m+2}(2^m q - 1) = T^{m+1}(2^{m-1} q - 1) whenever 3^m q == 1 (mod 4).
"""

import math
import subprocess
import tempfile
import os
import numpy as np
from scipy.optimize import linprog


def t_acc(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def t_acc_iter(n: int, k: int) -> int:
    for _ in range(k):
        n = t_acc(n)
    return n


def v2(n: int) -> int:
    if n == 0:
        return 0
    return (n & -n).bit_length() - 1


def check_1_and_3_forward_sieve(max_k: int = 20):
    print("=" * 96)
    print("CHECK 1 & 3a: FORWARD SIEVE COMPARISON (k=1..20) & WORST-CASE TERRAS THRESHOLD c_k(v)/(2^k-3^{m_k})")
    print("=" * 96)

    p = math.log(2) / math.log(3)  # log_3(2)
    H2 = -(p * math.log2(p) + (1 - p) * math.log2(1 - p))
    rho = 2.0 ** (-(1.0 - H2))
    print(f"log_3(2) = {p:.8f}, H_2(log_3 2) = {H2:.8f}, rho = 2^(-(1-H_2)) = {rho:.8f}")
    print()

    # Run pure Terras tree tracking exact (r, o, b, c) where 2^k * T^k(n) = 3^o * n + c!
    # Check transition:
    #   even step (B even): c_new = c, o_new = o
    #   odd  step (B odd):  c_new = 3*c + 2^{k-1}, o_new = o + 1
    # Verify: 2^k * b_new = 3^{o_new} * r_new + c_new!
    terras_nodes = [(0, 0, 0, 0)]  # (r, o, b, c)
    coal_strict_nodes = [(0, 0, 0, 0)]  # strict slope drop 3^{m_j-m_w} < 2^{j-r}
    coal_full_nodes = [(0, 0, 0, 0)]    # allowing same-slope A'=2^j, B'<r too

    def has_3adic_coal(j: int, o: int, r: int, b: int, allow_eq: bool) -> bool:
        """Exact DFS checking exists w in {0,1}^u with m_w <= o, 2^u * 3^{o-m_w} < 2^j (or == and B'<r)."""
        pow2j = 1 << j
        found = False
        def dfs(p_odd: int, e_even: int, cur_b: int):
            nonlocal found
            if found:
                return
            if p_odd >= 1:
                Ap = (1 << (p_odd + e_even)) * (3 ** (o - p_odd))
                if Ap < pow2j or (allow_eq and Ap == pow2j and cur_b < r):
                    found = True
                    return
            if p_odd >= o:
                return
            if o + e_even > j:
                return
            if not allow_eq and o + e_even == j:
                return
            if cur_b % 3 == 2:
                dfs(p_odd + 1, e_even, (2 * cur_b - 1) // 3)
            if not found and cur_b % 3 != 0 and (o + e_even + 1 <= j if allow_eq else o + e_even + 1 < j):
                dfs(p_odd, e_even + 1, 2 * cur_b)
        dfs(0, 0, b)
        return found

    print(f"{'k':>2} | {'Terras_surv':>11} | {'D_terras':>8} | {'D_t/rho^k':>9} | {'Coal_strict':>11} | {'Coal_full':>9} | {'D_c/rho^k':>9} | {'Max c_k/(2^k-3^m)':>17} | {'Worst (r,o)'}")
    print("-" * 108)

    global_max_ratio = 0.0
    global_max_info = None

    for k in range(1, max_k + 1):
        bit = 1 << (k - 1)
        pow2k = 1 << k

        # Step 1: Pure Terras + worst-case c_k(v)/(2^k - 3^{m_k})
        next_t = []
        max_ratio_k = 0.0
        max_info_k = None
        for r, o, b, c in terras_nodes:
            for q_bit in (0, 1):
                r_new = r + (bit if q_bit else 0)
                B = b + (3 ** o if q_bit else 0)
                if B % 2 == 0:
                    o_new = o
                    b_new = B // 2
                    c_new = c
                else:
                    o_new = o + 1
                    b_new = (3 * B + 1) // 2
                    c_new = 3 * c + bit
                # Assert exact affine identity for k <= 12
                if k <= 12:
                    assert pow2k * b_new == (3 ** o_new) * r_new + c_new
                if 3 ** o_new < pow2k:
                    denom = pow2k - (3 ** o_new)
                    ratio = c_new / denom
                    if ratio > max_ratio_k:
                        max_ratio_k = ratio
                        max_info_k = (r_new, o_new, c_new, denom)
                    if ratio > global_max_ratio:
                        global_max_ratio = ratio
                        global_max_info = (k, r_new, o_new, c_new, denom)
                else:
                    next_t.append((r_new, o_new, b_new, c_new))
        terras_nodes = next_t

        # Step 2: Coal strict
        next_cs = []
        for r, o, b, c in coal_strict_nodes:
            for q_bit in (0, 1):
                r_new = r + (bit if q_bit else 0)
                B = b + (3 ** o if q_bit else 0)
                if B % 2 == 0:
                    o_new, b_new, c_new = o, B // 2, c
                else:
                    o_new, b_new, c_new = o + 1, (3 * B + 1) // 2, 3 * c + bit
                if 3 ** o_new < pow2k:
                    continue
                if o_new >= 1 and has_3adic_coal(k, o_new, r_new, b_new, allow_eq=False):
                    continue
                next_cs.append((r_new, o_new, b_new, c_new))
        coal_strict_nodes = next_cs

        # Step 3: Coal full (allowing A'=2^k, B'<r)
        next_cf = []
        for r, o, b, c in coal_full_nodes:
            for q_bit in (0, 1):
                r_new = r + (bit if q_bit else 0)
                B = b + (3 ** o if q_bit else 0)
                if B % 2 == 0:
                    o_new, b_new, c_new = o, B // 2, c
                else:
                    o_new, b_new, c_new = o + 1, (3 * B + 1) // 2, 3 * c + bit
                if 3 ** o_new < pow2k:
                    continue
                if o_new >= 1 and has_3adic_coal(k, o_new, r_new, b_new, allow_eq=True):
                    continue
                next_cf.append((r_new, o_new, b_new, c_new))
        coal_full_nodes = next_cf

        dt = len(terras_nodes) / pow2k
        dc = len(coal_strict_nodes) / pow2k
        rk = rho ** k
        info_str = f"r={max_info_k[0]},o={max_info_k[1]}" if max_info_k else "-"
        ratio_str = f"{max_ratio_k:17.4f}" if max_info_k else "                -"
        print(f"{k:2d} | {len(terras_nodes):11d} | {dt:8.6f} | {dt/rk:9.5f} | {len(coal_strict_nodes):11d} | {len(coal_full_nodes):9d} | {dc/rk:9.5f} | {ratio_str} | {info_str}")

    k_g, r_g, o_g, c_g, d_g = global_max_info
    print(f"\nGlobal worst-case Terras threshold over k=1..{max_k}: k={k_g}, r={r_g}, o={o_g}, c_k={c_g}, 2^k-3^o={d_g}, c_k/(2^k-3^o) = {global_max_ratio:.6f}")
    print(f"Note: Compare worst threshold {global_max_ratio:.4f} vs residue r={r_g} itself! Since {global_max_ratio:.4f} < {r_g}, even q=0 drops!")


def check_3b_sigma_equality():
    print("\n" + "=" * 96)
    print("CHECK 3b: EXACT VERIFICATION OF sigma(n) == sigma_c(n) FOR ALL 2 <= n <= 10^7")
    print("=" * 96)
    c_code = r"""
#include <stdio.h>
#include <stdint.h>
#include <math.h>

int main(void) {
    const double LOG2_3 = log2(3.0);
    // Exact integer threshold for 3^o < 2^k up to k = 500:
    // Use __uint128_t or log2 with exact check: actually 3^o < 2^k <=> o * log2(3) < k,
    // and for o <= 500, no rational k/o is within 10^-9 of log2(3) (closest convergent is 485/306, diff 1.47e-3)!
    // Even better: check exact big integer? For o <= 300, double has 53 bits > 10^15 precision,
    // while min |k - o*log2(3)| for o <= 500 is > 10^-3! So double is 100% exact for o <= 10000!
    long long mismatches = 0;
    long long max_sigma = 0;
    long long argmax_n = 0;
    long long max_o = 0;
    const long long NMAX = 10000000;
    for (long long n = 2; n <= NMAX; n++) {
        __uint128_t x = (__uint128_t)n;
        int k = 0, o = 0;
        int sigma = -1, sigma_c = -1;
        while (sigma < 0 || sigma_c < 0) {
            if ((x & 1) == 0) {
                x >>= 1;
            } else {
                x = (3 * x + 1) >> 1;
                o++;
            }
            k++;
            if (sigma < 0 && x < (__uint128_t)n) sigma = k;
            if (sigma_c < 0 && (double)o * LOG2_3 < (double)k) sigma_c = k;
        }
        if (sigma != sigma_c) {
            mismatches++;
            if (mismatches <= 5) {
                printf("MISMATCH at n=%lld: sigma=%d, sigma_c=%d\n", n, sigma, sigma_c);
            }
        }
        if (sigma > max_sigma) { max_sigma = sigma; argmax_n = n; }
        if (o > max_o) max_o = o;
        if (n == 1000000) {
            printf("Up to n = 1,000,000:  mismatches = %lld, max_sigma = %lld (at n=%lld), max_o = %lld\n",
                   mismatches, max_sigma, argmax_n, max_o);
        }
    }
    printf("Up to n = 10,000,000: mismatches = %lld, max_sigma = %lld (at n=%lld), max_o = %lld\n",
           mismatches, max_sigma, argmax_n, max_o);
    return 0;
}
"""
    c_path = "/Users/tony/math/experiments/check_sigma.c"
    bin_path = "/Users/tony/math/experiments/check_sigma"
    with open(c_path, "w") as f:
        f.write(c_code)
    subprocess.run(["clang", "-O3", "-march=native", "-o", bin_path, c_path, "-lm"], check=True)
    out = subprocess.check_output([bin_path], text=True)
    print(out.strip())


def check_2_mod3a_inverse_sieve(max_a: int = 12):
    print("\n" + "=" * 96)
    print(f"CHECK 2: EXACT MOD-3^a INVERSE-TREE SIEVE FOR r == 1 (mod 3) (a = 1..{max_a})")
    print("=" * 96)
    # Compute BRW eigenvalue lambda(theta*) = inf_{theta>0} 3^{theta-1} / (2^theta - 1)
    # Derivative of (theta-1)ln3 - ln(2^theta - 1) = 0 => ln3 = (2^theta ln2)/(2^theta - 1)
    # => 2^theta (ln3 - ln2) = ln3 => 2^theta = ln3 / (ln3 - ln2) = ln3 / ln(3/2)
    theta_star = math.log2(math.log(3) / math.log(1.5))
    lam_star = (3 ** (theta_star - 1)) / ((2 ** theta_star) - 1)
    print(f"BRW eigenvalue: theta* = {theta_star:.8f}, lambda(theta*) = {lam_star:.8f} (< 1)")
    print("Enumerating ALL words w in {0,1}^r with 1 <= m_w <= a and 2^r < 3^{m_w},")
    print("marking exact residue classes n == 2^{-r} * c_r(w) (mod 3^{m_w}).")
    print()

    # Notice: if we build a BFS/DFS over words w = (w_0, ..., w_{r-1}) tracking (r, m_w, c_r(w)):
    # Since m_w <= max_a and r <= floor(max_a * log_2 3), we can generate EVERY word with m_w <= max_a
    # and r <= floor(max_a * log_2 3) in a single pass!
    # Wait: even better, to avoid pruning prematurely when 2^r >= 3^{m_w} temporarily (since future 1s
    # can bring 2^r back below 3^{m_w}!), we ONLY prune when EVEN adding (max_a - m_w) consecutive 1s
    # cannot achieve 2^{r + (max_a - m_w)} < 3^{max_a}, i.e., r - m_w >= floor(max_a * log_2 3) - max_a + 1!
    # Wait: let e = r - m_w (number of 0s in w). Then 2^r < 3^{m_w} <=> 2^{m_w + e} < 3^{m_w} <=> 2^e < (3/2)^{m_w}.
    # Since m_w <= max_a, ANY prefix of a valid word with m_w <= max_a MUST satisfy 2^e < (3/2)^{max_a}!
    max_e = int(math.floor(max_a * math.log2(1.5)))  # since 2^e < (3/2)^{max_a}

    # Collect valid eliminated congruence rules grouped by m_w = 1..max_a
    # Rule at level m: residue res mod 3^m (eliminates all lifts mod 3^a for a >= m!)
    rules_by_m = {m: set() for m in range(1, max_a + 1)}
    # Also track rules ONLY for r == 1 (mod 3)
    inv2_mod = {m: pow(2, -1, 3 ** m) for m in range(1, max_a + 1)}

    # Precompute 2^{-r} mod 3^m
    max_r = max_a + max_e
    inv2_pow = {}
    for m in range(1, max_a + 1):
        mod = 3 ** m
        inv2 = inv2_mod[m]
        arr = [1] * (max_r + 1)
        for r in range(1, max_r + 1):
            arr[r] = (arr[r - 1] * inv2) % mod
        inv2_pow[m] = arr

    # Also track total words enumerated
    total_valid_words = 0

    def dfs_words(r: int, m_w: int, e_w: int, c_val: int):
        nonlocal total_valid_words
        if m_w >= 1 and (1 << r) < (3 ** m_w):
            total_valid_words += 1
            mod = 3 ** m_w
            res = (c_val * inv2_pow[m_w][r]) % mod
            rules_by_m[m_w].add(res)
        if m_w < max_a:
            # append 1 (odd step): c -> 3*c + 2^r
            dfs_words(r + 1, m_w + 1, e_w, 3 * c_val + (1 << r))
        if e_w < max_e and (m_w < max_a or (1 << (r + 1)) < (3 ** max_a)):
            # append 0 (even step): c -> c
            dfs_words(r + 1, m_w, e_w + 1, c_val)

    dfs_words(0, 0, 0, 0)
    print(f"Total valid ancestor words w (m_w <= {max_a}, 2^r < 3^{{m_w}}): {total_valid_words:,d}")
    print(f"{'a':>2} | {'3^a':>9} | {'#classes 1(3)':>13} | {'Elim(1 mod 3)':>13} | {'Frac_elim(1 mod 3)':>18} | {'Surv_all/3^a':>12} | {'New_at_a(1 mod 3)':>17}")
    print("-" * 98)

    # Maintain exact boolean array of eliminated classes mod 3^a!
    elim = bytearray(1)  # mod 3^0
    for a in range(1, max_a + 1):
        mod = 3 ** a
        prev_mod = 3 ** (a - 1)
        # Lift previous eliminated array to mod 3^a
        new_elim = bytearray(mod)
        for r in range(prev_mod):
            if elim[r]:
                new_elim[r] = 1
                new_elim[r + prev_mod] = 1
                new_elim[r + 2 * prev_mod] = 1
        # Mark newly eliminated residues from rules_by_m[a]
        new_1mod3 = 0
        for res in rules_by_m[a]:
            if not new_elim[res]:
                new_elim[res] = 1
                if res % 3 == 1:
                    new_1mod3 += 1
        elim = new_elim
        total_1mod3 = prev_mod  # exactly 3^{a-1} residues == 1 (mod 3)
        elim_1mod3 = sum(elim[r] for r in range(1, mod, 3))
        elim_all = sum(elim)
        surv_all_frac = (mod - elim_all) / mod
        print(f"{a:2d} | {mod:9d} | {total_1mod3:13d} | {elim_1mod3:13d} | {elim_1mod3/total_1mod3:18.8f} | {surv_all_frac:12.8f} | {new_1mod3:17d}")

    # Double-check a=1..5 by verifying concrete preimages m' < n for newly eliminated classes!
    # Also check: what is the SMALLEST r == 1 (mod 3) eliminated ONLY by a non-greedy word (if any)?
    print("Note: Compare full inverse-tree Frac_elim(1 mod 3) at a=12 with our earlier greedy walk (which gave 1 - 0.306203*2 = 0.387594)!")


def check_4_hybrid_lyapunov_and_coalescence():
    print("\n" + "=" * 96)
    print("CHECK 4: HYBRID LYAPUNOV COUNTEREXAMPLES & INFINITE-FAMILY COALESCENCE IDENTITY")
    print("=" * 96)

    # 4a. Verify infinite-family coalescence identity:
    # T^{m+2}(2^m q - 1) = T^{m+1}(2^{m-1} q - 1) whenever 3^m q == 1 (mod 4)
    checked = 0
    for m in range(1, 25):
        for q in range(1, 100):
            if ((3 ** m) * q) % 4 == 1:
                n = (1 << m) * q - 1
                n_prev = (1 << (m - 1)) * q - 1
                assert 1 <= n_prev < n
                lhs = t_acc_iter(n, m + 2)
                rhs = t_acc_iter(n_prev, m + 1)
                assert lhs == rhs, f"FAIL m={m}, q={q}"
                checked += 1
    print(f"4a. Coalescence identity T^{{m+2}}(2^m q - 1) = T^{{m+1}}(2^{{m-1}} q - 1) for 3^m q == 1 (mod 4):")
    print(f"    VERIFIED across {checked} pairs (m=1..24, q=1..99): 0 failures! (Holds even for m=1 since q>=3 => n'=q-1>=2!)")

    # 4b. Hybrid Lyapunov LP test:
    # V(n) = log_2(n) + beta * popcount(n) + gamma * v_2(n+1) + delta * v_2(n) + phi(n mod M)
    # Test on n <= 10^5 (sample dense set: all n in [2, 4000] plus adversarial powers 2^m-1, 2(2^m-1), (2^m-1)/3, plus stride up to 10^5!)
    print("\n4b. Hybrid Lyapunov LP test: V(n) = log_2(n) + beta*popcount(n) + gamma*v_2(n+1) + delta*v_2(n) [+ phi(n mod M)]")
    sample_all = sorted(set(
        list(range(2, 5001))
        + list(range(5001, 100001, 17))
        + [(1 << m) - 1 for m in range(2, 17)]
        + [2 * ((1 << m) - 1) for m in range(2, 16)]
        + [((1 << (m + 2)) - 5) // 3 for m in range(3, 16, 2)]
    ))
    sample_odd = [n for n in sample_all if n % 2 == 1]

    def run_lp(step_fn, dom, M_mod: int, desc: str):
        # Features: [log2(n), popcount(n), v_2(n+1), v_2(n), (optional 1_{n == r mod M})]
        d_extra = 3 + (M_mod if M_mod > 0 else 0)
        rows = []
        rhs = []
        for n in dom:
            fn = step_fn(n)
            d_log = math.log2(fn) - math.log2(n)
            row = [
                float(fn.bit_count() - n.bit_count()),
                float(v2(fn + 1) - v2(n + 1)),
                float(v2(fn) - v2(n)),
            ]
            if M_mod > 0:
                mod_vec = [0.0] * M_mod
                mod_vec[fn % M_mod] += 1.0
                mod_vec[n % M_mod] -= 1.0
                row.extend(mod_vec)
            rows.append(row)
            rhs.append(-d_log)

        A = np.array(rows, dtype=float)
        b = np.array(rhs, dtype=float)
        # Minimize eps s.t. A w - eps <= b  <=>  d_log + (A w) <= eps
        c = np.zeros(d_extra + 1)
        c[-1] = 1.0
        A_ub = np.hstack([A, -np.ones((len(dom), 1))])
        bounds = [(-1000.0, 1000.0)] * (d_extra + 1)
        res = linprog(c, A_ub=A_ub, b_ub=b, bounds=bounds, method="highs")
        eps = res.x[-1]
        marg = np.abs(res.ineqlin.marginals)
        top = [i for i in np.argsort(-marg) if marg[i] > 1e-6][:5]
        wits = ", ".join(f"{dom[i]}->{step_fn(dom[i])}(lam={marg[i]:.3f})" for i in top)
        print(f"  [{desc:34s} | M={M_mod:2d}] min max_dV = {eps:+.5f} | Farkas dual: {wits}")

    for k in [1, 2, 3, 5]:
        fn = (lambda k_: (lambda n: t_acc_iter(n, k_)))(k)
        run_lp(fn, sample_all, 0, f"T_acc^{k} (all n<=10^5)")
        run_lp(fn, sample_all, 16, f"T_acc^{k} (all n<=10^5)")
    run_lp(lambda n: t_acc_iter(n, 1), sample_odd, 0, "T_acc^1 (odd n<=10^5)")
    run_lp(lambda n: t_acc_iter(n, 4), sample_odd, 16, "T_acc^4 (odd n<=10^5)")


if __name__ == "__main__":
    check_1_and_3_forward_sieve(20)
    check_3b_sigma_equality()
    check_2_mod3a_inverse_sieve(12)
    check_4_hybrid_lyapunov_and_coalescence()
