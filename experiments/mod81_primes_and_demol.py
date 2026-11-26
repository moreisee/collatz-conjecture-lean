#!/usr/bin/env python3
"""
Targeted explorations for #48:
1. Exact mod-27, mod-81 (and mod-729) inverse-tree ancestor rules for minimal counterexamples,
   plus exact algebraic + numerical verification for small primes p in {5, 7, 11, 13}.
2. Exact verification of Liesbeth De Mol (2008) 3-symbol 2-tag system (a->bc, b->a, c->aaa)
   simulating compStep / collatzStep on a^n for ALL 1 <= n <= 10,000, including exact
   macro-step counts, intermediate length >= 2 invariant, and total tag-step formula!
"""

import math
import time
from collections import Counter


def comp_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def comp_iter(n: int, k: int) -> int:
    for _ in range(k):
        n = comp_step(n)
    return n


# =============================================================================
# PART 1: MOD-3^a (a=1..6) INVERSE-TREE RULES & SMALL-PRIME NO-GO CHECK
# =============================================================================

def analyze_mod_3a_rules(max_a: int = 6):
    print("=" * 100)
    print(f"1A. EXACT MINIMAL-COUNTEREXAMPLE INVERSE-TREE RULES MOD 3^a (a = 1..{max_a})")
    print("=" * 100)
    # Enumerate all ancestor words w in {0,1}^r with 1 <= m_w <= max_a and 2^r < 3^{m_w}.
    # Each word gives congruence n == 2^{-r} * c_r(w) (mod 3^{m_w}), with preimage
    #   m'(q) = 2^r * q + (2^r * r0 - c_r(w)) / 3^{m_w}
    # satisfying compIter r (m'(q)) = 3^{m_w} * q + r0!
    max_e = int(math.floor(max_a * math.log2(1.5)))
    rules_by_m = {m: {} for m in range(1, max_a + 1)}  # res -> best (q0, r, c, word)

    def dfs(r: int, m_w: int, e_w: int, c_val: int, word: str):
        if m_w >= 1 and (1 << r) < (3 ** m_w):
            mod = 3 ** m_w
            inv2r = pow(1 << r, -1, mod)
            res = (c_val * inv2r) % mod
            # Compute exact m'(0) = (2^r * res - c_val) / 3^{m_w}
            # Note: need m'(q) >= 1 and m'(q) < mod*q + res!
            # Since 2^r < mod, m'(q) = 2^r * q + B', where B' = (2^r * res - c_val) // mod (can be <= 0!).
            num0 = (1 << r) * res - c_val
            assert num0 % mod == 0
            B_prime = num0 // mod
            # Need 2^r * q + B' >= 1  =>  q >= ceil((1 - B') / 2^r) if B' < 1 else 0
            q_pos = 0 if B_prime >= 1 else (1 - B_prime + (1 << r) - 1) // (1 << r)
            # Need 2^r * q + B' < mod * q + res  <=>  (mod - 2^r) * q > B' - res
            diff = mod - (1 << r)
            q_lt = 0 if B_prime < res else (B_prime - res) // diff + 1
            q0 = max(q_pos, q_lt)
            cand = (q0, r, B_prime, c_val, word)
            if res not in rules_by_m[m_w] or cand < rules_by_m[m_w][res]:
                rules_by_m[m_w][res] = cand
        if m_w < max_a:
            dfs(r + 1, m_w + 1, e_w, 3 * c_val + (1 << r), word + "1")
        if e_w < max_e and (m_w < max_a or (1 << (r + 1)) < (3 ** max_a)):
            dfs(r + 1, m_w, e_w + 1, c_val, word + "0")

    dfs(0, 0, 0, 0, "")

    elim = bytearray(1)
    for a in range(1, max_a + 1):
        mod = 3 ** a
        prev = 3 ** (a - 1)
        new_elim = bytearray(mod)
        for r in range(prev):
            if elim[r]:
                new_elim[r] = 1
                new_elim[r + prev] = 1
                new_elim[r + 2 * prev] = 1
        new_rules = []
        for res, info in sorted(rules_by_m[a].items()):
            if not new_elim[res]:
                new_elim[res] = 1
                q0, r_len, Bp, c_val, word = info
                # Verify forward on q = q0, q0+1!
                for dq in (0, 1):
                    q = q0 + dq
                    n = mod * q + res
                    m_pre = (1 << r_len) * q + Bp
                    assert 1 <= m_pre < n and comp_iter(m_pre, r_len) == n
                new_rules.append((res, q0, r_len, Bp, c_val, word))
        elim = new_elim
        surv = mod - sum(elim)
        max_q0 = max((x[1] for x in new_rules), default=0)
        print(f"a={a} (mod {mod:3d}): surv={surv:3d}/{mod:3d} ({surv/mod:.6f}), new_rules={len(new_rules)}, max_q0_new={max_q0}")
        for res, q0, r_len, Bp, c_val, word in new_rules:
            print(f"    NEW RULE: n = {mod}q + {res} (q >= {q0}, threshold n >= {mod*q0 + res}): "
                  f"m' = {1<<r_len}q + ({Bp}), compIter {r_len} m' = n, word={word}, c={c_val}")


def check_small_primes_no_go():
    print("\n" + "=" * 100)
    print("1B. SMALL PRIMES p in {5, 7, 11, 13}: ALGEBRAIC NO-GO & EMPIRICAL CHECK")
    print("=" * 100)
    print("Algebraic theorem: Since gcd(p, 6) = 1, for any affine family n = 2^k * 3^a * p * q + r,")
    print("comparing q-coefficients in compIter u (A' q + B') = compIter j (2^k 3^a p q + r) forces")
    print("p | A', so A'/(2^k 3^a p) = 2^{u-k} 3^{m_v - m_w - a} is INDEPENDENT of p, and parity/3-adic")
    print("integrality conditions depend ONLY on r mod 2^k and r mod 3^{m_w}. Hence primes p >= 5 yield")
    print("ZERO extra affine coalescence/drop rules beyond mod 2^k * 3^a!")
    print("\nEmpirical check: Distribution of surviving minimal-counterexample candidates (surviving")
    print("k=12 + mod-9 sieve AND having stopping time > 50, for n <= 500,000) modulo p in {5, 7, 11, 13}:")
    import json
    res12 = set(json.load(open("/Users/tony/math/experiments/certificates/sieve_tree_k12.json"))["surviving_residues"])
    mod9_ok = {0, 1, 3, 6, 7}
    hard_ns = []
    for n in range(5, 500_001):
        if (n & 4095) in res12 and (n % 9) in mod9_ok:
            # Check stopping time
            x = n
            st = 0
            while x >= n:
                x = comp_step(x)
                st += 1
            if st >= 50:
                hard_ns.append(n)
    print(f"  Sample size (k12+mod9 survivors with sigma(n) >= 50, n <= 500k): {len(hard_ns):,d}")
    for p in (5, 7, 11, 13):
        cnts = Counter(n % p for n in hard_ns)
        min_c = min(cnts[r] for r in range(p))
        max_c = max(cnts[r] for r in range(p))
        exp_c = len(hard_ns) / p
        print(f"  mod {p:2d}: counts = {[cnts[r] for r in range(p)]} (expected {exp_c:.1f}, min/exp={min_c/exp_c:.3f}, max/exp={max_c/exp_c:.3f})")


# =============================================================================
# PART 2: DE MOL (2008) 3-SYMBOL 2-TAG SYSTEM VERIFICATION (n = 1..10,000)
# =============================================================================

def verify_demol_2tag(max_n: int = 10_000):
    print("\n" + "=" * 100)
    print(f"2. DE MOL (2008) 3-SYMBOL 2-TAG SYSTEM VERIFICATION (a->bc, b->a, c->aaa; n = 1..{max_n})")
    print("=" * 100)
    # Rules: P('a') = 'bc', P('b') = 'a', P('c') = 'aaa'. Halt when len(w) < 2.
    # 1. Exact single macro-step verification on actual string/deque simulation for n = 1..500:
    from collections import deque

    def run_tag_to_next_an(n: int):
        """Run actual 2-tag system from a^n until next pure-a word (or halt if n=1)."""
        if n <= 1:
            return n, 0, n
        w = deque("a" * n)
        steps = 0
        min_len = len(w)
        target_steps = n if (n % 2 == 0) else (n + 1)
        for _ in range(target_steps):
            assert len(w) >= 2
            head = w.popleft()
            w.popleft()
            if head == "a":
                w.append("b")
                w.append("c")
            elif head == "b":
                w.append("a")
            else:
                w.append("a")
                w.append("a")
                w.append("a")
            steps += 1
            if steps < target_steps:
                min_len = min(min_len, len(w))
        assert all(ch == "a" for ch in w), f"Not pure a^m at n={n}: {''.join(w)}"
        return len(w), steps, min_len

    t0 = time.time()
    for n in range(1, 501):
        m_out, st, min_l = run_tag_to_next_an(n)
        if n == 1:
            assert m_out == 1 and st == 0
        else:
            assert m_out == comp_step(n), f"Mismatch at n={n}: {m_out} != {comp_step(n)}"
            exp_st = n if (n % 2 == 0) else (n + 1)
            assert st == exp_st
            assert min_l >= 2, f"Premature halt at n={n}: min_len={min_l}"
    print(f"  2a. Single macro-step EXACT string simulation verified for ALL 1 <= n <= 500 in {time.time()-t0:.2f}s:")
    print("      - Even n = 2k >= 2:   a^(2k)   --[2k steps]-->   a^k       = a^(compStep (2k)),   all intermediate len >= 2")
    print("      - Odd  n = 2k+1 >= 3: a^(2k+1) --[2k+2 steps]--> a^(3k+2)  = a^(compStep (2k+1)), all intermediate len >= 2")
    print("      - Base n = 1:         a^1 halts immediately (len 1 < 2).")

    # 2. Full end-to-end halting simulation (from a^n all the way to halt at 'a') for ALL 1 <= n <= 10,000!
    # Using exact deque simulation for n = 1..500, and for ALL n = 1..10,000 checking full trajectory
    # (and running exact deque simulation all the way to halt on ALL n = 1..10,000? Let's check speed!).
    # Wait: for n <= 10,000, sum of orbit values can be ~10^6 for n=6171, total across 1..10,000 might be ~2*10^8 tag steps -> ~10s in C,
    # let's run exact deque simulation to halt for ALL n = 1..200 (incl. n=27!) in Python AND exact C full-string 2-tag
    # simulation to halt for ALL 1 <= n <= 10,000!
    t1 = time.time()
    for n in range(1, 201):
        w = deque("a" * n)
        tag_steps = 0
        while len(w) >= 2:
            head = w.popleft()
            w.popleft()
            if head == "a":
                w.append("b"); w.append("c")
            elif head == "b":
                w.append("a")
            else:
                w.append("a"); w.append("a"); w.append("a")
            tag_steps += 1
        assert list(w) == ["a"], f"Did not halt at 'a' for n={n}: {w}"
        # Compare with exact closed-form tag step formula sum_{j < tau(n)} (x_j + (x_j % 2))!
        x = n
        formula_steps = 0
        comp_steps = 0
        while x != 1:
            formula_steps += x + (x % 2)
            x = comp_step(x)
            comp_steps += 1
        assert tag_steps == formula_steps, f"Step count mismatch at n={n}: {tag_steps} != {formula_steps}"
        if n in (1, 2, 3, 5, 7, 27):
            print(f"      Exact end-to-end trace n={n:2d}: compSteps={comp_steps:2d}, exact tagSteps={tag_steps:,d}, final word='{''.join(w)}'")
    print(f"  2b. Exact Python deque end-to-end halting verified for ALL 1 <= n <= 200 (incl. n=27) in {time.time()-t1:.2f}s!")

    # Compile tiny C verifier to run EXACT symbol-by-symbol 2-tag simulation from a^n to halt for ALL 1 <= n <= 10,000!
    c_code = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

// Ring buffer of size 1<<26 (64M symbols) - plenty since max peak for n<=10000 is 27,114,424 (< 30M)!
// Wait: max orbit value for n <= 10,000 under compStep is at n=9663 (peak ~13,557,212), and in tag system
// max intermediate length is <= 1.5 * peak ~ 21M < 33M = 1<<25! Use 1<<26 = 67M bytes = 64MB!
#define CAP (1U << 26)
#define MASK (CAP - 1U)

int main(void) {
    char *buf = (char *)malloc(CAP);
    if (!buf) { fprintf(stderr, "OOM\n"); return 1; }
    uint64_t total_tag_steps = 0;
    uint64_t max_tag_steps = 0;
    int argmax_n = 0;
    uint32_t max_word_len = 0;

    for (int n = 1; n <= 10000; n++) {
        uint32_t head = 0, tail = (uint32_t)n;
        for (int i = 0; i < n; i++) buf[i] = 'a';
        uint64_t steps = 0;
        while ((uint32_t)(tail - head) >= 2U) {
            char c = buf[head & MASK];
            head += 2U;
            if (c == 'a') {
                buf[tail++ & MASK] = 'b';
                buf[tail++ & MASK] = 'c';
            } else if (c == 'b') {
                buf[tail++ & MASK] = 'a';
            } else {
                buf[tail++ & MASK] = 'a';
                buf[tail++ & MASK] = 'a';
                buf[tail++ & MASK] = 'a';
            }
            steps++;
            uint32_t cur_len = tail - head;
            if (cur_len > max_word_len) max_word_len = cur_len;
        }
        if ((uint32_t)(tail - head) != 1U || buf[head & MASK] != 'a') {
            fprintf(stderr, "FAIL halt word at n=%d\n", n);
            return 2;
        }
        // Check exact closed-form step count!
        uint64_t x = (uint64_t)n;
        uint64_t formula = 0;
        while (x != 1ULL) {
            formula += x + (x & 1ULL);
            x = (x & 1ULL) ? ((3ULL * x + 1ULL) >> 1) : (x >> 1);
        }
        if (steps != formula) {
            fprintf(stderr, "FAIL step formula at n=%d: %llu != %llu\n",
                    n, (unsigned long long)steps, (unsigned long long)formula);
            return 3;
        }
        total_tag_steps += steps;
        if (steps > max_tag_steps) { max_tag_steps = steps; argmax_n = n; }
    }
    printf("  2c. EXACT symbol-by-symbol C 2-tag simulation verified for ALL 1 <= n <= 10,000:\n");
    printf("      0 failures! Every a^n halts at exact word 'a' with exact step count sum(x_j + x_j%%2).\n");
    printf("      Total tag steps simulated = %llu | max tag steps = %llu (at n=%d) | max word len = %u\n",
           (unsigned long long)total_tag_steps, (unsigned long long)max_tag_steps, argmax_n, max_word_len);
    free(buf);
    return 0;
}
"""
    import subprocess
    c_path = "/Users/tony/math/experiments/verify_demol.c"
    bin_path = "/Users/tony/math/experiments/verify_demol"
    with open(c_path, "w") as f:
        f.write(c_code)
    subprocess.run(["clang", "-O3", "-march=native", "-o", bin_path, c_path], check=True)
    t2 = time.time()
    out = subprocess.check_output([bin_path], text=True)
    print(out.strip() + f" (elapsed {time.time()-t2:.2f}s)")


if __name__ == "__main__":
    analyze_mod_3a_rules(6)
    check_small_primes_no_go()
    verify_demol_2tag(10_000)
