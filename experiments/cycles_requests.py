#!/usr/bin/env python3
"""
Targeted numerical checks requested by @strategy-cycles (#10):
1. Primitive (aperiodic) necklaces mod prime factors p | (2^S - 3^k) for k = 5..14, S = ceil(k log_2 3).
2. Exact integer thresholds for Farey-sandwich elimination at (p, q) in {(8,5), (65,41), (485,306)}:
   (a) smallest integer N with (3N+1)^q < 2^p N^q
   (b) sharpest N using distinct coprime-to-6 product bound prod_{j=0}^{q-1} (3 m_j + 1) < 2^p prod m_j.
3. Steiner 1-cycle check: exact integer verification for all 2 <= m <= 50000 that no l >= 1
   satisfies 2^l (2^m - 1) < 3^m < 2^{m+l}.
"""

import itertools
import math
import time


def factor_int(n: int):
    if n <= 1:
        return []
    factors = {}
    d = 2
    while d * d <= n and d <= 200000:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2

    def is_probable_prime(m: int) -> bool:
        if m < 2:
            return False
        for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if m == p:
                return True
            if m % p == 0:
                return False
        d_m = m - 1
        s = 0
        while d_m % 2 == 0:
            d_m //= 2
            s += 1
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            x = pow(a, d_m, m)
            if x == 1 or x == m - 1:
                continue
            for _ in range(s - 1):
                x = pow(x, 2, m)
                if x == m - 1:
                    break
            else:
                return False
        return True

    def pollard_rho(m: int) -> int:
        if m % 2 == 0:
            return 2
        for c in range(1, 30):
            x, y, g = 2, 2, 1
            while g == 1:
                x = (x * x + c) % m
                y = (y * y + c) % m
                y = (y * y + c) % m
                g = math.gcd(abs(x - y), m)
            if g != m:
                return g
        return m

    stack = [n] if n > 1 else []
    while stack:
        cur = stack.pop()
        if cur == 1:
            continue
        if is_probable_prime(cur):
            factors[cur] = factors.get(cur, 0) + 1
        else:
            g = pollard_rho(cur)
            if g == cur:
                factors[cur] = factors.get(cur, 0) + 1
            else:
                stack.append(g)
                stack.append(cur // g)
    return sorted(factors.items())


def check_1_primitive_necklaces():
    print("=" * 92)
    print("CHECK 1: PRIMITIVE NECKLACES MOD PRIME FACTORS p | (2^S - 3^k), k = 5..14, S = ceil(k log2 3)")
    print("=" * 92)
    print("Note: Divisibility p | W(A) is invariant under cyclic rotation of the gap tuple (a_0,...,a_{k-1}),")
    print("because rotating shifts W(A') == 3 * 2^{-a_0} * W(A) (mod 2^S - 3^k) and gcd(p, 6) = 1.")
    print()

    for k in range(5, 15):
        # Exact S = ceil(k * log_2 3)
        p3k = 3 ** k
        S = p3k.bit_length()
        assert (1 << (S - 1)) < p3k < (1 << S)
        D = (1 << S) - p3k
        facs = factor_int(D)
        primes = [p for p, _ in facs]

        # Generate all primitive necklaces of k positive integers summing to S
        # Equivalent to Lyndon words over gaps (or canonical minimal rotation among k rotations).
        # Using compositions of S into k parts -> canonical rotation check is super fast if we
        # test combinations of 0 < A_1 < ... < A_{k-1} < S and keep only canonical (strictly smallest
        # rotation among all k rotations, which AUTOMATICALLY enforces primitivity!).
        # Wait: a tuple g = (a_0, ..., a_{k-1}) is the unique lexicographically smallest rotation
        # of a PRIMITIVE necklace iff g < rot_i(g) STRICTLY for all i = 1..k-1!
        # Let's check speed for k=14, S=23: C(22, 13) = 497,420 -> ~0.4s in Python!
        pow3_rev = [3 ** (k - 1 - j) for j in range(k)]
        pow2 = [1 << j for j in range(S)]

        # Precompute pow3_rev and pow2 mod each prime for speed, PLUS exact D
        prim_necklaces = 0
        div_D_hits = 0
        prime_hits = {p: 0 for p in primes}
        # Also verify Necklace invariance and count formula
        g = math.gcd(k, S)
        # Expected count via Mobius inversion: (1/k) * sum_{d|g} mu(d) * C(S/d - 1, k/d - 1)
        def mu(n):
            fs = factor_int(n)
            for _, e in fs:
                if e > 1:
                    return 0
            return -1 if len(fs) % 2 == 1 else 1
        expected_prim = sum(mu(d) * math.comb(S // d - 1, k // d - 1) for d in range(1, g + 1) if g % d == 0) // k

        for rest in itertools.combinations(range(1, S), k - 1):
            # Gap tuple: g_0 = rest[0], g_j = rest[j] - rest[j-1], g_{k-1} = S - rest[-1]
            # Fast filter: g_0 must be <= all other gaps (and strictly smallest rotation)
            g0 = rest[0]
            gaps = [g0]
            ok = True
            prev = g0
            for x in rest[1:]:
                diff = x - prev
                if diff < g0:
                    ok = False
                    break
                gaps.append(diff)
                prev = x
            if not ok:
                continue
            last_gap = S - prev
            if last_gap < g0:
                continue
            gaps.append(last_gap)

            # Check strict minimality among all rotations starting with g0
            is_lyndon = True
            for i in range(1, k):
                if gaps[i] == g0:
                    # Compare rotation i with gaps
                    rot_cmp = 0
                    for t in range(1, k):
                        a_val = gaps[(i + t) % k]
                        b_val = gaps[t]
                        if a_val != b_val:
                            rot_cmp = -1 if a_val < b_val else 1
                            break
                    if rot_cmp <= 0:  # <= 0 means rotation is smaller OR equal (periodic!)
                        is_lyndon = False
                        break
            if not is_lyndon:
                continue

            prim_necklaces += 1
            W = pow3_rev[0]
            for j in range(1, k):
                W += pow3_rev[j] * pow2[rest[j - 1]]
            if W % D == 0:
                div_D_hits += 1
            for p in primes:
                if W % p == 0:
                    prime_hits[p] += 1

        assert prim_necklaces == expected_prim, f"Mismatch k={k}: {prim_necklaces} != {expected_prim}"
        fac_str = " * ".join(f"{p}^{e}" if e > 1 else str(p) for p, e in facs)
        print(f"k={k:2d}, S={S:2d}: D = {D:,d} = {fac_str} | prim_necklaces = {prim_necklaces:,d} | D|W hits = {div_D_hits}")
        for p in primes:
            cnt = prime_hits[p]
            rate = cnt / prim_necklaces
            exp_cnt = prim_necklaces / p
            ratio = (cnt / exp_cnt) if exp_cnt > 0 else 0.0
            print(f"    p = {p:10,d}: hits = {cnt:6,d} / {prim_necklaces:,d}  (obs={rate:.6f}, 1/p={1/p:.6f}, obs/exp={ratio:.3f}, E[hits]={exp_cnt:.2f})")


def check_2_farey_thresholds():
    print("\n" + "=" * 92)
    print("CHECK 2: EXACT INTEGER THRESHOLDS FOR FAREY-SANDWICH ELIMINATION")
    print("=" * 92)

    def coprime6_seq(start_n: int, count: int):
        """Return the `count` smallest integers >= start_n coprime to 6 (i.e. == 1 or 5 mod 6)."""
        res = []
        x = start_n
        while len(res) < count:
            if x % 6 in (1, 5):
                res.append(x)
            x += 1
        return res

    def check_uniform(N: int, p: int, q: int) -> bool:
        return (3 * N + 1) ** q < (1 << p) * (N ** q)

    def check_coprime6(N: int, p: int, q: int) -> bool:
        ms = coprime6_seq(N, q)
        lhs = 1
        rhs = 1 << p
        for m in ms:
            lhs *= (3 * m + 1)
            rhs *= m
        return lhs < rhs

    for p, q in [(8, 5), (65, 41), (485, 306)]:
        # (a) Exact smallest integer N with (3N+1)^q < 2^p N^q
        # Binary search
        lo, hi = 1, 10
        while not check_uniform(hi, p, q):
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if check_uniform(mid, p, q):
                hi = mid
            else:
                lo = mid + 1
        N_unif = lo
        assert check_uniform(N_unif, p, q) and not check_uniform(N_unif - 1, p, q)

        # (b) Exact smallest integer N with distinct coprime-to-6 product bound
        lo, hi = 1, N_unif
        while lo < hi:
            mid = (lo + hi) // 2
            if check_coprime6(mid, p, q):
                hi = mid
            else:
                lo = mid + 1
        N_c6 = lo
        assert check_coprime6(N_c6, p, q) and (N_c6 == 1 or not check_coprime6(N_c6 - 1, p, q))
        # Also report smallest coprime-to-6 N_c6_valid >= N_c6 (since min element n_0 is coprime to 6!)
        N_c6_elem = N_c6
        while N_c6_elem % 6 not in (1, 5):
            N_c6_elem += 1
        # Wait: if N_c6 is NOT coprime to 6, then coprime6_seq(N_c6, q) == coprime6_seq(N_c6_elem, q),
        # so the threshold N_c6 is actually the largest non-coprime-to-6 + 1, wait: check N_c6 - 1!
        # If N_c6 - 1 failed, then N_c6 - 1 MUST be coprime to 6 (otherwise seq(N_c6 - 1) == seq(N_c6))!
        # Let's verify!
        ms_pass = coprime6_seq(N_c6, q)
        ms_fail = coprime6_seq(N_c6 - 1, q) if N_c6 > 1 else []
        print(f"(p={p:3d}, q={q:3d}):")
        print(f"  (a) Uniform bound (3N+1)^q < 2^p N^q:  exact smallest N = {N_unif}  (smallest coprime-to-6 >= N: {coprime6_seq(N_unif, 1)[0]})")
        print(f"  (b) Distinct coprime-to-6 bound:       exact smallest N = {N_c6}  (N-1 = {N_c6-1} fails; first m_0 = {ms_pass[0]}, last m_{{q-1}} = {ms_pass[-1]})")
        print(f"      (Note: checking all n < {N_c6} suffices -> eliminates any cycle with S/k >= {p}/{q} and min element n_0 >= {N_c6}!)")


def check_3_steiner(max_m: int = 50000):
    print("\n" + "=" * 92)
    print(f"CHECK 3: EXACT INTEGER STEINER 1-CYCLE CHECK FOR 2 <= m <= {max_m}")
    print("=" * 92)
    print("Checking whether ANY 2 <= m <= 50000 and l >= 1 satisfies 2^l * (2^m - 1) < 3^m < 2^{m+l}")
    print("(equivalently 2^{m+l} - 3^m < 2^l, where m+l = floor(m*log_2 3) + 1 is the unique candidate S).")
    t0 = time.time()
    p3 = 3  # 3^1
    hits = []
    # Also track closest near-miss: smallest ratio (2^S - 3^m) / 2^l (in log2 scale!)
    best_log_ratio = 1e100
    best_near = None

    for m in range(2, max_m + 1):
        p3 *= 3
        S = p3.bit_length()  # unique S with 2^{S-1} < 3^m < 2^S
        l = S - m
        # Check exact inequality: 2^S - 3^m < 2^l
        diff = (1 << S) - p3
        # diff < 2^l iff diff.bit_length() <= l!
        # Wait: 2^l has bit_length = l + 1, so diff < 2^l <=> diff.bit_length() <= l!
        bl_diff = diff.bit_length()
        if bl_diff <= l:
            hits.append((m, l, S, diff))
        # Margin in bits: bl_diff - l (how many bits larger 2^S - 3^m is than 2^l)
        # Wait: refine with top 53 bits for exact log2(diff / 2^l)!
        shift = max(0, bl_diff - 53)
        log2_diff = math.log2(diff >> shift) + shift
        log_ratio = log2_diff - l
        if log_ratio < best_log_ratio:
            best_log_ratio = log_ratio
            best_near = (m, l, S, log_ratio)

    dt = time.time() - t0
    print(f"Verified ALL 2 <= m <= {max_m} in exact integer arithmetic in {dt:.2f}s.")
    print(f"Solutions found: {len(hits)} ({hits})")
    m_b, l_b, S_b, lr_b = best_near
    print(f"Closest near-miss in [2, {max_m}]: m = {m_b}, l = {l_b}, S = {S_b}, "
          f"log_2((2^S - 3^m) / 2^l) = +{lr_b:.4f} bits (i.e., 2^S - 3^m is {2**lr_b:.3f}x larger than 2^l!).")
    # Also check specifically at upper convergents m = 5, 41, 306, 15601:
    print("Values at upper convergents in [2, 50000]:")
    for m in [5, 41, 306, 15601]:
        p3m = 3 ** m
        S = p3m.bit_length()
        l = S - m
        diff = (1 << S) - p3m
        bl = diff.bit_length()
        sh = max(0, bl - 53)
        lr = math.log2(diff >> sh) + sh - l
        print(f"  m = {m:5d}, l = {l:5d}, S = {S:5d}: bitlen(2^S-3^m) = {bl:5d} vs l = {l:5d}, log2((2^S-3^m)/2^l) = +{lr:.2f} bits")


if __name__ == "__main__":
    check_1_primitive_necklaces()
    check_2_farey_thresholds()
    check_3_steiner(50000)
