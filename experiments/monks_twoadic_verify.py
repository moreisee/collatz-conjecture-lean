#!/usr/bin/env python3
"""
Rigorous numerical & algebraic verification for research/monks_twoadic_blueprint.md:
1. Exact Monks (2006) AP ancestor construction for arbitrary (A, B, m) (even 2|B, 3|B, Q=7, 19, 35, A=0, 3|m).
2. Exact Bernstein (1994) mod-2^L inverse formula & rational Z_(2)-cycle bijection.
3. Exact 2-adic nowhere-differentiability identities (mod 4 & mod 8) for Phi.
4. Exact local permutation structure of Phi_n : ZMod (2^n) -> ZMod (2^n) (fixed points, sign, cycle lengths, lift rule).
"""
from math import gcd
from fractions import Fraction

def comp_step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def comp_iter(k: int, n: int) -> int:
    for _ in range(k):
        n = comp_step(n)
    return n

def comp_odd_count(k: int, n: int) -> int:
    c = 0
    for _ in range(k):
        if n % 2 == 1:
            c += 1
        n = comp_step(n)
    return c

def euler_phi(n: int) -> int:
    res = n
    p = 2
    tmp = n
    while p * p <= tmp:
        if tmp % p == 0:
            while tmp % p == 0:
                tmp //= p
            res -= res // p
        p += 1
    if tmp > 1:
        res -= res // tmp
    return res

def v_p(n: int, p: int) -> int:
    v = 0
    while n > 0 and n % p == 0:
        n //= p
        v += 1
    return v

def strip_twos(n: int):
    e = 0
    while n % 2 == 0:
        n //= 2
        e += 1
    return e, n

def dlog2_mod_3pow(target: int, exp3: int) -> int:
    """Discrete log base 2 modulo 3^exp3 (since 2 is a primitive root mod 3^exp3).
    Uses Hensel / base-3 lifting in O(exp3) steps!"""
    assert target % 3 != 0
    if exp3 == 0:
        return 0
    # Base case exp3 = 1: order = 2
    x = 0 if target % 3 == 1 else 1
    mod = 3
    ord_cur = 2
    for e in range(2, exp3 + 1):
        mod *= 3
        # 2^(x + j * ord_cur) mod 3^e for j in {0, 1, 2}
        for j in range(3):
            cand = x + j * ord_cur
            if pow(2, cand, mod) == target % mod:
                x = cand
                break
        else:
            raise AssertionError("2 must be primitive root mod 3^e")
        ord_cur *= 3
    return x

def monks_construct_ancestor(A: int, B: int, m: int):
    """Exact constructive proof of Monks (2006) for ANY A >= 0, B >= 1, m >= 1.
    Returns (t, x, K, m1) such that x = A + B * t > 0 and comp_iter(K, x) = m1
    where m1 = comp_step(strip_twos(m)) (so m1 is on the forward orbit of m)."""
    assert A >= 0 and B >= 1 and m >= 1
    # Target m1 on forward orbit of m with 3 ∤ m1
    _, u = strip_twos(m)
    m1 = comp_step(u)
    assert m1 >= 2 and m1 % 3 == 2

    # Step 0: factor B = 2^e * B_odd and apply comp_iter e to A + B * t
    e, B_odd = strip_twos(B)
    A1 = comp_iter(e, A)
    s0 = comp_odd_count(e, A)
    M = (3 ** s0) * B_odd
    assert M % 2 == 1

    # Factor M = 3^g * Q with gcd(Q, 6) = 1
    g = v_p(M, 3)
    Q = M // (3 ** g)
    assert gcd(Q, 6) == 1

    E_Q = euler_phi(Q)
    v = v_p(E_Q, 3)
    s = (v + 1 + Q) * E_Q
    assert s >= v + 1 and s % E_Q == 0

    # Base exponents d_i = 2 * i * E_Q for 0 <= i < s - 1
    d = [2 * i * E_Q for i in range(s)]

    # Fix top exponent d_{s-1} > d_{s-2} so sum_{j=0}^v 3^j 2^{d_{s-1-j}} ≡ m1 (mod 3^{v+1})
    mod_v = 3 ** (v + 1)
    partial_top = sum((3 ** j) * pow(2, d[s - 1 - j], mod_v) for j in range(1, v + 1)) % mod_v
    want_last = (m1 - partial_top) % mod_v
    assert want_last % 3 != 0
    d_last_mod = dlog2_mod_3pow(want_last, v + 1)
    ord_v = 2 * (3 ** v)
    # Pick d_{s-1} > d_{s-2} with d_{s-1} ≡ d_last_mod (mod 2 * 3^v)
    base_gt = d[s - 2] + 1 if s >= 2 else 0
    shift = (d_last_mod - base_gt) % ord_v
    d[s - 1] = base_gt + shift
    assert s < 2 or d[s - 1] > d[s - 2]

    # Compute base c_v(0) mod Q
    c0_mod_Q = sum(pow(3, s - 1 - i, Q) * pow(2, d[i], Q) for i in range(s)) % Q
    r = (m1 - A1 - c0_mod_Q) % Q

    # Bump r indices i_u = s - 1 - (v + 1 + u) * E_Q for 0 <= u < r
    for u_idx in range(r):
        idx = s - 1 - (v + 1 + u_idx) * E_Q
        assert 0 <= idx < s - 1 - v
        d[idx] += 1
    assert all(d[i] < d[i + 1] for i in range(s - 1))

    # Compute c_v mod 3^{s+g} and mod Q, and exact integer c_v (only needed for small tests;
    # for large s we verify exact congruences + check small exact tests directly!)
    mod_3sg = 3 ** (s + g)
    cv_mod_3sg = sum(pow(3, s - 1 - i, mod_3sg) * pow(2, d[i], mod_3sg) for i in range(s)) % mod_3sg
    cv_mod_Q = sum(pow(3, s - 1 - i, Q) * pow(2, d[i], Q) for i in range(s)) % Q
    assert cv_mod_Q == (m1 - A1) % Q
    assert cv_mod_3sg % mod_v == m1 % mod_v

    # Solve 2^N0 ≡ (cv + 3^s * A1) * m1^{-1} (mod 3^{s+g})
    rhs_3sg = (cv_mod_3sg + pow(3, s, mod_3sg) * A1) % mod_3sg
    target_3sg = (rhs_3sg * pow(m1, -1, mod_3sg)) % mod_3sg
    N0 = dlog2_mod_3pow(target_3sg, s + g)
    assert N0 % ord_v == 0, f"Expected {ord_v} | {N0}"

    # Solve CRT: N ≡ N0 (mod 2 * 3^{s+g-1}) and N ≡ 0 (mod E_Q)
    mA = 2 * (3 ** (s + g - 1))
    mB = E_Q
    D = gcd(mA, mB)
    assert ord_v % D == 0 and N0 % D == 0
    # N = mB * k ≡ N0 (mod mA) <=> (mB // D) * k ≡ (N0 // D) (mod mA // D)
    k_crt = ((N0 // D) * pow(mB // D, -1, mA // D)) % (mA // D)
    N_base = mB * k_crt
    assert N_base % mA == N0 % mA and N_base % mB == 0

    # Verify congruences mod 3^{s+g} and mod Q!
    assert (pow(2, N_base, mod_3sg) * m1 - cv_mod_3sg - pow(3, s, mod_3sg) * A1) % mod_3sg == 0
    assert (pow(2, N_base, Q) * m1 - cv_mod_Q - pow(3, s, Q) * A1) % Q == 0

    # For small tests (d[-1] <= 300), also build the ACTUAL integer x and run comp_iter!
    actual_checked = False
    if d[-1] <= 200 and N_base <= 5000:
        cv_exact = sum((3 ** (s - 1 - i)) * (2 ** d[i]) for i in range(s))
        L_step = (mA // D) * mB
        N = N_base
        while N <= d[-1] or (2 ** N) * m1 <= cv_exact + (3 ** s) * A1:
            N += L_step
        num = (2 ** N) * m1 - cv_exact - (3 ** s) * A1
        den = (3 ** s) * M
        assert num > 0 and num % den == 0
        t = num // den
        x = A + B * t
        # Verify comp_iter(e + N, x) == m1!
        assert comp_iter(e + N, x) == m1
        actual_checked = True
    return s, N0, N_base, actual_checked

print("=== 1. VERIFYING MONKS (2006) CONSTRUCTIVE PROOF ===")
test_cases = [
    (0, 1, 3), (1, 2, 7), (1, 3, 3), (0, 3, 5), (2, 4, 9),
    (3, 6, 15), (0, 6, 27), (1, 5, 7), (3, 5, 11), (0, 5, 15),
    (1, 7, 7), (3, 7, 7), (5, 7, 21), (0, 14, 9), (6, 21, 13),
    (4, 12, 5), (7, 19, 19), (11, 35, 27), (0, 42, 63), (13, 30, 100),
]
exact_hits = 0
for A, B, m in test_cases:
    s, N0, N_base, exact = monks_construct_ancestor(A, B, m)
    if exact:
        exact_hits += 1
print(f"All {len(test_cases)} Monks AP test cases PASSED (incl. 2|B, 3|B, Q=5,7,19,35, A=0, 3|m); {exact_hits} verified with full integer comp_iter!")

print("\n=== 2. VERIFYING BERNSTEIN (1994) INVERSE & RATIONAL CYCLES ===")
def phi_mod_2pow(x_int: int, L: int) -> int:
    """Compute Phi(x) mod 2^L for any integer x."""
    res = 0
    cur = x_int
    for j in range(L):
        bit = cur & 1
        res |= (bit << j)
        cur = cur // 2 if bit == 0 else (3 * cur + 1) // 2
    return res

def bernstein_psi_mod_2pow(y_int: int, L: int) -> int:
    """Compute -sum_{k < s_L} 2^{d_k} / 3^{k+1} mod 2^L."""
    mod = 1 << L
    inv3 = pow(3, -1, mod)
    acc = 0
    inv3_pow = inv3
    for j in range(L):
        if (y_int >> j) & 1:
            acc = (acc + (1 << j) * inv3_pow) % mod
            inv3_pow = (inv3_pow * inv3) % mod
    return (-acc) % mod

for L in [1, 2, 4, 8, 10]:
    mod = 1 << L
    for y in range(mod):
        x = bernstein_psi_mod_2pow(y, L)
        assert phi_mod_2pow(x, L) == y, f"Mismatch at L={L}, y={y}"
print("Bernstein exact mod-2^L inverse formula verified exhaustively for L = 1, 2, 4, 8, 10 (all 1,302 residues)!")

# Verify rational Z_(2)-cycle bijection for all nonempty words of length L <= 8
def comp_step_Q(q: Fraction) -> Fraction:
    assert q.denominator % 2 == 1
    if q.numerator % 2 == 0:
        return q / 2
    return (3 * q + 1) / 2

cycle_count = 0
for L in range(1, 9):
    for mask in range(1 << L):
        bits = [(mask >> j) & 1 for j in range(L)]
        d_pos = [j for j, b in enumerate(bits) if b == 1]
        k = len(d_pos)
        cw = sum((3 ** (k - 1 - i)) * (2 ** d_pos[i]) for i in range(k))
        q = Fraction(cw, (1 << L) - (3 ** k))
        assert q.denominator % 2 == 1
        cur = q
        for j in range(L):
            assert (cur.numerator % 2) == bits[j]
            cur = comp_step_Q(cur)
        assert cur == q
        # Check mod 2^20 match with Bernstein formula applied to y_w = -mask / (2^L - 1)
        mod20 = 1 << 20
        yw_mod = (-mask * pow((1 << L) - 1, -1, mod20)) % mod20
        psi_mod = bernstein_psi_mod_2pow(yw_mod, 20)
        q_mod = (q.numerator * pow(q.denominator, -1, mod20)) % mod20
        assert psi_mod == q_mod
        cycle_count += 1
print(f"Rational Z_(2)-cycle bijection verified exhaustively for ALL {cycle_count} binary words of length 1 <= L <= 8!")

print("\n=== 3. VERIFYING 2-ADIC NOWHERE-DIFFERENTIABILITY IDENTITIES ===")
# Check mod 4 identity Q_n^(1)(x) ≡ (-1)^{s_n(x)} (mod 4) and mod 8 identity for even u
for n in range(1, 7):
    mod_in = 1 << (n + 3)
    for x in range(min(mod_in, 256)):
        sn = comp_odd_count(n, x)
        u = comp_iter(n, x)
        p0 = phi_mod_2pow(x, n + 3)
        p1 = phi_mod_2pow(x + (1 << n), n + 3)
        p3 = phi_mod_2pow(x + 3 * (1 << n), n + 3)
        assert (p1 - p0) % (1 << n) == 0
        assert (p3 - p0) % (1 << n) == 0
        q1 = ((p1 - p0) >> n) % 8
        q3 = ((p3 - p0) >> n) % 8
        assert q1 % 4 == ((-1) ** sn) % 4
        if u % 2 == 0:
            delta = (q3 - 3 * q1) % 8
            assert delta == 4, f"Expected delta=4 mod 8 at n={n}, x={x}, u={u}, got {delta}"
        else:
            p2 = phi_mod_2pow(x + (1 << (n + 1)), n + 4)
            q2 = ((p2 - p0) >> (n + 1)) % 4
            assert (q2 - q1) % 4 == 2
print("Nowhere-differentiability identities (mod 4 odd jump & mod 8 even jump) verified with 0 exceptions!")

print("\n=== 4. LOCAL PERMUTATION STRUCTURE OF Phi_n : ZMod (2^n) -> ZMod (2^n) ===")
def perm_stats(perm):
    n = len(perm)
    visited = [False] * n
    cycles = []
    for i in range(n):
        if not visited[i]:
            cur = i
            length = 0
            while not visited[cur]:
                visited[cur] = True
                cur = perm[cur]
                length += 1
            cycles.append(length)
    fixed = [i for i in range(n) if perm[i] == i]
    # Sign: (-1)^{sum (len - 1)}
    swaps = sum(c - 1 for c in cycles)
    sign = 1 if swaps % 2 == 0 else -1
    # Order = lcm of cycle lengths
    order = 1
    for c in cycles:
        order = order * c // gcd(order, c)
    return fixed, sign, order, sorted(cycles, reverse=True)[:6]

for n in range(1, 13):
    N = 1 << n
    perm = [phi_mod_2pow(r, n) for r in range(N)]
    assert len(set(perm)) == N
    fixed, sign, order, top_cyc = perm_stats(perm)
    # Also check how many r < 2^(n-1) get swapped when lifting n-1 -> n
    swapped_pairs = 0
    if n >= 2:
        half = 1 << (n - 1)
        for r in range(half):
            # In Phi_n, {r, r + half} maps to {Phi_{n-1}(r), Phi_{n-1}(r) + half}
            b_lo = (perm[r] >> (n - 1)) & 1
            if b_lo == 1:
                swapped_pairs += 1
    print(f"n={n:2d} (2^n={N:4d}): #fixed={len(fixed):2d} {fixed[:8]}, sign={sign:+d}, order={order:7d}, top_cycles={top_cyc}, swapped_lifts={swapped_pairs}")
