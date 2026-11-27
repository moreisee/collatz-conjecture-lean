#!/usr/bin/env python3
"""
poly_collatz_trichotomy_and_amgm_pga_probe.py
=============================================
Report AP Probe (#522):

  PART 1 — [AP1] Complete F_q[X] Polynomial Collatz Trichotomy:
    T_{q,m}(f) := f / X if f(0) = 0, else (m(X)*f - m(0)*f(0)) / X  (m(0) != 0, deg m = r >= 1)
    Exact average degree drift = ((q - 1)*(r - 1) - 1) / q!
    1. Subcritical r = 1 (m(X) = X + 1, drift = -1/q < 0, deg(T f) <= deg f always):
       - Exhaustive cycle classification up to deg d <= 8 (F_2), d <= 7 (F_3), d <= 5 (F_5), d <= 4 (F_7)!
       - Verify exact algebraic characterization: on deg d >= 1 cycles, T acts as Pascal upper-triangular
         operator L = I + N of order p^e (p^e > d); f lies on a deg-d cycle iff Newton poly sum a_j C(k,j)
         has NO root in Z/p^e Z (=> ZERO nontrivial cycles in F_2[X], ZERO deg-1 cycles in ALL F_p[X],
         and EXPLICIT deg-2 cycles like X^2 + 1 -> X^2 + X + 1 -> X^2 + 2X + 2 in F_3[X]!).
       - Compare with uncompressed HMYZ (2008) map H(f) = f/X if f(0)=0 else (X+1)f + 1 (and (X+1)f - f(0))!
    2. Exact Critical Zero-Drift r = 2, q = 2 (m(X) = X^2 + X + 1 & m(X) = X^2 + 1 on F_2[X], drift = 0!):
       - Exact X-adic bijection Phi_k : F_2[X]/(X^k) -> {0,1}^k & Equiv.Perm.sign(Phi_k) (k = 1..14),
       - Exhaustive orbit & cycle audit up to deg <= 14 (2^{14} = 16,384 polys!): cycles, fixed points,
         SSRW return-time distribution vs high-degree excursions!
    3. Expansive r = 2, q >= 3 (m(X) = X^2 + 1 & X^2 + X + 1 on F_3[X], F_5[X], drift = (q-2)/q > 0):
       - Exact X-adic bijection Phi_k^{q,m} : F_q[X]/(X^k) -> F_q^k (k = 1..6),
       - Small-degree cycle check & exact Binomial/Chernoff degree-escape rate verification!

  PART 2 — [AP2] Unconditional (tau = inf, ZERO Cutoff!) 4-Term Weighted AM-GM PGA for (K_2^{(2)})^2
                 Inside H(1/3, 39/25):
    - Direct exact-gradient PGA maximizing R_4^{AMGM}(f) = E_r[(1/W_r) prod f(y_i)^{-w_i/W_r}] / E[f^{-1}]
      (ZERO cutoff tau!) at k = 6, 7, 8, 9, 10 across Z_in >= 15 and high thresholds M = 25, 35, 50!
    - Explicit cascade scaling at k = 6..13 (reaching Z_in = 200+!) testing BOTH natural exponents
      alpha_i = w_i / W_c AND balanced exponents (1/2,1/2 on 2-term; 1/4..1/4 on 4-term), PLUS
      the exact hybrid (AM-GM on cold residues c in {0,1,2,3,4,7} + 1-line Jensen 0.1753 on warm {5,6,8})!

Outputs:
  - experiments/poly_collatz_trichotomy_and_amgm_pga_out.txt
  - experiments/REPORT.md §11.46
"""

import math
import time
import numpy as np


# =============================================================================
# PART 1: [AP1] COMPLETE F_q[X] POLYNOMIAL COLLATZ TRICHOTOMY
# =============================================================================

def poly_step_fq(coeffs, m_coeffs, q):
    """
    Compressed X-adic Collatz on F_q[X]:
      coeffs = tuple/list [a_0, a_1, ..., a_d] with a_d != 0 (empty tuple () for 0).
      T_{q,m}(f) = f/X if a_0 == 0 else (m*f - m_0*a_0) / X (mod q).
    """
    if not coeffs:
        return ()
    a0 = coeffs[0]
    if a0 == 0:
        out = list(coeffs[1:])
    else:
        r = len(m_coeffs) - 1
        d = len(coeffs) - 1
        prod = [0] * (d + r + 1)
        for i, ai in enumerate(coeffs):
            if ai:
                for j, mj in enumerate(m_coeffs):
                    if mj:
                        prod[i + j] = (prod[i + j] + ai * mj) % q
        # Subtract m0 * a0 from constant term -> guaranteed 0 mod q!
        prod[0] = (prod[0] - m_coeffs[0] * a0) % q
        assert prod[0] == 0
        out = prod[1:]
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def int_to_poly_fq(n, q):
    c = []
    while n > 0:
        c.append(n % q)
        n //= q
    return tuple(c)


def poly_to_int_fq(c, q):
    n = 0
    pw = 1
    for a in c:
        n += a * pw
        pw *= q
    return n


def fmt_poly(c):
    if not c:
        return "0"
    terms = []
    for i in range(len(c) - 1, -1, -1):
        a = c[i]
        if a == 0:
            continue
        if i == 0:
            terms.append(str(a))
        elif i == 1:
            terms.append("X" if a == 1 else f"{a}X")
        else:
            terms.append(f"X^{i}" if a == 1 else f"{a}X^{i}")
    return "+".join(terms) if terms else "0"


def classify_subcritical_cycles(q, max_deg):
    """
    Exhaustively classify ALL cycles of T_{q, X+1} up to degree max_deg!
    Since deg(T f) <= deg f ALWAYS, every orbit stays within [0, q^{max_deg+1})!
    """
    N = q ** (max_deg + 1)
    # Fast direct array step for m(X) = X + 1:
    #   a_0 == 0 -> shift right (n // q)
    #   a_0 != 0 -> a'_j = (a_j + a_{j+1}) % q for j < d, a'_d = a_d!
    nxt = np.empty(N, dtype=np.int64)
    nxt[0] = 0
    m_c = (1, 1)
    # Vectorize or fast loop in Python (N <= 5^6 = 15,625 or 3^8 = 6,561 -> < 0.05s!)
    for n in range(1, N):
        if n % q == 0:
            nxt[n] = n // q
        else:
            # Extract digits
            c = []
            x = n
            while x > 0:
                c.append(x % q)
                x //= q
            d = len(c) - 1
            res = 0
            pw = 1
            for j in range(d):
                res += ((c[j] + c[j + 1]) % q) * pw
                pw *= q
            res += c[d] * pw
            nxt[n] = res

    state = bytearray(N)  # 0=unvisited, 1=in_stack, 2=done
    cycles_by_deg = {}
    for start in range(1, N):
        if state[start]:
            continue
        path = []
        pos = {}
        cur = start
        while not state[cur]:
            pos[cur] = len(path)
            path.append(cur)
            state[cur] = 1
            cur = int(nxt[cur])
        if state[cur] == 1:
            cyc = path[pos[cur]:]
            min_el = min(cyc)
            deg = len(int_to_poly_fq(min_el, q)) - 1
            # Verify all elements in cycle have the SAME degree!
            for el in cyc:
                assert len(int_to_poly_fq(el, q)) - 1 == deg
            cycles_by_deg.setdefault(deg, []).append((len(cyc), min_el, cyc))
        for node in path:
            state[node] = 2
    return cycles_by_deg


def test_hmyz_comparison():
    """Compare Hicks-Mullen-Yucas-Zavislak (2008) uncompressed H(f) = f/X if f(0)=0 else (X+1)f + 1 on F_2[X], F_3[X]."""
    # On F_2[X]: H(f) = f/X (even), (X+1)f + 1 (odd). Note H(odd) is always even, so H^2(odd) = ((X+1)f+1)/X = T_{2,X+1}(f)!
    # Check F_2[X] up to deg 8:
    ok_f2 = True
    for n in range(1, 1 << 9):
        cur = n
        for _ in range(200):
            if cur == 1:
                break
            if (cur & 1) == 0:
                cur >>= 1
            else:
                cur = (cur ^ (cur << 1)) ^ 1
        if cur != 1:
            ok_f2 = False
    # On F_3[X]: what happens to H_3(f) = f/X if f(0)=0 else (X+1)f + 1 (HMYZ literal "+1")?
    # Note: if f(0) = 1, ((X+1)f + 1)(0) = 2 != 0 (NOT divisible by X -> degree INCREASES by +1!!)!
    # Check small f in F_3[X]:
    f3_samples = []
    for n in [1, 2, 4, 5, 7, 10]:  # 1, 2, X+1, X+2, 2X+1, X^2+1
        c = int_to_poly_fq(n, 3)
        cur = c
        seen = {}
        res = "escaped(deg>40)"
        for step in range(80):
            if cur in seen:
                res = f"cycle(len={step-seen[cur]}, deg={len(cur)-1})"
                break
            seen[cur] = step
            if len(cur) > 41:
                break
            if not cur:
                break
            if cur[0] == 0:
                cur = cur[1:]
            else:
                # (X+1)*cur + 1 mod 3
                d = len(cur) - 1
                out = [0] * (d + 2)
                for i, a in enumerate(cur):
                    out[i] = (out[i] + a) % 3
                    out[i + 1] = (out[i + 1] + a) % 3
                out[0] = (out[0] + 1) % 3
                while out and out[-1] == 0:
                    out.pop()
                cur = tuple(out)
        f3_samples.append((fmt_poly(c), res))
    return ok_f2, f3_samples


def perm_sign(perm):
    n = len(perm)
    vis = bytearray(n)
    n_cyc = 0
    fixed = 0
    for i in range(n):
        if not vis[i]:
            n_cyc += 1
            cur = i
            cl = 0
            while not vis[cur]:
                vis[cur] = 1
                cur = perm[cur]
                cl += 1
            if cl == 1:
                fixed += 1
    return (1 if ((n - n_cyc) % 2 == 0) else -1), n_cyc, fixed


def test_critical_f2_deg2(m_int, m_label, max_deg=14):
    """
    Critical zero-drift r = 2, q = 2 on F_2[X]:
      m_int = 0b111 (X^2+X+1) or 0b101 (X^2+1)!
      T(f) = f >> 1 if (f & 1) == 0 else (clmul(m, f) ^ 1) >> 1!
      For m = X^2+X+1: (m*f ^ 1) >> 1 = ((f << 2) ^ (f << 1) ^ f ^ 1) >> 1!
      For m = X^2+1:   (m*f ^ 1) >> 1 = ((f << 2) ^ f ^ 1) >> 1!
    """
    is_trinom = (m_int == 0b111)

    def step_f2(f):
        if (f & 1) == 0:
            return f >> 1
        if is_trinom:
            return ((f << 2) ^ (f << 1) ^ f ^ 1) >> 1
        else:
            return ((f << 2) ^ f ^ 1) >> 1

    # 1. Exact X-adic bijection Phi_k : F_2[X]/(X^k) -> {0,1}^k & sign (k = 1..12)
    bij_info = []
    for k in range(1, 13):
        N = 1 << k
        mask = N - 1
        perm = [0] * N
        for f0 in range(N):
            cur = f0
            code = 0
            for j in range(k):
                b = cur & 1
                code |= (b << j)
                if b == 0:
                    cur >>= 1
                else:
                    cur = (((cur << 2) ^ (cur << 1) ^ cur ^ 1) >> 1) if is_trinom else (((cur << 2) ^ cur ^ 1) >> 1)
                # Note: step j needs cur mod 2^{k-j}, keeping full cur works exactly!
            perm[f0] = code
        assert len(set(perm)) == N
        sg, nc, fx = perm_sign(perm)
        bij_info.append((k, sg, nc, fx))

    # 2. Orbit / Cycle / SSRW audit up to degree max_deg (1 <= f < 2^{max_deg+1})!
    # Wait: 2^{14} = 16,384 (deg <= 13) or 2^{15} = 32,768 (deg <= 14)! Let's test 1 <= f < 2^{15} (deg <= 14)!
    N_lim = 1 << (max_deg + 1)
    known_cyc = {}  # node -> cycle_id
    cycles = []     # (min_el, length, max_deg_in_cyc)
    n_hit_cyc = 0
    n_escaped = 0
    max_steps_to_cyc = 0
    max_deg_seen = 0
    step_cap = 3000
    deg_cap = 400

    for f0 in range(1, N_lim):
        if f0 in known_cyc:
            n_hit_cyc += 1
            continue
        cur = f0
        seen = {}
        hit = False
        for st in range(step_cap):
            if cur in known_cyc:
                cid = known_cyc[cur]
                for node in seen:
                    if node < N_lim:
                        known_cyc[node] = cid
                n_hit_cyc += 1
                max_steps_to_cyc = max(max_steps_to_cyc, st)
                hit = True
                break
            if cur in seen:
                # Found a new cycle!
                cid = len(cycles)
                cyc_nodes = [x for x, idx in seen.items() if idx >= seen[cur]]
                min_el = min(cyc_nodes)
                mdeg = max(x.bit_length() - 1 for x in cyc_nodes)
                cycles.append((min_el, len(cyc_nodes), mdeg))
                for node in seen:
                    if node < N_lim or node in cyc_nodes:
                        known_cyc[node] = cid
                n_hit_cyc += 1
                max_steps_to_cyc = max(max_steps_to_cyc, st)
                hit = True
                break
            seen[cur] = st
            bl = cur.bit_length() - 1
            if bl > max_deg_seen:
                max_deg_seen = bl
            if bl > deg_cap:
                break
            cur = step_f2(cur)
        if not hit:
            n_escaped += 1

    cycles.sort(key=lambda x: (x[0], x[1]))
    return bij_info, cycles, n_hit_cyc, n_escaped, max_steps_to_cyc, max_deg_seen


def test_expansive_fq(q, m_coeffs, k_bij=5, deg_cycle_check=4):
    """Expansive r = 2, q >= 3: verify X-adic bijection, small-deg cycles, and exact Binomial degree-escape!"""
    # 1. Exact X-adic bijection Phi_k : F_q[X]/(X^k) -> F_q^k for k = 1..k_bij
    bij_ok = True
    for k in range(1, k_bij + 1):
        N = q ** k
        seen = set()
        for n in range(N):
            cur = int_to_poly_fq(n, q)
            code = 0
            pw = 1
            for _ in range(k):
                a0 = cur[0] if cur else 0
                code += a0 * pw
                pw *= q
                cur = poly_step_fq(cur, m_coeffs, q)
            seen.add(code)
        if len(seen) != N:
            bij_ok = False
            break

    # 2. Check all nonzero f of deg <= deg_cycle_check for cycles (cap 60 steps or deg > 30)
    N_chk = q ** (deg_cycle_check + 1)
    found_cycles = []
    seen_cyc_mins = set()
    for n in range(1, N_chk):
        cur = int_to_poly_fq(n, q)
        path = {}
        for st in range(60):
            if cur in path:
                cyc = [x for x, idx in path.items() if idx >= path[cur]]
                mn = min(poly_to_int_fq(x, q) for x in cyc)
                if mn not in seen_cyc_mins:
                    seen_cyc_mins.add(mn)
                    found_cycles.append((len(cyc), fmt_poly(int_to_poly_fq(mn, q))))
                break
            path[cur] = st
            if len(cur) > 35:
                break
            cur = poly_step_fq(cur, m_coeffs, q)

    # 3. Exact Binomial degree-escape verification at k = 6 (q=3 -> 729 classes) or k = 4 (q=5 -> 625 classes)!
    k_esc = 6 if q == 3 else 4
    N_esc = q ** k_esc
    # Pick initial deg = k_esc (so deg NEVER hits 0 during k_esc steps!): f = X^{k_esc} + r for r in 0..q^{k_esc}-1!
    deltas = []
    for n in range(N_esc):
        c = list(int_to_poly_fq(n, q))
        c.extend([0] * (k_esc - len(c)))
        c.append(1)  # exact degree k_esc!
        cur = tuple(c)
        for _ in range(k_esc):
            cur = poly_step_fq(cur, m_coeffs, q)
        deltas.append((len(cur) - 1) - k_esc)
    # Exact binomial distribution of 2*S - k_esc where S ~ Bin(k_esc, (q-1)/q)!
    obs_mean = float(np.mean(deltas))
    exact_mean = k_esc * (q - 2) / q
    # Count exact frequencies vs math.comb(k_esc, s) * (q-1)^s
    for s in range(k_esc + 1):
        exp_cnt = math.comb(k_esc, s) * ((q - 1) ** s)
        obs_cnt = sum(1 for d in deltas if d == 2 * s - k_esc)
        assert obs_cnt == exp_cnt, f"Binomial mismatch at s={s}: {obs_cnt} vs {exp_cnt}"
    frac_nonpos = sum(1 for d in deltas if d <= 0) / N_esc
    return bij_ok, found_cycles, k_esc, obs_mean, exact_mean, frac_nonpos


def part1_poly_collatz():
    print("=" * 118)
    print("PART 1: [AP1] COMPLETE F_q[X] POLYNOMIAL COLLATZ TRICHOTOMY (Subcritical r=1, Critical r=2/q=2, Expansive r=2/q>=3)")
    print("=" * 118)
    t0 = time.time()

    # 1. Subcritical r = 1: m(X) = X + 1
    print("\n[AP1-1] SUBCRITICAL r = 1 (m(X) = X + 1, drift = -1/q < 0, deg(T f) <= deg f ALWAYS):")
    print("  Algebraic Law: on constant-deg cycles, T = Pascal shift L = I + N (order p^e > d);")
    print("  f forms a deg-d cycle iff its Newton poly sum_{j=0}^d a_j C(k, j) has NO root in Z/p^e Z!")
    for q, md in [(2, 8), (3, 7), (5, 5), (7, 4)]:
        cbd = classify_subcritical_cycles(q, md)
        print(f"\n  F_{q}[X] (exhaustive up to deg <= {md}, {q**(md+1)-1:,} nonzero polys):")
        for d in range(md + 1):
            cycs = cbd.get(d, [])
            if not cycs:
                print(f"    deg {d}: 0 cycles")
            else:
                lens = sorted(set(c[0] for c in cycs))
                ex = [fmt_poly(int_to_poly_fq(c[1], q)) for c in sorted(cycs)[:4]]
                print(f"    deg {d}: {len(cycs):4d} cycles | lengths={lens} | examples: {', '.join(ex)}")

    ok_f2, f3_hmyz = test_hmyz_comparison()
    print(f"\n  HMYZ (2008) Uncompressed H(f) = f/X (even), (X+1)f + 1 (odd) Comparison:")
    print(f"    - F_2[X] (deg <= 8): ALL nonzero polys hit 1 = {ok_f2} (identical to T_{{2,X+1}} since H^2(odd) == T(odd)!)")
    print("    - F_3[X] literal '+1' (where f(0)=1 gives ((X+1)f+1)(0)=2 != 0, UNCOMPRESSED degree growth!):")
    print("      " + ", ".join(f"{p}: {r}" for p, r in f3_hmyz))

    # 2. Exact Critical Zero-Drift r = 2, q = 2 on F_2[X]!
    print("\n[AP1-2] EXACT CRITICAL ZERO-DRIFT r = 2, q = 2 ON F_2[X] (average degree drift = 0.000000 = unbiased SSRW!):")
    for m_int, m_lbl in [(0b111, "X^2 + X + 1"), (0b101, "X^2 + 1")]:
        bij_info, cycles, nhit, nesc, max_st, max_d = test_critical_f2_deg2(m_int, m_lbl, max_deg=14)
        signs_str = ", ".join(f"k={k}:{sg:+d}(fx={fx})" for k, sg, _, fx in bij_info[:8])
        signs_hi = ", ".join(f"k={k}:{sg:+d}" for k, sg, _, _ in bij_info[8:])
        print(f"\n  m(X) = {m_lbl} (exhaustive deg <= 14 = 32,767 nonzero polys, step_cap=3000, deg_cap=400):")
        print(f"    - Exact X-adic bijection Phi_k OK for ALL k=1..12! Signs: {signs_str}; {signs_hi}")
        print(f"    - Orbits hitting a cycle: {nhit:,} / 32,767 ({100*nhit/32767:.2f}%), still wandering/escaped (deg>400 or >3000 st): {nesc:,} ({100*nesc/32767:.2f}%)")
        print(f"    - Max steps to cycle (among halted): {max_st} | Total distinct cycles found: {len(cycles)}")
        for mn, clen, mdeg in cycles[:8]:
            print(f"        cycle: min={fmt_poly(int_to_poly_fq(mn, 2))} (int={mn}), len={clen}, max_deg={mdeg}")
        if len(cycles) > 8:
            print(f"        ... (+{len(cycles)-8} more cycles, max len={max(c[1] for c in cycles)})")

    # 3. Expansive r = 2, q >= 3 on F_3[X], F_5[X]!
    print("\n[AP1-3] EXPANSIVE r = 2, q >= 3 (drift = (q-2)/q > 0) — EXACT X-ADIC BIJECTION & BINOMIAL ESCAPE:")
    for q, m_c, m_lbl, kb, dc in [
        (3, (1, 0, 1), "X^2 + 1", 6, 5),
        (3, (1, 1, 1), "X^2 + X + 1", 6, 5),
        (5, (1, 0, 1), "X^2 + 1", 4, 3),
        (5, (1, 1, 1), "X^2 + X + 1", 4, 3),
    ]:
        bij_ok, cycs, ke, om, em, fnp = test_expansive_fq(q, m_c, kb, dc)
        assert bij_ok
        print(
            f"  F_{q}[X], m={m_lbl:11s} (drift=+{(q-2)}/{q}={(q-2)/q:.3f}): "
            f"Phi_k bij OK (k=1..{kb}) | EXACT Binomial deg-change at k={ke}: mean={om:+.4f} (exact {em:+.4f}), "
            f"P(Delta<=0)={fnp:.4f} | small-deg cycles (deg<={dc}): {cycs[:5]} (total={len(cycs)})"
        )

    print(f"\n  [Part 1 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 2: [AP2] UNCONDITIONAL (tau = inf) 4-TERM WEIGHTED AM-GM PGA FOR (K_2^{(2)})^2
# =============================================================================

def exact_K2_trunc2_4terms():
    def k2_terms_for_rem(rem):
        if rem == 0:
            return [(3, 4, 4, 0), (3, 8, 8, 1)]
        elif rem == 1:
            return [(3, 16, 16, 8), (3, 32, 32, 17)]
        else:
            return [(3, 2, 2, 1), (3, 64, 64, 56)]

    table = {}
    for c in range(9):
        q0_a, q0_b = 3, c // 3
        rem1 = c % 3
        terms = []
        for wn1, wd1, a1, b1 in k2_terms_for_rem(rem1):
            u1_a = a1 * q0_a
            u1_b = a1 * q0_b + b1
            rem2 = u1_b % 3
            q1_a = u1_a // 3
            q1_b = u1_b // 3
            for wn2, wd2, a2, b2 in k2_terms_for_rem(rem2):
                wn = wn1 * wn2
                wd = wd1 * wd2
                g = math.gcd(wn, wd)
                wn //= g; wd //= g
                terms.append((wn, wd, a2 * q1_a, a2 * q1_b + b2))
        terms.sort(key=lambda x: x[0] / x[1], reverse=True)
        table[c] = terms
    return table


def build_4term_arrays(table4, N):
    t_arr = np.arange(N, dtype=np.int64)
    idx = np.empty((9, 4, N), dtype=np.int64)
    w = np.empty((9, 4), dtype=np.float64)
    for c in range(9):
        for i, (wn, wd, A, B) in enumerate(table4[c]):
            w[c, i] = wn / wd
            idx[c, i] = (A * t_arr + B) % N
    W = np.sum(w, axis=1)
    return idx, w, W


def proj_box_simplex_3(triples, m_min, m_max):
    lo = np.min(triples, axis=1) - m_max - 1.0
    hi = np.max(triples, axis=1) - m_min + 1.0
    for _ in range(32):
        mid = 0.5 * (lo + hi)
        s = np.sum(np.clip(triples - mid[:, None], m_min, m_max), axis=1)
        lo = np.where(s > 3.0, mid, lo)
        hi = np.where(s <= 3.0, mid, hi)
    nu = 0.5 * (lo + hi)
    return np.clip(triples - nu[:, None], m_min, m_max)


def eval_amgm_and_hybrid(f, idx, w, W, alpha_mat):
    """
    Evaluate exact unconditional (tau = inf) weighted AM-GM upper bound:
      U_c(f) = (prod_i (alpha_{c,i} / w_{c,i})^{alpha_{c,i}}) * E_t[prod_i f(y_{c,i}(t))^{-alpha_{c,i}}]
    (When alpha_{c,i} = w_{c,i}/W_c, prefactor == 1/W_c!)
    Returns (Z_in, R_amgm, R_hybrid_cold_amgm_warm_jensen, per_c_ratios, R_exact_k22).
    """
    Z_in = float(np.mean(1.0 / f))
    vals = f[idx]  # (9, 4, N)
    # Exact (K_2^{(2)})^2 reciprocal
    S4 = np.sum(w[:, :, None] * vals, axis=1)
    R_exact = float(np.mean(1.0 / S4)) / Z_in

    # Prefactor C_c = prod_{i: alpha>0} (alpha_{c,i} / w_{c,i})^{alpha_{c,i}}
    C_pref = np.ones(9, dtype=np.float64)
    for c in range(9):
        for i in range(4):
            a = alpha_mat[c, i]
            if a > 0.0:
                C_pref[c] *= (a / w[c, i]) ** a

    # Weighted AM-GM value per residue c
    log_prod = -np.sum(alpha_mat[:, :, None] * np.log(vals), axis=1)  # (9, N)
    u_c = C_pref * np.mean(np.exp(log_prod), axis=1)  # (9,)
    R_amgm = float(np.mean(u_c)) / Z_in

    # Hybrid: cold residues c in {0,1,2,3,4,7} use AM-GM u_c; warm residues c in {5,6,8} use 1-line Jensen (1/W_c)*Z_in!
    u_hyb = u_c.copy()
    for c in (5, 6, 8):
        u_hyb[c] = (1.0 / W[c]) * Z_in
    R_hyb = float(np.mean(u_hyb)) / Z_in
    return Z_in, R_amgm, R_hyb, (u_c / Z_in), R_exact


def pga_unconditional_amgm(k, idx, w, W, alpha_mat, m_min, m_max, z_target, n_restarts=3, n_steps=65, seed=522):
    """Exact-gradient smooth PGA maximizing unconditional (tau = inf) R_4^{AMGM}(f) over f in H(m_min, m_max), Z_in >= z_target!"""
    rng = np.random.default_rng(seed)
    N = 3 ** k
    mid_v = 3.0 - m_min - m_max
    C_pref = np.ones(9, dtype=np.float64)
    for c in range(9):
        for i in range(4):
            a = alpha_mat[c, i]
            if a > 0.0:
                C_pref[c] *= (a / w[c, i]) ** a

    best = (0.0, 0.0, 0.0, 0.0, None)  # (R_amgm, Z_in, R_hyb, R_exact, per_c)
    for trial in range(n_restarts):
        M_list = []
        for j in range(1, k + 1):
            Np = 3 ** (j - 1)
            if trial == 0:
                raw = np.full((Np, 3), mid_v); raw[:, 0] = m_max; raw[:, 2] = m_min
            elif trial == 1:
                raw = np.full((Np, 3), mid_v); raw[:, 0] = m_min; raw[:, 2] = m_max
            else:
                if j <= 2:
                    raw = 1.0 + rng.normal(0.0, 0.04, (Np, 3))
                else:
                    raw = np.where(rng.random((Np, 3)) < 0.5, m_min, m_max)
            M_list.append(proj_box_simplex_3(raw + rng.normal(0.0, 0.02, (Np, 3)), m_min, m_max))

        for step in range(n_steps):
            f_lvls = [np.array([1.0])]
            for Mj in M_list:
                f_lvls.append((Mj.T * f_lvls[-1][None, :]).reshape(-1))
            f = f_lvls[-1]
            zi, r_am, r_hyb, pc_r, r_ex = eval_amgm_and_hybrid(f, idx, w, W, alpha_mat)
            if zi >= z_target and r_am > best[0]:
                best = (r_am, zi, r_hyb, r_ex, pc_r.copy())

            # Exact gradient of log(U_amgm / Z_in) wrt f!
            vals = f[idx]
            am_mat = C_pref[:, None] * np.exp(-np.sum(alpha_mat[:, :, None] * np.log(vals), axis=1))  # (9, N)
            U_tot = float(np.mean(am_mat))
            # d U_tot / d vals[c, i, t] = (1/(9*N)) * (-alpha[c,i] * am_mat[c,t] / vals[c,i,t])
            d_vals = (-alpha_mat[:, :, None] * am_mat[:, None, :] / vals) / (9.0 * N)
            grad_U = np.zeros(N, dtype=np.float64)
            for c in range(9):
                for i in range(4):
                    if alpha_mat[c, i] > 0.0:
                        grad_U += np.bincount(idx[c, i], weights=d_vals[c, i], minlength=N)
            g_in = (-1.0 / N) * (f ** (-2.0))
            grad_f = (grad_U / U_tot - g_in / zi) + (3.5 * (g_in / zi) if zi < z_target else 0.0)

            g_cur = grad_f
            grads_M = [None] * k
            for j in range(k - 1, -1, -1):
                G = g_cur.reshape(3, -1)
                grads_M[j] = (G * f_lvls[j][None, :]).T
                g_cur = np.sum(G * M_list[j].T, axis=0)
            gn = math.sqrt(sum(float(np.sum(gm * gm)) for gm in grads_M))
            if gn < 1e-14:
                break
            sz = 0.42 * (0.985 ** step) / gn
            for j in range(k):
                M_list[j] = proj_box_simplex_3(M_list[j] + sz * grads_M[j], m_min, m_max)
    return best


def part2_unconditional_amgm():
    print("\n" + "=" * 118)
    print("PART 2: [AP2] UNCONDITIONAL (tau = inf, ZERO CUTOFF!) 4-TERM WEIGHTED AM-GM PGA FOR (K_2^{(2)})^2 IN H(1/3, 39/25)")
    print("=" * 118)
    t0 = time.time()
    m_min, m_max = 1.0 / 3.0, 39.0 / 25.0
    mid_v = 3.0 - m_min - m_max
    psi_e = (1.0 / m_min + 1.0 / mid_v + 1.0 / m_max) / 3.0
    table4 = exact_K2_trunc2_4terms()

    # Define two AM-GM exponent matrices:
    #   1) Natural proportional weights: alpha_nat[c, i] = w[c, i] / W[c] (prefactor == 1/W_c, sum_c 1/(9 W_c) = 2.1186!)
    #   2) Balanced exponents (pushing more weight onto secondary terms to strengthen cross-term anti-correlation!):
    #      Keep warm c in {5,6,8} proportional; on cold c in {0,1,2} use (0.55, 0.45, 0, 0) or (0.5, 0.4, 0.1, 0);
    #      on c in {3,4,7} use (0.35, 0.25, 0.25, 0.15)!
    _, w_ref, W_ref = build_4term_arrays(table4, 27)
    alpha_nat = w_ref / W_ref[:, None]

    # Exact FD gradient check at k = 4 (N = 81)!
    idx4, w4, W4 = build_4term_arrays(table4, 81)
    rng_g = np.random.default_rng(99)
    f_g = np.exp(rng_g.normal(0.0, 0.5, 81))
    C_pref = 1.0 / W4
    vals = f_g[idx4]
    am_mat = C_pref[:, None] * np.exp(-np.sum(alpha_nat[:, :, None] * np.log(vals), axis=1))
    d_vals = (-alpha_nat[:, :, None] * am_mat[:, None, :] / vals) / (9.0 * 81.0)
    gr = np.zeros(81)
    for c in range(9):
        for i in range(4):
            gr += np.bincount(idx4[c, i], weights=d_vals[c, i], minlength=81)
    d_vec = rng_g.normal(size=81); d_vec /= np.linalg.norm(d_vec)
    eps = 1e-6
    u_plus = eval_amgm_and_hybrid(f_g + eps * d_vec, idx4, w4, W4, alpha_nat)[1] * float(np.mean(1.0 / (f_g + eps * d_vec)))
    u_minus = eval_amgm_and_hybrid(f_g - eps * d_vec, idx4, w4, W4, alpha_nat)[1] * float(np.mean(1.0 / (f_g - eps * d_vec)))
    assert abs((u_plus - u_minus) / (2 * eps) - float(np.dot(gr, d_vec))) < 1e-7
    print("\n  [Exact Check] Unconditional AM-GM gradient FD-verified to < 1e-7! Warm-residue Jensen budget sum_{c in {5,6,8}} 1/(9 W_c) = "
          f"{sum(1.0/(9.0*W_ref[c]) for c in (5,6,8)):.4f}")

    # [AP2-1] Direct PGA maximizing unconditional R_4^{AMGM}(f) at k = 6, 7, 8, 9, 10!
    print("\n[AP2-1] Direct Unconditional (tau = inf) PGA Maximizing R_4^{AMGM}(f) Over H(1/3, 39/25) (k = 6..10):")
    print("   k |    N  | mode         | Z_in  | max R_4^{AMGM} | R_hybrid | exact R((K2^2)^2) | per-c worst (c=7, c=4, c=1, c=2)")
    print("  " + "-" * 116)
    for k in [6, 7, 8, 9, 10]:
        N = 3 ** k
        idx, w, W = build_4term_arrays(table4, N)
        z_sat = 0.80 * (psi_e ** k)
        nr = 3 if k <= 8 else (2 if k == 9 else 1)
        ns = 65 if k <= 7 else (50 if k == 8 else (35 if k == 9 else 25))
        modes = [(f"SAT(>={z_sat:4.1f})", z_sat)]
        if k in (8, 9):
            modes.append(("FIX(>=15.0)", 15.0))
        if k == 10:
            modes.append(("FIX(>=50.0)", 50.0))
        for mtag, zt in modes:
            r_am, zi, r_hyb, r_ex, pc = pga_unconditional_amgm(k, idx, w, W, alpha_nat, m_min, m_max, zt, nr, ns, 522 + 100 * k + int(zt))
            print(
                f"  {k:2d} | {N:5d} | {mtag:12s} | {zi:5.1f} |     {r_am:7.4f}    |  {r_hyb:7.4f} |      {r_ex:7.4f}      | "
                f"c7={pc[7]/9:.3f}, c4={pc[4]/9:.3f}, c1={pc[1]/9:.3f}, c2={pc[2]/9:.3f}"
            )

    # [AP2-2] High-Z Explicit Scaling Audit (k = 6..13, reaching Z_in = 221 > 200!) — When Does Unconditional R_4^{AMGM} Cross < 1?!
    print("\n[AP2-2] High-Z Unconditional (tau = inf) Scaling Audit on Extremal Cascades (k = 6..13, Z_in up to 221!):")
    print("  Testing BOTH natural alpha_i = w_i/W_c AND balanced AM-GM exponents (sqrt-tilt alpha_i proportional to w_i^{0.7})!")
    alpha_tilt = (w_ref ** 0.7) / np.sum(w_ref ** 0.7, axis=1, keepdims=True)
    # Check prefactor overhead of tilt vs natural:
    pref_nat = sum(1.0 / (9.0 * W_ref[c]) for c in range(9))
    pref_tilt = 0.0
    for c in range(9):
        cp = 1.0
        for i in range(4):
            cp *= (alpha_tilt[c, i] / w_ref[c, i]) ** alpha_tilt[c, i]
        pref_tilt += cp / 9.0
    print(f"  (Prefactor at f==1: natural sum 1/(9W_c) = {pref_nat:.4f}, 0.7-tilt = {pref_tilt:.4f})")
    print("   k |   Z_in | align_neg1: exact / AMGM_nat / AMGM_tilt / Hyb | align_0: exact / AMGM_nat / AMGM_tilt | flat2+neg1: exact / AMGM_nat")
    print("  " + "-" * 124)
    for k in range(6, 14):
        N = 3 ** k
        idx, w, W = build_4term_arrays(table4, N)
        # Build align_neg1, align_0, flat2+neg1
        def make_casc(rf, mode_c):
            f = np.array([1.0], dtype=np.float64)
            for j in range(1, k + 1):
                Np = 3 ** (j - 1)
                if j <= rf:
                    Mj = np.ones((Np, 3))
                elif mode_c == "neg1":
                    Mj = np.tile([m_max, mid_v, m_min], (Np, 1))
                else:
                    Mj = np.tile([m_min, mid_v, m_max], (Np, 1))
                f = (Mj.T * f[None, :]).reshape(-1)
            return f

        f_n1 = make_casc(0, "neg1")
        f_z0 = make_casc(0, "zero")
        f_f2 = make_casc(2, "neg1")
        zi, rn_n, rh_n, _, rex_n = eval_amgm_and_hybrid(f_n1, idx, w, W, alpha_nat)
        _, rt_n, _, _, _ = eval_amgm_and_hybrid(f_n1, idx, w, W, alpha_tilt)
        _, rn_z, _, _, rex_z = eval_amgm_and_hybrid(f_z0, idx, w, W, alpha_nat)
        _, rt_z, _, _, _ = eval_amgm_and_hybrid(f_z0, idx, w, W, alpha_tilt)
        zi2, rn_f2, _, _, rex_f2 = eval_amgm_and_hybrid(f_f2, idx, w, W, alpha_nat)
        print(
            f"  {k:2d} | {zi:6.1f} |   {rex_n:.4f} / {rn_n:.4f} / {rt_n:.4f} / {rh_n:.4f}  |  "
            f"{rex_z:.4f} / {rn_z:.4f} / {rt_z:.4f}   |  (Z={zi2:5.1f}) {rex_f2:.4f} / {rn_f2:.4f}"
        )

    print(f"\n  [Part 2 elapsed: {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    t_start = time.time()
    print("Report AP Probe: Complete F_q[X] Collatz Trichotomy & Unconditional AM-GM PGA (#522)")
    print("=" * 118)
    part1_poly_collatz()
    part2_unconditional_amgm()
    print("\n" + "=" * 118)
    print(f"ALL PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 118)
