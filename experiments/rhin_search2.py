#!/usr/bin/env python3
"""
Test 2-variable real integrals over [0, 1]^2 with 3-smooth corners (A, A+B, A+C, A+B+C):
  I_n = int_0^1 int_0^1 x^a1 (1-x)^a2 y^a3 (1-y)^a4 / (A + B*x + C*y)^m dx dy
      = c0 + c1 * log(2) + c2 * log(3)   (ZERO dilogarithms! PURE logs!)

AND test 3-variable simplex/cube integrals!
Exact rational evaluation via elementary symbolic integration in y then x!
"""
import math
from fractions import Fraction
from decimal import Decimal, getcontext
from math import comb, gcd, lcm

getcontext().prec = 200
DLOG2 = Decimal(2).ln()
DLOG3 = Decimal(3).ln()

def factor_23(n):
    """Return (u, v) if n = 2^u * 3^v, else None."""
    if n <= 0: return None
    u = v = 0
    while n % 2 == 0: n //= 2; u += 1
    while n % 3 == 0: n //= 3; v += 1
    return (u, v) if n == 1 else None

def eval_2d_exact(A, B, C, a1, a2, a3, a4, m):
    """
    Exact rational (c0, c1, c2) such that
      int_0^1 int_0^1 x^a1 (1-x)^a2 y^a3 (1-y)^a4 / (A + B*x + C*y)^m dx dy
      = c0 + c1 * log(2) + c2 * log(3).
    Method: expand x^a1 (1-x)^a2 = sum_i px[i] x^i and y^a3 (1-y)^a4 = sum_j py[j] y^j.
    Better: substitute u = B*x, v = C*y, or expand P(x) in powers of (A + B*x) and Q(y) in powers of C*y!
    Actually super clean:
      int_0^1 int_0^1 P(x) Q(y) / (A + B*x + C*y)^m dx dy.
    First integrate in y using Q(y) expanded in powers of w = A + B*x + C*y?
    Even simpler! By binomial expansion in y:
      Q(y) = sum_{j=0}^{dy} q_j y^j.
      Write y = (w - (A + B*x)) / C where w = A + B*x + C*y!
      Then Q(y) = sum_{r=0}^{dy} R_r(A + B*x) * w^r!
      Actually even simpler and 100% exact:
      Let U = A + B*x, V = A + C + B*x.
      We can compute F_j(U) = int_0^1 y^j / (U + C*y)^m dy as a Laurent polynomial in U and V plus log(V/U)!
      Specifically, writing C*y = (U + C*y) - U:
        C^{j+1} * int_0^1 y^j / (U + C*y)^m dy
          = int_U^V (w - U)^j / w^m dw
          = sum_{r=0}^j comb(j, r) (-U)^{j-r} * int_U^V w^{r - m} dw!
      LOOK HOW CLEAN THAT IS!!
      For each term r:
        - if r - m == -1 (i.e. r == m - 1): int_U^V dw/w = log(V) - log(U)!
        - else (p = r - m + 1 != 0): int_U^V w^{p-1} dw = (V^p - U^p) / p!
      Now multiply by P(x) and integrate x from 0 to 1!!
      Every term is of the form:
        1. P(x) * U^s * log(V) or P(x) * U^s * log(U)
        2. P(x) * U^s * V^p  (where s >= 0, p can be positive or negative!)
      Since U = A + B*x and V = (A + C) + B*x, EVERY SINGLE ONE of these is an
      EXACT 1-variable integral of poly(x) * log(L + B*x) or poly(x) * (A + B*x)^s * (A+C + B*x)^p!
    """
    # Step 1: P(x) = sum_i px[i] x^i, Q(y) = sum_j qy[j] y^j
    def poly_mul(p, q):
        r = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, pi in enumerate(p):
            if pi == 0: continue
            for j, qj in enumerate(q):
                if qj == 0: continue
                r[i + j] += pi * qj
        return r
    def poly_pow(p, e):
        r = [Fraction(1)]
        b = p[:]
        while e > 0:
            if e & 1: r = poly_mul(r, b)
            b = poly_mul(b, b)
            e >>= 1
        return r

    Px = [Fraction(0)] * a1 + poly_pow([Fraction(1), Fraction(-1)], a2)
    Qy = [Fraction(0)] * a3 + poly_pow([Fraction(1), Fraction(-1)], a4)

    # Express P(x) in powers of U = A + B*x: x = (U - A)/B
    # Even simpler: express any polynomial in U = A + B*x, or keep x!
    # We have: int_0^1 Q(y)/(U + C*y)^m dy
    #   = sum_{j} (qy[j] / C^{j+1}) * sum_{r=0}^j comb(j, r) (-1)^{j-r} U^{j-r} * int_U^V w^{r-m} dw
    # Collect coefficients of:
    #   - log_U_poly: poly in U multiplying log(V) - log(U)
    #   - U_pow[k]: coeff of U^k (where k can be negative!)
    #   - UV_pow[(s, p)]: coeff of U^s * V^p (s >= 0, p != 0)
    from collections import defaultdict
    log_coeff = defaultdict(Fraction)   # s -> coeff of U^s * (log V - log U)
    U_terms = defaultdict(Fraction)     # k -> coeff of U^k
    UV_terms = defaultdict(Fraction)    # (s, p) -> coeff of U^s * V^p

    for j, qj in enumerate(Qy):
        if qj == 0: continue
        base = qj / Fraction(C ** (j + 1))
        for r in range(j + 1):
            coef = base * comb(j, r) * ((-1) ** (j - r))
            s = j - r
            p = r - m + 1
            if p == 0:
                log_coeff[s] += coef
            else:
                UV_terms[(s, p)] += coef / p
                U_terms[s + p] -= coef / p

    # Helpers to integrate (poly in x) * (L + B*x)^k and (poly in x) * log(L + B*x) over x in [0, 1]!
    # Express poly in x as poly in W = L + B*x: x = (W - L)/B
    def poly_in_W(poly_x, L):
        # poly_x((W - L)/B) = sum_i poly_x[i] * ((W - L)/B)^i
        res = [Fraction(0)] * len(poly_x)
        lin = [Fraction(-L, B), Fraction(1, B)]
        pwr = [Fraction(1)]
        for ci in poly_x:
            if ci != 0:
                for k, pk in enumerate(pwr):
                    res[k] += ci * pk
            pwr = poly_mul(pwr, lin)
        return res

    c0 = Fraction(0)
    c1 = Fraction(0)
    c2 = Fraction(0)

    def add_log(val_int, coef):
        nonlocal c1, c2
        if coef == 0: return
        u, v = factor_23(val_int)
        c1 += coef * u
        c2 += coef * v

    # Integrate poly_W(W) * W^k * (1/B) dW from W0 = L to W1 = L + B
    def int_W_pow(poly_W, L, shift_k):
        nonlocal c0
        W0, W1 = L, L + B
        for i, ci in enumerate(poly_W):
            if ci == 0: continue
            e = i + shift_k
            if e == -1:
                add_log(W1, ci / B)
                add_log(W0, -ci / B)
            else:
                ep = e + 1
                # (W1^ep - W0^ep) / (ep * B)
                t1 = Fraction(W1 ** ep) if ep >= 0 else Fraction(1, W1 ** (-ep))
                t0 = Fraction(W0 ** ep) if ep >= 0 else Fraction(1, W0 ** (-ep))
                c0 += ci * (t1 - t0) / (ep * B)

    # Integrate poly_W(W) * log(W) * (1/B) dW from W0 = L to W1 = L + B
    # int W^e log(W) dW = W^{e+1}/(e+1) * log(W) - W^{e+1}/(e+1)^2  (for e >= 0)
    def int_W_log(poly_W, L):
        nonlocal c0
        W0, W1 = L, L + B
        for e, ci in enumerate(poly_W):
            if ci == 0: continue
            ep = e + 1
            w1p = Fraction(W1 ** ep)
            w0p = Fraction(W0 ** ep)
            add_log(W1, ci * w1p / (ep * B))
            add_log(W0, -ci * w0p / (ep * B))
            c0 -= ci * (w1p - w0p) / (ep * ep * B)

    # Precompute Px in powers of U = A + B*x and in powers of V = (A+C) + B*x
    Px_U = poly_in_W(Px, A)

    # 1) log_coeff: sum_s coef * P(x) * U^s * (log V - log U)
    if log_coeff:
        max_s = max(log_coeff.keys())
        poly_U = [Fraction(0)] * (len(Px_U) + max_s)
        for s, coef in log_coeff.items():
            for i, pi in enumerate(Px_U):
                poly_U[i + s] += coef * pi
        # - int poly_U(U) log(U) dx
        int_W_log([-c for c in poly_U], A)
        # + int poly_U(V - C) log(V) dx
        # Convert poly_U(U) to poly in V using U = V - C
        poly_V = [Fraction(0)] * len(poly_U)
        lin_v = [Fraction(-C), Fraction(1)]
        pwr = [Fraction(1)]
        for ci in poly_U:
            if ci != 0:
                for k, pk in enumerate(pwr):
                    poly_V[k] += ci * pk
            pwr = poly_mul(pwr, lin_v)
        int_W_log(poly_V, A + C)

    # 2) U_terms: sum_k coef * P(x) * U^k
    for k, coef in U_terms.items():
        if coef == 0: continue
        int_W_pow([coef * ci for ci in Px_U], A, k)

    # 3) UV_terms: sum_(s, p) coef * P(x) * U^s * V^p
    # Group by p! For each p, form (sum_s coef * U^s) * Px_U, rewrite in V = U + C (U = V - C), then integrate * V^p!
    by_p = defaultdict(dict)
    for (s, p), coef in UV_terms.items():
        if coef != 0:
            by_p[p][s] = by_p[p].get(s, Fraction(0)) + coef
    for p, sdict in by_p.items():
        max_s = max(sdict.keys())
        poly_U = [Fraction(0)] * (len(Px_U) + max_s)
        for s, coef in sdict.items():
            for i, pi in enumerate(Px_U):
                poly_U[i + s] += coef * pi
        # Rewrite poly_U(U) in powers of V = U + C (so U = V - C)
        poly_V = [Fraction(0)] * len(poly_U)
        lin_v = [Fraction(-C), Fraction(1)]
        pwr = [Fraction(1)]
        for ci in poly_U:
            if ci != 0:
                for k, pk in enumerate(pwr):
                    poly_V[k] += ci * pk
            pwr = poly_mul(pwr, lin_v)
        int_W_pow(poly_V, A + C, p)

    val = (Decimal(c0.numerator) / Decimal(c0.denominator)
           + (Decimal(c1.numerator) / Decimal(c1.denominator)) * DLOG2
           + (Decimal(c2.numerator) / Decimal(c2.denominator)) * DLOG3)
    return c0, c1, c2, val

# Sanity check against numerical quadrature!
c0, c1, c2, val = eval_2d_exact(2, 1, 1, 1, 1, 1, 1, 4)
# Numerical check
N = 200
num_val = 0.0
for i in range(N):
    x = (i + 0.5) / N
    for j in range(N):
        y = (j + 0.5) / N
        num_val += x*(1-x)*y*(1-y) / (2 + x + y)**4
num_val /= N*N
print(f"Sanity check (2,1,1; 1,1,1,1; m=4): exact={float(val):.10f}, quad={num_val:.10f}, diff={abs(float(val)-num_val):.2e}")

# Now test ALL 3-smooth rectangles (A, B, C) and scaling ratios!
rects = [
    ("(1,1,1)->(1,2,2,3)", 1, 1, 1),
    ("(1,1,2)->(1,2,3,4)", 1, 1, 2),
    ("(2,1,1)->(2,3,3,4)", 2, 1, 1),
    ("(2,1,6)->(2,3,8,9)", 2, 1, 6),
    ("(1,3,8)->(1,4,9,12)", 1, 3, 8),
    ("(3,1,5)->(3,4,8,9)", 3, 1, 5),
    ("(3,1,3)->wait", 3, 1, 5), # skip
    ("(1,2,1)->(1,3,2,4)", 1, 2, 1),
    ("(4,2,2)->(4,6,6,8)", 4, 2, 2),
    ("(8,1,1)->no", 0, 0, 0),
]
# Automatically find ALL primitive 3-smooth rectangles A, A+B, A+C, A+B+C <= 256!
smooths = sorted({2**u * 3**v for u in range(9) for v in range(6) if 2**u * 3**v <= 256})
smooth_set = set(smooths)
found_rects = []
for A in smooths:
    for B in range(1, 256):
        if A + B not in smooth_set: continue
        for C in range(B, 256):
            if A + C in smooth_set and A + B + C in smooth_set:
                if gcd(gcd(A, B), C) == 1:
                    # Check corners span BOTH log 2 and log 3 (not just powers of 2 or 3)
                    found_rects.append((A, B, C))
print(f"Found {len(found_rects)} primitive 3-smooth rectangles up to 256: {found_rects[:15]}")

print("\n=== TESTING 2D REAL INTEGRALS (TYPE I: need E + Q < 0!) ===")
for A, B, C in found_rects[:12]:
    for r1, r2, r3, r4, rm in [
        (1, 1, 1, 1, 2), (1, 1, 1, 1, 3), (1, 1, 1, 1, 4),
        (2, 2, 2, 2, 5), (2, 1, 2, 1, 4), (1, 2, 1, 2, 4),
        (2, 2, 1, 1, 4), (1, 1, 2, 2, 4), (2, 2, 2, 2, 6),
    ]:
        rows = []
        for n in (3, 5):
            c0, c1, c2, val = eval_2d_exact(A, B, C, r1*n, r2*n, r3*n, r4*n, rm*n + 2)
            D = lcm(lcm(c0.denominator, c1.denominator), c2.denominator)
            i0, i1, i2 = int(c0 * D), int(c1 * D), int(c2 * D)
            g = gcd(gcd(abs(i0), abs(i1)), abs(i2))
            if g == 0: break
            i0 //= g; i1 //= g; i2 //= g
            err = abs(val) * Decimal(D // g)
            Q = max(abs(i0), abs(i1), abs(i2))
            if err == 0 or Q == 0: break
            rows.append((n, float(err.ln()), math.log(Q), float(abs(val).ln()), math.log(D // g)))
        if len(rows) == 2:
            dn = rows[1][0] - rows[0][0]
            logE = (rows[1][1] - rows[0][1]) / dn
            logQ = (rows[1][2] - rows[0][2]) / dn
            s = logE + logQ
            if s < 0.8:
                kap = 2 * logQ / (-s) if s < 0 else float('inf')
                print(f"({A:2d},{B:2d},{C:2d})->({A},{A+B},{A+C},{A+B+C}) r=({r1},{r2},{r3},{r4};m={rm}) | "
                      f"E={logE:+.3f} Q={logQ:+.3f} E+Q={s:+.3f} | kap={kap:6.2f}")
