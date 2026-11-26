#!/usr/bin/env python3
"""
Inspect EXACT denominators, prime factorizations, 3x3 determinants, and
asymptotics of the (-1/3, 1/3) [log(2/3), log(4/3)] Rodrigues Type II family!
"""
import math
from fractions import Fraction
from decimal import Decimal, getcontext
from math import comb, gcd, lcm

getcontext().prec = 250

def lcm_upto(N):
    r = 1
    for i in range(1, N + 1):
        r = lcm(r, i)
    return r

def compute_u_family(c, n):
    """
    Pure integer polynomial in u:
      Q_n(u) = (1/n!) * d^n/du^n [ u^n (u^2 - 1)^n ]
             = sum_{j=0}^n (-1)^(n-j) * C(n, j) * C(n + 2*j, n) * u^(2*j)
    Evaluating at u = -c (c = 3 gives log(2/3), log(4/3); try c = 2, 3, 4, ... too!):
      q_n = Q_n(-c) = sum_{j=0}^n (-1)^(n-j) * C(n, j) * C(n + 2*j, n) * c^(2*j)  (EXACT INTEGER!)
      S_n(u) = (Q_n(-c) - Q_n(u)) / (c + u)  (EXACT INTEGER POLYNOMIAL of deg 2n - 1!)
      P_plus  = int_0^1  S_n(u) du  ->  q_n * log((c+1)/c) - P_plus  = int_0^1  u^n (u^2 - 1)^n / (c + u)^{n+1} du
      P_minus = int_0^-1 S_n(u) du  ->  q_n * log((c-1)/c) - P_minus = int_0^-1 u^n (u^2 - 1)^n / (c + u)^{n+1} du
    """
    # Q_n(u) coeffs (degree 2n)
    Q = [0] * (2 * n + 1)
    for j in range(n + 1):
        Q[2 * j] = ((-1) ** (n - j)) * comb(n, j) * comb(n + 2 * j, n)
    # q_n = Q_n(-c)
    q_n = sum(Q[2 * j] * (c ** (2 * j)) for j in range(n + 1))
    # Synthetic division of N(u) = q_n - Q(u) by (u + c)
    N = [-ck for ck in Q]
    N[0] += q_n
    S = [0] * (2 * n)
    rem = N[:]
    for k in range(2 * n - 1, -1, -1):
        coef = rem[k + 1]
        S[k] = coef
        rem[k + 1] -= coef
        rem[k] -= coef * c
    assert rem[0] == 0
    P_plus = sum(Fraction(S[k], k + 1) for k in range(2 * n))
    P_minus = sum(Fraction(S[k] * ((-1) ** (k + 1)), k + 1) for k in range(2 * n))
    return q_n, P_minus, P_plus, S

print("=== EXACT ANALYSIS OF Q_n(u) = (1/n!) d^n/du^n [u^n (u^2 - 1)^n] AT c = 3 ===")
L_minus = (Decimal(2) / Decimal(3)).ln()
L_plus  = (Decimal(4) / Decimal(3)).ln()

triples = []
for n in range(1, 26):
    q, Pm, Pp, S = compute_u_family(3, n)
    D_exact = lcm(Pm.denominator, Pp.denominator)
    dn = lcm_upto(n)
    d2n = lcm_upto(2 * n)
    # Check if D_exact divides dn or d2n!
    div_dn = (dn % D_exact == 0)
    div_d2n = (d2n % D_exact == 0)
    # Exact error using d2n AND using D_exact:
    e_m = abs(Decimal(q) * L_minus - Decimal(Pm.numerator) / Decimal(Pm.denominator))
    e_p = abs(Decimal(q) * L_plus  - Decimal(Pp.numerator) / Decimal(Pp.denominator))
    qi, pmi, ppi = q * D_exact, int(Pm * D_exact), int(Pp * D_exact)
    triples.append((n, qi, pmi, ppi, q, Pm, Pp, e_m, e_p, D_exact, dn, d2n))
    if n <= 15 or n in (20, 25):
        print(f"n={n:2d} | log|q|={math.log(abs(q)):6.2f} | log|em|={float(e_m.ln()):7.2f} log|ep|={float(e_p.ln()):7.2f} "
              f"| log(D_ex)={math.log(D_exact):6.2f} log(dn)={math.log(dn):6.2f} log(d2n)={math.log(d2n):6.2f} "
              f"| D|dn:{str(div_dn):5s} D|d2n:{str(div_d2n):5s} | log(D_ex*em)={math.log(D_exact)+float(e_m.ln()):+6.2f}")

print("\n=== CHECK RATIO log(D_exact) / n and log(D_exact * em) / n for n = 10..25 ===")
for n, qi, pmi, ppi, q, Pm, Pp, em, ep, Dex, dn, d2n in triples[9:]:
    r_D = math.log(Dex) / n
    r_em = float(em.ln()) / n
    r_q = math.log(abs(q)) / n
    r_E = r_D + r_em
    r_Q = r_D + r_q
    kap = r_Q / (-r_E) if r_E < 0 else float('inf')
    print(f"n={n:2d}: log(Dex)/n={r_D:.4f} (dn/n={math.log(dn)/n:.4f}, d2n/n={math.log(d2n)/n:.4f}) | "
          f"log(em)/n={r_em:.4f} | E/n={r_E:+.4f} Q/n={r_Q:+.4f} | kap={kap:.3f}")

print("\n=== CHECK 3x3 DETERMINANTS of (q_n, P_minus_n, P_plus_n) ===")
for i in range(len(triples) - 2):
    n0, q0, m0, p0, *_ = triples[i]
    n1, q1, m1, p1, *_ = triples[i+1]
    n2, q2, m2, p2, *_ = triples[i+2]
    det = q0*(m1*p2 - m2*p1) - m0*(q1*p2 - q2*p1) + p0*(q1*m2 - q2*m1)
    print(f"det(n={n0},{n1},{n2}) != 0 : {det != 0}")
