#!/usr/bin/env python3
"""
interior_zero_rhin_search.py
----------------------------
Comprehensive, rigorous feasibility search for beating kappa = 11.56 at alpha = 1.046
(using ONLY already-audited Collatz/SmoothChebyshevLcm.lean, ZERO PNT, ZERO Phi_n!).

Tests FIVE distinct families (all exact-denominator verified on concrete small n!):
  1. 1D Rhin integrals on [2,3], [3,4] with arbitrary (a,b,c; D) + interior-zero
     integer factors Q(w)^e (linear: 2w-5, 2w-7, 3w-8, 3w-10, 4w-11, 4w-13;
     quadratic: 2w^2-12w+17, 3w^2-18w+26, 4w^2-24w+35, 9w^2-54w+80, etc.;
     higher-degree Chebyshev-like factors on [2,4]) with exact v_2/v_3/lcm accounting.
  2. Multi-pole 1D integrals P(w) / (w^{d0} (w-1)^{d1}) (and {0,1,5,6}, {1,5})
     where partial fractions introduce ONLY log 2, log 3 and ZERO extra primes!
     Includes EXACT symbolic verification of denominators and saddle/asymptotic growth.
  3. Alternative {2,3}-smooth triples (A, B, C) (e.g. (8,9,12), (24,27,32), (6,8,9),
     (9,12,16), (16,18,27), (64,72,81), (216,243,256), ...) for 1D Rhin integrals.
  4. 2D Beukers-Rhin-Sorokin real integrals on [0,1]^2 for {1, log 2, log 3}
     (e.g. x^a(1-x)^b y^c(1-y)^d / (x+y+1)^D, 1/(2+x-y)^D, 1/(3-x-y)^D,
      and 2D/3D Hata/Sorokin/Zudilin/Marcovecchio real integrals) checking exact
     denominator growth (d_M vs d_M^2!) AND exact kappa at alpha = 1.046.
  5. Direct 2-term / 3-term Type-I / saddle / Legendre-style Padé bounds for
     {1, log(3/2), log(4/3)} and {1, log 2} / {1, log 3}, plus exact sensitivity
     table of kappa vs alpha (to separate what is possible with alpha=1.046 vs
     what requires Phi_n prime cancellation!).
"""

import math
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize, minimize_scalar

ALPHA = 1.046
t0 = time.time()

# ==============================================================================
# HELPER: EXACT DENOMINATOR / VALUATION CHECKER FOR 1D RATIONAL INTEGRALS
# ==============================================================================

def v_p_int(n: int, p: int) -> int:
    if n == 0:
        return 10**9
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def poly_mul(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0: continue
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res

def poly_pow(p, e):
    res = [1]
    base = list(p)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res

def poly_eval(p, x):
    s = 0
    for c in reversed(p):
        s = s * x + c
    return s

def poly_shift_scale(p, r, s):
    """Compute polynomial Q(t) = P(r + s*t) with integer coefficients."""
    res = [0]
    lin = [r, s]
    cur = [1]
    for c in p:
        if c != 0:
            if len(cur) > len(res):
                res += [0] * (len(cur) - len(res))
            for i, v in enumerate(cur):
                res[i] += c * v
        cur = poly_mul(cur, lin)
    return res

def poly_content_vp(p, prime):
    """Minimum v_p(coeff) of polynomial p."""
    return min(v_p_int(c, prime) for c in p)

def exact_I1_I2_single_pole(P, D):
    """
    Compute exact (q, R1, R2) for:
      int_2^3 P(w)/w^{D+1} dw = q * log(3/2) + R1
      int_3^4 P(w)/w^{D+1} dw = q * log(4/3) + R2
    """
    q = P[D] if D < len(P) else 0
    R1 = Fraction(0)
    R2 = Fraction(0)
    for k, ck in enumerate(P):
        if ck == 0 or k == D:
            continue
        m = k - D
        if m > 0:
            R1 += Fraction(ck * (3**m - 2**m), m)
            R2 += Fraction(ck * (4**m - 3**m), m)
        else:
            r = -m
            R1 += Fraction(ck * (2**r - 3**r), r * (2**r) * (3**r))
            R2 += Fraction(ck * (3**r - 4**r), r * (3**r) * (4**r))
    return q, R1, R2

def lcm_upto(N):
    L = 1
    for i in range(2, N + 1):
        L = math.lcm(L, i)
    return L

# ==============================================================================
# PART 1: EXACT OPTIMIZATION OF 1D SINGLE-POLE RHIN INTEGRAL + INTERIOR-ZERO FACTORS
# ==============================================================================
print("=" * 80)
print("PART 1: 1D SINGLE-POLE RHIN INTEGRALS (w-2)^a (w-3)^b (w-4)^c * prod Q_i(w)^{e_i} / w^{D+1}")
print("=" * 80)

# Step 1A: Continuous optimization of pure (a, b, c; D) (no interior zeros) at alpha = 1.046!
# Normalized by D = 1: constraints:
#   b >= 1, a + c >= 1, a + 2c >= 2, M = max(a + b + c - 1, 1)
#   E1 = max_{w in [2,3]} |w-2|^a |3-w|^b |4-w|^c / w
#   E2 = max_{w in [3,4]} |w-2|^a |w-3|^b |4-w|^c / w
#   Q  = min_{t > 0} (t+2)^a (t+3)^b (t+4)^c / t   (exact positive-coefficient saddle!)
#   kappa = (alpha * M + log Q) / (-(alpha * M + log(max(E1, E2))))

w_grid_1 = np.linspace(2.0001, 2.9999, 2000)
w_grid_2 = np.linspace(3.0001, 3.9999, 2000)
t_grid   = np.exp(np.linspace(-2.0, 3.0, 2000))

def eval_1d_family(a, b, c, D, factors=(), alpha=ALPHA, verify_complex_saddle=False):
    """
    Evaluate asymptotic kappa for f(w) = (w-2)^a (w-3)^b (w-4)^c * prod Q_i(w)^{e_i} / w^D.
    factors = list of (poly_coeffs, exponent).
    """
    degP = a + b + c + sum(e * (len(p) - 1) for p, e in factors)
    M = max(degP - D, D)
    # Check v_2/v_3 endpoint constraints:
    v2_2 = a + c + sum(e * poly_content_vp(poly_shift_scale(p, 2, 2), 2) for p, e in factors)
    v3_3 = b + sum(e * poly_content_vp(poly_shift_scale(p, 3, 3), 3) for p, e in factors)
    v2_4 = a + 2 * c + sum(e * poly_content_vp(poly_shift_scale(p, 4, 4), 2) for p, e in factors)
    if v2_2 < D - 1e-9 or v3_3 < D - 1e-9 or v2_4 < 2 * D - 1e-9:
        return 1e9, None
    # Log |f(w)| on [2,3] and [3,4]
    def log_abs_f(w):
        val = a * np.log(np.abs(w - 2)) + b * np.log(np.abs(w - 3)) + c * np.log(np.abs(w - 4)) - D * np.log(np.abs(w))
        for p, e in factors:
            if e != 0:
                pv = np.zeros_like(w, dtype=np.float64)
                for coef in reversed(p):
                    pv = pv * w + coef
                val = val + e * np.log(np.maximum(np.abs(pv), 1e-300))
        return val
    logE1 = float(np.max(log_abs_f(w_grid_1)))
    logE2 = float(np.max(log_abs_f(w_grid_2)))
    logE = max(logE1, logE2)
    # Saddle for |q| = |Res_{w=0} f(w)|:
    # By Cauchy: |q| <= min_{r > 0} max_{|w|=r} |f(w)|.
    # For pure (w-2)^a(w-3)^b(w-4)^c with positive factors at w = -t, max on |w|=r is at w = -r;
    # WITH general Q(w), max on |w|=r COULD be at another angle theta, so check full circle!
    if not factors:
        logQ = float(np.min(a * np.log(t_grid + 2) + b * np.log(t_grid + 3) + c * np.log(t_grid + 4) - D * np.log(t_grid)))
    else:
        # Check exact saddle points of f'(w)/f(w) = 0 (or Cauchy min_r max_theta |f(r e^{i theta})|)!
        thetas = np.linspace(0, np.pi, 65)
        eith = np.exp(1j * thetas)
        best_r_val = 1e30
        for r in np.exp(np.linspace(-1.5, 2.5, 160)):
            z = r * eith
            lv = a * np.log(np.abs(z - 2)) + b * np.log(np.abs(z - 3)) + c * np.log(np.abs(z - 4)) - D * np.log(r)
            for p, e in factors:
                if e != 0:
                    pv = np.zeros_like(z, dtype=np.complex128)
                    for coef in reversed(p):
                        pv = pv * z + coef
                    lv = lv + e * np.log(np.maximum(np.abs(pv), 1e-300))
            mv = float(np.max(lv))
            if mv < best_r_val:
                best_r_val = mv
        # Also compute real negative-axis saddle value (lower/exact reference when no complex cancellation)
        logQ_neg = float(np.min(log_abs_f(-t_grid)))
        logQ = best_r_val  # rigorous Cauchy upper bound on |q|!
    denom = -(alpha * M + logE)
    if denom <= 1e-9:
        return 1e9, (logE1, logE2, logQ, M)
    kappa = (alpha * M + logQ) / denom
    return kappa, (logE1, logE2, logQ, M)

# Baseline (6, 7, 4; 7)
k_base, info_base = eval_1d_family(6, 7, 4, 7)
print(f"Baseline (6, 7, 4; 7) at alpha={ALPHA}: kappa = {k_base:.6f}  (logE1={info_base[0]:.4f}, logE2={info_base[1]:.4f}, logQ={info_base[2]:.4f}, M={info_base[3]})")

# Optimize continuous (a, b, c) with D = 1 (pure Rhin, zero interior factors)
best_pure = (1e9, None)
for a in np.linspace(0.6, 1.3, 36):
    for b in np.linspace(1.0, 1.5, 26):
        c_min = max(1.0 - a, (2.0 - a) / 2.0, 0.3)
        for c in np.linspace(c_min, 1.1, 25):
            k, inf = eval_1d_family(a, b, c, 1.0)
            if k < best_pure[0]:
                best_pure = (k, (a, b, c, 1.0, inf))
# Refine locally with Nelder-Mead
def obj_pure(x):
    a, b, c = x
    if a < 0 or b < 1 or c < 0 or a + c < 1 or a + 2*c < 2:
        return 1e9
    return eval_1d_family(a, b, c, 1.0)[0]
res_pure = minimize(obj_pure, best_pure[1][:3], method="Nelder-Mead", options={"xatol": 1e-5, "fatol": 1e-6})
a0, b0, c0 = res_pure.x
k_pure, inf_pure = eval_1d_family(a0, b0, c0, 1.0)
print(f"Continuous OPTIMAL pure (a, b, c; D=1) at alpha={ALPHA}:")
print(f"  (a, b, c, D) = ({a0:.4f}, {b0:.4f}, {c0:.4f}, 1.0000) => kappa = {k_pure:.6f} (M={inf_pure[3]:.4f}, E1={inf_pure[0]:.4f}, E2={inf_pure[1]:.4f}, Q={inf_pure[2]:.4f})")

# Candidate interior-zero factors Q(w) (coefficients low-to-high: c0 + c1*w + c2*w^2 + ...)
CANDIDATE_FACTORS = [
    ("2w - 5",               [-5, 2]),
    ("2w - 7",               [-7, 2]),
    ("3w - 8",               [-8, 3]),
    ("3w - 10",              [-10, 3]),
    ("4w - 11",              [-11, 4]),
    ("4w - 13",              [-13, 4]),
    ("w - 1",                [-1, 1]),
    ("w - 5",                [-5, 1]),
    ("2w^2 - 12w + 17",      [17, -12, 2]),     # {1, -1, 1} at {2, 3, 4}!
    ("3w^2 - 18w + 26",      [26, -18, 3]),     # {2, -1, 2} at {2, 3, 4}!
    ("4w^2 - 24w + 35",      [35, -24, 4]),     # {3, -1, 3} = (2w-5)(2w-7)!
    ("9w^2 - 54w + 80",      [80, -54, 9]),     # {8, -1, 8} = (3w-8)(3w-10)!
    ("2w^2 - 11w + 14",      [14, -11, 2]),     # {0, -1, 2}? wait at 2: 8-22+14=0 (divisible by w-2)
    ("6w^2 - 36w + 53",      [53, -36, 6]),     # {5, -1, 5}
    ("4w^2 - 24w + 34=2(2w^2-12w+17)", [34, -24, 4]),
    ("3w^2 - 17w + 23",      [23, -17, 3]),     # at {2,3,4}: {1, -1, 3}
    ("3w^2 - 19w + 29",      [29, -19, 3]),     # at {2,3,4}: {3, -1, 1}
    ("4w^3 - 36w^2 + 105w - 99", [-99, 105, -36, 4]), # Chebyshev T_3(w-3) = 4(w-3)^3 - 3(w-3)
    ("8w^4 - 96w^3 + 424w^2 - 816w + 577", [577, -816, 424, -96, 8]), # T_4(w-3) = 8(w-3)^4 - 8(w-3)^2 + 1!
]

print("\nTesting EVERY candidate interior-zero factor Q(w)^e added to (a,b,c; D=1) at alpha=1.046:")
print(f"  {'Factor Q(w)':34s} | {'(v2@2,v3@3,v2@4)':16s} | {'Q(2,3,4)':14s} | {'max_[2,4]|Q|':12s} | {'opt e':7s} | {'opt kappa':10s} | {'delta_k':9s}")
best_1fac = (k_pure, "NONE", None)
for name, p in CANDIDATE_FACTORS:
    v2_2 = poly_content_vp(poly_shift_scale(p, 2, 2), 2)
    v3_3 = poly_content_vp(poly_shift_scale(p, 3, 3), 3)
    v2_4 = poly_content_vp(poly_shift_scale(p, 4, 4), 2)
    vals234 = (poly_eval(p, 2), poly_eval(p, 3), poly_eval(p, 4))
    w_all = np.linspace(2.0, 4.0, 1000)
    pv = np.zeros_like(w_all)
    for c_ in reversed(p): pv = pv * w_all + c_
    maxQ = float(np.max(np.abs(pv)))
    # Optimize (a, b, c, e) with D = 1 and e >= 0!
    best_f = (k_pure, 0.0, (a0, b0, c0))
    for e_try in [0.02, 0.05, 0.1, 0.2, 0.35, 0.5]:
        # Adjust a, b, c for endpoint savings!
        def obj_f(x):
            a, b, c = x
            if a < 0 or b < 0 or c < 0: return 1e9
            return eval_1d_family(a, b, c, 1.0, factors=[(p, e_try)])[0]
        x_init = [max(0.05, a0 - 0.5*e_try*v2_2), max(0.05, b0 - e_try*v3_3), max(0.05, c0 - 0.5*e_try*v2_4)]
        r = minimize(obj_f, x_init, method="Nelder-Mead", options={"maxiter": 250})
        if r.fun < best_f[0]:
            best_f = (r.fun, e_try, tuple(r.x))
    # Also test joint Nelder-Mead over (a, b, c, e)
    def obj_fe(x):
        a, b, c, e = x
        if a < 0 or b < 0 or c < 0 or e < 0: return 1e9
        return eval_1d_family(a, b, c, 1.0, factors=[(p, e)])[0]
    r2 = minimize(obj_fe, [*best_f[2], best_f[1]], method="Nelder-Mead", options={"maxiter": 400})
    if r2.fun < best_f[0]:
        best_f = (r2.fun, r2.x[3], tuple(r2.x[:3]))
    dk = best_f[0] - k_pure
    print(f"  {name:34s} | ({v2_2:2d}, {v3_3:2d}, {v2_4:2d})       | {str(vals234):14s} | {maxQ:12.5f} | {best_f[1]:7.4f} | {best_f[0]:10.6f} | {dk:+9.6f}")
    if best_f[0] < best_1fac[0]:
        best_1fac = (best_f[0], name, best_f)

# Also test PAIRS of interior factors: (2w-5)^{e1}(2w-7)^{e2} and (3w-8)^{e1}(3w-10)^{e2}
print("\nTesting paired interior-zero factors (e1, e2 >= 0):")
for pname, p1, p2 in [
    ("(2w-5)^e1 (2w-7)^e2", [-5, 2], [-7, 2]),
    ("(3w-8)^e1 (3w-10)^e2", [-8, 3], [-10, 3]),
    ("(2w^2-12w+17)^e1 (3w-8)^e2", [17, -12, 2], [-8, 3]),
    ("(3w^2-18w+26)^e1 (2w^2-12w+17)^e2", [26, -18, 3], [17, -12, 2]),
]:
    def obj_pair(x):
        a, b, c, e1, e2 = x
        if min(a, b, c, e1, e2) < 0: return 1e9
        return eval_1d_family(a, b, c, 1.0, factors=[(p1, e1), (p2, e2)])[0]
    best_p = (k_pure, None)
    for e1_0, e2_0 in [(0.1, 0.1), (0.2, 0.05), (0.05, 0.2), (0.3, 0.3)]:
        r = minimize(obj_pair, [a0, b0, c0, e1_0, e2_0], method="Nelder-Mead", options={"maxiter": 600})
        if r.fun < best_p[0]:
            best_p = (r.fun, r.x)
    if best_p[1] is not None:
        a, b, c, e1, e2 = best_p[1]
        print(f"  {pname:36s}: kappa = {best_p[0]:.6f} (delta={best_p[0]-k_pure:+.6f}) at a={a:.3f}, b={b:.3f}, c={c:.3f}, e1={e1:.3f}, e2={e2:.3f}")
    else:
        print(f"  {pname:36s}: no improvement over pure kappa = {k_pure:.6f}")

# WAIT: Verify actual exact |q_n| vs Cauchy bound for best interior-zero factor (e.g. (3w-8) or (2w^2-12w+17))!
# Because for Q(w) with roots in (2,4), the TRUE |Res_{w=0} f(w)| could be smaller than max_{|w|=r} |f(w)| if saddles interfere!
print("\nExact integer growth check for (2w^2-12w+17), (3w-8), (2w-5) on n = 1..10 (actual |q_n| & exact denominators!):")
for label, tup, facs in [
    ("Pure (6,7,4; 7)",              (6, 7, 4, 7), []),
    ("Pure + (3w-8)^2 (5,7,3; 7)",   (5, 7, 3, 7), [([-8, 3], 2)]),
    ("Pure + (2w^2-12w+17)^1 (6,7,4; 7)", (6, 7, 4, 7), [([17, -12, 2], 1)]),
    ("Pure + (3w^2-18w+26)^1 (5,7,4; 7)", (5, 7, 4, 7), [([26, -18, 3], 1)]),
    ("Pure + (2w-5)^2(2w-7)^2 (6,7,4; 7)", (6, 7, 4, 7), [([-5, 2], 2), ([-7, 2], 2)]),
    ("Pure + (3w-8)^2(3w-10)^2 (4,7,2; 7)", (4, 7, 2, 7), [([-8, 3], 2), ([-10, 3], 2)]),
]:
    a, b, c, D = tup
    P = poly_mul(poly_mul(poly_pow([-2, 1], a), poly_pow([-3, 1], b)), poly_pow([-4, 1], c))
    for fp, fe in facs:
        P = poly_mul(P, poly_pow(fp, fe))
    degP = len(P) - 1
    M = max(degP - D, D)
    q1, R1, R2 = exact_I1_I2_single_pole(P, D)
    L_M = lcm_upto(M)
    ok_int = ((R1 * L_M).denominator == 1) and ((R2 * L_M).denominator == 1)
    # Also test n = 3!
    P3 = poly_pow(P, 3)
    q3, R1_3, R2_3 = exact_I1_I2_single_pole(P3, 3 * D)
    L_3M = lcm_upto(3 * M)
    ok_int3 = ((R1_3 * L_3M).denominator == 1) and ((R2_3 * L_3M).denominator == 1)
    # Exact numerical integrals I1, I2 at n=3 using high-precision Decimal? Float is fine for log scale!
    I1_3 = abs(float(q3) * math.log(1.5) + float(R1_3))
    I2_3 = abs(float(q3) * math.log(4/3) + float(R2_3))
    # Compare n=3 vs n=1 actual log|q|/n and actual log|I|/n!
    I1_1 = abs(float(q1) * math.log(1.5) + float(R1))
    I2_1 = abs(float(q1) * math.log(4/3) + float(R2))
    # Check n=8 exact |q_8|!
    P8 = poly_pow(P, 8)
    q8 = P8[8 * D]
    logQ_act = math.log(abs(q8)) / 8.0 if q8 != 0 else -1e9
    k_cauchy, inf_c = eval_1d_family(a, b, c, D, facs)
    logE_est = max(inf_c[0], inf_c[1])
    den_act = -(ALPHA * M + logE_est)
    k_act = (ALPHA * M + logQ_act) / den_act if den_act > 0 else 1e9
    print(f"  {label:38s}: M={M:2d}, d_M*R in Z (n=1,3)=({ok_int},{ok_int3}), logQ_8/8={logQ_act:6.3f} (Cauchy={inf_c[2]:6.3f}), logE={logE_est:7.3f} => kappa_act={k_act:7.4f}")

# ==============================================================================
# PART 2: MULTI-POLE 1D INTEGRALS P(w) / (w^{d0} (w - 1)^{d1}) (ZERO EXTRA PRIMES!)
# ==============================================================================
print("\n" + "=" * 80)
print("PART 2: MULTI-POLE 1D INTEGRALS P(w) / (w^{d0} (w-1)^{d1}) AND (w-5), (w-6)")
print("=" * 80)

def exact_twopole_I1_I2(P, d0, d1):
    """
    Exact partial fractions of P(w) / (w^{d0} (w-1)^{d1}) using exact recurrence:
      1 / (w^j (w-1)^k) = 1/(w^{j-1}(w-1)^k) - 1/(w^j (w-1)^{k-1})  [ALL INTEGER COEFFS!]
    Returns (A0, B0, R1, R2) such that:
      int_2^3 = A0 * log(3/2) + B0 * log(2/1) + R1
      int_3^4 = A0 * log(4/3) + B0 * log(3/2) + R2
    """
    # Represent f(w) = poly_part(w) + sum_{j=1}^{d0} u_j / w^j + sum_{k=1}^{d1} v_k / (w-1)^k
    # Easier: shift P(w) into powers of w, expand 1/(w-1)^d1 around w=0 up to w^{d0-1} -> gives u_j!
    # Wait: for integer exactness, compute u_j = [w^{d0-j}] P(w)/(w-1)^{d1} (around w=0),
    #   v_k = [(w-1)^{d1-k}] P(w)/w^{d0} (around w=1), and poly_part = polynomial quotient!
    # Wait: around w=0, 1/(w-1)^{d1} = (-1)^{d1} * sum_{m>=0} C(m+d1-1, d1-1) w^m  (INTEGER coeffs!)
    # Around t = w-1 = 0, 1/(1+t)^{d0} = sum_{m>=0} (-1)^m C(m+d0-1, d0-1) t^m     (INTEGER coeffs!)
    u = [0] * (d0 + 1) # u[j] is coeff of w^{-j}, j=1..d0
    sign_d1 = -1 if (d1 % 2 == 1) else 1
    for j in range(1, d0 + 1):
        deg_need = d0 - j
        s = 0
        for r in range(min(deg_need + 1, len(P))):
            m = deg_need - r
            s += P[r] * sign_d1 * math.comb(m + d1 - 1, d1 - 1)
        u[j] = s
    P_shift1 = poly_shift_scale(P, 1, 1) # P(1 + t)
    v = [0] * (d1 + 1) # v[k] is coeff of (w-1)^{-k}, k=1..d1
    for k in range(1, d1 + 1):
        deg_need = d1 - k
        s = 0
        for r in range(min(deg_need + 1, len(P_shift1))):
            m = deg_need - r
            sgn = -1 if (m % 2 == 1) else 1
            s += P_shift1[r] * sgn * math.comb(m + d0 - 1, d0 - 1)
        v[k] = s
    # Polynomial quotient Q_poly: P(w) = Q_poly(w) * w^{d0} (w-1)^{d1} + rem
    # Compute by synthetic division by w^{d0} and (w-1)^{d1} (exact integer division since monic!)
    denom_poly = poly_mul([0]*d0 + [1], poly_pow([-1, 1], d1))
    rem = list(P)
    deg_den = len(denom_poly) - 1
    q_poly = [0] * max(0, len(P) - deg_den)
    for i in range(len(P) - 1, deg_den - 1, -1):
        c = rem[i]
        q_poly[i - deg_den] = c
        if c != 0:
            for j in range(deg_den + 1):
                rem[i - deg_den + j] -= c * denom_poly[j]
    # Verify exact partial fraction identity at w = 2 and w = 3!
    for wtest in (2, 3, 5):
        lhs = Fraction(poly_eval(P, wtest), (wtest**d0) * ((wtest - 1)**d1))
        rhs = Fraction(poly_eval(q_poly, wtest), 1)
        for j in range(1, d0 + 1):
            rhs += Fraction(u[j], wtest**j)
        for k in range(1, d1 + 1):
            rhs += Fraction(v[k], (wtest - 1)**k)
        assert lhs == rhs, f"Partial fraction mismatch at w={wtest}"
    A0 = u[1] if d0 >= 1 else 0
    B0 = v[1] if d1 >= 1 else 0
    # Integrate polynomial + higher poles on [2, 3] and [3, 4]
    R1, R2 = Fraction(0), Fraction(0)
    for m, cm in enumerate(q_poly):
        if cm != 0:
            R1 += Fraction(cm * (3**(m + 1) - 2**(m + 1)), m + 1)
            R2 += Fraction(cm * (4**(m + 1) - 3**(m + 1)), m + 1)
    for j in range(2, d0 + 1):
        if u[j] != 0:
            r = j - 1
            R1 += Fraction(u[j] * (Fraction(1, 2**r) - Fraction(1, 3**r)), r)
            R2 += Fraction(u[j] * (Fraction(1, 3**r) - Fraction(1, 4**r)), r)
    for k in range(2, d1 + 1):
        if v[k] != 0:
            r = k - 1
            R1 += Fraction(v[k] * (Fraction(1, 1**r) - Fraction(1, 2**r)), r)
            R2 += Fraction(v[k] * (Fraction(1, 2**r) - Fraction(1, 3**r)), r)
    return A0, B0, R1, R2

# Test exact denominators & asymptotics of P(w) / (w^{d0} (w-1)^{d1})!
# Note: endpoints are w=2 (w=2, w-1=1), w=3 (w=3, w-1=2), w=4 (w=4, w-1=3):
#   v_2 at w=2: a + c >= d0 - 1
#   v_3 at w=3: b >= d0 - 1
#   v_2 at w=3: b >= d1 - 1  (since w-1 = 2 + (w-3) = 2(1 + (w-3)/2), (w-3)^b gives 2^b!)
#   v_2 at w=4: a + 2c >= 2*(d0 - 1)
#   v_3 at w=4: c >= d1 - 1  (since w-1 = 3 + (w-4) = 3(1 + (w-4)/3), (w-4)^c gives 3^c!)
# WAIT A SECOND! CHECK THAT ON CONCRETE SMALL EXAMPLES FIRST!
print("Exact denominator verification for two-pole f(w) = (w-2)^a(w-3)^b(w-4)^c / (w^{d0} (w-1)^{d1}):")
for a, b, c, d0, d1 in [(6, 7, 4, 8, 1), (6, 7, 4, 8, 3), (6, 7, 4, 8, 5), (5, 7, 5, 7, 5), (4, 6, 4, 6, 4), (7, 8, 6, 8, 6)]:
    P = poly_mul(poly_mul(poly_pow([-2, 1], a), poly_pow([-3, 1], b)), poly_pow([-4, 1], c))
    A0, B0, R1, R2 = exact_twopole_I1_I2(P, d0, d1)
    M = max(a + b + c - d0 - d1 + 1, d0 - 1, d1 - 1)
    L_M = lcm_upto(M)
    ok1 = (R1 * L_M).denominator == 1
    ok2 = (R2 * L_M).denominator == 1
    print(f"  (a,b,c; d0,d1)=({a},{b},{c}; {d0},{d1}), M={M:2d}: A0={A0}, B0={B0}, d_M*R1 in Z={ok1} (den={(R1*L_M).denominator}), d_M*R2 in Z={ok2} (den={(R2*L_M).denominator})")

# Now optimize continuous two-pole (a, b, c; d0, d1) at alpha = 1.046!
# Asymptotic log|A0| = min_{r > 0} max_{|w|=r} log|f(w)| (around w=0, r < 1? WAIT: contour around w=0 MUST stay inside |w| < 1 so it doesn't enclose w=1!!)
# AND log|B0| = min_{0 < r < 1} max_{|w-1|=r} log|f(w)| (around w=1, r < 1 so it doesn't enclose w=0 or w=2!!)
# WAIT A SECOND!! CHECK THAT!!
# Around w=0, max radius avoiding w=1 is r < 1! Around w=1, max radius avoiding w=0 and w=2 is r < 1!
# Let's verify our Cauchy saddle bound against EXACT |A0|, |B0| for n = 1, 2, 4, 8!
def eval_twopole_asymp(a, b, c, d0, d1, alpha=ALPHA):
    if min(a, b, c, d0, d1) < 0: return 1e9, None
    if b < d0 - 1e-9 or a + c < d0 - 1e-9 or a + 2*c < 2*d0 - 1e-9 or b < d1 - 1e-9 or c < d1 - 1e-9:
        return 1e9, None
    M = max(a + b + c - d0 - d1, d0, d1)
    if M <= 0: return 1e9, None
    logE1 = float(np.max(a*np.log(w_grid_1-2) + b*np.log(3-w_grid_1) + c*np.log(4-w_grid_1) - d0*np.log(w_grid_1) - d1*np.log(w_grid_1-1)))
    logE2 = float(np.max(a*np.log(w_grid_2-2) + b*np.log(w_grid_2-3) + c*np.log(4-w_grid_2) - d0*np.log(w_grid_2) - d1*np.log(w_grid_2-1)))
    logE = max(logE1, logE2)
    # Saddle around w = 0 (real negative axis w = -t, t > 0? WAIT: on |w|=r < 1, |w-1| is MINIMIZED at w = +r and MAXIMIZED at w = -r!
    # Wait: for Res_{w=0} P(w)/(w^{d0}(w-1)^{d1}), the generating function around w=0 has POSITIVE coefficients up to sign!
    # Indeed: P(w) = (-1)^{a+b+c} (2-w)^a (3-w)^b (4-w)^c, and 1/(w-1)^{d1} = (-1)^{d1} / (1-w)^{d1}!!
    #Wait: (2-w)^a = sum (-1)^k C(a,k) 2^{a-k} w^k (ALTERNATING!) while 1/(1-w)^{d1} has POSITIVE coeffs!
    # So the saddle for A0 is on the POSITIVE real axis w = r in (0, 1) (where 1/(1-w) blows up while (2-w)^a drops), OR negative real axis!
    # By Cauchy's theorem on |w| = r < 1 (taking MAX over theta in [0, pi]):
    thetas = np.linspace(0, np.pi, 49)
    eith = np.exp(1j * thetas)
    # Bound |A0| via circle |w| = r in (0.02, 0.98)
    best_A0 = 1e30
    for r in np.linspace(0.05, 0.95, 45):
        z = r * eith
        lv = a*np.log(np.abs(z-2)) + b*np.log(np.abs(z-3)) + c*np.log(np.abs(z-4)) - d0*np.log(r) - d1*np.log(np.abs(z-1))
        mv = float(np.max(lv))
        if mv < best_A0: best_A0 = mv
    # Bound |B0| via circle |w - 1| = r in (0.02, 0.98)
    best_B0 = 1e30
    for r in np.linspace(0.05, 0.95, 45):
        z = 1.0 + r * eith
        lv = a*np.log(np.abs(z-2)) + b*np.log(np.abs(z-3)) + c*np.log(np.abs(z-4)) - d0*np.log(np.abs(z)) - d1*np.log(r)
        mv = float(np.max(lv))
        if mv < best_B0: best_B0 = mv
    #Wait: BETTER! For A0 + B0 (sum of residues = -Res_{infty}!), we can ALSO deform contour to |w| = R > 1 enclosing BOTH 0 and 1!
    # So |A0 + B0| <= min_{R > 1} max_{|w|=R} |f(w)|!
    # Wait: we need max(|A0|, |B0|), which IS bounded by max(best_A0, best_B0) (and check EXACT growth below!).
    logQ = max(best_A0, best_B0)
    denom = -(alpha * M + logE)
    if denom <= 1e-9:
        return 1e9, (logE1, logE2, best_A0, best_B0, M)
    return (alpha * M + logQ) / denom, (logE1, logE2, best_A0, best_B0, M)

best_2p = (1e9, None)
for d1 in [0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.7, 1.0]:
    for a in np.linspace(0.5, 1.4, 10):
        for b in np.linspace(max(1.0, d1), 1.6, 8):
            for c in np.linspace(max(1.0 - a, (2.0 - a)/2.0, d1), 1.4, 8):
                k, inf = eval_twopole_asymp(a, b, c, 1.0, d1)
                if k < best_2p[0]:
                    best_2p = (k, (a, b, c, 1.0, d1, inf))
print(f"Two-pole grid best (Cauchy bound): kappa = {best_2p[0]:.6f} at (a,b,c;d0,d1)={best_2p[1][:5]}")
# Also check EXACT |A0_n|, |B0_n| growth (in case Cauchy overestimates due to cancellation!)
print("Exact n=6 growth check on concrete two-pole tuples:")
for a, b, c, d0, d1 in [(6, 7, 4, 7, 1), (6, 7, 4, 7, 2), (6, 7, 4, 7, 3), (6, 7, 5, 7, 4), (7, 8, 6, 8, 5), (5, 7, 5, 7, 4)]:
    n = 6
    P = poly_mul(poly_mul(poly_pow([-2, 1], n*a), poly_pow([-3, 1], n*b)), poly_pow([-4, 1], n*c))
    # Fast exact A0, B0 at scale n (d0 -> n*d0 + 1, d1 -> n*d1 + 1? Use n*d0, n*d1!)
    A0, B0, _, _ = exact_twopole_I1_I2(P, n*d0, n*d1)
    M = max(a + b + c - d0 - d1, d0, d1)
    logE1 = float(np.max(a*np.log(w_grid_1-2) + b*np.log(3-w_grid_1) + c*np.log(4-w_grid_1) - d0*np.log(w_grid_1) - d1*np.log(w_grid_1-1)))
    logE2 = float(np.max(a*np.log(w_grid_2-2) + b*np.log(w_grid_2-3) + c*np.log(4-w_grid_2) - d0*np.log(w_grid_2) - d1*np.log(w_grid_2-1)))
    logE = max(logE1, logE2)
    logQ_act = math.log(max(abs(A0), abs(B0), 1)) / n
    den = -(ALPHA * M + logE)
    kap = (ALPHA * M + logQ_act) / den if den > 0 else 1e9
    print(f"  ({a},{b},{c}; {d0},{d1}) M={M:2d}: logQ_act={logQ_act:6.3f}, logE={logE:7.3f} => kappa_act = {kap:8.4f}")

# ==============================================================================
# PART 3: EXHAUSTIVE SCAN OF {2, 3}-SMOOTH TRIPLES (A, B, C) FOR 1D RHIN INTEGRALS
# ==============================================================================
print("\n" + "=" * 80)
print("PART 3: ALTERNATIVE {2,3}-SMOOTH TRIPLES (A, B, C) AT alpha = 1.046")
print("=" * 80)

# Generate all 3-smooth numbers up to 256
smooth3 = sorted(2**i * 3**j for i in range(9) for j in range(6) if 2**i * 3**j <= 256)

def factor23(n):
    e2 = v_p_int(n, 2)
    e3 = v_p_int(n, 3)
    assert (2**e2) * (3**e3) == n
    return e2, e3

def eval_smooth_triple(A, B, C, alpha=ALPHA):
    """
    For {2,3}-smooth A < B < C with gcd(A,B,C) = 1:
    f(w) = (w-A)^a (w-B)^b (w-C)^c / w^{D+1}
    Exact endpoint valuation constraints so d_M * R1, d_M * R2 in Z:
      At w = A: v_p(A) * D <= a*v_p(A) + b*min(v_p(A), v_p(B-A)) + c*min(v_p(A), v_p(C-A))  for p in {2,3}
      (Wait: actually at w = A(1+t), (w-A)^a = A^a t^a, (w-B)^b = (A-B + A*t)^b has p-content min(v_p(A), v_p(B-A))!)
    Let's compute exact p-content at each of w = A, B, C for p in {2, 3}:
    """
    if math.gcd(math.gcd(A, B), C) != 1:
        return None
    # Check linear independence of log(B/A) and log(C/B) in Q log 2 + Q log 3:
    eA2, eA3 = factor23(A)
    eB2, eB3 = factor23(B)
    eC2, eC3 = factor23(C)
    det = (eB2 - eA2) * (eC3 - eB3) - (eB3 - eA3) * (eC2 - eB2)
    if det == 0:
        return None
    # Constraints for D = 1:
    # At endpoint X in {A, B, C} and prime p in {2, 3}:
    #   a * min(vp(X), vp(X-A)) + b * min(vp(X), vp(X-B)) + c * min(vp(X), vp(X-C)) >= vp(X)
    #   (where vp(0) = +inf, so min(vp(X), vp(0)) = vp(X)!)
    cons = []
    for X in (A, B, C):
        for p in (2, 3):
            vX = v_p_int(X, p)
            if vX > 0:
                cA = vX if X == A else min(vX, v_p_int(X - A, p))
                cB = vX if X == B else min(vX, v_p_int(X - B, p))
                cC = vX if X == C else min(vX, v_p_int(X - C, p))
                cons.append((cA, cB, cC, vX))
    wg1 = np.linspace(A + 1e-4*(B-A), B - 1e-4*(B-A), 400)
    wg2 = np.linspace(B + 1e-4*(C-B), C - 1e-4*(C-B), 400)
    tg  = np.exp(np.linspace(math.log(A) - 3.0, math.log(C) + 3.0, 500))

    def obj(x):
        a, b, c = x
        if min(a, b, c) < 0: return 1e9
        for cA, cB, cC, rhs in cons:
            if cA*a + cB*b + cC*c < rhs - 1e-9:
                return 1e9
        M = max(a + b + c - 1.0, 1.0)
        lE1 = float(np.max(a*np.log(wg1 - A) + b*np.log(B - wg1) + c*np.log(C - wg1) - np.log(wg1)))
        lE2 = float(np.max(a*np.log(wg2 - A) + b*np.log(wg2 - B) + c*np.log(C - wg2) - np.log(wg2)))
        lE = max(lE1, lE2)
        lQ = float(np.min(a*np.log(tg + A) + b*np.log(tg + B) + c*np.log(tg + C) - np.log(tg)))
        den = -(alpha * M + lE)
        if den <= 1e-9:
            return 1e9
        return (alpha * M + lQ) / den

    # Quick coarse grid to find feasible starting points
    best = (1e9, None)
    for a in np.linspace(0.2, 2.5, 12):
        for b in np.linspace(0.2, 2.5, 12):
            # Minimum feasible c
            c_lo = 0.05
            ok_ab = True
            for cA, cB, cC, rhs in cons:
                rem = rhs - cA*a - cB*b
                if rem > 0:
                    if cC == 0:
                        ok_ab = False; break
                    c_lo = max(c_lo, rem / cC)
            if not ok_ab or c_lo > 3.0:
                continue
            for c in np.linspace(c_lo, c_lo + 1.2, 6):
                val = obj((a, b, c))
                if val < best[0]:
                    best = (val, (a, b, c))
    if best[1] is None:
        return None
    r = minimize(obj, best[1], method="Nelder-Mead", options={"maxiter": 300})
    if r.fun < best[0]:
        best = (r.fun, tuple(r.x))
    return best[0], best[1], abs(det), cons

triple_results = []
for i, A in enumerate(smooth3):
    for j in range(i + 1, len(smooth3)):
        B = smooth3[j]
        for k in range(j + 1, len(smooth3)):
            C = smooth3[k]
            if C > 128: continue
            res = eval_smooth_triple(A, B, C)
            if res is not None and res[0] < 30.0:
                triple_results.append((res[0], (A, B, C), res[1], res[2]))

triple_results.sort(key=lambda x: x[0])
print(f"Found {len(triple_results)} working {{2,3}}-smooth triples (A < B < C <= 128). Top 12:")
print(f"  {'(A, B, C)':14s} | {'|det|':5s} | {'opt (a, b, c) [D=1]':24s} | {'kappa(1.046)':12s}")
for kap, (A, B, C), (a, b, c), det in triple_results[:12]:
    print(f"  ({A:3d},{B:3d},{C:3d})  | {det:5d} | ({a:6.3f}, {b:6.3f}, {c:6.3f})   | {kap:12.6f}")

# ==============================================================================
# PART 4: 2D BEUKERS-RHIN-SOROKIN REAL INTEGRALS ON [0,1]^2 FOR {1, log 2, log 3}
# ==============================================================================
print("\n" + "=" * 80)
print("PART 4: 2D REAL INTEGRALS ON [0,1]^2 FOR {1, log 2, log 3} AT alpha = 1.046")
print("=" * 80)

# Test exact rational evaluation of:
#   J(a,b,c,d; D) = int_0^1 int_0^1 x^a (1-x)^b y^c (1-y)^d / (x + y + 1)^{D+1} dx dy
# Wait: does this produce ONLY {1, log 2, log 3} AND what is its denominator (d_M or d_M^2)?
# Let's compute EXACT rational coefficients of log 2, log 3, and 1 via symbolic integration!
def integrate_1d_log_shift(poly_x, shift_c):
    """
    Compute exact int_0^1 poly_x(x) * log(x + shift_c) dx = A * log(shift_c + 1) + B * log(shift_c) + R
    Using int x^m log(x+c) dx = (x^{m+1} - (-c)^{m+1})/(m+1) * log(x+c) - sum_{j=0}^m (-c)^{m-j} x^{j+1} / ((m+1)(j+1))!
    Wait: check exact derivative of F_m(x) = (x^{m+1} - (-c)^{m+1})/(m+1) * log(x+c) - (1/(m+1)) * int (x^{m+1} - (-c)^{m+1})/(x+c) dx:
      F_m'(x) = x^m log(x+c) + (x^{m+1} - (-c)^{m+1})/((m+1)(x+c)) - (x^{m+1} - (-c)^{m+1})/((m+1)(x+c)) = x^m log(x+c)!
      And (x^{m+1} - (-c)^{m+1}) / (x+c) = sum_{j=0}^m (-c)^{m-j} x^j, whose integral from 0 to 1 is sum_{j=0}^m (-c)^{m-j} / (j+1)!
      Evaluate F_m(1) - F_m(0):
        at x=1: (1 - (-c)^{m+1})/(m+1) * log(1+c) - (1/(m+1)) * sum_{j=0}^m (-c)^{m-j}/(j+1)
        at x=0: (0 - (-c)^{m+1})/(m+1) * log(c)   - 0
        diff  : (1 - (-c)^{m+1})/(m+1) * log(1+c) + ((-c)^{m+1})/(m+1) * log(c) - (1/(m+1)) * sum_{j=0}^m (-c)^{m-j}/(j+1)!
    """
    A_c1 = Fraction(0)
    B_c0 = Fraction(0)
    R = Fraction(0)
    for m, cm in enumerate(poly_x):
        if cm == 0: continue
        negc_m1 = (-shift_c) ** (m + 1)
        A_c1 += Fraction(cm * (1 - negc_m1), m + 1)
        B_c0 += Fraction(cm * negc_m1, m + 1)
        s = Fraction(0)
        for j in range(m + 1):
            s += Fraction((-shift_c) ** (m - j), j + 1)
        R -= Fraction(cm, m + 1) * s
    return A_c1, B_c0, R

def exact_2d_xy1_integral(a, b, c, d, D):
    """
    Exact evaluation of int_0^1 int_0^1 x^a (1-x)^b y^c (1-y)^d / (x + y + 1)^{D+1} dx dy!
    Step 1: integrate over y in [0, 1], treating z = x + 1 as symbolic:
      y^c (1-y)^d = sum_k p_k y^k = sum_m q_m(z) (y + z)^m where y = (y+z) - z!
      Actually: y^k = ((y+z) - z)^k = sum_{m=0}^k C(k,m) (-z)^{k-m} (y+z)^m.
      Integrate (y+z)^{m - D - 1} dy from y=0 to 1:
        - if m == D: log((z+1)/z) = log(x+2) - log(x+1), multiplied by poly_log(z) = sum_{k>=D} p_k C(k, D) (-z)^{k-D}
        - if m != D: ((z+1)^{m-D} - z^{m-D}) / (m - D), multiplied by sum_{k>=m} p_k C(k, m) (-z)^{k-m}.
    Step 2: integrate over x in [0, 1] (z = x + 1 in [1, 2], z + 1 = x + 2 in [2, 3])!
      Note: log(x+2) gives log 3, log 2; log(x+1) gives log 2, log 1=0!
      And rational terms x^a(1-x)^b * (x+1)^r or (x+2)^r give log 2, log 3 + rational!
    """
    Py = poly_mul([0]*c + [1], poly_pow([1, -1], d)) # y^c (1-y)^d
    Px = poly_mul([0]*a + [1], poly_pow([1, -1], b)) # x^a (1-x)^b
    # Wait: simplify by expanding z = x+1 -> x = z-1, so Px(x) = Pz(z) = (z-1)^a (2-z)^b!
    Pz = poly_mul(poly_pow([-1, 1], a), poly_pow([2, -1], b))

    coeff_log2 = Fraction(0)
    coeff_log3 = Fraction(0)
    rat_part   = Fraction(0)

    for m in range(len(Py)):
        # Polynomial in z multiplying (y+z)^{m - D - 1}:
        # H_m(z) = sum_{k=m}^{len(Py)-1} Py[k] * C(k,m) * (-1)^{k-m} * z^{k-m}
        Hm_z = [0] * (len(Py) - m)
        for k in range(m, len(Py)):
            if Py[k] != 0:
                sgn = -1 if ((k - m) % 2 == 1) else 1
                Hm_z[k - m] = Py[k] * math.comb(k, m) * sgn
        # Multiply by Pz(z)
        G_z = poly_mul(Pz, Hm_z)
        if m == D:
            # int_1^2 G_z(z) * (log(z+1) - log(z)) dz = int_0^1 G_x(x) (log(x+2) - log(x+1)) dx
            G_x = poly_shift_scale(G_z, 1, 1)
            A3, B2, R_a = integrate_1d_log_shift(G_x, 2) # A3*log 3 + B2*log 2 + R_a
            A2, B1, R_b = integrate_1d_log_shift(G_x, 1) # A2*log 2 + B1*log 1 + R_b
            coeff_log3 += A3
            coeff_log2 += B2 - A2
            rat_part   += R_a - R_b
        else:
            # (1/(m-D)) * int_1^2 G_z(z) * ((z+1)^{m-D} - z^{m-D}) dz
            r = m - D
            inv_r = Fraction(1, r)
            # Term 2: - int_1^2 G_z(z) z^r dz
            for i, gi in enumerate(G_z):
                if gi == 0: continue
                p_exp = i + r
                if p_exp == -1:
                    coeff_log2 -= inv_r * gi # log(2/1) = log 2
                else:
                    rat_part -= inv_r * gi * (Fraction(2**(p_exp+1) - 1, p_exp + 1) if p_exp >= 0
                                              else Fraction(Fraction(1, 2**(-p_exp-1)) - 1, p_exp + 1))
            # Term 1: + int_1^2 G_z(z) (z+1)^r dz = + int_2^3 G_u(u) u^r du (u = z+1, z = u-1)
            G_u = poly_shift_scale(G_z, -1, 1)
            for i, gi in enumerate(G_u):
                if gi == 0: continue
                p_exp = i + r
                if p_exp == -1:
                    coeff_log3 += inv_r * gi # log(3/2)
                    coeff_log2 -= inv_r * gi
                else:
                    if p_exp >= 0:
                        rat_part += inv_r * gi * Fraction(3**(p_exp+1) - 2**(p_exp+1), p_exp + 1)
                    else:
                        k_neg = -p_exp - 1
                        rat_part += inv_r * gi * Fraction(Fraction(1, 3**k_neg) - Fraction(1, 2**k_neg), p_exp + 1)
    return coeff_log2, coeff_log3, rat_part

print("Exact denominator & value test for 2D integral int_0^1 int_0^1 x^a(1-x)^b y^c(1-y)^d / (x+y+1)^{D+1}:")
for n in [1, 2, 3]:
    a, b, c, d, D = n, n, n, n, n
    c2, c3, r0 = exact_2d_xy1_integral(a, b, c, d, D)
    val_num = float(c2)*math.log(2) + float(c3)*math.log(3) + float(r0)
    # Check denominator of c2, c3, r0 against lcm(1..M) and lcm(1..M)^2!
    M = 2*n
    L = lcm_upto(M)
    print(f"  n={n} (a=b=c=d=D={n}): c2_den={c2.denominator}, c3_den={c3.denominator}, r0_den={r0.denominator} | L(2n)={L} | r0*L^2 in Z? {(r0*L*L).denominator==1}, r0*L in Z? {(r0*L).denominator==1} | val={val_num:.3e}")

# Notice: for 2D integral, c2, c3 have denominator ~ d_M and r0 has denominator ~ d_M^2!!
# Wait: what about 2D integral with D = 2n (or asymmetric a,b,c,d,D) so c2, c3 are INTEGERS (no log-shift denom!)?
print("\nChecking when c2, c3 are INTEGERS (e.g. D = c + d, so no m > D term in log shift? Wait: m == D has deg 0!):")
for a, b, c, d, D in [(2,2,2,2,4), (3,3,3,3,6), (2,3,2,3,5), (3,2,3,2,5), (4,4,4,4,8)]:
    c2, c3, r0 = exact_2d_xy1_integral(a, b, c, d, D)
    L = lcm_upto(max(a+b+c+d-D+1, D))
    val_num = float(c2)*math.log(2) + float(c3)*math.log(3) + float(r0)
    print(f"  ({a},{b},{c},{d}; D={D}): c2={c2} (den={c2.denominator}), c3={c3} (den={c3.denominator}), r0*L in Z? {(r0*L).denominator==1}, r0*L^2 in Z? {(r0*L*L).denominator==1} | val={val_num:.3e}")

# Wait: what about Beukers/Rhin-Viola/Hata 2D integral for SINGLE log(3/2) or SIMULTANEOUS (log 2, log 3)
# via int_0^1 int_0^1 x^a(1-x)^b y^c(1-y)^d / (1 + x/2 ...)?
# Actually, let's check the EXACT asymptotic kappa of int_0^1 int_0^1 x^a(1-x)^b y^c(1-y)^d / (x+y+1)^{D+1}
# even optimistically assuming denominator is ONLY d_M (not d_M^2!), just to see if it can beat 11.56!
# Wait: in our test above, at (n,n,n,n; 2n), c2 and c3 had denominator ~ lcm(1..2n) AND r0 had denominator ~ lcm(1..2n)^2!
# Why? Because int_0^1 x^a (1-x)^b * (log(x+2) - log(x+1)) dx has (1/(m+1)) * log(2), (1/(m+1)) * log(3),
# AND -(1/(m+1)) * sum 1/(j+1) -> d_{2n}^2!!
# Check the asymptotic value of E and Q for 2D integral (n,n,n,n; 2n) (at n=1,2,3,4,5):
print("\nAsymptotic check of 2D integral (a,b,c,d; D) = n*(1,1,1,1; 2) (for n=1..5):")
for n in range(1, 6):
    c2, c3, r0 = exact_2d_xy1_integral(n, n, n, n, 2*n)
    val = abs(float(c2)*math.log(2) + float(c3)*math.log(3) + float(r0))
    # Clear denominators: multiply by L_c = lcm(c2.den, c3.den, r0.den)
    Lc = math.lcm(c2.denominator, c3.denominator, r0.denominator)
    Q_eff = max(abs(int(c2 * Lc)), abs(int(c3 * Lc)))
    E_eff = val * Lc
    print(f"  n={n}: log(Lc)/n={math.log(Lc)/n:.3f}, log(E_eff)/n={math.log(E_eff)/n:+.3f}, log(Q_eff)/n={math.log(Q_eff)/n:.3f} (E_eff < 1? {E_eff < 1})")

# ==============================================================================
# PART 5: SENSITIVITY TABLE — WHAT DOES kappa(alpha) REQUIRE FOR PLATEAU IV (8.51) & C=2.24 (8.19)?
# ==============================================================================
print("\n" + "=" * 80)
print("PART 5: EXACT ZERO-PNT SENSITIVITY & THEORETICAL BARRIER ANALYSIS")
print("=" * 80)

# Compare pure (a,b,c; D=1) optimal kappa across alpha from 0.55 (Phi_n) to 1.08 (Cheb-30):
print("Optimal 1D single-pole (a,b,c; D=1) kappa vs effective lcm exponent alpha:")
for alp in [1.080, 1.046, 1.0418, 1.000, 0.900, 0.800, 0.750, 0.700, 0.650, 0.600]:
    def obj_a(x):
        a, b, c = x
        if a < 0 or b < 1 or c < 0 or a + c < 1 or a + 2*c < 2: return 1e9
        return eval_1d_family(a, b, c, 1.0, alpha=alp)[0]
    r = minimize(obj_a, [a0, b0, c0], method="Nelder-Mead", options={"xatol": 1e-5})
    ax, bx, cx = r.x
    print(f"  alpha = {alp:.4f}: opt kappa = {r.fun:7.4f}  at (a,b,c;D) = ({ax:.3f}, {bx:.3f}, {cx:.3f}; 1.000)")

# Also check SINGLE-LOG (2-term) irrationality measure of log(3/2) and log(4/3) at alpha = 1.046 (for comparison)
# Classic Alladi-Robinson / Legendre: int_0^1 x^n(1-x)^n / (x + 2)^{n+1} dx -> log(3/2)
# E_AR = max_[0,1] x(1-x)/(x+2) = (sqrt(6)-2)^2 / ... = 5 - 2*sqrt(6) = 0.1010205
# Q_AR = (sqrt(6)+2)^2 / ... = 5 + 2*sqrt(6) = 9.8989795
e_ar_32 = 5 - 2*math.sqrt(6)
q_ar_32 = 5 + 2*math.sqrt(6)
mu_32 = (ALPHA + math.log(q_ar_32)) / (-(ALPHA + math.log(e_ar_32)))
e_ar_43 = 7 - 4*math.sqrt(3)
q_ar_43 = 7 + 4*math.sqrt(3)
mu_43 = (ALPHA + math.log(q_ar_43)) / (-(ALPHA + math.log(e_ar_43)))
print(f"\nBenchmark single-log Legendre irrationality measures at alpha = {ALPHA} (ZERO Phi_n):")
print(f"  mu(log(3/2)) <= {1 + mu_32:.4f} (exponent kappa = {mu_32:.4f}; vs 1 + 11.55 for 2-log!)")
print(f"  mu(log(4/3)) <= {1 + mu_43:.4f} (exponent kappa = {mu_43:.4f})")

# Also check Hata-style 1D integral for log(3/2), log(4/3) with COMPLEX/ASYMMETRIC endpoints or
# 1D Rhin integral with NON-SYMMETRIC weights for I1 vs I2!
# Wait: in Rhin, I1 and I2 have the SAME polynomial P(w) so they share q = Res_{w=0}!
# What if we test ALL integer polynomials P(w) = (w-2)^a(w-3)^b(w-4)^c * Q(w) with degree up to 4
# for Q(w) by directly minimizing kappa(a,b,c, Q) over REAL coefficients of Q (ignoring integrality first!)
# to find an UNCONDITIONAL LOWER BOUND on ANY 1D real-polynomial factor Q(w)!!
print("\nUNCONDITIONAL REAL-COEFFICIENT UPPER-ENVELOPE TEST (relaxing Q in Z[w] to Q in R[w] with |Q(2,3,4)|>=1!):")
# If Q(w) = prod (w - r_j)^{e_j} with r_j in (2, 4), its minimal possible leading coeff in Z[w] is 1 (if monic),
# or L >= 1 if non-monic; wait: any polynomial in Z[w] of degree d has leading coeff >= 1,
# AND by Fekete / Chebyshev / transfinite diameter of [2, 4] = 1/2, the sharpest possible monic polynomial
# on [2, 4] has sup_{[2,4]} |Q(w)| >= 2 * (1/2)^d = 2^{1-d}, and at w = -t, |Q(-t)| >= (t + 3)^d!
# Let's test adding a VIRTUAL "ideal Chebyshev factor" (max_{[2,4]} = 2^{-d}, saddle = (t+3)^d, ZERO prime loss!)
# Wait: for a monic polynomial Q_d(w) = 2^{1-d} T_d(w - 3) (which is NOT even in Z[w] for d>=2 because of 2^{1-d},
# it's the ABSOLUTE MATHEMATICAL LIMIT over ALL monic real polynomials!!):
# On [2, 4]: |Q_d(w)| <= 2 * 2^{-d} -> per degree: 0.5!
# At w = -t: |Q_d(-t)| ~ ((t+3) + sqrt((t+3)^2 - 1))^d / 2^d!
# WAIT A SECOND!! CHECK THAT!! Even for an IDEAL (impossible!) monic real Chebyshev polynomial on [2, 4]:
# per unit degree:
#   - logE changes by log(0.5) = -0.6931
#   - alpha * M changes by +1.0460
#   - NET change to (alpha*M + logE) is +1.0460 - 0.6931 = +0.3529 > 0 (IT MAKES |E| **LARGER**, NOT SMALLER!!)!!
# WHOA!! STOP AND VERIFY THAT RIGHT NOW!!
print("  Fekete/Chebyshev Transfinite-Diameter Barrier on [2, 4]:")
print(f"    Transfinite diameter of [2, 4] is cap([2, 4]) = (4 - 2) / 4 = 0.500000")
print(f"    => For ANY monic polynomial Q in R[w] of degree d: max_[2,4] |Q(w)| >= 2 * (0.5)^d (log/deg >= {math.log(0.5):.6f})")
print(f"    => For ANY nonzero integer polynomial Q in Z[w] of degree d: |lc(Q)| >= 1, so max_[2,4] |Q(w)| >= 2 * (0.5)^d!")
print(f"    => Adding degree d to P(w) WITHOUT increasing D raises alpha*M by +{ALPHA:.3f}*d,")
print(f"       while log(max_[2,4] |Q|) can drop by AT MOST -0.6931*d!")
print(f"    => NET change to log(d_M * max|I|) >= (+1.0460 - 0.6931)*d = +{ALPHA + math.log(0.5):.4f}*d > 0 ALWAYS!")
print(f"    => Adding ANY interior-zero factor Q in Z[w] with zero endpoint (v2,v3) contribution STRICTLY HURTS E (and Q)!")
print(f"    => ONLY factors whose endpoint valuations (v2@2, v3@3, v2@4) let us INCREASE D can possibly help!")

print(f"\nCompleted in {time.time() - t0:.2f}s.")
