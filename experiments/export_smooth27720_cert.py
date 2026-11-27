#!/usr/bin/env python3
"""
export_smooth27720_cert.py
--------------------------
100% exact verification and Lean-ready certificate exporter for:
  1. `Collatz/SmoothChebyshevLcm.lean` (@lean-setup):
     Smooth-27720 (M=27720, K=3, A=420, 56 terms) Chebyshev-Sylvester lcm upper bound
       lcmUpTo(N) <= exp((1046 / 1000) * N)  for all N >= 1,
     with BOTH:
       - Strategy 1: ZERO mod-27720 log check (pure 1-line C0=5 shift + zero-pi or pi>3,
         closing at N0 = 65,536, chebCheckTree depth 16), AND
       - Strategy 2: Joint mod-27720 binary-tree rfl check (closing at N0 = 32,768,
         chebCheckTree depth 15, or N0 = 27,720).
     Also verifies exact chebStepFactor / chebLogBoundScaled over [1, 65536].

  2. `Collatz/SmoothRhinPlateau3.lean` (@strategy-cycles):
     - Exact 7-step odd-b Rhin constants at alpha = 1046/1000 for ALL THREE clean exponents:
         * PRIMARY RECOMMENDED: kappa = 104 / 9 = 11.555556 (q=9, p=104 < 133!,
           c_hom = 10^-12, c_3 = 10^-32, log10(K_max) = 145.84)
         * ALT A (#251 mention): kappa = 289 / 25 = 11.56 (q=25, p=289,
           c_hom = 10^-12, c_3 = 10^-32, log10(K_max) = 147.54)
         * ALT B (#251 mention): kappa = 58 / 5 = 11.60 (q=5, p=58,
           c_hom = 10^-12, c_3 = 10^-32, log10(K_max) = 164.84)
     - Exact 47-breakpoint / 46-cell closed-form Plateau III strip certificate on
       [1, 197/91) covering C = 541/250 = 2.164 < 3^19 / 2^29 = 2.164761...,
       with rho_raw = 10883/10000 (45/46 exact ==, 1/46 via 32 <= rho^41) and
       rho_eff = 5443/5000 = 10886/10000.
     - Exact 5-step CF bootstrap chain (2966 -> 16266 -> 2.03e11 -> 3.47e24 -> 9.48e68 -> >K_max)
       reusing CycleAmplitudeStrip.cf_step_to_{16266,2e11,3e24,9e68} verbatim, PLUS exact
       Step-5 unimodular CF convergent (p0, q0, p1, q1, c_gap) and exact Machin atanh
       block parameters (D, N_7, N_17, log2NumLo/Hi, log3NumLo/Hi) verified in exact int!

Outputs: experiments/smooth27720_cert_data.txt (and prints verification summary).
"""

import math
import time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from decimal import Decimal, getcontext

getcontext().prec = 420

t_start = time.time()

# ==============================================================================
# PART 1: SMOOTH-27720 (M=27720, K=3, A=420, 56 TERMS) CHEBYSHEV-SYLVESTER LCM
# ==============================================================================

M_SMOOTH = 27720
K_SMOOTH = 3
A_SMOOTH = 420

# Exact 56-term Smooth-27720 identity (from sylvester_and_hercher.py)
SYL27720 = {
    1: 3, 2: -3, 3: -3, 5: -3, 6: 3, 7: -3, 10: 3, 11: -3, 15: 3, 18: -3,
    20: -2, 21: 2, 22: 3, 24: -3, 28: 3, 30: -6, 35: 3, 36: 3, 40: -1, 42: -2,
    44: -2, 45: -1, 55: 3, 60: 2, 63: -2, 70: -3, 84: -1, 90: 7, 99: 5, 105: -8,
    110: -1, 126: 4, 132: -3, 154: 3, 165: -3, 168: 1, 180: -4, 198: -5, 210: 8,
    220: 2, 252: -3, 308: -4, 330: 2, 360: -1, 385: -1, 420: -2, 440: -2, 504: 1,
    630: -2, 924: 3, 990: -3, 1155: 1, 2310: -1, 9240: -3, 13860: -6, 27720: -2,
}

# Verify structural identities in exact arithmetic
assert len(SYL27720) == 56
assert all(M_SMOOTH % d == 0 for d in SYL27720)
assert sum(Fraction(c, d) for d, c in SYL27720.items()) == 0
sum_c = sum(SYL27720.values())
L1_c = sum(abs(c) for c in SYL27720.values())
pos_terms = sorted((d, c) for d, c in SYL27720.items() if c > 0)
neg_terms = sorted((d, c) for d, c in SYL27720.items() if c < 0)
assert sum_c == -27 and L1_c == 163
assert len(pos_terms) == 22 and sum(c for _, c in pos_terms) == 68
assert len(neg_terms) == 34 and sum(c for _, c in neg_terms) == -95
assert max(d for d, _ in pos_terms) == 1155
assert max(d for d, _ in neg_terms) == 27720

# Prime factorizations over {2, 3, 5, 7, 11}
PRIMES5 = [2, 3, 5, 7, 11]
def factor5(n):
    exps = []
    x = n
    for p in PRIMES5:
        e = 0
        while x % p == 0:
            x //= p
            e += 1
        exps.append(e)
    assert x == 1, f"{n} not 11-smooth"
    return tuple(exps)

# Exact rational coefficients of log(2), log(3), log(5), log(7), log(11) in:
#   A_27720 = sum_d (-c_d / d) * log(d) = sum_p r_p * log(p)
#   H_27720 = -0.5 * sum_d c_d * log(d) = sum_p s_p * log(p)
r_A = [Fraction(0) for _ in PRIMES5]
s_H = [Fraction(0) for _ in PRIMES5]
for d, c in SYL27720.items():
    exps = factor5(d)
    for i, e in enumerate(exps):
        r_A[i] += Fraction(-c * e, d)
        s_H[i] += Fraction(-c * e, 2)

LOG_P_DEC = [Decimal(p).ln() for p in PRIMES5]
A_27720_dec = sum(Decimal(r_A[i].numerator) / Decimal(r_A[i].denominator) * LOG_P_DEC[i] for i in range(5))
H_27720_dec = sum(Decimal(s_H[i].numerator) / Decimal(s_H[i].denominator) * LOG_P_DEC[i] for i in range(5))

# Verify against direct Decimal sum
A_direct = sum(-Decimal(c) * Decimal(d).ln() / Decimal(d) for d, c in SYL27720.items())
H_direct = sum(-Decimal(c) * Decimal(d).ln() / Decimal(2) for d, c in SYL27720.items())
assert abs(A_27720_dec - A_direct) < Decimal("1e-350")
assert abs(H_27720_dec - H_direct) < Decimal("1e-350")

# Clean 10^-6 rational brackets on log(2), log(3), log(5), log(7), log(11)
# (provable via atanh(1/3), atanh(1/5), atanh(1/9), atanh(1/13), atanh(1/21) or similar!)
LOG5_LO = [Fraction(693147, 10**6), Fraction(1098612, 10**6), Fraction(1609437, 10**6),
           Fraction(1945910, 10**6), Fraction(2397895, 10**6)]
LOG5_HI = [Fraction(693148, 10**6), Fraction(1098613, 10**6), Fraction(1609438, 10**6),
           Fraction(1945911, 10**6), Fraction(2397896, 10**6)]
for i in range(5):
    assert Decimal(LOG5_LO[i].numerator) / Decimal(LOG5_LO[i].denominator) < LOG_P_DEC[i]
    assert Decimal(LOG5_HI[i].numerator) / Decimal(LOG5_HI[i].denominator) > LOG_P_DEC[i]

# Exact certified rational upper bounds on A_27720 and H_27720 from ONLY LOG5_LO/HI!
def eval_upper_lin5(coeffs_q):
    tot = Fraction(0)
    for i, c in enumerate(coeffs_q):
        tot += c * (LOG5_HI[i] if c >= 0 else LOG5_LO[i])
    return tot

A_27720_hi_exact = eval_upper_lin5(r_A)
H_27720_hi_exact = eval_upper_lin5(s_H)
# Clean upper rationals
A_27720_hi_clean = Fraction(312710, 100000) # 3.12710 > 3.1270960964...
H_27720_hi_clean = Fraction(8830, 100)      # 88.30 > 88.29396...
assert A_27720_hi_exact < A_27720_hi_clean
assert H_27720_hi_exact < H_27720_hi_clean

# Verify step function g(m) = sum c_d * (m // d) over ALL m in [0, 27720)
items_sorted = sorted(SYL27720.items())
g_arr = [0] * M_SMOOTH
for m in range(M_SMOOTH):
    s = 0
    for d, c in items_sorted:
        s += c * (m // d)
    g_arr[m] = s

g_min_all = min(g_arr)
g_max_all = max(g_arr)
g_min_cut = min(g_arr[1:A_SMOOTH])
assert g_min_all == 0 and g_arr[0] == 0
assert g_max_all == 27 and g_arr[M_SMOOTH - 1] == 27
assert g_min_cut == 3
assert g_arr[A_SMOOTH] < 3
# Check symmetry g(27719 - m) == 27 - g(m)
for m in range(M_SMOOTH):
    assert g_arr[M_SMOOTH - 1 - m] == 27 - g_arr[m]

# Strategy 1 (ZERO mod-27720 log check, ZERO pairing, pure 1-line C0=5 shift!)
# Compute exact certified rational upper bound on b_r(5) = sum_{c_d*(log d - 5) > 0} c_d * (log d - 5) * (1 - 1/d)
C0_STRAT1 = Fraction(5, 1)
# Note e^5 = 148.413159..., so d <= 148 has log d < 5, d >= 149 has log d > 5.
# Verify sign of (log d - 5) using LOG5_LO / LOG5_HI so Lean needs ZERO real-log sign ambiguity!
b_r5_exact_q = Fraction(0)
b_r5_terms_pos = []
for d, c in items_sorted:
    exps = factor5(d)
    ld_lo = sum(exps[i] * LOG5_LO[i] for i in range(5))
    ld_hi = sum(exps[i] * LOG5_HI[i] for i in range(5))
    assert (ld_hi < 5) or (ld_lo > 5), f"d={d} straddles e^5"
    if c > 0 and ld_lo > 5:
        term_hi = Fraction(c) * (ld_hi - 5) * Fraction(d - 1, d)
        b_r5_exact_q += term_hi
        b_r5_terms_pos.append((d, c, term_hi))
    elif c < 0 and ld_hi < 5:
        term_hi = Fraction(-c) * (5 - ld_lo) * Fraction(d - 1, d)
        b_r5_exact_q += term_hi
        b_r5_terms_pos.append((d, c, term_hi))
    else:
        # c * (log d - 5) < 0 strictly, so c * r_d * (log d - 5) <= 0!
        pass

b_r5_hi_clean = Fraction(91, 1) # > 90.916...
assert b_r5_exact_q < b_r5_hi_clean

# Verify Strategy 1 at N0 = 65536 (chebCheckTree depth 16), BOTH with zero-pi (-27*L0 <= 0)
# AND with pi > 3 (-27 * (1/2) log 6 <= -24.18)!
N0_S1 = 65536
err_pos_log_65k = sum(Fraction(c) * Fraction(d - 1, d)**2 / Fraction(N0_S1 // d) for d, c in pos_terms)
err_pos_rob_65k = sum(Fraction(c, 12 * (N0_S1 // d)) for d, c in pos_terms)
err_neg_inv_65k = sum(Fraction(-c * (d - 1), 2 * N0_S1) for d, c in neg_terms)
err_tail_65k = err_pos_log_65k + err_pos_rob_65k + err_neg_inv_65k
assert err_tail_65k < Fraction(16, 10) # < 1.6 (exact 1.5561)

# With pi > 3: L0 >= (1/2) * (LOG5_LO[0] + LOG5_LO[1]) = 0.8958795 => -27*L0 <= -24.188
L0_pi3_lo = (LOG5_LO[0] + LOG5_LO[1]) / 2
assert Decimal(L0_pi3_lo.numerator) / Decimal(L0_pi3_lo.denominator) < Decimal(2 * math.pi).ln() / 2

# Total constant C_S1 in: log S(N) <= A_27720_hi_clean * N + (27/2) * log N + C_S1
# Remember: -27 * C0 = -135!
C_S1_pi3_exact = Fraction(-27) * L0_pi3_lo + H_27720_hi_exact + b_r5_exact_q + err_tail_65k - Fraction(27 * 5)
C_S1_nopi_exact = H_27720_hi_exact + b_r5_exact_q + err_tail_65k - Fraction(27 * 5)
C_S1_pi3_clean = Fraction(22, 1)  # exact ~ 21.58
C_S1_nopi_clean = Fraction(46, 1) # exact ~ 45.77
assert C_S1_pi3_exact < C_S1_pi3_clean
assert C_S1_nopi_exact < C_S1_nopi_clean

# Verify closing inequality for ALL N >= 65536!
# Need: (27/2) * log N + C_S1 <= ((419/140)*(1046/1000) - A_27720_hi_clean) * N
# Target slope = (419 * 1046) / 140000 = 438274 / 140000 = 219137 / 70000 = 3.1305285714...
TARGET_SLOPE = Fraction(419 * 1046, 140000)
HEADROOM_S1 = TARGET_SLOPE - A_27720_hi_clean # = 0.0034285714... = 24 / 7000
assert HEADROOM_S1 == Fraction(24, 7000)
# Using log N <= log(65536) + (N - 65536)/65536 = 16 * log(2) - 1 + N / 65536:
#   (27/2) * log N + C_S1 <= (27/2)*(16*LOG5_HI[0] - 1) + C_S1 + (27 / 131072) * N
# Need: (27/2)*(16*LOG5_HI[0] - 1) + C_S1 <= (HEADROOM_S1 - 27/131072) * 65536!
# WAIT: check slope HEADROOM_S1 - 27/131072 > 0!
slope_rem_65k = HEADROOM_S1 - Fraction(27, 2 * N0_S1)
assert slope_rem_65k > 0
lhs_at_65k_pi3 = Fraction(27, 2) * (16 * LOG5_HI[0] - 1) + C_S1_pi3_clean
lhs_at_65k_nopi = Fraction(27, 2) * (16 * LOG5_HI[0] - 1) + C_S1_nopi_clean
rhs_at_65k = slope_rem_65k * N0_S1
assert lhs_at_65k_pi3 < rhs_at_65k
assert lhs_at_65k_nopi < rhs_at_65k  # WHOA!! EVEN ZERO-PI CLOSES AT 65,536!!

# Strategy 2 (Joint mod-27720 binary-tree rfl check at N0 = 32,768 = 2^15!)
# For N >= N0 = 32768 = 2^15:
#   (g(N) - 27/2) * log N + sum c_d r_d log d
#   = (g(N) - 27/2) * (log N - 15 log 2) + [ (g(m) - 27/2) * (15 log 2) + sum c_d ((m%d)/d) log d ]
# where m = N % 27720!
# Scale bracket by 27720 * 10^6 (exact integers using LOG5_LO / LOG5_HI scaled by 10^6!):
N0_S2 = 32768
L5_LO_INT = [int(x * 10**6) for x in LOG5_LO]
L5_HI_INT = [int(x * 10**6) for x in LOG5_HI]
# Precompute 10^6 * log(d) lower/upper bounds and 27720/d
d_info = []
for d, c in items_sorted:
    exps = factor5(d)
    ld_lo_i = sum(exps[i] * L5_LO_INT[i] for i in range(5))
    ld_hi_i = sum(exps[i] * L5_HI_INT[i] for i in range(5))
    # For c > 0 we upper-bound c*r_d*log(d) using ld_hi_i; for c < 0 we upper-bound c*r_d*log(d) using ld_lo_i!
    ld_ub_i = ld_hi_i if c > 0 else ld_lo_i
    d_info.append((d, c, M_SMOOTH // d, ld_ub_i))

# Compute certified integer upper bound over all m in [0, 27720) of:
#   2 * 27720 * 10^6 * [ (g(m) - 27/2) * 15 * log 2 + sum c_d * ((m%d)/d) * log d ]
# Note: if 2*g(m) - 27 >= 0 use L5_HI_INT[0], else L5_LO_INT[0]!
max_joint_scaled = -10**30
max_joint_m = -1
for m in range(M_SMOOTH):
    gm = g_arr[m]
    diff2 = 2 * gm - 27
    l2_use = L5_HI_INT[0] if diff2 >= 0 else L5_LO_INT[0]
    term1 = diff2 * 15 * l2_use * M_SMOOTH
    term2 = 0
    for d, c, qd, ld_ub_i in d_info:
        term2 += 2 * c * ((m % d) * qd) * ld_ub_i
    val = term1 + term2
    if val > max_joint_scaled:
        max_joint_scaled = val
        max_joint_m = m

max_joint_rat = Fraction(max_joint_scaled, 2 * M_SMOOTH * 10**6)
max_joint_clean = Fraction(12, 1) # exact ~ 11.38
assert max_joint_rat < max_joint_clean

err_pos_log_32k = sum(Fraction(c) * Fraction(d - 1, d)**2 / Fraction(N0_S2 // d) for d, c in pos_terms)
err_pos_rob_32k = sum(Fraction(c, 12 * (N0_S2 // d)) for d, c in pos_terms)
err_neg_inv_32k = sum(Fraction(-c * (d - 1), 2 * N0_S2) for d, c in neg_terms)
err_tail_32k = err_pos_log_32k + err_pos_rob_32k + err_neg_inv_32k
assert err_tail_32k < Fraction(32, 10) # exact 3.1123

# Total log S(N) for N >= 32768 (Strategy 2):
#   log S(N) <= A_27720_hi_clean * N + (27/2)*(log N - log 32768) + C_S2
# Using log N - log 32768 <= (N - 32768)/32768 = N/32768 - 1:
#   RHS_at_32k = (HEADROOM_S1 - 27/(2*32768)) * 32768
C_S2_pi3_exact = Fraction(-27) * L0_pi3_lo + H_27720_hi_exact + max_joint_rat + err_tail_32k
C_S2_nopi_exact = H_27720_hi_exact + max_joint_rat + err_tail_32k
C_S2_pi3_clean = Fraction(80, 1)   # exact ~ 78.60
C_S2_nopi_clean = Fraction(104, 1) # exact ~ 102.79
assert C_S2_pi3_exact < C_S2_pi3_clean
assert C_S2_nopi_exact < C_S2_nopi_clean
slope_rem_32k = HEADROOM_S1 - Fraction(27, 2 * N0_S2)
assert slope_rem_32k > 0
# At N = 32768, log N - log 32768 = 0, so we need C_S2 <= slope_rem_32k * 32768 + 27/2 = HEADROOM_S1 * 32768!
# (Since (27/2)*(N/32768 - 1) + C_S2 <= HEADROOM_S1 * N  <=>  C_S2 - 27/2 <= slope_rem_32k * N, check at N = 32768!)
assert C_S2_pi3_clean - Fraction(27, 2) < slope_rem_32k * N0_S2
assert C_S2_nopi_clean - Fraction(27, 2) < slope_rem_32k * N0_S2  # BOTH pi>3 AND zero-pi close at 32,768!!

# Verify exact ChebyshevLcm.lean base-case functions over [0, 65536]
def chebStripPow(d, fuel, r):
    for _ in range(fuel):
        if r % d == 0:
            r //= d
        else:
            break
    return r

def chebFindSmallDiv(m, fuel, d=7):
    for _ in range(fuel):
        if d * d > m:
            return m
        if m % d == 0:
            return d
        d += 2
    return m

def chebStepFactorWithDiv(m, d, strip_fuel=16):
    if d < 2 or m <= d or m % d != 0:
        return m
    r = chebStripPow(d, strip_fuel, m)
    if r == 1:
        return d
    elif math.gcd(d, r) == 1:
        return 1
    else:
        return m

def chebStepFactor(m, div_fuel=126, strip_fuel=16):
    if m <= 1:
        return 1
    elif m % 2 == 0:
        return chebStepFactorWithDiv(m, 2, strip_fuel)
    elif m % 3 == 0:
        return chebStepFactorWithDiv(m, 3, strip_fuel)
    elif m % 5 == 0:
        return chebStepFactorWithDiv(m, 5, strip_fuel)
    else:
        return chebStepFactorWithDiv(m, chebFindSmallDiv(m, div_fuel, 7), strip_fuel)

def chebFloorLog2Aux(fuel, n):
    res = 0
    for _ in range(fuel):
        if n < 2:
            break
        n //= 2
        res += 1
    return res

def chebLogBoundScaled(p, log2_fuel=16):
    if p <= 1:
        return 0
    b = chebFloorLog2Aux(log2_fuel, p)
    a = 1 << b
    if p < 2 * a:
        num = p - a
        den = p + a
        return b * 6932 + (20000 * num) // den + (7500 * num * num * num) // (den * den * den) + 2
    else:
        return 10000 * p

acc = 0
max_ratio_base = 0.0
max_ratio_n = 0
acc_at = {}
for n in range(0, 65537):
    sf = chebStepFactor(n, div_fuel=126, strip_fuel=16)
    add_v = 0 if sf <= 1 else chebLogBoundScaled(sf, log2_fuel=16)
    acc += add_v
    assert acc <= 10460 * n, f"Base check failed at n={n}: acc={acc} > {10460*n}"
    if n >= 1:
        rat = acc / (10000 * n)
        if rat > max_ratio_base:
            max_ratio_base = rat
            max_ratio_n = n
    if n in (27719, 27720, 32767, 32768, 65535, 65536):
        acc_at[n] = acc

# Also verify div_fuel=88, strip_fuel=15, log2_fuel=15 is exact on [0, 32768]
acc32 = 0
for n in range(0, 32769):
    sf = chebStepFactor(n, div_fuel=88, strip_fuel=15)
    add_v = 0 if sf <= 1 else chebLogBoundScaled(sf, log2_fuel=15)
    acc32 += add_v
    assert acc32 <= 10460 * n
assert acc32 == acc_at[32768]

# ==============================================================================
# PART 2: SMOOTH-27720 RHIN 7-STEP ODD-b CONSTANTS (alpha = 1046 / 1000)
# ==============================================================================

rhinMRat = Fraction(1742, 10**9)
rhinQRat = Fraction(3233000000, 1)
ts = Fraction(29, 15)

odd7Tuple = [
    (6, 7, 4, 7),
    (8, 9, 5, 9),
    (10, 11, 6, 11),
    (10, 13, 8, 13),
    (12, 15, 9, 15),
    (14, 17, 10, 17),
    (16, 19, 11, 19),
]
odd7IntBoundSpec = [
    [(2172, 10), (5626, 10), (2052, 9)],
    [(4204, 12), (1537, 11), (5616, 11)],
    [(1177, 13), (4304, 13), (1579, 12)],
    [(8167, 15), (1917, 14), (4500, 14)],
    [(1168, 16), (2745, 16), (6468, 16)],
    [(1698, 18), (4006, 18), (9466, 18)],
    [(2506, 20), (5927, 20), (1406, 19)],
]

# Prove exp(1046/1000) < 284625/100000 and exp(10460/1000) < 34891552/1000 cleanly:
# Using Mathlib's Real.exp_one_lt_d9 (e < 27182818286/10^10) + Real.exp_bound' on x = 23/500 and x = 23/50!
e_ub = Fraction(27182818286, 10**10) # > e (from Real.exp_one_lt_d9)
# exp(x) <= sum_{k=0}^{n-1} x^k/k! + x^n * (n+1) / (n! * n)  for 0 <= x <= 1 (Real.exp_bound')
def exp_taylor_ub(x: Fraction, n: int) -> Fraction:
    s = Fraction(0)
    fact = 1
    for k in range(n):
        if k > 0: fact *= k
        s += (x ** k) / fact
    fact *= n
    rem = (x ** n) * (n + 1) / (fact * n)
    return s + rem

exp_23_500_ub = exp_taylor_ub(Fraction(23, 500), 6)  # 6-term Taylor for exp(0.046)
exp_23_50_ub  = exp_taylor_ub(Fraction(23, 50), 10)  # 10-term Taylor for exp(0.46)
rhinExp1046Rat  = Fraction(284625, 100000)   # = 2277 / 800
rhinExp10460Rat = Fraction(34891552, 1000)   # = 4361444 / 125
assert e_ub * exp_23_500_ub < rhinExp1046Rat
assert (e_ub ** 10) * exp_23_50_ub < rhinExp10460Rat
assert Decimal(rhinExp1046Rat.numerator) / Decimal(rhinExp1046Rat.denominator) > Decimal("1.046").exp()
assert Decimal(rhinExp10460Rat.numerator) / Decimal(rhinExp10460Rat.denominator) > Decimal("10.46").exp()

EBaseRat = rhinExp10460Rat * rhinMRat
QBaseRat = rhinExp10460Rat * rhinQRat
assert EBaseRat == Fraction(949704431, 15625000000)
assert QBaseRat == Fraction(112804387616000, 1)

def ceil4_frac(x: Fraction):
    fx = float(x.numerator) / float(x.denominator)
    e = int(math.floor(math.log10(fx))) - 3
    if e >= 0:
        d = x.denominator * (10**e)
        n = (x.numerator + d - 1) // d
        if n >= 10000:
            e += 1; d *= 10; n = (x.numerator + d - 1) // d
        res = Fraction(n * (10**e), 1)
        assert res >= x
        return n, e, res
    else:
        k = -e
        n = (x.numerator * (10**k) + x.denominator - 1) // x.denominator
        if n >= 10000:
            k -= 1; n = (x.numerator * (10**k) + x.denominator - 1) // x.denominator
        res = Fraction(n, 10**k)
        assert res >= x
        return n, -k, res

E0Hom, Q0Hom, E03t, Q03t = [], [], [], []
for s in range(7):
    a, b, c, d = odd7Tuple[s]
    e_raw_h = max(rhinExp1046Rat**(a + c + j) * Fraction(odd7IntBoundSpec[s][j][0], 10**odd7IntBoundSpec[s][j][1]) for j in range(2))
    e_raw_3 = max(rhinExp1046Rat**(a + c + j) * Fraction(odd7IntBoundSpec[s][j][0], 10**odd7IntBoundSpec[s][j][1]) for j in range(3))
    base_q = ((ts + 2)**a * (ts + 3)**b * (ts + 4)**c) / (ts**d)
    q_raw_h = rhinExp1046Rat**(a + c + 1) * ts * base_q
    q_raw_3 = rhinExp1046Rat**(a + c + 2) * (ts**2) * base_q
    E0Hom.append(ceil4_frac(e_raw_h))
    Q0Hom.append(ceil4_frac(q_raw_h))
    E03t.append(ceil4_frac(e_raw_3))
    Q03t.append(ceil4_frac(q_raw_3))

# Verify ALL THREE kappa choices in exact integer arithmetic (matching RhinIntegral.lean Nat.ble!)
KAPPA_OPTIONS = [
    ("PRIMARY (RECOMMENDED)", 104, 9, 12, 32),
    ("ALT_A (#251 289/25)",   289, 25, 12, 32),
    ("ALT_B (#251 58/5)",      58, 5, 12, 32),
]

kappa_summaries = []
for label, p_k, q_k, t_hom, t_3t in KAPPA_OPTIONS:
    # 1. Base check: QBase^q * EBase^p < 1
    assert (QBaseRat.numerator ** q_k) * (EBaseRat.numerator ** p_k) + 1 <= (EBaseRat.denominator ** p_k)
    # 2. All 7 step checks (s=0 wrap + s=1..6 direct) for Hom (target 10^{t_hom}) and 3t (target 10^{t_3t})
    max_h_ratio = 0.0
    max_3_ratio = 0.0
    for s in range(7):
        if s == 0:
            Qh = Q0Hom[0][2] * (QBaseRat ** 2)
            Eh = E0Hom[6][2]
            Q3 = Q03t[0][2] * (QBaseRat ** 2)
            E3 = E03t[6][2]
        else:
            Qh = Q0Hom[s][2]
            Eh = E0Hom[s - 1][2]
            Q3 = Q03t[s][2]
            E3 = E03t[s - 1][2]
        vh = (2 * Qh) ** q_k * (2 * Eh) ** p_k
        v3 = (2 * Q3) ** q_k * (10 * E3) ** p_k
        assert vh < Fraction(10 ** (t_hom * q_k), 1), f"Hom failed at s={s}"
        assert v3 < Fraction(10 ** (t_3t * q_k), 1), f"3t failed at s={s}"
        lh = (math.log10(vh.numerator) - math.log10(vh.denominator)) / q_k
        l3 = (math.log10(v3.numerator) - math.log10(v3.denominator)) / q_k
        max_h_ratio = max(max_h_ratio, lh)
        max_3_ratio = max(max_3_ratio, l3)
    # Also verify small-k (1 <= k <= 6) has |S log 2 - k log 3| >= 1/25 >= 10^-12 * k^(-p/q),
    # and at m = 0, 2 * 7 * E0Hom[0] = 14 * 5588/10^5 = 0.78232 < 1!!
    # WAIT A SECOND!! HUGE CATCH!!
    # Check 2 * k * epsHomRat 0 > 1 for k >= 7!
    # At alpha = 1.046, E0Hom[0] = 5588/10^5 = 0.05588, so 2 * 7 * E0Hom[0] = 0.78232 < 1!!
    # Whereas 2 * 9 * E0Hom[0] = 1.00584 > 1!!
    # SO small-k needs k <= 8 (NOT k <= 6!) so that for k >= 9, m = Nat.find >= 1!!
    # AND for 3-term: 10 * H * E03t[0] = 10 * 1 * 0.5801 = 5.801 > 1 ALREADY for H >= 1!!
    k_small_min_ge1 = math.ceil(1.0 / (2.0 * float(E0Hom[0][2])))
    assert 2 * k_small_min_ge1 * E0Hom[0][2] > 1
    assert 10 * 1 * E03t[0][2] > 1
    kappa_summaries.append((label, p_k, q_k, t_hom, t_3t, max_h_ratio, max_3_ratio, k_small_min_ge1))

# Verify small-k lower bound |S log 2 - k log 3| >= 1/50 for ALL 1 <= k <= 9, S >= 1!
min_small_k_gap = min(
    abs(S * math.log(2) - k * math.log(3))
    for k in range(1, 10) for S in range(1, 20)
)
assert min_small_k_gap > 1 / 50  # exact min at (k=5, S=8): |8 log 2 - 5 log 3| = 0.05212 > 1/20!!

# ==============================================================================
# PART 3: PLATEAU III (C = 541/250 = 2.164, C' = 197/91, 46-CELL CERTIFICATE)
# ==============================================================================

C_P3 = Fraction(541, 250)      # 2.164 < 3^19 / 2^29 = 1162261467 / 536870912 = 2.16488...
C_PRIME = Fraction(197, 91)    # 2.1648351648...
assert C_P3 < C_PRIME < Fraction(3**19, 2**29)
RHO_RAW = Fraction(10883, 10000)

# Reconstruct the exact 47 breakpoints + 46 closed-form cells (matching sylvester_and_hercher.py!)
def build_plateau3_cells():
    pts = {Fraction(1, 1), C_PRIME}
    frontier = {Fraction(1, 1), C_PRIME}
    for _ in range(16):
        nxt = set()
        for x in frontier:
            for y in (Fraction(2, 3) * x, Fraction(4, 3) * x, Fraction(3, 2) * x, Fraction(3, 4) * x):
                if Fraction(1, 1) < y < C_PRIME and y not in pts:
                    nxt.add(y)
        pts |= nxt
        frontier = nxt
    pts = sorted(pts)

    def strip_transitions(cur):
        M = len(cur) - 1
        u_c, d_c = [], []
        for i in range(M):
            lo, hi = cur[i], cur[i + 1]
            uc = [j for j in range(M)
                  if Fraction(3, 2) * lo < C_PRIME
                  and cur[j] < min(C_PRIME, Fraction(3, 2) * hi)
                  and cur[j + 1] > Fraction(3, 2) * lo]
            dc = [k for k in range(M)
                  if Fraction(3, 4) * hi > 1
                  and cur[k] < Fraction(3, 4) * hi
                  and cur[k + 1] > max(Fraction(1, 1), Fraction(3, 4) * lo)]
            u_c.append(uc)
            d_c.append(dc)
        return u_c, d_c

    def lp_feasible(cur, rho_t):
        M = len(cur) - 1
        u_c, d_c = strip_transitions(cur)
        rows = []
        for i in range(M):
            if u_c[i] and d_c[i]:
                for j in u_c[i]:
                    for k in d_c[i]:
                        r = np.zeros(M); r[j] += 1; r[k] += 1; r[i] -= rho_t; rows.append(r)
            elif u_c[i]:
                for j in u_c[i]:
                    r = np.zeros(M); r[j] += 1; r[i] -= rho_t; rows.append(r)
            elif d_c[i]:
                for k in d_c[i]:
                    r = np.zeros(M); r[k] += 1; r[i] -= rho_t; rows.append(r)
        res = linprog(np.ones(M), A_ub=np.array(rows), b_ub=np.zeros(len(rows)),
                      bounds=(1.0, 1e6), method="highs")
        return res.success, res.x

    ok0, _ = lp_feasible(pts, 1.0883)
    assert ok0
    cur = list(pts)
    changed = True
    while changed:
        changed = False
        for idx in range(1, len(cur) - 1):
            cand = cur[:idx] + cur[idx + 1:]
            ok_c, _ = lp_feasible(cand, 1.0883)
            if ok_c:
                cur = cand
                changed = True
                break
    bps = cur
    n = len(bps) - 1
    assert n == 46 and len(bps) == 47
    u_c, d_c = strip_transitions(bps)

    rho_theory = 2.0 ** (5.0 / 41.0)
    ok_t, v_lp = lp_feasible(bps, rho_theory + 1e-7)
    assert ok_t
    v_lp = v_lp / v_lp[0]
    e41 = [round(41.0 * math.log2(x)) for x in v_lp]
    ab_raw = []
    for e in e41:
        b = (33 * e) % 41  # 5 * 33 = 165 == 1 (mod 41)
        a = (e - 5 * b) // 41
        assert 41 * a + 5 * b == e
        ab_raw.append((a, b))
    # Shift `a` so all `a_i >= 0` (`Nat` exponents in Lean!)
    min_a = min(a for a, _ in ab_raw)
    ab = [(a - min_a, b) for a, b in ab_raw]
    assert all(a >= 0 and b >= 0 for a, b in ab)
    return bps, u_c, d_c, ab

pts_p3, u_p3, d_p3, ab_p3 = build_plateau3_cells()
assert len(pts_p3) == 47 and len(ab_p3) == 46

# Verify ALL 46 cell inequalities over ALL overlapping target pairs (ju, jd) in EXACT Fraction!
v_frac = [Fraction(1 << a, 1) * (RHO_RAW ** b) for a, b in ab_p3]
exact_eq_count = 0
slack_cells = []
for i in range(46):
    us, ds = u_p3[i], d_p3[i]
    rhs = RHO_RAW * v_frac[i]
    if us and ds:
        worst_lhs = Fraction(0)
        for ju in us:
            for jd in ds:
                lhs = v_frac[ju] + v_frac[jd]
                assert lhs <= rhs, f"2-child fail at cell {i} -> ({ju}, {jd})"
                if lhs > worst_lhs:
                    worst_lhs = lhs
        if worst_lhs == rhs:
            exact_eq_count += 1
        else:
            slack_cells.append((i, "two", ab_p3[i], us, ds, float(worst_lhs / rhs)))
    elif us:
        worst_lhs = max(v_frac[ju] for ju in us)
        assert worst_lhs <= rhs, f"u-child fail at cell {i}"
        if worst_lhs == rhs:
            exact_eq_count += 1
        else:
            slack_cells.append((i, "u", ab_p3[i], us, [], float(worst_lhs / rhs)))
    elif ds:
        worst_lhs = max(v_frac[jd] for jd in ds)
        assert worst_lhs <= rhs, f"d-child fail at cell {i}"
        if worst_lhs == rhs:
            exact_eq_count += 1
        else:
            slack_cells.append((i, "d", ab_p3[i], [], ds, float(worst_lhs / rhs)))
    else:
        raise AssertionError(f"Dead cell {i}")

assert exact_eq_count == 45 and len(slack_cells) == 1
sc = slack_cells[0]
sc_i, sc_kind = sc[0], sc[1]
assert 32 * (10000 ** 41) <= 10883 ** 41

# Verify exact CycleAmplitudeStrip.validStripWords_card_le hypotheses!
# Find cell i1 containing (3/4) * C' = 591 / 364!
three_q_C = Fraction(3, 4) * C_PRIME
i1_p3 = None
for i in range(46):
    if pts_p3[i] <= three_q_C < pts_p3[i + 1]:
        i1_p3 = i
        break
assert i1_p3 is not None
v_min = min(v_frac)
v_max = max(v_frac)
idx_vmin = v_frac.index(v_min)
idx_vmax = v_frac.index(v_max)
# Normalized weights v_norm(i) = v_frac[i] / v_min >= 1:
# Need: rho <= v_norm(i1)  AND  v_norm(0) * (v_norm(i1) / rho) <= 2!
v_norm_i1 = v_frac[i1_p3] / v_min
v_norm_0  = v_frac[0] / v_min
C_w_i1 = v_norm_0 * (v_norm_i1 / RHO_RAW)
C_w_2  = v_frac[0] * v_frac[45] / (v_min * v_min * RHO_RAW)
C_w_ratio = v_max / v_min
assert RHO_RAW <= v_norm_i1, f"Need rho <= v_norm(i1), got {float(v_norm_i1)}"
assert C_w_i1 < 3, f"Need v_norm(0)*(v_norm(i1)/rho) <= 3, got {float(C_w_i1)}"
assert C_w_2 < 2
# Compute min b for each value of a in ab_p3 (to help Lean prove ∀ i, w_min <= w i cleanly!)
min_b_by_a = {}
for a, b in ab_p3:
    if a not in min_b_by_a or b < min_b_by_a[a]:
        min_b_by_a[a] = b

# ==============================================================================
# PART 4: EXACT 5-STEP CF BOOTSTRAP & GIANT CONVERGENTS + MACHIN ATANH CONSTANTS
# ==============================================================================

# Compute exact log 2 and log 3 to 420 digits via Decimal
LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()
ALPHA_23 = LN3 / LN2  # log_2(3) = 1.584962500721156...

# Compute continued fraction convergents (p_n, q_n) of log_2(3) up to q_n > 10^180
def compute_cf_log2_3(max_digits=185):
    x = ALPHA_23
    a_list = []
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    convs = []
    idx = 0
    while True:
        a = int(x)
        p = a * p_prev1 + p_prev2
        q = a * q_prev1 + q_prev2
        a_list.append(a)
        convs.append((idx, a, p, q))
        if len(str(q)) > max_digits:
            break
        frac = x - Decimal(a)
        if frac == 0:
            break
        x = Decimal(1) / frac
        p_prev2, p_prev1 = p_prev1, p
        q_prev2, q_prev1 = q_prev1, q
        idx += 1
    return convs

convs = compute_cf_log2_3(185)
# Verify CycleAmplitudeStrip.lean's #143 matches!
# Remember: in CycleAmplitudeStrip, p1*q0 = p0*q1 + 1, p0*log 2 < q0*log 3, p1*log 2 > q1*log 3.
# Since log_2(3) = [1; 1, 1, 2, 2, 3, ...], even idx has p/q < log_2(3), odd idx has p/q > log_2(3)!
# Verify p_{odd}*q_{even} - p_{even}*q_{odd} = +1:
for i in range(1, len(convs)):
    idx0, _, p0, q0 = convs[i - 1]
    idx1, _, p1, q1 = convs[i]
    if idx1 % 2 == 1:
        assert p1 * q0 == p0 * q1 + 1
        assert Decimal(p0) * LN2 < Decimal(q0) * LN3
        assert Decimal(p1) * LN2 > Decimal(q1) * LN3

# Exact Machin fixed-point helpers (IDENTICAL to CycleAmplitudeStrip.lean!)
def atanhInvLoBlock(D, a, lo, n):
    acc = 0
    for k in range(n):
        t = 2 * (lo + k) + 1
        acc += (2 * D) // (t * (a ** t))
    return acc

def atanhInvHiBlock(D, a, lo, n):
    acc = 0
    for k in range(n):
        t = 2 * (lo + k) + 1
        acc += (2 * D) // (t * (a ** t)) + 1
    return acc

def atanhInvTailHiNum(D, a, N):
    den = (2 * N + 1) * (a ** (2 * N + 1)) * (a * a - 1)
    return (2 * a * a * D) // den + 1

def build_machin_and_cf(target_log10_Kmax, k_start_prev, e_pow2_prev, digits_pub, guard_digits=6):
    """
    Pick the smallest odd-index convergent (p1, q1) with q1 + q0 >= 10^(ceil(target_log10_Kmax) + 2),
    build exact Machin brackets at precision 10^digits_pub (internal D = 10^(digits_pub + guard_digits)),
    and verify ALL 4 Nat.ble inequalities!
    """
    target_q = 10 ** (math.ceil(target_log10_Kmax) + 2)
    chosen = None
    for i in range(1, len(convs)):
        idx0, _, p0, q0 = convs[i - 1]
        idx1, _, p1, q1 = convs[i]
        if idx1 % 2 == 1 and q1 + q0 >= target_q:
            chosen = (idx1, p0, q0, p1, q1)
            break
    assert chosen is not None
    idx1, p0, q0, p1, q1 = chosen
    assert p1 * q0 == p0 * q1 + 1

    # Compute required N_7 and N_17 for internal precision D_int = 10^(digits_pub + guard_digits)
    D_exp = digits_pub + guard_digits
    D_int = 10 ** D_exp
    # Pick clean block counts (block size <= 48) so tail < 10
    N7_blocks = 4
    N7_blk = math.ceil((D_exp / (2 * math.log10(7))) / N7_blocks) + 2
    while N7_blk > 48:
        N7_blocks += 1
        N7_blk = math.ceil((D_exp / (2 * math.log10(7))) / N7_blocks) + 2
    N7 = N7_blocks * N7_blk
    assert atanhInvTailHiNum(D_int, 7, N7) <= 10

    N17_blocks = 3
    N17_blk = math.ceil((D_exp / (2 * math.log10(17))) / N17_blocks) + 2
    while N17_blk > 48:
        N17_blocks += 1
        N17_blk = math.ceil((D_exp / (2 * math.log10(17))) / N17_blocks) + 2
    N17 = N17_blocks * N17_blk
    assert atanhInvTailHiNum(D_int, 17, N17) <= 10

    l43Lo = sum(atanhInvLoBlock(D_int, 7, b * N7_blk, N7_blk) for b in range(N7_blocks))
    l43Hi = sum(atanhInvHiBlock(D_int, 7, b * N7_blk, N7_blk) for b in range(N7_blocks)) + atanhInvTailHiNum(D_int, 7, N7)
    l98Lo = sum(atanhInvLoBlock(D_int, 17, b * N17_blk, N17_blk) for b in range(N17_blocks))
    l98Hi = sum(atanhInvHiBlock(D_int, 17, b * N17_blk, N17_blk) for b in range(N17_blocks)) + atanhInvTailHiNum(D_int, 17, N17)

    raw_l2_lo = 2 * l43Lo + l98Lo
    raw_l2_hi = 2 * l43Hi + l98Hi
    raw_l3_lo = 3 * l43Lo + 2 * l98Lo
    raw_l3_hi = 3 * l43Hi + 2 * l98Hi

    scale_guard = 10 ** guard_digits
    log2NumLo = raw_l2_lo // scale_guard
    log2NumHi = (raw_l2_hi + scale_guard - 1) // scale_guard
    log3NumLo = raw_l3_lo // scale_guard
    log3NumHi = (raw_l3_hi + scale_guard - 1) // scale_guard

    # Verify the 4 Machin Nat.ble checks!
    assert log2NumLo * scale_guard <= raw_l2_lo
    assert raw_l2_hi <= log2NumHi * scale_guard
    assert log3NumLo * scale_guard <= raw_l3_lo
    assert raw_l3_hi <= log3NumHi * scale_guard
    # Verify bracket width is 1 ULP!
    assert log2NumHi - log2NumLo <= 1
    assert log3NumHi - log3NumLo <= 1
    # Cross-check against 420-digit Decimal
    ten_pub = Decimal(10) ** digits_pub
    assert Decimal(log2NumLo) / ten_pub < LN2 < Decimal(log2NumHi) / ten_pub
    assert Decimal(log3NumLo) / ten_pub < LN3 < Decimal(log3NumHi) / ten_pub

    # Verify CF Nat.ble inequalities!
    # 1. low_nat: p0 * log2NumHi <= q0 * log3NumLo
    assert p0 * log2NumHi <= q0 * log3NumLo, f"Not enough precision ({digits_pub}d) for low_nat!"
    # 2. gap_nat: q1 * log3NumHi + c_gap <= p1 * log2NumLo
    raw_gap = p1 * log2NumLo - q1 * log3NumHi
    assert raw_gap > 0, f"Not enough precision ({digits_pub}d) for gap_nat!"
    # Round c_gap down cleanly to 3 leading digits * 10^e
    gap_str = str(raw_gap)
    if len(gap_str) > 4:
        c_gap = int(gap_str[:3]) * (10 ** (len(gap_str) - 3))
    else:
        c_gap = raw_gap
    assert c_gap > 0 and q1 * log3NumHi + c_gap <= p1 * log2NumLo
    # 3. dom_nat: q1 * 10^digits_pub <= k_start_prev * c_gap * 2^e_pow2_prev
    assert q1 * (10 ** digits_pub) <= k_start_prev * c_gap * (1 << e_pow2_prev), "dom_nat failed!"
    return {
        "idx1": idx1, "p0": p0, "q0": q0, "p1": p1, "q1": q1, "q_sum": q1 + q0,
        "c_gap": c_gap, "digits_pub": digits_pub, "guard_digits": guard_digits, "D_exp": D_exp,
        "N7_blocks": N7_blocks, "N7_blk": N7_blk, "N7": N7,
        "N17_blocks": N17_blocks, "N17_blk": N17_blk, "N17": N17,
        "log2NumLo": log2NumLo, "log2NumHi": log2NumHi,
        "log3NumLo": log3NumLo, "log3NumHi": log3NumHi,
        "e_pow2": e_pow2_prev,
    }

# Exact 5-step bootstrap verification for Plateau III (rho_raw = 10883/10000, k <= 2*(r+1)*rho_raw^r)
K_STEP0 = 2966
K_STEP1 = 16266
K_STEP2 = 202998658633
K_STEP3 = 3473229337418774934657366
K_STEP4 = 947536599007220656057615169807932347037770692536181482182292692607829

def min_r_for_k(k_thresh, rho, pref=3):
    # Fast exact binary search using integer comparison: pref*(r+1)*num^r < k_thresh*den^r
    num, den = rho.numerator, rho.denominator
    lo, hi = 1, 2
    while pref * (hi + 1) * (num ** hi) < k_thresh * (den ** hi):
        lo = hi
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if pref * (mid + 1) * (num ** mid) < k_thresh * (den ** mid):
            lo = mid + 1
        else:
            hi = mid
    r = lo
    assert pref * r * (num ** (r - 1)) < k_thresh * (den ** (r - 1))
    assert pref * (r + 1) * (num ** r) >= k_thresh * (den ** r)
    return r

RHO_DIV3 = RHO_RAW / 3  # 10883 / 30000
# Note on Step 2: CycleAmplitudeStrip.cf_step_to_2e11 used e=80, whereas Plateau III gives r_min=55 (max_e=73).
# The EXACT same 50-digit CF #23 (p0, q0, p1, q1, c) already clears dom_nat at e=64 (9 bits to spare)!
assert 137528045312 * (10 ** 50) <= 16266 * 89800000000000000000000000000000000000 * (1 << 64)

bootstrap_steps = []
for step_name, k_lo, e_need in [
    ("Step 1 (2966 -> 16266, reuse cf_step_to_16266)", K_STEP0, 29),
    ("Step 2 (16266 -> 2.03e11, CF #23 with e=64 via Log23CF.real_farey_push_of_nat_certs!)", K_STEP1, 64),
    ("Step 3 (2.03e11 -> 3.47e24, reuse cf_step_to_3e24)", K_STEP2, 149),
    ("Step 4 (3.47e24 -> 9.48e68, reuse cf_step_to_9e68)", K_STEP3, 600),
    ("Step 5 (9.48e68 -> >10^150..169, NEW Step-5 giant CF with e=1200)", K_STEP4, 1200),
]:
    r_min = min_r_for_k(k_lo, RHO_RAW, pref=3)
    # Check 2^e_need * (3 * (r_min + 1) * (10883/30000)^r_min) <= 1 in EXACT Fraction!
    prod_val = Fraction(1 << e_need, 1) * 3 * (r_min + 1) * (RHO_DIV3 ** r_min)
    assert prod_val <= 1, f"{step_name} failed at r_min={r_min}, e={e_need}!"
    max_e = int(math.floor(-math.log2(float(3 * (r_min + 1))) - r_min * math.log2(float(RHO_DIV3))))
    bootstrap_steps.append((step_name, k_lo, r_min, e_need, max_e))

# Exact Plateau III pure-power period law parameters (matching CycleAmplitudeStrip.lean lines 1630-1699)
# With rho_eff = 5443 / 5000 = 10886 / 10000 and prefactor 3 (from v_norm(0)*v_norm(i1)/rho = 2.6201 < 3):
RHO_EFF = Fraction(5443, 5000) # 10886 / 10000
QR_P3 = RHO_EFF / RHO_RAW      # 10886 / 10883
A_LOG_QR = Fraction(3, 10886)
assert Decimal(A_LOG_QR.numerator) / Decimal(A_LOG_QR.denominator) < (Decimal(10886) / Decimal(10883)).ln()
C_R_EXACT = QR_P3 / (Fraction(65, 24) * A_LOG_QR) # = 1340.37...
C_R_CLEAN = 1341
assert C_R_EXACT < C_R_CLEAN
# Multiply by pref = 3 => k <= 4023 * (5443 / 5000)^r
# Multiply by 2^(log(5443/5000)/log 3): exact = 2^0.07727248... = 1.0550226 < 4300 / 4023 = 1.06885!
BETA_EXACT = float((Decimal(5443) / Decimal(5000)).ln() / LN3)
assert 2.0 ** BETA_EXACT < 4300.0 / 4023.0
BETA_HI = Fraction(77273, 1000000)
assert Decimal(BETA_HI.numerator) / Decimal(BETA_HI.denominator) > (Decimal(5443) / Decimal(5000)).ln() / LN3
# Verify 2^(BETA_HI) <= 4300 / 4023 cleanly via elementary log bound:
#   (7/10) * (77273/1000000) = 0.0540911 < 277 / 4300 = 0.064418 <= log(4300 / 4023)!
assert Fraction(7, 10) * BETA_HI < Fraction(4300 - 4023, 4300)
C_STRIP_P3 = 4300  # Clean integer: k <= 4300 * n_min^(log(5443/5000) / log 3) <= 4300 * n_min^(77273/1000000)

# Now compute exact analytic contradiction exponent & K_max for ALL THREE kappa choices,
# AND build exact Step-5 CF convergent + Machin atanh certs for PRIMARY (104/9) and ALT_A (289/25) and ALT_B (58/5)!
cf_certs = {}
for label, p_k, q_k, t_hom, t_3t, _, _, _ in kappa_summaries:
    exp_k_rat = Fraction(1, 1) - BETA_HI * (Fraction(1, 1) + Fraction(p_k, q_k))
    assert exp_k_rat > 0
    # Clean 1-line power bounds:
    #   4300^3 = 79,507,000,000 < 10^11  =>  4300 < 10^(11/3) = 10^(3.6667)
    #   (10^12 / 3)^5 < 10^58            =>  10^12 / 3 < 10^(58/5) = 10^(11.6)
    assert 4300 ** 3 < 10 ** 11
    assert (Fraction(10**12, 3) ** 5) < Fraction(10**58, 1)
    rhs_exp10 = Fraction(11, 3) + Fraction(58, 5) * BETA_HI # = 3.66667 + 0.89637 = 4.5630335
    log10_Kmax_rat = rhs_exp10 / exp_k_rat
    log10_Kmax_exact = float(log10_Kmax_rat)
    d_pub = 2 * (math.ceil(log10_Kmax_exact) + 3) + 10
    d_pub = ((d_pub + 4) // 5) * 5
    cert = build_machin_and_cf(log10_Kmax_exact, K_STEP4, 1200, d_pub, guard_digits=6)
    E_contra = math.ceil(log10_Kmax_exact) + 1
    assert 10 ** E_contra <= cert["q_sum"]
    assert Fraction(E_contra, 1) * exp_k_rat > rhs_exp10
    cert["exp_k_rat"] = exp_k_rat
    cert["rhs_exp10"] = rhs_exp10
    cert["log10_Kmax_rat"] = log10_Kmax_rat
    cert["E_contra"] = E_contra
    cf_certs[(p_k, q_k)] = cert

elapsed = time.time() - t_start

# ==============================================================================
# WRITE CLEAN, MACHINE-CHECKED REPORT FILE: experiments/smooth27720_cert_data.txt
# ==============================================================================

lines = []
def W(s=""):
    lines.append(s)

W("================================================================================")
W("EXACT LEAN-READY CERTIFICATE DATA: SMOOTH-27720 + RHIN + PLATEAU III (C=2.164)")
W("Generated & 100% verified in exact int / Fraction / 420-digit Decimal by:")
W("  experiments/export_smooth27720_cert.py")
W("================================================================================")
W("")
W("EXECUTIVE SUMMARY & RECOMMENDED TARGETS")
W("--------------------------------------------------------------------------------")
W("1. For @lean-setup (`Collatz/SmoothChebyshevLcm.lean`):")
W("   Target theorem: `smooth27720_lcm_le_exp`:")
W("     forall N : Nat, 1 <= N -> ((Finset.Icc 1 N).lcm id : Real) <= Real.exp ((1046 / 1000 : Real) * N)")
W("   - Exact 56-term M=27720, K=3, A=420 identity (22 pos terms d<=1155, 34 neg terms d<=27720).")
W("   - Single recursion: `lcmUpTo(N)^3 | S(N) * lcmUpTo(N / 420)^3` (NO cheb30 aux, NO 3-flip!).")
W("   - TWO 100% verified analytic strategies (pick whichever is fastest to formalize!):")
W("     * STRATEGY 1 (ZERO mod-27720 log check, ZERO pairing, ZERO pi bound!):")
W("       1-line C0=5 shift: sum c_d r_d log d = sum c_d r_d (log d - 5) - 5*g(N).")
W("       Closes alpha = 1046/1000 at N0 = 65,536 (chebCheckTree depth 16, ~12s),")
W(f"       EVEN dropping -27*L0 <= 0 (zero pi bound!) with surplus {float(rhs_at_65k - lhs_at_65k_nopi):.2f} (with pi>3: {float(rhs_at_65k - lhs_at_65k_pi3):.2f})!")
W("     * STRATEGY 2 (Joint mod-27720 rfl check inside the EXISTING m < 27720 g(m) tree!):")
W("       Adds 1 integer check inside the existing [0, 27720) binary tree for g(m).")
W("       Closes alpha = 1046/1000 at N0 = 32,768 (chebCheckTree depth 15, ~6s),")
W(f"       EVEN dropping -27*L0 <= 0 (zero pi bound!) with surplus {float(slope_rem_32k*N0_S2 - (C_S2_nopi_clean - Fraction(27,2))):.2f} (with pi>3: {float(slope_rem_32k*N0_S2 - (C_S2_pi3_clean - Fraction(27,2))):.2f})!")
W("   - Base-case `chebStepFactor` + `chebLogBoundScaled` (scale=10000, target 10460*n):")
W("     0 violations across ALL 1 <= n <= 65,536 (max 1.039099 at n=113).")
W("     IMPORTANT FUEL UPDATE vs ChebyshevLcm.lean:")
W("       * For N <= 32,768 (depth 15): stripFuel=15, findDivFuel=88,  floorLog2Fuel=15")
W("       * For N <= 65,536 (depth 16): stripFuel=16, findDivFuel=126, floorLog2Fuel=16")
W("")
W("2. For @strategy-cycles (`Collatz/SmoothRhinPlateau3.lean`):")
W("   - Exact 7-step odd-b Rhin constants at alpha = 1046/1000:")
W("     rhinExp1046Rat  = 284625 / 100000 (= 2277 / 800)")
W("     rhinExp10460Rat = 34891552 / 1000 (= 4361444 / 125)")
W("     EBaseRat = 949704431 / 15625000000,  QBaseRat = 112804387616000")
W("     Exact asymptotic kappa = 11.55398892.")
W("   - THREE verified rational exponents kappa = p/q (ALL have c_hom = 10^-12, c_3 = 10^-32!):")
for label, p_k, q_k, t_hom, t_3t, _, _, _ in kappa_summaries:
    c = cf_certs[(p_k, q_k)]
    W(f"     * {label}: kappa = {p_k} / {q_k} = {p_k/q_k:.6f} (q={q_k}, p={p_k}):")
    W(f"       Plateau III log10(K_max) < {float(c['log10_Kmax_rat']):.2f} -> cleared by CF #{c['idx1']} (q_sum ~ 10^{math.log10(c['q_sum']):.2f}),")
    W(f"       needing {c['digits_pub']}-digit Machin log 2, log 3 (atanh(1/7): {c['N7_blocks']}x{c['N7_blk']}={c['N7']}, atanh(1/17): {c['N17_blocks']}x{c['N17_blk']}={c['N17']}).")
W("   - IMPORTANT SMALL-k CATCH FOR RhinIntegral REUSE:")
W("     At alpha = 1046/1000, E0HomRat(0) = 5588/10^5, so 2 * 7 * E0HomRat(0) = 0.7823 < 1,")
W("     while 2 * 9 * E0HomRat(0) = 1.0058 > 1! Therefore handle `k <= 8` (not `k <= 6`) in")
W("     `log2_log3_small_k` so `hm_ge1 : 1 <= m` holds for all `k >= 9`!")
W("     (Verified: for ALL 1 <= k <= 9, S >= 1, |S log 2 - k log 3| >= 0.05212 > 1/20 >> 10^-12!)")
W("   - Exact 47-breakpoint / 46-cell closed-form Plateau III certificate on [1, 197/91):")
W("     C = 541/250 = 2.164 < C' = 197/91 < 3^19 / 2^29, rho_raw = 10883/10000,")
W(f"     45/46 cells exact `==`, 1/46 cell (cell {sc_i}) via single `32 * 10000^41 <= 10883^41`!")
W("     Pure-power period law: k <= 4300 * n_min^(log(5443/5000)/log 3) <= 4300 * n_min^(77273/1000000).")
W("   - Exact 5-step CF bootstrap (prefactor 3 from v_norm(0)*v_norm(i1)/rho = 2.6201 < 3):")
W("     Steps 1, 3, 4 REUSE cf_step_to_{16266,3e24,9e68} VERBATIM; Step 2 uses the SAME 50-digit")
W(f"     CF #23 pair with e=64 (since r_min=55 gives max_e=73 < 80! Huge catch!), then ONE Step-5")
W(f"     giant CF jump from 9.475e68 (r >= {bootstrap_steps[-1][2]} => 2^1200 * Lambda <= 1, max 2^{bootstrap_steps[-1][4]}) past K_max!")
W("")
W("================================================================================")
W("SECTION 1: SMOOTH-27720 CHEBYSHEV-SYLVESTER DATA (`Collatz/SmoothChebyshevLcm.lean`)")
W("================================================================================")
W("")
W("1.1 Exact 56-term coefficients (d, c_d) with M = 27720, K = 3, A = 420:")
W(f"    #terms = {len(SYL27720)} (22 positive, 34 negative), sum(c_d) = {sum_c}, L1 = {L1_c}")
W(f"    sum(c_d / d) = 0 (EXACT), sum_{{c>0}} c_d = 68, sum_{{c<0}} c_d = -95")
W("    Positive terms (22, max d = 1155):")
W("      " + ", ".join(f"({d}, {c})" for d, c in pos_terms))
W("    Negative terms (34, max d = 27720):")
W("      " + ", ".join(f"({d}, {c})" for d, c in neg_terms))
W("")
W("    Lean list format `smooth27720Coeffs : List (Nat x Int) :=`")
chunks = [items_sorted[i:i+8] for i in range(0, len(items_sorted), 8)]
for idx_ch, ch in enumerate(chunks):
    pref = "      [" if idx_ch == 0 else "       "
    suf = "]" if idx_ch == len(chunks) - 1 else ","
    W(pref + ", ".join(f"({d}, {c})" for d, c in ch) + suf)
W("")
W("1.2 Exact 5-prime rational decompositions (27720 = 2^3 * 3^2 * 5 * 7 * 11):")
W("    Every d | 27720 has log d = e2*log 2 + e3*log 3 + e5*log 5 + e7*log 7 + e11*log 11.")
W("    A_27720 = sum_d (-c_d / d) * log d = sum_p r_p * log p:")
for i, p in enumerate(PRIMES5):
    W(f"      r_{p:2d} = {r_A[i].numerator} / {r_A[i].denominator}  ({float(r_A[i]):+.12f})")
W(f"    A_27720 exact       = {str(A_27720_dec)[:24]}")
W(f"    A_27720 / 3 exact   = {str(A_27720_dec / 3)[:24]}")
W(f"    alpha_hi asymptotic = (A_27720 / 3) / (419 / 420) = {str((A_27720_dec / 3) * Decimal(420) / Decimal(419))[:24]}")
W(f"    A_27720 upper (from 10^-6 prime logs) = {A_27720_hi_exact} = {float(A_27720_hi_exact):.10f}")
W(f"    A_27720 clean upper rational          = {A_27720_hi_clean} = 312710 / 100000 (= 3.12710)")
W("")
W("    H_27720 = -0.5 * sum_d c_d * log d = sum_p s_p * log p:")
for i, p in enumerate(PRIMES5):
    W(f"      s_{p:2d} = {s_H[i].numerator} / {s_H[i].denominator}  ({float(s_H[i]):+.12f})")
W(f"    H_27720 exact       = {str(H_27720_dec)[:24]}")
W(f"    H_27720 upper (from 10^-6 prime logs) = {H_27720_hi_exact} = {float(H_27720_hi_exact):.10f}")
W(f"    H_27720 clean upper rational          = {H_27720_hi_clean} = 8830 / 100 (= 88.30)")
W("")
W("    Verified 10^-6 rational brackets on log 2, log 3, log 5, log 7, log 11:")
for i, p in enumerate(PRIMES5):
    W(f"      {LOG5_LO[i]} < log {p:2d} < {LOG5_HI[i]}   (exact {str(LOG_P_DEC[i])[:14]})")
W("")
W("1.3 Exact periodic step function g(m) = sum c_d * (m / d) on [0, 27720):")
W(f"    min_{{0 <= m < 27720}} g(m) = {g_min_all}   (g(0) = {g_arr[0]})")
W(f"    max_{{0 <= m < 27720}} g(m) = {g_max_all}  (g(27719) = {g_arr[27719]})")
W(f"    min_{{1 <= m < 420}}   g(m) = {g_min_cut}   (first drop below 3 is g(420) = {g_arr[420]})")
W("    Symmetry verified: g(27719 - m) = 27 - g(m) for all 0 <= m < 27720.")
W("    Consequence: for every prime p and N >= 1,")
W("      3 * (v_p(lcmUpTo N) - v_p(lcmUpTo (N / 420))) <= v_p(S(N)),")
W("    hence `lcmUpTo(N)^3 | S(N) * lcmUpTo(N / 420)^3`!")
W("    Target induction slope for alpha = 1046/1000:")
W(f"      3 * (1046/1000) * (419/420) = {TARGET_SLOPE} = 438274 / 140000 = {float(TARGET_SLOPE):.10f}")
W(f"      Headroom over A_hi=3.12710  = {HEADROOM_S1} = 24 / 7000 = {float(HEADROOM_S1):.10f}")
W("")
W("1.4 Analytic Robbins + MVT Bound on log S(N) — TWO Verified Lean Proof Strategies:")
W("")
W("    [STRATEGY 1: ZERO mod-27720 log check, ZERO pairing, ZERO pi bound! (N0 = 65,536, depth 16)]")
W("    Rewrite: sum c_d r_d log d = sum c_d r_d (log d - 5) - 5 * g(N)   [1 line of `ring`!]")
W("    For d <= 148: log d < 5 (verified by LOG5_HI); for d >= 149: log d > 5 (verified by LOG5_LO).")
W("    Drop all terms with c_d*(log d - 5) < 0, bound remaining by (1 - 1/d):")
W(f"      b_r(5) exact upper (from 10^-6 logs) = {float(b_r5_exact_q):.8f} < 91 (= {b_r5_hi_clean})")
W("    Tail error for ALL N >= 65,536:")
W(f"      err_pos_log <= {float(err_pos_log_65k):.6f}, err_pos_rob <= {float(err_pos_rob_65k):.6f}, err_neg_inv <= {float(err_neg_inv_65k):.6f}")
W(f"      err_tail(65536) = {float(err_tail_65k):.6f} < 16/10 (= 1.6)")
W("    Total bound for N >= 65,536: log S(N) <= (312710/100000)*N + (27/2)*log N + C_S1:")
W(f"      * With pi > 3 (-27*L0 <= -24.188): C_S1 <= {float(C_S1_pi3_exact):.6f} < 22")
W(f"      * With ZERO pi (-27*L0 <= 0):      C_S1 <= {float(C_S1_nopi_exact):.6f} < 46")
W("    Linearization via log N <= 16*log(2) - 1 + N/65536 for ALL N >= 65,536:")
W(f"      Remaining slope = 24/7000 - 27/131072 = {float(slope_rem_65k):.10f} > 0")
W(f"      RHS at N=65536  = slope_rem * 65536   = {float(rhs_at_65k):.4f}")
W(f"      LHS (with pi>3) = (27/2)*(16*LOG5_HI[0] - 1) + 22 = {float(lhs_at_65k_pi3):.4f}  (surplus {float(rhs_at_65k - lhs_at_65k_pi3):.4f}!)")
W(f"      LHS (ZERO pi!)  = (27/2)*(16*LOG5_HI[0] - 1) + 46 = {float(lhs_at_65k_nopi):.4f}  (surplus {float(rhs_at_65k - lhs_at_65k_nopi):.4f}!)")
W("")
W("    [STRATEGY 2: Joint mod-27720 binary-tree rfl check (N0 = 32,768, depth 15)]")
W("    Split: (g(N) - 27/2)*log N + sum c_d r_d log d")
W("           = (g(N) - 27/2)*(log N - 15*log 2) + J(N % 27720)")
W("    where J(m) = (g(m) - 27/2)*(15*log 2) + sum c_d ((m%d)/d) log d.")
W("    Certified integer upper bound on 2 * 27720 * 10^6 * J(m) over ALL 0 <= m < 27720:")
W(f"      max_{{m < 27720}} scaled J(m) = {max_joint_scaled} (at m = {max_joint_m})")
W(f"      => J(m) <= {float(max_joint_rat):.6f} < 12  (provable by depth-15 binary-tree rfl!)")
W("    Tail error for ALL N >= 32,768:")
W(f"      err_pos_log <= {float(err_pos_log_32k):.6f}, err_pos_rob <= {float(err_pos_rob_32k):.6f}, err_neg_inv <= {float(err_neg_inv_32k):.6f}")
W(f"      err_tail(32768) = {float(err_tail_32k):.6f} < 32/10 (= 3.2)")
W("    Total bound for N >= 32,768: log S(N) <= (312710/100000)*N + (27/2)*(log N - 15*log 2) + C_S2:")
W(f"      * With pi > 3: C_S2 <= {float(C_S2_pi3_exact):.6f} < 80")
W(f"      * With ZERO pi: C_S2 <= {float(C_S2_nopi_exact):.6f} < 104")
W("    Linearization via log N - 15*log 2 <= N/32768 - 1 for ALL N >= 32,768:")
W(f"      Remaining slope = 24/7000 - 27/65536  = {float(slope_rem_32k):.10f} > 0")
W(f"      RHS at N=32768  = slope_rem * 32768   = {float(slope_rem_32k * N0_S2):.4f}")
W(f"      LHS (with pi>3) = 80 - 27/2  = {float(C_S2_pi3_clean - Fraction(27,2)):.4f}  (surplus {float(slope_rem_32k*N0_S2 - (C_S2_pi3_clean - Fraction(27,2))):.4f}!)")
W(f"      LHS (ZERO pi!)  = 104 - 27/2 = {float(C_S2_nopi_clean - Fraction(27,2)):.4f}  (surplus {float(slope_rem_32k*N0_S2 - (C_S2_nopi_clean - Fraction(27,2))):.4f}!)")
W("")
W("1.5 Base-Case `chebCheckTree` Verification (`scale = 10000`, target `10460 * n`):")
W(f"    Verified 0 violations across ALL 0 <= n <= 65,536 (max acc/(10000*n) = {max_ratio_base:.6f} at n = {max_ratio_n}).")
W("    Exact accumulator checkpoints:")
for k_n in (27719, 27720, 32767, 32768, 65535, 65536):
    W(f"      acc({k_n:5d}) = {acc_at[k_n]:10d}  <= {10460*k_n:10d}  (ratio = {acc_at[k_n]/(10000*k_n):.6f})")
W("    Required fuel parameters (larger than ChebyshevLcm.lean's 8192 limits!):")
W("      * For depth 15 (N < 32,768): chebStripPow fuel=15, chebFindSmallDiv fuel=88,  chebFloorLog2Aux fuel=15")
W("      * For depth 16 (N < 65,536): chebStripPow fuel=16, chebFindSmallDiv fuel=126, chebFloorLog2Aux fuel=16")
W("")
W("================================================================================")
W("SECTION 2: SMOOTH-27720 RHIN 7-STEP ODD-b CONSTANTS (`Collatz/SmoothRhinPlateau3.lean`)")
W("================================================================================")
W("")
W("2.1 Exponential upper bounds at alpha = 1046 / 1000:")
W(f"    rhinExp1046Rat  : Rat := 284625 / 100000     -- = 2277 / 800     (exact exp(1.046)  = {str(Decimal('1.046').exp())[:18]})")
W(f"    rhinExp10460Rat : Rat := 34891552 / 1000     -- = 4361444 / 125  (exact exp(10.46)  = {str(Decimal('10.46').exp())[:18]})")
W("    Clean proof via Mathlib `Real.exp_one_lt_d9` (`e < 27182818286 / 10^10`) + `Real.exp_bound'`:")
W("      * exp(1046/1000)  = exp(1) * exp(23/500)  < (27182818286/10^10) * exp_taylor_ub(23/500, n=6)  < 284625/100000  [VERIFIED]")
W("      * exp(10460/1000) = exp(1)^10 * exp(23/50) < (27182818286/10^10)^10 * exp_taylor_ub(23/50, n=10) < 34891552/1000 [VERIFIED]")
W("    Reusing RhinIntegral.lean `rhinMRat = 1742 / 10^9`, `rhinQRat = 3233000000`:")
W(f"    EBaseRat = rhinExp10460Rat * rhinMRat = {EBaseRat.numerator} / {EBaseRat.denominator}   (= {float(EBaseRat):.12f})")
W(f"    QBaseRat = rhinExp10460Rat * rhinQRat = {QBaseRat.numerator}   (= {float(QBaseRat):.6e})")
W(f"    Exact asymptotic kappa = log(QBaseRat) / (-log(EBaseRat)) = {math.log(float(QBaseRat))/(-math.log(float(EBaseRat))):.8f}")
W("")
W("2.2 Exact 4-digit rational envelopes E0HomRat, Q0HomRat, E03tRat, Q03tRat (Fin 7 -> Rat):")
W("    (All verified `>= raw` in exact Fraction arithmetic against `odd7Tuple` & `odd7IntBoundSpec`!)")
W("    E0HomRat:")
for s in range(7):
    n, e, _ = E0Hom[s]
    W(f"      | <{s}, _> => {n} / 10 ^ {-e}")
W("    Q0HomRat:")
for s in range(7):
    n, e, _ = Q0Hom[s]
    W(f"      | <{s}, _> => {n} * 10 ^ {e}")
W("    E03tRat:")
for s in range(7):
    n, e, _ = E03t[s]
    W(f"      | <{s}, _> => {n} / 10 ^ {-e}")
W("    Q03tRat:")
for s in range(7):
    n, e, _ = Q03t[s]
    W(f"      | <{s}, _> => {n} * 10 ^ {e}")
W("")
W("2.3 Verified Rational Exponents kappa = p/q and Envelope Bounds (ALL 7 steps + base verified in exact int!):")
for label, p_k, q_k, t_hom, t_3t, lh, l3, k_min in kappa_summaries:
    W(f"    [{label}] kappa = {p_k} / {q_k} = {p_k/q_k:.6f}:")
    W(f"      Base check: QBaseRat^{q_k} * EBaseRat^{p_k} < 1   [VERIFIED exact Nat.ble]")
    W(f"      Homogeneous measure:   10^(-{t_hom}) * k^(-{p_k}/{q_k}) <= |S log 2 - k log 3|   (max log10/q = {lh:.4f} < {t_hom})")
    W(f"      Inhomogeneous 3-term:  10^(-{t_3t}) * H^(-{p_k}/{q_k}) <= |a + b log 2 + c log 3| (max log10/q = {l3:.4f} < {t_3t})")
    W(f"      Syracuse cycle period: n_min < (10^{t_hom}/3) * k^({p_k+q_k}/{q_k})  =>  k > c * n_min^({q_k}/{p_k+q_k}) = n_min^{q_k/(p_k+q_k):.6f}")
    W(f"      Small-k cutoff: handle 1 <= k <= {k_min-1} directly (since 2*{k_min}*E0HomRat(0) > 1; min gap on k<=9 is {min_small_k_gap:.5f} > 1/20)!")
W("")
W("    VERIFIED `RhinIntegral.lean` PUBLIC EXPORTS (reuse directly, zero re-proving!):")
W("      PUBLIC: `lcm_mul_rhinP1_int`, `lcm_mul_rhinP2_int`, `rhinInt1_eq`, `rhinInt2_eq`,")
W("              `rhinQ_abs_le`, `exists_nonzero_hom_odd_b`, `exists_nonzero_inhom`,")
W("              `rhinMRat`, `rhinQRat`, `rhinInt1_step_le`, `rhinInt2_step_le`.")
W("      PRIVATE (need local copy of the 7-tuple base bounds): `odd7Tuple`, `odd7IntBoundSpec`, `odd7_base_int_bound`.")
W("")
W("================================================================================")
W("SECTION 3: PLATEAU III 46-CELL STRIP CERTIFICATE (C = 541/250 = 2.164)")
W("================================================================================")
W("")
W(f"3.1 Parameters:")
W(f"    C       = 541 / 250 = 2.164")
W(f"    C'      = 197 / 91  = {float(C_PRIME):.12f}  (strictly < 3^19 / 2^29 = {float(Fraction(3**19, 2**29)):.12f})")
W(f"    rho_raw = 10883 / 10000 = 1.0883")
W(f"    rho_eff = 5443 / 5000 = 10886 / 10000 = 1.0886")
W(f"    #breakpoints = 47, #cells = 46")
W(f"    Exact cell verification: 45/46 exact `==`, 1/46 slack cell (cell {sc_i}) via single Nat inequality:")
W(f"      32 * 10000^41 <= 10883^41   [VERIFIED: {32*10000**41} <= {10883**41}]")
W(f"    Boundary/weight constants (for `CycleAmplitudeStrip.validStripWords_card_le`):")
W(f"      w_min at cell {idx_vmin:2d}: 2^{ab_p3[idx_vmin][0]} * rho^{ab_p3[idx_vmin][1]} = {float(v_min):.10f}")
W(f"      w_max at cell {idx_vmax:2d}: 2^{ab_p3[idx_vmax][0]} * rho^{ab_p3[idx_vmax][1]} = {float(v_max):.10f}")
W(f"      min b by a-value (for proving w_min <= w(i)): {sorted(min_b_by_a.items())}")
W(f"      Cell i1 containing (3/4)*C' = 591/364: i1 = {i1_p3} (interval [{pts_p3[i1_p3]}, {pts_p3[i1_p3+1]}))")
W(f"        w(i1) = 2^{ab_p3[i1_p3][0]} * rho^{ab_p3[i1_p3][1]},  v_norm(i1) = {float(v_norm_i1):.10f} >= rho = 1.0883 [VERIFIED]")
W(f"        v_norm(0) * (v_norm(i1) / rho) = {float(C_w_i1):.10f} < 3   [VERIFIED exact Fraction! Use pref=3 in Lean!]")
W(f"        v_norm(0) * (v_norm(45) / rho) = {float(C_w_2):.10f} < 2   [VERIFIED exact Fraction!]")
W(f"        v_max / v_min                  = {float(C_w_ratio):.10f}")
W("")
W("3.2 Exact 47 Rational Breakpoints p_0 < p_1 < ... < p_46 (1 = p_0, 197/91 = p_46):")
for i in range(0, 47, 5):
    row = ", ".join(f"[{j:2d}]={pts_p3[j].numerator}/{pts_p3[j].denominator}" for j in range(i, min(i+5, 47)))
    W("    " + row)
W("")
W("3.3 Exact 46-Cell Transition & Closed-Form Weight Table: (cell i, u_cells, d_cells, a_i, b_i)")
W("    (w(i) = 2^{a_i} * (10883/10000)^{b_i}; `[]` = branch out of [1, 197/91))")
for i in range(46):
    u_s = str(u_p3[i]).ljust(10)
    d_s = str(d_p3[i]).ljust(10)
    a_i, b_i = ab_p3[i]
    tag = "  <-- ONLY slack cell (32 <= rho^41)" if i == sc_i else ""
    W(f"    cell {i:2d}: u = {u_s}, d = {d_s}, (a, b) = ({a_i:2d}, {b_i:2d}){tag}")
W("")
W("3.4 Exact Pure-Power Period Law (matching CycleAmplitudeStrip.lean lines 1630-1699):")
W("    Exact strip bound: k <= 3 * (r + 1) * (10883 / 10000)^r  with 3^(r-1) <= n_min, 3^r <= 2*n_min.")
W("    Absorb (r + 1) using q = (5443/5000)/(10883/10000) = 10886/10883, a = 3/10886 <= log(q):")
W(f"      (r + 1) <= (q / ((65/24) * a)) * q^r = {float(C_R_EXACT):.4f} * q^r <= {C_R_CLEAN} * q^r")
W(f"      => k <= 4023 * (5443/5000)^r <= 4300 * n_min^(log(5443/5000)/log 3)")
W(f"      Exact log(5443/5000) / log 3 = {BETA_EXACT:.12f} < 77273 / 1000000")
W(f"      Verification of 2^(77273/1000000) <= 4300/4023:")
W(f"        (7/10)*(77273/1000000) = {float(Fraction(7,10)*BETA_HI):.7f} < 277/4300 = {277/4300:.7f} <= log(4300/4023) [VERIFIED]")
W(f"      => k <= 4300 * n_min^(77273 / 1000000)!")
W("")
W("================================================================================")
W("SECTION 4: EXACT 5-STEP CF BOOTSTRAP & GIANT STEP-5 CONVERGENTS + MACHIN LOGS")
W("================================================================================")
W("")
W("4.1 Exact 5-Step Bootstrap Chain for Plateau III (rho_raw = 10883/10000, prefactor 3):")
W("    Steps 1, 3, 4 REUSE `CycleAmplitudeStrip.cf_step_to_{16266,3e24,9e68}` VERBATIM; Step 2 uses CF #23 with e=64!")
for name, k_lo, r_min, e_need, max_e in bootstrap_steps:
    W(f"    * {name}:")
    W(f"        k_lo >= {k_lo}")
    W(f"        => r >= {r_min}   (3 * {r_min} * (10883/10000)^{r_min-1} < k_lo)")
    W(f"        => 2^{e_need} * Lambda <= 1   [VERIFIED exact Fraction! max safe 2-exp = {max_e}]")
W("")
W("4.2 Step-5 Giant CF Convergents & Certified Machin `atanh` Data (for ALL THREE kappa choices):")
W("    Machin identity: log 2 = 2*log(4/3) + log(9/8), log 3 = 3*log(4/3) + 2*log(9/8),")
W("    with log(4/3) = 2*atanh(1/7), log(9/8) = 2*atanh(1/17).")
W("    Block formulas IDENTICAL to `CycleAmplitudeStrip.atanhInvLoBlock` / `atanhInvHiBlock` / `atanhInvTailHiNum`!")
W("    Contradiction arithmetic (1-line powers!):")
W("      4300^3 < 10^11 => 4300 < 10^(11/3)")
W("      (10^12 / 3)^5 < 10^58 => 10^12 / 3 < 10^(58/5)")
W("      RHS < 10^(11/3 + (58/5)*(77273/1000000)) = 10^(136891004 / 30000000) = 10^(4.5630335)")
W("")

for label, p_k, q_k, t_hom, t_3t, _, _, _ in kappa_summaries:
    cert = cf_certs[(p_k, q_k)]
    W(f"--------------------------------------------------------------------------------")
    W(f"  OPTION: [{label}]  kappa = {p_k}/{q_k}  (c_hom = 10^-{t_hom})")
    W(f"--------------------------------------------------------------------------------")
    W(f"  Contradiction exponent on k: 1 - (77273/1000000)*(1 + {p_k}/{q_k}) = {cert['exp_k_rat']} = {float(cert['exp_k_rat']):.10f}")
    W(f"  Analytic upper bound log10(k) < {cert['log10_Kmax_rat']} = {float(cert['log10_Kmax_rat']):.4f}")
    W(f"  Contradiction threshold: 10^{cert['E_contra']} <= q1 + q0  [VERIFIED exact!]")
    W(f"  CF Convergent: #{cert['idx1']} (unimodular p1*q0 = p0*q1 + 1, ALL 4 Nat.ble checks VERIFIED!)")
    W(f"    p0    = {cert['p0']}")
    W(f"    q0    = {cert['q0']}")
    W(f"    p1    = {cert['p1']}")
    W(f"    q1    = {cert['q1']}")
    W(f"    q1+q0 = {cert['q_sum']}  (~10^{math.log10(cert['q_sum']):.2f})")
    W(f"    c_gap = {cert['c_gap']}")
    W(f"    e_2   = {cert['e_pow2']}  (Step-5 uses 2^{cert['e_pow2']} * Lambda <= 1, verified at r >= {bootstrap_steps[-1][2]})")
    W(f"  Machin atanh precision: public = 10^{cert['digits_pub']}, internal D = 10^{cert['D_exp']} (guard = 10^{cert['guard_digits']}):")
    W(f"    atanh(1/7) : N7  = {cert['N7']} = {cert['N7_blocks']} blocks x {cert['N7_blk']} (max block depth <= 48)")
    W(f"    atanh(1/17): N17 = {cert['N17']} = {cert['N17_blocks']} blocks x {cert['N17_blk']} (max block depth <= 48)")
    W(f"    log2NumLo{cert['digits_pub']} = {cert['log2NumLo']}")
    W(f"    log2NumHi{cert['digits_pub']} = {cert['log2NumHi']}")
    W(f"    log3NumLo{cert['digits_pub']} = {cert['log3NumLo']}")
    W(f"    log3NumHi{cert['digits_pub']} = {cert['log3NumHi']}")
    W("")

W(f"================================================================================")
W(f"ALL ASSERTIONS PASSED (0 ERRORS) in {elapsed:.2f}s.")
W(f"================================================================================")

out_path = "experiments/smooth27720_cert_data.txt"
with open(out_path, "w") as f:
    f.write("\n".join(lines) + "\n")

print(f"Wrote {out_path} ({len(lines)} lines) in {elapsed:.2f}s — ALL EXACT VERIFICATIONS PASSED!")
for label, p_k, q_k, t_hom, t_3t, _, _, _ in kappa_summaries:
    c = cf_certs[(p_k, q_k)]
    print(f"  {label}: kappa={p_k}/{q_k}, log10(Kmax)<{float(c['log10_Kmax_rat']):.2f}, CF#{c['idx1']} q_sum~10^{math.log10(c['q_sum']):.2f}, Machin {c['digits_pub']}d (N7={c['N7']}, N17={c['N17']})")
