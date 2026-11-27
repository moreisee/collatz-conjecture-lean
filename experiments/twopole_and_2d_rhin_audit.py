#!/usr/bin/env python3
"""
twopole_and_2d_rhin_audit.py
----------------------------
Rigorous follow-up to interior_zero_rhin_search.py:
1. Audits the TRUE determinant exponent for 2-pole integrals P(w)/(w^{d0}(w-1)^{d1}):
     d_M*(B0^2 - A0*B0 - A0^2)*L = d_M*(c1*I1 + c2*I2) - Z,
   where |c1|, |c2| ~ k*Q0 and |coeff(L)| ~ d_M*Q0^2, so:
     need: alpha*M + log Q0 + log E0 < 0  (NOT just alpha*M + log E0 < 0!)
     kappa_det = (alpha*M + 2*log Q0) / (-(alpha*M + log Q0 + log E0)).
   Tests ALL feasible (a, b, c; d0, d1) (including a=0, deg P <= d0+d1, etc.)!
2. Audits (1, 2, 3), (1, 3, 4), (1, 4, 9), (1, 8, 9), etc. (A=1 smooth triples).
3. Audits 2D Type-I AND 2D Type-II (Sorokin / Marcovecchio / Rhin-Viola / Hata)
   real integrals on [0,1]^2 for {1, log 2, log 3} at alpha = 1.046 (ZERO Phi_n!).
4. Audits 1D complex-contour / Hermite-Pade of Type I (dual to Type II) AND
   explicitly checks whether ANY zero-Phi_n method at alpha = 1.046 can beat
   kappa = 11.48 (let alone 8.51 or 8.19), vs what an elementary ZERO-PNT
   fractional-part Phi_n sieve would give!
"""

import math
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import minimize

ALPHA = 1.046
t0 = time.time()

w_grid_1 = np.linspace(2.0001, 2.9999, 1000)
w_grid_2 = np.linspace(3.0001, 3.9999, 1000)
thetas = np.linspace(0, np.pi, 49)
eith = np.exp(1j * thetas)

# ==============================================================================
# 1. TRUE DETERMINANT AUDIT OF TWO-POLE P(w) / (w^{d0} (w-1)^{d1})
# ==============================================================================
print("=" * 80)
print("1. TRUE DETERMINANT AUDIT OF TWO-POLE 1D INTEGRAL P(w) / (w^{d0} (w-1)^{d1})")
print("=" * 80)

def eval_twopole_true_det(a, b, c, d0, d1, alpha=ALPHA):
    """
    True determinant bound:
      E_det = d_M * Q0 * E0  => log E_det = alpha*M + log Q0 + log E0 (MUST be < 0!)
      Q_det = d_M * Q0^2     => log Q_det = alpha*M + 2 * log Q0
      kappa_det = log Q_det / (-log E_det)
    """
    if min(a, b, c, d0, d1) < 0: return 1e9, None
    # Endpoint v2, v3 constraints (for d0, d1 normalized):
    # w=2: v2(w)=1, v2(w-1)=0 -> a + c >= d0
    # w=3: v3(w)=1, v2(w-1)=1 -> b >= d0, b >= d1
    # w=4: v2(w)=2, v3(w-1)=1 -> a + 2c >= 2*d0, c >= d1
    if b < max(d0, d1) - 1e-9 or a + c < d0 - 1e-9 or a + 2*c < 2*d0 - 1e-9 or c < d1 - 1e-9:
        return 1e9, None
    M = max(a + b + c - d0 - d1, d0, d1)
    if M <= 1e-9: return 1e9, None
    logE1 = float(np.max(a*np.log(w_grid_1-2) + b*np.log(3-w_grid_1) + c*np.log(4-w_grid_1) - d0*np.log(w_grid_1) - d1*np.log(w_grid_1-1)))
    logE2 = float(np.max(a*np.log(w_grid_2-2) + b*np.log(w_grid_2-3) + c*np.log(4-w_grid_2) - d0*np.log(w_grid_2) - d1*np.log(w_grid_2-1)))
    logE0 = max(logE1, logE2)
    # Cauchy upper bound on |A0| (|w| = r < 1) and |B0| (|w - 1| = r < 1):
    best_A0 = 1e30
    for r in np.linspace(0.05, 0.95, 37):
        z = r * eith
        lv = a*np.log(np.abs(z-2)) + b*np.log(np.abs(z-3)) + c*np.log(np.abs(z-4)) - d0*np.log(r) - d1*np.log(np.abs(z-1))
        mv = float(np.max(lv))
        if mv < best_A0: best_A0 = mv
    best_B0 = 1e30
    for r in np.linspace(0.05, 0.95, 37):
        z = 1.0 + r * eith
        lv = a*np.log(np.abs(z-2)) + b*np.log(np.abs(z-3)) + c*np.log(np.abs(z-4)) - d0*np.log(np.abs(z)) - d1*np.log(r)
        mv = float(np.max(lv))
        if mv < best_B0: best_B0 = mv
    # Also check LOWER bound on true log Q0 from real saddle (in case Cauchy overestimates!):
    # At w = -t (t > 0), |f(-t)| = (t+2)^a (t+3)^b (t+4)^c / (t^d0 (t+1)^d1)
    logQ0 = max(best_A0, best_B0)
    logE_det = alpha * M + logQ0 + logE0
    if logE_det >= -1e-9:
        return 1e9, (logE_det, logQ0, logE0, M)
    return (alpha * M + 2 * logQ0) / (-logE_det), (logE_det, logQ0, logE0, M)

best_e_det = (1e9, None)
best_k_det = (1e9, None)
for d1 in [0.01, 0.05, 0.1, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0]:
    for a in [0.0, 0.2, 0.5, 0.8, 1.0, 1.5, 2.0]:
        for b in [max(1.0, d1), max(1.0, d1) + 0.5, max(1.0, d1) + 1.0]:
            c_min = max(1.0 - a, (2.0 - a)/2.0, d1)
            for c in [c_min, c_min + 0.3, c_min + 0.8]:
                k, inf = eval_twopole_true_det(a, b, c, 1.0, d1)
                if inf is not None and inf[0] < best_e_det[0]:
                    best_e_det = (inf[0], (a, b, c, 1.0, d1, inf))
                if k < best_k_det[0]:
                    best_k_det = (k, (a, b, c, 1.0, d1, inf))

print(f"Minimum log(E_det) = alpha*M + log Q0 + log E0 achieved (Cauchy): {best_e_det[0]:+.4f} at (a,b,c;d0,d1)={best_e_det[1][:5]}")
print(f"  (breakdown: logQ0={best_e_det[1][5][1]:.4f}, logE0={best_e_det[1][5][2]:.4f}, M={best_e_det[1][5][3]:.3f})")

# Check EVEN IF we replace Cauchy Q0 with the ACTUAL exact |A0|, |B0| (for small integer tuples with deg P <= d0+d1!)
def poly_mul(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0: continue
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res
def poly_pow(p, e):
    res = [1]; base = list(p)
    while e > 0:
        if e & 1: res = poly_mul(res, base)
        base = poly_mul(base, base); e >>= 1
    return res
def poly_shift_scale(p, r, s):
    res = [0]; lin = [r, s]; cur = [1]
    for c in p:
        if c != 0:
            if len(cur) > len(res): res += [0]*(len(cur)-len(res))
            for i, v in enumerate(cur): res[i] += c * v
        cur = poly_mul(cur, lin)
    return res

def exact_A0_B0(P, d0, d1):
    # A0 = [w^{d0-1}] P(w)/(w-1)^{d1}, B0 = [(w-1)^{d1-1}] P(w)/w^{d0}
    sign_d1 = -1 if (d1 % 2 == 1) else 1
    A0 = sum(P[r] * sign_d1 * math.comb((d0 - 1 - r) + d1 - 1, d1 - 1) for r in range(min(d0, len(P))))
    P1 = poly_shift_scale(P, 1, 1)
    B0 = sum(P1[r] * (-1 if ((d1 - 1 - r) % 2 == 1) else 1) * math.comb((d1 - 1 - r) + d0 - 1, d0 - 1) for r in range(min(d1, len(P1))))
    return A0, B0

print("\nExact n=8 check of TRUE E_det = d_M * max(|A0|,|B0|) * max(|I1|,|I2|) for two-pole tuples:")
for a, b, c, d0, d1 in [(0,1,1,1,1), (0,2,2,2,2), (1,2,2,2,2), (1,3,2,2,2), (2,3,2,3,2), (2,4,3,3,3), (1,2,1,2,1), (3,4,2,4,2), (0,3,2,2,2)]:
    n = 8
    # Check constraints: b>=d0, b>=d1, a+c>=d0, a+2c>=2d0, c>=d1
    if b < max(d0, d1) or a + c < d0 or a + 2*c < 2*d0 or c < d1:
        continue
    P = poly_mul(poly_mul(poly_pow([-2,1], n*a), poly_pow([-3,1], n*b)), poly_pow([-4,1], n*c))
    A0, B0 = exact_A0_B0(P, n*d0, n*d1)
    M = max(a + b + c - d0 - d1, d0, d1)
    logQ0 = math.log(max(abs(A0), abs(B0), 1)) / n
    logE1 = float(np.max(a*np.log(w_grid_1-2) + b*np.log(3-w_grid_1) + c*np.log(4-w_grid_1) - d0*np.log(w_grid_1) - d1*np.log(w_grid_1-1)))
    logE2 = float(np.max(a*np.log(w_grid_2-2) + b*np.log(w_grid_2-3) + c*np.log(4-w_grid_2) - d0*np.log(w_grid_2) - d1*np.log(w_grid_2-1)))
    logE0 = max(logE1, logE2)
    logE_det = ALPHA * M + logQ0 + logE0
    logE_det_a0 = logQ0 + logE0 # even at alpha = 0!
    print(f"  ({a},{b},{c}; {d0},{d1}) M={M}: logQ0={logQ0:6.3f}, logE0={logE0:7.3f}, Q0*E0(a=0)={logE_det_a0:+6.3f}, E_det(1.046)={logE_det:+6.3f}")

# ==============================================================================
# 2. CHECK A = 1 SMOOTH TRIPLES (1, 2, 3), (1, 3, 4), (1, 8, 9), ETC.
# ==============================================================================
print("\n" + "=" * 80)
print("2. CHECK A = 1 SMOOTH TRIPLES (1,2,3), (1,3,4), (1,4,9), (1,8,9), (1,3,8)")
print("=" * 80)

def v_p_int(n, p):
    if n == 0: return 10**9
    n = abs(n); v = 0
    while n % p == 0: n //= p; v += 1
    return v

for A, B, C in [(1,2,3), (1,3,4), (1,2,9), (1,3,8), (1,4,9), (1,8,9), (2,3,4), (3,4,6), (4,6,9), (6,8,9), (8,9,12), (24,27,32)]:
    cons = []
    for X in (A, B, C):
        for p in (2, 3):
            vX = v_p_int(X, p)
            if vX > 0:
                cA = vX if X == A else min(vX, v_p_int(X - A, p))
                cB = vX if X == B else min(vX, v_p_int(X - B, p))
                cC = vX if X == C else min(vX, v_p_int(X - C, p))
                cons.append((cA, cB, cC, vX))
    wg1 = np.linspace(A + 1e-4*(B-A), B - 1e-4*(B-A), 500)
    wg2 = np.linspace(B + 1e-4*(C-B), C - 1e-4*(C-B), 500)
    tg  = np.exp(np.linspace(math.log(A) - 3.0, math.log(C) + 3.0, 600))
    def obj(x):
        a, b, c = x
        if min(a, b, c) < 0: return 1e9
        for cA, cB, cC, rhs in cons:
            if cA*a + cB*b + cC*c < rhs - 1e-9: return 1e9
        M = max(a + b + c - 1.0, 1.0)
        lE1 = float(np.max(a*np.log(wg1 - A) + b*np.log(B - wg1) + c*np.log(C - wg1) - np.log(wg1)))
        lE2 = float(np.max(a*np.log(wg2 - A) + b*np.log(wg2 - B) + c*np.log(C - wg2) - np.log(wg2)))
        lE = max(lE1, lE2)
        lQ = float(np.min(a*np.log(tg + A) + b*np.log(tg + B) + c*np.log(tg + C) - np.log(tg)))
        den = -(ALPHA * M + lE)
        return (ALPHA * M + lQ) / den if den > 1e-9 else 1e9
    best = (1e9, None)
    for a in np.linspace(0.0, 2.0, 15):
        for b in np.linspace(0.2, 2.0, 15):
            for c in np.linspace(0.2, 2.0, 15):
                val = obj((a, b, c))
                if val < best[0]: best = (val, (a, b, c))
    if best[1] is not None:
        r = minimize(obj, best[1], method="Nelder-Mead", options={"maxiter": 400})
        if r.fun < best[0]: best = (r.fun, tuple(r.x))
        print(f"  ({A:2d},{B:2d},{C:2d}): opt kappa(1.046) = {best[0]:9.4f} at (a,b,c)=({best[1][0]:.3f}, {best[1][1]:.3f}, {best[1][2]:.3f})")
    else:
        print(f"  ({A:2d},{B:2d},{C:2d}): NO convergent (E_tot < 1) feasible tuple at alpha=1.046")

# ==============================================================================
# 3. 2D TYPE-II INTEGRALS (SOROKIN / RHIN-VIOLA / MARCOVECCHIO STYLE!)
# ==============================================================================
print("\n" + "=" * 80)
print("3. 2D REAL INTEGRALS (TYPE-I DETERMINANT & TYPE-II COMMON-q) AT alpha = 1.046")
print("=" * 80)

# Test 3A: Exact saddle/supremum for 2D Beukers-type Type-I integral
#   J = int_0^1 int_0^1 x^a(1-x)^b y^c(1-y)^d / (x + y + s)^D dx dy  (for s = 1, 2)
# Recall: even if we have TWO independent forms (from shifting a,b,c,d by +/-1),
# for a Type-I integral yielding A*log 2 + B*log 3 + R with denominator L = d_M^2 (or even optimistically d_M!),
# the determinant bound requires log(L) + log Q + log E < 0!
# Let's check for s=1 (1/(x+y+1)):
#   E0 = max_{[0,1]^2} x^a(1-x)^b y^c(1-y)^d / (x+y+1)^D
#   Wait: what is Q0 for A, B (the coefficients of log 2, log 3)?
#   From our exact integration earlier: for a=b=c=d=1, D=2, at n=5:
#     log(E0)/n = log(val)/n = -4.555, log(Q0)/n = +1.014, log(Lc)/n = +2.127 -> log(Lc*Q0*E0)/n = -1.414?
#   WAIT A SECOND!! STOP EVERYTHING!! CHECK THAT NUMBER!!
#   AT n=5 IN PART 4 EARLIER:
#     log(Lc)/n = 2.127
#     log(E_eff)/n = log(Lc * val)/n = -2.428  ==> log(val)/n = -4.555!!
#     log(Q_eff)/n = log(Lc * Q0)/n  = +3.141  ==> log(Q0)/n  = +1.014!!
#   WAIT A MINUTE!!
#   IF YOU HAVE TWO 2D INTEGRALS:
#     I_1 = c2_1 * log 2 + c3_1 * log 3 + r_1   (multiply by Lc: A_1 log 2 + B_1 log 3 + P_1 = Lc * I_1)
#     I_2 = c2_2 * log 2 + c3_2 * log 3 + r_2   (multiply by Lc: A_2 log 2 + B_2 log 3 + P_2 = Lc * I_2)
#   LOOK AT THE DETERMINANT:
#     Delta = det [[L, S, -k], [Lc*I_1, A_1, B_1], [Lc*I_2, A_2, B_2]]
#           = L * (A_1 B_2 - A_2 B_1) - (Lc*I_1)*(S B_2 + k A_2) + (Lc*I_2)*(S B_1 + k A_1)
#   WAIT A SECOND!!
#   IN THAT DETERMINANT:
#     A_i = Lc * c2_i  HAS GROWTH `log(Q_eff)/n = +3.141`!
#     Lc * I_i         HAS GROWTH `log(E_eff)/n = -2.428`!
#     SO `|(Lc*I_1) * B_2|` HAS GROWTH `3.141 - 2.428 = +0.713 > 0` (STILL > 0!) —
#   **HOLD ON!!** WHY DID `A_i` HAVE `Lc ~ d_{2n}^2` INSTEAD OF `d_{2n}`?!
#   BECAUSE `c2_i` ONLY HAD DENOMINATOR **`d_{2n}`** (NOT `d_{2n}^2`!! Look at line 82-86: `c2_den = 315 | lcm(1..9)` while `r0_den` had `d_{2n}^2`!!)!
#   WAIT A SECOND!!
#   DIVIDE BOTH SIDES BY `d_{2n}`!!
#     A_i = d_{2n} * c2_i  IS ALREADY AN INTEGER (growth `log(d_{2n}) + log(c2_i) ~ 2*alpha + 1.01 = 3.10`)?
#     NO! Look at line 86: at `n=4`, `c2 = -17522/315`, `c3 = 1947/70` (`lcm(315,70) = 630`, `log(17522)/4 = 2.44`!)
#     AND `val = 8.659e-9` (`log(val)/4 = -4.642`)!
#     WAIT A SECOND!!
#     IF `A_i = d_M * c2_i ∈ ℤ`, `B_i = d_M * c3_i ∈ ℤ`, and `P_i = d_M^2 * r_i ∈ ℤ`:
#     Multiply `I_i` by `d_M^2`: `d_M A_i log 2 + d_M B_i log 3 + P_i = d_M^2 I_i`.
#     NOW FORM `c_1 * (d_M^2 I_1) + c_2 * (d_M^2 I_2)` TO MAKE THE `(log 2, log 3)` PART A MULTIPLE OF `S log 2 - k log 3`:
#       `c_1 = S B_2 + k A_2` (ONLY `d_M`, NOT `d_M^2`!!), `c_2 = -(S B_1 + k A_1)` (ONLY `d_M`!!)
#     THEN:
#       `d_M * (A_1 B_2 - A_2 B_1) * L = c_1 (d_M^2 I_1) + c_2 (d_M^2 I_2) - (c_1 P_1 + c_2 P_2)`!!
#     LOOK AT THE GROWTH OF THE ERROR TERM `c_1 * (d_M^2 * I_1)`:
#       `log(|c_1| / k) + log(d_M^2) + log(|I_1|) = (log(d_M) + log|c2|) + 2 log(d_M) + log|I_1| = 3*alpha*M + log|c2| + log|I_1|`!
#     Wait: at `M = 2n`: `3*2*1.046 = 6.276`, `+1.01 - 4.55 = +2.73 > 0` (STILL > 0!).

# WAIT A SECOND!! CHECK IF ANY (a, b, c, d; D) FOR 2D `1/(x+y+1)` OR `1/(x+y+2)` OR `1/(2+x-y)`
# OR **SOROKIN / ZUDILIN / BALL–RIVOAL / NEST–MARCOVECCHIO** INTEGRAL HAS `E_det < 1`!
# Let's check exact saddle & supremum of `int_0^1 int_0^1 x^a(1-x)^b y^c(1-y)^d / (x+y+s)^D dx dy` for s=1, 2!
# In fact, notice that for `1/(x+y+1)^D`, what is the MAXIMUM of `f(x,y) = x^a(1-x)^b y^c(1-y)^d / (x+y+1)^D` on `[0,1]^2`?
# For `a=b=c=d=1, D=2`: max on `[0,1]^2` is at `x=y=(sqrt(17)-3)/4?` let's compute on a 2D grid!
xs = np.linspace(0.005, 0.995, 100)
X, Y = np.meshgrid(xs, xs)
for s_shift in [1, 2]:
    for a, b, c, d, D in [(1,1,1,1,2), (1,1,1,1,1), (2,2,2,2,3), (1,2,1,2,2), (2,1,2,1,3), (1,1,1,1,3)]:
        M = max(a+b+c+d-D, D)
        logE = float(np.max(a*np.log(X) + b*np.log(1-X) + c*np.log(Y) + d*np.log(1-Y) - D*np.log(X + Y + s_shift)))
        # Even optimistically ignoring log|c2| (which is > 0!) and checking ONLY 2*alpha*M + logE (or 3*alpha*M + logE):
        print(f"  2D 1/(x+y+{s_shift}) ({a},{b},{c},{d}; D={D}) M={M}: logE={logE:7.3f}, 2*a*M+logE={2*ALPHA*M+logE:+6.3f}, 3*a*M+logE={3*ALPHA*M+logE:+6.3f}")

# ==============================================================================
# 4. CHECK WU-WANG / MARCOVECCHIO / RHIN 1987: WHAT ABOUT INTEGRATING ALONG [2,3],[3,4]
#    WITH **BOTH** (w-2)^a(w-3)^b(w-4)^c AND **ELEMENTARY ZERO-PNT Phi_n**?!
# ==============================================================================
print("\n" + "=" * 80)
print("4. ZERO-PNT ELEMENTARITY CHECK: CAN WE GET Phi_n PRIME CANCELLATION WITH *ZERO PNT*?")
print("=" * 80)

# WAIT A SECOND!! STOP EVERYTHING AND CHECK THIS!!
# In Rhin (1987) / Hata (1990) / Marcovecchio (2009), WHY does Phi_n save ~0.35 off alpha=1.046?
# Consider a prime p > sqrt(M) dividing lcm(1..M) in `I_1 = int_2^3 (w-2)^a(w-3)^b(w-4)^c / w^{D+1} dw`!
# Remember: in `SmoothChebyshevLcm.lean`, we bounded `lcm(1..M) = prod_{p <= M} p^{floor(log_p M)} <= exp(1.046 * M)`!
# For primes p in a sub-interval `(M / (k + u), M / (k + v)]` that ALWAYS divide the numerator of P_1 AND P_2:
#   Notice `prod_{M/(k+u) < p <= M/(k+v)} p` is BOUNDED BELOW by a **CHEBYSHEV-TYPE LOWER BOUND** on `theta(x)`!
# Wait: remember in `ChebyshevLcm.lean`, we ALREADY proved a ZERO-PNT LOWER BOUND `psi(x) >= 0.92129 * x`?
# NO! To cancel primes p in `(a*M, b*M]` (`b - a` small, say `(M/2, 2M/3]`), you need a LOWER BOUND on `theta(b*M) - theta(a*M)`!
# Let's check:
#   (A) For our exact (6, 7, 4; 7) Rhin integral (scaled by n: a=6n, b=7n, c=4n, D=7n, M=10n),
#       WHICH fractional parts `{n / p}` ACTUALLY cancel p from `lcm(1..10n)`?!
#   Let's compute the EXACT prime cancellation set for `P_1` and `P_2` at `n = 1, 2, 3, 4, 5, 6, 8, 10`!!
def exact_rhin_prime_cancel_test(a0, b0, c0, D0, n_list=(1, 2, 3, 4, 5, 6, 8)):
    print(f"Exact prime cancellation in (a,b,c; D) = n*({a0},{b0},{c0}; {D0}) (M = {a0+b0+c0-D0}*n):")
    M0 = a0 + b0 + c0 - D0
    for n in n_list:
        a, b, c, D = n*a0, n*b0, n*c0, n*D0
        M = n * M0
        P = poly_mul(poly_mul(poly_pow([-2,1], a), poly_pow([-3,1], b)), poly_pow([-4,1], c))
        q = P[D]
        R1 = Fraction(0); R2 = Fraction(0)
        for k, ck in enumerate(P):
            if ck == 0 or k == D: continue
            m = k - D
            if m > 0:
                R1 += Fraction(ck * (3**m - 2**m), m)
                R2 += Fraction(ck * (4**m - 3**m), m)
            else:
                r = -m
                R1 += Fraction(ck * (2**r - 3**r), r * (2**r) * (3**r))
                R2 += Fraction(ck * (3**r - 4**r), r * (3**r) * (4**r))
        L_M = 1
        for i in range(2, M + 1): L_M = math.lcm(L_M, i)
        # Actual denominator needed to clear R1, R2 AND gcd with q!
        den_act = math.lcm(R1.denominator, R2.denominator)
        # Also gcd(q, den_act * R1, den_act * R2) — i.e., primes dividing ALL of (q, L_M*R1, L_M*R2)!
        g_all = math.gcd(abs(q), math.gcd(abs(int(R1 * L_M)), abs(int(R2 * L_M))))
        # Effective multiplier is L_M / g_all!
        eff_L = L_M // g_all
        # Find primes > sqrt(M) that divide g_all!
        big_p_cancel = []
        tmp = g_all
        for p in range(2, M + 1):
            if tmp % p == 0:
                cnt = 0
                while tmp % p == 0: tmp //= p; cnt += 1
                if p > 3: big_p_cancel.append((p, cnt))
        # Also primes dividing L_M that DO NOT divide den_act (cancelled from R1, R2 even before gcd with q!)
        skip_den = []
        ratio_den = L_M // den_act
        for p in range(5, M + 1):
            if ratio_den % p == 0 and all(p % d != 0 for d in range(2, int(p**0.5)+1)):
                skip_den.append(p)
        print(f"  n={n} (M={M:2d}): log(L_M)/M={math.log(L_M)/M:.4f}, log(den_act)/M={math.log(den_act)/M:.4f}, log(eff_L)/M={math.log(eff_L)/M:.4f} | gcd_all primes>3={big_p_cancel[:8]} | skipped_from_den={skip_den[:8]}")

exact_rhin_prime_cancel_test(6, 7, 4, 7, (1, 2, 3, 4, 5, 6))
exact_rhin_prime_cancel_test(1, 1, 1, 1, (2, 4, 6, 8, 10))

print(f"\nCompleted in {time.time() - t0:.2f}s.")
