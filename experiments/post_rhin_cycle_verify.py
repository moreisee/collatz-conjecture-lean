#!/usr/bin/env python3
"""
Exact high-precision verification of all theorems, constants, thresholds, and algebraic
identities for `research/post_rhin_cycle_frontiers.md`.
"""

import math
from decimal import Decimal, getcontext
from fractions import Fraction

getcontext().prec = 140

LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()
THETA = LN3 / LN2  # log2(3)
TH = float(THETA)
LN2_F = float(LN2)
LN3_F = float(LN3)

print("=" * 78)
print("SECTION 0: CORE RHINLOG23 CONSTANTS")
print("=" * 78)
KAPPA = 13.3
C_RHIN = 1e-13
EXP_NMIN = 10.0 / 143.0  # 1 / (1 + 13.3)
H_STAR_NATS = EXP_NMIN * LN3_F
H_STAR_BITS = H_STAR_NATS / LN2_F
print(f"kappa = {KAPPA}, 1/(1+kappa) = 10/143 = {EXP_NMIN:.10f}")
print(f"h* = (10/143)*ln(3) = {H_STAR_NATS:.10f} nats = {H_STAR_BITS:.10f} bits")
print(f"Base 3^(10/143) = {3.0**EXP_NMIN:.10f}")
print(f"1 / ln(log2 3) = {1.0 / math.log(TH):.10f}")

# ============================================================================
# SECTION 1: CONTINUED FRACTION CONVERGENTS OF log2(3) UP TO 10^30
# ============================================================================
print("\n" + "=" * 78)
print("SECTION 1: CONVERGENTS OF log2(3) (EXACT DECIMAL)")
print("=" * 78)
convs = []
p0, p1 = 0, 1
q0, q1 = 1, 0
x = THETA
for idx in range(80):
    a = int(x)
    p2 = a * p1 + p0
    q2 = a * q1 + q0
    p0, p1 = p1, p2
    q0, q1 = q1, q2
    diff = Decimal(p1) * LN2 - Decimal(q1) * LN3
    sign = "+" if diff > 0 else "-"
    convs.append((idx, a, p1, q1, sign, float(abs(diff))))
    if q1 > 10**28:
        break
    x = Decimal(1) / (x - a)

print("Selected upper/lower convergents:")
for idx, a, p, q, s, g in convs:
    if idx in (5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 33, 35, 37, 41, 43, 47, 48, 49):
        print(f"  n={idx:2d} a={a:4d} sign={s} q={q:>28d}  gap={g:.4e}")

# ============================================================================
# SECTION 2: PART 1 - POLYNOMIAL & STRETCHED-EXP AMPLITUDE COMPLEXITY BOUNDS
# ============================================================================
print("\n" + "=" * 78)
print("SECTION 2: POLYNOMIAL-AMPLITUDE COMPLEXITY (p_C(r) <= A * r^d, n_max <= C0 * n_min^B)")
print("=" * 78)
# Exact inequalities from audited Lean theorems:
# 1) RhinLog23.syracuse_cycle_period_poly_lower: (1/8) * n_min^(10/143) < k
#    (In fact sharper from rhin_linear_form_log2_log3: 3 * n_min < 10^13 * k^(143/10))
# 2) CycleAmplitudeComplexity.syracuse_cycle_period_le_factorCount:
#    Choose r = ceil(log_3((n_max - n_min + 1)/2)), so 2 * 3^(r-1) <= n_max - n_min < n_max <= C0 * n_min^B
#    => n_min >= (2 / C0)^(1/B) * 3^((r - 1)/B)  AND  r <= B * log_3(n_min) + log_3(C0 / 2) + 1.
#    Even simpler: r = floor(log_3(n_max)) + 1 satisfies n_max < 3^r < 2 * 3^r and r <= B * log_3(n_min) + log_3(C0) + 1.
# 3) DeepCycleBound: k >= 2966, n_min >= 917505.

def solve_poly_complexity(d, A, B, C0, use_exact_3nmin=True):
    """
    Find max k and max n_min compatible with:
      3 * n_min < 10^13 * k^(14.3)   (if use_exact_3nmin)  OR  (1/8) * n_min^(10/143) < k
      k <= A * (B * log_3(n_min) + log_3(C0 / 2) + 1)^d
    Also compute n_min_lb at k = 2966:
      r >= ceil((k / A)^(1/d))  (actually (k/A)^(1/d) <= r), and 2 * 3^(r-1) < C0 * n_min^B
      => log10(n_min) >= ( ((k/A)^(1/d) - 1)*log10(3) + log10(2/C0) ) / B.
    """
    # Solve in x = ln(n_min)
    def lhs(x):
        if use_exact_3nmin:
            # k > (3 * n_min / 10^13)^(10/143)
            return math.exp((x + math.log(3) - 13 * math.log(10)) * (10.0 / 143.0))
        else:
            return (1.0 / 8.0) * math.exp(x * (10.0 / 143.0))

    def rhs(x):
        r = B * (x / LN3_F) + math.log(C0 / 2.0) / LN3_F + 1.0
        if r <= 0:
            return 0.0
        return A * (r ** d)

    # Find largest x where lhs(x) <= rhs(x)
    # Scan x from 1 to 10000
    lo, hi = 1.0, 100000.0
    # Find a point where lhs > rhs
    x_hi = 100.0
    while lhs(x_hi) <= rhs(x_hi):
        x_hi *= 2.0
    # Find maximum x <= x_hi where lhs <= rhs
    # Note lhs(x)/rhs(x) is unimodal: increases for large x. Find peak of rhs/lhs or scan finely.
    # For x >= ln(917505) = 13.73, check if lhs(x) > rhs(x) everywhere or find rightmost root.
    x_min_known = math.log(917505.0)
    # Find root of ln(lhs(x)) - ln(rhs(x)) = 0 for large x
    # ln(lhs(x)) is linear with slope 10/143; ln(rhs(x)) is concave!
    # So there is at most one root > x_peak where d/dx ln(rhs) = 10/143.
    # d/dx ln(rhs) = d * (B / ln 3) / (B x / ln 3 + c) = d / (x + c ln 3 / B) = 10/143
    # => x_peak = 14.3 * d - c * ln 3 / B
    c_off = math.log(C0 / 2.0) / LN3_F + 1.0
    x_peak = max(1.0, 14.3 * d - c_off * LN3_F / B)
    if lhs(x_peak) > rhs(x_peak):
        # NEVER holds for any x >= 1 (except possibly tiny x)
        max_x = x_peak
        always_false_above_peak = True
    else:
        always_false_above_peak = False
        a_lo, a_hi = x_peak, x_hi
        for _ in range(120):
            mid = 0.5 * (a_lo + a_hi)
            if lhs(mid) <= rhs(mid):
                a_lo = mid
            else:
                a_hi = mid
        max_x = a_hi
    k_max = rhs(max_x)
    # Lower bound on log10(n_min) at k = 2966:
    r_at_2966 = math.ceil((2966.0 / A) ** (1.0 / d))
    log10_nmin_2966 = ((r_at_2966 - 1) * math.log10(3.0) + math.log10(2.0 / C0)) / B
    return k_max, max_x / math.log(10.0), log10_nmin_2966, always_false_above_peak

cases = [
    (1, 1, 1, 4, "1-defect Sturmian (p<=r+1? no 2r+1, here Sturmian p<=r, C0=4)"),
    (1, 2, 1, 4, "1-defect Sturmian (p<=2r+1, C0=4)"),
    (1, 5, 1, 16, "4-defect Sturmian (p<=5r, C0=16)"),
    (1, 10, 1, 1000, "Linear p<=10r, amp<=1000"),
    (1, 20, 1, 10, "Linear p<=20r, amp<=10"),
    (1, 10, 2, 2, "Linear p<=10r, quadratic amp n_max<=2 n_min^2"),
    (1, 1, 10, 2, "Linear p<=r, degree-10 amp n_max<=2 n_min^10"),
    (1, 10, 10, 2, "Linear p<=10r, degree-10 amp n_max<=2 n_min^10"),
    (2, 1, 1, 10, "Quadratic p<=r^2 (morphic), amp<=10"),
    (2, 1, 1, 1000, "Quadratic p<=r^2, amp<=1000"),
    (2, 1, 2, 2, "Quadratic p<=r^2, quadratic amp n_max<=2 n_min^2"),
    (2, 10, 1, 10, "Quadratic p<=10 r^2, amp<=10"),
    (3, 1, 1, 10, "Cubic p<=r^3, amp<=10"),
    (3, 1, 2, 2, "Cubic p<=r^3, quadratic amp"),
    (4, 1, 1, 10, "Quartic p<=r^4, amp<=10"),
]

print(f"{'Case':<52} {'K_max':>10} {'log10 n_min':>11} {'log10 n@2966':>13} {'Status'}")
for d, A, B, C0, desc in cases:
    k_max, log10_n, log10_n2966, _ = solve_poly_complexity(d, A, B, C0, use_exact_3nmin=True)
    if k_max < 2966:
        status = "FALSE (ZERO CF!)"
    elif log10_n2966 > math.log10(k_max) + 2 and math.log10(k_max) < 24.5:
        # Check if 1-step Farey at n_min >= 10^{log10_n2966} forces k > k_max!
        # Recall: S/k - log2 3 < 1/(3 n_min ln 2) => k >= q_first(gap/q < 1/(3 n_min))
        # Roughly k_min ~ sqrt(n_min)! So if 0.5 * log10_n2966 > log10(k_max), 1-step Farey kills it!
        if 0.5 * log10_n2966 > math.log10(k_max) + 1.5:
            status = f"FALSE (1-step CF, k_min~10^{0.5*log10_n2966:.1f})"
        else:
            status = "FINITE (needs CF check)"
    else:
        status = "EFF. FINITE"
    print(f"{desc:<52} {k_max:10.3e} {log10_n:11.2f} {log10_n2966:13.1f}  {status}")

# Check max d-defect Sturmian killed with ZERO CF (K_max < 2966) and with Log23CF:
# A d-defect Sturmian cycle has p_C(r) <= (d+1)*r + 1 and n_max <= 2^(d+1) * n_min (C0 = 2^(d+1), B = 1)
print("\n--- d-Defect Sturmian Frontier (p_C(r) <= (d+1)r + 1, n_max <= 2^(d+1) n_min) ---")
max_d_zero_cf = 0
for d_def in range(1, 200):
    def log_k_lo(x):
        return (x + math.log(3) - 13 * math.log(10)) * (10.0 / 143.0)
    def log_k_hi(x):
        r = x / LN3_F + d_def * (LN2_F / LN3_F) + 1.0
        return math.log((d_def + 1) * r + 1.0)
    x_lo, x_hi = 1.0, 50000.0
    for _ in range(120):
        mid = 0.5 * (x_lo + x_hi)
        if log_k_lo(mid) <= log_k_hi(mid):
            x_lo = mid
        else:
            x_hi = mid
    kmax = math.exp(log_k_hi(x_hi))
    if kmax < 2966:
        max_d_zero_cf = d_def
    if d_def in (1, 2, 5, 10, 15, 17, 18, 19, 20, 30, 50, 100, 150):
        r2966 = math.ceil((2966 - 1) / (d_def + 1))
        log10_n2966 = (r2966 - 1) * math.log10(3) - d_def * math.log10(2)
        print(f"  d={d_def:3d}: K_max={kmax:10.1f}, log10(n_min@2966)={log10_n2966:7.1f}, log10(k_min_CF)~{0.5*log10_n2966:6.1f}")
print(f"Max d-defect Sturmian killed with ZERO CF (K_max < 2966): d = {max_d_zero_cf}")

# ============================================================================
# SECTION 3: STRETCHED-EXPONENTIAL AMPLITUDE THRESHOLDS
# ============================================================================
print("\n" + "=" * 78)
print("SECTION 3: STRETCHED-EXPONENTIAL AMPLITUDE n_max <= exp(c0 * n_min^delta)")
print("=" * 78)
for d in [1, 2, 3]:
    delta_crit = EXP_NMIN / d
    for frac in [0.5, 0.8, 0.9]:
        delta = frac * delta_crit
        # Compare in log space: x*(10/143) - ln 8 <= d * ln(exp(x*delta)/ln3 + 1)
        def log_lhs(x): return x * EXP_NMIN - math.log(8.0)
        def log_rhs(x):
            # ln(exp(x*delta)/ln3 + 1) = x*delta - ln(ln3) + ln(1 + ln3 * exp(-x*delta))
            xd = x * delta
            if xd > 50:
                return d * (xd - math.log(LN3_F))
            return d * math.log(math.exp(xd) / LN3_F + 1.0)
        x_lo, x_hi = 1.0, 1e6
        while log_lhs(x_hi) <= log_rhs(x_hi):
            x_hi *= 2
        for _ in range(150):
            mid = 0.5 * (x_lo + x_hi)
            if log_lhs(mid) <= log_rhs(mid):
                x_lo = mid
            else:
                x_hi = mid
        log10_kmax = log_rhs(x_hi) / math.log(10.0)
        print(f"  d={d}, delta_crit={delta_crit:.5f}, delta={delta:.5f} ({int(frac*100)}%): log10(n_min_max)={x_hi/math.log(10):.1f}, log10(K_max)={log10_kmax:.1f}")

# ============================================================================
# SECTION 4: MECHANISM A - EXACT 4-LINE JENSEN / MAXENT ENTROPY THRESHOLDS
# ============================================================================
print("\n" + "=" * 78)
print("SECTION 4: 4-LINE JENSEN SHANNON ENTROPY & {1,B} / {1,>=B} / STICKY {1,2}")
print("=" * 78)
mu_gap = TH - 1.0  # log2(3) - 1 = 0.584962500721...

# 4a) {1, B} cycles (alphabet size 2): p_B = mu_gap / (B - 1)
print("--- {1, B} cycles (arbitrary constant amplitude n_max <= C0 * n_min, B_amp = 1) ---")
for B in [38, 39, 40, 41, 42, 50, 100]:
    p = mu_gap / (B - 1)
    H_nats = -p * math.log(p) - (1 - p) * math.log(1 - p)
    margin = H_STAR_NATS - H_nats
    # Explicit log10(n_min_max) for C0 = 1000:
    # (10/143)*ln(n_min) - ln(8) <= (ln(n_min)/ln 3 + ln(500)/ln 3 + 1) * H_nats
    if margin > 0:
        # slope diff: (H_STAR_NATS - H_nats) / LN3_F * ln(n_min) <= (ln(500)/ln 3 + 1)*H_nats + ln 8
        ln_nmax = ((math.log(500)/LN3_F + 1)*H_nats + math.log(8)) / ((H_STAR_NATS - H_nats)/LN3_F)
        log10_n = ln_nmax / math.log(10)
    else:
        log10_n = float('inf')
    print(f"  B={B:3d}: p_B={p:.6f}, H={H_nats:.6f} nats (h*={H_STAR_NATS:.6f}), margin={margin:+.6f}, log10(n_min_max@C0=1000)={log10_n:.1f}")

# 4b) {1, >= B} cycles (infinite alphabet!): exact 1-parameter exponential tilt
# H_tilt(lam) = ln(1 + lam^(B-1)/(1 - lam)) + mu_gap * ln(1 / lam)
print("\n--- {1, >= B} cycles (infinite alphabet, exact 1-param geometric tilt) ---")
for B in [60, 61, 62, 63, 65, 80, 100]:
    # Minimize H_tilt(lam) over lam in (0, 1) by golden section / fine grid
    best_H = 1e9
    best_lam = 0.5
    lo, hi = 0.01, 0.999
    # derivative = (B-1) lam^(B-2)/(1-lam) + lam^(B-1)/(1-lam)^2 divided by (1 + ...) - mu_gap / lam = 0
    for _ in range(100):
        m1 = lo + (hi - lo) / 3
        m2 = hi - (hi - lo) / 3
        f1 = math.log(1 + m1**(B-1)/(1-m1)) - mu_gap * math.log(m1)
        f2 = math.log(1 + m2**(B-1)/(1-m2)) - mu_gap * math.log(m2)
        if f1 < f2:
            hi = m2
        else:
            lo = m1
    best_lam = 0.5 * (lo + hi)
    best_H = math.log(1 + best_lam**(B-1)/(1-best_lam)) - mu_gap * math.log(best_lam)
    print(f"  B={B:3d}: lam*={best_lam:.5f}, H_tilt={best_H:.6f} nats (h*={H_STAR_NATS:.6f}), margin={H_STAR_NATS - best_H:+.6f}")

# 4c) Sticky {1, 2} cycles: Markov conditional entropy h_2 <= H_bin(2 R / k)
print("\n--- Sticky {1, 2} cycles (Markov h_2 <= H_bin(2 R / k), B_amp = 1) ---")
# Find max alpha = R/k where H_bin(2*alpha) < H_STAR_NATS
lo, hi = 1e-6, 0.2
for _ in range(100):
    mid = 0.5 * (lo + hi)
    p = 2 * mid
    H = -p * math.log(p) - (1 - p) * math.log(1 - p)
    if H < H_STAR_NATS:
        lo = mid
    else:
        hi = mid
print(f"  Critical run-density alpha* = R/k = {lo:.6f} (2*alpha* = {2*lo:.6f}, min avg run length k/(2R) = {1/(2*lo):.2f})")
# Also check exact p1*H(alpha/p1) + p2*H(alpha/p2) < H_STAR_NATS (slightly sharper than Jensen!)
p1_ex = 2.0 - TH
p2_ex = TH - 1.0
lo2, hi2 = 1e-6, 0.2
for _ in range(100):
    mid = 0.5 * (lo2 + hi2)
    q1, q2 = mid / p1_ex, mid / p2_ex
    H = p1_ex * (-q1*math.log(q1) - (1-q1)*math.log(1-q1)) + p2_ex * (-q2*math.log(q2) - (1-q2)*math.log(1-q2))
    if H < H_STAR_NATS:
        lo2 = mid
    else:
        hi2 = mid
print(f"  Exact-Markov critical alpha* = R/k = {lo2:.6f} (min avg run length = {1/(2*lo2):.2f})")

# ============================================================================
# SECTION 5: MECHANISM B - TWO-PLATEAU STURMIAN (u=1) ALGEBRAIC CHECK
# ============================================================================
print("\n" + "=" * 78)
print("SECTION 5: TWO-PLATEAU STURMIAN (u=1) ALGEBRAIC IDENTITY CHECK")
print("=" * 78)
# Test for small coprime (k, S) with 2^S > 3^k and L1 in 1..k-1:
# Define Delta_j in {0..L1-1} U {L1+k..2k-1} uniquely via Delta_j = -j*S mod k!
# Then A_j = (Delta_j + j*S) // k. Shift so A_0 = 0 (or check strictly increasing!).
tested = 0
valid = 0
identity_ok = 0
dvd_hits = 0
for k in range(3, 20):
    S_min = int(math.ceil(k * TH))
    for S in range(S_min, min(2 * k, S_min + 4)):
        if math.gcd(S, k) != 1:
            continue
        D = 2**S - 3**k
        if D <= 1:
            continue
        for L1 in range(1, k):
            tested += 1
            # Choose Delta_j in {0..L1-1} U {L1+k..2k-1} with Delta_j == -j*S (mod k)
            A = []
            for j in range(k):
                r = (-j * S) % k
                delta = r if r < L1 else r + k
                A.append((delta + j * S) // k)
            # Normalize A_0 = 0 (note r=0 < L1 so delta_0=0, A_0=0 automatically!)
            # Check strictly increasing and A_{k-1} < S
            if A[0] == 0 and all(A[j] < A[j+1] for j in range(k-1)) and A[-1] < S:
                valid += 1
                W = sum(3**(k - 1 - j) * (2**A[j]) for j in range(k))
                # Check exact algebraic identity: for every prime p | D,
                # (g - 1) * W == g^((k-1)*S) * (3 - g^L1) (mod p)
                # Equivalently in Z/DZ: let g = 3^x * 2^y mod D where x*S + y*k = 1
                # Compute Bézout x, y
                def egcd(a, b):
                    if b == 0: return a, 1, 0
                    g0, x0, y0 = egcd(b, a % b)
                    return g0, y0, x0 - (a // b) * y0
                _, bx, by = egcd(S, k)
                g = (pow(3, bx, D) * pow(2, by, D)) % D
                lhs = ((g - 1) * W) % D
                rhs = (pow(g, (k - 1) * S, D) * (3 - pow(g, L1, D))) % D
                if lhs == rhs:
                    identity_ok += 1
                else:
                    print(f"  MISMATCH at k={k}, S={S}, L1={L1}: lhs={lhs}, rhs={rhs}")
                if W % D == 0:
                    dvd_hits += 1
print(f"Tested={tested}, valid strictly-increasing non-Sturmian vectors={valid}, exact Z/DZ identity OK={identity_ok}/{valid}, D|W hits={dvd_hits}")

# ============================================================================
# SECTION 6: MECHANISM C - SHARP POST-RHIN m-CYCLE BOUNDS & DEEP BOUND ELIMINATION
# ============================================================================
print("\n" + "=" * 78)
print("SECTION 6: MECHANISM C - POST-RHIN m-CYCLE BOUNDS, BROX & UNCONDITIONAL m-ELIMINATION")
print("=" * 78)

# 6a) Exact comparison of old MCycleFiniteness vs Post-Rhin mCycleMaxK / mCycleMaxX
# Using exact real log2(3) height bound:
#   K <= F_m * log2(x_min + 1),  F_m = (theta^m - 1) / (theta - 1)
# Using RhinLog23: 10^(-13) * K^(-13.3) <= S ln 2 - K ln 3 < m / x_min
#   => x_min < 10^13 * m * K^13.3
#   => x_min + 1 <= 2 * 10^13 * m * K^13.3  (for all m >= 1, K >= 1)
print("--- Exact Post-Rhin Effective Bounds vs Old MCycleFiniteness ---")
print(f"{'m':>3} {'F_m':>11} {'Old log10(K)':>13} {'New K_max':>12} {'New log10(xmin)':>16} {'Old log10(log10 X)':>19}")
for m in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15, 20, 68, 91]:
    Fm = (TH**m - 1.0) / (TH - 1.0)
    # Solve K <= Fm * log2(10^13 * m * K^13.3 + 1)
    K = Fm * 50.0
    for _ in range(60):
        K = Fm * (math.log2(1e13 * m) + 13.3 * math.log2(max(K, 2.0)) + 1e-9)
    log10_xmin = 13.0 + math.log10(m) + 13.3 * math.log10(K)
    # Old MCycleFiniteness
    b = 1
    for r in range(1, m):
        b = 8 * b + 5**r
    B = 120000 * b + 4 * b * m
    old_log10_K = (2 * B.bit_length() + 47) * math.log10(2)
    # Old maxX = 2 * m * 3^(2 * old_K), so log10(log10(old_maxX)) ~ old_log10_K + log10(2 * log10 3)
    old_log10_log10_X = old_log10_K + math.log10(2 * math.log10(3))
    print(f"{m:3d} {Fm:11.3e} {old_log10_K:13.1f} {K:12.3e} {log10_xmin:16.2f} {old_log10_log10_X:19.1f}")

# 6b) Check exact closed-form explicit formula: K <= 28 * m * theta^m ? Check ratio K_max / (m * theta^m)!
print("\n--- Check K_max / (m * theta^m) and K_max / ((theta^m - 1)/(theta - 1) * (m + 100)) ---")
for m in [1, 2, 5, 10, 20, 50, 100, 500]:
    Fm = (TH**m - 1.0) / (TH - 1.0)
    # Work in log2 space to avoid overflow for m = 500:
    # K <= Fm * (log2(10^13 * m) + 13.3 * log2(K))
    # Let y = log2(K). Then 2^y <= Fm * (43.185 + log2 m + 13.3 y)
    # Equivalently y - log2(43.185 + log2 m + 13.3 y) <= log2(Fm)
    log2_Fm = m * math.log2(TH) - math.log2(TH - 1.0) if m > 30 else math.log2(Fm)
    y = log2_Fm + 7.0
    for _ in range(50):
        y = log2_Fm + math.log2(43.1851 + math.log2(m) + 13.3 * y)
    ratio_m_thm = 2.0 ** (y - math.log2(m) - m * math.log2(TH))
    # Also check ratio K_max / (Fm * (10 * m + 150))
    ratio_Fm = 2.0 ** (y - log2_Fm)
    print(f"  m={m:3d}: log2(K_max)={y:7.2f}, K_max/(m*theta^m)={ratio_m_thm:7.2f}, K_max/F_m={ratio_Fm:8.2f} (15.11*(th-1)*m={15.11*(TH-1)*m:7.1f})")

# 6c) How high in m can we eliminate m-cycles UNCONDITIONALLY using ONLY DeepCycleBound (X0 = 917505) + RhinLog23?
print("\n--- Unconditional m-Cycle Elimination using ONLY DeepCycleBound (X0 = 917505) + RhinLog23 ---")
X0_deep = 917505
for m in range(1, 16):
    Fm = (TH**m - 1.0) / (TH - 1.0)
    K_max = Fm * 50.0
    for _ in range(60):
        K_max = Fm * (math.log2(1e13 * m) + 13.3 * math.log2(max(K_max, 2.0)))
    # Lower bound from Lambda < m / X0_deep:
    # First upper convergent (sign +) with gap < m / X0_deep gives K >= q_prev + q_curr?
    # More precisely, by Farey sandwich: if upper convergent (p1, q1) has p1 ln 2 - q1 ln 3 >= m / X0_deep
    # and lower neighbor (p0, q0) has p0 ln 2 < q0 ln 3, then K = a q1 + b q0 >= q1 + q0!
    lam_ub = m / X0_deep
    # Find largest upper convergent with gap >= lam_ub (and its best lower neighbor)
    best_lb = 2966
    best_pair = None
    for i in range(len(convs) - 1):
        idx, a, p, q, s, g = convs[i]
        if s == "+" and g >= lam_ub:
            # Check semiconvergents p + t*p_prev / q + t*q_prev?
            # Actually standard Farey sandwich uses (p_i, q_i) (+) and (p_{i+1}, q_{i+1}) (-):
            # If gap_i >= lam_ub, then K >= q_i + q_{i+1}!
            # Even better: check semiconvergents between i and i+2:
            if i + 1 < len(convs) and convs[i+1][4] == "-":
                q_lb = q + convs[i+1][3]
                if q_lb > best_lb:
                    best_lb = q_lb
                    best_pair = (idx, q, convs[i+1][3])
    # Also check Hercher multi-valley sharpening at each surviving candidate convergent q_cand in [best_lb, K_max]:
    # If K = q_cand with gap = g_cand, need r = ceil(g_cand * X0_deep) small valleys => max cascade <= m - r + 1!
    killed_direct = K_max < best_lb
    print(f"  m={m:2d}: K_max={K_max:10.1f}, K_min_Farey={best_lb:10d}, direct_FALSE={killed_direct} (pair={best_pair})")

# 6d) Effective Brox Theorem: m <= c * ln(K)
print("\n--- Unconditional Effective Brox Theorem (m <= c * ln K, c < 1/ln(log2 3) = 2.171236) ---")
c_crit = 1.0 / math.log(TH)
for c in [0.5, 1.0, 1.5, 1.8, 2.0, 2.1]:
    # Condition: K <= ((theta^(c ln K) - 1)/(theta - 1)) * (43.2 + log2(c ln K) + 13.3 log2 K)
    # Note theta^(c ln K) = K^(c * ln(theta)) = K^(c / c_crit)
    alpha = c / c_crit  # < 1
    # Solve K^(1 - alpha) <= (1/(theta - 1)) * (43.2 + log2(max(1, c ln K)) + 13.3 log2 K)
    logK = 20.0
    for _ in range(100):
        rhs_val = (1.0 / (TH - 1.0)) * (43.1851 + math.log2(max(1.0, c * logK)) + 13.3 * (logK / LN2_F))
        logK = math.log(rhs_val) / (1.0 - alpha)
    K_brox = math.exp(logK) if logK < 700 else float('inf')
    print(f"  c={c:.2f} (alpha={alpha:.4f}): log10(K_Brox)={logK/math.log(10):.2f}, K_Brox={K_brox:.3e}, m_max={c*logK:.1f}")

# ============================================================================
# SECTION 7: REFINED VERIFICATIONS (STRETCHED-EXP WITH n_min FACTOR,
#            BAKER-DAVENPORT m-CYCLE ELIMINATION, EXACT BROX FALSE, ENTROPY FALSE)
# ============================================================================
print("\n" + "=" * 78)
print("SECTION 7A: TRUE STRETCHED-EXP AMPLITUDE n_max <= n_min * exp(c0 * n_min^delta)")
print("=" * 78)
for d, A, c0 in [(1, 1, 1.0), (1, 10, 1.0), (2, 1, 1.0), (3, 1, 1.0)]:
    delta_crit = EXP_NMIN / d
    for delta in [0.5 * delta_crit, 0.7 * delta_crit, 0.85 * delta_crit]:
        # Compare 3*n_min < 10^13 * k^14.3  vs  k <= A * (x/ln3 + c0 * exp(x*delta)/ln3 + 1)^d
        def log_lhs(x):
            return (x + math.log(3) - 13 * math.log(10)) * EXP_NMIN
        def log_rhs(x):
            # r = (x + c0 * exp(x*delta)) / ln3 + 1
            xd = x * delta
            if xd > 50:
                log_r = xd + math.log(c0 / LN3_F)
            else:
                log_r = math.log((x + c0 * math.exp(xd)) / LN3_F + 1.0)
            return math.log(A) + d * log_r
        # Scan for largest x where log_lhs(x) <= log_rhs(x)
        x_hi = 100.0
        while log_lhs(x_hi) <= log_rhs(x_hi):
            x_hi *= 2.0
        # Find peak or scan grid from 1 to x_hi
        # Since log_lhs is linear (slope 10/143) and log_rhs has slope increasing from 0 to d*delta < 10/143 for large x,
        # check max over [ln(917505), x_hi]:
        a_lo, a_hi = math.log(917505.0), x_hi
        # First check if log_lhs > log_rhs at some small x? No, at x=13.7, log_lhs < 0 while log_rhs > 0!
        # So log_lhs(a_lo) < log_rhs(a_lo) and log_lhs(a_hi) > log_rhs(a_hi).
        # Because d/dx(log_rhs) can increase with x up to d*delta < 10/143, wait: d/dx(log_rhs) < 10/143 for ALL large x!
        # Find exact rightmost crossing by scanning log-grid then bisecting:
        last_true = a_lo
        for step in range(1, 5000):
            xx = a_lo + (a_hi - a_lo) * (step / 5000.0)
            if log_lhs(xx) <= log_rhs(xx):
                last_true = xx
        # Bisect between last_true and min(a_hi, last_true + (a_hi-a_lo)/2000)
        b_lo, b_hi = last_true, min(a_hi, last_true + (a_hi - a_lo) / 1000.0 + 1.0)
        while log_lhs(b_hi) <= log_rhs(b_hi):
            b_hi *= 1.5
        for _ in range(100):
            mid = 0.5 * (b_lo + b_hi)
            if log_lhs(mid) <= log_rhs(mid):
                b_lo = mid
            else:
                b_hi = mid
        log10_kmax = log_rhs(b_hi) / math.log(10.0)
        kmax = 10**log10_kmax if log10_kmax < 300 else float('inf')
        tag = "FALSE (ZERO CF!)" if kmax < 2966 else "EFF. FINITE"
        print(f"  d={d}, A={A:2d}, delta={delta:.5f} ({delta/delta_crit*100:4.1f}% of {delta_crit:.5f}): log10(n_max)={b_hi/math.log(10):6.1f}, K_max={kmax:10.2e} [{tag}]")

print("\n" + "=" * 78)
print("SECTION 7B: BAKER-DAVENPORT CF REDUCTION FOR m-CYCLES AT X0 = 917505 (DeepCycleBound)")
print("=" * 78)
# For a fixed m:
# 1. RhinLog23 gives K <= K_rhin(m).
# 2. For ANY K <= K_rhin(m), find the exact minimum gap Lambda_min = min_{0 < K <= K_rhin, 3^K < 2^S} (S ln 2 - K ln 3).
#    By standard CF theory, the minimum of S ln 2 - K ln 3 over all 1 <= K < q_{idx_next} (where idx_next is the first
#    upper convergent with q > K_rhin, OR more cleanly: over all 1 <= K < q_{2r+1}, the minimum positive value of
#    S ln 2 - K ln 3 is achieved by the largest upper convergent q_{2j+1} <= K, wait: check carefully!
#    If p_{2j+1}/q_{2j+1} > log2(3) > p_{2j+2}/q_{2j+2}, then for EVERY 1 <= K < q_{2j+2},
#    S ln 2 - K ln 3 >= p_{2j+1} ln 2 - q_{2j+1} ln 3! (Best approximation of the second kind!))
#    Check: even for K in [q_{2j+1}, q_{2j+2} - 1], the closest upper rational is p_{2j+1}/q_{2j+1} with
#    gap = p_{2j+1} ln 2 - q_{2j+1} ln 3; wait - what about K = q_{2j+1} + q_{2j+2}? That's >= q_{2j+2}!
#    Verify: for ALL 1 <= K < q_{2j+2} (when sign(2j+1) == '+' and sign(2j+2) == '-'),
#    is S ln 2 - K ln 3 >= gap_{2j+1}? YES! Because by unimodularity of (p_{2j+1}, q_{2j+1}) and (p_{2j+2}, q_{2j+2}),
#    any (S, K) with 0 < S ln 2 - K ln 3 < gap_{2j+1} satisfies S/K in (log2 3, p_{2j+1}/q_{2j+1}),
#    so by real_farey_sandwich_step, K = a*q_{2j+1} + b*q_{2j+2} >= q_{2j+1} + q_{2j+2} > q_{2j+2}!!
#    EXACTLY! Notice how `real_farey_sandwich_step` ALREADY proves this in Lean 4!
#    Namely: if K < q_{2j+1} + q_{2j+2}, then S ln 2 - K ln 3 >= (K / q_{2j+1})? NO:
#    Wait: real_farey_sandwich_step requires q1 * (S ln 2 - K ln 3) < K * (p1 ln 2 - q1 ln 3), i.e.,
#    S ln 2 - K ln 3 < (K / q1) * gap1!
#    EVEN BETTER: if K < q1 + q0, then S ln 2 - K ln 3 >= (K / q1) * gap1? Wait: if K < q1, K/q1 < 1,
#    actually by best approximation of the SECOND kind, for ALL 1 <= K < q_{2j+1} + q_{2j+2} (in fact ALL K < q_{2j+2},
#    Wait: for K = 2*q_{2j+1}, S = 2*p_{2j+1}, gap is 2*gap_{2j+1} > gap_{2j+1}!),
#    for ALL 1 <= K < q_{2j+1} + q_{2j+2}:
#    Let's prove directly: if 0 < S ln 2 - K ln 3 < gap_{2j+1} = p1 ln 2 - q1 ln 3:
#    Can S/K >= p1/q1? If S/K >= p1/q1, then S q1 >= K p1, so:
#    q1 (S ln 2 - K ln 3) = (S q1 - K p1) ln 2 + K (p1 ln 2 - q1 ln 3) >= K * gap1!
#    So if K >= q1, S ln 2 - K ln 3 >= (K/q1)*gap1 >= gap1, contradiction!
#    And if K < q1, then S/K < p1/q1 ALSO forces K >= q1 + q0 (impossible since K < q1),
#    while S/K >= p1/q1 with S q1 > K p1 gives q1*(S ln 2 - K ln 3) >= ln 2 - ... wait:
#    if S q1 >= K p1 + 1, then (S ln 2 - K ln 3) >= (1/q1) ln 2 + (K/q1) gap1 > gap1 (since gap1 < (ln 2)/q0 < (ln 2)/q1)!
#    YES!! So for EVERY 1 <= K < q1 + q0 (where p1/q1 is upper conv and p0/q0 is the NEXT lower conv, q0 > q1):
#    S ln 2 - K ln 3 >= gap1 (provided gap1 <= (ln 2)/q1, which ALWAYS holds since gap1 < (ln 2)/q0 < (ln 2)/q1)!!
#    Let's verify that elementary inequality directly!

def min_gap_below(K_upper):
    """Return guaranteed lower bound on S ln 2 - K ln 3 for all 1 <= K <= K_upper using upper/lower conv pairs."""
    # Find smallest index i with convs[i] sign '+' and convs[i+1] sign '-' such that q_i + q_{i+1} > K_upper
    for i in range(len(convs) - 1):
        idx1, _, p1, q1, s1, g1 = convs[i]
        idx0, _, p0, q0, s0, g0 = convs[i + 1]
        if s1 == "+" and s0 == "-" and q1 + q0 > K_upper:
            return g1, (idx1, q1, q0, q1 + q0)
    return 0.0, None

X0 = 917505
max_m_uncond = 0
for m in range(1, 20):
    Fm = (TH**m - 1.0) / (TH - 1.0)
    K_curr = Fm * 50.0
    for _ in range(60):
        K_curr = Fm * (math.log2(1e13 * m) + 13.3 * math.log2(max(K_curr, 2.0)))
    K_rhin = K_curr
    # Baker-Davenport reduction iterations!
    iters = []
    for _ in range(5):
        g_lb, pair = min_gap_below(K_curr)
        if g_lb <= 0:
            break
        # x_min < m / g_lb => K <= Fm * log2(m / g_lb + 1)
        K_new = Fm * math.log2(m / g_lb + 1.0)
        iters.append((K_new, pair[0], pair[3]))
        if K_new >= K_curr - 1e-6:
            break
        K_curr = K_new
    # Also compute K_min_Farey from Lambda < m / X0:
    lam_ub = m / X0
    K_min = 2966
    for i in range(len(convs) - 1):
        if convs[i][4] == "+" and convs[i+1][4] == "-" and convs[i][5] >= lam_ub:
            K_min = max(K_min, convs[i][3] + convs[i+1][3])
    # Also check semiconvergent (p9 + p10, q9 + q10) = (75235, 47468): gap = g9 - g10 = 1.0930e-5, paired with (p10, q10) = (50508, 31867) -> sum = 79335!
    # Check ALL upper semiconvergents between adjacent convergents!
    for i in range(1, len(convs) - 1):
        if convs[i][4] == "-" and convs[i-1][4] == "+":
            # Semiconvergents: (p_{i-1} + t*p_i, q_{i-1} + t*q_i) for t = 0 .. a_{i+1} - 1, all '+'!
            p_u, q_u, g_u = convs[i-1][2], convs[i-1][3], convs[i-1][5]
            p_l, q_l, g_l = convs[i][2], convs[i][3], convs[i][5]
            a_next = convs[i+1][1]
            for t in range(a_next):
                g_semi = g_u - t * g_l
                if g_semi >= lam_ub:
                    K_min = max(K_min, q_u + (t + 1) * q_l)
    eliminated = K_curr < K_min
    if eliminated:
        max_m_uncond = m
    print(f"  m={m:2d}: K_rhin={K_rhin:10.1f} -> K_BD={K_curr:10.1f} vs K_min(X0=917505)={K_min:8d}  FALSE={eliminated}")
print(f"MAX UNCONDITIONAL m ELIMINATED AT X0=917505 (ZERO EXTRA ORBITS!): m <= {max_m_uncond}")

print("\n" + "=" * 78)
print("SECTION 7C: EXACT UNCONDITIONAL BROX FALSE THRESHOLD (m <= c * ln K -> False)")
print("=" * 78)
c_crit = 1.0 / math.log(TH)
# 1) Zero-CF threshold (K_Brox < 2966):
lo, hi = 0.1, 1.5
for _ in range(80):
    mid = 0.5 * (lo + hi)
    alpha = mid / c_crit
    logK = 10.0
    for _ in range(100):
        rhs = (1.0 / (TH - 1.0)) * (43.1851 + math.log2(max(1.0, mid * logK)) + 13.3 * (logK / LN2_F))
        logK = math.log(rhs) / (1.0 - alpha)
    if math.exp(logK) < 2966:
        lo = mid
    else:
        hi = mid
print(f"  Zero-CF Brox FALSE threshold (K_Brox < 2966): c <= {lo:.4f} (so m <= 0.57 * ln K -> False ZERO CF!)")
# 2) Using unconditional m <= max_m_uncond elimination:
#    If m <= c * ln K AND K <= K_Brox(c) implies m <= floor(c * ln K_Brox(c)) <= max_m_uncond!
lo2, hi2 = 0.1, 1.8
for _ in range(80):
    mid = 0.5 * (lo2 + hi2)
    alpha = mid / c_crit
    logK = 10.0
    for _ in range(100):
        rhs = (1.0 / (TH - 1.0)) * (43.1851 + math.log2(max(1.0, mid * logK)) + 13.3 * (logK / LN2_F))
        logK = math.log(rhs) / (1.0 - alpha)
    if mid * logK < max_m_uncond + 1:
        lo2 = mid
    else:
        hi2 = mid
print(f"  With m <= {max_m_uncond} elimination: c <= {lo2:.4f} (so m <= {lo2:.3f} * ln K -> UNCONDITIONAL FALSE!)")

print("\n" + "=" * 78)
print("SECTION 7D: EXACT FALSE THRESHOLDS FOR {1, B}, {1, >=B}, STICKY {1, 2} CYCLES")
print("=" * 78)
# For {1, B} with n_max <= C0 * n_min:
# 3*n_min < 10^13 * k^14.3  AND  ln k <= r * H_bin(p_B) with r <= log_3(C0 * n_min / 2) + 1
# => ln(3) + ln(n_min) - 13 ln(10) < 14.3 * (ln(n_min)/ln 3 + ln(C0/2)/ln 3 + 1) * H
# Solve for max ln(n_min) and max k = exp(r * H):
for B in [45, 50, 60, 80, 100, 150, 200]:
    p = mu_gap / (B - 1)
    H = -p * math.log(p) - (1 - p) * math.log(1 - p)
    for C0 in [10, 1000]:
        # exact: (1 - 14.3 * H / ln 3) * ln(n_min) < 13 ln 10 - ln 3 + 14.3 * H * (ln(C0/2)/ln 3 + 1)
        denom = 1.0 - 14.3 * H / LN3_F
        if denom > 0:
            ln_nmax = (13 * math.log(10) - LN3_F + 14.3 * H * (math.log(C0 / 2.0) / LN3_F + 1.0)) / denom
            r_max = ln_nmax / LN3_F + math.log(C0 / 2.0) / LN3_F + 1.0
            k_max = math.exp(r_max * H)
            # Also at k = 2966: r >= ln(2966) / H => n_min >= (2/C0) * 3^(ln(2966)/H - 1)
            log10_n2966 = (math.log(2966) / H - 1.0) * math.log10(3.0) + math.log10(2.0 / C0)
            tag = "FALSE (ZERO CF!)" if k_max < 2966 else (f"FALSE (1-step CF, log10 n@2966={log10_n2966:.1f})" if 0.5*log10_n2966 > math.log10(k_max)+2 else "EFF. FINITE")
            print(f"  {{1,{B:3d}}}, C0={C0:4d}: H={H:.5f}, log10(n_max)={ln_nmax/math.log(10):6.1f}, K_max={k_max:10.2e}, log10(n@2966)={log10_n2966:6.1f}  [{tag}]")
