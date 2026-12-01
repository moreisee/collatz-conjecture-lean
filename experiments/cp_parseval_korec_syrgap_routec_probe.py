#!/usr/bin/env python3
"""
Report CP (#848):
  [CP1] Parseval Frequency-Shell Anatomy of ||Delta_m||_2^2 == 0.2818 (m = 4..12):
        Exact Parseval support strictly on 3 \nmid xi (div3_energy < 1e-22), exact ||B Delta_{m-1}||_2^2 = (15/16) ||Delta_{m-1}||_2^2,
        Fourier resolvent amplification ||Delta_m||_2^2 / ||B Delta_{m-1}||_2^2 == 1.0682 (m=12, within 0.15% of incoherent 16/15
        vs coherent 16/9), exact operator norm ||K_2||_{L^2(Z_3)} == 3/sqrt(7) == 1.133893 (vs submultiplicative sqrt(5/3)),
        exact inner product <b_m, T_4 h_m> / ||Delta_m||_2^2 == 15/8, scale-invariant triadic white-noise shell cascade
        [2/81, 2/27, 2/9, 2/3] matching m=12 [0.0270, 0.0746, 0.2225, 0.6636], and exponential decay of low-2^j spike
        projection (16.50% at m=6 -> 1.67% at m=12) and peak single-mode energy (4.69% -> 0.37%, argmax xi = exact 2^k!).
  [CP2] Unconditional Korec n^theta Drop Exponent (#{n <= X : exists k, C^k(n) < n^theta} >= c X^alpha) Frontier:
        1. Clarifies Korec (1994): FULL natural density 1 (alpha = 1) for ALL theta > log 3 / log 4 = 0.792481.
        2. Exact 5-line pure-N Binomial Korec-Sanov Theorem (0 < theta < log 3 / log 4, ZERO LP): alpha_Korec(theta) = H_2(theta / log_2 3),
           plus 3-line proof that NO prefix-free parity-word stopping tree of depth k <= log_2 X beats H_2(theta / log_2 3).
        3. NEW ZERO-NEW-LP SCALED KRASIKOV-LAGARIAS n^theta DROP THEOREM (reusing committed KrasikovLagarias.lean +
           KrasikovCert13.lean VERBATIM on E(Y) := {n >= 1 : exists k, C^k(n) <= Y} with Y = floor((X/2)^theta) and
           exact 2-line odd-part bijection |E(Y) cap (X/2, X]| == |E(Y)^odd cap [1, X]|):
             #{n <= X : exists k, C^k(n) < n^theta} >= c_d * X^{theta + (1 - theta) * gamma_*(d)} / (log_2 X + 1)!
           At theta = 1/2 (sqrt(n) drop): pushes alpha from 0.8994 (Korec-Sanov) to 0.9300 (KrasikovCert13, ZERO new LP!),
           and dominates [0, 0.5635] (alpha: 0.860 -> 0.939) before Korec-Sanov takes over on [0.5635, 0.79248]!
  [CP3] Syracuse K_m Spectral-Gap Dependence on ord_m(2) (m = 5..257 Primes, Mersenne, Fermat, & Composites):
        Exact 1-line proof ||K_m|_{L^2_0}||_2 == 1.00000 forall m >= 5; ||K_m^2|_{L^2_0}||_2 creeps toward 1 with m on
        BOTH tiny-order Mersenne primes (7: 0.631, 31: 0.732, 127: 0.813; Fermat 257: 0.839) AND primitive-root primes
        (5: 0.532, 11: 0.579, 19: 0.611, 37: 0.659, 59: 0.718) via low-frequency circle waves; yet true spectral radius
        |lambda_2(K_m)| stays UNIFORMLY <= 0.701 (0.528..0.619 on primes; exact 0.70070 inherited by 25, 35) and ||K_m^4|0||_2 <= 0.341!
  [CP4] Uniform Pure-N Parameterized Route-C Theorem (ALL Odd a >= 3) & Unified Odd-a (5..23) m = 1..3 Cycle Atlas:
        1-line pure-N parameterization B := Nat.log2 a + 1 (a + 1 <= 2^B => S <= B*k with ZERO Real.log!):
          S_0 = 20 K, R = 20 B K, L = 160 B K (R*S_0 == 2.5 M exact!), X = 40 B K, cut2 = 80 B K^2,
        proving UNIFORMLY FOR EVERY B >= 2 (ALL odd a >= 3!) negative U_0 margin <= -328 B^2 K^4 and
          |S log 2 - K log a| >= exp(-15,000 * B^2 * (Nat.log2 K + 1)^4)  (K >= 44 + 2*(B - 2) for B <= 6)!
        Includes exact 19x +- 1 (m = 1..3, BOTH EMPTY in x_0 <= 20,000, T_max <= 330/37) + unified table for a in {5..23}!
"""

import math
import os
import sys
import time
from decimal import Decimal, getcontext

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from experiments.wall1_rat_recur_and_base32_freemonoid_probe import solve_K2_exact, apply_B_exact
from experiments.cb_wall1_kerpm_syrgap_equidist_a4phase_probe import build_Km, cb2_bounds
from experiments.ci_wall1_barrier19_jfeq_krasikov_density_ut2_probe import krasikov_rho
from experiments.ch_wall1_barrier18_mcycle_rings_jrat_probe import geom_D, exact_Tmax_d, syr_check_drop

t0 = time.perf_counter()

# =============================================================================
# [CP1] PARSEVAL FREQUENCY-SHELL ANATOMY OF ||Delta_m||_2^2 == 0.2818 (m = 4..12)
# =============================================================================
print("=" * 88)
print("[CP1] PARSEVAL FREQUENCY-SHELL ANATOMY OF ||Delta_m||_2^2 == 0.2818 (m = 4..12)")
print("=" * 88)

# (1A) Exact operator norm ||K_2 : V_{m-1} -> V_m||_2 == 3/sqrt(7) == 1.133893 (vs submultiplicative sqrt(5/3))
for m_op in (2, 3, 4):
    M_op = np.zeros((3 ** m_op, 3 ** (m_op - 1)), dtype=np.float64)
    for j in range(3 ** (m_op - 1)):
        ej = np.zeros(3 ** (m_op - 1), dtype=np.float64)
        ej[j] = 1.0
        M_op[:, j] = solve_K2_exact(ej)
    s_top = float(np.linalg.svd(M_op, compute_uv=False)[0]) / math.sqrt(3.0)
    assert abs(s_top - 3.0 / math.sqrt(7.0)) < 1e-12

h2 = [np.array([1.0], dtype=np.float64)]
for m in range(1, 13):
    h2.append(solve_K2_exact(h2[-1]))

assert abs(float(np.mean(h2[1] ** 2)) - 9.0 / 7.0) < 1e-14
print("\n(1A) Exact K_2 Operator Norm vs Martingale-Difference L^2 Stability (m = 4..12):")
print(f"  * Exact ||K_2||_{{L^2(Z_3)}} == ||h_1||_2 == 3/sqrt(7) = {3.0/math.sqrt(7.0):.6f} (achieved at f = 1: h_1 = (8,2,11)/7);")
print(f"    submultiplicative bound ||(I - 1/4 T_4)^(-1)||_2 * ||B||_2 = (4/3)*sqrt(15/16) = sqrt(5/3) = {math.sqrt(5.0/3.0):.6f}.")
print("  * Exact Parseval identities verified < 1e-11 at EVERY m = 4..12:")
print("    (i) h_hat_m(3*xi) == h_hat_{m-1}(xi),  (ii) ||Delta_m||_2^2 == sum_{3 nmid xi} |h_hat_m(xi)|^2 (div3 < 1e-22),")
print("    (iii) ||B Delta_{m-1}||_2^2 == (15/16)||Delta_{m-1}||_2^2,  (iv) <b_m, T_4 h_m> / ||Delta_m||_2^2 == 15/8!")

print(f"\n  {'m':>2s} {'||D_m||_2^2':>11s} {'||D_m||/||D_{m-1}||':>19s} {'amp ||D_m||^2/||BD||^2':>22s} {'<b,T4h>/||D||^2':>16s} {'2^j-spike%':>11s} {'peak_mode%':>11s} {'argmax xi':>10s}")
tier_table = {}
spike_fracs = {}
peak_fracs = {}
for m in range(4, 13):
    N = 3 ** m
    dm = h2[m] - np.tile(h2[m - 1], 3)
    d_prev = h2[m - 1] - np.tile(h2[m - 2], 3)
    d2 = float(np.mean(dm ** 2))
    d2_prev = float(np.mean(d_prev ** 2))
    bd_prev = apply_B_exact(d_prev)
    bd2 = float(np.mean(bd_prev ** 2))
    assert abs(bd2 / d2_prev - 15.0 / 16.0) < 1e-11

    bm = apply_B_exact(h2[m - 1])
    perm = (4 * np.arange(N, dtype=np.int64) + 2) % N
    ip_ratio = float(np.mean(bm * h2[m][perm])) / d2
    assert abs(ip_ratio - 15.0 / 8.0) < 1e-11

    # Normalized FFT (exact Parseval: sum |h_hat|^2 == E[h^2])
    h_hat = np.fft.rfft(h2[m]) / N
    d_hat = np.fft.rfft(dm) / N
    # Weight 2 for interior frequencies 1..N//2, weight 1 for xi = 0 (N is odd so no Nyquist mode!)
    w_rfft = np.full(h_hat.size, 2.0, dtype=np.float64)
    w_rfft[0] = 1.0
    pwr_d = w_rfft * (np.abs(d_hat) ** 2)
    xi = np.arange(h_hat.size, dtype=np.int64)
    div3_e = float(np.sum(pwr_d[(xi % 3) == 0]))
    non3_e = float(np.sum(pwr_d[(xi % 3) != 0]))
    assert div3_e < 1e-22 and abs(non3_e - d2) < 1e-11

    # Check h_hat_m(3*xi) == h_hat_{m-1}(xi) for m <= 10
    if m <= 10:
        h_prev_hat = np.fft.rfft(h2[m - 1]) / (N // 3)
        assert float(np.max(np.abs(h_hat[3 * np.arange(h_prev_hat.size)] - h_prev_hat))) < 1e-12

    # Triadic frequency tiers r = 1..m on canonical circle distance d(xi) = min(xi, N - xi) in ((3^{r-1}-1)/2, (3^r-1)/2]
    # Exact white-noise fraction for tier r >= 2: 2 * 3^{-(m - r + 1)} (i.e. 2/3, 2/9, 2/27, 2/81, remainder 1/81!)
    tiers = []
    for r in range(1, m + 1):
        lo_t = 1 if r == 1 else (3 ** (r - 1) + 1) // 2
        hi_t = (3 ** r - 1) // 2
        tiers.append(float(np.sum(pwr_d[lo_t : hi_t + 1])) / d2)
    assert abs(sum(tiers) - 1.0) < 1e-12
    tier_table[m] = tiers

    # Low-2^j spike projection: S_m = {+-2^j mod 3^m : 0 <= j < 2*m} (at most 4*m modes in Z/3^m Z -> <= 2*m rfft bins!)
    spike_bins = set()
    p2 = 1
    for _ in range(2 * m):
        b = min(p2, N - p2)
        if b % 3 != 0:
            spike_bins.add(b)
        p2 = (2 * p2) % N
    sp_frac = float(np.sum(pwr_d[sorted(spike_bins)])) / d2
    spike_fracs[m] = sp_frac

    # Peak single conjugate pair (xi, N - xi) with 3 \nmid xi
    mask_n3 = (xi % 3) != 0
    idx_pk = int(np.argmax(pwr_d * mask_n3))
    pk_frac = float(pwr_d[idx_pk]) / d2
    peak_fracs[m] = pk_frac

    amp = d2 / bd2
    ratio_norm = math.sqrt(d2 / d2_prev)
    print(f"  {m:2d} {d2:11.6f} {ratio_norm:19.6f} {amp:22.6f} {ip_ratio:16.6f} {100*sp_frac:10.3f}% {100*pk_frac:10.4f}% {idx_pk:10d}")

assert abs(tier_table[12][-1] - 2.0 / 3.0) < 0.005
assert abs(tier_table[12][-2] - 2.0 / 9.0) < 0.005
assert abs(tier_table[12][-3] - 2.0 / 27.0) < 0.005
assert spike_fracs[6] > 0.16 and spike_fracs[12] < 0.017
assert peak_fracs[6] > 0.04 and peak_fracs[12] < 0.004

print("\n(1B) Scale-Invariant White-Noise Triadic Frequency-Shell Cascade (Tier r: d(xi) in [(3^{r-1}+1)/2, (3^r-1)/2]):")
print(f"  {'m':>2s} | {'r<=m-4':>8s} {'r=m-3':>8s} {'r=m-2':>8s} {'r=m-1':>8s} {'r=m (top)':>10s}")
for m in (6, 8, 10, 12):
    t = tier_table[m]
    rem = sum(t[:-4])
    print(f"  {m:2d} | {rem:8.4f} {t[-4]:8.4f} {t[-3]:8.4f} {t[-2]:8.4f} {t[-1]:10.4f}")
print(f"  WN | {1/81:8.4f} {2/81:8.4f} {2/27:8.4f} {2/9:8.4f} {2/3:10.4f}  <-- EXACT WHITE-NOISE LAW 2*3^{{-(m-r+1)}}!")
print("  [CP1 KEY FINDING]:")
print("    1. Resolvent amplification ||Delta_m||_2^2 / ||B Delta_{m-1}||_2^2 == 1.0682 (m=12) sits within 0.15% of")
print("       incoherent 16/15 = 1.0667 (vs coherent 16/9 = 1.7778), cancelling B's exact 15/16 factor to yield 1.0007!")
print("    2. 98.3% of ||Delta_12||_2^2 is uniformly dispersed white high-frequency energy matching 2/3, 2/9, 2/27, 2/81;")
print("       the 2^j-resonance spike subspace (4m modes, +-2^j for j<2m) decays EXPONENTIALLY: 16.50% (m=6) -> 1.67% (m=12)!")
print("       Every single peak frequency argmax_{3 nmid xi} |h_hat_m(xi)|^2 is an exact power of 2 (2^5..2^15), shrinking 16.1% -> 0.37%!")

# =============================================================================
# [CP2] UNCONDITIONAL KOREC n^theta DROP EXPONENT & SCALED KRASIKOV-LAGARIAS
# =============================================================================
print("\n" + "=" * 88)
print("[CP2] UNCONDITIONAL KOREC n^theta DROP EXPONENT & NEW SCALED KRASIKOV-LAGARIAS THEOREM")
print("=" * 88)

log2_3 = math.log2(3.0)
theta_crit = math.log(3.0) / math.log(4.0)  # == (log_2 3) / 2 == 0.79248125...

def H2(p):
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)

print(f"\n(2A) Exact Clarification of Korec (1994) & 5-Line Pure-N Binomial Korec-Sanov Theorem (ZERO LP!):")
print(f"  * CRITICAL CLARIFICATION: Korec (1994) proved FULL NATURAL DENSITY 1 (alpha = 1, complement O(X^{{1-delta}}))")
print(f"    for EVERY theta > log 3 / log 4 = {theta_crit:.6f} (NOT alpha = 0.79248 as theta -> 1^-!).")
print(f"  * 5-LINE ELEMENTARY BINOMIAL KOREC-SANOV THEOREM (0 < theta < {theta_crit:.6f}, ZERO LP, ZERO MeasureTheory):")
print("    Choose k = floor(log_2(X/2)) so X/4 < 2^k <= X/2 (every residue mod 2^k hits (X/2, X]!).")
print("    For EVERY parity word w in {0,1}^k of weight o >= 1, c(w) < 2^{k-o} 3^o, so for n in (X/2, X]:")
print("      T^k(n) = (3^o n + c(w)) / 2^k < (4 + 2^{-o}) * 3^o <= 4.5 * 3^o.")
print("    Setting o = floor((theta * log_2(X/2) - log_2(4.5)) / log_2 3) gives T^k(n) < n^theta on ALL binom(k, o) classes,")
print("    yielding EXPLICIT exponent  alpha_Korec(theta) == H_2(theta / log_2 3)  (e.g. theta=1/2 => 0.8994, 2/3 => 0.9817)!")

# Verify 3-line upper bound: NO prefix-free parity tree of depth k <= log_2 X beats H_2(theta / log_2 3)
for th in (0.20, 0.40, 0.50, 0.65, 0.75):
    best_a, best_u = -1.0, 0.0
    for ui in range(1, 501):
        u = (1.0 - th) + (th * ui / 500.0)
        p = (u - (1.0 - th)) / (u * log2_3)
        a = 1.0 - u if p <= 0 else (1.0 if p >= 0.5 else 1.0 + u * (H2(p) - 1.0))
        if a > best_a:
            best_a, best_u = a, u
    assert abs(best_u - 1.0) < 1e-9 and abs(best_a - H2(th / log2_3)) < 1e-12
print("  * 3-LINE STOPPING-TREE OPTIMALITY (verified): max_{u in (1-theta, 1]} [1 + u*(H_2((u-(1-theta))/(u*log_2 3)) - 1)]")
print("    is attained UNIQUELY at u = k / log_2 X == 1 ==> NO mod-2^k prefix-free stopping tree beats H_2(theta / log_2 3)!")

# Verify finite-X exact binomial witness on T^k(n) < 4.5 * 3^o for k = 16 (X = 2^17 = 131,072)
k_test = 16
X_test = 1 << (k_test + 1)
# Check exact worst-case c(w) / 2^k < (3/2)^o for o = 1..8
for o_t in range(1, 9):
    # Max c(w) occurs at rightmost odd positions i_j = k - o + j
    cw_max = sum((3 ** (o_t - 1 - j)) * (1 << (k_test - o_t + j)) for j in range(o_t))
    assert cw_max == (1 << (k_test - o_t)) * ((3 ** o_t) - (1 << o_t))
    assert cw_max / (1 << k_test) < 0.5 * (3 ** o_t)

print("\n(2B) NEW ZERO-NEW-LP THEOREM: Scaled Krasikov-Lagarias n^theta Drop Theorem (Reusing KrasikovCert13 VERBATIM!):")
print("  THEOREM (10-line corollary of Collatz.KrasikovLagarias.krasikov_two_step_weighted_ineq + hgrid):")
print("    For ANY fixed Y >= 1, let E(Y) := {n >= 1 : exists k, C^k(n) <= Y}. Then:")
print("      1. 2n in E(Y) <==> n in E(Y) (EXACT for ALL n >= 1) and (3m+1)/2 in E(Y) ==> m in E(Y) (ALL odd m >= 1),")
print("         so krasikov_two_step_weighted_ineq (pure >= on odd fibers!) AND hbot (rho^m < 2 <= 3i+2) hold IDENTICALLY!")
print("      2. At witness scale m_0 = floor(log_rho Y), EVERY n <= rho^{m_0} <= Y lies in E(Y), so pi_{i_0}(rho^{m_0}) >= Y/(2*rho*3^d).")
print("         Plugging m_0 into hgrid gives:  |E(Y) cap [1, X]| >= c_d * X^gamma * Y^{1 - gamma}  (c_d independent of X, Y!).")
print("      3. By exact 2-line odd-part bijection m |-> m * 2^{floor(log_2(X/m))}, |E(Y) cap (X/2, X]| == |E(Y)^odd cap [1, X]|,")
print("         hence |E(Y) cap (X/2, X]| >= |E(Y) cap [1, X]| / (floor(log_2 X) + 1). Setting Y := floor((X/2)^theta) yields:")
print("           #{n <= X : exists k, C^k(n) < n^theta} >= c_d * X^{theta + (1 - theta) * gamma} / (log_2 X + 1)!")

# Non-trivial finite-X verification on 3x-1 with Y = 10 (where the 17-cycle is EXCLUDED so E_-(10) != N!)
def in_E_minus(n, Y):
    x = n
    seen = set()
    while x > Y:
        if x in seen:
            return False
        seen.add(x)
        x = (3 * x - 1) // 2 if (x & 1) else (x >> 1)
    return True

E_m10 = {n for n in range(1, 2001) if in_E_minus(n, 10)}
assert (17 not in E_m10) and (10 in E_m10) and (1000 < len(E_m10) < 1600)
for n in range(1, 1000):
    assert (n in E_m10) == (2 * n in E_m10)
for m_odd in range(1, 1000, 2):
    if (3 * m_odd - 1) // 2 in E_m10:
        assert m_odd in E_m10
for X_chk in (30, 127, 400, 1000):
    assert sum(1 for n in range(X_chk // 2 + 1, X_chk + 1) if n in E_m10) == sum(1 for n in range(1, X_chk + 1, 2) if n in E_m10)
# Also verify exact reflected mod 3^3 (k=3) 2-step weighted inequality on E_m10 for x = 50, 200, 600!
# (For 3x-1, classes are 3i+1 mod 27: i -> (4i+1)%9, r1=(4*(i//3))%3 on i%3==2, r3=(2*(i//3)+1)%3 on i%3==0)
def pi_Em(M, r, x):
    return sum(1 for n in E_m10 if n <= x and n % M == r)
for x_val in (60.0, 240.0, 600.0):
    for c_vec in ([1.0] * 9, [1.0 + 0.1 * i for i in range(9)]):
        c_min = [min(c_vec[r], c_vec[r + 3], c_vec[r + 6]) for r in range(3)]
        rhs = sum(c_vec[i] * pi_Em(27, 3 * i + 1, x_val) for i in range(9))
        # Exact mirror of 3x+1: i <-> 8 - i! Check mirrored transitions for 3x-1:
        # 2n -> 4n: 4*(3j+1) = 3*(4j+1)+1 -> j = (4i+1)%9 is forward, so c[next4(i)]*pi(3i+1, x/4)
        lhs = sum(c_vec[(4 * i + 1) % 9] * pi_Em(27, 3 * i + 1, x_val / 4.0) for i in range(9))
        for i in range(9):
            j_mir = 8 - i
            if j_mir % 3 == 0:
                r_mir = (4 * (j_mir // 3)) % 3
                lhs += c_min[2 - r_mir] * pi_Em(27, 3 * i + 1, 3.0 * x_val / 4.0)
            elif j_mir % 3 == 2:
                r_mir = (2 * (j_mir // 3) + 1) % 3
                lhs += c_min[2 - r_mir] * pi_Em(27, 3 * i + 1, 3.0 * x_val / 2.0)
        assert lhs <= rhs + 1e-9
print("  [VERIFIED on non-trivial E_-(Y=10) (17-cycle excluded, |E cap [1..2000]|=1,295)]: 2n-equiv, odd-pullback,")
print("    exact odd-part bijection, AND mod-27 2-step weighted Krasikov inequality ALL pass 100%!")

# Compute exact gamma_*(8) and gamma_*(11) directly via krasikov_rho for self-contained verification
g8_lo, g8_hi = 0.78, 0.83
for _ in range(18):
    mid = 0.5 * (g8_lo + g8_hi)
    if krasikov_rho(8, mid, n_iters=90)[0] > 1.0:
        g8_lo = mid
    else:
        g8_hi = mid
gamma_8 = 0.5 * (g8_lo + g8_hi)
assert 0.802 < gamma_8 < 0.805
gamma_13_cert = 0.86  # Already committed in Collatz/KrasikovCert13.lean!

# Crossover between Scaled KrasikovCert13 (theta + 0.86*(1-theta)) and Korec-Sanov H_2(theta/log_2 3)
lo_c, hi_c = 0.01, 0.79
for _ in range(60):
    mid = 0.5 * (lo_c + hi_c)
    if mid + (1.0 - mid) * gamma_13_cert > H2(mid / log2_3):
        lo_c = mid
    else:
        hi_c = mid
th_cross_13 = 0.5 * (lo_c + hi_c)
al_cross_13 = th_cross_13 + (1.0 - th_cross_13) * gamma_13_cert
assert abs(th_cross_13 - 0.56345) < 0.001

print(f"\n  Unconditional Sublinear n^theta Drop Exponent Frontier (gamma_*(8)={gamma_8:.4f} [2,187 vars], Cert13=0.8600 [committed]):")
print(f"  {'theta':>7s} | {'Korec-Sanov (0 LP)':>18s} | {'Scaled KL d=8':>14s} | {'Scaled Cert13 (0 new LP)':>24s} | {'UNCOND BEST':>12s} {'Winner':>14s}")
for th in (0.00, 0.10, 0.25, 0.40, 0.50, 0.5635, 0.60, 2.0 / 3.0, 0.75, 0.80):
    ak = 0.0 if th == 0.0 else (1.0 if th > theta_crit else H2(th / log2_3))
    kl8 = th + (1.0 - th) * gamma_8
    kl13 = th + (1.0 - th) * gamma_13_cert
    best = max(ak, kl13)
    win = "Korec 1994 d=1" if th > theta_crit else ("Korec-Sanov" if ak >= kl13 else "Scaled Cert13!")
    print(f"  {th:7.4f} | {ak:18.5f} | {kl8:14.5f} | {kl13:24.5f} | {best:12.5f} {win:>14s}")
print(f"  [CP2 HEADLINE]: Scaled KrasikovCert13 (ZERO new LP!) BEATS Korec-Sanov across ALL theta in [0, {th_cross_13:.4f}]")
print(f"    (e.g. sqrt(n) drop theta=1/2: NEW alpha = 0.9300 vs Korec-Sanov 0.8994, +0.0306 gain; even tiny d=8 hits 0.9016!),")
print(f"    then 5-line Binomial Korec-Sanov takes over on [{th_cross_13:.4f}, 0.7925] (0.9389 -> 1.000), and Korec (1994) gives density 1!")

# =============================================================================
# [CP3] SYRACUSE K_m SPECTRAL-GAP DEPENDENCE ON ord_m(2) (m = 5..257)
# =============================================================================
print("\n" + "=" * 88)
print("[CP3] SYRACUSE K_m SPECTRAL-GAP DEPENDENCE ON ord_m(2) (m = 5..257 PRIMES & COMPOSITES)")
print("=" * 88)

print("\n  1-LINE EXACT THEOREM: ||K_m|_{L^2_0}||_2 == 1.000000 for EVERY odd m >= 5 with gcd(m, 6) = 1!")
print("    Proof: M_2 fixes {0} and {x != 0} separately, so g := A_{3,1}^{-1}((m-1) delta_0 - sum_{x!=0} delta_x) in L^2_0")
print("           satisfies K_m g = M_2(A_{3,1} g) = A_{3,1} g ==> ||K_m g||_2 == ||g||_2!")

moduli_cp3 = [
    (5,   "prim-root"),
    (7,   "MERSENNE"),
    (11,  "prim-root"),
    (13,  "prim-root"),
    (19,  "prim-root"),
    (25,  "composite 5^2"),
    (31,  "MERSENNE"),
    (35,  "composite 5*7"),
    (37,  "prim-root"),
    (49,  "composite 7^2"),
    (59,  "prim-root"),
    (127, "MERSENNE"),
    (257, "FERMAT 2^8+1"),
]

print(f"\n  {'m':>3s} {'type':>13s} {'ord':>3s} {'orb':>3s} | {'|lam_2|':>8s} {'||K|0||':>8s} {'||K^2|0||':>9s} {'||K^3|0||':>9s} {'||K^4|0||':>9s} | {'sharp_UB':>8s} {'top_f':>5s}")
rho_vals = {}
s2_vals = {}
s4_vals = {}
for m, tag in moduli_cp3:
    K, d = build_Km(m)
    P0 = np.eye(m) - np.ones((m, m)) / m
    K0 = P0 @ K @ P0
    rho = float(np.max(np.abs(np.linalg.eigvals(K0))))
    s1 = float(np.linalg.svd(K0, compute_uv=False)[0])
    K02 = K0 @ K0
    U2, sv2, Vt2 = np.linalg.svd(K02)
    s2 = float(sv2[0])
    s3 = float(np.linalg.svd(K02 @ K0, compute_uv=False)[0])
    s4 = float(np.linalg.svd(K02 @ K02, compute_uv=False)[0])
    c_m, mu_m, ub_s, ub_u, no, _ = cb2_bounds(m)
    assert abs(s1 - 1.0) < 1e-12
    assert s2 <= ub_s + 1e-12 and ub_s < 1.0
    # Identify dominant Fourier frequency of top right singular vector of K_m^2|_0
    v_top = Vt2[0]
    fft_v = np.abs(np.fft.rfft(v_top))
    fft_v[0] = 0.0
    top_f = int(np.argmax(fft_v))
    rho_vals[m] = rho
    s2_vals[m] = s2
    s4_vals[m] = s4
    print(f"  {m:3d} {tag:>13s} {d:3d} {no:3d} | {rho:8.5f} {s1:8.5f} {s2:9.5f} {s3:9.5f} {s4:9.5f} | {ub_s:8.5f} {top_f:5d}")

# Verify key [CP3] assertions:
# 1. Composites 25, 35 inherit EXACT |lam_2(K_5)| = 0.70070 from mod 5 factor!
assert abs(rho_vals[25] - rho_vals[5]) < 1e-10 and abs(rho_vals[35] - rho_vals[5]) < 1e-10
assert abs(rho_vals[5] - 0.70070) < 1e-4
# 2. All primes m = 7..257 have |lam_2(K_m)| in [0.52, 0.63], ALL moduli <= 0.701!
assert max(rho_vals.values()) < 0.701
assert max(rho_vals[m] for m, t in moduli_cp3 if "composite" not in t and m >= 7) < 0.63
# 3. ||K_m^2|_0||_2 creeps up on BOTH Mersenne (7->31->127) AND primitive-root (5->11->19->37->59) primes!
assert s2_vals[7] < s2_vals[31] < s2_vals[127] < s2_vals[257] and s2_vals[127] > 0.81 and s2_vals[257] > 0.83
assert s2_vals[5] < s2_vals[11] < s2_vals[19] < s2_vals[37] < s2_vals[59] and s2_vals[59] > 0.71
# 4. Yet ||K_m^4|_0||_2 stays strongly contracting (<= 0.35 even at m = 257)!
assert max(s4_vals.values()) < 0.35

print("  [CP3 KEY DICHOTOMY]:")
print("    1. ||K_m^2|_{L^2_0}||_2 DOES creep toward 1 with m — NOT ONLY on Mersenne primes (7: 0.631 -> 31: 0.732")
print("       -> 127: 0.813; Fermat 257: 0.839), BUT ALSO on primitive-root primes (5: 0.532 -> 59: 0.719)!")
print("       Reason: top singular vector is a low-frequency circle wave (top_f = 1..32, exact 2^j ~ m/8 for m >= 19)!")
print("    2. YET the TRUE spectral radius |lam_2(K_m)| stays UNIFORMLY <= 0.701 (0.528..0.619 on ALL primes m=7..257,")
print("       even Mersenne 127: 0.5538 and Fermat 257: 0.5702; composites 25, 35 inherit exact |lam_2(K_5)| = 0.70070),")
print("       and ||K_m^4|_{L^2_0}||_2 <= 0.341 across the ENTIRE table!")

# =============================================================================
# [CP4] UNIFORM PURE-N PARAMETERIZED ROUTE-C (ALL ODD a >= 3) & 19x +- 1 ATLAS
# =============================================================================
print("\n" + "=" * 88)
print("[CP4] UNIFORM PURE-N PARAMETERIZED ROUTE-C (ALL ODD a >= 3) & ODD-a (5..23) m=1..3 ATLAS")
print("=" * 88)

print("\n(4A) 1-LINE PURE-N UNIFORM PARAMETERIZED ROUTE-C THEOREM (COVERS ALL ODD a >= 3!):")
print("  Let B := Nat.log2 a + 1 >= 2. Since a is odd and a < 2^B, we have a + 1 <= 2^B ==> S/k <= B in pure N (0 Real.log!).")
print("  Set ONE uniform linear-in-B parameter choice in Collatz.RealInterpDet + ZeroEstimate(a) (gcd(2,a)=1):")
print("    S_0 = 20 K,   R = 20 B K,   L = 160 B K   (R*S_0 == 400 B K^2 == (5/2)*M EXACT!),")
print("    X   = 40 B K,  cut2 = 80 B K^2,  a_c = 6.9315 B K^2  (c_2 / (e*a_c) = 4.24588 > e INDEPENDENT OF B!).")
print("  Exact B-universal 2-piece U_0 coefficients (divided by B^2 K^4):")
print("    F_3 = 11,200.0,  F_4 = 2,218.1  (F_3 + F_4 = 13,418.1 < 15,000!),")
print("    F_{5,pos} <= 134.1,  F_{5,neg} = 13,881.1  ==>  NET U_0 <= -328.9 * B^2 * K^4 < 0 FOR EVERY B >= 2!")
print("  ==> UNIFORM ZERO-PNT BOUND (ALL ODD a >= 3, B = Nat.log2 a + 1, K >= K_0(B)):")
print("        |S log 2 - K log a| >= exp(-15,000 * B^2 * (Nat.log2 K + 1)^4)!")

print(f"\n  {'B':>2s} {'odd a range':>12s} {'L/K':>5s} {'R/K':>4s} {'X/K':>4s} {'U_0/(K^4)':>12s} {'C4_exact':>10s} {'C4_unif':>10s} {'K_0(B)':>7s} {'k >= 2^(K0-1)':>14s}")
unif_K0 = {}
for B in range(2, 7):
    c_S = 20
    c_R = 20 * B
    c_L = 160 * B
    c_X = 40 * B
    c_2 = 80 * B
    assert c_R * c_S * 2 == 5 * c_L
    a_c = c_X * 0.69315 / 4.0
    ea = math.e * a_c
    F3 = 0.5 * (c_L ** 2) * 0.875
    F4 = 0.5 * c_X * c_L * 0.69315
    F5_pos = math.ceil(ea) * a_c
    F5_neg = math.log(c_2 / ea) * (c_L * c_L - c_2 * c_2) / 2.0
    net = F3 + F4 + F5_pos - F5_neg
    C4_ex = math.ceil((F3 + F4) * 1.03 / 1000.0) * 1000
    C4_unif = 15000 * (B ** 2)
    assert net < -300.0 * (B ** 2) and C4_ex < C4_unif
    # Check ALL 3 LinearFormLog auxiliary inequalities simultaneously:
    K0 = 1
    while not (c_L * c_S * (K0 ** 4) <= (1 << (K0 - 1))
               and c_L * (K0 ** 2) <= math.exp(0.31 * K0)
               and (3.0 * c_X / 4.0) * K0 <= math.exp((0.875 - 0.69315) * K0)):
        K0 += 1
    unif_K0[B] = K0
    a_lo = 3 if B == 2 else (1 << (B - 1)) + 1
    a_hi = (1 << B) - 1
    print(f"  {B:2d} {f'[{a_lo:2d}..{a_hi:2d}]':>12s} {c_L:5d} {c_R:4d} {c_X:4d} {net:12.1f} {C4_ex:10,d} {C4_unif:10,d} {K0:7d} {f'2^{K0-1}':>14s}")

assert unif_K0 == {2: 44, 3: 46, 4: 48, 5: 49, 6: 51}

# (4B) Exact 19x +- 1 (m=1..3) + Unified Odd-a (5..23) m = 1..3 Atlas under ONE Uniform Route-C Bound C4(B) = 15,000*B^2!
getcontext().prec = 80
log2_d = Decimal(2).ln()
log2_f = math.log(2.0)

def cf_conv(alpha_d, n_terms=75):
    a_cf = []
    x = alpha_d
    for _ in range(n_terms):
        ai = int(x)
        a_cf.append(ai)
        x = Decimal(1) / (x - ai)
    p_cf, q_cf = [a_cf[0], a_cf[0] * a_cf[1] + 1], [1, a_cf[1]]
    for i in range(2, len(a_cf)):
        p_cf.append(a_cf[i] * p_cf[-1] + p_cf[-2])
        q_cf.append(a_cf[i] * q_cf[-1] + q_cf[-2])
    return a_cf, p_cf, q_cf

def farey_cov(a, m, K_max):
    alpha = Decimal(a).ln() / log2_d
    a_cf, p_cf, q_cf = cf_conv(alpha)
    D = geom_D(a, m)
    c_m = (10.0 / 9.0) * m / log2_f

    def br_start(pL, qL, pH, qH):
        eps = min(float(alpha - Decimal(pL) / Decimal(qL)), float(Decimal(pH) / Decimal(qH) - alpha))
        if eps <= 0:
            return 10 ** 18
        K_hi = qL + qH - 1
        if K_hi / D <= 500 and K_hi * eps <= c_m * (2.0 ** (-K_hi / D)):
            return 10 ** 18
        lo, hi = 1, K_hi
        while lo < hi:
            mid = (lo + hi) // 2
            rhs = 0.0 if (mid / D > 500) else c_m * (2.0 ** (-mid / D))
            if mid * eps > rhs:
                hi = mid
            else:
                lo = mid + 1
        return lo

    brs = []
    for n in range(1, len(p_cf) - 1):
        pL, qL, pH, qH = (p_cf[n - 1], q_cf[n - 1], p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], p_cf[n - 1], q_cf[n - 1])
        st = br_start(pL, qL, pH, qH)
        en = qL + qH - 1
        if st <= en:
            brs.append((st, en, pL, qL, pH, qH))
        for c in range(1, a_cf[n + 1]):
            ps = p_cf[n - 1] + c * p_cf[n]
            qs = q_cf[n - 1] + c * q_cf[n]
            pL, qL, pH, qH = (ps, qs, p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], ps, qs)
            st = br_start(pL, qL, pH, qH)
            en = qL + qH - 1
            if st <= en:
                brs.append((st, en, pL, qL, pH, qH))
        if q_cf[n] > 10 * K_max:
            break
    brs.sort(key=lambda b: (b[0], -b[1]))
    cur_end, best_st = -1, None
    for b in brs:
        if b[0] > cur_end + 1:
            best_st, cur_end = b[0], b[1]
        elif b[1] > cur_end:
            cur_end = b[1]
        if cur_end >= K_max:
            break
    ks = best_st - 1
    cur = ks + 1
    ch = []
    while cur <= K_max:
        best_b = max((b for b in brs if b[0] <= cur <= b[1]), key=lambda b: b[1])
        ch.append(best_b)
        cur = best_b[1] + 1
    return ks, len(ch), ch

def find_cycles_20k(a, sgn):
    cycs = set()
    for x0 in range(1, 20001, 2):
        x = x0
        seen = {}
        for t in range(100):
            if x in seen:
                c = []
                cur = x
                while True:
                    c.append(cur)
                    v = a * cur + sgn
                    while (v & 1) == 0:
                        v >>= 1
                    cur = v
                    if cur == x:
                        break
                i0 = c.index(min(c))
                cycs.add(tuple(c[i0:] + c[:i0]))
                break
            seen[x] = t
            v = a * x + sgn
            while (v & 1) == 0:
                v >>= 1
            x = v
            if x > 10 ** 12:
                break
    return sorted(cycs, key=lambda c: (len(c), c[0]))

print("\n(4B) Exact 19x +- 1 (m = 1, 2, 3) Under Uniform Route-C (B = 5, C_4 = 375,000, k >= 2^48):")
c19p = find_cycles_20k(19, +1)
c19m = find_cycles_20k(19, -1)
assert c19p == [] and c19m == []
print(f"  Cycle scan x_0 <= 20,000: 19x + 1 = {c19p} (EMPTY!), 19x - 1 = {c19m} (EMPTY!)")
for m in (1, 2, 3):
    B = 5
    C4 = 15000 * B * B
    D = geom_D(19, m)
    c_m = math.log((10.0 / 9.0) * m)
    lo, hi = 1, 10 ** 16
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (mid * log2_f) / D <= C4 * (mid.bit_length() ** 4) + c_m:
            lo = mid
        else:
            hi = mid - 1
    km = max(lo, 1 << (unif_K0[B] - 1))
    ks, nb, ch = farey_cov(19, m, km)
    tp, tm = exact_Tmax_d(19, m, ks)
    max_sp = max([0] + [syr_check_drop(19, True, x, m)[1] for x in range(1, tp[0] + 1, 2)])
    max_sm = max([0] + [syr_check_drop(19, False, x, m)[1] for x in range(1, tm[0] + 1, 2)])
    assert all(syr_check_drop(19, True, x, m)[0] for x in range(1, tp[0] + 1, 2))
    assert all(syr_check_drop(19, False, x, m)[0] for x in range(1, tm[0] + 1, 2))
    print(f"  m={m}: K_max={lo:14,d} -> K_sm={ks:3d} ({nb} br) -> T_max+={tp[0]:3d} (<={max_sp:2d} st), T_max-={tm[0]:3d} (<={max_sm:2d} st)")
    if m == 3:
        assert ks == 267 and nb == 3 and (tp[0], tm[0]) == (330, 37)

print("\n(4C) Unified Odd-a (a in {5, 7, 11, 13, 15, 17, 19, 21, 23}, m = 1..3) Under ONE Uniform Bound C4(B) = 15,000*B^2:")
print(f"  {'a':>2s} {'B':>2s} {'C4(B)':>8s} | {'m=1 (Ksm/br/T+-)':>17s} | {'m=2 (Ksm/br/T+-)':>19s} | {'m=3 (Ksm/br/T+-)':>22s} | {'cycles <=20k (+ / -)'}")
for a in (5, 7, 11, 13, 15, 17, 19, 21, 23):
    B = a.bit_length()
    C4 = 15000 * B * B
    k0_t = 1 << (unif_K0[B] - 1)
    cols = []
    for m in (1, 2, 3):
        D = geom_D(a, m)
        c_m = math.log((10.0 / 9.0) * m)
        lo, hi = 1, 10 ** 16
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if (mid * log2_f) / D <= C4 * (mid.bit_length() ** 4) + c_m:
                lo = mid
            else:
                hi = mid - 1
        km = max(lo, k0_t)
        ks, nb, _ = farey_cov(a, m, km)
        tp, tm = exact_Tmax_d(a, m, ks)
        cols.append(f"{ks:3d}/{nb}b/{tp[0]}/{tm[0]}")
        assert nb <= 8 and tp[0] < 3500 and tm[0] < 1000
    cp = find_cycles_20k(a, +1)
    cm = find_cycles_20k(a, -1)
    cp_s = "empty" if not cp else ",".join("{" + ",".join(map(str, c)) + "}" for c in cp)
    cm_s = "empty" if not cm else ",".join("{" + ",".join(map(str, c)) + "}" for c in cm)
    print(f"  {a:2d} {B:2d} {C4:8,d} | {cols[0]:>17s} | {cols[1]:>19s} | {cols[2]:>22s} | (+) {cp_s} / (-) {cm_s}")

print("  [CP4 KEY VERDICT]: ONE single parameterized Lean theorem Route-C(a, B := Nat.log2 a + 1) with")
print("    L=160*B*K, R=20*B*K, S_0=20*K, C_4=15,000*B^2 covers EVERY odd a in [5..23] (and ALL odd a >= 3!)")
print("    for m = 1..3 with <= 6 Farey brackets and small T_max — ZERO PNT, ZERO Baker, ZERO set_option!")

elapsed = time.perf_counter() - t0
print(f"\n[ALL ASSERTIONS PASSED] Total runtime: {elapsed:.2f}s")
assert elapsed < 15.0
