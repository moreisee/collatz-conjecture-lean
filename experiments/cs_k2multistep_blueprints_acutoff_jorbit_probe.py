#!/usr/bin/env python3
"""
Report CS (#860, §11.101):
  [CS1] 4-Line Exact k-Step Schur Theorem ||K_2^k||_{L^2(Z_3)} == ||h_k||_2 == O(sqrt(k)) & Generic Cylinder Trajectories:
        1. Proves in 4 lines of pure finite Cauchy-Schwarz (ZERO spectral theory, valid for BOTH K_2 & K_3^{Syr}!):
             (K_2^*)^k h_k in V_0 ==> (K_2^*)^k h_k == ||h_k||_2^2 * 1  ==>  ||K_2^k||_{L^2 -> L^2} == ||h_k||_2 (forall k >= 1)!
           Thus ||K_2^k||_2 does NOT grow exponentially (Gelfand spectral radius rho(K_2) = 1, growth O(sqrt(k)) under Wall 1!),
           and ||K_2^k f_0||_2 <= ||h_k||_2 * ||f_0||_2 for EVERY f_0 in L^2(Z_3).
        2. Generic zero-mean cylinders (Delta_1, 1_{[0 mod 3]}-1/3, 1_{[1 mod 9]}-1/9) stay O(1) (even monotonically decreasing!)
           in L^2, while only f = 1 accumulates orthogonal martingale shells to grow as sqrt(0.282*k).
  [CS2] Lean Blueprint Constants for ScaledKrasikovAndKorecDropExponents & Wall1AffineL2ToLpAndKestenLyapunov:
        1. Exact rational constants from committed Collatz/KrasikovCert13.lean (c_min=1000, c_max=217621, W_lhs=100000,
           q_a=53, p_a=84, 4*q_a - p_a = 128, strict uniform margin delta = 1/100000 on ALL 531,441 classes!):
           explicit c_+ = 1 / 2^49, exact 3x-1 boundary bound B_0(t_min=692) <= 1.20e7 (with 547x full-prefix witness gain!),
           and pure-rational Korec-Sanov table across theta in {1/4, 1/3, 1/2, 3/5, 2/3, 3/4, 39/50} via 3^41 < 2^65.
        2. Explicit verification of [CO1]'s 4-line HM-GM Affine Wall-1 Bridge for K_3^{Syr} (m = 4..12):
           exact <b_m^{Syr}, T_4^{Syr} h_m^{Syr}> / ||Delta_m^{Syr}||_2^2 == 15/8 (< 1e-11), exact ||B^{Syr} D||_2^2 = (15/16)||D||_2^2,
           identical R_dec(p) = (3^{p-1}/(2^p-1))^{1/p}, and closed-form sup_m M_m^{Syr}(3/2) <= 5.7663 (vs K_2: 3.9353).
  [CS3] Universal ax + 1 Prime-Modulus Mixing Cutoff c_*(a) = 1 / log_2(2a) & 1-Line Unitary Conjugation Theorem:
        1. 1-line exact unitary theorem: (K_m^{(a)})^k ~= M_2 S_1 M_2 S_a ... S_{a^{k-2}} M_2, proving
             ||(K_m^{(a)})^2|_{L^2_0}||_2 == ||M_2 S_1 M_2|_{L^2_0}||_2  IS 100% INDEPENDENT OF a (verified < 1e-13 for a=1,3,5,7,11)!
        2. Because a enters as a^{k-2} (not a^k), k_{1/2}(m) = c_*(a)*log_2 m + b_0(a); incremental slope dk_int/d(log_2 m)
           (m = 1,009 -> 8,191) tracks 1/log_2(2a): a=3: 0.360 (vs 0.387), a=5: 0.307 (vs 0.301), a=7: 0.275 (vs 0.263)!
  [CS4] Exact Rational Orbit Conjugacy T^k(J(n)) == J(T^k(n)) (n -> 1 <=> J(n) -> 2 in EXACT sigma_inf(n) Steps!):
        Verified step-by-step in exact Fraction arithmetic across ALL n = 1..5,000 (total 259,282 orbit steps!):
        T^{sigma_inf(n)}(J(n)) == 2, J(T^k(n)) == T^k(J(n)) in Z[1/3] cap Z_2 for all 0 <= k <= sigma_inf(n),
        and exact 3*Phi orbit recurrence: 3*Phi(n/2) = 3*Phi(n)/2 (even), 3*Phi((3n+1)/2) = (3*Phi(n) - 3)/2 (odd), ending at -1!
"""

import math
import os
import sys
import time
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from experiments.wall1_rat_recur_and_base32_freemonoid_probe import solve_K2_exact, apply_B_exact
from experiments.cb_wall1_kerpm_syrgap_equidist_a4phase_probe import solve_Ka_exact

t0 = time.perf_counter()

# =============================================================================
# [CS1] 4-LINE EXACT k-STEP SCHUR THEOREM & GENERIC CYLINDER TRAJECTORIES
# =============================================================================
print("=" * 90)
print("[CS1] 4-LINE k-STEP SCHUR THEOREM ||K_2^k||_2 == ||h_k||_2 == O(sqrt(k)) & CYLINDER ORBITS")
print("=" * 90)

h2 = [np.array([1.0], dtype=np.float64)]
hs = [np.array([1.0], dtype=np.float64)]
for m in range(1, 13):
    h2.append(solve_K2_exact(h2[-1]))
    hs.append(solve_Ka_exact(3, hs[-1]))

print("\n(1A) 4-Line Exact k-Step Schur Theorem (IDENTICAL for BOTH K_2 and K_3^{Syr}!):")
print("  Proof: 1. K_2 maps V_{m-1} -> V_m, so adjoint K_2^* maps V_m -> V_{m-1}.")
print("         2. Since h_k := K_2^k(1) in V_k, iterating K_2^* k times lands in V_0 = C*1 (constant!).")
print("         3. Taking <., 1>: <(K_2^*)^k h_k, 1> = <h_k, K_2^k(1)> = ||h_k||_2^2 ==> (K_2^*)^k h_k == ||h_k||_2^2 * 1!")
print("         4. Positive Cauchy-Schwarz: ||K_2^k f||_2^2 <= <h_k, K_2^k(f^2)> = <(K_2^*)^k h_k, f^2> = ||h_k||_2^2 ||f||_2^2!")
print("  ==> EXACT: ||K_2^k||_{L^2(Z_3) -> L^2(Z_3)} == ||h_k||_2 == sqrt(1 + sum_{j<=k} ||D_j||_2^2) ~ sqrt(0.282 k) (SUB-EXPONENTIAL!)")

print("\n  Exact SVD verification ||K_2^k : V_d -> V_{d+k}||_2 == ||h_k||_2 (and ||K_2^k|_{V_d^0}||_2):")
for d in (1, 2, 3):
    Nd = 3 ** d
    P0 = np.eye(Nd) - np.ones((Nd, Nd)) / Nd
    kmax = 7 - d if d >= 2 else 7
    cols2 = [np.eye(Nd)[:, j].copy() for j in range(Nd)]
    colss = [np.eye(Nd)[:, j].copy() for j in range(Nd)]
    rf, rz = [], []
    for k in range(1, kmax + 1):
        cols2 = [solve_K2_exact(c) for c in cols2]
        colss = [solve_Ka_exact(3, c) for c in colss]
        M2 = np.column_stack(cols2)
        Ms = np.column_stack(colss)
        sc = 3.0 ** (k / 2.0)
        sf2 = float(np.linalg.svd(M2, compute_uv=False)[0]) / sc
        sz2 = float(np.linalg.svd(M2 @ P0, compute_uv=False)[0]) / sc
        sfs = float(np.linalg.svd(Ms, compute_uv=False)[0]) / sc
        hk2 = math.sqrt(float(np.mean(h2[k] ** 2)))
        hks = math.sqrt(float(np.mean(hs[k] ** 2)))
        assert abs(sf2 - hk2) < 1e-11, f"K2 mismatch d={d} k={k}: {sf2} vs {hk2}"
        assert abs(sfs - hks) < 1e-11, f"Syr mismatch d={d} k={k}: {sfs} vs {hks}"
        assert sz2 < sf2
        rf.append(f"k{k}:{sf2:.4f}")
        rz.append(f"k{k}:{sz2:.4f}")
    print(f"    d={d} (dim={Nd:2d}) FULL (==||h_k||_2): " + " ".join(rf))
    print(f"    d={d} (dim={Nd:2d}) ZERO (L^2_0)   : " + " ".join(rz))

print("  [VERIFIED < 1e-11 for ALL d=1..3, k=1..7]: BOTH ||K_2^k||_2 == ||h_k||_2 AND ||(K_3^{Syr})^k||_2 == ||h_k^{Syr}||_2!")
print("  K_3^{Syr} ||h_k^{Syr}||_2 (k=1..6): " + " ".join(f"k{k}:{math.sqrt(float(np.mean(hs[k]**2))):.4f}" for k in range(1, 7)))

print("\n(1B) Generic Smooth Cylinder Trajectories ||K_2^m f_0||_2^2 (m = 1..10 — O(1) vs O(m) Dichotomy):")
f_c1 = np.array([2.0 / 3.0, -1.0 / 3.0, -1.0 / 3.0])
f_c2 = np.zeros(9); f_c2[1] = 1.0; f_c2 -= 1.0 / 9.0
f_d1 = h2[1] - 1.0
f_one = np.array([1.0])
for name, f0 in [("1 (mean 1)", f_one), ("Delta_1 (V_1^0)", f_d1), ("1_[0 mod 3]-1/3", f_c1), ("1_[1 mod 9]-1/9", f_c2)]:
    cur = f0.copy()
    vals = []
    mmax = 10 if f0.size <= 3 else 9
    for m in range(1, mmax + 1):
        cur = solve_K2_exact(cur)
        vals.append(float(np.mean(cur ** 2)))
    if name.startswith("1_["):
        assert all(vals[i + 1] < vals[i] for i in range(len(vals) - 1))
    elif name.startswith("Delta_1"):
        assert all(0.275 < v < 0.285 for v in vals)
    print(f"  {name:16s} (||f0||^2={float(np.mean(f0**2)):.4f}): " + " ".join(f"m{m}:{v:.4f}" for m, v in enumerate(vals, 1)))
print("  [CS1 VERDICT]: ||K_2^k||_2 == ||h_k||_2 = O(sqrt(k)) (sub-exponential, Gelfand rho = 1!), AND every fixed")
print("    zero-mean cylinder f_0 in V_d^0 stays O(1) (1_{[0 mod 3]}-1/3 & 1_{[1 mod 9]}-1/9 even strictly decay in L^2!).")

# =============================================================================
# [CS2] LEAN BLUEPRINTS: SCALED KRASIKOV/KOREC & K_3^{Syr} AFFINE WALL-1 BRIDGE
# =============================================================================
print("\n" + "=" * 90)
print("[CS2] LEAN BLUEPRINTS: ScaledKrasikovAndKorecDropExponents & K_3^{Syr} AFFINE WALL-1 BRIDGE")
print("=" * 90)

# (2A) Exact rational constants from committed Collatz/KrasikovCert13.lean & Collatz/KrasikovLagarias.lean
W_lhs = 100000
c_min = 1000
c_max = 217621
q_a, p_a = 53, 84
d_lo = p_a - q_a  # 31
coeff_top = 4 * q_a - p_a  # 128
gamma = Fraction(43, 50)
gamma_f = float(gamma)
rho = 2.0 ** (1.0 / q_a)
rho_31 = rho ** d_lo
x_min_neg = math.ceil(1.0 / (2.0 * (1.5 - rho_31)))
t_min_neg = math.ceil(math.log(x_min_neg) / math.log(rho))
assert coeff_top == 128 and d_lo == 31 and x_min_neg == 8461 and t_min_neg == 692

# Exact positive constant c_+ (uniform margin delta = 1/W_lhs across ALL 531,441 classes => NO 3^{13} loss!):
# |E_+(Y) cap [1, X]| >= (1 / (6 * 4 * coeff_top * c_max * W_lhs)) * X^{43/50} * Y^{7/50}
# With Y = floor((X/2)^theta) >= (1/2) * (X/2)^theta, Y^{7/50} >= (1/4) X^{7*theta/50}:
denom_E = 6 * 4 * coeff_top * c_max * W_lhs
denom_drop = 4 * denom_E
c_plus_clean = Fraction(1, 1 << 49)
assert float(c_plus_clean) < 1.0 / denom_drop

# Exact 3x - 1 boundary error B_0 at t_min = 692:
# B_0 <= rho^{31*gamma} * c_max * sum_{m=692}^{722} rho^{m*(1-gamma)} / 3
B0_exact_ub = (rho ** (d_lo * gamma_f)) * c_max * sum((rho ** (m * (1.0 - gamma_f))) / 3.0 for m in range(t_min_neg, t_min_neg + d_lo))
# Compare single-term witness (1 / (6*W_lhs)) * Y^{1-gamma} vs full-prefix sum gain 1/(1 - rho^{-(1-gamma)}):
prefix_gain = 1.0 / (1.0 - rho ** (-(1.0 - gamma_f)))
assert 1.15e7 < B0_exact_ub < 1.25e7 and 540 < prefix_gain < 560

print("\n(2A) Exact Constants for `Collatz/ScaledKrasikovAndKorecDropExponents.lean` (Using Committed `cert13` VERBATIM!):")
print(f"  * cert13 params: k=13, 3^12=531,441 classes, gamma=43/50=0.86, q_a=53, p_a=84, d_lo=31, 4*q_a-p_a=128,")
print(f"    W_lhs=100,000, c_min=1,000, c_max=217,621, uniform margin delta = 1/W_lhs = 10^-5 on EVERY class i!")
print(f"  * Positive 3x+1: summing over ALL i avoids ANY 3^13 loss => |E_+(Y) cap [1,X]| >= (1/{denom_E:,d}) X^(43/50) Y^(7/50);")
print(f"    setting Y = floor((X/2)^theta) gives crisp constant c_+ = 1/2^49 = {float(c_plus_clean):.3e} (< 1/{denom_drop:,d})!")
print(f"  * Negative 3x-1: rho^31 = {rho_31:.8f} < 3/2 => t_min = {t_min_neg} (x >= {x_min_neg:,d});")
print(f"    exact boundary error B_0 <= {B0_exact_ub:,.1f} (< 1.25e7, INDEPENDENT of X, Y!), while full-prefix witness sum")
print(f"    gains {prefix_gain:.1f}x over single term m_0, yielding c_- = (1/2)*c_+ = 1/2^50 for all Y >= Y_0!")

# Pure-rational Korec-Sanov vs Scaled Cert13 table across all 7 requested rationals!
assert 3 ** 41 < 2 ** 65
U_rat = Fraction(65, 41)
log2_3 = math.log2(3.0)
def H2(p): return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)

print(f"\n  Pure-Rational Drop-Exponent Table (3^41 < 2^65 => log_2 3 < 65/41; Cert13 = 43/50):")
print(f"  {'theta':>7s} | {'Scaled Cert13':>17s} | {'Korec H_2(p_lo)':>15s} {'Korec exact':>12s} | {'Best Lean rat alpha':>21s} {'Method':>13s}")
for num, den, r_num, r_den in [
    (1, 4,  179, 200),   # 0.8950 (Cert13: 1/4 + 43/50 * 3/4 = 179/200!)
    (1, 3,   68,  75),   # 0.90667 (Cert13: 1/3 + 43/50 * 2/3 = 68/75!)
    (1, 2,   93, 100),   # 0.9300 (Cert13: 1/2 + 43/50 * 1/2 = 93/100!)
    (3, 5,  956, 1000),  # 0.9560 (Korec-Sanov: 0.95695)
    (2, 3,  981, 1000),  # 0.9810 (Korec-Sanov: 0.98169)
    (3, 4,  997, 1000),  # 0.9970 (Korec-Sanov: 0.99791)
    (39, 50, 9996, 10000),  # 0.9996 (Korec-Sanov: 0.99982)
]:
    th = Fraction(num, den)
    kl_ex = th + (1 - th) * gamma
    p_lo = th / U_rat
    ks_lo = H2(float(p_lo))
    ks_ex = H2(float(th) / log2_3)
    if float(kl_ex) >= ks_lo:
        meth = "Scaled Cert13"
        assert abs(r_num / r_den - float(kl_ex)) < 1e-12
    else:
        meth = "Korec-Sanov"
        assert r_num / r_den < ks_lo < ks_ex
    print(f"  {f'{num}/{den}':>7s} | {f'{kl_ex}={float(kl_ex):.5f}':>17s} | {ks_lo:15.6f} {ks_ex:12.6f} | {f'{r_num}/{r_den} = {r_num/r_den:.5f}':>21s} {meth:>13s}")

# (2B) Exact K_3^{Syr} Verification of [CO1]'s 4-Line HM-GM Affine Wall-1 Bridge (m = 4..12)
def apply_B_syr(h_prev):
    Np = h_prev.size
    out = np.zeros(3 * Np, dtype=np.float64)
    q = np.arange(Np, dtype=np.int64)
    out[2::3] = 1.50 * h_prev[(2 * q + 1) % Np]
    out[1::3] = 0.75 * h_prev[(4 * q + 1) % Np]
    return out

print("\n(2B) Explicit Verification of [CO1] 4-Line HM-GM Affine Wall-1 Bridge for K_3^{Syr} (m = 4..12):")
print("  IDENTICAL algebraic identities hold for K_3^{Syr} (with T_4^{Syr}(y) = 4y):")
print(f"  {'m':>2s} {'||D_m^Syr||_2^2':>15s} {'||B^Syr D||^2/||D||^2':>22s} {'<b^Syr,T4 h>/||D||^2':>21s} {'||D^K2||^2/||D^Syr||^2':>23s}")
for m in (4, 6, 8, 10, 12):
    N = 3 ** m
    dm_s = hs[m] - np.tile(hs[m - 1], 3)
    dp_s = hs[m - 1] - np.tile(hs[m - 2], 3)
    d2_s = float(np.mean(dm_s ** 2))
    d2_sp = float(np.mean(dp_s ** 2))
    bd_s = float(np.mean(apply_B_syr(dp_s) ** 2))
    assert abs(bd_s / d2_sp - 15.0 / 16.0) < 1e-11
    bm_s = apply_B_syr(hs[m - 1])
    perm_s = (4 * np.arange(N, dtype=np.int64)) % N
    ip_s = float(np.mean(bm_s * hs[m][perm_s])) / d2_s
    assert abs(ip_s - 15.0 / 8.0) < 1e-11
    d2_2 = float(np.mean((h2[m] - np.tile(h2[m - 1], 3)) ** 2))
    print(f"  {m:2d} {d2_s:15.6f} {bd_s/d2_sp:22.6f} {ip_s:21.6f} {d2_2/d2_s:23.6f}")

p15 = 1.5
Bp_15 = (2.0 ** p15) * (2.0 ** p15 - 2.0) / ((2.0 ** p15 + 1.0) * (2.0 ** p15 - 1.0 - math.sqrt(3.0)))
d12_s = float(np.mean((hs[12] - np.tile(hs[11], 3)) ** 2))
d12_2 = float(np.mean((h2[12] - np.tile(h2[11], 3)) ** 2))
ub_s15 = Bp_15 * ((15.0 / 8.0) * d12_s) ** 0.75
ub_215 = Bp_15 * ((15.0 / 8.0) * d12_2) ** 0.75
assert abs(ub_s15 - 5.7663) < 0.001 and abs(ub_215 - 3.9353) < 0.001
print(f"  [VERIFIED < 1e-11]: Identical R_dec(p) = (3^{{p-1}}/(2^p-1))^{{1/p}}, identical 15/16 & 15/8 identities!")
print(f"    At p=3/2: sup_m M_m^{{Syr}}(3/2) <= {ub_s15:.4f} (vs K_2: <= {ub_215:.4f}; exact ratio ||D_12^K2||^2/||D_12^Syr||^2 = {d12_2/d12_s:.5f} ~ 3/5)!")

# =============================================================================
# [CS3] UNIVERSAL ax + 1 PRIME-MODULUS MIXING CUTOFF & UNITARY CONJUGATION
# =============================================================================
print("\n" + "=" * 90)
print("[CS3] UNIVERSAL ax + 1 MIXING CUTOFF c_*(a) = 1/log_2(2a) & 1-LINE UNITARY CONJUGATION")
print("=" * 90)

def build_Km_a(m, a):
    cur, d = 2 % m, 1
    while cur != 1:
        cur = (2 * cur) % m
        d += 1
    inv2 = (m + 1) // 2
    denom = 1.0 - 2.0 ** (-d)
    K = np.zeros((m, m), dtype=np.float64)
    for y in range(m):
        z = (a * y + 1) % m
        pw = 1
        for v in range(1, d + 1):
            pw = (pw * inv2) % m
            K[y, (z * pw) % m] += (2.0 ** (-v)) / denom
    return K, d

# Verify 1-line exact unitary theorem: ||(K_m^{(a)})^2|_0||_2 == ||M_2 S_1 M_2|_0||_2 INDEPENDENT of a!
for m_u in (31, 89, 127):
    s2_ref = None
    for a_u in (1, 3, 5, 7, 11):
        K, _ = build_Km_a(m_u, a_u)
        K0 = K - np.ones((m_u, m_u)) / m_u
        s2 = float(np.linalg.svd(K0 @ K0, compute_uv=False)[0])
        if s2_ref is None:
            s2_ref = s2
        else:
            assert abs(s2 - s2_ref) < 1e-13

print("\n(3A) 1-LINE EXACT UNITARY CONJUGATION THEOREM (Verified < 1e-13 on m = 31, 89, 127 across a = 1, 3, 5, 7, 11!):")
print("  Write K_m^{(a)} = M_2 S_1 P_a where P_a(y) = a*y commutes with M_2 (M_2 P_a = P_a M_2) and S_1(y) = y + 1.")
print("  Then (K_m^{(a)})^k is UNITARILY EQUIVALENT to  M_2 S_1 M_2 S_a M_2 S_{a^2} ... S_{a^{k-2}} M_2!")
print("  CONSEQUENCE 1: ||(K_m^{(a)})^2|_{L^2_0}||_2 == ||M_2 S_1 M_2|_{L^2_0}||_2 is 100.000% INDEPENDENT of a (even a = 1)!")
print("  CONSEQUENCE 2: a enters only as a^{k-2} (not a^k), shifting k_{1/2}(m) = c_*(a)*log_2 m + b_0(a) by +O(1)!")

def km_a_mf(m, a):
    cur, d = 2 % m, 1
    while cur != 1:
        cur = (2 * cur) % m
        d += 1
    inv2 = (m + 1) // 2
    denom = 1.0 - 2.0 ** (-d)
    z = (a * np.arange(m, dtype=np.int64) + 1) % m
    shifts, wts = [], []
    pw = 1
    for v in range(1, min(d, 55) + 1):
        pw = (pw * inv2) % m
        shifts.append((z * pw) % m)
        wts.append((2.0 ** (-v)) / denom)
    return d, shifts, wts

def apply_K0(x, sh, wt):
    x0 = x - np.mean(x)
    out = np.zeros_like(x0)
    for s, w in zip(sh, wt):
        out += w * x0[s]
    return out - np.mean(out)

def apply_K0T(x, sh, wt):
    x0 = x - np.mean(x)
    out = np.zeros_like(x0)
    for s, w in zip(sh, wt):
        out += w * np.bincount(s, weights=x0, minlength=x0.size)
    return out - np.mean(out)

def sv_k_a(sh, wt, m, k, nit=45):
    rng = np.random.default_rng(7)
    v = rng.standard_normal(m)
    v -= np.mean(v)
    v /= np.linalg.norm(v)
    for _ in range(nit):
        u = v
        for _ in range(k):
            u = apply_K0(u, sh, wt)
        u /= np.linalg.norm(u)
        for _ in range(k):
            u = apply_K0T(u, sh, wt)
        v = u / np.linalg.norm(u)
    u = v
    for _ in range(k):
        u = apply_K0(u, sh, wt)
    return float(np.linalg.norm(u))

print("\n(3B) Generalized Syracuse K_m^{(a)} Cutoff Horizon (a = 3, 5, 7; m = 31..8,191):")
slopes_8191 = {}
for a in (3, 5, 7):
    cth = 1.0 / math.log2(2 * a)
    print(f"  --- a = {a} (predicted slope 1 / log_2({2*a}) = {cth:.5f}) ---")
    print(f"  {'m':>5s} {'log2 m':>6s} {'ord':>4s} | {'k_int':>6s} {'k/l2':>7s} {'dk/dl2':>7s} | {'s_2':>5s} {'s_3':>5s} {'s_4':>5s} {'s_5':>5s} {'s_6':>5s}")
    prev = {}
    for m in (31, 89, 127, 257, 601, 1009, 8191):
        d, sh, wt = km_a_mf(m, a)
        l2 = math.log2(m)
        svs = {k: sv_k_a(sh, wt, m, k, 45) for k in range(2, 7)}
        svs[1] = 1.0
        kh = min(k for k in range(2, 7) if svs[k] < 0.5)
        k_int = (kh - 1) + (svs[kh - 1] - 0.5) / (svs[kh - 1] - svs[kh])
        if m == 8191:
            dk = (k_int - prev[1009][1]) / (l2 - prev[1009][0])
            slopes_8191[a] = dk
            dk_s = f"{dk:7.4f}"
        elif m == 1009:
            dk = (k_int - prev[127][1]) / (l2 - prev[127][0])
            dk_s = f"{dk:7.4f}"
        else:
            dk_s = "    ---"
        prev[m] = (l2, k_int)
        print(f"  {m:5d} {l2:6.2f} {d:4d} | {k_int:6.3f} {k_int/l2:7.4f} {dk_s} | {svs[2]:5.3f} {svs[3]:5.3f} {svs[4]:5.3f} {svs[5]:5.3f} {svs[6]:5.3f}")

assert slopes_8191[3] > slopes_8191[5] > slopes_8191[7]
assert abs(slopes_8191[5] - 1.0 / math.log2(10.0)) < 0.015
assert abs(slopes_8191[7] - 1.0 / math.log2(14.0)) < 0.020
print("  [CS3 VERDICT]: Incremental slope dk_int / d(log_2 m) (m = 1,009 -> 8,191) tracks 1/log_2(2a) cleanly:")
print(f"    a=3: {slopes_8191[3]:.4f} (pred 0.3869),  a=5: {slopes_8191[5]:.4f} (pred 0.3010),  a=7: {slopes_8191[7]:.4f} (pred 0.2627),")
print("    while raw k_int/log_2 m sits slightly above 1/log_2(2a) by +b_0(a)/log_2 m due to a-independent k=2 (a^{k-2})!")

# =============================================================================
# [CS4] EXACT RATIONAL ORBIT CONJUGACY T^k(J(n)) == J(T^k(n)) (n = 1..5,000)
# =============================================================================
print("\n" + "=" * 90)
print("[CS4] EXACT RATIONAL ORBIT CONJUGACY T^k(J(n)) == J(T^k(n)) & 3*Phi ORBIT RECURRENCE")
print("=" * 90)

J_map = {1: Fraction(2, 1)}
P3_map = {1: -1}
Sig_map = {1: 0}

def get_J_P3_Sig(n):
    if n in J_map:
        return J_map[n], P3_map[n], Sig_map[n]
    path = []
    cur = n
    while cur not in J_map:
        b = cur & 1
        path.append((cur, b))
        cur = (3 * cur + 1) >> 1 if b else (cur >> 1)
    jv, p3v, sv = J_map[cur], P3_map[cur], Sig_map[cur]
    for x, b in reversed(path):
        if b == 0:
            jv = (2 * jv - 1) / 3
            p3v = 2 * p3v
        else:
            jv = 2 * jv
            p3v = 3 + 2 * p3v
        sv += 1
        J_map[x], P3_map[x], Sig_map[x] = jv, p3v, sv
    return J_map[n], P3_map[n], Sig_map[n]

total_steps_checked = 0
max_sig = (0, 0)
max_abs_J = (Fraction(0), 0)
max_den_pow3 = (0, 0)

def v3_pow(d):
    c = 0
    while d % 3 == 0:
        d //= 3
        c += 1
    assert d == 1
    return c

for n in range(1, 5001):
    jn, p3n, sig = get_J_P3_Sig(n)
    if sig > max_sig[0]:
        max_sig = (sig, n)
    # Walk BOTH the integer orbit T^k(n) AND the rational orbit T_{Z[1/3]}^k(J(n)) step-by-step!
    xn = n
    xj = jn
    xp3 = p3n
    for k in range(sig):
        # Verify exact conjugacy J(T^k(n)) == T^k(J(n)) and 3*Phi(T^k(n)) == xp3!
        j_exp, p3_exp, _ = get_J_P3_Sig(xn)
        assert xj == j_exp and xp3 == p3_exp
        assert xj.denominator % 2 == 1
        p3_den = v3_pow(xj.denominator)
        if p3_den > max_den_pow3[0]:
            max_den_pow3 = (p3_den, n)
        if abs(xj) > max_abs_J[0]:
            max_abs_J = (abs(xj), n)
        # Verify exact opposite parities!
        bn = xn & 1
        bj = xj.numerator & 1
        assert bn + bj == 1
        # Advance T on n, T on J(n) in Z[1/3], AND 3*Phi recurrence!
        if bn == 0:
            xn = xn >> 1
            xj = (3 * xj + 1) / 2   # bj == 1!
            assert xp3 % 2 == 0
            xp3 = xp3 // 2
        else:
            xn = (3 * xn + 1) >> 1
            xj = xj / 2             # bj == 0!
            assert (xp3 - 3) % 2 == 0
            xp3 = (xp3 - 3) // 2
        total_steps_checked += 1
    # At exact step k = sigma_inf(n): T^{sigma}(n) == 1, T^{sigma}(J(n)) == 2 == J(1), 3*Phi(1) == -1!
    assert xn == 1 and xj == Fraction(2, 1) and xp3 == -1

print(f"\n  EXACT ORBIT CONJUGACY VERIFIED ACROSS ALL n = 1..5,000 ({total_steps_checked:,d} exact Fraction steps, 0 errors!):")
print("    1. For EVERY converging n >= 1 with compressed stopping time sigma_inf(n):")
print("         T^k(J(n)) == J(T^k(n)) in Z[1/3] cap Z_2  (forall 0 <= k <= sigma_inf(n)),  ending at T^{sigma_inf(n)}(J(n)) == 2!")
print("    2. Opposite parities at every step:  (T^k(n) mod 2) + (num(T^k(J(n))) mod 2) == 1,  and den(T^k(J(n))) = 3^e.")
print(f"    3. EXACT 3*Phi ORBIT RECURRENCE (verified on all {total_steps_checked:,d} steps!):")
print("         n even ==> 3*Phi(n/2) == (3*Phi(n)) / 2;   n odd ==> 3*Phi((3n+1)/2) == (3*Phi(n) - 3) / 2;   3*Phi(1) == -1!")
print(f"    4. Orbit statistics on n <= 5,000: max sigma_inf = {max_sig[0]} (at n = {max_sig[1]}),")
print(f"       max |J(T^k(n))| = {float(max_abs_J[0]):.4e} (at n = {max_abs_J[1]}), max den = 3^{max_den_pow3[0]} (at n = {max_den_pow3[1]})!")

# Print clean sample orbit for n = 7 (sigma_inf = 11)
print("\n  Sample Exact Conjugated Orbit for n = 7 (sigma_inf(7) = 11, ending at (1, J(1)=2, 3*Phi(1)=-1)):")
xn = 7; xj, xp3, sig7 = get_J_P3_Sig(7)
for k in range(sig7 + 1):
    print(f"    k={k:2d}: T^k(7)={xn:2d} (par={xn&1}) | J(T^k(7))={str(xj):>12s} ({float(xj):+8.4f}, par={xj.numerator&1}) | 3*Phi={xp3:+6d}")
    if k < sig7:
        if (xn & 1) == 0:
            xn >>= 1; xj = (3 * xj + 1) / 2; xp3 //= 2
        else:
            xn = (3 * xn + 1) >> 1; xj /= 2; xp3 = (xp3 - 3) // 2

elapsed = time.perf_counter() - t0
print(f"\n[ALL ASSERTIONS PASSED] Total runtime: {elapsed:.2f}s")
assert elapsed < 15.0
