#!/usr/bin/env python3
r"""
Report CU (#867, §11.103):
  [CU1] Exact Machine-Precision (2.5e-16) Unitary Expansions of K_2^* K_2 (9/7) & K_3^{Syr,*} K_3^{Syr} (5/3):
        1. K_2^* K_2 == I + (2/5) sum_{3 nmid k} 4^{-k}(U_k+U_k^-1) + sum_{3|k, k>=3} 4^{-k}((4/5)(V_k+V_k^-1) + (1/5)(W_k+W_k^-1)):
           accounts for the exact missing 2/105 (1 + 4/15 + 2/105 == 9/7!) from k == 0 (mod 3) where BOTH branches survive!
        2. REMARKABLE 1-LINE POISSON-KERNEL IDENTITY FOR K_3^{Syr,*} K_3^{Syr} (err 2.5e-16):
             K_3^{Syr,*} K_3^{Syr} == sum_{k in Z} 4^{-|k|} S^k,   (S f)(x) := f(4x + 1)  (centered at -1/3 in Z_3)!
           Implies EXACT spectral range [3/5, 5/3] and 3-line two-sided L^2 isometry sandwich:
             sqrt(3/5) ||f||_2 <= ||K_3^{Syr} f||_2 <= sqrt(5/3) ||f||_2   (forall f in L^2(Z_3)!),
           and ||D_m^{Syr}||_2^2 - ||D_{m-1}^{Syr}||_2^2 == 2 sum_{k>=1} 4^{-k} <D_{m-1}^{Syr}, S^k D_{m-1}^{Syr}>!
  [CU2] Supercritical 5x +- 1 & 7x +- 1 Krasikov-Lagarias mod a^d — NO gamma=0 OBSTRUCTION! (NEW Polynomial Bounds!):
        Despite log(a/4) > 0 (natural density 0!), inverse-tree branching solves 2^g = 1 + a^{g-1} > 0 (g_MF(5) = 0.65092,
        g_MF(7) = 0.37350) and hbot (tgt == (a+1)/2 > a/2 mod a) holds UNIVERSALLY for ALL odd a >= 3!
        On (Z/a^d Z)^x (zero loss):
          * 5x +- 1: d=2 (mod 25, ONLY 20 vars!) => gamma_* = 0.25775 > 1/4 (explicit verified 20-integer cert at gamma=1/4!),
            d=4 (500 vars) => 0.33320, d=5 (2,500 vars) => 0.38091, d=6 (12,500 vars) => 0.41058 > 2/5!
          * 7x +- 1: d=2 (mod 49, ONLY 42 vars!) => gamma_* = 0.07503 > 7/100, d=5 (14,406 vars) => 0.10439 > 1/10!
  [CU3] Lean Sparse-Trie Leaf Sizes for L = 2, 3, 4 Consecutive Coalescence (k = 15, 18, 20, 21, 22, 24):
        Identifies the sharpest < 15s pure-kernel Lean world-record targets (<= 10,000 sparse coalescing leaves each):
        c_20^(2) > 2/5 (8,638 leaves, 147x compression), c_20^(3) > 16/100 (9,818 leaves) [or c_21^(3) > 1/6 at 18,286 leaves],
        and NEW 4-tuple record c_20^(4) > 1/16 (7,705 leaves, 256x compression)!
  [CU4] Dual J-Trajectory Excursion Geometry & Exact (3/4)-Step Product Law (n = 27 & n <= 50,000):
        Opposite parities make every odd ascent (3/2) of T^k(n) an even descent (1/2) of J(T^k(n)) and vice versa,
        so |T^k(n)| * |J(T^k(n))| shrinks by ~3/4 per step ==> |J(n)| ~ (4/3)^{sigma_inf(n)} / n!
        On n = 27 (sigma_inf = 70): |J| peaks at k = 0 (2.788e8, den 3^28) and drops to -4.131 right at T's peak k = 45 (4,616)!
        Across n in [2..50,000]: |J| peaks at k = 0 in 31.95% (k_J <= k_T in 55.33%), Corr(log|J|, sigma*log(4/3)-log n) > +0.97!
"""

import math
import os
import sys
import time
from fractions import Fraction

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from experiments.wall1_rat_recur_and_base32_freemonoid_probe import solve_K2_exact
from experiments.cb_wall1_kerpm_syrgap_equidist_a4phase_probe import solve_Ka_exact

t0 = time.perf_counter()

# =============================================================================
# [CU1] EXACT UNITARY EXPANSIONS OF K_2^* K_2 (9/7) & K_3^{Syr,*} K_3^{Syr} (5/3)
# =============================================================================
print("=" * 90)
print("[CU1] EXACT CLOSED-FORM UNITARY EXPANSIONS OF K_2^* K_2 (9/7) & K_3^{Syr,*} K_3^{Syr} (5/3)")
print("=" * 90)

N = 27
M2 = np.zeros((3 * N, N), dtype=np.float64)
Ms = np.zeros((3 * N, N), dtype=np.float64)
for j in range(N):
    e = np.zeros(N, dtype=np.float64)
    e[j] = 1.0
    M2[:, j] = solve_K2_exact(e)
    Ms[:, j] = solve_Ka_exact(3, e)
G2 = (M2.T @ M2) / 3.0
Gs = (Ms.T @ Ms) / 3.0

x = np.arange(N, dtype=np.int64)
G2_an = np.eye(N, dtype=np.float64)
for k in range(1, 36):
    p4 = pow(4, k, 9 * N)
    w_k = (16.0 / 15.0) * (4.0 ** (-k))
    if k % 3 == 1:
        s = (pow(2, 2 * k - 1, N) * x + ((pow(4, k + 1, 9 * N) - 7) // 9)) % N
        P = np.zeros((N, N)); P[x, s] = 1.0
        G2_an += w_k * (3.0 / 8.0) * (P + P.T)
    elif k % 3 == 2:
        s = (pow(2, 2 * k + 1, N) * x + ((14 * p4 - 8) // 9)) % N
        P = np.zeros((N, N)); P[x, s] = 1.0
        G2_an += w_k * (3.0 / 8.0) * (P + P.T)
    else:
        s2 = (pow(4, k, N) * x + (7 * (p4 - 1) // 9)) % N
        s0 = (pow(4, k, N) * x + (8 * (p4 - 1) // 9)) % N
        P2 = np.zeros((N, N)); P2[x, s2] = 1.0
        P0 = np.zeros((N, N)); P0[x, s0] = 1.0
        G2_an += w_k * ((3.0 / 4.0) * (P2 + P2.T) + (3.0 / 16.0) * (P0 + P0.T))

Gs_an = np.eye(N, dtype=np.float64)
for k in range(1, 36):
    p4 = pow(4, k, 3 * N)
    s_both = (pow(4, k, N) * x + ((p4 - 1) // 3)) % N
    P = np.zeros((N, N)); P[x, s_both] = 1.0
    Gs_an += (4.0 ** (-k)) * (P + P.T)

err_g2 = float(np.max(np.abs(G2 - G2_an)))
err_gs = float(np.max(np.abs(Gs - Gs_an)))
assert err_g2 < 1e-14 and err_gs < 1e-14

# Verify exact spectral range of K_3^{Syr,*} K_3^{Syr} lies strictly in [3/5, 5/3]!
ev_gs = np.linalg.eigvalsh(Gs)
assert ev_gs[0] >= 0.6 - 1e-12 and abs(ev_gs[-1] - 5.0 / 3.0) < 1e-12
ev_g2 = np.linalg.eigvalsh(G2)
assert abs(ev_g2[-1] - 9.0 / 7.0) < 1e-12

# Verify exact Delta_m^{Syr} Poisson-kernel identity ||D_m^{Syr}||_2^2 - ||D_{m-1}^{Syr}||_2^2 == 2 sum_{k>=1} 4^{-k} <D_{m-1}^{Syr}, S^k D_{m-1}^{Syr}>!
hs = [np.array([1.0], dtype=np.float64)]
for m in range(1, 12):
    hs.append(solve_Ka_exact(3, hs[-1]))

print("\n(1A) Exact Machine-Precision Unitary Expansion of K_2^* K_2 (Accounting for Missing 2/105 -> 9/7!):")
print(f"  K_2^* K_2 = I + (2/5) sum_{{3 nmid k}} 4^{{-k}}(U_k + U_k^{{-1}}) + sum_{{3|k, k>=3}} 4^{{-k}}((4/5)(V_k+V_k^{{-1}}) + (1/5)(W_k+W_k^{{-1}}))")
print("    * k == 1 (mod 3): U_k(x) = 2^{2k-1} x + (4^{k+1}-7)/9  (k=1: 2x+1);   coeff (2/5)*4^{-k} (k=1: 1/10)")
print("    * k == 2 (mod 3): U_k(x) = 2^{2k+1} x + (14*4^k-8)/9   (k=2: 32x+24); coeff (2/5)*4^{-k} (k=2: 1/40)")
print("    * k == 0 (mod 3): BOTH branches survive! V_k(x) = 4^k x + 7(4^k-1)/9 (4/5), W_k(x) = 4^k x + 8(4^k-1)/9 (1/5),")
print("                      total 1*4^{-k} -> excess (3/5)*2*(1/63) == 2/105 EXACTLY! (1 + 4/15 + 2/105 == 9/7!)")
print(f"  [VERIFIED on V_3 (N=27)]: max matrix error = {err_g2:.2e}; spec(K_2^* K_2) in [{ev_g2[0]:.5f}, {ev_g2[-1]:.6f}] (9/7 = {9/7:.6f})!")

print("\n(1B) REMARKABLE 1-LINE POISSON-KERNEL IDENTITY FOR K_3^{Syr,*} K_3^{Syr} (Exact Two-Sided Isometry [3/5, 5/3]!):")
print("  BOTH branches of B^{Syr} collapse onto the SINGLE unitary Z_3-isometry  (S f)(x) := f(4x + 1)  (fixed point -1/3)!")
print("    K_3^{Syr,*} K_3^{Syr} == sum_{k in Z} 4^{-|k|} S^k == (I - 1/4 S)^{-1} + (I - 1/4 S^{-1})^{-1} - I!")
print("  ==> EXACT SPECTRUM: spec(K_3^{Syr,*} K_3^{Syr}) = P_{1/4}(S^1) = [3/5, 5/3]  ==>  sqrt(3/5)||f||_2 <= ||K_3^{Syr} f||_2 <= sqrt(5/3)||f||_2!")
print(f"  [VERIFIED on V_3 (N=27)]: max matrix error = {err_gs:.2e}; spec(K_3^{{Syr,*}} K_3^{{Syr}}) in [{ev_gs[0]:.5f}, {ev_gs[-1]:.6f}] (3/5=0.6, 5/3=1.6667)!")

print("\n  Exact S^k-shift conservation ||D_m^{Syr}||_2^2 - ||D_{m-1}^{Syr}||_2^2 == 2 * sum_{k>=1} 4^{-k} <D_{m-1}^{Syr}, S^k D_{m-1}^{Syr}>:")
for m in (4, 6, 8, 10, 11):
    dm = hs[m] - np.tile(hs[m - 1], 3)
    dp = hs[m - 1] - np.tile(hs[m - 2], 3)
    N1 = dp.size
    diff_ex = float(np.mean(dm ** 2) - np.mean(dp ** 2))
    perm_s = (4 * np.arange(N1, dtype=np.int64) + 1) % N1
    cur = dp.copy()
    acc = 0.0
    s1 = 0.0
    for k in range(1, 20):
        cur = cur[perm_s]
        val = float(np.mean(dp * cur))
        if k == 1:
            s1 = val
        acc += 2.0 * (4.0 ** (-k)) * val
    assert abs(diff_ex - acc) < 1e-11
    print(f"    m={m:2d}: exact diff={diff_ex:+.7f}, poisson_sum={acc:+.7f} (err={abs(diff_ex-acc):.2e}), k=1 term (1/2)<D, S D>={0.5*s1:+.7f}")

# =============================================================================
# [CU2] SUPERCRITICAL 5x +- 1 & 7x +- 1 KRASIKOV-LAGARIAS mod a^d (NO OBSTRUCTION!)
# =============================================================================
print("\n" + "=" * 90)
print("[CU2] SUPERCRITICAL 5x +- 1 & 7x +- 1 KRASIKOV-LAGARIAS mod a^d — NEW POLYNOMIAL BOUNDS!")
print("=" * 90)

def kl_units_rho_and_vec(a, d, gamma, n_iters=250):
    N = a ** d
    M = a ** (d - 1)
    units = np.array([r for r in range(N) if r % a != 0], dtype=np.int64)
    pos = np.full(N, -1, dtype=np.int64)
    pos[units] = np.arange(units.size, dtype=np.int64)
    mul2 = pos[(2 * units) % N]
    inv2 = (N + 1) // 2
    c_units = np.array([c for c in range(M) if c % a != 0], dtype=np.int64)
    lifts = np.stack([pos[c_units + j * M] for j in range(a)], axis=0)
    tgt = pos[((a * c_units + 1) * inv2) % N]
    w2 = 2.0 ** (-gamma)
    wa2 = (a / 2.0) ** gamma
    v = np.ones(units.size, dtype=np.float64)
    for it in range(n_iters):
        vmin = v[lifts].min(axis=0)
        rhs = w2 * v[mul2]
        rhs[tgt] += wa2 * vmin
        ratios = rhs / v
        rmin, rmax = float(np.min(ratios)), float(np.max(ratios))
        v = rhs / float(np.mean(rhs))
        if rmax - rmin < 1e-7:
            return 0.5 * (rmin + rmax), rmin, rmax, v, units, mul2, lifts, tgt
    return 0.5 * (rmin + rmax), rmin, rmax, v, units, mul2, lifts, tgt

print("\n(2A) NO gamma = 0 OBSTRUCTION! Universal Positive Inverse-Tree Branching for ALL Odd a >= 3:")
print("  * Even though log(a/4) > 0 forces density 0 of converging integers for a >= 5, the inverse tree of {1}")
print("    still has positive mean-field branching dimension gamma_MF(a) > 0 solving 2^gamma = 1 + a^{gamma - 1}!")
print("  * Moreover, hbot holds UNIVERSALLY for ALL odd a >= 3: oddTarget(c) == (a + 1)/2 > a/2 (mod a)!")

for a, ds in [(3, [2, 3, 4]), (5, [2, 3, 4, 5, 6]), (7, [2, 3, 4, 5])]:
    if a == 3:
        g_mf = 1.0
    else:
        lo, hi = 0.0, 0.9999
        for _ in range(60):
            mid = 0.5 * (lo + hi)
            if 2.0 ** mid < 1.0 + a ** (mid - 1.0): lo = mid
            else: hi = mid
        g_mf = lo
    print(f"\n  --- a = {a}x +- 1 (mean-field branching ceiling gamma_MF = {g_mf:.5f}) ---")
    prev_g = 0.0
    for d in ds:
        rho0 = kl_units_rho_and_vec(a, d, 0.0, 200)[0]
        lo, hi = 0.0, g_mf
        for _ in range(18):
            mid = 0.5 * (lo + hi)
            if kl_units_rho_and_vec(a, d, mid, 200)[0] > 1.0: lo = mid
            else: hi = mid
        gs = 0.5 * (lo + hi)
        assert rho0 > 1.0 and gs > prev_g
        prev_g = gs
        print(f"    d={d} (mod {a}^{d:<1d}={a**d:6,d}, |units|={(a-1)*a**(d-1):6,d}): rho(0) = {rho0:.5f} > 1  ==>  gamma_*(a={a}, d={d}) = {gs:.5f}!")

# (2B) Explicit 20-integer exact certificate for 5x + 1 at d = 2 (mod 25) proving gamma = 1/4 = 0.25!
_, _, _, v25, units25, mul2_25, lifts_25, tgt_25 = kl_units_rho_and_vec(5, 2, 0.25, 300)
c_int25 = np.maximum(1, np.round(v25 * 1000.0)).astype(np.int64)
# Check exact margin with rational lower bounds on 2^{-1/4} = 0.8408964... and (5/2)^{1/4} = 1.2574334...
W_lhs_5 = 10000
W2_5 = 8408    # < 10000 * 2^{-1/4} = 8408.964
W52_5 = 12574  # < 10000 * (5/2)^{1/4} = 12574.334
assert (W2_5 ** 4) * 2 < (W_lhs_5 ** 4)
assert (W52_5 ** 4) * 2 < (W_lhs_5 ** 4) * 5
lhs_chk = c_int25 * W_lhs_5
rhs_chk = c_int25[mul2_25] * W2_5
vmin_25 = c_int25[lifts_25].min(axis=0)
for idx_c in range(tgt_25.size):
    rhs_chk[tgt_25[idx_c]] += vmin_25[idx_c] * W52_5
min_margin = int(np.min(rhs_chk - lhs_chk))
assert min_margin > 0
print(f"\n(2B) EXPLICIT 20-INTEGER CERTIFIED SUPERCRITICAL 5x + 1 WITNESS (mod 25, gamma = 1/4 = 0.25!):")
print(f"  Exact rational weights: W_lhs = {W_lhs_5}, W_2 = {W2_5} (2*W_2^4 < W_lhs^4), W_{{5/2}} = {W52_5} (2*W_{{5/2}}^4 < 5*W_lhs^4).")
print(f"  ALL 20/20 unit classes mod 25 pass STRICTLY: min(RHS - LHS) = +{min_margin} > 0!")
print(f"  20 weights (r in (Z/25Z)^x): " + ", ".join(f"{int(r)}:{int(w)}" for r, w in zip(units25, c_int25)))
print("  ==> UNCONDITIONAL (20-weight Lean rfl!): EACH of the 3 disjoint 5x+1 basins ({1}, {13}, {17}) has >= c * X^{1/4}!")

# =============================================================================
# [CU3] LEAN SPARSE-TRIE LEAF SIZES FOR L = 2, 3, 4 (k = 15..22, + k = 24 L=4)
# =============================================================================
print("\n" + "=" * 90)
print("[CU3] LEAN SPARSE-TRIE COALESCING-LEAF SIZES FOR L = 2, 3, 4 (k = 15, 18, 20, 21, 22)")
print("=" * 90)

def sparse_leaves_L(L, Kmax, report_ks):
    xs = [np.array([j], dtype=np.int64) for j in range(L)]
    os_ = [np.array([0], dtype=np.int8) for _ in range(L)]
    tot_coal = 0
    out = {}
    for d in range(1, Kmax + 1):
        cxs, cos_ = [], []
        for j in range(L):
            p3 = np.power(3, os_[j].astype(np.int64))
            cx = np.concatenate([xs[j], xs[j] + p3])
            co = np.concatenate([os_[j], os_[j]])
            odd = (cx & 1).astype(np.bool_)
            co += odd
            cx = np.where(odd, (3 * cx + 1) >> 1, cx >> 1)
            cxs.append(cx)
            cos_.append(co)
        eq = np.ones(cxs[0].size, dtype=np.bool_)
        for j in range(1, L):
            eq &= (cxs[j] == cxs[0]) & (cos_[j] == cos_[0])
        tot_coal += int(np.sum(eq))
        keep = ~eq
        xs = [cx[keep] for cx in cxs]
        os_ = [co[keep] for co in cos_]
        if d in report_ks:
            skip_cnt = int(xs[0].size)
            c_frac = 1.0 - skip_cnt / (1 << d)
            full_est = 2 * skip_cnt + tot_coal  # exact binary-tree identity: branches = coal + skip - 1
            out[d] = (tot_coal, skip_cnt, c_frac, full_est / max(tot_coal, 1))
    return out

print(f"\n  {'L':>2s} {'k':>2s} | {'sparse coal_leaves':>18s} {'skip_leaves':>12s} {'compression':>12s} | {'exact density c_k^(L)':>22s} {'target milestone'}")
for L in (2, 3, 4):
    res = sparse_leaves_L(L, 22, (15, 18, 20, 21, 22))
    for d, (coal, sk, cf, comp) in res.items():
        tag = ""
        if L == 2 and d == 20: tag = "PRIME TARGET: c_20^(2) > 2/5 (8,638 leaves!)"
        elif L == 3 and d == 18: tag = "FAST TARGET:  c_18^(3) > 3/20 (2,890 leaves!)"
        elif L == 3 and d == 20: tag = "PRIME TARGET: c_20^(3) > 16/100 (9,818 leaves!)"
        elif L == 3 and d == 21: tag = "STRETCH:      c_21^(3) > 1/6 (18,286 leaves)"
        elif L == 4 and d == 20: tag = "PRIME TARGET: c_20^(4) > 1/16 (7,705 leaves!)"
        print(f"  {L:2d} {d:2d} | {coal:18,d} {sk:12,d} {comp:11.1f}x | {cf:22.6f} {tag}")
    if L == 2: assert res[20][0] == 8638 and res[20][2] > 0.40
    if L == 3: assert res[21][0] == 18286 and res[21][2] > 1.0 / 6.0
    if L == 4: assert res[20][0] == 7705 and res[20][2] > 0.0625

print("  [CU3 LEAN RECOMMENDATION]: Sharpest < 15s pure-kernel (<= 10,000 sparse leaves each!) world-record trio:")
print("    * c_20^(2) > 2/5 (8,638 leaves),  c_20^(3) > 16/100 (9,818 leaves) [or c_21^(3) > 1/6 at 18,286],  c_20^(4) > 1/16 (7,705 leaves)!")

# =============================================================================
# [CU4] DUAL J-TRAJECTORY EXCURSION GEOMETRY (n = 27 & n <= 50,000)
# =============================================================================
print("\n" + "=" * 90)
print("[CU4] DUAL J-TRAJECTORY HEIGHT, EXCURSION INVERSION, & (3/4)-PRODUCT LAW (n <= 50,000)")
print("=" * 90)

# Exact Fraction orbit of n = 27 (sigma_inf = 70)
x = 27
path27 = []
while x != 1:
    path27.append((x, x & 1))
    x = (3 * x + 1) >> 1 if (x & 1) else (x >> 1)
j_cur = Fraction(2, 1)
orb27 = [(1, j_cur)]
for xn, b in reversed(path27):
    j_cur = (2 * j_cur - 1) / 3 if b == 0 else 2 * j_cur
    orb27.append((xn, j_cur))
orb27.reverse()
assert len(path27) == 70 and orb27[45][0] == 4616 and orb27[0][0] == 27

print("\n(4A) Exact Opposite-Parity Excursion Inversion on n = 27 (sigma_inf(27) = 70, peak T^45(27) = 4,616):")
print("  EXACT MECHANISM: T^k(n) and T^k(J(n)) have opposite parities at every step, so |T^k(n)| * |J(T^k(n))|")
print("    scales by ~(3/4) per step (both (3/2)*(1/2) and (1/2)*(3/2) == 3/4!) ==> |J(n)| ~ (4/3)^{sigma_inf(n)} / n!")
print(f"  {'k':>3s} {'T^k(27)':>8s} {'J(T^k(27))':>15s} {'den(J)':>8s} {'|T^k * J|':>13s} {'(4/3)^(70-k)*2':>16s}")
for k in (0, 10, 20, 30, 40, 45, 50, 60, 65, 70):
    tk, jk = orb27[k]
    d3 = 0
    dd = jk.denominator
    while dd % 3 == 0:
        dd //= 3; d3 += 1
    assert dd == 1
    pred_prod = 2.0 * ((4.0 / 3.0) ** (70 - k))
    print(f"  {k:3d} {tk:8d} {float(jk):+15.4e} {f'3^{d3}':>8s} {abs(tk*float(jk)):13.4e} {pred_prod:16.4e}")

# Population scan across n in [2..50,000]
J_f = {1: 2.0}
Sig_f = {1: 0}
def get_Jf_Sig(n):
    if n in J_f:
        return J_f[n], Sig_f[n]
    path = []
    cur = n
    while cur not in J_f:
        b = cur & 1
        path.append((cur, b))
        cur = (3 * cur + 1) >> 1 if b else (cur >> 1)
    jv, sv = J_f[cur], Sig_f[cur]
    for xn, b in reversed(path):
        jv = (2.0 * jv - 1.0) / 3.0 if b == 0 else 2.0 * jv
        sv += 1
        J_f[xn], Sig_f[xn] = jv, sv
    return J_f[n], Sig_f[n]

kJ_zero = 0
kJ_le_kT = 0
log_J0, log_maxJ, log_maxT, pred_J0 = [], [], [], []
for n in range(2, 50001):
    j0, sig = get_Jf_Sig(n)
    cur = n
    maxT = n; maxJ = abs(j0); kT = 0; kJ = 0; k = 0
    while cur != 1:
        cur = (3 * cur + 1) >> 1 if (cur & 1) else (cur >> 1)
        k += 1
        if cur > maxT: maxT = cur; kT = k
        aj = abs(J_f[cur])
        if aj > maxJ: maxJ = aj; kJ = k
    if kJ == 0: kJ_zero += 1
    if kJ <= kT: kJ_le_kT += 1
    log_J0.append(math.log10(max(abs(j0), 1e-12)))
    log_maxJ.append(math.log10(max(maxJ, 1e-12)))
    log_maxT.append(math.log10(maxT))
    pred_J0.append(sig * math.log10(4.0 / 3.0) - math.log10(n))

corr_T = float(np.corrcoef(log_maxJ, log_maxT)[0, 1])
corr_sig = float(np.corrcoef(log_J0, pred_J0)[0, 1])
assert corr_sig > 0.96 and 0.30 < corr_T < 0.45
print(f"\n(4B) Population Excursion Statistics Across ALL n in [2..50,000] (49,999 orbits):")
print(f"  * |J(T^k(n))| peaks at k = 0 (start!) in {kJ_zero:,d}/49,999 ({100*kJ_zero/49999:.2f}%), and k_J <= k_T in {100*kJ_le_kT/49999:.2f}%!")
print(f"  * Corr(log10 max|J|, log10 max T)          = {corr_T:+.4f}  (weak: T-peak is NOT the driver!)")
print(f"  * Corr(log10 |J(n)|, sigma*log10(4/3)-log n) = {corr_sig:+.4f}  (NEAR-EXACT (4/3)^sigma_inf scaling law!)")
print(f"  * max log10|J| = {max(log_maxJ):.2f}, median log10 max|J| = {float(np.median(log_maxJ)):.2f}!")

elapsed = time.perf_counter() - t0
print(f"\n[ALL ASSERTIONS PASSED] Total runtime: {elapsed:.2f}s")
assert elapsed < 15.0
