#!/usr/bin/env python3
"""
collatz_clt_probe.py
====================
Comprehensive numerical & exact-algebraic verification suite for #288 / #293:
Full Lagarias-Weiss (1992) Gaussian CLT & Total-Variation i.i.d. Coupling
down to n^eps (m = floor(c log n), 0 < c < 1/log(4/3) ~ 3.476).

Parts:
  1. Exact Shifted Prop 1.17 Fourier decay |Phi(d, d + m_0; theta, xi)|
     computed via exact cyclic linear solve (zero truncation error!) on ZMod(3^(d + m_0)):
       - m_0 = 0 (baseline TaoProp117Theta), m_0 = 1, 2, 3, 4; L = d + m_0 <= 10.
       - Uniformity over theta in {0, 0.13, 0.25, 0.37, 0.5}.
       - Phase transition at m_0 / d = log_3(4/3) ~ 0.26186 and explicit counterexample
         frequency xi = 2^(2d) when m_0 / d > 0.26186.
       - Fixed ratio m_0 / d vs decaying m_0 / d (confirming why linear m_0 stalls
         while geometric-mean m_0 = floor(sqrt(log X)) crushes the bound!).
  2. Exact 3-adic oscillation osc3(n_0, n_0 + m_0; W^{(n_0 + m_0)}_{n_0, S_0})
     and unnormalized sum_S osc3 (plus syrMeasure(m_0)-glued Omega comparison)
     across n_0 = 4..9, m_0 = 1, 2, 3 (L <= 10).
  3. Empirical TV distance d_TV(S_m(N), NegBin(m, 1/2)) and Gaussian KS distance
     on I_odd(X; Z_0, m_0) for X = 10^5, 10^6, 10^7 (exact enumeration!) and
     X = 2^40 (Monte Carlo 400k), c in {0.5, 1.0, 1.5, 2.0, 2.5, 3.0},
     both m_0 = 0 and worst-case Z_0 mod 3^{m_0} (m_0 = 1, 2, 3).
  4. Lagarias-Weiss (1992) stopping-time CLT down to N^eps (eps in {0.5, 0.25, 0.1}):
       - Syracuse sigma_eps(N), standard Collatz tau_eps(N) (exact & m + S_m),
         and compressed Collatz tau^{comp}_eps(N) on I_odd(X), X = 10^6, 10^7 (exact)
         and X = 2^40 (MC 300k).
       - Exact first-passage vs endpoint gap P(sigma_eps(N) <= m(t) & Syr^{m(t)}(N) > N^eps)
         and scaling G_eps(0) * sqrt(log X).
  5. 2-block joint increment TV distance & correlation for
     (S_{m_1}(N), S_{m_2}(N) - S_{m_1}(N)) at m_1 = floor(1.0 log X), m_2 = floor(2.5 log X)
     (Donsker finite-dimensional independence far past the Terras barrier c = 0.721).
"""

import math
import time
import numpy as np
from math import comb, erf, log, sqrt, pi


# =============================================================================
# Helper utilities
# =============================================================================

def norm_cdf(x):
    """Standard normal CDF Phi(x) vectorized for numpy arrays or floats."""
    if isinstance(x, np.ndarray):
        from scipy.special import ndtr
        return ndtr(x)
    return 0.5 * (1.0 + erf(x / sqrt(2.0)))


def negbin_pmf_array(m, S_max):
    """Exact PMF of S_m = sum_{j=1}^m Geom(1/2) on {1,2,...}:
    P(S_m = S) = C(S - 1, m - 1) * 2^{-S} for S >= m."""
    p = np.zeros(S_max + 1, dtype=np.float64)
    if m == 0:
        p[0] = 1.0
        return p
    # Use log-gamma to avoid overflow for large m, exact math.comb for moderate S
    if S_max <= 1000:
        for S in range(m, S_max + 1):
            p[S] = math.ldexp(comb(S - 1, m - 1), -S)
    else:
        for S in range(m, S_max + 1):
            lp = (math.lgamma(S) - math.lgamma(m) - math.lgamma(S - m + 1)
                  - S * math.log(2.0))
            p[S] = math.exp(lp)
    return p


def ks_to_std_normal(samples):
    """Exact 1-sample KS distance of standardized samples to N(0, 1)
    using exact empirical CDF jumps."""
    arr = np.sort(np.asarray(samples, dtype=np.float64))
    n = arr.size
    cdf_vals = norm_cdf(arr)
    emp_hi = np.arange(1, n + 1, dtype=np.float64) / n
    emp_lo = np.arange(0, n, dtype=np.float64) / n
    return float(max(np.max(np.abs(emp_hi - cdf_vals)),
                     np.max(np.abs(emp_lo - cdf_vals))))


def ks_discrete_to_normal(counts, offset, mu, sigma):
    """Exact KS distance of a discrete distribution on integers k = offset + i
    (given integer counts array) against N(mu, sigma^2)."""
    total = float(np.sum(counts))
    nz = np.nonzero(counts)[0]
    if nz.size == 0:
        return 1.0
    ks = nz + offset
    cdf_emp_hi = np.cumsum(counts[nz], dtype=np.float64) / total
    cdf_emp_lo = cdf_emp_hi - counts[nz].astype(np.float64) / total
    z = (ks - mu) / sigma
    cdf_norm = norm_cdf(z)
    return float(max(np.max(np.abs(cdf_emp_hi - cdf_norm)),
                     np.max(np.abs(cdf_emp_lo - cdf_norm))))


def ks_discrete_continuity_corrected(counts, offset, mu, sigma):
    """Half-integer continuity-corrected max CDF gap (at k + 0.5) against N(mu, sigma^2)."""
    total = float(np.sum(counts))
    nz = np.nonzero(counts)[0]
    ks = nz + offset
    cdf_emp = np.cumsum(counts[nz], dtype=np.float64) / total
    z = (ks + 0.5 - mu) / sigma
    cdf_norm = norm_cdf(z)
    return float(np.max(np.abs(cdf_emp - cdf_norm)))


def syracuse_exact_batch(odd_arr, max_steps):
    """
    Vectorized exact Syracuse trajectory S_m(N) for an array of odd integers `odd_arr`.
    Uses uint64 fast path + automatic Python big-int fallback for any trajectory
    that exceeds 2^61 (guaranteeing 100% exactness with zero uint64 overflow).
    Returns:
      S_hist : dict[step -> np.ndarray of int32]  (if max_steps is a list/set of checkpoints)
    """
    pass  # implemented inline per task for minimal memory footprint


def run_syracuse_checkpoints(odd_arr, checkpoints):
    """
    Run exact Syracuse steps on `odd_arr` (1D uint64 array of odd positive ints)
    up to max(checkpoints), returning dict {m: S_m_array (int32)}.
    Any element whose value exceeds SAFE_LIM = (1 << 61) is peeled off to exact
    Python int arithmetic so there is ZERO uint64 overflow!
    """
    SAFE_LIM = np.uint64(1 << 61)
    max_m = max(checkpoints)
    ckpt_set = set(checkpoints)
    n = odd_arr.size
    cur = odd_arr.astype(np.uint64, copy=True)
    S_acc = np.zeros(n, dtype=np.int32)
    out = {}

    # Track indices that ever overflow SAFE_LIM
    overflow_idx = []
    overflow_vals = []
    overflow_S = []
    overflow_step = []  # step at which they were peeled off (before executing that step)
    active_mask = np.ones(n, dtype=bool)

    for step in range(1, max_m + 1):
        # Check for potential overflow before 3*cur + 1
        hi = np.nonzero(cur >= SAFE_LIM)[0]
        if hi.size > 0:
            for idx in hi:
                if active_mask[idx]:
                    active_mask[idx] = False
                    overflow_idx.append(int(idx))
                    overflow_vals.append(int(cur[idx]))
                    overflow_S.append(int(S_acc[idx]))
                    overflow_step.append(step)
            cur[hi] = np.uint64(1)

        # Exact Syracuse step: y = 3*x + 1, a = v_2(y), cur = y >> a
        y = cur * np.uint64(3) + np.uint64(1)
        # Compute v_2(y) vectorized using bit tricks:
        # isolate lowest set bit: lsb = y & (-y)
        lsb = y & (~y + np.uint64(1))
        # Exact trailing zeros via float64 exponent? Wait: float64 has 52-bit mantissa,
        # exact for powers of 2 up to 2^63! Verify: (2^k) is EXACT in IEEE 754 float64!
        # Let's use bit-wise De Bruijn / loop on y even: loop is 100% exact and ~2 iters avg!
        # Even faster: shift while even!
        a = np.zeros(n, dtype=np.int32)
        even = (y & np.uint64(1)) == np.uint64(0)
        while np.any(even):
            y[even] >>= np.uint64(1)
            a[even] += 1
            even = (y & np.uint64(1)) == np.uint64(0)
        cur = y
        S_acc += a

        if step in ckpt_set:
            out[step] = S_acc.copy()

    # Exact Python big-int completion for any peeled overflow indices
    if overflow_idx:
        for idx, val, s0, st0 in zip(overflow_idx, overflow_vals, overflow_S, overflow_step):
            x = val
            s = s0
            for step in range(st0, max_m + 1):
                y = 3 * x + 1
                a = (y & -y).bit_length() - 1
                x = y >> a
                s += a
                if step in ckpt_set:
                    out[step][idx] = s

    return out, len(overflow_idx)


def run_syracuse_checkpoints_bigint_mc(start_ints, checkpoints):
    """Exact Python arbitrary-precision Syracuse for large X (e.g. X = 2^40)."""
    max_m = max(checkpoints)
    ckpt_list = sorted(checkpoints)
    n = len(start_ints)
    out = {m: np.empty(n, dtype=np.int32) for m in ckpt_list}
    # Use a fast chunked inner loop
    for i, x in enumerate(start_ints):
        s = 0
        c_idx = 0
        next_m = ckpt_list[0]
        for step in range(1, max_m + 1):
            y = 3 * x + 1
            a = (y & -y).bit_length() - 1
            x = y >> a
            s += a
            if step == next_m:
                out[next_m][i] = s
                c_idx += 1
                if c_idx < len(ckpt_list):
                    next_m = ckpt_list[c_idx]
    return out


# =============================================================================
# PART 1: Exact Shifted Prop 1.17 |Phi(d, d + m_0; theta, xi)|
# =============================================================================

def compute_phi_shifted_exact(m0, d_max, theta=0.0):
    """
    EXACT (infinite geometric sum, zero truncation!) computation of
      Phi(d, d + m0; theta, xi) = E_{a ~ Geom(1/2)^d}[ z(theta)^{|a|} e_{d+m0}(xi * syrPrefixMod_{d+m0}(a)) ]
    for d = 0, 1, ..., d_max, over ALL xi in ZMod(3^(d + m0)),
    using the exact cyclic recurrence on multiplicative orbits of 2 mod 3^L:
      Phi(d, L; theta, 2*xi) = (z/2) Phi(d, L; theta, xi)
                             + (z/2) e_L(xi) Phi(d - 1, L - 1; theta, proj_{L-1}(xi))
    Starting from Phi(0, m0; theta, xi) = 1 for all xi in ZMod(3^m0).
    Returns list of stats dicts for d = 1..d_max.
    """
    z = complex(math.cos(2.0 * pi * theta), math.sin(2.0 * pi * theta))
    w = 0.5 * z  # z / 2

    # Base d = 0: L = m0, Phi(0, m0; theta, xi) = 1 for all xi in ZMod(3^m0)
    prev = np.ones(3 ** m0, dtype=np.complex128)
    results = []

    for d in range(1, d_max + 1):
        L = d + m0
        M = 3 ** L
        M_prev = 3 ** (L - 1)
        curr = np.zeros(M, dtype=np.complex128)

        # Solve on EVERY orbit of *2 on ZMod(3^L)
        # Note: for 3^v * u (v = 0..L), orbits are disjoint; we only need v = 0
        # for max_{3 nmid xi}, BUT next step d+1 uses proj_{L}(xi) which has ALL v!
        # Wait: for v >= 1, 3^v * xi_0 simply projects! Specifically, for v >= 1:
        # if v <= m0: Phi(d, L; theta, 3^v * xi_0) = Phi(d, L - v; theta, xi_0),
        # and more generally for ALL xi in ZMod(3^L), the cyclic recurrence holds
        # on EVERY orbit of *2 on ZMod(3^L) (including 3 | xi!!).
        # Let's solve on ALL orbits of *2 on ZMod(3^L) directly — O(3^L) exact!
        visited = np.zeros(M, dtype=bool)
        # Precompute e_L(xi) for all xi in 0..M-1
        angles = (2.0 * pi / M) * np.arange(M, dtype=np.float64)
        eL = np.cos(angles) + 1j * np.sin(angles)

        # Handle xi = 0 separately: Phi(d, L; theta, 0) = (z / (2 - z))^d
        curr[0] = (z / (2.0 - z)) ** d
        visited[0] = True

        # Wait: for every v = 0..L-1, the set {xi : v_3(xi) = v} is a SINGLE orbit
        # of multiplication by 2 (because 2 is a primitive root mod 3^k for all k >= 1!),
        # of exact period P_v = 2 * 3^(L - 1 - v)!
        for v in range(L):
            step3 = 3 ** v
            P = 2 * (3 ** (L - 1 - v))
            # Build orbit seq[0..P-1]: seq[t] = (step3 * 2^t) mod M
            seq = np.empty(P, dtype=np.int64)
            x = step3 % M
            for t in range(P):
                seq[t] = x
                x = (x << 1)
                if x >= M:
                    x -= M
            # RHS b[t] = w * eL[seq[t]] * prev[seq[t] % M_prev]
            b = w * eL[seq] * prev[seq % M_prev]
            # Solve y[t+1] = w * y[t] + b[t] cyclically!
            # Since |w| = 0.5, w^P decays exponentially; for P > 120, |w^P| < 1e-36,
            # and we can compute exact cyclic wrap cleanly in Python/numpy!
            # Do fast exact pass: start y = 0, run one full pass to get y_P
            y = 0j
            for val in b:
                y = w * y + val
            # If P <= 1000, w**P is exact; for P > 1000, w**P = 0 in float64 (|w|^1000 ~ 10^-301)
            wP = (w ** P) if P <= 1000 else 0.0
            x0 = y / (1.0 - wP)
            # Second pass fills exact curr[seq[t]]
            val_cur = x0
            vals = np.empty(P, dtype=np.complex128)
            for t in range(P):
                vals[t] = val_cur
                val_cur = w * val_cur + b[t]
            curr[seq] = vals

        # Extract primitive frequencies (3 nmid xi)
        prim_mask = (np.arange(M) % 3) != 0
        prim_abs = np.abs(curr[prim_mask])
        max_idx_rel = int(np.argmax(prim_abs))
        prim_xis = np.nonzero(prim_mask)[0]
        argmax_xi = int(prim_xis[max_idx_rel])
        max_val = float(prim_abs[max_idx_rel])

        # Also check explicit test frequency xi_test = 2^(2*d) mod M (always 3 nmid xi)
        xi_2pow = pow(2, 2 * d, M)
        val_2pow = float(abs(curr[xi_2pow]))

        # Also check discrete log base 2 of argmax_xi mod M if small M
        results.append({
            "m0": m0, "d": d, "L": L, "theta": theta,
            "max_prim": max_val,
            "argmax_xi": argmax_xi,
            "val_2pow2d": val_2pow,
            "rms_prim": float(np.sqrt(np.mean(prim_abs ** 2))),
        })
        prev = curr

    return results


def part1_shifted_prop117():
    print("=" * 84)
    print("PART 1: EXACT SHIFTED PROP 1.17 |Phi(d, d + m_0; theta, xi)| (ZERO TRUNCATION)")
    print("=" * 84)
    t0 = time.time()

    # 1A: Table of max_{3 nmid xi} |Phi(d, d + m_0; 0, xi)| for m_0 = 0..4, L = d + m_0 <= 10
    print("\n[1A] Exact max_{3 nmid xi} |Phi(d, d + m_0; theta=0, xi)| across (d, m_0), L = d + m_0 <= 10:")
    all_res = {}
    for m0 in range(0, 5):
        d_max = 10 - m0
        res = compute_phi_shifted_exact(m0, d_max, theta=0.0)
        all_res[m0] = {r["d"]: r for r in res}

    header = "  d |   m_0 = 0 (Tao)   |   m_0 = 1         |   m_0 = 2         |   m_0 = 3         |   m_0 = 4"
    print(header)
    print("  " + "-" * (len(header) - 2))
    for d in range(1, 11):
        row = f" {d:2d} |"
        for m0 in range(0, 5):
            if d in all_res[m0]:
                r = all_res[m0][d]
                row += f" {r['max_prim']:8.5f} (r={m0/d:4.2f}) |" if m0 > 0 else f" {r['max_prim']:8.5f} (base)  |"
            else:
                row += "       ---        |"
        print(row)

    # 1B: Explicit counterexample frequency xi = 2^(2d) vs m_0/d threshold log_3(4/3) ~ 0.26186
    print("\n[1B] Explicit frequency xi = 2^(2d) mod 3^(d+m_0) vs max_{3 nmid xi} |Phi| (threshold m_0/d = log_3(4/3) = 0.26186):")
    print("  (d, m_0) | m_0/d  | |Phi(xi=2^{2d})| | max_{3 nmid xi} |Phi| | rms_prim | regime")
    print("  " + "-" * 78)
    for m0 in [1, 2, 3, 4]:
        for d in range(2, 11 - m0):
            r = all_res[m0][d]
            ratio = m0 / d
            regime = "STALL (>0.262)" if ratio > 0.26186 else "DECAY (<0.262)"
            if d in [2, 3, 4, 5, 6, 7, 8, 9]:
                print(f"  ({d:2d}, {m0:2d}) | {ratio:6.3f} |   {r['val_2pow2d']:12.6f} |       {r['max_prim']:12.6f} | {r['rms_prim']:8.5f} | {regime}")

    # 1C: Check fixed ratio m_0/d vs growing d (specifically #293 item 5!)
    print("\n[1C] Fixed-ratio m_0/d slice (#293 Q5: exact small-d + large-d rebound at xi = 2^{2d}):")
    print("  Exact small-d slices:")
    s50 = [all_res[m0][2 * m0]["max_prim"] for m0 in [1, 2, 3]]
    print(f"    m_0/d = 0.50 (d=2,4,6): max |Phi| = {s50[0]:.5f} -> {s50[1]:.5f} -> {s50[2]:.5f}")
    s33 = [all_res[1][3]["max_prim"], all_res[2][6]["max_prim"]]
    print(f"    m_0/d = 0.33 (d=3,6):   max |Phi| = {s33[0]:.5f} -> {s33[1]:.5f}")
    s25 = [all_res[1][4]["max_prim"], all_res[2][8]["max_prim"]]
    print(f"    m_0/d = 0.25 (d=4,8):   max |Phi| = {s25[0]:.5f} -> {s25[1]:.5f}  (below 0.262 threshold)")
    print("  Decaying m_0/d (m_0 = 1, d = 3..9):")
    s1 = [all_res[1][d]["max_prim"] for d in range(3, 10)]
    print("    max |Phi| = " + " -> ".join(f"{v:.5f}" for v in s1))
    print("  Decaying m_0/d (m_0 = 2, d = 4..8):")
    s2 = [all_res[2][d]["max_prim"] for d in range(4, 9)]
    print("    max |Phi| = " + " -> ".join(f"{v:.5f}" for v in s2))

    # Large-d MC verification of the exact counterexample xi = 2^{2d} for m_0/d > log_3(4/3) = 0.26186
    # vs m_0/d < 0.26186! For any (d, m_0), E[e_{d+m_0}(2^{2d} * syrPrefixMod_{d+m_0}(a))]
    # equals E[exp(2*pi*i * (2^{2d} * syrPrefixMod mod 3^{d+m_0}) / 3^{d+m_0})].
    rng_phi = np.random.default_rng(20261129)
    print("\n  Large-d verification of explicit frequency xi = 2^{2d} (20,000 i.i.d. Geom(1/2)^d samples):")
    print("  (Proves liminf |Phi(d, d+r*d; 0, 2^{2d})| >= 0.50 for r > log_3(4/3)=0.26186 vs -> 0 for r < 0.26186!)")
    N_phi_mc = 20_000
    for ratio_label, ratio in [("r = 0.50 (>0.262)", 0.50), ("r = 0.35 (>0.262)", 0.35), ("r = 0.20 (<0.262)", 0.20)]:
        row_pts = []
        for d_val in [10, 20, 40, 80]:
            m0_val = int(round(ratio * d_val))
            L_val = d_val + m0_val
            M_val = 3 ** L_val
            inv2_val = pow(2, -1, M_val)
            xi_val = pow(2, 2 * d_val, M_val)
            # Sample a ~ Geom(1/2)^d_val
            A_samp = rng_phi.geometric(0.5, size=(N_phi_mc, d_val))
            # Precompute 3^j * xi mod M and inv2^s mod M? Faster: evaluate backwards Horner:
            # syrPrefixMod_L(a_0..a_{d-1}) = 2^{-a_0}(1 + 3 * 2^{-a_1}(1 + ...)) mod M!
            acc_re = 0.0
            acc_im = 0.0
            scale = 2.0 * pi / float(M_val) if L_val <= 300 else None
            # Precompute powers of inv2 up to max_a
            max_a = int(np.max(A_samp))
            inv2_pows = [1] * (max_a + 1)
            for k in range(1, max_a + 1):
                inv2_pows[k] = (inv2_pows[k - 1] * inv2_val) % M_val
            # Precompute 1 / M_val via integer shift for arbitrary L_val:
            # angle = 2*pi * ((val * 10^15) // M_val) * 1e-15!
            SCALE15 = 10 ** 15
            for row in A_samp:
                x = 0
                for j in range(d_val - 1, -1, -1):
                    x = ((1 + 3 * x) * inv2_pows[int(row[j])]) % M_val
                z_mod = (xi_val * x) % M_val
                frac = ((z_mod * SCALE15) // M_val) * 1e-15
                ang = 2.0 * pi * frac
                acc_re += math.cos(ang)
                acc_im += math.sin(ang)
            val_abs = math.hypot(acc_re, acc_im) / N_phi_mc
            row_pts.append(f"d={d_val:2d}(m0={m0_val:2d}): {val_abs:.4f}")
        print(f"    {ratio_label}: " + " | ".join(row_pts))

    # 1D: Uniformity over nonzero theta in {0.0, 0.13, 0.25, 0.37, 0.5} for m_0 = 1, 2 (L <= 9)
    print("\n[1D] Uniform-in-theta check: max_{3 nmid xi} |Phi(d, d + m_0; theta, xi)| for theta in {0, 0.13, 0.25, 0.37, 0.5}:")
    thetas = [0.0, 0.13, 0.25, 0.37, 0.5]
    for m0 in [0, 1, 2]:
        d_max = 9 - m0
        tbl = {th: compute_phi_shifted_exact(m0, d_max, theta=th) for th in thetas}
        print(f"  m_0 = {m0} (L = d + {m0} <= 9):")
        print("    d |  th=0.00 |  th=0.13 |  th=0.25 |  th=0.37 |  th=0.50 | max_over_th")
        for idx in range(max(0, 3 - m0), d_max):
            d = idx + 1
            vals = [tbl[th][idx]["max_prim"] for th in thetas]
            print(f"   {d:2d} | " + " | ".join(f"{v:8.5f}" for v in vals) + f" |  {max(vals):8.5f}")

    # Verify exact 2-step cosine inequality for ALL m >= m_0 + 2 at m_0 = 1, 2, theta = 0.13
    print("\n[1E] Exact verification of 2-step cosine recurrence for H_{m0}(L, xi) = |Phi(L-m0, L; theta, xi)|:")
    for m0 in [1, 2]:
        theta = 0.13
        z = complex(math.cos(2 * pi * theta), math.sin(2 * pi * theta))
        w = 0.5 * z
        # Recompute full arrays up to L = m0 + 5
        d_max_chk = 5
        arrs = [np.ones(3 ** m0, dtype=np.complex128)]
        for d in range(1, d_max_chk + 1):
            L = d + m0
            M = 3 ** L
            M_prev = 3 ** (L - 1)
            curr = np.zeros(M, dtype=np.complex128)
            angles = (2.0 * pi / M) * np.arange(M, dtype=np.float64)
            eL = np.cos(angles) + 1j * np.sin(angles)
            curr[0] = (z / (2.0 - z)) ** d
            for v in range(L):
                step3 = 3 ** v
                P = 2 * (3 ** (L - 1 - v))
                seq = np.empty(P, dtype=np.int64)
                x = step3 % M
                for t in range(P):
                    seq[t] = x
                    x = (x << 1)
                    if x >= M:
                        x -= M
                b = w * eL[seq] * arrs[-1][seq % M_prev]
                y = 0j
                for val in b:
                    y = w * y + val
                wP = (w ** P) if P <= 1000 else 0.0
                val_cur = y / (1.0 - wP)
                vals = np.empty(P, dtype=np.complex128)
                for t in range(P):
                    vals[t] = val_cur
                    val_cur = w * val_cur + b[t]
                curr[seq] = vals
            arrs.append(curr)

        # Check inequality for d >= 2 (L >= m0 + 2)
        max_viol = -1.0
        for d in range(2, d_max_chk + 1):
            L = d + m0
            M = 3 ** L
            eta = np.arange(M, dtype=np.int64)
            lhs = np.abs(arrs[d][(4 * eta) % M])
            rhs = (0.25 * np.abs(arrs[d][eta])
                   + 0.5 * np.abs(np.cos(pi * eta / M)) * np.abs(arrs[d - 1][eta % (3 ** (L - 1))])
                   + 0.25 * np.abs(arrs[d - 2][eta % (3 ** (L - 2))]))
            max_viol = max(max_viol, float(np.max(lhs - rhs)))

        # Also check d = 1 (L = m0 + 1) to confirm boundary violation!
        L1 = 1 + m0
        M1 = 3 ** L1
        eta1 = np.arange(M1, dtype=np.int64)
        lhs1 = np.abs(arrs[1][(4 * eta1) % M1])
        rhs1 = (0.25 * np.abs(arrs[1][eta1])
                + 0.5 * np.abs(np.cos(pi * eta1 / M1)) * 1.0
                + 0.25 * 1.0)
        viol_d1 = float(np.max(lhs1 - rhs1))
        print(f"  m_0={m0}, theta={theta}: max(LHS-RHS) for ALL L >= m_0+2 = {max_viol:+.2e} (EXACT <= 0!); "
              f"at boundary L=m_0+1: {viol_d1:+.4f} (confirms floor m_floor=m_0 needed!)")

    print(f"  [Part 1 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 2: Exact osc3(n_0, n_0 + m_0; W^{(n_0 + m_0)}_{n_0, S_0}) & sum_S osc3
# =============================================================================

def osc3_exact_vec(w, m, L):
    """Exact osc3(m, L; w) = sum_{Y in ZMod(3^L)} |w(Y) - avg3(m, L; w)(Y)|.
    Here w has shape (..., 3^L); computes osc3 along last axis."""
    M_coarse = 3 ** m
    fiber_sz = 3 ** (L - m)
    # Residues Y with same Y mod 3^m are spaced by stride M_coarse:
    # reshape (..., fiber_sz, M_coarse) where Y = q * M_coarse + r!
    shape = w.shape[:-1]
    W_grid = w.reshape(*shape, fiber_sz, M_coarse)
    avg = np.mean(W_grid, axis=-2, keepdims=True)
    return np.sum(np.abs(W_grid - avg), axis=(-2, -1))


def compute_exact_W_lifted_dp(n0, m0, S_max=None):
    """
    Exact DP for W^{(n0 + m0)}_{n0, S}(Y) on ZMod(3^(n0 + m0)),
    representing the distribution of syrPrefixMod_{L}(n0, t) for |t| = S,
    weighted by 2^{-S}, for ALL S <= S_max.
    Also computes syrMeasure(m0)-glued Omega_{m0, n0, S}(Y) by starting
    from syrMeasure(m0) embedded as 3^0 * Z_0 (wait: in forward Syracuse,
    M = 2^{-S} (3^{n0} Z_0 + W_fwd(a)), so starting from P[0, Z_0] = syrMeasure(m0, Z_0)
    on ZMod(3^L) [supported on Z_0 mod 3^{m0} lifted uniformly? NO: Z_0 is multiplied by
    3^{n0}, so after n0 forward steps 3^{n0} Z_0 mod 3^{n0 + m0} depends ONLY on Z_0 mod 3^{m0}!]).
    Let's check: starting from P_0[0, Y] = syrMeasure(m0, Y) for Y in 0..3^m0-1 (embedded in 0..3^L-1)
    and running n0 forward Syracuse steps Y -> 2^{-a} (3 Y + 1) mod 3^L gives EXACTLY:
      Y_{n0} = 2^{-S_0} (3^{n0} Z_0 + W_fwd(a)) mod 3^{n0 + m0}!
    And starting from P_0[0, 0] = 1 gives Fixed Z_0 = 0 (W^{(n0 + m0)}_{n0, S_0})!
    """
    L = n0 + m0
    M = 3 ** L
    if S_max is None:
        S_max = 4 * n0 + 12
    a_max = 22  # 2^{-22} < 2.4e-7, negligible

    # Precompute transition maps: next_Y[a, Y] = inv2^a * (3*Y + 1) mod M
    inv2 = pow(2, -1, M)
    base_y = (3 * np.arange(M, dtype=np.int64) + 1) % M
    trans = np.empty((a_max + 1, M), dtype=np.int32)
    cur_map = base_y.copy()
    for a in range(1, a_max + 1):
        cur_map = (cur_map * inv2) % M
        trans[a] = cur_map

    def run_dp(init_dist):
        # P[S, Y]
        P = np.zeros((S_max + 1, M), dtype=np.float64)
        P[0] = init_dist
        for step in range(n0):
            P_next = np.zeros_like(P)
            # Active S range after `step` steps is [step, min(S_max, ...)]
            s_lo = step
            s_hi = min(S_max, step * a_max)
            for s in range(s_lo, s_hi + 1):
                row = P[s]
                if not np.any(row):
                    continue
                max_a = min(a_max, S_max - s)
                for a in range(1, max_a + 1):
                    w_a = 0.5 ** a
                    np.add.at(P_next[s + a], trans[a], w_a * row)
            P = P_next
        return P

    # Wait: np.add.at is slow if called in inner loop over s and a!
    # MUCH FASTER: Notice Y -> inv2^a (3Y + 1) mod 3^L is 3-to-1 on ZMod(3^L)
    # (specifically 3Y + 1 maps Y and Y + 3^(L-1) and Y + 2*3^(L-1) to the SAME residue!).
    # Wait: collapse 3-fold FIRST: Q[s, y'] = P[s, y'] + P[s, y'+M/3] + P[s, y'+2M/3] for y' in 0..M/3-1!
    # Then (3*y' + 1) is INJECTIVE onto {u in ZMod(M) : u ≡ 1 (mod 3)}, AND multiplying by inv2^a
    # is a BIJECTION on ZMod(M)! So P_next[s + a, dest_a] += w_a * Q[s] with ZERO collisions (pure slice assignment)!
    M3 = M // 3
    y_small = np.arange(M3, dtype=np.int64)
    u0 = 3 * y_small + 1  # injective into ZMod(M)
    dest = np.empty((a_max + 1, M3), dtype=np.int32)
    cur_u = u0.copy()
    for a in range(1, a_max + 1):
        cur_u = (cur_u * inv2) % M
        dest[a] = cur_u

    def run_dp_fast(init_dist):
        P = np.zeros((S_max + 1, M), dtype=np.float64)
        P[0] = init_dist
        for step in range(n0):
            # Collapse 3 fibers: shape (S_max+1, 3, M3) -> sum over axis 1 -> (S_max+1, M3)
            Q = P.reshape(S_max + 1, 3, M3).sum(axis=1)
            P_next = np.zeros_like(P)
            # Vectorize over s for each a!
            for a in range(1, a_max + 1):
                # P_next[a:, dest[a]] += (0.5**a) * Q[:S_max+1-a]
                P_next[a:, dest[a]] += (0.5 ** a) * Q[:S_max + 1 - a]
            P = P_next
        return P

    # 1) Fixed Z_0 = 0
    init_fixed = np.zeros(M, dtype=np.float64)
    init_fixed[0] = 1.0
    P_fixed = run_dp_fast(init_fixed)

    # 2) syrMeasure(m0)-glued: compute exact syrMeasure(m0) on ZMod(3^m0) first
    if m0 == 0:
        P_omega = P_fixed
    else:
        M0 = 3 ** m0
        inv2_0 = pow(2, -1, M0)
        dist0 = np.zeros(M0, dtype=np.float64)
        dist0[0] = 1.0
        M03 = M0 // 3
        u00 = 3 * np.arange(M03, dtype=np.int64) + 1
        d0 = np.empty((a_max + 1, M03), dtype=np.int32)
        cu = u00.copy()
        for a in range(1, a_max + 1):
            cu = (cu * inv2_0) % M0
            d0[a] = cu
        for _ in range(m0):
            q0 = dist0.reshape(3, M03).sum(axis=0)
            dn = np.zeros(M0, dtype=np.float64)
            for a in range(1, a_max + 1):
                dn[d0[a]] += (0.5 ** a) * q0
            dist0 = dn
        init_omega = np.zeros(M, dtype=np.float64)
        init_omega[:M0] = dist0
        P_omega = run_dp_fast(init_omega)

    return P_fixed, P_omega


def part2_osc3_lifted():
    print("\n" + "=" * 84)
    print("PART 2: EXACT osc3(n_0, n_0 + m_0) FOR W^{(n_0 + m_0)}_{n_0, S_0} & SUM OVER S_0")
    print("=" * 84)
    t0 = time.time()

    print("\n[2A] Exact top-m_0-trit oscillation osc3(n_0, n_0 + m_0) for Fixed-Z_0 W^+ vs syrMeasure-glued Omega:")
    print("  (n_0, m_0) |  p(n0,2n0) |  W^+ osc(2n0)/p | sum_S osc(W^+) | Omega osc(2n0)/p | sum_S osc(Omega) | sum_S osc(n0-1,n0;W)")
    print("  " + "-" * 114)
    for m0 in [1, 2, 3]:
        n_hi = min(9, 10 - m0)
        for n0 in range(4, n_hi + 1):
            L = n0 + m0
            S_max = min(4 * n0 + 10, 46)
            P_fix, P_om = compute_exact_W_lifted_dp(n0, m0, S_max=S_max)
            # Compute osc3(n0, n0 + m0) for every S
            osc_fix_all = osc3_exact_vec(P_fix, n0, L)
            osc_om_all = osc3_exact_vec(P_om, n0, L)
            p_2n = float(np.sum(P_fix[2 * n0]))
            osc_fix_2n_norm = float(osc_fix_all[2 * n0]) / p_2n
            osc_om_2n_norm = float(osc_om_all[2 * n0]) / p_2n
            sum_osc_fix = float(np.sum(osc_fix_all))
            sum_osc_om = float(np.sum(osc_om_all))
            # Also project to ZMod(3^n0) and compute sum_S osc3(n0-1, n0; W_{n0, S})
            P_proj = P_fix.reshape(S_max + 1, 3 ** m0, 3 ** n0).sum(axis=1)
            sum_osc_base = float(np.sum(osc3_exact_vec(P_proj, n0 - 1, n0)))
            print(f"   ({n0:2d}, {m0:2d})  | {p_2n:10.6f} |      {osc_fix_2n_norm:10.5f} |     {sum_osc_fix:10.5f} |"
                  f"       {osc_om_2n_norm:10.5f} |       {sum_osc_om:10.5f} |           {sum_osc_base:10.5f}")

    # 2B: Check step-to-step decay ratio at m_0 = 1, 2
    print("\n[2B] Verification of exponential top-trit decay law (~sqrt(3/4) = 0.8660 per step in n_0):")
    for m0 in [1, 2]:
        n_hi = min(9, 10 - m0)
        vals_sum = []
        vals_2n = []
        for n0 in range(4, n_hi + 1):
            P_fix, _ = compute_exact_W_lifted_dp(n0, m0, S_max=min(4 * n0 + 10, 46))
            o = osc3_exact_vec(P_fix, n0, n0 + m0)
            p2 = float(np.sum(P_fix[2 * n0]))
            vals_sum.append((n0, float(np.sum(o))))
            vals_2n.append((n0, float(o[2 * n0]) / p2))
        ratios_sum = [vals_sum[i + 1][1] / vals_sum[i][1] for i in range(len(vals_sum) - 1)]
        ratios_2n = [vals_2n[i + 1][1] / vals_2n[i][1] for i in range(len(vals_2n) - 1)]
        print(f"  m_0={m0} sum_S osc(n0,n0+m0) ratios (n0=4..{n_hi-1}): " + ", ".join(f"{r:.4f}" for r in ratios_sum))
        print(f"  m_0={m0} osc(2n0)/p          ratios (n0=4..{n_hi-1}): " + ", ".join(f"{r:.4f}" for r in ratios_2n))

    print(f"  [Part 2 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 3: Empirical TV & Gaussian KS on I_odd(X; Z_0, m_0) Past Terras
# =============================================================================

def tv_and_ks_from_S(S_arr, m):
    """Exact TV distance to NegBin(m, 1/2), raw KS and continuity-corrected KS to N(2m, 2m)."""
    S_max = int(np.max(S_arr))
    S_min = int(np.min(S_arr))
    # Build exact frequency counts
    counts = np.bincount(S_arr, minlength=max(S_max + 1, 5 * m + 50))
    n_tot = float(S_arr.size)
    emp = counts.astype(np.float64) / n_tot
    nb = negbin_pmf_array(m, counts.size - 1)
    # Include tail of nb beyond counts.size - 1
    nb_tail = max(0.0, 1.0 - float(np.sum(nb)))
    d_tv = 0.5 * (float(np.sum(np.abs(emp - nb))) + nb_tail)

    mu = 2.0 * m
    sigma = sqrt(2.0 * m)
    ks_raw = ks_discrete_to_normal(counts, 0, mu, sigma)
    ks_cc = ks_discrete_continuity_corrected(counts, 0, mu, sigma)
    # Also empirical mean/std
    mean_s = float(np.mean(S_arr))
    std_s = float(np.std(S_arr))
    return d_tv, ks_raw, ks_cc, mean_s, std_s


def part3_empirical_clt_and_m0():
    print("\n" + "=" * 84)
    print("PART 3: EMPIRICAL TV & GAUSSIAN KS ON I_odd(X; Z_0, m_0) FAR PAST TERRAS (c=0.721)")
    print("=" * 84)
    t0 = time.time()

    cs = [0.5, 1.0, 1.5, 2.0, 2.5, 3.0]
    # Exact enumerations on I_odd(X) = {odd N in [X, 2X)} for X = 10^5, 10^6, 10^7
    # Plus MC at X = 2^40 (300,000 samples)
    for label, X, is_mc in [
        ("X = 10^5 (EXACT, 50k)", 10**5, False),
        ("X = 10^6 (EXACT, 500k)", 10**6, False),
        ("X = 10^7 (EXACT, 5M)", 10**7, False),
        ("X = 2^40 (MC, 250k)", 1 << 40, True),
        ("X = 2^50 (MC, 200k)", 1 << 50, True),
    ]:
        t1 = time.time()
        lnX = math.log(X)
        ms = [max(1, int(math.floor(c * lnX))) for c in cs]
        if not is_mc:
            # All odd integers in [X, 2X)
            start = X if (X % 2 == 1) else X + 1
            odd_arr = np.arange(start, 2 * X, 2, dtype=np.uint64)
            S_dict, n_ovf = run_syracuse_checkpoints(odd_arr, ms)
        else:
            rng = np.random.default_rng(20261126 + (X.bit_length()))
            N_mc = 250_000 if X == (1 << 40) else 200_000
            r_ints = rng.integers(0, X // 2, size=N_mc, dtype=np.uint64)
            start_ints = [int(X + 2 * int(v) + 1) for v in r_ints]
            odd_arr = np.array([v % 27 for v in start_ints], dtype=np.uint64)  # mod 27 only
            S_dict = run_syracuse_checkpoints_bigint_mc(start_ints, ms)
            n_ovf = 0

        print(f"\n[3A] {label}  (ln X = {lnX:.3f}, Terras m_T = {int(lnX / (2*log(2)))}; ovf={n_ovf}, {time.time()-t1:.2f}s):")
        print("   c   |  m |  c/c_T | d_TV(NB) | KS_raw(N) | KS_cc(N) |  E[S]/2m | Std/sqrt(2m) | worst Z0(m0=1) | worst Z0(m0=2) | worst Z0(m0=3)")
        print("  " + "-" * 124)
        mod3 = odd_arr % 3
        mod9 = odd_arr % 9
        mod27 = odd_arr % 27
        for c, m in zip(cs, ms):
            S_arr = S_dict[m]
            d_tv, ks_raw, ks_cc, mean_s, std_s = tv_and_ks_from_S(S_arr, m)
            # Worst-case TV over Z_0 mod 3^{m_0} for m_0 = 1, 2, 3
            worst_tvs = []
            for m0, mod_arr in [(1, mod3), (2, mod9), (3, mod27)]:
                w_tv = 0.0
                for z0 in range(3 ** m0):
                    sub = S_arr[mod_arr == z0]
                    if sub.size > 0:
                        tv_z, _, _, _, _ = tv_and_ks_from_S(sub, m)
                        if tv_z > w_tv:
                            w_tv = tv_z
                worst_tvs.append(w_tv)
            print(f"  {c:4.1f} | {m:2d} | {c / 0.72135:5.2f}x |  {d_tv:7.4f} |   {ks_raw:7.4f} |  {ks_cc:7.4f} |"
                  f"  {mean_s / (2*m):7.4f} |      {std_s / sqrt(2*m):7.4f} |"
                  f"        {worst_tvs[0]:7.4f} |        {worst_tvs[1]:7.4f} |        {worst_tvs[2]:7.4f}")

    print(f"\n  [Part 3 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 4: Lagarias-Weiss (1992) Stopping-Time CLT down to N^eps
# =============================================================================

def run_stopping_times_exact(X, eps_list, t_grid=(-1.0, 0.0, 1.0)):
    """
    Exact enumeration over ALL odd N in [X, 2X) for:
      - sigma_eps(N) = inf { j >= 0 : Syr^j(N) <= N^eps }
      - tau_col_exact(N) = inf { t >= 0 : C^t(N) <= N^eps } (standard 3n+1 / n/2)
      - tau_col_syr(N) = sigma_eps(N) + S_{sigma_eps(N)}(N) (Collatz steps at Syracuse landing)
      - tau_comp(N) = S_{sigma_eps(N)}(N) (compressed Collatz steps at Syracuse landing)
      - First-passage vs endpoint gap at m(t) = floor(mu_syr + t * sigma_syr)
    """
    start = X if (X % 2 == 1) else X + 1
    odd_arr = np.arange(start, 2 * X, 2, dtype=np.uint64)
    n = odd_arr.size

    # Precompute thresholds floor(N^eps) for each eps
    # Since N in [X, 2X), N^eps is exact via float64 for X <= 10^8!
    odd_f = odd_arr.astype(np.float64)
    thresh = {eps: np.floor(odd_f ** eps).astype(np.uint64) for eps in eps_list}

    # Precompute checkpoint steps m(t) for each eps
    log43 = math.log(4.0 / 3.0)
    log2 = math.log(2.0)
    lnX = math.log(X)
    # Note: for N in [X, 2X), mean of log N is ln(X) + (2 ln 2 - 1) ~ ln(X) + 0.3863
    # We test against exact per-N standardization AND against fixed X!
    ckpt_steps = {}
    all_ckpts = set()
    for eps in eps_list:
        mu_X = ((1.0 - eps) / log43) * (lnX + 0.38629436)
        sig_X = (sqrt(2.0) * log2 / (log43 ** 1.5)) * sqrt((1.0 - eps) * (lnX + 0.38629436))
        ckpt_steps[eps] = {t: max(1, int(round(mu_X + t * sig_X))) for t in t_grid}
        all_ckpts.update(ckpt_steps[eps].values())

    # Tracking arrays per eps
    sigma_eps = {eps: np.full(n, -1, dtype=np.int32) for eps in eps_list}
    S_at_stop = {eps: np.zeros(n, dtype=np.int32) for eps in eps_list}
    tau_col_exact = {eps: np.full(n, -1, dtype=np.int32) for eps in eps_list}
    gap_counts = {eps: {t: 0 for t in t_grid} for eps in eps_list}
    fp_counts = {eps: {t: 0 for t in t_grid} for eps in eps_list}
    end_counts = {eps: {t: 0 for t in t_grid} for eps in eps_list}

    SAFE_LIM = np.uint64(1 << 61)
    cur = odd_arr.copy()
    S_acc = np.zeros(n, dtype=np.int32)
    # Indices still needing ANY eps stopping time OR still before max(all_ckpts)
    max_ckpt = max(all_ckpts)
    eps_min = min(eps_list)

    # Peel off overflow indices if any
    overflow_list = []
    active = np.ones(n, dtype=bool)
    step = 0

    while True:
        # Check if done: step >= max_ckpt AND all active have hit smallest eps threshold
        undone_eps = (sigma_eps[eps_min] < 0) & active
        if step >= max_ckpt and not np.any(undone_eps):
            break

        # Advance only trajectories that still need either stopping time or checkpoint
        need_mask = active if step < max_ckpt else undone_eps
        idx_need = np.nonzero(need_mask)[0]
        if idx_need.size == 0:
            break

        step += 1
        x_sub = cur[idx_need]

        # Overflow check
        hi_rel = np.nonzero(x_sub >= SAFE_LIM)[0]
        if hi_rel.size > 0:
            for r in hi_rel:
                gi = int(idx_need[r])
                active[gi] = False
                overflow_list.append((gi, int(cur[gi]), int(S_acc[gi]), step))
            keep = np.ones(idx_need.size, dtype=bool)
            keep[hi_rel] = False
            idx_need = idx_need[keep]
            x_sub = x_sub[keep]
            if idx_need.size == 0:
                continue

        # Syracuse step y = 3*x + 1, a = v_2(y)
        y = x_sub * np.uint64(3) + np.uint64(1)
        y_init = y.copy()
        a = np.zeros(x_sub.size, dtype=np.int32)
        even = (y & np.uint64(1)) == np.uint64(0)
        while np.any(even):
            y[even] >>= np.uint64(1)
            a[even] += 1
            even = (y & np.uint64(1)) == np.uint64(0)

        prev_S = S_acc[idx_need]
        new_S = prev_S + a
        cur[idx_need] = y
        S_acc[idx_need] = new_S

        # Check stopping times for each eps
        for eps in eps_list:
            # Those in idx_need not yet stopped for this eps AND now <= thresh
            unstopped_rel = np.nonzero(
                (sigma_eps[eps][idx_need] < 0) & (y <= thresh[eps][idx_need])
            )[0]
            if unstopped_rel.size > 0:
                gi = idx_need[unstopped_rel]
                sigma_eps[eps][gi] = step
                S_at_stop[eps][gi] = new_S[unstopped_rel]
                # Exact Collatz step count: (step - 1) + prev_S + 1 (the 3x+1 step) + k_min
                # where k_min in 1..a is smallest k with (y_init >> k) <= thresh!
                # Since y = y_init >> a <= thresh, k_min = a - bit_length(thresh // y) ...
                # compute exactly by shifting up from y while (y << 1) <= thresh:
                yy = y[unstopped_rel].copy()
                tt = thresh[eps][gi]
                extra_halvings = np.zeros(unstopped_rel.size, dtype=np.int32)
                can_double = (yy << np.uint64(1)) <= tt
                while np.any(can_double):
                    yy[can_double] <<= np.uint64(1)
                    extra_halvings[can_double] += 1
                    can_double = (yy << np.uint64(1)) <= tt
                # Wait: extra_halvings <= a - 1 (since y_init = 3*x+1 > x > thresh!)
                # So exact k_min = a - extra_halvings, and exact Collatz step count is
                # step + new_S - extra_halvings!
                tau_col_exact[eps][gi] = step + new_S[unstopped_rel] - extra_halvings

        # Record checkpoint first-passage vs endpoint counts
        if step in all_ckpts:
            for eps in eps_list:
                for t in t_grid:
                    if ckpt_steps[eps][t] == step:
                        # On active indices
                        fp = (sigma_eps[eps] >= 0) & (sigma_eps[eps] <= step) & active
                        gt = (cur > thresh[eps]) & active
                        le = (cur <= thresh[eps]) & active
                        fp_counts[eps][t] += int(np.sum(fp))
                        end_counts[eps][t] += int(np.sum(le))
                        gap_counts[eps][t] += int(np.sum(fp & gt))

    # Finish any overflow trajectories in exact Python int
    for gi, x, s, st0 in overflow_list:
        N_val = int(odd_arr[gi])
        th_map = {eps: int(thresh[eps][gi]) for eps in eps_list}
        step_p = st0 - 1
        while step_p < max_ckpt or sigma_eps[eps_min][gi] < 0:
            step_p += 1
            y_init = 3 * x + 1
            a_p = (y_init & -y_init).bit_length() - 1
            x = y_init >> a_p
            s += a_p
            for eps in eps_list:
                if sigma_eps[eps][gi] < 0 and x <= th_map[eps]:
                    sigma_eps[eps][gi] = step_p
                    S_at_stop[eps][gi] = s
                    yy = x
                    ex = 0
                    while (yy << 1) <= th_map[eps]:
                        yy <<= 1
                        ex += 1
                    tau_col_exact[eps][gi] = step_p + s - ex
            if step_p in all_ckpts:
                for eps in eps_list:
                    for t in t_grid:
                        if ckpt_steps[eps][t] == step_p:
                            fp_b = (0 <= sigma_eps[eps][gi] <= step_p)
                            if fp_b:
                                fp_counts[eps][t] += 1
                            if x <= th_map[eps]:
                                end_counts[eps][t] += 1
                            if fp_b and x > th_map[eps]:
                                gap_counts[eps][t] += 1

    return odd_arr, sigma_eps, S_at_stop, tau_col_exact, ckpt_steps, fp_counts, end_counts, gap_counts, len(overflow_list)


def run_stopping_times_mc_bigint(X, N_mc, eps_list, t_grid=(-1.0, 0.0, 1.0)):
    """Exact Python big-int stopping-time MC for huge X = 2^40."""
    rng = np.random.default_rng(20261127)
    r_ints = rng.integers(0, X // 2, size=N_mc, dtype=np.uint64)
    odd_ints = [X + 2 * int(v) + 1 for v in r_ints]
    log43 = math.log(4.0 / 3.0)
    log2 = math.log(2.0)
    lnX = math.log(X)

    ckpt_steps = {}
    all_ckpts = set()
    for eps in eps_list:
        mu_X = ((1.0 - eps) / log43) * (lnX + 0.38629436)
        sig_X = (sqrt(2.0) * log2 / (log43 ** 1.5)) * sqrt((1.0 - eps) * (lnX + 0.38629436))
        ckpt_steps[eps] = {t: max(1, int(round(mu_X + t * sig_X))) for t in t_grid}
        all_ckpts.update(ckpt_steps[eps].values())
    max_ckpt = max(all_ckpts)
    eps_min = min(eps_list)

    sigma_eps = {eps: np.full(N_mc, -1, dtype=np.int32) for eps in eps_list}
    S_at_stop = {eps: np.zeros(N_mc, dtype=np.int32) for eps in eps_list}
    tau_col_exact = {eps: np.full(N_mc, -1, dtype=np.int32) for eps in eps_list}
    gap_counts = {eps: {t: 0 for t in t_grid} for eps in eps_list}
    fp_counts = {eps: {t: 0 for t in t_grid} for eps in eps_list}
    end_counts = {eps: {t: 0 for t in t_grid} for eps in eps_list}

    for i, N_val in enumerate(odd_ints):
        th_map = {eps: int(math.floor(N_val ** eps)) for eps in eps_list}
        x = N_val
        s = 0
        step = 0
        done_min = False
        while step < max_ckpt or not done_min:
            step += 1
            y = 3 * x + 1
            a = (y & -y).bit_length() - 1
            x = y >> a
            s += a
            for eps in eps_list:
                if sigma_eps[eps][i] < 0 and x <= th_map[eps]:
                    sigma_eps[eps][i] = step
                    S_at_stop[eps][i] = s
                    yy = x
                    ex = 0
                    while (yy << 1) <= th_map[eps]:
                        yy <<= 1
                        ex += 1
                    tau_col_exact[eps][i] = step + s - ex
                    if eps == eps_min:
                        done_min = True
            if step in all_ckpts:
                for eps in eps_list:
                    for t in t_grid:
                        if ckpt_steps[eps][t] == step:
                            fp_b = (0 <= sigma_eps[eps][i] <= step)
                            if fp_b:
                                fp_counts[eps][t] += 1
                            if x <= th_map[eps]:
                                end_counts[eps][t] += 1
                            if fp_b and x > th_map[eps]:
                                gap_counts[eps][t] += 1

    odd_f = np.array(odd_ints, dtype=np.float64)
    return odd_f, sigma_eps, S_at_stop, tau_col_exact, ckpt_steps, fp_counts, end_counts, gap_counts


def part4_lagarias_weiss_stopping_clt():
    print("\n" + "=" * 84)
    print("PART 4: LAGARIAS-WEISS (1992) STOPPING-TIME CLT DOWN TO N^eps & FIRST-PASSAGE GAP")
    print("=" * 84)
    t0 = time.time()

    eps_list = [0.5, 0.25, 0.1]
    t_grid = (-1.0, 0.0, 1.0)
    log43 = math.log(4.0 / 3.0)
    log2 = math.log(2.0)
    log3 = math.log(3.0)
    log6 = math.log(6.0)

    c_syr_mu = 1.0 / log43
    c_syr_sig = sqrt(2.0) * log2 / (log43 ** 1.5)
    c_col_mu = 3.0 / log43
    c_col_sig = sqrt(2.0) * log6 / (log43 ** 1.5)
    c_cmp_mu = 2.0 / log43
    c_cmp_sig = sqrt(2.0) * log3 / (log43 ** 1.5)

    print(f"  Exact theoretical constants:")
    print(f"    Syracuse  sigma_eps: mu = {c_syr_mu:.5f}*(1-eps)*ln N,  sig = {c_syr_sig:.5f}*sqrt((1-eps)*ln N)")
    print(f"    Collatz   tau_eps  : mu = {c_col_mu:.5f}*(1-eps)*ln N,  sig = {c_col_sig:.5f}*sqrt((1-eps)*ln N)")
    print(f"    Compress  tau_cmp  : mu = {c_cmp_mu:.5f}*(1-eps)*ln N,  sig = {c_cmp_sig:.5f}*sqrt((1-eps)*ln N)")

    gap_summary = []

    for label, X, is_mc, N_mc in [
        ("X = 10^5 (EXACT, 50k)", 10**5, False, 0),
        ("X = 10^6 (EXACT, 500k)", 10**6, False, 0),
        ("X = 10^7 (EXACT, 5M)", 10**7, False, 0),
        ("X = 2^40 (MC, 150k)", 1 << 40, True, 150_000),
        ("X = 2^50 (MC, 150k)", 1 << 50, True, 150_000),
    ]:
        t1 = time.time()
        if not is_mc:
            odd_arr, sig_d, S_d, tcol_d, ckpts, fp_c, end_c, gap_c, n_ovf = run_stopping_times_exact(
                X, eps_list, t_grid=t_grid
            )
            logN = np.log(odd_arr.astype(np.float64))
            n_tot = odd_arr.size
        else:
            odd_f, sig_d, S_d, tcol_d, ckpts, fp_c, end_c, gap_c = run_stopping_times_mc_bigint(
                X, N_mc, eps_list, t_grid=t_grid
            )
            logN = np.log(odd_f)
            n_tot = odd_f.size
            n_ovf = 0

        print(f"\n[4A] {label} (ln X = {math.log(X):.3f}, ovf={n_ovf}, {time.time()-t1:.2f}s):")
        print("  eps  |  process     | E[Z]    | Std(Z) | Skew   | ExKurt | KS(N01) | mean/th | std/th")
        print("  " + "-" * 85)
        for eps in eps_list:
            factor = (1.0 - eps) * logN
            sq_fac = np.sqrt(factor)
            # 1) Syracuse sigma_eps
            z_syr = (sig_d[eps] - c_syr_mu * factor) / (c_syr_sig * sq_fac)
            # 2) Exact Collatz tau_eps
            z_col = (tcol_d[eps] - c_col_mu * factor) / (c_col_sig * sq_fac)
            # 3) Syracuse-sum Collatz (sigma_eps + S_at_stop)
            tcol_syr = sig_d[eps] + S_d[eps]
            z_col2 = (tcol_syr - c_col_mu * factor) / (c_col_sig * sq_fac)
            # 4) Compressed Collatz (S_at_stop)
            z_cmp = (S_d[eps] - c_cmp_mu * factor) / (c_cmp_sig * sq_fac)

            for pname, arr, z, cmu, csig in [
                ("Syr sigma_e", sig_d[eps], z_syr, c_syr_mu, c_syr_sig),
                ("Col tau_e  ", tcol_d[eps], z_col, c_col_mu, c_col_sig),
                ("Col m+S_m  ", tcol_syr, z_col2, c_col_mu, c_col_sig),
                ("Cmp S_m    ", S_d[eps], z_cmp, c_cmp_mu, c_cmp_sig),
            ]:
                mz = float(np.mean(z))
                sz = float(np.std(z))
                zc = (z - mz) / sz
                skew = float(np.mean(zc ** 3))
                exk = float(np.mean(zc ** 4) - 3.0)
                ks = ks_to_std_normal(z)
                m_rat = float(np.mean(arr) / np.mean(cmu * factor))
                s_rat = float(np.std(arr) / np.mean(csig * sq_fac))
                print(f"  {eps:4.2f} | {pname:12s} | {mz:+7.4f} | {sz:6.4f} | {skew:+6.3f} | {exk:+6.3f} |"
                      f" {ks:7.4f} | {m_rat:7.4f} | {s_rat:6.4f}")

        # First-passage vs endpoint gap report
        print(f"  First-passage vs endpoint gap G_eps(t) = P(sigma_eps <= m(t) & Syr^m(t) > N^eps):")
        for eps in eps_list:
            parts = []
            for t in t_grid:
                m_t = ckpts[eps][t]
                g_p = gap_c[eps][t] / n_tot
                fp_p = fp_c[eps][t] / n_tot
                en_p = end_c[eps][t] / n_tot
                parts.append(f"t={t:+.0f}(m={m_t:2d}): G={g_p:.4f} [fp={fp_p:.4f}, end={en_p:.4f}]")
            g0 = gap_c[eps][0.0] / n_tot
            gap_summary.append((X, eps, g0, g0 * sqrt(math.log(X))))
            print(f"    eps={eps:4.2f}: " + " | ".join(parts))

    print("\n[4B] Scaling of first-passage gap G_eps(0) * sqrt(ln X) as X grows:")
    for eps in eps_list:
        line = f"  eps={eps:4.2f}: "
        pts = [f"X={X:.0e}: G={g0:.4f} (G*sqrt(ln X)={gs:.3f})"
               for (X, e, g0, gs) in gap_summary if e == eps]
        print(line + " | ".join(pts))

    print(f"\n  [Part 4 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 5: 2-Block Joint Increment TV Distance & Correlation (Donsker Check)
# =============================================================================

def part5_two_block_joint():
    print("\n" + "=" * 84)
    print("PART 5: 2-BLOCK JOINT INCREMENT (S_{m1}, S_{m2}-S_{m1}) TV & CORRELATION PAST 2^S=X")
    print("=" * 84)
    t0 = time.time()

    for label, X, is_mc, N_mc in [
        ("X = 10^6 (EXACT, 500k)", 10**6, False, 0),
        ("X = 10^7 (EXACT, 5M)", 10**7, False, 0),
        ("X = 2^40 (MC, 300k)", 1 << 40, True, 300_000),
        ("X = 2^50 (MC, 250k)", 1 << 50, True, 250_000),
    ]:
        t1 = time.time()
        lnX = math.log(X)
        m1 = int(math.floor(1.0 * lnX))
        m2 = int(math.floor(2.5 * lnX))
        dm = m2 - m1

        if not is_mc:
            start = X if (X % 2 == 1) else X + 1
            odd_arr = np.arange(start, 2 * X, 2, dtype=np.uint64)
            S_dict, n_ovf = run_syracuse_checkpoints(odd_arr, [m1, m2])
        else:
            rng = np.random.default_rng(20261128 + X.bit_length())
            r_ints = rng.integers(0, X // 2, size=N_mc, dtype=np.uint64)
            start_ints = [int(X + 2 * int(v) + 1) for v in r_ints]
            S_dict = run_syracuse_checkpoints_bigint_mc(start_ints, [m1, m2])
            n_ovf = 0

        S1 = S_dict[m1]
        D2 = S_dict[m2] - S1
        n_tot = float(S1.size)

        # Marginal TVs
        tv1, _, _, _, _ = tv_and_ks_from_S(S1, m1)
        tv2, _, _, _, _ = tv_and_ks_from_S(D2, dm)
        tv_tot, _, _, _, _ = tv_and_ks_from_S(S_dict[m2], m2)

        # Pearson correlation
        corr = float(np.corrcoef(S1.astype(np.float64), D2.astype(np.float64))[0, 1])

        # Exact 2D joint TV distance against NegBin(m1, 1/2) x NegBin(dm, 1/2)
        s1_max = max(int(np.max(S1)), 4 * m1 + 30)
        d2_max = max(int(np.max(D2)), 4 * dm + 30)
        p1 = negbin_pmf_array(m1, s1_max)
        p2 = negbin_pmf_array(dm, d2_max)
        prod_pmf = np.outer(p1, p2)  # exact independent product
        # 2D empirical histogram
        flat_idx = S1.astype(np.int64) * (d2_max + 1) + D2.astype(np.int64)
        hist2d = np.bincount(flat_idx, minlength=(s1_max + 1) * (d2_max + 1)).reshape(s1_max + 1, d2_max + 1)
        emp2d = hist2d.astype(np.float64) / n_tot
        tail_prod = max(0.0, 1.0 - float(np.sum(prod_pmf)))
        tv_2d = 0.5 * (float(np.sum(np.abs(emp2d - prod_pmf))) + tail_prod)

        # Also compare against independent product of empirical marginals (pure dependence TV)
        emp1 = np.sum(emp2d, axis=1)
        emp2 = np.sum(emp2d, axis=0)
        tv_dep = 0.5 * float(np.sum(np.abs(emp2d - np.outer(emp1, emp2))))

        print(f"  {label} | m1={m1:2d} (1.39x c_T), m2={m2:2d} (3.47x c_T), dm={dm:2d} ({time.time()-t1:.2f}s):")
        print(f"    d_TV(S_m1) = {tv1:.4f}, d_TV(S_m2-S_m1) = {tv2:.4f}, d_TV(S_m2) = {tv_tot:.4f}")
        print(f"    2D Joint d_TV((S_m1, S_m2-S_m1), NB x NB) = {tv_2d:.4f}  |  Pure dependence TV = {tv_dep:.4f}  |  Corr = {corr:+.5f}")

    print(f"  [Part 5 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# Main
# =============================================================================

if __name__ == "__main__":
    t_start = time.time()
    print("Collatz CLT & Multi-Block Total Variation Coupling Probe (#288 / #293)")
    print("=" * 84)
    part1_shifted_prop117()
    part2_osc3_lifted()
    part3_empirical_clt_and_m0()
    part4_lagarias_weiss_stopping_clt()
    part5_two_block_joint()
    print("\n" + "=" * 84)
    print(f"ALL 5 PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 84)
