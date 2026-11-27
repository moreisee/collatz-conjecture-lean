#!/usr/bin/env python3
"""
collatz_donsker_probe.py
========================
Comprehensive empirical stress-test for the Collatz Donsker Invariance Principle (#379):
  B_X(t; N) := (log S^{floor(t log X)}(N) - log N + floor(t log X) log(4/3)) / (sqrt(2) log 2 * sqrt(log X))
  (and exact word counterpart B_X^{word}(t; N) := (2 j - S_j(N)) / sqrt(2 log X)).

Four parts across X in {10^6, 10^7, 2^40, 2^50} and c in {1.0, 2.0, 2.5, 3.0} (< 1/log(4/3) = 3.4761):
  [P1] K = 3, 4 finite-dimensional Brownian increment joint CDF & independence vs prod Phi(a_r).
  [P2] Exact empirical CDF of BOTH max B_X / sqrt(c) AND -min B_X / sqrt(c) vs 2*Phi(z) - 1
       (plus 2-sided sup |B_X| / sqrt(c) vs Brownian sup-|W| law), KS distances vs X, 1-hitting rate,
       and exact O(1/sqrt(log X)) asymmetric discrete overshoot shifts!
  [P3] Empirical modulus of continuity P(omega_X(c/K) > delta) across K = 4, 8, 16, 32, PLUS
       exact verification of the Single-Half-Line Lindeberg Swap (1-sided AND 2-sided),
       exact Lindeberg telescope error via discrete convolution, and Andre's reflection bijection!
  [P4] Compressed Collatz (T^m, sigma_T = (1/2) log 3) and Standard Collatz (C^m, sigma_C = sqrt(2/27) log 6)
       detrended running max / min vs 2*Phi(z) - 1 (and 2-sided sup |B|).
"""

import math
import time
import numpy as np
from scipy.special import erf

LOG2 = math.log(2.0)
LOG3 = math.log(3.0)
LOG43 = math.log(4.0 / 3.0)
LOG6 = math.log(6.0)
SQRT2 = math.sqrt(2.0)
SQRT_2_PI = math.sqrt(2.0 / math.pi)


def norm_cdf(x):
    return 0.5 * (1.0 + erf(np.asarray(x, dtype=np.float64) / SQRT2))


def half_normal_cdf(z):
    z = np.asarray(z, dtype=np.float64)
    return np.where(z <= 0.0, 0.0, erf(z / SQRT2))


def brownian_sup_abs_cdf(z):
    """Exact CDF P(sup_{0 <= t <= 1} |W(t)| <= z) = (4/pi) sum_{m=0}^inf (-1)^m/(2m+1) exp(-(2m+1)^2 pi^2 / (8 z^2))."""
    z = np.asarray(z, dtype=np.float64)
    out = np.zeros_like(z)
    pos = z > 1e-6
    zp = z[pos]
    acc = np.zeros_like(zp)
    for m in range(40):
        k = 2 * m + 1
        term = ((-1.0) ** m / k) * np.exp(-(k * k * math.pi * math.pi) / (8.0 * zp * zp))
        acc += term
    out[pos] = np.clip((4.0 / math.pi) * acc, 0.0, 1.0)
    return out


def ks_distance(samples, cdf_fn):
    s = np.sort(samples)
    n = s.size
    ecdf_hi = np.arange(1, n + 1, dtype=np.float64) / n
    ecdf_lo = np.arange(0, n, dtype=np.float64) / n
    fcdf = cdf_fn(s)
    return float(max(np.max(np.abs(ecdf_hi - fcdf)), np.max(np.abs(ecdf_lo - fcdf))))


def simulate_syracuse_paths(X, n_samples, m_steps, seed=12345):
    """
    Exact simulation of n_samples uniform random odd integers N in [1, X] for m_steps Syracuse steps.
    Uses fast uint64 NumPy with exact Python big-int fallback for any trajectory that ever approaches 2^61.
    Returns:
      log_ratios: (n_samples, m_steps + 1) float64 array of log(S^j(N)) - log(N)
      cum_v2    : (n_samples, m_steps + 1) int32 array of S_j(N) = sum_{i=1}^j v_2(3 S^{i-1}(N) + 1)
      hit1_step : (n_samples,) int32 array of first j <= m_steps with S^j(N) == 1 (or m_steps + 1 if never)
    """
    rng = np.random.default_rng(seed)
    n_odd = (X + 1) // 2  # odd integers 1, 3, ..., 2*n_odd - 1 <= X
    # Draw uniform odd integers in [1, X]
    k_idx = rng.integers(0, n_odd, size=n_samples, dtype=np.int64)
    N0 = (2 * k_idx + 1).astype(np.uint64)

    log_N0 = np.log(N0.astype(np.float64))
    log_ratios = np.zeros((n_samples, m_steps + 1), dtype=np.float64)
    cum_v2 = np.zeros((n_samples, m_steps + 1), dtype=np.int32)
    hit1_step = np.full(n_samples, m_steps + 1, dtype=np.int32)
    hit1_step[N0 == 1] = 0

    cur = N0.copy()
    overflow_mask = np.zeros(n_samples, dtype=bool)
    big_cur = {}  # idx -> python int
    SAFE_LIMIT = np.uint64(1 << 61)

    for j in range(1, m_steps + 1):
        # Detect any fast-lane element approaching uint64 overflow
        newly_big = (~overflow_mask) & (cur >= SAFE_LIMIT)
        if np.any(newly_big):
            for idx in np.nonzero(newly_big)[0]:
                big_cur[int(idx)] = int(cur[idx])
                overflow_mask[idx] = True
                cur[idx] = np.uint64(1)  # dummy safe value in fast lane

        # Fast uint64 vectorized Syracuse step: u = 3*cur + 1, strip 2s
        u = cur * np.uint64(3) + np.uint64(1)
        # Count trailing zeros vectorized via lowbit trick (u & -u) -> float64 exponent!
        lowbit = u & (~u + np.uint64(1))
        # Exact ctz via bit_length of lowbit - 1 using log2 on exact power of 2 (exact up to 2^52; handle >= 2^52 cleanly)
        # Even cleaner & 100% exact for all 64-bit uint64: loop while even (mean 2 iterations, max ~60)!
        v2 = np.zeros(n_samples, dtype=np.int32)
        tmp = u
        while True:
            ev = (tmp & np.uint64(1)) == 0
            if not np.any(ev):
                break
            v2 += ev
            tmp = np.where(ev, tmp >> np.uint64(1), tmp)
        cur = tmp

        # Handle big-int fallback elements exactly
        if big_cur:
            for idx, val in list(big_cur.items()):
                u_py = 3 * val + 1
                tz = (u_py & -u_py).bit_length() - 1
                val_new = u_py >> tz
                big_cur[idx] = val_new
                v2[idx] = tz
                log_ratios[idx, j] = math.log(val_new) - log_N0[idx]
                if val_new == 1 and hit1_step[idx] > j:
                    hit1_step[idx] = j

        cum_v2[:, j] = cum_v2[:, j - 1] + v2
        fast = ~overflow_mask
        log_ratios[fast, j] = np.log(cur[fast].astype(np.float64)) - log_N0[fast]
        just_hit = fast & (cur == 1) & (hit1_step > j)
        hit1_step[just_hit] = j

    return log_ratios, cum_v2, hit1_step


def part1_and_part2_syracuse():
    print("=" * 100)
    print("PARTS 1 & 2: FINITE-DIMENSIONAL BROWNIAN INCREMENTS & RUNNING MAX/MIN HALF-NORMAL LAW (SYRACUSE)")
    print("=" * 100)
    t0 = time.time()

    Xs = [
        ("10^6", 10 ** 6),
        ("10^7", 10 ** 7),
        ("2^40", 1 << 40),
        ("2^50", 1 << 50),
    ]
    cs = [1.0, 2.0, 2.5, 3.0]
    N_SAMP = 80000

    # Cache simulated trajectories at max c = 3.0 for each X so we reuse them cleanly across Parts 1, 2, 3!
    cache = {}
    for lbl, X in Xs:
        logX = math.log(X)
        m_max = int(math.floor(3.0 * logX))
        lr, cv, h1 = simulate_syracuse_paths(X, N_SAMP, m_max, seed=2026 + len(cache) * 97)
        cache[lbl] = (X, logX, lr, cv, h1)

    # [P1] Finite-dimensional increments K = 3 and K = 4
    print(f"\n[P1] K = 3 & K = 4 Finite-Dimensional Brownian Increment Joint CDF vs prod Phi(a_r) (N = {N_SAMP:,}):")
    test_pts_3 = [
        (0.0, 0.0, 0.0),
        (1.0, 1.0, 1.0),
        (-0.5, 0.5, 1.0),
        (0.5, -0.5, 0.5),
    ]
    test_pts_4 = [
        (0.0, 0.0, 0.0, 0.0),
        (1.0, 1.0, 1.0, 1.0),
        (0.5, -0.5, 0.5, -0.5),
        (-0.3, 0.7, -0.7, 0.3),
    ]
    for c in [1.0, 2.0, 2.5, 3.0]:
        print(f"\n  --- c = {c:.1f} (critical horizon 1/log(4/3) = {1.0/LOG43:.4f}) ---")
        print("    X     |  m  | hit1%  | K=3 max|CDF-prodPhi| | K=3 max|Corr| | K=4 max|CDF-prodPhi| | K=4 max|Corr| | K=4 word max|CDF|")
        for lbl, X in Xs:
            _, logX, lr, cv, h1 = cache[lbl]
            m = int(math.floor(c * logX))
            hit_pct = 100.0 * float(np.mean(h1 <= m))
            denom_log = SQRT2 * LOG2 * math.sqrt(logX)
            denom_w = math.sqrt(2.0 * logX)

            # Build normalized process B_X at j = 0..m
            j_idx = np.arange(m + 1, dtype=np.float64)
            B_log = (lr[:, :m + 1] + j_idx[None, :] * LOG43) / denom_log
            B_w = (2.0 * j_idx[None, :] - cv[:, :m + 1]) / denom_w

            def check_fin_dim(B_proc, K, pts):
                ts = [int(round(r * m / K)) for r in range(K + 1)]
                # Exact step sizes m_r = ts[r] - ts[r-1] => exact increment variance is m_r / logX
                inc = []
                for r in range(K):
                    dt = (ts[r + 1] - ts[r]) / logX
                    inc.append((B_proc[:, ts[r + 1]] - B_proc[:, ts[r]]) / math.sqrt(dt))
                Z = np.stack(inc, axis=1)  # (N, K)
                max_err = 0.0
                for a in pts:
                    emp = float(np.mean(np.all(Z <= np.array(a)[None, :], axis=1)))
                    thy = float(np.prod(norm_cdf(a)))
                    max_err = max(max_err, abs(emp - thy))
                corr = np.corrcoef(Z, rowvar=False)
                np.fill_diagonal(corr, 0.0)
                max_corr = float(np.max(np.abs(corr)))
                return max_err, max_corr

            e3, r3 = check_fin_dim(B_log, 3, test_pts_3)
            e4, r4 = check_fin_dim(B_log, 4, test_pts_4)
            e4w, _ = check_fin_dim(B_w, 4, test_pts_4)
            print(f"    {lbl:5s} | {m:3d} | {hit_pct:5.2f}% |       {e3:10.5f}     |    {r3:8.5f}   |       {e4:10.5f}     |    {r4:8.5f}   |      {e4w:10.5f}")

    # [P2] Exact Running Max & Running Min vs 2*Phi(z) - 1, + 2-sided sup |B|, + Overshoot shift!
    print(f"\n[P2] Running Max & Running Min vs 2*Phi(z) - 1 + 2-Sided sup|B_X| + Asymmetric Overshoot Shift (N = {N_SAMP:,}):")
    print(f"     Theoretical E[max W] = E[-min W] = sqrt(2/pi) = {SQRT_2_PI:.6f}")
    for c in cs:
        print(f"\n  --- c = {c:.1f} ---")
        print("    X     |  m  | hit1%  | KS(max log) | KS(-min log) | KS(max wrd) | KS(-min wrd) | KS(sup|B|) | sqrt(m)*shift(+) | sqrt(m)*shift(-)")
        for lbl, X in Xs:
            _, logX, lr, cv, h1 = cache[lbl]
            m = int(math.floor(c * logX))
            hit_pct = 100.0 * float(np.mean(h1 <= m))
            # Scale by exact sqrt(m) = sqrt(floor(c log X)) (equivalent to sqrt(c log X) up to O(1/m))
            j_idx = np.arange(m + 1, dtype=np.float64)
            B_log_norm = (lr[:, :m + 1] + j_idx[None, :] * LOG43) / (SQRT2 * LOG2 * math.sqrt(m))
            B_w_norm = (2.0 * j_idx[None, :] - cv[:, :m + 1]) / math.sqrt(2.0 * m)

            max_l = np.max(B_log_norm, axis=1)
            min_l = -np.min(B_log_norm, axis=1)
            abs_l = np.max(np.abs(B_log_norm), axis=1)
            max_w = np.max(B_w_norm, axis=1)
            min_w = -np.min(B_w_norm, axis=1)

            ks_ml = ks_distance(max_l, half_normal_cdf)
            ks_nl = ks_distance(min_l, half_normal_cdf)
            ks_mw = ks_distance(max_w, half_normal_cdf)
            ks_nw = ks_distance(min_w, half_normal_cdf)
            ks_ab = ks_distance(abs_l, brownian_sup_abs_cdf)
            sh_p = math.sqrt(m) * (SQRT_2_PI - float(np.mean(max_w)))
            sh_m = math.sqrt(m) * (SQRT_2_PI - float(np.mean(min_w)))
            print(f"    {lbl:5s} | {m:3d} | {hit_pct:5.2f}% |   {ks_ml:8.5f}  |    {ks_nl:8.5f}  |   {ks_mw:8.5f}  |    {ks_nw:8.5f}  |   {ks_ab:8.5f} |      {sh_p:+8.4f}    |      {sh_m:+8.4f}")

    # Print exact CDF table at X = 2^50, c = 2.0 across z in {0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 2.0, 2.5}
    _, logX, lr, cv, _ = cache["2^50"]
    m = int(math.floor(2.0 * logX))
    j_idx = np.arange(m + 1, dtype=np.float64)
    B_log_norm = (lr[:, :m + 1] + j_idx[None, :] * LOG43) / (SQRT2 * LOG2 * math.sqrt(m))
    max_l = np.max(B_log_norm, axis=1)
    min_l = -np.min(B_log_norm, axis=1)
    abs_l = np.max(np.abs(B_log_norm), axis=1)
    print(f"\n  Exact CDF comparison at X = 2^50, c = 2.0 (m = {m} Syracuse steps, N = {N_SAMP:,}):")
    print("      z   | P(max<=z) | P(-min<=z) | 2Phi(z)-1 | err(+)  | err(-)  | P(sup|B|<=z) | Theory sup|W|")
    for z in [0.25, 0.50, 0.75, 1.00, 1.25, 1.50, 2.00, 2.50]:
        pm = float(np.mean(max_l <= z))
        pn = float(np.mean(min_l <= z))
        th = float(half_normal_cdf(z))
        pa = float(np.mean(abs_l <= z))
        tha = float(brownian_sup_abs_cdf(z))
        print(f"    {z:5.2f} |  {pm:7.4f}  |   {pn:7.4f}  |  {th:7.4f}  | {pm-th:+7.4f} | {pn-th:+7.4f} |    {pa:7.4f}   |    {tha:7.4f}")

    print(f"\n  [Parts 1 & 2 elapsed: {time.time() - t0:.2f}s]")
    return cache


def part3_modulus_and_lindeberg(cache):
    print("\n" + "=" * 100)
    print("PART 3: EMPIRICAL MODULUS OF CONTINUITY & SINGLE-HALF-LINE LINDEBERG SWAP + ANDRE REFLECTION")
    print("=" * 100)
    t0 = time.time()

    # [P3A] Empirical modulus of continuity P(omega_X(c/K) > delta) across K = 4, 8, 16, 32 at X = 2^40, 2^50 (c = 2.0)
    print("\n[P3A] Empirical Modulus of Continuity P(max_{|i-j|<=floor(m/K)} |B(i)-B(j)|/sqrt(c) > delta) at c = 2.0:")
    deltas = [0.50, 0.75, 1.00, 1.25]
    for lbl in ["2^40", "2^50"]:
        _, logX, lr, _, _ = cache[lbl]
        m = int(math.floor(2.0 * logX))
        j_idx = np.arange(m + 1, dtype=np.float64)
        B = (lr[:, :m + 1] + j_idx[None, :] * LOG43) / (SQRT2 * LOG2 * math.sqrt(m))
        print(f"\n  --- X = {lbl} (m = {m}) ---")
        print("     K | win=floor(m/K) | E[omega] | P(w > 0.50) | P(w > 0.75) | P(w > 1.00) | P(w > 1.25)")
        for K in [4, 8, 16, 32]:
            win = max(1, m // K)
            # Exact max_{|i-j| <= win} |B[:, i] - B[:, j]| over all i, j in [0, m]:
            # Equals max_{start = 0..m-win} (max(B[:, start:start+win+1]) - min(B[:, start:start+win+1]))!
            om = np.zeros(B.shape[0], dtype=np.float64)
            for st in range(0, m - win + 1):
                sl = B[:, st:st + win + 1]
                span = np.max(sl, axis=1) - np.min(sl, axis=1)
                om = np.maximum(om, span)
            probs = [float(np.mean(om > d)) for d in deltas]
            print(f"    {K:2d} |       {win:3d}      |  {float(np.mean(om)):6.4f}  |   {probs[0]:8.5f}  |   {probs[1]:8.5f}  |   {probs[2]:8.5f}  |   {probs[3]:8.5f}")

    # [P3B] Exact verification of Single-Half-Line Lindeberg Swap (1-sided AND 2-sided) + Exact Convolution Telescope!
    print("\n[P3B] Single-Half-Line Lindeberg Swap Verification (1-Sided max <= z & 2-Sided max |S| <= z):")
    rng = np.random.default_rng(999)
    # 1. Verify exact algebraic equivalence on 100,000 random draws in R^8!
    K_chk = 8
    Z = rng.normal(0.0, 1.0, size=(100000, K_chk))
    S = np.cumsum(Z, axis=1)
    z_thr = 2.0
    ev_1s = np.all(S <= z_thr, axis=1)
    ev_2s = np.all(np.abs(S) <= z_thr, axis=1)
    mism_1s = 0
    mism_2s = 0
    for r in range(K_chk):
        # S_j for j < r do not depend on Z_r
        pre_ok_1s = np.ones(Z.shape[0], dtype=bool) if r == 0 else np.all(S[:, :r] <= z_thr, axis=1)
        pre_ok_2s = np.ones(Z.shape[0], dtype=bool) if r == 0 else np.all(np.abs(S[:, :r]) <= z_thr, axis=1)
        # For j >= r, S_j = Z_r + (S_j - Z_r)
        S_without_r = S[:, r:] - Z[:, r:r + 1]
        u_r = np.min(z_thr - S_without_r, axis=1)
        l_r = np.max(-z_thr - S_without_r, axis=1)
        lhs_1s = pre_ok_1s & (Z[:, r] <= u_r)
        lhs_2s = pre_ok_2s & (Z[:, r] >= l_r) & (Z[:, r] <= u_r)
        mism_1s += int(np.sum(lhs_1s != ev_1s))
        mism_2s += int(np.sum(lhs_2s != ev_2s))
    print(f"  Exact algebraic identity verified over 100,000 draws x K={K_chk} coordinates:")
    print(f"    1-sided {{max S_j <= z}} <=> pre_ok & (Z_r <= u_r(Z_{{-r}})): mismatches = {mism_1s}")
    print(f"    2-sided {{max |S_j| <= z}} <=> pre_ok & (l_r <= Z_r <= u_r): mismatches = {mism_2s}")

    # 2. Exact discrete-distribution Lindeberg swap error: NB(dm) (2*dm - S_{dm}) / sqrt(2*K*dm) vs Bin(L, 1/2) (2*W - L) / sqrt(K*L)!
    # Compute EXACT 1D KS distance between standardized NB(dm) and standardized Bin(L, 1/2) + Monte Carlo multi-step swap!
    print("\n  Exact 1D coordinate swap error d_KS(NB(dm), Bin(L, 1/2)) and K-step Lindeberg telescope (K = 4, 8, 16):")
    for K, dm, L in [(4, 25, 50), (8, 25, 50), (8, 50, 100), (16, 50, 100)]:
        # Exact PMF of X = 2*dm - Sum_{i=1}^{dm} Geom(1/2) via FFT/convolution (step = 1 - Geom0(1/2))
        # Note Geom(1/2) on {1,2,...}: 2 - a = 1 - G0 where G0 ~ Geom0(1/2) on {0,1,2,...}
        # Sum of dm i.i.d. G0 has exact Negative Binomial PMF P(T = k) = C(k + dm - 1, k) * 2^{-(k + dm)}
        k_max = int(dm + 12 * math.sqrt(2 * dm)) + 50
        ks = np.arange(k_max, dtype=np.int64)
        # Compute log-pmf cleanly using lgamma
        from scipy.special import gammaln
        log_p_nb = gammaln(ks + dm) - gammaln(ks + 1) - gammaln(dm) - (ks + dm) * LOG2
        p_nb = np.exp(log_p_nb)
        # Standardized values x_nb = (dm - ks) / sqrt(2 * dm) (descending in ks -> flip to ascending)
        x_nb = (dm - ks[::-1]) / math.sqrt(2.0 * dm)
        p_nb = p_nb[::-1]
        cdf_nb = np.cumsum(p_nb)

        # Exact PMF of Bin(L, 1/2): (2*w - L) / sqrt(L)
        ws = np.arange(L + 1, dtype=np.int64)
        log_p_bin = gammaln(L + 1) - gammaln(ws + 1) - gammaln(L - ws + 1) - L * LOG2
        p_bin = np.exp(log_p_bin)
        x_bin = (2.0 * ws - L) / math.sqrt(float(L))
        cdf_bin = np.cumsum(p_bin)

        # Exact 1D KS(NB, Bin) = sup_x |F_NB(x) - F_Bin(x)| over union of jump points!
        grid = np.unique(np.concatenate([x_nb, x_bin]))
        f_nb = np.interp(grid, x_nb, cdf_nb, left=0.0, right=1.0)
        # Use exact right-continuous step CDF via searchsorted!
        idx_nb = np.searchsorted(x_nb, grid, side="right") - 1
        F_nb_ex = np.where(idx_nb >= 0, cdf_nb[np.maximum(idx_nb, 0)], 0.0)
        idx_bn = np.searchsorted(x_bin, grid, side="right") - 1
        F_bn_ex = np.where(idx_bn >= 0, cdf_bin[np.maximum(idx_bn, 0)], 0.0)
        d_ks_1d = float(np.max(np.abs(F_nb_ex - F_bn_ex)))

        # Also check exact K-step max difference at z = 1.0 via 200k paired Monte Carlo
        N_mc = 200000
        g_nb = (dm - rng.negative_binomial(dm, 0.5, size=(N_mc, K))) / math.sqrt(2.0 * K * dm)
        g_bn = (2.0 * rng.binomial(L, 0.5, size=(N_mc, K)) - L) / math.sqrt(float(K * L))
        p_max_nb = float(np.mean(np.max(np.cumsum(g_nb, axis=1), axis=1) <= 1.0))
        p_max_bn = float(np.mean(np.max(np.cumsum(g_bn, axis=1), axis=1) <= 1.0))
        p_min_nb = float(np.mean(-np.min(np.cumsum(g_nb, axis=1), axis=1) <= 1.0))
        p_min_bn = float(np.mean(-np.min(np.cumsum(g_bn, axis=1), axis=1) <= 1.0))
        print(f"    K={K:2d}, dm={dm:2d}, L={L:3d}: exact 1D KS={d_ks_1d:.5f} (K*KS={K*d_ks_1d:.4f}) | "
              f"actual |P_NB(max<=1)-P_Bin(max<=1)|={abs(p_max_nb-p_max_bn):.5f}, "
              f"|P_NB(-min<=1)-P_Bin(-min<=1)|={abs(p_min_nb-p_min_bn):.5f}")

    # 3. Exact verification of Andre's discrete reflection bijection on Fin N -> Bool (N = 16, exact 2^16 = 65,536 paths!)
    N_an = 16
    paths = ((np.arange(1 << N_an, dtype=np.uint32)[:, None] >> np.arange(N_an, dtype=np.uint32)[None, :]) & 1).astype(np.int8)
    steps = 2 * paths - 1
    W = np.concatenate([np.zeros((1 << N_an, 1), dtype=np.int16), np.cumsum(steps, axis=1, dtype=np.int16)], axis=1)
    M_an = np.max(W, axis=1)
    W_end = W[:, -1]
    andre_ok = True
    for h in range(1, N_an + 1):
        lhs = int(np.sum(M_an >= h))
        rhs = 2 * int(np.sum(W_end >= h)) - int(np.sum(W_end == h))
        if lhs != rhs:
            andre_ok = False
    print(f"  Andre's exact reflection bijection on ALL 2^{N_an} = {1<<N_an:,} paths (all h = 1..{N_an}): EXACT MATCH = {andre_ok}!")
    print(f"\n  [Part 3 elapsed: {time.time() - t0:.2f}s]")


def part4_compressed_and_standard_collatz():
    print("\n" + "=" * 100)
    print("PART 4: COMPRESSED (T^m) & STANDARD (C^m) COLLATZ DETRENDED RUNNING MAX / MIN vs 2*Phi(z) - 1")
    print("=" * 100)
    t0 = time.time()

    Xs = [("10^7", 10 ** 7), ("2^40", 1 << 40), ("2^50", 1 << 50)]
    N_SAMP = 60000
    # Use c_S = 2.0 equivalent decay depth: c_T = 4.0 (< 2/log(4/3) = 6.952), c_C = 6.0 (< 3/log(4/3) = 10.428)
    c_T = 4.0
    c_C = 6.0
    SIGMA_T = 0.5 * LOG3
    MU_T = 0.5 * LOG43
    SIGMA_C = math.sqrt(2.0 / 27.0) * LOG6
    MU_C = LOG43 / 3.0

    SAFE_LIMIT = np.uint64(1 << 61)

    print(f"\n  Compressed Collatz T^m (c_T = {c_T:.1f} < 2/log(4/3) = {2/LOG43:.3f}, drift = -(1/2)log(4/3), sigma_T = (1/2)log 3):")
    print("    X     |  m_T | KS(max T) | KS(-min T) | KS(sup|T|) | E[max]  | E[-min] | sqrt(m_T)*shift(+) | sqrt(m_T)*shift(-)")
    for idx_x, (lbl, X) in enumerate(Xs):
        rng = np.random.default_rng(4000 + idx_x)
        logX = math.log(X)
        m_T = int(math.floor(c_T * logX))
        N0 = rng.integers(1, X + 1, size=N_SAMP, dtype=np.int64).astype(np.uint64)
        log_N0 = np.log(N0.astype(np.float64))
        cur = N0.copy()
        ov = np.zeros(N_SAMP, dtype=bool)
        big_cur = {}
        max_B = np.zeros(N_SAMP, dtype=np.float64)
        min_B = np.zeros(N_SAMP, dtype=np.float64)
        denom = SIGMA_T * math.sqrt(m_T)
        for j in range(1, m_T + 1):
            nb = (~ov) & (cur >= SAFE_LIMIT)
            if np.any(nb):
                for ix in np.nonzero(nb)[0]:
                    big_cur[int(ix)] = int(cur[ix])
                    ov[ix] = True
                    cur[ix] = np.uint64(2)
            odd = (cur & np.uint64(1)) == 1
            cur = np.where(odd, (cur * np.uint64(3) + np.uint64(1)) >> np.uint64(1), cur >> np.uint64(1))
            log_cur = np.log(cur.astype(np.float64))
            if big_cur:
                for ix, val in list(big_cur.items()):
                    val = ((3 * val + 1) >> 1) if (val & 1) else (val >> 1)
                    big_cur[ix] = val
                    log_cur[ix] = math.log(val)
            B_j = (log_cur - log_N0 + j * MU_T) / denom
            max_B = np.maximum(max_B, B_j)
            min_B = np.minimum(min_B, B_j)
        abs_B = np.maximum(max_B, -min_B)
        ks_p = ks_distance(max_B, half_normal_cdf)
        ks_m = ks_distance(-min_B, half_normal_cdf)
        ks_a = ks_distance(abs_B, brownian_sup_abs_cdf)
        ep, em = float(np.mean(max_B)), float(np.mean(-min_B))
        print(f"    {lbl:5s} | {m_T:4d} |  {ks_p:8.5f} |   {ks_m:8.5f} |   {ks_a:8.5f} | {ep:7.4f} | {em:7.4f} |       {math.sqrt(m_T)*(SQRT_2_PI-ep):+8.4f}     |       {math.sqrt(m_T)*(SQRT_2_PI-em):+8.4f}")

    print(f"\n  Standard Collatz C^m (c_C = {c_C:.1f} < 3/log(4/3) = {3/LOG43:.3f}, drift = -(1/3)log(4/3), sigma_C = sqrt(2/27)log 6):")
    print("    X     |  m_C | KS(max C) | KS(-min C) | KS(sup|C|) | E[max]  | E[-min] | sqrt(m_C)*shift(+) | sqrt(m_C)*shift(-)")
    for idx_x, (lbl, X) in enumerate(Xs):
        rng = np.random.default_rng(5000 + idx_x)
        logX = math.log(X)
        m_C = int(math.floor(c_C * logX))
        N0 = rng.integers(1, X + 1, size=N_SAMP, dtype=np.int64).astype(np.uint64)
        log_N0 = np.log(N0.astype(np.float64))
        cur = N0.copy()
        ov = np.zeros(N_SAMP, dtype=bool)
        big_cur = {}
        max_B = np.zeros(N_SAMP, dtype=np.float64)
        min_B = np.zeros(N_SAMP, dtype=np.float64)
        denom = SIGMA_C * math.sqrt(m_C)
        for j in range(1, m_C + 1):
            nb = (~ov) & (cur >= SAFE_LIMIT)
            if np.any(nb):
                for ix in np.nonzero(nb)[0]:
                    big_cur[int(ix)] = int(cur[ix])
                    ov[ix] = True
                    cur[ix] = np.uint64(2)
            odd = (cur & np.uint64(1)) == 1
            cur = np.where(odd, cur * np.uint64(3) + np.uint64(1), cur >> np.uint64(1))
            log_cur = np.log(cur.astype(np.float64))
            if big_cur:
                for ix, val in list(big_cur.items()):
                    val = (3 * val + 1) if (val & 1) else (val >> 1)
                    big_cur[ix] = val
                    log_cur[ix] = math.log(val)
            B_j = (log_cur - log_N0 + j * MU_C) / denom
            max_B = np.maximum(max_B, B_j)
            min_B = np.minimum(min_B, B_j)
        abs_B = np.maximum(max_B, -min_B)
        ks_p = ks_distance(max_B, half_normal_cdf)
        ks_m = ks_distance(-min_B, half_normal_cdf)
        ks_a = ks_distance(abs_B, brownian_sup_abs_cdf)
        ep, em = float(np.mean(max_B)), float(np.mean(-min_B))
        print(f"    {lbl:5s} | {m_C:4d} |  {ks_p:8.5f} |   {ks_m:8.5f} |   {ks_a:8.5f} | {ep:7.4f} | {em:7.4f} |       {math.sqrt(m_C)*(SQRT_2_PI-ep):+8.4f}     |       {math.sqrt(m_C)*(SQRT_2_PI-em):+8.4f}")

    print(f"\n  [Part 4 elapsed: {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    t_start = time.time()
    print("Collatz Donsker Invariance Principle & Reflection-Principle Running-Max/Min Probe (#379)")
    print("=" * 100)
    cache = part1_and_part2_syracuse()
    part3_modulus_and_lindeberg(cache)
    part4_compressed_and_standard_collatz()
    print("\n" + "=" * 100)
    print(f"ALL 4 PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 100)
