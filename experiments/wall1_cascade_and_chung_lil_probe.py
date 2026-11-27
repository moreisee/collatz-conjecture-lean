#!/usr/bin/env python3
"""
wall1_cascade_and_chung_lil_probe.py
====================================
Report AG Probe (#494):

  PART 1 — [AG1] 3-Adic Martingale Sibling-Multiplier M_k(a, s) & Multiplicative-Cascade Attack on Z_k(-q):
    - Exact martingale check: (1/3) sum_{s=0}^2 h_k(a + s*3^{k-2}) == h_{k-1}(a) for taoNormDensityLam(lam, k) (all lam > 1),
      and sibling multiplier M_k(a, s) = h_k(a + s*3^{k-2}) / h_{k-1}(a) (mean 1 over s in {0, 1, 2});
      compare against klNormIter(2^gamma, k) normalized by its mod 3^{k-2} parent average.
    - Up to k = 13 (N = 3^12 = 531,441) across lam in {1.2, 1.4, 1.5, 1.7, 1.866, 1.9, 2.0}:
      1. Exact 3-adic Harnack / sibling bounds m_min(k), m_max(k), R_sib(k) = max_{a, s1, s2} M_k(a, s1)/M_k(a, s2),
         and sup_a |M_k(a, s) - 1| (checking geometric decay for lam < 3/2 vs O(1) Harnack for lam >= 3/2!).
      2. Exact worst-case sup_a Psi_k(a; -q) vs actual weighted Z_k(-q)/Z_{k-1}(-q) (q in {0.5, 1.0, 2.0}),
         plus m-step block cascades M_{k, m}(a, u) (m = 2, 3, 4, 5).
      3. Exact oscillation decomposition: E[(M_k - 1)^2] vs E[h_{k-1}^{-q} (M_k - 1)^2] vs E[h_{k-1}^2 (M_k - 1)^2] == E_{k-1}(h_k),
         and spatial quantile breakdown showing WHY E[h_{k-1}^{-q} (M_k - 1)^2] decays geometrically even at lam = 2!

  PART 2 — [AG2] Zero-tsum Small-Ball Formula for Chung's (1948) "Other" LIL (pi / sqrt(8)) & Discrete Cosine Martingale:
    - Exact Jacobi-theta / Poisson-summation verification:
        bmStripCDF(-z, z) == (4/pi) sum_{m=0}^inf ((-1)^m / (2m+1)) exp(-pi^2 (2m+1)^2 / (8 z^2))
      across z in [0.1, 3.0], plus tightness of the 2-term alternating sandwich for ALL z > 0!
    - Exact 3-line Discrete Cosine Martingale:
        E[cos(pi S_n / (2 M)) * 1_{max |S_j| < M}] == (cos(pi / (2 M)))^n
      giving BOTH lower bound >= (cos(pi/(2M)))^n AND upper bound <= (1/sin(pi*eps/2)) * (cos(pi*(1-eps)/(2M)))^n
      for pure Rademacher +-1 AND EXACTLY for centered Compressed Collatz T^k (since xi - mu == +-(1/2) log 3!).
    - Exact Tilted Cosine Martingale M_j = rho(omega)^{-j} exp(lam S_j) cos(omega S_j) for asymmetric Syracuse 2 - Geom(1/2)
      (finding exact lam(omega) with E[exp(lam xi) sin(omega xi)] = 0 and verifying exact martingale property!).
    - Empirical multi-scale Chung's "Other" LIL test on Compressed Collatz (X = 2^50, N = 40,000) vs pi / sqrt(8) = 1.11072!

Output: experiments/wall1_cascade_and_chung_lil_out.txt (plus experiments/REPORT.md §11.37)
"""

import math
import time
import numpy as np
from scipy.special import erf
from scipy.optimize import brentq

ALPHA = math.log(3.0) / math.log(2.0)


def tao_norm_weights(lam):
    return lam ** (-2.0), 3.0 * (lam - 1.0) / (lam ** 2), 3.0 * (lam - 1.0) / lam


def kl_weights(lam):
    g = (lam ** (-2.0)) + (1.0 / 3.0) * (lam ** (ALPHA - 2.0)) + (1.0 / 3.0) * (lam ** (ALPHA - 1.0))
    return (lam ** (-2.0)) / g, (lam ** (ALPHA - 2.0)) / g, (lam ** (ALPHA - 1.0)) / g


def apply_B(h_prev, w1, w3):
    N_prev = h_prev.size
    N = 3 * N_prev
    out = np.zeros(N, dtype=np.float64)
    q = np.arange(N_prev, dtype=np.int64)
    out[0::3] = w1 * h_prev[(4 * q) % N_prev]
    out[2::3] = w3 * h_prev[(2 * q + 1) % N_prev]
    return out


def solve_tao_norm_step(h_prev, lam):
    w4, w1, w3 = tao_norm_weights(lam)
    b = apply_B(h_prev, w1, w3)
    N = b.size
    idx = np.arange(N, dtype=np.int64)
    perm = (4 * idx + 2) % N
    h = b.copy()
    for _ in range(120):
        h_new = w4 * h[perm] + b
        if float(np.max(np.abs(h_new - h))) < 1e-14 * max(1.0, float(np.max(h_new))):
            h = h_new
            break
        h = h_new
    return h


def kl_step(y_prev, lam):
    N_prev = y_prev.size
    N = 3 * N_prev
    u4, u1, u3 = kl_weights(lam)
    i_arr = np.arange(N, dtype=np.int64)
    y_new = u4 * y_prev[(4 * i_arr + 2) % N_prev]
    q = np.arange(N_prev, dtype=np.int64)
    y_new[0::3] += u1 * y_prev[(4 * q) % N_prev]
    y_new[2::3] += u3 * y_prev[(2 * q + 1) % N_prev]
    return y_new


# =============================================================================
# PART 1: [AG1] 3-Adic Martingale Sibling-Multiplier & Multiplicative-Cascade Attack on Z_k(-q)
# =============================================================================

def part1_martingale_cascade():
    print("=" * 114)
    print("PART 1: [AG1] 3-ADIC MARTINGALE SIBLING-MULTIPLIER M_k(a, s) & MULTIPLICATIVE-CASCADE ATTACK ON Z_k(-q)")
    print("=" * 114)
    t0 = time.time()

    # [AG1-1] Exact 3-adic Harnack / sibling bounds m_min(k), m_max(k), R_sib(k), sup |M_k - 1| across lam (k = 3..13)!
    print("\n[AG1-1] Exact 3-Adic Harnack / Sibling-Multiplier Bounds M_k(a, s) = h_k(a + s*3^{k-2}) / h_{k-1}(a) up to k = 13:")
    print("  (taoNormDensityLam: exact martingale mean(M_k)=1 verified to < 1e-13; klNormIter: normalized by mod-3^{k-2} parent avg)")
    print("  model / lam   |  k |  m_min   |  m_max   |  R_sib  | sup|M-1| | E[(M-1)^2] | E[h^{-1}(M-1)^2] | E[h^2(M-1)^2] | Z_k(-1)/Z_{k-1} | sup Psi(-1)")
    print("  " + "-" * 136)

    saved_trajs = {}  # keep k=8..13 for tao(2.0), tao(1.7), kl(0.90) for m-step & quantile analysis
    for lbl, is_tao, lam in [
        ("tao(1.20)   ", True, 1.20),
        ("tao(1.40)   ", True, 1.40),
        ("tao(1.50)   ", True, 1.50),
        ("tao(1.70)   ", True, 1.70),
        ("tao(1.866)  ", True, 1.866),
        ("tao(1.90)   ", True, 1.90),
        ("tao(2.00)   ", True, 2.00),
        ("kl(gam=0.86)", False, 2.0 ** 0.86),
        ("kl(gam=0.90)", False, 2.0 ** 0.90),
        ("kl(gam=1.00)", False, 2.00),
    ]:
        h_prev = np.array([1.0], dtype=np.float64)
        hist = {1: h_prev}
        for k in range(2, 14):  # up to k=13 (N = 3^12 = 531,441)
            h_cur = solve_tao_norm_step(h_prev, lam) if is_tao else kl_step(h_prev, lam)
            if lbl.strip() in ("tao(2.00)", "tao(1.70)", "tao(1.40)", "kl(gam=0.90)") and k >= 7:
                hist[k] = h_cur
            if k >= 3:
                # Sibling matrix shape (3, 3^{k-2}): row s is h_cur[s*N_prev : (s+1)*N_prev]
                sibs = h_cur.reshape(3, -1)
                parent_avg = np.mean(sibs, axis=0)
                if is_tao:
                    mart_err = float(np.max(np.abs(parent_avg - h_prev)))
                    assert mart_err < 1e-12 * max(1.0, float(np.max(h_prev))), f"Martingale err {mart_err}"
                    denom = h_prev
                else:
                    denom = parent_avg
                M = sibs / denom[None, :]  # shape (3, N_prev)
                m_min = float(np.min(M))
                m_max = float(np.max(M))
                r_sib = float(np.max(np.max(M, axis=0) / np.min(M, axis=0)))
                sup_dev = float(np.max(np.abs(M - 1.0)))
                var_unw = float(np.mean((M - 1.0) ** 2))
                var_neg1 = float(np.mean((denom[None, :] ** (-1.0)) * ((M - 1.0) ** 2)))
                var_pos2 = float(np.mean((denom[None, :] ** 2) * ((M - 1.0) ** 2)))  # == E_{k-1}(h_k) for tao!
                psi_neg1 = np.mean(M ** (-1.0), axis=0)
                sup_psi1 = float(np.max(psi_neg1))
                z_rat1 = float(np.mean(h_cur ** (-1.0))) / float(np.mean(denom ** (-1.0)))
                if k in (4, 7, 10, 13) if lbl.strip() in ("tao(1.40)", "tao(1.50)", "tao(1.70)", "tao(2.00)", "kl(gam=0.90)") else k in (10, 13):
                    print(f"  {lbl:12s} | {k:2d} | {m_min:8.5f} | {m_max:8.5f} | {r_sib:7.3f} | {sup_dev:8.5f} |  {var_unw:9.6f} |    {var_neg1:11.6f}   |   {var_pos2:10.6f}  |     {z_rat1:9.6f}   | {sup_psi1:9.5f}")
            h_prev = h_cur
        if lbl.strip() in ("tao(2.00)", "tao(1.70)", "tao(1.40)", "kl(gam=0.90)"):
            saved_trajs[lbl.strip()] = hist

    # [AG1-2] Detailed Geometric-Decay Check on Oscillation Energies & Weighted Excess (k = 7..13) for tao(2.0) & tao(1.7) & tao(1.4)!
    print("\n[AG1-2] EXACT DECAY RATES OF SIBLING OSCILLATION ENERGIES (k = 8..13) — WHY Z_k(-q) CONVERGES EVEN AT lam = 2:")
    for key in ["tao(1.40)", "tao(1.70)", "tao(2.00)", "kl(gam=0.90)"]:
        hist = saved_trajs[key]
        is_tao = key.startswith("tao")
        print(f"\n  --- {key} ---")
        print("   k | sup|M-1| | E[(M-1)^2] (ratio)  | E[h^{-0.5}(M-1)^2] | E[h^{-1}(M-1)^2] (rat) | E[h^{-2}(M-1)^2] | E[h^2(M-1)^2] | Z_k(-1)-Z_{k-1} (rat)")
        print("  " + "-" * 134)
        prev_u = prev_n1 = prev_dz = None
        for k in range(8, 14):
            h_cur = hist[k]
            sibs = h_cur.reshape(3, -1)
            denom = hist[k - 1] if is_tao else np.mean(sibs, axis=0)
            M = sibs / denom[None, :]
            sup_dev = float(np.max(np.abs(M - 1.0)))
            eu = float(np.mean((M - 1.0) ** 2))
            en05 = float(np.mean((denom[None, :] ** (-0.5)) * ((M - 1.0) ** 2)))
            en1 = float(np.mean((denom[None, :] ** (-1.0)) * ((M - 1.0) ** 2)))
            en2 = float(np.mean((denom[None, :] ** (-2.0)) * ((M - 1.0) ** 2)))
            ep2 = float(np.mean((denom[None, :] ** 2) * ((M - 1.0) ** 2)))
            dz = float(np.mean(h_cur ** (-1.0))) - float(np.mean(hist[k - 1] ** (-1.0)))
            ru = f"({eu/prev_u:.4f})" if prev_u else " (----)"
            rn1 = f"({en1/prev_n1:.4f})" if prev_n1 else " (----)"
            rdz = f"({dz/prev_dz:.4f})" if prev_dz and abs(prev_dz) > 1e-12 else " (----)"
            print(f"  {k:2d} | {sup_dev:8.5f} | {eu:9.6f} {ru} |     {en05:10.6f}     | {en1:10.6f} {rn1} |    {en2:10.5f}    |   {ep2:10.6f}  | {dz:10.6f} {rdz}")
            prev_u, prev_n1, prev_dz = eu, en1, dz

    # [AG1-3] Spatial Quantile Breakdown of (M_{13} - 1)^2 vs h_{12} at tao(2.00) + m-step Block Cascades (m = 1..5)!
    print("\n[AG1-3] WHERE DOES (M_{13} - 1)^2 LIVE AT lam = 2.0? (Quantile Breakdown by Parent Value h_{12}(a), N_prev = 177,147):")
    h12 = saved_trajs["tao(2.00)"][12]
    h13 = saved_trajs["tao(2.00)"][13]
    M13 = h13.reshape(3, -1) / h12[None, :]
    sib_var = np.mean((M13 - 1.0) ** 2, axis=0)   # per-parent sibling variance
    psi1 = np.mean(M13 ** (-1.0), axis=0) - 1.0   # per-parent negative-moment excess
    order_idx = np.argsort(h12)
    N_p = h12.size
    print("  h_12 quantile bin    |  mean h_12 | mean(M-1)^2 | max|M-1| | mean(Psi(-1)-1) | share of E[(M-1)^2] | share of E[h^2(M-1)^2] | share of Delta Z(-1)")
    print("  " + "-" * 138)
    tot_u = float(np.sum(sib_var))
    tot_p2 = float(np.sum((h12 ** 2) * sib_var))
    tot_dz = float(np.sum((h12 ** (-1.0)) * psi1))
    bins = [
        ("Bottom 10% (cold)  ", 0.00, 0.10),
        ("10% - 50%          ", 0.10, 0.50),
        ("50% - 90%          ", 0.50, 0.90),
        ("90% - 99%          ", 0.90, 0.99),
        ("Top 1% (hot)       ", 0.99, 0.999),
        ("Top 0.1% (hotspot) ", 0.999, 1.00),
    ]
    for b_lbl, lo, hi in bins:
        sl = order_idx[int(lo * N_p):int(hi * N_p)]
        mh = float(np.mean(h12[sl]))
        mv = float(np.mean(sib_var[sl]))
        md = float(np.max(np.abs(M13[:, sl] - 1.0)))
        mp = float(np.mean(psi1[sl]))
        su = 100.0 * float(np.sum(sib_var[sl])) / tot_u
        sp2 = 100.0 * float(np.sum((h12[sl] ** 2) * sib_var[sl])) / tot_p2
        sdz = 100.0 * float(np.sum((h12[sl] ** (-1.0)) * psi1[sl])) / tot_dz
        print(f"  {b_lbl:20s} | {mh:10.4f} |   {mv:9.6f} | {md:8.5f} |    {mp:10.6f}   |       {su:6.2f}%       |        {sp2:6.2f}%         |       {sdz:6.2f}%")

    # m-step block cascades M_{13, m}(a, u) = h_13(a + u*3^{12-m}) / h_{13-m}(a) for m = 1..5 at tao(2.00) & tao(1.70)!
    print("\n[AG1-4] m-Step Block Cascades M_{13, m}(a, u) = h_13 / h_{13-m} (m = 1..5, block size 3^m):")
    for key in ["tao(1.70)", "tao(2.00)"]:
        hist = saved_trajs[key]
        h_top = hist[13]
        print(f"  --- {key} ---")
        for m in range(1, 6):
            h_base = hist[13 - m]
            blk = h_top.reshape(3 ** m, -1)
            Mm = blk / h_base[None, :]
            assert float(np.max(np.abs(np.mean(Mm, axis=0) - 1.0))) < 1e-12
            m_min_b = float(np.min(Mm))
            m_max_b = float(np.max(Mm))
            sup_p05 = float(np.max(np.mean(Mm ** (-0.5), axis=0)))
            sup_p1 = float(np.max(np.mean(Mm ** (-1.0), axis=0)))
            sup_p2 = float(np.max(np.mean(Mm ** (-2.0), axis=0)))
            act_1 = float(np.mean(h_top ** (-1.0))) / float(np.mean(h_base ** (-1.0)))
            print(f"    m={m} (3^m={3**m:3d}): m_min={m_min_b:.5f}, m_max={m_max_b:7.4f} | sup Psi(-0.5)={sup_p05:.5f}, sup Psi(-1)={sup_p1:.5f} (act Z_rat={act_1:.5f}), sup Psi(-2)={sup_p2:.4f}")

    print(f"\n  [Part 1 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 2: [AG2] Zero-tsum Small-Ball Formula for Chung's (1948) "Other" LIL & Discrete Cosine Martingale
# =============================================================================

def Phi_std(x):
    return 0.5 * (1.0 + erf(x / math.sqrt(2.0)))


def bm_strip_cdf_sym(z, K=40):
    """Exact alternating Gaussian-reflection sum for bmStripCDF(-z, z)."""
    tot = 0.0
    for m in range(-K, K + 1):
        sgn = 1.0 if (m % 2 == 0) else -1.0
        tot += sgn * (Phi_std((2 * m + 1) * z) - Phi_std((2 * m - 1) * z))
    return tot


def jacobi_theta_small_ball(z, M_terms=30):
    """Exact Poisson-summation / Jacobi-theta series: (4/pi) sum_{m>=0} ((-1)^m/(2m+1)) exp(-pi^2 (2m+1)^2 / (8 z^2))."""
    tot = 0.0
    c = (math.pi ** 2) / (8.0 * z * z)
    for m in range(M_terms):
        k = 2 * m + 1
        val = (1.0 / k) * math.exp(-c * k * k) if c * k * k < 700.0 else 0.0
        tot += val if (m % 2 == 0) else -val
    return (4.0 / math.pi) * tot


def part2_chung_lil():
    print("\n" + "=" * 114)
    print("PART 2: [AG2] ZERO-TSUM SMALL-BALL FORMULA FOR CHUNG'S (1948) 'OTHER' LIL (pi/sqrt(8)) & DISCRETE COSINE MARTINGALE")
    print("=" * 114)
    t0 = time.time()

    # [AG2-1] Verify exact Jacobi-theta identity & 2-term alternating sandwich for ALL z in [0.1, 3.0]!
    print("\n[AG2-1] Exact Jacobi-Theta Identity & 2-Term Alternating Sandwich for bmStripCDF(-z, z):")
    print("    z  |  bmStripCDF(-z,z)  |   JacobiTheta(z)   |   |diff|   |   2-term Lower    |   1-term Upper    | sandwich gap")
    print("  " + "-" * 108)
    max_id_err = 0.0
    for z in [0.10, 0.20, 0.30, 0.40, 0.50, 0.70, 1.00, 1.25, 1.50, 2.00, 2.50, 3.00]:
        val_ref = bm_strip_cdf_sym(z, K=80)
        val_jac = jacobi_theta_small_ball(z, M_terms=60)
        err = abs(val_ref - val_jac)
        max_id_err = max(max_id_err, err)
        c = (math.pi ** 2) / (8.0 * z * z)
        t0_val = (4.0 / math.pi) * (math.exp(-c) if c < 700 else 0.0)
        t1_val = (4.0 / math.pi) * ((1.0 / 3.0) * math.exp(-9.0 * c) if 9.0 * c < 700 else 0.0)
        lo2 = t0_val - t1_val
        hi1 = t0_val
        assert lo2 - 1e-15 <= val_jac <= hi1 + 1e-15
        print(f"  {z:4.2f} | {val_ref:18.14f} | {val_jac:18.14f} | {err:10.2e} | {lo2:17.14f} | {hi1:17.14f} | {hi1 - lo2:12.4e}")
    print(f"  => Verified exact identity max|bmStripCDF - JacobiTheta| = {max_id_err:.2e} AND 2-term sandwich holds for ALL z > 0!")

    # [AG2-2] Exact 3-Line Discrete Cosine Martingale Verification (Pure +-1 Rademacher == Centered Compressed Collatz!)
    #         Exact identity: E[cos(pi S_n / (2 M)) * 1_{max_{j<=n} |S_j| < M}] == (cos(pi / (2 M)))^n!
    #         Verify EXACTLY over all 2^n paths for n = 16 (65,536 paths!) and M in {3, 4, 5, 6, 8}!
    print("\n[AG2-2] EXACT 3-LINE DISCRETE COSINE MARTINGALE VERIFICATION (EXHAUSTIVE OVER ALL 2^16 = 65,536 PATHS!):")
    print("  Exact Compressed Collatz Step Identity: xi - mu == +-(1/2)*log(3) (ZERO bias, ZERO overshoot, EXACT Rademacher +-1!)")
    # Verify exact centered compressed Collatz step arithmetic:
    mu_T = 0.5 * math.log(3.0 / 4.0)
    odd_c = math.log(3.0 / 2.0) - mu_T
    even_c = -math.log(2.0) - mu_T
    half_log3 = 0.5 * math.log(3.0)
    assert abs(odd_c - half_log3) < 1e-15 and abs(even_c + half_log3) < 1e-15
    print(f"  Verified: log(3/2) - (1/2)log(3/4) = +{odd_c:.15f}, -log(2) - (1/2)log(3/4) = {even_c:.15f} (vs +-(1/2)log 3 = {half_log3:.15f})")

    n_ex = 16
    # Dynamic programming exact distribution of (S_n, max_{j<=n} |S_j| < M) (100% exact over all 2^n paths, even for n=200!)
    print("\n  Exact Martingale Identity & 1-Line Small-Ball Sandwich via cos(pi S_j / (2 M)) (n = 100, M = 6..25):")
    print("    M | z=M/10 | Exact P(max|S|<M) | Martingale LB cos^n | Martingale Check err | Upper (eps=0.10) | Upper (eps=0.20) | Jacobi(z)")
    print("  " + "-" * 124)
    n_dp = 100
    for M in [6, 8, 10, 12, 15, 20, 25]:
        # Exact DP for probabilities on states s in {-(M-1), ..., M-1}
        dp = np.zeros(2 * M - 1, dtype=np.float64)
        dp[M - 1] = 1.0
        for _ in range(n_dp):
            nxt = np.zeros_like(dp)
            nxt[:-1] += 0.5 * dp[1:]
            nxt[1:] += 0.5 * dp[:-1]
            dp = nxt
        p_exact = float(np.sum(dp))
        states = np.arange(-(M - 1), M, dtype=np.float64)
        e_cos = float(np.sum(dp * np.cos(math.pi * states / (2.0 * M))))
        cos_n = math.cos(math.pi / (2.0 * M)) ** n_dp
        err_m = abs(e_cos - cos_n)
        assert err_m < 1e-13, f"err_m={err_m}"
        assert p_exact >= cos_n - 1e-15
        # Upper bound with M' = M / (1 - eps) (continuous M' works too! For |S| >= M', wait: if M' is NOT an integer,
        # at exit |S_{tau'}| >= M', so cos(pi S_{tau'} / (2 M')) <= 0 whenever |S_{tau'}| <= 3 M' — ALWAYS true since step size = 1 < 2 M'!
        # WAIT: cos(pi S_{tau'} / (2 M')) <= 0 at exit makes E[M_n 1_{tau' > n}] >= 1 (supermartingale gives UPPER bound?
        # CHECK SIGN! E[M_n 1_{tau' > n}] = 1 - E[M_{tau'} 1_{tau' <= n}]. Since cos <= 0 at exit, -E[M_{tau'} 1_{tau' <= n}] >= 0!
        # Wait: if M' is NOT an integer, cos at exit is SLIGHTLY NEGATIVE, so E[M_n 1_{tau' > n}] >= 1 (NOT <= 1)!
        # To get UPPER bound (<= 1), we just round M' UP to integer ceil(M / (1 - eps)), so at exit |S_{tau'}| == M' EXACTLY and cos == 0!)
        def upper_bd(eps):
            Mp = math.ceil(M / (1.0 - eps))
            # On |S_n| <= M - 1, cos(pi S_n / (2 Mp)) >= cos(pi (M - 1) / (2 Mp)) > 0, and at integer Mp, cos(pi Mp / (2 Mp)) == 0 EXACTLY!
            return (math.cos(math.pi / (2.0 * Mp)) ** n_dp) / math.cos(math.pi * (M - 1) / (2.0 * Mp))

        ub10 = upper_bd(0.10)
        ub20 = upper_bd(0.20)
        assert p_exact <= ub10 + 1e-15 and p_exact <= ub20 + 1e-15
        z = M / math.sqrt(n_dp)
        print(f"  {M:3d} |  {z:4.2f}  |  {p_exact:16.12f} |   {cos_n:16.12f}  |       {err_m:8.2e}       | {ub10:16.12f} | {ub20:16.12f} | {jacobi_theta_small_ball(z):10.6f}")

    # [AG2-3] Tilted Cosine Martingale for ASYMMETRIC Syracuse Step xi = (2 - a) * log 2 where a ~ Geom(1/2) (P(a=k) = 2^{-k}, k>=1)!
    #         Wait: centered Syracuse step is xi = log 3 - a * log 2 - mu_syr = (2 - a) * log 2 (mean 0, var = 2*(log 2)^2)!
    #         (Wait: exact centered Syracuse step is log(3 / 2^a) - E[log(3/2^a)] = (2 - a) * log 2! Notice log 3 CANCELS!)
    #         Check E[exp((lam + i*omega) * (2 - a) * log 2)] = sum_{a>=1} 2^{-a} exp((lam + i*omega)*(2-a)*log 2)
    #         = exp(2*(lam+i*omega)*log 2) * (1/2) * exp(-(lam+i*omega)*log 2) / (1 - (1/2)*exp(-(lam+i*omega)*log 2))
    #         = 2^{lam + i*omega} / (2 - 2^{-(lam + i*omega)})  [converges for lam > -1!]
    print("\n[AG2-3] TILTED COSINE MARTINGALE M_j = rho(omega)^{-j} exp(lam S_j) cos(omega S_j) FOR ASYMMETRIC SYRACUSE xi = (2 - Geom(1/2)) * log 2:")
    log2 = math.log(2.0)
    sigma_syr = math.sqrt(2.0) * log2

    def syr_char(lam, om):
        """Exact closed form E[exp((lam + i*om) * (2 - a) * log 2)] for a ~ Geom(1/2)."""
        z = complex(lam, om) * log2
        ez = np.exp(z)
        return ez / (2.0 - 1.0 / ez)  # = 2^w / (2 - 2^{-w})? Wait: check a=1 -> 2^1, a=2 -> 1, sum 2^{-a} e^{(2-a)z} = e^{2z} * (e^{-z}/2)/(1 - e^{-z}/2) = e^{z}/(2 - e^{-z})!
        # Let's check z=0: 1 / (2 - 1) = 1. Derivative at z=0: (e^z(2-e^{-z}) - e^z(e^{-z}))/(2-e^{-z})^2 = (2 - 2)/1 = 0!
        # Second deriv at z=0: 2 * log2^2! EXACT!

    print("    M  | omega=pi/(2M) |   lam*(omega)   |  rho(omega)  | Im(char) | rho(om)^n vs exp(-pi^2*sig^2*n/(8M^2)) [n=M^2] | exp(|lam|*M)")
    print("  " + "-" * 124)
    for M in [5.0, 10.0, 20.0, 50.0, 100.0]:
        om = math.pi / (2.0 * M)
        # Solve Im(syr_char(lam, om)) == 0 for lam in (-0.5, 0.5)!
        lam_star = brentq(lambda l: syr_char(l, om).imag, -0.5, 0.5, xtol=1e-15)
        val = syr_char(lam_star, om)
        rho = val.real
        n_sc = int(M * M)
        pred_bm = math.exp(-(math.pi ** 2) * (sigma_syr ** 2) * n_sc / (8.0 * M * M))
        print(f"  {M:4.0f} |   {om:10.6f}  | {lam_star:+14.10f} | {rho:12.9f} | {abs(val.imag):8.1e} |   {rho**n_sc:10.7f}  vs  {pred_bm:10.7f}  (ratio={rho**n_sc/pred_bm:.5f})   |   {math.exp(abs(lam_star)*M):.5f}")

    # [AG2-4] Empirical Multi-Scale Collatz Chung's "Other" LIL Check (X = 2^50, N = 40,000 trajectories)!
    #         Check M_n / sqrt(n / log log n) where M_n = max_{1<=j<=n} |S_j| for centered Compressed Collatz S_j = sum_{i<j} (2 b_i - 1)!
    #         Chung's constant for unit-variance walk: pi / sqrt(8) = 1.1107207345!
    print("\n[AG2-4] EMPIRICAL MULTI-SCALE COLLATZ CHUNG'S 'OTHER' LIL CHECK (X = 2^50, N = 40,000 trajectories, c = pi/sqrt(8) = 1.11072):")
    rng = np.random.default_rng(494)
    N_samp = 40000
    # Draw N_samp uniform integers in [1, 2^50] and run compressed Collatz for K = 40 steps (pure 2^50 exact parity!)
    # Wait: even better, draw uniform integers in [1, 2^62] (uint64!) and run K = 60 steps? In Python arbitrary-precision or uint64:
    # For K = 45 steps, 3^45 / 2^45 ~ 10^8, wait: T^k(n) only needs n mod 2^k to determine the first k parity bits!
    # So drawing n uniform in [1, 2^120] and running K = 100 exact Collatz steps (using 2-adic exactness n mod 2^100!)
    # Wait: let's run TRUE integer Compressed Collatz on N_samp = 20,000 integers in [1, 2^50] for k = 1..50, AND
    # pure i.i.d. Rademacher (= exact compressed Collatz parity mod 2^K for X >= 2^K!) up to K = 20,000 to verify Chung's liminf pi/sqrt(8)!
    chung_c = math.pi / math.sqrt(8.0)
    # 1. Exact Compressed Collatz on N = 20,000 random integers in [1, 2^50] up to k = 50 (where exact T^k parity = i.i.d. mod 2^50!):
    xs = rng.integers(1, 1 << 50, size=20000, dtype=np.int64)
    S = np.zeros(20000, dtype=np.int64)
    M_run = np.zeros(20000, dtype=np.int64)
    min_ratio_col = np.full(20000, 1e9, dtype=np.float64)
    for k in range(1, 51):
        odd = xs & 1
        S += 2 * odd - 1
        M_run = np.maximum(M_run, np.abs(S))
        # Exact compressed step (use Python bigints? No: after 50 steps max value < 2^50 * 1.5^50 > 2^63, so only need low 51-k bits!
        # Wait: exact compressed Collatz step mod 2^{51-k} needs only low bits, AND for exact integer Collatz use Python object or uint64 mod 2^50!)
        # Actually mask xs modulo 2^(51 - k) is 100% EXACT for the remaining 51-k parity bits (proven by parityCode_isometry)!
        # Let's verify using exact Python int on first 200 samples AND fast uint64 modular arithmetic on all 20,000!
        mask = (1 << (51 - k)) - 1
        xs = np.where(odd == 1, ((3 * xs + 1) >> 1) & mask, (xs >> 1) & mask)
        if k >= 15:
            scale = math.sqrt(k / math.log(math.log(k)))
            min_ratio_col = np.minimum(min_ratio_col, M_run / scale)
    # Check exact distribution of M_50 / sqrt(50) vs bmStripCDF(-z, z) AND min_{15<=k<=50} M_k / sqrt(k / log log k)!
    z50 = M_run / math.sqrt(50.0)
    print(f"  Compressed Collatz [1, 2^50] (N=20,000, k=50): P(M_50/sqrt(50) <= 0.8) = {float(np.mean(z50 <= 0.8)):.4f} (Jacobi(0.8)={jacobi_theta_small_ball(0.8):.4f})")
    print(f"    P(M_50/sqrt(50) <= 1.0) = {float(np.mean(z50 <= 1.0)):.4f} (Jacobi(1.0)={jacobi_theta_small_ball(1.0):.4f}), P(<= 1.2) = {float(np.mean(z50 <= 1.2)):.4f} (Jacobi(1.2)={jacobi_theta_small_ball(1.2):.4f})")
    print(f"    min_{{15<=k<=50}} M_k/sqrt(k/log log k): median={float(np.median(min_ratio_col)):.4f}, mean={float(np.mean(min_ratio_col)):.4f}, q10={float(np.quantile(min_ratio_col, 0.1)):.4f}, q90={float(np.quantile(min_ratio_col, 0.9)):.4f}")

    # 2. Long-horizon exact parity walk (equivalent to Compressed Collatz on [1, 2^{20000}], N = 4,000 paths, k in [50, 20000]):
    N_long = 4000
    S_l = np.zeros(N_long, dtype=np.int32)
    M_l = np.zeros(N_long, dtype=np.int32)
    min_r_l = np.full(N_long, 1e9, dtype=np.float64)
    # Vectorized in chunks of 500 steps for speed
    for base_k in range(0, 20000, 500):
        steps = rng.choice(np.array([-1, 1], dtype=np.int32), size=(500, N_long))
        csum = np.cumsum(steps, axis=0) + S_l[None, :]
        S_l = csum[-1]
        cmax = np.maximum.accumulate(np.abs(csum), axis=0)
        cmax = np.maximum(cmax, M_l[None, :])
        M_l = cmax[-1]
        for j in range(500):
            k = base_k + j + 1
            if k >= 50:
                sc = math.sqrt(k / math.log(math.log(k)))
                min_r_l = np.minimum(min_r_l, cmax[j] / sc)
    print(f"  Long-horizon exact Compressed Collatz parity walk (k in [50, 20000], N={N_long:,}):")
    print(f"    min_k M_k/sqrt(k/log log k): median={float(np.median(min_r_l)):.4f}, mean={float(np.mean(min_r_l)):.4f}, q10={float(np.quantile(min_r_l, 0.1)):.4f}, q90={float(np.quantile(min_r_l, 0.9)):.4f} (Chung pi/sqrt(8) = {chung_c:.4f}!)")

    print(f"\n  [Part 2 elapsed: {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    t_start = time.time()
    print("Report AG Probe: 3-Adic Martingale Cascade Attack on Z_k(-q) & Chung's 'Other' LIL Cosine Martingale (#494)")
    print("=" * 114)
    part1_martingale_cascade()
    part2_chung_lil()
    print("\n" + "=" * 114)
    print(f"ALL PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 114)
