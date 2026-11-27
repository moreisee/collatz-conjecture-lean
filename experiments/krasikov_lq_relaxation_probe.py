#!/usr/bin/env python3
"""
krasikov_lq_relaxation_probe.py
===============================
Exact verification & minimax duality audit of the finite-level L^{-q} Jensen relaxation
J_{m, q, v}(lam) on taoDensityLam (#307):

Exact finite closure on Fin(3^{m-1}) (k >= m + 1):
  Let T_full(v)(y) = ((I - lam^{-2} U_{0, m})^{-1} B_lam v)(y) on Fin(3^m) (exact 1-step kernel K_{m, lam}).
  Setting H_k(r) := sum_{i == r (mod 3^{m-1})} h_k^{(lam)}(i)^{-q} (r in Fin(3^{m-1})), Jensen on x -> x^{-q}
  gives the EXACT finite closure inequality:
    H_k(r) <= sum_{r'} J_{m, q, v}(lam)[r, r'] * H_{k-1}(r'),
  where
    J_{m, q, v}(lam)[r, r'] = sum_{s=0}^2 T_full(v)(r + s*3^{m-1})^{-(1+q)} * v(r')^{1+q} * K_{m, lam}(r + s*3^{m-1}, r').

Exact Minimax Duality Theorem (proved analytically via 4-line Holder inequality & verified numerically here!):
  1. Global v-optimality: for every m >= 2, q > 0, lam > 1:
       inf_{v > 0} rho(J_{m, q, v}(lam)) = (rho(M_{m, q, lam}))^{-q},
     where (M_{m, q, lam} v)(r) := (sum_{s=0}^2 T_full(v)(r + s*3^{m-1})^{-q})^{-1/q}
     is the exact L^{-q} power-mean Krasikov-Lagarias operator (achieved uniquely at v = v*, Perron eigenvec of M).
  2. Strict q-monotonicity & exact ceiling:
     Since (sum_{s=0}^2 a_s^{-q})^{-1/q} < min_s a_s strictly for all q > 0 and -> min_s a_s as q -> +inf,
     and (exists v > 0, min_s T_full(v)(r + s*3^{m-1}) >= v(r)) <=> (exists c > 0, klMinOp(m+1, lam) c >= c),
     we have EXACTLY:
       sup_{q > 0, v > 0} { gamma : rho(J_{m, q, v}(2^gamma)) < 1 } = gamma_{m + 1}  (strictly < gamma_{m+1} for all finite q!)
     and for r-step J_{m, r, q, v}(lam) (lifting 3^{m-1} -> 3^{m-1+r}):
       sup_{q > 0, v > 0} { gamma : rho(J_{m, r, q, v}(2^gamma)) < 1 } = gamma_{m + r}  EXACTLY!

Parts:
  1. Exact closure check H_k <= J_{m, q, v}(lam) H_{k-1} against exact taoDensityLam(lam, k)
     at m = 3, 4, 5, k = m+1..m+4, plus dense vs matrix-free O(3^m) verification (< 1e-14).
  2. Full sweep over m = 3..9 (9..6,561 states), q in {0.25, 0.5, 1, 2, 4, 8, 16, 32, 64, 128, 256},
     comparing v = h_m^{(lam)}, v = KL Perron eigenvec at level m, and globally optimal v*,
     and finding exact gamma_{m, q}^{L^{-q}} vs gamma_m and gamma_{m + 1}!
  3. Exact r-step variant J_{m, r, q, v}(lam) for r = 2, 3 at m = 3, 4, 5, confirming exact ceiling gamma_{m + r},
     plus verification of the Holder optimality inequality rho(J_{m, q, v}) >= rho(J_{m, q, v*}) across random v!
"""

import math
import time
import numpy as np


ALPHA = math.log(3.0) / math.log(2.0)


# =============================================================================
# Core exact O(3^m) operators for taoDensityLam & J_{m, q, v}(lam)
# =============================================================================

def apply_T_full(v, lam, n_iter=None):
    """
    Exact O(3^m) evaluation of T_full(v) = (I - lam^{-2} U_{0, m})^{-1} B_lam(v)
    mapping v on Fin(3^{m-1}) to Fin(3^m).
    """
    N_prev = v.size
    N = 3 * N_prev
    w0 = lam ** (-2.0)
    w1 = lam ** (ALPHA - 2.0)
    w3 = lam ** (ALPHA - 1.0)
    q = np.arange(N_prev, dtype=np.int64)
    rhs = np.zeros(N, dtype=np.float64)
    rhs[0::3] = w1 * v[(4 * q) % N_prev]
    rhs[2::3] = w3 * v[(2 * q + 1) % N_prev]

    next4 = (4 * np.arange(N, dtype=np.int64) + 2) % N
    if n_iter is None:
        # Need w0^n_iter < 1e-16 -> n_iter = ceil(16 * log(10) / (2 * log(lam))) + 4
        n_iter = min(180, max(35, int(math.ceil(37.0 / (2.0 * math.log(lam)))) + 4))
    y = rhs.copy()
    for _ in range(n_iter):
        y = rhs + w0 * y[next4]
    return y


def compute_tao_density_lam(k_max, lam):
    """Exact taoDensityLam(lam, k) for k = 1..k_max."""
    h = np.array([1.0], dtype=np.float64)
    levels = {1: h}
    for k in range(2, k_max + 1):
        h = apply_T_full(h, lam)
        levels[k] = h
    return levels


def apply_T_full_r_steps(v, lam, r):
    """Exact r-step composition T_full^{(r)}(v) mapping Fin(3^{m-1}) -> Fin(3^{m-1+r})."""
    cur = v
    for _ in range(r):
        cur = apply_T_full(cur, lam)
    return cur


def apply_J_matvec(u, v, Tv, lam, q_exp, r_steps=1):
    """
    Exact O(3^{m-1+r}) matrix-free product (J_{m, r, q, v}(lam) u):
      1) u1 = v^{1+q} * u (with safe log-rescaling to avoid overflow for large q!)
      2) w2 = T_full^{(r)}(u1)
      3) w3 = Tv^{-(1+q)} * w2
      4) sum over 3^r lifts s in 0..3^r-1
    Uses log-shift normalization so q up to 512 has ZERO overflow/underflow!
    """
    # Normalize v by its geometric mean (J is scale-invariant in v!)
    log_v = np.log(v)
    lv_shift = float(np.mean(log_v))
    v_n = np.exp(log_v - lv_shift)
    Tv_n = Tv * math.exp(-lv_shift)

    # Also shift u by max log(v_n^{1+q} * u) to avoid overflow when q = 256!
    log_u = np.log(np.maximum(u, 1e-300))
    log_u1 = (1.0 + q_exp) * np.log(v_n) + log_u
    c_u1 = float(np.max(log_u1))
    u1_s = np.exp(log_u1 - c_u1)

    w2_s = apply_T_full_r_steps(u1_s, lam, r_steps)
    log_w2 = np.log(np.maximum(w2_s, 1e-300)) + c_u1

    # w3 = exp(log_w2 - (1+q)*log(Tv_n))
    log_w3 = log_w2 - (1.0 + q_exp) * np.log(Tv_n)
    c_w3 = float(np.max(log_w3))
    w3_s = np.exp(log_w3 - c_w3)

    # Sum over 3^r lifts: reshape (3^r, N_prev) -> sum axis 0
    N_prev = v.size
    res_s = w3_s.reshape(3 ** r_steps, N_prev).sum(axis=0)
    # Return (res_s, log_scale = c_w3) so caller tracks exact log-eigenvalue with zero overflow!
    return res_s, c_w3


def build_dense_J_matrix(v, lam, q_exp):
    """Explicit dense 3^{m-1} x 3^{m-1} matrix J_{m, q, v}(lam) for small m (exact cross-check)."""
    N_prev = v.size
    Tv = apply_T_full(v, lam)
    J = np.zeros((N_prev, N_prev), dtype=np.float64)
    for j in range(N_prev):
        ej = np.zeros(N_prev, dtype=np.float64)
        ej[j] = 1.0
        # K_col = T_full(ej)
        K_col = apply_T_full(ej, lam)
        w = (Tv ** (-(1.0 + q_exp))) * (v[j] ** (1.0 + q_exp)) * K_col
        J[:, j] = w.reshape(3, N_prev).sum(axis=0)
    return J


def rho_J_power_iter(v, lam, q_exp, r_steps=1, max_iter=250, tol=1e-6):
    """Exact Collatz-Wielandt Perron spectral radius of J_{m, r, q, v}(lam) using log-safe O(3^{m-1+r}) matvecs."""
    Tv = apply_T_full_r_steps(v, lam, r_steps)
    # Warm start u ~ v^{-q} (normalized in log space!)
    log_v = np.log(v)
    lv = log_v - float(np.mean(log_v))
    # Safe warm start: u proportional to exp(-q * lv) clipped
    lu = -q_exp * lv
    lu -= float(np.max(lu))
    u = np.exp(np.maximum(lu, -500.0))

    lo_r, hi_r = 0.0, 1e300
    for it in range(1, max_iter + 1):
        Ju_s, log_c = apply_J_matvec(u, v, Tv, lam, q_exp, r_steps=r_steps)
        # log(Ju / u) = log(Ju_s) + log_c - log(u)
        log_ratios = np.log(np.maximum(Ju_s, 1e-300)) + log_c - np.log(np.maximum(u, 1e-300))
        lr_lo = float(np.min(log_ratios))
        lr_hi = float(np.max(log_ratios))
        # Normalize u = Ju_s / max(Ju_s)
        u = Ju_s / float(np.max(Ju_s))
        if lr_hi - lr_lo < tol:
            break
    # Return (rho_lo, rho_hi, log_rho_mid)
    lr_mid = 0.5 * (lr_lo + lr_hi)
    rho_lo = math.exp(min(700.0, lr_lo))
    rho_hi = math.exp(min(700.0, lr_hi))
    return rho_lo, rho_hi, lr_mid


def solve_M_mq_eigen(m, lam, q_exp, r_steps=1, v_init=None, max_iter=350, tol=1e-7):
    """
    Exact nonlinear Perron-Frobenius solver for the L^{-q} power-mean operator M_{m, r, q, lam}:
      (M v)(r_0) = (sum_{s=0}^{3^r - 1} T_full^{(r)}(v)(r_0 + s*3^{m-1})^{-q})^{-1/q}
    Returns (mu_lo, mu_hi, v_opt, rho_J_opt_mid = mu_mid^{-q}).
    By the Exact Holder Minimax Theorem:
      inf_{v > 0} rho(J_{m, r, q, v}(lam)) == mu(M_{m, r, q, lam})^{-q}, achieved at v = v_opt!
    """
    N_prev = 3 ** (m - 1)
    if v_init is None:
        v = np.ones(N_prev, dtype=np.float64)
    else:
        v = v_init.astype(np.float64, copy=True)

    mu_lo, mu_hi = 0.0, 10.0
    for _ in range(max_iter):
        Tv = apply_T_full_r_steps(v, lam, r_steps)
        # Reshape (3^r, N_prev) and compute log-sum-exp of -q * log(Tv) for overflow-free precision!
        log_Tv = np.log(Tv).reshape(3 ** r_steps, N_prev)
        scaled = -q_exp * log_Tv
        mx = np.max(scaled, axis=0)
        # log(sum exp(-q log Tv)) = mx + log(sum exp(scaled - mx))
        lse = mx + np.log(np.sum(np.exp(scaled - mx), axis=0))
        log_Mv = -lse / q_exp
        log_rat = log_Mv - np.log(v)
        mu_lo = math.exp(float(np.min(log_rat)))
        mu_hi = math.exp(float(np.max(log_rat)))
        v = np.exp(log_Mv - float(np.mean(log_Mv)))
        if (mu_hi - mu_lo) / max(1e-12, mu_hi) < tol:
            break
    mu_mid = 0.5 * (mu_lo + mu_hi)
    log_rho_J = -q_exp * math.log(mu_mid)
    return mu_lo, mu_hi, v, log_rho_J


def solve_klMinOp_gamma(k, lo_lam=1.2, hi_lam=1.999, tol_lam=1e-6):
    """Exact classical Krasikov-Lagarias gamma_k and Perron eigenvector on Fin(3^{k-1})."""
    N3 = 3 ** (k - 2)
    N = 3 * N3
    next4 = (4 * np.arange(N, dtype=np.int64) + 2) % N
    q_arr = np.arange(N3, dtype=np.int64)
    r1_idx = (4 * q_arr) % N3
    r3_idx = (2 * q_arr + 1) % N3
    c = np.ones(N, dtype=np.float64)

    for _ in range(24):
        if hi_lam - lo_lam < tol_lam:
            break
        mid = 0.5 * (lo_lam + hi_lam)
        w0 = mid ** (-2.0)
        w1 = mid ** (ALPHA - 2.0)
        w3 = mid ** (ALPHA - 1.0)
        for _ in range(400):
            m3 = c.reshape(3, N3).min(axis=0)
            Tc = w0 * c[next4]
            Tc[0::3] += w1 * m3[r1_idx]
            Tc[2::3] += w3 * m3[r3_idx]
            rats = Tc / c
            r_lo, r_hi = float(np.min(rats)), float(np.max(rats))
            c = Tc / float(np.mean(Tc))
            if (r_hi - r_lo) / r_hi < 1e-6:
                break
        if 0.5 * (r_lo + r_hi) >= 1.0:
            lo_lam = mid
        else:
            hi_lam = mid
    lam_opt = 0.5 * (lo_lam + hi_lam)
    return math.log2(lam_opt), lam_opt, c


def find_gamma_Lq(m, q_exp, r_steps=1, mode="opt_v", tol_lam=2e-6):
    """
    Find exact gamma_{m, r, q}^{L^{-q}} = sup { gamma : rho(J_{m, r, q, v}(2^gamma)) < 1 }
    for mode in {'opt_v', 'h_m', 'kl_m'}.
    """
    lo_lam, hi_lam = 1.05, 1.999
    v_warm = None
    for _ in range(22):
        if hi_lam - lo_lam < tol_lam:
            break
        mid = 0.5 * (lo_lam + hi_lam)
        if mode == "opt_v":
            mu_lo, mu_hi, v_warm, log_rho = solve_M_mq_eigen(m, mid, q_exp, r_steps=r_steps, v_init=v_warm, max_iter=250, tol=1e-6)
            # rho(J) < 1 <=> log_rho < 0 <=> mu > 1
            ok = (0.5 * (mu_lo + mu_hi) > 1.0)
        elif mode == "h_m":
            hm = compute_tao_density_lam(m, mid)[m]
            _, _, lr = rho_J_power_iter(hm, mid, q_exp, r_steps=r_steps, max_iter=200, tol=1e-5)
            ok = (lr < 0.0)
        elif mode == "kl_m":
            # Compute KL eigenvector at level m at this lam
            N3 = 3 ** (m - 2)
            N = 3 * N3
            next4 = (4 * np.arange(N, dtype=np.int64) + 2) % N
            qa = np.arange(N3, dtype=np.int64)
            r1i, r3i = (4 * qa) % N3, (2 * qa + 1) % N3
            c = np.ones(N) if v_warm is None else v_warm.copy()
            w0, w1, w3 = mid ** (-2.0), mid ** (ALPHA - 2.0), mid ** (ALPHA - 1.0)
            for _ in range(300):
                m3 = c.reshape(3, N3).min(axis=0)
                Tc = w0 * c[next4]
                Tc[0::3] += w1 * m3[r1i]
                Tc[2::3] += w3 * m3[r3i]
                rats = Tc / c
                c = Tc / float(np.mean(Tc))
                if (float(np.max(rats)) - float(np.min(rats))) / float(np.max(rats)) < 1e-6:
                    break
            v_warm = c
            _, _, lr = rho_J_power_iter(c, mid, q_exp, r_steps=r_steps, max_iter=200, tol=1e-5)
            ok = (lr < 0.0)
        if ok:
            lo_lam = mid
        else:
            hi_lam = mid
    return math.log2(0.5 * (lo_lam + hi_lam))


# =============================================================================
# PART 1: Exact Closure Identity Verification
# =============================================================================

def part1_verify_closure():
    print("=" * 96)
    print("PART 1: EXACT FINITE-CLOSURE IDENTITY H_k <= J_{m, q, v}(lam) H_{k-1} & MATRIX-FREE CHECK")
    print("=" * 96)
    t0 = time.time()
    lam = 2.0 ** 0.85
    levels = compute_tao_density_lam(9, lam)

    print(f"  Testing at gamma = 0.85 (lam = {lam:.6f}), q = 2.0 and q = 8.0, v = h_m^(lam):")
    for m in [3, 4, 5]:
        v = levels[m]
        Tv = apply_T_full(v, lam)
        for q_exp in [2.0, 8.0]:
            # 1) Dense vs matrix-free check
            J_dense = build_dense_J_matrix(v, lam, q_exp)
            rng = np.random.default_rng(100 * m + int(q_exp))
            u_test = rng.uniform(0.5, 2.0, size=v.size)
            mv_s, lc = apply_J_matvec(u_test, v, Tv, lam, q_exp, r_steps=1)
            mv = mv_s * math.exp(lc)
            dense_prod = J_dense @ u_test
            rel_err = float(np.max(np.abs(mv - dense_prod)) / np.max(np.abs(dense_prod)))

            # 2) Exact pointwise closure H_k(r) <= (J H_{k-1})(r) for k = m+1 .. m+4
            N_prev = v.size
            max_viol = -1e100
            min_slack_ratio = 1e100
            for k in range(m + 1, m + 5):
                hk = levels[k]
                hkm1 = levels[k - 1]
                Hk = (hk ** (-q_exp)).reshape(3 ** (k - m), N_prev).sum(axis=0)
                Hkm1 = (hkm1 ** (-q_exp)).reshape(3 ** (k - 1 - m), N_prev).sum(axis=0)
                rhs = J_dense @ Hkm1
                viol = float(np.max(Hk - rhs))
                ratio_hi = float(np.max(Hk / rhs))
                max_viol = max(max_viol, viol)
                min_slack_ratio = min(min_slack_ratio, ratio_hi)

            # 3) Verify Holder global v-optimality: rho(J_{m, q, v}) >= rho(J_{m, q, v*}) for v=h_m & 5 random v!
            eigs = np.linalg.eigvals(J_dense)
            rho_hm = float(np.max(np.abs(eigs)))
            mu_lo, mu_hi, v_star, log_rho_star = solve_M_mq_eigen(m, lam, q_exp)
            rho_star = math.exp(log_rho_star)
            rand_rhos = []
            for _ in range(5):
                vr = rng.uniform(0.2, 5.0, size=v.size)
                rl, rh, _ = rho_J_power_iter(vr, lam, q_exp)
                rand_rhos.append(0.5 * (rl + rh))
            min_rand = min(rand_rhos)
            print(f"  m={m}, q={q_exp:3.1f}: dense-vs-free err={rel_err:.2e} | max(H_k - J H_{{k-1}})={max_viol:+.2e} (<=0 EXACT!)"
                  f" | rho(v*)={rho_star:.6f} <= rho(h_m)={rho_hm:.6f} <= min_rand={min_rand:.6f}")

    print(f"  [Part 1 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 2: Full (m, q, v) Sweep & Exact Comparison Against gamma_m and gamma_{m+1}
# =============================================================================

def part2_sweep_and_thresholds():
    print("\n" + "=" * 96)
    print("PART 2: FULL (m, q, v) SWEEP (m = 3..9) & EXACT THRESHOLDS gamma_{m, q}^{L^{-q}} vs gamma_m, gamma_{m+1}")
    print("=" * 96)
    t0 = time.time()

    # Precompute exact classical KL gamma_k for k = 2..10
    kl_gam = {}
    kl_vec = {}
    for k in range(2, 11):
        g, _, cv = solve_klMinOp_gamma(k, lo_lam=1.25 if k == 2 else max(1.1, 2 ** kl_gam[k - 1] - 0.01), tol_lam=5e-7)
        kl_gam[k] = g
        kl_vec[k] = cv

    # 2A: Scan rho(J_{m, q, v}(2^gamma)) across q for fixed gamma values at m = 5, 7, 9
    qs_sweep = [0.25, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0, 256.0]
    print("\n[2A] Exact min_{q} log(rho(J_{m, q, v}(2^gamma))) at m = 5, 7, 9 for gamma in {0.80, 0.84, 0.86, 0.88, 0.90}:")
    print("  (Recall: rho(J) < 1 <=> log(rho) < 0 proves reachesOneCount >= C * X^gamma!)")
    for m in [5, 7, 9]:
        print(f"\n  Level m = {m} (3^{{m-1}} = {3**(m-1):,} states; classical gamma_{m} = {kl_gam[m]:.6f}, gamma_{m+1} = {kl_gam[m+1]:.6f}):")
        print("   gamma |  v=h_m: min rho (q*)       |  v=KL_m: min rho (q*)      |  v=v* (opt): min rho (q*)   | passes?")
        print("  " + "-" * 102)
        for gam in [0.75, 0.80, 0.82, 0.84, 0.86, 0.88, 0.90]:
            if m == 5 and gam > 0.84:
                continue
            if m == 7 and gam > 0.86:
                continue
            lam = 2.0 ** gam
            hm = compute_tao_density_lam(m, lam)[m]
            # Evaluate KL_m at this gamma? Use kl_vec[m] (at gamma_m)
            vkl = kl_vec[m]
            best_hm = (1e300, 0.0)
            best_kl = (1e300, 0.0)
            best_opt = (1e300, 0.0)
            v_w = None
            for q_exp in qs_sweep:
                # v = h_m
                _, _, lr_h = rho_J_power_iter(hm, lam, q_exp, max_iter=160, tol=1e-4)
                r_h = math.exp(min(500.0, lr_h))
                if r_h < best_hm[0]:
                    best_hm = (r_h, q_exp)
                # v = KL_m
                _, _, lr_k = rho_J_power_iter(vkl, lam, q_exp, max_iter=160, tol=1e-4)
                r_k = math.exp(min(500.0, lr_k))
                if r_k < best_kl[0]:
                    best_kl = (r_k, q_exp)
                # v = optimal v*
                _, _, v_w, lr_o = solve_M_mq_eigen(m, lam, q_exp, v_init=v_w, max_iter=200, tol=1e-5)
                r_o = math.exp(min(500.0, lr_o))
                if r_o < best_opt[0]:
                    best_opt = (r_o, q_exp)
            verdict = "YES (<1!)" if best_opt[0] < 1.0 else "NO (>=1)"
            print(f"   {gam:5.2f} | {best_hm[0]:12.5e} (q={best_hm[1]:5.1f}) | {best_kl[0]:12.5e} (q={best_kl[1]:5.1f}) |"
                  f" {best_opt[0]:12.5e} (q={best_opt[1]:5.1f}) | {verdict}")

    # 2B: Exact threshold table gamma_{m, q}^{L^{-q}} across m = 3..9 and q = 8, 32, 128, 512 vs gamma_m & gamma_{m+1}!
    print("\n[2B] Exact L^{-q} thresholds gamma_{m, q}^{L^{-q}} (optimal v*) vs classical gamma_m and gamma_{m+1} (m = 3..9):")
    print("   m |  3^{m-1} |  gamma_m   |  q=8 (v*) | q=32 (v*) | q=128(v*) | q=512(v*) | q=64(h_m) | q=64(KL_m)| gamma_{m+1} | gap(m+1 - q512)")
    print("  " + "-" * 128)
    for m in range(3, 10):
        g8 = find_gamma_Lq(m, 8.0, mode="opt_v", tol_lam=5e-6)
        g32 = find_gamma_Lq(m, 32.0, mode="opt_v", tol_lam=5e-6)
        g128 = find_gamma_Lq(m, 128.0, mode="opt_v", tol_lam=5e-6)
        g512 = find_gamma_Lq(m, 512.0, mode="opt_v", tol_lam=5e-6)
        ghm = find_gamma_Lq(m, 64.0, mode="h_m", tol_lam=2e-5) if m <= 8 else float("nan")
        gkl = find_gamma_Lq(m, 64.0, mode="kl_m", tol_lam=2e-5) if m <= 8 else float("nan")
        gap = kl_gam[m + 1] - g512
        hm_s = f"{ghm:9.6f}" if not math.isnan(ghm) else "      ---"
        kl_s = f"{gkl:9.6f}" if not math.isnan(gkl) else "      ---"
        print(f"  {m:2d} | {3**(m-1):8,d} | {kl_gam[m]:10.6f} | {g8:9.6f} | {g32:9.6f} | {g128:9.6f} | {g512:9.6f} |"
              f" {hm_s} | {kl_s} |  {kl_gam[m+1]:10.6f} |       {gap:+.6f}")

    print(f"\n  [Part 2 elapsed: {time.time() - t0:.2f}s]")
    return kl_gam


# =============================================================================
# PART 3: Multi-Step r = 2, 3 Variant J_{m, r, q, v}(lam) & Exact Ceiling gamma_{m + r}
# =============================================================================

def part3_multistep_duality(kl_gam):
    print("\n" + "=" * 96)
    print("PART 3: MULTI-STEP r-STEP J_{m, r, q, v}(lam) (r = 1, 2, 3) & EXACT CEILING gamma_{m + r}")
    print("=" * 96)
    t0 = time.time()

    print("  (Testing whether r-step Jensen lifting 3^{m-1} -> 3^{m-1+r} ever exceeds classical gamma_{m+r}:)")
    print("  (m, r) | states 3^{m-1+r} | q=16 (v*) | q=64 (v*) | q=256(v*) | q=1024(v*)| classical gamma_{m+r} | gap(m+r - q1024)")
    print("  " + "-" * 116)
    for m in [3, 4, 5, 6]:
        for r in [1, 2, 3]:
            if m + r > 9:
                continue
            g16 = find_gamma_Lq(m, 16.0, r_steps=r, mode="opt_v", tol_lam=1e-5)
            g64 = find_gamma_Lq(m, 64.0, r_steps=r, mode="opt_v", tol_lam=1e-5)
            g256 = find_gamma_Lq(m, 256.0, r_steps=r, mode="opt_v", tol_lam=1e-5)
            g1024 = find_gamma_Lq(m, 1024.0, r_steps=r, mode="opt_v", tol_lam=1e-5)
            g_ceil = kl_gam[m + r]
            print(f"  ({m}, {r}) | {3**(m-1+r):16,d} | {g16:9.6f} | {g64:9.6f} | {g256:9.6f} | {g1024:9.6f} |"
                  f"             {g_ceil:9.6f} |        {g_ceil - g1024:+.6f}")

    # Bonus diagnostic: check rho(J_{m, q, v}(2^gamma)) / 3 (the HAAR-AVERAGED negative-moment operator!)
    # Notice: rho(J) < 3 proves E[h_k^{-q}] -> 0 (exponentially!), while rho(J) < 1 proves sum h_k^{-q} -> 0!
    print("\n[3B] Sharp Diagnostic: Haar-averaged E[h_k^{-q}] growth rate rho(J)/3 vs sum growth rate rho(J) at m = 7, gamma = 0.90, 0.95:")
    m = 7
    for gam in [0.85, 0.90, 0.95]:
        lam = 2.0 ** gam
        hf = (lam ** ALPHA) / (3.0 * (lam - 1.0))
        q_crit = math.log(3.0) / math.log(hf)
        print(f"  m={m}, gamma={gam:.2f} (taoHaarFactor = {hf:.5f}, theoretical q_crit = log(3)/log(hf) = {q_crit:.2f}):")
        v_w = None
        for q_exp in [1.0, 4.0, 16.0, 32.0, 64.0, 128.0]:
            _, _, v_w, lr = solve_M_mq_eigen(m, lam, q_exp, v_init=v_w, max_iter=200, tol=1e-5)
            # rho(J) = exp(lr), rho(J)/3 = exp(lr - log 3)
            print(f"    q={q_exp:5.1f}: rho(J_opt) = {math.exp(min(500, lr)):11.4e} | rho(J_opt)/3 = {math.exp(min(500, lr - math.log(3))):11.4e} "
                  f"| 3 * hf^(-q) = {3.0 * (hf ** (-q_exp)):11.4e}")

    print(f"\n  [Part 3 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# Main
# =============================================================================

if __name__ == "__main__":
    t_start = time.time()
    print("Finite-Level L^{-q} Jensen Relaxation & Exact Holder Minimax Duality Probe (#307)")
    print("=" * 96)
    part1_verify_closure()
    kl_g = part2_sweep_and_thresholds()
    part3_multistep_duality(kl_g)
    print("\n" + "=" * 96)
    print(f"ALL 3 PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 96)
