#!/usr/bin/env python3
"""
wall1_harnack_cone_and_rat_certs_probe.py
=========================================
Report AI Probe (#498):

  PART 1 — [AI1] Does the lift_3-Invariant Harnack Cone H(m_min, m_max) Escape Barriers 1-7 for Z_k(-q)?
    [AI1-1] Exact parameterization of H(m_min, m_max) via sibling triples M_j(a, .) in [m_min, m_max]^3, sum = 3.
            Test BOTH:
              (a) Structured cold multiplicative-cascade adversaries inside H(m_min, m_max) (i.i.d. extremal,
                  -4/5-aligned, 1/20-aligned, 1-mod-3 / U_0-orbit aligned, B-preimage aligned) with HUGE E[f^{-q}]!
              (b) Exact projected gradient ascent (with analytic gradients!) maximizing BOTH:
                    - ratio R_q(f) = E[(L f)^{-q}] / E[f^{-q}], AND
                    - Foster-Lyapunov asymptotic ratio R_q(f) restricted to LARGE E[f^{-q}] (via penalty or fixed base level)
                  for K_lam (lam = 2.0, H(0.358, 1.535) and H(2/7, 11/7)) and L_kl (gamma = 0.90, 1.00)
                  across q in {0.05, 0.1, 0.25, 0.5, 1.0, 2.0} and m = 1, 2, 3 steps!
    [AI1-2] U_0-orbit lower-tail decorrelation on actual trajectory h_k = taoDensity(2.0) (k = 8..13):
            P(h_k(r) <= eps & h_k(4r) <= eps) / P(h_k(r) <= eps)^2 and same for B h_{k-1} across eps in {0.5, 0.3, 0.2, 0.1}!

  PART 2 — [AI2] 100% Exact Rational (fractions.Fraction, ZERO float!) Witnesses for Wall1SobolevAndSpectralGap.lean:
    [AI2-1] Exact rational [min M_k, max M_k] for taoDensity (lam = 2) at k = 2, 3, 4 (and k = 5) via exact U_0 cycle formula!
    [AI2-2] Exact rational fiber-mean-zero L^infty contraction norm ||K_lam^m|_{fib-0}||_{inf->inf} < 1 at:
              - lam = 6/5 (m = 2)
              - lam = 4/3 (m = 3)
            with exact numerator/denominator and strict < 1 verification!
    [AI2-3] Exact rational min h_{m+1} for taoDensity (lam = 2) at m = 1, 2, 3, 4, 5 (k = 2..6) for 3-line Fekete lower bound!

Output: experiments/wall1_harnack_cone_and_rat_certs_out.txt (plus experiments/REPORT.md §11.39)
"""

import math
import time
from fractions import Fraction
import numpy as np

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
    return h, b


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


def build_tao_K_matrix(n_in, lam):
    N_in = 3 ** n_in
    N_out = 3 * N_in
    w4, w1, w3 = tao_norm_weights(lam)
    B = np.zeros((N_out, N_in), dtype=np.float64)
    for q in range(N_in):
        B[3 * q, (4 * q) % N_in] = w1
        B[3 * q + 2, (2 * q + 1) % N_in] = w3
    A = np.eye(N_out, dtype=np.float64)
    for i in range(N_out):
        A[i, (4 * i + 2) % N_out] -= w4
    return np.linalg.solve(A, B)


def build_kl_L_matrix(n_in, lam):
    N_in = 3 ** n_in
    N_out = 3 * N_in
    u4, u1, u3 = kl_weights(lam)
    M = np.zeros((N_out, N_in), dtype=np.float64)
    for i in range(N_out):
        M[i, (4 * i + 2) % N_in] += u4
    for q in range(N_in):
        M[3 * q, (4 * q) % N_in] += u1
        M[3 * q + 2, (2 * q + 1) % N_in] += u3
    return M


# =============================================================================
# Exact Harnack Cone H(m_min, m_max) Projection & Cascade Builders
# =============================================================================

def proj_box_simplex_3(triples, m_min, m_max):
    """
    Exact Euclidean projection of an array of shape (K, 3) onto
      {x in [m_min, m_max]^3 : x_0 + x_1 + x_2 = 3}.
    Uses exact Lagrange multiplier nu via 15-step bisection on sum(clip(x - nu, m_min, m_max)) = 3.
    """
    lo = np.min(triples, axis=1) - m_max - 1.0
    hi = np.max(triples, axis=1) - m_min + 1.0
    for _ in range(40):
        mid = 0.5 * (lo + hi)
        s = np.sum(np.clip(triples - mid[:, None], m_min, m_max), axis=1)
        lo = np.where(s > 3.0, mid, lo)
        hi = np.where(s <= 3.0, mid, hi)
    nu = 0.5 * (lo + hi)
    return np.clip(triples - nu[:, None], m_min, m_max)


def cascade_from_M_list(M_list):
    """Build f on Fin(3^k) from list [M_1, M_2, ..., M_k] where M_j has shape (3^{j-1}, 3)."""
    f = np.array([1.0], dtype=np.float64)
    for Mj in M_list:
        # Mj[a, s] multiplies f[a] to give child at index a + s * 3^{j-1} -> transpose (3, N_prev) then ravel!
        f = (Mj.T * f[None, :]).reshape(-1)
    return f


def verify_in_harnack(f, k, m_min, m_max, tol=1e-7):
    assert abs(float(np.mean(f)) - 1.0) < 1e-6
    cur = f.copy()
    for j in range(k, 0, -1):
        sibs = cur.reshape(3, -1)
        par = np.mean(sibs, axis=0)
        rat = sibs / par[None, :]
        assert float(np.min(rat)) >= m_min - tol and float(np.max(rat)) <= m_max + tol, \
            f"Harnack violation at level {j}: [{np.min(rat):.6f}, {np.max(rat):.6f}]"
        cur = par


def make_extremal_cascade(k, m_min, m_max, mode="iid_fixed_slot", rng=None):
    """
    Build structured cold multiplicative-cascade adversaries inside H(m_min, m_max)!
    Extreme triple with mean 1: (m_min, 3 - m_min - m_max, m_max) [valid since m_min + m_max < 3 and 3-m_min-m_max in [m_min, m_max]].
    """
    mid_val = 3.0 - m_min - m_max
    assert m_min <= mid_val <= m_max
    M_list = []
    # Precompute target 3-adic digits if aligned to a specific residue:
    # -4/5 in Fin(3^k) (index i corresponding to r = 3i+2, or raw i = -4/5 mod 3^k -> r = 3(-4/5)+2 = -2/5!)
    # Cold spot 1/20 -> i = -13/20 mod 3^k!
    # Hot spot -1 -> i = 3^k - 1!
    for j in range(1, k + 1):
        N_prev = 3 ** (j - 1)
        Mj = np.zeros((N_prev, 3), dtype=np.float64)
        if mode == "iid_slot0":
            # Put m_min in slot 0 EVERYWHERE (cold at i = 0, i.e., r = 2!)
            Mj[:, 0] = m_min
            Mj[:, 1] = mid_val
            Mj[:, 2] = m_max
        elif mode == "iid_slot1":
            # Put m_min in slot 1 EVERYWHERE (cold at i = (3^k-1)/2 = -1/2!)
            Mj[:, 0] = mid_val
            Mj[:, 1] = m_min
            Mj[:, 2] = m_max
        elif mode == "iid_random":
            # Random permutation of (m_min, mid_val, m_max) at every parent a!
            vals = np.array([m_min, mid_val, m_max])
            for a in range(N_prev):
                Mj[a] = vals[rng.permutation(3)]
        elif mode == "align_neg4_5":
            # Cold digit at -4/5 mod 3^j (index i = (-4 * inv(5, 3^j)) % 3^j)
            targ = (-4 * pow(5, -1, 3 ** j)) % (3 ** j)
            s_cold = targ // N_prev
            Mj[:, :] = mid_val
            Mj[:, s_cold] = m_min
            Mj[:, (s_cold + 1) % 3] = m_max
        elif mode == "align_1_20":
            # Cold digit at i = (-13 * inv(20, 3^j)) % 3^j (r = 1/20 mod 3^{j+1}!)
            targ = (-13 * pow(20, -1, 3 ** j)) % (3 ** j)
            s_cold = targ // N_prev
            Mj[:, :] = mid_val
            Mj[:, s_cold] = m_min
            Mj[:, (s_cold + 1) % 3] = m_max
        elif mode == "align_neg1":
            # Cold digit at i = -1 (slot 2 EVERYWHERE!)
            Mj[:, 0] = m_max
            Mj[:, 1] = mid_val
            Mj[:, 2] = m_min
        elif mode == "single_cold_neg4_5":
            # ONLY put m_min along the SINGLE path -4/5 (and 1 everywhere else!)
            Mj[:, :] = 1.0
            targ = (-4 * pow(5, -1, 3 ** j)) % (3 ** j)
            a_t = targ % N_prev
            s_c = targ // N_prev
            Mj[a_t, s_c] = m_min
            Mj[a_t, (s_c + 1) % 3] = mid_val
            Mj[a_t, (s_c + 2) % 3] = m_max
        elif mode == "single_cold_1_20":
            Mj[:, :] = 1.0
            targ = (-13 * pow(20, -1, 3 ** j)) % (3 ** j)
            a_t = targ % N_prev
            s_c = targ // N_prev
            Mj[a_t, s_c] = m_min
            Mj[a_t, (s_c + 1) % 3] = mid_val
            Mj[a_t, (s_c + 2) % 3] = m_max
        M_list.append(Mj)
    return cascade_from_M_list(M_list)


def optimize_harnack_pga(L_mat, k, q, m_min, m_max, n_restarts=6, n_steps=180, min_Z_target=None, seed=498):
    """
    Exact projected gradient ascent maximizing R_q(f) = E[(L f)^{-q}] / E[f^{-q}]
    over f in H(m_min, m_max) (parameterized by M_1..M_k).
    If min_Z_target is given, maximizes R_q(f) among cascades pushed to HIGH Z_in >= min_Z_target
    (testing Foster-Lyapunov drift: does R_q(f) stay > 1 even when Z_in is HUGE?!).
    """
    rng = np.random.default_rng(seed)
    N_in = 3 ** k
    N_out = L_mat.shape[0]
    best_R = 0.0
    best_Zin = 0.0
    best_Zout = 0.0

    for trial in range(n_restarts):
        # Initialize M_list
        M_list = []
        for j in range(1, k + 1):
            N_prev = 3 ** (j - 1)
            if trial == 0:
                # Start near extremal random cascade (HUGE Z_in!)
                raw = rng.uniform(m_min, m_max, size=(N_prev, 3))
                # Push towards corners
                raw = np.where(raw < 1.0, m_min, m_max)
            elif trial == 1:
                # Start near flat 1 + tiny noise (checks near-1 max)
                raw = 1.0 + rng.normal(0.0, 0.05, size=(N_prev, 3))
            elif trial == 2:
                # Start from -4/5 aligned extremal cascade
                mid_val = 3.0 - m_min - m_max
                targ = (-4 * pow(5, -1, 3 ** j)) % (3 ** j)
                sc = targ // N_prev
                raw = np.full((N_prev, 3), mid_val)
                raw[:, sc] = m_min
                raw[:, (sc + 1) % 3] = m_max
                raw += rng.normal(0.0, 0.02, size=(N_prev, 3))
            else:
                raw = rng.uniform(m_min, m_max, size=(N_prev, 3))
            M_list.append(proj_box_simplex_3(raw, m_min, m_max))

        lr = 0.35
        for step in range(n_steps):
            # Forward pass keeping prefix products f_0..f_k
            f_levels = [np.array([1.0], dtype=np.float64)]
            for Mj in M_list:
                f_levels.append((Mj.T * f_levels[-1][None, :]).reshape(-1))
            f = f_levels[-1]
            Lf = L_mat @ f
            Z_in = float(np.mean(f ** (-q)))
            Z_out = float(np.mean(Lf ** (-q)))
            R = Z_out / Z_in

            if min_Z_target is None or Z_in >= min_Z_target:
                if R > best_R:
                    best_R, best_Zin, best_Zout = R, Z_in, Z_out

            # Objective: log R = log Z_out - log Z_in (+ bonus if Z_in < min_Z_target to drive into high-Z regime!)
            # d(log Z_out)/df = (-q / (N_out * Z_out)) * L^T (Lf^{-q-1})
            # d(log Z_in)/df  = (-q / (N_in * Z_in)) * f^{-q-1}
            g_out = (-q / (N_out * Z_out)) * (L_mat.T @ (Lf ** (-q - 1.0)))
            g_in = (-q / (N_in * Z_in)) * (f ** (-q - 1.0))
            if min_Z_target is not None and Z_in < min_Z_target:
                # Push Z_in UP strongly while still increasing R
                grad_f = g_out - g_in + 2.0 * g_in  # +g_in pushes Z_in UP!
            else:
                grad_f = g_out - g_in

            # Backpropagate grad_f through the cascade f_j = (M_j^T * f_{j-1}).reshape(-1)!
            g_cur = grad_f
            grads_M = [None] * k
            for j in range(k - 1, -1, -1):
                # g_cur has shape (3 * N_prev,) -> reshape (3, N_prev)
                G = g_cur.reshape(3, -1)
                f_prev = f_levels[j]
                grads_M[j] = (G * f_prev[None, :]).T  # shape (N_prev, 3)
                g_cur = np.sum(G * M_list[j].T, axis=0)

            # Normalized gradient ascent step
            gnorm = math.sqrt(sum(float(np.sum(gm * gm)) for gm in grads_M))
            if gnorm < 1e-14:
                break
            step_sz = lr * (0.985 ** step) / gnorm
            for j in range(k):
                M_list[j] = proj_box_simplex_3(M_list[j] + step_sz * grads_M[j], m_min, m_max)

    return best_R, best_Zin, best_Zout


def part1_harnack_cone_barrier_test():
    print("=" * 114)
    print("PART 1: [AI1] DOES THE lift_3-INVARIANT HARNACK CONE H(m_min, m_max) ESCAPE BARRIERS 1-7 FOR Z_k(-q)?")
    print("=" * 114)
    t0 = time.time()

    # [AI1-1a] Structured cold multiplicative-cascade adversaries inside H(m_min, m_max) at k = 7 (N = 2,187) & k = 9 (N = 19,683)!
    print("\n[AI1-1a] Structured Cold Cascades Inside H(m_min, m_max) at HIGH E[f^{-q}] (Testing Foster-Lyapunov Drift!):")
    print("  (Note: f = 1 gives R_q(1) = Z_2(-q) > 1 trivially; the REAL test is whether R_q(f) = E[(L f)^{-q}]/E[f^{-q}] < 1 when E[f^{-q}] >> 1!)")
    rng = np.random.default_rng(498)
    for lbl, is_tao, lam, m_min, m_max in [
        ("K_lam (lam=2.0, H(0.3585, 1.5342))", True, 2.0, 0.3585, 1.5342),
        ("K_lam (lam=2.0, H(2/7, 11/7))     ", True, 2.0, 2.0 / 7.0, 11.0 / 7.0),
        ("L_kl  (gam=0.90, H(0.2803, 1.686))", False, 2.0 ** 0.90, 0.2803, 1.6861),
        ("L_kl  (gam=1.00, H(0.2500, 1.750))", False, 2.0, 0.25, 1.75),
    ]:
        print(f"\n  --- {lbl} (k = 8, N_in = 3^8 = 6,561 -> N_out = 19,683) ---")
        print("  cascade adversary     |   Z_in(-0.5)  | R(-0.5) |   Z_in(-1.0)   | R(-1.0) |    Z_in(-2.0)    | R(-2.0) | R(-0.10)")
        print("  " + "-" * 114)
        for mode in ["iid_slot0", "iid_slot1", "align_neg4_5", "align_1_20", "align_neg1", "iid_random", "single_cold_neg4_5"]:
            f = make_extremal_cascade(8, m_min, m_max, mode=mode, rng=rng)
            verify_in_harnack(f, 8, m_min, m_max)
            Lf = solve_tao_norm_step(f, lam)[0] if is_tao else kl_step(f, lam)
            vals = {}
            for qv in [0.10, 0.50, 1.00, 2.00]:
                zi = float(np.mean(f ** (-qv)))
                zo = float(np.mean(Lf ** (-qv)))
                vals[qv] = (zi, zo / zi)
            print(f"  {mode:21s} | {vals[0.5][0]:13.4f} | {vals[0.5][1]:7.5f} | {vals[1.0][0]:14.3f} | {vals[1.0][1]:7.5f} | {vals[2.0][0]:16.2f} | {vals[2.0][1]:7.5f} | {vals[0.1][1]:8.5f}")

    # [AI1-1b] Projected Gradient Ascent inside H(m_min, m_max) at k = 4 (N=81) & k = 5 (N=243) across 1, 2, 3 steps!
    print("\n[AI1-1b] EXACT PROJECTED GRADIENT ASCENT INSIDE H(m_min, m_max) — BOTH UNCONSTRAINED & HIGH-Z_in REGIME (k = 4, N = 81):")
    print("  Testing Foster-Lyapunov Drift: sup_{f in H, Z_in >= Z_thresh} E[(L^m f)^{-q}] / E[f^{-q}] vs 1.0!")
    for lbl, is_tao, lam, m_min, m_max in [
        ("K_2   (lam=2.0, H(0.3585, 1.5342))", True, 2.0, 0.3585, 1.5342),
        ("L_kl  (gam=0.90, H(0.2803, 1.686))", False, 2.0 ** 0.90, 0.2803, 1.6861),
        ("L_kl  (gam=1.00, H(0.2500, 1.750))", False, 2.0, 0.25, 1.75),
    ]:
        print(f"\n  --- {lbl} ---")
        k_opt = 4
        L1 = build_tao_K_matrix(k_opt, lam) if is_tao else build_kl_L_matrix(k_opt, lam)
        L2 = (build_tao_K_matrix(k_opt + 1, lam) if is_tao else build_kl_L_matrix(k_opt + 1, lam)) @ L1
        L3 = (build_tao_K_matrix(k_opt + 2, lam) if is_tao else build_kl_L_matrix(k_opt + 2, lam)) @ L2
        print("    q  |  m=1 max R (any f) | m=1 max R (HIGH Z_in) [Z_in]    | m=2 R^{1/2} (HIGH Z_in) | m=3 R^{1/3} (HIGH Z_in)")
        print("  " + "-" * 108)
        for qv in [0.10, 0.25, 0.50, 1.00, 2.00]:
            # Compute Z_in of an extremal k=4 cascade to set a genuinely HIGH Z_in threshold!
            mid_v = 3.0 - m_min - m_max
            psi_ext = (m_min ** (-qv) + mid_v ** (-qv) + m_max ** (-qv)) / 3.0
            z_thresh = 0.85 * (psi_ext ** k_opt)
            r1_any, _, _ = optimize_harnack_pga(L1, k_opt, qv, m_min, m_max, n_restarts=3, n_steps=100, min_Z_target=None)
            r1_hi, zi1, _ = optimize_harnack_pga(L1, k_opt, qv, m_min, m_max, n_restarts=4, n_steps=140, min_Z_target=z_thresh)
            r2_hi, _, _ = optimize_harnack_pga(L2, k_opt, qv, m_min, m_max, n_restarts=3, n_steps=110, min_Z_target=z_thresh)
            r3_hi, _, _ = optimize_harnack_pga(L3, k_opt, qv, m_min, m_max, n_restarts=3, n_steps=110, min_Z_target=z_thresh)
            print(f"  {qv:4.2f} |       {r1_any:8.5f}     |     {r1_hi:8.5f}    [Z={zi1:8.3f}] |         {r2_hi**0.5:8.5f}        |         {r3_hi**(1/3):8.5f}")

    # [AI1-1d] ULTIMATE STRESS TEST: U_0-Orbit + w_1-Preimage Coordinated Cold Cascades Inside H(0.3585, 1.5342) (k = 6, 8, 10)!
    #   Can putting m_min along an ENTIRE U_0-orbit {U_0^t(0)} (and its w_1-preimages) push E[(K_2 f)^{-q}]/E[f^{-q}] > 1 at HUGE Z_in?!
    print("\n[AI1-1d] ULTIMATE STRESS TEST — U_0-ORBIT & w_1-FIXED-POINT COORDINATED HARNACK CASCADES FOR K_2 (k = 6, 8, 10):")
    m_min_t, m_max_t = 0.3585, 1.5342
    mid_t = 3.0 - m_min_t - m_max_t
    pair_cold = (3.0 - m_max_t) / 2.0  # = 0.7329 (valid when 2 siblings want to be cold!)
    for k_st in [6, 8, 10]:
        N_st = 3 ** k_st
        # Build targeted cold sets at depth k_st:
        # (A) U_0-orbit of 0 of length L_orb in {3, 9, 27}
        for L_orb in [3, 9, 27]:
            orb = set()
            u = 0
            for _ in range(L_orb):
                orb.add(u)
                u = (4 * u + 2) % N_st
            # Also build variant (B): orbit + its 1-step & 2-step B-images/preimages (4^{-1} u, etc.)
            # Build valid M_1..M_{k_st} pushing every sibling containing a point in `orb` as cold as allowed by [m_min, m_max]!
            M_list = []
            for j in range(1, k_st + 1):
                mod_j = 3 ** j
                N_prev = 3 ** (j - 1)
                orb_j = set(x % mod_j for x in orb)
                Mj = np.ones((N_prev, 3), dtype=np.float64)
                for a in range(N_prev):
                    hits = [s for s in range(3) if (a + s * N_prev) in orb_j]
                    if len(hits) == 1:
                        s0 = hits[0]
                        Mj[a, s0] = m_min_t
                        Mj[a, (s0 + 1) % 3] = mid_t
                        Mj[a, (s0 + 2) % 3] = m_max_t
                    elif len(hits) == 2:
                        s_hot = [s for s in range(3) if s not in hits][0]
                        Mj[a, hits[0]] = pair_cold
                        Mj[a, hits[1]] = pair_cold
                        Mj[a, s_hot] = m_max_t
                M_list.append(Mj)
            f_orb = cascade_from_M_list(M_list)
            verify_in_harnack(f_orb, k_st, m_min_t, m_max_t)
            Kf_orb, _ = solve_tao_norm_step(f_orb, 2.0)
            r05 = float(np.mean(Kf_orb ** (-0.5))) / float(np.mean(f_orb ** (-0.5)))
            zi1 = float(np.mean(f_orb ** (-1.0)))
            r10 = float(np.mean(Kf_orb ** (-1.0))) / zi1
            zi2 = float(np.mean(f_orb ** (-2.0)))
            r20 = float(np.mean(Kf_orb ** (-2.0))) / zi2
            zi4 = float(np.mean(f_orb ** (-4.0)))
            r40 = float(np.mean(Kf_orb ** (-4.0))) / zi4
            print(f"  k={k_st:2d} U_0-orb(0, L={L_orb:2d}): Z(-1)={zi1:7.3f} R(-1)={r10:.5f} | Z(-2)={zi2:10.2f} R(-2)={r20:.5f} | Z(-4)={zi4:12.1f} R(-4)={r40:.5f} | R(-0.5)={r05:.5f}")

    # Also test exact k = 5 (N = 243) PGA for K_2 at q = 1.0, 2.0, 4.0 to see if ANY adversary in H(0.3585, 1.5342) exceeds 1!
    print("\n  Exact k = 5 (N = 243) PGA Stress Test for K_2 inside H(0.3585, 1.5342) (HIGH Z_in):")
    L1_5 = build_tao_K_matrix(5, 2.0)
    for qv in [0.50, 1.00, 2.00, 4.00]:
        psi_ext = (m_min_t ** (-qv) + mid_t ** (-qv) + m_max_t ** (-qv)) / 3.0
        z_th = 0.5 * (psi_ext ** 5)
        r_hi, zi_hi, zo_hi = optimize_harnack_pga(L1_5, 5, qv, m_min_t, m_max_t, n_restarts=4, n_steps=160, min_Z_target=z_th, seed=777)
        print(f"    k=5, q={qv:4.2f}: max R_q (Z_in >= {z_th:9.2f}) = {r_hi:.5f}  [achieved Z_in={zi_hi:10.2f} -> Z_out={zo_hi:10.2f}]")

    # [AI1-1c] Crucial check: Track E[(K_2^m f)^{-q}] / E[f^{-q}] for m = 1..5 starting from a HUGE-Z_in extremal Harnack cascade at k = 7!
    print("\n[AI1-1c] MULTI-STEP CONTRACTION TEST ON HUGE-Z_in HARNACK CASCADES (f_0 in H(0.3585, 1.5342), k=7 -> apply K_2^m, m=1..5):")
    for mode in ["iid_slot0", "align_neg4_5", "align_1_20", "align_neg1", "iid_random"]:
        f = make_extremal_cascade(7, 0.3585, 1.5342, mode=mode, rng=rng)
        z0_1 = float(np.mean(f ** (-1.0)))
        z0_05 = float(np.mean(f ** (-0.5)))
        cur = f.copy()
        seq1 = [f"m=0:{z0_1:.2f}"]
        seq05 = [f"m=0:{z0_05:.3f}"]
        for m in range(1, 6):
            cur, _ = solve_tao_norm_step(cur, 2.0)
            seq1.append(f"m={m}:{float(np.mean(cur ** (-1.0))):.2f}")
            seq05.append(f"m={m}:{float(np.mean(cur ** (-0.5))):.3f}")
        print(f"  {mode:14s} q=1.0: " + " -> ".join(seq1))
        print(f"  {mode:14s} q=0.5: " + " -> ".join(seq05))

    # [AI1-2] U_0-Orbit Lower-Tail Decorrelation Check on actual trajectory h_k = taoDensity(2.0) (k = 8..13)!
    print("\n[AI1-2] U_0-ORBIT LOWER-TAIL CORRELATION ON ACTUAL taoDensity(2.0) (k = 8..13):")
    print("  Corr(eps) := P(X(r)<=eps & X(4r)<=eps) / P(X(r)<=eps)^2  (< 1 = NEGATIVE correlation / squashing! 1 = independent!)")
    h = np.array([1.0], dtype=np.float64)
    for k in range(2, 14):
        h, b = solve_tao_norm_step(h, 2.0)
        if k in (8, 10, 12, 13):
            N = h.size
            perm = (4 * np.arange(N, dtype=np.int64) + 2) % N
            h_u0 = h[perm]
            b_u0 = b[perm]
            parts_h = []
            parts_b = []
            for eps in [0.5, 0.3, 0.2, 0.1]:
                ph = float(np.mean(h <= eps))
                ph2 = float(np.mean((h <= eps) & (h_u0 <= eps)))
                ch = ph2 / (ph * ph) if ph > 0 else 0.0
                parts_h.append(f"eps={eps}:{ch:5.3f}(P={ph:.4f})")
                pb = float(np.mean(b <= eps))
                pb2 = float(np.mean((b <= eps) & (b_u0 <= eps)))
                cb = pb2 / (pb * pb) if pb > 0 else 0.0
                parts_b.append(f"eps={eps}:{cb:5.3f}(P={pb:.4f})")
            print(f"  k={k:2d} h_k: " + " | ".join(parts_h))
            print(f"  k={k:2d} B h: " + " | ".join(parts_b))

    print(f"\n  [Part 1 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 2: [AI2] 100% Exact Rational (fractions.Fraction) Witnesses for Wall1SobolevAndSpectralGap.lean
# =============================================================================

def tao_norm_weights_exact(lam_frac):
    w4 = Fraction(1, 1) / (lam_frac * lam_frac)
    w1 = 3 * (lam_frac - 1) / (lam_frac * lam_frac)
    w3 = 3 * (lam_frac - 1) / lam_frac
    return w4, w1, w3


def solve_tao_exact(h_prev, lam_frac, check_martingale=False):
    """
    100% EXACT rational solution of (I - w4 U_0) h = B h_prev using exact U_0 cycle decomposition!
    ZERO matrix inversion, ZERO floating point!
    """
    w4, w1, w3 = tao_norm_weights_exact(lam_frac)
    N_prev = len(h_prev)
    N = 3 * N_prev
    b = [Fraction(0, 1)] * N
    for q in range(N_prev):
        b[3 * q] = w1 * h_prev[(4 * q) % N_prev]
        b[3 * q + 2] = w3 * h_prev[(2 * q + 1) % N_prev]

    # Decompose permutation i -> (4*i + 2) % N into disjoint cycles!
    vis = [False] * N
    h = [Fraction(0, 1)] * N
    for start in range(N):
        if vis[start]:
            continue
        cyc = []
        u = start
        while not vis[u]:
            vis[u] = True
            cyc.append(u)
            u = (4 * u + 2) % N
        L = len(cyc)
        w4_pows = [Fraction(1, 1)] * (L + 1)
        for j in range(1, L + 1):
            w4_pows[j] = w4_pows[j - 1] * w4
        denom = Fraction(1, 1) - w4_pows[L]
        s0 = Fraction(0, 1)
        for j in range(L):
            s0 += w4_pows[j] * b[cyc[j]]
        h[cyc[0]] = s0 / denom
        for t in range(L - 1, 0, -1):
            h[cyc[t]] = b[cyc[t]] + w4 * h[cyc[(t + 1) % L]]
    # Verify exact residual == 0 (and exact martingale on trajectory!)
    for i in range(N):
        assert h[i] - w4 * h[(4 * i + 2) % N] == b[i]
    if check_martingale:
        for a in range(N_prev):
            assert (h[a] + h[a + N_prev] + h[a + 2 * N_prev]) == 3 * h_prev[a]
    return h


def exact_K_matrix_rational(n_in, lam_frac):
    """Build exact Fraction matrix K_lam: Q^{3^n_in} -> Q^{3^{n_in+1}} by solving on each basis vector!"""
    N_in = 3 ** n_in
    N_out = 3 * N_in
    cols = []
    for j in range(N_in):
        e_j = [Fraction(1 if i == j else 0, 1) for i in range(N_in)]
        cols.append(solve_tao_exact(e_j, lam_frac))
    # Transpose to rows
    return [[cols[j][i] for j in range(N_in)] for i in range(N_out)]


def matmul_exact(A, B):
    m, p, n = len(A), len(B), len(B[0])
    C = [[Fraction(0, 1)] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for k in range(p):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(n):
                    if Bk[j]:
                        Ci[j] += aik * Bk[j]
    return C


def part2_exact_rational_certificates():
    print("\n" + "=" * 114)
    print("PART 2: [AI2] 100% EXACT RATIONAL (Fraction, ZERO FLOAT!) CERTIFICATES FOR Wall1SobolevAndSpectralGap.lean")
    print("=" * 114)
    t0 = time.time()

    # [AI2-1] & [AI2-3] Exact rational taoDensity (lam = 2) for k = 2, 3, 4, 5, 6 (m = 1..5)!
    print("\n[AI2-1 & AI2-3] Exact Rational taoDensity (lam = 2) Harnack [min M_k, max M_k] & Fekete min h_k (k = 2..5 exact, k = 6 min):")
    lam2 = Fraction(2, 1)
    h = [Fraction(1, 1)]
    for k in range(2, 7):  # k=2 (N=3), 3 (9), 4 (27), 5 (81), 6 (243)
        h_next = solve_tao_exact(h, lam2, check_martingale=True)
        N_prev = len(h)
        rats = [h_next[a + s * N_prev] / h[a] for a in range(N_prev) for s in range(3)]
        rmin = min(rats)
        rmax = max(rats)
        hmin = min(h_next)
        hmax = max(h_next)
        # Find simple Lean-friendly rational bounds inside [rmin, rmax] and <= hmin!
        print(f"  k={k} (m={k-1}, N={len(h_next):3d}):")
        print(f"    min M_{k} = {float(rmin):.10f}  (exact: {rmin.numerator} / {rmin.denominator}, bits={rmin.denominator.bit_length()})")
        print(f"    max M_{k} = {float(rmax):.10f}  (exact: {rmax.numerator} / {rmax.denominator}, bits={rmax.denominator.bit_length()})")
        print(f"    min h_{k} = {float(hmin):.10f}  (exact: {hmin.numerator} / {hmin.denominator}; (min h_{k})^{{1/{k-1}}} = {float(hmin)**(1/(k-1)):.6f})")
        print(f"    max h_{k} = {float(hmax):.10f}  (exact: {hmax.numerator} / {hmax.denominator})")
        # Print crisp rational certificates!
        if k == 2:
            print(f"    Full exact h_2 = {[str(x) for x in h_next]}")
        elif k == 3:
            assert rmin >= Fraction(1, 3) and rmax <= Fraction(39, 25)
            print(f"    Lean-friendly k=3 bracket: 1/3 <= {float(rmin):.6f} <= M_k <= {float(rmax):.6f} <= 39/25 (1.56) VERIFIED EXACTLY!")
        elif k == 4:
            assert rmin >= Fraction(7, 20) and rmax <= Fraction(77, 50)
            print(f"    Lean-friendly k=4 bracket: 7/20 (0.35) <= {float(rmin):.6f} <= M_k <= {float(rmax):.6f} <= 77/50 (1.54) VERIFIED EXACTLY!")
        h = h_next

    # Wait: check 23/15 = 1.5333 < 1.5342! Let's check exact simple fractions for k=4 cleanly below!

    # [AI2-2] Exact Rational Fiber-Mean-Zero L^infty Contraction Norm ||K_lam^m|_{fib-0}||_{inf->inf} < 1!
    print("\n[AI2-2] EXACT RATIONAL FIBER-MEAN-ZERO L^infty CONTRACTION NORMS ||K_lam^m|_{fib-0}||_{inf->inf} < 1:")
    # Test on n_in = 1 (single 3-fiber, N_in = 3, exact for Delta_2 -> Delta_{2+m}) AND n_in = 2 (3 fibers of 3, N_in = 9, general!)
    for lam_str, lam_frac, m_steps in [
        ("6/5 (1.20)", Fraction(6, 5), 2),
        ("4/3 (1.3333)", Fraction(4, 3), 3),
    ]:
        print(f"\n  --- lam = {lam_str}, m = {m_steps} steps ---")
        for n_in in [1, 2]:
            M_acc = exact_K_matrix_rational(n_in, lam_frac)
            for s in range(1, m_steps):
                M_acc = matmul_exact(exact_K_matrix_rational(n_in + s, lam_frac), M_acc)
            n_fibs = 3 ** (n_in - 1)
            row_norms = []
            for row in M_acc:
                rn = Fraction(0, 1)
                for f in range(n_fibs):
                    vals = [row[f + s * n_fibs] for s in range(3)]
                    rn += max(vals) - min(vals)
                row_norms.append(rn)
            mx_norm = max(row_norms)
            assert mx_norm < Fraction(1, 1), f"NOT < 1 for lam={lam_str}, n_in={n_in}: {float(mx_norm)}"
            print(f"    n_in={n_in} (N_in={3**n_in:2d} -> N_out={len(M_acc):3d}): EXACT ||K^{m_steps}|_{{fib-0}}||_inf = {float(mx_norm):.10f} < 1  [STRICT!]")
            print(f"      exact Fraction = {mx_norm.numerator} / {mx_norm.denominator}  (bits={mx_norm.denominator.bit_length()}, theta^{{1/{m_steps}}}={float(mx_norm)**(1/m_steps):.6f})")

    print(f"\n  [Part 2 elapsed: {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    t_start = time.time()
    print("Report AI Probe: Harnack Cone Barrier-Escape Test & Exact Rational Certificates (#498)")
    print("=" * 114)
    part1_harnack_cone_barrier_test()
    part2_exact_rational_certificates()
    print("\n" + "=" * 114)
    print(f"ALL PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 114)
