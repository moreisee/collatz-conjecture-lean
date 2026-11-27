#!/usr/bin/env python3
"""
wall1_phi_tube_and_klminop_probe.py
===================================
Report AJ Probe (#504):

  PART 1 — [AJ1] Maximum-Strength Stress Test of Harnack Foster-Lyapunov Drift for K_2 & L_kl^2:
    [AJ1-1] Explicit long phi-tube adversaries S_L = {x_0, U_0(x_0), ..., U_0^{L-1}(x_0)} (L = 10, 30, 100, 300, 1000)
            inside H(1/3, 39/25) and H(2/7, 11/7) at k = 10 (N = 59,049) & k = 12 (N = 531,441),
            PLUS 2-branch T_odd^{-1} + U_0 tubes, flat-coarse/extremal-fine cascades, multi-scale cold-branch + phi-tube
            hybrids, and power-sharpened h_k^p cascades! Test BOTH K_2 and L_kl^2 across q in {0.25, 0.5, 1.0, 2.0}!
    [AJ1-2] Fast O(N) matrix-free exact projected gradient ascent (verifying <K_2 f, v> == <f, K_2^T v> to < 1e-13!)
            measuring asymptotic slope theta_q(k) := sup_{f in H, Z(-q) >= M} E[(K_2 f)^{-q}] / E[f^{-q}]
            across k = 4, 5, 6, 7, 8 (N = 81 .. 6,561) and M in {10, 50, 200, 1000} for q in {0.5, 1.0, 2.0}!
            Inspect exact maximizer f^* anatomy to determine: Genuine Foster-Lyapunov Drift vs Barrier 8!

  PART 2 — [AJ2] Nonlinear Krasikov-Lagarias klMinOp Lift-Commutation, Harnack Bracket, & Negative Moments:
    [AJ2-1] Exact identity check: klMinOp_{k+1}(lift3 c) == klLinearStep(c) >= lift3(klMinOp_k c) (err < 1e-14),
            showing why klMinOp does NOT strictly commute with lift3 (strict >= gap from c - liftMin3 c).
    [AJ2-2] Fixed-level nonlinear Perron eigenvector v_k^* = lim klMinOp_k^n(1) / rho_k^n and iterates y_n (k = 2..9,
            gamma in {0.86, 0.90, 0.95, 1.00}): exact rho_k(2^gamma), 3-adic Harnack [m_min, m_max], & negative moments Z(-q)!
    [AJ2-3] Test E[(klMinOp_k^m f / mean)^{-q}] / E[f^{-q}] inside H(1/3, 39/25) across cascades!

Output: experiments/wall1_phi_tube_and_klminop_out.txt (plus experiments/REPORT.md §11.40)
"""

import math
import time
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


def solve_tao_norm_step(h_prev, lam=2.0):
    w4, w1, w3 = tao_norm_weights(lam)
    b = apply_B(h_prev, w1, w3)
    N = b.size
    idx = np.arange(N, dtype=np.int64)
    perm = (4 * idx + 2) % N
    h = b.copy()
    for _ in range(100):
        h_new = w4 * h[perm] + b
        if float(np.max(np.abs(h_new - h))) < 1e-14 * max(1.0, float(np.max(h_new))):
            h = h_new
            break
        h = h_new
    return h


def solve_tao_adjoint(v_out, lam=2.0):
    """
    Exact O(N) matrix-free adjoint K_lam^T v_out = B^T (I - w4 U_0^T)^{-1} v_out!
    Maps Fin(3*N_prev) -> Fin(N_prev) such that <K_lam f, v_out> == <f, K_lam^T v_out> (raw dot product!).
    """
    w4, w1, w3 = tao_norm_weights(lam)
    N = v_out.size
    N_prev = N // 3
    idx = np.arange(N, dtype=np.int64)
    perm = (4 * idx + 2) % N
    inv_perm = np.empty(N, dtype=np.int64)
    inv_perm[perm] = idx
    z = v_out.copy()
    for _ in range(100):
        z_new = w4 * z[inv_perm] + v_out
        if float(np.max(np.abs(z_new - z))) < 1e-14 * max(1.0, float(np.max(np.abs(z_new)))):
            z = z_new
            break
        z = z_new
    q = np.arange(N_prev, dtype=np.int64)
    out = np.zeros(N_prev, dtype=np.float64)
    out += np.bincount((4 * q) % N_prev, weights=w1 * z[0::3], minlength=N_prev)
    out += np.bincount((2 * q + 1) % N_prev, weights=w3 * z[2::3], minlength=N_prev)
    return out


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


def kl_linear_unnorm(y_prev, lam):
    """Exact klLinearStep from Collatz/KrasikovOperator.lean (unnormalized weights)."""
    N_prev = y_prev.size
    N = 3 * N_prev
    c4 = lam ** (-2.0)
    c1 = lam ** (ALPHA - 2.0)
    c3 = lam ** (ALPHA - 1.0)
    i_arr = np.arange(N, dtype=np.int64)
    out = c4 * y_prev[(4 * i_arr + 2) % N_prev]
    q = np.arange(N_prev, dtype=np.int64)
    out[0::3] += c1 * y_prev[(4 * q) % N_prev]
    out[2::3] += c3 * y_prev[(2 * q + 1) % N_prev]
    return out


def kl_min_op(c, lam):
    """
    Exact klMinOp from Collatz/KrasikovOperator.lean (lines 90-98):
      c : Fin(3^{k-1}) -> R  mapped to Fin(3^{k-1}) -> R.
      liftMin3(c)[r] = min(c[r], c[r + N_prev], c[r + 2*N_prev]) for r in Fin(3^{k-2}).
    """
    N = c.size
    N_prev = N // 3
    c4 = lam ** (-2.0)
    c1 = lam ** (ALPHA - 2.0)
    c3 = lam ** (ALPHA - 1.0)
    lm = np.min(c.reshape(3, N_prev), axis=0)
    i_arr = np.arange(N, dtype=np.int64)
    out = c4 * c[(4 * i_arr + 2) % N]
    q = np.arange(N_prev, dtype=np.int64)
    out[0::3] += c1 * lm[(4 * q) % N_prev]
    out[2::3] += c3 * lm[(2 * q + 1) % N_prev]
    return out


def proj_box_simplex_3(triples, m_min, m_max):
    lo = np.min(triples, axis=1) - m_max - 1.0
    hi = np.max(triples, axis=1) - m_min + 1.0
    for _ in range(36):
        mid = 0.5 * (lo + hi)
        s = np.sum(np.clip(triples - mid[:, None], m_min, m_max), axis=1)
        lo = np.where(s > 3.0, mid, lo)
        hi = np.where(s <= 3.0, mid, hi)
    nu = 0.5 * (lo + hi)
    return np.clip(triples - nu[:, None], m_min, m_max)


def cascade_from_M_list(M_list):
    f = np.array([1.0], dtype=np.float64)
    for Mj in M_list:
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


def build_targeted_harnack(k, cold_set, m_min, m_max, bg_mode="flat"):
    """
    Build valid f in H(m_min, m_max) pushing every branch hitting `cold_set` as cold as allowed.
    bg_mode:
      'flat': siblings outside cold_set stay at 1.0
      'extremal': siblings outside cold_set get extremal (m_min, mid, m_max) -> HUGE global Z(-q)!
    """
    mid_v = 3.0 - m_min - m_max
    pair_c = (3.0 - m_max) / 2.0
    M_list = []
    for j in range(1, k + 1):
        mod_j = 3 ** j
        N_prev = 3 ** (j - 1)
        cj = set(x % mod_j for x in cold_set)
        if bg_mode == "flat":
            Mj = np.ones((N_prev, 3), dtype=np.float64)
        else:
            Mj = np.empty((N_prev, 3), dtype=np.float64)
            Mj[:, 0] = m_min
            Mj[:, 1] = mid_v
            Mj[:, 2] = m_max
        # Vectorize parent lookup over cj only (fast even at k = 12, N = 531,441!)
        par_hits = {}
        for x in cj:
            a = x % N_prev
            s = x // N_prev
            if a not in par_hits:
                par_hits[a] = [s]
            else:
                par_hits[a].append(s)
        for a, hits in par_hits.items():
            if len(hits) == 1:
                s0 = hits[0]
                Mj[a, s0] = m_min
                Mj[a, (s0 + 1) % 3] = mid_v
                Mj[a, (s0 + 2) % 3] = m_max
            elif len(hits) == 2:
                s_hot = 3 - hits[0] - hits[1]
                Mj[a, hits[0]] = pair_c
                Mj[a, hits[1]] = pair_c
                Mj[a, s_hot] = m_max
        M_list.append(Mj)
    return cascade_from_M_list(M_list)


def pga_matrix_free_K2(k, q, m_min, m_max, z_target, n_restarts=5, n_steps=160, seed=504):
    """
    O(N) matrix-free exact projected gradient ascent maximizing R_q(f) = E[(K_2 f)^{-q}] / E[f^{-q}]
    over f in H(m_min, m_max) with E[f^{-q}] >= z_target! Works up to k = 8 (N = 6,561) cleanly!
    """
    rng = np.random.default_rng(seed)
    N_in = 3 ** k
    N_out = 3 * N_in
    mid_v = 3.0 - m_min - m_max
    best = (0.0, 0.0, 0.0, None)  # (R, Zin, Zout, f_star)

    for trial in range(n_restarts):
        M_list = []
        for j in range(1, k + 1):
            N_prev = 3 ** (j - 1)
            if trial == 0:
                # Start at align_neg1 extremal (was highest R in Report AI!)
                raw = np.empty((N_prev, 3))
                raw[:, 0] = m_max
                raw[:, 1] = mid_v
                raw[:, 2] = m_min
                raw += rng.normal(0.0, 0.02, size=(N_prev, 3))
            elif trial == 1:
                # Start at iid_slot0 extremal
                raw = np.empty((N_prev, 3))
                raw[:, 0] = m_min
                raw[:, 1] = mid_v
                raw[:, 2] = m_max
                raw += rng.normal(0.0, 0.02, size=(N_prev, 3))
            elif trial == 2:
                # Start at random corners (huge Z_in!)
                raw = np.where(rng.random((N_prev, 3)) < 0.5, m_min, m_max)
            elif trial == 3:
                # Start at flat-coarse + extremal-fine (half levels flat, half extremal!)
                if j <= k // 2:
                    raw = 1.0 + rng.normal(0.0, 0.05, size=(N_prev, 3))
                else:
                    raw = np.where(rng.random((N_prev, 3)) < 0.4, m_min, m_max)
            else:
                raw = rng.uniform(m_min, m_max, size=(N_prev, 3))
            M_list.append(proj_box_simplex_3(raw, m_min, m_max))

        lr = 0.45
        for step in range(n_steps):
            f_levels = [np.array([1.0], dtype=np.float64)]
            for Mj in M_list:
                f_levels.append((Mj.T * f_levels[-1][None, :]).reshape(-1))
            f = f_levels[-1]
            Kf = solve_tao_norm_step(f, 2.0)
            Z_in = float(np.mean(f ** (-q)))
            Z_out = float(np.mean(Kf ** (-q)))
            R = Z_out / Z_in

            if Z_in >= z_target and R > best[0]:
                best = (R, Z_in, Z_out, f.copy())

            # Exact gradients:
            v_out = (-q / (N_out * Z_out)) * (Kf ** (-q - 1.0))
            g_out = solve_tao_adjoint(v_out, 2.0)
            g_in = (-q / (N_in * Z_in)) * (f ** (-q - 1.0))
            if Z_in < z_target:
                # Strong push to cross Z_in >= z_target while favoring high R
                grad_f = (g_out - g_in) + 3.0 * g_in
            else:
                grad_f = g_out - g_in

            # Backprop through cascade
            g_cur = grad_f
            grads_M = [None] * k
            for j in range(k - 1, -1, -1):
                G = g_cur.reshape(3, -1)
                grads_M[j] = (G * f_levels[j][None, :]).T
                g_cur = np.sum(G * M_list[j].T, axis=0)

            gnorm = math.sqrt(sum(float(np.sum(gm * gm)) for gm in grads_M))
            if gnorm < 1e-14:
                break
            step_sz = lr * (0.985 ** step) / gnorm
            for j in range(k):
                M_list[j] = proj_box_simplex_3(M_list[j] + step_sz * grads_M[j], m_min, m_max)

    return best


# =============================================================================
# PART 1: [AJ1] Maximum-Strength Stress Test of Harnack Foster-Lyapunov Drift
# =============================================================================

def part1_phi_tube_and_pga():
    print("=" * 116)
    print("PART 1: [AJ1] MAXIMUM-STRENGTH STRESS TEST OF HARNACK FOSTER-LYAPUNOV DRIFT (phi-TUBES, 2-BRANCH TREES, & k=4..8 PGA)")
    print("=" * 116)
    t0 = time.time()

    # Verify exact O(N) matrix-free adjoint <K_2 f, v> == <f, K_2^T v>!
    rng = np.random.default_rng(504)
    f_t = rng.normal(1.0, 0.5, size=3 ** 5)
    v_t = rng.normal(0.0, 1.0, size=3 ** 6)
    adj_err = abs(float(np.dot(solve_tao_norm_step(f_t, 2.0), v_t)) - float(np.dot(f_t, solve_tao_adjoint(v_t, 2.0))))
    assert adj_err < 1e-12
    print(f"\n[AJ1-0] Matrix-free O(N) adjoint check |<K_2 f, v> - <f, K_2^T v>| = {adj_err:.2e} (EXACT!)")

    # [AJ1-1] Explicit phi-tube (U_0-orbit) & 2-branch T_odd^{-1}+U_0 tube adversaries at k = 10 & k = 12!
    print("\n[AJ1-1] Long phi-Tube Adversaries S_L = {U_0^t(x_0) : t < L} & 2-Branch Preimage Tubes Inside H(1/3, 39/25) & H(2/7, 11/7):")
    for cone_lbl, m_min, m_max in [("H(1/3, 39/25) [k>=3]", 1.0 / 3.0, 39.0 / 25.0), ("H(2/7, 11/7) [k>=2]", 2.0 / 7.0, 11.0 / 7.0)]:
        print(f"\n  === {cone_lbl} ===")
        for k in [10, 12]:
            N = 3 ** k
            print(f"  --- k = {k} (N_in = {N:,} -> N_out = {3*N:,}) ---")
            print("  adversary (bg)            |  Z(-0.5) | K2 R(-.5) |   Z(-1)   | K2 R(-1) |    Z(-2)     | K2 R(-2) | Lkl2 R(-1) | Lkl2 R(-2)")
            print("  " + "-" * 124)
            # Build test sets:
            test_cases = []
            for L in [10, 30, 100, 300, 1000]:
                orb = []
                u = 0
                for _ in range(L):
                    orb.append(u)
                    u = (4 * u + 2) % N
                test_cases.append((f"phi-tube L={L:<4d} (flat)", set(orb), "flat"))
            # Also phi-tube L=100 with extremal background (HUGE Z_in!)
            orb100 = []
            u = 0
            for _ in range(100):
                orb100.append(u)
                u = (4 * u + 2) % N
            test_cases.append(("phi-tube L=100  (ext) ", set(orb100), "extremal"))
            # 2-branch T_odd^{-1} + U_0 backward tree from i = 0 (and from i = 1348 cold spot!)
            # Forward/backward neighbors: U_0(i) = 4i+2, B-preimages of i: if i%3==0 -> 4*(i/3), if i%3==2 -> 2*(i/3)+1!
            tree2 = {0}
            frontier = [0]
            for _ in range(8):
                nf = []
                for x in frontier:
                    for nxt in [(4 * x + 2) % N, (4 * (x // 3)) % N if x % 3 == 0 else (2 * (x // 3) + 1) % N]:
                        if nxt not in tree2 and len(tree2) < 400:
                            tree2.add(nxt)
                            nf.append(nxt)
                frontier = nf
            test_cases.append((f"2-br tree |S|={len(tree2):<3d}(flat)", tree2, "flat"))
            test_cases.append((f"2-br tree |S|={len(tree2):<3d}(ext) ", tree2, "extremal"))

            for name, cset, bg in test_cases:
                f = build_targeted_harnack(k, cset, m_min, m_max, bg_mode=bg)
                if k == 10:
                    verify_in_harnack(f, k, m_min, m_max)
                Kf = solve_tao_norm_step(f, 2.0)
                # For L_kl^2 at k=10 (N_out=9*N = 531k fast!), skip L_kl^2 at k=12 (9*531k=4.8M takes ~1s, only do for L=100, 1000, tree!)
                do_lkl2 = (k == 10) or ("L=100 " in name) or ("L=1000" in name) or ("2-br" in name)
                if do_lkl2:
                    L2f = kl_step(kl_step(f, 2.0 ** 0.90), 2.0 ** 0.90)
                z05 = float(np.mean(f ** (-0.5)))
                z10 = float(np.mean(f ** (-1.0)))
                z20 = float(np.mean(f ** (-2.0)))
                r05 = float(np.mean(Kf ** (-0.5))) / z05
                r10 = float(np.mean(Kf ** (-1.0))) / z10
                r20 = float(np.mean(Kf ** (-2.0))) / z20
                if do_lkl2:
                    l10 = float(np.mean(L2f ** (-1.0))) / z10
                    l20 = float(np.mean(L2f ** (-2.0))) / z20
                    lstr = f"  {l10:8.5f} |  {l20:8.5f}"
                else:
                    lstr = "      ---- |      ----"
                print(f"  {name:25s} | {z05:8.4f} |  {r05:8.5f} | {z10:9.3f} | {r10:8.5f} | {z20:12.2f} | {r20:8.5f} |{lstr}")

    # Also test power-sharpened trajectory h_k^p projected into H(1/3, 39/25) + flat-coarse/extremal-fine hybrids at k = 10!
    print("\n  Additional Evil Adversaries at k = 10 in H(1/3, 39/25) (Power-Sharpened h_10^p & Flat-Coarse/Extremal-Fine Hybrids):")
    m_min, m_max = 1.0 / 3.0, 39.0 / 25.0
    mid_v = 3.0 - m_min - m_max
    # Build flat-coarse (r levels flat) + extremal-fine (10-r levels extremal on slot 2 / slot 0)
    for r_flat in [2, 4, 6]:
        for slot_lbl, s_cold in [("slot0", 0), ("slot2(-1)", 2)]:
            M_list = []
            for j in range(1, 11):
                N_prev = 3 ** (j - 1)
                if j <= r_flat:
                    Mj = np.ones((N_prev, 3), dtype=np.float64)
                else:
                    Mj = np.full((N_prev, 3), mid_v)
                    Mj[:, s_cold] = m_min
                    Mj[:, (s_cold + 1) % 3] = m_max
                M_list.append(Mj)
            f_hyb = cascade_from_M_list(M_list)
            Kf_hyb = solve_tao_norm_step(f_hyb, 2.0)
            z1 = float(np.mean(f_hyb ** (-1.0)))
            z2 = float(np.mean(f_hyb ** (-2.0)))
            r1 = float(np.mean(Kf_hyb ** (-1.0))) / z1
            r2 = float(np.mean(Kf_hyb ** (-2.0))) / z2
            print(f"    flat_first={r_flat} + ext({slot_lbl:9s}): Z(-1)={z1:8.3f} -> R(-1)={r1:.5f} | Z(-2)={z2:11.2f} -> R(-2)={r2:.5f}")

    # [AJ1-2] Exact Multi-Level Asymptotic Slope theta_q(k) := sup_{f in H, Z(-q) >= M} E[(K_2 f)^{-q}]/E[f^{-q}] (k = 4..8)!
    print("\n[AJ1-2] EXACT MATRIX-FREE PGA ASYMPTOTIC SLOPE theta_q(k) = sup_{f in H, Z(-q)>=M} E[(K_2 f)^{-q}]/E[f^{-q}] (k = 4..8):")
    for cone_lbl, m_min, m_max in [("H(0.3585, 1.5342) [k>=4]", 0.3585, 1.5342), ("H(1/3, 39/25) [k>=3]", 1.0 / 3.0, 39.0 / 25.0)]:
        print(f"\n  === {cone_lbl} ===")
        mid_v = 3.0 - m_min - m_max
        print("   k |   N_in |  q=0.50 (M_th) -> max R [Z_in]    |  q=1.00 (M_th) -> max R [Z_in]     |  q=2.00 (M_th) -> max R [Z_in]")
        print("  " + "-" * 114)
        for k in [4, 5, 6, 7, 8]:
            row_parts = []
            f_star_save = None
            for qv, M_pref in [(0.50, 2.5), (1.00, 10.0), (2.00, 200.0)]:
                psi_ext = (m_min ** (-qv) + mid_v ** (-qv) + m_max ** (-qv)) / 3.0
                z_cap = 0.85 * (psi_ext ** k)
                M_use = min(M_pref, z_cap) if qv != 2.0 else min(max(M_pref, 0.5 * (psi_ext ** k)), z_cap)
                # For k=7,8 test truly large M (10, 50, 200+)!
                if k >= 7 and qv == 1.0:
                    M_use = min(20.0, z_cap)
                if k == 8 and qv == 2.0:
                    M_use = min(2000.0, z_cap)
                n_rst = 5 if k <= 6 else 4
                n_stp = 140 if k <= 6 else 100
                R, zi, zo, f_st = pga_matrix_free_K2(k, qv, m_min, m_max, M_use, n_restarts=n_rst, n_steps=n_stp, seed=504 + 10 * k + int(10 * qv))
                row_parts.append(f"({M_use:6.1f})->{R:7.5f}[{zi:7.1f}]")
                if k == 7 and qv == 1.0 and "0.3585" in cone_lbl and f_st is not None:
                    f_star_save = (R, zi, zo, f_st)
            print(f"  {k:2d} | {3**k:6d} | " + " | ".join(row_parts))
            if f_star_save is not None:
                R_s, zi_s, zo_s, fs = f_star_save
                Kf_s = solve_tao_norm_step(fs, 2.0)
                perm = (4 * np.arange(fs.size, dtype=np.int64) + 2) % fs.size
                p10 = float(np.quantile(fs, 0.10))
                u0_corr = float(np.mean((fs <= p10) & (fs[perm] <= p10))) / (0.10 ** 2)
                print(f"    [Maximizer f* anatomy at k=7, q=1.0: R={R_s:.5f}, Z_in={zi_s:.2f}->Z_out={zo_s:.2f}, min f*={np.min(fs):.5f}, max f*={np.max(fs):.2f}, U0-cold-corr={u0_corr:.3f}]")

    # High-M sweep at k = 8 in H(1/3, 39/25) for q = 1.0 across M in {5, 10, 20, 30} and q = 2.0 across M in {50, 200, 1000, 5000}!
    print("\n  High-M Foster-Lyapunov Slope Sweep at k = 8 (N = 6,561) in H(1/3, 39/25):")
    for qv, M_list_t in [(1.0, [5.0, 10.0, 20.0, 28.0]), (2.0, [50.0, 200.0, 1000.0, 5000.0])]:
        res_s = []
        for Mt in M_list_t:
            R, zi, zo, _ = pga_matrix_free_K2(8, qv, 1.0 / 3.0, 39.0 / 25.0, Mt, n_restarts=3, n_steps=90, seed=888)
            res_s.append(f"M={Mt:6.0f}: R={R:.5f}(Z={zi:.1f}->{zo:.1f})")
        print(f"    q={qv:.1f}: " + " | ".join(res_s))

    print(f"\n  [Part 1 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 2: [AJ2] Nonlinear klMinOp Lift-Commutation, Harnack Bracket, & Negative Moments
# =============================================================================

def part2_klminop_analysis():
    print("\n" + "=" * 116)
    print("PART 2: [AJ2] NONLINEAR KRASIKOV-LAGARIAS klMinOp LIFT-COMMUTATION, HARNACK BRACKET, & NEGATIVE MOMENTS")
    print("=" * 116)
    t0 = time.time()

    # [AJ2-1] Exact lift_3 identity check: klMinOp_{k+1}(lift3 c) == klLinearStep(c) >= lift3(klMinOp_k c)!
    rng = np.random.default_rng(504)
    c_test = rng.uniform(0.5, 2.0, size=3 ** 5)  # k = 6 -> Fin(3^5)
    lam_t = 2.0 ** 0.90
    lhs = kl_min_op(np.tile(c_test, 3), lam_t)      # klMinOp_{k+1}(lift3 c)
    mid = kl_linear_unnorm(c_test, lam_t)           # klLinearStep(c)
    rhs = np.tile(kl_min_op(c_test, lam_t), 3)      # lift3(klMinOp_k c)
    eq_err = float(np.max(np.abs(lhs - mid)))
    min_gap = float(np.min(lhs - rhs))
    max_gap = float(np.max(lhs - rhs))
    assert eq_err < 1e-13 and min_gap >= -1e-14 and max_gap > 0.1
    print("\n[AJ2-1] EXACT klMinOp lift_3-COMMUTATION VERDICT (verified on random c in R^{3^5}, lam=2^0.90):")
    print(f"  1. EXACT IDENTITY:  klMinOp_{{k+1}}(lift_3 c) == klLinearStep(c)      [max err = {eq_err:.2e}!]")
    print(f"  2. STRICT INEQUALITY: klMinOp_{{k+1}}(lift_3 c) >= lift_3(klMinOp_k c) [min gap = {min_gap:.2e}, max gap = {max_gap:.5f} > 0!]")
    print("  => klMinOp does NOT strictly commute with lift_3 (strict >= gap from c - liftMin3 c >= 0);")
    print("     iterating level-growing (klMinOp_{k+1} o lift_3) IS identically klLinearStep (which DOES commute with lift_3!).")

    # [AJ2-2] Fixed-level nonlinear Perron eigenvector v_k^* of klMinOp_k (k = 2..9, gamma in {0.86, 0.90, 0.95, 1.00}):
    print("\n[AJ2-2] FIXED-LEVEL NONLINEAR klMinOp_k PERRON EIGENVECTOR v_k^* (Normalized Mean 1) — rho_k, Harnack, & Negative Moments:")
    for gam in [0.86, 0.90, 0.95, 1.00]:
        lam = 2.0 ** gam
        print(f"\n  --- gamma = {gam:.2f} (lam = {lam:.5f}, linear Haar g(lam) = {lam**(-2) + (lam**(ALPHA-2)+lam**(ALPHA-1))/3:.5f}) ---")
        print("   k |   N   |   rho_k  |  min v*  |  max v*  | sib [m_min, m_max] | R_sib | Z(-0.5) | Z(-1.0) | Z(-2.0) | Z(-4.0)")
        print("  " + "-" * 112)
        for k in [2, 3, 4, 5, 6, 7, 8, 9]:
            N = 3 ** (k - 1)
            v = np.ones(N, dtype=np.float64)
            rho = 1.0
            for it in range(400):
                vn = kl_min_op(v, lam)
                mean_vn = float(np.mean(vn))
                vn /= mean_vn
                if float(np.max(np.abs(vn - v))) < 1e-12:
                    rho = mean_vn
                    v = vn
                    break
                rho = mean_vn
                v = vn
            # Check sibling multiplier v / parent_avg(v) at top level (if k >= 3)
            if k >= 3:
                sibs = v.reshape(3, -1)
                par = np.mean(sibs, axis=0)
                M = sibs / par[None, :]
                mm, mM = float(np.min(M)), float(np.max(M))
                rs = float(np.max(np.max(M, axis=0) / np.min(M, axis=0)))
            else:
                mm, mM, rs = float(np.min(v)), float(np.max(v)), float(np.max(v) / np.min(v))
            z05 = float(np.mean(v ** (-0.5)))
            z10 = float(np.mean(v ** (-1.0)))
            z20 = float(np.mean(v ** (-2.0)))
            z40 = float(np.mean(v ** (-4.0)))
            print(f"  {k:2d} | {N:5d} | {rho:8.5f} | {np.min(v):8.5f} | {np.max(v):8.3f} | [{mm:7.5f}, {mM:7.5f}] | {rs:5.2f} | {z05:7.4f} | {z10:7.4f} | {z20:7.3f} | {z40:7.2f}")

    # [AJ2-3] Test E[(klMinOp_k^m f / mean)^{-q}] / E[f^{-q}] inside H(1/3, 39/25) at k = 8 (N = 2,187) & gamma = 0.90!
    print("\n[AJ2-3] Nonlinear klMinOp_k (gamma=0.90, k=8, N=2,187) Action on Extreme Cold Cascades in H(1/3, 39/25) (m = 1, 2, 5 steps):")
    lam90 = 2.0 ** 0.90
    m_min, m_max = 1.0 / 3.0, 39.0 / 25.0
    mid_v = 3.0 - m_min - m_max
    for mode in ["iid_slot0", "align_neg1", "iid_random"]:
        # Build k_levels = 7 (N = 3^7 = 2,187)
        M_list = []
        for j in range(1, 8):
            Np = 3 ** (j - 1)
            Mj = np.empty((Np, 3))
            if mode == "iid_slot0":
                Mj[:, 0], Mj[:, 1], Mj[:, 2] = m_min, mid_v, m_max
            elif mode == "align_neg1":
                Mj[:, 0], Mj[:, 1], Mj[:, 2] = m_max, mid_v, m_min
            else:
                vals = np.array([m_min, mid_v, m_max])
                for a in range(Np):
                    Mj[a] = vals[rng.permutation(3)]
            M_list.append(Mj)
        f = cascade_from_M_list(M_list)
        z0_1 = float(np.mean(f ** (-1.0)))
        z0_2 = float(np.mean(f ** (-2.0)))
        cur = f.copy()
        seq = [f"m=0:Z1={z0_1:.2f},Z2={z0_2:.0f}"]
        for m in range(1, 6):
            cur = kl_min_op(cur, lam90)
            cur /= float(np.mean(cur))
            if m in (1, 2, 5):
                seq.append(f"m={m}:Z1={float(np.mean(cur**(-1.0))):.2f},Z2={float(np.mean(cur**(-2.0))):.0f}")
        print(f"  {mode:12s}: " + " -> ".join(seq))

    print(f"\n  [Part 2 elapsed: {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    t_start = time.time()
    print("Report AJ Probe: Maximum-Strength phi-Tube / PGA Harnack Drift Test & Nonlinear klMinOp Analysis (#504)")
    print("=" * 116)
    part1_phi_tube_and_pga()
    part2_klminop_analysis()
    print("\n" + "=" * 116)
    print(f"ALL PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 116)
