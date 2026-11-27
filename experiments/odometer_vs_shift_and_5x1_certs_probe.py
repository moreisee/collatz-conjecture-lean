#!/usr/bin/env python3
"""
odometer_vs_shift_and_5x1_certs_probe.py
========================================
Report AM Probe (#515):

  PART 1 — [AM1] Odometer-vs-Shift Dissection of K_2^{(2)} (phi(y)=4y+1 vs B-Compression / 3):
    [AM1-1] Pure odometer convolution (Phi_c f)(y) = (1-c)f(y) + c f(4y+1) (c in {1/5, 1/4, 1/3})
            and pure pairwise shift (Psi_c f)(y) = (1-c)f(y) + c f(2y+1) (c = 1/3) inside H(1/3, 39/25)
            at k = 6, 7, 8 (BOTH PGA AND explicit LTE phi-tube counterexamples f(phi^t(0)) = g(floor(t/3^r))!),
            showing Phi_c alone has R(-1) -> 1.0000 on phi-tubes while (K_2^{(2)})^2 & K_2^2 crush them!
    [AM1-2] Exact 4-term symbolic expansion of ((K_2^{(2)})^2 f)(9t + c) for all c = 0..8 AND exact
            mod-27 4-term support {y_1, y_2, y_3, y_4} mod 27 for every r mod 27!
    [AM1-3] Elementary Pairwise & 4-Term Cold/Warm Regime Split ({f(y_a) <= tau} vs {f(y_a) > tau}) +
            Elementary Pairwise / 4-Term Weighted AM-GM Bounds tested directly on PGA extremizers f*
            of (K_2^{(2)})^2 at k = 6, 7, 8!

  PART 2 — [AM2] Exact Pure-N Backward-Tree Certificates for 5x + 1 & 3x - 1 Reflection Check:
    [AM2-1] Compressed 5x + 1 (T_5(n) = n/2 or (5n+1)/2, avg branching 6/5 = 1.20 on (Z/5^m Z)^x):
            - Exact [alpha_m^{(5)}, beta_m^{(5)}] for m = 2, 3, 4 (20, 100, 500 states),
            - Compact pure-N C = 1 integer certificates at m = 3 (100 states) & m = 4 (500 states),
            - Pure-Python-int verification + brute-force N_k^{(5)}(a) check on a in {1..40} (5 nmid a, k=0..24)
              with full cycle map ({1,3,8,4,2}, {13,33,83,208,104,52,26}, {17,43,108,54,27,68,34}),
            - Append verified 5x + 1 certs to experiments/applegate_lagarias_certs.json & reload-verify ALL!
    [AM2-2] Compressed 3x - 1 (T_-(n) = n/2 or (3n-1)/2):
            - Exact reflection bijection a |-> 3^m - a mapping (v5, w5_c1) & (v6, w6_c1) of 3x + 1
              bijectively to 3x - 1 with IDENTICAL slacks (C = 1!),
            - Exact brute-force N_k^{3x-1}(a) verification on a in {1..30} (3 nmid a, k=0..18) across all
              cycle roots ({1}, {5,7,10}, {17..34}) and non-cycle roots!

Outputs:
  - experiments/odometer_vs_shift_and_5x1_certs_out.txt
  - experiments/applegate_lagarias_certs.json (updated with 5x + 1 certs, all reload-verified)
  - experiments/REPORT.md §11.43
"""

import json
import math
import time
import numpy as np


# =============================================================================
# SHARED K_2 / K_2^{(2)} / HARNACK HELPERS
# =============================================================================

def apply_B(h_prev, w1=0.75, w3=1.5):
    N_prev = h_prev.size
    N = 3 * N_prev
    out = np.zeros(N, dtype=np.float64)
    q = np.arange(N_prev, dtype=np.int64)
    out[0::3] = w1 * h_prev[(4 * q) % N_prev]
    out[2::3] = w3 * h_prev[(2 * q + 1) % N_prev]
    return out


def apply_B_adj(z, w1=0.75, w3=1.5):
    N = z.size
    N_prev = N // 3
    q = np.arange(N_prev, dtype=np.int64)
    out = np.zeros(N_prev, dtype=np.float64)
    out += np.bincount((4 * q) % N_prev, weights=w1 * z[0::3], minlength=N_prev)
    out += np.bincount((2 * q + 1) % N_prev, weights=w3 * z[2::3], minlength=N_prev)
    return out


def solve_K2(h_prev):
    b = apply_B(h_prev)
    N = b.size
    idx = np.arange(N, dtype=np.int64)
    perm = (4 * idx + 2) % N
    h = b.copy()
    for _ in range(80):
        h_new = 0.25 * h[perm] + b
        if float(np.max(np.abs(h_new - h))) < 1e-13 * max(1.0, float(np.max(h_new))):
            h = h_new
            break
        h = h_new
    return h


def apply_K2_trunc(h_prev, J=2):
    b = apply_B(h_prev)
    N = b.size
    idx = np.arange(N, dtype=np.int64)
    perm = (4 * idx + 2) % N
    out = b.copy()
    cur = b
    w = 1.0
    for _ in range(J):
        cur = cur[perm]
        w *= 0.25
        out += w * cur
    return out


def apply_K2_trunc_adj(v_out, J=2):
    N = v_out.size
    idx = np.arange(N, dtype=np.int64)
    perm = (4 * idx + 2) % N
    inv_perm = np.empty(N, dtype=np.int64)
    inv_perm[perm] = idx
    z = v_out.copy()
    cur = v_out
    w = 1.0
    for _ in range(J):
        cur = cur[inv_perm]
        w *= 0.25
        z += w * cur
    return apply_B_adj(z)


def apply_affine_conv(f, a_mult, b_add, c):
    """(T f)(y) = (1 - c) f(y) + c f((a_mult * y + b_add) % N)."""
    N = f.size
    idx = np.arange(N, dtype=np.int64)
    perm = (a_mult * idx + b_add) % N
    return (1.0 - c) * f + c * f[perm]


def apply_affine_conv_adj(v, a_mult, b_add, c):
    N = v.size
    idx = np.arange(N, dtype=np.int64)
    perm = (a_mult * idx + b_add) % N
    inv_perm = np.empty(N, dtype=np.int64)
    inv_perm[perm] = idx
    return (1.0 - c) * v + c * v[inv_perm]


def proj_box_simplex_3(triples, m_min, m_max):
    lo = np.min(triples, axis=1) - m_max - 1.0
    hi = np.max(triples, axis=1) - m_min + 1.0
    for _ in range(32):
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


def check_harnack_cone(f, m_min, m_max):
    """Exact verification that f in H(m_min, m_max) across all levels j = 1..k."""
    N = f.size
    k = int(round(math.log(N, 3)))
    assert 3 ** k == N
    cur = f
    lo_obs, hi_obs = float("inf"), 0.0
    for _ in range(k):
        M3 = cur.reshape(3, -1)
        avg = np.mean(M3, axis=0)
        rat = M3 / avg[None, :]
        lo_obs = min(lo_obs, float(np.min(rat)))
        hi_obs = max(hi_obs, float(np.max(rat)))
        cur = avg
    assert abs(float(cur[0]) - 1.0) < 1e-12
    assert lo_obs >= m_min - 1e-12 and hi_obs <= m_max + 1e-12
    return lo_obs, hi_obs


def build_phi_orbit_map(k, a_mult=4, b_add=1):
    """
    Build exact orbit coordinates for the 3-adic odometer phi(y) = 4y + 1 (mod 3^k):
      orb[t] = phi^t(0)  (single full-length cycle of length 3^k by LTE!).
      t_of[y] = t such that phi^t(0) == y.
    """
    N = 3 ** k
    orb = np.empty(N, dtype=np.int64)
    t_of = np.empty(N, dtype=np.int64)
    y = 0
    for t in range(N):
        orb[t] = y
        t_of[y] = t
        y = (a_mult * y + b_add) % N
    assert y == 0 and np.unique(orb).size == N, "Not a single full-length cycle!"
    return orb, t_of


def build_phi_tube_cascade(k, r_flat, m_min, m_max):
    """
    LTE phi-tube cascade INSIDE H(m_min, m_max):
      In odometer time t = t_of[y], define f(y) = g(floor(t / 3^{r_flat})), where g is an extremal
      (k - r_flat)-level Harnack cascade!
      Because t |-> phi^t(0) preserves ALL 3-adic cylinders mod 3^j by LTE, f is EXACTLY inside H(m_min, m_max),
      AND f(4y + 1) == f(y) on (1 - 3^{-r_flat}) of all points!
    """
    _, t_of = build_phi_orbit_map(k, 4, 1)
    mid_v = 3.0 - m_min - m_max
    M_list = []
    for j in range(1, k + 1):
        Np = 3 ** (j - 1)
        if j <= r_flat:
            M_list.append(np.ones((Np, 3)))
        else:
            Mj = np.full((Np, 3), mid_v); Mj[:, 0] = m_max; Mj[:, 2] = m_min
            M_list.append(Mj)
    f_t = cascade_from_M_list(M_list)
    f_y = f_t[t_of]
    # Verify f_y is STRICTLY inside H(m_min, m_max) in y-coordinates!
    check_harnack_cone(f_y, m_min, m_max)
    return f_y


def pga_operator(k, fwd_fn, adj_fn, N_out, m_min, m_max, z_target, n_restarts=4, n_steps=75, seed=515):
    """Generic matrix-free PGA maximizing E[(T f)^{-1}] / E[f^{-1}] over f in H(m_min, m_max), Z_in >= z_target."""
    rng = np.random.default_rng(seed)
    N_in = 3 ** k
    mid_v = 3.0 - m_min - m_max
    best = (0.0, 0.0, 0.0, None, None)

    for trial in range(n_restarts):
        M_list = []
        for j in range(1, k + 1):
            Np = 3 ** (j - 1)
            if trial == 0:
                raw = np.full((Np, 3), mid_v); raw[:, 0] = m_max; raw[:, 2] = m_min
            elif trial == 1:
                raw = np.where(rng.random((Np, 3)) < 0.5, m_min, m_max)
            elif trial == 2:
                if j <= 2:
                    raw = 1.0 + rng.normal(0.0, 0.03, (Np, 3))
                else:
                    raw = np.full((Np, 3), mid_v); raw[:, 0] = m_min; raw[:, 2] = m_max
            else:
                # Seed with LTE phi-tube structure (extracted as multipliers of a phi-tube!)
                if j <= max(1, k - 5):
                    raw = 1.0 + rng.normal(0.0, 0.03, (Np, 3))
                else:
                    raw = np.full((Np, 3), mid_v); raw[:, 0] = m_max; raw[:, 2] = m_min
            M_list.append(proj_box_simplex_3(raw + rng.normal(0.0, 0.02, (Np, 3)), m_min, m_max))

        for step in range(n_steps):
            f_lvls = [np.array([1.0])]
            for Mj in M_list:
                f_lvls.append((Mj.T * f_lvls[-1][None, :]).reshape(-1))
            f = f_lvls[-1]
            cur = fwd_fn(f)
            Z_in = float(np.mean(1.0 / f))
            Z_out = float(np.mean(1.0 / cur))
            R = Z_out / Z_in
            if Z_in >= z_target and R > best[0]:
                best = (R, Z_in, Z_out, f.copy(), cur.copy())
            v = (-1.0 / (N_out * Z_out)) * (cur ** (-2.0))
            v = adj_fn(v)
            g_in = (-1.0 / (N_in * Z_in)) * (f ** (-2.0))
            grad_f = (v - g_in) + (3.5 * g_in if Z_in < z_target else 0.0)
            g_cur = grad_f
            grads_M = [None] * k
            for j in range(k - 1, -1, -1):
                G = g_cur.reshape(3, -1)
                grads_M[j] = (G * f_lvls[j][None, :]).T
                g_cur = np.sum(G * M_list[j].T, axis=0)
            gn = math.sqrt(sum(float(np.sum(gm * gm)) for gm in grads_M))
            if gn < 1e-14:
                break
            sz = 0.45 * (0.985 ** step) / gn
            for j in range(k):
                M_list[j] = proj_box_simplex_3(M_list[j] + sz * grads_M[j], m_min, m_max)
    return best


def exact_K2_trunc2_4terms():
    """
    Compute the EXACT 4-term symbolic expansion of ((K_2^{(2)})^2 f)(9t + c) for each c in 0..8:
      ((K_2^{(2)})^2 f)(9t + c) = sum_{i=0..3} w_i * f(A_i * t + B_i)
    Derivation from exact K_2^{(2)}:
      (K_2^{(2)} g)(3q + 0) = (3/4)  g(4q)     + (3/8)  g(8q + 1)
      (K_2^{(2)} g)(3q + 1) = (3/16) g(16q + 8) + (3/32) g(32q + 17)
      (K_2^{(2)} g)(3q + 2) = (3/2)  g(2q + 1)  + (3/64) g(64q + 56)
    Returns dict c -> list of 4 tuples (w_num, w_den, A, B) sorted by descending weight!
    """
    # Step 1: r = 9t + c = 3*(3t + c//3) + (c % 3)
    # Represent affine index u = alpha * t + beta -> split u = 3*(alpha_q * t + beta_q) + rem
    # Note: 3 | alpha always after Step 1 because q = 3t + (c//3)!
    def k2_terms_for_rem(rem):
        if rem == 0:
            return [(3, 4, 4, 0), (3, 8, 8, 1)]
        elif rem == 1:
            return [(3, 16, 16, 8), (3, 32, 32, 17)]
        else:
            return [(3, 2, 2, 1), (3, 64, 64, 56)]

    table = {}
    for c in range(9):
        q0_a, q0_b = 3, c // 3
        rem1 = c % 3
        terms = []
        for wn1, wd1, a1, b1 in k2_terms_for_rem(rem1):
            # u1 = a1 * (3t + q0_b) + b1 = (3*a1)*t + (a1*q0_b + b1)
            u1_a = a1 * q0_a
            u1_b = a1 * q0_b + b1
            assert u1_a % 3 == 0
            rem2 = u1_b % 3
            q1_a = u1_a // 3
            q1_b = u1_b // 3
            for wn2, wd2, a2, b2 in k2_terms_for_rem(rem2):
                wn = wn1 * wn2
                wd = wd1 * wd2
                g = math.gcd(wn, wd)
                wn //= g; wd //= g
                A = a2 * q1_a
                B = a2 * q1_b + b2
                terms.append((wn, wd, A, B))
        terms.sort(key=lambda x: x[0] / x[1], reverse=True)
        table[c] = terms
    return table


def part1_odometer_vs_shift():
    print("=" * 118)
    print("PART 1: [AM1] ODOMETER-VS-SHIFT DISSECTION OF K_2^{(2)} & PAIRWISE COLD/WARM INEQUALITY AUDIT")
    print("=" * 118)
    t0 = time.time()
    m_min, m_max = 1.0 / 3.0, 39.0 / 25.0
    mid_v = 3.0 - m_min - m_max
    psi_e = (1.0 / m_min + 1.0 / mid_v + 1.0 / m_max) / 3.0

    # Verify exact 4-term symbolic expansion against apply_K2_trunc(apply_K2_trunc(f, 2), 2)!
    table4 = exact_K2_trunc2_4terms()
    rng_v = np.random.default_rng(123)
    f_v = np.exp(rng_v.normal(0.0, 0.4, 243))
    out_ref = apply_K2_trunc(apply_K2_trunc(f_v, 2), 2)
    t_arr = np.arange(243, dtype=np.int64)
    max_sym_err = 0.0
    for c in range(9):
        acc = np.zeros(243, dtype=np.float64)
        for wn, wd, A, B in table4[c]:
            acc += (wn / wd) * f_v[(A * t_arr + B) % 243]
        max_sym_err = max(max_sym_err, float(np.max(np.abs(acc - out_ref[c::9]))))
    assert max_sym_err < 1e-14
    print(f"\n  [Exact Check] 4-term symbolic expansion of (K_2^{{(2)}})^2 matches array op to max err = {max_sym_err:.2e}!")

    # -------------------------------------------------------------------------
    # [AM1-1] Pure Odometer Phi_c (4y+1) vs Pairwise Shift Psi_c (2y+1) vs (K_2^{(2)})^2 & K_2^2
    # -------------------------------------------------------------------------
    print("\n[AM1-1] PURE ODOMETER Phi_c(y)=4y+1 vs PURE SHIFT Psi_c(y)=2y+1 vs (K_2^{(2)})^2 & K_2^2 INSIDE H(1/3, 39/25):")
    print("  1. LTE Exact phi-Tube Counterexample f(phi^t(0)) = g(floor(t / 3^{r_flat})) (VERIFIED inside H(1/3, 39/25)!):")
    print("     Because phi(y)=4y+1 is a 3-adic odometer (single cycle 3^k by LTE), f(4y+1) == f(y) on (1 - 3^{-r_flat}) of Z/3^k Z!")
    print("     r_flat |  d |  k |  Z_in  | Phi_{1/4} (1 / 2 / 3 st) | Phi_{1/5} (1 / 2 st) | Psi_{1/3} (1 / 2 st) | (K_2^{(2)})^2 |  K_2^2")
    print("     " + "-" * 116)
    for d in [5, 6]:
        for r_flat in [0, 1, 2, 3, 4]:
            k = r_flat + d
            if k > 10:
                continue
            f_tube = build_phi_tube_cascade(k, r_flat, m_min, m_max)
            z0 = float(np.mean(1.0 / f_tube))
            p4_1 = apply_affine_conv(f_tube, 4, 1, 0.25)
            p4_2 = apply_affine_conv(p4_1, 4, 1, 0.25)
            p4_3 = apply_affine_conv(p4_2, 4, 1, 0.25)
            p5_1 = apply_affine_conv(f_tube, 4, 1, 0.20)
            p5_2 = apply_affine_conv(p5_1, 4, 1, 0.20)
            ps_1 = apply_affine_conv(f_tube, 2, 1, 1.0 / 3.0)
            ps_2 = apply_affine_conv(ps_1, 2, 1, 1.0 / 3.0)
            k22 = apply_K2_trunc(apply_K2_trunc(f_tube, 2), 2)
            k2inf = solve_K2(solve_K2(f_tube))
            r_p4 = (float(np.mean(1 / p4_1)) / z0, float(np.mean(1 / p4_2)) / z0, float(np.mean(1 / p4_3)) / z0)
            r_p5 = (float(np.mean(1 / p5_1)) / z0, float(np.mean(1 / p5_2)) / z0)
            r_ps = (float(np.mean(1 / ps_1)) / z0, float(np.mean(1 / ps_2)) / z0)
            r_k22 = float(np.mean(1 / k22)) / z0
            r_k2i = float(np.mean(1 / k2inf)) / z0
            print(
                f"       {r_flat:2d}   | {d:2d} | {k:2d} | {z0:6.2f} |  "
                f"{r_p4[0]:.4f} / {r_p4[1]:.4f} / {r_p4[2]:.4f}  |   "
                f"{r_p5[0]:.4f} / {r_p5[1]:.4f}    |   "
                f"{r_ps[0]:.4f} / {r_ps[1]:.4f}    |     "
                f"{r_k22:.4f}    | {r_k2i:.4f}"
            )

    print("\n  2. Matrix-Free PGA Comparison at k = 6, 7, 8 (Scale-Saturated Z >= 0.80*psi^k AND Fixed Z >= 9.65):")
    print("     k | mode       | Phi_{1/5}^1 | Phi_{1/5}^2 | Phi_{1/4}^1 | Phi_{1/4}^2 | Psi_{1/3}^2 | (K_2^{(2)})^2")
    print("     " + "-" * 100)
    pga_k22_store = {}
    for k in [6, 7, 8]:
        N = 3 ** k
        z_sat = 0.80 * (psi_e ** k)
        nr = 3 if k <= 7 else 2
        ns = 65 if k <= 7 else 45
        for mtag, zt in [("SAT", z_sat), ("FIX(9.65)", 9.65)]:
            r_p51 = pga_operator(k, lambda f: apply_affine_conv(f, 4, 1, 0.2), lambda v: apply_affine_conv_adj(v, 4, 1, 0.2), N, m_min, m_max, zt, nr, ns, 100 + k)[0]
            r_p52 = pga_operator(k, lambda f: apply_affine_conv(apply_affine_conv(f, 4, 1, 0.2), 4, 1, 0.2), lambda v: apply_affine_conv_adj(apply_affine_conv_adj(v, 4, 1, 0.2), 4, 1, 0.2), N, m_min, m_max, zt, nr, ns, 200 + k)[0]
            r_p41 = pga_operator(k, lambda f: apply_affine_conv(f, 4, 1, 0.25), lambda v: apply_affine_conv_adj(v, 4, 1, 0.25), N, m_min, m_max, zt, nr, ns, 300 + k)[0]
            r_p42 = pga_operator(k, lambda f: apply_affine_conv(apply_affine_conv(f, 4, 1, 0.25), 4, 1, 0.25), lambda v: apply_affine_conv_adj(apply_affine_conv_adj(v, 4, 1, 0.25), 4, 1, 0.25), N, m_min, m_max, zt, nr, ns, 400 + k)[0]
            r_ps2 = pga_operator(k, lambda f: apply_affine_conv(apply_affine_conv(f, 2, 1, 1/3), 2, 1, 1/3), lambda v: apply_affine_conv_adj(apply_affine_conv_adj(v, 2, 1, 1/3), 2, 1, 1/3), N, m_min, m_max, zt, nr, ns, 500 + k)[0]
            res_k22 = pga_operator(k, lambda f: apply_K2_trunc(apply_K2_trunc(f, 2), 2), lambda v: apply_K2_trunc_adj(apply_K2_trunc_adj(v, 2), 2), 9 * N, m_min, m_max, zt, nr + 1, ns + 10, 600 + k)
            pga_k22_store[(k, mtag)] = res_k22
            # Also check LTE phi-tube lower bound for Phi_c at FIX(9.65) (max over r_flat = 0..k-6)!
            if mtag == "FIX(9.65)" and k >= 6:
                for rf in range(k - 5):
                    ft = build_phi_tube_cascade(k, rf, m_min, m_max)
                    z0 = float(np.mean(1.0 / ft))
                    if z0 >= zt:
                        r_p51 = max(r_p51, float(np.mean(1.0 / apply_affine_conv(ft, 4, 1, 0.2))) / z0)
                        r_p52 = max(r_p52, float(np.mean(1.0 / apply_affine_conv(apply_affine_conv(ft, 4, 1, 0.2), 4, 1, 0.2))) / z0)
                        r_p41 = max(r_p41, float(np.mean(1.0 / apply_affine_conv(ft, 4, 1, 0.25))) / z0)
                        r_p42 = max(r_p42, float(np.mean(1.0 / apply_affine_conv(apply_affine_conv(ft, 4, 1, 0.25), 4, 1, 0.25))) / z0)
            print(
                f"     {k} | {mtag:10s} |   {r_p51:7.4f}   |   {r_p52:7.4f}   |   {r_p41:7.4f}   |   {r_p42:7.4f}   |   {r_ps2:7.4f}   |    {res_k22[0]:7.4f}"
            )

    # -------------------------------------------------------------------------
    # [AM1-2] Exact 4-Term Support of (K_2^{(2)})^2 for all c mod 9 & r mod 27!
    # -------------------------------------------------------------------------
    print("\n[AM1-2] EXACT 4-TERM EXPANSION OF ((K_2^{(2)})^2 f)(9t + c) = sum_{i=1}^4 w_{c,i} f(A_{c,i} t + B_{c,i}):")
    print("   c | sum w | Term 1 (w, A*t+B)       | Term 2 (w, A*t+B)       | Term 3 (w, A*t+B)       | Term 4 (w, A*t+B)")
    print("  " + "-" * 114)
    for c in range(9):
        ts = table4[c]
        sw = sum(wn / wd for wn, wd, _, _ in ts)
        s_terms = " | ".join(f"{wn:2d}/{wd:<4d} ({A:4d}t+{B:<4d})" for wn, wd, A, B in ts)
        print(f"   {c} | {sw:5.3f} | {s_terms}")

    print("\n  Exact 4-Term Support {y_1, y_2, y_3, y_4} mod 27 for Every r mod 27 (3 nmid r), Plus Pairwise Mod-3 / Mod-9 Separation:")
    print("   r mod 27 | c=r%9 | {y_1, y_2, y_3, y_4} mod 27 | {y_i mod 3} | #distinct mod 3 | #distinct mod 9 | #distinct mod 27")
    print("  " + "-" * 110)
    for r in range(27):
        if r % 3 == 0:
            continue
        c = r % 9
        t = r // 9
        ys = [(A * t + B) % 27 for _, _, A, B in table4[c]]
        m3 = [y % 3 for y in ys]
        d3 = len(set(m3))
        d9 = len(set(y % 9 for y in ys))
        d27 = len(set(ys))
        print(
            f"     {r:2d}     |   {c}   | [{ys[0]:2d}, {ys[1]:2d}, {ys[2]:2d}, {ys[3]:2d}]           "
            f"| {m3}   |        {d3}        |        {d9}        |        {d27}"
        )

    # -------------------------------------------------------------------------
    # [AM1-3] Elementary Pairwise & 4-Term Cold/Warm Regime Split + AM-GM Audit on f*!
    # -------------------------------------------------------------------------
    print("\n[AM1-3] ELEMENTARY ANALYTIC BOUND AUDIT ON PGA EXTREMIZERS f* OF (K_2^{(2)})^2 (k = 6, 7, 8):")
    print("  1. Elementary Pairwise & 4-Term Weighted AM-GM Upper Bounds vs Exact Z_out((K_2^{(2)})^2 f*):")
    print("     (4-term AM-GM: (sum w_i f(y_i))^{-1} <= prod (a_i/w_i)^{a_i} f(y_i)^{-a_i} with a_i = w_i / sum w_j!)")
    print("     (2-term AM-GM on top 2 terms (1,2): (w_1 f_1 + w_2 f_2)^{-1} <= (2*sqrt(w_1 w_2))^{-1} f_1^{-1/2} f_2^{-1/2}!)")
    print("     k | mode      |  Z_in  | Exact Z_out (R) | 4-term AM-GM (R_4) | 2-term AM-GM (R_2) | 4-term CS/Jensen (R_J)")
    print("     " + "-" * 102)
    for k in [6, 7, 8]:
        N = 3 ** k
        t_arr = np.arange(N, dtype=np.int64)
        for mtag in ["SAT", "FIX(9.65)"]:
            R_ex, zi, zo, f_st, _ = pga_k22_store[(k, mtag)]
            z_am4 = 0.0
            z_am2 = 0.0
            z_jen = 0.0
            for c in range(9):
                ts = table4[c]
                ws = [wn / wd for wn, wd, _, _ in ts]
                sw = sum(ws)
                ys = [f_st[(A * t_arr + B) % N] for _, _, A, B in ts]
                # Exact 4-term weighted AM-GM with a_i = w_i / sw -> (1/sw) * prod ys[i]^{-w_i/sw}!
                prod4 = np.ones(N, dtype=np.float64)
                for wi, yi in zip(ws, ys):
                    prod4 *= yi ** (-wi / sw)
                z_am4 += float(np.mean(prod4)) / (9.0 * sw)
                # 2-term AM-GM on top 2 terms (weighted optimal exponents a1=w1/(w1+w2), a2=w2/(w1+w2))!
                sw2 = ws[0] + ws[1]
                prod2 = (ys[0] ** (-ws[0] / sw2)) * (ys[1] ** (-ws[1] / sw2))
                z_am2 += float(np.mean(prod2)) / (9.0 * sw2)
                # Trivial Jensen bound (1/sw) * Z_in!
                z_jen += zi / (9.0 * sw)
            print(
                f"     {k} | {mtag:9s} | {zi:6.2f} | {zo:6.2f} ({R_ex:.4f}) | "
                f"{z_am4:7.2f} ({z_am4/zi:.4f})   | {z_am2:7.2f} ({z_am2/zi:.4f})   | {z_jen:7.2f} ({z_jen/zi:.4f})"
            )

    print("\n  2. Elementary Two-Regime Cold/Warm Split ({f(y_i) <= tau} vs {f(y_i) > tau}) on k = 8 PGA Extremizers:")
    print("     For each r = 9t + c:")
    print("       - 2-term Cold/Warm UB: if f(y_1) > tau or f(y_2) > tau -> <= 1/(min(w_1,w_2)*tau) [warm B_2(tau)],")
    print("         else BOTH f(y_1), f(y_2) <= tau -> bound by (w_1 f(y_1) + w_2 f(y_2))^{-1} <= (1/w_1) f(y_1)^{-1} 1_{both<=tau}!")
    print("       - 4-term Cold/Warm UB: if ANY f(y_i) > tau -> <= 1/(w_i * tau) [warm B_4(tau)],")
    print("         else ALL 4 <= tau -> exact S(r)^{-1} 1_{all4<=tau}!")
    for mtag in ["SAT", "FIX(9.65)"]:
        R_ex, zi, zo, f_st, _ = pga_k22_store[(8, mtag)]
        N = f_st.size
        t_arr = np.arange(N, dtype=np.int64)
        print(f"\n     --- k = 8 {mtag} (Z_in = {zi:.2f}, exact Z_out = {zo:.2f}, R = {R_ex:.4f}) ---")
        print("     tau  | 2-term: P(both<=tau) | theta_2=cold/Z_in | B_2(warm) | UB_2/Z_in | 4-term: P(all4<=tau) | theta_4=cold/Z_in | B_4(warm) | UB_4/Z_in")
        print("     " + "-" * 132)
        for tau in [0.05, 0.10, 0.20, 0.35, 0.50, 0.75]:
            p2_tot, c2_tot, b2_tot = 0.0, 0.0, 0.0
            p4_tot, c4_tot, b4_tot = 0.0, 0.0, 0.0
            for c in range(9):
                ts = table4[c]
                ws = [wn / wd for wn, wd, _, _ in ts]
                ys = [f_st[(A * t_arr + B) % N] for _, _, A, B in ts]
                # 2-term split on top 2 terms (w0, y0) and (w1, y1):
                both_cold = (ys[0] <= tau) & (ys[1] <= tau)
                p2_tot += float(np.mean(both_cold)) / 9.0
                # Exact 2-term elementary upper bound: on warm set, <= 1/(w0*tau) if y0>tau else 1/(w1*tau) (or min of both!)
                warm2_ub = np.where(ys[0] > tau, 1.0 / (ws[0] * tau), 1.0 / (ws[1] * tau))
                warm2_ub = np.where((ys[0] > tau) & (ys[1] > tau), 1.0 / ((ws[0] + ws[1]) * tau), warm2_ub)
                b2_tot += float(np.mean(np.where(both_cold, 0.0, warm2_ub))) / 9.0
                # On double-cold set: elementary bound (w0 y0 + w1 y1)^{-1} <= 1 / (w0 y0) [or tighter 1/(w0 y0 + w1 y1)]
                cold2_el = (1.0 / (ws[0] * ys[0] + ws[1] * ys[1])) * both_cold
                c2_tot += float(np.mean(cold2_el)) / 9.0

                # 4-term split:
                all4_cold = (ys[0] <= tau) & (ys[1] <= tau) & (ys[2] <= tau) & (ys[3] <= tau)
                p4_tot += float(np.mean(all4_cold)) / 9.0
                # Warm bound: sum_{i: y_i > tau} w_i * tau in denominator!
                w_warm_sum = np.zeros(N, dtype=np.float64)
                for wi, yi in zip(ws, ys):
                    w_warm_sum += np.where(yi > tau, wi * tau, 0.0)
                warm4_ub = np.where(all4_cold, 0.0, 1.0 / np.maximum(w_warm_sum, 1e-30))
                b4_tot += float(np.mean(warm4_ub)) / 9.0
                s4 = ws[0] * ys[0] + ws[1] * ys[1] + ws[2] * ys[2] + ws[3] * ys[3]
                c4_tot += float(np.mean(np.where(all4_cold, 1.0 / s4, 0.0))) / 9.0

            print(
                f"     {tau:4.2f} |       {p2_tot:8.5f}       |      {c2_tot/zi:7.4f}      |  {b2_tot:7.3f}  |  {(c2_tot+b2_tot)/zi:7.4f}  | "
                f"      {p4_tot:8.5f}       |      {c4_tot/zi:7.4f}      |  {b4_tot:7.3f}  |  {(c4_tot+b4_tot)/zi:7.4f}"
            )

        # Also test RESIDUE-ADAPTED elementary Cold/Warm Split (avoiding tiny 9/2048 & 9/4096 weights on c=1,2,8!):
        #   - c in {5, 6, 8}: trivial 1-term/2-term Jensen (already <= 0.181 * Z_in combined! zero tau dependence!)
        #   - c in {0, 1, 2}: top 2 terms (weights >= 9/64)
        #   - c in {3, 4, 7}: top 3 or 4 terms (weights >= 9/512; for c=4 top 3 >= 9/512, for c=3,7 all 4 >= 9/512!)
        print(f"     Residue-Adapted Elementary Split (c in {{5,6,8}}: Jensen; c in {{0,1,2}}: top-2; c in {{3,4,7}}: top-3/4, min_w >= 9/512):")
        for tau in [0.15, 0.25, 0.35, 0.50, 0.75]:
            theta_ad, b_ad = 0.0, 0.0
            for c in range(9):
                ts = table4[c]
                ws = [wn / wd for wn, wd, _, _ in ts]
                ys = [f_st[(A * t_arr + B) % N] for _, _, A, B in ts]
                if c in (5, 6, 8):
                    # Exact 1-line Jensen on sum of weights: <= (1 / sum_w) * Z_in!
                    theta_ad += (1.0 / sum(ws)) / 9.0
                else:
                    m_use = 2 if c in (0, 1, 2) else (3 if c == 4 else 4)
                    w_u = ws[:m_use]
                    y_u = ys[:m_use]
                    all_c = np.ones(N, dtype=bool)
                    w_warm = np.zeros(N, dtype=np.float64)
                    s_u = np.zeros(N, dtype=np.float64)
                    for wi, yi in zip(w_u, y_u):
                        all_c &= (yi <= tau)
                        w_warm += np.where(yi > tau, wi * tau, 0.0)
                        s_u += wi * yi
                    b_ad += float(np.mean(np.where(all_c, 0.0, 1.0 / np.maximum(w_warm, 1e-30)))) / 9.0
                    theta_ad += float(np.mean(np.where(all_c, 1.0 / s_u, 0.0))) / (9.0 * zi)
            print(f"       tau={tau:4.2f}: theta_adapted = {theta_ad:.4f}, B_adapted = {b_ad:6.3f}  ==>  total UB = {theta_ad*zi + b_ad:6.2f} (UB/Z_in = {theta_ad + b_ad/zi:.4f})")

    print(f"\n  [Part 1 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 2: [AM2] 5x + 1 BACKWARD-TREE CERTIFICATES & 3x - 1 REFLECTION CHECK
# =============================================================================

def build_5x1_graph(m):
    """
    Exact backward-tree graph for Compressed 5x + 1: T_5(n) = n/2 (even), (5n+1)/2 (odd)
    on (Z/5^m Z)^x (size 4 * 5^{m-1}):
      - a == 1, 2, 4 (mod 5): only even preimage 2a
      - a == 13 (mod 25): (2a-1)/5 == 0 (mod 5) -> dead end (N_k^{(5)}(5t) = 1!), homogeneous T(v)_a = v_{2a}
      - a == 3, 8, 18, 23 (mod 25): r = ((2a-1)//5) % 5^{m-1}, 5 lifts {r + s*5^{m-1} : s=0..4} in (Z/5^m Z)^x!
    """
    M = 5 ** m
    M_prev = 5 ** (m - 1)
    res = [a for a in range(M) if a % 5 != 0]
    idx_of = {a: idx for idx, a in enumerate(res)}
    N = len(res)
    even_idx = [idx_of[(2 * a) % M] for a in res]
    dead_end = [a % 25 == 13 for a in res]
    has_odd = [a % 25 in (3, 8, 18, 23) for a in res]
    odd_lifts = []
    for a in res:
        if a % 25 in (3, 8, 18, 23):
            r = ((2 * a - 1) // 5) % M_prev
            odd_lifts.append([idx_of[r + s * M_prev] for s in range(5)])
        else:
            odd_lifts.append(None)
    return {
        "kind": "compressed_5x1",
        "m": m,
        "modulus": M,
        "num_states": N,
        "residues": res,
        "idx_of": idx_of,
        "even_idx": even_idx,
        "dead_end": dead_end,
        "has_odd": has_odd,
        "odd_lifts": odd_lifts,
    }


def build_3xm1_graph(m):
    """
    Exact backward-tree graph for Compressed 3x - 1: T_-(n) = n/2 (even), (3n-1)/2 (odd)
    on (Z/3^m Z)^x (size 2 * 3^{m-1}):
      - a == 2 (mod 3): only even preimage 2a
      - a == 4 (mod 9): (2a+1)/3 == 0 (mod 3) -> dead end (N_k^{3x-1}(3t) = 1!)
      - a == 1, 7 (mod 9): r = ((2a+1)//3) % 3^{m-1}, 3 lifts {r + s*3^{m-1} : s=0,1,2} in (Z/3^m Z)^x!
    """
    M = 3 ** m
    M_prev = 3 ** (m - 1)
    res = [a for a in range(M) if a % 3 != 0]
    idx_of = {a: idx for idx, a in enumerate(res)}
    N = len(res)
    even_idx = [idx_of[(2 * a) % M] for a in res]
    dead_end = [a % 9 == 4 for a in res]
    has_odd = [a % 9 in (1, 7) for a in res]
    odd_lifts = []
    for a in res:
        if a % 9 in (1, 7):
            r = ((2 * a + 1) // 3) % M_prev
            odd_lifts.append([idx_of[r + s * M_prev] for s in range(3)])
        else:
            odd_lifts.append(None)
    return {
        "kind": "compressed_3xm1",
        "m": m,
        "modulus": M,
        "num_states": N,
        "residues": res,
        "idx_of": idx_of,
        "even_idx": even_idx,
        "dead_end": dead_end,
        "has_odd": has_odd,
        "odd_lifts": odd_lifts,
    }


def power_iter_general(graph, is_max):
    N = graph["num_states"]
    even_idx = np.array(graph["even_idx"], dtype=np.int64)
    has_odd = np.array(graph["has_odd"], dtype=bool)
    lifts_arr = np.array([graph["odd_lifts"][i] for i in range(N) if graph["has_odd"][i]], dtype=np.int64)

    v = np.ones(N, dtype=np.float64)
    for _ in range(4000):
        out = v[even_idx].copy()
        if is_max:
            out[has_odd] += np.max(v[lifts_arr], axis=1)
        else:
            out[has_odd] += np.min(v[lifts_arr], axis=1)
        out /= float(np.mean(out))
        if float(np.max(np.abs(out - v))) < 1e-14:
            v = out
            break
        v = out
    out = v[even_idx].copy()
    if is_max:
        out[has_odd] += np.max(v[lifts_arr], axis=1)
    else:
        out[has_odd] += np.min(v[lifts_arr], axis=1)
    return v, float(np.min(out / v)), float(np.max(out / v))


def verify_cert_pure_int_general(graph, vec, P, Q, is_max, require_c1_dead_end=False):
    """100% pure Python int verifier (zero floats, zero numpy!)."""
    N = graph["num_states"]
    assert len(vec) == N
    for x in vec:
        assert type(x) is int and x >= 1
    even_idx = graph["even_idx"]
    has_odd = graph["has_odd"]
    dead_end = graph["dead_end"]
    odd_lifts = graph["odd_lifts"]

    min_slack = None
    min_dead_slack = None
    for i in range(N):
        val = vec[even_idx[i]]
        if has_odd[i]:
            lifts = odd_lifts[i]
            if is_max:
                val = val + max(vec[j] for j in lifts)
            else:
                val = val + min(vec[j] for j in lifts)
        if is_max:
            slack = P * vec[i] - Q * val
            if dead_end[i]:
                d_slack = P * vec[i] - Q * val - Q
                if min_dead_slack is None or d_slack < min_dead_slack:
                    min_dead_slack = d_slack
        else:
            slack = Q * val - P * vec[i]
        if min_slack is None or slack < min_slack:
            min_slack = slack
    ok = (min_slack >= 0) and ((not require_c1_dead_end) or (min_dead_slack >= 0))
    return ok, min_slack, min_dead_slack


def find_compact_int_cert_general(graph, v_float, P, Q, is_max, require_c1_dead_end=False):
    v_norm = v_float / float(np.min(v_float))
    N = graph["num_states"]
    even_idx = graph["even_idx"]
    has_odd = graph["has_odd"]
    dead_end = graph["dead_end"]
    odd_lifts = graph["odd_lifts"]

    def repair(vec_init, max_rounds=120):
        vec = list(vec_init)
        for _ in range(max_rounds):
            changed = False
            for i in range(N):
                val = vec[even_idx[i]]
                if has_odd[i]:
                    lifts = odd_lifts[i]
                    val = val + (max(vec[j] for j in lifts) if is_max else min(vec[j] for j in lifts))
                if is_max:
                    rhs = Q * val + (Q if (require_c1_dead_end and dead_end[i]) else 0)
                    if P * vec[i] < rhs:
                        vec[i] = (rhs + P - 1) // P
                        changed = True
                else:
                    lhs = Q * val
                    if lhs < P * vec[i]:
                        nv = lhs // P
                        if nv < 1:
                            return None
                        vec[i] = nv
                        changed = True
            if not changed:
                ok, ms, mds = verify_cert_pure_int_general(graph, vec, P, Q, is_max, require_c1_dead_end)
                return (vec, ms, mds) if ok else None
        ok, ms, mds = verify_cert_pure_int_general(graph, vec, P, Q, is_max, require_c1_dead_end)
        return (vec, ms, mds) if ok else None

    scales = [
        20, 40, 60, 100, 150, 200, 300, 400, 500, 600, 800, 1000, 1500,
        2000, 3000, 5000, 10000, 20000, 50000,
    ]
    best = None
    for S in scales:
        raw = [max(1, int(round(S * float(x)))) for x in v_norm]
        ok, ms, mds = verify_cert_pure_int_general(graph, raw, P, Q, is_max, require_c1_dead_end)
        if ok:
            mv = max(raw)
            if best is None or mv < best[0]:
                best = (mv, raw, ms, mds, S, False)
            continue
        res = repair(raw)
        if res is not None:
            vec, ms, mds = res
            mv = max(vec)
            if best is None or mv < best[0]:
                best = (mv, vec, ms, mds, S, True)
    assert best is not None, f"Failed cert search for {P}/{Q}, is_max={is_max}"
    mv, vec, ms, mds, S_hit, used_rep = best
    ok, ms2, mds2 = verify_cert_pure_int_general(graph, vec, P, Q, is_max, require_c1_dead_end)
    assert ok and ms == ms2 and mds == mds2
    return {
        "P": P,
        "Q": Q,
        "ratio": P / Q,
        "is_max": is_max,
        "require_c1_dead_end": require_c1_dead_end,
        "vec": vec,
        "min_val": min(vec),
        "max_val": max(vec),
        "max_bits": max(vec).bit_length(),
        "min_slack": ms,
        "min_dead_end_slack": mds,
        "C_upper": 1 if (is_max and require_c1_dead_end) else None,
        "scale_seed": S_hit,
        "used_repair": used_rep,
    }


def part2_5x1_and_3xm1():
    print("\n" + "=" * 118)
    print("PART 2: [AM2] 5x + 1 BACKWARD-TREE PURE-N CERTIFICATES & 3x - 1 EXACT REFLECTION THEOREM")
    print("=" * 118)
    t0 = time.time()

    # -------------------------------------------------------------------------
    # [AM2-1] Compressed 5x + 1 on (Z/5^m Z)^x for m = 2, 3, 4 (avg = 6/5 = 1.20)
    # -------------------------------------------------------------------------
    print("\n[AM2-1] Compressed 5x + 1 Backward-Tree Bounds [alpha_m^{(5)}, beta_m^{(5)}] on (Z/5^m Z)^x (exact avg = 6/5 = 1.200000):")
    print("   m | 4*5^{m-1} | alpha_m^{(5)} (LB) | alpha gap | beta_m^{(5)} (UB) | beta gap  | v_max/v_min | w_max/w_min")
    print("  " + "-" * 106)
    g5_dict = {}
    float_5x1 = {}
    for m in [2, 3, 4, 5]:
        g = build_5x1_graph(m)
        g5_dict[m] = g
        vmin, alo, ahi = power_iter_general(g, is_max=False)
        vmax, blo, bhi = power_iter_general(g, is_max=True)
        float_5x1[m] = (vmin, alo, vmax, bhi)
        print(
            f"  {m:2d} |   {g['num_states']:5d}   |     {alo:10.7f}     |  {ahi-alo:8.2e} |     {bhi:10.7f}    |  {bhi-blo:8.2e} | "
            f"  {np.max(vmin)/np.min(vmin):7.4f}   |   {np.max(vmax)/np.min(vmax):7.4f}"
        )

    # Choose crisp rational targets strictly inside [alpha_m, beta_m] for m = 3 (100 states) and m = 4 (500 states)!
    vmin3, a3, vmax3, b3 = float_5x1[3]
    vmin4, a4, vmax4, b4 = float_5x1[4]

    # Pick clean tight fractions strictly inside [alpha_m, beta_m]
    def pick_clean_lb(alpha):
        cands = [
            (119, 100), (59, 50), (47, 40), (117, 100), (29, 25), (23, 20), (11, 10),
        ]
        for P, Q in cands:
            if P / Q < alpha - 3e-4:
                return P, Q
        raise ValueError(alpha)

    def pick_clean_ub(beta):
        cands = [
            (121, 100), (61, 50), (123, 100), (31, 25), (5, 4), (63, 50), (127, 100), (32, 25), (13, 10),
        ]
        for P, Q in cands:
            if P / Q > beta + 3e-4:
                return P, Q
        raise ValueError(beta)

    p3_lb, q3_lb = pick_clean_lb(a3)
    p3_ub, q3_ub = pick_clean_ub(b3)
    p4_lb, q4_lb = pick_clean_lb(a4)
    p4_ub, q4_ub = pick_clean_ub(b4)

    specs_5x1 = [
        (f"5x1_m3_lb_{p3_lb}_{q3_lb}", g5_dict[3], vmin3, p3_lb, q3_lb, False, False),
        ("5x1_m3_lb_1163_1000", g5_dict[3], vmin3, 1163, 1000, False, False),
        (f"5x1_m3_ub_{p3_ub}_{q3_ub}_c1", g5_dict[3], vmax3, p3_ub, q3_ub, True, True),
        (f"5x1_m4_lb_{p4_lb}_{q4_lb}", g5_dict[4], vmin4, p4_lb, q4_lb, False, False),
        (f"5x1_m4_ub_{p4_ub}_{q4_ub}_c1", g5_dict[4], vmax4, p4_ub, q4_ub, True, True),
    ]

    certs_5x1 = {}
    print("\n  Exact Pure-Integer 5x + 1 Certificates (100% pure Python int verified, C = 1 for all upper bounds!):")
    print("  Certificate Name         | States |   P / Q   |  ratio  |  [min, max]     | bits | min_slack | dead_slack | C_ub")
    print("  " + "-" * 112)
    for name, g, vf, P, Q, is_max, req_c1 in specs_5x1:
        c = find_compact_int_cert_general(g, vf, P, Q, is_max, require_c1_dead_end=req_c1)
        certs_5x1[name] = c
        ds_str = f"{c['min_dead_end_slack']:10d}" if c["min_dead_end_slack"] is not None else "       N/A"
        cu_str = f"{c['C_upper']:4d}" if c["C_upper"] is not None else " N/A"
        print(
            f"  {name:24s} | {g['num_states']:6d} | {P:4d}/{Q:<4d} | {P/Q:7.4f} | "
            f"[{c['min_val']:5d}, {c['max_val']:6d}] | {c['max_bits']:4d} | "
            f"{c['min_slack']:9d} | {ds_str} | {cu_str}"
        )

    # Brute-force 5x + 1 N_k^{(5)}(a) verification & cycle map on a in {1..40} (5 nmid a), k = 0..24!
    cycles_5x1 = [
        {1, 3, 8, 4, 2},
        {13, 33, 83, 208, 104, 52, 26},
        {17, 43, 108, 54, 27, 68, 34},
    ]
    all_cyc_5x1 = set().union(*cycles_5x1)
    # Verify every cycle is strictly forward-invariant under T_5!
    for cyc in cycles_5x1:
        for x in cyc:
            tx = (x // 2) if (x % 2 == 0) else ((5 * x + 1) // 2)
            assert tx in cyc

    v3_key = f"5x1_m3_lb_{p3_lb}_{q3_lb}"
    w3_key = f"5x1_m3_ub_{p3_ub}_{q3_ub}_c1"
    v3_vec = certs_5x1[v3_key]["vec"]; v3_max = max(v3_vec)
    w3_vec = certs_5x1[w3_key]["vec"]
    g3_5 = g5_dict[3]

    memo_5 = {}
    def rec_Nk_5(x, k):
        if k == 0 or x % 5 == 0:
            return 1
        key = (x, k)
        if key not in memo_5:
            tot = rec_Nk_5(2 * x, k - 1)
            if x % 5 == 3:
                tot += rec_Nk_5((2 * x - 1) // 5, k - 1)
            memo_5[key] = tot
        return memo_5[key]

    K_5 = 24
    roots_5 = [a for a in range(1, 41) if a % 5 != 0]
    non_cyc_roots_5 = [a for a in roots_5 if a not in all_cyc_5x1]
    cyc_roots_5 = [a for a in roots_5 if a in all_cyc_5x1]
    rec_ok_5 = True
    non_cyc_coll_5 = 0
    max_n24_5 = 0
    sample_5 = []
    for a in roots_5:
        cur = {a}
        idx3 = g3_5["idx_of"][a % 125]
        for k in range(K_5 + 1):
            if (a not in all_cyc_5x1) and (cur & all_cyc_5x1):
                non_cyc_coll_5 += 1
            nk = len(cur)
            if nk != rec_Nk_5(a, k):
                rec_ok_5 = False
            # Pure integer cert check on ALL a >= 1 (5 nmid a), INCLUDING cycle roots!
            assert (p3_lb ** k) * v3_vec[idx3] <= (q3_lb ** k) * v3_max * nk
            assert (q3_ub ** k) * nk <= (p3_ub ** k) * w3_vec[idx3]
            if k == K_5:
                max_n24_5 = max(max_n24_5, nk)
                if a in (1, 6, 7, 11, 13, 17, 19):
                    sample_5.append((a, nk, (nk / rec_Nk_5(a, 12)) ** (1.0 / 12.0)))
            if k < K_5:
                nxt = set()
                for x in cur:
                    nxt.add(2 * x)
                    if x % 5 == 3:
                        y = (2 * x - 1) // 5
                        if y >= 1:
                            nxt.add(y)
                cur = nxt
    print(f"\n  Exact Brute-Force 5x + 1 Verification (ALL {len(roots_5)} roots a in {{1..40}}, 5 nmid a, k = 0..{K_5}):")
    print(f"    - Exact recurrence holds on ALL {len(roots_5)} roots (including {len(cyc_roots_5)} cycle roots {cyc_roots_5}): {rec_ok_5}!")
    print(f"    - Non-cycle roots ({len(non_cyc_roots_5)} roots): collisions with known cycles = {non_cyc_coll_5} (forward-invariance guarantees 0 for all k!)")
    print(f"    - 100% pure-N m=3 cert bounds ({p3_lb}/{q3_lb} LB, {p3_ub}/{q3_ub} C=1 UB) PASSED on EVERY (a, k) pair! (max N_24 = {max_n24_5})")
    print("    - Sample growth rates (N_24/N_12)^{1/12}: " + ", ".join(f"a={a}: N_24={n} ({r:.5f})" for a, n, r in sample_5))

    # -------------------------------------------------------------------------
    # [AM2-2] Compressed 3x - 1 Exact Reflection Bijection Check!
    # -------------------------------------------------------------------------
    print("\n[AM2-2] COMPRESSED 3x - 1 EXACT REFLECTION BIJECTION (a |-> 3^m - a) & PURE-N VERIFICATION:")
    json_path = "experiments/applegate_lagarias_certs.json"
    with open(json_path, "r") as f:
        bundle = json.load(f)

    # Verify exact reflection bijection on m = 5 (162 states) and m = 6 (486 states)!
    for m, lb_key, ub_key in [
        (5, "compressed_m5_lb_53_40", "compressed_m5_ub_337_250_c1"),
        (6, "compressed_m6_lb_166_125", "compressed_m6_ub_1343_1000_c1"),
    ]:
        gm_neg = build_3xm1_graph(m)
        c_lb = bundle["certificates"][lb_key]
        c_ub = bundle["certificates"][ub_key]
        # Reflection a |-> 3^m - a is EXACT index reversal vec[::-1] on sorted coprime residues!
        res_m = gm_neg["residues"]
        M = 3 ** m
        for i, a in enumerate(res_m):
            assert res_m[len(res_m) - 1 - i] == M - a
        v_neg = list(reversed(c_lb["vec"]))
        w_neg = list(reversed(c_ub["vec"]))
        ok_lb, ms_lb, _ = verify_cert_pure_int_general(gm_neg, v_neg, c_lb["P"], c_lb["Q"], is_max=False, require_c1_dead_end=False)
        ok_ub, ms_ub, mds_ub = verify_cert_pure_int_general(gm_neg, w_neg, c_ub["P"], c_ub["Q"], is_max=True, require_c1_dead_end=True)
        assert ok_lb and ms_lb == c_lb["min_slack"]
        assert ok_ub and ms_ub == c_ub["min_slack"] and mds_ub == c_ub["min_dead_end_slack"]
        print(
            f"  m={m} ({gm_neg['num_states']:3d} states): reflected {lb_key}[::-1] PASS (slack={ms_lb} == {c_lb['min_slack']}) | "
            f"reflected {ub_key}[::-1] PASS (slack={ms_ub}, dead_slack=+{mds_ub}, C=1!)"
        )

    # Brute-force 3x - 1 N_k^{3x-1}(a) check on a in {1..30} (3 nmid a), k = 0..18!
    cycles_3xm1 = [
        {1},
        {5, 7, 10},
        {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34},
    ]
    all_cyc_3xm1 = set().union(*cycles_3xm1)
    for cyc in cycles_3xm1:
        for x in cyc:
            tx = (x // 2) if (x % 2 == 0) else ((3 * x - 1) // 2)
            assert tx in cyc

    g5_neg = build_3xm1_graph(5)
    v5_neg = list(reversed(bundle["certificates"]["compressed_m5_lb_53_40"]["vec"]))
    w5_neg = list(reversed(bundle["certificates"]["compressed_m5_ub_337_250_c1"]["vec"]))
    v5_max = max(v5_neg)

    memo_neg = {}
    def rec_Nk_neg(x, k):
        if k == 0 or x % 3 == 0:
            return 1
        key = (x, k)
        if key not in memo_neg:
            tot = rec_Nk_neg(2 * x, k - 1)
            if x % 3 == 1:
                tot += rec_Nk_neg((2 * x + 1) // 3, k - 1)
            memo_neg[key] = tot
        return memo_neg[key]

    K_neg = 18
    roots_neg = [a for a in range(1, 31) if a % 3 != 0]
    non_cyc_roots_neg = [a for a in roots_neg if a not in all_cyc_3xm1]
    cyc_roots_neg = [a for a in roots_neg if a in all_cyc_3xm1]
    rec_ok_neg = True
    non_cyc_coll_neg = 0
    max_n18_neg = 0
    for a in roots_neg:
        cur = {a}
        idx5 = g5_neg["idx_of"][a % 243]
        for k in range(K_neg + 1):
            if (a not in all_cyc_3xm1) and (cur & all_cyc_3xm1):
                non_cyc_coll_neg += 1
            nk = len(cur)
            if nk != rec_Nk_neg(a, k):
                rec_ok_neg = False
            assert (53 ** k) * v5_neg[idx5] <= (40 ** k) * v5_max * nk
            assert (250 ** k) * nk <= (337 ** k) * w5_neg[idx5]
            if k == K_neg:
                max_n18_neg = max(max_n18_neg, nk)
            if k < K_neg:
                nxt = set()
                for x in cur:
                    nxt.add(2 * x)
                    if x % 3 == 1:
                        y = (2 * x + 1) // 3
                        if y >= 1:
                            nxt.add(y)
                cur = nxt
    print(f"  Exact Brute-Force 3x - 1 Verification (ALL {len(roots_neg)} roots a in {{1..30}}, 3 nmid a, k = 0..{K_neg}):")
    print(f"    - Exact recurrence holds on ALL {len(roots_neg)} roots (including {len(cyc_roots_neg)} cycle roots {cyc_roots_neg}): {rec_ok_neg}!")
    print(f"    - Non-cycle roots ({len(non_cyc_roots_neg)} roots: {non_cyc_roots_neg}): collisions with ALL 3 known cycles = {non_cyc_coll_neg}!")
    print(f"    - 100% pure-N reflected m=5 cert bounds (53/40 LB, 337/250 C=1 UB) PASSED on EVERY (a, k) pair! (max N_18 = {max_n18_neg})")

    # Update experiments/applegate_lagarias_certs.json cleanly with 5x + 1 certs & reflection metadata, then reload-verify!
    bundle["indexing_conventions"]["5x1_m3"] = "residues = [a for a in range(125) if a % 5 != 0] (length 100, 0-indexed)"
    bundle["indexing_conventions"]["5x1_m4"] = "residues = [a for a in range(625) if a % 5 != 0] (length 500, 0-indexed)"
    bundle["indexing_conventions"]["3xm1_reflection"] = (
        "Exact bijection a |-> 3^m - a reverses the coprime residue list: v_{3x-1}[i] = v_{3x+1}[N-1-i], "
        "w_{3x-1}[i] = w_{3x+1}[N-1-i] with IDENTICAL pure-N slacks and C=1 dead-end absorption at a == 4 (mod 9)!"
    )
    bundle["float_perron_benchmarks"]["5x1_m3"] = {"alpha_3": a3, "beta_3": b3, "exact_avg": 1.2}
    bundle["float_perron_benchmarks"]["5x1_m4"] = {"alpha_4": a4, "beta_4": b4, "exact_avg": 1.2}
    bundle["residues"]["5x1_m3"] = g5_dict[3]["residues"]
    bundle["residues"]["5x1_m4"] = g5_dict[4]["residues"]
    for name, c in certs_5x1.items():
        bundle["certificates"][name] = c

    with open(json_path, "w") as f:
        json.dump(bundle, f, indent=2)

    # Reload JSON and pure-int verify ALL 5x + 1 certs from disk!
    with open(json_path, "r") as f:
        reloaded = json.load(f)
    for name in certs_5x1:
        c = reloaded["certificates"][name]
        m_val = 3 if "m3" in name else 4
        ok, _, _ = verify_cert_pure_int_general(g5_dict[m_val], c["vec"], c["P"], c["Q"], c["is_max"], c["require_c1_dead_end"])
        assert ok, f"Reload pure-int verification FAILED for {name}!"
    print(f"\n  [JSON Update + Reload Pure-Int Audit] Updated {json_path} (now {len(reloaded['certificates'])} total verified certs) — 100% RELOAD PASS!")
    print(f"\n  [Part 2 elapsed: {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    t_start = time.time()
    print("Report AM Probe: Odometer-vs-Shift Dissection of K_2^{(2)} & 5x+1 / 3x-1 Pure-N Certs (#515)")
    print("=" * 118)
    part1_odometer_vs_shift()
    part2_5x1_and_3xm1()
    print("\n" + "=" * 118)
    print(f"ALL PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 118)
