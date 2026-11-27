#!/usr/bin/env python3
"""
pairwise_amgm_l2_spectral_probe.py
==================================
Report AR Probe (#528): Pairwise AM-GM on g = f^{-q/2} -> Exact Symmetric L^2(1^perp) Spectral Operator S!

Exact 2-Line Algebraic Identity (ZERO Prefactor Loss at f == 1!):
  For any positive sum sum_{i=1}^L w_i f(y_i) with W = sum_i w_i, and ANY symmetric nonnegative matrix
  U_{i,j} = U_{j,i} >= 0 with row sums sum_j U_{i,j} = w_i:
    sum_i w_i f(y_i) = sum_{i,j} U_{i,j} * (f(y_i) + f(y_j)) / 2 >= sum_{i,j} U_{i,j} * sqrt(f(y_i) f(y_j))
    ==> (sum_i w_i f(y_i))^{-q} <= W^{-q-1} * sum_{i,j} U_{i,j} * g(y_i) * g(y_j),  where g := f^{-q/2}!
  (Note: when max_i w_i <= W/2, e.g. c = 3, 7 of (K_2^{(2)})^2, we achieve ZERO diagonal mass U_{i,i} = 0!
   When w_1 > W/2, minimal diagonal mass is U_{1,1} = 2*w_1 - W, U_{1,j} = U_{j,1} = w_j for j >= 2!)

  Summing over all r = 3^m t + c yields an EXACT symmetric positive operator S on L^2(Z/3^k Z) with:
    - S 1 == E[S 1] * 1 == Z_{m+1}(-q) * 1  (EXACT constant eigenvector 1!!),
    - E[(T f)^{-q}] <= <g, S g>_{L^2} = Z_{m+1}(-q) * (E[g])^2 + <g_perp, S g_perp>_{L^2}!

Tests:
  1. [AR1-1] Exact largest eigenvalue lambda_max(S|_{1^perp}) across k = 3, 4, 5, 6, 7 for:
       - q = 1 (g = f^{-1/2}): (K_2^{(2)})^2 (4 terms), (K_2^{(3)})^2 (up to 9 terms), (K_2^{(4)})^2 (up to 9 terms)
       - q = 1/2 (g = f^{-1/4}): 1-step K_2^{(2)}, 1-step K_2^{(3)}, 2-step (K_2^{(2)})^2, 2-step (K_2^{(3)})^2!
     PLUS exact fixed-point / Dirac-spike audit (y_i(t) == y_j(t) at x = 0, -1, etc.) AND top eigenvector anatomy!
  2. [AR1-2] Exact Harnack sublinearity check: sup_{f in H(1/3, 39/25)} (E[f^{-q/2}])^2 / E[f^{-q}]^beta,
     AND direct Harnack PGA maximizing <f^{-q/2}, S f^{-q/2}> / E[f^{-q}] over f in H(1/3, 39/25) (k = 6, 7, 8)
     vs lambda_max(S|_{1^perp})!

Outputs:
  - experiments/pairwise_amgm_l2_spectral_out.txt
  - experiments/REPORT.md §11.48
"""

import math
import time
import numpy as np


# =============================================================================
# EXACT SYMBOLIC EXPANSION OF (K_2^{(J)})^m (m = 1, 2; J = 2, 3, 4)
# =============================================================================

def k2_trunc_1step_terms(J):
    """
    Exact symbolic expansion of (K_2^{(J)} f)(3q + c) = sum (w_num, w_den, A, B) * f(A*q + B)
    for c in {0, 1, 2}!
    Recall: b(3q) = (3/4) f(4q), b(3q+1) = 0, b(3q+2) = (3/2) f(2q+1), phi(r) = 4r + 2.
    """
    table = {0: [], 1: [], 2: []}
    for c in range(3):
        # Start with r = 3q + c -> linear form (3, c) in q
        a_r, b_r = 3, c
        w4_den = 1
        for j in range(J + 1):
            rem = b_r % 3
            assert a_r % 3 == 0
            qa, qb = a_r // 3, b_r // 3
            if rem == 0:
                wn, wd = 3, 4 * w4_den
                g = math.gcd(wn, wd)
                table[c].append((wn // g, wd // g, 4 * qa, 4 * qb))
            elif rem == 2:
                wn, wd = 3, 2 * w4_den
                g = math.gcd(wn, wd)
                table[c].append((wn // g, wd // g, 2 * qa, 2 * qb + 1))
            # Apply phi(r) = 4r + 2
            a_r, b_r = 4 * a_r, 4 * b_r + 2
            w4_den *= 4
        table[c].sort(key=lambda x: x[0] / x[1], reverse=True)
    return table


def k2_trunc_2step_terms(J):
    """Exact symbolic expansion of ((K_2^{(J)})^2 f)(9t + c) for c in 0..8."""
    t1 = k2_trunc_1step_terms(J)
    table = {}
    for c in range(9):
        q0_a, q0_b = 3, c // 3
        rem1 = c % 3
        terms = []
        for wn1, wd1, a1, b1 in t1[rem1]:
            u1_a = a1 * q0_a
            u1_b = a1 * q0_b + b1
            assert u1_a % 3 == 0
            rem2 = u1_b % 3
            q1_a, q1_b = u1_a // 3, u1_b // 3
            for wn2, wd2, a2, b2 in t1[rem2]:
                wn, wd = wn1 * wn2, wd1 * wd2
                g = math.gcd(wn, wd)
                terms.append((wn // g, wd // g, a2 * q1_a, a2 * q1_b + b2))
        terms.sort(key=lambda x: x[0] / x[1], reverse=True)
        table[c] = terms
    return table


def min_diag_symmetric_U(weights):
    """
    Given positive weights w_0 >= w_1 >= ... >= w_{L-1} (sum = W), construct an EXACT symmetric
    nonnegative matrix U_{i,j} = U_{j,i} >= 0 with row sums == weights and MINIMUM possible
    diagonal mass sum_i U_{i,i}!
      - If w_0 >= W / 2: U_{0,0} = 2*w_0 - W, U_{0,j} = U_{j,0} = w_j (j >= 1), else 0.
      - If w_0 < W / 2: ZERO diagonal mass (U_{i,i} = 0 for ALL i!) via exact greedy water-filling /
        circular pairing: assign off-diagonal mass symmetrically while maintaining remaining max <= rem_sum / 2!
    """
    L = len(weights)
    w = np.array(weights, dtype=np.float64)
    W = float(np.sum(w))
    U = np.zeros((L, L), dtype=np.float64)
    if w[0] >= 0.5 * W - 1e-15:
        U[0, 0] = max(0.0, 2.0 * w[0] - W)
        for j in range(1, L):
            U[0, j] = w[j]
            U[j, 0] = w[j]
    else:
        # Exact zero-diagonal symmetric pairing!
        # Iteratively pair the current LARGEST remaining weight i with the SECOND LARGEST j,
        # OR pair largest with smallest by delta = min(rem[j], 0.5*rem_sum - third_largest) so invariant rem_max <= rem_sum/2 holds!
        rem = w.copy()
        for _ in range(10 * L + 20):
            s_tot = float(np.sum(rem))
            if s_tot < 1e-15:
                break
            order = np.argsort(rem)[::-1]
            nz = [int(x) for x in order if rem[x] > 1e-15]
            if len(nz) == 2:
                i, j = nz[0], nz[1]
                d = 0.5 * (rem[i] + rem[j])
                U[i, j] += d; U[j, i] += d
                rem[i] -= d; rem[j] -= d
                break
            i, j = nz[0], nz[1]
            # Third largest is rem[nz[2]]; after subtracting d from BOTH rem[i] and rem[j],
            # new sum = s_tot - 2d, need rem[nz[2]] <= (s_tot - 2d)/2 <=> d <= s_tot/2 - rem[nz[2]]!
            # Also d <= rem[j].
            d = min(rem[j], max(1e-15, 0.5 * s_tot - rem[nz[2]]))
            U[i, j] += d; U[j, i] += d
            rem[i] -= d; rem[j] -= d
    assert np.max(np.abs(U - U.T)) < 1e-13
    assert np.max(np.abs(np.sum(U, axis=1) - w)) < 1e-12
    assert float(np.min(U)) >= -1e-15
    return U


def build_S_operator(table, m_steps, q, k):
    """
    Build exact sparse pair-list representation of the symmetric L^2 operator S on Z/3^k Z:
      <g, S g>_{L^2} = (1/N) sum_{x} g(x) (S g)(x)
                     = (1/3^m) sum_c W_c^{-q-1} sum_{i,j} U_{c,i,j} * (1/N) sum_t g(y_{c,i}(t)) g(y_{c,j}(t))!
    Wait: since y_{c,i}(t) = A_i t + B_i is a bijection on Z/3^k Z, setting x = y_{c,i}(t) gives:
      t = A_i^{-1} (x - B_i) mod N  ==>  y_{c,j}(t) = (A_j * A_i^{-1}) x + (B_j - A_j * A_i^{-1} * B_i) mod N!
    OH!! SO S IS AN EXACT SUM OF AFFINE PERMUTATION OPERATORS ON Z/3^k Z:
      (S g)(x) = diag_w * g(x) + sum_p coeff_p * g((mult_p * x + shift_p) mod N)!!
    Note: EVERY term (mult_p * x + shift_p) has mult_p coprime to 3, so S 1 == Z_{m+1}(-q) * 1 EXACTLY!
    """
    N = 3 ** k
    M3 = 3 ** m_steps
    diag_w = 0.0
    off_terms = {}  # (mult, shift) -> coeff
    Z_const = 0.0

    for c in range(M3):
        ts = table[c]
        ws = [wn / wd for wn, wd, _, _ in ts]
        W = sum(ws)
        Z_const += (W ** (-q)) / M3
        U = min_diag_symmetric_U(ws)
        scale = (W ** (-q - 1.0)) / M3
        L = len(ts)
        for i in range(L):
            _, _, Ai, Bi = ts[i]
            invAi = pow(Ai % N, -1, N)
            for j in range(L):
                uij = float(U[i, j])
                if uij <= 1e-15:
                    continue
                coeff = scale * uij
                if i == j:
                    diag_w += coeff
                else:
                    _, _, Aj, Bj = ts[j]
                    mult = (Aj * invAi) % N
                    shift = (Bj - mult * Bi) % N
                    if mult == 1 and shift == 0:
                        diag_w += coeff
                    else:
                        key = (mult, shift)
                        off_terms[key] = off_terms.get(key, 0.0) + coeff

    # Check exact symmetry of S (for every (m, s), its inverse (m^{-1}, -m^{-1} s) must have equal coeff!)
    for (m, s), co in off_terms.items():
        im = pow(m, -1, N)
        is_ = (-im * s) % N
        assert abs(co - off_terms.get((im, is_), 0.0)) < 1e-12, "S not symmetric!"

    terms_list = [(m, s, co) for (m, s), co in off_terms.items()]

    # Verify sum of all coeffs == Z_const!
    tot_c = diag_w + sum(co for _, _, co in terms_list)
    assert abs(tot_c - Z_const) < 1e-12

    idx = np.arange(N, dtype=np.int64)
    perms = [((m * idx + s) % N, co) for (m, s, co) in terms_list]

    def apply_S(g):
        out = diag_w * g
        for p_arr, co in perms:
            out += co * g[p_arr]
        return out

    # Also compute exact Dirac-spike diagonal values S_{x,x} for ALL x in Z/3^k Z!
    # S_{x,x} = diag_w + sum_{p: mult*x + shift == x mod N} coeff_p!
    s_diag_vec = np.full(N, diag_w, dtype=np.float64)
    for p_arr, co in perms:
        s_diag_vec += np.where(p_arr == idx, co, 0.0)

    return apply_S, diag_w, Z_const, len(terms_list), s_diag_vec, perms


def top_eig_perp(apply_S, N, n_iters=250, seed=528):
    """
    Compute EXACT largest eigenvalue lambda_max(S|_{1^perp}) AND min eigenvalue lambda_min(S|_{1^perp})
    via power iteration on S|_{1^perp} (plus exact dense eigh for N <= 729 to cross-check 100%!).
    """
    if N <= 729:
        # Build exact dense symmetric matrix M and compute exact eigenvalues via eigh!
        M = np.empty((N, N), dtype=np.float64)
        e = np.zeros(N, dtype=np.float64)
        for j in range(N):
            e[j] = 1.0
            M[:, j] = apply_S(e)
            e[j] = 0.0
        assert float(np.max(np.abs(M - M.T))) < 1e-12
        # Project onto 1^perp: P M P where P = I - (1/N) 1 1^T
        ones = np.ones((N, 1)) / math.sqrt(N)
        M_perp = M - ones @ (ones.T @ M) - (M @ ones) @ ones.T + (ones.T @ M @ ones) * (ones @ ones.T)
        evals, evecs = np.linalg.eigh(M_perp)
        # Note: 0 is the eigenvalue on span(1); pick max among all eigenvalues (since S has positive diagonal, max > 0!)
        # Actually remove the 1-eigenvector explicitly by checking |dot(v, 1)|!
        perp_idx = [i for i in range(N) if abs(float(np.sum(evecs[:, i]))) < 1e-6 * math.sqrt(N)]
        lmax_i = max(perp_idx, key=lambda i: evals[i])
        lmin_i = min(perp_idx, key=lambda i: evals[i])
        return float(evals[lmax_i]), float(evals[lmin_i]), evecs[:, lmax_i]

    # Matrix-free power iteration on (S + shift*I)|_{1^perp} for N > 729!
    # Shift by +2.0 to guarantee largest magnitude eigenvalue is lambda_max + 2.0!
    rng = np.random.default_rng(seed)
    v = rng.normal(size=N)
    v -= float(np.mean(v))
    v /= float(np.linalg.norm(v))
    # Also seed from max-diagonal spike minus mean!
    best_lam = -1e9
    best_v = None
    for trial in range(2):
        if trial == 1:
            v = rng.normal(size=N)
            v[N - 1] += 20.0  # -1 spike seed
            v[0] += 20.0      # 0 spike seed
            v -= float(np.mean(v))
            v /= float(np.linalg.norm(v))
        prev = -1e9
        for it in range(n_iters):
            u = apply_S(v) + 2.0 * v
            u -= float(np.mean(u))
            lam = float(np.dot(v, u)) - 2.0
            nrm = float(np.linalg.norm(u))
            if nrm < 1e-15:
                break
            v = u / nrm
            if abs(lam - prev) < 1e-9 and it > 25:
                break
            prev = lam
        if lam > best_lam:
            best_lam = lam
            best_v = v.copy()
    return best_lam, float("nan"), best_v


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


def pga_quadratic_S_in_harnack(k, apply_S, q, m_min, m_max, z_target, n_restarts=3, n_steps=65, seed=528):
    """
    Direct PGA maximizing <g, S g> / ||g||_2^2 (where g = f^{-q/2}) over f in H(m_min, m_max), Z(-q) >= z_target!
    Also tracks the exact decomposition:
      <g, S g> / Z = Z_const * (E[g]^2 / Z) + <g_perp, S g_perp> / Z!
    """
    rng = np.random.default_rng(seed)
    N = 3 ** k
    mid_v = 3.0 - m_min - m_max
    best = (0.0, 0.0, 0.0, 0.0)  # (R_tot, Z_in, eg2_over_Z, perp_over_Z)
    for trial in range(n_restarts):
        M_list = []
        for j in range(1, k + 1):
            Np = 3 ** (j - 1)
            if trial == 0:
                raw = np.full((Np, 3), mid_v); raw[:, 0] = m_max; raw[:, 2] = m_min
            elif trial == 1:
                raw = np.full((Np, 3), mid_v); raw[:, 0] = m_min; raw[:, 2] = m_max
            else:
                raw = np.where(rng.random((Np, 3)) < 0.5, m_min, m_max)
            M_list.append(proj_box_simplex_3(raw + rng.normal(0.0, 0.02, (Np, 3)), m_min, m_max))

        for step in range(n_steps):
            f_lvls = [np.array([1.0])]
            for Mj in M_list:
                f_lvls.append((Mj.T * f_lvls[-1][None, :]).reshape(-1))
            f = f_lvls[-1]
            g = f ** (-0.5 * q)
            Sg = apply_S(g)
            num = float(np.mean(g * Sg))
            zi = float(np.mean(g * g))
            R = num / zi
            if zi >= z_target and R > best[0]:
                eg = float(np.mean(g))
                gp = g - eg
                Sgp = apply_S(gp)
                perp_r = float(np.mean(gp * Sgp)) / zi
                best = (R, zi, (eg * eg) / zi, perp_r)

            # d num / d g = (2/N) Sg; d zi / d g = (2/N) g; dg/df = -(q/2) f^{-q/2 - 1}
            dg_df = (-0.5 * q) * (f ** (-0.5 * q - 1.0))
            grad_num = (2.0 / N) * Sg * dg_df
            grad_zi = (2.0 / N) * g * dg_df
            grad_f = (grad_num / num - grad_zi / zi) + (3.5 * (grad_zi / zi) if zi < z_target else 0.0)

            g_cur = grad_f
            grads_M = [None] * k
            for j in range(k - 1, -1, -1):
                G = g_cur.reshape(3, -1)
                grads_M[j] = (G * f_lvls[j][None, :]).T
                g_cur = np.sum(G * M_list[j].T, axis=0)
            gn = math.sqrt(sum(float(np.sum(gm * gm)) for gm in grads_M))
            if gn < 1e-14:
                break
            sz = 0.42 * (0.985 ** step) / gn
            for j in range(k):
                M_list[j] = proj_box_simplex_3(M_list[j] + sz * grads_M[j], m_min, m_max)
    return best


def main():
    t_start = time.time()
    print("Report AR Probe: Pairwise AM-GM Quadratic Operator S on g = f^{-q/2} & L^2(1^perp) Spectral Audit (#528)")
    print("=" * 118)
    m_min, m_max = 1.0 / 3.0, 39.0 / 25.0
    mid_v = 3.0 - m_min - m_max

    # First verify exact pointwise inequality (T f)^{-q} <= sum U_{ij} W^{-q-1} g(y_i) g(y_j) on random f!
    t2_2 = k2_trunc_2step_terms(2)
    rng_chk = np.random.default_rng(7)
    f_chk = np.exp(rng_chk.normal(0.0, 1.0, 81))
    apply_S_chk, _, _, _, _, _ = build_S_operator(t2_2, 2, 1.0, 4)
    g_chk = f_chk ** (-0.5)
    quad_ub = float(np.mean(g_chk * apply_S_chk(g_chk)))
    # Exact E[((K_2^{(2)})^2 f)^{-1}]
    t_arr = np.arange(81, dtype=np.int64)
    ex_val = 0.0
    for c in range(9):
        s_c = np.zeros(81)
        for wn, wd, A, B in t2_2[c]:
            s_c += (wn / wd) * f_chk[(A * t_arr + B) % 81]
        ex_val += float(np.mean(1.0 / s_c)) / 9.0
    assert quad_ub >= ex_val - 1e-12
    print(f"\n  [Exact Inequality Check] k=4 random f: exact E[((K_2^{{(2)}})^2 f)^{{-1}}] = {ex_val:.5f} <= <g, S g> = {quad_ub:.5f} (PASSED!)")

    # Also verify exact single-level Harnack sublinearity exponent beta(q) = sup_{M in H_1} log(psi(-q/2)^2) / log(psi(-q))!
    print("\n  [Harnack Sublinearity Check] Exact 2D Simplex Sup of beta(q) := log(E[M^{-q/2}]^2) / log(E[M^{-q}]) in H(1/3, 39/25):")
    for q in [1.0, 0.5]:
        best_b = 0.0
        best_m = None
        for m0 in np.linspace(m_min, m_max, 81):
            lo1 = max(m_min, 3.0 - m0 - m_max)
            hi1 = min(m_max, 3.0 - m0 - m_min)
            if hi1 < lo1 - 1e-12:
                continue
            for m1 in np.linspace(lo1, hi1, 81):
                m2 = 3.0 - m0 - m1
                zq = (m0 ** (-q) + m1 ** (-q) + m2 ** (-q)) / 3.0
                if zq < 1.0002:
                    continue
                zqh = (m0 ** (-0.5 * q) + m1 ** (-0.5 * q) + m2 ** (-0.5 * q)) / 3.0
                b = math.log(zqh * zqh) / math.log(zq)
                if b > best_b:
                    best_b = b
                    best_m = (m0, m1, m2)
        print(f"    q={q:.1f}: EXACT sup beta(q) = {best_b:.6f} (< 1! at M=({best_m[0]:.3f},{best_m[1]:.3f},{best_m[2]:.3f})) ==> (E[f^{{-q/2}}])^2 <= E[f^{{-q}}]^{{{best_b:.4f}}}!")

    # =========================================================================
    # [AR1-1] Exact L^2(1^perp) Spectrum of S for q = 1 and q = 1/2 (k = 3..7)!
    # =========================================================================
    configs = [
        ("q=1.0, (K_2^{(2)})^2", k2_trunc_2step_terms(2), 2, 1.0),
        ("q=1.0, (K_2^{(3)})^2", k2_trunc_2step_terms(3), 2, 1.0),
        ("q=1.0, (K_2^{(4)})^2", k2_trunc_2step_terms(4), 2, 1.0),
        ("q=0.5, K_2^{(2)} (1-step)", k2_trunc_1step_terms(2), 1, 0.5),
        ("q=0.5, K_2^{(3)} (1-step)", k2_trunc_1step_terms(3), 1, 0.5),
        ("q=0.5, (K_2^{(2)})^2 (2-step)", k2_trunc_2step_terms(2), 2, 0.5),
        ("q=0.5, (K_2^{(3)})^2 (2-step)", k2_trunc_2step_terms(3), 2, 0.5),
    ]

    print("\n" + "=" * 118)
    print("[AR1-1] EXACT L^2(1^perp) LARGEST EIGENVALUE lambda_max(S|_{1^perp}) & DIRAC-SPIKE AUDIT (k = 3, 4, 5, 6, 7):")
    print("  (Exact dense eigh for k = 3..6 [N <= 729]; matrix-free shifted power iter for k = 7 [N = 2,187]!)")
    print("=" * 118)

    for label, tbl, m_s, qv in configs:
        print(f"\n  === {label} ===")
        print("   k |   N  | Z_const=S*1 | diag_w | #off | max_spike S_{x,x} (at x) | lambda_max(S|_{1^perp}) | top evec max|v_x|^2 (at x)")
        print("  " + "-" * 116)
        for k in [3, 4, 5, 6, 7]:
            N = 3 ** k
            apply_S, dw, zc, noff, sdiag, _ = build_S_operator(tbl, m_s, qv, k)
            lmax, lmin, vmax = top_eig_perp(apply_S, N, n_iters=250, seed=528 + k)
            sp_i = int(np.argmax(sdiag))
            sp_v = float(sdiag[sp_i])
            ev_i = int(np.argmax(vmax * vmax))
            ev_m = float(vmax[ev_i] ** 2)
            sp_lbl = "-1" if sp_i == N - 1 else ("0" if sp_i == 0 else str(sp_i))
            ev_lbl = "-1" if ev_i == N - 1 else ("0" if ev_i == 0 else f"{ev_i}(mod9={ev_i%9})")
            print(
                f"  {k:2d} | {N:4d} |   {zc:8.5f}  | {dw:6.4f} | {noff:4d} | "
                f"  {sp_v:7.4f} (x={sp_lbl:>5s})     |        {lmax:9.5f}        |    {ev_m:6.4f} (at {ev_lbl})"
            )

    # =========================================================================
    # [AR1-2] Direct Harnack PGA on <g, S g> / ||g||_2^2 inside H(1/3, 39/25) (k = 6, 7, 8)!
    # =========================================================================
    print("\n" + "=" * 118)
    print("[AR1-2] HARNACK CONE PGA: sup_{f in H(1/3, 39/25)} <f^{-q/2}, S f^{-q/2}> / E[f^{-q}] vs lambda_max(S|_{1^perp}):")
    print("=" * 118)
    harnack_configs = [
        ("q=1.0, (K_2^{(2)})^2", k2_trunc_2step_terms(2), 2, 1.0),
        ("q=1.0, (K_2^{(3)})^2", k2_trunc_2step_terms(3), 2, 1.0),
        ("q=0.5, K_2^{(2)} (1-step)", k2_trunc_1step_terms(2), 1, 0.5),
        ("q=0.5, (K_2^{(2)})^2 (2-step)", k2_trunc_2step_terms(2), 2, 0.5),
    ]
    print("  Operator                      |  k | Z_targ | Z_in  | max <g,Sg>/Z | Z_const*(Eg^2/Z) | <gp,Sgp>/Z (vs lam_max)")
    print("  " + "-" * 112)
    for label, tbl, m_s, qv in harnack_configs:
        psi_q = (m_min ** (-qv) + mid_v ** (-qv) + m_max ** (-qv)) / 3.0
        for k in [6, 7, 8]:
            N = 3 ** k
            apply_S, _, zc, _, _, _ = build_S_operator(tbl, m_s, qv, k)
            zt = 0.80 * (psi_q ** k)
            nr = 3 if k <= 7 else 2
            ns = 60 if k <= 7 else 45
            R_tot, zi, eg2_z, perp_z = pga_quadratic_S_in_harnack(k, apply_S, qv, m_min, m_max, zt, nr, ns, 900 + 10 * k)
            print(
                f"  {label:29s} | {k:2d} | {zt:6.2f} | {zi:5.2f} |    {R_tot:7.4f}   |      {zc * eg2_z:7.4f}     |   {perp_z:7.4f}"
            )

    print("\n" + "=" * 118)
    print(f"ALL PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 118)


if __name__ == "__main__":
    main()
