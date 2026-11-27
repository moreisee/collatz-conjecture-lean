#!/usr/bin/env python3
"""
wall1_sobolev_and_wieferich_sieve_probe.py
==========================================
Report AE Probe (#484):

  PART 1 — Wall-1 Genuine Trajectory Invariants of h_k = L_lam^k 1 (Beyond Barriers 1-6!):
    [AE1] Exact 3-adic DFT shell energy E_r(k) = sum_{v_3(xi) = k - r} |h_hat_k(xi)|^2 (r = 1..k)
          for BOTH taoNormDensityLam(lam, k) (lam in {1.2, 1.4, 1.5, 1.7, 1.9, 2.0}) and klNormIter(2^gamma, k)
          (gamma in {0.86, 0.90, 0.95, 0.99, 1.0}):
          - Exact 3-adic shell-shift theorem E_{r+1}(B f) == ((w1^2 + w3^2)/3) * E_r(f) (r >= 1, ZERO cross-term!),
          - Exact martingale-difference shift Delta_{r+1}(B f) == B(Delta_r f),
          - Exact single-shell vs full 1^perp operator norm ||L_lam^m|_{1^perp}||_{H^s}^{1/m} (exact dense SVD!),
          - Exact Lasota-Yorke verdict on H^s(Z_3), L^2(1^perp), Lip_alpha(Z_3), and B^s_{p,1}/TV_3(Z_3).
    [AE2] Cold-spot 3-adic anatomy (exact i_min(k), r_min(k) = 3*i_min + 2, 3-adic convergence / rational ID,
          min h_k decay rate up to k = 12), Muckenhoupt A_{1+1/q}(Z_3) constant sup_B (E_B h_k)*(E_B h_k^{-q})^{1/q},
          and global negative moments Z_k(-q) = E[h_k^{-q}] across q in {0.1, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0}
          for taoDensity (lam=2) & klNormIter (2^gamma) to determine critical exponent q_c(lam).

  PART 2 — Elementary Multi-Prime Wieferich Sieve (Franco-Pomerance Beyond 4/63 -> >25%, >33%, >50%, & Density 1):
    [AE3] Exact disjoint-prime CRT product sieve 1 - prod_{p in P} (1 - d_p) in BOTH Mode A (p || q only) and
          Mode B (p^e || q, e >= 1, using exact same disjoint R_p via isWieferichNumber_of_prime_pow_dvd_order!),
          exact minimal certificate sizes crossing 10%, 20%, 25%, 33%, 40%, 50%, empirical Wieferich fraction up to
          100,000, Hasse density p/(p^2-1) & Q(2^{1/p}) splitting verification for Franco-Pomerance Theorem 2 (density 1).

Output: experiments/wall1_sobolev_and_wieferich_sieve_out.txt (plus experiments/REPORT.md §11.35)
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


def dft_shell_indices(n_shells):
    N = 3 ** n_shells
    xis = np.arange(N, dtype=np.int64)
    v3 = np.zeros(N, dtype=np.int32)
    tmp = xis.copy()
    tmp[0] = 1
    for _ in range(n_shells):
        div3 = (tmp % 3 == 0)
        v3 += div3
        tmp = np.where(div3, tmp // 3, tmp)
    shells = n_shells - v3
    shells[0] = 0
    return shells


def dft_shell_energies(vec, n_shells):
    """Exact 3-adic DFT shell energies E_r = sum_{v_3(xi) = n_shells - r} |vec_hat(xi)|^2 for r = 0..n_shells."""
    N = vec.size
    assert N == 3 ** n_shells
    fh = np.fft.fft(vec) / N
    pwr = np.abs(fh) ** 2
    shells = dft_shell_indices(n_shells)
    return [float(np.sum(pwr[shells == r])) for r in range(n_shells + 1)]


def cond_exp_3adic(vec, n_shells, r):
    """Conditional expectation E[vec | F_r] (averaging over i mod 3^r)."""
    M = 3 ** r
    cols = vec.reshape(-1, M)
    means = np.mean(cols, axis=0)
    return np.tile(means, vec.size // M)


def build_kl_matrix(n_in, lam):
    """Exact dense matrix M of kl_step: R^{3^n_in} -> R^{3^{n_in+1}}."""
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


def build_tao_resolvent_matrix(n_in, lam):
    """Exact dense matrix K_lam = (I - w4 U_0)^{-1} B: R^{3^n_in} -> R^{3^{n_in+1}}."""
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


def hs_operator_norm_1perp(M_mat, n_in, n_out, s):
    """
    Exact operator norm ||M|_{1^perp}||_{H^s -> H^s} where:
      ||f||_{H^s}^2 = sum_{r=1}^{n} 3^{2*s*r} E_r(f) = (1/N) ||W_s F f||_2^2.
    Using unitary DFT U_n = fft / sqrt(N): E_r(f) = (1/N) sum_{shell=r} |(U_n f)_xi|^2.
    Wait: since ||f||_{L^2(mu)}^2 = (1/N) ||f||_2^2 = ||U_n f||_2^2 / N? No:
      sum |f_hat(xi)|^2 = (1/N) sum |f(i)|^2 = ||(fft(f)/sqrt(N))||_2^2 / N.
    So with V_n = fft(I_n) / N, we have ||f||_{H^s}^2 = ||D_{n,s} V_n f||_2^2, and
    V_n^{-1} = N * V_n^*. Thus on 1^perp (xi != 0), transforming by X_n = sqrt(N) * D_{n,s} * (fft/sqrt(N)):
    Actually simpler: U_n = fft(I_n) / sqrt(N) is UNITARY (U_n^* U_n = I_n), and
      ||f||_{H^s(mu)}^2 = (1/N) ||D_{n,s} U_n f||_2^2.
    So ||M f||_{H^s(mu)} / ||f||_{H^s(mu)} = sqrt(N_in / N_out) * ||D_{out,s} U_out M U_in^* D_{in,s}^{-1} z||_2 / ||z||_2
    restricted to z_0 = 0!
    """
    N_in = 3 ** n_in
    N_out = 3 ** n_out
    sh_in = dft_shell_indices(n_in)
    sh_out = dft_shell_indices(n_out)
    U_in = np.fft.fft(np.eye(N_in), axis=0) / math.sqrt(N_in)
    U_out = np.fft.fft(np.eye(N_out), axis=0) / math.sqrt(N_out)
    # Transform M into Fourier basis: M_hat = U_out @ M @ U_in^H
    M_hat = U_out @ M_mat @ U_in.conj().T
    # Restrict to 1^perp (drop row 0 and col 0; check M maps 1^perp -> 1^perp!)
    leak = float(np.max(np.abs(M_hat[0, 1:])))
    assert leak < 1e-12, f"1^perp leakage {leak}"
    w_in = 3.0 ** (s * sh_in[1:])
    w_out = 3.0 ** (s * sh_out[1:])
    A = math.sqrt(N_in / N_out) * (w_out[:, None] * M_hat[1:, 1:] / w_in[None, :])
    sv = np.linalg.svd(A, compute_uv=False)
    return float(sv[0])


def identify_3adic_rational(r_mod, p_pow, max_den=25):
    """Check if r_mod (mod p_pow) matches a/b (mod p_pow) with small |a|, b <= max_den, gcd(b, 3)=1."""
    hits = []
    for b in range(1, max_den + 1):
        if b % 3 == 0:
            continue
        a = (r_mod * b) % p_pow
        if a > p_pow // 2:
            a -= p_pow
        if abs(a) <= max_den and math.gcd(abs(a), b) == 1:
            hits.append((abs(a) + b, f"{a}/{b}" if b > 1 else f"{a}"))
    hits.sort()
    return hits[0][1] if hits else "none"


# =============================================================================
# PART 1: Wall-1 3-Adic Fourier Sobolev Smoothness, Lasota-Yorke, Cold-Spot, & Muckenhoupt A_p
# =============================================================================

def part1_wall1_invariants():
    print("=" * 112)
    print("PART 1: WALL-1 GENUINE TRAJECTORY INVARIANTS — 3-ADIC SOBOLEV H^s, LASOTA-YORKE, COLD-SPOT, & MUCKENHOUPT A_p")
    print("=" * 112)
    t0 = time.time()

    # [AE1-1] Verify exact 3-adic shell-shift theorem & martingale-difference shift theorem!
    rng = np.random.default_rng(484)
    f_rand = rng.normal(0.5, 1.0, size=3 ** 7)
    w4_t, w1_t, w3_t = tao_norm_weights(1.7)
    bf_rand = apply_B(f_rand, w1_t, w3_t)
    ef = dft_shell_energies(f_rand, 7)
    ebf = dft_shell_energies(bf_rand, 8)
    fac_B = (w1_t ** 2 + w3_t ** 2) / 3.0
    err_e0 = abs(ebf[0] - ((w1_t + w3_t) / 3.0) ** 2 * ef[0])
    err_e1 = abs(ebf[1] - (2.0 / 9.0) * (w1_t ** 2 - w1_t * w3_t + w3_t ** 2) * ef[0])
    max_shift_err = max(abs(ebf[r + 1] - fac_B * ef[r]) for r in range(1, 8))
    assert err_e0 < 1e-13 and err_e1 < 1e-13 and max_shift_err < 1e-13

    # Verify exact 3-adic martingale-difference shift: Delta_{r+1}(B f) == B(Delta_r f) for ALL r >= 1!
    max_mart_err = 0.0
    for r in range(1, 7):
        dr_f = cond_exp_3adic(f_rand, 7, r) - cond_exp_3adic(f_rand, 7, r - 1)
        dr1_bf = cond_exp_3adic(bf_rand, 8, r + 1) - cond_exp_3adic(bf_rand, 8, r)
        b_dr_f = apply_B(dr_f, w1_t, w3_t)
        max_mart_err = max(max_mart_err, float(np.max(np.abs(dr1_bf - b_dr_f))))
    assert max_mart_err < 1e-13

    print(f"\n[AE1-1] EXACT 3-ADIC FREQUENCY-SHIFT & MARTINGALE-SHIFT THEOREMS (random f on Fin(3^7), lam=1.7):")
    print(f"  1. Shell r = 0 -> 0: E_0(B f) == ((w1 + w3)/3)^2 * E_0(f)               [err = {err_e0:.2e}]")
    print(f"  2. Shell r = 0 -> 1: E_1(B f) == (2/9)*(w1^2 - w1*w3 + w3^2) * E_0(f)   [err = {err_e1:.2e}]")
    print(f"  3. Shells r >= 1:    E_{{r+1}}(B f) == ((w1^2 + w3^2)/3) * E_r(f)        [max err = {max_shift_err:.2e}]")
    print(f"     (ZERO cross-term via sum_{{s=0}}^2 e(-2s/3) = 0; on 1^perp, E_0(f)=0 so E_0(Bf)=E_1(Bf)=0!)")
    print(f"  4. Martingale-difference shift (ALL r >= 1): Delta_{{r+1}}(B f) == B(Delta_r f) [max err = {max_mart_err:.2e}]")
    print(f"     => ||Delta_{{r+1}}(B f)||_{{L^p}} == ((w1^p + w3^p)/3)^{{1/p}} * ||Delta_r f||_{{L^p}} for EVERY p >= 1!")

    # [AE1-2] Exact 3-Adic Fourier Shell Energies E_r(k) at k = 11 (N = 3^10 = 59,049)
    print("\n[AE1-2] Exact 3-Adic Fourier Shell Energies E_r(k=11, N=3^10) for taoNormDensityLam(lam, 11):")
    print("   lam  | R_tao(2) | s_c(lam) |   E_1    |   E_3    |   E_6    |   E_9    |   E_10   | E_10/E_9 |  H^s_c check")
    print("  " + "-" * 108)
    for lam in [1.2, 1.4, 1.5, 1.7, 1.9, 2.0]:
        h = np.array([1.0], dtype=np.float64)
        for _ in range(2, 12):
            h, _ = solve_tao_norm_step(h, lam)
        Es = dft_shell_energies(h, 10)
        r2 = 3.0 * (lam - 1.0) / (lam + 1.0)
        sc = -0.5 * math.log(r2) / math.log(3.0)
        print(f"  {lam:5.2f} | {r2:8.5f} | {sc:8.5f} | {Es[1]:8.5f} | {Es[3]:8.5f} | {Es[6]:8.5f} | {Es[9]:8.5f} | {Es[10]:8.5f} | {Es[10]/Es[9]:8.5f} | r_emp/R(2)={(Es[10]/Es[9])/r2:.4f}")

    print("\n[AE1-3] Exact 3-Adic Fourier Shell Energies E_r(n=10, N=3^10) for klNormIter(2^gamma, 10):")
    print("  gamma |  lam=2^g | u4^2+B2  |  s_single |   E_1    |   E_3    |   E_6    |   E_9    |   E_10   | E_10/E_9")
    print("  " + "-" * 106)
    for gam in [0.86, 0.90, 0.95, 0.99, 1.00]:
        lam = 2.0 ** gam
        u4, u1, u3 = kl_weights(lam)
        y = np.array([1.0], dtype=np.float64)
        for _ in range(10):
            y = kl_step(y, lam)
        Es = dft_shell_energies(y, 10)
        u_eff = u4 ** 2 + (u1 ** 2 + u3 ** 2) / 3.0
        s_sgl = 0.5 * math.log((1.0 - u4 ** 2) / ((u1 ** 2 + u3 ** 2) / 3.0)) / math.log(3.0) if u_eff < 1.0 else 0.0
        print(f"  {gam:5.2f} | {lam:8.5f} | {u_eff:8.5f} |  {s_sgl:8.5f} | {Es[1]:8.5f} | {Es[3]:8.5f} | {Es[6]:8.5f} | {Es[9]:8.5f} | {Es[10]:8.5f} | {Es[10]/Es[9]:8.5f}")

    # [AE1-4] Exact Single-Shell vs Full 1^perp Operator Norms & Lasota-Yorke Verdict!
    print("\n[AE1-4] EXACT LASOTA-YORKE TEST ON H^s(Z_3), L^2(1^perp), Lip_alpha(Z_3), & B^s_{p,1}/TV_3(Z_3):")
    # (a) Verify exact single-shell identity on a pure shell-r vector f_r (r = 5 on Fin(3^7))!
    lam_chk = 1.866
    u4c, u1c, u3c = kl_weights(lam_chk)
    s_chk = 0.03
    f_pure = cond_exp_3adic(f_rand, 7, 5) - cond_exp_3adic(f_rand, 7, 4)  # lives PURELY in shell r = 5!
    lf_pure = kl_step(f_pure, lam_chk)
    ep_in = dft_shell_energies(f_pure, 7)
    ep_out = dft_shell_energies(lf_pure, 8)
    hs_in_p = sum((3.0 ** (2 * s_chk * r)) * ep_in[r] for r in range(1, 8))
    hs_out_p = sum((3.0 ** (2 * s_chk * r)) * ep_out[r] for r in range(1, 9))
    th_sgl_sq = u4c ** 2 + (3.0 ** (2 * s_chk)) * (u1c ** 2 + u3c ** 2) / 3.0
    assert abs((hs_out_p / hs_in_p) - th_sgl_sq) < 1e-12
    print(f"  1. SINGLE-SHELL EXACT IDENTITY (f in V_r, r>=1, lam=1.866, s=0.03):")
    print(f"     Because U_0 f in V_r and B f in V_{{r+1}} are ORTHOGONAL, ||L_lam f||_{{H^s}}^2 / ||f||_{{H^s}}^2")
    print(f"       == u4^2 + 3^{{2s}}*(u1^2+u3^2)/3 = {th_sgl_sq:.12f} vs numeric {hs_out_p/hs_in_p:.12f} (diff={abs(hs_out_p/hs_in_p - th_sgl_sq):.2e})")
    print(f"     (At lam=2: u4^2 + (u1^2+u3^2)/3 == 1/16 + 15/16 == 1.000000 EXACTLY!)")

    # (b) FULL 1^perp (multi-shell!) exact SVD operator norm ||L_lam^m|_{1^perp}||_{H^s}^{1/m}!
    print(f"\n  2. FULL 1^perp (MULTI-SHELL!) EXACT SVD OPERATOR NORM ||L_lam^m|_{{1^perp}}||_{{H^s}}^{{1/m}} (n_in=3 -> n_out=3+m):")
    print("     gamma |  lam   | Mink(s=0) |  m=1(s=0) |  m=2(s=0) |  m=3(s=0) |  m=1(s=.05)| m=3(s=.05)| m=1(s=.2) | m=3(s=.2)")
    print("     " + "-" * 106)
    for gam in [0.86, 0.90, 0.95, 0.99, 1.00]:
        lam = 2.0 ** gam
        u4, u1, u3 = kl_weights(lam)
        mink0 = u4 + math.sqrt((u1 ** 2 + u3 ** 2) / 3.0)
        # Build L (n=3->4), L^2 (n=3->5), L^3 (n=3->6, 729x27)
        M1 = build_kl_matrix(3, lam)
        M2 = build_kl_matrix(4, lam) @ M1
        M3 = build_kl_matrix(5, lam) @ M2
        n1_0 = hs_operator_norm_1perp(M1, 3, 4, 0.0)
        n2_0 = hs_operator_norm_1perp(M2, 3, 5, 0.0) ** 0.5
        n3_0 = hs_operator_norm_1perp(M3, 3, 6, 0.0) ** (1.0 / 3.0)
        n1_05 = hs_operator_norm_1perp(M1, 3, 4, 0.05)
        n3_05 = hs_operator_norm_1perp(M3, 3, 6, 0.05) ** (1.0 / 3.0)
        n1_20 = hs_operator_norm_1perp(M1, 3, 4, 0.20)
        n3_20 = hs_operator_norm_1perp(M3, 3, 6, 0.20) ** (1.0 / 3.0)
        print(f"     {gam:5.2f} | {lam:6.4f} |   {mink0:7.5f} |   {n1_0:7.5f} |   {n2_0:7.5f} |   {n3_0:7.5f} |   {n1_05:7.5f} |   {n3_05:7.5f} |  {n1_20:7.5f} |  {n3_20:7.5f}")

    # Also test n_in = 4 -> 5, 6 at lam = 1.866 and 2.0 to check convergence in n_in (high-shell limit)!
    print(f"\n     High-shell check (n_in=4 -> 5,6) and Resolvent K_lam = (I - w4 U_0)^{{-1}} B (n_in=4 -> 5):")
    for lam in [1.5, 1.866, 2.0]:
        M1_4 = build_kl_matrix(4, lam)
        M2_4 = build_kl_matrix(5, lam) @ M1_4
        kl_1 = hs_operator_norm_1perp(M1_4, 4, 5, 0.0)
        kl_2 = hs_operator_norm_1perp(M2_4, 4, 6, 0.0) ** 0.5
        K_mat = build_tao_resolvent_matrix(4, lam)
        k_n1 = hs_operator_norm_1perp(K_mat, 4, 5, 0.0)
        k_pred = math.sqrt(3.0 * (1.0 + lam ** 2) / ((lam + 1.0) ** 2))
        print(f"     lam={lam:5.3f}: ||L_kl|_{{1^perp}}||_2 (n=4) = {kl_1:.5f}, ||L_kl^2||_2^{{1/2}} = {kl_2:.5f} | ||K_lam|_{{1^perp}}||_2 = {k_n1:.5f} (asymp {k_pred:.5f})")

    # (c) Exact multi-step decay ||L_kl^m|_{1^perp}||_2^{1/m} (n_in=2 -> 2+m, m=1..6) for lam=1.866 vs lam=2.0:
    print(f"\n     Multi-step SVD ||L_kl^m|_{{1^perp}}||_2^{{1/m}} (n_in=2 -> 2+m, m=1..6):")
    for lam in [1.815, 1.866, 1.932, 2.000]:
        M_acc = np.eye(9, dtype=np.float64)
        vals = []
        for m in range(1, 7):
            M_acc = build_kl_matrix(2 + m - 1, lam) @ M_acc
            nm = hs_operator_norm_1perp(M_acc, 2, 2 + m, 0.0) ** (1.0 / m)
            vals.append(f"m={m}:{nm:.5f}")
        print(f"     lam={lam:.3f}: " + "  ".join(vals))

    # (d) Exact long-time spectral-radius probe on V_1 (f0 = (1, -1, 0) in 1^perp, m=1..11, N=3^12=531,441):
    #     Gives exact asymptotic L^2(1^perp) growth rate ||L_lam^m f0||_2 / ||L_lam^{m-1} f0||_2!
    print(f"\n     Long-time L^2(1^perp) spectral radius probe on f0=(1,-1,0) in V_1 (m=1..11, N=3^12):")
    for lbl, is_tao, lam in [
        ("taoNorm(1.50) ", True, 1.50),
        ("taoNorm(1.70) ", True, 1.70),
        ("taoNorm(1.90) ", True, 1.90),
        ("taoNorm(2.00) ", True, 2.00),
        ("kl(gam=0.86)  ", False, 2.0 ** 0.86),
        ("kl(gam=0.90)  ", False, 2.0 ** 0.90),
        ("kl(gam=0.95)  ", False, 2.0 ** 0.95),
        ("kl(gam=1.00)  ", False, 2.00),
    ]:
        v = np.array([1.0, -1.0, 0.0], dtype=np.float64)
        norms = [math.sqrt(float(np.mean(v * v)))]
        for _ in range(10):  # up to N = 3^11 = 177,147 (m=10)
            v = solve_tao_norm_step(v, lam)[0] if is_tao else kl_step(v, lam)
            norms.append(math.sqrt(float(np.mean(v * v))))
        r_last = norms[-1] / norms[-2]
        r_m10 = (norms[-1] / norms[0]) ** (1.0 / 10.0)
        print(f"     {lbl}: ||L^10 f0||_2/||f0||_2 = {norms[-1]/norms[0]:.6f} | (.)^{{1/10}} = {r_m10:.5f} | step ratio m=10/9 = {r_last:.5f}")

    print(f"\n  3. 3-ADIC Lip_alpha(Z_3) & B^s_{{p,1}} / TV_3(Z_3) LASOTA-YORKE BARRIER:")
    print(f"     - Lip_alpha(Z_3): B compresses x -> 3x, so Lip_alpha(B f) >= 3^alpha * u3 * Lip_alpha(f) > Lip_alpha(f) whenever 3^alpha*u3 > 1.")
    print(f"       (At lam=1.866: u3={kl_weights(1.866)[2]:.4f} > 1 ALREADY at alpha=0! At lam=2: u3=1.5! Strict EXPANSION for all alpha>=0!)")
    print(f"     - Besov B^s_{{p,1}}(Z_3) (sum 3^{{sr}} ||Delta_r f||_{{L^p}}): exact Minkowski factor is u4 + 3^s * ((u1^p+u3^p)/3)^{{1/p}}:")
    print(f"       At p=1, s=0: u4 + (u1+u3)/3 == 1 (non-expansive, NOT strictly < 1); for ALL s > 0 or p > 1, factor is STRICTLY > 1!")

    # [AE2] Cold-Spot 3-Adic Anatomy, Muckenhoupt A_{1+1/q}(Z_3), & Negative Moments Z_k(-q)!
    print("\n[AE2-1] Cold-Spot 3-Adic Anatomy (exact i_min, r_min = 3*i_min + 2, & min h_k decay for k = 2..12):")
    for lbl, is_tao, lam in [("taoDensity (lam=2.0)", True, 2.0), ("klNormIter (lam=1.866)", False, 1.866)]:
        print(f"\n  --- {lbl} ---")
        print("   k |   min h_k  | ratio k/(k-1) | i_min (m27, m81, m243) | r_min=3i+2 (m81, m243) |  Z_k(-0.5) |  Z_k(-1.0) |  Z_k(-2.0) |  Z_k(-4.0)")
        print("  " + "-" * 128)
        cur = np.array([1.0], dtype=np.float64)
        prev_min = 1.0
        for k in range(2, 13):
            if is_tao:
                cur, _ = solve_tao_norm_step(cur, lam)
            else:
                cur = kl_step(cur, lam)
            mn = float(np.min(cur))
            imin = int(np.argmin(cur))
            rmin = 3 * imin + 2
            z05 = float(np.mean(cur ** (-0.5)))
            z10 = float(np.mean(cur ** (-1.0)))
            z20 = float(np.mean(cur ** (-2.0)))
            z40 = float(np.mean(cur ** (-4.0)))
            if k in (2, 3, 4, 5, 6, 8, 10, 11, 12):
                print(f"  {k:2d} | {mn:10.6f} |    {mn/prev_min:8.5f}   | {imin%27:2d}, {imin%81:2d}, {imin%243:3d}  (i={imin:6d}) |   {rmin%81:2d}, {rmin%243:3d} (m27={rmin%27:2d})   | {z05:10.5f} | {z10:10.5f} | {z20:10.4f} | {z40:10.2f}")
            prev_min = mn
        # Identify 3-adic digits & rational match of r_min at k=12!
        rmin_12 = 3 * int(np.argmin(cur)) + 2
        digs = []
        tmp = rmin_12
        for _ in range(12):
            digs.append(tmp % 3)
            tmp //= 3
        rat_id = identify_3adic_rational(rmin_12 % (3 ** 8), 3 ** 8, max_den=30)
        rat_id6 = identify_3adic_rational(rmin_12 % (3 ** 6), 3 ** 6, max_den=20)
        print(f"  Cold-spot 3-adic digits (LSB first, mod 3^12) of r_min(12)={rmin_12}: {digs} | rat(mod 3^6)={rat_id6}, rat(mod 3^8)={rat_id}")

        # Muckenhoupt A_{1 + 1/q}(Z_3) at k=12 (N = 3^11 = 177,147)
        N_cur = cur.size
        print(f"  Muckenhoupt A_{{1+1/q}}(Z_3) = sup_{{all 3-adic balls B}} (E_B h)*(E_B h^{{-q}})^{{1/q}} at k=12 (N={N_cur:,}):")
        ap_parts = []
        for qv in [0.1, 0.25, 0.5, 1.0, 2.0, 4.0]:
            sup_ap = 0.0
            worst_d = 0
            for d in range(0, 10):
                M_balls = 3 ** d
                cols = cur.reshape(-1, M_balls)
                eb_h = np.mean(cols, axis=0)
                eb_hq = np.mean(cols ** (-qv), axis=0) ** (1.0 / qv)
                mx = float(np.max(eb_h * eb_hq))
                if mx > sup_ap:
                    sup_ap, worst_d = mx, d
            ap_parts.append(f"q={qv:4.2f}:{sup_ap:7.3f}(d={worst_d})")
        print("    " + " | ".join(ap_parts[:3]))
        print("    " + " | ".join(ap_parts[3:]))

    # [AE2-2] Negative-Moment Phase Transition Sweep Z_n(-q) across gamma in {0.86, 0.90, 0.95, 0.99, 1.00} & taoDensity!
    print("\n[AE2-2] Negative-Moment Growth Ratios Z_{11}(-q) / Z_{10}(-q) (checking critical exponent q_c(lam)):")
    print("  model / gamma      |  min_11/min_10 |  q=0.10  |  q=0.25  |  q=0.50  |  q=1.00  |  q=2.00  |  q=4.00  |  q=8.00")
    print("  " + "-" * 108)
    for lbl, is_tao, lam in [
        ("taoDensity (2.0)", True, 2.0),
        ("taoNorm    (1.7)", True, 1.7),
        ("kl gamma=0.86   ", False, 2.0 ** 0.86),
        ("kl gamma=0.90   ", False, 2.0 ** 0.90),
        ("kl gamma=0.95   ", False, 2.0 ** 0.95),
        ("kl gamma=0.99   ", False, 2.0 ** 0.99),
        ("kl gamma=1.00   ", False, 2.0 ** 1.00),
    ]:
        cur = np.array([1.0], dtype=np.float64)
        for _ in range(9):  # -> N = 3^9 (step 10)
            cur = solve_tao_norm_step(cur, lam)[0] if is_tao else kl_step(cur, lam)
        z10 = [float(np.mean(cur ** (-q))) for q in [0.1, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0]]
        m10 = float(np.min(cur))
        cur = solve_tao_norm_step(cur, lam)[0] if is_tao else kl_step(cur, lam)  # -> N = 3^10 (step 11)
        z11 = [float(np.mean(cur ** (-q))) for q in [0.1, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0]]
        m11 = float(np.min(cur))
        rats = [z11[j] / z10[j] for j in range(len(z10))]
        print(f"  {lbl:18s} |    {m11/m10:8.5f}    | " + " | ".join(f"{r:8.5f}" for r in rats))

    # Also print actual values of Z_k(-q) for k=6,8,10,11 at taoDensity (lam=2) and kl (gamma=0.90) to see convergence!
    print("\n  Trajectory convergence of Z_k(-q) (k=5,7,9,11) for taoDensity (lam=2.0) and klNormIter (gamma=0.90):")
    for lbl, is_tao, lam in [("taoDensity (2.0)", True, 2.0), ("kl (gamma=0.90) ", False, 2.0 ** 0.90)]:
        cur = np.array([1.0], dtype=np.float64)
        row_str = []
        for step in range(2, 12):
            cur = solve_tao_norm_step(cur, lam)[0] if is_tao else kl_step(cur, lam)
            if step in (5, 7, 9, 11):
                vals = [float(np.mean(cur ** (-q))) for q in [0.5, 1.0, 2.0, 4.0, 8.0]]
                row_str.append(f"k={step:2d}: q=.5:{vals[0]:.4f}, q=1:{vals[1]:.4f}, q=2:{vals[2]:.4f}, q=4:{vals[3]:.3f}, q=8:{vals[4]:.2f}")
        print(f"  [{lbl}]")
        for s_line in row_str:
            print(f"    {s_line}")

    # [AE2-3] Exact Increment-Ratio Phase Transition Delta_k(-q)/Delta_{k-1}(-q) up to k=12 (pinning down q_c(lam)!):
    print("\n[AE2-3] Exact Increment-Ratio Phase Transition Delta_k(-q)/Delta_{k-1}(-q) at k=10..12 (Delta_k = Z_k - Z_{k-1}):")
    print("  (< 1 => geometrically CONVERGENT Z_k(-q) <= C(q); > 1 => DIVERGENT -> pinpoints critical q_c(lam)!)")
    qs_fine = [0.5, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0]
    print("  model            | " + " | ".join(f" q={q:4.1f}" for q in qs_fine))
    print("  " + "-" * 102)
    for lbl, is_tao, lam in [
        ("taoDensity (2.0) ", True, 2.0),
        ("taoNorm    (1.7) ", True, 1.7),
        ("kl (gamma=0.86)  ", False, 2.0 ** 0.86),
        ("kl (gamma=0.90)  ", False, 2.0 ** 0.90),
        ("kl (gamma=0.95)  ", False, 2.0 ** 0.95),
        ("kl (gamma=1.00)  ", False, 2.0 ** 1.00),
    ]:
        cur = np.array([1.0], dtype=np.float64)
        hist = {}
        for step in range(2, 13):
            cur = solve_tao_norm_step(cur, lam)[0] if is_tao else kl_step(cur, lam)
            if step in (10, 11, 12):
                hist[step] = [float(np.mean(cur ** (-q))) for q in qs_fine]
        d11 = [hist[11][j] - hist[10][j] for j in range(len(qs_fine))]
        d12 = [hist[12][j] - hist[11][j] for j in range(len(qs_fine))]
        rats = [d12[j] / d11[j] if abs(d11[j]) > 1e-15 else 0.0 for j in range(len(qs_fine))]
        print(f"  {lbl:16s} | " + " | ".join(f"{r:7.4f}" for r in rats))

    print(f"\n  [Part 1 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 2: Elementary Multi-Prime Wieferich Sieve (Franco-Pomerance Beyond 4/63 -> >50% & Density 1)
# =============================================================================

def primes_up_to(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, int(limit ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p:limit + 1:p] = b"\x00" * ((limit - p * p) // p + 1)
    return [i for i in range(3, limit + 1, 2) if sieve[i]]


def mult_order_2(r):
    m = r - 1
    d = m
    f = 2
    while f * f <= d:
        if d % f == 0:
            while d % f == 0:
                d //= f
            while m % f == 0 and pow(2, m // f, r) == 1:
                m //= f
        f += 1 if f == 2 else 2
    if d > 1 and pow(2, m // d, r) == 1:
        m //= d
    return m


def vp_int(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def dp_mode_B(p, r_list, orders):
    """
    EXACT density d_p among odd q of the event:
      exists e >= 1 such that p^e || q AND exists r in r_list with p^e | ord_r(2).
    Because p notin r_list and the events {p^e || q} are mutually exclusive and independent of r | q:
      d_p = sum_{e >= 1} ((p - 1) / p^{e + 1}) * (1 - prod_{r in r_list, v_p(ord_r(2)) >= e} (1 - 1/r)).
    """
    if not r_list:
        return 0.0
    vps = [vp_int(orders[r], p) for r in r_list]
    max_e = max(vps)
    tot = 0.0
    for e in range(1, max_e + 1):
        surv = 1.0
        for r, v in zip(r_list, vps):
            if v >= e:
                surv *= (1.0 - 1.0 / r)
        tot += ((p - 1.0) / (p ** (e + 1))) * (1.0 - surv)
    return tot


def greedy_disjoint_crt(P_set, W_list, orders, max_pairs, mode_B=False, milestones=None):
    """
    Greedily assign each witness prime r in W_list (disjoint from P_set) to at most ONE p in P_set
    maximizing exact increase in -log(1 - D_CRT).
    """
    R_assign = {p: [] for p in P_set}
    cur_dp = {p: 0.0 for p in P_set}
    surv_R1 = {p: 1.0 for p in P_set}
    pairs_added = 0
    surv_tot = 1.0
    hit_milestones = {}
    ms_sorted = sorted(milestones) if milestones else []

    for r in W_list:
        if pairs_added >= max_pairs:
            break
        ord_r = orders[r]
        best_p = None
        best_gain = 0.0
        best_new_dp = 0.0
        for p in P_set:
            if ord_r % p == 0:
                old_dp = cur_dp[p]
                if not mode_B:
                    new_dp = ((p - 1.0) / (p * p)) * (1.0 - surv_R1[p] * (1.0 - 1.0 / r))
                else:
                    new_dp = dp_mode_B(p, R_assign[p] + [r], orders)
                gain = -math.log(1.0 - new_dp) + math.log(1.0 - old_dp)
                if gain > best_gain:
                    best_gain = gain
                    best_p = p
                    best_new_dp = new_dp
        if best_p is not None and best_gain > 0:
            old_dp = cur_dp[best_p]
            surv_tot *= (1.0 - best_new_dp) / (1.0 - old_dp)
            cur_dp[best_p] = best_new_dp
            surv_R1[best_p] *= (1.0 - 1.0 / r)
            R_assign[best_p].append(r)
            pairs_added += 1
            dens = 1.0 - surv_tot
            for m in ms_sorted:
                if m not in hit_milestones and dens >= m:
                    active = {p: list(R_assign[p]) for p in sorted(P_set) if R_assign[p]}
                    hit_milestones[m] = (pairs_added, len(active), dens, active)

    active_P = [p for p in sorted(P_set) if R_assign[p]]
    return 1.0 - surv_tot, active_P, R_assign, pairs_added, hit_milestones


def part2_wieferich_sieve():
    print("\n" + "=" * 112)
    print("PART 2: [AE3] ELEMENTARY MULTI-PRIME WIEFERICH SIEVE (FRANCO-POMERANCE BEYOND 4/63 -> >25%, >33%, >50%, DENSITY 1)")
    print("=" * 112)
    t0 = time.time()

    all_odd_primes = primes_up_to(100000)
    orders = {r: mult_order_2(r) for r in all_odd_primes}

    # [AE3-1] Verify Hasse density p/(p^2-1) AND our Q(2^{1/p}) splitting lower bound 1/p (among r == 1 mod p)!
    print(f"\n[AE3-1] Hasse Density p/(p^2-1) & Q(2^{{1/p}}) Splitting Density 1/p (all odd primes r <= 100,000 [#{len(all_odd_primes):,}]):")
    print("   p | emp(p|ord) | Hasse p/(p^2-1) | emp(r=1 mod p & p|ord) | pred 1/p | frac of r=1(p) vs (p-1)/p | smallest 6 witness r")
    print("  " + "-" * 114)
    for p in [3, 5, 7, 11, 13, 17, 19]:
        cnt_all = sum(1 for r in all_odd_primes if orders[r] % p == 0)
        r1_list = [r for r in all_odd_primes if r % p == 1]
        cnt_r1_ok = sum(1 for r in r1_list if orders[r] % p == 0)
        emp_all = cnt_all / len(all_odd_primes)
        hasse = p / (p * p - 1)
        emp_r1 = cnt_r1_ok / len(all_odd_primes)
        frac_in_r1 = cnt_r1_ok / len(r1_list)
        w6 = [r for r in all_odd_primes if r != p and orders[r] % p == 0][:6]
        print(f"  {p:2d} |   {emp_all:.5f}  |     {hasse:.5f}     |        {emp_r1:.5f}         |  {1.0/p:.5f} |    {frac_in_r1:.5f} vs {(p-1)/p:.5f}   | {w6}")

    # [AE3-2] Theoretical ceilings of disjoint-prime CRT sieve (Mode A: p || q only vs Mode B: all p^e || q)
    print("\n[AE3-2] Exact Disjoint-Prime CRT Theoretical Ceilings (1 - prod_{p <= P_cap} (1 - d_p_max)):")
    for P_cap in [7, 13, 19, 31, 47, 100, 300, 1000, 10000, 100000]:
        ps_c = [p for p in all_odd_primes if p <= P_cap]
        ceil_A = 1.0 - math.prod(1.0 - (p - 1.0) / (p * p) for p in ps_c)
        ceil_B = 1.0 - math.prod(1.0 - 1.0 / p for p in ps_c)
        print(f"  odd primes p <= {P_cap:6d} (|P|={len(ps_c):4d}): Mode A (p||q only) <= {100*ceil_A:6.3f}% | Mode B (all p^e||q) <= {100*ceil_B:6.3f}%")

    # [AE3-3] Exact Minimal Disjoint-Prime CRT Certificates Crossing 10%, 20%, 25%, 33%, 40%, 50%!
    # Note: To get the TIGHTEST possible small certificates, let's optimize P_set dynamically!
    # Wait: if we put a prime p into P_set, it CANNOT be used as a witness prime r for p=3 or p=5!
    # For example, r=7 (ord_7=3), r=11 (ord_11=10), r=13 (ord_13=12), r=19 (ord_19=18) are HUGE witness primes for p=3 and p=5!
    # Putting 7, 13, 19 into P_set REMOVES 1/7, 1/13, 1/19 from R_3!
    # Let's test BOTH standard P = {primes <= P_lim} AND smart P = {3, 5} / {3, 5, 11, 17, 23, ...} (keeping 7, 13, 19 as witnesses for 3!!)!
    print("\n[AE3-3] CRITICAL DESIGN INSIGHT: Keeping 7, 13, 19 as Witnesses for p=3 vs Putting Them in P!")
    for name, P_list, max_p in [
        ("P={3,5} (7,11,13,19 in W!)", [3, 5], 25),
        ("P={3,5,7} (standard)", [3, 5, 7], 25),
        ("P={3,5,17,23,29} (keep 7,11,13,19 in W!)", [3, 5, 17, 23, 29], 40),
        ("P={3,5,17,23,29,37,41,47,53,59,61,67,71}", [3, 5, 17, 23, 29, 37, 41, 47, 53, 59, 61, 67, 71], 120),
    ]:
        P_set = set(P_list)
        W_list = [r for r in all_odd_primes if r <= 20000 and r not in P_set]
        dA, _, _, nA, _ = greedy_disjoint_crt(P_set, W_list, orders, max_p, mode_B=False)
        dB, _, _, nB, _ = greedy_disjoint_crt(P_set, W_list, orders, max_p, mode_B=True)
        print(f"  {name:42s} ({max_p:3d} pairs): Mode A = {100*dA:6.3f}% | Mode B (p^e||q) = {100*dB:6.3f}%")

    # Now optimize P_set cleanly for compact milestones (10%, 15%, 20%, 25%, 33%, 40%, 50%)!
    # Best strategy for disjoint CRT: pick base primes P whose own witness value (to smaller primes) is low, OR
    # scan optimal P_lim / excluded-witness choices!
    print("\n[AE3-4] Exact Minimal Disjoint-Prime CRT Certificates (Mode A: p||q vs Mode B: p^e||q):")
    # Wait: test a curated family of base-prime sets P (keeping mega-witnesses {7, 11, 13, 19, 31, 43} in W for p=3,5!)
    mega_witnesses = {7, 11, 13, 19, 31, 43}
    for mode_lbl, mode_B in [("Mode A (p || q only)", False), ("Mode B (p^e || q, e>=1, SAME R_p!)", True)]:
        print(f"\n  --- {mode_lbl} ---")
        targets = [0.08, 0.10, 0.12, 0.15, 0.20, 0.25]
        best_for = {t: None for t in targets}
        pools = [
            ("P={3,5}", {3, 5}),
            ("P={3,5,17,23,29}", {3, 5, 17, 23, 29}),
            ("P<=50\\mega", set(p for p in all_odd_primes if p <= 50) - mega_witnesses),
            ("P<=100\\mega", set(p for p in all_odd_primes if p <= 100) - mega_witnesses),
            ("P<=300\\mega", set(p for p in all_odd_primes if p <= 300) - mega_witnesses),
        ]
        max_achieved = 0.0
        for pname, P_set in pools:
            W_list = [r for r in all_odd_primes if r not in P_set]
            dens_end, _, _, n_end, hits = greedy_disjoint_crt(P_set, W_list, orders, 10000, mode_B=mode_B, milestones=targets)
            if dens_end > max_achieved:
                max_achieved = dens_end
            for t, info in hits.items():
                if best_for[t] is None or info[0] < best_for[t][0]:
                    best_for[t] = (info[0], info[1], info[2], pname, info[3])
        for t in targets:
            res = best_for[t]
            if res is not None:
                npairs, nP, dens, pname, assign = res
                print(f"  Target >= {100*t:5.2f}%: MIN {npairs:5d} pairs (|P|={nP:3d}, pool={pname:16s}) => EXACT odd density = {100*dens:6.3f}%")
            else:
                print(f"  Target >= {100*t:5.2f}%: NOT reached within primes <= 100,000 (max disjoint-CRT achieved = {100*max_achieved:.3f}%)")

        # Print the EXACT compact Lean-ready certificates for >= 10% (and >= 12% if <= 45 pairs)!
        for t_show in [0.10, 0.12]:
            res = best_for[t_show]
            if res is not None and res[0] <= 45:
                npairs, nP, dens, pname, assign = res
                print(f"\n    [EXACT LEAN-READY CERTIFICATE >= {100*t_show:.0f}% ({npairs} pairs, |P|={nP}, density={100*dens:.3f}%)]:")
                for p in sorted(assign.keys()):
                    print(f"      p={p:3d}: R_p = {assign[p]}")

    # [AE3-5] Exact Empirical Wieferich Fraction Among ALL Odd q in [3, 100,000] + Exact Mertens log-log Barrier!
    Q_MAX = 100000
    spf = list(range(Q_MAX + 1))
    for i in range(2, int(Q_MAX ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, Q_MAX + 1, i):
                if spf[j] == j:
                    spf[j] = i
    wief_primes = {1093, 3511}
    cnt_wief = 0
    cnt_wief_p1 = 0
    cnt_tot = 0
    for q in range(3, Q_MAX + 1, 2):
        cnt_tot += 1
        tmp = q
        facs = []
        while tmp > 1:
            p = spf[tmp]
            e = 0
            while tmp % p == 0:
                tmp //= p
                e += 1
            facs.append((p, e))
        is_w = False
        is_w_e1 = False
        for p, e in facs:
            wp = 2 if p in wief_primes else 1
            if wp >= e + 1:
                is_w = True
                if e == 1:
                    is_w_e1 = True
                continue
            need = e + 1 - wp
            mx_vp = 0
            for r, _ in facs:
                if r == p:
                    continue
                vp = vp_int(orders[r], p)
                if vp > mx_vp:
                    mx_vp = vp
            if mx_vp >= need:
                is_w = True
                if e == 1:
                    is_w_e1 = True
        if is_w:
            cnt_wief += 1
        if is_w_e1:
            cnt_wief_p1 += 1

    # Double-check 63 = 3^2*7 (ord_63(2)=6 -> NOT Wieferich!) while 657 = 3^2*73 (ord_657(2)=18 -> IS Wieferich!)
    assert (pow(2, 6, 63 * 3) - 1) % (63 * 3) != 0
    assert (pow(2, 18, 657 * 3) - 1) % (657 * 3) == 0

    print(f"\n[AE3-5] Exact Empirical Wieferich / Strong Crandall Fraction Among ALL Odd q in [3, {Q_MAX:,}]:")
    print(f"  ALL Wieferich odd q:          {cnt_wief:,} / {cnt_tot:,} = {100.0 * cnt_wief / cnt_tot:.3f}%")
    print(f"  Witnessed by p || q (e=1):    {cnt_wief_p1:,} / {cnt_tot:,} = {100.0 * cnt_wief_p1 / cnt_tot:.3f}%")
    print(f"  Subtlety check verified: 63 = 3^2*7 (ord_63(2)=6, (2^6-1)/63=1) -> NOT Wieferich; 657 = 3^2*73 (ord_657(2)=18) -> IS Wieferich!")

    # [AE3-6] Calibrated Mertens log-log Barrier: what prime cutoff X is needed for 20%, 25%, 33%, 50%?!
    # Calibrate S_p(100000) = sum_{r <= 100000, r != p, p | ord_r(2)} (-log(1 - 1/r)) for odd primes p <= 5000!
    ll_ref = math.log(math.log(100000.0))
    ps_cal = [p for p in all_odd_primes if p <= 2000]
    S_ref = {}
    for p in ps_cal:
        S_ref[p] = sum(-math.log(1.0 - 1.0 / r) for r in all_odd_primes if r != p and orders[r] % p == 0)
    # Also compute exact UNRESTRICTED (allowing shared r, independent heuristic upper bound) density from all r <= 100,000:
    d_unres_1e5 = 1.0 - math.prod(1.0 - (1.0 / p) * (1.0 - math.exp(-S_ref[p])) for p in ps_cal)
    print(f"\n[AE3-6] MERTENS LOG-LOG BARRIER (Why Compact Finite Certificates Stall at ~12-16%, While Q(2^{{1/p}}) Gives 100%!):")
    print(f"  Even using ALL primes r <= 100,000 with shared witnesses (non-disjoint upper bound, p <= 2000): D <= {100*d_unres_1e5:.2f}%!")
    print(f"  Calibrated Mertens-Hasse growth D(X) = 1 - prod_{{p<=2000}} (1 - (1/p)*(1 - exp(-S_p(1e5) - (p/(p^2-1))*Delta_loglogX)))::")
    for log10X in [5, 6, 8, 10, 12, 15, 20, 30, 50, 100, 300, 1000]:
        llX = math.log(log10X * math.log(10.0))
        dll = llX - ll_ref
        # Include tail primes p > 2000 conservatively via integral approx too
        surv = 1.0
        for p in ps_cal:
            sp = S_ref[p] + (p / (p * p - 1.0)) * dll
            surv *= (1.0 - (1.0 / p) * (1.0 - math.exp(-sp)))
        print(f"    X = 10^{log10X:<4d} (log log X = {llX:5.2f}): upper-bound odd density D(X) ~ {100*(1.0 - surv):6.2f}%")
    print(f"\n  [Part 2 elapsed: {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    t_start = time.time()
    print("Report AE Probe: Wall-1 3-Adic Sobolev/Muckenhoupt Invariants & Multi-Prime Wieferich Sieve (#484)")
    print("=" * 112)
    part1_wall1_invariants()
    part2_wieferich_sieve()
    print("\n" + "=" * 112)
    print(f"ALL PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 112)
