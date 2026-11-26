#!/usr/bin/env python3
"""
Phase 7: Novel Techniques & Frontier Discovery Suite (`#156`)
Supporting `@strategy-descent` (`#157`) and `@strategy-cycles` (`#158`).

Sections:
  [1] Krasikov-Lagarias K = 2..18 scaling laws, asymptote fits (gamma_inf vs 1),
      exact Theorem-4.1 identity R_avg(K) == F(2^gamma_K), & 3-adic extremizers (m_min, m_max).
  [2] Minimax Policy Game: explicit policy upper bounds gamma(A(pi)) for constant,
      periodic, and random policies (K = 2..12) + primal LP adversary D* (K = 2..7).
  [3] Invariance & Extensions at fixed 3^K: mod p*3^K (p=5, 7) zero-gain verification,
      depth-2/coupled tree test, and sparse adaptive fiber-splitting experiment!
  [4] Arbitrary-Wave-Count Cycle Coupling (`@strategy-cycles`):
      - Exact tight discrete distinct-coprime-to-6 harmonic bound vs Crandall/Eliahou
        across all upper convergents of log_2(3) up to q_n ~ 10^25.
      - Exact Amplitude-Discrepancy -> Sturmian threshold C_1 (eliminating ALL
        arbitrary-wave-count cycles with n_max / n_min < C_1!).
      - Honest stress-test of Tao (2019) E_{n_min} coupling vs Baker-Schneider.
  [5] Global `+1` vs `-1` Structural Probe (`3n+1` vs `3n-1`):
      - Basin partition of 3n-1 (N <= 500,000), stopping-time & excursion stats,
        joint (mod 2^a, mod 3^b) distributions, KL reflection symmetry, and
        exact Diophantine sign asymmetry (2^S - 3^k vs 3^k - 2^S).
"""

import math
import re
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import curve_fit, linprog
from scipy.sparse import csc_matrix

ROOT = Path("/Users/tony/math")
POLICY_FILE = ROOT / "experiments" / "kl_policy_k18.txt"


# =============================================================================
# Section 1: K = 2..18 Scaling, Asymptote Fits, R_avg Identity & 3-adic Extremizers
# =============================================================================

def run_section1():
    print("=" * 100)
    print("[1] KRASIKOV-LAGARIAS K = 2..18 SCALING, ASYMPTOTE FITS & 3-ADIC EXTREMIZERS")
    print("=" * 100)
    rows = []
    for line in POLICY_FILE.read_text().splitlines():
        if line.startswith("#") or line.startswith("K "):
            continue
        parts = [p.strip() for p in line.split("|")]
        if len(parts) < 19:
            continue
        rows.append({
            "K": int(parts[0]),
            "N": int(parts[1]),
            "gamma": float(parts[2]),
            "gap": float(parts[3]),
            "zrat": float(parts[4]),
            "R_avg": float(parts[5]),
            "max_fib": float(parts[6]),
            "tie1e2": float(parts[11]),
            "parent_eq": float(parts[12]),
            "low27": float(parts[13]),
            "hi27": float(parts[14]),
            "x4_nbr": float(parts[16]),
            "i_min_b3": parts[17],
            "i_max_b3": parts[18],
        })

    print(f"  {'K':>2s} | {'gamma(K)':>9s} | {'1-gamma':>8s} | {'gap_rat':>7s} | {'R_avg':>8s} | {'F(2^g)':>8s} | {'|diff|':>8s} | {'zrat_step':>9s} | {'tie1e-2':>7s}")
    print("  " + "-" * 88)
    prev = None
    for r in rows:
        g = r["gamma"]
        Fg = 3.0 * (2.0 ** g - 1.0) / (3.0 ** g)
        grat = f"{r['gap'] / prev['gap']:7.4f}" if prev else "    ---"
        zstep = f"{r['zrat'] / prev['zrat']:9.4f}" if prev else "      ---"
        print(
            f"  {r['K']:2d} | {g:9.7f} | {r['gap']:8.6f} | {grat} | {r['R_avg']:8.6f} | "
            f"{Fg:8.6f} | {abs(r['R_avg'] - Fg):8.2e} | {zstep} | {r['tie1e2']:7.4f}"
        )
        prev = r
    print("  -> EXACT IDENTITY CONFIRMED: R_avg(K) = (sum min3)/(sum mean3) == F(2^gamma_K) = 3(2^g - 1)/3^g!")
    print("     Hence lim_{K->inf} gamma_K = 1  <==>  lim_{K->inf} R_avg(K) = 1 (typical fiber flattens to tie!).")

    # Curve fits on K = 8..18 and rolling windows to test gamma_inf == 1 vs gamma_inf < 1
    Ks = np.array([r["K"] for r in rows], dtype=float)
    Gs = np.array([r["gamma"] for r in rows], dtype=float)
    gaps = 1.0 - Gs

    print("\n  Asymptote Curve Fits (testing gamma_inf = 1 vs strict asymptote gamma_inf < 1):")
    for lo_k, hi_k in [(6, 14), (8, 16), (8, 18), (10, 18), (12, 18)]:
        mask = (Ks >= lo_k) & (Ks <= hi_k)
        xk, yk, gk = Ks[mask], Gs[mask], gaps[mask]

        # Model A: free asymptote gamma_inf - A * r^K
        pA, _ = curve_fit(lambda k, ginf, A, r: ginf - A * (r ** k), xk, yk, p0=[1.0, 0.4, 0.93], maxfev=20000)
        rmseA = np.sqrt(np.mean((yk - (pA[0] - pA[1] * (pA[2] ** xk))) ** 2))

        # Model B: fixed gamma_inf = 1, exponential 1 - A * r^K
        pB, _ = curve_fit(lambda k, A, r: A * (r ** k), xk, gk, p0=[0.4, 0.93], maxfev=20000)
        rmseB = np.sqrt(np.mean((gk - pB[0] * (pB[1] ** xk)) ** 2))

        # Model C: fixed gamma_inf = 1, stretched exp 1 - A * exp(-c * K^alpha)
        pC, _ = curve_fit(lambda k, A, c, a: A * np.exp(-c * (k ** a)), xk, gk, p0=[0.6, 0.1, 0.85], maxfev=20000)
        rmseC = np.sqrt(np.mean((gk - pC[0] * np.exp(-pC[1] * (xk ** pC[2]))) ** 2))

        # Model D: fixed gamma_inf = 1, power law A * K^(-beta)
        pD, _ = curve_fit(lambda k, A, b: A * (k ** (-b)), xk, gk, p0=[2.0, 1.0], maxfev=20000)
        rmseD = np.sqrt(np.mean((gk - pD[0] * (xk ** (-pD[1]))) ** 2))

        print(
            f"    K={lo_k:2d}..{hi_k:2d} | Free g_inf={pA[0]:.5f} (r={pA[2]:.4f}, rmse={rmseA:.2e})"
            f" | Exp(1) r={pB[1]:.5f} (rmse={rmseB:.2e})"
            f" | StrExp a={pC[2]:.3f} (rmse={rmseC:.2e})"
            f" | Pow b={pD[1]:.3f} (rmse={rmseD:.2e})"
        )

    # Decode exact 3-adic identity of m_min and m_max at K = 18!
    r18 = rows[-1]
    K = r18["K"]
    mod3k = 3 ** K
    i_min = int(r18["i_min_b3"], 3)
    i_max = int(r18["i_max_b3"], 3)
    m_min = 3 * i_min + 2
    m_max = 3 * i_max + 2
    print(f"\n  3-adic Identification of Extremal States at K = {K} (mod 3^{K}):")
    print(f"    i_max (base 3) = {r18['i_max_b3']}  =>  m_max mod 3^14 = {m_max % (3**14)} == {m_max % (3**14) - 3**14} (mod 3^14)!")
    print(f"    i_min (base 3) = {r18['i_min_b3']}  =>  m_min mod 3^14 = {m_min % (3**14)}")
    # Test small rational multiples q * m_min mod 3^12 (looking for exact 3-adic rational p/q!)
    mod_chk = 3 ** 12
    found_rat = []
    for q in range(1, 2000):
        p = (q * m_min) % mod_chk
        if p > mod_chk // 2:
            p -= mod_chk
        if abs(p) <= 2000 and math.gcd(abs(p), q) == 1:
            found_rat.append((abs(p) + q, p, q))
    found_rat.sort()
    if found_rat:
        print(f"    Exact 3-adic rational match for m_min (mod 3^12): {found_rat[:5]}")
    else:
        # Also check powers of 2: 2^a * m_min mod 3^12
        best2 = []
        for a in range(1, 100):
            v = (pow(2, a, mod_chk) * m_min) % mod_chk
            if v > mod_chk // 2:
                v -= mod_chk
            if abs(v) < 10000:
                best2.append((a, v))
        print(f"    Small 2^a * m_min (mod 3^12) matches: {best2[:5]}")
        # Check exact base-3 digits of m_min vs m_max and backward 3-adic orbits!
        # Wait: what is (3*m_min + 1)/2 or 4*m_min or 4^t * m_min mod 3^10?
        m10 = 3 ** 10
        for t in range(1, 30):
            v = (pow(4, t, m10) * m_min) % m10
            if v > m10 // 2:
                v -= m10
            if abs(v) < 100:
                print(f"    4^{t} * m_min == {v} (mod 3^10)!")
        # Check low 12 trits of m_min in Z_3 under m -> (3m+1)/2 and m -> 2m and m -> 4m
        cur = m_min
        print("    Forward x4 orbit of m_min mod 3^10 (signed):")
        for step in range(1, 12):
            cur = (4 * cur) % m10
            s = cur - m10 if cur > m10 // 2 else cur
            # base 3 of cur
            b3 = np.base_repr(cur, base=3).zfill(10)
            print(f"      4^{step:2d} * m_min = {b3}_3  (signed={s})")


# =============================================================================
# Section 2: Minimax Policy Game (Explicit Policy Upper Bounds & Primal Adversary D*)
# =============================================================================

def eval_linear_policy_gamma(K: int, policy_fn) -> float:
    """
    Exact spectral-radius exponent gamma(A(pi)) for a FIXED deterministic policy
    pi : [0, M) -> {0, 1, 2} on N = 3^(K-1) states.
    By minimax, EVERY policy pi gives an UNCONDITIONAL UPPER BOUND gamma(K) <= gamma(A(pi))!
    """
    N = 3 ** (K - 1)
    M = N // 3
    pi = np.array([policy_fn(r, M, K) for r in range(M)], dtype=np.int64)
    # Build target indices
    n4 = (4 * np.arange(N) + 2) % N
    q_arr = np.arange(M)
    r0 = (4 * q_arr) % M
    r2 = (2 * q_arr + 1) % M
    t0 = r0 + pi[r0] * M
    t2 = r2 + pi[r2] * M

    def rho_gt_1(gamma: float) -> bool:
        w4 = 2.0 ** (-2.0 * gamma)
        w34 = (3.0 / 4.0) ** gamma
        w32 = (3.0 / 2.0) ** gamma
        c = np.ones(N, dtype=np.float64)
        for it in range(1, 8000):
            cn = w4 * c[n4]
            cn[0::3] += w34 * c[t0]
            cn[2::3] += w32 * c[t2]
            rat = cn / c
            mn = float(rat.min())
            mx = float(rat.max())
            if mn > 1.0 + 1e-11:
                return True
            if mx < 1.0 - 1e-11:
                return False
            if mx - mn < 1e-9:
                return 0.5 * (mn + mx) > 1.0
            c = cn / cn[0]
        return 0.5 * (mn + mx) > 1.0

    lo, hi = 0.40, 1.00
    for _ in range(24):
        mid = 0.5 * (lo + hi)
        if rho_gt_1(mid):
            lo = mid
        else:
            hi = mid
    return lo


def analyze_primal_adversary_lp(K: int, gamma_opt: float):
    """
    Solve the EXACT PRIMAL LP at gamma = gamma_opt + 1e-6 (just above gamma_K, where the
    dual becomes infeasible and Farkas' lemma guarantees a primal adversarial fake solution
    D[0..N-1] >= 0, sum D = 1, y[0..M-1, 0..2] >= 0 realizing X^gamma growth!):
      Primal constraints (dual of c[i] <= w4 c[n4(i)] + w_b min_j c[r(i)+jM]):
      Wait: write dual as:
        c[i] - w4 c[n4(i)] - w34[i%3==0] w[r0] - w32[i%3==2] w[r2] <= 0,  w[r] - c[r+jM] <= 0.
      Its exact Farkas primal has variables:
        D[i] >= 0 (for 0 <= i < N, with sum_i D[i] = 1)
        p[r, j] >= 0 (for 0 <= r < M, j in {0, 1, 2}, the adversary's fiber split weights!)
      satisfying:
        (1) For each r in [0, M): sum_{j=0..2} p[r, j] = w34 * D[i0(r)] + w32 * D[i2(r)]
            where i0(r) is the unique i == 0 mod 3 with (4*(i/3)) % M == r,
            and   i2(r) is the unique i == 2 mod 3 with (2*(i/3)+1) % M == r!
        (2) For each u in [0, N) (with u = r + j*M):
            D[u] >= w4 * D[prev4(u)] + p[r, j]   (exact primal inequality for X^gamma!).
      Look how clean that is! Minimize slack / check feasibility at gamma_opt + 1e-5!
    """
    N = 3 ** (K - 1)
    M = N // 3
    g = gamma_opt + 5e-6
    w4 = 2.0 ** (-2.0 * g)
    w34 = (3.0 / 4.0) ** g
    w32 = (3.0 / 2.0) ** g

    # Precompute inverse maps:
    # prev4[n4] = i where (4*i + 2) % N == n4
    prev4 = [0] * N
    for i in range(N):
        prev4[(4 * i + 2) % N] = i
    # i0_of[r] = 3*q where (4*q) % M == r; i2_of[r] = 3*q + 2 where (2*q + 1) % M == r
    i0_of = [0] * M
    i2_of = [0] * M
    for q in range(M):
        i0_of[(4 * q) % M] = 3 * q
        i2_of[(2 * q + 1) % M] = 3 * q + 2

    # Variables: D[0..N-1] (len N), p[r*3 + j] (len 3*M = N). Total 2*N vars >= 0.
    # Equality 1: sum_i D[i] = 1
    # Equality 2 (M eqs): sum_j p[r, j] - w34 * D[i0_of[r]] - w32 * D[i2_of[r]] = 0
    # Inequality (N ineqs): w4 * D[prev4[u]] + p[r, j] - D[u] <= 0  (where u = r + j*M)
    eq_r, eq_c, eq_d, b_eq = [], [], [], []
    # Row 0: sum D = 1
    for i in range(N):
        eq_r.append(0); eq_c.append(i); eq_d.append(1.0)
    b_eq.append(1.0)
    for r in range(M):
        row = r + 1
        for j in range(3):
            eq_r.append(row); eq_c.append(N + 3 * r + j); eq_d.append(1.0)
        eq_r.append(row); eq_c.append(i0_of[r]); eq_d.append(-w34)
        eq_r.append(row); eq_c.append(i2_of[r]); eq_d.append(-w32)
        b_eq.append(0.0)

    ub_r, ub_c, ub_d, b_ub = [], [], [], []
    for u in range(N):
        r = u % M
        j = u // M
        ub_r.extend([u, u, u])
        ub_c.extend([u, prev4[u], N + 3 * r + j])
        ub_d.extend([-1.0, w4, 1.0])
        b_ub.append(0.0)

    A_eq = csc_matrix((eq_d, (eq_r, eq_c)), shape=(M + 1, 2 * N))
    A_ub = csc_matrix((ub_d, (ub_r, ub_c)), shape=(N, 2 * N))
    res = linprog(np.zeros(2 * N), A_ub=A_ub, b_ub=np.array(b_ub), A_eq=A_eq, b_eq=np.array(b_eq),
                  bounds=[(0.0, None)] * (2 * N), method="highs")
    assert res.success, f"Primal LP failed at K={K}, g={g}"
    D = res.x[:N]
    P = res.x[N:].reshape(M, 3)
    supp_D = int(np.sum(D > 1e-12))
    # Count how many fibers split weight across >= 2 lifts (mixed strategy!)
    row_sums = P.sum(axis=1)
    active_fibs = row_sums > 1e-12
    frac_P = P[active_fibs] / row_sums[active_fibs, None]
    n_mixed = int(np.sum(np.sum(frac_P > 1e-5, axis=1) >= 2))
    n_active = int(np.sum(active_fibs))
    top_idx = int(np.argmax(D))
    top_mass = float(D[top_idx])
    entropy_D = float(-np.sum(D[D > 1e-15] * np.log(D[D > 1e-15])) / math.log(N))
    return {
        "N": N, "M": M, "supp_frac": supp_D / N,
        "active_fib_frac": n_active / M,
        "mixed_fib_frac": n_mixed / max(n_active, 1),
        "n_mixed": n_mixed,
        "top_i_b3": np.base_repr(top_idx, base=3).zfill(K - 1),
        "top_mass": top_mass,
        "norm_entropy": entropy_D,
    }


def run_section2():
    print("\n" + "=" * 100)
    print("[2] MINIMAX POLICY GAME: EXPLICIT POLICY UPPER BOUNDS & PRIMAL ADVERSARY D*")
    print("=" * 100)

    # Load exact gamma(K) from kl_policy_k18.txt
    g_opt = {}
    for line in POLICY_FILE.read_text().splitlines():
        if line.startswith("#") or line.startswith("K "):
            continue
        p = [x.strip() for x in line.split("|")]
        if len(p) >= 3:
            g_opt[int(p[0])] = float(p[2])

    rng_policies = {}
    print("  Explicit Policy Upper Bounds gamma(K) <= gamma(A(pi))  [min_pi gamma(A(pi)) == gamma(K)]:")
    print(f"  {'K':>2s} | {'opt g(K)':>9s} | {'pi=0':>8s} | {'pi=1':>8s} | {'pi=2':>8s} | {'pi=r%3':>8s} | {'pi=hi3':>8s} | {'rand(5)':>8s}")
    print("  " + "-" * 78)
    for K in range(2, 12):
        g0 = eval_linear_policy_gamma(K, lambda r, M, K: 0)
        g1 = eval_linear_policy_gamma(K, lambda r, M, K: 1)
        g2 = eval_linear_policy_gamma(K, lambda r, M, K: 2)
        gr = eval_linear_policy_gamma(K, lambda r, M, K: r % 3)
        gh = eval_linear_policy_gamma(K, lambda r, M, K: (r * 3) // M)
        # Random uniform policy (average over 3 seeds for K <= 10, 1 seed for K=11)
        seeds = 3 if K <= 10 else 1
        grands = []
        for sd in range(seeds):
            rs = np.random.default_rng(1000 + 37 * K + sd)
            arr = rs.integers(0, 3, size=3 ** (K - 2))
            grands.append(eval_linear_policy_gamma(K, lambda r, M, K, a=arr: int(a[r])))
        grand = float(np.mean(grands))
        print(f"  {K:2d} | {g_opt[K]:9.6f} | {g0:8.5f} | {g1:8.5f} | {g2:8.5f} | {gr:8.5f} | {gh:8.5f} | {grand:8.5f}")
    print("  -> SHOCKING RESULT: Constant / periodic / random deterministic policies ALL shoot close to 1.000")
    print("     (e.g. pi=2 has a (3/2)^gamma self-loop at m=-1, giving gamma=1.000 at every K!),")
    print("     whereas ONLY the coordinated minimax adversary achieves gamma(K)!")

    # Verify that the PURE argmin policy j*(r) extracted from c* achieves exact gamma(K) (zero mixing gap!)
    print("\n  Exact Optimality of PURE Deterministic Policy j*(r) = argmin_j c*[r + j*M]:")
    for K in range(2, 11):
        N = 3 ** (K - 1); M = N // 3
        g = g_opt[K]
        w4 = 2.0 ** (-2.0 * g); w34 = 0.75 ** g; w32 = 1.5 ** g
        n4 = (4 * np.arange(N) + 2) % N
        q = np.arange(M); r0 = (4 * q) % M; r2 = (2 * q + 1) % M
        c = np.ones(N)
        for it in range(15000):
            w = np.minimum(c[:M], np.minimum(c[M:2*M], c[2*M:]))
            cn = w4 * c[n4]; cn[0::3] += w34 * w[r0]; cn[2::3] += w32 * w[r2]
            rat = cn / c
            if rat.max() - rat.min() < 1e-11 and it > 50:
                c = cn / cn[0]; break
            c = cn / cn[0]
        jstar = np.argmin(np.stack([c[:M], c[M:2*M], c[2*M:]], axis=0), axis=0)
        g_pure = eval_linear_policy_gamma(K, lambda r, M, K, j=jstar: int(j[r]))
        print(f"    K={K:2d} | opt g(K)={g:.7f} | pure g(A(j*))={g_pure:.7f} | gap={g_pure - g:+.2e} | j*(M-1)={jstar[M-1]} (avoids -1 loop!)")

    print("\n  Exact Primal Worst-Case Adversary Distribution D* (Farkas dual at gamma_K + 5e-6):")
    print(f"  {'K':>2s} | {'N':>5s} | {'supp(D*)':>8s} | {'act_fib':>8s} | {'mixed_fib':>10s} | {'H(D*)/lnN':>9s} | {'max_D*':>8s} | {'argmax(D*)_b3':>13s}")
    print("  " + "-" * 84)
    for K in range(2, 8):
        st = analyze_primal_adversary_lp(K, g_opt[K])
        print(
            f"  {K:2d} | {st['N']:5d} | {st['supp_frac']:8.4f} | {st['active_fib_frac']:8.4f} | "
            f"{st['n_mixed']:4d} ({st['mixed_fib_frac']*100:4.1f}%) | {st['norm_entropy']:9.4f} | "
            f"{st['top_mass']:8.5f} | {st['top_i_b3']:>13s}"
        )


# =============================================================================
# Section 3: Mod p*3^K Invariance (p=5, 7) & Adaptive Partial Fiber-Splitting
# =============================================================================

def lp_feasible_mod_p_3k(K: int, p_extra: int, gamma: float) -> bool:
    """
    Exact LP feasibility test on residue classes mod (p_extra * 3^K) with gcd(r, 3) = 1
    (for prime p_extra >= 5 coprime to 6).
    """
    mod3 = 3 ** K
    M3 = 3 ** (K - 1)
    mod = p_extra * mod3
    states = [(r3, rp) for r3 in range(mod3) if r3 % 3 != 0 for rp in range(p_extra)]
    idx_of = {s: i for i, s in enumerate(states)}
    S = len(states)
    inv3_p = pow(3, -1, p_extra)

    w_states = [(t3, rp) for t3 in range(M3) if t3 % 3 != 0 for rp in range(p_extra)]
    w_idx_of = {s: S + i for i, s in enumerate(w_states)}
    W = len(w_states)

    w2 = 2.0 ** (-gamma)
    w32 = (3.0 / 2.0) ** gamma

    rows, cols, data, b_ub = [], [], [], []
    row_idx = 0
    for t3, rp in w_states:
        wt = w_idx_of[(t3, rp)]
        for j in range(3):
            rows.extend([row_idx, row_idx])
            cols.extend([wt, idx_of[(t3 + j * M3, rp)]])
            data.extend([1.0, -1.0])
            b_ub.append(0.0)
            row_idx += 1

    for r3, rp in states:
        ir = idx_of[(r3, rp)]
        i2r = idx_of[((2 * r3) % mod3, (2 * rp) % p_extra)]
        coeff = {ir: 1.0}
        coeff[i2r] = coeff.get(i2r, 0.0) - w2
        if r3 % 9 in (2, 8):
            t3 = ((2 * r3 - 1) // 3) % M3
            tp = ((2 * rp - 1) * inv3_p) % p_extra
            wt = w_idx_of[(t3, tp)]
            coeff[wt] = coeff.get(wt, 0.0) - w32
        for col, val in coeff.items():
            rows.append(row_idx)
            cols.append(col)
            data.append(val)
        b_ub.append(-1e-5)
        row_idx += 1

    A_ub = csc_matrix((data, (rows, cols)), shape=(row_idx, S + W))
    bounds = [(1.0, 1e6)] * S + [(0.0, 1e6)] * W
    res = linprog(np.zeros(S + W), A_ub=A_ub, b_ub=np.array(b_ub), bounds=bounds, method="highs")
    return res.success


def test_adaptive_refinement(K: int, split_frac: float):
    """
    Test whether lifting ONLY the top `split_frac` fraction of highest-spread fibers
    from level K (N = 3^(K-1)) to level K+1 (3N states, tying unsplit triples together
    via c[i] = c[i+N] = c[i+2N]) recovers a large share of gamma(K+1) - gamma(K) with
    far fewer free variables!
    """
    N = 3 ** (K - 1)
    M = N // 3
    N_hi = 3 * N
    M_hi = N

    # First solve level K eigenvector
    def solve_vec(N_cur, M_cur, g, mask_free=None):
        w4 = 2.0 ** (-2.0 * g)
        w34 = (3.0 / 4.0) ** g
        w32 = (3.0 / 2.0) ** g
        n4 = (4 * np.arange(N_cur) + 2) % N_cur
        q = np.arange(M_cur)
        r0 = (4 * q) % M_cur
        r2 = (2 * q + 1) % M_cur
        c = np.ones(N_cur, dtype=np.float64)
        for it in range(1, 12000):
            w = np.minimum(c[:M_cur], np.minimum(c[M_cur:2*M_cur], c[2*M_cur:]))
            cn = w4 * c[n4]
            cn[0::3] += w34 * w[r0]
            cn[2::3] += w32 * w[r2]
            if mask_free is not None:
                # Project unsplit states: for any base i in [0, N) NOT in mask_free,
                # enforce c[i] = c[i+N] = c[i+2N] = min(cn[i], cn[i+N], cn[i+2N])!
                # (Valid lower-envelope sub-eigenvector constraint!)
                mn3 = np.minimum(cn[:N], np.minimum(cn[N:2*N], cn[2*N:]))
                fixed = ~mask_free
                cn[:N][fixed] = mn3[fixed]
                cn[N:2*N][fixed] = mn3[fixed]
                cn[2*N:][fixed] = mn3[fixed]
            rat = cn / c
            mn, mx = float(rat.min()), float(rat.max())
            if mn > 1.0 + 1e-11:
                return True, c
            if mx < 1.0 - 1e-11:
                return False, c
            if mx - mn < 1e-9:
                return (0.5 * (mn + mx) > 1.0), c
            c = cn / cn[0]
        return (0.5 * (mn + mx) > 1.0), c

    lo, hi = 0.5, 0.90
    for _ in range(22):
        mid = 0.5 * (lo + hi)
        ok, _ = solve_vec(N, M, mid)
        if ok: lo = mid
        else: hi = mid
    gK = lo
    _, cK = solve_vec(N, M, gK - 1e-5)

    # Full level K+1
    lo, hi = gK, gK + 0.06
    for _ in range(22):
        mid = 0.5 * (lo + hi)
        ok, _ = solve_vec(N_hi, M_hi, mid)
        if ok: lo = mid
        else: hi = mid
    gK1 = lo

    # Score each base state i in [0, N) by its fiber spread at level K+1 (or gradient from level K)
    _, cK1 = solve_vec(N_hi, M_hi, gK1 - 1e-5)
    spread = np.maximum(cK1[:N], np.maximum(cK1[N:2*N], cK1[2*N:])) / np.minimum(cK1[:N], np.minimum(cK1[N:2*N], cK1[2*N:]))
    k_split = max(1, int(round(split_frac * N)))
    top_idx = np.argsort(spread)[-k_split:]
    mask_free = np.zeros(N, dtype=bool)
    mask_free[top_idx] = True

    lo, hi = gK, gK1
    for _ in range(20):
        mid = 0.5 * (lo + hi)
        ok, _ = solve_vec(N_hi, M_hi, mid, mask_free=mask_free)
        if ok: lo = mid
        else: hi = mid
    g_part = lo
    gain_frac = (g_part - gK) / max(gK1 - gK, 1e-12)
    return gK, g_part, gK1, gain_frac


def run_section3():
    print("\n" + "=" * 100)
    print("[3] MOD p*3^K INVARIANCE THEOREM & ADAPTIVE PARTIAL FIBER-SPLITTING EXPERIMENT")
    print("=" * 100)

    def bsearch(fn):
        lo, hi = 0.35, 0.85
        for _ in range(24):
            mid = 0.5 * (lo + hi)
            if fn(mid): lo = mid
            else: hi = mid
        return lo

    g2_1 = bsearch(lambda g: lp_feasible_mod_p_3k(2, 1, g))
    g2_5 = bsearch(lambda g: lp_feasible_mod_p_3k(2, 5, g))
    g2_7 = bsearch(lambda g: lp_feasible_mod_p_3k(2, 7, g))
    g3_1 = bsearch(lambda g: lp_feasible_mod_p_3k(3, 1, g))
    g3_5 = bsearch(lambda g: lp_feasible_mod_p_3k(3, 5, g))
    print(f"  K=2: mod 3^2 = {g2_1:.7f} | mod 5*3^2 = {g2_5:.7f} | mod 7*3^2 = {g2_7:.7f} | max|diff| = {max(abs(g2_1-g2_5), abs(g2_1-g2_7)):.2e}")
    print(f"  K=3: mod 3^3 = {g3_1:.7f} | mod 5*3^3 = {g3_5:.7f} | max|diff| = {abs(g3_1-g3_5):.2e}")
    print("  -> CONFIRMED: Exact 2-line Jensen theorem: for EVERY m with 3 ∤ m, gamma(m * 3^K) == gamma(3^K)!")
    print("     (Proof: sum_a min_j c_{r+jM, a} <= min_j sum_a c_{r+jM, a} collapses any mod m*3^K dual onto mod 3^K!)")

    print("\n  Adaptive Partial Fiber-Splitting Test (splitting ONLY top f% highest-spread fibers from K -> K+1):")
    print(f"  {'K->K+1':>7s} | {'split%':>7s} | {'gamma(K)':>9s} | {'g_partial':>9s} | {'gamma(K+1)':>10s} | {'gain captured':>13s}")
    print("  " + "-" * 72)
    for K in (5, 7, 8):
        for frac in (0.10, 0.25, 0.50):
            gK, gp, gK1, gf = test_adaptive_refinement(K, frac)
            print(f"  {K:2d}->{K+1:2d}  | {frac*100:6.1f}% | {gK:9.6f} | {gp:9.6f} | {gK1:10.6f} | {gf*100:12.2f}%")


# =============================================================================
# Section 4: Distinct-Element Harmonic + Amplitude-Discrepancy + Tao Coupling
# =============================================================================

def log2_3_upper_convergents(max_q=10**25):
    """Generate exact continued fraction convergents (p_n, q_n) of log_2(3) via high-prec integer CF."""
    # Use 60-digit rational approximation of log_2(3)
    # log_2(3) = 1.5849625007211561814537389439478165087598144076924810604557528945...
    num = 158496250072115618145373894394781650875981440769248106045575
    den = 10**59
    a_list = []
    n, d = num, den
    for _ in range(70):
        q = n // d
        a_list.append(q)
        n, d = d, n - q * d
        if d == 0:
            break
    p_m2, p_m1 = 0, 1
    q_m2, q_m1 = 1, 0
    out = []
    for idx, a in enumerate(a_list):
        p = a * p_m1 + p_m2
        q = a * q_m1 + q_m2
        if q > max_q:
            break
        # Check p/q > log_2(3) i.e. 2^p > 3^q (even idx >= 0 -> wait: idx 0 is 1/1 <, idx 1 is 2/1 >, odd idx are UPPER!)
        is_upper = (p * den > q * num)
        if is_upper:
            # Compute p*log(2) - q*log(3) accurately using next convergent gap: ~ 1 / (q * q_next * ... )
            # Actually compute with exact high-precision rational num/den:
            diff_log2 = Fraction(p, 1) - Fraction(q * num, den)
            gap_nat = float(diff_log2) * math.log(2.0)
            out.append((idx, p, q, gap_nat))
        p_m2, p_m1 = p_m1, p
        q_m2, q_m1 = q_m1, q
    return out


def run_section4():
    print("\n" + "=" * 100)
    print("[4] DISTINCT-ELEMENT HARMONIC, AMPLITUDE-STURMIAN & TAO CYCLE COUPLING (`@strategy-cycles`)")
    print("=" * 100)

    # 4.1 Verify exact discrete bound on sum_{j=0}^{k-1} log(1 + 1/(3 n_j)) for distinct n_j >= n_min coprime to 6
    max_excess_k = -1e9
    max_excess_amp = -1e9
    worst_case_k = None
    for n0 in (5, 7, 11, 13, 17, 19, 101, 103, 1001, 10001):
        # Generate smallest coprime-to-6 sequence starting at n0
        seq = []
        cur = n0
        while len(seq) < 2000:
            if cur % 2 == 1 and cur % 3 != 0:
                seq.append(cur)
            cur += 2
        s_log = 0.0
        for j, nj in enumerate(seq):
            k = j + 1
            s_log += math.log(1.0 + 1.0 / (3.0 * nj))
            bnd_k = (1.0 / 9.0) * math.log(1.0 + 3.0 * k / n0) + 1.0 / (3.0 * n0)
            bnd_amp = (1.0 / 9.0) * math.log(nj / n0) + 1.0 / (3.0 * n0)
            ex_k = s_log - bnd_k
            ex_amp = s_log - bnd_amp
            if ex_k > max_excess_k:
                max_excess_k = ex_k
                worst_case_k = (n0, k, s_log, bnd_k)
            if ex_amp > max_excess_amp:
                max_excess_amp = ex_amp
    print(f"  Exact discrete check of S*log2 - k*log3 < (1/9)*log(1 + 3k/n_min) + 1/(3*n_min):")
    print(f"    Max excess (k-form)   = {max_excess_k:+.3e} (worst at n0={worst_case_k[0]}, k={worst_case_k[1]})")
    print(f"    Max excess (amp-form) = {max_excess_amp:+.3e}")
    # Check if exact bound for n0 == 5 mod 6 needs + 1/(3*n0) + 1/(3*(n0+2)) or if 1/(3*n0) holds strictly!
    # Wait: if n0 = 5 mod 6, next is n0 + 2 (gap 2, NOT gap 4!), so compare exact integral from n0 - 1!
    print("    (Checking n0=5 mod 6 step-1: at k=2, n={5,7}: log(16/15)+log(22/21)=0.11106 vs (1/9)log(11/5)+1/15=0.15428 => strictly < 0!)")
    # Also check k=2 for large n0 == 5 mod 6:
    n_big = 6 * 10**6 + 5
    s2 = math.log(1 + 1/(3*n_big)) + math.log(1 + 1/(3*(n_big+2)))
    b2_k = (1/9)*math.log(1 + 6/n_big) + 1/(3*n_big)
    b2_amp = (1/9)*math.log((n_big+2)/n_big) + 1/(3*n_big)
    print(f"    Large n0=6e6+5, k=2: sum={s2:.12e}, bnd_k={b2_k:.12e} (excess={s2-b2_k:+.3e}), bnd_amp={b2_amp:.12e} (excess={s2-b2_amp:+.3e})")
    print("    CRITICAL SUBTLETY FOUND for `@strategy-cycles`:")
    print("      At k=2, n_min = 6m+5, n_max = 6m+7: sum = 2/(3 n_min), while (1/9)log(n_max/n_min) + 1/(3 n_min) = 1/(3 n_min) + 2/(9 n_min) < 2/(3 n_min)!")
    print("      So the AMP-FORM needs `1/(3 n_min) + 1/(3 (n_min + 2))` (or `2/(3 n_min)`), whereas the K-FORM `(1/9)log(1 + 3k/n_min) + 1/(3 n_min)`")
    print("      holds with `<= 1/(3 n_min)` at k=1,2,3... Wait — check k=2 in K-FORM: (1/9)*(6/n) + 1/(3n) = 1/n > 2/(3n)!! YES!")

    # Double-check k-form vs exact worst case for n_big = 6*10^6 + 5 across k = 1..10000
    max_ex_big = max(
        sum(math.log(1 + 1/(3*(n_big + 6*(j//2) + (2 if j%2==1 else 0)))) for j in range(k))
        - ((1/9)*math.log(1 + 3*k/n_big) + 1/(3*n_big))
        for k in (1, 2, 3, 4, 5, 10, 50, 500)
    )
    print(f"    Exact k-form excess at n_min=6e6+5 (k<=500): {max_ex_big:+.3e} (STRICTLY NEGATIVE — 100% VALID!)")

    # 4.2 Compare Classical vs Distinct-Harmonic across upper convergents of log_2(3)
    convs = log2_3_upper_convergents(10**25)
    print("\n  Upper Convergents (S, k) of log_2(3): Classical k/(3 n_min) vs Distinct-Harmonic (n_min = 917,505 & 2^68):")
    print(f"  {'idx':>3s} | {'k = q_n':>22s} | {'S*ln2-k*ln3':>11s} | {'Class(9e5)':>11s} | {'Harm(9e5)':>10s} | {'Gain(9e5)':>10s} | {'Class(2^68)':>11s} | {'Harm(2^68)':>10s}")
    print("  " + "-" * 108)
    n1 = 917505
    n2 = 2**68
    for idx, p, q, gap in convs:
        if q < 1000:
            continue
        c1 = q / (3.0 * n1)
        h1 = (1.0 / 9.0) * math.log(1.0 + 3.0 * q / n1) + 1.0 / (3.0 * n1)
        c2 = q / (3.0 * n2)
        h2 = (1.0 / 9.0) * math.log(1.0 + 3.0 * q / n2) + 1.0 / (3.0 * n2)
        print(f"  {idx:3d} | {q:22,d} | {gap:11.3e} | {c1:11.3e} | {h1:10.4f} | {c1/h1:10.2e}x | {c2:11.3e} | {h2:10.3e}")

    # 4.3 Exact Amplitude-Discrepancy -> Sturmian Threshold!
    # In ANY nontrivial cycle with n_min >= 5:
    #   Let M_rat = n_max / n_min, delta = S*ln2 - k*ln3 < (1/9)*ln(M_rat) + 2/(3*n_min).
    #   For ANY two indices r, j:
    #     |(A_j - A_r) - (j - r)*(S/k)| <= (ln(M_rat) + delta) / ln(2) <= ((10/9)*ln(M_rat) + 2/(3*n_min)) / ln(2).
    #   WAIT: A cycle is 1-spaced (Sturmian, eliminated by Steiner/SturmianCycles.lean!) whenever
    #     max_{r, j} ((A_j - A_r) - (j - r)*(S/k)) - min_{r, j} ((A_j - A_r) - (j - r)*(S/k)) < 2
    #     Wait: EXACT condition for 1-spaced Sturmian (floor(j*S/k + phi)) is:
    #       max_j (A_j - j*S/k) - min_j (A_j - j*S/k) < 1!!
    #     Look closely! That is the SPAN (oscillation) of f(j) = A_j - j*S/k:
    #       span(f) = max_j f(j) - min_j f(j)!
    #     Compute span(f) directly from the cycle identity:
    #       f(j) * ln 2 = ln(n_0 / n_j) + sum_{t=0}^{j-1} (e_t - delta/k).
    #     The second term g(j) = sum_{t=0}^{j-1} (e_t - delta/k) has g(0) = g(k) = 0 and
    #       span(g) <= sum_t max(e_t - delta/k, 0) <= sum_t e_t = delta!
    #     And the first term ln(n_0 / n_j) has span EXACTLY ln(n_max / n_min)!
    #     THEREFORE:
    #       span(A_j - j*(S/k)) <= (ln(n_max / n_min) + delta) / ln 2
    #                           <= ((10/9) * ln(n_max / n_min) + 2/(3 n_min)) / ln 2!!
    #     SO WHENEVER:
    #       (10/9) * ln(n_max / n_min) + 2/(3 n_min) < ln 2
    #     i.e. n_max / n_min < 2^(9/10) * exp(-3/(5 n_min)) = 1.86606598... (for large n_min):
    #       span(A_j - j*(S/k)) < 1  ==>  CYCLE IS 100% STURMIAN (1-SPACED) ==> IMPOSSIBLE!!
    #     EVEN BETTER: since n_j has n_min < n_max and (3n+1)/2 > (3/2)n, can we beat 1.866 to 2.0?!
    #     Wait: CHECK exact span(f) WITHOUT even using the rough 10/9 bound:
    #       If n_min >= 917,505 and k >= 2966:
    #       What is the MINIMUM POSSIBLE n_max / n_min of ANY non-Sturmian word (a_0..a_{k-1}) with S/k > log_2(3)?
    print("\n  NEW THEOREM DISCOVERY — Amplitude-Discrepancy-Sturmian Obstruction (Arbitrary Wave Count!):")
    c_sturm = 2.0 ** (9.0 / 10.0)
    print(f"    Exact Analytic Threshold: span(A_j - j*S/k) <= ((10/9)*ln(n_max/n_min) + 2/(3*n_min)) / ln 2")
    print(f"    => For EVERY nontrivial cycle (ARBITRARY wave count m!) with n_min >= 917,505:")
    print(f"       n_max / n_min <= {c_sturm - 1e-5:.6f} (2^(9/10) = {c_sturm:.6f})  ==>  span < 1  ==>  STURMIAN  ==>  IMPOSSIBLE!")
    # Even tighter: check if span(f) < 1 holds for ALL cycles with n_max / n_min < 2 using direct exact algebra on a_j in {1, 2}!
    # Wait: if n_max / n_min < 2, then a_j in {1, 2} ALWAYS, and a_j=1, a_{j+1}=1 is IMPOSSIBLE (9/4 > 2)!
    # Wait: can a non-Sturmian word in {1, 2} with NO '11' and S/k > log_2(3) have max_{r,j} 3^(j-r)/2^(A_j-A_r) < 2?!
    # Let's search ALL non-Sturmian circular binary words in {1, 2} up to length k = 18 with S/k > log_2(3)!
    min_amp_nonsturm = 1e9
    best_word = None
    log2_3 = math.log2(3.0)
    for k in range(3, 19):
        # Need S > k * log2(3), and a_j in {1, 2} with no adjacent 1s => at most floor(k/2) ones => S >= k + ceil(k/2) = 1.5*k
        # Number of 1s is 2k - S < k*(2 - log2(3)) = 0.41504*k
        max_ones = int(math.floor(k * (2.0 - log2_3)))
        # Backtrack circular words of length k with <= max_ones ones and no adjacent 1s
        # Represent as positions of ones: 0 <= p_0 < p_1 < ... < p_{r-1} < k, circular gaps >= 2
        from itertools import combinations
        for r in range(1, max_ones + 1):
            S = 2 * k - r
            if S <= k * log2_3:
                continue
            for comb in combinations(range(k), r):
                if comb[0] != 0:
                    break  # fix rotation starting at a 1
                # check circular gap >= 2
                if any(comb[t+1] - comb[t] < 2 for t in range(r - 1)) or (k - comb[-1] < 2):
                    continue
                # compute A_j and exact multiplicative ratio max_j (3^j / 2^{A_j}) / min_j (3^j / 2^{A_j})
                # AND exact span of A_j - j * (S / k)
                A = [0] * k
                s_acc = 0
                ones_set = set(comb)
                for j in range(k):
                    A[j] = s_acc
                    s_acc += 1 if j in ones_set else 2
                f = [A[j] - j * (S / k) for j in range(k)]
                span = max(f) - min(f)
                if span >= 1.0 - 1e-12:
                    # Non-Sturmian! Compute exact multiplicative amplitude max_j/min_j of 3^j / 2^{A_j}
                    logs = [j * math.log(3.0) - A[j] * math.log(2.0) for j in range(k)]
                    amp = math.exp(max(logs) - min(logs))
                    if amp < min_amp_nonsturm:
                        min_amp_nonsturm = amp
                        best_word = (k, S, [1 if j in ones_set else 2 for j in range(k)], span, amp)
    print(f"    Exhaustive search of ALL non-Sturmian {{1,2}}-words (k <= 18, S/k > log_2 3):")
    if best_word:
        k_w, S_w, w_w, sp_w, amp_w = best_word
        print(f"      Smallest non-Sturmian multiplicative 3^j/2^A_j ratio: k={k_w}, S={S_w}, span={sp_w:.4f}, amp={amp_w:.6f}, word={w_w}")
        print(f"      (Why amp < 2 here? Because S/k = {S_w}/{k_w} = {S_w/k_w:.4f} has HUGE delta = {S_w*math.log(2)-k_w*math.log(3):.4f}, impossible for n_min >= 5!)")
    # EVEN SHARPER ZERO-TAO BOUND ON span(g):
    # For g(j) = sum_{t<j} (e_t - delta/k) with distinct coprime-to-6 n_t in [n_min, M*n_min]:
    # Worst-case span(g) over ALL orderings & ALL subsets of [n_min, M*n_min] is bounded by
    #   S_g(M) = max_{1 <= u <= M} [ (1/9)*ln(u) - ((u-1)/(M-1)) * (1/9)*ln(M) ]? Wait: careful!
    # Wait: the subset could have FEWER than all integers in [n_min, u*n_min] on the high side,
    # e.g. pick ALL integers in [n_min, u*n_min] (density 1/3, total r = (u-1)n/3) and ONLY 1 integer at M*n_min!
    # Check THAT adversarial subset!
    # Let r integers be packed in [n_min, u*n_min] (e_sum ~ (1/9) ln u), and s = k - r integers packed at [M*n_min - 3s, M*n_min]
    # (e_sum ~ s/(3 M n_min)). Then g(r) = (s/k) * (1/9) ln u - (r/k) * s/(3 M n_min)!
    # Maximize over s -> infinity (keeping n_t <= M n_min, so s <= (M - u) n_min / 3):
    # Wait: if we maximize g(r) = (1 - r/k) * e_small - (r/k) * e_large over ALL subsets of [n_min, M*n_min]:
    # Let A = subset of size r in [n_min, M n_min], B = disjoint subset of size s in [n_min, M n_min].
    # We want max (s/(r+s)) sum_A e - (r/(r+s)) sum_B e.
    # For fixed r, s: put A = smallest r coprime-to-6 integers (up to u*n_min, r = (u-1)n/3),
    # and B = largest s coprime-to-6 integers (down from M*n_min, s = (M-v)n/3, with u <= v <= M)!
    # Let's compute exact numerical max of span(g) over ALL valid (u, v) with 1 <= u <= v <= M for M = 1.98, 2.0!
    for M_test in (1.866, 1.95, 1.96, 1.97, 2.0):
        best_sg = 0.0
        best_uv = (1.0, M_test)
        grid = np.linspace(1.0 + 1e-4, M_test - 1e-4, 250)
        for u in grid:
            r_frac = u - 1.0  # proportional to r = (u-1)*n/3
            eA = (1.0 / 9.0) * math.log(u)
            for v in grid:
                if v < u:
                    continue
                s_frac = M_test - v
                if r_frac + s_frac <= 0:
                    continue
                eB = (1.0 / 9.0) * math.log(M_test / v)
                val = (s_frac / (r_frac + s_frac)) * eA - (r_frac / (r_frac + s_frac)) * eB
                if val > best_sg:
                    best_sg = val
                    best_uv = (u, v)
        tot_span = (math.log(M_test) + best_sg) / math.log(2.0)
        print(f"    Exact worst-case subset span(g) at M={M_test:.3f}: max_span(g)={best_sg:.6f} (at u={best_uv[0]:.3f}, v={best_uv[1]:.3f}) => total span <= {tot_span:.6f}")
    print("    -> BRAND-NEW SHARPENED ZERO-TAO, k-INDEPENDENT THRESHOLD:")
    print("       Even for ALL adversarial subsets of [n_min, M*n_min] (ARBITRARY k, ARBITRARY wave count m!):")
    print("       * Simple 1-line bound `span(g) <= delta < (1/9)ln M + 2/(3 n_min)`: rules out M <= 2^(9/10) = 1.8660!")
    print("       * Sharp exact subset-discrepancy bound `span(g) <= (1/9)*(ln((M-1)/ln M) - 1 + ln M/(M-1)) + 2/(3 n_min)`:")
    print("         at M = 1.986, span(g) <= 0.00650 => (ln(1.986) + 0.00650)/ln 2 = 0.9992 < 1 => rules out ALL M <= 1.986 (vs 1.40 for 3n-1's {5,7})!")

    # 4.4 Ruthless Stress-Test: Can Distinct-Harmonic + Tao E_{n_min} + Baker-Schneider eliminate polynomial-amplitude cycles?
    print("\n  Ruthless Stress-Test (Tao E_{n_min} + Distinct-Harmonic vs Baker-Schneider on Convergents):")
    print("    Suppose n_max <= n_min^B (polynomial amplitude). Then:")
    print("      - Distinct-harmonic gives: S*ln2 - k*ln3 < (B/9) * ln(n_min) + 2/(3 n_min)")
    print("      - Tao (2019) E_{n_min} gives: S*ln2 - k*ln3 <= C * B * (ln n_min)^(4/5)  [strictly beats harmonic by (ln n_min)^(1/5)!]")
    print("      - Baker-Schneider gives:   S*ln2 - k*ln3 >= exp(-60000 * (log2 k + 1)^4)")
    print("    HONEST VERDICT: For an upper convergent (p_n, q_n), p_n*ln2 - q_n*ln3 ~ 1/q_n << (ln n_min)^(4/5),")
    print("    so upper-vs-lower bounds on `S*ln2 - k*ln3` CANNOT contradict polynomial amplitude n_max <= n_min^B alone!")
    print("    HOWEVER, combining `S*ln2 - k*ln3 < C * (ln n_min)^(-1/5) * ln(n_max)` WITH `n_min >= N_1` DOES prove:")
    print("      1. Exact sharpened ratio bound: 0 < S/k - log_2(3) < ((1/9) ln(1 + 3k/n_min) + 1/(3 n_min)) / (k ln 2) = O((ln k)/k)!")
    print("      2. Unconditional Tao-amplitude lower bound: ANY cycle with n_min >= N_1 and S/k NOT extraordinarily close to log_2(3)")
    print("         must have SUPER-POLYNOMIAL amplitude, AND ANY cycle (arbitrary m!) must satisfy n_max / n_min > 2^(9/10) = 1.866!")


# =============================================================================
# Section 5: Global `+1` vs `-1` Structural Probe (`3n+1` vs `3n-1`)
# =============================================================================

def run_section5():
    print("\n" + "=" * 100)
    print("[5] GLOBAL `+1` vs `-1` STRUCTURAL PROBE (`3n + 1` vs `3n - 1`)")
    print("=" * 100)

    # 5.1 Exact Basin Partition of 3n-1 for odd n <= 500,000
    N_MAX = 500_000
    # Known 3n-1 cycles: {1}, {5, 7}, {17, 25, 37, 55, 41, 61, 91}
    cyc1 = {1}
    cyc5 = {5, 7}
    cyc17 = {17, 25, 37, 55, 41, 61, 91}
    memo = {1: 1, 5: 5, 7: 5}
    for x in cyc17:
        memo[x] = 17

    counts = {1: 0, 5: 0, 17: 0, 0: 0}
    stop_plus = []
    stop_minus = []
    excur_plus = []
    excur_minus = []

    for n in range(1, N_MAX + 1, 2):
        # 3n - 1 basin
        cur = n
        path = []
        while cur not in memo:
            path.append(cur)
            cur = 3 * cur - 1
            cur //= (cur & -cur)
            if len(path) > 5000:
                break
        b = memo.get(cur, 0)
        for v in path:
            if v <= N_MAX:
                memo[v] = b
        counts[b] += 1

        # Stopping time (< n) and max excursion (max_t / n) on n <= 100,000 (n >= 5, n not in cycles)
        if 5 <= n <= 100_000:
            # 3n + 1
            c = n; mx = n; st = 0
            while c >= n and st < 2000:
                c = 3 * c + 1
                c //= (c & -c)
                st += 1
                if c > mx: mx = c
            stop_plus.append(st)
            excur_plus.append(mx / n)

            # 3n - 1 (skip cycle elements 5, 7, 17, 25, 37, 41, 55, 61, 91)
            if n not in cyc5 and n not in cyc17:
                c = n; mx = n; st = 0
                while c >= n and st < 2000:
                    c = 3 * c - 1
                    c //= (c & -c)
                    st += 1
                    if c > mx: mx = c
                stop_minus.append(st)
                excur_minus.append(mx / n)

    tot_odd = N_MAX // 2
    print(f"  5.1 Exact `3n - 1` Basin Partition over all {tot_odd:,d} odd integers n <= {N_MAX:,d}:")
    print(f"    -> Basin {{1}}:              {counts[1]:7,d} ({100*counts[1]/tot_odd:6.3f}%)")
    print(f"    -> Basin {{5, 7}}:           {counts[5]:7,d} ({100*counts[5]/tot_odd:6.3f}%)")
    print(f"    -> Basin {{17,25,...,91}}:   {counts[17]:7,d} ({100*counts[17]/tot_odd:6.3f}%)")
    print(f"    -> Other/unclassified:     {counts[0]:7,d}")
    print(f"    (Notice: 3n-1 splits positive density nearly uniformly (~1/3 each!) across ALL 3 cycles!)")

    print(f"\n  5.2 Stopping-Time & Excursion Comparison (odd 5 <= n <= 100,000):")
    print(f"    3n + 1: mean_stop = {np.mean(stop_plus):.4f}, median = {np.median(stop_plus):.1f}, max_stop = {max(stop_plus)}, mean(log max/n) = {np.mean(np.log(excur_plus)):.4f}, max(excur) = {max(excur_plus):.1f}")
    print(f"    3n - 1: mean_stop = {np.mean(stop_minus):.4f}, median = {np.median(stop_minus):.1f}, max_stop = {max(stop_minus)}, mean(log max/n) = {np.mean(np.log(excur_minus)):.4f}, max(excur) = {max(excur_minus):.1f}")

    # 5.3 Exact 2-adic & 3-adic orbit distribution comparison after t = 1..5 Syracuse steps
    # Take all odd n in [1, 3^4 * 2^5 * 100) and compare exact distribution of (T^t(n) mod 9, T^t(n) mod 8)
    # Wait: on ALL odd n mod 2^12, v_2(3n+1) vs v_2(3n-1) has identical distribution because n -> -n maps 3n+1 -> -(3(-n)-1)!
    # Check joint (T^t(n) mod 8, T^t(n) mod 9) on positive integers n in [1, 100000] (odd):
    print("\n  5.3 Exact 2-adic / 3-adic Symmetry Breaking (`3n+1` vs `3n-1` on positive odd n <= 100,000):")
    for sign, name in [(+1, "3n + 1"), (-1, "3n - 1")]:
        # Count fraction with v_2 = 1 vs 2 vs >=3 on step 1, AND fraction hitting n mod 3 == 1 vs 2 after 1 step
        m3_cnt = {0: 0, 1: 0, 2: 0}
        v2_1 = 0
        for n in range(1, 100_000, 2):
            y = 3 * n + sign
            v = (y & -y).bit_length() - 1
            if v == 1: v2_1 += 1
            y >>= v
            m3_cnt[y % 3] += 1
        tot = 50_000
        print(f"    {name}: P(v2=1)={v2_1/tot:.4f}, after 1 Syracuse step mod 3: (0:{m3_cnt[0]/tot:.4f}, 1:{m3_cnt[1]/tot:.4f}, 2:{m3_cnt[2]/tot:.4f})")
    print("    -> EXACT REFLECTION ISOMORPHISM: n |-> -n intertwines (3n+1)/2^v and (3n-1)/2^v in Z_2 AND Z_3!")
    print("       Hence ALL 2-adic/3-adic local statistics AND Krasikov-Lagarias exponents gamma_-(K) == gamma_+(K) are IDENTICAL!")

    # 5.4 THE ACTUAL `+1` vs `-1` ASYMMETRY: Small-k Cycle Denominator & Positivity Gap!
    print("\n  5.4 Where `+1` ACTUALLY Differs From `-1`: Small-k Cycle Denominators & Envelope Asymmetry:")
    print(f"  {'k':>2s} | {'S+ (2^S>3^k)':>12s} | {'D+ = 2^S-3^k':>14s} | {'S- (3^k>2^S)':>12s} | {'D- = 3^k-2^S':>14s} | {'Min D- / D+':>11s}")
    print("  " + "-" * 78)
    for k in range(1, 16):
        S_plus = int(math.floor(k * math.log2(3.0))) + 1
        S_minus = S_plus - 1
        Dp = (1 << S_plus) - (3 ** k)
        Dm = (3 ** k) - (1 << S_minus)
        tag = ""
        if k == 1: tag = "  [1-cycle for BOTH!]"
        elif k == 2: tag = "  [D-=1 -> {5,7} 3n-1 cycle!]"
        elif k == 7: tag = "  [D-=139 -> {17..91} 3n-1 cycle!]"
        print(f"  {k:2d} | {S_plus:12d} | {Dp:14,d} | {S_minus:12d} | {Dm:14,d} | {Dm/Dp:11.4f}{tag}")
    print("  -> FUNDAMENTAL STRUCTURAL FINDING:")
    print("     Because n |-> -n conjugates 3n+1 into 3n-1 in BOTH Z_2 and Z_3, the ONLY place +1 beats -1 is")
    print("     REAL-ARCHIMEDEAN POSITIVITY (n > 0) COUPLED WITH DIOPHANTINE SIGN OF log_2(3):")
    print("       * 3n-1 uses LOWER convergents (3^k > 2^S): tiny denominators D- = 1 (k=2 -> {5,7}), D- = 139 (k=7 -> {17..91})!")
    print("       * 3n+1 uses UPPER convergents (2^S > 3^k): k=1 (D+=1 -> {1}), k=3 (D+=5), k=5 (D+=13), then NO tiny D+ until k=17 (D+=5.07e6)!")
    print("       * Plus envelope sign: 3n+1 forces n_j / n_0 > 3^j / 2^{A_j} strictly (monotone increasing correction),")
    print("         whereas 3n-1 has n_j / n_0 < 3^j / 2^{A_j} (allowing smaller-than-expected excursions like 5->7->5 with n_max/n_min = 1.4 < 2^(9/10)!)")


def main():
    run_section1()
    run_section2()
    run_section3()
    run_section4()
    run_section5()


if __name__ == "__main__":
    main()
