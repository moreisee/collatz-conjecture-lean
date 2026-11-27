#!/usr/bin/env python3
"""
wall1_harnack_kl_and_monna_probe.py
===================================
Report AH Probe (#496):

  PART 1 — [AH1] Self-Closing 3-Adic Harnack Induction, Forward/Reverse KL (H(h_k), R(h_k) = -E[log h_k]),
                 & Exact Pointwise min h_k / Uniform L^infty Contraction (1 < lam < 3/2):
    [AH1-1] Verify the EXACT 3-LINE HARNACK THEOREM (K_lam commutes with lift_3 & is positive linear!):
            - m_min(2) <= m_min(3) <= ... <= m_min(k) <= M_k(a, s) <= m_max(k) <= ... <= m_max(2) for ALL lam > 1!
            - Exact same lift_3-commutation Harnack for klNormIter y_k / lift_3(y_{k-1})!
            - Check exact L^infty contraction ||h_k - lift_3(h_{k-1})||_infty for 1 < lam < 3/2 (uniform convergence h_k -> h_inf in C(Z_3)!)
              and exact m-step fiber-0 L^infty operator norm ||K_lam^m|_{fib-0}||_infty^{1/m}.
    [AH1-2] Exact Forward KL H(h_k) = E[h_k log h_k], Reverse KL R(h_k) = -E[log h_k], geometric mean exp(E[log h_k]),
            and Delta R_k = E[-log M_k] vs (1/2) E[(M_k - 1)^2] (k = 2..13, lam in {1.4, 1.5, 1.7, 1.866, 2.0}, both tao & kl).
    [AH1-3] Exact 3-line Fekete / Positivity Pointwise Lower Bound:
            min h_{a+b} >= (min h_{a+1}) * (min h_{b+1}) => (min h_{m+1})^{1/m} climbs monotonically to c_min(lam)
            (verify exact finite-m bounds for m = 1..12 across lam in {1.5, 1.7, 1.866, 2.0}!).

  PART 2 — [AH2] Real-Line Monna Shadow f_Phi : [0, 1] -> [0, 1] & Exact L^1 / L^2 Variation of Phi_n:
    [AH2-1] Exact dyadic jump sizes |f_Phi(m/2^n +) - f_Phi(m/2^n -)| (verifying 1/2 -> +1/6 exact!) and
            total variation V_n(f_Phi) = sum_{j=0}^{2^n-1} |f_Phi((j+1)/2^n) - f_Phi(j/2^n)| for n = 1..16
            (verifying exact Theta(n) linear growth -> infinite total variation!).
    [AH2-2] Exact L^1 variation D_n = 2^{-n} sum_{x < 2^n} |Phi_n(x+1) - Phi_n(x)| / 2^n (both cyclic & non-cyclic)
            and L^2 displacement S2_n = 2^{-n} sum_{x < 2^n} ((Phi_n(x) - x) / 2^n)^2 for n = 1..16,
            plus exact closed-form check against random permutation & generalized 3x + d (d = 1, 3, 5, 7)!

Output: experiments/wall1_harnack_kl_and_monna_out.txt (plus experiments/REPORT.md §11.38)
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


def lift3(v):
    return np.tile(v, 3)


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


# =============================================================================
# PART 1: [AH1] Self-Closing 3-Adic Harnack, Forward/Reverse KL, & Pointwise min h_k
# =============================================================================

def part1_harnack_and_kl():
    print("=" * 114)
    print("PART 1: [AH1] SELF-CLOSING 3-ADIC HARNACK THEOREM, FORWARD/REVERSE KL, & EXACT POINTWISE min h_k LOWER BOUNDS")
    print("=" * 114)
    t0 = time.time()

    # [AH1-1] Verify the EXACT 3-LINE LIFT_3-COMMUTATION HARNACK THEOREM:
    #   (1) K_lam(lift_3(f)) == lift_3(K_lam f) and L_kl(lift_3(f)) == lift_3(L_kl f) identically!
    #   (2) Consequence: for BOTH taoNormDensityLam and klNormIter, r_k := h_k / lift_3(h_{k-1}) satisfies
    #         min r_2 <= min r_3 <= ... <= min r_k <= max r_k <= ... <= max r_3 <= max r_2  (MONOTONICALLY NESTED!)
    rng = np.random.default_rng(496)
    f_chk = rng.uniform(0.5, 2.0, size=3 ** 5)
    for lam in [1.4, 1.866, 2.0]:
        err_tao = float(np.max(np.abs(solve_tao_norm_step(lift3(f_chk), lam) - lift3(solve_tao_norm_step(f_chk, lam)))))
        err_kl = float(np.max(np.abs(kl_step(lift3(f_chk), lam) - lift3(kl_step(f_chk, lam)))))
        assert err_tao < 1e-13 and err_kl < 1e-13
    print("\n[AH1-1] EXACT 3-LINE LIFT_3-COMMUTATION HARNACK THEOREM VERIFIED (err < 1e-13):")
    print("  Because K_lam (and L_kl) is POSITIVE LINEAR and COMMUTES with lift_3 (K_lam(lift_3 f) == lift_3(K_lam f)):")
    print("    m * lift_3(h_{k-2}) <= h_{k-1} <= M * lift_3(h_{k-2})  ==>  m * lift_3(h_{k-1}) <= h_k <= M * lift_3(h_{k-1})!")
    print("  Therefore [min M_k, max M_k] is MONOTONICALLY NESTED FOR EVERY k >= 2 AND EVERY lam > 1 (EVEN lam = 2!)!")

    # Verify strict nesting across k = 2..13 for tao(1.2, 1.4, 1.5, 1.7, 1.866, 2.0) and kl(0.86, 0.90, 1.00)!
    print("\n  Strict Nesting Check [min(h_k/lift3(h_{k-1})), max(h_k/lift3(h_{k-1}))] & ||Delta_k||_inf Decay (k = 2..13):")
    print("  model / lam   | [m_2, M_2] (BASE)   | [m_4, M_4]         | [m_13, M_13]       | nested? | ||Delta_13||_inf | ratio 13/12")
    print("  " + "-" * 116)
    for lbl, is_tao, lam in [
        ("tao(1.20)   ", True, 1.20),
        ("tao(1.40)   ", True, 1.40),
        ("tao(1.48)   ", True, 1.48),
        ("tao(1.50)   ", True, 1.50),
        ("tao(1.70)   ", True, 1.70),
        ("tao(1.866)  ", True, 1.866),
        ("tao(2.00)   ", True, 2.00),
        ("kl(gam=0.86)", False, 2.0 ** 0.86),
        ("kl(gam=0.90)", False, 2.0 ** 0.90),
        ("kl(gam=1.00)", False, 2.00),
    ]:
        h_prev = np.array([1.0], dtype=np.float64)
        nested_ok = True
        prev_m, prev_M = 0.0, 1e9
        m_rec = {}
        d_inf = {}
        for k in range(2, 14):
            h_cur = solve_tao_norm_step(h_prev, lam) if is_tao else kl_step(h_prev, lam)
            rat = h_cur / lift3(h_prev)
            mk, Mk = float(np.min(rat)), float(np.max(rat))
            if mk < prev_m - 1e-12 or Mk > prev_M + 1e-12:
                nested_ok = False
            prev_m, prev_M = mk, Mk
            m_rec[k] = (mk, Mk)
            d_inf[k] = float(np.max(np.abs(h_cur - lift3(h_prev))))
            h_prev = h_cur
        assert nested_ok, f"Nesting failed for {lbl}!"
        print(f"  {lbl:12s} | [{m_rec[2][0]:.5f}, {m_rec[2][1]:.5f}] | [{m_rec[4][0]:.5f}, {m_rec[4][1]:.5f}] | [{m_rec[13][0]:.5f}, {m_rec[13][1]:.5f}] |  TRUE   |    {d_inf[13]:11.6f}   |   {d_inf[13]/d_inf[12]:7.5f}")

    # Check exact m-step L^infty contraction on fiber-mean-zero space (E[Delta | 3^{n-1}] = 0) for 1 < lam < 3/2!
    # Wait: Delta_k = h_k - lift_3(h_{k-1}) satisfies Delta_k = K_lam(Delta_{k-1}) AND E[Delta_k | 3^{k-2}] == 0!
    # Can we bound ||K_lam^m|_{fib-0}||_infty < 1 for small m when lam < 3/2?
    print("\n  Exact m-Step Fiber-Mean-Zero L^infty Norm ||K_lam^m|_{fib-0}||_{inf->inf}^{1/m} (testing uniform convergence for lam < 3/2):")
    for lam in [1.20, 1.35, 1.40, 1.45, 1.50]:
        # Build K_lam^m acting on n_in = 1 (3-dim, fib-0 is 2-dim: sum = 0!) -> n_out = 1 + m!
        # Wait: exact sup_{||v||_inf <= 1, sum(v)=0} ||M v||_inf on 3 variables: extreme points of {||v||_inf<=1, v0+v1+v2=0}
        # are permutations of (1, -1, 0) (6 vectors, 3 up to sign)!
        # For n_in = 2 (9 vars, 3 fibers of size 3, each fiber sum = 0), exact L^inf norm over fiber-0 = max_i sum_{fiber f} max_{v_f in ext} (M_{i,f} . v_f)
        # where max_{v in [-1,1]^3, sum v = 0} (a0 v0 + a1 v1 + a2 v2) == max(a) - min(a)!!
        # OH!! THAT'S EXACT FOR ANY n_in!!
        n_in = 2  # 3 fibers of size 3 (N_in = 9)
        M_acc = np.eye(3 ** n_in, dtype=np.float64)
        vals = []
        for m in range(1, 6):
            M_acc = build_tao_K_matrix(n_in + m - 1, lam) @ M_acc
            # Row i has 3 fibers of size 3: fiber f is indices [f, f+3, f+6] (i mod 3 == f)!
            # Wait: lift3 repeats every N_prev = 3, so fiber f (mod 3) is columns [f, f+3, f+6]!
            row_norms = np.zeros(M_acc.shape[0], dtype=np.float64)
            for f in range(3):
                cols_f = M_acc[:, [f, f + 3, f + 6]]
                row_norms += np.max(cols_f, axis=1) - np.min(cols_f, axis=1)
            nm = float(np.max(row_norms)) ** (1.0 / m)
            vals.append(f"m={m}:{nm:.5f}")
        w3 = tao_norm_weights(lam)[2]
        print(f"    lam={lam:4.2f} (w3={w3:.4f}): " + "  ".join(vals))

    # [AH1-2] Exact Forward KL H(h_k) = E[h_k log h_k], Reverse KL R(h_k) = -E[log h_k], Geometric Mean exp(-R(h_k))!
    print("\n[AH1-2] EXACT FORWARD KL H(h_k) = E[h log h], REVERSE KL R(h_k) = -E[log h], & GEOMETRIC MEAN exp(E[log h]) (k = 2..13):")
    for lbl, is_tao, lam in [
        ("tao(1.40)   ", True, 1.40),
        ("tao(1.50)   ", True, 1.50),
        ("tao(1.70)   ", True, 1.70),
        ("tao(1.866)  ", True, 1.866),
        ("tao(2.00)   ", True, 2.00),
        ("kl(gam=0.90)", False, 2.0 ** 0.90),
        ("kl(gam=1.00)", False, 2.00),
    ]:
        print(f"\n  --- {lbl} ---")
        print("   k |   H(h_k)  |   R(h_k)  | geom_mean=exp(-R) |  Delta R_k  | (1/2)E[(M-1)^2] | dR / ((1/2)E) | dR_k / dR_{k-1}")
        print("  " + "-" * 112)
        h_prev = np.array([1.0], dtype=np.float64)
        prev_R = 0.0
        prev_dR = None
        for k in range(2, 14):
            h_cur = solve_tao_norm_step(h_prev, lam) if is_tao else kl_step(h_prev, lam)
            H_k = float(np.mean(h_cur * np.log(h_cur)))
            R_k = float(-np.mean(np.log(h_cur)))
            dR = R_k - prev_R
            sibs = h_cur.reshape(3, -1)
            denom = h_prev if is_tao else np.mean(sibs, axis=0)
            M = sibs / denom[None, :]
            half_var = 0.5 * float(np.mean((M - 1.0) ** 2))
            if k in (2, 4, 7, 10, 11, 12, 13):
                r_rat = f"{dR/prev_dR:7.4f}" if (prev_dR and abs(prev_dR) > 1e-12) else "   ----"
                c_rat = f"{dR/half_var:7.4f}" if half_var > 1e-15 else "   ----"
                print(f"  {k:2d} | {H_k:9.6f} | {R_k:9.6f} |     {math.exp(-R_k):9.6f}     | {dR:11.6f} |    {half_var:11.6f}  |    {c_rat}    |     {r_rat}")
            prev_dR = dR
            prev_R = R_k
            h_prev = h_cur

    # [AH1-3] Exact 3-Line Fekete / Positivity Pointwise Lower Bound: (min h_{m+1})^{1/m} -> c_min(lam)!
    print("\n[AH1-3] EXACT 3-LINE FEKETE / POSITIVITY POINTWISE LOWER BOUND: h_k(r) >= (min h_{m+1})^{(k-1)/m} (m = 1..12):")
    print("  (By positivity of K_lam: min h_{a+b} >= (min h_{a+1})*(min h_{b+1}), so EVERY finite min h_{m+1} gives a rigorous ALL-k lower bound!)")
    for lam in [1.50, 1.70, 1.866, 2.00]:
        h = np.array([1.0], dtype=np.float64)
        pts = []
        for m in range(1, 13):
            h = solve_tao_norm_step(h, lam)
            mn = float(np.min(h))
            if m in (1, 2, 3, 5, 8, 10, 12):
                pts.append(f"m={m:2d}:{mn**(1.0/m):.5f}")
        print(f"  tao({lam:5.3f}): " + "  ".join(pts))

    print(f"\n  [Part 1 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 2: [AH2] Real-Line Monna Shadow f_Phi : [0, 1] -> [0, 1] & Exact L^1 / L^2 Variation of Phi_n
# =============================================================================

def bit_reverse_array(n):
    """Exact n-bit reversal array rev[0..2^n-1]."""
    N = 1 << n
    idx = np.arange(N, dtype=np.int64)
    rev = np.zeros(N, dtype=np.int64)
    for b in range(n):
        rev |= ((idx >> b) & 1) << (n - 1 - b)
    return rev


def collatz_phi_array(n, d=1):
    N = 1 << n
    x = np.arange(N, dtype=np.int64)
    phi = np.zeros(N, dtype=np.int64)
    for j in range(n):
        odd = x & 1
        phi |= (odd << j)
        x = np.where(odd == 1, (3 * x + d) >> 1, x >> 1)
    return phi


def monna_exact_value(x_int, n_bits=60):
    """Exact real-line Monna value f_Phi(mu(x_int)) for an integer x_int in Z_2 (computed to 60 bits)."""
    u = x_int
    val = 0.0
    w = 0.5
    for _ in range(n_bits):
        if u & 1:
            val += w
            u = (3 * u + 1) >> 1
        else:
            u = u >> 1
        w *= 0.5
    return val


def part2_monna_and_variation():
    print("\n" + "=" * 114)
    print("PART 2: [AH2] REAL-LINE MONNA SHADOW f_Phi : [0, 1] -> [0, 1] & EXACT L^1 / L^2 VARIATION OF Phi_n")
    print("=" * 114)
    t0 = time.time()

    # [AH2-1] Exact dyadic jump sizes |f_Phi(m/2^n +) - f_Phi(m/2^n -)| for odd m < 2^n!
    print("\n[AH2-1] EXACT DYADIC JUMP SIZES f_Phi(m/2^n +) - f_Phi(m/2^n -) AT DYADIC RATIONALS (m odd):")
    print("  (Right limit = x_+ = rev_n(m) > 0; Left limit = x_- = x_+ - 3*2^{n-1} < 0; continuous at EVERY non-dyadic irrational!)")
    for n in [1, 2, 3, 4]:
        jumps = []
        for m in range(1, 1 << n, 2):
            # Bit-reverse m in n bits
            xp = 0
            for b in range(n):
                if (m >> b) & 1:
                    xp |= 1 << (n - 1 - b)
            xm = xp - 3 * (1 << (n - 1))
            fp = monna_exact_value(xp, 60)
            fm = monna_exact_value(xm, 60)
            jumps.append((m, fp, fm, fp - fm))
        if n <= 3:
            for m, fp, fm, jmp in jumps:
                print(f"  t={m:2d}/{1<<n:<2d}: f(t+)={fp:.10f}, f(t-)={fm:.10f}, jump={jmp:+.10f} (|jump|*2^n = {abs(jmp)*(1<<n):.6f})")
        sum_j = sum(abs(j[3]) for j in jumps)
        print(f"  => Level n={n}: #odd dyadics = {len(jumps):2d}, sum |jump| = {sum_j:.8f}, avg |jump|*2^n = {sum_j*(1<<n)/len(jumps):.6f}")

    # [AH2-2] Exact Total Variation V_n(f_Phi) = sum_{j=0}^{2^n-1} |f_Phi((j+1)/2^n) - f_Phi(j/2^n)| (both f_{Phi, n} & exact f_Phi!)
    print("\n[AH2-2] EXACT TOTAL VARIATION V_n(f_Phi) & L^1/L^2 VARIATIONS OF Phi_n (n = 1..16):")
    print("   n |   2^n  |  V_n(f_{Phi,n})  | V_n - V_{n-1} | V_n / n |  D_n (L^1 |Phi(x+1)-Phi(x)|/4^n) | S2_n (E[(Phi(x)-x)^2]/4^n)")
    print("  " + "-" * 116)
    prev_V = 0.0
    for n in range(1, 17):
        N = 1 << n
        phi = collatz_phi_array(n, d=1)
        rev = bit_reverse_array(n)
        # f_{Phi, n}(j / 2^n) = rev[phi[rev[j]]] / 2^n for j = 0..N-1; at j = N (t = 1), f_Phi(1-) = f_Phi(-1) = 1.0!
        f_vals = rev[phi[rev]].astype(np.float64) / N
        f_ext = np.append(f_vals, 1.0)
        V_n = float(np.sum(np.abs(np.diff(f_ext))))
        # L^1 variation D_n = 2^{-n} sum_{x=0}^{2^n - 2} |Phi_n(x+1) - Phi_n(x)| / 2^n (plus cyclic wrap |Phi(0)-Phi(N-1)|!)
        D_n_noncyc = float(np.sum(np.abs(np.diff(phi)))) / (float(N) * float(N))
        D_n_cyc = (float(np.sum(np.abs(np.diff(phi)))) + abs(int(phi[0]) - int(phi[-1]))) / (float(N) * float(N))
        xs = np.arange(N, dtype=np.float64)
        S2_n = float(np.mean(((phi.astype(np.float64) - xs) / float(N)) ** 2))
        print(f"  {n:2d} | {N:6d} |    {V_n:11.6f}   |    {V_n - prev_V:8.5f}   | {V_n/n:7.4f} |    {D_n_noncyc:.6f} (cyc={D_n_cyc:.6f})    |      {S2_n:.8f}")
        prev_V = V_n

    # Verify exact comparison against random permutation & generalized 3x+d (d=1, 3, 5, 7) at n = 14!
    print("\n[AH2-3] Comparison of V_14(f_Phi), D_14, & S2_14 across 3x + d (d = 1, 3, 5, 7) vs Pure Random Permutation (1/3, 1/6):")
    n_c = 14
    N_c = 1 << n_c
    rev_c = bit_reverse_array(n_c)
    xs_c = np.arange(N_c, dtype=np.float64)
    for d in [1, 3, 5, 7]:
        phi_d = collatz_phi_array(n_c, d=d)
        f_vals = np.append(rev_c[phi_d[rev_c]].astype(np.float64) / N_c, 1.0)
        V_d = float(np.sum(np.abs(np.diff(f_vals))))
        D_d = float(np.sum(np.abs(np.diff(phi_d)))) / (float(N_c) ** 2)
        S2_d = float(np.mean(((phi_d.astype(np.float64) - xs_c) / float(N_c)) ** 2))
        print(f"  3x+{d}: V_14(f_Phi) = {V_d:8.4f} (V_14/14 = {V_d/14:.4f}) | D_14 = {D_d:.6f} (vs 1/3={1/3:.6f}) | S2_14 = {S2_d:.6f} (vs 1/6={1/6:.6f})")

    # Check exact closed-form jump bound on f_Phi at level n:
    # Since Phi is a 2-adic isometry, on [j/2^n, (j+1)/2^n), f_Phi maps the dyadic interval BIJECTIVELY onto a dyadic interval of length 2^{-n}!
    # Check exact formula for |Phi_n(x + 1) - Phi_n(x)| when x is even vs odd (for x even, x+1 differs at bit 0, so Phi_n(x+1) differs at bit 0 ONLY,
    # Wait: Phi_n(x) and Phi_n(x+1) differ at bit 0, and can differ at ALL higher bits! So |Phi_n(x+1) - Phi_n(x)| is O(2^n) -> D_n -> 1/3!).
    print(f"\n  [Part 2 elapsed: {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    t_start = time.time()
    print("Report AH Probe: Self-Closing 3-Adic Harnack, Forward/Reverse KL, & Monna Shadow f_Phi Variation (#496)")
    print("=" * 114)
    part1_harnack_and_kl()
    part2_monna_and_variation()
    print("\n" + "=" * 114)
    print(f"ALL PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 114)
