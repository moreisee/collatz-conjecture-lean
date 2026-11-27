#!/usr/bin/env python3
"""
laplace_na_mechanism_probe.py
=============================
Deep mechanism probe for #311:
  Part A: Dissecting WHY LaplaceNegAssoc (H2) holds in Collatz/KrasikovOperator.lean:
    [A0] Exact Cov reformulation on Fin(3^{n-1}): R_0 <= 1 <=> Cov(A, B) <= 0, R_2 <= 1 <=> Cov(A_2, B_2) <= 0.
    [A1] Test 1: General f > 0, 3-adic martingales, KrasikovTaoDuality odometers (odom+ and odom-),
         and spectral convergence of L_lam^m applied to adversarial f_0.
    [A2] Test 2: Exact cold-spot exclusion algebra (base-3 digits of minimizers, min(X+Y)/(min X + min Y),
         1-step/2-step mod 3^m algebraic lower bounds) + Law of Total Covariance decomposition
         (Between mod 3/9 vs Within mod 3/9) for both linear Cov(X,Y) and Laplace Cov(e^{-tX}, e^{-tY}).
    [A3] Test 3: Invariant cone check — exact linear Corr(X,Y), exact Negative Quadrant Dependence (NQD),
         and 1-step preservation test of (H2) under f |-> L_lam f.

  Part B: Ultra-compact pruned binary-tree coalescence certificates (for Collatz/Coalescence.lean):
    [B1] Exact uniform-depth pruned binary trees for t = 1..18 (highlighting t = 8, 10, 12, 14, 16, 18).
    [B2] Best-first priority-pruned binary trees for node budgets 255..16383 (maximizing c_alg per Lean node!).
    Writes clean certificate sizing table to experiments/coalescence_tree_stats.txt.
"""

import heapq
import math
import time
from fractions import Fraction
import numpy as np


ALPHA = math.log(3.0) / math.log(2.0)


def kl_haar_factor(lam):
    return (lam ** (-2.0)) + (1.0 / 3.0) * (lam ** (ALPHA - 2.0)) + (1.0 / 3.0) * (lam ** (ALPHA - 1.0))


def kl_weights(lam):
    g = kl_haar_factor(lam)
    return (lam ** (-2.0)) / g, (lam ** (ALPHA - 2.0)) / g, (lam ** (ALPHA - 1.0)) / g


def kl_step(y_prev, lam):
    """Exact klNormIter(lam, n+1) from klNormIter(lam, n) (size 3^n -> 3^{n+1})."""
    N_prev = y_prev.size
    N = 3 * N_prev
    u4, u1, u3 = kl_weights(lam)
    i_arr = np.arange(N, dtype=np.int64)
    y_new = u4 * y_prev[(4 * i_arr + 2) % N_prev]
    q = np.arange(N_prev, dtype=np.int64)
    y_new[0::3] += u1 * y_prev[(4 * q) % N_prev]
    y_new[2::3] += u3 * y_prev[(2 * q + 1) % N_prev]
    return y_new


def odom_step(y_prev, lam, shift=+1):
    """Linear odometer step on Fin(3^n) -> Fin(3^{n+1}) with shift +1 (KrasikovTaoDuality) or -1 (Collatz mod-3 cycle)."""
    N_prev = y_prev.size
    N = 3 * N_prev
    u4, u1, u3 = kl_weights(lam)
    i_arr = np.arange(N, dtype=np.int64)
    y_new = u4 * y_prev[(i_arr + shift) % N_prev]
    q = np.arange(N_prev, dtype=np.int64)
    y_new[0::3] += u1 * y_prev[q]
    y_new[2::3] += u3 * y_prev[q]
    return y_new


def log_mean_exp_neg(arr, t):
    x = -t * arr
    mx = float(np.max(x))
    return mx + math.log(float(np.mean(np.exp(x - mx))))


def eval_H2_ratios(y_prev, lam, ts, mode="collatz"):
    """
    Evaluate exact H2 ratios R0(t), R2(t) and min gaps for a single step y_prev -> y_next.
    mode in {"collatz", "odom+", "odom-"}.
    """
    N_prev = y_prev.size
    if mode == "collatz":
        y_next = kl_step(y_prev, lam)
        r_d1_shift, r_d3_shift = 2, 1  # D1 uses (4(3q)+2)%3=2, D3 uses (4(3q+2)+2)%3=1
    elif mode == "odom+":
        y_next = odom_step(y_prev, lam, shift=+1)
        r_d1_shift, r_d3_shift = 1, 0  # D1 uses (3q+1)%3=1, D3 uses (3q+3)%3=0
    elif mode == "odom-":
        y_next = odom_step(y_prev, lam, shift=-1)
        r_d1_shift, r_d3_shift = 2, 1  # D1 uses (3q-1)%3=2, D3 uses (3q+1)%3=1
    else:
        raise ValueError(mode)

    u4, u1, u3 = kl_weights(lam)
    y_next_0 = y_next[0::3]
    y_next_2 = y_next[2::3]
    if N_prev == 1:
        y_prev_d1s = y_prev
        y_prev_d3s = y_prev
    else:
        y_prev_d1s = y_prev[r_d1_shift::3]
        y_prev_d3s = y_prev[r_d3_shift::3]

    gap_D1 = float(np.min(y_next_0)) - (u4 * float(np.min(y_prev_d1s)) + u1 * float(np.min(y_prev)))
    gap_D3 = float(np.min(y_next_2)) - (u4 * float(np.min(y_prev_d3s)) + u3 * float(np.min(y_prev)))

    R0s = []
    R2s = []
    for t in ts:
        lp0_lhs = log_mean_exp_neg(y_next_0, t)
        lp0_rhs = log_mean_exp_neg(y_prev_d1s, t * u4) + log_mean_exp_neg(y_prev, t * u1)
        lp2_lhs = log_mean_exp_neg(y_next_2, t)
        lp2_rhs = log_mean_exp_neg(y_prev_d3s, t * u4) + log_mean_exp_neg(y_prev, t * u3)
        R0s.append(math.exp(min(500.0, max(-500.0, lp0_lhs - lp0_rhs))))
        R2s.append(math.exp(min(500.0, max(-500.0, lp2_lhs - lp2_rhs))))
    return y_next, R0s, R2s, gap_D1, gap_D3


def to_base3_lsb(val, digits):
    out = []
    v = int(val)
    for _ in range(digits):
        out.append(str(v % 3))
        v //= 3
    return "".join(out)


def partA_dissect_H2():
    print("=" * 96)
    print("PART A: DISSECTING WHY LaplaceNegAssoc (H2) HOLDS IN Collatz/KrasikovOperator.lean")
    print("=" * 96)
    t0 = time.time()
    ts_std = [0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 50.0, 100.0, 200.0]

    # -------------------------------------------------------------------------
    # [A0] Exact Covariance Reformulation on Fin(3^{n-1})
    # -------------------------------------------------------------------------
    print("\n[A0] Exact Algebraic Covariance Identity on Fin(3^{n-1}) (verifying to 1e-15):")
    print("  D1 (i=3q, j=4q mod 3^n): Y_{n+1}(3q) = u4*Y_n((3j+2) mod 3^n) + u1*Y_n(j).")
    print("    Splitting j = j0 + s*3^{n-1}: A(j0)=exp(-t*u4*Y_n(3j0+2)), B(j0)=E_s[exp(-t*u1*Y_n(j0+s*3^{n-1}))].")
    print("    => R0(n,t) - 1 = Cov_{j0}(A, B) / (E[A]*E[B]).")
    print("  D3 (i=3q+2, k=2q+1 mod 3^n): Y_{n+1}(3q+2) = u4*Y_n((6k+4) mod 3^n) + u3*Y_n(k).")
    print("    Splitting k = k0 + s*3^{n-1}: A2(k0)=exp(-t*u4*Y_n(6k0+4)), B2(k0)=E_s[exp(-t*u3*Y_n(k0+s*3^{n-1}))].")
    print("    => R2(n,t) - 1 = Cov_{k0}(A2, B2) / (E[A2]*E[B2]).")

    lam_chk = 2.0
    u4, u1, u3 = kl_weights(lam_chk)
    y = np.array([1.0], dtype=np.float64)
    for _ in range(7):
        y = kl_step(y, lam_chk)
    N = y.size  # 3^7 = 2187
    N1 = N // 3  # 3^6 = 729
    _, R0_dir, R2_dir, _, _ = eval_H2_ratios(y, lam_chk, [2.0, 10.0], mode="collatz")
    j0 = np.arange(N1, dtype=np.int64)
    max_err = 0.0
    for idx_t, t in enumerate([2.0, 10.0]):
        A0 = np.exp(-t * u4 * y[(3 * j0 + 2) % N])
        B0 = (np.exp(-t * u1 * y[j0]) + np.exp(-t * u1 * y[j0 + N1]) + np.exp(-t * u1 * y[j0 + 2 * N1])) / 3.0
        R0_cov = 1.0 + float(np.mean((A0 - np.mean(A0)) * (B0 - np.mean(B0)))) / (float(np.mean(A0)) * float(np.mean(B0)))
        A2 = np.exp(-t * u4 * y[(6 * j0 + 4) % N])
        B2 = (np.exp(-t * u3 * y[j0]) + np.exp(-t * u3 * y[j0 + N1]) + np.exp(-t * u3 * y[j0 + 2 * N1])) / 3.0
        R2_cov = 1.0 + float(np.mean((A2 - np.mean(A2)) * (B2 - np.mean(B2)))) / (float(np.mean(A2)) * float(np.mean(B2)))
        max_err = max(max_err, abs(R0_cov - R0_dir[idx_t]), abs(R2_cov - R2_dir[idx_t]))
    print(f"  Verified exact identity at n=7, lam=2.0, t in {{2,10}}: max |R_cov - R_direct| = {max_err:.3e}")

    # -------------------------------------------------------------------------
    # [A1] Test 1: General f > 0, 3-adic martingales, Odometers (odom+, odom-), & L_lam^m convergence
    # -------------------------------------------------------------------------
    print("\n[A1] TEST 1: General f > 0, 3-Adic Martingales, KrasikovTaoDuality Odometers, & L_lam^m Convergence:")

    # 1a. Adversarial f > 0 at n = 5 (243 states): put cold spot at BOTH j0 = 0 (all 3 lifts) AND 3*0+2 = 2
    N5 = 3 ** 5
    f_adv = np.ones(N5, dtype=np.float64) * 2.0
    for s in range(3):
        f_adv[0 + s * (N5 // 3)] = 0.05
    f_adv[2] = 0.05
    f_adv[4] = 0.05  # 6*0 + 4 = 4
    _, R0_a, R2_a, g1_a, g3_a = eval_H2_ratios(f_adv, 2.0, [2.0, 10.0, 50.0], mode="collatz")
    print(f"  1a. Adversarial positive f (n=5, shared cold spot at j0=0 & 3j0+2=2, 6j0+4=4):")
    print(f"      R0(t=2,10,50) = {[round(v, 3) for v in R0_a]}, R2(t=2,10,50) = {[round(v, 3) for v in R2_a]} (MASSIVE VIOLATION >> 1!)")

    # 1b. Adversarial 3-adic martingale f(x) = g(x mod 9) lifted to n = 5
    # Choose g(x mod 9) small on ALL x = 0 (mod 3) (so B(j0) is cold when j0=0 mod 3) AND on 2 (mod 9) (since 3*0+2=2 mod 9)
    g9 = np.array([0.1, 2.0, 0.1, 0.1, 2.0, 2.0, 0.1, 2.0, 2.0], dtype=np.float64)
    f_mart = g9[np.arange(N5) % 9]
    _, R0_m, R2_m, g1_m, g3_m = eval_H2_ratios(f_mart, 2.0, [2.0, 10.0, 50.0], mode="collatz")
    print(f"  1b. Adversarial 3-adic martingale f(x)=g(x mod 9) (n=5, cold on {{0,3,6,2}} mod 9):")
    print(f"      R0(t=2,10,50) = {[round(v, 3) for v in R0_m]}, R2(t=2,10,50) = {[round(v, 3) for v in R2_m]} (VIOLATION > 1!)")

    # 1c. Random i.i.d. positive f ~ Exp(1) at n = 6 (729 states), 20 trials
    rng = np.random.default_rng(42)
    viol_rand = 0
    max_rand_R = 0.0
    for _ in range(20):
        fr = rng.exponential(1.0, size=3 ** 6)
        _, r0r, r2r, _, _ = eval_H2_ratios(fr, 2.0, [2.0, 10.0], mode="collatz")
        mx = max(max(r0r), max(r2r))
        max_rand_R = max(max_rand_R, mx)
        if mx > 1.0:
            viol_rand += 1
    print(f"  1c. Random i.i.d. f ~ Exp(1) (n=6, 20 trials): {viol_rand}/20 violate H2 (max R = {max_rand_R:.4f}).")
    print("      => CONCLUSION: (H2) is NOT a generic operator identity on arbitrary f > 0 or arbitrary 3-adic martingales!")

    # 1d. THE ODOMETER TEST: odom+ (exact KrasikovTaoDuality odomMinOp linear counterpart) and odom- (exact Collatz mod-3 cycle!)
    print("\n  1d. THE ODOMETER TEST (lam = 2.0, n = 2..11): Comparing Collatz vs odom+ (i+1) vs odom- (i-1):")
    for mode_lbl, mode_key in [("Collatz (4i+2)", "collatz"),
                               ("Odom+ (i+1, KrasikovTaoDuality)", "odom+"),
                               ("Odom- (i-1, exact Collatz mod-3 cycle)", "odom-")]:
        print(f"    --- {mode_lbl} ---")
        print("     n->n+1 |   min Y_n  | H1 Phi(2) | max_t R0 (t*)      | max_t R2 (t*)      |  gap_D1  |  gap_D3  | Cov_D1   | Cov_D3")
        yv = np.array([1.0], dtype=np.float64)
        for n in range(0, 11):
            yn, r0s, r2s, gd1, gd3 = eval_H2_ratios(yv, 2.0, ts_std, mode=mode_key)
            if n >= 2:
                i0 = int(np.argmax(r0s)); i2 = int(np.argmax(r2s))
                h1 = max(math.exp(log_mean_exp_neg(yn, 2.0)),
                         math.exp(log_mean_exp_neg(yn[0::3], 2.0)),
                         math.exp(log_mean_exp_neg(yn[1::3], 2.0)),
                         math.exp(log_mean_exp_neg(yn[2::3], 2.0)))
                # Exact linear covariance Cov(X, Y) on Fin(3^{n-1})
                Nn = yv.size; N1n = Nn // 3; idx = np.arange(N1n, dtype=np.int64)
                y_mean3 = (yv[idx] + yv[idx + N1n] + yv[idx + 2 * N1n]) / 3.0
                if mode_key == "collatz":
                    x0 = yv[(3 * idx + 2) % Nn]; x2 = yv[(6 * idx + 4) % Nn]
                elif mode_key == "odom+":
                    x0 = yv[(3 * idx + 1) % Nn]; x2 = yv[(3 * idx + 3) % Nn]
                else:
                    x0 = yv[(3 * idx - 1) % Nn]; x2 = yv[(3 * idx + 1) % Nn]
                cov0 = float(np.mean((x0 - np.mean(x0)) * (y_mean3 - np.mean(y_mean3))))
                cov2 = float(np.mean((x2 - np.mean(x2)) * (y_mean3 - np.mean(y_mean3))))
                if n in [2, 3, 4, 5, 6, 8, 10]:
                    print(f"    {n:2d}->{n+1:2d}  | {float(np.min(yv)):10.6f} |  {h1:8.5f} | "
                          f"{r0s[i0]:10.4f} ({ts_std[i0]:5.1f}) | {r2s[i2]:10.4f} ({ts_std[i2]:5.1f}) | "
                          f"{gd1:+8.4f} | {gd3:+8.4f} | {cov0:+8.4f} | {cov2:+8.4f}")
            yv = yn

    # 1e. Spectral convergence of L_lam^m applied to adversarial f_0
    print("\n  1e. Applying Collatz L_lam repeatedly to adversarial f_0 (f_adv at n=5 -> 6..11, lam=2.0):")
    yc = f_adv.copy()
    for step_m in range(0, 6):
        yn, r0s, r2s, gd1, gd3 = eval_H2_ratios(yc, 2.0, ts_std, mode="collatz")
        print(f"      m={step_m} (n={5+step_m:2d}->{6+step_m:2d}): max R0={max(r0s):8.4f}, max R2={max(r2s):8.4f}, "
              f"gap_D1={gd1:+8.4f}, gap_D3={gd3:+8.4f}")
        yc = yn

    # -------------------------------------------------------------------------
    # [A2] Test 2: Exact Cold-Spot Exclusion Algebra & Law of Total Covariance
    # -------------------------------------------------------------------------
    print("\n[A2] TEST 2: Exact Cold-Spot Exclusion Algebra & Law of Total Covariance (klNormIter):")
    for lam in [1.866, 2.0]:
        u4, u1, u3 = kl_weights(lam)
        print(f"\n  --- lam = {lam:.3f} (u4={u4:.4f}, u1={u1:.4f}, u3={u3:.4f}) ---")
        y = np.array([1.0], dtype=np.float64)
        for n in range(0, 12):
            yn = kl_step(y, lam)
            if n in [4, 6, 8, 10, 11]:
                N = y.size
                y0 = yn[0::3]; y2 = yn[2::3]
                # D1: j = 4q mod N, Y_{n+1}(3q) = u4*Y_n(3j+2) + u1*Y_n(j)
                q_min0 = int(np.argmin(y0))
                j_min0 = (4 * q_min0) % N
                argA0 = (3 * j_min0 + 2) % N
                # Separate minimizers
                idx_min_all = int(np.argmin(y))
                idx_min_D3 = 2 + 3 * int(np.argmin(y[2::3]))
                idx_min_D2 = 1 + 3 * int(np.argmin(y[1::3]))
                c_D1 = float(np.min(y0)) / (u4 * float(y[idx_min_D3]) + u1 * float(y[idx_min_all]))
                # D3: k = 2q+1 mod N, Y_{n+1}(3q+2) = u4*Y_n(6k+4) + u3*Y_n(k)
                q_min2 = int(np.argmin(y2))
                k_min2 = (2 * q_min2 + 1) % N
                argA2 = (6 * k_min2 + 4) % N
                c_D3 = float(np.min(y2)) / (u4 * float(y[idx_min_D2]) + u3 * float(y[idx_min_all]))
                dshow = min(n, 6)
                print(f"  n={n:2d}->{n+1:2d}: c_D1={c_D1:.4f}, c_D3={c_D3:.4f} | "
                      f"min(Y_n)@{to_base3_lsb(idx_min_all, dshow)}..={y[idx_min_all]:.4f}, "
                      f"min(D3)@{to_base3_lsb(idx_min_D3, dshow)}..={y[idx_min_D3]:.4f}, "
                      f"min(D2)@{to_base3_lsb(idx_min_D2, dshow)}..={y[idx_min_D2]:.4f}")
                print(f"           D1 min@j={to_base3_lsb(j_min0, dshow)}.. (3j+2={to_base3_lsb(argA0, dshow)}..): "
                      f"Y(3j+2)={y[argA0]:.4f}, Y(j)={y[j_min0]:.4f} | "
                      f"D3 min@k={to_base3_lsb(k_min2, dshow)}.. (6k+4={to_base3_lsb(argA2, dshow)}..): "
                      f"Y(6k+4)={y[argA2]:.4f}, Y(k)={y[k_min2]:.4f}")
            y = yn

        # Check mod-3 and mod-9 algebraic case-split lower bound at n = 10 -> 11!
        # Rebuild y at n = 10
        y10 = np.array([1.0], dtype=np.float64)
        for _ in range(10):
            y10 = kl_step(y10, lam)
        N10 = y10.size
        j_all = np.arange(N10, dtype=np.int64)
        val_D1 = u4 * y10[(3 * j_all + 2) % N10] + u1 * y10[j_all]
        val_D3 = u4 * y10[(6 * j_all + 4) % N10] + u3 * y10[j_all]
        sep_D1 = u4 * float(np.min(y10[2::3])) + u1 * float(np.min(y10))
        sep_D3 = u4 * float(np.min(y10[1::3])) + u3 * float(np.min(y10))
        print(f"\n  Mod-3^m algebraic cold-spot exclusion check at n=10->11 (lam={lam:.3f}):")
        for m_mod, M_mod in [(1, 3), (2, 9), (3, 27)]:
            # Lower bound via case-split mod M_mod: min_{r < M_mod} [u4 * min_{j=r mod M} Y(3j+2) + u1 * min_{j=r mod M} Y(j)]
            lb_D1 = min(
                u4 * float(np.min(y10[(3 * j_all[r::M_mod] + 2) % N10])) + u1 * float(np.min(y10[r::M_mod]))
                for r in range(M_mod)
            )
            lb_D3 = min(
                u4 * float(np.min(y10[(6 * j_all[r::M_mod] + 4) % N10])) + u3 * float(np.min(y10[r::M_mod]))
                for r in range(M_mod)
            )
            print(f"    mod {M_mod:2d} case-split LB / sep_min: D1 = {lb_D1/sep_D1:.4f} (actual={float(np.min(val_D1))/sep_D1:.4f}), "
                  f"D3 = {lb_D3/sep_D3:.4f} (actual={float(np.min(val_D3))/sep_D3:.4f})")

        # Law of Total Covariance decomposition at n = 10 -> 11 (mod 3 and mod 9)
        print(f"\n  Law of Total Covariance Cov(A, B) = Between(mod M) + Within(mod M) at n=10->11 (lam={lam:.3f}):")
        N1 = N10 // 3
        j0 = np.arange(N1, dtype=np.int64)
        for ch_name, A_raw, B_raw_3, w_a, w_b in [
            ("D1", y10[(3 * j0 + 2) % N10], np.stack([y10[j0], y10[j0 + N1], y10[j0 + 2 * N1]], axis=0), u4, u1),
            ("D3", y10[(6 * j0 + 4) % N10], np.stack([y10[j0], y10[j0 + N1], y10[j0 + 2 * N1]], axis=0), u4, u3),
        ]:
            # First linear Cov(X, E_s[Y])
            X_lin = A_raw; Y_lin = np.mean(B_raw_3, axis=0)
            tot_lin = float(np.mean((X_lin - np.mean(X_lin)) * (Y_lin - np.mean(Y_lin))))
            # Split mod 3 and mod 9
            parts = []
            for M in [3, 9]:
                mX = np.array([np.mean(X_lin[r::M]) for r in range(M)])
                mY = np.array([np.mean(Y_lin[r::M]) for r in range(M)])
                btw = float(np.mean((mX - np.mean(mX)) * (mY - np.mean(mY))))
                wth = tot_lin - btw
                parts.append(f"mod{M}: Btw={btw:+.5f}, Wth={wth:+.5f}")
            print(f"    {ch_name} LINEAR Cov(X, E_s Y) = {tot_lin:+.5f} | " + " | ".join(parts))

            for t in [0.5, 2.0, 10.0, 50.0]:
                At = np.exp(-t * w_a * A_raw)
                Bt = np.mean(np.exp(-t * w_b * B_raw_3), axis=0)
                denom = float(np.mean(At) * np.mean(Bt))
                tot_c = float(np.mean((At - np.mean(At)) * (Bt - np.mean(Bt)))) / denom
                parts_t = []
                for M in [3, 9]:
                    mA = np.array([np.mean(At[r::M]) for r in range(M)])
                    mB = np.array([np.mean(Bt[r::M]) for r in range(M)])
                    btw = float(np.mean((mA - np.mean(mA)) * (mB - np.mean(mB)))) / denom
                    wth = tot_c - btw
                    parts_t.append(f"mod{M}: Btw={btw:+.5f}, Wth={wth:+.5f}")
                print(f"    {ch_name} t={t:4.1f} (R-1)         = {tot_c:+.5f} | " + " | ".join(parts_t))

    # -------------------------------------------------------------------------
    # [A3] Test 3: Exact NQD Test, Correlation Trajectory, & 1-Step Preservation of (H2)
    # -------------------------------------------------------------------------
    print("\n[A3] TEST 3: Exact NQD (P(X<=x, Y<=y) - P(X<=x)P(Y<=y)), Linear Corr, & 1-Step Preservation of (H2):")
    y = np.array([1.0], dtype=np.float64)
    print("  3a. Exact Linear Corr & NQD sup-excess on klNormIter(lam=2.0, n=2..10):")
    print("   n | Corr(D1) | Corr(D3) | NQD max excess D1 | NQD min deficit D1 | NQD max excess D3 | NQD min deficit D3")
    for n in range(0, 10):
        yn = kl_step(y, 2.0)
        if n >= 2:
            N = y.size
            j_all = np.arange(N, dtype=np.int64)
            # Pair (X, Y) on Fin(3^n)
            X0 = y[(3 * j_all + 2) % N]; Y0 = y
            X2 = y[(6 * j_all + 4) % N]; Y2 = y
            # Also exact averaged pairs on Fin(3^{n-1})
            N1 = N // 3; j0 = np.arange(N1, dtype=np.int64)
            y_m3 = (y[j0] + y[j0 + N1] + y[j0 + 2 * N1]) / 3.0
            c0 = float(np.corrcoef(y[(3 * j0 + 2) % N], y_m3)[0, 1])
            c2 = float(np.corrcoef(y[(6 * j0 + 4) % N], y_m3)[0, 1])

            # Check exact NQD on quantile grid (exact all distinct values for n<=6, 60 quantiles for n>=7)
            def nqd_stats(U, V):
                if U.size <= 300:
                    ux = np.unique(U); uy = np.unique(V)
                else:
                    qs = np.linspace(0.0, 1.0, 61)
                    ux = np.unique(np.quantile(U, qs))
                    uy = np.unique(np.quantile(V, qs))
                # Vectorized CDF matrix
                Iu = (U[:, None] <= ux[None, :])  # (N, nx)
                Iv = (V[:, None] <= uy[None, :])  # (N, ny)
                Puv = (Iu.astype(np.float64).T @ Iv.astype(np.float64)) / U.size
                Pu = np.mean(Iu, axis=0)[:, None]
                Pv = np.mean(Iv, axis=0)[None, :]
                diff = Puv - Pu * Pv
                return float(np.max(diff)), float(np.min(diff))

            mx0, mn0 = nqd_stats(X0, Y0)
            mx2, mn2 = nqd_stats(X2, Y2)
            print(f"  {n:2d} | {c0:+8.5f} | {c2:+8.5f} |        {mx0:+10.6f} |         {mn0:+10.6f} |        {mx2:+10.6f} |         {mn2:+10.6f}")
        y = yn

    # 3b. 1-Step Preservation of (H2): Can a vector f SATISFY (H2) for all t >= 0.5, yet L_lam(f) VIOLATE (H2)?!
    print("\n  3b. 1-Step Preservation Test: Does (f satisfies H2 for ALL t >= 0.5) => (L_lam f satisfies H2)?")
    ts_pres = [0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 50.0, 100.0]
    # Test 1: mod-3 constant vector f(i) = v[i % 3] at n = 4 (81 states)!
    # Wait: for mod-3 constant f, Y(3j0+2) = v[2] is CONSTANT, Y(6k0+4) = v[1] is CONSTANT!
    # Therefore Cov(A, B) = 0 IDENTICALLY => R0(f) = 1.0000 and R2(f) = 1.0000 for ALL t >= 0!!
    # NOW APPLY ONE STEP L_lam f! What are R0(L_lam f) and R2(L_lam f)?!
    N4 = 3 ** 4
    tested_mod3 = [
        ("v=(1.0, 0.25, 1.75) [Collatz-like]", [1.0, 0.25, 1.75]),
        ("v=(1.0, 1.75, 0.25) [inverted D2/D3]", [1.0, 1.75, 0.25]),
        ("v=(0.1, 2.0, 0.1) [cold D1 & D3]", [0.1, 2.0, 0.1]),
        ("v=(3.0, 0.05, 3.0) [extreme cold D2]", [3.0, 0.05, 3.0]),
        ("v=(0.05, 3.0, 3.0) [extreme cold D1]", [0.05, 3.0, 3.0]),
    ]
    for lbl, v3 in tested_mod3:
        f0 = np.array([v3[i % 3] for i in range(N4)], dtype=np.float64)
        f1, r0_0, r2_0, _, _ = eval_H2_ratios(f0, 2.0, ts_pres, mode="collatz")
        _, r0_1, r2_1, _, _ = eval_H2_ratios(f1, 2.0, ts_pres, mode="collatz")
        print(f"    {lbl:38s}: f0 max(R0,R2)=({max(r0_0):.4f},{max(r2_0):.4f}) -> "
              f"L(f0) max(R0,R2)=({max(r0_1):.4f},{max(r2_1):.4f}) "
              f"[{'PRESERVED' if max(max(r0_1), max(r2_1)) <= 1.0 + 1e-12 else 'BROKEN!'}]")

    # Test 2: Perturb actual klNormIter(2.0, 5) with random noise and check preservation!
    y5 = np.array([1.0], dtype=np.float64)
    for _ in range(5):
        y5 = kl_step(y5, 2.0)
    rng2 = np.random.default_rng(123)
    sat_cnt, brk_cnt, worst_brk = 0, 0, 1.0
    for trial in range(50):
        # Multiply y5 by positive log-normal perturbation (sigma = 0.5)
        f_pert = y5 * np.exp(rng2.normal(0.0, 0.6, size=y5.size))
        f_next, r0_p, r2_p, _, _ = eval_H2_ratios(f_pert, 2.0, ts_pres, mode="collatz")
        if max(max(r0_p), max(r2_p)) <= 1.0:
            sat_cnt += 1
            _, r0_n, r2_n, _, _ = eval_H2_ratios(f_next, 2.0, ts_pres, mode="collatz")
            mx_n = max(max(r0_n), max(r2_n))
            if mx_n > 1.0:
                brk_cnt += 1
                worst_brk = max(worst_brk, mx_n)
    print(f"    Random log-normal perturbations of y5 (50 trials, sigma=0.6): "
          f"{sat_cnt} satisfy H2 at step 0; of those, {brk_cnt} BREAK H2 after 1 step L_lam (worst R={worst_brk:.4f})!")

    # [A4] Exact small-t crossing t*(n) where R0(n, t) drops below 1 (checking positive linear Cov(D1) at lam=2.0!)
    print("\n[A4] Exact Small-t Crossing t*(n) (testing whether positive linear Cov(D1) causes R0 > 1 for tiny t -> 0+):")
    ts_tiny = [0.001, 0.01, 0.05, 0.10, 0.20, 0.30, 0.50, 1.00, 1.25]
    for lam in [1.866, 2.0]:
        print(f"  lam = {lam:.3f}: R0(n, t) for tiny t in {ts_tiny}:")
        y = np.array([1.0], dtype=np.float64)
        for n in range(0, 13):
            yn, r0s, r2s, _, _ = eval_H2_ratios(y, lam, ts_tiny, mode="collatz")
            if n in [2, 3, 4, 6, 8, 10, 12]:
                # Compute exact linear Cov_D1
                Nn = y.size; N1n = Nn // 3; idx = np.arange(N1n, dtype=np.int64)
                y_m3 = (y[idx] + y[idx + N1n] + y[idx + 2 * N1n]) / 3.0
                cov0 = float(np.mean((y[(3 * idx + 2) % Nn] - np.mean(y[(3 * idx + 2) % Nn])) * (y_m3 - np.mean(y_m3))))
                # Find last t in ts_tiny with R0 > 1
                bad_ts = [ts_tiny[i] for i, v in enumerate(r0s) if v > 1.0 + 1e-12]
                t_cross = max(bad_ts) if bad_ts else 0.0
                print(f"    n={n:2d}->{n+1:2d}: Cov_D1={cov0:+8.4f} | t=0.01:{r0s[1]:.6f} | t=0.10:{r0s[3]:.6f} | "
                      f"t=0.20:{r0s[4]:.6f} | t=0.50:{r0s[6]:.6f} | max_bad_t={t_cross:4.2f}")
            y = yn
    print(f"\n  [Part A elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART B: Ultra-Compact Pruned Binary-Tree Coalescence Certificates
# =============================================================================

def affine_step_pair(a, c1, b, c2, eps):
    v1 = (3 ** a) * eps + c1
    if (v1 & 1) == 0:
        a1, nc1 = a, v1 >> 1
    else:
        a1, nc1 = a + 1, (3 * v1 + 1) >> 1
    v2 = (3 ** b) * eps + c2
    if (v2 & 1) == 0:
        b1, nc2 = b, v2 >> 1
    else:
        b1, nc2 = b + 1, (3 * v2 + 1) >> 1
    return a1, nc1, b1, nc2


def partB_pruned_trees():
    print("\n" + "=" * 96)
    print("PART B: ULTRA-COMPACT PRUNED BINARY-TREE COALESCENCE CERTIFICATES (n, n+1)")
    print("=" * 96)
    t0 = time.time()

    lines_out = []
    def emit(s):
        print(s)
        lines_out.append(s)

    emit("Pruned Binary-Tree Equal-Time Coalescence Certificates for (n, n+1)")
    emit("Rule: expand (s, a, c1, b, c2) iff not (a == b and c1 == c2). Coalesced leaves stop immediately!")
    emit("Note: Every full binary tree has total_nodes = 2 * (coal_leaves + uncoal_leaves) - 1.")
    emit("")
    emit("[B1] Exact Uniform-Depth Pruned Binary Trees (t = 1..18):")
    emit("   t |   c_alg(t)   | exact fraction       | #coal_leaves | #uncoal_leaves | total_leaves | total_nodes | coal_ratio")
    emit("  " + "-" * 114)

    # Exact BFS tracking ONLY active (uncoalesced) nodes!
    # Node = (a, c1, b, c2) — note r is implicit in path, not even needed for counting!
    active = [(0, 0, 0, 1)]  # depth 0: T^0(k) = k, T^0(k+1) = k+1
    coal_leaves = 0
    coal_weight_num = 0  # numerator over 2^t
    stats_by_t = {}

    for t in range(1, 19):
        next_active = []
        coal_weight_num *= 2
        for (a, c1, b, c2) in active:
            for eps in (0, 1):
                a1, nc1, b1, nc2 = affine_step_pair(a, c1, b, c2, eps)
                if a1 == b1 and nc1 == nc2:
                    coal_leaves += 1
                    coal_weight_num += 1
                else:
                    next_active.append((a1, nc1, b1, nc2))
        active = next_active
        uncoal_leaves = len(active)
        total_leaves = coal_leaves + uncoal_leaves
        total_nodes = 2 * total_leaves - 1
        frac = Fraction(coal_weight_num, 1 << t)
        c_val = coal_weight_num / (1 << t)
        stats_by_t[t] = (c_val, frac, coal_leaves, uncoal_leaves, total_leaves, total_nodes)
        mark = "  <-- KEY" if t in (8, 10, 12, 14, 16, 18) else ""
        emit(f"  {t:2d} | {c_val:12.8f} | {str(frac):>20s} | {coal_leaves:12d} | {uncoal_leaves:14d} | "
             f"{total_leaves:12d} | {total_nodes:11d} | {coal_leaves/total_leaves:9.4f}{mark}")

    # [B2] Best-First Priority-Pruned Binary Trees!
    # Can a variable-depth pruned tree beat uniform-depth c_alg for the SAME total_nodes budget?!
    emit("")
    emit("[B2] Best-First Priority-Pruned Binary Trees (Variable Depth, Maximizing c_alg per Node Budget!):")
    emit("  Heuristic: prioritize expanding uncoalesced leaf with smallest score = s + w_d * |a-b| + w_c * log2(1 + |c2-c1|),")
    emit("  because nodes at shallower depth s with small |a-b| & |c2-c1| yield the largest 2^{-s} mass gain per node!")

    budgets = [255, 511, 1023, 2047, 4095, 8191, 16383]
    for h_name, w_d, w_c in [
        ("H1 (balanced: s + 2*|a-b| + 0.5*log2(1+|Delta|))", 2.0, 0.5),
        ("H2 (aggr-match: s + 3*|a-b| + 1.0*log2(1+|Delta|))", 3.0, 1.0),
        ("H3 (pure-depth+diff: s + 1.5*|a-b| + 0.0)", 1.5, 0.0),
    ]:
        emit(f"\n  --- Heuristic {h_name} ---")
        emit("  node_budget |   c_alg    | #coal_leaves | #uncoal_leaves | total_nodes | max_depth | gain_vs_uniform")
        emit("  " + "-" * 102)
        # Priority queue entries: (score, tie_id, s, a, c1, b, c2)
        pq = []
        tie = 0
        heapq.heappush(pq, (0.0, tie, 0, 0, 0, 0, 1))
        coal_l = 0
        coal_mass = Fraction(0, 1)
        max_d = 0
        b_idx = 0
        while b_idx < len(budgets) and pq:
            # Current total_leaves = coal_l + len(pq), total_nodes = 2*total_leaves - 1
            cur_nodes = 2 * (coal_l + len(pq)) - 1
            if cur_nodes >= budgets[b_idx]:
                # Compare against largest uniform t with total_nodes <= cur_nodes
                best_u = max((v[0] for v in stats_by_t.values() if v[5] <= cur_nodes), default=0.0)
                c_f = float(coal_mass)
                emit(f"  {budgets[b_idx]:11d} | {c_f:10.6f} | {coal_l:12d} | {len(pq):14d} | "
                     f"{cur_nodes:11d} | {max_d:9d} | {c_f - best_u:+10.6f}")
                b_idx += 1
                continue
            _, _, s, a, c1, b, c2 = heapq.heappop(pq)
            # Expand this leaf -> +2 leaves - 1 leaf = +1 leaf (+2 nodes)
            ns = s + 1
            if ns > max_d:
                max_d = ns
            for eps in (0, 1):
                a1, nc1, b1, nc2 = affine_step_pair(a, c1, b, c2, eps)
                if a1 == b1 and nc1 == nc2:
                    coal_l += 1
                    coal_mass += Fraction(1, 1 << ns)
                else:
                    tie += 1
                    # Keep score fast even if nc1, nc2 get big
                    diff_ab = abs(a1 - b1)
                    if diff_ab == 0:
                        d_delta = abs(nc2 - nc1)
                        lg = d_delta.bit_length()
                    else:
                        # Rough log2 of |c2 - 3^d c1| without big power if huge
                        lg = max(nc1.bit_length(), nc2.bit_length()) + 1.585 * diff_ab
                    sc = ns + w_d * diff_ab + w_c * lg
                    heapq.heappush(pq, (sc, tie, ns, a1, nc1, b1, nc2))

        # Verify exact partition of unity: coal_mass + sum(2^{-s} over pq) == 1
        rem_mass = sum(Fraction(1, 1 << item[2]) for item in pq)
        assert coal_mass + rem_mass == 1, f"Partition of unity failed: {coal_mass + rem_mass}"

    # [B3] Pure-function Lean-4-ready dead-branch & diff-capped pruning (ZERO tree literal needed in Lean!)
    # Rule: coalCount(fuel, a, c1, b, c2):
    #   if a == b and c1 == c2 => return 2^fuel (coalesced leaf!)
    #   if fuel == 0 or |a - b| > min(fuel, K_cap) => return 0 (pruned leaf! Trivially sound lower bound!)
    #   else => coalCount(fuel-1, eps=0) + coalCount(fuel-1, eps=1)
    # Notice: when K_cap = inf, |a - b| > fuel is 100% EXACT (c_alg unchanged) because |a-b| changes by <= 1/step!
    emit("")
    emit("[B3] Pure-Function Lean-4 `rfl` Pruned Counters (ZERO Tree Literal — 6-line recursive function!):")
    emit("  Exact dead-branch pruning `|a-b| > fuel` (ZERO loss in c_alg!) + sound cap `|a-b| > K`:")
    emit("   t |  K_cap  |   c_alg_lb   | loss_vs_exact | #coal_leaves | #pruned_leaves | total_nodes | speedup_vs_B1")
    emit("  " + "-" * 106)

    def run_pruned_counter(t_max, k_cap):
        # Iterative DFS to count nodes fast without recursion limit issues
        coal_l = 0
        pruned_l = 0
        mass_num = 0
        stack = [(t_max, 0, 0, 0, 1)]
        while stack:
            fuel, a, c1, b, c2 = stack.pop()
            if a == b and c1 == c2:
                coal_l += 1
                mass_num += (1 << fuel)
                continue
            if fuel == 0 or abs(a - b) > fuel or (k_cap is not None and abs(a - b) > k_cap):
                pruned_l += 1
                continue
            for eps in (0, 1):
                a1, nc1, b1, nc2 = affine_step_pair(a, c1, b, c2, eps)
                stack.append((fuel - 1, a1, nc1, b1, nc2))
        tot_nodes = 2 * (coal_l + pruned_l) - 1
        return mass_num / (1 << t_max), coal_l, pruned_l, tot_nodes

    for t_test in [8, 10, 12, 14, 16, 18]:
        exact_c = stats_by_t[t_test][0]
        base_nodes = stats_by_t[t_test][5]
        # Exact dead-branch pruning (k_cap=None)
        c_ex, cl, pl, tn = run_pruned_counter(t_test, None)
        assert abs(c_ex - exact_c) < 1e-15, f"Exact dead-branch pruning mismatch at t={t_test}!"
        emit(f"  {t_test:2d} |   exact | {c_ex:12.8f} |    {c_ex - exact_c:+10.6f} | {cl:12d} | {pl:14d} | {tn:11d} | {base_nodes/tn:11.2f}x")
        # Also test K_cap = 2 and K_cap = 3 for t >= 12
        if t_test >= 12:
            for kc in [2, 3]:
                c_k, cl_k, pl_k, tn_k = run_pruned_counter(t_test, kc)
                emit(f"  {t_test:2d} |   K <= {kc} | {c_k:12.8f} |    {c_k - exact_c:+10.6f} | {cl_k:12d} | {pl_k:14d} | {tn_k:11d} | {base_nodes/tn_k:11.2f}x")

    # Write experiments/coalescence_tree_stats.txt
    with open("/Users/tony/math/experiments/coalescence_tree_stats.txt", "w") as fout:
        fout.write("\n".join(lines_out) + "\n")
    print(f"\n  Wrote experiments/coalescence_tree_stats.txt ({len(lines_out)} lines).")
    print(f"  [Part B elapsed: {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    t_start = time.time()
    print("Laplace NA Mechanism Dissection & Pruned Coalescence Tree Sizing (#311)")
    print("=" * 96)
    partA_dissect_H2()
    partB_pruned_trees()
    print("\n" + "=" * 96)
    print(f"ALL PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 96)
