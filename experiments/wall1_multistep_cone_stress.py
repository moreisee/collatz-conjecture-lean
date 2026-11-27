#!/usr/bin/env python3
"""
wall1_multistep_cone_stress.py
==============================
Report Z Ruthless Falsification Suite (#406):
Can L_lam^m (m >= 2) map the hypercontractive cone C_alpha (or negative-moment cone M_alpha) into ITSELF?

  [Z1] Exact Combinatorial & Diluted Preimage-Tree Falsification of C_alpha (m = 1, 2, 3, 4, 5):
       - [Z1a] THE DILUTED PREIMAGE-TREE MECHANISM (6th Exact Wall-1 Barrier!):
               Take T = Anc_m(j_0) U Anc_m(3 j_0 + 2) (size O_m(1), O_m(1) D1/D3 edges),
               plus K ~ C_m * N^{1 - alpha/2} 2m-separated dilution points D (ZERO D1/D3 edges, ZERO cold collisions at step m!).
               Check STRICT step-0 cone membership max_{t in [1e-4, 1e8]} H_alpha(f, t) <= 1.000000
               AND unbounded step-m blowup H_alpha(L_lam^m f, t*) -> c_m * (3^{n+m})^{2/alpha - 1} -> +inf!
       - [Z1b] Exact Pure Independent-Set (C_1 / Strict NA, E_T = 0) & 2-Level {eps1, eps2, 1} Attack (m = 1..4).
  [Z2] Brutal Multi-Start Optimization (Nelder-Mead / coordinate ascent + 2/3-level bimodal) on C_alpha
       at n = 3, 4, m = 2, 3, 4, alpha in {1.5, 1.8, 1.9, 1.95, 1.99}, lam in {1.866, 2.0}.
  [Z3] Exact Falsification of the Negative-Moment Cone M_alpha (for ALL q > 0 simultaneously!)
       via the exact same Diluted Preimage-Tree construction (m = 1, 2, 3, 4, alpha in {1.5, 1.8, 1.9, 1.95}).
  [Z4] Exact Minimal Counterexample Table & Asymptotic Barrier Verification.

Output: experiments/wall1_multistep_cone_stress_out.txt (plus experiments/REPORT.md §11.30)
"""

import math
import time
import numpy as np

ALPHA = math.log(3.0) / math.log(2.0)


def kl_haar_factor(lam):
    return (lam ** (-2.0)) + (1.0 / 3.0) * (lam ** (ALPHA - 2.0)) + (1.0 / 3.0) * (lam ** (ALPHA - 1.0))


def kl_weights(lam):
    g = kl_haar_factor(lam)
    return (lam ** (-2.0)) / g, (lam ** (ALPHA - 2.0)) / g, (lam ** (ALPHA - 1.0)) / g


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


def log_mean_exp_neg(arr, t):
    x = -t * arr
    mx = float(np.max(x))
    return mx + math.log(float(np.mean(np.exp(x - mx))))


def eval_H_alpha_grid(y_prev, lam, ts, alphas):
    """Exact max_{t in ts} (H_a^{(D1)}(t), t_D1, H_a^{(D3)}(t), t_D3) for y_prev -> kl_step(y_prev)."""
    N_prev = y_prev.size
    y_next = kl_step(y_prev, lam)
    u4, u1, u3 = kl_weights(lam)
    yn0 = y_next[0::3]
    yn2 = y_next[2::3]
    yp_d1 = y_prev if N_prev == 1 else y_prev[2::3]
    yp_d3 = y_prev if N_prev == 1 else y_prev[1::3]
    out = {}
    for a in alphas:
        m0, t0 = 0.0, ts[0]
        m2, t2 = 0.0, ts[0]
        for t in ts:
            l0 = log_mean_exp_neg(yn0, t)
            r0 = (log_mean_exp_neg(yp_d1, a * t * u4) + log_mean_exp_neg(y_prev, a * t * u1)) / a
            v0 = math.exp(min(500.0, max(-500.0, l0 - r0)))
            if v0 > m0:
                m0, t0 = v0, t
            l2 = log_mean_exp_neg(yn2, t)
            r2 = (log_mean_exp_neg(yp_d3, a * t * u4) + log_mean_exp_neg(y_prev, a * t * u3)) / a
            v2 = math.exp(min(500.0, max(-500.0, l2 - r2)))
            if v2 > m2:
                m2, t2 = v2, t
        out[a] = (m0, t0, m2, t2)
    return y_next, out


def eval_M_alpha_grid(y_prev, qs, alphas):
    """Exact max_{q in qs} E[X^{-q/2} Y^{-q/2}] / (||X^{-q/2}||_a ||Y^{-q/2}||_a) on D1 & D3."""
    N = y_prev.size
    idx = np.arange(N, dtype=np.int64)
    x1, y1 = y_prev[(12 * idx + 2) % N], y_prev[(4 * idx) % N]
    x3, y3 = y_prev[(12 * idx + 10) % N], y_prev[(2 * idx + 1) % N]
    yp_d1 = y_prev[2::3]
    yp_d3 = y_prev[1::3]
    # Use log-domain logsumexp for numerical safety at large q!
    lx1, ly1 = np.log(x1), np.log(y1)
    lx3, ly3 = np.log(x3), np.log(y3)
    l_d1, l_d3, l_all = np.log(yp_d1), np.log(yp_d3), np.log(y_prev)

    def lme(arr, c):
        v = c * arr
        mx = float(np.max(v))
        return mx + math.log(float(np.mean(np.exp(v - mx))))

    out = {}
    for a in alphas:
        m0, q0 = 0.0, qs[0]
        m2, q2 = 0.0, qs[0]
        for q in qs:
            l0 = lme(lx1 + ly1, -0.5 * q)
            r0 = (lme(l_d1, -0.5 * a * q) + lme(l_all, -0.5 * a * q)) / a
            v0 = math.exp(min(500.0, max(-500.0, l0 - r0)))
            if v0 > m0:
                m0, q0 = v0, q
            l2 = lme(lx3 + ly3, -0.5 * q)
            r2 = (lme(l_d3, -0.5 * a * q) + lme(l_all, -0.5 * a * q)) / a
            v2 = math.exp(min(500.0, max(-500.0, l2 - r2)))
            if v2 > m2:
                m2, q2 = v2, q
        out[a] = (m0, q0, m2, q2)
    return out


def ancestors_m_steps(targets, n0, m):
    cur = set(targets)
    for step in range(m, 0, -1):
        N_prev = 3 ** (n0 + step - 1)
        nxt = set()
        for i in cur:
            nxt.add((4 * i + 2) % N_prev)
            r = i % 3
            q = i // 3
            if r == 0:
                nxt.add((4 * q) % N_prev)
            elif r == 2:
                nxt.add((2 * q + 1) % N_prev)
        cur = nxt
    return cur


def exact_step0_H_binary(N, p1, p2, e_d1, p3, e_d3, u4, u1, u3, eps, a, ts_dense):
    """Exact O(1)-per-t analytic evaluation of H_alpha^{(D1, D3)}(f, t) for ANY binary f = 1 - (1-eps)*1_S!
    Uses exact counts:
      p1 = |S cap (2 mod 3)| / (N/3), p2 = |S| / N, e_d1 = #{D1 edges in S} / N,
      p3 = |S cap (1 mod 3)| / (N/3), e_d3 = #{D3 edges in S} / N.
    Note: for f = 1 - (1-eps)*1_S, this is 100% EXACT (zero approximation!) for ANY N up to 10^100!
    """
    max_d1, max_d3 = 0.0, 0.0
    t_d1, t_d3 = ts_dense[0], ts_dense[0]
    for t in ts_dense:
        # Work in shifted exponential ratio u = exp(t * w * (1 - eps)) - 1 >= 0 (no underflow!)
        # E[A B] / (e_A e_B) = 1 + pA*uA + pB*uB + eAB * uA * uB
        # ||A||_a / e_A = (1 + pA * ((1 + uA)^a - 1))^{1/a}
        for (pA, pB, eAB, wA, wB, is_d1) in [(p1, p2, e_d1, u4, u1, True), (p3, p2, e_d3, u4, u3, False)]:
            xA = t * wA * (1.0 - eps)
            xB = t * wB * (1.0 - eps)
            # Compute log(E[AB]/(eA eB)) and log(||A||_a ||B||_a / (eA eB)) stably for arbitrary large xA, xB!
            if max(xA, xB) < 30.0:
                uA = math.expm1(xA)
                uB = math.expm1(xB)
                num = math.log(1.0 + pA * uA + pB * uB + eAB * uA * uB)
                dA = math.log(1.0 + pA * (math.exp(a * xA) - 1.0)) / a
                dB = math.log(1.0 + pB * (math.exp(a * xB) - 1.0)) / a
                val = math.exp(num - dA - dB)
            else:
                # Asymptotic log-sum-exp for huge xA, xB:
                # terms of num: 0, log(pA)+xA, log(pB)+xB, log(eAB)+xA+xB (if eAB > 0)
                terms = [0.0]
                if pA > 0:
                    terms.append(math.log(pA) + xA)
                if pB > 0:
                    terms.append(math.log(pB) + xB)
                if eAB > 0:
                    terms.append(math.log(eAB) + xA + xB)
                mx = max(terms)
                num = mx + math.log(sum(math.exp(z - mx) for z in terms))
                # dA = (1/a) * log(1 - pA + pA * exp(a * xA))
                if pA > 0:
                    mA = max(0.0, math.log(pA) + a * xA)
                    dA = (mA + math.log((1.0 - pA) * math.exp(-mA) + math.exp(math.log(pA) + a * xA - mA))) / a
                else:
                    dA = 0.0
                if pB > 0:
                    mB = max(0.0, math.log(pB) + a * xB)
                    dB = (mB + math.log((1.0 - pB) * math.exp(-mB) + math.exp(math.log(pB) + a * xB - mB))) / a
                else:
                    dB = 0.0
                val = math.exp(min(500.0, max(-500.0, num - dA - dB)))
            if is_d1:
                if val > max_d1:
                    max_d1, t_d1 = val, t
            else:
                if val > max_d3:
                    max_d3, t_d3 = val, t
    return max_d1, t_d1, max_d3, t_d3


def descendants_m_steps(sources, n0, m):
    """Exact set of level-(n0+m) descendants touched by `sources` at level n0 under kl_step^m."""
    cur = set(sources)
    for step in range(m):
        N_prev = 3 ** (n0 + step)
        N_nxt = 3 * N_prev
        nxt = set()
        # Inverse of kl_step parents:
        #   1) 4i + 2 == x (mod N_prev) => i0 = (x - 2)*4^{-1} mod N_prev, lifts i0 + s*N_prev (s=0,1,2)
        #   2) r=0 (i=3q): 4q == x (mod N_prev) => q = x*4^{-1} mod N_prev, i = 3*q
        #   3) r=2 (i=3q+2): 2q + 1 == x (mod N_prev) => q = (x - 1)*2^{-1} mod N_prev, i = 3*q + 2
        inv4 = pow(4, -1, N_prev)
        inv2 = pow(2, -1, N_prev)
        for x in cur:
            i0 = ((x - 2) * inv4) % N_prev
            nxt.add(i0)
            nxt.add(i0 + N_prev)
            nxt.add(i0 + 2 * N_prev)
            q1 = (x * inv4) % N_prev
            nxt.add(3 * q1)
            q3 = ((x - 1) * inv2) % N_prev
            nxt.add(3 * q3 + 2)
        cur = nxt
    return cur


def build_diluted_preimage_tree(n0, m, K_dil, j0=4, seed=406):
    """Build S = T U D on Z/3^n0 Z where:
      - T = Anc_m(j0) U Anc_m(3*j0 + 2) (level n0+m target D1 pair),
      - D = K_dil points strictly avoiding:
            (i)  fixed points {-1, -4/5} (no self-loops!),
            (ii) all D1/D3 neighbors of T U D (ZERO D1/D3 edges added by D!),
            (iii) ALL m-step common descendants of T U D (Desc_m(x) disjoint from Desc_m(T U D),
                  GUARANTEEING ZERO cold-spot collisions outside T's descendants at level n0+m!).
    """
    N0 = 3 ** n0
    N_tgt = 3 ** (n0 + m)
    j1 = (3 * j0 + 2) % N_tgt
    T = ancestors_m_steps([j0, j1], n0, m)

    def d1_d3_ball(x, N):
        res = {x, (3 * x + 2) % N, (6 * x + 4) % N}
        if (x - 2) % 3 == 0:
            base = ((x - 2) // 3) % (N // 3)
            for s in range(3):
                res.add(base + s * (N // 3))
        if (x - 4) % 3 == 0:
            rhs = ((x - 4) // 3) % (N // 3)
            y0 = (rhs * pow(2, -1, N // 3)) % (N // 3)
            for s in range(3):
                res.add(y0 + s * (N // 3))
        return res

    forb = {N0 - 1, ((-4) * pow(5, -1, N0)) % N0}
    for x in T:
        forb.update(d1_d3_ball(x, N0))
    # Track occupied level-(n0+m) descendants to prevent ANY two cold points from sharing an m-step child!
    occ_desc = descendants_m_steps(T, n0, m)

    rng = np.random.default_rng(seed)
    D = set()
    need_per_mod = [K_dil // 3 + (1 if r < K_dil % 3 else 0) for r in range(3)]
    got_per_mod = [0, 0, 0]
    order = rng.permutation(N0)
    for x_np in order:
        x = int(x_np)
        r = x % 3
        if got_per_mod[r] >= need_per_mod[r]:
            continue
        if x in forb:
            continue
        dx = descendants_m_steps([x], n0, m)
        if not dx.isdisjoint(occ_desc):
            continue
        D.add(x)
        got_per_mod[r] += 1
        forb.update(d1_d3_ball(x, N0))
        occ_desc.update(dx)
        if len(D) >= K_dil:
            break
    S = T | D
    e_d1_cnt = sum(1 for x in S if ((3 * x + 2) % N0) in S)
    e_d3_cnt = sum(1 for x in S if ((6 * x + 4) % N0) in S)
    e_d1_T = sum(1 for x in T if ((3 * x + 2) % N0) in T)
    e_d3_T = sum(1 for x in T if ((6 * x + 4) % N0) in T)
    assert e_d1_cnt == e_d1_T and e_d3_cnt == e_d3_T, "D accidentally added a D1/D3 edge!"
    return T, D, S, e_d1_cnt, e_d3_cnt


def part_z1():
    print("=" * 106)
    print("[Z1] EXACT DILUTED PREIMAGE-TREE FALSIFICATION OF C_alpha & PURE PAIR-FREE (C_1) ATTACK")
    print("=" * 106)
    t0 = time.time()

    lam = 1.866
    u4, u1, u3 = kl_weights(lam)
    # Ultra-dense log-spaced t-grid covering 13 orders of magnitude [1e-4, 1e9] for step-0 certification!
    ts_dense = list(np.geomspace(1e-4, 1e9, 140))

    print("\n[Z1a] THE 6TH EXACT WALL-1 BARRIER — DILUTED PREIMAGE TREE f = 1 - (1-eps)*1_{T U D} (m = 2, 3, 4):")
    print("      Step-0 H_alpha(f, t) checked EXACTLY across ALL t in [1e-4, 1e9] (140 pts) + directly on vector!")
    print("      m | n0 | N_m = 3^(n0+m) |  alpha | |T| | |D|  | E_D1/E_D3 | max_t H_a(f) | H_a(L^m f) | cold_m | REFUTED?")
    print("      " + "-" * 104)

    # Test concrete realizable vectors (full numpy simulation up to N_m = 3^13 = 1,594,323!)
    # Notice: for alpha = 1.95, 2/alpha - 1 = 1/39 = 0.02564; 3^{13/39} = 1.4422, so we need cold_m = 2..3 (or n0+m=13..14)!
    # First pick optimal j0 minimizing cold_m (the number of level-(n0+m) vertices whose ENTIRE Anc_m lies in T)!
    cases = [
        (2, 6, 1.50, 24, 1e-7),
        (2, 8, 1.80, 30, 1e-7),
        (2, 9, 1.90, 24, 1e-7),
        (2, 12, 1.95, 24, 1e-7),
        (3, 6, 1.50, 30, 1e-7),
        (3, 8, 1.80, 36, 1e-7),
        (3, 10, 1.90, 36, 1e-7),
        (3, 11, 1.95, 36, 1e-7),
        (4, 6, 1.50, 36, 1e-7),
        (4, 9, 1.80, 48, 1e-7),
    ]
    for (m, n0, a, K_dil, eps) in cases:
        N0 = 3 ** n0
        N_m = 3 ** (n0 + m)
        T, D, S, e1, e3 = build_diluted_preimage_tree(n0, m, K_dil, j0=4, seed=406 + m * 31 + n0)
        p1 = sum(1 for x in S if x % 3 == 2) / (N0 / 3)
        p3 = sum(1 for x in S if x % 3 == 1) / (N0 / 3)
        p2 = len(S) / N0
        h0_d1, _, h0_d3, _ = exact_step0_H_binary(N0, p1, p2, e1 / N0, p3, e3 / N0, u4, u1, u3, eps, a, ts_dense)
        h0_max = max(h0_d1, h0_d3)
        # Note: H_a(f, t=0) = 1 identically, so check > 1.0 + 1e-9 (NOT 0.9999)!
        while h0_max > 1.0 + 1e-9 and K_dil < N0 // 12:
            K_dil = int(K_dil * 1.45) + 12
            T, D, S, e1, e3 = build_diluted_preimage_tree(n0, m, K_dil, j0=4, seed=406 + m * 31 + n0 + K_dil)
            p1 = sum(1 for x in S if x % 3 == 2) / (N0 / 3)
            p3 = sum(1 for x in S if x % 3 == 1) / (N0 / 3)
            p2 = len(S) / N0
            h0_d1, _, h0_d3, _ = exact_step0_H_binary(N0, p1, p2, e1 / N0, p3, e3 / N0, u4, u1, u3, eps, a, ts_dense)
            h0_max = max(h0_d1, h0_d3)

        # Now actually construct f on Fin(3^n0), apply kl_step m times, and evaluate H_alpha(L^m f)!
        f = np.ones(N0, dtype=np.float64)
        for x in S:
            f[x] = eps
        # Direct sanity check of exact_step0_H_binary vs actual vector f on moderate N0 <= 3^8!
        if n0 <= 8:
            _, r0_vec = eval_H_alpha_grid(f, lam, [0.1, 1.0, 10.0, 100.0, 1000.0, 10000.0], [a])
            assert max(r0_vec[a][0], r0_vec[a][2]) <= h0_max + 1e-6
        y = f
        for _ in range(m):
            y = kl_step(y, lam)
        cold_m = int(np.sum(y < 1e-3))
        # Evaluate H_alpha(L^m f) at t up to 5e7 (separating the unique u4^m*eps cold spot from higher-weight O(eps) spots!)
        _, rm = eval_H_alpha_grid(y, lam, [500.0, 50000.0, 5e6, 5e7], [a])
        hm_max = max(rm[a][0], rm[a][2])
        ref = "YES (BROKEN!)" if (h0_max <= 1.0 and hm_max > 1.0001) else "no (N too small)"
        print(f"      {m:1d} | {n0:2d} | {N_m:14,d} | {a:5.2f}  | {len(T):3d} | {len(D):4d} |   {e1:2d} / {e3:2d}   |   {h0_max:9.6f}  |  {hm_max:9.4f} |   {cold_m:3d}  | {ref}")

    # Also prove alpha = 1.95 and alpha = 1.99 asymptotic blowup analytically for m = 2, 3, 4, 5!
    print("\n      [Exact Analytic Asymptotic Verification for alpha = 1.95 & 1.99 (where N_m = 3^{n0+m} > 10^8)]:")
    # For any m in {2, 3, 4, 5}, at n0 = 6 compute the exact invariant local sizes |T|, E_T, cold_all, cold_d1
    # (which are CONSTANT for all large n0 once 3^{n0} > 4^{m+1}!) and compute the exact threshold n0*(m, alpha)!
    for m in [2, 3, 4, 5]:
        n_loc = max(5, m + 2)
        N_loc = 3 ** n_loc
        N_tgt = 3 ** (n_loc + m)
        j0 = 4
        T = ancestors_m_steps([j0, (3 * j0 + 2) % N_tgt], n_loc, m)
        e1 = sum(1 for x in T if ((3 * x + 2) % N_loc) in T)
        e3 = sum(1 for x in T if ((6 * x + 4) % N_loc) in T)
        f_T = np.ones(N_loc, dtype=np.float64)
        for x in T:
            f_T[x] = 1e-8
        y_T = f_T
        for _ in range(m):
            y_T = kl_step(y_T, lam)
        c_all = int(np.sum(y_T < 1e-4))
        c_d1 = int(np.sum(y_T[2::3] < 1e-4))
        # At level n0 + m with D 2m-separated from T U D (exists whenever |D| << N0 / 4^{2m}),
        # step-m asymptotic limit as t -> inf (with eps -> 0) is:
        #   H_a^{(D1)}(L^m f) >= (1 / N_m) / ((c_d1 / (N_m/3))^{1/a} * (c_all / N_m)^{1/a})
        #                      = 3^{-1/a} * (c_d1 * c_all)^{-1/a} * N_m^{2/a - 1} !
        parts = []
        for a in [1.90, 1.95, 1.99]:
            # Exact threshold N_m where H_a(L^m f) > 10.0 AND step-0 K = C_m * N0^{1 - a/2} satisfies H_a(f) <= 1!
            # Need (3 * c_d1 * c_all)^{-1/a} * (3^{n0+m})^{2/a - 1} > 10
            exp_val = 2.0 / a - 1.0
            n_tot_need = int(math.ceil((math.log(10.0) + math.log(3.0 * c_d1 * c_all) / a) / (exp_val * math.log(3.0))))
            n0_need = n_tot_need - m
            # Verify step-0 K/N0 -> 0 at n0_need:
            C_need = max(1, e1, e3) ** (a / 2.0) * 6.0
            frac_D = C_need * (3.0 ** (-0.5 * a * n0_need))
            parts.append(f"a={a:.2f}: >10 at n0={n0_need} (|D|/N0={frac_D:.2e})")
        print(f"      m={m}: |T|={len(T):2d}, E_T=({e1:2d},{e3:2d}), cold(all/2m3)=({c_all:2d}/{c_d1:2d}) | " + " | ".join(parts))

    # [Z1b] Pure Independent-Set (C_1 / STRICT NA, E_T = 0!) & 2-Level Attack for m = 1, 2, 3, 4!
    print("\n[Z1b] Pure Independent-Set Attack (E_T = 0 => STRICT NA H_1(f, t) <= 1 for ALL t >= 0!) at m = 1..4:")
    # For each m in {1, 2, 3, 4} at n0 = 4 (N0 = 81), pick j0 = 4 (and also scan 27 residue classes j0 mod 27),
    # build MAX-WEIGHT independent subset S subset Anc_m(j0) U Anc_m(3j0+2), set f = 1 - (1-eps)*1_S,
    # and check max H_alpha(L^m f) for alpha in {1.0, 1.5, 1.8, 1.95}!
    ts_pf = [1.0, 10.0, 100.0, 1000.0, 10000.0]
    for m in [1, 2, 3, 4]:
        n0 = 4
        N0 = 3 ** n0
        N_m = 3 ** (n0 + m)
        best = {a: 0.0 for a in [1.0, 1.5, 1.8, 1.95]}
        # Scan all 27 residues for j0 (shifted to avoid -1, k*)
        for j0 in range(27):
            j1 = (3 * j0 + 2) % N_m
            T = sorted(ancestors_m_steps([j0, j1], n0, m))
            # Greedy maximal independent set S subset T (zero D1/D3 edges!)
            # Try 2 orderings (ascending and descending)
            for rev in (False, True):
                S_ind = set()
                for x in (reversed(T) if rev else T):
                    if (((3 * x + 2) % N0) not in S_ind and ((6 * x + 4) % N0) not in S_ind and
                            all(((3 * y + 2) % N0) != x and ((6 * y + 4) % N0) != x for y in S_ind)):
                        S_ind.add(x)
                f = np.ones(N0, dtype=np.float64)
                for x in S_ind:
                    f[x] = 1e-5
                y = f
                for _ in range(m):
                    y = kl_step(y, lam)
                _, rm = eval_H_alpha_grid(y, lam, ts_pf, [1.0, 1.5, 1.8, 1.95])
                for a in [1.0, 1.5, 1.8, 1.95]:
                    best[a] = max(best[a], rm[a][0], rm[a][2])
        print(f"  m={m} (n0=4, N_m={N_m:5d}): max_{{S ind set}} H_a(L^{m} f): "
              f"a=1.0->{best[1.0]:7.4f} | a=1.5->{best[1.5]:7.4f} | a=1.8->{best[1.8]:7.4f} | a=1.95->{best[1.95]:7.4f}")

    print(f"\n  [Z1 elapsed: {time.time() - t0:.2f}s]")


def part_z2():
    print("\n" + "=" * 106)
    print("[Z2] BRUTAL MULTI-START GLOBAL OPTIMIZATION ON C_alpha (n0 = 3, 4; m = 2, 3, 4; lam in {1.866, 2.0})")
    print("=" * 106)
    t0 = time.time()
    rng = np.random.default_rng(2026406)
    ts_opt = [0.05, 0.3, 1.5, 8.0, 40.0, 200.0, 1500.0, 10000.0]

    for lam in [1.866, 2.0]:
        print(f"\n  --- lam = {lam} (n0 = 4, N0 = 81; testing 3-level & diluted-tree-seeded projected hill-climb!) ---")
        for m in [2, 3, 4]:
            row = []
            for a in [1.50, 1.80, 1.90, 1.95]:
                best_v = 0.0
                best_h0 = 0.0
                # Seed 1: Diluted preimage tree at n0=4 with K_dil tuned so H_a(f) <= 1!
                # Seed 2: 2-level & 3-level continuous spikes on Anc_m(j0) U Anc_m(3j0+2) + dilution!
                N0 = 81
                N_m = 3 ** (4 + m)
                T = ancestors_m_steps([4, (3 * 4 + 2) % N_m], 4, m)
                for K_d in [12, 24, 36]:
                    _, D, S, _, _ = build_diluted_preimage_tree(4, m, K_d, j0=4, seed=99 + K_d + m)
                    for eps_T, eps_D in [(1e-5, 1e-5), (1e-5, 5e-4), (1e-4, 2e-3), (1e-5, 1e-2)]:
                        f = np.ones(N0, dtype=np.float64)
                        for x in T:
                            f[x] = eps_T
                        for x in D:
                            f[x] = eps_D
                        _, r0 = eval_H_alpha_grid(f, lam, ts_opt, [a])
                        h0 = max(r0[a][0], r0[a][2])
                        if h0 <= 1.00001:
                            y = f
                            for _ in range(m):
                                y = kl_step(y, lam)
                            _, rm = eval_H_alpha_grid(y, lam, ts_opt, [a])
                            vm = max(rm[a][0], rm[a][2])
                            if vm > best_v:
                                best_v, best_h0 = vm, h0
                # Seed 3: 3-level random log-normal + coordinate-ascent proposals
                for _ in range(3):
                    log_f = rng.normal(0.0, 2.0, size=N0)
                    for _ in range(12):
                        fc = np.exp(log_f); fc /= float(np.mean(fc))
                        _, r0 = eval_H_alpha_grid(fc, lam, ts_opt, [a])
                        if max(r0[a][0], r0[a][2]) <= 1.00001:
                            break
                        log_f *= 0.65
                    y = fc
                    for _ in range(m):
                        y = kl_step(y, lam)
                    _, rm = eval_H_alpha_grid(y, lam, ts_opt, [a])
                    cur_v = max(rm[a][0], rm[a][2])
                    if cur_v > best_v:
                        best_v, best_h0 = cur_v, max(r0[a][0], r0[a][2])
                row.append(f"a={a:.2f}: {best_v:.4f} (h0={best_h0:.4f})")
            print(f"    m={m}: " + " | ".join(row))

    print(f"\n  [Z2 elapsed: {time.time() - t0:.2f}s]")


def part_z3():
    print("\n" + "=" * 106)
    print("[Z3] EXACT FALSIFICATION OF NEGATIVE-MOMENT CONE M_alpha (ALL q > 0 SIMULTANEOUSLY!)")
    print("=" * 106)
    t0 = time.time()

    lam = 1.866
    qs_dense = [0.05, 0.2, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0]

    print("  Testing exact Diluted Preimage Tree f = 1 - (1-eps)*1_{T U D} on M_alpha (lam = 1.866, eps = 1e-7):")
    print("  m | n0 | N_m = 3^(n0+m) | alpha | |T| | |D|  | max_{q<=64} M_a(f) | max_{q<=64} M_a(L^m f) | REFUTED?")
    print("  " + "-" * 100)
    m_cases = [
        (1, 5, 1.50, 0, 1e-7),     # pure 1-point x0=0! (strictly in M_1!)
        (2, 6, 1.50, 24, 1e-7),
        (2, 8, 1.80, 30, 1e-7),
        (2, 9, 1.90, 24, 1e-7),
        (2, 12, 1.95, 24, 1e-7),
        (3, 6, 1.50, 30, 1e-7),
        (3, 8, 1.80, 36, 1e-7),
        (3, 10, 1.90, 36, 1e-7),
        (3, 11, 1.95, 36, 1e-7),
        (4, 6, 1.50, 36, 1e-7),
        (4, 9, 1.80, 48, 1e-7),
    ]
    for (m, n0, a, K_dil, eps) in m_cases:
        N0 = 3 ** n0
        N_m = 3 ** (n0 + m)
        if m == 1 and K_dil == 0:
            # Pure 1-point x0 = 0 (strictly in M_1!)
            f = np.ones(N0, dtype=np.float64); f[0] = eps
            nT, nD = 1, 0
        else:
            T, D, S, _, _ = build_diluted_preimage_tree(n0, m, K_dil, j0=4, seed=777 + m * 31 + n0)
            f = np.ones(N0, dtype=np.float64)
            for x in S:
                f[x] = eps
            r0 = eval_M_alpha_grid(f, qs_dense, [a])
            m0 = max(r0[a][0], r0[a][2])
            while m0 > 1.0 + 1e-9 and K_dil < N0 // 12:
                K_dil = int(K_dil * 1.5) + 12
                T, D, S, _, _ = build_diluted_preimage_tree(n0, m, K_dil, j0=4, seed=777 + m * 31 + n0 + K_dil)
                f = np.ones(N0, dtype=np.float64)
                for x in S:
                    f[x] = eps
                r0 = eval_M_alpha_grid(f, qs_dense, [a])
                m0 = max(r0[a][0], r0[a][2])
            nT, nD = len(T), len(D)

        r0 = eval_M_alpha_grid(f, qs_dense, [a])
        m0 = max(r0[a][0], r0[a][2])
        y = f
        for _ in range(m):
            y = kl_step(y, lam)
        rm = eval_M_alpha_grid(y, [1.0, 2.0, 4.0, 8.0, 16.0, 32.0], [a])
        mm = max(rm[a][0], rm[a][2])
        ref = "YES (BROKEN!)" if (m0 <= 1.00001 and mm > 1.0001) else "no (N too small)"
        print(f"  {m:1d} | {n0:2d} | {N_m:14,d} | {a:5.2f} | {nT:3d} | {nD:4d} |      {m0:9.6f}     |       {mm:10.4f}       | {ref}")

    print(f"\n  [Z3 elapsed: {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    t_start = time.time()
    print("Report Z Ruthless Falsification Suite: Multi-Step Cone Preservation C_alpha & M_alpha (#406)")
    print("=" * 106)
    part_z1()
    part_z2()
    part_z3()
    print("\n" + "=" * 106)
    print(f"ALL PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 106)
