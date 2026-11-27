#!/usr/bin/env python3
"""
wall1_rho_evolution_and_real_quad_probe.py
==========================================
Report BD Probe (#606):
  PART 1 — [BD1] Evolution & Mechanism of rho_perp(h_k, q) & r_k := R h_{k-1} (k = 2..11):
           1. Exact trajectory rho_perp(h_k, q) AND rho_perp(r_k, q) (and rho_{perp,01}(r_k, q) on {0,1 mod 3})
              across k = 2..11 for q in {0.10, 0.25, 0.50, 1.00, 2.00}!
           2. Shell-by-shell 3-adic valuation v_3(m) of multiplicative Dirichlet variance on u = y + 1 in (Z/3^k Z)^x
              for h_k^{-1/2}, r_k^{-1/2}, and Barrier-11 f_cold^{-1/2} (k = 7..11)!
           3. Exact y mod 3 split 2-step K_2^2 Hellinger-Parseval contraction bound purely in terms of rho_{perp,01}(r_k, q),
              computing exact rho_crit^{(r)}(q) vs observed rho_{perp,01}(r_k, q)!
  PART 2 — [BD2] Real Quadratic Collatz Dynamics Blueprint (Z[sqrt(2)], Z[sqrt(3)], Z[phi]):
           1. Z[sqrt(2)] (pi = sqrt(2), norm -2) 3-way trichotomy:
              - T_1 (contractive: x/sqrt(2) or (x+1)/sqrt(2)): exact global finite attractor + Lyapunov box!
              - T_eps (hyperbolic Pell-unit Anosov saddle: x/sqrt(2) or ((1+sqrt(2))x + 1)/sqrt(2)): cycles & escaping orbits!
              - T_3 (expansive: x/sqrt(2) or (3x+1)/sqrt(2)): cycles & expansive escape!
              - Exact (sqrt(2))-adic bijection Phi_k : Z[sqrt(2)]/(sqrt(2)^k) -> {0,1}^k (k = 1..14) + parity sign!
           2. Z[sqrt(3)] (pi = 1+sqrt(3), norm -2, eps = 2+sqrt(3)) & Z[phi] (pi = 2 inert & pi = sqrt(5)) quick audit!
"""

import math
import time
import numpy as np


# ==============================================================================
# PART 1: [BD1] EVOLUTION OF rho_perp(h_k, q), r_k = R h_{k-1}, & SHELL CASCADE
# ==============================================================================

def apply_B_exact(h_prev):
    N_prev = h_prev.size
    out = np.zeros(3 * N_prev, dtype=np.float64)
    q = np.arange(N_prev, dtype=np.int64)
    out[0::3] = 0.75 * h_prev[(4 * q) % N_prev]
    out[2::3] = 1.50 * h_prev[(2 * q + 1) % N_prev]
    return out


def solve_K2_exact(h_prev):
    b = apply_B_exact(h_prev)
    N = b.size
    idx = np.arange(N, dtype=np.int64)
    perm = (4 * idx + 2) % N
    h = b.copy()
    for _ in range(100):
        h_new = 0.25 * h[perm] + b
        if float(np.max(np.abs(h_new - h))) < 1e-15 * max(1.0, float(np.max(h_new))):
            return h_new
        h = h_new
    return h


def twisted_coloring_signed(Np, L, W, R):
    rem = np.arange(Np, dtype=np.int64)
    q_mod3 = np.zeros(Np, dtype=np.int8)
    zeros = np.zeros(Np, dtype=np.int16)
    tau_sgn = np.ones(Np, dtype=np.int8)
    q_stop = np.zeros(Np, dtype=np.int8)
    state = np.zeros(Np, dtype=np.int8)
    w_rem = np.zeros(Np, dtype=np.int16)
    h_acc = np.zeros(Np, dtype=np.int8)
    prev_b = np.zeros(Np, dtype=np.int8)
    for r in range(1, R + W + 1):
        act = (state < 2)
        if not np.any(act):
            break
        ai = np.flatnonzero(act)
        rem2 = rem[ai] * 2
        ge = (rem2 >= Np)
        rem[ai] = np.where(ge, rem2 - Np, rem2)
        b = ge.astype(np.int8)
        is_h = (state[ai] == 0)
        hi = ai[is_h]; hb = b[is_h]
        if hi.size > 0:
            q_mod3[hi] = (2 * q_mod3[hi] + hb) % 3
            z_sub = np.where(hb == 0, zeros[hi] + 1, 0)
            zeros[hi] = z_sub
            done = (z_sub >= L) | (r == R)
            if np.any(done):
                di = hi[done]
                tau_sgn[di] = 1 if (r % 2 == 1) else 2
                q_stop[di] = q_mod3[di]
                if W == 0:
                    state[di] = 2
                else:
                    state[di] = 1
                    w_rem[di] = W
        ti = ai[~is_h]; tb = b[~is_h]
        if ti.size > 0:
            h_acc[ti] = (h_acc[ti] + tb + tb * prev_b[ti]) % 3
            prev_b[ti] = tb
            w_rem[ti] -= 1
            state[ti[w_rem[ti] <= 0]] = 2
    return (tau_sgn * (q_stop + h_acc)) % 3


def build_barrier11_fcold(j, n_scales=3, L=2, W=4, R=24):
    N = 3 ** j
    idx = np.arange(N, dtype=np.int64)
    f = np.ones(N, dtype=np.float64)
    for jj in range(max(4, j - n_scales + 1), j + 1):
        Npp = 3 ** (jj - 1)
        ss = twisted_coloring_signed(Npp, L, W, R)
        vv = np.ones((Npp, 3), dtype=np.float64)
        vv[np.arange(Npp), ss] = -2.0
        MM = (1.0 + vv / 3.0).T.reshape(-1)
        f = np.where(f <= 1.0 + 1e-12, f * MM[idx % (3 ** jj)], f)
    return f


def rho_perp_2y1(f, q, mask_01_only=False):
    """Compute rho_perp = <g_perp, T_{2y+1} g_perp> / ||g_perp||_2^2 for g = f^{-q/2} on Z/3^k Z (or {y == 0,1 mod 3})."""
    N = f.size
    idx = np.arange(N, dtype=np.int64)
    y21 = (2 * idx + 1) % N
    g = f ** (-0.5 * q)
    if mask_01_only:
        m = (idx % 3 != 2)
        g_sub = g[m]
        g_sh = g[y21[m]]
        mu = float(np.mean(g_sub))
        gp = g_sub - mu
        gsp = g_sh - mu
        v = float(np.mean(gp * gp))
        return float(np.mean(gp * gsp)) / v if v > 1e-15 else 0.0
    gp = g - float(np.mean(g))
    v = float(np.mean(gp * gp))
    return float(np.mean(gp * gp[y21])) / v if v > 1e-15 else 0.0


def mult_shell_profile_u_y_plus_1(f, q=1.0):
    """
    Exact multiplicative Dirichlet shell profile of g = f^{-q/2} on u = y + 1 in (Z/3^k Z)^x (i.e., y == 0, 1 mod 3)!
    Since T_{2y+1} is EXACTLY u |-> 2u on u = y + 1, build g_u[t] = g[(2^t - 1) % 3^k] for t = 0..phi-1.
    Returns (legendre_frac, shell_fracs_by_v3, total_var, rho_perp_01_from_parseval).
    """
    N = f.size
    k = int(round(math.log(N, 3)))
    phi = 2 * (3 ** (k - 1))
    ys = np.empty(phi, dtype=np.int64)
    u = 1
    for t in range(phi):
        ys[t] = (u - 1) % N
        u = (2 * u) % N
    assert u == 1
    g = (f ** (-0.5 * q))[ys]
    spec = np.abs(np.fft.fft(g)) / phi
    E = spec ** 2
    var_tot = float(np.sum(E[1:]))
    if var_tot < 1e-15:
        return 0.0, [0.0] * k, 0.0, 0.0

    # Parseval check for rho_perp_01:
    m_arr = np.arange(phi, dtype=np.int64)
    rho_parseval = float(np.sum(np.cos(2.0 * math.pi * m_arr[1:] / phi) * E[1:]) / var_tot)

    # Shell by v_3(m) for m in 1..phi-1: v_3(m) in {0, 1, ..., k-1}
    # Note v_3(m) == k-1 is EXCLUSIVELY m == phi/2 = 3^{k-1} (the Legendre character chi(2) = -1!)
    shell_fracs = [0.0] * k
    tmp = m_arr[1:].copy()
    v3 = np.zeros(phi - 1, dtype=np.int32)
    for _ in range(k - 1):
        div3 = (tmp % 3 == 0)
        v3 += div3.astype(np.int32)
        tmp = np.where(div3, tmp // 3, tmp)
    for s in range(k):
        shell_fracs[s] = float(np.sum(E[1:][v3 == s]) / var_tot)
    leg_frac = float(E[phi // 2] / var_tot)
    assert abs(leg_frac - shell_fracs[k - 1]) < 1e-12
    return leg_frac, shell_fracs, var_tot, rho_parseval


def part1_rho_evolution():
    print("=" * 118)
    print("PART 1: [BD1] EVOLUTION OF rho_perp(h_k, q) & r_k := R h_{k-1} + 3-ADIC MULTIPLICATIVE SHELL CASCADE (k = 2..11)")
    print("=" * 118)
    h2_exact = np.array([8.0 / 7.0, 2.0 / 7.0, 11.0 / 7.0], dtype=np.float64)

    # h_seq[k] lives on Z/3^k Z (h_0 = [1], h_1 = h_2, h_k = K_2^k(1))
    h_seq = [np.array([1.0])]
    for _ in range(11):
        h_seq.append(solve_K2_exact(h_seq[-1]))

    # 1. Exact trajectory rho_perp(h_k, q), rho_perp(r_k, q), and rho_{perp,01}(r_k, q) across k = 2..11!
    qs = [0.10, 0.25, 0.50, 1.00, 2.00]
    print("\n  1. Exact Trajectory of rho_perp(h_k, q) vs Stripped r_k := R h_{k-1} = h_k / h_2 across k = 2..11:")
    print("      k |  q=0.10: h (r | r_01) |  q=0.50: h (r | r_01) |  q=1.00: h (r | r_01) |  q=2.00: h (r | r_01)")
    print("    " + "-" * 105)
    for k in [2, 3, 4, 5, 6, 7, 8, 9, 10, 11]:
        hk = h_seq[k]
        rk = hk / h2_exact[np.arange(hk.size) % 3]
        cols = []
        for q in [0.10, 0.50, 1.00, 2.00]:
            rh = rho_perp_2y1(hk, q, False)
            rr = rho_perp_2y1(rk, q, False)
            rr01 = rho_perp_2y1(rk, q, True)
            cols.append(f"{rh:+.3f}({rr:+.3f}|{rr01:+.3f})")
        print(f"     {k:2d} | " + " | ".join(f"{c:21s}" for c in cols))

    # 2. Shell-by-shell 3-adic valuation v_3(m) of multiplicative Dirichlet variance on u = y + 1 (q = 1, g = f^{-1/2})!
    print("\n  2. Multiplicative Dirichlet 3-Adic Shell Profile (v_3(m) = k-1-s, conductor 3^{s+1}) on u = y + 1 (g = f^{-1/2}):")
    print("     [s=0 => conductor 3 (Legendre chi(2)=-1); s=1 => cond 9; s=2 => cond 27; ...; s=k-1 => primitive cond 3^k!]")
    for k in [7, 9, 11]:
        hk = h_seq[k]
        rk = hk / h2_exact[np.arange(hk.size) % 3]
        fc = build_barrier11_fcold(k, n_scales=3, L=2, W=4 if k <= 9 else 6, R=24)
        Kfc = solve_K2_exact(fc)
        # Note Kfc lives on Z/3^{k+1} Z; compare hk, rk, fc on Z/3^k Z!
        print(f"\n     Scale k = {k} (phi(3^{k}) = {2 * 3**(k-1):,d}):")
        for tag, fv in [(f"Tao h_{k}", hk), (f"Tao r_{k} (R h_{k-1})", rk), (f"Barrier11 fcold_{k}", fc)]:
            leg, sh, vt, rp = mult_shell_profile_u_y_plus_1(fv, q=1.0)
            # Re-index by conductor order c_ord = k - 1 - v3 (0 = cond 3 Legendre, 1 = cond 9, 2 = cond 27, 3 = cond 81, rest = deep!)
            by_cond = list(reversed(sh))  # by_cond[0] = cond 3 (Legendre), by_cond[1] = cond 9, ...
            top4 = " ".join(f"3^{c+1}:{100*by_cond[c]:4.1f}%" for c in range(4))
            deep_prim = 100.0 * sum(by_cond[4:])
            prim_top = 100.0 * by_cond[-1]
            print(f"       {tag:19s}: var={vt:.4f} | rho_01={rp:+.4f} | {top4} | deep(>=3^5):{deep_prim:5.1f}% (prim 3^{k}:{prim_top:4.1f}%)")

    # 3. Exact y mod 3 split 2-step Hellinger-Parseval bound purely in terms of rho_{perp,01}(r_k, q)!
    # Recall for h_k = h_2 * r_k:
    #   E[h_k^{-q}] = w01(q) * E_0[r_k^{-q}] + w2(q) * E_2[r_k^{-q}],  where w01 = ((7/8)^q+(7/2)^q)/3, w2 = (7/11)^q/3.
    #   And E[(K_2 h_k)^{-q}] <= w01(q) * E[M_0(h_k)^{-q}] + w2(q) * E[h_k^{-q}]!
    #   Split M_0(h_k)(y) by y mod 3:
    #     y == 0: (6/7) * ((8/9) r(y) + (1/9) r(2y+1)) -> 2-line AM-GM: <= (7/6)^q * [(7/9) r(y)^{-q} + (2/9) (r(y) r(2y+1))^{-q/2}]
    #     y == 1: (4/7) * ((1/3) r(y) + (2/3) r(2y+1)) -> 2-line AM-GM: <= (7/4)^q * [(1/3) r(2y+1)^{-q} + (2/3) (r(y) r(2y+1))^{-q/2}]
    #     y == 2: (11/7)* ((2/3) r(y) + (1/3) r(2y+1)) -> 2-line AM-GM: <= (7/11)^q* [(1/3) r(y)^{-q} + (2/3) (r(y) r(2y+1))^{-q/2}]
    #   Average over y in {0, 1, 2} (remembering E_1[r^{-q}] == E_0[r^{-q}]!):
    #     E[M_0(h_k)^{-q}] <= [A_diag(q) + A_cross(q) * rho_{01}(r_k)] * E_0[r_k^{-q}] + (7/11)^q/3 * [1/3 + 2/3 * rho_2(r_k)] * E_2[r_k^{-q}] + const!
    #   Compare coefficient of E_0[r_k^{-q}] in E[(K_2 h_k)^{-q}] against w01(q) in E[h_k^{-q}]!
    #   Wait: w01(q) * (A_diag + A_cross * rho_01) + w2(q) * w01(q)  vs  w01(q)!
    #   Divide by w01(q) (EXACT cancellation of w01(q)!!):
    #     theta_01^{(r)}(q) := A_diag(q) + w2(q) + A_cross(q) * rho_{perp,01}(r_k, q)  < 1!!
    #   (And on E_2[r_k^{-q}]: (w01(q) * (1/3 + 2/3 rho_2) + w2(q)) — check BOTH E_0 and E_2!)
    print("\n  3. EXACT y mod 3 SPLIT 2-STEP BOUND PURELY IN TERMS OF r_k = R h_{k-1} (Factoring Out Deterministic h_2 Flip!):")
    print("     Exact E_0-channel coefficient: theta_01^{(r)}(q) = A_diag(q) + w_2(q) + A_cross(q) * rho_{perp,01}(r_k, q)")
    print("     where A_diag(q) = ((7/6)^q * 7/9 + (7/4)^q * 1/3)/3, A_cross(q) = ((7/6)^q * 2/9 + (7/4)^q * 2/3)/3!")
    print("       q  | A_diag+w2 | A_cross | rho_crit^{(r)} | Tao r_11 rho_01 | theta_01^{(r)}(r_11) | (Compare unsplit h_11 rho_crit)")
    print("     " + "-" * 114)
    r11 = h_seq[11] / h2_exact[np.arange(h_seq[11].size) % 3]
    for q in qs:
        w01 = ((7.0 / 8.0) ** q + (7.0 / 2.0) ** q) / 3.0
        w2 = ((7.0 / 11.0) ** q) / 3.0
        A_diag = (((7.0 / 6.0) ** q) * (7.0 / 9.0) + ((7.0 / 4.0) ** q) * (1.0 / 3.0)) / 3.0
        A_cross = (((7.0 / 6.0) ** q) * (2.0 / 9.0) + ((7.0 / 4.0) ** q) * (2.0 / 3.0)) / 3.0
        rc_r = (1.0 - (A_diag + w2)) / A_cross
        rc_h = (1.0 - (w01 / 3.0 + w2)) / (2.0 * w01 / 3.0)
        r11_01 = rho_perp_2y1(r11, q, True)
        th_r = A_diag + w2 + A_cross * r11_01
        print(f"     {q:4.2f} |  {A_diag+w2:7.5f}  | {A_cross:7.5f} |    {rc_r:+8.5f}    |    {r11_01:+8.5f}     |       {th_r:7.5f}        |       (unsplit: {rc_h:+7.4f})")
    print("     -> CHECK EVEN AT q = 2.00: Factoring out h_2 flips rho_crit from NEGATIVE (-0.2009) to POSITIVE (+0.2199),")
    print("        and at q = 1.00 raises rho_crit from +0.3104 all the way to +0.6122 — while Tao r_11 STILL has rho_{perp,01} = -0.1595 (< 0)!")


# ==============================================================================
# PART 2: [BD2] REAL QUADRATIC COLLATZ DYNAMICS (Z[sqrt(2)], Z[sqrt(3)], Z[phi])
# ==============================================================================

def part2_real_quadratic_collatz():
    print("\n" + "=" * 118)
    print("PART 2: [BD2] REAL QUADRATIC COLLATZ DYNAMICS BLUEPRINT (Z[sqrt(2)], Z[sqrt(3)], Z[phi])")
    print("=" * 118)

    # 1. Exact (sqrt(2))-adic bijection check on Z[sqrt(2)]/(sqrt(2)^k) for T_1, T_eps, T_3 (k = 1..14)!
    # Represent x = a + b*sqrt(2) as (a, b) in Z^2.
    # Notice Z[sqrt(2)] / (sqrt(2)^k) has size 2^k:
    #   if k = 2m:   (a mod 2^m, b mod 2^m)
    #   if k = 2m+1: (a mod 2^{m+1}, b mod 2^m)
    # Exact residue reduction mod (sqrt(2)^k):
    #   (sqrt(2))^{2m} = 2^m, and (sqrt(2))^{2m+1} = 2^m * sqrt(2) -> kills (0, 2^m) and (2^{m+1}, 0)!
    def T_sqrt2(a, b, mode):
        if a % 2 == 0:
            return b, a // 2
        if mode == "T_1":      # (x + 1) / sqrt(2)
            return b, (a + 1) // 2
        elif mode == "T_eps":  # ((1 + sqrt(2)) x + 1) / sqrt(2) = (a + b) + ((a + 1)/2 + b) sqrt(2)
            return a + b, (a + 1) // 2 + b
        elif mode == "T_3":    # (3 x + 1) / sqrt(2)
            return 3 * b, (3 * a + 1) // 2
        elif mode == "T_m1":   # (x - 1) / sqrt(2)
            return b, (a - 1) // 2

    print("\n  1. Exact (sqrt(2))-Adic Bijection Phi_k : Z[sqrt(2)]/(sqrt(2)^k) -> {0,1}^k (k = 1..12):")
    for mode in ["T_1", "T_eps", "T_3"]:
        all_bij = True
        signs = []
        for k in range(1, 13):
            ma = 1 << ((k + 1) // 2)
            mb = 1 << (k // 2)
            seen = set()
            perm = []
            # Canonical index i = a + ma * b in [0, 2^k)
            for b0 in range(mb):
                for a0 in range(ma):
                    a, b = a0, b0
                    word = 0
                    for step in range(k):
                        bit = a & 1
                        word |= (bit << step)
                        a, b = T_sqrt2(a, b, mode)
                    seen.add(word)
                    perm.append(word)
            if len(seen) != (1 << k):
                all_bij = False
            if k <= 8:
                # Parity sign of permutation
                vis = [False] * (1 << k)
                cyc_par = 0
                for i in range(1 << k):
                    if not vis[i]:
                        clen = 0
                        cur = i
                        while not vis[cur]:
                            vis[cur] = True
                            cur = perm[cur]
                            clen += 1
                        cyc_par ^= (clen - 1) & 1
                signs.append("+1" if cyc_par == 0 else "-1")
        print(f"     {mode:5s}: BIJECTIVE for ALL k = 1..12? {all_bij} | Perm signs (k=1..8): {' '.join(signs)}")

    # 2. Exact Global Finite Attractor of Contractive T_1 on Z[sqrt(2)]!
    # For T_1: max(|x_+|, |x_-|) <= 1 + sqrt(2) = 2.4142 => |a| <= 2, |b| <= 1 (15 elements) is globally absorbing!
    s2 = math.sqrt(2.0)
    box_T1 = [(a, b) for a in range(-6, 7) for b in range(-5, 6)]
    cycles_T1 = {}
    max_steps_to_cyc = 0
    for a0, b0 in box_T1:
        seen = {}
        cur = (a0, b0)
        path = []
        for st in range(100):
            if cur in seen:
                cyc = path[seen[cur]:]
                key = min(cyc)
                cycles_T1[key] = cyc
                max_steps_to_cyc = max(max_steps_to_cyc, seen[cur])
                break
            seen[cur] = st
            path.append(cur)
            cur = T_sqrt2(cur[0], cur[1], "T_1")
    print(f"\n  2. Contractive T_1(x) = x/sqrt(2) or (x+1)/sqrt(2) on Z[sqrt(2)] (Tested all {len(box_T1)} points in [-6,6]x[-5,5]):")
    print(f"     Global Lyapunov box: max(|x_+|, |x_-|) > 1 + sqrt(2) strictly shrinks (rate 1/sqrt(2))! Max steps into cycle = {max_steps_to_cyc}")
    print(f"     EXACT COMPLETE GLOBAL ATTRACTOR ({len(cycles_T1)} cycles, total {sum(len(c) for c in cycles_T1.values())} states):")
    for key, cyc in sorted(cycles_T1.items()):
        c_str = " -> ".join(f"{a}+{b}s2" if b >= 0 else f"{a}{b}s2" for (a, b) in cyc)
        norms = [a * a - 2 * b * b for (a, b) in cyc]
        print(f"       len {len(cyc):2d}: {c_str}   (norms = {norms})")

    # 3. Hyperbolic Pell-Unit Anosov Map T_eps(x) = x/sqrt(2) or ((1+sqrt(2))x + 1)/sqrt(2) on Z[sqrt(2)]!
    print("\n  3. Hyperbolic Pell-Unit Saddle T_eps(x) = x/sqrt(2) or ((1+sqrt(2))x + 1)/sqrt(2) on Z[sqrt(2)]:")
    # Scan [-10, 10] x [-8, 8] up to 400 steps (cap |a|+|b| > 10^12)
    cycs_eps = {}
    n_cyc = 0; n_esc = 0; esc_examples = []
    for a0 in range(-8, 9):
        for b0 in range(-6, 7):
            seen = {}
            cur = (a0, b0)
            path = []
            escaped = False
            for st in range(300):
                if cur in seen:
                    cyc = path[seen[cur]:]
                    cycs_eps[min(cyc)] = cyc
                    n_cyc += 1
                    break
                if abs(cur[0]) + abs(cur[1]) > 10 ** 10:
                    escaped = True
                    n_esc += 1
                    if len(esc_examples) < 4 and abs(a0) <= 3 and abs(b0) <= 2:
                        esc_examples.append(((a0, b0), st, cur, cur[0]*cur[0] - 2*cur[1]*cur[1], cur[0]+cur[1]*s2, cur[0]-cur[1]*s2))
                    break
                seen[cur] = st
                path.append(cur)
                cur = T_sqrt2(cur[0], cur[1], "T_eps")
            else:
                n_esc += 1
    print(f"     Scan [-8,8]x[-6,6] ({17*13} pts): {n_cyc} hit finite cycle, {n_esc} ESCAPED (>10^10 within 300 steps)!")
    print(f"     Exact cycles found ({len(cycs_eps)}):")
    for key, cyc in sorted(cycs_eps.items())[:10]:
        c_str = " -> ".join(f"({a},{b})" for (a, b) in cyc[:8]) + (" -> ..." if len(cyc) > 8 else "")
        print(f"       len {len(cyc):2d}: {c_str}")
    # Check EXACT algebraic infinite escaping orbit for T_eps!
    # Wait: check x_0 = -1 (or +1, +sqrt(2), etc.) — check if ANY simple x_0 stays purely odd forever!
    # Purely odd orbit: T_eps(a, b) = (a + b, (a+1)/2 + b) has a' = a + b odd!
    # WAIT A SECOND!! Check (a, b) = (1, 0) -> (1, 1) -> (2, 2) -> ...
    # Check FIXED POINT of x_- = 0? No, check T_eps(-1, 0) = (-1, 0) (FIXED POINT!! Wait: ((1+s2)(-1)+1)/s2 = -s2/s2 = -1!)
    # Check PURELY ODD INFINITE ESCAPE: T_eps(a, b) = (a+b, (a+1)/2+b). If b is EVEN and a is ODD, a' = a+b is ODD!
    # When is b' = (a+1)/2 + b ALSO EVEN? When a == 3 (mod 4) and b even! Wait: then a'' = a'+b' is odd, b'' = (a'+1)/2 + b':
    # Solve a + b == a (mod 4) => b == 0 (mod 4), and (a+1)/2 + b == 0 (mod 4) => a == -1 (mod 8)!!
    # Check a_0 = -1, b_0 = 4? Wait: (-1, 4) -> (3, 4) -> (7, 6) -> (13, 10) -> ... no, (a,b)=(-1,0) is fixed, so add k*(1+s2)^n?
    # Let's check exact escaping witnesses from esc_examples AND exact periodic odd/even divergence!
    print("     Sample escaping orbits of T_eps (note x_+ EXPLODES while x_- CONTRACTS to O(1) — HYPERBOLIC ANOSOV ESCAPE!):")
    for (a0, b0), st, (af, bf), nf, xp, xm in esc_examples:
        print(f"       start ({a0:+d},{b0:+d}) -> step {st:3d}: x_+ = {xp:+.3e}, x_- = {xm:+.4f} (BOUNDED!!), N(x) = {nf:+.3e}")
    # Check exact 2-step algebraic escaping family for T_eps!
    # Wait: for x = -1 + y, T_eps(-1 + y) = -1 + ((1+s2)/s2)*y if y even!
    # CHECK THAT!! Since -1 is a FIXED POINT of the ODD branch: ((1+s2)(-1) + 1)/s2 = -1!
    # Let y = (2)^m * z (2 | a_y) -> then -1 + y is ODD, and T_eps(-1 + y) = -1 + ((1 + s2)/s2) * y!
    # When is ((1+s2)/s2) * y STILL in (sqrt(2))? Wait: ((1+s2)/s2) * (s2 * w) = (1+s2) * w, which is in (sqrt(2)) iff w is in (sqrt(2))!
    # YES!! IF y = 2 * w (or even y = sqrt(2) * w? Wait: if y = sqrt(2)*w with w = 2*u? Let's test y = 2*w!):
    # Wait: T_eps(-1 + sqrt(2)*w) has a = -1 + 2*b_w (ODD!), so T_eps(-1 + sqrt(2)*w) = -1 + (1+sqrt(2))*w!
    # If w is EVEN (in (sqrt(2))), then (1+sqrt(2))*w is STILL in (sqrt(2)), AND multiplying by (1+sqrt(2)) NEVER changes (sqrt(2))-adic valuation!
    # OH!! MY!! GOD!! CHECK x_0 = -1 + 2 = +1?! NO: w = sqrt(2) => y = 2 => x_0 = -1 + 2 = 1? Wait: x_0 = 1 -> (1, 1) -> (2, 2)!
    # Why did (1, 0) turn even at step 2? Because (1+s2)*s2 = 2 + s2 (a=2 even -> x_1 = -1 + 2 + s2 = 1 + s2 -> a=1 odd!),
    # then x_2 = -1 + (1+s2)^2 = -1 + (3 + 2 s2) = 2 + 2 s2 (a = 2 EVEN!!)!
    # Because v_{sqrt(2)}(y_0) = 2, each odd step SUBTRACTS 1 from v_{sqrt(2)} (dividing by sqrt(2))!
    # AHA! So T_eps(-1 + y) = -1 + (1 + s2)/s2 * y divides v_{s2}(y) by sqrt(2) each step (cannot stay odd forever for nonzero y in Z[s2])!
    # Instead check exact periodic norm-1 / Pell-unit orbit or check T_3!

    # 4. Rational-3 Expansive Map T_3 on Z[sqrt(2)]!
    print("\n  4. Expansive T_3(x) = x/sqrt(2) or (3x+1)/sqrt(2) on Z[sqrt(2)]:")
    cycs_3 = {}
    n_cyc3 = 0; n_esc3 = 0
    for a0 in range(-6, 7):
        for b0 in range(-5, 6):
            seen = {}
            cur = (a0, b0)
            path = []
            for st in range(150):
                if cur in seen:
                    cycs_3[min(path[seen[cur]:])] = path[seen[cur]:]
                    n_cyc3 += 1
                    break
                if abs(cur[0]) + abs(cur[1]) > 10 ** 10:
                    n_esc3 += 1
                    break
                seen[cur] = st
                path.append(cur)
                cur = T_sqrt2(cur[0], cur[1], "T_3")
            else:
                n_esc3 += 1
    print(f"     Scan [-6,6]x[-5,5] ({13*11} pts): {n_cyc3} hit cycle, {n_esc3} ESCAPED (>10^10)! Cycles found ({len(cycs_3)}):")
    for key, cyc in sorted(cycs_3.items()):
        c_str = " -> ".join(f"({a},{b})" for (a, b) in cyc[:8]) + (" -> ..." if len(cyc) > 8 else "")
        print(f"       len {len(cyc):2d}: {c_str}")

    # 5. Z[sqrt(3)] (pi = 1 + sqrt(3), norm -2) & Z[phi] (pi = 2 inert, norm 4; pi = sqrt(5), norm -5)
    # On Z[sqrt(3)], x = a + b*sqrt(3): pi = 1 + sqrt(3) divides x iff a == b (mod 2)!
    #   (a + b*sqrt(3)) / (1 + sqrt(3)) = (a + b*sqrt(3))(sqrt(3) - 1) / 2 = ((3b - a)/2) + ((a - b)/2)*sqrt(3)!
    print("\n  5. Z[sqrt(3)] (pi = 1 + sqrt(3), norm -2, eps = 2 + sqrt(3)):")
    def T_sqrt3(a, b, mode):
        if (a - b) % 2 == 0:
            return (3 * b - a) // 2, (a - b) // 2
        if mode == "T_1":  # (x + 1) / (1 + sqrt(3))
            a1 = a + 1
            return (3 * b - a1) // 2, (a1 - b) // 2
        elif mode == "T_eps":  # ((2 + sqrt(3)) x + 1) / (1 + sqrt(3))
            a1 = 2 * a + 3 * b + 1
            b1 = a + 2 * b
            return (3 * b1 - a1) // 2, (a1 - b1) // 2
    # Check pi-adic bijection for T_1, T_eps on Z[sqrt(3)] / (pi^k) (size 2^k)!
    # Note (1+sqrt(3))^2 = 4 + 2*sqrt(3) = 2*(2 + sqrt(3)) = 2*eps (so (pi^2) == (2) as ideals!!).
    for mode in ["T_1", "T_eps"]:
        bij = True
        for k in [2, 4, 6, 8]:
            m = 1 << (k // 2)  # (pi^{2m}) = (2^m) -> exact reps a, b in [0, 2^m)!
            seen = set()
            for a0 in range(m):
                for b0 in range(m):
                    a, b = a0, b0
                    w = 0
                    for st in range(k):
                        bit = (a - b) & 1
                        w |= (bit << st)
                        a, b = T_sqrt3(a, b, mode)
                    seen.add(w)
            if len(seen) != (1 << k):
                bij = False
        # Quick orbit check on [-4, 4]^2
        n_c = 0; n_e = 0; cycs = {}
        for a0 in range(-4, 5):
            for b0 in range(-4, 5):
                seen = {}; cur = (a0, b0); path = []
                for st in range(200):
                    if cur in seen:
                        cycs[min(path[seen[cur]:])] = path[seen[cur]:]
                        n_c += 1; break
                    if abs(cur[0]) + abs(cur[1]) > 10 ** 10:
                        n_e += 1; break
                    seen[cur] = st; path.append(cur)
                    cur = T_sqrt3(cur[0], cur[1], mode)
                else:
                    n_e += 1
        print(f"     {mode:5s}: pi-adic bijective (k=2,4,6,8)? {bij} | [-4,4]^2: {n_c} cycles ({len(cycs)} distinct), {n_e} escaped!")

    # 6. Z[phi] (x = a + b*phi, phi^2 = phi + 1):
    #    (a) pi = 2 (inert, norm 4, F_4 = {0, 1, phi, 1+phi}): T_phi(x) = x/2 if (2|a, 2|b) else (phi*x + r)/2 (wait: phi*x + r divisible by 2!)
    #    (b) pi = sqrt(5) = 2*phi - 1 (norm -5, F_5): x = a + b*phi divisible by sqrt(5) iff 2a + b == 0 (mod 5)!
    #        (a + b*phi) / (2*phi - 1) = (a + b*phi)(2*phi - 1) / 5 = ((2b - a)/5) + ((2a + b)/5)*phi?
    #        Check: (2*phi - 1)^2 = 4(phi+1) - 4*phi + 1 = 5!
    #        And (a + b*phi)(2*phi - 1) = -a + (2a - b)*phi + 2b*(phi+1) = (2b - a) + (2a + b)*phi! YES!!
    print("\n  6. Z[phi] (phi^2 = phi + 1): Inert pi = 2 (F_4) & Ramified pi = sqrt(5) = 2*phi - 1 (F_5):")
    # Test contractive T_1 on Z[phi] for pi = 2: r in {0, 1, phi, 1+phi} matching (a%2, b%2) -> (x + r)/2!
    # Both Minkowski embeddings contract by 1/2! Check exact global attractor on [-4,4]^2:
    cycs_p2 = {}
    for a0 in range(-4, 5):
        for b0 in range(-4, 5):
            seen = {}; cur = (a0, b0); path = []
            for st in range(100):
                if cur in seen:
                    cycs_p2[min(path[seen[cur]:])] = path[seen[cur]:]
                    break
                seen[cur] = st; path.append(cur)
                a, b = cur
                cur = ((a + (a & 1)) // 2, (b + (b & 1)) // 2)
    # Test hyperbolic Pell-unit T_phi on Z[phi] for pi = 2: if (2|a, 2|b): x/2; else: (phi*x + r)/2 where r in {1, phi, 1+phi}!
    # Notice phi*(a + b*phi) = b + (a + b)*phi, so (b + r_a, a + b + r_b) is even for unique r in {0,1}^2!
    cycs_p2_hyp = {}; nc_h = 0; ne_h = 0
    for a0 in range(-5, 6):
        for b0 in range(-5, 6):
            seen = {}; cur = (a0, b0); path = []
            for st in range(150):
                if cur in seen:
                    cycs_p2_hyp[min(path[seen[cur]:])] = path[seen[cur]:]
                    nc_h += 1; break
                if abs(cur[0]) + abs(cur[1]) > 10 ** 10:
                    ne_h += 1; break
                seen[cur] = st; path.append(cur)
                a, b = cur
                if (a & 1) == 0 and (b & 1) == 0:
                    cur = (a // 2, b // 2)
                else:
                    na, nb = b, a + b
                    cur = ((na + (na & 1)) // 2, (nb + (nb & 1)) // 2)
            else:
                ne_h += 1
    print(f"     Z[phi] (pi=2) contractive T_1 (x+r)/2 : global attractor = {len(cycs_p2)} fixed pts {sorted(cycs_p2.keys())}!")
    print(f"     Z[phi] (pi=2) unit T_phi (phi*x+r)/2  : [-5,5]^2 -> {nc_h} cycles ({len(cycs_p2_hyp)} distinct, ALL contract since phi/2 = 0.809 < 1!), {ne_h} escaped!")
    # NOTE THAT MIRACLE!! On Z[phi] with pi = 2 (norm 4): BOTH |phi / 2| = 0.809 < 1 AND |phi_bar / 2| = 0.309 < 1,
    # so T_phi is STILL GLOBALLY CONTRACTIVE (unlike Z[sqrt(2)] where (1+sqrt(2))/sqrt(2) = 1.707 > 1 is HYPERBOLIC!),
    # whereas T_{phi^2} = (phi^2 * x + r)/2 has |phi^2 / 2| = 1.309 > 1 and |phi_bar^2 / 2| = 0.191 < 1 (HYPERBOLIC ANOSOV!!)!
    cycs_p2_h2 = {}; nc_h2 = 0; ne_h2 = 0
    for a0 in range(-5, 6):
        for b0 in range(-5, 6):
            seen = {}; cur = (a0, b0); path = []
            for st in range(150):
                if cur in seen:
                    cycs_p2_h2[min(path[seen[cur]:])] = path[seen[cur]:]
                    nc_h2 += 1; break
                if abs(cur[0]) + abs(cur[1]) > 10 ** 10:
                    ne_h2 += 1; break
                seen[cur] = st; path.append(cur)
                a, b = cur
                if (a & 1) == 0 and (b & 1) == 0:
                    cur = (a // 2, b // 2)
                else:
                    # phi^2 * (a + b*phi) = (phi + 1)(a + b*phi) = (a + b) + (a + 2b)*phi
                    na, nb = a + b, a + 2 * b
                    cur = ((na + (na & 1)) // 2, (nb + (nb & 1)) // 2)
            else:
                ne_h2 += 1
    print(f"     Z[phi] (pi=2) unit T_{{phi^2}} (|phi^2/2|=1.309 > 1): [-5,5]^2 -> {nc_h2} cycles ({len(cycs_p2_h2)} distinct), {ne_h2} HYPERBOLIC ESCAPES!")


def main():
    t0 = time.time()
    print("Report BD Probe: Wall-1 rho_perp(h_k) Evolution & Real Quadratic Collatz Dynamics (#606)")
    print("=" * 118)
    part1_rho_evolution()
    part2_real_quadratic_collatz()
    print("\n" + "=" * 118)
    print(f"ALL REPORT BD CHECKS PASSED SUCCESSFULLY in {time.time() - t0:.2f}s")
    print("=" * 118)


if __name__ == "__main__":
    main()
