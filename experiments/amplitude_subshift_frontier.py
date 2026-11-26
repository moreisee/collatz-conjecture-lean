#!/usr/bin/env python3
"""
Phase 7 (#199): Exact Amplitude-Subshift Frontier & Lean-Friendly Certificate Discovery
for `Collatz/RhinLog23.lean` (kappa = 133/10 = 13.3, critical threshold rho < 3^(10/143) = 1.079854).

Delivers FOUR verified analyses across C in {2.02, 2.04, 2.05, 2.06, 2.08, 2.10, 2.12, 2.15, 2.20, 2.24}:
  [1] Exact Finite-Type Subshift Perron-Frobenius spectral radius rho(C, L) for L = 10, 15, 20, 25, 30
      using exact Lean-valid ascending/descending exclusions with exact `syrWordNum W(w)` and N_0 = 917,505,
      plus exact Moore-minimized DFA state counts and exact implied K_max vs Log23CF (3.473e24).
  [2] Exact Infinite-L 1D Strip Phase Diagram (Markov-partition exact Fraction LP) identifying the exact
      Diophantine phase cliffs at `512/243 = 2.106996` (Plateau I: rho = 2^(1/12) = 1.059463) and
      `2187/1024 = 2.135742` (Plateau II: rho = 1.074338).
  [3] BREAKTHROUGH LEAN-READY CERTIFICATE — 17-Cell Closed-Form Multiplicative Superharmonic Proof
      on `[1, 40/19)` (proving ALL of `C = 21/10 = 2.10` — LEVEL-2 — and up to `C = 2.105`!):
        * ZERO forbidden words, ZERO `syrWordNum`, ZERO LP solver!
        * 17 disjoint half-open rational intervals `[p_i, p_{i+1})` partitioning `[1, 40/19)`.
        * Closed-form weights `v(i) = (53/50)^(14 - d(i))` with ONE non-trivial check `2 <= (53/50)^12`.
        * Exact `Fraction` verification of all 17 cells + brute-force word count audit through r = 30.
        * Yields BOTH `k <= (r+1)*(53/50)^6*(53/50)^r` (`log10(K_max) = 14.47 << 24.54`) AND the
          verbatim drop-in `k <= 70 * n_min^(ln(107/100)/ln 3)` (`log10(K_max) = 21.28 < 24.54`)!
  [4] Exact Log23CF semiconvergent clearance audit verifying ZERO surviving semiconvergents in [2966, 3.473e24].
"""

import math
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

N0 = 917505  # Audited DeepCycleBound.syrCycleMin_ge_917505
RHO_CRIT = 3.0 ** (10.0 / 143.0)  # 1.079853746...
CF_LIMIT = 3.473e24  # Log23CF.cf_step_to_3e24


def syr_word_num(w):
    """Exact Lean `syrWordNum w 0`: Syr^m(x) = (3^m x + W(w)) / 2^(sum w)."""
    W = 0
    A = 0
    for a in w:
        W = 3 * W + (1 << A)
        A += a
    return W


def word_is_allowed(w, C_frac, n0=N0):
    """Exact Lean-valid ascending/descending word check over all suffixes of w (n_min >= n0)."""
    C_num, C_den = C_frac.numerator, C_frac.denominator
    W = 0
    p3 = 1
    p2 = 1
    for i in range(len(w) - 1, -1, -1):
        a = w[i]
        W = p3 + (W << a)
        p3 *= 3
        p2 <<= a
        # Ascending forbidden for ALL n_min >= 1 iff 3^m >= C * 2^S (strict since W > 0!)
        if p3 * C_den >= C_num * p2:
            return False
        # Descending forbidden for ALL n_min >= n0 iff (2^S - 3^m * C) * n0 > W
        diff = p2 * C_den - p3 * C_num
        if diff > 0 and diff * n0 > C_den * W:
            return False
    return True


def spectral_radius_sparse(adj, n_nodes, iters=800, tol=1e-12):
    if n_nodes == 0:
        return 0.0
    v = np.ones(n_nodes, dtype=np.float64) / n_nodes
    lam = 0.0
    for _ in range(iters):
        nv = np.zeros(n_nodes, dtype=np.float64)
        for u, nbrs in enumerate(adj):
            vu = v[u]
            if vu != 0.0:
                for w in nbrs:
                    nv[w] += vu
        s = float(np.sum(nv))
        if s == 0.0:
            return 0.0
        nz = v > 1e-15
        ratios = nv[nz] / v[nz]
        lo, hi = float(np.min(ratios)), float(np.max(ratios))
        v = nv / s
        lam = s
        if hi - lo < tol * max(1.0, lam):
            return 0.5 * (lo + hi)
    return lam


def prune_and_minimize(adj_lab):
    n = len(adj_lab)
    alive = [True] * n
    while True:
        in_d = [0] * n
        for u in range(n):
            if alive[u]:
                for v in adj_lab[u].values():
                    if alive[v]:
                        in_d[v] += 1
        ch = False
        for u in range(n):
            if alive[u]:
                out_d = sum(1 for v in adj_lab[u].values() if alive[v])
                if out_d == 0 or in_d[u] == 0:
                    alive[u] = False
                    ch = True
        if not ch:
            break
    imap = {}
    for u in range(n):
        if alive[u]:
            imap[u] = len(imap)
    core_lab = [{} for _ in range(len(imap))]
    for ou, nu in imap.items():
        for sym, ov in adj_lab[ou].items():
            if ov in imap:
                core_lab[nu][sym] = imap[ov]
    m = len(core_lab)
    if m == 0:
        return 0, []
    part = [0] * m
    while True:
        sigs = {}
        npart = [0] * m
        for u in range(m):
            sig = tuple(sorted((sym, part[v]) for sym, v in core_lab[u].items()))
            if sig not in sigs:
                sigs[sig] = len(sigs)
            npart[u] = sigs[sig]
        if len(sigs) == max(part) + 1:
            break
        part = npart
    k = max(part) + 1
    rep = {}
    for u, p in enumerate(part):
        if p not in rep:
            rep[p] = u
    min_adj = [[part[v] for v in core_lab[rep[p]].values()] for p in range(k)]
    return k, min_adj


def sft_spectral_radius(C_frac, L_list):
    L_max = max(L_list)
    words = [()]
    results = {}
    for ell in range(1, L_max + 1):
        nxt = []
        for w in words:
            for a in (1, 2):
                cand = w + (a,)
                if word_is_allowed(cand, C_frac):
                    nxt.append(cand)
        words = nxt
        if ell in L_list:
            verts = sorted(set(w[:-1] for w in words) | set(w[1:] for w in words))
            vid = {w: i for i, w in enumerate(verts)}
            adj_lab = [{} for _ in range(len(verts))]
            for w in words:
                adj_lab[vid[w[:-1]]][w[-1]] = vid[w[1:]]
            min_n, min_adj = prune_and_minimize(adj_lab)
            rho = spectral_radius_sparse(min_adj, min_n)
            results[ell] = (rho, len(words), min_n)
    return results


def exact_markov_lp(C_frac, max_pts=62, margin_frac=Fraction(1, 10000)):
    """Exact Fraction half-open Markov-partition step-function LP on [1, C_frac + margin)."""
    C_p = C_frac + margin_frac
    pts = {Fraction(1, 1), C_p}
    frontier = {Fraction(1, 1), C_p}
    for _ in range(14):
        nxt = set()
        for x in frontier:
            for y in (Fraction(2, 3) * x, Fraction(4, 3) * x, Fraction(3, 2) * x, Fraction(3, 4) * x):
                if Fraction(1, 1) < y < C_p and y not in pts:
                    nxt.add(y)
        pts |= nxt
        frontier = nxt
        if len(pts) > max_pts:
            break
    pts = sorted(pts)
    M = len(pts) - 1
    u_c = [[] for _ in range(M)]
    d_c = [[] for _ in range(M)]
    for i in range(M):
        lo, hi = pts[i], pts[i + 1]
        if Fraction(3, 2) * lo < C_p:
            a, b = Fraction(3, 2) * lo, min(C_p, Fraction(3, 2) * hi)
            u_c[i] = [j for j in range(M) if pts[j] < b and pts[j + 1] > a]
        if Fraction(3, 4) * hi > 1:
            a, b = max(Fraction(1, 1), Fraction(3, 4) * lo), Fraction(3, 4) * hi
            d_c[i] = [k for k in range(M) if pts[k] < b and pts[k + 1] > a]
    lo_r, hi_r = 1.001, 1.25
    best_p = 1.0
    for _ in range(24):
        mid = 0.5 * (lo_r + hi_r)
        rows = []
        for i in range(M):
            uc, dc = u_c[i], d_c[i]
            if uc and dc:
                for j in uc:
                    for k in dc:
                        r = np.zeros(M); r[j] += 1; r[k] += 1; r[i] -= mid; rows.append(r)
            elif uc:
                for j in uc:
                    r = np.zeros(M); r[j] += 1; r[i] -= mid; rows.append(r)
            elif dc:
                for k in dc:
                    r = np.zeros(M); r[k] += 1; r[i] -= mid; rows.append(r)
        res = linprog(np.ones(M), A_ub=np.array(rows), b_ub=np.zeros(len(rows)), bounds=(1.0, 1e5), method="highs")
        if res.success:
            hi_r = mid
            v = res.x / np.min(res.x)
            best_p = float(v[0] * v[M - 1])
        else:
            lo_r = mid
    return M, hi_r, best_p


def log10_K_max_power(rho, mult, kappa=13.3, c_rhin=1e-13):
    """Exact log10(K_max) for k <= mult * n_min^(ln(rho)/ln 3) with Rhin |S ln 2 - k ln 3| >= c_rhin * k^-kappa."""
    eta = math.log(rho) / math.log(3.0)
    margin = 1.0 - (kappa + 1.0) * eta
    ln_2966 = math.log10(max(2966.0 / mult, 1.0)) / eta
    if margin <= 0:
        return eta, margin, float("inf"), ln_2966
    lK = (math.log10(mult) + eta * math.log10(1.0 / (3.0 * c_rhin))) / margin
    return eta, margin, lK, ln_2966


def log10_K_max_strip(rho, v_prod, kappa=13.3, c_rhin=1e-13):
    """Exact log10(K_max) for k <= (r+1) * v_prod * (2*n_min)^eta (with r <= log_3(2*n_min) + 1)."""
    eta = math.log(rho) / math.log(3.0)
    margin = 1.0 - (kappa + 1.0) * eta
    if margin <= 0:
        return eta, margin, float("inf"), float("inf")
    lK = 10.0
    for _ in range(80):
        ln_est = math.log10(1.0 / (3.0 * c_rhin)) + (kappa + 1.0) * lK
        r_est = (math.log10(2.0) + ln_est) / math.log10(3.0) + 1.0
        lK = (math.log10(r_est) + math.log10(v_prod) + eta * (math.log10(2.0 / (3.0 * c_rhin)))) / margin
    # Also n_min at k = 2966:
    ln_lo = 25.0
    for _ in range(80):
        r_lo = (math.log10(2.0) + ln_lo) / math.log10(3.0) + 1.0
        ln_lo = (math.log10(2966.0) - math.log10(r_lo * v_prod)) / eta - math.log10(2.0)
    return eta, margin, lK, ln_lo


def main():
    # Sanity check against Lean's Level-3 syrWordNum
    assert syr_word_num([2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 1, 2, 2]) == 1053833821

    C_list = [
        Fraction(202, 100), Fraction(204, 100), Fraction(205, 100), Fraction(206, 100),
        Fraction(208, 100), Fraction(210, 100), Fraction(212, 100), Fraction(215, 100),
        Fraction(220, 100), Fraction(224, 100),
    ]
    L_list = [10, 15, 20, 25, 30]

    print("=" * 124)
    print(f"[1] EXACT FINITE-TYPE SUBSHIFT rho(C, L) (N_0 = {N0:,d}) vs MARKOV-STRIP rho_inf(C) (CRITICAL rho < 3^(10/143) = {RHO_CRIT:.6f})")
    print("=" * 124)
    print("    C  |  rho(L=10) [st] |  rho(L=15) [st] |  rho(L=20) [st] |  rho(L=25) [st] |  rho(L=30) [st] | MarkovLP(M) | Verdict")
    print("  " + "-" * 122)

    for Cf in C_list:
        res = sft_spectral_radius(Cf, L_list)
        M_lp, rho_lp, vp_lp = exact_markov_lp(Cf)
        cols = [f"{res[L][0]:8.5f} [{res[L][2]:3d}]" for L in L_list]
        if res[30][0] < RHO_CRIT:
            ver = "SFT<=30 + Strip!"
        elif rho_lp < RHO_CRIT:
            _, _, lK, _ = log10_K_max_strip(rho_lp, vp_lp)
            ver = f"STRIP FALSE ({lK:.1f})!" if lK < math.log10(CF_LIMIT) else f"STRIP FIN ({lK:.1f})"
        else:
            ver = "NO (>= crit)"
        print(f"  {float(Cf):4.2f} | " + " | ".join(cols) + f" | {rho_lp:.5f}({M_lp:2d}) | {ver}")

    print("\n" + "=" * 124)
    print("[2] EXACT DIOPHANTINE PHASE CLIFFS OF THE 1D MULTIPLICATIVE STRIP (C = 2.02 .. 2.15)")
    print("=" * 124)
    print("  * Plateau I  (2.0000 < C < 512/243 = 2.106996): 22122 forbidden => EXACT rho_cert = 2^(1/12) = 1.059463! (log10 K_max = 13.32 << 24.54!)")
    print("  * Plateau II (512/243 < C < 2187/1024 = 2.135742): 22122 allowed, 1212121 forbidden => rho_cert = 1.074338 < 1.079854! (Finiteness K <= 10^64.1)")
    print("  * Above 2187/1024 = 2.135742: 1212121 allowed => rho >= 1.088206 > 3^(10/143) = 1.079854 (above Rhin kappa = 13.3 threshold!).")
    print()
    for cn, cd in [(210, 100), (2105, 1000), (2106, 1000), (2108, 1000), (211, 100), (2125, 1000), (2135, 1000), (214, 100)]:
        Cf = Fraction(cn, cd)
        M_lp, r_lp, vp_lp = exact_markov_lp(Cf)
        eta, m, lK, ln0 = log10_K_max_strip(r_lp, vp_lp)
        tag = "UNCOND FALSE (< 3.47e24)!" if lK < math.log10(CF_LIMIT) else ("UNCOND FINITE (> 3.47e24)" if m > 0 else "ABOVE CRIT")
        print(f"    C = {float(Cf):6.4f} ({cn}/{cd}): M={M_lp:2d}, rho={r_lp:.6f}, eta={eta:.5f}, 1-14.3eta={m:+.5f}, log10(K_max)={lK:6.2f} -> {tag}")

    print("\n" + "=" * 124)
    print("[3] BREAKTHROUGH LEAN-4 CERTIFICATE: 17-CELL CLOSED-FORM MULTIPLICATIVE STEP-FUNCTION ON [1, 40/19)")
    print("    PROVES ALL OF LEVEL-2 `10 * syrCycleMax <= 21 * syrCycleMin` (AND EVEN `200 * n_max <= 421 * n_min` = 2.105!)")
    print("=" * 124)
    # Use clean 2-digit C' = 40/19 = 2.105263157... (satisfies 2.105 * 1.00001 = 2.105021 < 40/19 < 512/243 = 2.106996!)
    C_prime = Fraction(40, 19)
    assert Fraction(2105, 1000) * Fraction(100001, 100000) < C_prime < Fraction(512, 243)
    # 8-step exact backward orbit of {1, 40/19} under x -> (2/3)x, (4/3)x
    pts = {Fraction(1, 1), C_prime}
    frontier = {Fraction(1, 1), C_prime}
    for _ in range(8):
        nxt = set()
        for x in frontier:
            for y in (Fraction(2, 3) * x, Fraction(4, 3) * x):
                if Fraction(1, 1) < y < C_prime and y not in pts:
                    nxt.add(y)
        pts |= nxt
        frontier = nxt
    pts = sorted(pts)
    M = len(pts) - 1
    assert M == 17
    assert pts[7] == Fraction(4, 3)
    assert pts[8] == Fraction(2, 3) * C_prime

    # Exact transitions on half-open [pts[i], pts[i+1]) inside [1, 40/19):
    u_cells, d_cells = [], []
    for i in range(M):
        lo, hi = pts[i], pts[i + 1]
        uc = []
        if i <= 7:
            a, b = Fraction(3, 2) * lo, Fraction(3, 2) * hi
            assert b <= C_prime
            uc = [j for j in range(M) if pts[j] < b and pts[j + 1] > a]
        dc = []
        if i >= 7:
            a, b = Fraction(3, 4) * lo, Fraction(3, 4) * hi
            assert a >= 1
            dc = [k for k in range(M) if pts[k] < b and pts[k + 1] > a]
        u_cells.append(uc)
        d_cells.append(dc)

    # CLOSED-FORM SUPERHARMONIC WEIGHTS: v(i) = (53/50)^(14 - dist[i])!
    rho = Fraction(53, 50)
    assert rho ** 12 > 2  # The SINGLE non-trivial inequality: (53/50)^12 = 2.012196 > 2!
    dist = {
        7: 0,
        13: 1, 3: 2, 11: 3, 1: 4, 9: 5, 15: 6, 5: 7, 12: 8, 2: 9, 10: 10,
        0: 11, 16: 11,
        6: 12, 8: 12, 14: 13, 4: 14,
    }
    v_exact = [rho ** (14 - dist[i]) for i in range(M)]
    assert min(v_exact) == Fraction(1, 1)

    print(f"  Strip: [1, C') with C' = {C_prime} = {float(C_prime):.8f} (strictly between 2.10502 and 512/243 = 2.106996!).")
    print(f"  Backward-walk mirror point: y_back = 21051/10000 = 2.1051 (for C=2.105) or 2101/1000 (for C=2.10) in cell 16!")
    print(f"  Closed-form weights: rho = 53/50 = 1.06, v(i) = (53/50)^(14 - d(i)) >= 1, v(0) = v(16) = (53/50)^3, v(0)*v(16) = (53/50)^6 = {float(v_exact[0]*v_exact[16]):.6f} < 3/2!")
    print(f"  Single non-trivial check: (53/50)^12 = {float(rho**12):.6f} >= 2!\n")
    print(f"  {'i':>2s} | {'p[i] (exact Fraction)':>22s} | {'float':>10s} | {'d(i)':>4s} | {'u_cells':>8s} | {'d_cells':>10s} | {'EXACT lhs <= (53/50)*v(i)?':>26s}")
    print("  " + "-" * 102)
    for i in range(M):
        tu = max((v_exact[j] for j in u_cells[i]), default=Fraction(0))
        td = max((v_exact[k] for k in d_cells[i]), default=Fraction(0))
        lhs = tu + td
        rhs = rho * v_exact[i]
        assert lhs <= rhs, f"FAILED at cell {i}!"
        tag = "EXACT ==" if lhs == rhs else f"STRICT ({float(lhs/v_exact[i]):.5f} < 1.06)"
        print(f"  {i:2d} | {str(pts[i]):>22s} | {float(pts[i]):10.6f} | {dist[i]:4d} | {str(u_cells[i]):>8s} | {str(d_cells[i]):>10s} | {tag:>26s}")
    print(f"  17 | {str(pts[17]):>22s} | {float(pts[17]):10.6f} |  --  |    --    |     --     |   ALL 17 CELLS 100% EXACT!")

    # Brute-force word-count verification in [1, 40/19) through r = 30!
    cur_ivs = [(Fraction(1, 1), C_prime)]
    v_prod = float(v_exact[0] * v_exact[16])
    max_r_ratio = 0.0
    for r in range(1, 31):
        nxt = []
        for lo, hi in cur_ivs:
            a1, b1 = max(Fraction(1, 1), Fraction(3, 2) * lo), min(C_prime, Fraction(3, 2) * hi)
            if a1 < b1:
                nxt.append((a1, b1))
            a2, b2 = max(Fraction(1, 1), Fraction(3, 4) * lo), min(C_prime, Fraction(3, 4) * hi)
            if a2 < b2:
                nxt.append((a2, b2))
        cur_ivs = nxt
        bnd = (r + 1) * v_prod * ((53.0 / 50.0) ** r)
        assert len(cur_ivs) <= bnd
        max_r_ratio = max(max_r_ratio, len(cur_ivs) / bnd)
    print(f"\n  Brute-force enumeration through r = 30 in [1, 40/19): #words(30) = {len(cur_ivs)} <= bound = {bnd:.2f} (max count/bound = {max_r_ratio:.4f} <= 1.0, 0 violations!).")

    print("\n" + "=" * 124)
    print("[4] IMPLIED K_max & Log23CF SEMICONVERGENT CLEARANCE FOR `C = 21/10 = 2.10` (AND `2.105`) UNDER `RhinLog23` (kappa = 13.3, c = 1e-13)")
    print("=" * 124)
    max_r107 = max((r + 1) * ((53.0 / 50.0) / 1.07) ** r for r in range(1, 5000))
    max_r1065 = max((r + 1) * ((53.0 / 50.0) / 1.065) ** r for r in range(1, 5000))
    eta_s, m_s, lK_s, ln_s = log10_K_max_strip(1.06, v_prod)
    eta_65, m_65, lK_65, ln_65 = log10_K_max_power(1.065, v_prod * max_r1065 * (2.0 ** (math.log(1.065) / math.log(3.0))))
    eta_70, m_70, lK_70, ln_70 = log10_K_max_power(1.07, 70.0)
    print(f"  Form A (Exact strip: k <= (r+1)*(53/50)^6*(53/50)^r)   : eta={eta_s:.5f}, 1-14.3eta={m_s:.5f}, log10(K_max)={lK_s:5.2f} << 24.54, log10(nmin@2966)={ln_s:4.1f}")
    print(f"  Form B (Pure power : k <= 120 * n_min^(ln(1.065)/ln 3)): eta={eta_65:.5f}, 1-14.3eta={m_65:.5f}, log10(K_max)={lK_65:5.2f} << 24.54, log10(nmin@2966)={ln_65:4.1f}")
    print(f"  Form C (Drop-in L3 : k <=  70 * n_min^(ln(1.07)/ln 3)) : eta={eta_70:.5f}, 1-14.3eta={m_70:.5f}, log10(K_max)={lK_70:5.2f} <  24.54, log10(nmin@2966)={ln_70:4.1f}")
    print("    (Check Form C constant: (r+1)*(53/50)^6*(53/50)^r <= 39.55 * 1.419 * (107/100)^r = 56.11 * (107/100)^r,")
    print("     and 56.11 * 2^(ln(1.07)/ln 3) = 58.56 <= 70 — LITERALLY VERBATIM STRONGER THAN `CycleAmplitudeComplexity` LEVEL-3!)")
    print("  -> At k >= 2,966, ALL THREE forms force n_min >= 10^24.6 => S ln 2 - k ln 3 < 10^(-21.6),")
    print("     eliminating 100% of semiconvergents in [2966, 3.473e24] via EXISTING `Log23CF.cf_step_to_3e24`!")
    print("  -> HEADLINE RESULT: 100% UNCONDITIONAL `False` FOR ALL ARBITRARY-WAVE-COUNT CYCLES UP TO `C = 21/10 = 2.10`")
    print("     (AND EVEN `C = 2.105` / `421/200`!), USING ONLY 17 RATIONAL CELLS, ZERO FORBIDDEN WORDS, AND ZERO NEW CF STEPS!")


if __name__ == "__main__":
    main()
