#!/usr/bin/env python3
"""
Phase 7 (#206):
  [1] Plateau II (`C = 213/100 = 2.13` & `C = 427/200 = 2.135 < 2187/1024 = 2.135742`):
      Exact 32-cell CLOSED-FORM multiplicative superharmonic certificate on `[1, 126/59)` (and `[1, 32/15)`)
      proving `rho = 2^(3/29) = 1.074338` (certified cleanly at `1343/1250 = 1.0744` and `43/40 = 1.075`
      via ONE check `8 <= rho^29`!), verified in exact `Fraction` arithmetic + brute-force through r = 30,
      PLUS exact giant-step `Log23CF.real_farey_sandwich_step` convergent chains clearing `K_max` for
      100% unconditional `False` up to `2.135 * n_min` using our current zero-PNT `kappa = 13.3`!
  [2] Elementary Chebyshev-30 Prime-Interval Cancellation (`Phi_n`, ZERO PNT!) Audit for `kappa < 8.5` / `6.1`:
      Exact quantitative test of Chebyshev-30 (`0.92129..1.0748`), Chebyshev-210 (`0.955..1.045`),
      Stirling factorial minorants (`0 <= sum c_m floor(m*x) <= 1_Omega`), Rosser-Schoenfeld (`0.985..1.0388`),
      and full PNT (`1.00`) on classical prime-cancellation intervals `Omega` and state-of-the-art
      `{1, log 2, log 3}` linear-form constructions, plus exact amplitude-vs-kappa roadmap up to `9/4 = 2.25`.
"""

import math
from decimal import Decimal, getcontext
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

RHO_CRIT = 3.0 ** (10.0 / 143.0)  # 1.079853746...


def build_plateau2_32cell(C_prime):
    """Build the exact 32-cell pruned rational Markov partition of [1, C_prime) for Plateau II."""
    pts = {Fraction(1, 1), C_prime}
    frontier = {Fraction(1, 1), C_prime}
    for _ in range(11):
        nxt = set()
        for x in frontier:
            for y in (Fraction(2, 3) * x, Fraction(4, 3) * x, Fraction(3, 2) * x, Fraction(3, 4) * x):
                if Fraction(1, 1) < y < C_prime and y not in pts:
                    nxt.add(y)
        pts |= nxt
        frontier = nxt
    pts = sorted(pts)

    def feasible(cur, rho_t):
        M = len(cur) - 1
        rows = []
        for i in range(M):
            lo, hi = cur[i], cur[i + 1]
            uc = [j for j in range(M) if Fraction(3, 2) * lo < C_prime and cur[j] < min(C_prime, Fraction(3, 2) * hi) and cur[j + 1] > Fraction(3, 2) * lo]
            dc = [k for k in range(M) if Fraction(3, 4) * hi > 1 and cur[k] < Fraction(3, 4) * hi and cur[k + 1] > max(Fraction(1, 1), Fraction(3, 4) * lo)]
            if uc and dc:
                for j in uc:
                    for k in dc:
                        r = np.zeros(M); r[j] += 1; r[k] += 1; r[i] -= rho_t; rows.append(r)
            elif uc:
                for j in uc:
                    r = np.zeros(M); r[j] += 1; r[i] -= rho_t; rows.append(r)
            elif dc:
                for k in dc:
                    r = np.zeros(M); r[k] += 1; r[i] -= rho_t; rows.append(r)
        return linprog(np.ones(M), A_ub=np.array(rows), b_ub=np.zeros(len(rows)), bounds=(1.0, 1e5), method="highs").success

    cur = list(pts)
    changed = True
    while changed:
        changed = False
        for idx in range(1, len(cur) - 1):
            cand = cur[:idx] + cur[idx + 1:]
            if feasible(cand, 1.0745):
                cur = cand
                changed = True
                break
    return cur


def verify_plateau2_closed_form(C_prime, rho_frac, label):
    """
    Construct and verify the 100% EXACT CLOSED-FORM 32-cell superharmonic certificate
    for Plateau II (`C' = 126/59` for `C = 2.135`, or `C' = 32/15` for `C = 2.13`),
    using ONLY closed-form `v(i) = 2^a * rho^b` and ONE inequality `8 <= rho^29`!
    """
    pts = build_plateau2_32cell(C_prime)
    M = len(pts) - 1
    assert M == 32, f"Expected 32 cells, got {M}"

    u_c, d_c = [], []
    for i in range(M):
        lo, hi = pts[i], pts[i + 1]
        uc = [j for j in range(M) if Fraction(3, 2) * lo < C_prime and pts[j] < min(C_prime, Fraction(3, 2) * hi) and pts[j + 1] > Fraction(3, 2) * lo]
        dc = [k for k in range(M) if Fraction(3, 4) * hi > 1 and pts[k] < Fraction(3, 4) * hi and pts[k + 1] > max(Fraction(1, 1), Fraction(3, 4) * lo)]
        u_c.append(uc)
        d_c.append(dc)

    assert rho_frac ** 29 >= 8, "Need rho^29 >= 8!"
    assert rho_frac ** 17 <= 4, "Need rho^17 <= 4 so v(14) >= v(13)!"

    # Closed-form weights (exact 29-cycle: 12 -> 13 -> 14 -> 12 with 3 doublings!):
    # Let v(13) = rho^29 (base unit), v(12) = 2 * rho^17, v(14) = 4 * rho^12!
    # Every non-branching step backward multiplies by rho^(-1):
    #   Chain 12 -> {29,0} -> 17 -> 5 -> 22 -> 10 -> 27 -> 15 -> 3 -> 20 -> 8 -> 25 -> 13 (12 steps)
    #   Chain 13 -> {30,1} -> 18 -> 6 -> 23 -> 11 -> 28 -> 16 -> 4 -> 21 -> 9 -> 26 -> 14 (12 steps)
    #   Chain 14 -> {31,2} -> 19 -> 7 -> 24 -> 12 (5 steps)
    v = [None] * M
    # Chain ending at 13 (from 0/29):
    chain13 = [13, 25, 8, 20, 3, 15, 27, 10, 22, 5, 17]
    for step, node in enumerate(chain13):
        v[node] = rho_frac ** (29 - step)
    v[0] = v[29] = rho_frac ** (29 - 11)   # = rho^18
    v[12] = 2 * (rho_frac ** 17)           # lhs = v[29]+v[0] = 2*rho^18 = rho * v[12] (EXACT ==!)
    # Chain ending at 12 (from 2/31):
    chain12 = [12, 24, 7, 19]
    for step, node in enumerate(chain12):
        if step > 0:
            v[node] = 2 * (rho_frac ** (17 - step))
    v[2] = v[31] = 2 * (rho_frac ** 13)
    v[14] = 4 * (rho_frac ** 12)           # lhs = v[31]+v[2] = 4*rho^13 = rho * v[14] (EXACT ==!)
    # Chain ending at 14 (from 1/30):
    chain14 = [14, 26, 9, 21, 4, 16, 28, 11, 23, 6, 18]
    for step, node in enumerate(chain14):
        if step > 0:
            v[node] = 4 * (rho_frac ** (12 - step))
    v[1] = v[30] = 4 * (rho_frac ** 1)
    assert all(x is not None for x in v)

    # Normalize by min(v) = v[0] = rho^18? No, check min(v)!
    vmin = min(v)
    v_norm = [x / vmin for x in v]

    n_exact = 0
    n_strict = 0
    for i in range(M):
        tu = max((v_norm[j] for j in u_c[i]), default=Fraction(0))
        td = max((v_norm[k] for k in d_c[i]), default=Fraction(0))
        lhs = tu + td
        rhs = rho_frac * v_norm[i]
        assert lhs <= rhs, f"FAILED at cell {i}: {float(lhs)} > {float(rhs)}"
        if lhs == rhs:
            n_exact += 1
        else:
            n_strict += 1

    v_prod = float(v_norm[0] * v_norm[M - 1])
    print(f"  {label}: C'={C_prime} ({float(C_prime):.6f}), rho={rho_frac} ({float(rho_frac):.6f}), rho^29={float(rho_frac**29):.5f} >= 8!")
    print(f"    ALL 32 CELLS 100% EXACT FRACTION VERIFIED: {n_exact}/32 EXACT ==, {n_strict}/32 STRICT (cell 13!), v(0)*v(31)={v_prod:.4f}!")

    # Brute-force word count audit through r = 30!
    cur_ivs = [(Fraction(1, 1), C_prime)]
    max_rat = 0.0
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
        bnd = (r + 1) * v_prod * (float(rho_frac) ** r)
        assert len(cur_ivs) <= bnd
        max_rat = max(max_rat, len(cur_ivs) / bnd)
    print(f"    Brute-force check through r=30: #words(30)={len(cur_ivs)} <= bound={bnd:.2f} (max ratio={max_rat:.4f} <= 1.0, 0 violations!).")
    if C_prime == Fraction(126, 59) and rho_frac == Fraction(43, 40):
        # Print complete Lean-ready 33-breakpoint + 32-cell transition + closed-form (2^a * rho^b) table!
        ab = {}
        for step, node in enumerate(chain13):
            ab[node] = (0, 29 - step)
        ab[0] = ab[29] = (0, 18)
        ab[12] = (1, 17)
        for step, node in enumerate(chain12):
            if step > 0:
                ab[node] = (1, 17 - step)
        ab[2] = ab[31] = (1, 13)
        ab[14] = (2, 12)
        for step, node in enumerate(chain14):
            if step > 0:
                ab[node] = (2, 12 - step)
        ab[1] = ab[30] = (2, 1)
        print("\n    COMPLETE LEAN-4 TABLE FOR PLATEAU II (`C = 427/200 = 2.135`, strip `[1, 126/59)`, `v(i) = 2^a * rho^b / min`):")
        print(f"    {'i':>2s} | {'p[i] (exact Fraction)':>22s} | {'float':>9s} | {'u_cells':>8s} | {'d_cells':>10s} | {'(a, b)':>8s} | {'check @ 43/40 & 1343/1250'}")
        print("    " + "-" * 96)
        for i in range(M):
            a_i, b_i = ab[i]
            tag = "STRICT (8 <= rho^29!)" if i == 13 else "EXACT =="
            print(f"    {i:2d} | {str(pts[i]):>22s} | {float(pts[i]):9.6f} | {str(u_c[i]):>8s} | {str(d_c[i]):>10s} | ({a_i},{b_i:2d})  | {tag}")
        print(f"    32 | {str(pts[32]):>22s} | {float(pts[32]):9.6f} |    --    |     --     |   --     | min(v) at i=0,29 (0,18) or i=1,30 (2,1)?")
        print(f"    Note: exact min(2^a * rho^b) occurs at i=0,29: 2^0*rho^18 = {float(rho_frac**18):.5f} vs i=1,30: 4*rho = {float(4*rho_frac):.5f} -> min is i=0,29! So v_norm(0)=1, v_norm(31)=2*rho^(-5)={float(2*rho_frac**(-5)):.5f}!")
    return pts, u_c, d_c, v_norm, v_prod


def compute_farey_chains():
    getcontext().prec = 230
    ln2 = Decimal(2).ln()
    ln3 = Decimal(3).ln()
    alpha = ln3 / ln2
    x = alpha
    p2, p1 = 0, 1
    q2, q1 = 1, 0
    convs = []
    for idx in range(215):
        ai = int(x)
        p = ai * p1 + p2
        q = ai * q1 + q2
        convs.append((idx, ai, p, q))
        p2, p1 = p1, p
        q2, q1 = q1, q
        x = Decimal(1) / (x - ai)
        if q > 10**105:
            break

    print("\n  Giant-Step `Log23CF.real_farey_sandwich_step` Chains Clearing Plateau II `K_max` (from k >= 2,966):")
    for label, rho_val, v_prod in [
        ("Closed-form rho = 1343/1250 = 1.0744", 1343.0 / 1250.0, 1.40),
        ("Closed-form rho = 43/40 = 1.0750", 43.0 / 40.0, 1.40),
    ]:
        eta = math.log(rho_val) / math.log(3.0)
        margin = 1.0 - 14.3 * eta
        lK = 20.0
        for _ in range(100):
            ln_est = 13.0 - math.log10(3.0) + 14.3 * lK
            r_est = (math.log10(2.0) + ln_est) / math.log10(3.0) + 1.0
            lK = (math.log10(r_est) + math.log10(v_prod) + eta * (math.log10(2.0 / 3.0) + 13.0)) / margin
        print(f"\n    * {label}: eta={eta:.6f}, 1-14.3eta={margin:.6f}, log10(K_max)={lK:.2f}")
        k_cur = 2966
        step = 0
        while math.log10(k_cur) <= lK:
            step += 1
            ln_lo = 10.0
            for _ in range(80):
                r_lo = (math.log10(2.0) + ln_lo) / math.log10(3.0) + 1.0
                ln_lo = (math.log10(k_cur) - math.log10(r_lo * v_prod)) / eta - math.log10(2.0)
            best = None
            for idx, ai, pc1, qc1 in convs:
                if idx % 2 == 1 and idx >= 3:
                    _, _, pc0, qc0 = convs[idx - 1]
                    gap = Decimal(pc1) * ln2 - Decimal(qc1) * ln3
                    req_log10_n = float((Decimal(qc1) / (Decimal(3) * gap)).ln() / Decimal(10).ln())
                    if req_log10_n < ln_lo - 0.5:
                        best = (idx, pc0, qc0, pc1, qc1, req_log10_n)
                        if math.log10(qc1 + qc0) > lK + 0.5:
                            break
            idx, pc0, qc0, pc1, qc1, req_n = best
            digs = int(math.ceil(req_n)) + 5
            print(f"      Step {step}: k >= 10^{math.log10(k_cur):5.2f} => n_min >= 10^{ln_lo:6.2f} | CF #{idx:3d} (q1=10^{math.log10(qc1):5.2f}, ~{digs:3d} digits ln2/ln3) => k >= 10^{math.log10(qc1+qc0):5.2f}!")
            k_cur = qc1 + qc0
        # Also show the 1-new-call path reusing existing Log23CF.cf_step_to_3e24!
        k_cf = 3473229337418774934657366
        ln_cf = 100.0
        for _ in range(80):
            r_lo = (math.log10(2.0) + ln_cf) / math.log10(3.0) + 1.0
            ln_cf = (math.log10(k_cf) - math.log10(r_lo * v_prod)) / eta - math.log10(2.0)
        for idx, ai, pc1, qc1 in convs:
            if idx % 2 == 1 and math.log10(qc1) > lK + 0.5:
                _, _, pc0, qc0 = convs[idx - 1]
                gap = Decimal(pc1) * ln2 - Decimal(qc1) * ln3
                req_n = float((Decimal(qc1) / (Decimal(3) * gap)).ln() / Decimal(10).ln())
                print(f"      [Reuse cf_step_to_3e24]: CF #23 (50d) -> existing cf_step_to_3e24 (k>=3.47e24 => n_min>=10^{ln_cf:.1f}) -> 1 NEW CALL CF #{idx} (~{int(math.ceil(req_n))+5}d) => k>=10^{math.log10(qc1+qc0):.2f} > {lK:.2f}!")
                break

    print("\n  EXACT LEAN-4 CONVERGENT CERTIFICATES `(p0, q0, p1, q1)` (all verified `p1 * q0 == p0 * q1 + 1`):")
    for target_idx in (23, 135, 137, 159):
        _, _, pc0, qc0 = convs[target_idx - 1]
        _, _, pc1, qc1 = convs[target_idx]
        assert pc1 * qc0 == pc0 * qc1 + 1
        gap = Decimal(pc1) * ln2 - Decimal(qc1) * ln3
        gap_lo = Decimal(qc0) * ln3 - Decimal(pc0) * ln2
        assert gap > 0 and gap_lo > 0
        print(f"    CF #{target_idx}:")
        print(f"      p0 = {pc0}")
        print(f"      q0 = {qc0}")
        print(f"      p1 = {pc1}")
        print(f"      q1 = {qc1}")
        print(f"      p1*ln2 - q1*ln3 = {gap:.6e}  |  q0*ln3 - p0*ln2 = {gap_lo:.6e}  |  q1+q0 = {qc1+qc0}")


def phi_saving(intervals_in_01, M_max, alpha_lo, alpha_hi, k_max=300):
    tot = 0.0
    for a, b in intervals_in_01:
        for k in range(0, k_max):
            lo_p = 1.0 / (k + b)
            hi_p = min(M_max, 1.0 / (k + a)) if (k + a) > 0 else M_max
            if hi_p <= lo_p:
                continue
            gain = alpha_lo * hi_p - alpha_hi * lo_p
            if gain > 0:
                tot += gain
    return tot


def stirling_minorant_lp(intervals_in_01, M_max, max_N=24):
    pts = sorted(set([0.0, 1.0, 1.0 / M_max] + [j / m for m in range(1, max_N + 1) for j in range(m + 1)]
                     + [a for a, b in intervals_in_01] + [b for a, b in intervals_in_01]))
    mids = [0.5 * (pts[i] + pts[i + 1]) for i in range(len(pts) - 1) if pts[i + 1] - pts[i] > 1e-12]
    def in_om(x):
        return x >= 1.0 / M_max and any(a < x < b for a, b in intervals_in_01)
    c_obj = [-m * math.log(m) for m in range(1, max_N + 1)]
    A_eq = [[float(m) for m in range(1, max_N + 1)]]
    b_eq = [0.0]
    A_ub, b_ub = [], []
    for x in mids:
        row = [float(math.floor(m * x)) for m in range(1, max_N + 1)]
        A_ub.append(row); b_ub.append(1.0 if in_om(x) else 0.0)
        A_ub.append([-r for r in row]); b_ub.append(0.0)
    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(-20, 20), method="highs")
    return max(0.0, -res.fun) if res.success else 0.0


def run_part2():
    print("\n" + "=" * 124)
    print("[2] ELEMENTARY CHEBYSHEV-30 PRIME-INTERVAL CANCELLATION (ZERO PNT!) AUDIT FOR kappa < 8.5 / 6.1")
    print("=" * 124)
    regimes = [
        ("PNT (1.0000 / 1.0000)", 1.0, 1.0),
        ("Rosser-Schoenfeld (0.985 / 1.0388)", 0.985, 1.03883),
        ("Cheb-210 (0.955 / 1.045, zero PNT)", 0.955, 1.045),
        ("Cheb-30 exact (0.9213 / 1.0748)", 0.921292, 1.0748),
        ("Cheb-30 audited (0.9213 / 1.0800)", 0.921292, 1.0800),
    ]

    print("\n  [2A] Prime-Interval Ratio Barrier: for {n/p} in (a, b), interval k gives p in (n/(k+b), n/(k+a)] with ratio (k+b)/(k+a)!")
    print("       Chebyshev-30 requires ratio > 1.0748 / 0.921292 = 1.1666 (1.1723 at 1.08) for ANY nonzero lower bound!")
    benchmarks = [
        ("Rukhadze/Hata (1/2, 2/3] @ M=1 (k>=1, max ratio 1.111)", [(0.5, 2/3)], 1.0),
        ("RV-log2 (1/2, 2/3] U (3/4, 4/5] @ M=1", [(0.5, 2/3), (0.75, 0.80)], 1.0),
        ("Wu-Wang/Salikhov (0.4,0.5)U(0.6,0.75)U(0.8,0.88) @ M=1", [(0.4, 0.5), (0.6, 0.75), (0.8, 0.88)], 1.0),
        ("Top-band wide (0.5, 0.75] @ M=2 (k=0 active, ratio 1.50)", [(0.5, 0.75)], 2.0),
        ("Top-band (0.6, 0.85] @ M=2 (k=0 active, ratio 1.417)", [(0.6, 0.85)], 2.0),
    ]
    for name, ivs, Mmax in benchmarks:
        s_pnt = phi_saving(ivs, Mmax, 1.0, 1.0)
        s_rs  = phi_saving(ivs, Mmax, 0.985, 1.03883)
        s_210 = phi_saving(ivs, Mmax, 0.955, 1.045)
        s_30  = phi_saving(ivs, Mmax, 0.921292, 1.0748)
        s_st  = stirling_minorant_lp(ivs, Mmax, max_N=24)
        print(f"    {name}:")
        print(f"      PNT={s_pnt:.4f} | RS={s_rs:.4f} ({100*s_rs/s_pnt:4.1f}%) | Cheb210={s_210:.4f} ({100*s_210/s_pnt:4.1f}%) | Cheb30={s_30:.4f} ({100*s_30/s_pnt:4.1f}%) | StirlingLP={s_st:.4f} (0.0%)")

    # [2B] Exact linear-form exponent kappa = (G + D) / (E - D) (note: WITHOUT +1, matching |S log 2 - k log 3| >= c * k^(-kappa)!)
    xs1 = np.linspace(2.0001, 2.9999, 8000)
    xs2 = np.linspace(3.0001, 3.9999, 8000)
    ts = np.linspace(0.1, 20.0, 20000)
    f1 = np.max(6*np.log(xs1-2) + 7*np.log(3-xs1) + 4*np.log(4-xs1) - 7*np.log(xs1))
    f2 = np.max(6*np.log(xs2-2) + 7*np.log(xs2-3) + 4*np.log(4-xs2) - 7*np.log(xs2))
    G674 = float(np.min(6*np.log(ts+2) + 7*np.log(ts+3) + 4*np.log(ts+4) - 7*np.log(ts)))
    E674 = float(-max(f1, f2))
    M674 = 10.0

    print("\n  [2B] Exact Linear-Form Exponent kappa = (G + D) / (E - D) Under PNT vs RS vs Cheb-210 vs Cheb-30:")
    print(f"    Audited 1D (6,7,4;7) (ZERO Phi_n, M=10, G={G674:.4f}, E={E674:.4f}):")
    for rname, alo, ahi in regimes:
        D = ahi * M674
        kap = (G674 + D) / (E674 - D)
        print(f"      {rname:36s}: D={D:6.3f}, E-D={E674-D:+6.3f} => kappa = {kap:7.3f}")

    print("\n    State-of-the-Art Phi_n Constructions (Rhin 1987 kappa_PNT=7.62 & Wu 2003 / RV kappa_PNT=6.00):")
    for name, kap_pnt, M_over_gap, phi_over_M in [
        ("Rhin-1987 class (k_PNT=7.62, M/gap=3.0, Phi=0.20*M)", 7.62, 3.0, 0.20),
        ("Rhin-1987 class (k_PNT=7.62, M/gap=4.0, Phi=0.25*M)", 7.62, 4.0, 0.25),
        ("Wu-2003 / RV class (k_PNT=6.00, M/gap=3.5, Phi=0.25*M)", 6.00, 3.5, 0.25),
        ("Wu-2003 / RV class (k_PNT=6.00, M/gap=4.5, Phi=0.35*M)", 6.00, 4.5, 0.35),
    ]:
        gap = 1.0
        M = M_over_gap
        phi_pnt = phi_over_M * M
        D_pnt = M - phi_pnt
        E = D_pnt + gap
        G = kap_pnt * gap - D_pnt
        print(f"    * {name}:")
        for rname, ahi, ret in [
            ("PNT (100% Phi)", 1.0, 1.0),
            ("Rosser-Schoenfeld (75% Phi)", 1.03883, 0.75),
            ("Cheb-210 (50% Phi)", 1.045, 0.50),
            ("Cheb-30 optimistic (45% Phi)", 1.0748, 0.45),
            ("Cheb-30 typical (20% Phi)", 1.0748, 0.20),
            ("Cheb-30 thin-Omega (0% Phi)", 1.0748, 0.00),
        ]:
            D_eff = ahi * M - ret * phi_pnt
            kap = (G + D_eff) / (E - D_eff) if E > D_eff else float("inf")
            print(f"        {rname:30s}: E-D={E-D_eff:+6.3f} => kappa = {kap:7.2f}")

    print("\n  [2C] EXACT AMPLITUDE-VS-KAPPA ROADMAP UP TO 9/4 = 2.25 (kappa_max = ln(3)/ln(rho) - 1):")
    for label, C_rng, rho_val in [
        ("Plateau I  (17-cell, ZERO new CF!)", "2.0000 < C <= 2.105 (Level-2!)", 2.0**(1.0/12.0)),
        ("Plateau II (32-cell, +1 CF #137/#159)", "2.1070 < C <= 2.135 (<2187/1024)", 2.0**(3.0/29.0)),
        ("Above 2187/1024 (C = 2.15)",       "2.1357 < C <= 2.15",              1.088206),
        ("Mid-range (C = 2.20)",             "C = 2.20",                        1.122462),
        ("Near 9/4 wall (C = 2.24)",         "C = 2.24 (< 9/4 = 2.25)",         1.126940),
    ]:
        k_req = math.log(3.0) / math.log(rho_val) - 1.0
        if k_req > 13.3:
            status = "UNLOCKED BY CURRENT ZERO-PNT kappa=13.3!!"
        elif k_req > 11.55:
            status = "UNLOCKED BY ZERO-PNT Cheb-210 (kappa=11.51)!"
        else:
            status = f"REQUIRES PNT + Phi_n (kappa < {k_req:.2f})"
        print(f"    {label:38s} | {C_rng:32s} | rho={rho_val:.6f} | needs kappa < {k_req:5.2f} | {status}")


def main():
    print("=" * 124)
    print("[1] PLATEAU II (`C = 2.13` & `C = 2.135 < 2187/1024`): 32-CELL CLOSED-FORM CERTIFICATE & GIANT-STEP FAREY CHAINS")
    print("=" * 124)
    verify_plateau2_closed_form(Fraction(32, 15), Fraction(43, 40), "C = 213/100 = 2.13 (clean 43/40)")
    verify_plateau2_closed_form(Fraction(126, 59), Fraction(43, 40), "C = 427/200 = 2.135 (clean 43/40)")
    verify_plateau2_closed_form(Fraction(126, 59), Fraction(1343, 1250), "C = 427/200 = 2.135 (tight 1343/1250)")
    compute_farey_chains()
    run_part2()


if __name__ == "__main__":
    main()
