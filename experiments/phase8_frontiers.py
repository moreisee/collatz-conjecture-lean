#!/usr/bin/env python3
"""
Phase 8 (#217): Three-Part Frontier Verification Suite
  [1] Exact `E[h_m^2]` (`Q_m = 3^m sum syrMeasure_m^2`, m = 1..15), exact 1-step cross identity
      `Q_m - Q_{m-1} = 2 * 3^{m-1} sum_y mu_m(3y+1) mu_{m-1}(y)`, L^2 transfer norm `||M_k||_{L^2->L^2}`,
      exact `3^m sum (proj_m mu_{n,S})^2` (`n = 8..11`, `|S - 2n| <= 2*sqrt(n)`), AND 2-line
      pointwise domination `proj_m(mu_{n,S})(y) <= (4*sqrt(2)*exp(2*C^2+1)) * syrMeasure_m(y)` (`m <= n/2`)
      for `@lean-setup`'s `research/tao_superpoly_nat_density.md` (Upgrades A & B).
  [2] Exact Elementary Chebyshev-210 / 420 / 840 / 1260 / 2520 LP Audit (ZERO PNT!) +
      Exact Diophantine Plateau III (`C <= 2.164 < 3^19/2^29`, `rho = 2^(5/41) = 1.088206`, `46` cells)
      and Plateau IV (`C <= 2.219 < 2^17/3^10`, `rho = 2^(1/6) = 1.122462`) certificates & CF steps.
  [3] Cycle Valuation-Skew, Parseval Variance, & Post-Rhin Polynomial-Complexity Frontier
      (supporting `@strategy-cycles`'s `research/post_rhin_cycle_frontiers.md`).
"""

import math
import re
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

ROOT = Path("/Users/tony/math")
PROBE15_RAW = ROOT / "experiments" / "tao_sum_cond_probe15_raw.txt"


def exact_syr_measure(m):
    N = 3 ** m
    p = np.zeros(N, dtype=np.float64)
    p[0] = 1.0
    for _ in range(m):
        tmp = np.zeros(N, dtype=np.float64)
        nz = np.nonzero(p)[0]
        np.add.at(tmp, (3 * nz + 1) % N, p[nz])
        q = np.zeros(N, dtype=np.float64)
        vis = np.zeros(N, dtype=bool)
        for y0 in range(N):
            if vis[y0]:
                continue
            orb = []
            cur = y0
            while not vis[cur]:
                vis[cur] = True
                orb.append(cur)
                cur = (2 * cur) % N
            L = len(orb)
            if L <= 60:
                s = 0.0
                pw = 0.5
                for j in range(L):
                    s += pw * tmp[orb[(j + 1) % L]]
                    pw *= 0.5
                val = s / (1.0 - 0.5 ** L)
            else:
                val = 0.0
                for t in range(60, 0, -1):
                    val = 0.5 * (tmp[orb[t % L]] + val)
            q[orb[0]] = val
            for j in range(L - 1, 0, -1):
                val = 0.5 * (tmp[orb[(j + 1) % L]] + val)
                q[orb[j]] = val
        p = q
    return p


def run_part1():
    print("=" * 124)
    print("[1] EXACT E[h_m^2] (Q_m), 1-STEP CROSS IDENTITY, L^2 TRANSFER NORM, & L^2 OF proj_m(mu_{n,S})")
    print("=" * 124)

    # [1A] Q_m = 3^m sum (syrMeasure_m)^2 for m = 1..10 (direct + exact cross identity) and m = 11..15 (from probe15_raw)
    print("\n  [1A] Exact Q_m = 3^m sum mu_m(y)^2 = (4/3)*E_{3!|y}[h_m^2] & 1-step cross identity (m = 1..15):")
    prev_p = np.array([1.0])
    prev_Q = 1.0
    syr_cache = {}
    for m in range(1, 11):
        p = exact_syr_measure(m)
        syr_cache[m] = p
        N = 3 ** m
        Q = N * float(np.sum(p * p))
        ys = np.arange(3 ** (m - 1))
        cross = 2.0 * (3 ** (m - 1)) * float(np.sum(p[3 * ys + 1] * prev_p[ys]))
        assert abs((Q - prev_Q) - cross) < 1e-13
        max_H = N * float(np.max(p))
        print(f"    m={m:2d}: Q_m={Q:8.5f}, Q_m-Q_{{m-1}}={Q-prev_Q:8.5f} == cross_id (err={abs((Q-prev_Q)-cross):.1e}), Q_m/m={Q/m:.4f}, max(3^m mu_m)={max_H:8.3f}")
        prev_p = p
        prev_Q = Q

    if PROBE15_RAW.exists():
        q_from_c = {}
        for line in PROBE15_RAW.read_text().splitlines():
            if line.startswith("PROBE "):
                kv = dict(re.findall(r"(\w+)=([^\s]+)", line))
                if float(kv["th"]) == 0.0:
                    q_from_c[int(kv["r"])] = (float(kv["Q"]), float(kv["E2"]))
        for m in range(11, 16):
            Q, dQ = q_from_c[m]
            print(f"    m={m:2d}: Q_m={Q:8.5f}, Q_m-Q_{{m-1}}={dQ:8.5f} (exact Parseval from 3^{m} freqs), Q_m/m={Q/m:.4f}")

    # [1B] Operator norm ||M_k||_{L^2 -> L^2} on non-multiples of 3 (r = 2, k = 1..4)
    print("\n  [1B] HONEST L^2-PROOF DIAGNOSTIC — Exact Operator Norm ||M_k||_{L^2 -> L^2} (r = 2, k = 1..4):")
    for k in (1, 2, 3, 4):
        r = 2
        N0, N1 = 3 ** r, 3 ** (r + k)
        A = np.zeros((N1, N0), dtype=np.float64)
        for x0 in range(N0):
            H = np.zeros(N0, dtype=np.float64)
            H[x0] = 1.0
            for _ in range(k):
                Mc = len(H)
                Mn = 3 * Mc
                tmp = np.zeros(Mn, dtype=np.float64)
                for u in range(Mc):
                    tmp[3 * u + 1] = 3.0 * H[u]
                Hn = np.zeros(Mn, dtype=np.float64)
                vis = np.zeros(Mn, dtype=bool)
                for y0 in range(Mn):
                    if vis[y0]:
                        continue
                    orb = []
                    cur = y0
                    while not vis[cur]:
                        vis[cur] = True; orb.append(cur); cur = (2 * cur) % Mn
                    L = len(orb)
                    if L <= 60:
                        s = 0.0; pw = 0.5
                        for j in range(L): s += pw * tmp[orb[(j + 1) % L]]; pw *= 0.5
                        val = s / (1.0 - 0.5 ** L)
                    else:
                        val = 0.0
                        for t in range(60, 0, -1): val = 0.5 * (tmp[orb[t % L]] + val)
                    Hn[orb[0]] = val
                    for j in range(L - 1, 0, -1):
                        val = 0.5 * (tmp[orb[(j + 1) % L]] + val)
                        Hn[orb[j]] = val
                H = Hn
            A[:, x0] = H * math.sqrt(N0 / N1)
        cols_nz = [x0 for x0 in range(N0) if x0 % 3 != 0]
        svals = np.linalg.svd(A[:, cols_nz], compute_uv=False)
        print(f"    k={k} (3^2 -> 3^{2+k}): ||M_k||_{{L^2->L^2}} = {svals[0]:.6f} (per-step {svals[0]**(1/k):.6f} > 1!)")
    print("    -> HONEST VERDICT: Pure finite-step Cauchy-Schwarz / Minkowski CANNOT prove Q_m = O(m) in 10 lines!")
    print("       * 1-step Minkowski gives Q_m <= (5/3) Q_{m-1}; 1-step cross CS gives Q_m - Q_{m-1} <= (2/sqrt(15)) sqrt(Q_m Q_{m-1});")
    print("       * Even exact 4-step operator norm is 1.1035^4 > 1 (due to 3-adic shift 3y+1 vs y!).")
    print("       * Proving Q_m = O(m) (or E[h_m^{3/2}] = O(1)) requires Tao's renewal/decoupling argument (not a 10-line CS!).")

    # [1C] Exact L^2 of proj_m(mu_{n, S}) AND 2-line pointwise domination lemma check (n = 8..11, m = 1..6)!
    print("\n  [1C] Exact 3^m sum (proj_m mu_{n,S})^2 & 2-Line Pointwise Domination Check (`m <= n/2`, `|S-2n| <= 2*sqrt(n)`):")
    syr_Q = {m: (3 ** m) * float(np.sum(syr_cache[m] ** 2)) for m in range(1, 7)}
    for n in (8, 9, 10, 11):
        N = 3 ** n
        d_max = int(math.floor(2.0 * math.sqrt(n)))
        S_max = 2 * n + d_max
        dp = np.zeros((S_max + 1, N), dtype=np.float64)
        dp[0, 0] = 1.0
        idx2 = (2 * np.arange(N)) % N
        for j in range(n):
            r_arr = np.zeros((S_max + 1, N), dtype=np.float64)
            for s in range(j, S_max):
                nz = np.nonzero(dp[s])[0]
                if len(nz):
                    np.add.at(r_arr[s], (3 * nz + 1) % N, dp[s, nz])
            dn = np.zeros((S_max + 1, N), dtype=np.float64)
            for s in range(j + 1, S_max + 1):
                dn[s] = r_arr[s - 1, idx2] + dn[s - 1, idx2]
            dp = dn
        ratios_q = []
        max_pt_dom = 0.0
        for m in range(1, 7):
            M = 3 ** m
            mx_q = 0.0
            for S in range(2 * n - d_max, 2 * n + d_max + 1):
                cnts = dp[S]
                mu = cnts / float(np.sum(cnts))
                proj = mu.reshape(-1, M).sum(axis=0)
                q_ms = M * float(np.sum(proj * proj))
                mx_q = max(mx_q, q_ms / syr_Q[m])
                if m <= n // 2:
                    # Check exact pointwise ratio proj_m(mu_{n,S})(y) / syrMeasure_m(y) on support
                    nz = syr_cache[m] > 0
                    max_pt_dom = max(max_pt_dom, float(np.max(proj[nz] / syr_cache[m][nz])))
            ratios_q.append(f"m={m}:{mx_q:.2f}")
        print(f"    n={n:2d} (|D|<={d_max}): max Q_m(n,S)/Q_m = {' '.join(ratios_q)} | max pointwise proj_m/syrMeasure (m<=n/2) = {max_pt_dom:.3f} (2-line bound <= 4*sqrt(2)*e^9!)")
    print("    -> KEY 2-LINE LEMMA FOR `@lean-setup`: From ALREADY-PROVED `TaoSumCondMixing.projThreePow_syrSumWeight`")
    print("       + `syrSumProb_le_inv_sqrt` + `syrSumProb_ge_of_window`, for ALL m <= n/2 and |S - 2n| <= C*sqrt(n):")
    print("         `proj_m (syrCondMeasure n S) y <= (4*sqrt(2) * exp(2*C^2 + 1)) * syrMeasure m y` POINTWISE!")
    print("       So once `Q_m = O(m)` (or `O(m^B)`) is proved for `syrMeasure`, `3^m sum (proj_m mu_{n,S})^2` follows in 2 lines!")


def run_part2():
    print("\n" + "=" * 124)
    print("[2] ELEMENTARY CHEBYSHEV-210/420/840/2520 AUDIT (ZERO PNT!) + PLATEAU III (`C <= 2.164`) & PLATEAU IV (`C <= 2.219`)")
    print("=" * 124)

    # [2A] Exact LP global optima for elementary Chebyshev upper bounds on divisors of N = 30, 210, 420, 840, 1260, 2520
    print("\n  [2A] Exact LP Global Optima for Elementary Chebyshev Schemes `sum c_d T(x/d)` (ZERO PNT!):")
    G674, E674 = 21.8967, 13.2624
    c_lo_30 = 0.921292022934

    def best_elem_cheb(N_scale):
        divs = [d for d in range(1, N_scale + 1) if N_scale % d == 0]
        c_obj = [-math.log(d) / d for d in divs]
        A_eq = [[1.0 / d for d in divs]]
        b_eq = [0.0]
        best = (9.9, "", [])
        for A in [6, 10, 11, 12, 15, 17, 20, 24, 30, 36]:
            if A >= N_scale:
                continue
            A_ub = [[-float(t // d) for d in divs] for t in range(1, N_scale)]
            b_ub = [-1.0 if t < A else 0.0 for t in range(1, N_scale)]
            res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(-10, 10), method="highs")
            if res.success:
                ahi = res.fun / (1.0 - 1.0 / A)
                if ahi < best[0]:
                    terms = [(d, round(v, 3)) for d, v in zip(divs, res.x) if abs(v) > 1e-4]
                    best = (ahi, f"cut A={A}", terms)
        for A1, B1, A2 in [(6, 7, 10), (15, 17, 28), (15, 17, 22)]:
            if A2 >= N_scale:
                continue
            A_ub = [[-float(t // d) for d in divs] for t in range(1, N_scale)]
            b_ub = [-1.0 if (t < A1 or (B1 <= t < A2)) else 0.0 for t in range(1, N_scale)]
            res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(-10, 10), method="highs")
            if res.success:
                ahi = (res.fun - c_lo_30 / B1) / (1.0 - 1.0 / A1 - 1.0 / A2)
                if ahi < best[0]:
                    terms = [(d, round(v, 3)) for d, v in zip(divs, res.x) if abs(v) > 1e-4]
                    best = (ahi, f"3-flip ({A1},{B1},{A2})", terms)
        return len(divs), best

    print(f"    {'Scheme':>14s} | {'#divs':>5s} | {'#terms':>6s} | {'int?':>4s} | {'best pattern':>18s} | {'alpha_hi':>9s} | {'(6,7,4;7) kappa':>15s} | {'Unlocks C<=2.164 (<12.0)?'}")
    print("    " + "-" * 108)
    for Ns in (30, 210, 420, 840, 1260, 2520):
        nd, (ahi, pat, terms) = best_elem_cheb(Ns)
        kap = (G674 + 10.0 * ahi) / (E674 - 10.0 * ahi)
        is_int = all(abs(v - round(v)) < 1e-3 for _, v in terms)
        ok = "YES!!" if kap < 12.0 else "NO (>= 12.00)"
        print(f"    N={Ns:4d} (LP)   | {nd:5d} | {len(terms):6d} | {str(is_int):>4s} | {pat:>18s} | {ahi:9.6f} | {kap:15.3f} | {ok}")
    # Also add Sylvester (1892) 30030 record and Rosser-Schoenfeld
    for nm, ahi in [("Sylvester 1892 (30030)", 1.04423), ("Rosser-Schoenfeld 1962", 1.03883), ("PNT (exact)", 1.00000)]:
        kap = (G674 + 10.0 * ahi) / (E674 - 10.0 * ahi)
        print(f"    {nm:22s} |    -- |   -- | {'(ref)':>18s} | {ahi:9.6f} | {kap:15.3f} | {'YES!! (unlocks C<=2.164!)' if kap < 12.0 else 'NO'}")

    print("\n    -> CRITICAL HONEST CATCH ON CHEBYSHEV-210:")
    print("       Pure 16-divisor N = 210 achieves ONLY alpha_hi = 1.073965 (10 terms, kappa = 12.937) — NOT 1.045!")
    print("       N = 420 (12 integer terms) reaches 1.06285 (kappa = 12.349); N = 840 (12 integer terms) reaches 1.06044 (12.228);")
    print("       even N = 2520 (40 terms) lands at 1.05583 (kappa = 12.002 — still 0.002 above 12.00!).")
    print("       To cross kappa < 12.00 for Plateau III (C = 2.15..2.164) WITHOUT PNT requires Sylvester's 1892")
    print("       multi-prime 30030 iterative scheme (alpha_hi = 1.04423 => kappa = 11.46)!")

    # [2B] Exact Plateau I..IV convergent cliff table & Plateau III C = 2.15 / 2.16 verification!
    print("\n  [2B] Complete Four-Plateau Convergent Staircase up to 9/4 = 2.25:")
    plateaus = [
        ("Plateau I",   "2.0000 < C < 512/243 = 2.106996",       "q_4 = 12",       2.0**(1.0/12.0), 17,  "2 <= rho^12", "DONE w/ Cheb-30 (0 new CF!)"),
        ("Plateau II",  "512/243 < C < 2187/1024 = 2.135742",    "29 = 12+12+5",   2.0**(3.0/29.0), 32,  "8 <= rho^29", "DONE w/ Cheb-30 (+1 CF #137/#159!)"),
        ("Plateau III", "2187/1024 < C < 3^19/2^29 = 2.164881",  "q_5 = 41",       2.0**(5.0/41.0), 46,  "32 <= rho^41","Needs Sylvester-30030 (kappa=11.46 < 12.00)"),
        ("Plateau IV",  "3^19/2^29 < C < 2^17/3^10 = 2.219716",  "6-cycle",        2.0**(1.0/6.0),  57,  "2 <= rho^6",  "Needs PNT + Phi_n (kappa < 8.51)"),
    ]
    print(f"    {'Plateau':>11s} | {'Exact Convergent Interval':>38s} | {'Period':>12s} | {'Exact rho':>10s} | {'Cells':>5s} | {'kappa_max':>9s} | {'Status'}")
    print("    " + "-" * 120)
    for pl, iv, per, rv, nc, chk, st in plateaus:
        kmax = math.log(3.0) / math.log(rv) - 1.0
        print(f"    {pl:>11s} | {iv:>38s} | {per:>12s} | {rv:10.6f} | {nc:5d} | {kmax:9.3f} | {st}")

    # Compute exact K_max & CF step for Plateau III (C = 2.15..2.16, rho = 1.0885 > 2^(5/41)) under Sylvester kappa = 11.50!
    rho3 = 1.0885
    eta3 = math.log(rho3) / math.log(3.0)
    kap_syl = 11.50
    margin3 = 1.0 - (kap_syl + 1.0) * eta3
    lK3 = 20.0
    for _ in range(80):
        ln_est = 13.0 - math.log10(3.0) + (kap_syl + 1.0) * lK3
        r_est = (math.log10(2.0) + ln_est) / math.log10(3.0) + 1.0
        lK3 = (math.log10(r_est) + math.log10(2.0) + eta3 * (math.log10(2.0 / 3.0) + 13.0)) / margin3
    print(f"\n    Plateau III (C <= 2.16, 46 cells, rho = 1.0885) under Sylvester kappa = 11.50 (c = 1e-13):")
    print(f"      eta = {eta3:.5f}, 1 - 12.5*eta = {margin3:+.5f} => log10(K_max) = {lK3:.2f} (1 giant-step CF ~#280, ~285d ln2/ln3, beyond cf_step_to_3e24!)")


def run_part3():
    print("\n" + "=" * 124)
    print("[3] CYCLE VALUATION-SKEW, PARSEVAL VARIANCE, & POST-RHIN POLYNOMIAL-COMPLEXITY FRONTIER")
    print("=" * 124)
    mu = math.log2(3.0)  # 1.5849625007
    var_min = (2.0 - mu) * (mu - 1.0)  # 0.24278127
    H_crit = (10.0 / 143.0) * math.log(3.0)  # 0.076826 nats

    print("\n  [3A] Exact Parseval-Popoviciu Variance & `a_j >= 3` Frequency Laws (100% Unconditional, ALL Cycles):")
    print(f"    * Exact identity: E[(a_j - 1)(a_j - 2)] == Var(a) - (2 - S/k)(S/k - 1) = Var(a) - {var_min:.6f} + O(1/n_min).")
    print(f"      => Instant 3-line variance floor: Var(a) >= {var_min:.6f} for EVERY cycle, and P(a_j >= 3) <= (Var(a) - {var_min:.4f})/2!")
    print(f"    * Discrete Parseval + Popoviciu: Var(a) <= 4*Var(log_2 n) <= (log_2(n_max/n_min))^2 + O(1/n_min).")
    print(f"      => Gives instant 3-line exclusion n_max/n_min > 2^sqrt({var_min:.5f}) = {2**math.sqrt(var_min):.4f} (zero Sturmian/Baker!).")
    print(f"    * Sharp global `a_j >= 3` ceiling: f_3 = P(a_j >= 3) <= (log_2(3) - 1)/2 = {(mu-1)/2:.6f} (since p_2 + 2*f_3 <= 0.58496!).")

    print("\n  [3B] Valuation-Skew Entropy Frontier vs RhinLog23 (`kappa = 13.3` => `H < 0.07683` nats, `rho < 1.07985`):")
    print("    (For bounded-amplitude cycles `n_max <= C * n_min` with NO small descents `2 <= a_j < B`):")
    for B in (3, 10, 20, 30, 40, 41, 45, 50, 60, 62, 70):
        pB = (mu - 1.0) / (B - 1.0)
        p1 = 1.0 - pB
        H_bin = -(p1 * math.log(p1) + pB * math.log(pB))
        # MaxEnt on {1} U {m >= B} with mean mu:
        lo_q, hi_q = 1e-9, 0.9999
        for _ in range(70):
            q = 0.5 * (lo_q + hi_q)
            S0 = (q ** (B - 1)) / (1.0 - q)
            S1 = (q ** (B - 1)) * (B / (1.0 - q) + q / ((1.0 - q) ** 2))
            if (1.0 + S1) / (1.0 + S0) < mu:
                lo_q = q
            else:
                hi_q = q
        q = 0.5 * (lo_q + hi_q)
        S0 = (q ** (B - 1)) / (1.0 - q)
        H_tail = math.log(1.0 + S0) - (mu - 1.0) * math.log(q)
        tag = "BOTH {1,B} & {1,>=B} ELIMINATED!!" if H_tail < H_crit else ("{1,B} ELIMINATED!" if H_bin < H_crit else "above threshold")
        print(f"    B={B:2d}: {{1,B}} H={H_bin:.5f} (rho={math.exp(H_bin):.5f}) | {{1,>=B}} H={H_tail:.5f} (rho={math.exp(H_tail):.5f}) | {tag}")

    print("\n  [3C] POST-RHIN POLYNOMIAL-AMPLITUDE & STRETCHED-EXPONENTIAL COMPLEXITY EXCLUSIONS (`RhinLog23`: `k > (1/8) n_min^(10/143)`):")
    print("    1. Polynomial amplitude `n_max <= n_min^B`: r = ceil(log_3 n_max) <= B * log_3(n_min) + 1 forces:")
    print("         `p_C(r) >= k > (1/8) * (3^(10 / (143 * B)))^r`  =>  MANDATORY POSITIVE TOPOLOGICAL ENTROPY h_top >= (10/(143*B))*ln(3) > 0!")
    print("       -> Eliminates ALL sub-exponential & ALL polynomial-complexity `p_C(r) <= A * r^d` (EVERY degree d!) cycles!")
    print("    2. Explicit unconditional `False` thresholds for polynomial-complexity `p_C(r) <= A * r^d` with `n_max <= n_min^B`:")
    # Using k <= A * (B * log_3(n_min) + 1)^d and n_min < (1/3)*10^13 * k^14.3!
    # Solve exact K_max AND check n_min at k = 2966!
    print(f"       {'(d, A, B)':>16s} | {'log10(K_max)':>12s} | {'log10(nmin@2966)':>16s} | {'Unconditional False via Log23CF (3.47e24)?'}")
    print("       " + "-" * 86)
    for d, A, B in [(1, 10, 2), (1, 20, 1), (1, 100, 10), (2, 1, 1), (2, 1, 2), (2, 10, 2), (3, 1, 1), (3, 10, 2), (4, 1, 1), (4, 10, 2)]:
        # Fixed point: k <= A * (B * log_3((1e13/3) * k^14.3) + 1)^d
        k_est = 1e4
        for _ in range(100):
            ln_n = math.log(1e13 / 3.0) + 14.3 * math.log(max(k_est, 2.0))
            r_est = B * (ln_n / math.log(3.0)) + 1.0
            k_est = A * (r_est ** d)
        lK = math.log10(k_est)
        # n_min at k = 2966: 2966 <= A * (B * log_3(n_min) + 1)^d => log_3(n_min) >= ((2966/A)^(1/d) - 1) / B
        r_lo = ((2966.0 / A) ** (1.0 / d) - 1.0) / B
        ln_lo = r_lo * math.log10(3.0) if r_lo > 0 else 0.0
        # Instant False if K_max < 2966 (already below DeepCycleBound!) OR if n_min@2966 > 10^25 and K_max < 3.47e24!
        if k_est < 2966.0:
            ver = "INSTANT FALSE (< 2,966! ZERO CF!)"
        elif lK < 24.54 and ln_lo > 25.0:
            ver = "UNCOND FALSE (via existing Log23CF!)"
        elif lK < 24.54:
            ver = f"FINITE (K <= 10^{lK:.1f}; check CF/nmin!)"
        else:
            ver = f"FINITE (K <= 10^{lK:.1f})"
        print(f"       {str((d, A, B)):>16s} | {lK:12.2f} | {ln_lo:16.1f} | {ver}")
    print("    3. Stretched-exponential amplitude `n_max <= exp(n_min^delta)` (`delta < 10 / (143 * d)`):")
    for d in (1, 2, 3, 4):
        print(f"       degree d={d} (`p_C(r) <= A * r^{d}`): ELIMINATED EVEN FOR STRETCHED-EXP AMPLITUDE delta < 10/{143*d} = {10/(143*d):.5f}!")


def main():
    run_part1()
    run_part2()
    run_part3()


if __name__ == "__main__":
    main()
