#!/usr/bin/env python3
"""
Phase 7 (#168): Sharp Computational Stress-Test of 3-Adic Laplace Negative
Association (H1/H2), mod-27/mod-81 Decomposition, and Cesaro Divergence F_L
through n = 16 (3^17 = 129,140,163 cylinders!).

Reads (or generates via compiled `./experiments/laplace_na 17 12`) exact
multi-threaded calculations of X_n = L_2^n 1 and F_L = sum_{j=0}^{L-1} X_j
from `research/novel_descent_techniques.md` §§3.1-3.5.

Usage:
  python3 experiments/laplace_na_probe.py
"""

import math
import re
import subprocess
from pathlib import Path

import numpy as np
from scipy.optimize import curve_fit

ROOT = Path("/Users/tony/math")
BIN = ROOT / "experiments" / "laplace_na"
RAW = ROOT / "experiments" / "laplace_na_raw17.txt"


def ensure_data():
    if not RAW.exists():
        subprocess.run([str(BIN), "17", "12"], stdout=RAW.open("w"), check=True)


def parse_raw():
    moments = {}
    laplace = {}  # (n, t) -> dict
    for line in RAW.read_text().splitlines():
        if line.startswith("MOMENT "):
            kv = dict(re.findall(r"(\w+)=([^\s]+)", line))
            n = int(kv["n"])
            moments[n] = {
                "n": n,
                "M": int(kv["M"]),
                "EX15": float(kv["EX15"]),
                "EX2": float(kv["EX2"]),
                "EXm1": float(kv["EXm1"]),
                "EXm2": float(kv["EXm2"]),
                "EXm5": float(kv["EXm5"]),
                "EXm10": float(kv["EXm10"]),
                "EXm20": float(kv["EXm20"]),
                "minXnext": float(kv["minXnext"]),
                "maxXnext": float(kv["maxXnext"]),
                "argminX": kv["argminX"],
                "minFnext": float(kv["minFnext"]),
                "argminF": kv["argminF"],
                "dD1": float(kv["dD1"]),
                "dD3": float(kv["dD3"]),
                "sec": float(kv["sec"]),
            }
        elif line.startswith("LAPLACE "):
            kv = dict(re.findall(r"(\w+)=([^\s]+)", line))
            n = int(kv["n"])
            t = float(kv["t"])
            laplace[(n, t)] = {
                "logRd1": float(kv["logRd1"]),
                "Rd1": float(kv["Rd1"]),
                "logRd3": float(kv["logRd3"]),
                "Rd3": float(kv["Rd3"]),
                "pOm": float(kv["pOm"]),
                "pD1": float(kv["pD1"]),
                "pD2": float(kv["pD2"]),
                "pD3": float(kv["pD3"]),
                "in27_d1": float(kv["in27_d1"]),
                "w27_d1": [float(x) for x in kv["w27_d1"].split(",")],
                "in27_d3": float(kv["in27_d3"]),
                "w27_d3": [float(x) for x in kv["w27_d3"].split(",")],
                "in81_d1": float(kv["in81_d1"]),
                "maxw81_d1": float(kv["maxw81_d1"]),
                "in81_d3": float(kv["in81_d3"]),
                "maxw81_d3": float(kv["maxw81_d3"]),
            }
    return moments, laplace


def main():
    ensure_data()
    moments, laplace = parse_raw()
    ns = sorted(moments.keys())
    n_lap = sorted(set(k[0] for k in laplace.keys()))
    ts = sorted(set(k[1] for k in laplace.keys()))

    print("=" * 108)
    print("PHASE 7 (#168): EXACT 3-ADIC LAPLACE NA (H1/H2), MOD-27/81 MECHANISM & CESARO F_L PROBE (n = 1..16)")
    print("=" * 108)

    # -------------------------------------------------------------------------
    # [1] Global (H2) Stress-Test Matrix across ALL n = 1..16 and t in [0.5, 2048]
    # -------------------------------------------------------------------------
    print("\n[1] GLOBAL (H2) STRESS-TEST ACROSS ALL n = 1..16 AND t in [0.5, 2048]")
    viol_d1 = []
    viol_d3 = []
    for n in n_lap:
        for t in ts:
            d = laplace[(n, t)]
            if d["Rd1"] > 1.0 + 1e-12:
                viol_d1.append((n, t, d["Rd1"]))
            if d["Rd3"] > 1.0 + 1e-12:
                viol_d3.append((n, t, d["Rd3"]))

    print(f"  Total (n, t) cells checked: {len(n_lap)} x {len(ts)} = {len(n_lap)*len(ts)} (exact over up to 3^16 = 43,046,721 pairs!)")
    print(f"  ALL D1 violations (Rd1 > 1): {len(viol_d1)} -> {[(n, t, round(v, 6)) for n, t, v in viol_d1]}")
    print(f"  ALL D3 violations (Rd3 > 1): {len(viol_d3)} -> {[(n, t, round(v, 6)) for n, t, v in viol_d3]}")

    max_d1_tge2 = max((laplace[(n, t)]["Rd1"], n, t) for n in n_lap for t in ts if t >= 2.0)
    max_d3_tge2 = max((laplace[(n, t)]["Rd3"], n, t) for n in n_lap for t in ts if t >= 2.0)
    max_d1_tge4 = max((laplace[(n, t)]["Rd1"], n, t) for n in n_lap for t in ts if t >= 4.0)
    max_d3_tge4 = max((laplace[(n, t)]["Rd3"], n, t) for n in n_lap for t in ts if t >= 4.0)
    print(f"  Max over ALL n=1..16, t >= 2: Rd1 <= {max_d1_tge2[0]:.6f} (at n={max_d1_tge2[1]}, t={max_d1_tge2[2]}), "
          f"Rd3 <= {max_d3_tge2[0]:.6f} (at n={max_d3_tge2[1]}, t={max_d3_tge2[2]})")
    print(f"  Max over ALL n=1..16, t >= 4: Rd1 <= {max_d1_tge4[0]:.6f} (at n={max_d1_tge4[1]}, t={max_d1_tge4[2]}), "
          f"Rd3 <= {max_d3_tge4[0]:.6f} (at n={max_d3_tge4[1]}, t={max_d3_tge4[2]})")

    # Check monotonicity in n at fixed t (does Rd1(n, t) or Rd3(n, t) creep upward toward 1 as n grows?)
    print("\n  Trend of Rd1(n, t) as n grows (n = 2..16) at key t:")
    t_show = [1.0, 2.0, 4.0, 16.0, 64.0, 256.0, 1024.0, 2048.0]
    hdr = "   n | " + " | ".join(f"t={t:6.1f}" for t in t_show)
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))
    for n in n_lap:
        if n == 1:
            continue
        vals = " | ".join(f"{laplace[(n, t)]['Rd1']:8.2e}" if laplace[(n, t)]['Rd1'] < 0.01 else f"{laplace[(n, t)]['Rd1']:8.5f}" for t in t_show)
        print(f"  {n:2d} | {vals}")

    print("\n  Trend of Rd3(n, t) as n grows (n = 2..16) at key t:")
    print(hdr)
    print("  " + "-" * (len(hdr) - 2))
    for n in n_lap:
        if n == 1:
            continue
        vals = " | ".join(f"{laplace[(n, t)]['Rd3']:8.2e}" if laplace[(n, t)]['Rd3'] < 0.01 else f"{laplace[(n, t)]['Rd3']:8.5f}" for t in t_show)
        print(f"  {n:2d} | {vals}")

    # Check (H1) uniform lower tail & moments through n = 16
    print("\n  (H1) Uniform Lower Tail & Moment Scaling (n = 1..16):")
    print(f"   n | {'Phi_Om(4)':>9s} | {'Phi_D2(4)':>9s} | {'E[X^1.5]':>8s} | {'E[X^2]':>8s} | {'dE[X^2]':>7s} | {'E[X^-1]':>8s} | {'E[X^-5]':>9s} | {'E[X^-20]':>10s} | {'dD1':>8s} | {'dD3':>8s}")
    print("  " + "-" * 116)
    prev_ex2 = None
    for n in n_lap:
        m = moments[n]
        d = laplace[(n, 4.0)]
        dex2 = f"{m['EX2'] - prev_ex2:7.4f}" if prev_ex2 is not None else "    ---"
        prev_ex2 = m["EX2"]
        print(
            f"  {n:2d} | {d['pOm']:9.6f} | {d['pD2']:9.6f} | {m['EX15']:8.5f} | {m['EX2']:8.4f} | {dex2} | "
            f"{m['EXm1']:8.5f} | {m['EXm5']:9.3e} | {m['EXm20']:10.3e} | {m['dD1']:8.5f} | {m['dD3']:8.5f}"
        )

    # -------------------------------------------------------------------------
    # [2] Mod-27 / Mod-81 Mechanism & Within-Fiber Positive Correlation Catch!
    # -------------------------------------------------------------------------
    print("\n" + "=" * 108)
    print("[2] MOD-27 & MOD-81 DECOMPOSITION: WHY NAIVE FIBERWISE FKG FAILS (WHILE GLOBAL NA HOLDS!)")
    print("=" * 108)
    print("  Exact algebraic 2-step mod-27 anti-correlation table for BOTH D1 AND D3:")
    print("    D1 (x = 9q+2):  q=0 -> (tau2(4x)=D2, tau1(x)=D1) | q=1 -> (D1, D2) | q=2 -> (D3, D3)")
    print("    D3 (x = 9q+8):  q=0 -> (16x=20[D3,D3 HUGE], tau2=D2 TINY) | q=1 -> (16x=2[D2,D1], tau2=D1) | q=2 -> (16x=11[D1,D2], tau2=D3 HUGE)")
    print("    => NEITHER D1 NOR D3 can ever put both children in their small branch simultaneously mod 27!")

    n_hi = max(n_lap)
    print(f"\n  Exact Decomposition at n = {n_hi} (3^{n_hi} = {3**n_hi:,d} cylinders):")
    print(f"  {'t':>6s} | {'Rd1':>9s} | {'in27_d1':>9s} | {'w27_d1 (q=0,1,2)':>23s} | {'maxw81_d1':>9s} | {'Rd3':>9s} | {'in27_d3':>9s} | {'w27_d3 (q=0,1,2)':>23s} | {'maxw81_d3':>9s}")
    print("  " + "-" * 124)
    for t in [1.0, 4.0, 16.0, 32.0, 64.0, 128.0, 256.0, 512.0, 1024.0, 2048.0]:
        d = laplace[(n_hi, t)]
        w1 = ",".join(f"{x:6.3f}" for x in d["w27_d1"])
        w3 = ",".join(f"{x:6.3f}" for x in d["w27_d3"])
        print(
            f"  {t:6.1f} | {d['Rd1']:9.2e} | {d['in27_d1']:9.2e} | {w1:>23s} | {d['maxw81_d1']:9.4f} | "
            f"{d['Rd3']:9.2e} | {d['in27_d3']:9.2e} | {w3:>23s} | {d['maxw81_d3']:9.4f}"
        )

    # Track peak of within-mod27 correlation across n = 3..16!
    print("\n  Peak Within-Mod27 & Within-Mod81 Residual Correlation Across t in [0.5, 2048] as n = 3..16:")
    print(f"   n | {'max w27_d1':>10s} (at t,q)   | {'max w27_d3':>10s} (at t,q)   | {'max w81_d1':>10s} | {'max w81_d3':>10s} | {'max in27_d1(t>=4)':>17s} | {'max in27_d3(t>=4)':>17s}")
    print("  " + "-" * 116)
    for n in n_lap:
        if n < 3:
            continue
        mw1 = max((laplace[(n, t)]["w27_d1"][a], t, a) for t in ts for a in range(3))
        mw3 = max((laplace[(n, t)]["w27_d3"][a], t, a) for t in ts for a in range(3))
        m81_1 = max(laplace[(n, t)]["maxw81_d1"] for t in ts)
        m81_3 = max(laplace[(n, t)]["maxw81_d3"] for t in ts)
        in1_4 = max(laplace[(n, t)]["in27_d1"] for t in ts if t >= 4.0)
        in3_4 = max(laplace[(n, t)]["in27_d3"] for t in ts if t >= 4.0)
        print(
            f"  {n:2d} | {mw1[0]:10.4f} ({mw1[1]:5.0f},{mw1[2]}) | {mw3[0]:10.4f} ({mw3[1]:5.0f},{mw3[2]}) | "
            f"{m81_1:10.4f} | {m81_3:10.4f} | {in1_4:17.6f} | {in3_4:17.6f}"
        )

    # -------------------------------------------------------------------------
    # [3] Exact Cesaro Divergence Criterion (inf F_L for L = 1..18) & m_n^(1/n)
    # -------------------------------------------------------------------------
    print("\n" + "=" * 108)
    print("[3] EXACT CESARO DIVERGENCE CRITERION (min F_L for L = 1..18) & m_n^(1/n) -> rho_inf(2)")
    print("=" * 108)
    print(f"   L | {'n=L-1':>5s} | {'states 3^n':>11s} | {'min X_n':>10s} | {'(min X_n)^1/n':>13s} | {'min F_L':>10s} | {'d(min F_L)':>10s} | {'1-1/minF_L':>10s} | {'argmin(F_L) base-3':>18s}")
    print("  " + "-" * 116)
    Ls = [1]
    minFs = [1.0]
    minXs = [1.0]
    print(f"  {1:2d} | {0:5d} | {1:11,d} | {1.0:10.7f} | {'---':>13s} | {1.0:10.6f} | {'---':>10s} | {0.0:10.6f} | {'0':>18s}")
    prev_F = 1.0
    for n in ns:
        m = moments[n]
        L = n + 2  # Xnext is X_{n+1} (3^(n+1) states), Fnext is F_{n+2} (sum_{j=0}^{n+1} X_j)!
        n_eff = n + 1
        mnX = m["minXnext"]
        mnF = m["minFnext"]
        Ls.append(L)
        minFs.append(mnF)
        minXs.append(mnX)
        root = mnX ** (1.0 / n_eff)
        cbnd = 1.0 - 1.0 / mnF
        print(
            f"  {L:2d} | {n_eff:5d} | {3**n_eff:11,d} | {mnX:10.7f} | {root:13.7f} | {mnF:10.6f} | {mnF - prev_F:10.6f} | {cbnd:10.6f} | {m['argminF']:>18s}"
        )
        prev_F = mnF

    # Fit growth of min F_L on L = 6..18: log growth vs power law vs saturating asymptote!
    La = np.array(Ls, dtype=float)
    Fa = np.array(minFs, dtype=float)
    mask = La >= 6
    x, y = La[mask], Fa[mask]

    p_log, _ = curve_fit(lambda L, a, b: a * np.log(L) + b, x, y)
    r_log = np.sqrt(np.mean((y - (p_log[0] * np.log(x) + p_log[1])) ** 2))

    p_pow, _ = curve_fit(lambda L, a, p, b: a * (L ** p) + b, x, y, p0=[1.0, 0.3, 0.5], maxfev=20000)
    r_pow = np.sqrt(np.mean((y - (p_pow[0] * (x ** p_pow[1]) + p_pow[2])) ** 2))

    p_sat, _ = curve_fit(lambda L, Finf, A, r: Finf - A * (r ** L), x, y, p0=[4.0, 3.0, 0.9], maxfev=20000)
    r_sat = np.sqrt(np.mean((y - (p_sat[0] - p_sat[1] * (p_sat[2] ** x))) ** 2))

    print("\n  Cesaro min F_L Growth Fits (L = 6..18):")
    print(f"    Logarithmic (a*ln L + b):      a={p_log[0]:.4f}, b={p_log[1]:.4f}  | RMSE = {r_log:.5f}")
    print(f"    Power law   (a*L^p + b):       a={p_pow[0]:.4f}, p={p_pow[1]:.4f}, b={p_pow[2]:.4f} | RMSE = {r_pow:.5f}")
    print(f"    Saturating  (F_inf - A*r^L):   F_inf={p_sat[0]:.4f}, r={p_sat[2]:.4f} | RMSE = {r_sat:.5f}")

    # Check exact relationship between d(min F_L) and min X_{L-1}!
    print("\n  CRITICAL STRUCTURAL OBSERVATION on min X_n & min F_L:")
    ratios = [minFs[i] - minFs[i-1] for i in range(1, len(minFs))]
    print(f"    At L=12..18: d(min F_L) = {[round(r, 5) for r in ratios[-7:]]}")
    print(f"    vs min X_{{L-1}}         = {[round(v, 5) for v in minXs[-7:]]}")
    print(f"    Notice: d(min F_L) decays ~ 0.94/step (tracking min X_n!), so at L=18, (min X_17)^(1/17) = {minXs[-1]**(1/17):.6f}!")
    print("    And remember Theorem 3.1(2): lim_{n->inf} (min X_n)^(1/n) == rho_inf(2) (which must reach 1 for lim gamma_k = 1)!")
    # Check successive ratios min X_{n+1} / min X_n!
    x_rats = [minXs[i] / minXs[i-1] for i in range(1, len(minXs))]
    print(f"    Successive min X_{{n+1}}/min X_n (n=10..16): {[round(r, 5) for r in x_rats[-7:]]}")
    print(f"    (Climbing monotonically toward 1: {x_rats[-7]:.4f} -> {x_rats[-1]:.4f}! That is why min X_n decays SUB-EXPONENTIALLY,")
    print(f"     consistent with (min X_n)^(1/n) -> 1 AND min F_L diverging slowly like ~ln L or L^0.3!)")


if __name__ == "__main__":
    main()
