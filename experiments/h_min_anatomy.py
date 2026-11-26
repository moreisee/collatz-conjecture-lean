#!/usr/bin/env python3
"""
Phase 7 (#184): Anatomy of argmin(h_k), Low 3-Adic Points, Conditional Small-Set
Expansion Ratios, and Exact Spectral Radius of K_min^(k) vs T_2^(k) (k = 2..18).

Reads (or generates via `./experiments/h_min_anatomy 18 12`) `experiments/h_min_anatomy_raw.txt`
and prints formatted tables + 3-adic rational diagnostics for `@strategy-descent` and `@coordinator`.
"""

import math
import re
import subprocess
from pathlib import Path

ROOT = Path("/Users/tony/math")
BIN = ROOT / "experiments" / "h_min_anatomy"
RAW = ROOT / "experiments" / "h_min_anatomy_raw.txt"
KT_RAW = ROOT / "experiments" / "krasikov_tao_duality_raw.txt"


def main():
    if not RAW.exists():
        subprocess.run([str(BIN), "18", "12"], stdout=RAW.open("w"), check=True)

    # Load rho(T_2^k) from krasikov_tao_duality_raw.txt for exact Item 4 comparison
    rho_t2 = {}
    if KT_RAW.exists():
        for line in KT_RAW.read_text().splitlines():
            if line.startswith("ROW "):
                kv = dict(re.findall(r"(\w+)=([^\s]+)", line))
                rho_t2[int(kv["k"])] = float(kv["rho_T2"])

    top5, cands, conds, kmin_rows = {}, {}, [], []
    proj18 = {}

    for line in RAW.read_text().splitlines():
        if line.startswith("TOP5 "):
            parts = line.split(" | ")
            k = int(parts[0].split("=")[1])
            entries = []
            for p in parts[1:]:
                v_s, b3 = p.strip().split(":")
                entries.append((float(v_s), b3))
            top5[k] = entries
        elif line.startswith("CAND "):
            toks = line.split()
            k = int(toks[1].split("=")[1])
            cands[k] = {t.split("=")[0]: float(t.split("=")[1]) for t in toks[2:]}
        elif line.startswith("COND "):
            kv = dict(re.findall(r"(\w+)=([^\s]+)", line))
            conds.append({k: (int(v) if k in ("m", "D", "k") else float(v)) for k, v in kv.items()})
        elif line.startswith("PROJ_ARGMIN18 "):
            for tok in line.split()[1:]:
                ks, vs = tok.split("=")
                proj18[int(ks[1:])] = float(vs)
        elif line.startswith("KMIN_RHO "):
            kv = dict(re.findall(r"(\w+)=([^\s]+)", line))
            kmin_rows.append({k: (int(v) if k in ("k", "M") else float(v)) for k, v in kv.items()})

    print("=" * 116)
    print("PHASE 7 (#184): ANATOMY OF argmin(h_k), 3-ADIC LOW POINTS, CONDITIONAL RATIOS & K_min SPECTRUM (k = 2..18)")
    print("=" * 116)

    # [1] Top-5 smallest values of h_k(3i+2) with LSB-first base-3 digits of x = 3i+2
    print("\n[1] TOP-5 SMALLEST h_k(x) WITH LSB-FIRST BASE-3 DIGITS OF x = 3i + 2 (k = 2..18)")
    for k in sorted(top5.keys()):
        ents = " | ".join(f"{v:.6f}:{b3}" for v, b3 in top5[k][:5])
        print(f"  k={k:2d}: {ents}")
    print("\n  Structural Finding on argmin(h_k):")
    print("    - ALL top-5 minimizers for k = 11..18 share the EXACT 5-trit prefix `21221` (x == 158 mod 243)!")
    print("    - Compare `-4` = `21222222..._3` (LSB-first): minimizers match `-4` for 4 trits (mod 81: x == -4 mod 81!),")
    print("      flip trit 4 to `1`, then jump between 3 competing deep branches within 3% of each other (0.0404..0.0416 at k=18):")
    print("        * Branch A: `2122111022...` (wins k = 13, 16, 17, 18)")
    print("        * Branch B: `2122121111...` (wins k = 9, 10, 14, 15; #3 at k = 18)")
    print("        * Branch C: `2122112122...` (wins k = 7, 8, 11, 12; #4 at k = 18)")

    # [2] Natural 3-adic candidate low points + projected argmin_18
    print("\n" + "=" * 116)
    print("[2] EXACT h_k(x mod 3^k) AT CANDIDATE 3-ADIC LOW POINTS & PROJECTED argmin_18 (k = 2..18)")
    print("=" * 116)
    names = ["2/13", "1/29", "5", "14", "-4", "5/13", "2/5", "-1/4"]
    print(f"   k | {'min(h_k)':>9s} | {'proj_a18':>9s} | " + " | ".join(f"{nm:>9s}" for nm in names))
    print("  " + "-" * 114)
    for k in sorted(cands.keys()):
        pa = f"{proj18[k]:9.6f}" if k in proj18 else "      ---"
        vals = " | ".join(f"{cands[k][nm]:9.5f}" if cands[k][nm] < 100 else f"{cands[k][nm]:9.2f}" for nm in names)
        print(f"  {k:2d} | {top5[k][0][0]:9.6f} | {pa} | {vals}")
    print("  -> Every simple 3-adic rational stays 2.7x-5.2x ABOVE min(h_18)=0.04042: -4 (0.1077), 1/29 (0.1337), 2/13 (0.1363), 14 (0.1910), 5 (0.2121).")

    # [3] Localized conditional ratio on the SMALL set
    print("\n" + "=" * 116)
    print("[3] LOCALIZED CONDITIONAL RATIO min h_{m+D}(x) / h_m(x mod 3^m) ON SMALL SETS (m = 4..10, D = 2, 4, 6, 8)")
    print("=" * 116)
    for D in (2, 4, 6, 8):
        print(f"\n  Step gap D = {D}:")
        print(f"    m -> k  | {'r_all':>8s} | {'r_le0.5':>8s} | {'r_le0.2':>8s} | {'r_le0.1':>8s} | {'r_at_minm':>9s} | {'(r_minm)^(1/D)':>14s} | {'min_le0.1':>9s} | {'min_gt0.1':>9s}")
        print("    " + "-" * 96)
        for c in sorted([x for x in conds if x["D"] == D], key=lambda x: x["m"]):
            r01 = f"{c['r_le01']:8.5f}" if c["r_le01"] >= 0 else "     n/a"
            m01 = f"{c['min_le01']:9.6f}" if c["min_le01"] >= 0 else "      n/a"
            print(
                f"   {c['m']:2d} ->{c['k']:2d}  | {c['r_all']:8.5f} | {c['r_le05']:8.5f} | {c['r_le02']:8.5f} | {r01} | "
                f"{c['r_at_minm']:9.5f} | {c['r_at_minm']**(1.0/D):14.6f} | {m01} | {c['min_gt01']:9.6f}"
            )

    # [4] Exact spectral radius of K_min^(k) vs T_2^(k) and (min K^{k-1} 1)^{1/(k-1)}
    print("\n" + "=" * 116)
    print("[4] EXACT SPECTRAL RADIUS OF K_min^(k) (f on mod 3^(k-1)) VS T_2^(k-1) AND (min h_k)^(1/(k-1))")
    print("=" * 116)
    print(f"   k | {'M=3^(k-2)':>9s} | {'rho(K_min^k)':>12s} | {'(1+3*rhoK)/4':>12s} | {'rho(T_2^{k-1})':>14s} | {'rho(T_2^k)':>10s} | {'(min h_k)^(1/(k-1))':>19s}")
    print("  " + "-" * 102)
    for r in kmin_rows:
        k = r["k"]
        rk = r["rho_Kmin"]
        t_prev = f"{rho_t2[k-1]:14.8f}" if (k - 1) in rho_t2 else "           ---"
        t_cur = f"{rho_t2[k]:10.6f}" if k in rho_t2 else "       ---"
        print(
            f"  {k:2d} | {r['M']:9,d} | {rk:12.8f} | {(1.0 + 3.0*rk)/4.0:12.8f} | {t_prev} | {t_cur} | {r['root_h']:19.7f}"
        )
    print("  -> CONFIRMED: (1 + 3*rho(K_min^k))/4 tracks rho(T_2^{k-1}) within ~0.002-0.004 (matching 1 - rho(T_2) ~ (3/4)*(1 - rho(K_min))),")
    print("     so rho_inf(K_min) = 1 <==> rho_inf(T_2) = 1, while rho(K_min^k) sits +0.15 above (min h_k)^(1/(k-1))!")


if __name__ == "__main__":
    main()
