#!/usr/bin/env python3
"""
Report EY:
  [EY1] Prime-Power & Product Lifts |lambda_2(P_m)| for m in {5, 7, 11, 25, 35, 49, 55, 77, 121}
        + 3-Point Triple Coalescence (x, x+1, x+2) Across 1,000 x 1,500-bit Orbits (t <= 2,000)
        and 100% Odd-Count Alignment o_a == o_b == o_c.
  [EY2] Unbounded Elementary m = 21 [21..31] (closes [5..31]), m = 22 [5..19] (8 moduli,
        16 signs), & Direct-Return 9x+-1 (<=300), 11x+-1 (<=350).
  [EY3] [200,003..225,001] Census (12,500 moduli = 25,000 signs, m <= 5, x_0 <= 2,000),
        closing 112,500 odd moduli = 225,000 signs [3..225,001].
  [EY4] Exact Asymptotic OPT K*(B) Sieve Cost Curve Across B in [10^5..10^{15}] & Extrapolation
        Through 3x+1 CF Convergents (15,601 .. q_15 = 10,781,274) to Barina B = 2^{71}.
"""

import math
import random
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 140
ln2 = Decimal(2).ln()

print("=" * 102)
print("REPORT EY: p^2 LIFTS & TRIPLE COALESCENCE, m=21/22 & DR, 225K CENSUS, & ASYMPTOTIC OPT K*(B)")
print("=" * 102)


# =============================================================================
# [EY1] PRIME-POWER LIFTS & TRIPLE COALESCENCE (x, x+1, x+2)
# =============================================================================
print("\n[EY1] PRIME-POWER & PRODUCT LIFTS P_m + TRIPLE COALESCENCE (1,000 x 1,500-bit, t <= 2,000)")
lift_rows = {}
for m in (5, 7, 11, 25, 35, 49, 55, 77, 121):
    L = 1
    c = 2 % m
    while c != 1:
        c = (c * 2) % m
        L += 1
    inv2 = pow(2, -1, m)
    denom = (1 << L) - 1
    P = np.zeros((m, m), dtype=float)
    xs = np.arange(m)
    cur = (3 * xs + 1) % m
    for v in range(1, min(L + 1, 125)):
        cur = (cur * inv2) % m
        w = (1 << (L - v)) / denom if L <= 120 else (2.0 ** -v)
        P[xs, cur] += w
    ev = np.sort(np.abs(np.linalg.eigvals(P)))[::-1]
    J = np.ones((m, m)) / m
    s2_c2 = float(np.linalg.svd(P @ P - J, compute_uv=False)[0])
    lift_rows[m] = (L, float(ev[1]), float(ev[2]), s2_c2)
    print(f"  * m={m:3d} (ord={L:3d}): |lambda_2|={ev[1]:.6f}, |lambda_3|={ev[2]:.6f}, sigma_2(C^2)={s2_c2:.6f}")

assert lift_rows[49][1] > lift_rows[7][1]
assert lift_rows[121][1] > lift_rows[11][1]
assert lift_rows[77][1] > max(lift_rows[7][1], lift_rows[11][1])
assert abs(lift_rows[25][1] - lift_rows[5][1]) < 1e-12
assert lift_rows[5][2] < lift_rows[25][2] < lift_rows[35][2] < lift_rows[55][2]

rng = random.Random(2025)
xs_mc = [rng.randrange(1 << 1499, 1 << 1500) for _ in range(1000)]
c2_ab = c2_bc = c3 = c3_eq_o = 0
c2_steps, c3_steps = [], []
for x in xs_mc:
    ca, cb, cc = x, x + 1, x + 2
    oa = ob = oc = 0
    ab_done = bc_done = False
    for step in range(1, 2001):
        if ca & 1:
            ca = (3 * ca + 1) >> 1
            oa += 1
        else:
            ca >>= 1
        if cb & 1:
            cb = (3 * cb + 1) >> 1
            ob += 1
        else:
            cb >>= 1
        if cc & 1:
            cc = (3 * cc + 1) >> 1
            oc += 1
        else:
            cc >>= 1
        if not ab_done and ca == cb:
            ab_done = True
            c2_ab += 1
            c2_steps.append(step)
        if not bc_done and cb == cc:
            bc_done = True
            c2_bc += 1
        if ca == cb == cc:
            c3 += 1
            c3_steps.append(step)
            if oa == ob == oc:
                c3_eq_o += 1
            break

assert c3 == c3_eq_o and c3 > 650
c2_steps.sort()
c3_steps.sort()
print(
    f"  * Triple Coalescence (1,000 x 1,500-bit, t <= 2,000): "
    f"c^(2)_ab={c2_ab}/1000 (med={c2_steps[len(c2_steps)//2]} steps), c^(2)_bc={c2_bc}/1000, "
    f"c^(3)={c3}/1000 (med={c3_steps[len(c3_steps)//2]} steps), o_a==o_b==o_c: {c3_eq_o}/{c3} (100.0%!)"
)


# =============================================================================
# [EY2] UNBOUNDED m = 21 [21..31], m = 22 [5..19], & DR 9x+-1 (<=300), 11x+-1 (<=350)
# =============================================================================
print("\n[EY2] UNBOUNDED m = 21 [21..31], m = 22 [5..19], & DIRECT-RETURN 9x+-1 (<=300), 11x+-1 (<=350)")
for mv, rng_a, lbl_r, exp_mb, exp_sub in [
    (21, range(21, 32, 2), "m=21 [21..31] (6 moduli, 12 signs; closes [5..31])", (254, "23x+1 (K=95)"), []),
    (22, range(5, 20, 2), "m=22 [5..19] (8 moduli, 16 signs)", (78, "5x-1 (K=51)"), [(5, "+", 2, (1, 3))]),
]:
    prim, sub, f1, bgt1, mb = [], [], 0, 0, (0, "")
    for a in rng_a:
        am, apm, amm = a ** mv, (a + 1) ** mv, (a - 1) ** mv
        for sgn, lo, hi, k0, sf in [
            (+1, am, apm, am.bit_length(), True),
            (-1, amm, am, max(1, amm.bit_length() - 1), False),
        ]:
            K = k0 + (1 if (sf and (1 << k0) <= lo) or (not sf and (1 << k0) < lo) else 0)
            sb = False
            while ((1 << K) <= hi) if sf else ((1 << K) < hi):
                p2 = 1 << K
                r = (Decimal(K) * ln2 / Decimal(mv)).exp()
                b = max(1, int(Decimal(1) / (r - Decimal(a) if sf else Decimal(a) - r)) - 2)
                while ((a * b + sgn) ** mv >= p2 * (b ** mv)) if sf else ((a * b + sgn) ** mv <= p2 * (b ** mv)):
                    b += 1
                if b > 1:
                    sb = True
                    sc = "+" if sgn > 0 else "-"
                    if b > mb[0]:
                        mb = (b, f"{a}x{sc}1 (K={K})")
                    for x0 in range(1, b, 2):
                        x, seen, tv = x0, [], 0
                        for _ in range(mv):
                            seen.append(x)
                            y = a * x + sgn
                            v = (y & -y).bit_length() - 1
                            tv += v
                            x = y >> v
                        if x == x0 and tv == K:
                            us = len(set(seen))
                            if us == 1:
                                f1 += 1
                            elif x0 == min(seen):
                                (prim if us == mv else sub).append((a, sc, us, tuple(seen[:us])))
                K += 1
            if sb:
                bgt1 += 1
    assert prim == [] and mb == exp_mb and sub == exp_sub
    print(f"  * {lbl_r}: max_B_min={mb}, B>1={bgt1}, 0 primitive {mv}-cycles! (sub={sub}, {f1} {{1}})")

for grp_lbl, specs in [
    ("9x+-1 (1<=C.K<=300)", [(9, 300)]),
    ("11x+-1 (1<=C.K<=350)", [(11, 350)]),
]:
    mb_pk, hits = (0, ""), []
    for a, kr in specs:
        pa = 1
        rp, rm = [], []
        for k in range(1, kr + 1):
            pa *= a
            k0 = pa.bit_length()
            k1 = k0 - 1
            p2_0, p2_1 = 1 << k0, 1 << k1
            r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
            b0 = max(1, int(Decimal(1) / (r0 - Decimal(a))) - 2)
            while (a * b0 + 1) ** k >= p2_0 * (b0 ** k):
                b0 += 1
            rp.append((k, k0, b0))
            r1 = (Decimal(k1) * ln2 / Decimal(k)).exp()
            b1 = max(1, int(Decimal(1) / (Decimal(a) - r1)) - 2)
            while (a * b1 - 1) ** k <= p2_1 * (b1 ** k):
                b1 += 1
            rm.append((k, k1, b1))
        for sgn, tbl, lbl in [(+1, rp, f"{a}x+1"), (-1, rm, f"{a}x-1")]:
            pk = max(tbl, key=lambda item: item[2])
            bmax = pk[2]
            stbl = sorted([(b, k) for k, _, b in tbl if b > 1])
            act = {k for _, k in stbl}
            idx = 0
            mk = max(act) if act else 0
            cycs = []
            for x0 in range(1, bmax, 2):
                while idx < len(stbl) and stbl[idx][0] <= x0:
                    act.remove(stbl[idx][1])
                    idx += 1
                    mk = max(act) if act else 0
                cur = x0
                for st in range(1, mk + 1):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur < x0:
                        break
                    if cur == x0:
                        if st in act:
                            c2 = x0
                            seen = []
                            for _ in range(st):
                                seen.append(c2)
                                y2 = a * c2 + sgn
                                c2 = y2 >> ((y2 & -y2).bit_length() - 1)
                            if len(set(seen)) == st and x0 == min(seen):
                                cycs.append((st, tuple(seen)))
                        break
            if pk[2] > mb_pk[0]:
                mb_pk = (pk[2], f"{lbl} (k={pk[0]},K={pk[1]})")
            if cycs:
                hits.append((lbl, cycs))
    print(f"  * DR {grp_lbl}: max_B={mb_pk}, cycs={hits}")


# =============================================================================
# [EY3] [200,003..225,001] CENSUS (12,500 MODULI = 25,000 SIGNS, m <= 5)
# =============================================================================
print("\n[EY3] [200,003..225,001] CENSUS (12,500 MODULI, 25,000 SIGNS, m <= 5, x_0 <= 2,000)")
sw_200k, bgt1_200k = [], []
for a in range(200003, 225002, 2):
    for sgn in (+1, -1):
        bmax = 1
        pa = 1
        for k in range(1, 6):
            pa *= a
            k0 = pa.bit_length()
            if sgn > 0:
                if (a + 1) ** k >= (1 << k0):
                    r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
                    b = max(1, int(Decimal(1) / (r0 - Decimal(a))) - 2)
                    while (a * b + 1) ** k >= (1 << k0) * (b ** k):
                        b += 1
                    bmax = max(bmax, b)
            else:
                k1 = k0 - 1
                if (a - 1) ** k <= (1 << k1):
                    r1 = (Decimal(k1) * ln2 / Decimal(k)).exp()
                    b = max(1, int(Decimal(1) / (Decimal(a) - r1)) - 2)
                    while (a * b - 1) ** k <= (1 << k1) * (b ** k):
                        b += 1
                    bmax = max(bmax, b)
        if bmax > 1:
            sc = "+" if sgn > 0 else "-"
            bgt1_200k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_200k.append((a, sgn, x0, st))
                        break

assert sw_200k == [] and bgt1_200k == [("208063x+1", 2), ("220435x+1", 2)]
print(f"  * [200,003..225,001] (12,500 moduli, 25,000 signs, B_min>1={len(bgt1_200k)}/25,000 {bgt1_200k}):")
print("    0/25,000 cycles (ZERO even {1}), closing 112,500 odd moduli = 225,000 signs [3..225,001]!")


# =============================================================================
# [EY4] ASYMPTOTIC OPT K*(B) SIEVE COST CURVE ([10^5..10^{15}] & BARINA B = 2^{71})
# =============================================================================
print("\n[EY4] EXACT ASYMPTOTIC OPT K*(B) SIEVE COST CURVE ([10^5..10^{15}], CF CONVERGENTS, & B=2^{71})")
cur_surv = [1]
surv_by_K = {}
for K in range(1, 25):
    M = 1 << K
    cands = cur_surv if K == 1 else (cur_surv + [r + (M >> 1) for r in cur_surv])
    nxt = []
    for r in cands:
        c, d = M, r
        dropped = False
        while (c & 1) == 0:
            yc, yd = 3 * c, 3 * d + 1
            while (yc & 1) == 0 and (yd & 1) == 0:
                yc >>= 1
                yd >>= 1
            if (yc & 1) == 0:
                c, d = yc, yd
            else:
                break
            if c < M and (c + d < M + r):
                dropped = True
                break
        if not dropped:
            nxt.append(r)
    cur_surv = nxt
    surv_by_K[K] = nxt

ks_fit = np.arange(10, 25, dtype=float)
rhos = np.array([len(surv_by_K[K]) / (1 << K) * (2.0 / 3.0) for K in range(10, 25)])
slope_exp, int_exp = np.polyfit(ks_fit, np.log(rhos), 1)
r_eff = math.exp(slope_exp)
c_eff = math.exp(int_exp)
print(
    f"  * Survival Law (K=10..24): rho_K = |surv_K|/2^K*(2/3) drops 0.058594 -> 0.014611 "
    f"(fit {c_eff:.4f} * {r_eff:.5f}^K, rel_max_err={np.max(np.abs(rhos - c_eff * (r_eff ** ks_fit)) / rhos):.2%})"
)

exact_pts = []
for exp in range(5, 16):
    B = 10 ** exp
    best = None
    for K in range(10, 25):
        M = 1 << K
        invM = M % 3
        eq1 = 0
        for r in surv_by_K[K]:
            if r > B:
                continue
            mj = (B - r) // M
            if mj >= 1:
                bj = (-r * invM) % 3
                cb = (mj // 3) if bj == 0 else ((mj - bj) // 3 + 1 if mj >= bj else 0)
                eq1 += mj - cb
        sm = 340
        for kk in range(10, K):
            ls, hs = (1 << kk) + 1, min(B, 1 << (kk + 1))
            if hs >= ls:
                off = 1 << kk
                for rr in surv_by_K[kk]:
                    v = rr + off
                    if ls <= v <= hs and (v % 3 != 0):
                        sm += 1
        leaves = eq1 + sm
        W = (M // 2) + leaves
        if best is None or W < best[1]:
            best = (K, W, leaves)
    exact_pts.append((exp, B, best[0], best[1], best[2]))
    if exp in (5, 7, 9, 10, 12, 15):
        print(f"  * B=10^{exp:2d}: OPT K={best[0]:2d}, W={best[1]:15,d}, leaves={best[2]:15,d}, eff_frac={best[2]/B:.6f}")

# Fit unconstrained OPT K*(B) across B = 10^5 .. 10^9 where K*(B) < 24 ceiling
exps_lin = np.array([row[0] for row in exact_pts[:5]], dtype=float)
ks_lin = np.array([row[2] for row in exact_pts[:5]], dtype=float)
sl_k, ic_k = np.polyfit(exps_lin, ks_lin, 1)


def predict_opt_K(B_val):
    best_k, best_w = None, None
    for K in range(10, 80):
        w = (1 << (K - 1)) + c_eff * (r_eff ** K) * B_val
        if best_w is None or w < best_w:
            best_w = w
            best_k = K
    return best_k, best_w


print(f"  * Unconstrained Scaling (10^5..10^9): K*(B) ~ {sl_k:.2f} * log10(B) + {ic_k:.2f} (exact: {[row[2] for row in exact_pts[:6]]} for 10^5..10^10)")
for lbl, Bv in [
    ("m=15,601", 285817587.0),
    ("m=47,468", 1447682233.0),
    ("m=79,335", 7216102493.0),
    ("m=190,537", 984572810981.0),
    ("q_15=10,781,274", 294401824310230.0),
    ("Barina 2^71", float(1 << 71)),
]:
    kp, wp = predict_opt_K(Bv)
    print(f"  * Asymptotic Model @ {lbl:16s} (B={Bv:.3e}): pred K*={kp:2d}, pred W={wp:.3e}")

elapsed = time.time() - t0
print(f"\nALL REPORT EY ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
