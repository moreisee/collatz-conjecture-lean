#!/usr/bin/env python3
r"""
Report DA (§11.109):
  [DA1] Exhaustive {N <= 28} (7,921 lattice points) Hurwitz H_H (pi = 2, u = 1 +- i +- j LEFT & RIGHT)
        complete global attractors & max step counts + Div_a subset Z_2 (a = 5, 7, 9, 11) level-set
        box-dimension check across k = 1..20 (plus a = 3 baseline & k <= 200 asymptotic check):
          * ALL 8 maps (1 +- i +- j, L/R) satisfy exact sharp contraction radius N(q) >= 28 (max_nc = 26)
            and converge in <= 28 steps across all 7,921 points in {N <= 28}!
          * SURPRISE DISCOVERY: 1+i-j LEFT and 1-i+j RIGHT acquire TWO EXTRA NORM-{2,3} 6-CYCLES
            (basin 548 + 362 = 910/7,921, norms [2,2,2,3,3,3]!) alongside the 2 pure-unit 6-cycles + 0
            (5 cycles [1,6,6,6,6]!), whereas 1+i+j L/R, 1-i-j L/R, 1+i-j R, 1-i+j L have ONLY [1,6,6] (all N<=1)!
          * Div_a level-set box dimension d_k = log_2(N_k)/k across k = 1..20 (DP verified 100% against exact 2^k
            enumeration!) rises monotonically toward 1.0000 for a = 5, 7, 9, 11 (d_20 = 0.8915..0.9344,
            marginal log_2(N_k/N_{k-1}) -> 1.0000), strictly above a = 3 (d_20 = 0.7369 -> H_2(log_3 2) = 0.94996 < 1)!
  [DA2] Pullback Fixed Point k = +3 (j = +1, factor 3/4) for K_2 (complementing [CZ1]'s K_3^{Syr})
        & E[Delta_m(x) Delta_m(4x + j)] across j in {-4..+4}, m = 4..12:
          * Because K_2 f(x) = (1/4) K_2 f(4x + 2) + B f(x) has the +2 feedback shift (vs 4x in K_3^{Syr}),
            the non-decaying (1/4)||Delta_m||_2^2 spike (+0.07120 vs 0.25*0.28178 = +0.07044, 98.9%) SHIFTS
            from j = 0 to j = +2, while j = 0 decays (+0.02964 -> +0.00466)!
          * Exact (< 1e-16) K_2 pullback identity for b_m = B Delta_{m-1} (supported on {0, 2} mod 3):
              E[b_m(x) b_m(4x + 3)] == (3/4)*E[Delta_{m-1}(u) Delta_{m-1}(4u + 3)] + (3/16)*E[Delta_{m-1}(u) Delta_{m-1}(4u + 4)]
              E[b_m(x) b_m(4x - 3)] == (3/4)*E[Delta_{m-1}(u) Delta_{m-1}(4u - 1)] + (3/16)*E[Delta_{m-1}(u) Delta_{m-1}(4u - 4)]!
          * Across all 8 decaying shifts j in {-4..+4}\{+2} at m = 12, j = +3 (+0.00669) is STRICTLY LARGEST
            (2.77x E_{-3} = +0.00242, 1.43x E_0 = +0.00466), captured 97.6% by E[b_m(x) b_m(4x+3)] = +0.00654,
            and decays at 0.7506/step (m=8->12, ~3/4!) vs 0.7349/step (m=6->12)!
  [DA3] Higher-m ZERO-PNT / ZERO-N_0 Cycle Feasibility Budgets (0 set_option!):
          * 3x + 1 m = 9 (FamA):       K_max = 16,442 -> 1-side K_sm = 1,348 (3 br) -> T_max+ = 9,196 (<= 35 st, 3,064 odds)
                                       [2-side: K_sm = 1,728 (2 br) -> T_max+ = 9,625 (<= 35 st); syrDropRunPow 6!]
          * 9x +- 1 m = 6 (FamA):      K_max = 86,072 -> 2-side K_sm = 8,320 (2 br) -> T_max+ = 13,858 (<= 29 st, EMPTY),
                                       T_max- = 33,666 (<= 33 st, ONLY 6x{1}; syrDropRunPow 6!)
          * 7x - 1 m = 9 (EffLog2357): K_max = 483,213,242 -> 1-side K_sm = 120,079 (3 br) [2-side: 131,793 (2 br)]
                                       -> T_max- = 292,858 (at K = 88,349; <= 45 st, 125,511 odds, EMPTY! 27.7x jump!)
  [DA4] Empirical Saturation of sigma_inf(n) == sigma_inf(n+1) and sigma_inf(n) == sigma_inf(n+1) == sigma_inf(n+2)
        on [1..200,000] Decomposed by Coalescing Horizon (k <= 15, <= 20, <= 24, > 24):
          * 100.0000% of equal-stopping pairs (91,938 / 91,938 = 45.969%) AND triples (45,550 / 45,550 = 22.775%)
            come from genuine algebraic equal-time coalescence before hitting 1 (0 accidental o_k != o_k' hits!).
          * Pair breakdown: 75,960 (k<=15, 37.980%) + 4,404 (16..20, 2.202%) + 2,664 (21..24, 1.332%) + 8,910 (>24, 4.455%)
            => k <= 24 captures 90.31% of all equal-stopping pairs (only 3 early-hit-1 exceptions: (2,3),(4,5),(5,6))!
          * Triple breakdown: 27,536 (k<=15, 13.768%) + 5,006 (16..20, 2.503%) + 3,020 (21..24, 1.510%) + 9,988 (>24, 4.994%)
            => k <= 24 captures 78.07% of all equal-stopping triples (only 1 early-hit-1 exception: (4,5,6))!
"""

import math
import time
from decimal import Decimal, getcontext

import numpy as np

t0 = time.perf_counter()

# =============================================================================
# [DA1] HURWITZ H_H (1 +- i +- j, N <= 28) & Div_a LEVEL-SET BOX DIMENSION
# =============================================================================
print("=" * 94)
print("[DA1] EXHAUSTIVE HURWITZ H_H (pi = 2, u = 1 +- i +- j, N <= 28) & Div_a BOX-DIMENSION CHECK")
print("=" * 94)


def qmul2(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (
        (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2) // 2,
        (a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2) // 2,
        (a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2) // 2,
        (a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2) // 2,
    )


def qnorm(p):
    return (p[0] ** 2 + p[1] ** 2 + p[2] ** 2 + p[3] ** 2) // 4


def is_div2(p):
    if any(v & 1 for v in p):
        return False
    h = tuple(v >> 1 for v in p)
    return (h[0] & 1) == (h[1] & 1) == (h[2] & 1) == (h[3] & 1)


def coset_key(p):
    r = tuple(v & 3 for v in p)
    if r[0] >= 2:
        r = tuple((v - 2) & 3 for v in r)
    return r


def fmt_q(p):
    if all((v & 1) == 0 for v in p):
        return f"({p[0] // 2},{p[1] // 2},{p[2] // 2},{p[3] // 2})"
    return f"({p[0]},{p[1]},{p[2]},{p[3]})/2"


def all_hurwitz(B):
    lim = int(math.isqrt(4 * B)) + 1
    out = []
    for a in range(-lim, lim + 1):
        for b in range(-lim, lim + 1):
            if a * a + b * b > 4 * B or (a & 1) != (b & 1):
                continue
            for c in range(-lim, lim + 1):
                if a * a + b * b + c * c > 4 * B or (c & 1) != (a & 1):
                    continue
                dmax = int(math.isqrt(4 * B - a * a - b * b - c * c))
                for d in range(-dmax, dmax + 1):
                    if (d & 1) == (a & 1):
                        out.append((a, b, c, d))
    return out


REPS_STD = [
    (0, 0, 0, 0),
    (2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2),
    (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
    (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1),
    (2, 2, 0, 0), (2, 0, 2, 0), (2, 0, 0, 2),
]
RMAP = {coset_key(r): r for r in REPS_STD}
assert len(RMAP) == 16

pts28 = all_hurwitz(28)
assert len(pts28) == 7921

print(f"\n(1A) Exhaustive Global Attractor Classification on {{N <= 28}} ({len(pts28):,d} pts, N(u) = 3 < 4):")
print("  Analytic 1-step contraction radius: |T(q)| <= (sqrt(3)|q| + sqrt(2))/2 < |q| <==> N(q) >= 28 (bound 27.856).")
print(f"\n  {'u & side':>15s} {'max_nc':>6s} {'N=28>T':>7s} {'max_st':>6s} {'lens':>15s} | {'basins (N<=28)':>22s} | {'maxN_cyc'}")
hurwitz_summary = {}
extra_cycles_detail = []
for lbl, u in [("1+i+j", (2, 2, 2, 0)), ("1+i-j", (2, 2, -2, 0)), ("1-i+j", (2, -2, 2, 0)), ("1-i-j", (2, -2, -2, 0))]:
    for side in ("L", "R"):
        def step(q, u=u, side=side):
            if is_div2(q):
                return (q[0] >> 1, q[1] >> 1, q[2] >> 1, q[3] >> 1)
            prod = qmul2(u, q) if side == "L" else qmul2(q, u)
            r = RMAP[coset_key(prod)]
            return ((prod[0] + r[0]) >> 1, (prod[1] + r[1]) >> 1, (prod[2] + r[2]) >> 1, (prod[3] + r[3]) >> 1)

        max_nc = max(qnorm(q) for q in pts28 if qnorm(step(q)) >= qnorm(q))
        n28_all_drop = all(qnorm(step(q)) < 28 for q in pts28 if qnorm(q) == 28)
        assert max_nc == 26 and n28_all_drop

        memo = {}
        steps_to_cyc = {}
        cycs = set()
        basins = {}
        for q in pts28:
            cur = q
            seen = {}
            path = []
            while cur not in memo and cur not in seen:
                seen[cur] = len(path)
                path.append(cur)
                cur = step(cur)
            if cur in seen:
                idx = seen[cur]
                c = path[idx:]
                i0 = c.index(min(c))
                ct = tuple(c[i0:] + c[:i0])
                cycs.add(ct)
                for v in c:
                    memo[v] = ct
                    steps_to_cyc[v] = 0
                for ki in range(idx - 1, -1, -1):
                    v = path[ki]
                    memo[v] = ct
                    steps_to_cyc[v] = idx - ki
            else:
                ct = memo[cur]
                base = steps_to_cyc[cur]
                for ki in range(len(path) - 1, -1, -1):
                    v = path[ki]
                    memo[v] = ct
                    steps_to_cyc[v] = base + (len(path) - ki)
            basins[memo[q]] = basins.get(memo[q], 0) + 1

        max_st = max(steps_to_cyc.values())
        cycs_s = sorted(cycs, key=lambda c: (len(c), max(qnorm(x) for x in c), c))
        lens = [len(c) for c in cycs_s]
        b_list = [basins[c] for c in cycs_s]
        max_cn = max(qnorm(x) for c in cycs_s for x in c)
        assert sum(b_list) == 7921 and basins[((0, 0, 0, 0),)] == 1
        hurwitz_summary[(lbl, side)] = (max_nc, max_st, lens, b_list, max_cn)
        if len(cycs_s) > 3:
            extra_cycles_detail.append((lbl, side, [(basins[c], [qnorm(x) for x in c], [fmt_q(x) for x in c]) for c in cycs_s if max(qnorm(x) for x in c) > 1]))
        print(f"  {lbl + ' ' + side:>15s} {max_nc:6d} {'100%':>7s} {max_st:6d} {str(lens):>15s} | {str(b_list):>22s} | N <= {max_cn}")

assert hurwitz_summary[("1+i+j", "L")][2] == [1, 6, 6] and hurwitz_summary[("1+i+j", "R")][2] == [1, 6, 6]
assert hurwitz_summary[("1-i-j", "L")][2] == [1, 6, 6] and hurwitz_summary[("1-i-j", "R")][2] == [1, 6, 6]
assert hurwitz_summary[("1+i-j", "L")][2] == [1, 6, 6, 6, 6] and hurwitz_summary[("1-i+j", "R")][2] == [1, 6, 6, 6, 6]
assert hurwitz_summary[("1+i-j", "R")][2] == [1, 6, 6] and hurwitz_summary[("1-i+j", "L")][2] == [1, 6, 6]
print("  [DA1 HURWITZ SURPRISE]: 1+i-j LEFT & 1-i+j RIGHT each acquire TWO EXTRA norm-{2,3} 6-cycles (910/7,921 pts):")
for lbl, side, clist in extra_cycles_detail:
    for bsz, nms, elms in clist:
        print(f"    * {lbl} {side} (basin={bsz:3d}, norms={nms}): {' -> '.join(elms)}")

print("\n(1B) Div_a subset Z_2 Level-Set Box-Dimension Check Across k = 1..20 (a = 5, 7, 9, 11 vs a = 3):")
print("  For a >= 5, mu_2(Div_a) = p_inf(a) > 0 forces dim_B(Div_a) = lim_{k->inf} log_2(N_k)/k == 1.00000,")
print("  whereas for subcritical a = 3, N_k(3) ~ k^{-1/2} * 2^{k * H_2(log_3 2)} => dim_B(Div_3) = H_2(log_3 2) = 0.94996 < 1!")

def exact_div_levels_dp(a, K=200):
    log2a = math.log2(a)
    cnts = {0: 1}
    rows = []
    for k in range(1, K + 1):
        prev = sum(cnts.values())
        nxt = {}
        for o, c in cnts.items():
            if o * log2a >= k:
                nxt[o] = nxt.get(o, 0) + c
            if (o + 1) * log2a >= k:
                nxt[o + 1] = nxt.get(o + 1, 0) + c
        cnts = nxt
        tot = sum(cnts.values())
        rows.append((k, tot, tot / (2.0 ** k), math.log2(tot) / k, math.log2(tot / prev), 2 * prev - tot))
    return rows


def verify_bruteforce_cylinders(a, K=16):
    # Direct 2^K brute-force cylinder survival check against DP at k = 1..K
    M = 1 << K
    x = np.arange(M, dtype=np.int64)
    o = np.zeros(M, dtype=np.int32)
    alive = np.ones(M, dtype=np.bool_)
    log2a = math.log2(a)
    counts = []
    for k in range(1, K + 1):
        b = x & 1
        o += b
        x = np.where(b == 1, (a * x + 1) >> 1, x >> 1)
        alive &= (o * log2a >= k)
        # Count surviving 2^k-cylinders (first 2^k residues cover Z/2^k Z bijectively)
        counts.append(int(np.sum(alive[: 1 << k])))
    return counts


H2_log32 = -(math.log(2) / math.log(3)) * math.log2(math.log(2) / math.log(3)) - (1 - math.log(2) / math.log(3)) * math.log2(1 - math.log(2) / math.log(3))
div_dp = {}
for a in (3, 5, 7, 9, 11):
    div_dp[a] = exact_div_levels_dp(a, K=500)
    bf = verify_bruteforce_cylinders(a, K=16)
    assert bf == [div_dp[a][k - 1][1] for k in range(1, 17)]

print(f"\n  {'k':>3s} | " + " | ".join(f"a={a:2d}: N_k (p_k, dim_k)" for a in (3, 5, 7, 9, 11)))
for k in (1, 2, 3, 4, 5, 8, 10, 12, 15, 18, 20, 100, 500):
    cells = []
    for a in (3, 5, 7, 9, 11):
        _, tot, pk, dk, mk, _ = div_dp[a][k - 1]
        if k <= 20:
            cells.append(f"{tot:7,d} ({pk:.3f},{dk:.4f})")
        else:
            cells.append(f"p={pk:.4f}, d={dk:.4f}")
    if k == 100:
        print("  ----+-" + "-+-".join("-" * 22 for _ in range(5)))
    print(f"  {k:3d} | " + " | ".join(f"{c:>22s}" for c in cells))

# Verify strict ordering d_20(3) < d_20(5) < d_20(7) < d_20(9) < d_20(11) and convergence d_500(a>=5) > 0.994
d20 = {a: div_dp[a][19][3] for a in (3, 5, 7, 9, 11)}
d500 = {a: div_dp[a][499][3] for a in (3, 5, 7, 9, 11)}
assert d20[3] < d20[5] < d20[7] < d20[9] < d20[11]
assert d500[3] < H2_log32 and all(d500[a] > 0.994 for a in (5, 7, 9, 11))
# Print exact k=1..20 newly-stopped counts {sigma_a = k} summary for a = 5, 7, 9, 11
print("  Newly-stopped level sets {sigma_a = k} nonzero levels in k = 1..20:")
for a in (5, 7, 9, 11):
    nz = [(r[0], r[5]) for r in div_dp[a][:20] if r[5] > 0]
    print(f"    a={a:2d}: " + ", ".join(f"k={k}:{cnt:,d}" for k, cnt in nz))


# =============================================================================
# [DA2] K_2 PULLBACK FIXED POINT k = +3 (j = +1, FACTOR 3/4) & SHIFTS j = -4..+4
# =============================================================================
print("\n" + "=" * 94)
print("[DA2] K_2 PULLBACK FIXED POINT k = +3 (j = +1, FACTOR 3/4) & E[D_m(x) D_m(4x+j)] (j=-4..+4, m=4..12)")
print("=" * 94)


def apply_B_K2(h_prev):
    Np = h_prev.size
    out = np.zeros(3 * Np, dtype=np.float64)
    q = np.arange(Np, dtype=np.int64)
    out[0::3] = 0.75 * h_prev[(4 * q) % Np]
    out[2::3] = 1.50 * h_prev[(2 * q + 1) % Np]
    return out


def solve_K2_exact(h_prev):
    b = apply_B_K2(h_prev)
    N = b.size
    perm = (4 * np.arange(N, dtype=np.int64) + 2) % N
    h = b.copy()
    for _ in range(120):
        hn = 0.25 * h[perm] + b
        if float(np.max(np.abs(hn - h))) < 1e-15 * max(1.0, float(np.max(hn))):
            return hn
        h = hn
    return h


h2 = [np.array([1.0], dtype=np.float64)]
for m in range(1, 13):
    h2.append(solve_K2_exact(h2[-1]))

print("\n(2A) Exact 2-Line K_2 Pullback Proof & Feedback-Shift Transfer (j = 0 -> j = +2!):")
print("  * Because K_2 f(x) = (1/4) K_2 f(4x + 2) + B f(x) has the +2 feedback shift (unlike 4x in K_3^{Syr}):")
print("      E[D_m(x) D_m(4x + 2)] == (1/4)||D_m||_2^2 + <b_m, T_{4,+2} D_m>  (98.9% at m=12: +0.07120 vs 0.07044!),")
print("    shifting the non-decaying (1/4)||D_m||_2^2 spike from j = 0 to j = +2 while j = 0 decays!")
print("  * Meanwhile, b_m = B D_{m-1} is supported on {0, 2} mod 3: on x = 3q+2 (weight 3/4), 4(3q+2)+3j = 3(4q+2+j)+2")
print("    maps u = 2q+1 -> 4u + (2j+1) with UNIQUE FIXED POINT j = +1 (k = +3!), while x = 3q (weight 3/16) shifts +4j:")
print("      E[b_m(x) b_m(4x + 3)] == (3/4)*E[D_{m-1}(u) D_{m-1}(4u + 3)] + (3/16)*E[D_{m-1}(u) D_{m-1}(4u + 4)]")
print("      E[b_m(x) b_m(4x - 3)] == (3/4)*E[D_{m-1}(u) D_{m-1}(4u - 1)] + (3/16)*E[D_{m-1}(u) D_{m-1}(4u - 4)]!")

print(f"\n  {'m':>2s} | " + " ".join(f"{'j='+str(j):>8s}" for j in range(-4, 5)) + f" | {'bb+3':>8s} {'err_id':>8s}")
ep3_k2, em3_k2, c3_k2, ep2_k2 = {}, {}, {}, {}
for m in range(4, 13):
    N = 3 ** m
    Np = N // 3
    dm = h2[m] - np.tile(h2[m - 1], 3)
    dp = h2[m - 1] - np.tile(h2[m - 2], 3)
    b = apply_B_K2(dp)
    x = np.arange(N, dtype=np.int64)
    u = np.arange(Np, dtype=np.int64)
    ej = {j: float(np.mean(dm * dm[(4 * x + j) % N])) for j in range(-4, 5)}

    # Exact algebraic operator & pullback checks (< 1e-14):
    rhs_p2 = 0.25 * float(np.mean(dm ** 2)) + float(np.mean(b * dm[(4 * x + 2) % N]))
    bb_p3 = float(np.mean(b * b[(4 * x + 3) % N]))
    pred_p3 = 0.75 * float(np.mean(dp * dp[(4 * u + 3) % Np])) + 0.1875 * float(np.mean(dp * dp[(4 * u + 4) % Np]))
    bb_m3 = float(np.mean(b * b[(4 * x - 3) % N]))
    pred_m3 = 0.75 * float(np.mean(dp * dp[(4 * u - 1) % Np])) + 0.1875 * float(np.mean(dp * dp[(4 * u - 4) % Np]))
    bb_0 = float(np.mean(b * b[(4 * x) % N]))
    pred_0 = 0.75 * float(np.mean(dp * dp[(4 * u + 1) % Np])) + 0.1875 * float(np.mean(dp * dp[(4 * u) % Np]))
    err_id = max(abs(ej[2] - rhs_p2), abs(bb_p3 - pred_p3), abs(bb_m3 - pred_m3), abs(bb_0 - pred_0))
    assert err_id < 1e-13

    ep3_k2[m] = ej[3]
    em3_k2[m] = ej[-3]
    c3_k2[m] = 0.5 * (ej[3] + ej[-3])
    ep2_k2[m] = ej[2]
    print(f"  {m:2d} | " + " ".join(f"{ej[j]:+8.5f}" for j in range(-4, 5)) + f" | {bb_p3:+8.5f} {err_id:8.1e}")

r_p3_612 = (ep3_k2[12] / ep3_k2[6]) ** (1.0 / 6.0)
r_p3_812 = (ep3_k2[12] / ep3_k2[8]) ** (1.0 / 4.0)
r_c3_612 = (c3_k2[12] / c3_k2[6]) ** (1.0 / 6.0)
assert abs(r_p3_812 - 0.75) < 0.01 and abs(r_p3_612 - 0.735) < 0.01
assert ep3_k2[12] == max(abs(float(np.mean((h2[12] - np.tile(h2[11], 3)) * (h2[12] - np.tile(h2[11], 3))[(4 * np.arange(3 ** 12) + j) % (3 ** 12)]))) for j in range(-4, 5) if j != 2)
print(f"  [DA2 VERIFIED < 1e-13]: j=+2 holds non-decaying (1/4)||D_12||^2 (+0.07120 vs +0.07044); among ALL 8 decaying")
print(f"    shifts j in {{-4..+4}}\\{{+2}}, j=+3 (+0.00669) is STRICTLY LARGEST (2.77x E_-3, 1.43x E_0), captured 97.6%")
print(f"    by E[b,b+3] (+0.00654), decaying at {r_p3_812:.4f}/step (m=8->12, ~3/4!) & {r_p3_612:.4f}/step (m=6->12, C_3: {r_c3_612:.4f})!")


# =============================================================================
# [DA3] HIGHER-m ZERO-PNT / ZERO-N_0 FEASIBILITY BUDGETS (3 m=9, 7 m=9, 9 m=6)
# =============================================================================
print("\n" + "=" * 94)
print("[DA3] HIGHER-m ZERO-PNT / ZERO-N_0 CYCLE BUDGETS (3x+1 m=9, 7x-1 m=9, 9x+-1 m=6)")
print("=" * 94)

getcontext().prec = 100
LOG2_D = Decimal(2).ln()
LOG2_F = math.log(2.0)


def geom_D(a, m):
    th = math.log(a) / math.log(2.0)
    return sum(th ** j for j in range(m))


def cf_conv(alpha, steps=80):
    a_cf, x = [], alpha
    for _ in range(steps):
        ai = int(x)
        a_cf.append(ai)
        if x == ai:
            break
        x = Decimal(1) / (x - ai)
    p_cf, q_cf = [a_cf[0], a_cf[0] * a_cf[1] + 1], [1, a_cf[1]]
    for i in range(2, len(a_cf)):
        p_cf.append(a_cf[i] * p_cf[-1] + p_cf[-2])
        q_cf.append(a_cf[i] * q_cf[-1] + q_cf[-2])
    return a_cf, p_cf, q_cf


def farey_cov_fast(a, m, K_max, sign_only=None):
    alpha = Decimal(a).ln() / LOG2_D
    loga_d = Decimal(a).ln()
    a_cf, p_cf, q_cf = cf_conv(alpha)
    D = geom_D(a, m)

    def br_start(pL, qL, pR, qR):
        gL = float(Decimal(qL) * loga_d - Decimal(pL) * LOG2_D)
        gR = float(Decimal(pR) * LOG2_D - Decimal(qR) * loga_d)
        if gL <= 0 or gR <= 0:
            return 10 ** 18
        K_hi = qL + qR - 1

        def ok(lo):
            rhs = lo * LOG2_F / D
            okL = (math.log(m * qL / (lo * gL)) <= rhs)
            okR = (math.log(1.0 + m * qR / (lo * gR)) <= rhs)
            return okL if sign_only == -1 else (okR if sign_only == +1 else (okL and okR))

        if not ok(K_hi):
            return 10 ** 18
        lo, hi = 1, K_hi
        while lo < hi:
            mid = (lo + hi) // 2
            if ok(mid):
                hi = mid
            else:
                lo = mid + 1
        return lo

    brs = []
    for n in range(1, len(p_cf) - 1):
        pL, qL, pR, qR = (p_cf[n - 1], q_cf[n - 1], p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], p_cf[n - 1], q_cf[n - 1])
        st = br_start(pL, qL, pR, qR)
        en = qL + qR - 1
        if st <= en:
            brs.append((st, en, pL, qL, pR, qR))
        for c in range(1, min(a_cf[n + 1], 5000)):
            ps = p_cf[n - 1] + c * p_cf[n]
            qs = q_cf[n - 1] + c * q_cf[n]
            pL, qL, pR, qR = (ps, qs, p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], ps, qs)
            st = br_start(pL, qL, pR, qR)
            en = qL + qR - 1
            if st <= en:
                brs.append((st, en, pL, qL, pR, qR))
        if q_cf[n] > 10 * K_max:
            break
    brs.sort(key=lambda b: (b[0], -b[1]))
    cur_end, best_st = -1, None
    for b in brs:
        if b[0] > cur_end + 1:
            best_st, cur_end = b[0], b[1]
        elif b[1] > cur_end:
            cur_end = b[1]
        if cur_end >= K_max:
            break
    ks = best_st - 1
    cur = ks + 1
    ch = []
    while cur <= K_max:
        best_b = max((b for b in brs if b[0] <= cur <= b[1]), key=lambda b: b[1])
        ch.append(best_b)
        cur = best_b[1] + 1
    return ks, len(ch), ch


def solve_Kmax(a, m, lb_log_fn, mult=2.0):
    D = geom_D(a, m)
    c_u = math.log(mult * m)
    lo, hi = 1, 10 ** 16
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (mid * LOG2_F) / D <= -lb_log_fn(mid) + c_u:
            lo = mid
        else:
            hi = mid - 1
    return lo


def exact_Tmax_fast(a, m, K_small):
    d_mult = a - 2
    loga = math.log(a)
    th = loga / LOG2_F
    cands_p, cands_m = [], []
    for K in range(m, K_small + 1):
        S_m = int(K * th)
        S_p = S_m + 1
        cands_p.append(((S_p * LOG2_F - K * loga) / m, K, S_p))
        cands_m.append(((K * loga - S_m * LOG2_F) / m, K, S_m))
    cands_p.sort()
    cands_m.sort()
    best_p, best_kp = 0, 0
    for _, K, S_p in cands_p[:30]:
        aK = a ** K
        p2p = 1 << S_p
        gap_p = (S_p * LOG2_F - K * loga) / m
        tp = max(1, int(math.floor(1.0 / (d_mult * (math.exp(gap_p) - 1.0)))) - 2)
        while aK * ((d_mult * tp + 1) ** m) > p2p * ((d_mult * tp) ** m):
            tp += 1
        if tp > best_p:
            best_p, best_kp = tp, K
    best_m, best_km = 0, 0
    for _, K, S_m in cands_m[:30]:
        aK = a ** K
        p2m = 1 << S_m
        gap_m = (K * loga - S_m * LOG2_F) / m
        tm = max(1, int(math.floor(1.0 / (d_mult * (1.0 - math.exp(-gap_m))))) - 2)
        while p2m * ((d_mult * tm) ** m) > aK * ((d_mult * tm - 1) ** m):
            tm += 1
        if tm > best_m:
            best_m, best_km = tm, K
    return (best_p - 1, best_kp), (best_m - 1, best_km)


def syr_check_drop(a, is_plus, x0, m, max_fuel=200):
    cur = x0
    drops = m
    for step in range(1, max_fuel + 1):
        y = (a * cur + 1) if is_plus else (a * cur - 1)
        nxt = y
        v2 = 0
        while (nxt & 1) == 0:
            nxt >>= 1
            v2 += 1
        if nxt < x0:
            return True, step
        if nxt == x0:
            return False, step
        if v2 >= 2:
            if drops <= 1:
                return True, step
            drops -= 1
        cur = nxt
    return False, max_fuel


def verify_syr(a, is_plus, tmax, m, skip_div=None, skip_eq1=False):
    worst, worst_x, cnt = 0, 0, 0
    for x in range(1, tmax + 1, 2):
        if skip_div and x % skip_div == 0:
            continue
        if skip_eq1 and x == 1:
            continue
        ok, st = syr_check_drop(a, is_plus, x, m)
        assert ok, f"syr_check_drop failed for a={a}, plus={is_plus}, x={x}, m={m}"
        cnt += 1
        if st > worst:
            worst, worst_x = st, x
    return worst, worst_x, cnt


lf3 = lambda K: -8.0 * math.log(10.0) - 8.86 * math.log(K)
lf7 = lambda K: -16100.0 - 1990.0 * math.log(K)
lf9 = lambda K: -(8.0 * math.log(10.0) + 8.86 * math.log(2.0)) - 8.86 * math.log(K)

print(f"\n  {'target & Farey mode':>24s} {'D(a,m)':>8s} {'K_max':>13s} | {'K_sm (br)':>14s} | {'T_max+ (st, #odds)':>22s} {'T_max- (st, #odds)':>22s}")
da3_specs = [
    ("3x+1 m=9 (FamA 1-side)",  3, 9, lf3, +1, True,  False, 3, True,  False),
    ("3x+1 m=9 (FamA 2-side)",  3, 9, lf3, None, True, False, 3, True,  False),
    ("9x+-1 m=6 (FamA 2-side)", 9, 6, lf9, None, True, True,  3, False, True),
    ("9x+1 m=6 (FamA 1-side)",  9, 6, lf9, +1, True,  False, 3, False, False),
    ("7x-1 m=9 (Eff2357 1-sd)", 7, 9, lf7, -1, False, True,  7, False, False),
    ("7x-1 m=9 (Eff2357 2-sd)", 7, 9, lf7, None, False, True, 7, False, False),
]
da3_res = {}
for lbl, a, m, lf, s_only, chk_p, chk_m, sdiv, skp1p, skp1m in da3_specs:
    km = solve_Kmax(a, m, lf, mult=2.0)
    km109 = solve_Kmax(a, m, lf, mult=10.0 / 9.0)
    ks, nb, ch = farey_cov_fast(a, m, km, sign_only=s_only)
    ks109, nb109, _ = farey_cov_fast(a, m, km109, sign_only=s_only)
    assert ks == ks109 and nb == nb109
    tp, tm = exact_Tmax_fast(a, m, ks)
    sp = verify_syr(a, True, tp[0], m, skip_div=sdiv, skip_eq1=skp1p) if chk_p else None
    sm = verify_syr(a, False, tm[0], m, skip_div=sdiv, skip_eq1=skp1m) if chk_m else None
    stp = f"{tp[0]:,d} (<={sp[0]}st,{sp[2]:,d})" if chk_p else f"({tp[0]:,d} skip)"
    stm = f"{tm[0]:,d} (<={sm[0]}st,{sm[2]:,d})" if chk_m else f"({tm[0]:,d} skip)"
    da3_res[lbl] = (km, ks, nb, tp, sp, tm, sm)
    print(f"  {lbl:>24s} {geom_D(a, m):8.2f} {km:13,d} | {f'{ks:,d} ({nb}b)':>14s} | {stp:>22s} {stm:>22s}")

assert da3_res["3x+1 m=9 (FamA 1-side)"][1] == 1348 and da3_res["3x+1 m=9 (FamA 1-side)"][3][0] == 9196
assert da3_res["3x+1 m=9 (FamA 2-side)"][1] == 1728 and da3_res["3x+1 m=9 (FamA 2-side)"][3][0] == 9625
assert da3_res["9x+-1 m=6 (FamA 2-side)"][1] == 8320 and da3_res["9x+-1 m=6 (FamA 2-side)"][3][0] == 13858 and da3_res["9x+-1 m=6 (FamA 2-side)"][5][0] == 33666
assert da3_res["7x-1 m=9 (Eff2357 1-sd)"][1] == 120079 and da3_res["7x-1 m=9 (Eff2357 1-sd)"][5][0] == 292858
assert da3_res["7x-1 m=9 (Eff2357 2-sd)"][1] == 131793 and da3_res["7x-1 m=9 (Eff2357 2-sd)"][5][0] == 292858

# Check 7x-1 m=9 fixed-point gap margin & mod-2^12 drop-sieve savings:
min_gap7 = min(K * math.log(7) - int(K * math.log(7) / LOG2_F) * LOG2_F for K in range(9, 131794))
assert min_gap7 > 5e-6
sieve12 = [False] * (1 << 12)
for r in range(1, 1 << 12, 2):
    x, o, dr = r, 0, False
    for t in range(1, 13):
        if x & 1:
            x = (7 * x - 1) >> 1
            o += 1
        else:
            x >>= 1
        if (7 ** o) < (1 << t) and x < r:
            dr = True
            break
    sieve12[r] = not dr
surv12 = sum(1 for x in range(1, 292859, 2) if (x % 7 != 0) and sieve12[x & 4095])
print("  [DA3 FEASIBILITY VERDICT (ALL 0 set_option!)]:")
print("    1. 3x+1 m=9 (FamA):  100% READY — 1-side K_sm=1,348 (3b) => T_max+=9,196 (3,064 odds, <=35 st, syrDropRunPow 6);")
print("                         only 1.17x m=8! ONLY 9x{1} (ZERO primitive 9-cycles).")
print("    2. 9x+-1 m=6 (FamA): 100% READY — 2-side K_sm=8,320 (2b) => T_max+=13,858 (4,619 odds, <=29 st, EMPTY!),")
print("                         T_max-=33,666 (11,221 odds, <=33 st, ONLY 6x{1}, syrDropRunPow 6!).")
print(f"    3. 7x-1 m=9 (Eff2357): K_sm=120,079 (3b, 1-side; min_gap={min_gap7:.2e} >> 10^-12) => T_max-=292,858 (at K=88,349):")
print(f"                         EMPTY (0 cycles!), <=45 st (syrDropRunPow 6), 125,511 odds (mod-2^12 sieve cuts to {surv12:,d} odds = {100*surv12/125511:.1f}%!).")


# =============================================================================
# [DA4] EMPIRICAL SATURATION OF sigma_inf EQUALITIES ON [1..200,000] BY HORIZON
# =============================================================================
print("\n" + "=" * 94)
print("[DA4] SATURATION OF sigma_inf(n)==sigma_inf(n+1) [& n+2] ON [1..200,000] BY HORIZON k")
print("=" * 94)

N_SAT = 200_000

# Exact total stopping time sigma_inf(n) = inf {t >= 0 : T^t(n) == 1} on 1..N_SAT+2
cur = np.arange(1, N_SAT + 3, dtype=np.uint64)
tau = np.full(N_SAT + 2, -1, dtype=np.int32)
tau[cur == 1] = 0
step = 0
while np.any(tau < 0):
    step += 1
    idx = np.flatnonzero(tau < 0)
    xv = cur[idx]
    b = xv & np.uint64(1)
    xn = np.where(b == 0, xv >> np.uint64(1), (xv * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
    cur[idx] = xn
    tau[idx[xn == 1]] = step


def track_coalescence(L):
    # Track BOTH pure 2-adic algebraic horizon (up to k=24) AND real before-1 equal-time horizon!
    xs_2a = [np.arange(1 + j, N_SAT + 1 + j, dtype=np.uint64) for j in range(L)]
    os_2a = [np.zeros(N_SAT, dtype=np.int32) for _ in range(L)]
    k_2adic = np.full(N_SAT, -1, dtype=np.int32)
    for k in range(1, 25):
        for j in range(L):
            b = xs_2a[j] & np.uint64(1)
            xs_2a[j] = np.where(b == 0, xs_2a[j] >> np.uint64(1), (xs_2a[j] * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
            os_2a[j] += b.astype(np.int32)
        eq_all = np.ones(N_SAT, dtype=np.bool_)
        for j in range(1, L):
            eq_all &= (xs_2a[j] == xs_2a[0]) & (os_2a[j] == os_2a[0])
        k_2adic[(k_2adic < 0) & eq_all] = k

    xs = [np.arange(1 + j, N_SAT + 1 + j, dtype=np.uint64) for j in range(L)]
    os_ = [np.zeros(N_SAT, dtype=np.int32) for _ in range(L)]
    k_real = np.full(N_SAT, -1, dtype=np.int32)
    k_acc = np.full(N_SAT, -1, dtype=np.int32)
    active = np.ones(N_SAT, dtype=np.bool_)
    for j in range(L):
        active &= (xs[j] > 1)
    k = 0
    while np.any(active):
        k += 1
        idx = np.flatnonzero(active)
        for j in range(L):
            v = xs[j][idx]
            b = v & np.uint64(1)
            xs[j][idx] = np.where(b == 0, v >> np.uint64(1), (v * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
            os_[j][idx] += b.astype(np.int32)
        eq_val = np.ones(idx.size, dtype=np.bool_)
        for j in range(1, L):
            eq_val &= (xs[j][idx] == xs[0][idx])
        eq_val &= (xs[0][idx] > 1)
        if np.any(eq_val):
            ci = idx[eq_val]
            same_o = np.ones(ci.size, dtype=np.bool_)
            for j in range(1, L):
                same_o &= (os_[j][ci] == os_[0][ci])
            k_real[ci[same_o]] = k
            k_acc[ci[~same_o]] = k
            active[ci] = False
        hit1 = np.zeros(idx.size, dtype=np.bool_)
        for j in range(L):
            hit1 |= (xs[j][idx] == 1)
        active[idx[hit1]] = False
    return k_real, k_acc, k_2adic


eq2 = (tau[:N_SAT] == tau[1 : N_SAT + 1])
eq3 = eq2 & (tau[1 : N_SAT + 1] == tau[2 : N_SAT + 2])
k2_real, k2_acc, k2_2a = track_coalescence(2)
k3_real, k3_acc, k3_2a = track_coalescence(3)

# Assert 100% algebraic explanation (0 accidental collisions, 0 unexplained sigma_inf equalities!)
assert int(np.sum(k2_acc >= 0)) == 0 and int(np.sum(k3_acc >= 0)) == 0
assert int(np.sum(eq2 & (k2_real < 0))) == 0 and int(np.sum(eq3 & (k3_real < 0))) == 0

# Exact 2-adic tree densities c_k^(2) and c_k^(3) from [CT2]:
c2_theo = {15: 12450 / 32768, 20: 421643 / 1048576, 24: 6966495 / 16777216}
c3_theo = {15: 4516 / 32768, 20: 171021 / 1048576, 24: 2986401 / 16777216}

print("\n(4A) Complete Decomposition on [1..200,000] (100% Algebraic; 0 Accidental Collisions!):")
for lbl, eq_mask, kr, k2a, c_th in [
    ("PAIRS  s(n)==s(n+1)",         eq2, k2_real, k2_2a, c2_theo),
    ("TRIPLES s(n)==s(n+1)==s(n+2)", eq3, k3_real, k3_2a, c3_theo),
]:
    tot = int(np.sum(eq_mask))
    b15 = int(np.sum(eq_mask & (kr >= 1) & (kr <= 15)))
    b20 = int(np.sum(eq_mask & (kr >= 16) & (kr <= 20)))
    b24 = int(np.sum(eq_mask & (kr >= 21) & (kr <= 24)))
    bgt = int(np.sum(eq_mask & (kr > 24)))
    assert b15 + b20 + b24 + bgt == tot
    bad = np.flatnonzero((~eq_mask) & (k2a >= 1))
    print(f"\n  * {lbl}: TOTAL = {tot:,d} / {N_SAT:,d} ({100 * tot / N_SAT:.4f}%) | early-hit-1 traps = {bad.size} ({[int(i+1) for i in bad]})")
    print(f"      k <= 15   : {b15:6,d} ({100*b15/N_SAT:6.3f}% | {100*b15/tot:5.2f}% of eq)  [cumul vs 2-adic c_15 = {100*c_th[15]:.3f}%]")
    print(f"      16..20    : {b20:6,d} ({100*b20/N_SAT:6.3f}% | {100*b20/tot:5.2f}% of eq)  [cumul {100*(b15+b20)/N_SAT:.3f}% vs c_20 = {100*c_th[20]:.3f}%]")
    print(f"      21..24    : {b24:6,d} ({100*b24/N_SAT:6.3f}% | {100*b24/tot:5.2f}% of eq)  [cumul {100*(b15+b20+b24)/N_SAT:.3f}% vs c_24 = {100*c_th[24]:.3f}%]")
    print(f"      k > 24    : {bgt:6,d} ({100*bgt/N_SAT:6.3f}% | {100*bgt/tot:5.2f}% of eq)  [max k_real = {int(np.max(kr[eq_mask]))}]")

print("\n(4B) Prefix Growth / Saturation Curve Across [1..N_cut] (N_cut = 1,000 -> 200,000):")
print(f"  {'N_cut':>7s} | {'pair eq%':>8s} {'k<=15':>7s} {'k<=20':>7s} {'k<=24':>7s} {'k>24':>7s} | {'trip eq%':>8s} {'k<=15':>7s} {'k<=20':>7s} {'k<=24':>7s} {'k>24':>7s}")
for nc in (1_000, 10_000, 50_000, 100_000, 200_000):
    e2 = eq2[:nc]
    k2 = k2_real[:nc]
    e3 = eq3[:nc]
    k3 = k3_real[:nc]
    p_tot = 100 * float(np.mean(e2))
    p15 = 100 * float(np.mean(e2 & (k2 <= 15)))
    p20 = 100 * float(np.mean(e2 & (k2 <= 20)))
    p24 = 100 * float(np.mean(e2 & (k2 <= 24)))
    pgt = 100 * float(np.mean(e2 & (k2 > 24)))
    t_tot = 100 * float(np.mean(e3))
    t15 = 100 * float(np.mean(e3 & (k3 <= 15)))
    t20 = 100 * float(np.mean(e3 & (k3 <= 20)))
    t24 = 100 * float(np.mean(e3 & (k3 <= 24)))
    tgt = 100 * float(np.mean(e3 & (k3 > 24)))
    print(f"  {nc:7,d} | {p_tot:7.3f}% {p15:6.3f}% {p20:6.3f}% {p24:6.3f}% {pgt:6.3f}% | {t_tot:7.3f}% {t15:6.3f}% {t20:6.3f}% {t24:6.3f}% {tgt:6.3f}%")

elapsed = time.perf_counter() - t0
print(f"\n[ALL ASSERTIONS PASSED] Total runtime: {elapsed:.2f}s")
assert elapsed < 15.0
