#!/usr/bin/env python3
"""
Report EI:
  [EI1] Conditional o_0 == o_1 Collapse Mechanism to r = 500 (MC 5,000 x 400-bit) for
        d in {1, 6561, 65537} under 3x+1 vs 5x+1 (stay drift, excursion drift, c_r).
  [EI2] Unbounded Elementary m = 9 [103..251] (150 signs, closing [5..251]),
        m = 10 [5..31] (14 moduli, 28 signs), & Direct-Return 5x +- 1 (1 <= C.K <= 200).
  [EI3] [15,003..17,501] Odd-Moduli Census (1,250 moduli, 2,500 signs, m <= 5, x_0 <= 2,000),
        closing 8,750 odd moduli = 17,500 signs [3..17,501].
  [EI4] Exact 3x + 1 B_min Ladder (k_crit = 6,291, 6,956, 7,621, 8,286) & mod 2^{15}
        (OPT K = 15) Lean Leaf Budgets for C.K <= 6,955 & C.K <= 7,620 (plus <= 8,285).
"""

import math
import random
import statistics
import time
from decimal import Decimal, getcontext

t0 = time.time()
getcontext().prec = 100
ln2 = Decimal(2).ln()
log2_3 = Decimal(3).ln() / ln2

print("=" * 98)
print("REPORT EI: o_0==o_1 DRIFT TO r=500, m=9/10 & 5x<=200, [15003..17501], & OPT K=15 BUDGETS")
print("=" * 98)


# =============================================================================
# [EI1] CONDITIONAL o_0 == o_1 DRIFT & COALESCENCE OUT TO r = 500 (5k x 400-bit)
# =============================================================================
print("\n[EI1] CONDITIONAL o_0 == o_1 COLLAPSE TO r = 500 (MC 5,000 x 400-bit, d in {1, 6561, 65537})")
rng_ei = random.Random(123)
xs_ei = [rng_ei.randrange(1 << 399, 1 << 400) for _ in range(5000)]
N_ei = len(xs_ei)
ks_ei = (20, 40, 100, 200, 300, 400, 500)

ei1_res = {}
for a in (3, 5):
    for d in (1, 6561, 65537):
        cnt = {k: 0 for k in ks_ei}
        eq_o_diffs = {k: [] for k in (20, 100, 200, 500)}
        stay_sum = 0.0
        stay_n = 0
        exc_sum = 0.0
        exc_n = 0
        for x in xs_ei:
            ca, cb = x, x + d
            o0 = o1 = 0
            last_eq_r = 0
            last_eq_diff = d
            coaled = False
            for step in range(1, 501):
                prev_eq = (o0 == o1)
                prev_diff = abs(ca - cb) if prev_eq else 0
                if ca & 1:
                    ca = (a * ca + 1) >> 1
                    o0 += 1
                else:
                    ca >>= 1
                if cb & 1:
                    cb = (a * cb + 1) >> 1
                    o1 += 1
                else:
                    cb >>= 1
                if ca == cb:
                    for k in ks_ei:
                        if k >= step:
                            cnt[k] += 1
                    coaled = True
                    break
                if o0 == o1:
                    nd = abs(ca - cb)
                    if prev_eq:
                        stay_sum += math.log(nd / prev_diff)
                        stay_n += 1
                    exc_sum += math.log(nd / last_eq_diff) / (step - last_eq_r)
                    exc_n += 1
                    last_eq_r = step
                    last_eq_diff = nd
                    if step in eq_o_diffs:
                        eq_o_diffs[step].append(nd)
        rates = {k: round(cnt[k] / N_ei, 4) for k in ks_ei}
        md = {k: round(statistics.median(eq_o_diffs[k]), 1) for k in (20, 100, 200, 500)}
        stay_drift = round(stay_sum / stay_n, 5)
        exc_drift = round(exc_sum / exc_n, 5)
        ei1_res[(a, d)] = (rates, stay_drift, exc_drift, md)
        print(
            f"  * a={a} d={d:5d}: c_r={[rates[k] for k in ks_ei]} "
            f"| stay_drift={stay_drift:+.5f}, exc_drift={exc_drift:+.5f}, "
            f"med_diff(20,100,200,500)={[md[k] for k in (20, 100, 200, 500)]}"
        )

assert abs(ei1_res[(3, 65537)][1] - 0.5 * math.log(0.75)) < 0.005
assert abs(ei1_res[(5, 65537)][1] - 0.5 * math.log(1.25)) < 0.005
assert ei1_res[(3, 1)][0][500] > 0.65 and ei1_res[(3, 6561)][0][500] > 0.37 and ei1_res[(3, 65537)][0][500] > 0.35
assert ei1_res[(3, 65537)][3][500] <= 10.0
assert ei1_res[(5, 1)][0][500] == ei1_res[(5, 1)][0][100] and ei1_res[(5, 65537)][0][500] == 0.0
assert ei1_res[(5, 65537)][3][500] > 10 ** 25
print(f"  * Theory: E_stay = (1/2)ln(a/4): a=3 => {0.5*math.log(0.75):+.5f}, a=5 => {0.5*math.log(1.25):+.5f}; excursion drift also negative (-0.08..-0.12) for a=3!")


# =============================================================================
# [EI2] UNBOUNDED m = 9 [103..251], m = 10 [5..31], & 5x +- 1 (1 <= C.K <= 200)
# =============================================================================
print("\n[EI2] UNBOUNDED m = 9 [103..251], m = 10 [5..31], & DIRECT-RETURN 5x +- 1 (1 <= C.K <= 200)")
for mv, rng_a, lbl_rng, exp_mb in [
    (9, range(103, 252, 2), "m=9 [103..251] (75 moduli, 150 signs; closes [5..251])", (42, "237x+1 (K=71)")),
    (10, range(5, 32, 2), "m=10 [5..31] (14 moduli, 28 signs)", (253, "13x-1 (K=37)")),
]:
    prim_hits = []
    sub_hits = []
    f1 = 0
    bgt1 = 0
    mb = (0, "")
    for a in rng_a:
        am, apm, amm = a ** mv, (a + 1) ** mv, (a - 1) ** mv
        for sgn, lo, hi, k0, sf in [
            (+1, am, apm, am.bit_length(), True),
            (-1, amm, am, max(1, amm.bit_length() - 1), False),
        ]:
            K = k0
            if sf and (1 << K) <= lo:
                K += 1
            if not sf and (1 << K) < lo:
                K += 1
            sb = False
            while ((1 << K) <= hi) if sf else ((1 << K) < hi):
                p2 = 1 << K
                r = (Decimal(K) * ln2 / Decimal(mv)).exp()
                b = max(1, int(Decimal(1) / (r - Decimal(a) if sf else Decimal(a) - r)) - 2)
                while ((a * b + sgn) ** mv >= p2 * (b ** mv)) if sf else ((a * b + sgn) ** mv <= p2 * (b ** mv)):
                    b += 1
                if sf:
                    assert (a * b + 1) ** mv < p2 * (b ** mv) and (b == 1 or (a * (b - 1) + 1) ** mv >= p2 * ((b - 1) ** mv))
                else:
                    assert (a * b - 1) ** mv > p2 * (b ** mv) and (b == 1 or (a * (b - 1) - 1) ** mv <= p2 * ((b - 1) ** mv))
                if b > 1:
                    sb = True
                    sc = "+" if sgn > 0 else "-"
                    if b > mb[0]:
                        mb = (b, f"{a}x{sc}1 (K={K})")
                    for x0 in range(1, b, 2):
                        x = x0
                        seen = []
                        tv = 0
                        for _ in range(mv):
                            seen.append(x)
                            y = a * x + sgn
                            if y <= 0:
                                break
                            v = (y & -y).bit_length() - 1
                            tv += v
                            x = y >> v
                        if x == x0 and tv == K:
                            us = len(set(seen))
                            if us == 1:
                                f1 += 1
                            elif x0 == min(seen):
                                if us == mv:
                                    prim_hits.append((a, sc, tuple(seen)))
                                else:
                                    sub_hits.append((a, sc, us, tuple(seen[:us])))
                K += 1
            if sb:
                bgt1 += 1
    assert prim_hits == [] and mb == exp_mb
    if mv == 9:
        assert sub_hits == [] and f1 == 2
    else:
        assert sub_hits == [(5, "+", 2, (1, 3))] and f1 == 6
    print(f"  * {lbl_rng}: max_B_min={mb}, B>1={bgt1}, 0 primitive {mv}-cycles! (sub={sub_hits}, {f1} {{1}})")

# Direct-Return 5x +- 1 (1 <= C.K <= 200)
pa = 1
rp5, rm5 = [], []
for k in range(1, 201):
    pa *= 5
    k0 = pa.bit_length()
    k1 = k0 - 1
    p2_0, p2_1 = 1 << k0, 1 << k1
    r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
    b0 = max(1, int(Decimal(1) / (r0 - Decimal(5))) - 2)
    while (5 * b0 + 1) ** k >= p2_0 * (b0 ** k):
        b0 += 1
    assert (5 * b0 + 1) ** k < p2_0 * (b0 ** k) and (b0 == 1 or (5 * (b0 - 1) + 1) ** k >= p2_0 * ((b0 - 1) ** k))
    rp5.append((k, k0, b0))
    r1 = (Decimal(k1) * ln2 / Decimal(k)).exp()
    b1 = max(1, int(Decimal(1) / (Decimal(5) - r1)) - 2)
    while (5 * b1 - 1) ** k <= p2_1 * (b1 ** k):
        b1 += 1
    assert (5 * b1 - 1) ** k > p2_1 * (b1 ** k) and (b1 == 1 or (5 * (b1 - 1) - 1) ** k <= p2_1 * ((b1 - 1) ** k))
    rm5.append((k, k1, b1))

dr5_out = {}
for sgn, tbl, lbl in [(+1, rp5, "5x+1"), (-1, rm5, "5x-1")]:
    pk = max(tbl, key=lambda item: item[2])
    bmax = pk[2]
    cycs = []
    mb = 0
    for x0 in range(1, bmax, 2):
        need_ks = [k for k, _, b in tbl if x0 < b]
        mk = max(need_ks)
        cur = x0
        seen = []
        mv = x0
        for st in range(1, mk + 1):
            seen.append(cur)
            y = 5 * cur + sgn
            cur = y >> ((y & -y).bit_length() - 1)
            if cur > mv:
                mv = cur
            if cur == x0 and st in need_ks and len(set(seen)) == st and x0 == min(seen):
                cycs.append((st, tuple(seen)))
        mb = max(mb, mv.bit_length())
    dr5_out[lbl] = (pk, mb, cycs)
    print(f"  * Direct-Return {lbl} (1 <= C.K <= 200): peak (k,K,B_max)={pk}, max_bits={mb}, cycs={cycs}")

assert dr5_out["5x+1"][0] == (59, 137, 2728) and dr5_out["5x+1"][1] == 133
assert dr5_out["5x+1"][2] == [(2, (1, 3)), (3, (13, 33, 83)), (3, (17, 43, 27))]
assert dr5_out["5x-1"][0] == (146, 339, 28050) and dr5_out["5x-1"][1] == 123
assert dr5_out["5x-1"][2] == [(1, (1,))]


# =============================================================================
# [EI3] [15,003..17,501] CENSUS (1,250 MODULI, 2,500 SIGNS, m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[EI3] [15,003..17,501] CENSUS (1,250 MODULI, 2,500 SIGNS, m <= 5, x_0 <= 2,000)")
sw_15003 = []
bgt1_15003 = []
for a in range(15003, 17502, 2):
    for sgn in (+1, -1):
        bmax = 1
        pa = 1
        for k in range(1, 6):
            pa *= a
            k0 = pa.bit_length()
            if sgn > 0:
                assert (a + 1) ** k < (1 << (k0 + 1))
                if (a + 1) ** k >= (1 << k0):
                    r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
                    b = max(1, int(Decimal(1) / (r0 - Decimal(a))) - 2)
                    while (a * b + 1) ** k >= (1 << k0) * (b ** k):
                        b += 1
                    assert (a * b + 1) ** k < (1 << k0) * (b ** k)
                    bmax = max(bmax, b)
            else:
                k1 = k0 - 1
                assert (a - 1) ** k > (1 << (k1 - 1))
                if (a - 1) ** k <= (1 << k1):
                    r1 = (Decimal(k1) * ln2 / Decimal(k)).exp()
                    b = max(1, int(Decimal(1) / (Decimal(a) - r1)) - 2)
                    while (a * b - 1) ** k <= (1 << k1) * (b ** k):
                        b += 1
                    assert (a * b - 1) ** k > (1 << k1) * (b ** k)
                    bmax = max(bmax, b)
        if bmax > 1:
            bgt1_15003.append((f"{a}x{'+' if sgn > 0 else '-'}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_15003.append((a, sgn, x0, st))
                        break

assert sw_15003 == [(16383, 1, 1, 1), (16385, -1, 1, 1)]
print(f"  * [15,003..17,501] (1,250 moduli, 2,500 signs, B_min>1 count={len(bgt1_15003)}/2,500 {bgt1_15003}):")
print("    0 non-{1} cycles! ONLY {1} at 2^{14} +- 1 (16383x+1, 16385x-1), closing 8,750 odd moduli = 17,500 signs [3..17,501]!")


# =============================================================================
# [EI4] EXACT B_min MILESTONES (6,291..8,286) & OPT K=15 LEAF BUDGETS (6,955 / 7,620)
# =============================================================================
print("\n[EI4] 3x+1 B_min LADDER & OPT K=15 (mod 2^15) LEAF BUDGETS FOR C.K <= 6,955 & 7,620")
bmax_seen = 0
mk_seen = 0
targets = {6290, 6291, 6955, 6956, 7620, 7621, 8285, 8286}
bmin_info = {}
for m in range(1, 8287):
    k0 = int(Decimal(m) * log2_3) + 1
    r0 = (Decimal(k0) * ln2 / Decimal(m)).exp()
    b0 = max(1, int(Decimal(1) / (r0 - Decimal(3))) - 1)
    if b0 >= bmax_seen - 10 or m in targets:
        p2 = 1 << k0
        while (3 * b0 + 1) ** m >= p2 * (b0 ** m):
            b0 += 1
        assert (3 * b0 + 1) ** m < p2 * (b0 ** m) and (3 * (b0 - 1) + 1) ** m >= p2 * ((b0 - 1) ** m)
    if b0 > bmax_seen:
        bmax_seen = b0
        mk_seen = m
    if m in targets:
        bmin_info[m] = (b0, bmax_seen, mk_seen, k0)

for m in (6291, 6956, 7621, 8286):
    b0, rb, rk, k0 = bmin_info[m]
    print(f"  * k_crit = {m:4d} (K={k0:5d}): exact B_min(m) = {b0:,d} (running max = {rb:,d} at {rk})")

cur_surv = [1]
surv_by_K = {}
for K in range(1, 17):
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

assert [len(surv_by_K[K]) for K in (14, 15, 16)] == [875, 1609, 2904]
budgets = {}
for kb, B in [(6290, 2786502), (6955, 3331998), (7620, 3958809), (8285, 4686582)]:
    curve = []
    for K in (14, 15, 16):
        M = 1 << K
        mask_work = M // 2
        invM = M % 3
        exact_q1 = 0
        for r in surv_by_K[K]:
            if r > B:
                continue
            max_j = (B - r) // M
            if max_j >= 1:
                bad_j = (-r * invM) % 3
                cnt_bad = (max_j // 3) if bad_j == 0 else ((max_j - bad_j) // 3 + 1 if max_j >= bad_j else 0)
                exact_q1 += max_j - cnt_bad
        sm = 340
        for kk in range(10, K):
            lo_s, hi_s = (1 << kk) + 1, min(B, 1 << (kk + 1))
            if hi_s >= lo_s:
                off = 1 << kk
                for rr in surv_by_K[kk]:
                    v = rr + off
                    if lo_s <= v <= hi_s and (v % 3 != 0):
                        sm += 1
        leaves = exact_q1 + sm
        curve.append((K, mask_work + leaves, leaves))
    best = min(curve, key=lambda x: x[1])
    budgets[kb] = (best, curve)
    print(f"  * 3x+1 C.K<={kb:4d} (B={B:,d}): OPT K={best[0]} (W={best[1]:,d}, leaves={best[2]:,d}) | K14..16={[(c[0], c[1], c[2]) for c in curve]}")

assert budgets[6290][0] == (14, 107845, 99653)
assert budgets[6955][0] == (15, 126000, 109616)
assert budgets[7620][0] == (15, 146520, 130136)
assert budgets[8285][0] == (15, 170341, 153957)

elapsed = time.time() - t0
print(f"\nALL REPORT EI ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
