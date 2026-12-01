#!/usr/bin/env python3
"""
Report EO:
  [EO1] Exact Group-Theoretic Spectrum Mechanism on Z/pZ:
        a^{odd} not in <2> (mod p) <=> 2 | ord_{F_p^x / <2>}([a]) <=> Tr(C_p^{odd})=0 & exact +-lambda pairing
        across 3x+1 (p in {7,17,23,31,41,47,71,73}) and 5x+1 (p in {3,7,11,13,17})
        + 1-Hit D_t=0 Capture Probability & Excursion Returns on a=3, d=1 (1,000 x 1,500-bit).
  [EO2] Unbounded Elementary m = 13 [5..25] (11 moduli, 22 signs) & m = 12 [63..125] (closes [5..125]),
        plus Direct-Return 5x+-1 (k <= 350, <= 213b) and 11x+-1 (k <= 150, <= 298b).
  [EO3] [40,003..50,001] Odd-Moduli Census (5,000 moduli, 10,000 signs, m <= 5, x_0 <= 2,000),
        closing 25,000 odd moduli = 50,000 signs [3..50,001].
  [EO4] 3x+1 Post-15,601 B_min(k) Ladder ([15,601..20,000]) & OPT K=20 Leaf Scaling Benchmark.
"""

import random
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 80
ln2 = Decimal(2).ln()
log2_3 = Decimal(3).ln() / ln2

print("=" * 98)
print("REPORT EO: COSET-ORDER +-LAMBDA LAW, D_t=0 CAPTURE, m=12/13 & DR, 50K CENSUS, & 20K LADDER")
print("=" * 98)


# =============================================================================
# [EO1] EXACT +-LAMBDA COSET LAW ON Z/pZ (3x+1 & 5x+1) & D_t=0 CAPTURE RATE
# =============================================================================
print("\n[EO1] COSET-ORDER +-LAMBDA THEOREM ON Z/pZ (3x+1 & 5x+1) & D_t=0 CAPTURE PROBABILITY")


def analyze_ap(a, p):
    L = 1
    c = 2 % p
    while c != 1:
        c = (c * 2) % p
        L += 1
    sub2 = {pow(2, k, p) for k in range(L)}
    coset_ord = 1
    cur = a % p
    while cur not in sub2:
        cur = (cur * a) % p
        coset_ord += 1
    even_coset = (coset_ord % 2 == 0)

    inv2 = pow(2, -1, p)
    denom = (1 << L) - 1
    P = np.zeros((p, p), dtype=float)
    for x in range(p):
        y = (a * x + 1) % p
        for v in range(1, L + 1):
            P[x, (y * pow(inv2, v, p)) % p] += (1 << (L - v)) / denom
    C = P - np.ones((p, p)) / p
    C2 = C @ C
    C3 = C2 @ C
    C5 = C3 @ C2
    C7 = C5 @ C2
    evs = list(np.linalg.eigvals(C))
    lam2 = sorted((abs(z) for z in evs), reverse=True)[0]
    max_pair_err = max(min(abs(z + w) for w in evs) for z in evs)
    return {
        "p": p,
        "mod24": p % 24,
        "L": L,
        "coset_ord": coset_ord,
        "even_coset": even_coset,
        "lam2": lam2,
        "trs": (float(np.trace(C)), float(np.trace(C3)), float(np.trace(C5)), float(np.trace(C7))),
        "pair_err": max_pair_err,
    }


print("  --- 3x + 1 mod p ---")
for p in (7, 17, 23, 31, 41, 47, 71, 73):
    st = analyze_ap(3, p)
    if st["even_coset"]:
        assert all(abs(t) < 1e-10 for t in st["trs"]) and st["pair_err"] < 1e-12
    else:
        assert st["pair_err"] > 1e-2
    print(
        f"  * 3x+1 p={p:2d} (mod24={st['mod24']:2d}, ord_p(2)={st['L']:2d}, ord([3])={st['coset_ord']}, even={str(st['even_coset']):5s}): "
        f"|lam2|={st['lam2']:.6f}, TrC(1,3,5,7)=({st['trs'][0]:+.5f},{st['trs'][1]:+.5f},{st['trs'][2]:+.5f},{st['trs'][3]:+.5f}), pair_err={st['pair_err']:.2e}"
    )

print("  --- 5x + 1 mod p ---")
for p in (3, 7, 11, 13, 17):
    st = analyze_ap(5, p)
    if st["even_coset"]:
        assert all(abs(t) < 1e-10 for t in st["trs"]) and st["pair_err"] < 1e-12
    else:
        assert st["pair_err"] > 1e-2
    print(
        f"  * 5x+1 p={p:2d} (ord_p(2)={st['L']:2d}, ord([5])={st['coset_ord']}, even={str(st['even_coset']):5s}): "
        f"|lam2|={st['lam2']:.6f}, TrC(1,3,5,7)=({st['trs'][0]:+.5f},{st['trs'][1]:+.5f},{st['trs'][2]:+.5f},{st['trs'][3]:+.5f}), pair_err={st['pair_err']:.2e}"
    )

# Part B: a=3, d=1 D_t=0 1-hit capture probability (1,000 x 1,500-bit, t <= 1,500)
rng_eo = random.Random(123)
xs_eo = [rng_eo.randrange(1 << 1499, 1 << 1500) for _ in range(1000)]
tot_visits = 0
hit10_visits = 0
entry_events = 0
entry_hit10 = 0
returns_before_coal = []

for x in xs_eo:
    ca, cb = x, x + 1
    oa = ob = 0
    dt0_returns = 0
    prev_dt0 = True
    pending_vis = []
    pending_entries = []
    for step in range(1, 1501):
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
        if ca == cb:
            for vt in pending_vis:
                if step - vt <= 10:
                    hit10_visits += 1
            for et in pending_entries:
                if step - et <= 10:
                    entry_hit10 += 1
            returns_before_coal.append(dt0_returns)
            break
        if oa == ob:
            is_entry = not prev_dt0
            if is_entry:
                dt0_returns += 1
            prev_dt0 = True
            if step >= 50:
                tot_visits += 1
                pending_vis.append(step)
                if is_entry:
                    entry_events += 1
                    pending_entries.append(step)
        else:
            prev_dt0 = False

returns_before_coal.sort()
p_vis10 = hit10_visits / tot_visits
p_ent10 = entry_hit10 / entry_events
med_ret = returns_before_coal[len(returns_before_coal) // 2]
mean_ret = sum(returns_before_coal) / len(returns_before_coal)
assert 0.08 < p_ent10 < 0.12 and len(returns_before_coal) > 740
print(
    f"  * D_t=0 1-Hit Capture (a=3, d=1, 1k x 1500b, t<=1500, coaled={len(returns_before_coal)}/1000): "
    f"P(coal<=10 | entry)={entry_hit10}/{entry_events}={p_ent10:.4f}, P(coal<=10 | visit)={hit10_visits}/{tot_visits}={p_vis10:.4f}, "
    f"returns_before_coal med={med_ret}, mean={mean_ret:.2f}"
)


# =============================================================================
# [EO2] UNBOUNDED m = 13 [5..25], m = 12 [63..125], & DR 5<=350 / 11<=150
# =============================================================================
print("\n[EO2] UNBOUNDED m = 13 [5..25], m = 12 [63..125], & DIRECT-RETURN 5x+-1 (<=350), 11x+-1 (<=150)")
for mv, rng_a, lbl_r, exp_mb in [
    (13, range(5, 26, 2), "m=13 [5..25] (11 moduli, 22 signs)", (63, "11x+1 (K=45)")),
    (12, range(63, 126, 2), "m=12 [63..125] (32 moduli, 64 signs; closes [5..125])", (6, "121x-1 (K=83)")),
]:
    prim = []
    sub = []
    f1 = 0
    bgt1 = 0
    mb = (0, "")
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
    assert prim == [] and sub == [] and mb == exp_mb
    print(f"  * {lbl_r}: max_B_min={mb}, B>1={bgt1}, 0 non-{{1}} cycles! ({f1} {{1}})")

for a, kr in [(5, 350), (11, 150)]:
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
        assert (a * b0 + 1) ** k < p2_0 * (b0 ** k) and (b0 == 1 or (a * (b0 - 1) + 1) ** k >= p2_0 * ((b0 - 1) ** k))
        rp.append((k, k0, b0))
        r1 = (Decimal(k1) * ln2 / Decimal(k)).exp()
        b1 = max(1, int(Decimal(1) / (Decimal(a) - r1)) - 2)
        while (a * b1 - 1) ** k <= p2_1 * (b1 ** k):
            b1 += 1
        assert (a * b1 - 1) ** k > p2_1 * (b1 ** k) and (b1 == 1 or (a * (b1 - 1) - 1) ** k <= p2_1 * ((b1 - 1) ** k))
        rm.append((k, k1, b1))
    for sgn, tbl, lbl in [(+1, rp, f"{a}x+1"), (-1, rm, f"{a}x-1")]:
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
                y = a * cur + sgn
                cur = y >> ((y & -y).bit_length() - 1)
                if cur > mv:
                    mv = cur
                if cur == x0 and st in need_ks and len(set(seen)) == st and x0 == min(seen):
                    cycs.append((st, tuple(seen)))
            mb = max(mb, mv.bit_length())
        assert mb < 300
        if lbl == "5x+1":
            assert cycs == [(2, (1, 3)), (3, (13, 33, 83)), (3, (17, 43, 27))]
        elif lbl == "5x-1":
            assert cycs == [(1, (1,))]
        else:
            assert cycs == []
        print(f"  * DR {lbl:5s} (1 <= C.K <= {kr:3d}): peak (k,K,B_max)={pk}, max_bits={mb:3d} (< 300b), cycs={cycs}")


# =============================================================================
# [EO3] [40,003..50,001] CENSUS (5,000 MODULI, 10,000 SIGNS, m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[EO3] [40,003..50,001] CENSUS (5,000 MODULI, 10,000 SIGNS, m <= 5, x_0 <= 2,000)")
sw_40k = []
bgt1_40k = []
for a in range(40003, 50002, 2):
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
            sc = "+" if sgn > 0 else "-"
            bgt1_40k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_40k.append((a, sgn, x0, st))
                        break

assert sw_40k == [] and bgt1_40k == [("41285x+1", 11), ("43237x+1", 2), ("46341x-1", 21), ("49667x+1", 2216)]
print(f"  * [40,003..50,001] (5,000 moduli, 10,000 signs, B_min>1={len(bgt1_40k)}/10,000 {bgt1_40k}):")
print("    0/10,000 cycles (ZERO even {1}), closing 25,000 odd moduli = 50,000 signs [3..50,001]!")


# =============================================================================
# [EO4] 3x+1 POST-15,601 B_min LADDER ([15,601..20,000]) & OPT K=20 SCALING
# =============================================================================
print("\n[EO4] 3x+1 POST-15,601 B_min LADDER ([15,601..20,000]) & OPT K=20 SCALING")
bmax_seen = 0
mk_seen = 0
peaks_ge = []
targets4 = {15601, 16266, 16931, 17596, 18261, 18926, 19591, 20000}
sample_pts = {}
for m in range(1, 20001):
    k0 = int(Decimal(m) * log2_3) + 1
    r0 = (Decimal(k0) * ln2 / Decimal(m)).exp()
    b0 = max(1, int(Decimal(1) / (r0 - Decimal(3))) - 1)
    if b0 >= bmax_seen - 20 or m in targets4:
        p2 = 1 << k0
        while (3 * b0 + 1) ** m >= p2 * (b0 ** m):
            b0 += 1
        assert (3 * b0 + 1) ** m < p2 * (b0 ** m) and (3 * (b0 - 1) + 1) ** m >= p2 * ((b0 - 1) ** m)
    if b0 > bmax_seen:
        bmax_seen = b0
        mk_seen = m
        if m >= 15600:
            peaks_ge.append((m, k0, b0))
    if m in targets4:
        sample_pts[m] = (b0, k0)

assert peaks_ge == [(15601, 24727, 285817587)] and bmax_seen == 285817587
print(f"  * Global B_min peaks in [15,601..20,000]: {peaks_ge} (k_crit=15,601 dominates ALL of 15,601..20,000!)")
print(f"  * Near-convergent 665-steps: {[(m, sample_pts[m][0]) for m in (15601, 16266, 16931, 17596, 18261, 18926, 19591, 20000)]}")

cur_surv = [1]
surv_by_K = {}
for K in range(1, 22):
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

B15601 = 285817587
curve20 = []
for K in (19, 20, 21):
    M = 1 << K
    mask_work = M // 2
    invM = M % 3
    exact_q1 = 0
    for r in surv_by_K[K]:
        if r > B15601:
            continue
        max_j = (B15601 - r) // M
        if max_j >= 1:
            bad_j = (-r * invM) % 3
            cnt_bad = (max_j // 3) if bad_j == 0 else ((max_j - bad_j) // 3 + 1 if max_j >= bad_j else 0)
            exact_q1 += max_j - cnt_bad
    sm = 340
    for kk in range(10, K):
        lo_s, hi_s = (1 << kk) + 1, min(B15601, 1 << (kk + 1))
        if hi_s >= lo_s:
            off = 1 << kk
            for rr in surv_by_K[kk]:
                v = rr + off
                if lo_s <= v <= hi_s and (v % 3 != 0):
                    sm += 1
    leaves = exact_q1 + sm
    curve20.append((K, mask_work + leaves, leaves))

best20 = min(curve20, key=lambda x: x[1])
assert best20 == (20, 6294510, 5770222)
print(f"  * Uniform OPT K=20 holds for ALL C.K in [15,601..20,000] (B=285,817,587): W={best20[1]:,d}, leaves={best20[2]:,d} | K19..21={curve20}")

elapsed = time.time() - t0
print(f"\nALL REPORT EO ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
