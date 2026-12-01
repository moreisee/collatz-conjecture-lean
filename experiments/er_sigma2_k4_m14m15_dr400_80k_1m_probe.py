#!/usr/bin/env python3
"""
Report ER:
  [ER1] Multi-Step Singular Norm sigma_2(P_p^k) = ||P_p^k - J/p||_2 (k = 1, 2, 3, 4) &
        Singular Spectrum Counts Across 37 Primes [5..151] U {193, 251, 257}.
  [ER2] Unbounded Elementary m = 14 [43..61] (closes [5..61]), m = 15 [5..25] (11 moduli, 22 signs),
        & Direct-Return 5x+-1 (k <= 400), 13..19x+-1 (k <= 120).
  [ER3] [70,003..80,001] Census (5,000 moduli, 10,000 signs, m <= 5, x_0 <= 2,000),
        closing 40,000 odd moduli = 80,000 signs [3..80,001].
  [ER4] 3x+1 C.K <= 47,467 vs 47,468 OPT K = 20..22 Profile & Exact B_min(k) Record Scan to 1,000,000.
"""

import math
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 120
ln2 = Decimal(2).ln()
log2_3 = Decimal(3).ln() / ln2

print("=" * 98)
print("REPORT ER: MULTI-STEP SVD CONTRACTION, m=14/15 & DR400, 80K CENSUS, & 1M SEMICONVERGENT LADDER")
print("=" * 98)


# =============================================================================
# [ER1] MULTI-STEP SINGULAR NORM sigma_2(P_p^k) (k = 1..4) ACROSS 37 PRIMES
# =============================================================================
print("\n[ER1] MULTI-STEP SINGULAR NORM sigma_2(P_p^k) = ||P_p^k - J/p||_2 (k = 1..4) ACROSS 37 PRIMES")


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


primes_er = [p for p in range(5, 152) if is_prime(p)] + [193, 251, 257]
assert len(primes_er) == 37

sig_k = {1: [], 2: [], 3: [], 4: []}
sv_counts = []
for p in primes_er:
    L = 1
    c = 2 % p
    while c != 1:
        c = (c * 2) % p
        L += 1
    inv2 = pow(2, -1, p)
    denom = (1 << L) - 1
    P = np.zeros((p, p), dtype=float)
    for x in range(p):
        y = (3 * x + 1) % p
        for v in range(1, L + 1):
            P[x, (y * pow(inv2, v, p)) % p] += (1 << (L - v)) / denom
    J = np.ones((p, p)) / p
    sv1 = np.linalg.svd(P - J, compute_uv=False)
    sv_counts.append((int(np.sum(sv1 > 0.999999)), int(np.sum(sv1 > 0.75)), p, L))
    Pk = np.eye(p)
    for k in (1, 2, 3, 4):
        Pk = Pk @ P
        s2 = float(np.linalg.svd(Pk - J, compute_uv=False)[0])
        sig_k[k].append((s2, p, L))

for k in (1, 2, 3, 4):
    rows = sorted(sig_k[k], reverse=True)
    med = rows[len(rows) // 2][0]
    if k == 1:
        assert abs(rows[0][0] - 1.0) < 1e-12 and abs(rows[-1][0] - 1.0) < 1e-12
    else:
        assert rows[0][0] < 0.85 if k == 2 else (rows[0][0] < 0.62 if k == 3 else rows[0][0] < 0.36)
    print(
        f"  * k={k}: max={rows[0][0]:.6f} (p={rows[0][1]:3d}), med={med:.6f}, min={rows[-1][0]:.6f} (p={rows[-1][1]:3d}) "
        f"| top3={[(round(s, 5), p) for s, p, _ in rows[:3]]}, bot2={[(round(s, 5), p) for s, p, _ in rows[-2:]]}"
    )

assert all(c1 == (p - 1) // L for c1, _, p, L in sv_counts)
max_gt075 = max(sv_counts, key=lambda r: (r[1], r[2]))
min_gt075 = min(sv_counts, key=lambda r: (r[1], r[2]))
print(f"  * Exact Multiplicity Theorem: mult(sigma_2(C_p) == 1.0) = [F_p^x : <2>] = (p-1)/ord_p(2) for ALL 37 primes (e.g. 1 at p=5, 16 at p=257, 18 at p=127),")
print(f"    all destroyed by +1 shift at k=2 (sigma_2(P_p^2) <= 0.8394); #sv>0.75 spans {min_gt075[1]} (p={min_gt075[2]}) .. {max_gt075[1]} (p={max_gt075[2]})")


# =============================================================================
# [ER2] UNBOUNDED m = 14 [43..61], m = 15 [5..25], & DR 5<=400, 13..19<=120
# =============================================================================
print("\n[ER2] UNBOUNDED m = 14 [43..61], m = 15 [5..25], & DIRECT-RETURN 5x+-1 (<=400), 13..19 (<=120)")
for mv, rng_a, lbl_r, exp_mb in [
    (14, range(43, 62, 2), "m=14 [43..61] (10 moduli, 20 signs; closes [5..61])", (15, "43x+1 (K=76)")),
    (15, range(5, 26, 2), "m=15 [5..25] (11 moduli, 22 signs)", (29, "7x-1 (K=42)")),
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
    assert prim == [] and mb == exp_mb
    if mv == 14:
        assert sub == []
    else:
        assert sub == [(5, "+", 3, (13, 33, 83)), (5, "+", 3, (17, 43, 27))]
    print(f"  * {lbl_r}: max_B_min={mb}, B>1={bgt1}, 0 primitive {mv}-cycles! (sub={sub}, {f1} {{1}})")

for grp_lbl, specs in [
    ("5x+-1 (1<=C.K<=400)", [(5, 400)]),
    ("[13..19] (4 moduli, 8 signs, 1<=C.K<=120)", [(a, 120) for a in (13, 15, 17, 19)]),
]:
    mb_all = 0
    mb_pk = (0, "")
    hits = []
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
            mb_all = max(mb_all, mb)
            if pk[2] > mb_pk[0]:
                mb_pk = (pk[2], f"{lbl} (k={pk[0]},K={pk[1]})")
            if cycs:
                hits.append((lbl, cycs))
    print(f"  * DR {grp_lbl}: max_B={mb_pk}, max_bits={mb_all}, cycs={hits}")


# =============================================================================
# [ER3] [70,003..80,001] CENSUS (5,000 MODULI, 10,000 SIGNS, m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[ER3] [70,003..80,001] CENSUS (5,000 MODULI, 10,000 SIGNS, m <= 5, x_0 <= 2,000)")
sw_70k = []
bgt1_70k = []
for a in range(70003, 80002, 2):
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
            bgt1_70k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_70k.append((a, sgn, x0, st))
                        break

assert sw_70k == [] and bgt1_70k == [("75281x+1", 11), ("77935x+1", 2)]
print(f"  * [70,003..80,001] (5,000 moduli, 10,000 signs, B_min>1={len(bgt1_70k)}/10,000 {bgt1_70k}):")
print("    0/10,000 cycles (ZERO even {1}), closing 40,000 odd moduli = 80,000 signs [3..80,001]!")


# =============================================================================
# [ER4] C.K <= 47,467 vs 47,468 OPT K=20..22 & RECORD B_min SCAN TO 1,000,000
# =============================================================================
print("\n[ER4] 3x+1 C.K <= 47,467 vs 47,468 OPT K=20..22 & RECORD B_min SCAN THROUGH C.K <= 1,000,000")
SH = 140
SCALE = 1 << SH
LOG2_3_FP = int(log2_3 * Decimal(SCALE))
approx_coeff = 1.0 / (3.0 * math.log(2.0))
bmax_s = 0
peaks_1m = []
b_1m_val = None
for m in range(1, 1000001):
    prod = m * LOG2_3_FP
    rem = prod & (SCALE - 1)
    delta_fp = SCALE - rem
    b_est = (m * approx_coeff) * (SCALE / delta_fp)
    if b_est >= bmax_s - 500 or m == 1000000:
        k0 = (prod >> SH) + 1
        r0 = (Decimal(k0) * ln2 / Decimal(m)).exp()
        b0 = max(1, int(Decimal(1) / (r0 - Decimal(3))) - 1)
        while Decimal(m) * ((Decimal(3 * b0 + 1) / Decimal(b0)).ln()) >= Decimal(k0) * ln2:
            b0 += 1
        while b0 > 1 and Decimal(m) * ((Decimal(3 * (b0 - 1) + 1) / Decimal(b0 - 1)).ln()) < Decimal(k0) * ln2:
            b0 -= 1
        if b0 > bmax_s:
            bmax_s = b0
            peaks_1m.append((m, k0, b0))
        if m == 1000000:
            b_1m_val = b0

post_peaks_1m = [pk for pk in peaks_1m if pk[0] >= 15601]
assert post_peaks_1m == [
    (15601, 24727, 285817587),
    (47468, 75235, 1447682233),
    (79335, 125743, 7216102493),
    (190537, 301994, 984572810981),
]
print(f"  * 1..1,000,000 Record Peaks (>= 15,601): {post_peaks_1m} (m=1,000,000: B_min={b_1m_val:,d})")
print("    190,537 (984,572,810,981) remains UNCHALLENGED all the way through C.K <= 1,000,000!")

cur_surv = [1]
surv_by_K = {}
for K in range(1, 23):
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

for label, B in [("C.K <= 47,467", 285817587), ("C.K <= 47,468", 1447682233)]:
    curve = []
    for K in (20, 21, 22):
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
    if label == "C.K <= 47,467":
        assert best == (20, 6294510, 5770222)
    else:
        assert best == (22, 26427488, 24330336)
    print(f"  * {label} (B={B:13,d}): OPT K={best[0]} (W={best[1]:10,d}, leaves={best[2]:10,d}) | K20..22={curve}")

elapsed = time.time() - t0
print(f"\nALL REPORT ER ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
