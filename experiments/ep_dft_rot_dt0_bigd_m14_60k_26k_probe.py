#!/usr/bin/env python3
"""
Report EP:
  [EP1] d-Fold Rotational DFT Block-Shift Theorem on C_hat = F^* (P_p - J/p) F
        (zeta_d * Spec(C_p) = Spec(C_p), Tr(C_p^{1..d-1}) = 0 for p in {7,17,31,41,43,73})
        + Huge-Gap D_t=0 Binary Collapse (d in {3^12, 2^20-1}, 1,000 x 1,500-bit, t <= 1,000).
  [EP2] Unbounded Elementary m = 13 [27..51] (closes [5..51]) & m = 14 [5..21] (9 moduli, 18 signs),
        plus Direct-Return 7x+-1 (k <= 300) & 13..19x+-1 (k <= 80).
  [EP3] [50,003..60,001] Census (5,000 moduli, 10,000 signs, m <= 5, x_0 <= 2,000),
        closing 30,000 odd moduli = 60,000 signs [3..60,001].
  [EP4] 3x+1 B_min(k) Ladder Beyond 20,000 ([20,001..26,000]) & Cumulative OPT K Crossover Curve.
"""

import math
import random
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 100
ln2 = Decimal(2).ln()
log2_3 = Decimal(3).ln() / ln2

print("=" * 98)
print("REPORT EP: d-FOLD DFT SHIFT THEOREM, BIG-GAP D_t=0, m=13/14 & DR, 60K CENSUS, & 26K LADDER")
print("=" * 98)


# =============================================================================
# [EP1] d-FOLD ROTATIONAL DFT BLOCK-SHIFT THEOREM & HUGE-GAP D_t=0 COLLAPSE
# =============================================================================
print("\n[EP1] d-FOLD ROTATIONAL DFT BLOCK-SHIFT THEOREM & HUGE-GAP D_t=0 BINARY COLLAPSE")


def dft_rotational_check(a, p):
    L = 1
    c = 2 % p
    while c != 1:
        c = (c * 2) % p
        L += 1
    sub2 = {pow(2, k, p) for k in range(L)}
    d = 1
    cur = a % p
    while cur not in sub2:
        cur = (cur * a) % p
        d += 1
    inv2 = pow(2, -1, p)
    denom = (1 << L) - 1
    P = np.zeros((p, p), dtype=float)
    for x in range(p):
        y = (a * x + 1) % p
        for v in range(1, L + 1):
            P[x, (y * pow(inv2, v, p)) % p] += (1 << (L - v)) / denom
    C = P - np.ones((p, p)) / p

    # Unitary DFT F_{x,k} = exp(2 pi i x k / p) / sqrt(p)
    x_grid = np.arange(p)[:, None]
    k_grid = np.arange(p)[None, :]
    F = np.exp(2j * np.pi * x_grid * k_grid / p) / math.sqrt(p)
    Chat = F.conj().T @ C @ F

    # Verify Chat maps [k] -> [a*k] mod <2> ONLY (zero outside coset shift j -> j+1 mod d!)
    sub_a = {(a * s) % p for s in sub2}
    off_block = max(float(np.max(np.abs(Chat[0, :]))), float(np.max(np.abs(Chat[:, 0]))))
    for k_out in range(1, p):
        for k_in in range(1, p):
            if (k_out * pow(k_in, -1, p)) % p not in sub_a:
                off_block = max(off_block, float(abs(Chat[k_out, k_in])))

    trs = []
    Ck = np.eye(p)
    for _ in range(d):
        Ck = Ck @ C
        trs.append(float(np.trace(Ck)))

    evs = [z for z in np.linalg.eigvals(C) if abs(z) > 1e-10]
    zeta = np.exp(2j * np.pi / d)
    rot_err = max(min(abs(zeta * z - w) for w in evs) for z in evs) if evs else 0.0
    assert off_block < 1e-13 and rot_err < 1e-13
    assert all(abs(t) < 1e-10 for t in trs[:-1])
    return L, d, off_block, [round(t, 6) for t in trs], rot_err


for p in (7, 17, 31, 41, 43, 73):
    L, d, ob, trs, re = dft_rotational_check(3, p)
    print(f"  * 3x+1 p={p:2d} (ord_p(2)={L:2d}, d={d}): off_block={ob:.2e}, rot_err(zeta_{d})={re:.2e}, TrC(1..{d})={trs}")

# Huge-gap D_t = 0 collapse for d in {3^12, 2^20 - 1} (MC 1,000 x 1,500-bit, t <= 1,000)
rng_ep = random.Random(123)
xs_ep = [rng_ep.randrange(1 << 1499, 1 << 1500) for _ in range(1000)]
for d_gap in (3 ** 12, (1 << 20) - 1):
    coal_1k = 0
    coal_dt0 = 0
    dt0_vis = 0
    dt0_lt100 = 0
    dt0_800 = 0
    dt0_800_lt100 = 0
    dtne0_800 = 0
    dtne0_800_gt700 = 0
    for x in xs_ep:
        ca, cb = x, x + d_gap
        oa = ob = 0
        for step in range(1, 1001):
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
            dt = oa - ob
            if ca == cb:
                coal_1k += 1
                if dt == 0:
                    coal_dt0 += 1
                break
            bl = abs(ca - cb).bit_length()
            if step >= 50 and dt == 0:
                dt0_vis += 1
                if bl < 100:
                    dt0_lt100 += 1
            if step == 800:
                if dt == 0:
                    dt0_800 += 1
                    if bl < 100:
                        dt0_800_lt100 += 1
                else:
                    dtne0_800 += 1
                    if bl > 700:
                        dtne0_800_gt700 += 1
    assert coal_dt0 == coal_1k and dt0_lt100 == dt0_vis
    assert dt0_800_lt100 == dt0_800 and dtne0_800_gt700 == dtne0_800
    assert coal_1k > 420
    print(
        f"  * Big-Gap d={d_gap:7d} (1k x 1500b, t<=1000): c_1000={coal_1k/1000:.4f} (100% D_t==0: {coal_dt0}/{coal_1k}), "
        f"post-50 D_t==0 <100b={dt0_lt100}/{dt0_vis} (100%), t=800 bimodal: D_0 <100b={dt0_800_lt100}/{dt0_800} vs D!=0 >700b={dtne0_800_gt700}/{dtne0_800}"
    )


# =============================================================================
# [EP2] UNBOUNDED m = 13 [27..51], m = 14 [5..21], & DR 7<=300, 13..19<=80
# =============================================================================
print("\n[EP2] UNBOUNDED m = 13 [27..51], m = 14 [5..21], & DR 7x+-1 (<=300), 13..19x+-1 (<=80)")
for mv, rng_a, lbl_r, exp_mb in [
    (13, range(27, 52, 2), "m=13 [27..51] (13 moduli, 26 signs; closes [5..51])", (44, "49x+1 (K=73)")),
    (14, range(5, 22, 2), "m=14 [5..21] (9 moduli, 18 signs)", (10, "7x-1 (K=39)")),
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
    if mv == 13:
        assert sub == []
    else:
        assert sub == [(5, "+", 2, (1, 3))]
    print(f"  * {lbl_r}: max_B_min={mb}, B>1={bgt1}, 0 primitive {mv}-cycles! (sub={sub}, {f1} {{1}})")

for grp_lbl, specs in [
    ("7x+-1 (1<=C.K<=300)", [(7, 300)]),
    ("[13..19] (4 moduli, 8 signs, 1<=C.K<=80)", [(a, 80) for a in (13, 15, 17, 19)]),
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
# [EP3] [50,003..60,001] CENSUS (5,000 MODULI, 10,000 SIGNS, m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[EP3] [50,003..60,001] CENSUS (5,000 MODULI, 10,000 SIGNS, m <= 5, x_0 <= 2,000)")
sw_50k = []
bgt1_50k = []
for a in range(50003, 60002, 2):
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
            bgt1_50k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_50k.append((a, sgn, x0, st))
                        break

assert sw_50k == [] and bgt1_50k == [("52015x+1", 2), ("55109x-1", 80), ("57053x-1", 2)]
print(f"  * [50,003..60,001] (5,000 moduli, 10,000 signs, B_min>1={len(bgt1_50k)}/10,000 {bgt1_50k}):")
print("    0/10,000 cycles (ZERO even {1}), closing 30,000 odd moduli = 60,000 signs [3..60,001]!")


# =============================================================================
# [EP4] 3x+1 B_min LADDER ([20,001..26,000]) & CUMULATIVE OPT K=14..20 CURVE
# =============================================================================
print("\n[EP4] 3x+1 B_min LADDER ([20,001..26,000]) & CUMULATIVE OPT K=14..20 CROSSOVER CURVE")
bmax_seen = 0
mk_seen = 0
peaks_all = []
chk_ms = {6290, 6955, 8950, 11000, 14271, 15000, 15601, 20000, 26000}
bmin_vals = {}
for m in range(1, 26001):
    k0 = int(Decimal(m) * log2_3) + 1
    r0 = (Decimal(k0) * ln2 / Decimal(m)).exp()
    b0 = max(1, int(Decimal(1) / (r0 - Decimal(3))) - 1)
    if b0 >= bmax_seen - 20 or m in chk_ms:
        p2 = 1 << k0
        while (3 * b0 + 1) ** m >= p2 * (b0 ** m):
            b0 += 1
        assert (3 * b0 + 1) ** m < p2 * (b0 ** m) and (3 * (b0 - 1) + 1) ** m >= p2 * ((b0 - 1) ** m)
    if b0 > bmax_seen:
        bmax_seen = b0
        mk_seen = m
        peaks_all.append((m, k0, b0))
    if m in chk_ms:
        bmin_vals[m] = (b0, bmax_seen, mk_seen, k0)

assert bmin_vals[26000][2] == 15601 and bmin_vals[26000][1] == 285817587
print(f"  * Post-20k peaks: NONE! 15,601 (K=24727, B_min=285,817,587) dominates ALL [15,601..26,000]!")
print(f"    (At k=20,000: B_min={bmin_vals[20000][0]:,d}; at k=26,000: B_min={bmin_vals[26000][0]:,d})")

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

ladder_opt = []
for kb in (6290, 6955, 8950, 11000, 14271, 15000, 15601, 26000):
    B = bmin_vals[kb][1]
    best = None
    for K in range(14, 22):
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
        cand = (mask_work + exact_q1 + sm, K, exact_q1 + sm)
        if best is None or cand[0] < best[0]:
            best = cand
    ladder_opt.append((kb, B, best[1], best[0], best[2]))

assert [row[2] for row in ladder_opt] == [14, 15, 16, 17, 18, 19, 20, 20]
for kb, B, optK, W, lvs in ladder_opt:
    print(f"  * C.K<={kb:5d} (B={B:11,d}) => OPT K={optK} (W={W:9,d}, leaves={lvs:9,d})")

elapsed = time.time() - t0
print(f"\nALL REPORT EP ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
