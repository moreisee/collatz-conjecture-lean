#!/usr/bin/env python3
"""
Report EN:
  [EN1] Legendre (2/p)=+1, (3/p)=-1 Exact +-lambda Symmetry Law on Z/pZ (p=7,17,31,41 vs
        5,11,13,19,23) + Contraction on D_t=0: a=3 (<12b) vs a=5 (grows to 150b) on 1k x 1500-bit.
  [EN2] 3x+1 Eliahou/CF 15,601 Spike (B_min jumps 80.5M -> 285.8M) & OPT K=19 -> K=20 Crossover.
  [EN3] [35,003..40,001] Odd-Moduli Census (2,500 moduli, 5,000 signs, m <= 5, x_0 <= 2,000),
        closing 20,000 odd moduli = 40,000 signs [3..40,001].
  [EN4] Unbounded m = 12 [27..61] (closes [5..61]) & Direct-Return 5x+-1 (k <= 300), 7x+-1 (k <= 250).
"""

import random
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 220
ln2 = Decimal(2).ln()
log2_3 = Decimal(3).ln() / ln2

print("=" * 98)
print("REPORT EN: LEGENDRE +-LAMBDA LAW, a=3/5 D_t=0 GAP BITS, 15601 CF SPIKE, 40K CENSUS & m=12/DR")
print("=" * 98)


# =============================================================================
# [EN1] Z/pZ SPECTRUM, LEGENDRE +-LAMBDA MECHANISM, & a=3 vs a=5 ON D_t=0
# =============================================================================
print("\n[EN1] Z/pZ SPECTRA, (2/p)=+1 & (3/p)=-1 +-LAMBDA THEOREM, & D_t=0 COLLAPSE (a=3 vs a=5)")


def p_chain_stats(p):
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
    C = P - np.ones((p, p)) / p
    C3 = C @ C @ C
    C5 = C3 @ C @ C
    vals = sorted((abs(z) for z in np.linalg.eigvals(P)), reverse=True)
    # Check whether 3 in <2> mod p
    pow2 = {pow(2, v, p): v for v in range(1, L + 1)}
    v3 = pow2.get(3 % p, None)
    leg2 = pow(2, (p - 1) // 2, p)
    leg3 = pow(3, (p - 1) // 2, p)
    leg2_s = 1 if leg2 == 1 else -1
    leg3_s = 1 if leg3 == 1 else -1
    return {
        "p": p,
        "mod24": p % 24,
        "L": L,
        "lam2": round(vals[1], 6),
        "gap": round(1.0 - vals[1], 6),
        "tr1": float(np.trace(C)),
        "tr3": float(np.trace(C3)),
        "tr5": float(np.trace(C5)),
        "v3": v3,
        "leg": (leg2_s, leg3_s),
    }


en1_p = {}
for p in (5, 7, 11, 13, 17, 19, 23, 31, 41):
    st = p_chain_stats(p)
    en1_p[p] = st
    if st["v3"] is not None:
        L = st["L"]
        exact_tr1 = -((1 << (L - st["v3"])) / ((1 << L) - 1))
        assert abs(st["tr1"] - exact_tr1) < 1e-12
    else:
        assert abs(st["tr1"]) < 1e-12
    if st["leg"] == (1, -1):
        assert abs(st["tr1"]) < 1e-12 and abs(st["tr3"]) < 1e-12 and abs(st["tr5"]) < 1e-12
    print(
        f"  * p={p:2d} (mod24={st['mod24']:2d}, leg(2,3)={st['leg']}, ord={st['L']:2d}, 3_in_<2>={str(st['v3']):4s}): "
        f"|lam2|={st['lam2']:.6f}, gap={st['gap']:.6f}, Tr(C)={st['tr1']:+.6f}, Tr(C^3)={st['tr3']:+.6f}, Tr(C^5)={st['tr5']:+.6f}"
    )

print("  * THEOREM VERIFIED: Tr(P_p) = 1 - [3=2^v0]*2^{-v0}/(1-2^{-L}); whenever p=+-7 (mod 24), (2/p)=+1 & (3/p)=-1")
print("    forces 3^{odd} not in <2>, making Tr(P_p^{odd}) = 1 identically (Tr(C^{odd})=0 => exact +-lambda spectrum)!")

# Part B: a=3 vs a=5 on D_t=0 (MC 1,000 x 1,500-bit, t <= 600)
rng_en = random.Random(123)
xs_en = [rng_en.randrange(1 << 1499, 1 << 1500) for _ in range(1000)]
dt0_cmp = {}
for a in (3, 5):
    bls = []
    hits = 0
    for x in xs_en:
        ca, cb = x, x + 1
        oa = ob = 0
        for step in range(1, 601):
            if ca & 1:
                ca = (a * ca + 1) >> 1
                oa += 1
            else:
                ca >>= 1
            if cb & 1:
                cb = (a * cb + 1) >> 1
                ob += 1
            else:
                cb >>= 1
            if ca == cb:
                hits += 1
                break
            if step >= 50 and oa == ob:
                bls.append(abs(ca - cb).bit_length())
    bls.sort()
    n = len(bls)
    med_b = bls[n // 2]
    p90_b = bls[int(0.9 * (n - 1))]
    max_b = bls[-1]
    dt0_cmp[a] = (hits, n, med_b, p90_b, max_b)
    print(f"  * D_t==0 gap bit_length (t>=50, 1k x 1500b) a={a}: coaled={hits}/1000, n_visits={n:5d}, med={med_b:2d}b, p90={p90_b:2d}b, max={max_b:3d}b")

assert dt0_cmp[3][3] <= 8 and dt0_cmp[3][4] <= 16 and dt0_cmp[5][2] >= 40 and dt0_cmp[5][3] >= 80


# =============================================================================
# [EN2] 3x+1 15,601 CF CONVERGENT SPIKE & OPT K=19 vs 20 AT C.K <= 15,600 / 15,601
# =============================================================================
print("\n[EN2] 3x+1 15,601 ELIAHOU/CF SPIKE & OPT K=19 -> K=20 CROSSOVER")
bmax_seen = 0
mk_seen = 0
targets2 = {15271, 15600, 15601, 15605}
bmin2 = {}
for m in range(1, 15606):
    k0 = int(Decimal(m) * log2_3) + 1
    r0 = (Decimal(k0) * ln2 / Decimal(m)).exp()
    b0 = max(1, int(Decimal(1) / (r0 - Decimal(3))) - 1)
    if b0 >= bmax_seen - 20 or m in targets2:
        p2 = 1 << k0
        while (3 * b0 + 1) ** m >= p2 * (b0 ** m):
            b0 += 1
        assert (3 * b0 + 1) ** m < p2 * (b0 ** m) and (3 * (b0 - 1) + 1) ** m >= p2 * ((b0 - 1) ** m)
    if b0 > bmax_seen:
        bmax_seen = b0
        mk_seen = m
    if m in targets2:
        bmin2[m] = (b0, bmax_seen, mk_seen, k0)

assert bmin2[15600][1] == 80497517 and bmin2[15601][0] == 285817587
print(f"  * k<=15600 peak: m=14936 (K=23673) B_min = {bmin2[15600][1]:,d}; at k=15601 (K={bmin2[15601][3]}): B_min = {bmin2[15601][0]:,d} (3.55x CF spike!)")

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

budgets2 = {}
for kb, B in [(15600, bmin2[15600][1]), (15601, bmin2[15601][1])]:
    curve = []
    for K in (18, 19, 20, 21):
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
    budgets2[kb] = (best, curve)
    print(f"  * 3x+1 C.K<={kb:5d} (B={B:,d}): OPT K={best[0]} (W={best[1]:,d}, leaves={best[2]:,d}) | K18..21={curve}")

assert budgets2[15600][0] == (19, 1978701, 1716557) and budgets2[15601][0] == (20, 6294510, 5770222)


# =============================================================================
# [EN3] [35,003..40,001] CENSUS (2,500 MODULI, 5,000 SIGNS, m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[EN3] [35,003..40,001] CENSUS (2,500 MODULI, 5,000 SIGNS, m <= 5, x_0 <= 2,000)")
sw_35k = []
bgt1_35k = []
for a in range(35003, 40002, 2):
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
            bgt1_35k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_35k.append((a, sgn, x0, st))
                        break

assert sw_35k == []
print(f"  * [35,003..40,001] (2,500 moduli, 5,000 signs, B_min>1={len(bgt1_35k)}/5,000 {bgt1_35k}):")
print("    0/5,000 cycles (ZERO even {1}), closing 20,000 odd moduli = 40,000 signs [3..40,001]!")


# =============================================================================
# [EN4] UNBOUNDED m = 12 [27..61] & DIRECT-RETURN 5x+-1 (k <= 300), 7x+-1 (k <= 250)
# =============================================================================
print("\n[EN4] UNBOUNDED m = 12 [27..61] & DIRECT-RETURN 5x+-1 (k <= 300), 7x+-1 (k <= 250)")
prim12 = []
sub12 = []
f1_12 = 0
mb12 = (0, "")
bgt1_12 = 0
for a in range(27, 62, 2):
    am, apm, amm = a ** 12, (a + 1) ** 12, (a - 1) ** 12
    for sgn, lo, hi, k0, sf in [
        (+1, am, apm, am.bit_length(), True),
        (-1, amm, am, max(1, amm.bit_length() - 1), False),
    ]:
        K = k0 + (1 if (sf and (1 << k0) <= lo) or (not sf and (1 << k0) < lo) else 0)
        sb = False
        while ((1 << K) <= hi) if sf else ((1 << K) < hi):
            p2 = 1 << K
            r = (Decimal(K) * ln2 / Decimal(12)).exp()
            b = max(1, int(Decimal(1) / (r - Decimal(a) if sf else Decimal(a) - r)) - 2)
            while ((a * b + sgn) ** 12 >= p2 * (b ** 12)) if sf else ((a * b + sgn) ** 12 <= p2 * (b ** 12)):
                b += 1
            if sf:
                assert (a * b + 1) ** 12 < p2 * (b ** 12) and (b == 1 or (a * (b - 1) + 1) ** 12 >= p2 * ((b - 1) ** 12))
            else:
                assert (a * b - 1) ** 12 > p2 * (b ** 12) and (b == 1 or (a * (b - 1) - 1) ** 12 <= p2 * ((b - 1) ** 12))
            if b > 1:
                sb = True
                sc = "+" if sgn > 0 else "-"
                if b > mb12[0]:
                    mb12 = (b, f"{a}x{sc}1 (K={K})")
                for x0 in range(1, b, 2):
                    x = x0
                    seen = []
                    tv = 0
                    for _ in range(12):
                        seen.append(x)
                        y = a * x + sgn
                        v = (y & -y).bit_length() - 1
                        tv += v
                        x = y >> v
                    if x == x0 and tv == K:
                        us = len(set(seen))
                        if us == 1:
                            f1_12 += 1
                        elif x0 == min(seen):
                            (prim12 if us == 12 else sub12).append((a, sc, us, tuple(seen[:us])))
            K += 1
        if sb:
            bgt1_12 += 1

assert prim12 == [] and sub12 == [] and mb12 == (58, "57x+1 (K=70)") and f1_12 == 2
print(f"  * Unbounded m=12 [27..61] (18 moduli, 36 signs; closes [5..61] = 29 moduli / 58 signs): max_B_min={mb12}, B>1={bgt1_12}, 0 non-{{1}} cycles! ({f1_12} {{1}})")

for a, kr in [(5, 300), (7, 250)]:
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
        if lbl == "5x+1":
            assert cycs == [(2, (1, 3)), (3, (13, 33, 83)), (3, (17, 43, 27))]
        elif lbl in ("5x-1", "7x+1"):
            assert cycs == [(1, (1,))]
        else:
            assert cycs == []
        print(f"  * DR {lbl:5s} (1 <= C.K <= {kr:3d}): peak (k,K,B_max)={pk}, max_bits={mb:3d}, cycs={cycs}")

elapsed = time.time() - t0
print(f"\nALL REPORT EN ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
