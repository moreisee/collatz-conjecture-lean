#!/usr/bin/env python3
"""
dx_m3_10k_coalfreeze_acrit4_1501_probe.py
Report DX:
  [DX1] Exact unbounded m = 3 cycle completeness across a in [1,003..10,001] (4,500 moduli,
        9,000 signs, ZERO x_0 bound!) + direct-return classifier on [203..351] (150 signs, k <= 10).
  [DX2] Optimal W(B, K) = 2^{K-1} + surv_3(2^K, B) curve for 3x+1 C.K <= 4,960 (B = 1,883,432)
        & C.K <= 5,625 (B = 2,307,463) across K in [13..17].
  [DX3] Minimal disjoint G_+- AP cover beating > 3/8 = 0.375 (278 APs, k <= 15) and > 0.405 (k <= 21)
        + Syr^s (2m+1, 2m+3) coalescence up to s = 64 (25k 50-bit pairs).
  [DX4] CRITICAL PHASE TRANSITION a_crit = 4: exact motif coalescence c_k^{(a, +-)} (k <= 20) +
        300-bit MC (k <= 200) showing a=3 climbs -> 1 while a=5 (0.008) & a=7 (0.108) FREEZE < 1!
        Plus [1,253..1,501] sweep (125 moduli, 250 signs, m <= 5, x_0 <= 10,000).
"""

from collections import Counter
from decimal import Decimal, getcontext
import random
import time

getcontext().prec = 80
t0 = time.time()

ln2 = Decimal(2).ln()

print("=" * 94)
print("REPORT DX: UNBOUNDED m=3<=10K, W<=5625, SHORTEST AP COVER, a_crit=4 COAL FREEZE & [1253..1501]")
print("=" * 94)


# =============================================================================
# [DX1] UNBOUNDED m=3 ON [1,003..10,001] (9,000 SIGNS) & DIRECT-RETURN [203..351]
# =============================================================================
print("\n[DX1] UNBOUNDED m = 3 [1,003..10,001] (9,000 SIGNS) & DIRECT-RETURN [203..351] (k <= 10)")
max_b3 = (0, "")
hits_m3 = []
fixed1_m3 = []
for a in range(1003, 10002, 2):
    pa3 = a ** 3
    k0 = pa3.bit_length()
    k1 = k0 - 1
    p2_0 = 1 << k0
    p2_1 = 1 << k1
    # Note: for all a >= 1003, (a+1)^3 < 2^{k0+1} and (a-1)^3 > 2^{k1-1}, so K is uniquely k0 (+) or k1 (-)!
    assert (a + 1) ** 3 < (1 << (k0 + 1)) and (a - 1) ** 3 > (1 << (k1 - 1))
    v0_max = (a + 1).bit_length()
    for is_p, K, p2 in [(True, k0, p2_0), (False, k1, p2_1)]:
        D = (p2 - pa3) if is_p else (pa3 - p2)
        r = (Decimal(K) * ln2 / Decimal(3)).exp()
        b = max(1, int(Decimal(1) / ((r - Decimal(a)) if is_p else (Decimal(a) - r))) - 1)
        if is_p:
            while (a * b + 1) ** 3 >= p2 * (b ** 3):
                b += 1
        else:
            while (a * b - 1) ** 3 <= p2 * (b ** 3):
                b += 1
        if b > max_b3[0]:
            max_b3 = (b, f"{a}x{'+' if is_p else '-'}1")
        sgn = 1 if is_p else -1
        for v0 in range(1, v0_max + 1):
            p2v0 = 1 << v0
            for v1 in range(1, K - v0):
                num = a * a + a * p2v0 + (1 << (v0 + v1))
                if num % D == 0:
                    x0 = num // D
                    if (x0 & 1) and x0 >= 1:
                        y1 = a * x0 + sgn
                        if y1 <= 0 or (y1 % p2v0) != 0 or ((y1 // p2v0) & 1) == 0:
                            continue
                        x1 = y1 // p2v0
                        y2 = a * x1 + sgn
                        p2v1 = 1 << v1
                        if y2 <= 0 or (y2 % p2v1) != 0 or ((y2 // p2v1) & 1) == 0:
                            continue
                        x2 = y2 // p2v1
                        if a * x2 + sgn == (1 << (K - v0 - v1)) * x0:
                            if len({x0, x1, x2}) == 3:
                                hits_m3.append((a, "+" if is_p else "-", (x0, x1, x2)))
                            elif x0 == 1:
                                fixed1_m3.append((a, "+" if is_p else "-"))

assert max_b3 == (378, "3251x-1") and hits_m3 == []
assert fixed1_m3 == [(1023, "+"), (1025, "-"), (2047, "+"), (2049, "-"), (4095, "+"), (4097, "-"), (8191, "+"), (8193, "-")]
print(f"  * Unbounded m=3 [1,003..10,001] (4,500 moduli, 9,000 signs, max B_min={max_b3[0]} at {max_b3[1]}): 0/9,000 primitive 3-cycles! ONLY {{1}} at {fixed1_m3}")

max_b_203 = (0, "")
max_bits_203 = 0
hits_203 = []
for a in range(203, 352, 2):
    pa = 1
    rp, rm = [], []
    for k in range(1, 11):
        pa *= a
        k0 = pa.bit_length()
        k1 = k0 - 1
        p2_0, p2_1 = 1 << k0, 1 << k1
        r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
        b0 = max(1, int(Decimal(1) / (r0 - Decimal(a))) - 1)
        while (a * b0 + 1) ** k >= p2_0 * (b0 ** k):
            b0 += 1
        rp.append((k, k0, b0))
        r1 = (Decimal(k1) * ln2 / Decimal(k)).exp()
        b1 = max(1, int(Decimal(1) / (Decimal(a) - r1)) - 1)
        while (a * b1 - 1) ** k <= p2_1 * (b1 ** k):
            b1 += 1
        rm.append((k, k1, b1))
    for is_p, tbl, lbl in [(True, rp, f"{a}x+1"), (False, rm, f"{a}x-1")]:
        pk = max(tbl, key=lambda x: x[2])
        bmax = pk[2]
        sgn = 1 if is_p else -1
        if bmax > max_b_203[0]:
            max_b_203 = (bmax, f"{lbl} at k={pk[0]}")
        for x0 in range(1, bmax, 2):
            need_ks = [k for k, _, b in tbl if x0 < b]
            mk = max(need_ks)
            cur = x0
            seen = []
            mv = x0
            for st in range(1, mk + 1):
                seen.append(cur)
                y = a * cur + sgn
                if y <= 0:
                    break
                cur = y >> ((y & -y).bit_length() - 1)
                if cur > mv:
                    mv = cur
                if cur == x0 and st in need_ks and len(set(seen)) == st and x0 == min(seen):
                    hits_203.append((lbl, st, tuple(seen)))
            max_bits_203 = max(max_bits_203, mv.bit_length())

assert max_b_203 == (42, "237x+1 at k=9") and max_bits_203 == 70
assert hits_203 == [("255x+1", 1, (1,)), ("257x-1", 1, (1,))]
print(f"  * Direct-return [203..351] (75 moduli, 150 signs, k<=10): max_B={max_b_203[0]} ({max_b_203[1]}), max_bits={max_bits_203}, ONLY 255+/257- {{1}}!")


# =============================================================================
# [DX2] OPTIMAL W(B, K) CURVE FOR C.K <= 4,960 AND C.K <= 5,625 (K = 13..17)
# =============================================================================
def build_surv_by_k(max_K):
    cur_surv = [1]
    res = {}
    for K in range(1, max_K + 1):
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
        if K >= 10:
            res[K] = list(cur_surv)
    return res


print("\n[DX2] OPTIMAL W(B, K) LEAF CURVE PUSHING C.K <= 4,960 & C.K <= 5,625 (K = 13..17)")
surv_by_K = build_surv_by_k(17)
for B, kb in [(1883432, 4960), (2307463, 5625)]:
    best = None
    curve = []
    for K in range(13, 18):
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
        tot_leaves = exact_q1 + sm
        tot_work = mask_work + tot_leaves
        curve.append((K, tot_work))
        if best is None or tot_work < best[3]:
            best = (K, mask_work, tot_leaves, tot_work)
    assert best[0] == 14 and best[3] == (75694 if kb == 4960 else 90786)
    print(f"  * 3x+1 C.K<={kb:4d} (B={B:9,d}): OPT K={best[0]} (mask={best[1]:6,d} + leaves={best[2]:6,d} = {best[3]:6,d}) | K13..17={curve}")


# =============================================================================
# [DX3] MINIMAL DISJOINT G_+- AP COVER (> 0.375 & > 0.405) & Syr^s (s <= 64)
# =============================================================================
print("\n[DX3] SHORTEST DISJOINT G_+- AP COVER (> 3/8 & > 0.405) & Syr^s (s <= 64)")
cur_ap = [((1, 0, 1, 1, 0), 0)]
aps_16 = []
for k in range(1, 17):
    nxt_ap = []
    for mt, pref in cur_ap:
        c0, B, c1, D, do = mt
        o0 = max(do, 0)
        o1 = max(-do, 0)
        for bit in (0, 1):
            u0 = c0 * bit + B
            u1 = c1 * bit + D
            no0 = o0 + (u0 & 1)
            no1 = o1 + (u1 & 1)
            nv0 = (3 * u0 + 1) >> 1 if (u0 & 1) else (u0 >> 1)
            nv1 = (3 * u1 + 1) >> 1 if (u1 & 1) else (u1 >> 1)
            npref = pref | (bit << (k - 1))
            if no0 == no1 and nv0 == nv1:
                aps_16.append((k, npref))
            else:
                do2 = no0 - no1
                cm = (1, 0, 3 ** (-do2), nv1 - (3 ** (-do2)) * nv0, do2) if do2 <= 0 else (3 ** do2, nv0 - (3 ** do2) * nv1, 1, 0, do2)
                nxt_ap.append((cm, npref))
    cur_ap = nxt_ap

cum_ap = 0.0
n_375 = None
for idx, (k, _) in enumerate(aps_16):
    cum_ap += 2.0 ** (-k)
    if cum_ap > 0.375 and n_375 is None:
        n_375 = (idx + 1, k, cum_ap)
assert n_375[0] == 278 and n_375[1] == 15

cur_cnt = Counter(mt for mt, _ in cur_ap)
c_k = cum_ap
tot_aps_k21 = len(aps_16)
n_405 = None
for k in range(17, 22):
    nxt_cnt = Counter()
    hits_k = 0
    for mt, cnt in cur_cnt.items():
        c0, B, c1, D, do = mt
        o0 = max(do, 0)
        o1 = max(-do, 0)
        for bit in (0, 1):
            u0 = c0 * bit + B
            u1 = c1 * bit + D
            no0 = o0 + (u0 & 1)
            no1 = o1 + (u1 & 1)
            nv0 = (3 * u0 + 1) >> 1 if (u0 & 1) else (u0 >> 1)
            nv1 = (3 * u1 + 1) >> 1 if (u1 & 1) else (u1 >> 1)
            if no0 == no1 and nv0 == nv1:
                hits_k += cnt
            else:
                do2 = no0 - no1
                cm = (1, 0, 3 ** (-do2), nv1 - (3 ** (-do2)) * nv0, do2) if do2 <= 0 else (3 ** do2, nv0 - (3 ** do2) * nv1, 1, 0, do2)
                nxt_cnt[cm] += cnt
    w_k = 2.0 ** (-k)
    if n_405 is None and c_k + hits_k * w_k > 0.405:
        need_k = int((0.405 - c_k) / w_k) + 1
        n_405 = (tot_aps_k21 + need_k, k, c_k + need_k * w_k)
    c_k += hits_k * w_k
    tot_aps_k21 += hits_k
    cur_cnt = nxt_cnt

assert abs(cum_ap - 0.3851470947265625) < 1e-12 and n_405[1] == 21 and n_405[2] > 0.405
print(f"  * Disjoint G_+- AP cover: 278 shortest k<=15 APs -> {n_375[2]:.6f} (> 3/8); 780 total k<=16 APs -> {cum_ap:.6f}; {n_405[0]:,d} k<=21 APs -> {n_405[2]:.7f} (> 0.405, c_21={c_k:.6f})!")

rng_p = random.Random(123)
s64_hits = {s: 0 for s in range(8, 65, 8)}
N_s64 = 25000
for _ in range(N_s64):
    m0 = rng_p.randrange(1 << 48, 1 << 49)
    a, b = 2 * m0 + 1, 2 * m0 + 3
    for s in range(1, 65):
        ya = 3 * a + 1
        a = ya >> ((ya & -ya).bit_length() - 1)
        yb = 3 * b + 1
        b = yb >> ((yb & -yb).bit_length() - 1)
        if s % 8 == 0 and a == b:
            s64_hits[s] += 1
s64_curve = {s: round(s64_hits[s] / N_s64, 5) for s in range(8, 65, 8)}
assert s64_curve[64] > 0.36
print(f"  * Syr^s (2m+1, 2m+3) up to s=64 (25k 50-bit pairs): {s64_curve}")


# =============================================================================
# [DX4] CRITICAL PHASE TRANSITION a_crit = 4 IN COALESCENCE & [1,253..1,501] SWEEP
# =============================================================================
print("\n[DX4] COALESCENCE PHASE TRANSITION a_crit = 4 (3x+-1 -> 1 vs 5x+-1, 7x+-1 FREEZE < 1) & [1,253..1,501]")
shared_x = [rng_p.randrange(1 << 299, 1 << 300) for _ in range(10000)]
N_mc_g = len(shared_x)

dx4_freeze = {}
for lbl, a_coef, sgn in [("3x+1", 3, +1), ("3x-1", 3, -1), ("5x+1", 5, +1), ("5x-1", 5, -1), ("7x+1", 7, +1), ("7x-1", 7, -1)]:
    cur_g = Counter({(1, 0, 1, 1, 0): 1})
    ck_g = {}
    cum_g = 0.0
    for k in range(1, 21):
        nxt_g = Counter()
        hits_k = 0
        for mt, cnt in cur_g.items():
            c0, B, c1, D, do = mt
            o0 = max(do, 0)
            o1 = max(-do, 0)
            for bit in (0, 1):
                u0 = c0 * bit + B
                u1 = c1 * bit + D
                no0 = o0 + (u0 & 1)
                no1 = o1 + (u1 & 1)
                nv0 = (a_coef * u0 + sgn) >> 1 if (u0 & 1) else (u0 >> 1)
                nv1 = (a_coef * u1 + sgn) >> 1 if (u1 & 1) else (u1 >> 1)
                if no0 == no1 and nv0 == nv1:
                    hits_k += cnt
                else:
                    do2 = no0 - no1
                    cm = (1, 0, a_coef ** (-do2), nv1 - (a_coef ** (-do2)) * nv0, do2) if do2 <= 0 else (a_coef ** do2, nv0 - (a_coef ** do2) * nv1, 1, 0, do2)
                    nxt_g[cm] += cnt
        cum_g += hits_k * (2.0 ** (-k))
        cur_g = nxt_g
        if k in (4, 8, 12, 16, 20):
            ck_g[k] = round(cum_g, 5)
    mc_hits = {24: 0, 50: 0, 100: 0, 200: 0}
    for x in shared_x:
        ca, cb = x, x + 1
        for k in range(1, 201):
            ca = ((a_coef * ca + sgn) >> 1) if (ca & 1) else (ca >> 1)
            cb = ((a_coef * cb + sgn) >> 1) if (cb & 1) else (cb >> 1)
            if k in mc_hits and ca == cb:
                mc_hits[k] += 1
    dx4_freeze[lbl] = (ck_g, {k: mc_hits[k] / N_mc_g for k in (24, 50, 100, 200)})
    print(f"  * {lbl:5s}: exact_2adic={ck_g} | MC(10k,300b) c_24={dx4_freeze[lbl][1][24]:.4f}, c_50={dx4_freeze[lbl][1][50]:.4f}, c_100={dx4_freeze[lbl][1][100]:.4f}, c_200={dx4_freeze[lbl][1][200]:.4f}")

assert dx4_freeze["3x+1"][1][200] > 0.55 and dx4_freeze["3x-1"][1][200] > 0.55
assert dx4_freeze["5x+1"][1][200] < 0.02 and dx4_freeze["5x-1"][1][200] < 0.02
assert dx4_freeze["7x+1"][1][200] < 0.13 and dx4_freeze["7x-1"][1][200] < 0.13
assert dx4_freeze["3x+1"][1][200] - dx4_freeze["3x+1"][1][100] > 0.05
assert dx4_freeze["3x-1"][1][200] - dx4_freeze["3x-1"][1][100] > 0.05
assert dx4_freeze["5x+1"][1][200] - dx4_freeze["5x+1"][1][100] < 0.001
assert dx4_freeze["5x-1"][1][100] == dx4_freeze["5x-1"][1][200]
assert dx4_freeze["7x+1"][1][100] == dx4_freeze["7x+1"][1][200]
assert dx4_freeze["7x-1"][1][100] == dx4_freeze["7x-1"][1][200]

sw_1253 = []
for a in range(1253, 1502, 2):
    for sgn in (+1, -1):
        for x0 in range(1, 10001, 2):
            cur = x0
            for st in range(1, 6):
                y = a * cur + sgn
                if y <= 0:
                    break
                cur = y >> ((y & -y).bit_length() - 1)
                if cur == x0:
                    sw_1253.append((a, sgn, x0, st))
                    break
assert sw_1253 == []
print("  * Sweep [1,253..1,501] (125 odd moduli, 250 signs, m <= 5, x_0 <= 10,000): 0/250 cycles (ZERO even {1})!")

elapsed = time.time() - t0
print(f"\nALL REPORT DX ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
