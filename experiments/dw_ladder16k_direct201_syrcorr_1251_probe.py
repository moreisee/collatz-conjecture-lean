#!/usr/bin/env python3
"""
dw_ladder16k_direct201_syrcorr_1251_probe.py
Report DW:
  [DW1] Full 3x + 1 elementary barrier ladder (1 <= C.K <= 16,000, 34 record jumps) &
        optimal W(B, K) = 2^{K-1} + surv_3(2^K, B) leaf curve over K in [12..17] for
        B = 860,564 (K<=2,965), 1,166,400 (K<=3,630), and 1,505,449 (K<=4,295).
  [DW2] ZERO-Baker direct-return x_min < B_min classifier:
        [103..201] (50 moduli, 100 signs, 1 <= C.K <= 10: recovering ONLY 181x+1 {27,611}, {35,99} & 127+, 129- {1}) +
        [21..59] (20 moduli, 40 signs, 1 <= C.K <= 20).
  [DW3] Pre-gate parity & v_2 decorrelation across r = 1..20 (n, n+1) and (2m+1, 2m+3) +
        Syr^s coalescence curve s = 4..40 (100k stratified MC pairs).
  [DW4] [1,027..1,251] cycle census (113 moduli, 226 signs, m <= 5, x_0 <= 10,000) &
        exact elementary unbounded-x_0 m = 3 hunt across ALL 400 odd moduli [203..1,001] (800 signs).
"""

from decimal import Decimal, getcontext
import time
import numpy as np

getcontext().prec = 100
t0 = time.time()

ln2 = Decimal(2).ln()
log2_3 = Decimal(3).ln() / ln2

print("=" * 94)
print("REPORT DW: 3x+1 LADDER<=16K + K14..16, DIRECT [21..201], SYR DECORR & UNBOUNDED m=3 [203..1001]")
print("=" * 94)


# =============================================================================
# [DW1] FULL 3x+1 LADDER (1 <= C.K <= 16,000) & OPTIMAL K in [12..17] LEAF CURVE
# =============================================================================
print("\n[DW1] FULL 3x+1 BARRIER LADDER (1 <= C.K <= 16,000) & OPTIMAL (K, B) LEAF CURVE")
rp_recs = []
best_p = 0
max_p_3630 = 0
max_p_4295 = 0
for m in range(1, 16001):
    k0 = int(Decimal(m) * log2_3) + 1
    r0 = (Decimal(k0) * ln2 / Decimal(m)).exp()
    v0 = Decimal(1) / (r0 - Decimal(3))
    b0 = int(v0) + 1
    if m <= 200 or b0 >= best_p or abs(v0 - Decimal(round(v0))) < Decimal("1e-12"):
        p2 = 1 << k0
        b0 = max(1, b0 - 2)
        while (3 * b0 + 1) ** m >= p2 * (b0 ** m):
            b0 += 1
        if b0 >= 2:
            assert (3 * (b0 - 1) + 1) ** m >= p2 * ((b0 - 1) ** m)
    if m <= 3630 and b0 > max_p_3630:
        max_p_3630 = b0
    if m <= 4295 and b0 > max_p_4295:
        max_p_4295 = b0
    if b0 > best_p:
        best_p = b0
        rp_recs.append((m, k0, b0))

assert len(rp_recs) == 34 and rp_recs[-1] == (15601, 24727, 285817587)
assert max_p_3630 == 1166400 and max_p_4295 == 1505449
print(f"  * 3x+1 full 34-step ladder (1 <= k <= 16,000): {[(m, b) for m, _, b in rp_recs[:18]]}")
print(f"    ...continued: {[(m, b) for m, _, b in rp_recs[18:]]}")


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


surv_by_K = build_surv_by_k(17)
dw1_opt = {}
for B, kb in [(860564, 2965), (1166400, 3630), (1505449, 4295)]:
    best = None
    curve = []
    for K in range(12, 18):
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
    dw1_opt[kb] = best
    print(f"  * 3x+1 C.K<={kb:4d} (B={B:9,d}): OPT K={best[0]} (mask={best[1]:6,d} + leaves={best[2]:6,d} = {best[3]:6,d}) | K12..17={curve}")

assert dw1_opt[2965][0] == 14 and dw1_opt[3630][0] == 14


# =============================================================================
# [DW2] ZERO-BAKER DIRECT RETURN: [103..201] (k <= 10) & [21..59] (k <= 20)
# =============================================================================
def exact_bmin_small(a, max_k):
    rp, rm = [], []
    pa = 1
    for k in range(1, max_k + 1):
        pa *= a
        k0 = pa.bit_length()
        k1 = k0 - 1
        p2_0 = 1 << k0
        p2_1 = 1 << k1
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
    return rp, rm


print("\n[DW2] ZERO-BAKER DIRECT-RETURN: [103..201] (100 SIGNS, k<=10) & [21..59] (40 SIGNS, k<=20)")
for tag, rng, kr in [("[103..201] k<=10", range(103, 202, 2), 10), ("[21..59] k<=20", range(21, 60, 2), 20)]:
    max_b = (0, "")
    max_bits = 0
    hits = []
    for a in rng:
        rp, rm = exact_bmin_small(a, kr)
        for is_p, tbl, lbl in [(True, rp, f"{a}x+1"), (False, rm, f"{a}x-1")]:
            pk = max(tbl, key=lambda x: x[2])
            bmax = pk[2]
            sgn = 1 if is_p else -1
            if bmax > max_b[0]:
                max_b = (bmax, f"{lbl} at k={pk[0]}")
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
                        hits.append((lbl, st, tuple(seen)))
                max_bits = max(max_bits, mv.bit_length())
    print(f"  * {tag:16s}: max_B={max_b[0]} ({max_b[1]}), max_bits={max_bits}, hits={hits}")
    if "103..201" in tag:
        assert hits == [("127x+1", 1, (1,)), ("129x-1", 1, (1,)), ("181x+1", 2, (27, 611)), ("181x+1", 2, (35, 99))]
        assert max_b[0] == 342 and max_bits == 67
    else:
        assert hits == [("31x+1", 1, (1,)), ("33x-1", 1, (1,))]
        assert max_b[0] == 119 and max_bits == 90


# =============================================================================
# [DW3] Syr^s COALESCENCE (s = 4..40) & PRE-GATE PARITY / v_2 DECORRELATION
# =============================================================================
print("\n[DW3] SYRACUSE COALESCENCE (s = 4..40, 100k MC) & PRE-GATE PARITY / v_2 DECORRELATION")
rng = np.random.default_rng(42)
m_vals = rng.integers(1 << 34, 1 << 35, size=100000, dtype=np.uint64)
sa = 2 * m_vals + 1
sb = 2 * m_vals + 3
s_coal = {}
v2_corr = {}
for s in range(1, 41):
    ya = 3 * sa + 1
    va = np.zeros_like(ya, dtype=np.int64)
    while True:
        ev = (ya & 1) == 0
        if not np.any(ev):
            break
        ya[ev] >>= 1
        va[ev] += 1
    yb = 3 * sb + 1
    vb = np.zeros_like(yb, dtype=np.int64)
    while True:
        ev = (yb & 1) == 0
        if not np.any(ev):
            break
        yb[ev] >>= 1
        vb[ev] += 1
    if s <= 20:
        uncoal = sa != sb
        v2_corr[s] = float(np.corrcoef(va[uncoal], vb[uncoal])[0, 1])
    sa, sb = ya, yb
    if s % 4 == 0:
        s_coal[s] = float(np.mean(sa == sb))

assert s_coal[12] > 0.18 and s_coal[40] > 0.31
assert abs(v2_corr[1] - (-0.5)) < 0.02 and max(abs(v2_corr[r]) for r in range(3, 21)) < 0.02

n0 = rng.integers(1 << 34, 1 << 35, size=200000, dtype=np.uint64)
ca, cb = n0.copy(), n0 + 1
par_corr = {}
for r in range(1, 21):
    uncoal = ca != cb
    pa = (ca[uncoal] & 1).astype(np.float64)
    pb = (cb[uncoal] & 1).astype(np.float64)
    par_corr[r] = float(np.corrcoef(pa, pb)[0, 1])
    ca = np.where(ca & 1, (3 * ca + 1) >> 1, ca >> 1)
    cb = np.where(cb & 1, (3 * cb + 1) >> 1, cb >> 1)

assert abs(par_corr[1] + 1.0) < 1e-12 and abs(par_corr[20]) < 0.05
print("  * Syr^s (2m+1, 2m+3) coalescing rate (100k stratified 2^35):", {s: round(s_coal[s], 5) for s in range(4, 41, 4)})
print("  * Pre-gate compressed T parity corr (n, n+1) r=1..10:", {r: round(par_corr[r], 4) for r in range(1, 11)}, "| r=20:", round(par_corr[20], 4))
print("  * Pre-gate Syr v_2(3x+1) corr (2m+1, 2m+3) r=1..8:", {r: round(v2_corr[r], 4) for r in range(1, 9)}, "| max_{r>=3}|corr|=", round(max(abs(v2_corr[r]) for r in range(3, 21)), 4))


# =============================================================================
# [DW4] [1,027..1,251] CENSUS (m<=5) & UNBOUNDED m=3 [203..1,001] (800 SIGNS)
# =============================================================================
print("\n[DW4] [1,027..1,251] CENSUS (113 MODULI, m<=5) & UNBOUNDED m=3 HUNT [203..1,001] (800 SIGNS)")
max_b3 = (0, "")
m3_prim = []
m3_fixed1 = []
for a in range(203, 1002, 2):
    pa3 = a ** 3
    k0 = pa3.bit_length()
    k1 = k0 - 1
    p2_0 = 1 << k0
    p2_1 = 1 << k1
    for is_p, k, p2 in [(True, k0, p2_0), (False, k1, p2_1)]:
        r = (Decimal(k) * ln2 / Decimal(3)).exp()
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
        for x0 in range(1, b, 2):
            cur = x0
            seen = []
            ok = True
            for _ in range(3):
                seen.append(cur)
                y = a * cur + sgn
                if y <= 0:
                    ok = False
                    break
                cur = y >> ((y & -y).bit_length() - 1)
            if ok and cur == x0 and x0 == min(seen):
                if len(set(seen)) == 3:
                    m3_prim.append((a, "+" if is_p else "-", tuple(seen)))
                else:
                    m3_fixed1.append((a, "+" if is_p else "-", x0))

assert max_b3 == (13, "645x+1") and m3_prim == [] and m3_fixed1 == [(255, "+", 1), (257, "-", 1), (511, "+", 1), (513, "-", 1)]
print(f"  * Unbounded m=3 [203..1,001] (400 moduli, 800 signs, max B_min={max_b3[0]} at {max_b3[1]}): 0/800 primitive 3-cycles! ONLY {{1}} at {m3_fixed1}")

sw_1027 = []
for a in range(1027, 1252, 2):
    for sgn in (+1, -1):
        for x0 in range(1, 10001, 2):
            cur = x0
            for st in range(1, 6):
                y = a * cur + sgn
                if y <= 0:
                    break
                cur = y >> ((y & -y).bit_length() - 1)
                if cur == x0:
                    sw_1027.append((a, sgn, x0, st))
                    break
assert sw_1027 == []
print("  * Sweep [1,027..1,251] (113 odd moduli, 226 signs, m <= 5, x_0 <= 10,000): 0/226 cycles (ZERO even {1})!")

elapsed = time.time() - t0
print(f"\nALL REPORT DW ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
