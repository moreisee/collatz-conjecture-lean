#!/usr/bin/env python3
"""
Report EM:
  [EM1] Odd-Count Random-Walk Cancellation (D_t = o_a(t) - o_b(t) Bimodal Gate at t=800
        & 100% Coalescence/Local-Gap Alignment on 1,500 x 3,500-bit pairs to t=3,200)
        + Exact Integer Charpolys of 7*P_7 and 1023*P_11 via Faddeev-LeVerrier.
  [EM2] Unbounded m = 11 [33..101] (closes [5..101]), m = 12 [5..25] (11 moduli, 22 signs),
        & Direct-Return 5x+-1 (1 <= C.K <= 250), 21..31x+-1 (1 <= C.K <= 40).
  [EM3] [30,003..35,001] Census (2,500 moduli, 5,000 signs, m <= 5, x_0 <= 2,000),
        closing 17,500 odd moduli = 35,000 signs [3..35,001].
  [EM4] 3x+1 Exact B_min Ladder (<= 15,000: 13,606 / 14,271 / 14,936) & OPT K=17 -> 18 -> 19
        at C.K <= 14,000, C.K <= 14,271, & C.K <= 15,000.
"""

import random
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 140
ln2 = Decimal(2).ln()
log2_3 = Decimal(3).ln() / ln2

print("=" * 98)
print("REPORT EM: D_t=0 BIMODAL SWITCH, P7/P11 CHARPOLYS, m=11/12 & DR, 35K CENSUS, & K=17->18->19")
print("=" * 98)


# =============================================================================
# [EM1] D_t = o_a(t) - o_b(t) BIMODAL GATE + EXACT 7*P_7 AND 1023*P_11 CHARPOLYS
# =============================================================================
print("\n[EM1] D_t = o_a(t) - o_b(t) BIMODAL COLLAPSE GATE & EXACT 7*P_7 / 1023*P_11 CHARPOLYS")
rng_em = random.Random(123)
xs_em = [rng_em.randrange(1 << 3499, 1 << 3500) for _ in range(1500)]
N_em = len(xs_em)

coal_steps = []
coal_dt0 = 0
local_gap_events = 0
local_gap_dt0 = 0
surv_400 = surv_1600 = surv_3200 = N_em

# At t = 800, classify ALL uncoalesced pairs by D_t == 0 vs D_t != 0 and bit_length(|ca-cb|)
dt0_lt100 = dt0_mid = dt0_gt3k = 0
dtne0_lt100 = dtne0_mid = dtne0_gt3k = 0
coaled_by_800 = 0

for x in xs_em:
    ca, cb = x, x + 1
    oa = ob = 0
    for step in range(1, 3201):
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
            coal_steps.append(step)
            if dt == 0:
                coal_dt0 += 1
            if step <= 400:
                surv_400 -= 1
            if step <= 1600:
                surv_1600 -= 1
            if step <= 3200:
                surv_3200 -= 1
            if step <= 800:
                coaled_by_800 += 1
            break
        diff = abs(ca - cb)
        bl = diff.bit_length()
        if bl < 100:
            local_gap_events += 1
            if dt == 0:
                local_gap_dt0 += 1
        if step == 800:
            if dt == 0:
                if bl < 100:
                    dt0_lt100 += 1
                elif bl > 3000:
                    dt0_gt3k += 1
                else:
                    dt0_mid += 1
            else:
                if bl < 100:
                    dtne0_lt100 += 1
                elif bl > 3000:
                    dtne0_gt3k += 1
                else:
                    dtne0_mid += 1

s_rates = [round(v / N_em, 4) for v in (surv_400, surv_1600, surv_3200)]
assert coal_dt0 == len(coal_steps) and local_gap_dt0 == local_gap_events
assert dtne0_lt100 == 0 and dtne0_mid == 0 and dt0_gt3k == 0 and dt0_mid == 0
dt0_tot = dt0_lt100 + dt0_mid + dt0_gt3k
dtne0_tot = dtne0_lt100 + dtne0_mid + dtne0_gt3k
print(f"  * 100% D_t==0 GATE: coal_dt0 = {coal_dt0}/{len(coal_steps)} (100.0%); local_gap (<100b) events D_t==0 = {local_gap_dt0}/{local_gap_events} (100.0%)!")
print(f"  * Exact Bimodal Distribution at t=800 (coaled={coaled_by_800}/{N_em}, uncoaled={N_em - coaled_by_800}):")
print(f"    - When D_800 == 0 ({dt0_tot} uncoaled):  <100b = {dt0_lt100}/{dt0_tot} (100.0%), 100..3000b = {dt0_mid}, >3000b = {dt0_gt3k}")
print(f"    - When D_800 != 0 ({dtne0_tot} uncoaled): <100b = {dtne0_lt100}/{dtne0_tot} (0.0%), 100..3000b = {dtne0_mid}, >3000b = {dtne0_gt3k}/{dtne0_tot} (100.0%)")
print(f"  * Survival S(400, 1600, 3200) = {s_rates}")


def exact_zp_charpoly(p):
    L = 1
    c = 2 % p
    while c != 1:
        c = (c * 2) % p
        L += 1
    denom = (1 << L) - 1
    inv2 = pow(2, -1, p)
    A = [[0] * p for _ in range(p)]
    for x in range(p):
        y = (3 * x + 1) % p
        for v in range(1, L + 1):
            A[x][(y * pow(inv2, v, p)) % p] += 1 << (L - v)

    def matmul(X, Y):
        return [[sum(X[i][k] * Y[k][j] for k in range(p)) for j in range(p)] for i in range(p)]

    traces = []
    Ak = [[1 if i == j else 0 for j in range(p)] for i in range(p)]
    for _ in range(p):
        Ak = matmul(Ak, A)
        traces.append(sum(Ak[i][i] for i in range(p)))
    cp = [1]
    for k in range(1, p + 1):
        num = -sum(cp[j] * traces[k - 1 - j] for j in range(k))
        assert num % k == 0
        cp.append(num // k)
    q = [cp[0]]
    for k in range(1, p):
        q.append(cp[k] + denom * q[k - 1])
    assert cp[p] + denom * q[p - 1] == 0
    return denom, traces, cp, q


d7, tr7, cp7, q7 = exact_zp_charpoly(7)
assert tr7 == [7, 65, 343, 2137, 16807, 128375, 823543]
assert q7 == [1, 0, -8, 0, 98, 0, -2401]
r7_mags = sorted([abs(z) / d7 for z in np.roots(q7)], reverse=True)
print(f"  * 7*P_7 exact traces={tr7} (ALL odd k have Tr(P_7^k)=1 => exact +-lambda symmetry!)")
print(f"    charpoly(7*P_7) = (t - 7)(t^6 - 8t^4 + 98t^2 - 2401), |roots|/7 = {[round(x, 6) for x in r7_mags]}")

d11, tr11, cp11, q11 = exact_zp_charpoly(11)
r11_mags = sorted([abs(z) / d11 for z in np.roots(q11)], reverse=True)
assert d11 == 1023 and tr11[:4] == [1019, 1144753, 869076287, 1101120142081] and abs(r11_mags[0] - 0.5480623) < 1e-5
print(f"  * 1023*P_11 exact traces[1..4]={tr11[:4]}, q11 coeffs={q11}")
print(f"    |roots|/1023 top-5 = {[round(x, 6) for x in r11_mags[:5]]}")


# =============================================================================
# [EM2] UNBOUNDED m = 11 [33..101], m = 12 [5..25], & DIRECT-RETURN 5<=250 / 21..31<=40
# =============================================================================
print("\n[EM2] UNBOUNDED m = 11 [33..101], m = 12 [5..25], & DIRECT-RETURN 5<=250 / 21..31<=40")
for mv, rng_a, lbl_r, exp_mb in [
    (11, range(33, 102, 2), "m=11 [33..101] (35 moduli, 70 signs; closes [5..101])", (43, "53x-1 (K=63)")),
    (12, range(5, 26, 2), "m=12 [5..25] (11 moduli, 22 signs)", (50, "9x-1 (K=38)")),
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
    if mv == 11:
        assert sub == []
    else:
        assert sub == [(5, "+", 3, (13, 33, 83)), (5, "+", 3, (17, 43, 27)), (5, "+", 2, (1, 3))]
    print(f"  * {lbl_r}: max_B_min={mb}, B>1={bgt1}, 0 primitive {mv}-cycles! (sub={sub}, {f1} {{1}})")

for grp_lbl, specs in [
    ("5x+-1 (1<=C.K<=250)", [(5, 250)]),
    ("[21..31] (6 moduli, 12 signs, 1<=C.K<=40)", [(a, 40) for a in range(21, 32, 2)]),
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
    assert mb_all < 200
    print(f"  * DR {grp_lbl}: max_B={mb_pk}, max_bits={mb_all} (< 250b), hits={hits}")


# =============================================================================
# [EM3] [30,003..35,001] CENSUS (2,500 MODULI, 5,000 SIGNS, m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[EM3] [30,003..35,001] CENSUS (2,500 MODULI, 5,000 SIGNS, m <= 5, x_0 <= 2,000)")
sw_30k = []
bgt1_30k = []
for a in range(30003, 35002, 2):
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
            bgt1_30k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_30k.append((a, sgn, x0, st))
                        break

assert sw_30k == [(32767, 1, 1, 1), (32769, -1, 1, 1)]
print(f"  * [30,003..35,001] (2,500 moduli, 5,000 signs, B_min>1={len(bgt1_30k)}/5,000 {bgt1_30k}):")
print("    0 non-{1} cycles! ONLY {1} at 2^{15} +- 1 (32767x+1, 32769x-1), closing 17,500 odd moduli = 35,000 signs [3..35,001]!")


# =============================================================================
# [EM4] 3x+1 B_min LADDER (<= 15,000) & OPT K = 17 -> 18 -> 19 CROSSOVERS
# =============================================================================
print("\n[EM4] 3x+1 B_min LADDER (<= 15,000: 13,606 / 14,271 / 14,936) & OPT K=17 -> 18 -> 19")
bmax_seen = 0
mk_seen = 0
targets4 = {13606, 14000, 14271, 14936, 15000}
bmin4 = {}
for m in range(1, 15001):
    k0 = int(Decimal(m) * log2_3) + 1
    r0 = (Decimal(k0) * ln2 / Decimal(m)).exp()
    b0 = max(1, int(Decimal(1) / (r0 - Decimal(3))) - 1)
    if b0 >= bmax_seen - 10 or m in targets4:
        p2 = 1 << k0
        while (3 * b0 + 1) ** m >= p2 * (b0 ** m):
            b0 += 1
        assert (3 * b0 + 1) ** m < p2 * (b0 ** m) and (3 * (b0 - 1) + 1) ** m >= p2 * ((b0 - 1) ** m)
    if b0 > bmax_seen:
        bmax_seen = b0
        mk_seen = m
    if m in targets4:
        bmin4[m] = (b0, bmax_seen, mk_seen, k0)

for m in (13606, 14271, 14936):
    b0, rb, rk, k0 = bmin4[m]
    print(f"  * k_crit = {m:5d} (K={k0:5d}): exact B_min(m) = {b0:,d} (running max = {rb:,d} at {rk})")

cur_surv = [1]
surv_by_K = {}
for K in range(1, 21):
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

budgets4 = {}
for kb, B in [(14000, bmin4[14000][1]), (14271, bmin4[14271][1]), (15000, bmin4[15000][1])]:
    curve = []
    for K in (17, 18, 19, 20):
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
    budgets4[kb] = (best, curve)
    print(f"  * 3x+1 C.K<={kb:5d} (B={B:,d}): OPT K={best[0]} (W={best[1]:,d}, leaves={best[2]:,d}) | K17..20={curve}")

assert budgets4[14000][0][0] == 17 and budgets4[15000][0][0] == 19

elapsed = time.time() - t0
print(f"\nALL REPORT EM ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
