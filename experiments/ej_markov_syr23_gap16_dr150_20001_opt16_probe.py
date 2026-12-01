#!/usr/bin/env python3
"""
Report EJ:
  [EJ1] Joint (Z/2^K Z)^x x (Z/3^M Z)^x Syracuse Markov Spectrum ((K,M) in {(4,1),(5,1),(4,2),(6,2)}),
        Empirical Verification, & o_0==o_1 Post-Collapse Gap Quantiles/Ratios (d in {1,3,5,6561}).
  [EJ2] Higher Direct-Return (7x+-1 k <= 150, 9x+-1 k <= 80) & Unbounded m = 10 [33..151].
  [EJ3] [17,503..20,001] Odd-Moduli Census (1,250 moduli, 2,500 signs, m <= 5, x_0 <= 2,000),
        closing 10,000 odd moduli = 20,000 sign-cases [3..20,001].
  [EJ4] Exact 3x+1 B_min Ladder (8,286 / 8,951 / 9,616) & OPT K=15 vs K=16 at C.K <= 8,950 & 9,615.
"""

import random
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 120
ln2 = Decimal(2).ln()
log2_3 = Decimal(3).ln() / ln2

print("=" * 98)
print("REPORT EJ: SYRACUSE 2^K*3^M SPECTRUM, GAP<=16 COUPLING, DR 7<=150/9<=80, m=10<=151, 20K CENSUS & K=15/16")
print("=" * 98)


# =============================================================================
# [EJ1] JOINT (Z/2^K Z)^x x (Z/3^M Z)^x SYRACUSE MARKOV SPECTRUM & GAP COUPLING
# =============================================================================
print("\n[EJ1] JOINT (Z/2^K Z)^x x (Z/3^M Z)^x SYRACUSE MARKOV CHAIN & o_0==o_1 POST-COLLAPSE COUPLING")


def syr_joint_markov(K, M):
    m2, m3 = 1 << K, 3 ** M
    odd2 = list(range(1, m2, 2))
    cop3 = [x for x in range(1, m3) if x % 3 != 0]
    states = [(r2, r3) for r2 in odd2 for r3 in cop3]
    idx = {s: i for i, s in enumerate(states)}
    n = len(states)
    P = np.zeros((n, n), dtype=float)
    inv2_3 = pow(2, -1, m3)
    L = 1
    c = 2 % m3
    while c != 1:
        c = (c * 2) % m3
        L += 1
    inv2_pows = [pow(inv2_3, t, m3) for t in range(max(K + L + 2, 32))]
    for r2, r3 in states:
        i = idx[(r2, r3)]
        y2 = 3 * r2 + 1
        y3 = (3 * r3 + 1) % m3
        v = (y2 & -y2).bit_length() - 1
        if v < K:
            q2 = (y2 >> v) % (1 << (K - v))
            q3 = (y3 * inv2_pows[v]) % m3
            step2 = 1 << (K - v)
            w = 2.0 ** (-v)
            for j in range(1 << v):
                P[i, idx[((q2 + j * step2) % m2, q3)]] += w
        else:
            denom = 1.0 - (2.0 ** (-L))
            w_u = 1.0 / len(odd2)
            for t0_ in range(L):
                wt = (2.0 ** (-(t0_ + 1))) / denom
                q3 = (y3 * inv2_pows[K + t0_]) % m3
                for ny2 in odd2:
                    P[i, idx[(ny2, q3)]] += wt * w_u
    assert np.allclose(P.sum(axis=1), 1.0)
    vals, vecs = np.linalg.eig(P.T)
    mags = sorted((abs(v) for v in vals), reverse=True)
    k1 = int(np.argmin(np.abs(vals - 1.0)))
    pi = np.real(vecs[:, k1])
    pi /= pi.sum()
    Pk = np.eye(n)
    t_mix = None
    tv_hist = {}
    for t in range(1, K + M + 3):
        Pk = Pk @ P
        tv = float(0.5 * np.max(np.abs(Pk - pi[None, :]).sum(axis=1)))
        tv_hist[t] = round(tv, 6)
        if t_mix is None and tv < 1e-12:
            t_mix = t
    m3_dist = {r3: 0.0 for r3 in cop3}
    for (_, r3), pval in zip(states, pi):
        m3_dist[r3] += float(pval)
    return states, idx, P, pi, mags[1], t_mix, tv_hist, m3_dist


# Empirical trajectory check on 400-bit Syracuse steps (200,000 steps)
rng_syr = random.Random(777)
emp_steps = []
for _ in range(1000):
    cur = rng_syr.randrange(1 << 399, 1 << 400) | 1
    if cur % 3 == 0:
        cur += 2
    for _ in range(200):
        nxt = 3 * cur + 1
        nxt >>= (nxt & -nxt).bit_length() - 1
        emp_steps.append((cur, nxt))
        cur = nxt

ej1_chains = {}
for K, M in [(4, 1), (5, 1), (4, 2), (6, 2)]:
    states, idx, P, pi, lam2_num, t_mix, tv_hist, m3_dist = syr_joint_markov(K, M)
    m2, m3 = 1 << K, 3 ** M
    n = len(states)
    cnts = np.zeros(n, dtype=float)
    for cur, _ in emp_steps:
        cnts[idx[(cur % m2, cur % m3)]] += 1.0
    pi_emp = cnts / cnts.sum()
    tv_emp = float(0.5 * np.abs(pi_emp - pi).sum())
    assert t_mix == K + M - 1 and lam2_num < 0.005 and tv_emp < 0.015
    ej1_chains[(K, M)] = (n, t_mix, lam2_num, tv_emp, pi.min() * n, pi.max() * n, m3_dist)
    print(
        f"  * (K={K}, M={M}) N={n:3d}: exact t_mix={t_mix} (TV({t_mix})=0 => exact |lam2|=0, num={lam2_num:.2e}, gap=1.0), "
        f"emp_TV={tv_emp:.5f}, pi*N in [{pi.min()*n:.4f}, {pi.max()*n:.4f}], TV(1..t_mix)={[tv_hist[t] for t in range(1, t_mix+1)]}"
    )

assert abs(ej1_chains[(6, 2)][6][8] - 22.0 / 63.0) < 1e-10 and abs(ej1_chains[(6, 2)][6][7] - 2.0 / 63.0) < 1e-10
print("  * 3-adic stationary weights exact: M=1 {1:1/3, 2:2/3}; M=2 {1:8, 2:16, 4:11, 5:4, 7:2, 8:22}/63 (11x bias 8 vs 7 mod 9)!")

# Part B: o_0 == o_1 gap<=16 collapse frequency & r=500 quantiles (5,000 x 400-bit MC)
rng_mc = random.Random(123)
xs_mc = [rng_mc.randrange(1 << 399, 1 << 400) for _ in range(5000)]
N_mc = len(xs_mc)


def run_gap_coupling(a, d):
    hit_le16_any = 0
    hit_le16_pos = 0
    coal_500 = 0
    first_le16_steps = []
    diffs_500 = []
    for x in xs_mc:
        ca, cb = x, x + d
        o0 = o1 = 0
        saw_any = False
        saw_pos = False
        coaled = False
        for step in range(1, 501):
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
                if not saw_any:
                    saw_any = True
                    first_le16_steps.append(step)
                coal_500 += 1
                coaled = True
                break
            diff = abs(ca - cb)
            if diff <= 16:
                if not saw_any:
                    saw_any = True
                    first_le16_steps.append(step)
                saw_pos = True
        if saw_any:
            hit_le16_any += 1
        if saw_pos:
            hit_le16_pos += 1
        if (not coaled) and (o0 == o1):
            diffs_500.append(abs(ca - cb))
    diffs_500.sort()
    m = len(diffs_500)
    quants = [diffs_500[int(q * (m - 1))] for q in (0.10, 0.25, 0.50, 0.75, 0.90)]
    mean_d = sum(diffs_500) / m
    return {
        "c500": round(coal_500 / N_mc, 4),
        "p_le16_any": round(hit_le16_any / N_mc, 4),
        "p_le16_pos": round(hit_le16_pos / N_mc, 4),
        "mean_first_le16": round(sum(first_le16_steps) / len(first_le16_steps), 2) if first_le16_steps else None,
        "n_eqo": m,
        "quants": quants,
        "mean_d500": mean_d,
    }


coupling_res = {}
for d in (1, 3, 5, 6561):
    r3 = run_gap_coupling(3, d)
    r5 = run_gap_coupling(5, d)
    ratio_3_5 = r3["mean_d500"] / r5["mean_d500"]
    ratio_5_3 = r5["mean_d500"] / r3["mean_d500"]
    coupling_res[d] = (r3, r5, ratio_3_5, ratio_5_3)
    print(
        f"  * d={d:4d} | a=3: c500={r3['c500']:.4f} P(Delta<=16)={r3['p_le16_any']:.4f} (pos={r3['p_le16_pos']:.4f}, mean_r={r3['mean_first_le16']}) "
        f"q[10,25,50,75,90]={r3['quants']} mean={r3['mean_d500']:.2f}"
    )
    print(
        f"           | a=5: c500={r5['c500']:.4f} P(Delta<=16)={r5['p_le16_any']:.4f} "
        f"q50={r5['quants'][2]:.2e} mean={r5['mean_d500']:.2e} | mean(a=3)/mean(a=5)={ratio_3_5:.2e} (inv={ratio_5_3:.2e})"
    )

assert coupling_res[6561][0]["p_le16_any"] > 0.40 and coupling_res[6561][0]["quants"][2] <= 10
assert coupling_res[6561][2] < 1e-25 and coupling_res[1][2] < 1e-25


# =============================================================================
# [EJ2] DIRECT-RETURN 7x+-1 (k<=150), 9x+-1 (k<=80) & UNBOUNDED m=10 [33..151]
# =============================================================================
print("\n[EJ2] DIRECT-RETURN 7x+-1 (k<=150), 9x+-1 (k<=80) & UNBOUNDED m = 10 [33..151] (120 SIGNS)")


def direct_return_check(a, kr):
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
    out = {}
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
        out[lbl] = (pk, mb, cycs)
        print(f"  * Direct-Return {lbl:5s} (1 <= C.K <= {kr:3d}): peak (k,K,B_max)={pk}, max_bits={mb}, cycs={cycs}")
    return out


dr7 = direct_return_check(7, 150)
dr9 = direct_return_check(9, 80)
assert dr7["7x+1"][0] == (135, 379, 3927) and dr7["7x+1"][1] == 165 and dr7["7x+1"][2] == [(1, (1,))]
assert dr7["7x-1"][0] == (109, 306, 13321) and dr7["7x-1"][1] == 176 and dr7["7x-1"][2] == []
assert dr9["9x+1"][0] == (47, 149, 557) and dr9["9x+1"][1] == 116 and dr9["9x+1"][2] == []
assert dr9["9x-1"][0] == (53, 168, 1411) and dr9["9x-1"][1] == 120 and dr9["9x-1"][2] == [(1, (1,))]

# Unbounded m = 10 [33..151]
prim10 = []
sub10 = []
f1_10 = 0
mb10 = (0, "")
bgt1_10 = 0
for a in range(33, 152, 2):
    am, apm, amm = a ** 10, (a + 1) ** 10, (a - 1) ** 10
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
            r = (Decimal(K) * ln2 / Decimal(10)).exp()
            b = max(1, int(Decimal(1) / (r - Decimal(a) if sf else Decimal(a) - r)) - 2)
            while ((a * b + sgn) ** 10 >= p2 * (b ** 10)) if sf else ((a * b + sgn) ** 10 <= p2 * (b ** 10)):
                b += 1
            if sf:
                assert (a * b + 1) ** 10 < p2 * (b ** 10) and (b == 1 or (a * (b - 1) + 1) ** 10 >= p2 * ((b - 1) ** 10))
            else:
                assert (a * b - 1) ** 10 > p2 * (b ** 10) and (b == 1 or (a * (b - 1) - 1) ** 10 <= p2 * ((b - 1) ** 10))
            if b > 1:
                sb = True
                sc = "+" if sgn > 0 else "-"
                if b > mb10[0]:
                    mb10 = (b, f"{a}x{sc}1 (K={K})")
                for x0 in range(1, b, 2):
                    x = x0
                    seen = []
                    tv = 0
                    for _ in range(10):
                        seen.append(x)
                        y = a * x + sgn
                        v = (y & -y).bit_length() - 1
                        tv += v
                        x = y >> v
                    if x == x0 and tv == K:
                        us = len(set(seen))
                        if us == 1:
                            f1_10 += 1
                        elif x0 == min(seen):
                            if us == 10:
                                prim10.append((a, sc, tuple(seen)))
                            else:
                                sub10.append((a, sc, us, tuple(seen[:us])))
            K += 1
        if sb:
            bgt1_10 += 1

assert prim10 == [] and sub10 == [] and mb10 == (171, "97x+1 (K=66)") and f1_10 == 5
print(f"  * Unbounded m=10 [33..151] (60 moduli, 120 signs; closes [5..151] = 74 moduli / 148 signs): max_B_min={mb10}, B>1={bgt1_10}, 0 non-{{1}} cycles! ({f1_10} {{1}})")


# =============================================================================
# [EJ3] [17,503..20,001] CENSUS (1,250 MODULI, 2,500 SIGNS, m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[EJ3] [17,503..20,001] CENSUS (1,250 MODULI, 2,500 SIGNS, m <= 5, x_0 <= 2,000)")
sw_17503 = []
bgt1_17503 = []
for a in range(17503, 20002, 2):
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
            bgt1_17503.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_17503.append((a, sgn, x0, st))
                        break

assert sw_17503 == [] and bgt1_17503 == [("18821x-1", 2), ("19483x+1", 2)]
print(f"  * [17,503..20,001] (1,250 moduli, 2,500 signs, B_min>1 count={len(bgt1_17503)}/2,500 {bgt1_17503}):")
print("    0/2,500 cycles (ZERO even {1}), closing 10,000 odd moduli = 20,000 signs [3..20,001]!")


# =============================================================================
# [EJ4] 3x+1 B_min LADDER (<= 9,616) & OPT K=15 vs K=16 AT C.K <= 8,950 & 9,615
# =============================================================================
print("\n[EJ4] 3x+1 B_min LADDER (<= 9,616) & OPT K=15 vs K=16 LEAF BUDGETS AT C.K <= 8,950 & 9,615")
bmax_seen = 0
mk_seen = 0
targets = {8286, 8950, 8951, 9615, 9616}
bmin_info = {}
for m in range(1, 9617):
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

for m in (8286, 8951, 9616):
    b0, rb, rk, k0 = bmin_info[m]
    print(f"  * k_crit = {m:4d} (K={k0:5d}): exact B_min(m) = {b0:,d} (running max = {rb:,d} at {rk})")

cur_surv = [1]
surv_by_K = {}
for K in range(1, 18):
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
for kb, B in [(8285, 4686582), (8950, 5541847), (9615, 6561321)]:
    curve = []
    for K in (15, 16, 17):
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
    print(f"  * 3x+1 C.K<={kb:4d} (B={B:,d}): OPT K={best[0]} (W={best[1]:,d}, leaves={best[2]:,d}) | K15..17={curve}")

assert budgets4[8950][0][0] == 16 and budgets4[9615][0][0] == 16

elapsed = time.time() - t0
print(f"\nALL REPORT EJ ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
