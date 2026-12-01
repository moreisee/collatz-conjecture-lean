#!/usr/bin/env python3
"""
Report EL:
  [EL1] Spectral Isomorphism Test Spec^*(2^K * 3^M * p) = Spec^*(Z/pZ) for
        (2^K*3^M, p) in {(16*3, 5), (16*3, 7), (16*9, 5)}, Exact P_5 Characteristic
        Polynomial (t - 15)(t^4 + 2t^3 - 120t^2 + 3375), & Power-Law Coalescence Survival
        S(r) = 1 - c_r across r in {200, 400, 800, 1600, 3200} (MC 1,500 x 3,500-bit).
  [EL2] Unbounded Elementary m = 11 [5..31] (14 moduli, 28 signs), m = 10 [253..501]
        (closing [5..501]), & Direct-Return 11x+-1 (k <= 100), 13..19x+-1 (k <= 60).
  [EL3] [25,003..30,001] Census (2,500 moduli, 5,000 signs, m <= 5, x_0 <= 2,000),
        closing 15,000 odd moduli = 30,000 signs [3..30,001].
  [EL4] 3x+1 Exact B_min Ladder (<= 13,000: 11,611 / 12,276 / 12,941) & OPT K=17 vs K=18
        at C.K <= 12,000 & C.K <= 13,000.
"""

import math
import random
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 140
ln2 = Decimal(2).ln()
log2_3 = Decimal(3).ln() / ln2

print("=" * 98)
print("REPORT EL: SPECTRAL ISOMORPHISM 2^K*3^M*p = Z/pZ, S(r) TAIL, m=10/11 & DR, 30K CENSUS, & K=17/18")
print("=" * 98)


# =============================================================================
# [EL1] SPECTRAL ISOMORPHISM, EXACT P_5 CHARPOLY, & S(r) SURVIVAL TAIL
# =============================================================================
print("\n[EL1] SPECTRAL ISOMORPHISM Spec^*(2^K*3^M*p) = Spec^*(Z/pZ), P_5 CHARPOLY, & S(r) TAIL")


def ord_mod(a, m):
    k = 1
    c = a % m
    while c != 1:
        c = (c * a) % m
        k += 1
    return k


def lcm(a, b):
    return a * b // math.gcd(a, b)


def build_zp_chain(p):
    L = ord_mod(2, p)
    inv2 = pow(2, -1, p)
    denom = 1.0 - (2.0 ** (-L))
    Pp = np.zeros((p, p), dtype=float)
    for x in range(p):
        y = (3 * x + 1) % p
        for v in range(1, L + 1):
            Pp[x, (y * pow(inv2, v, p)) % p] += (2.0 ** (-v)) / denom
    assert np.allclose(Pp.sum(axis=1), 1.0) and np.allclose(Pp.sum(axis=0), 1.0)
    return Pp


def build_joint_zp_chain(K, M, p):
    m2, m3 = 1 << K, 3 ** M
    odd2 = list(range(1, m2, 2))
    cop3 = [x for x in range(1, m3) if x % 3 != 0]
    c3 = len(cop3)
    c3_idx = {r: j for j, r in enumerate(cop3)}
    o2_idx = {r: j for j, r in enumerate(odd2)}
    n = len(odd2) * c3 * p
    P = np.zeros((n, n), dtype=float)
    inv2_3 = pow(2, -1, m3)
    inv2_p = pow(2, -1, p)
    L = lcm(ord_mod(2, m3), ord_mod(2, p))
    inv2_3p = [pow(inv2_3, t, m3) for t in range(K + L + 4)]
    inv2_pp = [pow(inv2_p, t, p) for t in range(K + L + 4)]
    stride2 = c3 * p
    for i2, r2 in enumerate(odd2):
        y2 = 3 * r2 + 1
        v = (y2 & -y2).bit_length() - 1
        if v < K:
            q2 = (y2 >> v) % (1 << (K - v))
            step2 = 1 << (K - v)
            w = 2.0 ** (-v)
            ny2s = [o2_idx[(q2 + j * step2) % m2] for j in range(1 << v)]
            for i3, r3 in enumerate(cop3):
                q3i = c3_idx[((3 * r3 + 1) * inv2_3p[v]) % m3]
                for rp in range(p):
                    i = i2 * stride2 + i3 * p + rp
                    qp = ((3 * rp + 1) * inv2_pp[v]) % p
                    for ny2i in ny2s:
                        P[i, ny2i * stride2 + q3i * p + qp] += w
        else:
            denom = 1.0 - (2.0 ** (-L))
            w_u = 1.0 / len(odd2)
            for i3, r3 in enumerate(cop3):
                y3 = (3 * r3 + 1) % m3
                for rp in range(p):
                    i = i2 * stride2 + i3 * p + rp
                    yp = (3 * rp + 1) % p
                    for t0_ in range(L):
                        wt = (2.0 ** (-(t0_ + 1))) / denom * w_u
                        q3i = c3_idx[(y3 * inv2_3p[K + t0_]) % m3]
                        qp = (yp * inv2_pp[K + t0_]) % p
                        for ny2i in range(len(odd2)):
                            P[i, ny2i * stride2 + q3i * p + qp] += wt
    assert np.allclose(P.sum(axis=1), 1.0)
    return P


# Exact integer Faddeev-LeVerrier verification for 15 * P_5
inv2_5 = pow(2, -1, 5)
P5_int = np.zeros((5, 5), dtype=int)
for x in range(5):
    y = (3 * x + 1) % 5
    for v, w in [(1, 8), (2, 4), (3, 2), (4, 1)]:
        P5_int[x, (y * pow(inv2_5, v, 5)) % 5] += w

# Compute exact traces Tr(A^k) for k=1..5 and exact charpoly via Newton identities
traces = []
Ak = np.eye(5, dtype=int)
for k in range(1, 6):
    Ak = Ak @ P5_int
    traces.append(int(np.trace(Ak)))
c_poly = [1]
for k in range(1, 6):
    ck = -sum(c_poly[j] * traces[k - 1 - j] for j in range(k)) // k
    c_poly.append(ck)
assert traces == [13, 469, 2647, 67861, 644293]
assert c_poly == [1, -13, -150, 1800, 3375, -50625]
# Verify exact factorization (t - 15)(t^4 + 2t^3 - 120t^2 + 3375)
q4 = [1, 2, -120, 0, 3375]
prod_check = [q4[0]] + [q4[i] - 15 * q4[i - 1] for i in range(1, 5)] + [-15 * q4[4]]
assert prod_check == c_poly
p5_roots = sorted([abs(z) for z in np.linalg.eigvals(P5_int / 15.0)], reverse=True)
print(f"  * Exact 15*P_5 traces (k=1..5)={traces}, charpoly=(t - 15)(t^4 + 2t^3 - 120t^2 + 3375)")
print(f"    |Spec(P_5)| = {[round(x, 6) for x in p5_roots]} (|lam2|={p5_roots[1]:.6f}, gap={1-p5_roots[1]:.6f})")

for K, M, p in [(4, 1, 5), (4, 1, 7), (4, 2, 5)]:
    Pp = build_zp_chain(p)
    ep = sorted((abs(z) for z in np.linalg.eigvals(Pp)), reverse=True)
    Pj = build_joint_zp_chain(K, M, p)
    ej = sorted((abs(z) for z in np.linalg.eigvals(Pj)), reverse=True)
    max_diff_top = max(abs(ej[i] - ep[i]) for i in range(p))
    max_rem = ej[p]
    assert max_diff_top < 1e-8 and max_rem < 1e-3
    print(
        f"  * Joint ({1<<K}*{3**M}, Z/{p}Z) N={Pj.shape[0]:3d}: top-{p} |lam| match Z/{p}Z to {max_diff_top:.2e}, "
        f"lam_{p+1}={max_rem:.2e} => Spec^* = Spec^*(Z/{p}Z) ({[round(x, 6) for x in ej[:4]]})"
    )

# Part B: Survival S(r) = 1 - c_r for a=3, d=1 up to r=3200 (MC 1,500 x 3,500-bit)
rng_el = random.Random(123)
xs_el = [rng_el.randrange(1 << 3499, 1 << 3500) for _ in range(1500)]
N_el = len(xs_el)
ks_el = (200, 400, 800, 1600, 3200)
c_el = {k: 0 for k in ks_el}
p16_el = {k: 0 for k in ks_el}
for x in xs_el:
    ca, cb = x, x + 1
    for step in range(1, 3201):
        ca = ((3 * ca + 1) >> 1) if (ca & 1) else (ca >> 1)
        cb = ((3 * cb + 1) >> 1) if (cb & 1) else (cb >> 1)
        if ca == cb:
            for k in ks_el:
                if k >= step:
                    c_el[k] += 1
                    p16_el[k] += 1
            break
        if step in p16_el and abs(ca - cb) <= 16:
            p16_el[step] += 1

S_vals = {k: round(1.0 - c_el[k] / N_el, 4) for k in ks_el}
res_16 = {k: round((p16_el[k] - c_el[k]) / N_el, 4) for k in ks_el}
oct_slopes = [round(math.log2(S_vals[ks_el[i + 1]] / S_vals[ks_el[i]]), 4) for i in range(len(ks_el) - 1)]
lx = np.log(np.array(ks_el, dtype=float))
ly = np.log(np.array([S_vals[k] for k in ks_el], dtype=float))
slope_pl, intercept_pl = np.polyfit(lx, ly, 1)
r2_pl = float(1.0 - np.sum((ly - (slope_pl * lx + intercept_pl)) ** 2) / np.sum((ly - np.mean(ly)) ** 2))
# Compare exponential vs power law fit
rx = np.array(ks_el, dtype=float)
s_e, i_e = np.polyfit(rx, ly, 1)
r2_exp = float(1.0 - np.sum((ly - (s_e * rx + i_e)) ** 2) / np.sum((ly - np.mean(ly)) ** 2))
assert r2_pl > 0.98 and r2_pl > r2_exp and oct_slopes[-1] < -0.35
print(f"  * a=3 d=1 Survival S(r)=1-c_r (r=200..3200, 1.5k x 3500-bit): {[S_vals[k] for k in ks_el]}")
print(f"    Octave slopes d(log2 S)/d(log2 r) = {oct_slopes} (approaching -1/2 random walk)")
print(f"    Power-law fit S(r)~C*r^{slope_pl:.4f} (R^2={r2_pl:.4f} vs exp R^2={r2_exp:.4f}); P(Delta<=16)-c_r={[res_16[k] for k in ks_el]}")


# =============================================================================
# [EL2] UNBOUNDED m = 11 [5..31], m = 10 [253..501], & DIRECT-RETURN 11..19
# =============================================================================
print("\n[EL2] UNBOUNDED m = 11 [5..31], m = 10 [253..501], & DIRECT-RETURN 11<=100, 13..19<=60")
for mv, rng_a, lbl_r, exp_mb in [
    (11, range(5, 32, 2), "m=11 [5..31] (14 moduli, 28 signs)", (44, "15x+1 (K=43)")),
    (10, range(253, 502, 2), "m=10 [253..501] (125 moduli, 250 signs; closes [5..501])", (6, "315x+1 (K=83)")),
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

dr_el = {}
for a, kr in [(11, 100), (13, 60), (15, 60), (17, 60), (19, 60)]:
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
        dr_el[lbl] = (pk, mb, cycs)
        print(f"  * DR {lbl:5s} (k<={kr:3d}): peak (k,K,B_max)={pk}, bits={mb:3d}, cycs={cycs}")

assert all(dr_el[k][2] == [(1, (1,))] for k in ("15x+1", "17x-1"))
assert all(dr_el[k][2] == [] for k in dr_el if k not in ("15x+1", "17x-1"))
assert max(v[1] for v in dr_el.values()) == 189


# =============================================================================
# [EL3] [25,003..30,001] CENSUS (2,500 MODULI, 5,000 SIGNS, m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[EL3] [25,003..30,001] CENSUS (2,500 MODULI, 5,000 SIGNS, m <= 5, x_0 <= 2,000)")
sw_25k = []
bgt1_25k = []
for a in range(25003, 30002, 2):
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
            bgt1_25k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_25k.append((a, sgn, x0, st))
                        break

assert sw_25k == [] and bgt1_25k == [("26007x+1", 2), ("27555x-1", 2), ("28527x-1", 2)]
print(f"  * [25,003..30,001] (2,500 moduli, 5,000 signs, B_min>1={len(bgt1_25k)}/5,000 {bgt1_25k}):")
print("    0/5,000 cycles (ZERO even {1}), closing 15,000 odd moduli = 30,000 signs [3..30,001]!")


# =============================================================================
# [EL4] 3x+1 B_min LADDER (<= 13,000) & OPT K=17 vs K=18 AT C.K <= 12,000 & 13,000
# =============================================================================
print("\n[EL4] 3x+1 B_min LADDER (<= 13,000) & OPT K=17 vs K=18 AT C.K <= 12,000 & 13,000")
bmax_seen = 0
mk_seen = 0
targets4 = {11611, 12000, 12276, 12941, 13000}
bmin4 = {}
for m in range(1, 13001):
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

for m in (11611, 12276, 12941):
    b0, rb, rk, k0 = bmin4[m]
    print(f"  * k_crit = {m:5d} (K={k0:5d}): exact B_min(m) = {b0:,d} (running max = {rb:,d} at {rk})")

cur_surv = [1]
surv_by_K = {}
for K in range(1, 20):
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
for kb, B in [(12000, bmin4[12000][1]), (13000, bmin4[13000][1])]:
    curve = []
    for K in (16, 17, 18, 19):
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
    print(f"  * 3x+1 C.K<={kb:5d} (B={B:,d}): OPT K={best[0]} (W={best[1]:,d}, leaves={best[2]:,d}) | K16..19={curve}")

assert budgets4[12000][0] == (17, 419461, 353925) and budgets4[13000][0] == (17, 637826, 572290)

elapsed = time.time() - t0
print(f"\nALL REPORT EL ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
