#!/usr/bin/env python3
"""
Report EK:
  [EK1] Rank-1 Nilpotency on (Z/2^K Z)^x x (Z/a^M Z)^x (3x+1 & 5x+1, M=3 exact mod 27 Fractions / 262143)
        vs Prime-to-6 Moduli p in {5, 7, 11, 13, 25, 35} (Positive |lambda_2| & Uniform Stationary Law).
  [EK2] Deep a=3 Coalescence Horizon out to r = 2,000 (MC 2,000 x 2,000-bit) for
        d in {1, 3^10=59049, 65537, 2^20-1=1048575} (c_r, med/p90 T_coal, P(Delta_2000 <= 16)).
  [EK3] [20,003..25,001] Census (2,500 moduli, 5,000 signs, m <= 5, x_0 <= 2,000; closes 25,000 signs)
        + Direct-Return 7x+-1 (k <= 200) & 9x+-1 (k <= 100) + Unbounded m=10 [153..251] (closes [5..251]).
  [EK4] 3x+1 Exact B_min Ladder (<= 11,000) & OPT K=16 vs K=17 (mod 2^16 vs 2^17) at C.K <= 10,000 & 11,000.
"""

import random
import time
from decimal import Decimal, getcontext
from fractions import Fraction
import numpy as np

t0 = time.time()
getcontext().prec = 140
ln2 = Decimal(2).ln()
log2_3 = Decimal(3).ln() / ln2

print("=" * 98)
print("REPORT EK: RANK-1 NILPOTENCY VS Z/pZ GAPS, r=2000 COALESCENCE, DR 7<=200/9<=100, 25K CENSUS & K=17")
print("=" * 98)


# =============================================================================
# [EK1] RANK-1 NILPOTENCY ON (Z/2^K Z)^x x (Z/a^M Z)^x VS PRIME-TO-6 Z/pZ
# =============================================================================
print("\n[EK1] RANK-1 NILPOTENCY (2^K * a^M) VS POSITIVE |lambda_2| ON PRIME-TO-6 (Z/pZ)")


def syr_nilpotent_chain(a, K, M):
    m2, ma = 1 << K, a ** M
    odd2 = list(range(1, m2, 2))
    copa = [x for x in range(1, ma) if x % a != 0]
    states = [(r2, ra) for r2 in odd2 for ra in copa]
    idx = {s: i for i, s in enumerate(states)}
    n = len(states)
    P = np.zeros((n, n), dtype=float)
    inv2 = pow(2, -1, ma)
    L = 1
    c = 2 % ma
    while c != 1:
        c = (c * 2) % ma
        L += 1
    inv2_pows = [pow(inv2, t, ma) for t in range(K + L + 4)]
    for r2, ra in states:
        i = idx[(r2, ra)]
        y2 = a * r2 + 1
        ya = (a * ra + 1) % ma
        v = (y2 & -y2).bit_length() - 1
        if v < K:
            q2 = (y2 >> v) % (1 << (K - v))
            qa = (ya * inv2_pows[v]) % ma
            step2 = 1 << (K - v)
            w = 2.0 ** (-v)
            for j in range(1 << v):
                P[i, idx[((q2 + j * step2) % m2, qa)]] += w
        else:
            denom = 1.0 - (2.0 ** (-L))
            w_u = 1.0 / len(odd2)
            for t0_ in range(L):
                wt = (2.0 ** (-(t0_ + 1))) / denom
                qa = (ya * inv2_pows[K + t0_]) % ma
                for ny2 in odd2:
                    P[i, idx[(ny2, qa)]] += wt * w_u
    assert np.allclose(P.sum(axis=1), 1.0)
    vals, vecs = np.linalg.eig(P.T)
    lam2_num = sorted((abs(v) for v in vals), reverse=True)[1]
    k1 = int(np.argmin(np.abs(vals - 1.0)))
    pi = np.real(vecs[:, k1])
    pi /= pi.sum()
    Pk = np.eye(n)
    t_mix = None
    for t in range(1, K + M + 5):
        Pk = Pk @ P
        if 0.5 * float(np.max(np.abs(Pk - pi[None, :]).sum(axis=1))) < 1e-12:
            t_mix = t
            break
    return n, t_mix, lam2_num, float(pi.min() * n), float(pi.max() * n)


for K, M in [(4, 1), (4, 2), (5, 2), (4, 3)]:
    n, tm, l2, pmin, pmax = syr_nilpotent_chain(3, K, M)
    assert tm == K + M - 1 and l2 < 1e-2
    print(f"  * 3x+1 (K={K}, M={M}) N={n:3d}: exact t_mix={tm} (=K+M-1), exact |lam2|=0 (num={l2:.2e}), pi*N in [{pmin:.4f}, {pmax:.4f}] ({pmax/pmin:.2f}x)")

# Exact Fraction stationary distribution for 3x+1 mod 27 (M = 3)
denom27 = (1 << 18) - 1  # 262,143 = 2^{ord_27(2)} - 1
inv2_27 = pow(2, -1, 27)
cop27 = [x for x in range(1, 27) if x % 3 != 0]
P3_frac = {r: {} for r in cop27}
for r in cop27:
    y = (3 * r + 1) % 27
    for v in range(1, 19):
        wt = Fraction(1 << (18 - v), denom27)
        q = (y * pow(inv2_27, v, 27)) % 27
        P3_frac[r][q] = P3_frac[r].get(q, Fraction(0)) + wt

pi27 = {1: Fraction(1)}
for _ in range(3):
    nxt_d = {}
    for r, w in pi27.items():
        for q, tr in P3_frac[r].items():
            nxt_d[q] = nxt_d.get(q, Fraction(0)) + w * tr
    pi27 = nxt_d

# Verify exact stationarity under P3_frac
pi27_check = {}
for r, w in pi27.items():
    for q, tr in P3_frac[r].items():
        pi27_check[q] = pi27_check.get(q, Fraction(0)) + w * tr
assert pi27_check == pi27 and sum(pi27.values()) == 1
numer_27 = {r: (pi27[r] * denom27).numerator for r in cop27}
assert all((pi27[r] * denom27).denominator == 1 for r in cop27)
assert numer_27[25] == 1598 and numer_27[26] == 46570
print(f"  * Exact mod 27 pi_3 * {denom27}: {numer_27}")
print(f"    Extreme bias: min=25 mod 27 ({numer_27[25]}/{denom27}={numer_27[25]/denom27:.5f}) vs max=26 mod 27 ({numer_27[26]}/{denom27}={numer_27[26]/denom27:.5f}, {46570/1598:.2f}x)")

for K, M in [(4, 1), (5, 1), (4, 2)]:
    n, tm, l2, pmin, pmax = syr_nilpotent_chain(5, K, M)
    assert tm == K + M - 1 and l2 < 1e-2
    print(f"  * 5x+1 (K={K}, M={M}) N={n:3d}: exact t_mix={tm} (=K+M-1), exact |lam2|=0 (num={l2:.2e}), pi*N in [{pmin:.4f}, {pmax:.4f}] ({pmax/pmin:.1f}x)")

zp_res = {}
for p in (5, 7, 11, 13, 25, 35):
    L = 1
    c = 2 % p
    while c != 1:
        c = (c * 2) % p
        L += 1
    inv2 = pow(2, -1, p)
    denom = 1.0 - (2.0 ** (-L))
    Pp = np.zeros((p, p), dtype=float)
    for x in range(p):
        y = (3 * x + 1) % p
        for v in range(1, L + 1):
            Pp[x, (y * pow(inv2, v, p)) % p] += (2.0 ** (-v)) / denom
    assert np.allclose(Pp.sum(axis=1), 1.0) and np.allclose(Pp.sum(axis=0), 1.0)
    lam2_p = sorted((abs(z) for z in np.linalg.eigvals(Pp)), reverse=True)[1]
    zp_res[p] = (L, lam2_p, 1.0 - lam2_p)
    print(f"  * 3x+1 mod {p:2d} (gcd(p,6)=1, ord_p(2)={L:2d}): doubly-stochastic uniform pi=1/{p:2d}, |lam2|={lam2_p:.6f}, gap={1.0-lam2_p:.6f}")

assert zp_res[5][1] > 0.70 and zp_res[7][1] > 0.52 and abs(zp_res[25][1] - zp_res[5][1]) < 1e-10 and abs(zp_res[35][1] - zp_res[5][1]) < 1e-10


# =============================================================================
# [EK2] DEEP a=3 COALESCENCE HORIZON (r = 2,000, MC 2,000 x 2,000-bit)
# =============================================================================
print("\n[EK2] DEEP a=3 COALESCENCE HORIZON OUT TO r = 2,000 (MC 2,000 x 2,000-bit)")
rng_ek = random.Random(123)
xs_ek = [rng_ek.randrange(1 << 1999, 1 << 2000) for _ in range(2000)]
N_ek = len(xs_ek)
ks_ek = (500, 1000, 1500, 2000)

ek2_res = {}
for d in (1, 3 ** 10, 65537, (1 << 20) - 1):
    cnt = {k: 0 for k in ks_ek}
    ts = []
    p16 = 0
    for x in xs_ek:
        ca, cb = x, x + d
        coaled = False
        for step in range(1, 2001):
            ca = ((3 * ca + 1) >> 1) if (ca & 1) else (ca >> 1)
            cb = ((3 * cb + 1) >> 1) if (cb & 1) else (cb >> 1)
            if ca == cb:
                ts.append(step)
                for k in ks_ek:
                    if k >= step:
                        cnt[k] += 1
                p16 += 1
                coaled = True
                break
        if (not coaled) and abs(ca - cb) <= 16:
            p16 += 1
    ts.sort()
    uncond_ts = ts + [2001] * (N_ek - len(ts))
    uncond_med = uncond_ts[N_ek // 2]
    cond_med = ts[len(ts) // 2]
    cond_p90 = ts[int(0.9 * (len(ts) - 1))]
    rates = {k: round(cnt[k] / N_ek, 4) for k in ks_ek}
    p16_rate = round(p16 / N_ek, 4)
    ek2_res[d] = (rates, uncond_med, cond_med, cond_p90, p16_rate)
    print(
        f"  * a=3 d={d:7d}: c_r={[rates[k] for k in ks_ek]} | uncond_med_T={uncond_med:3d} "
        f"(cond med={cond_med:3d}, p90={cond_p90:4d}), P(Delta_2000<=16)={p16_rate:.4f}"
    )

assert ek2_res[1][0][2000] > 0.78 and ek2_res[59049][0][2000] > 0.60
assert ek2_res[65537][0][2000] > 0.58 and ek2_res[(1 << 20) - 1][0][2000] > 0.57
assert ek2_res[(1 << 20) - 1][1] <= 2000


# =============================================================================
# [EK3] [20,003..25,001] CENSUS (2,500 MODULI, 5,000 SIGNS) + DR 7<=200/9<=100 + m=10<=251
# =============================================================================
print("\n[EK3] [20,003..25,001] (5,000 SIGNS), DR 7x+-1 (k<=200) / 9x+-1 (k<=100), & m=10 [153..251]")
sw_20k = []
bgt1_20k = []
for a in range(20003, 25002, 2):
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
            bgt1_20k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_20k.append((a, sgn, x0, st))
                        break

assert sw_20k == [] and bgt1_20k == [("20643x-1", 3), ("21619x-1", 6), ("23171x-1", 2), ("24833x+1", 2)]
print(f"  * [20,003..25,001] (2,500 moduli, 5,000 signs, B_min>1={len(bgt1_20k)}/5,000 {bgt1_20k}):")
print("    0/5,000 cycles (ZERO even {1}), closing 12,500 odd moduli = 25,000 signs [3..25,001]!")

for a, kr in [(7, 200), (9, 100)]:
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
        if lbl in ("7x+1", "9x-1"):
            assert cycs == [(1, (1,))]
        else:
            assert cycs == []
        print(f"  * Direct-Return {lbl:5s} (1 <= C.K <= {kr:3d}): peak (k,K,B_max)={pk}, max_bits={mb}, cycs={cycs}")

prim10 = []
sub10 = []
f1_10 = 0
mb10 = (0, "")
bgt1_10 = 0
for a in range(153, 252, 2):
    am, apm, amm = a ** 10, (a + 1) ** 10, (a - 1) ** 10
    for sgn, lo, hi, k0, sf in [
        (+1, am, apm, am.bit_length(), True),
        (-1, amm, am, max(1, amm.bit_length() - 1), False),
    ]:
        K = k0 + (1 if (sf and (1 << k0) <= lo) or (not sf and (1 << k0) < lo) else 0)
        sb = False
        while ((1 << K) <= hi) if sf else ((1 << K) < hi):
            p2 = 1 << K
            r = (Decimal(K) * ln2 / Decimal(10)).exp()
            b = max(1, int(Decimal(1) / (r - Decimal(a) if sf else Decimal(a) - r)) - 2)
            while ((a * b + sgn) ** 10 >= p2 * (b ** 10)) if sf else ((a * b + sgn) ** 10 <= p2 * (b ** 10)):
                b += 1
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
                            (prim10 if us == 10 else sub10).append((a, sc, us, tuple(seen[:us])))
            K += 1
        if sb:
            bgt1_10 += 1

assert prim10 == [] and sub10 == [(181, "+", 2, (27, 611)), (181, "+", 2, (35, 99))] and mb10 == (52, "181x+1 (K=75)")
print(f"  * Unbounded m=10 [153..251] (50 moduli, 100 signs; closes [5..251] = 124 moduli / 248 signs): max_B_min={mb10}, B>1={bgt1_10}, 0 primitive 10-cycles! (sub=181+ {{27,611}}/{{35,99}}, {f1_10} {{1}})")


# =============================================================================
# [EK4] 3x+1 B_min LADDER (<= 11,000) & OPT K=16 vs K=17 AT C.K <= 10,000 & 11,000
# =============================================================================
print("\n[EK4] 3x+1 B_min LADDER (<= 11,000) & OPT K=16 vs K=17 AT C.K <= 10,000 & 11,000")
bmax_seen = 0
mk_seen = 0
targets4 = {9616, 10000, 10281, 10946, 11000}
bmin4 = {}
for m in range(1, 11001):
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

for m in (9616, 10281, 10946):
    b0, rb, rk, k0 = bmin4[m]
    print(f"  * k_crit = {m:5d} (K={k0:5d}): exact B_min(m) = {b0:,d} (running max = {rb:,d} at {rk})")

cur_surv = [1]
surv_by_K = {}
for K in range(1, 19):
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
for kb, B in [(10000, bmin4[10000][1]), (11000, bmin4[11000][1])]:
    curve = []
    for K in (15, 16, 17, 18):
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
    print(f"  * 3x+1 C.K<={kb:5d} (B={B:,d}): OPT K={best[0]} (W={best[1]:,d}, leaves={best[2]:,d}) | K15..18={curve}")

assert budgets4[10000][0][0] == 16 and budgets4[11000][0][0] == 17

elapsed = time.time() - t0
print(f"\nALL REPORT EK ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
