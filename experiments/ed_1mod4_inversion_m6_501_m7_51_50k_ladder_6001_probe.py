"""
Report ED: Non-Mersenne a = 1 mod 4 (n,n+2) Coalescence Inversion Test (a=3..17, 4 gaps),
Unbounded m=6 [3..501] (500 Signs) & m=7 [5..51] (48 Signs),
3x+1 Barrier Ladder Through C.K<=50,000 & (mod 2^{14..16} x mod 9) Breakdown,
and [5,003..6,001] Census Closing 3,000 Odd Moduli [3..6,001].
"""

import random
import time
from decimal import Decimal, getcontext

t0 = time.time()
getcontext().prec = 60
ln2 = Decimal(2).ln()
ln3 = Decimal(3).ln()
log2_3 = ln3 / ln2

print("=" * 98)
print("REPORT ED: 1mod4 INVERSION TEST, m=6<=501 & m=7<=51, 50K LADDER / mod9 & [5003..6001]")
print("=" * 98)


# =============================================================================
# [ED1] (n, n+1), (n, n+2), (n, n+4), (2m+1, 2m+3) ACROSS a in {3..17}
# =============================================================================
def exact_gap_ck(a_coef, gap, K):
    pow_a = [a_coef ** i for i in range(K + 2)]
    cur_g = {(1, 0, 1, gap, 0): 1}
    cum = 0.0
    for k in range(1, K + 1):
        nxt_g = {}
        hits_k = 0
        is_last = (k == K)
        for (c0, B, c1, D, do), cnt in cur_g.items():
            o0, o1 = (do, 0) if do > 0 else (0, -do)
            for bit in (0, 1):
                u0, u1 = c0 * bit + B, c1 * bit + D
                no0 = o0 + (u0 & 1)
                no1 = o1 + (u1 & 1)
                nv0 = (a_coef * u0 + 1) >> 1 if (u0 & 1) else (u0 >> 1)
                nv1 = (a_coef * u1 + 1) >> 1 if (u1 & 1) else (u1 >> 1)
                if no0 == no1 and nv0 == nv1:
                    hits_k += cnt
                elif not is_last:
                    do2 = no0 - no1
                    p = pow_a[abs(do2)]
                    cm = (1, 0, p, nv1 - p * nv0, do2) if do2 <= 0 else (p, nv0 - p * nv1, 1, 0, do2)
                    nxt_g[cm] = nxt_g.get(cm, 0) + cnt
        cum += hits_k * (2.0 ** (-k))
        cur_g = nxt_g
    return cum


print("\n[ED1] COALESCENCE COMPARISON (n,n+1) vs (n,n+2) vs (n,n+4) vs (2m+1,2m+3) ACROSS a=3..17")
rng_ed = random.Random(123)
xs_odd = [rng_ed.randrange(1 << 299, 1 << 300) | 1 for _ in range(2000)]
xs_ev = [rng_ed.randrange(1 << 299, 1 << 300) & ~1 for _ in range(2000)]
xs_all = xs_odd + xs_ev
N_all = len(xs_all)

ed1_tbl = {}
for a in [3, 5, 7, 9, 11, 13, 15, 17]:
    c1 = exact_gap_ck(a, 1, 16)
    c1_15 = exact_gap_ck(a, 1, 15)
    c2 = exact_gap_ck(a, 2, 16)
    c4 = exact_gap_ck(a, 4, 16)
    c2m = exact_gap_ck(a, a, 15)  # Exact identity: T_a(2m+1, 2m+3) = (q', q'+a)
    assert abs(c2m - (2.0 * c2 - c1_15)) < 1e-12

    m1 = m2 = m4 = m2m = 0
    for x in xs_all:
        ca, cb = x, x + 1
        for _ in range(100):
            ca = ((a * ca + 1) >> 1) if (ca & 1) else (ca >> 1)
            cb = ((a * cb + 1) >> 1) if (cb & 1) else (cb >> 1)
        if ca == cb:
            m1 += 1
        ca, cb = x, x + 2
        for _ in range(100):
            ca = ((a * ca + 1) >> 1) if (ca & 1) else (ca >> 1)
            cb = ((a * cb + 1) >> 1) if (cb & 1) else (cb >> 1)
        if ca == cb:
            m2 += 1
            if x & 1:
                m2m += 1
        ca, cb = x, x + 4
        for _ in range(100):
            ca = ((a * ca + 1) >> 1) if (ca & 1) else (ca >> 1)
            cb = ((a * cb + 1) >> 1) if (cb & 1) else (cb >> 1)
        if ca == cb:
            m4 += 1
    ed1_tbl[a] = ((c1, c2, c4, c2m), (m1 / N_all, m2 / N_all, m4 / N_all, m2m / len(xs_odd)))
    print(f"  * a={a:2d} ({a%4}mod4): ex16=(g1:{c1:.5f}, g2:{c2:.5f}, g4:{c4:.5f}, 2m+1:{c2m:.5f}) | MC100=(g1:{m1/N_all:.4f}, g2:{m2/N_all:.4f}, g4:{m4/N_all:.4f}, 2m+1:{m2m/2000:.4f})")

assert ed1_tbl[5][0][3] > 4.0 * ed1_tbl[5][0][0]  # 5x+1 (2m+1,2m+3) > 4x (n,n+1)
assert ed1_tbl[11][0][3] > ed1_tbl[11][0][0]       # 11x+1 also inverts at k<=16
assert ed1_tbl[9][0][0] > ed1_tbl[9][0][1] > ed1_tbl[9][0][3]    # 9x+1 (1 mod 4) does NOT invert!
assert ed1_tbl[17][0][0] > ed1_tbl[17][0][1] > ed1_tbl[17][0][3] # 17x+1 (1 mod 4) does NOT invert!
print("  * Conclusion: a = 1 mod 4 alone does NOT invert (9,17 do not!); inversion occurs iff k_min(gap=a)+1 < k_min(gap=1) (5x+1 & 11x+1!)")


# =============================================================================
# [ED2] UNBOUNDED m = 6 [3..501] (500 SIGNS) & m = 7 [5..51] (48 SIGNS)
# =============================================================================
print("\n[ED2] UNBOUNDED ELEMENTARY m = 6 [3..501] (500 SIGNS) & m = 7 [5..51] (48 SIGNS)")
for tag, m_val, rng_a, exp_mb in [
    ("m=6 [3..501] (250 moduli, 500 signs)", 6, range(3, 502, 2), (58, "57x+1 (K=35)")),
    ("m=7 [5..51] (24 moduli, 48 signs)", 7, range(5, 52, 2), (119, "39x+1 (K=37)")),
]:
    hits = []
    f1 = 0
    mb = (0, "")
    for a in rng_a:
        am, apm, amm = a ** m_val, (a + 1) ** m_val, (a - 1) ** m_val
        for sgn, lo, hi, k0, sf in [
            (+1, am, apm, am.bit_length(), True),
            (-1, amm, am, max(1, amm.bit_length() - 1), False),
        ]:
            K = k0
            if sf and (1 << K) <= lo:
                K += 1
            if not sf and (1 << K) < lo:
                K += 1
            while ((1 << K) <= hi) if sf else ((1 << K) < hi):
                p2 = 1 << K
                r = (Decimal(K) * ln2 / Decimal(m_val)).exp()
                b = max(1, int(Decimal(1) / (r - Decimal(a) if sf else Decimal(a) - r)) - 2)
                while ((a * b + sgn) ** m_val >= p2 * (b ** m_val)) if sf else ((a * b + sgn) ** m_val <= p2 * (b ** m_val)):
                    b += 1
                if sf:
                    assert (a * b + 1) ** m_val < p2 * (b ** m_val) and (b == 1 or (a * (b - 1) + 1) ** m_val >= p2 * ((b - 1) ** m_val))
                else:
                    assert (a * b - 1) ** m_val > p2 * (b ** m_val) and (b == 1 or (a * (b - 1) - 1) ** m_val <= p2 * ((b - 1) ** m_val))
                if b > 1:
                    sc = "+" if sgn > 0 else "-"
                    if b > mb[0]:
                        mb = (b, f"{a}x{sc}1 (K={K})")
                    for x0 in range(1, b, 2):
                        x = x0
                        seen = []
                        tv = 0
                        for _ in range(m_val):
                            seen.append(x)
                            y = a * x + sgn
                            if y <= 0:
                                break
                            v = (y & -y).bit_length() - 1
                            tv += v
                            x = y >> v
                        if x == x0 and tv == K:
                            us = len(set(seen))
                            if us == 1:
                                f1 += 1
                            elif us == m_val and x0 == min(seen):
                                hits.append((a, sc, tuple(seen)))
                K += 1
    assert hits == [] and mb == exp_mb
    print(f"  * Unbounded {tag}: max_B_min={mb}, 0 primitive {m_val}-cycles! ({f1} {{1}} fixed points)")


# =============================================================================
# [ED3] 3x+1 BARRIER LADDER TO C.K <= 50,000 & (mod 2^{14..16} x mod 9)
# =============================================================================
print("\n[ED3] 3x + 1 BARRIER LADDER THROUGH C.K <= 50,000 & (mod 2^{14..16} x mod 9) BREAKDOWN")
recs_50k = []
best_p = 0
for m in range(1, 50001):
    k0 = int(Decimal(m) * log2_3) + 1
    # Rigorous prefilter: r0 - 3 = 3(e^u - 1) > 3u => b0 <= int(m / (3 * (k0*ln2 - m*ln3))) + 2
    gap_ln = Decimal(k0) * ln2 - Decimal(m) * ln3
    b_ub = int(Decimal(m) / (Decimal(3) * gap_ln)) + 3
    if b_ub > best_p:
        r0 = (Decimal(k0) * ln2 / Decimal(m)).exp()
        b0 = max(1, int(Decimal(1) / (r0 - Decimal(3))) - 1)
        if b0 >= best_p - 1:
            p2 = 1 << k0
            b0 = max(1, b0 - 2)
            while (3 * b0 + 1) ** m >= p2 * (b0 ** m):
                b0 += 1
            assert (3 * b0 + 1) ** m < p2 * (b0 ** m) and (b0 == 1 or (3 * (b0 - 1) + 1) ** m >= p2 * ((b0 - 1) ** m))
        if b0 > best_p:
            best_p = b0
            recs_50k.append((m, k0, b0))

assert len(recs_50k) == 35 and recs_50k[-2:] == [(15601, 24727, 285817587), (47468, 75235, 1447682233)]
print(f"  * 35-step ladder (1 <= C.K <= 50,000): m=15,601 (285,817,587) holds across [15,601..47,467]; next convergent jump at m=47,468 (K=75,235, B=1,447,682,233)!")

cur_surv = [1]
surv14 = None
for K in range(1, 17):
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
    if K == 14:
        surv14 = list(cur_surv)
    if K >= 14:
        m9 = {mm: 0 for mm in range(9)}
        for r in cur_surv:
            m9[r % 9] += 1
        non3 = sum(v for kk, v in m9.items() if kk % 3 != 0)
        print(f"  * K={K} ({len(cur_surv):4d} surv): mod9={m9} | 3nmid={non3}/{len(cur_surv)} ({non3/len(cur_surv):.4f})")

# Also check mean Syracuse drop steps per class in {1,2,4,5,7,8} mod 9 at B=1,883,432 (C.K<=4,960)
B_m9 = 1883432
M14 = 1 << 14
sums9 = {c: 0 for c in (1, 2, 4, 5, 7, 8)}
cnts9 = {c: 0 for c in (1, 2, 4, 5, 7, 8)}
for r in surv14:
    for j in range(1, (B_m9 - r) // M14 + 1):
        x = r + j * M14
        rm9 = x % 9
        if rm9 % 3 != 0:
            cur = x
            ss = 0
            while cur >= x:
                if cur & 1:
                    cur = (3 * cur + 1) >> 1
                    ss += 1
                else:
                    cur >>= 1
            sums9[rm9] += ss
            cnts9[rm9] += 1
means9 = {c: round(sums9[c] / cnts9[c], 3) for c in (1, 2, 4, 5, 7, 8)}
print(f"  * B=1,883,432 mod 9 leaf Syracuse drop means: {means9}")


# =============================================================================
# [ED4] [5,003..6,001] CENSUS (500 MODULI, 1,000 SIGNS, m <= 5, x_0 <= 5,000)
# =============================================================================
print("\n[ED4] [5,003..6,001] CENSUS (500 MODULI, 1,000 SIGNS, m <= 5, x_0 <= 5,000)")
sw_5003 = []
bgt1_5003 = 0
for a in range(5003, 6002, 2):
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
            bgt1_5003 += 1
            for x0 in range(1, 5001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_5003.append((a, sgn, x0, st))
                        break

assert sw_5003 == []
print(f"  * [5,003..6,001] (500 moduli, 1,000 signs, B_min>1 count={bgt1_5003}/1,000): 0/1,000 cycles (ZERO even {{1}}, closes 3,000 odd moduli [3..6,001]!)")

elapsed = time.time() - t0
print(f"\nALL REPORT ED ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
