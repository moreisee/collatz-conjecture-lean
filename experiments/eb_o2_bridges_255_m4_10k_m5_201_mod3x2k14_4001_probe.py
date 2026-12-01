"""
Report EB: Complete o=2 Coalescence Bridge Classification & [3..255] (k<=20) Audit,
Unbounded m=4<=10,001 (10k Signs) & m=5<=201, Joint mod 3 x 2^14 Filter (1.88M, 2.31M, 4.9M),
and [3,003..4,001] Census Closing 2,000 Odd Moduli [3..4,001].
"""

import time
from decimal import Decimal, getcontext

t0 = time.time()
getcontext().prec = 50
ln2 = Decimal(2).ln()

print("=" * 98)
print("REPORT EB: o=2 BRIDGES & [3..255], m=4<=10K & m=5<=201, mod 3x2^14 FILTER & [3003..4001]")
print("=" * 98)


# =============================================================================
# [EB1] COMPLETE [3..255] (k <= 20) AUDIT & o = 2 COALESCENCE BRIDGES (k <= 32)
# =============================================================================
def ord2_mod(a):
    e = 1
    p = 2 % a
    while p != 1:
        p = (p * 2) % a
        e += 1
    return e


def find_first_gate_k20(a_coef):
    max_k = 20
    pow_a = [a_coef ** i for i in range(max_k + 2)]
    cur_g = {(1, 0, 1, 1, 0): 0}
    best19 = best20 = None
    for k in range(1, 19):
        nxt_g = {}
        rem = max_k - k
        at_la = (k == 18)
        hits_cur = []
        for (c0, B, c1, D, do), base_o in cur_g.items():
            o0, o1 = (do, 0) if do > 0 else (0, -do)
            for bit in (0, 1):
                u0, u1 = c0 * bit + B, c1 * bit + D
                no0 = o0 + (u0 & 1)
                no1 = o1 + (u1 & 1)
                nv0 = (a_coef * u0 + 1) >> 1 if (u0 & 1) else (u0 >> 1)
                nv1 = (a_coef * u1 + 1) >> 1 if (u1 & 1) else (u1 >> 1)
                if no0 == no1 and nv0 == nv1:
                    hits_cur.append(base_o + no0)
                    continue
                do2 = no0 - no1
                if abs(do2) > rem:
                    continue
                step_o = base_o + (no1 if do2 >= 0 else no0)
                if do2 <= 0:
                    p = pow_a[-do2]
                    nc0, nB, nc1, nD = 1, 0, p, nv1 - p * nv0
                else:
                    p = pow_a[do2]
                    nc0, nB, nc1, nD = p, nv0 - p * nv1, 1, 0
                if at_la:
                    oo0, oo1 = (do2, 0) if do2 > 0 else (0, -do2)
                    for b2 in (0, 1):
                        uu0, uu1 = nc0 * b2 + nB, nc1 * b2 + nD
                        nno0 = oo0 + (uu0 & 1)
                        nno1 = oo1 + (uu1 & 1)
                        nnv0 = (a_coef * uu0 + 1) >> 1 if (uu0 & 1) else (uu0 >> 1)
                        nnv1 = (a_coef * uu1 + 1) >> 1 if (uu1 & 1) else (uu1 >> 1)
                        if nno0 == nno1 and nnv0 == nnv1:
                            ho = step_o + nno0
                            if best19 is None or ho < best19:
                                best19 = ho
                        elif best19 is None:
                            do3 = nno0 - nno1
                            if do3 == 1 and (nnv0 - a_coef * nnv1 == 1):
                                ho = step_o + nno1 + 1
                                if best20 is None or ho < best20:
                                    best20 = ho
                            elif do3 == -1 and (nnv1 - a_coef * nnv0 == 1):
                                ho = step_o + nno0 + 1
                                if best20 is None or ho < best20:
                                    best20 = ho
                else:
                    cm = (nc0, nB, nc1, nD, do2)
                    old = nxt_g.get(cm)
                    if old is None or step_o < old:
                        nxt_g[cm] = step_o
        if hits_cur:
            return k, min(hits_cur)
        if at_la:
            if best19 is not None:
                return 19, best19
            if best20 is not None:
                return 20, best20
            return None, None
        cur_g = nxt_g
    return None, None


print("\n[EB1] ALL 127 ODD MODULI [3..255] (k <= 20) AUDIT & COMPLETE o = 2 CLASSIFICATION (k <= 32)")
eb1_hits = []
cand_39 = 0
for a in range(3, 256, 2):
    o2 = ord2_mod(a)
    if o2 <= 19:
        cand_39 += 1
        fk, mo = find_first_gate_k20(a)
        if fk is not None:
            assert fk >= o2 + 1
            eb1_hits.append((a, o2, fk, mo))

assert cand_39 == 39 and len(eb1_hits) == 18
assert eb1_hits == [
    (3, 2, 3, 1), (5, 4, 11, 4), (7, 3, 4, 1), (9, 6, 11, 3), (11, 10, 18, 5),
    (15, 4, 5, 1), (17, 8, 13, 4), (21, 6, 8, 2), (23, 11, 18, 4), (31, 5, 6, 1),
    (33, 10, 19, 4), (35, 12, 16, 3), (45, 12, 17, 3), (51, 8, 11, 2), (63, 6, 7, 1),
    (91, 12, 14, 2), (127, 7, 8, 1), (255, 8, 9, 1)
]

# Classify ALL o=2 coalescence gates up to k<=32 across [3..255]
o2_all = []
for a in range(3, 256, 2):
    cur = {(0, 0, 0, 1)}
    pow_a = [a ** i for i in range(4)]
    o2_k = None
    for k in range(1, 33):
        nxt = set()
        for o0, v0, o1, v1 in cur:
            m0, m1 = pow_a[o0], pow_a[o1]
            for bit in (0, 1):
                u0, u1 = m0 * bit + v0, m1 * bit + v1
                no0, nv0 = (o0 + 1, (a * u0 + 1) >> 1) if (u0 & 1) else (o0, u0 >> 1)
                no1, nv1 = (o1 + 1, (a * u1 + 1) >> 1) if (u1 & 1) else (o1, u1 >> 1)
                if no0 <= 2 and no1 <= 2:
                    if no0 == no1 and nv0 == nv1:
                        if no0 == 2 and o2_k is None:
                            o2_k = k
                    else:
                        nxt.add((no0, nv0, no1, nv1))
        if o2_k is not None:
            break
        cur = nxt
    if o2_k is not None:
        o2_all.append((a, ord2_mod(a), o2_k))

assert o2_all == [
    (3, 2, 4), (7, 3, 6), (15, 4, 8), (21, 6, 8), (31, 5, 10),
    (51, 8, 11), (63, 6, 12), (91, 12, 14), (127, 7, 14), (255, 8, 16)
]
# Verify exact o=2 identities for 21, 51, 91 and explain why 5 (5^2+5+2=32 -> t1=0!), 85, 219 miss!
assert 21 * ((1 << 4) - 1) + ((1 << 7) - 2) == 21 ** 2
assert 51 * ((1 << 5) - 1) + ((1 << 10) - 4) == 51 ** 2
assert 91 * ((1 << 1) - 1) + ((1 << 13) - 2) == 91 ** 2 and 91 * 91 - 91 + 2 == (1 << 13)
print(f"  * [3..255] (127 moduli, 39 with ord<=19, k<=20): 0 violations of k>=ord+1; 18/127 hit <=20 (ONLY +255 at k=9, o=1 in [131..255]!)")
print(f"  * ALL o=2 hits (k<=32) across [3..255]: {o2_all}")
print("      - Infinite Mersenne family (7): (2^r-1, k=2r) for r=2..8 {3,7,15,31,63,127,255}")
print("      - ONLY 3 sporadic non-Mersenne o=2 bridges (a=5, 85, 219 ALL have 0 o=2 hits k<=32!):")
print("          21=(2^6-1)/3 (k=8, 21*(2^4-1)+(2^7-2)=21^2) | 51=(2^8-1)/5 (k=11, 51*(2^5-1)+(2^10-4)=51^2) | 91 (k=14, Ramanujan-Nagell 91^2-91+2=2^13!)")


# =============================================================================
# [EB2] UNBOUNDED m = 4 [3..10,001] (10,000 SIGNS) & m = 5 [3..201] (200 SIGNS)
# =============================================================================
print("\n[EB2] UNBOUNDED m = 4 [3..10,001] (10,000 SIGNS) & UNBOUNDED m = 5 [3..201] (200 SIGNS)")
hits_m4_10k = []
max_b4_10k = (0, "")
cnt_f1_4 = 0
for a in range(3, 10002, 2):
    a4, ap4, am4 = a ** 4, (a + 1) ** 4, (a - 1) ** 4
    K = a4.bit_length()
    if (1 << K) <= a4:
        K += 1
    while (1 << K) <= ap4:
        p2 = 1 << K
        r = (Decimal(K) * ln2 / Decimal(4)).exp()
        b = max(1, int(Decimal(1) / (r - Decimal(a))) - 2)
        while (a * b + 1) ** 4 >= p2 * (b ** 4):
            b += 1
        assert (a * b + 1) ** 4 < p2 * (b ** 4) and (b == 1 or (a * (b - 1) + 1) ** 4 >= p2 * ((b - 1) ** 4))
        if b > 1:
            if b > max_b4_10k[0]:
                max_b4_10k = (b, f"{a}x+1 (K={K})")
            for x0 in range(1, b, 2):
                x = x0
                seen = []
                tv = 0
                for _ in range(4):
                    seen.append(x)
                    y = a * x + 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    x = y >> v
                if x == x0 and tv == K:
                    if len(set(seen)) == 1:
                        cnt_f1_4 += 1
                    elif len(set(seen)) == 4 and x0 == min(seen):
                        hits_m4_10k.append((a, "+", tuple(seen)))
        K += 1

    K = max(1, am4.bit_length() - 1)
    if (1 << K) < am4:
        K += 1
    while (1 << K) < a4:
        p2 = 1 << K
        r = (Decimal(K) * ln2 / Decimal(4)).exp()
        b = max(1, int(Decimal(1) / (Decimal(a) - r)) - 2)
        while (a * b - 1) ** 4 <= p2 * (b ** 4):
            b += 1
        assert (a * b - 1) ** 4 > p2 * (b ** 4) and (b == 1 or (a * (b - 1) - 1) ** 4 <= p2 * ((b - 1) ** 4))
        if b > 1:
            if b > max_b4_10k[0]:
                max_b4_10k = (b, f"{a}x-1 (K={K})")
            for x0 in range(1, b, 2):
                x = x0
                seen = []
                tv = 0
                for _ in range(4):
                    seen.append(x)
                    y = a * x - 1
                    if y <= 0:
                        break
                    v = (y & -y).bit_length() - 1
                    tv += v
                    x = y >> v
                if x == x0 and tv == K:
                    if len(set(seen)) == 1:
                        cnt_f1_4 += 1
                    elif len(set(seen)) == 4 and x0 == min(seen):
                        hits_m4_10k.append((a, "-", tuple(seen)))
        K += 1

assert hits_m4_10k == [] and max_b4_10k == (131, "4871x-1 (K=49)")
print(f"  * Unbounded m=4 [3..10,001] (5,000 moduli, 10,000 signs): max_B_min={max_b4_10k}, 0/10,000 primitive 4-cycles! ({cnt_f1_4} {{1}} fixed points)")

hits_m5_201 = []
max_b5_201 = (0, "")
for a in range(3, 202, 2):
    a5, ap5, am5 = a ** 5, (a + 1) ** 5, (a - 1) ** 5
    K = a5.bit_length()
    if (1 << K) <= a5:
        K += 1
    while (1 << K) <= ap5:
        p2 = 1 << K
        r = (Decimal(K) * ln2 / Decimal(5)).exp()
        b = max(1, int(Decimal(1) / (r - Decimal(a))) - 2)
        while (a * b + 1) ** 5 >= p2 * (b ** 5):
            b += 1
        assert (a * b + 1) ** 5 < p2 * (b ** 5) and (b == 1 or (a * (b - 1) + 1) ** 5 >= p2 * ((b - 1) ** 5))
        if b > 1:
            if b > max_b5_201[0]:
                max_b5_201 = (b, f"{a}x+1 (K={K})")
            for x0 in range(1, b, 2):
                x = x0
                seen = []
                tv = 0
                for _ in range(5):
                    seen.append(x)
                    y = a * x + 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    x = y >> v
                if x == x0 and tv == K and len(set(seen)) == 5 and x0 == min(seen):
                    hits_m5_201.append((a, "+", tuple(seen)))
        K += 1
    K = max(1, am5.bit_length() - 1)
    if (1 << K) < am5:
        K += 1
    while (1 << K) < a5:
        p2 = 1 << K
        r = (Decimal(K) * ln2 / Decimal(5)).exp()
        b = max(1, int(Decimal(1) / (Decimal(a) - r)) - 2)
        while (a * b - 1) ** 5 <= p2 * (b ** 5):
            b += 1
        assert (a * b - 1) ** 5 > p2 * (b ** 5) and (b == 1 or (a * (b - 1) - 1) ** 5 <= p2 * ((b - 1) ** 5))
        if b > 1:
            if b > max_b5_201[0]:
                max_b5_201 = (b, f"{a}x-1 (K={K})")
            for x0 in range(1, b, 2):
                x = x0
                seen = []
                tv = 0
                for _ in range(5):
                    seen.append(x)
                    y = a * x - 1
                    if y <= 0:
                        break
                    v = (y & -y).bit_length() - 1
                    tv += v
                    x = y >> v
                if x == x0 and tv == K and len(set(seen)) == 5 and x0 == min(seen):
                    hits_m5_201.append((a, "-", tuple(seen)))
        K += 1

assert hits_m5_201 == [] and max_b5_201 == (171, "97x+1 (K=33)")
print(f"  * Unbounded m=5 [3..201] (100 moduli, 200 signs, x_0 in N): max_B_min={max_b5_201}, 0/200 primitive 5-cycles!")


# =============================================================================
# [EB3] STOPPING-TIME CDF & JOINT mod 3 x 2^{14} FILTER (1.88M, 2.31M, 4.9M)
# =============================================================================
print("\n[EB3] STOPPING-TIME CDF (K=8..18) & JOINT mod 3 x 2^14 FILTER (1.88M, 2.31M, 4.9M)")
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
    surv_by_K[K] = list(cur_surv)

cdf_odd = [(K, round(1.0 - len(surv_by_K[K]) / (1 << (K - 1)), 5)) for K in range(8, 19)]
mod3_r14 = {0: 0, 1: 0, 2: 0}
for r in surv_by_K[14]:
    mod3_r14[r % 3] += 1
assert mod3_r14 == {0: 284, 1: 300, 2: 291}
print(f"  * Odd-integer fast-drop CDF P(drop <= K) K=8..18: {cdf_odd}")
print(f"  * surv_3(2^14) (875 classes) mod 3 split: {mod3_r14} (since 2^14=1 mod 3, j mod 3 uniformly mixes!)")

small_340 = [x for x in range(5, 1024, 2) if x % 3 != 0]
M14 = 1 << 14
for B, tag in [(1883432, "4960"), (2307463, "5625"), (4900000, "4.9M (<=8285)")]:
    leaves = list(small_340)
    for kk in range(10, 14):
        off = 1 << kk
        for rr in surv_by_K[kk]:
            v = rr + off
            if v <= B and (v % 3 != 0):
                leaves.append(v)
    for r in surv_by_K[14]:
        if r > B:
            continue
        for j in range(1, (B - r) // M14 + 1):
            x = r + j * M14
            if x % 3 != 0:
                leaves.append(x)
    c1 = c2 = s1 = s2 = m1 = m2 = 0
    for x in leaves:
        cur = x
        ss = 0
        while cur >= x:
            if cur & 1:
                cur = (3 * cur + 1) >> 1
                ss += 1
            else:
                cur >>= 1
        if x % 3 == 1:
            c1 += 1
            s1 += ss
            if ss > m1:
                m1 = ss
        else:
            c2 += 1
            s2 += ss
            if ss > m2:
                m2 = ss
    curve = []
    for K in range(13, 19):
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
        curve.append((K, mask_work + exact_q1 + sm))
    opt = min(curve, key=lambda t: t[1])
    if B == 4900000:
        assert opt == (15, 177329)
    print(f"  * B={B:9,d} ({tag:13s}): leaves={len(leaves):6,d} | 1mod3(n={c1:5,d}, mean={s1/c1:.3f}, max={m1}) vs 2mod3(n={c2:5,d}, mean={s2/c2:.3f}, max={m2}) | OPT={opt}")


# =============================================================================
# [EB4] [3,003..4,001] CENSUS (500 MODULI, 1,000 SIGNS, m <= 5, x_0 <= 5,000)
# =============================================================================
print("\n[EB4] [3,003..4,001] CENSUS (500 MODULI, 1,000 SIGNS, m <= 5, x_0 <= 5,000)")
sw_3003 = []
bgt1_3003 = 0
for a in range(3003, 4002, 2):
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
            bgt1_3003 += 1
            for x0 in range(1, 5001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_3003.append((a, sgn, x0, st))
                        break

assert sw_3003 == []
print(f"  * [3,003..4,001] (500 moduli, 1,000 signs, B_min>1 count={bgt1_3003}/1,000): 0/1,000 cycles (ZERO even {{1}}, closes 2,000 odd moduli [3..4,001]!)")

elapsed = time.time() - t0
print(f"\nALL REPORT EB ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
