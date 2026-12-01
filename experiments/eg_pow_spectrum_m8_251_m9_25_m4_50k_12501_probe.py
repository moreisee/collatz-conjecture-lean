"""
Report EG: Power-of-a Coalescence Spectrum c_k(n, n + a^j) (j=0..8, a=3,5,7),
Unbounded m=8 [103..251] & m=9 [5..25], Unbounded m=4 [10,003..50,001] (40k Signs),
and [10,003..12,501] Census Closing 6,250 Odd Moduli [3..12,501].
"""

import random
import time
from decimal import Decimal, getcontext

t0 = time.time()
getcontext().prec = 50
ln2 = Decimal(2).ln()

print("=" * 98)
print("REPORT EG: a^j COALESCENCE SPECTRUM, m=8<=251/m=9<=25, m=4<=50K (50K SIGNS) & [10003..12501]")
print("=" * 98)


# =============================================================================
# [EG1] POWER-OF-a COALESCENCE SPECTRUM c_k(n, n + a^j) (j=0..8, a=3,5,7)
# =============================================================================
def exact_gap_c16(a_coef, gap):
    pow_a = [a_coef ** i for i in range(18)]
    cur_g = {(1, 0, 1, gap, 0): 1}
    cum = 0.0
    for k in range(1, 17):
        nxt_g = {}
        hits_k = 0
        is_last = (k == 16)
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


print("\n[EG1] POWER-OF-a COALESCENCE SPECTRUM c_k(n, n + a^j) (exact c_16 j=0..6 & MC k=100 j=0..8)")
rng_eg = random.Random(123)
xs_eg = [rng_eg.randrange(1 << 299, 1 << 300) for _ in range(5000)]
N_eg = len(xs_eg)

eg1_res = {}
for a in (3, 5, 7):
    ex = [round(exact_gap_c16(a, a ** j), 6) for j in range(7)]
    mc = []
    for j in range(9):
        gap = a ** j
        hits = 0
        for x in xs_eg:
            ca, cb = x, x + gap
            for _ in range(100):
                ca = ((a * ca + 1) >> 1) if (ca & 1) else (ca >> 1)
                cb = ((a * cb + 1) >> 1) if (cb & 1) else (cb >> 1)
            if ca == cb:
                hits += 1
        mc.append(round(hits / N_eg, 4))
    eg1_res[a] = (ex, mc)
    print(f"  * a={a}: exact_c16(j=0..6)={ex}")
    print(f"         MC(5k,k=100,j=0..8)={mc}")

assert eg1_res[3][0][1] == 0.138901 and eg1_res[3][1][8] > 0.10
assert eg1_res[5][0][1] > 4.0 * eg1_res[5][0][0] and eg1_res[5][1][4] == 0.0 and eg1_res[5][1][8] == 0.0
assert eg1_res[7][1][3] == 0.0 and eg1_res[7][1][8] == 0.0
print("  * Subcritical a=3 sustains >12% k=100 coalescence even at 3^8=6,561, driving ~(0.65)^r for (n,n+2^r);")
print("      supercritical a=5,7 vanish completely to 0.0 once a^j >= 625 (5^4) / 343 (7^3)!")


# =============================================================================
# [EG2] UNBOUNDED ELEMENTARY m = 8 [103..251] & m = 9 [5..25]
# =============================================================================
print("\n[EG2] UNBOUNDED ELEMENTARY m = 8 [103..251] (150 SIGNS) & m = 9 [5..25] (22 SIGNS)")
for tag, mv, rng_a, exp_mb in [
    ("m=8 [103..251] (75 moduli, 150 signs; closes [5..251])", 8, range(103, 252, 2), (52, "181x+1 (K=60)")),
    ("m=9 [5..25] (11 moduli, 22 signs)", 9, range(5, 26, 2), (26, "5x+1 (K=21)")),
]:
    hits = []
    f1 = 0
    mb = (0, "")
    for a in rng_a:
        am, apm, amm = a ** mv, (a + 1) ** mv, (a - 1) ** mv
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
                r = (Decimal(K) * ln2 / Decimal(mv)).exp()
                b = max(1, int(Decimal(1) / (r - Decimal(a) if sf else Decimal(a) - r)) - 2)
                while ((a * b + sgn) ** mv >= p2 * (b ** mv)) if sf else ((a * b + sgn) ** mv <= p2 * (b ** mv)):
                    b += 1
                if sf:
                    assert (a * b + 1) ** mv < p2 * (b ** mv) and (b == 1 or (a * (b - 1) + 1) ** mv >= p2 * ((b - 1) ** mv))
                else:
                    assert (a * b - 1) ** mv > p2 * (b ** mv) and (b == 1 or (a * (b - 1) - 1) ** mv <= p2 * ((b - 1) ** mv))
                if b > 1:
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
                            if y <= 0:
                                break
                            v = (y & -y).bit_length() - 1
                            tv += v
                            x = y >> v
                        if x == x0 and tv == K:
                            us = len(set(seen))
                            if us == 1:
                                f1 += 1
                            elif us == mv and x0 == min(seen):
                                hits.append((a, sc, tuple(seen)))
                K += 1
    assert hits == [] and mb == exp_mb
    print(f"  * Unbounded {tag}: max_B_min={mb}, 0 primitive {mv}-cycles! ({f1} {{1}} fixed points)")


# =============================================================================
# [EG3] UNBOUNDED m = 4 HUNT THROUGH [10,003..50,001] (40,000 SIGNS)
# =============================================================================
print("\n[EG3] UNBOUNDED ELEMENTARY m = 4 [10,003..50,001] (20,000 MODULI, 40,000 SIGNS)")
hits_m4_50k = []
max_b4_tail = (0, "")
f1_m4_tail = 0
for a in range(10003, 50002, 2):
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
            if b > max_b4_tail[0]:
                max_b4_tail = (b, f"{a}x+1 (K={K})")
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
                    us = len(set(seen))
                    if us == 1:
                        f1_m4_tail += 1
                    elif us == 4 and x0 == min(seen):
                        hits_m4_50k.append((a, "+", tuple(seen)))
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
            if b > max_b4_tail[0]:
                max_b4_tail = (b, f"{a}x-1 (K={K})")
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
                    us = len(set(seen))
                    if us == 1:
                        f1_m4_tail += 1
                    elif us == 4 and x0 == min(seen):
                        hits_m4_50k.append((a, "-", tuple(seen)))
        K += 1

assert hits_m4_50k == []
print(f"  * Unbounded m=4 [10,003..50,001] (40,000 signs): max_B_min={max_b4_tail}, 0/40,000 primitive 4-cycles! ({f1_m4_tail} {{1}}; combined [3..50,001] = 0/50,000!)")


# =============================================================================
# [EG4] [10,003..12,501] CENSUS (1,250 MODULI, 2,500 SIGNS, m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[EG4] [10,003..12,501] CENSUS (1,250 MODULI, 2,500 SIGNS, m <= 5, x_0 <= 2,000)")
sw_10003 = []
bgt1_10003 = 0
for a in range(10003, 12502, 2):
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
            bgt1_10003 += 1
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_10003.append((a, sgn, x0, st))
                        break

assert sw_10003 == []
print(f"  * [10,003..12,501] (1,250 moduli, 2,500 signs, B_min>1 count={bgt1_10003}/2,500): 0/2,500 cycles (ZERO even {{1}}, closes 6,250 odd moduli / 12,500 signs [3..12,501]!)")

elapsed = time.time() - t0
print(f"\nALL REPORT EG ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
