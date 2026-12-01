"""
Report EC: Sporadic o=2 Bridge Equation & [257..511] Census (k<=22 + o<=3 k<=24 + o=2 k<=32),
Unbounded m=5 [203..1,001] (800 Signs) & m=6 [21..101] (82 Signs),
Higher-Gap (n, n+2^r) Coalescence in 7x+1, 15x+1 vs 5x+1, & [4,003..5,001] Census.
"""

import random
import time
from decimal import Decimal, getcontext

t0 = time.time()
getcontext().prec = 50
ln2 = Decimal(2).ln()

print("=" * 98)
print("REPORT EC: o=2 BRIDGE EQ & [257..511], m=5<=1K & m=6<=101, GAP (n,n+2^r) & [4003..5001]")
print("=" * 98)


# =============================================================================
# [EC1] SPORADIC o = 2 BRIDGE EQUATION & CENSUS ACROSS [257..511]
# =============================================================================
def ord2_mod(a):
    e = 1
    p = 2 % a
    while p != 1:
        p = (p * 2) % a
        e += 1
    return e


def find_first_gate_k22(a_coef):
    max_k = 22
    pow_a = [a_coef ** i for i in range(max_k + 2)]
    cur_g = {(1, 0, 1, 1, 0): 0}
    best20 = best21 = best22 = None
    for k in range(1, 20):
        nxt_g = {}
        rem = max_k - k
        at_la = (k == 19)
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
                            if best20 is None or ho < best20:
                                best20 = ho
                            continue
                        do3 = nno0 - nno1
                        if abs(do3) > 2 or best20 is not None:
                            continue
                        s_o3 = step_o + (nno1 if do3 >= 0 else nno0)
                        if do3 <= 0:
                            p3 = pow_a[-do3]
                            mc0, mB, mc1, mD = 1, 0, p3, nnv1 - p3 * nnv0
                        else:
                            p3 = pow_a[do3]
                            mc0, mB, mc1, mD = p3, nnv0 - p3 * nnv1, 1, 0
                        ooo0, ooo1 = (do3, 0) if do3 > 0 else (0, -do3)
                        for b3 in (0, 1):
                            uuu0, uuu1 = mc0 * b3 + mB, mc1 * b3 + mD
                            nnno0 = ooo0 + (uuu0 & 1)
                            nnno1 = ooo1 + (uuu1 & 1)
                            nnnv0 = (a_coef * uuu0 + 1) >> 1 if (uuu0 & 1) else (uuu0 >> 1)
                            nnnv1 = (a_coef * uuu1 + 1) >> 1 if (uuu1 & 1) else (uuu1 >> 1)
                            if nnno0 == nnno1 and nnnv0 == nnnv1:
                                ho = s_o3 + nnno0
                                if best21 is None or ho < best21:
                                    best21 = ho
                            elif best21 is None:
                                do4 = nnno0 - nnno1
                                if do4 == 1 and (nnnv0 - a_coef * nnnv1 == 1):
                                    ho = s_o3 + nnno1 + 1
                                    if best22 is None or ho < best22:
                                        best22 = ho
                                elif do4 == -1 and (nnnv1 - a_coef * nnnv0 == 1):
                                    ho = s_o3 + nnno0 + 1
                                    if best22 is None or ho < best22:
                                        best22 = ho
                else:
                    cm = (nc0, nB, nc1, nD, do2)
                    old = nxt_g.get(cm)
                    if old is None or step_o < old:
                        nxt_g[cm] = step_o
        if hits_cur:
            return k, min(hits_cur)
        if at_la:
            if best20 is not None:
                return 20, best20
            if best21 is not None:
                return 21, best21
            if best22 is not None:
                return 22, best22
            return None, None
        cur_g = nxt_g
    return None, None


print("\n[EC1] SPORADIC o = 2 BRIDGE EQUATION & [257..511] CENSUS (128 MODULI, k<=22 / o<=3 k<=24 / o=2 k<=32)")
# Verify algebraic bridge equation q*2^{t'_2} + (2^{t_1} - 2^{t'_1}) = a where 2^w - 1 = q*a:
# 1) Unique q=3 solution with t'_2=1 among all a=(2^{2m}-1)/3: m=3 (a=21) ONLY! (85, 341 fail!)
assert 21 == 3 * 2 + 16 - 1
assert 51 == 5 * 4 + 32 - 1
assert 91 == 45 * 2 + 2 - 1
for m_test in range(4, 15):
    a_test = ((1 << (2 * m_test)) - 1) // 3
    rhs = (1 << (2 * m_test)) - 16
    assert (rhs // 3) & ((rhs // 3) - 1) != 0  # 2^{2m-4}-1 not 3*power of 2 for m >= 4!

# Check [257..511] full k<=22 (for ord <= 21), o<=3 k<=24, and o=2 k<=32
ec1_hits = []
ec1_o3 = []
ec1_o2 = []
ord_le21_cnt = 0
for a in range(257, 512, 2):
    o2 = ord2_mod(a)
    if o2 <= 21:
        ord_le21_cnt += 1
        fk, mo = find_first_gate_k22(a)
        if fk is not None:
            assert fk >= o2 + 1
            ec1_hits.append((a, o2, fk, mo))

    # Bounded o <= 3 up to k=24 & o <= 2 up to k=32
    pow_a = [a ** i for i in range(5)]
    cur3 = {(0, 0, 0, 1)}
    h3 = None
    for k in range(1, 25):
        nxt = set()
        for o0, v0, o1, v1 in cur3:
            m0, m1 = pow_a[o0], pow_a[o1]
            for bit in (0, 1):
                u0, u1 = m0 * bit + v0, m1 * bit + v1
                no0, nv0 = (o0 + 1, (a * u0 + 1) >> 1) if (u0 & 1) else (o0, u0 >> 1)
                no1, nv1 = (o1 + 1, (a * u1 + 1) >> 1) if (u1 & 1) else (o1, u1 >> 1)
                if no0 <= 3 and no1 <= 3:
                    if no0 == no1 and nv0 == nv1:
                        if h3 is None:
                            h3 = (a, o2, k, no0)
                    else:
                        nxt.add((no0, nv0, no1, nv1))
        if h3 is not None:
            break
        cur3 = nxt
    if h3 is not None:
        ec1_o3.append(h3)

    cur2 = {(0, 0, 0, 1)}
    h2 = None
    for k in range(1, 33):
        nxt = set()
        for o0, v0, o1, v1 in cur2:
            m0, m1 = pow_a[o0], pow_a[o1]
            for bit in (0, 1):
                u0, u1 = m0 * bit + v0, m1 * bit + v1
                no0, nv0 = (o0 + 1, (a * u0 + 1) >> 1) if (u0 & 1) else (o0, u0 >> 1)
                no1, nv1 = (o1 + 1, (a * u1 + 1) >> 1) if (u1 & 1) else (o1, u1 >> 1)
                if no0 <= 2 and no1 <= 2:
                    if no0 == no1 and nv0 == nv1:
                        if no0 == 2 and h2 is None:
                            h2 = (a, o2, k)
                    else:
                        nxt.add((no0, nv0, no1, nv1))
        if h2 is not None:
            break
        cur2 = nxt
    if h2 is not None:
        ec1_o2.append(h2)

assert ord_le21_cnt == 12
assert ec1_hits == [(511, 9, 10, 1)]
assert ec1_o3 == [(511, 9, 10, 1)] and ec1_o2 == [(511, 9, 18)]
print("  * Bridge eq: q*2^{t'_2} + (2^{t_1}-2^{t'_1}) = a (q=(2^w-1)/a); q=3,t'_2=1 forces 2^{2m-4}-1=3*2^k => m=3 (a=21) UNIQUE (85,341 fail!)")
print(f"  * [257..511] (128 moduli, 12 with ord<=21): k<=22 ONLY {ec1_hits}; o<=3 (k<=24) ONLY {ec1_o3}; o=2 (k<=32) ONLY {ec1_o2}!")


# =============================================================================
# [EC2] UNBOUNDED m = 5 [203..1,001] (800 SIGNS) & m = 6 [21..101] (82 SIGNS)
# =============================================================================
print("\n[EC2] UNBOUNDED m = 5 [203..1,001] (800 SIGNS) & UNBOUNDED m = 6 [21..101] (82 SIGNS)")
for tag, m_val, rng_a, exp_mb in [
    ("m=5 [203..1,001] (400 moduli, 800 signs)", 5, range(203, 1002, 2), (8, "223x-1 (K=39)")),
    ("m=6 [21..101] (41 moduli, 82 signs)", 6, range(21, 102, 2), (58, "57x+1 (K=35)")),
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
# [EC3] HIGHER-GAP (n, n + 2^r) COALESCENCE IN 7x+1, 15x+1 vs 5x+1
# =============================================================================
print("\n[EC3] HIGHER-GAP (n, n + d) (d = 1, 2, 4) COALESCENCE IN 7x+1, 15x+1 vs 5x+1")
rng_ec = random.Random(123)
xs_ec = [rng_ec.randrange(1 << 299, 1 << 300) for _ in range(5000)]

ec3_res = {}
for a_coef in (7, 15, 5):
    pow_a = [a_coef ** i for i in range(18)]
    ex_row = {}
    mc_row = {}
    for gap in (1, 2, 4):
        cur_g = {(1, 0, 1, gap, 0): 1}
        cum_g = 0.0
        for k in range(1, 17):
            nxt_g = {}
            hits_k = 0
            is_last = (k == 16)
            for (c0, B, c1, D, do), cnt in cur_g.items():
                o0, o1 = (do, 0) if do > 0 else (0, -do)
                for bit in (0, 1):
                    u0, u1 = c0 * bit + B, c1 * bit + D
                    no0, no1 = o0 + (u0 & 1), o1 + (u1 & 1)
                    nv0 = (a_coef * u0 + 1) >> 1 if (u0 & 1) else (u0 >> 1)
                    nv1 = (a_coef * u1 + 1) >> 1 if (u1 & 1) else (u1 >> 1)
                    if no0 == no1 and nv0 == nv1:
                        hits_k += cnt
                    elif not is_last:
                        do2 = no0 - no1
                        p = pow_a[abs(do2)]
                        cm = (1, 0, p, nv1 - p * nv0, do2) if do2 <= 0 else (p, nv0 - p * nv1, 1, 0, do2)
                        nxt_g[cm] = nxt_g.get(cm, 0) + cnt
            cum_g += hits_k * (2.0 ** (-k))
            cur_g = nxt_g
        ex_row[gap] = round(cum_g, 6)

        mc_hits = 0
        for x in xs_ec:
            ca, cb = x, x + gap
            for _ in range(100):
                ca = ((a_coef * ca + 1) >> 1) if (ca & 1) else (ca >> 1)
                cb = ((a_coef * cb + 1) >> 1) if (cb & 1) else (cb >> 1)
            if ca == cb:
                mc_hits += 1
        mc_row[gap] = round(mc_hits / len(xs_ec), 4)
    ec3_res[a_coef] = (ex_row, mc_row)
    print(f"  * {a_coef:2d}x+1: exact c_16={ex_row} | MC(5k,k=100)={mc_row}")

# Check 5x+1 shortest (n, n+2) AP explicitly (k=9, x=399 mod 512, o=3 beats (n,n+1)'s k=11!)
for q in range(4):
    ca, cb = 512 * q + 399, 512 * q + 401
    for _ in range(9):
        ca = ((5 * ca + 1) >> 1) if (ca & 1) else (ca >> 1)
        cb = ((5 * cb + 1) >> 1) if (cb & 1) else (cb >> 1)
    assert ca == cb
assert ec3_res[7][0][1] > ec3_res[7][0][2] > ec3_res[7][0][4]
assert ec3_res[15][0][1] > ec3_res[15][0][2] > ec3_res[15][0][4]
assert ec3_res[5][0][2] > 2.5 * ec3_res[5][0][1]
print("  * Cause: 7,15 rely on (n,n+1) E^r O=O E^r, so (n,n+2^s) drops ~2^-s via E^s reduction;")
print("      5x+1 (O,O) turns gap=2 into gap=5, yielding k=9 (x=399 mod 512, o=3) 2.58x above (n,n+1)!")


# =============================================================================
# [EC4] [4,003..5,001] CENSUS (500 MODULI, 1,000 SIGNS, m <= 5, x_0 <= 5,000)
# =============================================================================
print("\n[EC4] [4,003..5,001] CENSUS (500 MODULI, 1,000 SIGNS, m <= 5, x_0 <= 5,000)")
sw_4003 = []
bgt1_4003 = 0
for a in range(4003, 5002, 2):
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
            bgt1_4003 += 1
            for x0 in range(1, 5001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_4003.append((a, sgn, x0, st))
                        break

assert sw_4003 == [(4095, 1, 1, 1), (4097, -1, 1, 1)]
print(f"  * [4,003..5,001] (500 moduli, 1,000 signs, B_min>1 count={bgt1_4003}/1,000): ONLY {sw_4003} (4,095+/4,097- {{1}}, closes 5,000 sign-cases [3..5,001]!)")

elapsed = time.time() - t0
print(f"\nALL REPORT EC ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
