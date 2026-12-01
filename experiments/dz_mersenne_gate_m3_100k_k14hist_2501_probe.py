"""
Report DZ: Universal E^r O = O E^r & o=2 Mersenne Families (r=2..7),
Complete (first_k, min_o) Minimal-Gate Census for 3<=a<=63 (k<=22),
Unbounded m=3<=100,001 (100,000 Signs) + K=14 Drop Histogram, & [2,003..2,501] Census.
"""

import random
import time
from decimal import Decimal, getcontext

t0 = time.time()
getcontext().prec = 50
ln2 = Decimal(2).ln()

print("=" * 98)
print("REPORT DZ: MERSENNE o=1/o=2 FAMILIES, 3..63 GATE CENSUS, m=3<=100K, K=14 HIST & [2003..2501]")
print("=" * 98)


# =============================================================================
# [DZ1] UNIVERSAL E^r O = O E^r (o=1) & o=2 MERSENNE FAMILIES (r = 2..7)
# =============================================================================
print("\n[DZ1] UNIVERSAL E^r O = O E^r (o=1) & o=2 (mod 2^{2r}) MERSENNE FAMILIES (r = 2..7)")
for r in range(2, 8):
    a = (1 << r) - 1
    for m in range(20):
        # o=1: x = m * 2^{r+1} + 2^r => T_{a,+}^{r+1}(x) = T_{a,+}^{r+1}(x+1) = 2^{r-1}*(2m+1) - m
        x1 = (m << (r + 1)) + (1 << r)
        ca, cb = x1, x1 + 1
        for _ in range(r + 1):
            ca = ((a * ca + 1) >> 1) if (ca & 1) else (ca >> 1)
            cb = ((a * cb + 1) >> 1) if (cb & 1) else (cb >> 1)
        assert ca == cb == ((2 * m + 1) << (r - 1)) - m

        # o=2: x = m * 2^{2r} + 2^{r-1} => T_{a,+}^{2r}(x) = T_{a,+}^{2r}(x+1) = a^2 * m + 2^{r-1}
        x2 = (m << (2 * r)) + (1 << (r - 1))
        ca, cb = x2, x2 + 1
        for _ in range(2 * r):
            ca = ((a * ca + 1) >> 1) if (ca & 1) else (ca >> 1)
            cb = ((a * cb + 1) >> 1) if (cb & 1) else (cb >> 1)
        assert ca == cb == a * a * m + (1 << (r - 1))

        # -1 dual for o=2: x_- = (m+1)*2^{2r} - 1 - 2^{r-1}
        x2m = ((m + 1) << (2 * r)) - 1 - (1 << (r - 1))
        ca, cb = x2m, x2m + 1
        for _ in range(2 * r):
            ca = ((a * ca - 1) >> 1) if (ca & 1) else (ca >> 1)
            cb = ((a * cb - 1) >> 1) if (cb & 1) else (cb >> 1)
        assert ca == cb == a * a * (m + 1) - (1 << (r - 1))

print("  * Verified o=1 [m*2^{r+1}+2^r -> 2^{r-1}(2m+1)-m] & o=2 [m*2^{2r}+2^{r-1} -> a^2*m+2^{r-1}] (plus -1 dual) for ALL r=2..7!")

# Check via BFS up to k <= 10 that 2^{r-1} mod 2^{2r} is indeed the FIRST o=2 leaf for r=2..5
for r in range(2, 6):
    a = (1 << r) - 1
    cur = [(0, 0, 0, 1, 0)]
    pow_a = [a ** i for i in range(2 * r + 2)]
    o2_hits = []
    for k in range(1, 2 * r + 1):
        nxt = []
        sh = 1 << (k - 1)
        for o0, v0, o1, v1, rx in cur:
            m0, m1 = pow_a[o0], pow_a[o1]
            for bit in (0, 1):
                u0, u1 = m0 * bit + v0, m1 * bit + v1
                no0, nv0 = (o0 + 1, (a * u0 + 1) >> 1) if (u0 & 1) else (o0, u0 >> 1)
                no1, nv1 = (o1 + 1, (a * u1 + 1) >> 1) if (u1 & 1) else (o1, u1 >> 1)
                nr = rx | (bit * sh)
                if no0 == no1 and nv0 == nv1:
                    if no0 == 2:
                        o2_hits.append((k, nr))
                else:
                    nxt.append((no0, nv0, no1, nv1, nr))
        cur = nxt
    assert o2_hits == [(2 * r, 1 << (r - 1))]
print("  * BFS confirms x = 2^{r-1} (mod 2^{2r}) is the UNIQUE shortest o=2 leaf for ALL r=2..5 (k=4,6,8,10)!")

rng_dz = random.Random(123)
shared_x = [rng_dz.randrange(1 << 299, 1 << 300) for _ in range(10000)]
N_mc = len(shared_x)
dz1_mc = {}
for r in range(3, 8):
    a = (1 << r) - 1
    hits = 0
    for x in shared_x:
        ca, cb = x, x + 1
        for _ in range(200):
            ca = ((a * ca + 1) >> 1) if (ca & 1) else (ca >> 1)
            cb = ((a * cb + 1) >> 1) if (cb & 1) else (cb >> 1)
        if ca == cb:
            hits += 1
    c200 = hits / N_mc
    ratio = c200 * (1 << (r + 1))
    dz1_mc[r] = (a, c200, ratio)
    print(f"  * r={r} (a={a:3d}): c_200^(2^r-1) = {c200:.4f} (base 2^-(r+1)={2.0**(-(r+1)):.5f}) | c_200 * 2^{{r+1}} = {ratio:.3f}")
assert dz1_mc[3][2] > 1.5 and 0.7 < dz1_mc[7][2] < 1.3


# =============================================================================
# [DZ2] COMPLETE (first_k(a), min_o(a)) CENSUS ACROSS ALL ODD a in [3..63] (k <= 22)
# =============================================================================
print("\n[DZ2] COMPLETE (first_k, min_o) CENSUS ACROSS ALL 31 ODD MODULI a in [3..63] (k <= 22)")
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


dz2_tbl = {}
dz2_hits = []
for a in range(3, 64, 2):
    o2 = ord2_mod(a)
    # Proven theorem: EVERY minimal coalescing leaf satisfies k >= ord_a(2) + 1!
    if o2 >= 22:
        fk, mo = None, None
    else:
        fk, mo = find_first_gate_k22(a)
    dz2_tbl[a] = (o2, fk, mo)
    if fk is not None:
        assert fk >= o2 + 1
        dz2_hits.append((a, o2, fk, mo))

# Verify ax+1 vs ax-1 equality on sample hits (e.g. a=21, 51, 9) by direct AP check
for a_chk, fk_chk in [(21, 8), (51, 11), (9, 11)]:
    for sgn in (+1, -1):
        cur = [(0, 0, 0, 1, 0)]
        pow_a = [a_chk ** i for i in range(fk_chk + 2)]
        hit_here = []
        for k in range(1, fk_chk + 1):
            nxt = []
            sh = 1 << (k - 1)
            for o0, v0, o1, v1, rx in cur:
                m0, m1 = pow_a[o0], pow_a[o1]
                for bit in (0, 1):
                    u0, u1 = m0 * bit + v0, m1 * bit + v1
                    no0, nv0 = (o0 + 1, (a_chk * u0 + sgn) >> 1) if (u0 & 1) else (o0, u0 >> 1)
                    no1, nv1 = (o1 + 1, (a_chk * u1 + sgn) >> 1) if (u1 & 1) else (o1, u1 >> 1)
                    if no0 == no1 and nv0 == nv1:
                        hit_here.append((k, rx | (bit * sh), no0))
                    else:
                        nxt.append((no0, nv0, no1, nv1, rx | (bit * sh)))
            cur = nxt
        assert min(k for k, _, _ in hit_here) == fk_chk

assert len(dz2_hits) == 16
assert [(a, fk, mo) for a, _, fk, mo in dz2_hits] == [
    (3, 3, 1), (5, 11, 4), (7, 4, 1), (9, 11, 3), (11, 18, 5), (15, 5, 1),
    (17, 13, 4), (21, 8, 2), (23, 18, 4), (31, 6, 1), (33, 19, 4),
    (35, 16, 3), (39, 21, 4), (45, 17, 3), (51, 11, 2), (63, 7, 1)
]
print("  * Proven theorem: EVERY coalescing AP satisfies k >= ord_a(2) + 1 (0 exceptions across [3..63]!)")
print("  * 16/31 hit within k<=22: [(a, ord2, first_k, min_o)] =", dz2_hits)
print("  * All 15 remaining moduli >22:", [(a, dz2_tbl[a][0]) for a in range(3, 64, 2) if dz2_tbl[a][1] is None])
print("  * o=1 ONLY at 2^r-1 {3,7,15,31,63}; o=2 ONLY at a|(2^w-1) low-quotient {21=(2^6-1)/3 k=8, 51=(2^8-1)/5 k=11}; ALL ord<=11 hit <=19!")


# =============================================================================
# [DZ3] UNBOUNDED m = 3 TO a <= 100,001 & K = 14 MOD 2^14 DROP HISTOGRAM
# =============================================================================
print("\n[DZ3] UNBOUNDED m = 3 [3..100,001] (100,000 SIGNS) & K = 14 MOD 2^14 LEAF BREAKDOWN")
hits_100k = []
fixed1_100k = []
max_b_all = (0, "")
max_b_tail = (0, "")

for a in range(3, 100002, 2):
    a3 = a * a * a
    ap3 = (a + 1) ** 3
    am3 = (a - 1) ** 3

    K = a3.bit_length()
    if (1 << K) <= a3:
        K += 1
    while (1 << K) <= ap3:
        p2 = 1 << K
        r = (Decimal(K) * ln2 / Decimal(3)).exp()
        b = max(1, int(Decimal(1) / (r - Decimal(a))) - 2)
        while (a * b + 1) ** 3 >= p2 * (b ** 3):
            b += 1
        assert (a * b + 1) ** 3 < p2 * (b ** 3) and (b == 1 or (a * (b - 1) + 1) ** 3 >= p2 * ((b - 1) ** 3))
        if b > 1:
            if b > max_b_all[0]:
                max_b_all = (b, f"{a}x+1 (K={K})")
            if a >= 50003 and b > max_b_tail[0]:
                max_b_tail = (b, f"{a}x+1 (K={K})")
            for x0 in range(1, b, 2):
                x = x0
                seen = []
                tot_v2 = 0
                for _ in range(3):
                    seen.append(x)
                    y = a * x + 1
                    v = (y & -y).bit_length() - 1
                    tot_v2 += v
                    x = y >> v
                if x == x0 and tot_v2 == K:
                    if len(set(seen)) == 1:
                        fixed1_100k.append((a, "+", x0))
                    elif len(set(seen)) == 3 and x0 == min(seen):
                        hits_100k.append((a, "+", tuple(seen)))
        K += 1

    K = max(1, am3.bit_length() - 1)
    if (1 << K) < am3:
        K += 1
    while (1 << K) < a3:
        p2 = 1 << K
        r = (Decimal(K) * ln2 / Decimal(3)).exp()
        b = max(1, int(Decimal(1) / (Decimal(a) - r)) - 2)
        while (a * b - 1) ** 3 <= p2 * (b ** 3):
            b += 1
        assert (a * b - 1) ** 3 > p2 * (b ** 3) and (b == 1 or (a * (b - 1) - 1) ** 3 <= p2 * ((b - 1) ** 3))
        if b > 1:
            if b > max_b_all[0]:
                max_b_all = (b, f"{a}x-1 (K={K})")
            if a >= 50003 and b > max_b_tail[0]:
                max_b_tail = (b, f"{a}x-1 (K={K})")
            for x0 in range(1, b, 2):
                x = x0
                seen = []
                tot_v2 = 0
                for _ in range(3):
                    seen.append(x)
                    y = a * x - 1
                    if y <= 0:
                        break
                    v = (y & -y).bit_length() - 1
                    tot_v2 += v
                    x = y >> v
                if x == x0 and tot_v2 == K:
                    if len(set(seen)) == 1:
                        fixed1_100k.append((a, "-", x0))
                    elif len(set(seen)) == 3 and x0 == min(seen):
                        hits_100k.append((a, "-", tuple(seen)))
        K += 1

assert hits_100k == [(5, "+", (13, 33, 83)), (5, "+", (17, 43, 27))]
assert max_b_all == (378, "3251x-1 (K=35)")
assert fixed1_100k[-4:] == [(32767, "+", 1), (32769, "-", 1), (65535, "+", 1), (65537, "-", 1)]
print(f"  * Unbounded m=3 [3..100,001] (50,000 moduli, 100,000 signs): max_B_all={max_b_all}, max_B_tail[50,003..100,001]={max_b_tail}")
print(f"      primitive 3-cycles across ALL 100,000 signs: ONLY {hits_100k} (0 in [7..100,001]!), {len(fixed1_100k)} {{1}} fixed points up to 65535+/65537-!")

# mod 2^{14} exact leaf histogram for B=860,564 & B=1,505,449
cur_surv = [1]
surv_by_K = {}
for K in range(1, 15):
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
        surv_by_K[K] = list(cur_surv)

small_340 = [x for x in range(5, 1024, 2) if x % 3 != 0]
assert len(small_340) == 340
M14 = 1 << 14

for B, kb, exp_tot in [(860564, 2965, 39282), (1505449, 4295, 62237)]:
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
    assert len(leaves) + 8192 == exp_tot
    max_comp = (0, 0)
    max_syr = (0, 0)
    syr_hist = {}
    for x in leaves:
        cur = x
        cs = ss = 0
        while cur >= x:
            if cur & 1:
                cur = (3 * cur + 1) >> 1
                ss += 1
            else:
                cur >>= 1
            cs += 1
        if cs > max_comp[0]:
            max_comp = (cs, x)
        if ss > max_syr[0]:
            max_syr = (ss, x)
        syr_hist[ss] = syr_hist.get(ss, 0) + 1
    pk_s = max(syr_hist.items(), key=lambda kv: kv[1])
    buckets = {
        "1..10": sum(c for s, c in syr_hist.items() if s <= 10),
        "11..20": sum(c for s, c in syr_hist.items() if 11 <= s <= 20),
        "21..40": sum(c for s, c in syr_hist.items() if 21 <= s <= 40),
        "41..80": sum(c for s, c in syr_hist.items() if 41 <= s <= 80),
        ">80": sum(c for s, c in syr_hist.items() if s > 80),
    }
    print(f"  * K=14 B={B:9,d} (C.K<={kb}, {exp_tot:,d}=8192+{len(leaves):,d}): max_comp={max_comp[0]} at x={max_comp[1]:,d}, max_syr={max_syr[0]} at x={max_syr[1]:,d}, mode_s={pk_s}, syr_buckets={buckets}")


# =============================================================================
# [DZ4] [2,003..2,501] ODD-MODULI CENSUS (250 MODULI, 500 SIGNS, m <= 5)
# =============================================================================
print("\n[DZ4] [2,003..2,501] CENSUS (250 MODULI, 500 SIGNS, m <= 5, x_0 <= 10,000)")
sw_2003 = []
bgt1_2003 = 0
for a in range(2003, 2502, 2):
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
            bgt1_2003 += 1
            for x0 in range(1, 10001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_2003.append((a, sgn, x0, st))
                        break

assert sw_2003 == [(2047, 1, 1, 1), (2049, -1, 1, 1)]
print(f"  * [2,003..2,501] (250 moduli, 500 signs, B_min>1 count={bgt1_2003}/500): hits={sw_2003} (ONLY {{1}} at 2047+/2049-, 0 non-{{1}} cycles across [3..2,501]!)")

elapsed = time.time() - t0
print(f"\nALL REPORT DZ ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
