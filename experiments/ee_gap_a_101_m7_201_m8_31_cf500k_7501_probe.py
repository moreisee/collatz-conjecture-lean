"""
Report EE: Exact (n,n+2) Decomposition & Gap-a Inversion Census Across [3..101] (k<=18),
Unbounded m=7 [3..201] (200 Signs) & m=8 [5..31] (28 Signs),
Exact Continued-Fraction Convergent Barrier Table for 3x+1 (1<=C.K<=500,000),
and [6,003..7,501] Census Closing 3,750 Odd Moduli [3..7,501].
"""

import time
from decimal import Decimal, getcontext

t0 = time.time()
getcontext().prec = 100
ln2 = Decimal(2).ln()
ln3 = Decimal(3).ln()
log2_3 = ln3 / ln2

print("=" * 98)
print("REPORT EE: (n,n+2) DECOMP & [3..101] INVERSIONS, m=7<=201 & m=8<=31, CF<=500K & [6003..7501]")
print("=" * 98)


# =============================================================================
# [EE1] (n, n+2) DECOMPOSITION & GAP-a INVERSION CENSUS [3..101] (k <= 18)
# =============================================================================
def ord2_mod(a):
    e = 1
    p = 2 % a
    while p != 1:
        p = (p * 2) % a
        e += 1
    return e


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


def first_gate_gap(a_coef, gap, max_k):
    pow_a = [a_coef ** i for i in range(max_k + 2)]
    cur_g = {(1, 0, 1, gap, 0): 0}
    for k in range(1, max_k + 1):
        nxt_g = {}
        rem = max_k - k
        is_last = (k == max_k)
        hits = []
        for (c0, B, c1, D, do), base_o in cur_g.items():
            o0, o1 = (do, 0) if do > 0 else (0, -do)
            for bit in (0, 1):
                u0, u1 = c0 * bit + B, c1 * bit + D
                no0 = o0 + (u0 & 1)
                no1 = o1 + (u1 & 1)
                nv0 = (a_coef * u0 + 1) >> 1 if (u0 & 1) else (u0 >> 1)
                nv1 = (a_coef * u1 + 1) >> 1 if (u1 & 1) else (u1 >> 1)
                if no0 == no1 and nv0 == nv1:
                    hits.append(base_o + no0)
                elif not is_last:
                    do2 = no0 - no1
                    if abs(do2) <= rem:
                        p = pow_a[abs(do2)]
                        cm = (1, 0, p, nv1 - p * nv0, do2) if do2 <= 0 else (p, nv0 - p * nv1, 1, 0, do2)
                        step_o = base_o + (no1 if do2 >= 0 else no0)
                        old = nxt_g.get(cm)
                        if old is None or step_o < old:
                            nxt_g[cm] = step_o
        if hits:
            return k, min(hits)
        cur_g = nxt_g
    return None, None


def find_shortest_gap_witness(a_coef, gap, target_k):
    cur = [(0, 0, 0, gap, 0)]
    pow_a = [a_coef ** i for i in range(target_k + 2)]
    for k in range(1, target_k + 1):
        nxt = []
        sh = 1 << (k - 1)
        hits = []
        for o0, v0, o1, v1, r in cur:
            m0, m1 = pow_a[o0], pow_a[o1]
            for bit in (0, 1):
                u0, u1 = m0 * bit + v0, m1 * bit + v1
                no0, nv0 = (o0 + 1, (a_coef * u0 + 1) >> 1) if (u0 & 1) else (o0, u0 >> 1)
                no1, nv1 = (o1 + 1, (a_coef * u1 + 1) >> 1) if (u1 & 1) else (o1, u1 >> 1)
                nr = r | (bit * sh)
                if no0 == no1 and nv0 == nv1:
                    hits.append((k, nr, no0))
                else:
                    nxt.append((no0, nv0, no1, nv1, nr))
        if hits:
            return hits[0]
        cur = nxt
    return None


print("\n[EE1] EXACT (n,n+2) DECOMPOSITION & GAP-a INVERSION CENSUS [3..101] (k <= 18)")
for a in [3, 5, 7, 9, 11, 13, 15, 17]:
    c2_16 = exact_gap_ck(a, 2, 16)
    c1_15 = exact_gap_ck(a, 1, 15)
    ca_15 = exact_gap_ck(a, a, 15)
    assert abs(c2_16 - 0.5 * (c1_15 + ca_15)) < 1e-12
print("  * Verified c_16(n,n+2) == (c_15(n,n+1) + c_15(n,n+a))/2 identically (<1e-12) across ALL a in {3..17}!")

ee1_invs = []
ee1_gap_a = []
for a in range(3, 102, 2):
    o2 = ord2_mod(a)
    if o2 <= 16:
        k1, mo1 = first_gate_gap(a, 1, 18)
        ka, moa = first_gate_gap(a, a, 17)
        if ka is not None:
            assert ka >= o2 + 1  # Same ord_a(2)+1 theorem holds for gap=a!
            ee1_gap_a.append((a, o2, ka, moa, k1))
            if k1 is None or (ka + 1 < k1):
                w = find_shortest_gap_witness(a, a, ka)
                w2 = find_shortest_gap_witness(a, 2, ka + 1)
                ee1_invs.append((a, o2, k1, ka + 1, moa, w, w2))

assert [(row[0], row[2], row[3], row[4]) for row in ee1_invs] == [(5, 11, 9, 2), (11, 18, 15, 3)]
print(f"  * ALL a in [3..101] with k_min(gap=a) <= 17: {[(a, f'k_a={ka}', f'o_a={moa}', f'k_1={k1}') for a, _, ka, moa, k1 in ee1_gap_a]}")
for a, o2, k1, kp, moa, w_a, w_2 in ee1_invs:
    print(f"      INVERSION a={a:2d} (ord={o2}): gap=a k={kp-1} (gap=2 k={kp}) < gap=1 k={k1} | gap=a witness={w_a[1]} (mod {1<<w_a[0]}) | gap=2 witness={w_2[1]} (mod {1<<w_2[0]})")


# =============================================================================
# [EE2] UNBOUNDED ELEMENTARY m = 7 [3..201] & m = 8 [5..31]
# =============================================================================
print("\n[EE2] UNBOUNDED ELEMENTARY m = 7 [3..201] (200 SIGNS) & m = 8 [5..31] (28 SIGNS)")
for tag, mv, rng_a, exp_hits, exp_mb in [
    ("m=7 [3..201] (100 moduli, 200 signs)", 7, range(3, 202, 2), [(3, "-", (17, 25, 37, 55, 41, 61, 91))], (342, "105x+1 (K=47)")),
    ("m=8 [5..31] (14 moduli, 28 signs)", 8, range(5, 32, 2), [], (37, "19x+1 (K=34)")),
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
    assert hits == exp_hits and mb == exp_mb
    print(f"  * Unbounded {tag}: max_B_min={mb}, hits={hits} ({f1} {{1}} fixed points; [5..201] m=7 & [5..31] m=8 100% EMPTY!)")


# =============================================================================
# [EE3] CONTINUED-FRACTION BARRIER TABLE FOR 3x + 1 (1 <= C.K <= 500,000)
# =============================================================================
print("\n[EE3] EXACT CONTINUED-FRACTION BARRIER LADDER FOR 3x + 1 (1 <= C.K <= 500,000)")
SHIFT = 100
MASK = (1 << SHIFT) - 1
L_INT = int(log2_3 * (1 << SHIFT))
LN2_F = float(ln2)
INV_2_100 = 2.0 ** (-SHIFT)

recs_500k = []
best_p = 0
for m in range(1, 500001):
    p = m * L_INT
    k0 = (p >> SHIFT) + 1
    frac = (1 << SHIFT) - (p & MASK)
    gap_f = frac * INV_2_100 * LN2_F
    if m / (3.0 * gap_f) + 5.0 > best_p:
        rhs = Decimal(k0) * ln2
        r0 = (rhs / Decimal(m)).exp()
        b0 = max(1, int(Decimal(1) / (r0 - Decimal(3))) - 1)
        if b0 >= best_p - 1:
            b0 = max(1, b0 - 2)
            while Decimal(m) * (Decimal(3) + Decimal(1) / Decimal(b0)).ln() >= rhs - Decimal("1e-60"):
                b0 += 1
            assert rhs - Decimal(m) * (Decimal(3) + Decimal(1) / Decimal(b0)).ln() > Decimal("1e-40")
            assert b0 == 1 or Decimal(m) * (Decimal(3) + Decimal(1) / Decimal(b0 - 1)).ln() - rhs > -Decimal("1e-60")
        if b0 > best_p:
            best_p = b0
            recs_500k.append((m, k0, b0))

# Compute exact CF convergents of log2(3)
cf_terms = []
xcf = log2_3
for _ in range(15):
    ai = int(xcf)
    cf_terms.append(ai)
    xcf = Decimal(1) / (xcf - ai)
q_prev, q_curr = 1, 0
p_prev, p_curr = 0, 1
convs = []
for idx_cf, ai in enumerate(cf_terms):
    p_nxt = ai * p_curr + p_prev
    q_nxt = ai * q_curr + q_prev
    convs.append((idx_cf, ai, p_nxt, q_nxt))
    p_prev, p_curr = p_curr, p_nxt
    q_prev, q_curr = q_curr, q_nxt

assert len(recs_500k) == 37
assert convs[9] == (9, 23, 24727, 15601) and convs[13] == (13, 1, 301994, 190537)
assert recs_500k[-4:] == [
    (15601, 24727, 285817587),
    (47468, 75235, 1447682233),
    (79335, 125743, 7216102493),
    (190537, 301994, 984572810981),
]
assert cf_terms[:15] == [1, 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55]
print(f"  * CF of log_2(3): {cf_terms[:15]} | key convergents p_i/q_i (i=9..13): {[(i, f'{p}/{q}') for i, _, p, q in convs[9:14]]}")
print(f"  * Full 37-step ladder (1 <= C.K <= 500,000):")
print(f"      steps  1..19: {[(m, b) for m, _, b in recs_500k[:19]]}")
print(f"      steps 20..37: {[(m, b) for m, _, b in recs_500k[19:]]}")


# =============================================================================
# [EE4] [6,003..7,501] ODD-MODULI CENSUS (750 MODULI, 1,500 SIGNS, m <= 5)
# =============================================================================
print("\n[EE4] [6,003..7,501] CENSUS (750 MODULI, 1,500 SIGNS, m <= 5, x_0 <= 3,000)")
sw_6003 = []
bgt1_6003 = 0
for a in range(6003, 7502, 2):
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
            bgt1_6003 += 1
            for x0 in range(1, 3001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_6003.append((a, sgn, x0, st))
                        break

assert sw_6003 == []
print(f"  * [6,003..7,501] (750 moduli, 1,500 signs, B_min>1 count={bgt1_6003}/1,500): 0/1,500 cycles (ZERO even {{1}}, closes 3,750 odd moduli [3..7,501]!)")

elapsed = time.time() - t0
print(f"\nALL REPORT EE ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
