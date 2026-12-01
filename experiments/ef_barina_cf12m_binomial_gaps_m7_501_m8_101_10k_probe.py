"""
Report EF: Elementary 3x+1 Barriers Through C.K<=12,000,000 & Barina 2^68 / 2^71 Calibration,
Recursive & Binomial c_k(n, n+2^r) Decomposition Theorem (a=3,5,7; k=4..16),
Unbounded m=7 [203..501] & m=8 [33..101], and [7,503..10,001] Census Closing 10,000 Signs!
"""

import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 140
ln2 = Decimal(2).ln()
ln3 = Decimal(3).ln()
log2_3 = ln3 / ln2

print("=" * 98)
print("REPORT EF: CF<=12M & 2^68/2^71 BARINA, BINOMIAL c_k(n,n+2^r), m=7<=501/m=8<=101 & [7503..10001]")
print("=" * 98)


# =============================================================================
# [EF1] ELEMENTARY 3x+1 BARRIERS TO C.K<=12M & BARINA 2^{68}, 2^{71} CALIBRATION
# =============================================================================
print("\n[EF1] ELEMENTARY 3x + 1 BARRIERS THROUGH C.K <= 12,000,000 & BARINA 2^{68}, 2^{71}")
# Exhaustive NumPy 64-bit scan across ALL m in [1..12,000,000] verifying zero missed records
L64 = int(log2_3 * (1 << 64)) & ((1 << 64) - 1)
m_arr = np.arange(1, 12000001, dtype=np.uint64)
prod = m_arr * np.uint64(L64)
frac_arr = (np.uint64(0) - prod).astype(np.float64) * (2.0 ** (-64))
gap_f = np.maximum(1e-15, frac_arr - 1e-11) * float(ln2)
ub_b = m_arr.astype(np.float64) / (3.0 * gap_f) + 10.0
cand_m = (np.nonzero(ub_b > 984572810981.0)[0] + 1).tolist()

best_after_190k = 984572810981
recs_12m_tail = []
for m in cand_m:
    if m <= 190537:
        continue
    k0 = int(Decimal(m) * log2_3) + 1
    rhs = Decimal(k0) * ln2
    r0 = (rhs / Decimal(m)).exp()
    b0 = max(1, int(Decimal(1) / (r0 - Decimal(3))) - 2)
    while Decimal(m) * (Decimal(3) + Decimal(1) / Decimal(b0)).ln() >= rhs - Decimal("1e-100"):
        b0 += 1
    assert rhs - Decimal(m) * (Decimal(3) + Decimal(1) / Decimal(b0)).ln() > Decimal("1e-40")
    if b0 > best_after_190k:
        best_after_190k = b0
        recs_12m_tail.append((m, k0, b0))

assert recs_12m_tail == [(10781274, 17087915, 294401824310230)]

# Exact continued fraction semiconvergents up to B > 2^72
cf = []
xcf = log2_3
for _ in range(55):
    ai = int(xcf)
    cf.append(ai)
    xcf = Decimal(1) / (xcf - ai)

q0, q1 = 1, 0
p0, p1 = 0, 1
cf_recs = []
best_cf = 0
for i, ai in enumerate(cf):
    for j in range(1, ai + 1):
        ps = j * p1 + p0
        qs = j * q1 + q0
        if Decimal(ps) > Decimal(qs) * log2_3:
            rhs = Decimal(ps) * ln2
            r0 = (rhs / Decimal(qs)).exp()
            b0 = max(1, int(Decimal(1) / (r0 - Decimal(3))) - 2)
            while Decimal(qs) * (Decimal(3) + Decimal(1) / Decimal(b0)).ln() >= rhs - Decimal("1e-100"):
                b0 += 1
            if b0 > best_cf:
                best_cf = b0
                cf_recs.append((i, j == ai, qs, ps, b0))
    pn, qn = ai * p1 + p0, ai * q1 + q0
    p0, p1 = p1, pn
    q0, q1 = q1, qn
    if best_cf > (1 << 72):
        break

assert any(r[2] == 10781274 and r[3] == 17087915 and r[4] == 294401824310230 for r in cf_recs)
first_ge_68 = next(r for r in cf_recs if r[4] >= (1 << 68))
first_ge_71 = next(r for r in cf_recs if r[4] >= (1 << 71))
assert first_ge_68 == first_ge_71 == (23, False, 72057431991, 114208327604, 4358487209795430953243)
print(f"  * Exhaustive [1..12,000,000] ({len(cand_m)} NumPy cands > 984.57B): unique 38th step = {recs_12m_tail[0]} (q_15=10,781,274, K=17,087,915 = Eliahou bound!)")
for r in cf_recs:
    if r[2] >= 190537:
        print(f"      CF i={r[0]:2d} ({'conv' if r[1] else 'semi'}): C.K={r[2]:>15,d}, K={r[3]:>15,d}, B_min={r[4]:>26,d} ({r[4].bit_length()}b)")
print("  * Barina 2^68 (2021) & 2^71 (2025) calibration via pure (3B+1)^k < 2^K B^k:")
print("      q_21=6,586,818,670 has B_min = 2.169e20 (< 2^68 = 2.951e20) -> BOTH 2^68 & 2^71 eliminate ALL C.K < 72,057,431,991 (7.21e10 odd, 1.86e11 T-steps)!")


# =============================================================================
# [EF2] RECURSIVE & BINOMIAL c_k(n, n + 2^r) DECOMPOSITION (a=3,5,7; k=4..16)
# =============================================================================
print("\n[EF2] RECURSIVE & BINOMIAL COALESCENCE THEOREM c_k(n,n+2^r) = 2^-r sum C(r,j) c_{k-r}(n,n+a^j)")
def exact_gap_curve(a_coef, gap, K_max):
    pow_a = [a_coef ** i for i in range(K_max + 2)]
    cur_g = {(1, 0, 1, gap, 0): 1}
    cum = 0.0
    out = {0: 0.0}
    for k in range(1, K_max + 1):
        nxt_g = {}
        hits_k = 0
        is_last = (k == K_max)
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
        cum += hits_k * (2.0 ** (-k))
        out[k] = cum
        cur_g = nxt_g
    return out


for a in (3, 5, 7):
    c_1 = exact_gap_curve(a, 1, 16)
    c_2 = exact_gap_curve(a, 2, 16)
    c_4 = exact_gap_curve(a, 4, 16)
    c_8 = exact_gap_curve(a, 8, 16)
    c_a = exact_gap_curve(a, a, 16)
    c_2a = exact_gap_curve(a, 2 * a, 16)
    c_4a = exact_gap_curve(a, 4 * a, 16)
    c_a2 = exact_gap_curve(a, a * a, 16)
    c_a3 = exact_gap_curve(a, a * a * a, 16)
    for k in range(4, 17):
        assert abs(c_4[k] - 0.5 * (c_2[k - 1] + c_2a[k - 1])) < 1e-12
        assert abs(c_4[k] - 0.25 * (c_1[k - 2] + 2 * c_a[k - 2] + c_a2[k - 2])) < 1e-12
        assert abs(c_8[k] - 0.5 * (c_4[k - 1] + c_4a[k - 1])) < 1e-12
        assert abs(c_8[k] - 0.125 * (c_1[k - 3] + 3 * c_a[k - 3] + 3 * c_a2[k - 3] + c_a3[k - 3])) < 1e-12
    print(f"  * a={a}: exact (<1e-12) across k=4..16! k=16: g1={c_1[16]:.6f}, g2={c_2[16]:.6f}, g4={c_4[16]:.6f}, g8={c_8[16]:.6f} (c_13(1,a,a^2,a^3)=({c_1[13]:.5f},{c_a[13]:.5f},{c_a2[13]:.5f},{c_a3[13]:.5f}))")


# =============================================================================
# [EF3] UNBOUNDED ELEMENTARY m = 7 [203..501] & m = 8 [33..101]
# =============================================================================
print("\n[EF3] UNBOUNDED ELEMENTARY m = 7 [203..501] (300 SIGNS) & m = 8 [33..101] (70 SIGNS)")
for tag, mv, rng_a, exp_mb in [
    ("m=7 [203..501] (150 moduli, 300 signs; closes [5..501])", 7, range(203, 502, 2), (3, "283x-1 (K=57)")),
    ("m=8 [33..101] (35 moduli, 70 signs; closes [5..101])", 8, range(33, 102, 2), (441, "83x-1 (K=51)")),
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
# [EF4] [7,503..10,001] CENSUS (1,250 MODULI, 2,500 SIGNS, m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[EF4] [7,503..10,001] CENSUS (1,250 MODULI, 2,500 SIGNS, m <= 5, x_0 <= 2,000)")
sw_7503 = []
bgt1_7503 = 0
for a in range(7503, 10002, 2):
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
            bgt1_7503 += 1
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_7503.append((a, sgn, x0, st))
                        break

assert sw_7503 == [(8191, 1, 1, 1), (8193, -1, 1, 1)]
print(f"  * [7,503..10,001] (1,250 moduli, 2,500 signs, B_min>1 count={bgt1_7503}/2,500): ONLY {sw_7503} (8,191+/8,193- {{1}}, closes 5,000 odd moduli / 10,000 signs [3..10,001]!)")

elapsed = time.time() - t0
print(f"\nALL REPORT EF ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
