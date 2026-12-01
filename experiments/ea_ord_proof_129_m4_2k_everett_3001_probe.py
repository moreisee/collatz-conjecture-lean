"""
Report EA: Algebraic Proof k_min >= ord_a(2) + 1 + [65..129] Gate Census & Ramanujan-Nagell a=91,
Unbounded m=4 Across [3..2,001] (2,000 Signs), Everett surv_3(2^K) Asymptotics & C.K<=6,290,
and [2,503..3,001] Census Closing 3,000 Sign-Cases.
"""

import math
import time
from decimal import Decimal, getcontext

t0 = time.time()
getcontext().prec = 50
ln2 = Decimal(2).ln()
log2_3 = Decimal(3).ln() / ln2

print("=" * 98)
print("REPORT EA: k_min >= ord_a(2)+1 & [65..129], m=4<=2K, EVERETT surv_3(2^K) K<=18 & [2503..3001]")
print("=" * 98)


# =============================================================================
# [EA1] ALGEBRAIC PROOF k_min >= ord_a(2) + 1, GATE INSPECTIONS & [65..129] CENSUS
# =============================================================================
def ord2_mod(a):
    e = 1
    p = 2 % a
    while p != 1:
        p = (p * 2) % a
        e += 1
    return e


def find_shortest_res_pat(a_coef, target_k):
    cur = [(0, 0, 0, 1, 0)]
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
                    ca, cb = nr, nr + 1
                    pa, pb = [], []
                    t_a, t_b = [], []
                    for step_idx in range(k):
                        if ca & 1:
                            pa.append("O")
                            t_a.append(step_idx)
                            ca = (a_coef * ca + 1) >> 1
                        else:
                            pa.append("E")
                            ca >>= 1
                        if cb & 1:
                            pb.append("O")
                            t_b.append(step_idx)
                            cb = (a_coef * cb + 1) >> 1
                        else:
                            pb.append("E")
                            cb >>= 1
                    assert ca == cb
                    assert max(t_a[-1], t_b[-1]) == k - 1 and t_a[-1] != t_b[-1]
                    assert (pow(2, t_a[-1], a_coef) - pow(2, t_b[-1], a_coef)) % a_coef == 0
                    hits.append((k, nr, no0, "".join(pa), "".join(pb), abs(t_a[-1] - t_b[-1])))
                else:
                    nxt.append((no0, nv0, no1, nv1, nr))
        if hits:
            return hits
        cur = nxt
    return []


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


print("\n[EA1] ALGEBRAIC PROOF k_min >= ord_a(2)+1, MINIMAL GATES & [65..129] CENSUS (k <= 22)")
gate_ins = {}
for a_g, tk in [(21, 8), (51, 11), (35, 16), (45, 17), (91, 14), (127, 8)]:
    hs = find_shortest_res_pat(a_g, tk)
    assert len(hs) == 1
    gate_ins[a_g] = hs[0]
    k_g, r_g, o_g, pa, pb, dt = hs[0]
    print(f"  * Gate a={a_g:3d} (ord={ord2_mod(a_g):2d}): k={k_g:2d}, r={r_g:5d} (mod 2^{k_g}), o={o_g}, |t_o-t'_o|={dt} | pat=({pa} vs {pb})")

# Verify Ramanujan-Nagell a=91 (2*91-1 = 181, 91^2 - 91 + 2 = 2^13) o=2 mechanism directly
assert 91 * 91 - 91 + 2 == (1 << 13) and (2 * 91 - 1) ** 2 + 7 == (1 << 15)

ea1_hits = []
ea1_hi = []
for a in range(65, 130, 2):
    o2 = ord2_mod(a)
    if o2 >= 22:
        ea1_hi.append((a, o2))
    else:
        fk, mo = find_first_gate_k22(a)
        if fk is not None:
            assert fk >= o2 + 1
            ea1_hits.append((a, o2, fk, mo))
        else:
            ea1_hi.append((a, o2))

assert ea1_hits == [(91, 12, 14, 2), (127, 7, 8, 1)]
print("  * Proof: 2^k T_a^k(x) - 2^k T_a^k(x+1) = 0 => sum_{j<o} a^{o-j}(2^{t_j}-2^{t'_j}) + (2^{t_o}-2^{t'_o}) = a^o;")
print("      minimality enforces step (k-1) is (E,O) or (O,E) so 1<=|t_o-t'_o|<=k-1 & 2^{t_o}==2^{t'_o} (mod a) => k >= ord_a(2)+1!")
print(f"  * [65..129] (33 moduli, k<=22): ONLY 2/33 hit! {ea1_hits}; ALL 31 others >22 (73 ord=9, 85 ord=8, 93 ord=10 all >22!)")


# =============================================================================
# [EA2] UNBOUNDED m = 4 (C.K = 4) ACROSS [3..2,001] (2,000 SIGNS)
# =============================================================================
print("\n[EA2] UNBOUNDED m = 4 (C.K = 4, x_0 in N) ACROSS [3..2,001] (1,000 MODULI, 2,000 SIGNS)")
hits_m4 = []
m2_in_m4 = []
fixed1_m4 = []
max_b4_all = (0, "")
for a in range(3, 2002, 2):
    a4 = a ** 4
    ap4 = (a + 1) ** 4
    am4 = (a - 1) ** 4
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
            if b > max_b4_all[0]:
                max_b4_all = (b, f"{a}x+1 (K={K})")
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
                        fixed1_m4.append((a, "+", x0))
                    elif us == 2 and x0 == min(seen):
                        m2_in_m4.append((a, "+", tuple(seen[:2])))
                    elif us == 4 and x0 == min(seen):
                        hits_m4.append((a, "+", tuple(seen)))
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
            if b > max_b4_all[0]:
                max_b4_all = (b, f"{a}x-1 (K={K})")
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
                        fixed1_m4.append((a, "-", x0))
                    elif us == 2 and x0 == min(seen):
                        m2_in_m4.append((a, "-", tuple(seen[:2])))
                    elif us == 4 and x0 == min(seen):
                        hits_m4.append((a, "-", tuple(seen)))
        K += 1

assert hits_m4 == [] and max_b4_all == (52, "181x+1 (K=30)")
assert m2_in_m4 == [(3, "-", (5, 7)), (5, "+", (1, 3)), (181, "+", (27, 611)), (181, "+", (35, 99))]
print(f"  * [3..2,001] (1,000 moduli, 2,000 signs, x_0 in N): max_B_min={max_b4_all}, 0/2,000 primitive 4-cycles! (Re-detects m=2^2: {m2_in_m4} + {len(fixed1_m4)} {{1}}!)")


# =============================================================================
# [EA3] EVERETT surv_3(2^K) ~ C*2^{-gamma K} (K=8..18) & W(B, K) TO C.K<=6,290
# =============================================================================
print("\n[EA3] STOPPING-TIME ASYMPTOTICS surv_3(2^K) (K=8..18) & OPTIMAL W(B, K) UP TO C.K <= 6,290")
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

ks_fit = list(range(8, 19))
ys_fit = [math.log2(len(surv_by_K[K]) / (1 << K)) for K in ks_fit]
mx, my = sum(ks_fit) / len(ks_fit), sum(ys_fit) / len(ys_fit)
slope = sum((x - mx) * (y - my) for x, y in zip(ks_fit, ys_fit)) / sum((x - mx) ** 2 for x in ks_fit)
gamma = -slope
c_all = 2 ** (my - slope * mx)
c_odd = 2.0 * c_all
ratios = [(K, round(len(surv_by_K[K + 1]) / (2 * len(surv_by_K[K])), 5)) for K in range(8, 18)]
assert abs(gamma - 0.17763) < 0.001 and len(surv_by_K[18]) == 9246
print(f"  * surv_3(2^K) K=8..18 counts: {[(K, len(surv_by_K[K])) for K in ks_fit]}")
print(f"  * Everett fit K=8..18: gamma={gamma:.5f} (2^-gamma={2**(-gamma):.5f}), C_all={c_all:.4f} (C_odd={c_odd:.4f}) | step ratios={ratios}")

# Verify B_max for C.K <= 6,290 via exact integer comparison
b6290 = 0
m6290 = 0
for m in range(1, 6291):
    k0 = int(Decimal(m) * log2_3) + 1
    r0 = (Decimal(k0) * ln2 / Decimal(m)).exp()
    b0 = max(1, int(Decimal(1) / (r0 - Decimal(3))) - 1)
    if b0 >= b6290 - 5:
        p2 = 1 << k0
        while (3 * b0 + 1) ** m >= p2 * (b0 ** m):
            b0 += 1
        assert (3 * b0 + 1) ** m < p2 * (b0 ** m) and (3 * (b0 - 1) + 1) ** m >= p2 * ((b0 - 1) ** m)
    if b0 > b6290:
        b6290 = b0
        m6290 = m
assert b6290 == 2786502 and m6290 == 5626

for B, kb in [(1883432, 4960), (2307463, 5625), (b6290, 6290)]:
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
    best = min(curve, key=lambda x: x[1])
    assert best[0] == 14
    print(f"  * 3x+1 C.K<={kb:4d} (B={B:9,d}): OPT K={best[0]} (W={best[1]:6,d}) | K13..18={curve}")


# =============================================================================
# [EA4] [2,503..3,001] ODD-MODULI CENSUS (250 MODULI, 500 SIGNS, m <= 5)
# =============================================================================
print("\n[EA4] [2,503..3,001] CENSUS (250 MODULI, 500 SIGNS, m <= 5, x_0 <= 10,000)")
sw_2503 = []
bgt1_2503 = 0
for a in range(2503, 3002, 2):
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
            bgt1_2503 += 1
            for x0 in range(1, 10001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_2503.append((a, sgn, x0, st))
                        break

assert sw_2503 == []
print(f"  * [2,503..3,001] (250 moduli, 500 signs, B_min>1 count={bgt1_2503}/500): 0/500 cycles (ZERO even {{1}}, closes 3,000 sign-cases [3..3,001]!)")

elapsed = time.time() - t0
print(f"\nALL REPORT EA ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
