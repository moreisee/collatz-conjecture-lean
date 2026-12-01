#!/usr/bin/env python3
"""
ds_unbounded_ax_b112k_z11glider_601_probe.py
Report DS:
  [DS1] Unbounded-x_0 direct-return x_min < B_min(a, s, k) classifier for supercritical ax +- 1
        (a in {5, 7} for k <= 40 + B_min peak k <= 100; a in {9..19} for k <= 20 + peak k <= 40;
         ZERO Baker/Rhin/PNT!).
  [DS2] 3x +- 1 elementary B = 112,270 (C.K <= 664) & B = 330,750 (C.K <= 1,000) mod-1024
        surviving leaf benchmark (3 !| x).
  [DS3] Large-box |a|, |b| <= 50 (10,200 nonzero pts) verification of all 0-escape survivors
        (imag d in {5,7,8}; real d in {2,3,5,6,7,8,10,11}) + Z[sqrt(+11)] mod 3 meta-glider mechanism.
  [DS4] Complete [503..601] cycle census (50 odd moduli, 100 signs, m <= 5, x_0 <= 20,000) +
        [503..551] Route-C C_4^* = 7,000 B^2 (B = 9 -> 10, crossing 513 = 2^9 + 1) budgets (m = 1..3).
"""

from decimal import Decimal, getcontext
import math
import time

getcontext().prec = 140
t0 = time.time()

log2_d = Decimal(2).ln()
log2_f = float(log2_d)

print("=" * 94)
print("REPORT DS: UNBOUNDED ax+-1 (5..19), 3x+-1 LEAF BENCHMARK, BIG-BOX QUAD & [503..601]")
print("=" * 94)


# =============================================================================
# [DS1] UNBOUNDED-x_0 DIRECT-RETURN x_min < B_min(a, s, k) CLASSIFIER (a=5..19)
# =============================================================================
def exact_bmin_table(a, max_k):
    """Exact minimal elementary B_min(k) over 1 <= k <= max_k for ax+1 and ax-1."""
    rp, rm = [], []
    pa = 1
    for k in range(1, max_k + 1):
        pa *= a
        k0 = pa.bit_length()
        k1 = k0 - 1
        p2_0 = 1 << k0
        p2_1 = 1 << k1

        r0 = (Decimal(k0) * log2_d / Decimal(k)).exp()
        b0 = max(1, int(Decimal(1) / (r0 - Decimal(a))))
        lo, hi = max(1, b0 - 6), b0 + 6
        while (a * lo + 1) ** k < p2_0 * (lo ** k) and lo > 1:
            lo = max(1, lo // 2)
        while (a * hi + 1) ** k >= p2_0 * (hi ** k):
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if (a * mid + 1) ** k < p2_0 * (mid ** k):
                hi = mid
            else:
                lo = mid + 1
        assert (a * lo + 1) ** k < p2_0 * (lo ** k)
        if lo >= 2:
            assert (a * (lo - 1) + 1) ** k >= p2_0 * ((lo - 1) ** k)
        rp.append((k, k0, lo))

        r1 = (Decimal(k1) * log2_d / Decimal(k)).exp()
        b1 = max(1, int(Decimal(1) / (Decimal(a) - r1)))
        lo, hi = max(1, b1 - 6), b1 + 6
        while (a * lo - 1) ** k > p2_1 * (lo ** k) and lo > 1:
            lo = max(1, lo // 2)
        while (a * hi - 1) ** k <= p2_1 * (hi ** k):
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if (a * mid - 1) ** k > p2_1 * (mid ** k):
                hi = mid
            else:
                lo = mid + 1
        assert (a * lo - 1) ** k > p2_1 * (lo ** k)
        if lo >= 2:
            assert (a * (lo - 1) - 1) ** k <= p2_1 * ((lo - 1) ** k)
        rm.append((k, k1, lo))
    return rp, rm


print("\n[DS1] ELEMENTARY x_min < B_min(a, s, k) DIRECT-RETURN CLASSIFIER (a = 5..19, ZERO BAKER/PNT)")
ds1_specs = [(5, 40, 100), (7, 40, 100)] + [(a, 20, 40) for a in range(9, 20, 2)]
ds1_found = {}
max_bits_overall = 0

for a, k_ret, k_peak in ds1_specs:
    rp, rm = exact_bmin_table(a, k_peak)
    for is_p, tbl, lbl in [(True, rp, f"{a}x+1"), (False, rm, f"{a}x-1")]:
        pk_all = max(tbl, key=lambda x: x[2])
        sub = tbl[:k_ret]
        pk_ret = max(sub, key=lambda x: x[2])
        bmax_ret = pk_ret[2]
        sgn = 1 if is_p else -1
        cycs = []
        max_bits = 0
        for x0 in range(1, bmax_ret, 2):
            need_ks = [k for k, _, b in sub if x0 < b]
            mk = max(need_ks)
            cur = x0
            seen = []
            max_v = x0
            for st in range(1, mk + 1):
                seen.append(cur)
                y = a * cur + sgn
                if y <= 0:
                    break
                cur = y >> ((y & -y).bit_length() - 1)
                if cur > max_v:
                    max_v = cur
                if cur == x0 and st in need_ks and len(set(seen)) == st and x0 == min(seen):
                    cycs.append((st, tuple(seen)))
            if max_v.bit_length() > max_bits:
                max_bits = max_v.bit_length()
        max_bits_overall = max(max_bits_overall, max_bits)
        ds1_found[lbl] = cycs
        print(f"  {lbl:5s}: k<= {k_ret:2d} B_max={bmax_ret:3d} (at k={pk_ret[0]:2d},K={pk_ret[1]:2d}), peak_{k_peak}={pk_all[2]:4d} (at k={pk_all[0]:2d}), bits={max_bits:2d}, cycs={cycs}")

assert ds1_found["5x+1"] == [(2, (1, 3)), (3, (13, 33, 83)), (3, (17, 43, 27))]
assert ds1_found["5x-1"] == [(1, (1,))]
assert ds1_found["7x+1"] == [(1, (1,))]
assert ds1_found["9x-1"] == [(1, (1,))]
assert ds1_found["15x+1"] == [(1, (1,))]
assert ds1_found["17x-1"] == [(1, (1,))]
for lbl, c in ds1_found.items():
    if lbl not in ("5x+1", "5x-1", "7x+1", "9x-1", "15x+1", "17x-1"):
        assert c == [], f"Unexpected cycle in {lbl}: {c}"
assert max_bits_overall == 60
print(f"  * UNBOUNDED x_0 IN N CERTIFIED ZERO-BAKER/PNT: max intermediate width = {max_bits_overall} bits (UInt64!), 0 unknown cycles!")


# =============================================================================
# [DS2] 3x +- 1 ELEMENTARY B = 112,270 (C.K <= 664) & B = 330,750 (C.K <= 1,000) LEAF BENCHMARK
# =============================================================================
print("\n[DS2] 3x +- 1 MOD-1024 SURVIVING LEAF BENCHMARK (3 !| x)")
M_sieve = 1024
surv_1024 = set()
for r in range(1, M_sieve, 2):
    c, d = M_sieve, r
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
        if c < M_sieve and (c + d < M_sieve + r):
            dropped = True
            break
    if not dropped:
        surv_1024.add(r)
assert len(surv_1024) == 90

ds2_rows = []
for lim, k_bound in [(27114, 305), (99781, 358), (112270, 664), (330750, 1000)]:
    odd_cop3 = sum(1 for x in range(3, lim + 1, 2) if x % 3 != 0)
    surv_q1 = sum(1 for x in range(1025, lim + 1, 2) if (x % 3 != 0) and ((x & 1023) in surv_1024))
    small_cop3 = sum(1 for x in range(3, min(1024, lim) + 1, 2) if x % 3 != 0)
    tot_leaves = surv_q1 + small_cop3
    ds2_rows.append((lim, k_bound, odd_cop3, surv_q1, small_cop3, tot_leaves))
    print(f"  B={lim:6,d} (C.K<={k_bound:4d}): odd_cop3={odd_cop3:6,d} -> mod-1024 leaves = {surv_q1:5,d} (q>=1) + {small_cop3:3d} (<1024) = {tot_leaves:5,d} total ({odd_cop3/tot_leaves:.2f}x prune)")

assert ds2_rows[2][5] == 6858 and ds2_rows[3][5] == 19658


# =============================================================================
# [DS3] LARGE-BOX |a|, |b| <= 50 (10,200 NONZERO PTS) & Z[sqrt(11)] mod 3 GLIDER
# =============================================================================
def minimal_norm_reps(d, is_real, p):
    cands = []
    for a in range(-p - 4, p + 5):
        for b in range(-p - 4, p + 5):
            norm = abs(a * a - d * b * b) if is_real else (a * a + d * b * b)
            cands.append((norm, abs(a) + abs(b), a, b))
    cands.sort()
    reps = {}
    for _, _, a, b in cands:
        key = (a % p, b % p)
        if key not in reps:
            reps[key] = (a, b)
    return reps


def step_quad(a, b, d, is_real, p, reps):
    if a % p == 0 and b % p == 0:
        return a // p, b // p, True
    na = d * b if is_real else -d * b
    nb = a
    s0, s1 = reps[(na % p, nb % p)]
    return (na - s0) // p, (nb - s1) // p, False


print("\n[DS3] LARGE-BOX |a|, |b| <= 50 (10,200 NONZERO PTS) & Z[sqrt(+11)] mod 3 META-GLIDER")
ds3_cases = [
    ("imag d=5  mod 2", 5, False, 2),
    ("imag d=5  mod 3", 5, False, 3),
    ("imag d=7  mod 3", 7, False, 3),
    ("imag d=8  mod 3", 8, False, 3),
] + [(f"real d={d:<2d} mod 3", d, True, 3) for d in (2, 3, 5, 6, 7, 8, 10, 11)]

ds3_esc = {}
for lbl, d, is_r, p in ds3_cases:
    reps = minimal_norm_reps(d, is_r, p)
    esc = 0
    tot = 0
    for a0 in range(-50, 51):
        for b0 in range(-50, 51):
            if a0 == 0 and b0 == 0:
                continue
            tot += 1
            a, b = a0, b0
            seen = {(a, b)}
            for _ in range(350):
                a, b, _ = step_quad(a, b, d, is_r, p, reps)
                if a * a + b * b > 10 ** 12:
                    esc += 1
                    break
                if (a, b) in seen:
                    break
                seen.add((a, b))
    assert tot == 10200
    ds3_esc[lbl] = esc
    print(f"  {lbl}: esc = {esc:2d} / {tot}")

for lbl, esc in ds3_esc.items():
    if "d=11" in lbl:
        assert esc == 60
    else:
        assert esc == 0

# Verify algebraic structure of Z[sqrt(+11)] mod 3 Spine A:
r11 = minimal_norm_reps(11, True, 3)
# 1) T(-7, b) = ((11b - s0)/3, -2) for ALL b in Z!
for b in range(-1000, 1001):
    a1, b1, dv = step_quad(-7, b, 11, True, 3, r11)
    assert not dv and b1 == -2
# 2) T(a, -2) exact mod-3 law:
for a in range(-1000, 1001):
    a2, b2, dv = step_quad(a, -2, 11, True, 3, r11)
    assert not dv
    r_a = a % 3
    if r_a == 0:
        assert (a2, b2) == (-7, a // 3)
    elif r_a == 1:
        assert (a2, b2) == (-6, (a - 1) // 3)
    else:
        assert (a2, b2) == (-6, (a + 1) // 3)
# 3) Trace (-7, -25) & (-50, 34) confirming div-rate < p_crit = 1 - log(9)/log(11) = 0.0837 and escape > 10^12:
p_crit11 = 1.0 - math.log(9.0) / math.log(11.0)
for z0 in [(-7, -25), (-50, 34)]:
    a, b = z0
    divs = 0
    st_esc = None
    for st in range(1, 351):
        a, b, dv = step_quad(a, b, 11, True, 3, r11)
        if dv:
            divs += 1
        if a * a + b * b > 10 ** 12 and st_esc is None:
            st_esc = (st, divs, divs / st)
            break
    assert st_esc is not None and st_esc[2] < p_crit11
    print(f"  * Z[sqrt(+11)] mod 3 glider {z0}: escapes >10^12 at step {st_esc[0]} with {st_esc[1]} divs ({st_esc[2]:.4f} < crit {p_crit11:.4f})!")


# =============================================================================
# [DS4] COMPLETE [503..601] CENSUS (m<=5) & [503..551] ROUTE-C BUDGETS (B = 9 -> 10)
# =============================================================================
def geom_D(a, m):
    alpha = Decimal(a).ln() / log2_d
    return float(sum(alpha ** j for j in range(m)))


def cf_conv(alpha, steps=80):
    a_cf = []
    x = alpha
    for _ in range(steps):
        ai = int(x)
        a_cf.append(ai)
        frac = x - ai
        if frac < Decimal("1e-45"):
            break
        x = Decimal(1) / frac
    p_cf = [a_cf[0], a_cf[0] * a_cf[1] + 1]
    q_cf = [1, a_cf[1]]
    for i in range(2, len(a_cf)):
        p_cf.append(a_cf[i] * p_cf[-1] + p_cf[-2])
        q_cf.append(a_cf[i] * q_cf[-1] + q_cf[-2])
    return a_cf, p_cf, q_cf


def farey_cov_fast(a, m, K_max):
    alpha = Decimal(a).ln() / log2_d
    loga_d = Decimal(a).ln()
    a_cf, p_cf, q_cf = cf_conv(alpha)
    D = geom_D(a, m)

    def br_start(pL, qL, pR, qR):
        gL = float(Decimal(qL) * loga_d - Decimal(pL) * log2_d)
        gR = float(Decimal(pR) * log2_d - Decimal(qR) * loga_d)
        if gL <= 0 or gR <= 0:
            return 10 ** 18
        K_hi = qL + qR - 1

        def ok(lo):
            rhs = lo * log2_f / D
            return math.log(m * qL / (lo * gL)) <= rhs and math.log(1.0 + m * qR / (lo * gR)) <= rhs

        if not ok(K_hi):
            return 10 ** 18
        lo, hi = 1, K_hi
        while lo < hi:
            mid = (lo + hi) // 2
            if ok(mid):
                hi = mid
            else:
                lo = mid + 1
        return lo

    brs = []
    for n in range(1, len(p_cf) - 1):
        pL, qL, pR, qR = (p_cf[n - 1], q_cf[n - 1], p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], p_cf[n - 1], q_cf[n - 1])
        st = br_start(pL, qL, pR, qR)
        en = qL + qR - 1
        if st <= en:
            brs.append((st, en, pL, qL, pR, qR))
        for c in range(1, min(a_cf[n + 1], 5000)):
            ps = p_cf[n - 1] + c * p_cf[n]
            qs = q_cf[n - 1] + c * q_cf[n]
            pL, qL, pR, qR = (ps, qs, p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], ps, qs)
            st = br_start(pL, qL, pR, qR)
            en = qL + qR - 1
            if st <= en:
                brs.append((st, en, pL, qL, pR, qR))
        if q_cf[n] > 10 * K_max:
            break
    brs.sort(key=lambda b: (b[0], -b[1]))
    cur_end, best_st = -1, None
    for b in brs:
        if b[0] > cur_end + 1:
            best_st, cur_end = b[0], b[1]
        elif b[1] > cur_end:
            cur_end = b[1]
        if cur_end >= K_max:
            break
    ks = best_st - 1
    cur = ks + 1
    ch = []
    while cur <= K_max:
        best_b = max((b for b in brs if b[0] <= cur <= b[1]), key=lambda b: b[1])
        ch.append(best_b)
        cur = best_b[1] + 1
    return ks, len(ch)


def exact_Tmax_fast(a, m, K_small):
    loga_d = Decimal(a).ln()
    alpha = loga_d / log2_d
    best_gp = Decimal(10 ** 9)
    best_gm = Decimal(10 ** 9)
    for K in range(1, K_small + 1):
        S_fl = int(Decimal(K) * alpha)
        gm = Decimal(K) * loga_d - Decimal(S_fl) * log2_d
        gp = Decimal(S_fl + 1) * log2_d - Decimal(K) * loga_d
        if gp < best_gp:
            best_gp = gp
        if gm < best_gm:
            best_gm = gm
    denom = Decimal(1) if a == 3 else Decimal(a - 2)
    return int(Decimal(m) / (denom * best_gp)), int(Decimal(m) / (denom * best_gm))


def syr_check_drop(a, is_plus, x0, m, max_fuel=200):
    cur = x0
    drops_left = m
    steps = 0
    b = 1 if is_plus else -1
    while steps < max_fuel:
        steps += 1
        y = a * cur + b
        v = (y & -y).bit_length() - 1
        if v == 0:
            return False, steps
        nxt = y >> v
        if nxt < x0:
            return True, steps
        if nxt == x0:
            return False, steps
        if v >= 2:
            if drops_left <= 1:
                return True, steps
            drops_left -= 1
        cur = nxt
    return False, steps


print("\n[DS4] [503..601] CENSUS (m <= 5, x_0 <= 20,000) & [503..551] ROUTE-C BUDGETS (B = 9 -> 10)")
sw_non1 = []
sw_ones = []
for a in range(503, 602, 2):
    for sgn in (+1, -1):
        for x0 in range(1, 20001, 2):
            cur = x0
            for st in range(1, 6):
                y = a * cur + sgn
                if y <= 0:
                    break
                cur = y >> ((y & -y).bit_length() - 1)
                if cur == x0:
                    if x0 == 1 and st == 1:
                        sw_ones.append((a, "+" if sgn == 1 else "-"))
                    elif x0 != 1:
                        sw_non1.append((a, "+" if sgn == 1 else "-", x0, st))
                    break

assert sw_non1 == [] and sw_ones == [(511, "+"), (513, "-")]
print(f"  * Sweep [503..601] (50 odd moduli, 100 signs, m <= 5, x_0 <= 20,000): 0 non-{{1}} cycles! ONLY m=1 {{1}} at {sw_ones}!")

max_Ksm = 0
max_T = 0
max_st = 0
max_br = 0
ones_rc = []
top_Ts = []
for a in range(503, 552, 2):
    B = a.bit_length()
    assert B == (9 if a <= 511 else 10)
    k0 = 1 << (40 + 3 * B - 1)
    for m in (1, 2, 3):
        ks, nb = farey_cov_fast(a, m, k0)
        Tp, Tm = exact_Tmax_fast(a, m, ks)
        max_Ksm = max(max_Ksm, ks)
        max_T = max(max_T, Tp, Tm)
        max_br = max(max_br, nb)
        if m == 3 and max(Tp, Tm) > 100:
            top_Ts.append((max(Tp, Tm), a, Tp, Tm))
        for ip, Tmax in [(True, Tp), (False, Tm)]:
            fails = []
            for x in range(1, Tmax + 1, 2):
                if a % 3 == 0 and x % 3 == 0:
                    continue
                ok, st = syr_check_drop(a, ip, x, m)
                if not ok:
                    fails.append(x)
                else:
                    max_st = max(max_st, st)
            is_pow2 = ((a + (1 if ip else -1)) & (a + (1 if ip else -1) - 1)) == 0
            if is_pow2:
                assert fails == [1]
                ones_rc.append((a, "+" if ip else "-", m))
            else:
                assert fails == []

top_Ts.sort(reverse=True)
assert max_Ksm == 1829 and max_br == 7 and max_T == 2862 and max_st == 21
assert ones_rc == [(511, "+", 1), (511, "+", 2), (511, "+", 3), (513, "-", 1), (513, "-", 2), (513, "-", 3)]
print(f"  * Route-C C_4^* = 7,000 B^2 ([503..551], B=9->10, 2^66->2^69, 150 cases m=1..3): ALL 150/150 verified!")
print(f"    max K_sm={max_Ksm}, max brackets={max_br}, max T={max_T} (537x+1 m=3), max_st={max_st}, ONLY {{1}} at 511+/513-!")

elapsed = time.time() - t0
print(f"\nALL REPORT DS ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
