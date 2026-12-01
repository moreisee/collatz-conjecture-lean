#!/usr/bin/env python3
"""
dt_direct100_m2500_z10deep_751_probe.py
Report DT:
  [DT1] Supercritical direct-return x_min < B_min(a, s, k) classifier:
        5x +- 1 and 7x +- 1 through 1 <= C.K <= 100 (UInt128 <= 118 bits!) +
        21x +- 1 .. 41x +- 1 (11 moduli, 22 signs) through 1 <= C.K <= 15 (ZERO Baker/Rhin/PNT!).
  [DT2] Elementary 3x +- 1 cycle barriers 1 <= C.K <= 2,500 & mod-4096 (12-bit) drop sieve
        benchmark on [3..112,270] (C.K <= 664) and [3..330,750] (C.K <= 1,635 for 3x+1!).
  [DT3] Deep box |a|, |b| <= 150 (90,600 nonzero pts) verification on 0-escape survivors:
        real Z[sqrt(+10)] mod 3 vs imag Z[sqrt(-5)], Z[sqrt(-7)], Z[sqrt(-8)] mod 3
        (cycles, excursion ratios, 9 | (d-1) collider mechanism).
  [DT4] [603..751] complete odd-moduli cycle census (75 moduli, 150 signs, m <= 5, x_0 <= 20,000) +
        full 450-case Route-C C_4^* = 7,000 B^2 (B = 10, 2^69) budgets (m = 1..3).
"""

from decimal import Decimal, getcontext
import math
import time

getcontext().prec = 140
t0 = time.time()

log2_d = Decimal(2).ln()
log2_f = float(log2_d)

print("=" * 94)
print("REPORT DT: DIRECT-RETURN k<=100, m<=2500 BARRIERS + mod4096, DEEP Z[sqrt(10)] & [603..751]")
print("=" * 94)


def exact_bmin_table(a, max_m):
    """Exact minimal elementary B_min(m) over 1 <= m <= max_m for ax+1 and ax-1."""
    rp, rm = [], []
    pa = 1
    for m in range(1, max_m + 1):
        pa *= a
        k0 = pa.bit_length()
        k1 = k0 - 1
        p2_0 = 1 << k0
        p2_1 = 1 << k1

        r0 = (Decimal(k0) * log2_d / Decimal(m)).exp()
        b0 = max(1, int(Decimal(1) / (r0 - Decimal(a))))
        lo = b0
        while lo > 1 and (a * (lo - 1) + 1) ** m < p2_0 * ((lo - 1) ** m):
            lo -= 1
        while (a * lo + 1) ** m >= p2_0 * (lo ** m):
            lo += 1
        assert (a * lo + 1) ** m < p2_0 * (lo ** m)
        if lo >= 2:
            assert (a * (lo - 1) + 1) ** m >= p2_0 * ((lo - 1) ** m)
        rp.append((m, k0, lo))

        r1 = (Decimal(k1) * log2_d / Decimal(m)).exp()
        b1 = max(1, int(Decimal(1) / (Decimal(a) - r1)))
        lo = b1
        while lo > 1 and (a * (lo - 1) - 1) ** m > p2_1 * ((lo - 1) ** m):
            lo -= 1
        while (a * lo - 1) ** m <= p2_1 * (lo ** m):
            lo += 1
        assert (a * lo - 1) ** m > p2_1 * (lo ** m)
        if lo >= 2:
            assert (a * (lo - 1) - 1) ** m <= p2_1 * ((lo - 1) ** m)
        rm.append((m, k1, lo))
    return rp, rm


# =============================================================================
# [DT1] 5x +- 1, 7x +- 1 (1 <= k <= 100) & 21x +- 1 .. 41x +- 1 (1 <= k <= 15)
# =============================================================================
print("\n[DT1] SUPERCRITICAL DIRECT-RETURN CLASSIFIER (5, 7 k <= 100; [21..41] k <= 15)")
dt1_specs = [(5, 100), (7, 100)] + [(a, 15) for a in range(21, 42, 2)]
dt1_hits = {}
max_bits_57 = 0
max_bits_2141 = 0

for a, k_ret in dt1_specs:
    rp, rm = exact_bmin_table(a, k_ret)
    for is_p, tbl, lbl in [(True, rp, f"{a}x+1"), (False, rm, f"{a}x-1")]:
        pk = max(tbl, key=lambda x: x[2])
        bmax = pk[2]
        sgn = 1 if is_p else -1
        cycs = []
        bits_60 = 0
        bits_all = 0
        for x0 in range(1, bmax, 2):
            need_ks = [k for k, _, b in tbl if x0 < b]
            mk = max(need_ks)
            cur = x0
            seen = []
            mv60 = x0
            mv_all = x0
            for st in range(1, mk + 1):
                seen.append(cur)
                y = a * cur + sgn
                if y <= 0:
                    break
                cur = y >> ((y & -y).bit_length() - 1)
                if cur > mv_all:
                    mv_all = cur
                if st <= 60 and cur > mv60:
                    mv60 = cur
                if cur == x0 and st in need_ks and len(set(seen)) == st and x0 == min(seen):
                    cycs.append((st, tuple(seen)))
            bits_60 = max(bits_60, mv60.bit_length())
            bits_all = max(bits_all, mv_all.bit_length())
        if a in (5, 7):
            max_bits_57 = max(max_bits_57, bits_all)
        else:
            max_bits_2141 = max(max_bits_2141, bits_all)
        dt1_hits[lbl] = (bmax, pk, bits_60, bits_all, cycs)
        if a in (5, 7) or cycs or bmax >= 20:
            print(f"  {lbl:5s} (k<={k_ret:3d}): B_max={bmax:4d} (k={pk[0]:2d},K={pk[1]:3d}), bits_60={bits_60:2d}, bits_all={bits_all:3d}, cycs={cycs}")

assert dt1_hits["5x+1"][4] == [(2, (1, 3)), (3, (13, 33, 83)), (3, (17, 43, 27))]
assert dt1_hits["5x-1"][4] == [(1, (1,))]
assert dt1_hits["7x+1"][4] == [(1, (1,))]
assert dt1_hits["31x+1"][4] == [(1, (1,))]
assert dt1_hits["33x-1"][4] == [(1, (1,))]
for lbl, info in dt1_hits.items():
    if lbl not in ("5x+1", "5x-1", "7x+1", "31x+1", "33x-1"):
        assert info[4] == [], f"Unexpected cycle in {lbl}: {info[4]}"
assert max_bits_57 <= 128 and max_bits_2141 == 65
print(f"  * CERTIFIED ZERO-BAKER/PNT: 5,7 (k<=100) fit in UInt128 (max {max_bits_57}b <= 128b); [21..41] (k<=15, 22 signs) max {max_bits_2141}b, ONLY 31+/33- {{1}}!")


# =============================================================================
# [DT2] 3x +- 1 BARRIERS 1 <= m <= 2,500 & MOD-4096 SIEVE BENCHMARK
# =============================================================================
print("\n[DT2] 3x +- 1 BARRIERS (1 <= C.K <= 2,500) & MOD-4096 DROP SIEVE")
r3p, r3m = exact_bmin_table(3, 2500)

def rec_list(tbl):
    out = []
    best = 0
    for m, k, b in tbl:
        if b > best:
            best = b
            out.append((m, k, b))
    return out

recs_p = rec_list(r3p)
recs_m = rec_list(r3m)
assert recs_p[-3:] == [(971, 1539, 330750), (1636, 2593, 583288), (2301, 3647, 860564)]
assert recs_m[-2:] == [(359, 569, 112270), (665, 1054, 5077797)]
assert max(b for _, _, b in r3p[:1635]) == 330750
assert max(b for _, _, b in r3p[:2300]) == 583288

print(f"  * 3x+1 records [1..2500]: {recs_p}")
print(f"  * 3x-1 records [1..2500]: {recs_m}")
print("  * Milestone thresholds: B>=330,750 clears 3x+1 up to C.K<=1,635; B>=583,288 up to 2,300; B>=860,564 up to 2,500 (3x-1 needs B>=5,077,797 at m=665).")

def build_surv_set(M):
    surv = set()
    for r in range(1, M, 2):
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
            surv.add(r)
    return surv

surv_1024 = build_surv_set(1024)
surv_4096 = build_surv_set(4096)
assert len(surv_1024) == 90 and len(surv_4096) == 282
print(f"  * Symbolic 2-adic fast-drop mask: mod 4096 leaves {len(surv_4096)}/2048 ({100*len(surv_4096)/2048:.2f}%) odd classes vs {len(surv_1024)}/512 ({100*len(surv_1024)/512:.2f}%) mod 1024.")

for lim, kb in [(112270, 664), (330750, 1635)]:
    odd_cop3 = sum(1 for x in range(3, lim + 1, 2) if x % 3 != 0)
    sq1_4096 = sum(1 for x in range(4097, lim + 1, 2) if (x % 3 != 0) and ((x & 4095) in surv_4096))
    sm_raw = sum(1 for x in range(3, 4096, 2) if x % 3 != 0)
    sm_1024 = sum(1 for x in range(1025, 4096, 2) if (x % 3 != 0) and ((x & 1023) in surv_1024)) + sum(1 for x in range(3, 1024, 2) if x % 3 != 0)
    print(f"  * B={lim:6,d} (C.K<={kb:4d}): {odd_cop3:6,d} odd_cop3 -> mod-4096 leaves = {sq1_4096:5,d} (q>=1) + {sm_raw:,d} (<4096) = {sq1_4096+sm_raw:6,d} raw ({sq1_4096+sm_1024:6,d} w/ mod-1024 small-box, {odd_cop3/(sq1_4096+sm_1024):.2f}x prune)")


# =============================================================================
# [DT3] DEEP BOX |a|, |b| <= 150 (90,600 NONZERO PTS) ON 0-ESCAPE QUADRATICS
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


print("\n[DT3] DEEP BOX |a|, |b| <= 150 (90,600 NONZERO PTS) ON Z[sqrt(+10)] mod 3 & IMAG SURVIVORS")
dt3_results = {}
for lbl, d, is_r, p in [
    ("real Z[sqrt(+10)] mod 3", 10, True, 3),
    ("imag Z[sqrt(-5)]  mod 3", 5, False, 3),
    ("imag Z[sqrt(-7)]  mod 3", 7, False, 3),
    ("imag Z[sqrt(-8)]  mod 3", 8, False, 3),
]:
    reps = minimal_norm_reps(d, is_r, p)
    memo = {}
    esc = 0
    tot = 0
    cycs = set()
    max_exc = 0.0
    max_pt = None
    for a0 in range(-150, 151):
        for b0 in range(-150, 151):
            if a0 == 0 and b0 == 0:
                continue
            tot += 1
            r0 = max(abs(a0), abs(b0))
            if (a0, b0) in memo:
                if memo[(a0, b0)] == "esc":
                    esc += 1
                continue
            a, b = a0, b0
            path = []
            seen = {}
            outcome = None
            peak = r0
            while True:
                if (a, b) in memo:
                    outcome = memo[(a, b)]
                    break
                if (a, b) in seen:
                    outcome = "cyc"
                    cycs.add(tuple(sorted(path[seen[(a, b)]:])))
                    break
                seen[(a, b)] = len(path)
                path.append((a, b))
                if len(path) > 500 or a * a + b * b > 10 ** 12:
                    outcome = "esc"
                    break
                if a % p == 0 and b % p == 0:
                    a, b = a // p, b // p
                else:
                    na = d * b if is_r else -d * b
                    nb = a
                    s0, s1 = reps[(na % p, nb % p)]
                    a, b = (na - s0) // p, (nb - s1) // p
                m_cur = max(abs(a), abs(b))
                if m_cur > peak:
                    peak = m_cur
            if peak / r0 > max_exc:
                max_exc = peak / r0
                max_pt = ((a0, b0), peak)
            if outcome == "esc":
                esc += 1
            for pt in path:
                memo[pt] = outcome
    assert tot == 90600 and esc == 0
    dt3_results[lbl] = (len(cycs), max_exc, max_pt, sorted(set(len(c) for c in cycs)))
    print(f"  {lbl:25s}: esc = {esc}/{tot}, distinct_cycles = {len(cycs):2d} (lens={dt3_results[lbl][3]}), max_excursion = {max_exc:7.3f}x at {max_pt}")

assert dt3_results["real Z[sqrt(+10)] mod 3"][0] == 56 and dt3_results["imag Z[sqrt(-5)]  mod 3"][0] == 3


# =============================================================================
# [DT4] [603..751] CENSUS (75 MODULI, m<=5, x_0<=20,000) & ROUTE-C BUDGETS (B=10)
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


print("\n[DT4] [603..751] CENSUS (75 MODULI, m <= 5, x_0 <= 20,000) & FULL 450-CASE ROUTE-C (B = 10, 2^69)")
sw_hits = 0
for a in range(603, 752, 2):
    for sgn in (+1, -1):
        for x0 in range(1, 20001, 2):
            cur = x0
            for _ in range(5):
                y = a * cur + sgn
                if y <= 0:
                    break
                cur = y >> ((y & -y).bit_length() - 1)
                if cur == x0:
                    sw_hits += 1
                    break
assert sw_hits == 0
print("  * Sweep [603..751] (75 odd moduli, 150 signs, m <= 5, x_0 <= 20,000): 0/150 cycles (ZERO even {1})!")

max_Ksm = 0
max_T = 0
max_st = 0
max_br = 0
top_Ts = []
for a in range(603, 752, 2):
    B = a.bit_length()
    assert B == 10
    k0 = 1 << (40 + 3 * B - 1)
    for m in (1, 2, 3):
        ks, nb = farey_cov_fast(a, m, k0)
        Tp, Tm = exact_Tmax_fast(a, m, ks)
        max_Ksm = max(max_Ksm, ks)
        max_T = max(max_T, Tp, Tm)
        max_br = max(max_br, nb)
        if m == 3 and max(Tp, Tm) > 150:
            top_Ts.append((max(Tp, Tm), a, Tp, Tm))
        for ip, Tmax in [(True, Tp), (False, Tm)]:
            for x in range(1, Tmax + 1, 2):
                if a % 3 == 0 and x % 3 == 0:
                    continue
                ok, st = syr_check_drop(a, ip, x, m)
                assert ok
                max_st = max(max_st, st)

top_Ts.sort(reverse=True)
assert max_Ksm == 1739 and max_br == 6 and max_T == 5459 and max_st == 20
print(f"  * Route-C C_4^* = 7,000 B^2 ([603..751], B=10, 2^69, 450 cases m=1..3): ALL 450/450 EMPTY!")
print(f"    max K_sm={max_Ksm}, max brackets={max_br}, max T={max_T} (639x+1 m=3), max_st={max_st}; top T: {[(a, Tp, Tm) for _, a, Tp, Tm in top_Ts[:5]]}")

elapsed = time.time() - t0
print(f"\nALL REPORT DT ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
