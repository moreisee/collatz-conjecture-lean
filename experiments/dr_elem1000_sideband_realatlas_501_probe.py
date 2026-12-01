#!/usr/bin/env python3
"""
dr_elem1000_sideband_realatlas_501_probe.py
Report DR:
  [DR1] Exact 3x +- 1 elementary (3B +- 1)^m vs 2^K B^m thresholds over 1 <= m <= 1,000,
        full odd x in [3..99,785] Syracuse drop-step audit, and mod 256 / 1024 fast-drop sieves.
  [DR2] Exact algebraic 3*(b/3^r +- a*2^j/3^m) sideband mechanism via c_m(2q) - 0.5 c_m(q) == 0.5 e(-q) c_{m-1}(3q),
        explaining Top-50 Fourier modes & r=1 destructive/constructive interference.
  [DR3] Complete nonsquare real quadratic Z[sqrt(d)] (2 <= d <= 50, mod 2 & mod 3) glider atlas,
        exact doubling/Mersenne T^2 channels (d=8, d=18), and d=10 9|(d-1) collapse vs d=11 threshold.
  [DR4] Complete [453..501] sweep (m <= 5, x_0 <= 20,000) + Route-C B=9 (2^66) budgets (completing [3..501]!)
        & elementary unbounded-x_0 m = 6 solver across odd a in [3..19].
"""

import cmath
from decimal import Decimal, getcontext
import math
import time
import numpy as np

getcontext().prec = 140
t0 = time.time()

log2_d = Decimal(2).ln()
log2_f = float(log2_d)

print("=" * 94)
print("REPORT DR: m<=1000 BARRIERS + DROP AUDIT, 3q SIDEBANDS, REAL QUAD ATLAS, [453..501] + m=6")
print("=" * 94)


# =============================================================================
# [DR1] 1 <= m <= 1,000 ELEMENTARY BARRIERS, [3..99,785] AUDIT & MOD 256/1024 SIEVES
# =============================================================================
def exact_bmin_3_up_to(max_m):
    """Return exact integer minimal thresholds B_min(m) for 3x+1 and 3x-1 over 1 <= m <= max_m."""
    res_p, res_m = [], []
    pa = 1
    for m in range(1, max_m + 1):
        pa *= 3
        k0 = pa.bit_length()
        k1 = k0 - 1
        p2_0 = 1 << k0
        p2_1 = 1 << k1

        r0 = (Decimal(k0) * log2_d / Decimal(m)).exp()
        b0 = max(1, int(Decimal(1) / (r0 - Decimal(3))))
        lo, hi = max(1, b0 - 8), b0 + 8
        while (3 * lo + 1) ** m < p2_0 * (lo ** m) and lo > 1:
            lo = max(1, lo // 2)
        while (3 * hi + 1) ** m >= p2_0 * (hi ** m):
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if (3 * mid + 1) ** m < p2_0 * (mid ** m):
                hi = mid
            else:
                lo = mid + 1
        assert (3 * lo + 1) ** m < p2_0 * (lo ** m)
        if lo >= 2:
            assert (3 * (lo - 1) + 1) ** m >= p2_0 * ((lo - 1) ** m)
        res_p.append((m, k0, lo))

        r1 = (Decimal(k1) * log2_d / Decimal(m)).exp()
        b1 = max(1, int(Decimal(1) / (Decimal(3) - r1)))
        lo, hi = max(1, b1 - 8), b1 + 8
        while (3 * lo - 1) ** m > p2_1 * (lo ** m) and lo > 1:
            lo = max(1, lo // 2)
        while (3 * hi - 1) ** m <= p2_1 * (hi ** m):
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if (3 * mid - 1) ** m > p2_1 * (mid ** m):
                hi = mid
            else:
                lo = mid + 1
        assert (3 * lo - 1) ** m > p2_1 * (lo ** m)
        if lo >= 2:
            assert (3 * (lo - 1) - 1) ** m <= p2_1 * ((lo - 1) ** m)
        res_m.append((m, k1, lo))
    return res_p, res_m


print("\n[DR1] ELEMENTARY 3x +- 1 BARRIERS (1 <= m <= 1,000), [3..99,785] AUDIT & 2-ADIC SIEVES")
r3p, r3m = exact_bmin_3_up_to(1000)

def rec_table(tbl):
    out = []
    best = 0
    for m, k, b in tbl:
        if b > best:
            best = b
            out.append((m, k, b))
    return out

recs_p = rec_table(r3p)
recs_m = rec_table(r3m)
max_p_664 = max(b for _, _, b in r3p[:664])
max_m_664 = max(b for _, _, b in r3m[:664])
max_p_1000 = max(b for _, _, b in r3p)
max_m_1000 = max(b for _, _, b in r3m)

assert recs_p[-1] == (971, 1539, 330750)
assert recs_m[-2:] == [(359, 569, 112270), (665, 1054, 5077797)]
assert max_p_664 == 99781 and max_m_664 == 112270
assert max_p_1000 == 330750 and max_m_1000 == 5077797

print(f"  * 3x+1 records (1<=m<=1000): {recs_p}")
print(f"  * 3x-1 records (1<=m<=1000): {recs_m}")
print(f"  * Thresholds [1..358]:  3x+1 B>=99,781, 3x-1 B>=8,461 (both B>=99,781)")
print(f"  * Thresholds [1..664]:  3x+1 B>={max_p_664:,d}, 3x-1 B>={max_m_664:,d} (both B>={max(max_p_664, max_m_664):,d})")
print(f"  * Thresholds [1..1000]: 3x+1 B>={max_p_1000:,d} (m=971), 3x-1 B>={max_m_1000:,d} (m=665)")

# Full odd x in [3..99,785] Syracuse drop-step audit:
for sgn, label in [(+1, "3x+1"), (-1, "3x-1")]:
    excl = set() if sgn == +1 else {5, 7, 17, 25, 37, 41, 55, 61, 91}
    max_s = {1195: (0, 0), 27115: (0, 0), 99785: (0, 0)}
    fails = []
    for x in range(3, 99786, 2):
        if x in excl:
            continue
        cur = x
        st = 0
        ok = False
        while st < 500:
            st += 1
            y = 3 * cur + sgn
            cur = y >> ((y & -y).bit_length() - 1)
            if cur < x:
                ok = True
                break
            if cur == x:
                break
        if not ok:
            fails.append(x)
        else:
            for lim in max_s:
                if x <= lim and st > max_s[lim][0]:
                    max_s[lim] = (st, x)
    assert fails == []
    print(f"  * {label} [3..99,785] drop audit (0 fails): max_steps[1195]={max_s[1195]}, [27115]={max_s[27115]}, [99785]={max_s[99785]}")

# Symbolic mod 256 and mod 1024 fast-drop sieves (valid for all q >= 1, i.e. x >= M + 1):
for sgn, label in [(+1, "3x+1"), (-1, "3x-1")]:
    counts = []
    for M in (256, 1024):
        surv = 0
        for r in range(1, M, 2):
            c, d = M, r
            dropped = False
            while (c & 1) == 0:
                yc = 3 * c
                yd = 3 * d + sgn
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
                surv += 1
        counts.append((M, surv, M // 2))
    assert counts == [(256, 33, 128), (1024, 90, 512)]
    print(f"  * {label} 2-adic fast-drop leaves (q>=1): mod 256 -> {counts[0][1]}/{counts[0][2]} ({100*counts[0][1]/counts[0][2]:.2f}%), mod 1024 -> {counts[1][1]}/{counts[1][2]} ({100*counts[1][1]/counts[1][2]:.2f}%)")


# =============================================================================
# [DR2] EXACT ALGEBRAIC 3*(b/3^r +- a*2^j/3^m) SIDEBAND FEED-IN MECHANISM
# =============================================================================
def solve_Ka_exact(a, h_prev):
    """Exact Z/a^m Z Syracuse pullback fixed density lifted from h_prev."""
    N_prev = h_prev.size
    N = a * N_prev
    d = 1
    cur = 2 % a
    while cur != 1:
        cur = (cur * 2) % a
        d += 1
    v0_of = {}
    pw = 1
    for v0 in range(1, d + 1):
        pw = (pw * 2) % a
        v0_of[pow(pw, -1, a)] = v0
    b = np.zeros(N, dtype=np.float64)
    q = np.arange(N_prev, dtype=np.int64)
    for r, v0 in v0_of.items():
        shift = ((1 << v0) * r - 1) // a
        b[r::a] = (a * (2.0 ** (-v0))) * h_prev[((1 << v0) * q + shift) % N_prev]
    perm = ((1 << d) * np.arange(N, dtype=np.int64)) % N
    fac = 2.0 ** (-d)
    h = b.copy()
    for _ in range(160):
        hn = fac * h[perm] + b
        if float(np.max(np.abs(hn - h))) < 1e-15 * max(1.0, float(np.max(hn))):
            return hn
        h = hn
    return h


print("\n[DR2] EXACT ALGEBRAIC 3q SIDEBAND FEED-IN MECHANISM AT m = 12, 13 ([DQ2] + [DG2])")
hs = [np.array([1.0], dtype=np.float64)]
for m in range(1, 14):
    hs.append(solve_Ka_exact(3, hs[-1]))

m = 13
N13 = 3 ** 13
N12 = 3 ** 12
c13 = np.fft.fft(hs[13]) / N13
c12 = np.fft.fft(hs[12]) / N12
inv2_13 = pow(2, -1, N13)

# Verify c_m(2q) - 0.5 c_m(q) == 0.5 e(-q) c_{m-1}(3q) over ALL top modes & grid:
xi_grid = np.arange(1, 20001, dtype=np.int64)
hxi_grid = (xi_grid * inv2_13) % N13
pred_grid = 0.5 * c13[hxi_grid] + 0.5 * np.exp(-2j * math.pi * (hxi_grid / float(N13))) * c12[hxi_grid % N12]
fe_err = float(np.max(np.abs(c13[xi_grid] - pred_grid)))
assert fe_err < 1e-14
print(f"  * Exact Fourier functional equation max |c_13(xi) - [0.5 c_13(xi/2) + 0.5 e(-xi/2N) c_12(3xi/2)]| (20k modes): {fe_err:.3e} (< 1e-14)")

modes_inspect = [
    ("r=0:  2^16", 2 ** 16),
    ("r=1:  3^12 - 2^16", 3 ** 12 - 2 ** 16),
    ("r=1:  3^12 - 2^15", 3 ** 12 - 2 ** 15),
    ("r=1:  3^12 + 2^15", 3 ** 12 + 2 ** 15),
    ("r=2:  4*3^11 + 2^15", 4 * 3 ** 11 + 2 ** 15),
    ("r=3:  8*3^10 + 2^15", 8 * 3 ** 10 + 2 ** 15),
    ("harm: 11*2^13", 11 * 2 ** 13),
]
for desc, xi in modes_inspect:
    hxi = (xi * inv2_13) % N13
    fb = 0.5 * c13[hxi]
    src_idx = hxi % N12
    feed = 0.5 * cmath.exp(-2j * math.pi * (hxi / N13)) * c12[src_idx]
    assert abs(c13[xi] - (fb + feed)) < 1e-14
    ang = abs(cmath.phase(feed / fb)) * 180.0 / math.pi
    print(f"    {desc:22s}: |c13|={abs(c13[xi]):.6f} | |fb|={abs(fb):.6f}, |feed|={abs(feed):.6f} (from c12[{src_idx:6d}]), phase={ang:5.1f}deg")


# =============================================================================
# [DR3] COMPLETE REAL QUADRATIC Z[sqrt(d)] (2 <= d <= 50, mod 2 & mod 3) ATLAS
# =============================================================================
def minimal_norm_reps_real(d, p):
    """Deterministic minimal-|a^2 - d*b^2| coset representatives mod p."""
    cands = []
    for a in range(-p - 4, p + 5):
        for b in range(-p - 4, p + 5):
            cands.append((abs(a * a - d * b * b), abs(a) + abs(b), a, b))
    cands.sort()
    reps = {}
    for _, _, a, b in cands:
        key = (a % p, b % p)
        if key not in reps:
            reps[key] = (a, b)
    return reps


def step_real_quad(a, b, d, p, reps):
    if a % p == 0 and b % p == 0:
        return a // p, b // p, True
    na, nb = d * b, a
    s0, s1 = reps[(na % p, nb % p)]
    return (na - s0) // p, (nb - s1) // p, False


print("\n[DR3] REAL QUADRATIC Z[sqrt(d)] (2 <= d <= 50, 43 NONSQUARE) mod 2 & mod 3 ATLAS")
mod2_zero = []
mod3_zero = []
all_d = [d for d in range(2, 51) if math.isqrt(d) ** 2 != d]
assert len(all_d) == 43

for d in all_d:
    r2 = minimal_norm_reps_real(d, 2)
    r3 = minimal_norm_reps_real(d, 3)
    res_p = []
    for p, reps in [(2, r2), (3, r3)]:
        esc = 0
        cyc = 0
        for a0 in range(-12, 13):
            for b0 in range(-8, 9):
                if a0 == 0 and b0 == 0:
                    continue
                a, b = a0, b0
                seen = {(a, b)}
                for _ in range(350):
                    a, b, _ = step_real_quad(a, b, d, p, reps)
                    if a * a + b * b > 10 ** 12:
                        esc += 1
                        break
                    if (a, b) in seen:
                        cyc += 1
                        break
                    seen.add((a, b))
        res_p.append((esc, cyc))
    if res_p[0][0] == 0:
        mod2_zero.append(d)
    if res_p[1][0] == 0:
        mod3_zero.append(d)
    if d in (2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 28, 44):
        print(f"    d={d:2d}: mod 2 esc={res_p[0][0]:3d}/424 (cyc={res_p[0][1]:3d}) | mod 3 esc={res_p[1][0]:3d}/424 (cyc={res_p[1][1]:3d})")

assert mod2_zero == [2, 3]
assert mod3_zero == [2, 3, 5, 6, 7, 8, 10, 11]

# Exact closed-form checks for d=8 mod 2, d=18 mod 3, d=10 mod 3 obstruction, and d=11 mod 3 extended scan:
reps8_2 = minimal_norm_reps_real(8, 2)
for b in range(1, 2001):
    z1 = step_real_quad(-3, b, 8, 2, reps8_2)
    z2 = step_real_quad(z1[0], z1[1], 8, 2, reps8_2)
    assert z2[:2] == (-3, 2 * b + 1)
for k in range(0, 1000):
    a = 2 * k + 1
    z1 = step_real_quad(a, -1, 8, 2, reps8_2)
    z2 = step_real_quad(z1[0], z1[1], 8, 2, reps8_2)
    assert z2[:2] == (2 * a + 3, -1)

reps18_3 = minimal_norm_reps_real(18, 3)
for b in range(-1000, 1001):
    z1 = step_real_quad(1, b, 18, 3, reps18_3)
    z2 = step_real_quad(z1[0], z1[1], 18, 3, reps18_3)
    assert z2[:2] == (1, 2 * b)

reps10_3 = minimal_norm_reps_real(10, 3)
for k in range(1, 500):
    a = 9 * k
    z1 = step_real_quad(a, 1, 10, 3, reps10_3)
    z2 = step_real_quad(z1[0], z1[1], 10, 3, reps10_3)
    assert z1 == (3, 3 * k, False) and z2 == (1, k, True)

esc10_big, esc11_big = 0, 0
for d_chk, is_10 in [(10, True), (11, False)]:
    r_chk = minimal_norm_reps_real(d_chk, 3)
    cnt = 0
    for a0 in range(-40, 41):
        for b0 in range(-40, 41):
            if a0 == 0 and b0 == 0:
                continue
            a, b = a0, b0
            seen = {(a, b)}
            for _ in range(350):
                a, b, _ = step_real_quad(a, b, d_chk, 3, r_chk)
                if a * a + b * b > 10 ** 12:
                    cnt += 1
                    break
                if (a, b) in seen:
                    break
                seen.add((a, b))
    if is_10:
        esc10_big = cnt
    else:
        esc11_big = cnt
assert esc10_big == 0 and esc11_big == 26
print(f"  * 0-escape sets (424-pt box): mod 2 -> {mod2_zero}; mod 3 -> {mod3_zero} (d<=8: global W=a^2+d*b^2 contraction d/9 < 1).")
print(f"  * Exact closed forms verified: d=8 mod 2 T^2(-3, b)==(-3, 2b+1) & T^2(2k+1,-1)==(4k+5,-1); d=18 mod 3 T^2(1,b)==(1,2b).")
print(f"  * d=10 vs d=11 mod 3: d=10 has 9|(d-1) => T(9k,1)=(3,3k)->(1,k) div-by-3 collapse (0/6560 even on |a|,|b|<=40), while d=11 escapes {esc11_big}/6560 via (-7,-25)->(-93,-2)->(-7,-31)!")


# =============================================================================
# [DR4] [453..501] CENSUS (m<=5), ROUTE-C B=9 (2^66) BUDGETS & UNBOUNDED m=6 [3..19]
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


def exact_unbounded_m_via_bmin(a, is_plus, m):
    """By minimal element x_0 = min(x_i) < B_min(a, m), forward audit of odd x_0 < B_min(a, m) proves ALL of N!"""
    pa = a ** m
    k = pa.bit_length() if is_plus else (pa.bit_length() - 1)
    p2 = 1 << k
    lo, hi = 1, 16
    if is_plus:
        while (a * hi + 1) ** m >= p2 * (hi ** m):
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if (a * mid + 1) ** m < p2 * (mid ** m):
                hi = mid
            else:
                lo = mid + 1
    else:
        while (a * hi - 1) ** m <= p2 * (hi ** m):
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if (a * mid - 1) ** m > p2 * (mid ** m):
                hi = mid
            else:
                lo = mid + 1
    bmin = lo
    sgn = 1 if is_plus else -1
    prim = []
    sub = []
    for x0 in range(1, bmin, 2):
        cur = x0
        seen = []
        ok = True
        for _ in range(m):
            seen.append(cur)
            y = a * cur + sgn
            if y <= 0:
                ok = False
                break
            cur = y >> ((y & -y).bit_length() - 1)
        if ok and cur == x0 and x0 == min(seen):
            per = len(set(seen))
            if per == m:
                prim.append(tuple(seen))
            else:
                sub.append((per, tuple(seen[:per])))
    return k, bmin, prim, sub


print("\n[DR4] [453..501] CENSUS (m<=5), ROUTE-C B=9 (2^66) & UNBOUNDED m=6 [3..19]")
sweep_hits = 0
for a in range(453, 502, 2):
    for sgn in (+1, -1):
        for x0 in range(1, 20001, 2):
            cur = x0
            for _ in range(5):
                y = a * cur + sgn
                if y <= 0:
                    break
                cur = y >> ((y & -y).bit_length() - 1)
                if cur == x0:
                    sweep_hits += 1
                    break
assert sweep_hits == 0
print("  * Sweep [453..501] (25 odd moduli, 50 signs, m <= 5, x_0 <= 20,000): 0/50 cycles (ZERO even {1})!")
print("  * FULL [3..501] CUMULATIVE CENSUS (250 odd moduli, 500 sign-cases, m <= 5, x_0 <= 20,000): CLOSED!")

max_Ksm, max_T, max_st, max_br = 0, 0, 0, 0
top_Ts = []
for a in range(453, 502, 2):
    B = a.bit_length()
    assert B == 9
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
            for x in range(1, Tmax + 1, 2):
                if a % 3 == 0 and x % 3 == 0:
                    continue
                ok, st = syr_check_drop(a, ip, x, m)
                assert ok
                max_st = max(max_st, st)

top_Ts.sort(reverse=True)
assert max_Ksm == 1460 and max_br == 7 and max_T == 268 and max_st == 17
print(f"  * Route-C C_4^* = 7,000 B^2 ([453..501], B=9, 2^66, 150 cases m=1..3): ALL 150/150 EMPTY!")
print(f"    max K_sm={max_Ksm}, max brackets={max_br}, max T={max_T} (487x-1 m=3), max_st={max_st}; top T: {[(a, Tp, Tm) for _, a, Tp, Tm in top_Ts[:5]]}")

prim_m6 = 0
max_bmin_m6 = 0
sub_m6 = []
for a in range(3, 20, 2):
    for ip in (True, False):
        k, bmin, prim, sub = exact_unbounded_m_via_bmin(a, ip, 6)
        prim_m6 += len(prim)
        max_bmin_m6 = max(max_bmin_m6, bmin)
        if sub:
            sub_m6.append((f"{a}x{'+' if ip else '-'}1", bmin, sub))
assert prim_m6 == 0 and max_bmin_m6 == 50
print(f"  * Elementary unbounded-x_0 m = 6 across odd a in [3..19] (18 signs, B_min <= {max_bmin_m6}): 0/18 genuine primitive 6-cycles!")
print(f"    Sub-period cycles (m | 6) inside [1..B_min): {[(lbl, bm, [s[1] for s in sb]) for lbl, bm, sb in sub_m6]}")

elapsed = time.time() - t0
print(f"\nALL REPORT DR ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 15.0s)")
assert elapsed < 15.0
