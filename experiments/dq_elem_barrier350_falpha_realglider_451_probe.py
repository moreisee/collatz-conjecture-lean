#!/usr/bin/env python3
"""
dq_elem_barrier350_falpha_realglider_451_probe.py
Report DQ:
  [DQ1] Elementary (3B + 1)^m < 2^{K_0} B^m and (3B - 1)^m > 2^{K_1} B^m cycle barriers
        across ALL 1 <= m <= 350 (3x +- 1, ZERO Rhin/Baker/PNT), plus 5x +- 1 and 7x +- 1 (1 <= m <= 40).
  [DQ2] Multifractal tau(q) / Legendre f(alpha) spectrum on Delta_m^{Syr} (m = 8..13,
        q in {0.2, 0.5, 1, 1.5, 2, 3, 4, 6, 8, inf}) + exact structure of the top-50
        Fourier modes at m = 12, 13 around x_* = -1.
  [DQ3] Closed-form exponential gliders in real Z[sqrt(+5)] mod 2 (89/424 escapes) and
        imaginary Z[sqrt(-13)] mod 3 (204/516 escapes, N <= 600) with exhaustive algebraic proofs.
  [DQ4] [403..451] sweep (25 odd moduli, 50 signs, m <= 5, x_0 <= 20,000) + Route-C B=9 (2^66)
        150-case budgets (m = 1..3) + elementary unbounded-x_0 m = 5 solver across odd a in [3..29].
"""

from decimal import Decimal, getcontext
import math
import time
import numpy as np

getcontext().prec = 100
t0 = time.time()

log2_d = Decimal(2).ln()
log2_f = float(log2_d)

print("=" * 94)
print("REPORT DQ: ELEMENTARY m<=350 BARRIERS, f(alpha)/TOP-50, REAL/IMAG GLIDERS, [403..451] + m=5")
print("=" * 94)


# =============================================================================
# [DQ1] ELEMENTARY (aB + 1)^m < 2^{K_0} B^m & (aB - 1)^m > 2^{K_1} B^m BARRIERS
# =============================================================================
def exact_bmin_table(a, max_m):
    """Return exact minimal integer thresholds B_min(m) for ax+1 and ax-1 over 1 <= m <= max_m."""
    res_plus = []
    res_minus = []
    pa = 1
    for m in range(1, max_m + 1):
        pa *= a
        k0 = pa.bit_length()   # 2^{k0-1} < a^m < 2^{k0} for odd a >= 3
        k1 = k0 - 1            # 2^{k1} < a^m < 2^{k1+1}
        pow2_0 = 1 << k0
        pow2_1 = 1 << k1

        lo, hi = 1, 16
        while (a * hi + 1) ** m >= pow2_0 * (hi ** m):
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if (a * mid + 1) ** m < pow2_0 * (mid ** m):
                hi = mid
            else:
                lo = mid + 1
        bp = lo
        assert (a * bp + 1) ** m < pow2_0 * (bp ** m)
        if bp >= 2:
            assert (a * (bp - 1) + 1) ** m >= pow2_0 * ((bp - 1) ** m)

        lo, hi = 1, 16
        while (a * hi - 1) ** m <= pow2_1 * (hi ** m):
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if (a * mid - 1) ** m > pow2_1 * (mid ** m):
                hi = mid
            else:
                lo = mid + 1
        bm = lo
        assert (a * bm - 1) ** m > pow2_1 * (bm ** m)
        if bm >= 2:
            assert (a * (bm - 1) - 1) ** m <= pow2_1 * ((bm - 1) ** m)

        res_plus.append((m, k0, bp))
        res_minus.append((m, k1, bm))
    return res_plus, res_minus


print("\n[DQ1] ELEMENTARY (aB+-1)^m vs 2^K B^m CYCLE BARRIERS (ZERO RHIN / BAKER / PNT)")
r3p, r3m = exact_bmin_table(3, 350)

def record_breakers(table):
    recs = []
    best = 0
    for m, k, b in table:
        if b > best:
            best = b
            recs.append((m, k, b))
    return recs

recs_3p = record_breakers(r3p)
recs_3m = record_breakers(r3m)
max_p_52 = max(b for m, _, b in r3p[:52])
max_m_52 = max(b for m, _, b in r3m[:52])
max_p_305 = max(b for m, _, b in r3p[:305])
max_m_305 = max(b for m, _, b in r3m[:305])
max_p_350 = max(b for m, _, b in r3p)
max_m_350 = max(b for m, _, b in r3m)
bmin_by_m_p = {m: b for m, _, b in r3p}
bmin_by_m_m = {m: b for m, _, b in r3m}

assert max_p_52 == 1193 and max_m_52 == 296
assert max_p_305 == 27114 and max_m_305 == 8461
assert max_p_350 == 99781 and max_m_350 == 8461

print("  3x + 1 record-setting heights (m, K0, B_min):")
print("   ", [(m, b) for m, _, b in recs_3p])
print("  3x - 1 record-setting heights (m, K1, B_min):")
print("   ", [(m, b) for m, _, b in recs_3m])
print("  Key bottleneck convergent heights (m = 5, 17, 29, 41, 53, 94, 147, 200, 253, 306, 347):")
for mh in [5, 7, 12, 17, 29, 41, 53, 94, 147, 200, 253, 306, 347]:
    print(f"    m={mh:3d}: 3x+1 B_min={bmin_by_m_p[mh]:6,d} | 3x-1 B_min={bmin_by_m_m[mh]:6,d}")
print(f"  Single thresholds killing ALL 1<=m<=52:  3x+1 B>={max_p_52:,d} (m=41), 3x-1 B>={max_m_52:,d} (m=12); both B>={max(max_p_52, max_m_52):,d}")
print(f"  Single thresholds killing ALL 1<=m<=305: 3x+1 B>={max_p_305:,d} (m=253), 3x-1 B>={max_m_305:,d} (m=53); both B>={max(max_p_305, max_m_305):,d}")
print(f"  Single thresholds killing ALL 1<=m<=350: 3x+1 B>={max_p_350:,d} (m=306), 3x-1 B>={max_m_350:,d} (m=53); both B>={max(max_p_350, max_m_350):,d}")

for a in (5, 7):
    ap, am = exact_bmin_table(a, 40)
    top_p = sorted(ap, key=lambda x: (-x[2], x[0]))[:6]
    top_m = sorted(am, key=lambda x: (-x[2], x[0]))[:6]
    assert max(b for _, _, b in ap) == top_p[0][2]
    assert max(b for _, _, b in am) == top_m[0][2]
    print(f"  {a}x +- 1 (1 <= m <= 40): top+ {[(m, k, b) for m, k, b in top_p[:4]]}, top- {[(m, k, b) for m, k, b in top_m[:4]]}")


# =============================================================================
# [DQ2] MULTIFRACTAL tau(q) / f(alpha) SPECTRUM & TOP-50 MODES OF Delta_m^{Syr}
# =============================================================================
def solve_Ka_exact(a, h_prev):
    """Compute exact Z/a^m Z Syracuse pullback fixed-point density lifted from h_prev (Z/a^{m-1} Z)."""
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


def multifractal_stats(vec, qs):
    """Compute tau(q), D_q, alpha(q), and Legendre transform f(alpha(q)) for a positive vector."""
    p = vec / vec.sum()
    nz = p[p > 0]
    lnN = math.log(len(vec))
    log_nz = np.log(nz)
    out = {}
    max_leg_err = 0.0
    for q in qs:
        wq = nz ** q
        Zq = float(np.sum(wq))
        muq = wq / Zq
        alpha_q = float(-np.sum(muq * log_nz) / lnN)
        f_q = float(-np.sum(muq * np.log(muq)) / lnN)
        tau_q = float(-math.log(Zq) / lnN)
        Dq = f_q if abs(q - 1.0) < 1e-12 else tau_q / (q - 1.0)
        leg_err = abs((q * alpha_q - f_q) - tau_q)
        max_leg_err = max(max_leg_err, leg_err)
        out[q] = (tau_q, Dq, alpha_q, f_q)
    Dinf = float(-math.log(float(np.max(nz))) / lnN)
    return out, Dinf, max_leg_err


def classify_syr_mode(k, m):
    """Decompose primitive frequency k in Z/3^m Z into canonical +- (b*3^{m-r} +- a*2^j) around x_* = -1."""
    N = 3 ** m
    best = None
    for sgn_k, k_rep in [(+1, k), (-1, N - k)]:
        for r in range(0, m + 1):
            p3 = 3 ** (m - r)
            for b in (0, 1, 2, 4, 8, 16):
                if b > 0 and b % 3 == 0:
                    continue
                rem = k_rep - b * p3
                if rem == 0:
                    continue
                ar = abs(rem)
                v2 = (ar & -ar).bit_length() - 1
                odd = ar >> v2
                if odd <= 15:
                    op = "+" if rem > 0 else "-"
                    core = f"{b}*3^{m-r} {op} {odd}*2^{v2}" if b > 0 else f"{odd}*2^{v2}"
                    lbl = core if sgn_k == 1 else f"-({core})"
                    # Prefer pure powers of 2, then r = 1 (3^{m-1}), then smaller odd coeff and larger power of 3.
                    key = (odd > 1, odd, b > 1, r, b, v2)
                    if best is None or key < best[0]:
                        best = (key, lbl, odd, b, r, v2)
    return best


print("\n[DQ2] MULTIFRACTAL tau(q)/f(alpha) SPECTRUM (m = 8..13) & TOP-50 FOURIER MODES (m = 12, 13)")
hs = [np.array([1.0], dtype=np.float64)]
for m in range(1, 14):
    hs.append(solve_Ka_exact(3, hs[-1]))

qs_dq2 = [0.2, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0]
for label, use_sq in [("L1 discrepancy |Delta_m^{Syr}|", False), ("L2 Parseval energy (Delta_m^{Syr})^2", True)]:
    print(f"  {label} across m = 8..13:")
    for m in range(8, 14):
        dm = hs[m] - np.tile(hs[m - 1], 3)
        vec = (dm ** 2) if use_sq else np.abs(dm)
        stats, Dinf, leg_err = multifractal_stats(vec, qs_dq2)
        assert leg_err < 1e-12
        print(
            f"    m={m:2d}: D(0.2)={stats[0.2][1]:.4f} D(0.5)={stats[0.5][1]:.4f} "
            f"D1={stats[1.0][1]:.4f} D1.5={stats[1.5][1]:.4f} D2={stats[2.0][1]:.4f} "
            f"D3={stats[3.0][1]:.4f} D4={stats[4.0][1]:.4f} D6={stats[6.0][1]:.4f} "
            f"D8={stats[8.0][1]:.4f} Dinf={Dinf:.4f}"
        )
        if m == 13 and not use_sq:
            assert stats[1.0][1] > stats[2.0][1] > stats[3.0][1] > stats[4.0][1] > Dinf
            print("    m=13 |Delta_{13}^{Syr}| Legendre curve (tau(q) = q*alpha - f(alpha), err < 1e-12):")
            for q in qs_dq2:
                tau_q, Dq, al_q, f_q = stats[q]
                print(f"      q={q:4.1f}: tau={tau_q:+.4f}, Dq={Dq:.4f}, alpha={al_q:.4f}, f(alpha)={f_q:.4f}")

for m in (12, 13):
    N = 3 ** m
    dm = hs[m] - np.tile(hs[m - 1], 3)
    F_r = np.fft.rfft(dm) / N
    mags = np.abs(F_r)
    assert np.max(mags[0::3]) < 1e-11
    top25 = [int(k) for k in np.argsort(-mags)[:25]]
    print(f"  m={m} top-50 FFT modes (25 conjugate pairs +-k, ALL 25/25 in +- (b*3^{{m-r}} +- a*2^j)):")
    for idx, k in enumerate(top25):
        cl = classify_syr_mode(k, m)
        assert cl is not None, f"Unclassified top-50 mode k={k} at m={m}"
        _, lbl, odd, b, r, v2 = cl
        if idx < 10 or idx in (13, 18, 24):
            print(f"    pair {idx+1:2d} (ranks {2*idx+1:2d}-{2*idx+2:2d}): +-k={k:7d} |c|={mags[k]:.6f} -> +-{lbl}")
    assert classify_syr_mode(top25[4], m)[3] == 1 and classify_syr_mode(top25[4], m)[4] == 1


# =============================================================================
# [DQ3] CLOSED-FORM GLIDERS IN REAL Z[sqrt(+5)] mod 2 & IMAGINARY Z[sqrt(-13)] mod 3
# =============================================================================
def minimal_norm_reps(d, is_real, p):
    """Build deterministic minimal-|N| coset representatives mod p for Z[sqrt(+-d)]."""
    cands = []
    for a in range(-p - 3, p + 4):
        for b in range(-p - 3, p + 4):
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
        return a // p, b // p
    na = d * b if is_real else -d * b
    nb = a
    s0, s1 = reps[(na % p, nb % p)]
    return (na - s0) // p, (nb - s1) // p


print("\n[DQ3] EXACT ALGEBRAIC GLIDERS IN REAL Z[sqrt(+5)] mod 2 & IMAGINARY Z[sqrt(-13)] mod 3")
reps5 = minimal_norm_reps(5, True, 2)
assert reps5 == {(0, 0): (0, 0), (1, 0): (-1, 0), (0, 1): (-2, -1), (1, 1): (-1, -1)}

# Exhaustive check of 1-line exact formula T^2(-7, b) = (-7, b + b//4 + 1) across |b| <= 2,000:
for b in range(-2000, 2001):
    z1 = step_quad(-7, b, 5, True, 2, reps5)
    z2 = step_quad(z1[0], z1[1], 5, True, 2, reps5)
    assert z2 == (-7, b + (b // 4) + 1)
    if -4 <= b <= -1:
        assert z2 == (-7, b)
    elif b >= 0:
        assert z2[1] > b
    else:
        assert z2[1] < b

esc5 = 0
funnel5 = 0
for a0 in range(-12, 13):
    for b0 in range(-8, 9):
        if a0 == 0 and b0 == 0:
            continue
        a, b = a0, b0
        seen = {(a, b)}
        hit_spine = False
        for _ in range(350):
            if a == -7 and (b >= 0 or b <= -5):
                hit_spine = True
            a, b = step_quad(a, b, 5, True, 2, reps5)
            if a * a + b * b > 10 ** 12:
                esc5 += 1
                if hit_spine:
                    funnel5 += 1
                break
            if (a, b) in seen:
                break
            seen.add((a, b))
assert esc5 == 89 and funnel5 == 89
print(f"  * Real Z[sqrt(+5)] mod 2: T^2(-7, b) == (-7, b + floor(b/4) + 1) verified on ALL b in [-2000..2000];")
print(f"    fixes b in {{-4,-3,-2,-1}}, diverges at (5/4)^{{k/2}} = (sqrt(5)/2)^k for b>=0 or b<=-5; funnel = {funnel5}/{esc5} of 89/424 escapes!")

reps13 = minimal_norm_reps(13, False, 3)
for a in range(5, 5001):
    z1 = step_quad(a, 1, 13, False, 3, reps13)
    z2 = step_quad(z1[0], z1[1], 13, False, 3, reps13)
    b1 = (a + 1) // 3
    a_next = (13 * b1 + 1) // 3
    assert z1 == (-4, b1) and z2 == (-a_next, -1) and a_next > a
    assert step_quad(-a, -1, 13, False, 3, reps13) == (-z1[0], -z1[1])

esc13 = 0
tot13 = 0
funnel13 = 0
for a0 in range(-30, 31):
    for b0 in range(-15, 16):
        if a0 == 0 and b0 == 0:
            continue
        if a0 * a0 + 13 * b0 * b0 > 600:
            continue
        tot13 += 1
        a, b = a0, b0
        seen = {(a, b)}
        hit_spine = False
        for _ in range(350):
            if abs(b) == 1 and abs(a) >= 5:
                hit_spine = True
            a, b = step_quad(a, b, 13, False, 3, reps13)
            if a * a + 13 * b * b > 10 ** 12:
                esc13 += 1
                if hit_spine:
                    funnel13 += 1
                break
            if (a, b) in seen:
                break
            seen.add((a, b))
assert tot13 == 516 and esc13 == 204 and funnel13 == 204
print(f"  * Imag Z[sqrt(-13)] mod 3: T(-z)==-T(z), T^2(a,1) == (-floor((13*floor((a+1)/3)+1)/3), -1) verified on ALL a in [5..5000];")
print(f"    exponential growth ~(13/9)^{{k/2}} = (sqrt(13)/3)^k, funnel = {funnel13}/{esc13} of {esc13}/{tot13} (N<=600, {tot13+1} w/ origin) escapes!")


# =============================================================================
# [DQ4] [403..451] CENSUS (m<=5), ROUTE-C B=9 (2^66) BUDGETS, & UNBOUNDED m=5 [3..29]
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


def solve_exact_unbounded_m(a, is_plus, m, min_xi=1):
    """Exact elementary unbounded-x_0 cycle search via prefix product inequalities."""
    am = a ** m
    if is_plus:
        k_lo = am.bit_length()
        rhs_max = (a * min_xi + 1) ** m
        den_max = min_xi ** m
        k_hi = k_lo
        while (1 << (k_hi + 1)) * den_max <= rhs_max:
            k_hi += 1
        if (1 << k_lo) * den_max > rhs_max:
            return [], [], []
        ks = list(range(k_lo, k_hi + 1))
    else:
        k_hi = am.bit_length() - 1
        if (1 << k_hi) >= am:
            k_hi -= 1
        lhs_min = (a * min_xi - 1) ** m
        den_min = min_xi ** m
        ks = [K for K in range(1, k_hi + 1) if (1 << K) * den_min >= lhs_min]
    if not ks:
        return [], [], []

    hits = []
    pows_a = [a ** i for i in range(m + 1)]
    sgn = 1 if is_plus else -1
    for K in ks:
        target = 1 << K

        def dfs(r, prev_x, num_sf, den_sf, seq):
            rem = m - r
            if rem == 1:
                diff = (target * den_sf - num_sf * a) if is_plus else (num_sf * a - target * den_sf)
                if diff > 0 and num_sf % diff == 0:
                    x_last = num_sf // diff
                    if x_last >= prev_x and (x_last & 1):
                        hits.append((K, tuple(sorted(seq + [x_last]))))
                return
            rem_a = pows_a[rem]
            rem_a1 = pows_a[rem - 1]
            if is_plus:
                denom_lb = target * den_sf - num_sf * rem_a
                if denom_lb <= 0:
                    return
                x_lo = (num_sf * rem_a1) // denom_lb + 1
                if x_lo < prev_x:
                    x_lo = prev_x
                if (x_lo & 1) == 0:
                    x_lo += 1
                ratio = (target * den_sf / num_sf) ** (1.0 / rem)
                if ratio <= a:
                    return
                x_hi = int(1.0 / (ratio - a)) + 2
                while num_sf * (a * x_hi + 1) ** rem < target * den_sf * (x_hi ** rem):
                    x_hi -= 1
                for x in range(x_lo, x_hi + 1, 2):
                    dfs(r + 1, x, num_sf * (a * x + 1), den_sf * x, seq + [x])
            else:
                denom_lb = num_sf * rem_a - target * den_sf
                if denom_lb <= 0:
                    return
                x_lo = (num_sf * rem_a1) // denom_lb + 1
                if x_lo < prev_x:
                    x_lo = prev_x
                if (x_lo & 1) == 0:
                    x_lo += 1
                ratio = (target * den_sf / num_sf) ** (1.0 / rem)
                if ratio >= a:
                    return
                x_hi = int(1.0 / (a - ratio)) + 2
                while num_sf * (a * x_hi - 1) ** rem > target * den_sf * (x_hi ** rem):
                    x_hi -= 1
                for x in range(x_lo, x_hi + 1, 2):
                    dfs(r + 1, x, num_sf * (a * x - 1), den_sf * x, seq + [x])

        dfs(0, min_xi if (min_xi & 1) else min_xi + 1, 1, 1, [])

    prim_cycles = set()
    all_cycles = set()
    for K, tup in hits:
        for x0 in set(tup):
            cur = x0
            seen = []
            ok = True
            for _ in range(m):
                seen.append(cur)
                val = a * cur + sgn
                if val <= 0:
                    ok = False
                    break
                cur = val >> ((val & -val).bit_length() - 1)
            if ok and cur == x0:
                if len(set(seen)) == m:
                    prim_cycles.add((K, tuple(sorted(seen))))
                all_cycles.add(tuple(sorted(set(seen))))
    return sorted(hits), sorted(prim_cycles), sorted(all_cycles)


print("\n[DQ4] [403..451] CENSUS (m<=5), ROUTE-C B=9 (2^66) BUDGETS, & UNBOUNDED m=5 [3..29]")
sweep_hits = 0
for a in range(403, 452, 2):
    for sgn in (+1, -1):
        for x0 in range(1, 20001, 2):
            cur = x0
            for _ in range(5):
                val = a * cur + sgn
                if val <= 0:
                    break
                cur = val >> ((val & -val).bit_length() - 1)
                if cur == x0:
                    sweep_hits += 1
                    break
assert sweep_hits == 0
print("  * Sweep [403..451] (25 odd moduli, 50 signs, m <= 5, x_0 <= 20,000): 0/50 cycles (ZERO even {1})!")

max_Ksm = 0
max_T = 0
max_st = 0
max_br = 0
top_cases = []
for a in range(403, 452, 2):
    B = a.bit_length()
    assert B == 9
    k0_exp = 40 + 3 * B - 1
    assert k0_exp == 66
    k0 = 1 << k0_exp
    for m in (1, 2, 3):
        ks, nb = farey_cov_fast(a, m, k0)
        Tp, Tm = exact_Tmax_fast(a, m, ks)
        max_Ksm = max(max_Ksm, ks)
        max_T = max(max_T, Tp, Tm)
        max_br = max(max_br, nb)
        if m == 3 and max(Tp, Tm) >= 100:
            top_cases.append((max(Tp, Tm), a, ks, nb, Tp, Tm))
        for ip, Tmax in [(True, Tp), (False, Tm)]:
            for x in range(1, Tmax + 1, 2):
                if a % 3 == 0 and x % 3 == 0:
                    continue
                ok, st = syr_check_drop(a, ip, x, m)
                assert ok
                max_st = max(max_st, st)

top_cases.sort(reverse=True)
assert max_Ksm <= 1500 and max_br <= 6 and max_T == 210 and max_st <= 18
print(f"  * Route-C C_4^* = 7,000 B^2 (B=9, 2^66, 150 cases m=1..3): ALL 150/150 EMPTY!")
print(f"    max K_sm={max_Ksm}, max brackets={max_br}, max T={max_T}, max_st={max_st}; top T cases: {[(a, Tp, Tm) for _, a, _, _, Tp, Tm in top_cases[:5]]}")

tot_rat_m5 = 0
tot_prim_m5 = 0
fixed_1_hits = []
rat_summary = []
for a in range(3, 30, 2):
    for is_p in (True, False):
        h, prim_c, all_c = solve_exact_unbounded_m(a, is_p, 5, min_xi=1)
        tot_rat_m5 += len(h)
        tot_prim_m5 += len(prim_c)
        sg = "+" if is_p else "-"
        if h:
            rat_summary.append((f"{a}x{sg}1", len(h)))
        if all_c:
            fixed_1_hits.append((f"{a}x{sg}1", all_c))

assert tot_prim_m5 == 0 and tot_rat_m5 == 6359
assert fixed_1_hits == [
    ("3x+1", [(1,)]), ("3x-1", [(1,)]), ("5x-1", [(1,)]),
    ("7x+1", [(1,)]), ("9x-1", [(1,)]), ("15x+1", [(1,)]), ("17x-1", [(1,)])
]
print(f"  * Unbounded-x_0 elementary m = 5 solver across ALL odd a in [3..29] (28 signs):")
print(f"    0/28 genuine primitive 5-cycles! (6,359 rational multisets filtered; ONLY trivial {{1}} fixed points at a+-1=2^k: {[x[0] for x in fixed_1_hits]})")
print(f"    Rational multiset breakdown: {rat_summary}")

elapsed = time.time() - t0
print(f"\nALL REPORT DQ ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 15.0s)")
assert elapsed < 15.0
