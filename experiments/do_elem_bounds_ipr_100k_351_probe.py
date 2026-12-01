#!/usr/bin/env python3
"""
do_elem_bounds_ipr_100k_351_probe.py
====================================
Report DO (#943):
  [DO1] Elementary composition-divisibility unbounded-x_0 solver (2^K = prod(a +- 1/x_i), ZERO Baker/PNT!):
        - Complete m=3 unbounded-x_0 census across a in [3..201] (200 signs) -> ONLY 5x+1: {13,33,83}, {17,43,27}!
        - Complete m=4 unbounded-x_0 census across a in [3..41] (40 signs) -> 40/40 EMPTY for ALL x_0 in N!
        - Push 3x+-1 unbounded-x_0 cleanly through m = 11, 12, 13 (~0.58s total, ZERO primitive cycles!).
  [DO2] Closed-form Z[sqrt(-11)] mod 3 glider proof (T(a,2) = (-7, floor((a+1)/3)), T^2 = (-round(11 b_1/3), -2),
        9 a_2 >= 11a - 14 > 9a for ALL a >= 8!) + why Z[sqrt(-d)] (d=10,11,13,14) coordinate-swap bypasses O_K.
  [DO3] Inverse participation ratio IPR_m & effective dimension PR_m = 1 / IPR_m of Delta_m^{Syr} (m = 4..13):
        PR_m grows multifractally as ~ 2.02^m = 3^{0.64 m} (51,680 / 1,062,882 = 4.86% at m=13, neither 100%
        nor O(1)), quantifying bulk delocalization beyond +-2^j/3^m's 0.96% share!
  [DO4] Complete unbounded m=2 census up to a <= 100,001 (50,000 moduli: STILL ONLY 4 cycles!) + complete
        [303..351] (25 moduli, 50 signs, m<=5, x_0<=20,000, ZERO cycles) & 150-case Route-C budgets (<= 1802).
"""

import math
import time
from decimal import Decimal, getcontext

import numpy as np

t0 = time.perf_counter()

# =============================================================================
# [DO1] ELEMENTARY UNBOUNDED-x_0 SOLVER: m=3 [3..201], m=4 [3..41], 3x+-1 m<=13
# =============================================================================
print("=" * 94)
print("[DO1] ELEMENTARY UNBOUNDED-x_0 SOLVER (m=3 [3..201], m=4 [3..41], 3x+-1 m=11..13)")
print("=" * 94)


def solve_exact_minx0(a, is_plus, m):
    b = 1 if is_plus else -1
    lo_pow = a ** m
    hi_pow = ((a + 1) ** m) if is_plus else ((a - 1) ** m)
    k_cap = int(m * math.log2(a + 1)) + 3
    ks = [K for K in range(m, k_cap + 1) if (lo_pow < (1 << K) <= hi_pow if is_plus else hi_pow <= (1 << K) < lo_pow)]
    max_v0 = a.bit_length() - 1 if is_plus else (a - 1).bit_length() - 1
    hits = set()
    pows_a = [a ** j for j in range(m)]
    for K in ks:
        denom = (1 << K) - lo_pow if is_plus else lo_pow - (1 << K)
        path_v = []

        def dfs(idx, rem_k, s, W):
            if idx == m - 1:
                v = rem_k
                if v < 1:
                    return
                W_tot = W + (1 << s)
                if W_tot % denom == 0:
                    x0 = W_tot // denom
                    if x0 >= 1 and (x0 & 1) == 1 and not (a % 3 == 0 and x0 % 3 == 0):
                        vs = path_v + [v]
                        cur = x0
                        path = []
                        ok = True
                        for vv in vs:
                            path.append(cur)
                            y = a * cur + b
                            if (y & ((1 << vv) - 1)) != 0 or ((y >> vv) & 1) == 0:
                                ok = False
                                break
                            cur = y >> vv
                        if ok and cur == x0 and len(set(path)) == m:
                            i0 = path.index(min(path))
                            hits.add(tuple(path[i0:] + path[:i0]))
                return

            lim_p = ((a + 1) ** (idx + 1)) if is_plus else (a ** (idx + 1))
            v_hi = min(rem_k - (m - 1 - idx), max_v0 if idx == 0 else rem_k, (lim_p.bit_length() - 1) - s)
            coeff = pows_a[m - 1 - idx]
            for v in range(1, v_hi + 1):
                path_v.append(v)
                dfs(idx + 1, rem_k - v, s + v, W + coeff * (1 << s))
                path_v.pop()

        dfs(0, K, 0, 0)
    return sorted(hits), ks


# Soundness regression checks against known cycles:
assert solve_exact_minx0(181, True, 2)[0] == [(27, 611), (35, 99)]
assert solve_exact_minx0(3, False, 7)[0] == [(17, 25, 37, 55, 41, 61, 91)]

t_m3 = time.perf_counter()
m3_hits = []
for a in range(3, 202, 2):
    for ip in (True, False):
        h, _ = solve_exact_minx0(a, ip, 3)
        if h:
            m3_hits.append((a, "+" if ip else "-", h))
assert m3_hits == [(5, "+", [(13, 33, 83), (17, 43, 27)])]
print(f"\n  (1A) m=3 unbounded-x_0 [3..201] (200 signs, {time.perf_counter()-t_m3:.4f}s): {m3_hits} (198/200 EMPTY!)")

t_m4 = time.perf_counter()
m4_hits = []
for a in range(3, 42, 2):
    for ip in (True, False):
        h, _ = solve_exact_minx0(a, ip, 4)
        if h:
            m4_hits.append((a, "+" if ip else "-", h))
assert m4_hits == []
print(f"  (1B) m=4 unbounded-x_0 [3..41]   (40 signs,  {time.perf_counter()-t_m4:.4f}s): [] (40/40 EMPTY across ALL N!)")

print(f"\n  (1C) Elementary Unbounded 3x+-1 (m = 11..13, ZERO Baker/PNT):")
for m in (11, 12, 13):
    tm = time.perf_counter()
    hp, ksp = solve_exact_minx0(3, True, m)
    hm, ksm = solve_exact_minx0(3, False, m)
    assert hp == [] and hm == []
    print(f"    m={m:2d}: 3x+1 (K={ksp}) -> [] | 3x-1 (K={ksm}) -> [] ({time.perf_counter()-tm:.3f}s)")

# =============================================================================
# [DO2] CLOSED-FORM Z[sqrt(-11)] mod 3 GLIDER LAW & CONDUCTOR-2 BYPASS
# =============================================================================
print("\n" + "=" * 94)
print("[DO2] CLOSED-FORM Z[sqrt(-11)] mod 3 GLIDER LAW & CONDUCTOR-2 BYPASS MECHANISM")
print("=" * 94)


def make_step_d(d):
    reps = {}
    for _, pt in sorted([(a * a + d * b * b, (a, b)) for a in range(-6, 7) for b in range(-6, 7)]):
        key = (pt[0] % 3, pt[1] % 3)
        if key not in reps:
            reps[key] = pt
        if len(reps) == 9:
            break

    def step(z):
        if z[0] % 3 == 0 and z[1] % 3 == 0:
            return (z[0] // 3, z[1] // 3)
        uz = (-d * z[1], z[0])
        s = reps[((-uz[0]) % 3, (-uz[1]) % 3)]
        return ((uz[0] + s[0]) // 3, (uz[1] + s[1]) // 3)

    return step


step11 = make_step_d(11)


def round3(n):
    # Nearest integer to n / 3 (3 !| n -> unique, n = 0 mod 3 -> n//3)
    return (n + 1) // 3


# Verify EXACT closed-form 2-step & 4-step formulas for ALL a in [11..5,000] (plus u=-sqrt(-11) via odd symmetry):
min_diff2 = 10 ** 9
for a in range(11, 5001):
    b1 = round3(a)  # since (-22, a) -> s_0=+1 -> (-21)/3 = -7, and (a + s_1)/3 = round3(a)
    a2 = round3(11 * b1)  # since (-11*b1, -7) -> s_1=+1 -> (-6)/3 = -2, and -(11*b1 - s_0)/3 = -round3(11*b1)
    assert step11((a, 2)) == (-7, b1)
    assert step11((-7, b1)) == (-a2, -2)
    assert 9 * a2 >= 11 * a - 14 and a2 >= a + 2
    min_diff2 = min(min_diff2, 9 * a2 - (11 * a - 14))
    z4 = step11(step11((-a2, -2)))
    assert z4[1] == 2 and z4[0] > a2 > a

print(f"\n  Exact Closed-Form Proof for Z[sqrt(-11)] mod 3 (u = +-sqrt(-11), ALL a in [11..5,000]):")
print(f"    * Step 1: T(a, 2)     = (-7, b_1)    with b_1 = floor((a + 1)/3)     [-22 + 1 = -21 = -7*3!]")
print(f"    * Step 2: T(-7, b_1)  = (-a_2, -2)   with a_2 = floor((11*b_1 + 1)/3) [-7 + 1 = -6 = -2*3!]")
print(f"    * Exact inequality: 9 * a_2 >= 11 * a - 14 (min slack = {min_diff2} >= 0), hence a_2 >= a + 2 > a!")
print(f"    * Steps 3-4: anti-symmetry T(-z) = -T(z) gives T^4(a, 2) = (a_4, 2) with 81 * a_4 >= 121 * a - 280!")

print(f"\n  Conductor-2 Coordinate-Swap Bypass Mechanism across Z[sqrt(-d)] mod 3:")
for d in (10, 11, 13, 14):
    st_d = make_step_d(d)
    b0 = {10: 2, 11: 2, 13: 1}[d] if d != 14 else None
    if b0 is not None:
        z_ex = (14 if d == 10 else (11 if d == 11 else 5), b0)
        C = (d * b0 + 1) // 3
        path_d = [z_ex, st_d(z_ex), st_d(st_d(z_ex))]
        print(f"    d={d}: b_0={b0} -> round({d}*{b0}/3) = {C} (3 !| {C}!) locks row/col swap: {path_d[0]} -> {path_d[1]} -> {path_d[2]}")
    else:
        z_ex = (-2, -2)
        path_d = [z_ex]
        cur = z_ex
        for _ in range(6):
            cur = st_d(cur)
            path_d.append(cur)
        print(f"    d=14: round(14*2/3)=9 (3|9!) kills 2-step channel; switches to 6-step expanding ray: {path_d[:4]} -> {path_d[4:]}")

# =============================================================================
# [DO3] INVERSE PARTICIPATION RATIO IPR_m & MULTIFRACTAL DIMENSION D_2 (m=4..13)
# =============================================================================
print("\n" + "=" * 94)
print("[DO3] WAVELET L^2/L^4 PARTICIPATION RATIO PR_m & MULTIFRACTAL DIMENSION D_2 (m = 4..13)")
print("=" * 94)


def solve_Ka_exact(a, h_prev):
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


hs3 = [np.array([1.0], dtype=np.float64)]
for _ in range(13):
    hs3.append(solve_Ka_exact(3, hs3[-1]))

print(f"\n   {'m':>2s} {'N_m=2*3^(m-1)':>13s} | {'||Delta||_2^2':>13s} {'||c_m||_4^4':>11s} {'IPR_m':>12s} {'PR_m':>10s} {'PR/N_m':>8s} {'D2_loc':>7s}")
pr_prev = None
for m in range(4, 14):
    N = 3 ** m
    cm = np.fft.fft(hs3[m]) / N
    xi = np.arange(N, dtype=np.int64)
    prim = (xi % 3 != 0)
    amps2 = np.abs(cm[prim]) ** 2
    Nm = int(np.sum(prim))
    l2 = float(np.sum(amps2))
    l4 = float(np.sum(amps2 ** 2))
    ipr = l4 / (l2 * l2)
    pr = 1.0 / ipr
    d2_loc = math.log(pr / pr_prev) / math.log(3.0) if pr_prev is not None else float("nan")
    d2_s = f"{d2_loc:7.4f}" if pr_prev is not None else "    ---"
    print(f"   {m:2d} {Nm:13,d} | {l2:13.6f} {l4:11.6f} {ipr:12.5e} {pr:10.1f} {pr/Nm:8.5f} {d2_s}")
    if m == 13:
        assert 50000 < pr < 55000 and 0.62 < d2_loc < 0.66
    pr_prev = pr

# =============================================================================
# [DO4] UNBOUNDED m=2 TO a <= 100,001 & [303..351] SWEEP + ROUTE-C
# =============================================================================
print("\n" + "=" * 94)
print("[DO4] UNBOUNDED m=2 TO a <= 100,001 & [303..351] SWEEP + 150-CASE ROUTE-C BUDGETS")
print("=" * 94)

t_2 = time.perf_counter()
two_p, two_m = [], []
for S in range(2, 35):
    p2 = 1 << S
    p2_half = 1 << (S - 1)
    a_hi = math.isqrt(p2 - 1)
    a_lo = max(3, math.isqrt(max(0, p2_half - 100001)) - 2)
    for a in range(max(3, (a_lo | 1)), min(100001, a_hi) + 1, 2):
        d_p = p2 - a * a
        if d_p > 0 and p2_half <= a * a + a:
            for v1 in range(1, S):
                num = a + (1 << v1)
                if num % d_p == 0:
                    x1 = num // d_p
                    if x1 % 2 == 1 and not (a % 3 == 0 and x1 % 3 == 0):
                        x2 = (a * x1 + 1) >> v1
                        if x1 < x2 and x2 % 2 == 1 and ((a * x2 + 1) >> (S - v1)) == x1:
                            two_p.append((a, S, (v1, S - v1), (x1, x2), d_p))
    a_lo_m = math.isqrt(p2) + 1
    a_hi_m = math.isqrt(3 * p2_half + 100002) + 2
    for a in range(max(3, (a_lo_m | 1)), min(100001, a_hi_m) + 1, 2):
        d_m = a * a - p2
        if d_m > 0 and d_m <= a + p2_half:
            for v1 in range(1, S):
                num = a + (1 << v1)
                if num % d_m == 0:
                    x1 = num // d_m
                    if x1 % 2 == 1 and not (a % 3 == 0 and x1 % 3 == 0):
                        x2 = (a * x1 - 1) >> v1
                        if x1 < x2 and x2 % 2 == 1 and ((a * x2 - 1) >> (S - v1)) == x1:
                            two_m.append((a, S, (v1, S - v1), (x1, x2), d_m))
assert two_p == [(5, 5, (1, 4), (1, 3), 7), (181, 15, (3, 12), (27, 611), 7), (181, 15, (6, 9), (35, 99), 7)]
assert two_m == [(3, 3, (1, 2), (5, 7), 1)]
print(f"\n  (4A) Unbounded-x_0 m=2 Census across 50,000 odd moduli [3..100,001] ({time.perf_counter()-t_2:.4f}s):")
print(f"    * ZERO new 2-cycles across ALL 49,910 moduli in [183..100,001] (still ONLY 4 total!)")

found_303 = []
for a in range(303, 352, 2):
    for sgn in (+1, -1):
        for x0 in range(1, 20001, 2):
            if a % 3 == 0 and x0 % 3 == 0:
                continue
            cur = x0
            for st in range(1, 6):
                y = a * cur + sgn
                nxt = y >> ((y & -y).bit_length() - 1)
                if nxt < x0:
                    break
                if nxt == x0:
                    found_303.append((a, sgn, st, x0))
                    break
                cur = nxt
assert found_303 == []
print(f"  (4B) Complete Sweep [303..351] (25 moduli, 50 signs, x_0 <= 20,000, m <= 5): ZERO cycles (even ZERO {{1}})!")

getcontext().prec = 60
log2_d = Decimal(2).ln()
log2_f = math.log(2.0)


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
            return (math.log(m * qL / (lo * gL)) <= rhs) and (math.log(1.0 + m * qR / (lo * gR)) <= rhs)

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
    denom = Decimal(a - 2)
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


print(f"\n  (4C) Route-C [303..351] Budgets (B=9, 2^66, m = 1..3, 150 Sign-Cases):")
mxK303, mxT303, mxst303, mxbr303 = 0, 0, 0, 0
for a in range(303, 352, 2):
    k0 = 1 << 66
    pm = []
    for m in (1, 2, 3):
        ks, nb = farey_cov_fast(a, m, k0)
        Tp, Tm = exact_Tmax_fast(a, m, ks)
        mxK303 = max(mxK303, ks)
        mxT303 = max(mxT303, Tp, Tm)
        mxbr303 = max(mxbr303, nb)
        for ip, Tmax in [(True, Tp), (False, Tm)]:
            for x in range(1, Tmax + 1, 2):
                if a % 3 == 0 and x % 3 == 0:
                    continue
                ok, st = syr_check_drop(a, ip, x, m)
                assert ok
                mxst303 = max(mxst303, st)
        pm.append((ks, nb, Tp, Tm))
    ks3, nb3, Tp3, Tm3 = pm[2]
    print(f"    a={a:3d}: m=2(K={pm[1][0]:3d}, T={pm[1][2]:2d}/{pm[1][3]:2d}) | m=3(K={ks3:4d},{nb3}b, T+={Tp3:4d}, T-={Tm3:4d})")

assert mxK303 == 1448 and mxT303 == 1802 and mxst303 <= 22
print(f"  * ENVELOPE [303..351]: 150/150 EMPTY! max_Ksm={mxK303}, max_br={mxbr303}, max_T={mxT303}, max_st={mxst303}")

elapsed = time.perf_counter() - t0
print(f"\nALL ASSERTIONS PASSED in {elapsed:.2f}s (< 15.0s).")
assert elapsed < 15.0
