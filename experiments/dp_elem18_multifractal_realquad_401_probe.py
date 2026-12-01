#!/usr/bin/env python3
"""
dp_elem18_multifractal_realquad_401_probe.py
============================================
Report DP (#948):
  [DP1] Elementary unbounded-x_0 cycle prover pushed to record levels (ZERO Baker/Rhin/PNT!):
        - m=4 unbounded-x_0 across [43..101] (60 signs, 0.0003s) -> 60/60 EMPTY!
        - 3x+-1 unbounded-x_0 pushed through m = 14, 15, 16, 17, 18 (beating FamA's 279M convergent wall!):
          ALL EMPTY across ALL x_0 in N (with 3x-1 m=7 {17..91} regression verified!).
        - m=2 unbounded-x_0 pushed to a <= 250,001 (125,000 odd moduli: still ONLY 4 hits!) + exact
          modular proof that a = 2^r +- 1 never yields a primitive 2-cycle for any r >= 3.
  [DP2] Full Renyi multifractal spectrum D_q (q = 1, 2, 3, 4, inf) & 50%-energy mode count k50 of
        Delta_m^{Syr} (m = 6..13): D1 = 0.9198 > D2 = 0.6416 > D3 = 0.4628 > D4 = 0.4065 > Dinf = 0.3329;
        k50 = 84,468 / 1,062,882 (7.95%) at m=13; ternary intermodulation +-(3^{m-1} - 2^{j*}) at ranks 9-10!
  [DP3] Complete conductor-2 escape sweep (5 <= d <= 50 imaginary Z[sqrt(-d)] + 10 real Z[sqrt(+d)] mod 2, 3):
        verifies Z[sqrt(-5)], Z[sqrt(-7)], Z[sqrt(-8)] are the ONLY 0-escape imaginary rings in 5..50,
        while Pell-unit reps rewire real Z[sqrt(+10)], Z[sqrt(+11)] mod 3 to 0 escapes (vs Z[sqrt(+5)] mod 2 89/425)!
  [DP4] Complete [353..401] (25 moduli, 50 signs, m <= 5, x_0 <= 20,000, ZERO cycles) + 150-case Route-C budgets.
"""

import math
import time
from decimal import Decimal, getcontext

import numpy as np

t0 = time.perf_counter()

# =============================================================================
# [DP1] ELEMENTARY UNBOUNDED SOLVER: m=4 [43..101], 3x+-1 m=14..18, m=2 <= 250k
# =============================================================================
print("=" * 94)
print("[DP1] ELEMENTARY UNBOUNDED SOLVER (m=4 [43..101], 3x+-1 m=14..18, m=2 a <= 250,001)")
print("=" * 94)


def solve_exact_minx0(a, is_plus, m, min_xi=1):
    b = 1 if is_plus else -1
    lo_pow = a ** m
    num_bd = a * min_xi + b
    den_bd = min_xi
    k_cap = int(m * math.log2(a + 1)) + 3
    ks = []
    for K in range(m, k_cap + 1):
        pk = 1 << K
        if is_plus:
            if lo_pow < pk and pk * (den_bd ** m) <= (num_bd ** m):
                ks.append(K)
        else:
            if (num_bd ** m) <= pk * (den_bd ** m) and pk < lo_pow:
                ks.append(K)
    max_v0 = a.bit_length() - 1 if is_plus else (a - 1).bit_length() - 1
    hits = set()
    pows_a = [a ** j for j in range(m)]
    pref_sv = []
    for r in range(1, m):
        rhs = (num_bd ** r) if is_plus else (a ** r)
        lhs_den = (den_bd ** r) if is_plus else 1
        sv = int(r * math.log2(rhs / lhs_den)) + 2
        while (1 << sv) * lhs_den >= rhs:
            sv -= 1
        pref_sv.append(sv)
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
                    if x0 >= min_xi and (x0 & 1) == 1 and not (a % 3 == 0 and x0 % 3 == 0):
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

            v_hi = min(rem_k - (m - 1 - idx), max_v0 if idx == 0 else rem_k, pref_sv[idx] - s)
            coeff = pows_a[m - 1 - idx]
            for v in range(1, v_hi + 1):
                path_v.append(v)
                dfs(idx + 1, rem_k - v, s + v, W + coeff * (1 << s))
                path_v.pop()

        dfs(0, K, 0, 0)
    return sorted(hits), ks


assert solve_exact_minx0(3, False, 7, min_xi=5)[0] == [(17, 25, 37, 55, 41, 61, 91)]
assert solve_exact_minx0(181, True, 2)[0] == [(27, 611), (35, 99)]

tm4 = time.perf_counter()
m4_hits = []
for a in range(43, 102, 2):
    for ip in (True, False):
        h, _ = solve_exact_minx0(a, ip, 4)
        if h:
            m4_hits.append((a, "+" if ip else "-", h))
assert m4_hits == []
print(f"\n  (1A) m=4 unbounded-x_0 [43..101] (60 signs, {time.perf_counter()-tm4:.4f}s): [] (60/60 EMPTY!)")

print(f"\n  (1B) Elementary Unbounded 3x+-1 Solver (m = 14..18, ZERO Baker/Rhin/PNT, x_i >= 5):")
for m in (14, 15, 16, 17, 18):
    tm = time.perf_counter()
    hp, ksp = solve_exact_minx0(3, True, m, min_xi=5)
    hm, ksm = solve_exact_minx0(3, False, m, min_xi=5)
    assert hp == [] and hm == []
    print(f"    m={m:2d}: 3x+1 (K={ksp}) -> [] | 3x-1 (K={ksm}) -> [] ({time.perf_counter()-tm:.3f}s)")

t_250 = time.perf_counter()
two_p, two_m = [], []
for S in range(2, 37):
    p2 = 1 << S
    p2_half = 1 << (S - 1)
    a_hi = math.isqrt(p2 - 1)
    a_lo = max(3, math.isqrt(max(0, p2_half - 250001)) - 2)
    for a in range(max(3, (a_lo | 1)), min(250001, a_hi) + 1, 2):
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
    a_hi_m = math.isqrt(3 * p2_half + 250002) + 2
    for a in range(max(3, (a_lo_m | 1)), min(250001, a_hi_m) + 1, 2):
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

# Algebraic check why a = 2^r +- 1 (r >= 3) has NO primitive 2-cycles:
for r in range(3, 40):
    ap, am = (1 << r) + 1, (1 << r) - 1
    # am (ax+1): 2^{2r} - am^2 = 2^{r+1} - 1; 2^{v1} + 2^r - 1 = 0 mod (2^{r+1}-1) iff v1 = r mod (r+1) => {1}
    d_am = (1 << (2 * r)) - am * am
    assert d_am == (1 << (r + 1)) - 1
    assert [v for v in range(1, 2 * r) if ((1 << v) + am) % d_am == 0] == [r]
    # ap (ax-1): ap^2 - 2^{2r} = 2^{r+1} + 1; S=2r+1 gives 1 < (ap+2^{2r})/(2^{2r}-2^{r+1}-1) < 2
    d_ap = ap * ap - (1 << (2 * r))
    assert d_ap == (1 << (r + 1)) + 1
    assert [v for v in range(1, 2 * r) if ((1 << v) + ap) % d_ap == 0] == [r]
    rem_2r1 = (1 << (2 * r + 1)) - ap * ap
    assert rem_2r1 < ap + (1 << (2 * r)) < 2 * rem_2r1

print(f"\n  (1C) Unbounded m=2 Census up to a <= 250,001 (125,000 moduli, {time.perf_counter()-t_250:.4f}s):")
print(f"    * ZERO new 2-cycles across [183..250,001] (still ONLY the 4 hits!)")
print(f"    * Verified for ALL r in [3..39]: a = 2^r +- 1 yields ONLY v_1 = r (fixed pt {{1}}), 0 primitive 2-cycles!")

# =============================================================================
# [DP2] FULL MULTIFRACTAL RENYI SPECTRUM D_q (q=1..4, inf) & TOP MODES (m=6..13)
# =============================================================================
print("\n" + "=" * 94)
print("[DP2] MULTIFRACTAL RENYI SPECTRUM D_q (q = 1..4, inf) & 50%-ENERGY k50 OF Delta_m (m=6..13)")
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

print(f"\n   {'m':>2s} {'N_m':>9s} | {'D1':>6s} {'D2':>6s} {'D3':>6s} {'D4':>6s} {'Dinf':>6s} | {'k50 / N_m (%)':>22s}")
prev_S = None
prev_H1 = None
top_refs = {}
for m in range(6, 14):
    N = 3 ** m
    cm = np.fft.fft(hs3[m]) / N
    xi = np.arange(N, dtype=np.int64)
    prim = (xi % 3 != 0)
    amps = np.abs(cm[prim])
    p = (amps ** 2) / float(np.sum(amps ** 2))
    H1 = float(-np.sum(p * np.log(p)) / math.log(3.0))
    S2 = float(np.sum(p ** 2))
    S3 = float(np.sum(p ** 3))
    S4 = float(np.sum(p ** 4))
    pinf = float(np.max(p))
    ps = np.sort(p)[::-1]
    k50 = int(np.searchsorted(np.cumsum(ps), 0.5)) + 1
    if m in (10, 12, 13):
        prim_idx = np.where(prim)[0]
        top_refs[m] = [(int(pk if pk <= N // 2 else pk - N), float(abs(cm[pk]))) for pk in prim_idx[np.argsort(np.abs(cm[prim_idx]))[::-1][:10]]]
    if prev_S is not None:
        D1 = H1 - prev_H1
        D2 = -math.log(S2 / prev_S[0]) / math.log(3.0)
        D3 = -0.5 * math.log(S3 / prev_S[1]) / math.log(3.0)
        D4 = -(1.0 / 3.0) * math.log(S4 / prev_S[2]) / math.log(3.0)
        Dinf = -math.log(pinf / prev_S[3]) / math.log(3.0)
        print(f"   {m:2d} {p.size:9,d} | {D1:6.4f} {D2:6.4f} {D3:6.4f} {D4:6.4f} {Dinf:6.4f} | {k50:6,d}/{p.size:9,d} ({100*k50/p.size:5.2f}%)")
        if m == 13:
            assert 0.91 < D1 < 0.93 and D1 > D2 > D3 > D4 > Dinf
    prev_S = (S2, S3, S4, pinf)
    prev_H1 = H1

# Check ternary intermodulation peak rank 9-10 at m=10, 12, 13:
print("\n  Top-10 Fourier Modes: Binary Peak +-2^{j*} & 3^{m-1} Intermodulation +-(3^{m-1} - 2^{j*}):")
for m in (10, 12, 13):
    N_prev = 3 ** (m - 1)
    j_star = abs(top_refs[m][0][0]).bit_length() - 1
    intermod = N_prev - (1 << j_star)
    found_im = any(abs(xc) == intermod for xc, _ in top_refs[m])
    assert found_im
    print(f"    m={m}: j*={j_star:2d} (|c|={top_refs[m][0][1]:.6f}); rank 9-10 intermod +-({N_prev:,d} - 2^{j_star}) = +-{intermod:,d} present: {[(xc, round(val, 6)) for xc, val in top_refs[m][8:]]}")

# =============================================================================
# [DP3] IMAGINARY (5 <= d <= 50) & REAL (d <= 15) QUADRATIC PHASE DIAGRAM
# =============================================================================
print("\n" + "=" * 94)
print("[DP3] IMAGINARY Z[sqrt(-d)] (5 <= d <= 50) & REAL Z[sqrt(+d)] (d <= 15) ESCAPE LAWS")
print("=" * 94)


def scan_quad_pm(d, is_real, p, N_scan=600, steps=350):
    if math.gcd(d, p) != 1:
        return None
    norm = (lambda z: abs(z[0] * z[0] - d * z[1] * z[1])) if is_real else (lambda z: z[0] * z[0] + d * z[1] * z[1])
    cands = sorted([(norm((a, b)), a * a + d * b * b, (a, b)) for a in range(-6, 7) for b in range(-6, 7)])
    reps = {}
    for _, _, pt in cands:
        key = (pt[0] % p, pt[1] % p)
        if key not in reps:
            reps[key] = pt
        if len(reps) == p * p:
            break
    pts = [(a, b) for a in range(-12, 13) for b in range(-8, 9)] if is_real else [(a, b) for a in range(-26, 27) for b in range(-14, 15) if norm((a, b)) <= N_scan]

    def step(z):
        if z[0] % p == 0 and z[1] % p == 0:
            return (z[0] // p, z[1] // p)
        uz = (d * z[1] if is_real else -d * z[1], z[0])
        s = reps[((-uz[0]) % p, (-uz[1]) % p)]
        return ((uz[0] + s[0]) // p, (uz[1] + s[1]) // p)

    esc = 0
    cycs = set()
    cache = {}
    for z in pts:
        cur = z
        path = {}
        lst = []
        while True:
            if cur in cache:
                for pt in lst:
                    cache[pt] = cache[cur]
                if cache[cur] == "esc":
                    esc += 1
                break
            if cur in path:
                lp = lst[path[cur]:]
                i0 = min(range(len(lp)), key=lambda i: lp[i])
                cycs.add(tuple(lp[i0:] + lp[:i0]))
                for pt in lst:
                    cache[pt] = "cyc"
                break
            if len(lst) > steps or (is_real and (abs(cur[0]) > 50000 or abs(cur[1]) > 50000)):
                esc += 1
                for pt in lst:
                    cache[pt] = "esc"
                break
            path[cur] = len(lst)
            lst.append(cur)
            cur = step(cur)
    return esc, len(pts), len(cycs)


sq = {i * i for i in range(10)}
zero_im2, zero_im3 = [], []
for d in range(5, 51):
    if d in sq:
        continue
    r2 = scan_quad_pm(d, False, 2)
    r3 = scan_quad_pm(d, False, 3)
    if r2 and r2[0] == 0:
        zero_im2.append(d)
    if r3 and r3[0] == 0:
        zero_im3.append(d)
assert zero_im2 == [5] and zero_im3 == [5, 7, 8]
print(f"\n  Imaginary Z[sqrt(-d)] (5 <= d <= 50, all nonsquares):")
print(f"    * Zero-escape rings mod 2: d in {zero_im2} (ALL d >= 7 escape!)")
print(f"    * Zero-escape rings mod 3: d in {zero_im3} (d=10, 11 subcritical gliders; ALL d >= 13 escape!)")

print(f"\n  Real Quadratic Z[sqrt(+d)] (d <= 15, 425-pt box |a|<=12, |b|<=8):")
for d in [2, 3, 5, 6, 7, 10, 11, 13, 14, 15]:
    r2 = scan_quad_pm(d, True, 2)
    r3 = scan_quad_pm(d, True, 3)
    if d == 5:
        assert r2[0] > 50 and r3[0] == 0
    if d in (10, 11):
        assert r3[0] == 0
    if d == 14:
        assert r3[0] > 100
    print(f"    Z[sqrt(+{d:2d})]: mod 2 = {str(r2):14s} | mod 3 = {str(r3):14s}")

# =============================================================================
# [DP4] COMPLETE [353..401] SWEEP (m <= 5) & 150-CASE ROUTE-C BUDGETS (B=9)
# =============================================================================
print("\n" + "=" * 94)
print("[DP4] COMPLETE [353..401] SWEEP (m <= 5) & 150-CASE ROUTE-C BUDGETS (B=9, 2^66)")
print("=" * 94)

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


found_353 = []
for a in range(353, 402, 2):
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
                    found_353.append((a, sgn, st, x0))
                    break
                cur = nxt
assert found_353 == []
print(f"\n  (4A) Complete Sweep [353..401] (25 moduli, 50 signs, x_0 <= 20,000, m <= 5): ZERO cycles (even ZERO {{1}})!")

print(f"\n  (4B) Route-C [353..401] Budgets (B=9, 2^66, m = 1..3, 150 Sign-Cases):")
mxK353, mxT353, mxst353, mxbr353 = 0, 0, 0, 0
for a in range(353, 402, 2):
    k0 = 1 << 66
    pm = []
    for m in (1, 2, 3):
        ks, nb = farey_cov_fast(a, m, k0)
        Tp, Tm = exact_Tmax_fast(a, m, ks)
        mxK353 = max(mxK353, ks)
        mxT353 = max(mxT353, Tp, Tm)
        mxbr353 = max(mxbr353, nb)
        for ip, Tmax in [(True, Tp), (False, Tm)]:
            for x in range(1, Tmax + 1, 2):
                if a % 3 == 0 and x % 3 == 0:
                    continue
                ok, st = syr_check_drop(a, ip, x, m)
                assert ok
                mxst353 = max(mxst353, st)
        pm.append((ks, nb, Tp, Tm))
    ks3, nb3, Tp3, Tm3 = pm[2]
    print(f"    a={a:3d}: m=2(K={pm[1][0]:3d}, T={pm[1][2]:2d}/{pm[1][3]:2d}) | m=3(K={ks3:4d},{nb3}b, T+={Tp3:4d}, T-={Tm3:4d})")

assert mxst353 <= 22
print(f"  * ENVELOPE [353..401]: 150/150 EMPTY! max_Ksm={mxK353}, max_br={mxbr353}, max_T={mxT353}, max_st={mxst353}")

elapsed = time.perf_counter() - t0
print(f"\nALL ASSERTIONS PASSED in {elapsed:.2f}s (< 15.0s).")
assert elapsed < 15.0
