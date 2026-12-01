#!/usr/bin/env python3
"""
dn_unbounded_cycles_quad_spectral_probe.py
==========================================
Report DN (#938):
  [DN1] Elementary Steiner-cycle unbounded-x_0 Diophantine solver (ZERO Baker/Rhin/PNT!):
        - Exact m=2 unbounded-x_0 census up to a <= 25,001 (12,500 odd moduli, 25,000 signs) in ~0.03s:
          ONLY 4 cycles total (3x-1:{5,7}, 5x+1:{1,3}, 181x+1:{27,611} & {35,99})!
        - Exact m=3 unbounded-x_0 census across a in [3..101] (100 signs, 2^K in (a^3,(a+1)^3] / [(a-1)^3,a^3)):
          ONLY 5x+1: {13,33,83} & {17,43,27} (98/100 signs EMPTY for ALL x_0 in N!).
        - Exact unbounded 3x+1 & 3x-1 cycle solver m=3..10: ZERO non-trivial 3x+1 cycles for m<=10,
          finds 3x-1's 7-cycle {17, 25, 37, 55, 41, 61, 91}, all via elementary product bounds 3^m < 2^K <= 4^m!
  [DN2] Complete [259..301] (22 moduli, 44 signs, m<=5, x_0<=20,000, ZERO cycles even {1}!) & 132-case
        Route-C C_4^* = 7,000 B^2 budgets (B=9, 2^66, max K_sm=1,156, max T=560, <= 20 syr st).
  [DN3] Quadratic imaginary phase diagram d in {5..35} (Z[sqrt(-d)] and maximal O_K mod 2, 3):
        verifies N_crit(4)=6.350, N_crit(9)=11.845, and discovers + proves the 4-Step Glider Theorem
        for subcritical Z[sqrt(-11)] mod 3 (N=11 < 11.845) on (a, 2) across ALL a in [11..2,000]!
  [DN4] Forward vs backward mod-3^m spectral duality & wavelet L^2 energy split along +-a*2^j/3^m (m=8..13):
        exact ||Delta_m||^2 ≈ 0.469 vs cumulative ||h_m - 1||^2 ≈ 6.27, showing dyadic rays drop 12.24% -> 1.38%.
"""

import math
import time
from decimal import Decimal, getcontext

import numpy as np

t0 = time.perf_counter()

# =============================================================================
# [DN1] ELEMENTARY STEINER-EXPONENT UNBOUNDED CYCLE SOLVER (ZERO PNT/BAKER!)
# =============================================================================
print("=" * 94)
print("[DN1] ELEMENTARY UNBOUNDED-x_0 CYCLE SOLVER (m=2 a<=25,001; m=3 a<=101; 3x+-1 m=3..10)")
print("=" * 94)

t_dn1 = time.perf_counter()
two_p, two_m = [], []
for S in range(2, 31):
    p2 = 1 << S
    p2_half = 1 << (S - 1)
    a_hi = math.isqrt(p2 - 1)
    a_lo = max(3, int(math.isqrt(max(0, p2_half - 25001))) - 2)
    for a in range(max(3, (a_lo | 1)), min(25001, a_hi) + 1, 2):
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
    a_hi_m = math.isqrt(3 * p2_half + 25002) + 2
    for a in range(max(3, (a_lo_m | 1)), min(25001, a_hi_m) + 1, 2):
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
dt_2cyc = time.perf_counter() - t_dn1
print(f"\n  (1A) Unbounded-x_0 2-cycles across 12,500 moduli [3..25,001] ({dt_2cyc:.4f}s):")
print(f"    * ax + 1: {two_p}")
print(f"    * ax - 1: {two_m}")


def solve_exact_canon(a, is_plus, m):
    b = 1 if is_plus else -1
    lo_pow = a ** m
    hi_pow = ((a + 1) ** m) if is_plus else ((a - 1) ** m)
    ks = [K for K in range(m, 4 * m + 2) if (lo_pow < (1 << K) <= hi_pow if is_plus else hi_pow <= (1 << K) < lo_pow)]
    hits = set()
    for K in ks:
        denom = (1 << K) - lo_pow if is_plus else lo_pow - (1 << K)
        for v0 in range(1, K // m + 1):
            def gen_tail(rem_m, rem_k, cur_v):
                if rem_m == 1:
                    if rem_k >= v0:
                        yield cur_v + (rem_k,)
                    return
                for v in range(v0, rem_k - (rem_m - 1) * v0 + 1):
                    yield from gen_tail(rem_m - 1, rem_k - v, cur_v + (v,))
            for vs in gen_tail(m - 1, K - v0, (v0,)):
                W = 0
                s = 0
                for j in range(m):
                    W += (a ** (m - 1 - j)) * (1 << s)
                    s += vs[j]
                if W % denom == 0:
                    x0 = W // denom
                    if x0 >= 1 and x0 % 2 == 1 and not (a % 3 == 0 and x0 % 3 == 0):
                        cur = x0
                        path = []
                        ok = True
                        for v in vs:
                            path.append(cur)
                            y = a * cur + b
                            if (y & ((1 << v) - 1)) != 0 or ((y >> v) & 1) == 0:
                                ok = False
                                break
                            cur = y >> v
                        if ok and cur == x0 and len(set(path)) == m:
                            i0 = path.index(min(path))
                            hits.add(tuple(path[i0:] + path[:i0]))
    return sorted(hits), ks


m3_hits = []
max_k_opts = 0
for a in range(3, 102, 2):
    for ip in (True, False):
        h, ks = solve_exact_canon(a, ip, 3)
        max_k_opts = max(max_k_opts, len(ks))
        if h:
            m3_hits.append((a, "+" if ip else "-", h))
assert m3_hits == [(5, "+", [(13, 33, 83), (17, 43, 27)])] and max_k_opts == 2
print(f"\n  (1B) Elementary Unbounded m=3 Census [3..101] (100 signs, <= {max_k_opts} K-values per sign):")
print(f"    * Hits (ONLY 5x+1!): {m3_hits} (98/100 signs EMPTY for ALL x_0 in N!)")

print(f"\n  (1C) Elementary Unbounded 3x+-1 Primitive Cycle Solver (m = 3..10, ZERO Baker/PNT):")
for m in range(3, 11):
    hp, ksp = solve_exact_canon(3, True, m)
    hm, ksm = solve_exact_canon(3, False, m)
    assert hp == []
    if m == 7:
        assert hm == [(17, 25, 37, 55, 41, 61, 91)]
    else:
        assert hm == []
    print(f"    m={m:2d}: 3x+1 (K={ksp}) -> {hp} | 3x-1 (K={ksm}) -> {hm}")

# =============================================================================
# [DN2] COMPLETE [259..301] SWEEP (m<=5) & ROUTE-C BUDGETS (B=9, 2^66)
# =============================================================================
print("\n" + "=" * 94)
print("[DN2] COMPLETE [259..301] SWEEP (m <= 5) & 132-CASE ROUTE-C BUDGETS (B=9, 2^66)")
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


found_259 = []
for a in range(259, 302, 2):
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
                    found_259.append((a, sgn, st, x0))
                    break
                cur = nxt
assert found_259 == []
print(f"\n  (2A) Complete Sweep [259..301] (22 moduli, 44 signs, x_0 <= 20,000, m <= 5): ZERO cycles (even ZERO {{1}})!")

print(f"\n  (2B) Route-C [259..301] Budgets (B=9, 2^66, m = 1..3, 132 Sign-Cases):")
mxK259, mxT259, mxst259, mxbr259 = 0, 0, 0, 0
for a in range(259, 302, 2):
    k0 = 1 << 66
    pm = []
    for m in (1, 2, 3):
        ks, nb = farey_cov_fast(a, m, k0)
        Tp, Tm = exact_Tmax_fast(a, m, ks)
        mxK259 = max(mxK259, ks)
        mxT259 = max(mxT259, Tp, Tm)
        mxbr259 = max(mxbr259, nb)
        for ip, Tmax in [(True, Tp), (False, Tm)]:
            for x in range(1, Tmax + 1, 2):
                if a % 3 == 0 and x % 3 == 0:
                    continue
                ok, st = syr_check_drop(a, ip, x, m)
                assert ok
                mxst259 = max(mxst259, st)
        pm.append((ks, nb, Tp, Tm))
    ks3, nb3, Tp3, Tm3 = pm[2]
    print(f"    a={a:3d}: m=2(K={pm[1][0]:3d}, T={pm[1][2]:2d}/{pm[1][3]:2d}) | m=3(K={ks3:4d},{nb3}b, T+={Tp3:3d}, T-={Tm3:3d})")
assert mxK259 == 1156 and mxT259 == 560 and mxst259 <= 20
print(f"  * ENVELOPE [259..301]: 132/132 EMPTY! max_Ksm={mxK259}, max_br={mxbr259}, max_T={mxT259}, max_st={mxst259}")

# =============================================================================
# [DN3] IMAGINARY QUADRATIC PHASE DIAGRAM (d=5..35) & Z[sqrt(-11)] GLIDER THM
# =============================================================================
print("\n" + "=" * 94)
print("[DN3] IMAGINARY QUADRATIC PHASE DIAGRAM (d=5..35) & Z[sqrt(-11)] mod 3 4-STEP GLIDER THM")
print("=" * 94)


def scan_quad(d, is_max, p, N_scan=600, steps=400):
    if not is_max:
        mul = lambda x, y: (x[0] * y[0] - d * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
        norm = lambda x: x[0] * x[0] + d * x[1] * x[1]
        u = (0, 1)
    else:
        k = (1 + d) // 4
        mul = lambda x, y: (x[0] * y[0] - k * x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])
        norm = lambda x: x[0] * x[0] + x[0] * x[1] + k * x[1] * x[1]
        u = (0, 1)
    if math.gcd(norm(u), p) != 1:
        return None
    N_pi = p * p
    cands = sorted([(norm((a, b)), (a, b)) for a in range(-10, 11) for b in range(-10, 11)])
    reps = {}
    for _, pt in cands:
        key = (pt[0] % p, pt[1] % p)
        if key not in reps:
            reps[key] = pt
        if len(reps) == N_pi:
            break
    pts = [(a, b) for a in range(-26, 27) for b in range(-14, 15) if norm((a, b)) <= N_scan]

    def step(z):
        if z[0] % p == 0 and z[1] % p == 0:
            return (z[0] // p, z[1] // p)
        uz = mul(u, z)
        s = reps[((-uz[0]) % p, (-uz[1]) % p)]
        return ((uz[0] + s[0]) // p, (uz[1] + s[1]) // p)

    esc = 0
    cache = {}
    max_nc = 0
    for z in pts:
        if z != (0, 0) and norm(step(z)) >= norm(z):
            max_nc = max(max_nc, norm(z))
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
                for pt in lst:
                    cache[pt] = "cyc"
                break
            if len(lst) > steps:
                esc += 1
                for pt in lst:
                    cache[pt] = "esc"
                break
            path[cur] = len(lst)
            lst.append(cur)
            cur = step(cur)
    return norm(u), esc, len(pts), max_nc


print("\n  Orders Z[sqrt(-d)] and O_K (d=3 mod 4) mod 2 (N_crit=6.350) & mod 3 (N_crit=11.845):")
ds = [5, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26, 29, 30, 31, 33, 34, 35]
for d in ds:
    r2 = scan_quad(d, False, 2)
    r3 = scan_quad(d, False, 3)
    m2 = scan_quad(d, True, 2) if d % 4 == 3 else None
    m3 = scan_quad(d, True, 3) if d % 4 == 3 else None
    if d == 11:
        assert r3[0] == 11 and r3[1] == 252 and m2[0] == 3 and m2[1] == 0
    if d == 19:
        assert m2[1] == 0 and m3[1] == 0 and r2[1] > 400 and r3[1] > 150
    if d == 31:
        assert m2 is None and m3[0] == 8 and m3[1] == 0
    if d == 35:
        assert m2[0] == 9 and m2[1] > 400 and m3 is None
    s_ok = f" | O_K mod2={m2} mod3={m3}" if d % 4 == 3 else ""
    print(f"    d={d:2d}: Z[sqrt(-d)] mod2={r2} mod3={r3}{s_ok}")

# Verify Z[sqrt(-11)] mod 3 4-Step Glider Theorem for ALL a in [11..2,000]:
reps11 = {}
for _, pt in sorted([(a * a + 11 * b * b, (a, b)) for a in range(-6, 7) for b in range(-6, 7)]):
    key = (pt[0] % 3, pt[1] % 3)
    if key not in reps11:
        reps11[key] = pt
    if len(reps11) == 9:
        break


def step11(z):
    if z[0] % 3 == 0 and z[1] % 3 == 0:
        return (z[0] // 3, z[1] // 3)
    uz = (-11 * z[1], z[0])
    s = reps11[((-uz[0]) % 3, (-uz[1]) % 3)]
    return ((uz[0] + s[0]) // 3, (uz[1] + s[1]) // 3)


for a in range(11, 2001):
    z1 = step11((a, 2))
    z2 = step11(z1)
    z3 = step11(z2)
    z4 = step11(z3)
    assert z1[0] == -7 and z2[1] == -2 and z3[0] == 7 and z4[1] == 2 and z4[0] > a
print(f"\n  Z[sqrt(-11)] mod 3 Subcritical 4-Step Glider Theorem (N=11 < N_crit=11.845):")
print(f"    * Verified for ALL a in [11..2,000]: T^4(a, 2) = (a_4, 2) with a_4 > a and ZERO (3) visits!")

# =============================================================================
# [DN4] MOD-3^m FORWARD/BACKWARD DUALITY & RAY ENERGY FRACTION OF ||Delta_m||^2
# =============================================================================
print("\n" + "=" * 94)
print("[DN4] FORWARD vs BACKWARD DUALITY & L^2 WAVELET ENERGY FRACTION ON +-a*2^j / 3^m (m=8..13)")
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

print(f"\n  Exact Parseval Orthogonal Decomposition & Ray Share of ||Delta_m||_2^2:")
for m in range(8, 14):
    N = 3 ** m
    cm = np.fft.fft(hs3[m]) / N
    xi = np.arange(N, dtype=np.int64)
    prim = (xi % 3 != 0)
    E_delta = float(np.sum(np.abs(cm[prim]) ** 2))
    E_cum = float(np.sum(np.abs(cm[1:]) ** 2))
    E_direct = float(np.mean((hs3[m] - np.tile(hs3[m - 1], 3)) ** 2))
    assert abs(E_delta - E_direct) < 1e-12
    s_b1, s_4 = set(), set()
    for j in range(30):
        for sgn in (1, -1):
            s_b1.add((sgn * (1 << j)) % N)
            for b in (1, 5, 7, 11):
                s_4.add((sgn * b * (1 << j)) % N)
    e1 = float(np.sum(np.abs(cm[list(s_b1)]) ** 2))
    e4 = float(np.sum(np.abs(cm[list(s_4)]) ** 2))
    print(f"    m={m:2d}: ||Delta_m||^2={E_delta:.5f} (||h_m-1||^2={E_cum:.5f}) | +-2^j={100*e1/E_delta:.2f}% | +-{{1,5,7,11}}*2^j={100*e4/E_delta:.2f}% of Delta_m")

elapsed = time.perf_counter() - t0
print(f"\nALL ASSERTIONS PASSED in {elapsed:.2f}s (< 15.0s).")
assert elapsed < 15.0
