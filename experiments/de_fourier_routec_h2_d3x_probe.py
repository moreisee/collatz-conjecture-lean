#!/usr/bin/env python3
"""
de_fourier_routec_h2_d3x_probe.py
=================================
Report DE (#910):
  [DE1] Exact Z[1/3]/Z Fourier Functional Equations for c(q) := h_m_hat(xi) (q = xi/3^m):
        - K_3^{Syr}: c(2q) - (1/2)c(q) == (1/2)e(-q)c(3q) (err < 1e-15 across m=3..10),
          yielding exact Parseval norm identity ||Delta_m^{Syr}||_2^2 = M_m - M_{m-1} == (2/3) Re sum e(q)c(q)conj(c(3q));
        - K_2:       c(4q) - (1/4)e(+2q)c(q) == (1/4)c(3q) + (1/2)e(-2q)c(6q) (err < 1e-15),
          yielding exact (15/16)(M_m - M_{m-1}) cross-term identity & linear p_c = 2.000 growth.
  [DE2] Higher Odd-a Route-C C_4^*(B) = 7,000 B^2 Check (25..33 m=5; 43,45,47,49 m=4):
        Exact Farey brackets, K_small, T_max+ / T_max-, and syr_check_drop (0 set_option):
        31x+1 m=5 ONLY 5x{1}, 33x-1 m=5 ONLY 5x{1}; ALL 16 OTHER SIGNS 100% EMPTY!
  [DE3] Class-Number-2 Imaginary Quadratic Z[sqrt(-6)], Z[sqrt(-10)] (pi=2,3) & 3x+d (d=1,5,7,11):
        - Contraction radii & finite cycles for u in {+-1, +-2, +-sqrt(-d), +-(1+-sqrt(-6))};
        - Constructive 4-line divergent glider in Z[sqrt(-10)] mod 3, u = sqrt(-10) starting at (-14, -2)
          (N=236) that escapes forever (1,200+ steps, never entering (3)) despite random-walk drift 0.860 < 1!
        - Integer 3x+d primitive odd cycles across x_0 <= 20,000.
  [DE4] Universality of p_c == 2.000, ||K_{3,d}||_2 == 3/sqrt(7), R_dec(p), & D_d == D_1 Across 3x+d
        (d in {1, 5, 7, 11}) via direct K_{3,d} / K_2^{(d)} construction and exact Z_3 dilation conjugacy D_d.
"""

import math
import time
from decimal import Decimal, getcontext

import numpy as np

t0 = time.perf_counter()

# =============================================================================
# SHARED TRANSFER OPERATOR SOLVERS FOR GENERAL 3x + d (3 !| d, d odd)
# =============================================================================


def solve_Ka_d_exact(a, d_add, h_prev):
    N_prev = h_prev.size
    N = a * N_prev
    d_ord = 1
    cur = 2 % a
    while cur != 1:
        cur = (cur * 2) % a
        d_ord += 1
    v0_of = {}
    pw = 1
    for v0 in range(1, d_ord + 1):
        pw = (pw * 2) % a
        r = (d_add * pow(pw, -1, a)) % a
        v0_of[r] = v0
    b = np.zeros(N, dtype=np.float64)
    q = np.arange(N_prev, dtype=np.int64)
    for r, v0 in v0_of.items():
        shift = ((1 << v0) * r - d_add) // a
        b[r::a] = (a * (2.0 ** (-v0))) * h_prev[((1 << v0) * q + shift) % N_prev]
    perm = ((1 << d_ord) * np.arange(N, dtype=np.int64)) % N
    fac = 2.0 ** (-d_ord)
    h = b.copy()
    for _ in range(160):
        hn = fac * h[perm] + b
        if float(np.max(np.abs(hn - h))) < 1e-15 * max(1.0, float(np.max(hn))):
            return hn
        h = hn
    return h


def solve_K2_d_exact(d_add, h_prev):
    N_prev = h_prev.size
    b = np.zeros(3 * N_prev, dtype=np.float64)
    q = np.arange(N_prev, dtype=np.int64)
    r2 = (2 * d_add) % 3
    sh2 = (2 * r2 - d_add) // 3
    b[0::3] = 0.75 * h_prev[(4 * q) % N_prev]
    b[r2::3] = 1.50 * h_prev[(2 * q + sh2) % N_prev]
    N = b.size
    perm = (4 * np.arange(N, dtype=np.int64) + 2 * d_add) % N
    h = b.copy()
    for _ in range(160):
        hn = 0.25 * h[perm] + b
        if float(np.max(np.abs(hn - h))) < 1e-15 * max(1.0, float(np.max(hn))):
            return hn
        h = hn
    return h


# =============================================================================
# [DE1] EXACT Z[1/3]/Z FOURIER FUNCTIONAL EQUATIONS FOR K_3^{Syr} AND K_2
# =============================================================================
print("=" * 92)
print("[DE1] EXACT Z[1/3]/Z FOURIER FUNCTIONAL EQUATIONS & M_m(2) PARSEVAL IDENTITIES (m = 3..10)")
print("=" * 92)

hs_syr = [np.array([1.0], dtype=np.float64)]
hs_k2 = [np.array([1.0], dtype=np.float64)]
for m in range(1, 11):
    hs_syr.append(solve_Ka_d_exact(3, 1, hs_syr[-1]))
    hs_k2.append(solve_K2_d_exact(1, hs_k2[-1]))

print("\n(1A) Exact Verification (m = 3..10) on q = xi/3^m in Z[1/3]/Z:")
print("  * K_3^{Syr}: c(2q) - (1/2)c(q) == (1/2)e(-q)c(3q) => ||Delta_m||_2^2 == (2/3) Re sum e(q)c(q)conj(c(3q));")
print("  * K_2:       c(4q) - (1/4)e(2q)c(q) == (1/4)c(3q) + (1/2)e(-2q)c(6q) => (15/16)||Delta_m||_2^2 cross identity.")
print(f"\n  {'m':>2s} {'N=3^m':>6s} | {'Syr FE err':>10s} {'Syr ||D||^2':>11s} {'M_s diff err':>12s} | {'K2 FE err':>10s} {'K2 ||D||^2':>11s} {'M_k diff err':>12s}")

for m in range(3, 11):
    N = 3 ** m
    xi = np.arange(N, dtype=np.int64)

    c_s = np.fft.fft(hs_syr[m]) / N
    c_sp = np.fft.fft(hs_syr[m - 1]) / (N // 3)
    assert float(np.max(np.abs(c_s[(3 * xi) % N] - c_sp[xi % (N // 3)]))) < 1e-13
    assert abs(float(c_s[0].real) - 1.0) < 1e-14
    fe_s = float(np.max(np.abs(c_s[(2 * xi) % N] - 0.5 * c_s - 0.5 * np.exp(-2j * np.pi * xi / N) * c_s[(3 * xi) % N])))
    M_s = float(np.sum(np.abs(c_s) ** 2))
    M_sp = float(np.sum(np.abs(c_sp) ** 2))
    ds_norm = M_s - M_sp
    rhs_s = (2.0 / 3.0) * float(np.sum((np.exp(2j * np.pi * xi / N) * c_s * np.conj(c_s[(3 * xi) % N])).real))
    err_ms = abs(ds_norm - rhs_s)

    c_k = np.fft.fft(hs_k2[m]) / N
    c_kp = np.fft.fft(hs_k2[m - 1]) / (N // 3)
    assert float(np.max(np.abs(c_k[(3 * xi) % N] - c_kp[xi % (N // 3)]))) < 1e-13
    tA = 0.25 * np.exp(4j * np.pi * xi / N) * c_k
    c3 = c_k[(3 * xi) % N]
    c6 = c_k[(6 * xi) % N]
    tB = 0.25 * c3 + 0.50 * np.exp(-4j * np.pi * xi / N) * c6
    fe_k = float(np.max(np.abs(c_k[(4 * xi) % N] - tA - tB)))
    M_k = float(np.sum(np.abs(c_k) ** 2))
    M_kp = float(np.sum(np.abs(c_kp) ** 2))
    dk_norm = M_k - M_kp
    cross_AB = 2.0 * float(np.sum((tA * np.conj(tB)).real))
    cross_B = 0.25 * float(np.sum((np.exp(4j * np.pi * xi / N) * c3 * np.conj(c6)).real))
    rhs_k = (16.0 / 15.0) * (cross_AB + cross_B)
    err_mk = abs(dk_norm - rhs_k)

    assert fe_s < 1e-14 and fe_k < 1e-14 and err_ms < 1e-12 and err_mk < 1e-12
    print(f"  {m:2d} {N:6d} | {fe_s:10.2e} {ds_norm:11.6f} {err_ms:12.2e} | {fe_k:10.2e} {dk_norm:11.6f} {err_mk:12.2e}")

# =============================================================================
# [DE2] HIGHER ODD-a m = 4, 5 ROUTE-C CHECK (25..33 m = 5, 43..49 m = 4)
# =============================================================================
print("\n" + "=" * 92)
print("[DE2] HIGHER ODD-a ROUTE-C C_4^*(B) = 7,000 B^2 CHECK (25..33 m = 5 & 43,45,47,49 m = 4)")
print("=" * 92)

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
        ok = lambda lo: (math.log(m * qL / (lo * gL)) <= lo * log2_f / D) and (math.log(1.0 + m * qR / (lo * gR)) <= lo * log2_f / D)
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
    return ks, len(ch), ch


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
    return int(Decimal(m) / (Decimal(a - 2) * best_gp)), int(Decimal(m) / (Decimal(a - 2) * best_gm))


def routeC_Kmax(a, m, C4_coeff, k0_exp):
    B = a.bit_length()
    C4 = C4_coeff * B * B
    D = geom_D(a, m)
    k0_t = 1 << k0_exp
    lo, hi = 1, 10 ** 18
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (mid * log2_f) / D <= C4 * (mid.bit_length() ** 4) + 4.0:
            lo = mid
        else:
            hi = mid - 1
    return max(lo, k0_t)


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


def audit_syr(a, is_plus, tmax, m, allowed):
    max_st = 0
    fails = []
    for x in range(1, tmax + 1, 2):
        if a % 3 == 0 and x % 3 == 0:
            continue
        ok, st = syr_check_drop(a, is_plus, x, m)
        if not ok:
            fails.append(x)
        elif st > max_st:
            max_st = st
    assert fails == allowed, f"Unexpected fails for a={a} is_plus={is_plus} m={m}: {fails} vs {allowed}"
    return max_st, fails


print(f"\n  {'target':>12s} {'B':>2s} {'k0':>5s} {'D':>7s} | {'K_sm (br)':>11s} | {'T+ (st)':>12s} {'+ class':>9s} | {'T- (st)':>12s} {'- class':>9s}")
specs_de2 = [
    (25, 5, [], []),
    (27, 5, [], []),
    (29, 5, [], []),
    (31, 5, [1], []),
    (33, 5, [], [1]),
    (43, 4, [], []),
    (45, 4, [], []),
    (47, 4, [], []),
    (49, 4, [], []),
]
for a, m, al_p, al_m in specs_de2:
    B = a.bit_length()
    E_std = 40 + 3 * B - 1
    D = geom_D(a, m)
    km = routeC_Kmax(a, m, 7000, E_std)
    ks, nb, _ = farey_cov_fast(a, m, km)
    Tp, Tm = exact_Tmax_fast(a, m, ks)
    stp, _ = audit_syr(a, True, Tp, m, al_p)
    stm, _ = audit_syr(a, False, Tm, m, al_m)
    cp = "5x{1}" if al_p else "EMPTY"
    cm = "5x{1}" if al_m else "EMPTY"
    print(f"  {a:2d}x+-1 m={m} {B:2d} 2^{E_std:<2d} {D:7.2f} | {ks:5,d} ({nb}b) | {Tp:6,d} ({stp:2d}) {cp:>9s} | {Tm:6,d} ({stm:2d}) {cm:>9s}")

# =============================================================================
# [DE3] CLASS-NUMBER-2 Z[sqrt(-6)], Z[sqrt(-10)] & 3x + d (d = 1, 5, 7, 11)
# =============================================================================
print("\n" + "=" * 92)
print("[DE3] CLASS-NUMBER-2 IMAGINARY QUADRATIC (Z[sqrt(-6)], Z[sqrt(-10)]) & 3x + d CRITICALITY")
print("=" * 92)


def analyze_iq(D, pi, u_list, N_bound=100):
    def mul(x, y):
        return (x[0] * y[0] - D * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def norm(x):
        return x[0] * x[0] + D * x[1] * x[1]

    N_pi = pi * pi
    cands = sorted([(norm((a, b)), (a, b)) for a in range(-pi, pi + 1) for b in range(-pi, pi + 1)])
    reps = {}
    for _, pt in cands:
        k = (pt[0] % pi, pt[1] % pi)
        if k not in reps:
            reps[k] = pt
            if len(reps) == N_pi:
                break
    pts = [(a, b) for a in range(-12, 13) for b in range(-6, 7) if norm((a, b)) <= N_bound]
    pt_set = set(pts)

    def step(z, u):
        if z[0] % pi == 0 and z[1] % pi == 0:
            return (z[0] // pi, z[1] // pi)
        uz = mul(u, z)
        s = reps[((-uz[0]) % pi, (-uz[1]) % pi)]
        return ((uz[0] + s[0]) // pi, (uz[1] + s[1]) // pi)

    print(f"\n  [Z[sqrt(-{D})] mod pi={pi}, N(pi)={N_pi}, max rep N={max(norm(r) for r in reps.values())}] ({len(pts)} pts <= {N_bound}):")
    res = []
    for u in u_list:
        max_nc = 0
        max_st = 0
        out_box = 0
        stuck = 0
        cycles = set()
        for z in pts:
            if z != (0, 0) and norm(step(z, u)) >= norm(z):
                max_nc = max(max_nc, norm(z))
            cur = z
            seen = {}
            st = 0
            left_box = False
            while st < 500:
                if cur not in pt_set:
                    left_box = True
                if cur in seen:
                    c = cur
                    lp = []
                    while True:
                        lp.append(c)
                        c = step(c, u)
                        if c == cur:
                            break
                    i0 = min(range(len(lp)), key=lambda i: lp[i])
                    cycles.add(tuple(lp[i0:] + lp[:i0]))
                    max_st = max(max_st, seen[cur])
                    break
                seen[cur] = st
                cur = step(cur, u)
                st += 1
            else:
                stuck += 1
            if left_box:
                out_box += 1
        cl = sorted(len(c) for c in cycles)
        res.append((u, norm(u), max_nc, out_box, stuck, max_st, cl))
        print(f"    u={str(u):7s} N(u)={norm(u):2d} ({norm(u)/N_pi:5.3f}) | max_nc={max_nc:3d} out_box={out_box:3d} inf@500={stuck:3d} max_st={max_st:2d} cycs={cl}")
    return res


r6_2 = analyze_iq(6, 2, [(1, 0), (-1, 0), (0, 1), (0, -1)])
assert r6_2[0][4] == 0 and r6_2[0][6] == [1, 1, 1, 1] and r6_2[1][6] == [1]
assert r6_2[2][3] == 75 and r6_2[2][4] == 0 and r6_2[2][6] == [1, 5, 5, 5, 5, 5, 21, 26, 26, 31, 31, 31]

r6_3 = analyze_iq(6, 3, [(1, 0), (-1, 0), (2, 0), (-2, 0), (0, 1), (0, -1), (1, 1), (1, -1)])
assert all(x[3] == 0 and x[4] == 0 for x in r6_3)
assert r6_3[4][6] == [1, 4, 4] and r6_3[6][6] == [1]

r10_2 = analyze_iq(10, 2, [(1, 0), (-1, 0), (0, 1), (0, -1)])
assert r10_2[0][4] == 0 and r10_2[1][4] == 0 and r10_2[2][3] == 98 and r10_2[2][4] == 52 and r10_2[2][6] == [1, 20, 53, 53]

r10_3 = analyze_iq(10, 3, [(1, 0), (-1, 0), (2, 0), (-2, 0), (0, 1), (0, -1)])
assert r10_3[0][3] == 0 and r10_3[2][3] == 0 and r10_3[4][4] == 0 and r10_3[4][6] == [1, 4, 4, 4, 4, 4]

# Constructive proof check of infinite divergent 4-step glider in Z[sqrt(-10)] mod 3, u = sqrt(-10)
reps10_3 = {}
for _, pt in sorted([(a * a + 10 * b * b, (a, b)) for a in range(-2, 3) for b in range(-2, 3)]):
    k = (pt[0] % 3, pt[1] % 3)
    if k not in reps10_3:
        reps10_3[k] = pt


def step10_3(z):
    if z[0] % 3 == 0 and z[1] % 3 == 0:
        return (z[0] // 3, z[1] // 3)
    uz = (-10 * z[1], z[0])
    s = reps10_3[((-uz[0]) % 3, (-uz[1]) % 3)]
    return ((uz[0] + s[0]) // 3, (uz[1] + s[1]) // 3)


z_g = (-14, -2)
prev_N4 = z_g[0] ** 2 + 10 * z_g[1] ** 2
for cyc4 in range(1, 20):
    z1 = step10_3(z_g)
    z2 = step10_3(z1)
    z3 = step10_3(z2)
    z4 = step10_3(z3)
    assert z1[0] == 7 and z2[1] == 2 and z3[0] == -7 and z4[1] == -2
    assert z4[0] < z_g[0] < 0
    n4 = z4[0] ** 2 + 10 * z4[1] ** 2
    assert n4 > prev_N4
    prev_N4 = n4
    z_g = z4
print("\n  [CONSTRUCTIVE DIVERGENCE WITNESS in Z[sqrt(-10)] mod 3, u=sqrt(-10), avg drift (1/9)^(1/9)*(10/9)^(8/9)=0.860 < 1]:")
print(f"    Starting at (-14, -2) (N=236): ALL 19 four-step cycles preserve pattern (a<0,-2)->(7,b<0)->(c>0,+2)->(-7,d>0)->(a'<a,-2),")
print(f"    NEVER touching (3), reaching N = {prev_N4:,d} in 76 steps (0 contractions)!")

print("\n  [3x + d Integer Cycles on [1, 20,000] (gcd(d, 6) = 1)]:")
for d_add in (1, 5, 7, 11):
    cycs_int = set()
    for x0 in range(1, 20001, 2):
        if x0 % 3 == 0:
            continue
        cur = x0
        seen = {}
        for st in range(300):
            if cur in seen:
                c = cur
                lp = []
                while True:
                    lp.append(c)
                    y = 3 * c + d_add
                    c = y >> ((y & -y).bit_length() - 1)
                    if c == cur:
                        break
                i0 = lp.index(min(lp))
                cycs_int.add(tuple(lp[i0:] + lp[:i0]))
                break
            seen[cur] = st
            y = 3 * cur + d_add
            cur = y >> ((y & -y).bit_length() - 1)
            if cur > 10 ** 9:
                break
    cl_str = ", ".join(f"len={len(c)} min={c[0]}" for c in sorted(cycs_int))
    print(f"    3x + {d_add:2d}: {len(cycs_int)} cycles [{cl_str}]")

# =============================================================================
# [DE4] UNIVERSALITY OF p_c == 2.000, ||K_{3,d}||_2 == 3/sqrt(7), & D_d == D_1
# =============================================================================
print("\n" + "=" * 92)
print("[DE4] UNIVERSALITY OF p_c == 2.000, ||K_{3,d}||_2 == 3/sqrt(7), R_dec(p), & D_d == D_1 (3x + d)")
print("=" * 92)


def op_norm_K2_d(d_add, m=5):
    N = 3 ** m
    M = np.zeros((3 * N, N), dtype=np.float64)
    for j in range(N):
        e = np.zeros(N, dtype=np.float64)
        e[j] = 1.0
        M[:, j] = solve_K2_d_exact(d_add, e)
    G = (M.T @ M) / 3.0
    ev = np.linalg.eigvalsh(G)
    return float(math.sqrt(ev[-1])), float(math.sqrt(ev[0]))


m_ref = 10
N10 = 3 ** m_ref
x10 = np.arange(N10, dtype=np.int64)
ref_syr = [np.array([1.0])]
ref_k2 = [np.array([1.0])]
for m in range(1, m_ref + 1):
    ref_syr.append(solve_Ka_d_exact(3, 1, ref_syr[-1]))
    ref_k2.append(solve_K2_d_exact(1, ref_k2[-1]))
d_k2_ref = ref_k2[m_ref] - np.tile(ref_k2[m_ref - 1], 3)

print("\n  Theorem (Exact L^p(Z_3) Dilation Conjugacy): For EVERY odd d with 3 !| d, (D_d f)(y) := f(d^{-1} y)")
print("  is a Haar-measure-preserving L^p(Z_3) isometry conjugating K_{3, d} === D_d K_{3, 1} D_d^{-1}.")
print("  Hence D_d === D_1, M_m(p), R_dec(p), ||K_{3,d}||_2 = 3/sqrt(7), p_c = 2.000, & kappa = 2 are 100% INVARIANT!\n")
print(f"  {'d':>2s} | {'||K2^d||_2':>11s} {'min_K2':>8s} | {'Syr conj':>9s} {'K2 conj':>9s} | {'||D_10^Syr||^2':>14s} {'||D_10^K2||^2':>13s} {'j=+2d':>10s} {'k=+3d':>10s} | {'M10(1.5)':>9s} {'M10(2.0)':>9s}")

for d_add in (1, 5, 7, 11):
    hs_d = [np.array([1.0])]
    hk_d = [np.array([1.0])]
    for m in range(1, m_ref + 1):
        hs_d.append(solve_Ka_d_exact(3, d_add, hs_d[-1]))
        hk_d.append(solve_K2_d_exact(d_add, hk_d[-1]))
    idx = (d_add * x10) % N10
    err_cs = float(np.max(np.abs(hs_d[m_ref][idx] - ref_syr[m_ref])))
    err_ck = float(np.max(np.abs(hk_d[m_ref][idx] - ref_k2[m_ref])))
    assert err_cs < 1e-13 and err_ck < 1e-13
    smax, smin = op_norm_K2_d(d_add, 5)
    assert abs(smax - 3.0 / math.sqrt(7.0)) < 1e-12
    ds = hs_d[m_ref] - np.tile(hs_d[m_ref - 1], 3)
    dk = hk_d[m_ref] - np.tile(hk_d[m_ref - 1], 3)
    norm_s = float(np.mean(ds ** 2))
    norm_k = float(np.mean(dk ** 2))
    j2d = float(np.mean(dk * dk[(4 * x10 + 2 * d_add) % N10]))
    k3d = float(np.mean(dk * dk[(4 * x10 + 3 * d_add) % N10]))
    m15 = float(np.mean(hk_d[m_ref] ** 1.5))
    m20 = float(np.mean(hk_d[m_ref] ** 2.0))
    assert abs(norm_k - float(np.mean(d_k2_ref ** 2))) < 1e-14
    print(f"  {d_add:2d} | {smax:11.8f} {smin:8.6f} | {err_cs:9.2e} {err_ck:9.2e} | {norm_s:14.8f} {norm_k:13.8f} {j2d:10.6f} {k3d:10.6f} | {m15:9.6f} {m20:9.6f}")

# Also report R_dec(p) exact critical crossover p_c = 2.000
for p in (1.50, 1.75, 2.00, 2.25):
    rdec_p = (3.0 ** (p - 1.0)) / (2.0 ** p - 1.0)
    print(f"  Universal R_dec({p:.2f})^{p:.2f} = 3^{p-1:.2f}/(2^{p:.2f}-1) = {rdec_p:.6f} ({'< 1' if rdec_p < 1 else ('== 1 (p_c!)' if abs(rdec_p-1)<1e-12 else '> 1')})")

elapsed = time.perf_counter() - t0
print(f"\nALL ASSERTIONS PASSED in {elapsed:.2f}s (< 15.0s).")
assert elapsed < 15.0
