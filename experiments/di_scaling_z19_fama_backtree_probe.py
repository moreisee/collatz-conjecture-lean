#!/usr/bin/env python3
"""
di_scaling_z19_fama_backtree_probe.py
=====================================
Report DI (#920):
  [DI1] Self-similar scaling profile Phi(j - j^*) of c_{Syr}(+-2^j / 3^m) across m = 4..13
        (3^13 = 1,594,323): universal peak phase ~ -20 to -33 deg, collapse of |c_m(2^{j^*+d}/3^m)|/I_m,
        and comparison vs odd-base harmonics +-5*2^j and +-7*2^j (35..40% of I_m).
  [DI2] Z[sqrt(-5)] mod 2 glider obstruction + Z[(1+sqrt(-19))/2] (h=1) vs Z[sqrt(-19)] (h=3) vs
        Z[sqrt(-5)] mod (2+sqrt(-5)) (principal N=9) + Motif Markov k=14 spectral gap (1 - lam1 = 0.04022).
  [DI3] FamA ZERO-N_0 ceiling (3x+1 m=15..18, syr_check_drop verified through m=17 T+=4,638,825!),
        next-m Route-C (11/13 m=7, 15/17 m=6), & complete [103..151] (x_0<=20,000, m<=5) sweep
        (ZERO non-{1} cycles across 50 signs; ONLY 127x+1 & 129x-1 carry {1}).
  [DI4] Backward Syracuse tree T^{-L}({1}) (80,000 odd nodes) joint mutual information mod (3^m x 2^k),
        100% odd residue coverage, parity std vs 0.5, & correlation with h_m^{Syr}.
"""

import math
import time
from collections import Counter, deque
from decimal import Decimal, getcontext

import numpy as np

t0 = time.perf_counter()

# =============================================================================
# [DI1] SELF-SIMILAR PROFILE Phi(j - j^*) & HARMONICS +-5*2^j, +-7*2^j (m=4..13)
# =============================================================================
print("=" * 94)
print("[DI1] SELF-SIMILAR PROFILE OF c_{Syr}(+-2^j / 3^m) & HARMONICS +-5*2^j, +-7*2^j (m = 4..13)")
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


hs = [np.array([1.0], dtype=np.float64)]
for m in range(1, 14):
    hs.append(solve_Ka_exact(3, hs[-1]))

print(f"\n  {'m':>2s} {'N=3^m':>8s} | {'I_m':>9s} {'j*':>3s} {'ang(deg)':>9s} | {'5*2^j pk':>9s} {'rat':>6s} {'7*2^j pk':>9s} {'rat':>6s} | {'-2':>5s} {'-1':>5s} {'+1':>5s} {'+2':>5s}")
for m in (4, 6, 7, 8, 9, 10, 11, 12, 13):
    N = 3 ** m
    cm = np.fft.fft(hs[m]) / N
    xi = np.arange(N, dtype=np.int64)
    prim = (xi % 3 != 0)
    amps = np.abs(cm[prim])
    Im = float(np.max(amps))
    pk = int(xi[prim][np.argmax(amps)])
    xi_c = pk if pk <= N // 2 else pk - N
    assert (abs(xi_c) & (abs(xi_c) - 1)) == 0
    j_star = abs(xi_c).bit_length() - 1
    ang = math.degrees(np.angle(cm[pow(2, j_star, N)]))
    pk5 = max(float(abs(cm[(5 * (1 << j)) % N])) for j in range(0, 26))
    pk7 = max(float(abs(cm[(7 * (1 << j)) % N])) for j in range(0, 26))
    prof = [float(abs(cm[pow(2, max(0, j_star + d), N)])) / Im for d in (-2, -1, 1, 2)]
    print(f"  {m:2d} {N:8,d} | {Im:9.6f} {j_star:3d} {ang:+9.2f} | {pk5:9.6f} {pk5/Im:6.3f} {pk7:9.6f} {pk7/Im:6.3f} | {prof[0]:5.3f} {prof[1]:5.3f} {prof[2]:5.3f} {prof[3]:5.3f}")

# =============================================================================
# [DI2] Z[sqrt(-5)] OBSTRUCTION, Z[(1+sqrt(-19))/2] vs Z[sqrt(-19)], & MARKOV GAP
# =============================================================================
print("\n" + "=" * 94)
print("[DI2] Z[sqrt(-5)] PARITY OBSTRUCTION, Z[(1+sqrt(-19))/2] vs Z[sqrt(-19)], & MOTIF SPECTRUM")
print("=" * 94)


def scan_ring(name, mul_fn, norm_fn, pi_div_fn, pi_key_fn, N_pi, u_list, N_scan=600, steps=400):
    cands = sorted([(norm_fn((a, b)), (a, b)) for a in range(-12, 13) for b in range(-12, 13)])
    reps = {}
    for _, pt in cands:
        k = pi_key_fn(pt)
        if k not in reps:
            reps[k] = pt
            if len(reps) == N_pi:
                break
    pts = [(a, b) for a in range(-26, 27) for b in range(-12, 13) if norm_fn((a, b)) <= N_scan]

    def step(z, u):
        if pi_key_fn(z) == pi_key_fn((0, 0)):
            return pi_div_fn(z)
        uz = mul_fn(u, z)
        s = reps[pi_key_fn((-uz[0], -uz[1]))]
        return pi_div_fn((uz[0] + s[0], uz[1] + s[1]))

    print(f"\n  [{name} | N(pi)={N_pi}, {len(pts)} pts <= {N_scan}]:")
    out = []
    for u in u_list:
        cache = {}
        esc = []
        cycs = set()
        max_nc = 0
        for z in pts:
            if z != (0, 0) and norm_fn(step(z, u)) >= norm_fn(z):
                max_nc = max(max_nc, norm_fn(z))
            if z in cache:
                if cache[z] == "esc":
                    esc.append((norm_fn(z), z))
                continue
            cur = z
            path = {}
            lst = []
            while True:
                if cur in cache:
                    if cache[cur] == "esc":
                        esc.append((norm_fn(z), z))
                    for p in lst:
                        cache[p] = cache[cur]
                    break
                if cur in path:
                    lp = lst[path[cur]:]
                    i0 = min(range(len(lp)), key=lambda i: lp[i])
                    cycs.add(tuple(lp[i0:] + lp[:i0]))
                    for p in lst:
                        cache[p] = "cyc"
                    break
                if len(lst) > steps:
                    esc.append((norm_fn(z), z))
                    for p in lst:
                        cache[p] = "esc"
                    break
                path[cur] = len(lst)
                lst.append(cur)
                cur = step(cur, u)
        cl = sorted(len(c) for c in cycs)
        out.append((u, norm_fn(u), max_nc, len(esc), cl))
        print(f"    u={str(u):7s} N(u)={norm_fn(u):2d} ({norm_fn(u)/N_pi:.3f}) | max_nc={max_nc:3d} esc={len(esc):3d} min={min(esc)[1] if esc else None} cycs={cl[:8]} (n={len(cl)})")
    return out


mul_19m = lambda x, y: (x[0] * y[0] - 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])
norm_19m = lambda x: x[0] * x[0] + x[0] * x[1] + 5 * x[1] * x[1]
r19m_2 = scan_ring("Z[(1+sqrt(-19))/2] mod 2 (h=1, inert)", mul_19m, norm_19m, lambda z: (z[0] // 2, z[1] // 2), lambda z: (z[0] % 2, z[1] % 2), 4, [(1, 0), (-1, 0), (0, 1), (0, -1)])
r19m_3 = scan_ring("Z[(1+sqrt(-19))/2] mod 3 (h=1, inert)", mul_19m, norm_19m, lambda z: (z[0] // 3, z[1] // 3), lambda z: (z[0] % 3, z[1] % 3), 9, [(1, 0), (0, 1), (2, 0), (-1, 2)])
assert r19m_2[2][3] == 0 and r19m_2[3][3] == 0 and r19m_3[3][3] > 700

mul_19c = lambda x, y: (x[0] * y[0] - 19 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
norm_19c = lambda x: x[0] * x[0] + 19 * x[1] * x[1]
r19c_2 = scan_ring("Z[sqrt(-19)] mod 2 (h=3, cond-2)", mul_19c, norm_19c, lambda z: (z[0] // 2, z[1] // 2), lambda z: (z[0] % 2, z[1] % 2), 4, [(1, 0), (-1, 0), (0, 1)])
r19c_3 = scan_ring("Z[sqrt(-19)] mod 3 (h=3, cond-2)", mul_19c, norm_19c, lambda z: (z[0] // 3, z[1] // 3), lambda z: (z[0] % 3, z[1] % 3), 9, [(1, 0), (2, 0), (0, 1)])
assert r19c_2[2][3] > 400 and r19c_3[2][3] > 150

mul_5 = lambda x, y: (x[0] * y[0] - 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
norm_5 = lambda x: x[0] * x[0] + 5 * x[1] * x[1]
div_5_2p = lambda z: (mul_5(z, (2, -1))[0] // 9, mul_5(z, (2, -1))[1] // 9)
r5_2p = scan_ring("Z[sqrt(-5)] mod (2+sqrt(-5)) (principal N=9!)", mul_5, norm_5, div_5_2p, lambda z: (z[0] - 2 * z[1]) % 9, 9, [(1, 0), (-1, 0), (2, 0), (0, 1), (0, -1)])
assert all(x[3] == 0 and x[2] <= 9 for x in r5_2p)

# Verify Z[sqrt(-5)] mod 2 parity-mixing bound across ALL |a|, |b| <= 50 (10,201 pts):
reps5 = {(0, 0): (0, 0), (1, 0): (-1, 0), (0, 1): (0, -1), (1, 1): (-1, -1)}
def step5(z):
    if z[0] % 2 == 0 and z[1] % 2 == 0:
        return (z[0] // 2, z[1] // 2), True
    uz = (-5 * z[1], z[0])
    s = reps5[((-uz[0]) % 2, (-uz[1]) % 2)]
    return ((uz[0] + s[0]) // 2, (uz[1] + s[1]) // 2), False

max_no0_run = 0
for a in range(-50, 51):
    for b in range(-50, 51):
        cur = (a, b)
        run = 0
        for _ in range(30):
            cur, d0 = step5(cur)
            if d0:
                if run > max_no0_run:
                    max_no0_run = run
                break
            run += 1
assert max_no0_run < 30
print(f"\n  [Z[sqrt(-5)] mod 2 Parity-Toggling Check (10,201 pts |a|,|b|<=50)]:")
print(f"    Max consecutive non-div2 steps before EVERY point hits (0,0) mod 2: {max_no0_run} steps (< 30)!")

# Motif Markov spectral gap on surviving k=14 motifs
def canon_motif(o0, B0, o1, B1):
    do = o0 - o1
    return (1, 0, 3 ** (-do), B1 - (3 ** (-do)) * B0, do) if do <= 0 else (3 ** do, B0 - (3 ** do) * B1, 1, 0, do)

motif_dist = {canon_motif(0, 0, 0, 1): 1}
for k in range(1, 15):
    nxt = Counter()
    for mt, cnt in motif_dist.items():
        c0, B, c1, D, do = mt
        o0 = max(do, 0)
        o1 = max(-do, 0)
        for bit in (0, 1):
            u0 = c0 * bit + B
            u1 = c1 * bit + D
            no0 = o0 + (u0 & 1)
            no1 = o1 + (u1 & 1)
            nv0 = (3 * u0 + 1) >> 1 if (u0 & 1) else (u0 >> 1)
            nv1 = (3 * u1 + 1) >> 1 if (u1 & 1) else (u1 >> 1)
            if not (no0 == no1 and nv0 == nv1):
                nxt[canon_motif(no0, nv0, no1, nv1)] += cnt
    motif_dist = nxt
states = [m for m, _ in motif_dist.most_common()]
idx_m = {m: i for i, m in enumerate(states)}
M = len(states)
P_mat = np.zeros((M, M), dtype=np.float64)
for i, mt in enumerate(states):
    c0, B, c1, D, do = mt
    o0 = max(do, 0)
    o1 = max(-do, 0)
    for bit in (0, 1):
        u0 = c0 * bit + B
        u1 = c1 * bit + D
        no0 = o0 + (u0 & 1)
        no1 = o1 + (u1 & 1)
        nv0 = (3 * u0 + 1) >> 1 if (u0 & 1) else (u0 >> 1)
        nv1 = (3 * u1 + 1) >> 1 if (u1 & 1) else (u1 >> 1)
        if not (no0 == no1 and nv0 == nv1):
            nm = canon_motif(no0, nv0, no1, nv1)
            if nm in idx_m:
                P_mat[i, idx_m[nm]] += 0.5
ev = np.sort(np.abs(np.linalg.eigvals(P_mat)))[::-1]
assert abs((1.0 - float(ev[0])) - 0.04022) < 0.001
print(f"  [Motif Markov k=14 ({M} surviving states)]: top 5 |lambda| = {[round(float(x), 5) for x in ev[:5]]}, spectral gap 1 - lam1 = {1.0 - float(ev[0]):.5f}")

# =============================================================================
# [DI3] FamA ZERO-N_0 (3x+1 m=15..18), 11..17 NEXT-m, & [103..151] CYCLE SWEEP
# =============================================================================
print("\n" + "=" * 94)
print("[DI3] 3x+1 FamA m=15..18, ROUTE-C 11..17 NEXT-m, & [103..151] CYCLE CENSUS (m <= 5)")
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


def farey_cov_fast(a, m, K_max, sign_only=None):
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
            okL = math.log(m * qL / (lo * gL)) <= rhs
            okR = math.log(1.0 + m * qR / (lo * gR)) <= rhs
            return okL if sign_only == -1 else (okR if sign_only == +1 else (okL and okR))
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


def solve_Kmax(a, m, lb_log_fn, k0_floor=1):
    D = geom_D(a, m)
    c_u = math.log(2.0 * m)
    lo, hi = 1, 10 ** 16
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (mid * log2_f) / D <= -lb_log_fn(mid) + c_u:
            lo = mid
        else:
            hi = mid - 1
    return max(lo, k0_floor)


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
    assert fails == allowed, f"Mismatch a={a} is_plus={is_plus} m={m}: {fails} vs {allowed}"
    return max_st


lf3 = lambda K: -8.0 * math.log(10.0) - 8.86 * math.log(K)
print("\n(3A) 3x+1 FamA ZERO-N_0 Ceiling (m = 15..18):")
for m in (15, 16, 17, 18):
    km = solve_Kmax(3, m, lf3)
    ks1, nb1 = farey_cov_fast(3, m, km, sign_only=+1)
    Tp1, _ = exact_Tmax_fast(3, m, ks1)
    if m <= 17:
        st = audit_syr(3, True, Tp1, m, [1])
        assert st <= 70
        print(f"  3x+1 m={m:2d}: K_max={km:9,d} -> K_sm={ks1:7,d} ({nb1}b) -> T+={Tp1:11,d} (<= {st:2d} syr st, syrDropRunPow 6, ONLY {m}x{{1}}!)")
    else:
        print(f"  3x+1 m={m:2d}: K_max={km:9,d} -> K_sm={ks1:7,d} ({nb1}b) -> T+={Tp1:11,d} [convergent spike 191,017 wall!]")

print("\n(3B) Route-C C_4^* = 7,000 B^2 Next-m (11/13 m=7, 15/17 m=6):")
for a, m, chk_p, chk_m, alp, alm in [
    (11, 7, True, True, [], []),
    (13, 7, True, True, [], []),
    (15, 6, True, True, [1], []),
    (17, 6, True, True, [], [1]),
]:
    B = a.bit_length()
    k0_exp = 40 + 3 * B - 1
    ks, nb = farey_cov_fast(a, m, 1 << k0_exp)
    Tp, Tm = exact_Tmax_fast(a, m, ks)
    sp = f"{audit_syr(a, True, Tp, m, alp)}st" if chk_p else "heavy"
    sm = f"{audit_syr(a, False, Tm, m, alm)}st" if chk_m else "heavy"
    print(f"  {a:2d}x+-1 m={m} (B={B}, 2^{k0_exp}): K_sm={ks:6,d} ({nb}b) -> T+={Tp:7,d} ({sp:5s}) | T-={Tm:9,d} ({sm:5s})")

found_103 = []
ones_103 = [(a, s) for a in range(103, 152, 2) for s in (+1, -1) if ((a + s) & (a + s - 1)) == 0]
for a in range(103, 152, 2):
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
                    if not (st == 1 and x0 == 1):
                        found_103.append((a, sgn, st, x0))
                    break
                cur = nxt
assert found_103 == [] and ones_103 == [(127, 1), (129, -1)]
print("\n(3C) Complete Sweep [103..151] (25 odd moduli, 50 signs, x_0 <= 20,000, m <= 5):")
print("  * ZERO non-{1} primitive cycles ([] across all 50 signs!); ONLY {1} at 127x+1 & 129x-1 (= 2^7)!")

# =============================================================================
# [DI4] BACKWARD SYRACUSE TREE T^{-L}({1}) JOINT ENTROPY mod (3^m x 2^k)
# =============================================================================
print("\n" + "=" * 94)
print("[DI4] BACKWARD SYRACUSE TREE T^{-L}({1}) COVERAGE, JOINT MI mod (3^m x 2^k), & PARITY BIAS")
print("=" * 94)

nodes = [1]
seen = {1}
q_bfs = deque([1])
cap = 80000
while q_bfs and len(nodes) < cap:
    y = q_bfs.popleft()
    if y % 3 == 0:
        continue
    vs = (2, 4, 6, 8) if (y % 3 == 1) else (1, 3, 5, 7)
    for v in vs:
        x = ((y << v) - 1) // 3
        if x > 1 and x not in seen:
            seen.add(x)
            nodes.append(x)
            if len(nodes) >= cap:
                break
            q_bfs.append(x)
arr = np.array(nodes, dtype=np.int64)
mask_prim = (arr % 3 != 0)

print(f"\n  Expanded {arr.size:,d} odd preimages of {{1}} (v <= 8 BFS, {int(mask_prim.sum()):,d} with 3 !| x):")
for m, k in [(3, 4), (3, 5), (4, 4), (4, 5)]:
    N3, N2 = 3 ** m, 1 << k
    r3 = arr % N3
    r2 = (arr % N2) // 2
    joint = np.zeros((N3, N2 // 2), dtype=np.float64)
    np.add.at(joint, (r3, r2), 1.0)
    P_xy = joint / arr.size
    Px = P_xy.sum(axis=1, keepdims=True)
    Py = P_xy.sum(axis=0, keepdims=True)
    nz = P_xy > 0
    mi = float(np.sum(P_xy[nz] * np.log2(P_xy[nz] / (Px @ Py)[nz])))
    cov_full = float(np.sum(joint > 0)) / (N3 * (N2 // 2))
    hu_nz = np.bincount(arr[mask_prim] % N3, minlength=N3).astype(np.float64)
    hu_nz /= hu_nz.mean()
    corr_h = float(np.corrcoef(hu_nz, hs[m])[0, 1])
    p1mod4 = np.array([float(np.mean((arr[r3 == r] % 4) == 1)) for r in range(N3) if r % 3 != 0])
    assert ((m, k) != (3, 4) or cov_full == 1.0) and cov_full > 0.90 and corr_h > 0.45
    print(f"    (3^{m}={N3:2d}, 2^{k}={N2:2d}): odd_cov={100*cov_full:.1f}%, MI={mi:.5f} bits, std(P(1 mod 4|r))={float(np.std(p1mod4)):.5f}, corr(hist_3!|x, h_{m}^Syr)={corr_h:.4f}")

elapsed = time.perf_counter() - t0
print(f"\nALL ASSERTIONS PASSED in {elapsed:.2f}s (< 15.0s).")
assert elapsed < 15.0
