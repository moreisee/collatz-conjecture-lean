#!/usr/bin/env python3
"""
dg_gliders_fourierinf_motifs_cyc101_probe.py
============================================
Report DG (#914):
  [DG1] Glider Search in Z[(1+sqrt(-15))/2] (h=2), Z[sqrt(-15)], Z[sqrt(-6)], & Deep Z[sqrt(-5)] (N<=10,000):
        - Maximal Z[(1+sqrt(-15))/2] vs conductor-2 Z[sqrt(-15)] (mod 2 & 3, u=w critical vs sqrt(-15));
        - Z[sqrt(-6)] mod 2 (-1,-5) chaotic low-div0 repeller analysis (div0=0.189 < 0.2263, ~10^46);
        - Exhaustive Z[sqrt(-5)] mod 2, u=sqrt(-5) scan across N <= 5,000 (7,023 pts) & N <= 10,000
          confirming ZERO escapes (0/14k, [1, 14^8]) + explicit 2-adic parity halving obstruction!
  [DG2] Iterated x2 Fourier Convolution Law c_{Syr}(2^L q) & l^inf Step Amplification (m = 3..11):
        - Verifies c(2^L q) - 2^{-L}c(q) == sum_{j=1}^L 2^{-(L+1-j)} e(-2^{j-1}q) c(3*2^{j-1}q) (<1e-14);
        - Verifies full-order explicit level m-1 -> m kernel (L = 2*3^{m-1});
        - Tracks I_m := max_{3!|a} |c(a/3^m)| (all peaks on +-2^j!): slow decay 0.252 -> 0.0319 (ratio
          0.702 -> 0.835, reaching 13.42x above 3^{-m/2} by m=11!).
  [DG3] Exact Algebraic Motif Grammar of 2-Adic Coalescence (k <= 20):
        - Proves & verifies 100.00% (8,638/8,638 leaves, 421,643/421,643 residues at k=20) coalesce
          STRICTLY through the 2 collision gates G_- = (x, 3x+1, -1) [91.56%] & G_+ = (3x+1, x, +1) [8.44%];
        - Enumerates Top-20 surviving algebraic motifs at k=12 (516 distinct motifs / 2,620 survivors).
  [DG4] Odd-a Cycle Sweep [51..101] (x_0 <= 20,000, m <= 5) & 61..65 (m = 1..3, B=6 & first B=7!) Route-C:
        - ZERO non-{1} primitive m<=5 cycles across all 26 odd moduli (ONLY {1} at 63x+1 & 65x-1!);
        - Route-C C_4^*(B) = 7,000 B^2 budgets for 61, 63 (B=6) & 65 (first B=7, k>=2^60), <=15 syr steps!
"""

import math
import time
from collections import Counter
from decimal import Decimal, getcontext

import numpy as np

t0 = time.perf_counter()

# =============================================================================
# [DG1] Z[(1+sqrt(-15))/2], Z[sqrt(-15)], Z[sqrt(-6)] & DEEP Z[sqrt(-5)] (N<=10k)
# =============================================================================
print("=" * 94)
print("[DG1] Z[(1+sqrt(-15))/2] vs Z[sqrt(-15)], Z[sqrt(-6)] REPELLER, & Z[sqrt(-5)] N <= 10,000")
print("=" * 94)


def run_quad15(is_max, pi, u_list, N_max=400, steps=400):
    def mul(x, y):
        if is_max:
            return (x[0] * y[0] - 4 * x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])
        return (x[0] * y[0] - 15 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def norm(x):
        return (x[0] * x[0] + x[0] * x[1] + 4 * x[1] * x[1]) if is_max else (x[0] * x[0] + 15 * x[1] * x[1])

    reps = {}
    for _, pt in sorted([(norm((a, b)), (a, b)) for a in range(-pi, pi + 1) for b in range(-pi, pi + 1)]):
        k = (pt[0] % pi, pt[1] % pi)
        if k not in reps:
            reps[k] = pt

    def step(z, u):
        if z[0] % pi == 0 and z[1] % pi == 0:
            return (z[0] // pi, z[1] // pi)
        uz = mul(u, z)
        s = reps[((-uz[0]) % pi, (-uz[1]) % pi)]
        return ((uz[0] + s[0]) // pi, (uz[1] + s[1]) // pi)

    pts = [(a, b) for a in range(-22, 23) for b in range(-12, 13) if norm((a, b)) <= N_max]
    nm = "Z[(1+sqrt(-15))/2]" if is_max else "Z[sqrt(-15)]"
    print(f"\n  [{nm} mod pi={pi} (N={pi*pi}, {len(pts)} pts <= {N_max})]:")
    out = []
    for u in u_list:
        esc = []
        cycs = set()
        max_nc = 0
        for z in pts:
            if z != (0, 0) and norm(step(z, u)) >= norm(z):
                max_nc = max(max_nc, norm(z))
            cur = z
            seen = {}
            for st in range(steps):
                if cur in seen:
                    c = cur
                    lp = []
                    while True:
                        lp.append(c)
                        c = step(c, u)
                        if c == cur:
                            break
                    i0 = min(range(len(lp)), key=lambda i: lp[i])
                    cycs.add(tuple(lp[i0:] + lp[:i0]))
                    break
                seen[cur] = st
                cur = step(cur, u)
            else:
                esc.append((norm(z), z))
        cl = sorted(len(c) for c in cycs)
        out.append((u, norm(u), max_nc, len(esc), cl))
        print(f"    u={str(u):7s} N(u)={norm(u):2d} ({norm(u)/(pi*pi):.3f}): max_nc={max_nc:3d} esc={len(esc):3d} min_esc={min(esc)[:2] if esc else None} cycs={cl[:10]}{'..' if len(cl)>10 else ''} (n={len(cl)})")
    return out


q15m_2 = run_quad15(True, 2, [(1, 0), (-1, 0), (0, 1), (0, -1), (-1, 2)])
q15m_3 = run_quad15(True, 3, [(1, 0), (-1, 0), (0, 1), (2, 0), (-1, 2)])
q15c_2 = run_quad15(False, 2, [(1, 0), (-1, 0), (0, 1)])
q15c_3 = run_quad15(False, 3, [(1, 0), (-1, 0), (2, 0), (0, 1)])
assert q15m_2[2][3] == 0 and q15m_2[2][4] == [1] and q15m_2[4][3] > 600
assert q15c_2[2][4] == [1, 31] and len(q15c_3[3][4]) == 21

# Z[sqrt(-6)] mod 2 (-1, -5) repeller inspection (st=1..1500)
reps6 = {(0, 0): (0, 0), (1, 0): (-1, 0), (0, 1): (0, -1), (1, 1): (-1, -1)}
cur = (-1, -5)
div0_blocks = []
run_no0 = 0
for st in range(1, 1501):
    if cur[0] % 2 == 0 and cur[1] % 2 == 0:
        cur = (cur[0] // 2, cur[1] // 2)
        div0_blocks.append(run_no0)
        run_no0 = 0
    else:
        uz = (-6 * cur[1], cur[0])
        s = reps6[((-uz[0]) % 2, (-uz[1]) % 2)]
        cur = ((uz[0] + s[0]) // 2, (uz[1] + s[1]) // 2)
        run_no0 += 1
n_d0 = len(div0_blocks)
log_N6 = math.log10(cur[0] ** 2 + 6 * cur[1] ** 2)
assert n_d0 == 283 and log_N6 > 46.0
print(f"\n  [Z[sqrt(-6)] mod 2, u=sqrt(-6) Repeller Analysis]:")
print(f"    (-1,-5) over 1,500 steps: div0={n_d0}/1500 ({n_d0/1500:.4f} < crit log(3/2)/log 6 = {math.log(1.5)/math.log(6):.4f}),")
print(f"    max run between divisions = {max(div0_blocks)} steps, mean gap = {1500/n_d0:.2f} (vs 4.00 unbiased!), final log10(N) = {log_N6:.2f}.")

# Deep Z[sqrt(-5)] mod 2, u=sqrt(-5) scan up to N <= 5,000 AND N <= 10,000
reps5 = {(0, 0): (0, 0), (1, 0): (-1, 0), (0, 1): (0, -1), (1, 1): (-1, -1)}


def step5(z):
    if z[0] % 2 == 0 and z[1] % 2 == 0:
        return (z[0] // 2, z[1] // 2)
    uz = (-5 * z[1], z[0])
    s = reps5[((-uz[0]) % 2, (-uz[1]) % 2)]
    return ((uz[0] + s[0]) // 2, (uz[1] + s[1]) // 2)


def scan_zsqrt5(N_lim):
    t_s = time.perf_counter()
    cache = {}
    la = int(math.sqrt(N_lim)) + 1
    lb = int(math.sqrt(N_lim / 5.0)) + 1
    pts = [(a, b) for a in range(-la, la + 1) for b in range(-lb, lb + 1) if a * a + 5 * b * b <= N_lim]
    esc = 0
    maxN = 0
    cycs = set()
    for z in pts:
        if z in cache:
            continue
        cur = z
        path = {}
        lst = []
        while True:
            if cur in cache:
                res = cache[cur]
                if res == "esc":
                    esc += 1
                for p in lst:
                    cache[p] = res
                break
            if cur in path:
                lp = lst[path[cur]:]
                i0 = min(range(len(lp)), key=lambda i: lp[i])
                cycs.add(tuple(lp[i0:] + lp[:i0]))
                for p in lst:
                    cache[p] = "cyc"
                break
            if len(lst) > 1500:
                esc += 1
                for p in lst:
                    cache[p] = "esc"
                break
            path[cur] = len(lst)
            lst.append(cur)
            cur = step5(cur)
            nv = cur[0] * cur[0] + 5 * cur[1] * cur[1]
            if nv > maxN:
                maxN = nv
    return len(pts), esc, maxN, sorted(len(c) for c in cycs), time.perf_counter() - t_s


n5_5k, e5_5k, mx5_5k, c5_5k, dt5_5k = scan_zsqrt5(5000)
n5_10k, e5_10k, mx5_10k, c5_10k, dt5_10k = scan_zsqrt5(10000)
assert e5_5k == 0 and e5_10k == 0 and c5_5k == [1, 14, 14, 14, 14, 14, 14, 14, 14] and c5_10k == c5_5k
print(f"\n  [Deep Z[sqrt(-5)] mod 2, u=sqrt(-5) Zero-Escape Verification]:")
print(f"    * N <=  5,000 ({n5_5k:,d} pts, {dt5_5k:.3f}s): esc = {e5_5k}, max_N_visited = {mx5_5k:,d}, cycs = {c5_5k}")
print(f"    * N <= 10,000 ({n5_10k:,d} pts, {dt5_10k:.3f}s): esc = {e5_10k}, max_N_visited = {mx5_10k:,d}, cycs = {c5_10k}")
print(f"    * 2-adic obstruction: critical div0 threshold log(5/4)/log(5) = {math.log(1.25)/math.log(5):.4f} << 0.2500,")
print("      and T(a,b) flips (a mod 2, b mod 2) so fixed-small-coordinate gliders like (-14,-2) cannot lock away from (0,0) mod 2!")

# =============================================================================
# [DG2] ITERATED x2 FOURIER CONVOLUTION LAW c_{Syr}(2^L q) & l^inf AMPLIFICATION
# =============================================================================
print("\n" + "=" * 94)
print("[DG2] ITERATED x2 FOURIER CONVOLUTION LAW c_{Syr}(2^L q) & l^inf STEP AMPLIFICATION (m = 3..11)")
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
for m in range(1, 12):
    hs.append(solve_Ka_exact(3, hs[-1]))

print("\n  Exact identity: c(2^L q) - 2^{-L}c(q) == sum_{j=1}^L 2^{-(L+1-j)} e(-2^{j-1}q) c(3*2^{j-1}q):")
print(f"  {'m':>2s} {'N=3^m':>7s} | {'L=6 err':>9s} {'full-ord err':>12s} | {'max_{3!|a}|c|':>13s} {'peak xi':>8s} {'step rat':>9s} {'3^(-m/2)':>9s} {'peak/arch':>10s}")

prev_linf = None
for m in range(3, 12):
    N = 3 ** m
    c = np.fft.fft(hs[m]) / N
    xi = np.arange(N, dtype=np.int64)
    prim = (xi % 3 != 0)
    L = 6
    lhs = c[(pow(2, L, N) * xi) % N] - (2.0 ** (-L)) * c
    rhs = np.zeros(N, dtype=np.complex128)
    for j in range(1, L + 1):
        p2 = pow(2, j - 1, N)
        rhs += (2.0 ** (-(L + 1 - j))) * np.exp(-2j * np.pi * ((p2 * xi) % N) / N) * c[(3 * p2 * xi) % N]
    err_L6 = float(np.max(np.abs(lhs - rhs)))
    assert err_L6 < 1e-14

    err_full_str = "   -        "
    if m <= 5:
        L_ord = 2 * (3 ** (m - 1))
        assert pow(2, L_ord, N) == 1
        rhs_f = np.zeros(N, dtype=np.complex128)
        for j in range(1, L_ord + 1):
            p2 = pow(2, j - 1, N)
            rhs_f += (2.0 ** (-(L_ord + 1 - j))) * np.exp(-2j * np.pi * ((p2 * xi) % N) / N) * c[(3 * p2 * xi) % N]
        c_rec = rhs_f / (1.0 - 2.0 ** (-L_ord))
        err_full = float(np.max(np.abs(c[prim] - c_rec[prim])))
        assert err_full < 1e-14
        err_full_str = f"{err_full:12.2e}"

    linf = float(np.max(np.abs(c[prim])))
    pk_xi = int(xi[prim][np.argmax(np.abs(c[prim]))])
    # Verify pk_xi is strictly of form +-2^j mod N!
    xi_c = pk_xi if pk_xi <= N // 2 else pk_xi - N
    abs_xic = abs(xi_c)
    assert (abs_xic & (abs_xic - 1)) == 0, f"Peak not +-2^j: {xi_c}"
    amp = (linf / prev_linf) if prev_linf else 0.0
    prev_linf = linf
    arch = 3.0 ** (-0.5 * m)
    print(f"  {m:2d} {N:7d} | {err_L6:9.2e} {err_full_str} | {linf:13.6f} {xi_c:+8d} {amp:9.4f} {arch:9.5f} {linf/arch:9.2f}x")

# =============================================================================
# [DG3] EXACT ALGEBRAIC MOTIF GRAMMAR OF 2-ADIC COALESCENCE (k <= 20)
# =============================================================================
print("\n" + "=" * 94)
print("[DG3] EXACT ALGEBRAIC MOTIF GRAMMAR OF 2-ADIC COALESCENCE (G_- & G_+ COLLISION GATES, k <= 20)")
print("=" * 94)


def canon_motif(o0, B0, o1, B1):
    do = o0 - o1
    if do <= 0:
        return (1, 0, 3 ** (-do), B1 - (3 ** (-do)) * B0, do)
    return (3 ** do, B0 - (3 ** do) * B1, 1, 0, do)


motif_dist = {canon_motif(0, 0, 0, 1): 1}
gate_cnt_by_k = {}
k12_top20 = None
for k in range(1, 21):
    nxt = Counter()
    g_k = Counter()
    for m_tup, cnt in motif_dist.items():
        c0, B, c1, D, do = m_tup
        o0 = max(do, 0)
        o1 = max(-do, 0)
        for bit in (0, 1):
            u0 = c0 * bit + B
            u1 = c1 * bit + D
            no0 = o0 + (u0 & 1)
            no1 = o1 + (u1 & 1)
            nv0 = (3 * u0 + 1) >> 1 if (u0 & 1) else (u0 >> 1)
            nv1 = (3 * u1 + 1) >> 1 if (u1 & 1) else (u1 >> 1)
            if no0 == no1 and nv0 == nv1:
                assert m_tup in ((1, 0, 3, 1, -1), (3, 1, 1, 0, 1)), f"Non-gate leaf: {m_tup}"
                g_k[m_tup] += cnt
            else:
                nxt[canon_motif(no0, nv0, no1, nv1)] += cnt
    motif_dist = nxt
    gate_cnt_by_k[k] = g_k
    if k == 12:
        k12_top20 = motif_dist.most_common(20)
        k12_distinct = len(motif_dist)
        k12_surv = sum(motif_dist.values())

G_minus = (1, 0, 3, 1, -1)
G_plus = (3, 1, 1, 0, 1)
print("\n  [THEOREM]: 100.00% (8,638/8,638 minimal leaves & 421,643/421,643 residues for k<=20) merge ONLY via")
print("             G_- = (x, 3x + 1, -1) and G_+ = (3x + 1, x, +1) (since T(u)=T(v) <=> one is 3w+1, one is w)!")
for K in (8, 12, 16, 20):
    gm = sum(gate_cnt_by_k[k][G_minus] * (1 << (K - k)) for k in range(1, K + 1))
    gp = sum(gate_cnt_by_k[k][G_plus] * (1 << (K - k)) for k in range(1, K + 1))
    tot = gm + gp
    l_m = sum(gate_cnt_by_k[k][G_minus] for k in range(1, K + 1))
    l_p = sum(gate_cnt_by_k[k][G_plus] for k in range(1, K + 1))
    print(f"    k={K:2d}: c_k={tot}/{1<<K} ({tot/(1<<K):.6f}) | G_-: {gm:6,d} ({100*gm/tot:6.2f}%, {l_m:4,d} leaves) | G_+: {gp:5,d} ({100*gp/tot:5.2f}%, {l_p:4,d} leaves)")
assert gm + gp == 421643 and l_m + l_p == 8638

print(f"\n  Top 20 Surviving Motifs at k = 12 ({k12_distinct} distinct motifs across {k12_surv:,d} survivors):")
for idx_m, (mt, cnt) in enumerate(k12_top20, 1):
    c0, B, c1, D, do = mt
    s0 = "x" if (c0 == 1 and B == 0) else f"{c0}x{B:+d}"
    s1 = "x" if (c1 == 1 and D == 0) else f"{c1}x{D:+d}"
    print(f"    #{idx_m:2d}: ({s0:>7s}, {s1:>7s}, do={do:+2d}) -> {cnt:3d} ({100*cnt/k12_surv:4.2f}%)")

# =============================================================================
# [DG4] ODD-a CYCLE SWEEP [51..101] (x_0 <= 20,000, m <= 5) & 61..65 ROUTE-C
# =============================================================================
print("\n" + "=" * 94)
print("[DG4] ODD-a CYCLE SWEEP [51..101] (x_0 <= 20,000, m <= 5) & 61, 63 (B=6), 65 (FIRST B=7!) ROUTE-C")
print("=" * 94)

t_sw = time.perf_counter()
found_non1 = []
ones_51_101 = []
for a in range(51, 102, 2):
    for sgn in (+1, -1):
        if ((a + sgn) & (a + sgn - 1)) == 0:
            ones_51_101.append((a, sgn))
        for x0 in range(1, 20001, 2):
            if a % 3 == 0 and x0 % 3 == 0:
                continue
            cur = x0
            for st in range(1, 6):
                y = a * cur + sgn
                v = (y & -y).bit_length() - 1
                nxt = y >> v
                if nxt < x0:
                    break
                if nxt == x0:
                    if not (st == 1 and x0 == 1):
                        found_non1.append((a, sgn, st, x0))
                    break
                cur = nxt
assert found_non1 == [] and ones_51_101 == [(63, 1), (65, -1)]
print(f"\n  (4A) Complete Sweep [51..101] (26 moduli, 52 signs, x_0 <= 20,000, m <= 5) in {time.perf_counter()-t_sw:.2f}s:")
print(f"    * Non-{{1}} primitive cycles: ZERO ([] across ALL 52 signs!)")
print(f"    * Fixed-point {{1}} cycles:   ONLY 63x + 1 (63+1 = 64 = 2^6) & 65x - 1 (65-1 = 64 = 2^6)!")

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
    return int(Decimal(m) / (Decimal(a - 2) * best_gp)), int(Decimal(m) / (Decimal(a - 2) * best_gm))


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


print("\n  (4B) Route-C C_4^*(B) = 7,000 B^2 Budgets for 61, 63 (B=6, k>=2^57) & 65 (FIRST B=7, k>=2^60), m=1..3:")
for a in (61, 63, 65):
    B = a.bit_length()
    k0_exp = 40 + 3 * B - 1
    km = 1 << k0_exp
    for m in (1, 2, 3):
        if m == 1:
            ks, nb, Tp, Tm = 1, 1, 1, 1
        else:
            ks, nb = farey_cov_fast(a, m, km)
            Tp, Tm = exact_Tmax_fast(a, m, ks)
        alp = [1] if (a == 63) else []
        alm = [1] if (a == 65) else []
        stp = audit_syr(a, True, Tp, m, alp)
        stm = audit_syr(a, False, Tm, m, alm)
        assert stp <= 20 and stm <= 20
        cp = f"{m}x{{1}}" if alp else "EMPTY"
        cm = f"{m}x{{1}}" if alm else "EMPTY"
        print(f"    a={a} (B={B}, 2^{k0_exp}) m={m}: K_sm={ks:3d} ({nb}b) -> T+={Tp:3d} ({stp:2d}st, {cp:5s}) | T-={Tm:3d} ({stm:2d}st, {cm:5s})")

elapsed = time.perf_counter() - t0
print(f"\nALL ASSERTIONS PASSED in {elapsed:.2f}s (< 15.0s).")
assert elapsed < 15.0
