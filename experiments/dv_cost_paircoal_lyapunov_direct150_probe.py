#!/usr/bin/env python3
"""
dv_cost_paircoal_lyapunov_direct150_probe.py
Report DV:
  [DV1] Optimal total-leaf (K, B) Lean cost curve W(B, K) = 2^{K-1} + surv_3(2^K, B) across K in [10..17]
        for 3x-1 (B = 112,270, C.K <= 664) and 3x+1 (330,750 / 1,635; 583,288 / 2,300; 860,564 / 2,965).
  [DV2] Exact pair coalescence (n, n + 2^r) (r = 0..4) and odd pairs (2m+1, 2m+3) under compressed T^k
        (k <= 24, 100% Gate G_+- invariance) vs un-normalized Syracuse step-times Syr^s (s <= 24).
  [DV3] mod-27 (Z[sqrt(+10)] mod 3) and mod-16 (Z[sqrt(-5)] mod 2) Haar-Markov stationary drift vs
        empirical transient E[Delta log W], E[Delta log |N|] and |a|,|b|<=200 (160,800 nonzero pts) Z[sqrt(-5)] check.
  [DV4] Supercritical direct-return x_min < B_min(a, s, k) expansion (ZERO Baker/Rhin/PNT):
        5x+-1, 7x+-1 (1 <= C.K <= 150), [13..19] (1 <= C.K <= 35), and [61..101] (1 <= C.K <= 10, 42 signs).
"""

from collections import Counter
from decimal import Decimal, getcontext
import math
import time
import numpy as np

getcontext().prec = 100
t0 = time.time()

ln2 = Decimal(2).ln()

print("=" * 94)
print("REPORT DV: (K,B) OPTIMAL COST, (n,n+2^r)/(2m+1,2m+3) COALESCENCE, QUAD DRIFT & [5..101] PUSH")
print("=" * 94)


# =============================================================================
# [DV1] OPTIMAL TOTAL-LEAF (K, B) COST CURVE (K IN [10..17])
# =============================================================================
def build_surv_by_k(max_K):
    """Build exact symbolic 2-adic fast-drop surviving odd residue sets for 2^K (10 <= K <= max_K)."""
    cur_surv = [1]
    res = {}
    for K in range(1, max_K + 1):
        M = 1 << K
        cands = cur_surv if K == 1 else (cur_surv + [r + (M >> 1) for r in cur_surv])
        nxt = []
        for r in cands:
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
                nxt.append(r)
        cur_surv = nxt
        if K >= 10:
            res[K] = list(cur_surv)
    return res


print("\n[DV1] OPTIMAL TOTAL-LEAF (K, B) LEAN COST CURVE (K = 10..17, 3 !| x)")
surv_by_K = build_surv_by_k(17)
for K in range(10, 18):
    M = 1 << K
    sv = surv_by_K[K]
    print(f"  K={K:2d} (M={M:6,d}, mask={M//2:6,d}): surv = {len(sv):5,d}/{M//2:6,d} ({100*len(sv)/(M//2):5.2f}%)")

dv1_best = {}
for B, lbl in [
    (112270, "3x-1 K<=664"),
    (330750, "3x+1 K<=1635"),
    (583288, "3x+1 K<=2300"),
    (860564, "3x+1 K<=2965"),
]:
    best = None
    totals = []
    for K in range(10, 18):
        M = 1 << K
        mask_work = M // 2
        exact_q1 = 0
        invM = M % 3
        for r in surv_by_K[K]:
            if r > B:
                continue
            max_j = (B - r) // M
            if max_j >= 1:
                bad_j = (-r * invM) % 3
                cnt_bad = (max_j // 3) if bad_j == 0 else ((max_j - bad_j) // 3 + 1 if max_j >= bad_j else 0)
                exact_q1 += max_j - cnt_bad
        small_box = 340
        for kk in range(10, K):
            lo_s, hi_s = (1 << kk) + 1, min(B, 1 << (kk + 1))
            if hi_s >= lo_s:
                off = 1 << kk
                for rr in surv_by_K[kk]:
                    v = rr + off
                    if lo_s <= v <= hi_s and (v % 3 != 0):
                        small_box += 1
        tot_leaves = exact_q1 + small_box
        tot_work = mask_work + tot_leaves
        totals.append(tot_work)
        if best is None or tot_work < best[3]:
            best = (K, mask_work, tot_leaves, tot_work)
    dv1_best[lbl] = best
    print(f"  * {lbl:13s} (B={B:7,d}): OPT K={best[0]} (mask={best[1]:5,d} + leaves={best[2]:6,d} = {best[3]:6,d}) | K10..17={totals}")

assert dv1_best["3x-1 K<=664"][0] == 11 and dv1_best["3x-1 K<=664"][3] == 6950
assert dv1_best["3x+1 K<=1635"][0] == 12 and dv1_best["3x+1 K<=1635"][3] == 17540
assert dv1_best["3x+1 K<=2300"][0] == 13 and dv1_best["3x+1 K<=2300"][3] == 28562
assert dv1_best["3x+1 K<=2965"][0] == 14 and dv1_best["3x+1 K<=2965"][3] == 39282


# =============================================================================
# [DV2] DYADIC PAIR COALESCENCE (n, n + 2^r) vs ODD (2m+1, 2m+3) & GATE G_+-
# =============================================================================
def canon_motif(o0, B0, o1, B1):
    do = o0 - o1
    return (1, 0, 3 ** (-do), B1 - (3 ** (-do)) * B0, do) if do <= 0 else (3 ** do, B0 - (3 ** do) * B1, 1, 0, do)


def step_motif(m_tup):
    c0, B, c1, D, do = m_tup
    o0 = max(do, 0)
    o1 = max(-do, 0)
    outs = []
    for bit in (0, 1):
        u0 = c0 * bit + B
        u1 = c1 * bit + D
        no0 = o0 + (u0 & 1)
        no1 = o1 + (u1 & 1)
        nv0 = (3 * u0 + 1) >> 1 if (u0 & 1) else (u0 >> 1)
        nv1 = (3 * u1 + 1) >> 1 if (u1 & 1) else (u1 >> 1)
        outs.append("COAL" if (no0 == no1 and nv0 == nv1) else canon_motif(no0, nv0, no1, nv1))
    return outs


def exact_compressed_coal(init_motif, horizon=24):
    cur = {init_motif: 1.0}
    cum = 0.0
    by_k = {}
    pre_gates = set()
    G_set = {(1, 0, 3, 1, -1), (3, 1, 1, 0, 1)}
    all_via_G = True
    for k in range(1, horizon + 1):
        nxt = Counter()
        step_p = 0.0
        for mt, w in cur.items():
            for o in step_motif(mt):
                if o == "COAL":
                    step_p += 0.5 * w
                    pre_gates.add(mt)
                    if mt not in G_set:
                        all_via_G = False
                else:
                    nxt[o] += 0.5 * w
        cum += step_p
        by_k[k] = cum
        cur = nxt
    return by_k, all_via_G, pre_gates


print("\n[DV2] DYADIC COALESCENCE (n, n+2^r) (r=0..4) vs ODD (2m+1, 2m+3) UNDER T^k & Syr^s (k, s <= 24)")
dv2_c24 = {}
for r in range(5):
    d = 1 << r
    by_k, all_G, gates = exact_compressed_coal((1, 0, 1, d, 0), 24)
    assert all_G and gates == {(1, 0, 3, 1, -1), (3, 1, 1, 0, 1)}
    dv2_c24[r] = by_k[24]
    print(f"  (n, n+{d:2d}) r={r} [exact T^k]: c_8={by_k[8]:.5f}, c_12={by_k[12]:.5f}, c_16={by_k[16]:.5f}, c_20={by_k[20]:.5f}, c_24={by_k[24]:.5f} | 100% G_+-={all_G}")

odd_init = step_motif((1, 0, 1, 2, 0))[1]
by_k_odd_shift, all_G_odd, gates_odd = exact_compressed_coal(odd_init, 23)
assert all_G_odd
by_k_odd = {1: 0.0}
for k in range(1, 24):
    by_k_odd[k + 1] = by_k_odd_shift[k]
print(f"  odd (2m+1, 2m+3) [exact T^k]: c_8={by_k_odd[8]:.5f}, c_12={by_k_odd[12]:.5f}, c_16={by_k_odd[16]:.5f}, c_20={by_k_odd[20]:.5f}, c_24={by_k_odd[24]:.5f} ({dv2_c24[0]/by_k_odd[24]:.2f}x slower than (n,n+1))")

N_mc = 200000
a_arr = np.arange(1, 2 * N_mc, 2, dtype=np.int64)
sa = a_arr.copy()
sb = a_arr + 2
cS = {}
for s in range(1, 25):
    ya = 3 * sa + 1
    while True:
        ev = (ya & 1) == 0
        if not np.any(ev):
            break
        ya[ev] >>= 1
    yb = 3 * sb + 1
    while True:
        ev = (yb & 1) == 0
        if not np.any(ev):
            break
        yb[ev] >>= 1
    sa, sb = ya, yb
    cS[s] = float(np.mean(sa == sb))
assert cS[12] > by_k_odd[24] and cS[24] > 0.27
print(f"  odd (2m+1, 2m+3) [Syr^s emp N=200k]: s_4={cS[4]:.5f}, s_8={cS[8]:.5f}, s_12={cS[12]:.5f}, s_16={cS[16]:.5f}, s_20={cS[20]:.5f}, s_24={cS[24]:.5f}")


# =============================================================================
# [DV3] QUOTIENT MARKOV DRIFT (Z[sqrt(+10)] mod 27, Z[sqrt(-5)] mod 16)
# =============================================================================
def min_reps(d, is_real, p):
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


print("\n[DV3] FINITE-QUOTIENT HAAR-MARKOV & EMPIRICAL LYAPUNOV DRIFT")
for lbl, d, is_r, p, Q in [
    ("Z[sqrt(+10)] mod 3 (Q=27)", 10, True, 3, 27),
    ("Z[sqrt(-5)]  mod 2 (Q=16)", 5, False, 2, 16),
]:
    reps = min_reps(d, is_r, p)
    Nst = Q * Q
    Qp = Q // p
    pi = np.ones(Nst, dtype=np.float64) / Nst
    is_div = np.zeros(Nst, dtype=bool)
    trans_base = np.zeros((Nst, 2), dtype=np.int64)
    for a in range(Q):
        for b in range(Q):
            idx = a * Q + b
            if a % p == 0 and b % p == 0:
                is_div[idx] = True
                a1, b1 = a // p, b // p
            else:
                na = (d * b) if is_r else (-d * b)
                nb = a
                s0, s1 = reps[(na % p, nb % p)]
                a1 = ((na - s0) // p) % Qp
                b1 = ((nb - s1) // p) % Qp
            trans_base[idx, 0] = a1
            trans_base[idx, 1] = b1
    offs = [i * Qp * Q + j * Qp for i in range(p) for j in range(p)]
    bidx = trans_base[:, 0] * Q + trans_base[:, 1]
    inv_p2 = 1.0 / (p * p)
    for _ in range(40):
        nxt = np.zeros(Nst, dtype=np.float64)
        for off in offs:
            np.add.at(nxt, bidx + off, pi * inv_p2)
        pi = nxt
    assert float(np.max(np.abs(pi - (1.0 / Nst)))) < 1e-12
    p_div_m = float(np.sum(pi[is_div]))
    drift_m = p_div_m * math.log(1.0 / (p * p)) + (1.0 - p_div_m) * math.log(d / (p * p))
    assert drift_m < -0.14

    divs = 0
    tots = 0
    sw = 0.0
    sn = 0.0
    cn = 0
    for a0 in range(-150, 151, 5):
        for b0 in range(-150, 151, 5):
            if a0 == 0 and b0 == 0:
                continue
            a, b = a0, b0
            seen = {(a, b)}
            for _ in range(300):
                w0 = a * a + d * b * b
                n0 = abs(a * a - d * b * b) if is_r else w0
                if a % p == 0 and b % p == 0:
                    a, b = a // p, b // p
                    divs += 1
                else:
                    na = d * b if is_r else -d * b
                    nb = a
                    s0, s1 = reps[(na % p, nb % p)]
                    a, b = (na - s0) // p, (nb - s1) // p
                tots += 1
                w1 = a * a + d * b * b
                n1 = abs(a * a - d * b * b) if is_r else w1
                if w0 > 0 and w1 > 0:
                    sw += math.log(w1 / w0)
                if n0 > 0 and n1 > 0:
                    sn += math.log(n1 / n0)
                    cn += 1
                if (a, b) in seen:
                    break
                seen.add((a, b))
    emp_w = sw / tots
    emp_n = sn / cn
    assert emp_w < -0.10 and emp_n < -0.10
    print(f"  * {lbl}: Markov Haar-exact p_div={p_div_m:.5f}, E_Haar[d logW]={drift_m:+.5f} | emp transient p_div={divs/tots:.5f}, E[d logW]={emp_w:+.5f}, E[d log|N|]={emp_n:+.5f} ({tots:,d} steps)")

# Also confirm Z[sqrt(-5)] mod 2 |a|,|b|<=200 (160,800 nonzero pts) 0 escapes:
reps_m5_2 = min_reps(5, False, 2)
memo5 = {}
esc5 = 0
tot5 = 0
for a0 in range(-200, 201):
    for b0 in range(-200, 201):
        if a0 == 0 and b0 == 0:
            continue
        tot5 += 1
        if (a0, b0) in memo5:
            if memo5[(a0, b0)] == "esc":
                esc5 += 1
            continue
        a, b = a0, b0
        path = []
        seen = set()
        out = None
        while True:
            if (a, b) in memo5:
                out = memo5[(a, b)]
                break
            if (a, b) in seen:
                out = "cyc"
                break
            seen.add((a, b))
            path.append((a, b))
            if len(path) > 400 or a * a + 5 * b * b > 10 ** 12:
                out = "esc"
                break
            if a % 2 == 0 and b % 2 == 0:
                a, b = a // 2, b // 2
            else:
                na, nb = -5 * b, a
                s0, s1 = reps_m5_2[(na % 2, nb % 2)]
                a, b = (na - s0) // 2, (nb - s1) // 2
        if out == "esc":
            esc5 += 1
        for pt in path:
            memo5[pt] = out
assert tot5 == 160800 and esc5 == 0
print(f"  * Z[sqrt(-5)] mod 2 (|a|,|b|<=200, {tot5:,d} nonzero pts): esc = {esc5}/{tot5} (0/160,801 w/ origin)!")


# =============================================================================
# [DV4] DIRECT-RETURN EXPANSION (5,7 k<=150; [13..19] k<=35; [61..101] k<=10)
# =============================================================================
def exact_bmin_small(a, max_k):
    rp, rm = [], []
    pa = 1
    for k in range(1, max_k + 1):
        pa *= a
        k0 = pa.bit_length()
        k1 = k0 - 1
        p2_0 = 1 << k0
        p2_1 = 1 << k1
        r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
        b0 = max(1, int(Decimal(1) / (r0 - Decimal(a))) - 1)
        while (a * b0 + 1) ** k >= p2_0 * (b0 ** k):
            b0 += 1
        if b0 >= 2:
            assert (a * (b0 - 1) + 1) ** k >= p2_0 * ((b0 - 1) ** k)
        rp.append((k, k0, b0))
        r1 = (Decimal(k1) * ln2 / Decimal(k)).exp()
        b1 = max(1, int(Decimal(1) / (Decimal(a) - r1)) - 1)
        while (a * b1 - 1) ** k <= p2_1 * (b1 ** k):
            b1 += 1
        if b1 >= 2:
            assert (a * (b1 - 1) - 1) ** k <= p2_1 * ((b1 - 1) ** k)
        rm.append((k, k1, b1))
    return rp, rm


print("\n[DV4] SUPERCRITICAL DIRECT-RETURN EXPANSION (5,7 k<=150; [13..19] k<=35; [61..101] k<=10)")
dv4_res = {}
max_bits_1319 = 0
max_bits_61101 = 0
for a, kr in [(5, 150), (7, 150)] + [(a, 35) for a in range(13, 20, 2)] + [(a, 10) for a in range(61, 102, 2)]:
    rp, rm = exact_bmin_small(a, kr)
    for is_p, tbl, lbl in [(True, rp, f"{a}x+1"), (False, rm, f"{a}x-1")]:
        pk = max(tbl, key=lambda x: x[2])
        bmax = pk[2]
        sgn = 1 if is_p else -1
        cycs = []
        mb = 0
        for x0 in range(1, bmax, 2):
            need_ks = [k for k, _, b in tbl if x0 < b]
            mk = max(need_ks)
            cur = x0
            seen = []
            mv = x0
            for st in range(1, mk + 1):
                seen.append(cur)
                y = a * cur + sgn
                if y <= 0:
                    break
                cur = y >> ((y & -y).bit_length() - 1)
                if cur > mv:
                    mv = cur
                if cur == x0 and st in need_ks and len(set(seen)) == st and x0 == min(seen):
                    cycs.append((st, tuple(seen)))
            mb = max(mb, mv.bit_length())
        if 13 <= a <= 19:
            max_bits_1319 = max(max_bits_1319, mb)
        elif a >= 61:
            max_bits_61101 = max(max_bits_61101, mb)
        dv4_res[lbl] = (bmax, pk, mb, cycs)
        if a <= 19 or cycs or bmax >= 40:
            print(f"  {lbl:6s} (k<={kr:3d}): B_max={bmax:5d} (k={pk[0]:3d},K={pk[1]:3d}), bits={mb:3d}, cycs={cycs}")

assert dv4_res["5x+1"][3] == [(2, (1, 3)), (3, (13, 33, 83)), (3, (17, 43, 27))]
assert dv4_res["5x-1"][3] == [(1, (1,))]
assert dv4_res["7x+1"][3] == [(1, (1,))]
assert dv4_res["15x+1"][3] == [(1, (1,))]
assert dv4_res["17x-1"][3] == [(1, (1,))]
assert dv4_res["63x+1"][3] == [(1, (1,))]
assert dv4_res["65x-1"][3] == [(1, (1,))]
for lbl, info in dv4_res.items():
    if lbl not in ("5x+1", "5x-1", "7x+1", "15x+1", "17x-1", "63x+1", "65x-1"):
        assert info[3] == [], f"Unexpected cycle in {lbl}: {info[3]}"
assert max_bits_1319 == 101 and max_bits_61101 == 61
print(f"  * CERTIFIED ZERO-BAKER/PNT: [13..19] (k<=35) max {max_bits_1319}b <= UInt128; [61..101] (42 signs, k<=10) max {max_bits_61101}b <= UInt64, ONLY 63+/65- {{1}}!")

elapsed = time.time() - t0
print(f"\nALL REPORT DV ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
