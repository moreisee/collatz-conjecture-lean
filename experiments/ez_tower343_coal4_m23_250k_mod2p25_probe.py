#!/usr/bin/env python3
"""
Report EZ (250,000-Sign Quarter-Million Milestone!!):
  [EZ1] Prime-Power Towers |lambda_2(P_{p^e})| (p^e in {7, 49, 343} and {13, 169})
        + 4-Point Quadruple Coalescence (x, x+1, x+2, x+3) Across 800 x 1,500-bit
        Orbits (t <= 2,000) & 100% Odd-Count Alignment o_a == o_b == o_c == o_d.
  [EZ2] Unbounded Elementary m = 22 [21..31] (closes [5..31]), m = 23 [5..19] (8 moduli,
        16 signs), & Direct-Return 5x+-1 (1 <= C.K <= 800: k=643 & k=789 cliffs),
        11x+-1 (1 <= C.K <= 400).
  [EZ3] [225,003..250,001] 250,000-Sign Quarter-Million Milestone Census (12,500 moduli =
        25,000 signs, m <= 5, x_0 <= 2,000), closing 125,000 odd moduli = 250,000 signs [3..250,001].
  [EZ4] Vectorized 3x+1 mod 2^{25} Drop-Sieve (33,554,432 states in < 1.3s!): Exact
        |surv_{25}| = 654,280 (rho_{25} = 0.012999) & K=10..25 Scaling at B = 10^{12}.
"""

import math
import random
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 140
ln2 = Decimal(2).ln()

print("=" * 102)
print("REPORT EZ: P_{343}/P_{169} TOWERS & 4-PT COALESCENCE, m=22/23 & DR800, 250K-SIGN CENSUS, & mod 2^{25}")
print("=" * 102)


# =============================================================================
# [EZ1] PRIME-POWER TOWERS & 4-POINT QUADRUPLE COALESCENCE (x, x+1, x+2, x+3)
# =============================================================================
print("\n[EZ1] PRIME-POWER TOWERS P_{p^e} & 4-POINT COALESCENCE (800 x 1,500-bit, t <= 2,000)")
tower_rows = {}
for m in (7, 49, 343, 13, 169):
    L = 1
    c = 2 % m
    while c != 1:
        c = (c * 2) % m
        L += 1
    inv2 = pow(2, -1, m)
    denom_inv = 1.0 / (1.0 - math.ldexp(1.0, -L)) if L < 1000 else 1.0
    P = np.zeros((m, m), dtype=float)
    xs = np.arange(m)
    cur = (3 * xs + 1) % m
    for v in range(1, min(L + 1, 120)):
        cur = (cur * inv2) % m
        P[xs, cur] += math.ldexp(1.0, -v) * denom_inv
    ev = np.sort(np.abs(np.linalg.eigvals(P)))[::-1]
    J = np.ones((m, m)) / m
    s2 = float(np.linalg.svd(P @ P - J, compute_uv=False)[0])
    tower_rows[m] = (L, float(ev[1]), float(ev[2]), s2)
    print(f"  * m={m:3d} (ord={L:3d}): |lambda_2|={ev[1]:.6f}, |lambda_3|={ev[2]:.6f}, sigma_2(C^2)={s2:.6f}")

assert tower_rows[7][1] < tower_rows[49][1] < tower_rows[343][1] < 0.60
assert abs(tower_rows[169][1] - tower_rows[13][1]) < 1e-12

rng = random.Random(2025)
xs4 = [rng.randrange(1 << 1499, 1 << 1500) for _ in range(800)]
c2 = c3 = c4 = c4_eq_o = 0
c4_steps = []
for x in xs4:
    ca, cb, cc, cd = x, x + 1, x + 2, x + 3
    oa = ob = oc = od = 0
    f2 = f3 = False
    for step in range(1, 2001):
        if ca & 1:
            ca = (3 * ca + 1) >> 1
            oa += 1
        else:
            ca >>= 1
        if cb & 1:
            cb = (3 * cb + 1) >> 1
            ob += 1
        else:
            cb >>= 1
        if cc & 1:
            cc = (3 * cc + 1) >> 1
            oc += 1
        else:
            cc >>= 1
        if cd & 1:
            cd = (3 * cd + 1) >> 1
            od += 1
        else:
            cd >>= 1
        if not f2 and ca == cb:
            f2 = True
            c2 += 1
        if not f3 and ca == cb == cc:
            f3 = True
            c3 += 1
        if ca == cb == cc == cd:
            c4 += 1
            c4_steps.append(step)
            if oa == ob == oc == od:
                c4_eq_o += 1
            break

assert c4 == c4_eq_o and c4 > 450
c4_steps.sort()
print(
    f"  * 4-Point Coalescence (800 x 1,500-bit, t <= 2,000): "
    f"c^(2)={c2}/800, c^(3)={c3}/800, c^(4)={c4}/800 (med={c4_steps[len(c4_steps)//2]} steps), "
    f"o_a==o_b==o_c==o_d: {c4_eq_o}/{c4} (100.0%!)"
)


# =============================================================================
# [EZ2] UNBOUNDED m = 22 [21..31], m = 23 [5..19], & DR 5x+-1 (<=800), 11x+-1 (<=400)
# =============================================================================
print("\n[EZ2] UNBOUNDED m = 22 [21..31], m = 23 [5..19], & DIRECT-RETURN 5x+-1 (<=800), 11x+-1 (<=400)")
for mv, rng_a, lbl_r, exp_mb in [
    (22, range(21, 32, 2), "m=22 [21..31] (6 moduli, 12 signs; closes [5..31])", (134, "31x+1 (K=109)")),
    (23, range(5, 20, 2), "m=23 [5..19] (8 moduli, 16 signs)", (168, "17x-1 (K=94)")),
]:
    prim, sub, f1, bgt1, mb = [], [], 0, 0, (0, "")
    for a in rng_a:
        am, apm, amm = a ** mv, (a + 1) ** mv, (a - 1) ** mv
        for sgn, lo, hi, k0, sf in [
            (+1, am, apm, am.bit_length(), True),
            (-1, amm, am, max(1, amm.bit_length() - 1), False),
        ]:
            K = k0 + (1 if (sf and (1 << k0) <= lo) or (not sf and (1 << k0) < lo) else 0)
            sb = False
            while ((1 << K) <= hi) if sf else ((1 << K) < hi):
                p2 = 1 << K
                r = (Decimal(K) * ln2 / Decimal(mv)).exp()
                b = max(1, int(Decimal(1) / (r - Decimal(a) if sf else Decimal(a) - r)) - 2)
                while ((a * b + sgn) ** mv >= p2 * (b ** mv)) if sf else ((a * b + sgn) ** mv <= p2 * (b ** mv)):
                    b += 1
                if b > 1:
                    sb = True
                    sc = "+" if sgn > 0 else "-"
                    if b > mb[0]:
                        mb = (b, f"{a}x{sc}1 (K={K})")
                    for x0 in range(1, b, 2):
                        x, seen, tv = x0, [], 0
                        for _ in range(mv):
                            seen.append(x)
                            y = a * x + sgn
                            v = (y & -y).bit_length() - 1
                            tv += v
                            x = y >> v
                        if x == x0 and tv == K:
                            us = len(set(seen))
                            if us == 1:
                                f1 += 1
                            elif x0 == min(seen):
                                (prim if us == mv else sub).append((a, sc, us, tuple(seen[:us])))
                K += 1
            if sb:
                bgt1 += 1
    assert prim == [] and sub == [] and mb == exp_mb
    print(f"  * {lbl_r}: max_B_min={mb}, B>1={bgt1}, 0 primitive {mv}-cycles! (sub=[], {f1} {{1}})")


def build_5x_sieve_and_tables(sgn):
    cur_s = [1]
    for K in range(1, 15):
        M = 1 << K
        cands = cur_s if K == 1 else (cur_s + [r + (M >> 1) for r in cur_s])
        nxt = []
        for r in cands:
            c, d = M, r
            dropped = False
            while (c & 1) == 0:
                yc, yd = 5 * c, 5 * d + sgn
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
        cur_s = nxt

    B_MAC = 18
    N_MAC = 1 << B_MAC
    tab_s = np.zeros(N_MAC, dtype=np.int32)
    tab_coef = np.ones(N_MAC, dtype=np.uint64)
    tab_add = np.zeros(N_MAC, dtype=np.uint64)
    t1_s = np.zeros(N_MAC, dtype=np.int32)
    t1_coef = np.ones(N_MAC, dtype=np.uint64)
    t1_add = np.zeros(N_MAC, dtype=np.uint64)
    for r in range(1, N_MAC, 2):
        x_cur = r
        tv = 0
        s = 0
        for stp in range(1, 11):
            y = 5 * x_cur + sgn
            v = (y & -y).bit_length() - 1
            if tv + v < B_MAC:
                tv += v
                s = stp
                x_cur = y >> v
                if stp == 1:
                    t1_s[r] = 1
                    t1_coef[r] = 5 << (B_MAC - tv)
                    t1_add[r] = x_cur
            else:
                break
        if s > 0:
            tab_s[r] = s
            tab_coef[r] = (5 ** s) << (B_MAC - tv)
            tab_add[r] = x_cur
    return cur_s, (B_MAC, (1 << B_MAC) - 1, tab_s, tab_coef, tab_add, t1_s, t1_coef, t1_add)


def run_5x_numpy(xs_arr, target_steps, sgn, tables):
    B_MAC, BMASK, tab_s, tab_coef, tab_add, t1_s, t1_coef, t1_add = tables
    BASE24 = 1 << 24
    MASK24 = np.uint64(BASE24 - 1)
    N = len(xs_arr)
    X = np.zeros((48, N), dtype=np.uint64)
    X[0] = xs_arr
    X0 = xs_arr.copy()
    steps = np.zeros(N, dtype=np.int32)
    act_L = 1
    py_fb = []
    hits = 0
    while N > 0:
        rem = target_steps - steps
        r = X[0] & np.uint64(BMASK)
        use_m = rem >= 10
        s = np.where(use_m, tab_s[r], t1_s[r])
        bad = s == 0
        if np.any(bad):
            for idx in np.nonzero(bad)[0]:
                val = 0
                for j in range(act_L - 1, -1, -1):
                    val = (val << 24) | int(X[j, idx])
                py_fb.append((int(X0[idx]), val, int(steps[idx])))
            keep = ~bad
            X = X[:, keep].copy()
            X0 = X0[keep]
            steps = steps[keep]
            N = len(X0)
            if N == 0:
                break
            r = X[0] & np.uint64(BMASK)
            rem = target_steps - steps
            use_m = rem >= 10
            s = np.where(use_m, tab_s[r], t1_s[r])

        coef = np.where(use_m, tab_coef[r], t1_coef[r])
        add = np.where(use_m, tab_add[r], t1_add[r])
        carry = add
        for j in range(act_L):
            nxt_bits = (X[j + 1] & np.uint64(BMASK)) << np.uint64(24 - B_MAC) if j + 1 < act_L else np.uint64(0)
            prod = ((X[j] >> np.uint64(B_MAC)) | nxt_bits) * coef + carry
            X[j] = prod & MASK24
            carry = prod >> np.uint64(24)
        while np.any(carry):
            X[act_L] = carry & MASK24
            carry >>= np.uint64(24)
            act_L += 1
        steps += s

        fin = steps == target_steps
        if np.any(fin):
            hits += int(np.sum((X[0, fin] == X0[fin]) & np.all(X[1:act_L, fin] == 0, axis=0)))
            keep = ~fin
            X = X[:, keep].copy()
            X0 = X0[keep]
            steps = steps[keep]
            N = len(X0)

    for x0, cur, st in py_fb:
        while st < target_steps:
            y = 5 * cur + sgn
            cur = y >> ((y & -y).bit_length() - 1)
            st += 1
            if cur < x0:
                break
        else:
            if cur == x0:
                hits += 1
    return hits


M14 = 1 << 14
surv5p, tab5p = build_5x_sieve_and_tables(+1)
surv5m, tab5m = build_5x_sieve_and_tables(-1)
assert run_5x_numpy(np.arange(1, 51, 2, dtype=np.uint64), 1, -1, tab5m) == 1  # x0=1 fixed point!

for grp_lbl, specs in [
    ("5x+-1 (1<=C.K<=800)", [(5, 800)]),
    ("11x+-1 (1<=C.K<=400)", [(11, 400)]),
]:
    mb_pk, hits = (0, ""), []
    for a, kr in specs:
        pa = 1
        rp, rm = [], []
        for k in range(1, kr + 1):
            pa *= a
            k0 = pa.bit_length()
            k1 = k0 - 1
            p2_0, p2_1 = 1 << k0, 1 << k1
            r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
            b0 = max(1, int(Decimal(1) / (r0 - Decimal(a))) - 2)
            while (a * b0 + 1) ** k >= p2_0 * (b0 ** k):
                b0 += 1
            rp.append((k, k0, b0))
            r1 = (Decimal(k1) * ln2 / Decimal(k)).exp()
            b1 = max(1, int(Decimal(1) / (Decimal(a) - r1)) - 2)
            while (a * b1 - 1) ** k <= p2_1 * (b1 ** k):
                b1 += 1
            rm.append((k, k1, b1))
        for sgn, tbl, lbl in [(+1, rp, f"{a}x+1"), (-1, rm, f"{a}x-1")]:
            pk = max(tbl, key=lambda item: item[2])
            bmax = pk[2]
            cycs = []
            if a == 5:
                spike_k = 643 if sgn == +1 else 789
                surv_s, tab_s = (surv5p, tab5p) if sgn == +1 else (surv5m, tab5m)
                tbl_rem = [item for item in tbl if item[0] != spike_k]
                pk_rem = max(tbl_rem, key=lambda item: item[2])
                # Vectorized exact check for the single giant peak k=643 / k=789 on [pk_rem .. bmax)
                xs_sp = np.array(
                    [q * M14 + r for q in range(pk_rem[2] // M14, bmax // M14 + 1) for r in surv_s if pk_rem[2] <= q * M14 + r < bmax],
                    dtype=np.uint64,
                )
                assert run_5x_numpy(xs_sp, spike_k, sgn, tab_s) == 0
                b_loop = pk_rem[2]
            else:
                b_loop = bmax

            stbl = sorted([(b, k) for k, _, b in tbl if b > 1])
            act = {k for _, k in stbl}
            idx = 0
            mk = max(act) if act else 0
            for x0 in range(1, b_loop, 2):
                while idx < len(stbl) and stbl[idx][0] <= x0:
                    act.remove(stbl[idx][1])
                    idx += 1
                    mk = max(act) if act else 0
                cur = x0
                for st in range(1, mk + 1):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur < x0:
                        break
                    if cur == x0:
                        if st in act:
                            c2 = x0
                            seen = []
                            for _ in range(st):
                                seen.append(c2)
                                y2 = a * c2 + sgn
                                c2 = y2 >> ((y2 & -y2).bit_length() - 1)
                            if len(set(seen)) == st and x0 == min(seen):
                                cycs.append((st, tuple(seen)))
                        break
            if pk[2] > mb_pk[0]:
                mb_pk = (pk[2], f"{lbl} (k={pk[0]},K={pk[1]})")
            if cycs:
                hits.append((lbl, cycs))
    if "5x+-1" in grp_lbl:
        assert hits == [("5x+1", [(2, (1, 3)), (3, (13, 33, 83)), (3, (17, 43, 27))]), ("5x-1", [(1, (1,))])]
    print(f"  * DR {grp_lbl}: max_B={mb_pk}, cycs={hits}")


# =============================================================================
# [EZ3] 250,000-SIGN QUARTER-MILLION MILESTONE [225,003..250,001] (m <= 5)
# =============================================================================
print("\n[EZ3] [225,003..250,001] 250,000-SIGN QUARTER-MILLION MILESTONE (12,500 MODULI, 25,000 SIGNS)")
sw_225k, bgt1_225k = [], []
for a in range(225003, 250002, 2):
    for sgn in (+1, -1):
        bmax = 1
        pa = 1
        for k in range(1, 6):
            pa *= a
            k0 = pa.bit_length()
            if sgn > 0:
                if (a + 1) ** k >= (1 << k0):
                    r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
                    b = max(1, int(Decimal(1) / (r0 - Decimal(a))) - 2)
                    while (a * b + 1) ** k >= (1 << k0) * (b ** k):
                        b += 1
                    bmax = max(bmax, b)
            else:
                k1 = k0 - 1
                if (a - 1) ** k <= (1 << k1):
                    r1 = (Decimal(k1) * ln2 / Decimal(k)).exp()
                    b = max(1, int(Decimal(1) / (Decimal(a) - r1)) - 2)
                    while (a * b - 1) ** k <= (1 << k1) * (b ** k):
                        b += 1
                    bmax = max(bmax, b)
        if bmax > 1:
            sc = "+" if sgn > 0 else "-"
            bgt1_225k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_225k.append((a, sgn, x0, st))
                        break

assert sw_225k == [] and bgt1_225k == [("228209x+1", 2)]
print(f"  * [225,003..250,001] (12,500 moduli, 25,000 signs, B_min>1={len(bgt1_225k)}/25,000 {bgt1_225k}):")
print("    0/25,000 cycles (ZERO even {1}), CLOSING 125,000 ODD MODULI = 250,000 QUARTER-MILLION SIGNS [3..250,001]!!")


# =============================================================================
# [EZ4] VECTORIZED 3x+1 mod 2^{25} DROP-SIEVE (33,554,432 STATES) & B = 10^{12}
# =============================================================================
print("\n[EZ4] VECTORIZED 3x+1 mod 2^{25} DROP-SIEVE (33,554,432 STATES -> EXACT rho_{25})")
cur_surv_np = np.array([1], dtype=np.uint64)
surv_by_K = {}
for K in range(1, 26):
    M = np.uint64(1 << K)
    cands = cur_surv_np if K == 1 else np.concatenate([cur_surv_np, cur_surv_np + (M >> np.uint64(1))])
    N = len(cands)
    c = np.full(N, M, dtype=np.uint64)
    d = cands.copy()
    r = cands.copy()
    keep = np.ones(N, dtype=bool)
    idx = np.arange(N)
    while len(idx) > 0:
        yc = 3 * c[idx]
        yd = 3 * d[idx] + 1
        while True:
            both_even = ((yc & np.uint64(1)) == 0) & ((yd & np.uint64(1)) == 0)
            if not np.any(both_even):
                break
            yc[both_even] >>= np.uint64(1)
            yd[both_even] >>= np.uint64(1)
        still = (yc & np.uint64(1)) == 0
        if not np.any(still):
            break
        idx_s = idx[still]
        yc_s = yc[still]
        yd_s = yd[still]
        c[idx_s] = yc_s
        d[idx_s] = yd_s
        dropped = (yc_s < M) & ((yc_s + yd_s) < (M + r[idx_s]))
        keep[idx_s[dropped]] = False
        idx = idx_s[~dropped]
    cur_surv_np = cands[keep]
    surv_by_K[K] = cur_surv_np

assert [len(surv_by_K[K]) for K in range(21, 26)] == [59059, 105670, 198892, 367699, 654280]
rho25 = len(surv_by_K[25]) / (1 << 25) * (2.0 / 3.0)
ks_fit = np.arange(10, 26, dtype=float)
rhos = np.array([len(surv_by_K[K]) / (1 << K) * (2.0 / 3.0) for K in range(10, 26)])
sl, ic = np.polyfit(ks_fit, np.log(rhos), 1)

# Exact K=24 vs K=25 work at B = 10^{12}
B12 = 10 ** 12
w_vals = {}
for K in (24, 25):
    M = 1 << K
    invM = M % 3
    arr = surv_by_K[K]
    arr_le = arr[arr <= B12].astype(np.int64)
    mj = (B12 - arr_le) // M
    bj = (-arr_le * invM) % 3
    cb = np.where(bj == 0, mj // 3, np.where(mj >= bj, (mj - bj) // 3 + 1, 0))
    eq1 = int(np.sum(mj - cb))
    sm = 340
    for kk in range(10, K):
        off = 1 << kk
        v = surv_by_K[kk].astype(np.int64) + off
        sm += int(np.sum((v >= off + 1) & (v <= min(B12, off * 2)) & (v % 3 != 0)))
    leaves = eq1 + sm
    w_vals[K] = ((M // 2) + leaves, leaves)

print(
    f"  * K=21..25 Survivors: {[(K, len(surv_by_K[K])) for K in range(21, 26)]} | "
    f"exact rho_25 = {rho25:.6f} (1.300% of [1..B]; -11.03% vs K=24's 0.014611)"
)
print(
    f"  * K=10..25 Exponential Fit: rho_K ~ {math.exp(ic):.4f} * {math.exp(sl):.5f}^K | "
    f"B=10^12: K=24 W={w_vals[24][0]:,d} -> K=25 W={w_vals[25][0]:,d} (-{w_vals[24][0]-w_vals[25][0]:,d} work!)"
)

elapsed = time.time() - t0
print(f"\nALL REPORT EZ ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
