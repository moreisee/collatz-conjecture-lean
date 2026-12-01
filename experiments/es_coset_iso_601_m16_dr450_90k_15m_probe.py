#!/usr/bin/env python3
"""
Report ES:
  [ES1] Coset-Isometry Theorem Verification ||(P_p - J/p)u - u o tau||_2 = 0 (< 1e-14)
        for all u in V_{coset} cap 1^perp (p in {31, 73, 127, 257}) + |lambda_2(P_p)|
        & sigma_2(C_p^2), sigma_2(C_p^4) across p in {199, 223, 233, 257, 313, 331, 337, 433, 601}.
  [ES2] Unbounded Elementary m = 15 [27..41] (closes [5..41]), m = 16 [5..19] (8 moduli, 16 signs),
        & Direct-Return 5x+-1 (k <= 450), 9x+-1 (k <= 150), 11x+-1 (k <= 220).
  [ES3] [80,003..90,001] Census (5,000 moduli, 10,000 signs, m <= 5, x_0 <= 2,000),
        closing 45,000 odd moduli = 90,000 signs [3..90,001].
  [ES4] Exact Semiconvergent 3x+1 B_min(k) Ladder from 190,537 through 15,000,000
        (q_15 = 10,781,274) & OPT K = 21..24 Leaf Scaling at 190,537 vs 10,781,274.
"""

import math
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 140
ln2 = Decimal(2).ln()
log2_3 = Decimal(3).ln() / ln2

print("=" * 100)
print("REPORT ES: COSET ISOMETRY & p<=601 SPECTRA, m=15/16 & DR450, 90K CENSUS, & 15M q_15 LADDER")
print("=" * 100)


def syracuse_markov(p):
    L = 1
    c = 2 % p
    while c != 1:
        c = (c * 2) % p
        L += 1
    inv2 = pow(2, -1, p)
    denom = (1 << L) - 1
    P = np.zeros((p, p), dtype=float)
    for x in range(p):
        y = (3 * x + 1) % p
        for v in range(1, L + 1):
            P[x, (y * pow(inv2, v, p)) % p] += (1 << (L - v)) / denom
    return P, L


def cosets_mod_p(p):
    visited = [False] * p
    visited[0] = True
    orbits = []
    for x in range(1, p):
        if not visited[x]:
            orb = []
            cur = x
            while not visited[cur]:
                visited[cur] = True
                orb.append(cur)
                cur = (2 * cur) % p
            orbits.append(orb)
    return orbits


# =============================================================================
# [ES1] COSET-ISOMETRY PROOF VERIFICATION & HIGH-PRIME SPECTRA (UP TO p = 601)
# =============================================================================
print("\n[ES1] COSET-ISOMETRY PROOF VERIFICATION & |lambda_2(P_p)|, sigma_2(C_p^2, C_p^4) TO p = 601")
for p in (31, 73, 127, 257):
    P, L = syracuse_markov(p)
    C = P - np.ones((p, p)) / p
    tau = np.array([(3 * x + 1) % p for x in range(p)], dtype=int)
    orbits = cosets_mod_p(p)
    d = len(orbits)
    assert d == (p - 1) // L

    basis = []
    u0 = np.full(p, -1.0 / p)
    u0[0] += 1.0
    basis.append(u0)
    for orb in orbits[1:]:
        u = np.zeros(p)
        u[orbits[0]] = 1.0
        u[orb] = -1.0
        basis.append(u)
    assert len(basis) == d

    max_iso_err = 0.0
    max_mean_err = 0.0
    for u in basis:
        max_mean_err = max(max_mean_err, abs(float(np.sum(u))))
        cu = C @ u
        utau = u[tau]
        err = float(np.linalg.norm(cu - utau))
        max_iso_err = max(max_iso_err, err)
        assert abs(float(np.linalg.norm(cu)) - float(np.linalg.norm(u))) < 1e-13

    sv1 = np.linalg.svd(C, compute_uv=False)
    cnt1 = int(np.sum(sv1 > 1.0 - 1e-12))
    assert cnt1 == d and max_iso_err < 1e-14 and max_mean_err < 1e-13
    print(
        f"  * p={p:3d} (ord={L:2d}, d=(p-1)/ord={d:2d}): dim(V_coset cap 1^perp)={len(basis):2d}, "
        f"max||(P_p - J/p)u - u o tau||_2 = {max_iso_err:.3e}, mult(sigma_2=1) = {cnt1}"
    )

primes_es = [199, 223, 233, 257, 313, 331, 337, 433, 601]
spec_rows = []
for p in primes_es:
    P, L = syracuse_markov(p)
    J = np.ones((p, p)) / p
    eigs = np.sort(np.abs(np.linalg.eigvals(P)))[::-1]
    assert abs(eigs[0] - 1.0) < 1e-11
    lam2 = float(eigs[1])
    P2 = P @ P
    s2_c2 = float(np.linalg.svd(P2 - J, compute_uv=False)[0])
    P4 = P2 @ P2
    s2_c4 = float(np.linalg.svd(P4 - J, compute_uv=False)[0])
    spec_rows.append((p, L, (p - 1) // L, lam2, s2_c2, s2_c4))

assert abs(spec_rows[-1][3] - 0.618429) < 1e-5
assert abs(spec_rows[-1][4] - 0.839116) < 1e-5
assert abs(spec_rows[-1][5] - 0.438264) < 1e-5
assert max(r[3] for r in spec_rows) < 0.62
assert max(r[4] for r in spec_rows) < 0.84
assert max(r[5] for r in spec_rows) < 0.44
for p, L, d, lam2, s2, s4 in spec_rows:
    print(f"  * p={p:3d} (ord={L:3d}, d={d:2d}): |lambda_2|={lam2:.6f}, sigma_2(C^2)={s2:.6f}, sigma_2(C^4)={s4:.6f}")


# =============================================================================
# [ES2] UNBOUNDED m = 15 [27..41], m = 16 [5..19], & DR 5<=450, 9<=150, 11<=220
# =============================================================================
print("\n[ES2] UNBOUNDED m = 15 [27..41], m = 16 [5..19], & DIRECT-RETURN 5<=450, 9<=150, 11<=220")
for mv, rng_a, lbl_r, exp_mb, exp_sub in [
    (15, range(27, 42, 2), "m=15 [27..41] (8 moduli, 16 signs; closes [5..41])", (11, "35x+1 (K=77)"), []),
    (16, range(5, 20, 2), "m=16 [5..19] (8 moduli, 16 signs)", (40, "7x+1 (K=45)"), [(5, "+", 2, (1, 3))]),
]:
    prim = []
    sub = []
    f1 = 0
    bgt1 = 0
    mb = (0, "")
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
                if sf:
                    assert (a * b + 1) ** mv < p2 * (b ** mv) and (b == 1 or (a * (b - 1) + 1) ** mv >= p2 * ((b - 1) ** mv))
                else:
                    assert (a * b - 1) ** mv > p2 * (b ** mv) and (b == 1 or (a * (b - 1) - 1) ** mv <= p2 * ((b - 1) ** mv))
                if b > 1:
                    sb = True
                    sc = "+" if sgn > 0 else "-"
                    if b > mb[0]:
                        mb = (b, f"{a}x{sc}1 (K={K})")
                    for x0 in range(1, b, 2):
                        x = x0
                        seen = []
                        tv = 0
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
    assert prim == [] and mb == exp_mb and sub == exp_sub
    print(f"  * {lbl_r}: max_B_min={mb}, B>1={bgt1}, 0 primitive {mv}-cycles! (sub={sub}, {f1} {{1}})")

for grp_lbl, specs in [
    ("5x+-1 (1<=C.K<=450)", [(5, 450)]),
    ("9x+-1 (1<=C.K<=150)", [(9, 150)]),
    ("11x+-1 (1<=C.K<=220)", [(11, 220)]),
]:
    mb_all = 0
    mb_pk = (0, "")
    hits = []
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
            assert (a * b0 + 1) ** k < p2_0 * (b0 ** k) and (b0 == 1 or (a * (b0 - 1) + 1) ** k >= p2_0 * ((b0 - 1) ** k))
            rp.append((k, k0, b0))
            r1 = (Decimal(k1) * ln2 / Decimal(k)).exp()
            b1 = max(1, int(Decimal(1) / (Decimal(a) - r1)) - 2)
            while (a * b1 - 1) ** k <= p2_1 * (b1 ** k):
                b1 += 1
            assert (a * b1 - 1) ** k > p2_1 * (b1 ** k) and (b1 == 1 or (a * (b1 - 1) - 1) ** k <= p2_1 * ((b1 - 1) ** k))
            rm.append((k, k1, b1))
        for sgn, tbl, lbl in [(+1, rp, f"{a}x+1"), (-1, rm, f"{a}x-1")]:
            pk = max(tbl, key=lambda item: item[2])
            bmax = pk[2]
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
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur > mv:
                        mv = cur
                    if cur == x0 and st in need_ks and len(set(seen)) == st and x0 == min(seen):
                        cycs.append((st, tuple(seen)))
                mb = max(mb, mv.bit_length())
            mb_all = max(mb_all, mb)
            if pk[2] > mb_pk[0]:
                mb_pk = (pk[2], f"{lbl} (k={pk[0]},K={pk[1]})")
            if cycs:
                hits.append((lbl, cycs))
    print(f"  * DR {grp_lbl}: max_B={mb_pk}, max_bits={mb_all}, cycs={hits}")


# =============================================================================
# [ES3] [80,003..90,001] CENSUS (5,000 MODULI, 10,000 SIGNS, m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[ES3] [80,003..90,001] CENSUS (5,000 MODULI, 10,000 SIGNS, m <= 5, x_0 <= 2,000)")
sw_80k = []
bgt1_80k = []
for a in range(80003, 90002, 2):
    for sgn in (+1, -1):
        bmax = 1
        pa = 1
        for k in range(1, 6):
            pa *= a
            k0 = pa.bit_length()
            if sgn > 0:
                assert (a + 1) ** k < (1 << (k0 + 1))
                if (a + 1) ** k >= (1 << k0):
                    r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
                    b = max(1, int(Decimal(1) / (r0 - Decimal(a))) - 2)
                    while (a * b + 1) ** k >= (1 << k0) * (b ** k):
                        b += 1
                    assert (a * b + 1) ** k < (1 << k0) * (b ** k)
                    bmax = max(bmax, b)
            else:
                k1 = k0 - 1
                assert (a - 1) ** k > (1 << (k1 - 1))
                if (a - 1) ** k <= (1 << k1):
                    r1 = (Decimal(k1) * ln2 / Decimal(k)).exp()
                    b = max(1, int(Decimal(1) / (Decimal(a) - r1)) - 2)
                    while (a * b - 1) ** k <= (1 << k1) * (b ** k):
                        b += 1
                    assert (a * b - 1) ** k > (1 << k1) * (b ** k)
                    bmax = max(bmax, b)
        if bmax > 1:
            sc = "+" if sgn > 0 else "-"
            bgt1_80k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_80k.append((a, sgn, x0, st))
                        break

assert sw_80k == [] and bgt1_80k == [("82571x-1", 2), ("86475x+1", 4)]
print(f"  * [80,003..90,001] (5,000 moduli, 10,000 signs, B_min>1={len(bgt1_80k)}/10,000 {bgt1_80k}):")
print("    0/10,000 cycles (ZERO even {1}), closing 45,000 odd moduli = 90,000 signs [3..90,001]!")


# =============================================================================
# [ES4] EXACT SEMICONVERGENT 3x+1 LADDER THROUGH 15,000,000 & OPT K=21..24 SCALING
# =============================================================================
print("\n[ES4] EXACT SEMICONVERGENT 3x+1 B_min(k) LADDER THROUGH 15,000,000 (q_15 = 10,781,274)")
LIMIT_M = 15000000
a_cf = []
x = log2_3
for _ in range(18):
    ai = int(x)
    a_cf.append(ai)
    frac = x - Decimal(ai)
    if frac <= Decimal("1e-120"):
        break
    x = Decimal(1) / frac

convs = []
p_prev, p_cur = 1, a_cf[0]
q_prev, q_cur = 0, 1
convs.append((0, q_cur, p_cur))
semi_cands = {q_cur}
for idx, ai in enumerate(a_cf[1:], start=1):
    for j in range(1, ai + 1):
        qj = j * q_cur + q_prev
        if qj <= LIMIT_M:
            semi_cands.add(qj)
    p_nxt = ai * p_cur + p_prev
    q_nxt = ai * q_cur + q_prev
    p_prev, p_cur = p_cur, p_nxt
    q_prev, q_cur = q_cur, q_nxt
    convs.append((idx, q_cur, p_cur))
    if q_cur > LIMIT_M:
        break

assert convs[14] == (14, 10590737, 16785921)
assert convs[15] == (15, 10781274, 17087915)


def exact_bmin_3x1(m):
    k0 = int(Decimal(m) * log2_3) + 1
    r0 = (Decimal(k0) * ln2 / Decimal(m)).exp()
    b0 = max(1, int(Decimal(1) / (r0 - Decimal(3))) - 1)
    tgt = Decimal(k0) * ln2
    dm = Decimal(m)
    while dm * ((Decimal(3 * b0 + 1) / Decimal(b0)).ln()) >= tgt:
        b0 += 1
    while b0 > 1 and dm * ((Decimal(3 * (b0 - 1) + 1) / Decimal(b0 - 1)).ln()) < tgt:
        b0 -= 1
    gap_hi = tgt - dm * ((Decimal(3 * b0 + 1) / Decimal(b0)).ln())
    gap_lo = dm * ((Decimal(3 * (b0 - 1) + 1) / Decimal(b0 - 1)).ln()) - tgt if b0 > 1 else Decimal(1)
    assert gap_hi > Decimal("1e-80") and gap_lo >= Decimal(0)
    return k0, b0


bmax_15m = 0
peaks_15m = []
for m in sorted(semi_cands):
    k0, b0 = exact_bmin_3x1(m)
    if b0 > bmax_15m:
        bmax_15m = b0
        peaks_15m.append((m, k0, b0))

post_peaks_15m = [pk for pk in peaks_15m if pk[0] >= 15601]
assert post_peaks_15m == [
    (15601, 24727, 285817587),
    (47468, 75235, 1447682233),
    (79335, 125743, 7216102493),
    (190537, 301994, 984572810981),
    (10781274, 17087915, 294401824310230),
]
k_15m, b_15m = exact_bmin_3x1(LIMIT_M)
print(f"  * log2(3) CF prefixes={a_cf[:17]} | q_14={convs[14][1]:,d}, q_15={convs[15][1]:,d}")
print(f"  * 1..15,000,000 Semiconvergent Peaks (>= 15,601): {post_peaks_15m}")
print(f"    (jump at q_15 = 10,781,274: 294,401,824,310,230 = 299.01x over 190,537; m=15,000,000: B_min={b_15m:,d})")

cur_surv = [1]
surv_by_K = {}
for K in range(1, 25):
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
    surv_by_K[K] = nxt

print(f"  * Exact Drop-Sieve Counts K=21..24: {[(K, len(surv_by_K[K])) for K in (21, 22, 23, 24)]}")
for label, B in [("m=190,537 (C.K<=301,993)", 984572810981), ("q_15=10,781,274 (C.K<=17,087,914)", 294401824310230)]:
    curve = []
    for K in (21, 22, 23, 24):
        M = 1 << K
        mask_work = M // 2
        invM = M % 3
        exact_q1 = 0
        for r in surv_by_K[K]:
            if r > B:
                continue
            max_j = (B - r) // M
            if max_j >= 1:
                bad_j = (-r * invM) % 3
                cnt_bad = (max_j // 3) if bad_j == 0 else ((max_j - bad_j) // 3 + 1 if max_j >= bad_j else 0)
                exact_q1 += max_j - cnt_bad
        sm = 340
        for kk in range(10, K):
            lo_s, hi_s = (1 << kk) + 1, min(B, 1 << (kk + 1))
            if hi_s >= lo_s:
                off = 1 << kk
                for rr in surv_by_K[kk]:
                    v = rr + off
                    if lo_s <= v <= hi_s and (v % 3 != 0):
                        sm += 1
        leaves = exact_q1 + sm
        curve.append((K, mask_work + leaves, leaves))
    best = min(curve, key=lambda item: item[1])
    print(f"  * {label} (B={B:,d}): OPT K={best[0]} (W={best[1]:,d}, leaves={best[2]:,d}) | K21..24={curve}")

elapsed = time.time() - t0
print(f"\nALL REPORT ES ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
