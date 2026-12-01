#!/usr/bin/env python3
"""
Report EQ:
  [EQ1] Uniform Expander Gap |lambda_2(P_p)| & Singular Norm sigma_2 = ||P_p - J/p||_2 = 1.0
        Across 37 Primes ([5..151] = 34 primes + {193, 251, 257}), Distinguishing Sparse-<2>
        Primes (31, 43, 73, 89, 127, 151, 257) from Primitive-Root Primes.
  [EQ2] Unbounded m = 14 [23..41] (closes [5..41]) & Direct-Return 9x+-1 (k <= 120), 11x+-1 (k <= 180).
  [EQ3] [60,003..70,001] Odd-Moduli Census (5,000 moduli, 10,000 signs, m <= 5, x_0 <= 2,000),
        closing 35,000 odd moduli = 70,000 signs [3..70,001] (catches 2^16 +- 1 = 65535+, 65537-).
  [EQ4] 3x+1 Exact B_min(k) Record Curve Through C.K <= 200,000 (15,601 -> 47,468 -> 79,335 -> 190,537!)
        & K = 20..22 Leaf Scaling on the Post-15,601 Peaks.
"""

import math
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 100
ln2 = Decimal(2).ln()
log2_3 = Decimal(3).ln() / ln2

print("=" * 98)
print("REPORT EQ: 37-PRIME EXPANDER GAP, m=14<=41 & DR, 70K CENSUS, & 200K CF PEAKS TO 984.6B")
print("=" * 98)


# =============================================================================
# [EQ1] EXPANDER GAP |lambda_2(P_p)| & sigma_2(P_p) = 1.0 ACROSS 37 PRIMES
# =============================================================================
print("\n[EQ1] UNIFORM EXPANDER GAP |lambda_2(P_p)| & sigma_2 = ||P_p - J/p||_2 ACROSS 37 PRIMES")


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


primes_eq = [p for p in range(5, 152) if is_prime(p)] + [193, 251, 257]
assert len(primes_eq) == 37
eq1_rows = []
for p in primes_eq:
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
    C = P - np.ones((p, p)) / p
    lam2 = float(sorted((abs(z) for z in np.linalg.eigvals(C)), reverse=True)[0])
    sig2 = float(np.linalg.svd(C, compute_uv=False)[0])
    assert abs(sig2 - 1.0) < 1e-12
    eq1_rows.append((lam2, sig2, p, L, (p - 1) // L))

eq1_by_lam = sorted(eq1_rows, reverse=True)
med_lam2 = sorted(r[0] for r in eq1_rows)[len(eq1_rows) // 2]
sparse_set = {31, 43, 73, 89, 127, 151, 193, 251, 257}
sparse_rows = [r for r in eq1_by_lam if r[2] in sparse_set]
assert eq1_by_lam[0][2] == 5 and eq1_by_lam[0][0] < 0.701 and max(r[0] for r in sparse_rows) < 0.62

print(f"  * 37 primes ([5..151]=34 + {{193,251,257}}): ALL sigma_2 = 1.000000 exact (rank-1 spike (-3^-1)->0),")
print(f"    while EVERY |lambda_2| <= {eq1_by_lam[0][0]:.6f} < sqrt(3/4)=0.866025 (median |lam2| = {med_lam2:.6f}, spectral gap >= {1 - eq1_by_lam[0][0]:.6f})!")
print(f"  * Top-5 slowest-mixing (|lam2|, p, ord_p(2), index): {[(round(l, 6), p, L, idx) for l, _, p, L, idx in eq1_by_lam[:5]]}")
print(f"  * Bottom-3 fastest-mixing: {[(round(l, 6), p, L, idx) for l, _, p, L, idx in eq1_by_lam[-3:]]}")
print(f"  * Sparse-<2> primes {sorted(sparse_set)}: {[(p, round(l, 6), f'ord={L}', f'idx={idx}') for l, _, p, L, idx in sparse_rows]}")


# =============================================================================
# [EQ2] UNBOUNDED m = 14 [23..41] & DIRECT-RETURN 9x+-1 (<=120), 11x+-1 (<=180)
# =============================================================================
print("\n[EQ2] UNBOUNDED m = 14 [23..41] & DIRECT-RETURN 9x+-1 (k <= 120), 11x+-1 (k <= 180)")
prim14 = []
sub14 = []
f1_14 = 0
mb14 = (0, "")
bgt1_14 = 0
for a in range(23, 42, 2):
    am, apm, amm = a ** 14, (a + 1) ** 14, (a - 1) ** 14
    for sgn, lo, hi, k0, sf in [
        (+1, am, apm, am.bit_length(), True),
        (-1, amm, am, max(1, amm.bit_length() - 1), False),
    ]:
        K = k0 + (1 if (sf and (1 << k0) <= lo) or (not sf and (1 << k0) < lo) else 0)
        sb = False
        while ((1 << K) <= hi) if sf else ((1 << K) < hi):
            p2 = 1 << K
            r = (Decimal(K) * ln2 / Decimal(14)).exp()
            b = max(1, int(Decimal(1) / (r - Decimal(a) if sf else Decimal(a) - r)) - 2)
            while ((a * b + sgn) ** 14 >= p2 * (b ** 14)) if sf else ((a * b + sgn) ** 14 <= p2 * (b ** 14)):
                b += 1
            if sf:
                assert (a * b + 1) ** 14 < p2 * (b ** 14) and (b == 1 or (a * (b - 1) + 1) ** 14 >= p2 * ((b - 1) ** 14))
            else:
                assert (a * b - 1) ** 14 > p2 * (b ** 14) and (b == 1 or (a * (b - 1) - 1) ** 14 <= p2 * ((b - 1) ** 14))
            if b > 1:
                sb = True
                sc = "+" if sgn > 0 else "-"
                if b > mb14[0]:
                    mb14 = (b, f"{a}x{sc}1 (K={K})")
                for x0 in range(1, b, 2):
                    x = x0
                    seen = []
                    tv = 0
                    for _ in range(14):
                        seen.append(x)
                        y = a * x + sgn
                        v = (y & -y).bit_length() - 1
                        tv += v
                        x = y >> v
                    if x == x0 and tv == K:
                        us = len(set(seen))
                        if us == 1:
                            f1_14 += 1
                        elif x0 == min(seen):
                            (prim14 if us == 14 else sub14).append((a, sc, us, tuple(seen[:us])))
            K += 1
        if sb:
            bgt1_14 += 1

assert prim14 == [] and sub14 == [] and mb14 == (119, "39x+1 (K=74)") and f1_14 == 2
print(f"  * Unbounded m=14 [23..41] (10 moduli, 20 signs; closes [5..41] = 19 moduli / 38 signs): max_B_min={mb14}, B>1={bgt1_14}, 0 non-{{1}} cycles! ({f1_14} {{1}})")

dr_eq = {}
for a, kr in [(9, 120), (11, 180)]:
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
        dr_eq[lbl] = (pk, mb, cycs)
        print(f"  * DR {lbl:5s} (1 <= C.K <= {kr:3d}): peak (k,K,B_max)={pk}, max_bits={mb:3d}, cycs={cycs}")

assert dr_eq["9x-1"][2] == [(1, (1,))] and all(dr_eq[k][2] == [] for k in ("9x+1", "11x+1", "11x-1"))


# =============================================================================
# [EQ3] [60,003..70,001] CENSUS (5,000 MODULI, 10,000 SIGNS, m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[EQ3] [60,003..70,001] CENSUS (5,000 MODULI, 10,000 SIGNS, m <= 5, x_0 <= 2,000)")
sw_60k = []
bgt1_60k = []
for a in range(60003, 70002, 2):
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
            bgt1_60k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_60k.append((a, sgn, x0, st))
                        break

assert sw_60k == [(65535, 1, 1, 1), (65537, -1, 1, 1)]
print(f"  * [60,003..70,001] (5,000 moduli, 10,000 signs, B_min>1={len(bgt1_60k)}/10,000 {bgt1_60k}):")
print("    0 non-{1} cycles! ONLY {1} at 2^{16} +- 1 (65535x+1, 65537x-1), closing 35,000 odd moduli = 70,000 signs [3..70,001]!")


# =============================================================================
# [EQ4] 3x+1 EXACT B_min RECORD CURVE THROUGH 200,000 & K=20..22 LEAF SCALING
# =============================================================================
print("\n[EQ4] 3x+1 B_min RECORD CURVE THROUGH C.K <= 200,000 & K=20..22 SCALING ON POST-15,601 PEAKS")
SH = 140
SCALE = 1 << SH
LOG2_3_FP = int(log2_3 * Decimal(SCALE))
approx_coeff = 1.0 / (3.0 * math.log(2.0))
bmax_s = 0
peaks_eq4 = []
for m in range(1, 200001):
    prod = m * LOG2_3_FP
    rem = prod & (SCALE - 1)
    delta_fp = SCALE - rem
    b_est = (m * approx_coeff) * (SCALE / delta_fp)
    if b_est >= bmax_s - 500 or m == 200000:
        k0 = (prod >> SH) + 1
        r0 = (Decimal(k0) * ln2 / Decimal(m)).exp()
        b0 = max(1, int(Decimal(1) / (r0 - Decimal(3))) - 1)
        while Decimal(m) * ((Decimal(3 * b0 + 1) / Decimal(b0)).ln()) >= Decimal(k0) * ln2:
            b0 += 1
        while b0 > 1 and Decimal(m) * ((Decimal(3 * (b0 - 1) + 1) / Decimal(b0 - 1)).ln()) < Decimal(k0) * ln2:
            b0 -= 1
        if b0 > bmax_s:
            bmax_s = b0
            peaks_eq4.append((m, k0, b0))

post_peaks = [pk for pk in peaks_eq4 if pk[0] >= 15601]
assert post_peaks == [
    (15601, 24727, 285817587),
    (47468, 75235, 1447682233),
    (79335, 125743, 7216102493),
    (190537, 301994, 984572810981),
]
for m, k0, b0 in post_peaks:
    p2 = 1 << k0
    assert (3 * b0 + 1) ** m < p2 * (b0 ** m) and (3 * (b0 - 1) + 1) ** m >= p2 * ((b0 - 1) ** m)
    print(f"  * Record Peak k_crit = {m:6d} (K={k0:6d}): exact integer-verified B_min = {b0:15,d}")

cur_surv = [1]
surv_by_K = {}
for K in range(1, 23):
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

assert [len(surv_by_K[K]) for K in (20, 21, 22)] == [31731, 59059, 105670]
for m, _, B in post_peaks[1:]:
    curve = []
    for K in (20, 21, 22):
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
    best = min(curve, key=lambda x: x[1])
    assert best[0] == 22
    print(f"  * Post-15,601 C.K<={m:6d} (B={B:15,d}): K20..22 = {curve} (OPT={best[0]}: W={best[1]:,d})")

elapsed = time.time() - t0
print(f"\nALL REPORT EQ ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
