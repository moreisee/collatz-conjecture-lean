#!/usr/bin/env python3
"""
Report ET (100,000-Sign Milestone!!):
  [ET1] Why sigma_2(C_p^2) Exceeds 0.839 at Sparse/Large-ord Primes + Exact a-Invariance
        Theorem sigma_i(C_p(ax+b)^2) = sigma_i(C_p(x+1)^2) for ALL a, b != 0 mod p:
        V_{coset}^2 overlap kernel on p in {31, 127, 257, 601}, extended spectra across
        p in {631, 683, 751, 881, 1093}, & 5x+1 vs 3x+1 across {7, 31, 127, 257, 601}.
  [ET2] Unbounded Elementary m = 16 [21..41] (closes [5..41]), m = 17 [5..19] (8 moduli,
        16 signs), & Direct-Return 5x+-1 (1 <= C.K <= 500), 7x+-1 (1 <= C.K <= 350).
  [ET3] [90,003..100,001] 100,000-Sign Milestone Census (5,000 moduli, 10,000 signs,
        m <= 5, x_0 <= 2,000), closing 50,000 odd moduli = 100,000 signs [3..100,001].
  [ET4] Symmetric 5x+1 & 5x-1 B_min(k) Record Ladders Through C.K <= 200,000 via
        Exact log_2(5) Upper/Lower CF Semiconvergents vs Direct-Return Threshold.
"""

import math
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 140
ln2 = Decimal(2).ln()
log2_5 = Decimal(5).ln() / ln2

print("=" * 102)
print("REPORT ET: C_p^2 a-INVARIANCE & p<=1093 SPECTRA, m=16/17 & DR500, 100K-SIGN CENSUS, & 5x+-1 200K LADDER")
print("=" * 102)


def syracuse_markov(p, a=3, b=1):
    L = 1
    c = 2 % p
    while c != 1:
        c = (c * 2) % p
        L += 1
    inv2 = pow(2, -1, p)
    denom = (1 << L) - 1
    P = np.zeros((p, p), dtype=float)
    for x in range(p):
        y = (a * x + b) % p
        for v in range(1, L + 1):
            P[x, (y * pow(inv2, v, p)) % p] += (1 << (L - v)) / denom
    return P, L


def coset_orthonormal_basis(p):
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
    vecs = []
    u0 = np.full(p, -1.0 / p)
    u0[0] += 1.0
    vecs.append(u0)
    for orb in orbits[1:]:
        u = np.zeros(p)
        u[orbits[0]] = 1.0
        u[orb] = -1.0
        vecs.append(u)
    Q, _ = np.linalg.qr(np.column_stack(vecs))
    return Q, len(orbits)


# =============================================================================
# [ET1] V_coset^2 OVERLAP KERNEL, p<=1093 SPECTRA, & C_p(ax+b)^2 a-INVARIANCE
# =============================================================================
print("\n[ET1] V_coset^2 OVERLAP KERNEL, p<=1093 SPECTRA, & EXACT a-INVARIANCE OF sigma_i(C_p(ax+1)^2)")
for p in (31, 127, 257, 601):
    P, L = syracuse_markov(p, 3, 1)
    J = np.ones((p, p)) / p
    C = P - J
    C2 = C @ C
    U, S, Vt = np.linalg.svd(C2, full_matrices=False)
    v1, u1 = Vt[0], U[:, 0]
    Cv1 = C @ v1
    Cv1_u = Cv1 / float(np.linalg.norm(Cv1))
    Q, d = coset_orthonormal_basis(p)
    tau = np.array([(3 * x + 1) % p for x in range(p)], dtype=int)
    Q_tau = Q[tau, :]
    ov_v1 = float(np.linalg.norm(Q.T @ v1))
    ov_u1 = float(np.linalg.norm(Q.T @ u1))
    ov_cv1 = float(np.linalg.norm(Q.T @ Cv1_u))
    ov_tau_u1 = float(np.linalg.norm(Q_tau.T @ u1))
    lam_coset_slow = 1.0 / math.sqrt(5.0 - 4.0 * math.cos(2.0 * math.pi / L))
    assert abs(ov_v1 - ov_tau_u1) < 1e-12
    print(
        f"  * p={p:3d} (ord={L:2d}, d={d:2d}, |lam1(P0_perp)|={lam_coset_slow:.6f}): "
        f"sigma_2(C^2)={S[0]:.6f}, ||Pi_V v1||={ov_v1:.6f}=||Pi_tau(V) u1||, "
        f"||Pi_V (Cv1/||Cv1||)||={ov_cv1:.6f}, ||Pi_V u1||={ov_u1:.6f}"
    )

for p in (631, 683, 751, 881, 1093):
    P, L = syracuse_markov(p, 3, 1)
    J = np.ones((p, p)) / p
    C2 = P @ P - J
    C4 = C2 @ C2
    s2 = float(np.linalg.svd(C2, compute_uv=False)[0])
    s4 = float(np.linalg.svd(C4, compute_uv=False)[0])
    lam2 = float(np.sort(np.abs(np.linalg.eigvals(P)))[-2])
    lam_slow = 1.0 / math.sqrt(5.0 - 4.0 * math.cos(2.0 * math.pi / L))
    d = (p - 1) // L
    print(
        f"  * p={p:4d} (ord={L:3d}, d={d:2d}, |lam1(P0_perp)|={lam_slow:.6f}): "
        f"|lambda_2|={lam2:.6f}, sigma_2(C^2)={s2:.6f}, sigma_2(C^4)={s4:.6f}"
    )

print("  * Exact C_p(ax+1)^2 a-Invariance Theorem (C(a,b)=D_a S_b (P_0-J), D_a P_0=P_0 D_a):")
max_spec_diff = 0.0
for p in (7, 31, 127, 257, 601):
    J = np.ones((p, p)) / p
    P1, L = syracuse_markov(p, 1, 1)
    P3, _ = syracuse_markov(p, 3, 1)
    P5, _ = syracuse_markov(p, 5, 1)
    sv1_2 = np.linalg.svd(P1 @ P1 - J, compute_uv=False)
    sv3_2 = np.linalg.svd(P3 @ P3 - J, compute_uv=False)
    sv5_2 = np.linalg.svd(P5 @ P5 - J, compute_uv=False)
    diff = float(max(np.max(np.abs(sv3_2 - sv1_2)), np.max(np.abs(sv5_2 - sv1_2))))
    max_spec_diff = max(max_spec_diff, diff)
    s4_3 = float(np.linalg.svd((P3 @ P3 - J) @ (P3 @ P3 - J), compute_uv=False)[0])
    s4_5 = float(np.linalg.svd((P5 @ P5 - J) @ (P5 @ P5 - J), compute_uv=False)[0])
    lam2_5 = float(np.sort(np.abs(np.linalg.eigvals(P5)))[-2])
    assert diff < 1e-13
    print(
        f"    p={p:3d}: 5x+1 |lambda_2|={lam2_5:.6f}, sigma_2(C^2)={sv5_2[0]:.6f} (==3x+1==1x+1, "
        f"max|sv_diff|={diff:.2e}), sigma_2(C^4): 5x+1={s4_5:.6f} vs 3x+1={s4_3:.6f}"
    )
assert max_spec_diff < 1e-13


# =============================================================================
# [ET2] UNBOUNDED m = 16 [21..41], m = 17 [5..19], & DR 5<=500, 7<=350
# =============================================================================
print("\n[ET2] UNBOUNDED m = 16 [21..41], m = 17 [5..19], & DIRECT-RETURN 5x+-1 (<=500), 7x+-1 (<=350)")
for mv, rng_a, lbl_r, exp_mb in [
    (16, range(21, 42, 2), "m=16 [21..41] (11 moduli, 22 signs; closes [5..41])", (11, "27x-1 (K=76)")),
    (17, range(5, 20, 2), "m=17 [5..19] (8 moduli, 16 signs)", (25, "9x+1 (K=54)")),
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

for grp_lbl, specs in [
    ("5x+-1 (1<=C.K<=500)", [(5, 500)]),
    ("7x+-1 (1<=C.K<=350)", [(7, 350)]),
]:
    mb_all, mb_pk, hits = 0, (0, ""), []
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
            sorted_tbl = sorted([(b, k) for k, _, b in tbl if b > 1])
            active = {k for _, k in sorted_tbl}
            idx = 0
            mk = max(active) if active else 0
            cycs = []
            mb = 0
            for x0 in range(1, bmax, 2):
                while idx < len(sorted_tbl) and sorted_tbl[idx][0] <= x0:
                    active.remove(sorted_tbl[idx][1])
                    idx += 1
                    mk = max(active) if active else 0
                cur = x0
                seen = []
                mv = x0
                for st in range(1, mk + 1):
                    seen.append(cur)
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur > mv:
                        mv = cur
                    if cur == x0 and st in active and len(set(seen)) == st and x0 == min(seen):
                        cycs.append((st, tuple(seen)))
                mb = max(mb, mv.bit_length())
            mb_all = max(mb_all, mb)
            if pk[2] > mb_pk[0]:
                mb_pk = (pk[2], f"{lbl} (k={pk[0]},K={pk[1]})")
            if cycs:
                hits.append((lbl, cycs))
    print(f"  * DR {grp_lbl}: max_B={mb_pk}, max_bits={mb_all}, cycs={hits}")


# =============================================================================
# [ET3] 100,000-SIGN MILESTONE CENSUS [90,003..100,001] (m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[ET3] [90,003..100,001] 100,000-SIGN MILESTONE CENSUS (5,000 MODULI, 10,000 SIGNS, m <= 5)")
sw_90k, bgt1_90k = [], []
for a in range(90003, 100002, 2):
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
            bgt1_90k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_90k.append((a, sgn, x0, st))
                        break

assert sw_90k == [] and bgt1_90k == [("92681x+1", 2), ("99335x-1", 2)]
print(f"  * [90,003..100,001] (5,000 moduli, 10,000 signs, B_min>1={len(bgt1_90k)}/10,000 {bgt1_90k}):")
print("    0/10,000 cycles (ZERO even {1}), CLOSING 50,000 ODD MODULI = 100,000 SIGNS [3..100,001]!!")


# =============================================================================
# [ET4] SYMMETRIC 5x+-1 EXACT B_min(k) LADDER THROUGH C.K <= 200,000 (log_2(5) CF)
# =============================================================================
print("\n[ET4] SYMMETRIC 5x+1 & 5x-1 EXACT B_min(k) RECORD LADDERS THROUGH C.K <= 200,000")
LIMIT_5 = 200000
a_cf5 = []
x5 = log2_5
for _ in range(20):
    ai = int(x5)
    a_cf5.append(ai)
    frac = x5 - Decimal(ai)
    if frac <= Decimal("1e-120"):
        break
    x5 = Decimal(1) / frac

convs5 = []
pp, pc = 1, a_cf5[0]
qp, qc = 0, 1
convs5.append((0, qc, pc))
semi_up = set()
semi_lo = {qc}
for idx, ai in enumerate(a_cf5[1:], start=1):
    for j in range(1, ai + 1):
        qj = j * qc + qp
        if qj <= LIMIT_5:
            if idx % 2 == 1:
                semi_up.add(qj)
            else:
                semi_lo.add(qj)
    pn, qn = ai * pc + pp, ai * qc + qp
    pp, pc = pc, pn
    qp, qc = qc, qn
    convs5.append((idx, qc, pc))
    if qc > LIMIT_5:
        break

semi_up |= {1, 2}


def exact_bmin_5(m, sgn):
    dm = Decimal(m)
    k = int(dm * log2_5) + (1 if sgn > 0 else 0)
    tgt = Decimal(k) * ln2
    r = (tgt / dm).exp()
    b = max(1, int(Decimal(1) / ((r - Decimal(5)) if sgn > 0 else (Decimal(5) - r))) - 1)
    if sgn > 0:
        while dm * ((Decimal(5 * b + 1) / Decimal(b)).ln()) >= tgt:
            b += 1
        while b > 1 and dm * ((Decimal(5 * (b - 1) + 1) / Decimal(b - 1)).ln()) < tgt:
            b -= 1
    else:
        while dm * ((Decimal(5 * b - 1) / Decimal(b)).ln()) <= tgt:
            b += 1
        while b > 1 and dm * ((Decimal(5 * (b - 1) - 1) / Decimal(b - 1)).ln()) > tgt:
            b -= 1
    return k, b


SH = 120
SCALE = 1 << SH
L5_FP = int(log2_5 * Decimal(SCALE))
coeff5 = 1.0 / (5.0 * math.log(2.0))
print(f"  * log2(5) CF prefixes={a_cf5[:15]} | convs<=200k={convs5}")
for sgn, lbl, semi_set in [(+1, "5x+1 (upper/odd CF)", semi_up), (-1, "5x-1 (lower/even CF)", semi_lo)]:
    bmax = 0
    peaks = []
    for m in range(1, LIMIT_5 + 1):
        prod = m * L5_FP
        rem = prod & (SCALE - 1)
        dfp = (SCALE - rem) if sgn > 0 else rem
        if dfp == 0:
            continue
        est = (m * coeff5) * (SCALE / dfp)
        if est >= bmax - 50 or m == LIMIT_5:
            k, b = exact_bmin_5(m, sgn)
            if b > bmax:
                bmax = b
                peaks.append((m, k, b))
    assert all(m in semi_set for m, _, _ in peaks)
    _, b_200k = exact_bmin_5(LIMIT_5, sgn)
    dr_cut = next((p for p in peaks if p[2] > 100000), None)
    print(f"  * {lbl}: {len(peaks)} peaks (100% semiconvergents), top={peaks[-5:]} | first>1e5={dr_cut} | m=200k: B_min={b_200k:,d}")

elapsed = time.time() - t0
print(f"\nALL REPORT ET ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
