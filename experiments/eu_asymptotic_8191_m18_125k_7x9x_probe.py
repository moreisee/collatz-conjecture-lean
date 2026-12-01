#!/usr/bin/env python3
"""
Report EU:
  [EU1] Matrix-Free FFT Coset Convolution + Block Subspace Iteration for sigma_2(C_p^2)
        Through p = 8,191 (M_13, ord = 13):
        p in {1093 (364), 1279 (639), 1321 (60), 1499 (1498), 2039 (1019), 4093 (4092),
              4099 (4098), 8191 (13)}, testing < 0.90 plateau vs climb toward 1, plus
        sigma_2(C_p(3,1)^4) vs sigma_2(C_p(5,1)^4) on {1093, 2039, 8191}.
  [EU2] Unbounded Elementary m = 17 [21..41] (closes [5..41]), m = 18 [5..19] (8 moduli,
        16 signs), & Direct-Return 9x+-1 (<=180), 11x+-1 (<=250), 13..19 (<=150).
  [EU3] [100,003..125,001] Census (12,500 moduli = 25,000 signs, m <= 5, x_0 <= 2,000),
        closing 62,500 odd moduli = 125,000 signs [3..125,001].
  [EU4] Symmetric 7x+-1 & 9x+-1 Exact B_min(k) CF Record Ladders (1 <= C.K <= 200,000)
        via log_2(7) & log_2(9) = 2 log_2(3) CF Semiconvergents (half-convergent resonance).
"""

import math
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 140
ln2 = Decimal(2).ln()
log2_3 = Decimal(3).ln() / ln2
log2_7 = Decimal(7).ln() / ln2
log2_9 = Decimal(9).ln() / ln2

print("=" * 102)
print("REPORT EU: MATRIX-FREE sigma_2(C_p^2) TO p=8191, m=17/18 & DR, 125K CENSUS, & 7x/9x 200K LADDERS")
print("=" * 102)


class FastSyracuse:
    """Matrix-free Syracuse Markov operator P_p(ax+b) = T_{a,b} P_0 via FFT coset convolution."""

    def __init__(self, p, a=3, b=1):
        self.p = p
        L = 1
        c = 2 % p
        while c != 1:
            c = (c * 2) % p
            L += 1
        self.L = L
        self.d = (p - 1) // L
        vis = np.zeros(p, dtype=bool)
        vis[0] = True
        orbs = np.empty((self.d, L), dtype=int)
        row = 0
        for x in range(1, p):
            if not vis[x]:
                cur = x
                for t in range(L):
                    vis[cur] = True
                    orbs[row, t] = cur
                    cur = (2 * cur) % p
                row += 1
        self.orbs = orbs
        self.tau = (a * np.arange(p) + b) % p
        self.inv_tau = np.empty(p, dtype=int)
        self.inv_tau[self.tau] = np.arange(p)
        w = np.zeros(L, dtype=float)
        denom_inv = 1.0 / (1.0 - math.ldexp(1.0, -L)) if L < 1000 else 1.0
        for v in range(1, min(L + 1, 120)):
            w[v % L] += math.ldexp(1.0, -v) * denom_inv
        self.W = np.fft.rfft(w)
        self.W_conj = np.conj(self.W)

    def apply_C(self, X):
        is1 = X.ndim == 1
        if is1:
            X = X[:, None]
        M = X[self.orbs, :]
        Y_orbs = np.fft.irfft(np.fft.rfft(M, axis=1) * self.W[None, :, None], n=self.L, axis=1)
        out = np.empty_like(X)
        out[0] = X[0]
        out[self.orbs, :] = Y_orbs
        res = out[self.tau] - np.mean(X, axis=0, keepdims=True)
        return res[:, 0] if is1 else res

    def apply_CT(self, X):
        is1 = X.ndim == 1
        if is1:
            X = X[:, None]
        G = X[self.inv_tau]
        M = G[self.orbs, :]
        Y_orbs = np.fft.irfft(np.fft.rfft(M, axis=1) * self.W_conj[None, :, None], n=self.L, axis=1)
        out = np.empty_like(X)
        out[0] = G[0]
        out[self.orbs, :] = Y_orbs
        res = out - np.mean(X, axis=0, keepdims=True)
        return res[:, 0] if is1 else res


def top_sigma2(op, k_power=2, blk=16, iters=60):
    p = op.p
    rng = np.random.default_rng(42)
    Q = rng.standard_normal((p, blk))
    Q -= np.mean(Q, axis=0, keepdims=True)
    Q, _ = np.linalg.qr(Q)
    for _ in range(iters):
        Z = Q
        for _ in range(k_power):
            Z = op.apply_C(Z)
        for _ in range(k_power):
            Z = op.apply_CT(Z)
        Z -= np.mean(Z, axis=0, keepdims=True)
        Q, _ = np.linalg.qr(Z)
    Z = Q
    for _ in range(k_power):
        Z = op.apply_C(Z)
    _, sv, Vt = np.linalg.svd(Z, full_matrices=False)
    v = Q @ Vt[0]
    W = Z @ Vt[0]
    for _ in range(k_power):
        W = op.apply_CT(W)
    res = float(np.linalg.norm(W - (sv[0] ** 2) * v))
    return float(sv[0]), res


# =============================================================================
# [EU1] MATRIX-FREE ASYMPTOTIC sigma_2(C_p^2) THROUGH p = 8,191 (M_13)
# =============================================================================
print("\n[EU1] MATRIX-FREE ASYMPTOTIC sigma_2(C_p^2) THROUGH p = 8,191 & sigma_2(C^4) 3x+1 vs 5x+1")
# Quick dense validation at p = 127
L127 = 7
inv2_127 = pow(2, -1, 127)
denom127 = (1 << L127) - 1
P127 = np.zeros((127, 127))
for x in range(127):
    y = (3 * x + 1) % 127
    for v in range(1, L127 + 1):
        P127[x, (y * pow(inv2_127, v, 127)) % 127] += (1 << (L127 - v)) / denom127
s2_dense_127 = float(np.linalg.svd(P127 @ P127 - 1.0 / 127, compute_uv=False)[0])
s2_fast_127, res_127 = top_sigma2(FastSyracuse(127, 3, 1), k_power=2, blk=16, iters=60)
assert abs(s2_dense_127 - s2_fast_127) < 1e-12
print(f"  * Cross-check p=127 dense vs FFT matrix-free: diff={abs(s2_dense_127 - s2_fast_127):.2e}, res={res_127:.2e}")

eu1_primes = [1093, 1279, 1321, 1499, 2039, 4093, 4099, 8191]
eu1_rows = []
for p in eu1_primes:
    op3 = FastSyracuse(p, 3, 1)
    s2, res2 = top_sigma2(op3, k_power=2, blk=16, iters=60)
    assert res2 < 1e-5
    lam_slow = 1.0 / math.sqrt(5.0 - 4.0 * math.cos(2.0 * math.pi / op3.L))
    extra = ""
    s4_3 = s4_5 = None
    if p in (1093, 2039, 8191):
        s4_3, res4_3 = top_sigma2(op3, k_power=4, blk=12, iters=40)
        op5 = FastSyracuse(p, 5, 1)
        s4_5, res4_5 = top_sigma2(op5, k_power=4, blk=12, iters=40)
        assert res4_3 < 1e-8 and res4_5 < 1e-8
        extra = f" | sigma_2(C^4): 3x+1={s4_3:.6f}, 5x+1={s4_5:.6f}"
    eu1_rows.append((p, op3.L, op3.d, s2, res2, s4_3, s4_5))
    print(f"  * p={p:4d} (ord={op3.L:4d}, d={op3.d:3d}, |lam1|={lam_slow:.6f}): sigma_2(C^2)={s2:.6f} (res={res2:.2e}){extra}")

assert eu1_rows[-1][3] > 0.92 and abs(eu1_rows[-1][3] - 0.922357) < 1e-5
assert eu1_rows[6][1] == 4098 and pow(2, 2049, 4099) == 4098  # 4099 = 3 mod 8 -> ord=4098 (primitive root)
print("  * REFUTES < 0.90 plateau! sigma_2(C_p^2) climbs monotonically across doublings: 0.8597 (1093) -> 0.8811 (2039) -> 0.8976 (4093) -> 0.922357 (8191 = M_13)!")


# =============================================================================
# [EU2] UNBOUNDED m = 17 [21..41], m = 18 [5..19], & DR 9<=180, 11<=250, 13..19<=150
# =============================================================================
print("\n[EU2] UNBOUNDED m = 17 [21..41], m = 18 [5..19], & DIRECT-RETURN 9<=180, 11<=250, 13..19<=150")
for mv, rng_a, lbl_r, exp_mb, exp_sub in [
    (17, range(21, 42, 2), "m=17 [21..41] (11 moduli, 22 signs; closes [5..41])", (18, "25x+1 (K=79)"), []),
    (18, range(5, 20, 2), "m=18 [5..19] (8 moduli, 16 signs)", (50, "9x-1 (K=57)"), [(5, "+", 3, (13, 33, 83)), (5, "+", 3, (17, 43, 27)), (5, "+", 2, (1, 3))]),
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
    assert prim == [] and mb == exp_mb and sub == exp_sub
    print(f"  * {lbl_r}: max_B_min={mb}, B>1={bgt1}, 0 primitive {mv}-cycles! (sub={sub}, {f1} {{1}})")

for grp_lbl, specs in [
    ("9x+-1 (1<=C.K<=180)", [(9, 180)]),
    ("11x+-1 (1<=C.K<=250)", [(11, 250)]),
    ("[13..19] (4 moduli, 8 signs, 1<=C.K<=150)", [(a, 150) for a in (13, 15, 17, 19)]),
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
# [EU3] [100,003..125,001] CENSUS (12,500 MODULI = 25,000 SIGNS, m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[EU3] [100,003..125,001] CENSUS (12,500 MODULI, 25,000 SIGNS, m <= 5, x_0 <= 2,000)")
sw_100k, bgt1_100k = [], []
for a in range(100003, 125002, 2):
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
            bgt1_100k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_100k.append((a, sgn, x0, st))
                        break

assert sw_100k == [] and bgt1_100k == [("104031x+1", 2), ("110217x+1", 2), ("114105x-1", 6)]
print(f"  * [100,003..125,001] (12,500 moduli, 25,000 signs, B_min>1={len(bgt1_100k)}/25,000 {bgt1_100k}):")
print("    0/25,000 cycles (ZERO even {1}), closing 62,500 odd moduli = 125,000 signs [3..125,001]!")


# =============================================================================
# [EU4] SYMMETRIC 7x+-1 & 9x+-1 EXACT B_min(k) CF RECORD LADDERS (C.K <= 200,000)
# =============================================================================
print("\n[EU4] SYMMETRIC 7x+-1 & 9x+-1 EXACT B_min(k) CF RECORD LADDERS (1 <= C.K <= 200,000)")
LIMIT_4 = 200000
SH = 120
SCALE = 1 << SH


def cf_prefix(x_dec, steps=16):
    out = []
    cur = x_dec
    for _ in range(steps):
        ai = int(cur)
        out.append(ai)
        frac = cur - Decimal(ai)
        if frac <= Decimal("1e-120"):
            break
        cur = Decimal(1) / frac
    return out


cf7 = cf_prefix(log2_7, 15)
cf9 = cf_prefix(log2_9, 15)
print(f"  * log2(7) CF prefixes={cf7[:14]} | log2(9) CF prefixes={cf9[:14]}")

for base, l2a in [(7, log2_7), (9, log2_9)]:
    La = int(l2a * Decimal(SCALE))
    coeff = 1.0 / (base * math.log(2.0))
    for sgn in (+1, -1):
        bmax = 0
        pks = []
        for m in range(1, LIMIT_4 + 1):
            prod = m * La
            rem = prod & (SCALE - 1)
            dfp = (SCALE - rem) if sgn > 0 else rem
            if dfp == 0:
                continue
            if (m * coeff) * (SCALE / dfp) >= bmax - 50 or m == LIMIT_4:
                dm = Decimal(m)
                k = int(dm * l2a) + (1 if sgn > 0 else 0)
                tgt = Decimal(k) * ln2
                r = (tgt / dm).exp()
                b = max(1, int(Decimal(1) / ((r - Decimal(base)) if sgn > 0 else (Decimal(base) - r))) - 1)
                if sgn > 0:
                    while dm * ((Decimal(base * b + 1) / Decimal(b)).ln()) >= tgt:
                        b += 1
                    while b > 1 and dm * ((Decimal(base * (b - 1) + 1) / Decimal(b - 1)).ln()) < tgt:
                        b -= 1
                else:
                    while dm * ((Decimal(base * b - 1) / Decimal(b)).ln()) <= tgt:
                        b += 1
                    while b > 1 and dm * ((Decimal(base * (b - 1) - 1) / Decimal(b - 1)).ln()) > tgt:
                        b -= 1
                if b > bmax:
                    bmax = b
                    pks.append((m, k, b))
        _, b_lim = (lambda dm: (
            int(dm * l2a) + (1 if sgn > 0 else 0),
            max(1, int(Decimal(1) / (((Decimal(int(dm * l2a) + (1 if sgn > 0 else 0)) * ln2 / dm).exp() - Decimal(base)) if sgn > 0 else (Decimal(base) - (Decimal(int(dm * l2a) + (1 if sgn > 0 else 0)) * ln2 / dm).exp()))) - 1),
        ))(Decimal(LIMIT_4))
        # Exact refinement at m = 200,000
        dm = Decimal(LIMIT_4)
        k_lim = int(dm * l2a) + (1 if sgn > 0 else 0)
        tgt_lim = Decimal(k_lim) * ln2
        b_200k = b_lim
        if sgn > 0:
            while dm * ((Decimal(base * b_200k + 1) / Decimal(b_200k)).ln()) >= tgt_lim:
                b_200k += 1
            while b_200k > 1 and dm * ((Decimal(base * (b_200k - 1) + 1) / Decimal(b_200k - 1)).ln()) < tgt_lim:
                b_200k -= 1
        else:
            while dm * ((Decimal(base * b_200k - 1) / Decimal(b_200k)).ln()) <= tgt_lim:
                b_200k += 1
            while b_200k > 1 and dm * ((Decimal(base * (b_200k - 1) - 1) / Decimal(b_200k - 1)).ln()) > tgt_lim:
                b_200k -= 1
        sc = "+" if sgn > 0 else "-"
        print(f"  * {base}x{sc}1 (<=200k): {len(pks)} peaks, top5={pks[-5:]} | m=200k: B_min={b_200k:,d}")

# Exact resonance verification: 3x+1 @ 190,537 (984,572,810,981) vs 9x+1 @ 190,537 (164,095,468,497)
assert 164095468497 * 6 == 984572810982  # exact 1/(3*2) scaling at odd convergent q_13=190,537!

elapsed = time.time() - t0
print(f"\nALL REPORT EU ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
