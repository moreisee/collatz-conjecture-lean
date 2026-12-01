#!/usr/bin/env python3
"""
Report EV:
  [EV1] Non-Normal Pseudospectral vs Eigenvalue Dichotomy:
        - Spectral radius |lambda_2(P_p)| via exact eigvals across p in {503, 751, 881, 1093, 1279, 2039}.
        - Matrix-free FFT Lanczos sigma_2(C_p^2), sigma_2(C_p^4) extended through
          p in {16,381, 32,749, 65,521, 131,071 = M_17}.
        - Support / entropy / coset / DFT anatomy of top singular vector v_1(C_{8191}^2).
  [EV2] Unbounded Elementary m = 18 [21..41] (closes [5..41]), m = 19 [5..19] (8 moduli,
        16 signs), & Direct-Return 9x+-1 (<=220), 11x+-1 (<=300).
  [EV3] [125,003..150,001] 150,000-Sign Census (12,500 moduli = 25,000 signs, m <= 5, x_0 <= 2,000),
        closing 75,000 odd moduli = 150,000 signs [3..150,001].
  [EV4] Symmetric 11x+-1 & 13x+-1 Exact B_min(k) CF Record Ladders (1 <= C.K <= 200,000)
        via log_2(11) & log_2(13) CF Semiconvergents.
"""

import math
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 140
ln2 = Decimal(2).ln()
log2_11 = Decimal(11).ln() / ln2
log2_13 = Decimal(13).ln() / ln2

print("=" * 102)
print("REPORT EV: PSEUDOSPECTRAL VS EIGENVALUE GAP TO M_17=131071, m=18/19, 150K CENSUS, & 11x/13x LADDERS")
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


def lanczos_sigma2(op, k_power=2, m_krylov=40):
    p = op.p
    rng = np.random.default_rng(7)
    q0 = rng.standard_normal(p)
    q0 -= np.mean(q0)
    q0 /= np.linalg.norm(q0)
    Q = np.zeros((p, m_krylov + 1))
    Q[:, 0] = q0
    alphas = np.zeros(m_krylov)
    betas = np.zeros(m_krylov)
    for j in range(m_krylov):
        Z = Q[:, j]
        for _ in range(k_power):
            Z = op.apply_C(Z)
        for _ in range(k_power):
            Z = op.apply_CT(Z)
        Z -= np.mean(Z)
        if j > 0:
            Z -= betas[j - 1] * Q[:, j - 1]
        alpha = float(np.dot(Q[:, j], Z))
        alphas[j] = alpha
        Z -= alpha * Q[:, j]
        coeffs = Q[:, : j + 1].T @ Z
        Z -= Q[:, : j + 1] @ coeffs
        Z -= np.mean(Z)
        beta = float(np.linalg.norm(Z))
        if beta < 1e-14:
            m_act = j + 1
            break
        if j + 1 < m_krylov:
            betas[j] = beta
            Q[:, j + 1] = Z / beta
    else:
        m_act = m_krylov
    T = np.diag(alphas[:m_act])
    for j in range(m_act - 1):
        T[j, j + 1] = T[j + 1, j] = betas[j]
    _, evecs = np.linalg.eigh(T)
    v1 = Q[:, :m_act] @ evecs[:, -1]
    v1 /= np.linalg.norm(v1)
    Z1 = v1
    for _ in range(k_power):
        Z1 = op.apply_C(Z1)
    s2 = float(np.linalg.norm(Z1))
    W1 = Z1
    for _ in range(k_power):
        W1 = op.apply_CT(W1)
    res = float(np.linalg.norm(W1 - (s2 ** 2) * v1))
    return s2, res, v1


# =============================================================================
# [EV1] |lambda_2(P_p)| (p <= 2039), MATRIX-FREE sigma_2(C_p^2, C_p^4) TO M_17, & v1 ANATOMY
# =============================================================================
print("\n[EV1] NON-NORMAL PSEUDOSPECTRAL TRANSIENT VS FLAT |lambda_2(P_p)| & v_1(C_{8191}^2) ANATOMY")
lam2_rows = []
for p in (503, 751, 881, 1093, 1279, 2039):
    L = 1
    c = 2 % p
    while c != 1:
        c = (c * 2) % p
        L += 1
    inv2 = pow(2, -1, p)
    P = np.zeros((p, p), dtype=float)
    denom_inv = 1.0 / (1.0 - math.ldexp(1.0, -L)) if L < 1000 else 1.0
    xs = np.arange(p)
    cur = (3 * xs + 1) % p
    for v in range(1, min(L + 1, 65)):
        cur = (cur * inv2) % p
        P[xs, cur] += math.ldexp(1.0, -v) * denom_inv
    ev = np.sort(np.abs(np.linalg.eigvals(P)))[::-1]
    assert abs(ev[0] - 1.0) < 1e-11 and 0.55 < ev[1] < 0.60
    lam2_rows.append((p, L, (p - 1) // L, float(ev[1])))
print("  * Spectral radius |lambda_2(P_p)| (flat ~0.56-0.58): " + ", ".join(f"p={p} (ord={L}): {l2:.6f}" for p, L, _, l2 in lam2_rows))

op8 = FastSyracuse(8191, 3, 1)
s8, r8, v8 = lanczos_sigma2(op8, 2, m_krylov=45)
assert abs(s8 - 0.92235691) < 1e-6 and r8 < 1e-12
prob8 = v8 ** 2
ipr8 = float(np.sum(v8 ** 4))
H8 = -float(np.sum(prob8[prob8 > 0] * np.log2(prob8[prob8 > 0])))
coset_id = np.empty(8191, dtype=int)
coset_id[0] = -1
for cid in range(op8.d):
    coset_id[op8.orbs[cid]] = cid
top10_idx = np.argsort(np.abs(v8))[::-1][:10]
fv8 = np.abs(np.fft.fft(v8)) / math.sqrt(8191)
top6_f = np.argsort(fv8)[::-1][:6]
print(
    f"  * v_1(C_8191^2) anatomy: H={H8:.3f}/{math.log2(8191):.3f} bits, IPR={ipr8:.6f} ({ipr8 * 8191:.2f}x unif), "
    f"top_sites={[(int(i), round(float(v8[i]), 5), int(coset_id[i])) for i in top10_idx[:8]]}"
)
print(f"    top_DFT_freqs (dyadic +-2^j <= sqrt(p)): {[(int(k), round(float(fv8[k]), 5)) for k in top6_f]}")

ev1_large = []
for p in (16381, 32749, 65521, 131071):
    op = FastSyracuse(p, 3, 1)
    s2, r2, _ = lanczos_sigma2(op, 2, m_krylov=40)
    s4, r4, _ = lanczos_sigma2(op, 4, m_krylov=35)
    assert r2 < 1e-6 and r4 < 1e-5
    ev1_large.append((p, op.L, op.d, s2, r2, s4, r4))
    print(f"  * p={p:6d} (ord={op.L:5d}, d={op.d:4d}): sigma_2(C^2)={s2:.6f} (res={r2:.1e}), sigma_2(C^4)={s4:.6f} (res={r4:.1e})")
assert ev1_large[-1][3] > 0.949 and ev1_large[-1][5] > 0.820


# =============================================================================
# [EV2] UNBOUNDED m = 18 [21..41], m = 19 [5..19], & DR 9x+-1 (<=220), 11x+-1 (<=300)
# =============================================================================
print("\n[EV2] UNBOUNDED m = 18 [21..41], m = 19 [5..19], & DIRECT-RETURN 9x+-1 (<=220), 11x+-1 (<=300)")
for mv, rng_a, lbl_r, exp_mb in [
    (18, range(21, 42, 2), "m=18 [21..41] (11 moduli, 22 signs; closes [5..41])", (21, "21x-1 (K=79)")),
    (19, range(5, 20, 2), "m=19 [5..19] (8 moduli, 16 signs)", (48, "5x-1 (K=44)")),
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
    ("9x+-1 (1<=C.K<=220)", [(9, 220)]),
    ("11x+-1 (1<=C.K<=300)", [(11, 300)]),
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
            rp.append((k, k0, b0))
            r1 = (Decimal(k1) * ln2 / Decimal(k)).exp()
            b1 = max(1, int(Decimal(1) / (Decimal(a) - r1)) - 2)
            while (a * b1 - 1) ** k <= p2_1 * (b1 ** k):
                b1 += 1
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
# [EV3] 150,000-SIGN CENSUS [125,003..150,001] (12,500 MODULI, 25,000 SIGNS, m <= 5)
# =============================================================================
print("\n[EV3] [125,003..150,001] 150,000-SIGN CENSUS (12,500 MODULI, 25,000 SIGNS, m <= 5)")
sw_125k, bgt1_125k = [], []
for a in range(125003, 150002, 2):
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
            bgt1_125k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_125k.append((a, sgn, x0, st))
                        break

assert bgt1_125k == [("131071x+1", 2), ("131073x-1", 2)]
assert sw_125k == [(131071, 1, 1, 1), (131073, -1, 1, 1)]
print(f"  * [125,003..150,001] (12,500 moduli, 25,000 signs, B_min>1={len(bgt1_125k)}/25,000 {bgt1_125k}):")
print("    0/25,000 non-{1} cycles (ONLY {1} at 2^17-1=+1 & 2^17+1=-1), closing 75,000 odd moduli = 150,000 signs [3..150,001]!")


# =============================================================================
# [EV4] SYMMETRIC 11x+-1 & 13x+-1 EXACT B_min(k) CF RECORD LADDERS (C.K <= 200,000)
# =============================================================================
print("\n[EV4] SYMMETRIC 11x+-1 & 13x+-1 EXACT B_min(k) CF RECORD LADDERS (1 <= C.K <= 200,000)")
LIMIT_4 = 200000
SH = 120
SCALE = 1 << SH


def cf_prefix(x_dec, steps=15):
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


print(f"  * log2(11) CF prefixes={cf_prefix(log2_11, 14)} | log2(13) CF prefixes={cf_prefix(log2_13, 14)}")
for base, l2a in [(11, log2_11), (13, log2_13)]:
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
        dm = Decimal(LIMIT_4)
        k_lim = int(dm * l2a) + (1 if sgn > 0 else 0)
        tgt_lim = Decimal(k_lim) * ln2
        r_lim = (tgt_lim / dm).exp()
        b_200k = max(1, int(Decimal(1) / ((r_lim - Decimal(base)) if sgn > 0 else (Decimal(base) - r_lim))) - 1)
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

elapsed = time.time() - t0
print(f"\nALL REPORT EV ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
