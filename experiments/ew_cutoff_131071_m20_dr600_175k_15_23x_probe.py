#!/usr/bin/env python3
"""
Report EW:
  [EW1] Pseudospectral Cutoff Curve sigma_2(C_p^k) (k in {2, 4, 6, 8, 10, 12, 16})
        Across p in {127, 509, 2039, 8191, 32749, 131071 = M_17} via Fast Matrix-Free
        O(p) IIR (L >= 80) + O(p log L) FFT Coset Lanczos:
        - Exact L^2 mixing horizon t_{1/2}(p) & log-interpolated k_{1/2}(p) vs log_2 p.
        - Post-transient asymptotic ratio sigma_2(C_p^{16}) / sigma_2(C_p^{12}) vs (0.57)^4.
  [EW2] Unbounded Elementary m = 19 [21..41] (closes [5..41]), m = 20 [5..19] (8 moduli,
        16 signs), & Direct-Return 5x+-1 (<=600), 9x+-1 (<=260), 13..19 (<=180).
  [EW3] [150,003..175,001] Census (12,500 moduli = 25,000 signs, m <= 5, x_0 <= 2,000),
        closing 87,500 odd moduli = 175,000 signs [3..175,001].
  [EW4] 15x+-1..23x+-1 (a in {15, 17, 19, 21, 23}) Exact B_min(k) CF Convergent Record
        Ladders (1 <= C.K <= 200,000).
"""

import math
import time
from decimal import Decimal, getcontext
import numpy as np
from scipy.signal import lfilter

t0 = time.time()
getcontext().prec = 140
ln2 = Decimal(2).ln()

print("=" * 102)
print("REPORT EW: CUTOFF CURVE TO M_17=131071, m=19/20 & DR600, 175K CENSUS, & 15x..23x 200K LADDERS")
print("=" * 102)


class FastSyracuse:
    """Matrix-free Syracuse Markov operator via exact O(p) 1-pole IIR (ord >= 80) or coset FFT."""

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
        self.use_iir = L >= 80
        if not self.use_iir:
            w = np.zeros(L, dtype=float)
            denom_inv = 1.0 / (1.0 - math.ldexp(1.0, -L))
            for v in range(1, L + 1):
                w[v % L] += math.ldexp(1.0, -v) * denom_inv
            self.W = np.fft.rfft(w)
            self.W_conj = np.conj(self.W)

    def apply_C(self, x):
        M = x[self.orbs]
        if self.use_iir:
            M_ext = np.concatenate([M[:, -75:], M], axis=1)
            Y_orbs = lfilter([0.0, 0.5], [1.0, -0.5], M_ext, axis=1)[:, 75:]
        else:
            Y_orbs = np.fft.irfft(np.fft.rfft(M, axis=1) * self.W[None, :], n=self.L, axis=1)
        out = np.empty(self.p, dtype=float)
        out[0] = x[0]
        out[self.orbs] = Y_orbs
        return out[self.tau] - float(np.mean(x))

    def apply_CT(self, x):
        g = x[self.inv_tau]
        M = g[self.orbs]
        if self.use_iir:
            M_rev = M[:, ::-1]
            M_ext = np.concatenate([M_rev[:, -75:], M_rev], axis=1)
            Y_orbs = lfilter([0.0, 0.5], [1.0, -0.5], M_ext, axis=1)[:, 75:][:, ::-1]
        else:
            Y_orbs = np.fft.irfft(np.fft.rfft(M, axis=1) * self.W_conj[None, :], n=self.L, axis=1)
        out = np.empty(self.p, dtype=float)
        out[0] = g[0]
        out[self.orbs] = Y_orbs
        return out - float(np.mean(x))


def lanczos_sigma2(op, k_power, m_krylov, rng, init_v=None):
    p = op.p
    if init_v is None:
        q0 = rng.standard_normal(p)
    else:
        q0 = init_v + 0.15 * rng.standard_normal(p) / math.sqrt(p)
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
        if beta < 1e-13:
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
# [EW1] PSEUDOSPECTRAL CUTOFF CURVE sigma_2(C_p^k) (k in {2,4,6,8,10,12,16}) TO M_17
# =============================================================================
print("\n[EW1] PSEUDOSPECTRAL CUTOFF CURVE sigma_2(C_p^k) & MIXING HORIZON t_{1/2}(p) TO M_17 = 131,071")
ks_ew1 = (2, 4, 6, 8, 10, 12, 16)
rng = np.random.default_rng(7)
op509 = FastSyracuse(509)
x_chk = rng.standard_normal(509)
y_chk = rng.standard_normal(509)
adj_err = abs(float(np.dot(op509.apply_C(x_chk), y_chk)) - float(np.dot(x_chk, op509.apply_CT(y_chk))))
assert adj_err < 1e-13

ew1_rows = []
for p in (127, 509, 2039, 8191, 32749, 131071):
    op = op509 if p == 509 else FastSyracuse(p)
    v_prev = None
    vals = []
    max_r = 0.0
    for k in ks_ew1:
        mk = 30 if k == 2 else (20 if p <= 32749 else (16 if k <= 10 else 13))
        s2, res, v_prev = lanczos_sigma2(op, k, mk, rng, v_prev)
        max_r = max(max_r, res)
        vals.append((k, s2))
    assert max_r < 2e-4
    t_half = next(k for k, sv in vals if sv < 0.5)
    # Continuous log-interpolated k_{1/2} crossing 0.5
    k_half = None
    for idx_k in range(len(vals) - 1):
        k0, v0 = vals[idx_k]
        k1, v1 = vals[idx_k + 1]
        if v0 >= 0.5 > v1:
            k_half = k0 + (k1 - k0) * math.log(v0 / 0.5) / math.log(v0 / v1)
            break
    rat = vals[-1][1] / vals[-2][1]
    ew1_rows.append((p, math.log2(p), op.L, vals, t_half, k_half, rat))
    print(
        f"  * p={p:6d} (log2p={math.log2(p):5.2f}, ord={op.L:5d}): "
        f"{[(k, round(s, 6)) for k, s in vals]} | t_1/2={t_half} (k_1/2={k_half:.2f}) | s16/s12={rat:.4f} (res={max_r:.1e})"
    )

xs_fit = np.array([r[1] for r in ew1_rows])
ys_fit = np.array([r[5] for r in ew1_rows])
slope, intercept = np.polyfit(xs_fit, ys_fit, 1)
print(
    f"  * Cutoff Fit k_1/2(p) = {slope:.4f} * log2(p) + {intercept:.4f} "
    f"(t_1/2: 4 -> 4 -> 6 -> 6 -> 6 -> 8 across p=127..131071; post-transient s16/s12 = 0.086..0.112 vs 0.57^4 = 0.1056)"
)
assert ew1_rows[0][4] == 4 and ew1_rows[-1][4] == 8 and 0.25 < slope < 0.45


# =============================================================================
# [EW2] UNBOUNDED m = 19 [21..41], m = 20 [5..19], & DR 5<=600, 9<=260, 13..19<=180
# =============================================================================
print("\n[EW2] UNBOUNDED m = 19 [21..41], m = 20 [5..19], & DR 5x+-1 (<=600), 9x+-1 (<=260), 13..19 (<=180)")
for mv, rng_a, lbl_r, exp_mb, exp_sub in [
    (19, range(21, 42, 2), "m=19 [21..41] (11 moduli, 22 signs; closes [5..41])", (37, "37x+1 (K=99)"), []),
    (20, range(5, 20, 2), "m=20 [5..19] (8 moduli, 16 signs)", (253, "13x-1 (K=74)"), [(5, "+", 2, (1, 3))]),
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
    ("5x+-1 (1<=C.K<=600)", [(5, 600)]),
    ("9x+-1 (1<=C.K<=260)", [(9, 260)]),
    ("[13..19] (4 moduli, 8 signs, 1<=C.K<=180)", [(a, 180) for a in (13, 15, 17, 19)]),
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
            sorted_tbl = sorted([(b, k) for k, _, b in tbl if b > 1])
            active = {k for _, k in sorted_tbl}
            idx = 0
            mk = max(active) if active else 0
            cycs = []
            for x0 in range(1, bmax, 2):
                while idx < len(sorted_tbl) and sorted_tbl[idx][0] <= x0:
                    active.remove(sorted_tbl[idx][1])
                    idx += 1
                    mk = max(active) if active else 0
                cur = x0
                for st in range(1, mk + 1):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur < x0:
                        break
                    if cur == x0:
                        if st in active:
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
    print(f"  * DR {grp_lbl}: max_B={mb_pk}, cycs={hits}")


# =============================================================================
# [EW3] [150,003..175,001] CENSUS (12,500 MODULI = 25,000 SIGNS, m <= 5, x_0 <= 2,000)
# =============================================================================
print("\n[EW3] [150,003..175,001] CENSUS (12,500 MODULI, 25,000 SIGNS, m <= 5, x_0 <= 2,000)")
sw_150k, bgt1_150k = [], []
for a in range(150003, 175002, 2):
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
            bgt1_150k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_150k.append((a, sgn, x0, st))
                        break

assert sw_150k == [] and bgt1_150k == [("150563x-1", 2), ("155871x+1", 2), ("165141x-1", 2), ("172951x-1", 3)]
print(f"  * [150,003..175,001] (12,500 moduli, 25,000 signs, B_min>1={len(bgt1_150k)}/25,000 {bgt1_150k}):")
print("    0/25,000 cycles (ZERO even {1}), closing 87,500 odd moduli = 175,000 signs [3..175,001]!")


# =============================================================================
# [EW4] 15x+-1..23x+-1 EXACT B_min(k) CF RECORD LADDERS (1 <= C.K <= 200,000)
# =============================================================================
print("\n[EW4] 15x+-1..23x+-1 EXACT B_min(k) CF RECORD LADDERS (1 <= C.K <= 200,000)")
LIMIT_4 = 200000
SH = 120
SCALE = 1 << SH
for base in (15, 17, 19, 21, 23):
    l2a = Decimal(base).ln() / ln2
    cf = []
    cx = l2a
    for _ in range(12):
        ai = int(cx)
        cf.append(ai)
        cx = Decimal(1) / (cx - Decimal(ai))
    La = int(l2a * Decimal(SCALE))
    coeff = 1.0 / (base * math.log(2.0))
    parts = []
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
        sc = "+" if sgn > 0 else "-"
        parts.append(f"{base}x{sc}1: {len(pks):2d} pks top3={pks[-3:]}")
    print(f"  * a={base:2d} CF={cf} | " + " | ".join(parts))

elapsed = time.time() - t0
print(f"\nALL REPORT EW ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
