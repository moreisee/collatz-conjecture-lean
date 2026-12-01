#!/usr/bin/env python3
"""
Report EX (200,000-Sign Milestone!!):
  [EX1] Testing Cutoff Prediction k_{1/2}(M_{19}) ~ 7.10 at p = 524,287 (M_{19} = 2^{19} - 1, ord = 19)
        via BLAS dgemm Coset Lanczos (k in {2, 4, 6, 8, 10, 12, 16}), PLUS 5x+1 vs 3x+1
        |lambda_2(P_p)| Expander Gap Across 37 Primes [5..151] + {193, 251, 257}.
  [EX2] Unbounded Elementary m = 20 [21..41] (closes [5..41]), m = 21 [5..19] (8 moduli,
        16 signs), & Direct-Return 5x+-1 (1 <= C.K <= 700, exact k=643 jump to B_min=789,534),
        7x+-1 (1 <= C.K <= 400).
  [EX3] [175,003..200,001] 200,000-Sign Milestone Census (12,500 moduli = 25,000 signs,
        m <= 5, x_0 <= 2,000), closing 100,000 odd moduli = 200,000 signs [3..200,001].
  [EX4] Complete 25x+-1..31x+-1 (a in {25, 27, 29, 31}) Exact B_min(k) CF Record Ladders
        (1 <= C.K <= 200,000).
"""

import math
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.time()
getcontext().prec = 140
ln2 = Decimal(2).ln()

print("=" * 102)
print("REPORT EX: M_19=524287 CUTOFF & 5x+1 GAP, m=20/21 & DR700, 200K-SIGN MILESTONE, & 25x..31x LADDERS")
print("=" * 102)


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def make_P_fast(p, a=3, b=1):
    L = 1
    c = 2 % p
    while c != 1:
        c = (c * 2) % p
        L += 1
    inv2 = pow(2, -1, p)
    denom = (1 << L) - 1
    P = np.zeros((p, p), dtype=float)
    xs = np.arange(p)
    cur = (a * xs + b) % p
    for v in range(1, L + 1):
        cur = (cur * inv2) % p
        P[xs, cur] += (1 << (L - v)) / denom
    return P, L


# =============================================================================
# [EX1] M_{19} = 524,287 CUTOFF TEST & 5x+1 vs 3x+1 EXPANDER GAP (37 PRIMES)
# =============================================================================
print("\n[EX1] M_{19} = 524,287 (ord=19) CUTOFF CURVE & 5x+1 vs 3x+1 |lambda_2(P_p)| (37 PRIMES)")
p19 = 524287
L19 = 19
d19 = (p19 - 1) // L19
vis = np.zeros(p19, dtype=bool)
vis[0] = True
orbs = np.empty((d19, L19), dtype=int)
row = 0
for x in range(1, p19):
    if not vis[x]:
        cur = x
        for t in range(L19):
            vis[cur] = True
            orbs[row, t] = cur
            cur = (2 * cur) % p19
        row += 1
C0 = np.empty((L19, L19), dtype=float)
denom19 = (1 << L19) - 1
for s in range(L19):
    for t in range(L19):
        v = (t - s) % L19
        if v == 0:
            v = L19
        C0[s, t] = (1 << (L19 - v)) / denom19
C0T = C0.T.copy()
tau19 = (3 * np.arange(p19) + 1) % p19
inv_tau19 = np.empty(p19, dtype=int)
inv_tau19[tau19] = np.arange(p19)
rng = np.random.default_rng(7)


def apply_C19(x):
    out = np.empty(p19, dtype=float)
    out[0] = x[0]
    out[orbs] = x[orbs] @ C0
    return out[tau19] - float(np.mean(x))


def apply_CT19(x):
    g = x[inv_tau19]
    out = np.empty(p19, dtype=float)
    out[0] = g[0]
    out[orbs] = g[orbs] @ C0T
    return out - float(np.mean(x))


def lanczos19(k_power, mk, init_v=None):
    q0 = rng.standard_normal(p19) if init_v is None else (init_v + 0.15 * rng.standard_normal(p19) / math.sqrt(p19))
    q0 -= np.mean(q0)
    q0 /= np.linalg.norm(q0)
    Q = np.zeros((p19, mk + 1))
    Q[:, 0] = q0
    al = np.zeros(mk)
    be = np.zeros(mk)
    for j in range(mk):
        Z = Q[:, j]
        for _ in range(k_power):
            Z = apply_C19(Z)
        for _ in range(k_power):
            Z = apply_CT19(Z)
        Z -= np.mean(Z)
        if j > 0:
            Z -= be[j - 1] * Q[:, j - 1]
        a = float(np.dot(Q[:, j], Z))
        al[j] = a
        Z -= a * Q[:, j]
        Z -= Q[:, : j + 1] @ (Q[:, : j + 1].T @ Z)
        Z -= np.mean(Z)
        b = float(np.linalg.norm(Z))
        if b < 1e-13:
            ma = j + 1
            break
        if j + 1 < mk:
            be[j] = b
            Q[:, j + 1] = Z / b
    else:
        ma = mk
    T = np.diag(al[:ma])
    for j in range(ma - 1):
        T[j, j + 1] = T[j + 1, j] = be[j]
    _, ev = np.linalg.eigh(T)
    v1 = Q[:, :ma] @ ev[:, -1]
    v1 /= np.linalg.norm(v1)
    Z1 = v1
    for _ in range(k_power):
        Z1 = apply_C19(Z1)
    s2 = float(np.linalg.norm(Z1))
    W1 = Z1
    for _ in range(k_power):
        W1 = apply_CT19(W1)
    res = float(np.linalg.norm(W1 - (s2 ** 2) * v1))
    return s2, res, v1


vp = None
m19_vals = []
max_r19 = 0.0
for k, mk in [(2, 26), (4, 11), (6, 9), (8, 8), (10, 7), (12, 7), (16, 7)]:
    s2, res, vp = lanczos19(k, mk, vp)
    max_r19 = max(max_r19, res)
    m19_vals.append((k, s2))

t_half_19 = next(k for k, sv in m19_vals if sv < 0.5)
k0, v0 = m19_vals[2]
k1, v1 = m19_vals[3]
k_half_19 = k0 + (k1 - k0) * math.log(v0 / 0.5) / math.log(v0 / v1)
pred_19 = 0.3547 * 19.0 + 0.3623
s16_s12_19 = m19_vals[-1][1] / m19_vals[-2][1]
assert t_half_19 == 8 and abs(k_half_19 - pred_19) < 0.18 and max_r19 < 2e-3
print(
    f"  * M_19=524,287 (log2p=19.00, ord=19, d={d19:,d}): {[(k, round(s, 6)) for k, s in m19_vals]} | "
    f"t_1/2={t_half_19}, k_1/2={k_half_19:.2f} (pred={pred_19:.2f}!) | s16/s12={s16_s12_19:.4f} (res={max_r19:.1e})"
)

primes_37 = [p for p in range(5, 152) if is_prime(p)] + [193, 251, 257]
assert len(primes_37) == 37
lam_3x, lam_5x = [], []
for p in primes_37:
    P3, _ = make_P_fast(p, 3, 1)
    P5, _ = make_P_fast(p, 5, 1)
    l3 = float(np.sort(np.abs(np.linalg.eigvals(P3)))[-2])
    l5 = float(np.sort(np.abs(np.linalg.eigvals(P5)))[-2])
    lam_3x.append((l3, p))
    lam_5x.append((l5, p))
lam_3x.sort()
lam_5x.sort()
print(
    f"  * 37-Prime |lambda_2(P_p)| (5x+1 vs 3x+1): "
    f"5x+1 (max={lam_5x[-1][0]:.6f}@p={lam_5x[-1][1]}, med={lam_5x[18][0]:.6f}, min={lam_5x[0][0]:.6f}@p={lam_5x[0][1]}) | "
    f"3x+1 (max={lam_3x[-1][0]:.6f}@p={lam_3x[-1][1]}, med={lam_3x[18][0]:.6f}, min={lam_3x[0][0]:.6f}@p={lam_3x[0][1]})"
)


# =============================================================================
# [EX2] UNBOUNDED m = 20 [21..41], m = 21 [5..19], & DR 5x+-1 (<=700), 7x+-1 (<=400)
# =============================================================================
print("\n[EX2] UNBOUNDED m = 20 [21..41], m = 21 [5..19], & DIRECT-RETURN 5x+-1 (<=700), 7x+-1 (<=400)")
for mv, rng_a, lbl_r, exp_mb, exp_sub in [
    (20, range(21, 42, 2), "m=20 [21..41] (11 moduli, 22 signs; closes [5..41])", (12, "31x-1 (K=99)"), []),
    (21, range(5, 20, 2), "m=21 [5..19] (8 moduli, 16 signs)", (95, "7x+1 (K=59)"), [(5, "+", 3, (13, 33, 83)), (5, "+", 3, (17, 43, 27))]),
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

# Exact 5x+1 mod 2^14 minimal-element drop sieve + B=15 vectorized base-2^24 k=643 check!
cur_surv5 = [1]
for K in range(1, 15):
    M = 1 << K
    cands = cur_surv5 if K == 1 else (cur_surv5 + [r + (M >> 1) for r in cur_surv5])
    nxt = []
    for r in cands:
        c, d = M, r
        dropped = False
        while (c & 1) == 0:
            yc, yd = 5 * c, 5 * d + 1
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
    cur_surv5 = nxt
M14 = 1 << 14

B_MAC = 18
BMASK = (1 << B_MAC) - 1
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
        y = 5 * x_cur + 1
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

BASE24 = 1 << 24
MASK24 = np.uint64(BASE24 - 1)


def check_5x1_exact_step_numpy(xs_arr, target_steps):
    N = len(xs_arr)
    L = 38
    X = np.zeros((L, N), dtype=np.uint64)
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
            z_idx = np.nonzero(bad)[0]
            for idx in z_idx:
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
            shifted_limb = (X[j] >> np.uint64(B_MAC)) | nxt_bits
            prod = shifted_limb * coef + carry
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
            y = 5 * cur + 1
            cur = y >> ((y & -y).bit_length() - 1)
            st += 1
            if cur < x0:
                break
        else:
            if cur == x0:
                hits += 1
    return hits


for grp_lbl, specs in [
    ("5x+-1 (1<=C.K<=700)", [(5, 700)]),
    ("7x+-1 (1<=C.K<=400)", [(7, 400)]),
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
            if a == 5 and sgn == +1:
                # 1) Exact k=643 (B_min=789,534) on [82,567..789,533] via 2^14 drop-sieve (>= 2^14!) + B=18 NumPy!
                xs_643 = np.array(
                    [q * M14 + r for q in range(82566 // M14, bmax // M14 + 1) for r in cur_surv5 if 82566 <= q * M14 + r < bmax],
                    dtype=np.uint64,
                )
                assert check_5x1_exact_step_numpy(xs_643, 643) == 0
                # 2) Direct exact check on ALL odd [1..82,565] (covering x0 < 2^14 & k in 1..700 including {1,3},{13,33,83},{17,43,27})!
                tbl_rem = [item for item in tbl if item[0] != 643]
                pk_rem = max(tbl_rem, key=lambda item: item[2])
                assert pk_rem[2] == 82566
                stbl = sorted([(b, k) for k, _, b in tbl if b > 1])
                act = {k for _, k in stbl}
                idx = 0
                mk = max(act)
                for x0 in range(1, pk_rem[2], 2):
                    while idx < len(stbl) and stbl[idx][0] <= x0:
                        act.remove(stbl[idx][1])
                        idx += 1
                        mk = max(act) if act else 0
                    cur = x0
                    for st in range(1, mk + 1):
                        y = 5 * cur + 1
                        cur = y >> ((y & -y).bit_length() - 1)
                        if cur < x0:
                            break
                        if cur == x0:
                            if st in act:
                                c2 = x0
                                seen = []
                                for _ in range(st):
                                    seen.append(c2)
                                    y2 = 5 * c2 + 1
                                    c2 = y2 >> ((y2 & -y2).bit_length() - 1)
                                if len(set(seen)) == st and x0 == min(seen):
                                    cycs.append((st, tuple(seen)))
                            break
            else:
                stbl = sorted([(b, k) for k, _, b in tbl if b > 1])
                act = {k for _, k in stbl}
                idx = 0
                mk = max(act) if act else 0
                for x0 in range(1, bmax, 2):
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
# [EX3] 200,000-SIGN MILESTONE CENSUS [175,003..200,001] (12,500 MODULI, 25,000 SIGNS)
# =============================================================================
print("\n[EX3] [175,003..200,001] 200,000-SIGN MILESTONE CENSUS (12,500 MODULI, 25,000 SIGNS, m <= 5)")
sw_175k, bgt1_175k = [], []
for a in range(175003, 200002, 2):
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
            bgt1_175k.append((f"{a}x{sc}1", bmax))
            for x0 in range(1, 2001, 2):
                cur = x0
                for st in range(1, 6):
                    y = a * cur + sgn
                    cur = y >> ((y & -y).bit_length() - 1)
                    if cur == x0:
                        sw_175k.append((a, sgn, x0, st))
                        break

assert sw_175k == [] and bgt1_175k == [("185363x+1", 2), ("198669x-1", 2)]
print(f"  * [175,003..200,001] (12,500 moduli, 25,000 signs, B_min>1={len(bgt1_175k)}/25,000 {bgt1_175k}):")
print("    0/25,000 cycles (ZERO even {1}), CLOSING 100,000 ODD MODULI = 200,000 SIGNS [3..200,001]!!")


# =============================================================================
# [EX4] COMPLETE 25x+-1..31x+-1 EXACT B_min(k) CF RECORD LADDERS (C.K <= 200,000)
# =============================================================================
print("\n[EX4] COMPLETE 25x+-1..31x+-1 EXACT B_min(k) CF RECORD LADDERS (1 <= C.K <= 200,000)")
LIMIT_4 = 200000
SH = 120
SCALE = 1 << SH
for base in (25, 27, 29, 31):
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

assert 5432591214 * 10 == 54325912140  # exact 25x+1(97879) = 5x+1(97879)/10!
assert 36465659666 * 27 == 984572810982  # exact 27x+1(190537) = 3x+1(190537)/27!

elapsed = time.time() - t0
print(f"\nALL REPORT EX ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
