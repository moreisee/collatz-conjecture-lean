#!/usr/bin/env python3
"""
Report FP:
  [FP1] Why rank = 2^{u-1} + 1 (M >= 3, t >= M): Exact Basis, q_3 Marginal Dominance,
        (6,3)/(7,3)/(6,4) Rank Sequences, & v-Permutation Collapse mod 27.
  [FP2] Post-Crossing |T^t(a) - T^t(b)| Residual Spectrum on D_t = 0 Hits
        (1,500-bit Delta = 2^{25}, 2^{50} -> Universal O(1) Median = 6.0!).
  [FP3] Unbounded m = 37 [21..31] ([5..31] closure), m = 38 [5..21],
        & Exact Finite-Orbit DR [51..59]x +- 1 (<=250), [21..29]x +- 1 (<=500).
  [FP4] Complete m = 10 Census [3..1,501] (1,500 Signs) & Route-C [6,003..6,501] (1,500 Cases).
"""

import math
import random
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.perf_counter()
getcontext().prec = 100
ln2 = Decimal(2).ln()
log2_f = float(ln2)
SCALE55 = 10 ** 55
L2_55 = 6931471805599453094172321214581765680755001343602552536
U2_55 = 6931471805599453094172321214581765680755001343602552551
SCALE120 = 1 << 120

print("=" * 102)
print("REPORT FP: 2^{u-1}+1 BASIS & (7,3)/(6,4), POST-CROSS |a_t-b_t| SPECTRUM, m=37/38 & DR, m=10 & 6501")
print("=" * 102)


# =============================================================================
# [FP1] WHY rank = 2^{u-1}+1 (M>=3, t>=M): BASIS, q_3 MARGINAL, & (7,3)/(6,4)
# =============================================================================
print("\n[FP1] EXACT BASIS OF 2^{u-1}+1 TAIL, q_3 MARGINAL DOMINANCE, & (6,3)/(7,3)/(6,4) VERIFICATION")


def ord_mod(a, m):
    k, c = 1, a % m
    while c != 1:
        c = (c * a) % m
        k += 1
    return k


def build_joint(K, M):
    m2, m3 = 1 << K, 3 ** M
    odd2 = list(range(1, m2, 2))
    cop3 = [x for x in range(1, m3) if x % 3 != 0]
    c3 = len(cop3)
    c3_idx = {r: j for j, r in enumerate(cop3)}
    o2_idx = {r: j for j, r in enumerate(odd2)}
    n = len(odd2) * c3
    P = np.zeros((n, n), dtype=np.float64)
    inv2_3 = pow(2, -1, m3)
    L = ord_mod(2, m3)
    inv2_3p = [pow(inv2_3, t, m3) for t in range(K + L + 4)]
    for i2, r2 in enumerate(odd2):
        y2 = 3 * r2 + 1
        v = (y2 & -y2).bit_length() - 1
        if v < K:
            q2 = (y2 >> v) % (1 << (K - v))
            step2 = 1 << (K - v)
            w = 2.0 ** (-v)
            ny2s = [o2_idx[(q2 + j * step2) % m2] for j in range(1 << v)]
            for i3, r3 in enumerate(cop3):
                q3i = c3_idx[((3 * r3 + 1) * inv2_3p[v]) % m3]
                i = i2 * c3 + i3
                for ny2i in ny2s:
                    P[i, ny2i * c3 + q3i] += w
        else:
            denom = 1.0 - (2.0 ** (-L))
            w_u = 1.0 / len(odd2)
            for i3, r3 in enumerate(cop3):
                y3 = (3 * r3 + 1) % m3
                i = i2 * c3 + i3
                for t0_ in range(L):
                    wt = (2.0 ** (-(t0_ + 1))) / denom * w_u
                    q3i = c3_idx[(y3 * inv2_3p[K + t0_]) % m3]
                    for ny2i in range(len(odd2)):
                        P[i, ny2i * c3 + q3i] += wt
    return P, odd2, cop3


def fast_ranks_and_marginals(K, M):
    P, odd2, cop3 = build_joint(K, M)
    N = P.shape[0]
    n2, c3 = len(odd2), len(cop3)
    ranks = [N]
    # Note: all 3 lifts in mod 3^M share identical rows of P
    idx_keep = [i2 * c3 + ib for i2 in range(n2) for ib in range(c3 // 3)]
    B = P[idx_keep, :]
    q3_info = {}
    for t in range(1, K + M + 1):
        _, s, Vt = np.linalg.svd(B, full_matrices=False)
        rk = int(np.sum(s > 1e-10))
        ranks.append(rk)
        if t >= M and t < K + M:
            # Since t >= M, rows are independent of r3 -> compute exact rk_q3 on compressed basis!
            Bq3 = B.reshape(B.shape[0], n2, c3).sum(axis=1)
            rk_q3 = int(np.sum(np.linalg.svd(Bq3, compute_uv=False) > 1e-10))
            q3_info[t] = rk_q3
        if t < K + M:
            B = (s[:rk, None] * Vt[:rk, :]) @ P
    return ranks, q3_info


r63, q63 = fast_ranks_and_marginals(6, 3)
r73, q73 = fast_ranks_and_marginals(7, 3)
r64, q64 = fast_ranks_and_marginals(6, 4)
assert r63 == [576, 162, 47, 17, 9, 5, 3, 2, 1, 1]
assert r73 == [1152, 324, 92, 34, 17, 9, 5, 3, 2, 1, 1]
assert r64 == [1728, 486, 141, 43, 16, 9, 5, 3, 2, 1, 1]
assert q63 == {3: 11, 4: 8, 5: 5, 6: 3, 7: 2, 8: 1}
assert q73 == {3: 15, 4: 11, 5: 8, 6: 5, 7: 3, 8: 2, 9: 1}
assert q64 == {4: 15, 5: 9, 6: 5, 7: 3, 8: 2, 9: 1}
assert [q73[t + 1] for t in range(3, 9)] == [q63[t] for t in range(3, 9)]

# Inspect explicit (6,3) v-permutation collapse mod 27 at t=6 & rank-2/3 equivalence groups
P63, odd2_6, cop3_3 = build_joint(6, 3)
c3_3 = len(cop3_3)
Pt6 = np.linalg.matrix_power(P63, 6)
r2_6 = Pt6[::c3_3, :]
uniq6 = {}
for i2, r2 in enumerate(odd2_6):
    uniq6.setdefault(tuple(np.round(r2_6[i2], 9)), []).append(r2)
grp6 = sorted(uniq6.values(), key=lambda g: (len(g), g[0]))
assert [len(g) for g in grp6] == [1, 1, 1, 3, 3, 23] and [7, 9, 59] in grp6 and [27, 39, 41] in grp6
Pt7 = Pt6 @ P63
r2_7 = Pt7[::c3_3, :]
uniq7 = {}
for i2, r2 in enumerate(odd2_6):
    uniq7.setdefault(tuple(np.round(r2_7[i2], 9)), []).append(r2)
grp7 = sorted(uniq7.values(), key=lambda g: (len(g), g[0]))
assert [len(g) for g in grp7] == [1, 1, 30] and [31] in grp7 and [63] in grp7

print(f"  * (6,3) ranks={r63} | q3-marginal t=3..8: {q63} (rk==rk_q3 for u<=M & t>=K-1: [5,3,2,1])")
print(f"  * (7,3) ranks={r73} | q3-marginal t=3..9: {q73} (shift-invariant q73[t+1]==q63[t], rk==rk_q3 for t=6..9: [5,3,2,1])")
print(f"  * (6,4) ranks={r64} | q3-marginal t=4..9: {q64} (t=4 crossover rk=16/q3=15; t=5..9 [9,5,3,2,1])")
print(f"  * (6,3) t=6 (rk=3) unique rows={len(grp6)}: {[g if len(g)<=3 else f'rest({len(g)})' for g in grp6]} | t=7 (rk=2): [[31],[63],rest(30)]")


# =============================================================================
# [FP2] POST-CROSSING |T^t(a) - T^t(b)| RESIDUAL SPECTRUM ON D_t = 0 HITS
# =============================================================================
print("\n[FP2] POST-CROSSING |T^t(a) - T^t(b)| RESIDUAL SPECTRUM ON D_t = 0 HITS (1,500-BIT Delta = 2^{25}, 2^{50})")

rng = random.Random(20261211)
log2_3 = math.log2(3.0)
for L in (25, 50):
    pre_diffs, pre_norm, post_unc_diffs = [], [], []
    coal = dt0_coal = 0
    for _ in range(500):
        a = (rng.getrandbits(1499) | (1 << 1499)) | 1
        b = a + (1 << L)
        oa = ob = 0
        for t in range(1, 1001):
            if a & 1:
                oa += 1
                a = (3 * a + 1) >> 1
            else:
                a >>= 1
            if b & 1:
                ob += 1
                b = (3 * b + 1) >> 1
            else:
                b >>= 1
            if a == b:
                coal += 1
                if oa == ob:
                    dt0_coal += 1
                break
            if oa == ob and t > L:
                diff = abs(a - b)
                if (t - oa * log2_3 - L) < 0:
                    pre_diffs.append(diff)
                    pre_norm.append(math.log2(diff) - (oa * log2_3 + L - t))
                else:
                    post_unc_diffs.append(diff)
    pa = np.array(pre_diffs, dtype=float)
    qa = np.array(post_unc_diffs, dtype=float)
    pn = np.array(pre_norm, dtype=float)
    qs = np.percentile(qa, [10, 25, 50, 75, 90])
    f16 = float(np.mean(qa <= 16))
    f64 = float(np.mean(qa <= 64))
    assert coal == dt0_coal and 4.0 <= qs[2] <= 9.0 and f16 > 0.70 and abs(float(np.median(pn))) < 0.05
    print(
        f"  * Delta=2^{L}: coal={coal}/500 (D==0:{dt0_coal}/{coal}) | pre_unc(n={len(pa)}): med log2|a-b|={np.median(np.log2(pa)):.2f}, "
        f"med log2(|diff|/scale)={np.median(pn):.3f}"
    )
    print(
        f"    -> post_unc(n={len(qa)}): |a_t-b_t| q10/q25/med/q75/q90 = {qs.round(1).tolist()}, "
        f"<=16: {100*f16:.2f}%, <=64: {100*f64:.2f}%, med log2|diff|={np.median(np.log2(qa)):.2f}"
    )


# =============================================================================
# [FP3] UNBOUNDED m = 37 [21..31], m = 38 [5..21], & DR [51..59](<=250), [21..29](<=500)
# =============================================================================
print("\n[FP3] UNBOUNDED m = 37 [21..31], m = 38 [5..21], & EXACT DR [51..59](<=250), [21..29](<=500)")


def bmin_exact(a, m_target, k, is_p):
    p2 = 1 << k
    r = (Decimal(k) * ln2 / Decimal(m_target)).exp()
    b = max(1, int(Decimal(1) / ((r - Decimal(a)) if is_p else (Decimal(a) - r))) - 1)
    if is_p:
        while (a * b + 1) ** m_target >= p2 * (b ** m_target):
            b += 1
    else:
        while (a * b - 1) ** m_target <= p2 * (b ** m_target):
            b += 1
    return b


def unbounded_m_sweep(a_list, m_target):
    prim, sub, fixed1 = [], [], []
    max_b = (0, "")
    bgt1 = 0
    for a in a_list:
        pa = a ** m_target
        k0 = pa.bit_length()
        for is_p, k in ((True, k0), (False, k0 - 1)):
            sgn = 1 if is_p else -1
            b = bmin_exact(a, m_target, k, is_p)
            lbl = f"{a}x+1" if is_p else f"{a}x-1"
            if b > max_b[0]:
                max_b = (b, f"{lbl} (K={k})")
            if b > 1:
                bgt1 += 1
            for x0 in range(1, b, 2):
                cur, seen, tv, ok = x0, [], 0, True
                for _ in range(m_target):
                    seen.append(cur)
                    y = a * cur + sgn
                    if y <= 0:
                        ok = False
                        break
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if ok and cur == x0 and tv == k and x0 == min(seen):
                    us = len(set(seen))
                    if us == 1:
                        fixed1.append(lbl)
                    elif us == m_target:
                        prim.append((lbl, tuple(seen)))
                    else:
                        sub.append((lbl, us, tuple(seen[:us])))
    return max_b, bgt1, prim, sub, fixed1


mb37, bg37, p37, s37, f37 = unbounded_m_sweep(range(21, 32, 2), 37)
mb38, bg38, p38, s38, f38 = unbounded_m_sweep(range(5, 22, 2), 38)
assert p37 == [] and s37 == [] and f37 == [] and p38 == [] and s38 == [] and f38 == []
print(f"  * m=37 [21..31] (6 moduli -> [5..31] closure!): max_B_min={mb37}, B>1={bg37}, 0 primitive 37-cycles (sub=[], 0 {{1}})")
print(f"  * m=38 [5..21]  (9 moduli = 18 signs):       max_B_min={mb38}, B>1={bg38}, 0 primitive 38-cycles (sub=[], 0 {{1}})")


def ctz64_vec(arr):
    v = np.zeros(len(arr), dtype=np.int32)
    rem = arr.copy()
    for _ in range(17):
        ev = (rem & np.uint64(1)) == 0
        if not np.any(ev):
            break
        v[ev] += 1
        rem[ev] >>= np.uint64(1)
    still = (rem & np.uint64(1)) == 0
    if np.any(still):
        v[still] = 64
    return v


def build_ax_sieve(a, sgn, max_K_sieve):
    s_dict = {}
    cur_s = np.array([1], dtype=np.uint64)
    au = np.uint64(a)
    for K in range(1, max_K_sieve + 1):
        M = np.uint64(1 << K)
        cands = cur_s if K == 1 else np.concatenate([cur_s, cur_s + (M >> np.uint64(1))])
        N = len(cands)
        c = np.full(N, M, dtype=np.uint64)
        d = cands.copy()
        r = cands.copy()
        keep = np.ones(N, dtype=bool)
        idx = np.arange(N)
        while len(idx) > 0:
            yc = au * c[idx]
            yd = (au * d[idx] + np.uint64(1)) if sgn > 0 else (au * d[idx] - np.uint64(1))
            while True:
                be = ((yc & np.uint64(1)) == 0) & ((yd & np.uint64(1)) == 0)
                if not np.any(be):
                    break
                yc[be] >>= np.uint64(1)
                yd[be] >>= np.uint64(1)
            st = (yc & np.uint64(1)) == 0
            if not np.any(st):
                break
            idx_s = idx[st]
            yc_s, yd_s = yc[st], yd[st]
            c[idx_s], d[idx_s] = yc_s, yd_s
            dr = (yc_s < M) & ((yc_s + yd_s) < (M + r[idx_s]))
            if np.any(dr):
                keep[idx_s[dr]] = False
                idx = idx_s[~dr]
            else:
                idx = idx_s
        cur_s = cands[keep]
        s_dict[K] = cur_s
    return s_dict


def build_ax_tables(a, sgn, B_MAC, max_stp):
    N_MAC = 1 << B_MAC
    tab_s = np.zeros(N_MAC, dtype=np.int32)
    tab_tv = np.zeros(N_MAC, dtype=np.int32)
    tab_coef = np.ones(N_MAC, dtype=np.uint64)
    tab_add = np.zeros(N_MAC, dtype=np.uint64)
    t1_s = np.zeros(N_MAC, dtype=np.int32)
    t1_tv = np.zeros(N_MAC, dtype=np.int32)
    t1_coef = np.ones(N_MAC, dtype=np.uint64)
    t1_add = np.zeros(N_MAC, dtype=np.uint64)

    odds = np.arange(1, N_MAC, 2, dtype=np.uint64)
    xc = odds.copy()
    tv = np.zeros(len(odds), dtype=np.int32)
    best_s = np.zeros(len(odds), dtype=np.int32)
    best_tv = np.zeros(len(odds), dtype=np.int32)
    best_xc = np.zeros(len(odds), dtype=np.uint64)
    alive = np.ones(len(odds), dtype=bool)
    au = np.uint64(a)

    for stp in range(1, max_stp + 1):
        idx_al = np.nonzero(alive)[0]
        if len(idx_al) == 0:
            break
        y = (au * xc[idx_al] + np.uint64(1)) if sgn > 0 else (au * xc[idx_al] - np.uint64(1))
        v = ctz64_vec(y)
        ntv = tv[idx_al] + v
        ok = ntv < B_MAC
        if not np.all(ok):
            alive[idx_al[~ok]] = False
        idx_ok = idx_al[ok]
        if len(idx_ok) == 0:
            break
        nx = y[ok] >> v[ok].astype(np.uint64)
        xc[idx_ok] = nx
        tv[idx_ok] = ntv[ok]
        best_s[idx_ok] = stp
        best_tv[idx_ok] = ntv[ok]
        best_xc[idx_ok] = nx
        if stp == 1:
            r_ok = odds[idx_ok]
            t1_s[r_ok] = 1
            t1_tv[r_ok] = ntv[ok]
            t1_coef[r_ok] = np.uint64(a) << (B_MAC - ntv[ok]).astype(np.uint64)
            t1_add[r_ok] = nx

    done_m = best_s > 0
    r_dm = odds[done_m]
    p_a = np.array([a ** int(s) for s in range(max_stp + 1)], dtype=np.uint64)
    tab_s[r_dm] = best_s[done_m]
    tab_tv[r_dm] = best_tv[done_m]
    tab_coef[r_dm] = p_a[best_s[done_m]] << (B_MAC - best_tv[done_m]).astype(np.uint64)
    tab_add[r_dm] = best_xc[done_m]
    max_coef = int(np.max(tab_coef))
    return B_MAC, N_MAC - 1, tab_s, tab_tv, tab_coef, tab_add, t1_s, t1_tv, t1_coef, t1_add, max_stp, max_coef


def run_ax_single_pass(a, xs_all, targets, sgn, tables, BASE, CH=16384):
    if len(xs_all) == 0 or not targets:
        return []
    B_MAC, BMASK, tab_s, tab_tv, tab_coef, tab_add, t1_s, t1_tv, t1_coef, t1_add, max_stp, max_coef = tables
    assert (1 << BASE) * max_coef < (1 << 64)
    MASK = np.uint64((1 << BASE) - 1)
    MASK_INT = (1 << BASE) - 1
    SH = np.uint64(BASE - B_MAC)
    BM64 = np.uint64(B_MAC)
    BMASK64 = np.uint64(BMASK)
    BASE64 = np.uint64(BASE)
    k_arr = np.array([t[0] for t in targets] + [10 ** 9], dtype=np.int32)
    K_arr = np.array([t[1] for t in targets] + [0], dtype=np.int32)
    B_arr = np.array([t[2] for t in targets] + [0], dtype=np.uint64)
    M_tgt = len(targets)
    py_cands = []
    for st_i in range(0, len(xs_all), CH):
        xs_arr = xs_all[st_i : st_i + CH]
        N = len(xs_arr)
        tgt_idx = np.zeros(N, dtype=np.int32)
        while True:
            skip = (tgt_idx < M_tgt) & (xs_arr >= B_arr[tgt_idx])
            if not np.any(skip):
                break
            tgt_idx[skip] += 1
        keep0 = tgt_idx < M_tgt
        if not np.any(keep0):
            continue
        xs_arr = xs_arr[keep0]
        tgt_idx = tgt_idx[keep0]
        N = len(xs_arr)
        x_lo = int(xs_arr[0])
        max_K_tv = max(t[1] for t in targets if t[2] > x_lo)
        MAX_BITS = max_K_tv + 24
        max_L = (MAX_BITS + BASE - 1) // BASE + 1
        X = np.zeros((max_L + 1, N), dtype=np.uint64)
        X[0] = xs_arr
        X0 = xs_arr.copy()
        steps = np.zeros(N, dtype=np.int32)
        tv = np.zeros(N, dtype=np.int32)
        act_L = 1
        while N > 0:
            nxt_k = k_arr[tgt_idx]
            rem = nxt_k - steps
            r = X[0] & BMASK64
            use_m = rem >= max_stp
            s = np.where(use_m, tab_s[r], t1_s[r])
            dt = np.where(use_m, tab_tv[r], t1_tv[r])
            bad = s == 0
            bad_fixes = []
            if np.any(bad):
                for idx_b in np.nonzero(bad)[0]:
                    val = 0
                    for j in range(act_L - 1, -1, -1):
                        val = (val << BASE) | int(X[j, idx_b])
                    y = a * val + sgn
                    v = (y & -y).bit_length() - 1
                    bad_fixes.append((idx_b, v, y >> v))
                s[bad] = 0
                dt[bad] = 0
            coef = np.where(use_m, tab_coef[r], t1_coef[r])
            add = np.where(use_m, tab_add[r], t1_add[r])
            if bad_fixes:
                coef[bad] = 0
                add[bad] = 0
            need_L = min(act_L, int(MAX_BITS - np.min(tv)) // BASE + 1)
            prod = ((X[:need_L] >> BM64) | ((X[1 : need_L + 1] & BMASK64) << SH)) * coef[None, :]
            carry = add
            for j in range(need_L):
                p = prod[j] + carry
                X[j] = p & MASK
                carry = p >> BASE64
            if need_L == act_L and np.any(carry) and act_L < max_L:
                X[act_L] = carry & MASK
                act_L += 1
            for idx_b, v, val in bad_fixes:
                tmp = val
                X[:, idx_b] = 0
                for j in range(max_L):
                    X[j, idx_b] = tmp & MASK_INT
                    tmp >>= BASE
                    if tmp == 0:
                        break
                if val.bit_length() > act_L * BASE and act_L < max_L:
                    act_L = min(max_L, (val.bit_length() + BASE - 1) // BASE)
                steps[idx_b] += 1
                tv[idx_b] += v
            steps += s
            tv += dt
            fin = steps == nxt_k
            if np.any(fin):
                cand = ((X[0, fin] & np.uint64(0xFFFFFF)) == (X0[fin] & np.uint64(0xFFFFFF))) & (tv[fin] == K_arr[tgt_idx[fin]])
                if np.any(cand):
                    for x0_h, k_h, K_h in zip(X0[fin][cand], nxt_k[fin][cand], K_arr[tgt_idx[fin]][cand]):
                        py_cands.append((int(x0_h), int(k_h), int(K_h)))
                tgt_idx[fin] += 1
                while True:
                    sk = (tgt_idx < M_tgt) & (X0 >= B_arr[tgt_idx])
                    if not np.any(sk):
                        break
                    tgt_idx[sk] += 1
                kp = (tgt_idx < M_tgt) & (tv <= max_K_tv)
                if not np.all(kp):
                    X, X0, steps, tv, tgt_idx = X[:, kp], X0[kp], steps[kp], tv[kp], tgt_idx[kp]
                    N = len(X0)
            elif not np.all(tv <= max_K_tv):
                kp = tv <= max_K_tv
                X, X0, steps, tv, tgt_idx = X[:, kp], X0[kp], steps[kp], tv[kp], tgt_idx[kp]
                N = len(X0)

    hits = []
    for x0, k, K_ex in py_cands:
        cur, tv_c, seen = x0, 0, []
        for _ in range(k):
            seen.append(cur)
            y = a * cur + sgn
            v = (y & -y).bit_length() - 1
            tv_c += v
            cur = y >> v
        if cur == x0 and tv_c == K_ex and x0 == min(seen):
            hits.append((k, tuple(seen)))
    return hits


def odd_prime_factors(n):
    pfs, d, rem = [], 3, n
    while d * d <= rem:
        if rem % d == 0:
            pfs.append(d)
            while rem % d == 0:
                rem //= d
        d += 2
    if rem > 1:
        pfs.append(rem)
    return pfs


def check_dr_fast(a_val, k_lim, B_MAC, max_stp, BASE, CH=16384):
    pa = 1
    rp, rm = [], []
    for k in range(1, k_lim + 1):
        pa *= a_val
        k0 = pa.bit_length()
        p20, p21 = 1 << k0, 1 << (k0 - 1)
        r0_f = math.exp(k0 * log2_f / k)
        b0 = 1
        if r0_f <= a_val + 1.001:
            b0 = max(1, int(1.0 / (r0_f - a_val)))
            if r0_f - a_val < 1e-4 or abs(k * math.log(a_val + 1.0 / b0) - k0 * log2_f) < 1e-6 or abs(k * math.log(a_val + 1.0 / max(1, b0 - 1)) - k0 * log2_f) < 1e-6:
                r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
                b0 = max(1, int(Decimal(1) / (r0 - a_val)) - 1)
                while (a_val * b0 + 1) ** k >= p20 * (b0 ** k):
                    b0 += 1
            else:
                if b0 == 1 and k * math.log(a_val + 1.0) >= k0 * log2_f:
                    b0 = 2
                elif k * math.log(a_val + 1.0 / b0) >= k0 * log2_f:
                    b0 += 1
        rp.append((k, k0, b0))
        r1_f = math.exp((k0 - 1) * log2_f / k)
        b1 = 1
        if r1_f >= a_val - 1.001:
            b1 = max(1, int(1.0 / (a_val - r1_f)))
            if a_val - r1_f < 1e-4 or abs(k * math.log(a_val - 1.0 / b1) - (k0 - 1) * log2_f) < 1e-6 or abs(k * math.log(a_val - 1.0 / max(1, b1 - 1)) - (k0 - 1) * log2_f) < 1e-6:
                r1 = (Decimal(k0 - 1) * ln2 / Decimal(k)).exp()
                b1 = max(1, int(Decimal(1) / (a_val - r1)) - 1)
                while b1 == 1 or (a_val * b1 - 1) ** k <= p21 * (b1 ** k):
                    if b1 == 1 and (a_val - 1) ** k > p21:
                        break
                    b1 += 1
            else:
                if b1 == 1 and k * math.log(a_val - 1.0) <= (k0 - 1) * log2_f:
                    b1 = 2
                elif k * math.log(a_val - 1.0 / b1) <= (k0 - 1) * log2_f:
                    b1 += 1
        rm.append((k, k0 - 1, b1))

    res = {}
    M10, M14, M_SIEVE = 1 << 10, 1 << 14, 1 << 16
    pfs = odd_prime_factors(a_val)
    for sgn, tbl, lbl in ((+1, rp, f"{a_val}x+1"), (-1, rm, f"{a_val}x-1")):
        pk = max(tbl, key=lambda t: t[2])
        bmax = pk[2]
        sdict_a = build_ax_sieve(a_val, sgn, 16)
        tab_a = build_ax_tables(a_val, sgn, B_MAC, max_stp)
        cycs = []
        for lo_bnd, hi_bnd in ((M14, bmax), (M10, min(bmax, M14))):
            if lo_bnd >= hi_bnd:
                continue
            tgts = sorted([(k, K, b) for k, K, b in tbl if b > lo_bnd])
            if not tgts:
                continue
            qs = np.arange(lo_bnd // M_SIEVE, (hi_bnd - 1) // M_SIEVE + 1, dtype=np.uint64) * np.uint64(M_SIEVE)
            xs = (qs[:, None] + sdict_a[16][None, :]).ravel()
            mask = (xs >= lo_bnd) & (xs < hi_bnd)
            for pf in pfs:
                mask &= (xs % np.uint64(pf)) != 0
            cycs.extend(run_ax_single_pass(a_val, xs[mask], tgts, sgn, tab_a, BASE, CH=CH))
        stbl = sorted([(b, k) for k, _, b in tbl if b > 1])
        act = {k for _, k in stbl}
        idx = 0
        mk = max(act) if act else 0
        for x0 in range(1, min(bmax, M10), 2):
            while idx < len(stbl) and stbl[idx][0] <= x0:
                act.remove(stbl[idx][1])
                idx += 1
                mk = max(act) if act else 0
            cur = x0
            for st in range(1, mk + 1):
                y = a_val * cur + sgn
                cur = y >> ((y & -y).bit_length() - 1)
                if cur < x0:
                    break
                if cur == x0:
                    if st in act:
                        c2, seen = x0, []
                        for _ in range(st):
                            seen.append(c2)
                            y2 = a_val * c2 + sgn
                            c2 = y2 >> ((y2 & -y2).bit_length() - 1)
                        if len(set(seen)) == st and x0 == min(seen):
                            cycs.append((st, tuple(seen)))
                    break
        cycs.sort()
        res[lbl] = (bmax, pk[0], pk[1], cycs)
    return res


for a_val in (51, 53, 55, 57, 59):
    dr = check_dr_fast(a_val, 250, 14, 3, 34)
    for cs_t in dr.values():
        assert cs_t[3] == []
    print(
        f"  * DR ({a_val}x+-1 <=250): {a_val}x+1 B_max={dr[f'{a_val}x+1'][0]:,d}(k={dr[f'{a_val}x+1'][1]},K={dr[f'{a_val}x+1'][2]}) EMPTY; "
        f"{a_val}x-1 B_max={dr[f'{a_val}x-1'][0]:,d}(k={dr[f'{a_val}x-1'][1]},K={dr[f'{a_val}x-1'][2]}) EMPTY"
    )

for a_val, max_s, bs in ((21, 4, 34), (23, 4, 34), (25, 4, 34), (27, 4, 34), (29, 3, 36)):
    dr = check_dr_fast(a_val, 500, 14, max_s, bs)
    for cs_t in dr.values():
        assert cs_t[3] == []
    print(
        f"  * DR ({a_val}x+-1 <=500): {a_val}x+1 B_max={dr[f'{a_val}x+1'][0]:,d}(k={dr[f'{a_val}x+1'][1]},K={dr[f'{a_val}x+1'][2]}) EMPTY; "
        f"{a_val}x-1 B_max={dr[f'{a_val}x-1'][0]:,d}(k={dr[f'{a_val}x-1'][1]},K={dr[f'{a_val}x-1'][2]}) EMPTY"
    )


# =============================================================================
# [FP4] COMPLETE m = 10 CENSUS [3..1,501] & ROUTE-C [6,003..6,501]
# =============================================================================
print("\n[FP4] COMPLETE m = 10 CENSUS [3..1,501] (1,500 SIGNS) & ROUTE-C [6,003..6,501] (1,500 CASES)")

prim10, sub10, fixed1_10 = [], [], []
bgt1_10 = 0
max_b10 = (0, "")
for a in range(3, 1502, 2):
    pa = a ** 10
    k0 = pa.bit_length()
    for is_p, k in ((True, k0), (False, k0 - 1)):
        sgn = 1 if is_p else -1
        p2 = 1 << k
        rf = math.exp(k * log2_f / 10)
        if is_p:
            if rf - a > 1.01:
                b = 1
            else:
                b = max(1, int(1.0 / (rf - a)) - 1) if rf > a else 1
                while (a * b + 1) ** 10 >= p2 * (b ** 10):
                    b += 1
                assert b == 1 or (a * (b - 1) + 1) ** 10 >= p2 * ((b - 1) ** 10)
        else:
            if a - rf > 1.01:
                b = 1
            else:
                b = max(1, int(1.0 / (a - rf)) - 1) if a > rf else 1
                while (a * b - 1) ** 10 <= p2 * (b ** 10):
                    b += 1
                assert b == 1 or (a * (b - 1) - 1) ** 10 <= p2 * ((b - 1) ** 10)
        lbl = f"{a}x+1" if is_p else f"{a}x-1"
        if b > max_b10[0]:
            max_b10 = (b, f"{lbl} (K={k})")
        if b > 1:
            bgt1_10 += 1
        for x0 in range(1, b, 2):
            cur, seen, tv, ok = x0, [], 0, True
            for _ in range(10):
                seen.append(cur)
                y = a * cur + sgn
                if y <= 0:
                    ok = False
                    break
                v = (y & -y).bit_length() - 1
                tv += v
                cur = y >> v
            if ok and cur == x0 and tv == k and x0 == min(seen):
                us = len(set(seen))
                if us == 1:
                    fixed1_10.append(lbl)
                elif us == 10:
                    prim10.append((lbl, k, tuple(seen)))
                else:
                    sub10.append((lbl, k, us, tuple(seen[:us])))

x1_10 = []
for a in range(3, 1502, 2):
    for sgn, lbl in ((1, f"{a}x+1"), (-1, f"{a}x-1")):
        cur, seen, tv = 1, [], 0
        for _ in range(10):
            seen.append(cur)
            y = a * cur + sgn
            v = (y & -y).bit_length() - 1
            tv += v
            cur = y >> v
        if cur == 1 and len(set(seen)) > 1:
            x1_10.append((lbl, tv, len(set(seen)), tuple(seen[: len(set(seen))])))

assert prim10 == [] and x1_10 == [("5x+1", 25, 2, (1, 3))]
assert sub10 == [("3x-1", 15, 2, (5, 7)), ("181x+1", 75, 2, (27, 611)), ("181x+1", 75, 2, (35, 99))]
print(f"  * m=10 [3..1,501] (750 moduli = 1,500 signs): max_B_min={max_b10}, B>1={bgt1_10}/1,500, 0 primitive 10-cycles (sub=3, fixed1_k0={len(fixed1_10)}, x0=1 extra={x1_10})")


def cf_conv(alpha, lim=90):
    a_cf, x = [], alpha
    for _ in range(lim):
        ai = int(x)
        a_cf.append(ai)
        frac = x - ai
        if frac == 0:
            break
        x = Decimal(1) / frac
    p_cf = [a_cf[0], a_cf[0] * a_cf[1] + 1]
    q_cf = [1, a_cf[1]]
    for i in range(2, len(a_cf)):
        p_cf.append(a_cf[i] * p_cf[-1] + p_cf[-2])
        q_cf.append(a_cf[i] * q_cf[-1] + q_cf[-2])
    return a_cf, p_cf, q_cf


def is_prime(n):
    return n > 1 and all(n % d != 0 for d in range(2, int(n ** 0.5) + 1))


over_s55, ones, non1, top_q = [], [], [], []
new_p = comp_max_pf = max_Ksm = max_br = max_e = max_st = 0
max_T = (0, "")
for a in range(6003, 6502, 2):
    Ba = a.bit_length()
    Ea = 40 + 3 * Ba
    k0 = (1 << Ea) - 1
    assert Ba == 13 and Ea == 79
    if is_prime(a):
        new_p += 1
    else:
        for d in range(3, a, 2):
            if a % d == 0 and is_prime(d):
                comp_max_pf = max(comp_max_pf, d)
    loga_d = Decimal(a).ln()
    alpha = loga_d / ln2
    La = int(loga_d * SCALE55) - 200
    Ua = int(loga_d * SCALE55) + 200
    a_cf, p_cf, q_cf = cf_conv(alpha)
    cands_gap = []
    for n in range(1, len(p_cf) - 1):
        pL, qL, pR, qR = (p_cf[n - 1], q_cf[n - 1], p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], p_cf[n - 1], q_cf[n - 1])
        if pL * U2_55 < qL * La and qR * Ua < pR * L2_55:
            cands_gap.append((pL, qL, pR, qR, qL * La - pL * U2_55, pR * L2_55 - qR * Ua))
        cs = set(range(1, min(a_cf[n + 1], 16)))
        pw = 16
        while pw < a_cf[n + 1]:
            cs.add(pw)
            pw *= 2
        if a_cf[n + 1] > 1:
            cs.add(a_cf[n + 1] - 1)
        for c in sorted(cs):
            ps = p_cf[n - 1] + c * p_cf[n]
            qs = q_cf[n - 1] + c * q_cf[n]
            pL, qL, pR, qR = (ps, qs, p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], ps, qs)
            if pL * U2_55 < qL * La and qR * Ua < pR * L2_55:
                cands_gap.append((pL, qL, pR, qR, qL * La - pL * U2_55, pR * L2_55 - qR * Ua))
        if q_cf[n] > 10 * k0:
            break
    ks_by_m = {}
    for m in (1, 2, 3):
        Dnum = math.ceil(float(sum(alpha ** j for j in range(m))) * 100.0)
        assert Dnum * (15000 * (Ba ** 2) * ((Ea + 1) ** 4) + 4) * 1000 < (1 << Ea) * 69314
        brs = []
        for pL, qL, pR, qR, gL_55, gR_55 in cands_gap:
            en = qL + qR - 1
            if en * 400 < Dnum:
                continue
            numL = m * qL * SCALE55
            numR = m * qR * SCALE55
            e1 = 4 * max(max(0, (numL // gL_55).bit_length() + 1), (numR // gR_55 + 1).bit_length() + 1)
            hi = min(en, (e1 * Dnum) // 400 + 2)
            def ok(lo):
                eL = math.ceil(4.0 * math.log(numL / (lo * gL_55)) / log2_f) if numL > (lo * gL_55) else 0
                eR = math.ceil(4.0 * math.log(1.0 + numR / (lo * gR_55)) / log2_f)
                return max(eL, eR) * Dnum <= 400 * lo
            if hi == en and not ok(en):
                continue
            lo = 1
            while lo < hi:
                mid = (lo + hi) // 2
                if ok(mid):
                    hi = mid
                else:
                    lo = mid + 1
            brs.append((lo, en, pL, qL, pR, qR, gL_55, gR_55))
        brs.sort(key=lambda b: (b[0], -b[1]))
        cur_end, best_st = -1, None
        for b in brs:
            if b[0] > cur_end + 1:
                best_st, cur_end = b[0], b[1]
            elif b[1] > cur_end:
                cur_end = b[1]
            if cur_end >= k0:
                break
        if cur_end < k0:
            over_s55.append((a, m))
        ks = best_st - 1
        ks_by_m[m] = ks
        max_Ksm = max(max_Ksm, ks)
        cur = ks + 1
        nch = qm = 0
        while cur <= k0:
            bb = max((b for b in brs if b[0] <= cur <= b[1]), key=lambda b: b[1])
            lo_b, en_b, pL, qL, pR, qR, gL_55, gR_55 = bb
            eL = max(0, ((m * qL * SCALE55) ** 4 // max(1, (lo_b * gL_55) ** 4)).bit_length())
            while (m * qL * SCALE55) ** 4 > (1 << eL) * (lo_b * gL_55) ** 4:
                eL += 1
            eR = 0
            while (lo_b * gR_55 + m * qR * SCALE55) ** 4 > (1 << eR) * (lo_b * gR_55) ** 4:
                eR += 1
            assert max(eL, eR) * Dnum <= 400 * lo_b and pR * qL == pL * qR + 1
            max_e = max(max_e, eL, eR)
            qm = max(qm, qL, qR)
            nch += 1
            cur = en_b + 1
        max_br = max(max_br, nch)
        if m == 1 and qm > 10 ** 26:
            top_q.append((qm, a))
    km = max(ks_by_m.values())
    alpha_120 = int(alpha * SCALE120)
    bgm, bgp, bkm, bkp = SCALE120, SCALE120, 1, 1
    pkm, pkp = [0] * (km + 1), [0] * (km + 1)
    for K in range(1, km + 1):
        gm_s = (K * alpha_120) & (SCALE120 - 1)
        gp_s = SCALE120 - gm_s
        if gm_s < bgm:
            bgm, bkm = gm_s, K
        if gp_s < bgp:
            bgp, bkp = gp_s, K
        pkm[K], pkp[K] = bkm, bkp
    for m in (1, 2, 3):
        ks = ks_by_m[m]
        Kp, Km = pkp[ks], pkm[ks]
        gp = (int(Decimal(Kp) * alpha) + 1) * ln2 - Decimal(Kp) * loga_d
        gm = Decimal(Km) * loga_d - int(Decimal(Km) * alpha) * ln2
        Tp = int(Decimal(m) / (Decimal(a - 2) * gp))
        Tm = int(Decimal(m) / (Decimal(a - 2) * gm))
        if max(Tp, Tm) > max_T[0]:
            max_T = (max(Tp, Tm), f"{a}x{'+' if Tp >= Tm else '-'}1 (m={m})")
        for ip, Tmax in ((True, Tp), (False, Tm)):
            sgn = 1 if ip else -1
            for x0 in range(1, Tmax + 1, 2):
                if a % 3 == 0 and x0 % 3 == 0:
                    continue
                cur, dl, st, ok = x0, m, 0, False
                while st < 200:
                    st += 1
                    y = a * cur + sgn
                    v = (y & -y).bit_length() - 1
                    nxt = y >> v
                    if nxt < x0:
                        ok = True
                        break
                    if nxt == x0:
                        if x0 == 1:
                            ones.append((a, sgn, m))
                        else:
                            non1.append((a, sgn, m, x0))
                        ok = True
                        break
                    if v >= 2:
                        if dl <= 1:
                            ok = True
                            break
                        dl -= 1
                    cur = nxt
                assert ok
                max_st = max(max_st, st)

top_q.sort(reverse=True)
assert over_s55 == [] and non1 == [] and ones == []
print(f"  * Route-C [6,003..6,501] (250 moduli = 1,500 cases -> [3..6,501] 19,500 CASES!): 0/1,500 cycles (EMPTY!), 0/750 > SCALE55")
print(
    f"    - max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {250-new_p} comp (max_pf={comp_max_pf}); "
    f"max K_sm={max_Ksm}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
)
print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:6]]}")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FP ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
