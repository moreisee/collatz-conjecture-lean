#!/usr/bin/env python3
"""
Report FJ (Phase 20):
  [FJ1] Empirical Prime-Modulus Mixing Rate |lam_2(P_p)|^{2t} Inside Conditioned S_{25}
        (p in {5, 7, 11}, CRT x_0 == 1 mod 385, MC 3,000 x 1,000-bit).
  [FJ2] Unbounded m = 31 [21..31] ([5..31] closure), m = 32 [5..19],
        & Exact Finite-Orbit Direct-Return 7x +- 1 (<= 1,500) and 11x +- 1 (<= 1,000).
  [FJ3] 900,000-Sign Milestone [800,003..900,001] (50,000 Moduli, 100,000 Signs, m <= 5).
  [FJ4] Complete Route-C [3,503..4,001] (250 Moduli = 1,500 Cases Closing [3..4,001] = 12,000 Cases!).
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

print("=" * 102)
print("REPORT FJ: S_25 PRIME MIXING p={5,7,11}, m=31/32 & DR 7x<=1500/11x<=1000, 900K SIGNS, & [3503..4001]")
print("=" * 102)


# =============================================================================
# [FJ1] PRIME-MODULUS MIXING |lam_2(P_p)|^{2t} INSIDE S_{25} (MC 3,000 x 1,000-bit)
# =============================================================================
print("\n[FJ1] EMPIRICAL PRIME MIXING |lam_2(P_p)|^{2t} INSIDE S_{25} (p in {5,7,11}, CRT x_0==1 mod 385, n=3,000)")


def syr_lam2(p):
    Q0 = np.zeros((p, p), dtype=float)
    Q0[0, 0] = 1.0
    vis = [False] * p
    vis[0] = True
    for s in range(1, p):
        if not vis[s]:
            orb, c = [], s
            while not vis[c]:
                vis[c] = True
                orb.append(c)
                c = (2 * c) % p
            L = len(orb)
            row0 = np.zeros(L)
            for k in range(1, L + 1):
                if k < L:
                    row0[k % L] = (2.0 ** (-(L - k))) / (1.0 - 2.0 ** (-L))
                else:
                    row0[0] = (2.0 ** (-L)) / (1.0 - 2.0 ** (-L))
            oa = np.array(orb)
            for i in range(L):
                for j in range(L):
                    Q0[oa[i], oa[j]] = row0[(j - i) % L]
    evs = np.sort(np.abs(np.linalg.eigvals(Q0[(3 * np.arange(p) + 1) % p, :])))[::-1]
    return float(evs[1])


lam2_th = {p: syr_lam2(p) for p in (5, 7, 11)}

K_SIM = 24
M_SIM = 1 << K_SIM
x0_sim = np.arange(M_SIM + 1, 2 * M_SIM, 2, dtype=np.uint64)
cur_sim = (3 * x0_sim + 1) >> np.uint64(1)
keep = cur_sim >= x0_sim
cur_sim, x0_sim = cur_sim[keep], x0_sim[keep]
for s in range(2, K_SIM + 1):
    odd = (cur_sim & np.uint64(1)) == 1
    cur_sim = np.where(odd, (3 * cur_sim + 1) >> np.uint64(1), cur_sim >> np.uint64(1))
    keep = cur_sim >= x0_sim
    cur_sim, x0_sim = cur_sim[keep], x0_sim[keep]
res24 = (x0_sim & np.uint64(M_SIM - 1)).tolist()

MODP = 5 * 7 * 11
inv2p25 = pow(1 << 25, -1, MODP)
rng = random.Random(20261204)
chosen = rng.sample(range(2 * len(res24)), 3000)

cnt_syr = {p: np.zeros((11, p), dtype=float) for p in (5, 7, 11)}
cnt_cmp = {p: np.zeros((21, p), dtype=float) for p in (5, 7, 11)}

for ix in chosen:
    r25 = int(res24[ix >> 1]) + ((ix & 1) << 24)
    upper = rng.getrandbits(974) | (1 << 974)
    x_raw = (upper << 25) | r25
    delta = ((1 - x_raw) * inv2p25) % MODP
    x0 = x_raw + (delta << 25)
    cur = x0
    for p in (5, 7, 11):
        cnt_syr[p][0, cur % p] += 1
    for t in range(1, 11):
        y = 3 * cur + 1
        cur = y >> ((y & -y).bit_length() - 1)
        for p in (5, 7, 11):
            cnt_syr[p][t, cur % p] += 1
    cur = x0
    for p in (5, 7, 11):
        cnt_cmp[p][0, cur % p] += 1
    for t in range(1, 21):
        cur = ((3 * cur + 1) >> 1) if (cur & 1) else (cur >> 1)
        for p in (5, 7, 11):
            cnt_cmp[p][t, cur % p] += 1


def dkl_tv_arr(cnts, p):
    prob = cnts / 3000.0
    unif = 1.0 / p
    pnz = prob[prob > 0]
    dkl = float(np.sum(pnz * np.log(pnz / unif)))
    tv = float(0.5 * np.sum(np.abs(prob - unif)))
    return dkl, tv


syr_res = {p: {t: dkl_tv_arr(cnt_syr[p][t], p) for t in range(1, 11)} for p in (5, 7, 11)}
cmp_res = {p: {t: dkl_tv_arr(cnt_cmp[p][t], p) for t in (4, 8, 12, 16, 20)} for p in (5, 7, 11)}

assert syr_res[7][7][0] < syr_res[5][7][0]
assert cmp_res[7][16][0] < cmp_res[11][16][0] < cmp_res[5][16][0]
for p in (5, 7, 11):
    l2 = lam2_th[p]
    r4_7 = (syr_res[p][7][0] / syr_res[p][4][0]) ** (1.0 / 3.0)
    print(
        f"  * Syr p={p:2d} (|lam2|={l2:.5f}, |lam2|^2={l2**2:.4f}): "
        + " -> ".join(f"t={t}:{syr_res[p][t][0]:.5f}" for t in (4, 5, 6, 7))
        + f" (emp rate {r4_7:.4f}, TV@7={syr_res[p][7][1]:.4f})"
    )
print(
    "  * Compressed T^t inside S_25 D_KL (ordering p=7 < p=11 << p=5): "
    + " | ".join(
        f"p={p}: t8={cmp_res[p][8][0]:.5f}, t12={cmp_res[p][12][0]:.5f}, t16={cmp_res[p][16][0]:.5f} (TV={cmp_res[p][16][1]:.4f})"
        for p in (7, 11, 5)
    )
)


# =============================================================================
# [FJ2] m=31 [21..31], m=32 [5..19], & DR 7x+-1 (<=1,500), 11x+-1 (<=1,000)
# =============================================================================
print("\n[FJ2] UNBOUNDED m = 31 [21..31], m = 32 [5..19], & EXACT DR 7x +- 1 (<=1,500), 11x +- 1 (<=1,000)")


def unbounded_m_sweep(a_list, m_target):
    prim, sub, fixed1 = [], [], []
    max_b = (0, "")
    bgt1 = 0
    for a in a_list:
        pa = a ** m_target
        k0 = pa.bit_length()
        for is_p, k in ((True, k0), (False, k0 - 1)):
            sgn = 1 if is_p else -1
            p2 = 1 << k
            r = (Decimal(k) * ln2 / Decimal(m_target)).exp()
            b = max(1, int(Decimal(1) / ((r - Decimal(a)) if is_p else (Decimal(a) - r))) - 1)
            if is_p:
                while (a * b + 1) ** m_target >= p2 * (b ** m_target):
                    b += 1
            else:
                while (a * b - 1) ** m_target <= p2 * (b ** m_target):
                    b += 1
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


mb31, bg31, p31, s31, f31 = unbounded_m_sweep(range(21, 32, 2), 31)
mb32, bg32, p32, s32, f32 = unbounded_m_sweep(range(5, 20, 2), 32)
assert p31 == [] and s31 == [] and f31 == [] and p32 == [] and s32 == [] and f32 == []
print(f"  * m=31 [21..31] (6 moduli, 12 signs -> [5..31] closure!): max_B_min={mb31}, B>1={bg31}, 0 primitive 31-cycles (sub=[], 0 {{1}})")
print(f"  * m=32 [5..19]  (8 moduli, 16 signs): max_B_min={mb32}, B>1={bg32}, 0 primitive 32-cycles (sub=[], 0 {{1}})")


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


def run_ax_single_pass(a, xs_all, targets, sgn, tables, BASE):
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
    CH = 16384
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


def check_dr_fast(a_val, k_lim, B_MAC, max_stp, BASE):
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
                while (a_val * b1 - 1) ** k <= p21 * (b1 ** k):
                    b1 += 1
            else:
                if b1 == 1 and k * math.log(a_val - 1.0) <= (k0 - 1) * log2_f:
                    b1 = 2
                elif k * math.log(a_val - 1.0 / b1) <= (k0 - 1) * log2_f:
                    b1 += 1
        rm.append((k, k0 - 1, b1))

    res = {}
    M10, M14, M_SIEVE = 1 << 10, 1 << 14, 1 << 16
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
            mask = (xs >= lo_bnd) & (xs < hi_bnd) & ((xs % np.uint64(a_val)) != 0)
            cycs.extend(run_ax_single_pass(a_val, xs[mask], tgts, sgn, tab_a, BASE))
        stbl = sorted([(b, k) for k, _, b in tbl if b > 1])
        act = {k for _, k in stbl}
        idx = 0
        mk = max(act)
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


dr7 = check_dr_fast(7, 1500, 14, 7, 35)
dr11 = check_dr_fast(11, 1000, 14, 6, 34)
assert dr7["7x+1"][3] == [(1, (1,))] and dr7["7x-1"][3] == []
assert dr11["11x+1"][3] == [] and dr11["11x-1"][3] == []
print(
    f"  * DR 7x+-1 (<=1,500):  7x+1 B_max={dr7['7x+1'][0]:,d}(k={dr7['7x+1'][1]},K={dr7['7x+1'][2]}) ONLY {{1}}; "
    f"7x-1 B_max={dr7['7x-1'][0]:,d}(k={dr7['7x-1'][1]},K={dr7['7x-1'][2]}) EMPTY!"
)
print(
    f"  * DR 11x+-1 (<=1,000): 11x+1 B_max={dr11['11x+1'][0]:,d}(k={dr11['11x+1'][1]},K={dr11['11x+1'][2]}) EMPTY; "
    f"11x-1 B_max={dr11['11x-1'][0]:,d}(k={dr11['11x-1'][1]},K={dr11['11x-1'][2]}) EMPTY!"
)


# =============================================================================
# [FJ3] 900,000-SIGN MILESTONE [800,003..900,001] (50,000 MODULI, 100,000 SIGNS)
# =============================================================================
print("\n[FJ3] 900,000-SIGN MILESTONE [800,003..900,001] (50,000 MODULI, 100,000 SIGNS, m <= 5)")
bgt1_900k, cycs_900k = [], []
for a in range(800003, 900002, 2):
    pa = 1
    for m in range(1, 6):
        pa *= a
        k0 = pa.bit_length()
        p20 = 1 << k0
        p21 = p20 >> 1
        if (a + 1) ** m >= p20:
            b = 2
            while (a * b + 1) ** m >= p20 * (b ** m):
                b += 1
            bgt1_900k.append((f"{a}x+1", m, k0, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur + 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == k0 and x0 == min(seen):
                    cycs_900k.append((f"{a}x+1", m, x0))
        if (a - 1) ** m <= p21:
            b = 2
            while (a * b - 1) ** m <= p21 * (b ** m):
                b += 1
            bgt1_900k.append((f"{a}x-1", m, k0 - 1, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur - 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == (k0 - 1) and x0 == min(seen):
                    cycs_900k.append((f"{a}x-1", m, x0))

assert cycs_900k == [] and len(bgt1_900k) == 2
print(f"  * [800,003..900,001]: B_min>1 ONLY at {bgt1_900k} -> ALL 100,000/100,000 EMPTY (ZERO cycles even {{1}}!),")
print("    CLOSING 450,000 ODD MODULI = 900,000 SIGNS [3..900,001]!!")


# =============================================================================
# [FJ4] COMPLETE ROUTE-C [3,503..4,001] (1,500 CASES CLOSING [3..4,001] = 12,000!)
# =============================================================================
print("\n[FJ4] ROUTE-C [3,503..4,001] (250 MODULI = 1,500 CASES -> CLOSES [3..4,001] = 12,000 CASES!)")


def cf_conv(alpha, steps=90):
    a_cf, x = [], alpha
    for _ in range(steps):
        ai = int(x)
        a_cf.append(ai)
        frac = x - ai
        if frac < Decimal("1e-50"):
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


SCALE120 = 1 << 120
k0_76 = (1 << 76) - 1


def run_route_c_block(blk_lo, blk_hi):
    max_Ksm = max_br = max_e = max_st_rc = new_p_rc = comp_max_pf = 0
    max_T_info = (0, "")
    top_q_rc, over_s55, fixed1_rc = [], [], []
    for a in range(blk_lo, blk_hi + 1, 2):
        assert a.bit_length() == 12
        if is_prime(a):
            new_p_rc += 1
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
            if q_cf[n] > 10 * k0_76:
                break

        ks_by_m = {}
        for m in (1, 2, 3):
            Dnum = math.ceil(float(sum(alpha ** j for j in range(m))) * 100.0)
            assert Dnum * (15000 * (12 ** 2) * (77 ** 4) + 4) * 1000 < (1 << 76) * 69314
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
                if cur_end >= k0_76:
                    break
            if cur_end < k0_76:
                over_s55.append((a, m))
            assert cur_end >= k0_76
            ks = best_st - 1
            ks_by_m[m] = ks
            max_Ksm = max(max_Ksm, ks)
            cur = ks + 1
            nch = qm = 0
            while cur <= k0_76:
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
                top_q_rc.append((qm, a))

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
            if max(Tp, Tm) > max_T_info[0]:
                sg_ch = "+" if Tp >= Tm else "-"
                max_T_info = (max(Tp, Tm), f"{a}x{sg_ch}1 (m={m})")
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
                        assert nxt != x0
                        if v >= 2:
                            if dl <= 1:
                                ok = True
                                break
                            dl -= 1
                        cur = nxt
                    assert ok
                    max_st_rc = max(max_st_rc, st)

    top_q_rc.sort(reverse=True)
    assert over_s55 == [] and fixed1_rc == []
    return new_p_rc, 125 - new_p_rc, comp_max_pf, max_Ksm, max_br, max_e, max_T_info, max_st_rc, top_q_rc


rc_a = run_route_c_block(3503, 3751)
rc_b = run_route_c_block(3753, 4001)
assert rc_a[:8] == (33, 92, 1249, 3180, 9, 675, (1039, "3579x+1 (m=3)"), 19)
assert rc_b[:8] == (29, 96, 1327, 2790, 7, 666, (198, "3893x+1 (m=3)"), 21)
for lbl, rc in (("[3,503..3,751]", rc_a), ("[3,753..4,001]", rc_b)):
    np_rc, nc_rc, pf_rc, ksm, mbr, me, mT, mst, tq = rc
    print(
        f"  * Route-C {lbl} (125 moduli = 750 cases, B=12 / E=76): ALL 750/750 EMPTY! 0/375 fail SCALE55 "
        f"(max_e={me}, max_q={tq[0][0]:.3e}@a={tq[0][1]}); {np_rc}p+{nc_rc}c (max_pf={pf_rc})"
    )
    print(
        f"    Budgets: max K_sm={ksm}, max brackets={mbr}, max T={mT[0]:,d} ({mT[1]}), max_st={mst}; "
        f"top q>1e26: {[(a, f'{q:.3e}') for q, a in tq]}"
    )

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FJ ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
