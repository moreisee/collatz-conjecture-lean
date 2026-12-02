#!/usr/bin/env python3
"""
Report FL:
  [FL1] Krasikov-Lagarias mod 3^M Backward Perron-Frobenius Kernel B_M(s)
        (M = 1, 2, 3; s = 1.0 vs s = 0.84) vs Forward pi_{3^M}, Rank-1 Nilpotency,
        & 500 x 10,000-Bit Full Syracuse Stopping CLT (B=19 Terras Block Engine).
  [FL2] Unbounded m = 33 [21..31] ([5..31] closure), m = 34 [5..19],
        & Exact Finite-Orbit Direct-Return 9x +- 1 (<=1,000), 15/17/19x +- 1 (<=500).
  [FL3] Complete m <= 6 Census Across [3..10,001] (5,000 Moduli = 10,000 Signs).
  [FL4] Route-C [4,253..4,501] & [4,503..4,751] (1,500 Cases, B = 13 / E = 79).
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
print("REPORT FL: KRASIKOV PF & 10k-BIT CLT, m=33/34 & DR 9..19, m<=6 [3..10001], & ROUTE-C [4253..4751]")
print("=" * 102)


# =============================================================================
# [FL1] KRASIKOV-LAGARIAS mod 3^M B_M(s) & 500 x 10,000-BIT FULL SYRACUSE CLT
# =============================================================================
print("\n[FL1] KRASIKOV-LAGARIAS mod 3^M BACKWARD PF KERNEL B_M(s) & 500 x 10,000-BIT SYRACUSE CLT")

pi9_exact = np.array([8, 16, 11, 4, 2, 22], dtype=np.float64) / 63.0
for M in (1, 2, 3):
    mod = 3 ** M
    res = [r for r in range(mod) if r % 3 != 0]
    idx = {r: i for i, r in enumerate(res)}
    K = len(res)
    P = np.zeros((K, K), dtype=np.float64)
    per = 2 * (3 ** (M - 1))
    denom = 1.0 - (2.0 ** (-per))
    for i, r in enumerate(res):
        num = (3 * r + 1) % mod
        for v in range(1, per + 1):
            y = (num * pow(2, -v, mod)) % mod
            P[i, idx[y]] += (2.0 ** (-v)) / denom
    evP, vecP = np.linalg.eig(P.T)
    pi_fwd = np.real(vecP[:, np.argmin(np.abs(evP - 1.0))])
    pi_fwd /= pi_fwd.sum()
    if M == 2:
        assert np.max(np.abs(pi_fwd - pi9_exact)) < 1e-13

    out_s = {}
    mod1 = 3 ** (M + 1)
    per1 = 2 * (3 ** M)
    for s in (1.0, 0.84):
        B = np.zeros((K, K), dtype=np.float64)
        den1 = 1.0 - (2.0 ** (-per1 * s))
        for j, y in enumerate(res):
            for c in range(3):
                yhat = y + c * mod
                for v in range(1, per1 + 1):
                    val = (pow(2, v, mod1) * yhat) % mod1
                    if val % 3 == 1 and val % 9 != 1:
                        x = ((val - 1) // 3) % mod
                        B[idx[x], j] += (1.0 / 3.0) * ((3.0 / (2.0 ** v)) ** s) / den1
        evR, vecR = np.linalg.eig(B)
        ordR = np.argsort(-np.abs(evR))
        lam1 = float(np.real(evR[ordR[0]]))
        vr = np.abs(np.real(vecR[:, ordR[0]]))
        vr /= vr.sum()
        evL, vecL = np.linalg.eig(B.T)
        ordL = np.argsort(-np.abs(evL))
        vl = np.abs(np.real(vecL[:, ordL[0]]))
        vl /= vl.sum()
        sv = np.linalg.svd(np.linalg.matrix_power(B, M), compute_uv=False)
        assert float(sv[1]) < 1e-13
        assert np.max(np.abs(vr - 1.0 / K)) < 1e-13
        theo_lam = (3.0 ** (s - 1.0)) / ((2.0 ** s) - 1.0)
        assert abs(lam1 - theo_lam) < 1e-12
        if s == 1.0:
            assert np.max(np.abs(vl - pi_fwd)) < 1e-13
        tv = 0.5 * float(np.sum(np.abs(vl - pi_fwd)))
        out_s[s] = (lam1, 3.0 * lam1, float(sv[1]), tv, vl)
    print(
        f"  * M={M} (mod {mod}, phi={K}): rank(B^M)==1 (sv2<={max(out_s[1.0][2], out_s[0.84][2]):.2e}); "
        f"s=1.0 lam={out_s[1.0][0]:.8f} (3*lam={out_s[1.0][1]:.8f}), |vL-pi|={out_s[1.0][3]:.2e}; "
        f"s=0.84 lam={out_s[0.84][0]:.8f} (3*lam={out_s[0.84][1]:.8f}), TV(vL,pi)={out_s[0.84][3]:.6f}"
    )
    if M == 2:
        print(f"    - M=2 pi_9 (exact): {np.round(pi_fwd, 6).tolist()} (== [8,16,11,4,2,22]/63)")
        print(f"    - M=2 vL(s=0.84):   {np.round(out_s[0.84][4], 6).tolist()} (vR == uniform 1/6)")

# Build B = 19 Terras block engine in NumPy for 500 x 10,000-bit trajectories
B_BLK = 19
M_BLK = 1 << B_BLK
MASK_BLK = M_BLK - 1
x_np = np.arange(M_BLK, dtype=np.uint32)
c_np = np.zeros(M_BLK, dtype=np.uint8)
for _ in range(B_BLK):
    odd = (x_np & 1).astype(bool)
    c_np += odd
    x_np[odd] = (3 * x_np[odd] + 1) >> 1
    ev = ~odd
    x_np[ev] >>= 1
p3 = [3 ** i for i in range(B_BLK + 1)]
muls_l = [p3[int(ci)] for ci in c_np.tolist()]
adds_l = x_np.tolist()
odds_l = c_np.tolist()


def run_syr_accelerated(x_start):
    x = x_start
    o = vh = 0
    lim50 = 1 << 50
    while x >= lim50:
        r = x & MASK_BLK
        o += odds_l[r]
        vh += B_BLK
        x = (x >> B_BLK) * muls_l[r] + adds_l[r]
    tz = (x & -x).bit_length() - 1
    if tz:
        x >>= tz
        vh += tz
    while x >= 10:
        o += 1
        y = 3 * x + 1
        v = (y & -y).bit_length() - 1
        vh += v
        x = y >> v
    return o, vh, x


# Sanity-check B=19 accelerated trajectories against exact naive Syracuse on 10 random 200-bit inputs
rng_chk = random.Random(777)
for _ in range(10):
    xs = (rng_chk.getrandbits(199) | (1 << 199)) | 1
    o1, vh1, ex1 = run_syr_accelerated(xs)
    x = xs
    o2 = vh2 = 0
    while x >= 10:
        o2 += 1
        y = 3 * x + 1
        v = (y & -y).bit_length() - 1
        vh2 += v
        x = y >> v
    assert (o1, vh1, ex1) == (o2, vh2, x)

rng = random.Random(20261206)
t_clt0 = time.perf_counter()
O_tot = np.zeros(500, dtype=np.float64)
V_tot = np.zeros(500, dtype=np.float64)
L_n = np.zeros(500, dtype=np.float64)
V_500 = np.zeros(500, dtype=np.float64)
for i in range(500):
    x0 = (rng.getrandbits(9999) | (1 << 9999)) | 1
    L_n[i] = 9999.0 + math.log2(float(x0 >> 9949) / (1 << 50))
    xv = x0
    v500 = 0
    for _ in range(500):
        y = 3 * xv + 1
        v = (y & -y).bit_length() - 1
        v500 += v
        xv = y >> v
    V_500[i] = v500
    o_rem, vh_rem, ex = run_syr_accelerated(xv)
    assert ex in (1, 3, 5, 7, 9)
    O_tot[i] = 500 + o_rem
    V_tot[i] = v500 + vh_rem
t_clt1 = time.perf_counter()

var_v500 = float(np.var(V_500 - 1000.0, ddof=1)) / 500.0
var_vtot = float(np.var(V_tot - 2.0 * O_tot, ddof=1)) / float(np.mean(O_tot))
mean_o = float(np.mean(O_tot))
std_o = float(np.std(O_tot, ddof=1))
ratio_o = float(np.mean(O_tot / L_n))
ratio_v = float(np.mean(V_tot / L_n))
theo_o = math.log(2.0) / math.log(4.0 / 3.0)
theo_v = 2.0 * theo_o
theo_std_o = math.sqrt(2.0 * mean_o) / (math.log(4.0 / 3.0) / math.log(2.0))
assert 1.7 < var_v500 < 2.6 and 1.7 < var_vtot < 2.5 and abs(ratio_o - theo_o) < 0.02
print(
    f"  * 500 x 10,000-bit FULL T_Syr->(<10) ({t_clt1-t_clt0:.2f}s sim): "
    f"Var(V_500-1000)/500={var_v500:.4f}, Var(V_tot-2*O_tot)/E[O_tot]={var_vtot:.4f} (theo=2.0)"
)
print(
    f"    - E[O_tot]={mean_o:.1f}, std(O_tot)={std_o:.2f} (CLT theo={theo_std_o:.2f}); "
    f"E[O_tot/log2 n]={ratio_o:.6f} vs ln2/ln(4/3)={theo_o:.6f} (half={theo_o/2:.6f}, E[V_tot/log2 n]={ratio_v:.6f} vs {theo_v:.6f})"
)


# =============================================================================
# [FL2] m = 33 [21..31], m = 34 [5..19], & DR 9x+-1 (<=1,000), 15/17/19x+-1 (<=500)
# =============================================================================
print("\n[FL2] UNBOUNDED m = 33 [21..31], m = 34 [5..19], & EXACT DR 9x+-1 (<=1,000), 15/17/19 (<=500)")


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


mb33, bg33, p33, s33, f33 = unbounded_m_sweep(range(21, 32, 2), 33)
mb34, bg34, p34, s34, f34 = unbounded_m_sweep(range(5, 20, 2), 34)
assert p33 == [] and s33 == [] and f33 == [] and p34 == [] and s34 == [] and f34 == []
print(f"  * m=33 [21..31] (6 moduli -> [5..31] closure!): max_B_min={mb33}, B>1={bg33}, 0 primitive 33-cycles (sub=[], 0 {{1}})")
print(f"  * m=34 [5..19]  (8 moduli = 16 signs):       max_B_min={mb34}, B>1={bg34}, 0 primitive 34-cycles (sub=[], 0 {{1}})")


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


def run_ax_single_pass(a, xs_all, targets, sgn, tables, BASE, CH=32768):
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


def check_dr_fast(a_val, k_lim, B_MAC, max_stp, BASE, CH=32768):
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


dr9 = check_dr_fast(9, 1000, 15, 7, 32, CH=32768)
dr15 = check_dr_fast(15, 500, 14, 5, 34, CH=16384)
dr17 = check_dr_fast(17, 500, 14, 4, 35, CH=16384)
dr19 = check_dr_fast(19, 500, 14, 4, 35, CH=16384)
assert dr9["9x+1"][3] == [] and dr9["9x-1"][3] == [(1, (1,))]
assert dr15["15x+1"][3] == [(1, (1,))] and dr15["15x-1"][3] == []
assert dr17["17x+1"][3] == [] and dr17["17x-1"][3] == [(1, (1,))]
assert dr19["19x+1"][3] == [] and dr19["19x-1"][3] == []
for dr_d, rng_s in ((dr9, "<=1,000"), (dr15, "<=500"), (dr17, "<=500"), (dr19, "<=500")):
    items = []
    for k_lbl, (bm, kk, KK, cs) in dr_d.items():
        tag = f"ONLY {{1}}" if cs == [(1, (1,))] else "EMPTY"
        items.append(f"{k_lbl} B_max={bm:,d}(k={kk},K={KK}) {tag}")
    print(f"  * DR ({rng_s}): " + "; ".join(items))


# =============================================================================
# [FL3] COMPLETE m <= 6 CENSUS ACROSS [3..10,001] (5,000 MODULI = 10,000 SIGNS!)
# =============================================================================
print("\n[FL3] COMPLETE m <= 6 CENSUS ACROSS [3..10,001] (5,000 MODULI = 10,000 SIGNS)")
res_m16 = {}
for m in range(1, 7):
    prim, sub, fixed1 = [], [], []
    bgt1 = 0
    max_b = (0, "")
    for a in range(3, 10002, 2):
        pa = a ** m
        k0 = pa.bit_length()
        for is_p, k in ((True, k0), (False, k0 - 1)):
            sgn = 1 if is_p else -1
            p2 = 1 << k
            rf = math.exp(k * log2_f / m)
            if is_p:
                if rf - a > 1.01:
                    b = 1
                else:
                    b = max(1, int(1.0 / (rf - a)) - 1) if rf > a else 1
                    while (a * b + 1) ** m >= p2 * (b ** m):
                        b += 1
                    assert b == 1 or (a * (b - 1) + 1) ** m >= p2 * ((b - 1) ** m)
            else:
                if a - rf > 1.01:
                    b = 1
                else:
                    b = max(1, int(1.0 / (a - rf)) - 1) if a > rf else 1
                    while (a * b - 1) ** m <= p2 * (b ** m):
                        b += 1
                    assert b == 1 or (a * (b - 1) - 1) ** m <= p2 * ((b - 1) ** m)
            lbl = f"{a}x+1" if is_p else f"{a}x-1"
            if b > max_b[0]:
                max_b = (b, f"{lbl} (K={k})")
            if b > 1:
                bgt1 += 1
            for x0 in range(1, b, 2):
                cur, seen, tv, ok = x0, [], 0, True
                for _ in range(m):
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
                    elif us == m:
                        prim.append((lbl, k, tuple(seen)))
                    else:
                        sub.append((lbl, k, us, tuple(seen[:us])))
    res_m16[m] = (max_b, bgt1, prim, sub, len(fixed1))

# Also exhaustively verify x_0 = 1 across ALL K for m = 6 across [3..10,001] (e.g. (1,3) at 5x+1 K=15 != k0)
x1_extras = []
for a in range(3, 10002, 2):
    for sgn, lbl in ((1, f"{a}x+1"), (-1, f"{a}x-1")):
        cur, seen, tv, ok = 1, [], 0, True
        for _ in range(6):
            seen.append(cur)
            y = a * cur + sgn
            v = (y & -y).bit_length() - 1
            tv += v
            cur = y >> v
        if cur == 1 and len(set(seen)) > 1:
            x1_extras.append((lbl, tv, len(set(seen)), tuple(seen[:len(set(seen))])))

assert res_m16[1][2] == [] and res_m16[4][2] == [] and res_m16[5][2] == [] and res_m16[6][2] == []
assert res_m16[2][2] == [("3x-1", 3, (5, 7)), ("5x+1", 5, (1, 3)), ("181x+1", 15, (27, 611)), ("181x+1", 15, (35, 99))]
assert res_m16[3][2] == [("5x+1", 7, (13, 33, 83)), ("5x+1", 7, (17, 43, 27))]
assert x1_extras == [("5x+1", 15, 2, (1, 3))]
for m in range(1, 7):
    mb, bg, pr, sb, f1 = res_m16[m]
    print(f"  * m={m}: max_B_min={mb}, B>1={bg}/10,000, prim={len(pr)} {pr}, sub={len(sb)}, fixed1_k0={f1}")
print(f"  * Explicit x_0=1 all-K check at m=6 across [3..10,001]: 0 primitive, 1 subcycle {x1_extras}")


# =============================================================================
# [FL4] ROUTE-C [4,253..4,501] & [4,503..4,751] (1,500 CASES, B = 13 / E = 79)
# =============================================================================
print("\n[FL4] ROUTE-C [4,253..4,501] & [4,503..4,751] (250 MODULI = 1,500 CASES, B = 13 / E = 79)")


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


def sweep_routec(a_lo, a_hi):
    over_s55, ones, non1, top_q = [], [], [], []
    new_p = comp_max_pf = max_Ksm = max_br = max_e = max_st = 0
    max_T = (0, "")
    for a in range(a_lo, a_hi + 1, 2):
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
                                ones.append((f"{a}x{'+' if ip else '-'}1", m))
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
    return over_s55, non1, ones, new_p, comp_max_pf, max_Ksm, max_br, max_e, max_T, max_st, top_q


rc1 = sweep_routec(4253, 4501)
rc2 = sweep_routec(4503, 4751)
assert rc1[0] == [] and rc1[1] == [] and rc1[2] == []
assert rc2[0] == [] and rc2[1] == [] and rc2[2] == []
for label, rc in (("[4,253..4,501]", rc1), ("[4,503..4,751]", rc2)):
    _, _, _, new_p, comp_max_pf, max_Ksm, max_br, max_e, max_T, max_st, top_q = rc
    print(f"  * Route-C {label} (125 moduli = 750 cases, ALL B=13/E=79): 0/750 cycles (750/750 EMPTY!), 0/375 > SCALE55")
    print(f"    - max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}; {new_p} new primes + {125-new_p} comp (max_pf={comp_max_pf})")
    print(f"    - max K_sm={max_Ksm}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}; top q: {[(a, f'{q:.3e}') for q, a in top_q[:5]]}")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FL ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
