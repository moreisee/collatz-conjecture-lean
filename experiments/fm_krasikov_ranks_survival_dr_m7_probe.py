#!/usr/bin/env python3
"""
Report FM:
  [FM1] M = 1..5 Krasikov-Lagarias B_M(s) (mod 3..243), Rank-1 Nilpotency rank(B_M^k)=phi(3^{M-k}),
        3-Lift Row Identity, & Dual 2-Adic Terras Carry Nilpotence rank(T_K^k)=2^{K-k} (K = 1..5).
  [FM2] Two-Point D_t = 0 Survival Law Across S_0, S_{25}, S_{50}, S_{100} (500 Pairs Each, t <= 1,000).
  [FM3] Unbounded m = 34 [21..31] ([5..31] closure), m = 35 [5..21],
        & Exact Finite-Orbit DR 5x +- 1 (<=1,000), 7x +- 1 (<=500), [21..29]x +- 1 (<=250).
  [FM4] Complete m = 7 [3..5,001] (5,000 Signs), Route-C [4,753..5,001] ([3..5,001] = 15,000 Cases!),
        & 3x + 1 OPT K = 18 (mod 262,144) Blueprint Beyond 11,610.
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

print("=" * 104)
print("REPORT FM: KRASIKOV M=4,5 & 2/3-ADIC DUALITY, D_t=0 SURVIVAL, m=34/35 & DR, m=7 & [4753..5001]/OPT18")
print("=" * 104)


# =============================================================================
# [FM1] M = 1..5 KRASIKOV-LAGARIAS B_M(s) & DUAL 2-ADIC / 3-ADIC NILPOTENCY
# =============================================================================
print("\n[FM1] M = 1..5 KRASIKOV-LAGARIAS B_M(s) (mod 3..243) & DUAL 2-ADIC / 3-ADIC CARRY-SHIFT NILPOTENCY")

for M in (1, 2, 3, 4, 5):
    mod = 3 ** M
    res = [r for r in range(mod) if r % 3 != 0]
    idx = {r: i for i, r in enumerate(res)}
    K = len(res)
    P = np.zeros((K, K), dtype=np.float64)
    per = 2 * (3 ** (M - 1))
    denom = 1.0 - (2.0 ** (-per))
    inv2_m = [pow(2, -v, mod) for v in range(per + 1)]
    for i, r in enumerate(res):
        num = (3 * r + 1) % mod
        for v in range(1, per + 1):
            y = (num * inv2_m[v]) % mod
            P[i, idx[y]] += (2.0 ** (-v)) / denom
    evP, vecP = np.linalg.eig(P.T)
    pi_fwd = np.real(vecP[:, np.argmin(np.abs(evP - 1.0))])
    pi_fwd /= pi_fwd.sum()

    mod1 = 3 ** (M + 1)
    per1 = 2 * (3 ** M)
    p2_m1 = [1]
    for _ in range(per1):
        p2_m1.append((p2_m1[-1] * 2) % mod1)

    res_str = []
    for s in (1.0, 0.84):
        B = np.zeros((K, K), dtype=np.float64)
        den1 = 1.0 - (2.0 ** (-per1 * s))
        v_max = min(per1, 150)
        for j, y in enumerate(res):
            for c in range(3):
                yhat = y + c * mod
                for v in range(1, v_max + 1):
                    val = (p2_m1[v] * yhat) % mod1
                    if val % 3 == 1 and val % 9 != 1:
                        x = ((val - 1) // 3) % mod
                        B[idx[x], j] += (1.0 / 3.0) * ((3.0 / (2.0 ** v)) ** s) / den1
        if M >= 2:
            mod_prev = 3 ** (M - 1)
            max_lift_diff = 0.0
            for r0 in range(mod_prev):
                if r0 % 3 == 0:
                    continue
                i0 = idx[r0]
                for d in (1, 2):
                    max_lift_diff = max(max_lift_diff, float(np.max(np.abs(B[idx[r0 + d * mod_prev]] - B[i0]))))
            assert max_lift_diff < 1e-14
        ranks = []
        Bk = np.eye(K)
        sv_tail = 0.0
        for k in range(1, M + 1):
            Bk = Bk @ B
            sv = np.linalg.svd(Bk, compute_uv=False)
            exp_rank = 2 * (3 ** (M - k - 1)) if k < M else 1
            r_eff = int(np.sum(sv > 1e-11))
            assert r_eff == exp_rank
            ranks.append(r_eff)
            sv_tail = max(sv_tail, float(sv[exp_rank]) if exp_rank < K else 0.0)
        evR, vecR = np.linalg.eig(B)
        vr = np.abs(np.real(vecR[:, np.argmax(np.abs(evR))]))
        vr /= vr.sum()
        assert np.max(np.abs(vr - 1.0 / K)) < 1e-11
        evL, vecL = np.linalg.eig(B.T)
        idx_l = int(np.argmax(np.abs(evL)))
        lam1 = float(np.real(evL[idx_l]))
        vl = np.abs(np.real(vecL[:, idx_l]))
        vl /= vl.sum()
        assert abs(lam1 - (3.0 ** (s - 1.0)) / ((2.0 ** s) - 1.0)) < 1e-12
        if s == 1.0:
            assert np.max(np.abs(vl - pi_fwd)) < 1e-11
        tv = 0.5 * float(np.sum(np.abs(vl - pi_fwd)))
        res_str.append(f"s={s}: lam={lam1:.8f}(3*={3*lam1:.8f}), ranks={ranks}, sv_drop<={sv_tail:.2e}, TV={tv:.6f}")
    print(f"  * M={M} (mod {mod:3d}, phi={K:3d}): " + " | ".join(res_str))

dual_rows = []
for K2 in (1, 2, 3, 4, 5):
    M2 = 1 << K2
    T2 = np.zeros((M2, M2), dtype=np.float64)
    for x in range(M2):
        for c in (0, 1):
            xh = x + c * M2
            y = ((3 * xh + 1) >> 1) % M2 if (x & 1) else (xh >> 1) % M2
            T2[x, y] += 0.5
    ranks2 = []
    Tk = np.eye(M2)
    sv2_tail = 0.0
    for k in range(1, K2 + 1):
        Tk = Tk @ T2
        sv = np.linalg.svd(Tk, compute_uv=False)
        r_eff = int(np.sum(sv > 1e-12))
        assert r_eff == (1 << (K2 - k))
        ranks2.append(r_eff)
        if r_eff < M2:
            sv2_tail = max(sv2_tail, float(sv[r_eff]))
    ev2, vec2 = np.linalg.eig(T2.T)
    pi2 = np.abs(np.real(vec2[:, np.argmin(np.abs(ev2 - 1.0))]))
    pi2 /= pi2.sum()
    assert np.max(np.abs(pi2 - 1.0 / M2)) < 1e-13
    dual_rows.append(f"K={K2}(ranks={ranks2},sv<={sv2_tail:.1e})")
print("  * Dual 2-adic Terras Z/2^K Z carry-shift: " + "; ".join(dual_rows))


# =============================================================================
# [FM2] TWO-POINT D_t = 0 SURVIVAL LAW ACROSS S_0, S_{25}, S_{50}, S_{100}
# =============================================================================
print("\n[FM2] TWO-POINT D_t = 0 SURVIVAL LAW ACROSS S_0, S_{25}, S_{50}, S_{100} (500 PAIRS EACH, 1,800-BIT, t <= 1,000)")

K_SIM = 24
M_SIM = 1 << K_SIM
x0_sim = np.arange(M_SIM + 1, 2 * M_SIM, 2, dtype=np.uint64)
cur_sim = (3 * x0_sim + 1) >> np.uint64(1)
keep = cur_sim >= x0_sim
cur_sim, x0_sim = cur_sim[keep], x0_sim[keep]
for _ in range(2, K_SIM + 1):
    odd = (cur_sim & np.uint64(1)) == 1
    cur_sim = np.where(odd, (3 * cur_sim + 1) >> np.uint64(1), cur_sim >> np.uint64(1))
    keep = cur_sim >= x0_sim
    cur_sim, x0_sim = cur_sim[keep], x0_sim[keep]
res24 = (x0_sim & np.uint64(M_SIM - 1)).tolist()
n_res25 = 2 * len(res24)

rng = random.Random(20261207)


def sample_Sk(K_drop, n_need, bits=1800):
    got = []
    while len(got) < n_need:
        if K_drop == 0:
            x0 = (rng.getrandbits(bits - 1) | (1 << (bits - 1))) | 1
            got.append(x0)
            continue
        ix = rng.randrange(n_res25)
        r25 = int(res24[ix >> 1]) + ((ix & 1) << 24)
        upper = rng.getrandbits(bits - 26) | (1 << (bits - 26))
        x0 = (upper << 25) | r25
        cur, ok = x0, True
        for _ in range(K_drop):
            cur = ((3 * cur + 1) >> 1) if (cur & 1) else (cur >> 1)
            if cur < x0:
                ok = False
                break
        if ok:
            got.append(x0)
    return got


ts_chk = (50, 100, 150, 200, 400, 700, 1000)
tot_coal_all = tot_dt0_all = 0
for K_d in (0, 25, 50, 100):
    pts = sample_Sk(K_d, 500, bits=1800)
    tot_coal = dt0_coal = 0
    dt_unc = {t: [] for t in ts_chk}
    surv = {t: 0 for t in ts_chk}
    for x in pts:
        a, b = x, x + 1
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
                tot_coal += 1
                if oa == ob:
                    dt0_coal += 1
                break
            if t in surv:
                surv[t] += 1
                dt_unc[t].append(oa - ob)
    assert tot_coal == dt0_coal
    tot_coal_all += tot_coal
    tot_dt0_all += dt0_coal
    pts_str = []
    for t in (50, 100, 150, 200, 1000):
        st = surv[t] / 500.0
        arr = np.array(dt_unc[t], dtype=float)
        p0 = float(np.mean(arr == 0))
        vdt = float(np.var(arr)) / t
        slp = math.log(st) / math.log(t) if st < 1.0 else 0.0
        pts_str.append(f"t={t}:S={st:.3f}(sl={slp:.3f},P0={p0:.4f}/rw={1/math.sqrt(math.pi*t):.4f},V/t={vdt:.3f})")
    print(f"  * S_{K_d:3d} (coal={tot_coal:3d}/500, D_t==0={dt0_coal}/{tot_coal}): " + "; ".join(pts_str))
assert tot_coal_all == tot_dt0_all and tot_coal_all > 700
print(f"  * Combined D_t == 0 coalescence lock across S_0, S_25, S_50, S_100: {tot_dt0_all}/{tot_coal_all} (100.0%)")


# =============================================================================
# [FM3] m = 34 [21..31], m = 35 [5..21], & DR 5x+-1 (<=1,000), 7x+-1 (<=500), [21..29] (<=250)
# =============================================================================
print("\n[FM3] UNBOUNDED m = 34 [21..31], m = 35 [5..21], & EXACT DR 5x+-1(<=1,000), 7(<=500), 21..29(<=250)")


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


mb34, bg34, p34, s34, f34 = unbounded_m_sweep(range(21, 32, 2), 34)
mb35, bg35, p35, s35, f35 = unbounded_m_sweep(range(5, 22, 2), 35)
assert p34 == [] and s34 == [] and f34 == [] and p35 == [] and s35 == [] and f35 == []
print(f"  * m=34 [21..31] (6 moduli -> [5..31] closure!): max_B_min={mb34}, B>1={bg34}, 0 primitive 34-cycles (sub=[], 0 {{1}})")
print(f"  * m=35 [5..21]  (9 moduli = 18 signs):       max_B_min={mb35}, B>1={bg35}, 0 primitive 35-cycles (sub=[], 0 {{1}})")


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


dr5 = check_dr_fast(5, 1000, 14, 9, 36)
dr7 = check_dr_fast(7, 500, 14, 7, 35)
dr21 = check_dr_fast(21, 250, 14, 4, 34)
dr23 = check_dr_fast(23, 250, 14, 4, 34)
dr25 = check_dr_fast(25, 250, 14, 4, 34)
dr27 = check_dr_fast(27, 250, 14, 4, 34)
dr29 = check_dr_fast(29, 250, 14, 3, 36)
assert dr5["5x+1"][3] == [(2, (1, 3)), (3, (13, 33, 83)), (3, (17, 43, 27))] and dr5["5x-1"][3] == [(1, (1,))]
assert dr7["7x+1"][3] == [(1, (1,))] and dr7["7x-1"][3] == []
for dr_d in (dr21, dr23, dr25, dr27, dr29):
    for _, _, _, cs in dr_d.values():
        assert cs == []
for dr_d, rng_s in ((dr5, "<=1,000"), (dr7, "<=500"), (dr21, "<=250"), (dr23, "<=250"), (dr25, "<=250"), (dr27, "<=250"), (dr29, "<=250")):
    items = [f"{k_l} B_max={bm:,d}(k={kk},K={KK}) {cs if cs else 'EMPTY'}" for k_l, (bm, kk, KK, cs) in dr_d.items()]
    print(f"  * DR ({rng_s}): " + "; ".join(items))


# =============================================================================
# [FM4] COMPLETE m = 7 [3..5,001], ROUTE-C [4,753..5,001], & OPT K = 18 BLUEPRINT
# =============================================================================
print("\n[FM4] COMPLETE m = 7 [3..5,001], ROUTE-C [4,753..5,001] (15,000 TOTAL CASES!), & OPT K = 18 BLUEPRINT")

prim7, sub7, fixed1_7 = [], [], []
bgt1_7 = 0
max_b7 = (0, "")
for a in range(3, 5002, 2):
    pa = a ** 7
    k0 = pa.bit_length()
    for is_p, k in ((True, k0), (False, k0 - 1)):
        sgn = 1 if is_p else -1
        p2 = 1 << k
        rf = math.exp(k * log2_f / 7)
        if is_p:
            if rf - a > 1.01:
                b = 1
            else:
                b = max(1, int(1.0 / (rf - a)) - 1) if rf > a else 1
                while (a * b + 1) ** 7 >= p2 * (b ** 7):
                    b += 1
                assert b == 1 or (a * (b - 1) + 1) ** 7 >= p2 * ((b - 1) ** 7)
        else:
            if a - rf > 1.01:
                b = 1
            else:
                b = max(1, int(1.0 / (a - rf)) - 1) if a > rf else 1
                while (a * b - 1) ** 7 <= p2 * (b ** 7):
                    b += 1
                assert b == 1 or (a * (b - 1) - 1) ** 7 <= p2 * ((b - 1) ** 7)
        lbl = f"{a}x+1" if is_p else f"{a}x-1"
        if b > max_b7[0]:
            max_b7 = (b, f"{lbl} (K={k})")
        if b > 1:
            bgt1_7 += 1
        for x0 in range(1, b, 2):
            cur, seen, tv, ok = x0, [], 0, True
            for _ in range(7):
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
                    fixed1_7.append(lbl)
                elif us == 7:
                    prim7.append((lbl, k, tuple(seen)))
                else:
                    sub7.append((lbl, k, us, tuple(seen[:us])))

x1_7 = []
for a in range(3, 5002, 2):
    for sgn, lbl in ((1, f"{a}x+1"), (-1, f"{a}x-1")):
        cur, seen, tv = 1, [], 0
        for _ in range(7):
            seen.append(cur)
            y = a * cur + sgn
            v = (y & -y).bit_length() - 1
            tv += v
            cur = y >> v
        if cur == 1 and len(set(seen)) > 1:
            x1_7.append((lbl, tv, len(set(seen))))

assert prim7 == [("3x-1", 11, (17, 25, 37, 55, 41, 61, 91))] and sub7 == [] and x1_7 == []
print(f"  * m=7 [3..5,001] (2,500 moduli = 5,000 signs): max_B_min={max_b7}, B>1={bgt1_7}/5,000, prim7={prim7}, sub7=[], fixed1_k0={len(fixed1_7)}, x0=1 all-K sub=[]")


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
for a in range(4753, 5002, 2):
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
print(f"  * Route-C [4,753..5,001] (125 moduli = 750 cases -> [3..5,001] 15,000 CASES!): 0/750 cycles (EMPTY!), 0/375 > SCALE55")
print(
    f"    - max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {125-new_p} comp (max_pf={comp_max_pf}); "
    f"max K_sm={max_Ksm}, max_br={max_br}, max_T={max_T[0]} ({max_T[1]}), max_st={max_st}, top_q={[(a, f'{q:.3e}') for q, a in top_q[:5]]}"
)

s3 = build_ax_sieve(3, 1, 19)
for K in (17, 18, 19):
    M = 1 << K
    so = len(s3[K])
    print(f"  * 3x+1 mod {M:6d} (K={K}): |S_K|={so:6,d}/{M//2:6,d} odd ({100*(1-so/(M//2)):.4f}% odd cleared, {100*(1-so/M):.4f}% integers)")

log3_f = math.log(3.0)
best_b = best_k = best_K = 1
snap_ck = {}
ck_targets = (11610, 14270, 14271, 14935, 14936, 15600, 15601)
ck_set = set(ck_targets)
for k_it in range(1, 16002):
    K_est = math.ceil(k_it * log3_f / log2_f)
    if K_est * log2_f - k_it * log3_f < 5e-4 or k_it in ck_set:
        K_ex = (3 ** k_it).bit_length()
        p2 = 1 << K_ex
        r = (Decimal(K_ex) * ln2 / Decimal(k_it)).exp()
        b = max(1, int(Decimal(1) / (r - 3)) - 1)
        while (3 * b + 1) ** k_it >= p2 * (b ** k_it):
            b += 1
        if b > best_b:
            best_b, best_k, best_K = b, k_it, K_ex
    if k_it in ck_set:
        snap_ck[k_it] = (best_k, best_K, best_b)

opt_blueprint = []
for ck_lim in ck_targets:
    pk_k, pk_K, B = snap_ck[ck_lim]
    p2k = 1 << pk_K
    assert (3 * B + 1) ** pk_k < p2k * (B ** pk_k) and (3 * (B - 1) + 1) ** pk_k >= p2k * ((B - 1) ** pk_k)
    rows = {}
    for K in (17, 18, 19):
        M = 1 << K
        invM = M % 3
        rs = s3[K]
        rs = rs[rs <= B]
        mjs = (B - rs) // M
        bjs = (-(rs.astype(np.int64)) * invM) % 3
        cbs = (mjs // 3) + (((mjs % 3) >= bjs.astype(np.uint64)) & (bjs > 0)).astype(np.uint64)
        eq1 = int(np.sum(mjs - cbs))
        sm_nest = sum(1 for x in range(5, 1024, 2) if x % 3 != 0) + sum(int(np.sum(((s3[kk] + (1 << kk)) % 3) != 0)) for kk in range(10, K))
        rows[K] = (eq1 + sm_nest, (M // 2) + eq1 + sm_nest)
    ok_k = min(rows, key=lambda K: rows[K][1])
    opt_blueprint.append((ck_lim, pk_k, B, ok_k, rows))
assert opt_blueprint[0][3] == 17 and opt_blueprint[2][3] == 18 and opt_blueprint[3][3] == 18 and opt_blueprint[4][3] == 19 and opt_blueprint[6][3] == 19
print("  * OPT K=18 (mod 262,144) regime beyond 11,610 (owns [14,271..14,935], flips to K=19 at 14,936):")
for ck, pkk, B, ok_k, rows in opt_blueprint:
    print(f"    C.K<={ck:5d} (peak={pkk:5d}, B_crit={B:11,d}): OPT K={ok_k} | " + ", ".join(f"K={K}:nest={rows[K][0]:,d}/W={rows[K][1]:,d}" for K in (17, 18, 19)))

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FM ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
