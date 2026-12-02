#!/usr/bin/env python3
"""
Report FH (Phase 20):
  [FH1] Deep S_{25} Tail Evolution to t = 200 (sigma_t / sigma_{25})
        & 3-Adic Bias Equilibration D_KL(T^k(S_{25}) mod 9 || pi_3) (MC 3,000 x 1,000-bit).
  [FH2] Unbounded m = 29 [21..31] ([5..31] closure), m = 30 [5..19],
        & Direct-Return 5x +- 1 (1 <= C.K <= 2,000) and 9x +- 1 (1 <= C.K <= 600).
  [FH3] 700,000-Sign Milestone [600,003..700,001] (50,000 Moduli, 100,000 Signs, m <= 5).
  [FH4] Beyond 3,001 Route-C [3,003..3,251] (750 Cases, B = 12 / E = 76)
        & Exact 5x +- 1 q_6 = 4,004 Spike (1 <= C.K <= 4,500 -> B_max = 12,567,419).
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
print("REPORT FH: S_25 TAIL TO t=200 & mod 9 KL, m=29/30 & DR 5x<=2000/9x<=600, 700K SIGNS, & 3251/q6=4004")
print("=" * 102)


# =============================================================================
# [FH1] DEEP S_{25} TAIL EVOLUTION TO t=200 & 3-ADIC EQUILIBRATION (MC 3,000 x 1,000-bit)
# =============================================================================
print("\n[FH1] DEEP S_{25} TAIL EVOLUTION TO t = 200 (sigma_t/sigma_{25}) & mod 9 EQUILIBRATION (MC 3,000 x 1,000-bit)")

r_min = [0] * 201
cur_r, p3, p2 = 0, 1, 1
for s in range(1, 201):
    p2 <<= 1
    while p3 < p2:
        cur_r += 1
        p3 *= 3
    r_min[s] = cur_r

st_d = {0: 1}
dp = {}
for s in range(1, 201):
    rm = r_min[s]
    nxt = {}
    for o, cnt in st_d.items():
        if o >= rm:
            nxt[o] = nxt.get(o, 0) + cnt
        if o + 1 >= rm:
            nxt[o + 1] = nxt.get(o + 1, 0) + cnt
    st_d = nxt
    dp[s] = sum(st_d.values())

sig = {k: dp[k] / (1 << k) for k in (25, 50, 75, 100, 150, 200)}
dp_rat = {t: sig[t] / sig[25] for t in (50, 75, 100, 150, 200)}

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

pi3 = {1: 8.0 / 63.0, 2: 16.0 / 63.0, 4: 11.0 / 63.0, 5: 4.0 / 63.0, 7: 2.0 / 63.0, 8: 22.0 / 63.0}
py_rng = random.Random(20261202)
chosen = py_rng.sample(range(2 * len(res24)), 3000)
m25, m50 = {r: 0 for r in pi3}, {r: 0 for r in pi3}
surv_cnt = {t: 0 for t in (50, 75, 100, 150, 200)}
div3_25 = 0

for ix in chosen:
    r25 = int(res24[ix >> 1]) + ((ix & 1) << 24)
    upper = py_rng.getrandbits(974) | (1 << 974)
    x0 = (upper << 25) | r25
    cur = x0
    tau = None
    for _ in range(1, 26):
        cur = ((3 * cur + 1) >> 1) if (cur & 1) else (cur >> 1)
        assert cur >= x0
    r25_9 = cur % 9
    if r25_9 not in m25:
        div3_25 += 1
    else:
        m25[r25_9] += 1
    for st in range(26, 201):
        cur = ((3 * cur + 1) >> 1) if (cur & 1) else (cur >> 1)
        if tau is None and cur < x0:
            tau = st
        if st == 50:
            m50[cur % 9] += 1
        if tau is not None and st >= 50:
            break
    for t in (50, 75, 100, 150, 200):
        if tau is None or tau > t:
            surv_cnt[t] += 1


def dkl_tv(hist):
    dkl = sum((hist[r] / 3000.0) * math.log((hist[r] / 3000.0) / pi3[r]) for r in pi3 if hist[r] > 0)
    tv = 0.5 * sum(abs(hist[r] / 3000.0 - pi3[r]) for r in pi3)
    return dkl, tv


dkl25, tv25 = dkl_tv(m25)
dkl50, tv50 = dkl_tv(m50)
assert div3_25 == 0 and dkl50 < 0.005 and dkl50 < dkl25 / 5.0
for t in (50, 75, 100, 150, 200):
    emp = surv_cnt[t] / 3000.0
    se = math.sqrt(dp_rat[t] * (1.0 - dp_rat[t]) / 3000.0)
    assert abs(emp - dp_rat[t]) < 3.0 * se + 1.0 / 3000.0

print("  * P(tau > t | tau > 25) vs Ballot DP sigma_t/sigma_{25} (n=3,000, 1,000-bit):")
print(
    "    "
    + " | ".join(f"t={t}: {surv_cnt[t]}/3000={surv_cnt[t]/3000.0:.6f} (DP {dp_rat[t]:.6f})" for t in (50, 75, 100, 150, 200))
)
print(
    f"  * 3-adic mod 9 vs pi_3={{8,16,11,4,2,22}}/63 (div3={div3_25}): "
    f"T^25(S_25): D_KL={dkl25:.5f}, TV={tv25:.5f} -> T^50(S_25): D_KL={dkl50:.5f} ({dkl25/dkl50:.1f}x collapse!), TV={tv50:.5f}"
)
print(
    "    T^50 hist={1:%d, 2:%d, 4:%d, 5:%d, 7:%d, 8:%d}/3000"
    % tuple(m50[r] for r in (1, 2, 4, 5, 7, 8))
)


# =============================================================================
# [FH2] m=29 [21..31], m=30 [5..19], & DR 5x+-1 (<=2,000), 9x+-1 (<=600)
# =============================================================================
print("\n[FH2] UNBOUNDED m = 29 [21..31], m = 30 [5..19], & DR 5x +- 1 (<=2,000), 9x +- 1 (<=600)")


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


mb29, bg29, p29, s29, f29 = unbounded_m_sweep(range(21, 32, 2), 29)
mb30, bg30, p30, s30, f30 = unbounded_m_sweep(range(5, 20, 2), 30)
assert p29 == [] and s29 == [] and f29 == [] and p30 == [] and f30 == []
assert s30 == [("5x+1", 3, (13, 33, 83)), ("5x+1", 3, (17, 43, 27))]
print(f"  * m=29 [21..31] (6 moduli, 12 signs -> [5..31] closure!): max_B_min={mb29}, B>1={bg29}, 0 primitive 29-cycles (sub=[], 0 {{1}})")
print(f"  * m=30 [5..19]  (8 moduli, 16 signs): max_B_min={mb30}, B>1={bg30}, 0 primitive 30-cycles (sub=5x+1 3-cyc repeats, 0 {{1}})")


def ctz64_vec(arr):
    # Bit-exact trailing zeros count for strictly positive uint64 array using lowest-set-bit + float64 exponent?
    # Note: LSB <= 2^52 always holds for y & -y unless trailing zeros >= 53; use integer shift-loop (only <=16 bits used here!).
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


def build_ax_sieve_and_tables(a, sgn, max_K_sieve, B_MAC, max_stp):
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
        if K in (10, 12, 14, 16):
            s_dict[K] = cur_s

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
    return s_dict, (B_MAC, N_MAC - 1, tab_s, tab_tv, tab_coef, tab_add, t1_s, t1_tv, t1_coef, t1_add, max_stp, max_coef)


def run_ax_single_pass(a, xs_all, targets, sgn, tables, BASE=35):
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
            if np.any(bad):
                for idx_b in np.nonzero(bad)[0]:
                    val = 0
                    for j in range(act_L - 1, -1, -1):
                        val = (val << BASE) | int(X[j, idx_b])
                    y = a * val + sgn
                    v = (y & -y).bit_length() - 1
                    val = y >> v
                    steps[idx_b] += 1
                    tv[idx_b] += v
                    tmp = val
                    for j in range(max_L):
                        X[j, idx_b] = tmp & MASK_INT
                        tmp >>= BASE
                        if tmp == 0 and j + 1 >= act_L:
                            break
                    if val.bit_length() > act_L * BASE and act_L < max_L:
                        act_L = min(max_L, (val.bit_length() + BASE - 1) // BASE)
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
                    kp = tgt_idx < M_tgt
                    if not np.all(kp):
                        X, X0, steps, tv, tgt_idx = X[:, kp], X0[kp], steps[kp], tv[kp], tgt_idx[kp]
                        N = len(X0)
                continue
            coef = np.where(use_m, tab_coef[r], t1_coef[r])
            add = np.where(use_m, tab_add[r], t1_add[r])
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


def check_direct_return(a_val, k_lim, max_K_sieve, B_MAC, max_stp):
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
    M10, M14, M_SIEVE = 1 << 10, 1 << 14, 1 << max_K_sieve
    for sgn, tbl, lbl in ((+1, rp, f"{a_val}x+1"), (-1, rm, f"{a_val}x-1")):
        pk = max(tbl, key=lambda t: t[2])
        bmax = pk[2]
        sdict_a, tab_a = build_ax_sieve_and_tables(a_val, sgn, max_K_sieve, B_MAC, max_stp)
        cycs = []
        # Split [M10..M14) (~3.5k survivors, many targets) cleanly from [M14..bmax) (few peak targets!)
        for lo_bnd, hi_bnd in ((M14, bmax), (M10, min(bmax, M14))):
            if lo_bnd >= hi_bnd:
                continue
            tgts = sorted([(k, K, b) for k, K, b in tbl if b > lo_bnd])
            if not tgts:
                continue
            qs = np.arange(lo_bnd // M_SIEVE, (hi_bnd - 1) // M_SIEVE + 1, dtype=np.uint64) * np.uint64(M_SIEVE)
            xs = (qs[:, None] + sdict_a[max_K_sieve][None, :]).ravel()
            mask = (xs >= lo_bnd) & (xs < hi_bnd)
            mask &= (xs % np.uint64(3 if a_val % 3 == 0 else a_val)) != 0
            cycs.extend(run_ax_single_pass(a_val, xs[mask], tgts, sgn, tab_a))
        stbl = sorted([(b, k) for k, _, b in tbl if b > 1])
        act = {k for _, k in stbl}
        idx = 0
        mk = max(act)
        py_lim = min(bmax, M10)
        for x0 in range(1, py_lim, 2):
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


dr5 = check_direct_return(5, 2000, 16, 14, 10)
dr9 = check_direct_return(9, 600, 14, 14, 6)
assert dr5["5x+1"][3] == [(2, (1, 3)), (3, (13, 33, 83)), (3, (17, 43, 27))]
assert dr5["5x-1"][3] == [(1, (1,))]
assert dr9["9x+1"][3] == [] and dr9["9x-1"][3] == [(1, (1,))]
print(
    f"  * DR 5x+-1 (<=2,000): 5x+1 B_max={dr5['5x+1'][0]:,d}(k={dr5['5x+1'][1]},K={dr5['5x+1'][2]}) ONLY {{1,3}},{{13,33,83}},{{17,43,27}}; "
    f"5x-1 B_max={dr5['5x-1'][0]:,d}(k={dr5['5x-1'][1]},K={dr5['5x-1'][2]}) ONLY {{1}}!"
)
print(
    f"  * DR 9x+-1 (<=600):   9x+1 B_max={dr9['9x+1'][0]:,d}(k={dr9['9x+1'][1]},K={dr9['9x+1'][2]}) EMPTY; "
    f"9x-1 B_max={dr9['9x-1'][0]:,d}(k={dr9['9x-1'][1]},K={dr9['9x-1'][2]}) ONLY {{1}}!"
)


# =============================================================================
# [FH3] 700,000-SIGN MILESTONE [600,003..700,001] (50,000 MODULI, 100,000 SIGNS)
# =============================================================================
print("\n[FH3] 700,000-SIGN MILESTONE [600,003..700,001] (50,000 MODULI, 100,000 SIGNS, m <= 5)")
bgt1_700k, cycs_700k = [], []
for a in range(600003, 700002, 2):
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
            bgt1_700k.append((f"{a}x+1", m, k0, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur + 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == k0 and x0 == min(seen):
                    cycs_700k.append((f"{a}x+1", m, x0))
        if (a - 1) ** m <= p21:
            b = 2
            while (a * b - 1) ** m <= p21 * (b ** m):
                b += 1
            bgt1_700k.append((f"{a}x-1", m, k0 - 1, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur - 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == (k0 - 1) and x0 == min(seen):
                    cycs_700k.append((f"{a}x-1", m, x0))

assert cycs_700k == [] and len(bgt1_700k) == 4
print(
    f"  * [600,003..700,001]: B_min>1 ONLY at {bgt1_700k} -> ALL 100,000/100,000 EMPTY (ZERO cycles even {{1}}!),"
)
print("    CLOSING 350,000 ODD MODULI = 700,000 SIGNS [3..700,001]!!")


# =============================================================================
# [FH4] ROUTE-C [3,003..3,251] & 5x +- 1 q_6 = 4,004 SPIKE (1 <= C.K <= 4,500)
# =============================================================================
print("\n[FH4] ROUTE-C [3,003..3,251] CENSUS (B=12, E=76) & 5x +- 1 q_6 = 4,004 SPIKE (1 <= C.K <= 4,500)")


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
max_Ksm, max_br, max_e, max_st_rc = 0, 0, 0, 0
max_T_info = (0, "")
top_q_rc, over_s55, fixed1_rc = [], [], []
new_p_rc, comp_max_pf = 0, 0

for a in range(3003, 3252, 2):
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
            def ok(lo):
                eL = math.ceil(4.0 * math.log((m * qL * SCALE55) / (lo * gL_55)) / log2_f) if (m * qL * SCALE55) > (lo * gL_55) else 0
                eR = math.ceil(4.0 * math.log(1.0 + (m * qR * SCALE55) / (lo * gR_55)) / log2_f)
                return max(eL, eR) * Dnum <= 400 * lo
            if not ok(en):
                continue
            lo, hi = 1, en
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
        nch, qm = 0, 0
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
assert over_s55 == [] and fixed1_rc == [] and max_Ksm == 3399 and max_br == 7 and max_e == 680
assert max_T_info == (2503, "3161x+1 (m=3)") and max_st_rc == 18 and comp_max_pf == 1069
print(
    f"  * Route-C [3,003..3,251] (125 moduli = 750 cases, m=1..3, B=12 / E=76): ALL 750/750 EMPTY (0 non-{{1}}, 0 {{1}})!"
)
print(
    f"    - Bridges > SCALE55: 0/375 fail (max_e={max_e}, max_q={top_q_rc[0][0]:.3e}@a={top_q_rc[0][1]}); "
    f"{new_p_rc} new primes (N<=8 atanh) + {125-new_p_rc} composites (max_pf={comp_max_pf})"
)
print(
    f"    - Budgets: max K_sm={max_Ksm}, max brackets={max_br}, max T={max_T_info[0]:,d} ({max_T_info[1]}), max_st={max_st_rc}; "
    f"top q>1e26: {[(a, f'{q:.3e}') for q, a in top_q_rc]}"
)

# 5x +- 1 q_6 = 4,004 spike finder (1 <= C.K <= 4,500)
p5 = 1
top5p, top5m = [], []
for k in range(1, 4501):
    p5 *= 5
    k0 = p5.bit_length()
    if k0 * log2_f / k - math.log(5.0) < 5e-4:
        r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
        b0 = int(Decimal(1) / (r0 - 5)) + 1
        if b0 > 65536:
            while (5 * (b0 - 1) + 1) ** k < (1 << k0) * ((b0 - 1) ** k):
                b0 -= 1
            while (5 * b0 + 1) ** k >= (1 << k0) * (b0 ** k):
                b0 += 1
            top5p.append((b0, k, k0))
    if math.log(5.0) - (k0 - 1) * log2_f / k < 5e-4:
        r1 = (Decimal(k0 - 1) * ln2 / Decimal(k)).exp()
        b1 = int(Decimal(1) / (5 - r1)) + 1
        if b1 > 65536:
            while (5 * (b1 - 1) - 1) ** k > (1 << (k0 - 1)) * ((b1 - 1) ** k):
                b1 -= 1
            while (5 * b1 - 1) ** k <= (1 << (k0 - 1)) * (b1 ** k):
                b1 += 1
            top5m.append((b1, k, k0 - 1))

top5p.sort(reverse=True)
top5m.sort(reverse=True)
assert top5p[0] == (789534, 3858, 8958) and top5m[0] == (12567419, 4004, 9297)
print(
    f"  * 5x +- 1 q_6 = 4,004 spike (1<=C.K<=4,500): 5x-1 B_max={top5m[0][0]:,d} (k={top5m[0][1]}=q_6, K={top5m[0][2]})! "
    f"top4={[(k, K, b) for b, k, K in top5m[:4]]}"
)
print(
    f"    5x+1 stays capped at B_max=789,534 (q_5=643 harmonics 643..3,858: {[(k, K, b) for b, k, K in top5p[:4]]}; awaits q_7=8,651)!"
)

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FH ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
