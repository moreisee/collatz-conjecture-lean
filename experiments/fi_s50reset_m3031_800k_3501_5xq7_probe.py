#!/usr/bin/env python3
"""
Report FI (Phase 20):
  [FI1] Conditioned S_{50} Reset (tau(x) > 50, MC 2,000 x 1,000-bit)
        & Deterministic Syracuse v_t Lag Autocorrelation Cov(v_t, v_{t+h}) (h = 1..8).
  [FI2] Unbounded m = 30 [21..31] ([5..31] closure), m = 31 [5..19],
        Direct-Return 7x +- 1 (1 <= C.K <= 1,000), & Supercritical Escape Diagnosis vs 5x+1 <= 8,650.
  [FI3] 800,000-Sign Milestone [700,003..800,001] (50,000 Moduli, 100,000 Signs, m <= 5).
  [FI4] Route-C [3,253..3,501] (750 Cases, B = 12 / E = 76)
        & 5x + 1 Semi-Convergent 4,004+m*643 Ladder (9.37M) + q_7 = 8,651 Peak (48.82M, OPT K = 18).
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
print("REPORT FI: S_50 RESET & v_t LAG COV, m=30/31 & DR 7x<=1000 / 5x ESCAPE, 800K SIGNS, & 3501/q7=8651")
print("=" * 102)


# =============================================================================
# [FI1] S_{50} CONDITIONED RESET (MC 2,000 x 1,000-bit) & v_t LAG AUTOCOVARIANCE
# =============================================================================
print("\n[FI1] S_{50} ({tau(n) > 50}) BLOCK-3 RESET (MC 2,000 x 1,000-bit) & SYRACUSE v_t LAG COV (h=1..8)")

r_min = [0] * 76
cur_r, p3, p2 = 0, 1, 1
for s in range(1, 76):
    p2 <<= 1
    while p3 < p2:
        cur_r += 1
        p3 *= 3
    r_min[s] = cur_r

st_d = {0: 1}
dp = {}
for s in range(1, 76):
    rm = r_min[s]
    nxt = {}
    for o, cnt in st_d.items():
        if o >= rm:
            nxt[o] = nxt.get(o, 0) + cnt
        if o + 1 >= rm:
            nxt[o + 1] = nxt.get(o + 1, 0) + cnt
    st_d = nxt
    dp[s] = sum(st_d.values())

sig50 = dp[50] / (1 << 50)
sig75 = dp[75] / (1 << 75)
dp_clr75 = 1.0 - sig75 / sig50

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
n_res25 = 2 * len(res24)

rng = random.Random(20261203)
g1, g2, g3, o12, o3 = [], [], [], [], []
clear75, draws = 0, 0
while len(g3) < 2000:
    draws += 1
    ix = rng.randrange(n_res25)
    r25 = int(res24[ix >> 1]) + ((ix & 1) << 24)
    upper = rng.getrandbits(974) | (1 << 974)
    x0 = (upper << 25) | r25
    cur, o_a, ok = x0, 0, True
    for _ in range(1, 26):
        if cur & 1:
            o_a += 1
            cur = (3 * cur + 1) >> 1
        else:
            cur >>= 1
        assert cur >= x0
    x25 = cur
    o_b = 0
    for _ in range(26, 51):
        if cur & 1:
            o_b += 1
            cur = (3 * cur + 1) >> 1
        else:
            cur >>= 1
        if cur < x0:
            ok = False
            break
    if not ok:
        continue
    x50 = cur
    o_c, clr = 0, False
    for _ in range(51, 76):
        if cur & 1:
            o_c += 1
            cur = (3 * cur + 1) >> 1
        else:
            cur >>= 1
        if cur < x0:
            clr = True
    x75 = cur
    if clr:
        clear75 += 1
    b0, b25, b50, b75 = x0.bit_length(), x25.bit_length(), x50.bit_length(), x75.bit_length()
    g1.append(b25 - b0 + math.log2((x25 >> (b25 - 52)) / (x0 >> (b0 - 52))))
    g2.append(b50 - b25 + math.log2((x50 >> (b50 - 52)) / (x25 >> (b25 - 52))))
    g3.append(b75 - b50 + math.log2((x75 >> (b75 - 52)) / (x50 >> (b50 - 52))))
    o12.append(o_a + o_b)
    o3.append(o_c)

haar = 0.5 * math.log2(0.75)
g3_np = np.array(g3) / 25.0
g3_mean = float(g3_np.mean())
g3_se = float(g3_np.std(ddof=1) / math.sqrt(2000))
cov_o12_3 = float(np.cov(o12, o3, ddof=1)[0, 1])
emp_clr75 = clear75 / 2000.0
assert abs(g3_mean - haar) < 2.5 * g3_se and abs(emp_clr75 - dp_clr75) < 0.03

vs_all = np.empty((2000, 100), dtype=np.float64)
for i in range(2000):
    cur = rng.getrandbits(999) | (1 << 999) | 1
    for t in range(100):
        y = 3 * cur + 1
        v = (y & -y).bit_length() - 1
        vs_all[i, t] = v
        cur = y >> v
v_mean = float(vs_all.mean())
v_var = float(vs_all.var(ddof=1))
lag_covs = []
for h in range(1, 9):
    va = vs_all[:, :-h].ravel() - v_mean
    vb = vs_all[:, h:].ravel() - v_mean
    c_val = float(np.dot(va, vb) / (len(va) - 1))
    r_val = float(np.dot(va, vb) / math.sqrt(np.dot(va, va) * np.dot(vb, vb)))
    assert abs(r_val) < 0.015
    lag_covs.append((h, c_val, r_val))

print(
    f"  * S_50 reset (draws={draws:,d}, acc=2,000, 1,000-bit): B1={float(np.mean(g1)/25.0):+.6f}, B2={float(np.mean(g2)/25.0):+.6f} -> "
    f"B3={g3_mean:.6f} +- {g3_se:.6f} (Haar={haar:.6f}, z={(g3_mean-haar)/g3_se:+.2f})"
)
print(
    f"    E[O_50..74]={float(np.mean(o3)):.4f} (12.50), Cov(O_0..49, O_50..74)={cov_o12_3:+.5f}; "
    f"P(tau<=75 | tau>50)={clear75}/2000={emp_clr75:.6f} vs DP {dp_clr75:.6f}"
)
print(
    f"  * Syracuse v_t lag test (2,000 x 100 steps): mean={v_mean:.5f} (2.0), var={v_var:.5f} (2.0), "
    f"max|Corr(h=1..8)|={max(abs(r) for _, _, r in lag_covs):.5f}"
)
print("    lag Cov/Corr (h=1..8): " + ", ".join(f"h={h}: {c:+.5f} ({r:+.5f})" for h, c, r in lag_covs))


# =============================================================================
# [FI2] m=30 [21..31], m=31 [5..19], DR 7x+-1 (<=1,000), & SUPERCRITICAL ESCAPE
# =============================================================================
print("\n[FI2] UNBOUNDED m = 30 [21..31], m = 31 [5..19], DR 7x +- 1 (<=1,000), & SUPERCRITICAL ESCAPE")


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


mb30, bg30, p30, s30, f30 = unbounded_m_sweep(range(21, 32, 2), 30)
mb31, bg31, p31, s31, f31 = unbounded_m_sweep(range(5, 20, 2), 31)
assert p30 == [] and s30 == [] and f30 == [] and p31 == [] and s31 == [] and f31 == []
print(f"  * m=30 [21..31] (6 moduli, 12 signs -> [5..31] closure!): max_B_min={mb30}, B>1={bg30}, 0 primitive 30-cycles (sub=[], 0 {{1}})")
print(f"  * m=31 [5..19]  (8 moduli, 16 signs): max_B_min={mb31}, B>1={bg31}, 0 primitive 31-cycles (sub=[], 0 {{1}})")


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


def check_direct_return_7(k_lim):
    a_val = 7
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
    for sgn, tbl, lbl in ((+1, rp, "7x+1"), (-1, rm, "7x-1")):
        pk = max(tbl, key=lambda t: t[2])
        bmax = pk[2]
        sdict_a = build_ax_sieve(a_val, sgn, 16)
        tab_a = build_ax_tables(a_val, sgn, 14, 7)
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
            cycs.extend(run_ax_single_pass(a_val, xs[mask], tgts, sgn, tab_a))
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


dr7 = check_direct_return_7(1000)
assert dr7["7x+1"][3] == [(1, (1,))] and dr7["7x-1"][3] == []
print(
    f"  * DR 7x+-1 (<=1,000): 7x+1 B_max={dr7['7x+1'][0]:,d}(k={dr7['7x+1'][1]},K={dr7['7x+1'][2]}) ONLY {{1}}; "
    f"7x-1 B_max={dr7['7x-1'][0]:,d}(k={dr7['7x-1'][1]},K={dr7['7x-1'][2]}) EMPTY!"
)

# Supercritical escape audit on odd [1..10,000): proving unbounded drop-closure fails for 5x+1 & 7x+-1
known5 = {1, 3, 13, 17, 27, 33, 43, 83}
esc5, first5 = 0, None
for x0 in range(1, 10000, 2):
    cur, ok = x0, False
    for _ in range(500):
        y = 5 * cur + 1
        cur = y >> ((y & -y).bit_length() - 1)
        if cur < x0 or cur in known5:
            ok = True
            break
    if not ok:
        esc5 += 1
        if first5 is None:
            first5 = (x0, cur.bit_length())
esc7p, esc7m = 0, 0
for x0 in range(1, 10000, 2):
    cur, ok = x0, False
    for _ in range(300):
        y = 7 * cur + 1
        cur = y >> ((y & -y).bit_length() - 1)
        if cur < x0 or cur == 1:
            ok = True
            break
    if not ok:
        esc7p += 1
    cur, ok = x0, False
    for _ in range(300):
        y = 7 * cur - 1
        cur = y >> ((y & -y).bit_length() - 1)
        if cur < x0:
            ok = True
            break
    if not ok:
        esc7m += 1

assert esc5 == 1756 and first5[0] == 7 and esc7p == 3003 and esc7m == 3001
print(
    f"  * Supercritical escape audit (<10,000): 5x+1 escapes={esc5}/5000 ({esc5/50:.2f}%, first x_0={first5[0]}->{first5[1]}b@500st); "
    f"7x+1={esc7p}/5000 ({esc7p/50:.2f}%), 7x-1={esc7m}/5000 ({esc7m/50:.2f}%) -> unbounded drop-closure INVALID!"
)


# =============================================================================
# [FI3] 800,000-SIGN MILESTONE [700,003..800,001] (50,000 MODULI, 100,000 SIGNS)
# =============================================================================
print("\n[FI3] 800,000-SIGN MILESTONE [700,003..800,001] (50,000 MODULI, 100,000 SIGNS, m <= 5)")
bgt1_800k, cycs_800k = [], []
for a in range(700003, 800002, 2):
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
            bgt1_800k.append((f"{a}x+1", m, k0, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur + 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == k0 and x0 == min(seen):
                    cycs_800k.append((f"{a}x+1", m, x0))
        if (a - 1) ** m <= p21:
            b = 2
            while (a * b - 1) ** m <= p21 * (b ** m):
                b += 1
            bgt1_800k.append((f"{a}x-1", m, k0 - 1, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur - 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == (k0 - 1) and x0 == min(seen):
                    cycs_800k.append((f"{a}x-1", m, x0))

assert cycs_800k == [] and len(bgt1_800k) == 3
print(f"  * [700,003..800,001]: B_min>1 ONLY at {bgt1_800k} -> ALL 100,000/100,000 EMPTY (ZERO cycles even {{1}}!),")
print("    CLOSING 400,000 ODD MODULI = 800,000 SIGNS [3..800,001]!!")


# =============================================================================
# [FI4] ROUTE-C [3,253..3,501] & 5x+1 q_6+m*q_5 LADDER + q_7 = 8,651 (OPT K=18)
# =============================================================================
print("\n[FI4] ROUTE-C [3,253..3,501] CENSUS (B=12, E=76) & 5x + 1 q_7 = 8,651 SPIKE (48.82M, OPT K = 18)")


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

for a in range(3253, 3502, 2):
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
assert over_s55 == [] and fixed1_rc == [] and max_Ksm == 2947 and max_br == 7 and max_e == 672
assert max_T_info == (644, "3431x-1 (m=3)") and max_st_rc == 17 and comp_max_pf == 1163
print(
    f"  * Route-C [3,253..3,501] (125 moduli = 750 cases, m=1..3, B=12 / E=76): ALL 750/750 EMPTY (0 non-{{1}}, 0 {{1}})!"
)
print(
    f"    - Bridges > SCALE55: 0/375 fail (max_e={max_e}, max_q={top_q_rc[0][0]:.3e}@a={top_q_rc[0][1]}); "
    f"{new_p_rc} new primes (N<=8 atanh) + {125-new_p_rc} composites (max_pf={comp_max_pf})"
)
print(
    f"    - Budgets: max K_sm={max_Ksm}, max brackets={max_br}, max T={max_T_info[0]:,d} ({max_T_info[1]}), max_st={max_st_rc}; "
    f"top q>1e26: {[(a, f'{q:.3e}') for q, a in top_q_rc]}"
)

# 5x+1 B_min(k) through q_7 = 8,651 & OPT K = 18 at B = 48,820,240
p5, log5 = 1, math.log(5.0)
bgt64k_5p = []
for k in range(1, 8652):
    p5 *= 5
    k0 = p5.bit_length()
    if k0 * log2_f / k - log5 < 5e-5:
        r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
        b0 = max(1, int(Decimal(1) / (r0 - 5)) - 1)
        if b0 > 65500:
            while (5 * b0 + 1) ** k >= (1 << k0) * (b0 ** k):
                b0 += 1
            if b0 > 65536:
                bgt64k_5p.append((b0, k, k0))

bgt64k_5p.sort(reverse=True)
assert bgt64k_5p[0] == (48820240, 8651, 20087) and bgt64k_5p[1] == (9372680, 4647, 10790)
s5_q7 = build_ax_sieve(5, 1, 19)
B_q7 = bgt64k_5p[0][0]
rows_q7 = {}
for K in range(14, 20):
    M = 1 << K
    invM = pow(M, -1, 5)
    rs = s5_q7[K]
    rs = rs[rs <= B_q7]
    mjs = (B_q7 - rs) // M
    bjs = (-(rs.astype(np.int64)) * invM) % 5
    cbs = (mjs // 5) + (((mjs % 5) >= bjs.astype(np.uint64)) & (bjs > 0)).astype(np.uint64)
    eq1 = int(np.sum(mjs - cbs))
    sm_nest = sum(1 for x in range(1, 256, 2) if x % 5 != 0) + sum(int(np.sum(((s5_q7[kk] + (1 << kk)) % 5) != 0)) for kk in range(8, K))
    rows_q7[K] = (len(s5_q7[K]), eq1 + sm_nest, (M // 2) + eq1 + sm_nest)

ok_q7 = min(rows_q7, key=lambda K: rows_q7[K][2])
assert ok_q7 == 18 and rows_q7[18][1] == 9066836 and rows_q7[18][2] == 9197908
print(
    f"  * 5x+1 [1..8,651] ({len(bgt64k_5p)} peaks >65,536): jumps 11.9x at k=4,647=q_6+q_5 (B=9,372,680) -> "
    f"61.8x at q_7=8,651 (K=20,087 -> B_max={B_q7:,d})!"
)
print(
    f"    top5={[(k, K, b) for b, k, K in bgt64k_5p[:5]]}"
)
print(
    f"    q_7 OPT K={ok_q7} (mod {1<<ok_q7:,d}, B={B_q7:,d}): nest={rows_q7[18][1]:,d} (W={rows_q7[18][2]:,d}) "
    f"vs K=17 W={rows_q7[17][2]:,d}, K=19 W={rows_q7[19][2]:,d}"
)

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FI ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
