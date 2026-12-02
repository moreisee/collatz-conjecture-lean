#!/usr/bin/env python3
"""
Report FK (ONE-MILLION SIGN [3..1,000,001] MILESTONE!!):
  [FK1] S_{25} Pair Coalescence Under D_t = 0 (MC 1,000 x 1,500-bit)
        & mod 25 (|lam_3| = 0.5148) vs mod 5 (|lam_2| = 0.7007) Mixing Inside S_{25}.
  [FK2] Unbounded m = 32 [21..31] ([5..31] closure), m = 33 [5..19],
        & Exact Finite-Orbit Direct-Return 11x +- 1 (<= 1,500) and 13x +- 1 (<= 800).
  [FK3] ONE-MILLION SIGN MILESTONE [900,003..1,000,001] (50,000 Moduli, 100,000 Signs, m <= 5)
        -> CLOSES 500,000 ODD MODULI = 1,000,000 SIGNS [3..1,000,001]!!
  [FK4] Route-C [4,003..4,251] (B = 12 -> 13 / E = 76 -> 79 Crossing at a = 4,096)
        & 3x + 1 OPT K = 17 -> 18 Transition Across C.K in [12,275..14,935].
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
print("REPORT FK: S_25 COALESCENCE & mod 25, m=32/33 & DR 11x<=1500/13x<=800, 1M SIGNS!, & [4003..4251]/OPT18")
print("=" * 102)


# =============================================================================
# [FK1] S_{25} PAIR COALESCENCE (D_t = 0) & mod 25 vs mod 5 MIXING
# =============================================================================
print("\n[FK1] S_{25} PAIR COALESCENCE (MC 1,000 x 1,500-BIT, D_t == 0) & mod 25 vs mod 5 MIXING")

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

rng = random.Random(20261205)
chosen = rng.sample(range(2 * len(res24)), 1000)
coal_cnt = dt0_ok = dt_nonzero = 0
coal_steps = []
for ix in chosen:
    r25 = int(res24[ix >> 1]) + ((ix & 1) << 24)
    upper = rng.getrandbits(1474) | (1 << 1474)
    a = (upper << 25) | r25
    b = a + 1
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
            coal_cnt += 1
            coal_steps.append(t)
            if oa == ob:
                dt0_ok += 1
            else:
                dt_nonzero += 1
            break

assert coal_cnt > 300 and dt_nonzero == 0 and dt0_ok == coal_cnt
print(
    f"  * S_25 pair coalescence (x, x+1; n=1,000, 1,500-bit, t<=1,000): {coal_cnt}/1,000 ({coal_cnt/1000.0:.4f} vs uncond ~0.70), "
    f"D_t==0: {dt0_ok}/{coal_cnt} (100%, nonzero={dt_nonzero}), med_t={float(np.median(coal_steps)):.1f}, mean_t={float(np.mean(coal_steps)):.1f}"
)

inv2p25_25 = pow(1 << 25, -1, 25)
chosen2 = rng.sample(range(2 * len(res24)), 3000)
cnt5 = np.zeros((21, 5), dtype=float)
cnt25 = np.zeros((21, 25), dtype=float)
for ix in chosen2:
    r25 = int(res24[ix >> 1]) + ((ix & 1) << 24)
    upper = rng.getrandbits(974) | (1 << 974)
    xr = (upper << 25) | r25
    d = ((1 - xr) * inv2p25_25) % 25
    cur = xr + (d << 25)
    cnt5[0, cur % 5] += 1
    cnt25[0, cur % 25] += 1
    for t in range(1, 21):
        cur = ((3 * cur + 1) >> 1) if (cur & 1) else (cur >> 1)
        cnt5[t, cur % 5] += 1
        cnt25[t, cur % 25] += 1


def dkl_tv(cnt, mod):
    p = cnt / 3000.0
    u = 1.0 / mod
    pnz = p[p > 0]
    return float(np.sum(pnz * np.log(pnz / u))), float(0.5 * np.sum(np.abs(p - u)))


r5 = {t: dkl_tv(cnt5[t], 5) for t in (4, 8, 12, 16, 20)}
r25 = {t: dkl_tv(cnt25[t], 25) for t in (4, 8, 12, 16, 20)}
assert r25[8][0] > r5[8][0] and r25[20][0] < 0.01
print("  * Inside S_25 mod 5  (|lam2|=0.7007, |lam3|=0.4919): " + ", ".join(f"t={t}:{r5[t][0]:.5f}({r5[t][1]:.4f})" for t in (4, 8, 12, 16, 20)))
print("  * Inside S_25 mod 25 (|lam2|=0.7007, |lam3|=0.5148): " + ", ".join(f"t={t}:{r25[t][0]:.5f}({r25[t][1]:.4f})" for t in (4, 8, 12, 16, 20)))


# =============================================================================
# [FK2] m=32 [21..31], m=33 [5..19], & DR 11x+-1 (<=1,500), 13x+-1 (<=800)
# =============================================================================
print("\n[FK2] UNBOUNDED m = 32 [21..31], m = 33 [5..19], & EXACT DR 11x +- 1 (<=1,500), 13x +- 1 (<=800)")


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


mb32, bg32, p32, s32, f32 = unbounded_m_sweep(range(21, 32, 2), 32)
mb33, bg33, p33, s33, f33 = unbounded_m_sweep(range(5, 20, 2), 33)
assert p32 == [] and s32 == [] and f32 == [] and p33 == [] and f33 == []
assert s33 == [("5x+1", 3, (13, 33, 83)), ("5x+1", 3, (17, 43, 27))]
print(f"  * m=32 [21..31] (6 moduli, 12 signs -> [5..31] closure!): max_B_min={mb32}, B>1={bg32}, 0 primitive 32-cycles (sub=[], 0 {{1}})")
print(f"  * m=33 [5..19]  (8 moduli, 16 signs): max_B_min={mb33}, B>1={bg33}, 0 primitive 33-cycles (sub=5x+1 3-cyc repeats, 0 {{1}})")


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


dr11 = check_dr_fast(11, 1500, 14, 6, 34)
dr13 = check_dr_fast(13, 800, 14, 5, 35)
assert dr11["11x+1"][3] == [] and dr11["11x-1"][3] == []
assert dr13["13x+1"][3] == [] and dr13["13x-1"][3] == []
print(
    f"  * DR 11x+-1 (<=1,500): 11x+1 B_max={dr11['11x+1'][0]:,d}(k={dr11['11x+1'][1]},K={dr11['11x+1'][2]}) EMPTY; "
    f"11x-1 B_max={dr11['11x-1'][0]:,d}(k={dr11['11x-1'][1]},K={dr11['11x-1'][2]}) EMPTY!"
)
print(
    f"  * DR 13x+-1 (<=800):   13x+1 B_max={dr13['13x+1'][0]:,d}(k={dr13['13x+1'][1]},K={dr13['13x+1'][2]}) EMPTY; "
    f"13x-1 B_max={dr13['13x-1'][0]:,d}(k={dr13['13x-1'][1]},K={dr13['13x-1'][2]}) EMPTY!"
)


# =============================================================================
# [FK3] ONE-MILLION SIGN MILESTONE [900,003..1,000,001] (500K MODULI = 1M SIGNS!)
# =============================================================================
print("\n[FK3] ONE-MILLION SIGN MILESTONE [900,003..1,000,001] (50,000 MODULI, 100,000 SIGNS, m <= 5)")
bgt1_1m, cycs_1m = [], []
for a in range(900003, 1000002, 2):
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
            bgt1_1m.append((f"{a}x+1", m, k0, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur + 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == k0 and x0 == min(seen):
                    cycs_1m.append((f"{a}x+1", m, x0))
        if (a - 1) ** m <= p21:
            b = 2
            while (a * b - 1) ** m <= p21 * (b ** m):
                b += 1
            bgt1_1m.append((f"{a}x-1", m, k0 - 1, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur - 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == (k0 - 1) and x0 == min(seen):
                    cycs_1m.append((f"{a}x-1", m, x0))

assert cycs_1m == [] and bgt1_1m == [("912839x-1", 5, 99, 2)]
print(
    f"  * [900,003..1,000,001]: B_min>1 ONLY at {bgt1_1m} -> ALL 100,000/100,000 EMPTY (ZERO cycles even {{1}}!),"
)
print("    CLOSING 500,000 ODD MODULI = 1,000,000 (ONE MILLION!!) SIGNS [3..1,000,001]!!")


# =============================================================================
# [FK4] ROUTE-C [4,003..4,251] (B=12->13 CROSSING!) & 3x+1 OPT K=17->18 TABLE
# =============================================================================
print("\n[FK4] ROUTE-C [4,003..4,251] (B=12->13 / E=76->79 CROSSING AT 4,096!) & 3x+1 OPT K=17->18 [12,275..14,935]")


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
cnt12 = cnt13 = new_p = comp_max_pf = max_Ksm = max_br = max_e = max_st = 0
max_T = (0, "")
over_s55, ones, top_q = [], [], []

for a in range(4003, 4252, 2):
    Ba = a.bit_length()
    Ea = 40 + 3 * Ba
    k0 = (1 << Ea) - 1
    if Ba == 12:
        cnt12 += 1
    else:
        cnt13 += 1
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
        assert cur_end >= k0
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
            sg_ch = "+" if Tp >= Tm else "-"
            max_T = (max(Tp, Tm), f"{a}x{sg_ch}1 (m={m})")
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
                        ones.append((f"{a}x{'+' if sgn > 0 else '-'}1", m, x0))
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
assert cnt12 == 47 and cnt13 == 78 and over_s55 == []
assert ones == [("4095x+1", 1, 1), ("4095x+1", 2, 1), ("4095x+1", 3, 1), ("4097x-1", 1, 1), ("4097x-1", 2, 1), ("4097x-1", 3, 1)]
assert max_Ksm == 3215 and max_br == 7 and max_e == 699 and max_T == (2304, "4167x+1 (m=3)") and max_st == 20 and comp_max_pf == 1409
print(
    f"  * Route-C [4,003..4,251] (125 moduli = 750 cases: {cnt12} at B=12/E=76 -> {cnt13} at B=13/E=79 crossing at 4,096):"
)
print(
    f"    - 0/750 non-{{1}} (ONLY {{1}} at 4095x+1 & 4097x-1, m=1..3; 744/750 EMPTY); 0/375 fail SCALE55 (max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]})"
)
print(
    f"    - {new_p} new primes + {125-new_p} composites (max_pf={comp_max_pf}); max K_sm={max_Ksm}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
)
print(f"    - top q>1e26: {[(a, f'{q:.3e}') for q, a in top_q[:6]]}")

s3 = build_ax_sieve(3, 1, 19)
opt_rows = []
for ck_lim, B in ((12275, 13816735), (12940, 17304877), (13605, 22372510), (14270, 30406456), (14271, 45088847), (14935, 45088847)):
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
    opt_rows.append((ck_lim, B, ok_k, rows))

assert opt_rows[3][2] == 17 and opt_rows[4][2] == 18 and opt_rows[5][2] == 18
print("  * 3x+1 OPT K=17->18 exact flip table (razor flip at C.K=14,271, B=45,088,847!):")
for ck, B, ok_k, rows in opt_rows:
    print(
        f"    C.K<={ck:5d} (B={B:10,d}): OPT K={ok_k} | "
        + ", ".join(f"K={K}:nest={rows[K][0]:,d}/W={rows[K][1]:,d}" for K in (17, 18, 19))
    )

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FK ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
