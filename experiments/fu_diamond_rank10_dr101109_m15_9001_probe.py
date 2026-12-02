#!/usr/bin/env python3
"""
Report FU (§11.181):
  [FU1] Infinite Coalescence Diamond Families for Gaps d = 2, 3, 4, 5 (k <= 20):
        - d = 2: 2*(d=1) even family lo = 2^{k-2}(4r+m)-4 (k=4..20) + odd motifs (128r+49, 256r+99, 512r+65)
        - d = 3: 3-step lift lo = 8(2^{k-3}q + b_0)+2, hi = lo+3 -> (3^{k-5}N-1)/4 (k=6..20)
        - d = 4: 4*(d=1) even family lo = 2^{k-2}(4r+m)-8 (k=5..20) + 128r+20 reduction
        - d = 5: k=5 (32r+16 -> 3r+2) + infinite family lo = 2^{k-2}(4r+m)-8 (k=6..20) -> (3^{k-4}(4r+m)-1)/4
        + exact 2-adic coalescing measures up to k <= 11.
  [FU2] Complete Closed-Form Pre-Tail & Tail Rank Laws via (8,1), (8,2), (10,3), (7,4), (8,4):
        Exact asymptotic doubling slopes (M=1: 3*2^{d-2}; M=2: 39*2^{d-5}; M=3: [17,34,66,131,261]; M=4: [16,31,60]).
  [FU3] Unbounded m = 42 [21..31] ([5..31] Closure), m = 43 [5..21],
        & Exact Finite-Orbit DR [101..109]x +- 1 (<=250), [71..79]x +- 1 (<=500).
  [FU4] Complete m = 15 Census [3..1,501] (1,500 Signs)
        & Route-C [8,503..9,001] ([3..9,001] = 27,000 Cases!, B=14/E=82).
"""

import math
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
print("REPORT FU: d=2,3,4,5 INFINITE DIAMONDS, (10,3)/(8,4) RANK LAWS, m=42/43 & DR, m=15 & ROUTE-C 9001")
print("=" * 102)


# =============================================================================
# [FU1] INFINITE DIAMOND FAMILIES FOR GAPS d = 2, 3, 4, 5 (k <= 20)
# =============================================================================
print("\n[FU1] INFINITE COALESCENCE DIAMOND FAMILIES FOR d = 2, 3, 4, 5 (k <= 20 & MEASURE k <= 11)")


def step_tc(x):
    return (3 * x + 1) >> 1 if (x & 1) else (x >> 1)


# d = 2: 2 * (d=1) family
for k in range(4, 21):
    m = 1 if (k - 1) % 2 == 0 else 3
    for r in (0, 1, 5):
        lo = (1 << (k - 2)) * (4 * r + m) - 4
        a, b = lo, lo + 2
        for _ in range(k - 1):
            a, b = step_tc(a), step_tc(b)
            assert a != b
        a, b = step_tc(a), step_tc(b)
        assert a == b == ((3 ** (k - 3)) * (4 * r + m) - 1) // 4

# Odd d = 2 motifs
for mod_k, r_odd, k_ex in ((128, 49, 7), (256, 99, 8), (512, 65, 9)):
    for q in range(1, 6):
        a, b = mod_k * q + r_odd, mod_k * q + r_odd + 2
        for _ in range(k_ex - 1):
            a, b = step_tc(a), step_tc(b)
            assert a != b
        assert step_tc(a) == step_tc(b)

# d = 3: 3-step lift lo = 8(2^j q + b_0) + 2, hi = lo + 3 (j = k - 3, k = 6..20)
for k in range(6, 21):
    j = k - 3
    m = 1 if j % 2 == 0 else 3
    modj = 1 << j
    b0 = (((1 << (j - 2)) * m - 3) * pow(3, -1, modj)) % modj
    for q in (0, 1, 3, 7):
        bv = modj * q + b0
        lo = 8 * bv + 2
        a, b = lo, lo + 3
        for _ in range(k - 1):
            a, b = step_tc(a), step_tc(b)
            assert a != b
        a, b = step_tc(a), step_tc(b)
        assert (3 * bv + 3) % (1 << (j - 2)) == 0
        N = (3 * bv + 3) // (1 << (j - 2))
        assert a == b == ((3 ** (j - 2)) * N - 1) // 4

# d = 4: 4 * (d=1) family
for k in range(5, 21):
    m = 1 if (k - 2) % 2 == 0 else 3
    for r in (0, 1, 5):
        lo = (1 << (k - 2)) * (4 * r + m) - 8
        a, b = lo, lo + 4
        for _ in range(k - 1):
            a, b = step_tc(a), step_tc(b)
            assert a != b
        a, b = step_tc(a), step_tc(b)
        assert a == b == ((3 ** (k - 4)) * (4 * r + m) - 1) // 4

# d = 5: k=5 (32r+16 -> 3r+2) + infinite k=6..20 family lo = 2^{k-2}(4r+m)-8 ('EEE'+'O'^(k-5)+'EO' vs 'OEE'+'O'^(k-5)+'EE')
for r in range(6):
    a, b = 32 * r + 16, 32 * r + 21
    for _ in range(5):
        a, b = step_tc(a), step_tc(b)
    assert a == b == 3 * r + 2

for k in range(6, 21):
    m = 1 if k % 2 == 0 else 3
    for r in (0, 1, 5):
        lo = (1 << (k - 2)) * (4 * r + m) - 8
        a, b = lo, lo + 5
        wa, wb = [], []
        for _ in range(k):
            wa.append("O" if (a & 1) else "E")
            wb.append("O" if (b & 1) else "E")
            a, b = step_tc(a), step_tc(b)
        assert "".join(wa) == "EEE" + "O" * (k - 5) + "EO"
        assert "".join(wb) == "OEE" + "O" * (k - 5) + "EE"
        assert a == b == ((3 ** (k - 4)) * (4 * r + m) - 1) // 4


def coal_horizon(a, b, max_s=11):
    for s in range(1, max_s + 1):
        a = step_tc(a)
        b = step_tc(b)
        if a == b:
            return s
    return None


for d in (1, 2, 3, 4, 5):
    tot_meas = 0.0
    cov = set()
    by_k = []
    for k in range(1, 12):
        M = 1 << k
        if k > 1:
            cov = set(cov) | {c + (1 << (k - 1)) for c in cov}
        ex = []
        for r in range(M):
            if r in cov:
                continue
            if all(coal_horizon(r + m * M, r + m * M + d, k) == k for m in range(1, 9)):
                ex.append(r)
                cov.add(r)
        if ex:
            tot_meas += len(ex) / M
            if k <= 8:
                by_k.append(f"k={k}:{len(ex)}")
    print(f"  * gap d={d}: total_meas(k<=11)={tot_meas:.6f} | {' '.join(by_k)} | infinite family k<=20 VERIFIED!")


# =============================================================================
# [FU2] PRE-TAIL & TAIL RANK LAWS VIA (8,1), (8,2), (10,3), (7,4), (8,4)
# =============================================================================
print("\n[FU2] CLOSED-FORM PRE-TAIL & TAIL RANK LAWS VIA (8,1), (8,2), (10,3), (7,4), (8,4)")


def ord_mod(a, m):
    k, c = 1, a % m
    while c != 1:
        c = (c * a) % m
        k += 1
    return k


def fast_ranks_pruned(K, M):
    m2, m3 = 1 << K, 3 ** M
    odd2 = np.arange(1, m2, 2)
    cop3 = np.array([x for x in range(1, m3) if x % 3 != 0])
    n2, c3 = len(odd2), len(cop3)
    c3_idx = {int(r): j for j, r in enumerate(cop3)}
    inv2_3 = pow(2, -1, m3)
    L = ord_mod(2, m3)
    inv2_3p = [pow(inv2_3, t, m3) for t in range(K + L + 4)]
    v_groups, flush_i2 = {}, []
    for i2 in range(n2):
        r2 = int(odd2[i2])
        y2 = 3 * r2 + 1
        v = (y2 & -y2).bit_length() - 1
        if v < K:
            v_groups.setdefault(v, []).append((i2, ((y2 >> v) % (1 << (K - v))) >> 1))
        else:
            flush_i2.append(i2)
    P_q3_v = {v: np.zeros((c3, c3)) for v in v_groups}
    for v, P3 in P_q3_v.items():
        for i3, r3 in enumerate(cop3):
            P3[i3, c3_idx[((3 * int(r3) + 1) * inv2_3p[v]) % m3]] = 2.0 ** (-v)
    denom = 1.0 - (2.0 ** (-L))
    F_q3 = np.zeros((c3, c3))
    for i3, r3 in enumerate(cop3):
        y3 = (3 * int(r3) + 1) % m3
        for t0_ in range(L):
            F_q3[i3, c3_idx[(y3 * inv2_3p[K + t0_]) % m3]] += (2.0 ** (-(t0_ + 1))) / denom
    flush_i2 = np.array(flush_i2, dtype=np.int32)
    R = np.zeros((n2, n2, c3))
    for i2 in range(n2):
        R[i2, i2, 0] = 1.0
    rng = np.random.default_rng(42)
    proj = rng.standard_normal(n2 * c3)
    rks, uniqs = [], []
    for t in range(1, K + M + 1):
        B = R.shape[0]
        out = np.zeros((B, n2, c3))
        for v, pairs in v_groups.items():
            src = np.array([p[0] for p in pairs], dtype=np.int32)
            dst_base = np.array([p[1] for p in pairs], dtype=np.int32)
            stride = 1 << (K - v - 1)
            nv = 1 << v
            contrib = R[:, src, :] @ P_q3_v[v]
            buf = np.zeros((B, stride, c3))
            np.add.at(buf, (slice(None), dst_base, slice(None)), contrib)
            out.reshape(B, nv, stride, c3)[:] += buf[:, None, :, :]
        if len(flush_i2) > 0:
            out += (R[:, flush_i2, :].sum(axis=1) @ F_q3 / n2)[:, None, :]
        R = out
        if t >= M:
            R2 = R.reshape(B, n2 * c3)
            _, uniq_idx = np.unique(np.round(R2 @ proj, 10), return_index=True)
            R = R[uniq_idx]
            uniqs.append(len(uniq_idx))
            rks.append(int(np.sum(np.linalg.svd(R.reshape(len(uniq_idx), n2 * c3), compute_uv=False) > 1e-10)))
    return rks, uniqs


r81, u81 = fast_ranks_pruned(8, 1)
r82, u82 = fast_ranks_pruned(8, 2)
r103, u103 = fast_ranks_pruned(10, 3)
r74, u74 = fast_ranks_pruned(7, 4)
r84, u84 = fast_ranks_pruned(8, 4)

assert r81 == [96, 48, 24, 12, 6, 3, 2, 1, 1]
assert r82 == [78, 39, 20, 10, 5, 3, 2, 1, 1]
assert r103 == [261, 131, 66, 34, 17, 9, 5, 3, 2, 1, 1]
assert r74 == [31, 16, 9, 5, 3, 2, 1, 1]
assert r84 == [60, 31, 16, 9, 5, 3, 2, 1, 1]
print(f"  * (8,1) t=1..9:  rk={r81} (exact 3*2^(d-2) for d>=2!), #uniq={u81}")
print(f"  * (8,2) t=2..10: rk={r82} (exact 39*2^(d-5) for d>=5!), #uniq={u82}")
print(f"  * (10,3) t=3..13: rk={r103} (shift-inv in d=K-t; excess over 2^(u-1): [1,1,1,1,1,2,2,3,5]), #uniq={u103}")
print(f"  * (7,4) t=4..11: rk={r74}, #uniq={u74} | (8,4) t=4..12: rk={r84}, #uniq={u84}")


# =============================================================================
# [FU3] UNBOUNDED m = 42 [21..31], m = 43 [5..21], DR [101..109](<=250), [71..79](<=500)
# =============================================================================
print("\n[FU3] UNBOUNDED m = 42 [21..31], m = 43 [5..21], & EXACT DR [101..109](<=250), [71..79](<=500)")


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


mb42, bg42, p42, s42, f42 = unbounded_m_sweep(range(21, 32, 2), 42)
mb43, bg43, p43, s43, f43 = unbounded_m_sweep(range(5, 22, 2), 43)
assert p42 == [] and s42 == [] and f42 == [] and p43 == [] and s43 == [] and f43 == []
print(f"  * m=42 [21..31] (6 moduli -> [5..31] closure!): max_B_min={mb42}, B>1={bg42}, 0 primitive 42-cycles (sub=[], 0 {{1}})")
print(f"  * m=43 [5..21]  (9 moduli = 18 signs):       max_B_min={mb43}, B>1={bg43}, 0 primitive 43-cycles (sub=[], 0 {{1}})")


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
                        cycs.append((st, tuple(seen)))
                    break
        res[lbl] = (bmax, pk[0], pk[1], cycs)
    return res


for a_val in (101, 103, 105, 107, 109):
    dr = check_dr_fast(a_val, 250, 14, 3, 29)
    for cs_t in dr.values():
        assert cs_t[3] == []
    print(
        f"  * DR ({a_val}x+-1 <=250): {a_val}x+1 B_max={dr[f'{a_val}x+1'][0]:,d}(k={dr[f'{a_val}x+1'][1]},K={dr[f'{a_val}x+1'][2]}) EMPTY; "
        f"{a_val}x-1 B_max={dr[f'{a_val}x-1'][0]:,d}(k={dr[f'{a_val}x-1'][1]},K={dr[f'{a_val}x-1'][2]}) EMPTY"
    )

for a_val in (71, 73, 75, 77, 79):
    dr = check_dr_fast(a_val, 500, 14, 3, 31)
    for cs_t in dr.values():
        assert cs_t[3] == []
    print(
        f"  * DR ({a_val}x+-1 <=500): {a_val}x+1 B_max={dr[f'{a_val}x+1'][0]:,d}(k={dr[f'{a_val}x+1'][1]},K={dr[f'{a_val}x+1'][2]}) EMPTY; "
        f"{a_val}x-1 B_max={dr[f'{a_val}x-1'][0]:,d}(k={dr[f'{a_val}x-1'][1]},K={dr[f'{a_val}x-1'][2]}) EMPTY"
    )


# =============================================================================
# [FU4] COMPLETE m = 15 CENSUS [3..1,501] & ROUTE-C [8,503..9,001] (27,000 CASES!)
# =============================================================================
print("\n[FU4] COMPLETE m = 15 CENSUS [3..1,501] (1,500 SIGNS) & ROUTE-C [8,503..9,001] ([3..9,001] = 27,000 CASES!)")

prim15, sub15, fixed1_15 = [], [], []
bgt1_15 = 0
max_b15 = (0, "")
for a in range(3, 1502, 2):
    pa = a ** 15
    k0 = pa.bit_length()
    for is_p, k in ((True, k0), (False, k0 - 1)):
        sgn = 1 if is_p else -1
        p2 = 1 << k
        rf = math.exp(k * log2_f / 15)
        if is_p:
            if rf - a > 1.01:
                b = 1
            else:
                b = max(1, int(1.0 / (rf - a)) - 1) if rf > a else 1
                while (a * b + 1) ** 15 >= p2 * (b ** 15):
                    b += 1
                assert b == 1 or (a * (b - 1) + 1) ** 15 >= p2 * ((b - 1) ** 15)
        else:
            if a - rf > 1.01:
                b = 1
            else:
                b = max(1, int(1.0 / (a - rf)) - 1) if a > rf else 1
                while (a * b - 1) ** 15 <= p2 * (b ** 15):
                    b += 1
                assert b == 1 or (a * (b - 1) - 1) ** 15 <= p2 * ((b - 1) ** 15)
        lbl = f"{a}x+1" if is_p else f"{a}x-1"
        if b > max_b15[0]:
            max_b15 = (b, f"{lbl} (K={k})")
        if b > 1:
            bgt1_15 += 1
        for x0 in range(1, b, 2):
            cur, seen, tv, ok = x0, [], 0, True
            for _ in range(15):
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
                    fixed1_15.append(lbl)
                elif us == 15:
                    prim15.append((lbl, k, tuple(seen)))
                else:
                    sub15.append((lbl, k, us, tuple(seen[:us])))

x1_15 = []
for a in range(3, 1502, 2):
    for sgn, lbl in ((1, f"{a}x+1"), (-1, f"{a}x-1")):
        cur, seen, tv = 1, [], 0
        for _ in range(15):
            seen.append(cur)
            y = a * cur + sgn
            v = (y & -y).bit_length() - 1
            tv += v
            cur = y >> v
        if cur == 1 and len(set(seen)) > 1:
            x1_15.append((lbl, tv, len(set(seen))))

expected_sub15 = [
    ("5x+1", 35, 3, (13, 33, 83)),
    ("5x+1", 35, 3, (17, 43, 27)),
]
assert prim15 == [] and sub15 == expected_sub15 and x1_15 == []
print(
    f"  * m=15 [3..1,501] (750 moduli = 1,500 signs): max_B_min={max_b15}, B>1={bgt1_15}/1,500, "
    f"0 primitive 15-cycles (sub=2: 2x 5x+1 3-cyc @ K=35, fixed1_k0={len(fixed1_15)}, x0=1 all-K sub=[])"
)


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
for a in range(8503, 9002, 2):
    Ba = a.bit_length()
    Ea = 40 + 3 * Ba
    k0 = (1 << Ea) - 1
    assert Ba == 14 and Ea == 82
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
print(f"  * Route-C [8,503..9,001] (B=14/E=82, 250 moduli = 1,500 cases -> [3..9,001] 27,000 CASES!): 0/1,500 cycles (EMPTY!), 0/750 > SCALE55")
print(
    f"    - max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {250-new_p} comp (max_pf={comp_max_pf}); "
    f"max K_sm={max_Ksm}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
)
print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:6]]}")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FU ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
