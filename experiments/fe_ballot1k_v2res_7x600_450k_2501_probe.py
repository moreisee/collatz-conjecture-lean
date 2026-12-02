#!/usr/bin/env python3
"""
Report FE (450,000-Sign Milestone [3..450,001] & Ballot K = 1,000!!):
  [FE1] Ballot Exponent Convergence Through K = 1,000 ([400..1,000]: alpha -> 1.5)
        & Generalized v = 2 Fourier Resonance Tr(C_p(p-4)^2) - Tr(C_p(p+4)^2) = p/16.
  [FE2] Unbounded m = 26 [21..31] (Closes [5..31]), m = 27 [5..19],
        Direct-Return 7x +- 1 (1 <= C.K <= 600, B=346,631) & 11x +- 1 (1 <= C.K <= 500).
  [FE3] 450,000-Sign Milestone [400,003..450,001] (25,000 Moduli, 50,000 Signs, m <= 5 Unbounded).
  [FE4] 3x+1 C.K <= 12,275 (B = 13,816,735, OPT K = 17, max_st = 181, max_v = 26)
        & Complete Route-C [2,253..2,501] Census (125 Moduli = 750 Cases, B = 12 / E = 76).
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

print("=" * 102)
print("REPORT FE: BALLOT K=1000 & v=2 TRACE LAW, m=26/27 & DR 7x<=600/11x<=500, 450K SIGNS, & 12.2K/2501")
print("=" * 102)


# =============================================================================
# [FE1] BALLOT EXPONENT TO K=1,000 & v=2 RESONANCE TRACE LAW (p-4 vs p+4)
# =============================================================================
print("\n[FE1] BALLOT EXPONENT CONVERGENCE THROUGH K = 1,000 & GENERALIZED v = 2 RESONANCE (p-4 vs p+4)")

r_min = [0] * 1001
cur_r, p3, p2 = 0, 1, 1
for s in range(1, 1001):
    p2 <<= 1
    while p3 < p2:
        cur_r += 1
        p3 *= 3
    r_min[s] = cur_r

states_d = {0: 1}
dp = {}
for s in range(1, 1001):
    rm = r_min[s]
    nxt = {}
    for o, cnt in states_d.items():
        if o >= rm:
            nxt[o] = nxt.get(o, 0) + cnt
        if o + 1 >= rm:
            nxt[o + 1] = nxt.get(o + 1, 0) + cnt
    states_d = nxt
    dp[s] = sum(states_d.values())

t_star = math.log(math.log(2.0) / math.log(1.5)) / math.log(3.0)
rho_star = 0.5 * (2.0 ** (-t_star) + 1.5 ** t_star)
ln_rho = math.log(rho_star)
ln2_f = math.log(2.0)


def ln_sig(K):
    v = dp[K]
    bl = v.bit_length()
    if bl > 500:
        sh = bl - 500
        return math.log(v >> sh) + (sh - K) * ln2_f
    return math.log(v) - K * ln2_f


fits_fe1 = {}
for lo, hi in ((400, 700), (700, 1000), (400, 1000)):
    ks = np.arange(lo, hi + 1, dtype=float)
    ys = np.array([ln_sig(K) - K * ln_rho for K in range(lo, hi + 1)])
    sl, ic = np.polyfit(np.log(ks), ys, 1)
    fits_fe1[(lo, hi)] = (-float(sl), math.exp(float(ic)))

halving = {K: math.exp((ln_sig(K) - ln_sig(K // 2)) / (K // 2)) for K in (400, 600, 800, 1000)}
assert 1.45 < fits_fe1[(700, 1000)][0] < 1.48 and 0.9635 < halving[1000] < 0.965907
print(
    f"  * Exact DP K=1,000: sigma_1000 = {math.exp(ln_sig(1000)):.6e} | "
    + " -> ".join(f"[{lo}..{hi}]: alpha={a:.5f} (C={c:.4f})" for (lo, hi), (a, c) in fits_fe1.items())
)
print(
    f"  * (sigma_K / sigma_{{K/2}})^(2/K) drift toward rho_*={rho_star:.6f}: "
    + " -> ".join(f"K={K}: {v:.6f}" for K, v in halving.items())
)


def syr_P(p, a, b=1):
    visited = np.zeros(p, dtype=bool)
    visited[0] = True
    Q0 = np.zeros((p, p), dtype=np.float64)
    Q0[0, 0] = 1.0
    for s in range(1, p):
        if not visited[s]:
            orb = []
            c = s
            while not visited[c]:
                visited[c] = True
                orb.append(c)
                c = (2 * c) % p
            L = len(orb)
            vs = np.empty(L, dtype=np.int64)
            vs[0] = L
            vs[1:] = L - np.arange(1, L)
            mask = vs <= 1070
            row0 = np.zeros(L, dtype=np.float64)
            row0[mask] = np.ldexp(1.0, -vs[mask])
            if L <= 1020:
                row0 /= (1.0 - np.ldexp(1.0, -L))
            oa = np.array(orb)
            idx = np.arange(L)
            Q0[np.ix_(oa, oa)] = row0[(idx[None, :] - idx[:, None]) % L]
    return Q0[(a * np.arange(p) + b) % p, :]


for p in (17, 29, 37, 43):
    Cm4 = syr_P(p, p - 4, 1) - np.ones((p, p)) / p
    Cp4 = syr_P(p, p + 4, 1) - np.ones((p, p)) / p
    tr_m4 = float(np.trace(Cm4 @ Cm4))
    tr_p4 = float(np.trace(Cp4 @ Cp4))
    diff = tr_m4 - tr_p4
    assert abs(diff - p / 16.0) < 0.01
    print(
        f"  * v=2 Trace Law p={p:2d}: a=p-4 Tr(C^2)={tr_m4:+.5f} ((p-3)/16={(p-3)/16:+.5f}) | "
        f"a=p+4 Tr(C^2)={tr_p4:+.5f} (-3/16=-0.18750) | diff={diff:.5f} == p/16 ({p/16:.5f})"
    )


# =============================================================================
# [FE2] m=26 [21..31], m=27 [5..19], & DR 7x+-1 (<=600), 11x+-1 (<=500)
# =============================================================================
print("\n[FE2] UNBOUNDED m = 26 [21..31], m = 27 [5..19], & DR 7x +- 1 (<=600), 11x +- 1 (<=500)")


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


mb26, bg26, p26, s26, f26 = unbounded_m_sweep(range(21, 32, 2), 26)
mb27, bg27, p27, s27, f27 = unbounded_m_sweep(range(5, 20, 2), 27)
assert p26 == [] and s26 == [] and f26 == [] and p27 == []
print(f"  * m=26 [21..31] (6 moduli, 12 signs -> [5..31] closure!): max_B_min={mb26}, B>1={bg26}, 0 primitive 26-cycles (sub=[], 0 {{1}})")
print(f"  * m=27 [5..19]  (8 moduli, 16 signs): max_B_min={mb27}, B>1={bg27}, 0 primitive 27-cycles (sub={s27}, f1={f27})")


def build_a_sieve_and_tables(a, sgn, max_stp):
    cur_s = [1]
    s_dict = {}
    for K in range(1, 17):
        M = 1 << K
        cands = cur_s if K == 1 else (cur_s + [r + (M >> 1) for r in cur_s])
        nxt = []
        for r in cands:
            c, d = M, r
            dropped = False
            while (c & 1) == 0:
                yc, yd = a * c, a * d + sgn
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
        cur_s = nxt
        if K in (10, 12, 14, 16):
            s_dict[K] = np.array(cur_s, dtype=np.uint64)
    B_MAC = 14
    N_MAC = 1 << B_MAC
    tab_s = np.zeros(N_MAC, dtype=np.int32)
    tab_tv = np.zeros(N_MAC, dtype=np.int32)
    tab_coef = np.ones(N_MAC, dtype=np.uint64)
    tab_add = np.zeros(N_MAC, dtype=np.uint64)
    t1_s = np.zeros(N_MAC, dtype=np.int32)
    t1_tv = np.zeros(N_MAC, dtype=np.int32)
    t1_coef = np.ones(N_MAC, dtype=np.uint64)
    t1_add = np.zeros(N_MAC, dtype=np.uint64)
    for r in range(1, N_MAC, 2):
        xc, tv, s = r, 0, 0
        for stp in range(1, max_stp + 1):
            y = a * xc + sgn
            v = (y & -y).bit_length() - 1
            if tv + v < B_MAC:
                tv += v
                s = stp
                xc = y >> v
                if stp == 1:
                    t1_s[r] = 1
                    t1_tv[r] = tv
                    t1_coef[r] = a << (B_MAC - tv)
                    t1_add[r] = xc
            else:
                break
        if s > 0:
            tab_s[r] = s
            tab_tv[r] = tv
            tab_coef[r] = (a ** s) << (B_MAC - tv)
            tab_add[r] = xc
    return s_dict, (B_MAC, N_MAC - 1, tab_s, tab_tv, tab_coef, tab_add, t1_s, t1_tv, t1_coef, t1_add, max_stp)


def run_ax_chunked(a, xs_all, target_steps, K_exact, sgn, tables):
    B_MAC, BMASK, tab_s, tab_tv, tab_coef, tab_add, t1_s, t1_tv, t1_coef, t1_add, max_stp = tables
    BASE = 35
    MASK35 = np.uint64((1 << BASE) - 1)
    MAX_BITS = K_exact + 24
    hits, py_cands = 0, []
    CH = 16384
    for st_i in range(0, len(xs_all), CH):
        xs_arr = xs_all[st_i : st_i + CH]
        N = len(xs_arr)
        max_L = (MAX_BITS + BASE - 1) // BASE + 1
        X = np.zeros((max_L, N), dtype=np.uint64)
        X[0] = xs_arr
        X0 = xs_arr.copy()
        steps = np.zeros(N, dtype=np.int32)
        tv = np.zeros(N, dtype=np.int32)
        act_L = 1
        while N > 0:
            rem = target_steps - steps
            r = X[0] & np.uint64(BMASK)
            use_m = rem >= max_stp
            s = np.where(use_m, tab_s[r], t1_s[r])
            dt = np.where(use_m, tab_tv[r], t1_tv[r])
            bad = s == 0
            if np.any(bad):
                for x0_b in X0[bad]:
                    py_cands.append(int(x0_b))
                keep = ~bad
                X, X0, steps, tv = X[:, keep], X0[keep], steps[keep], tv[keep]
                N = len(X0)
                if N == 0:
                    break
                r = X[0] & np.uint64(BMASK)
                rem = target_steps - steps
                use_m = rem >= max_stp
                s = np.where(use_m, tab_s[r], t1_s[r])
                dt = np.where(use_m, tab_tv[r], t1_tv[r])
            coef = np.where(use_m, tab_coef[r], t1_coef[r])
            add = np.where(use_m, tab_add[r], t1_add[r])
            need_L = min(act_L, int(MAX_BITS - np.min(tv)) // BASE + 1)
            carry = add
            for j in range(need_L):
                nxt_bits = (X[j + 1] & np.uint64(BMASK)) << np.uint64(BASE - B_MAC) if j + 1 < act_L else np.uint64(0)
                prod = ((X[j] >> np.uint64(B_MAC)) | nxt_bits) * coef + carry
                X[j] = prod & MASK35
                carry = prod >> np.uint64(BASE)
            if need_L == act_L and np.any(carry) and act_L < max_L:
                X[act_L] = carry & MASK35
                act_L += 1
            steps += s
            tv += dt
            keep_tv = tv <= K_exact
            if not np.all(keep_tv):
                X, X0, steps, tv = X[:, keep_tv], X0[keep_tv], steps[keep_tv], tv[keep_tv]
                N = len(X0)
                if N == 0:
                    break
            fin = steps == target_steps
            if np.any(fin):
                cand_hit = ((X[0, fin] & np.uint64(0xFFFFFF)) == (X0[fin] & np.uint64(0xFFFFFF))) & (tv[fin] == K_exact)
                if np.any(cand_hit):
                    for x0_h in X0[fin][cand_hit]:
                        py_cands.append(int(x0_h))
                keep = ~fin
                X, X0, steps, tv = X[:, keep], X0[keep], steps[keep], tv[keep]
                N = len(X0)
    for x0 in py_cands:
        cur, tv_c = x0, 0
        for _ in range(target_steps):
            y = a * cur + sgn
            v = (y & -y).bit_length() - 1
            tv_c += v
            cur = y >> v
        if cur == x0 and tv_c == K_exact:
            hits += 1
    return hits


M10, M12, M14, M16 = 1 << 10, 1 << 12, 1 << 14, 1 << 16
dr_summary = {}
for a_val, k_lim, max_stp in ((7, 600, 7), (11, 500, 5)):
    pa = 1
    rp, rm = [], []
    for k in range(1, k_lim + 1):
        pa *= a_val
        k0 = pa.bit_length()
        p20, p21 = 1 << k0, 1 << (k0 - 1)
        r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
        b0 = max(1, int(Decimal(1) / (r0 - a_val)) - 2)
        while (a_val * b0 + 1) ** k >= p20 * (b0 ** k):
            b0 += 1
        rp.append((k, k0, b0))
        r1 = (Decimal(k0 - 1) * ln2 / Decimal(k)).exp()
        b1 = max(1, int(Decimal(1) / (a_val - r1)) - 2)
        while (a_val * b1 - 1) ** k <= p21 * (b1 ** k):
            b1 += 1
        rm.append((k, k0 - 1, b1))

    for sgn, tbl, lbl in ((+1, rp, f"{a_val}x+1"), (-1, rm, f"{a_val}x-1")):
        pk = max(tbl, key=lambda t: t[2])
        bmax = pk[2]
        cycs = []
        if bmax > M14:
            sdict_a, tab_a = build_a_sieve_and_tables(a_val, sgn, max_stp)
            big = sorted([(b, k, K) for k, K, b in tbl if b > M16], reverse=True)
            for b, k, K in big:
                qs = np.arange(1, b // M16 + 1, dtype=np.uint64) * np.uint64(M16)
                xs = (qs[:, None] + sdict_a[16][None, :]).ravel()
                xs = xs[xs < b]
                assert run_ax_chunked(a_val, xs, k, K, sgn, tab_a) == 0
            mid = sorted([(b, k, K) for k, K, b in tbl if b > M14], reverse=True)
            for b, k, K in mid:
                hi_lim = min(b, M16)
                qs = np.arange(1, 4, dtype=np.uint64) * np.uint64(M14)
                xs = (qs[:, None] + sdict_a[14][None, :]).ravel()
                xs = xs[xs < hi_lim]
                assert run_ax_chunked(a_val, xs, k, K, sgn, tab_a) == 0
            s10, s12 = set(int(r) for r in sdict_a[10]), set(int(r) for r in sdict_a[12])
            py_lim = M14
        else:
            s10 = s12 = None
            py_lim = bmax
        stbl = sorted([(b, k) for k, _, b in tbl if b > 1])
        act = {k for _, k in stbl}
        idx = 0
        mk = max(act) if act else 0
        for x0 in range(1, py_lim, 2):
            while idx < len(stbl) and stbl[idx][0] <= x0:
                act.remove(stbl[idx][1])
                idx += 1
                mk = max(act) if act else 0
            if s12 is not None:
                if x0 >= M12:
                    if (x0 & (M12 - 1)) not in s12:
                        continue
                elif x0 >= M10:
                    if (x0 & (M10 - 1)) not in s10:
                        continue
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
        dr_summary[lbl] = (bmax, pk[0], pk[1], cycs)

assert dr_summary["7x+1"][3] == [(1, (1,))] and dr_summary["7x-1"][3] == []
assert dr_summary["11x+1"][3] == [] and dr_summary["11x-1"][3] == []
print(
    f"  * DR 7x+-1 (<=600): 7x+1 B_max={dr_summary['7x+1'][0]:,d}(k={dr_summary['7x+1'][1]},K={dr_summary['7x+1'][2]}) ONLY {{1}}; "
    f"7x-1 B_max={dr_summary['7x-1'][0]:,d}(k={dr_summary['7x-1'][1]},K={dr_summary['7x-1'][2]}) EMPTY!"
)
print(
    f"  * DR 11x+-1 (<=500): 11x+1 B_max={dr_summary['11x+1'][0]:,d}(k={dr_summary['11x+1'][1]},K={dr_summary['11x+1'][2]}) EMPTY; "
    f"11x-1 B_max={dr_summary['11x-1'][0]:,d}(k={dr_summary['11x-1'][1]},K={dr_summary['11x-1'][2]}) EMPTY!"
)


# =============================================================================
# [FE3] 450,000-SIGN MILESTONE [400,003..450,001] (25,000 MODULI, 50,000 SIGNS)
# =============================================================================
print("\n[FE3] 450,000-SIGN MILESTONE [400,003..450,001] (25,000 MODULI, 50,000 SIGNS, m <= 5 EXACT UNBOUNDED)")
bgt1_450k, cycs_450k = [], []
for a in range(400003, 450002, 2):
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
            bgt1_450k.append((f"{a}x+1", m, k0, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur + 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == k0 and x0 == min(seen):
                    cycs_450k.append((f"{a}x+1", m, x0))
        if (a - 1) ** m <= p21:
            b = 2
            while (a * b - 1) ** m <= p21 * (b ** m):
                b += 1
            bgt1_450k.append((f"{a}x-1", m, k0 - 1, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur - 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == (k0 - 1) and x0 == min(seen):
                    cycs_450k.append((f"{a}x-1", m, x0))

assert bgt1_450k == [("416127x+1", 3, 56, 2), ("440871x+1", 4, 75, 2)] and cycs_450k == []
print(f"  * [400,003..450,001]: B_min>1 ONLY at {bgt1_450k} -> ALL 50,000/50,000 EMPTY (ZERO cycles even {{1}}!),")
print("    CLOSING 225,000 ODD MODULI = 450,000 SIGNS [3..450,001]!!")


# =============================================================================
# [FE4] 3x+1 C.K <= 12,275 (OPT K=17) & [2,253..2,501] ROUTE-C CENSUS
# =============================================================================
print("\n[FE4] 3x+1 C.K<=12,275 (B=13,816,735, OPT K=17) & ROUTE-C [2,253..2,501] CENSUS (B=12, E=76)")

cur_s = [1]
sdict3 = {}
for k in range(1, 19):
    M = 1 << k
    cands = cur_s if k == 1 else (cur_s + [r + (M >> 1) for r in cur_s])
    nxt = []
    for r in cands:
        c, d = M, r
        dropped = False
        while (c & 1) == 0:
            yc, yd = 3 * c, 3 * d + 1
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
    cur_s = nxt
    sdict3[k] = list(cur_s)

B_12275 = 13816735
k_11611 = (3 ** 11611).bit_length()
assert (3 * B_12275 + 1) ** 11611 < (1 << k_11611) * (B_12275 ** 11611)
assert (3 * (B_12275 - 1) + 1) ** 11611 >= (1 << k_11611) * ((B_12275 - 1) ** 11611)

c_nest, c_raw = {}, {}
for K in (16, 17, 18):
    M = 1 << K
    invM = M % 3
    eq1 = 0
    for r in sdict3[K]:
        if r > B_12275:
            continue
        mj = (B_12275 - r) // M
        if mj >= 1:
            bj = (-r * invM) % 3
            cb = (mj // 3) if bj == 0 else ((mj - bj) // 3 + 1 if mj >= bj else 0)
            eq1 += mj - cb
    sm_raw = sum(1 for x in range(5, M, 2) if x % 3 != 0)
    sm_nest = sum(1 for x in range(5, 1024, 2) if x % 3 != 0)
    for kk in range(10, K):
        off = 1 << kk
        sm_nest += sum(1 for rr in sdict3[kk] if (rr + off) % 3 != 0)
    c_raw[K] = (eq1 + sm_raw, (M // 2) + eq1 + sm_raw)
    c_nest[K] = (eq1 + sm_nest, (M // 2) + eq1 + sm_nest)

assert min(c_nest, key=lambda K: c_nest[K][1]) == 17
M17 = 1 << 17
leaves17 = [x for x in range(5, M17, 2) if x % 3 != 0]
for r in sdict3[17]:
    j = 1
    while True:
        x = j * M17 + r
        if x > B_12275:
            break
        if x % 3 != 0:
            leaves17.append(x)
        j += 1
max_st17, max_v17, max_x17 = 0, 0, None
for x0 in leaves17:
    cur, st = x0, 0
    while cur >= x0:
        st += 1
        y = 3 * cur + 1
        v = (y & -y).bit_length() - 1
        if v > max_v17:
            max_v17 = v
        cur = y >> v
    if st > max_st17:
        max_st17, max_x17 = st, x0

assert len(leaves17) == c_raw[17][0] == 392989 and c_nest[17][0] == 353925
assert max_st17 == 181 and max_v17 == 26 and max_x17 == 13421671
print(
    f"  * 3x+1 C.K<=12,275 (B=13,816,735): OPT K=17 (mod 131072) -> nest={c_nest[17][0]:,d} (W={c_nest[17][1]:,d}) "
    f"vs K=16 W={c_nest[16][1]:,d}, K=18 W={c_nest[18][1]:,d} | raw={c_raw[17][0]:,d}, max_st={max_st17}, max_v={max_v17} (x_0={max_x17:,d}!)"
)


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
top_q_rc, top_T_rc, over_s55 = [], [], []
new_p_rc, comp_max_pf = 0, 0

for a in range(2253, 2502, 2):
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
            max_T_info = (max(Tp, Tm), f"{a}x{'+' if Tp >= Tm else '-'}1 (m={m})")
        if max(Tp, Tm) >= 500:
            top_T_rc.append((max(Tp, Tm), a, m, Tp, Tm))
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
top_T_rc.sort(reverse=True)
assert over_s55 == [] and max_Ksm == 3234 and max_br == 8 and max_e == 688
assert max_T_info == (7014, "2351x-1 (m=3)") and max_st_rc == 20
print(
    f"  * Route-C [2,253..2,501] (125 moduli = 750 cases, m=1..3, B=12 / E=76): ALL 750/750 EMPTY (0 non-{{1}}, 0 {{1}})!"
)
print(
    f"    - Bridges > SCALE55: 0/375 fail (max_e={max_e}, max_q={top_q_rc[0][0]:.3e}@a={top_q_rc[0][1]}); "
    f"{new_p_rc} new primes (N<=8 atanh) + {125-new_p_rc} composites (max_pf={comp_max_pf})"
)
print(
    f"    - Budgets: max K_sm={max_Ksm}, max brackets={max_br}, max T={max_T_info[0]:,d} ({max_T_info[1]}), max_st={max_st_rc}; "
    f"top q>1e26: {[(a, f'{q:.3e}') for q, a in top_q_rc]}"
)

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FE ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
