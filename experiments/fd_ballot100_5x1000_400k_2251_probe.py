#!/usr/bin/env python3
"""
Report FD (400,000-Sign [3..400,001] & 5x +- 1 <= 1,000!!):
  [FD1] Ballot-Theorem Exponent sigma_K ~ C * rho_*^K * K^-alpha Through K = 100..400
        & Exact C_hat_p^2 Coherence (omega_p^{k/2} omega_p^{-k/2} = 1) for a = p - 2 vs p + 2.
  [FD2] Unbounded m = 25 [21..31] (Closes [5..31]), m = 26 [5..19], & Direct-Return
        5x +- 1 (1 <= C.K <= 1,000) via Exact mod-65536 Sieve + K-Truncated BASE35 NumPy.
  [FD3] 400,000-Sign Milestone [350,003..400,001] (25,000 Moduli, 50,000 Signs, m <= 5 Unbounded).
  [FD4] 3x+1 OPT K = 17 (mod 131072) C.K <= 11,610 (B = 11,269,200) vs 10,945 Audit
        & Route-C [2,003..2,251] Census (Crossing 2,048 B = 11 -> 12 / E = 73 -> 76).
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
print("REPORT FD: BALLOT K<=400 & C_hat^2, 5x+-1 <= 1000 & m=25/26, 400K SIGNS, & 11.6K/2251 ROUTE-C")
print("=" * 102)


# =============================================================================
# [FD1] BALLOT EXPONENT TO K=400 & C_hat_p^2 COHERENCE (a=p-2 vs p+2)
# =============================================================================
print("\n[FD1] BALLOT EXPONENT sigma_K ~ C * rho_*^K * K^-alpha (K=40..400) & C_hat_p^2 COHERENCE")

states = {0: 1}
dp = {}
for s in range(1, 401):
    nxt = {}
    p2s = 1 << s
    for o, cnt in states.items():
        if (3 ** o) >= p2s:
            nxt[o] = nxt.get(o, 0) + cnt
        if (3 ** (o + 1)) >= p2s:
            nxt[o + 1] = nxt.get(o + 1, 0) + cnt
    states = nxt
    dp[s] = sum(states.values())

t_star = math.log(math.log(2.0) / math.log(1.5)) / math.log(3.0)
rho_star = 0.5 * (2.0 ** (-t_star) + 1.5 ** t_star)
ln_rho = math.log(rho_star)
ln2_f = math.log(2.0)

reg_info = {}
for lo, hi in ((40, 100), (100, 200), (200, 400)):
    ks = np.arange(lo, hi + 1, dtype=float)
    ys = np.array([math.log(dp[K]) - K * ln2_f - K * ln_rho for K in range(lo, hi + 1)])
    sl, ic = np.polyfit(np.log(ks), ys, 1)
    reg_info[(lo, hi)] = (-float(sl), math.exp(float(ic)))

sig60 = math.exp(math.log(dp[60]) - 60 * ln2_f)
sig100 = math.exp(math.log(dp[100]) - 100 * ln2_f)
sig400 = math.exp(math.log(dp[400]) - 400 * ln2_f)
dec_40_100 = math.exp((math.log(dp[100]) - math.log(dp[40]) - 60 * ln2_f) / 60.0)
dec_100_400 = math.exp((math.log(dp[400]) - math.log(dp[100]) - 300 * ln2_f) / 300.0)

assert 1.18 < reg_info[(40, 100)][0] < 1.19 and 1.38 < reg_info[(200, 400)][0] < 1.39
print(
    f"  * Exact DP K=40..400: sigma_60={sig60:.6e}, sigma_100={sig100:.6e}, sigma_400={sig400:.6e} | "
    f"decay [40..100]={dec_40_100:.6f} -> [100..400]={dec_100_400:.6f} (rho_*={rho_star:.6f})"
)
print(
    "  * Ballot exponent alpha in sigma_K ~ C * rho_*^K * K^-alpha: "
    + " -> ".join(f"[{lo}..{hi}]: alpha={a:.5f} (C={c:.4f})" for (lo, hi), (a, c) in reg_info.items())
    + " (converging toward alpha=1.5)"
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


for p in (11, 17, 31, 41):
    F = np.fft.fft(np.eye(p)) / math.sqrt(p)
    Finv = F.conj().T
    Cm2 = syr_P(p, p - 2, 1) - np.ones((p, p)) / p
    Cp2 = syr_P(p, p + 2, 1) - np.ones((p, p)) / p
    H2m = F @ Cm2 @ Cm2 @ Finv
    H2p = F @ Cp2 @ Cp2 @ Finv
    tr_m = float(np.trace(H2m).real)
    tr_p = float(np.trace(H2p).real)
    dm = np.diag(H2m)[1:]
    dp_diag = np.diag(H2p)[1:]
    assert tr_m / (p - 1) > 0.24 and abs(tr_p) < 0.35
    print(
        f"  * Coherence p={p:2d}: -2 (k<->-k, omega^{{k/2}}*omega^{{-k/2}}=1): Tr(C^2)={tr_m:+7.4f} (mean diag={float(np.mean(dm.real)):+.5f}) | "
        f"+2 (k->k, sum omega^k=-1): Tr(C^2)={tr_p:+7.4f} (mean diag={float(np.mean(dp_diag.real)):+.5f}, max|diag|={float(np.max(np.abs(dm))):.5f})"
    )


# =============================================================================
# [FD2] m=25 [21..31], m=26 [5..19], & 5x +- 1 DIRECT-RETURN (1 <= C.K <= 1,000)
# =============================================================================
print("\n[FD2] UNBOUNDED m = 25 [21..31], m = 26 [5..19], & 5x +- 1 DIRECT-RETURN (1 <= C.K <= 1,000)")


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


mb25, bg25, p25, s25, f25 = unbounded_m_sweep(range(21, 32, 2), 25)
mb26, bg26, p26, s26, f26 = unbounded_m_sweep(range(5, 20, 2), 26)
assert mb25 == (18, "23x-1 (K=113)") and p25 == [] and s25 == [] and f25 == []
assert mb26 == (611, "7x+1 (K=73)") and p26 == [] and s26 == [] and f26 == []
print(f"  * m=25 [21..31] (6 moduli, 12 signs -> [5..31] closure!): max_B_min={mb25}, B>1={bg25}, 0 primitive 25-cycles (sub=[], 0 {{1}})")
print(f"  * m=26 [5..19]  (8 moduli, 16 signs): max_B_min={mb26}, B>1={bg26}, 0 primitive 26-cycles (sub=[], 0 {{1}})")


def build_5x_sieve_and_tables(sgn):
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
                yc, yd = 5 * c, 5 * d + sgn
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
        for stp in range(1, 9):
            y = 5 * xc + sgn
            v = (y & -y).bit_length() - 1
            if tv + v < B_MAC:
                tv += v
                s = stp
                xc = y >> v
                if stp == 1:
                    t1_s[r] = 1
                    t1_tv[r] = tv
                    t1_coef[r] = 5 << (B_MAC - tv)
                    t1_add[r] = xc
            else:
                break
        if s > 0:
            tab_s[r] = s
            tab_tv[r] = tv
            tab_coef[r] = (5 ** s) << (B_MAC - tv)
            tab_add[r] = xc
    return s_dict, (B_MAC, N_MAC - 1, tab_s, tab_tv, tab_coef, tab_add, t1_s, t1_tv, t1_coef, t1_add)


def run_5x_chunked(xs_all, target_steps, K_exact, sgn, tables):
    B_MAC, BMASK, tab_s, tab_tv, tab_coef, tab_add, t1_s, t1_tv, t1_coef, t1_add = tables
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
            use_m = rem >= 8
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
                use_m = rem >= 8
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
            y = 5 * cur + sgn
            v = (y & -y).bit_length() - 1
            tv_c += v
            cur = y >> v
        if cur == x0 and tv_c == K_exact:
            hits += 1
    return hits


pa = 1
rp5, rm5 = [], []
for k in range(1, 1001):
    pa *= 5
    k0 = pa.bit_length()
    p20, p21 = 1 << k0, 1 << (k0 - 1)
    r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
    b0 = max(1, int(Decimal(1) / (r0 - 5)) - 2)
    while (5 * b0 + 1) ** k >= p20 * (b0 ** k):
        b0 += 1
    rp5.append((k, k0, b0))
    r1 = (Decimal(k0 - 1) * ln2 / Decimal(k)).exp()
    b1 = max(1, int(Decimal(1) / (5 - r1)) - 2)
    while (5 * b1 - 1) ** k <= p21 * (b1 ** k):
        b1 += 1
    rm5.append((k, k0 - 1, b1))

M10, M12, M14, M16 = 1 << 10, 1 << 12, 1 << 14, 1 << 16
dr5_res = {}
for sgn, tbl, lbl in ((+1, rp5, "5x+1"), (-1, rm5, "5x-1")):
    sdict5, tab5 = build_5x_sieve_and_tables(sgn)
    pk = max(tbl, key=lambda t: t[2])
    bmax = pk[2]
    # 1) All spikes > 65,536 via mod-65536 sieve + K-truncated BASE35 NumPy
    big = sorted([(b, k, K) for k, K, b in tbl if b > M16], reverse=True)
    for b, k, K in big:
        qs = np.arange(1, b // M16 + 1, dtype=np.uint64) * np.uint64(M16)
        xs = (qs[:, None] + sdict5[16][None, :]).ravel()
        xs = xs[xs < b]
        assert run_5x_chunked(xs, k, K, sgn, tab5) == 0

    # 2) All k active in [16,384..65,536) via mod-16384 sieve + K-truncated BASE35 NumPy
    mid = sorted([(b, k, K) for k, K, b in tbl if b > M14], reverse=True)
    for b, k, K in mid:
        hi_lim = min(b, M16)
        qs = np.arange(1, 4, dtype=np.uint64) * np.uint64(M14)
        xs = (qs[:, None] + sdict5[14][None, :]).ravel()
        xs = xs[xs < hi_lim]
        assert run_5x_chunked(xs, k, K, sgn, tab5) == 0

    # 3) Remaining [1..16,384) with nested 10->12 drop sieve + Python exact sweep
    s10 = set(int(r) for r in sdict5[10])
    s12 = set(int(r) for r in sdict5[12])
    stbl = sorted([(b, k) for k, _, b in tbl if b > 1])
    act = {k for _, k in stbl}
    idx = 0
    mk = max(act)
    cycs = []
    for x0 in range(1, M14, 2):
        while idx < len(stbl) and stbl[idx][0] <= x0:
            act.remove(stbl[idx][1])
            idx += 1
            mk = max(act) if act else 0
        if x0 >= M12:
            if (x0 & (M12 - 1)) not in s12:
                continue
        elif x0 >= M10:
            if (x0 & (M10 - 1)) not in s10:
                continue
        cur = x0
        for st in range(1, mk + 1):
            y = 5 * cur + sgn
            cur = y >> ((y & -y).bit_length() - 1)
            if cur < x0:
                break
            if cur == x0:
                if st in act:
                    c2, seen = x0, []
                    for _ in range(st):
                        seen.append(c2)
                        y2 = 5 * c2 + sgn
                        c2 = y2 >> ((y2 & -y2).bit_length() - 1)
                    if len(set(seen)) == st and x0 == min(seen):
                        cycs.append((st, tuple(seen)))
                break
    dr5_res[lbl] = (bmax, pk[0], pk[1], big, cycs)

assert dr5_res["5x+1"][4] == [(2, (1, 3)), (3, (13, 33, 83)), (3, (17, 43, 27))]
assert dr5_res["5x-1"][4] == [(1, (1,))]
print(
    f"  * Direct-return 5x+-1 (1<=C.K<=1,000): "
    f"5x+1 B_max={dr5_res['5x+1'][0]:,d}(k={dr5_res['5x+1'][1]},K={dr5_res['5x+1'][2]}; >65536 peaks={[(k,b) for b,k,_ in dr5_res['5x+1'][3]]}) "
    f"ONLY {{1,3}},{{13,33,83}},{{17,43,27}}!"
)
print(
    f"    5x-1 B_max={dr5_res['5x-1'][0]:,d}(k={dr5_res['5x-1'][1]},K={dr5_res['5x-1'][2]}; >65536 peaks={[(k,b) for b,k,_ in dr5_res['5x-1'][3]]}) ONLY {{1}}!"
)


# =============================================================================
# [FD3] 400,000-SIGN MILESTONE [350,003..400,001] (25,000 MODULI, 50,000 SIGNS)
# =============================================================================
print("\n[FD3] 400,000-SIGN MILESTONE [350,003..400,001] (25,000 MODULI, 50,000 SIGNS, m <= 5 EXACT UNBOUNDED)")
bgt1_400k, cycs_400k = [], []
for a in range(350003, 400002, 2):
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
            bgt1_400k.append((f"{a}x+1", m, k0, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur + 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == k0 and x0 == min(seen):
                    cycs_400k.append((f"{a}x+1", m, x0))
        if (a - 1) ** m <= p21:
            b = 2
            while (a * b - 1) ** m <= p21 * (b ** m):
                b += 1
            bgt1_400k.append((f"{a}x-1", m, k0 - 1, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur - 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == (k0 - 1) and x0 == min(seen):
                    cycs_400k.append((f"{a}x-1", m, x0))

assert bgt1_400k == [("370727x+1", 2, 37, 2), ("370727x+1", 4, 74, 2), ("397337x-1", 5, 93, 2)] and cycs_400k == []
print(f"  * [350,003..400,001]: B_min>1 ONLY at {bgt1_400k} -> ALL 50,000/50,000 EMPTY (ZERO cycles even {{1}}!),")
print("    CLOSING 200,000 ODD MODULI = 400,000 SIGNS [3..400,001]!!")


# =============================================================================
# [FD4] 3x+1 C.K<=11,610 (OPT K=17) LEAF AUDIT & [2,003..2,251] ROUTE-C CENSUS
# =============================================================================
print("\n[FD4] 3x+1 OPT K=17 C.K<=11,610 (B=11,269,200) vs 10,945 & [2,003..2,251] ROUTE-C (B=11->12 CROSSING)")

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

B_11610 = 11269200
p3_10946 = 3 ** 10946
k_10946 = p3_10946.bit_length()
assert (3 * B_11610 + 1) ** 10946 < (1 << k_10946) * (B_11610 ** 10946)
assert (3 * (B_11610 - 1) + 1) ** 10946 >= (1 << k_10946) * ((B_11610 - 1) ** 10946)

c_nest, c_raw = {}, {}
for K in (16, 17, 18):
    M = 1 << K
    invM = M % 3
    eq1 = 0
    for r in sdict3[K]:
        if r > B_11610:
            continue
        mj = (B_11610 - r) // M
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
        if x > B_11610:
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

assert len(leaves17) == c_raw[17][0] == 327961 and c_nest[17][0] == 288897
assert max_st17 == 145 and max_v17 == 23 and max_x17 == 9280639
print(
    f"  * 3x+1 C.K<=11,610 (B=11,269,200): OPT K=17 (mod 131072) -> nest={c_nest[17][0]:,d} (W={c_nest[17][1]:,d}) "
    f"vs K=16 W={c_nest[16][1]:,d}, K=18 W={c_nest[18][1]:,d} | raw={c_raw[17][0]:,d}, max_st={max_st17}, max_v={max_v17} (x_0={max_x17:,d})"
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
max_Ksm, max_br, max_e, max_st_rc = 0, 0, 0, 0
max_T_info = (0, "")
top_q_rc, top_T_rc, over_s55, ones_rc = [], [], [], []
new_p_rc, comp_max_pf = 0, 0
cnt_B11, cnt_B12 = 0, 0

for a in range(2003, 2252, 2):
    B_a = a.bit_length()
    E_a = 40 + 3 * B_a
    if B_a == 11:
        cnt_B11 += 1
    else:
        cnt_B12 += 1
    k0 = (1 << E_a) - 1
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
        if q_cf[n] > 10 * k0:
            break

    ks_by_m = {}
    for m in (1, 2, 3):
        Dnum = math.ceil(float(sum(alpha ** j for j in range(m))) * 100.0)
        assert Dnum * (15000 * (B_a ** 2) * ((E_a + 1) ** 4) + 4) * 1000 < (1 << E_a) * 69314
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
            if cur_end >= k0:
                break
        if cur_end < k0:
            over_s55.append((a, m))
        assert cur_end >= k0
        ks = best_st - 1
        ks_by_m[m] = ks
        max_Ksm = max(max_Ksm, ks)
        cur = ks + 1
        nch, qm = 0, 0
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
            top_q_rc.append((qm, a, B_a, E_a))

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
                    if nxt == x0:
                        ones_rc.append((a, "+" if ip else "-", m, x0))
                        ok = True
                        break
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
assert cnt_B11 == 23 and cnt_B12 == 102 and over_s55 == []
assert ones_rc == [(2047, "+", 1, 1), (2047, "+", 2, 1), (2047, "+", 3, 1), (2049, "-", 1, 1), (2049, "-", 2, 1), (2049, "-", 3, 1)]
assert max_Ksm == 2916 and max_br == 7 and max_e == 676 and max_T_info == (3473, "2115x-1 (m=3)") and max_st_rc == 25
print(
    f"  * Route-C [2,003..2,251] (125 moduli = 750 cases, m=1..3, crossing B=11/E=73 [23 moduli] -> B=12/E=76 [102 moduli] at 2048):"
)
print(
    f"    - 0/750 non-{{1}} cycles (ONLY {{1}} at 2047x+1 & 2049x-1 for m=1,2,3; 744/750 EMPTY); 0/375 fail SCALE55 (max_e={max_e}, max_q={top_q_rc[0][0]:.3e}@a={top_q_rc[0][1]})!"
)
print(
    f"    - {new_p_rc} new primes (N<=8 atanh) + {125-new_p_rc} composites (max_pf={comp_max_pf}); "
    f"max K_sm={max_Ksm}, max brackets={max_br}, max T={max_T_info[0]:,d} ({max_T_info[1]}), max_st={max_st_rc}"
)

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FD ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
