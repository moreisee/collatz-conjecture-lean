#!/usr/bin/env python3
"""
Report FW (§11.183):
  [FW1] Route-C [9,503..10,001] (B=14/E=82, 250 moduli = 1,500 cases):
        CLOSES [3..10,001] = 5,000 Odd Moduli / 30,000 Sign-Cases with ZERO Cycles!
  [FW2] Infinite Diamond Families d = 13, 15 (k = 8..20) & Constructive k <= 12 Union Map:
        - d = 13: 5-step lift lo = 32(2^j q + b_0) + 8 -> (3b+1, 3b+2) (k = 8..20)
        - d = 15: 6-step lift lo = 64(2^j s + b_0) + 20 -> (3q+1, 9q+5) -> (3^{k-7}N-1)/4 (k = 8..20)
        + Total constructive union density across 1 <= d <= 15 (k <= 12) = 2,443/4,096 = 0.596436!
  [FW3] Defect Sequence 2 r(u-1) - r(u) via (12,3) & (10,4) + EQ-BULK Merge Accounting:
        - (12,3) rk = [1044, 522, 261, 131, 66, 34, 17, 9, 5, 3, 2, 1, 1]
        - (10,4) rk = [227, 115, 60, 31, 16, 9, 5, 3, 2, 1, 1]
        + Exact identity rk(u) = merges(u) - delta_null(u) where merges(u) = into_bulk(u) + nb_merges(u).
  [FW4] Unbounded m = 44 [21..31] ([5..31] Closure), m = 45 [5..21],
        Exact Finite-Orbit DR [121..129]x +- 1 (<=250), [91..99]x +- 1 (<=500),
        & Complete m = 17 Census [3..1,501] (1,500 Signs).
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
print("REPORT FW: ROUTE-C 30K [3..10,001], d=13/15 & 59.6% UNION, (12,3)/(10,4) DEFECTS, DR 121/91 & m=17")
print("=" * 102)


# =============================================================================
# [FW1] ROUTE-C [9,503..10,001] -> CLOSES [3..10,001] = 30,000 SIGN-CASES!
# =============================================================================
print("\n[FW1] ROUTE-C [9,503..10,001] (B=14/E=82 -> CLOSES [3..10,001] = 5,000 MODULI / 30,000 CASES!)")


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
for a in range(9503, 10002, 2):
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
            sgn_str = "+" if Tp >= Tm else "-"
            max_T = (max(Tp, Tm), f"{a}x{sgn_str}1 (m={m})")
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
print(f"  * Route-C [9,503..10,001] (B=14/E=82, 250 moduli = 1,500 cases -> [3..10,001] = 30,000 CASES!): 0/1,500 cycles (EMPTY!), 0/750 > SCALE55, 0 {{1}} hits")
print(
    f"    - max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {250-new_p} comp (max_pf={comp_max_pf}); "
    f"max K_sm={max_Ksm}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
)
print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:6]]}")


# =============================================================================
# [FW2] INFINITE DIAMONDS d = 13, 15 (k <= 20) & UNION COALESCENCE MAP (k <= 12)
# =============================================================================
print("\n[FW2] INFINITE DIAMONDS d = 13, 15 (k = 8..20) & TOTAL k <= 12 NEIGHBOR COALESCENCE UNION")


def step_tc(x):
    return (3 * x + 1) >> 1 if (x & 1) else (x >> 1)


for k in range(8, 21):
    # d = 13: 5-step lift lo = 32*bv + 8 -> (3*bv+1, 3*bv+2)
    j13 = k - 5
    m13 = 1 if j13 % 2 == 0 else 3
    modj13 = 1 << j13
    b0_13 = (((1 << (j13 - 2)) * m13 - 3) * pow(3, -1, modj13)) % modj13
    for q in (0, 1, 3, 7):
        bv = modj13 * q + b0_13
        lo = 32 * bv + 8
        a, b = lo, lo + 13
        for _ in range(5):
            a, b = step_tc(a), step_tc(b)
            assert a != b
        assert a == 3 * bv + 1 and b == 3 * bv + 2
        for _ in range(j13 - 1):
            a, b = step_tc(a), step_tc(b)
            assert a != b
        a, b = step_tc(a), step_tc(b)
        assert (3 * bv + 3) % (1 << (j13 - 2)) == 0
        N13 = (3 * bv + 3) // (1 << (j13 - 2))
        assert a == b == ((3 ** (j13 - 2)) * N13 - 1) // 4

    # d = 15: 6-step lift lo = 64*bv + 20 -> (3*bv+1, 9*bv+5) where b_6 + 1 = 3*(a_6 + 1)
    j15 = k - 6
    m15 = 3 if k % 2 == 0 else 1
    modj15 = 1 << j15
    b0_15 = (((1 << (j15 - 2)) * m15 - 2) * pow(3, -1, modj15)) % modj15
    for s in (0, 1, 3, 7):
        bv15 = modj15 * s + b0_15
        lo15 = 64 * bv15 + 20
        a, b = lo15, lo15 + 15
        for _ in range(6):
            a, b = step_tc(a), step_tc(b)
            assert a != b
        assert a == 3 * bv15 + 1 and b == 9 * bv15 + 5
        for _ in range(j15 - 1):
            a, b = step_tc(a), step_tc(b)
            assert a != b
        a, b = step_tc(a), step_tc(b)
        assert (3 * bv15 + 2) % (1 << (j15 - 2)) == 0
        N15 = (3 * bv15 + 2) // (1 << (j15 - 2))
        assert a == b == ((3 ** (k - 7)) * N15 - 1) // 4

M12 = 1 << 12
union_cov = np.zeros(M12, dtype=bool)
cum_meas15 = 0.0
meas_d, first_d, union_hist = {}, {}, {}
for d in range(1, 16):
    cov = np.zeros(2, dtype=bool)
    meas = 0.0
    first_ex = []
    for k in range(1, 13):
        Mk = 1 << k
        if k > 1:
            cov = np.concatenate([cov, cov])
        a1 = np.arange(Mk, dtype=np.int64)[~cov] + Mk
        b1 = a1 + d
        a2, b2 = a1 + Mk, b1 + Mk
        r1 = np.zeros(len(a1), dtype=np.int32)
        r2 = np.zeros(len(a1), dtype=np.int32)
        al1 = np.ones(len(a1), dtype=bool)
        al2 = np.ones(len(a1), dtype=bool)
        for s in range(1, k + 1):
            a1 = np.where(a1 & 1, (3 * a1 + 1) >> 1, a1 >> 1)
            b1 = np.where(b1 & 1, (3 * b1 + 1) >> 1, b1 >> 1)
            h1 = al1 & (a1 == b1)
            r1[h1] = s
            al1[h1] = False
            a2 = np.where(a2 & 1, (3 * a2 + 1) >> 1, a2 >> 1)
            b2 = np.where(b2 & 1, (3 * b2 + 1) >> 1, b2 >> 1)
            h2 = al2 & (a2 == b2)
            r2[h2] = s
            al2[h2] = False
        good = (r1 == k) & (r2 == k)
        if np.any(good):
            idxs = np.nonzero(~cov)[0][good]
            cov[idxs] = True
            meas += len(idxs) / Mk
            if len(first_ex) < 3:
                first_ex.append(f"k={k}:{int(idxs[0])}(x{len(idxs)})")
    union_cov |= cov
    cum_meas15 += meas
    meas_d[d] = meas
    first_d[d] = first_ex
    union_hist[d] = (int(np.sum(union_cov)), float(np.mean(union_cov)))

# Empirical verification on n = r + 2^20 coalescing with some n + d (1 <= d <= 15) in <= 12 steps
n_base = np.arange(M12, dtype=np.int64) + (1 << 20)
emp_union = np.zeros(M12, dtype=bool)
a0 = n_base.copy()
trajs = np.zeros((13, M12), dtype=np.int64)
trajs[0] = a0
for s in range(1, 13):
    a0 = np.where(a0 & 1, (3 * a0 + 1) >> 1, a0 >> 1)
    trajs[s] = a0
for d in range(1, 16):
    b0 = n_base + d
    hit = np.zeros(M12, dtype=bool)
    for s in range(1, 13):
        b0 = np.where(b0 & 1, (3 * b0 + 1) >> 1, b0 >> 1)
        hit |= trajs[s] == b0
    emp_union |= hit
assert np.array_equal(union_cov, emp_union) and int(np.sum(union_cov)) == 2443
print(f"  * d=13: 5-step lift lo=32(2^j q+b0)+8 -> (3b+1,3b+2) verified (k=8..20) | meas(k<=12)={meas_d[13]:.6f} | first={first_d[13]}")
print(f"  * d=15: 6-step lift lo=64(2^j s+b0)+20 -> (3q+1,9q+5) verified (k=8..20) | meas(k<=12)={meas_d[15]:.6f} | first={first_d[15]}")
print(
    f"  * d=12,14 meas(k<=12)={meas_d[12]:.6f}, {meas_d[14]:.6f} | sum_{{d=1..15}} mu(C_d,k<=12)={cum_meas15:.6f} "
    f"| EXACT UNION density (1<=d<=15, k<=12) = {int(np.sum(union_cov))}/4,096 ({float(np.mean(union_cov)):.6f}), empirical n+2^20 match 100%!"
)


# =============================================================================
# [FW3] EXACT DEFECT SEQUENCE 2*r(u-1) - r(u) VIA (12,3), (10,4), & EQ-BULK MERGES
# =============================================================================
print("\n[FW3] EXACT DEFECT SEQUENCE 2 r(u-1) - r(u) VIA (12, 3) & (10, 4) + EQ-BULK MERGE ACCOUNTING")


def ord_mod(a, m):
    k, c = 1, a % m
    while c != 1:
        c = (c * a) % m
        k += 1
    return k


def build_folded_chain(K, M):
    m2, m3 = 1 << K, 3 ** M
    odd2 = np.arange(1, m2, 2)
    cop3 = np.array([x for x in range(1, m3) if x % 3 != 0])
    n2, c3 = len(odd2), len(cop3)
    half = n2 >> 1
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
            v_groups.setdefault(v, []).append((((y2 >> v) % (1 << (K - v))) >> 1, i2))
        else:
            flush_i2.append(i2)
    v_srcs_mod = {v: np.array([p[1] % half for p in sorted(ps)], dtype=np.int32) for v, ps in v_groups.items()}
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
    flush_i2_mod = np.array([i % half for i in flush_i2], dtype=np.int32)
    R = np.zeros((n2, half, c3))
    for v, pairs in v_groups.items():
        nv_half = 1 << (v - 1)
        stride = len(pairs)
        Rv = R.reshape(n2, nv_half, stride, c3)
        q3_col = c3_idx[(4 * inv2_3p[v]) % m3]
        w = 2.0 ** (-v)
        for dst, src_i2 in pairs:
            Rv[src_i2, :, dst, q3_col] = w
    if len(flush_i2) > 0:
        R[flush_i2, :, :] = (F_q3[0] / n2)[None, :]
    return n2, half, c3, v_srcs_mod, P_q3_v, F_q3, flush_i2_mod, R


def step_folded_chain(R, half, c3, n2, v_srcs_mod, P_q3_v, F_q3, flush_i2_mod):
    B = R.shape[0]
    out = np.zeros((B, half, c3))
    for v, src_m in v_srcs_mod.items():
        stride = len(src_m)
        nv_half = 1 << (v - 1)
        out.reshape(B, nv_half, stride, c3)[:] += (R[:, src_m, :] @ P_q3_v[v])[:, None, :, :]
    if len(flush_i2_mod) > 0:
        out += (R[:, flush_i2_mod, :].sum(axis=1) @ F_q3 / n2)[:, None, :]
    return out


def fast_ranks_folded(K, M):
    n2, half, c3, v_srcs_mod, P_q3_v, F_q3, flush_i2_mod, R = build_folded_chain(K, M)
    rng = np.random.default_rng(42)
    proj = rng.standard_normal(half * c3)
    rks, uniqs = [], []
    for t in range(2, K + M + 1):
        R = step_folded_chain(R, half, c3, n2, v_srcs_mod, P_q3_v, F_q3, flush_i2_mod)
        if t >= M:
            R2 = R.reshape(R.shape[0], half * c3)
            _, uniq_idx = np.unique(np.round(R2 @ proj, 10), return_index=True)
            R = R[uniq_idx]
            uniqs.append(len(uniq_idx))
            Ru = R.reshape(len(uniq_idx), half * c3)
            rks.append(int(np.sum(np.linalg.eigvalsh(Ru @ Ru.T) > 1e-10)))
    return rks, uniqs


def merge_accounting(K, M):
    n2, half, c3, v_srcs_mod, P_q3_v, F_q3, flush_i2_mod, R = build_folded_chain(K, M)
    rng = np.random.default_rng(42)
    proj = rng.standard_normal(half * c3)
    snaps = {}
    for t in range(2, K + M + 1):
        R = step_folded_chain(R, half, c3, n2, v_srcs_mod, P_q3_v, F_q3, flush_i2_mod)
        if t >= M:
            R2 = R.reshape(n2, half * c3)
            rk = int(np.sum(np.linalg.eigvalsh(R2 @ R2.T) > 1e-10))
            sigs = np.round(R2 @ proj, 10)
            snaps[t] = (rk, sigs)
    pi_sig = snaps[K + M][1][0]
    rows = []
    for t in range(M + 1, K + M - 1):
        rk_t, sig_t = snaps[t]
        _, sig_n = snaps[t + 1]
        groups_t = {}
        for i, s in enumerate(sig_t):
            groups_t.setdefault(s, []).append(i)
        groups_n = set(sig_n)
        to_n = {}
        for s_k, ms in groups_t.items():
            to_n.setdefault(sig_n[ms[0]], []).append(s_k)
        into_bulk = sum(len(ks) for kn, ks in to_n.items() if kn == pi_sig) - (1 if pi_sig in groups_t else 0)
        nb_coll = sum(len(ks) - 1 for kn, ks in to_n.items() if kn != pi_sig)
        merges_u = len(groups_t) - len(groups_n)
        assert merges_u == into_bulk + nb_coll
        u = K + M - t
        rows.append((u, rk_t, len(groups_t), merges_u, into_bulk, nb_coll, merges_u - rk_t))
    return rows


r123, u123 = fast_ranks_folded(12, 3)
r104, u104 = fast_ranks_folded(10, 4)
def123 = [2 * r123[i + 1] - r123[i] for i in range(len(r123) - 1)]
def104 = [2 * r104[i + 1] - r104[i] for i in range(len(r104) - 1)]
assert r123 == [1044, 522, 261, 131, 66, 34, 17, 9, 5, 3, 2, 1, 1] and r123[0] == 2 * r123[1] == 4 * r123[2]
assert r104 == [227, 115, 60, 31, 16, 9, 5, 3, 2, 1, 1]
assert def123 == [0, 0, 1, 1, 2, 0, 1, 1, 1, 1, 0, 1]
assert def104 == [3, 5, 2, 1, 2, 1, 1, 1, 0, 1]

ma10_3 = merge_accounting(10, 3)
ma10_4 = merge_accounting(10, 4)
assert [r[4] for r in ma10_3[::-1]] == [2, 3, 3, 4, 4, 4, 4, 4]
assert [r[6] for r in ma10_3[::-1]] == [0, 0, 0, 0, 1, 0, 0, 0]
assert [r[4] for r in ma10_4[::-1]] == [2, 3, 3, 4, 4, 4, 4, 4]
assert [r[6] for r in ma10_4[::-1]] == [0, 0, 0, 0, 1, 1, 1, 1]

print(f"  * (12, 3) t=3..15 (u=12..0): rk={r123}, #uniq={u123}")
print(f"    - defect 2r(u-1)-r(u) (u=1..12): {def123[::-1]} (u=8..12: [2,1,1,0,0], locks 1044=2*522=4*261!)")
print(f"  * (10, 4) t=4..14 (u=10..0): rk={r104}, #uniq={u104}")
print(f"    - defect 2r(u-1)-r(u) (u=1..10): {def104[::-1]} (d=1..6: [1,2,1,2,5,3])")
print(
    f"  * Exact EQ-BULK Merge Law (u=2..9 on K=10): rk(u) = merges(u) - delta_null(u), "
    f"merges(u) = #uniq(u) - #uniq(u-1) = into_bulk(u) + nb_merges(u):"
)
print(
    f"    - both M=3,4 share into_bulk(u=2..9)=[2,3,3,4,4,4,4,4]; (10,3) delta_null=[0,0,0,0,1,0,0,0], "
    f"(10,4) delta_null=[0,0,0,0,1,1,1,1]; hence D_M(u) = (2*merges(u-1)-merges(u)) - (2*dn(u-1)-dn(u))!"
)


# =============================================================================
# [FW4] UNBOUNDED m=44 [21..31], m=45 [5..21], DR [121..129](<=250), [91..99](<=500), & m=17 [3..1,501]
# =============================================================================
print("\n[FW4] UNBOUNDED m = 44 [21..31], m = 45 [5..21], DR [121..129](<=250) & [91..99](<=500), m = 17 [3..1,501]")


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


mb44, bg44, p44, s44, f44 = unbounded_m_sweep(range(21, 32, 2), 44)
mb45, bg45, p45, s45, f45 = unbounded_m_sweep(range(5, 22, 2), 45)
assert p44 == [] and s44 == [] and f44 == []
assert p45 == [] and f45 == [] and s45 == [("5x+1", 3, (13, 33, 83)), ("5x+1", 3, (17, 43, 27))]
print(f"  * m=44 [21..31] (6 moduli -> [5..31] closure!): max_B_min={mb44}, B>1={bg44}, 0 primitive 44-cycles (sub=[], 0 {{1}})")
print(f"  * m=45 [5..21]  (9 moduli = 18 signs):       max_B_min={mb45}, B>1={bg45}, 0 primitive 45-cycles (sub=2: 2x 5x+1 3-cyc, 0 {{1}})")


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


for a_val in (121, 123, 125, 127, 129):
    dr = check_dr_fast(a_val, 250, 14, 3, 28)
    lp, lm = f"{a_val}x+1", f"{a_val}x-1"
    exp_p = [(1, (1,))] if a_val == 127 else []
    exp_m = [(1, (1,))] if a_val == 129 else []
    assert dr[lp][3] == exp_p and dr[lm][3] == exp_m
    sp = "ONLY {1}" if exp_p else "EMPTY"
    sm = "ONLY {1}" if exp_m else "EMPTY"
    print(f"  * DR ({a_val}x+-1 <=250): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) {sp}; {lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) {sm}")

for a_val in (91, 93, 95, 97, 99):
    dr = check_dr_fast(a_val, 500, 14, 3, 29)
    lp, lm = f"{a_val}x+1", f"{a_val}x-1"
    assert dr[lp][3] == [] and dr[lm][3] == []
    print(f"  * DR ({a_val}x+-1 <=500): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; {lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY")

prim17, sub17, fixed1_17 = [], [], []
bgt1_17 = 0
max_b17 = (0, "")
for a in range(3, 1502, 2):
    pa = a ** 17
    k0 = pa.bit_length()
    for is_p, k in ((True, k0), (False, k0 - 1)):
        sgn = 1 if is_p else -1
        p2 = 1 << k
        rf = math.exp(k * log2_f / 17)
        if is_p:
            if rf - a > 1.01:
                b = 1
            else:
                b = max(1, int(1.0 / (rf - a)) - 1) if rf > a else 1
                while (a * b + 1) ** 17 >= p2 * (b ** 17):
                    b += 1
                assert b == 1 or (a * (b - 1) + 1) ** 17 >= p2 * ((b - 1) ** 17)
        else:
            if a - rf > 1.01:
                b = 1
            else:
                b = max(1, int(1.0 / (a - rf)) - 1) if a > rf else 1
                while (a * b - 1) ** 17 <= p2 * (b ** 17):
                    b += 1
                assert b == 1 or (a * (b - 1) - 1) ** 17 <= p2 * ((b - 1) ** 17)
        lbl = f"{a}x+1" if is_p else f"{a}x-1"
        if b > max_b17[0]:
            max_b17 = (b, f"{lbl} (K={k})")
        if b > 1:
            bgt1_17 += 1
        for x0 in range(1, b, 2):
            cur, seen, tv, ok = x0, [], 0, True
            for _ in range(17):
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
                    fixed1_17.append(lbl)
                elif us == 17:
                    prim17.append((lbl, k, tuple(seen)))
                else:
                    sub17.append((lbl, k, us, tuple(seen[:us])))

x1_17 = []
for a in range(3, 1502, 2):
    for sgn, lbl in ((1, f"{a}x+1"), (-1, f"{a}x-1")):
        cur, seen, tv = 1, [], 0
        for _ in range(17):
            seen.append(cur)
            y = a * cur + sgn
            v = (y & -y).bit_length() - 1
            tv += v
            cur = y >> v
        if cur == 1 and len(set(seen)) > 1:
            x1_17.append((lbl, tv, len(set(seen))))

assert prim17 == [] and sub17 == [] and x1_17 == [] and len(fixed1_17) == 12
print(f"  * m=17 [3..1,501] (750 moduli = 1,500 signs): max_B_min={max_b17}, B>1={bgt1_17}/1,500, 0 primitive 17-cycles (sub=[], fixed1_k0={len(fixed1_17)}, x0=1 all-K sub=[])")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FW ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
