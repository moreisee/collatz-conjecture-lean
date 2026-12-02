#!/usr/bin/env python3
"""
Report FG (Phase 20):
  [FG1] S_{25} ({tau(n) > 25}) Post-Barrier Haar Reset & Next-Step Independence Test
        (MC 2,000 x 1,000-bit from exact 573,162 mod 2^{25} classes vs Ballot 1 - sigma_{50}/sigma_{25}).
  [FG2] Unbounded m = 28 [21..31] ([5..31] closure), m = 29 [5..19],
        & Direct-Return 9x +- 1 (<= 500) and 11x +- 1 (<= 700).
  [FG3] 600,000-Sign Milestone [500,003..600,001] (50,000 Moduli, 100,000 Signs, m <= 5).
  [FG4] Route-C [2,753..3,001] (750 Cases Closing [3..3,001] = 9,000 Cases!)
        & 5x +- 1 B_min(k) Peaks + OPT K = 13 ([1,001..2,500]).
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
print("REPORT FG: S_25 HAAR RESET, m=28/29 & DR 9x/11x, 600K SIGNS, & [2753..3001] + 5x OPT K")
print("=" * 102)


# =============================================================================
# [FG1] S_{25} POST-BARRIER HAAR RESET & NEXT-STEP INDEPENDENCE (MC 2,000 x 1,000-bit)
# =============================================================================
print("\n[FG1] S_{25} ({tau(n) > 25}) HAAR RESET & NEXT-STEP INDEPENDENCE TEST (MC 2,000 x 1,000-BIT)")

# Exact Ballot DP through K = 50 for sigma_{25} and sigma_{50}
r_min = [0] * 51
cur_r, p3, p2 = 0, 1, 1
for s in range(1, 51):
    p2 <<= 1
    while p3 < p2:
        cur_r += 1
        p3 *= 3
    r_min[s] = cur_r

st_d = {0: 1}
dp = {}
for s in range(1, 51):
    rm = r_min[s]
    nxt = {}
    for o, cnt in st_d.items():
        if o >= rm:
            nxt[o] = nxt.get(o, 0) + cnt
        if o + 1 >= rm:
            nxt[o + 1] = nxt.get(o + 1, 0) + cnt
    st_d = nxt
    dp[s] = sum(st_d.values())

sig25 = dp[25] / (1 << 25)
sig50 = dp[50] / (1 << 50)
dp_clear = 1.0 - sig50 / sig25

# Exact S_{24} -> S_{25} survivor enumeration (286,581 mod 2^24 -> 573,162 mod 2^25)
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
assert len(res24) == dp[24] == 286581 and dp[25] == 2 * len(res24) == 573162

py_rng = random.Random(20261201)
chosen = py_rng.sample(range(2 * len(res24)), 2000)
g1, g2, o1_arr, o2_arr = [], [], [], []
clear50 = 0
for ix in chosen:
    r25 = int(res24[ix >> 1]) + ((ix & 1) << 24)
    upper = py_rng.getrandbits(974) | (1 << 974)
    x0 = (upper << 25) | r25
    assert x0.bit_length() == 1000 and (x0 & 1) == 1
    cur, o1, tau = x0, 0, None
    for st in range(1, 26):
        if cur & 1:
            o1 += 1
            cur = (3 * cur + 1) >> 1
        else:
            cur >>= 1
        if tau is None and cur < x0:
            tau = st
    assert tau is None and cur >= x0
    x25 = cur
    o2 = 0
    for st in range(26, 51):
        if cur & 1:
            o2 += 1
            cur = (3 * cur + 1) >> 1
        else:
            cur >>= 1
        if tau is None and cur < x0:
            tau = st
    x50 = cur
    if tau is not None:
        clear50 += 1
    b0, b25, b50 = x0.bit_length(), x25.bit_length(), x50.bit_length()
    g1.append(b25 - b0 + math.log2((x25 >> (b25 - 52)) / (x0 >> (b0 - 52))))
    g2.append(b50 - b25 + math.log2((x50 >> (b50 - 52)) / (x25 >> (b25 - 52))))
    o1_arr.append(o1)
    o2_arr.append(o2)

g1_np, g2_np = np.array(g1), np.array(g2) / 25.0
o1_np, o2_np = np.array(o1_arr, dtype=float), np.array(o2_arr, dtype=float)
haar_drift = 0.5 * math.log2(0.75)
g2_mean = float(g2_np.mean())
g2_se = float(g2_np.std(ddof=1) / math.sqrt(2000))
cov_o = float(np.cov(o1_np, o2_np, ddof=1)[0, 1])
corr_o = float(np.corrcoef(o1_np, o2_np)[0, 1])
emp_clear = clear50 / 2000.0

assert abs(g2_mean - haar_drift) < 2.5 * g2_se
assert abs(corr_o) < 0.05
assert abs(emp_clear - dp_clear) < 0.025
print(f"  * Exact S_25 pool: |S_24|={len(res24):,d}, |S_25|={dp[25]:,d} (sigma_25={sig25:.6f}, sigma_50={sig50:.6e})")
print(
    f"  * First-block (0..24) on S_25 (n=2,000, 1,000-bit): E[log_2(T^25(x)/x)]={float(g1_np.mean()):+.6f} bits "
    f"(max={float(g1_np.max()):+.6f}, min={float(g1_np.min()):+.6f}, E[O_0..24]={float(o1_np.mean()):.4f})"
)
print(
    f"  * Post-barrier reset (25..49): E[log_2(T^50(x)/T^25(x))/25]={g2_mean:.6f} +- {g2_se:.6f} "
    f"(Haar={haar_drift:.6f}, z={(g2_mean - haar_drift)/g2_se:+.2f}); E[O_25..49]={float(o2_np.mean()):.4f}"
)
print(
    f"  * Independence & clearance: Cov(O_0..24, O_25..49)={cov_o:+.5f} (corr={corr_o:+.5f}); "
    f"P(tau<=50 | tau>25)={clear50}/2000={emp_clear:.6f} vs DP 1-sig50/sig25={dp_clear:.6f}"
)


# =============================================================================
# [FG2] UNBOUNDED m = 28 [21..31], m = 29 [5..19], & DR 9x+-1 (<=500), 11x+-1 (<=700)
# =============================================================================
print("\n[FG2] UNBOUNDED m = 28 [21..31], m = 29 [5..19], & DR 9x +- 1 (<=500), 11x +- 1 (<=700)")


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


mb28, bg28, p28, s28, f28 = unbounded_m_sweep(range(21, 32, 2), 28)
mb29, bg29, p29, s29, f29 = unbounded_m_sweep(range(5, 20, 2), 29)
assert p28 == [] and s28 == [] and f28 == [] and p29 == [] and s29 == [] and f29 == []
print(f"  * m=28 [21..31] (6 moduli, 12 signs -> [5..31] closure!): max_B_min={mb28}, B>1={bg28}, 0 primitive 28-cycles (sub=[], 0 {{1}})")
print(f"  * m=29 [5..19]  (8 moduli, 16 signs): max_B_min={mb29}, B>1={bg29}, 0 primitive 29-cycles (sub=[], 0 {{1}})")


def fast_dr_small(a_val, k_lim):
    pa = 1
    rp, rm = [], []
    for k in range(1, k_lim + 1):
        pa *= a_val
        k0 = pa.bit_length()
        p20, p21 = 1 << k0, 1 << (k0 - 1)
        r0_f = math.exp(k0 * log2_f / k)
        if r0_f - a_val < 1e-2:
            r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
            b0 = max(1, int(Decimal(1) / (r0 - a_val)) - 2)
        else:
            b0 = max(1, int(1.0 / (r0_f - a_val)) - 2)
        while (a_val * b0 + 1) ** k >= p20 * (b0 ** k):
            b0 += 1
        while b0 > 1 and (a_val * (b0 - 1) + 1) ** k < p20 * ((b0 - 1) ** k):
            b0 -= 1
        rp.append((k, k0, b0))
        r1_f = math.exp((k0 - 1) * log2_f / k)
        if a_val - r1_f < 1e-2:
            r1 = (Decimal(k0 - 1) * ln2 / Decimal(k)).exp()
            b1 = max(1, int(Decimal(1) / (a_val - r1)) - 2)
        else:
            b1 = max(1, int(1.0 / (a_val - r1_f)) - 2)
        while (a_val * b1 - 1) ** k <= p21 * (b1 ** k):
            b1 += 1
        while b1 > 1 and (a_val * (b1 - 1) - 1) ** k > p21 * ((b1 - 1) ** k):
            b1 -= 1
        rm.append((k, k0 - 1, b1))

    out = {}
    for sgn, tbl, lbl in ((+1, rp, f"{a_val}x+1"), (-1, rm, f"{a_val}x-1")):
        pk = max(tbl, key=lambda t: t[2])
        bmax = pk[2]
        assert bmax < 65536
        cur_s = [1]
        s_dict = {}
        max_K = 14 if bmax > 16384 else 12
        for K in range(1, max_K + 1):
            M = 1 << K
            cands = cur_s if K == 1 else (cur_s + [r + (M >> 1) for r in cur_s])
            nxt = []
            for r in cands:
                c, d = M, r
                dropped = False
                while (c & 1) == 0:
                    yc, yd = a_val * c, a_val * d + sgn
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
            if K in (10, 12, 14):
                s_dict[K] = set(cur_s)
        stbl = sorted([(b, k) for k, _, b in tbl if b > 1])
        act = {k for _, k in stbl}
        idx = 0
        mk = max(act) if act else 0
        cycs = []
        s10, s12, s14 = s_dict[10], s_dict[12], s_dict.get(14)
        for x0 in range(1, bmax, 2):
            while idx < len(stbl) and stbl[idx][0] <= x0:
                act.remove(stbl[idx][1])
                idx += 1
                mk = max(act) if act else 0
            if s14 is not None and x0 >= 16384:
                if (x0 & 16383) not in s14:
                    continue
            elif x0 >= 4096:
                if (x0 & 4095) not in s12:
                    continue
            elif x0 >= 1024:
                if (x0 & 1023) not in s10:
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
        out[lbl] = (bmax, pk[0], pk[1], cycs)
    return out


dr9 = fast_dr_small(9, 500)
dr11 = fast_dr_small(11, 700)
assert dr9["9x+1"][3] == [] and dr9["9x-1"][3] == [(1, (1,))]
assert dr11["11x+1"][3] == [] and dr11["11x-1"][3] == []
print(
    f"  * DR 9x+-1 (<=500):  9x+1 B_max={dr9['9x+1'][0]:,d}(k={dr9['9x+1'][1]},K={dr9['9x+1'][2]}) EMPTY; "
    f"9x-1 B_max={dr9['9x-1'][0]:,d}(k={dr9['9x-1'][1]},K={dr9['9x-1'][2]}) ONLY {{1}}!"
)
print(
    f"  * DR 11x+-1 (<=700): 11x+1 B_max={dr11['11x+1'][0]:,d}(k={dr11['11x+1'][1]},K={dr11['11x+1'][2]}) EMPTY; "
    f"11x-1 B_max={dr11['11x-1'][0]:,d}(k={dr11['11x-1'][1]},K={dr11['11x-1'][2]}) EMPTY!"
)


# =============================================================================
# [FG3] 600,000-SIGN MILESTONE [500,003..600,001] (50,000 MODULI, 100,000 SIGNS)
# =============================================================================
print("\n[FG3] 600,000-SIGN MILESTONE [500,003..600,001] (50,000 MODULI, 100,000 SIGNS, m <= 5)")
bgt1_600k, cycs_600k = [], []
for a in range(500003, 600002, 2):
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
            bgt1_600k.append((f"{a}x+1", m, k0, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur + 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == k0 and x0 == min(seen):
                    cycs_600k.append((f"{a}x+1", m, x0))
        if (a - 1) ** m <= p21:
            b = 2
            while (a * b - 1) ** m <= p21 * (b ** m):
                b += 1
            bgt1_600k.append((f"{a}x-1", m, k0 - 1, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur - 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == (k0 - 1) and x0 == min(seen):
                    cycs_600k.append((f"{a}x-1", m, x0))

assert len(bgt1_600k) == 10 and all(x0 == 1 and lbl in ("524287x+1", "524289x-1") for lbl, _, x0 in cycs_600k)
assert len(cycs_600k) == 10
print("  * [500,003..600,001]: B_min>1 ONLY at 524,287x+1 & 524,289x-1 (2^19+-1, m=1..5 -> ONLY {1})!")
print("    99,990/100,000 EMPTY (0 non-{1} across ALL 100,000 signs!), CLOSING 300,000 ODD MODULI = 600,000 SIGNS [3..600,001]!!")


# =============================================================================
# [FG4] ROUTE-C [2,753..3,001] (CLOSES [3..3,001]!) & 5x+-1 B_min + OPT K (1001..2500)
# =============================================================================
print("\n[FG4] ROUTE-C [2,753..3,001] (CLOSES [3..3,001] = 9,000 CASES!) & 5x +- 1 OPT K ([1,001..2,500])")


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

for a in range(2753, 3002, 2):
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
assert over_s55 == [] and fixed1_rc == [] and max_Ksm == 3164 and max_br == 8 and max_e == 683
assert max_T_info == (1933, "2821x-1 (m=3)") and max_st_rc == 20 and comp_max_pf == 997
print(
    f"  * Route-C [2,753..3,001] (125 moduli = 750 cases, m=1..3, B=12 / E=76 -> CLOSES [3..3,001] = 9,000 CASES!): ALL 750/750 EMPTY!"
)
print(
    f"    - Bridges > SCALE55: 0/375 fail (max_e={max_e}, max_q={top_q_rc[0][0]:.3e}@a={top_q_rc[0][1]}); "
    f"{new_p_rc} new primes (N<=8 atanh) + {125-new_p_rc} composites (max_pf={comp_max_pf})"
)
print(
    f"    - Budgets: max K_sm={max_Ksm}, max brackets={max_br}, max T={max_T_info[0]:,d} ({max_T_info[1]}), max_st={max_st_rc}; "
    f"top q>1e26: {[(a, f'{q:.3e}') for q, a in top_q_rc]}"
)

# 5x +- 1 B_min(k) peaks (1,001..2,500) & OPT K
alpha5 = Decimal(5).ln() / ln2
_, p5_cf, q5_cf = cf_conv(alpha5, steps=20)
assert q5_cf[:7] == [1, 3, 28, 59, 146, 643, 4004]
peaks_5p, peaks_5m = [], []
p5 = 5 ** 1000
for k in range(1001, 2501):
    p5 *= 5
    k0 = p5.bit_length()
    r0_f = math.exp(k0 * log2_f / k)
    b0 = max(1, int(Decimal(1) / ((Decimal(k0) * ln2 / Decimal(k)).exp() - 5)) - 2) if r0_f - 5.0 < 1e-2 else max(1, int(1.0 / (r0_f - 5.0)) - 2)
    while (5 * b0 + 1) ** k >= (1 << k0) * (b0 ** k):
        b0 += 1
    if b0 > 65536:
        peaks_5p.append((k, k0, b0))
    r1_f = math.exp((k0 - 1) * log2_f / k)
    b1 = max(1, int(Decimal(1) / (5 - (Decimal(k0 - 1) * ln2 / Decimal(k)).exp())) - 2) if 5.0 - r1_f < 1e-2 else max(1, int(1.0 / (5.0 - r1_f)) - 2)
    while (5 * b1 - 1) ** k <= (1 << (k0 - 1)) * (b1 ** k):
        b1 += 1
    if b1 > 65536:
        peaks_5m.append((k, k0 - 1, b1))

peaks_5p.sort(key=lambda t: (-t[2], t[0]))
peaks_5m.sort(key=lambda t: (-t[2], t[0]))


def s5_dict(sgn):
    cur_s = [1]
    sd = {}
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
        sd[K] = list(cur_s)
    return sd


opt5 = {}
for sgn, lbl, B in ((+1, "5x+1", peaks_5p[0][2]), (-1, "5x-1", peaks_5m[0][2])):
    sd = s5_dict(sgn)
    rows = {}
    for K in range(8, 17):
        M = 1 << K
        invM = pow(M, -1, 5)
        eq1 = 0
        for r in sd[K]:
            if r > B:
                continue
            mj = (B - r) // M
            if mj >= 1:
                bj = (-r * invM) % 5
                cb = (mj // 5) + (1 if (mj % 5) >= bj and bj > 0 else 0)
                eq1 += mj - cb
        sm_raw = sum(1 for x in range(1, M, 2) if x % 5 != 0)
        sm_nest = sum(1 for x in range(1, 256, 2) if x % 5 != 0)
        for kk in range(8, K):
            off = 1 << kk
            sm_nest += sum(1 for r in sd[kk] if (r + off) % 5 != 0)
        rows[K] = (len(sd[K]), eq1 + sm_nest, (M // 2) + eq1 + sm_nest, eq1 + sm_raw)
    ok_k = min(rows, key=lambda K: rows[K][2])
    opt5[lbl] = (B, ok_k, rows)
    assert ok_k == 13

print(
    f"  * 5x+-1 [1,001..2,500] CF q_5=643 -> q_6=4,004 (beyond 2,500): "
    f"5x+1 max B_min={peaks_5p[0][2]:,d} (k={peaks_5p[0][0]}=2*q5, K={peaks_5p[0][1]} & k=1929=3*q5; >65536 count={len(peaks_5p)})"
)
print(
    f"    5x-1 max B_min={peaks_5m[0][2]:,d} (k={peaks_5m[0][0]}=146+3*643, K={peaks_5m[0][1]}; next={peaks_5m[1]}; >65536 count={len(peaks_5m)})"
)
for lbl in ("5x+1", "5x-1"):
    B, ok_k, rows = opt5[lbl]
    print(
        f"    {lbl} OPT K={ok_k} (mod {1<<ok_k}, B={B:,d}): nest={rows[ok_k][1]:,d} (W={rows[ok_k][2]:,d}) "
        f"vs K=12 W={rows[12][2]:,d}, K=14 W={rows[14][2]:,d} | raw={rows[ok_k][3]:,d}"
    )

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FG ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
