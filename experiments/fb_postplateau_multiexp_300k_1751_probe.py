#!/usr/bin/env python3
"""
Report FB (300,000-Sign Milestone!!):
  [FB1] Post-Plateau sigma_{26} (mod 2^{26} Exact Drop!) & Stepwise Hazard Rate (K = 10..26).
  [FB2] Multi-Modulus Expander Spectrum sup_p |lam_2(P_p(ax+1))| (a in {3,5,7,9,11,13}, p<=151)
        & Exact Integer Charpoly of 7 * P_7(5x+1) Explaining 7-Adic Lock at 0.757719.
  [FB3] 300,000-Sign Milestone [250,003..300,001] (25,000 Moduli, 50,000 Signs, m<=5 Unbounded!),
        Unbounded m = 23 [21..31] (Closes [5..31]), m = 24 [5..19], & Direct-Return 9x+-1 (<=400).
  [FB4] Next Lean Scouts: 3x+1 OPT K = 16 -> 17 Flip at C.K <= 10,280 (7.80M) vs C.K <= 10,945 (9.33M)
        & Complete Route-C [1,503..1,751] Census (125 Moduli = 750 Cases, B=11, E=73, SCALE55).
"""

import math
import time
from decimal import Decimal, getcontext
import numpy as np
import scipy.linalg as la

t0 = time.perf_counter()
getcontext().prec = 100
ln2 = Decimal(2).ln()
log2_f = float(ln2)
SCALE55 = 10 ** 55
L2_55 = 6931471805599453094172321214581765680755001343602552536
U2_55 = 6931471805599453094172321214581765680755001343602552551

print("=" * 102)
print("REPORT FB: mod 2^26 HAZARD, sup_p SPECTRUM & 5x+1 CHARPOLY, 300K SIGNS + m=23/24, & K=17/1751 SCOUT")
print("=" * 102)


# =============================================================================
# [FB1] POST-PLATEAU sigma_{26} (mod 2^26) & STEPWISE HAZARD RATE (K = 10..26)
# =============================================================================
print("\n[FB1] POST-PLATEAU sigma_{26} (mod 2^26 DROP) & STEPWISE HAZARD RATE (K = 10..26)")
states = {0: 1}
dp = {}
for s in range(1, 27):
    nxt = {}
    p2s = 1 << s
    for o, cnt in states.items():
        if (3 ** o) >= p2s:
            nxt[o] = nxt.get(o, 0) + cnt
        if (3 ** (o + 1)) >= p2s:
            nxt[o + 1] = nxt.get(o + 1, 0) + cnt
    states = nxt
    dp[s] = sum(states.values())

M26 = 1 << 26
counts26 = [0] * 27
step26 = M26 // 4
for ch in range(4):
    lo = M26 + 1 + ch * step26
    hi = lo + step26
    x0 = np.arange(lo, hi, 2, dtype=np.uint64)
    cur = (3 * x0 + 1) >> np.uint64(1)
    kp = cur >= x0
    cur = cur[kp]
    x0 = x0[kp]
    counts26[1] += len(x0)
    for s in range(2, 27):
        odd = (cur & np.uint64(1)) == 1
        cur = np.where(odd, (3 * cur + 1) >> np.uint64(1), cur >> np.uint64(1))
        kp = cur >= x0
        cur = cur[kp]
        x0 = x0[kp]
        counts26[s] += len(x0)

for s in range(1, 27):
    assert counts26[s] == (dp[s] << (26 - s)), f"Mismatch at s={s}"

haz_rows = []
plateaus = []
for K in range(10, 27):
    r_min = 0
    while (3 ** r_min) < (1 << K):
        r_min += 1
    sig = dp[K] / (1 << K)
    psig = dp[K - 1] / (1 << (K - 1))
    haz = (psig - sig) / psig
    haz_rows.append((K, r_min, dp[K], sig, haz))
    if haz == 0.0:
        plateaus.append(K)

assert plateaus == [11, 14, 17, 19, 22, 25]
assert dp[26] == 1037374 and abs(haz_rows[-1][3] - 0.015458) < 1e-6 and abs(haz_rows[-1][4] - 0.09504) < 1e-4
print(
    f"  * Exact mod 2^26 (67,108,864 states, DP == vec): sigma_24=sigma_25={haz_rows[14][3]:.6f} (r_min=16) "
    f"-> POST-PLATEAU DROP sigma_26={haz_rows[-1][3]:.6f} (1,037,374/2^26, r_min=17, haz=-{100*haz_rows[-1][4]:.3f}%!)"
)
print(
    "  * Exact (K, r_min, sigma_K, haz) K=10..26: "
    + " | ".join(f"{K}(r={r}):{s:.6f}({100*h:.2f}%)" for K, r, _, s, h in haz_rows)
)
print(f"  * Zero-drop plateau steps (r_min(K)==r_min(K-1)): K in {plateaus} -> hazard = 0.000% identically!")


# =============================================================================
# [FB2] MULTI-MODULUS EXPANDER SPECTRUM (p <= 151) & 7*P_7(5x+1) CHARPOLY
# =============================================================================
print("\n[FB2] MULTI-MODULUS EXPANDER SPECTRUM sup_p |lam_2(P_p(ax+1))| (p<=151) & EXACT 7*P_7(5x+1) CHARPOLY")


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


M7_5 = np.rint(7 * syr_P(7, 5, 1)).astype(np.int64)
assert np.allclose(M7_5 / 7.0, syr_P(7, 5, 1))
traces_5 = []
Ak = np.eye(7, dtype=object)
M7o = M7_5.astype(object)
for k in range(1, 8):
    Ak = Ak @ M7o
    traces_5.append(int(np.trace(Ak)))
es_5 = [1]
for k in range(1, 8):
    s = sum(((-1) ** (i - 1)) * es_5[k - i] * traces_5[i - 1] for i in range(1, k + 1))
    assert s % k == 0
    es_5.append(s // k)
cp_5 = [((-1) ** k) * es_5[k] for k in range(8)]
q6_5 = []
rem = 0
for c in cp_5[:-1]:
    rem = rem * 7 + c
    q6_5.append(rem)
assert cp_5[-1] + 7 * rem == 0
assert q6_5 == [1, 0, -46, 0, 588, 0, -2401]
roots_q6 = np.sort(np.abs(np.roots(q6_5) / 7.0))[::-1]
assert abs(roots_q6[0] - 0.75771904) < 1e-6

# Check quotient lifting eigenvector across P_7 -> P_49 -> P_343 for 5x+1
P7_5 = syr_P(7, 5, 1)
ev7, vec7 = la.eig(P7_5)
i2_7 = int(np.argsort(np.abs(ev7))[-2])
v_lift = vec7[:, i2_7][np.arange(49) % 7]
res_lift49 = float(np.linalg.norm(syr_P(49, 5, 1) @ v_lift - ev7[i2_7] * v_lift) / np.linalg.norm(v_lift))
assert res_lift49 < 1e-13
print(f"  * 7*P_7(5x+1) traces={traces_5} -> exact charpoly = (t - 7)(t^6 - 46t^4 + 588t^2 - 2401)")
print(f"    (roots/7 top |lam|={roots_q6[0]:.6f}; mod-7 eigenmode lifts verbatim to P_49 with residual={res_lift49:.2e}!)")

primes_151 = [p for p in range(5, 152) if all(p % d != 0 for d in range(2, int(p ** 0.5) + 1))]
spec_summary = {}
for a in (3, 5, 7, 9, 11, 13):
    vals = []
    for p in primes_151:
        if a % p == 0:
            continue
        mags = np.sort(np.abs(la.eigvals(syr_P(p, a, 1), check_finite=False)))[::-1]
        vals.append((float(mags[1]), p))
    vals_only = [v for v, _ in vals]
    mx, mn, md = max(vals), min(vals), float(np.median(vals_only))
    gt = [(p, round(v, 4)) for v, p in vals if v >= 0.701]
    mx_ge7 = max((v, p) for v, p in vals if p >= 7)
    spec_summary[a] = (len(vals), mx, mx_ge7, md, mn, gt)
    print(
        f"  * a={a:2d} ({len(vals)} primes<=151, p∤a): max={mx[0]:.6f}(p={mx[1]:2d}), "
        f"max(p>=7)={mx_ge7[0]:.6f}(p={mx_ge7[1]:2d}), med={md:.6f}, min={mn[0]:.6f}(p={mn[1]:2d}), >=0.701={gt}"
    )

assert spec_summary[3][3] < min(spec_summary[a][3] for a in (5, 7, 9, 11, 13))
assert spec_summary[3][5] == [] and spec_summary[7][5] == [] and spec_summary[11][5] == [] and spec_summary[13][5] == []
assert len(spec_summary[5][5]) == 1 and len(spec_summary[9][5]) == 1


# =============================================================================
# [FB3] 300K-SIGN MILESTONE [250,003..300,001], m=23/24, & DR 9x+-1 (<=400)
# =============================================================================
print("\n[FB3] 300,000-SIGN MILESTONE [250,003..300,001], UNBOUNDED m=23 [21..31] / m=24 [5..19], & DR 9x<=400")

bgt1_300k = []
cycs_300k = []
ln2_f = math.log(2.0)
for a in range(250003, 300002, 2):
    la_f = math.log(a)
    pa = 1
    for m in range(1, 6):
        pa *= a
        k0 = pa.bit_length()
        p20 = 1 << k0
        p21 = p20 >> 1
        # Check exact B_min > 1 iff x0=1 fails (a*1+1)^m < p20 (for +1) or (a*1-1)^m > p21 (for -1)
        if (a + 1) ** m >= p20:
            # B_min > 1 for +1
            b = 2
            while (a * b + 1) ** m >= p20 * (b ** m):
                b += 1
            bgt1_300k.append((f"{a}x+1", m, b))
            for x0 in range(1, b, 2):
                cur, tv, seen, ok = x0, 0, [], True
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur + 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if ok and cur == x0 and tv == k0 and x0 == min(seen):
                    cycs_300k.append((f"{a}x+1", m, len(set(seen)), x0))
        if (a - 1) ** m <= p21:
            b = 2
            while (a * b - 1) ** m <= p21 * (b ** m):
                b += 1
            bgt1_300k.append((f"{a}x-1", m, b))
            for x0 in range(1, b, 2):
                cur, tv, seen, ok = x0, 0, [], True
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur - 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if ok and cur == x0 and tv == (k0 - 1) and x0 == min(seen):
                    cycs_300k.append((f"{a}x-1", m, len(set(seen)), x0))

assert set(lbl for lbl, _, _ in bgt1_300k) == {"262143x+1", "262145x-1"}
assert all(us == 1 and x0 == 1 for _, _, us, x0 in cycs_300k) and len(cycs_300k) == 10
print(
    f"  * [250,003..300,001] (25,000 moduli, 50,000 signs, m<=5 EXACT unbounded!): B_min>1 ONLY at 262,143x+1 & 262,145x-1 (B_min=2),"
)
print(
    "    hitting ONLY {1} (0/50,000 non-{1} cycles!), CLOSING 150,000 ODD MODULI = 300,000 SIGNS [3..300,001]!!"
)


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


mb23, bg23, p23, s23, f23 = unbounded_m_sweep(range(21, 32, 2), 23)
mb24, bg24, p24, s24, f24 = unbounded_m_sweep(range(5, 20, 2), 24)
assert mb23 == (68, "21x-1 (K=101)") and p23 == [] and s23 == [] and f23 == []
assert mb24 == (120, "11x-1 (K=83)") and p24 == [] and f24 == []
assert s24 == [("5x+1", 3, (13, 33, 83)), ("5x+1", 3, (17, 43, 27))]
print(f"  * m=23 [21..31] (6 moduli, 12 signs -> [5..31] closure!): max_B_min={mb23}, B>1={bg23}, 0 primitive 23-cycles (sub=[], 0 {{1}})")
print(f"  * m=24 [5..19]  (8 moduli, 16 signs): max_B_min={mb24}, B>1={bg24}, 0 primitive 24-cycles (sub=5x+1 3-cyc repeats, 0 {{1}})")

pa = 1
rp9, rm9 = [], []
for k in range(1, 401):
    pa *= 9
    k0 = pa.bit_length()
    r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
    b0 = max(1, int(Decimal(1) / (r0 - 9)) - 1)
    while (9 * b0 + 1) ** k >= (1 << k0) * (b0 ** k):
        b0 += 1
    rp9.append((k, k0, b0))
    r1 = (Decimal(k0 - 1) * ln2 / Decimal(k)).exp()
    b1 = max(1, int(Decimal(1) / (9 - r1)) - 1)
    while (9 * b1 - 1) ** k <= (1 << (k0 - 1)) * (b1 ** k):
        b1 += 1
    rm9.append((k, k0 - 1, b1))

dr9_info = {}
for is_p, tbl, lbl in ((True, rp9, "9x+1"), (False, rm9, "9x-1")):
    bmax = max(b for _, _, b in tbl)
    pk = max(tbl, key=lambda t: t[2])
    sgn = 1 if is_p else -1
    hits, f1_cnt = [], 0
    for x0 in range(1, bmax, 2):
        need = [k for k, _, b in tbl if x0 < b]
        mk = max(need)
        cur, seen = x0, []
        for st in range(1, mk + 1):
            seen.append(cur)
            y = 9 * cur + sgn
            if y <= 0:
                break
            cur = y >> ((y & -y).bit_length() - 1)
            if cur == x0 and st in need and x0 == min(seen):
                if len(set(seen)) == 1:
                    f1_cnt += 1
                else:
                    hits.append((st, tuple(seen)))
    assert hits == []
    dr9_info[lbl] = (bmax, pk[0], pk[1], f1_cnt)

assert dr9_info["9x+1"] == (16631, 153, 485, 0) and dr9_info["9x-1"] == (18712, 359, 1138, 400)
print(
    f"  * Direct-return 9x+-1 (1<=C.K<=400): ZERO non-{{1}} cycles! "
    f"9x+1 B_max={dr9_info['9x+1'][0]:,d} (k={dr9_info['9x+1'][1]},K={dr9_info['9x+1'][2]}, EMPTY) | "
    f"9x-1 B_max={dr9_info['9x-1'][0]:,d} (k={dr9_info['9x-1'][1]},K={dr9_info['9x-1'][2]}, ONLY {{1}}x400)"
)


# =============================================================================
# [FB4] 3x+1 <= 10,945 (OPT K=16->17 FLIP) & [1,503..1,751] ROUTE-C CENSUS
# =============================================================================
print("\n[FB4] 3x+1 C.K<=10,280 / <=10,945 (OPT K = 16 -> 17 FLIP!) & [1,503..1,751] ROUTE-C CENSUS (750 CASES)")

# Verify C.K <= 10,280 (B=7,797,317) & C.K <= 10,945 (B=9,327,011) vs 10,281 / 10,946
for m_chk, exp_B in ((9616, 7797317), (10280, 8444), (10281, 9327011), (10945, 8991), (10946, 11269200)):
    p3 = 3 ** m_chk
    k = p3.bit_length()
    p2 = 1 << k
    r = (Decimal(k) * ln2 / Decimal(m_chk)).exp()
    b = max(1, int(Decimal(1) / (r - 3)) - 1)
    while (3 * b + 1) ** m_chk >= p2 * (b ** m_chk):
        b += 1
    assert b == exp_B, f"Unexpected B at m={m_chk}: {b} != {exp_B}"

cur_s = [1]
sdict = {}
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
    sdict[k] = list(cur_s)

for kb, B, exp_opt in ((10280, 7797317, 16), (10945, 9327011, 17)):
    c_nest = {}
    c_raw = {}
    for K in (15, 16, 17, 18):
        M = 1 << K
        invM = M % 3
        eq1 = 0
        for r in sdict[K]:
            if r > B:
                continue
            mj = (B - r) // M
            if mj >= 1:
                bj = (-r * invM) % 3
                cb = (mj // 3) if bj == 0 else ((mj - bj) // 3 + 1 if mj >= bj else 0)
                eq1 += mj - cb
        sm_raw = sum(1 for x in range(5, M, 2) if x % 3 != 0)
        sm_nest = sum(1 for x in range(5, 1024, 2) if x % 3 != 0)
        for kk in range(10, K):
            off = 1 << kk
            sm_nest += sum(1 for rr in sdict[kk] if (rr + off) % 3 != 0)
        c_raw[K] = (eq1 + sm_raw, (M // 2) + eq1 + sm_raw)
        c_nest[K] = (eq1 + sm_nest, (M // 2) + eq1 + sm_nest)
    opt_k = min(c_nest, key=lambda K: c_nest[K][1])
    assert opt_k == exp_opt
    print(
        f"  * 3x+1 C.K<={kb:5d} (B={B:9,d}): OPT K={opt_k} | "
        f"K=16(mod 65536): nest={c_nest[16][0]:,d} (W={c_nest[16][1]:,d}) vs "
        f"K=17(mod 131072, 5018/65536=7.66%): nest={c_nest[17][0]:,d} (W={c_nest[17][1]:,d}, raw={c_raw[17][0]:,d})"
    )

M17 = 1 << 17
leaves17 = [x for x in range(5, M17, 2) if x % 3 != 0]
for r in sdict[17]:
    j = 1
    while True:
        x = j * M17 + r
        if x > 9327011:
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
assert len(leaves17) == 278399 and max_st17 == 145 and max_v17 == 23 and max_x17 == 9280639
print(f"    - K=17 exhaustive B=9,327,011 check: 278,399 raw leaves -> max_st={max_st17}, max_v={max_v17} (NEW peak at x_0={max_x17:,d}!)")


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


k0_73 = (1 << 73) - 1
SCALE120 = 1 << 120
max_Ksm, max_br, max_e, max_st_rc = 0, 0, 0, 0
max_T_info = (0, "")
top_q_rc, top_T_rc, over_rc = [], [], []
new_p_rc, comp_max_pf = 0, 0

for a in range(1503, 1752, 2):
    assert a.bit_length() == 11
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
        if q_cf[n] > 10 * k0_73:
            break
    ks_by_m = {}
    for m in (1, 2, 3):
        Dnum = math.ceil(float(sum(alpha ** j for j in range(m))) * 100.0)
        assert Dnum * (15000 * (11 ** 2) * (74 ** 4) + 4) * 1000 < (1 << 73) * 69314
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
            if cur_end >= k0_73:
                break
        if cur_end < k0_73:
            over_rc.append((a, m))
        assert cur_end >= k0_73
        ks = best_st - 1
        ks_by_m[m] = ks
        max_Ksm = max(max_Ksm, ks)
        cur = ks + 1
        nch, qm = 0, 0
        while cur <= k0_73:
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
        if m == 1 and qm > 10 ** 25:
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
        if max(Tp, Tm) >= 150:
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
assert over_rc == [] and max_Ksm == 2393 and max_br == 7 and max_e == 673
assert max_T_info == (1318, "1741x-1 (m=3)") and max_st_rc == 19
print(
    f"  * Route-C [1,503..1,751] (125 moduli = 750 cases, m=1..3, B=11 / E=73): ALL 750/750 EMPTY (0 non-{{1}}, 0 {{1}})!"
)
print(
    f"    - Bridges > B=11 / SCALE55: 0/375 chains fail (max_e={max_e}, max_q={top_q_rc[0][0]:.3e} at a={top_q_rc[0][1]}); "
    f"{new_p_rc} new primes (N<=8 atanh) + {125-new_p_rc} composites (max_pf={comp_max_pf})"
)
print(
    f"    - Budgets: max K_sm={max_Ksm}, max brackets={max_br}, max T={max_T_info[0]} ({max_T_info[1]}), max_st={max_st_rc}; "
    f"top q>1e25: {[(a, f'{q:.3e}') for q, a in top_q_rc]}; top T>=150: {[(a, m, Tp, Tm) for _, a, m, Tp, Tm in top_T_rc]}"
)

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FB ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
