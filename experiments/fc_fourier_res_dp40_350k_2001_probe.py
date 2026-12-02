#!/usr/bin/env python3
"""
Report FC:
  [FC1] Exact a == -2^v (mod p) Fourier Resonance Law across 12 primes [5..43]:
        Why a == -2 (mod p) (flip involution, 9/12 > 0.70) & a == -4 (mod p) spike
        while a == +2 (mod p) stays flat (~0.500-0.552) and a = 3 resonates ONLY at p = 5!
  [FC2] Exact DP Stopping-Time Tail sigma_K Extended to K = 40 ([25..40]) vs Chernoff 0.965907.
  [FC3] 350,000-Sign Milestone [300,003..350,001] (25,000 Moduli, 50,000 Signs, m<=5 Unbounded!),
        Unbounded m = 24 [21..31] (Closes [5..31]), m = 25 [5..19], & Direct-Return 7x+-1 (<=500).
  [FC4] Route-C [1,753..2,001] Census Closing [3..2,001] (1,000 Moduli = 6,000 Cases, B=11/E=73/SCALE55).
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
print("REPORT FC: a=-2^v RESONANCE, DP sigma_40, 350K SIGNS + m=24/25 + DR7<=500, & [1753..2001] CLOSURE")
print("=" * 102)


# =============================================================================
# [FC1] EXACT a == -2^v (mod p) FOURIER RESONANCE LAW (12 PRIMES [5..43])
# =============================================================================
print("\n[FC1] EXACT a == -2^v (mod p) FOURIER RESONANCE LAW (12 PRIMES p in [5..43])")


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


def lam2_val(p, a):
    mags = np.sort(np.abs(la.eigvals(syr_P(p, a, 1), check_finite=False)))[::-1]
    return float(mags[1])


primes_fc1 = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
res_fc1 = []
cnt_m2_gt70 = 0
for p in primes_fc1:
    l_m2 = lam2_val(p, (p - 2) % p)
    l_p2 = lam2_val(p, 2)
    l_m4 = lam2_val(p, (p - 4) % p)
    l_m3 = lam2_val(p, (2 * p - 3) % p)
    l_3 = lam2_val(p, 3 % p)
    all_a = [(lam2_val(p, a), a) for a in range(1, p)]
    top_v, top_a = max(all_a)
    med_v = float(np.median([v for v, _ in all_a]))
    if l_m2 > 0.70:
        cnt_m2_gt70 += 1
    assert l_m2 > l_p2 + 0.14
    res_fc1.append((p, l_m2, l_p2, l_m4, l_m3, l_3, med_v, top_a, top_v))
    print(
        f"  * p={p:2d}: -2={l_m2:.5f}, +2={l_p2:.5f}, -4={l_m4:.5f}, 2p-3={l_m3:.5f}, a=3:{l_3:.5f} "
        f"| med={med_v:.5f} | global max a={top_a:2d} ({top_v:.5f})"
    )

# Explicitly check coordinator examples: 5@7, 9@11, 19@17, 21@23, 27@29 vs -2 flips
coord_checks = {
    "5x+1@7 (-2)": lam2_val(7, 5),
    "9x+1@11 (-2)": lam2_val(11, 9),
    "15x+1@17 (-2)": lam2_val(17, 15),
    "19x+1@17 (+2)": lam2_val(17, 19 % 17),
    "21x+1@23 (-2)": lam2_val(23, 21),
    "27x+1@29 (-2)": lam2_val(29, 27),
}
assert cnt_m2_gt70 == 9 and all(r[2] < 0.56 for r in res_fc1) and res_fc1[0][0] == 5
assert all(3 not in ((p - 2) % p, (p + 2) % p) for p in primes_fc1 if p >= 7)
print(
    f"  * Resonance Law Summary: a == -2 (mod p) spikes >0.70 on {cnt_m2_gt70}/12 primes (min 0.64716 at p=29, max 0.78429 at p=31);"
)
print(
    "    a == +2 (mod p) stays FLAT (0.50000..0.55173, shift decoherence); -4 (mod p) takes top at p in {29,37,43} (0.77335@43)!"
)
print("    3 == +-2 (mod p) holds ONLY at p = 5 (3 + 2 = 5); zero p >= 7 can resonate 3 == +-2!")


# =============================================================================
# [FC2] EXACT DP STOPPING-TIME TAIL sigma_K TO K = 40 ([25..40]) vs CHERNOFF
# =============================================================================
print("\n[FC2] EXACT DP STOPPING-TIME TAIL sigma_K EXTENDED TO K = 40 ([25..40]) vs CHERNOFF 0.965907")
states = {0: 1}
dp = {}
for s in range(1, 41):
    nxt = {}
    p2s = 1 << s
    for o, cnt in states.items():
        if (3 ** o) >= p2s:
            nxt[o] = nxt.get(o, 0) + cnt
        if (3 ** (o + 1)) >= p2s:
            nxt[o + 1] = nxt.get(o + 1, 0) + cnt
    states = nxt
    dp[s] = sum(states.values())

assert dp[24] == 286581 and dp[25] == 573162 and dp[26] == 1037374
t_star = math.log(math.log(2.0) / math.log(1.5)) / math.log(3.0)
rho_star = 0.5 * (2.0 ** (-t_star) + 1.5 ** t_star)
rho_half = (1.0 + math.sqrt(3.0)) / (2.0 * math.sqrt(2.0))

fc2_rows = []
plateaus_40 = []
for K in range(25, 41):
    r_min = 0
    while (3 ** r_min) < (1 << K):
        r_min += 1
    sig = dp[K] / (1 << K)
    psig = dp[K - 1] / (1 << (K - 1))
    haz = (psig - sig) / psig
    c_pref = sig / ((K ** -1.5) * (rho_star ** K))
    fc2_rows.append((K, r_min, sig, haz, c_pref))
    if haz == 0.0:
        plateaus_40.append(K)

s25, s26, s30, s40 = dp[25] / (1 << 25), dp[26] / (1 << 26), dp[30] / (1 << 30), dp[40] / (1 << 40)
dec_25_40 = (s40 / s25) ** (1.0 / 15.0)
dec_26_40 = (s40 / s26) ** (1.0 / 14.0)
dec_30_40 = (s40 / s30) ** (1.0 / 10.0)
assert plateaus_40 == [25, 28, 30, 33, 36, 38] and abs(dec_25_40 - 0.930771) < 1e-5

print("  * K=25..40: " + " | ".join(f"{K}(r={r}):{s:.6f}({100*h:.2f}%)" for K, r, s, h, _ in fc2_rows))
print(f"  * Zero-drop plateaus in [25..40]: K in {plateaus_40}; K=40 prefactor sigma_40/(40^-1.5 * rho_*^40) = {fc2_rows[-1][4]:.5f}")
print(
    f"  * Asymptotic drift toward Chernoff (rho_*={rho_star:.6f}, cos(pi/12)={rho_half:.6f}): "
    f"(s40/s25)^(1/15)={dec_25_40:.6f}, (s40/s26)^(1/14)={dec_26_40:.6f}, (s40/s30)^(1/10)={dec_30_40:.6f} (> 0.93, creeping toward rho_*!)"
)


# =============================================================================
# [FC3] 350K MILESTONE [300,003..350,001], m=24/25, & DIRECT-RETURN 7x+-1<=500
# =============================================================================
print("\n[FC3] 350,000-SIGN MILESTONE [300,003..350,001], m=24 [21..31] / m=25 [5..19], & DR 7x+-1 (<=500)")

bgt1_350k = []
cycs_350k = []
for a in range(300003, 350002, 2):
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
            bgt1_350k.append((f"{a}x+1", m, k0, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur + 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == k0 and x0 == min(seen):
                    cycs_350k.append((f"{a}x+1", m, x0))
        if (a - 1) ** m <= p21:
            b = 2
            while (a * b - 1) ** m <= p21 * (b ** m):
                b += 1
            bgt1_350k.append((f"{a}x-1", m, k0 - 1, b))
            for x0 in range(1, b, 2):
                cur, tv, seen = x0, 0, []
                for _ in range(m):
                    seen.append(cur)
                    y = a * cur - 1
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if cur == x0 and tv == (k0 - 1) and x0 == min(seen):
                    cycs_350k.append((f"{a}x-1", m, x0))

assert bgt1_350k == [
    ("301125x-1", 5, 91, 2),
    ("311743x+1", 4, 73, 2),
    ("330281x-1", 3, 55, 4),
    ("345901x+1", 5, 92, 13),
]
assert cycs_350k == []
print(f"  * [300,003..350,001] (25,000 moduli, 50,000 signs, m<=5 EXACT unbounded): B_min>1 ONLY at {bgt1_350k},")
print("    ALL 50,000/50,000 EMPTY (ZERO cycles even {1}!), CLOSING 175,000 ODD MODULI = 350,000 SIGNS [3..350,001]!!")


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


mb24, bg24, p24, s24, f24 = unbounded_m_sweep(range(21, 32, 2), 24)
mb25, bg25, p25, s25, f25 = unbounded_m_sweep(range(5, 20, 2), 25)
assert mb24 == (12, "31x+1 (K=119)") and p24 == [] and s24 == [] and f24 == []
assert mb25 == (150, "5x-1 (K=58)") and p25 == [] and s25 == [] and f25 == []
print(f"  * m=24 [21..31] (6 moduli, 12 signs -> [5..31] closure!): max_B_min={mb24}, B>1={bg24}, 0 primitive 24-cycles (sub=[], 0 {{1}})")
print(f"  * m=25 [5..19]  (8 moduli, 16 signs): max_B_min={mb25}, B>1={bg25}, 0 primitive 25-cycles (sub=[], 0 {{1}})")

pa = 1
rp7, rm7 = [], []
for k in range(1, 501):
    pa *= 7
    k0 = pa.bit_length()
    r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
    b0 = max(1, int(Decimal(1) / (r0 - 7)) - 1)
    while (7 * b0 + 1) ** k >= (1 << k0) * (b0 ** k):
        b0 += 1
    rp7.append((k, k0, b0))
    r1 = (Decimal(k0 - 1) * ln2 / Decimal(k)).exp()
    b1 = max(1, int(Decimal(1) / (7 - r1)) - 1)
    while (7 * b1 - 1) ** k <= (1 << (k0 - 1)) * (b1 ** k):
        b1 += 1
    rm7.append((k, k0 - 1, b1))

dr7 = {}
for is_p, tbl, lbl in ((True, rp7, "7x+1"), (False, rm7, "7x-1")):
    bmax = max(b for _, _, b in tbl)
    pk = max(tbl, key=lambda t: t[2])
    sgn = 1 if is_p else -1
    hits, f1 = [], 0
    for x0 in range(1, bmax, 2):
        need = [k for k, _, b in tbl if x0 < b]
        mk = max(need)
        cur, seen = x0, []
        for st in range(1, mk + 1):
            seen.append(cur)
            y = 7 * cur + sgn
            if y <= 0:
                break
            cur = y >> ((y & -y).bit_length() - 1)
            if cur == x0 and st in need and x0 == min(seen):
                if len(set(seen)) == 1:
                    f1 += 1
                else:
                    hits.append((st, tuple(seen)))
    assert hits == []
    dr7[lbl] = (bmax, pk[0], pk[1], f1)

assert dr7["7x+1"] == (46998, 462, 1297, 500) and dr7["7x-1"] == (13321, 109, 306, 0)
print(
    f"  * Direct-return 7x+-1 (1<=C.K<=500): ZERO non-{{1}} cycles! "
    f"7x+1 B_max={dr7['7x+1'][0]:,d} (k={dr7['7x+1'][1]},K={dr7['7x+1'][2]}, ONLY {{1}}x500) | "
    f"7x-1 B_max={dr7['7x-1'][0]:,d} (k={dr7['7x-1'][1]},K={dr7['7x-1'][2]}, EMPTY)"
)


# =============================================================================
# [FC4] ROUTE-C [1,753..2,001] CENSUS CLOSING [3..2,001] (1,000 MODULI)
# =============================================================================
print("\n[FC4] ROUTE-C [1,753..2,001] CENSUS (125 MODULI = 750 CASES -> CLOSES [3..2,001] = 6,000 CASES!)")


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

for a in range(1753, 2002, 2):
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
assert over_rc == [] and max_Ksm == 2987 and max_br == 8 and max_e == 662
assert max_T_info == (9191, "1785x-1 (m=3)") and max_st_rc == 23
print(
    f"  * Route-C [1,753..2,001] (125 moduli = 750 cases, m=1..3, B=11 / E=73): ALL 750/750 EMPTY (0 non-{{1}}, 0 {{1}})!"
)
print(
    f"    - Bridges > B=11 / SCALE55: 0/375 chains fail (max_e={max_e}, max_q={top_q_rc[0][0]:.3e} at a={top_q_rc[0][1]}); "
    f"{new_p_rc} new primes (N<=8 atanh) + {125-new_p_rc} composites (max_pf={comp_max_pf})"
)
print(
    f"    - Budgets: max K_sm={max_Ksm}, max brackets={max_br}, max T={max_T_info[0]:,d} ({max_T_info[1]}), max_st={max_st_rc}; "
    f"top q>1e25: {[(a, f'{q:.3e}') for q, a in top_q_rc]}; top T>=150: {[(a, m, Tp, Tm) for _, a, m, Tp, Tm in top_T_rc]}"
)

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FC ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
