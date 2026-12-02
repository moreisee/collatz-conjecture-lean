#!/usr/bin/env python3
"""
Report GA (§11.187):
  [GA1] Exact Affine / Sign-Asymmetry Mechanism Behind S_K Joint-Sieve Saturation (K = 16, 18, 20, 22;
        D in {1, 2, 4, 8, 16, 31, 63, 127, 255}): 0% +d hits, 100% dropped partners, 100% o(r)=o(r'),
        >99.49% at d=-1, max_first_d <= 6, c_r/3^o bounds explaining D >= 8 saturation.
  [GA2] Crossing 2^14 = 16,384 (B = 15 / E = 85): Route-C [16,385..18,001] (809 moduli = 4,854 cases ->
        [3..18,001] = 54,000 total!): 0 nontrivial cycles ({1} ONLY at 16385x-1), 40 > SCALE55 closed 0/809 > SCALE60.
  [GA3] Unbounded m = 48 [21..31] ([5..31] closure), m = 49 [5..21], and exact finite-orbit DR
        [161..169] (<= 250), [131..139] (<= 500), [41..49] (<= 800) (30/30 EMPTY).
  [GA4] Complete m = 29 [3..1,501] (1,500 signs) + m = 30, 31, 32 [3..1,001] (closing m <= 32 on [3..1,001]).
"""

import math
import time
from decimal import Decimal, getcontext
import numpy as np

t0 = time.perf_counter()
getcontext().prec = 100
ln2_100 = Decimal(2).ln()
SCALE55 = 10 ** 55
L2_55 = 6931471805599453094172321214581765680755001343602552536
U2_55 = 6931471805599453094172321214581765680755001343602552551
SCALE60 = 10 ** 60
L2_60 = int(ln2_100 * SCALE60) - 5
U2_60 = int(ln2_100 * SCALE60) + 5

getcontext().prec = 75
ln2 = Decimal(2).ln()
log2_f = float(ln2)
assert L2_60 < int(ln2 * SCALE60) < U2_60

print("=" * 106)
print("REPORT GA: S_K SATURATION LAW, ROUTE-C 54K (B=15/E=85), DR 161/131/41..49, & m=29..32 CLOSURE")
print("=" * 106)


# =============================================================================
# [GA1] WHY DOES |S_K & Coal| / |S_K| ~ 18.5% SATURATE FOR D = 63 -> 127 -> 255?
# =============================================================================
print("\n[GA1] EXACT S_K COALESCENCE SPECTRUM (D=1..255, K=16..22) & AFFINE c_r/3^o ASYMMETRY")

Dmax = 255
Ds = (1, 2, 4, 8, 16, 31, 63, 127, 255)
ga1_stats = {}
for K in (16, 18, 20, 22):
    M = 1 << K
    off = 1 << 29
    cur = np.arange(off - Dmax, off + M + Dmax, dtype=np.int64)
    n0 = cur.copy()
    terras_full = np.zeros(len(cur), dtype=bool)
    o_cnt = np.zeros(M, dtype=np.int64)
    c_over_p3 = np.zeros(M, dtype=np.float64)
    p3_f = np.ones(M, dtype=np.float64)
    pow3 = [3 ** i for i in range(K + 2)]
    terras_p = np.zeros(M, dtype=bool)
    for s in range(K):
        odd_mid = (cur[Dmax : Dmax + M] & 1) == 1
        o_cnt += odd_mid
        p3_f[odd_mid] *= 3.0
        c_over_p3[odd_mid] += (1 << s) / p3_f[odd_mid]
        cur = np.where(cur & 1, (3 * cur + 1) >> 1, cur >> 1)
        terras_full |= cur < n0
        p2 = 1 << (s + 1)
        terras_p |= np.array([pow3[o] < p2 for o in range(s + 2)], dtype=bool)[o_cnt]

    ec = cur[Dmax : Dmax + M]
    sk = ~terras_full[Dmax : Dmax + M]
    assert np.array_equal(terras_full[Dmax : Dmax + M], terras_p)
    n_sk = int(np.sum(sk))

    cov_pos = np.zeros(M, dtype=bool)
    cov_neg = np.zeros(M, dtype=bool)
    cov_any = np.zeros(M, dtype=bool)
    first_d = np.zeros(M, dtype=np.int32)
    p_sk_pos = np.zeros(M, dtype=bool)
    p_sk_neg = np.zeros(M, dtype=bool)
    d_pts = []
    for d in range(1, Dmax + 1):
        hp = ec == cur[Dmax + d : Dmax + d + M]
        hn = ec == cur[Dmax - d : Dmax - d + M]
        h_both = hp | hn
        newly = h_both & (first_d == 0)
        first_d[newly] = d
        cov_pos |= hp
        cov_neg |= hn
        cov_any |= h_both
        p_sk_pos |= hp & (~terras_full[Dmax + d : Dmax + d + M])
        p_sk_neg |= hn & (~terras_full[Dmax - d : Dmax - d + M])
        if d in Ds:
            d_pts.append((d, int(np.sum(sk & cov_any)), int(np.sum(sk & cov_pos))))

    assert all(p == 0 for _, _, p in d_pts)
    assert int(np.sum(sk & p_sk_pos)) == 0 and int(np.sum(sk & p_sk_neg)) == 0
    nz = first_d[sk]
    nz = nz[nz > 0]
    vals, cnts = np.unique(nz, return_counts=True)
    spec = list(zip(vals.tolist(), cnts.tolist()))
    max_fd = int(np.max(nz))

    sk_idx = np.nonzero(sk)[0]
    all_neg_hits = 0
    max_d_all = 0
    max_gap = 0.0
    for d in range(1, Dmax + 1):
        mh = (sk_idx >= d) & (ec[sk_idx] == ec[sk_idx - d])
        if np.any(mh):
            ih = sk_idx[mh]
            assert np.all(o_cnt[ih] == o_cnt[ih - d])
            assert np.all(terras_full[Dmax + ih - d])
            all_neg_hits += int(np.sum(mh))
            max_d_all = max(max_d_all, d)
            max_gap = max(max_gap, float(np.max(c_over_p3[ih - d] - c_over_p3[ih])))

    # Check exact c_r/3^o on S_K for K <= 20 (exact in float64 to 1e-3, since 2^20*2^30 = 2^50)
    if K <= 20:
        exact_cop = (float(1 << K) * ec - n0[Dmax : Dmax + M] * p3_f) / p3_f
        assert np.allclose(c_over_p3, exact_cop, rtol=1e-4, atol=1e-4)

    min_o = int(np.min(o_cnt[sk]))
    min_cop = float(np.min(c_over_p3[sk]))
    max_cop = float(np.max(c_over_p3[sk]))
    ga1_stats[K] = (n_sk, d_pts, spec, max_fd, max_d_all, all_neg_hits, min_o, min_cop, max_cop)
    curve = ", ".join(f"D={d}:{cnt}" for d, cnt, _ in d_pts)
    print(f"  * K={K:2d} (|S_K|={n_sk:5,d}): {curve} | +d=0, in_S_K=0")
    print(
        f"    - first_d spectrum: {spec} (max_first_d={max_fd}, max_d_all={max_d_all}, total_pairs={all_neg_hits}); "
        f"min_o(S_K)={min_o}, c_r/3^o in [{min_cop:.4f}..{max_cop:.4f}], max_gap={max_gap:.4f}"
    )

assert ga1_stats[16][2] == [(1, 394)] and ga1_stats[18][2] == [(1, 1391)]
assert ga1_stats[20][2] == [(1, 5070), (2, 4), (4, 8), (6, 2)] and ga1_stats[20][4] == 7
assert ga1_stats[22][2] == [(1, 17165), (2, 28), (4, 46), (6, 14)] and ga1_stats[22][3] == 6


# =============================================================================
# [GA2] CROSSING 2^14 = 16,384 (B=15/E=85): ROUTE-C [16,385..18,001] -> 54,000 CASES!
# =============================================================================
print("\n[GA2] ROUTE-C [16,385..18,001] (B=15/E=85, 809 MODULI = 4,854 CASES -> [3..18,001] = 54,000 CASES!)")


def cf_conv_fast(alpha, q_stop, lim=90):
    a_cf, x = [], alpha
    ai = int(x)
    a_cf.append(ai)
    frac = x - ai
    x = Decimal(1) / frac
    ai = int(x)
    a_cf.append(ai)
    frac = x - ai
    p_cf = [a_cf[0], a_cf[0] * a_cf[1] + 1]
    q_cf = [1, a_cf[1]]
    while len(a_cf) < lim and frac != 0:
        x = Decimal(1) / frac
        ai = int(x)
        a_cf.append(ai)
        frac = x - ai
        p_cf.append(ai * p_cf[-1] + p_cf[-2])
        q_cf.append(ai * q_cf[-1] + q_cf[-2])
        if q_cf[-1] > q_stop:
            break
    return a_cf, p_cf, q_cf


def best_semiconv_approx(a_cf, p_cf, q_cf, Kmax):
    best_m = 1
    best_p = 1
    for n in range(len(q_cf)):
        if q_cf[n] <= Kmax:
            if n % 2 == 0:
                best_m = q_cf[n]
            else:
                best_p = q_cf[n]
        if 1 <= n < len(a_cf) - 1 and q_cf[n] <= Kmax:
            c_max = min(a_cf[n + 1], (Kmax - q_cf[n - 1]) // q_cf[n])
            if c_max >= 1:
                qs = q_cf[n - 1] + c_max * q_cf[n]
                if (n - 1) % 2 == 0:
                    best_m = qs
                else:
                    best_p = qs
    return best_m, best_p


def run_route_c_scale(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE, L2_S, U2_S, pad_a):
    La = int(loga_d * SCALE) - pad_a
    Ua = int(loga_d * SCALE) + pad_a
    cands_gap = []
    for n in range(1, len(p_cf) - 1):
        pL, qL, pR, qR = (p_cf[n - 1], q_cf[n - 1], p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], p_cf[n - 1], q_cf[n - 1])
        gL = qL * La - pL * U2_S
        gR = pR * L2_S - qR * Ua
        if gL > 0 and gR > 0:
            cands_gap.append((qL + qR - 1, pL, qL, pR, qR, gL, gR, (qL * SCALE) / gL, (qR * SCALE) / gR))
        a_n1 = a_cf[n + 1]
        if a_n1 > 1:
            cs = set(range(1, min(a_n1, 16)))
            pw = 16
            while pw < a_n1:
                cs.add(pw)
                pw *= 2
            cs.add(a_n1 - 1)
            for c in cs:
                ps = p_cf[n - 1] + c * p_cf[n]
                qs = q_cf[n - 1] + c * q_cf[n]
                pL, qL, pR, qR = (ps, qs, p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], ps, qs)
                gL = qL * La - pL * U2_S
                gR = pR * L2_S - qR * Ua
                if gL > 0 and gR > 0:
                    cands_gap.append((qL + qR - 1, pL, qL, pR, qR, gL, gR, (qL * SCALE) / gL, (qR * SCALE) / gR))
        if q_cf[n] > 10 * k0:
            break
    ks_by_m = {}
    loc_e = loc_br = loc_qm = 0
    c4 = 4.0 / log2_f
    for m in (1, 2, 3):
        Dnum = math.ceil(sum(alp_f ** j for j in range(m)) * 100.0)
        assert Dnum * (15000 * (Ba ** 2) * ((Ea + 1) ** 4) + 4) * 1000 < (1 << Ea) * 69314
        brs = []
        for en, pL, qL, pR, qR, gL, gR, rL, rR in cands_gap:
            if en * 400 < Dnum:
                continue
            mrL = m * rL
            mrR = m * rR
            e1 = 4 * max(0 if mrL <= 1.0 else (int(mrL).bit_length() + 1), int(mrR + 1.0).bit_length() + 1)
            hi = min(en, (e1 * Dnum) // 400 + 4)
            eL_hi = math.ceil(c4 * math.log(mrL / hi) + 1e-12) if mrL > hi else 0
            eR_hi = math.ceil(c4 * math.log(1.0 + mrR / hi) + 1e-12)
            if max(eL_hi, eR_hi) * Dnum > 400 * hi:
                continue
            lo = max(1, (max(eL_hi, eR_hi) * Dnum + 399) // 400)
            hi_b = hi
            while lo < hi_b:
                mid = (lo + hi_b) >> 1
                eL = math.ceil(c4 * math.log(mrL / mid) + 1e-12) if mrL > mid else 0
                eR = math.ceil(c4 * math.log(1.0 + mrR / mid) + 1e-12)
                if max(eL, eR) * Dnum <= 400 * mid:
                    hi_b = mid
                else:
                    lo = mid + 1
            brs.append((lo, en, pL, qL, pR, qR, gL, gR))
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
            return False, ks_by_m, loc_e, loc_br, loc_qm
        ks = best_st - 1
        ks_by_m[m] = ks
        cur = ks + 1
        nch = qm = 0
        while cur <= k0:
            bb = max((b for b in brs if b[0] <= cur <= b[1]), key=lambda b: b[1])
            lo_b, en_b, pL, qL, pR, qR, gL_S, gR_S = bb
            nL = m * qL * SCALE
            dL = lo_b * gL_S
            eL = max(0, 4 * (nL.bit_length() - dL.bit_length()) - 4)
            nL4, dL4 = nL ** 4, dL ** 4
            while nL4 > (dL4 << eL):
                eL += 1
            dR = lo_b * gR_S
            nR = dR + m * qR * SCALE
            eR = max(0, 4 * (nR.bit_length() - dR.bit_length()) - 4)
            nR4, dR4 = nR ** 4, dR ** 4
            while nR4 > (dR4 << eR):
                eR += 1
            assert max(eL, eR) * Dnum <= 400 * lo_b and pR * qL == pL * qR + 1
            loc_e = max(loc_e, eL, eR)
            qm = max(qm, qL, qR)
            nch += 1
            cur = en_b + 1
        loc_br = max(loc_br, nch)
        if m == 1:
            loc_qm = max(loc_qm, qm)
    return True, ks_by_m, loc_e, loc_br, loc_qm


MAX_A = 18002
spf = list(range(MAX_A))
for i in range(2, int(MAX_A ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, MAX_A, i):
            if spf[j] == j:
                spf[j] = i

over_s55, over_s60, ones, non1, top_q = [], [], [], [], []
new_p = comp_max_pf = max_Ksm = max_br = max_e = max_st = 0
max_T = (0, "")
max_ai = (0, 0)

for a in range(16385, 18002, 2):
    Ba = a.bit_length()
    Ea = 40 + 3 * Ba
    k0 = (1 << Ea) - 1
    assert Ba == 15 and Ea == 85
    if spf[a] == a:
        new_p += 1
    else:
        rem = a
        mp = 0
        while rem > 1:
            p = spf[rem]
            mp = max(mp, p)
            while rem % p == 0:
                rem //= p
        comp_max_pf = max(comp_max_pf, mp)
    loga_d = Decimal(a).ln()
    alpha = loga_d / ln2
    alp_f = float(alpha)
    a_cf, p_cf, q_cf = cf_conv_fast(alpha, 10 * k0)
    for idx_q in range(1, len(q_cf)):
        if q_cf[idx_q] <= 10 * k0 and a_cf[idx_q] > max_ai[0]:
            max_ai = (a_cf[idx_q], a)
    ok55, ks_by_m, le, lbr, lqm = run_route_c_scale(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE55, L2_55, U2_55, 200)
    if not ok55:
        over_s55.append(a)
        ok60, ks_by_m, le, lbr, lqm = run_route_c_scale(a, Ba, Ea, k0, loga_d, alp_f, a_cf, p_cf, q_cf, SCALE60, L2_60, U2_60, 200)
        if not ok60:
            over_s60.append(a)
    max_e = max(max_e, le)
    max_br = max(max_br, lbr)
    max_Ksm = max(max_Ksm, max(ks_by_m.values()))
    if lqm > 10 ** 27:
        top_q.append((lqm, a))
    for m in (1, 2, 3):
        ks = ks_by_m[m]
        Km, Kp = best_semiconv_approx(a_cf, p_cf, q_cf, ks)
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
assert len(over_s55) == 40 and over_s60 == [] and ones == [(16385, -1, 1), (16385, -1, 2), (16385, -1, 3)] and non1 == []
print("  * Route-C [16,385..18,001] (B=15/E=85, 809 mod = 4,854 cases -> [3..18,001] = 54,000 CASES!): 0/4,854 nontrivial cycles ({1} ONLY at 16385x-1)")
print(f"    - E=85 SCALE55->SCALE60 regime: 769/809 <= SCALE55; 40/809 > SCALE55 closed 0/809 > SCALE60; over_s55={over_s55}")
print(
    f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p} new primes + {809-new_p} comp (max_pf={comp_max_pf}); "
    f"max K_sm={max_Ksm}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}"
)
print(f"    - top_q={[(a, f'{q:.3e}') for q, a in top_q[:6]]}")


# =============================================================================
# [GA3] UNBOUNDED m = 48 [21..31], m = 49 [5..21], & EXACT DR 161..169, 131..139, 41..49
# =============================================================================
print("\n[GA3] UNBOUNDED m = 48 [21..31], m = 49 [5..21], & EXACT DR [161..169](<=250), [131..139](<=500), [41..49](<=800)")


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


mb48, bg48, p48, s48, f48 = unbounded_m_sweep(range(21, 32, 2), 48)
mb49, bg49, p49, s49, f49 = unbounded_m_sweep(range(5, 22, 2), 49)
assert p48 == [] and s48 == [] and f48 == [] and p49 == [] and s49 == [] and f49 == []
print(f"  * m=48 [21..31] (6 moduli -> [5..31] closure!): max_B_min={mb48}, B>1={bg48}, 0 primitive 48-cycles (sub=[], 0 {{1}})")
print(f"  * m=49 [5..21]  (9 moduli = 18 signs):       max_B_min={mb49}, B>1={bg49}, 0 primitive 49-cycles (sub=[], 0 {{1}})")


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
            if np.all(rem >= max_stp):
                s = tab_s[r]
                dt = tab_tv[r]
                coef = tab_coef[r]
                add = tab_add[r]
                copied = False
            else:
                use_m = rem >= max_stp
                s = np.where(use_m, tab_s[r], t1_s[r])
                dt = np.where(use_m, tab_tv[r], t1_tv[r])
                coef = np.where(use_m, tab_coef[r], t1_coef[r])
                add = np.where(use_m, tab_add[r], t1_add[r])
                copied = True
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
                if not copied:
                    s = s.copy()
                    dt = dt.copy()
                    coef = coef.copy()
                    add = add.copy()
                s[bad] = 0
                dt[bad] = 0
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


def check_dr_fast(a_val, k_lim, B_MAC, max_stp, BASE, K_SIEVE=15, CH=16384):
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
    M10, M14 = 1 << 10, 1 << 14
    M_SIEVE = 1 << K_SIEVE
    for sgn, tbl, lbl in ((+1, rp, f"{a_val}x+1"), (-1, rm, f"{a_val}x-1")):
        pk = max(tbl, key=lambda t: t[2])
        bmax = pk[2]
        cycs = []
        if bmax > M10:
            sdict_a = build_ax_sieve(a_val, sgn, K_SIEVE)
            tab_a = build_ax_tables(a_val, sgn, B_MAC, max_stp)
            mod_ok = np.zeros(a_val, dtype=bool)
            for e in range(a_val):
                mod_ok[(sgn * pow(2, e, a_val)) % a_val] = True
            for lo_b, hi_b in ((M14, bmax), (M10, min(bmax, M14))):
                if lo_b >= hi_b:
                    continue
                tgts = sorted([(k, K, b) for k, K, b in tbl if b > lo_b])
                if not tgts:
                    continue
                qs = np.arange(lo_b // M_SIEVE, (hi_b - 1) // M_SIEVE + 1, dtype=np.uint64) * np.uint64(M_SIEVE)
                xs = (qs[:, None] + sdict_a[K_SIEVE][None, :]).ravel()
                mask = (xs >= lo_b) & (xs < hi_b) & mod_ok[xs % np.uint64(a_val)]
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


for grp, klim, bm, ms, bs, ks in (
    ((161, 163, 165, 167, 169), 250, 12, 3, 28, 12),
    ((131, 133, 135, 137, 139), 500, 12, 3, 29, 12),
    ((41, 43, 45, 47, 49), 800, 14, 3, 35, 15),
):
    for a_val in grp:
        dr = check_dr_fast(a_val, klim, bm, ms, bs, K_SIEVE=ks)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        print(
            f"  * DR ({a_val}x+-1 <={klim}): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; "
            f"{lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY"
        )


# =============================================================================
# [GA4] COMPLETE m = 29 [3..1,501] & m = 30, 31, 32 [3..1,001] (CLOSING m<=32!)
# =============================================================================
print("\n[GA4] COMPLETE m = 29 [3..1,501] (1,500 SIGNS) & m = 30, 31, 32 [3..1,001] (CLOSING m<=32 ON [3..1,001]!)")


def census_m(m_val, max_a):
    prim, sub, fixed1 = [], [], []
    bgt1 = 0
    max_b = (0, "")
    for a in range(3, max_a + 1, 2):
        pa = a ** m_val
        k0 = pa.bit_length()
        for is_p, k in ((True, k0), (False, k0 - 1)):
            sgn = 1 if is_p else -1
            p2 = 1 << k
            rf = math.exp(k * log2_f / m_val)
            if is_p:
                if rf - a > 1.01:
                    b = 1
                else:
                    b = max(1, int(1.0 / (rf - a)) - 1) if rf > a else 1
                    while (a * b + 1) ** m_val >= p2 * (b ** m_val):
                        b += 1
                    assert b == 1 or (a * (b - 1) + 1) ** m_val >= p2 * ((b - 1) ** m_val)
            else:
                if a - rf > 1.01:
                    b = 1
                else:
                    b = max(1, int(1.0 / (a - rf)) - 1) if a > rf else 1
                    while (a * b - 1) ** m_val <= p2 * (b ** m_val):
                        b += 1
                    assert b == 1 or (a * (b - 1) - 1) ** m_val <= p2 * ((b - 1) ** m_val)
            lbl = f"{a}x+1" if is_p else f"{a}x-1"
            if b > max_b[0]:
                max_b = (b, f"{lbl} (K={k})")
            if b > 1:
                bgt1 += 1
            for x0 in range(1, b, 2):
                cur, seen, tv, ok = x0, [], 0, True
                for _ in range(m_val):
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
                    elif us == m_val:
                        prim.append((lbl, k, tuple(seen)))
                    else:
                        sub.append((lbl, k, us, tuple(seen[:us])))
    x1 = []
    for a in range(3, max_a + 1, 2):
        for sgn, lbl in ((1, f"{a}x+1"), (-1, f"{a}x-1")):
            cur, seen, tv = 1, [], 0
            for _ in range(m_val):
                seen.append(cur)
                y = a * cur + sgn
                v = (y & -y).bit_length() - 1
                tv += v
                cur = y >> v
            if cur == 1 and len(set(seen)) > 1:
                x1.append((lbl, tv, len(set(seen))))
    return max_b, bgt1, prim, sub, len(fixed1), x1


mb29, bg29, p29, s29, f29, x29 = census_m(29, 1501)
mb30, bg30, p30, s30, f30, x30 = census_m(30, 1001)
mb31, bg31, p31, s31, f31, x31 = census_m(31, 1001)
mb32, bg32, p32, s32, f32, x32 = census_m(32, 1001)

assert p29 == [] and s29 == [] and f29 == 10 and x29 == []
assert p30 == [] and s30 == [("5x+1", 70, 3, (13, 33, 83)), ("5x+1", 70, 3, (17, 43, 27)), ("181x+1", 225, 2, (27, 611)), ("181x+1", 225, 2, (35, 99))] and f30 == 8 and x30 == [("5x+1", 75, 2)]
assert p31 == [] and s31 == [] and f31 == 8 and x31 == []
assert p32 == [] and s32 == [("181x+1", 240, 2, (27, 611)), ("181x+1", 240, 2, (35, 99))] and f32 == 8 and x32 == [("5x+1", 80, 2)]

print(f"  * m=29 [3..1,501] (750 mod = 1,500 signs): max_B_min={mb29}, B>1={bg29}/1,500, 0 prim 29-cycles (sub=[], fixed1_k0={f29}, x0=1=[])")
print(f"  * m=30 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb30}, B>1={bg30}/1,000, 0 prim 30-cycles (sub=4: 2x 5x+1 3-cyc + 2x 181x+1 2-cyc, fixed1_k0={f30}, x0=1=('5x+1',75,2))")
print(f"  * m=31 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb31}, B>1={bg31}/1,000, 0 prim 31-cycles (sub=[], fixed1_k0={f31}, x0=1=[])")
print(f"  * m=32 [3..1,001] (500 mod = 1,000 signs): max_B_min={mb32}, B>1={bg32}/1,000, 0 prim 32-cycles (sub=2: 2x 181x+1 2-cyc, fixed1_k0={f32}, x0=1=('5x+1',80,2))")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT GA ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
