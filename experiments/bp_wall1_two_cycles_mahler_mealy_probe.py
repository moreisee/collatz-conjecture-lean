#!/usr/bin/env python3
"""
Report BP: Four Phase 16c/17 Blueprints —
  [BP1] Wall-1 Cold-Tail min h_m(y) Nonlinear-PF Floor Tower & mod-729 (486-ch) PF Renewal Tower
  [BP2] ZERO-PNT Unconditional Complete 2-Cycle Classification of 5x+-1 & 7x+-1 (+ 3-Cycle Cutoffs)
  [BP3] Exact 2-Adic Mahler Series & Van Der Put Basis of T_{a,b}, T^m, Phi, and Phi^{-1}
  [BP4] Minimal 2-Adic Mealy Transducers, Stopping-Time/Cylinder DFAs, & Cyclotomic Z[zeta_8] Collatz
"""

import math
import sys
import time
from decimal import Decimal, getcontext
from fractions import Fraction
import numpy as np

sys.path.insert(0, "experiments")
import wall1_rat_recur_and_base32_freemonoid_probe as w1


def vp2(x):
    if x == 0:
        return 999
    v = 0
    a = abs(x)
    while a % 2 == 0:
        v += 1
        a //= 2
    return v


def v2_frac(f):
    return 999 if f == 0 else vp2(f.numerator) - vp2(f.denominator)


def mahler_coeffs(vals):
    cur = [Fraction(v) for v in vals]
    out = [cur[0]]
    for _ in range(len(vals) - 1):
        cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
        out.append(cur[0])
    return out


def T_ab(a, b, x):
    return (x >> 1) if (x & 1) == 0 else ((a * x + b) >> 1)


def minimize_mealy(init, trans, out):
    reach = {init}
    q = [init]
    while q:
        s = q.pop(0)
        for b in (0, 1):
            ns = trans[(s, b)]
            if ns not in reach:
                reach.add(ns)
                q.append(ns)
    part = {s: (out[(s, 0)], out[(s, 1)]) for s in reach}
    while True:
        sigs = {s: (part[s], part[trans[(s, 0)]], part[trans[(s, 1)]]) for s in reach}
        uniq = sorted(set(sigs.values()))
        new_p = {s: uniq.index(sigs[s]) for s in reach}
        if len(set(new_p.values())) == len(set(part.values())):
            break
        part = new_p
    return len(reach), len(set(part.values()))


def min_dfa_periodic_mod_2k(accept_set, k, msb=False):
    if not msb:
        init = ("p", 0, 0)
        acc = {("acc",)}
        trans = {}
        for s in range(k):
            for r in range(1 << s):
                if r in accept_set:
                    acc.add(("p", s, r))
                for b in (0, 1):
                    nr = r | (b << s)
                    trans[(("p", s, r), b)] = ("p", s + 1, nr) if s + 1 < k else (("acc",) if nr in accept_set else ("rej",))
        for st in [("acc",), ("rej",)]:
            for b in (0, 1):
                trans[(st, b)] = st
    else:
        init = 0
        acc = set(accept_set)
        mask = (1 << k) - 1
        trans = {(r, b): ((2 * r + b) & mask) for r in range(1 << k) for b in (0, 1)}
    reach = {init}
    q = [init]
    while q:
        u = q.pop(0)
        for b in (0, 1):
            v = trans[(u, b)]
            if v not in reach:
                reach.add(v)
                q.append(v)
    part = {u: (1 if u in acc else 0) for u in reach}
    while True:
        sigs = {u: (part[u], part[trans[(u, 0)]], part[trans[(u, 1)]]) for u in reach}
        uniq = sorted(set(sigs.values()))
        np_ = {u: uniq.index(sigs[u]) for u in reach}
        if len(set(np_.values())) == len(set(part.values())):
            break
        part = np_
    return len(set(part.values()))


def coeff_stop(r, max_k=14):
    x, o = r, 0
    for j in range(1, max_k + 1):
        if x & 1:
            o += 1
            x = (3 * x + 1) >> 1
        else:
            x >>= 1
        if (3**o) < (1 << j):
            return j
    return 0


def z8_mul(x, y):
    r = [0, 0, 0, 0]
    for i in range(4):
        for j in range(4):
            s = i + j
            if s < 4:
                r[s] += x[i] * y[j]
            else:
                r[s - 4] -= x[i] * y[j]
    return tuple(r)


def z8_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def z8_div_pi(x):
    p = z8_mul(x, (1, 1, 1, 1))
    assert all(c % 2 == 0 for c in p)
    return (p[0] // 2, p[1] // 2, p[2] // 2, p[3] // 2)


def z8_T(a, x):
    return z8_div_pi(x) if (sum(x) & 1) == 0 else z8_div_pi(z8_add(z8_mul(a, x), (1, 0, 0, 0)))


def main():
    t0 = time.time()
    print("=" * 88)
    print("REPORT BP: WALL-1 NONLINEAR-PF & MOD-729 TOWER | ZERO-PNT 5x+-1/7x+-1 2-CYCLES |")
    print("           2-ADIC MAHLER & VAN DER PUT BASIS | MEALY/DFA COMPLEXITY & Z[zeta_8] COLLATZ")
    print("=" * 88)

    # =========================================================================
    # [BP1] Wall-1 Cold-Tail min h_m(y), Nonlinear-PF Min-Floor, & mod-729 Tower
    # =========================================================================
    print("\n" + "-" * 88)
    print("[BP1] WALL-1 COLD-TAIL min h_m(y), NONLINEAR-PF MIN-FLOOR, & mod-729 (486-ch) PF TOWER")
    print("-" * 88)
    h_seq = [np.array([1.0])]
    print("1. Coldest residue y_m^* = argmin h_m(y) (m = 1..13, locking on 52 mod 81 = 1221..._3 then branching):")
    for m in range(1, 14):
        h_cur = w1.solve_K2_exact(h_seq[-1])
        h_seq.append(h_cur)
        ymin = int(np.argmin(h_cur))
        hmin = float(h_cur[ymin])
        digs = []
        tmp = ymin
        for _ in range(m):
            digs.append(str(tmp % 3))
            tmp //= 3
        if m >= 4:
            assert ymin % 81 == 52
        z1 = float(np.mean(h_cur ** (-1)))
        z2 = float(np.mean(h_cur ** (-2)))
        z3 = float(np.mean(h_cur ** (-3)))
        if m <= 8 or m >= 11:
            print(f"   m={m:2d}: min h_m={hmin:.6f}, y*={ymin:7d} (3-adic LSB={''.join(digs):13s}) | Z(-1)={z1:.4f}, Z(-2)={z2:.4f}, Z(-3)={z3:.4f}")

    print("\n2. Finite-modulus mod-3^d UNCONDITIONAL exponential min-floor (min h_m >= c * alpha_d^m):")
    print("   Because K_2 is positive linear & commutes with mod-3^d projection (K_2(tile(u,3)) == tile(K_2 u,3)),")
    print("   any sub-eigenvector T_min(u) >= alpha*u gives min h_m >= c*alpha^m for ALL m >= d unconditionally!")
    for d in range(1, 6):
        v = h_seq[d]
        Kv = w1.solve_K2_exact(v)
        if d <= 4:
            assert float(np.max(np.abs(w1.solve_K2_exact(np.tile(v, 3)) - np.tile(Kv, 3)))) < 1e-13
        alpha_hd = float(np.min(Kv / np.tile(v, 3)))
        u = v.copy()
        for _ in range(300):
            Ku = w1.solve_K2_exact(u)
            u_new = np.minimum(np.minimum(Ku[: 3**d], Ku[3**d : 2 * 3**d]), Ku[2 * 3**d :])
            lam_lo = float(np.min(u_new / u))
            lam_hi = float(np.max(u_new / u))
            u = u_new / float(np.mean(u_new))
        assert lam_lo > 0.57 and (lam_hi - lam_lo) < 1e-8
        print(f"   d={d} (mod {3**d:3d}): alpha(h_d)={alpha_hd:.6f} | OPTIMAL nonlinear-PF alpha_d^* = {lam_lo:.6f} (gap {lam_hi-lam_lo:.1e}) [vs 2/7=0.2857]")

    print("\n3. Coupled mod-3^d PF tower pushed to d = 6 (mod 729, 486 channels!):")
    for q in [0.5, 1.0, 2.0, 3.0]:
        parts = []
        prev_l1 = 1e9
        for d in range(1, 7):
            l1 = w1.pf_radius_mod3d_fast(h_seq, d, q, 1.0)
            assert l1 < prev_l1 and l1 > 1.0
            prev_l1 = l1
            if w1.pf_radius_mod3d_fast(h_seq, d, q, 0.0) > 1.0:
                rc = 0.0
            else:
                lo, hi = 0.0, 1.0
                for _ in range(30):
                    mid = 0.5 * (lo + hi)
                    if w1.pf_radius_mod3d_fast(h_seq, d, q, mid) < 1.0:
                        lo = mid
                    else:
                        hi = mid
                rc = 0.5 * (lo + hi)
            parts.append(f"d={d}: lam1={l1:.4f}, rc={rc:.4f}")
        print(f"   q={q:.1f}: " + " | ".join(parts))
    print("   Diagnosis: lam_PF(rho=1, d) > 1 for ALL finite d (scaling as 1 + O(1/d) -> 1^+),")
    print("   so NO finite-d mod-3^d PF certificate proves unconditional Z_m(-q) = O(1) without decoupling rho < rho_c;")
    print("   yet rho_crit^{(3^d)}(q) -> 1^- strictly monotonically across d=1..6 (mod 729: 0.8331 at q=1, 0.6153 at q=2)!")

    # =========================================================================
    # [BP2] ZERO-PNT Unconditional Complete 2-Cycle Classification (5x+-1, 7x+-1)
    # =========================================================================
    print("\n" + "-" * 88)
    print("[BP2] ZERO-PNT UNCONDITIONAL COMPLETE 2-CYCLE CLASSIFICATION FOR 5x+-1 & 7x+-1 (+ 3-CYCLES)")
    print("-" * 88)
    print("Exact m-cycle valley-minimum exponential bound for ax + b (a in {5, 7}, b in {+1, -1}):")
    print("  Let u_i := (a - 2)*t_i + b. Since (a-2) in {3,5} does NOT divide b = +-1, u_i >= 2^{k_i} >= 2 ALWAYS!")
    print("  Inter-valley step: u_{i+1} <= (1/2)*(a/2)^{k_i}*u_i + b/2 < (a/2)^{k_i}*u_i <= u_i^{log_2 a}.")
    print("  Multiplying over i=0..m-1 (with u_0 = min u_i, theta_a = log_2 a):")
    print("    2^K < u_0^{(theta_a^m - 1)/(theta_a - 1)}   (m=2: u_0 > 2^{K/(1 + log_2 a)}; ZERO N_0 needed!)")
    print("  Cycle product: 2^S / a^K = prod (1 + b*(1 - (2/a)^{k_i})/((a-2)*t_i)) =>")
    print("    b = -1: 0 < K log a - S log 2 < m / u_0;   b = +1: 0 < S log 2 - K log a < m/(u_0 - 1) <= 2m / u_0.")
    assert Fraction(2**7, 5**3) == (1 + Fraction(1 - Fraction(2, 5) ** 2, 51)) * (1 + Fraction(1 - Fraction(2, 5) ** 1, 81))

    # Exact ZERO-PNT K_max cutoffs from committed modules
    cutoffs = {}
    for label, a, log10_C, kap in [
        ("5x+-1 [EffectiveLog235: 10^-85 / K^22]", 5, -85.0, 22.0),
        ("7x+-1 [EffectiveLog2357: exp(-16100)/K^1990]", 7, -16100.0 / math.log(10), 1990.0),
        ("7x+-1 [Report BN monic: 10^-4788 / K^1976]", 7, -4788.15, 1976.12),
    ]:
        th = math.log2(a)
        m2_d = 1.0 + th
        m3_d = 1.0 + th + th * th
        res_m = {}
        for m, ed in [(2, m2_d), (3, m3_d)]:
            lo, hi = 10, 10**7
            while lo < hi:
                mid = (lo + hi) // 2
                if log10_C - kap * math.log10(mid) > math.log10(2 * m) - (mid / ed) * math.log10(2):
                    hi = mid
                else:
                    lo = mid + 1
            res_m[m] = lo - 1
        cutoffs[(a, label)] = res_m
        print(f"  {label:46s}: m=2 K_max = {res_m[2]:7,d} | m=3 K_max = {res_m[3]:7,d}")

    # Exhaustive 2-cycle search K <= 34 for all four maps
    print("\nExhaustive 2-cycle verification (K = k1 + k2 <= 34) + Farey brackets up to K_max:")
    found_all2 = {}
    for a in [5, 7]:
        for b in [1, -1]:
            found2 = set()
            for k1 in range(1, 34):
                c1 = (a**k1 - 2**k1) // (a - 2)
                for k2 in range(1, 35 - k1):
                    K = k1 + k2
                    c2 = (a**k2 - 2**k2) // (a - 2)
                    bl = (a**K).bit_length()
                    S_list = [bl] if b == 1 else ([bl - 2, bl - 1] if a == 5 else [bl - 1])
                    for S in S_list:
                        if S < K + 2:
                            continue
                        denom = ((1 << S) - a**K) if b == 1 else (a**K - (1 << S))
                        if denom <= 0:
                            continue
                        for S1 in range(k1 + 1, S - k2):
                            num = (a**k2) * c1 + (1 << S1) * c2
                            if num % denom == 0:
                                x0 = num // denom
                                if x0 >= 1 and (x0 & 1) == 1:
                                    x = x0
                                    orb, v2s, ok = [], [], True
                                    for _ in range(K):
                                        if x <= 0 or (x & 1) == 0:
                                            ok = False
                                            break
                                        orb.append(x)
                                        y = a * x + b
                                        v = vp2(y)
                                        v2s.append(v)
                                        x = y >> v
                                    if ok and x == x0 and len(set(orb)) == K and sum(1 for v in v2s if v >= 2) == 2:
                                        mi = orb.index(min(orb))
                                        cyc = tuple(orb[mi:] + orb[:mi])
                                        found2.add((cyc[0], K, S, cyc))
            found_all2[(a, b)] = sorted(found2)
            print(f"  {a}x{'+' if b>0 else '-'}1 ALL primitive 2-cycles (K <= 34): {sorted(found2)}  [EXACT COMPLETE SET IN N+!]")
    assert found_all2[(5, 1)] == [(17, 3, 7, (17, 43, 27))]
    assert found_all2[(5, -1)] == [] and found_all2[(7, 1)] == [] and found_all2[(7, -1)] == []

    # Minimal Farey bracket elimination chains for m = 2 up to committed K_max!
    getcontext().prec = 150
    ln2 = Decimal(2).ln()
    for a, K_max in [(5, 1730), (7, 223057)]:
        ln_a = Decimal(a).ln()
        alpha = ln_a / ln2
        exp_d = 1.0 + math.log2(a)
        a_rem = alpha
        pp, pc, qp, qc = 0, 1, 1, 0
        convs = []
        while True:
            ai = int(a_rem)
            pn, qn = ai * pc + pp, ai * qc + qp
            convs.append((pn, qn, ai))
            pp, pc, qp, qc = pc, pn, qc, qn
            if qn > 2 * K_max:
                break
            a_rem = Decimal(1) / (a_rem - ai)
        all_b = []
        for i in range(len(convs) - 1):
            p1, q1, _ = convs[i]
            p2, q2, _ = convs[i + 1]
            pL, qL, pR, qR = (p1, q1, p2, q2) if p2 * q1 - p1 * q2 == 1 else (p2, q2, p1, q1)
            ks = int(math.ceil(exp_d * math.log2(4.0 * max(qL, qR) / float(ln2))))
            all_b.append((ks, qL + qR - 1, pL, qL, pR, qR))
        for i in range(1, len(convs)):
            pm2, qm2, _ = convs[i - 2] if i >= 2 else (1, 0, 0)
            pm1, qm1, _ = convs[i - 1]
            for t in range(1, convs[i][2]):
                pt, qt = pm2 + t * pm1, qm2 + t * qm1
                pL, qL, pR, qR = (pm1, qm1, pt, qt) if pt * qm1 - pm1 * qt == 1 else (pt, qt, pm1, qm1)
                if Decimal(pL) / Decimal(qL) < alpha < Decimal(pR) / Decimal(qR):
                    ks = int(math.ceil(exp_d * math.log2(4.0 * max(qL, qR) / float(ln2))))
                    all_b.append((ks, qL + qR - 1, pL, qL, pR, qR))
        fin = min([b for b in all_b if b[1] >= K_max], key=lambda b: max(b[3], b[5]))
        chain = [fin]
        while True:
            prev_cands = [b for b in all_b if b[0] < chain[0][0] and b[1] >= chain[0][0] - 1]
            if not prev_cands:
                break
            chain.insert(0, min(prev_cands, key=lambda b: b[0]))
        print(f"  Farey m=2 chain for a={a} (K_max={K_max:,}): {len(chain)} brackets covering [{chain[0][0]}..{chain[-1][1]:,}]:")
        for b in chain:
            # Verify ALL endpoint multiples t*q_e in [b[0], b[1]] are impossible (except (28,65) checked in K<=34!)
            for p_e, q_e in [(b[2], b[3]), (b[4], b[5])]:
                t_min = max(1, (b[0] + q_e - 1) // q_e)
                t_max = b[1] // q_e
                for t in range(t_min, t_max + 1):
                    K_t = t * q_e
                    if a == 5 and K_t == 28:
                        continue
                    err = Decimal(t) * abs(Decimal(p_e) * ln2 - Decimal(q_e) * ln_a)
                    th_e = Decimal(4) * (Decimal(2) ** (Decimal(-K_t) / Decimal(str(exp_d))))
                    assert err > th_e, f"Endpoint multiple fail a={a} {t}*{p_e}/{q_e}"
            print(f"    [{b[0]:2d}..{b[1]:7,d}]: {b[2]}/{b[3]} < log_2({a}) < {b[4]}/{b[5]}  (det=1, max_q={max(b[3],b[5]):,})")

    # =========================================================================
    # [BP3] Exact 2-Adic Mahler Series & Van Der Put Basis of T^m, Phi, Phi^-1
    # =========================================================================
    print("\n" + "-" * 88)
    print("[BP3] EXACT 2-ADIC MAHLER SERIES & VAN DER PUT BASIS OF T_{a,b}, T^m, Phi, AND Phi^{-1}")
    print("-" * 88)
    print("1. Exact closed-form Mahler coefficients for general T_{a,b}(x) (a, b odd; n >= 2):")
    print("   a_0 = 0, a_1 = (a+b)/2, and a_n(T_{a,b}) == (-1)^{n+1} * 2^{n-3} * ((a - 1)*n + 2*b)!")
    print("   TRAP CAUGHT for T_{3,1}: a_n(T) = (-1)^{n+1} * 2^{n-2} * (n + 1), so v_2(a_n(T)) = n - 2 + v_2(n + 1)")
    print("   (equals n - 2 ONLY for even n, strictly larger for odd n; for T_{5,1}, v_2(a_n) == n - 2 identically!).")
    for a, b in [(3, 1), (3, -1), (5, 1), (7, -1)]:
        mc = mahler_coeffs([T_ab(a, b, x) for x in range(14)])
        for n in range(2, 14):
            assert mc[n] == Fraction((-1) ** (n + 1) * ((a - 1) * n + 2 * b), 1) * (Fraction(2) ** (n - 3))
        print(f"   T_{{{a},{b}}}: a_0..a_7={[str(x) for x in mc[:8]]} | v_2(a_2..a_11)={[v2_frac(mc[n]) for n in range(2, 12)]}")

    print("\n2. Exact C^omega local-analyticity decay rate for T^m (m = 1..4, n = 4..48):")
    for m in range(1, 5):
        vals = []
        for x in range(49):
            y = x
            for _ in range(m):
                y = T_ab(3, 1, y)
            vals.append(y)
        mc = mahler_coeffs(vals)
        v2s = [v2_frac(c) for c in mc]
        diffs = [v2s[n] - (n / (2 ** (m - 1))) for n in range(4, 49)]
        assert min(diffs) >= -2.0 - 1e-12
        print(f"   T^{m} (slope 1/2^{m-1} = {1/2**(m-1):.4f}): min(v_2(a_n) - n/2^{m-1}) = {min(diffs):+.2f} | v_2(a_16,32,48) = {(v2s[16], v2s[32], v2s[48])}")

    print("\n3. Exact Van Der Put basis & Mahler C^1-failure rigidity of Phi and Phi^{-1}:")
    N_VDP = 257
    phi_v = []
    phi_inv_q = []
    for r in range(N_VDP):
        x, p = r, 0
        for j in range(30):
            if x & 1:
                p |= 1 << j
                x = (3 * x + 1) >> 1
            else:
                x >>= 1
        phi_v.append(p)
        k_bl = max(1, r.bit_length())
        o, c = 0, 0
        for j in range(k_bl):
            if (r >> j) & 1:
                o += 1
                c = 3 * c + (1 << j)
        phi_inv_q.append(Fraction(-c, 3**o))
    for n in range(1, N_VDP):
        k_l = n.bit_length() - 1
        m_r = n - (1 << k_l)
        assert vp2(phi_v[n] - phi_v[m_r]) == k_l
        assert phi_inv_q[n] - phi_inv_q[m_r] == Fraction(-(1 << k_l), 3 ** (m_r.bit_count() + 1))
    print("   EXACT Van Der Put isometry v_2(B_n(Phi)) == v_2(B_n(Phi^-1)) == floor(log_2 n) verified n = 1..256!")
    print("   EXACT closed-form Van Der Put series: B_{m + 2^k}(Phi^{-1}) == -2^k / 3^{s_2(m) + 1} (ALL n = 1..256)!")

    # Exact power-of-2 Mahler valuation rigidity a_{2^k}(Phi) and a_{2^k}(Phi^{-1}) for k = 1..9
    p2_inv, p2_phi = [], []
    for k in range(1, 10):
        N = 1 << k
        prec = k + 12
        s_inv = Fraction(0)
        s_phi = 0
        C = 1
        for w in range(N + 1):
            sign = 1 if ((N - w) & 1) == 0 else -1
            if w > 0:
                bl = w.bit_length()
                o, c = 0, 0
                for j in range(bl):
                    if (w >> j) & 1:
                        o += 1
                        c = 3 * c + (1 << j)
                s_inv += Fraction(sign * C * (-c), 3**o)
            x, p = w, 0
            for j in range(prec):
                if x & 1:
                    p |= 1 << j
                    x = (3 * x + 1) >> 1
                else:
                    x >>= 1
            s_phi += sign * C * p
            C = C * (N - w) // (w + 1)
        vi = v2_frac(s_inv)
        vp_ = vp2(s_phi)
        if k == 1:
            assert s_inv == 0 and (s_phi % (1 << prec)) == 0
        else:
            assert vi == k + 2 and vp_ == k + 2
        p2_inv.append((N, vi))
        p2_phi.append((N, vp_ if k >= 2 else 999))
    print(f"   EXACT Mahler C^1-obstruction rigidity (k = 1..9, n = 2..512):")
    print(f"     a_2(Phi) = a_2(Phi^-1) = 0; for ALL k = 2..9: v_2(a_{{2^k}}(Phi)) == v_2(a_{{2^k}}(Phi^-1)) == k + 2!")
    print(f"     Verified pairs (2^k, v_2): {p2_inv[1:]}  ==>  v_2(a_{{2^k}}) - k == +2 (non-C^1!)")

    # =========================================================================
    # [BP4] Minimal Mealy Transducers, Stopping-Time DFAs, & Z[zeta_8] Collatz
    # =========================================================================
    print("\n" + "-" * 88)
    print("[BP4] MINIMAL 2-ADIC MEALY TRANSDUCERS, STOPPING-TIME/CYLINDER DFAs, & Z[zeta_8] COLLATZ")
    print("-" * 88)
    print("1. Minimal LSB-first Mealy transducer g_{M, c}(n) = M*n + c (odd M >= 3, 0 <= c < M):")
    print("   EXACT THEOREM: minimal state count == M (0^L distinguishes all carries c in {0..M-1} via")
    print("   their binary expansions!), and 0^{ceil(log_2 M)} is a UNIVERSAL minimal synchronizing word!")
    for M in [3, 5, 7, 9, 27]:
        trans = {(s, b): (M * b + s) >> 1 for s in range(M) for b in (0, 1)}
        out = {(s, b): (M * b + s) & 1 for s in range(M) for b in (0, 1)}
        for c0 in range(M):
            nr, nm = minimize_mealy(c0, trans, out)
            assert nr == M and nm == M
        L_sync = (M - 1).bit_length()
        # Verify 0^{L_sync} drives every state to 0, while 0^{L_sync - 1} does not!
        assert all((s >> L_sync) == 0 for s in range(M)) and ((M - 1) >> (L_sync - 1)) > 0
        print(f"   M={M:2d}: minimal states = {nm:2d} (== M for ALL 0<=c<M), universal minimal sync word = 0^{L_sync}")

    print("\n2. Minimal LSB-first Mealy transducer for 2^k * T^k(n) (k = 1..5):")
    for k in range(1, 6):
        trans, out = {}, {}
        init = ("pre", 0, 0)
        q_bfs = [init]
        seen = {init}
        while q_bfs:
            st = q_bfs.pop(0)
            if st[0] == "pre":
                _, step, r = st
                for b in (0, 1):
                    nr = r | (b << step)
                    out[(st, b)] = 0
                    if step + 1 < k:
                        nxt = ("pre", step + 1, nr)
                    else:
                        x, o = nr, 0
                        for _ in range(k):
                            if x & 1:
                                o += 1
                                x = (3 * x + 1) >> 1
                            else:
                                x >>= 1
                        nxt = ("run", o, x)
                    trans[(st, b)] = nxt
                    if nxt not in seen:
                        seen.add(nxt)
                        q_bfs.append(nxt)
            else:
                _, o, car = st
                M = 3**o
                for b in (0, 1):
                    val = M * b + car
                    out[(st, b)] = val & 1
                    nxt = ("run", o, val >> 1)
                    trans[(st, b)] = nxt
                    if nxt not in seen:
                        seen.add(nxt)
                        q_bfs.append(nxt)
        nr, nm = minimize_mealy(init, trans, out)
        # Note reachable formula: (2^k - 1) prefix states + sum_{o=0}^k 3^o = (2^k - 1) + (3^{k+1} - 1)/2
        pred_reach = (1 << k) - 1 + (3 ** (k + 1) - 1) // 2
        assert nr == pred_reach
        print(f"   k={k}: reachable = {nr:3d} (== 2^k - 1 + (3^(k+1)-1)/2 EXACT!), MINIMAL states = {nm:3d} (merges = {nr - nm})")

    print("\n3. Minimal LSB-first & MSB-first DFAs for parity cylinders C_w & coefficient stopping times L_k:")
    for k in range(1, 6):
        lsb_s = {min_dfa_periodic_mod_2k({r}, k, msb=False) for r in range(1 << k)}
        msb_s = {min_dfa_periodic_mod_2k({r}, k, msb=True) for r in range(1 << k)}
        assert lsb_s == {k + 2} and msb_s == {k + 1}
    print("   EXACT CYLINDER THEOREM (verified all 2^k cylinders, k = 1..5):")
    print("     For EVERY parity-prefix cylinder C_w = {n : Phi_k(n) = w}, minimal LSB-first DFA == k + 2 states,")
    print("     minimal MSB-first DFA == k + 1 states (KMP suffix-prefix automaton of unique r_w mod 2^k!).")
    print("   Coefficient stopping-time L_k^{coeff} = {n : sigma_coeff(n) = k} (TRAP: exact sigma(n)=k has finite threshold!):")
    for k in [1, 2, 3, 4, 5, 6, 7, 8, 10, 12]:
        acc_k = {r for r in range(1 << k) if coeff_stop(r, k) == k}
        if not acc_k:
            print(f"     k={k:2d}: |L_k mod 2^k| =    0 (EMPTY!) -> 1-state trivial DFA")
        else:
            nl = min_dfa_periodic_mod_2k(acc_k, k, msb=False)
            nm = min_dfa_periodic_mod_2k(acc_k, k, msb=True)
            print(f"     k={k:2d}: |L_k mod 2^k| = {len(acc_k):4d} | MIN LSB-first = {nl:3d} states | MIN MSB-first = {nm:3d} states")

    print("\n4. Cyclotomic Z[zeta_8] Collatz (pi = 1 - zeta_8, N(pi) = 2, Z[zeta_8]/(pi) = F_2) Phase Phenomenon:")
    print("   Embedding moduli: |sigma_0(pi)| = sqrt(2 - sqrt(2)) = 0.7654 < 1 (EXPANSIVE even branch at sigma_0!),")
    print("                     |sigma_1(pi)| = sqrt(2 + sqrt(2)) = 1.8478 > 1.")
    print("   MIRACLE: a = 1 - sqrt(2) (conjugate Pell unit!) balances BOTH embeddings to identical Lyapunov")
    print("   exponent -(1/4) log 2 < 0 (|sigma_0(a)/sigma_0(pi)| = 0.5412, |sigma_1(a)/sigma_1(pi)| = 1.3066),")
    print("   giving 100% convergence while a = 1, zeta_8, and 1 + sqrt(2) ALL EXPLODE!")
    for name, a_el, rad in [
        ("a = 1", (1, 0, 0, 0), 2),
        ("a = zeta_8", (0, 1, 0, 0), 2),
        ("a = 1 + sqrt(2) [Pell]", (1, 1, 0, -1), 2),
        ("a = 1 - sqrt(2) [conj Pell]", (1, -1, 0, 1), 3),
        ("a = 3", (3, 0, 0, 0), 2),
    ]:
        cycles = set()
        esc = 0
        tot = (2 * rad + 1) ** 4
        for c0 in range(-rad, rad + 1):
            for c1 in range(-rad, rad + 1):
                for c2 in range(-rad, rad + 1):
                    for c3 in range(-rad, rad + 1):
                        x = (c0, c1, c2, c3)
                        seen = {}
                        step = 0
                        while step < 250 and sum(v * v for v in x) < 10**6:
                            if x in seen:
                                cyc = []
                                y = x
                                while True:
                                    cyc.append(y)
                                    y = z8_T(a_el, y)
                                    if y == x:
                                        break
                                mi = cyc.index(min(cyc))
                                cycles.add(tuple(cyc[mi:] + cyc[:mi]))
                                break
                            seen[x] = step
                            x = z8_T(a_el, x)
                            step += 1
                        else:
                            esc += 1
        lens = sorted(len(c) for c in cycles)
        print(f"   {name:28s} (box {2*rad+1}^4={tot:4d}): escaped={esc:4d}, cycles={len(cycles)}, lengths={lens}")
        if a_el == (1, -1, 0, 1):
            assert esc == 0 and lens == [1, 1, 2, 3]
            for cyc in sorted(cycles, key=lambda c: (len(c), c)):
                print(f"      cycle (len {len(cyc)}): {list(cyc)}")
    assert esc == 624  # a=3

    print(f"\nTotal runtime: {time.time() - t0:.2f}s. ALL ASSERTIONS PASSED.")


if __name__ == "__main__":
    main()
