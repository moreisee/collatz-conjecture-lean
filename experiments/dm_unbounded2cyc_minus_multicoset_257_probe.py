#!/usr/bin/env python3
"""
dm_unbounded2cyc_minus_multicoset_257_probe.py
==============================================
Report DM (#934):
  [DM1] Complete unbounded-x_0 Diophantine 2-cycle census across ALL odd a in [3..5,001] (5,000 signs):
        ONLY 4 primitive positive 2-cycles exist: 3x-1:{5,7}, 5x+1:{1,3}, 181x+1:{27,611} & {35,99} (x^2+7=2^n);
        + explicit verification that 181x+1 has ZERO primitive 3/4/5-cycles (m=3..5 <= 20,000 & T^+<=26,673).
  [DM2] Exact ax-1 parity-density conjugation (h- == h+(-.) to 0.00, c- == conj(c+) to < 4e-16, peak at
        x_*^- = +1/(a-2) & coset +-(a-2)*2^j/a^m across a=3,5,7,11) + log2(t) diffusion variance sigma^2
        and packet spreading std(u)/sqrt(m) explaining the m^(-3/2) ballot prefactor across m=100..500.
  [DM3] Multi-coset Garden-of-Eden decomposition of B_back|_{(Z/a^m Z)^*} for primitive-root (3, 5, 11) vs
        2-coset (7, 17, 23) moduli under BOTH ax+1 and ax-1 (coset flip when -1 not in <2>, spec={d/a, 0},
        plus Decimal(prec=100) verification of 2^{-44} suppressed y=1 row in a=23 to < 1e-110!).
  [DM4] Complete [203..257] (28 moduli, 56 signs, m<=5, x_0<=20,000) sweep + full 168-case Route-C budgets
        (crossing B=8 -> B=9 at 257=2^8+1, k0=2^66, ONLY {1} at 255x+1 and 257x-1!).
"""

import cmath
import math
import time
from decimal import Decimal, getcontext

import numpy as np

t0 = time.perf_counter()

# =============================================================================
# [DM1] UNBOUNDED-x_0 2-CYCLE CENSUS (3 <= a <= 5,001) & 181x+1 m=3..5 CLARIFICATION
# =============================================================================
print("=" * 94)
print("[DM1] UNBOUNDED-x_0 2-CYCLE CENSUS (3 <= a <= 5,001) & 181x+1 m=3..5 VERIFICATION")
print("=" * 94)

# Verify 181x+1 has ZERO primitive m=3, 4, 5-cycles (x_0 <= 26,673 = Route-C m=5 bound):
non2_hits_181 = []
for x0 in range(1, 26674, 2):
    cur = x0
    path = [x0]
    for st in range(1, 6):
        y = 181 * cur + 1
        nxt = y >> ((y & -y).bit_length() - 1)
        if nxt < x0:
            break
        if nxt == x0:
            if st != 2:
                non2_hits_181.append((st, path))
            break
        cur = nxt
        path.append(cur)
assert non2_hits_181 == []
print(f"\n  181x+1 m in {{1, 3, 4, 5}} up to x_0 <= 26,673 (Route-C m=5 T+): non-2-cycle primitive hits = {non2_hits_181}")
print(f"    (Confirms [DL3]'s [27, 35] failure in m=3..5 is purely the two m=2 Ramanujan-Nagell 2-cycles!)")

two_p, two_m = [], []
for a in range(3, 5002, 2):
    for S in range(2, 27):
        d_p = (1 << S) - a * a
        if d_p > 0 and (1 << (S - 1)) <= a * a + a:
            for v1 in range(1, S):
                num = a + (1 << v1)
                if num % d_p == 0:
                    x1 = num // d_p
                    if x1 % 2 == 1 and not (a % 3 == 0 and x1 % 3 == 0):
                        x2 = (a * x1 + 1) >> v1
                        if x1 < x2 and x2 % 2 == 1 and ((a * x2 + 1) >> (S - v1)) == x1:
                            two_p.append((a, S, (v1, S - v1), (x1, x2), d_p))
        d_m = a * a - (1 << S)
        if d_m > 0:
            for v1 in range(1, S):
                num = a + (1 << v1)
                if num % d_m == 0:
                    x1 = num // d_m
                    if x1 % 2 == 1 and not (a % 3 == 0 and x1 % 3 == 0):
                        x2 = (a * x1 - 1) >> v1
                        if x1 < x2 and x2 % 2 == 1 and ((a * x2 - 1) >> (S - v1)) == x1:
                            two_m.append((a, S, (v1, S - v1), (x1, x2), d_m))

assert two_p == [(5, 5, (1, 4), (1, 3), 7), (181, 15, (3, 12), (27, 611), 7), (181, 15, (6, 9), (35, 99), 7)]
assert two_m == [(3, 3, (1, 2), (5, 7), 1)]
print(f"  Unbounded-x_0 Census across ALL 2,500 odd moduli a in [3..5,001] (5,000 signs):")
print(f"    * ax + 1 hits (ONLY 3 cycles total, ALL with 2^S - a^2 = 7): {two_p}")
print(f"    * ax - 1 hits (ONLY 1 cycle  total, 2^3 - 3^2 = -1):       {two_m}")
print(f"    * All 2,410 moduli in [183..5,001]: ZERO positive primitive 2-cycles for BOTH ax+1 and ax-1!")

# =============================================================================
# [DM2] ax-1 CONJUGATE FOURIER SYMMETRY & T_ray DIFFUSION SPREAD (m = 100..500)
# =============================================================================
print("\n" + "=" * 94)
print("[DM2] ax-1 PARITY-DENSITY CONJUGATION & m^(-3/2) BALLOT DIFFUSION MECHANISM")
print("=" * 94)


def solve_Ka_pm(a, h_prev, is_plus=True):
    N_prev = h_prev.size
    N = a * N_prev
    d = 1
    cur = 2 % a
    while cur != 1:
        cur = (cur * 2) % a
        d += 1
    sgn_shift = -1 if is_plus else +1
    v0_of = {}
    pw = 1
    for v0 in range(1, d + 1):
        pw = (pw * 2) % a
        target_y = (1 if is_plus else -1) * pow(pw, -1, a) % a
        v0_of[target_y] = v0
    b = np.zeros(N, dtype=np.float64)
    q = np.arange(N_prev, dtype=np.int64)
    for r, v0 in v0_of.items():
        shift = ((1 << v0) * r + sgn_shift) // a
        b[r::a] = (a * (2.0 ** (-v0))) * h_prev[((1 << v0) * q + shift) % N_prev]
    perm = ((1 << d) * np.arange(N, dtype=np.int64)) % N
    fac = 2.0 ** (-d)
    h = b.copy()
    for _ in range(160):
        hn = fac * h[perm] + b
        if float(np.max(np.abs(hn - h))) < 1e-15 * max(1.0, float(np.max(hn))):
            return hn
        h = hn
    return h


print("\n  Exact Reflection & Fourier Conjugation h_m^{(-)}(x) == h_m^{(+)}(-x) (a = 3, 5, 7, 11):")
hs3_p = None
for a, m_t in [(3, 5), (5, 4), (7, 4), (11, 3)]:
    hp = np.array([1.0], dtype=np.float64)
    hm = np.array([1.0], dtype=np.float64)
    if a == 3:
        hs3_p = [hp]
    for _ in range(m_t):
        hp = solve_Ka_pm(a, hp, True)
        hm = solve_Ka_pm(a, hm, False)
        if a == 3:
            hs3_p.append(hp)
    N = a ** m_t
    hp_neg = np.roll(hp[::-1], 1)
    refl_err = float(np.max(np.abs(hm - hp_neg)))
    cp = np.fft.fft(hp) / N
    cm = np.fft.fft(hm) / N
    conj_err = float(np.max(np.abs(cm - np.conj(cp))))
    xi = np.arange(N, dtype=np.int64)
    prim = (xi % a != 0)
    pk = int(xi[prim][np.argmax(np.abs(cm[prim]))])
    xi_c = pk if pk <= N // 2 else pk - N
    assert refl_err < 1e-13 and conj_err < 1e-14 and abs(xi_c) % (a - 2) == 0
    x_star_m = (+pow(a - 2, -1, N)) % N
    assert int(np.argmax(hm)) == x_star_m
    print(f"    a={a:2d} m={m_t}: |h- - h+(-.)|={refl_err:.2e}, |c- - conj(c+)|={conj_err:.2e}, argmax(h-)={x_star_m} == +1/({a-2}), peak={xi_c:+d}")

while len(hs3_p) <= 10:
    hs3_p.append(solve_Ka_pm(3, hs3_p[-1], True))

# Saddle-point diffusion variance + empirical packet width std(u) under T_ray:
s_vals = np.linspace(0.2, 0.7, 50001)
M_s = (0.25 * (0.75 ** s_vals) + 0.50 * (1.50 ** s_vals)) / (1.0 - 0.25 * (4.0 ** (-s_vals)))
im = int(np.argmin(M_s))
s0 = float(s_vals[im])
M0 = float(M_s[im])
ds = 1e-5
Mfn = lambda s: (0.25 * (0.75 ** s) + 0.50 * (1.50 ** s)) / (1.0 - 0.25 * (4.0 ** (-s)))
M2 = (Mfn(s0 + ds) - 2.0 * M0 + Mfn(s0 - ds)) / (ds * ds)
sigma2 = (M2 / M0) / (math.log(2.0) ** 2)
print(f"\n  Saddle Diffusion Variance: sigma_log2^2 = {sigma2:.5f} bits^2/step, std_1step = {math.sqrt(sigma2):.4f} bits")

N10 = 3 ** 10
cm10 = np.fft.fft(hs3_p[10]) / N10
l3 = math.log2(3.0)
JMAX = 860
g = np.zeros(JMAX, dtype=np.complex128)
for j in range(18):
    g[j] = cm10[pow(2, j, N10)]
print(f"  Ballot Wave-Packet Width std(log2 t) & I_m * m^(3/2) / lam*^m (m = 100..500):")
for m in range(11, 501):
    gn = np.zeros(JMAX, dtype=np.complex128)
    ub = -m * l3
    for j in range(2, JMAX):
        u4 = ub + (j - 2)
        u2 = ub + (j - 1)
        if u2 > 3.5:
            break
        if u4 < -60.0:
            continue
        rhs = 0.25 * cmath.exp(-2j * math.pi * (2.0 ** u4)) * g[j - 2] + 0.50 * cmath.exp(-2j * math.pi * (2.0 ** u2)) * g[j - 1]
        gn[j] = 0.25 * gn[j - 2] + rhs
    if m in (100, 200, 300, 400, 500):
        amps = np.abs(gn)
        Ic = float(np.max(amps))
        us = ub + np.arange(JMAX, dtype=np.float64)
        nz = (amps > 1e-8 * Ic) & (us <= 2.0)
        w = amps[nz] / float(np.sum(amps[nz]))
        wt_t = (2.0 ** (-s0 * us[nz])) * amps[nz]
        wt_t /= wt_t.sum()
        mu_t = float(np.sum(wt_t * us[nz]))
        std_t = math.sqrt(float(np.sum(wt_t * ((us[nz] - mu_t) ** 2))))
        c_est = Ic * (m ** 1.5) / (M0 ** m)
        print(f"    m={m:3d}: I_m={Ic:.5e}, tilted_std={std_t:.3f} (ratio/sqrt(m)={std_t/math.sqrt(m):.4f}), c_est={c_est:.5f}")
    g = gn

# =============================================================================
# [DM3] MULTI-COSET B_back DECOMPOSITION (a=3,5,7,11,17,23; ax+1 vs ax-1)
# =============================================================================
print("\n" + "=" * 94)
print("[DM3] MULTI-COSET DECOMPOSITION OF B_back|_{(Z/a^m Z)^*} (a=3,5,7,11,17,23; ax+-1)")
print("=" * 94)

for a, m_t in [(3, 3), (5, 2), (7, 2), (11, 2), (17, 2)]:
    d = 1
    cur = 2 % a
    while cur != 1:
        cur = (cur * 2) % a
        d += 1
    N = a ** m_t
    cosets = (a - 1) // d
    for is_plus in (True, False):
        b_sgn = 1 if is_plus else -1
        inv_p2 = {(b_sgn * pow(pow(2, v0, a), -1, a)) % a: v0 for v0 in range(1, d + 1)}
        B = np.zeros((N, N), dtype=np.float64)
        for y in range(N):
            ym = y % a
            if ym not in inv_p2:
                continue
            v0 = inv_p2[ym]
            vs = range(v0, 64, d)
            raw = [2.0 ** (-v) for v in vs]
            Z = sum(raw)
            for v, rw in zip(vs, raw):
                p_v = rw / Z
                for ka in range(a):
                    x = (((y + ka * N) << v) - b_sgn) // a
                    B[y, x % N] += p_v / float(a)
        ix_full = np.where(np.arange(N) % a != 0)[0]
        Sub_full = B[np.ix_(ix_full, ix_full)]
        ix_act = np.array([r for r in range(N) if (r % a) in inv_p2])
        Sub_act = B[np.ix_(ix_act, ix_act)]
        ix_inact = np.array([r for r in range(N) if r % a != 0 and (r % a) not in inv_p2])
        if ix_inact.size > 0:
            assert float(np.max(np.abs(B[ix_inact]))) == 0.0
        ev_full = np.sort(np.abs(np.linalg.eigvals(Sub_full.T)))[::-1]
        lam_ex = float(d) / float(a)
        tr_full = [float(np.trace(np.linalg.matrix_power(Sub_full, k))) for k in range(1, m_t + 2)]
        max_tr_err = max(abs(tr_full[k - 1] - lam_ex ** k) for k in range(1, m_t + 2))
        assert abs(float(ev_full[0]) - lam_ex) < 1e-10 and float(ev_full[1]) < 1e-4 and max_tr_err < 1e-12
        Pm_a = np.linalg.matrix_power(Sub_act.T, m_t)
        Pn_a = Pm_a / Pm_a.sum(axis=0, keepdims=True)
        err_u = float(np.max(np.abs(Pn_a - 1.0 / ix_act.size)))
        assert err_u < 1e-12
        sg = "+" if is_plus else "-"
        print(f"  a={a:2d}{sg} m={m_t} (d={d:2d}, cosets={cosets}, |act|={ix_act.size:3d}, |GoE|={ix_inact.size:3d}): top2|lam|=[{ev_full[0]:.6f}, {ev_full[1]:.2e}], tr_err={max_tr_err:.2e}, |(Sub_act^T)^{m_t}-Unif|={err_u:.2e}")

# High-precision Decimal(prec=100) proof for a=23, m=2 (d=11, 2 cosets, y=1 suppressed 2^-44):
getcontext().prec = 100
a23, m23, d23 = 23, 2, 11
N23 = a23 ** m23
inv23_p = {pow(pow(2, v0, a23), -1, a23): v0 for v0 in range(1, d23 + 1)}
inv23_m = {(-pow(pow(2, v0, a23), -1, a23)) % a23: v0 for v0 in range(1, d23 + 1)}
factor23 = (Decimal(1) - Decimal(1) / Decimal(1 << 11)) / (Decimal(1) - Decimal(1) / Decimal(1 << 253))
inv_a23 = Decimal(1) / Decimal(a23)
for is_plus, inv_map in [(True, inv23_p), (False, inv23_m)]:
    b_sgn = 1 if is_plus else -1
    ix_act = [r for r in range(N23) if (r % a23) in inv_map]
    pos_act = {r: i for i, r in enumerate(ix_act)}
    M23 = len(ix_act)
    Sub23 = [[Decimal(0) for _ in range(M23)] for _ in range(M23)]
    for i, y in enumerate(ix_act):
        v0 = inv_map[y % a23]
        for r in range(v0, v0 + 253, 11):
            w_r = (Decimal(1) / Decimal(1 << (r - v0))) * factor23 * inv_a23
            for ka in range(a23):
                x = (((y + ka * N23) << r) - b_sgn) // a23
                xm = x % N23
                if xm in pos_act:
                    Sub23[i][pos_act[xm]] += w_r
    cs0 = sum(Sub23[i][0] for i in range(M23))
    r0 = sum(Sub23[0][j] for j in range(M23))
    row0_sq = [sum(Sub23[0][k] * Sub23[k][j] for k in range(M23)) for j in range(M23)]
    target0 = r0 * Decimal(11) / Decimal(23 * M23)
    diff0 = max(abs(x - target0) for x in row0_sq)
    assert abs(cs0 - Decimal(11) / Decimal(23)) < Decimal("1e-95") and diff0 < Decimal("1e-100")
    sg = "+" if is_plus else "-"
    print(f"  a=23{sg} (Decimal prec=100, d=11, 2 cosets, active={'<2>' if is_plus else '-<2>'}): col_sum={float(cs0):.6f} (11/23), y_0 row_sum={float(r0):.3e}, |(Sub^2)[0,:]-r_0*(11/23)/253|={float(diff0):.2e}")

# =============================================================================
# [DM4] [203..257] CYCLE CENSUS (m <= 5) & ROUTE-C BUDGETS (B=8 -> B=9 AT 257!)
# =============================================================================
print("\n" + "=" * 94)
print("[DM4] COMPLETE [203..257] CYCLE CENSUS (m <= 5) & ROUTE-C m=1..3 (168 SIGN-CASES)")
print("=" * 94)

getcontext().prec = 60
log2_d = Decimal(2).ln()
log2_f = math.log(2.0)


def geom_D(a, m):
    alpha = Decimal(a).ln() / log2_d
    return float(sum(alpha ** j for j in range(m)))


def cf_conv(alpha, steps=80):
    a_cf = []
    x = alpha
    for _ in range(steps):
        ai = int(x)
        a_cf.append(ai)
        frac = x - ai
        if frac < Decimal("1e-45"):
            break
        x = Decimal(1) / frac
    p_cf = [a_cf[0], a_cf[0] * a_cf[1] + 1]
    q_cf = [1, a_cf[1]]
    for i in range(2, len(a_cf)):
        p_cf.append(a_cf[i] * p_cf[-1] + p_cf[-2])
        q_cf.append(a_cf[i] * q_cf[-1] + q_cf[-2])
    return a_cf, p_cf, q_cf


def farey_cov_fast(a, m, K_max):
    alpha = Decimal(a).ln() / log2_d
    loga_d = Decimal(a).ln()
    a_cf, p_cf, q_cf = cf_conv(alpha)
    D = geom_D(a, m)

    def br_start(pL, qL, pR, qR):
        gL = float(Decimal(qL) * loga_d - Decimal(pL) * log2_d)
        gR = float(Decimal(pR) * log2_d - Decimal(qR) * loga_d)
        if gL <= 0 or gR <= 0:
            return 10 ** 18
        K_hi = qL + qR - 1

        def ok(lo):
            rhs = lo * log2_f / D
            return (math.log(m * qL / (lo * gL)) <= rhs) and (math.log(1.0 + m * qR / (lo * gR)) <= rhs)

        if not ok(K_hi):
            return 10 ** 18
        lo, hi = 1, K_hi
        while lo < hi:
            mid = (lo + hi) // 2
            if ok(mid):
                hi = mid
            else:
                lo = mid + 1
        return lo

    brs = []
    for n in range(1, len(p_cf) - 1):
        pL, qL, pR, qR = (p_cf[n - 1], q_cf[n - 1], p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], p_cf[n - 1], q_cf[n - 1])
        st = br_start(pL, qL, pR, qR)
        en = qL + qR - 1
        if st <= en:
            brs.append((st, en, pL, qL, pR, qR))
        for c in range(1, min(a_cf[n + 1], 5000)):
            ps = p_cf[n - 1] + c * p_cf[n]
            qs = q_cf[n - 1] + c * q_cf[n]
            pL, qL, pR, qR = (ps, qs, p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], ps, qs)
            st = br_start(pL, qL, pR, qR)
            en = qL + qR - 1
            if st <= en:
                brs.append((st, en, pL, qL, pR, qR))
        if q_cf[n] > 10 * K_max:
            break
    brs.sort(key=lambda b: (b[0], -b[1]))
    cur_end, best_st = -1, None
    for b in brs:
        if b[0] > cur_end + 1:
            best_st, cur_end = b[0], b[1]
        elif b[1] > cur_end:
            cur_end = b[1]
        if cur_end >= K_max:
            break
    ks = best_st - 1
    cur = ks + 1
    ch = []
    while cur <= K_max:
        best_b = max((b for b in brs if b[0] <= cur <= b[1]), key=lambda b: b[1])
        ch.append(best_b)
        cur = best_b[1] + 1
    return ks, len(ch)


def exact_Tmax_fast(a, m, K_small):
    loga_d = Decimal(a).ln()
    alpha = loga_d / log2_d
    best_gp = Decimal(10 ** 9)
    best_gm = Decimal(10 ** 9)
    for K in range(1, K_small + 1):
        S_fl = int(Decimal(K) * alpha)
        gm = Decimal(K) * loga_d - Decimal(S_fl) * log2_d
        gp = Decimal(S_fl + 1) * log2_d - Decimal(K) * loga_d
        if gp < best_gp:
            best_gp = gp
        if gm < best_gm:
            best_gm = gm
    denom = Decimal(a - 2)
    return int(Decimal(m) / (denom * best_gp)), int(Decimal(m) / (denom * best_gm))


def syr_check_drop(a, is_plus, x0, m, max_fuel=200):
    cur = x0
    drops_left = m
    steps = 0
    b = 1 if is_plus else -1
    while steps < max_fuel:
        steps += 1
        y = a * cur + b
        v = (y & -y).bit_length() - 1
        if v == 0:
            return False, steps
        nxt = y >> v
        if nxt < x0:
            return True, steps
        if nxt == x0:
            return False, steps
        if v >= 2:
            if drops_left <= 1:
                return True, steps
            drops_left -= 1
        cur = nxt
    return False, steps


found_203 = []
for a in range(203, 258, 2):
    for sgn in (+1, -1):
        for x0 in range(1, 20001, 2):
            if a % 3 == 0 and x0 % 3 == 0:
                continue
            cur = x0
            for st in range(1, 6):
                y = a * cur + sgn
                nxt = y >> ((y & -y).bit_length() - 1)
                if nxt < x0:
                    break
                if nxt == x0:
                    if not (st == 1 and x0 == 1):
                        found_203.append((a, sgn, st, x0))
                    break
                cur = nxt
assert found_203 == []
print(f"\n  (4A) Complete Sweep [203..257] (28 moduli, 56 signs, x_0 <= 20,000, m <= 5):")
print(f"    * ZERO non-{{1}} primitive cycles! ONLY {{1}} at 255x + 1 and 257x - 1 (= 2^8)!")

print(f"\n  (4B) Complete Route-C [203..257] Budgets (m = 1..3, 168 Sign-Cases, B=8/2^63 -> B=9/2^66 at 257):")
mxK203, mxT203, mxst203, mxbr203 = 0, 0, 0, 0
ones_203_rc = []
for a in range(203, 258, 2):
    B = a.bit_length()
    k0_exp = 40 + 3 * B - 1
    k0 = 1 << k0_exp
    pm = []
    for m in (1, 2, 3):
        ks, nb = farey_cov_fast(a, m, k0)
        Tp, Tm = exact_Tmax_fast(a, m, ks)
        mxK203 = max(mxK203, ks)
        mxT203 = max(mxT203, Tp, Tm)
        mxbr203 = max(mxbr203, nb)
        for ip, Tmax in [(True, Tp), (False, Tm)]:
            fails = []
            for x in range(1, Tmax + 1, 2):
                if a % 3 == 0 and x % 3 == 0:
                    continue
                ok, st = syr_check_drop(a, ip, x, m)
                if not ok:
                    fails.append(x)
                else:
                    mxst203 = max(mxst203, st)
            is_pow2 = ((a + (1 if ip else -1)) & (a + (1 if ip else -1) - 1)) == 0
            if is_pow2:
                assert fails == [1]
                ones_203_rc.append((a, "+" if ip else "-", m))
            else:
                assert fails == []
        pm.append((ks, nb, Tp, Tm))
    ks3, nb3, Tp3, Tm3 = pm[2]
    print(f"    a={a:3d} (B={B}, 2^{k0_exp}): m=2(K={pm[1][0]:3d}, T={pm[1][2]:2d}/{pm[1][3]:2d}) | m=3(K={ks3:4d},{nb3}b, T+={Tp3:4d}, T-={Tm3:4d})")

assert mxK203 == 1259 and mxT203 == 1775 and mxst203 <= 22 and len(ones_203_rc) == 6
print(f"  * ENVELOPE [203..257]: 168/168 cases verified! max_Ksm={mxK203}, max_br={mxbr203}, max_T={mxT203}, max_st={mxst203}, ONLY {{1}} hits={ones_203_rc}")

elapsed = time.perf_counter() - t0
print(f"\nALL ASSERTIONS PASSED in {elapsed:.2f}s (< 15.0s).")
assert elapsed < 15.0
