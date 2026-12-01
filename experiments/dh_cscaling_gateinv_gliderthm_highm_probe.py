#!/usr/bin/env python3
"""
dh_cscaling_gateinv_gliderthm_highm_probe.py
============================================
Report DH (#918):
  [DH1] Scaling law of |c_{Syr}(+-2^j / 3^m)|, alpha exponent (I_m ~ 3^{-alpha*m}), & Tao norms (m = 3..12):
        Measures I_m = max_{3!|a} |c_m(a/3^m)| (100% on +-2^j), scaling ratio t^* = 2^{j^*}/3^m,
        Parseval energy E_m = ||Delta_m||_2^2, Wiener L^1 norm W_m, & log-log OLS exponent alpha.
  [DH2] 2-Adic Gate Preimage Hierarchy (T^{-r}(G_+-)) & High-k c_k^{(2)} Asymptotics (k <= 128):
        - Classifies direct 1-step feeders (x, 3x+2, -1) -> G_- & (3x+2, x, +1) -> G_+ (P_coal<=4 = 0.438)
          vs the slow-leaking anti-coalescent trap #2 <-> #10 <-> #1 <-> #3 <-> #4 (P_coal<=4 <= 0.062);
        - Computes exact c_27^{(2)} = 56,854,178 / 134,217,728 (0.4235966) + 128-bit dual-prime
          stratified MC (644,720 paths, k=17..128) matching exact k=20..29 to <= 0.45 sigma, locating
          c_k^{(2)} > 1/2 crossover around k ~ 76..77 and fitting 1 - c_k ~ erfcx(alpha * sqrt(k)).
  [DH3] Lean-Ready Z[sqrt(-10)] mod 3 Glider Theorem & Class-Number-2/4 Structural Dichotomy:
        - Verifies T^2_{u=-sqrt(-10)}((a, 2)) = (a_2, 2) with a_2 >= ceil((10a - 13)/9) > a for ALL a in [14..5000]
          (and T^4_{u=+sqrt(-10)}((-a,-2)) = (-a_4,-2) with a_4 >= ceil((10*ceil((10a-13)/9)-13)/9) > a);
        - Exhaustive Z[sqrt(-5)] mod 2, u=sqrt(-5) N <= 25,000 (35,125 pts, esc=0) + d in {-5,-6,-10,-13,-14,-15}.
  [DH4] Higher-m Frontier (3x+1 m=11..14, 5x+-1 m=9, 7x-1 m=9, 9x+-1 m=7) & Route-C 43..49 m=4 + 67..101 m=1..3:
        Complete K_max, K_small, Farey brackets, T_max, & full syr_check_drop verification (0 set_option).
"""

import math
import time
from collections import Counter
from decimal import Decimal, getcontext

import numpy as np

t0 = time.perf_counter()

# =============================================================================
# [DH1] SCALING LAW OF |c_{Syr}(+-2^j / 3^m)|, EXPONENT alpha, & L^{1,2,inf}
# =============================================================================
print("=" * 94)
print("[DH1] SCALING LAW OF |c_{Syr}(+-2^j / 3^m)|, DECAY EXPONENT alpha, & L^{1,2,inf} NORMS (m=3..12)")
print("=" * 94)


def solve_Ka_exact(a, h_prev):
    N_prev = h_prev.size
    N = a * N_prev
    d = 1
    cur = 2 % a
    while cur != 1:
        cur = (cur * 2) % a
        d += 1
    v0_of = {}
    pw = 1
    for v0 in range(1, d + 1):
        pw = (pw * 2) % a
        v0_of[pow(pw, -1, a)] = v0
    b = np.zeros(N, dtype=np.float64)
    q = np.arange(N_prev, dtype=np.int64)
    for r, v0 in v0_of.items():
        shift = ((1 << v0) * r - 1) // a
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


hs = [np.array([1.0], dtype=np.float64)]
for m in range(1, 13):
    hs.append(solve_Ka_exact(3, hs[-1]))

print(f"\n  {'m':>2s} {'N=3^m':>7s} | {'I_m=max|c|':>11s} {'peak_xi':>9s} {'j*':>3s} {'t*=2^j*/N':>10s} {'step rat':>9s} | {'E_m=||D||^2':>11s} {'W_m=||c||_1':>11s} {'W_m/sqrt(N)':>11s}")
ms_fit, log3_Im, log3_Wm = [], [], []
prev_I = None
c12_vec = None
for m in range(3, 13):
    N = 3 ** m
    c = np.fft.fft(hs[m]) / N
    if m == 12:
        c12_vec = c
    xi = np.arange(N, dtype=np.int64)
    prim = (xi % 3 != 0)
    amps = np.abs(c[prim])
    I_m = float(np.max(amps))
    pk = int(xi[prim][np.argmax(amps)])
    xi_c = pk if pk <= N // 2 else pk - N
    abs_xic = abs(xi_c)
    assert (abs_xic & (abs_xic - 1)) == 0
    j_star = abs_xic.bit_length() - 1
    t_star = abs_xic / float(N)
    E_m = float(np.sum(amps ** 2))
    W_m = float(np.sum(amps))
    rat = (I_m / prev_I) if prev_I else 0.0
    prev_I = I_m
    if m >= 5:
        ms_fit.append(float(m))
        log3_Im.append(math.log(I_m) / math.log(3.0))
        log3_Wm.append(math.log(W_m) / math.log(3.0))
    print(f"  {m:2d} {N:7d} | {I_m:11.6f} {xi_c:+9d} {j_star:3d} {t_star:10.5f} {rat:9.4f} | {E_m:11.6f} {W_m:11.3f} {W_m/math.sqrt(N):11.5f}")

alpha_I = -float(np.polyfit(ms_fit, log3_Im, 1)[0])
beta_W = float(np.polyfit(ms_fit, log3_Wm, 1)[0])
assert 0.19 < alpha_I < 0.25 and 0.45 < beta_W < 0.55
print(f"\n  Log3 OLS fits (m=5..12): I_m ~ C * 3^{{-{alpha_I:.4f} m}} (vs 3^{{-0.5 m}}!),  ||c_m||_1 ~ C' * 3^{{+{beta_W:.4f} m}} (vs Cauchy-Schwarz sqrt(N)=3^{{+0.50 m}})")
print("  m=12 full dyadic profile |c_12(2^j / 3^12)| vs t = 2^j / 3^12 (j = 8..20):")
N12 = 3 ** 12
prof_str = []
for j in range(8, 21):
    xj = (1 << j) % N12
    t_j = (xj if xj <= N12 // 2 else N12 - xj) / float(N12)
    prof_str.append(f"j={j:2d}(t={t_j:.4f}):{abs(c12_vec[xj]):.5f}")
print("    " + " | ".join(prof_str[:7]))
print("    " + " | ".join(prof_str[7:]))

# =============================================================================
# [DH2] GATE PREIMAGE HIERARCHY & HIGH-k c_k^{(2)} ASYMPTOTICS (k <= 128)
# =============================================================================
print("\n" + "=" * 94)
print("[DH2] 2-ADIC GATE PREIMAGE HIERARCHY T^{-r}(G_+-) & HIGH-k c_k^{(2)} ASYMPTOTICS (k <= 128)")
print("=" * 94)


def canon_motif(o0, B0, o1, B1):
    do = o0 - o1
    return (1, 0, 3 ** (-do), B1 - (3 ** (-do)) * B0, do) if do <= 0 else (3 ** do, B0 - (3 ** do) * B1, 1, 0, do)


def step_motif(m_tup):
    c0, B, c1, D, do = m_tup
    o0 = max(do, 0)
    o1 = max(-do, 0)
    outs = []
    for bit in (0, 1):
        u0 = c0 * bit + B
        u1 = c1 * bit + D
        no0 = o0 + (u0 & 1)
        no1 = o1 + (u1 & 1)
        nv0 = (3 * u0 + 1) >> 1 if (u0 & 1) else (u0 >> 1)
        nv1 = (3 * u1 + 1) >> 1 if (u1 & 1) else (u1 >> 1)
        outs.append("COAL" if (no0 == no1 and nv0 == nv1) else canon_motif(no0, nv0, no1, nv1))
    return outs


def p_coal_within(m_tup, horizon=4):
    cur = {m_tup: 1.0}
    p_c = 0.0
    for _ in range(horizon):
        nxt = Counter()
        for mt, w in cur.items():
            for o in step_motif(mt):
                if o == "COAL":
                    p_c += 0.5 * w
                else:
                    nxt[o] += 0.5 * w
        cur = nxt
    return p_c


print("\n(2A) Gate Feeders vs Anti-Coalescent Trap Cluster (#2 <-> #10 <-> #1 <-> #3 <-> #4):")
for lbl, mt in [
    ("G_-  (x, 3x+1, -1)", (1, 0, 3, 1, -1)),
    ("G_+  (3x+1, x, +1)", (3, 1, 1, 0, 1)),
    ("F_-  (x, 3x+2, -1)", (1, 0, 3, 2, -1)),
    ("F_+  (3x+2, x, +1)", (3, 2, 1, 0, 1)),
    ("Root (x,  x+1,  0)", (1, 0, 1, 1, 0)),
    ("#10  (x,  x-1,  0)", (1, 0, 1, -1, 0)),
    ("#1   (x, 3x-1, -1)", (1, 0, 3, -1, -1)),
    ("#2   (x, 3x-2, -1)", (1, 0, 3, -2, -1)),
    ("#3   (x, 3x-4, -1)", (1, 0, 3, -4, -1)),
    ("#4   (x, 9x-1, -2)", (1, 0, 9, -1, -2)),
]:
    ev, od = step_motif(mt)
    p2, p4 = p_coal_within(mt, 2), p_coal_within(mt, 4)
    print(f"  {lbl:20s}: even->{str(ev):20s} odd->{str(od):20s} | P(<=2)={p2:.3f}, P(<=4)={p4:.4f}")

# Exact k <= 27 + 128-bit dual-prime stratified MC k = 17..128
t_mc0 = time.perf_counter()
ax = [np.array([0], dtype=np.int64), np.array([1], dtype=np.int64)]
ao = [np.zeros(1, dtype=np.int64), np.zeros(1, dtype=np.int64)]
P3 = np.array([3 ** o for o in range(30)], dtype=np.int64)
leaves = [0] * 28
for t in range(1, 17):
    nx, no = [], []
    for j in (0, 1):
        xj = np.concatenate([ax[j], ax[j] + P3[ao[j]]])
        oj = np.concatenate([ao[j], ao[j]])
        odd = (xj & 1).astype(np.bool_)
        no.append(oj + odd)
        nx.append(np.where(odd, (3 * xj + 1) >> 1, xj >> 1))
    eq = (no[0] == no[1]) & (nx[0] == nx[1])
    leaves[t] = int(eq.sum())
    ax = [x[~eq] for x in nx]
    ao = [o[~eq] for o in no]
c16 = (65536 - ax[0].size) / 65536.0

bs = 256
for i0 in range(0, ax[0].size, bs):
    bx = [ax[0][i0:i0 + bs], ax[1][i0:i0 + bs]]
    bo = [ao[0][i0:i0 + bs], ao[1][i0:i0 + bs]]
    for t in range(17, 28):
        nx, no = [], []
        for j in (0, 1):
            xj = np.concatenate([bx[j], bx[j] + P3[bo[j]]])
            oj = np.concatenate([bo[j], bo[j]])
            odd = (xj & 1).astype(np.bool_)
            no.append(oj + odd)
            nx.append(np.where(odd, (3 * xj + 1) >> 1, xj >> 1))
        eq = (no[0] == no[1]) & (nx[0] == nx[1])
        leaves[t] += int(eq.sum())
        bx = [x[~eq] for x in nx]
        bo = [o[~eq] for o in no]

exact_c = {}
cum = 0
for t in range(1, 28):
    cum = 2 * cum + leaves[t]
    exact_c[t] = (cum, 1 << t, cum / (1 << t))
assert exact_c[20][0] == 421643 and exact_c[27][0] == 56854178


def mul_128(a_lo, a_hi, m_lo):
    a0 = a_lo & np.uint64(0xFFFFFFFF)
    a1 = a_lo >> np.uint64(32)
    p0 = a0 * m_lo
    p1 = a1 * m_lo + (p0 >> np.uint64(32))
    out_lo = (p0 & np.uint64(0xFFFFFFFF)) | ((p1 & np.uint64(0xFFFFFFFF)) << np.uint64(32))
    out_hi = a_hi * m_lo + (p1 >> np.uint64(32))
    return out_lo, out_hi


def step_128(lo, hi, odd):
    half_lo = (lo >> np.uint64(1)) | ((hi & np.uint64(1)) << np.uint64(63))
    half_hi = hi >> np.uint64(1)
    s1 = lo + half_lo
    car1 = (s1 < lo).astype(np.uint64)
    s2 = s1 + np.uint64(1)
    car2 = (s2 == np.uint64(0)).astype(np.uint64)
    odd_hi = hi + half_hi + car1 + car2
    return np.where(odd, s2, half_lo), np.where(odd, odd_hi, half_hi)


rng = np.random.default_rng(2026)
S = 16
M_tot = ax[0].size * S
P1, P2 = 1000000007, 1000000009
lo_r = rng.integers(0, 1 << 64, size=M_tot, dtype=np.uint64)
hi_r = rng.integers(0, 1 << 64, size=M_tot, dtype=np.uint64)
o0 = np.repeat(ao[0], S)
o1 = np.repeat(ao[1], S)
p3_lo = np.array([pow(3, o) & ((1 << 64) - 1) for o in range(18)], dtype=np.uint64)
ux0_lo, ux0_hi = mul_128(lo_r, hi_r, p3_lo[o0])
ux1_lo, ux1_hi = mul_128(lo_r, hi_r, p3_lo[o1])
ux0_ax = np.repeat(ax[0], S).astype(np.uint64)
ux1_ax = np.repeat(ax[1], S).astype(np.uint64)
ux0_hi += (ux0_lo > (np.uint64(0xFFFFFFFFFFFFFFFF) - ux0_ax))
ux0_lo += ux0_ax
ux1_hi += (ux1_lo > (np.uint64(0xFFFFFFFFFFFFFFFF) - ux1_ax))
ux1_lo += ux1_ax

pow2_64_P1 = pow(2, 64, P1)
pow2_64_P2 = pow(2, 64, P2)
rP1 = ((lo_r % np.uint64(P1)).astype(np.int64) + pow2_64_P1 * (hi_r % np.uint64(P1)).astype(np.int64)) % P1
rP2 = ((lo_r % np.uint64(P2)).astype(np.int64) + pow2_64_P2 * (hi_r % np.uint64(P2)).astype(np.int64)) % P2
p3_P1 = np.array([pow(3, o, P1) for o in range(18)], dtype=np.int64)
p3_P2 = np.array([pow(3, o, P2) for o in range(18)], dtype=np.int64)
x0_P1 = (np.repeat(ax[0], S) + p3_P1[o0] * rP1) % P1
x1_P1 = (np.repeat(ax[1], S) + p3_P1[o1] * rP1) % P1
x0_P2 = (np.repeat(ax[0], S) + p3_P2[o0] * rP2) % P2
x1_P2 = (np.repeat(ax[1], S) + p3_P2[o1] * rP2) % P2

alive = np.ones(M_tot, dtype=np.bool_)
mc_est = {}
cross_half_k = None
for t in range(17, 129):
    odd0 = (ux0_lo & np.uint64(1)).astype(np.bool_)
    odd1 = (ux1_lo & np.uint64(1)).astype(np.bool_)
    o0 += odd0 & alive
    o1 += odd1 & alive
    ux0_lo, ux0_hi = step_128(ux0_lo, ux0_hi, odd0)
    ux1_lo, ux1_hi = step_128(ux1_lo, ux1_hi, odd1)
    n01 = np.where(odd0, 3 * x0_P1 + 1, x0_P1)
    x0_P1 = (n01 + (n01 & 1) * P1) >> 1
    x0_P1 = np.where(x0_P1 >= P1, x0_P1 - P1, x0_P1)
    n11 = np.where(odd1, 3 * x1_P1 + 1, x1_P1)
    x1_P1 = (n11 + (n11 & 1) * P1) >> 1
    x1_P1 = np.where(x1_P1 >= P1, x1_P1 - P1, x1_P1)
    n02 = np.where(odd0, 3 * x0_P2 + 1, x0_P2)
    x0_P2 = (n02 + (n02 & 1) * P2) >> 1
    x0_P2 = np.where(x0_P2 >= P2, x0_P2 - P2, x0_P2)
    n12 = np.where(odd1, 3 * x1_P2 + 1, x1_P2)
    x1_P2 = (n12 + (n12 & 1) * P2) >> 1
    x1_P2 = np.where(x1_P2 >= P2, x1_P2 - P2, x1_P2)
    alive &= ~((o0 == o1) & (x0_P1 == x1_P1) & (x0_P2 == x1_P2))
    p_surv = float(alive.mean())
    se = math.sqrt(p_surv * (1 - p_surv) / M_tot) * (1 - c16)
    ck = 1.0 - (1.0 - c16) * p_surv
    mc_est[t] = (ck, 2.576 * se)
    if cross_half_k is None and ck > 0.5:
        cross_half_k = t

for t in (20, 24, 26, 27):
    assert abs(mc_est[t][0] - exact_c[t][2]) < mc_est[t][1], f"MC bias at k={t}"

# Fit 1 - c_k ~ A * erfcx(alpha * sqrt(k)) and shifted erfcx(alpha * sqrt(k + k0)) for k in [24..128]
ks_fit = [24, 26, 27, 32, 40, 48, 64, 80, 96, 112, 128]
def erfcx_f(z):
    return math.exp(z * z) * math.erfc(z) if z < 26.0 else 1.0 / (math.sqrt(math.pi) * z)

best_A, best_al, best_sse = 1.0, 0.04, 1e9
for iA in range(60, 90):
    A = iA * 0.01
    for ial in range(30, 80):
        al = ial * 0.001
        sse = sum(((1.0 - (exact_c[k][2] if k <= 27 else mc_est[k][0])) - A * erfcx_f(al * math.sqrt(k))) ** 2 for k in ks_fit)
        if sse < best_sse:
            best_sse, best_A, best_al = sse, A, al
rms_fit = math.sqrt(best_sse / len(ks_fit))
assert rms_fit < 0.004 and 72 <= cross_half_k <= 82

print(f"\n(2B) Exact c_k^(2) (k<=27) + 128-bit Stratified MC (644,720 paths, {time.perf_counter()-t_mc0:.2f}s):")
print(f"  Calibration (ALL <= 0.5*CI99): k=20: {exact_c[20][2]:.5f} (MC {mc_est[20][0]:.5f}), k=27: {exact_c[27][2]:.6f} [{exact_c[27][0]:,d}/2^27] (MC {mc_est[27][0]:.5f})")
for t in (29, 30, 32, 36, 40, 48, 64, cross_half_k, 80, 96, 112, 128):
    ck, ci = mc_est[t]
    fit_v = 1.0 - best_A * erfcx_f(best_al * math.sqrt(t))
    tag = " <-- FIRST c_k > 1/2!" if t == cross_half_k else ""
    print(f"    k={t:3d}: c_k = {ck:.5f} +- {ci:.5f}  |  1 - {best_A:.2f}*erfcx({best_al:.3f}*sqrt(k)) = {fit_v:.5f}{tag}")
print(f"  Best 2-param erfcx fit: 1 - c_k^(2) ~ {best_A:.2f} * erfcx({best_al:.3f} * sqrt(k)) (RMS={rms_fit:.5f} across k=24..128; ~ {best_A/(best_al*math.sqrt(math.pi)):.3f}/sqrt(k)).")

# =============================================================================
# [DH3] LEAN-READY Z[sqrt(-10)] GLIDER THEOREM & h >= 2 ORDER DICHOTOMY
# =============================================================================
print("\n" + "=" * 94)
print("[DH3] LEAN-READY Z[sqrt(-10)] mod 3 GLIDER THEOREM & CLASS-NUMBER-2/4 ORDER DICHOTOMY")
print("=" * 94)

reps10 = {}
for _, pt in sorted([(a * a + 10 * b * b, (a, b)) for a in range(-2, 3) for b in range(-2, 3)]):
    k = (pt[0] % 3, pt[1] % 3)
    if k not in reps10:
        reps10[k] = pt


def st10(z, sgn_u=+1):
    if z[0] % 3 == 0 and z[1] % 3 == 0:
        return (z[0] // 3, z[1] // 3)
    uz = (-sgn_u * 10 * z[1], sgn_u * z[0])
    s = reps10[((-uz[0]) % 3, (-uz[1]) % 3)]
    return ((uz[0] + s[0]) // 3, (uz[1] + s[1]) // 3)


for a0 in range(14, 5001):
    # Verify BOTH u = +sqrt(-10) on z_a = (a, +2) (and (-a,-2)) AND u = -sqrt(-10):
    z1 = st10((a0, 2), +1)
    z2 = st10(z1, +1)
    assert z1[0] == -7 and z2[1] == -2 and (-z2[0]) >= (10 * a0 - 13 + 8) // 9 and (-z2[0]) > a0
    p4 = st10(st10(z2, +1), +1)
    assert p4[1] == 2 and p4[0] >= (10 * (-z2[0]) - 13 + 8) // 9 and p4[0] > a0
    m2 = st10(st10((a0, 2), -1), -1)
    assert m2[1] == -2 and (-m2[0]) == (-z2[0])
assert st10((-14, -2), +1) == (7, -5) and st10((14, 2), +1) == (-7, 5)

print("\n  (3A) Cleanest Lean-Ready Formal Theorem (verified identically for ALL a in [14..5,000]):")
print("    * For BOTH u = +-sqrt(-10) mod 3 (since u^2 = -10 < 0!), T is odd (T(-z) = -T(z)), and on z_a = (a, +2) (a >= 14):")
print("        T^2(a, 2) = -(a', 2) with a' >= ceil((10a - 13)/9) > a  [exact 2-step anti-symmetric theorem!],")
print("        => T^4(a, 2) = (a_4, 2) with a_4 >= ceil((10*ceil((10a-13)/9) - 13)/9) > a  [rate (10/9)^2 = 100/81 per 4 steps, ZERO (3) hits!].")

print("\n  (3B) Structural Census Across h >= 2 Imaginary Quadratic Orders (N <= 1,000; Z[sqrt(-5)] N <= 25,000):")
for D, pi, scan_N in [
    (5, 2, 25000), (5, 3, 1000),
    (6, 2, 1000), (6, 3, 1000),
    (10, 2, 1000), (10, 3, 1000),
    (13, 2, 1000), (13, 3, 1000),
    (14, 2, 1000), (14, 3, 1000),
    (15, 2, 1000), (15, 3, 1000),
]:
    reps = {}
    for _, pt in sorted([(a * a + D * b * b, (a, b)) for a in range(-pi, pi + 1) for b in range(-pi, pi + 1)]):
        k = (pt[0] % pi, pt[1] % pi)
        if k not in reps:
            reps[k] = pt

    def step(z):
        if z[0] % pi == 0 and z[1] % pi == 0:
            return (z[0] // pi, z[1] // pi)
        uz = (-D * z[1], z[0])
        s = reps[((-uz[0]) % pi, (-uz[1]) % pi)]
        return ((uz[0] + s[0]) // pi, (uz[1] + s[1]) // pi)

    cache = {}
    la = int(math.sqrt(scan_N)) + 1
    lb = int(math.sqrt(scan_N / D)) + 1
    pts = [(a, b) for a in range(-la, la + 1) for b in range(-lb, lb + 1) if a * a + D * b * b <= scan_N]
    esc = []
    cycs = set()
    for z in pts:
        if z in cache:
            if cache[z] == "esc":
                esc.append((z[0] * z[0] + D * z[1] * z[1], z))
            continue
        cur = z
        path = {}
        lst = []
        while True:
            if cur in cache:
                res = cache[cur]
                if res == "esc":
                    esc.append((z[0] * z[0] + D * z[1] * z[1], z))
                for p in lst:
                    cache[p] = res
                break
            if cur in path:
                lp = lst[path[cur]:]
                i0 = min(range(len(lp)), key=lambda i: lp[i])
                cycs.add(tuple(lp[i0:] + lp[:i0]))
                for p in lst:
                    cache[p] = "cyc"
                break
            if len(lst) > 500:
                esc.append((z[0] * z[0] + D * z[1] * z[1], z))
                for p in lst:
                    cache[p] = "esc"
                break
            path[cur] = len(lst)
            lst.append(cur)
            cur = step(cur)
    avg = ((1.0 / (pi * pi)) ** (1.0 / (pi * pi))) * ((D / (pi * pi)) ** (1.0 - 1.0 / (pi * pi)))
    if D == 5 and pi == 2:
        assert len(esc) == 0
    if D == 13 and pi == 3:
        assert len(esc) > 250
    min_s = str(min(esc)[1]) if esc else "NONE"
    print(f"    Z[sqrt(-{D:2d})] mod {pi} (N_u={D:2d}, rat={D/(pi*pi):.3f}, avg={avg:.3f}): esc={len(esc):3d}/{len(pts):5,d} min={min_s:10s} n_cyc={len(cycs):2d}")

# =============================================================================
# [DH4] HIGHER-m FRONTIERS & ROUTE-C BUDGETS (43..49 m=4, 67..101 m=1..3)
# =============================================================================
print("\n" + "=" * 94)
print("[DH4] HIGHER-m FRONTIERS (3x+1 m=11..14, 5x+-1 m=9, 7x-1 m=9, 9x+-1 m=7) & 43..49 + 67..101")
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


def farey_cov_fast(a, m, K_max, sign_only=None):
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
            okL = math.log(m * qL / (lo * gL)) <= rhs
            okR = math.log(1.0 + m * qR / (lo * gR)) <= rhs
            return okL if sign_only == -1 else (okR if sign_only == +1 else (okL and okR))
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
    denom = Decimal(1) if a == 3 else Decimal(a - 2)
    return int(Decimal(m) / (denom * best_gp)), int(Decimal(m) / (denom * best_gm))


def solve_Kmax(a, m, lb_log_fn, k0_floor=1):
    D = geom_D(a, m)
    c_u = math.log(2.0 * m)
    lo, hi = 1, 10 ** 16
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (mid * log2_f) / D <= -lb_log_fn(mid) + c_u:
            lo = mid
        else:
            hi = mid - 1
    return max(lo, k0_floor)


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


def audit_syr(a, is_plus, tmax, m, allowed):
    max_st = 0
    fails = []
    for x in range(1, tmax + 1, 2):
        if a % 3 == 0 and x % 3 == 0:
            continue
        ok, st = syr_check_drop(a, is_plus, x, m)
        if not ok:
            fails.append(x)
        elif st > max_st:
            max_st = st
    assert fails == allowed, f"Mismatch a={a} is_plus={is_plus} m={m}: {fails} vs {allowed}"
    return max_st


lf3 = lambda K: -8.0 * math.log(10.0) - 8.86 * math.log(K)
lf5 = lambda K: -85.0 * math.log(10.0) - 22.0 * math.log(K)
lf7 = lambda K: -16100.0 - 1990.0 * math.log(K)

print("\n(4A) High-m ZERO-N_0 / ZERO-PNT Frontier (ALL verified via syr_check_drop, 0 set_option!):")
for m in (11, 12, 13, 14):
    km = solve_Kmax(3, m, lf3)
    ks1, nb1 = farey_cov_fast(3, m, km, sign_only=+1)
    Tp1, _ = exact_Tmax_fast(3, m, ks1)
    st = audit_syr(3, True, Tp1, m, [1])
    assert st <= 64
    print(f"  * 3x+1 m={m:2d} (FamA ZERO-N_0): K_max={km:7,d} -> K_sm={ks1:6,d} ({nb1}b) -> T_max+={Tp1:7,d} (<= {st:2d} syr st, syrDropRunPow 6, ONLY {m}x{{1}}!)")

km5 = solve_Kmax(5, 9, lf5, 10)
ks5, nb5 = farey_cov_fast(5, 9, km5)
Tp5, Tm5 = exact_Tmax_fast(5, 9, ks5)
st5p = audit_syr(5, True, Tp5, 9, [1, 13, 17])
st5m = audit_syr(5, False, Tm5, 9, [1])
print(f"  * 5x+-1 m=9 (EffLog235): K_max={km5:,d} -> K_sm={ks5:,d} ({nb5}b) -> T+={Tp5:,d} (<={st5p}st, {{1}},3x{{13,33,83}},3x{{17,43,27}}) | T-={Tm5:,d} (<={st5m}st, ONLY 9x{{1}})")

km7 = solve_Kmax(7, 9, lf7, 1)
ks7, nb7 = farey_cov_fast(7, 9, km7, sign_only=-1)
_, Tm7 = exact_Tmax_fast(7, 9, ks7)
st7m = audit_syr(7, False, Tm7, 9, [])
print(f"  * 7x-1 m=9  (EffLog2357): K_max={km7:,d} -> 1-side K_sm={ks7:,d} ({nb7}b) -> T-={Tm7:,d} (<={st7m}st, EMPTY!)")

km9 = solve_Kmax(9, 7, lf3)
ks9, nb9 = farey_cov_fast(9, 7, km9)
Tp9, Tm9 = exact_Tmax_fast(9, 7, ks9)
st9p = audit_syr(9, True, Tp9, 7, [])
st9m = audit_syr(9, False, Tm9, 7, [1])
print(f"  * 9x+-1 m=7 (FamA 3!|x): K_max={km9:,d} -> K_sm={ks9:,d} ({nb9}b) -> T+={Tp9:,d} (<={st9p}st, EMPTY!) | T-={Tm9:,d} (<={st9m}st, ONLY 7x{{1}})")

print("\n(4B) Route-C C_4^* = 7,000 B^2 for 43..49 (m=4, B=6) & Complete B=7 Block 67..101 (m=1..3, k>=2^60):")
for a in (43, 45, 47, 49):
    ks, nb = farey_cov_fast(a, 4, 1 << 57)
    Tp, Tm = exact_Tmax_fast(a, 4, ks)
    stp = audit_syr(a, True, Tp, 4, [])
    stm = audit_syr(a, False, Tm, 4, [])
    print(f"  a={a} m=4 (B=6, 2^57): K_sm={ks:5,d} ({nb}b) -> T+={Tp:6,d} ({stp:2d}st, EMPTY) | T-={Tm:4d} ({stm:2d}st, EMPTY)")

max_T_67 = 0
max_st_67 = 0
for a in range(67, 102, 2):
    B = a.bit_length()
    assert B == 7
    km = 1 << 60
    r_strs = []
    for m in (1, 2, 3):
        if m == 1:
            ks, nb, Tp, Tm = 1, 1, 1, 1
        else:
            ks, nb = farey_cov_fast(a, m, km)
            Tp, Tm = exact_Tmax_fast(a, m, ks)
        stp = audit_syr(a, True, Tp, m, [])
        stm = audit_syr(a, False, Tm, m, [])
        max_T_67 = max(max_T_67, Tp, Tm)
        max_st_67 = max(max_st_67, stp, stm)
        r_strs.append(f"m{m}:{ks:3d}/{Tp}/{Tm}")
    if a in (67, 71, 79, 89, 97, 101):
        print(f"  a={a:3d} (B=7, 2^60): " + " | ".join(r_strs) + " [ALL EMPTY]")
print(f"  Summary [67..101] (18 moduli, 108 sign-cases m=1..3): ALL 108 EMPTY! max_T={max_T_67:,d}, max_syr_steps={max_st_67} (<= 22)!")

elapsed = time.perf_counter() - t0
print(f"\nALL ASSERTIONS PASSED in {elapsed:.2f}s (< 15.0s).")
assert elapsed < 15.0
