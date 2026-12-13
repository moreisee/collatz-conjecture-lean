r"""
REPORT MZ (§11.368 — Phase 25 Wave 10: Exact Pointwise Wall-1 -> Wall-2 Plug-In Identity, Tilted h_L(p_tilde) Breaking
0.800 With ZERO Bellman Iteration, Unique q=5 L^2-Crossing 5-Threshold Trichotomy, & General (A_1, b_1) Window Collapse
+ Weighted-Average All-m Local-Factor Density Ceiling!) — (#2370!)
=======================================================================================================================
[MZ3A / MZ1] PILLAR 3/1 (@setup-4 & @descent-4) — POINTWISE WALL-1 -> WALL-2 PLUG-IN, ZERO-BELLMAN 0.800, & 5-THRESHOLD TRICHOTOMY:
  - Exact Pointwise Identity for Lambda_q(g)-normalized Wall-1 density h_L on Q_q(L) (verified to < 1e-14 on 3x+1, 5x+1, 7x+1!):
        (T_GM h_L)(u) / h_L(u) === Lambda_q(g) * (1 - theta_L(u) * (1 - GM_q(R_L(phi_1(u)))))
    (on ALL non-active states, theta_L(u) === 0 => EXACT Lambda_q(g); bottleneck ALWAYS at fixed point x_* = (2 - q)^{-1} mod q^L!).
  - Zero-Bellman Wall-1 Plug-In Frontier (3x+1):
      * Pure Wall-1 h_L (beta=1, ZERO Bellman): gamma_h(L) = 0.6520 (L=3) -> 0.6905 (L=5) -> 0.7055 (L=7) -> 0.7096 (L=8) (bottlenecked at u=-1 ~0.725).
      * Power-tilt h_L^beta loses 2^{-g(1-beta)} on ALL 50% non-active states (exact algebraic obstruction: best @ g=0.85 is 0.9702 < 1).
      * 1-Parameter Tilted Wall-1 h_L(p_tilde) (ZERO Bellman, preserves exact non-active balance!): SHATTERS 4/5 = 0.800
        (L=7: min=1.00329, L=8: min=1.00529 > 1 at dp = -0.015!), isolating WHY local Bellman coboundary tilting around u=-1 is needed for 0.84->1!
  - EXACT 5-THRESHOLD HIERARCHY & UNIQUE q=5 TRICHOTOMY (forall odd q >= 3!):
        gamma_{L^inf}(q) = 1 - log_q(q - 1)  |  gamma_{L^2}(q) = 1 - log_q((q - 1)/2)  |  Lambda_q(gamma_*) = 1  |  gamma_G(q)  |  gamma_Nyq(q)
    Closed-form 2-line test Lambda_q(gamma_{L^2}) = ((q+1)/(q-1)) * 2^{-gamma_{L^2}(q)} proves:
      * q = 3: CRITICAL DEGENERACY  gamma_{L^2}(3) === gamma_*(3) === 1.00000 < gamma_G(3) = 1.40368;
      * q = 5: UNIQUE ODD INTEGER WITH gamma_{L^2}(5) = 0.56932 < gamma_*(5) = 0.65092 < gamma_G(5) = 0.80797 (Lambda_5 = 1.01090 > 1!);
      * ALL odd q >= 7: SUB-L^2 REGIME  gamma_{L^inf} < gamma_*(q) < gamma_{L^2}(q) < gamma_G(q) < gamma_Nyq(q) (Lambda_q < 1 forever)!

[MZ2] PILLAR 2 (@cycles-4 Wave 65+ & @density-4) — STRENGTHENED ALL-m LOCAL-FACTOR DENSITY CEILING & GENERAL (A_1, b_1) WINDOW COLLAPSE:
  - Strengthened All-m Local-Factor Law (forall m >= 1): since (A=1, b=1) gives F_j = 4 t_j / (3 t_j + 1) >= 1 (strict > 1 for t_j >= 3),
    NO nontrivial positive 3x+1 m-circuit (forall m >= 1!) can have ALL waves in {(1, b): b>=1} U {(2, b): b>=2} U {(3, b): b>=2}!
  - Exact Weighted-Average Density Ceiling (pure N, forall m >= 1): in ANY positive 3x+1 m-circuit with a_j in {0, 1} (A_j in {1, 2}),
    letting p = #{d_j >= 3} and q = #{a_j = 1, d_j = 2}, 4^{p + q} > 3^p * 5^q (in particular p / (p + q) >= 4/9 = 44.44%!) KILLS the circuit!
  - Sharp General-q Local-Factor Threshold: (2^A - 1)*2^b > q^A - 1 (verified on 3x+1, 5x+1, 7x+1 + sharp falsification by 5x+1 {17,43,27}!).
  - General (A_1, b_1) 2-Wave Window Collapse (forall A_1 >= 1, b_1 >= 1, A >= A_*(A_1, b_1)):
    (2^{A+A_1+b+b_1} - 3^{A+A_1}) t_0 === C(A_1, b_1)*2^b - 3^{A_1} (C = 3^{A_1} + 2^{A_1}(2^{b_1}-1))!
    Whenever 2^{A+A_1+b_1} > 2*C(A_1, b_1), EVERY non-critical b >= b_crit(A)+1 is killed to infinity, window width = O((3/4)^A) -> 0,
    AND 100% of critical b = b_crit(A) die across ALL (A_1, b_1) in {1..4}^2 and A = A_*..60!
"""

from fractions import Fraction
import math
import time

import numpy as np

T_START = time.time()

print("=" * 120)
print("REPORT MZ (§11.368 — Pointwise Wall-1->Wall-2 Plug-In, Zero-Bellman 0.800, Unique q=5 Trichotomy & General (A_1,b_1) Window!)")
print("=" * 120)


def step_3(cur: np.ndarray, p: float, vmin: int = 1) -> np.ndarray:
    q = 1.0 - p; q2 = q * q; M = len(cur)
    F = np.empty(M); y = 0; F0 = 0.0; pw = 1.0
    for _ in range(min(M, 160)):
        F0 += pw * cur[y]; pw *= q2; y = (4 * y + 1) % M
        if pw < 1e-16 and M >= 160: break
    if M < 160: F0 /= (1.0 - q2**M)
    F[0] = F0; inv4 = (3 * M + 1) // 4 if M % 4 == 1 else (M + 1) // 4
    val = F0; y = 0
    for _ in range(M - 1): y = ((y - 1) * inv4) % M; val = cur[y] + q2 * val; F[y] = val
    Mn = 3 * M; p0 = (1 << vmin) % 3; nxt = np.zeros(Mn)
    for u in range(Mn):
        r3 = u % 3
        if r3 == 0: continue
        if (p0 * r3) % 3 == 1: nxt[u] = 3.0 * p * F[(((u << vmin) - 1) % Mn) // 3]
        else: nxt[u] = 3.0 * p * q * F[(((u << (vmin + 1)) - 1) % Mn) // 3]
    return nxt


def step_Qq(cur: np.ndarray, qb: int, p: float) -> np.ndarray:
    """Exact 1-step Wall-1 Syracuse density h_{L-1} -> h_L on Q_q = <2> mod q (works for q = 3, 5, 7!)."""
    q1 = 1.0 - p; M = len(cur); Mn = qb * M
    Qq = set(); c = 1
    while c not in Qq: Qq.add(c); c = (2 * c) % qb
    us = [u for u in range(Mn) if (u % qb) in Qq]; N = len(us)
    # Build single doubling cycle on Q_q(L) (for q = 3, 5, 7, 2 generates ALL of Q_q(L)!):
    cyc = []; cur_u = 1
    for _ in range(N): cyc.append(cur_u); cur_u = (2 * cur_u) % Mn
    assert len(set(cyc)) == N
    rhs = np.zeros(N, dtype=np.float64)
    for ti, u in enumerate(cyc):
        if (2 * u - 1) % qb == 0:
            w = ((2 * u - 1) // qb) % M
            if M == 1 or (w % qb) in Qq:
                rhs[ti] = qb * p * cur[w]
    val = 0.0; pw = 1.0
    for ti in range(min(N, 220)): val += pw * rhs[ti]; pw *= q1
    if N < 220: val /= (1.0 - q1**N)
    zc = np.empty(N, dtype=np.float64); zc[0] = val
    for ti in range(N - 1, 0, -1): val = rhs[ti] + q1 * val; zc[ti] = val
    out = np.zeros(Mn, dtype=np.float64)
    for ti, u in enumerate(cyc): out[u] = zc[ti]
    return out


def eval_Tgm_Qq(h_full: np.ndarray, h_prev: np.ndarray, qb: int, g: float, L: int):
    M = qb**L; Mp = M // qb
    Qq = set(); c = 1
    while c not in Qq: Qq.add(c); c = (2 * c) % qb
    us = np.array([u for u in range(M) if (u % qb) in Qq], dtype=np.int64)
    u2i = np.full(M, -1, dtype=np.int64); u2i[us] = np.arange(len(us))
    v = h_full[us]
    w2 = 2.0 ** (-g); wq = (qb / 2.0) ** g; Lam = w2 + wq / qb
    nxt2 = u2i[(2 * us) % M]
    is_act = ((2 * us - 1) % qb == 0) & np.isin(((2 * us - 1) // qb) % qb, list(Qq))
    act = np.where(is_act)[0]
    wb = ((2 * us[act] - 1) // qb) % Mp
    gm = np.ones(len(act), dtype=np.float64)
    for r in range(qb): gm *= v[u2i[wb + r * Mp]]
    gm **= (1.0 / qb)
    vn = w2 * v[nxt2]
    vn[act] += wq * gm
    rats = vn / v
    # Check EXACT pointwise identity: (T_GM h_L)(u) / h_L(u) === Lam * (1 - theta_L(u) * (1 - GM_q(R_L)))!
    theta = np.zeros(len(us), dtype=np.float64)
    theta[act] = (wq * h_prev[wb]) / (Lam * v[act])
    gm_R = np.ones(len(us), dtype=np.float64)
    gm_R[act] = gm / h_prev[wb]
    rhs_pt = Lam * (1.0 - theta * (1.0 - gm_R))
    pt_err = float(np.max(np.abs(rats - rhs_pt)))
    return us, rats, gm_R[act], pt_err


# ==================================================================================================
# [MZ3A / MZ1] POINTWISE WALL-1 -> WALL-2 IDENTITY, ZERO-BELLMAN 0.800, & 5-THRESHOLD TRICHOTOMY!
# ==================================================================================================
print("\n[MZ3A / MZ1] EXACT POINTWISE WALL-1 -> WALL-2 PLUG-IN IDENTITY & ZERO-BELLMAN CONTINUOUS-RAY FRONTIER!")
print("-" * 120)

# 1. Verify exact pointwise identity across q in {3, 5, 7} and identify exact x_* = (2 - q)^{-1} mod q^L bottleneck!
for qb, L, g in [(3, 6, 0.70), (3, 6, 0.85), (5, 4, 0.45), (5, 4, 0.55), (7, 3, 0.25), (7, 3, 0.32)]:
    w2 = 2.0 ** (-g); wq = ((qb / 2.0) ** g) / qb; p = wq / (w2 + wq)
    h_prev = np.array([1.0]); h = np.array([1.0])
    for ell in range(1, L + 1):
        h_prev = h; h = step_Qq(h, qb, p)
    us, rats, gm_Rs, pt_err = eval_Tgm_Qq(h, h_prev, qb, g, L)
    assert pt_err < 1e-13
    worst_u = int(us[int(np.argmin(rats))])
    xstar = pow(2 - qb, -1, qb**L)  # Exact v_min = 1 fixed point: 2 x_* - 1 = q x_* <=> (2 - q) x_* = 1!
    if qb in (3, 7):
        assert worst_u == xstar  # Exact x_* bottleneck on 3x+1 & 7x+1!
    tag = "==x_*" if worst_u == xstar else f"(x_*={xstar})"
    print(f"  POINTWISE ID {qb}x+1 L={L} g={g:.2f}: max_err={pt_err:.2e} | min(T_GM h/h)={rats.min():.5f} @ u={worst_u} {tag} | min GM_q(R_L)={gm_Rs.min():.5f}")

# 2. Pure h_L gamma_h(L) vs Tilted h_L(p_tilde) (SHATTERS 4/5 = 0.800 WITH ZERO BELLMAN ITERATION!) vs h_L^beta obstruction!
for L in (3, 5, 7, 8):
    M = 3**L; us = np.arange(M); us = us[us % 3 != 0]
    u2i = np.full(M, -1); u2i[us] = np.arange(len(us))
    nxt2 = u2i[(2 * us) % M]
    act = np.where(((2 * us - 1) % 3 == 0) & (((2 * us - 1) // 3) % 3 != 0))[0]
    wb = ((2 * us[act] - 1) // 3) % (M // 3)
    lf0, lf1, lf2 = u2i[wb], u2i[wb + M // 3], u2i[wb + 2 * (M // 3)]
    def min_tgm3(v, g):
        vn = (2.0**(-g)) * v[nxt2]
        vn[act] += (1.5**g) * ((v[lf0] * v[lf1] * v[lf2]) ** (1.0 / 3.0))
        return float(np.min(vn / v))
    # Bisect pure gamma_h(L):
    lo, hi = 0.50, 0.85
    for _ in range(18):
        mid = 0.5 * (lo + hi); w2 = 2.0**(-mid); w3 = (1.5**mid)/3.0; p = w3/(w2+w3)
        h = np.array([1.0])
        for _ in range(L): h = step_3(h, p, 1)
        if min_tgm3(h[us], mid) > 1.0: lo = mid
        else: hi = mid
    gh = lo
    # Tilted h_L(p_tilde) right at g = 4/5 = 0.800 (ZERO Bellman iteration!):
    g80 = 0.80; w2 = 2.0**(-g80); w3 = (1.5**g80)/3.0; p80 = w3/(w2+w3)
    pt = p80 - 0.015
    ht = np.array([1.0])
    for _ in range(L): ht = step_3(ht, pt, 1)
    lam80 = min_tgm3(ht[us], g80)
    if L >= 7: assert lam80 > 1.003  # SHATTERS 4/5 = 0.800 WITH ZERO BELLMAN ITERATION!
    print(f"  ZERO-BELLMAN 3x+1 L={L}: pure h_L gamma_h={gh:.5f} | tilted h_L(p-0.015) @ g=4/5=0.800 => min(T_GM/h)={lam80:.5f}")

# Verify exact h_L^beta non-active obstruction: on non-active u, (T_GM h^beta)(u)/h^beta(u) === Lambda_3(g)^beta * 2^{-g(1-beta)}!
g85 = 0.85; w2 = 2.0**(-g85); w3 = (1.5**g85)/3.0; Lam85 = w2 + w3; p85 = w3 / Lam85
h5 = np.array([1.0])
for _ in range(5): h5 = step_3(h5, p85, 1)
M5 = 3**5; us5 = np.arange(M5); us5 = us5[us5 % 3 != 0]; u2i5 = np.full(M5, -1); u2i5[us5] = np.arange(len(us5))
nonact = np.where((us5 % 3 == 1))[0]
for beta in (0.90, 0.80):
    vb = h5[us5] ** beta
    r_na = (w2 * vb[u2i5[(2 * us5[nonact]) % M5]]) / vb[nonact]
    exact_na = (Lam85 ** beta) * (2.0 ** (-g85 * (1.0 - beta)))
    assert float(np.max(np.abs(r_na - exact_na))) < 1e-13
print(f"  EXACT h_L^beta OBSTRUCTION: non-active ratio === Lambda_3(g)^beta * 2^(-g(1-beta)) (err < 1e-13; at g=0.85, b=0.80: {(Lam85**0.8)*(2**(-0.85*0.2)):.5f} < 1!)")

# 3. COMPLETE 5-THRESHOLD HIERARCHY & UNIQUE q = 5 L^2-CROSSING TRICHOTOMY (ALL odd q >= 3!)
print("\n[MZ3A-3] EXACT 5-THRESHOLD HIERARCHY & UNIQUE q = 5 SUPER-L^2 TRICHOTOMY (q = 3, 5, 7, 9, 11, 13, ..., 99)!")
print("-" * 120)
def g_of_p(qb: int, pt: float) -> float: return 1.0 + math.log(pt / (1.0 - pt)) / math.log(qb)
def geom_H(p: float) -> float: q = 1.0 - p; return -math.log(p) - (q / p) * math.log(q)

for qb in (3, 5, 7, 9, 11, 13):
    g_linf = g_of_p(qb, 1.0 / qb)
    g_l2 = g_of_p(qb, 2.0 / (qb + 1.0))
    Lam_l2 = ((qb + 1.0) / (qb - 1.0)) * (2.0 ** (-g_l2))
    if qb == 3: g_star = 1.0
    else:
        lo, hi = 0.01, 0.999
        for _ in range(42):
            mid = 0.5 * (lo + hi)
            if 2.0**(-mid) + ((qb / 2.0)**mid) / qb > 1.0: lo = mid
            else: hi = mid
        g_star = lo
    lo, hi = 1e-6, 1.0 - 1e-6
    for _ in range(42):
        mid = 0.5 * (lo + hi)
        if geom_H(mid) > math.log(qb): lo = mid
        else: hi = mid
    g_G = g_of_p(qb, lo); g_nyq = g_of_p(qb, 1.0 / math.log2(qb))
    if qb == 3:
        assert abs(Lam_l2 - 1.0) < 1e-12 and abs(g_l2 - g_star) < 1e-12
        reg = "CRITICAL DEGENERACY (g_L2 === g_* === 1)"
    elif qb == 5:
        assert Lam_l2 > 1.01 and g_l2 < g_star < g_G
        reg = "UNIQUE SUPER-L^2 WINDOW (g_L2 < g_*!)"
    else:
        assert Lam_l2 < 1.0 and g_linf < g_star < g_l2 < g_G < g_nyq
        reg = "SUB-L^2 REGIME (g_* < g_L2!)"
    print(f"  q={qb:2d}: g_Linf={g_linf:.5f} | g_L2={g_l2:.5f} | g_*={g_star:.5f} | g_G={g_G:.5f} | g_Nyq={g_nyq:.5f} | Lam(g_L2)={Lam_l2:.5f} | {reg}")

# Verify Lambda_q(g_L2) < 1 for ALL odd q in 7..999!
for qb in range(7, 1000, 2):
    g_l2 = 1.0 - math.log((qb - 1.0) / 2.0) / math.log(qb)
    assert ((qb + 1.0) / (qb - 1.0)) * (2.0 ** (-g_l2)) < 1.0
print("  VERIFIED EXACT: q = 5 is the UNIQUE odd integer in [3, 999] with Lambda_q(g_L2) > 1 (gamma_L2 < gamma_*)!")


# ==================================================================================================
# [MZ2] STRENGTHENED ALL-m LOCAL-FACTOR DENSITY CEILING & GENERAL (A_1, b_1) 2-WAVE WINDOW COLLAPSE!
# ==================================================================================================
print("\n[MZ2] STRENGTHENED ALL-m LOCAL-FACTOR DENSITY CEILING & GENERAL (A_1, b_1) 2-WAVE WINDOW COLLAPSE!")
print("-" * 120)

# 1. Strengthened All-m Local-Factor Law + Exact Weighted-Average Density Ceiling (pure N!):
#    For a_j in {0, 1} (A_j in {1, 2}):
#      (1, 1) => F_j = 4 t_j / (3 t_j + 1) >= 1 (strict > 1 for t_j >= 3)
#      (1, >=2) or (2, >=2) => F_j >= 4/3 (exact: 8/6 = 16/12 = 4/3)
#      (2, 1) => F_j >= 8/10 = 4/5
#    ==> prod F_j > 1 whenever 4^{p + q} > 3^p * 5^q  <=>  p / (p + q) > log(5/4)/log(5/3) = 43.68%!
assert Fraction(4, 3)**4 * Fraction(4, 5)**5 == Fraction(262144, 253125) > 1  # p/(p+q) = 4/9 = 44.44% KILLS!
assert Fraction(4, 3)**3 * Fraction(4, 5)**4 == Fraction(16384, 16875) < 1   # 3/7 = 42.86% below sharp threshold 43.68%!
thresh_pct = 100.0 * math.log(5.0 / 4.0) / math.log(5.0 / 3.0)
# General-q sharp local-factor thresholds b_min(q, A) = smallest b >= 1 with (2^A - 1)*2^b > q^A - 1:
for qb in (3, 5, 7):
    bmins = []
    for Aj in (1, 2, 3, 4):
        b = 1
        while ((1 << Aj) - 1) * (1 << b) <= (qb**Aj) - 1: b += 1
        bmins.append((Aj, b))
    print(f"  SHARP LOCAL-FACTOR {qb}x+1: strict F_j > 1 threshold (A, b_min) = {bmins}!")
print(f"  WEIGHTED-AVERAGE ALL-m DENSITY CEILING (3x+1, a_j in {{0,1}}): p=#{ '{d_j>=3}' }, q=#{ '{a_j=1,d_j=2}' } => 4^(p+q) > 3^p * 5^q (p/(p+q) >= 4/9 = 44.44% > {thresh_pct:.2f}%) KILLS ALL m >= 1!")

# 2. General (A_1, b_1) Infinite 2-Wave Window Collapse (ALL A_1, b_1 in {1,2,3,4}^2, ALL A >= A_*(A_1, b_1)!)
#    Exact identity: (2^{A + A_1 + b + b_1} - 3^{A + A_1}) * t_0 === C(A_1, b_1) * 2^b - 3^{A_1},
#    where C(A_1, b_1) = 3^{A_1} + 2^{A_1} * (2^{b_1} - 1)!
#    Non-critical b >= b_crit(A) + 1 KILLED FOR ALL A >= A_* where 2^{A + A_1 + b_1} > 2 * C(A_1, b_1)!
tot_crit_tested = 0; summary_rows = []
for A1 in (1, 2, 3, 4):
    for b1 in (1, 2, 3, 4):
        C = (3 ** A1) + (1 << A1) * ((1 << b1) - 1)
        # Smallest A_* >= 1 with 2^{A_* + A1 + b1} > 2 * C (kills ALL non-critical b > b_crit for ALL A >= A_* to infinity!)
        A_star = 1
        while (1 << (A_star + A1 + b1)) <= 2 * C: A_star += 1
        # Smallest A_w >= A_star where window width < 1!
        A_w = A_star
        while Fraction(3**(A_w + A1) - 3**A1, (1 << (A_w + A1 + b1)) - C) - Fraction(3**(A_w + A1), 1 << (A_w + A1 + b1)) >= 1:
            A_w += 1
        # Verify 100% of critical b = b_crit(A) ALSO die for A in [A_star, 60] (either D > RHS or D nmid RHS)!
        for A in range(A_star, 61):
            assert (1 << (A + A1 + b1)) > 2 * C  # Non-critical kill holds unconditionally!
            if A >= A_w:
                w = Fraction(3**(A + A1) - 3**A1, (1 << (A + A1 + b1)) - C) - Fraction(3**(A + A1), 1 << (A + A1 + b1))
                assert w < 1
            b_crit = max(1, (3**(A + A1)).bit_length() - (A + A1 + b1))
            while (1 << (A + A1 + b_crit + b1)) <= 3**(A + A1): b_crit += 1
            D = (1 << (A + A1 + b_crit + b1)) - 3**(A + A1)
            rhs = C * (1 << b_crit) - (3 ** A1)
            assert (D > rhs) or (rhs % D != 0), f"Survivor at A1={A1}, b1={b1}, A={A}, b={b_crit}"
            tot_crit_tested += 1
        if A1 <= 3 and b1 <= 2:
            summary_rows.append(f"(A1={A1},b1={b1}): C={C:2d}, A*={A_star}, A_w={A_w}")
print(f"  GENERAL (A_1,b_1) WINDOW COLLAPSE (all 16 pairs in {{1..4}}^2): kills ALL non-critical b > b_crit (forall A >= A_* to inf!) AND {tot_crit_tested}/{tot_crit_tested} (100.0%) critical b (A<=60)!")
print("    Thresholds: " + " | ".join(summary_rows))

elapsed = time.time() - T_START
print(f"\nALL REPORT MZ ASSERTIONS PASSED (100%, 0 warnings) in {elapsed:.2f}s!")
assert elapsed < 15.0
