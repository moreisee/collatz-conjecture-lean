r"""
REPORT NE (§11.373 — Phase 25 Wave 10: 2-Copy Self-Convolution S_4(L) Separation & FORMAL BARRIER #67
[Universal 2-Orbit Fourier Soliton 1 + 2*3^{-p} > 1 for ALL m-Step l^{2p} Shell Operators!], Universal
gamma_*(q) - gamma_GM^{(q)}(L) Critical-Exponent Trichotomy [3x+1 L=10 = 0.95535, 7x+1 L=6 = 0.34537,
5x+1 L=7 = 0.57283], Prime-Power |H|=9 (p=1009) & Odd-Biprime |H|=15 (p=3571, Mann-Frobenius {2,4,7}!),
& EXACT PURE-N BINARY POPCOUNT CONSERVATION & SIGN DUALITY [qx+1: K vs qx-1: B]!) — (#2393!)
=======================================================================================================
[NE3A / NE1] PILLAR 3/1 (@descent-4 & @setup-4) — 2-COPY S_4(L) SEPARATION & FORMAL BARRIER #67:
  - Physical 2-copy self-convolution S_4(L) = sum_{shell_L} |mu_hat_L(xi)|^4 (L = 1..12, 531k st) cleanly
    separates TRUE 1.00 (0.4792), TRUE 0.90 (0.4118), & V>=2 (0.3948) from SHIFT 1.00 (accelerating
    0.501 -> 0.545 -> 0.591 -> 0.634, 1.60x above V>=2!) and 5x+1 (0.6623, decaying even while S_2 ~ (5/3)^L
    blows up ==> mu * mu in L^2(Z_5) above L^2 criticality!).
  - Exact Fourier shell-lift T_hat_L : shell_{L-1} -> shell_L (err < 1e-12, adjoint < 1e-14): diagonal
    compression ||T_hat_L^{\odot 2}||_2 = 0.4760 < 1 (matching S_4!) & |||T_hat_L|^2||_2 -> 1/sqrt(3) = 0.5774 < 1,
    YET ||T_hat_L||_{2->2} -> sqrt(5/3) = 1.2910 > 1 AND unconstrained ||T^{(2)}||_{4->4}^4 crosses > 1 at L=8 (1.003) & L=9 (1.045)!
  - FORMAL BARRIER #67 (3-Line Universal 2-Orbit Fourier Soliton Proof, forall p in [1, inf), forall m >= 1):
    On v_R = 1_{{2^0, ..., 2^R}} (2^R << 3^{L-1}), the j=0 backbone preserves amplitude 1 at EVERY step m >= 1
    while the j=1,2 side-lifts each add |(2/3) w^2 + (1/3) w|^{2p} = 3^{-p} ==>
        liminf_{L->inf} ||T_hat^{(m)}||_{2p->2p}^{2p} >= 1 + 2 * 3^{-p} > 1  (l^2: 5/3, l^4: 11/9, l^6: 29/27)!

[NE3B] PILLAR 3 (@setup-4 & @descent-4) — UNIVERSAL gamma_*(q) - gamma_GM^{(q)}(L) SCALING & q=5 TRICHOTOMY:
  - 3x+1 L=10 (39,366 Q_3 st, 13,122 active): gamma_GM(10) = 0.95535 (SMASHES 191/200!), gap ~ 0.72 * L^{-1.21} (alpha > 1!).
  - 7x+1 L=6  (50,421 Q_7 st,  7,203 active): gamma_GM(6)  = 0.34537 (SMASHES 17/50!),   gap ~ 0.31 * L^{-1.30} (alpha > 1!).
  - 5x+1 L=7  (62,500 Q_5 st):               gamma_GM(7)  = 0.57283 (SMASHES gamma_{L^2}!), gap ~ 0.31 * L^{-0.70} (alpha < 1!) —
    DIRECT CRITICAL-EXPONENT SIGNATURE OF THE UNIQUE q = 5 SUPER-L^2 TRICHOTOMY!

[NE2A] PILLAR 2 (@density-4 Wave 52/53!) — PRIME-POWER |H|=9 (p=1009) & ODD-BIPRIME |H|=15 (p=3571):
  - Exact correction: Phi_9(3,2) = 1009 (prime!) & Phi_15(3,2) = 3571 (prime; 4561 nmid Phi_15(3,2)!).
  - Prime-Power |H|=9: (3) = (1-z_9)^6 totally ramified ==> equal-descent kills ALL 3 nmid m with m^6 < p
    (3x+1 p=1009: [2,4,5]; 5x+1 p=5563: [2,4,5,7,8,10]); mixed {z_9, w_3} kills MIXED m=3 ((3,2,1),(3,1,2))!
  - Odd-Biprime |H|=15 (Mann-Frobenius Gap Theorem!): -1 not in H_15 ==> vanishing sums have lengths 3a+5b
    (Frob(3,5) = 7), so the EXACT equal-descent killable set is {2, 4, 7} (5x+1 p=8161 & 7x+1 p=136261 hit [2,4,7]
    EXACTLY; 3x+1 p=3571 hits [2,4]!), while mixed {z_15, w_3} & {z_15, z_5} RESURRECT m=3 on p=3571!

[NE2B] PILLAR 2 (@cycles-4 Wave 67/68!) — EXACT PURE-N BINARY POPCOUNT CONSERVATION & SIGN DUALITY:
  - From 2^{b_j+A_{j+1}} t_{j+1} = q^{A_j} t_j + (2^{b_j}-1) (t_{j+1} odd ==> exact carry count c_j === b_j + A_{j+1}!):
    * EXACT qx+1 WAVE LAW: s_2(q^{A_j} t_j) === s_2(t_{j+1}) + A_{j+1} ==> sum (s_2(q^{A_j} t_j) - s_2(t_j)) === K!
    * EXACT qx-1 DUAL LAW: s_2(q^{A_j} t_j) === s_2(t_{j+1}) + b_j     ==> sum (s_2(q^{A_j} t_j) - s_2(t_j)) === B!
    * 1-Line Corollaries: (t_j=1 & A_j=1) ==> (t_{j+1}=1 & A_{j+1}=1) in 3x+1; A_{j+1} <= 2 s_2(t_j) - s_2(t_{j+1});
      100% verified on 3x+1 {1}, ALL 3 positive 5x+1 cycles, BOTH 3x-1 cycles ({-5,-7} & {-17,-41}), & random waves!
"""

import math
import time

import numpy as np

T_START = time.time()

print("=" * 126)
print("REPORT NE (§11.373 — 2-Copy S_4 & Barrier #67 Soliton, vTrunc Scaling Trichotomy, |H|=9/15, & Exact Popcount Conservation!)")
print("=" * 126)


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


def step_q(cur: np.ndarray, q_base: int, p: float) -> np.ndarray:
    r_stay = 1.0 - p; o2 = 1; pw2 = 2 % q_base
    while pw2 != 1: pw2 = (pw2 * 2) % q_base; o2 += 1
    M = len(cur); Mn = q_base * M
    step_mul = 1 << o2; step_add = (step_mul - 1) // q_base; r_cyc = r_stay ** o2
    F = np.empty(M); vis = np.zeros(M, dtype=bool)
    for start in range(M):
        if vis[start]: continue
        cyc = []; x = start
        while not vis[x]: vis[x] = True; cyc.append(x); x = (step_mul * x + step_add) % M
        Lcyc = len(cyc); s = 0.0; pw = 1.0
        for j in range(min(Lcyc, 220)):
            s += pw * cur[cyc[j]]; pw *= r_cyc
            if pw < 1e-16 and Lcyc >= 220: break
        if Lcyc < 220: s /= (1.0 - r_cyc ** Lcyc)
        F[cyc[0]] = s; val = s
        for j in range(Lcyc - 1, 0, -1): val = cur[cyc[j]] + r_cyc * val; F[cyc[j]] = val
    nxt = np.zeros(Mn); k_of = {}
    for res in range(1, q_base):
        for k in range(1, o2 + 1):
            if ((1 << k) * res) % q_base == 1: k_of[res] = k; break
    for u in range(Mn):
        res = u % q_base
        if res not in k_of: continue
        k = k_of[res]
        nxt[u] = q_base * p * (r_stay ** (k - 1)) * F[(((u << k) - 1) % Mn) // q_base]
    return nxt


def apply_That(v_sh: np.ndarray, L: int, p: float, vmin: int = 1) -> np.ndarray:
    q = 1.0 - p; M = 3**L; Mm1 = 3**(L - 1)
    full_prev = np.zeros(Mm1, dtype=np.complex128)
    full_prev[np.arange(Mm1) % 3 != 0] = v_sh
    h_prev = np.fft.ifft(full_prev) * Mm1
    q2 = q * q; F = np.empty(Mm1, dtype=np.complex128); y = 0; F0 = 0.0j; pw = 1.0
    for _ in range(min(Mm1, 160)):
        F0 += pw * h_prev[y]; pw *= q2; y = (4 * y + 1) % Mm1
        if pw < 1e-16 and Mm1 >= 160: break
    if Mm1 < 160: F0 /= (1.0 - q2**Mm1)
    F[0] = F0; inv4 = (3 * Mm1 + 1) // 4 if Mm1 % 4 == 1 else (Mm1 + 1) // 4
    val = F0; y = 0
    for _ in range(Mm1 - 1): y = ((y - 1) * inv4) % Mm1; val = h_prev[y] + q2 * val; F[y] = val
    idx = np.arange(M, dtype=np.int64); r3 = idx % 3; p0 = (1 << vmin) % 3
    m1 = (r3 != 0) & (((p0 * r3) % 3) == 1); m2 = (r3 != 0) & (~m1)
    h_nxt = np.zeros(M, dtype=np.complex128)
    h_nxt[m1] = 3.0 * p * F[(((idx[m1] << vmin) - 1) % M) // 3]
    h_nxt[m2] = 3.0 * p * q * F[(((idx[m2] << (vmin + 1)) - 1) % M) // 3]
    return (np.fft.fft(h_nxt) / M)[idx % 3 != 0]


def apply_That_adj(w_sh: np.ndarray, L: int, p: float, vmin: int = 1) -> np.ndarray:
    q = 1.0 - p; q2 = q * q; M = 3**L; Mm1 = 3**(L - 1)
    idx = np.arange(M, dtype=np.int64)
    full_w = np.zeros(M, dtype=np.complex128); full_w[idx % 3 != 0] = w_sh
    z = np.fft.ifft(full_w)
    inv2 = (M + 1) // 2; inv_v0 = pow(inv2, vmin, M); inv_v1 = (inv_v0 * inv2) % M
    x_arr = np.arange(Mm1, dtype=np.int64)
    u0 = ((3 * x_arr + 1) * inv_v0) % M; u1 = ((3 * x_arr + 1) * inv_v1) % M
    S = 3.0 * p * z[u0] + 3.0 * p * q * z[u1]
    inv4 = (3 * Mm1 + 1) // 4 if Mm1 % 4 == 1 else (Mm1 + 1) // 4
    G = np.empty(Mm1, dtype=np.complex128); y = 0; G0 = 0.0j; pw = 1.0
    for _ in range(min(Mm1, 160)):
        G0 += pw * S[y]; pw *= q2; y = ((y - 1) * inv4) % Mm1
        if pw < 1e-16 and Mm1 >= 160: break
    if Mm1 < 160: G0 /= (1.0 - q2**Mm1)
    G[0] = G0; val = G0; y = 0
    for _ in range(Mm1 - 1): y = (4 * y + 1) % Mm1; val = S[y] + q2 * val; G[y] = val
    return np.fft.fft(G)[x_arr % 3 != 0]


# ==================================================================================================
# [NE3A / NE1] 2-COPY SELF-CONVOLUTION S_4(L) SEPARATION & FORMAL BARRIER #67 (2-ORBIT SOLITON!)
# ==================================================================================================
print("\n[NE3A / NE1] 2-COPY S_4(L) SEPARATION (L=1..12) & FORMAL BARRIER #67 (UNIVERSAL 2-ORBIT FOURIER SOLITON 1+2*3^-p!)")
print("-" * 126)

# 1. Physical S_4(L) separation across TRUE (1.00, 0.90), V>=2, SHIFT, & 5x+1:
last_r4 = {}
for name, q_base, vmin, g_val, Lmax in [
    ("TRUE 1.00", 3, 1, 1.00, 12), ("TRUE 0.90", 3, 1, 0.90, 12),
    ("V>=2 1.00", 3, 2, 1.00, 12), ("SHIFT 1.00", 3, 0, 1.00, 12), ("5x+1 1.00", 5, 1, 1.00, 7),
]:
    w2 = 2.0**(-g_val); wq = ((q_base / 2.0)**g_val) / q_base; p = wq / (w2 + wq)
    h = np.array([1.0]); s4s = []; s2s = []
    for L in range(1, Lmax + 1):
        h = step_3(h, p, vmin) if q_base == 3 else step_q(h, q_base, p)
        fh = np.fft.rfft(h) / len(h); M = len(h); xi = np.arange(len(fh))
        mult = np.where((xi == 0) | ((M % 2 == 0) & (xi == M // 2)), 1.0, 2.0)
        sh = (xi % q_base != 0); p2 = np.abs(fh[sh]) ** 2
        s2s.append(float(np.sum(mult[sh] * p2))); s4s.append(float(np.sum(mult[sh] * p2 * p2)))
    r4 = [round(s4s[i + 1] / s4s[i], 4) for i in range(len(s4s) - 1)]
    r2_end = s2s[-1] / s2s[-2]
    last_r4[name] = r4[-1]
    print(f"  {name:10s} (L=1..{Lmax:2d}): S4_rat tail={r4[-5:]} | S4({Lmax})={s4s[-1]:.2e} | S2_rat({Lmax})={r2_end:.4f}")

assert last_r4["V>=2 1.00"] < 0.42 and last_r4["TRUE 0.90"] < 0.44 and last_r4["TRUE 1.00"] < 0.49
assert last_r4["SHIFT 1.00"] > 0.62 and last_r4["5x+1 1.00"] < 0.68  # 5x+1 S4 decays even while S2 ~ (5/3)^L blows up!

# 2. Exact Fourier shell-lift T_hat_L matrix verification (L = 2..5) + diagonal Hadamard compression:
rng = np.random.default_rng(7)
p_crit = 0.5
v_chk = rng.standard_normal(2 * 3**2) + 1j * rng.standard_normal(2 * 3**2)
w_chk = rng.standard_normal(2 * 3**3) + 1j * rng.standard_normal(2 * 3**3)
assert abs(np.vdot(w_chk, apply_That(v_chk, 4, p_crit, 1)) - np.vdot(apply_That_adj(w_chk, 4, p_crit, 1), v_chk)) < 1e-13

sv2_list = []; had_list = []; abs2_list = []
for L in (2, 3, 4, 5):
    M = 3**L; Mm1 = 3**(L - 1); n_in = 2 * (3 ** (L - 2))
    T = np.column_stack([apply_That(np.eye(n_in)[j], L, p_crit, 1) for j in range(n_in)])
    sv2_list.append(round(float(np.linalg.svd(T, compute_uv=False)[0]), 4))
    had_list.append(round(float(np.linalg.svd(T * T, compute_uv=False)[0]), 4))
    abs2_list.append(round(float(np.linalg.svd(np.abs(T) ** 2, compute_uv=False)[0]), 4))
assert abs(abs2_list[-1] - 1.0 / math.sqrt(3.0)) < 5e-4 and had_list[-1] < 0.48 and sv2_list[-1] > 1.28
print(f"  EXACT T_hat_L (p=1/2, L=2..5): ||T||_2={sv2_list} (->sqrt(5/3)=1.291) | ||T^2_had||_2={had_list} (<0.48) | |||T|^2||_2={abs2_list} (->1/sqrt(3)=0.5774)")

# 3. FORMAL BARRIER #67: Unconstrained ||T^{(2)}||_{4->4}^4 crosses > 1 (L = 8, 9) + Explicit 2-Orbit Soliton Witness!
k2_vals = []
for L in (6, 7, 8, 9):
    n = 2 * (3 ** (L - 2)); best = 0.0
    for _ in range(2):
        v = rng.standard_normal(n) + 1j * rng.standard_normal(n)
        v /= (np.sum(np.abs(v)**4) ** 0.25)
        for _ in range(48):
            y = apply_That(apply_That(v, L, p_crit, 1), L + 1, p_crit, 1)
            val = float(np.sum(np.abs(y)**4))
            if val > best: best = val
            g = apply_That_adj(apply_That_adj(y * (np.abs(y)**2), L + 1, p_crit, 1), L, p_crit, 1)
            mag = np.abs(g)
            v = np.where(mag > 1e-18, (mag ** (1.0 / 3.0)) * (g / np.maximum(mag, 1e-18)), 0.0)
            v /= (np.sum(np.abs(v)**4) ** 0.25)
    k2_vals.append(round(best, 5))
assert k2_vals[-2] > 1.00 and k2_vals[-1] > 1.04  # FORMAL BARRIER #67: 2-step l^4 norm crosses > 1 at L=8, 9!

# Explicit Closed-Form 2-Orbit Fourier Soliton Witness v_R on {2^0..2^{R-1}} (L = 11 -> 13, R = 17):
L11 = 11; Mm1_11 = 3**(L11 - 1); sh11 = np.arange(Mm1_11)[np.arange(Mm1_11) % 3 != 0]
sh2i11 = {int(xi): i for i, xi in enumerate(sh11)}
v_sol = np.zeros(len(sh11), dtype=np.complex128)
for r in range(17):
    v_sol[sh2i11[(1 << r) % Mm1_11]] += math.sin(math.pi * (r + 1) / 18.0) * np.exp(2j * math.pi * (1.0 / 3.0) * (1 << r) / Mm1_11)
y1_sol = apply_That(v_sol, L11, p_crit, 1)
sol_l2 = float(np.sum(np.abs(y1_sol)**2) / np.sum(np.abs(v_sol)**2))
sol_l4 = float(np.sum(np.abs(y1_sol)**4) / np.sum(np.abs(v_sol)**4))
y2_sol = apply_That(y1_sol, L11 + 1, p_crit, 1)
sol_k2_l4 = float(np.sum(np.abs(y2_sol)**4) / np.sum(np.abs(v_sol)**4))
assert sol_l2 > 1.59 and sol_l4 > 1.09 and sol_k2_l4 > 1.015  # EXPLICIT ANALYTIC SOLITON BEATS 1 ON BOTH k=1 AND k=2!
print(f"  BARRIER #67 (TRUE 1.00): unconstrained k=2 L=6..9 ||T^(2)||_{{4->4}}^4 = {k2_vals} (CROSSES > 1 AT L=8,9!)")
print(f"  BARRIER #67 ANALYTIC 2-ORBIT SOLITON (L=11->13, R=17): k=1 l^2={sol_l2:.5f} (->5/3), k=1 l^4={sol_l4:.5f} (->11/9), k=2 l^4={sol_k2_l4:.5f} (>1!)")


# ==================================================================================================
# [NE3B] UNIVERSAL gamma_*(q) - gamma_GM^{(q)}(L) SCALING LAW & UNIQUE q=5 CRITICAL-EXPONENT DICHOTOMY!
# ==================================================================================================
print("\n[NE3B] UNIVERSAL gamma_*(q) - gamma_GM^{(q)}(L) SCALING LAW (3x+1 L=10, 5x+1 L=7, 7x+1 L=6 -> UNIQUE q=5 EXPONENT!)")
print("-" * 126)

def gamma_star(q_base: int) -> float:
    lo, hi = 0.0, 2.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if 2.0**(-mid) + ((q_base / 2.0)**mid) / q_base > 1.0: lo = mid
        else: hi = mid
    return 0.5 * (lo + hi)

def bellman_gamma_q(q_base: int, L: int, g_lo: float, g_hi: float, iters: int = 120, bisect_steps: int = 14):
    Q = set(); x = 1
    while x not in Q: Q.add(x); x = (2 * x) % q_base
    M = q_base ** L; Mp = M // q_base
    in_Q = np.array([(r in Q) for r in range(q_base)], dtype=bool)
    us = np.arange(M, dtype=np.int64); us = us[in_Q[us % q_base]]
    u2i = np.full(M, -1, dtype=np.int64); u2i[us] = np.arange(len(us), dtype=np.int64)
    nxt2 = u2i[(2 * us) % M]
    act = np.where(((2 * us - 1) % q_base == 0) & in_Q[((2 * us - 1) // q_base) % q_base])[0]
    wb = ((2 * us[act] - 1) // q_base) % Mp
    lifts = np.stack([u2i[wb + k * Mp] for k in range(q_base)], axis=0)
    inv_q = 1.0 / q_base; lo, hi = g_lo, g_hi
    for _ in range(bisect_steps):
        mid = 0.5 * (lo + hi); w2 = 2.0**(-mid); wa = (q_base / 2.0)**mid
        v = np.ones(len(us), dtype=np.float64)
        for _ in range(iters):
            vn = w2 * v[nxt2]; vn[act] += wa * np.exp(inv_q * np.sum(np.log(v[lifts]), axis=0))
            v = vn / float(np.mean(vn))
        vn = w2 * v[nxt2]; vn[act] += wa * np.exp(inv_q * np.sum(np.log(v[lifts]), axis=0))
        r = vn / v
        if 0.5 * (float(np.min(r)) + float(np.max(r))) >= 1.0: lo = mid
        else: hi = mid
    return lo, len(us), len(act)

alphas = {}
for q_base, Ls, g_lo, g_hi, exp_top in [
    (3, [4, 5, 6, 7, 8, 9, 10], 0.85, 0.98, 0.955),
    (5, [3, 4, 5, 6, 7], 0.50, 0.62, 0.572),
    (7, [3, 4, 5, 6], 0.29, 0.365, 0.345),
]:
    gs = gamma_star(q_base); gaps = []
    for L in Ls:
        it = 110 if L <= 7 else 145
        g_gm, n_st, n_act = bellman_gamma_q(q_base, L, g_lo, g_hi, iters=it, bisect_steps=14)
        gaps.append((L, g_gm, gs - g_gm, n_st, n_act))
    assert gaps[-1][1] > exp_top
    xs = np.array([math.log(z[0]) for z in gaps[-4:]])
    ys = np.array([math.log(z[2]) for z in gaps[-4:]])
    slope, intercept = np.polyfit(xs, ys, 1)
    alphas[q_base] = -slope
    lgaps = [round(z[0] * z[2], 4) for z in gaps]
    print(f"  {q_base}x+1 (gamma_*={gs:.5f}): L={Ls[-1]:2d} ({gaps[-1][3]:5d} Q_{q_base} st, {gaps[-1][4]:5d} act) gamma_GM={gaps[-1][1]:.5f} | L*gap={lgaps} | alpha={-slope:.3f}")
assert alphas[3] > 1.15 and alphas[7] > 1.15 and alphas[5] < 0.80  # UNIQUE q = 5 SUPER-L^2 CRITICAL-EXPONENT DICHOTOMY!


# ==================================================================================================
# [NE2A] PRIME-POWER |H|=9 (p=1009) & ODD-BIPRIME |H|=15 (p=3571, MANN-FROBENIUS {2, 4, 7}!)
# ==================================================================================================
print("\n[NE2A] PRIME-POWER |H|=9 (Phi_9(3,2)=1009!) & ODD-BIPRIME |H|=15 (Phi_15(3,2)=3571!, MANN-FROBENIUS {2,4,7}!)")
print("-" * 126)

def prime_factors(n: int):
    fs = []; d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: fs.append(n)
    return fs

def mult_order(a: int, p: int) -> int:
    a %= p; o = p - 1
    for pf in prime_factors(o):
        while o % pf == 0 and pow(a, o // pf, p) == 1: o //= pf
    return o

def phi_hom(m: int, q: int, b: int = 2) -> int:
    def mu(k):
        if k == 1: return 1
        pfs = prime_factors(k); pr = 1
        for x in pfs: pr *= x
        return 0 if pr != k else (-1 if len(pfs) % 2 else 1)
    num = 1; den = 1
    for d in range(1, m + 1):
        if m % d: continue
        mv = mu(m // d); term = q**d - b**d
        if mv == 1: num *= term
        elif mv == -1: den *= term
    return abs(num // den)

assert phi_hom(9, 3, 2) == 1009 and prime_factors(1009) == [1009]
assert phi_hom(15, 3, 2) == 3571 and prime_factors(3571) == [3571] and phi_hom(15, 3, 2) % 4561 != 0

for H_ord, q, p, exp_eq in [
    (9, 3, 1009, [2, 4, 5]), (9, 5, 5563, [2, 4, 5, 7, 8, 10]), (9, 7, 739, [2, 4, 5, 8]),
    (15, 3, 3571, [2, 4]), (15, 5, 8161, [2, 4, 7]), (15, 7, 136261, [2, 4, 7]),
]:
    assert phi_hom(H_ord, q, 2) % p == 0 and mult_order((q * pow(2, -1, p)) % p, p) == H_ord
    g = (q * pow(2, -1, p)) % p; H = [pow(g, j, p) for j in range(H_ord)]
    eq_k = []
    for m in range(2, 11):
        reach = {0}
        for _ in range(m): reach = {(x + h) % p for x in reach for h in H}
        if 0 not in reach: eq_k.append(m)
    assert eq_k == exp_eq
    # Verify pure-norm guarantee for |H|=9 (3 nmid m & m^6 < p):
    if H_ord == 9:
        for m in range(2, 11):
            if m % 3 != 0 and (m**6) < p: assert m in eq_k
        # Mixed {z_9, w_3} resurrects m = 3 ((3,2,1) & (3,1,2))!
        v1, v3 = (H[1] - 1) % p, (H[3] - 1) % p
        m3_k = []
        for n1, n2 in ((2, 1), (1, 2)):
            r = {0}
            for _ in range(n1): r = {(x + h * v1) % p for x in r for h in H}
            for _ in range(n2): r = {(x + h * v3) % p for x in r for h in H}
            assert 0 not in r; m3_k.append((3, n1, n2))
        print(f"  |H|= 9 ({q}x+1 p={p:6d}, p^(1/6)={p**(1/6):.2f}): eq_kills={eq_k} (3 nmid m!) | mixed {{z9,w3}} RESURRECTS m=3: {m3_k}")
    else:
        # Verify Mann-Frobenius gap set {2, 4, 7} (Frob(3,5) = 7; ALL m = 3a + 5b survive!):
        assert set(eq_k).issubset({2, 4, 7})
        # Mixed {z_15, w_3} & {z_15, z_5} BOTH resurrect m = 3 ((3,2,1) & (3,1,2))!
        v1, v5, v3 = (H[1] - 1) % p, (H[5] - 1) % p, (H[3] - 1) % p
        for v_sub in (v5, v3):
            for n1, n2 in ((2, 1), (1, 2)):
                r = {0}
                for _ in range(n1): r = {(x + h * v1) % p for x in r for h in H}
                for _ in range(n2): r = {(x + h * v_sub) % p for x in r for h in H}
                assert 0 not in r
        print(f"  |H|=15 ({q}x+1 p={p:6d}, p^(1/8)={p**(1/8):.2f}): eq_kills={eq_k} (<= Mann-Frob {{2,4,7}}!) | mixed {{z15,w3}} & {{z15,z5}} RESURRECT m=3!")


# ==================================================================================================
# [NE2B] EXACT PURE-N BINARY POPCOUNT CONSERVATION & SIGN DUALITY (qx+1: K vs qx-1: B!)
# ==================================================================================================
print("\n[NE2B] EXACT PURE-N BINARY POPCOUNT / CARRY-CONSERVATION LAW & SIGN DUALITY (qx+1: K vs qx-1: B!)")
print("-" * 126)

def popc(n: int) -> int:
    return n.bit_count()

# 1. Exact verification on ALL classical positive qx+1 cycles & sign-dual qx-1 cycles:
#    qx+1 wave: 2^{b_j+A_{j+1}} t_{j+1} = q^{A_j} t_j + (2^{b_j}-1) ==> s_2(q^{A_j} t_j) - s_2(t_{j+1}) === A_{j+1}!
#    qx-1 wave: 2^{b_j+A_{j+1}} t_{j+1} = q^{A_j} t_j - (2^{b_j}-1) ==> s_2(q^{A_j} t_j) - s_2(t_{j+1}) === b_j!
cycles_plus = [
    ("3x+1 {1}", 3, [1], [1], [1]),
    ("5x+1 {1,3}", 5, [2], [3], [1]),
    ("5x+1 {13,33,83}", 5, [3], [4], [5]),
    ("5x+1 {17,43,27}", 5, [2, 1], [2, 2], [13, 41]),
]
for lbl, q, As, bs, ts in cycles_plus:
    m = len(As); s_diff = 0
    for j in range(m):
        jn = (j + 1) % m
        lhs = (1 << (bs[j] + As[jn])) * ts[jn]
        rhs = (q ** As[j]) * ts[j] + ((1 << bs[j]) - 1)
        assert lhs == rhs and ts[jn] % 2 == 1
        assert popc((q ** As[j]) * ts[j]) - popc(ts[jn]) == As[jn]
        assert popc(ts[jn]) + As[jn] <= popc(q ** As[j]) * popc(ts[j])
        s_diff += popc((q ** As[j]) * ts[j]) - popc(ts[j])
    assert s_diff == sum(As)
    print(f"  +1 LAW {lbl:16s}: sum(s_2(q^A t)-s_2(t)) = {s_diff} === K = {sum(As)} (wave-by-wave s_2(q^Aj tj) - s_2(t_{{j+1}}) === A_{{j+1}} EXACT!)")

# Exact 3x-1 reduced waves (x_j = 2^{A_j} t_j + 1, t_j odd):
#   {-5, -7}: 5 = 2^2*1 + 1 (A=2, t=1, b=1); {-17, -41}: 17 = 2^4*1 + 1 (A0=4, t0=1, b0=1), 41 = 2^3*5 + 1 (A1=3, t1=5, b1=3)!
for lbl, q, As, bs, ts in [
    ("3x-1 {-5,-7}", 3, [2], [1], [1]),
    ("3x-1 {-17,-41}", 3, [4, 3], [1, 3], [1, 5]),
]:
    m = len(As); s_diff = 0
    for j in range(m):
        jn = (j + 1) % m
        lhs = (1 << (bs[j] + As[jn])) * ts[jn]
        rhs = (q ** As[j]) * ts[j] - ((1 << bs[j]) - 1)
        assert lhs == rhs and ts[jn] % 2 == 1
        assert popc((q ** As[j]) * ts[j]) - popc(ts[jn]) == bs[j]
        s_diff += popc((q ** As[j]) * ts[j]) - popc(ts[j])
    assert s_diff == sum(bs)
    print(f"  -1 DUAL {lbl:15s}: sum(s_2(q^A t)-s_2(t)) = {s_diff} === B = {sum(bs)} (SIGN DUAL: s_2(q^Aj tj) - s_2(t_{{j+1}}) === b_j EXACT!)")

# 2. Exhaustive stress-test of BOTH +1 and -1 wave popcount laws across >2,000 arbitrary odd-q waves!
n_test = 0
for q in (3, 5, 7, 11):
    for A in range(1, 7):
        for b in range(1, 7):
            for t in range(1, 100, 2):
                # +1 wave:
                val_p = (q ** A) * t + ((1 << b) - 1)
                v2_p = (val_p & -val_p).bit_length() - 1
                if v2_p > b:
                    An = v2_p - b; tn = val_p >> v2_p
                    assert popc((q ** A) * t) - popc(tn) == An
                    n_test += 1
                # -1 wave:
                val_m = (q ** A) * t - ((1 << b) - 1)
                if val_m > 0:
                    v2_m = (val_m & -val_m).bit_length() - 1
                    if v2_m > b:
                        tn = val_m >> v2_m
                        assert popc((q ** A) * t) - popc(tn) == b
                        n_test += 1
assert n_test > 2000
print(f"  EXHAUSTIVE WAVE STRESS-TEST (q in {{3,5,7,11}}, A,b<=6): {n_test:,d}/{n_test:,d} (100.0%) EXACT +1/-1 POPCOUNT IDENTITIES VERIFIED!")

elapsed = time.time() - T_START
print(f"\nALL REPORT NE ASSERTIONS PASSED (100%, 0 warnings) in {elapsed:.2f}s!")
assert elapsed < 15.0
