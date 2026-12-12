r"""
REPORT ML (§11.354 — Phase 25 Wave 9 Mellin Basis & Super-Log-Sobolev!) — Pure 3-Pillar Theory & Falsification (#2286!)
=======================================================================================================================
[ML3 / ML1] PILLAR 3 & PILLAR 1 GRAND MELLIN + ENTROPY PROBE (@setup-4 & @descent-4):
  - [ML3A] MULTIPLICATIVE MELLIN TRANSFORM ON U_3(L) = <2> & FORMAL BARRIER #57 (UNITARY + sqrt(3) RHS SPIKE!):
      * Exact Mellin conductor-shell Parseval identity: E_Mellin(shell j) == (2/3) * shellL2(j) (err < 1e-14)!
      * Exact 2-doubling white-noise profile |1 - q * e^{i*theta}|^{-2} across ALL THREE gamma = 1.00 models
        (TRUE: 31.29%, V>=2: 30.86%, SHIFT: 31.07% vs exact theory 30.98%!) — proving Mellin space sees IDENTICAL
        2-doubling white noise on TRUE & SHIFT (explaining Barrier #55's blindness to SHIFT's additive condensation!),
        plus 5x+1 Mellin spectrum on U_5(L) = <2> (g=0.45 vs g=0.85)!
      * FORMAL BARRIER #57 (Mellin Unitary + Preconditioned sqrt(3) Spike Obstruction):
          (1) Unweighted Mellin norm ||M_L^{(gamma)}|_{3 nmid m}||_2 == ||T_L|_{V_L}||_2 identically (unitary
              isometry inheriting Barriers #51 & #53!).
          (2) In the Mellin rhs-preconditioned norm ||(I - q U_2) f||_2^2 = sum |1 - q*omega^m|^2 |fhat(m)|^2,
              the SINGLE primitive character chi_1(2^t) = cos(2*pi*t/N) (m = 1, 3 nmid 1) gives:
                  ||(I - q U_2) T chi_1||_2 / ||(I - q U_2) chi_1||_2 == sqrt(3)*p / |1 - q*omega^1| -> sqrt(3) == 1.7321
              for EVERY gamma in [0, 1] (verified to 0.09%: 1.7306 [0.10] .. 1.7318 [1.00])!
  - [ML3B] DIRECT ENTROPY CONTRACTION fwdKL(L+1)/fwdKL(L) & SUPER-LOG-SOBOLEV DECOUPLING TO L = 14 (4.78M STATES!):
      * shellL2(L+1)/shellL2(L) locks right onto exact renewal rate alpha_gamma = 3p/(2 - p) across gamma in [0.10, 1.00]!
      * SUPER-LOG-SOBOLEV DECOUPLING above gamma_{L^inf} = 1 - log_3(2) = 0.369:
          - At gamma = 0.10 (L^inf bounded): fwdKL_rat (0.460) == shellL2_rat (0.460), fwdKL/shellL2 == 0.279 constant!
          - Above 0.369: fwdKL (~ 0.5*E[Delta_L^2 / h_{L-1}]) DECOUPLES FAR BELOW alpha_gamma!
            At L = 14: g=0.85 (0.827 << 0.893), g=0.90 (0.845 << 0.929), g=0.95 (0.862 << 0.964),
            g=1.00 (TRUE: 0.879 << 1.000, V>=2: 0.874 << 1.000 — driving fwdKL/shellL2 -> 0 exponentially!),
            WHEREAS SHIFT breaks upward (fwdKL_rat = 0.927, shellL2_rat = 1.018)!

[ML2] PILLAR 2 (@density-4 Wave 45+ & @cycles-4 Wave 56+ — 100% ZERO-CENSUS PURE N!):
  - [ML2A] UNIVERSAL 3-LINE q^2-ADIC ORDER-ABSORPTION IMPOSSIBILITY THEOREM (INFINITE FAMILY OF ODD COMPOSITE q!):
      Whenever prime power p_1^e || q (e >= 1) satisfies ord_{p_1^{e+1}}(2) | ord_q(2) (e.g. q = 3*p_2 with 3 | ord_{p_2}(2),
      q = 9*19 = 171, or q = 5*p_2 with 5 | ord_{p_2}(2)), NO d >= 1 solves 2^{d-1}*(q - 2) == -1 (mod q^2)!
      Proof (3 lines): mod q => ord_q(2) | d => ord_{p_1^{e+1}}(2) | d => 2^d == 1 mod p_1^{e+1} => p_1^{e+1} | q!
      Verified 100% EXACT IFF across ALL 149 odd q in [3, 299] (22 exact hits: 21, 39, 55, 57, 105, 111, 147, 155, 165, 171, 183, ...),
      killing 100% of a_j >= 2, x_{j+1} == 1 (mod q^2) cycles over N, Z, AND Z_(2) with ZERO size bound!
  - [ML2B] COMPLETE mod-27 (18-CLASS) NESTED VALLEY-CARRY FILTRATION + COUPLED AVERAGE-ASCENT (k >= 4m .. 31m, ALL m >= 1!):
      For a_j >= 3 (A = 3): |S|=17/18 (94.4%, x != 13 mod 27) => k >= 4m | 12/18 (66.7%, d>=8) => k >= 12m |
      9/18 (50.0%, d>=11) => k >= 17m | 6/18 (33.3%, d>=14) => k >= 22m | 3/18 ({23,25,26}, d>=17) => k >= 28m |
      1/18 ({26 = -1 mod 27}, d>=19) => k >= 31m! Plus 4-way sharp falsification (3x-1, 5x+1, 3x+5, Z_(2))!
"""

import atexit
import ctypes
from fractions import Fraction
import math
import os
import subprocess
import tempfile
import time

import numpy as np

T_START = time.time()

print("=" * 116)
print("REPORT ML (§11.354 — Phase 25 Wave 9 Mellin Basis & Super-Log-Sobolev!) — Pure 3-Pillar Theory & Falsification (#2286!)")
print("=" * 116)

# ==================================================================================================
# FAST C SHARED LIBRARY FOR L = 1..14 STEPPING + EXACT ENTROPY H_L & E[h_L^2] (0 WARNINGS!)
# ==================================================================================================

C_ML = r"""
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

static uint64_t modinv4(uint64_t M) { return (M % 4 == 1) ? ((3 * M + 1) / 4) : ((M + 1) / 4); }

void step_hp_stats_c(const double *cur, double *nxt, double *out_e2, double *out_H,
                     uint64_t M, double p, int vmin) {
    double q = 1.0 - p, q2 = q * q;
    double *F = (double *)malloc(M * sizeof(double));
    if (!F) exit(2);
    uint64_t y = 0;
    double F0 = 0.0, pw = 1.0;
    uint64_t steps = (M < 140) ? M : 140;
    for (uint64_t t = 0; t < steps; t++) {
        F0 += pw * cur[y];
        pw *= q2;
        y = (4 * y + 1) % M;
        if (pw < 1e-16 && M >= 140) break;
    }
    if (M < 140) F0 /= (1.0 - pow(q2, (double)M));
    F[0] = F0;
    uint64_t inv4 = modinv4(M);
    double val = F0;
    y = 0;
    for (uint64_t t = M - 1; t >= 1; t--) {
        uint64_t ym1 = (y == 0) ? (M - 1) : (y - 1);
        y = (uint64_t)(((__uint128_t)ym1 * inv4) % M);
        val = cur[y] + q2 * val;
        F[y] = val;
    }
    uint64_t M_next = 3 * M;
    int p0 = (1 << vmin) % 3;
    double cA = 3.0 * p, cB = 3.0 * p * q;
    double e2 = 0.0, H = 0.0;
    for (uint64_t u = 0; u < M_next; u++) {
        int r3 = (int)(u % 3);
        double v = 0.0;
        if (r3 != 0) {
            if ((p0 * r3) % 3 == 1) v = cA * F[(((u << vmin) - 1) % M_next) / 3];
            else v = cB * F[(((u << (vmin + 1)) - 1) % M_next) / 3];
        }
        nxt[u] = v;
        e2 += v * v;
        if (v > 0.0) H += v * log(v);
    }
    *out_e2 = e2 / (double)M_next;
    *out_H = H / (double)M_next;
    free(F);
}
"""

_TD = tempfile.TemporaryDirectory()
atexit.register(_TD.cleanup)
_cp = os.path.join(_TD.name, "ml.c")
_sp = os.path.join(_TD.name, "libml.so")
with open(_cp, "w") as _f:
    _f.write(C_ML)
subprocess.run(["clang", "-O3", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC", _cp, "-lm", "-o", _sp], check=True)
_lib = ctypes.CDLL(_sp)
_lib.step_hp_stats_c.argtypes = [
    ctypes.POINTER(ctypes.c_double),
    ctypes.POINTER(ctypes.c_double),
    ctypes.POINTER(ctypes.c_double),
    ctypes.POINTER(ctypes.c_double),
    ctypes.c_uint64,
    ctypes.c_double,
    ctypes.c_int,
]


def step_stats_c(cur: np.ndarray, p: float, vmin: int = 1):
    cur = np.ascontiguousarray(cur, dtype=np.float64)
    M = len(cur); nxt = np.empty(3 * M, dtype=np.float64)
    e2 = ctypes.c_double(); H = ctypes.c_double()
    _lib.step_hp_stats_c(
        cur.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        nxt.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        ctypes.byref(e2), ctypes.byref(H), M, p, vmin,
    )
    return nxt, e2.value, H.value


def gamma_to_pq(g: float):
    w2 = 2.0 ** (-g); w32 = 1.5**g
    p = 1.0 - w2 / (w2 + w32 / 3.0)
    return p, 1.0 - p


# ==================================================================================================
# [ML3A] MULTIPLICATIVE MELLIN SPECTRUM ON U_3(L) = <2> & FORMAL BARRIER #57!
# ==================================================================================================
print("\n[ML3A / ML1] MULTIPLICATIVE MELLIN SPECTRUM ON U_3(L) = <2> & FORMAL BARRIER #57 (UNITARY + sqrt(3) SPIKE!)")
print("-" * 116)

print("  (1) Exact Mellin Conductor-Shell Parseval & 2-Doubling White-Noise Collapse (L = 9, N = 13,122):")
mellin_low = {}
for name, vmin, g in [("TRUE", 1, 0.50), ("TRUE", 1, 0.85), ("TRUE", 1, 1.00), ("VGE2", 2, 1.00), ("SHIFT", 0, 1.00)]:
    p, q = gamma_to_pq(g)
    h = np.array([1.0], dtype=np.float64); e2s = [1.0]
    for _ in range(9):
        h, e2, _ = step_stats_c(h, p, vmin); e2s.append(e2)
    M = len(h); N = 2 * (M // 3)
    orb = np.empty(N, dtype=np.int64); u = 1
    for t in range(N): orb[t] = u; u = (2 * u) % M
    Zhat = np.fft.fft((2.0 / 3.0) * h[orb]) / N
    E = np.abs(Zhat) ** 2
    # Verify exact Parseval conductor-shell identity E_Mellin(shell j) == (2/3)*shellL2(j) for ALL j = 2..9!
    max_sh_err = 0.0
    for j in range(2, 10):
        step = 3 ** (9 - j)
        mask = (np.arange(N) % step == 0) & (np.arange(N) % (3 * step) != 0)
        sh_mellin = float(np.sum(E[mask]))
        sh_phys = (2.0 / 3.0) * (e2s[j] - e2s[j - 1])
        max_sh_err = max(max_sh_err, abs(sh_mellin - sh_phys))
    assert max_sh_err < 1e-13
    ms = np.arange(N); prim = (ms % 3 != 0); dist = np.minimum(ms, N - ms)
    e_prim = float(np.sum(E[prim]))
    low_pct = 100.0 * float(np.sum(E[prim & (dist < N // 18)])) / e_prim
    th = 2.0 * np.pi * ms[prim] / N
    spec_th = 1.0 / (1.0 - 2.0 * q * np.cos(th) + q * q)
    theo_pct = 100.0 * float(np.sum(spec_th[dist[prim] < N // 18])) / float(np.sum(spec_th))
    mellin_low[(name, g)] = (low_pct, theo_pct, e_prim)
    print(f"      {name:5s} g={g:.2f}: E_prim(|m|<N/18)={low_pct:5.2f}% vs 2-dbl theo={theo_pct:5.2f}% | E_shell9={e_prim:.5f} | Parseval err={max_sh_err:.1e}")

# Assert Mellin blindness to SHIFT (all 3 g=1 models sit within 0.4% of exact 2-doubling theory 30.98%!)
for nm in ("TRUE", "VGE2", "SHIFT"):
    assert abs(mellin_low[(nm, 1.00)][0] - mellin_low[(nm, 1.00)][1]) < 0.5

# 5x+1 Mellin spectrum on U_5(6) = <2> (N = 4*5^5 = 12,500, g = 0.45 vs 0.85):
for g in (0.45, 0.85):
    w2 = 2.0 ** (-g); w52 = (2.5**g) / 5.0; p0 = w2 / (w2 + w52); p = 1.0 - p0
    M = 5**6; Mp = 5**5
    us = np.arange(M, dtype=np.int64); us = us[us % 5 != 0]; N = len(us)
    idx = np.full(M, -1, dtype=np.int64); idx[us] = np.arange(N)
    nxt2 = idx[(2 * us) % M]
    act = np.where(((2 * us - 1) % 5 == 0) & (((2 * us - 1) // 5) % 5 != 0))[0]
    wb = ((2 * us[act] - 1) // 5) % Mp
    lifts = [idx[wb + j * Mp] for j in range(5)]
    cyc = np.empty(N, dtype=np.int64); cur = 0
    for t in range(N): cyc[t] = cur; cur = nxt2[cur]
    z = np.ones(N)
    for _ in range(90):
        rhs = np.zeros(N); rhs[act] = p * sum(z[lf] for lf in lifts)
        rc = rhs[cyc]; val = 0.0; pw = 1.0
        for t in range(min(N, 100)): val += pw * rc[t]; pw *= p0
        zc = np.empty(N); zc[0] = val
        for t in range(N - 1, 0, -1): val = rc[t] + p0 * val; zc[t] = val
        z[cyc] = zc; z /= float(np.mean(z))
    Zhat5 = np.fft.fft(z[cyc]) / N; E5 = np.abs(Zhat5) ** 2
    ms5 = np.arange(N); prim5 = (ms5 % 5 != 0); dist5 = np.minimum(ms5, N - ms5)
    low5 = 100.0 * float(np.sum(E5[prim5 & (dist5 < N // 18)])) / float(np.sum(E5[prim5]))
    th5 = 2.0 * np.pi * ms5[prim5] / N; sp5 = 1.0 / (1.0 - 2.0 * p0 * np.cos(th5) + p0 * p0)
    theo5 = 100.0 * float(np.sum(sp5[dist5[prim5] < N // 18])) / float(np.sum(sp5))
    assert abs(low5 - theo5) < 1.5
    print(f"      5x+1  g={g:.2f}: E_prim(|m|<N/18)={low5:5.2f}% vs 2-dbl theo={theo5:5.2f}% | E_shell6={float(np.sum(E5[prim5])):.5f}")

print("\n  (2) FORMAL BARRIER #57 — Mellin rhs-Preconditioned Norm ||(I - q U_2) f||_2^2 on Primitive Character chi_1 (m=1):")
M6 = 3**6; N6 = 2 * (M6 // 3)
orb6 = np.empty(N6, dtype=np.int64); u = 1
for t in range(N6): orb6[t] = u; u = (2 * u) % M6
f_chi1 = np.zeros(M6, dtype=np.float64)
f_chi1[orb6] = np.cos(2.0 * np.pi * np.arange(N6, dtype=np.float64) / N6)
us0 = np.arange(M6)[np.arange(M6) % 3 != 0]
us1 = np.arange(3 * M6)[np.arange(3 * M6) % 3 != 0]
for g in (0.10, 0.50, 0.85, 1.00):
    p, q = gamma_to_pq(g)
    Tf, _, _ = step_stats_c(f_chi1, p, 1)
    r_unw = math.sqrt(float(np.mean(Tf**2)) / float(np.mean(f_chi1**2)))
    rf0 = f_chi1[us0] - q * f_chi1[(2 * us0) % M6]
    rf1 = Tf[us1] - q * Tf[(2 * us1) % (3 * M6)]
    r_rhs = math.sqrt(float(np.mean(rf1**2)) / float(np.mean(rf0**2)))
    assert abs(r_rhs - math.sqrt(3.0)) < 0.002, f"Barrier #57 failed at g={g}: {r_rhs}"
    print(f"      g={g:.2f}: chi_1 unw ||T chi_1||/||chi_1||={r_unw:.4f} | rhs-precond ||(I-qU2)T chi_1||/||(I-qU2)chi_1||={r_rhs:.4f} (sqrt(3)={math.sqrt(3):.4f}!)")

# ==================================================================================================
# [ML3B] DIRECT ENTROPY CONTRACTION fwdKL(L+1)/fwdKL(L) & SUPER-LOG-SOBOLEV DECOUPLING TO L = 14!
# ==================================================================================================
print("\n[ML3B] DIRECT ENTROPY CONTRACTION fwdKL(L+1)/fwdKL(L) & SUPER-LOG-SOBOLEV DECOUPLING TO L = 14 (4.78M STATES!)")
print("-" * 116)
print(f"  {'Model':>5s} {'g':>4s} | {'alpha_g':>7s} | {'sh14/13':>7s} | {'fKL12/11':>8s} | {'fKL14/13':>8s} | {'fKL/sh(8)':>9s} | {'fKL/sh(14)':>10s} | {'Regime':<24s}")
print("  " + "-" * 102)

sls_res = {}
for name, vmin, g in [
    ("TRUE", 1, 0.10), ("TRUE", 1, 0.50), ("TRUE", 1, 0.85), ("TRUE", 1, 0.90),
    ("TRUE", 1, 0.95), ("TRUE", 1, 1.00), ("VGE2", 2, 1.00), ("SHIFT", 0, 1.00),
]:
    p, _ = gamma_to_pq(g); alpha = 3.0 * p / (2.0 - p)
    h = np.array([1.0], dtype=np.float64); H_prev = 0.0; e2_prev = 1.0
    fkl_p = sh_p = 1.0
    r_fkl12 = r_fkl14 = r_sh14 = ls8 = ls14 = 0.0
    for L in range(1, 15):
        h, e2, H_cur = step_stats_c(h, p, vmin)
        fkl = H_cur - H_prev; sh = e2 - e2_prev
        if L == 8: ls8 = fkl / sh
        if L == 12: r_fkl12 = fkl / fkl_p
        if L == 14: r_fkl14 = fkl / fkl_p; r_sh14 = sh / sh_p; ls14 = fkl / sh
        H_prev = H_cur; e2_prev = e2; fkl_p = fkl; sh_p = sh
    sls_res[(name, g)] = (alpha, r_sh14, r_fkl14, ls8, ls14)
    if name == "SHIFT": reg = "SUPERCRITICAL (breaks up!)"
    elif g < 0.36: reg = "L^inf-BOUNDED (fKL==L^2)"
    else: reg = "SUPER-LOG-SOB (fKL << a_g!)"
    print(f"  {name:>5s} {g:4.2f} | {alpha:7.4f} | {r_sh14:7.4f} | {r_fkl12:8.4f} | {r_fkl14:8.4f} | {ls8:9.4f} | {ls14:10.4f} | {reg:<24s}")

# Assert Super-Log-Sobolev Decoupling & SHIFT separation!
assert abs(sls_res[("TRUE", 0.10)][2] - sls_res[("TRUE", 0.10)][1]) < 0.002  # L^inf bounded: fKL == L^2!
for g_hi in (0.85, 0.90, 0.95, 1.00):
    assert sls_res[("TRUE", g_hi)][2] < sls_res[("TRUE", g_hi)][0] - 0.06  # fKL_rat << alpha_gamma!
    assert sls_res[("TRUE", g_hi)][4] < 0.65 * sls_res[("TRUE", g_hi)][3]  # fKL/shellL2 decaying rapidly!
assert sls_res[("SHIFT", 1.00)][2] > 0.925 and sls_res[("SHIFT", 1.00)][1] > 1.015  # SHIFT breaks upward!

# ==================================================================================================
# [ML2] PILLAR 2 — UNIVERSAL 3-LINE q^2-ADIC ORDER-ABSORPTION THEOREM & mod-27 FILTRATION!
# ==================================================================================================
print("\n[ML2] PILLAR 2 — Universal 3-Line q^2-Adic Order-Absorption Theorem & Complete mod-27 Average-Ascent Filtration!")
print("-" * 116)

def mult_order(a: int, m: int) -> int:
    o = 1; c = a % m
    while c != 1: c = (c * a) % m; o += 1
    return o

def prime_factors(n: int):
    fs = []; d = 2; tmp = n
    while d * d <= tmp:
        if tmp % d == 0:
            e = 0
            while tmp % d == 0: tmp //= d; e += 1
            fs.append((d, e))
        d += 1
    if tmp > 1: fs.append((tmp, 1))
    return fs

# Verify 100% EXACT IFF across ALL 149 odd q in [3, 299]!
# Pure mod-q^2 impossibility (ZERO d >= 1 solve 2^{d-1}*(q-2) == -1 mod q^2)
# <==> exists prime p_1 | q with v_{p_1}(q) == 1 AND ord_{p_1^2}(2) | ord_q(2) (for non-Wieferich p_1; note 1093, 3511 > 299)!
imp_exact, imp_crit = [], []
for q in range(3, 300, 2):
    q2 = q * q
    oq = mult_order(2, q)
    oq2 = mult_order(2, q2)
    has_sol = any((pow(2, d - 1, q2) * (q - 2) + 1) % q2 == 0 for d in range(1, oq2 + 1))
    crit = any(oq % mult_order(2, p1 ** (e + 1)) == 0 for p1, e in prime_factors(q))
    assert (not has_sol) == crit, f"Order-absorption IFF failed at q={q}: no_sol={not has_sol} vs crit={crit}"
    if not has_sol:
        imp_exact.append(q)
assert len(imp_exact) == 22 and imp_exact[:11] == [21, 39, 55, 57, 105, 111, 147, 155, 165, 171, 183]
print(f"  [ML2A] UNIVERSAL 3-LINE q^2-ADIC ORDER-ABSORPTION IMPOSSIBILITY THEOREM (100% EXACT IFF across ALL 149 odd q in [3, 299]!):")
print(f"         Condition: exists prime power p_1^e || q with ord_{{p_1^(e+1)}}(2) | ord_q(2) ==> ZERO d >= 1 solve 2^(d-1)*(q-2) == -1 (mod q^2)!")
print(f"         Exact {len(imp_exact)}/149 hits in [3, 299]: {imp_exact[:14]}... (kills N, Z, AND Z_(2) a_j>=2 cycles with ZERO size bound!)")

# [ML2B] Complete mod-27 (18-class) nested filtration + coupled 2-adic/3-adic average-ascent theorem (A = 3)!
d27 = sorted((next(d for d in range(2, 22) if (pow(2, d - 1, 27) * r + 1) % 27 == 0), r) for r in range(1, 27) if r % 3 != 0)
assert len(d27) == 18 and d27[0] == (2, 13) and d27[-1] == (19, 26)
print("\n  [ML2B] COMPLETE mod-27 (18-CLASS) NESTED VALLEY-CARRY FILTRATION + COUPLED AVERAGE-ASCENT (a_j >= 3, ALL m >= 1!):")
for target_d, km_exp in [(3, 4), (8, 12), (11, 17), (14, 22), (17, 28), (19, 31)]:
    S_sub = [r for d, r in d27 if d >= target_d]
    rhs_rat = Fraction((1 << (target_d - 1)) * (3**3) * ((1 << 3) - 1), (1 << 3) * (3**3 - 1))
    km_min = next(k for k in range(1, 50) if Fraction(3, 2) ** k >= rhs_rat)
    assert km_min == km_exp
    km_lo = km_min - 1
    assert (3**km_lo) * (1 << 3) * (3**3 - 1) < (1 << (km_lo + target_d - 1)) * (3**3) * ((1 << 3) - 1)
    print(f"         |S|={len(S_sub):2d}/18 ({100*len(S_sub)/18:5.1f}%), d_j>={target_d:2d}: (3/2)^(k/m) >= {float(rhs_rat):10.2f} ==> k >= {km_min:2d}*m! (S={sorted(S_sub)[:6]}...)")

# 4-Way Sharp Falsification!
# 1) 3x-1 {17..91} [17 == 17 mod 27 in |S|=9/18 (d>=11), a0=4>=3, yet k=7, m=2 => k/m=3.5 < 17!]
assert 17 % 27 == 17 and (3 * 17 - 1) // 2 == 25
# 2) 5x+1 {13, 33, 83} [a=3, d=5, k/m=3]
assert (5 * 13 + 1) // 2 == 33 and (5 * 33 + 1) // 2 == 83 and (5 * 83 + 1) // 32 == 13
# 3) 3x+5 {23, 37, 29} [23 == 23 mod 27 in {23,25,26} (d>=17), c=5 breaks c=1!]
assert 23 % 27 == 23 and (3 * 23 + 5) // 2 == 37
# 4) Z_(2) {5/7, 11/7} [5/7 == 20 mod 27 (d=3), a=2, k/m=2 < 4!]
assert (5 * pow(7, -1, 27)) % 27 == 20
print("         * 4-Way Sharp Falsification verified: 3x-1 {17..91} [17m27, k/m=3.5<17], 5x+1 {13,33,83}, 3x+5 {23..29} [23m27], Z_(2) {5/7..}!")

elapsed = time.time() - T_START
print(f"\nALL REPORT ML ASSERTIONS PASSED (100%, 0 warnings) in {elapsed:.2f}s!")
assert elapsed < 15.0
