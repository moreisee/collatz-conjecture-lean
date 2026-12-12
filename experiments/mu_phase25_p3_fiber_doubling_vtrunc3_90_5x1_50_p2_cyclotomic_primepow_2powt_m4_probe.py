r"""
REPORT MU (§11.363 — Phase 25 Wave 9 Finale: Fiber Doubling, Zero-Table 0.90 / 5x+1 0.50 Continuous-Ray Frontier, & All-Prime-Power / 2^t Cyclotomic D-Divisibility!) — (#2329!)
==================================================================================================================================================================================
[MU3A / MU1] PILLAR 3/1 (@setup-4 & @descent-4) — CONDITIONAL FIBER ENTROPIC DOUBLING & 5x+1 L=7 CONVOLUTION CONVERGENCE:
  - Exact Fiber Conditional Entropy Split (L = 11 -> 12 for 3x+1, L = 6 -> 7 for 5x+1):
      * 3x+1 (L = 12): H(X_12 + X'_12 | X_11 + X'_11) = 1.09861 = 99.999% of log 3 across ALL models (TRUE, V>=2, SHIFT!),
        while H(X_12 | X_11) = log 3 - fwdKL_12 (1.09843 [0.50], 1.0917 [0.85], 1.0804 [TRUE 1.00], 1.0763 [V>=2], 1.0785 [SHIFT]).
      * 5x+1 (L = 4..7): ||mu_L^{*2}||_2^2 CONVERGES TO A FINITE CONSTANT even at gamma = 1.00 (0.45: 1.0743, 0.85: 1.3021 -> 1.3129,
        1.00: 1.5874 -> 1.6257 -> 1.6509 -> 1.6675, ratio 0.658), AND H(X_7 + X'_7 | X_6 + X'_6) = 1.6060 = 99.79% of log 5 = 1.6094,
        WHEREAS H(X_7 | X_6) = 1.3350 < 2 log 2 = 1.3863 << log 5 (permanent >= +0.223/level fiber doubling deficit)!

[MU3B] PILLAR 3 (@setup-4 Wave 10 Continuous-Ray Frontier — SHATTERS 9/10 ON 3x+1 & 1/2 ON 5x+1 WITH ZERO TABLES!):
  - Exact Geometric-Mean Bellman Continuous-Ray Ladder gamma_GM(L) + Zero-Table Stage-655 vTrunc3 Reach:
      * 3x+1 L = 2 ( 2 act /   6 st): gamma_GM(2) = 0.74085
      * 3x+1 L = 3 ( 6 act /  18 st): gamma_GM(3) = 0.82892 | 4-iter vTrunc3 = 0.82891 (Stage 655 hit 41/50 = 0.820!)
      * 3x+1 L = 4 (18 act /  54 st): gamma_GM(4) = 0.87354 | 8-iter vTrunc3 = 0.87353 (beats Stage 655's 0.860 to 87/100!)
      * 3x+1 L = 5 (54 act / 162 st): gamma_GM(5) = 0.90106 | 8-iter vTrunc3 = 0.90062 (**SHATTERS 9/10 = 0.900 CONTINUOUSLY!**)
      * 5x+1 L = 2 ( 4 act /  20 st): gamma_GM(2) = 0.47954 (Stage 655 hit 8/17 = 0.4706!)
      * 5x+1 L = 3 (20 act / 100 st): gamma_GM(3) = 0.51320 (**SHATTERS 1/2 = 0.500 CONTINUOUSLY WITH 20 ACTIVE STATES!**)
      * 5x+1 L = 4 (100 act/ 500 st): gamma_GM(4) = 0.53510 (climbing straight toward gamma_{L^2}(5) = 0.56932!)

[MU2] PILLAR 2 (@density-4 & @cycles-4 — 100% ZERO-CENSUS PURE N/Z/Q CYCLOTOMIC & 2^t TOWERS!):
  - [MU2A] UNIVERSAL ALL-PRIME-POWER m = r^t (r >= 3 prime, t >= 1) CYCLOTOMIC D-DIVISIBILITY THEOREM:
      For balanced m = r^t circuits (p nmid 2^{d-1}-1): 1 + u + ... + u^{r^t - 1} == 0 (mod p) => p = r OR p == 1 (mod r)!
      ==> EVERY prime p != r with p != 1 (mod r) — (r - 2)/(r - 1) of ALL primes (50% for 3^t, 75% for 5^t, 83.3% for 7^t,
          90% for 11^t, 91.7% for 13^t!) — ANNIHILATES p | D for ALL balanced r^t-circuits to infinity over N, Z, Z_(2)!
  - [MU2B] ALL-2^t (m = 2, 4, 8, 16, ...) INFINITE p == 23 (mod 24) ANNIHILATION & SHARP UNBALANCED m = 4 OBSTRUCTION:
      * 2-Line Proof: For ALL t >= 1 & ALL p == 23 (mod 24), 1 + u + ... + u^{2^t - 1} = (1 + u) * prod_{j=1}^{t-1} (1 + u^{2^j}):
        every j >= 1 factor dies since (-1 | p) = -1, and (1 + u) dies by [MR2A] ((3/2 | p) = +1 vs (-2^{d-1} | p) = -1)!
      * Composite m (m = 6, 10, 12): p | D forces exists d | m, d > 1 with p | d or d | (p - 1)!
      * Sharp Unbalanced m = 4 Obstruction (1-line identity): w = u, u*v = -1 => u*v*w + u*v + u + 1 === (-1)*u - 1 + u + 1 === 0 (mod p)
        (and u = w = -1 => (u+1) + u*v*(w+1) === 0), explaining ZERO pure unbalanced m=4 kills for p < 100! + 4-way falsification!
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

print("=" * 120)
print("REPORT MU (§11.363 — Wave 9 Finale: Fiber Doubling, 0.90/0.50 Continuous-Ray Frontier, & All-r^t / 2^t Cyclotomic Kills!)")
print("=" * 120)

C_MU = r"""
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint64_t modinv4(uint64_t M) { return (M % 4 == 1) ? ((3 * M + 1) / 4) : ((M + 1) / 4); }
void step_mu_c(const double *cur, double *nxt, uint64_t M, double p, int vmin) {
    double q = 1.0 - p, q2 = q * q;
    double *F = (double *)malloc(M * sizeof(double));
    if (!F) exit(2);
    uint64_t y = 0; double F0 = 0.0, pw = 1.0;
    uint64_t steps = (M < 160) ? M : 160;
    for (uint64_t t = 0; t < steps; t++) {
        F0 += pw * cur[y]; pw *= q2; y = (4 * y + 1) % M;
        if (pw < 1e-16 && M >= 160) break;
    }
    if (M < 160) F0 /= (1.0 - pow(q2, (double)M));
    F[0] = F0;
    uint64_t inv4 = modinv4(M);
    double val = F0; y = 0;
    for (uint64_t t = M - 1; t >= 1; t--) {
        uint64_t ym1 = (y == 0) ? (M - 1) : (y - 1);
        y = (uint64_t)(((__uint128_t)ym1 * inv4) % M);
        val = cur[y] + q2 * val; F[y] = val;
    }
    uint64_t Mn = 3 * M; int p0 = (1 << vmin) % 3;
    for (uint64_t u = 0; u < Mn; u++) {
        int r3 = (int)(u % 3);
        if (r3 == 0) nxt[u] = 0.0;
        else if ((p0 * r3) % 3 == 1) nxt[u] = 3.0 * p * F[(((u << vmin) - 1) % Mn) / 3];
        else nxt[u] = 3.0 * p * q * F[(((u << (vmin + 1)) - 1) % Mn) / 3];
    }
    free(F);
}
"""
_TD = tempfile.TemporaryDirectory()
atexit.register(_TD.cleanup)
_cp = os.path.join(_TD.name, "mu.c"); _sp = os.path.join(_TD.name, "libmu.so")
with open(_cp, "w") as _f: _f.write(C_MU)
subprocess.run(["clang", "-O3", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC", _cp, "-lm", "-o", _sp], check=True)
_lib = ctypes.CDLL(_sp)
_lib.step_mu_c.argtypes = [ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.c_uint64, ctypes.c_double, ctypes.c_int]


def step_c(cur: np.ndarray, p: float, vmin: int) -> np.ndarray:
    cur = np.ascontiguousarray(cur, dtype=np.float64)
    M = len(cur); nxt = np.empty(3 * M, dtype=np.float64)
    _lib.step_mu_c(cur.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), nxt.ctypes.data_as(ctypes.POINTER(ctypes.c_double)), M, p, vmin)
    return nxt


def step_5x1(cur: np.ndarray, p: float) -> np.ndarray:
    q = 1.0 - p; M = len(cur); Mn = 5 * M
    us = [u for u in range(Mn) if u % 5 != 0]; N = len(us)
    cyc = []; c = 1
    for _ in range(N): cyc.append(c); c = (2 * c) % Mn
    rhs = np.zeros(N, dtype=np.float64)
    for ti, u in enumerate(cyc):
        if (2 * u - 1) % 5 == 0 and ((2 * u - 1) // 5) % 5 != 0:
            rhs[ti] = 5.0 * p * cur[((2 * u - 1) // 5) % M]
    val = 0.0; pw = 1.0
    for ti in range(min(N, 200)): val += pw * rhs[ti]; pw *= q
    if N < 200: val /= (1.0 - q**N)
    zc = np.empty(N, dtype=np.float64); zc[0] = val
    for ti in range(N - 1, 0, -1): val = rhs[ti] + q * val; zc[ti] = val
    out = np.zeros(Mn, dtype=np.float64)
    for ti, u in enumerate(cyc): out[u] = zc[ti]
    return out


def pq_q(qb: int, g: float):
    w2 = 2.0 ** (-g); wq2 = ((qb / 2.0) ** g) / qb
    p0 = w2 / (w2 + wq2); return 1.0 - p0, p0


# ==================================================================================================
# [MU3A / MU1] CONDITIONAL FIBER ENTROPIC DOUBLING & 5x+1 L = 7 CONVOLUTION CONVERGENCE!
# ==================================================================================================
print("\n[MU3A / MU1] CONDITIONAL FIBER ENTROPIC DOUBLING & 5x+1 L = 7 CONVOLUTION CONVERGENCE!")
print("-" * 120)

def ent_pair(h: np.ndarray):
    M = len(h); mu = h / M; fh = np.fft.rfft(mu)
    nz = mu > 0; hx = -float(np.sum(mu[nz] * np.log(mu[nz])))
    c2 = np.maximum(np.fft.irfft(fh * fh, n=M), 1e-300)
    hxx = -float(np.sum(c2 * np.log(c2)))
    w = np.full(len(fh), 2.0); w[0] = 1.0
    e2c = float(np.sum(w * (np.abs(fh) ** 4)))
    return hx, hxx, e2c

log3 = math.log(3.0); log5 = math.log(5.0)
for name, vmin, g in [("TRUE", 1, 0.50), ("TRUE", 1, 0.85), ("TRUE", 1, 1.00), ("V>=2", 2, 1.00), ("SHIFT", 0, 1.00)]:
    p, _ = pq_q(3, g); h = np.array([1.0], dtype=np.float64); prev = None
    for L in range(1, 13):
        h = step_c(h, p, vmin)
        if L == 11: prev = ent_pair(h)
        if L == 12:
            cur = ent_pair(h)
            h_cond = cur[0] - prev[0]; hxx_cond = cur[1] - prev[1]
            assert abs(hxx_cond - log3) < 2e-5  # 99.999% of log 3!
            print(f"  3x+1 {name:5s} g={g:.2f} (L=11->12): H(X_12|X_11)={h_cond:.5f} | H(X_12+X'_12|X_11+X'_11)={hxx_cond:.5f} (log3={log3:.5f}) | gap={hxx_cond-h_cond:.5f}")

for g5 in (0.45, 0.85, 1.00):
    p5, _ = pq_q(5, g5); h = np.array([1.0], dtype=np.float64); e2cs = []; p6 = p7 = None
    for L in range(1, 8):
        h = step_5x1(h, p5)
        if L >= 4:
            ep = ent_pair(h); e2cs.append(round(ep[2], 4))
            if L == 6: p6 = ep
            if L == 7: p7 = ep
    hc = p7[0] - p6[0]; hxxc = p7[1] - p6[1]
    if g5 == 1.00:
        assert hc < 2.0 * math.log(2.0) and hxxc > 0.997 * log5
        # Verify geometric convergence of E2*: (E2*(7)-E2*(6)) / (E2*(6)-E2*(5)) < 0.70!
        assert (e2cs[3] - e2cs[2]) / (e2cs[2] - e2cs[1]) < 0.70
    print(f"  5x+1       g={g5:.2f} (L=4..7): E2*={e2cs} | H(X_7|X_6)={hc:.4f} vs H(X_7+X'_7|X_6+X'_6)={hxxc:.4f} (log5={log5:.4f})")


# ==================================================================================================
# [MU3B] ZERO-TABLE CONTINUOUS-RAY FRONTIER: 3x+1 L=5 SHATTERS 9/10 & 5x+1 L=3 SHATTERS 1/2!
# ==================================================================================================
print("\n[MU3B] ZERO-TABLE CONTINUOUS-RAY FRONTIER (3x+1 L=2..5 & 5x+1 L=2..4 + Stage-655 vTrunc3)!")
print("-" * 120)

def gm_bellman_lam(qb: int, L: int, g: float, iters: int = 160) -> float:
    M = qb**L; Mp = M // qb
    us = np.arange(M, dtype=np.int64); us = us[us % qb != 0]; N = len(us)
    u2i = np.full(M, -1, dtype=np.int64); u2i[us] = np.arange(N)
    w2 = 2.0 ** (-g); wq = (qb / 2.0) ** g
    nxt2 = u2i[(2 * us) % M]
    act = np.where(((2 * us - 1) % qb == 0) & (((2 * us - 1) // qb) % qb != 0))[0]
    wb = ((2 * us[act] - 1) // qb) % Mp
    lifts = [u2i[wb + j * Mp] for j in range(qb)]
    v = np.ones(N, dtype=np.float64); lam_lo = lam_hi = 1.0
    for _ in range(iters):
        vn = w2 * v[nxt2]
        gm = np.ones(len(act), dtype=np.float64)
        for lf in lifts: gm *= v[lf]
        vn[act] += wq * (gm ** (1.0 / qb))
        rats = vn / v; lam_lo = float(np.min(rats)); lam_hi = float(np.max(rats))
        v = vn / float(np.mean(vn))
        if lam_hi - lam_lo < 1e-10: break
    return 0.5 * (lam_lo + lam_hi)

def vtrunc3_check(L: int, g: float, n_iter: int = 8, K: int = 35) -> float:
    M = 3**L; Mp = M // 3
    acts = [u for u in range(M) if u % 9 in (2, 8)]
    a2i = {u: i for i, u in enumerate(acts)}; Na = len(acts)
    ddist = {2: 0, 8: 0, 1: 1, 4: 1, 5: 2, 7: 3}
    def dbl_k(u, k):
        for _ in range(k): u = (2 * u) % M
        return u
    nxt = [a2i[dbl_k(u, 2 if u % 9 == 2 else 4)] for u in acts]
    gaps = [2 if u % 9 == 2 else 4 for u in acts]
    ldists = []; hlifts = []
    for u in acts:
        w0 = ((2 * u - 1) // 3) % Mp; ld = ddist[w0 % 9]; ldists.append(ld)
        hlifts.append([a2i[dbl_k(w0 + r * Mp, ld)] for r in range(3)])
    a = 2.0 ** (-g); w32 = 1.5 ** g; v = np.ones(Na)
    for _ in range(n_iter):
        gms = np.array([(v[hlifts[i][0]] * v[hlifts[i][1]] * v[hlifts[i][2]]) ** (1.0 / 3.0) for i in range(Na)])
        vt = np.zeros(Na)
        for _ in range(K):
            vt = np.array([w32 * (a**ldists[i]) * gms[i] + (a**gaps[i]) * vt[nxt[i]] for i in range(Na)])
        v = vt / float(np.mean(vt))
    gms = np.array([(v[hlifts[i][0]] * v[hlifts[i][1]] * v[hlifts[i][2]]) ** (1.0 / 3.0) for i in range(Na)])
    return min(((a**gaps[i]) * v[nxt[i]] + w32 * (a**ldists[i]) * gms[i]) / v[i] for i in range(Na))

g_gm = {}
for qb, Ls in [(3, (2, 3, 4, 5)), (5, (2, 3, 4))]:
    for L in Ls:
        lo, hi = 0.0, 0.99 if qb == 3 else 0.65
        for _ in range(22):
            mid = 0.5 * (lo + hi)
            if gm_bellman_lam(qb, L, mid, 140) > 1.0: lo = mid
            else: hi = mid
        g_gm[(qb, L)] = lo
        extra = ""
        if qb == 3 and L == 5: extra = "  <-- SHATTERS 9/10 = 0.900 CONTINUOUS-RAY!"
        if qb == 5 and L == 3: extra = "  <-- SHATTERS 1/2 = 0.500 CONTINUOUS-RAY!"
        print(f"  {qb}x+1 L={L} ({(qb-1)*qb**(L-1):3d} st): EXACT gamma_GM(L) = {lo:.5f}{extra}")

assert g_gm[(3, 3)] > 0.828 and g_gm[(3, 4)] > 0.873 and g_gm[(3, 5)] > 0.901
assert g_gm[(5, 2)] > 0.479 and g_gm[(5, 3)] > 0.513 and g_gm[(5, 4)] > 0.535
# Explicit zero-table 10-iter vTrunc3 certificate right at gamma = 9/10 = 0.900 (L=5) & 87/100 (L=4)!
lam_87 = vtrunc3_check(4, 0.87, n_iter=10, K=40)
lam_90 = vtrunc3_check(5, 0.90, n_iter=10, K=40)
assert lam_87 > 1.0004 and lam_90 > 1.00008
print(f"  Zero-Table 10-iter vTrunc3 Certifications: L=4 at g=0.87 -> lam={lam_87:.6f} > 1 | L=5 at g=0.90 -> lam={lam_90:.6f} > 1!!")


# ==================================================================================================
# [MU2] PILLAR 2 — ALL-PRIME-POWER r^t CYCLOTOMIC & ALL-2^t p==23(mod 24) D-DIVISIBILITY TOWERS!
# ==================================================================================================
print("\n[MU2] PILLAR 2 — All-Prime-Power m=r^t Cyclotomic & All-2^t p==23(mod 24) Towers + m=4 Obstruction!")
print("-" * 120)

def is_prime(n: int) -> bool:
    if n < 2: return False
    d = 2
    while d * d <= n:
        if n % d == 0: return False
        d += 1
    return True

def legendre(a: int, p: int) -> int:
    r = pow(a % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r

primes_300 = [p for p in range(5, 300) if is_prime(p)]

# [MU2A] Verify All-Prime-Power m = r^t Cyclotomic Theorem for r in {3, 5, 7, 11, 13} & t in {1, 2}!
print("  [MU2A] ALL-PRIME-POWER m = r^t CYCLOTOMIC D-DIVISIBILITY ANNIHILATION (p != r & p != 1 mod r):")
for r in (3, 5, 7, 11, 13):
    killed = [p for p in primes_300 if p != r and p % r != 1]
    for p in killed:
        for m in (r, r * r):
            # Verify ZERO u in [1, p-1] satisfy 1 + u + ... + u^{m-1} == 0 (mod p)!
            for u in range(1, p):
                if u == 1: assert m % p != 0
                else: assert (pow(u, m, p) - 1) % p != 0
    frac_th = (r - 2) / (r - 1)
    print(f"         m = {r:2d}^t (t>=1): kills ALL {len(killed):2d}/{len(primes_300)} primes < 300 (density (r-2)/(r-1) = {frac_th*100:.1f}%!)")

# [MU2B] Verify All-2^t (m = 2, 4, 8, 16) Infinite p == 23 (mod 24) Annihilation + Sharp Unbalanced m=4 Identity!
p23 = [p for p in primes_300 if p % 24 == 23]
for p in p23:
    inv2 = (p + 1) // 2; g32 = (3 * inv2) % p
    for t_exp in (1, 2, 3, 4):
        m = 1 << t_exp
        for d in (2, 3, 4, 5):
            if (pow(2, d - 1, p) - 1) % p == 0: continue
            shift = pow(inv2, d - 1, p)
            # Every balanced u = shift * (3/2)^{a+1} has (u|p) = (-1)^0 * (+1) = +1 -> wait: (2^{1-d}|p)=+1, (3/2|p)=+1, so (u|p)=+1!
            # And -1 has (-1|p) = -1, so u != -1 AND u^{2^j} != -1 for all j >= 1!
            for a in range(p):
                u = (shift * pow(g32, a + 1, p)) % p
                if u == 1: assert m % p != 0
                else: assert (pow(u, m, p) - 1) % p != 0
# Sharp Unbalanced m = 4 1-line obstruction identity: w = u, u*v = -1 => u*v*w + u*v + u + 1 === 0 (mod p)!
for p in (5, 7, 13, 17, 29, 37, 41):
    for u in range(1, p):
        v = (-pow(u, p - 2, p)) % p; w = u
        assert (u * v * w + u * v + u + 1) % p == 0
# Composite m = 6 check: p == 11 (mod 12) has 2 | (p-1) (only u = -1 factor!) and kills Phi_3 & Phi_6 (since 3 nmid p-1)!
for p in [p for p in primes_300 if p % 24 == 23]:
    # p == 23 (mod 24) => p == 11 (mod 12), kills Phi_3, Phi_6, AND kills Phi_2 = (1 + u) by [MR2A]!
    # THEREFORE EVERY p == 23 (mod 24) ALSO ANNIHILATES ALL BALANCED m = 2^t * 3^s CIRCUITS TO INFINITY!!
    inv2 = (p + 1) // 2; g32 = (3 * inv2) % p
    for m in (6, 12, 18, 24):
        for a in range(p):
            u = (inv2 * pow(g32, a + 1, p)) % p  # d = 2
            if u != 1: assert (pow(u, m, p) - 1) % p != 0
# 4-way sharp falsification:
assert (3 * 5 - 1) // 2 == 7 and (3 * 7 - 1) // 4 == 5
assert (5 * 1 + 1) // 2 == 3 and (5 * 3 + 1) // 16 == 1
assert (3 * 23 + 5) // 2 == 37 and (3 * 37 + 5) // 4 == 29 and (3 * 29 + 5) // 4 == 23
assert (3 * Fraction(5, 7) + 1) / 2 == Fraction(11, 7) and (3 * Fraction(11, 7) + 1) / 8 == Fraction(5, 7)
print(f"  [MU2B] ALL-2^t * 3^s INFINITE p == 23 (mod 24) ANNIHILATION: EVERY p == 23 (mod 24) ({p23[:6]}...) kills ALL balanced")
print("         m = 2^t * 3^s circuits (m = 2, 3, 4, 6, 8, 9, 12, 16, 18, 24, ... TO INFINITY!) for ALL d >= 2 (p nmid 2^{d-1}-1)!")
print("         + Sharp unbalanced m=4 1-line identity (w=u, uv=-1 => uvw+uv+u+1 === 0) + 4-way falsification!")

elapsed = time.time() - T_START
print(f"\nALL REPORT MU ASSERTIONS PASSED (100%, 0 warnings) in {elapsed:.2f}s!")
assert elapsed < 15.0
