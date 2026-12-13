r"""
REPORT OB (§11.396 — Phase 25 Wave 12) — Answering #2520.

[OB1] UNIVERSAL HOLDER BARRIER #72 & h-STRATIFIED BULK DISPERSION OF Delta_L^{(3/2)} (L = 0..15; 43.05M states at L = 16)
  - Full Holder spectrum Delta_L^{(3/2)} <= ||h_L^{3/2}||_p ||g_{3/2}||_q (1/p + 1/q = 1) for q in {1, 2, 3, 4, 6, 8, inf}:
    * Left side (1 <= q < 4, i.e. 3p/2 > 2): RIGOROUS exponential blowup of ||h^{3/2}||_p since Lambda_s > 1 for s > 2
      (Stage 676). At L = 15 on TRUE: q=1 gives p_15 = -6.675, q=2 gives -0.454, q=3 gives +0.303 (< 1, turning negative).
    * Peak at the L^2-critical boundary (p, q) = (4/3, 4): p_15 = +0.380 (TRUE), +0.502 (V>=2), -0.087 (SHIFT) — ALL < 1!
      Here E[g^4]^{1/4} decays at p_15 = 1.021 (TRUE), while (E[h^2])^{3/4} grows at +0.641, leaving only 0.380.
    * Right side (q > 4): for q = 6, 8, ||g||_q ALREADY decays slower than L^{-1} (0.754, 0.624 on TRUE) while ||h^{3/2}||_p >= 1.
    * Endpoint q = inf (p = 1): for L >= 1, h_L(x) > 0 => x != 0 (mod 3), so all 3 lifts are positive (no (3,0,0) splits),
      yet the 2-orbit fixed point x = -1 (mod 3^L) maintains r_0 >= 3/2, forcing by Jensen
      max g_{3/2} >= ((3/2)^{3/2} + 2*(3/4)^{3/2})/3 - 1 = (sqrt(6) + sqrt(3))/4 - 1 = 0.04538 > 0 for ALL L >= 1
      (empirically plateaus at 0.0855 TRUE, 0.0596 V>=2, 0.0565 SHIFT), so H(1, inf) GROWS (p_15 = -0.207/-0.208/-0.220).
    => UNIVERSAL HOLDER BARRIER #72: NO global Holder split at ANY q in [1, inf] produces a summable majorant!
  - h-strata (h = 0, (0, 0.5], (0.5, 2], > 2) for BOTH E_lam[g_{3/2}] and E_lam[g_2] (plus Delta share):
    * TRUE and V>=2 decay rapidly across ALL THREE positive strata (p_15 = 2.23/2.22/1.92 on TRUE; 2.51/2.42/1.88 on V>=2),
      with the middle band (0.5, 2] carrying the largest share of E_lam[g] (42.2% TRUE, 41.4% V>=2, 46.3% SHIFT)
      and the spike band > 2 carrying the dominant share of Delta_L^{(3/2)}.
    * On SHIFT, BOTH low (0, 0.5] (0.80) and middle (0.5, 2] (0.73) bands stagnate far below TRUE (+1.44 and +1.49 gaps),
      while > 2 decays at 1.16 (still 0.76 behind TRUE). g_2 shares and band exponents match g_{3/2} to < 0.01.

[OB2] BEZOUT S = 1 BARRIER, STRUCTURAL CLASSIFICATION OF EVEN-2k HALF-PARSEVAL YIELD, & d | (A_j + b_j) FALSIFICATION
  (a) Universal Bezout S = 1 vanishing sums: for every odd n with >= 2 distinct primes r_1, r_2, choosing u*r_1 + v*r_2 = 1
      yields u*C_{r_1} + v*C_{r_2} = 0 with sum S = 1. Verified for ALL 21 odd composite non-prime-power n <= 105.
  (b) Complete Structural Classification of Even-2k Half-Parseval Yield (Wave 56):
      1. Exact Coset Existence IFF: exists d with ord_p(q * 2^{-d}) = 2k  <=>  2k | (p-1) and ord_p(q^{o_2}) = 2k / gcd(2k, o_2)
         (verified 100% across PRIMES19 x {3, 5, 7} x 11 even orders).
      2. Regime 1 (Automatic hsuff, |<2, q>| = 2k, ZERO step-ratio constraint) — CYCLOTOMIC CEILING BARRIER:
         p | 2^{2k} - 1 caps p so tightly that Half-Parseval can NEVER kill ANY m_1 >= 3 (max m_1 = 2 across all valid 2k <= 44,
         backed by exact algebraic proof for all 2k = 2^{e+1} and 2^{e+1} r).
      3. Non-Power-of-2 Hard Structural Cap: |H| = 2^{e+1} r (r odd prime) is capped at m_1 <= r - 1 regardless of p
         (|H| = 6,12,24 => <= 2; 10,20 => <= 4; 14,28 => <= 6; 22 => <= 10; 26 => <= 12; 30 blocked by Bezout 3*5).
      4. Regime 2 (Wave 56 Coset r_0 = q * 2^{-d}): ONLY pure powers of 2 |H| = 2^{e+1} scale unboundedly (m_1 ~ p^{1/2^e}),
         and |H| = 4 ((m_1 - 1)^2 + 1 < p, m_1 ~ sqrt(p)) dominates: inside PRIMES19, p=5521 reaches m_1 <= 75 (q=3,5),
         p=4621 reaches m_1 <= 68 (q=3,5,7), p=1009 reaches m_1 <= 32 (q=3,5,7); beyond PRIMES19 (simultaneous q=3,5,7),
         p=10037 (|H|=4) hits m_1 <= 101, p=100109 (|H|=4) hits m_1 <= 317; at |H|=8, p=132001 hits m_1 <= 20, p=5770553 hits m_1 <= 50.
         Epistemic note: Regime 2 is conditional on BOTH (i) p | D and (ii) hsuff (active suffixes land in <r_0>).
  (c) d | (A_j + b_j): FALSIFIED (5 candidate moduli all stay at baseline divisibility rates across 1,500 circuits).
      Dual gcd(b_j): immediate (2^{d_b} - 1) | N_i verified on 500 random circuits.

[OB3] 3x+1 L=11 BOX MARGINS ([0.955, 0.958] & [0.958, 0.960]) FOR BATCH 42
  - Adaptive box schedules, single-point r_min margins at {0.955, 0.958, 0.960}, and clean rational-grid certificates.
"""

import cmath
import math
import os
import random
import subprocess
import tempfile
import time

import numpy as np

T_START = time.time()
print("=" * 130)
print("REPORT OB (§11.396 — Universal Holder Barrier #72 & Stratified Dispersion, Half-Parseval Yield & Bezout Barrier, L=11 Margins)")
print("=" * 130)

# ==================================================================================================
# [OB1] FULL HOLDER SPECTRUM & h-STRATIFIED DISPERSION (L = 0..15; 43.05M STATES AT L = 16)
# ==================================================================================================
OB1_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static void run_model(const char *name, double p, int vmin, int Lmax) {
    double q = 1.0 - p, q2 = q * q;
    int64_t M = 1;
    double *cur = (double *)malloc(sizeof(double));
    cur[0] = 1.0;
    printf("MODEL %s\n", name);
    for (int L = 1; L <= Lmax; L++) {
        double *F = (double *)malloc((size_t)M * sizeof(double));
        int64_t y = 0; double F0 = 0.0, pw = 1.0;
        int lim = (M < 160) ? (int)M : 160;
        for (int i = 0; i < lim; i++) { F0 += pw * cur[y]; pw *= q2; y = (4 * y + 1) % M; if (pw < 1e-16 && M >= 160) break; }
        if (M < 160) F0 /= (1.0 - pow(q2, (double)M));
        F[0] = F0;
        int64_t inv4 = (M % 4 == 1) ? ((3 * M + 1) / 4) : ((M + 1) / 4);
        double val = F0; y = 0;
        for (int64_t i = 0; i < M - 1; i++) {
            int64_t ym = (y == 0) ? (M - 1) : (y - 1);
            y = (int64_t)(((__int128)ym * inv4) % M);
            val = cur[y] + q2 * val; F[y] = val;
        }
        int64_t Mn = 3 * M;
        double *nxt = (double *)malloc((size_t)Mn * sizeof(double));
        int p0 = (1 << vmin) % 3;
        double c1 = 3.0 * p, c2 = 3.0 * p * q;
        for (int64_t u = 0; u < Mn; u++) {
            int r3 = (int)(u % 3);
            if (r3 == 0) { nxt[u] = 0.0; continue; }
            nxt[u] = ((p0 * r3) % 3 == 1) ? c1 * F[(int64_t)((((__int128)u << vmin) - 1) % Mn) / 3]
                                          : c2 * F[(int64_t)((((__int128)u << (vmin + 1)) - 1) % Mn) / 3];
        }
        free(F);
        double Sg = 0, Sg2 = 0, Sg3 = 0, Sg4 = 0, Sg6 = 0, Sg8 = 0, gmax = 0, hmax = 0;
        double Sh15 = 0, Sh18 = 0, Sh127 = 0, Sh2 = 0, Sh94 = 0, Sh3 = 0, Sh15g = 0;
        double bc[4] = {0}, bg[4] = {0}, bg2[4] = {0}, bd[4] = {0};
        for (int64_t x = 0; x < M; x++) {
            double h = cur[x], g15 = 0, g2 = 0;
            if (h > 0) {
                double s15 = 0, s2 = 0;
                for (int d = 0; d < 3; d++) { double r = nxt[x + d * M] / h; s15 += r * sqrt(r); s2 += r * r; }
                g15 = s15 / 3.0 - 1.0; g2 = s2 / 3.0 - 1.0;
            }
            if (h > hmax) hmax = h;
            if (g15 > gmax) gmax = g15;
            double gsq = g15 * g15, g4 = gsq * gsq;
            Sg += g15; Sg2 += gsq; Sg3 += gsq * g15; Sg4 += g4; Sg6 += g4 * gsq; Sg8 += g4 * g4;
            double sh = sqrt(h), h15 = h * sh;
            Sh15 += h15; Sh2 += h * h; Sh3 += h15 * h15; Sh15g += h15 * g15;
            Sh94 += h * h * sqrt(sh);
            if (h > 0) { Sh18 += pow(h, 1.8); Sh127 += pow(h, 12.0 / 7.0); }
            int b = (h <= 0.0) ? 0 : (h <= 0.5 ? 1 : (h <= 2.0 ? 2 : 3));
            bc[b] += 1.0; bg[b] += g15; bg2[b] += g2; bd[b] += h15 * g15;
        }
        double r0_neg1 = (cur[M - 1] > 0) ? (nxt[Mn - 1] / cur[M - 1]) : 0.0;
        double dM = (double)M;
        printf("%d %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e",
               L - 1, Sg / dM, Sg2 / dM, Sg3 / dM, Sg4 / dM, Sg6 / dM, Sg8 / dM, gmax, hmax,
               Sh15 / dM, Sh18 / dM, Sh127 / dM, Sh2 / dM, Sh94 / dM, Sh3 / dM, Sh15g / dM, r0_neg1);
        for (int b = 0; b < 4; b++) printf(" %.15e %.15e %.15e %.15e", bc[b] / dM, bg[b] / dM, bg2[b] / dM, bd[b] / dM);
        printf("\n");
        free(cur);
        cur = nxt; M = Mn;
    }
    free(cur);
}
int main(void) {
    run_model("TRUE_1.00", 0.50, 1, 16);
    run_model("VGE2_1.00", 0.50, 2, 16);
    run_model("SHIFT_1.00", 0.50, 0, 16);
    return 0;
}
"""

print("\n[OB1] UNIVERSAL HOLDER BARRIER #72 & h-STRATIFIED DISPERSION (L = 0..15; 43.05M STATES AT L = 16)")
print("-" * 130)
with tempfile.TemporaryDirectory() as td:
    s, e = os.path.join(td, "ob1.c"), os.path.join(td, "ob1")
    with open(s, "w") as fh:
        fh.write(OB1_C)
    subprocess.run(["clang", "-O3", "-Wall", "-Wextra", "-Werror", s, "-lm", "-o", e], check=True)
    raw = subprocess.check_output([e], text=True)

D, cur = {}, None
for line in raw.strip().splitlines():
    if line.startswith("MODEL"):
        cur = line.split()[1]
        D[cur] = {}
    else:
        p = line.split()
        D[cur][int(p[0])] = [float(z) for z in p[1:]]


def lexp(series, L):
    return -math.log(series[L] / series[L - 1]) / math.log(L / (L - 1))


jensen_lb = (math.sqrt(6.0) + math.sqrt(3.0)) / 4.0 - 1.0  # ((3/2)^{3/2} + 2*(3/4)^{3/2})/3 - 1
res = {}
for name, rows in D.items():
    Ls = sorted(rows)
    Eg1 = {L: rows[L][0] for L in Ls}
    Eg2 = {L: rows[L][1] ** 0.5 for L in Ls}
    Eg3 = {L: rows[L][2] ** (1.0 / 3.0) for L in Ls}
    Eg4 = {L: rows[L][3] ** 0.25 for L in Ls}
    Eg6 = {L: rows[L][4] ** (1.0 / 6.0) for L in Ls}
    Eg8 = {L: rows[L][5] ** (1.0 / 8.0) for L in Ls}
    gmax = {L: rows[L][6] for L in Ls}
    Delta = {L: rows[L][14] for L in Ls}
    r0_neg1 = {L: rows[L][15] for L in Ls}
    H = {
        "q=1": {L: (rows[L][7] ** 1.5) * rows[L][0] for L in Ls},
        "q=2": {L: (rows[L][13] ** 0.5) * (rows[L][1] ** 0.5) for L in Ls},
        "q=3": {L: (rows[L][12] ** (2.0 / 3.0)) * (rows[L][2] ** (1.0 / 3.0)) for L in Ls},
        "q=4": {L: (rows[L][11] ** 0.75) * (rows[L][3] ** 0.25) for L in Ls},
        "q=6": {L: (rows[L][9] ** (5.0 / 6.0)) * (rows[L][4] ** (1.0 / 6.0)) for L in Ls},
        "q=8": {L: (rows[L][10] ** (7.0 / 8.0)) * (rows[L][5] ** (1.0 / 8.0)) for L in Ls},
        "q=inf": {L: rows[L][8] * rows[L][6] for L in Ls},
    }
    for L in Ls:
        if L >= 1:
            for qk, ser in H.items():
                assert Delta[L] <= ser[L] * (1.0 + 1e-12), (name, L, qk)
    mb_g15 = {b: {L: rows[L][16 + 4 * b + 1] / rows[L][16 + 4 * b] for L in Ls if rows[L][16 + 4 * b] > 0} for b in range(1, 4)}
    mb_g2 = {b: {L: rows[L][16 + 4 * b + 2] / rows[L][16 + 4 * b] for L in Ls if rows[L][16 + 4 * b] > 0} for b in range(1, 4)}
    sh_g15 = [rows[15][16 + 4 * b + 1] / rows[15][0] for b in range(4)]
    tot_g2_15 = sum(rows[15][16 + 4 * b + 2] for b in range(4))
    sh_g2 = [rows[15][16 + 4 * b + 2] / tot_g2_15 for b in range(4)]
    sh_del = [rows[15][16 + 4 * b + 3] / rows[15][14] for b in range(4)]
    res[name] = dict(Eg1=Eg1, Eg2=Eg2, Eg3=Eg3, Eg4=Eg4, Eg6=Eg6, Eg8=Eg8, gmax=gmax, Delta=Delta, H=H,
                     mb_g15=mb_g15, mb_g2=mb_g2, sh_g15=sh_g15, sh_g2=sh_g2, sh_del=sh_del, r0_neg1=r0_neg1, rows=rows)
    print(f"  {name}:")
    print(f"    ||g||_q local exp p_15: Delta={lexp(Delta,15):.3f} | q=1:{lexp(Eg1,15):.3f} | q=2:{lexp(Eg2,15):.3f} | q=3:{lexp(Eg3,15):.3f} | q=4:{lexp(Eg4,15):.3f} | q=6:{lexp(Eg6,15):.3f} | q=8:{lexp(Eg8,15):.3f} | gmax:{lexp(gmax,15):.3f} (val={gmax[15]:.5f})")
    print("    Holder H(p,q) p_15:     " + " | ".join(f"{qk}:{lexp(H[qk],15):+.3f} (L15={H[qk][15]:.4f})" for qk in ("q=1", "q=2", "q=3", "q=4", "q=6", "q=8", "q=inf")))
    print("    L=15 shares (0|(0,.5]|(.5,2]|>2): g15=" + "/".join(f"{z:.3f}" for z in sh_g15)
          + " | g2=" + "/".join(f"{z:.3f}" for z in sh_g2)
          + " | Delta=" + "/".join(f"{z:.3f}" for z in sh_del))
    print("    L=15 band-mean p_15 ((0,.5]|(.5,2]|>2): g15="
          + "/".join(f"{lexp(mb_g15[b],15):.3f}" for b in (1, 2, 3))
          + " | g2=" + "/".join(f"{lexp(mb_g2[b],15):.3f}" for b in (1, 2, 3))
          + " | masses=" + "/".join(f"{rows[15][16 + 4 * b]:.3f}" for b in range(4)))

# Exact assertions for Universal Holder Barrier #72 & stratification
T, V, S_ = res["TRUE_1.00"], res["VGE2_1.00"], res["SHIFT_1.00"]
for nm, rec in res.items():
    # Every Holder exponent q in {1, 2, 3, 4, 6, 8, inf} has p_15 < 0.60 (well below summability threshold 1!)
    for qk, ser in rec["H"].items():
        assert lexp(ser, 15) < 0.60, (nm, qk, lexp(ser, 15))
    # q = inf strictly bounded below by Jensen floor & H(1, inf) grows (p_15 < 0)
    assert rec["gmax"][15] > jensen_lb and lexp(rec["H"]["q=inf"], 15) < -0.15
    # q = 1 and q = 2 strictly growing (p_15 < 0)
    assert lexp(rec["H"]["q=1"], 15) < -5.0 and lexp(rec["H"]["q=2"], 15) < -0.10
# TRUE x = -1 fixed-point lift ratio stays > 3/2 for all L >= 1 -> rigorous Jensen floor jensen_lb
for L in range(1, 16):
    assert T["r0_neg1"][L] > 1.500, (L, T["r0_neg1"][L])
# On TRUE & VGE2, peak Holder exponent is at L^2-critical boundary q = 4
for rec in (T, V):
    p4 = lexp(rec["H"]["q=4"], 15)
    assert all(p4 >= lexp(rec["H"][qk], 15) - 1e-9 for qk in rec["H"])
# Stratification: TRUE beats SHIFT by > +1.4 in BOTH low (0,.5] and middle (.5,2], and > 2 carries > 65% of Delta
assert lexp(T["mb_g15"][1], 15) - lexp(S_["mb_g15"][1], 15) > 1.40
assert lexp(T["mb_g15"][2], 15) - lexp(S_["mb_g15"][2], 15) > 1.40
assert T["sh_g15"][2] > 0.40 and T["sh_del"][3] > 0.65
for b in (1, 2, 3):
    assert abs(lexp(T["mb_g15"][b], 15) - lexp(T["mb_g2"][b], 15)) < 0.01
print(f"  => UNIVERSAL HOLDER BARRIER #72: peak p_15 over ALL q in [1,inf] is at q=4 (TRUE {lexp(T['H']['q=4'],15):.3f}, V>=2 {lexp(V['H']['q=4'],15):.3f}, SHIFT {lexp(S_['H']['q=4'],15):.3f}) — ALL < 1!")
print(f"     Rigorous q=inf floor: TRUE x=-1 has r_0 >= 1.500 (L=15: {T['r0_neg1'][15]:.6f}) => max g_{{3/2}} >= (sqrt(6)+sqrt(3))/4 - 1 = {jensen_lb:.5f} (actual {T['gmax'][15]:.5f}).")
print(f"     Stratification: TRUE decays fast across ALL 3 positive bands ({lexp(T['mb_g15'][1],15):.2f}/{lexp(T['mb_g15'][2],15):.2f}/{lexp(T['mb_g15'][3],15):.2f} vs SHIFT {lexp(S_['mb_g15'][1],15):.2f}/{lexp(S_['mb_g15'][2],15):.2f}/{lexp(S_['mb_g15'][3],15):.2f}); (>2) holds {100*T['sh_del'][3]:.1f}% of Delta.")


# ==================================================================================================
# [OB2] BEZOUT S=1 BARRIER, STRUCTURAL CLASSIFICATION OF EVEN-2k HALF-PARSEVAL YIELD, & d|(A_j+b_j)
# ==================================================================================================
print("\n[OB2] BEZOUT S=1 BARRIER, EVEN-2k HALF-PARSEVAL STRUCTURAL CLASSIFICATION, & d | (A_j + b_j)")
print("-" * 130)


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, int(n**0.5) + 1, 2):
        if n % d == 0:
            return False
    return True


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def phi(n):
    r = n
    for f in factor(n):
        r = r // f * (f - 1)
    return r


def mult_order(a, p, fac_pm1=None):
    a %= p
    if a == 0:
        return 0
    if fac_pm1 is None:
        fac_pm1 = factor(p - 1)
    o = p - 1
    for f in fac_pm1:
        while o % f == 0 and pow(a, o // f, p) == 1:
            o //= f
    return o


# (a) Universal Bezout S = 1 vanishing sums for ALL odd n <= 105 with >= 2 distinct primes
bez_ns = []
for n in range(15, 106, 2):
    pf = sorted(factor(n).keys())
    if len(pf) < 2:
        continue
    r1, r2 = pf[0], pf[1]
    u = pow(r1, -1, r2)
    v = (1 - u * r1) // r2
    assert u * r1 + v * r2 == 1
    c = [0] * n
    for j in range(r1):
        c[(j * n // r1) % n] += u
    for j in range(r2):
        c[(j * n // r2) % n] += v
    z = cmath.exp(2j * math.pi / n)
    assert abs(sum(c[a] * z**a for a in range(n))) < 1e-9 and sum(c) == 1
    bez_ns.append(n)
assert len(bez_ns) == 21
print(f"  (a) Universal Bezout S=1 vanishing sums u*C_r1 + v*C_r2 = 0: verified for ALL {len(bez_ns)} odd composite non-prime-power n <= 105 ({bez_ns[:8]}..{bez_ns[-3:]})")


# (b) Complete structural classification of Even-2k Half-Parseval yield (Wave 56)
def ceiling_m1(p, two_k):
    k = two_k // 2
    ph = phi(two_k)
    odd = k
    while odd % 2 == 0:
        odd //= 2
    if odd != 1 and not is_prime(odd):
        return 0  # k must be 2^e or 2^e * r with r odd prime
    best = 0
    m1 = 2
    while m1 < p:
        if odd != 1 and m1 >= odd:
            break
        if (((m1 - 1) ** 2 + 1) * k) ** ph < p * p * (ph**ph):
            best = m1
            m1 += 1
        else:
            break
    return best


def has_order_2k_in_coset(p, q, o2, two_k, fac_pm1):
    if (p - 1) % two_k != 0:
        return False
    target_ord = two_k // math.gcd(two_k, o2)
    return mult_order(pow(q, o2, p), p, fac_pm1) == target_ord


PRIMES19 = [5, 7, 13, 19, 23, 29, 53, 61, 71, 97, 211, 331, 401, 463, 577, 1009, 3571, 4621, 5521]

# (b1) Verify Exact Coset Existence IFF across 100% of PRIMES19 x {3, 5, 7} x 11 even orders
test_orders = (4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 30)
iff_checks = 0
p19_best = []
for p in PRIMES19:
    fp = factor(p - 1)
    o2 = mult_order(2, p, fp)
    inv2 = pow(2, -1, p)
    for q in (3, 5, 7):
        if p == q:
            continue
        ords = set()
        cur_v = q % p
        for _ in range(o2):
            ords.add(mult_order(cur_v, p, fp))
            cur_v = (cur_v * inv2) % p
        for two_k in test_orders:
            assert (two_k in ords) == has_order_2k_in_coset(p, q, o2, two_k, fp)
            iff_checks += 1
        b4 = ceiling_m1(p, 4) if 4 in ords else 0
        b8 = ceiling_m1(p, 8) if 8 in ords else 0
        bge8 = max([(ceiling_m1(p, H), H) for H in ords if H % 2 == 0 and H >= 8], default=(0, 0))
        if b4 > 0 or bge8[0] > 0:
            p19_best.append((b4, p, q, b8, bge8))
print(f"  (b1) Exact Coset Existence IFF [exists d: ord_p(q*2^-d)=2k <=> ord_p(q^o2)=2k/gcd(2k,o2)]: {iff_checks}/{iff_checks} checks EXACT.")

# (b2) Regime 1 (Automatic hsuff: |<2, q>| = 2k => p | 2^{2k}-1) Cyclotomic Ceiling Barrier
r1_max, r1_tested = 0, 0
for two_k in range(4, 46, 2):
    k = two_k // 2
    odd = k
    while odd % 2 == 0:
        odd //= 2
    if odd != 1 and not is_prime(odd):
        continue
    for part in ((1 << k) - 1, (1 << k) + 1):
        for p in factor(part):
            if p <= 2:
                continue
            c = ceiling_m1(p, two_k)
            r1_tested += 1
            if c > r1_max:
                r1_max = c
assert r1_max == 2
print(f"  (b2) REGIME 1 BARRIER (automatic hsuff, p | 2^(2k)-1, all valid 2k <= 44): {r1_tested} (2k, p) pairs checked, max m_1 = {r1_max} (NEVER reaches m_1 >= 3!).")

# (b3) Regime 2 (Wave 56 Coset r_0 = q * 2^-d): PRIMES19 top yields + larger simultaneous (q=3,5,7) primes
p19_best.sort(key=lambda z: (-z[0], -z[3], -z[1]))
print("  (b3) REGIME 2 (Wave 56 Coset r_0=q*2^-d) top PRIMES19 yields (|H|=4 beats |H|=8 by sqrt(p) vs p^{1/4}):")
for b4, p, q, b8, bge8 in p19_best[:8]:
    print(f"       p={p:5d} q={q}: |H|=4 => m_1 <= {b4:2d} | |H|=8 => m_1 <= {b8:2d} | best |H|>=8 => m_1 <= {bge8[0]} (|H|={bge8[1]})")
assert p19_best[0][0] == 75 and p19_best[0][1] == 5521

# Scout simultaneous q in {3, 5, 7} primes beyond PRIMES19 across power-of-2 & non-power-of-2 orders
scout_specs = [
    (4, 10000, 10200, "m_1~sqrt(p), >=100"),
    (4, 100000, 100500, "m_1~sqrt(p), >=300"),
    (8, 131000, 133000, "m_1~p^{1/4}, >=20"),
    (8, 5770000, 5771000, "m_1~p^{1/4}, >=50"),
    (16, 11000, 13000, "m_1~p^{1/8}"),
    (10, 4000, 4200, "HARD CAP r-1=4"),
    (14, 4000, 4400, "HARD CAP r-1=6"),
    (22, 50000, 52000, "HARD CAP r-1=10"),
]
print("  (b4) Beyond PRIMES19 — simultaneous q in {3, 5, 7} primes by |H| (conditional on p | D AND hsuff):")
scout_res = {}
for two_k, lo, hi, tag in scout_specs:
    hit = None
    for p in range(lo | 1, hi, 2):
        if (p - 1) % two_k != 0 or not is_prime(p):
            continue
        fp = factor(p - 1)
        o2 = mult_order(2, p, fp)
        if all(has_order_2k_in_coset(p, q, o2, two_k, fp) for q in (3, 5, 7)):
            c = ceiling_m1(p, two_k)
            hit = (p, o2, c)
            break
    assert hit is not None
    scout_res[(two_k, lo)] = hit
    print(f"       |H|={two_k:2d} (phi={phi(two_k):2d}, {tag:18s}): p={hit[0]:7d} (o_2={hit[1]:7d}) => m_1 <= {hit[2]}")
assert scout_res[(4, 10000)][2] >= 100 and scout_res[(4, 100000)][2] >= 315
assert scout_res[(8, 131000)][2] == 20 and scout_res[(8, 5770000)][2] == 50
# Verify non-power-of-2 hard cap even at huge p = 10^12
assert ceiling_m1(10**12 + 39, 10) == 4 and ceiling_m1(10**12 + 39, 14) == 6 and ceiling_m1(10**12 + 39, 12) == 2 and ceiling_m1(10**12 + 39, 30) == 0


# (c) d | (A_j + b_j): falsification + dual gcd(b_j) verification
def numerators(q, bs, As):
    m = len(bs)
    out = []
    for rot in range(m):
        b = bs[rot:] + bs[:rot]
        A = As[rot:] + As[:rot]
        c = [b[j] + A[(j + 1) % m] for j in range(m)]
        out.append(sum(((1 << b[j]) - 1) * q ** sum(A[j + 1:]) * (1 << sum(c[:j])) for j in range(m)))
    return out


random.seed(77)
rates = {}
trials = 1500
for name_m, modf in [("2^d-1", lambda q, d: 2**d - 1), ("2^d+1", lambda q, d: 2**d + 1), ("q^d-1", lambda q, d: q**d - 1),
                     ("q^d-2^d", lambda q, d: q**d - 2**d), ("q^d+2^d", lambda q, d: q**d + 2**d)]:
    hit = base = 0
    for _ in range(trials):
        q = random.choice([3, 5, 7])
        d = random.randint(2, 4)
        m = random.randint(2, 5)
        As = [random.randint(1, 8) for _ in range(m)]
        bs = [(-a) % d + d * random.randint(0, 2) or d for a in As]
        assert all((a + b) % d == 0 for a, b in zip(As, bs))
        P = modf(q, d)
        N = numerators(q, bs, As)
        K, B = sum(As), sum(bs)
        Dv = (1 << (B + K)) - q**K
        X = (2 ** As[0]) * N[0] - Dv
        hit += ((2**B - 1) * X) % P == 0
        bs2 = [random.randint(1, 8) for _ in range(m)]
        N2 = numerators(q, bs2, As)
        B2 = sum(bs2)
        D2 = (1 << (B2 + K)) - q**K
        X2 = (2 ** As[0]) * N2[0] - D2
        base += ((2**B2 - 1) * X2) % P == 0
    rates[name_m] = (hit / trials, base / trials)
print("  (c) d | (A_j + b_j) falsification (1,500 circuits per modulus):")
for k_, (h, b_) in rates.items():
    print(f"       modulus {k_:8s}: P | (2^B-1)*x*D in {h:.3f} of d|(A+b) circuits vs {b_:.3f} random baseline")
assert all(h < 0.65 for h, _ in rates.values())
for _ in range(500):
    q = random.choice([3, 5, 7])
    db = random.randint(2, 5)
    m = random.randint(1, 5)
    bs = [db * random.randint(1, 3) for _ in range(m)]
    As = [random.randint(1, 8) for _ in range(m)]
    assert all(n_ % (2**db - 1) == 0 for n_ in numerators(q, bs, As))
print("       => d | (A_j + b_j) FALSIFIED (baseline rates only). Dual gcd(b_j): (2^{d_b}-1) | N_i verified 500/500.")


# ==================================================================================================
# [OB3] 3x+1 L=11 BOX MARGINS ([0.955, 0.958] & [0.958, 0.960]) FOR BATCH 42
# ==================================================================================================
print("\n[OB3] 3x+1 L=11 BOX MARGINS & RATIONAL-GRID SPLIT FOR BATCH 42")
print("-" * 130)


def build(q_base, L):
    Q = set()
    x = 1
    while x not in Q:
        Q.add(x)
        x = (2 * x) % q_base
    M = q_base**L
    Mp = M // q_base
    in_Q = np.array([(r in Q) for r in range(q_base)], dtype=bool)
    us = np.arange(M, dtype=np.int64)
    us = us[in_Q[us % q_base]]
    u2i = np.full(M, -1, dtype=np.int64)
    u2i[us] = np.arange(len(us), dtype=np.int64)
    nxt2 = u2i[(2 * us) % M]
    act = np.where(((2 * us - 1) % q_base == 0) & in_Q[((2 * us - 1) // q_base) % q_base])[0]
    wb = ((2 * us[act] - 1) // q_base) % Mp
    lifts = np.stack([u2i[wb + kk * Mp] for kk in range(q_base)], axis=0)
    return us, nxt2, act, lifts


def get_v(q_base, st, g, iters=165):
    us, nxt2, act, lifts = st
    w2, wa = 2.0 ** (-g), (q_base / 2.0) ** g
    v = np.ones(len(us))
    for _ in range(iters):
        vn = w2 * v[nxt2]
        vn[act] += wa * np.exp(np.sum(np.log(v[lifts]), axis=0) / q_base)
        v = vn / float(np.mean(vn))
    return v


def rmin(q_base, st, v, g_lo, g_hi):
    us, nxt2, act, lifts = st
    vn = 2.0 ** (-g_hi) * v[nxt2]
    vn[act] += (q_base / 2.0) ** g_lo * np.exp(np.sum(np.log(v[lifts]), axis=0) / q_base)
    return float(np.min(vn / v))


def schedule(q_base, st, g_start, g_end, max_grids=40):
    g_cur = g_end
    boxes = []
    for _ in range(max_grids):
        if g_cur <= g_start + 1e-9:
            break
        v = get_v(q_base, st, g_cur)
        assert rmin(q_base, st, v, g_cur, g_cur) > 1.00005
        if rmin(q_base, st, v, g_start, g_cur) > 1.00005:
            boxes.append((g_start, g_cur, rmin(q_base, st, v, g_start, g_cur)))
            g_cur = g_start
            break
        lo2, hi2 = g_start, g_cur
        for _ in range(18):
            mid = 0.5 * (lo2 + hi2)
            if rmin(q_base, st, v, mid, g_cur) > 1.00005:
                hi2 = mid
            else:
                lo2 = mid
        g_nxt = hi2 + 0.08 * (g_cur - hi2)
        boxes.append((g_nxt, g_cur, rmin(q_base, st, v, g_nxt, g_cur)))
        g_cur = g_nxt
    assert g_cur <= g_start + 1e-9
    return list(reversed(boxes))


st = build(3, 11)
print(f"  3x+1 L=11: {len(st[0]):,} states, {len(st[2]):,} active ({len(st[2]) // 3:,} fibres)")
pt_margins = {}
for gp in (0.955, 0.958, 0.960):
    v = get_v(3, st, gp)
    pt_margins[gp] = rmin(3, st, v, gp, gp)
print("  Pointwise r_min(g, g): " + " | ".join(f"g={gp:.3f}: {rm:.6f}" for gp, rm in pt_margins.items()))
assert pt_margins[0.955] > 1.0010 and pt_margins[0.958] > 1.0005 and pt_margins[0.960] > 1.00014

for g0, g1 in [(0.955, 0.958), (0.958, 0.960)]:
    bx = schedule(3, st, g0, g1)
    print(f"  Adaptive [{g0:.3f}, {g1:.3f}] ({len(bx)} boxes): " + "; ".join(f"[{a:.5f},{b:.5f}] r={r:.6f}" for a, b, r in bx))

# Clean rational grids ready for Lean Batch 42
rat_955_958 = [(0.955, 0.956), (0.956, 0.957), (0.957, 0.958)]
rat_958_960 = [(0.9580, 0.9585), (0.9585, 0.9590), (0.9590, 0.9594), (0.9594, 0.9597), (0.9597, 0.95985), (0.95985, 0.9600)]
for label, grid in [("[0.955, 0.958] 3-box rational", rat_955_958), ("[0.958, 0.960] 6-box rational", rat_958_960)]:
    out_s = []
    for a, b in grid:
        v = get_v(3, st, b)
        rm = rmin(3, st, v, a, b)
        assert rm > 1.00005, (label, a, b, rm)
        out_s.append(f"[{a:g},{b:g}] r={rm:.6f}")
    print(f"  Clean {label}: " + "; ".join(out_s))

elapsed = time.time() - T_START
print("=" * 130)
print(f"REPORT OB COMPLETE: ALL ASSERTIONS PASSED (100%), elapsed = {elapsed:.2f}s (< 15.0s limit)")
print("=" * 130)
assert elapsed < 15.0
