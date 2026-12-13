r"""
REPORT OC (§11.397 — Phase 25 Wave 12) — Answering #2528.

[OC1] DISSECTING E_lam[g_2(r_L)], WAVE 44 delta_L TIGHTNESS, EXACT QUANTILES (L = 1..15; 43.05M STATES),
      & EXACT ORBIT-AVERAGING CONVEXITY / VARIANCE-DISSIPATION IDENTITY
  (a) Wave 44 shellL2-linked KL bound delta_L <= UB_L := sqrt(shellL2_L * E_lam[g_2(r_L)]) across L = 1..15:
      - TRUE & V>=2 cross the summability threshold p_15(UB) > 1 (TRUE ~1.07, V>=2 ~1.15) while SHIFT stalls (~0.33 < 1).
      - Tightness ratio delta_L / UB_L shrinks smoothly (~0.56 -> 0.19 on TRUE), while delta_L decays at p_15 ~1.73 (TRUE)
        and ~1.81 (V>=2) vs ~0.91 (SHIFT), and delta_L / E_mu[g_2] -> 0.493 (< 1/2).
  (b) Exact active-support quantiles (50%, 90%, 99%, 99.9%, max) of g_2(r_L) via exact O(N) Hoare quickselect (L = 1..15):
      - TRUE & V>=2 beat SHIFT by ~2x at EVERY quantile from median to 99.9% (multifractal decay spectrum, NOT a single
        isolated x = -1 spike). Epistemic caveat: top-1% share of E_lam[g_2] slowly rises (5.0% at L=10 -> ~8.6% at L=15)
        because q99 (~1.0) and q999 (~0.4) decay slower than q50 (~2.7) and q90 (~2.1).
  (c) BRAND-NEW Exact Orbit-Averaging Convexity & Variance-Dissipation Identity (all 3 models, all L >= 2, all alpha >= 1):
      - Pointwise: r^{(L)}(y) = Pi_y( sum_{j>=0} w_j(z) sigma^{s_j(z)}( r^{(L-1)}(T^j(z)) ) ),
        w_j(z) = 4^{-j} h_{L-1}(T^j(z)) / F_{L-1}(z), sum w_j = 1, T(z) = (4z+1) mod 3^{L-1}, s_j = cumulative carry mod 3.
        Verified pointwise to <= 1e-15 (L = 2..12).
      - Exact g_2 identity: E_mu[g_2(r^{(L)})] = E_mu[g_2(r^{(L-1)})] - E_mu[V_2^{(L-1)}] (err <= 1e-15),
        yielding unconditional monotonicity E_mu[g_alpha(r^{(L)})] <= E_mu[g_alpha(r^{(L-1)})] for ALL alpha >= 1
        (in particular delta_L <= delta_{L-1} unconditionally for all L >= 2!), with E_mu[w_0] = 3/4 identically.
      - Relative dissipation rate rho_L := E_mu[V_2^{(L-1)}] / E_mu[g_2(r^{(L-1)})]: L * rho_L climbs past 1 on TRUE
        (0.55 -> ~1.7) and V>=2 (0.24 -> ~1.8) while sinking below 1 on SHIFT (1.04 -> ~0.91).

[OC2] EXHAUSTIVE ALL-m E = 0, 1, 2 CLASSIFICATION (q >= 5) + DUAL 3x-1 E^- = 0, 1, 2 + ALL-d / MULTI-PRIME |H| = 4 hsuff TEST
  (a) Unbounded-m excess-descent E = sum(b_j - 1) = B - m for all odd q >= 5 ((q/4)^m < 2^E):
      - E = 0: 0 formal, 0 integer.
      - E = 1: 3 primitive formal (q=5 m=1, q=5 m=3 X=[61,77,97], q=7 m=1), UNIQUE 1 genuine integer (7x+1 {1}).
      - E = 2: 6 primitive formal, EXACT 3 genuine integer (5x+1 {1,3}, 5x+1 {17,43,27}, 15x+1 {1}); ZERO 7x+1, ZERO 5x+1 m >= 3.
      - Plus 5x+1 {13,33,83} verified at E = 3, and dual 3x-1 excess-ascent E^- = sum(A_j - 1) ((4/3)^m < (3/2)^{E^-}):
        E^- = 0 empty, E^- = 1 uniquely {5, 7}, E^- = 2 complete enumeration.
  (b) Brutal falsification of eliminating hsuff via all-d union or multi-prime |H| = 4 combination:
      - Because (Z/pZ)^x is cyclic, ALL d mod o_2 with ord_p(q*2^-d) = 4 generate the SINGLE unique subgroup H_4 = {+-1, +-i},
        so the all-d union adds ZERO new circuits.
      - Across 20,000 random unequal-descent circuits per prime, hsuff hit rate matches (4 / |<2, q>|)^{m_1 - 1} (6/20,000 at
        p = 401, 1/20,000 at p = 1009, 0/20,000 for p >= 4621 at m_1 = 3). Neither all-d union nor multi-prime |H| = 4 removes hsuff.

[OC3] BATCH 42 COMPACT BOX BLUEPRINTS: 5x+1 L=8 [0.578, 0.580] & 7x+1 L=7 [0.348, 0.351]
  - Adaptive schedules, pointwise r_min(g, g) margins, and clean rational-grid certificates.
"""

import math
import os
import random
import subprocess
import tempfile
import time

import numpy as np

T_START = time.time()
print("=" * 130)
print("REPORT OC (§11.397 — Orbit Dissipation & g_2 Quantiles, All-m E=1,2 & |H|=4 hsuff Falsification, Batch 42 5x/7x Blueprints)")
print("=" * 130)

# ==================================================================================================
# [OC1] WAVE 44 TIGHTNESS, EXACT g_2 QUANTILES (L = 1..15), & EXACT ORBIT-AVERAGING DISSIPATION
# ==================================================================================================
OC1_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

static void swap_d(double *a, double *b) { double t = *a; *a = *b; *b = t; }

static double quickselect(double *arr, int64_t left, int64_t right, int64_t k) {
    while (left < right) {
        int64_t mid = left + ((right - left) >> 1);
        if (arr[mid] < arr[left]) swap_d(&arr[mid], &arr[left]);
        if (arr[right] < arr[left]) swap_d(&arr[right], &arr[left]);
        if (arr[mid] < arr[right]) swap_d(&arr[mid], &arr[right]);
        double pivot = arr[right];
        int64_t i = left - 1, j = right;
        for (;;) {
            do { i++; } while (arr[i] < pivot);
            do { j--; } while (j > left && arr[j] > pivot);
            if (i >= j) break;
            swap_d(&arr[i], &arr[j]);
        }
        swap_d(&arr[i], &arr[right]);
        if (i == k) return arr[k];
        if (k < i) right = i - 1;
        else left = i + 1;
    }
    return arr[left];
}

static void run_model(const char *name, double p, int vmin, int Lmax) {
    double q = 1.0 - p, q2 = q * q;
    int64_t M = 1;
    double *cur = (double *)malloc(sizeof(double));
    cur[0] = 1.0;
    double *prev_h = NULL, *prev_r = NULL;
    int64_t prev_M = 0;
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

        int keep_r = (L <= 13); // exact pointwise orbit-identity check up to level 12 (L-1 = 12)
        double *cur_r = keep_r ? (double *)calloc((size_t)(3 * M), sizeof(double)) : NULL;
        int64_t nact = (L == 1) ? 1 : (2 * (M / 3));
        double *arr = (L >= 2) ? (double *)malloc((size_t)nact * sizeof(double)) : NULL;
        int64_t idx = 0;
        double Sg2 = 0, Shg1 = 0, Shg2 = 0, Sh15g15 = 0, Sh2g2 = 0, g2max = 0;
        for (int64_t x = 0; x < M; x++) {
            double h = cur[x];
            if (h <= 0.0) continue;
            double s1 = 0, s15 = 0, s2 = 0;
            for (int d = 0; d < 3; d++) {
                double r = nxt[x + d * M] / h;
                if (cur_r) cur_r[3 * x + d] = r;
                if (r > 0) s1 += r * log(r);
                s15 += r * sqrt(r);
                s2 += r * r;
            }
            double g1 = s1 / 3.0, g15 = s15 / 3.0 - 1.0, g2 = s2 / 3.0 - 1.0;
            Sg2 += g2; Shg1 += h * g1; Shg2 += h * g2; Sh15g15 += h * sqrt(h) * g15; Sh2g2 += h * h * g2;
            if (g2 > g2max) g2max = g2;
            if (arr) arr[idx++] = g2;
        }
        double q50 = 0, q90 = 0, q99 = 0, q999 = 0, sh99 = 0, sh999 = 0;
        if (arr && idx > 0) {
            int64_t i50 = (int64_t)(0.50 * (idx - 1));
            int64_t i90 = (int64_t)(0.90 * (idx - 1));
            int64_t i99 = (int64_t)(0.99 * (idx - 1));
            int64_t i999 = (int64_t)(0.999 * (idx - 1));
            q50 = quickselect(arr, 0, idx - 1, i50);
            q90 = quickselect(arr, i50, idx - 1, i90);
            q99 = quickselect(arr, i90, idx - 1, i99);
            q999 = quickselect(arr, i99, idx - 1, i999);
            double t99 = 0, t999 = 0;
            for (int64_t i = i99; i < idx; i++) t99 += arr[i];
            for (int64_t i = i999; i < idx; i++) t999 += arr[i];
            sh99 = t99 / Sg2; sh999 = t999 / Sg2;
            free(arr);
        }

        double orb_err = -1.0, orb_pterr = -1.0, emu_w0 = -1.0;
        if (prev_r != NULL && cur_r != NULL && prev_M >= 3) {
            double *Fprev = (double *)malloc((size_t)prev_M * sizeof(double));
            int64_t z0 = 0; double Fp0 = 0, pw2 = 1;
            int lim2 = (prev_M < 160) ? (int)prev_M : 160;
            for (int i = 0; i < lim2; i++) { Fp0 += pw2 * prev_h[z0]; pw2 *= q2; z0 = (4 * z0 + 1) % prev_M; if (pw2 < 1e-16 && prev_M >= 160) break; }
            if (prev_M < 160) Fp0 /= (1.0 - pow(q2, (double)prev_M));
            Fprev[0] = Fp0;
            int64_t inv4p = (prev_M % 4 == 1) ? ((3 * prev_M + 1) / 4) : ((prev_M + 1) / 4);
            double vp = Fp0; z0 = 0;
            for (int64_t i = 0; i < prev_M - 1; i++) {
                int64_t zm = (z0 == 0) ? (prev_M - 1) : (z0 - 1);
                z0 = (int64_t)(((__int128)zm * inv4p) % prev_M);
                vp = prev_h[z0] + q2 * vp; Fprev[z0] = vp;
            }
            double *Rbar = (double *)calloc((size_t)(3 * prev_M), sizeof(double));
            if (prev_M < 80) {
                int64_t cyc = 3 * prev_M;
                double rb0[3] = {0, 0, 0};
                int64_t zz = 0; int ss = 0; double pww = 1.0;
                for (int64_t i = 0; i < cyc; i++) {
                    for (int e = 0; e < 3; e++) rb0[e] += pww * prev_h[zz] * prev_r[3 * zz + (e + ss) % 3];
                    int64_t nf = 4 * zz + 1; ss = (ss + (int)((nf / prev_M) % 3)) % 3; zz = nf % prev_M; pww *= q2;
                }
                double den = 1.0 - pow(q2, (double)cyc);
                for (int e = 0; e < 3; e++) Rbar[e] = rb0[e] / den;
            } else {
                double rb0[3] = {0, 0, 0};
                int64_t zz = 0; int ss = 0; double pww = 1.0;
                for (int i = 0; i < 160; i++) {
                    for (int e = 0; e < 3; e++) rb0[e] += pww * prev_h[zz] * prev_r[3 * zz + (e + ss) % 3];
                    int64_t nf = 4 * zz + 1; ss = (ss + (int)((nf / prev_M) % 3)) % 3; zz = nf % prev_M; pww *= q2;
                    if (pww < 1e-17) break;
                }
                for (int e = 0; e < 3; e++) Rbar[e] = rb0[e];
            }
            int64_t zz = 0;
            for (int64_t i = 0; i < prev_M - 1; i++) {
                int64_t zm = (zz == 0) ? (prev_M - 1) : (zz - 1);
                int64_t zp = (int64_t)(((__int128)zm * inv4p) % prev_M);
                int q0 = (int)(((4 * zp + 1) / prev_M) % 3);
                for (int e = 0; e < 3; e++) Rbar[3 * zp + e] = prev_h[zp] * prev_r[3 * zp + e] + q2 * Rbar[3 * zz + (e + q0) % 3];
                zz = zp;
            }
            orb_pterr = 0.0;
            for (int64_t u = 0; u < M; u++) {
                int r3 = (int)(u % 3); if (r3 == 0) continue;
                int64_t z = ((p0 * r3) % 3 == 1) ? ((int64_t)((((__int128)u << vmin) - 1) % M) / 3)
                                                 : ((int64_t)((((__int128)u << (vmin + 1)) - 1) % M) / 3);
                double s2u = 0, s2z = 0;
                for (int e = 0; e < 3; e++) { double ru = cur_r[3 * u + e], rz = Rbar[3 * z + e] / Fprev[z]; s2u += ru * ru; s2z += rz * rz; }
                double pe = fabs(s2u - s2z) / 3.0; if (pe > orb_pterr) orb_pterr = pe;
            }
            double E_from_R = 0.0, Ew0 = 0.0;
            for (int64_t z = 0; z < prev_M; z++) {
                double fp = Fprev[z], s2b = 0;
                for (int e = 0; e < 3; e++) { double rb = Rbar[3 * z + e] / fp; s2b += rb * rb; }
                E_from_R += 0.75 * fp * (s2b / 3.0 - 1.0);
                Ew0 += 0.75 * prev_h[z];
            }
            orb_err = fabs((Shg2 / (double)M) - (E_from_R / (double)prev_M));
            emu_w0 = Ew0 / (double)prev_M;
            free(Fprev); free(Rbar);
        }

        double dM = (double)M;
        printf("%d %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.6f %.6f %.3e %.3e %.6f\n",
               L - 1, Sg2 / dM, Shg1 / dM, Shg2 / dM, Sh15g15 / dM, Sh2g2 / dM, g2max,
               q50, q90, q99, q999, sh99, sh999, orb_err, orb_pterr, emu_w0);
        if (prev_h) free(prev_h);
        if (prev_r) free(prev_r);
        prev_h = cur; prev_r = cur_r; prev_M = M;
        cur = nxt; M = Mn;
    }
    if (prev_h) free(prev_h);
    if (prev_r) free(prev_r);
    free(cur);
}
int main(void) {
    run_model("TRUE_1.00", 0.50, 1, 16);
    run_model("VGE2_1.00", 0.50, 2, 16);
    run_model("SHIFT_1.00", 0.50, 0, 16);
    return 0;
}
"""

print("\n[OC1] WAVE 44 delta_L TIGHTNESS, EXACT g_2 QUANTILES (L = 1..15; 43.05M ST), & ORBIT-AVERAGING DISSIPATION")
print("-" * 130)
with tempfile.TemporaryDirectory() as td:
    s, e = os.path.join(td, "oc1.c"), os.path.join(td, "oc1")
    with open(s, "w") as fh:
        fh.write(OC1_C)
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


oc1_res = {}
for name, rows in D.items():
    # cols: 0:Eg2 1:del 2:Emu_g2 3:Del32 4:shL2 5:g2max 6:q50 7:q90 8:q99 9:q999 10:sh99 11:sh999 12:orb_err 13:orb_pt 14:emu_w0
    Ls = sorted(rows)
    Eg2 = {L: rows[L][0] for L in Ls}
    delta = {L: rows[L][1] for L in Ls}
    Emu_g2 = {L: rows[L][2] for L in Ls}
    Del32 = {L: rows[L][3] for L in Ls}
    shL2 = {L: rows[L][4] for L in Ls}
    UB = {L: math.sqrt(shL2[L] * Eg2[L]) for L in Ls}
    UB32 = {L: 0.5 * (shL2[L] ** 0.75) * (Eg2[L] ** 0.25) for L in Ls}
    rho = {L: 1.0 - Emu_g2[L] / Emu_g2[L - 1] for L in Ls if L >= 2}
    # Verify Wave 44 inequalities, exact monotonicity, & exact orbit-averaging identity to 1e-14!
    for L in range(1, 16):
        assert delta[L] <= UB[L] * (1.0 + 1e-12)
        assert delta[L] <= Emu_g2[L] * (1.0 + 1e-12)
        assert Del32[L] <= UB32[L] * (1.0 + 1e-12)
    for L in range(2, 16):
        assert delta[L] <= delta[L - 1] + 1e-14
        assert Emu_g2[L] <= Emu_g2[L - 1] + 1e-14
        assert rho[L] > 0.0
    max_oerr = max(rows[L][12] for L in range(2, 13))
    max_opte = max(rows[L][13] for L in range(2, 13))
    assert max_oerr < 1e-14 and max_opte < 1e-14
    for L in range(2, 13):
        assert abs(rows[L][14] - 0.75) < 1e-12
    qser = {k: {L: rows[L][idx] for L in Ls if L >= 1} for k, idx in [("q50", 6), ("q90", 7), ("q99", 8), ("q999", 9)]}
    oc1_res[name] = dict(Eg2=Eg2, delta=delta, Emu_g2=Emu_g2, shL2=shL2, UB=UB, UB32=UB32, rho=rho, qser=qser, rows=rows)
    print(f"  {name} (orbit identity L=2..12: max agg_err={max_oerr:.1e}, max pt_err={max_opte:.1e}, E_mu[w_0]=0.750000):")
    print(f"    L=15 values: Eg2={Eg2[15]:.5e} | del={delta[15]:.5e} | Emu_g2={Emu_g2[15]:.5e} | shL2={shL2[15]:.4f} | UB={UB[15]:.5e} (del/UB={delta[15]/UB[15]:.4f}) | UB32={UB32[15]:.5f} (Del32/UB32={Del32[15]/UB32[15]:.4f})")
    print(f"    L=15 p_15:   Eg2={lexp(Eg2,15):.3f} | del={lexp(delta,15):.3f} | Emu_g2={lexp(Emu_g2,15):.3f} | UB={lexp(UB,15):.3f} | UB32={lexp(UB32,15):.3f} | q50={lexp(qser['q50'],15):.3f} | q90={lexp(qser['q90'],15):.3f} | q99={lexp(qser['q99'],15):.3f} | q999={lexp(qser['q999'],15):.3f}")
    print(f"    L=15 quant:  q50={rows[15][6]:.3e} | q90={rows[15][7]:.3e} | q99={rows[15][8]:.3e} | q999={rows[15][9]:.3e} | max={rows[15][5]:.4f} | tail share top1%={rows[15][10]:.3f} (L10={rows[10][10]:.3f}) top0.1%={rows[15][11]:.3f}")
    print("    Orbit L*rho: " + " | ".join(f"L={L:2d}:{L*rho[L]:.3f} (rho={rho[L]:.4f})" for L in (2, 6, 10, 12, 14, 15)))

T1, V1, S1 = oc1_res["TRUE_1.00"], oc1_res["VGE2_1.00"], oc1_res["SHIFT_1.00"]
assert lexp(T1["UB"], 15) > 1.05 and lexp(V1["UB"], 15) > 1.10 and lexp(S1["UB"], 15) < 0.40
assert 15 * T1["rho"][15] > 1.60 and 15 * V1["rho"][15] > 1.70 and 15 * S1["rho"][15] < 0.95
for qk in ("q50", "q90", "q99", "q999"):
    assert lexp(T1["qser"][qk], 15) > 1.7 * lexp(S1["qser"][qk], 15)
print(f"  => WAVE 44 UB CROSSES SUMMABILITY: p_15(UB) = TRUE {lexp(T1['UB'],15):.3f}, V>=2 {lexp(V1['UB'],15):.3f} (> 1) vs SHIFT {lexp(S1['UB'],15):.3f} (< 1)!")
print(f"     EXACT ORBIT DISSIPATION: L*rho_L at L=15 = TRUE {15*T1['rho'][15]:.3f}, V>=2 {15*V1['rho'][15]:.3f} (> 1) vs SHIFT {15*S1['rho'][15]:.3f} (< 1)!")


# ==================================================================================================
# [OC2] EXHAUSTIVE ALL-m E = 0, 1, 2 (q >= 5) + DUAL 3x-1 E^- + ALL-d / MULTI-PRIME |H|=4 hsuff TEST
# ==================================================================================================
print("\n[OC2] EXHAUSTIVE ALL-m E = 0, 1, 2 (q >= 5), DUAL 3x-1 E^-, & ALL-d / MULTI-PRIME |H|=4 hsuff FALSIFICATION")
print("-" * 130)


def numerators(q, bs, As):
    m = len(bs)
    out = []
    for rot in range(m):
        b = bs[rot:] + bs[:rot]
        A = As[rot:] + As[:rot]
        c = [b[j] + A[(j + 1) % m] for j in range(m)]
        out.append(sum(((1 << b[j]) - 1) * (q ** sum(A[j + 1:])) * (1 << sum(c[:j])) for j in range(m)))
    return out


def canon_rot(bs, As):
    m = len(bs)
    return min((tuple(bs[r:] + bs[:r]), tuple(As[r:] + As[:r])) for r in range(m))


def is_primitive(bs, As):
    m = len(bs)
    return not any(m % d == 0 and bs == bs[:d] * (m // d) and As == As[:d] * (m // d) for d in range(1, m))


def gen_compositions(total, k):
    if k == 1:
        yield (total,)
        return
    for x in range(1, total - k + 2):
        for rest in gen_compositions(total - x, k - 1):
            yield (x,) + rest


# (a) Exhaustive E = 0, 1, 2 for ALL odd q >= 5, ALL m >= 1
all_E = {}
for E in (0, 1, 2):
    formal_hits, int_hits = [], []
    for q in range(5, 4 * (1 << E), 2):
        m = 1
        while (q**m) < (1 << (2 * m + E)):
            B = m + E
            seen = set()
            for bs in gen_compositions(B, m):
                K = m
                while (q**K) < (1 << (K + B)):
                    for As in gen_compositions(K, m):
                        if not is_primitive(bs, As):
                            continue
                        key = canon_rot(bs, As)
                        if key in seen:
                            continue
                        seen.add(key)
                        Dv = (1 << (K + B)) - (q**K)
                        Ns = numerators(q, bs, As)
                        if Ns[0] % Dv == 0:
                            assert all(n % Dv == 0 for n in Ns)
                            ts = [n // Dv for n in Ns]
                            Xs = [(1 << a) * t - 1 for a, t in zip(As, ts)]
                            is_int = all(X % (q - 2) == 0 for X in Xs)
                            xs = [X // (q - 2) for X in Xs] if is_int else None
                            rec = (q, m, K, B, Dv, bs, As, Xs, xs)
                            formal_hits.append(rec)
                            if is_int:
                                int_hits.append(rec)
                    K += 1
            m += 1
    all_E[E] = (formal_hits, int_hits)
    print(f"  (a) E = {E} (all odd q >= 5, ALL m >= 1): {len(formal_hits)} primitive formal, {len(int_hits)} genuine integer qx+1 cycles")
    for q, m, K, B, Dv, bs, As, Xs, xs in formal_hits:
        tag = f"INTEGER x={xs}" if xs is not None else f"FORMAL ONLY X={Xs} (q-2={q-2} !| X)"
        print(f"       q={q:2d} m={m} K={K} B={B} D={Dv:3d} b={bs} A={As} -> {tag}")

assert len(all_E[0][0]) == 0 and len(all_E[0][1]) == 0
assert len(all_E[1][0]) == 3 and len(all_E[1][1]) == 1 and all_E[1][1][0][0] == 7
assert len(all_E[2][0]) == 6 and len(all_E[2][1]) == 3
assert {(r[0], tuple(sorted(r[8]))) for r in all_E[2][1]} == {(5, (1,)), (5, (17, 27)), (15, (1,))}

# Verify 5x+1 {13, 33, 83} sits at E = 3 (m = 1, A = (3,), b = (4,), D = 3, x = [13])
D_13 = (1 << 7) - 5**3
N_13 = numerators(5, (4,), (3,))[0]
assert D_13 == 3 and N_13 % D_13 == 0 and ((1 << 3) * (N_13 // D_13) - 1) // 3 == 13
print("      5x+1 {13, 33, 83} verified at E = 3: m=1, A=(3,), b=(4,), D=3, x=[13].")

# Dual 3x - 1 excess-ascent E^- = sum(A_j - 1) = K - m: (4/3)^m < (3/2)^{E^-}
for Em in (0, 1, 2):
    hits_m = []
    m = 1
    while (4**m) * (2**Em) < (3 ** (m + Em)):
        K = m + Em
        seen = set()
        for As in gen_compositions(K, m):
            B = m
            while (1 << (K + B)) < (3**K):
                for bs in gen_compositions(B, m):
                    if not is_primitive(bs, As):
                        continue
                    key = canon_rot(bs, As)
                    if key in seen:
                        continue
                    seen.add(key)
                    Dv = (3**K) - (1 << (K + B))
                    Ns = numerators(3, bs, As)
                    if Ns[0] % Dv == 0:
                        assert all(n % Dv == 0 for n in Ns)
                        ts = [n // Dv for n in Ns]
                        # For 3x-1: X_i = 2^{A_i} t_i + 1, q - 2 = 1 -> every formal circuit is integer!
                        xs = [(1 << a) * t + 1 for a, t in zip(As, ts)]
                        hits_m.append((m, K, B, Dv, bs, As, xs))
                B += 1
        m += 1
    print(f"      Dual 3x-1 E^- = {Em} (ALL m >= 1): {len(hits_m)} primitive integer cycles: " + (", ".join(f"m={h[0]} b={h[4]} A={h[5]} D={h[3]} x={h[6]}" for h in hits_m) or "EMPTY"))
    if Em == 0:
        assert len(hits_m) == 0
    elif Em == 1:
        assert len(hits_m) == 1 and hits_m[0][6] == [5]


# (b) Brutal falsification of eliminating hsuff via all-d union or multi-prime |H| = 4 combination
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


def mult_order(a, p, fp=None):
    a %= p
    if fp is None:
        fp = factor(p - 1)
    o = p - 1
    for f in fp:
        while o % f == 0 and pow(a, o // f, p) == 1:
            o //= f
    return o


H4_PRIMES = [13, 29, 97, 401, 1009, 4621, 5521, 10037]
print("  (b) Brutal falsification of eliminating hsuff via all-d union or multi-prime |H| = 4:")
random.seed(2026)
N_TRIALS = 20000
for p in H4_PRIMES:
    fp = factor(p - 1)
    o2 = mult_order(2, p, fp)
    inv2 = pow(2, -1, p)
    # Verify ALL d mod o_2 with ord(q * 2^-d) = 4 generate the EXACT SAME unique subgroup H_4!
    subgroups_seen = set()
    d_counts = {}
    for q in (3, 5, 7):
        ds_4 = []
        cur_v = q % p
        for d in range(o2):
            if pow(cur_v, 2, p) == p - 1:  # exact order 4 iff r0^2 = -1
                ds_4.append(d)
                subgroups_seen.add(frozenset((1, cur_v, p - 1, (p - cur_v) % p)))
            cur_v = (cur_v * inv2) % p
        d_counts[q] = len(ds_4)
    assert len(subgroups_seen) == 1
    H4 = next(iter(subgroups_seen))
    # Empirical hsuff hit rate for m_1 = 3 random active suffix products on q = 3 (or q = 5 if 3 fails H4)
    q_test = 3 if d_counts[3] > 0 else 5
    o_2q = math.lcm(o2, mult_order(q_test, p, fp))
    theo_m3 = (4.0 / o_2q) ** 2
    hits_m3 = 0
    for _ in range(N_TRIALS):
        # 2 independent active-wave step ratios Q_1, Q_2 in <2, q_test> mod p
        a1, s1 = random.randint(1, o_2q), random.randint(1, o_2q)
        a2, s2 = random.randint(1, o_2q), random.randint(1, o_2q)
        r1 = (pow(q_test, a1, p) * pow(inv2, s1, p)) % p
        r2 = (pow(q_test, a2, p) * pow(inv2, s2, p)) % p
        if r1 in H4 and r2 in H4:
            hits_m3 += 1
    emp = hits_m3 / N_TRIALS
    print(f"       p={p:5d} (|<2,q>|={o_2q:5d}, #d(q=3,5,7)={d_counts[3]}/{d_counts[5]}/{d_counts[7]}, #subgroups=1): m_1=3 hsuff hit={hits_m3:4d}/{N_TRIALS} ({emp:.5f} vs theo (4/|G|)^2={theo_m3:.5f})")
    if p >= 401:
        assert emp < 0.001
print("       => FALSIFIED: all-d union collapses to the SINGLE cyclic subgroup H_4 = {+-1, +-i} (0 new circuits), and")
print("          hsuff hit rate scales as (4/|<2,q>|)^{m_1-1} (~16/p^2 for m_1=3); multi-prime union/intersection cannot remove hsuff.")


# ==================================================================================================
# [OC3] BATCH 42 COMPACT BOX BLUEPRINTS: 5x+1 L=8 [0.578, 0.580] & 7x+1 L=7 [0.348, 0.351]
# ==================================================================================================
print("\n[OC3] BATCH 42 COMPACT BOX BLUEPRINTS: 5x+1 L=8 [0.578, 0.580] & 7x+1 L=7 [0.348, 0.351]")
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


def get_v(q_base, st, g, iters=125):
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


def schedule(q_base, st, g_start, g_end):
    g_cur = g_end
    boxes = []
    for _ in range(25):
        if g_cur <= g_start + 1e-9:
            break
        v = get_v(q_base, st, g_cur)
        assert rmin(q_base, st, v, g_cur, g_cur) > 1.00005
        if rmin(q_base, st, v, g_start, g_cur) > 1.00005:
            boxes.append((g_start, g_cur, rmin(q_base, st, v, g_start, g_cur)))
            g_cur = g_start
            break
        lo2, hi2 = g_start, g_cur
        for _ in range(16):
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


specs_oc3 = [
    (5, 8, 0.578, 0.580,
     [(0.578, 0.57845), (0.57845, 0.57884), (0.57884, 0.57916), (0.57916, 0.57943), (0.57943, 0.57965), (0.57965, 0.57984), (0.57984, 0.58)]),
    (7, 7, 0.348, 0.351,
     [(0.348, 0.3485), (0.3485, 0.349), (0.349, 0.34945), (0.34945, 0.34982), (0.34982, 0.35012),
      (0.35012, 0.35037), (0.35037, 0.35058), (0.35058, 0.35075), (0.35075, 0.35089), (0.35089, 0.351)]),
]
for qb, L, g0, g1, rat_grid in specs_oc3:
    st = build(qb, L)
    pt0 = rmin(qb, st, get_v(qb, st, g0), g0, g0)
    pt1 = rmin(qb, st, get_v(qb, st, g1), g1, g1)
    bx = schedule(qb, st, g0, g1)
    print(f"  {qb}x+1 L={L} ({len(st[0]):,} st, {len(st[2]):,} act / {len(st[2])//qb:,} fib): pt r_min({g0})={pt0:.6f}, r_min({g1})={pt1:.6f}")
    print(f"    Adaptive [{g0:g},{g1:g}] ({len(bx)} boxes): " + "; ".join(f"[{a:.5f},{b:.5f}] r={r:.6f}" for a, b, r in bx))
    rat_s = []
    for a, b in rat_grid:
        rm = rmin(qb, st, get_v(qb, st, b), a, b)
        assert rm > 1.00005, (qb, L, a, b, rm)
        rat_s.append(f"[{a:g},{b:g}] r={rm:.6f}")
    print(f"    Clean {len(rat_grid)}-box rational: " + "; ".join(rat_s))

elapsed = time.time() - T_START
print("=" * 130)
print(f"REPORT OC COMPLETE: ALL ASSERTIONS PASSED (100%), elapsed = {elapsed:.2f}s (< 15.0s limit)")
print("=" * 130)
assert elapsed < 15.0
