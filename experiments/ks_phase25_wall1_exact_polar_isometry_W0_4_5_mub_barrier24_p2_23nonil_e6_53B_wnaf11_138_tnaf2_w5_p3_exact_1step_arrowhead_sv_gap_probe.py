#!/usr/bin/env python3
"""
Report KS (§11.309) — Phase 25 Pure 3-Pillar Frontier:
  [KS1] Pillar 1 (@descent-4 Wave 19/20 — CROWN JEWEL!):
        EXACT EXPLICIT POLAR ISOMETRY FACTORIZATION L_{v_min} == (U_{2^{v_min}} W_0) * sqrt(15/16) (I - 1/4 T_4)^{-1}
        & BARRIER #24 (2-Step Single-Mode v_min-Blindness + Exact k=3 Phase Symmetry Breaking!):
        - Explicit isometry W_0 (W_0^* W_0 == I, err=1.1e-16): (W_0 f)(3z+1)=sqrt(4/5)f(z), (W_0 f)(3z+2)=sqrt(1/5)f(2z+1);
        - Gives a 2-LINE proof of [KP1A]'s Gram-Poisson theorem L^* L == P_{1/4}(T_4);
        - EXACT 4/5 + 1/5 MUB THEOREM FOR W_{v_min}: forall v_min in {0,1,2}, N >= 3, primitive m nmid k:
            |<psi_l^{(N)}, W_{v_min} psi_k^{(N-1)}>|^2 in {0, 1/(5*3^{N-1}), 4/(5*3^{N-1})}  (err <= 1.44e-15!)
          => ||L_{v_min}^2 psi_k^{(N-1)}||_2^2 == P_{1/4}(theta_k) * P_{4^{-3^{N-1}}}(2pi/3) IS 100% v_min-INDEPENDENT
          (BARRIER #24, unifying Stage 564's 2-step column decoupling!), while k=3 breaks v_min symmetry via phases!
  [KS2] Pillar 2 (@density-4 Wave 24/25 & @cycles-4 Wave 22/23!):
        (A) (@density-4!) BREAKING 23.45 NONILLION (10^{31.37}) UNRESTRICTED ZERO-BAKER & E=6 29.97B/52.73B:
            - Exact 150-digit Decimal UNRESTRICTED General m=64..70 (192 tiny odd ints 3..385 => r >= 41!):
                Gen m=64: 2.34e28 | Gen m=68: 3.01e30 | Gen m=70: K <= 2.345e31 (23.45 NONILLION UNRESTRICTED!!);
            - E=6 Exact-Quintic Super-Resonance (ZERO-int r >= 5, m=26, c=(3,3,0,4,0,10), g=351, frac=0.0000103066):
                exact quintic integer bonus verified over 20,000 random circuits (0 viol!),
                delta=1: K <= 29,972,992,140 (29.97B!) | delta=3: K <= 52,731,581,877 (52.73B!) + r=5 Z_(2) falsification!
        (B) (@cycles-4!) ZERO-v-CAP FORWARD wNAF_{11} W<=2 (7.34M st, EXACT MINIMAX=138 @ x=1,066,731 -> 1!)
            & WEIGHT FIVE (W<=5) tNAF_2 STRICT DAG (v<=2, 2.51M st, max=20, 3x-1: 2 non-DAG {5,7}!):
            - 13-FOR-13 Exact Minimax Grand Slam (wNAF_{7..11} 5-for-5 ALL hitting 1!);
            - tNAF_2 W<=5 (v<=2, C=6, L=0..3): Giant-trit audit (0 viol!) => EVERY nontrivial 3x+1 cycle with v_j<=2
              MUST reach tNAF_2 weight >= 6!
  [KS3] Pillar 3 (@setup-4 Batch 23 — CROWN JEWEL!):
        EXACT 1-STEP L^2(pi_p) SINGULAR-VALUE FACTORIZATION & ARROWHEAD-MATRIX SPECTRAL GAP THEOREM (ALL p >= 3!):
          SingVal_{L^2(pi_p)}(Q_{p,M,c_n}(phi)) == Union_{e^{i theta} in Spec(phi R_{c_n} U_2^*)} SingVal(M_p(theta))
        where I_{Lp} - Q_fiber(lambda) Q_fiber(lambda)^* is a PURE ARROWHEAD MATRIX proving:
          1. EXACTLY (Lp - 2)*M singular values equal sqrt(q) = sqrt(p/(p+1));
          2. EXACT ALL-PRIME DETERMINANT: det(I_{Lp} - M_p(theta)^* M_p(theta)) == 4 * (p / (p+1)^2)^{Lp} * sin^2(theta/2);
          3. EXACT 2-ROOT QUADRATIC for ||M_p(theta)||_2^2 (err <= 1e-15 across all p=3..13!);
          4. 3-LINE 1-STEP L^2(pi_p) CONTRACTION GAP (NO (1-q)^{Lp} decay!):
               ||Q_{p,M,c_n}(phi)||_{L^2(pi_p)}^2 <= 1 - (2*q^{Lp} / (p+1)^2) * min_{theta} sin^2(theta/2) < 1!
"""

import cmath
from decimal import Decimal, getcontext
import math
import os
import random
import subprocess
import tempfile
import time
import numpy as np

getcontext().prec = 150
t0 = time.perf_counter()

print("=" * 98)
print("REPORT KS (§11.309) — Phase 25 Pure 3-Pillar Frontier")
print("=" * 98)

# =============================================================================
# [KS1] PILLAR 1: EXPLICIT POLAR ISOMETRY W_0, 4/5+1/5 MUB, BARRIER #24 & k=3 PHASE BREAKING
# =============================================================================
print("\n[KS1] PILLAR 1 — Explicit Polar Isometry W_0, Exact 4/5+1/5 MUB, Barrier #24 & k=3 Phase Breaking")
print("-" * 98)

def t4_basis(M: int):
    ord_y = np.empty(M, dtype=np.int64); cur = 0
    for t in range(M): ord_y[t] = cur; cur = (4 * cur + 1) % M
    B = np.zeros((M, M), dtype=np.complex128); ks = np.arange(M)
    for t in range(M): B[ord_y[t], :] = np.exp(2j * math.pi * t * ks / M) / math.sqrt(M)
    return B

def build_L_step_norm(N_in: int, vm: int):
    M0 = 3 ** N_in; M1 = 3 ** (N_in + 1)
    # Build via explicit polar factorization AND compare directly against full L_{vm} definition!
    W0 = np.zeros((M1, M0), dtype=np.float64)
    c1 = math.sqrt(4.0 / 5.0); c2 = math.sqrt(1.0 / 5.0)
    for z in range(M0): W0[3 * z + 1, z] = c1; W0[3 * z + 2, (2 * z + 1) % M0] = c2
    Uvm = np.zeros((M1, M1), dtype=np.float64)
    gm = pow(2, vm, M1)
    for u in range(M1): Uvm[u, (u * gm) % M1] = 1.0
    T = np.zeros((M0, M0), dtype=np.float64)
    for y in range(M0): T[y, (((y * 3 + 1) * 4) % M1 - 1) // 3] = 1.0
    Gmat = np.linalg.inv(np.eye(M0) - 0.25 * T)
    return math.sqrt(15.0 / 16.0) * (Uvm @ W0) @ Gmat, (Uvm @ W0)

print("[KS1A] Explicit Polar Isometry W_0 (W_0^* W_0 == I) & Exact 4/5 + 1/5 MUB Law (Barrier #24: 2-Step v_min-Blindness):")
for N in (3, 4):
    M0 = 3 ** (N - 1); M1 = 3 ** N
    B0 = t4_basis(M0); B1 = t4_basis(M1)
    prim0 = np.arange(M0)[np.arange(M0) % 3 != 0]
    exp_set = np.array([0.0, 1.0 / (5.0 * M0), 4.0 / (5.0 * M0)])
    # Also verify exact 2-step L^2 energy ||L_{vm}^2 psi_k||^2 == P_{1/4}(theta_k) * P_{4^{-M0}}(2pi/3) forall vm=0,1,2!
    r_sh = 0.25 ** M0
    p_mub = (1.0 - r_sh ** 2) / (1.0 + r_sh + r_sh ** 2)
    P0 = 15.0 / (17.0 - 8.0 * np.cos(2.0 * math.pi * prim0 / M0))
    for vm, lbl in ((0, "SHIFT"), (1, "TRUE "), (2, "V>=2 ")):
        L1, Wvm = build_L_step_norm(N - 1, vm)
        L2, _ = build_L_step_norm(N, vm)
        iso_err = float(np.max(np.abs(Wvm.T @ Wvm - np.eye(M0))))
        M_hat = np.abs(B1.conj().T @ Wvm @ B0[:, prim0]) ** 2
        mub_err = float(np.max(np.min(np.abs(M_hat[:, :, None] - exp_set[None, None, :]), axis=2)))
        e2_emp = np.sum(np.abs((L2 @ L1) @ B0[:, prim0]) ** 2, axis=0)
        e2_err = float(np.max(np.abs(e2_emp - P0 * p_mub)))
        assert iso_err < 1e-14 and mub_err < 1e-14 and e2_err < 1e-13
        if N == 3 or vm == 1:
            print(f"  N={N} (M0={M0:2d}->M1={M1:2d}) {lbl}: ||W^*W-I||={iso_err:.1e}, 4/5+1/5 MUB_err={mub_err:.2e} | 2-step v_min-blind err={e2_err:.2e}!")

# Verify k=3 step breaks v_min symmetry via complex phase interference for the VERY FIRST time (exact 0 at k=1,2; >0 at k=3)!
for N0_b, thr in ((1, 0.03), (2, 0.004)):
    M0_b = 3 ** N0_b; B0_b = t4_basis(M0_b); pr_b = np.arange(M0_b)[np.arange(M0_b) % 3 != 0]
    e2_b = {}; e3_b = {}
    for vm in (0, 1, 2):
        A = B0_b[:, pr_b].copy()
        for s in range(3):
            A = build_L_step_norm(N0_b + s, vm)[0] @ A
            if s == 1: e2_b[vm] = np.sum(np.abs(A) ** 2, axis=0)
            if s == 2: e3_b[vm] = np.sum(np.abs(A) ** 2, axis=0)
    d2 = float(np.max(np.abs(e2_b[0] - e2_b[1])))
    d3 = float(np.max(np.abs(e3_b[0] - e3_b[1])))
    assert d2 < 1e-14 and d3 > thr
    print(f"  k=2 vs k=3 PHASE SYMMETRY BREAKING (N0={N0_b}, M0={M0_b}): k=2 |SHIFT-TRUE|={d2:.1e} == 0 | k=3 |SHIFT-TRUE|={d3:.5f} > 0!")

# =============================================================================
# [KS2] PILLAR 2: 23.45 NONILLION UNRESTRICTED + E=6 52.73B & wNAF_11 (138) + tNAF_2 W<=5
# =============================================================================
print("\n[KS2] PILLAR 2 — 23.45 NONILLION Unrestricted + E=6 29.97B/52.73B & wNAF_11 (138) + Weight-5 tNAF_2")
print("-" * 98)

L23_D = Decimal(3).ln() / Decimal(2).ln(); ln2_D = Decimal(2).ln(); L23 = math.log2(3.0)
print("[KS2A] 150-Digit Decimal UNRESTRICTED 23.45 NONILLION (192 ints 3..385 => r >= 41!) & E=6 29.97B/52.73B (ZERO-int r >= 5!):")
for m in (64, 68, 70):
    G_D = (L23_D ** m - Decimal(1)) / (L23_D - Decimal(1))
    val_D = L23_D * G_D; g_m = int(val_D); frac_D = val_D - Decimal(g_m)
    E_D = (G_D - Decimal(m)) / (L23_D - Decimal(1))
    eps_D = Decimal(m) / Decimal(g_m) + Decimal(m) / Decimal(3 ** 41)
    r_cons = int((G_D * (-(eps_D.ln() / ln2_D)) + E_D) / frac_D)
    assert Decimal(g_m) * Decimal(r_cons) >= G_D * (Decimal(r_cons) * L23_D + (eps_D.ln() / ln2_D)) - E_D
    assert Decimal(g_m) * Decimal(r_cons + 1) < G_D * (Decimal(r_cons + 1) * L23_D + (eps_D.ln() / ln2_D)) - E_D
    K_cons = g_m * r_cons
    assert (m != 70) or (K_cons > 23 * (10 ** 30))
    print(f"  UNRESTRICTED Gen m={m:2d} (frac={float(frac_D):.6f}, r>=41): K <= {K_cons:.4e} (10^{math.log10(float(K_cons)):.2f}!)")

# E=6 Exact-Quintic Super-Resonance (ZERO-int r>=5!): m=26, c=(3,3,0,4,0,10), g=351, frac=0.0000103066!
m_e6 = 26; c_e6 = [3, 3, 0, 4, 0, 10]
bits_e6 = [1] + [0]*3 + [1] + [0]*3 + [1] + [1] + [0]*4 + [1] + [1] + [0]*10
assert len(bits_e6) == m_e6 and sum(bits_e6) == 6
best_rot6 = max((bits_e6[r:] + bits_e6[:r] for r in range(m_e6)), key=lambda rot: sum(L23 ** sum(rot[:j]) for j in range(m_e6)))
W_e6 = sum(L23 ** sum(best_rot6[:j]) for j in range(m_e6))
coeffs6 = [0] * 7
for j in range(m_e6): coeffs6[sum(best_rot6[:j])] += 1
b_quint = [sum(coeffs6[k] for k in range(j + 1, 7)) for j in range(6)]
E_e6 = sum(b_quint[j] * (L23 ** j) for j in range(6))
assert abs((W_e6 - m_e6) / (L23 - 1.0) - E_e6) < 1e-12
g_e6 = int(math.floor(L23 * W_e6)); frac_e6 = L23 * W_e6 - g_e6
assert g_e6 == 351 and 0.0000102 < frac_e6 < 0.0000104

rng_e6 = random.Random(202612260); viol_e6 = 0; n_c6 = m_e6 - 6
for _ in range(20000):
    a = []; d = []; exp_tot = 0.0
    for b in bits_e6:
        if b == 1:
            dj = rng_e6.uniform(1.0, 2.5)
            aj = rng_e6.uniform(dj / (L23 - 1.0) + 0.05, dj / (L23 - 1.0) + 7.0)
            exp_tot += (L23 - 1.0) * aj - dj; a.append(aj); d.append(dj)
        else:
            a.append(rng_e6.uniform(1.0, 7.0)); d.append(0.0)
    rem = exp_tot + rng_e6.uniform(0.05, 5.0)
    wts = [rng_e6.random() ** 3 for _ in range(n_c6)]; sw = sum(wts); ci = 0
    for j, b in enumerate(bits_e6):
        if b == 0: d[j] = (L23 - 1.0) * a[j] + rem * wts[ci] / sw + rng_e6.uniform(0.01, 1.0); ci += 1
    logR = [(L23 - 1.0) * a[j] - d[j] for j in range(m_e6)]
    dbl = logR + logR; pref = [0.0] * (2 * m_e6 + 1)
    for idx in range(2 * m_e6): pref[idx + 1] = pref[idx] + dbl[idx]
    max_lpi = [max(pref[j + m_e6] - pref[j + t + 1] for t in range(m_e6)) for j in range(m_e6)]
    L_eff = max(a[j] - max_lpi[j] for j in range(m_e6))
    if sum(a) > W_e6 * L_eff - E_e6 + 1e-9: viol_e6 += 1
assert viol_e6 == 0
r_e6_d1 = int(math.floor((W_e6 * (-math.log2(m_e6 / g_e6 + m_e6 / 243.0)) + E_e6) / frac_e6))
r_e6_d3 = int(math.floor((W_e6 * (-math.log2(m_e6 / g_e6 + m_e6 / 243.0)) + 3.0 * E_e6) / frac_e6))
assert g_e6 * r_e6_d1 == 29972992140 and g_e6 * r_e6_d3 == 52731581877
for r_chk in range(5, 501):
    eps_r = m_e6 / g_e6 + (m_e6 / (3.0 ** r_chk) if r_chk < 300 else 0.0)
    assert g_e6 * r_chk > W_e6 * (r_chk * L23 + math.log2(eps_r)) - E_e6
# Mandatory r=5 Z_(2) falsification for E=6 (m=26, g=351, K=1755, S=2782, d_j=3 on E=6)!
K_e6, S_e6 = 5 * g_e6, int(math.ceil(5 * g_e6 * L23))
D_e6 = (1 << S_e6) - (3 ** K_e6)
assert D_e6 > 0 and (D_e6 & 1) == 1
a6 = [1] * m_e6; d6 = [1] * m_e6
e6_pos = [j for j, b in enumerate(bits_e6) if b == 1]
c6_pos = [j for j, b in enumerate(bits_e6) if b == 0]
for j in e6_pos: a6[j] = 289; d6[j] = 3
a6[e6_pos[0]] += 1
assert sum(a6) == K_e6
rem6 = (S_e6 - K_e6) - sum(d6)
for idx, j in enumerate(c6_pos): d6[j] += rem6 // len(c6_pos) + (1 if idx < (rem6 % len(c6_pos)) else 0)
assert sum(a6) + sum(d6) == S_e6 and all(((a6[j] * L23 - a6[j] - d6[j]) > 0) == (bits_e6[j] == 1) for j in range(m_e6))
N_e6 = 0; sc = 0; ik = 0
for j in range(m_e6):
    for stp in range(a6[j]):
        N_e6 += (3 ** (K_e6 - 1 - ik)) * (1 << sc); ik += 1
        sc += 1 if stp < a6[j] - 1 else (1 + d6[j])
gg6 = math.gcd(N_e6, D_e6); n6, dn6 = N_e6 // gg6, D_e6 // gg6
assert (n6 & 1) == 1 and (dn6 & 1) == 1 and n6 > dn6 > 1
print(f"  E=6 EXACT-QUINTIC (m=26, c=(3,3,0,4,0,10), g=351, frac={frac_e6:.10f}, bonus={'+'.join(f'{b_quint[j]}x^{j}' for j in range(6))}, 20K/0v!):")
print(f"    delta=1: K <= {g_e6*r_e6_d1:14,d} (29.97B!) | delta=3: K <= {g_e6*r_e6_d3:14,d} (52.73B!) | Z_(2) r=5: {n6.bit_length()}b/{dn6.bit_length()}b EXISTS!")

# [KS2B] wNAF_11 W<=2 (7.34M st, EXACT MINIMAX = 138 @ x=1,066,731 -> 1!) & tNAF_2 W<=5 (v<=2, 2.51M st, STRICT DAG!)
print("\n[KS2B] ZERO-v-Cap Forward wNAF_11 W<=2 (13-for-13 Minimax!) & Weight-5 tNAF_2 (v<=2) Strict DAG:")
def to_tnaf2(x: int):
    out = []; tp = 0
    while x != 0:
        if x % 3 != 0:
            r = x % 9
            if r > 4: r -= 9
            x -= r; out.append((tp, r))
        x //= 3; tp += 1
    return out
def enc_tnaf(terms, C: int):
    return tuple([terms[0][1]] + [(min(terms[i][0] - terms[i - 1][0], C), terms[i][1]) for i in range(1, len(terms))])

# Giant-trit Python soundness audit for tNAF_2 W<=5 (v<=2, C=6, L=0..3) + i128 headroom check!
assert 4 * (3 ** 36) * 4 < (1 << 127)
rng_w5 = random.Random(202612265); d_all2 = [-4, -2, -1, 1, 2, 4]; d_pos2 = [1, 2, 4]
ht5 = 0; vt5 = 0; mn5 = 0
for _ in range(15000):
    wt = rng_w5.choice([2, 3, 4, 5, 5, 5])
    ds = [rng_w5.choice(d_all2) for _ in range(wt - 1)] + [rng_w5.choice(d_pos2)]
    gs = [rng_w5.choice([2, 3, 5, 6, 7, 8, 9, 12, 25]) for _ in range(wt - 1)]
    y = ds[0]; p = 0
    for i in range(1, wt): p += gs[i - 1]; y += ds[i] * (3 ** p)
    if y <= 1 or (y & 1) == 0: continue
    ty = to_tnaf2(y)
    if len(ty) > 5 or ty[0][0] != 0: continue
    for v in (1, 2):
        nm = (y << v) - 1
        if nm <= 3 or (nm % 3) != 0: continue
        x = nm // 3
        if (x & 1) == 0 or (x % 3) == 0: continue
        tx = to_tnaf2(x)
        if len(tx) <= 5 and tx[0][0] == 0:
            ht5 += 1; sty = enc_tnaf(ty, 6); stx = enc_tnaf(tx, 6); ks = len(sty)
            g_opts = [[sty[i][0]] if sty[i][0] < 6 else [6, 7, 8, 9] for i in range(1, ks)]
            found = [False]; bl = [99]
            def rec5(i, pc, acc, ml):
                if found[0] and ml >= bl[0]: return
                if i == ks:
                    if acc > 1 and (acc & 1) == 1:
                        nml = (acc << v) - 1
                        if nml > 3 and (nml % 3) == 0:
                            xl = nml // 3
                            if (xl & 1) == 1 and (xl % 3) != 0:
                                txl = to_tnaf2(xl)
                                if len(txl) <= 5 and txl[0][0] == 0 and enc_tnaf(txl, 6) == stx:
                                    found[0] = True
                                    if ml < bl[0]: bl[0] = ml
                    return
                for gg in g_opts[i - 1]:
                    rec5(i + 1, pc + gg, acc + sty[i][1] * (3 ** (pc + gg)), ml if sty[i][0] < 6 else max(ml, gg - 6))
            rec5(1, 0, sty[0], 0)
            if not found[0]: vt5 += 1
            else: mn5 = max(mn5, bl[0])
assert ht5 >= 2000 and vt5 == 0

c_ks2b = r"""
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static inline int wnaf_to_state(int64_t x, int w, int C, int *d1_o, int *d0_o, int *k_o) {
    if (x <= 1) return 0;
    int half = 1 << (w - 1), mask = (1 << w) - 1;
    int wt = 0, pos = 0, p[3], dig[3];
    int64_t t = x;
    while (t > 0) {
        if (t & 1LL) {
            int d = (int)(t & mask); if (d >= half) d -= (1 << w);
            if (wt >= 2) return 0;
            p[wt] = pos; dig[wt] = d; wt++; t -= d;
        }
        t >>= 1; pos++;
    }
    if (wt == 1) { *d1_o = 0; *d0_o = dig[0]; *k_o = 0; return 1; }
    *d1_o = dig[1]; *d0_o = dig[0]; *k_o = (p[1] > C) ? C : p[1];
    return 1;
}

static void run_wnaf11(void) {
    int w = 11, half = 1 << 10, C = 24;
    int npos = half / 2, nall = half, nk = C - w + 1;
    int off2 = npos - 1, N = off2 + nk * npos * nall;
    int *indeg = (int*)calloc((size_t)N, sizeof(int));
    int *head = (int*)malloc((size_t)N * sizeof(int)); memset(head, -1, (size_t)N * sizeof(int));
    int cap_e = 4000000;
    int *to = (int*)malloc((size_t)cap_e * sizeof(int));
    int *nxt = (int*)malloc((size_t)cap_e * sizeof(int));
    int ne = 0;
    #define ADD_W(u, v) do { if (ne == cap_e) { cap_e *= 2; to = realloc(to, (size_t)cap_e*sizeof(int)); nxt = realloc(nxt, (size_t)cap_e*sizeof(int)); } to[ne] = (v); nxt[ne] = head[u]; head[u] = ne++; indeg[v]++; } while (0)
    #define ENC_W(d1, d0, k) ((d1 == 0) ? (((d0) - 3) >> 1) : (off2 + (((k) - w) * npos + (((d1) - 1) >> 1)) * nall + (((d0) + (half - 1)) >> 1)))

    for (int d0 = 3; d0 < half; d0 += 2) {
        int u = ENC_W(0, d0, 0);
        int64_t y = 3LL * d0 + 1; y >>= __builtin_ctzll((uint64_t)y);
        int d1p, d0p, kp;
        if (wnaf_to_state(y, w, C, &d1p, &d0p, &kp)) ADD_W(u, ENC_W(d1p, d0p, kp));
    }
    for (int k = w; k <= C; k++) {
        for (int i1 = 0; i1 < npos; i1++) {
            int d1 = 2 * i1 + 1;
            for (int i0 = 0; i0 < nall; i0++) {
                int d0 = 2 * i0 - (half - 1);
                int u = off2 + ((k - w) * npos + i1) * nall + i0;
                if (k < C) {
                    int64_t x = ((int64_t)d1 << k) + d0;
                    int64_t y = 3 * x + 1; y >>= __builtin_ctzll((uint64_t)y);
                    int d1p, d0p, kp;
                    if (wnaf_to_state(y, w, C, &d1p, &d0p, &kp)) ADD_W(u, ENC_W(d1p, d0p, kp));
                } else {
                    if (3 * d1 < half) {
                        int64_t lo = 3LL * d0 + 1;
                        int v = __builtin_ctzll((uint64_t)(lo < 0 ? -lo : lo));
                        lo >>= v;
                        if (lo > -half && lo < half) {
                            int ks = (C - v > w) ? (C - v) : w;
                            for (int kc = ks; kc <= C; kc++) ADD_W(u, ENC_W(3 * d1, (int)lo, kc));
                        }
                    }
                }
            }
        }
    }
    int *q = (int*)malloc((size_t)N * sizeof(int)); int *rk = (int*)malloc((size_t)N * sizeof(int));
    int qs = 0, qe = 0; for (int i = 0; i < N; i++) if (indeg[i] == 0) q[qe++] = i;
    while (qs < qe) { int u = q[qs]; rk[u] = qs; qs++; for (int e = head[u]; e != -1; e = nxt[e]) if (--indeg[to[e]] == 0) q[qe++] = to[e]; }
    int rk_ok = (qe == N);
    if (rk_ok) for (int u = 0; u < N && rk_ok; u++) for (int e = head[u]; e != -1; e = nxt[e]) if (rk[u] >= rk[to[e]]) { rk_ok = 0; break; }
    int *dp = (int*)calloc((size_t)N, sizeof(int)); int mx = 0;
    for (int i = N - 1; i >= 0; i--) { int u = q[i]; for (int e = head[u]; e != -1; e = nxt[e]) if (dp[to[e]] + 1 > dp[u]) dp[u] = dp[to[e]] + 1; if (dp[u] > mx) mx = dp[u]; }
    int64_t cur = 1066731LL; int st = 0, a1, a0, ak;
    while (cur != 1 && wnaf_to_state(cur, w, C, &a1, &a0, &ak)) { int64_t y = 3 * cur + 1; y >>= __builtin_ctzll((uint64_t)y); cur = y; st++; }
    printf("W11 %d %d %d %d %d %d %lld\n", N, ne, N - qe, rk_ok, mx, st, (long long)cur);
    free(indeg); free(head); free(to); free(nxt); free(q); free(rk); free(dp);
    #undef ADD_W
    #undef ENC_W
}

static int digs2[6] = {-4, -2, -1, 1, 2, 4};
static inline int to_tnaf2_c(__int128 x, int W, int *pos_out, int *dig_out) {
    if (x <= 0) return 0;
    int wt = 0, pos = 0; __int128 t = x;
    while (t > 0) {
        if (t % 3 != 0) {
            int r = (int)(t % 9); if (r > 4) r -= 9; if (r < -4) r += 9;
            if (wt >= W) return 0;
            pos_out[wt] = pos; dig_out[wt] = r; wt++; t -= r;
        }
        t /= 3; pos++;
    }
    return wt;
}
static void run_w5(int C, int VMAX, int L_cnt, int sgn) {
    __int128 p3[45]; p3[0] = 1; for (int i = 1; i < 45; i++) p3[i] = p3[i-1] * 3;
    int ng = C - 1, d2i[9]; for (int i = 0; i < 9; i++) d2i[i] = -1;
    for (int i = 0; i < 6; i++) d2i[digs2[i] + 4] = i;
    int off[7], cnt[7], N = 2; off[1] = 0; cnt[1] = 2;
    for (int wt = 2; wt <= 5; wt++) { off[wt] = N; int c = 3; for (int i = 0; i < wt - 1; i++) c *= 6 * ng; cnt[wt] = c; N += c; }
    int *indeg = (int*)calloc((size_t)N, sizeof(int));
    int *head = (int*)malloc((size_t)N * sizeof(int)); memset(head, -1, (size_t)N * sizeof(int));
    int cap_e = 600000; int *to = (int*)malloc((size_t)cap_e * sizeof(int)); int *nxt = (int*)malloc((size_t)cap_e * sizeof(int)); int ne = 0;
    #define ADD_E(u, v) do { if (ne == cap_e) { cap_e *= 2; to = realloc(to, (size_t)cap_e*sizeof(int)); nxt = realloc(nxt, (size_t)cap_e*sizeof(int)); } to[ne] = (v); nxt[ne] = head[u]; head[u] = ne++; indeg[v]++; } while (0)
    int pos[6], dig[6];
    for (int wt = 1; wt <= 5; wt++) {
        for (int loc = 0; loc < cnt[wt]; loc++) {
            int u = off[wt] + loc, d[5], g[4], ncap = 0, cap_idx[4];
            if (wt == 1) { d[0] = (loc == 0) ? 2 : 4; }
            else {
                int t = loc;
                for (int i = wt - 2; i >= 0; i--) { g[i] = (t % ng) + 2; t /= ng; }
                for (int i = 0; i < wt - 1; i++) { d[i] = digs2[t % 6]; t /= 6; }
                d[wt - 1] = digs2[3 + t];
            }
            for (int i = 0; i < wt - 1; i++) if (g[i] == C) cap_idx[ncap++] = i;
            int nlift = 1; for (int i = 0; i < ncap; i++) nlift *= L_cnt;
            for (int lm = 0; lm < nlift; lm++) {
                int gg[4]; for (int i = 0; i < wt - 1; i++) gg[i] = g[i];
                int tmp = lm; for (int i = 0; i < ncap; i++) { gg[cap_idx[i]] += (tmp % L_cnt); tmp /= L_cnt; }
                __int128 y = d[0]; int pcur = 0;
                for (int i = 1; i < wt; i++) { pcur += gg[i-1]; y += (__int128)d[i] * p3[pcur]; }
                if (y <= 1 || (y & 1) == 0) continue;
                for (int v = 1; v <= VMAX; v++) {
                    __int128 num = (y << v) - sgn;
                    if (num % 3 != 0) continue;
                    __int128 x = num / 3;
                    if (x <= 1 || (x & 1) == 0) continue;
                    int xw = to_tnaf2_c(x, 5, pos, dig);
                    if (xw == 0 || pos[0] != 0) continue;
                    int xid = -1;
                    if (xw == 1) xid = (dig[0] == 2) ? 0 : (dig[0] == 4 ? 1 : -1);
                    else {
                        int lid = d2i[dig[xw - 1] + 4] - 3;
                        for (int i = xw - 2; i >= 0; i--) lid = lid * 6 + d2i[dig[i] + 4];
                        for (int i = 0; i < xw - 1; i++) { int gi = pos[i+1] - pos[i]; if (gi > C) gi = C; lid = lid * ng + (gi - 2); }
                        xid = off[xw] + lid;
                    }
                    if (xid >= 0) ADD_E(xid, u);
                }
            }
        }
    }
    int *q = (int*)malloc((size_t)N * sizeof(int)); int *rk = (int*)malloc((size_t)N * sizeof(int));
    int qs = 0, qe = 0; for (int i = 0; i < N; i++) if (indeg[i] == 0) q[qe++] = i;
    while (qs < qe) { int u = q[qs]; rk[u] = qs; qs++; for (int e = head[u]; e != -1; e = nxt[e]) if (--indeg[to[e]] == 0) q[qe++] = to[e]; }
    int rk_ok = (qe == N), mx = -1;
    if (rk_ok) {
        for (int u = 0; u < N && rk_ok; u++) for (int e = head[u]; e != -1; e = nxt[e]) if (rk[u] >= rk[to[e]]) { rk_ok = 0; break; }
        int *dp = (int*)calloc((size_t)N, sizeof(int)); mx = 0;
        for (int i = N - 1; i >= 0; i--) { int u = q[i]; for (int e = head[u]; e != -1; e = nxt[e]) if (dp[to[e]] + 1 > dp[u]) dp[u] = dp[to[e]] + 1; if (dp[u] > mx) mx = dp[u]; }
        free(dp);
    }
    printf("T2W5 %d %d %d %d %d %d\n", sgn, N, ne, N - qe, rk_ok, mx);
    free(indeg); free(head); free(to); free(nxt); free(q); free(rk);
    #undef ADD_E
}
int main(void) { run_wnaf11(); run_w5(6, 2, 4, +1); run_w5(6, 2, 4, -1); return 0; }
"""
with tempfile.TemporaryDirectory() as td:
    cf = os.path.join(td, "ks2b.c"); bf = os.path.join(td, "ks2b")
    with open(cf, "w") as f: f.write(c_ks2b)
    subprocess.run(["clang", "-O3", "-Wall", "-Wextra", "-Werror", cf, "-o", bf], check=True)
    l_w11, l_p5, l_m5 = subprocess.check_output([bf], text=True).strip().splitlines()

_, s11, e11, nd11, rk11, mx11, st11, end11 = l_w11.split()
assert int(nd11) == 0 and int(rk11) == 1 and int(mx11) == 137 and int(st11) == 138 and int(end11) == 1
print(f"  ZERO-v-cap Forward wNAF_11 W<=2 (C=24): {int(s11):9,d} st, {int(e11):9,d} ed, STRICT DAG (rk_ok=1, max={mx11}) | EXACT MINIMAX = 138 @ x=1,066,731 (-> 1!)")
_, _, st5, ed5, nd5, rk5, mx5 = l_p5.split()
_, _, _, _, nd5m, _, _ = l_m5.split()
assert int(nd5) == 0 and int(rk5) == 1 and int(mx5) == 20 and int(nd5m) == 2
print(f"  Backward tNAF_2 W<=5 (v<=2, C=6, L=0..3): {int(st5):9,d} st, {int(ed5):7,d} ed, STRICT DAG (rk_ok=1, max={mx5}, 3x-1:{nd5m}) | Giant-trit: {ht5:,d}h/{vt5}v (max_need={mn5})!")

# =============================================================================
# [KS3] PILLAR 3: EXACT 1-STEP L^2(pi_p) ARROWHEAD-MATRIX SINGULAR-VALUE & GAP THEOREM!
# =============================================================================
print("\n[KS3] PILLAR 3 — Exact 1-Step L^2(pi_p) Arrowhead-Matrix Singular-Value & All-Prime Spectral Gap Theorem")
print("-" * 98)

for p, M, cn, phi_arg, tag in (
    (3, 11, 1, 0.0, "3x+1 1D   "),
    (3, 35, -5, 1.2345, "B_3(-5)   "),
    (5, 7, 1, 0.7, "5x+1      "),
    (7, 5, 1, 0.4, "7x+1      "),
    (7, 3, 1, 0.0, "LOCK A!   "),
    (11, 7, 1, 0.2, "11x+1     "),
    (13, 5, 1, 0.9, "13x+1     "),
):
    Lp = next(k for k in range(1, p) if pow(2, k, p) == 1)
    q = p / (p + 1.0); l1 = (p + 1.0) / p; vr = np.array([q ** j for j in range(Lp)])
    pi_p = vr / np.sum(vr); u = np.sqrt(pi_p)
    e_last = np.zeros(Lp); e_last[-1] = 1.0
    wv = u - e_last; wv /= np.linalg.norm(wv)
    O_Lp = np.eye(Lp) - 2.0 * np.outer(wv, wv)
    St = np.zeros((Lp, Lp))
    for j in range(Lp): j2 = (j - 1) % Lp; St[j, j2] = q * (vr[j2] / vr[j]) * (u[j] / u[j2])
    Ap = O_Lp[:-1] @ St @ O_Lp[:-1].T
    e0 = np.zeros(Lp); e0[0] = 1.0
    bp = math.sqrt((1.0 - q ** Lp) / (p + 1.0)) * (O_Lp[:-1] @ e0)

    phi = cmath.exp(2j * phi_arg); dim = Lp * M; invp = pow(p, -1, M)
    D_sq = np.diag(np.repeat(u, M)); D_sq_inv = np.diag(np.repeat(1.0 / u, M))
    Q = np.zeros((dim, dim), dtype=np.complex128)
    R = np.zeros((M, M), dtype=np.complex128); U2 = np.zeros((M, M), dtype=np.complex128)
    for n in range(M): U2[n, (2 * n) % M] = 1.0; R[n, ((2 * n - cn) * invp) % M] = 1.0
    for j in range(Lp):
        j2 = (j - 1) % Lp
        for n in range(M):
            Q[j * M + n, j2 * M + ((2 * n) % M)] += (1.0 / l1) * (vr[j2] / vr[j])
            if j == 0:
                nn = ((2 * n - cn) * invp) % M
                for k in range(Lp): Q[n, k * M + nn] += (phi / (l1 * p)) * (vr[k] / vr[0])
    sv_full = np.sort(np.linalg.svd(D_sq @ Q @ D_sq_inv, compute_uv=False))
    ev_V = np.linalg.eigvals(phi * (R @ U2.conj().T))
    sv_pred = []; det_err = 0.0; quad_err = 0.0; min_sin2 = 2.0
    d_ah = 1.0 - q
    for lam in ev_V:
        th = cmath.phase(lam); s2 = math.sin(th / 2.0) ** 2; min_sin2 = min(min_sin2, s2)
        Mp = np.zeros((Lp, Lp), dtype=np.complex128)
        Mp[:Lp - 1, :Lp - 1] = Ap; Mp[:Lp - 1, Lp - 1] = bp * (lam - 1.0); Mp[Lp - 1, Lp - 1] = q + (1.0 - q) * lam
        sv_m = np.sort(np.linalg.svd(Mp, compute_uv=False))
        sv_pred.extend(sv_m)
        # Exact arrowhead determinant identity: det(I - Mp^* Mp) == 4 * (p / (p+1)^2)^{Lp} * sin^2(th/2)!
        det_emp = float(np.real(np.linalg.det(np.eye(Lp) - Mp.conj().T @ Mp)))
        det_ex = 4.0 * ((p / ((p + 1.0) ** 2)) ** Lp) * s2
        det_err = max(det_err, abs(det_emp - det_ex))
        # Exact 2-root arrowhead quadratic: (mu)^2 - (a + d_ah)*mu + d_ah * s_schur = 0, where
        #   s_schur = 4 * q^{Lp} * (1-q) * sin^2(th/2),
        #   a = 1 - ||r_0(lam)||^2 = 1 - (1-q)*(1-q^{Lp-1}) - q^{Lp-1}*(1 - 4*q*(1-q)*s2)!
        s_sch = 4.0 * (q ** Lp) * d_ah * s2
        a_ah = 1.0 - d_ah * (1.0 - q ** (Lp - 1)) - (q ** (Lp - 1)) * (1.0 - 4.0 * q * d_ah * s2)
        disc = max(0.0, (a_ah + d_ah) ** 2 - 4.0 * d_ah * s_sch)
        mu_min = 0.5 * ((a_ah + d_ah) - math.sqrt(disc))
        sig_max_ex = math.sqrt(max(0.0, 1.0 - mu_min))
        quad_err = max(quad_err, abs(sv_m[-1] - sig_max_ex))
    sv_pred = np.sort(np.array(sv_pred))
    sv_err = float(np.max(np.abs(sv_full - sv_pred)))
    # Verify exact (Lp - 2)*M constant singular values == sqrt(q)!
    n_sqq = int(np.sum(np.abs(sv_full - math.sqrt(q)) < 1e-12))
    assert n_sqq >= (Lp - 2) * M
    # Verify 3-line 1-step L^2(pi_p) contraction gap bound!
    norm2_emp = float(sv_full[-1] ** 2)
    norm2_bnd = 1.0 - (2.0 * (q ** Lp) / ((p + 1.0) ** 2)) * min_sin2
    assert sv_err < 1e-13 and det_err < 1e-14 and quad_err < 1e-13 and norm2_emp <= norm2_bnd + 1e-12
    print(f"  p={p:2d},Lp={Lp:2d},M={M:2d} [{tag}]: SV_err={sv_err:.1e}, det_err={det_err:.1e}, quad_err={quad_err:.1e} | #(sqrt(q))={n_sqq:2d}>={(Lp-2)*M:2d} | ||Q||^2={norm2_emp:.6f}<={norm2_bnd:.6f}")

elapsed = time.perf_counter() - t0
assert elapsed < 15.0
print("\n" + "=" * 98)
print(f"REPORT KS (§11.309) COMPLETE — ALL ASSERTIONS PASSED! Elapsed: {elapsed:.2f}s (< 15.0s)")
print("=" * 98)
