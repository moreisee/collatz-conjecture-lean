r"""
REPORT NV (§11.390 — Phase 25 Wave 11) — Answering #2472.

[NV3A / NV1] PILLAR 3/1 — EXACT OPTIMAL UNIFORM RENYI-2 CONTRACTION OVER ALL 3Z-VOID LAWS, BARRIER #71,
             AND KAKUTANI LOCAL HELLINGER DEFECTS (L = 1..16):
  1. 3-Adic Level-Block Decomposition. For the m-step affine splitting X_{k+m} = r + 3^m((2^{-S} X_k + c) mod 3^k),
     write E_{k+m}/(E_m E_k) = <p, Q p>/<p, p> with Q = sum_r w_r T_r^T T_r (w_r = P(X_m = r)^2 / Coll_m) and
     p supported on units. Every T_r is a mixture of affine bijections x -> 2^{-S} x + c, which permute mod-3^j
     fibres, so T_r, T_r^T and the units projector (multiplication by a level-1 indicator) all commute with
     every conditional expectation E_j. Hence Q_u = P_u Q P_u is BLOCK-DIAGONAL on
        l^2(units mod 3^k) = V_1 (+) W_2 (+) ... (+) W_k   (W_j = level-j functions with zero level-(j-1) mean),
     and the OPTIMAL uniform constant theta_m^opt(k) := sup_{p 3Z-void on Z/3^k} E_{k+m}/(E_m E_k)
     equals max(lambda(V_1), max_j lambda(W_j)). lambda(W_j) depends only on j (lift invariance), and the
     Perron eigenvector is nonnegative (Q has nonnegative entries), so the sup is attained by a probability law.
  2. Numerics (TRUE 1.00): theta_m^opt(k) = lambda(V_1) for every k <= 5 (dense) and the deep blocks satisfy
     lambda(W_j) < lambda(V_1) for all j checked (m = 1: j <= 7, gap to 17/21 shrinks ~ 9^{-j}; m = 2: j <= 8).
     At m = 1, lambda(V_1) = 17/21 = theta_1^void: the NT/NU level-1 bound is EXACTLY OPTIMAL. For m >= 2,
     lambda(V_1) < theta_m^void (0.758724 vs 0.772719; 0.732913 vs 0.756385). Whether sup_j lambda(W_j) stays
     below lambda(V_1) for m >= 2 is OPEN (m = 2 blocks still rise at j = 8).
  3. Barrier #71 (lift barrier). Any bound E_{k+m} <= theta E_m E_k that holds uniformly over 3Z-void laws needs
     theta >= lambda_1(m) := lambda(V_1) (attained by the lift of the 2-dim Perron vector). lambda_1(m) decreases
     toward 2/3 (Barrier #70) from above: TRUE 0.8095, 0.7587, 0.7329, 0.7166, 0.7059, 0.6985, 0.6932, 0.6894.
  4. Dominance (honest correction). Since D_2 is subadditive (NT3A, formalized in Wave 41), Fekete directly
     gives d_2 >= 1 - ln(E_L)/(L ln 3) for every computed L. At L = 16 this beats the best value any uniform
     3Z-void route can reach at m <= 8 (1 - log_3(lambda_1(m) E_m)/m). So the theta-route is not the path to
     Wall 1. Also, E_L grows roughly linearly, which points to d_2 = 1 and mu not in L^2, and d_2 says nothing
     about whether mu is in L^q for q < 2.
  5. Kakutani local defects. With a_L = E_lambda[sqrt(h_L)], the EXACT product form a_L = prod_j (1 - eta_j) needs
     eta_j := 1 - a_j/a_{j-1}, which averages the local Bhattacharyya defect under the sqrt(mu*lambda)
     (geometric-mean) weighting, NOT under mu_{j-1}. The mu-weighted defect eta_j^mu satisfies the PROVEN
     per-state Pinsker bound eta_j^mu <= delta_j/2, verified for every j; the second-order ratio
     eta^mu/(Var_d(3P)/8) tends to about 0.98-1.01. Cumulative -2 ln a_L <= F(L) is verified.
     Local decay exponent p_j = -d ln eta_j / d ln j: TRUE 1.59 -> 2.15 and V>=2 1.64 -> 2.27 (rising, consistent
     with sum eta_j < inf); SHIFT falls 1.26 -> 0.99 with j*eta_j flattening at 0.0480 (consistent with
     a_L ~ L^{-0.048} -> 0, i.e. singularity). L <= 16 is too short to decide either case. Note
     a_inf > 0 only rules out mu _|_ lambda, which is weaker than mu << lambda.

[NV2A] PILLAR 2 — CONVERGENT-AMPLIFIED LINEAR CERTIFICATES: CEILING THEOREM + REAL-CYCLE FALSIFICATION:
  - CONDITIONAL SCOPE: every K-bound here assumes the chosen primes divide D = 2^S - q^K. Cycle existence
    alone does NOT force this, so these bounds apply only to cycles whose D is divisible by those primes.
  - For a lower convergent v/u < log2 q, with g_{u,v} := gcd(E, |u S_0 - v M_q|), we get
    u S - v K in g_{u,v} Z_{>0} and K >= g_{u,v} / (u log2(q + 1/x_min) - v).
  - CEILING THEOREM: every such certificate follows from the same two constraints (lattice + AM-GM window),
    so no (u, v) can beat the exact lattice-window minimum K_min. Verified on all headline triples. At
    x_min = 3 the window width log2(10/3) - log2 3 = 0.152 caps 3x+1 at K_min = 288,600 for (1009, 4621, 5521).
    The coordinator's 10^7 target is impossible at x_min = 3 and needs much larger x_min (parametric table).
  - REAL-CYCLE FALSIFICATION (sharpness): 5x+1 {1,3} (D = 7), 5x+1 {13,33,83} and {17,43,27} (D = 3), and 3x-1
    {17,...,91} (D = 139, K = 7, S = 11) all satisfy the lattice congruences, and in each case the exact
    lattice-window K_min equals the actual cycle length K. The machinery is sharp, not vacuous.

[NV2B] PILLAR 2 — EXACT q-INDEPENDENT WAVE-VALUATION PAIR LAW & SIGN-DUAL CYCLE BUDGET:
  - For r odd mod 2^k with b = v_2(r - 1) and e = v_2(r + 2^b - 1) (qx+1), and dually b = v_2(r + 1),
    e = v_2(r - 2^b + 1) (qx-1): N_k(b, A') = #{r : exact (b, A' = e - b)} = 2^{k-1-b-A'} for b + A' <= k-1,
    for EVERY odd q and both signs (verified k = 3..14). The law does not depend on q; q enters only through
    the weights below.
  - Sign-dual budget: an N+ cycle of qx+1 needs sum_j w_j > 0, and one of qx-1 needs sum_j w_j < 0, where
    w = b - (log2 q - 1) A'. Under r -> -r the classes (b, A') match exactly. Exact limiting class mass:
    P(w > 0) = sum_{A'} 2^{-A'} 2^{-floor(c A')}, with c = log2 q - 1.
  - Karp max/min mean weight on the exact skeleton (q = 3, k = 3, 4, 5): the extremes are pure classes, giving
    max = (k-2) - c and min = 1 - c(k-2). At k = 3 only class (1,1) is exact, so every exact-skeleton cycle is
    qx-1-forbidden. For k >= 4 both signs stay open, so the 2^k-adic skeleton alone cannot kill either sign
    (realized by {1} for + and {5,7} for -).
    The same budget explains why pure {r_8^+ = 7} is empty while {r_8^- = 1} carries {5, 7}.
"""

import math
import os
import subprocess
import tempfile
import time

import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

T_START = time.time()
print("=" * 130)
print("REPORT NV (§11.390 — Optimal Uniform 3Z-Void Contraction & Barrier #71, Kakutani Defects, Convergent Ceiling, Dual-Sign Budget)")
print("=" * 130)


# ==================================================================================================
# [NV3A] 1-3: LEVEL-BLOCK DECOMPOSITION, OPTIMAL UNIFORM CONSTANT, BARRIER #71
# ==================================================================================================
print("\n[NV3A] 3-ADIC LEVEL-BLOCK DECOMPOSITION OF THE OPTIMAL UNIFORM RENYI-2 CONTRACTION (ALL 3Z-VOID LAWS)")
print("-" * 130)


def joint_law(m: int, k: int, p: float = 0.5, vmin: int = 1, s_max: int = 40):
    """W[S] = array (3^m, 3^k): weight of (r, c) with C_m mod 3^{k+m} = r + 3^m c, S = total valuation."""
    q = 1.0 - p
    Mkm = 3 ** (k + m)
    Mm = 3**m
    idx = np.arange(Mkm)
    cur = {dv: np.zeros(Mkm) for dv in range(s_max + 1)}
    for dv in range(s_max + 1):
        cur[dv][1 % Mkm] = 1.0
    for r in range(2, m + 1):
        nxt = {s: np.zeros(Mkm) for s in range(s_max + 1)}
        for s_prev, vec in cur.items():
            add = pow(2, (r - 1) * vmin + s_prev, Mkm)
            moved = np.zeros(Mkm)
            np.add.at(moved, (3 * idx + add) % Mkm, vec)
            for dv in range(s_max + 1 - s_prev):
                nxt[s_prev + dv] += moved
        cur = nxt
    W = {}
    tot = 0.0
    for s_exc, vec in cur.items():
        S = m * vmin + s_exc
        arr = np.zeros(Mkm)
        np.add.at(arr, (pow(2, -S, Mkm) * idx) % Mkm, vec * ((p**m) * (q**s_exc)))
        tot += float(arr.sum())
        W[S] = arr.reshape(3**k, Mm).T.copy()
    return W, tot


def dense_Qu(m: int, k: int, vmin: int, p: float = 0.5):
    W, tot = joint_law(m, k, p, vmin)
    N = 3**k
    pr = sum(Ws.sum(axis=1) for Ws in W.values()) / tot
    coll_m = float(np.sum(pr**2))
    T = np.zeros((3**m, N, N))
    x = np.arange(N)
    for S, Ws in W.items():
        y0 = (pow(2, -S, N) * x) % N
        T += (Ws / tot)[:, (x[:, None] - y0[None, :]) % N]
    nz = pr > 0
    T = T[nz] / pr[nz][:, None, None]
    Q = np.einsum("r,rya,ryb->ab", pr[nz] ** 2 / coll_m, T, T, optimize=True)
    D = np.diag((x % 3 != 0).astype(float))
    return D @ Q @ D


def cond_exp(N: int, j: int) -> np.ndarray:
    Mj = 3**j
    A = np.zeros((N, N))
    for xx in range(N):
        A[xx, (xx % Mj) + Mj * np.arange(N // Mj)] = Mj / N
    return A


def block_lam_fourier(m: int, j: int, vmin: int, p: float = 0.5, s_max: int = 40) -> float:
    """Top eigenvalue of the W_j block, computed in the level-j Fourier basis (exact, matrix-free)."""
    W, tot = joint_law(m, j, p, vmin, s_max)
    n = 3**j
    Sl = sorted(W.keys())
    Warr = np.stack([W[S] for S in Sl]) / tot
    pr = Warr.sum(axis=(0, 2))
    nz = pr > 0
    Warr = Warr[:, nz, :] / pr[nz][None, :, None]
    wr = pr[nz] ** 2 / float(np.sum(pr**2))
    khat = np.fft.fft(Warr, axis=2)
    u = np.arange(n)
    src = np.stack([(pow(2, -S, n) * u) % n for S in Sl])
    adj = np.stack([(pow(2, S, n) * u) % n for S in Sl])
    unit = u % 3 != 0
    sh = 3 ** (j - 1)
    rows = np.arange(len(Sl))[:, None]

    def P(f):
        return (f - (f + np.roll(f, -sh) + np.roll(f, -2 * sh)) / 3.0) * unit

    def mv(f):
        g = P(np.asarray(f).reshape(-1).astype(complex))
        G = g[src]
        acc = np.zeros(n, dtype=complex)
        for ri in range(khat.shape[1]):
            Tf = np.sum(khat[:, ri, :] * G, axis=0)
            acc += wr[ri] * np.sum((np.conj(khat[:, ri, :]) * Tf[None, :])[rows, adj], axis=0)
        return P(acc)

    v0 = (np.random.default_rng(7).standard_normal(n) + 0j) * unit
    return float(eigsh(LinearOperator((n, n), matvec=mv, dtype=complex), k=1, which="LA", v0=v0, tol=1e-10)[0][0].real)


THETA_VOID = {1: 0.809524, 2: 0.772719, 3: 0.756385}  # Report NU (TRUE 1.00)
lam_V1 = {}
for name, vmin in [("TRUE_1.00", 1), ("SHIFT_1.00", 0)]:
    print(f"  {name}:")
    for m in (1, 2, 3):
        Qk = dense_Qu(m, 5, vmin)
        N = 3**5
        # (a) commutation with every conditional expectation E_j (exact block structure):
        comm = max(float(np.max(np.abs(Qk @ cond_exp(N, j) - cond_exp(N, j) @ Qk))) for j in range(1, 5))
        assert comm < 1e-12
        # (b) block eigenvalues:
        Eprev = None
        blocks = []
        for j in range(1, 6):
            Ej = cond_exp(N, j) if j < 5 else np.eye(N)
            Pj = Ej if j == 1 else Ej - Eprev
            blocks.append(float(np.linalg.eigvalsh(Pj @ Qk @ Pj)[-1]))
            Eprev = Ej
        ev, evec = np.linalg.eigh(Qk)
        lam_full = float(ev[-1])
        vtop = evec[:, -1] * np.sign(evec[:, -1].sum())
        assert abs(lam_full - max(blocks)) < 1e-12
        assert abs(lam_full - blocks[0]) < 1e-12  # attained on V_1 (level-1 lift)
        assert float(vtop[np.arange(N) % 3 != 0].min()) > 0.0  # Perron vector is a genuine 3Z-void law
        # lift invariance: lambda_max(k) == lambda(V_1) for k = 1..4 as well
        for kk in range(1, 5):
            assert abs(float(np.linalg.eigvalsh(dense_Qu(m, kk, vmin))[-1]) - blocks[0]) < 1e-12
        if name == "TRUE_1.00":
            lam_V1[m] = blocks[0]
        print(
            f"    m={m}: ||[Q_u,E_j]||={comm:.1e} | lam(V_1)={blocks[0]:.6f} | lam(W_2..W_5)=" + ", ".join(f"{b:.6f}" for b in blocks[1:]) + f" | theta_opt(k<=5)={lam_full:.6f}"
        )
assert abs(lam_V1[1] - 17.0 / 21.0) < 1e-12
assert lam_V1[2] < THETA_VOID[2] - 0.01 and lam_V1[3] < THETA_VOID[3] - 0.02

print("  Deep-level blocks lam(W_j) (exact level-j Fourier operator, TRUE_1.00):")
deep1 = [block_lam_fourier(1, j, 1) for j in range(2, 8)]
gaps1 = [17.0 / 21.0 - v for v in deep1]
assert all(g > 0 for g in gaps1)
for a, b in zip(gaps1[1:], gaps1[:-1]):
    assert a < b / 6.0  # geometric approach ~ 9^{-j}
print("    m=1, j=2..7: " + ", ".join(f"{v:.7f}" for v in deep1) + "  -> 17/21 from BELOW, gap ratios " + ", ".join(f"{gaps1[i+1]/gaps1[i]:.3f}" for i in range(len(gaps1) - 1)))
deep2 = [block_lam_fourier(2, j, 1) for j in range(2, 9)]
assert all(v < lam_V1[2] for v in deep2)
print("    m=2, j=2..8: " + ", ".join(f"{v:.6f}" for v in deep2) + f"  (< lam(V_1)={lam_V1[2]:.6f}; still rising -> OPEN whether sup_j exceeds it)")

print("  Barrier #71 lift floor lam_1(m) = lam(V_1) (m=1..8) -> 2/3 (Barrier #70) from ABOVE:")
lam1_all = {}
for name, vmin in [("TRUE_1.00", 1), ("VGE2_1.00", 2), ("SHIFT_1.00", 0)]:
    vals = []
    for m in range(1, 9):
        vals.append(float(np.linalg.eigvalsh(dense_Qu(m, 1, vmin))[-1]))
    lam1_all[name] = vals
    assert all(v > 2.0 / 3.0 for v in vals)
    assert abs(vals[0] - 17.0 / 21.0) < 1e-12
    if name == "TRUE_1.00":
        assert all(vals[i + 1] < vals[i] for i in range(7))
    print(f"    {name}: " + ", ".join(f"{v:.6f}" for v in vals))


# ==================================================================================================
# [NV3A] 4-5: C KERNEL (L = 1..16): E_L, a_L, F(L), mu-weighted local Hellinger defect & Var/8
# ==================================================================================================
C_KERNEL = r"""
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
        for (int i = 0; i < lim; i++) {
            F0 += pw * cur[y]; pw *= q2; y = (4 * y + 1) % M;
            if (pw < 1e-16 && M >= 160) break;
        }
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
        double s05 = 0.0, s10 = 0.0, s20 = 0.0;
        for (int64_t u = 0; u < Mn; u++) {
            int r3 = (int)(u % 3);
            if (r3 == 0) { nxt[u] = 0.0; continue; }
            double h = ((p0 * r3) % 3 == 1)
                ? c1 * F[(int64_t)((((__int128)u << vmin) - 1) % Mn) / 3]
                : c2 * F[(int64_t)((((__int128)u << (vmin + 1)) - 1) % Mn) / 3];
            nxt[u] = h;
            if (h > 0.0) { s05 += sqrt(h); s10 += h * log(h); s20 += h * h; }
        }
        free(F);
        double eta_mu = 0.0, var8_mu = 0.0;
        for (int64_t x = 0; x < M; x++) {
            double hp = cur[x];
            if (hp <= 0.0) continue;
            double bc = 0.0, v = 0.0;
            for (int d = 0; d < 3; d++) {
                double P = nxt[x + d * M] / (3.0 * hp);
                double e = 3.0 * P - 1.0;
                bc += sqrt(P / 3.0);
                v += e * e / 3.0;
            }
            double w = hp / (double)M;
            eta_mu += w * (1.0 - bc);
            var8_mu += w * v / 8.0;
        }
        free(cur);
        printf("%d %.15f %.15f %.15f %.15e %.15e\n", L, s05 / (double)Mn, s10 / (double)Mn, s20 / (double)Mn, eta_mu, var8_mu);
        cur = nxt; M = Mn;
    }
    free(cur);
}

int main(void) {
    run_model("TRUE_1.00", 0.50, 1, 16);
    run_model("VGE2_1.00", 0.50, 2, 16);
    run_model("SHIFT_1.00", 0.50, 0, 16);
    run_model("TRUE_0.90", 0.45, 1, 14);
    return 0;
}
"""
with tempfile.TemporaryDirectory() as td:
    src_c, exe = os.path.join(td, "nv_k.c"), os.path.join(td, "nv_k")
    with open(src_c, "w") as fh:
        fh.write(C_KERNEL)
    subprocess.run(["clang", "-O3", "-Wall", "-Wextra", "-Werror", src_c, "-lm", "-o", exe], check=True)
    raw = subprocess.check_output([exe], text=True)
kd = {}
cur_name = None
for line in raw.strip().splitlines():
    if line.startswith("MODEL "):
        cur_name = line.split()[1]
        kd[cur_name] = {}
    else:
        parts = line.split()
        kd[cur_name][int(parts[0])] = tuple(float(z) for z in parts[1:])

print("\n  Dominance check: direct Fekete d_2 >= 1 - ln(E_L)/(L ln 3) vs the best uniform-route value 1 - log_3(lam_1(m) E_m)/m:")
for name in ("TRUE_1.00", "VGE2_1.00", "SHIFT_1.00"):
    E = {L: kd[name][L][2] for L in kd[name]}
    direct = 1.0 - math.log(E[16]) / (16 * math.log(3.0))
    route = [1.0 - math.log(lam1_all[name][m - 1] * E[m]) / (m * math.log(3.0)) for m in range(1, 9)]
    assert direct > max(route)
    lin = [E[L] / L for L in (4, 8, 12, 16)]
    print(f"    {name}: direct(L=16) d_2 >= {direct:.4f} > uniform-route cap max_m<=8 {max(route):.4f} | E_L/L (L=4,8,12,16) = " + ", ".join(f"{z:.3f}" for z in lin))

print("\n  Kakutani local Hellinger defects (L = 1..16):")
for name in ("TRUE_1.00", "VGE2_1.00", "SHIFT_1.00", "TRUE_0.90"):
    D = kd[name]
    Lmax = max(D)
    a = {0: 1.0, **{L: D[L][0] for L in D}}
    F = {0: 0.0, **{L: D[L][1] for L in D}}
    eta = {L: 1.0 - a[L] / a[L - 1] for L in range(1, Lmax + 1)}
    emu = {L: D[L][3] for L in D}
    v8 = {L: D[L][4] for L in D}
    for L in range(1, Lmax + 1):
        assert -2.0 * math.log(a[L]) <= F[L] + 1e-12  # cumulative Hellinger-KL (proven)
        assert emu[L] <= (F[L] - F[L - 1]) / 2.0 + 1e-12  # per-state Pinsker, mu-averaged (proven)
        assert abs(a[L] - math.prod(1.0 - eta[j] for j in range(1, L + 1))) < 1e-12  # exact product form
    pj = {L: -math.log(eta[L] / eta[L - 1]) / math.log(L / (L - 1)) for L in range(3, Lmax + 1)}
    r2 = emu[Lmax] / v8[Lmax]
    assert 0.95 < r2 < 1.05
    tail = list(range(Lmax - 7, Lmax + 1))
    if name in ("TRUE_1.00", "VGE2_1.00", "TRUE_0.90"):
        assert all(pj[L] > 1.5 for L in tail) and pj[Lmax] > pj[Lmax - 7]
    else:
        assert pj[Lmax] < 1.0 < pj[Lmax - 7] and abs(Lmax * eta[Lmax] - 0.048) < 0.001
    print(
        f"    {name:10s}: a_{Lmax}={a[Lmax]:.5f} | -2ln a/F={-2*math.log(a[Lmax])/F[Lmax]:.4f} | eta^mu/(Var/8)={r2:.4f} | "
        f"p_j (j={tail[0]}..{Lmax}) = " + ", ".join(f"{pj[L]:.3f}" for L in tail) + f" | L*eta_L={Lmax*eta[Lmax]:.5f}"
    )


# ==================================================================================================
# [NV2A] CONVERGENT-AMPLIFIED LINEAR CERTIFICATES: CEILING THEOREM & REAL-CYCLE FALSIFICATION
# ==================================================================================================
print("\n[NV2A] CONVERGENT-AMPLIFIED CERTIFICATES (CONDITIONAL ON p_i | D): CEILING THEOREM & REAL-CYCLE SHARPNESS")
print("-" * 130)


def ord_mod(a: int, p: int) -> int:
    x = a % p
    for e in range(1, p):
        if x == 1:
            return e
        x = (x * a) % p
    raise RuntimeError


def index_dlog_q(q: int, p: int):
    e = ord_mod(2, p)
    pow2 = {}
    x = 1
    for r in range(e):
        pow2[x] = r
        x = (x * 2) % p
    qt = q % p
    for t in range(1, p):
        if qt in pow2:
            return t, pow2[qt], e
        qt = (qt * q) % p
    raise RuntimeError


def lattice(q: int, primes):
    info = [index_dlog_q(q, p) for p in primes]
    M = 1
    for i in range(len(info)):
        for jx in range(i + 1, len(info)):
            I1, r1, e1 = info[i]
            I2, r2, e2 = info[jx]
            I12 = math.lcm(I1, I2)
            g = math.gcd(e1, e2)
            M = math.lcm(M, I12 * (g // math.gcd(g, abs(r1 * (I12 // I1) - r2 * (I12 // I2)))))
    if len(info) == 1:
        M = info[0][0]
    S0, mod = 0, 1
    for Ip, rp, ep in info:
        ap = ((M // Ip) * rp) % ep
        g = math.gcd(mod, ep)
        assert (ap - S0) % g == 0
        mg, eg = mod // g, ep // g
        S0 += mod * ((((ap - S0) // g) * pow(mg, -1, eg)) % eg)
        mod *= eg
    return M, S0, mod


def kmin_window(q: int, sign: int, primes, x_min: int, tmax: int = 4000):
    """Exact smallest K satisfying the lattice and the AM-GM window.
    sign=+1: q^K < 2^S <= (q + 1/x_min)^K;  sign=-1: (q - 1/x_min)^K <= 2^S < q^K."""
    M, S0, E = lattice(q, primes)
    for t in range(1, tmax):
        K = M * t
        rem = (S0 * t) % E
        if sign > 0:
            lo, hi = math.floor(K * math.log2(q)) + 1, math.floor(K * math.log2(q + 1.0 / x_min))
        else:
            lo, hi = math.ceil(K * math.log2(q - 1.0 / x_min)), math.ceil(K * math.log2(q)) - 1
        S = lo + ((rem - lo) % E)
        while S <= hi:
            if sign > 0 and (1 << S) > q**K and (1 << S) * x_min**K <= (q * x_min + 1) ** K:
                return K, S, M, S0, E
            if sign < 0 and (1 << S) < q**K and (1 << S) * x_min**K >= (q * x_min - 1) ** K:
                return K, S, M, S0, E
            S += E
    raise RuntimeError


def lower_convergents(x: float, n: int = 12):
    a, y = [], x
    for _ in range(n):
        ai = math.floor(y)
        a.append(ai)
        y = 1.0 / (y - ai)
    h0, h1, k0, k1 = 1, a[0], 0, 1
    out = [(a[0], 1)]
    for ai in a[1:]:
        h0, h1 = h1, ai * h1 + h0
        k0, k1 = k1, ai * k1 + k0
        out.append((h1, k1))
    return [(v, u) for v, u in out if v / u < x][:5]


for q, primes, x_min in [
    (3, (1009, 4621, 5521), 3),
    (3, (463, 1009, 5521), 3),
    (5, (463, 4621, 5521), 1),
    (7, (3571, 4621, 5521), 1),
]:
    Kmin, Smin, M, S0, E = kmin_window(q, +1, primes, x_min)
    for p in primes:
        assert (pow(2, Smin, p) - pow(q, Kmin, p)) % p == 0
    best = 0.0
    parts = []
    for v, u in lower_convergents(math.log2(q)):
        g = math.gcd(E, abs(u * S0 - v * M))
        # exact: (u*Smin - v*Kmin) must be a positive multiple of g
        assert (u * Smin - v * Kmin) % g == 0 and u * Smin - v * Kmin > 0
        bound = g / (u * math.log2(q + 1.0 / x_min) - v)
        best = max(best, bound)
        parts.append(f"{v}/{u}:{bound:,.0f}")
    assert best <= Kmin  # CEILING THEOREM
    # Parametric: the (u,v) bound with x_min -> infinity (no tables, purely conditional)
    para = []
    for v, u in lower_convergents(math.log2(q))[1:4]:
        g = math.gcd(E, abs(u * S0 - v * M))
        para.append(f"{v}/{u}:{g / (u * math.log2(q) - v):,.0f}")
    print(f"  {q}x+1 {primes} (x_min>={x_min}): exact K_min={Kmin:,} (S={Smin:,}) >= best (u,v) cert {best:,.0f} [" + ", ".join(parts) + "]")
    print(f"      parametric x_min->inf (u,v) certs: " + ", ".join(para))

print("  REAL-CYCLE FALSIFICATION (lattice + window must ADMIT every true cycle; exact K_min == true K):")
real_cycles = [
    ("5x+1 {1,3}", 5, +1, (7,), 1, 2, 5),
    ("5x+1 {13,33,83}", 5, +1, (3,), 13, 3, 7),
    ("5x+1 {17,43,27}", 5, +1, (3,), 17, 3, 7),
    ("3x-1 {17..91}", 3, -1, (139,), 17, 7, 11),
]
for label, q, sgn, primes, xmn, Ktrue, Strue in real_cycles:
    D = abs((1 << Strue) - q**Ktrue)
    assert all(D % p == 0 for p in primes)
    M, S0, E = lattice(q, primes)
    assert Ktrue % M == 0 and (Strue - (Ktrue // M) * S0) % E == 0
    Kmin, Smin, _, _, _ = kmin_window(q, sgn, primes, xmn)
    assert Kmin == Ktrue and Smin == Strue
    print(f"    {label:18s}: D={D:4d}, M={M}, S===(K/M)*{S0} mod {E} OK | lattice-window K_min={Kmin} (S={Smin}) == true (K,S)=({Ktrue},{Strue})  SHARP")


# ==================================================================================================
# [NV2B] q-INDEPENDENT WAVE-VALUATION PAIR LAW & SIGN-DUAL CYCLE BUDGET
# ==================================================================================================
print("\n[NV2B] EXACT q-INDEPENDENT WAVE-VALUATION PAIR LAW N_k(b,A') = 2^{k-1-b-A'} & SIGN-DUAL BUDGET")
print("-" * 130)


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


for k in range(3, 15):
    M2 = 1 << k
    cnt_p, cnt_m = {}, {}
    for r in range(1, M2, 2):
        if r != 1:
            b = v2(r - 1)
            rhs = (r + (1 << b) - 1) % M2
            if rhs != 0 and v2(rhs) < k:
                key = (b, v2(rhs) - b)
                cnt_p[key] = cnt_p.get(key, 0) + 1
        if r != M2 - 1:
            b = v2(r + 1)
            rhs = (r - (1 << b) + 1) % M2
            if rhs != 0 and v2(rhs) < k:
                key = (b, v2(rhs) - b)
                cnt_m[key] = cnt_m.get(key, 0) + 1
    assert cnt_p == cnt_m
    for (b, Ap), c in cnt_p.items():
        assert b + Ap <= k - 1 and c == 1 << (k - 1 - b - Ap)
    assert len(cnt_p) == (k - 1) * (k - 2) // 2
print("  VERIFIED k=3..14: N_k^+(b,A') == N_k^-(b,A') == 2^{k-1-b-A'} for all b+A' <= k-1 (independent of q, sign-symmetric)")

for q in (3, 5, 7):
    c = math.log2(q) - 1.0
    Ppos = sum(2.0 ** (-Ap) * 2.0 ** (-math.floor(c * Ap)) for Ap in range(1, 200))
    k = 12
    tot = sum(1 << (k - 1 - b - Ap) for b in range(1, k) for Ap in range(1, k - b))
    pos = sum(1 << (k - 1 - b - Ap) for b in range(1, k) for Ap in range(1, k - b) if b - c * Ap > 0)
    print(f"  q={q}: c=log2(q)-1={c:.5f} | limit P(w>0) = {Ppos:.6f}, P(w<0) = {1-Ppos:.6f} | k=12 exact-mass fraction w>0: {pos/tot:.6f} | E[w]=2(2-log2 q)={2*(2-math.log2(q)):+.4f} (classical drift heuristic)")
    assert abs(pos / tot - Ppos) < 0.02

print("  Karp max/min mean weight on the exact 2^k-adic skeleton (q=3):")
q = 3
c3 = math.log2(3) - 1.0
for k in (3, 4, 5):
    M2 = 1 << k
    Lq = 1 << (k - 2)
    mod_t = q * M2
    states = [(t, a) for t in range(1, mod_t, 2) for a in range(Lq) if (t * pow(2, a, q)) % q != 1]
    index = {s: i for i, s in enumerate(states)}

    def exact_info(st):
        t0, a0 = st
        A = a0 if a0 >= 1 else Lq
        r0 = (pow(q, A) * t0) % M2
        if r0 == 1:
            return None
        b = v2(r0 - 1)
        rhs = (r0 + (1 << b) - 1) % M2
        if rhs == 0 or v2(rhs) >= k:
            return None
        return A, b, v2(rhs)

    edges = []
    wts = {}
    for st in states:
        inf = exact_info(st)
        if inf is None:
            continue
        A, b, e = inf
        t0 = st[0]
        wts[index[st]] = b - c3 * (e - b)
        for lift in range(1 << e):
            mod2 = M2 << e
            tm = t0 % M2 + M2 * lift
            tw = tm + mod2 * (((t0 - tm) * pow(mod2, -1, q)) % q)
            val = pow(q, A) * tw
            bc = v2(val - 1)
            rw = val + (1 << bc) - 1
            e2 = v2(rw)
            assert bc == b and e2 == e
            tgt = ((rw >> e2) % mod_t, (e2 - bc) % Lq)
            if exact_info(tgt) is not None:
                edges.append((index[st], index[tgt]))
    nodes = sorted(wts)
    n = len(nodes)
    pos_of = {v: i for i, v in enumerate(nodes)}
    E_arr = np.array([(pos_of[a], pos_of[b]) for a, b in edges if a in pos_of and b in pos_of])
    w_arr = np.array([wts[v] for v in nodes])

    def karp(sign: float) -> float:
        Dm = np.full((n + 1, n), -np.inf)
        Dm[0, :] = 0.0
        for kk in range(1, n + 1):
            cand = Dm[kk - 1, E_arr[:, 0]] + sign * w_arr[E_arr[:, 0]]
            np.maximum.at(Dm[kk], E_arr[:, 1], cand)
        best = -np.inf
        for v in range(n):
            if not np.isfinite(Dm[n, v]):
                continue
            vals = [(Dm[n, v] - Dm[kk, v]) / (n - kk) for kk in range(n) if np.isfinite(Dm[kk, v])]
            best = max(best, min(vals))
        return float(sign * best)

    mx, mn = karp(1.0), karp(-1.0)
    # extremes are attained by pure classes: max (b,A')=(k-2,1), min (b,A')=(1,k-2)
    assert abs(mx - ((k - 2) - c3)) < 1e-9 and abs(mn - (1 - c3 * (k - 2))) < 1e-9
    if k == 3:
        assert mn > 0.0
        tag = "min > 0: EVERY exact-skeleton cycle is qx-1-FORBIDDEN (only class (1,1) is exact at k=3)"
    else:
        assert mx > 0.0 > mn
        tag = "both signs open"
    print(f"    k={k}: exact skeleton {n} states / {len(E_arr)} edges | max-mean w = {mx:+.5f} = (k-2)-c | min-mean w = {mn:+.5f} = 1-c(k-2) | {tag}")

# Known cycles realize both signs: {1} on (b,A')=(1,1) [w = 2 - log2 3 > 0]; {5,7} on (1,2) [w = 1 - 2c < 0]
assert 1 - c3 * 1 > 0 and 1 - c3 * 2 < 0
print("  Realizations: 3x+1 {1} uses (b,A')=(1,1), w=+0.41504 > 0; 3x-1 {5,7} uses (1,2), w=-0.16993 < 0 (pure {r_8^+=7} EMPTY <-> {r_8^-=1} = {5,7})")

elapsed = time.time() - T_START
print("=" * 130)
print(f"REPORT NV COMPLETE: ALL ASSERTIONS PASSED (100%), elapsed = {elapsed:.2f}s (< 15.0s limit)")
print("=" * 130)
assert elapsed < 15.0
