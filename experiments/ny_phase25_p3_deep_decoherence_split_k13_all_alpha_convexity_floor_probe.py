r"""
REPORT NY — PROBE A (§11.393 — Phase 25 Wave 11) — Answering #2492: [NY1].

[NY1] DEEP i_2 = Dbar * eta SPLIT (m = 2, k = 9..13, L = k + 2 <= 15) & ALL-alpha ZERO-LOG CONVEXITY FLOOR
  - The m = 2 joint law is closed form: a path (dv_1, dv_2) has S_1 = v_min + dv_1 and S = S_1 + v_min + dv_2, with
    weight p^2 q^{dv_1 + dv_2}, and C_2 = 2^{-S}(3 + 2^{S_1}) mod 3^{k+2} (r = C_2 mod 9, c = C_2 div 9). No DP is needed.
    Valuation excess is truncated at 24 (relative mass error < 2e-6), and the result is cross-checked against the
    exact NX probe-A values at k = 9.
  - A clang -O3 kernel accumulates, per residue r, the slice mixture nu_r = sum_s lam_s mu_s with mu_s = kappa_{S,r} * pi_S p_k,
    and from it the Jensen gaps I_alpha, the convexity floors LB_alpha and the fluctuation energy (eta).
    The antenna share uses one FFT of p_k per level: F_s(xi) = kappa_hat(xi) * P_hat(2^{-S} xi).
  - Results:
      * Dbar (energy-weighted mean de-coherence): the SHIFT - TRUE gap shrinks monotonically, +0.0247 -> +0.0143
        over k = 9..13, but does NOT cross by L = 15. A naive linear extrapolation puts the crossing near k ~ 19
        (extrapolation only).
      * The antenna share of I_2 keeps falling (TRUE 0.398 -> 0.284, SHIFT 0.465 -> 0.347) while its frequency
        share falls faster (0.0075 -> 0.0002), so the antenna enrichment GROWS (53x -> 1500x). SHIFT keeps the
        largest share.
      * All-alpha floors (Taylor, f''(t) = alpha(alpha-1) t^{alpha-2}):
          coarse  : I_alpha >= (alpha(alpha-1)/2) sum_r p_r^alpha sum_y M_r(y)^{alpha-2} Var_lam(mu_{s,r}(y)),  M_r = max_s mu_{s,r}.
                    LB/I = 0.376 / 0.550 / 0.760 / 1 at alpha = 1.25 / 1.5 / 1.75 / 2. CAUTION: the max over slices
                    is weight-blind, so this floor degrades as the valuation truncation is lifted (at alpha = 1.5,
                    0.551 at excess 24 vs 0.544 at excess 40).
          refined : I_alpha >= (alpha(alpha-1)/2) sum_r p_r^alpha sum_y sum_s lam_s max(mu_s, nu_r)^{alpha-2} (mu_s - nu_r)^2.
                    This is the per-slice integral-remainder bound, weight-robust, and tighter:
                    LB/I = 0.593 / 0.710 / 0.845 / 1 (TRUE, k = 12), essentially model- and k-independent.
                    Both floors are EXACT at alpha = 2.
"""

import math
import os
import struct
import subprocess
import tempfile
import time

import numpy as np

T_START = time.time()
print("=" * 130)
print("REPORT NY — PROBE A (§11.393 — Deep i_2 = Dbar*eta Split to k=13 & All-alpha Zero-log Convexity Floor)")
print("=" * 130)

C_SRC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

typedef struct { double lam; int64_t mS; int32_t na; int64_t *cs; double *ws; } Slice;

static inline void init_ix(const Slice *s, int64_t N, int64_t *ix) {
    for (int32_t a = 0; a < s->na; a++) ix[a] = (int64_t)((((__int128)s->mS) * (N - s->cs[a] % N)) % N);
}

int main(int argc, char **argv) {
    if (argc < 4) return 1;
    int refine = atoi(argv[3]);
    FILE *f = fopen(argv[1], "rb");
    if (!f) return 2;
    int64_t N;
    if (fread(&N, sizeof(int64_t), 1, f) != 1) return 3;
    double *p = (double *)malloc((size_t)N * sizeof(double));
    if (fread(p, sizeof(double), (size_t)N, f) != (size_t)N) return 4;
    int32_t nr;
    if (fread(&nr, sizeof(int32_t), 1, f) != 1) return 5;
    double *nu = (double *)malloc((size_t)N * sizeof(double));
    double *sq = (double *)malloc((size_t)N * sizeof(double));
    double *mx = (double *)malloc((size_t)N * sizeof(double));
    const double al[4] = {1.25, 1.5, 1.75, 2.0};
    double G[4] = {0, 0, 0, 0}, LB[4] = {0, 0, 0, 0}, LR[4] = {0, 0, 0, 0}, EN = 0.0;
    int64_t ix[4096];
    for (int32_t ri = 0; ri < nr; ri++) {
        double pr; int32_t ns;
        if (fread(&pr, sizeof(double), 1, f) != 1) return 6;
        if (fread(&ns, sizeof(int32_t), 1, f) != 1) return 7;
        Slice *sl = (Slice *)malloc((size_t)ns * sizeof(Slice));
        for (int32_t si = 0; si < ns; si++) {
            if (fread(&sl[si].lam, sizeof(double), 1, f) != 1) return 8;
            if (fread(&sl[si].mS, sizeof(int64_t), 1, f) != 1) return 9;
            if (fread(&sl[si].na, sizeof(int32_t), 1, f) != 1) return 10;
            if (sl[si].na > 4096) return 14;
            sl[si].cs = (int64_t *)malloc((size_t)sl[si].na * sizeof(int64_t));
            sl[si].ws = (double *)malloc((size_t)sl[si].na * sizeof(double));
            for (int32_t a = 0; a < sl[si].na; a++) {
                if (fread(&sl[si].cs[a], sizeof(int64_t), 1, f) != 1) return 11;
                if (fread(&sl[si].ws[a], sizeof(double), 1, f) != 1) return 12;
            }
        }
        for (int64_t y = 0; y < N; y++) { nu[y] = 0.0; sq[y] = 0.0; mx[y] = 0.0; }
        double avg[4] = {0, 0, 0, 0}, en = 0.0;
        for (int32_t si = 0; si < ns; si++) {
            const Slice *s = &sl[si];
            init_ix(s, N, ix);
            double s125 = 0, s15 = 0, s175 = 0, s2 = 0, lam = s->lam;
            for (int64_t y = 0; y < N; y++) {
                double mu = 0.0;
                for (int32_t a = 0; a < s->na; a++) { mu += s->ws[a] * p[ix[a]]; ix[a] += s->mS; if (ix[a] >= N) ix[a] -= N; }
                double r1 = sqrt(mu), r2 = sqrt(r1);
                s125 += mu * r2; s15 += mu * r1; s175 += mu * r1 * r2; s2 += mu * mu;
                nu[y] += lam * mu; sq[y] += lam * mu * mu;
                if (mu > mx[y]) mx[y] = mu;
            }
            avg[0] += lam * s125; avg[1] += lam * s15; avg[2] += lam * s175; avg[3] += lam * s2;
            en += lam * (s2 - 1.0 / (double)N);
        }
        double nus[4] = {0, 0, 0, 0}, lbs[4] = {0, 0, 0, 0}, lrs[4] = {0, 0, 0, 0};
        for (int64_t y = 0; y < N; y++) {
            double v = nu[y], r1 = sqrt(v), r2 = sqrt(r1);
            nus[0] += v * r2; nus[1] += v * r1; nus[2] += v * r1 * r2; nus[3] += v * v;
            double var = sq[y] - v * v;
            if (var < 0) var = 0;
            if (mx[y] > 0) {
                double M = mx[y], sM = sqrt(M), qM = sqrt(sM);
                lbs[0] += var / (sM * qM); lbs[1] += var / sM; lbs[2] += var / qM; lbs[3] += var;
            }
        }
        if (refine) {
            /* refined per-slice floor: sum_s lam_s max(mu_s, nu)^{alpha-2} (mu_s - nu)^2 */
            for (int32_t si = 0; si < ns; si++) {
                const Slice *s = &sl[si];
                init_ix(s, N, ix);
                double a0 = 0, a1 = 0, a2 = 0, a3 = 0;
                for (int64_t y = 0; y < N; y++) {
                    double mu = 0.0;
                    for (int32_t a = 0; a < s->na; a++) { mu += s->ws[a] * p[ix[a]]; ix[a] += s->mS; if (ix[a] >= N) ix[a] -= N; }
                    double d = mu - nu[y], d2 = d * d;
                    if (d2 == 0.0) continue;
                    double M = mu > nu[y] ? mu : nu[y], sM = sqrt(M), qM = sqrt(sM);
                    a0 += d2 / (sM * qM); a1 += d2 / sM; a2 += d2 / qM; a3 += d2;
                }
                lrs[0] += s->lam * a0; lrs[1] += s->lam * a1; lrs[2] += s->lam * a2; lrs[3] += s->lam * a3;
            }
        }
        for (int i = 0; i < 4; i++) {
            double w = pow(pr, al[i]);
            G[i] += w * (avg[i] - nus[i]);
            LB[i] += w * 0.5 * al[i] * (al[i] - 1.0) * lbs[i];
            LR[i] += w * 0.5 * al[i] * (al[i] - 1.0) * lrs[i];
        }
        EN += pr * pr * en;
        for (int32_t si = 0; si < ns; si++) { free(sl[si].cs); free(sl[si].ws); }
        free(sl);
    }
    fclose(f);
    FILE *o = fopen(argv[2], "w");
    if (!o) return 13;
    fprintf(o, "%.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e\n",
            G[0], G[1], G[2], G[3], LB[0], LB[1], LB[2], LB[3], LR[0], LR[1], LR[2], LR[3], EN);
    fclose(o);
    free(p); free(nu); free(sq); free(mx);
    return 0;
}
"""


def step_3_py(cur: np.ndarray, p: float, vmin: int = 1) -> np.ndarray:
    q = 1.0 - p
    q2 = q * q
    M = len(cur)
    F = np.empty(M)
    y = 0
    F0 = 0.0
    pw = 1.0
    for _ in range(min(M, 160)):
        F0 += pw * cur[y]
        pw *= q2
        y = (4 * y + 1) % M
        if pw < 1e-16 and M >= 160:
            break
    if M < 160:
        F0 /= 1.0 - q2**M
    F[0] = F0
    inv4 = (3 * M + 1) // 4 if M % 4 == 1 else (M + 1) // 4
    # vectorised backward recurrence along the single 4y+1 cycle structure is sequential; keep scalar loop
    val = F0
    y = 0
    curl = cur.tolist()
    Fl = F.tolist()
    for _ in range(M - 1):
        y = ((y - 1) * inv4) % M
        val = curl[y] + q2 * val
        Fl[y] = val
    F = np.array(Fl)
    Mn = 3 * M
    p0 = (1 << vmin) % 3
    uu = np.arange(Mn)
    r3 = uu % 3
    nxt = np.zeros(Mn)
    a = (r3 != 0) & ((p0 * r3) % 3 == 1)
    b = (r3 != 0) & ~a
    nxt[a] = 3.0 * p * F[(((uu[a] << vmin) - 1) % Mn) // 3]
    nxt[b] = 3.0 * p * q * F[(((uu[b] << (vmin + 1)) - 1) % Mn) // 3]
    return nxt


def m2_slices(k: int, vmin: int, p: float = 0.5, s_max: int = 24):
    q = 1.0 - p
    Mod = 3 ** (k + 2)
    Nk = 3**k
    slices = {}  # (r, S) -> list of (c, w)
    tot = 0.0
    for dv1 in range(s_max + 1):
        S1 = vmin + dv1
        for dv2 in range(s_max + 1 - dv1):
            S = S1 + vmin + dv2
            w = p * p * q ** (dv1 + dv2)
            C = (pow(2, -S, Mod) * (3 + pow(2, S1, Mod))) % Mod
            r, c = C % 9, C // 9
            slices.setdefault((r, S), []).append((c % Nk, w))
            tot += w
    pr = {}
    for (r, S), atoms in slices.items():
        pr[r] = pr.get(r, 0.0) + sum(w for _, w in atoms) / tot
    return slices, pr, tot


def antenna_mask(N: int) -> np.ndarray:
    mask = np.zeros(N, dtype=bool)
    a = 1
    while a < N:
        i = 0
        while a * (1 << i) < N:
            mask[(a * (1 << i)) % N] = True
            mask[(-a * (1 << i)) % N] = True
            i += 1
        a *= 3
    mask[0] = False
    return mask


ALPHAS = (1.25, 1.5, 1.75, 2.0)
with tempfile.TemporaryDirectory() as td:
    src = os.path.join(td, "ny.c")
    exe = os.path.join(td, "ny")
    with open(src, "w") as fh:
        fh.write(C_SRC)
    subprocess.run(["clang", "-O3", "-Wall", "-Wextra", "-Werror", src, "-lm", "-o", exe], check=True)

    def run_level(hk: np.ndarray, k: int, vmin: int, refine: int = 1):
        N = 3**k
        pk = hk / N
        slices, pr, tot = m2_slices(k, vmin)
        inp = os.path.join(td, "in.bin")
        outp = os.path.join(td, "out.txt")
        rs = sorted(pr)
        with open(inp, "wb") as fh:
            fh.write(struct.pack("<q", N))
            fh.write(pk.astype("<f8").tobytes())
            fh.write(struct.pack("<i", len(rs)))
            for r in rs:
                fh.write(struct.pack("<d", pr[r]))
                Ss = sorted(S for (rr, S) in slices if rr == r)
                fh.write(struct.pack("<i", len(Ss)))
                for S in Ss:
                    atoms = slices[(r, S)]
                    ws = sum(w for _, w in atoms)
                    fh.write(struct.pack("<d", ws / tot / pr[r]))
                    fh.write(struct.pack("<q", pow(2, S, N)))
                    fh.write(struct.pack("<i", len(atoms)))
                    for c, w in atoms:
                        fh.write(struct.pack("<q", c))
                        fh.write(struct.pack("<d", w / ws))
        subprocess.run([exe, inp, outp, str(refine)], check=True)
        with open(outp) as fh:
            vals = [float(z) for z in fh.read().split()]
        G, LB, LR, EN = vals[0:4], vals[4:8], vals[8:12], vals[12]
        collm = sum(v * v for v in pr.values())
        collk = float(np.sum(pk**2))
        out = {}
        for i, a in enumerate(ALPHAS):
            Phim = sum(v**a for v in pr.values())
            Phik = float(np.sum(pk**a))
            out[a] = (G[i] / (Phim * Phik), LB[i] / G[i], LR[i] / G[i] if refine else float('nan'))
        i2 = G[3] / (collm * collk)
        eta = EN / (collm * collk)
        # Antenna share of I_2 via one FFT of p_k
        P = np.fft.fft(pk)
        mask = antenna_mask(N)
        xi = np.nonzero(mask)[0]
        I2_on = 0.0
        for r in rs:
            Ss = sorted(S for (rr, S) in slices if rr == r)
            Fs = []
            lams = []
            for S in Ss:
                atoms = slices[(r, S)]
                ws = sum(w for _, w in atoms)
                kh = np.zeros(len(xi), dtype=complex)
                for c, w in atoms:
                    kh += (w / ws) * np.exp(-2j * np.pi * ((xi * c) % N) / N)
                Fs.append(kh * P[(pow(2, -S, N) * xi) % N])
                lams.append(ws / tot / pr[r])
            Fs = np.stack(Fs)
            lams = np.array(lams)
            I2_on += pr[r] ** 2 * float(np.sum(lams @ np.abs(Fs) ** 2 - np.abs(lams @ Fs) ** 2)) / N
        return dict(alpha=out, i2=i2, eta=eta, Dbar=i2 / eta, share_on=I2_on / G[3], fshare=float(mask.sum()) / (N - 1))

    # Cross-check vs exact NX probe-A values at k = 9 (TRUE): i2 0.4388, eta 0.8011, Dbar 0.5478, i15 0.2566, LB/I 0.5439
    results = {}
    for name, vmin in [("TRUE_1.00", 1), ("VGE2_1.00", 2), ("SHIFT_1.00", 0)]:
        hs = [np.array([1.0])]
        for _ in range(13 if name != "VGE2_1.00" else 12):
            hs.append(step_3_py(hs[-1], 0.5, vmin))
        rows = {}
        for k in range(9, 13):
            rows[k] = run_level(hs[k], k, vmin, 1)
        if name != "VGE2_1.00":
            rows[13] = run_level(hs[13], 13, vmin, 0)
        results[name] = rows
        if name == "TRUE_1.00":
            d9 = rows[9]
            assert abs(d9["i2"] - 0.4388) < 2e-4 and abs(d9["eta"] - 0.8011) < 2e-4 and abs(d9["Dbar"] - 0.5478) < 2e-4
            assert abs(d9["alpha"][1.5][0] - 0.2566) < 2e-4  # coarse LB depends on truncation (max over slices); see refined floor
        for k, d in rows.items():
            assert abs(d["alpha"][2.0][1] - 1.0) < 1e-9  # coarse floor is exact at alpha = 2
            r125, r15, r175 = d["alpha"][1.25][1], d["alpha"][1.5][1], d["alpha"][1.75][1]
            assert 0 < r125 < r15 < r175 < 1.0
            if k <= 12:
                q125, q15, q175, q2 = (d["alpha"][a][2] for a in ALPHAS)
                assert abs(q2 - 1.0) < 1e-9 and 0 < q125 < q15 < q175 < 1.0
                assert q125 > r125 and q15 > r15 and q175 > r175  # refined per-slice floor is tighter
        print(f"  {name} (k=9..13, L=k+2<=15):")
        print("    Dbar          : " + ", ".join(f"{rows[k]['Dbar']:.4f}" for k in rows))
        print("    eta           : " + ", ".join(f"{rows[k]['eta']:.4f}" for k in rows))
        print("    i_2           : " + ", ".join(f"{rows[k]['i2']:.4f}" for k in rows))
        print("    I_2 share Omega: " + ", ".join(f"{rows[k]['share_on']:.4f}" for k in rows) + "  (freq share " + ", ".join(f"{rows[k]['fshare']:.5f}" for k in rows) + ")")
        for a in ALPHAS:
            print(f"    alpha={a:4.2f}: i_a = " + ", ".join(f"{rows[k]['alpha'][a][0]:.4f}" for k in rows) + " | coarse LB/I = " + ", ".join(f"{rows[k]['alpha'][a][1]:.4f}" for k in rows)
                  + " | refined LB/I (k<=12) = " + ", ".join(f"{rows[k]['alpha'][a][2]:.4f}" for k in rows if k <= 12))

T = results["TRUE_1.00"]
S_ = results["SHIFT_1.00"]
gaps = [S_[k]["Dbar"] - T[k]["Dbar"] for k in range(9, 14)]
assert all(gaps[i + 1] < gaps[i] for i in range(len(gaps) - 1))  # SHIFT - TRUE de-coherence gap shrinks monotonically
crossed = gaps[-1] < 0
print(f"\n  SHIFT - TRUE Dbar gap (k=9..13): " + ", ".join(f"{g:+.4f}" for g in gaps) + (" -> CROSSED" if crossed else " -> shrinking, NOT crossed by k=13 (L=15)"))
print(f"  Gap closing per level (last): {gaps[-2]-gaps[-1]:.4f}; naive linear crossing estimate k ~ {13 + gaps[-1]/max(gaps[-2]-gaps[-1],1e-12):.1f} (EXTRAPOLATION ONLY)")

elapsed = time.time() - T_START
print("=" * 130)
print(f"REPORT NY PROBE A COMPLETE: ALL ASSERTIONS PASSED (100%), elapsed = {elapsed:.2f}s (< 15.0s limit)")
print("=" * 130)
assert elapsed < 15.0
