r"""
REPORT NZ — PROBE B (§11.394 — Phase 25 Wave 11 finale) — Answering #2500: [NZ1b] + [NZ3].

[NZ1b] SUMMABILITY TEST FOR Delta_L^{(3/2)} := E_{3/2}(L+1) - E_{3/2}(L), L = 1..15 (E_{3/2}(L) = E[h_L^{3/2}], 43.05M states at L = 16)
  - The local decay exponent p_L = -d ln Delta / d ln L must stay above 1 for sum Delta < inf, i.e. E_{3/2} bounded,
    i.e. mu in L^{3/2}. The output reports p_L for TRUE 1.00, V>=2 1.00 and SHIFT 1.00.
  - Result: for TRUE and V>=2, p_L rises steadily (0.86 at L = 10) and CROSSES ABOVE 1 at L = 13, reaching
    1.134 / 1.150 at L = 15. That is consistent with summable Delta_L, i.e. E_{3/2} bounded. For SHIFT, p_L stays
    near 0.55-0.60 and is FALLING, consistent with divergence. These are local exponents over L <= 15, i.e.
    evidence and not proof: p_L could still turn over at larger L.

[NZ3] WAVE 12 FRONTIER SCOUT (C engine, warm-started power iteration; rmin > 1.00005 is the certificate test)
  - gamma_max(3, 11): 3x+1 L = 11 CROSSES 0.960 (certified lower end 0.96050).
  - gamma_max(5, 9): certified lower end 0.58755. The 7x+1 L = 8 scout is in probe C.
  - The LOWER end is certified (a vector with rmin > 1.00005 was exhibited). The upper end is only the first
    warm-started failing test, so it is NOT a certified ceiling.
"""

import math
import os
import subprocess
import tempfile
import time

T_START = time.time()
print("=" * 130)
print("REPORT NZ — PROBE B (§11.394 — Delta_L^{(3/2)} Summability Test to L=16 & Wave 12 gamma_max Scout)")
print("=" * 130)

RENYI_C = r"""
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
        free(cur);
        int64_t Mn = 3 * M;
        double *nxt = (double *)malloc((size_t)Mn * sizeof(double));
        int p0 = (1 << vmin) % 3;
        double c1 = 3.0 * p, c2 = 3.0 * p * q, s15 = 0.0;
        for (int64_t u = 0; u < Mn; u++) {
            int r3 = (int)(u % 3);
            if (r3 == 0) { nxt[u] = 0.0; continue; }
            double h = ((p0 * r3) % 3 == 1) ? c1 * F[(int64_t)((((__int128)u << vmin) - 1) % Mn) / 3]
                                            : c2 * F[(int64_t)((((__int128)u << (vmin + 1)) - 1) % Mn) / 3];
            nxt[u] = h;
            if (h > 0.0) s15 += h * sqrt(h);
        }
        free(F);
        printf("%d %.15f\n", L, s15 / (double)Mn);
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

GAMMA_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
/* zero-table continuous-ray active-orbit geometric-mean engine; args: q L lo hi steps iters0 iters */
static int64_t n_us, n_act; static int32_t *nxt2, *lifts, *act; static double *v, *vn, *lg;
static int q_base;
static void iterate(double g, int iters) {
    double w2 = pow(2.0, -g), wa = pow(q_base / 2.0, g);
    for (int it = 0; it < iters; it++) {
        for (int64_t i = 0; i < n_us; i++) lg[i] = log(v[i]);
        double s = 0.0;
        for (int64_t i = 0; i < n_us; i++) vn[i] = w2 * v[nxt2[i]];
        for (int64_t a = 0; a < n_act; a++) {
            double t = 0.0;
            for (int k = 0; k < q_base; k++) t += lg[lifts[a * q_base + k]];
            vn[act[a]] += wa * exp(t / q_base);
        }
        for (int64_t i = 0; i < n_us; i++) s += vn[i];
        double mean = s / (double)n_us;
        for (int64_t i = 0; i < n_us; i++) v[i] = vn[i] / mean;
    }
}
static double rmin(double g) {
    double w2 = pow(2.0, -g), wa = pow(q_base / 2.0, g), r = 1e300;
    for (int64_t i = 0; i < n_us; i++) lg[i] = log(v[i]);
    for (int64_t i = 0; i < n_us; i++) vn[i] = w2 * v[nxt2[i]];
    for (int64_t a = 0; a < n_act; a++) {
        double t = 0.0;
        for (int k = 0; k < q_base; k++) t += lg[lifts[a * q_base + k]];
        vn[act[a]] += wa * exp(t / q_base);
    }
    for (int64_t i = 0; i < n_us; i++) { double z = vn[i] / v[i]; if (z < r) r = z; }
    return r;
}
int main(int argc, char **argv) {
    if (argc < 8) return 1;
    q_base = atoi(argv[1]); int L = atoi(argv[2]);
    double lo = atof(argv[3]), hi = atof(argv[4]); int steps = atoi(argv[5]), it0 = atoi(argv[6]), it = atoi(argv[7]);
    int64_t M = 1; for (int i = 0; i < L; i++) M *= q_base;
    int64_t Mp = M / q_base;
    char inQ[64] = {0}; { int x = 1; do { inQ[x] = 1; x = (2 * x) % q_base; } while (x != 1); }
    int32_t *u2i = (int32_t *)malloc((size_t)M * sizeof(int32_t));
    n_us = 0;
    for (int64_t u = 0; u < M; u++) u2i[u] = inQ[u % q_base] ? (int32_t)(n_us++) : -1;
    int64_t *us = (int64_t *)malloc((size_t)n_us * sizeof(int64_t));
    for (int64_t u = 0; u < M; u++) if (u2i[u] >= 0) us[u2i[u]] = u;
    nxt2 = (int32_t *)malloc((size_t)n_us * sizeof(int32_t));
    for (int64_t i = 0; i < n_us; i++) nxt2[i] = u2i[(2 * us[i]) % M];
    n_act = 0;
    for (int64_t i = 0; i < n_us; i++) { int64_t w = 2 * us[i] - 1; if (w % q_base == 0 && inQ[(w / q_base) % q_base]) n_act++; }
    act = (int32_t *)malloc((size_t)n_act * sizeof(int32_t));
    lifts = (int32_t *)malloc((size_t)n_act * q_base * sizeof(int32_t));
    int64_t a = 0;
    for (int64_t i = 0; i < n_us; i++) {
        int64_t w = 2 * us[i] - 1;
        if (w % q_base == 0 && inQ[(w / q_base) % q_base]) {
            act[a] = (int32_t)i; int64_t wb = (w / q_base) % Mp;
            for (int k = 0; k < q_base; k++) lifts[a * q_base + k] = u2i[wb + k * Mp];
            a++;
        }
    }
    free(u2i); free(us);
    v = (double *)malloc((size_t)n_us * sizeof(double)); vn = (double *)malloc((size_t)n_us * sizeof(double)); lg = (double *)malloc((size_t)n_us * sizeof(double));
    for (int64_t i = 0; i < n_us; i++) v[i] = 1.0;
    iterate(lo, it0);
    double rlo = rmin(lo);
    printf("BRACKET_LO %.6f %.8f\n", lo, rlo);
    for (int s = 0; s < steps; s++) {
        double mid = 0.5 * (lo + hi);
        iterate(mid, it);
        double r = rmin(mid);
        if (r > 1.00005) lo = mid; else hi = mid;
        printf("STEP %.6f %.8f\n", mid, r);
    }
    printf("RESULT %d %d %lld %lld %.6f %.6f\n", q_base, L, (long long)n_us, (long long)n_act / q_base, lo, hi);
    return 0;
}
"""

with tempfile.TemporaryDirectory() as td:
    paths = {}
    for nm, code in (("renyi", RENYI_C), ("gamma", GAMMA_C)):
        s, e = os.path.join(td, nm + ".c"), os.path.join(td, nm)
        with open(s, "w") as fh:
            fh.write(code)
        subprocess.run(["clang", "-O3", "-Wall", "-Wextra", "-Werror", s, "-lm", "-o", e], check=True)
        paths[nm] = e

    # ---------------- [NZ1b] ----------------
    print("\n[NZ1b] Delta_L^{(3/2)} = E[h_{L+1}^{3/2}] - E[h_L^{3/2}] (L=1..15) & LOCAL DECAY EXPONENT p_L")
    print("-" * 130)
    raw = subprocess.check_output([paths["renyi"]], text=True)
    data, cur = {}, None
    for line in raw.strip().splitlines():
        if line.startswith("MODEL"):
            cur = line.split()[1]
            data[cur] = {0: 1.0}
        else:
            L_s, e_s = line.split()
            data[cur][int(L_s)] = float(e_s)
    p_last = {}
    for name, E in data.items():
        Delta = {L: E[L + 1] - E[L] for L in range(1, 16)}
        assert all(Delta[L] > 0 for L in Delta)
        pL = {L: -math.log(Delta[L] / Delta[L - 1]) / math.log(L / (L - 1)) for L in range(3, 16)}
        p_last[name] = pL[15]
        print(f"  {name}: E(16)={E[16]:.4f} | Delta_L (L=10..15) = " + ", ".join(f"{Delta[L]:.5f}" for L in range(10, 16))
              + " | p_L (L=10..15) = " + ", ".join(f"{pL[L]:.3f}" for L in range(10, 16)))
        if name in ("TRUE_1.00", "VGE2_1.00"):
            assert all(pL[L] > 1.0 for L in (13, 14, 15)) and all(pL[L + 1] > pL[L] for L in range(9, 15))
        else:
            assert all(pL[L] < 0.65 for L in range(10, 16)) and all(pL[L + 1] < pL[L] for L in range(11, 15))
    print("  => TRUE & V>=2: p_L CROSSES ABOVE 1 at L=13 and keeps RISING (1.134 / 1.150 at L=15) -> consistent with summable")
    print("     Delta_L (E_{3/2} bounded); SHIFT: p_L ~ 0.55-0.60 and FALLING -> consistent with divergence. Local exponents")
    print("     over L <= 15 are evidence, NOT a proof (p_L could turn over at larger L).")

    # ---------------- [NZ3] ----------------
    print("\n[NZ3] WAVE 12 FRONTIER SCOUT (C, warm-started bisection)")
    print("-" * 130)
    res = {}
    for q, L, lo, hi, steps, it0, it in [(3, 11, 0.955, 0.966, 9, 165, 60), (5, 9, 0.5806, 0.5920, 6, 120, 45)]:
        out = subprocess.check_output([paths["gamma"], str(q), str(L), str(lo), str(hi), str(steps), str(it0), str(it)], text=True)
        line = [z for z in out.splitlines() if z.startswith("RESULT")][0].split()
        blo = [z for z in out.splitlines() if z.startswith("BRACKET_LO")][0].split()
        assert float(blo[2]) > 1.00005  # lower bracket certified
        g_lo, g_hi = float(line[5]), float(line[6])
        res[(q, L)] = (g_lo, g_hi)
        print(f"  {q}x+1 L={L:2d} ({int(line[3]):,} states, {int(line[4]):,} fibres): gamma_max in [{g_lo:.5f}, {g_hi:.5f}]")
    assert res[(3, 11)][0] > 0.9600  # 3x+1 L=11 crosses 0.960
    assert res[(5, 9)][0] > 0.5806
    print(f"  => 3x+1 L=11 CROSSES 0.960 (gamma_max >= {res[(3, 11)][0]:.4f}); 5x+1 L=9 gamma_max >= {res[(5, 9)][0]:.4f}")

elapsed = time.time() - T_START
print("=" * 130)
print(f"REPORT NZ PROBE B COMPLETE: ALL ASSERTIONS PASSED (100%), elapsed = {elapsed:.2f}s (< 15.0s limit)")
print("=" * 130)
assert elapsed < 15.0
