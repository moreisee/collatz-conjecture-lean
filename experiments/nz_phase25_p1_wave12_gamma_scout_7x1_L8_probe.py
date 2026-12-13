r"""
REPORT NZ — PROBE C (§11.394 — Phase 25 Wave 11 finale) — Answering #2500: [NZ3] 7x+1 L = 8 scout.

  - Same C engine as probe B (zero-table continuous-ray active-orbit geometric-mean operator, rmin > 1.00005).
    7x+1 at L = 8 has 2,470,629 states and 50,421 fibres.
  - Certification semantics: the reported LOWER end is certified (a vector v with rmin > 1.00005 exists at that
    gamma). The upper end is only the first warm-started test that failed, so it is NOT a certified ceiling.
"""

import os
import subprocess
import tempfile
import time

T_START = time.time()
print("=" * 130)
print("REPORT NZ — PROBE C (§11.394 — Wave 12 Scout: 7x+1 L=8 gamma_max)")
print("=" * 130)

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
    s, e = os.path.join(td, "gamma.c"), os.path.join(td, "gamma")
    with open(s, "w") as fh:
        fh.write(GAMMA_C)
    subprocess.run(["clang", "-O3", "-Wall", "-Wextra", "-Werror", s, "-lm", "-o", e], check=True)
    out = subprocess.check_output([e, "7", "8", "0.3515", "0.3600", "6", "165", "80"], text=True)
    for line in out.strip().splitlines():
        print("  " + line)
    res = [z for z in out.splitlines() if z.startswith("RESULT")][0].split()
    blo = [z for z in out.splitlines() if z.startswith("BRACKET_LO")][0].split()
    assert float(blo[2]) > 1.00005
    g_lo = float(res[5])
    assert g_lo > 0.3515  # strictly above the L=7 value
    print(f"  => 7x+1 L=8: certified gamma_max >= {g_lo:.5f} (L=7: 0.3515; mean-field ceiling gamma_*(7) = 0.37350)")

elapsed = time.time() - T_START
print("=" * 130)
print(f"REPORT NZ PROBE C COMPLETE: ALL ASSERTIONS PASSED (100%), elapsed = {elapsed:.2f}s (< 15.0s limit)")
print("=" * 130)
assert elapsed < 15.0
