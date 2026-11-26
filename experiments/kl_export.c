/*
 * Exact integer certificate exporter for Krasikov-Lagarias (2003) operator T_gamma on U_K = (Z/3^K Z)^x.
 * Given K, gamma_num, gamma_den, and integer scale S (e.g., S = 10000), computes the Perron-Frobenius
 * eigenvector z of T_gamma, quantizes to strictly positive integers u[i] = round(S * z[i] / min_z),
 * and verifies in EXACT 128-bit integer arithmetic that:
 *   D * u[i] < A2 * u[dbl[i]] + (pred[i] >= 0 ? A32 * min(u[p], u[p+M], u[p+2*M]) : 0)
 * for ALL i = 0 .. N-1, where A2 / D <= 2^(-gamma) and A32 / D <= (3/2)^gamma!
 *
 * Compile: gcc -O3 -march=native experiments/kl_export.c -lm -o experiments/kl_export
 * Usage:   ./experiments/kl_export <K> <gamma_num> <gamma_den> <A2> <A32> <D> <scale_S> <out_path>
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

static inline int64_t t_to_idx(int64_t t) { return 2 * (t / 3) + (t % 3) - 1; }
static inline int64_t idx_to_t(int64_t i) { return 3 * (i / 2) + (i & 1) + 1; }

int main(int argc, char **argv) {
    if (argc < 9) {
        fprintf(stderr, "Usage: %s K g_num g_den A2 A32 D scale_S out_path\n", argv[0]);
        return 1;
    }
    int K = atoi(argv[1]);
    int64_t g_num = atoll(argv[2]);
    int64_t g_den = atoll(argv[3]);
    int64_t A2 = atoll(argv[4]);
    int64_t A32 = atoll(argv[5]);
    int64_t D = atoll(argv[6]);
    double scale_S = atof(argv[7]);
    const char *out_path = argv[8];

    double gamma = (double)g_num / (double)g_den;
    double c2 = (double)A2 / (double)D;
    double c32 = (double)A32 / (double)D;

    int64_t modK = 1;
    for (int j = 0; j < K; j++) modK *= 3;
    int64_t modK1 = modK / 3;
    int64_t N = 2 * modK1;
    int64_t M = 2 * (modK1 / 3);

    int32_t *dbl = (int32_t *)malloc((size_t)N * sizeof(int32_t));
    int32_t *pred = (int32_t *)malloc((size_t)N * sizeof(int32_t));
    double *z = (double *)malloc((size_t)N * sizeof(double));
    double *zn = (double *)malloc((size_t)N * sizeof(double));
    double *w = (double *)malloc((size_t)M * sizeof(double));

    for (int64_t i = 0; i < N; i++) {
        int64_t t = idx_to_t(i);
        dbl[i] = (int32_t)t_to_idx((2 * t) % modK);
        int64_t r9 = t % 9;
        if (r9 == 2 || r9 == 8) {
            pred[i] = (int32_t)t_to_idx(((2 * t - 1) / 3) % modK1);
        } else {
            pred[i] = -1;
        }
        z[i] = 1.0;
    }

    /* Power iteration with exact rational weights c2 = A2/D, c32 = A32/D!
     * Converge until max_r - min_r < 1e-8 (so z is super close to true Perron eigenvector, maximizing min_r!) */
    double min_r = 0.0, max_r = 2.0;
    int it_done = 0;
    for (int it = 1; it <= 50000; it++) {
        for (int64_t j = 0; j < M; j++) {
            double a = z[j], b = z[j + M], c = z[j + 2 * M];
            double mn = a < b ? a : b;
            w[j] = mn < c ? mn : c;
        }
        min_r = 1e300; max_r = 0.0;
        for (int64_t i = 0; i < N; i++) {
            double val = c2 * z[dbl[i]];
            int32_t p = pred[i];
            if (p >= 0) val += c32 * w[p];
            zn[i] = val;
            double rat = val / z[i];
            if (rat < min_r) min_r = rat;
            if (rat > max_r) max_r = rat;
        }
        double inv_s = 1.0 / zn[0];
        for (int64_t i = 0; i < N; i++) zn[i] *= inv_s;
        double *tmp = z; z = zn; zn = tmp;
        it_done = it;
        if (max_r - min_r < 1e-8 && it >= 200) break;
    }

    /* Find min(z) and max(z) */
    double zmin = 1e300, zmax = 0.0;
    for (int64_t i = 0; i < N; i++) {
        if (z[i] < zmin) zmin = z[i];
        if (z[i] > zmax) zmax = z[i];
    }

    /* Quantize to positive integers u[i] = llround(scale_S * z[i] / zmin) */
    int64_t *u = (int64_t *)malloc((size_t)N * sizeof(int64_t));
    int64_t umin = (int64_t)1e18, umax = 0;
    for (int64_t i = 0; i < N; i++) {
        int64_t v = (int64_t)llround(scale_S * (z[i] / zmin));
        if (v < 1) v = 1;
        u[i] = v;
        if (v < umin) umin = v;
        if (v > umax) umax = v;
    }

    /* EXACT 128-bit integer verification of ALL N inequalities! */
    int64_t *wu = (int64_t *)malloc((size_t)M * sizeof(int64_t));
    for (int64_t j = 0; j < M; j++) {
        int64_t a = u[j], b = u[j + M], c = u[j + 2 * M];
        int64_t mn = a < b ? a : b;
        wu[j] = mn < c ? mn : c;
    }
    int64_t fail_cnt = 0;
    __int128 min_diff = ((__int128)1 << 100);
    double min_int_ratio = 1e300;
    for (int64_t i = 0; i < N; i++) {
        __int128 lhs = (__int128)D * (__int128)u[i];
        __int128 rhs = (__int128)A2 * (__int128)u[dbl[i]];
        int32_t p = pred[i];
        if (p >= 0) rhs += (__int128)A32 * (__int128)wu[p];
        __int128 diff = rhs - lhs;
        if (diff <= 0) fail_cnt++;
        if (diff < min_diff) min_diff = diff;
        double rat = (double)rhs / (double)lhs;
        if (rat < min_int_ratio) min_int_ratio = rat;
    }

    printf("K=%d gamma=%lld/%lld (%.6f) | iters=%d | cont min_r=%.8f max_r=%.8f | zmax/zmin=%.4f\n",
           K, (long long)g_num, (long long)g_den, gamma, it_done, min_r, max_r, zmax / zmin);
    printf("  INT CERT: scale=%.0f | u in [%lld, %lld] | fails=%lld | min(rhs-lhs)=%lld | min_int_ratio=%.8f\n",
           scale_S, (long long)umin, (long long)umax, (long long)fail_cnt, (long long)min_diff, min_int_ratio);

    if (fail_cnt == 0 && out_path[0] != '-') {
        FILE *fp = fopen(out_path, "wb");
        if (!fp) { perror("fopen"); return 2; }
        /* Write compact text header + integer list */
        fprintf(fp, "# K=%d N=%lld gamma=%lld/%lld A2=%lld A32=%lld D=%lld umin=%lld umax=%lld min_diff=%lld\n",
                K, (long long)N, (long long)g_num, (long long)g_den,
                (long long)A2, (long long)A32, (long long)D,
                (long long)umin, (long long)umax, (long long)min_diff);
        for (int64_t i = 0; i < N; i++) {
            fprintf(fp, "%lld%c", (long long)u[i], (i % 16 == 15 || i + 1 == N) ? '\n' : ' ');
        }
        fclose(fp);
    }

    free(dbl); free(pred); free(z); free(zn); free(w); free(u); free(wu);
    return (fail_cnt == 0) ? 0 : 3;
}
