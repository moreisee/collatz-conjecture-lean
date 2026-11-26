/*
 * Ultra-fast 2x-compressed C solver & exact 128-bit certificate exporter for the
 * Krasikov-Lagarias (2003) system L_k^{NT} on 3^(k-1) states (m = 3*i + 2, 0 <= i < 3^(k-1)):
 *
 *   (T_gamma c)[i] = 2^(-2*gamma) * c[(4*i + 2) % 3^(k-1)]
 *                  + (i % 3 == 0 ? (3/4)^gamma * min3(c, (4*(i/3)) % 3^(k-2))     : 0)
 *                  + (i % 3 == 2 ? (3/2)^gamma * min3(c, (2*(i/3) + 1) % 3^(k-2)) : 0)
 *
 * where min3(c, r) = min(c[r], c[r + 3^(k-2)], c[r + 2 * 3^(k-2)]).
 *
 * Modes:
 *   ./kl_compressed sweep <K_max>
 *   ./kl_compressed export <K> <W4> <W34> <W32> <W_lhs> <scale_S> <out_path>
 *
 * Compile: gcc -O3 -march=native experiments/kl_compressed.c -lm -o experiments/kl_compressed
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef struct {
    int K;
    int64_t N;   /* 3^(K-1) */
    int64_t M;   /* 3^(K-2) */
    double *c;
    double *cn;
    double *w;
} KLComp;

static void klc_init(KLComp *st, int K, const KLComp *prev) {
    st->K = K;
    int64_t N = 1;
    for (int j = 0; j < K - 1; j++) N *= 3;
    st->N = N;
    st->M = N / 3;
    st->c = (double *)malloc((size_t)N * sizeof(double));
    st->cn = (double *)malloc((size_t)N * sizeof(double));
    st->w = (double *)malloc((size_t)st->M * sizeof(double));
    if (!st->c || !st->cn || !st->w) { fprintf(stderr, "OOM at K=%d\n", K); exit(1); }
    if (prev != NULL) {
        int64_t Np = prev->N;
        for (int64_t i = 0; i < N; i++) st->c[i] = prev->c[i % Np];
    } else {
        for (int64_t i = 0; i < N; i++) st->c[i] = 1.0;
    }
}

static void klc_free(KLComp *st) {
    free(st->c); free(st->cn); free(st->w);
}

/* One power iteration step with weights (w4, w34, w32); ZERO index arrays needed (O(1) RAM per state)! */
static void klc_step(KLComp *st, double w4, double w34, double w32, double *out_min, double *out_max) {
    int64_t N = st->N;
    int64_t M = st->M;
    const double *c = st->c;
    double *w = st->w;
    double *cn = st->cn;

    for (int64_t r = 0; r < M; r++) {
        double a = c[r], b = c[r + M], d = c[r + 2 * M];
        double mn = a < b ? a : b;
        w[r] = mn < d ? mn : d;
    }

    double min_r = 1e300, max_r = 0.0;
    int64_t n4 = 2 % N; /* (4*i + 2) % N tracked incrementally! */
    int64_t r0 = 0;     /* (4*q) % M tracked incrementally! */
    int64_t r2 = 1 % M; /* (2*q + 1) % M tracked incrementally! */

    /* Process in blocks of 3: i = 3*q + 0, 3*q + 1, 3*q + 2 */
    for (int64_t q = 0; q < M; q++) {
        int64_t i0 = 3 * q;
        /* i = 3q + 0 */
        double v0 = w4 * c[n4] + w34 * w[r0];
        cn[i0] = v0;
        double rat0 = v0 / c[i0];
        if (rat0 < min_r) min_r = rat0;
        if (rat0 > max_r) max_r = rat0;
        n4 += 4; while (n4 >= N) n4 -= N;

        /* i = 3q + 1 */
        double v1 = w4 * c[n4];
        cn[i0 + 1] = v1;
        double rat1 = v1 / c[i0 + 1];
        if (rat1 < min_r) min_r = rat1;
        if (rat1 > max_r) max_r = rat1;
        n4 += 4; while (n4 >= N) n4 -= N;

        /* i = 3q + 2 */
        double v2 = w4 * c[n4] + w32 * w[r2];
        cn[i0 + 2] = v2;
        double rat2 = v2 / c[i0 + 2];
        if (rat2 < min_r) min_r = rat2;
        if (rat2 > max_r) max_r = rat2;
        n4 += 4; while (n4 >= N) n4 -= N;

        r0 += 4; while (r0 >= M) r0 -= M;
        r2 += 2; while (r2 >= M) r2 -= M;
    }

    double inv_s = 1.0 / cn[0];
    for (int64_t i = 0; i < N; i++) cn[i] *= inv_s;
    double *tmp = st->c; st->c = st->cn; st->cn = tmp;
    *out_min = min_r;
    *out_max = max_r;
}

static int klc_test_gamma(KLComp *st, double gamma, int max_iters, double tol, double *mn, double *mx) {
    double w4 = pow(2.0, -2.0 * gamma);
    double w34 = pow(0.75, gamma);
    double w32 = pow(1.5, gamma);
    for (int it = 1; it <= max_iters; it++) {
        klc_step(st, w4, w34, w32, mn, mx);
        if (*mn > 1.0 + 1e-12) return 1;
        if (*mx < 1.0 - 1e-12) return -1;
        if (*mx - *mn < tol) return (0.5 * (*mn + *mx) > 1.0) ? 1 : -1;
    }
    return 0;
}

static int run_sweep(int K_max) {
    KLComp prev;
    int has_prev = 0;
    double lo = 0.30;
    for (int K = 2; K <= K_max; K++) {
        KLComp st;
        klc_init(&st, K, has_prev ? &prev : NULL);
        if (has_prev) klc_free(&prev);
        double hi = 0.95, cur_lo = lo, mn = 0, mx = 0;
        for (int b = 0; b < 24; b++) {
            double mid = 0.5 * (cur_lo + hi);
            int res = klc_test_gamma(&st, mid, 50000, 1e-9, &mn, &mx);
            if (res == 1) cur_lo = mid;
            else if (res == -1) hi = mid;
            else {
                res = klc_test_gamma(&st, mid, 200000, 1e-10, &mn, &mx);
                if (res == 1 || 0.5 * (mn + mx) > 1.0) cur_lo = mid;
                else hi = mid;
            }
        }
        klc_test_gamma(&st, cur_lo - 1e-6, 100000, 1e-9, &mn, &mx);
        /* Measure fiber flatness max_r (max_c / min_c) and dynamic range zmax/zmin */
        double zmin = 1e300, zmax = 0.0, max_fib = 0.0;
        for (int64_t i = 0; i < st.N; i++) {
            if (st.c[i] < zmin) zmin = st.c[i];
            if (st.c[i] > zmax) zmax = st.c[i];
        }
        for (int64_t r = 0; r < st.M; r++) {
            double a = st.c[r], b = st.c[r + st.M], d = st.c[r + 2 * st.M];
            double fmn = a < b ? (a < d ? a : d) : (b < d ? b : d);
            double fmx = a > b ? (a > d ? a : d) : (b > d ? b : d);
            if (fmx / fmn > max_fib) max_fib = fmx / fmn;
        }
        printf("K = %2d (3^%2d = %9lld states): max gamma = %.7f | 1-gamma = %.6f | zmax/zmin = %7.2f | max_fiber_ratio = %.4f\n",
               K, K - 1, (long long)st.N, cur_lo, 1.0 - cur_lo, zmax / zmin, max_fib);
        fflush(stdout);
        lo = cur_lo;
        prev = st;
        has_prev = 1;
    }
    if (has_prev) klc_free(&prev);
    return 0;
}

static int run_export(int K, int64_t W4, int64_t W34, int64_t W32, int64_t Wlhs, double scale_S, const char *out_path) {
    KLComp st;
    klc_init(&st, K, NULL);
    double w4 = (double)W4 / (double)Wlhs;
    double w34 = (double)W34 / (double)Wlhs;
    double w32 = (double)W32 / (double)Wlhs;
    double mn = 0.0, mx = 2.0;
    int it_done = 0;
    for (int it = 1; it <= 50000; it++) {
        klc_step(&st, w4, w34, w32, &mn, &mx);
        it_done = it;
        if (mx - mn < 1e-8 && it >= 150) break;
    }

    double zmin = 1e300, zmax = 0.0;
    for (int64_t i = 0; i < st.N; i++) {
        if (st.c[i] < zmin) zmin = st.c[i];
        if (st.c[i] > zmax) zmax = st.c[i];
    }

    int64_t *u = (int64_t *)malloc((size_t)st.N * sizeof(int64_t));
    int64_t umin = (int64_t)1e18, umax = 0;
    for (int64_t i = 0; i < st.N; i++) {
        int64_t v = (int64_t)llround(scale_S * (st.c[i] / zmin));
        if (v < 1) v = 1;
        u[i] = v;
        if (v < umin) umin = v;
        if (v > umax) umax = v;
    }

    /* EXACT 128-bit integer verification of ALL 3^(K-1) inequalities! */
    int64_t N = st.N, M = st.M;
    int64_t fail_cnt = 0;
    __int128 min_diff = ((__int128)1 << 100);
    double min_int_ratio = 1e300;
    for (int64_t i = 0; i < N; i++) {
        int64_t n4 = (4 * i + 2) % N;
        __int128 lhs = (__int128)Wlhs * (__int128)u[i];
        __int128 rhs = (__int128)W4 * (__int128)u[n4];
        int64_t mod3 = i % 3;
        if (mod3 == 0) {
            int64_t r = (4 * (i / 3)) % M;
            int64_t a = u[r], b = u[r + M], d = u[r + 2 * M];
            int64_t mn3 = a < b ? (a < d ? a : d) : (b < d ? b : d);
            rhs += (__int128)W34 * (__int128)mn3;
        } else if (mod3 == 2) {
            int64_t r = (2 * (i / 3) + 1) % M;
            int64_t a = u[r], b = u[r + M], d = u[r + 2 * M];
            int64_t mn3 = a < b ? (a < d ? a : d) : (b < d ? b : d);
            rhs += (__int128)W32 * (__int128)mn3;
        }
        __int128 diff = rhs - lhs;
        if (diff <= 0) fail_cnt++;
        if (diff < min_diff) min_diff = diff;
        double rat = (double)rhs / (double)lhs;
        if (rat < min_int_ratio) min_int_ratio = rat;
    }

    printf("COMPRESSED K=%d (N=3^%d=%lld) | iters=%d | cont min_r=%.8f | u in [%lld, %lld] | fails=%lld | min_diff=%lld | int_ratio=%.8f\n",
           K, K - 1, (long long)N, it_done, mn, (long long)umin, (long long)umax,
           (long long)fail_cnt, (long long)min_diff, min_int_ratio);

    if (fail_cnt == 0 && out_path[0] != '-') {
        FILE *fp = fopen(out_path, "wb");
        if (!fp) { perror("fopen"); free(u); klc_free(&st); return 2; }
        fprintf(fp, "# COMPRESSED_KL K=%d N=%lld W4=%lld W34=%lld W32=%lld Wlhs=%lld umin=%lld umax=%lld min_diff=%lld\n",
                K, (long long)N, (long long)W4, (long long)W34, (long long)W32, (long long)Wlhs,
                (long long)umin, (long long)umax, (long long)min_diff);
        for (int64_t i = 0; i < N; i++) {
            fprintf(fp, "%lld%c", (long long)u[i], (i % 16 == 15 || i + 1 == N) ? '\n' : ' ');
        }
        fclose(fp);
    }

    free(u);
    klc_free(&st);
    return (fail_cnt == 0) ? 0 : 3;
}

int main(int argc, char **argv) {
    if (argc >= 3 && strcmp(argv[1], "sweep") == 0) {
        return run_sweep(atoi(argv[2]));
    } else if (argc >= 9 && strcmp(argv[1], "export") == 0) {
        return run_export(atoi(argv[2]), atoll(argv[3]), atoll(argv[4]), atoll(argv[5]),
                          atoll(argv[6]), atof(argv[7]), argv[8]);
    }
    fprintf(stderr, "Usage:\n  %s sweep <K_max>\n  %s export <K> <W4> <W34> <W32> <W_lhs> <scale_S> <out_path>\n", argv[0], argv[0]);
    return 1;
}
