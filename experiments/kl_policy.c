/*
 * Multi-threaded Krasikov-Lagarias (2003) Minimax Policy & Eigenvector Analyzer (K = 2..18)
 *
 * Solves the exact 2x-compressed L_K^{NT} operator on N = 3^(K-1) states:
 *   (T_gamma c)[i] = 2^(-2*gamma) * c[(4*i + 2) % N]
 *                  + (i % 3 == 0 ? (3/4)^gamma * min3(c, (4*(i/3)) % M)     : 0)
 *                  + (i % 3 == 2 ? (3/2)^gamma * min3(c, (2*(i/3) + 1) % M) : 0)
 *
 * Extracts at each K = 2..K_max:
 *   - Exact optimal gamma(K) to ~1e-8 (with warm-start from K-1)
 *   - Dynamic range c_max / c_min, max_fiber_ratio, and exact Jensen averaging ratio
 *       R_avg(K) = (sum_r min3(c, r)) / (sum_r mean3(c, r))
 *   - Exact argmin state i_min and argmax state i_max (decimal & base-3 trits)
 *   - Exact active argmin policy j*(r) in {0, 1, 2}:
 *       * marginal frequencies (p0, p1, p2)
 *       * tie fractions (second_min / min < 1 + eps for eps = 1e-6, 1e-4, 1e-2)
 *       * parent-lift agreement: P(j*_K(r) == j*_{K-1}(r % 3^(K-3)))
 *       * 3-adic low-trit predictability (from r % 27)
 *       * 3-adic high-trit predictability (from top 3 trits)
 *       * fiber-neighbor agreement P(j*(r) == j*(r + M/3)) & x4-cycle neighbor agreement
 *   - Optionally dumps (c*, j*) for small K <= 11 to stdout/file for Python spectral analysis.
 *
 * Compile: gcc -O3 -march=native -pthread experiments/kl_policy.c -lm -o experiments/kl_policy
 * Run:     ./experiments/kl_policy 18 8
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

typedef struct {
    int K;
    int64_t N;   /* 3^(K-1) */
    int64_t M;   /* 3^(K-2) */
    double *c;
    double *cn;
    double *w;
} KLState;

typedef struct {
    KLState *st;
    double w4, w34, w32;
    int64_t q_lo, q_hi;
    int64_t r_lo, r_hi;
    double local_min, local_max;
} WorkerArg;

static void *worker_w(void *arg) {
    WorkerArg *a = (WorkerArg *)arg;
    const double *c = a->st->c;
    double *w = a->st->w;
    int64_t M = a->st->M;
    for (int64_t r = a->r_lo; r < a->r_hi; r++) {
        double x = c[r], y = c[r + M], z = c[r + 2 * M];
        double mn = x < y ? x : y;
        w[r] = mn < z ? mn : z;
    }
    return NULL;
}

static void *worker_step(void *arg) {
    WorkerArg *a = (WorkerArg *)arg;
    const double *c = a->st->c;
    const double *w = a->st->w;
    double *cn = a->st->cn;
    int64_t N = a->st->N;
    int64_t M = a->st->M;
    double w4 = a->w4, w34 = a->w34, w32 = a->w32;

    double min_r = 1e300, max_r = 0.0;
    int64_t q0 = a->q_lo;
    int64_t n4 = (12 * q0 + 2) % N;
    int64_t r0 = (4 * q0) % M;
    int64_t r2 = (2 * q0 + 1) % M;

    for (int64_t q = q0; q < a->q_hi; q++) {
        int64_t i0 = 3 * q;

        double v0 = w4 * c[n4] + w34 * w[r0];
        cn[i0] = v0;
        double rat0 = v0 / c[i0];
        if (rat0 < min_r) min_r = rat0;
        if (rat0 > max_r) max_r = rat0;
        n4 += 4; while (n4 >= N) n4 -= N;

        double v1 = w4 * c[n4];
        cn[i0 + 1] = v1;
        double rat1 = v1 / c[i0 + 1];
        if (rat1 < min_r) min_r = rat1;
        if (rat1 > max_r) max_r = rat1;
        n4 += 4; while (n4 >= N) n4 -= N;

        double v2 = w4 * c[n4] + w32 * w[r2];
        cn[i0 + 2] = v2;
        double rat2 = v2 / c[i0 + 2];
        if (rat2 < min_r) min_r = rat2;
        if (rat2 > max_r) max_r = rat2;
        n4 += 4; while (n4 >= N) n4 -= N;

        r0 += 4; while (r0 >= M) r0 -= M;
        r2 += 2; while (r2 >= M) r2 -= M;
    }
    a->local_min = min_r;
    a->local_max = max_r;
    return NULL;
}

typedef struct {
    double *arr;
    int64_t lo, hi;
    double inv_s;
} ScaleArg;

static void *worker_scale(void *arg) {
    ScaleArg *a = (ScaleArg *)arg;
    double *arr = a->arr;
    double inv_s = a->inv_s;
    for (int64_t i = a->lo; i < a->hi; i++) arr[i] *= inv_s;
    return NULL;
}

static void kl_init(KLState *st, int K, const KLState *prev) {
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

static void kl_free(KLState *st) {
    free(st->c); free(st->cn); free(st->w);
}

static void kl_step_mt(KLState *st, double w4, double w34, double w32, int nthreads,
                       double *out_min, double *out_max) {
    if (nthreads <= 1 || st->M < 8192) {
        WorkerArg a = {st, w4, w34, w32, 0, st->M, 0, st->M, 1e300, 0.0};
        worker_w(&a);
        worker_step(&a);
        double inv_s = 1.0 / st->cn[0];
        for (int64_t i = 0; i < st->N; i++) st->cn[i] *= inv_s;
        double *tmp = st->c; st->c = st->cn; st->cn = tmp;
        *out_min = a.local_min; *out_max = a.local_max;
        return;
    }

    pthread_t th[32];
    WorkerArg args[32];
    if (nthreads > 32) nthreads = 32;

    for (int t = 0; t < nthreads; t++) {
        args[t].st = st;
        args[t].w4 = w4; args[t].w34 = w34; args[t].w32 = w32;
        args[t].r_lo = (st->M * t) / nthreads;
        args[t].r_hi = (st->M * (t + 1)) / nthreads;
        args[t].q_lo = args[t].r_lo;
        args[t].q_hi = args[t].r_hi;
        pthread_create(&th[t], NULL, worker_w, &args[t]);
    }
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);

    for (int t = 0; t < nthreads; t++) {
        pthread_create(&th[t], NULL, worker_step, &args[t]);
    }
    double min_r = 1e300, max_r = 0.0;
    for (int t = 0; t < nthreads; t++) {
        pthread_join(th[t], NULL);
        if (args[t].local_min < min_r) min_r = args[t].local_min;
        if (args[t].local_max > max_r) max_r = args[t].local_max;
    }

    double inv_s = 1.0 / st->cn[0];
    ScaleArg sargs[32];
    for (int t = 0; t < nthreads; t++) {
        sargs[t].arr = st->cn;
        sargs[t].lo = (st->N * t) / nthreads;
        sargs[t].hi = (st->N * (t + 1)) / nthreads;
        sargs[t].inv_s = inv_s;
        pthread_create(&th[t], NULL, worker_scale, &sargs[t]);
    }
    for (int t = 0; t < nthreads; t++) pthread_join(th[t], NULL);

    double *tmp = st->c; st->c = st->cn; st->cn = tmp;
    *out_min = min_r;
    *out_max = max_r;
}

static int kl_test_gamma(KLState *st, double gamma, int max_iters, double tol, int nthreads,
                         double *mn, double *mx) {
    double w4 = pow(2.0, -2.0 * gamma);
    double w34 = pow(0.75, gamma);
    double w32 = pow(1.5, gamma);
    for (int it = 1; it <= max_iters; it++) {
        kl_step_mt(st, w4, w34, w32, nthreads, mn, mx);
        if (*mn > 1.0 + 1e-12) return 1;
        if (*mx < 1.0 - 1e-12) return -1;
        if (*mx - *mn < tol) return (0.5 * (*mn + *mx) > 1.0) ? 1 : -1;
    }
    return 0;
}

static void fmt_base3(int64_t x, int digits, char *buf) {
    for (int d = digits - 1; d >= 0; d--) {
        buf[d] = (char)('0' + (x % 3));
        x /= 3;
    }
    buf[digits] = '\0';
}

int main(int argc, char **argv) {
    int K_max = (argc >= 2) ? atoi(argv[1]) : 17;
    int nthreads = (argc >= 3) ? atoi(argv[2]) : 8;

    KLState prev;
    int has_prev = 0;
    uint8_t *prev_j = NULL;
    int64_t prev_M = 0;
    double lo = 0.30;

    printf("# KL_POLICY_SWEEP K_max=%d threads=%d\n", K_max, nthreads);
    printf("K | N | gamma | 1-gamma | zmax/zmin | R_avg | max_fib | p0 | p1 | p2 | tie1e-4 | tie1e-2 | parent_eq | low27_acc | hi27_acc | fib_nbr | x4_nbr | i_min_b3 | i_max_b3 | sec\n");
    fflush(stdout);

    for (int K = 2; K <= K_max; K++) {
        struct timespec ts0, ts1;
        clock_gettime(CLOCK_MONOTONIC, &ts0);

        KLState st;
        kl_init(&st, K, has_prev ? &prev : NULL);
        if (has_prev) kl_free(&prev);

        double cur_lo = lo;
        double hi = (K <= 5) ? 0.90 : (cur_lo + 0.035);
        if (hi > 0.99) hi = 0.99;
        double mn = 0.0, mx = 0.0;

        /* 24 bisection steps -> accuracy ~1e-8 */
        int bsteps = (K <= 15) ? 24 : 22;
        for (int b = 0; b < bsteps; b++) {
            double mid = 0.5 * (cur_lo + hi);
            int res = kl_test_gamma(&st, mid, 40000, 1e-9, nthreads, &mn, &mx);
            if (res == 1) cur_lo = mid;
            else if (res == -1) hi = mid;
            else {
                res = kl_test_gamma(&st, mid, 120000, 1e-10, nthreads, &mn, &mx);
                if (res == 1 || 0.5 * (mn + mx) > 1.0) cur_lo = mid;
                else hi = mid;
            }
        }
        /* Converge eigenvector tightly right at optimal gamma */
        double w4 = pow(2.0, -2.0 * cur_lo);
        double w34 = pow(0.75, cur_lo);
        double w32 = pow(1.5, cur_lo);
        for (int it = 0; it < 3000; it++) {
            kl_step_mt(&st, w4, w34, w32, nthreads, &mn, &mx);
            if (mx - mn < 1e-10 && it >= 50) break;
        }

        int64_t N = st.N, M = st.M;
        double zmin = 1e300, zmax = 0.0;
        int64_t i_min = 0, i_max = 0;
        for (int64_t i = 0; i < N; i++) {
            if (st.c[i] < zmin) { zmin = st.c[i]; i_min = i; }
            if (st.c[i] > zmax) { zmax = st.c[i]; i_max = i; }
        }

        uint8_t *jstar = (uint8_t *)malloc((size_t)M);
        if (!jstar) { fprintf(stderr, "OOM jstar\n"); exit(1); }

        double sum_min3 = 0.0, sum_mean3 = 0.0, max_fib = 0.0;
        int64_t cnt_j[3] = {0, 0, 0};
        int64_t tie_1e4 = 0, tie_1e2 = 0;
        int64_t low27_tbl[27][3];
        int64_t hi27_tbl[27][3];
        memset(low27_tbl, 0, sizeof(low27_tbl));
        memset(hi27_tbl, 0, sizeof(hi27_tbl));

        int64_t hi_div = (M >= 27) ? (M / 27) : 1;

        for (int64_t r = 0; r < M; r++) {
            double v[3] = { st.c[r], st.c[r + M], st.c[r + 2 * M] };
            int b = 0;
            if (v[1] < v[b]) b = 1;
            if (v[2] < v[b]) b = 2;
            jstar[r] = (uint8_t)b;
            cnt_j[b]++;

            /* second min and max */
            double mn1 = v[b];
            double mn2 = 1e300, mx1 = 0.0;
            for (int t = 0; t < 3; t++) {
                if (t != b && v[t] < mn2) mn2 = v[t];
                if (v[t] > mx1) mx1 = v[t];
            }
            if (mn2 / mn1 < 1.0 + 1e-4) tie_1e4++;
            if (mn2 / mn1 < 1.0 + 1e-2) tie_1e2++;
            if (mx1 / mn1 > max_fib) max_fib = mx1 / mn1;

            sum_min3 += mn1;
            sum_mean3 += (v[0] + v[1] + v[2]) / 3.0;

            low27_tbl[r % 27][b]++;
            hi27_tbl[(r / hi_div) % 27][b]++;
        }

        double parent_eq = 0.0;
        if (prev_j != NULL) {
            int64_t eq = 0;
            for (int64_t r = 0; r < M; r++) {
                if (jstar[r] == prev_j[r % prev_M]) eq++;
            }
            parent_eq = (double)eq / (double)M;
            free(prev_j);
        }

        int64_t low27_hit = 0, hi27_hit = 0;
        for (int b = 0; b < 27; b++) {
            int64_t lm = low27_tbl[b][0];
            if (low27_tbl[b][1] > lm) lm = low27_tbl[b][1];
            if (low27_tbl[b][2] > lm) lm = low27_tbl[b][2];
            low27_hit += lm;

            int64_t hm = hi27_tbl[b][0];
            if (hi27_tbl[b][1] > hm) hm = hi27_tbl[b][1];
            if (hi27_tbl[b][2] > hm) hm = hi27_tbl[b][2];
            hi27_hit += hm;
        }

        int64_t fib_nbr = 0, x4_nbr = 0;
        int64_t step_fib = (M >= 3) ? (M / 3) : 1;
        for (int64_t r = 0; r < M; r++) {
            if (M >= 3 && jstar[r] == jstar[(r + step_fib) % M]) fib_nbr++;
            if (jstar[r] == jstar[(4 * r + 2) % M]) x4_nbr++;
        }

        char b3min[32], b3max[32];
        fmt_base3(i_min, K - 1, b3min);
        fmt_base3(i_max, K - 1, b3max);

        clock_gettime(CLOCK_MONOTONIC, &ts1);
        double sec = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

        printf("%2d | %9lld | %.7f | %.6f | %7.2f | %.6f | %.4f | %.3f | %.3f | %.3f | %.5f | %.5f | %.4f | %.4f | %.4f | %.4f | %.4f | %s | %s | %.2f\n",
               K, (long long)N, cur_lo, 1.0 - cur_lo, zmax / zmin,
               sum_min3 / sum_mean3, max_fib,
               (double)cnt_j[0] / M, (double)cnt_j[1] / M, (double)cnt_j[2] / M,
               (double)tie_1e4 / M, (double)tie_1e2 / M,
               parent_eq, (double)low27_hit / M, (double)hi27_hit / M,
               (double)fib_nbr / M, (double)x4_nbr / M,
               b3min, b3max, sec);
        fflush(stdout);

        prev_j = jstar;
        prev_M = M;
        lo = cur_lo;
        prev = st;
        has_prev = 1;
    }

    if (prev_j) free(prev_j);
    if (has_prev) kl_free(&prev);
    return 0;
}
