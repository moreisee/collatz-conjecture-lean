/*
 * Exact multi-threaded 3-adic Transfer Operator L_2^n 1, Cesaro F_L, and
 * Laplace Negative Association (H1/H2) Probe through n = 16 (3^16 = 43,046,721 cylinders).
 *
 * Implements the exact operator from research/novel_descent_techniques.md §§3.1-3.5:
 *   Omega = 2 + 3*Z_3, state i in [0, 3^n) represents x = 3*i + 2 (mod 3^(n+1)).
 *   X_0[0] = 1.0
 *   For n -> n+1 (I in [0, 3^(n+1)), M = 3^n):
 *     I = 3*q + 0 (x == 2 mod 9, D1): X_{n+1}[I] = 0.25 * X_n[(12*q + 2) % M] + 0.75 * X_n[(4*q) % M]
 *     I = 3*q + 1 (x == 5 mod 9, D2): X_{n+1}[I] = 0.25 * X_n[(12*q + 6) % M]
 *     I = 3*q + 2 (x == 8 mod 9, D3): X_{n+1}[I] = 0.25 * X_n[(12*q + 10) % M] + 1.50 * X_n[(2*q + 1) % M]
 *
 *   Cesaro sum F_L (locally constant mod 3^L, 3^(L-1) states):
 *     F_1[0] = 1.0,  F_{L+1} = 1 + L_2 F_L  (so F_{n+1}[I] = 1.0 + (L_2 F_n)[I]!).
 *
 * At each step n = 1..N_max:
 *   1. Exact min(X_n), max(X_n), argmin(X_n), min(F_{n+1}), argmin(F_{n+1}),
 *      E[X_n^(3/2)], E[X_n^2], E[X_n^(-s)] for s in {1, 2, 5, 10, 20}.
 *   2. Exact (H1) Phi_n^(R)(t) and (H2) Laplace ratios R_D1(n, t), R_D3(n, t)
 *      across t in {0.5, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048},
 *      using log-sum-exp so ZERO underflow even at t = 2048!
 *   3. Exact extreme-value gaps:
 *      Delta_D1(n) = min_{D1} X_{n+1} - (0.25 * min_{D3} X_n + 0.75 * min_{Om} X_n)
 *      Delta_D3(n) = min_{D3} X_{n+1} - (0.25 * min_{D2} X_n + 1.50 * min_{Om} X_n)
 *   4. Exact mod-27 (and mod-81) decomposition of R_D1(n, t) and R_D3(n, t):
 *      - R_indep27 (pure finite mod-27 mixture assuming conditional independence within each mod-27 fiber)
 *      - R_within27[0..2] (exact residual correlation inside each mod-27 fiber q % 3 = 0, 1, 2!)
 *      - R_indep81 (mod-81 conditional independence mixture)
 *
 * Compile: gcc -O3 -march=native -pthread experiments/laplace_na.c -lm -o experiments/laplace_na
 * Run:     ./experiments/laplace_na 16 12
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

#define NT 13
static const double TVALS[NT] = {0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 128.0, 256.0, 512.0, 1024.0, 2048.0};

/* Log-sum-exp accumulator */
typedef struct {
    double m;   /* max exponent */
    double s;   /* sum of exp(v - m) */
} LSE;

static inline void lse_init(LSE *a) { a->m = -1e300; a->s = 0.0; }
static inline void lse_add(LSE *a, double v) {
    if (a->s == 0.0) { a->m = v; a->s = 1.0; return; }
    if (v <= a->m) {
        a->s += exp(v - a->m);
    } else {
        a->s = a->s * exp(a->m - v) + 1.0;
        a->m = v;
    }
}
static inline void lse_merge(LSE *dst, const LSE *src) {
    if (src->s == 0.0) return;
    if (dst->s == 0.0) { *dst = *src; return; }
    if (src->m <= dst->m) {
        dst->s += src->s * exp(src->m - dst->m);
    } else {
        dst->s = dst->s * exp(dst->m - src->m) + src->s;
        dst->m = src->m;
    }
}
static inline double lse_logmean(const LSE *a, double count) {
    return a->m + log(a->s) - log(count);
}

typedef struct {
    int n;
    int64_t M;         /* 3^n = size of X_n */
    int64_t q_lo, q_hi;
    const double *Xn;
    const double *Fn;
    double *Xnext;
    double *Fnext;

    /* Per-thread stats on X_{n+1} and F_{n+1} */
    double min_Xnext_D1, min_Xnext_D2, min_Xnext_D3;
    double min_Xnext, max_Xnext;
    int64_t argmin_Xnext;
    double min_Fnext, max_Fnext;
    int64_t argmin_Fnext;

    /* Per-thread stats on X_n (computed over I = q in [q_lo, q_hi)) */
    double sum_X15, sum_X2;
    double sum_Xm1, sum_Xm2, sum_Xm5, sum_Xm10, sum_Xm20;
    double min_Xn_Om, min_Xn_D1, min_Xn_D2, min_Xn_D3;

    /* Exact LSEs for (H1) and (H2) at step n (over q in [0, M)) */
    /* Marginals of X_n: Om, D1, D2, D3 */
    LSE phi_Om[NT], phi_D1[NT], phi_D2[NT], phi_D3[NT];
    /* Marginals at scaled t: Phi_n^(D3)(t/4), Phi_n(3t/4), Phi_n^(D2)(t/4), Phi_n(3t/2) */
    LSE d1_m1[NT], d1_m2[NT], d1_joint[NT];
    LSE d3_m1[NT], d3_m2[NT], d3_joint[NT];
    /* Mod-27 fiber decomposition (a = q % 3 in {0, 1, 2}) */
    LSE d1_f_m1[3][NT], d1_f_m2[3][NT], d1_f_joint[3][NT];
    LSE d3_f_m1[3][NT], d3_f_m2[3][NT], d3_f_joint[3][NT];
    /* Mod-81 fiber decomposition (a = q % 9 in {0..8}) for selected t indices */
    LSE d1_f81_m1[9][NT], d1_f81_m2[9][NT], d1_f81_joint[9][NT];
    LSE d3_f81_m1[9][NT], d3_f81_m2[9][NT], d3_f81_joint[9][NT];
} StepWorker;

static void *run_step_worker(void *arg) {
    StepWorker *w = (StepWorker *)arg;
    const double *Xn = w->Xn;
    const double *Fn = w->Fn;
    double *Xnext = w->Xnext;
    double *Fnext = w->Fnext;
    int64_t M = w->M;

    w->min_Xnext_D1 = 1e300; w->min_Xnext_D2 = 1e300; w->min_Xnext_D3 = 1e300;
    w->min_Xnext = 1e300; w->max_Xnext = 0.0; w->argmin_Xnext = w->q_lo * 3;
    w->min_Fnext = 1e300; w->max_Fnext = 0.0; w->argmin_Fnext = w->q_lo * 3;
    w->sum_X15 = 0.0; w->sum_X2 = 0.0;
    w->sum_Xm1 = 0.0; w->sum_Xm2 = 0.0; w->sum_Xm5 = 0.0; w->sum_Xm10 = 0.0; w->sum_Xm20 = 0.0;
    w->min_Xn_Om = 1e300; w->min_Xn_D1 = 1e300; w->min_Xn_D2 = 1e300; w->min_Xn_D3 = 1e300;

    for (int ti = 0; ti < NT; ti++) {
        lse_init(&w->phi_Om[ti]); lse_init(&w->phi_D1[ti]); lse_init(&w->phi_D2[ti]); lse_init(&w->phi_D3[ti]);
        lse_init(&w->d1_m1[ti]); lse_init(&w->d1_m2[ti]); lse_init(&w->d1_joint[ti]);
        lse_init(&w->d3_m1[ti]); lse_init(&w->d3_m2[ti]); lse_init(&w->d3_joint[ti]);
        for (int a = 0; a < 3; a++) {
            lse_init(&w->d1_f_m1[a][ti]); lse_init(&w->d1_f_m2[a][ti]); lse_init(&w->d1_f_joint[a][ti]);
            lse_init(&w->d3_f_m1[a][ti]); lse_init(&w->d3_f_m2[a][ti]); lse_init(&w->d3_f_joint[a][ti]);
        }
        for (int a = 0; a < 9; a++) {
            lse_init(&w->d1_f81_m1[a][ti]); lse_init(&w->d1_f81_m2[a][ti]); lse_init(&w->d1_f81_joint[a][ti]);
            lse_init(&w->d3_f81_m1[a][ti]); lse_init(&w->d3_f81_m2[a][ti]); lse_init(&w->d3_f81_joint[a][ti]);
        }
    }

    int64_t q0 = w->q_lo;
    int64_t i4_0 = (12 * q0 + 2) % M;
    int64_t i4_1 = (12 * q0 + 6) % M;
    int64_t i4_2 = (12 * q0 + 10) % M;
    int64_t i1   = (4 * q0) % M;
    int64_t i2   = (2 * q0 + 1) % M;

    for (int64_t q = q0; q < w->q_hi; q++) {
        /* Stats on X_n[q] */
        double xq = Xn[q];
        w->sum_X15 += xq * sqrt(xq);
        w->sum_X2  += xq * xq;
        double inv = 1.0 / xq;
        double inv2 = inv * inv;
        double inv5 = inv2 * inv2 * inv;
        double inv10 = inv5 * inv5;
        w->sum_Xm1  += inv;
        w->sum_Xm2  += inv2;
        w->sum_Xm5  += inv5;
        w->sum_Xm10 += inv10;
        w->sum_Xm20 += inv10 * inv10;

        if (xq < w->min_Xn_Om) w->min_Xn_Om = xq;
        int qm3 = (int)(q % 3);
        int qm9 = (int)(q % 9);
        if (qm3 == 0) { if (xq < w->min_Xn_D1) w->min_Xn_D1 = xq; }
        else if (qm3 == 1) { if (xq < w->min_Xn_D2) w->min_Xn_D2 = xq; }
        else { if (xq < w->min_Xn_D3) w->min_Xn_D3 = xq; }

        /* Lookup child values for X_{n+1} and F_{n+1} */
        double x_40 = Xn[i4_0], x_1 = Xn[i1];
        double x_41 = Xn[i4_1];
        double x_42 = Xn[i4_2], x_2 = Xn[i2];

        double v0 = 0.25 * x_40 + 0.75 * x_1;
        double v1 = 0.25 * x_41;
        double v2 = 0.25 * x_42 + 1.50 * x_2;

        double f0 = 1.0 + 0.25 * Fn[i4_0] + 0.75 * Fn[i1];
        double f1 = 1.0 + 0.25 * Fn[i4_1];
        double f2 = 1.0 + 0.25 * Fn[i4_2] + 1.50 * Fn[i2];

        int64_t I0 = 3 * q;
        Xnext[I0] = v0; Xnext[I0 + 1] = v1; Xnext[I0 + 2] = v2;
        Fnext[I0] = f0; Fnext[I0 + 1] = f1; Fnext[I0 + 2] = f2;

        if (v0 < w->min_Xnext_D1) w->min_Xnext_D1 = v0;
        if (v1 < w->min_Xnext_D2) w->min_Xnext_D2 = v1;
        if (v2 < w->min_Xnext_D3) w->min_Xnext_D3 = v2;

        if (v0 < w->min_Xnext) { w->min_Xnext = v0; w->argmin_Xnext = I0; }
        if (v1 < w->min_Xnext) { w->min_Xnext = v1; w->argmin_Xnext = I0 + 1; }
        if (v2 < w->min_Xnext) { w->min_Xnext = v2; w->argmin_Xnext = I0 + 2; }
        if (v0 > w->max_Xnext) w->max_Xnext = v0;
        if (v1 > w->max_Xnext) w->max_Xnext = v1;
        if (v2 > w->max_Xnext) w->max_Xnext = v2;

        if (f0 < w->min_Fnext) { w->min_Fnext = f0; w->argmin_Fnext = I0; }
        if (f1 < w->min_Fnext) { w->min_Fnext = f1; w->argmin_Fnext = I0 + 1; }
        if (f2 < w->min_Fnext) { w->min_Fnext = f2; w->argmin_Fnext = I0 + 2; }
        if (f0 > w->max_Fnext) w->max_Fnext = f0;
        if (f1 > w->max_Fnext) w->max_Fnext = f1;
        if (f2 > w->max_Fnext) w->max_Fnext = f2;

        /* Accumulate Laplace LSEs across all NT values of t */
        for (int ti = 0; ti < NT; ti++) {
            double t = TVALS[ti];
            double e_xq = -t * xq;
            lse_add(&w->phi_Om[ti], e_xq);
            if (qm3 == 0) lse_add(&w->phi_D1[ti], e_xq);
            else if (qm3 == 1) lse_add(&w->phi_D2[ti], e_xq);
            else lse_add(&w->phi_D3[ti], e_xq);

            /* D1 pair: (-t/4 * x_40, -3t/4 * x_1) */
            double a1 = -0.25 * t * x_40;
            double b1 = -0.75 * t * x_1;
            double j1 = a1 + b1;
            lse_add(&w->d1_m1[ti], a1);
            lse_add(&w->d1_m2[ti], b1);
            lse_add(&w->d1_joint[ti], j1);
            lse_add(&w->d1_f_m1[qm3][ti], a1);
            lse_add(&w->d1_f_m2[qm3][ti], b1);
            lse_add(&w->d1_f_joint[qm3][ti], j1);
            lse_add(&w->d1_f81_m1[qm9][ti], a1);
            lse_add(&w->d1_f81_m2[qm9][ti], b1);
            lse_add(&w->d1_f81_joint[qm9][ti], j1);

            /* D3 pair: (-t/4 * x_42, -3t/2 * x_2) */
            double a3 = -0.25 * t * x_42;
            double b3 = -1.50 * t * x_2;
            double j3 = a3 + b3;
            lse_add(&w->d3_m1[ti], a3);
            lse_add(&w->d3_m2[ti], b3);
            lse_add(&w->d3_joint[ti], j3);
            lse_add(&w->d3_f_m1[qm3][ti], a3);
            lse_add(&w->d3_f_m2[qm3][ti], b3);
            lse_add(&w->d3_f_joint[qm3][ti], j3);
            lse_add(&w->d3_f81_m1[qm9][ti], a3);
            lse_add(&w->d3_f81_m2[qm9][ti], b3);
            lse_add(&w->d3_f81_joint[qm9][ti], j3);
        }

        i4_0 += 12; while (i4_0 >= M) i4_0 -= M;
        i4_1 += 12; while (i4_1 >= M) i4_1 -= M;
        i4_2 += 12; while (i4_2 >= M) i4_2 -= M;
        i1 += 4;    while (i1 >= M) i1 -= M;
        i2 += 2;    while (i2 >= M) i2 -= M;
    }
    return NULL;
}

static void fmt_b3(int64_t x, int digits, char *buf) {
    for (int d = digits - 1; d >= 0; d--) {
        buf[d] = (char)('0' + (x % 3));
        x /= 3;
    }
    buf[digits] = '\0';
}

int main(int argc, char **argv) {
    int N_max = (argc >= 2) ? atoi(argv[1]) : 15;
    int nthreads = (argc >= 3) ? atoi(argv[2]) : 12;
    if (nthreads > 32) nthreads = 32;

    double *Xn = (double *)malloc(sizeof(double));
    double *Fn = (double *)malloc(sizeof(double));
    Xn[0] = 1.0;
    Fn[0] = 1.0;
    int64_t M = 1;

    printf("# LAPLACE_NA_PROBE N_max=%d threads=%d\n", N_max, nthreads);
    fflush(stdout);

    for (int n = 0; n < N_max; n++) {
        struct timespec ts0, ts1;
        clock_gettime(CLOCK_MONOTONIC, &ts0);

        int64_t Nnext = 3 * M;
        double *Xnext = (double *)malloc((size_t)Nnext * sizeof(double));
        double *Fnext = (double *)malloc((size_t)Nnext * sizeof(double));
        if (!Xnext || !Fnext) { fprintf(stderr, "OOM at n=%d\n", n); exit(1); }

        int nt = (M < 4096) ? 1 : nthreads;
        pthread_t th[32];
        StepWorker ws[32];

        for (int t = 0; t < nt; t++) {
            ws[t].n = n;
            ws[t].M = M;
            ws[t].q_lo = (M * t) / nt;
            ws[t].q_hi = (M * (t + 1)) / nt;
            ws[t].Xn = Xn;
            ws[t].Fn = Fn;
            ws[t].Xnext = Xnext;
            ws[t].Fnext = Fnext;
            if (nt > 1) pthread_create(&th[t], NULL, run_step_worker, &ws[t]);
            else run_step_worker(&ws[t]);
        }
        if (nt > 1) {
            for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
        }

        /* Reduce across threads */
        StepWorker tot = ws[0];
        for (int t = 1; t < nt; t++) {
            if (ws[t].min_Xnext_D1 < tot.min_Xnext_D1) tot.min_Xnext_D1 = ws[t].min_Xnext_D1;
            if (ws[t].min_Xnext_D2 < tot.min_Xnext_D2) tot.min_Xnext_D2 = ws[t].min_Xnext_D2;
            if (ws[t].min_Xnext_D3 < tot.min_Xnext_D3) tot.min_Xnext_D3 = ws[t].min_Xnext_D3;
            if (ws[t].min_Xnext < tot.min_Xnext) { tot.min_Xnext = ws[t].min_Xnext; tot.argmin_Xnext = ws[t].argmin_Xnext; }
            if (ws[t].max_Xnext > tot.max_Xnext) tot.max_Xnext = ws[t].max_Xnext;
            if (ws[t].min_Fnext < tot.min_Fnext) { tot.min_Fnext = ws[t].min_Fnext; tot.argmin_Fnext = ws[t].argmin_Fnext; }
            if (ws[t].max_Fnext > tot.max_Fnext) tot.max_Fnext = ws[t].max_Fnext;

            tot.sum_X15 += ws[t].sum_X15; tot.sum_X2 += ws[t].sum_X2;
            tot.sum_Xm1 += ws[t].sum_Xm1; tot.sum_Xm2 += ws[t].sum_Xm2;
            tot.sum_Xm5 += ws[t].sum_Xm5; tot.sum_Xm10 += ws[t].sum_Xm10; tot.sum_Xm20 += ws[t].sum_Xm20;
            if (ws[t].min_Xn_Om < tot.min_Xn_Om) tot.min_Xn_Om = ws[t].min_Xn_Om;
            if (ws[t].min_Xn_D1 < tot.min_Xn_D1) tot.min_Xn_D1 = ws[t].min_Xn_D1;
            if (ws[t].min_Xn_D2 < tot.min_Xn_D2) tot.min_Xn_D2 = ws[t].min_Xn_D2;
            if (ws[t].min_Xn_D3 < tot.min_Xn_D3) tot.min_Xn_D3 = ws[t].min_Xn_D3;

            for (int ti = 0; ti < NT; ti++) {
                lse_merge(&tot.phi_Om[ti], &ws[t].phi_Om[ti]);
                lse_merge(&tot.phi_D1[ti], &ws[t].phi_D1[ti]);
                lse_merge(&tot.phi_D2[ti], &ws[t].phi_D2[ti]);
                lse_merge(&tot.phi_D3[ti], &ws[t].phi_D3[ti]);
                lse_merge(&tot.d1_m1[ti], &ws[t].d1_m1[ti]);
                lse_merge(&tot.d1_m2[ti], &ws[t].d1_m2[ti]);
                lse_merge(&tot.d1_joint[ti], &ws[t].d1_joint[ti]);
                lse_merge(&tot.d3_m1[ti], &ws[t].d3_m1[ti]);
                lse_merge(&tot.d3_m2[ti], &ws[t].d3_m2[ti]);
                lse_merge(&tot.d3_joint[ti], &ws[t].d3_joint[ti]);
                for (int a = 0; a < 3; a++) {
                    lse_merge(&tot.d1_f_m1[a][ti], &ws[t].d1_f_m1[a][ti]);
                    lse_merge(&tot.d1_f_m2[a][ti], &ws[t].d1_f_m2[a][ti]);
                    lse_merge(&tot.d1_f_joint[a][ti], &ws[t].d1_f_joint[a][ti]);
                    lse_merge(&tot.d3_f_m1[a][ti], &ws[t].d3_f_m1[a][ti]);
                    lse_merge(&tot.d3_f_m2[a][ti], &ws[t].d3_f_m2[a][ti]);
                    lse_merge(&tot.d3_f_joint[a][ti], &ws[t].d3_f_joint[a][ti]);
                }
                for (int a = 0; a < 9; a++) {
                    lse_merge(&tot.d1_f81_m1[a][ti], &ws[t].d1_f81_m1[a][ti]);
                    lse_merge(&tot.d1_f81_m2[a][ti], &ws[t].d1_f81_m2[a][ti]);
                    lse_merge(&tot.d1_f81_joint[a][ti], &ws[t].d1_f81_joint[a][ti]);
                    lse_merge(&tot.d3_f81_m1[a][ti], &ws[t].d3_f81_m1[a][ti]);
                    lse_merge(&tot.d3_f81_m2[a][ti], &ws[t].d3_f81_m2[a][ti]);
                    lse_merge(&tot.d3_f81_joint[a][ti], &ws[t].d3_f81_joint[a][ti]);
                }
            }
        }

        clock_gettime(CLOCK_MONOTONIC, &ts1);
        double sec = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

        char b3x[32], b3f[32];
        fmt_b3(tot.argmin_Xnext, n + 1, b3x);
        fmt_b3(tot.argmin_Fnext, n + 1, b3f);

        /* Print SUMMARY line for step n (note: X_{n+1} has 3^(n+1) states, F_{L} has L = n + 2!) */
        double delta_d1 = (n >= 1) ? (tot.min_Xnext_D1 - (0.25 * tot.min_Xn_D3 + 0.75 * tot.min_Xn_Om)) : 0.0;
        double delta_d3 = (n >= 1) ? (tot.min_Xnext_D3 - (0.25 * tot.min_Xn_D2 + 1.50 * tot.min_Xn_Om)) : 0.0;

        printf("MOMENT n=%d M=%lld EX15=%.6f EX2=%.6f EXm1=%.6f EXm2=%.6f EXm5=%.4e EXm10=%.4e EXm20=%.4e "
               "minXnext=%.8f maxXnext=%.4f argminX=%s minFnext=%.6f argminF=%s dD1=%.8f dD3=%.8f sec=%.2f\n",
               n, (long long)M,
               tot.sum_X15 / M, tot.sum_X2 / M,
               tot.sum_Xm1 / M, tot.sum_Xm2 / M, tot.sum_Xm5 / M, tot.sum_Xm10 / M, tot.sum_Xm20 / M,
               tot.min_Xnext, tot.max_Xnext, b3x,
               tot.min_Fnext, b3f,
               delta_d1, delta_d3, sec);

        /* Print Laplace NA ratios for n >= 1 (where D1/D2/D3 are all populated) */
        if (n >= 1) {
            double cntM = (double)M;
            double cnt3 = (double)(M / 3);
            double cnt9 = (double)(M / 9);
            for (int ti = 0; ti < NT; ti++) {
                double t = TVALS[ti];
                double lm_d1_j = lse_logmean(&tot.d1_joint[ti], cntM);
                double lm_d1_1 = lse_logmean(&tot.d1_m1[ti], cntM);
                double lm_d1_2 = lse_logmean(&tot.d1_m2[ti], cntM);
                double logR_d1 = lm_d1_j - (lm_d1_1 + lm_d1_2);

                double lm_d3_j = lse_logmean(&tot.d3_joint[ti], cntM);
                double lm_d3_1 = lse_logmean(&tot.d3_m1[ti], cntM);
                double lm_d3_2 = lse_logmean(&tot.d3_m2[ti], cntM);
                double logR_d3 = lm_d3_j - (lm_d3_1 + lm_d3_2);

                /* H1 values: Phi_n^(Om, D1, D2, D3)(t) */
                double pOm = exp(lse_logmean(&tot.phi_Om[ti], cntM));
                double pD1 = exp(lse_logmean(&tot.phi_D1[ti], cnt3));
                double pD2 = exp(lse_logmean(&tot.phi_D2[ti], cnt3));
                double pD3 = exp(lse_logmean(&tot.phi_D3[ti], cnt3));

                /* Mod-27 decomposition: R_indep27 and R_within27[0..2] */
                double r_d1_in27 = 0.0, r_d3_in27 = 0.0;
                double w_d1[3] = {1.0, 1.0, 1.0}, w_d3[3] = {1.0, 1.0, 1.0};
                if (M >= 3) {
                    LSE mix1, mix3;
                    lse_init(&mix1); lse_init(&mix3);
                    for (int a = 0; a < 3; a++) {
                        double f1_1 = lse_logmean(&tot.d1_f_m1[a][ti], cnt3);
                        double f1_2 = lse_logmean(&tot.d1_f_m2[a][ti], cnt3);
                        double f1_j = lse_logmean(&tot.d1_f_joint[a][ti], cnt3);
                        w_d1[a] = exp(f1_j - (f1_1 + f1_2));
                        lse_add(&mix1, f1_1 + f1_2);

                        double f3_1 = lse_logmean(&tot.d3_f_m1[a][ti], cnt3);
                        double f3_2 = lse_logmean(&tot.d3_f_m2[a][ti], cnt3);
                        double f3_j = lse_logmean(&tot.d3_f_joint[a][ti], cnt3);
                        w_d3[a] = exp(f3_j - (f3_1 + f3_2));
                        lse_add(&mix3, f3_1 + f3_2);
                    }
                    r_d1_in27 = exp(lse_logmean(&mix1, 3.0) - (lm_d1_1 + lm_d1_2));
                    r_d3_in27 = exp(lse_logmean(&mix3, 3.0) - (lm_d3_1 + lm_d3_2));
                }

                /* Mod-81 conditional independence mixture */
                double r_d1_in81 = 0.0, r_d3_in81 = 0.0;
                double max_w81_d1 = 0.0, max_w81_d3 = 0.0;
                if (M >= 9) {
                    LSE mix1, mix3;
                    lse_init(&mix1); lse_init(&mix3);
                    for (int a = 0; a < 9; a++) {
                        double f1_1 = lse_logmean(&tot.d1_f81_m1[a][ti], cnt9);
                        double f1_2 = lse_logmean(&tot.d1_f81_m2[a][ti], cnt9);
                        double f1_j = lse_logmean(&tot.d1_f81_joint[a][ti], cnt9);
                        double ww1 = exp(f1_j - (f1_1 + f1_2));
                        if (ww1 > max_w81_d1) max_w81_d1 = ww1;
                        lse_add(&mix1, f1_1 + f1_2);

                        double f3_1 = lse_logmean(&tot.d3_f81_m1[a][ti], cnt9);
                        double f3_2 = lse_logmean(&tot.d3_f81_m2[a][ti], cnt9);
                        double f3_j = lse_logmean(&tot.d3_f81_joint[a][ti], cnt9);
                        double ww3 = exp(f3_j - (f3_1 + f3_2));
                        if (ww3 > max_w81_d3) max_w81_d3 = ww3;
                        lse_add(&mix3, f3_1 + f3_2);
                    }
                    r_d1_in81 = exp(lse_logmean(&mix1, 9.0) - (lm_d1_1 + lm_d1_2));
                    r_d3_in81 = exp(lse_logmean(&mix3, 9.0) - (lm_d3_1 + lm_d3_2));
                }

                printf("LAPLACE n=%d t=%.1f logRd1=%.6e Rd1=%.6e logRd3=%.6e Rd3=%.6e "
                       "pOm=%.5e pD1=%.5e pD2=%.5e pD3=%.5e "
                       "in27_d1=%.5e w27_d1=%.4f,%.4f,%.4f in27_d3=%.5e w27_d3=%.4f,%.4f,%.4f "
                       "in81_d1=%.5e maxw81_d1=%.4f in81_d3=%.5e maxw81_d3=%.4f\n",
                       n, t, logR_d1, exp(logR_d1), logR_d3, exp(logR_d3),
                       pOm, pD1, pD2, pD3,
                       r_d1_in27, w_d1[0], w_d1[1], w_d1[2],
                       r_d3_in27, w_d3[0], w_d3[1], w_d3[2],
                       r_d1_in81, max_w81_d1, r_d3_in81, max_w81_d3);
            }
        }
        fflush(stdout);

        free(Xn); free(Fn);
        Xn = Xnext; Fn = Fnext;
        M = Nnext;
    }

    free(Xn); free(Fn);
    return 0;
}
