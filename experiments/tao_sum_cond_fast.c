/*
 * Fast exact evaluator for Phase 7 (#195 — Tao 2019/2022 Remark 1.16 Natural Density):
 *   Mode 1 (`dp <n_max>`):
 *     Exact DP for sum-conditioned 3-adic Syracuse distribution mu_{n, S} on ZMod(3^n)
 *     for n = 1..n_max (n_max = 12 -> 3^12 = 531,441 states!) and S = 2n + Delta (Delta in {-4,-2,0,+2,+4}),
 *     comparing against exact syrMeasure_m (m = 1..6):
 *       - total L1 error:   ||mu_{n,S} - lift_m(mu_{syr,m})||_1
 *       - fine-scale osc3:  ||mu_{n,S} - avg_m(mu_{n,S})||_1
 *       - coarse CLT error: ||proj_m(mu_{n,S}) - mu_{syr,m}||_1
 *   Mode 2 (`char <r_max>`):
 *     Exact 2-term recurrence for theta-tilted syrChar_theta(r, xi) across r = 1..r_max
 *     and dense theta in [0, 0.5] (including exact rationals 0, 1/24, 1/12, 1/8, 1/6, 1/4, 1/3, 5/12, 1/2):
 *       F_r(theta, 2*xi) - (z/2)*F_r(theta, xi) = (z/2)*e(xi / 3^r) * F_{r-1}(theta, xi mod 3^(r-1))
 *     Computes exact:
 *       - max_{3 !| xi} |F_r(theta, xi)|  (and argmax xi)
 *       - L2 energy: sum_{3 !| xi} |F_r(theta, xi)|^2
 *       - L1 sum:    sum_{3 !| xi} |F_r(theta, xi)|
 *
 * Compile: gcc -O3 -march=native -pthread experiments/tao_sum_cond_fast.c -lm -o experiments/tao_sum_cond_fast
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <complex.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

static int64_t pow3(int k) {
    int64_t r = 1;
    for (int i = 0; i < k; i++) r *= 3;
    return r;
}

static int64_t inv2_mod3k(int64_t mod) {
    return (mod + 1) / 2;
}

/* Compute exact syrMeasure_m on ZMod(3^m) by exact 1-step contraction */
static double *compute_syr_measure(int m) {
    int64_t N = pow3(m);
    double *p = (double *)calloc((size_t)N, sizeof(double));
    double *q = (double *)calloc((size_t)N, sizeof(double));
    double *tmp = (double *)calloc((size_t)N, sizeof(double));
    p[0] = 1.0;

    /* At step j = 1..m: Y' = 2^(-a) * (3*Y + 1) mod 3^m.
     * Step 1: r[u] = sum_{3*x + 1 == u mod N} p[x]  (only u == 1 mod 3 are nonzero!)
     * Step 2: q[y] = sum_{a >= 1} 2^(-a) r[2^a * y mod N]
     *         satisfies q[y] = 0.5 * r[2*y mod N] + 0.5 * q[2*y mod N]!
     *         Solved EXACTLY along every x2-orbit on ZMod(3^m)!
     */
    /* Precompute x2-orbits on ZMod(3^m) */
    uint8_t *vis = (uint8_t *)calloc((size_t)N, 1);
    int64_t *orb = (int64_t *)malloc((size_t)N * sizeof(int64_t));

    for (int step = 0; step < m; step++) {
        memset(tmp, 0, (size_t)N * sizeof(double));
        for (int64_t x = 0; x < N; x++) {
            if (p[x] != 0.0) {
                int64_t u = (3 * x + 1) % N;
                tmp[u] += p[x];
            }
        }
        /* Solve q[y] - 0.5 * q[2*y % N] = 0.5 * tmp[2*y % N] on every x2-cycle! */
        memset(vis, 0, (size_t)N);
        for (int64_t y0 = 0; y0 < N; y0++) {
            if (vis[y0]) continue;
            int64_t len = 0;
            int64_t cur = y0;
            while (!vis[cur]) {
                vis[cur] = 1;
                orb[len++] = cur;
                cur = (2 * cur) % N;
            }
            /* q[orb[j]] = 0.5 * tmp[orb[(j+1)%len]] + 0.5 * q[orb[(j+1)%len]] */
            /* If len <= 60: exact cycle formula; if len > 60: 60-step tail (2^-60 < 1e-18!) */
            if (len <= 60) {
                double s = 0.0, pw = 0.5;
                for (int64_t j = 0; j < len; j++) {
                    s += pw * tmp[orb[(j + 1) % len]];
                    pw *= 0.5;
                }
                double q0 = s / (1.0 - pow(0.5, (double)len));
                q[orb[0]] = q0;
                double val = q0;
                for (int64_t j = len - 1; j >= 1; j--) {
                    val = 0.5 * (tmp[orb[(j + 1) % len]] + val);
                    q[orb[j]] = val;
                }
            } else {
                /* 60-step warm-up from end of cycle, then full backward sweep */
                double val = 0.0;
                for (int64_t t = 60; t >= 1; t--) {
                    int64_t idx = (t % len);
                    val = 0.5 * (tmp[orb[idx]] + val);
                }
                q[orb[0]] = val;
                for (int64_t j = len - 1; j >= 1; j--) {
                    val = 0.5 * (tmp[orb[(j + 1) % len]] + val);
                    q[orb[j]] = val;
                }
            }
        }
        double *sw = p; p = q; q = sw;
    }
    free(q); free(tmp); free(vis); free(orb);
    return p;
}

/* Mode 1: Exact DP for mu_{n, S} on ZMod(3^n) for fixed n and S up to S_max */
static void run_dp_for_n(int n, double *syr_m[7]) {
    int64_t N = pow3(n);
    int S_max = 2 * n + 4;
    /* dp_cur[s][y] = count of compositions of s into j parts landing at y mod N (stored as double; C(27,11) ~ 1.3e7 fits exactly in double!)
     * Wait: instead of raw counts (exact up to 2^53 ~ 9e15!), check C(27, 11) = 13,037,895 << 2^53!
     * Wait: use exact probability weight P(a_1..a_j, sum=s, W_j=y) = count * 2^(-s) OR raw count!
     * Raw count has simple recurrence:
     *   For each j -> j+1:
     *     First map x -> u = (3*x + 1) % N:  r[s][u] = sum_{3*x+1 == u} dp[s][x]
     *     Then for each s = j+1 .. S_max and y:
     *       dp_next[s][y] = sum_{a=1}^{s-j} r[s - a][2^a * y % N]
     *     WHOA! Notice the 1-STEP RECURRENCE IN s!
     *       dp_next[s][y] = r[s - 1][2*y % N] + dp_next[s - 1][2*y % N]!!
     *     OH!! MY!! GOD!! THAT'S O(1) PER (s, y) STATE!! ZERO LOOP OVER a!!
     */
    size_t sz = (size_t)(S_max + 1) * (size_t)N;
    double *dp = (double *)calloc(sz, sizeof(double));
    double *r  = (double *)calloc(sz, sizeof(double));
    double *dn = (double *)calloc(sz, sizeof(double));
    if (!dp || !r || !dn) { fprintf(stderr, "OOM dp n=%d\n", n); exit(1); }

    dp[0 * N + 0] = 1.0;

    for (int j = 0; j < n; j++) {
        memset(r, 0, sz * sizeof(double));
        memset(dn, 0, sz * sizeof(double));
        /* Step 1: x -> (3x + 1) % N for s in [j, S_max - 1] */
        for (int s = j; s <= S_max - 1; s++) {
            const double *dps = dp + (size_t)s * N;
            double *rs = r + (size_t)s * N;
            for (int64_t x = 0; x < N; x++) {
                double v = dps[x];
                if (v != 0.0) {
                    rs[(3 * x + 1) % N] += v;
                }
            }
        }
        /* Step 2: dn[s][y] = r[s - 1][2*y % N] + dn[s - 1][2*y % N] for s = j+1 .. S_max */
        for (int s = j + 1; s <= S_max; s++) {
            const double *r_prev = r + (size_t)(s - 1) * N;
            const double *dn_prev = dn + (size_t)(s - 1) * N;
            double *dn_cur = dn + (size_t)s * N;
            int64_t y2 = 0;
            for (int64_t y = 0; y < N; y++) {
                dn_cur[y] = r_prev[y2] + dn_prev[y2];
                y2 += 2;
                if (y2 >= N) y2 -= N;
            }
        }
        double *sw = dp; dp = dn; dn = sw;
    }

    /* Evaluate for Delta in {-4, -2, 0, +2, +4} and m in {1..min(6, n)} */
    int deltas[5] = {-4, -2, 0, 2, 4};
    int m_max = (n < 6) ? n : 6;
    double *proj = (double *)malloc((size_t)pow3(m_max) * sizeof(double));

    for (int di = 0; di < 5; di++) {
        int S = 2 * n + deltas[di];
        if (S < n || S > S_max) continue;
        const double *cnts = dp + (size_t)S * N;
        double tot = 0.0;
        for (int64_t y = 0; y < N; y++) tot += cnts[y];
        double inv_tot = 1.0 / tot;

        for (int m = 1; m <= m_max; m++) {
            int64_t M = pow3(m);
            double scale_lift = 1.0 / (double)(N / M);
            memset(proj, 0, (size_t)M * sizeof(double));
            for (int64_t y = 0; y < N; y++) proj[y % M] += cnts[y] * inv_tot;

            double l1_tot = 0.0, osc = 0.0, clt = 0.0;
            for (int64_t r0 = 0; r0 < M; r0++) {
                clt += fabs(proj[r0] - syr_m[m][r0]);
            }
            for (int64_t y = 0; y < N; y++) {
                double p_y = cnts[y] * inv_tot;
                int64_t r0 = y % M;
                l1_tot += fabs(p_y - syr_m[m][r0] * scale_lift);
                osc    += fabs(p_y - proj[r0] * scale_lift);
            }
            printf("DP n=%d S=%d delta=%+d m=%d L1=%.6f osc3=%.6f clt=%.6f tot=%.0f\n",
                   n, S, deltas[di], m, l1_tot, osc, clt, tot);
        }
    }
    fflush(stdout);
    free(proj); free(dp); free(r); free(dn);
}

/* Mode 2: Exact theta-tilted syrChar_theta(r, xi) for r = 1..r_max */
static void run_char_scan(int r_max) {
    /* Build dense theta grid in [0, 0.5] including exact rationals */
    double thetas[130];
    int nt = 0;
    for (int i = 0; i <= 100; i++) thetas[nt++] = 0.5 * i / 100.0;
    /* Add exact key rationals */
    double extras[] = {1.0/24.0, 1.0/12.0, 1.0/8.0, 1.0/6.0, 1.0/3.0, 5.0/12.0, 1.0/9.0, 2.0/9.0, 4.0/9.0};
    for (int i = 0; i < 9; i++) thetas[nt++] = extras[i];

    int64_t Nmax = pow3(r_max);
    double complex *F_prev = (double complex *)malloc((size_t)Nmax * sizeof(double complex));
    double complex *F_cur  = (double complex *)malloc((size_t)Nmax * sizeof(double complex));
    uint8_t *vis = (uint8_t *)malloc((size_t)Nmax);
    int64_t *orb = (int64_t *)malloc((size_t)Nmax * sizeof(int64_t));

    for (int ti = 0; ti < nt; ti++) {
        double th = thetas[ti];
        double complex z = cexp(2.0 * M_PI * I * th);
        double complex half_z = 0.5 * z;
        double complex phi = z / (2.0 - z);
        double abs_phi = cabs(phi);

        F_prev[0] = 1.0 + 0.0 * I;

        for (int r = 1; r <= r_max; r++) {
            int64_t N = pow3(r);
            int64_t M = N / 3;
            double two_pi_over_N = 2.0 * M_PI / (double)N;

            /* Solve F_cur[2*xi % N] - half_z * F_cur[xi] = half_z * e(xi / N) * F_prev[xi % M]
             * Rewrite with u = 2*xi % N: F_cur[u] = half_z * (e(xi/N) * F_prev[xi % M] + F_cur[xi])
             * Equivalently going FORWARD along x2-cycle orb[j+1] = 2*orb[j] % N:
             *   F_cur[orb[j+1]] = half_z * F_cur[orb[j]] + rhs[orb[j]]
             *   where rhs[xi] = half_z * e(xi / N) * F_prev[xi % M]!
             * Wait: CHECK direction!
             *   If x_{j+1} = a * x_j + b_j with |a| = 0.5 < 1, iterating FORWARD is a CONTRACTION!!
             *   EXACTLY! |half_z| = 0.5 < 1! Going forward along orb[0] -> orb[1] -> ... contracts by 0.5 per step!
             */
            /* Note: for xi divisible by 3, F_cur[3*eta] = phi * F_prev[eta]! We only need to solve primitive xi (3 !| xi)
               AND copy multiples of 3 from F_prev[xi/3] * phi! */
            for (int64_t eta = 0; eta < M; eta++) {
                F_cur[3 * eta] = phi * F_prev[eta];
            }

            /* All primitive xi (3 !| xi) form ONE SINGLE x2-cycle of length 2*M (since 2 is primitive root mod 3^r)! */
            int64_t len = 2 * M;
            int64_t cur = 1;
            for (int64_t j = 0; j < len; j++) {
                orb[j] = cur;
                cur = (2 * cur) % N;
            }
            /* Compute F_cur[orb[0]] via exact cycle or 65-step contraction (0.5^65 = 2.7e-20!) */
            double complex val = 0.0 + 0.0 * I;
            if (len <= 64) {
                /* F[0] = (sum_{j=0}^{len-1} half_z^(len-1-j) * rhs[orb[j]]) / (1 - half_z^len) */
                double complex s = 0.0 + 0.0 * I;
                for (int64_t j = 0; j < len; j++) {
                    int64_t xi = orb[j];
                    double complex rhs = half_z * cexp(I * two_pi_over_N * (double)xi) * F_prev[xi % M];
                    s = half_z * s + rhs;
                }
                val = s / (1.0 - cpow(half_z, (double)len));
            } else {
                /* Warm up 64 steps ending at orb[0] (start at j = len - 64) */
                for (int64_t j = len - 64; j < len; j++) {
                    int64_t xi = orb[j];
                    double complex rhs = half_z * cexp(I * two_pi_over_N * (double)xi) * F_prev[xi % M];
                    val = half_z * val + rhs;
                }
            }
            F_cur[orb[0]] = val;
            for (int64_t j = 0; j < len - 1; j++) {
                int64_t xi = orb[j];
                double complex rhs = half_z * cexp(I * two_pi_over_N * (double)xi) * F_prev[xi % M];
                val = half_z * val + rhs;
                F_cur[orb[j + 1]] = val;
            }

            /* Stats over primitive frequencies (3 !| xi) AND total Parseval Q_r(theta) */
            double mx = 0.0, e2 = 0.0, e1 = 0.0, q_tot = 0.0;
            int64_t argmx = 1;
            for (int64_t j = 0; j < len; j++) {
                int64_t xi = orb[j];
                double a = cabs(F_cur[xi]);
                if (a > mx) { mx = a; argmx = xi; }
                e2 += a * a;
                e1 += a;
            }
            q_tot = e2;
            for (int64_t eta = 0; eta < M; eta++) {
                double a = cabs(F_cur[3 * eta]);
                q_tot += a * a;
            }
            printf("CHAR r=%d th=%.10f phi=%.8f max_prim=%.12f argmax=%lld E2=%.12f E1=%.8f Q=%.12f\n",
                   r, th, abs_phi, mx, (long long)argmx, e2, e1, q_tot);

            double complex *sw = F_prev; F_prev = F_cur; F_cur = sw;
        }
    }
    fflush(stdout);
    free(F_prev); free(F_cur); free(vis); free(orb);
}

/* Mode 3: Deep r = 1..r_max scan on focused theta grid (dense near [0, 0.20] + key rationals) */
static void run_char_deep(int r_max) {
    double thetas[60];
    int nt = 0;
    /* Dense grid on [0, 0.16] step 0.005 (33 pts) */
    for (int i = 0; i <= 32; i++) thetas[nt++] = 0.005 * i;
    /* Coarser + exact rationals on (0.16, 0.50] */
    double extras[] = {
        1.0/24.0, 1.0/12.0, 1.0/9.0, 1.0/8.0, 1.0/6.0,
        0.20, 2.0/9.0, 0.25, 0.30, 1.0/3.0, 0.40, 5.0/12.0, 0.50
    };
    for (int i = 0; i < 13; i++) thetas[nt++] = extras[i];

    int64_t Nmax = pow3(r_max);
    double complex *F_prev = (double complex *)malloc((size_t)Nmax * sizeof(double complex));
    double complex *F_cur  = (double complex *)malloc((size_t)Nmax * sizeof(double complex));
    int64_t *orb = (int64_t *)malloc((size_t)Nmax * sizeof(int64_t));
    if (!F_prev || !F_cur || !orb) { fprintf(stderr, "OOM deep r=%d\n", r_max); exit(1); }

    for (int ti = 0; ti < nt; ti++) {
        double th = thetas[ti];
        double complex z = cexp(2.0 * M_PI * I * th);
        double complex half_z = 0.5 * z;
        double complex phi = z / (2.0 - z);
        double abs_phi = cabs(phi);
        F_prev[0] = 1.0 + 0.0 * I;

        for (int r = 1; r <= r_max; r++) {
            int64_t N = pow3(r);
            int64_t M = N / 3;
            double two_pi_over_N = 2.0 * M_PI / (double)N;
            for (int64_t eta = 0; eta < M; eta++) F_cur[3 * eta] = phi * F_prev[eta];

            int64_t len = 2 * M;
            int64_t cur = 1;
            for (int64_t j = 0; j < len; j++) { orb[j] = cur; cur = (2 * cur) % N; }

            double complex val = 0.0 + 0.0 * I;
            if (len <= 64) {
                double complex s = 0.0 + 0.0 * I;
                for (int64_t j = 0; j < len; j++) {
                    int64_t xi = orb[j];
                    double complex rhs = half_z * cexp(I * two_pi_over_N * (double)xi) * F_prev[xi % M];
                    s = half_z * s + rhs;
                }
                val = s / (1.0 - cpow(half_z, (double)len));
            } else {
                for (int64_t j = len - 64; j < len; j++) {
                    int64_t xi = orb[j];
                    double complex rhs = half_z * cexp(I * two_pi_over_N * (double)xi) * F_prev[xi % M];
                    val = half_z * val + rhs;
                }
            }
            F_cur[orb[0]] = val;
            for (int64_t j = 0; j < len - 1; j++) {
                int64_t xi = orb[j];
                double complex rhs = half_z * cexp(I * two_pi_over_N * (double)xi) * F_prev[xi % M];
                val = half_z * val + rhs;
                F_cur[orb[j + 1]] = val;
            }
            if (r >= 9) {
                double mx = 0.0, e2 = 0.0, q_tot = 0.0;
                int64_t argmx = 1;
                for (int64_t j = 0; j < len; j++) {
                    int64_t xi = orb[j];
                    double a = cabs(F_cur[xi]);
                    if (a > mx) { mx = a; argmx = xi; }
                    e2 += a * a;
                }
                q_tot = e2;
                for (int64_t eta = 0; eta < M; eta++) {
                    double a = cabs(F_cur[3 * eta]);
                    q_tot += a * a;
                }
                printf("DEEP r=%d th=%.10f phi=%.8f max_prim=%.12f argmax=%lld E2=%.12f Q=%.12f\n",
                       r, th, abs_phi, mx, (long long)argmx, e2, q_tot);
            }
            double complex *sw = F_prev; F_prev = F_cur; F_cur = sw;
        }
    }
    fflush(stdout);
    free(F_prev); free(F_cur); free(orb);
}

/* Mode 4: Ultra-deep r = 1..r_max (up to 15) on 14 key thetas to measure asymptotic decay law */
static void run_char_probe(int r_max) {
    double thetas[] = {
        0.0, 0.03, 0.05, 0.06, 0.065, 0.07, 0.075, 0.08, 0.09, 0.10, 0.125, 0.15, 0.25, 0.50
    };
    int nt = (int)(sizeof(thetas) / sizeof(thetas[0]));

    int64_t Nmax = pow3(r_max);
    double complex *F_prev = (double complex *)malloc((size_t)Nmax * sizeof(double complex));
    double complex *F_cur  = (double complex *)malloc((size_t)Nmax * sizeof(double complex));
    int64_t *orb = (int64_t *)malloc((size_t)Nmax * sizeof(int64_t));
    if (!F_prev || !F_cur || !orb) { fprintf(stderr, "OOM probe r=%d\n", r_max); exit(1); }

    for (int ti = 0; ti < nt; ti++) {
        double th = thetas[ti];
        double complex z = cexp(2.0 * M_PI * I * th);
        double complex half_z = 0.5 * z;
        double complex phi = z / (2.0 - z);
        double abs_phi = cabs(phi);
        F_prev[0] = 1.0 + 0.0 * I;

        for (int r = 1; r <= r_max; r++) {
            int64_t N = pow3(r);
            int64_t M = N / 3;
            double two_pi_over_N = 2.0 * M_PI / (double)N;
            for (int64_t eta = 0; eta < M; eta++) F_cur[3 * eta] = phi * F_prev[eta];

            int64_t len = 2 * M;
            int64_t cur = 1;
            for (int64_t j = 0; j < len; j++) { orb[j] = cur; cur = (2 * cur) % N; }

            double complex val = 0.0 + 0.0 * I;
            if (len <= 64) {
                double complex s = 0.0 + 0.0 * I;
                for (int64_t j = 0; j < len; j++) {
                    int64_t xi = orb[j];
                    double complex rhs = half_z * cexp(I * two_pi_over_N * (double)xi) * F_prev[xi % M];
                    s = half_z * s + rhs;
                }
                val = s / (1.0 - cpow(half_z, (double)len));
            } else {
                for (int64_t j = len - 64; j < len; j++) {
                    int64_t xi = orb[j];
                    double complex rhs = half_z * cexp(I * two_pi_over_N * (double)xi) * F_prev[xi % M];
                    val = half_z * val + rhs;
                }
            }
            F_cur[orb[0]] = val;
            for (int64_t j = 0; j < len - 1; j++) {
                int64_t xi = orb[j];
                double complex rhs = half_z * cexp(I * two_pi_over_N * (double)xi) * F_prev[xi % M];
                val = half_z * val + rhs;
                F_cur[orb[j + 1]] = val;
            }
            double mx = 0.0, e2 = 0.0, q_tot = 0.0;
            int64_t argmx = 1;
            for (int64_t j = 0; j < len; j++) {
                int64_t xi = orb[j];
                double a = cabs(F_cur[xi]);
                if (a > mx) { mx = a; argmx = xi; }
                e2 += a * a;
            }
            q_tot = e2;
            for (int64_t eta = 0; eta < M; eta++) {
                double a = cabs(F_cur[3 * eta]);
                q_tot += a * a;
            }
            printf("PROBE r=%d th=%.6f phi=%.8f max_prim=%.12f argmax=%lld E2=%.12f Q=%.12f\n",
                   r, th, abs_phi, mx, (long long)argmx, e2, q_tot);
            double complex *sw = F_prev; F_prev = F_cur; F_cur = sw;
        }
    }
    fflush(stdout);
    free(F_prev); free(F_cur); free(orb);
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "dp") == 0) {
        int n_max = (argc >= 3) ? atoi(argv[2]) : 11;
        double *syr_m[7] = {NULL};
        for (int m = 1; m <= 6; m++) syr_m[m] = compute_syr_measure(m);
        for (int n = 6; n <= n_max; n++) run_dp_for_n(n, syr_m);
        for (int m = 1; m <= 6; m++) free(syr_m[m]);
    } else if (argc >= 2 && strcmp(argv[1], "char") == 0) {
        int r_max = (argc >= 3) ? atoi(argv[2]) : 9;
        run_char_scan(r_max);
    } else if (argc >= 2 && strcmp(argv[1], "deep") == 0) {
        int r_max = (argc >= 3) ? atoi(argv[2]) : 12;
        run_char_deep(r_max);
    } else if (argc >= 2 && strcmp(argv[1], "probe") == 0) {
        int r_max = (argc >= 3) ? atoi(argv[2]) : 15;
        run_char_probe(r_max);
    } else {
        fprintf(stderr, "Usage: %s dp <n_max> | char <r_max> | deep <r_max> | probe <r_max>\n", argv[0]);
        return 1;
    }
    return 0;
}
