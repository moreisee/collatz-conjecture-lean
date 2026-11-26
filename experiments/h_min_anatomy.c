/*
 * Phase 7 (#184): Anatomy of argmin(h_k), Low 3-adic Points, Conditional Small-Set
 * Expansion Ratios, and Exact Spectral Radius of K_min^(k) vs T_2^(k) (k = 2..18).
 *
 * Compile: gcc -O3 -march=native -pthread experiments/h_min_anatomy.c -lm -o experiments/h_min_anatomy
 * Run:     ./experiments/h_min_anatomy 18 12
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

static void u0_pow(int s, int64_t N, int64_t *A_out, int64_t *B_out) {
    __int128 A = 1, B = 0;
    for (int j = 0; j < s; j++) {
        A = (A * 4) % N;
        B = (B * 4 + 2) % N;
    }
    *A_out = (int64_t)A;
    *B_out = (int64_t)B;
}

typedef struct {
    int64_t N, M, lo, hi, A, B;
    double w;
    const double *h_prev, *src;
    double *dst;
} ParArg;

static void *w_build_rhs(void *arg) {
    ParArg *a = (ParArg *)arg;
    int64_t M = a->M;
    const double *hp = a->h_prev;
    double *dst = a->dst;
    int64_t q0 = a->lo;
    int64_t r0 = (4 * q0) % M;
    int64_t r2 = (2 * q0 + 1) % M;
    for (int64_t q = q0; q < a->hi; q++) {
        int64_t i0 = 3 * q;
        dst[i0]     = 0.75 * hp[r0];
        dst[i0 + 1] = 0.0;
        dst[i0 + 2] = 1.50 * hp[r2];
        r0 += 4; while (r0 >= M) r0 -= M;
        r2 += 2; while (r2 >= M) r2 -= M;
    }
    return NULL;
}

static void *w_double_step(void *arg) {
    ParArg *a = (ParArg *)arg;
    int64_t N = a->N, A = a->A, B = a->B;
    double w = a->w;
    const double *src = a->src;
    double *dst = a->dst;
    int64_t idx = (int64_t)(((__int128)A * a->lo + B) % N);
    for (int64_t i = a->lo; i < a->hi; i++) {
        dst[i] = src[i] + w * src[idx];
        idx += A;
        if (idx >= N) idx -= N;
    }
    return NULL;
}

static void solve_K(const double *f_prev, double *Kf, double *tmp,
                    int64_t N, int64_t M, int nthreads) {
    int nt = (M < 4096) ? 1 : nthreads;
    if (nt > 32) nt = 32;
    pthread_t th[32];
    ParArg a[32];
    for (int t = 0; t < nt; t++) {
        a[t].N = N; a[t].M = M; a[t].lo = (M * t) / nt; a[t].hi = (M * (t + 1)) / nt;
        a[t].h_prev = f_prev; a[t].dst = Kf;
        if (nt > 1) pthread_create(&th[t], NULL, w_build_rhs, &a[t]);
        else w_build_rhs(&a[t]);
    }
    if (nt > 1) for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);

    if (N <= 27) {
        int64_t cyc[27];
        cyc[0] = 0;
        for (int64_t j = 1; j < N; j++) cyc[j] = (4 * cyc[j - 1] + 2) % N;
        double s = 0.0, pw = 1.0;
        for (int64_t j = 0; j < N; j++) { s += pw * Kf[cyc[j]]; pw *= 0.25; }
        double h0 = s / (1.0 - pw);
        tmp[cyc[0]] = h0;
        double cur = h0;
        for (int64_t j = N - 1; j >= 1; j--) {
            cur = Kf[cyc[j]] + 0.25 * cur;
            tmp[cyc[j]] = cur;
        }
        memcpy(Kf, tmp, (size_t)N * sizeof(double));
        return;
    }

    double *src = Kf, *dst = tmp;
    int ntN = (N < 16384) ? 1 : nthreads;
    if (ntN > 32) ntN = 32;
    for (int step = 0; step < 5; step++) {
        int s = 1 << step;
        int64_t A, B;
        u0_pow(s, N, &A, &B);
        double w = pow(0.25, (double)s);
        for (int t = 0; t < ntN; t++) {
            a[t].N = N; a[t].A = A; a[t].B = B; a[t].w = w;
            a[t].lo = (N * t) / ntN; a[t].hi = (N * (t + 1)) / ntN;
            a[t].src = src; a[t].dst = dst;
            if (ntN > 1) pthread_create(&th[t], NULL, w_double_step, &a[t]);
            else w_double_step(&a[t]);
        }
        if (ntN > 1) for (int t = 0; t < ntN; t++) pthread_join(th[t], NULL);
        double *sw = src; src = dst; dst = sw;
    }
    if (src != Kf) memcpy(Kf, src, (size_t)N * sizeof(double));
}

/* Format x = 3*i + 2 in LSB-first base-3 (length k digits; digit 0 is x % 3 == 2) */
static void fmt_x_lsb3(int64_t i, int k, char *buf) {
    int64_t x = 3 * i + 2;
    for (int d = 0; d < k; d++) {
        buf[d] = (char)('0' + (x % 3));
        x /= 3;
    }
    buf[k] = '\0';
}

/* Modular inverse mod 3^k for coprime q (Newton / extended Euclid) */
static int64_t modinv_3pow(int64_t a, int64_t mod) {
    int64_t t = 0, newt = 1, r = mod, newr = ((a % mod) + mod) % mod;
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp = t - q * newt; t = newt; newt = tmp;
        tmp = r - q * newr; r = newr; newr = tmp;
    }
    if (t < 0) t += mod;
    return t;
}

static int64_t rat_to_idx(int64_t num, int64_t den, int64_t mod3k) {
    int64_t inv = modinv_3pow(den, mod3k);
    int64_t x = (int64_t)((((__int128)((num % mod3k) + mod3k) % mod3k) * inv) % mod3k);
    return (x - 2) / 3;
}

/* Exact spectral radius of K_min^(k): f on M=3^(k-2) states -> min_{s=0..2} (K f)[i + s*M] */
static double solve_rho_Kmin(int k, int nthreads) {
    int64_t N = 1;
    for (int j = 0; j < k - 1; j++) N *= 3;
    int64_t M = N / 3;
    double *f = (double *)malloc((size_t)M * sizeof(double));
    double *fn = (double *)malloc((size_t)M * sizeof(double));
    double *Kf = (double *)malloc((size_t)N * sizeof(double));
    double *tmp = (double *)malloc((size_t)N * sizeof(double));
    for (int64_t i = 0; i < M; i++) f[i] = 1.0;

    double mn = 0.0, mx = 2.0;
    for (int it = 1; it <= 5000; it++) {
        solve_K(f, Kf, tmp, N, M, nthreads);
        mn = 1e300; mx = 0.0;
        for (int64_t i = 0; i < M; i++) {
            double a = Kf[i], b = Kf[i + M], c = Kf[i + 2 * M];
            double v = a < b ? a : b;
            if (c < v) v = c;
            fn[i] = v;
            double r = v / f[i];
            if (r < mn) mn = r;
            if (r > mx) mx = r;
        }
        double inv = 1.0 / fn[0];
        for (int64_t i = 0; i < M; i++) f[i] = fn[i] * inv;
        if (mx - mn < 1e-10 && it >= 25) break;
    }
    free(f); free(fn); free(Kf); free(tmp);
    return 0.5 * (mn + mx);
}

int main(int argc, char **argv) {
    int K_max = (argc >= 2) ? atoi(argv[1]) : 18;
    int nthreads = (argc >= 3) ? atoi(argv[2]) : 12;

    printf("# H_MIN_ANATOMY K_max=%d threads=%d\n", K_max, nthreads);

    /* Save h_m for m = 4..10 for conditional small-set ratio tests! */
    double *saved_h[11] = {NULL};
    int64_t saved_N[11] = {0};

    /* Candidate 3-adic rationals (num, den, name) in Omega = 2 + 3*Z_3 */
    const int NC = 8;
    const int64_t c_num[8] = {2,   1,  5, 14, -4,  5,  2, -1};
    const int64_t c_den[8] = {13, 29,  1,  1,  1, 13,  5,  4};
    const char   *c_nam[8] = {"2/13", "1/29", "5", "14", "-4", "5/13", "2/5", "-1/4"};

    /* Store candidate values & argmin_18 projected values */
    double cand_val[20][8];
    double *h_all_small[20] = {NULL}; /* store full h_k for k <= 12 to project argmin_18 later? Actually we can record index of argmin_18 and re-eval, OR store small k<=15! */
    int64_t argmin_idx[20];
    double min_h_val[20];

    int64_t N = 1;
    double *h_prev = (double *)malloc(sizeof(double));
    h_prev[0] = 1.0;

    for (int k = 2; k <= K_max; k++) {
        int64_t M = N;
        N = 3 * M;
        int64_t mod3k = 3 * N;

        double *h_cur = (double *)malloc((size_t)N * sizeof(double));
        double *tmp   = (double *)malloc((size_t)N * sizeof(double));
        solve_K(h_prev, h_cur, tmp, N, M, nthreads);

        /* 1. Top-5 smallest values of h_k */
        double top_v[5] = {1e300, 1e300, 1e300, 1e300, 1e300};
        int64_t top_i[5] = {-1, -1, -1, -1, -1};
        for (int64_t i = 0; i < N; i++) {
            double v = h_cur[i];
            if (v < top_v[4]) {
                int pos = 4;
                while (pos > 0 && v < top_v[pos - 1]) {
                    top_v[pos] = top_v[pos - 1];
                    top_i[pos] = top_i[pos - 1];
                    pos--;
                }
                top_v[pos] = v;
                top_i[pos] = i;
            }
        }
        argmin_idx[k] = top_i[0];
        min_h_val[k] = top_v[0];

        printf("TOP5 k=%d", k);
        int lim = (N < 5) ? (int)N : 5;
        for (int j = 0; j < lim; j++) {
            char b3[32];
            fmt_x_lsb3(top_i[j], k, b3);
            printf(" | %.7f:%s", top_v[j], b3);
        }
        printf("\n");

        /* 2. Evaluate at 8 candidate 3-adic points */
        printf("CAND k=%d", k);
        for (int c = 0; c < NC; c++) {
            int64_t idx = rat_to_idx(c_num[c], c_den[c], mod3k);
            cand_val[k][c] = h_cur[idx];
            printf(" %s=%.7f", c_nam[c], h_cur[idx]);
        }
        printf("\n");

        /* Save h_m for m = 4..10 */
        if (k >= 4 && k <= 10) {
            saved_h[k] = (double *)malloc((size_t)N * sizeof(double));
            memcpy(saved_h[k], h_cur, (size_t)N * sizeof(double));
            saved_N[k] = N;
        }
        /* Keep h_k for k <= 15 (~170 MB total) so we can evaluate h_k(argmin_18 mod 3^k)! */
        if (k <= 15) {
            h_all_small[k] = (double *)malloc((size_t)N * sizeof(double));
            memcpy(h_all_small[k], h_cur, (size_t)N * sizeof(double));
        }

        /* 3. Conditional small-set ratio: for m in [4..10] with D = k - m in {2, 4, 6, 8} */
        for (int m = 4; m <= 10; m++) {
            int D = k - m;
            if (D == 2 || D == 4 || D == 6 || D == 8) {
                const double *hm = saved_h[m];
                int64_t Nm = saved_N[m];
                double r_all = 1e300, r_05 = 1e300, r_02 = 1e300, r_01 = 1e300;
                double min_h_le01 = 1e300, min_h_gt01 = 1e300;
                double r_minm = 1e300; /* ratio specifically above argmin(h_m)! */
                int64_t am_m = argmin_idx[m];
                for (int64_t i = 0; i < N; i++) {
                    int64_t bm = i % Nm;
                    double vm = hm[bm];
                    double vk = h_cur[i];
                    double rat = vk / vm;
                    if (rat < r_all) r_all = rat;
                    if (vm <= 0.5 && rat < r_05) r_05 = rat;
                    if (vm <= 0.2 && rat < r_02) r_02 = rat;
                    if (vm <= 0.1) {
                        if (rat < r_01) r_01 = rat;
                        if (vk < min_h_le01) min_h_le01 = vk;
                    } else {
                        if (vk < min_h_gt01) min_h_gt01 = vk;
                    }
                    if (bm == am_m && rat < r_minm) r_minm = rat;
                }
                printf("COND m=%d D=%d k=%d r_all=%.6f r_le05=%.6f r_le02=%.6f r_le01=%.6f r_at_minm=%.6f min_le01=%.6f min_gt01=%.6f\n",
                       m, D, k, r_all, r_05, r_02, r_01 < 1e100 ? r_01 : -1.0, r_minm,
                       min_h_le01 < 1e100 ? min_h_le01 : -1.0, min_h_gt01);
            }
        }
        fflush(stdout);

        free(h_prev);
        free(tmp);
        h_prev = h_cur;
    }

    /* Project argmin(h_{K_max}) back to k = 2..15 + K_max */
    int64_t a18 = argmin_idx[K_max];
    printf("PROJ_ARGMIN18");
    int64_t Np = 3;
    for (int k = 2; k <= 15; k++) {
        printf(" k%d=%.7f", k, h_all_small[k][a18 % Np]);
        Np *= 3;
    }
    printf(" k%d=%.7f\n", K_max, min_h_val[K_max]);

    /* 4. Exact spectral radius of K_min^(k) for k = 2..11 */
    for (int k = 2; k <= 11; k++) {
        double rk = solve_rho_Kmin(k, nthreads);
        printf("KMIN_RHO k=%d M=%lld rho_Kmin=%.8f min_hk=%.8f root_h=%.7f\n",
               k, (long long)llround(pow(3.0, k - 2)), rk, min_h_val[k], pow(min_h_val[k], 1.0 / (k - 1)));
        fflush(stdout);
    }

    free(h_prev);
    for (int m = 4; m <= 10; m++) free(saved_h[m]);
    for (int k = 2; k <= 15; k++) free(h_all_small[k]);
    return 0;
}
