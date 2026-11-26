/*
 * Exact 12-threaded Krasikov-Tao Duality Analyzer (k = 1..18, up to 3^17 = 129,140,163 states!)
 *
 * Implements exact Krasikov-Tao duality from #178:
 *   Omega = 2 + 3*Z_3, state i in [0, 3^(k-1)) represents x = 3*i + 2 (mod 3^k).
 *   L_2 = (1/4) U_0 + B,  K = (I - (1/4) U_0)^{-1} B.
 *   h_1 = 1 (N = 1).
 *   For k >= 2 (N = 3^(k-1), M = 3^(k-2)):
 *     rhs[3q + 0] = 0.75 * h_{k-1}[(4*q) % M]
 *     rhs[3q + 1] = 0.0
 *     rhs[3q + 2] = 1.50 * h_{k-1}[(2*q + 1) % M]
 *     Solve (I - 0.25 * U_0) h_k = rhs  where (U_0 f)[i] = f[(4*i + 2) % N]:
 *       - For N <= 27: exact 1-cycle recurrence along 4-cycle with 1/(1 - 0.25^N)
 *       - For N >= 81: exact 5-step cyclic doubling (32 terms, 0.25^32 = 5.4e-20 < eps_mach!)
 *
 * Simultaneously tracks:
 *   1. h_k stats: min(h_k), k*min(h_k), (min h_k)^(1/k), max(h_k), argmin(h_k),
 *      E[h_k^(-s)] (s = 1, 2, 4, 8, 16), E[h_k^1.5], E[h_k^2],
 *      exact lower quantiles q0.01%, q0.1%, q1%, q5%, q10%, q50% (fine log-histogram, 1e-4 precision!).
 *   2. H_k = sum_{j=1}^k h_j: min(H_k), 1 - 3/(4*min H_k), min(T_2^k H_k / H_k),
 *      and generating function G_{k,theta} = sum_{j=1}^k theta^(-j) h_j over a grid of theta,
 *      evaluating exact min_i (T_2^k G_{k,theta})_i / G_{k,theta}(i)!
 *   3. Exact rho(T_2^k) at fixed lambda = 2 (warm-started from k-1), plus comparison with h_k:
 *      min(T_2^k h_k / h_k), std(log(c*_k / h_k)), corr(log c*_k, log h_k), range(c*_k / h_k).
 *
 * Compile: gcc -O3 -march=native -pthread experiments/krasikov_tao_duality.c -lm -o experiments/krasikov_tao_duality
 * Run:     ./experiments/krasikov_tao_duality 18 12
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

#define NTH 12
static const double THETAS[NTH] = {0.50, 0.60, 0.68, 0.72, 0.76, 0.79, 0.81, 0.83, 0.85, 0.88, 0.92, 1.00};

/* Exact affine composition of U_0^s: i -> (A_s * i + B_s) % N where U_0(i) = (4*i + 2) % N */
static void u0_pow(int s, int64_t N, int64_t *A_out, int64_t *B_out) {
    __int128 A = 1, B = 0;
    for (int j = 0; j < s; j++) {
        /* apply i -> 4*i + 2 to A*i + B => 4*A*i + (4*B + 2) */
        A = (A * 4) % N;
        B = (B * 4 + 2) % N;
    }
    *A_out = (int64_t)A;
    *B_out = (int64_t)B;
}

typedef struct {
    int64_t N, M;
    int64_t lo, hi;
    const double *h_prev;
    const double *src;
    double *dst;
    int64_t A, B;
    double w;
    const double *H_prev;
    double *H_cur;
    double scale_h;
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

static void *w_accum_G(void *arg) {
    ParArg *a = (ParArg *)arg;
    int64_t M = a->M;
    const double *Gprev = a->H_prev;
    const double *hcur = a->src;
    double *Gcur = a->H_cur;
    double sh = a->scale_h;
    for (int64_t i = a->lo; i < a->hi; i++) {
        int64_t base = i % M;
        Gcur[i] = Gprev[base] + sh * hcur[i];
    }
    return NULL;
}

/* Evaluate T_2^k(f) / f min & max (also supports T_2^k power step storing output) */
typedef struct {
    int64_t N, M;
    int64_t lo, hi; /* over q in [0, M) or r in [0, M) */
    const double *f;
    double *w;
    double *fn;     /* optional: if non-NULL, writes T_2^k(f) */
    double min_rat, max_rat;
} T2Arg;

static void *w_min3(void *arg) {
    T2Arg *a = (T2Arg *)arg;
    const double *f = a->f;
    double *w = a->w;
    int64_t M = a->M;
    for (int64_t r = a->lo; r < a->hi; r++) {
        double x = f[r], y = f[r + M], z = f[r + 2 * M];
        double mn = x < y ? x : y;
        w[r] = mn < z ? mn : z;
    }
    return NULL;
}

static void *w_t2_eval(void *arg) {
    T2Arg *a = (T2Arg *)arg;
    const double *f = a->f;
    const double *w = a->w;
    double *fn = a->fn;
    int64_t N = a->N, M = a->M;
    int64_t q0 = a->lo;
    int64_t n4 = (12 * q0 + 2) % N;
    int64_t r0 = (4 * q0) % M;
    int64_t r2 = (2 * q0 + 1) % M;
    double mn = 1e300, mx = 0.0;
    for (int64_t q = q0; q < a->hi; q++) {
        int64_t i0 = 3 * q;
        double v0 = 0.25 * f[n4] + 0.75 * w[r0];
        double t0 = v0 / f[i0];
        if (t0 < mn) mn = t0;
        if (t0 > mx) mx = t0;
        if (fn) fn[i0] = v0;
        n4 += 4; while (n4 >= N) n4 -= N;

        double v1 = 0.25 * f[n4];
        double t1 = v1 / f[i0 + 1];
        if (t1 < mn) mn = t1;
        if (t1 > mx) mx = t1;
        if (fn) fn[i0 + 1] = v1;
        n4 += 4; while (n4 >= N) n4 -= N;

        double v2 = 0.25 * f[n4] + 1.50 * w[r2];
        double t2 = v2 / f[i0 + 2];
        if (t2 < mn) mn = t2;
        if (t2 > mx) mx = t2;
        if (fn) fn[i0 + 2] = v2;
        n4 += 4; while (n4 >= N) n4 -= N;

        r0 += 4; while (r0 >= M) r0 -= M;
        r2 += 2; while (r2 >= M) r2 -= M;
    }
    a->min_rat = mn;
    a->max_rat = mx;
    return NULL;
}

static void eval_T2(const double *f, double *wbuf, double *fn_out, int64_t N, int64_t M,
                    int nthreads, double *out_mn, double *out_mx) {
    int nt = (M < 4096) ? 1 : nthreads;
    if (nt > 32) nt = 32;
    pthread_t th[32];
    T2Arg args[32];
    for (int t = 0; t < nt; t++) {
        args[t].N = N; args[t].M = M;
        args[t].lo = (M * t) / nt; args[t].hi = (M * (t + 1)) / nt;
        args[t].f = f; args[t].w = wbuf; args[t].fn = fn_out;
        if (nt > 1) pthread_create(&th[t], NULL, w_min3, &args[t]);
        else w_min3(&args[t]);
    }
    if (nt > 1) for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);

    for (int t = 0; t < nt; t++) {
        if (nt > 1) pthread_create(&th[t], NULL, w_t2_eval, &args[t]);
        else w_t2_eval(&args[t]);
    }
    double mn = 1e300, mx = 0.0;
    for (int t = 0; t < nt; t++) {
        if (nt > 1) pthread_join(th[t], NULL);
        if (args[t].min_rat < mn) mn = args[t].min_rat;
        if (args[t].max_rat > mx) mx = args[t].max_rat;
    }
    *out_mn = mn; *out_mx = mx;
}

typedef struct {
    double *arr;
    int64_t lo, hi;
    double inv_s;
} ScArg;

static void *w_scale(void *arg) {
    ScArg *a = (ScArg *)arg;
    for (int64_t i = a->lo; i < a->hi; i++) a->arr[i] *= a->inv_s;
    return NULL;
}

static void scale_vec(double *arr, int64_t N, double inv_s, int nthreads) {
    int nt = (N < 16384) ? 1 : nthreads;
    if (nt > 32) nt = 32;
    pthread_t th[32];
    ScArg a[32];
    for (int t = 0; t < nt; t++) {
        a[t].arr = arr; a[t].lo = (N * t) / nt; a[t].hi = (N * (t + 1)) / nt; a[t].inv_s = inv_s;
        if (nt > 1) pthread_create(&th[t], NULL, w_scale, &a[t]);
        else w_scale(&a[t]);
    }
    if (nt > 1) for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
}

static void solve_resolvent(const double *h_prev, double *h_cur, double *tmp,
                            int64_t N, int64_t M, int nthreads) {
    int nt = (M < 4096) ? 1 : nthreads;
    if (nt > 32) nt = 32;
    pthread_t th[32];
    ParArg a[32];
    for (int t = 0; t < nt; t++) {
        a[t].N = N; a[t].M = M; a[t].lo = (M * t) / nt; a[t].hi = (M * (t + 1)) / nt;
        a[t].h_prev = h_prev; a[t].dst = h_cur;
        if (nt > 1) pthread_create(&th[t], NULL, w_build_rhs, &a[t]);
        else w_build_rhs(&a[t]);
    }
    if (nt > 1) for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);

    if (N <= 27) {
        /* Exact cycle solve along the single 4-cycle of length N */
        int64_t cyc[27];
        cyc[0] = 0;
        for (int64_t j = 1; j < N; j++) cyc[j] = (4 * cyc[j - 1] + 2) % N;
        /* Compute h[0] = (sum_{j=0}^{N-1} 0.25^j * rhs[cyc[j]]) / (1 - 0.25^N) */
        double s = 0.0, pw = 1.0;
        for (int64_t j = 0; j < N; j++) {
            s += pw * h_cur[cyc[j]];
            pw *= 0.25;
        }
        double h0 = s / (1.0 - pw);
        tmp[cyc[0]] = h0;
        /* Backward along cycle: h[cyc[j]] = rhs[cyc[j]] + 0.25 * h[cyc[(j+1)%N]] */
        double cur = h0;
        for (int64_t j = N - 1; j >= 1; j--) {
            cur = h_cur[cyc[j]] + 0.25 * cur;
            tmp[cyc[j]] = cur;
        }
        memcpy(h_cur, tmp, (size_t)N * sizeof(double));
        return;
    }

    /* Exact 5-step cyclic doubling: (I + 4^-16 U^16)...(I + 4^-1 U) -> 32 terms (4^-32 = 5.4e-20)! */
    double *src = h_cur, *dst = tmp;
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
    if (src != h_cur) memcpy(h_cur, src, (size_t)N * sizeof(double));
}

static void fmt_b3(int64_t x, int digits, char *buf) {
    for (int d = digits - 1; d >= 0; d--) {
        buf[d] = (char)('0' + (x % 3));
        x /= 3;
    }
    buf[digits] = '\0';
}

static int cmp_d(const void *p1, const void *p2) {
    double a = *(const double *)p1, b = *(const double *)p2;
    return (a > b) - (a < b);
}

/* Compute exact-to-1e-4 quantiles via 40000-bin log histogram */
static void compute_quantiles(const double *h, int64_t N, double hmin, double hmax, double qout[6]) {
    const double ps[6] = {0.0001, 0.001, 0.01, 0.05, 0.10, 0.50};
    if (N <= 20000) {
        double *cp = (double *)malloc((size_t)N * sizeof(double));
        memcpy(cp, h, (size_t)N * sizeof(double));
        qsort(cp, (size_t)N, sizeof(double), cmp_d);
        for (int j = 0; j < 6; j++) {
            int64_t idx = (int64_t)floor(ps[j] * (N - 1));
            qout[j] = cp[idx];
        }
        free(cp);
        return;
    }
    const int NB = 40000;
    int64_t *hist = (int64_t *)calloc((size_t)NB, sizeof(int64_t));
    double lmin = log(hmin), lmax = log(hmax);
    double inv_span = (lmax > lmin) ? ((NB - 1) / (lmax - lmin)) : 0.0;
    for (int64_t i = 0; i < N; i++) {
        int b = (int)((log(h[i]) - lmin) * inv_span);
        if (b < 0) b = 0;
        if (b >= NB) b = NB - 1;
        hist[b]++;
    }
    int64_t acc = 0;
    int qi = 0;
    for (int b = 0; b < NB && qi < 6; b++) {
        acc += hist[b];
        while (qi < 6 && (double)acc >= ps[qi] * (double)N) {
            qout[qi] = exp(lmin + ((double)b + 0.5) / inv_span);
            qi++;
        }
    }
    free(hist);
}

int main(int argc, char **argv) {
    int K_max = (argc >= 2) ? atoi(argv[1]) : 18;
    int nthreads = (argc >= 3) ? atoi(argv[2]) : 12;

    printf("# KRASIKOV_TAO_DUALITY K_max=%d threads=%d\n", K_max, nthreads);
    fflush(stdout);

    int64_t N = 1;
    double *h_prev = (double *)malloc(sizeof(double));
    h_prev[0] = 1.0;

    /* G_prev[ti] holds G_{k, THETAS[ti]} = sum_{j=1}^k theta^(-j) h_j (at k=1: theta^(-1)*1) */
    double *G_prev[NTH];
    for (int ti = 0; ti < NTH; ti++) {
        G_prev[ti] = (double *)malloc(sizeof(double));
        G_prev[ti][0] = 1.0 / THETAS[ti];
    }

    /* c_prev holds converged T_2^(k-1) eigenvector for warm start */
    double *c_prev = (double *)malloc(sizeof(double));
    c_prev[0] = 1.0;

    for (int k = 2; k <= K_max; k++) {
        struct timespec ts0, ts1;
        clock_gettime(CLOCK_MONOTONIC, &ts0);

        int64_t M = N;
        N = 3 * M;

        double *h_cur = (double *)malloc((size_t)N * sizeof(double));
        double *tmp   = (double *)malloc((size_t)N * sizeof(double));
        double *wbuf  = (double *)malloc((size_t)M * sizeof(double));
        if (!h_cur || !tmp || !wbuf) { fprintf(stderr, "OOM h at k=%d\n", k); exit(1); }

        /* 1. Exact solve h_k = K h_{k-1} */
        solve_resolvent(h_prev, h_cur, tmp, N, M, nthreads);

        /* Stats & moments of h_k */
        double hmin = 1e300, hmax = 0.0, hsum = 0.0;
        int64_t argmin_h = 0;
        double e_m1 = 0.0, e_m2 = 0.0, e_m4 = 0.0, e_m8 = 0.0, e_m16 = 0.0;
        double e_p15 = 0.0, e_p2 = 0.0;
        for (int64_t i = 0; i < N; i++) {
            double v = h_cur[i];
            hsum += v;
            if (v < hmin) { hmin = v; argmin_h = i; }
            if (v > hmax) hmax = v;
            double inv = 1.0 / v;
            double inv2 = inv * inv;
            double inv4 = inv2 * inv2;
            double inv8 = inv4 * inv4;
            e_m1  += inv;
            e_m2  += inv2;
            e_m4  += inv4;
            e_m8  += inv8;
            e_m16 += inv8 * inv8;
            e_p15 += v * sqrt(v);
            e_p2  += v * v;
        }
        double qh[6];
        compute_quantiles(h_cur, N, hmin, hmax, qh);

        /* Evaluate T_2^k on h_k itself */
        double rho_hk_mn, rho_hk_mx;
        eval_T2(h_cur, wbuf, NULL, N, M, nthreads, &rho_hk_mn, &rho_hk_mx);

        /* 2. Update G_{k, theta} for all theta (note THETAS[NTH-1] == 1.0 is H_k!) */
        /* Keep all 12 thetas through k=16, and top 8 (0.76..1.00) at k=17..18 (~8 GB out of 48 GB RAM) */
        int ti_start = (k <= 16) ? 0 : 4;
        for (int ti = 0; ti < ti_start; ti++) {
            if (G_prev[ti]) { free(G_prev[ti]); G_prev[ti] = NULL; }
        }

        double best_G_rho = 0.0, best_theta = 1.0;
        double min_Hk = 0.0, rho_Hk = 0.0;
        int64_t argmin_H = 0;

        int ntN = (N < 16384) ? 1 : nthreads;
        if (ntN > 32) ntN = 32;
        pthread_t th[32];
        ParArg pa[32];

        for (int ti = ti_start; ti < NTH; ti++) {
            double *G_cur = (double *)malloc((size_t)N * sizeof(double));
            if (!G_cur) { fprintf(stderr, "OOM G at k=%d ti=%d\n", k, ti); exit(1); }
            double sh = pow(THETAS[ti], -(double)k);
            for (int t = 0; t < ntN; t++) {
                pa[t].M = M; pa[t].lo = (N * t) / ntN; pa[t].hi = (N * (t + 1)) / ntN;
                pa[t].H_prev = G_prev[ti]; pa[t].src = h_cur; pa[t].H_cur = G_cur; pa[t].scale_h = sh;
                if (ntN > 1) pthread_create(&th[t], NULL, w_accum_G, &pa[t]);
                else w_accum_G(&pa[t]);
            }
            if (ntN > 1) for (int t = 0; t < ntN; t++) pthread_join(th[t], NULL);
            free(G_prev[ti]);
            G_prev[ti] = G_cur;

            double g_mn, g_mx;
            eval_T2(G_cur, wbuf, NULL, N, M, nthreads, &g_mn, &g_mx);
            if (g_mn > best_G_rho) { best_G_rho = g_mn; best_theta = THETAS[ti]; }

            if (ti == NTH - 1) {
                /* H_k (theta = 1.0) */
                rho_Hk = g_mn;
                double hm = 1e300;
                for (int64_t i = 0; i < N; i++) {
                    if (G_cur[i] < hm) { hm = G_cur[i]; argmin_H = i; }
                }
                min_Hk = hm;
            }
        }

        /* 3. Exact rho(T_2^k) at fixed lambda = 2 (warm-started from c_prev) */
        double *c_cur = (double *)malloc((size_t)N * sizeof(double));
        if (!c_cur) { fprintf(stderr, "OOM c at k=%d\n", k); exit(1); }
        for (int64_t i = 0; i < N; i++) c_cur[i] = c_prev[i % M];
        free(c_prev);

        double t2_mn = 0.0, t2_mx = 2.0;
        int it_used = 0;
        for (int it = 1; it <= 5000; it++) {
            eval_T2(c_cur, wbuf, tmp, N, M, nthreads, &t2_mn, &t2_mx);
            scale_vec(tmp, N, 1.0 / tmp[0], nthreads);
            double *sw = c_cur; c_cur = tmp; tmp = sw;
            it_used = it;
            if (t2_mx - t2_mn < 1e-9 && it >= 25) break;
        }
        double rho_T2 = 0.5 * (t2_mn + t2_mx);

        /* Compare c_star_k against h_k: std(log(c_star/h)), corr(log c_star, log h), range(c_star/h) */
        double sum_d = 0.0, sum_d2 = 0.0, sum_lc = 0.0, sum_lh = 0.0, sum_lc2 = 0.0, sum_lh2 = 0.0, sum_lclh = 0.0;
        double rmin = 1e300, rmax = 0.0;
        for (int64_t i = 0; i < N; i++) {
            double lc = log(c_cur[i]);
            double lh = log(h_cur[i]);
            double d = lc - lh;
            sum_d += d; sum_d2 += d * d;
            sum_lc += lc; sum_lh += lh;
            sum_lc2 += lc * lc; sum_lh2 += lh * lh; sum_lclh += lc * lh;
            double rat = c_cur[i] / h_cur[i];
            if (rat < rmin) rmin = rat;
            if (rat > rmax) rmax = rat;
        }
        double invN = 1.0 / (double)N;
        double mean_d = sum_d * invN;
        double var_d = sum_d2 * invN - mean_d * mean_d;
        double std_log_ratio = (var_d > 0.0) ? sqrt(var_d) : 0.0;
        double mc = sum_lc * invN, mh = sum_lh * invN;
        double vc = sum_lc2 * invN - mc * mc, vh = sum_lh2 * invN - mh * mh;
        double corr_log = (vc > 0 && vh > 0) ? ((sum_lclh * invN - mc * mh) / sqrt(vc * vh)) : 1.0;

        char b3h[32], b3H[32];
        fmt_b3(argmin_h, k - 1, b3h);
        fmt_b3(argmin_H, k - 1, b3H);

        clock_gettime(CLOCK_MONOTONIC, &ts1);
        double sec = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);

        printf("ROW k=%d N=%lld mean_h=%.8f min_h=%.8f kmin_h=%.6f root_h=%.7f max_h=%.4f argmin_h=%s "
               "min_H=%.6f ces_H=%.6f rho_Hk=%.6f bestG_rho=%.6f best_th=%.2f argmin_H=%s "
               "rho_T2=%.8f it=%d rho_hk=%.6f std_lr=%.5f corr_log=%.5f rng_ch=%.3f "
               "Em1=%.5f Em2=%.5f Em4=%.4e Em8=%.4e Em16=%.4e Ep15=%.5f Ep2=%.5f "
               "q001=%.6f q01=%.6f q1=%.6f q5=%.6f q10=%.6f q50=%.6f sec=%.2f\n",
               k, (long long)N, hsum * invN, hmin, k * hmin, pow(hmin, 1.0 / k), hmax, b3h,
               min_Hk, 1.0 - 0.75 / min_Hk, rho_Hk, best_G_rho, best_theta, b3H,
               rho_T2, it_used, rho_hk_mn, std_log_ratio, corr_log, rmax / rmin,
               e_m1 * invN, e_m2 * invN, e_m4 * invN, e_m8 * invN, e_m16 * invN, e_p15 * invN, e_p2 * invN,
               qh[0], qh[1], qh[2], qh[3], qh[4], qh[5], sec);
        fflush(stdout);

        free(h_prev);
        free(tmp);
        free(wbuf);
        h_prev = h_cur;
        c_prev = c_cur;
    }

    free(h_prev);
    free(c_prev);
    for (int ti = 0; ti < NTH; ti++) if (G_prev[ti]) free(G_prev[ti]);
    return 0;
}
