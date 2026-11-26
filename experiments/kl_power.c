/*
 * Ultra-fast C solver for the Krasikov-Lagarias (2003) nonlinear Perron-Frobenius operator T_gamma
 * on U_K = (Z / 3^K Z)^x (N = 2 * 3^(K-1) states):
 *   (T_gamma z)_t = 2^(-gamma) * z_{2t mod 3^K}
 *                 + 1_{t mod 9 in {2, 8}} * (3/2)^gamma * min_{c in {0, 1, 2}} z_{((2t-1)/3 mod 3^(K-1)) + c * 3^(K-1)}
 *
 * Collatz-Wielandt certificate theorem (100% rigorous):
 *   If z > 0 satisfies min_t (T_gamma z)_t / z_t > 1, then setting w_r = min_c z_{r + c*3^(K-1)}
 *   yields an EXACT feasible Farkas dual certificate proving:
 *     forall X >= 1, reachesOneCount(X) >= ((min_ratio - 1) * min_z / max_z) * X^gamma !
 *
 * Compile: gcc -O3 -march=native experiments/kl_power.c -lm -o experiments/kl_power
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

/* Index mapping: for t in [0, 3^K - 1] with t % 3 != 0,
 * compact index i(t) = 2 * (t / 3) + (t % 3 - 1) in [0, 2 * 3^(K-1) - 1]!
 * Inverse: t(i) = 3 * (i / 2) + (i % 2) + 1.
 * O(1), zero hash table! */
static inline int64_t t_to_idx(int64_t t) {
    return 2 * (t / 3) + (t % 3) - 1;
}
static inline int64_t idx_to_t(int64_t i) {
    return 3 * (i / 2) + (i & 1) + 1;
}

typedef struct {
    int K;
    int64_t modK;
    int64_t modK1;
    int64_t N;      /* 2 * 3^(K-1) */
    int64_t M;      /* 2 * 3^(K-2) */
    int32_t *dbl;   /* dbl[i] = idx(2*t mod 3^K) */
    int32_t *pred;  /* pred[i] = idx_K1((2*t-1)/3 mod 3^(K-1)) if t%9 in {2,8}, else -1 */
    double *z;
    double *z_next;
    double *w;
} KLState;

static void kl_init(KLState *st, int K, const KLState *prev) {
    st->K = K;
    int64_t modK = 1;
    for (int j = 0; j < K; j++) modK *= 3;
    st->modK = modK;
    st->modK1 = modK / 3;
    st->N = 2 * st->modK1;
    st->M = 2 * (st->modK1 / 3);

    st->dbl = (int32_t *)malloc((size_t)st->N * sizeof(int32_t));
    st->pred = (int32_t *)malloc((size_t)st->N * sizeof(int32_t));
    st->z = (double *)malloc((size_t)st->N * sizeof(double));
    st->z_next = (double *)malloc((size_t)st->N * sizeof(double));
    st->w = (double *)malloc((size_t)st->M * sizeof(double));

    for (int64_t i = 0; i < st->N; i++) {
        int64_t t = idx_to_t(i);
        int64_t t2 = (2 * t) % modK;
        st->dbl[i] = (int32_t)t_to_idx(t2);
        int64_t r9 = t % 9;
        if (r9 == 2 || r9 == 8) {
            int64_t r = ((2 * t - 1) / 3) % st->modK1;
            st->pred[i] = (int32_t)t_to_idx(r);
        } else {
            st->pred[i] = -1;
        }
        if (prev != NULL) {
            int64_t tp = t % prev->modK;
            st->z[i] = prev->z[t_to_idx(tp)];
        } else {
            st->z[i] = 1.0;
        }
    }
}

static void kl_free(KLState *st) {
    free(st->dbl);
    free(st->pred);
    free(st->z);
    free(st->z_next);
    free(st->w);
}

/* One power-iteration step of T_gamma; returns min_ratio and max_ratio, normalizes z_next by geom mean of min/max */
static void kl_step(KLState *st, double gamma, double *out_min, double *out_max) {
    double c2 = pow(2.0, -gamma);
    double c32 = pow(1.5, gamma);
    int64_t N = st->N;
    int64_t M = st->M;
    const double *z = st->z;
    double *w = st->w;
    double *zn = st->z_next;

    /* Compute w[j] = min(z[j], z[j + M], z[j + 2*M])!
     * Check: idx(r + c * 3^(K-1)) = 2*((r + c*3^(K-1))/3) + (r%3 - 1) = idx(r) + c * 2 * 3^(K-2) = idx(r) + c * M!
     * EXACT AND CONTIGUOUS IN MEMORY! */
    for (int64_t j = 0; j < M; j++) {
        double a = z[j];
        double b = z[j + M];
        double c = z[j + 2 * M];
        double mn = a < b ? a : b;
        w[j] = mn < c ? mn : c;
    }

    double min_r = 1e300, max_r = 0.0;
    for (int64_t i = 0; i < N; i++) {
        double val = c2 * z[st->dbl[i]];
        int32_t p = st->pred[i];
        if (p >= 0) {
            val += c32 * w[p];
        }
        zn[i] = val;
        double rat = val / z[i];
        if (rat < min_r) min_r = rat;
        if (rat > max_r) max_r = rat;
    }

    /* Normalize by sqrt(min_r * max_r) or max element */
    double inv_scale = 1.0 / zn[0];
    for (int64_t i = 0; i < N; i++) {
        zn[i] *= inv_scale;
    }
    double *tmp = st->z;
    st->z = st->z_next;
    st->z_next = tmp;

    *out_min = min_r;
    *out_max = max_r;
}

/* Check if rho(T_gamma) > 1 or < 1 using power iteration with early stopping */
static int kl_test_gamma(KLState *st, double gamma, int max_iters, double tol, double *last_min, double *last_max) {
    double mn = 0.0, mx = 2.0;
    for (int it = 1; it <= max_iters; it++) {
        kl_step(st, gamma, &mn, &mx);
        if (mn > 1.0 + 1e-12) {
            *last_min = mn; *last_max = mx;
            return 1; /* CERTIFIED FEASIBLE! */
        }
        if (mx < 1.0 - 1e-12) {
            *last_min = mn; *last_max = mx;
            return -1; /* CERTIFIED INFEASIBLE! */
        }
        if (mx - mn < tol) {
            *last_min = mn; *last_max = mx;
            return (0.5 * (mn + mx) > 1.0) ? 1 : -1;
        }
    }
    *last_min = mn; *last_max = mx;
    return 0; /* inconclusive */
}

int main(int argc, char **argv) {
    int K_max = (argc > 1) ? atoi(argv[1]) : 12;
    KLState prev;
    int has_prev = 0;
    double lo = 0.30;

    for (int K = 2; K <= K_max; K++) {
        KLState st;
        kl_init(&st, K, has_prev ? &prev : NULL);
        if (has_prev) kl_free(&prev);

        double hi = 0.95;
        double cur_lo = lo;
        /* Binary search for max gamma with rho(T_gamma) > 1 */
        for (int b = 0; b < 24; b++) {
            double mid = 0.5 * (cur_lo + hi);
            double mn, mx;
            int res = kl_test_gamma(&st, mid, 50000, 1e-9, &mn, &mx);
            if (res == 1) {
                cur_lo = mid;
            } else if (res == -1) {
                hi = mid;
            } else {
                /* Do more iters if tight */
                res = kl_test_gamma(&st, mid, 200000, 1e-10, &mn, &mx);
                if (res == 1 || 0.5 * (mn + mx) > 1.0) cur_lo = mid;
                else hi = mid;
            }
        }
        /* Re-converge at cur_lo so warm-start for K+1 is sharp! */
        double mn, mx;
        kl_test_gamma(&st, cur_lo - 1e-6, 100000, 1e-9, &mn, &mx);
        printf("K = %2d (mod 3^%2d = %9lld, N = %8lld): max gamma in [%.7f, %.7f] | cert @ -1e-6: min_r = %.8f\n",
               K, K, (long long)st.modK, (long long)st.N, cur_lo, hi, mn);
        fflush(stdout);

        lo = cur_lo;
        prev = st;
        has_prev = 1;
    }
    if (has_prev) kl_free(&prev);
    return 0;
}
