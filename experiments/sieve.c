/*
 * Minimal-Counterexample Stopping-Time & Coalescence Sieve for Collatz (3n+1)
 *
 * Build: clang -O3 -march=native -o experiments/sieve experiments/sieve.c -lm
 * Usage: ./experiments/sieve [max_k_terras] [max_k_coal] [max_k_std]
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <stdbool.h>

typedef __uint128_t u128;

static u128 pow3[50];
static u128 pow2[70];

static void init_powers(void) {
    pow3[0] = 1;
    for (int i = 1; i < 50; i++) pow3[i] = pow3[i - 1] * 3;
    pow2[0] = 1;
    for (int i = 1; i < 70; i++) pow2[i] = pow2[i - 1] * 2;
}

static void print_u128(u128 x) {
    if (x == 0) { putchar('0'); return; }
    char buf[64];
    int len = 0;
    while (x > 0) {
        buf[len++] = '0' + (int)(x % 10);
        x /= 10;
    }
    for (int i = len - 1; i >= 0; i--) putchar(buf[i]);
}

static u128 t_acc_iter(u128 n, int steps) {
    for (int i = 0; i < steps; i++) {
        if ((n & 1) == 0) n >>= 1;
        else n = (3 * n + 1) >> 1;
    }
    return n;
}

typedef struct {
    bool found;
    int p;
    int e;
    u128 A_prime;
    u128 B_prime;
    u128 q_coal;
} CoalWitness;

static void dfs_inverse(
    int j, int o, u128 r,
    int p, int e, u128 cur_b,
    int max_e,
    CoalWitness *best
) {
    if (p >= 1) {
        u128 A_prime = pow2[p + e] * pow3[o - p];
        if (A_prime < pow2[j]) {
            u128 diff = pow2[j] - A_prime;
            u128 q_c = 0;
            if (cur_b >= r) {
                q_c = (cur_b - r) / diff + 1;
            }
            if (cur_b == 0 && q_c == 0) q_c = 1;
            if (!best->found || q_c < best->q_coal ||
                (q_c == best->q_coal && A_prime < best->A_prime)) {
                best->found = true;
                best->p = p;
                best->e = e;
                best->A_prime = A_prime;
                best->B_prime = cur_b;
                best->q_coal = q_c;
            }
            if (best->found && best->q_coal == 0) return;
        } else if (A_prime == pow2[j] && cur_b < r) {
            u128 q_c = (cur_b == 0) ? 1 : 0;
            if (!best->found || q_c < best->q_coal) {
                best->found = true;
                best->p = p;
                best->e = e;
                best->A_prime = A_prime;
                best->B_prime = cur_b;
                best->q_coal = q_c;
            }
            if (best->found && best->q_coal == 0) return;
        }
    }

    if (p >= o) return;
    if (o + e > j) return;
    if (o + e == j && cur_b == 0) return;

    if (cur_b % 3 == 2) {
        u128 next_b = (2 * cur_b - 1) / 3;
        dfs_inverse(j, o, r, p + 1, e, next_b, max_e, best);
        if (best->found && best->q_coal == 0) return;
    }

    if (cur_b % 3 != 0 && e < max_e && o + e + 1 <= j) {
        dfs_inverse(j, o, r, p, e + 1, 2 * cur_b, max_e, best);
    }
}

typedef struct {
    uint64_t r;
    uint8_t  o;
    u128     b;
} Node;

static void run_terras_tree(int max_k, bool use_coal, int max_e, bool verify_witnesses, bool show_examples) {
    if (!use_coal) {
        printf("=== Terras/Everett Stopping-Time Sieve (Accelerated T_acc, k=1..%d) ===\n", max_k);
        printf("%3s | %12s | %12s | %12s | %10s | %6s\n",
               "k", "2^k", "Surviving", "Elim_at_k", "Density", "MaxQ0");
    } else {
        printf("=== Minimal-Counterexample Sieve (Terras + Exact Inverse-Tree Coalescence max_e=%d, k=1..%d) ===\n", max_e, max_k);
        printf("%3s | %12s | %12s | %10s | %10s | %10s | %6s | %6s\n",
               "k", "2^k", "Surviving", "Elim_Drop", "Elim_Coal", "Density", "MaxQ0D", "MaxQ0C");
    }

    size_t cur_len = 1;
    Node *cur = (Node *)malloc(sizeof(Node));
    cur[0].r = 0;
    cur[0].o = 0;
    cur[0].b = 0;

    uint64_t verified_count = 0;
    uint64_t failed_verify = 0;

    for (int k = 1; k <= max_k; k++) {
        size_t next_cap = cur_len * 2 + 16;
        Node *next = (Node *)malloc(next_cap * sizeof(Node));
        if (!next) {
            fprintf(stderr, "OOM at k=%d (cur_len=%zu)\n", k, cur_len);
            free(cur);
            exit(1);
        }
        size_t next_len = 0;

        uint64_t elim_drop = 0;
        uint64_t elim_coal = 0;
        u128 max_q0_drop = 0;
        u128 max_q0_coal = 0;

        uint64_t bit = 1ULL << (k - 1);

        for (size_t i = 0; i < cur_len; i++) {
            Node parent = cur[i];
            for (int q_bit = 0; q_bit <= 1; q_bit++) {
                uint64_t r_new = parent.r + (q_bit ? bit : 0);
                u128 B = parent.b + (q_bit ? pow3[parent.o] : 0);
                uint8_t o_new;
                u128 b_new;
                if ((B & 1) == 0) {
                    o_new = parent.o;
                    b_new = B >> 1;
                } else {
                    o_new = parent.o + 1;
                    b_new = (3 * B + 1) >> 1;
                }

                if (pow3[o_new] < pow2[k]) {
                    elim_drop++;
                    u128 diff = pow2[k] - pow3[o_new];
                    u128 q0 = 0;
                    if (b_new >= r_new) {
                        q0 = (b_new - r_new) / diff + 1;
                    }
                    if (q0 > max_q0_drop) max_q0_drop = q0;
                    continue;
                }

                if (use_coal && o_new >= 1) {
                    CoalWitness w;
                    w.found = false;
                    w.q_coal = (u128)-1;
                    int eff_max_e = (max_e < 0) ? k : max_e;
                    dfs_inverse(k, o_new, r_new, 0, 0, b_new, eff_max_e, &w);
                    if (w.found) {
                        elim_coal++;
                        if (w.q_coal > max_q0_coal) max_q0_coal = w.q_coal;
                        if (verify_witnesses && k <= 18) {
                            // Verify T_acc^{p+e}(A' q + B') == T_acc^k(2^k q + r) and m(q) < n(q) for q = q_coal, q_coal+1, q_coal+2
                            for (u128 dq = 0; dq < 3; dq++) {
                                u128 q = w.q_coal + dq;
                                u128 n_val = pow2[k] * q + r_new;
                                u128 m_val = w.A_prime * q + w.B_prime;
                                u128 lhs = t_acc_iter(m_val, w.p + w.e);
                                u128 rhs = t_acc_iter(n_val, k);
                                if (lhs != rhs || m_val >= n_val || m_val < 1) {
                                    failed_verify++;
                                    fprintf(stderr, "VERIFY FAIL k=%d r=%llu q=%llu\n",
                                            k, (unsigned long long)r_new, (unsigned long long)q);
                                }
                            }
                            verified_count++;
                        }
                        if (show_examples && k <= 9) {
                            printf("  [Coal witness k=%d] n = %lluq + %llu -> T^%d(n) = ",
                                   k, (unsigned long long)(1ULL << k), (unsigned long long)r_new, k);
                            print_u128(pow3[o_new]);
                            printf("q + ");
                            print_u128(b_new);
                            printf(" == T^%d(", w.p + w.e);
                            print_u128(w.A_prime);
                            printf("q + ");
                            print_u128(w.B_prime);
                            printf(") [p=%d, e=%d, q0=%llu]\n",
                                   w.p, w.e, (unsigned long long)w.q_coal);
                        }
                        continue;
                    }
                }

                next[next_len].r = r_new;
                next[next_len].o = o_new;
                next[next_len].b = b_new;
                next_len++;
            }
        }

        double density = (double)next_len / (double)(1ULL << k);
        if (!use_coal) {
            printf("%3d | %12llu | %12zu | %12llu | %10.6f | %6llu\n",
                   k, (unsigned long long)(1ULL << k), next_len,
                   (unsigned long long)elim_drop, density,
                   (unsigned long long)max_q0_drop);
        } else {
            printf("%3d | %12llu | %12zu | %10llu | %10llu | %10.6f | %6llu | %6llu\n",
                   k, (unsigned long long)(1ULL << k), next_len,
                   (unsigned long long)elim_drop, (unsigned long long)elim_coal,
                   density,
                   (unsigned long long)max_q0_drop, (unsigned long long)max_q0_coal);
        }
        fflush(stdout);

        free(cur);
        cur = next;
        cur_len = next_len;
    }

    if (use_coal && verify_witnesses) {
        printf("Verified %llu coalescence witnesses (k<=18): %llu failures.\n",
               (unsigned long long)verified_count, (unsigned long long)failed_verify);
    }
    free(cur);
}

int main(int argc, char **argv) {
    init_powers();
    int max_k_terras = 28;
    int max_k_coal = 28;
    if (argc >= 2) max_k_terras = atoi(argv[1]);
    if (argc >= 3) max_k_coal = atoi(argv[2]);

    run_terras_tree(max_k_terras, false, 0, false, false);
    printf("\n");
    run_terras_tree(max_k_coal, true, -1, true, true);
    return 0;
}
