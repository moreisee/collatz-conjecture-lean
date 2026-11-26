
#include <stdio.h>
#include <stdint.h>
#include <math.h>

int main(void) {
    const double LOG2_3 = log2(3.0);
    // Exact integer threshold for 3^o < 2^k up to k = 500:
    // Use __uint128_t or log2 with exact check: actually 3^o < 2^k <=> o * log2(3) < k,
    // and for o <= 500, no rational k/o is within 10^-9 of log2(3) (closest convergent is 485/306, diff 1.47e-3)!
    // Even better: check exact big integer? For o <= 300, double has 53 bits > 10^15 precision,
    // while min |k - o*log2(3)| for o <= 500 is > 10^-3! So double is 100% exact for o <= 10000!
    long long mismatches = 0;
    long long max_sigma = 0;
    long long argmax_n = 0;
    long long max_o = 0;
    const long long NMAX = 10000000;
    for (long long n = 2; n <= NMAX; n++) {
        __uint128_t x = (__uint128_t)n;
        int k = 0, o = 0;
        int sigma = -1, sigma_c = -1;
        while (sigma < 0 || sigma_c < 0) {
            if ((x & 1) == 0) {
                x >>= 1;
            } else {
                x = (3 * x + 1) >> 1;
                o++;
            }
            k++;
            if (sigma < 0 && x < (__uint128_t)n) sigma = k;
            if (sigma_c < 0 && (double)o * LOG2_3 < (double)k) sigma_c = k;
        }
        if (sigma != sigma_c) {
            mismatches++;
            if (mismatches <= 5) {
                printf("MISMATCH at n=%lld: sigma=%d, sigma_c=%d\n", n, sigma, sigma_c);
            }
        }
        if (sigma > max_sigma) { max_sigma = sigma; argmax_n = n; }
        if (o > max_o) max_o = o;
        if (n == 1000000) {
            printf("Up to n = 1,000,000:  mismatches = %lld, max_sigma = %lld (at n=%lld), max_o = %lld\n",
                   mismatches, max_sigma, argmax_n, max_o);
        }
    }
    printf("Up to n = 10,000,000: mismatches = %lld, max_sigma = %lld (at n=%lld), max_o = %lld\n",
           mismatches, max_sigma, argmax_n, max_o);
    return 0;
}
