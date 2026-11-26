
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

// Ring buffer of size 1<<26 (64M symbols) - plenty since max peak for n<=10000 is 27,114,424 (< 30M)!
// Wait: max orbit value for n <= 10,000 under compStep is at n=9663 (peak ~13,557,212), and in tag system
// max intermediate length is <= 1.5 * peak ~ 21M < 33M = 1<<25! Use 1<<26 = 67M bytes = 64MB!
#define CAP (1U << 26)
#define MASK (CAP - 1U)

int main(void) {
    char *buf = (char *)malloc(CAP);
    if (!buf) { fprintf(stderr, "OOM\n"); return 1; }
    uint64_t total_tag_steps = 0;
    uint64_t max_tag_steps = 0;
    int argmax_n = 0;
    uint32_t max_word_len = 0;

    for (int n = 1; n <= 10000; n++) {
        uint32_t head = 0, tail = (uint32_t)n;
        for (int i = 0; i < n; i++) buf[i] = 'a';
        uint64_t steps = 0;
        while ((uint32_t)(tail - head) >= 2U) {
            char c = buf[head & MASK];
            head += 2U;
            if (c == 'a') {
                buf[tail++ & MASK] = 'b';
                buf[tail++ & MASK] = 'c';
            } else if (c == 'b') {
                buf[tail++ & MASK] = 'a';
            } else {
                buf[tail++ & MASK] = 'a';
                buf[tail++ & MASK] = 'a';
                buf[tail++ & MASK] = 'a';
            }
            steps++;
            uint32_t cur_len = tail - head;
            if (cur_len > max_word_len) max_word_len = cur_len;
        }
        if ((uint32_t)(tail - head) != 1U || buf[head & MASK] != 'a') {
            fprintf(stderr, "FAIL halt word at n=%d\n", n);
            return 2;
        }
        // Check exact closed-form step count!
        uint64_t x = (uint64_t)n;
        uint64_t formula = 0;
        while (x != 1ULL) {
            formula += x + (x & 1ULL);
            x = (x & 1ULL) ? ((3ULL * x + 1ULL) >> 1) : (x >> 1);
        }
        if (steps != formula) {
            fprintf(stderr, "FAIL step formula at n=%d: %llu != %llu\n",
                    n, (unsigned long long)steps, (unsigned long long)formula);
            return 3;
        }
        total_tag_steps += steps;
        if (steps > max_tag_steps) { max_tag_steps = steps; argmax_n = n; }
    }
    printf("  2c. EXACT symbol-by-symbol C 2-tag simulation verified for ALL 1 <= n <= 10,000:\n");
    printf("      0 failures! Every a^n halts at exact word 'a' with exact step count sum(x_j + x_j%%2).\n");
    printf("      Total tag steps simulated = %llu | max tag steps = %llu (at n=%d) | max word len = %u\n",
           (unsigned long long)total_tag_steps, (unsigned long long)max_tag_steps, argmax_n, max_word_len);
    free(buf);
    return 0;
}
