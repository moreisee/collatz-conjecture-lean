#!/usr/bin/env python3
"""
Report HJ (§11.222): UNIVERSAL q-BASE HAAGERUP-LARSEN SINGLE-RING LAW (q = 2, 3, 4, 5) & PERIODIC SCHUR AT
  p = 65,537 / KS = 0.022, ROUTE-C 1,230,000 CASES (a = 372,787 SCALE70!), d = +88 S_600, m <= 115/176, DR <= 799!
  [HJ1] Universal q-Base Haagerup-Larsen CDF F_q(r) = 1/(1 - r^2) - 1/(((q+1)/(q-1))^2 r^2 - 1) on
        [r_in = (q - 1)/sqrt(q^2 + 1), r_out = sqrt((q - 1)/(q + 1))]:
        - Verifies exact closed-form quantiles Q_q(t) & moments E_q[r^2], E_q[r^4] against 200k-pt quadrature
          (< 1e-11) for q in {2, 3, 4, 5}, plus dense (31x31) matrix cross-verification (< 1e-14).
        - Explains p = 1,009 a = 3 resonance (ord_{1009}(3) = 168 = L/3 -> sh = 447, gcd = 3, 218/1008 < r_in),
          tests p = 65,537 (L = 32, d = 1, s = 2,048) for a in {3, 5, 7} via exact C Periodic Complex Schur
          (Bojanczyk-Golub-Van Dooren, hitting E[r^2] ~ 0.2528 at the 1/32 L-quantization floor), and drives
          q = 2, 3, 4, 5 KS down to D_KS = 0.02226 / 0.02310 / 0.02641 / 0.02222 across large d*L primes!
  [HJ2] ROUTE-C [370,003..410,001] -> 1,230,000 CASES / 205,000 ODD MODULI (+ a = 352,483 & 372,787 ANATOMY!):
        - Dissects the first two SCALE65 breaches: a = 352,483 (q_{61} ~ 1.495e29, a_{62} = 11,599) and new
          a = 372,787 (q_{69} ~ 5.601e28, a_{70} = 680,848, gap_log = 1.818e-35 << unc65 = 1.638e-34)!
        - Closes 20,000/20,000 moduli (120,000 cases: 0 non-{1}, 0 {1}; 0 > SCALE70 across all 205,000 mod!).
  [HJ3] First Explicit d = +88 Witness (S_{600}, 704-bit Beam):
        - Verifies S_8 lock-in {39, 71, 103, 111} mod 128 ({7, 39, 47} mod 64) & finds K = 600 (o = 380,
          600/88 = 6.8182) at 39 mod 128, verified exact (c1 - c2 = 88 * 3^380) at off = 0 & 2^{650}!
  [HJ4] High-m & DR Extensions: m = 111..115 [5..31] (closing <= 115), m = 171..176 [3..1,001] (closing <= 176),
        & DR [751..799] (<= 250) (50/50 EMPTY, closing [21..799]!).
"""

import os
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"

from concurrent.futures import ThreadPoolExecutor
import ctypes
from decimal import Decimal, getcontext
import math
import subprocess
import tempfile
import time
import numpy as np

t0 = time.perf_counter()
getcontext().prec = 100
ln2_100 = Decimal(2).ln()
SCALE60 = 10 ** 60
L2_60, U2_60 = int(ln2_100 * SCALE60) - 5, int(ln2_100 * SCALE60) + 5
SCALE65 = 10 ** 65
L2_65, U2_65 = int(ln2_100 * SCALE65) - 5, int(ln2_100 * SCALE65) + 5
SCALE70 = 10 ** 70
L2_70, U2_70 = int(ln2_100 * SCALE70) - 5, int(ln2_100 * SCALE70) + 5

getcontext().prec = 75
ln2 = Decimal(2).ln()
log2_f = float(ln2)
c4_global = 4.0 / log2_f

print("=" * 120)
print("REPORT HJ: q-BASE HAAGERUP-LARSEN (q=2..5, PQR@65k, D_KS~0.022), ROUTE-C 1.23M (SCALE70@372,787), d=+88 S_600, m<=115/176, DR<=799")
print("=" * 120)


# =============================================================================
# /tmp C KERNELS: [HJ1] PERIODIC SCHUR, [HJ2] 3-STAGE SCALE70, [HJ3] u704 BEAM, [HJ4] CENSUS + DR
# =============================================================================
C_HJ_SRC = r"""
#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

// ---------------- [HJ1] PERIODIC COMPLEX SCHUR (BOJANCZYK-GOLUB-VAN DOOREN) ----------------
typedef struct { double re, im; } c128;
static inline c128 cmul(c128 a, c128 b) { return (c128){a.re*b.re - a.im*b.im, a.re*b.im + a.im*b.re}; }
static inline c128 conjc(c128 a) { return (c128){a.re, -a.im}; }
static inline double cabs2(c128 a) { return a.re*a.re + a.im*a.im; }
static inline c128 cadd(c128 a, c128 b) { return (c128){a.re+b.re, a.im+b.im}; }
static inline c128 csub(c128 a, c128 b) { return (c128){a.re-b.re, a.im-b.im}; }

static inline void cgivens(c128 x, c128 y, double *c_out, c128 *s_out) {
    double ax = hypot(x.re, x.im), ay = hypot(y.re, y.im);
    if (ay == 0.0) { *c_out = 1.0; *s_out = (c128){0.0, 0.0}; return; }
    if (ax == 0.0) { *c_out = 0.0; *s_out = (c128){y.re / ay, -y.im / ay}; return; }
    double r = hypot(ax, ay);
    *c_out = ax / r;
    c128 xunit = {x.re / ax, x.im / ax}, cy = conjc(y);
    *s_out = (c128){(xunit.re*cy.re - xunit.im*cy.im)/r, (xunit.re*cy.im + xunit.im*cy.re)/r};
}
static inline void apply_left(c128 *M, int n, int r0, int r1, int cmin, double c, c128 s) {
    c128 cs = conjc(s);
    for (int col = cmin; col < n; col++) {
        c128 a = M[r0 * n + col], b = M[r1 * n + col];
        M[r0 * n + col] = (c128){c * a.re + s.re * b.re - s.im * b.im, c * a.im + s.re * b.im + s.im * b.re};
        M[r1 * n + col] = (c128){-cs.re * a.re + cs.im * a.im + c * b.re, -cs.re * a.im - cs.im * a.re + c * b.im};
    }
}
static inline void apply_right(c128 *M, int n, int c0, int c1, int rmax, double c, c128 s) {
    c128 cs = conjc(s);
    for (int row = 0; row <= rmax; row++) {
        c128 a = M[row * n + c0], b = M[row * n + c1];
        M[row * n + c0] = (c128){c * a.re + cs.re * b.re - cs.im * b.im, c * a.im + cs.re * b.im + cs.im * b.re};
        M[row * n + c1] = (c128){-s.re * a.re + s.im * a.im + c * b.re, -s.re * a.im - s.im * a.re + c * b.im};
    }
}
int periodic_schur_mags(c128 *mats, int n, int s, double *out_mags) {
    int n2 = n * n;
    for (int j = 0; j < n - 1; j++) {
        for (int k = 1; k < s; k++) {
            c128 *Ak = mats + (size_t)k * n2;
            c128 *An = mats + (size_t)((k + 1 == s) ? 0 : k + 1) * n2;
            for (int i = n - 1; i >= j + 1; i--) {
                double c; c128 sg;
                cgivens(Ak[(i - 1) * n + j], Ak[i * n + j], &c, &sg);
                apply_left(Ak, n, i - 1, i, j, c, sg);
                Ak[i * n + j] = (c128){0.0, 0.0};
                apply_right(An, n, i - 1, i, n - 1, c, sg);
            }
        }
        c128 *A0 = mats, *A1 = mats + n2;
        for (int i = n - 1; i >= j + 2; i--) {
            double c; c128 sg;
            cgivens(A0[(i - 1) * n + j], A0[i * n + j], &c, &sg);
            apply_left(A0, n, i - 1, i, j, c, sg);
            A0[i * n + j] = (c128){0.0, 0.0};
            apply_right(A1, n, i - 1, i, n - 1, c, sg);
        }
    }
    int hi = n - 1, total_it = 0, no_prog = 0;
    while (hi > 0 && total_it < 100 * n) {
        int lo = 0;
        for (int i = hi; i > 0; i--) {
            double h_sub = hypot(mats[i * n + (i - 1)].re, mats[i * n + (i - 1)].im);
            double a = hypot(mats[(i - 1) * n + (i - 1)].re, mats[(i - 1) * n + (i - 1)].im);
            double b = hypot(mats[i * n + i].re, mats[i * n + i].im);
            if (h_sub <= 1e-13 * (a + b + 1e-300)) {
                mats[i * n + (i - 1)] = (c128){0.0, 0.0};
                lo = i; break;
            }
        }
        if (lo == hi) { hi--; no_prog = 0; continue; }
        int m0 = hi - 1, m1 = hi;
        c128 M00 = mats[m0 * n + m0], M01 = mats[m0 * n + m1], M10 = mats[m1 * n + m0], M11 = mats[m1 * n + m1];
        c128 U00 = mats[lo * n + lo], U10 = mats[(lo + 1) * n + lo];
        double log_M = 0.0, log_U = 0.0;
        for (int k = 1; k < s; k++) {
            const c128 *Ak = mats + (size_t)k * n2;
            c128 a00 = Ak[m0 * n + m0], a01 = Ak[m0 * n + m1], a11 = Ak[m1 * n + m1];
            c128 N00 = cadd(cmul(a00, M00), cmul(a01, M10)), N01 = cadd(cmul(a00, M01), cmul(a01, M11));
            c128 N10 = cmul(a11, M10), N11 = cmul(a11, M11);
            M00 = N00; M01 = N01; M10 = N10; M11 = N11;
            double sm = sqrt(fmax(fmax(cabs2(M00), cabs2(M01)), fmax(cabs2(M10), cabs2(M11))));
            if (sm > 0.0) { double inv = 1.0/sm; M00.re*=inv; M00.im*=inv; M01.re*=inv; M01.im*=inv; M10.re*=inv; M10.im*=inv; M11.re*=inv; M11.im*=inv; log_M += log(sm); }
            c128 b00 = Ak[lo * n + lo], b01 = Ak[lo * n + lo + 1], b11 = Ak[(lo + 1) * n + lo + 1];
            c128 V0 = cadd(cmul(b00, U00), cmul(b01, U10)), V1 = cmul(b11, U10);
            U00 = V0; U10 = V1;
            double su = hypot(hypot(U00.re, U00.im), hypot(U10.re, U10.im));
            if (su > 0.0) { double inv = 1.0/su; U00.re*=inv; U00.im*=inv; U10.re*=inv; U10.im*=inv; log_U += log(su); }
        }
        c128 tr = cadd(M00, M11);
        c128 disc = csub(cmul(csub(M00, M11), csub(M00, M11)), (c128){-4.0*(M01.re*M10.re - M01.im*M10.im), -4.0*(M01.re*M10.im + M01.im*M10.re)});
        double r_d = hypot(disc.re, disc.im);
        c128 sq = (r_d == 0.0) ? (c128){0,0} : (disc.re >= 0.0 ? (c128){sqrt(0.5*(r_d+disc.re)), 0.5*disc.im/sqrt(0.5*(r_d+disc.re))} : (c128){fabs(disc.im)/(2.0*sqrt(0.5*(r_d-disc.re))), (disc.im>=0?1.0:-1.0)*sqrt(0.5*(r_d-disc.re))});
        c128 l1 = {0.5*(tr.re+sq.re), 0.5*(tr.im+sq.im)}, l2 = {0.5*(tr.re-sq.re), 0.5*(tr.im-sq.im)};
        c128 lam = (cabs2(csub(l1, M11)) < cabs2(csub(l2, M11))) ? l1 : l2;
        if (no_prog % 10 == 9) lam = (c128){0.75 * (fabs(M11.re) + fabs(M11.im)), 0.65 * fabs(M11.re - M11.im)};
        double dl = log_M - log_U;
        c128 x, y = U10;
        if (dl < -700.0) x = U00;
        else if (dl > 700.0) { x = (c128){-lam.re, -lam.im}; y = (c128){0.0, 0.0}; }
        else { double f = exp(dl); x = (c128){U00.re - f * lam.re, U00.im - f * lam.im}; }
        double c; c128 sg;
        cgivens(x, y, &c, &sg);
        apply_left(mats + (size_t)(s - 1) * n2, n, lo, lo + 1, lo, c, sg);
        apply_right(mats, n, lo, lo + 1, (lo + 2 <= hi) ? lo + 2 : hi, c, sg);
        for (int r = lo; r < hi; r++) {
            if (r > lo) {
                c128 *A0 = mats, *A1 = mats + n2;
                cgivens(A0[r * n + (r - 1)], A0[(r + 1) * n + (r - 1)], &c, &sg);
                apply_left(A0, n, r, r + 1, r - 1, c, sg);
                A0[(r + 1) * n + (r - 1)] = (c128){0.0, 0.0};
                apply_right(A1, n, r, r + 1, r + 1, c, sg);
                for (int k = 1; k < s; k++) {
                    c128 *Ak = mats + (size_t)k * n2;
                    c128 *An = mats + (size_t)((k + 1 == s) ? 0 : k + 1) * n2;
                    cgivens(Ak[r * n + r], Ak[(r + 1) * n + r], &c, &sg);
                    apply_left(Ak, n, r, r + 1, r, c, sg);
                    Ak[(r + 1) * n + r] = (c128){0.0, 0.0};
                    int rmax = (k + 1 == s) ? ((r + 2 <= hi) ? r + 2 : hi) : (r + 1);
                    apply_right(An, n, r, r + 1, rmax, c, sg);
                }
            } else {
                for (int k = s - 1; k >= 1; k--) {
                    c128 *Ak = mats + (size_t)k * n2;
                    c128 *Ap = mats + (size_t)(k - 1) * n2;
                    c128 a_e = Ak[(lo + 1) * n + lo], b_e = Ak[(lo + 1) * n + (lo + 1)];
                    cgivens(conjc(b_e), (c128){-a_e.re, a_e.im}, &c, &sg);
                    c128 sg2 = conjc(sg);
                    apply_right(Ak, n, lo, lo + 1, lo + 1, c, sg2);
                    Ak[(lo + 1) * n + lo] = (c128){0.0, 0.0};
                    apply_left(Ap, n, lo, lo + 1, lo, c, sg2);
                }
            }
        }
        total_it++; no_prog++;
    }
    for (int i = 0; i < n; i++) {
        double lsum = 0.0;
        for (int k = 0; k < s; k++) {
            c128 d = mats[(size_t)k * n2 + i * n + i];
            double ad = hypot(d.re, d.im);
            lsum += log(ad > 1e-300 ? ad : 1e-300);
        }
        out_mags[i] = exp(lsum / s);
    }
    return total_it;
}

// ---------------- [HJ2] MT u256/u384/u1536 3-STAGE ROUTE-C SOLVER ----------------
typedef struct { uint64_t w[4]; } u256;
typedef struct { uint64_t w[6]; } u384;
typedef struct { uint64_t w[24]; } u1536;

static inline int u256_iszero(u256 a) { return (a.w[0]|a.w[1]|a.w[2]|a.w[3]) == 0; }
static inline int u256_ge(u256 a, u256 b) {
    for (int i = 3; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] > b.w[i];
    return 1;
}
static inline u256 u256_sub(u256 a, u256 b) {
    uint64_t bor = 0;
    for (int i = 0; i < 4; i++) {
        __uint128_t ai = a.w[i], bi = (__uint128_t)b.w[i] + bor;
        if (ai >= bi) { a.w[i] = (uint64_t)(ai - bi); bor = 0; }
        else { a.w[i] = (uint64_t)((((__uint128_t)1 << 64) + ai) - bi); bor = 1; }
    }
    return a;
}
static inline u256 u256_shl1(u256 a) {
    for (int i = 3; i > 0; i--) a.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63);
    a.w[0] <<= 1; return a;
}
static uint64_t u256_divmod(u256 num, u256 den, u256 *rem_out) {
    u256 q = {{0,0,0,0}}, rem = {{0,0,0,0}};
    int msb = 255;
    while (msb >= 0 && !((num.w[msb >> 6] >> (msb & 63)) & 1)) msb--;
    for (int i = msb; i >= 0; i--) {
        rem = u256_shl1(rem); rem.w[0] |= (num.w[i >> 6] >> (i & 63)) & 1;
        if (u256_ge(rem, den)) { rem = u256_sub(rem, den); q.w[i >> 6] |= 1ULL << (i & 63); }
    }
    *rem_out = rem; return q.w[0];
}
static inline int u384_ge(u384 a, u384 b) {
    for (int i = 5; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] > b.w[i];
    return 1;
}
static inline u384 u384_sub(u384 a, u384 b) {
    uint64_t bor = 0;
    for (int i = 0; i < 6; i++) {
        __uint128_t ai = a.w[i], bi = (__uint128_t)b.w[i] + bor;
        if (ai >= bi) { a.w[i] = (uint64_t)(ai - bi); bor = 0; }
        else { a.w[i] = (uint64_t)((((__uint128_t)1 << 64) + ai) - bi); bor = 1; }
    }
    return a;
}
static inline u384 mul_u128_u256_to_u384(__uint128_t x, u256 y) {
    uint64_t x0 = (uint64_t)x, x1 = (uint64_t)(x >> 64);
    u384 r = {{0,0,0,0,0,0}}; __uint128_t c = 0;
    for (int j = 0; j < 4; j++) { c += (__uint128_t)x0 * y.w[j]; r.w[j] = (uint64_t)c; c >>= 64; }
    r.w[4] = (uint64_t)c; c = 0;
    for (int j = 0; j < 4; j++) { c += (__uint128_t)r.w[j + 1] + (__uint128_t)x1 * y.w[j]; r.w[j + 1] = (uint64_t)c; c >>= 64; }
    r.w[5] = (uint64_t)c; return r;
}
static inline u384 u384_add(u384 a, u384 b) {
    __uint128_t c = 0;
    for (int i = 0; i < 6; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static double u384_to_double(u384 a) {
    double r = 0.0, s = 1.0;
    for (int i = 0; i < 6; i++) { r += (double)a.w[i] * s; s *= 18446744073709551616.0; }
    return r;
}
static inline u1536 pow4_u384(u384 a) {
    uint64_t t[12] = {0};
    for (int i = 0; i < 6; i++) {
        __uint128_t c = 0;
        for (int j = 0; j < 6; j++) { c += (__uint128_t)t[i + j] + (__uint128_t)a.w[i] * a.w[j]; t[i + j] = (uint64_t)c; c >>= 64; }
        t[i + 6] += (uint64_t)c;
    }
    u1536 r; memset(&r, 0, sizeof(r));
    for (int i = 0; i < 12; i++) {
        __uint128_t c = 0;
        for (int j = 0; j < 12; j++) {
            c += (__uint128_t)r.w[i + j] + (__uint128_t)t[i] * t[j];
            r.w[i + j] = (uint64_t)c; c >>= 64;
        }
        if (i + 12 < 24) r.w[i + 12] += (uint64_t)c;
    }
    return r;
}
static inline int u1536_gt_shl(const u1536 *n4, const u1536 *d4, int sh) {
    int ws = sh >> 6, bs = sh & 63;
    for (int i = 23; i >= 0; i--) {
        int si = i - ws; uint64_t dv = 0;
        if (si >= 0 && si < 24) {
            dv = d4->w[si] << bs;
            if (bs > 0 && si - 1 >= 0) dv |= d4->w[si - 1] >> (64 - bs);
        }
        if (n4->w[i] != dv) return n4->w[i] > dv;
    }
    return 0;
}
static inline int u1536_bitlen(const u1536 *a) {
    for (int i = 23; i >= 0; i--) if (a->w[i]) return i * 64 + (64 - __builtin_clzll(a->w[i]));
    return 0;
}

typedef struct { __uint128_t en, pL, qL, pR, qR; u384 gL, gR; double rL, rR; } Cand;
typedef struct { int32_t lo, idx; __uint128_t en; } BrC;
static int cmp_brc(const void *a, const void *b) {
    const BrC *x = (const BrC *)a, *y = (const BrC *)b;
    if (x->lo != y->lo) return (x->lo < y->lo) ? -1 : 1;
    if (x->en != y->en) return (x->en > y->en) ? -1 : 1;
    return 0;
}
static int solve_cands_full(
    const Cand *cands, int nc, __uint128_t k0, double alp_f, u256 SCALE, double c4,
    __uint128_t *out_ks, int32_t *out_e, int32_t *out_br, __uint128_t *out_qm
) {
    BrC brs[2048]; int32_t ch_idx[3][64], ch_lo[3][64], ch_n[3];
    int32_t Dnums[3] = { 100, (int32_t)ceil((1.0 + alp_f) * 100.0), (int32_t)ceil((1.0 + alp_f + alp_f * alp_f) * 100.0) };
    for (int mi = 2; mi >= 0; mi--) {
        int m = mi + 1, Dnum = Dnums[mi], nb = 0;
        for (int i = 0; i < nc; i++) {
            __uint128_t en128 = cands[i].en;
            double en = (en128 < 100000000ULL) ? (double)en128 : 1e8;
            if (en * 400.0 < (double)Dnum) continue;
            double mrL = m * cands[i].rL, mrR = m * cands[i].rR;
            int bL = 0; if (mrL > 1.0) { int exp; frexp(mrL, &exp); bL = exp + 1; }
            int bR = 0; { int exp; frexp(mrR + 1.0, &exp); bR = exp + 1; }
            int e1 = 4 * (bL > bR ? bL : bR);
            double hi_d = (double)((e1 * Dnum) / 400 + 4);
            int32_t hi = (en < hi_d) ? (int32_t)en : (int32_t)hi_d;
            if (hi <= 0) continue;
            int32_t eL_hi = (mrL > hi) ? (int32_t)ceil(c4 * log(mrL / hi) + 1e-12) : 0;
            int32_t eR_hi = (int32_t)ceil(c4 * log(1.0 + mrR / hi) + 1e-12);
            int32_t em_hi = (eL_hi > eR_hi) ? eL_hi : eR_hi;
            if ((int64_t)em_hi * Dnum > (int64_t)400 * hi) continue;
            int32_t lo = ((em_hi * Dnum + 399) / 400); if (lo < 1) lo = 1;
            int32_t hi_b = hi;
            if (lo < hi_b) {
                int32_t eL_lo = (mrL > lo) ? (int32_t)ceil(c4 * log(mrL / lo) + 1e-12) : 0;
                int32_t eR_lo = (int32_t)ceil(c4 * log(1.0 + mrR / lo) + 1e-12);
                int32_t em_lo = (eL_lo > eR_lo) ? eL_lo : eR_lo;
                if ((int64_t)em_lo * Dnum <= (int64_t)400 * lo) hi_b = lo;
            }
            while (lo < hi_b) {
                int32_t mid = (lo + hi_b) >> 1;
                int32_t eL = (mrL > mid) ? (int32_t)ceil(c4 * log(mrL / mid) + 1e-12) : 0;
                int32_t eR = (int32_t)ceil(c4 * log(1.0 + mrR / mid) + 1e-12);
                int32_t em = (eL > eR) ? eL : eR;
                if ((int64_t)em * Dnum <= (int64_t)400 * mid) hi_b = mid;
                else lo = mid + 1;
            }
            brs[nb++] = (BrC){lo, i, en128};
        }
        if (nb == 0) return 0;
        qsort(brs, nb, sizeof(BrC), cmp_brc);
        __uint128_t cur_end = 0; int has_cur = 0, best_st = -1;
        for (int j = 0; j < nb; j++) {
            if (!has_cur || (__uint128_t)brs[j].lo > cur_end + 1) { best_st = brs[j].lo; cur_end = brs[j].en; has_cur = 1; }
            else if (brs[j].en > cur_end) cur_end = brs[j].en;
            if (cur_end >= k0) break;
        }
        if (!has_cur || cur_end < k0) return 0;
        out_ks[mi] = (__uint128_t)(best_st - 1);
        __uint128_t cur = (__uint128_t)best_st;
        int bi = 0, nch = 0, best_lo = 0, best_idx = -1; __uint128_t best_e = 0;
        while (cur <= k0) {
            while (bi < nb && (__uint128_t)brs[bi].lo <= cur) {
                if (best_idx < 0 || brs[bi].en > best_e) { best_e = brs[bi].en; best_lo = brs[bi].lo; best_idx = brs[bi].idx; }
                bi++;
            }
            if (best_idx < 0 || nch >= 64) return 0;
            ch_lo[mi][nch] = best_lo; ch_idx[mi][nch] = best_idx; nch++;
            cur = best_e + 1;
        }
        ch_n[mi] = nch;
    }
    int32_t loc_e = 0, loc_br = 0; __uint128_t loc_qm = 0;
    for (int mi = 0; mi < 3; mi++) {
        int m = mi + 1, Dnum = Dnums[mi], nch = ch_n[mi];
        __uint128_t qm = 0;
        for (int j = 0; j < nch; j++) {
            uint64_t lo_b = (uint64_t)ch_lo[mi][j];
            const Cand *cd = &cands[ch_idx[mi][j]];
            u384 nL = mul_u128_u256_to_u384((__uint128_t)m * cd->qL, SCALE);
            u384 dL; memset(&dL, 0, sizeof(dL));
            { __uint128_t c = 0; for (int k = 0; k < 5; k++) { c += (__uint128_t)lo_b * cd->gL.w[k]; dL.w[k] = (uint64_t)c; c >>= 64; } dL.w[5] = (uint64_t)(c + (__uint128_t)lo_b * cd->gL.w[5]); }
            u1536 nL4 = pow4_u384(nL), dL4 = pow4_u384(dL);
            int eL = u1536_bitlen(&nL4) - u1536_bitlen(&dL4) - 1; if (eL < 0) eL = 0;
            while (u1536_gt_shl(&nL4, &dL4, eL)) eL++;
            u384 dR; memset(&dR, 0, sizeof(dR));
            { __uint128_t c = 0; for (int k = 0; k < 5; k++) { c += (__uint128_t)lo_b * cd->gR.w[k]; dR.w[k] = (uint64_t)c; c >>= 64; } dR.w[5] = (uint64_t)(c + (__uint128_t)lo_b * cd->gR.w[5]); }
            u384 nR = u384_add(dR, mul_u128_u256_to_u384((__uint128_t)m * cd->qR, SCALE));
            u1536 nR4 = pow4_u384(nR), dR4 = pow4_u384(dR);
            int eR = u1536_bitlen(&nR4) - u1536_bitlen(&dR4) - 1; if (eR < 0) eR = 0;
            while (u1536_gt_shl(&nR4, &dR4, eR)) eR++;
            int mx = (eL > eR) ? eL : eR;
            if ((int64_t)mx * Dnum > (int64_t)400 * (int64_t)lo_b) return 0;
            if (mx > loc_e) loc_e = mx;
            if (cd->qL > qm) qm = cd->qL;
            if (cd->qR > qm) qm = cd->qR;
        }
        if (nch > loc_br) loc_br = nch;
        if (m == 1 && qm > loc_qm) loc_qm = qm;
    }
    *out_e = loc_e; *out_br = loc_br; *out_qm = loc_qm;
    return 1;
}
static inline int add_cand(
    Cand *buf, int nc, __uint128_t pL, __uint128_t qL, __uint128_t pR, __uint128_t qR,
    u256 La, u256 Ua, u256 L2, u256 U2, u256 SCALE, __uint128_t *max_en
) {
    u384 a1 = mul_u128_u256_to_u384(qL, La), b1 = mul_u128_u256_to_u384(pL, U2);
    if (!u384_ge(a1, b1)) return nc;
    u384 gL = u384_sub(a1, b1);
    if ((gL.w[0]|gL.w[1]|gL.w[2]|gL.w[3]|gL.w[4]|gL.w[5]) == 0) return nc;
    u384 a2 = mul_u128_u256_to_u384(pR, L2), b2 = mul_u128_u256_to_u384(qR, Ua);
    if (!u384_ge(a2, b2)) return nc;
    u384 gR = u384_sub(a2, b2);
    if ((gR.w[0]|gR.w[1]|gR.w[2]|gR.w[3]|gR.w[4]|gR.w[5]) == 0) return nc;
    __uint128_t en = qL + qR - 1;
    if (en > *max_en) *max_en = en;
    double rL = u384_to_double(mul_u128_u256_to_u384(qL, SCALE)) / u384_to_double(gL);
    double rR = u384_to_double(mul_u128_u256_to_u384(qR, SCALE)) / u384_to_double(gR);
    buf[nc++] = (Cand){en, pL, qL, pR, qR, gL, gR, rL, rR};
    return nc;
}
typedef struct {
    int32_t tid, n_thr, N;
    const uint32_t *as; const uint64_t *packed; const double *alpf;
    u256 L2_60, U2_60, S60, L2_65, U2_65, S65, L2_70, U2_70, S70;
    double c4;
    uint64_t *out_ks, *out_km, *out_kp, *out_ai, *out_qm_lo, *out_qm_hi;
    int32_t *out_flags, *out_e, *out_br;
} RCArg;

static void *rc_worker(void *vp) {
    RCArg *arg = (RCArg *)vp;
    Cand *buf = (Cand *)malloc(2048 * sizeof(Cand));
    u256 den240 = {{0,0,0,1ULL<<48}}, p200 = {{200,0,0,0}};
    for (int i = arg->tid; i < arg->N; i += arg->n_thr) {
        uint32_t a = arg->as[i];
        int Ba = 32 - __builtin_clz(a), Ea = 40 + 3 * Ba;
        __uint128_t k0 = (((__uint128_t)1) << Ea) - 1, q_stop = k0 * 10;
        const uint64_t *pk = arg->packed + (size_t)i * 16;
        u256 alp = {{pk[0], pk[1], pk[2], pk[3]}};
        u256 base60 = {{pk[4], pk[5], pk[6], pk[7]}}, base65 = {{pk[8], pk[9], pk[10], pk[11]}}, base70 = {{pk[12], pk[13], pk[14], pk[15]}};
        u256 La60 = u256_sub(base60, p200), Ua60 = base60;
        { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua60.w[w]; Ua60.w[w] = (uint64_t)c; c >>= 64; } }
        u256 La65 = u256_sub(base65, p200), Ua65 = base65;
        { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua65.w[w]; Ua65.w[w] = (uint64_t)c; c >>= 64; } }
        u256 La70 = u256_sub(base70, p200), Ua70 = base70;
        { __uint128_t c = 200; for (int w = 0; w < 4 && c; w++) { c += Ua70.w[w]; Ua70.w[w] = (uint64_t)c; c >>= 64; } }

        uint64_t a_cf[95]; __uint128_t p_cf[95], q_cf[95];
        u256 rem, num = alp, den = den240;
        a_cf[0] = u256_divmod(num, den, &rem); num = den; den = rem;
        a_cf[1] = u256_divmod(num, den, &rem);
        p_cf[0] = a_cf[0]; q_cf[0] = 1;
        p_cf[1] = (__uint128_t)a_cf[0] * a_cf[1] + 1; q_cf[1] = a_cf[1];
        int len_cf = 2; uint64_t max_ai = a_cf[1];
        while (len_cf < 95 && !u256_iszero(rem)) {
            num = den; den = rem; uint64_t ai = u256_divmod(num, den, &rem);
            a_cf[len_cf] = ai;
            p_cf[len_cf] = (__uint128_t)ai * p_cf[len_cf - 1] + p_cf[len_cf - 2];
            q_cf[len_cf] = (__uint128_t)ai * q_cf[len_cf - 1] + q_cf[len_cf - 2];
            if (q_cf[len_cf] <= q_stop && ai > max_ai) max_ai = ai;
            len_cf++;
            if (q_cf[len_cf - 1] > q_stop) break;
        }
        arg->out_ai[i] = max_ai;

        int flags = 0; __uint128_t ks[3] = {0,0,0}, qm = 0; int32_t le = 0, lbr = 0;
        double alp_f = arg->alpf[i];
        for (int stg = 0; stg < 3; stg++) {
            u256 La = (stg == 0) ? La60 : ((stg == 1) ? La65 : La70);
            u256 Ua = (stg == 0) ? Ua60 : ((stg == 1) ? Ua65 : Ua70);
            u256 L2 = (stg == 0) ? arg->L2_60 : ((stg == 1) ? arg->L2_65 : arg->L2_70);
            u256 U2 = (stg == 0) ? arg->U2_60 : ((stg == 1) ? arg->U2_65 : arg->U2_70);
            u256 SC = (stg == 0) ? arg->S60 : ((stg == 1) ? arg->S65 : arg->S70);
            int nc = 0; __uint128_t max_en = 0;
            for (int n = 1; n < len_cf - 1; n++) {
                nc = add_cand(buf, nc, (n&1)?p_cf[n-1]:p_cf[n], (n&1)?q_cf[n-1]:q_cf[n], (n&1)?p_cf[n]:p_cf[n-1], (n&1)?q_cf[n]:q_cf[n-1], La, Ua, L2, U2, SC, &max_en);
                if (q_cf[n] > q_stop) break;
            }
            if (max_en >= k0 && solve_cands_full(buf, nc, k0, alp_f, SC, arg->c4, ks, &le, &lbr, &qm)) { flags |= 1; break; }
            for (int n = 1; n < len_cf - 1; n++) {
                uint64_t an1 = a_cf[n + 1];
                if (an1 > 1) {
                    uint64_t cs[4] = {1, 2, 4, an1 - 1};
                    for (int ci = 0; ci < 4; ci++) {
                        uint64_t c = cs[ci]; if (c >= an1) continue;
                        int dup = 0; for (int k = 0; k < ci; k++) if (cs[k] == c) dup = 1;
                        if (dup) continue;
                        __uint128_t ps = p_cf[n - 1] + (__uint128_t)c * p_cf[n], qs = q_cf[n - 1] + (__uint128_t)c * q_cf[n];
                        nc = add_cand(buf, nc, (n&1)?ps:p_cf[n], (n&1)?qs:q_cf[n], (n&1)?p_cf[n]:ps, (n&1)?q_cf[n]:qs, La, Ua, L2, U2, SC, &max_en);
                    }
                }
                if (q_cf[n] > q_stop) break;
            }
            if (max_en >= k0 && solve_cands_full(buf, nc, k0, alp_f, SC, arg->c4, ks, &le, &lbr, &qm)) { flags |= 1; break; }
            for (int n = 1; n < len_cf - 1; n++) {
                uint64_t an1 = a_cf[n + 1];
                if (an1 > 1) {
                    uint64_t seen_c[64]; int ns = 0;
                    seen_c[ns++] = 1; seen_c[ns++] = 2; seen_c[ns++] = 4; seen_c[ns++] = an1 - 1;
                    for (uint64_t c = 3; c < an1 && c < 16; c++) {
                        int d = 0; for (int k = 0; k < ns; k++) if (seen_c[k] == c) d = 1;
                        if (!d && nc < 2040) {
                            seen_c[ns++] = c;
                            __uint128_t ps = p_cf[n-1]+c*p_cf[n], qs = q_cf[n-1]+c*q_cf[n];
                            nc = add_cand(buf, nc, (n&1)?ps:p_cf[n], (n&1)?qs:q_cf[n], (n&1)?p_cf[n]:ps, (n&1)?q_cf[n]:qs, La, Ua, L2, U2, SC, &max_en);
                        }
                    }
                    for (uint64_t pw = 8; pw < an1; pw *= 2) {
                        int d = 0; for (int k = 0; k < ns; k++) if (seen_c[k] == pw) d = 1;
                        if (!d && nc < 2040) {
                            seen_c[ns++] = pw;
                            __uint128_t ps = p_cf[n-1]+pw*p_cf[n], qs = q_cf[n-1]+pw*q_cf[n];
                            nc = add_cand(buf, nc, (n&1)?ps:p_cf[n], (n&1)?qs:q_cf[n], (n&1)?p_cf[n]:ps, (n&1)?q_cf[n]:qs, La, Ua, L2, U2, SC, &max_en);
                        }
                    }
                }
                if (q_cf[n] > q_stop) break;
            }
            if (max_en >= k0 && solve_cands_full(buf, nc, k0, alp_f, SC, arg->c4, ks, &le, &lbr, &qm)) { flags |= 1; break; }
            if (stg == 0) flags |= 2;
            else if (stg == 1) flags |= 4;
            else flags |= 8;
        }
        arg->out_flags[i] = flags; arg->out_e[i] = le; arg->out_br[i] = lbr;
        arg->out_qm_lo[i] = (uint64_t)qm; arg->out_qm_hi[i] = (uint64_t)(qm >> 64);
        for (int mi = 0; mi < 3; mi++) {
            uint64_t Kmax = (uint64_t)ks[mi];
            arg->out_ks[i * 3 + mi] = Kmax;
            uint64_t bm = 1, bp = 1;
            for (int n = 0; n < len_cf; n++) {
                if (q_cf[n] <= Kmax) { if ((n & 1) == 0) bm = (uint64_t)q_cf[n]; else bp = (uint64_t)q_cf[n]; }
                if (n >= 1 && n < len_cf - 1 && q_cf[n] <= Kmax) {
                    uint64_t cmx = (uint64_t)((Kmax - q_cf[n - 1]) / q_cf[n]);
                    if (a_cf[n + 1] < cmx) cmx = a_cf[n + 1];
                    if (cmx >= 1) {
                        uint64_t qs = (uint64_t)(q_cf[n - 1] + cmx * q_cf[n]);
                        if (((n - 1) & 1) == 0) bm = qs; else bp = qs;
                    }
                }
            }
            arg->out_km[i * 3 + mi] = bm; arg->out_kp[i * 3 + mi] = bp;
        }
    }
    free(buf); return NULL;
}
void run_rc_batch(
    int32_t N, const uint32_t *as, const uint64_t *packed, const double *alpf,
    const uint64_t *consts, double c4, int32_t n_thr,
    uint64_t *out_ks, int32_t *out_flags, int32_t *out_e, int32_t *out_br,
    uint64_t *out_ai, uint64_t *out_qm_lo, uint64_t *out_qm_hi, uint64_t *out_km, uint64_t *out_kp
) {
    u256 L2_60 = {{consts[0],consts[1],consts[2],consts[3]}}, U2_60 = {{consts[4],consts[5],consts[6],consts[7]}}, S60 = {{consts[8],consts[9],consts[10],consts[11]}};
    u256 L2_65 = {{consts[12],consts[13],consts[14],consts[15]}}, U2_65 = {{consts[16],consts[17],consts[18],consts[19]}}, S65 = {{consts[20],consts[21],consts[22],consts[23]}};
    u256 L2_70 = {{consts[24],consts[25],consts[26],consts[27]}}, U2_70 = {{consts[28],consts[29],consts[30],consts[31]}}, S70 = {{consts[32],consts[33],consts[34],consts[35]}};
    pthread_t thrs[16]; RCArg args[16];
    for (int t = 0; t < n_thr; t++) {
        args[t] = (RCArg){t, n_thr, N, as, packed, alpf, L2_60, U2_60, S60, L2_65, U2_65, S65, L2_70, U2_70, S70, c4, out_ks, out_km, out_kp, out_ai, out_qm_lo, out_qm_hi, out_flags, out_e, out_br};
        pthread_create(&thrs[t], NULL, rc_worker, &args[t]);
    }
    for (int t = 0; t < n_thr; t++) pthread_join(thrs[t], NULL);
}

// ---------------- [HJ3] u704 704-BIT BEAM FOR d = +88 ----------------
typedef struct { uint64_t w[11]; } u704;
static inline u704 u704_zero(void) { u704 r; memset(&r, 0, sizeof(r)); return r; }
static inline u704 u704_bit(int k) { u704 r = u704_zero(); r.w[k >> 6] = 1ULL << (k & 63); return r; }
static inline u704 u704_add_u32(u704 a, uint32_t b) {
    __uint128_t c = (__uint128_t)a.w[0] + b; a.w[0] = (uint64_t)c; c >>= 64;
    for (int i = 1; i < 11 && c; i++) { c += a.w[i]; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static inline u704 u704_add(u704 a, u704 b) {
    __uint128_t c = 0;
    for (int i = 0; i < 11; i++) { c += (__uint128_t)a.w[i] + b.w[i]; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static inline int u704_eq(u704 a, u704 b) { for (int i = 0; i < 11; i++) if (a.w[i] != b.w[i]) return 0; return 1; }
static inline int u704_lt(u704 a, u704 b) { for (int i = 10; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i]; return 0; }
static inline u704 u704_mul3(u704 a) {
    __uint128_t c = 0;
    for (int i = 0; i < 11; i++) { c += (__uint128_t)a.w[i] * 3ULL; a.w[i] = (uint64_t)c; c >>= 64; }
    return a;
}
static inline u704 u704_shl1(u704 a) {
    u704 r; r.w[0] = a.w[0] << 1;
    for (int i = 1; i < 11; i++) r.w[i] = (a.w[i] << 1) | (a.w[i - 1] >> 63);
    return r;
}
static inline u704 u704_shr1(u704 a) {
    u704 r;
    for (int i = 0; i < 10; i++) r.w[i] = (a.w[i] >> 1) | (a.w[i + 1] << 63);
    r.w[10] = a.w[10] >> 1;
    return r;
}
static inline u704 u704_mul3_p1_shr1(u704 a) {
    __uint128_t c = 1; uint64_t tmp[11];
    for (int i = 0; i < 11; i++) { c += (__uint128_t)a.w[i] * 3ULL; tmp[i] = (uint64_t)c; c >>= 64; }
    u704 r;
    for (int i = 0; i < 10; i++) r.w[i] = (tmp[i] >> 1) | (tmp[i + 1] << 63);
    r.w[10] = (tmp[10] >> 1) | ((uint64_t)c << 63);
    return r;
}
typedef struct { u704 r; double score; int32_t o1, o2; double delta; } BeamItem;
static int32_t MIN_O[700];
static void init_min_o(void) {
    MIN_O[0] = 0;
    u704 p3 = u704_bit(0), p2 = u704_bit(0); int o = 0;
    for (int t = 1; t < 700; t++) { p2 = u704_shl1(p2); while (u704_lt(p3, p2)) { p3 = u704_mul3(p3); o++; } MIN_O[t] = o; }
}
static inline int trace_asymp(u704 r, int K, u704 *out_u, int32_t *out_o, double *out_cd3) {
    u704 u = r; int32_t o = 0; double cd3 = 0.0, inv3 = 1.0/3.0, p3 = 1.0, p2 = 1.0;
    for (int s = 1; s <= K; s++) {
        if (u.w[0] & 1) { o++; u = u704_mul3_p1_shr1(u); p3 *= inv3; cd3 += p2 * p3; }
        else { u = u704_shr1(u); }
        p2 *= 2.0; if (o < MIN_O[s]) return 0;
    }
    *out_u = u; *out_o = o; *out_cd3 = cd3; return 1;
}
static inline int trace_s24_fast(uint64_t r, int K) {
    uint64_t u = r; int32_t o = 0;
    for (int s = 1; s <= K; s++) { if (u & 1) { o++; u = (3*u+1)>>1; } else { u>>=1; } if (o < MIN_O[s]) return 0; }
    return 1;
}
static int cmp_beam(const void *a, const void *b) {
    double sa = ((const BeamItem *)a)->score, sb = ((const BeamItem *)b)->score;
    return (sa < sb) ? -1 : (sa > sb ? 1 : 0);
}
int beam_hunt_704(int32_t K_max, int32_t beam_w, int32_t d, double o_pen, int32_t req_m128, int32_t check_k,
                  int32_t *out_K, int32_t *out_o, uint64_t *out_w11, double *out_delta_prev) {
    init_min_o();
    uint32_t M0 = 1u << 24;
    uint32_t *s24 = malloc(350000 * 4), *nxt_r = malloc(350000 * 4);
    s24[0] = 1; int cnt = 1;
    for (int K = 2; K <= 24; K++) {
        uint32_t half = 1u << (K - 1); int nc = 0;
        for (int i = 0; i < cnt; i++) {
            if (trace_s24_fast(s24[i], K)) nxt_r[nc++] = s24[i];
            if (trace_s24_fast((uint64_t)s24[i] + half, K)) nxt_r[nc++] = s24[i] + half;
        }
        cnt = nc; memcpy(s24, nxt_r, cnt * 4);
    }
    free(nxt_r);
    uint8_t *bm = calloc(M0, 1); for (int i = 0; i < cnt; i++) bm[s24[i]] = 1;
    BeamItem *beam = malloc((size_t)(2*beam_w + 400000)*sizeof(BeamItem));
    BeamItem *nxtb = malloc((size_t)(2*beam_w + 400000)*sizeof(BeamItem));
    int nb = 0;
    for (int i = 0; i < cnt; i++) {
        if (bm[(s24[i] + d) & (M0 - 1u)] && (req_m128 < 0 || (int32_t)(s24[i] & 127) == req_m128)) {
            u704 rr = u704_zero(); rr.w[0] = s24[i];
            beam[nb++] = (BeamItem){rr, 0.0, 0, 0, 0.0};
        }
    }
    free(s24); free(bm);
    *out_K = -1; *out_o = 0; *out_delta_prev = 0.0;
    for (int K = 25; K <= K_max; K++) {
        u704 half = u704_bit(K - 1); int nn = 0;
        for (int i = 0; i < nb; i++) {
            for (int bit = 0; bit < 2; bit++) {
                u704 r1 = bit ? u704_add(beam[i].r, half) : beam[i].r;
                u704 u1, u2; int32_t o1, o2; double cd1, cd2;
                if (!trace_asymp(r1, K, &u1, &o1, &cd1)) continue;
                if (!trace_asymp(u704_add_u32(r1, (uint32_t)d), K, &u2, &o2, &cd2)) continue;
                if (u704_eq(u1, u2) && o1 == o2) {
                    *out_K = K; *out_o = o1;
                    for (int k = 0; k < 11; k++) out_w11[k] = r1.w[k];
                    free(beam); free(nxtb); return 0;
                }
                double delta = cd1 - cd2;
                double err = fabs((double)d - delta) + o_pen * abs(o1 - o2);
                nxtb[nn++] = (BeamItem){r1, err, o1, o2, delta};
            }
        }
        if (nn > beam_w) { qsort(nxtb, nn, sizeof(BeamItem), cmp_beam); nn = beam_w; }
        nb = nn; memcpy(beam, nxtb, nb * sizeof(BeamItem));
        if (K == check_k && nb > 0) *out_delta_prev = beam[0].delta;
        if (nb == 0) break;
    }
    free(beam); free(nxtb); return 0;
}

// ---------------- [HJ4] CENSUS & DIRECT RETURN ----------------
int32_t census_scan_c(
    uint64_t a, int32_t sgn, uint64_t b, int32_t m_val, int32_t target_k,
    uint64_t *out_x0, int32_t max_out
) {
    int32_t n_hits = 0;
    for (uint64_t x0 = 1; x0 < b; x0 += 2) {
        if (a % 3 == 0 && x0 % 3 == 0) continue;
        __uint128_t u = x0; int32_t tv = 0; int ok = 1, closed = 0;
        for (int32_t st = 1; st <= m_val; st++) {
            __uint128_t y = (__uint128_t)a * u + sgn;
            uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
            int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
            tv += v; if (tv > target_k) { ok = 0; break; }
            u = y >> v; if (u < x0) { ok = 0; break; }
            if (st == m_val) { if (u == x0 && tv == target_k) closed = 1; break; }
            if (u == x0) {
                if (m_val % st != 0 || tv * (m_val / st) != target_k) ok = 0; else closed = 1;
                break;
            }
        }
        if (ok && closed && n_hits < max_out) out_x0[n_hits++] = x0;
    }
    return n_hits;
}

typedef struct { uint64_t w[256]; } u16k;
static inline void mul_add_u16k(u16k *d, int nw, uint64_t mul, uint64_t add, int sh) {
    __uint128_t c = add;
    for (int i = 0; i < nw; i++) { c += (__uint128_t)d->w[i] * mul; d->w[i] = (uint64_t)c; c >>= 64; }
    if (c && nw < 255) d->w[nw] = (uint64_t)c;
    int ws = sh >> 6, bs = sh & 63;
    if (bs == 0) {
        for (int i = 0; i < nw - ws; i++) d->w[i] = d->w[i + ws];
        for (int i = nw - ws; i < nw; i++) d->w[i] = 0;
    } else {
        for (int i = 0; i < nw - ws - 1; i++) d->w[i] = (d->w[i + ws] >> bs) | (d->w[i + ws + 1] << (64 - bs));
        d->w[nw - ws - 1] = d->w[nw - 1] >> bs;
        for (int i = nw - ws; i < nw; i++) d->w[i] = 0;
    }
}
static inline int lt_u64_u16k(const u16k *d, int nw, uint64_t x0) {
    for (int i = 1; i < nw; i++) if (d->w[i]) return 0;
    return d->w[0] < x0;
}
static inline int eq_u64_u16k(const u16k *d, int nw, uint64_t x0) {
    for (int i = 1; i < nw; i++) if (d->w[i]) return 0;
    return d->w[0] == x0;
}

int32_t dr_scan_c(
    uint64_t a, int32_t sgn, const uint64_t *xs, int32_t N_xs,
    const int32_t *ks, const int32_t *Ks, const uint64_t *Bs, int32_t n_tgt,
    int32_t B_MAC, int32_t max_stp,
    const int32_t *tab_s, const int32_t *tab_tv, const uint64_t *tab_coef, const int64_t *tab_add,
    const int32_t *t1_s, const int32_t *t1_tv, const uint64_t *t1_coef, const int64_t *t1_add,
    uint64_t *out_x, int32_t *out_k, int32_t max_out
) {
    (void)t1_tv; (void)t1_coef; (void)t1_add;
    uint64_t mask = (1ULL << B_MAC) - 1ULL; uint32_t max_B = 1U << B_MAC; int32_t n_hits = 0;
    for (int32_t xi = 0; xi < N_xs; xi++) {
        uint64_t x0 = xs[xi];
        for (int32_t ti = 0; ti < n_tgt; ti++) {
            uint64_t B_k = Bs[ti]; if (x0 >= B_k) continue;
            int32_t k = ks[ti], K = Ks[ti]; int nw = (K + 320) / 64 + 2; if (nw > 256) nw = 256;
            u16k d; memset(&d, 0, nw * sizeof(uint64_t)); d.w[0] = x0;
            int32_t rem = k, tv = 0, ok = 1, hit = 0;
            while (rem >= max_stp) {
                uint64_t r = d.w[0] & mask; int32_t ds = tab_s[r];
                if (ds == 0) {
                    if (d.w[0] < max_B && t1_s[r] > 0) {
                        int allz = 1; for (int j = 1; j < nw; j++) if (d.w[j]) { allz = 0; break; }
                        if (allz) { ok = 0; break; }
                    }
                    __uint128_t y = (__uint128_t)a * d.w[0] + sgn;
                    uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
                    int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
                    tv += v; if (tv > K) { ok = 0; break; }
                    __uint128_t mul_res = (__uint128_t)a * d.w[0];
                    if (nw == 2) {
                        __uint128_t val = mul_res + (((__uint128_t)a * d.w[1]) << 64) + sgn;
                        val >>= v; d.w[0] = (uint64_t)val; d.w[1] = (uint64_t)(val >> 64);
                    } else {
                        __uint128_t c = (__uint128_t)d.w[0] * a + sgn; d.w[0] = (uint64_t)c; c >>= 64;
                        for (int j = 1; j < nw; j++) { c += (__uint128_t)d.w[j] * a; d.w[j] = (uint64_t)c; c >>= 64; }
                        int ws = v >> 6, bs = v & 63;
                        if (bs == 0) {
                            for (int j = 0; j < nw - ws; j++) d.w[j] = d.w[j + ws];
                            for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                        } else {
                            for (int j = 0; j < nw - ws - 1; j++) d.w[j] = (d.w[j + ws] >> bs) | (d.w[j + ws + 1] << (64 - bs));
                            d.w[nw - ws - 1] = d.w[nw - 1] >> bs;
                            for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                        }
                    }
                    rem--; if (rem == 0) { if (tv == K && eq_u64_u16k(&d, nw, x0)) hit = 1; ok = 0; break; }
                    if (lt_u64_u16k(&d, nw, x0)) { ok = 0; break; }
                } else {
                    int32_t dv = tab_tv[r]; uint64_t c_m = tab_coef[r]; int64_t add_v = tab_add[r];
                    tv += dv; if (tv > K) { ok = 0; break; }
                    if (nw == 2) {
                        __uint128_t lo = (__uint128_t)d.w[0] * c_m + add_v;
                        __uint128_t val = lo + (((__uint128_t)d.w[1] * c_m) << 64);
                        val >>= dv; d.w[0] = (uint64_t)val; d.w[1] = (uint64_t)(val >> 64);
                    } else {
                        if (add_v >= 0) mul_add_u16k(&d, nw, c_m, (uint64_t)add_v, dv);
                        else {
                            __uint128_t c = (__uint128_t)d.w[0] * c_m - (uint64_t)(-add_v);
                            d.w[0] = (uint64_t)c; c >>= 64;
                            for (int j = 1; j < nw; j++) { c += (__uint128_t)d.w[j] * c_m; d.w[j] = (uint64_t)c; c >>= 64; }
                            int ws = dv >> 6, bs = dv & 63;
                            if (bs == 0) {
                                for (int j = 0; j < nw - ws; j++) d.w[j] = d.w[j + ws];
                                for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                            } else {
                                for (int j = 0; j < nw - ws - 1; j++) d.w[j] = (d.w[j + ws] >> bs) | (d.w[j + ws + 1] << (64 - bs));
                                d.w[nw - ws - 1] = d.w[nw - 1] >> bs;
                                for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                            }
                        }
                    }
                    rem -= ds; if (rem == 0) { if (tv == K && eq_u64_u16k(&d, nw, x0)) hit = 1; ok = 0; break; }
                    if (lt_u64_u16k(&d, nw, x0)) { ok = 0; break; }
                }
            }
            while (ok && rem > 0) {
                uint64_t r = d.w[0] & mask;
                if (d.w[0] < max_B && t1_s[r] > 0) {
                    int allz = 1; for (int j = 1; j < nw; j++) if (d.w[j]) { allz = 0; break; }
                    if (allz) { ok = 0; break; }
                }
                __uint128_t y = (__uint128_t)a * d.w[0] + sgn;
                uint64_t lo = (uint64_t)y, hi = (uint64_t)(y >> 64);
                int v = lo ? __builtin_ctzll(lo) : (64 + __builtin_ctzll(hi));
                tv += v; if (tv > K) { ok = 0; break; }
                if (nw == 2) {
                    __uint128_t val = (__uint128_t)a * d.w[0] + (((__uint128_t)a * d.w[1]) << 64) + sgn;
                    val >>= v; d.w[0] = (uint64_t)val; d.w[1] = (uint64_t)(val >> 64);
                } else {
                    __uint128_t c = (__uint128_t)d.w[0] * a + sgn; d.w[0] = (uint64_t)c; c >>= 64;
                    for (int j = 1; j < nw; j++) { c += (__uint128_t)d.w[j] * a; d.w[j] = (uint64_t)c; c >>= 64; }
                    int ws = v >> 6, bs = v & 63;
                    if (bs == 0) {
                        for (int j = 0; j < nw - ws; j++) d.w[j] = d.w[j + ws];
                        for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                    } else {
                        for (int j = 0; j < nw - ws - 1; j++) d.w[j] = (d.w[j + ws] >> bs) | (d.w[j + ws + 1] << (64 - bs));
                        d.w[nw - ws - 1] = d.w[nw - 1] >> bs;
                        for (int j = nw - ws; j < nw; j++) d.w[j] = 0;
                    }
                }
                rem--; if (rem == 0) { if (tv == K && eq_u64_u16k(&d, nw, x0)) hit = 1; ok = 0; break; }
                if (lt_u64_u16k(&d, nw, x0)) { ok = 0; break; }
            }
            if (hit && n_hits < max_out) { out_x[n_hits] = x0; out_k[n_hits] = k; n_hits++; }
        }
    }
    return n_hits;
}
"""


def ctz64_vec(arr):
    tz = np.zeros(len(arr), dtype=np.int32)
    z = (arr & np.uint64(0xFFFFFFFF)) == 0
    rem = arr.copy()
    tz[z] += 32; rem[z] >>= 32
    z = (rem & np.uint64(0xFFFF)) == 0; tz[z] += 16; rem[z] >>= 16
    z = (rem & np.uint64(0xFF)) == 0; tz[z] += 8; rem[z] >>= 8
    z = (rem & np.uint64(0xF)) == 0; tz[z] += 4; rem[z] >>= 4
    z = (rem & np.uint64(0x3)) == 0; tz[z] += 2; rem[z] >>= 2
    z = (rem & np.uint64(0x1)) == 0; tz[z] += 1
    return tz


def build_ax_sieve(a, sgn, max_K_sieve):
    sieve_dict = {}
    cur_r = np.array([1], dtype=np.uint64)
    cur_d = np.array([1], dtype=np.uint64)
    cur_c = np.array([1], dtype=np.uint64)
    a_u = np.uint64(a)
    for k_s in range(1, max_K_sieve + 1):
        h = np.uint64(1 << (k_s - 1))
        nr = np.concatenate([cur_r, cur_r + h])
        nd = np.concatenate([cur_d, cur_d + cur_c * h])
        nc = np.concatenate([cur_c, cur_c])
        odd = (nd & np.uint64(1)) == 1
        nc[odd] *= a_u
        nd[odd] = nd[odd] * a_u + np.uint64(1) if sgn == 1 else nd[odd] * a_u - np.uint64(1)
        both = nc | nd
        tz = ctz64_vec(both)
        nc >>= tz.astype(np.uint64)
        nd >>= tz.astype(np.uint64)
        alive = ((nc & np.uint64(1)) == 0) | ((nc + nd) >= (np.uint64(1 << k_s) + nr))
        cur_r, cur_d, cur_c = nr[alive], nd[alive], nc[alive]
        sieve_dict[k_s] = cur_r
    return sieve_dict


def build_ax_tables(a, sgn, B_MAC, max_stp):
    M = 1 << B_MAC
    xs = np.arange(1, M, 2, dtype=np.uint64)
    ys = np.uint64(a) * xs + np.uint64(1) if sgn == 1 else np.uint64(a) * xs - np.uint64(1)
    v1 = ctz64_vec(ys)
    d1 = ys >> v1.astype(np.uint64)
    ok1 = v1 < B_MAC
    t1_s = np.zeros(M, dtype=np.int32)
    t1_tv = np.zeros(M, dtype=np.int32)
    t1_coef = np.ones(M, dtype=np.uint64)
    t1_add = np.zeros(M, dtype=np.int64)
    r_ok = xs[ok1]
    t1_s[r_ok] = 1
    t1_tv[r_ok] = v1[ok1]
    t1_coef[r_ok] = a
    t1_add[r_ok] = sgn
    t1_d = np.zeros(M, dtype=np.uint64)
    t1_d[r_ok] = d1[ok1]
    cur_s, cur_tv, cur_c, cur_a, cur_d = t1_s.copy(), t1_tv.copy(), t1_coef.copy(), t1_add.copy(), t1_d.copy()
    can_more = cur_d > np.uint64(1)
    for _ in range(max_stp - 1):
        idx = np.where(can_more)[0]
        if len(idx) == 0:
            break
        r2 = cur_d[idx] & np.uint64(M - 1)
        nx_tv = cur_tv[idx] + t1_tv[r2]
        ok_step = (t1_s[r2] > 0) & (nx_tv <= B_MAC)
        if not np.any(ok_step):
            break
        cur_s[idx[~ok_step]] = -cur_s[idx[~ok_step]]
        idx = idx[ok_step]
        r2 = cur_d[idx] & np.uint64(M - 1)
        cur_s[idx] += 1
        cur_tv[idx] = cur_tv[idx] + t1_tv[r2]
        cur_c[idx] *= np.uint64(a)
        cur_a[idx] = cur_a[idx] * a + sgn * (1 << (cur_tv[idx] - t1_tv[r2]))
        cur_d[idx] = cur_d[idx] >> t1_tv[r2].astype(np.uint64)
        can_more = cur_d[idx] > np.uint64(1)
        cur_s[idx[~can_more]] = -cur_s[idx[~can_more]]
    return (B_MAC, M, np.abs(cur_s), cur_tv, cur_c, cur_a, t1_s, t1_tv, t1_coef, t1_add, max_stp)


def verify_pair_exact(n1, n2, K):
    v1, v2, c1, c2, o1, o2 = n1, n2, 0, 0, 0, 0
    tails = []
    for s in range(1, K + 1):
        b1, b2 = v1 & 1, v2 & 1
        if b1:
            o1 += 1; v1 = (3 * v1 + 1) // 2; c1 = 3 * c1 + (1 << (s - 1))
        else:
            v1 //= 2
        if b2:
            o2 += 1; v2 = (3 * v2 + 1) // 2; c2 = 3 * c2 + (1 << (s - 1))
        else:
            v2 //= 2
        assert v1 >= n1 and v2 >= n2
        if s >= K - 2:
            tails.append((b1, b2))
    assert v1 == v2 and o1 == o2 and c1 - c2 == (n2 - n1) * (3 ** o1)
    return o1, v1, c1 - c2, tails


def ord_mod(p, q):
    L, x = 1, q % p
    while x != 1:
        x = (x * q) % p
        L += 1
    return L


def u256_words(val):
    return [(val >> (64 * j)) & 0xFFFFFFFFFFFFFFFF for j in range(4)]


# =============================================================================
# [HJ1] UNIVERSAL q-BASE HAAGERUP-LARSEN CDF F_q(r) (q = 2, 3, 4, 5) & KS <= 0.022
# =============================================================================
print("\n[HJ1] UNIVERSAL q-BASE HAAGERUP-LARSEN CDF F_q(r) (q = 2, 3, 4, 5), p=65,537 PERIODIC SCHUR, & DEEP KS CONVERGENCE")


def hl_theory_q(q):
    rin = (q - 1.0) / math.sqrt(q * q + 1.0)
    rout = math.sqrt((q - 1.0) / (q + 1.0))
    A = ((q + 1.0) / (q - 1.0)) ** 2
    e2 = (q - 1.0) / (q + 1.0) - math.log(q * (q + 1.0) / (q * q + 1.0)) + ((q - 1.0) / (q + 1.0)) ** 2 * math.log((q * q + 1.0) / (q * (q - 1.0)))
    prim_G = lambda x: -(x + math.log(1.0 - x)) - (x / A + math.log(A * x - 1.0) / (A * A))
    e4 = rout ** 4 - 2.0 * (prim_G(rout ** 2) - prim_G(rin ** 2))
    def Q(t):
        disc = ((A + 1.0) * (1.0 - t)) ** 2 - 4.0 * t * A * (t - 2.0)
        return math.sqrt((-(A + 1.0) * (1.0 - t) + math.sqrt(disc)) / (2.0 * t * A))
    return rin, rout, Q(0.25), Q(0.50), Q(0.75), e2, e4


def F_hl_q(r, q):
    r2 = r * r
    rin2 = ((q - 1.0) ** 2) / (q * q + 1.0)
    rout2 = (q - 1.0) / (q + 1.0)
    res = np.zeros_like(r2, dtype=np.float64)
    in_r = (r2 > rin2) & (r2 < rout2)
    res[r2 >= rout2] = 1.0
    u = r2[in_r]
    A = ((q + 1.0) / (q - 1.0)) ** 2
    res[in_r] = 1.0 / (1.0 - u) - 1.0 / (A * u - 1.0)
    return res


def ks_stats_q(mags, q):
    n = len(mags)
    Fv = F_hl_q(mags, q)
    i_arr = np.arange(n, dtype=np.float64)
    diff = np.maximum(np.abs(i_arr / n - Fv), np.abs((i_arr + 1.0) / n - Fv))
    idx = int(np.argmax(diff))
    q25, q50, q75 = float(np.percentile(mags, 25)), float(np.percentile(mags, 50)), float(np.percentile(mags, 75))
    return float(mags[-1]), float(diff[idx]), float(mags[idx]), q25, q50, q75, float(np.mean(mags ** 2)), float(np.mean(mags ** 4))


def prep_dft_chains(p, a_mul, q_base):
    L = ord_mod(p, q_base)
    den = 1.0 / (1.0 - float(q_base) ** (-L)) if L < 100 else 1.0
    nv = min(L, int(math.ceil(40.0 / math.log(q_base))) + 2)
    w = np.zeros(L, dtype=np.float64)
    for v in range(1, nv + 1):
        w[v % L] += (q_base - 1.0) * (float(q_base) ** (-v)) * den
    inv_q = pow(q_base, -1, p)
    orb_id = [-1] * p
    pos_in = [0] * p
    orbs = []
    for x in range(1, p):
        if orb_id[x] == -1:
            oid = len(orbs); el = [0] * L; cur = x
            for ia in range(L):
                orb_id[cur] = oid; pos_in[cur] = ia; el[ia] = cur
                cur = (cur * inv_q) % p
            orbs.append(el)
    orbs_arr = np.array(orbs, dtype=np.int64)
    g = len(orbs); inv_a = pow(a_mul, -1, p); twopi_p = 2.0 * math.pi / p
    shifts = (np.arange(L)[:, None] - np.arange(L)[None, :]) % L
    W0 = w[shifts].astype(np.complex128)
    vis = [False] * g; chains, chain_of, starts = [], {}, []
    for o0 in range(g):
        if vis[o0]: continue
        ci = len(chains); ch = []; co = o0; starts.append(o0)
        while not vis[co]:
            vis[co] = True; chain_of[co] = ci
            nv_ = int((a_mul * orbs_arr[co, 0]) % p)
            no = orb_id[nv_]; sh = pos_in[nv_]
            ch.append((no, sh)); co = no
        chains.append(ch)
    keep, seen = [], set()
    for ci, ch in enumerate(chains):
        neg_ci = chain_of[orb_id[p - int(orbs_arr[starts[ci], 0])]]
        if neg_ci in seen: continue
        seen.add(ci); keep.append((ch, 1 if neg_ci == ci else 2))
    return L, g, len(chains), len(chains[0]), orbs_arr, inv_a, twopi_p, W0, keep


def spec_dft_q_fast(p, a_mul, q_base, pool=None):
    L, g, d, s, orbs_arr, inv_a, twopi_p, W0, keep = prep_dft_chains(p, a_mul, q_base)
    n_blk = len(keep)
    Ps = np.broadcast_to(np.eye(L, dtype=np.complex128), (n_blk, L, L)).copy()
    log_scs = np.zeros(n_blk, dtype=np.float64)
    W_shs = np.empty((n_blk, L, L), dtype=np.complex128)
    mults = np.array([m for _, m in keep], dtype=np.int64)
    for idx in range(s):
        nos = [ch[idx][0] for ch, _ in keep]
        shs = [ch[idx][1] for ch, _ in keep]
        Ds = np.exp(1j * twopi_p * ((orbs_arr[nos] * inv_a) % p))
        for bi, sh in enumerate(shs):
            if sh:
                W_shs[bi, :, :L - sh] = W0[:, sh:]
                W_shs[bi, :, L - sh:] = W0[:, :sh]
            else:
                W_shs[bi] = W0
        Ps = (Ds[:, :, None] * W_shs) @ Ps
        if (idx & 15) == 15 or idx == s - 1:
            mxs = np.max(np.abs(Ps), axis=(1, 2))
            nz = mxs > 0.0
            Ps[nz] /= mxs[nz, None, None]
            log_scs[nz] += np.log(mxs[nz])
    if pool is not None and n_blk >= 12:
        n_w = min(6, n_blk)
        res_chunks = list(pool.map(np.linalg.eigvals, [Ps[k::n_w] for k in range(n_w)]))
        evs_all = np.empty((n_blk, L), dtype=np.complex128)
        for k, rc in enumerate(res_chunks):
            evs_all[k::n_w] = rc
    else:
        evs_all = np.linalg.eigvals(Ps)
    mags = []
    r_mat = np.exp((np.log(np.maximum(np.abs(evs_all), 1e-300)) + log_scs[:, None]) / s)
    for bi in range(n_blk):
        mags.extend(r_mat[bi].tolist() * (s * int(mults[bi])))
    mags_arr = np.sort(np.array(mags, dtype=np.float64))
    assert len(mags_arr) == p - 1
    return L, g, d, s, mags_arr


# Verify closed-form F_q(r), Q_q, E[r^2], E[r^4] against 200k-point quadrature AND dense p=31 check for q in {2,3,4,5}:
th_q = {}
for q_b, a_chk in ((2, 3), (3, 2), (4, 3), (5, 2)):
    rin, rout, q25, q50, q75, e2, e4 = hl_theory_q(q_b)
    th_q[q_b] = (rin, rout, q25, q50, q75, e2, e4)
    assert abs(float(F_hl_q(np.array([rin + 1e-9]), q_b)[0])) < 1e-6
    assert abs(float(F_hl_q(np.array([rout - 1e-9]), q_b)[0]) - 1.0) < 1e-6
    assert abs(float(F_hl_q(np.array([q50]), q_b)[0]) - 0.5) < 1e-13
    uu = np.linspace(rin ** 2, rout ** 2, 200001)
    du = uu[1] - uu[0]; um = 0.5 * (uu[:-1] + uu[1:])
    Fm = F_hl_q(np.sqrt(um), q_b)
    e2_num = rout ** 2 - float(np.sum(Fm) * du)
    e4_num = rout ** 4 - 2.0 * float(np.sum(um * Fm) * du)
    assert abs(e2 - e2_num) < 1e-11 and abs(e4 - e4_num) < 1e-11

    p_c = 31; L_c = ord_mod(p_c, q_b); inv_qc = pow(q_b, -1, p_c); den_c = 1.0 / (1.0 - float(q_b) ** (-L_c))
    C_d = np.full((p_c, p_c), -1.0 / p_c, dtype=np.float64)
    for x in range(p_c):
        cur = (a_chk * x + 1) % p_c
        if cur == 0:
            C_d[x, 0] += 1.0
        else:
            for v in range(1, L_c + 1):
                cur = (cur * inv_qc) % p_c
                C_d[x, cur] += (q_b - 1.0) * (float(q_b) ** (-v)) * den_c
    e_dense = np.sort(np.abs(np.linalg.eigvals(C_d)))[1:]
    _, _, _, _, e_dft = spec_dft_q_fast(p_c, a_chk, q_b)
    assert np.max(np.abs(e_dense - e_dft)) < 1e-14

print("  * Closed-Form Universal q-Base Haagerup-Larsen Law F_q(r) = 1/(1-r^2) - 1/(((q+1)/(q-1))^2*r^2-1) on [r_in, r_out]:")
for q_b in (2, 3, 4, 5):
    rin, rout, q25, q50, q75, e2, e4 = th_q[q_b]
    print(f"    - q={q_b}: [r_in={rin:.6f}, r_out={rout:.6f}], Q=({q25:.6f}, {q50:.6f}, {q75:.6f}), E[r^2]={e2:.9f}, E[r^4]={e4:.9f}")

with tempfile.TemporaryDirectory() as td:
    cp, sp = os.path.join(td, "hj.c"), os.path.join(td, "hj.so")
    with open(cp, "w") as f:
        f.write(C_HJ_SRC)
    clang_proc = subprocess.Popen(["clang", "-O3", "-march=native", "-Wall", "-Wextra", "-shared", "-fPIC", "-pthread", "-o", sp, cp])

    with ThreadPoolExecutor(max_workers=6) as pool:
        small_jobs = [
            (1009, 3, 2), (1009, 5, 2), (1009, 7, 2), (8191, 3, 2),
            (503, 2, 3), (1093, 2, 3), (3511, 2, 3),
            (503, 3, 4), (1009, 3, 4),
            (401, 2, 5), (601, 2, 5),
        ]
        small_out = dict(zip(small_jobs, pool.map(lambda j: spec_dft_q_fast(j[0], j[1], j[2], None), small_jobs)))

        def _row(p, a_m, q_b, m_arr=None):
            L, g, d, s, arr = small_out[(p, a_m, q_b)] if m_arr is None else m_arr
            return (p, L, g, d, s) + ks_stats_q(arr, q_b)

        q2_res = [
            _row(1009, 3, 2) + (int(np.sum(small_out[(1009, 3, 2)][4] < th_q[2][0])),),
            _row(8191, 3, 2),
            _row(15073, 3, 2, spec_dft_q_fast(15073, 3, 2, pool)),
            _row(165313, 3, 2, spec_dft_q_fast(165313, 3, 2, pool)),
        ]
        m1009_5, m1009_7 = small_out[(1009, 5, 2)][4], small_out[(1009, 7, 2)][4]
        s1009_5 = ks_stats_q(m1009_5, 2) + (int(np.sum(m1009_5 < th_q[2][0])),)
        s1009_7 = ks_stats_q(m1009_7, 2) + (int(np.sum(m1009_7 < th_q[2][0])),)
        q3_res = [
            _row(503, 2, 3), _row(1093, 2, 3), _row(3511, 2, 3),
            _row(88177, 2, 3, spec_dft_q_fast(88177, 2, 3, pool)),
            _row(224401, 2, 3, spec_dft_q_fast(224401, 2, 3, pool)),
        ]
        q4_res = [_row(503, 3, 4), _row(1009, 3, 4), _row(165313, 3, 4, spec_dft_q_fast(165313, 3, 4, pool))]
        q5_res = [
            _row(401, 2, 5), _row(601, 2, 5),
            _row(143551, 2, 5, spec_dft_q_fast(143551, 2, 5, pool)),
            _row(200201, 2, 5, spec_dft_q_fast(200201, 2, 5, pool)),
        ]

    assert clang_proc.wait() == 0
    lib = ctypes.CDLL(sp)
    lib.periodic_schur_mags.argtypes = [ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p]
    lib.periodic_schur_mags.restype = ctypes.c_int32
    lib.run_rc_batch.argtypes = [ctypes.c_int32] + [ctypes.c_void_p] * 4 + [ctypes.c_double, ctypes.c_int32] + [ctypes.c_void_p] * 9
    lib.beam_hunt_704.argtypes = [ctypes.c_int32] * 3 + [ctypes.c_double] + [ctypes.c_int32] * 2 + [ctypes.c_void_p] * 4
    lib.census_scan_c.argtypes = [ctypes.c_uint64, ctypes.c_int32, ctypes.c_uint64, ctypes.c_int32, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32]
    lib.census_scan_c.restype = ctypes.c_int32
    lib.dr_scan_c.argtypes = [ctypes.c_uint64, ctypes.c_int32, ctypes.c_void_p, ctypes.c_int32, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int32, ctypes.c_int32, ctypes.c_int32] + [ctypes.c_void_p] * 10 + [ctypes.c_int32]
    lib.dr_scan_c.restype = ctypes.c_int32

    def run_pqr_65537(a_mul):
        L, g, d, s, orbs_arr, inv_a, twopi_p, W0, keep = prep_dft_chains(65537, a_mul, 2)
        mags = []; its_tot = 0
        for ch, mult in keep:
            sc = len(ch)
            mats = np.empty((sc, L, L), dtype=np.complex128)
            for idx, (no, sh) in enumerate(ch):
                D = np.exp(1j * twopi_p * ((orbs_arr[no] * inv_a) % 65537))
                W_sh = np.concatenate([W0[:, sh:], W0[:, :sh]], axis=1) if sh else W0
                mats[idx] = D[:, None] * W_sh
            out = np.empty(L, dtype=np.float64)
            its_tot = lib.periodic_schur_mags(mats.ctypes.data, L, sc, out.ctypes.data)
            mags.extend(out.tolist() * (sc * mult))
        m = np.sort(np.array(mags, dtype=np.float64))
        assert len(m) == 65536
        return (a_mul, L, g, d, s, its_tot) + ks_stats_q(m, 2)

    with ThreadPoolExecutor(max_workers=3) as pool:
        p65k_rows = list(pool.map(run_pqr_65537, (3, 5, 7)))

    assert q2_res[0][13] == 218 and s1009_5[8] == 69 and s1009_7[8] == 74
    assert q2_res[-1][6] < 0.025 and abs(q2_res[-1][11] - th_q[2][5]) < 0.0001
    assert q3_res[-1][6] < 0.025 and q4_res[-1][6] < 0.030 and q5_res[-1][6] < 0.025
    assert abs(p65k_rows[0][6] - 0.566044) < 1e-5 and abs(p65k_rows[0][12] - th_q[2][5]) < 0.0002

    print("  * Why p = 1,009 a = 3 Had D_KS = 0.21627 vs a = 5, 7 (~0.086):")
    print(f"    - At p = 1,009 (L = 504, d = 2, s = 1), all three have s = 1 (single block A = D W(-sh)); a = 3 is a cubic residue")
    print(f"      (ord(3) = 168 = L/3 -> sh = 447, gcd = 3), dropping 218/1008 = 0.21627 < r_in vs a = 5 ({s1009_5[8]}/1008, D_KS={s1009_5[1]:.5f}) & a = 7 ({s1009_7[8]}/1008, D_KS={s1009_7[1]:.5f})!")
    print("  * C Periodic Complex Schur at p = 65,537 (L = 32, g = 2,048, d = 1, s = 2,048 -> 1/32 L-quantization floor):")
    for r in p65k_rows:
        print(f"    - p=65537 a={r[0]} (s={r[4]},its={r[5]:2d}): rho={r[6]:.6f}, D_KS={r[7]:.5f}@r={r[8]:.5f}, Q50={r[10]:.5f}, E[r^2]={r[12]:.6f}")
    print("  * Breaking L-Quantization Floor via High d*L (q = 2):")
    for r in q2_res:
        print(f"    - p={r[0]:6d}(L={r[1]:3d},d={r[3]:2d},s={r[4]:2d},d*L={r[3]*r[1]:5d}): rho={r[5]:.6f}, D_KS={r[6]:.5f}@r={r[7]:.5f}, Q=({r[8]:.5f},{r[9]:.5f},{r[10]:.5f}), E[r^2]={r[11]:.5f}")
    for qb, lbl, rows in ((3, "(2x+1)/3^v", q3_res), (4, "(3x+1)/4^v", q4_res), (5, "(2x+1)/5^v", q5_res)):
        print(f"  * Universal q = {qb} Law {lbl} (Theory r_in={th_q[qb][0]:.6f}, r_out={th_q[qb][1]:.6f}, Q50={th_q[qb][3]:.6f}, E[r^2]={th_q[qb][5]:.6f}):")
        for r in rows:
            print(f"    - p={r[0]:6d}(L={r[1]:3d},d={r[3]:3d},s={r[4]:2d},d*L={r[3]*r[1]:5d}): rho={r[5]:.6f}, D_KS={r[6]:.5f}@r={r[7]:.5f}, Q50={r[9]:.5f}, E[r^2]={r[11]:.5f}")

    # =========================================================================
    # [HJ2] ROUTE-C [370,003..410,001] -> 1,230,000 CASES / 205,000 MOD + BREACH ANATOMY
    # =========================================================================
    print("\n[HJ2] ROUTE-C [370,003..410,001] (20,000 B=19/E=97 MODULI = 120,000 CASES -> [3..410,001] = 1,230,000 CASES / 205,000 MOD!)")

    def cf_breach_info(a):
        lg = Decimal(a).ln(); al = lg / ln2_100
        Ba = a.bit_length(); Ea = 40 + 3 * Ba; k0 = (1 << Ea) - 1
        rem = al; p0, q0, p1, q1 = 0, 1, 1, 0
        hits = []
        for idx in range(75):
            ai = int(rem); pn, qn = ai * p1 + p0, ai * q1 + q0
            gap_log = abs(Decimal(pn) * ln2_100 - Decimal(qn) * lg)
            unc65 = (Decimal(qn) * 200 + Decimal(pn) * 5) / Decimal(SCALE65)
            if qn <= k0 and gap_log <= unc65:
                hits.append((idx, pn, qn, float(gap_log), float(unc65)))
            if hits and idx == hits[-1][0] + 1:
                hits[-1] = hits[-1] + (ai,)
                break
            p0, q0, p1, q1 = p1, q1, pn, qn
            rem = Decimal(1) / (rem - ai)
        return Ba, Ea, k0, hits[0]

    b352 = cf_breach_info(352483)
    b372 = cf_breach_info(372787)
    assert b352[3][0] == 61 and b352[3][5] == 11599 and b372[3][0] == 69 and b372[3][5] == 680848

    MAX_A = 410005
    spf = list(range(MAX_A))
    for i in range(2, int(MAX_A ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, MAX_A, i):
                if spf[j] == j: spf[j] = i

    as_list = list(range(370003, 410002, 2))
    N_rc = len(as_list); assert N_rc == 20000 and 185000 + N_rc == 205000 and 205000 * 6 == 1230000
    packed = np.empty((N_rc, 16), dtype=np.uint64); alpf = np.empty(N_rc, dtype=np.float64)
    lgs, als = [None] * N_rc, [None] * N_rc
    POW2_240 = Decimal(1 << 240); DEC_S60, DEC_S65, DEC_S70 = Decimal(SCALE60), Decimal(SCALE65), Decimal(SCALE70)
    new_p = comp_max_pf = 0
    for i, a in enumerate(as_list):
        if spf[a] == a:
            new_p += 1
        else:
            rem, mp = a, 0
            while rem > 1:
                p = spf[rem]; mp = max(mp, p)
                while rem % p == 0: rem //= p
            comp_max_pf = max(comp_max_pf, mp)
        lg = Decimal(a).ln(); al = lg / ln2
        lgs[i], als[i], alpf[i] = lg, al, float(al)
        a240 = int(al * POW2_240); l60, l65, l70 = int(lg * DEC_S60), int(lg * DEC_S65), int(lg * DEC_S70)
        for j in range(4):
            packed[i, j] = (a240 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF
            packed[i, 4 + j] = (l60 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF
            packed[i, 8 + j] = (l65 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF
            packed[i, 12 + j] = (l70 >> (64 * j)) & 0xFFFFFFFFFFFFFFFF

    consts = np.array(
        u256_words(L2_60) + u256_words(U2_60) + u256_words(SCALE60) +
        u256_words(L2_65) + u256_words(U2_65) + u256_words(SCALE65) +
        u256_words(L2_70) + u256_words(U2_70) + u256_words(SCALE70),
        dtype=np.uint64,
    )
    as_arr = np.array(as_list, dtype=np.uint32)
    out_ks, out_km, out_kp = np.empty((N_rc, 3), dtype=np.uint64), np.empty((N_rc, 3), dtype=np.uint64), np.empty((N_rc, 3), dtype=np.uint64)
    out_flags, out_e, out_br = np.empty(N_rc, dtype=np.int32), np.empty(N_rc, dtype=np.int32), np.empty(N_rc, dtype=np.int32)
    out_ai, qm_lo, qm_hi = np.empty(N_rc, dtype=np.uint64), np.empty(N_rc, dtype=np.uint64), np.empty(N_rc, dtype=np.uint64)

    lib.run_rc_batch(N_rc, as_arr.ctypes.data, packed.ctypes.data, alpf.ctypes.data, consts.ctypes.data, c4_global, 10,
                     out_ks.ctypes.data, out_flags.ctypes.data, out_e.ctypes.data, out_br.ctypes.data,
                     out_ai.ctypes.data, qm_lo.ctypes.data, qm_hi.ctypes.data, out_km.ctypes.data, out_kp.ctypes.data)

    assert int(np.sum((out_flags & 8) != 0)) == 0 and int(np.sum((out_flags & 1) != 0)) == N_rc
    over60_all = int(np.sum((out_flags & 2) != 0))
    over65_all = int(np.sum((out_flags & 4) != 0))
    over65_mods = [as_list[i] for i in range(N_rc) if out_flags[i] & 4]
    assert over65_all == 1 and over65_mods == [372787]
    le60_all = N_rc - over60_all
    max_ai_idx = int(np.argmax(out_ai))
    max_ai = (int(out_ai[max_ai_idx]), as_list[max_ai_idx])
    max_e, max_br, max_Ksm = int(np.max(out_e)), int(np.max(out_br)), int(np.max(out_ks))
    top_q = sorted([((int(qm_hi[i]) << 64) | int(qm_lo[i]), as_list[i]) for i in range(N_rc) if qm_hi[i] or qm_lo[i] > 10 ** 19], reverse=True)

    ones, non1, max_T, max_st = [], [], (0, ""), 0
    for i, a in enumerate(as_list):
        lg, al = lgs[i], als[i]; gp_c, gm_c = {}, {}
        for mi in range(3):
            m = mi + 1; Km, Kp = int(out_km[i, mi]), int(out_kp[i, mi])
            if Kp not in gp_c: gp_c[Kp] = (int(Decimal(Kp) * al) + 1) * ln2 - Decimal(Kp) * lg
            if Km not in gm_c: gm_c[Km] = Decimal(Km) * lg - int(Decimal(Km) * al) * ln2
            Tp, Tm = int(Decimal(m) / (Decimal(a - 2) * gp_c[Kp])), int(Decimal(m) / (Decimal(a - 2) * gm_c[Km]))
            if max(Tp, Tm) > max_T[0]:
                max_T = (max(Tp, Tm), f"{a}x{'+' if Tp >= Tm else '-'}1 (m={m})")
            for sgn, Tmax in ((1, Tp), (-1, Tm)):
                for x0 in range(1, Tmax + 1, 2):
                    if a % 3 == 0 and x0 % 3 == 0: continue
                    cur, dl, st_c, ok = x0, m, 0, False
                    while st_c < 200:
                        st_c += 1; y = a * cur + sgn; v = (y & -y).bit_length() - 1; nxt = y >> v
                        if nxt < x0: ok = True; break
                        if nxt == x0: (ones if x0 == 1 else non1).append((a, sgn, m)); ok = True; break
                        if v >= 2:
                            if dl <= 1: ok = True; break
                            dl -= 1
                        cur = nxt
                    assert ok
                    max_st = max(max_st, st_c)

    assert non1 == [] and ones == []
    print(f"  * SCALE65 Breach Anatomy (2/205,000 mod across 1.23M cases, BOTH resolved cleanly by SCALE70!):")
    print(f"    - Breach #1 a = 352,483: q_{b352[3][0]}={b352[3][2]:.4e}<k0, a_62={b352[3][5]:,d} -> gap_log={b352[3][3]:.3e} < unc65={b352[3][4]:.3e} (SCALE70={b352[3][4]*1e-5:.2e}!)")
    print(f"    - Breach #2 a = 372,787: q_{b372[3][0]}={b372[3][2]:.4e}<k0, a_70={b372[3][5]:,d} -> gap_log={b372[3][3]:.3e} < unc65={b372[3][4]:.3e} (SCALE70={b372[3][4]*1e-5:.2e}!)")
    print("  * Route-C [370,003..410,001] (20,000 mod = 120,000 cases -> [3..410,001] = 1,230,000 CASES / 205,000 MOD!): 0/120,000 non-{1} & 0/120,000 {1}!")
    print(f"    - 3-Stage SCALE70 closure: {le60_all:,d}/20,000 ({100.0*le60_all/N_rc:.2f}%) <= SCALE60, {over60_all-over65_all:,d}/20,000 ({100.0*(over60_all-over65_all)/N_rc:.2f}%) at SCALE65, 1/20,000 (a=372,787) at SCALE70 -> 0/20,000 > SCALE70!")
    print(f"    - max CF a_i={max_ai[0]:,d}@a={max_ai[1]}, max_e={max_e}, max_q={top_q[0][0]:.3e}@a={top_q[0][1]}, {new_p:,d} primes + {N_rc-new_p:,d} comp (max_pf={comp_max_pf:,d}); max K_sm={max_Ksm:,d}, max_br={max_br}, max_T={max_T[0]:,d} ({max_T[1]}), max_st={max_st}")

    # =========================================================================
    # [HJ3] FIRST EXPLICIT d = +88 WITNESS (S_{600}, 704-BIT BEAM)
    # =========================================================================
    print("\n[HJ3] FIRST EXPLICIT d = +88 WITNESS (S_{600}, 704-BIT BEAM, 22-POINT 4Z LADDER)")

    min_o = [0]; oo = 0
    for t in range(1, 640):
        while (3 ** oo) < (1 << t): oo += 1
        min_o.append(oo)

    S8 = [1]
    for K in range(2, 17):
        h = 1 << (K - 1); nS = []
        for r in S8:
            for b in (0, h):
                u, ov, ok_s = r + b, 0, True
                for s in range(1, K + 1):
                    if u & 1: ov += 1; u = (3 * u + 1) >> 1
                    else: u >>= 1
                    if ov < min_o[s]: ok_s = False; break
                if ok_s: nS.append(r + b)
        S8 = nS
        if K in (8, 12, 16):
            bm = set(S8); M = 1 << K
            assert sorted({r % 128 for r in S8 if ((r + 88) % M) in bm}) == [39, 71, 103, 111]

    kc, oc, dpc = ctypes.c_int32(), ctypes.c_int32(), ctypes.c_double()
    w11 = (ctypes.c_uint64 * 11)()
    lib.beam_hunt_704(650, 400, 88, 0.0, 39, 575, ctypes.byref(kc), ctypes.byref(oc), w11, ctypes.byref(dpc))
    r1_88 = sum(int(w11[i]) << (64 * i) for i in range(11))
    assert (kc.value, oc.value) == (600, 380) and min_o[600] == 379 and r1_88 < (1 << 600) and r1_88 % 128 == 39

    o88_0, v88_0, dc88_0, t88_0 = verify_pair_exact(r1_88, r1_88 + 88, 600)
    o88_a, v88_a, dc88_a, _ = verify_pair_exact((1 << 650) + r1_88, (1 << 650) + r1_88 + 88, 600)
    assert o88_0 == o88_a == 380 and dc88_0 == dc88_a == 88 * (3 ** 380)

    ladder22 = [
        (4, 32, 34), (8, 58, 67), (12, 85, 94), (16, 110, 119), (20, 137, 151), (24, 163, 171), (28, 189, 206), (32, 216, 228),
        (36, 242, 249), (40, 268, 279), (44, 294, 308), (48, 322, 330), (52, 348, 363), (56, 374, 387), (60, 400, 421), (64, 425, 443),
        (68, 450, 468), (72, 480, 497), (76, 500, 523), (80, 530, 550), (84, 550, 574), (88, 575, 600),
    ]
    mx_d = sum(d for d, _, _ in ladder22) / 22; my_d = sum(k for _, _, k in ladder22) / 22
    slp_d = sum((d - mx_d) * (k - my_d) for d, _, k in ladder22) / sum((d - mx_d) ** 2 for d, _, _ in ladder22)
    int_d = my_d - slp_d * mx_d

    print("  * S_8 Lock-In for d=+88 (invariant K=8..16): ONLY 4/128 classes {39, 71, 103, 111} mod 128 ({7, 39, 47} mod 64)!")
    print(f"  * First Explicit d=+88 Witness (704-bit Beam w=400, 39 mod 128, K=575 delta={dpc.value:.5f}): r1={r1_88:,d} (<2^600, mod128=39), r2=r1+88!")
    print(f"    - Exact S_600 merge (o=380 == MIN_O[600]+1, c1-c2=88*3^380) verified at off=0 (val={v88_0:,d}) & off=2^650 (val={v88_a:,d}), tails={t88_0}!")
    print(f"  * 4Z 22-Point Ladder K_min(d)/d (d=4..88): [(88, 600, {600/88:.4f})] | 22-pt OLS ~ {slp_d:.4f}*d + {int_d:.4f} (600/88=6.8182!)")

    # =========================================================================
    # [HJ4] m = 111..115 [5..31], m = 171..176 [3..1,001], & DR [751..799] (<= 250)
    # =========================================================================
    print("\n[HJ4] m = 111..115 [5..31], m = 171..176 [3..1,001] (CLOSING m <= 176!), & DR [751..799] (<= 250)")

    out_x0_c = (ctypes.c_uint64 * 128)()

    def census_m_c(m_val, a_list, check_x1=False):
        prim, sub, fixed1 = [], [], []
        bgt1 = 0; max_b = (0, "")
        for a in a_list:
            pa = a ** m_val; k0 = pa.bit_length()
            for is_p, k in ((True, k0), (False, k0 - 1)):
                sgn = 1 if is_p else -1; p2 = 1 << k; rf = math.exp(k * log2_f / m_val)
                if is_p:
                    if rf - a > 1.01: b = 1
                    else:
                        b = max(1, int(1.0 / (rf - a)) - 1) if rf > a else 1
                        while (a * b + 1) ** m_val >= p2 * (b ** m_val): b += 1
                        assert b == 1 or (a * (b - 1) + 1) ** m_val >= p2 * ((b - 1) ** m_val)
                else:
                    if a - rf > 1.01: b = 1
                    else:
                        b = max(1, int(1.0 / (a - rf)) - 1) if a > rf else 1
                        while (a * b - 1) ** m_val <= p2 * (b ** m_val): b += 1
                        assert b == 1 or (a * (b - 1) - 1) ** m_val <= p2 * ((b - 1) ** m_val)
                lbl = f"{a}x+1" if is_p else f"{a}x-1"
                if b > max_b[0]: max_b = (b, f"{lbl} (K={k})")
                if b > 1:
                    bgt1 += 1
                    nh = lib.census_scan_c(a, sgn, b, m_val, k, out_x0_c, 128)
                    assert nh <= 128
                    for idx in range(nh):
                        x0 = int(out_x0_c[idx]); cur, seen, tv = x0, [], 0
                        for _ in range(m_val):
                            seen.append(cur); y = a * cur + sgn; v = (y & -y).bit_length() - 1; tv += v; cur = y >> v
                        if cur == x0 and tv == k and x0 == min(seen):
                            us = len(set(seen))
                            if us == 1: fixed1.append(lbl)
                            elif us == m_val: prim.append((lbl, k, tuple(seen)))
                            else: sub.append((lbl, k, us, tuple(seen[:us])))
        x1 = []
        if check_x1:
            for a in a_list:
                for sgn, lbl in ((1, f"{a}x+1"), (-1, f"{a}x-1")):
                    cur, seen, tv = 1, [], 0
                    for _ in range(m_val):
                        seen.append(cur); y = a * cur + sgn; v = (y & -y).bit_length() - 1; tv += v; cur = y >> v
                    if cur == 1 and len(set(seen)) > 1:
                        x1.append((lbl, tv, len(set(seen))))
        return max_b, bgt1, prim, sub, len(fixed1), x1

    for m_val in (111, 112, 113, 114, 115):
        mb, bg, pr, sb, f1, _ = census_m_c(m_val, range(5, 32, 2))
        assert pr == sb == [] and f1 == 0 and bg == 28
        print(f"  * m={m_val} [5..31] (14 mod = 28 signs CLOSED!): max_B_min={mb}, B>1={bg}/28, 0 prim {m_val}-cycles (sub=[], 0 {{1}})")

    for m_val, exp_sub, exp_x1 in (
        (171, [], []),
        (172, [("181x+1", 1290, 2, (27, 611)), ("181x+1", 1290, 2, (35, 99))], [("5x+1", 430, 2)]),
        (173, [], []),
        (174, [("181x+1", 1305, 2, (27, 611)), ("181x+1", 1305, 2, (35, 99))], [("5x+1", 435, 2)]),
        (175, [], []),
        (176, [("181x+1", 1320, 2, (27, 611)), ("181x+1", 1320, 2, (35, 99))], [("5x+1", 440, 2)]),
    ):
        mb, bg, pr, sb, f1, x1 = census_m_c(m_val, range(3, 1002, 2), check_x1=True)
        assert pr == [] and sb == exp_sub and f1 == 4 and x1 == exp_x1
        extra = "sub=[], fixed1_k0=4, x0=1=[]" if not exp_sub else f"sub=2: 2x 181x+1 2-cyc, fixed1_k0=4, x0=1={exp_x1[0]}"
        print(f"  * m={m_val} [3..1,001] (500 mod = 1,000 signs): max_B_min={mb}, B>1={bg}/1,000, 0 prim {m_val}-cycles ({extra})")

    def c_pass(a, xs_all, targets, sgn, tables):
        if len(xs_all) == 0 or not targets: return []
        B_MAC, _, tab_s, tab_tv, tab_coef, tab_add, t1_s, t1_tv, t1_coef, t1_add, max_stp = tables
        k_arr = np.ascontiguousarray([t[0] for t in targets], dtype=np.int32)
        K_arr = np.ascontiguousarray([t[1] for t in targets], dtype=np.int32)
        B_arr = np.ascontiguousarray([t[2] for t in targets], dtype=np.uint64)
        xs_c = np.ascontiguousarray(xs_all, dtype=np.uint64)
        out_x, out_k = np.empty(1024, dtype=np.uint64), np.empty(1024, dtype=np.int32)
        nh_c = lib.dr_scan_c(a, sgn, xs_c.ctypes.data, len(xs_c), k_arr.ctypes.data, K_arr.ctypes.data, B_arr.ctypes.data, len(targets),
                             B_MAC, max_stp, tab_s.ctypes.data, tab_tv.ctypes.data, tab_coef.ctypes.data, tab_add.ctypes.data,
                             t1_s.ctypes.data, t1_tv.ctypes.data, t1_coef.ctypes.data, t1_add.ctypes.data, out_x.ctypes.data, out_k.ctypes.data, 1024)
        assert nh_c <= 1024
        hits = []
        for idx in range(nh_c):
            x0, k = int(out_x[idx]), int(out_k[idx]); cur, seen = x0, []
            for _ in range(k):
                seen.append(cur); y = a * cur + sgn; cur = y >> ((y & -y).bit_length() - 1)
            if cur == x0 and len(set(seen)) == k and x0 == min(seen):
                hits.append((k, tuple(seen)))
        return hits

    def check_dr_c(a_val, k_lim, B_MAC, max_stp, K_SIEVE):
        pa = 1; rp, rm = [], []
        for k in range(1, k_lim + 1):
            pa *= a_val; k0 = pa.bit_length(); p20, p21 = 1 << k0, 1 << (k0 - 1)
            r0_f = math.exp(k0 * log2_f / k); b0 = 1
            if r0_f <= a_val + 1.001:
                b0 = max(1, int(1.0 / (r0_f - a_val)))
                if r0_f - a_val < 1e-4 or abs(k * math.log(a_val + 1.0 / b0) - k0 * log2_f) < 1e-6 or abs(k * math.log(a_val + 1.0 / max(1, b0 - 1)) - k0 * log2_f) < 1e-6:
                    r0 = (Decimal(k0) * ln2 / Decimal(k)).exp(); b0 = max(1, int(Decimal(1) / (r0 - a_val)) - 1)
                    while (a_val * b0 + 1) ** k >= p20 * (b0 ** k): b0 += 1
                else:
                    if b0 == 1 and k * math.log(a_val + 1.0) >= k0 * log2_f: b0 = 2
                    elif k * math.log(a_val + 1.0 / b0) >= k0 * log2_f: b0 += 1
            rp.append((k, k0, b0))
            r1_f = math.exp((k0 - 1) * log2_f / k); b1 = 1
            if r1_f >= a_val - 1.001:
                b1 = max(1, int(1.0 / (a_val - r1_f)))
                if a_val - r1_f < 1e-4 or abs(k * math.log(a_val - 1.0 / b1) - (k0 - 1) * log2_f) < 1e-6 or abs(k * math.log(a_val - 1.0 / max(1, b1 - 1)) - (k0 - 1) * log2_f) < 1e-6:
                    r1 = (Decimal(k0 - 1) * ln2 / Decimal(k)).exp(); b1 = max(1, int(Decimal(1) / (a_val - r1)) - 1)
                    while b1 == 1 or (a_val * b1 - 1) ** k <= p21 * (b1 ** k):
                        if b1 == 1 and (a_val - 1) ** k > p21: break
                        b1 += 1
                else:
                    if b1 == 1 and k * math.log(a_val - 1.0) <= (k0 - 1) * log2_f: b1 = 2
                    elif k * math.log(a_val - 1.0 / b1) <= (k0 - 1) * log2_f: b1 += 1
            rm.append((k, k0 - 1, b1))

        res = {}; M_S = 1 << K_SIEVE
        for sgn, tbl, lbl in ((+1, rp, f"{a_val}x+1"), (-1, rm, f"{a_val}x-1")):
            pk = max(tbl, key=lambda t: t[2]); bmax = pk[2]; cycs = []
            if bmax > 1:
                assert pk[1] + 256 < 254 * 64
                tab = build_ax_tables(a_val, sgn, B_MAC, max_stp)
                mod_ok = np.zeros(a_val, dtype=bool)
                for e in range(a_val): mod_ok[(sgn * pow(2, e, a_val)) % a_val] = True
                hi_low = min(bmax, M_S)
                xs_low = np.arange(1, hi_low, 2, dtype=np.uint64)
                xs_low = xs_low[mod_ok[xs_low % np.uint64(a_val)]]
                cycs.extend(c_pass(a_val, xs_low, tbl, sgn, tab))
                if bmax > M_S:
                    sd = build_ax_sieve(a_val, sgn, K_SIEVE)
                    qs = np.arange(1, (bmax - 1) // M_S + 1, dtype=np.uint64) * np.uint64(M_S)
                    xs_hi = (qs[:, None] + sd[K_SIEVE][None, :]).ravel()
                    mask = (xs_hi < bmax) & mod_ok[xs_hi % np.uint64(a_val)]
                    cycs.extend(c_pass(a_val, xs_hi[mask], [t for t in tbl if t[2] > M_S], sgn, tab))
            res[lbl] = (bmax, pk[0], pk[1], cycs)
        return res

    for a_val in range(751, 800, 2):
        dr = check_dr_c(a_val, 250, 12, 4, 12)
        lp, lm = f"{a_val}x+1", f"{a_val}x-1"
        assert dr[lp][3] == [] and dr[lm][3] == []
        print(f"  * DR ({a_val}x+-1 <=250): {lp} B_max={dr[lp][0]:,d}(k={dr[lp][1]},K={dr[lp][2]}) EMPTY; {lm} B_max={dr[lm][0]:,d}(k={dr[lm][1]},K={dr[lm][2]}) EMPTY")

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT HJ ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
