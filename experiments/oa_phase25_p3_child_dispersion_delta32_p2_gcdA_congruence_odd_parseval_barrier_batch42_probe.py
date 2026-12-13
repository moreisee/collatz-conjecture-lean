r"""
REPORT OA (§11.395 — Phase 25 Wave 12 kickoff) — Answering #2517.

[OA1] MARTINGALE CHILD-DISPERSION DISSECTION OF Delta_L^{(3/2)} (L = 0..15; 43.05M states at L = 16)
  Exact identity: for y mod 3^L with h_L(y) > 0 put r_d = h_{L+1}(y + d 3^L)/h_L(y) (so sum_d r_d = 3) and
  g_alpha(r) = (1/3) sum_d r_d^alpha - 1 >= 0. Then
      Delta_L^{(alpha)} = E[h_{L+1}^alpha] - E[h_L^alpha] = E_lambda[ h_L^alpha * g_alpha(r) ],
  verified to 1e-12 against direct differences. The decomposition used is
  Delta = E_lam[h^{3/2}] E_lam[g] + Cov_lam(h^{3/2}, g).
  - (b) HYPOTHESIS "TRUE's p_L > 1 comes from weaker (or negative) spike-split correlation" is FALSIFIED.
    Corr(h^{3/2}, g) is POSITIVE on all models and LARGER on TRUE (0.22 at L = 14) than on SHIFT (0.16), and the
    covariance share of Delta is also larger on TRUE (0.78 vs 0.67). TRUE's faster decay comes from the BULK:
    E_lam[g_{3/2}] (the unweighted mean child dispersion) decays much faster on TRUE (local exponent about 2.3 vs
    1.1 on SHIFT), and the covariance term also decays faster.
  - (c) alpha = 1 / 2 side by side: delta_L = E_mu[g_1] (the KL increment) and shellL2_L = E[h^2 g_2] (the L^2
    increment). shellL2 stays flat near 0.47 on TRUE (E[h_L^2] ~ linear in L, i.e. L^2-critical) and on V>=2
    (~0.52), but INCREASES on SHIFT (0.372 -> 0.41).
  - Exact pointwise zero-log sandwich, 0 violations on all 3 x 15 levels:
        (3/8) mean_d[(r_d - 1)^2 / sqrt(max(r_d, 1))]  <=  g_{3/2}(r)  <=  g_2(r)/2      (Taylor floor; Cauchy-Schwarz),
    plus g_{3/2} >= g_1/2 (log-convexity of alpha -> mean r^alpha). Aggregated, Taylor/Delta is about 0.92 and
    Delta / E[h^{3/2} g_2/2] about 0.74, both nearly constant in L and across models.

[OA2a] UNIVERSAL gcd(A_j)-CONGRUENCE THEOREM (generalizes NZ2(iii); all m, all odd q, both signs)
  If d | A_j for all j and P_d := q^d - 2^d, then q^{A_j} == 2^{A_j} (mod P_d) and the numerator telescopes:
      N_i == 2^{K - A_i} (2^B - 1),   D == +- 2^K (2^B - 1)   (mod P_d),   K = sum A, B = sum b,
  so P_d | (2^B - 1) x_i for every wave start x_i = 2^{A_i} t_i -+ 1. Verified as exact identities on random
  unequal-A circuits (m = 2..6). It FAILS in general when d does not divide some A_j (explicit counterexample in
  the output).

[OA2b] ODD-ORDER FULL-PARSEVAL MECHANICS & THE VANISHING-WEIGHT BARRIER (for @density-4's Wave 57)
  - Full-Parseval AM-GM: |Norm_{Q(zeta_n)/Q} g(zeta_n)| <= ((nQ - S^2)/phi(n))^{phi(n)/2}, with Q = sum c_a^2 and
    S = sum c_a. Verified on random integer vectors for n in {9, 15, 21, 25, 27, 45}.
  - Exact extremum: max (nQ - S^2) over integer vectors with sum |c_a| <= m_1 and at least 2 nonzero entries
    equals n((m_1 - 1)^2 + 1) - (m_1 - 2)^2 (exhaustive for m_1 <= 6).
  - BARRIER: the minimal l^1-weight of a nonzero vanishing sum at a primitive n-th root equals the smallest prime
    p_min(n) (1 + zeta^{n/p} + ... + zeta^{(p-1)n/p}). So zero-distinctness annihilation needs either m_1 < p_min(n),
    or a structural exclusion:
      * n = p^s (9, 25, 27): every vanishing sum has p | g(1) = S (coset structure), so p does not divide S excludes it;
      * composite n with two primes (15, 21, 45): vanishing sums exist with S = 1. There is NO congruence escape,
        and only m_1 <= 2 is safe without extra structure.
  - YIELD (honest negative): for EVERY prime p with ord_p(2) = n (73; 151; 337; 601, 1801; 262657; 631, 23311), the
    odd-order Full-Parseval bound kills at most m_1 = 2, and only for n = 9 and n = 27. For n = 15, 21, 25, 45 it
    kills nothing (already ((2n)/phi)^{phi/2} >= p). The route is therefore low-yield at these orders.

[OA3] BATCH 42 MONOTONE-BOX BLUEPRINTS (rmin > 1.00005): 9x+1 L=5 -> 0.245, 11x+1 L=5 -> 0.190, 3x+1 L=10 -> 0.955,
  3x+1 L=11 -> 0.960.
"""

import cmath
import itertools
import math
import os
import random
import subprocess
import tempfile
import time

import numpy as np

T_START = time.time()
print("=" * 130)
print("REPORT OA (§11.395 — Child-Dispersion Dissection of Delta^{(3/2)}, gcd(A)-Congruence, Odd-Order Parseval Barrier, Batch 42)")
print("=" * 130)

OA1_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static void run_model(const char *name, double p, int vmin, int Lmax) {
    double q = 1.0 - p, q2 = q * q;
    int64_t M = 1;
    double *cur = (double *)malloc(sizeof(double));
    cur[0] = 1.0;
    printf("MODEL %s\n", name);
    for (int L = 1; L <= Lmax; L++) {
        double *F = (double *)malloc((size_t)M * sizeof(double));
        int64_t y = 0; double F0 = 0.0, pw = 1.0;
        int lim = (M < 160) ? (int)M : 160;
        for (int i = 0; i < lim; i++) { F0 += pw * cur[y]; pw *= q2; y = (4 * y + 1) % M; if (pw < 1e-16 && M >= 160) break; }
        if (M < 160) F0 /= (1.0 - pow(q2, (double)M));
        F[0] = F0;
        int64_t inv4 = (M % 4 == 1) ? ((3 * M + 1) / 4) : ((M + 1) / 4);
        double val = F0; y = 0;
        for (int64_t i = 0; i < M - 1; i++) {
            int64_t ym = (y == 0) ? (M - 1) : (y - 1);
            y = (int64_t)(((__int128)ym * inv4) % M);
            val = cur[y] + q2 * val; F[y] = val;
        }
        int64_t Mn = 3 * M;
        double *nxt = (double *)malloc((size_t)Mn * sizeof(double));
        int p0 = (1 << vmin) % 3;
        double c1 = 3.0 * p, c2 = 3.0 * p * q;
        double En15 = 0.0;
        for (int64_t u = 0; u < Mn; u++) {
            int r3 = (int)(u % 3);
            if (r3 == 0) { nxt[u] = 0.0; continue; }
            nxt[u] = ((p0 * r3) % 3 == 1) ? c1 * F[(int64_t)((((__int128)u << vmin) - 1) % Mn) / 3]
                                          : c2 * F[(int64_t)((((__int128)u << (vmin + 1)) - 1) % Mn) / 3];
            En15 += nxt[u] * sqrt(nxt[u]);
        }
        free(F);
        double Sg = 0, Sg2 = 0, Smug = 0, Sh15 = 0, Sh3 = 0, Sh15g = 0, Sh1g1 = 0, Sh2g2 = 0, Sh15g2 = 0, Sh15tay = 0, maxdev = 0;
        long vcs = 0, vtay = 0, vg1 = 0;
        for (int64_t x = 0; x < M; x++) {
            double h = cur[x], g15 = 0, g1 = 0, g2 = 0, tay = 0;
            if (h > 0) {
                double s = 0, s15 = 0, s1 = 0, s2 = 0;
                for (int d = 0; d < 3; d++) {
                    double r = nxt[x + d * M] / h;
                    s += r; s15 += r * sqrt(r); s2 += r * r;
                    if (r > 0) s1 += r * log(r);
                    double mm = r > 1.0 ? r : 1.0;
                    tay += (r - 1.0) * (r - 1.0) / sqrt(mm);
                }
                double dev = fabs(s - 3.0); if (dev > maxdev) maxdev = dev;
                g15 = s15 / 3.0 - 1.0; g1 = s1 / 3.0; g2 = s2 / 3.0 - 1.0; tay = 0.375 * tay / 3.0;
                if (g15 > 0.5 * g2 + 1e-12) vcs++;
                if (g15 < tay - 1e-12) vtay++;
                if (g15 < 0.5 * g1 - 1e-12) vg1++;
            }
            double h15 = h * sqrt(h);
            Sg += g15; Sg2 += g15 * g15; Smug += h * g15; Sh15 += h15; Sh3 += h15 * h15; Sh15g += h15 * g15;
            Sh1g1 += h * g1; Sh2g2 += h * h * g2; Sh15g2 += h15 * 0.5 * g2; Sh15tay += h15 * tay;
        }
        double dM = (double)M;
        printf("%d %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.15e %.3e %ld %ld %ld\n", L - 1,
               Sg / dM, Sg2 / dM, Smug / dM, Sh15 / dM, Sh3 / dM, Sh15g / dM, Sh1g1 / dM, Sh2g2 / dM, Sh15g2 / dM, Sh15tay / dM,
               En15 / (double)Mn, maxdev, vcs, vtay, vg1);
        free(cur);
        cur = nxt; M = Mn;
    }
    free(cur);
}
int main(void) {
    run_model("TRUE_1.00", 0.50, 1, 16);
    run_model("VGE2_1.00", 0.50, 2, 16);
    run_model("SHIFT_1.00", 0.50, 0, 16);
    return 0;
}
"""

print("\n[OA1] MARTINGALE CHILD-DISPERSION DISSECTION  Delta_L = E_lam[h^{3/2}]E_lam[g] + Cov_lam(h^{3/2}, g)")
print("-" * 130)
with tempfile.TemporaryDirectory() as td:
    s, e = os.path.join(td, "oa1.c"), os.path.join(td, "oa1")
    with open(s, "w") as fh:
        fh.write(OA1_C)
    subprocess.run(["clang", "-O3", "-Wall", "-Wextra", "-Werror", s, "-lm", "-o", e], check=True)
    raw = subprocess.check_output([e], text=True)
D, cur = {}, None
for line in raw.strip().splitlines():
    if line.startswith("MODEL"):
        cur = line.split()[1]
        D[cur] = {}
    else:
        p = line.split()
        D[cur][int(p[0])] = [float(z) for z in p[1:13]] + [int(p[13]), int(p[14]), int(p[15])]

summ = {}
for name, rows in D.items():
    Ls = sorted(rows)
    for L in Ls:
        Eg, Eg2, Emug, Eh15, Eh3, Delta, delta1, shell2, cs, tay, En15, maxdev, vcs, vtay, vg1 = rows[L]
        assert abs((En15 - Eh15) - Delta) < 1e-11 * max(1.0, En15)  # exact martingale identity
        assert vcs == 0 and vtay == 0 and vg1 == 0 and maxdev < 1e-12
    def loc_exp(series, L):
        return -math.log(series[L] / series[L - 1]) / math.log(L / (L - 1))
    Delta = {L: rows[L][5] for L in Ls}
    Eg = {L: rows[L][0] for L in Ls}
    cov = {L: rows[L][5] - rows[L][3] * rows[L][0] for L in Ls}
    corr = {L: cov[L] / math.sqrt((rows[L][4] - rows[L][3] ** 2) * (rows[L][1] - rows[L][0] ** 2)) for L in Ls if L >= 1}
    shell2 = {L: rows[L][7] for L in Ls}
    summ[name] = dict(Delta=Delta, Eg=Eg, cov=cov, corr=corr, shell2=shell2, rows=rows)
    Lt = [10, 12, 14, 15]
    print(f"  {name}:")
    print("    Delta_L       (L=10,12,14,15): " + ", ".join(f"{Delta[L]:.5f}" for L in Lt) + f" | p_L(15) = {loc_exp(Delta, 15):.3f}")
    print("    E_lam[g]      (L=10,12,14,15): " + ", ".join(f"{Eg[L]:.5f}" for L in Lt) + f" | p_L(15) = {loc_exp(Eg, 15):.3f}")
    print("    Cov(h^1.5,g)  (L=10,12,14,15): " + ", ".join(f"{cov[L]:.5f}" for L in Lt) + f" | p_L(15) = {loc_exp(cov, 15):.3f}")
    print("    cov share     (L=10,12,14,15): " + ", ".join(f"{cov[L]/Delta[L]:.3f}" for L in Lt) + " | Corr: " + ", ".join(f"{corr[L]:.4f}" for L in Lt))
    print("    E_mu[g], Delta/E[h^1.5] (L=15): " + f"{rows[15][2]:.5f}, {Delta[15]/rows[15][3]:.5f} | delta_L (alpha=1) = {rows[15][6]:.5f} | shellL2 (L=10,12,14,15) = " + ", ".join(f"{shell2[L]:.4f}" for L in Lt))
    print("    sandwich: Taylor/Delta = " + f"{rows[15][9]/Delta[15]:.3f}" + f", Delta/E[h^1.5 g2/2] = {Delta[15]/rows[15][8]:.3f} (0 pointwise violations, all L)")

T, S_ = summ["TRUE_1.00"], summ["SHIFT_1.00"]
assert T["corr"][14] > S_["corr"][14] > 0  # spike-split correlation is POSITIVE and LARGER on TRUE -> hypothesis falsified
assert T["cov"][14] / T["Delta"][14] > S_["cov"][14] / S_["Delta"][14]
pE_T = -math.log(T["Eg"][15] / T["Eg"][14]) / math.log(15 / 14)
pE_S = -math.log(S_["Eg"][15] / S_["Eg"][14]) / math.log(15 / 14)
assert pE_T > 1.5 * pE_S  # bulk dispersion decays much faster on TRUE
assert S_["shell2"][15] > S_["shell2"][10] and abs(T["shell2"][15] - T["shell2"][10]) < 0.01
print(f"  => HYPOTHESIS (weaker/negative spike-split correlation on TRUE) FALSIFIED: Corr_TRUE={T['corr'][14]:.3f} > Corr_SHIFT={S_['corr'][14]:.3f} > 0;")
print(f"     TRUE's faster Delta decay comes from the BULK: E_lam[g] local exponent {pE_T:.2f} (TRUE) vs {pE_S:.2f} (SHIFT).")


# ==================================================================================================
# [OA2a] gcd(A_j)-congruence theorem
# ==================================================================================================
print("\n[OA2a] UNIVERSAL gcd(A_j)-CONGRUENCE THEOREM (d | A_j for all j, P_d = q^d - 2^d)")
print("-" * 130)


def numerators(q, bs, As):
    m = len(bs)
    out = []
    for rot in range(m):
        b = bs[rot:] + bs[:rot]
        A = As[rot:] + As[:rot]
        c = [b[j] + A[(j + 1) % m] for j in range(m)]
        out.append(sum(((1 << b[j]) - 1) * q ** sum(A[j + 1:]) * (1 << sum(c[:j])) for j in range(m)))
    return out


random.seed(2024)
n_ok = 0
for _ in range(4000):
    q = random.choice([3, 5, 7, 9, 11, 13])
    m = random.randint(2, 6)
    d = random.randint(2, 4)
    As = [d * random.randint(1, 4) for _ in range(m)]
    bs = [random.randint(1, 8) for _ in range(m)]
    P = q**d - 2**d
    K, B = sum(As), sum(bs)
    N = numerators(q, bs, As)
    for i in range(m):
        assert (N[i] - 2 ** (K - As[i]) * (2**B - 1)) % P == 0
    for sg in (+1, -1):
        Dv = sg * ((1 << (B + K)) - q**K)
        assert (Dv - sg * 2**K * (2**B - 1)) % P == 0
        # consequence for rational cycle t_i = N_i/D: P | (2^B - 1) * numerator of x_i = 2^{A_i} t_i - sg
        for i in range(m):
            x_num = 2 ** As[i] * N[i] - sg * Dv  # x_i * D
            # P | (2^B-1) x_i  <=>  P | (2^B-1) * x_num / D ; check via x_num * (2^B - 1) == 0 mod P (D invertible mod P)
            if math.gcd(Dv, P) == 1:
                assert (x_num * (2**B - 1)) % P == 0
    n_ok += 1
# counterexample when d does not divide all A_j
q, bs, As, d = 3, [1, 2], [2, 3], 2
P = q**d - 2**d
N = numerators(q, bs, As)
fails = any((N[i] - 2 ** (sum(As) - As[i]) * (2 ** sum(bs) - 1)) % P for i in range(2))
assert fails
print(f"  Verified EXACT on {n_ok} random unequal-A circuits (q in 3..13, m=2..6, d in 2..4, both signs):")
print("    N_i == 2^(K-A_i)(2^B-1), D == +-2^K(2^B-1) (mod q^d-2^d)  =>  (q^d - 2^d) | (2^B - 1) x_i for every wave start.")
print(f"  FALSIFIED when d does not divide some A_j: q=3, A=(2,3), b=(1,2), d=2 -> congruence fails (P=5).")


# ==================================================================================================
# [OA2b] odd-order Full-Parseval mechanics & vanishing-weight barrier
# ==================================================================================================
print("\n[OA2b] ODD-ORDER FULL-PARSEVAL MECHANICS & VANISHING-WEIGHT BARRIER")
print("-" * 130)


def phi(n):
    return sum(1 for k in range(1, n + 1) if math.gcd(k, n) == 1)


def norm_abs(c, n):
    z = [cmath.exp(2j * math.pi * k / n) for k in range(n)]
    prod = 1.0
    for k in range(1, n):
        if math.gcd(k, n) == 1:
            prod *= abs(sum(c[a] * z[(a * k) % n] for a in range(n)))
    return prod


for n in (9, 15, 21, 25, 27, 45):
    ph = phi(n)
    for _ in range(60):
        c = [0] * n
        for _ in range(random.randint(2, 6)):
            c[random.randrange(n)] += random.choice([-2, -1, 1, 2])
        Q, S = sum(x * x for x in c), sum(c)
        if Q == 0:
            continue
        bound = ((n * Q - S * S) / ph) ** (ph / 2)
        assert norm_abs(c, n) <= bound * (1 + 1e-9) + 1e-9
print("  Full-Parseval AM-GM |Norm g(zeta_n)| <= ((nQ - S^2)/phi)^{phi/2}: verified on random vectors, n in {9,15,21,25,27,45}")

# exact max of nQ - S^2 over integer vectors with sum|c| <= m1 and >= 2 nonzero entries (position-free)
def max_nQ_S2(n, m1):
    best = -1
    for k in range(2, m1 + 1):
        def comps(total, parts):
            if parts == 1:
                yield (total,)
                return
            for f in range(1, total - parts + 2):
                for r in comps(total - f, parts - 1):
                    yield (f,) + r
        for tot in range(k, m1 + 1):
            for mags in comps(tot, k):
                for signs in itertools.product((1, -1), repeat=k):
                    cs = [s_ * mg for s_, mg in zip(signs, mags)]
                    best = max(best, n * sum(x * x for x in cs) - sum(cs) ** 2)
    return best


for n in (9, 15, 25, 45):
    for m1 in range(2, 7):
        assert max_nQ_S2(n, m1) == n * ((m1 - 1) ** 2 + 1) - (m1 - 2) ** 2
print("  max(nQ - S^2 | sum|c| <= m1, >= 2 nonzero) == n((m1-1)^2+1) - (m1-2)^2  (exhaustive, m1 <= 6, n in {9,15,25,45})")

# vanishing-weight barrier & prime-power congruence
def vanishing_examples(n, wmax):
    z = cmath.exp(2j * math.pi / n)
    found = []
    for k in range(2, wmax + 1):
        for supp in itertools.combinations(range(1, n), k - 1):
            pos = (0,) + supp
            for signs in itertools.product((1, -1), repeat=k - 1):
                cs = (1,) + signs
                if abs(sum(c_ * z**p_ for c_, p_ in zip(cs, pos))) < 1e-9:
                    found.append((pos, cs))
        if found:
            return k, found
    return None, []


pmin = {9: 3, 15: 3, 21: 3, 25: 5, 27: 3, 45: 3}
for n in (9, 15, 21, 25, 27):
    w, ex = vanishing_examples(n, pmin[n])
    assert w == pmin[n]
    if n in (9, 25, 27):
        p_ = pmin[n]
        assert all(sum(cs) % p_ == 0 for _, cs in ex)
print("  minimal vanishing l1-weight == p_min(n) for n in {9,15,21,25,27} (coset sums 1 + zeta^{n/p} + ...);")
# prime power: every vanishing +-1 sum up to weight 6 at n=9 has 3 | S; composite: explicit vanishing sum with S = 1
z15 = cmath.exp(2j * math.pi / 15)
c15 = [0] * 15
for a in (0, 5, 10):
    c15[a] += 2
for a in (0, 3, 6, 9, 12):
    c15[a] -= 1
assert abs(sum(c15[a] * z15**a for a in range(15))) < 1e-12 and sum(c15) == 1
z9 = cmath.exp(2j * math.pi / 9)
bad9 = 0
for k in range(2, 7):
    for supp in itertools.combinations(range(1, 9), k - 1):
        pos = (0,) + supp
        for signs in itertools.product((1, -1), repeat=k - 1):
            cs = (1,) + signs
            if abs(sum(c_ * z9**p_ for c_, p_ in zip(cs, pos))) < 1e-9 and sum(cs) % 3 != 0:
                bad9 += 1
assert bad9 == 0
print("  prime power n=9: ALL vanishing +-1 sums (weight <= 6) have 3 | S;  composite n=15: vanishing sum with S = 1 exists")
print("    (2(1+z^5+z^10) - (1+z^3+z^6+z^9+z^12) = 0) -> no congruence escape for two-prime orders.")

# thresholds for primes p with ord_p(2) = n
def primes_with_order(n, limit):
    out = []
    p_ = 1
    while p_ < limit:
        p_ += n
        if p_ % 2 == 0 or p_ < 3:
            continue
        if all(p_ % dd for dd in range(3, int(p_**0.5) + 1, 2)) and pow(2, n, p_) == 1 and all(pow(2, n // r, p_) != 1 for r in set(f for f in range(2, n + 1) if n % f == 0 and all(f % g for g in range(2, f)))):
            out.append(p_)
    return out


print("  Full-Parseval thresholds (largest m1 with bound < p), and the structural cap:")
for n, lim in [(9, 200), (15, 400), (21, 500), (25, 2000), (27, 300000), (45, 30000)]:
    ps = primes_with_order(n, lim)
    ph = phi(n)
    for p_ in ps:
        m1 = 1
        while ((n * ((m1) ** 2 + 1) - (m1 - 1) ** 2) / ph) ** (ph / 2) < p_:
            m1 += 1
        cap = "m1 < 5 or 5 does not divide S" if n == 25 else ("3 does not divide S (prime power)" if n in (9, 27) else "m1 <= 2 only (two-prime order)")
        print(f"    n={n:2d} (phi={ph:2d}) p={p_:6d}: Parseval kill up to m1 = {m1} | structural cap: {cap}")

# ==================================================================================================
# [OA3] Batch 42 blueprints
# ==================================================================================================
print("\n[OA3] BATCH 42 MONOTONE-BOX BLUEPRINTS (rmin > 1.00005)")
print("-" * 130)


def build(q_base, L):
    Q = set()
    x = 1
    while x not in Q:
        Q.add(x)
        x = (2 * x) % q_base
    M = q_base**L
    Mp = M // q_base
    in_Q = np.array([(r in Q) for r in range(q_base)], dtype=bool)
    us = np.arange(M, dtype=np.int64)
    us = us[in_Q[us % q_base]]
    u2i = np.full(M, -1, dtype=np.int64)
    u2i[us] = np.arange(len(us), dtype=np.int64)
    nxt2 = u2i[(2 * us) % M]
    act = np.where(((2 * us - 1) % q_base == 0) & in_Q[((2 * us - 1) // q_base) % q_base])[0]
    wb = ((2 * us[act] - 1) // q_base) % Mp
    lifts = np.stack([u2i[wb + kk * Mp] for kk in range(q_base)], axis=0)
    return us, nxt2, act, lifts


def get_v(q_base, st, g, iters=165):
    us, nxt2, act, lifts = st
    w2, wa = 2.0 ** (-g), (q_base / 2.0) ** g
    v = np.ones(len(us))
    for _ in range(iters):
        vn = w2 * v[nxt2]
        vn[act] += wa * np.exp(np.sum(np.log(v[lifts]), axis=0) / q_base)
        v = vn / float(np.mean(vn))
    return v


def rmin(q_base, st, v, g_lo, g_hi):
    us, nxt2, act, lifts = st
    vn = 2.0 ** (-g_hi) * v[nxt2]
    vn[act] += (q_base / 2.0) ** g_lo * np.exp(np.sum(np.log(v[lifts]), axis=0) / q_base)
    return float(np.min(vn / v))


def schedule(q_base, st, g_start, g_end, max_grids=40):
    g_cur = g_end
    boxes = []
    for _ in range(max_grids):
        if g_cur <= g_start + 1e-9:
            break
        v = get_v(q_base, st, g_cur)
        assert rmin(q_base, st, v, g_cur, g_cur) > 1.00005
        if rmin(q_base, st, v, g_start, g_cur) > 1.00005:
            boxes.append((g_start, g_cur))
            g_cur = g_start
            break
        lo2, hi2 = g_start, g_cur
        for _ in range(18):
            mid = 0.5 * (lo2 + hi2)
            if rmin(q_base, st, v, mid, g_cur) > 1.00005:
                hi2 = mid
            else:
                lo2 = mid
        g_nxt = hi2 + 0.08 * (g_cur - hi2)
        boxes.append((g_nxt, g_cur))
        g_cur = g_nxt
    assert g_cur <= g_start + 1e-9
    return boxes


for q_base, L, g0, g1 in [(9, 5, 0.240, 0.245), (11, 5, 0.185, 0.190), (3, 10, 0.953, 0.955), (3, 11, 0.955, 0.960)]:
    st = build(q_base, L)
    bx = schedule(q_base, st, g0, g1)
    print(f"  {q_base:2d}x+1 L={L:2d} ({len(st[2])//q_base:6d} fib) [{g0:.3f}, {g1:.3f}]: {len(bx):2d} boxes | top [{bx[0][0]:.5f},{bx[0][1]:.5f}] bot [{bx[-1][0]:.5f},{bx[-1][1]:.5f}]")

elapsed = time.time() - T_START
print("=" * 130)
print(f"REPORT OA COMPLETE: ALL ASSERTIONS PASSED (100%), elapsed = {elapsed:.2f}s (< 15.0s limit)")
print("=" * 130)
assert elapsed < 15.0
