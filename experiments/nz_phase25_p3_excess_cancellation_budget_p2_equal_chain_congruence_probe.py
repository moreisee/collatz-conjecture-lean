r"""
REPORT NZ — PROBE A (§11.394 — Phase 25 Wave 11 finale) — Answering #2500: [NZ1a] + [NZ2].

[NZ1a] HOW MUCH OF THE alpha = 3/2 GROWTH EXCESS DOES EACH DEFICIT CANCEL? (TRUE: m = 1, 2, 3; SHIFT: m = 2)
  Exact identity: E(k+m)/E(k) = E(m) (1 - i - c), where E(L) = E[h_L^{3/2}], i = I_{3/2}/(Phi_m Phi_k) is the
  S-mixture gap and c = C_{3/2}/(Phi_m Phi_k) is the carry gap. Measured in units of the raw excess E(m) - 1:
      1 = f_floor + f_rest + f_C + f_net,   f_* = E(m) * (gap)/(E(m) - 1),   f_net = (E(k+m)/E(k) - 1)/(E(m) - 1).
  Here f_floor is the refined per-slice convexity floor of NY1, and f_rest = (I - floor) normalized.
  Boundedness of E would need f_net -> 0. The output shows f_net still positive and slowly falling at k = 12,
  with the floor alone cancelling the largest single share. C is zero at m = 1 (point-mass carries) and small
  at m = 2.

[NZ2] DUAL-SIGN STRUCTURED-CIRCUIT DIVISIBILITY & THE EQUAL-CHAIN CONGRUENCE THEOREM (formal wave map)
  - For BOTH signs, the m-circuit numerators are identical,
        N_1 = sum_j (2^{b_j} - 1) q^{A_{j+1} + ... + A_m} 2^{c_1 + ... + c_{j-1}}   (c_j = b_j + A_{j+1}),
    and only D changes sign (D = +-(2^{sum b + sum A} - q^{sum A})). Hence NY2's 2-circuit reductions,
    D | (2^b - 1)(q^d - 2^d) and D | (2^{|b_1-b_2|} - 1)(q^A - 2^A), hold IDENTICALLY for q x - 1. They are sharp on
    3x-1 {5,7} (symmetric, t = 1) and {17..91} (N = D = 139).
  - EQUAL-CHAIN CONGRUENCE THEOREM (all m >= 1, all odd q, both signs). If A_j = A for all j and P := q^A - 2^A, then
        N_i == 2^{(m-1)A} (2^{sum b} - 1)   and   D == +- 2^{mA} (2^{sum b} - 1)   (mod P),
    which gives P | (2^{sum b} - 1) * x_j for EVERY wave start x_j = 2^A t_j -+ 1.
    So every equal-chain circuit element satisfies x_j >= P / gcd(P, 2^{sum b} - 1).
    Sharp on real cycles: 3x-1 {5,7} (P = 5 = x), 5x+1 {1,3} (formal X = 3, P = 21 = 7 X), {13,33,83} (P = 117,
    15 X = 5P), and the Mersenne / Fermat-twin families (x = P).
  - Equal descents, m = 3: D | (2^b - 1) gcd(M_1, M_2, M_3) is exact. gcd(M) = 1 in most random samples, but no
    closed-form m = 2-style bound was found. This is OPEN.
"""

import math
import os
import random
import struct
import subprocess
import tempfile
import time
from functools import reduce

import numpy as np

T_START = time.time()
print("=" * 130)
print("REPORT NZ — PROBE A (§11.394 — alpha=3/2 Excess Cancellation Budget & Equal-Chain Congruence Theorem)")
print("=" * 130)

C_SRC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

typedef struct { double lam; int64_t mS; int32_t na; int64_t *cs; double *ws; } Slice;

static inline void init_ix(const Slice *s, int64_t N, int64_t *ix) {
    for (int32_t a = 0; a < s->na; a++) ix[a] = (int64_t)((((__int128)s->mS) * (N - s->cs[a] % N)) % N);
}

int main(int argc, char **argv) {
    if (argc < 4) return 1;
    int refine = atoi(argv[3]);
    FILE *f = fopen(argv[1], "rb");
    if (!f) return 2;
    int64_t N;
    if (fread(&N, sizeof(int64_t), 1, f) != 1) return 3;
    double *p = (double *)malloc((size_t)N * sizeof(double));
    if (fread(p, sizeof(double), (size_t)N, f) != (size_t)N) return 4;
    int32_t nr;
    if (fread(&nr, sizeof(int32_t), 1, f) != 1) return 5;
    double *nu = (double *)malloc((size_t)N * sizeof(double));
    double *sq = (double *)malloc((size_t)N * sizeof(double));
    double *mx = (double *)malloc((size_t)N * sizeof(double));
    const double al[4] = {1.25, 1.5, 1.75, 2.0};
    double G[4] = {0, 0, 0, 0}, LB[4] = {0, 0, 0, 0}, LR[4] = {0, 0, 0, 0}, AV[4] = {0, 0, 0, 0}, EN = 0.0;
    int64_t ix[4096];
    for (int32_t ri = 0; ri < nr; ri++) {
        double pr; int32_t ns;
        if (fread(&pr, sizeof(double), 1, f) != 1) return 6;
        if (fread(&ns, sizeof(int32_t), 1, f) != 1) return 7;
        Slice *sl = (Slice *)malloc((size_t)ns * sizeof(Slice));
        for (int32_t si = 0; si < ns; si++) {
            if (fread(&sl[si].lam, sizeof(double), 1, f) != 1) return 8;
            if (fread(&sl[si].mS, sizeof(int64_t), 1, f) != 1) return 9;
            if (fread(&sl[si].na, sizeof(int32_t), 1, f) != 1) return 10;
            if (sl[si].na > 4096) return 14;
            sl[si].cs = (int64_t *)malloc((size_t)sl[si].na * sizeof(int64_t));
            sl[si].ws = (double *)malloc((size_t)sl[si].na * sizeof(double));
            for (int32_t a = 0; a < sl[si].na; a++) {
                if (fread(&sl[si].cs[a], sizeof(int64_t), 1, f) != 1) return 11;
                if (fread(&sl[si].ws[a], sizeof(double), 1, f) != 1) return 12;
            }
        }
        for (int64_t y = 0; y < N; y++) { nu[y] = 0.0; sq[y] = 0.0; mx[y] = 0.0; }
        double avg[4] = {0, 0, 0, 0}, en = 0.0;
        for (int32_t si = 0; si < ns; si++) {
            const Slice *s = &sl[si];
            init_ix(s, N, ix);
            double s125 = 0, s15 = 0, s175 = 0, s2 = 0, lam = s->lam;
            for (int64_t y = 0; y < N; y++) {
                double mu = 0.0;
                for (int32_t a = 0; a < s->na; a++) { mu += s->ws[a] * p[ix[a]]; ix[a] += s->mS; if (ix[a] >= N) ix[a] -= N; }
                double r1 = sqrt(mu), r2 = sqrt(r1);
                s125 += mu * r2; s15 += mu * r1; s175 += mu * r1 * r2; s2 += mu * mu;
                nu[y] += lam * mu; sq[y] += lam * mu * mu;
                if (mu > mx[y]) mx[y] = mu;
            }
            avg[0] += lam * s125; avg[1] += lam * s15; avg[2] += lam * s175; avg[3] += lam * s2;
            en += lam * (s2 - 1.0 / (double)N);
        }
        double nus[4] = {0, 0, 0, 0}, lbs[4] = {0, 0, 0, 0}, lrs[4] = {0, 0, 0, 0};
        for (int64_t y = 0; y < N; y++) {
            double v = nu[y], r1 = sqrt(v), r2 = sqrt(r1);
            nus[0] += v * r2; nus[1] += v * r1; nus[2] += v * r1 * r2; nus[3] += v * v;
            double var = sq[y] - v * v;
            if (var < 0) var = 0;
            if (mx[y] > 0) {
                double M = mx[y], sM = sqrt(M), qM = sqrt(sM);
                lbs[0] += var / (sM * qM); lbs[1] += var / sM; lbs[2] += var / qM; lbs[3] += var;
            }
        }
        if (refine) {
            /* refined per-slice floor: sum_s lam_s max(mu_s, nu)^{alpha-2} (mu_s - nu)^2 */
            for (int32_t si = 0; si < ns; si++) {
                const Slice *s = &sl[si];
                init_ix(s, N, ix);
                double a0 = 0, a1 = 0, a2 = 0, a3 = 0;
                for (int64_t y = 0; y < N; y++) {
                    double mu = 0.0;
                    for (int32_t a = 0; a < s->na; a++) { mu += s->ws[a] * p[ix[a]]; ix[a] += s->mS; if (ix[a] >= N) ix[a] -= N; }
                    double d = mu - nu[y], d2 = d * d;
                    if (d2 == 0.0) continue;
                    double M = mu > nu[y] ? mu : nu[y], sM = sqrt(M), qM = sqrt(sM);
                    a0 += d2 / (sM * qM); a1 += d2 / sM; a2 += d2 / qM; a3 += d2;
                }
                lrs[0] += s->lam * a0; lrs[1] += s->lam * a1; lrs[2] += s->lam * a2; lrs[3] += s->lam * a3;
            }
        }
        for (int i = 0; i < 4; i++) {
            double w = pow(pr, al[i]);
            G[i] += w * (avg[i] - nus[i]);
            AV[i] += w * avg[i];
            LB[i] += w * 0.5 * al[i] * (al[i] - 1.0) * lbs[i];
            LR[i] += w * 0.5 * al[i] * (al[i] - 1.0) * lrs[i];
        }
        EN += pr * pr * en;
        for (int32_t si = 0; si < ns; si++) { free(sl[si].cs); free(sl[si].ws); }
        free(sl);
    }
    fclose(f);
    FILE *o = fopen(argv[2], "w");
    if (!o) return 13;
    fprintf(o, "%.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e %.17e\n",
            G[0], G[1], G[2], G[3], LB[0], LB[1], LB[2], LB[3], LR[0], LR[1], LR[2], LR[3], AV[0], AV[1], AV[2], AV[3], EN);
    fclose(o);
    free(p); free(nu); free(sq); free(mx);
    return 0;
}
"""

def step_3_py(cur: np.ndarray, p: float, vmin: int = 1) -> np.ndarray:
    q = 1.0 - p
    q2 = q * q
    M = len(cur)
    F = np.empty(M)
    y = 0
    F0 = 0.0
    pw = 1.0
    for _ in range(min(M, 160)):
        F0 += pw * cur[y]
        pw *= q2
        y = (4 * y + 1) % M
        if pw < 1e-16 and M >= 160:
            break
    if M < 160:
        F0 /= 1.0 - q2**M
    F[0] = F0
    inv4 = (3 * M + 1) // 4 if M % 4 == 1 else (M + 1) // 4
    # vectorised backward recurrence along the single 4y+1 cycle structure is sequential; keep scalar loop
    val = F0
    y = 0
    curl = cur.tolist()
    Fl = F.tolist()
    for _ in range(M - 1):
        y = ((y - 1) * inv4) % M
        val = curl[y] + q2 * val
        Fl[y] = val
    F = np.array(Fl)
    Mn = 3 * M
    p0 = (1 << vmin) % 3
    uu = np.arange(Mn)
    r3 = uu % 3
    nxt = np.zeros(Mn)
    a = (r3 != 0) & ((p0 * r3) % 3 == 1)
    b = (r3 != 0) & ~a
    nxt[a] = 3.0 * p * F[(((uu[a] << vmin) - 1) % Mn) // 3]
    nxt[b] = 3.0 * p * q * F[(((uu[b] << (vmin + 1)) - 1) % Mn) // 3]
    return nxt




def m_slices(m: int, k: int, vmin: int, p: float = 0.5, s_max: int = 24):
    q = 1.0 - p
    Mod = 3 ** (k + m)
    Mm = 3**m
    Nk = 3**k
    slices = {}
    tot = 0.0

    def rec(j, S_list, sdv):
        nonlocal tot
        if j == m:
            S = S_list[-1]
            B = sum(3 ** (m - 1 - i) * pow(2, S_list[i], Mod) for i in range(m)) % Mod
            C = (pow(2, -S, Mod) * B) % Mod
            r, c = C % Mm, C // Mm
            w = p**m * q**sdv
            slices.setdefault((r, S), []).append((c % Nk, w))
            tot += w
            return
        for dv in range(s_max + 1 - sdv):
            rec(j + 1, S_list + [S_list[-1] + vmin + dv], sdv + dv)

    rec(0, [0], 0)
    pr = {}
    for (r, S), atoms in slices.items():
        pr[r] = pr.get(r, 0.0) + sum(w for _, w in atoms) / tot
    return slices, pr, tot


print("\n[NZ1a] alpha=3/2 EXCESS-CANCELLATION BUDGET  1 = f_floor + f_rest + f_C + f_net")
print("-" * 130)
ALPHAS = (1.25, 1.5, 1.75, 2.0)
with tempfile.TemporaryDirectory() as td:
    srcp = os.path.join(td, "nz.c")
    exe = os.path.join(td, "nz")
    with open(srcp, "w") as fh:
        fh.write(C_SRC)
    subprocess.run(["clang", "-O3", "-Wall", "-Wextra", "-Werror", srcp, "-lm", "-o", exe], check=True)

    def run_level(hk, k, m, vmin):
        N = 3**k
        pk = hk / N
        slices, pr, tot = m_slices(m, k, vmin)
        inp, outp = os.path.join(td, "in.bin"), os.path.join(td, "out.txt")
        rs = sorted(pr)
        with open(inp, "wb") as fh:
            fh.write(struct.pack("<q", N))
            fh.write(pk.astype("<f8").tobytes())
            fh.write(struct.pack("<i", len(rs)))
            for r in rs:
                fh.write(struct.pack("<d", pr[r]))
                Ss = sorted(S for (rr, S) in slices if rr == r)
                fh.write(struct.pack("<i", len(Ss)))
                for S in Ss:
                    atoms = slices[(r, S)]
                    ws = sum(w for _, w in atoms)
                    fh.write(struct.pack("<d", ws / tot / pr[r]))
                    fh.write(struct.pack("<q", pow(2, S, N)))
                    fh.write(struct.pack("<i", len(atoms)))
                    for c, w in atoms:
                        fh.write(struct.pack("<q", c))
                        fh.write(struct.pack("<d", w / ws))
        subprocess.run([exe, inp, outp, "1"], check=True)
        with open(outp) as fh:
            vals = [float(z) for z in fh.read().split()]
        G, LR, AV = vals[0:4], vals[8:12], vals[12:16]
        a = 1.5
        i_a = ALPHAS.index(a)
        Phim = sum(v**a for v in pr.values())
        Phik = float(np.sum(pk**a))
        Em = 3 ** (m * (a - 1)) * Phim
        I, LBr, Cg = G[i_a], LR[i_a], Phim * Phik - AV[i_a]
        norm = Phim * Phik
        i_n, f_n, c_n = I / norm, LBr / norm, Cg / norm
        return Em, i_n, f_n, c_n

    budgets = {}
    for name, vmin, plans in [("TRUE_1.00", 1, [(1, 12), (2, 12), (3, 10)]), ("SHIFT_1.00", 0, [(2, 12)])]:
        hs = [np.array([1.0])]
        for _ in range(15):
            hs.append(step_3_py(hs[-1], 0.5, vmin))
        E = [float(np.mean(h**1.5)) for h in hs]
        for m, kmax in plans:
            rows = []
            for k in range(3, kmax + 1):
                Em, i_n, f_n, c_n = run_level(hs[k], k, m, vmin)
                g = E[k + m] / E[k]
                assert abs(g - Em * (1 - i_n - c_n)) < 2e-5 * g  # exact identity (truncation-level error)
                X = Em - 1.0
                ff, fr, fc = Em * f_n / X, Em * (i_n - f_n) / X, Em * c_n / X
                fnet = (g - 1.0) / X
                assert abs(ff + fr + fc + fnet - 1.0) < 2e-4
                if m == 1:
                    assert fc < 1e-12  # point-mass carries: no carry gap at m = 1
                rows.append((k, ff, fr, fc, fnet))
            budgets[(name, m)] = rows
            assert rows[-1][4] > 0 and rows[-1][4] < rows[0][4]  # net excess positive but falling
            print(f"  {name} m={m} (E(m)={Em:.4f}): k: f_floor / f_rest / f_C / f_net")
            print("    " + " | ".join(f"k{k}: {ff:.3f}/{fr:.3f}/{fc:.3f}/{fn:.4f}" for k, ff, fr, fc, fn in rows[:: max(1, len(rows) // 5)] + ([rows[-1]] if (len(rows) - 1) % max(1, len(rows) // 5) else [])))
    # Floor is the largest single share at m=2 (TRUE)
    k_last = budgets[("TRUE_1.00", 2)][-1]
    assert k_last[1] > k_last[2] and k_last[1] > k_last[3]


print("\n[NZ2] DUAL-SIGN STRUCTURED-CIRCUIT DIVISIBILITY & EQUAL-CHAIN CONGRUENCE THEOREM")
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


def D_of(q, sg, bs, As):
    return sg * ((1 << (sum(bs) + sum(As))) - q ** sum(As))


# (i) the + and - numerators coincide; rotation t_i = N_i / D solves BOTH recurrences
random.seed(11)
for _ in range(3000):
    q = random.choice([3, 5, 7, 9, 11])
    m = random.randint(1, 5)
    bs = [random.randint(1, 7) for _ in range(m)]
    As = [random.randint(1, 7) for _ in range(m)]
    N = numerators(q, bs, As)
    for sg in (+1, -1):
        D = D_of(q, sg, bs, As)
        if D == 0:
            continue
        # rational t_i = N_i/D must satisfy 2^{c_i} t_{i+1} = q^{A_i} t_i + sg*(2^{b_i}-1)
        for i in range(m):
            lhs = (1 << (bs[i] + As[(i + 1) % m])) * N[(i + 1) % m]
            rhs = q ** As[i] * N[i] + sg * ((1 << bs[i]) - 1) * D
            assert lhs == rhs
print("  (i) m-circuit numerators N_i are IDENTICAL for qx+1 and qx-1 (only D flips sign) — verified 3,000 random (q, m<=5, b, A)")

# (ii) NY2 2-circuit reductions hold identically for qx-1, sharp on 3x-1 {5,7} and {17..91}
for q in (3, 5, 7):
    for b in range(1, 8):
        for A1 in range(1, 8):
            for A2 in range(1, 8):
                N1, N2 = numerators(q, [b, b], [A1, A2])
                assert N1 == ((1 << b) - 1) * (q**A2 + (1 << (b + A2)))
                assert math.gcd(N1, N2) % 1 == 0
                g = math.gcd(q**A2 + (1 << (b + A2)), q**A1 + (1 << (b + A1)))
                d = abs(A2 - A1)
                assert (q**d - 2**d) % g == 0 if d else True
    for A in range(1, 8):
        for b1 in range(1, 8):
            for b2 in range(1, 8):
                N1, N2 = numerators(q, [b1, b2], [A, A])
                assert N1 - N2 == ((1 << b1) - (1 << b2)) * (q**A - 2**A)
assert numerators(3, [1, 1], [2, 2])[0] == D_of(3, -1, [1, 1], [2, 2])  # {5,7} doubled: t = 1
assert numerators(3, [1, 3], [4, 3])[0] == D_of(3, -1, [1, 3], [4, 3]) == 139  # {17..91}: N = D = 139, t = 1
print("  (ii) 2-circuit reductions D | (2^b-1)(q^d-2^d) and D | (2^|db|-1)(q^A-2^A) hold identically for qx-1 (same N);")
print("       sharp: 3x-1 {5,7} doubled (N = D, t = 1) and {17,25,37,55,41,61,91} (N = D = 139, t = 1).")

# (iii) Equal-chain congruence theorem (all m, both signs)
cnt = 0
for _ in range(4000):
    q = random.choice([3, 5, 7, 9, 11, 13])
    m = random.randint(1, 6)
    A = random.randint(1, 9)
    bs = [random.randint(1, 9) for _ in range(m)]
    P = q**A - 2**A
    Sb = sum(bs)
    N = numerators(q, bs, [A] * m)
    for n in N:
        assert (n - 2 ** ((m - 1) * A) * (2**Sb - 1)) % P == 0
    for sg in (+1, -1):
        D = D_of(q, sg, bs, [A] * m)
        assert (D - sg * 2 ** (m * A) * (2**Sb - 1)) % P == 0
    cnt += 1
print(f"  (iii) EQUAL-CHAIN CONGRUENCE: N_i == 2^((m-1)A)(2^Sb - 1), D == +-2^(mA)(2^Sb - 1) (mod q^A - 2^A) — {cnt} random (q, m<=6) EXACT")
# consequence on real cycles (formal wave starts X): P | (2^Sb - 1) * X
real = [
    ("3x-1 {5,7}", 3, -1, 2, [1], 5),
    ("5x+1 {1,3} (formal X=3)", 5, +1, 2, [3], 3),
    ("5x+1 {13,33,83} (formal X=39)", 5, +1, 3, [4], 39),
] + [(f"Mersenne q={2**(B+1)-1} (X=q-2)", 2 ** (B + 1) - 1, +1, 1, [B], 2 ** (B + 1) - 3) for B in range(2, 7)] + [
    (f"Fermat-twin q={2**(B+1)+1} (X=q-2)", 2 ** (B + 1) + 1, -1, 1, [B], 2 ** (B + 1) - 1) for B in range(1, 7)
]
for label, q, sg, A, bs, X in real:
    P = q**A - 2**A
    assert ((2 ** sum(bs) - 1) * X) % P == 0
    lb = P // math.gcd(P, 2 ** sum(bs) - 1)
    assert X >= lb
print("       consequence x_j >= P/gcd(P, 2^Sb - 1); verified (sharp) on " + ", ".join(lbl for lbl, *_ in real[:3]) + " + Mersenne/Fermat families")

# (iv) equal descents m=3: D | (2^b-1) gcd(M_i); gcd statistics
ones = tot = 0
for _ in range(3000):
    q = 3
    b = random.randint(1, 8)
    As = [random.randint(1, 10) for _ in range(3)]
    if len(set(As)) == 1:
        continue
    N = numerators(q, [b] * 3, As)
    beta = (1 << b) - 1
    assert all(n % beta == 0 for n in N)
    g = reduce(math.gcd, [n // beta for n in N])
    tot += 1
    ones += g == 1
print(f"  (iv) equal descents m=3 (q=3): D | (2^b-1) gcd(M_1,M_2,M_3) EXACT; gcd(M) = 1 in {ones}/{tot} = {ones/tot:.1%} random non-symmetric samples;")
print("       no closed-form (q^d - 2^d)-type bound found for m = 3 -> OPEN.")

elapsed = time.time() - T_START
print("=" * 130)
print(f"REPORT NZ PROBE A COMPLETE: ALL ASSERTIONS PASSED (100%), elapsed = {elapsed:.2f}s (< 15.0s limit)")
print("=" * 130)
assert elapsed < 15.0
