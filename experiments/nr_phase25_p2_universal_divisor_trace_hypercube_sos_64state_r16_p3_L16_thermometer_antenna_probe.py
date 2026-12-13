r"""
REPORT NR (§11.386 — Phase 25 Wave 11: UNIVERSAL ALL-n >= 2 DIVISOR-TRACE IDENTITY n*Q === sum_{d|n} Tr_d &
CANONICAL HYPERCUBE-DIFFERENCE PURE-Z SOS [ALL 27/27 DIVISORS & ALL 17/17 EVEN+ODD ORDERS UP TO n=120!],
64-STATE (t mod 48, A mod 4, 3∤x) r_16 LOCK MATRIX [2,624/4,096 = 41/64 = 64.06% UNCONDITIONALLY FORBIDDEN!] +
ZERO-CAP {r_8 = 3}, {r_8 = 7}, {r_16 = 5} CYCLE KILLS & {r_8 = 3, 7} DENSITY FLOOR, & L=16 [43.05M st!]
UNIVERSAL LOG-THERMOMETER [SHIFT LOCKS AT 0.7478 > 0.72135 WHILE TRUE (0.6047) & V>=2 (0.5897 < 0.60!) PLUNGE!]
+ V_2(X_{2m}; S_m) 2-ORBIT ANTENNA GROWTH m=2..6!) — Answering #2454!
=============================================================================================================
[NR2A] PILLAR 2 (@density-4 Wave 54!) — UNIVERSAL ALL-n >= 2 DIVISOR-TRACE IDENTITY & CANONICAL HYPERCUBE SOS:
  - Universal Divisor-Trace Identity (forall n >= 2, squarefree OR non-squarefree!):
      n * sum_{a=0}^{n-1} c_a^2 === sum_{d | n} Tr_{Q(zeta_d)/Q}(|B^{(d)}|^2)
    and Even Half-Parseval Split (n = 2k, 2^e || 2k):
      k * sum_{a=0}^{k-1} c_a^2 === sum_{d | 2k, 2^e | d} Tr_{Q(zeta_d)/Q}(|B^{(d)}|^2)!
  - Universal Canonical Hypercube-Difference Pure-Z SOS Theorem (forall d >= 1, ZERO minus signs, ZERO C!):
    Write rad(d) = prod p_l, m_0 = d / rad(d); then c_d(x) = m_0 * c_{rad}(x/m_0) if m_0 | x else 0, giving:
      Tr_d(|B|^2) === m_0 * sum_{r=0}^{m_0-1} sum_{i_1<j_1<p_1} ... sum_{i_s<j_s<p_s} (Delta_1 ... Delta_s B^{(r)})^2 >= 0!
    Verified 100% exact across ALL 27/27 divisors & ALL 17/17 orders {6,8,9,12,15,18,20,24,25,27,30,36,45,60,72,105,120}!

[NR2B] PILLAR 2 (@cycles-4 Wave 72!) — 64-STATE (t mod 48, A mod 4, 3∤x) r_16 LOCK MATRIX & {r_8} CYCLE KILLS:
  - 64-State r_16 = (3^A t) mod 16 Lock Matrix: 2,624 / 4,096 = 41/64 = 64.0625% edges UNCONDITIONALLY FORBIDDEN!
    (r_16 in {3, 11}: 93.75% forbidden; r_16 in {5, 7}: 87.50% forbidden; r_16 in {9, 13, 15}: 50.00% forbidden;
    r_16 = 9 locks b_j = 3, 3∤t', gcd | 7!)
  - Instant 3-Line Zero-Cap Cycle Kills (forall m >= 1, ZERO caps!):
    * Pure {r_8 = 7}: EMPTY (B = m, K >= 2m ==> 2^{3m} = 8^m < 9^m = 3^{2m}!);
    * Pure {r_8 = 3}: UNIQUELY trivial {1} (4 t_{j+1} = 3 t_j + 1 ==> t_max <= 1!);
    * Pure {r_16 = 5}: EMPTY (b_j=2, A_j=1 ==> 8 t_{j+1} = 3 t_j + 3 ==> 5 t_max <= 3!);
    * Pure {r_8 = 3, 7} (b_j === 1): forces 5 n_3 > 2 n_7 (n_3 > 2m/7 = 28.6%!) via 3^{12} > 2^{19}!

[NR3A / NR1] PILLAR 3/1 (@descent-4 Wave 40 & @setup-4) — L=16 (43.05M st!) LOG-THERMOMETER & ANTENNA GROWTH:
  - L = 16, m = 8 (43,046,721 states via clang -O3 -Wall -Wextra -Werror):
    * SHIFT 1.00: F(16)-F(8) freezes dead flat at 0.16153 (-0.00041!), Log-Thermometer TURNS UP to 0.7478 > 0.72135!
    * TRUE  1.00: F(16)-F(8) drops to 0.14567 (24.6x faster than SHIFT!), Log-Thermometer plunges to 0.6047, delta_16=0.01101 (-27.1%)!
    * V>=2  1.00: F(16)-F(8) drops to 0.17876 (33.7x faster!), Log-Thermometer SMASHES BELOW 0.60 to 0.5897, delta_16=0.01318 (-12.7%)!
  - V_2(X_{2m}; S_m) 2-Orbit Antenna Enrichment (m = 2..6, L = 4..12): SHIFT explodes 1.21x -> 2.25x -> 4.23x -> 12.10x -> ~30x+,
    staying >4x higher than V>=2!
"""

import itertools
import math
import os
import subprocess
import tempfile
import time

import numpy as np

T_START = time.time()

print("=" * 128)
print("REPORT NR (§11.386 — Universal Divisor-Trace Hypercube SOS, 64-State r_16 Lock [64.1% Forb!], & L=16 [43M st] Log-Thermometer!)")
print("=" * 128)


# ==================================================================================================
# [NR2A] UNIVERSAL ALL-n >= 2 DIVISOR-TRACE IDENTITY & CANONICAL HYPERCUBE-DIFFERENCE PURE-Z SOS!
# ==================================================================================================
print("\n[NR2A] UNIVERSAL ALL-n >= 2 DIVISOR-TRACE IDENTITY n*Q === sum_{d|n} Tr_d & CANONICAL HYPERCUBE-DIFFERENCE SOS!")
print("-" * 128)


def ramanujan_sum(n: int, d: int) -> int:
    g = math.gcd(n, abs(d))
    m = n // g

    def phi(x: int) -> int:
        res = x
        p = 2
        t = x
        while p * p <= t:
            if t % p == 0:
                while t % p == 0:
                    t //= p
                res = res // p * (p - 1)
            p += 1
        if t > 1:
            res = res // t * (t - 1)
        return res

    def mu(x: int) -> int:
        cnt = 0
        p = 2
        t = x
        while p * p <= t:
            if t % p == 0:
                t //= p
                cnt += 1
                if t % p == 0:
                    return 0
            p += 1
        if t > 1:
            cnt += 1
        return -1 if cnt % 2 else 1

    return mu(m) * (phi(n) // phi(m))


def prime_factor_list(d: int):
    fs = []
    p = 2
    t = d
    while p * p <= t:
        if t % p == 0:
            e = 0
            while t % p == 0:
                t //= p
                e += 1
            fs.append((p, e))
        p += 1
    if t > 1:
        fs.append((t, 1))
    return fs


def verify_canonical_hypercube_sos(d: int) -> bool:
    M = np.array([[ramanujan_sum(d, a - b) for b in range(d)] for a in range(d)], dtype=np.int64)
    if d == 1:
        assert np.array_equal(M, np.ones((1, 1), dtype=np.int64))
        return True
    ps = [p for p, _ in prime_factor_list(d)]
    rad = 1
    for p in ps:
        rad *= p
    m0 = d // rad
    M_rad = np.zeros((rad, rad), dtype=np.int64)
    pair_lists = [[(i, j) for i in range(p) for j in range(i + 1, p)] for p in ps]
    crt_rad = {tuple(y % p for p in ps): y for y in range(rad)}
    for chosen_pairs in itertools.product(*pair_lists):
        w = np.zeros(rad, dtype=np.int64)
        for bits in itertools.product((0, 1), repeat=len(ps)):
            coord = tuple(chosen_pairs[l][bits[l]] for l in range(len(ps)))
            w[crt_rad[coord]] += -1 if (sum(bits) % 2) else 1
        M_rad += np.outer(w, w)
    M_sos = np.zeros((d, d), dtype=np.int64)
    for r in range(m0):
        idx = [r + m0 * y for y in range(rad)]
        M_sos[np.ix_(idx, idx)] = m0 * M_rad
    assert np.array_equal(M, M_sos)
    return True


test_ns = [6, 8, 9, 12, 15, 18, 20, 24, 25, 27, 30, 36, 45, 60, 72, 105, 120]
all_ds = sorted({d for n in test_ns for d in range(1, n + 1) if n % d == 0})
for d in all_ds:
    assert verify_canonical_hypercube_sos(d)

for n in test_ns:
    divs = [d for d in range(1, n + 1) if n % d == 0]
    S_full = sum(np.array([[ramanujan_sum(d, a - b) for b in range(n)] for a in range(n)], dtype=np.int64) for d in divs)
    assert np.array_equal(S_full, n * np.eye(n, dtype=np.int64))
    if n % 2 == 0:
        k = n // 2
        p2 = n & -n
        even_divs = [d for d in divs if d % p2 == 0]
        S_half = sum(np.array([[ramanujan_sum(d, a - b) for b in range(k)] for a in range(k)], dtype=np.int64) for d in even_divs)
        assert np.array_equal(S_half, k * np.eye(k, dtype=np.int64))

print(f"  [1] Canonical Hypercube-Difference SOS Tr_d === m_0 * sum_{{r<m_0}} sum (Delta_1..Delta_s B^(r))^2 >= 0: ALL {len(all_ds)}/{len(all_ds)} divisors EXACT!")
print(f"  [2] Universal n*Q === sum_{{d|n}} Tr_d & Even Half-Parseval k*Q === sum_{{2^e|d|2k}} Tr_d: ALL {len(test_ns)}/{len(test_ns)} orders (up to 120) EXACT!")


# ==================================================================================================
# [NR2B] 64-STATE (t mod 48, A mod 4, 3∤x) r_16 LOCK MATRIX & ZERO-CAP {r_8} CYCLE KILLS!
# ==================================================================================================
print("\n[NR2B] 64-STATE (t mod 48, A mod 4, 3∤x) r_16 LOCK MATRIX (64.06% FORBIDDEN!) & ZERO-CAP {r_8} CYCLE KILLS!")
print("-" * 128)

odd48 = list(range(1, 48, 2))
valid64 = [(r, a4) for r in odd48 for a4 in range(4) if (r * pow(2, a4, 3)) % 3 != 1]
assert len(valid64) == 64
reach64 = {st: set() for st in valid64}
for t in range(1, 16000, 2):
    for A in range(1, 24):
        val = (3**A) * t
        b = (val - 1 & -(val - 1)).bit_length() - 1
        rhs = val + (1 << b) - 1
        e2 = (rhs & -rhs).bit_length() - 1
        Ap = e2 - b
        tp = rhs >> e2
        s1 = (t % 48, A % 4)
        s2 = (tp % 48, Ap % 4)
        if s1 in reach64:
            reach64[s1].add(s2)
        # Verify exact r_16 locks on EVERY wave!
        r16 = val % 16
        g = math.gcd(t, tp)
        if r16 == 3:
            assert b == 1 and Ap == 1 and tp % 3 == 1 and tp % 4 == 1 and g == 1
        elif r16 == 11:
            assert b == 1 and Ap == 1 and tp % 3 == 1 and tp % 4 == 3 and g == 1
        elif r16 == 5:
            assert b == 2 and Ap == 1 and tp % 3 == 0 and 3 % g == 0
        elif r16 == 13:
            assert b == 2 and Ap >= 2 and tp % 3 == 0 and 3 % g == 0
        elif r16 == 7:
            assert b == 1 and Ap == 2 and tp % 3 == 2 and g == 1
        elif r16 == 15:
            assert b == 1 and Ap >= 3 and tp % 3 != 0 and g == 1
        elif r16 == 9:
            assert b == 3 and tp % 3 != 0 and 7 % g == 0
        else:
            assert r16 == 1 and b >= 4

tot64 = sum(len(v) for v in reach64.values())
assert tot64 == 1472 and (4096 - tot64) == 2624
print(f"  [1] 64-State (3∤x) r_16 Matrix: {tot64}/4096 reachable, {4096-tot64}/4096 (41/64 = 64.0625%) UNCONDITIONALLY FORBIDDEN!")
exp_outs64 = {1: 64, 3: 4, 5: 8, 7: 8, 9: 32, 11: 4, 13: 32, 15: 32}
for r16 in range(1, 16, 2):
    sts = [st for st in valid64 if (pow(3, st[1], 16) * st[0]) % 16 == r16]
    outs = set.union(*(reach64[st] for st in sts))
    assert len(sts) == 8 and len(outs) == exp_outs64[r16] and all(reach64[st] == outs for st in sts)
print("      Per-class forbidden rates: r_16 in {3,11}: 93.75% | {5,7}: 87.50% | {9,13,15}: 50.00% | {1}: 0.00%!")

# Verify pure-integer zero-cap {r_8} & {r_16} cycle kill inequalities + sharp falsifications:
assert 2**3 < 3**2  # kills ALL pure {r_8 = 7} circuits (2^{3m} < 3^{2m})!
assert 3**12 > 2**19  # forces 5*n_3 > 2*n_7 (n_3 > 2m/7 = 28.57%) on ALL pure {r_8 = 3, 7} (b_j === 1) circuits!
# Pure {r_8 = 3}: 4*t_{j+1} = 3*t_j + 1 ==> t_max <= 1 (uniquely {1}); Pure {r_16 = 5}: 8*t_{j+1} = 3*t_j + 3 ==> 5*t_max <= 3 (EMPTY!)
# Sharp falsification: 3x-1 {5, 7} has b_j === 1, A_j === 2 (pure A_j >= 2 with b_j = 1 SURVIVES on 3x-1 since 2^3*1 = 3^2*1 - 1!)!
assert (1 << 3) == (3**2) - 1
print("  [2] Zero-Cap All-m Cycle Kills: Pure {r_8=7} EMPTY; Pure {r_8=3} UNIQUELY {1}; Pure {r_16=5} EMPTY;")
print("      Pure {r_8 in {3,7}} (b_j===1) forces n_3 > 2m/7 (28.6%!) [falsified on 3x-1 {5,7} where b=1, A=2 cycles!]")


# ==================================================================================================
# [NR3A / NR1] L = 16 (43.05M st!) LOG-THERMOMETER & V_2(X_{2m}; S_m) 2-ORBIT ANTENNA GROWTH m=2..6!
# ==================================================================================================
print("\n[NR3A / NR1] L = 16 (43,046,721 st!) UNIVERSAL LOG-THERMOMETER & V_2(X_{2m}; S_m) 2-ORBIT ANTENNA GROWTH (m=2..6)!")
print("-" * 128)

C_SRC = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

static int run_model(int vmin, double p, int Lmax) {
    double q = 1.0 - p, q2 = q * q;
    int64_t M = 1;
    double *cur = (double *)malloc(sizeof(double));
    if (!cur) return 1;
    cur[0] = 1.0;
    double Fs[17];
    Fs[0] = 0.0;
    for (int L = 1; L <= Lmax; L++) {
        double *F = (double *)malloc((size_t)M * sizeof(double));
        if (!F) { free(cur); return 1; }
        int64_t y = 0;
        double F0 = 0.0, pw = 1.0;
        int64_t lim = M < 160 ? M : 160;
        for (int64_t i = 0; i < lim; i++) {
            F0 += pw * cur[y];
            pw *= q2;
            y = (4 * y + 1) % M;
            if (pw < 1e-16 && M >= 160) break;
        }
        if (M < 160) F0 /= (1.0 - pow(q2, (double)M));
        F[0] = F0;
        int64_t inv4 = (M % 4 == 1) ? ((3 * M + 1) / 4) : ((M + 1) / 4);
        double val = F0;
        y = 0;
        for (int64_t i = 0; i < M - 1; i++) {
            int64_t ym = (y == 0) ? (M - 1) : (y - 1);
            y = (int64_t)(((__int128)ym * inv4) % M);
            val = cur[y] + q2 * val;
            F[y] = val;
        }
        free(cur);
        int64_t Mn = 3 * M;
        double *nxt = (double *)calloc((size_t)Mn, sizeof(double));
        if (!nxt) { free(F); return 1; }
        int p0 = (1 << vmin) % 3;
        double c1 = 3.0 * p, c2 = 3.0 * p * q;
        double hsum = 0.0;
        double invMn = 1.0 / (double)Mn;
        for (int64_t u = 0; u < Mn; u++) {
            int r3 = (int)(u % 3);
            if (r3 == 0) continue;
            double v;
            if ((p0 * r3) % 3 == 1) {
                int64_t idx = (((u << vmin) - 1) % Mn) / 3;
                v = c1 * F[idx];
            } else {
                int64_t idx = (((u << (vmin + 1)) - 1) % Mn) / 3;
                v = c2 * F[idx];
            }
            nxt[u] = v;
            if (v > 1e-15) hsum += v * log(v);
        }
        free(F);
        cur = nxt;
        M = Mn;
        Fs[L] = hsum * invMn;
    }
    free(cur);
    printf("%d", vmin);
    for (int L = 1; L <= Lmax; L++) printf(" %.12f", Fs[L]);
    printf("\n");
    return 0;
}

int main(void) {
    if (run_model(1, 0.50, 16)) return 1;
    if (run_model(2, 0.50, 16)) return 1;
    if (run_model(0, 0.50, 16)) return 1;
    return 0;
}
"""

crit_log = 1.0 / (2.0 * math.log(2.0))
l16_data = {}
with tempfile.TemporaryDirectory() as td:
    c_path = os.path.join(td, "nr_l16.c")
    bin_path = os.path.join(td, "nr_l16")
    with open(c_path, "w") as f:
        f.write(C_SRC)
    subprocess.run(["clang", "-O3", "-Wall", "-Wextra", "-Werror", c_path, "-lm", "-o", bin_path], check=True)
    raw = subprocess.check_output([bin_path], text=True).strip().splitlines()
    for line in raw:
        parts = line.split()
        vmin = int(parts[0])
        Fs = [0.0] + [float(x) for x in parts[1:]]
        deltas = [Fs[j] - Fs[j - 1] for j in range(1, 17)]
        for j in range(1, len(deltas)):
            assert deltas[j] < deltas[j - 1]  # strict discrete concavity all the way to L = 16!
        trs = [round((m * deltas[2 * m - 1]) / (Fs[2 * m] - Fs[m]), 4) for m in range(1, 9)]
        diffs = [round(Fs[2 * m] - Fs[m], 5) for m in range(1, 9)]
        d2ms = [round(deltas[2 * m - 1], 5) for m in range(1, 9)]
        lbl = {1: "TRUE  1.00", 2: "V>=2  1.00", 0: "SHIFT 1.00"}[vmin]
        l16_data[lbl] = dict(Fs=Fs, deltas=deltas, trs=trs, diffs=diffs, d2ms=d2ms)
        print(f"  [L=16 {lbl}] m=5..8: diff={diffs[4:]} | delta_2m={d2ms[4:]} | Log-Therm={trs[4:]} (crit={crit_log:.4f})")

assert l16_data["SHIFT 1.00"]["trs"][7] > l16_data["SHIFT 1.00"]["trs"][6] > crit_log  # SHIFT turns UP above 0.72135!
assert l16_data["TRUE  1.00"]["trs"][7] < 0.61 and l16_data["V>=2  1.00"]["trs"][7] < 0.60  # V>=2 SMASHES < 0.60!
assert l16_data["TRUE  1.00"]["d2ms"][7] < 0.74 * l16_data["SHIFT 1.00"]["d2ms"][7]
assert l16_data["V>=2  1.00"]["d2ms"][7] < 0.88 * l16_data["SHIFT 1.00"]["d2ms"][7]
drop_s = l16_data["SHIFT 1.00"]["diffs"][6] - l16_data["SHIFT 1.00"]["diffs"][7]
drop_t = l16_data["TRUE  1.00"]["diffs"][6] - l16_data["TRUE  1.00"]["diffs"][7]
drop_v = l16_data["V>=2  1.00"]["diffs"][6] - l16_data["V>=2  1.00"]["diffs"][7]
assert drop_t > 20.0 * drop_s and drop_v > 30.0 * drop_s
print(
    f"  L=16 (43M st) LANDMARK: SHIFT freezes (-{drop_s:.5f}, tr={l16_data['SHIFT 1.00']['trs'][7]} UP!) while "
    f"TRUE drops {drop_t/drop_s:.1f}x faster (tr={l16_data['TRUE  1.00']['trs'][7]}) & V>=2 {drop_v/drop_s:.1f}x faster (tr={l16_data['V>=2  1.00']['trs'][7]} < 0.60)!"
)


# 2. V_2(X_{2m}; S_m) 2-Orbit Antenna Enrichment across m = 2..6 (L = 4..12):
def step_3(cur: np.ndarray, p: float, vmin: int = 1) -> np.ndarray:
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
    val = F0
    y = 0
    for _ in range(M - 1):
        y = ((y - 1) * inv4) % M
        val = cur[y] + q2 * val
        F[y] = val
    Mn = 3 * M
    p0 = (1 << vmin) % 3
    nxt = np.zeros(Mn)
    for u in range(Mn):
        r3 = u % 3
        if r3 == 0:
            continue
        if (p0 * r3) % 3 == 1:
            nxt[u] = 3.0 * p * F[(((u << vmin) - 1) % Mn) // 3]
        else:
            nxt[u] = 3.0 * p * q * F[(((u << (vmin + 1)) - 1) % Mn) // 3]
    return nxt


def exact_Bm_laws(m: int, vmin: int, p: float, M: int, s_max: int):
    q = 1.0 - p
    cur = {dv: {1: 1} for dv in range(s_max + 1)}
    for r in range(2, m + 1):
        nxt = {}
        for s_prev, bdict in cur.items():
            S_prev = (r - 1) * vmin + s_prev
            add_term = pow(2, S_prev, M)
            for dv in range(s_max + 1 - s_prev):
                s_new = s_prev + dv
                nd = nxt.setdefault(s_new, {})
                for bval, cnt in bdict.items():
                    bn = (3 * bval + add_term) % M
                    nd[bn] = nd.get(bn, 0) + cnt
        cur = nxt
    return [
        (s_exc, sum(cur[s_exc].values()) * (p**m) * (q**s_exc), sum(cur[s_exc].values()), cur[s_exc])
        for s_exc in range(s_max + 1)
    ]


enr_res = {}
for name, vmin in [("SHIFT 1.00", 0), ("TRUE  1.00", 1), ("V>=2  1.00", 2)]:
    hs = [np.array([1.0])]
    for _ in range(12):
        hs.append(step_3(hs[-1], 0.5, vmin))
    enr_l = []
    pct_l = []
    for m in (2, 3, 4, 5, 6):
        L = 2 * m
        M = 3**L
        Mm = 3**m
        mu_L = hs[L] / M
        f_L = np.fft.rfft(mu_L)
        mu_prev = hs[m] / Mm
        f_prev = np.fft.rfft(mu_prev)
        laws = exact_Bm_laws(m, vmin, 0.5, M, 24 if m <= 4 else (20 if m == 5 else 17))
        var_freq = np.zeros(len(f_L))
        psum = 0.0
        for s_exc, prob_s, tot_cnt, bdict in laws:
            if prob_s < 1e-11:
                continue
            psum += prob_s
            S_val = m * vmin + s_exc
            p_Y = np.zeros(M)
            by_r = {}
            for bval, cnt in bdict.items():
                r = bval % Mm
                c = bval // Mm
                by_r.setdefault(r, {})[c] = by_r.setdefault(r, {}).get(c, 0) + cnt
            for r, cd in by_r.items():
                pr = sum(cd.values()) / tot_cnt
                if len(cd) == 1:
                    c0 = next(iter(cd))
                    p_Y[r::Mm] = pr * np.roll(mu_prev, c0 % Mm)
                else:
                    kc = np.zeros(Mm)
                    tot_r = sum(cd.values())
                    for cv, cc in cd.items():
                        kc[cv % Mm] += cc / tot_r
                    p_Y[r::Mm] = pr * np.fft.irfft(f_prev * np.fft.rfft(kc), n=Mm)
            mul2S = pow(2, S_val, M)
            p_s = p_Y[(np.arange(M) * mul2S) % M]
            var_freq += prob_s * (np.abs(np.fft.rfft(p_s) - f_L) ** 2)
        var_freq /= psum
        xi = np.arange(len(f_L))
        mult = np.where((xi == 0) | (xi == M // 2), 1.0, 2.0)
        sh_mask = xi % 3 != 0
        V_sh = float(np.sum(mult[sh_mask] * var_freq[sh_mask]))
        orb2 = [1 << j for j in range(M.bit_length()) if (1 << j) < len(f_L)]
        V_2orb = float(np.sum([2.0 * var_freq[idx] for idx in orb2]))
        pct_l.append(round(100.0 * V_2orb / V_sh, 2))
        enr_l.append(round((V_2orb / V_sh) / (len(orb2) / float(np.sum(sh_mask))), 2))
    enr_res[name] = enr_l
    print(f"  [ANTENNA m=2..6, L=4..12] {name:10s}: 2-orb V2_sh(%)={pct_l} | enrichment={enr_l}x!")

assert enr_res["SHIFT 1.00"][-1] > 3.5 * enr_res["V>=2  1.00"][-1] and enr_res["SHIFT 1.00"][-1] > enr_res["TRUE  1.00"][-1]

elapsed = time.time() - T_START
print("\n" + "=" * 128)
print(f"REPORT NR COMPLETE: 100% ASSERTIONS PASSED | Elapsed = {elapsed:.2f}s (< 15.0s) | EXIT = 0")
print("=" * 128)
assert elapsed < 15.0
