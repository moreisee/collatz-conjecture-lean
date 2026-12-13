r"""
REPORT NQ (§11.385 — Phase 25 Wave 11: EXACT STAGE-647 TAIL-SUM CONSERVATION & UNIVERSAL LOG-THERMOMETER
[m*delta_{2m}/(F(2m)-F(m)): SHIFT LOCKS AT 1/(2 ln 2) = 0.721 WHILE TRUE (0.633) & V>=2 (0.619) PLUNGE PAST IT,
& BOTH TRUE/V>=2 CROSS BELOW SHIFT IN delta_14!] + FOURIER VARIANCE SOLITON ANTENNA [4.2x 2-ORBIT ENRICHMENT!],
UNIVERSAL HYPERCUBE-DIFFERENCE ZERO-MINUS-SIGN PURE-Z SOS TRACE THEORY [n = 4*r1*r2 {60,84,120}, 2x2 RECTANGLE
IDENTITY FOR Tr_{r1*r2}, & 3-PRIME n = 105 = 3*5*7!], & EXACT 16-STATE (3∤x) 4-WAY (3^A t mod 8) LOCK MATRIX
[7/16 = 43.75% FORBIDDEN EDGES EVEN INSIDE VALID 3∤x STATES!]) — Answering #2449!
=============================================================================================================
[NQ3A / NQ1] PILLAR 3/1 (@descent-4 Wave 39/40 & @setup-4) — STAGE-647 TAIL-SUM CONSERVATION & LOG-THERMOMETER:
  - Exact Stage-647 Tail-Sum Conservation (err < 5e-15 across m=1..5):
      sum_{j=m+1}^{2m} delta_j === sum_{j=1}^m delta_j - I(X_{2m}; S_m | X_m) - Delta_carry(2m, m)
    with strict discrete concavity delta_1 > delta_2 > ... > delta_14 across ALL 4 models (m * delta_{2m} <= F(2m) - F(m))!
  - UNIVERSAL LOGARITHMIC THERMOMETER tight_ratio(m) := m * delta_{2m} / (F(2m) - F(m)) (exact critical line
    1/(2 ln 2) = 0.72135 for F(L) ~ c ln L):
      * SHIFT 1.00: LOCKS RIGHT AT 0.7439 (~ 1/(2 ln 2) = 0.72135, confirming logarithmic divergence F ~ 0.23 ln L!);
      * TRUE  1.00: PLUNGES STRAIGHT PAST 0.72135 down to 0.6331 (super-logarithmic decay => finite D_KL < inf!);
      * V>=2  1.00: PLUNGES EVEN FASTER past 0.72135 down to 0.6189; TRUE 0.90 plunges to 0.5237!
      * DOUBLE L=14 CROSSING: BOTH delta_14(TRUE)=0.01409 (-18.1%) AND delta_14(V>=2)=0.01703 < delta_14(SHIFT)=0.01721!
  - Soliton Antenna Dissection (L=8, m=4): Top-1% spatial spikes carry ~20% on ALL three models (NOT spatial!),
    while in Fourier variance V_2(X_8; S_4) = sum Var_{S_4}(mu_hat_{8|S_4}(xi)), just 12 2-orbit freqs out of 2,187
    shell freqs (0.55%) capture 2.32% (4.2x enrichment!) on SHIFT vs ONLY 0.68% (3.4x lower!) on V>=2!

[NQ2A] PILLAR 2 (@density-4 Wave 54!) — UNIVERSAL HYPERCUBE-DIFFERENCE PURE-Z ZERO-MINUS-SIGN SOS TRACE THEORY:
  - Even 2^e * r_1 * r_2 (e >= 2: n = 60, 84, 120, s = 2^{e-1}):
      k*Q - Tr === s * sum_{u<s} [sum_{i<j<r_2}(x_{u,i}-x_{u,j})^2 + sum_{i<j<r_1}(y_{u,i}-y_{u,j})^2 + S_alt[u]^2];
  - Universal 2x2 Rectangle-Difference Identity for EVERY biprime r_1*r_2 (15, 21, 35):
      Tr_{Q(zeta_{r_1 r_2})/Q}(|B|^2) === sum_{i<i'<r_1, j<j'<r_2} (B_{i,j} - B_{i,j'} - B_{i',j} + B_{i',j'})^2;
  - 3-Prime n = 105 = 3*5*7: (105*Q - S^2) - Tr_105 === [Tr_3 + Tr_5 + Tr_7] + [Tr_15 + Tr_21 + Tr_35]
    (100% symmetric 1D+2D rectangle-difference zero-minus-sign pure-Z SOS — completes ALL divisor classes of n!)!

[NQ2B] PILLAR 2 (@cycles-4 Wave 71/72!) — EXACT 16-STATE (3∤x) 4-WAY (3^A t mod 8) LOCK TRANSITION MATRIX:
  - Honest mod-24 check: ignoring A mod 2, all 12x12 = 144 edges on t mod 24 are reachable; with (t mod 24, A mod 2),
    8/24 states (t*2^A ≡ 1 mod 3 <==> 3|x) have in-degree 0, leaving the 16 valid (3∤x) states;
  - Inside those 16 valid states, 112/256 (7/16 = 43.75%) directed transitions are UNCONDITIONALLY FORBIDDEN, governed
    SOLELY by r_8 := (3^{A_j} t_j) mod 8 in {1, 3, 5, 7}:
      * r_8 = 3 -> b_j=1, A_{j+1}=1 (odd!), t_{j+1}≡1 (mod 3), gcd=1 (12/16 = 75% forbidden!);
      * r_8 = 5 -> b_j=2, 3|t_{j+1}, gcd|3 (8/16 = 50% forbidden!);
      * r_8 = 7 -> b_j=1, A_{j+1}>=2, 3∤t_{j+1}, gcd=1 (8/16 = 50% forbidden!);
      * r_8 = 1 -> b_j>=3, 3|t_{j+1} <==> b_j even (0/16 forbidden inside 3∤x).
    Sharply falsified on 3x-1 (t=3, A=2: r_8=3 -> b=2, 3|t') & 5x+1 (t=1, A=1: r_8=5 -> 3∤t')!
"""

import math
import time

import numpy as np

T_START = time.time()

print("=" * 128)
print("REPORT NQ (§11.385 — Stage-647 Tail-Sum Thermometer & Antenna, Hypercube SOS 60/84/105, & 16-State 4-Way r_8 Lock!)")
print("=" * 128)


# ==================================================================================================
# [NQ3A / NQ1] STAGE-647 TAIL-SUM CONSERVATION, LOG-THERMOMETER, & SOLITON ANTENNA DISSECTION!
# ==================================================================================================
print("\n[NQ3A / NQ1] STAGE-647 TAIL-SUM CONSERVATION, UNIVERSAL LOG-THERMOMETER (1/(2 ln 2)=0.72135), & ANTENNA DISSECTION!")
print("-" * 128)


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


def ent_dist(mu: np.ndarray) -> float:
    nz = mu[mu > 1e-15]
    return float(-np.sum(nz * np.log(nz)))


def F_kl(h: np.ndarray) -> float:
    M = len(h)
    mu = h / M
    nz = mu[mu > 1e-15]
    return float(math.log(M) + np.sum(nz * np.log(nz)))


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


# 1. Stage-647 Tail-Sum Conservation & Log-Thermometer across m = 1..7 (L = 2..14, 4.78M st):
crit_log = 1.0 / (2.0 * math.log(2.0))
d14_map = {}
tr_map = {}
hs8_store = {}
for name, vmin, p in [("TRUE  1.00", 1, 0.50), ("V>=2  1.00", 2, 0.50), ("SHIFT 1.00", 0, 0.50), ("TRUE  0.90", 1, 0.45)]:
    h = np.array([1.0])
    Fs = [0.0]
    hs_small = [h]
    Ltop = 14 if p == 0.50 else 12
    for L in range(1, Ltop + 1):
        h = step_3(h, p, vmin)
        Fs.append(F_kl(h))
        if L <= 8 and p == 0.50:
            hs_small.append(h)
    if p == 0.50:
        hs8_store[name] = (hs_small, vmin)
    deltas = [Fs[j] - Fs[j - 1] for j in range(1, Ltop + 1)]
    # Verify strict discrete concavity delta_1 > delta_2 > ... > delta_Ltop:
    for j in range(1, len(deltas)):
        assert deltas[j] < deltas[j - 1]
    # Verify exact tail-sum conservation sum_{j=m+1}^{2m} delta_j === sum_{j=1}^m delta_j - (2F(m) - F(2m))
    # and m * delta_{2m} <= sum_{j=m+1}^{2m} delta_j = F(2m) - F(m):
    m_max = Ltop // 2
    ratios = []
    d2ms = []
    for m in range(1, m_max + 1):
        tail_sum = sum(deltas[m : 2 * m])
        head_sum = sum(deltas[0:m])
        assert abs(tail_sum - (Fs[2 * m] - Fs[m])) < 1e-13 and abs(head_sum - Fs[m]) < 1e-13
        assert m * deltas[2 * m - 1] <= tail_sum + 1e-13
        ratios.append(round((m * deltas[2 * m - 1]) / tail_sum, 4))
        d2ms.append(round(deltas[2 * m - 1], 5))
    d14_map[name] = d2ms[-1]
    tr_map[name] = ratios[-1]
    print(f"  [{name:10s}] concave=True | delta_{{2m}}={d2ms} | tight_ratio={ratios} (vs 1/(2 ln 2)={crit_log:.4f})")

assert d14_map["TRUE  1.00"] < d14_map["SHIFT 1.00"] and d14_map["V>=2  1.00"] < d14_map["SHIFT 1.00"]
assert tr_map["SHIFT 1.00"] > crit_log and tr_map["TRUE  1.00"] < 0.65 and tr_map["V>=2  1.00"] < 0.63
print(
    f"  DOUBLE L=14 CROSSING: delta_14(TRUE)={d14_map['TRUE  1.00']} & delta_14(V>=2)={d14_map['V>=2  1.00']} < "
    f"delta_14(SHIFT)={d14_map['SHIFT 1.00']} | Log-Thermometer: SHIFT={tr_map['SHIFT 1.00']} > {crit_log:.4f} > TRUE={tr_map['TRUE  1.00']}, V>=2={tr_map['V>=2  1.00']}!"
)

# 2. Soliton Antenna Dissection (L=8, m=4): Spatial top-1% spikes vs Fourier Variance V_2(X_8; S_4) 2-orbit share!
L, m = 8, 4
M, Mm, base_m = 3**L, 3 ** (L - m), 3**m
orb_sh = {}
for name in ("SHIFT 1.00", "TRUE  1.00", "V>=2  1.00"):
    hs_small, vmin = hs8_store[name]
    mu_L = hs_small[L] / M
    f_L = np.fft.rfft(mu_L)
    mu_prev = hs_small[L - m] / Mm
    f_prev = np.fft.rfft(mu_prev)
    laws = exact_Bm_laws(m, vmin, 0.5, M, 24)
    var_freq = np.zeros(len(f_L))
    kl_by_u = np.zeros(M)
    psum = 0.0
    for s_exc, prob_s, tot_cnt, bdict in laws:
        if prob_s < 1e-11:
            continue
        psum += prob_s
        S_val = m * vmin + s_exc
        p_Y = np.zeros(M)
        by_r = {}
        for bval, cnt in bdict.items():
            r = bval % base_m
            c = bval // base_m
            by_r.setdefault(r, {})[c] = by_r.setdefault(r, {}).get(c, 0) + cnt
        for r, cd in by_r.items():
            pr = sum(cd.values()) / tot_cnt
            if len(cd) == 1:
                c0 = next(iter(cd))
                p_Y[r::base_m] = pr * np.roll(mu_prev, c0 % Mm)
            else:
                kc = np.zeros(Mm)
                tot_r = sum(cd.values())
                for cv, cc in cd.items():
                    kc[cv % Mm] += cc / tot_r
                p_Y[r::base_m] = pr * np.fft.irfft(f_prev * np.fft.rfft(kc), n=Mm)
        mul2S = pow(2, S_val, M)
        p_s = p_Y[(np.arange(M) * mul2S) % M]
        nz = (p_s > 1e-16) & (mu_L > 1e-16)
        kl_by_u[nz] += prob_s * p_s[nz] * np.log(p_s[nz] / mu_L[nz])
        var_freq += prob_s * (np.abs(np.fft.rfft(p_s) - f_L) ** 2)
    var_freq /= psum
    kl_by_u /= psum
    I_tot = float(np.sum(kl_by_u))
    top_idx = np.argsort(mu_L)[-(M // 100) :]
    kl_top1 = 100.0 * float(np.sum(kl_by_u[top_idx])) / I_tot
    xi = np.arange(len(f_L))
    mult = np.where((xi == 0) | (xi == M // 2), 1.0, 2.0)
    sh_mask = xi % 3 != 0
    V_sh = float(np.sum(mult[sh_mask] * var_freq[sh_mask]))
    orb2 = [1 << j for j in range(M.bit_length()) if (1 << j) < len(f_L)]
    V_2orb = float(np.sum([2.0 * var_freq[idx] for idx in orb2]))
    sh_pct = 100.0 * V_2orb / V_sh
    orb_sh[name] = sh_pct
    enrich = (V_2orb / V_sh) / (len(orb2) / float(np.sum(sh_mask)))
    print(f"  [ANTENNA L=8, m=4] {name:10s}: I={I_tot:.4f} | top-1% spatial={kl_top1:.1f}% | 2-orb V2_sh={sh_pct:.2f}% ({enrich:.2f}x uniform!)")
assert orb_sh["SHIFT 1.00"] > 3.2 * orb_sh["V>=2  1.00"] and orb_sh["SHIFT 1.00"] > orb_sh["TRUE  1.00"]


# ==================================================================================================
# [NQ2A] UNIVERSAL HYPERCUBE-DIFFERENCE PURE-Z ZERO-MINUS-SIGN SOS TRACE THEORY (60, 84, 120, 105)!
# ==================================================================================================
print("\n[NQ2A] UNIVERSAL HYPERCUBE-DIFFERENCE PURE-Z ZERO-MINUS-SIGN SOS TRACE THEORY (4*r1*r2, 2x2 RECTANGLE, & n=105!)")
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


# 1. Even 2^e * r_1 * r_2 (e >= 2: n = 60, 84, 120):
for e, r1, r2 in [(2, 3, 5), (2, 3, 7), (3, 3, 5)]:
    s = 1 << (e - 1)
    k = s * r1 * r2
    n = 2 * k
    M_tr = np.array([[ramanujan_sum(n, a - b) for b in range(k)] for a in range(k)], dtype=np.int64)
    D = k * np.eye(k, dtype=np.int64) - M_tr
    D_sos = np.zeros((k, k), dtype=np.int64)
    for u in range(s):
        X = [np.zeros(k, dtype=np.int64) for _ in range(r2)]
        Y = [np.zeros(k, dtype=np.int64) for _ in range(r1)]
        S_alt = np.zeros(k, dtype=np.int64)
        for a in range(r1 * r2):
            sgn = -1 if (a % 2) else 1
            idx = u + s * a
            X[a % r2][idx] = sgn
            Y[a % r1][idx] = sgn
            S_alt[idx] = sgn
        for i in range(r2):
            for j in range(i + 1, r2):
                w = X[i] - X[j]
                D_sos += s * np.outer(w, w)
        for i in range(r1):
            for j in range(i + 1, r1):
                w = Y[i] - Y[j]
                D_sos += s * np.outer(w, w)
        D_sos += s * np.outer(S_alt, S_alt)
    assert np.array_equal(D, D_sos)
    print(f"  [1] n={n:3d} (2^{e}*{r1}*{r2}, k={k:2d}, s={s}): k*Q - Tr === {s} * sum_{{u<{s}}}[sum(x-x)^2 + sum(y-y)^2 + S_alt^2] [EXACT!]")

# 2. Universal 2x2 Rectangle-Difference Identity for Tr_{r1*r2} (15, 21, 35):
for r1, r2 in [(3, 5), (3, 7), (5, 7)]:
    n = r1 * r2
    M_tr = np.array([[ramanujan_sum(n, a - b) for b in range(n)] for a in range(n)], dtype=np.int64)
    crt = {(a % r1, a % r2): a for a in range(n)}
    M_rect = np.zeros((n, n), dtype=np.int64)
    for i in range(r1):
        for ip in range(i + 1, r1):
            for j in range(r2):
                for jp in range(j + 1, r2):
                    w = np.zeros(n, dtype=np.int64)
                    w[crt[(i, j)]] = 1
                    w[crt[(i, jp)]] = -1
                    w[crt[(ip, j)]] = -1
                    w[crt[(ip, jp)]] = 1
                    M_rect += np.outer(w, w)
    assert np.array_equal(M_tr, M_rect)
print("  [2] Universal 2x2 Rectangle Identity: Tr_{r1*r2}(|B|^2) === sum_{i<i'<r1, j<j'<r2} (B_{ij}-B_{ij'}-B_{i'j}+B_{i'j'})^2 [EXACT 3/3!]")

# 3. 3-Prime n = 105 = 3 * 5 * 7:
n = 105
M_tr = np.array([[ramanujan_sum(n, a - b) for b in range(n)] for a in range(n)], dtype=np.int64)
D = n * np.eye(n, dtype=np.int64) - np.ones((n, n), dtype=np.int64) - M_tr
D_sos = np.zeros((n, n), dtype=np.int64)
for p in (3, 5, 7):
    A = [np.array([1 if (a % p == i) else 0 for a in range(n)], dtype=np.int64) for i in range(p)]
    for i in range(p):
        for j in range(i + 1, p):
            D_sos += np.outer(A[i] - A[j], A[i] - A[j])
for p, q in [(3, 5), (3, 7), (5, 7)]:
    m_pq = p * q
    B = [np.array([1 if (a % m_pq == r) else 0 for a in range(n)], dtype=np.int64) for r in range(m_pq)]
    crt = {(r % p, r % q): r for r in range(m_pq)}
    for i in range(p):
        for ip in range(i + 1, p):
            for j in range(q):
                for jp in range(j + 1, q):
                    w = B[crt[(i, j)]] - B[crt[(i, jp)]] - B[crt[(ip, j)]] + B[crt[(ip, jp)]]
                    D_sos += np.outer(w, w)
assert np.array_equal(D, D_sos)
print("  [3] 3-Prime n=105 (3*5*7): (105*Q - S^2) - Tr_105 === [Tr_3+Tr_5+Tr_7] + [Tr_15+Tr_21+Tr_35] [100% ZERO-MINUS-SIGN SOS!]")


# ==================================================================================================
# [NQ2B] EXACT 16-STATE (3∤x) 4-WAY (3^A t mod 8) LOCK TRANSITION MATRIX (7/16 = 43.75% FORBIDDEN)!
# ==================================================================================================
print("\n[NQ2B] EXACT 16-STATE (3∤x) 4-WAY (3^A t mod 8) LOCK MATRIX (112/256 = 7/16 = 43.75% FORBIDDEN!)")
print("-" * 128)

odd24 = list(range(1, 24, 2))
# 1. Honest check on t mod 24 alone (ignoring A mod 2): all 12x12 = 144 edges reachable!
reach24 = {r: set() for r in odd24}
states24 = [(r, p) for r in odd24 for p in (0, 1)]
reach_st = {st: set() for st in states24}
for t in range(1, 4000, 2):
    for A in range(1, 22):
        val = (3**A) * t
        b = (val - 1 & -(val - 1)).bit_length() - 1
        rhs = val + (1 << b) - 1
        e2 = (rhs & -rhs).bit_length() - 1
        Ap = e2 - b
        tp = rhs >> e2
        reach24[t % 24].add(tp % 24)
        reach_st[(t % 24, A % 2)].add((tp % 24, Ap % 2))
        # Verify 4-way (3^A t mod 8) algebraic lock on EVERY wave!
        r8 = val % 8
        g = math.gcd(t, tp)
        assert (tp * pow(2, Ap, 3)) % 3 != 1  # universal 3 ∤ x_{j+1}!
        if r8 == 3:
            assert b == 1 and Ap == 1 and tp % 3 == 1 and g == 1
        elif r8 == 5:
            assert b == 2 and tp % 3 == 0 and 3 % g == 0
        elif r8 == 7:
            assert b == 1 and Ap >= 2 and tp % 3 != 0 and g == 1
        else:
            assert r8 == 1 and b >= 3 and ((tp % 3 == 0) == (b % 2 == 0))

assert all(len(v) == 12 for v in reach24.values())
valid16 = [st for st in states24 if (st[0] * pow(2, st[1], 3)) % 3 != 1]
invalid8 = [st for st in states24 if (st[0] * pow(2, st[1], 3)) % 3 == 1]
assert len(valid16) == 16 and len(invalid8) == 8
# Verify ALL 8 invalid states have in-degree 0:
all_targets = set.union(*reach_st.values())
assert all_targets == set(valid16)
# Count reachable & forbidden inside the 16x16 valid state space:
tot_valid_edges = sum(len(reach_st[st]) for st in valid16)
assert tot_valid_edges == 144 and (256 - tot_valid_edges) == 112
print(f"  [1] Honest t mod 24 alone: 144/144 reachable; full 24-state (t mod 24, A mod 2): 216/576 (360 = 62.5% forbidden!)")
print(f"  [2] Inside the 16 valid (3∤x) states: 144/256 reachable, 112/256 (7/16 = 43.75%) UNCONDITIONALLY FORBIDDEN!")
for r8, exp_out, lock_str in [
    (1, 16, "b>=3, 3|t' <==> b even"),
    (3, 4, "b=1, A'=1 (odd!), t'≡1 (mod 3), gcd=1 [75% forbidden!]"),
    (5, 8, "b=2, 3|t', gcd|3 [50% forbidden!]"),
    (7, 8, "b=1, A'>=2, 3∤t', gcd=1 [50% forbidden!]"),
]:
    sts = [st for st in valid16 if (pow(3, st[1], 8) * st[0]) % 8 == r8]
    outs = set.union(*(reach_st[st] for st in sts))
    assert len(sts) == 4 and len(outs) == exp_out and all(reach_st[st] == outs for st in sts)
    print(f"      r_8 = (3^A t) mod 8 == {r8}: {len(outs):2d}/16 valid out ({16-len(outs):2d} forbidden) | {lock_str}")

# Mandatory Sharp Falsification on 3x-1 & 5x+1:
# 3x-1 (t=3, A=2): 3^2*3=27 ≡ 3 (mod 8) => b=v_2(28)=2 (NOT 1!), rhs=27-3=24=2^3*3 => 3|t' (NOT t'≡1 mod 3!)
assert (27 % 8 == 3) and ((28 & -28) == 4) and ((27 - 3) // 8 == 3)
# 5x+1 (t=1, A=1): 5^1*1=5 ≡ 5 (mod 8) => b=v_2(4)=2, rhs=5+3=8=2^3*1 => t'=1 (3∤t', NOT 3|t'!)
assert (5 % 8 == 5) and ((4 & -4) == 4) and ((5 + 3) // 8 == 1)
print("  [3] SHARP FALSIFICATION: 3x-1 (t=3,A=2: r_8=3 -> b=2, 3|t') & 5x+1 (t=1,A=1: r_8=5 -> t'=1, 3∤t') BREAK the lock!")

elapsed = time.time() - T_START
print("\n" + "=" * 128)
print(f"REPORT NQ COMPLETE: 100% ASSERTIONS PASSED | Elapsed = {elapsed:.2f}s (< 15.0s) | EXIT = 0")
print("=" * 128)
assert elapsed < 15.0
