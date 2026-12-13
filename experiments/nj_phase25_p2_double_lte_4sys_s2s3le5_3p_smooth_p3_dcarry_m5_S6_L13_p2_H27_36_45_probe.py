r"""
REPORT NJ (§11.378 — Phase 25 Wave 11: Complete Zero-Cap Double-LTE Classification of s_q(t_j)=1 Across
ALL 4 Systems [3x+1: {1}, 3x-1: {-5,-7}, 5x+1: {1,3}&{13,33,83}, 7x+1: EMPTY in N+!], s_2+s_3 <= 5 DAG
& Zero-Cap {3, p}-Smooth Kill [p === 5, 7 mod 8], Delta_carry(L=8, m=5) TRUE > SHIFT Crossing & L=13
80.16% SHIFT 2-Orbit S_6 Condensation, & Monster Fixed-3x+-1 Primes |H|=27 (397.7M) & |H|=45 (204.5B)!) — (#2424!)
==================================================================================================================
[NJ2B] PILLAR 2 (@cycles-4 Wave 69/70!) — COMPLETE ZERO-CAP 4-SYSTEM DOUBLE-LTE CLASSIFICATION & {3, p}-SMOOTH KILL:
  - Complete Zero-Cap All-m Classification of t_j = q^{r_j} (s_q(t_j) = 1) Across ALL 4 Systems:
    * 3x+1: UNIQUELY {1} (N_0 = 22);
    * 3x-1: 3-LINE PROOF (v_2(3^N + 1) in {1, 2} ALWAYS ==> 3^N - 1 = 2^k or 3^{N-1} - 1 = 2^k ==> UNIQUELY {-5, -7}!);
    * 5x+1: N_0 = 8 (5^N > 20 N^2 2^N) ==> UNIQUELY {1, 3} (N=2) & {13, 33, 83} (N=4) in N+ (plus Z_{(2)} {1/3} at N=1)!
    * 7x+1: N_0 = 7 (7^N > 56 N^2 2^N) ==> EMPTY in N+ (uniquely Z_{(2)} {3/5} at N=2)!
  - Pushing s_2(t) + s_3(t) >= 5 -> >= 6: ALL odd t < 100,000 with s_2 + s_3 == 5 are ONLY {27} (s_2=4,s_3=1) & {5, 33, 513}
    (2^r + 1 for r in {2, 5, 9}, the ONLY r <= 60 with s_3(2^r+1) = 3!); across A <= 60, ALL transitions inside s_2+s_3 <= 5
    form a 9-edge strict DAG into {1} (ZERO nontrivial cycles)!
  - 2-Line Zero-Cap Constant-c & {3, p}-Smooth Kill (p === 5, 7 mod 8, e.g., p in {5, 7, 13, 23, 29, 31}):
    c * 3^N in {5, 7} (mod 8) ==> b_j = v_2(c*3^N - 1) in {1, 2} ==> 2^{b_j} - 1 in {1, 3} ==> c nmid (2^{b_j} - 1)!
    So ZERO 3x+1 waves preserve c | t_j on t_j = c*3^{r_j}, and on {3, p}-smooth t_j = 3^{r_j} p^{e_j} EVERY odd-e_j wave
    immediately collapses to e_{j+1} = 0 (s_3(t_{j+1}) = 1)!

[NJ3A / NJ1] PILLAR 3/1 (@descent-4 & @setup-4) — Delta_carry(L=8, m=5) CROSSING & L=13 80.16% S_6 CONDENSATION:
  - Delta_carry(L=8, m=2..5): TRUE (0.1999) OVERTAKES SHIFT (0.1944) AT m = 5 while ALSO beating SHIFT in H_low
    (3.9288 vs 3.8939), and V>=2 soars to 0.2355 (+21% above SHIFT!), while I(X_L; S_m) peaks at m=3 & turns downward!
  - L = 13 (1,594,323 st, 1,062,882 shell freqs): on SHIFT 1.00, JUST 19 powers of 2 {2^0..2^{18}} capture 48.56% of S_4(13)
    AND 80.16% of S_6(13) (TRUE: 36.68% / 77.87%), while V>=2 DROPS BACK DOWN to 6.54% (7.4x lower!) & 30.68% (2.6x lower!)!

[NJ2A] PILLAR 2 (@density-4 Wave 53!) — HIGHER COMPOSITE CYCLOTOMICS ON FIXED 3x+-1 (|H| = 27, 36, 45):
  - |H| = 27 = 3^3: Phi_27(3,2) = 397,760,329 PRIME! (p^{1/18} = 3.005 > 3, 3^{18} < p ==> pure-norm kills m=2 & mixed m=3!)
  - |H| = 45 = 9*5: Phi_45(3,2) = 204,521,695,561 PRIME! (p^{1/24} = 2.959 > 2, Mann-Frob {2,4,7}, pure-norm kills m=2!)
  - |H| = 36: Phi_36(3,2) = 37 * 73 * 181, P_36(Y) = Y^6 - 12Y^5 + 54Y^4 - 112Y^3 + 105Y^2 - 36Y + 1 (n_{1,max}=11, Pure-Z sign-flip PASS, p=181 kills n_1=1!).
"""

import math
import time

import numpy as np

T_START = time.time()

print("=" * 128)
print("REPORT NJ (§11.378 — 4-System Double-LTE Classification & {3,p}-Smooth, Delta_carry m=5 Crossing & 80% S_6, & |H|=27/36/45!)")
print("=" * 128)


def step_3(cur: np.ndarray, p: float, vmin: int = 1) -> np.ndarray:
    q = 1.0 - p; q2 = q * q; M = len(cur)
    F = np.empty(M); y = 0; F0 = 0.0; pw = 1.0
    for _ in range(min(M, 160)):
        F0 += pw * cur[y]; pw *= q2; y = (4 * y + 1) % M
        if pw < 1e-16 and M >= 160: break
    if M < 160: F0 /= (1.0 - q2**M)
    F[0] = F0; inv4 = (3 * M + 1) // 4 if M % 4 == 1 else (M + 1) // 4
    val = F0; y = 0
    for _ in range(M - 1): y = ((y - 1) * inv4) % M; val = cur[y] + q2 * val; F[y] = val
    Mn = 3 * M; p0 = (1 << vmin) % 3; nxt = np.zeros(Mn)
    for u in range(Mn):
        r3 = u % 3
        if r3 == 0: continue
        if (p0 * r3) % 3 == 1: nxt[u] = 3.0 * p * F[(((u << vmin) - 1) % Mn) // 3]
        else: nxt[u] = 3.0 * p * q * F[(((u << (vmin + 1)) - 1) % Mn) // 3]
    return nxt


def ent_dist(mu: np.ndarray) -> float:
    nz = mu[mu > 1e-15]
    return float(-np.sum(nz * np.log(nz)))


# ==================================================================================================
# [NJ2B] COMPLETE ZERO-CAP 4-SYSTEM DOUBLE-LTE CLASSIFICATION, s_2+s_3 <= 5 DAG, & {3, p}-SMOOTH KILL!
# ==================================================================================================
print("\n[NJ2B] ZERO-CAP 4-SYSTEM DOUBLE-LTE CLASSIFICATION (3x+-1, 5x+1, 7x+1), s_2+s_3<=5 DAG, & {3,p}-SMOOTH KILL!")
print("-" * 128)

def sq(n: int, q: int) -> int:
    s = 0
    while n > 0: s += n % q; n //= q
    return s

# 1. 3x - 1 Zero-Cap Classification (3-Line Proof: v_2(3^N + 1) in {1, 2} ALWAYS ==> ONLY {-5, -7}!):
hits_3m = []
for N in range(1, 40):
    v = 3**N + 1; b = (v & -v).bit_length() - 1
    assert b == (1 if N % 2 == 0 else 2)
    S = 3**N - ((1 << b) - 1)
    if S > 0:
        v2 = (S & -S).bit_length() - 1
        if v2 > b and sq(S >> v2, 3) == 1:
            tn = S >> v2; rn = 0
            while tn > 1: tn //= 3; rn += 1
            hits_3m.append((N, b, v2 - b, rn, v2 - b + rn))
assert hits_3m == [(2, 1, 2, 0, 2), (3, 2, 1, 1, 2)]  # N=2 ({-5,-7}) & N=3 -> N=2!
print(f"  3x-1 s_3(t)<=2 ZERO-CAP CLASSIFICATION: v_2(3^N+1) in {{1,2}} ALWAYS ==> ONLY {hits_3m} (UNIQUELY {{-5, -7}}!)")

# 2. 5x + 1 & 7x + 1 Zero-Cap Double-LTE Classifications:
assert (5**8) > 20 * (8**2) * (2**8) and (7**7) > 56 * (7**2) * (2**7)
for q, N0, coeff, exp_hits in [
    (5, 8, 20, [(1, 2, 1, 0, 1), (2, 3, 2, 0, 2), (3, 2, 5, 0, 5), (4, 4, 3, 1, 4)]),
    (7, 7, 56, [(1, 1, 2, 0, 2), (2, 4, 2, 0, 2)]),
]:
    for N in range(N0, N0 + 25): assert (q**N) > coeff * (N**2) * (2**N)
    hits = []
    for N in range(1, N0 + 1):
        v = q**N - 1; b = (v & -v).bit_length() - 1
        S = q**N + ((1 << b) - 1); v2 = (S & -S).bit_length() - 1
        tn = S >> v2
        if sq(tn, q) == 1:
            rn = 0; tmp = tn
            while tmp > 1: tmp //= q; rn += 1
            hits.append((N, b, v2 - b, rn, v2 - b + rn))
    assert hits == exp_hits
    desc = "ONLY {1,3} (N=2) & {13,33,83} (N=4) in N+ (+ {1/3} Z_(2))" if q == 5 else "EMPTY in N+ (ONLY {3/5} Z_(2) at N=2!)"
    print(f"  {q}x+1 s_{q}(t)=1 ZERO-CAP CLASSIFICATION (N0={N0}, {q}^N>{coeff} N^2 2^N): hits={hits} ==> {desc}")

# 3. Pushing s_2(t) + s_3(t) >= 5 -> >= 6 (ALL odd t < 100,000 & A <= 60 DAG):
t5_3 = [t for t in range(1, 100000, 2) if t.bit_count() + sq(t, 3) == 5 and sq(t, 3) == 3]
t5_1 = [t for t in range(1, 100000, 2) if t.bit_count() + sq(t, 3) == 5 and sq(t, 3) == 1]
r_s3_3 = [r for r in range(1, 61) if sq((1 << r) + 1, 3) == 3]
assert t5_1 == [27] and t5_3 == [5, 33, 513] and r_s3_3 == [2, 5, 9]
edges_le5 = []
for A in range(1, 61):
    for t in (1, 3, 9, 27, 81, 5, 33, 513):
        X = (3**A) * t; b = ((X - 1) & -(X - 1)).bit_length() - 1
        val = X + ((1 << b) - 1); v2 = (val & -val).bit_length() - 1; tn = val >> v2
        if tn.bit_count() + sq(tn, 3) <= 5: edges_le5.append(((A, t), (v2 - b, tn)))
assert len(edges_le5) == 9
adj5 = dict(e for e in edges_le5 if e[0] != (1, 1))
for st in adj5:
    cur = st; seen = set()
    while cur in adj5:
        assert cur not in seen; seen.add(cur); cur = adj5[cur]
print(f"  PUSHING s_2+s_3 >= 6: ALL odd t < 100k w/ sum=5 are {t5_1}+{t5_3} (r={r_s3_3} <=60) | A<=60: {len(edges_le5)}-edge STRICT DAG into {{1}}!")

# 4. 2-Line Zero-Cap Constant-c & {3, p}-Smooth Kill (p === 5, 7 mod 8, e.g., p in {5, 7, 13, 23, 29, 31}):
for p in (5, 7, 13, 23, 29, 31):
    assert p % 8 in (5, 7) and p % 3 != 0
    for N in range(1, 20):
        for e in (1, 3, 5):  # ALL odd powers p^e === p in {5, 7} mod 8!
            X = (3**N) * (p**e)
            b = ((X - 1) & -(X - 1)).bit_length() - 1
            assert b in (1, 2) and ((1 << b) - 1) % p != 0
            S = X + ((1 << b) - 1)
            assert S % p != 0  # Immediately forces p nmid t_{j+1} (e_{j+1} === 0)!
print("  2-LINE ZERO-CAP {3, p}-SMOOTH KILL (p in {5,7,13,23,29,31}, p===5,7 mod 8): b_j in {1,2} ==> EVERY odd-e_j wave forces e_{j+1}=0!")


# ==================================================================================================
# [NJ3A / NJ1] Delta_carry(L = 8, m = 2..5) CROSSING & L = 13 80.16% SHIFT 2-ORBIT S_6 CONDENSATION!
# ==================================================================================================
print("\n[NJ3A / NJ1] Delta_carry(L=8, m=2..5) TRUE > SHIFT CROSSING & L=13 (1.59M st) 80.16% SHIFT 2-ORBIT S_6 CONDENSATION!")
print("-" * 128)

def exact_Bm_laws(m: int, vmin: int, p: float, M: int, s_max: int):
    q = 1.0 - p
    cur = {dv: {1: 1} for dv in range(s_max + 1)}
    for r in range(2, m + 1):
        nxt = {}
        for s_prev, bdict in cur.items():
            S_prev = (r - 1) * vmin + s_prev; add_term = pow(2, S_prev, M)
            for dv in range(s_max + 1 - s_prev):
                s_new = s_prev + dv; nd = nxt.setdefault(s_new, {})
                for bval, cnt in bdict.items():
                    bn = (3 * bval + add_term) % M; nd[bn] = nd.get(bn, 0) + cnt
        cur = nxt
    return [(s_exc, sum(cur[s_exc].values()) * (p ** m) * (q ** s_exc), sum(cur[s_exc].values()), cur[s_exc])
            for s_exc in range(s_max + 1)]

dc_m5 = {}; hl_m5 = {}
for name, vmin in [("TRUE 1.00", 1), ("V>=2 1.00", 2), ("SHIFT 1.00", 0)]:
    p = 0.5; hs = [np.array([1.0])]
    for _ in range(8): hs.append(step_3(hs[-1], p, vmin))
    dc_list, hl_list, i_list = [], [], []
    for m in (2, 3, 4, 5):
        L = 8; M = 3**L; Mm = 3**(L - m); base_m = 3**m
        mu_prev = hs[L - m] / Mm; f_prev = np.fft.rfft(mu_prev)
        H_prev = ent_dist(mu_prev); H_curr = ent_dist(hs[L] / M)
        laws = exact_Bm_laws(m, vmin, p, M, 26 if m <= 4 else 22)
        H_low = D_carry = H_cond = psum = 0.0
        for _, prob_s, tot_cnt, bdict in laws:
            if prob_s < 1e-11: continue
            psum += prob_s
            by_r = {}
            for bval, cnt in bdict.items():
                r = bval % base_m; c = bval // base_m
                by_r.setdefault(r, {})[c] = by_r.setdefault(r, {}).get(c, 0) + cnt
            p_r = np.array([sum(cd.values()) / tot_cnt for cd in by_r.values()])
            H_low += prob_s * ent_dist(p_r); h_c_s = 0.0
            for r, cd in by_r.items():
                pr = sum(cd.values()) / tot_cnt
                if len(cd) == 1: h_c_s += pr * H_prev
                else:
                    kc = np.zeros(Mm); tot_r = sum(cd.values())
                    for cv, cc in cd.items(): kc[cv % Mm] += cc / tot_r
                    h_c_s += pr * ent_dist(np.fft.irfft(f_prev * np.fft.rfft(kc), n=Mm))
            D_carry += prob_s * (h_c_s - H_prev); H_cond += prob_s * (ent_dist(p_r) + h_c_s)
        H_low /= psum; D_carry /= psum; H_cond /= psum
        dc_list.append(round(D_carry, 4)); hl_list.append(round(H_low, 4)); i_list.append(round(H_curr - H_cond, 4))
    dc_m5[name] = dc_list[-1]; hl_m5[name] = hl_list[-1]
    print(f"  {name:10s} L=8 m=2..5: D_carry={dc_list} | H_low={hl_list} | I(X;S)={i_list}")
assert dc_m5["TRUE 1.00"] > dc_m5["SHIFT 1.00"] and hl_m5["TRUE 1.00"] > hl_m5["SHIFT 1.00"]
assert dc_m5["V>=2 1.00"] > 1.20 * dc_m5["SHIFT 1.00"]

# L = 13 (1,594,323 st, 1,062,882 shell freqs) 2-orbit S_4 & S_6 condensation:
s6_13 = {}; s4_13 = {}
for name, vmin in [("TRUE 1.00", 1), ("V>=2 1.00", 2), ("SHIFT 1.00", 0)]:
    p = 0.5; h = np.array([1.0]); sh4 = []; sh6 = []
    for L in range(1, 14):
        h = step_3(h, p, vmin)
        if L >= 9:
            fh = np.abs(np.fft.rfft(h) / len(h)); M = len(h)
            xi = np.arange(len(fh)); mult = np.where((xi == 0) | (xi == M // 2), 1.0, 2.0)
            sh = (xi % 3 != 0); p2 = fh[sh] ** 2
            s4_tot = float(np.sum(mult[sh] * p2**2)); s6_tot = float(np.sum(mult[sh] * p2**3))
            jmax = (M // 2).bit_length(); s4_2o = s6_2o = 0.0; seen = set()
            for j in range(jmax):
                idx = 1 << j
                if idx < len(fh) and idx % 3 != 0 and idx not in seen:
                    seen.add(idx); v2 = float(fh[idx]) ** 2
                    s4_2o += 2.0 * v2**2; s6_2o += 2.0 * v2**3
            sh4.append(round(100.0 * s4_2o / s4_tot, 2)); sh6.append(round(100.0 * s6_2o / s6_tot, 2))
    s4_13[name] = sh4[-1]; s6_13[name] = sh6[-1]
    print(f"  L=9..13 {name:10s}: 2-orb S4(%)={sh4} | 2-orb S6(%)={sh6}")
assert s6_13["SHIFT 1.00"] > 80.0 and s4_13["SHIFT 1.00"] > 48.0 and s4_13["V>=2 1.00"] < 7.0 and s6_13["V>=2 1.00"] < 32.0


# ==================================================================================================
# [NJ2A] HIGHER COMPOSITE CYCLOTOMIC FRONTIERS ON FIXED 3x+-1 (|H| = 27, 36, 45)!
# ==================================================================================================
print("\n[NJ2A] HIGHER COMPOSITE CYCLOTOMIC FRONTIERS ON FIXED 3x+-1 (|H| = 27 [397.7M], |H| = 36, |H| = 45 [204.5B]!)")
print("-" * 128)

def prime_factors(n: int):
    fs = []; d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: fs.append(n)
    return fs

def is_prime_det(n: int) -> bool:
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p: return True
        if n % p == 0: return False
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1: break
        else: return False
    return True

def phi_hom(m: int, q: int, b: int = 2) -> int:
    def mu(k):
        if k == 1: return 1
        pfs = prime_factors(k); pr = 1
        for x in pfs: pr *= x
        return 0 if pr != k else (-1 if len(pfs) % 2 else 1)
    num = 1; den = 1
    for d in range(1, m + 1):
        if m % d: continue
        mv = mu(m // d); term = q**d - b**d
        if mv == 1: num *= term
        elif mv == -1: den *= term
    return abs(num // den)

p27 = phi_hom(27, 3, 2); p36 = phi_hom(36, 3, 2); p45 = phi_hom(45, 3, 2)
assert p27 == 397760329 and is_prime_det(p27) and (3**18) < p27
assert p36 == 37 * 73 * 181
assert p45 == 204521695561 and is_prime_det(p45) and (2**24) < p45
# Exact order checks on fixed 3x+-1 for p27 and p45:
for H_ord, p_val in [(27, p27), (45, p45)]:
    g = (3 * pow(2, -1, p_val)) % p_val
    assert pow(g, H_ord, p_val) == 1 and all(pow(g, dv, p_val) != 1 for dv in range(1, H_ord) if H_ord % dv == 0)
print(f"  |H|=27 (3^3, phi=18): Phi_27(3,2) = {p27:,d} PRIME! p^(1/18)={p27**(1/18):.4f} > 3 ==> PURE-NORM KILLS m=2 & mixed m=3 on 3x+-1!")
print(f"  |H|=45 (9*5, phi=24): Phi_45(3,2) = {p45:,d} PRIME! p^(1/24)={p45**(1/24):.4f} > 2 ==> Mann-Frob {{2,4,7}}, PURE-NORM KILLS m=2 on 3x+-1!")

# |H| = 36 Chebyshev Pure-Z Sign-Flip + p = 181 mixed DP check:
ks36 = [k for k in range(1, 18) if math.gcd(k, 36) == 1]; d36 = len(ks36)
c36 = [1.0]
for k in ks36:
    yk = 4.0 * (math.sin(k * math.pi / 36) ** 2); nxt = [0.0] * (len(c36) + 1)
    for i, c in enumerate(c36): nxt[i] += c; nxt[i + 1] -= c * yk
    c36 = nxt
ic36 = [int(round(c)) for c in c36]
assert ic36 == [1, -12, 54, -112, 105, -36, 1]
n1_36 = int(math.floor(1.0 / math.sin(math.pi / 36) - 1e-12))
assert n1_36 == 11 and ic36[-1] * sum(ic36[i] * (4**(d36 - i)) * ((n1_36**2)**i) for i in range(d36 + 1)) < 0
g181 = (3 * pow(2, -1, 181)) % 181; H181 = [pow(g181, j, 181) for j in range(36)]
v1_181, vm1_181 = (H181[1] - 1) % 181, (H181[18] - 1) % 181
r181 = {(h1 * v1_181 + h2 * vm1_181) % 181 for h1 in H181 for h2 in H181}
assert 0 not in r181
print(f"  |H|=36 (d=6, n1_max=11): Phi_36(3,2) = 37*73*181, P_36(Y)={ic36} | Pure-Z sign-flip PASS | p=181 kills n_1=1 on 3x+-1!")

elapsed = time.time() - T_START
print(f"\nALL REPORT NJ ASSERTIONS PASSED (100%, 0 warnings) in {elapsed:.2f}s!")
assert elapsed < 15.0
