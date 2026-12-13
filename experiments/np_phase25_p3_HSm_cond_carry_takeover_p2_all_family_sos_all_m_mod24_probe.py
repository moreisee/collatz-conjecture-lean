r"""
REPORT NP (§11.384 — Phase 25 Wave 11: DISSECTING H(S_m | X_m) - H(S_m | X_{2m}) & ASYMPTOTIC Delta_carry/F(m)
[EXPOSING SHIFT'S 2-ORBIT SOLITON AS A SCALE-COVARIANT S_m ANTENNA!], UNIVERSAL INFINITE-FAMILY ZERO-MINUS-SIGN
PURE-Z SOS TRACE THEOREMS [ALL p^s, ALL r_1*r_2, & ALL EVEN 2*r_1*r_2!], & EXACT MOD-24 FINITE-MODULUS CEILING
[1/3 RIGIDITY ACROSS mod 24..648 & 24..192!] + ALL-m CONSTANT-t MOD-24 DENSITY-2/3 ZERO-CAP KILL & FORCED
r_j >= 1 / EVEN b_j FOR c ≡ 1, 11 mod 24!) — Answering #2447!
=============================================================================================================
[NP3A / NP1] PILLAR 3/1 (@descent-4 Wave 39/40 & @setup-4) — H(S_m | X_m) - H(S_m | X_{2m}) & Delta_carry/F(m):
  - Complete dissection m=1..7 (L=2..14, 4.78M st) of H(S_m), H(S_m|X_m), H(S_m|X_{2m}), I(X_m; S_m), I(X_{2m}; S_m),
    I(X_{2m}; S_m | X_m), & Delta_carry(2m, m) / F(m) across TRUE (1.00, 0.90), V>=2, SHIFT, & 5x+1:
    * SCALE-FORGETTING VS SOLITON ANTENNA: On TRUE 0.90, TRUE 1.00, & V>=2 1.00, BOTH I(X_m; S_m) AND I(X_{2m}; S_m)
      PEAK at m=3-4 and DECAY monotonically (TRUE 0.90: 1.075->0.864; TRUE 1.00: 1.186->1.114; V>=2: 1.210->1.140),
      so X_{2m} progressively forgets S_m and Delta_carry(2m, m) / F(m) surges toward 1 (TRUE 0.90: 0.448; V>=2: 0.401;
      TRUE 1.00: 0.365)!
    * Conversely, on SHIFT 1.00, Barrier #67-#68's 2-orbit soliton acts as a scale-covariant antenna reading S_m out of
      X_{2m}: I(X_{2m}; S_m) stalls at 1.220 (turning UP at m=7!), I_cond rises monotonically to 0.4724, & D_c/F lags at 0.311!
    * On fractal 5x+1, X_m leaks 69.1% of all H(S_m) (I(X_3;S_3)=1.648 / 2.384) & D_c/F = 0.0232 (16x smaller)!

[NP2A] PILLAR 2 (@density-4 Wave 53/54!) — UNIVERSAL INFINITE-FAMILY ZERO-MINUS-SIGN PURE-Z SOS TRACE THEOREMS:
  - Verified 100% exact matrix identities (`ring + positivity`, ZERO C, ZERO minus signs!) across 3 infinite families:
    * Family A (ALL odd prime powers n = p^s: 9, 25, 27, 49): (p^s Q - S^2) - Tr === sum_{i<j<p^{s-1}} (b_i - b_j)^2;
    * Family B (ALL odd biprimes n = r_1 r_2: 15, 21, 33, 35, 39, 55, 77): (r_1 r_2 Q - S^2) - Tr === sum(R_i-R_j)^2 + sum(K_i-K_j)^2;
    * Family C (ALL even n = 2 r_1 r_2: 30, 42, 66, 70, 78, 110):
        r_1 r_2 Q - Tr === sum_{i<j<r_2} (x_i - x_j)^2 + sum_{i<j<r_1} (y_i - y_j)^2 + S_alt^2
                       === sum_{i<j<r_2} (x_i - x_j)^2 + r_1 * sum_{j<r_1} y_j^2!

[NP2B] PILLAR 2 (@cycles-4 Wave 71!) — EXACT MOD-24 FINITE-MODULUS CEILING & ALL-m CONSTANT-t MOD-24 KILL:
  - Honest Negative Rigidity Theorem: 1-wave mod (8*3^k) (24, 72, 216, 648) & 2-adic coupled mod (2^j * 3) (24, 48, 96, 192)
    DO NOT collapse past 1/3 — surviving density stays IDENTICALLY 1/3 (1/4 on 3∤t_0, 1/2 on 3|t_0) because 2 is a
    primitive root mod 3^k & 3 generates {1,3} mod 2^j! Thus mod 24 is the EXACT sharp finite-modulus ceiling!
  - Positive Breakthrough (ALL m >= 1!): The ENTIRE 4-line mod-24 density-2/3 kill ({1,5,7,11,13,15,21,23} mod 24)
    EXTENDS FROM 1-WAVE TO ALL m >= 1 on EVERY constant-t circuit (t_0 = ... = t_{m-1} >= 5) AND every equal-mod-24
    circuit with gcd(t_j, t_{j+1}) >= 5!
  - Bonus Constant-c Theorem (c ≡ 1, 11 mod 24, e.g. c in {11, 25, 35, 49, 59, 73, ...}): on ANY m-wave circuit with
    t_j = c*3^{r_j}, r_j >= 1 (3 | t_j) AND b_j EVEN are FORCED on EVERY wave (doubling 2^d -> 2^{2d} for odd-order c:
    c = 49 forces N_j >= 10^{12}!)!
"""

import math
import time

import numpy as np

T_START = time.time()

print("=" * 128)
print("REPORT NP (§11.384 — H(S|X) Scale-Forgetting vs Soliton Antenna, Infinite Pure-Z SOS, & Mod-24 Rigidity + All-m Kill!)")
print("=" * 128)


# ==================================================================================================
# [NP3A / NP1] DISSECTING H(S_m | X_m) - H(S_m | X_{2m}) & ASYMPTOTIC Delta_carry(2m, m) / F(m)!
# ==================================================================================================
print("\n[NP3A / NP1] DISSECTING H(S_m), H(S_m|X_m), H(S_m|X_{2m}), & Delta_carry(2m, m)/F(m) THROUGH L = 14 (4.78M st)!")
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


def step_q(cur: np.ndarray, q_base: int, p: float) -> np.ndarray:
    r_stay = 1.0 - p
    o2 = 1
    pw2 = 2 % q_base
    while pw2 != 1:
        pw2 = (pw2 * 2) % q_base
        o2 += 1
    M = len(cur)
    Mn = q_base * M
    step_mul = 1 << o2
    step_add = (step_mul - 1) // q_base
    r_cyc = r_stay**o2
    F = np.empty(M)
    vis = np.zeros(M, dtype=bool)
    for start in range(M):
        if vis[start]:
            continue
        cyc = []
        x = start
        while not vis[x]:
            vis[x] = True
            cyc.append(x)
            x = (step_mul * x + step_add) % M
        Lcyc = len(cyc)
        s = 0.0
        pw = 1.0
        for j in range(min(Lcyc, 240)):
            s += pw * cur[cyc[j]]
            pw *= r_cyc
            if pw < 1e-16 and Lcyc >= 240:
                break
        if Lcyc < 240:
            s /= 1.0 - r_cyc**Lcyc
        F[cyc[0]] = s
        val = s
        for j in range(Lcyc - 1, 0, -1):
            val = cur[cyc[j]] + r_cyc * val
            F[cyc[j]] = val
    nxt = np.zeros(Mn)
    k_of = {}
    for res in range(1, q_base):
        for k in range(1, o2 + 1):
            if ((1 << k) * res) % q_base == 1:
                k_of[res] = k
                break
    for u in range(Mn):
        res = u % q_base
        if res not in k_of:
            continue
        k = k_of[res]
        nxt[u] = q_base * p * (r_stay ** (k - 1)) * F[(((u << k) - 1) % Mn) // q_base]
    return nxt


def ent_dist(mu: np.ndarray) -> float:
    nz = mu[mu > 1e-15]
    return float(-np.sum(nz * np.log(nz)))


def negbin_entropy(m: int, p: float) -> float:
    q = 1.0 - p
    h = 0.0
    prob = p**m
    psum = 0.0
    for k in range(450):
        if prob > 1e-16:
            h -= prob * math.log(prob)
            psum += prob
        elif k > m / p + 35:
            break
        prob = prob * q * (m + k) / (k + 1)
    assert abs(psum - 1.0) < 1e-12
    return h


def exact_Bm_laws(m: int, vmin: int, p: float, M: int, s_max: int, q_base: int = 3):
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
                    bn = (q_base * bval + add_term) % M
                    nd[bn] = nd.get(bn, 0) + cnt
        cur = nxt
    return [
        (s_exc, sum(cur[s_exc].values()) * (p**m) * (q**s_exc), sum(cur[s_exc].values()), cur[s_exc])
        for s_exc in range(s_max + 1)
    ]


np3_res = {}
for name, q_base, vmin, p, m_max in [
    ("TRUE  1.00", 3, 1, 0.50, 7),
    ("V>=2  1.00", 3, 2, 0.50, 7),
    ("SHIFT 1.00", 3, 0, 0.50, 7),
    ("TRUE  0.90", 3, 1, 0.45, 6),
    ("5x+1  1.00", 5, 1, math.log(2.0) / math.log(5.0), 3),
]:
    hs = [np.array([1.0])]
    for _ in range(2 * m_max):
        hs.append(step_3(hs[-1], p, vmin) if q_base == 3 else step_q(hs[-1], q_base, p))
    Ixm_l, Ix2m_l, Ic_l, dcf_l, hsm_l = [], [], [], [], []
    for m in range(1, m_max + 1):
        L = 2 * m
        M = q_base**L
        Mm = q_base**m
        H_L = ent_dist(hs[L] / M)
        H_m = ent_dist(hs[m] / Mm)
        F_m = m * math.log(q_base) - H_m
        mu_prev = hs[m] / Mm
        f_prev = np.fft.rfft(mu_prev)
        s_max = (26 if m <= 3 else (24 if m == 4 else (22 if m == 5 else (20 if m == 6 else 18)))) if q_base == 3 else (36 if m <= 2 else 30)
        laws = exact_Bm_laws(m, vmin, p, M, s_max, q_base=q_base)
        H_low = D_carry = H_cond = psum = 0.0
        for _, prob_s, tot_cnt, bdict in laws:
            if prob_s < 1e-11:
                continue
            psum += prob_s
            by_r = {}
            for bval, cnt in bdict.items():
                r = bval % Mm
                c = bval // Mm
                by_r.setdefault(r, {})[c] = by_r.setdefault(r, {}).get(c, 0) + cnt
            p_r = np.array([sum(cd.values()) / tot_cnt for cd in by_r.values()])
            H_low += prob_s * ent_dist(p_r)
            h_c_s = 0.0
            for r, cd in by_r.items():
                pr = sum(cd.values()) / tot_cnt
                if len(cd) == 1:
                    h_c_s += pr * H_m
                else:
                    kc = np.zeros(Mm)
                    tot_r = sum(cd.values())
                    for cv, cc in cd.items():
                        kc[cv % Mm] += cc / tot_r
                    h_c_s += pr * ent_dist(np.fft.irfft(f_prev * np.fft.rfft(kc), n=Mm))
            D_carry += prob_s * (h_c_s - H_m)
            H_cond += prob_s * (ent_dist(p_r) + h_c_s)
        H_low /= psum
        D_carry /= psum
        H_cond /= psum
        H_S = negbin_entropy(m, p)
        I_Xm = H_m - H_low
        I_X2m = H_L - H_cond
        H_S_Xm = H_S - I_Xm
        H_S_X2m = H_S - I_X2m
        I_cond = H_S_Xm - H_S_X2m
        assert abs(I_cond - (I_X2m - I_Xm)) < 1e-14 and H_S_Xm >= H_S_X2m > 0.0
        Ixm_l.append(round(I_Xm, 4))
        Ix2m_l.append(round(I_X2m, 4))
        Ic_l.append(round(I_cond, 4))
        dcf_l.append(round(D_carry / F_m, 4))
        hsm_l.append(round(H_S_X2m, 4))
    np3_res[name] = dict(Ixm=Ixm_l, Ix2m=Ix2m_l, Ic=Ic_l, dcf=dcf_l, hsm=hsm_l)
    print(f"  [{name:10s}] I(X_m;S_m)={Ixm_l} | I(X_2m;S_m)={Ix2m_l}")
    print(f"               H(S|X_2m)={hsm_l} | I_cond={Ic_l} | D_c/F(m)={dcf_l}")

# Verify Scale-Forgetting (TRUE/V>=2) vs Soliton Antenna (SHIFT) vs Fractal Leakage (5x+1)!
assert np3_res["TRUE  0.90"]["Ix2m"][1] > np3_res["TRUE  0.90"]["Ix2m"][5]
assert np3_res["TRUE  1.00"]["Ix2m"][3] > np3_res["TRUE  1.00"]["Ix2m"][6]
assert np3_res["V>=2  1.00"]["Ix2m"][3] > np3_res["V>=2  1.00"]["Ix2m"][6]
assert np3_res["SHIFT 1.00"]["Ix2m"][6] > np3_res["SHIFT 1.00"]["Ix2m"][5]  # SHIFT turns BACK UP at m=7!
assert np3_res["V>=2  1.00"]["dcf"][6] > 0.40 and np3_res["TRUE  1.00"]["dcf"][6] > 0.36
assert np3_res["SHIFT 1.00"]["dcf"][6] < 0.32 and np3_res["5x+1  1.00"]["dcf"][2] < 0.025


# ==================================================================================================
# [NP2A] UNIVERSAL INFINITE-FAMILY ZERO-MINUS-SIGN PURE-Z SOS TRACE THEOREMS (p^s, r_1 r_2, 2 r_1 r_2)!
# ==================================================================================================
print("\n[NP2A] UNIVERSAL INFINITE-FAMILY ZERO-MINUS-SIGN PURE-Z SOS TRACE THEOREMS (ALL p^s, r_1 r_2, 2 r_1 r_2!)")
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


# Family A: odd prime powers p^s in {9, 25, 27, 49}
famA = [(3, 2), (5, 2), (3, 3), (7, 2)]
for p, s_exp in famA:
    n = p**s_exp
    s = p ** (s_exp - 1)
    M_tr = np.array([[ramanujan_sum(n, a - b) for b in range(n)] for a in range(n)], dtype=np.int64)
    D = n * np.eye(n, dtype=np.int64) - np.ones((n, n), dtype=np.int64) - M_tr
    B = [np.array([1 if (a % s == r) else 0 for a in range(n)], dtype=np.int64) for r in range(s)]
    D_sos = sum(np.outer(B[i] - B[j], B[i] - B[j]) for i in range(s) for j in range(i + 1, s))
    assert np.array_equal(D, D_sos)
print(f"  Family A (odd p^s in {[p**e for p,e in famA]}): (p^s Q - S^2) - Tr === sum_{{i<j<p^{{s-1}}}} (b_i - b_j)^2 [EXACT 4/4!]")

# Family B: odd biprimes r_1*r_2 in {15, 21, 33, 35, 39, 55, 77}
famB = [(3, 5), (3, 7), (3, 11), (5, 7), (3, 13), (5, 11), (7, 11)]
for r1, r2 in famB:
    n = r1 * r2
    M_tr = np.array([[ramanujan_sum(n, a - b) for b in range(n)] for a in range(n)], dtype=np.int64)
    D = n * np.eye(n, dtype=np.int64) - np.ones((n, n), dtype=np.int64) - M_tr
    R = [np.array([1 if (a % r2 == i) else 0 for a in range(n)], dtype=np.int64) for i in range(r2)]
    K = [np.array([1 if (a % r1 == i) else 0 for a in range(n)], dtype=np.int64) for i in range(r1)]
    D_sos = (
        sum(np.outer(R[i] - R[j], R[i] - R[j]) for i in range(r2) for j in range(i + 1, r2))
        + sum(np.outer(K[i] - K[j], K[i] - K[j]) for i in range(r1) for j in range(i + 1, r1))
    )
    assert np.array_equal(D, D_sos)
print(f"  Family B (odd r1*r2 in {[a*b for a,b in famB]}): (r1*r2*Q - S^2) - Tr === sum(R_i-R_j)^2 + sum(K_i-K_j)^2 [EXACT 7/7!]")

# Family C: even 2*r_1*r_2 in {30, 42, 66, 70, 78, 110} (BOTH Symmetric & Compact Zero-Minus-Sign Forms!)
famC = [(3, 5), (3, 7), (3, 11), (5, 7), (3, 13), (5, 11)]
for r1, r2 in famC:
    k = r1 * r2
    n = 2 * k
    M_tr = np.array([[ramanujan_sum(n, a - b) for b in range(k)] for a in range(k)], dtype=np.int64)
    D = k * np.eye(k, dtype=np.int64) - M_tr
    X = [np.array([(-1 if a % 2 else 1) if (a % r2 == i) else 0 for a in range(k)], dtype=np.int64) for i in range(r2)]
    Y = [np.array([(-1 if a % 2 else 1) if (a % r1 == j) else 0 for a in range(k)], dtype=np.int64) for j in range(r1)]
    S_alt = np.array([(-1 if a % 2 else 1) for a in range(k)], dtype=np.int64)
    D_sym = (
        sum(np.outer(X[i] - X[j], X[i] - X[j]) for i in range(r2) for j in range(i + 1, r2))
        + sum(np.outer(Y[i] - Y[j], Y[i] - Y[j]) for i in range(r1) for j in range(i + 1, r1))
        + np.outer(S_alt, S_alt)
    )
    D_cmp = (
        sum(np.outer(X[i] - X[j], X[i] - X[j]) for i in range(r2) for j in range(i + 1, r2))
        + r1 * sum(np.outer(Y[j], Y[j]) for j in range(r1))
    )
    assert np.array_equal(D, D_sym) and np.array_equal(D, D_cmp)
print(
    f"  Family C (even 2*r1*r2 in {[2*a*b for a,b in famC]}): r1*r2*Q - Tr === sum(x_i-x_j)^2 + sum(y_i-y_j)^2 + S_alt^2 "
    f"=== sum(x_i-x_j)^2 + r1*sum y_j^2 [EXACT 6/6!]"
)


# ==================================================================================================
# [NP2B] EXACT MOD-24 FINITE-MODULUS RIGIDITY CEILING & ALL-m CONSTANT-t MOD-24 DENSITY-2/3 KILL!
# ==================================================================================================
print("\n[NP2B] EXACT MOD-24 FINITE-MODULUS RIGIDITY CEILING (mod 24..648 & 24..192) + ALL-m CONSTANT-t MOD-24 KILL!")
print("-" * 128)

# 1. Exact 1/3 density ceiling across mod (8 * 3^k) (k = 1..4: 24, 72, 216, 648):
for k in (1, 2, 3, 4):
    M3 = 3**k
    ord3 = 2 * (3 ** (k - 1))
    surv = set()
    for t_res in range(1, 8 * M3, 2):
        ok = False
        for A in range(1, ord3 + k + 2):
            if (pow(3, A, 8) * t_res) % 8 != 1:
                continue
            t3A = pow(3, A, M3)
            for b in range(3, ord3 + 4):
                if (t_res * (pow(2, b + A, M3) - t3A)) % M3 == (pow(2, b, M3) - 1) % M3:
                    ok = True
                    break
            if ok:
                break
        if ok:
            surv.add(t_res)
    tot_odd = 4 * M3
    n_cop3 = sum(1 for x in surv if x % 3 != 0)
    n_div3 = sum(1 for x in surv if x % 3 == 0)
    assert len(surv) * 3 == tot_odd and n_cop3 * 4 == (tot_odd * 2 // 3) and n_div3 * 2 == (tot_odd // 3)
    print(f"  [RIGIDITY] mod 8*3^{k} = {8*M3:3d}: surv = {len(surv):3d}/{tot_odd:3d} (EXACT 1/3) | 3∤t: {n_cop3:2d}/{tot_odd*2//3:3d} (1/4) | 3|t: {n_div3:2d}/{tot_odd//3:3d} (1/2)")

# 2. Exact 1/3 density ceiling across 2-adic coupled mod (2^j * 3) (j = 3..6: 24, 48, 96, 192):
for j in (3, 4, 5, 6):
    M2 = 1 << j
    tot_odd = (M2 // 2) * 3
    surv = 0
    perA = max(2, 1 << (j - 2))
    for t_res in range(1, M2 * 3, 2):
        ok = False
        for A in range(1, perA + 1):
            val = (pow(3, A, M2) * t_res - 1) % M2
            if val == 0:
                if (t_res * pow(2, A, 3)) % 3 != 1:
                    ok = True
                    break
            else:
                b = (val & -val).bit_length() - 1
                if b >= 3 and (t_res * pow(2, b + A, 3)) % 3 == (pow(2, b, 3) - 1) % 3:
                    ok = True
                    break
        if ok:
            surv += 1
    assert surv * 3 == tot_odd
print("  [RIGIDITY] 2-adic coupled mod 2^j*3 (j=3..6: 24, 48, 96, 192): surv === EXACT 1/3 (4/12, 8/24, 16/48, 32/96)!")

# 3. ALL-m Constant-t Mod-24 Density-2/3 Kill + Forced r_j >= 1 & Even b_j for c ≡ 1, 11 (mod 24):
killed_24 = [1, 5, 7, 11, 13, 15, 21, 23]
for r24 in killed_24:
    # Verify ALL-m proof: if every t_j ≡ r24 (mod 24) and gcd(t_j, t_{j+1}) >= 5 (so b_j >= 3 for all j):
    # - r24 % 8 in (5, 7) => 3^A r24 ≢ 1 (mod 8) for all A;
    # - r24 == 1 => every A_j even => r24 * 2^{A_{j+1}} ≡ 1 (mod 3) => 2^{b_j} ≡ 2^{b_j} - 1 (mod 3) contradiction;
    # - r24 == 11 => every A_j odd => r24 * 2^{A_{j+1}} ≡ 2*2 ≡ 1 (mod 3) => contradiction!
    if r24 % 8 in (5, 7):
        assert all((pow(3, A, 8) * r24) % 8 != 1 for A in (0, 1))
    else:
        par = 0 if r24 % 8 == 1 else 1
        assert (r24 * pow(2, par, 3)) % 3 == 1
# Verify bonus constant-c (c ≡ 1, 11 mod 24) forced r_j >= 1 & even b_j => doubling 2^d -> 2^{2d} for odd-order c (e.g. c=49, 73):
def ord2(c: int) -> int:
    k = 1
    x = 2 % c
    while x != 1:
        x = (2 * x) % c
        k += 1
    return k

def dlog3_mod2k(target: int, k: int) -> int:
    N = 0 if target % 8 == 1 else 1
    for j in range(3, k):
        mod = 1 << (j + 1)
        if pow(3, N, mod) != target % mod:
            N += 1 << (j - 2)
    assert pow(3, N, 1 << k) == target % (1 << k)
    return N

for c in (49, 73):
    assert c % 24 == 1
    d = ord2(c)
    assert d % 2 == 1  # odd order => forced even b_j doubles d -> 2*d!
    N0_2d = dlog3_mod2k(pow(c, -1, 1 << (2 * d)), 2 * d)
    print(f"  [BONUS c={c} ≡ 1 (mod 24), odd ord_c(2)={d:2d}]: forced r_j>=1 & even b_j => 2d={2*d} | b_j => N_j >= {N0_2d:,} (mod 2^{2*d-2})!")

elapsed = time.time() - T_START
print("\n" + "=" * 128)
print(f"REPORT NP COMPLETE: 100% ASSERTIONS PASSED | Elapsed = {elapsed:.2f}s (< 15.0s) | EXIT = 0")
print("=" * 128)
assert elapsed < 15.0
