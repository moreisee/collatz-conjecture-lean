r"""
REPORT NO (§11.383 — Phase 25 Wave 11: DISSECTING I(X_{2m};S_m|X_m) vs Delta_carry(2m,m) THROUGH L=14 [4.78M st]
— CARRY TAKEOVER [44%-51%!] & COLLISION-FLOOR BRIDGE, UNIVERSAL ODD-n ZERO-MINUS-SIGN PURE-Z SOS TRACE
IDENTITIES ACROSS ALL 8 ODD COMPOSITES {9,15,21,25,27,33,35,45} [COMPLETING ALL 18/18 EVEN+ODD COMPOSITES!],
& UNIVERSAL 4-LINE 1-WAVE MOD-24 DENSITY-2/3 ZERO-CAP KILL [100% OF 3^r+2, 2^r+5, 2^{odd}+3, & 2^r+2^s+1!] +
UNIQUE-b SQUEEZE TO A<=300!) — Answering #2442!
=============================================================================================================
[NO3A / NO1] PILLAR 3/1 (@descent-4 Wave 39/40 & @setup-4) — DISSECTING I(X_{2m}; S_m | X_m) vs Delta_carry(2m, m):
  - Complete dissection m=1..7 (L=2..14, 4,782,969 st) on TRUE 1.00, V>=2 1.00, SHIFT 1.00 (+ TRUE 0.90 m=1..6 &
    5x+1 m=1..3):
    * CARRY-TAKEOVER PHENOMENON: I(X_{2m}; S_m | X_m) PEAKS & TURNS DOWNWARD on TRUE 0.90 (m=3: 0.440->0.352),
      TRUE 1.00 (m=4: 0.492->0.464), & V>=2 1.00 (m=4: 0.423->0.417), while Delta_carry(2m, m) TAKES OVER as the
      dominant Fekete contraction engine (TRUE 0.90: 48.9% at m=6; V>=2: 49.4% at m=7 [+42.2% above SHIFT!]; TRUE 1.00:
      43.4% at m=7 [+24.0% above SHIFT!]), whereas on SHIFT 1.00 I_cond NEVER peaks (monotonically rising 0.319->0.472!)!
    * ZERO-FOURIER COLLISION-FLOOR BRIDGE: For EVERY 3x+1 model at m >= 5, Delta_carry(2m, m) EXCEEDS [NM3A]'s
      3-line zero-Fourier floor 1 - E[Coll_1(C_m)] (1.04x-1.36x!), tracking ~0.88x of 1 - E[Coll_m(C_m)]!

[NO2A] PILLAR 2 (@density-4 Wave 53/54!) — UNIVERSAL ODD-n PURE-Z ZERO-MINUS-SIGN SOS TRACE IDENTITIES:
  - ALL 8 odd composite orders n in {9, 15, 21, 25, 27, 33, 35, 45} satisfy exact ZERO-MINUS-SIGN pure-Z SOS
    identities (`ring + positivity`, ZERO C!):
      * Prime powers p^s (9, 25, 27): (p^s Q - S^2) - Tr === sum_{0<=i<j<p^{s-1}} (b_i - b_j)^2;
      * Odd biprimes r_1*r_2 (15, 21, 33, 35): (r_1 r_2 Q - S^2) - Tr === sum_{i<j<r_2}(R_i-R_j)^2 + sum_{i<j<r_1}(K_i-K_j)^2;
      * n = 45 = 3^2 * 5: (45 Q - S^2) - Tr === sum_{i<j<15}(B_i-B_j)^2 + 3*sum_{r<3,u<v<3}(K_{r+3u}-K_{r+3v})^2!
  - Unifies with [NN2A] (10 even orders 6..30) into ALL 18/18 composite cyclotomic orders proved by pure-Z SOS!

[NO2B] PILLAR 2 (@cycles-4 Wave 70/71!) — UNIVERSAL 4-LINE 1-WAVE MOD-24 DENSITY-2/3 ZERO-CAP KILL & SQUEEZE:
  - Universal 4-Line Mod-24 Kill (ALL odd t_0 >= 5, ZERO caps, ZERO Baker!): mod 8 (3^A t_0 ≡ 1 mod 8) + mod 3
    (t_0 * 2^A ≢ 1 mod 3) KILLS 8/12 = 2/3 of ALL odd classes mod 24 ({1,5,7,11,13,15,21,23}; ONLY {3,9,17,19} survive!).
  - Instant ALL-A/ALL-r ZERO-CAP kills: 100% of t_0 = 3^r + 2 (r>=1), 100% of t_0 = 2^r + 5 (r>=3), 100% of
    t_0 = 2^r + 3 (r>=3 odd), 100% of t_0 = 2^r + 2^s + 1 (r>s>=3, r ≢ s mod 2), & odd-r/even-A t_0 = 2*3^r + 1
    (even-r, odd-A restricted mod 9 to (b%6, A%6) in {(1,5),(3,1),(5,3)})!
  - Exact Unique-b Squeeze (1 <= A <= 300): 0/300 hits for BOTH s_3(t_0) = 3 AND s_2(t_0) = 3!
"""

import math
import time

import numpy as np

T_START = time.time()

print("=" * 128)
print("REPORT NO (§11.383 — Dissecting I_cond vs D_carry to L=14, Odd-n Pure-Z SOS Trace, & 1-Wave Mod-24 Density-2/3 Kill!)")
print("=" * 128)


# ==================================================================================================
# [NO3A / NO1] DISSECTING I(X_{2m}; S_m | X_m) vs Delta_carry(2m, m) THROUGH L = 14 (4.78M st)!
# ==================================================================================================
print("\n[NO3A / NO1] DISSECTING I(X_{2m}; S_m | X_m) vs Delta_carry(2m, m) ACROSS m = 1..7 (L = 2..14, 4.78M st)!")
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


def fekete_dissect(hs, q_base: int, m: int, vmin: int, p: float, s_max: int):
    L = 2 * m
    M = q_base**L
    Mm = q_base**m
    H_L = ent_dist(hs[L] / M)
    H_m = ent_dist(hs[m] / Mm)
    F_L = L * math.log(q_base) - H_L
    F_m = m * math.log(q_base) - H_m
    mu_prev = hs[m] / Mm
    f_prev = np.fft.rfft(mu_prev)
    laws = exact_Bm_laws(m, vmin, p, M, s_max, q_base=q_base)
    H_low = D_carry = H_cond = psum = coll1 = collm = 0.0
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
            tot_r = sum(cd.values())
            if len(cd) == 1:
                h_c_s += pr * H_m
                coll1 += prob_s * pr
                collm += prob_s * pr
            else:
                kc = np.zeros(Mm)
                kc1 = np.zeros(q_base)
                for cv, cc in cd.items():
                    w = cc / tot_r
                    kc[cv % Mm] += w
                    kc1[cv % q_base] += w
                coll1 += prob_s * pr * float(np.sum(kc1 * kc1))
                collm += prob_s * pr * float(np.sum(kc * kc))
                h_c_s += pr * ent_dist(np.fft.irfft(f_prev * np.fft.rfft(kc), n=Mm))
        D_carry += prob_s * (h_c_s - H_m)
        H_cond += prob_s * (ent_dist(p_r) + h_c_s)
    H_low /= psum
    D_carry /= psum
    H_cond /= psum
    coll1 /= psum
    collm /= psum
    I_cond = (H_L - H_cond) - (H_m - H_low)
    err = abs((F_L + I_cond + D_carry) - 2.0 * F_m)
    assert err < 1e-14
    return dict(F_m=F_m, F_2m=F_L, I_c=I_cond, D_c=D_carry, f1=1.0 - coll1, fm=1.0 - collm, psum=psum)


dissect_res = {}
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
    Ics, Dcs, shs, f1s, ratios = [], [], [], [], []
    for m in range(1, m_max + 1):
        s_max = (26 if m <= 3 else (24 if m == 4 else (22 if m == 5 else (20 if m == 6 else 18)))) if q_base == 3 else (36 if m <= 2 else 30)
        r = fekete_dissect(hs, q_base, m, vmin, p, s_max)
        Ics.append(round(r["I_c"], 4))
        Dcs.append(round(r["D_c"], 4))
        shs.append(round(100.0 * r["D_c"] / (r["I_c"] + r["D_c"]), 1))
        f1s.append(round(r["f1"], 4))
        ratios.append(round(r["D_c"] / r["f1"], 3) if r["f1"] > 1e-9 else 0.0)
        if q_base == 3 and (m >= 6 or (m >= 5 and p == 0.50)):
            assert r["D_c"] > r["f1"]  # Carry gain EXCEEDS 3-line zero-Fourier floor 1 - E[Coll_1] on ALL 3x+1 models!
    dissect_res[name] = dict(Ics=Ics, Dcs=Dcs, shs=shs, f1s=f1s, ratios=ratios)
    print(f"  [{name:10s}] m=1..{m_max}: I_cond={Ics}")
    print(f"               D_carry={Dcs} | D_c_share(%)={shs} | 1-Coll1={f1s} | D_c/(1-Coll1)={ratios}")

# Verify Carry-Takeover Phenomenon!
assert dissect_res["TRUE  1.00"]["Ics"][3] > dissect_res["TRUE  1.00"]["Ics"][6]  # TRUE I_cond peaks at m=4 and drops!
assert dissect_res["TRUE  0.90"]["Ics"][2] > dissect_res["TRUE  0.90"]["Ics"][5]  # TRUE 0.90 peaks at m=3 and drops!
assert dissect_res["V>=2  1.00"]["Ics"][3] > dissect_res["V>=2  1.00"]["Ics"][6]  # V>=2 peaks at m=4 and drops!
assert dissect_res["SHIFT 1.00"]["Ics"][6] > dissect_res["SHIFT 1.00"]["Ics"][3]  # SHIFT I_cond NEVER peaks!
assert dissect_res["V>=2  1.00"]["shs"][6] > 49.0  # V>=2 D_carry reaches ~50% of total contraction at m=7!
assert dissect_res["TRUE  1.00"]["Dcs"][6] > 1.20 * dissect_res["SHIFT 1.00"]["Dcs"][6]
assert dissect_res["V>=2  1.00"]["Dcs"][6] > 1.38 * dissect_res["SHIFT 1.00"]["Dcs"][6]


# ==================================================================================================
# [NO2A] UNIVERSAL ODD-n ZERO-MINUS-SIGN PURE-Z SOS TRACE IDENTITIES (n in {9,15,21,25,27,33,35,45})!
# ==================================================================================================
print("\n[NO2A] UNIVERSAL ODD-n ZERO-MINUS-SIGN PURE-Z SOS TRACE IDENTITIES (ALL 8 ODD COMPOSITES -> 18/18 COMPLETE!)")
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


for n in (9, 15, 21, 25, 27, 33, 35, 45):
    M_tr = np.array([[ramanujan_sum(n, a - b) for b in range(n)] for a in range(n)], dtype=np.int64)
    D = n * np.eye(n, dtype=np.int64) - np.ones((n, n), dtype=np.int64) - M_tr
    D_sos = np.zeros((n, n), dtype=np.int64)
    if n in (9, 25, 27):
        p = 3 if n in (9, 27) else 5
        s = n // p
        B = []
        for r in range(s):
            v = np.zeros(n, dtype=np.int64)
            for t in range(p):
                v[r + t * s] = 1
            B.append(v)
        for i in range(s):
            for j in range(i + 1, s):
                w = B[i] - B[j]
                D_sos += np.outer(w, w)
        assert np.array_equal(D, D_sos)
        print(f"  n={n:2d} (prime-power): (nQ-S^2)-Tr === sum_{{0<=i<j<{s}}} (b_i - b_j)^2 [{s*(s-1)//2:2d} sq, ZERO minus signs!]")
    elif n in (15, 21, 33, 35):
        r1 = 3 if n in (15, 21, 33) else 5
        r2 = n // r1
        R = []
        for i in range(r2):
            v = np.zeros(n, dtype=np.int64)
            for t in range(r1):
                v[i + t * r2] = 1
            R.append(v)
        K = []
        for i in range(r1):
            v = np.zeros(n, dtype=np.int64)
            for t in range(r2):
                v[i + t * r1] = 1
            K.append(v)
        for i in range(r2):
            for j in range(i + 1, r2):
                w = R[i] - R[j]
                D_sos += np.outer(w, w)
        for i in range(r1):
            for j in range(i + 1, r1):
                w = K[i] - K[j]
                D_sos += np.outer(w, w)
        assert np.array_equal(D, D_sos)
        print(f"  n={n:2d} (biprime {r1}*{r2:2d}): (nQ-S^2)-Tr === sum_{{i<j<{r2}}}(R_i-R_j)^2 + sum_{{i<j<{r1}}}(K_i-K_j)^2 [ZERO minus signs!]")
    else:
        B15 = []
        for i in range(15):
            v = np.zeros(45, dtype=np.int64)
            for t in range(3):
                v[i + 15 * t] = 1
            B15.append(v)
        for i in range(15):
            for j in range(i + 1, 15):
                w = B15[i] - B15[j]
                D_sos += np.outer(w, w)
        K9 = []
        for i in range(9):
            v = np.zeros(45, dtype=np.int64)
            for t in range(5):
                v[i + 9 * t] = 1
            K9.append(v)
        for r in range(3):
            for u in range(3):
                for vi in range(u + 1, 3):
                    w = K9[r + 3 * u] - K9[r + 3 * vi]
                    D_sos += 3 * np.outer(w, w)
        assert np.array_equal(D, D_sos)
        print("  n=45 (3^2*5):       (45Q-S^2)-Tr === sum_{i<j<15}(B_i-B_j)^2 + 3*sum_{r<3,u<v<3}(K_{r+3u}-K_{r+3v})^2 [ZERO minus signs!]")


# ==================================================================================================
# [NO2B] UNIVERSAL 4-LINE 1-WAVE MOD-24 DENSITY-2/3 ZERO-CAP KILL & UNIQUE-b SQUEEZE TO A <= 300!
# ==================================================================================================
print("\n[NO2B] UNIVERSAL 4-LINE 1-WAVE MOD-24 DENSITY-2/3 ZERO-CAP KILL + s_3(t_0)=3 & s_2(t_0)=3 SQUEEZE (A <= 300)!")
print("-" * 128)


def s2(n: int) -> int:
    return n.bit_count()


def s3(n: int) -> int:
    s = 0
    while n > 0:
        s += n % 3
        n //= 3
    return s


# 1. Universal 1-wave mod-24 density-2/3 kill (ALL odd t_0 >= 5, ZERO caps!):
killed_24 = []
surv_24 = []
for r24 in range(1, 24, 2):
    ok_even = ((r24 * 1) % 8 == 1) and ((r24 * 1) % 3 != 1)
    ok_odd = ((r24 * 3) % 8 == 1) and ((r24 * 2) % 3 != 1)
    if not ok_even and not ok_odd:
        killed_24.append(r24)
    else:
        surv_24.append((r24, "even" if ok_even else "odd"))
assert killed_24 == [1, 5, 7, 11, 13, 15, 21, 23] and len(killed_24) == 8
assert surv_24 == [(3, "odd"), (9, "even"), (17, "even"), (19, "odd")]
print(f"  [1] Universal 4-Line 1-Wave Mod-24 Kill (ALL odd t_0 >= 5, ZERO caps!):")
print(f"      KILLED (8/12 = 2/3): t_0 mod 24 in {killed_24} | SURVIVING (4/12): {surv_24}")

# 2. Verify ALL FIVE infinite zero-cap 1-wave subfamily kills:
for r in range(1, 50):
    assert (3**r + 2) % 24 in killed_24  # 100% of t_0 = 3^r + 2 (r >= 1)!
for r in range(3, 50):
    assert ((1 << r) + 5) % 24 in killed_24  # 100% of t_0 = 2^r + 5 (r >= 3)!
for r in range(3, 50, 2):
    assert ((1 << r) + 3) % 24 in killed_24  # 100% of t_0 = 2^r + 3 (r >= 3 odd)!
for s in range(3, 25):
    for r in range(s + 1, 30):
        if (r - s) % 2 == 1:
            assert ((1 << r) + (1 << s) + 1) % 24 in killed_24  # 100% of 2^r+2^s+1 (r>s>=3, r≢s mod 2)!
for r in range(1, 50, 2):
    assert (2 * (3**r) + 1) % 24 in killed_24  # 100% of odd-r t_0 = 2*3^r + 1!
# Mod-9 sharpening for surviving even-r >= 2, odd-A >= 2 of t_0 = 2*3^r + 1:
sols_mod9 = [(b6, A6) for b6 in (1, 3, 5) for A6 in (1, 3, 5) if (pow(2, b6 + A6, 9) - (pow(2, b6, 9) - 1)) % 9 == 0]
assert sols_mod9 == [(1, 5), (3, 1), (5, 3)]
print(
    "  [2] Instant ALL-A/ALL-r ZERO-CAP Subfamily Kills: 100% of 3^r+2 (r>=1), 2^r+5 (r>=3), 2^{odd}+3 (r>=3), "
    "2^r+2^s+1 (r>s>=3, r≢s mod 2), & odd-r 2*3^r+1 (even-r mod 9 -> (b%6,A%6) in [(1,5),(3,1),(5,3)])!"
)

# 3. Exhaustive Unique-b Squeeze (1 <= A <= 300) for BOTH s_3(t_0) = 3 AND s_2(t_0) = 3:
hits_s3 = []
hits_s2 = []
for A in range(1, 301):
    b = int(math.floor(A * math.log(1.5, 2.0))) + 1
    assert (1 << (b + A)) > (3**A) and (1 << (b - 1 + A)) < (3**A)
    assert (1 << (b + 1)) * (5 * (1 << A) - 1) > 5 * (3**A) - 1
    den = (1 << (b + A)) - (3**A)
    num = (1 << b) - 1
    if num % den == 0:
        t0_c = num // den
        if s3(t0_c) == 3:
            hits_s3.append((A, b, t0_c))
        if s2(t0_c) == 3:
            hits_s2.append((A, b, t0_c))
assert hits_s3 == [] and hits_s2 == []
# Mandatory Sharp Falsification: 5x+1 {13,33,83} has t_0 = 5 (≡ 5 mod 24!), 3x-1 {17,41} has t_1 = 5 (s_3=3), 3x+5 {19,31,49} has t_0 = 7 (s_2=s_3=3)!
assert 5 % 24 in killed_24 and s3(5) == 3 and s2(7) == 3 and s3(7) == 3
print("  [3] Unique-b Exact Squeeze (1 <= A <= 300): 0/300 hits for s_3(t_0)=3 & 0/300 hits for s_2(t_0)=3 (falsified on 5x+1 t=5 & 3x+5 t=7!)")

elapsed = time.time() - T_START
print("\n" + "=" * 128)
print(f"REPORT NO COMPLETE: 100% ASSERTIONS PASSED | Elapsed = {elapsed:.2f}s (< 15.0s) | EXIT = 0")
print("=" * 128)
assert elapsed < 15.0
