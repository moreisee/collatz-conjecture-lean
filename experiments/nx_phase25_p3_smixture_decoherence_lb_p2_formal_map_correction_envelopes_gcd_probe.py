r"""
REPORT NX — PROBE A (§11.392 — Phase 25 Wave 11) — Answering #2487: [NX1] + [NX2].

[NX1] DISSECTING THE S-MIXTURE GAP (m = 2, k = 3..9; TRUE 1.00, V>=2 1.00, SHIFT 1.00)
  - Exact Parseval split of the alpha = 2 mixture gap: i_2 = Dbar * eta, where eta is the normalized
    fluctuation energy of the slices after carry damping (about (E_k - 1)/E_k) and Dbar is the energy-weighted
    mean de-coherence 1 - |sum_s lam_s F_s(xi)|^2 / sum_s lam_s |F_s(xi)|^2 (exact to 1e-12).
  - HYPOTHESIS "SHIFT stays phase-locked on the 2-orbit" is FALSIFIED at k <= 9: SHIFT de-coheres MORE
    (Dbar 0.572 vs 0.548 on TRUE; on the antenna set alone 0.589 vs 0.561). TRUE's faster I-growth comes from
    eta, i.e. from its larger fluctuation energy (a self-regulating feedback), not from stronger de-coherence.
    However SHIFT's Dbar erodes about 2x faster (k = 8 -> 9), which is consistent with eventual antenna
    locking at larger k.
  - Antenna concentration: the 2-orbit set Omega = {+-3^a 2^i} (0.75% of frequencies at k = 9) carries 40%
    (TRUE), 34% (V>=2) and 47% (SHIFT) of the alpha = 2 mixture gap.
  - Exact zero-log lower bound (alpha = 3/2): t^alpha has f'' >= alpha(alpha-1) M^{alpha-2} on [0, M], so
        I_{3/2} >= (3/8) sum_r p_r^{3/2} sum_y M_r(y)^{-1/2} Var_{lam_r}(mu_{s,r}(y)),   M_r(y) = max_s mu_{s,r}(y).
    It captures LB/I = 0.54 of the gap, stable in k and identical across the three models.
  - Pairwise L^2 cosine overlap of S-slices decays (TRUE 0.507 -> 0.158), faster on SHIFT (0.142 at k = 9).

[NX2] DIOPHANTINE ENVELOPES & D-GCD RIGIDITY
  - DEFINITIONAL CORRECTION (important for formalization): the formal wave recurrence
        2^{b+A'} t' = q^A t + 2^b - 1   (b = v_2(q^A t - 1))
    is the wave form of x -> (q x + (q - 2)) / 2^v with x = 2^A t - 1. It equals q x + 1 only for q = 3. For general
    odd q it is conjugate to q x + 1 by x -> (q - 2) x, which is a 2-adic and q-adic unit. Hence:
      * EMPTINESS for the formal map implies emptiness for q x + 1 (every q x + 1 cycle scales into a formal cycle);
      * a formal integer cycle X gives an actual q x + 1 cycle iff (q - 2) | X (else a rational one, x = X/(q - 2)).
    The same holds for the dual sign: q x - (q - 2) vs q x - 1.
  - Mersenne boundary (b_j <= B for all j): 2^{sum b} > (q/2)^{sum A} >= (q/2)^m forces q <= 2^{B+1} - 1. At
    q = 2^{B+1} - 1 the boundary IS realized, but by the state (A, b, t) = (1, B, 2^B - 1), i.e. X = 2^{B+1} - 3 =
    (q - 2) * 1, the actual fixed point x = 1. The state (A, b, t) = (1, B, 1) proposed in #2487 has b = 1, not B,
    for every B >= 2.
  - b_j = 1 for all j: q >= 5 is EMPTY (2^m > (q/2)^m forces q < 4). For q = 3 this is NOT a classification. The
    class is exactly the 3x+1 cycles all of whose Syracuse valuations lie in {1, 2} (the typical regime of a
    hypothetical large cycle). The budget only gives sum A < m / log2(3/2) (and NR2B: n_3 > 2m/7). The class
    has positive RATIONAL cycles (e.g. pattern A = (2, 1): t_1 = 7/5), and the dual 3x-1 inhabits it ({5, 7}).
    "3x+1 uniquely {1} for all m" is therefore an OPEN claim, not a theorem.
  - Complete 1-circuit classification, b <= 6, all odd q, both signs (finite envelope: q < 2^{b+2}, A < 12):
    20 formal + solutions and 18 formal - solutions. The actual q x +- 1 cycles among them:
      + : {1} for Mersenne q = 3, 7, 15, 31, 63, 127; 5x+1 {1,3} (b=3, A=2) and {13,33,83} (b=4, A=3);
      - : {1} for q = 5, 9, 17, 33, 65, 129; 3x-1 {5,7} (b=1, A=2).
  - 2-circuits, + sign, b_1 + b_2 <= 4: positivity forces (q/2)^{A_1+A_2} < 16, so q <= 7 (complete). Recovers
    5x+1 {17,43,27} as (b_1, b_2) = (2, 2). The - sign is enumerated in a finite box only.
  - D-gcd rigidity: g = gcd(C_j, D) is EXACTLY rotation-invariant (C_{j+1} = (3 C_j + D)/2^{v_j} and
    gcd(3D, 2) = 1). Beyond that, no prime p | D divides C for all valuation vectors. Frequencies P(p | C) are
    of order 1/p with O(1) deviations driven by residue orders (e.g. p = 5: 0.80-1.43 times 1/p), so there is
    no universal divisibility, and also no exact 1/p randomness for small p.
"""

import math
import time
from fractions import Fraction

import numpy as np

T_START = time.time()
print("=" * 130)
print("REPORT NX — PROBE A (§11.392 — S-Mixture Dissection, Diophantine Envelopes & Formal-Map Correction, D-GCD Rigidity)")
print("=" * 130)


def joint_law(m: int, k: int, p: float = 0.5, vmin: int = 1, s_max: int = 40):
    q = 1.0 - p
    Mkm = 3 ** (k + m)
    Mm = 3**m
    idx = np.arange(Mkm)
    cur = {dv: np.zeros(Mkm) for dv in range(s_max + 1)}
    for dv in range(s_max + 1):
        cur[dv][1 % Mkm] = 1.0
    for r in range(2, m + 1):
        nxt = {s: np.zeros(Mkm) for s in range(s_max + 1)}
        for s_prev, vec in cur.items():
            add = pow(2, (r - 1) * vmin + s_prev, Mkm)
            moved = np.zeros(Mkm)
            np.add.at(moved, (3 * idx + add) % Mkm, vec)
            for dv in range(s_max + 1 - s_prev):
                nxt[s_prev + dv] += moved
        cur = nxt
    W = {}
    tot = 0.0
    for s_exc, vec in cur.items():
        S = m * vmin + s_exc
        arr = np.zeros(Mkm)
        np.add.at(arr, (pow(2, -S, Mkm) * idx) % Mkm, vec * ((p**m) * (q**s_exc)))
        tot += float(arr.sum())
        W[S] = arr.reshape(3**k, Mm).T.copy()
    return W, tot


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
    val = F0
    y = 0
    for _ in range(M - 1):
        y = ((y - 1) * inv4) % M
        val = cur[y] + q2 * val
        F[y] = val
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


# ==================================================================================================
# [NX1] S-MIXTURE DISSECTION
# ==================================================================================================
print("\n[NX1] DISSECTING THE S-MIXTURE GAP (m=2): i_2 = Dbar * eta, ANTENNA SHARE, ZERO-LOG LOWER BOUND, SLICE OVERLAP")
print("-" * 130)


def antenna_mask(N: int) -> np.ndarray:
    mask = np.zeros(N, dtype=bool)
    a = 1
    while a < N:
        i = 0
        while a * (1 << i) < N:
            mask[(a * (1 << i)) % N] = True
            mask[(-a * (1 << i)) % N] = True
            i += 1
        a *= 3
    mask[0] = False
    return mask


def dissect(m: int, k: int, vmin: int, hs, alpha: float = 1.5):
    W, tot = joint_law(m, k, 0.5, vmin, 40)
    N = 3**k
    pk = hs[k] / N
    y = np.arange(N)
    pr = sum(Ws.sum(axis=1) for Ws in W.values()) / tot
    collm, collk = float(np.sum(pr**2)), float(np.sum(pk**2))
    Phim, Phik = float(np.sum(pr[pr > 0] ** alpha)), float(np.sum(pk**alpha))
    mask = antenna_mask(N)
    fftp = {}
    I15 = LB = cos_num = cos_den = 0.0
    I2 = En = I2_on = En_on = 0.0
    for r in np.nonzero(pr)[0]:
        MU, FF, lams = [], [], []
        for S, Ws in W.items():
            wsr = Ws[r] / tot
            ws = float(wsr.sum())
            if ws <= 1e-300:
                continue
            if S not in fftp:
                fftp[S] = np.fft.fft(pk[(pow(2, S, N) * y) % N])
            F = np.fft.fft(wsr / ws) * fftp[S]
            MU.append(np.maximum(np.real(np.fft.ifft(F)), 0.0))
            FF.append(F)
            lams.append(ws / pr[r])
        MU, FF, lams = np.stack(MU), np.stack(FF), np.array(lams)
        nu = lams @ MU
        I15 += pr[r] ** alpha * (float(lams @ np.sum(MU**alpha, axis=1)) - float(np.sum(nu**alpha)))
        Mx = MU.max(axis=0)
        var = lams @ (MU - nu[None, :]) ** 2
        pos = Mx > 0
        LB += pr[r] ** alpha * (alpha * (alpha - 1) / 2) * float(np.sum(Mx[pos] ** (alpha - 2) * var[pos]))
        G = MU @ MU.T
        nrm = np.sqrt(np.diag(G))
        Wl = np.outer(lams, lams)
        np.fill_diagonal(Wl, 0.0)
        cos_num += pr[r] ** 2 * float(np.sum(Wl * G / np.outer(nrm, nrm)))
        cos_den += pr[r] ** 2 * float(np.sum(Wl))
        P1 = lams @ np.abs(FF) ** 2
        P2 = np.abs(lams @ FF) ** 2
        dec = (P1 - P2) / N
        I2 += pr[r] ** 2 * float(dec[1:].sum())
        En += pr[r] ** 2 * float(P1[1:].sum()) / N
        I2_on += pr[r] ** 2 * float(dec[mask].sum())
        En_on += pr[r] ** 2 * float(P1[mask].sum()) / N
        # exact alpha=2 Jensen gap in physical space must equal the Fourier gap
        gap_phys = float(lams @ np.sum(MU**2, axis=1)) - float(np.sum(nu**2))
        assert abs(gap_phys - float(dec.sum())) < 1e-12 * max(1.0, abs(gap_phys))
    i2 = I2 / (collm * collk)
    eta = En / (collm * collk)
    Dbar = I2 / En
    assert abs(i2 - Dbar * eta) < 1e-14
    return dict(
        i15=I15 / (Phim * Phik), lbr=LB / I15, cos=cos_num / cos_den, i2=i2, eta=eta, Dbar=Dbar,
        Ek=(N * collk - 1) / (N * collk), share_on=I2_on / I2, fshare=float(mask.sum()) / (N - 1), dec_on=I2_on / En_on,
    )


res = {}
for name, vmin in [("TRUE_1.00", 1), ("VGE2_1.00", 2), ("SHIFT_1.00", 0)]:
    hs = [np.array([1.0])]
    for _ in range(11):
        hs.append(step_3_py(hs[-1], 0.5, vmin))
    rows = [dissect(2, k, vmin, hs) for k in range(3, 10)]
    res[name] = rows
    for d in rows:
        assert 0.50 < d["lbr"] < 0.60
    print(f"  {name} (k=3..9):")
    for key, lab in [("i15", "i_{3/2}"), ("lbr", "LB/I_{3/2}"), ("cos", "slice cos"), ("eta", "eta"), ("Dbar", "Dbar"), ("dec_on", "Dbar|Omega"), ("share_on", "I_2 share Omega"), ("fshare", "freq share Omega")]:
        print(f"    {lab:16s}: " + ", ".join(f"{d[key]:.4f}" for d in rows))

T, Sh = res["TRUE_1.00"][-1], res["SHIFT_1.00"][-1]
assert Sh["Dbar"] > T["Dbar"] and Sh["dec_on"] > T["dec_on"]  # SHIFT de-coheres MORE (falsifies phase-lock hypothesis)
assert T["eta"] > Sh["eta"]  # TRUE has more fluctuation energy
dD_T = res["TRUE_1.00"][-2]["Dbar"] - T["Dbar"]
dD_S = res["SHIFT_1.00"][-2]["Dbar"] - Sh["Dbar"]
assert dD_S > 1.5 * dD_T  # but SHIFT's de-coherence erodes faster
for nm in res:
    assert res[nm][-1]["share_on"] > 30 * res[nm][-1]["fshare"]
print(f"  => SHIFT Dbar {Sh['Dbar']:.4f} > TRUE {T['Dbar']:.4f} (phase-lock hypothesis FALSIFIED at k<=9); TRUE eta {T['eta']:.4f} > SHIFT {Sh['eta']:.4f};")
print(f"     Dbar erosion k=8->9: SHIFT -{dD_S:.4f} vs TRUE -{dD_T:.4f} ({dD_S/dD_T:.1f}x) -> possible antenna locking at larger k.")


# ==================================================================================================
# [NX2] DIOPHANTINE ENVELOPES, FORMAL-MAP CORRECTION, D-GCD RIGIDITY
# ==================================================================================================
print("\n[NX2] DIOPHANTINE ENVELOPES, FORMAL-MAP CORRECTION & D-GCD RIGIDITY")
print("-" * 130)


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def fstep(q: int, sg: int, t: int, A: int):
    val = q**A * t
    if sg > 0:
        b = v2(val - 1)
        rhs = val + (1 << b) - 1
    else:
        b = v2(val + 1)
        rhs = val - (1 << b) + 1
    if rhs <= 0:
        return None
    e = v2(rhs)
    return b, e - b, rhs >> e


# Formal map == x -> (q x + (q - 2)) / 2^v on X = 2^A t - 1 (check on random integers):
for q in (3, 5, 7, 9, 11):
    for t in range(1, 40, 2):
        for A in range(1, 5):
            X = (1 << A) * t - 1
            Y = X
            for _ in range(A):  # A single-halving steps of (qY + q - 2)/2
                Y = (q * Y + q - 2)
                assert Y % 2 == 0
                Y //= 2
            # now Y = q^A t - 1 is even; divide out the 2's
            while Y % 2 == 0:
                Y //= 2
            b, Ap, tp = fstep(q, +1, t, A)
            assert Y == (1 << Ap) * tp - 1
print("  Formal wave recurrence == x -> (qx + (q-2))/2^v on X = 2^A t - 1 (verified q=3,5,7,9,11); equals qx+1 ONLY for q=3.")
# Conjugacy: qx+1 cycles scale by (q-2) into formal cycles (5x+1 {1,3} -> {3,9}; {13,33,83} -> {39,99,249})
for q, cyc in [(5, [1, 3]), (5, [13, 33, 83]), (5, [17, 43, 27])]:
    for xv in cyc:
        X = (q - 2) * xv
        Y = q * X + (q - 2)
        while Y % 2 == 0:
            Y //= 2
        assert Y % (q - 2) == 0 and Y // (q - 2) in cyc
print("  Conjugacy x -> (q-2)x maps every qx+1 cycle into a formal cycle (verified on all three 5x+1 cycles).")

# Mersenne boundary
for B in range(1, 9):
    q = (1 << (B + 1)) - 1
    assert fstep(q, +1, (1 << B) - 1, 1) == (B, 1, (1 << B) - 1)  # correct witness: X = 2^{B+1}-3 = (q-2)*1
    bad = fstep(q, +1, 1, 1)
    assert bad[0] == 1 and (B == 1 or bad[0] != B)  # (A,b,t)=(1,B,1) is NOT a valid state for B >= 2
    assert (q + 2) / 2 > 2**B  # q >= 2^{B+1}+1 violates 2^B > q/2 => EMPTY
print("  Mersenne boundary q=2^{B+1}-1 (B=1..8): realized by (A,b,t)=(1,B,2^B-1) [actual x=1]; (1,B,1) has b=1 (invalid for B>=2).")

# b_j = 1 class for q = 3: rational cycles exist; integrality open
def rational_cycle(q, sg, pattern):
    """pattern = [(A_j, b_j)], returns t_1 as Fraction for the formal affine cycle."""
    m = len(pattern)
    a, c = Fraction(1), Fraction(0)  # t_j = a t_1 + c
    for j in range(m):
        A, b = pattern[j]
        An = pattern[(j + 1) % m][0]
        a, c = Fraction(q**A, 2 ** (b + An)) * a, (Fraction(q**A, 1) * c + sg * ((1 << b) - 1)) / 2 ** (b + An)
    if a == 1:
        return None
    return c / (1 - a)


assert rational_cycle(3, +1, [(1, 1)]) == 1
assert rational_cycle(3, +1, [(2, 1), (1, 1)]) == Fraction(7, 5)
n_pos = n_int = 0
for m in range(1, 7):
    for As in __import__("itertools").product(range(1, 4), repeat=m):
        t1 = rational_cycle(3, +1, [(A, 1) for A in As])
        if t1 is not None and t1 > 0:
            n_pos += 1
            if t1.denominator == 1:
                n_int += 1
                assert all(A == 1 for A in As)
assert fstep(3, -1, 1, 2) == (1, 2, 1)  # 3x-1 {5,7} lives in the dual b=1 class
print(f"  b_j=1 class, q=3: {n_pos} positive RATIONAL formal cycles (m<=6, A_j<=3), integral ONLY for A=(1,...,1) = {{1}} in this box;")
print("    q>=5 EMPTY (2^m > (q/2)^m impossible). q=3: NOT a classification (all-valuations-in-{1,2} regime); 3x-1 {5,7} inhabits the dual class.")

# Complete 1-circuit classification b <= 6, all odd q, both signs
sols = []
for sg in (1, -1):
    for b in range(1, 7):
        for q in range(3, 1 << (b + 2), 2):
            for A in range(1, 13):
                d = ((1 << (b + A)) - q**A) * sg
                if d <= 0 or ((1 << b) - 1) % d:
                    continue
                t = ((1 << b) - 1) // d
                if t % 2 == 1 and fstep(q, sg, t, A) == (b, A, t):
                    X = (1 << A) * t - 1 if sg > 0 else (1 << A) * t + 1
                    sols.append((sg, q, b, A, t, X))
        # envelope sanity: no solution can exist with A >= 12 or q >= 2^{b+2}
assert sum(1 for s in sols if s[0] > 0) == 20 and sum(1 for s in sols if s[0] < 0) == 18
actual_p = sorted({(q, X // (q - 2)) for sg, q, b, A, t, X in sols if sg > 0 and X % (q - 2) == 0})
actual_m = sorted({(q, X // (q - 2)) for sg, q, b, A, t, X in sols if sg < 0 and X % (q - 2) == 0})
assert actual_p == [(3, 1), (5, 1), (5, 13), (7, 1), (15, 1), (31, 1), (63, 1), (127, 1)]
assert actual_m == [(3, 5), (5, 1), (9, 1), (17, 1), (33, 1), (65, 1), (129, 1)]
print(f"  1-circuits b<=6 (envelope q<2^(b+2), A<12): 20 formal (+), 18 formal (-). ACTUAL qx+1: {actual_p} [5x+1: x=1 -> {{1,3}}, x=13 -> {{13,33,83}}];")
print(f"    ACTUAL qx-1: {actual_m} [3x-1: x=5 -> {{5,7}}]. All other formal solutions are rational qx+-1 cycles x = X/(q-2).")

# 2-circuits, + sign, b1+b2 <= 4: positivity => (q/2)^{A1+A2} < 16 => q <= 7 (complete)
two = []
for q in range(3, 41, 2):
    for b1 in range(1, 4):
        for b2 in range(1, 5 - b1):
            for A1 in range(1, 12):
                for A2 in range(1, 12):
                    D = (1 << (b1 + b2 + A1 + A2)) - q ** (A1 + A2)
                    if D <= 0:
                        continue
                    assert q <= 7 and (q / 2) ** (A1 + A2) < 16
                    N = q**A2 * ((1 << b1) - 1) + (1 << (b1 + A2)) * ((1 << b2) - 1)
                    if N % D:
                        continue
                    t1 = N // D
                    if t1 % 2 == 0 or fstep(q, +1, t1, A1) is None:
                        continue
                    s1 = fstep(q, +1, t1, A1)
                    if s1[0] != b1 or s1[1] != A2:
                        continue
                    t2 = s1[2]
                    if fstep(q, +1, t2, A2) == (b2, A1, t1):
                        X1 = (1 << A1) * t1 - 1
                        two.append((q, b1, b2, A1, A2, t1, t2, X1 % (q - 2) == 0, X1 // (q - 2) if X1 % (q - 2) == 0 else None))
genuine = [z for z in two if not (z[5] == z[6] and z[3] == z[4] and z[1] == z[2])]
assert any(z[0] == 5 and z[1] == 2 and z[2] == 2 and z[8] in (17, 43, 27) for z in genuine)
print(f"  2-circuits (+, b1+b2<=4): COMPLETE (q<=7 forced): {len(two)} formal solutions, {len(genuine)} not a doubled 1-circuit; actual qx+1 among them:")
for z in genuine:
    if z[7]:
        print(f"    q={z[0]} (b1,b2)=({z[1]},{z[2]}) (A1,A2)=({z[3]},{z[4]}) t=({z[5]},{z[6]}) -> actual x={z[8]}")

# D-gcd rigidity: rotation invariance + randomness of p | C
def comps(S, K):
    if K == 1:
        yield (S,)
        return
    for first in range(1, S - K + 2):
        for rest in comps(S - first, K - 1):
            yield (first,) + rest


tot_obs = tot_exp = 0.0
ratios = []
rot_checked = 0
for K in range(2, 12):
    for S in (math.ceil(K * math.log2(3)), math.ceil(K * math.log2(3)) + 1):
        D = (1 << S) - 3**K
        primes = [p for p in range(5, min(abs(D), 20000) + 1, 2) if all(p % d for d in range(3, int(p**0.5) + 1, 2)) and D % p == 0]
        cnt = {p: 0 for p in primes}
        n = 0
        for v in comps(S, K):
            s, Cv = 0, 0
            for i in range(K):
                Cv += 3 ** (K - 1 - i) << s
                s += v[i]
            n += 1
            for p in primes:
                if Cv % p == 0:
                    cnt[p] += 1
            if rot_checked < 400:
                # rotation invariance of gcd(C_j, D)
                g0 = math.gcd(Cv, D)
                Cj = Cv
                for j in range(K):
                    Cj = 3 * Cj + D
                    Cj >>= v[j]
                    assert math.gcd(Cj, D) == g0
                assert Cj == Cv
                rot_checked += 1
        for p in primes:
            exp = n / p
            tot_obs += cnt[p]
            tot_exp += exp
            assert cnt[p] < n  # no universal divisibility
            if exp >= 20:
                ratios.append((K, S, p, cnt[p] / exp))
rat = np.array([r[3] for r in ratios])
assert np.all((rat > 0.5) & (rat < 2.0))
print(f"  D-gcd: gcd(C_j, D) rotation-invariant ({rot_checked} vectors, exact); no prime p | D divides C for all valuation vectors (K<=11).")
print(f"    P(p|C)/(1/p) on {len(ratios)} well-sampled cells (n/p>=20): min {rat.min():.3f}, max {rat.max():.3f}, mean {rat.mean():.3f}"
      f" -> order-1/p with O(1) residue-order deviations (e.g. p=5: {', '.join(f'{r[3]:.2f}' for r in ratios if r[2] == 5)}); NO universal divisibility.")

elapsed = time.time() - T_START
print("=" * 130)
print(f"REPORT NX PROBE A COMPLETE: ALL ASSERTIONS PASSED (100%), elapsed = {elapsed:.2f}s (< 15.0s limit)")
print("=" * 130)
assert elapsed < 15.0
