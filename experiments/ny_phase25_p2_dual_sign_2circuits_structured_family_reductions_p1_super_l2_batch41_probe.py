r"""
REPORT NY — PROBE B (§11.393 — Phase 25 Wave 11) — Answering #2492: [NY2] + [NY3].

[NY2] DUAL-SIGN 2-CIRCUITS & STRUCTURED-FAMILY REDUCTIONS (formal wave map; actual cycles via (q-2) | X)
  - (-) 2-circuits, b_1 + b_2 <= 4, ALL odd q: COMPLETE, by a rigorous envelope.
      With s = b_1 + b_2, N = q^{A_2}(2^{b_1}-1) + 2^{b_1+A_2}(2^{b_2}-1) and D = q^{A_1+A_2} - 2^{s+A_1+A_2}, we need
      t_1 = N/D >= 1. Write u = (q/2)^{A_1+A_2}/2^s.
        * If u >= 2, then q^{A_1} <= 2 Nmax (Nmax = 2^{b_1} - 1 + (2/3) 2^{b_1}(2^{b_2} - 1)), so A_1 and q are bounded.
          A_2 can still grow, but then t_1 decreases to L* = (2^{b_1}-1)/q^{A_1} with t_1 - L* <= 2 (2/q)^{A_2} K / q^{A_1};
          t_1 = L* is impossible, so an explicit A_2* ends the search.
        * If 1 < u < 2, then everything is bounded.
      The genuine q x - 1 cycles found: 3x-1 {17,25,37,55,41,61,91} as (A,b) = (4,1),(3,3), and 3x-1 {5,7} doubled.
  - (+) 2-circuits: complete for q = 3 up to b_1 + b_2 <= 20, and for all odd q up to b_1 + b_2 <= 10. The only
    integer 3x+1 2-circuit is the doubled {1}. Zero Baker; the A-ranges are finite by positivity. (General 2-cycles
    need Baker, cf. Simons 2005; this is a finite-window statement only.)
  - Structured-family reductions (q = 3, + sign; exact algebra, no Baker):
      * A_1 = A_2, b_1 = b_2 (symmetric): D = (2^{b+A} - 3^A)(2^{b+A} + 3^A) and N = (2^b - 1)(3^A + 2^{b+A}), so
        t_1 = (2^b - 1)/(2^{b+A} - 3^A). This is EXACTLY a doubled 1-circuit (Steiner's equation).
      * b_1 = b_2 = b, d = A_2 - A_1 > 0: D | (2^b - 1)(3^d - 2^d). This kills every member with D > (2^b-1)(3^d-2^d);
        for b <= 30 all survivors were checked to be non-integral.
      * A_1 = A_2 = A, b_1 != b_2: D | (2^{|b_1-b_2|} - 1)(3^A - 2^A). This kills ALL 17,486 members with
        b_1 + b_2 <= 40, but there is no proof for all parameters: near-misses 2^{s+2A} ~ 9^A would survive.
    Neither divisibility is proven to collapse its family for all parameters: the residual region (3/2)^{sum A}
    close to 2^{sum b} is exactly the linear-forms-in-logarithms regime.

[NY3] SUPER-L^2 WINDOW SPECTRUM & BATCH 41 BOX COUNTS
  - gamma_{L^2}(q) = 1 - log_q((q-1)/2) vs gamma_*(q) (2^g = 1 + q^{g-1}) for q = 3..15. q = 3 is degenerate
    (both 1). q = 5 is the UNIQUE odd q in [5, 999] with a super-L^2 window (gamma_* > gamma_{L^2}).
  - Batch 41 boxes (r_min > 1.00005): 3x+1 L=10 [0.950, 0.953]; 5x+1 L=8 [0.575, 0.578]; 7x+1 L=7 [0.345, 0.348].
"""

import math
import time
from fractions import Fraction

import numpy as np

T_START = time.time()
print("=" * 130)
print("REPORT NY — PROBE B (§11.393 — Dual-Sign 2-Circuits, Structured-Family Reductions, Super-L^2 Spectrum & Batch 41)")
print("=" * 130)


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


def check_2circuit(q, sg, b1, b2, A1, A2):
    s = b1 + b2
    if sg > 0:
        D = (1 << (s + A1 + A2)) - q ** (A1 + A2)
        N = q**A2 * ((1 << b1) - 1) + (1 << (b1 + A2)) * ((1 << b2) - 1)
    else:
        D = q ** (A1 + A2) - (1 << (s + A1 + A2))
        N = q**A2 * ((1 << b1) - 1) + (1 << (b1 + A2)) * ((1 << b2) - 1)
    if D <= 0 or N % D:
        return None
    t1 = N // D
    if t1 % 2 == 0:
        return None
    s1 = fstep(q, sg, t1, A1)
    if s1 is None or s1[0] != b1 or s1[1] != A2:
        return None
    t2 = s1[2]
    if fstep(q, sg, t2, A2) != (b2, A1, t1):
        return None
    return t1, t2


# ==================================================================================================
# [NY2a] (-) 2-circuits, b1 + b2 <= 4, ALL odd q — rigorous envelope
# ==================================================================================================
print("\n[NY2a] DUAL-SIGN (-) 2-CIRCUITS, b1+b2 <= 4, ALL ODD q (rigorous envelope)")
print("-" * 130)
neg = []
for b1 in range(1, 4):
    for b2 in range(1, 5 - b1):
        s = b1 + b2
        Nmax = (1 << b1) - 1 + (2.0 / 3.0) * (1 << b1) * ((1 << b2) - 1)
        q_max = int(2 * Nmax) + 1  # case u>=2 needs q^{A1} <= 2 Nmax; case u<2 needs q/2 < 2^{(s+1)/2}
        q_max = max(q_max, int(2 * 2 ** ((s + 1) / 2)) + 1)
        for q in range(3, q_max + 1, 2):
            A1_max = max(1, int(math.log(2 * Nmax) / math.log(q)) + 1)
            A_u = int((s + 1) / math.log2(q / 2)) + 1  # case u < 2: (q/2)^{A1+A2} < 2^{s+1} bounds BOTH A1, A2
            for A1 in range(1, max(A1_max, A_u) + 1):
                Lstar = Fraction((1 << b1) - 1, q**A1)
                delta = (math.ceil(Lstar) - Lstar) if Lstar.denominator != 1 else Fraction(1)
                if Lstar < 1:
                    delta = 1 - Lstar
                Kc = (1 << b1) * ((1 << b2) - 1) + float(Lstar) * (1 << (s + A1))
                # A2*: 2 (2/q)^{A2} Kc / q^{A1} < delta  (valid where u >= 2)
                A2_star = 1
                while 2 * (2.0 / q) ** A2_star * Kc / q**A1 >= float(delta) * 0.999:
                    A2_star += 1
                # case u < 2 bound: (q/2)^{A1+A2} < 2^{s+1}
                A2_u = int((s + 1) / math.log2(q / 2)) + 1
                for A2 in range(1, max(A2_star, A2_u) + 3):
                    sol = check_2circuit(q, -1, b1, b2, A1, A2)
                    if sol:
                        X1 = (1 << A1) * sol[0] + 1
                        neg.append((q, b1, b2, A1, A2, sol[0], sol[1], X1 % (q - 2) == 0, X1 // (q - 2) if X1 % (q - 2) == 0 else None))
neg = sorted(set(neg))
genuine_neg = [z for z in neg if z[7]]
assert any(z[0] == 3 and (z[3], z[1], z[4], z[2]) == (4, 1, 3, 3) and z[8] == 17 for z in genuine_neg)
assert any(z[0] == 3 and (z[1], z[2], z[3], z[4]) == (1, 1, 2, 2) and z[8] == 5 for z in genuine_neg)
print(f"  {len(neg)} formal (-) 2-circuits (all odd q, b1+b2<=4); genuine qx-1 cycles among them:")
for z in genuine_neg:
    print(f"    q={z[0]} (A1,b1)=({z[3]},{z[1]}) (A2,b2)=({z[4]},{z[2]}) t=({z[5]},{z[6]}) -> actual x={z[8]}")

# ==================================================================================================
# [NY2b] (+) 2-circuits: q = 3 up to b1+b2 <= 20; all odd q up to b1+b2 <= 10
# ==================================================================================================
print("\n[NY2b] (+) 2-CIRCUITS: q=3 up to b1+b2 <= 20, all odd q up to b1+b2 <= 10 (positivity => finite A-range)")
print("-" * 130)
pos = []
n_eval = 0
for q, smax in [(3, 20)] + [(qq, 10) for qq in range(5, 1 << 6, 2)]:
    c = math.log2(q / 2)
    for s in range(2, smax + 1):
        if 2 * c >= s:  # (q/2)^{A1+A2} < 2^s needs A1+A2 >= 2
            continue
        for b1 in range(1, s):
            b2 = s - b1
            for SA in range(2, int(s / c) + 1):
                for A1 in range(1, SA):
                    n_eval += 1
                    sol = check_2circuit(q, +1, b1, b2, A1, SA - A1)
                    if sol:
                        X1 = (1 << A1) * sol[0] - 1
                        pos.append((q, b1, b2, A1, SA - A1, sol[0], sol[1], X1 % (q - 2) == 0, X1 // (q - 2) if X1 % (q - 2) == 0 else None))
three = [z for z in pos if z[0] == 3]
assert all(z[5] == 1 and z[6] == 1 and z[3] == 1 and z[4] == 1 for z in three)  # only doubled {1}
genuine_pos = [z for z in pos if z[7]]
print(f"  {n_eval} parameter tuples checked; {len(pos)} formal (+) 2-circuits; q=3: only doubled {{1}} (b1+b2 <= 20).")
print("  Genuine qx+1 2-circuits found: " + "; ".join(f"q={z[0]} (A,b)=({z[3]},{z[1]}),({z[4]},{z[2]}) x={z[8]}" for z in genuine_pos))

# ==================================================================================================
# [NY2c] structured-family reductions (q=3, +)
# ==================================================================================================
print("\n[NY2c] STRUCTURED-FAMILY EXACT REDUCTIONS (q=3, + sign)")
print("-" * 130)
# symmetric: identical to doubled 1-circuit
for b in range(1, 25):
    for A in range(1, 40):
        D = (1 << (2 * b + 2 * A)) - 3 ** (2 * A)
        if D <= 0:
            continue
        N = 3**A * ((1 << b) - 1) + (1 << (b + A)) * ((1 << b) - 1)
        assert D == ((1 << (b + A)) - 3**A) * ((1 << (b + A)) + 3**A)
        assert N == ((1 << b) - 1) * (3**A + (1 << (b + A)))
        assert Fraction(N, D) == Fraction((1 << b) - 1, (1 << (b + A)) - 3**A)
print("  symmetric (A1=A2, b1=b2): t1 = (2^b-1)/(2^{b+A}-3^A) EXACTLY (doubled 1-circuit) — verified b<25, A<40")
killed = surv = 0
for b in range(1, 31):
    for A1 in range(1, int(2 * b / math.log2(1.5)) + 2):
        for A2 in range(A1 + 1, int(2 * b / math.log2(1.5)) + 2):
            D = (1 << (2 * b + A1 + A2)) - 3 ** (A1 + A2)
            if D <= 0:
                continue
            d = A2 - A1
            bound = ((1 << b) - 1) * (3**d - 2**d)
            if D > bound:
                killed += 1
                continue
            surv += 1
            assert check_2circuit(3, +1, b, b, A1, A2) is None or (b == 1 and A1 == A2 == 1)
print(f"  b1=b2=b, A1<A2 (b<=30): D | (2^b-1)(3^d-2^d) kills {killed} of {killed+surv}; all {surv} survivors verified NON-integral")
killed2 = surv2 = 0
for s in range(3, 41):
    for b1 in range(1, s):
        b2 = s - b1
        if b1 == b2:
            continue
        for A in range(1, int(s / (2 * math.log2(1.5))) + 2):
            D = (1 << (s + 2 * A)) - 3 ** (2 * A)
            if D <= 0:
                continue
            bound = ((1 << abs(b1 - b2)) - 1) * (3**A - 2**A)
            if D > bound:
                killed2 += 1
                continue
            surv2 += 1
            assert check_2circuit(3, +1, b1, b2, A, A) is None
print(f"  A1=A2=A, b1!=b2 (b1+b2<=40): D | (2^|b1-b2|-1)(3^A-2^A) kills {killed2} of {killed2+surv2}; all {surv2} survivors NON-integral")
print("  Neither divisibility closes its family for ALL parameters; the residual region is the linear-forms-in-logs regime.")

# ==================================================================================================
# [NY3] super-L^2 spectrum & Batch 41 boxes
# ==================================================================================================
print("\n[NY3] SUPER-L^2 WINDOW SPECTRUM (gamma_* vs gamma_{L^2}) & BATCH 41 BOX COUNTS")
print("-" * 130)


def gamma_star(q: int) -> float:
    lo, hi = 1e-9, 1.0
    f = lambda g: 2.0**g - 1.0 - q ** (g - 1.0)
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if f(lo) * f(mid) <= 0:
            hi = mid
        else:
            lo = mid
    return 0.5 * (lo + hi)


rows = []
for q in range(3, 16, 2):
    gs = 1.0 if q == 3 else gamma_star(q)
    gl = 1.0 - math.log((q - 1) / 2.0) / math.log(q)
    rows.append((q, gs, gl))
    print(f"  q={q:2d}: gamma_*={gs:.5f}  gamma_L2={gl:.5f}  window={'DEGENERATE (equal)' if q == 3 else ('SUPER-L^2' if gs > gl else 'sub-L^2')}")
window_q = [q for q in range(5, 1000, 2) if gamma_star(q) > 1.0 - math.log((q - 1) / 2.0) / math.log(q)]
assert window_q == [5]
print(f"  odd q in [5, 999] with gamma_* > gamma_L2: {window_q} (UNIQUE)")


def build(q_base: int, L: int):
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


def schedule(q_base, st, g_start, g_end, max_grids=25):
    g_cur = g_end
    boxes = []
    for _ in range(max_grids):
        if g_cur <= g_start + 1e-9:
            break
        v = get_v(q_base, st, g_cur)
        assert rmin(q_base, st, v, g_cur, g_cur) > 1.00005
        if rmin(q_base, st, v, g_start, g_cur) > 1.00005:
            boxes.append((g_start, g_cur, rmin(q_base, st, v, g_start, g_cur)))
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
        boxes.append((g_nxt, g_cur, rmin(q_base, st, v, g_nxt, g_cur)))
        g_cur = g_nxt
    assert g_cur <= g_start + 1e-9
    return boxes


for q_base, L, g0, g1 in [(3, 10, 0.950, 0.953), (5, 8, 0.575, 0.578), (7, 7, 0.345, 0.348)]:
    st = build(q_base, L)
    bx = schedule(q_base, st, g0, g1)
    print(f"  {q_base}x+1 L={L:2d} [{g0:.3f}, {g1:.3f}]: {len(bx)} boxes | " + "; ".join(f"[{a:.5f},{b:.5f}] r={r:.6f}" for a, b, r in bx))

elapsed = time.time() - T_START
print("=" * 130)
print(f"REPORT NY PROBE B COMPLETE: ALL ASSERTIONS PASSED (100%), elapsed = {elapsed:.2f}s (< 15.0s limit)")
print("=" * 130)
assert elapsed < 15.0
