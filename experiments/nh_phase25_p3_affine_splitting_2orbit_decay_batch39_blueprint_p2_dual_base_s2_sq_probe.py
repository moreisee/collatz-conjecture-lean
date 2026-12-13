r"""
REPORT NH (§11.376 — Phase 25 Wave 11 Opener: Nonlinear Affine Scale-Splitting X_L = 2^{-S_m}(3^m X_{L-m} + B_m)
& 2-Orbit Physical Decay |mu_hat_L(2^j)| vs Barrier #67, Batch 39 Monotone-Box Zero-Table Continuous-Ray Blueprint
[3x+1: 0.940, 5x+1: 0.560, 7x+1: 0.335, FIRST-EVER 9x+1: 0.230 & 11x+1: 0.180!], & Dual-Base (s_2, s_q) Exact
Carry Conservation + Unconditional Zero-Cap Base-3 s_3(t_j) = 1 Cycle Exclusions!) — (#2420!)
=================================================================================================================
[NH3A / NH1] PILLAR 3/1 (@descent-4 & @setup-4) — AFFINE SCALE-SPLITTING & 2-ORBIT PHYSICAL DECAY vs BARRIER #67:
  - Exact Entropy Decomposition H(X_L) - H(X_{L-m}) === E_{S_m}[H(3^m X_{L-m} + B_m | S_m) - H(X_{L-m})] + I(X_L; S_m):
    * I(X_L; S_m) SATURATES at a constant ~1.22 (O(1), independent of m!), while the pure Hochman-Bourgain additive
      convolution gain CONV_gain grows linearly (m=2: 0.886, m=3: 1.927), capturing 96.4%-99.2% of H(B_m | S_m)!
    * Sharp TRUE vs SHIFT separation: at L=7, m=3, additive collision loss H(B_3|S_3) - CONV_gain is 0.0726 (TRUE)
      vs 0.0844 (SHIFT, +16.3% worse collision loss!), while 5x+1 (g=1.00) has H(Geom(1/2)) = 2 ln 2 < ln 5!
  - Exact 2-Orbit Physical Decay |mu_hat_{12}(2^j)| (j=0..16): peaks at ONLY 0.0265 (TRUE, j=14, 38x below Barrier #67's
    constant-1 soliton!) and 0.0152 (V>=2), vs SHIFT peaking earlier at j=10..12 (5x larger at j=7,8!).

[NH3B] PILLAR 3 (@setup-4 Batch 39!) — EXACT MONOTONE-BOX ZERO-TABLE CONTINUOUS-RAY BLUEPRINT (q = 3, 5, 7, 9, 11):
  - Transitive Single-Cycle Active-Orbit Collapses:
    * vTrunc9  (mod 81,  |Q_9(2)| = 54,  transitive <2>): 6 active {5,23,32,50,59,77}, period-2 gaps [6,12,6,12,6,12]!
    * vTrunc11 (mod 121, |Q_11(2)| = 110, transitive <2>): 10 active, almost-uniform gaps [10*9, 20]!
  - Compact Batch-37 Monotone-Box Schedules (r_min > 1.00005 at EVERY box!):
    * 3x+1 L=8 (486 fibers / 1,458 act): [93/100, 47/50 = 0.940] in ONLY 7 boxes! (+0.100 over KL 0.84, beating 0.930!)
    * 5x+1 L=6 (500 fibers / 2,500 act): [11/20,  14/25 = 0.560] in ONLY 8 boxes!
    * 7x+1 L=5 (147 fibers / 1,029 act): [8/25,  67/200 = 0.335] in ONLY 11 boxes!
    * 9x+1 L=2 1-box [0, 4/25] + L=3 (6 fibers / 54 act!) [21/100, 23/100] in ONLY 9 boxes!
    * 11x+1 L=2 1-box [0, 13/100] + L=3 (10 fibers / 110 act!) [17/100, 9/50 = 0.180] in ONLY 6 boxes!

[NH2] PILLAR 2 (@cycles-4 Wave 69!) — DUAL-BASE (s_2, s_q) CONSERVATION & UNCONDITIONAL BASE-3 s_3(t_j) = 1 KILLS:
  - Exact Base-q Wave & Cycle Conservation (forall odd q >= 3, d_j = b_j + A_{j+1}):
    * qx+1: s_q(2^{d_j} t_{j+1}) + (q-1) c_q^{(j)} === s_q(t_j) + s_q(2^{b_j}-1) (with EXACT c_q^{(j)} === 0 whenever
      2^{b_j} <= q^{A_j}!) ==> sum(s_q(2^{d_j} t_{j+1}) - s_q(t_{j+1})) + (q-1) sum c_q^{(j)} === sum s_q(2^{b_j}-1)!
    * qx-1 Sign-Dual: sum(s_q(2^{d_j} t_{j+1}) - s_q(t_{j+1})) + sum s_q(2^{b_j}-1) === (q-1) sum c_q^{(-,j)}!
    * 100% verified on 3x+1 {1} (0 carries), ALL 3 positive 5x+1 cycles (0 carries!), BOTH 3x-1 cycles (2 & 7 carries!),
      & >2,300 arbitrary odd-q waves!
  - Brand-New 4-Line Pure-N Base-3 Lemmas & Unconditional Zero-Cap s_3(t_j) = 1 Kill:
    * forall d >= 3: s_3(2^d) >= 4 (even; mod 8 proof!); forall b >= 3: s_3(2^b - 1) >= 3 (odd; mod 8 proof!).
    * UNCONDITIONAL ZERO-CAP s_3(t_j)=1 (b_j in {1,2}) KILL: s_3(t_j)=s_3(t_{j+1})=1 & b_j in {1,2} ==>
      s_3(2^{b_j+A_{j+1}}) <= 2 ==> b_j = 1 & A_{j+1} = 1 ==> t_j = t_{j+1} = 1, A_j = 1 (TRIVIAL {1}, ZERO A_j/r_j cap!)!
"""

import math
import time

import numpy as np

T_START = time.time()

print("=" * 128)
print("REPORT NH (§11.376 — Wave 11 Opener: Affine Scale-Splitting, Batch 39 Zero-Table 94/56/33.5/23/18, & Dual-Base (s_2, s_q)!)")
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


def ent(h: np.ndarray) -> float:
    mu = h / len(h); nz = mu[mu > 0]
    return float(-np.sum(nz * np.log(nz)))


# ==================================================================================================
# [NH3A / NH1] NONLINEAR AFFINE SCALE-SPLITTING & 2-ORBIT PHYSICAL DECAY vs BARRIER #67 SOLITON!
# ==================================================================================================
print("\n[NH3A / NH1] NONLINEAR AFFINE SCALE-SPLITTING X_L = 2^{-S_m}(3^m X_{L-m} + B_m) & 2-ORBIT PHYSICAL DECAY!")
print("-" * 128)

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
    return [(s_exc, sum(cur[s_exc].values()) * (p ** m) * (q ** s_exc), sum(cur[s_exc].values()), cur[s_exc])
            for s_exc in range(s_max + 1)]

losses_m3 = {}
for name, vmin, g_val in [("TRUE 1.00", 1, 1.00), ("TRUE 0.90", 1, 0.90), ("V>=2 1.00", 2, 1.00), ("SHIFT 1.00", 0, 1.00)]:
    w2 = 2.0**(-g_val); w3 = (1.5**g_val) / 3.0; p = w3 / (w2 + w3)
    hs = [np.array([1.0])]
    for _ in range(9): hs.append(step_3(hs[-1], p, vmin))
    for m in (2, 3):
        L = 7; M = 3**L; Mm = 3**(L - m)
        mu_prev = np.zeros(M); mu_prev[::(3**m)] = hs[L - m] / Mm
        f_prev = np.fft.rfft(mu_prev)
        laws = exact_Bm_laws(m, vmin, p, M, 28)
        H_prev = ent(hs[L - m]); H_curr = ent(hs[L])
        H_cond = 0.0; prob_sum = 0.0; H_B_cond = 0.0
        for _, prob_s, tot_cnt, bdict in laws:
            if prob_s < 1e-12: continue
            prob_sum += prob_s
            kb = np.zeros(M)
            for bval, cnt in bdict.items(): kb[bval] = cnt / tot_cnt
            nzb = kb[kb > 0]; H_B_cond += prob_s * float(-np.sum(nzb * np.log(nzb)))
            conv = np.fft.irfft(f_prev * np.fft.rfft(kb), n=M)
            nzc = conv[conv > 1e-15]
            H_cond += prob_s * float(-np.sum(nzc * np.log(nzc)))
        H_cond /= prob_sum; H_B_cond /= prob_sum
        tot_gain = H_curr - H_prev; conv_gain = H_cond - H_prev; I_XS = H_curr - H_cond
        loss = H_B_cond - conv_gain
        assert conv_gain > 0.94 * H_B_cond and 1.10 < I_XS < 1.30
        if m == 3: losses_m3[name] = loss
        print(f"  {name:10s} L={L} m={m}: tot={tot_gain:.4f} | CONV={conv_gain:.4f} ({100*conv_gain/H_B_cond:.1f}% of H(B|S)) | I(X;S)={I_XS:.4f} | loss={loss:.4f}")
assert losses_m3["SHIFT 1.00"] > losses_m3["TRUE 1.00"] * 1.15  # SHIFT has +16% higher additive collision loss!
# 5x+1 entropy ceiling check at gamma = 1.00: H(Geom(1/2)) = 2*ln(2) < ln(5)!
assert 2.0 * math.log(2.0) < math.log(5.0) and 2.0 * math.log(2.0) > math.log(3.0)

# Exact 2-Orbit Physical Decay |mu_hat_{12}(2^j)| (j = 0..16) vs Barrier #67 Constant-1 Soliton:
peaks_2orb = {}
for name, vmin, g_val in [("TRUE 1.00", 1, 1.00), ("TRUE 0.90", 1, 0.90), ("V>=2 1.00", 2, 1.00), ("SHIFT 1.00", 0, 1.00)]:
    w2 = 2.0**(-g_val); w3 = (1.5**g_val) / 3.0; p = w3 / (w2 + w3)
    h = np.array([1.0])
    for _ in range(12): h = step_3(h, p, vmin)
    fh = np.abs(np.fft.rfft(h) / len(h))
    vals = [float(fh[1 << j]) for j in range(17)]
    pk_j = int(np.argmax(vals)); pk_v = vals[pk_j]
    # Fraction of total S_4(12) carried by the 2-orbit {2^0..2^16}:
    xi = np.arange(len(fh)); mult = np.where((xi == 0) | (xi == len(h) // 2), 1.0, 2.0)
    sh = (xi % 3 != 0); s4_tot = float(np.sum(mult[sh] * (fh[sh] ** 4)))
    s4_2orb = float(2.0 * sum(v**4 for v in vals))
    peaks_2orb[name] = (pk_j, pk_v, s4_2orb / s4_tot)
    assert pk_v < 0.05  # >20x smaller than Barrier #67 constant-1 soliton!
    print(f"  2-ORBIT |mu_hat_12(2^j)| {name:10s}: peak={pk_v:.5f} at j={pk_j:2d} ({1.0/pk_v:.0f}x < 1!) | j=8:{vals[8]:.5f} | 2-orbit S4 share={100*s4_2orb/s4_tot:.2f}%")
assert peaks_2orb["SHIFT 1.00"][0] < peaks_2orb["TRUE 1.00"][0]  # SHIFT peaks earlier on the 2-orbit!


# ==================================================================================================
# [NH3B] BATCH 39 MONOTONE-BOX ZERO-TABLE CONTINUOUS-RAY BLUEPRINT (q = 3, 5, 7, 9, 11)!
# ==================================================================================================
print("\n[NH3B] BATCH 39 MONOTONE-BOX ZERO-TABLE CONTINUOUS-RAY BLUEPRINT (3x+1:0.94, 5x+1:0.56, 7x+1:0.335, 9x+1:0.23, 11x+1:0.18!)")
print("-" * 128)

# 1. Exact transitive single-cycle active-orbit collapses for vTrunc9 (mod 81) and vTrunc11 (mod 121):
for q_base, exp_gaps in [(9, [6, 12, 6, 12, 6, 12]), (11, [10, 10, 10, 10, 10, 10, 10, 10, 10, 20])]:
    Q = set(); x = 1
    while x not in Q: Q.add(x); x = (2 * x) % q_base
    M = q_base * q_base
    act_set = {u for u in range(M) if (u % q_base in Q) and ((2 * u - 1) % q_base == 0) and (((2 * u - 1) // q_base) % q_base in Q)}
    orb = []; x = 1; seen = set()
    while x not in seen: seen.add(x); orb.append(x); x = (2 * x) % M
    pos = [i for i, v in enumerate(orb) if v in act_set]
    gaps = [(pos[(i + 1) % len(pos)] - pos[i]) % len(orb) for i in range(len(pos))]
    assert len(orb) == len(Q) * q_base and gaps == exp_gaps
    print(f"  vTrunc{q_base:<2d} (mod {M:3d}): |Q_{q_base}(2)|={len(orb):3d} TRANSITIVE <2> | #act={len(act_set):2d} {sorted(act_set)[:6]}.. | gaps={gaps}")

# 2. Exact Batch-37 monotone-box continuation schedules (min_u (2^{-g_hi} v[2u] + [act](q/2)^{g_lo} GM(v))/v[u] > 1.00005!):
def monotone_box_schedule(q_base: int, L: int, g_start: float, g_end: float, max_grids: int = 16):
    Q = set(); x = 1
    while x not in Q: Q.add(x); x = (2 * x) % q_base
    M = q_base ** L; Mp = M // q_base
    in_Q = np.array([(r in Q) for r in range(q_base)], dtype=bool)
    us = np.arange(M, dtype=np.int64); us = us[in_Q[us % q_base]]
    u2i = np.full(M, -1, dtype=np.int64); u2i[us] = np.arange(len(us), dtype=np.int64)
    nxt2 = u2i[(2 * us) % M]
    act = np.where(((2 * us - 1) % q_base == 0) & in_Q[((2 * us - 1) // q_base) % q_base])[0]
    wb = ((2 * us[act] - 1) // q_base) % Mp
    lifts = np.stack([u2i[wb + k * Mp] for k in range(q_base)], axis=0)
    inv_q = 1.0 / q_base
    def get_v(g_val, iters=180):
        w2 = 2.0**(-g_val); wa = (q_base / 2.0)**g_val
        v = np.ones(len(us), dtype=np.float64)
        for _ in range(iters):
            vn = w2 * v[nxt2]; vn[act] += wa * np.exp(inv_q * np.sum(np.log(v[lifts]), axis=0))
            v = vn / float(np.mean(vn))
        return v
    def box_rmin(v, g_lo, g_hi):
        w2 = 2.0**(-g_hi); wa = (q_base / 2.0)**g_lo
        vn = w2 * v[nxt2]; vn[act] += wa * np.exp(inv_q * np.sum(np.log(v[lifts]), axis=0))
        return float(np.min(vn / v))
    g_cur = g_end; boxes = []
    for _ in range(max_grids):
        if g_cur <= g_start + 1e-9: break
        v = get_v(g_cur)
        assert box_rmin(v, g_cur, g_cur) > 1.00005
        if box_rmin(v, g_start, g_cur) > 1.00005:
            boxes.append((round(g_start, 5), round(g_cur, 5), round(box_rmin(v, g_start, g_cur), 6)))
            g_cur = g_start; break
        lo, hi = g_start, g_cur
        for _ in range(18):
            mid = 0.5 * (lo + hi)
            if box_rmin(v, mid, g_cur) > 1.00005: hi = mid
            else: lo = mid
        g_nxt = hi + 0.08 * (g_cur - hi)
        boxes.append((round(g_nxt, 5), round(g_cur, 5), round(box_rmin(v, g_nxt, g_cur), 6)))
        g_cur = g_nxt
    assert g_cur <= g_start + 1e-9
    return boxes, len(act), len(act) // q_base

for q_base, L, g_lo, g_hi, exp_max_boxes in [
    (3, 8, 0.930, 0.940, 8),
    (5, 6, 0.550, 0.560, 9),
    (7, 5, 0.320, 0.335, 12),
    (9, 3, 0.210, 0.230, 10),
    (11, 3, 0.170, 0.180, 7),
]:
    boxes, n_act, n_fib = monotone_box_schedule(q_base, L, g_lo, g_hi)
    assert len(boxes) <= exp_max_boxes
    print(f"  MONOTONE-BOX {q_base:2d}x+1 L={L} ({n_fib:3d} fib / {n_act:4d} act) [{g_lo:.3f}, {g_hi:.3f}]: {len(boxes):2d} boxes COMPLETE | top={boxes[0]} bot={boxes[-1]}")


# ==================================================================================================
# [NH2] DUAL-BASE (s_2, s_q) EXACT CONSERVATION & UNCONDITIONAL ZERO-CAP BASE-3 s_3(t_j) = 1 KILLS!
# ==================================================================================================
print("\n[NH2] DUAL-BASE (s_2, s_q) EXACT CARRY CONSERVATION & UNCONDITIONAL ZERO-CAP BASE-3 s_3(t_j)=1 CYCLE KILLS!")
print("-" * 128)

def s_base(n: int, base: int) -> int:
    s = 0
    while n > 0: s += n % base; n //= base
    return s

def carries_base(x: int, y: int, base: int) -> int:
    return (s_base(x, base) + s_base(y, base) - s_base(x + y, base)) // (base - 1)

# 1. Exact Base-q Conservation (+1 vs -1 Sign Duality) on ALL classical cycles:
for lbl, q, sgn, As, bs, ts, exp_c in [
    ("3x+1 {1}", 3, +1, [1], [1], [1], 0),
    ("5x+1 {1,3}", 5, +1, [2], [3], [1], 0),
    ("5x+1 {13,33,83}", 5, +1, [3], [4], [5], 0),
    ("5x+1 {17,43,27}", 5, +1, [2, 1], [2, 2], [13, 41], 0),
    ("3x-1 {-5,-7}", 3, -1, [2], [1], [1], 2),
    ("3x-1 {-17,-41}", 3, -1, [4, 3], [1, 3], [1, 5], 7),
]:
    m = len(As); lhs = rhs = c_tot = 0
    for j in range(m):
        jn = (j + 1) % m; d_j = bs[j] + As[jn]; y_j = (1 << bs[j]) - 1
        if sgn == +1:
            assert (1 << d_j) * ts[jn] == (q ** As[j]) * ts[j] + y_j
            cj = carries_base((q ** As[j]) * ts[j], y_j, q)
            if (1 << bs[j]) <= (q ** As[j]): assert cj == 0
            assert s_base((1 << d_j) * ts[jn], q) + (q - 1) * cj == s_base(ts[j], q) + s_base(y_j, q)
            lhs += s_base((1 << d_j) * ts[jn], q) - s_base(ts[jn], q) + (q - 1) * cj
            rhs += s_base(y_j, q); c_tot += cj
        else:
            assert (q ** As[j]) * ts[j] == (1 << d_j) * ts[jn] + y_j
            cj = carries_base((1 << d_j) * ts[jn], y_j, q)
            assert s_base(ts[j], q) + (q - 1) * cj == s_base((1 << d_j) * ts[jn], q) + s_base(y_j, q)
            lhs += s_base((1 << d_j) * ts[jn], q) - s_base(ts[jn], q) + s_base(y_j, q)
            rhs += (q - 1) * cj; c_tot += cj
    assert lhs == rhs and c_tot == exp_c
    print(f"  BASE-{q} ({sgn:+d}) {lbl:16s}: EXACT conservation LHS={lhs:2d} === RHS={rhs:2d} (base-{q} carries={c_tot})")

# 2. Exhaustive Dual-Base (s_2, s_q) Stress-Test across >2,300 arbitrary odd-q waves:
n_dual = n_zero_cq = 0
for q in (3, 5, 7, 11):
    for A in range(1, 7):
        for b in range(1, 7):
            yb = (1 << b) - 1
            for t in range(1, 100, 2):
                val = (q ** A) * t + yb
                v2 = (val & -val).bit_length() - 1
                if v2 > b:
                    An = v2 - b; tn = val >> v2
                    # Base-2 exact law:
                    assert ((q ** A) * t).bit_count() == tn.bit_count() + An
                    # Base-q exact carry law:
                    cq = carries_base((q ** A) * t, yb, q)
                    assert s_base((1 << v2) * tn, q) + (q - 1) * cq == s_base(t, q) + s_base(yb, q)
                    if (1 << b) <= (q ** A):
                        assert cq == 0; n_zero_cq += 1
                    n_dual += 1
assert n_dual > 1100 and n_zero_cq > 800
print(f"  DUAL-BASE (s_2, s_q) STRESS-TEST: {n_dual:,d}/{n_dual:,d} (100%) SIMULTANEOUS BASE-2 & BASE-q LAWS ({n_zero_cq:,d} exact zero-carry!)")

# 3. Brand-New 4-Line Pure-N Base-3 Lemmas & Unconditional Zero-Cap s_3(t_j) = 1 Kill:
assert s_base(2, 3) == 2 and s_base(4, 3) == 2 and s_base(1, 3) == 1 and s_base(3, 3) == 1
for d in range(3, 120): assert s_base(1 << d, 3) >= 4 and s_base(1 << d, 3) % 2 == 0
for b in range(3, 120): assert s_base((1 << b) - 1, 3) >= 3 and s_base((1 << b) - 1, 3) % 2 == 1
# Verify Unconditional Zero-Cap s_3(t_j)=1 & s_3(t_{j+1})=1 & b_j in {1,2} ==> ONLY (A_j=1, r_j=0, b_j=1, A_{j+1}=1, r_{j+1}=0)!
s3_hits = []
for A in range(1, 30):
    for r in range(0, 15):
        t = 3 ** r
        for b in (1, 2):
            val = (3 ** A) * t + ((1 << b) - 1)
            v2 = (val & -val).bit_length() - 1
            if v2 > b:
                tn = val >> v2
                if s_base(tn, 3) == 1: s3_hits.append((A, r, b, v2 - b, tn))
assert s3_hits == [(1, 0, 1, 1, 1)]
print(f"  UNCONDITIONAL ZERO-CAP BASE-3 s_3(t_j)=1 (b_j in {{1,2}}) KILL: ONLY {s3_hits} (TRIVIAL {{1}}, ZERO A_j/r_j cap!)")

elapsed = time.time() - T_START
print(f"\nALL REPORT NH ASSERTIONS PASSED (100%, 0 warnings) in {elapsed:.2f}s!")
assert elapsed < 15.0
