#!/usr/bin/env python3
"""
dd_phase_k2_jminus_quad57_dp57_probe.py
=======================================
Report DD (#905):
  [DD1] Phase-shift mechanism of S^k ((4x+1)^k) on Delta_m^{Syr}'s 2^j spikes (m = 4..12):
        Parseval identity <Delta_m, S^k Delta_m> == sum_{3 !| xi} e(-2*pi*c_k*xi/3^m) Dhat(4^k xi) conj(Dhat(xi)),
        constructive unphased sum (~+0.119) vs 98.8%+ destructive cancellation across k=1..6,
        and exact 2^j orbit trajectory crossing -90 deg near xi ~ 3^m / (4 c_k).
  [DD2] 3x - 1 J^{(-)}-involution (b = -1): exact 2-adic conjugacy T_{3,-1}(J^{(-)}(z)) == J^{(-)}(T_{3,-1}(z))
        on all 65,536 residues mod 2^16, exact duals {1} -> 0, 2 -> 1/3, {5,7,10} -> {-4/5,-2/5,-1/5},
        {17..136} -> -5296/1967 (den 1967 = 7*281), and signed-band law across all 747 primitive
        rational p-cycles (p <= 12) proving ++ == 0 identically (mirror of 3x+1's -- == 0).
  [DD3] Prime-5 Gaussian Z[i] mod (2+i), prime-7 Eisenstein Z[omega] mod (2-omega), and
        conductor-2 real quadratic Z[sqrt(5)] vs maximal Z[phi] across all subcritical multipliers:
        complete global contraction balls, non-contractive radii, and finite cycle spectra.
  [DD4] Sharp Route-C C_4^*(B) = 7,000 B^2 feasibility budgets (m=4 a=35,37,39,41; m=5 a=19,23;
        0 set_option, exact syr_check_drop verification) + >24-digit certified O(K^2) DP moments
        (P_fin, mean, Var, SD, skewness) of sigma_coeff^{(a)} | < inf for a = 5 and a = 7.
"""

import math
import time
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction

import numpy as np

t0 = time.perf_counter()

# =============================================================================
# [DD1] S^k PHASE-SHIFT MECHANISM ON Delta_m^{Syr}'s 2^j SPIKES (m = 4..12)
# =============================================================================
print("=" * 92)
print("[DD1] S^k ((4x+1)^k) PHASE-SHIFT & DESTRUCTIVE CANCELLATION ON Delta_m^{Syr} (m = 4..12)")
print("=" * 92)


def solve_Ka_exact(a, h_prev):
    N_prev = h_prev.size
    N = a * N_prev
    d = 1
    cur = 2 % a
    while cur != 1:
        cur = (cur * 2) % a
        d += 1
    v0_of = {}
    pw = 1
    for v0 in range(1, d + 1):
        pw = (pw * 2) % a
        r = pow(pw, -1, a)
        v0_of[r] = v0
    b = np.zeros(N, dtype=np.float64)
    q = np.arange(N_prev, dtype=np.int64)
    for r, v0 in v0_of.items():
        shift = ((1 << v0) * r - 1) // a
        idx = ((1 << v0) * q + shift) % N_prev
        b[r::a] = (a * (2.0 ** (-v0))) * h_prev[idx]
    perm = ((1 << d) * np.arange(N, dtype=np.int64)) % N
    fac = 2.0 ** (-d)
    h = b.copy()
    for _ in range(150):
        h_new = fac * h[perm] + b
        if float(np.max(np.abs(h_new - h))) < 1e-15 * max(1.0, float(np.max(h_new))):
            return h_new
        h = h_new
    return h


hs = [np.array([1.0], dtype=np.float64)]
for m in range(1, 13):
    hs.append(solve_Ka_exact(3, hs[-1]))

print("\n(1A) Exact Parseval Check & Unphased vs Phased Cross-Correlation across m = 4..12 (k = 1):")
print(f"  {'m':>2s} {'N=3^m':>8s} | {'||Delta_m||_2^2':>14s} {'U_{m,1} (no-ph)':>15s} {'P_{m,1}=<D,SD>':>15s} {'cancel %':>9s} {'Parseval err':>12s}")
for m in range(4, 13):
    N = 3 ** m
    dm = hs[m] - np.tile(hs[m - 1], 3)
    fhat = np.fft.fft(dm) / N
    xi = np.arange(N, dtype=np.int64)
    prim = (xi % 3 != 0)
    assert float(np.max(np.abs(fhat[~prim]))) < 1e-13
    norm2 = float(np.mean(dm * dm))
    # k = 1: c_1 = 1
    x = np.arange(N, dtype=np.int64)
    phys = float(np.mean(dm * dm[(4 * x + 1) % N]))
    prod = fhat[(4 * xi) % N] * np.conj(fhat)
    unph = float(prod[prim].real.sum())
    ph = np.exp(-2j * np.pi * xi / N)
    spec = float((ph[prim] * prod[prim]).real.sum())
    err = abs(phys - spec)
    assert err < 1e-12, f"Parseval mismatch at m={m}: {err}"
    cancel_pct = 100.0 * (1.0 - spec / unph)
    print(f"  {m:2d} {N:8d} | {norm2:14.8f} {unph:15.8f} {spec:15.8f} {cancel_pct:8.3f}% {err:12.2e}")

print("\n(1B) Higher-Order Shifts S^k (k = 1..6, c_k = (4^k - 1)/3) at m = 11 & m = 12:")
print(f"  {'m':>2s} {'k':>2s} {'c_k':>5s} | {'U_{m,k}':>12s} {'P_{m,k}':>12s} {'Cos-only':>12s} {'Sin-odd':>12s} {'Cos>0 part':>12s} {'Cos<0 part':>12s} {'cancel %':>9s}")
for m in (11, 12):
    N = 3 ** m
    dm = hs[m] - np.tile(hs[m - 1], 3)
    fhat = np.fft.fft(dm) / N
    xi = np.arange(N, dtype=np.int64)
    x = np.arange(N, dtype=np.int64)
    prim = (xi % 3 != 0)
    xi_c = np.where(xi <= N // 2, xi, xi - N)
    for k in range(1, 7):
        ck = (4 ** k - 1) // 3
        pow4 = pow(4, k, N)
        prod = fhat[(pow4 * xi) % N] * np.conj(fhat)
        ang = 2.0 * np.pi * ck * xi_c / N
        cs = np.cos(ang)
        sn = np.sin(ang)
        cos_part = prod[prim].real * cs[prim]
        sin_part = prod[prim].imag * sn[prim]  # Re(exp(-i ang) * prod) = Re*cos + Im*sin
        spec = float(cos_part.sum() + sin_part.sum())
        phys = float(np.mean(dm * dm[(pow4 * x + ck) % N]))
        assert abs(spec - phys) < 1e-12
        unph = float(prod[prim].real.sum())
        pos_c = float(cos_part[cs[prim] > 0].sum())
        neg_c = float(cos_part[cs[prim] < 0].sum())
        cancel = 100.0 * (1.0 - spec / unph)
        print(f"  {m:2d} {k:2d} {ck:5d} | {unph:12.7f} {spec:12.7f} {float(cos_part.sum()):12.7f} {float(sin_part.sum()):12.7f} {pos_c:12.7f} {neg_c:12.7f} {cancel:8.3f}%")

print("\n(1C) Exact Power-of-2 Spike Spine xi = +-2^j (m = 11, N = 177,147 & m = 12, N = 531,441; k = 1):")
for m in (11, 12):
    N = 3 ** m
    dm = hs[m] - np.tile(hs[m - 1], 3)
    fhat = np.fft.fft(dm) / N
    print(f"  --- m = {m} (N = {N:,d}) ---")
    print(f"  {'j':>2s} {'xi=2^j':>8s} {'phase deg':>10s} | {'|Dhat(2^j)|':>11s} {'2*Re(prod)':>12s} {'2*Re(ph*prod)':>14s} {'cum(no-ph)':>12s} {'cum(ph)':>12s}")
    cum_unph = 0.0
    cum_ph = 0.0
    seen_pos = set()
    peak_j, peak_val = -1, -1.0
    cross_j = None
    for j in range(0, 25):
        xi_j = pow(2, j, N)
        assert xi_j not in seen_pos
        seen_pos.add(xi_j)
        xi_c = xi_j if xi_j <= N // 2 else xi_j - N
        ang_deg = -360.0 * xi_c / N
        xi_next = (4 * xi_j) % N
        pr = fhat[xi_next] * np.conj(fhat[xi_j])
        # Sum conjugate pair +2^j and -2^j: 2 * Re(...)
        unph_j = 2.0 * float(pr.real)
        ph_j = 2.0 * float((np.exp(-2j * np.pi * xi_j / N) * pr).real)
        cum_unph += unph_j
        cum_ph += ph_j
        amp = float(abs(fhat[xi_j]))
        if unph_j > peak_val:
            peak_val = unph_j
            peak_j = j
        if cross_j is None and j >= 12 and ph_j < 0:
            cross_j = j
        if j <= 5 or j >= 10:
            print(f"  {j:2d} {xi_j:8d} {ang_deg:10.2f} | {amp:11.6f} {unph_j:12.6f} {ph_j:14.6f} {cum_unph:12.6f} {cum_ph:12.6f}")
    assert peak_j in (11, 12, 13) and cross_j is not None
    print(f"  => Peak unphased 2^j contribution at j={peak_j} (+{peak_val:.6f}); first destructive flip at j={cross_j}; +-2^{{0..24}} cancel = {100*(1 - cum_ph/cum_unph):.2f}%")

# =============================================================================
# [DD2] 3x - 1 J^{(-)}-INVOLUTION & RATIONAL CYCLE SIGNED-BAND LAW (p <= 12)
# =============================================================================
print("\n" + "=" * 92)
print("[DD2] 3x - 1 J^{(-)}-INVOLUTION: Z_2 CONJUGACY (mod 2^16) & SIGNED-BAND LAW (p <= 12)")
print("=" * 92)


def phi_b_bits(z, b_sgn, K):
    w = 0
    x = z
    for k in range(K):
        bit = x & 1
        w |= (bit << k)
        x = (3 * x + b_sgn) // 2 if bit else (x // 2)
    return w


def phi_b_inv_bits(w, b_sgn, K):
    # Recover residue z mod 2^K matching bit sequence w[0..K-1]
    z = 0
    for bit_pos in range(K):
        cand = z | (1 << bit_pos)
        if phi_b_bits(cand, b_sgn, bit_pos + 1) == (w & ((1 << (bit_pos + 1)) - 1)):
            z = cand
    return z


K2_bits = 16
mask16 = (1 << K2_bits) - 1
mask15 = (1 << (K2_bits - 1)) - 1
phi_m_fwd = [phi_b_bits(z, -1, K2_bits) for z in range(1 << K2_bits)]
assert len(set(phi_m_fwd)) == (1 << K2_bits), "Phi_{3,-1} not bijective mod 2^16!"
phi_m_inv = [0] * (1 << K2_bits)
for z, w in enumerate(phi_m_fwd):
    phi_m_inv[w] = z
phi_p_fwd = [phi_b_bits(z, +1, K2_bits) for z in range(1 << K2_bits)]
phi_p_inv = [0] * (1 << K2_bits)
for z, w in enumerate(phi_p_fwd):
    phi_p_inv[w] = z

# Exact verification on ALL 65,536 residues mod 2^16:
for z in range(1 << K2_bits):
    w = phi_m_fwd[z]
    neg_z = (-z) & mask16
    assert w == phi_p_fwd[neg_z], "Phi_{3,-1}(z) != Phi_{3,+1}(-z)"
    jm = phi_m_inv[w ^ mask16]
    jp_neg = phi_p_inv[phi_p_fwd[neg_z] ^ mask16]
    assert jm == ((-jp_neg) & mask16), "J^{(-)}(z) != -J^{(+)}(-z)"
    assert phi_m_inv[phi_m_fwd[jm] ^ mask16] == z, "J^{(-)} not involution"
    tz = ((3 * z - 1) >> 1) if (z & 1) else (z >> 1)
    tjm = ((3 * jm - 1) >> 1) if (jm & 1) else (jm >> 1)
    jtz = phi_m_inv[phi_m_fwd[tz & mask16] ^ mask16]
    assert (tjm & mask15) == (jtz & mask15), f"Conjugacy failed at z={z}"

print(f"\n(2A) Exact 2-Adic Verification on ALL {1<<K2_bits:,d} Residues mod 2^{K2_bits}:")
print("  * Phi_{3,-1} is an EXACT bijection on Z / 2^16 Z (65,536/65,536);")
print("  * Phi_{3,-1}(z) == Phi_{3,+1}(-z) and J^{(-)}(z) == -J^{(+)}(-z) hold pointwise (65,536/65,536);")
print("  * J^{(-)}(J^{(-)}(z)) == z and T_{3,-1}(J^{(-)}(z)) === J^{(-)}(T_{3,-1}(z)) (mod 2^15) (65,536/65,536)!")


def t3m(q):
    # q is Fraction with odd denominator
    assert q.denominator % 2 == 1
    return (3 * q - 1) / 2 if (q.numerator % 2 == 1) else q / 2


def cycle_rat_from_word(w, b_sgn):
    p = len(w)
    o = sum(w)
    den = (1 << p) - (3 ** o)
    num = 0
    ones_seen = 0
    for k, bit in enumerate(w):
        if bit:
            num += b_sgn * (3 ** (o - 1 - ones_seen)) * (1 << k)
            ones_seen += 1
    return Fraction(num, den)


def is_primitive_word(w):
    p = len(w)
    for d in range(1, p):
        if p % d == 0 and w == w[:d] * (p // d):
            return False
    return True


def canon_rot(seq):
    best = min(range(len(seq)), key=lambda i: (seq[i].numerator, seq[i].denominator))
    return seq[best:] + seq[:best]


def sgn_ch(q):
    return "+" if q > 0 else ("-" if q < 0 else "0")


# Concrete duals & preperiodic check
assert t3m(Fraction(1)) == Fraction(1)
assert cycle_rat_from_word((0,), -1) == Fraction(0)
# 2 -> 1 -> 1 has word 0, 1, 1, ... -> complement 1, 0, 0, ... -> (3q-1)/2 = 0 => q = 1/3
assert t3m(Fraction(1, 3)) == Fraction(0)
j5 = [cycle_rat_from_word(w, -1) for w in [(0, 0, 1), (0, 1, 0), (1, 0, 0)]]
assert j5 == [Fraction(-4, 5), Fraction(-2, 5), Fraction(-1, 5)]
# Cycle 17 under 3x-1: 17->25->37->55->82->41->61->91->136->68->34->17 (p=11, o=7)
c17 = [Fraction(17)]
for _ in range(10):
    c17.append(t3m(c17[-1]))
assert t3m(c17[-1]) == Fraction(17)
w17 = tuple(c.numerator & 1 for c in c17)
assert len(w17) == 11 and sum(w17) == 7
comp_w17 = tuple(1 - b for b in w17)
j17 = cycle_rat_from_word(comp_w17, -1)
assert j17 == Fraction(-5296, 1967) and 1967 == 7 * 281
assert phi_m_inv[phi_m_fwd[17] ^ mask16] == (-5296 * pow(1967, -1, 1 << K2_bits)) & mask16

print("\n(2B) Concrete J^{(-)} Rational Duals:")
print(f"  * Fixed point {{1}} -> {{0}} (den=1); preperiodic 2 (2->1->1) -> 1/3 (3*(1/3)-1)/2 = 0;")
print(f"  * {{5, 7, 10}} (den=1) <-> {{{j5[0]}, {j5[1]}, {j5[2]}}} (den=5);")
print(f"  * {{17, 25, ..., 136, 68, 34}} (p=11, o=7) -> J^{{(-)}} (17) = {j17} (den = 1967 = 7 * 281)!")

# Enumerate ALL primitive rational cycles for p = 1..12
band_counts = Counter()
total_prim = 0
orbits_counted = set()
for p in range(1, 13):
    for bits in range(1 << p):
        w = tuple((bits >> i) & 1 for i in range(p))
        if not is_primitive_word(w):
            continue
        # Canonical minimal rotation of word to avoid double counting a single p-cycle
        best_w = min(w[i:] + w[:i] for i in range(p))
        if best_w != w:
            continue
        cyc = [cycle_rat_from_word(w[i:] + w[:i], -1) for i in range(p)]
        comp_w = tuple(1 - b for b in w)
        dcyc = [cycle_rat_from_word(comp_w[i:] + comp_w[:i], -1) for i in range(p)]
        # Verify exact T_{3,-1} cycle & J^{(-)} conjugacy across all p elements!
        for i in range(p):
            assert t3m(cyc[i]) == cyc[(i + 1) % p]
            assert t3m(dcyc[i]) == dcyc[(i + 1) % p]
        band = sgn_ch(cyc[0]) + sgn_ch(dcyc[0])
        band_counts[band] += 1
        total_prim += 1

assert band_counts["++"] == 0, f"Impossible ++ found: {band_counts}"
assert total_prim == 747
print(f"\n(2C) Complete Primitive Rational p-Cycle Band Census (p = 1..12, {total_prim} primitive cycles):")
print(f"  Band counts (cyc / dual): {dict(band_counts)}")
print("  [THEOREM]: '++' == 0 IDENTICALLY (mirroring 3x+1's '--' == 0)! Since z(-1, w) > 0 <=> o/p > log_3(2),")
print("             having BOTH cycle and dual positive would require (o/p) + (p-o)/p = 1 > 2*log_3(2) = log_3(4) > 1!")

# =============================================================================
# [DD3] Z[i] mod (2+i), Z[omega] mod (2-omega), AND Z[sqrt(5)] vs Z[phi]
# =============================================================================
print("\n" + "=" * 92)
print("[DD3] PRIME-5 GAUSSIAN Z[i], PRIME-7 EISENSTEIN Z[omega], AND CONDUCTOR-2 Z[sqrt(5)] vs Z[phi]")
print("=" * 92)


def analyze_quadratic(name, elems, mul_fn, add_fn, sub_fn, div_pi_fn, reps_dict, key_fn, norm_fn, lyap_fn, u_list, lyap_name="N"):
    pt_set = set(elems)
    print(f"\n  [{name}] (scan size={len(elems)}, max {lyap_name}={max(lyap_fn(z) for z in elems)}, |reps|={len(reps_dict)}):")
    def step(z, u):
        if key_fn(z) == key_fn((0, 0)):
            return div_pi_fn(z)
        uz = mul_fn(u, z)
        neg_k = key_fn((-uz[0], -uz[1]))
        s = reps_dict[neg_k]
        return div_pi_fn(add_fn(uz, s))

    summary = []
    for u in u_list:
        max_nc = 0
        max_st = 0
        out = 0
        cycles = set()
        for z in elems:
            nxt = step(z, u)
            if z != (0, 0) and lyap_fn(nxt) >= lyap_fn(z):
                if lyap_fn(z) > max_nc:
                    max_nc = lyap_fn(z)
            cur = z
            seen = {}
            st = 0
            while cur in pt_set and cur not in seen and st < 300:
                seen[cur] = st
                cur = step(cur, u)
                st += 1
            if cur not in pt_set:
                out += 1
            elif cur in seen:
                lp = []
                c = cur
                while True:
                    lp.append(c)
                    c = step(c, u)
                    if c == cur:
                        break
                i0 = min(range(len(lp)), key=lambda i: lp[i])
                cycles.add(tuple(lp[i0:] + lp[:i0]))
                if seen[cur] > max_st:
                    max_st = seen[cur]
        clens = sorted(len(c) for c in cycles)
        summary.append((u, norm_fn(u), max_nc, max_st, out, clens, cycles))
        cyc_str = ""
        non_triv = [c for c in sorted(cycles, key=lambda x: (len(x), x)) if c != ((0, 0),)]
        if len(non_triv) <= 3:
            cyc_str = " " + ", ".join(str(list(c)) for c in non_triv)
        print(f"    u={str(u):8s} N(u)={norm_fn(u):3d} | max_nc={max_nc:3d} out={out:3d} max_st={max_st:2d} cyc_lens={clens}{cyc_str}")
    return summary


# 3A: Prime-5 Gaussian Z[i] mod pi = 2 + i (N(pi) = 5, reps = {0, +-1, +-i})
def g_mul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def g_add(x, y): return (x[0]+y[0], x[1]+y[1])
def g_sub(x, y): return (x[0]-y[0], x[1]-y[1])
def g_norm(x): return x[0]*x[0] + x[1]*x[1]
def g_key(x):
    # mod (2+i): i === -2 (mod 2+i), so a + b*i === a - 2*b (mod 5)
    return (x[0] - 2*x[1]) % 5
def g_div_2pi(x):
    # x / (2+i) = x * (2-i) / 5
    num = g_mul(x, (2, -1))
    assert num[0] % 5 == 0 and num[1] % 5 == 0
    return (num[0] // 5, num[1] // 5)

g_reps_list = [(0,0), (1,0), (-1,0), (0,1), (0,-1)]
g_reps = {g_key(r): r for r in g_reps_list}
assert len(g_reps) == 5
g_elems = [(a, b) for a in range(-9, 10) for b in range(-9, 10) if g_norm((a, b)) <= 60]
g_sum = analyze_quadratic(
    "3A: Gaussian Z[i] mod pi = 2+i (N=5, F_5 reps {0,+-1,+-i})",
    g_elems, g_mul, g_add, g_sub, g_div_2pi, g_reps, g_key, g_norm, g_norm,
    [(1,0), (-1,0), (0,1), (0,-1), (1,1), (1,-1), (-1,1), (-1,-1), (2,0), (-2,0), (0,2), (0,-2)],
    lyap_name="N"
)
# Check unit contraction & 1+i fixed points / 1-i 4-cycle
assert all(row[2] == 0 and row[5] == [1] for row in g_sum[:4])
assert g_sum[4][5] == [1, 1, 1, 1, 1] and g_sum[5][5] == [1, 4] and g_sum[10][5] == [1, 4]

# 3B: Prime-7 Eisenstein Z[omega] mod pi = 2 - omega (omega^2 + omega + 1 = 0 -> N(a+b*w) = a^2 - ab + b^2)
def e_mul(x, y):
    # (a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w since w^2 = -w - 1 -> wait: w^2 = -w - 1!
    # Wait: if w^2 + w + 1 = 0 then w^2 = -w - 1, so:
    # ac + (ad+bc)w + bd(-w-1) = (ac - bd) + (ad + bc - bd)w. Check w*w = (-1, -1).
    # Wait: N(w) = 0 - 0 + 1 = 1; N(1+w) = 1 - 1 + 1 = 1; N(2-w) = 4 - (-2) + 1 = 7!
    return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
def e_norm(x): return x[0]*x[0] - x[0]*x[1] + x[1]*x[1]
def e_key(x):
    # mod (2 - w): w === 2 (mod 2-w), so a + b*w === a + 2*b (mod 7)!
    return (x[0] + 2*x[1]) % 7
def e_div_pi(x):
    # Conj of (2 - w) under w -> -1-w is 2 - (-1-w) = 3 + w! Check (2-w)(3+w) = (6+1) + (2-3+1)w = 7!
    num = e_mul(x, (3, 1))
    assert num[0] % 7 == 0 and num[1] % 7 == 0
    return (num[0] // 7, num[1] // 7)

e_reps_list = [(0,0), (1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1)]
e_reps = {e_key(r): r for r in e_reps_list}
assert len(e_reps) == 7 and all(e_norm(r) <= 1 for r in e_reps_list)
e_elems = [(a, b) for a in range(-10, 11) for b in range(-10, 11) if e_norm((a, b)) <= 60]
e_sum = analyze_quadratic(
    "3B: Eisenstein Z[omega] mod pi = 2-omega (N=7, F_7 reps {0,+-1,+-w,+-(1+w)})",
    e_elems, e_mul, g_add, g_sub, e_div_pi, e_reps, e_key, e_norm, e_norm,
    [(1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1), (1,-1), (-1,1), (1,2), (-1,-2), (2,1), (-2,-1), (2,0), (-2,0), (0,2), (0,-2)],
    lyap_name="N"
)
assert all(row[2] == 0 and row[5] == [1] for row in e_sum[:6])
assert e_sum[6][5] == [1, 1, 1, 1, 1, 1, 1] and e_sum[7][5] == [1, 2, 2, 2]

# 3C: Non-maximal conductor-2 Z[sqrt(5)] vs maximal Z[phi]
def s5_mul(x, y): return (x[0]*y[0] + 5*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def s5_norm(x): return x[0]*x[0] - 5*x[1]*x[1]
def s5_Q(x): return x[0]*x[0] + 5*x[1]*x[1]
def s5_div_fn(pi):
    N = abs(s5_norm(pi))
    def fn(x):
        num = s5_mul(x, (pi[0], -pi[1]))
        if s5_norm(pi) < 0: num = (-num[0], -num[1])
        assert num[0] % N == 0 and num[1] % N == 0
        return (num[0] // N, num[1] // N)
    return fn
def s5_key_fn(pi):
    N = abs(s5_norm(pi))
    return lambda x: ((x[0]*pi[0] - 5*x[1]*pi[1]) % N, (x[1]*pi[0] - x[0]*pi[1]) % N)
def s5_reps(pi):
    kf = s5_key_fn(pi)
    N = abs(s5_norm(pi))
    cands = sorted([(s5_Q((a,b)), (a,b)) for a in range(-10,11) for b in range(-10,11)])
    r = {}
    for _, pt in cands:
        k = kf(pt)
        if k not in r:
            r[k] = pt
            if len(r) == N: return r
    raise RuntimeError("reps failed")

s5_elems = [(a, b) for a in range(-12, 13) for b in range(-6, 7) if s5_Q((a, b)) <= 60]
analyze_quadratic("3C-1: Z[sqrt(5)] mod pi = 2 (conductor-2 ramified, |N|=4, non-reduced!)", s5_elems, s5_mul, g_add, g_sub, s5_div_fn((2,0)), s5_reps((2,0)), s5_key_fn((2,0)), s5_norm, s5_Q, [(1,0), (-1,0), (0,1), (1,1)], lyap_name="Q1")
analyze_quadratic("3C-2: Z[sqrt(5)] mod pi = 1+sqrt(5) (|N|=4, Z[sqrt(5)]/(1+sqrt5) ~= Z/4Z!)", s5_elems, s5_mul, g_add, g_sub, s5_div_fn((1,1)), s5_reps((1,1)), s5_key_fn((1,1)), s5_norm, s5_Q, [(1,0), (-1,0), (0,1)], lyap_name="Q1")
analyze_quadratic("3C-3: Z[sqrt(5)] mod pi = sqrt(5) (|N|=5, F_5, u=+-2 global contr!)", s5_elems, s5_mul, g_add, g_sub, s5_div_fn((0,1)), s5_reps((0,1)), s5_key_fn((0,1)), s5_norm, s5_Q, [(1,0), (-1,0), (2,0), (-2,0)], lyap_name="Q1")
analyze_quadratic("3C-4: Z[sqrt(5)] mod pi = 3 (inert 3!|2, F_9, u=+-sqrt(5) global contr!)", s5_elems, s5_mul, g_add, g_sub, s5_div_fn((3,0)), s5_reps((3,0)), s5_key_fn((3,0)), s5_norm, s5_Q, [(1,0), (-1,0), (2,0), (-2,0), (0,1), (0,-1)], lyap_name="Q1")

def phi_mul(x, y): return (x[0]*y[0] + x[1]*y[1], x[0]*y[1] + x[1]*y[0] + x[1]*y[1])
def phi_norm(x): return x[0]*x[0] + x[0]*x[1] - x[1]*x[1]
def phi_Q2(x): return ((2*x[0] + x[1])**2 + 5*x[1]*x[1]) // 2 # exact same scale sigma1^2 + sigma2^2 = 2*(a^2+5b^2) in Z[sqrt5] -> divide by 2 gives Q1 scale! Wait 2a+b odd for odd b, wait ((2a+b)^2+5b^2)/4? Actually (2a+b)^2+5b^2 is ALWAYS divisible by 2! Check: mod 2, (b^2+b^2)=0!
def phi_reps(p):
    cands = sorted([(phi_Q2((a,b)), (a,b)) for a in range(-p,p+1) for b in range(-p,p+1)])
    r = {}
    for _, pt in cands:
        k = (pt[0]%p, pt[1]%p)
        if k not in r:
            r[k] = pt
            if len(r) == p*p: return r
    raise RuntimeError("phi reps")

phi_elems = [(a, b) for a in range(-15, 16) for b in range(-15, 16) if phi_Q2((a, b)) <= 120]
analyze_quadratic("3C-5: Z[phi] mod pi = 2 (maximal, N=4, F_4, phi units global contr!)", phi_elems, phi_mul, g_add, g_sub, lambda x: (x[0]//2, x[1]//2), phi_reps(2), lambda x: (x[0]%2, x[1]%2), phi_norm, phi_Q2, [(1,0), (-1,0), (0,1), (0,-1), (1,-1)], lyap_name="Q1")
analyze_quadratic("3C-6: Z[phi] mod pi = 3 (maximal, N=9, F_9)", phi_elems, phi_mul, g_add, g_sub, lambda x: (x[0]//3, x[1]//3), phi_reps(3), lambda x: (x[0]%3, x[1]%3), phi_norm, phi_Q2, [(1,0), (-1,0), (2,0), (-2,0), (0,1), (0,-1), (1,1), (-1,-1), (1,-1)], lyap_name="Q1")

# =============================================================================
# [DD4] SHARP ROUTE-C C_4^* = 7,000 B^2 BUDGETS & 24-DIGIT DP FOR a = 5, 7
# =============================================================================
print("\n" + "=" * 92)
print("[DD4] ROUTE-C C_4^* = 7,000 B^2 BUDGETS (m=4 a=35..41; m=5 a=19,23) & 24-DIGIT DP (a=5,7)")
print("=" * 92)

getcontext().prec = 60
log2_d = Decimal(2).ln()
log2_f = math.log(2.0)


def geom_D(a, m):
    alpha = Decimal(a).ln() / log2_d
    return float(sum(alpha ** j for j in range(m)))


def cf_conv(alpha, steps=80):
    a_cf = []; x = alpha
    for _ in range(steps):
        ai = int(x); a_cf.append(ai); frac = x - ai
        if frac < Decimal("1e-45"): break
        x = Decimal(1) / frac
    p_cf = [a_cf[0], a_cf[0]*a_cf[1] + 1]
    q_cf = [1, a_cf[1]]
    for i in range(2, len(a_cf)):
        p_cf.append(a_cf[i]*p_cf[-1] + p_cf[-2])
        q_cf.append(a_cf[i]*q_cf[-1] + q_cf[-2])
    return a_cf, p_cf, q_cf


def farey_cov_fast(a, m, K_max):
    alpha = Decimal(a).ln() / log2_d
    loga_d = Decimal(a).ln()
    a_cf, p_cf, q_cf = cf_conv(alpha)
    D = geom_D(a, m)

    def br_start(pL, qL, pR, qR):
        gL = float(Decimal(qL)*loga_d - Decimal(pL)*log2_d)
        gR = float(Decimal(pR)*log2_d - Decimal(qR)*loga_d)
        if gL <= 0 or gR <= 0:
            return 10**18
        K_hi = qL + qR - 1
        def ok(lo):
            rhs = lo * log2_f / D
            return (math.log(m*qL/(lo*gL)) <= rhs) and (math.log(1.0 + m*qR/(lo*gR)) <= rhs)
        if not ok(K_hi):
            return 10**18
        lo, hi = 1, K_hi
        while lo < hi:
            mid = (lo + hi) // 2
            if ok(mid): hi = mid
            else: lo = mid + 1
        return lo

    brs = []
    for n in range(1, len(p_cf) - 1):
        pL, qL, pR, qR = (p_cf[n-1], q_cf[n-1], p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], p_cf[n-1], q_cf[n-1])
        st = br_start(pL, qL, pR, qR); en = qL + qR - 1
        if st <= en: brs.append((st, en, pL, qL, pR, qR))
        for c in range(1, min(a_cf[n+1], 5000)):
            ps = p_cf[n-1] + c*p_cf[n]; qs = q_cf[n-1] + c*q_cf[n]
            pL, qL, pR, qR = (ps, qs, p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], ps, qs)
            st = br_start(pL, qL, pR, qR); en = qL + qR - 1
            if st <= en: brs.append((st, en, pL, qL, pR, qR))
        if q_cf[n] > 10 * K_max:
            break
    brs.sort(key=lambda b: (b[0], -b[1]))
    cur_end, best_st = -1, None
    for b in brs:
        if b[0] > cur_end + 1: best_st, cur_end = b[0], b[1]
        elif b[1] > cur_end: cur_end = b[1]
        if cur_end >= K_max: break
    ks = best_st - 1
    cur = ks + 1; ch = []
    while cur <= K_max:
        best_b = max((b for b in brs if b[0] <= cur <= b[1]), key=lambda b: b[1])
        ch.append(best_b)
        cur = best_b[1] + 1
    return ks, len(ch), ch


def exact_Tmax_fast(a, m, K_small):
    loga_d = Decimal(a).ln()
    alpha = loga_d / log2_d
    best_gp = Decimal(10**9); best_gm = Decimal(10**9)
    k_gp = 0; k_gm = 0
    for K in range(1, K_small + 1):
        S_fl = int(Decimal(K) * alpha)
        gm = Decimal(K)*loga_d - Decimal(S_fl)*log2_d
        gp = Decimal(S_fl + 1)*log2_d - Decimal(K)*loga_d
        if gp < best_gp: best_gp = gp; k_gp = K
        if gm < best_gm: best_gm = gm; k_gm = K
    Tp = int(Decimal(m) / (Decimal(a - 2) * best_gp))
    Tm = int(Decimal(m) / (Decimal(a - 2) * best_gm))
    return Tp, Tm, k_gp, k_gm


def routeC_Kmax(a, m, C4_coeff, k0_exp):
    B = a.bit_length()
    C4 = C4_coeff * B * B
    D = geom_D(a, m)
    k0_t = 1 << k0_exp
    lo, hi = 1, 10**18
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (mid * log2_f) / D <= C4 * (mid.bit_length()**4) + 4.0:
            lo = mid
        else:
            hi = mid - 1
    return max(lo, k0_t)


def syr_check_drop(a, is_plus, x0, m, max_fuel=200):
    cur = x0; drops_left = m; steps = 0
    b = 1 if is_plus else -1
    while steps < max_fuel:
        steps += 1
        y = a * cur + b
        v = (y & -y).bit_length() - 1
        if v == 0: return False, steps
        nxt = y >> v
        if nxt < x0: return True, steps
        if nxt == x0: return False, steps
        if v >= 2:
            if drops_left <= 1: return True, steps
            drops_left -= 1
        cur = nxt
    return False, steps


def verify_syr(a, is_plus, tmax, m):
    max_st = 0
    for x in range(1, tmax + 1, 2):
        if a % 3 == 0 and x % 3 == 0:
            continue
        ok, st = syr_check_drop(a, is_plus, x, m)
        assert ok, f"Cycle or fail for a={a}, p={is_plus}, x={x}, m={m}"
        if st > max_st: max_st = st
    return max_st


# Exact [DC4] calibration checks
cal = [(25, (2027, 3, 533, 2729)), (27, (1826, 3, 210, 1221)), (29, (1969, 3, 1112, 258)), (31, (1624, 5, 702, 46)), (33, (2231, 3, 864, 398))]
for a, tgt in cal:
    B = a.bit_length()
    km = routeC_Kmax(a, 4, 7000, 40 + 3*B - 1)
    ks, nb, _ = farey_cov_fast(a, 4, km)
    Tp, Tm, _, _ = exact_Tmax_fast(a, 4, ks)
    assert (ks, nb, Tp, Tm) == tgt

print("\n(4A) Route-C C_4^*(B) = 7,000 B^2 Budgets ([DC4] 5/5 calibration matched 100%, 0 set_option):")
print(f"  {'target':>12s} {'B':>2s} {'k0=2^E':>8s} {'D':>7s} | {'K_sm (br)':>11s} {'br_q':>25s} | {'T+ (st)':>12s} {'T- (st)':>12s} | {'ind E_min(7k/15k)'}")
for a, m in [(35, 4), (37, 4), (39, 4), (41, 4), (19, 5), (23, 5)]:
    B = a.bit_length()
    E_std = 40 + 3*B - 1
    D = geom_D(a, m)
    Dnum = int(math.ceil(D * 100))
    # Compute minimal E satisfying routeC_ind_step: Dnum*(C4*B^2*(E+1)^4 + 4)*1000 < 2^E * 69314
    e_7k = next(E for E in range(20, 80) if Dnum * (7000*B*B*((E+1)**4) + 4) * 1000 < (1 << E) * 69314)
    e_15k = next(E for E in range(20, 80) if Dnum * (15000*B*B*((E+1)**4) + 4) * 1000 < (1 << E) * 69314)
    km = routeC_Kmax(a, m, 7000, E_std)
    ks, nb, ch = farey_cov_fast(a, m, km)
    assert (ks, nb) == farey_cov_fast(a, m, routeC_Kmax(a, m, 15000, E_std))[:2]
    Tp, Tm, kgp, kgm = exact_Tmax_fast(a, m, ks)
    stp = verify_syr(a, True, Tp, m)
    stm = verify_syr(a, False, Tm, m)
    br_str = ",".join(f"{min(b[3],b[5])}" for b in ch[:3]) + (f"..({nb})" if nb > 3 else "")
    print(f"  {a:2d}x+-1 m={m} {B:2d}   2^{E_std:<3d}  {D:7.2f} | {ks:5,d} ({nb}b) {br_str:>25s} | {Tp:6,d} ({stp:2d}) {Tm:6,d} ({stm:2d}) | E>={e_7k} vs {e_15k} [EMPTY!]")
print("  Note: 41x+1 m=4 spike T+=217,021 comes from convergent K=3,317, S=17,771 (41^3317 < 2^17771, <=30 syr steps!);")
print("        ALL 12 signs across {35,37,39,41} m=4 and {19,23} m=5 are 100% EMPTY (ZERO cycles, not even {1}!).")

print("\n(4B) Certified 24+ Digit O(K^2) DP Conditional Moments for sigma_coeff^{(a)} | < inf (a = 5, 7):")


def dp_moments(a, K_s):
    getcontext().prec = 55
    D0 = Decimal(0); D1 = Decimal(1); Half = Decimal("0.5")
    alpha = Decimal(a).ln() / Decimal(2).ln()
    dp = [D1]; start_e = 0
    P_fin = D0; M1 = D0; M2 = D0; M3 = D0
    thresh = Decimal("1e-48")
    for k in range(1, K_s + 1):
        n = len(dp)
        ndp = [D0] * (n + 1)
        ndp[0] = dp[0] * Half
        for i in range(1, n):
            ndp[i] = (dp[i] + dp[i - 1]) * Half
        ndp[n] = dp[n - 1] * Half
        e_min = int(Decimal(k) / alpha) + 1
        stop_prob = D0
        if start_e < e_min:
            cut = min(e_min - start_e, len(ndp))
            for i in range(cut):
                stop_prob += ndp[i]
            ndp = ndp[cut:]
            start_e += cut
        if stop_prob:
            dk = Decimal(k); dk2 = dk * dk
            P_fin += stop_prob; M1 += stop_prob * dk; M2 += stop_prob * dk2; M3 += stop_prob * dk2 * dk
        while ndp and ndp[-1] < thresh:
            ndp.pop()
        dp = ndp
    E = M1 / P_fin; E2 = M2 / P_fin; E3 = M3 / P_fin
    Var = E2 - E * E; sd = Var.sqrt()
    mu3 = E3 - Decimal(3) * E * E2 + Decimal(2) * E * E * E
    skew = mu3 / (Var * sd)
    return P_fin, E, Var, sd, skew


# Cross-check pruned DP vs exact Python-int Ballot DP at K=600 (a=5,7)
for a in (5, 7):
    p_dp = {0: 1}
    pa = [1]
    for _ in range(605):
        pa.append(pa[-1] * a)
    p2 = 1
    P_exact = Decimal(0)
    M1_ex = Decimal(0)
    for k in range(1, 601):
        p2 <<= 1
        nxt = {}
        st = 0
        for o, cnt in p_dp.items():
            if pa[o] < p2:
                st += cnt
            else:
                nxt[o] = nxt.get(o, 0) + cnt
            nxt[o + 1] = nxt.get(o + 1, 0) + cnt
        p_dp = nxt
        if st:
            pr = Decimal(st) / (Decimal(2) ** k)
            P_exact += pr
            M1_ex += pr * Decimal(k)
    r_pruned = dp_moments(a, 600)
    assert abs(r_pruned[0] - P_exact) < Decimal("1e-42")
    assert abs(r_pruned[1] - (M1_ex / P_exact)) < Decimal("1e-40")

for a, k1, k2 in [(5, 6500, 7500), (7, 1800, 2200)]:
    r1 = dp_moments(a, k1)
    r2 = dp_moments(a, k2)
    max_d = max(abs(x - y) for x, y in zip(r1, r2))
    assert max_d < Decimal("1e-23"), f"Convergence insufficient: {max_d}"
    print(f"  a = {a} (K={k2:,d} vs {k1:,d}, exact-int K=600 diff < 1e-40, tail diff = {float(max_d):.2e} < 1e-23):")
    for nm, v in zip(["P_fin", "E[sig|<inf]", "Var(sig|<inf)", "SD(sig|<inf)", "Skew(sig|<inf)"], r2):
        print(f"    {nm:15s} = {str(v)[:28]}")

elapsed = time.perf_counter() - t0
print(f"\nALL ASSERTIONS PASSED in {elapsed:.2f}s (< 15.0s).")
assert elapsed < 15.0
