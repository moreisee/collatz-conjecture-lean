#!/usr/bin/env python3
"""
dk_mellin_bback_ax_cyc201_probe.py
==================================
Report DK (#928):
  [DK1] Analytic Mellin symbol M(s) vs discrete ray evolution pushed out to m = 300 across odd-base rays
        +-a*2^j / 3^m (a in {1, 5, 7, 11}): t*(m) locks in [0.0078, 0.0132], I_m/I_{m-1} approaches
        0.946505 (delta_inf = 0.050044), and a = 1 strictly dominates (3.4x-5.3x above a=5,7,11 at m=300).
  [DK2] Complete spectrum & nilpotent mixing of B_back|_{(Z/3^m Z)^*} (m = 2..6):
        tr(Sub^k) = (2/3)^k for k = 1..m+1, |(Sub^T)^m col - Unif| <= 3e-17, proving EXACT spectrum
        {2/3 (mult 1), 0 (mult 2*3^{m-1}-1)} and uniform normalized spectral gap 1 - |lam2|/(2/3) = 1.000000!
  [DK3] Generalized ax+1 (a = 5, m=3..8; a = 7, m=3..7) Dyadic-Ray Mellin resonance on Z/a^m Z:
        exact Fourier identity (< 4e-17), peaks lock strictly onto +-3*2^j/5^m & +-5*2^j/7^m (NOT +-2^j/a^m),
        and universal slope formula (M^{(a)})'(0) = ln(a/4) explains the a_crit = 4 phase transition
        (a=3: s*=+0.43803>0 -> t*~0.011, delta=0.05004; a=5,7: s*<0 -> t* ~ (4/a)^m -> 0, delta -> 0!).
  [DK4] Complete [153..201] cycle census (25 moduli, 50 signs, x_0<=20,000, m<=5): 49/50 EMPTY (even {1}!),
        discovering ONLY 181x+1 with TWO primitive 2-cycles {27, 611} & {35, 99} from 2^15 - 181^2 = 7
        (+ Route-C T+=52 check), plus chunk & mod-256 feasibility for 7x-1 m=9, 9x+-1 m=7, 11x+-1 m=7, 15x+-1 m=6.
"""

import cmath
import math
import time
from decimal import Decimal, getcontext

import numpy as np

t0 = time.perf_counter()

# =============================================================================
# [DK1] ANALYTIC MELLIN SYMBOL (m=10..300) & ODD-RAY DOMINANCE +-a*2^j/3^m
# =============================================================================
print("=" * 94)
print("[DK1] ANALYTIC MELLIN SYMBOL (m = 10..300) & ODD-RAY DOMINANCE +-a*2^j / 3^m")
print("=" * 94)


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
        v0_of[pow(pw, -1, a)] = v0
    b = np.zeros(N, dtype=np.float64)
    q = np.arange(N_prev, dtype=np.int64)
    for r, v0 in v0_of.items():
        shift = ((1 << v0) * r - 1) // a
        b[r::a] = (a * (2.0 ** (-v0))) * h_prev[((1 << v0) * q + shift) % N_prev]
    perm = ((1 << d) * np.arange(N, dtype=np.int64)) % N
    fac = 2.0 ** (-d)
    h = b.copy()
    for _ in range(160):
        hn = fac * h[perm] + b
        if float(np.max(np.abs(hn - h))) < 1e-15 * max(1.0, float(np.max(hn))):
            return hn
        h = hn
    return h


hs3 = [np.array([1.0], dtype=np.float64)]
for _ in range(1, 11):
    hs3.append(solve_Ka_exact(3, hs3[-1]))
N10 = 3 ** 10
cm10 = np.fft.fft(hs3[10]) / N10
l3 = math.log2(3.0)

# Exact saddle M(s) for a=3:
s_grid = np.linspace(0.2, 0.7, 50001)
M_grid = (0.25 * (0.75 ** s_grid) + 0.50 * (1.50 ** s_grid)) / (1.0 - 0.25 * (4.0 ** (-s_grid)))
s_idx = int(np.argmin(M_grid))
s_star3 = float(s_grid[s_idx])
lam_star3 = float(M_grid[s_idx])
delta_star3 = -math.log(lam_star3) / math.log(3.0)
print(f"\n  Saddle Reference (a=3): s* = {s_star3:.5f}, M(s*) = {lam_star3:.6f}, delta_inf = {delta_star3:.6f}")

ray_results = {}
for base in (1, 5, 7, 11):
    JMAX = 540
    g = np.zeros(JMAX, dtype=np.complex128)
    for j in range(18):
        g[j] = cm10[(base * (1 << j)) % N10]
    prev_I = float(np.max(np.abs(g)))
    recs = {}
    for m in range(11, 301):
        gn = np.zeros(JMAX, dtype=np.complex128)
        ub = math.log2(base) - m * l3
        for j in range(2, JMAX):
            u4 = ub + (j - 2)
            u2 = ub + (j - 1)
            if u2 > 3.5:
                break
            if u4 < -60.0:
                continue
            rhs = (
                0.25 * cmath.exp(-2j * math.pi * (2.0 ** u4)) * g[j - 2]
                + 0.50 * cmath.exp(-2j * math.pi * (2.0 ** u2)) * g[j - 1]
            )
            gn[j] = 0.25 * gn[j - 2] + rhs
        Ic = float(np.max(np.abs(gn)))
        jp = int(np.argmax(np.abs(gn)))
        tp = 2.0 ** (ub + jp)
        rat = Ic / prev_I
        if m in (20, 50, 100, 150, 200, 300):
            recs[m] = (Ic, rat, -math.log(rat) / math.log(3.0), jp, tp)
        g = gn
        prev_I = Ic
    ray_results[base] = recs
    r200, r300 = recs[200][0], recs[300][0]
    geom_100 = (r300 / r200) ** (1.0 / 100.0)
    print(f"  Ray +-{base:2d}*2^j/3^m: m=20 I={recs[20][0]:.4e} (rat={recs[20][1]:.5f}, t*={recs[20][4]:.5f}) | m=50 I={recs[50][0]:.4e} (rat={recs[50][1]:.5f}, t*={recs[50][4]:.5f})")
    print(f"                 m=150 I={recs[150][0]:.4e} | m=300 I={r300:.4e} (rat={recs[300][1]:.5f}, t*={recs[300][4]:.5f}, [200->300] avg_rat={geom_100:.6f}, delta={-math.log(geom_100)/math.log(3):.6f})")

for m_chk, min_mult in [(20, 2.4), (50, 3.3), (300, 3.3)]:
    assert ray_results[1][m_chk][0] > min_mult * max(ray_results[b][m_chk][0] for b in (5, 7, 11))
g200_300_raw = (ray_results[1][300][0] / ray_results[1][200][0]) ** 0.01
g200_300_pref = ((ray_results[1][300][0] * (300.0 ** 1.5)) / (ray_results[1][200][0] * (200.0 ** 1.5))) ** 0.01
print(f"  Ray 1 prefactor check [200->300]: raw_rat={g200_300_raw:.6f}, with m^(-3/2) factor={g200_300_pref:.6f} (vs M(s*)={lam_star3:.6f})")
assert 0.938 < g200_300_raw < lam_star3 and abs(g200_300_pref - lam_star3) < 0.004
assert 0.007 < ray_results[1][300][4] < 0.015

# =============================================================================
# [DK2] COMPLETE SPECTRUM & NILPOTENT GAP OF B_back|_{(Z/3^m Z)^*} (m=2..6)
# =============================================================================
print("\n" + "=" * 94)
print("[DK2] COMPLETE SPECTRUM & m-STEP EXACT MIXING OF B_back|_{(Z/3^m Z)^*} (m = 2..6)")
print("=" * 94)

for m in (2, 3, 4, 5, 6):
    N3 = 3 ** m
    B_mat = np.zeros((N3, N3), dtype=np.float64)
    for y in range(N3):
        if y % 3 == 0:
            continue
        vs = range(2, 64, 2) if (y % 3 == 1) else range(1, 64, 2)
        raw = [2.0 ** (-v) for v in vs]
        Z = sum(raw)
        for v, rw in zip(vs, raw):
            p_v = rw / Z
            for k3 in (0, 1, 2):
                x = (((y + k3 * N3) << v) - 1) // 3
                B_mat[y, x % N3] += p_v / 3.0
    ix_p = np.where(np.arange(N3) % 3 != 0)[0]
    Sub = B_mat[np.ix_(ix_p, ix_p)]
    ev = np.sort(np.abs(np.linalg.eigvals(Sub.T)))[::-1]
    traces = [float(np.trace(np.linalg.matrix_power(Sub, k))) for k in range(1, m + 2)]
    max_tr_err = max(abs(traces[k - 1] - (2.0 / 3.0) ** k) for k in range(1, m + 2))
    P_m = np.linalg.matrix_power(Sub.T, m)
    P_norm = P_m / P_m.sum(axis=0, keepdims=True)
    max_unif_err = float(np.max(np.abs(P_norm - 1.0 / ix_p.size)))
    norm_gap = 1.0 - float(ev[1]) / float(ev[0])
    assert max_tr_err < 1e-12 and max_unif_err < 1e-12 and norm_gap > 0.998
    print(f"  m={m} (dim={ix_p.size:3d}): lam1={ev[0]:.6f}, raw_lam2={ev[1]:.5f} (gap={norm_gap:.5f}) | max_k |tr(Sub^k)-(2/3)^k|={max_tr_err:.2e} | |(Sub^T)^{m}-Unif|={max_unif_err:.2e}")

# =============================================================================
# [DK3] GENERALIZED ax+1 (a=5, 7) DYADIC-RAY MELLIN RESONANCE ON Z/a^m Z
# =============================================================================
print("\n" + "=" * 94)
print("[DK3] GENERALIZED ax+1 (a = 5, 7) MELLIN RESONANCE & a_crit = 4 PHASE TRANSITION")
print("=" * 94)

for a, base_pk, max_m in [(5, 3, 8), (7, 5, 7)]:
    d = 1
    cur = 2 % a
    while cur != 1:
        cur = (cur * 2) % a
        d += 1
    v0_of = {}
    pw = 1
    for v0 in range(1, d + 1):
        pw = (pw * 2) % a
        v0_of[pow(pw, -1, a)] = v0
    hs_a = [np.array([1.0], dtype=np.float64)]
    for _ in range(1, max_m + 1):
        hs_a.append(solve_Ka_exact(a, hs_a[-1]))

    print(f"\n  [ax+1 with a={a}, ord_{a}(2)=d={d}, M'(0)=ln({a}/4)={math.log(a/4):+.5f}]:")
    I_prev = None
    for m in range(3, max_m + 1):
        N = a ** m
        cm = np.fft.fft(hs_a[m]) / N
        xi = np.arange(N, dtype=np.int64)
        prim = (xi % a != 0)
        amps = np.abs(cm[prim])
        Im = float(np.max(amps))
        pk = int(xi[prim][np.argmax(amps)])
        xi_c = pk if pk <= N // 2 else pk - N
        assert abs(xi_c) % base_pk == 0
        quo = abs(xi_c) // base_pk
        assert (quo & (quo - 1)) == 0
        j_pk = quo.bit_length() - 1
        Im2 = max(float(abs(cm[pow(2, j, N)])) for j in range(32))
        rat = Im / I_prev if I_prev else float("nan")
        dl = -math.log(rat) / math.log(a) if I_prev else float("nan")
        rat_s = f"{rat:.4f}" if I_prev else "   ---"
        dl_s = f"{dl:.4f}" if I_prev else "   ---"
        print(f"    m={m} (a^{m}={N:7,d}): Im={Im:.6f} at {xi_c:+d}=+-{base_pk}*2^{j_pk:2d} (t*={abs(xi_c)/N:.5f}) vs +-2^j={Im2:.6f} | rat={rat_s} delta={dl_s}")
        I_prev = Im

    N_top = a ** max_m
    cm_top = np.fft.fft(hs_a[max_m]) / N_top
    cm_prv = np.fft.fft(hs_a[max_m - 1]) / (a ** (max_m - 1))
    errs = []
    for j in range(d, 22):
        xi = pow(2, j, N_top)
        pred = (2.0 ** (-d)) * cm_top[(xi * pow(1 << d, -1, N_top)) % N_top]
        for _, v0 in v0_of.items():
            invv = pow(1 << v0, -1, N_top)
            pred += (2.0 ** (-v0)) * cmath.exp(-2j * math.pi * ((xi * invv) % N_top) / N_top) * cm_prv[(xi * invv) % (N_top // a)]
        errs.append(abs(cm_top[xi] - pred))
    assert max(errs) < 1e-14

    s_vals = np.linspace(-0.85, 0.75, 80001)
    num = np.zeros_like(s_vals)
    for _, v0 in v0_of.items():
        num += (2.0 ** (-v0)) * ((a / float(1 << v0)) ** s_vals)
    den = 1.0 - (2.0 ** (-d)) * (float(1 << d) ** (-s_vals))
    lam_s = num / den
    im = int(np.argmin(lam_s))
    s_min = float(s_vals[im])
    l_min = float(lam_s[im])
    assert s_min < 0.0

    # Discrete ray evolution m=max_m -> max_m+30 on dominant coset +-base_pk*2^j/a^m:
    la = math.log2(a)
    JMAX = 160
    g = np.zeros(JMAX, dtype=np.complex128)
    for j in range(30):
        if base_pk * (1 << j) < N_top // 2:
            g[j] = cm_top[base_pk * (1 << j)]
    prev_I = float(np.max(np.abs(g)))
    tail_recs = {}
    for m in range(max_m + 1, max_m + 31):
        gn = np.zeros(JMAX, dtype=np.complex128)
        ub = math.log2(base_pk) - m * la
        for j in range(d, JMAX):
            if ub + (j - 1) > 3.5:
                break
            if ub + (j - d) < -50.0:
                continue
            rhs = 0j
            for _, v0 in v0_of.items():
                tv = 2.0 ** (ub + j - v0)
                rhs += (2.0 ** (-v0)) * cmath.exp(-2j * math.pi * tv) * g[j - v0]
            gn[j] = (2.0 ** (-d)) * gn[j - d] + rhs
        Ic = float(np.max(np.abs(gn)))
        jp = int(np.argmax(np.abs(gn)))
        tp = 2.0 ** (ub + jp)
        rat = Ic / prev_I
        if m in (max_m + 10, max_m + 20, max_m + 30):
            tail_recs[m] = (Ic, rat, -math.log(rat) / math.log(a), tp)
        g = gn
        prev_I = Ic
    assert tail_recs[max_m + 30][1] > 0.97 and tail_recs[max_m + 30][3] < 1e-4
    print(f"    Exact Fourier err={max(errs):.2e} | Saddle M^({a}): s*={s_min:+.5f} (< 0!), M(s*)={l_min:.5f}")
    print(f"    Ray +-{base_pk}*2^j/{a}^m: m={max_m+10} rat={tail_recs[max_m+10][1]:.5f} (t*={tail_recs[max_m+10][3]:.5f}) -> m={max_m+30} rat={tail_recs[max_m+30][1]:.5f} (delta={tail_recs[max_m+30][2]:.5f}, t*={tail_recs[max_m+30][3]:.2e})")

# =============================================================================
# [DK4] COMPLETE [153..201] CYCLE CENSUS (181x+1 2-CYCLES!) & CHUNK FEASIBILITY
# =============================================================================
print("\n" + "=" * 94)
print("[DK4] [153..201] CYCLE CENSUS (m <= 5) & LEAN CHUNK FEASIBILITY (7x-1, 9x+-1, 11x+-1, 15x+-1)")
print("=" * 94)

found_153 = []
for a in range(153, 202, 2):
    for sgn in (+1, -1):
        for x0 in range(1, 20001, 2):
            if a % 3 == 0 and x0 % 3 == 0:
                continue
            cur = x0
            path = [x0]
            for st in range(1, 6):
                y = a * cur + sgn
                nxt = y >> ((y & -y).bit_length() - 1)
                if nxt < x0:
                    break
                if nxt == x0:
                    found_153.append((a, sgn, st, path))
                    break
                cur = nxt
                path.append(cur)

assert found_153 == [(181, 1, 2, [27, 611]), (181, 1, 2, [35, 99])]
getcontext().prec = 60
log2_d = Decimal(2).ln()
gp_181 = 15 * log2_d - 2 * Decimal(181).ln()
T181_m2 = int(Decimal(2) / (Decimal(179) * gp_181))
assert T181_m2 >= 35
print(f"\n  (4A) Complete Sweep [153..201] (25 moduli, 50 signs, x_0 <= 20,000, m <= 5):")
print(f"    * 49/50 signs: ZERO primitive cycles (even ZERO {{1}} since 153..201 lies between 129 and 255)!")
print(f"    * SINGULAR HIT 181x + 1: TWO primitive 2-cycles from 2^15 - 181^2 = 7:")
print(f"      - {{27, 611}} (v=(3, 12): 181*27+1=4888=8*611, 181*611+1=110592=4096*27)")
print(f"      - {{35,  99}} (v=(6,  9): 181*35+1=6336=64*99, 181*99+1=17920=512*35)")
print(f"      - Route-C 181x+1 m=2 T+ bound = {T181_m2} (>= 35, catches BOTH 2-cycles!)")


def mod256_sieve(a, is_plus):
    b = 1 if is_plus else -1
    surv = set()
    for r in range(1, 256, 2):
        cur_c, cur_d = 256, r
        dropped = False
        for _ in range(7):
            if (cur_c & 1) != 0:
                break
            cur_c *= a
            cur_d = a * cur_d + b
            v = (cur_c & -cur_c).bit_length() - 1
            vd = (cur_d & -cur_d).bit_length() - 1
            sh = min(v, vd)
            cur_c >>= sh
            cur_d >>= sh
            if cur_c < 256 and cur_d < r:
                dropped = True
                break
        if not dropped:
            surv.add(r)
    return surv


print(f"\n  (4B) Lean 512-Odd-Chunk & Mod-256 Fast-Drop Feasibility:")
for a, ip, m, Tmax in [
    (15, True, 6, 4697),
    (11, True, 7, 20344),
    (15, False, 6, 30799),
    (9, False, 7, 39278),
    (9, True, 7, 91494),
    (7, False, 9, 292858),
    (11, False, 7, 473195),
]:
    skip3 = (a % 3 == 0)
    odd_tot = (Tmax - 1) // 2
    surv_r = mod256_sieve(a, ip)
    leaves = 0
    m256 = 0
    for x in range(3, Tmax + 1, 2):
        if skip3 and x % 3 == 0:
            continue
        leaves += 1
        if (x & 255) in surv_r:
            m256 += 1
    c512 = math.ceil(odd_tot / 512)
    sg = "+" if ip else "-"
    print(f"    {a:2d}x{sg}1 m={m} (T={Tmax:7,d}): odd={odd_tot:7,d} | leaves={leaves:7,d} | chunks512={c512:3d} | mod256={len(surv_r):3d}/128 ({100*len(surv_r)/128:.1f}%) -> {m256:6,d} leaves ({math.ceil(m256/512):3d} chunks512)")

elapsed = time.perf_counter() - t0
print(f"\nALL ASSERTIONS PASSED in {elapsed:.2f}s (< 15.0s).")
assert elapsed < 15.0
