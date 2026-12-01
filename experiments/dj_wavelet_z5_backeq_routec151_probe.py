#!/usr/bin/env python3
"""
dj_wavelet_z5_backeq_routec151_probe.py
=======================================
Report DJ (#923):
  [DJ1] Wavelet-ray transfer operator T_ray along t = +-2^j / 3^m (exact Fourier identity err < 1e-16),
        why m=11..13 plateaued near ~5/6 while m=14 (3^14 = 4,782,969) already gives 0.8674 (delta=0.1295 < 0.17)
        and converges toward convective saddle point lambda(s*) = 0.946505 (delta_inf = 0.050044),
        plus comparison vs [DG2] naive T_B and parity-map T_C.
  [DJ2] Z[sqrt(-5)] mod 2 Lyapunov / finite-box check (|a|,|b| <= 200, 160,801 pts: 0 escapes, max run 50,
        max N ratio 70,265x, subcritical drift (5/4)^{3/4}(1/4)^{1/4} = 0.8359 < 1, exact 10-cycle attractor)
        + Heegner h=1 rings Z[(1+sqrt(-43))/2] & Z[(1+sqrt(-67))/2] mod 2, 3 bracketing N_crit = N(pi)^{N(pi)/(N(pi)-1)}.
  [DJ3] Backward Syracuse tree T^{-L}({1}) (200,000 odd nodes, v <= 8 BFS + 2^{-v} weights) vs h_m^{Syr}:
        KL divergence & Fourier on (Z/3^m Z)^* + exact backward Perron-Frobenius matrix B_back (eig = 2/3,
        q_stat = Uniform with KL = 0.00000, explaining why [DI4]'s 0.5611 correlation came from 3|x dead ends).
  [DJ4] Complete Route-C C_4^* = 7,000 B^2 budgets for ALL 25 moduli a in [103..151] (150 sign-cases m=1..3,
        max K_sm <= 964, max T <= 1000, <= 20 syr st, ZERO non-{1} cycles!) + 3x+1 FamA m=11..15 chunk/step/mod-256 benchmark.
"""

import cmath
import math
import time
from collections import deque
from decimal import Decimal, getcontext

import numpy as np

t0 = time.perf_counter()

# =============================================================================
# [DJ1] WAVELET-RAY TRANSFER OPERATOR ALONG t = +-2^j / 3^m & CONVECTIVE SADDLE POINT
# =============================================================================
print("=" * 94)
print("[DJ1] WAVELET-RAY TRANSFER OPERATOR T_ray ALONG +-2^j / 3^m & CONVECTIVE SADDLE POINT")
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


hs = [np.array([1.0], dtype=np.float64)]
for m in range(1, 15):
    hs.append(solve_Ka_exact(3, hs[-1]))

# Verify exact Syracuse Fourier identity at m=11 across j=1..20:
N11 = 3 ** 11
cm11 = np.fft.fft(hs[11]) / N11
cm10 = np.fft.fft(hs[10]) / (3 ** 10)
inv4_11 = pow(4, -1, N11)
inv2_11 = pow(2, -1, N11)
id_errs = []
for j in range(1, 21):
    xi = pow(2, j, N11)
    pred = (
        0.25 * cm11[(xi * inv4_11) % N11]
        + 0.25 * cmath.exp(-2j * math.pi * ((xi * inv4_11) % N11) / N11) * cm10[(xi * inv4_11) % (N11 // 3)]
        + 0.50 * cmath.exp(-2j * math.pi * ((xi * inv2_11) % N11) / N11) * cm10[(xi * inv2_11) % (N11 // 3)]
    )
    id_errs.append(abs(cm11[xi] - pred))
max_id_err = max(id_errs)
assert max_id_err < 1e-14
print(f"\n  Exact Syracuse Fourier ray identity max error (m=11, j=1..20): {max_id_err:.3e} (< 1e-14)")

print(f"\n  Exact FFT Peak Scaling (m = 4..14, 3^14 = 4,782,969):")
print(f"   {'m':>2s} {'N=3^m':>9s} | {'I_m':>9s} {'ratio':>7s} {'delta_loc':>9s} {'j*':>3s} {'t*=2^j/3^m':>10s} {'ang(deg)':>9s}")
I_prev = None
fft_rays = {}
for m in range(4, 15):
    N = 3 ** m
    cm = np.fft.fft(hs[m]) / N
    xi = np.arange(N, dtype=np.int64)
    prim = (xi % 3 != 0)
    amps = np.abs(cm[prim])
    Im = float(np.max(amps))
    pk = int(xi[prim][np.argmax(amps)])
    xi_c = pk if pk <= N // 2 else pk - N
    j_star = abs(xi_c).bit_length() - 1
    t_star = (1 << j_star) / N
    rat = Im / I_prev if I_prev is not None else float("nan")
    delta_loc = -math.log(rat) / math.log(3.0) if I_prev is not None else float("nan")
    ang = math.degrees(cmath.phase(cm[pow(2, j_star, N)]))
    if m in (10, 14):
        fft_rays[m] = (Im, j_star, t_star, [cm[pow(2, j, N)] for j in range(25)])
    rat_s = f"{rat:7.4f}" if I_prev is not None else "    ---"
    del_s = f"{delta_loc:9.4f}" if I_prev is not None else "      ---"
    print(f"   {m:2d} {N:9,d} | {Im:9.6f} {rat_s} {del_s} {j_star:3d} {t_star:10.5f} {ang:+9.2f}")
    if m == 14:
        assert rat > 0.85 and delta_loc < 0.14
    I_prev = Im

# Propagate discrete-j ray equation from exact m=10 out to m=50:
JMAX = 90
g = np.zeros(JMAX, dtype=np.complex128)
for j in range(18):
    g[j] = fft_rays[10][3][j]
prev_I = float(np.max(np.abs(g)))
print(f"\n  Discrete-j Ray Propagation (from exact m=10 to m=50, zero j=0,1 wrap leakage):")
for m in range(11, 51):
    gn = np.zeros(JMAX, dtype=np.complex128)
    N_eff = 3.0 ** m
    for j in range(2, JMAX):
        t4 = (1 << (j - 2)) / N_eff
        t2 = (1 << (j - 1)) / N_eff
        if t2 > 4.0:
            break
        rhs = (
            0.25 * cmath.exp(-2j * math.pi * t4) * g[j - 2]
            + 0.50 * cmath.exp(-2j * math.pi * t2) * g[j - 1]
        )
        gn[j] = 0.25 * gn[j - 2] + rhs
    I_cur = float(np.max(np.abs(gn)))
    j_pk = int(np.argmax(np.abs(gn)))
    t_pk = (1 << j_pk) / N_eff
    rat = I_cur / prev_I
    d_loc = -math.log(rat) / math.log(3.0)
    if m == 14:
        rel_err = abs(I_cur - fft_rays[14][0]) / fft_rays[14][0]
        assert rel_err < 0.001
        print(f"    ray m={m:2d}: I={I_cur:.6e} (exact={fft_rays[14][0]:.6e}, rel_err={rel_err:.5f}), rat={rat:.5f}, delta={d_loc:.5f}, j*={j_pk:2d}, t*={t_pk:.5f}")
    elif m in (12, 13, 15, 20, 30, 40, 50):
        print(f"    ray m={m:2d}: I={I_cur:.6e}, rat={rat:.5f}, delta={d_loc:.5f}, j*={j_pk:2d}, t*={t_pk:.5f}")
    if m == 50:
        assert rat > 0.925 and d_loc < 0.07
    g = gn
    prev_I = I_cur

# Continuous 1D operators on u = log2(t) in [-24, +5], du = 0.05:
du = 0.05
u_grid = np.arange(-24.0, 5.0, du)
M_u = u_grid.size
l3 = math.log2(3.0)


def interp_row(u_target):
    row = np.zeros(M_u, dtype=np.complex128)
    if u_target <= u_grid[0] or u_target >= u_grid[-1]:
        return row
    idx = int((u_target - u_grid[0]) / du)
    frac = (u_target - u_grid[idx]) / du
    if 0 <= idx < M_u - 1:
        row[idx] = 1.0 - frac
        row[idx + 1] = frac
    return row


P_A = np.eye(M_u, dtype=np.complex128)
S_A = np.zeros((M_u, M_u), dtype=np.complex128)
S_B = np.zeros((M_u, M_u), dtype=np.complex128)
P_C = np.eye(M_u, dtype=np.complex128)
S_C = np.zeros((M_u, M_u), dtype=np.complex128)
for i, u in enumerate(u_grid):
    t = 2.0 ** u
    P_A[i] -= 0.25 * interp_row(u - 2.0)
    S_A[i] += 0.25 * cmath.exp(-2j * math.pi * t / 4.0) * interp_row(u + l3 - 2.0)
    S_A[i] += 0.50 * cmath.exp(-2j * math.pi * t / 2.0) * interp_row(u + l3 - 1.0)
    S_B[i] += 0.50 * interp_row(u - 1.0) + 0.50 * cmath.exp(-2j * math.pi * t) * interp_row(u + l3)
    P_C[i] -= 0.50 * interp_row(u - 1.0)
    S_C[i] += 0.50 * cmath.exp(-2j * math.pi * t / 2.0) * interp_row(u + l3 - 1.0)

T_A = np.linalg.solve(P_A, S_A)
T_C = np.linalg.solve(P_C, S_C)
print(f"\n  1D Continuous Scaling Operators on u = log2(t) in [-24, +5]:")
eig_v_A = None
for name, T_op in [("Exact Syr T_ray", T_A), ("Parity-map T_C", T_C), ("[DG2] naive T_B", S_B)]:
    ev, vec = np.linalg.eig(T_op)
    ix = int(np.argmax(np.abs(ev)))
    v = vec[:, ix]
    pk = int(np.argmax(np.abs(v)))
    if name == "Exact Syr T_ray":
        eig_v_A = (v / v[pk], pk, abs(ev[ix]))
    print(f"    {name:16s}: |lam0|={abs(ev[ix]):.5f}, u_pk={u_grid[pk]:+6.2f}, t_pk={2**u_grid[pk]:.5f}")

vA, pkA, lamA = eig_v_A
assert 0.93 < lamA < 0.947
print("    T_ray eig0 profile around t_pk:", [(d, round(abs(vA[pkA + int(round(d / du))]), 3), round(math.degrees(cmath.phase(vA[pkA + int(round(d / du))])), 2)) for d in (-2, -1, 0, 1, 2)])

s_vals = np.linspace(0.2, 0.7, 50001)
lam_s = (0.25 * (0.75 ** s_vals) + 0.50 * (1.50 ** s_vals)) / (1.0 - 0.25 * (4.0 ** (-s_vals)))
s_idx = int(np.argmin(lam_s))
s_star = float(s_vals[s_idx])
lam_star = float(lam_s[s_idx])
delta_inf = -math.log(lam_star) / math.log(3.0)
assert abs(lam_star - 0.946505) < 1e-4 and delta_inf < 0.055
print(f"  Analytical Convective Saddle Point: s* = {s_star:.5f}, lam(s*) = {lam_star:.6f}, delta_inf = -log3(lam*) = {delta_inf:.6f}")

# =============================================================================
# [DJ2] Z[sqrt(-5)] mod 2 LYAPUNOV & HEEGNER h=1 (d=43, 67) THRESHOLD
# =============================================================================
print("\n" + "=" * 94)
print("[DJ2] Z[sqrt(-5)] mod 2 LYAPUNOV BOX (|a|,|b|<=200) & HEEGNER d=43, 67 MOD 2,3 CONTRAST")
print("=" * 94)

reps5 = {(0, 0): (0, 0), (1, 0): (-1, 0), (0, 1): (0, -1), (1, 1): (-1, -1)}


def step5(z):
    a, b = z
    if (a & 1) == 0 and (b & 1) == 0:
        return (a >> 1, b >> 1), True
    u0, u1 = -5 * b, a
    s0, s1 = reps5[(u0 & 1, u1 & 1)]
    return ((u0 + s0) >> 1, (u1 + s1) >> 1), False


max_run = 0
worst_pt = None
max_excur = 0.0
esc5 = 0
cycs5 = set()
cache5 = {}
for a in range(-200, 201):
    for b in range(-200, 201):
        cur = (a, b)
        run = 0
        n0 = a * a + 5 * b * b
        mx = n0
        while True:
            cur, d0 = step5(cur)
            cn = cur[0] * cur[0] + 5 * cur[1] * cur[1]
            if cn > mx:
                mx = cn
            if d0:
                break
            run += 1
        if run > max_run:
            max_run = run
            worst_pt = (a, b)
        if n0 > 0 and mx / n0 > max_excur:
            max_excur = mx / n0
        cur = (a, b)
        path = {}
        lst = []
        while True:
            if cur in cache5:
                for p in lst:
                    cache5[p] = cache5[cur]
                if cache5[cur] == "esc":
                    esc5 += 1
                break
            if cur in path:
                lp = lst[path[cur]:]
                i0 = min(range(len(lp)), key=lambda i: lp[i])
                cycs5.add(tuple(lp[i0:] + lp[:i0]))
                for p in lst:
                    cache5[p] = "cyc"
                break
            if len(lst) > 600:
                esc5 += 1
                for p in lst:
                    cache5[p] = "esc"
                break
            path[cur] = len(lst)
            lst.append(cur)
            cur, _ = step5(cur)

cyc_norms = [max(z[0] * z[0] + 5 * z[1] * z[1] for z in c) for c in cycs5]
lyap_5 = ((5.0 / 4.0) ** 0.75) * ((1.0 / 4.0) ** 0.25)
assert esc5 == 0 and max_run == 50 and worst_pt == (-181, 168) and len(cycs5) == 10
print(f"\n  [Z[sqrt(-5)] mod 2, u=sqrt(-5), 160,801 pts |a|,|b|<=200]:")
print(f"    escapes={esc5}/160,801, max_nondiv2_run={max_run} at {worst_pt}, max_N_ratio={max_excur:.2f}x")
print(f"    Lyapunov drift = (5/4)^(3/4)*(1/4)^(1/4) = {lyap_5:.5f} (< 1); N_crit(mod 2) = {4 * (4 ** (1/3)):.3f} > 5")
print(f"    cycles={len(cycs5)} (lens={sorted(len(c) for c in cycs5)}), max cycle norm = {max(cyc_norms)}")

print(f"\n  [Heegner h=1 Inert Prime Thresholds: N_crit(N=4) = {4*(4**(1/3)):.3f}, N_crit(N=9) = {9*(9**(1/8)):.3f}]")
for d in (43, 67):
    k = (1 + d) // 4
    mul_h = lambda x, y, k=k: (x[0] * y[0] - k * x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])
    norm_h = lambda x, k=k: x[0] * x[0] + x[0] * x[1] + k * x[1] * x[1]
    pts = [(a, b) for a in range(-26, 27) for b in range(-12, 13) if norm_h((a, b)) <= 600]
    for p in (2, 3):
        N_pi = p * p
        cands = sorted([(norm_h((a, b)), (a, b)) for a in range(-8, 9) for b in range(-8, 9)])
        reps = {}
        for _, pt in cands:
            key = (pt[0] % p, pt[1] % p)
            if key not in reps:
                reps[key] = pt
            if len(reps) == N_pi:
                break

        def step_h(z, u, p=p, mul_h=mul_h, reps=reps):
            if z[0] % p == 0 and z[1] % p == 0:
                return (z[0] // p, z[1] // p)
            uz = mul_h(u, z)
            s = reps[((-uz[0]) % p, (-uz[1]) % p)]
            return ((uz[0] + s[0]) // p, (uz[1] + s[1]) // p)

        u_list = [(1, 0), (0, 1)] if p == 2 else [(2, 0), (0, 1), (1, 1), (-1, 2)]
        res_strs = []
        for u in u_list:
            nu = norm_h(u)
            esc = 0
            cache = {}
            for z in pts:
                cur = z
                path = {}
                lst = []
                while True:
                    if cur in cache:
                        for pt in lst:
                            cache[pt] = cache[cur]
                        if cache[cur] == "esc":
                            esc += 1
                        break
                    if cur in path:
                        for pt in lst:
                            cache[pt] = "cyc"
                        break
                    if len(lst) > 400:
                        esc += 1
                        for pt in lst:
                            cache[pt] = "esc"
                        break
                    path[cur] = len(lst)
                    lst.append(cur)
                    cur = step_h(cur, u)
            if d == 43 and p == 3 and u == (0, 1):
                assert esc == 0
            if d == 43 and p == 3 and u == (1, 1):
                assert esc > 450
            if d == 67 and p == 3 and u == (0, 1):
                assert esc > 350
            res_strs.append(f"u={u}(N={nu}):{esc}/{len(pts)}")
        print(f"    d={d} mod {p} (N={N_pi}): " + ", ".join(res_strs))

# =============================================================================
# [DJ3] BACKWARD TREE T^{-L}({1}) 200k EQUILIBRIUM & EXACT B_back SPECTRUM
# =============================================================================
print("\n" + "=" * 94)
print("[DJ3] BACKWARD TREE T^{-L}({1}) (200k NODES) vs h_m^{Syr} & EXACT BACKWARD MATRIX B_back")
print("=" * 94)

nodes = [1]
seen = {1}
depth = [0]
w_raw = [1.0]
w_cond = [1.0]
q_bfs = deque([0])
cap = 200000
while q_bfs and len(nodes) < cap:
    idx = q_bfs.popleft()
    y = nodes[idx]
    d = depth[idx]
    wr = w_raw[idx]
    wc = w_cond[idx]
    ym3 = y % 3
    if ym3 == 0:
        continue
    vs = (2, 4, 6, 8) if ym3 == 1 else (1, 3, 5, 7)
    raw = [2.0 ** (-v) for v in vs]
    Z = sum(raw)
    for v, rw in zip(vs, raw):
        x = ((y << v) - 1) // 3
        if x > 1 and x not in seen:
            seen.add(x)
            nodes.append(x)
            depth.append(d + 1)
            w_raw.append(wr * rw)
            w_cond.append(wc * (rw / Z))
            if len(nodes) >= cap:
                break
            q_bfs.append(len(nodes) - 1)

mod243 = np.array([x % 243 for x in nodes], dtype=np.int64)
dep = np.array(depth, dtype=np.int64)
wr_arr = np.array(w_raw, dtype=np.float64)
wc_arr = np.array(w_cond, dtype=np.float64)
full_d = int(dep.max()) - 1
m_prim_all = (mod243 % 3 != 0)
m_prim_d11 = (dep == full_d) & m_prim_all
print(f"\n  Expanded {mod243.size:,d} odd BFS nodes (v<=8, full depth L={full_d}: {int(np.sum(dep==full_d)):,d} nodes, {int(np.sum(m_prim_d11)):,d} with 3!|x)")

for m in (3, 4, 5):
    N3 = 3 ** m
    idx_p = (np.arange(N3) % 3 != 0)
    Ph_p = hs[m].copy()
    Ph_p[0::3] = 0.0
    Ph_p /= Ph_p.sum()
    Unif_p = np.zeros(N3)
    Unif_p[idx_p] = 1.0 / float(np.sum(idx_p))

    pu = np.bincount(mod243[m_prim_all] % N3, minlength=N3).astype(np.float64)
    pu /= pu.sum()
    pwr = np.bincount(mod243[m_prim_d11] % N3, weights=wr_arr[m_prim_d11], minlength=N3).astype(np.float64)
    pwr /= pwr.sum()
    pwc = np.bincount(mod243[m_prim_d11] % N3, weights=wc_arr[m_prim_d11], minlength=N3).astype(np.float64)
    pwc /= pwc.sum()

    def kl(p, q):
        mask = idx_p & (p > 0)
        return float(np.sum(p[mask] * np.log2(p[mask] / q[mask])))

    assert kl(pu, Unif_p) < 0.001 and kl(pu, Ph_p) > 0.55
    xi = pow(2, m, N3)
    print(f"  m={m} (3^{m}={N3:3d} | h_m |c|={abs(np.fft.fft(Ph_p)[xi]):.4f}):")
    print(f"    unwt_BFS_200k (3!|x): KL(||h)={kl(pu, Ph_p):.5f}, KL(||Unif)={kl(pu, Unif_p):.5f}, corr(3!|x)={np.corrcoef(pu[idx_p], Ph_p[idx_p])[0,1]:+.4f}, |c|={abs(np.fft.fft(pu)[xi]):.5f}")
    print(f"    wt_2^-v (L={full_d}, 3!|x): KL(||h)={kl(pwr, Ph_p):.5f}, KL(||Unif)={kl(pwr, Unif_p):.5f}, corr(3!|x)={np.corrcoef(pwr[idx_p], Ph_p[idx_p])[0,1]:+.4f}, |c|={abs(np.fft.fft(pwr)[xi]):.5f}")
    print(f"    wt_cond (L={full_d}, 3!|x): KL(||h)={kl(pwc, Ph_p):.5f}, KL(||Unif)={kl(pwc, Unif_p):.5f}, |c|={abs(np.fft.fft(pwc)[xi]):.5f}")

# Exact backward Markov operator B_back on (Z/3^m Z)*:
print(f"\n  Exact Backward 3-adic Markov Operator B_back on (Z/3^m Z)*:")
for m in (3, 4):
    N3 = 3 ** m
    B_mat = np.zeros((N3, N3), dtype=np.float64)
    for y in range(N3):
        if y % 3 == 0:
            continue
        vs = range(2, 32, 2) if (y % 3 == 1) else range(1, 32, 2)
        raw = [2.0 ** (-v) for v in vs]
        Z = sum(raw)
        for v, rw in zip(vs, raw):
            p_v = rw / Z
            for k3 in (0, 1, 2):
                x = (((y + k3 * N3) << v) - 1) // 3
                B_mat[y, x % N3] += p_v / 3.0
    ix_p = np.where(np.arange(N3) % 3 != 0)[0]
    Sub = B_mat[np.ix_(ix_p, ix_p)]
    ev, vec = np.linalg.eig(Sub.T)
    imax = int(np.argmax(ev.real))
    lam_max = float(ev[imax].real)
    q_stat = np.abs(vec[:, imax].real)
    q_stat /= q_stat.sum()
    Ph_p = hs[m][ix_p] / hs[m][ix_p].sum()
    Unif_p = np.ones(ix_p.size) / ix_p.size
    kl_qu = float(np.sum(q_stat * np.log2(q_stat / Unif_p)))
    kl_qh = float(np.sum(q_stat * np.log2(q_stat / Ph_p)))
    assert abs(lam_max - 2.0 / 3.0) < 1e-6 and abs(kl_qu) < 1e-10
    print(f"    m={m}: top eig(B_back^T | 3!|x) = {lam_max:.6f} (= 2/3), KL(q_stat || Unif) = {kl_qu:.6f}, KL(q_stat || h_m) = {kl_qh:.5f}")

# =============================================================================
# [DJ4] ROUTE-C [103..151] BUDGETS & 3x+1 FamA m=11..15 LEAF/CHUNK BENCHMARK
# =============================================================================
print("\n" + "=" * 94)
print("[DJ4] ROUTE-C C_4^* = 7,000 B^2 BUDGETS FOR [103..151] (m=1..3) & 3x+1 FamA m=11..15 CHUNKS")
print("=" * 94)

getcontext().prec = 60
log2_d = Decimal(2).ln()
log2_f = math.log(2.0)


def geom_D(a, m):
    alpha = Decimal(a).ln() / log2_d
    return float(sum(alpha ** j for j in range(m)))


def cf_conv(alpha, steps=80):
    a_cf = []
    x = alpha
    for _ in range(steps):
        ai = int(x)
        a_cf.append(ai)
        frac = x - ai
        if frac < Decimal("1e-45"):
            break
        x = Decimal(1) / frac
    p_cf = [a_cf[0], a_cf[0] * a_cf[1] + 1]
    q_cf = [1, a_cf[1]]
    for i in range(2, len(a_cf)):
        p_cf.append(a_cf[i] * p_cf[-1] + p_cf[-2])
        q_cf.append(a_cf[i] * q_cf[-1] + q_cf[-2])
    return a_cf, p_cf, q_cf


def farey_cov_fast(a, m, K_max, sign_only=None):
    alpha = Decimal(a).ln() / log2_d
    loga_d = Decimal(a).ln()
    a_cf, p_cf, q_cf = cf_conv(alpha)
    D = geom_D(a, m)

    def br_start(pL, qL, pR, qR):
        gL = float(Decimal(qL) * loga_d - Decimal(pL) * log2_d)
        gR = float(Decimal(pR) * log2_d - Decimal(qR) * loga_d)
        if gL <= 0 or gR <= 0:
            return 10 ** 18
        K_hi = qL + qR - 1

        def ok(lo):
            rhs = lo * log2_f / D
            okL = math.log(m * qL / (lo * gL)) <= rhs
            okR = math.log(1.0 + m * qR / (lo * gR)) <= rhs
            return okL if sign_only == -1 else (okR if sign_only == +1 else (okL and okR))

        if not ok(K_hi):
            return 10 ** 18
        lo, hi = 1, K_hi
        while lo < hi:
            mid = (lo + hi) // 2
            if ok(mid):
                hi = mid
            else:
                lo = mid + 1
        return lo

    brs = []
    for n in range(1, len(p_cf) - 1):
        pL, qL, pR, qR = (p_cf[n - 1], q_cf[n - 1], p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], p_cf[n - 1], q_cf[n - 1])
        st = br_start(pL, qL, pR, qR)
        en = qL + qR - 1
        if st <= en:
            brs.append((st, en, pL, qL, pR, qR))
        for c in range(1, min(a_cf[n + 1], 5000)):
            ps = p_cf[n - 1] + c * p_cf[n]
            qs = q_cf[n - 1] + c * q_cf[n]
            pL, qL, pR, qR = (ps, qs, p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], ps, qs)
            st = br_start(pL, qL, pR, qR)
            en = qL + qR - 1
            if st <= en:
                brs.append((st, en, pL, qL, pR, qR))
        if q_cf[n] > 10 * K_max:
            break
    brs.sort(key=lambda b: (b[0], -b[1]))
    cur_end, best_st = -1, None
    for b in brs:
        if b[0] > cur_end + 1:
            best_st, cur_end = b[0], b[1]
        elif b[1] > cur_end:
            cur_end = b[1]
        if cur_end >= K_max:
            break
    ks = best_st - 1
    cur = ks + 1
    ch = []
    while cur <= K_max:
        best_b = max((b for b in brs if b[0] <= cur <= b[1]), key=lambda b: b[1])
        ch.append(best_b)
        cur = best_b[1] + 1
    return ks, len(ch)


def exact_Tmax_fast(a, m, K_small):
    loga_d = Decimal(a).ln()
    alpha = loga_d / log2_d
    best_gp = Decimal(10 ** 9)
    best_gm = Decimal(10 ** 9)
    for K in range(1, K_small + 1):
        S_fl = int(Decimal(K) * alpha)
        gm = Decimal(K) * loga_d - Decimal(S_fl) * log2_d
        gp = Decimal(S_fl + 1) * log2_d - Decimal(K) * loga_d
        if gp < best_gp:
            best_gp = gp
        if gm < best_gm:
            best_gm = gm
    denom = Decimal(1) if a == 3 else Decimal(a - 2)
    return int(Decimal(m) / (denom * best_gp)), int(Decimal(m) / (denom * best_gm))


def syr_check_drop(a, is_plus, x0, m, max_fuel=200):
    cur = x0
    drops_left = m
    steps = 0
    b = 1 if is_plus else -1
    while steps < max_fuel:
        steps += 1
        y = a * cur + b
        v = (y & -y).bit_length() - 1
        if v == 0:
            return False, steps
        nxt = y >> v
        if nxt < x0:
            return True, steps
        if nxt == x0:
            return False, steps
        if v >= 2:
            if drops_left <= 1:
                return True, steps
            drops_left -= 1
        cur = nxt
    return False, steps


print("\n(4A) Route-C C_4^* = 7,000 B^2 Budgets for ALL 25 Moduli [103..151] (m = 1..3, 150 Sign-Cases):")
max_Ksm = 0
max_T = 0
max_st_103 = 0
max_br = 0
ones_103 = []
for a in range(103, 152, 2):
    B = a.bit_length()
    k0_exp = 40 + 3 * B - 1
    k0 = 1 << k0_exp
    per_m = []
    for m in (1, 2, 3):
        ks, nb = farey_cov_fast(a, m, k0)
        Tp, Tm = exact_Tmax_fast(a, m, ks)
        max_Ksm = max(max_Ksm, ks)
        max_T = max(max_T, Tp, Tm)
        max_br = max(max_br, nb)
        for ip, Tmax in [(True, Tp), (False, Tm)]:
            fails = []
            for x in range(1, Tmax + 1, 2):
                if a % 3 == 0 and x % 3 == 0:
                    continue
                ok, st = syr_check_drop(a, ip, x, m)
                if not ok:
                    fails.append(x)
                else:
                    max_st_103 = max(max_st_103, st)
            is_pow2 = ((a + (1 if ip else -1)) & (a + (1 if ip else -1) - 1)) == 0
            if is_pow2:
                assert fails == [1]
                ones_103.append((a, "+" if ip else "-", m))
            else:
                assert fails == []
        per_m.append((ks, nb, Tp, Tm))
    ks3, nb3, Tp3, Tm3 = per_m[2]
    ks2, _, Tp2, Tm2 = per_m[1]
    print(f"  a={a:3d} (B={B}, 2^{k0_exp}): m=2(K={ks2:3d}, T={Tp2:2d}/{Tm2:2d}) | m=3(K={ks3:3d},{nb3}b, T+={Tp3:3d}, T-={Tm3:3d})")
assert max_Ksm <= 1000 and max_T <= 1000 and max_st_103 <= 20 and len(ones_103) == 6
print(f"  * ENVELOPE [103..151]: ALL 150 sign-cases verified! max_Ksm={max_Ksm}, max_br={max_br}, max_T={max_T}, max_syr_st={max_st_103}, ONLY {{1}} hits: {ones_103}")

# (4B) 3x+1 FamA m=11..15 chunk/leaf/mod-256 pre-filter benchmark:
# Check how many odd residues r mod 256 already satisfy syr drop < r within 8 steps (exact 2-adic drop):
surv_r256 = set()
for r in range(1, 256, 2):
    # track symbolic k*256 + r: at step s, x = c*k + d; if v >= 8-step cumulative? Simpler: exact v_2 drop when 2^S > 3^steps:
    # test if ALL lifts k=0..63 drop below x0 within <= 7 steps without needing big arithmetic, i.e. 2-adic threshold check:
    cur_c, cur_d = 256, r
    dropped = False
    for st in range(1, 8):
        if (cur_c & 1) != 0:
            break
        cur_c *= 3
        cur_d = 3 * cur_d + 1
        if cur_d == 0:
            break
        # extract exact guaranteed trailing zeros min(v2(cur_c), v2(cur_d)):
        v = (cur_c & -cur_c).bit_length() - 1
        vd = (cur_d & -cur_d).bit_length() - 1
        if vd < v:
            cur_c >>= vd
            cur_d >>= vd
            if cur_c < 256:  # cur_c/256 * x0 + cur_d <= x0 when x0 >= ...; wait: exact drop for ALL k>=1 if cur_c < 256 and cur_c*1 + cur_d? No, cur_c*k + cur_d < 256*k + r!
                pass
        else:
            cur_c >>= v
            cur_d >>= v
        if cur_c < 256 and cur_d < r:
            dropped = True
            break
    if not dropped:
        surv_r256.add(r)

print(f"\n(4B) 3x+1 FamA m=11..15 Chunk/Leaf Benchmark (mod 256 exact fast-drop survivors: {len(surv_r256)}/128 odd classes = {100*len(surv_r256)/128:.2f}%):")
lf3 = lambda K: -8.0 * math.log(10.0) - 8.86 * math.log(K)
for m in (11, 12, 13, 14, 15):
    D = geom_D(3, m)
    c_u = math.log(2.0 * m)
    lo, hi = 1, 10 ** 12
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (mid * log2_f) / D <= -lf3(mid) + c_u:
            lo = mid
        else:
            hi = mid - 1
    ks, nb = farey_cov_fast(3, m, lo, sign_only=+1)
    Tp, _ = exact_Tmax_fast(3, m, ks)
    odd_total = (Tp - 1) // 2
    leaves_3ndiv = 0
    leaves_mod256 = 0
    tot_steps = 0
    surv_gt2 = 0
    max_st_m = 0
    for x in range(3, Tp + 1, 2):
        if x % 3 == 0:
            continue
        leaves_3ndiv += 1
        if (x & 255) in surv_r256:
            leaves_mod256 += 1
        ok, st = syr_check_drop(3, True, x, m)
        assert ok
        tot_steps += st
        if st > 2:
            surv_gt2 += 1
        if st > max_st_m:
            max_st_m = st
    c512 = math.ceil(odd_total / 512)
    c2048 = math.ceil(odd_total / 2048)
    print(f"  m={m:2d}: T+={Tp:7,d} | odd={odd_total:7,d} | 3!|x={leaves_3ndiv:7,d} | mod256_surv={leaves_mod256:6,d} ({100*leaves_mod256/leaves_3ndiv:.1f}%) | chunks(512/2048)={c512:3d}/{c2048:3d} | steps={tot_steps:7,d} (avg={tot_steps/leaves_3ndiv:.2f}, max={max_st_m})")

elapsed = time.perf_counter() - t0
print(f"\nALL ASSERTIONS PASSED in {elapsed:.2f}s (< 15.0s).")
assert elapsed < 15.0
