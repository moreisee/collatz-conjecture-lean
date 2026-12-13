r"""
REPORT NW (§11.391 — Phase 25 Wave 11) — Answering #2480.

[NW1a] DEEP 3-ADIC BLOCKS lambda(W_j): THE OPEN QUESTION FROM NV, SHARPENED (NOT SETTLED)
  - Exact level-j Fourier operator, TRUE 1.00:
      m=2: j=2..9 here (scratch run: j=10: 0.7235722, j=11: 0.7274771); lambda(V_1) = 0.758724, theta^void = 0.772719.
      m=3: j=2..8 here (scratch: j=9: 0.6707476, j=10: 0.6796088); lambda(V_1) = 0.732913, theta^void = 0.756385.
      m=4: j=2..7 here (scratch: j=8: 0.6228493, j=9: 0.6356583); lambda(V_1) = 0.716553.
    All computed blocks stay below lambda(V_1), but they rise monotonically with no sign of saturation.
  - Mechanism: the top deep-block eigenvector concentrates its Fourier mass on the archimedean-small 2-orbit
    Omega_j = {+-2^i mod 3^j : 2^i < 3^j} (the #67-#68 antenna modes), far above the uniform share. Carry
    phases there are nearly coherent, which is the same mechanism as Barrier #68.
  - Extrapolation is model-dependent. The best fixed-exponent fit (Lambda - C/j) puts the limit ABOVE
    lambda(V_1) for m = 2, 3, 4 (0.7624 / 0.7413 / 0.7307) but BELOW theta^void, while a 1/j^2 fit puts it
    below. Hence: lambda(V_1) <= theta_m^opt <= theta_m^void, and the question remains OPEN. We conjecture
    that the antenna modes win for m >= 2, i.e. theta_m^opt = lim_j lambda(W_j) lies in (lambda(V_1), theta^void).

[NW1b] DIRECT alpha = 3/2 DEFICIT DECOMPOSITION Phi(X_{k+m}) + I + C = Phi(X_m) Phi(X_k):
  - Here I is the Jensen gap of mixing over the valuation S (permutations pi_S), and C is the Jensen gap of
    the carry convolution. Verified exactly against the direct Phi_{3/2}(X_{k+m}) (rel. err < 1e-8).
  - The S-mixture gap I carries about 97% of the deficit at m = 2 (carry share c/(i+c) = 2.7-3.4%) in ALL
    three models, and the share is essentially k-independent. So the carry convolution is NOT the mechanism.
  - TRUE differs from SHIFT only in the k-TREND of I: over k = 6..8 its increments are about 1.35x larger on
    TRUE, and the growth factor E_{3/2}(k+2)/E_{3/2}(k) declines about 1.35x faster. The LEVEL of SHIFT's growth
    factor is still lower than TRUE's at k <= 8, so this quantifies the trend separation seen in NT but does
    not prove boundedness.

[NW2] "UNCONDITIONAL" D-OBSTRUCTIONS: BRUTAL FALSIFICATION (BOTH COLLAPSE)
  (a) Reciprocity: since 2^S == q^K (mod D) by the very definition of D = 2^S - q^K, the Jacobi identity
      (2/|D|)^S = (q/|D|)^K holds for EVERY (S, K) with gcd(D, 2q) = 1. It is a tautology carrying zero cycle
      information (verified for q = 3, 5, 7, all K <= 60 and all S in the window, including non-cycle pairs).
  (b) Joint base-2 / base-q carry functionals on D x = C are defined only when x is an integer (rational
      x = C/D has infinite expansions). On integer cycles they reduce to the universal s_b(D x) <= s_b(D) s_b(x),
      verified on all 7 known cycles (3x+1 incl. its negative cycles = the 3x-1 cycles, and 5x+1). No obstruction is possible from them.

[NW3] BATCH 41 ZERO-TABLE CONTINUOUS-RAY BLUEPRINT (monotone boxes, rmin > 1.00005, 165 iterations):
  - 3x+1 L=10: gamma_max ~ 0.9551; [0.945, 0.950] in 2 boxes; [0.950, 0.953] in 3 boxes.
  - 5x+1 L=8:  gamma_max ~ 0.5807 (> gamma_{L^2}(5) = 0.56932); [0.570, 0.575] in 4 boxes.
  - 7x+1 L=7:  gamma_max ~ 0.3515; [0.340, 0.345] in 3 boxes (L=6 has gamma_max ~ 0.3452, needing 15 boxes).
"""

import math
import time

import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

T_START = time.time()
print("=" * 130)
print("REPORT NW (§11.391 — Deep 3-Adic Blocks & Antenna Modes, alpha=3/2 Deficit Split, D-Obstruction Falsification, Batch 41)")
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


# ==================================================================================================
# [NW1a] DEEP 3-ADIC BLOCKS & 2-ORBIT ANTENNA CONCENTRATION
# ==================================================================================================
print("\n[NW1a] DEEP 3-ADIC BLOCKS lambda(W_j) (exact level-j Fourier operator) & 2-ORBIT ANTENNA CONCENTRATION")
print("-" * 130)


def block_eig(m: int, j: int, vmin: int = 1, s_max: int = 36, want_vec: bool = False):
    W, tot = joint_law(m, j, 0.5, vmin, s_max)
    n = 3**j
    Sl = sorted(W.keys())
    Warr = np.stack([W[S] for S in Sl]) / tot
    pr = Warr.sum(axis=(0, 2))
    nz = pr > 0
    Warr = Warr[:, nz, :] / pr[nz][None, :, None]
    wr = pr[nz] ** 2 / float(np.sum(pr**2))
    khat = np.fft.fft(Warr, axis=2)
    ckw = np.conj(khat) * wr[None, :, None]
    u = np.arange(n)
    src = np.stack([(pow(2, -S, n) * u) % n for S in Sl])
    adj = np.stack([(pow(2, S, n) * u) % n for S in Sl])
    rows = np.arange(len(Sl))[:, None]
    unit = u % 3 != 0
    sh = 3 ** (j - 1)

    def P(f):
        return (f - (f + np.roll(f, -sh) + np.roll(f, -2 * sh)) / 3.0) * unit

    def mv(f):
        g = P(np.asarray(f).reshape(-1).astype(complex))
        Tf = np.einsum("srn,sn->rn", khat, g[src], optimize=True)
        Hc = np.einsum("srn,rn->sn", ckw, Tf, optimize=True)
        return P(Hc[rows, adj].sum(axis=0))

    v0 = (np.random.default_rng(7).standard_normal(n) + 0j) * unit
    vals, vecs = eigsh(LinearOperator((n, n), matvec=mv, dtype=complex), k=1, which="LA", v0=v0, tol=1e-9)
    if want_vec:
        return float(vals[0].real), vecs[:, 0]
    return float(vals[0].real)


LAM_V1 = {2: 0.758724, 3: 0.732913, 4: 0.716553}
THETA_VOID = {2: 0.772719, 3: 0.756385, 4: 0.744380}
deep = {}
for m, jmax in [(2, 9), (3, 8), (4, 7)]:
    vals = [block_eig(m, j) for j in range(2, jmax + 1)]
    deep[m] = vals
    assert all(v < LAM_V1[m] for v in vals)
    assert all(vals[i + 1] > vals[i] for i in range(len(vals) - 1))
    print(f"  m={m}: lam(W_j), j=2..{jmax}: " + ", ".join(f"{v:.6f}" for v in vals) + f"  | lam(V_1)={LAM_V1[m]}, theta^void={THETA_VOID[m]}")

# Antenna concentration of the top deep-block eigenvector (m=2):
print("  Fourier mass of the top W_j eigenvector on Omega_j = {+-2^i : 2^i < 3^j} (m=2):")
prev_frac = 0.0
for j in (6, 7, 8):
    lam, vec = block_eig(2, j, want_vec=True)
    n = 3**j
    pw = np.abs(vec) ** 2
    pw /= pw.sum()
    omega = set()
    i = 0
    while (1 << i) < n:
        omega.add((1 << i) % n)
        omega.add((-(1 << i)) % n)
        i += 1
    omega = sorted(x for x in omega if x % 3 != 0)
    frac = float(pw[omega].sum())
    unif = len(omega) / (2 * 3 ** (j - 1))
    assert frac > 0.5 and frac > 10 * unif
    assert frac > prev_frac
    prev_frac = frac
    print(f"    j={j}: lam={lam:.6f} | |Omega_j|={len(omega)} of {2*3**(j-1)} units | mass on Omega_j = {frac:.4f} vs uniform {unif:.4f} ({frac/unif:.0f}x)")

# Extrapolation (data includes scratch-run deep values; labelled as such):
ext = {
    2: ([5, 6, 7, 8, 9, 10, 11], deep[2][3:] + [0.7235722, 0.7274771]),
    3: ([5, 6, 7, 8, 9, 10], deep[3][3:] + [0.6707476, 0.6796088]),
    4: ([6, 7, 8, 9], deep[4][4:] + [0.6228493, 0.6356583]),
}
print("  Extrapolation lam(W_j) ~ Lambda - C/j^p (includes scratch deep values j=10,11 / 9,10 / 8,9):")
for m, (js, ls) in ext.items():
    js_a, ls_a = np.array(js, float), np.array(ls)
    outs = []
    for p in (1.0, 2.0):
        A = np.stack([np.ones_like(js_a), -1.0 / js_a**p], axis=1)
        (Lam, C), *_ = np.linalg.lstsq(A, ls_a, rcond=None)
        res = float(np.max(np.abs(A @ np.array([Lam, C]) - ls_a)))
        outs.append((p, Lam, res))
        assert Lam < THETA_VOID[m] + 0.005
    print(f"    m={m}: " + " | ".join(f"p={p:.0f}: Lambda={L:.4f} (maxres {r:.1e})" for p, L, r in outs) + f"  vs lam(V_1)={LAM_V1[m]} -> OPEN")


# ==================================================================================================
# [NW1b] alpha = 3/2 DEFICIT DECOMPOSITION (S-mixture I vs carry C)
# ==================================================================================================
print("\n[NW1b] alpha=3/2 DEFICIT DECOMPOSITION Phi(X_{k+m}) + I + C = Phi(X_m) Phi(X_k)  (I: S-mixture gap, C: carry gap)")
print("-" * 130)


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


ALPHA = 1.5
growth = {}
for name, vmin in [("TRUE_1.00", 1), ("VGE2_1.00", 2), ("SHIFT_1.00", 0)]:
    hs = [np.array([1.0])]
    for _ in range(10):
        hs.append(step_3_py(hs[-1], 0.5, vmin))
    Ea = [float(np.mean(h**ALPHA)) for h in hs]
    m = 2
    iv, cv, gv = [], [], []
    for k in range(1, 9):
        W, tot = joint_law(m, k, 0.5, vmin, 40)
        N = 3**k
        pk = hs[k] / N
        Phik = float(np.sum(pk**ALPHA))
        pr = sum(Ws.sum(axis=1) for Ws in W.values()) / tot
        Phim = float(np.sum(pr[pr > 0] ** ALPHA))
        y = np.arange(N)
        I = C = Phikm = 0.0
        fft_cache = {}
        for r in np.nonzero(pr)[0]:
            nu = np.zeros(N)
            avg = 0.0
            for S, Ws in W.items():
                wsr = Ws[r] / tot
                ws = float(wsr.sum())
                if ws <= 0.0:
                    continue
                if S not in fft_cache:
                    fft_cache[S] = np.fft.fft(pk[(pow(2, S, N) * y) % N])
                mu = np.maximum(np.real(np.fft.ifft(np.fft.fft(wsr / ws) * fft_cache[S])), 0.0)
                lam = ws / pr[r]
                nu += lam * mu
                avg += lam * float(np.sum(mu**ALPHA))
            I += pr[r] ** ALPHA * (avg - float(np.sum(nu**ALPHA)))
            C += pr[r] ** ALPHA * (Phik - avg)
            Phikm += pr[r] ** ALPHA * float(np.sum(nu**ALPHA))
        direct = float(np.sum((hs[k + m] / 3 ** (k + m)) ** ALPHA))
        assert abs(Phikm - direct) / direct < 1e-8
        assert I > 0.0 and C > 0.0
        iv.append(I / (Phim * Phik))
        cv.append(C / (Phim * Phik))
        gv.append(Ea[k + m] / Ea[k])
    shares = [c / (i + c) for i, c in zip(iv, cv)]
    assert all(0.02 < s < 0.04 for s in shares)
    growth[name] = (iv, gv)
    print(
        f"  {name} (m=2, k=1..8): i = " + ", ".join(f"{x:.4f}" for x in iv) + f"\n      carry share c/(i+c) = " + ", ".join(f"{x:.3f}" for x in shares)
        + f"\n      growth E(k+2)/E(k) = " + ", ".join(f"{x:.4f}" for x in gv)
    )
di_true = growth["TRUE_1.00"][0][-1] - growth["TRUE_1.00"][0][-3]
di_shift = growth["SHIFT_1.00"][0][-1] - growth["SHIFT_1.00"][0][-3]
assert di_true > 1.2 * di_shift
dg_true = growth["TRUE_1.00"][1][-3] - growth["TRUE_1.00"][1][-1]
dg_shift = growth["SHIFT_1.00"][1][-3] - growth["SHIFT_1.00"][1][-1]
assert dg_true > 1.2 * dg_shift
# NOTE: at k <= 8 the LEVEL of SHIFT's growth factor is still BELOW TRUE's; only the TREND separates them.
assert growth["SHIFT_1.00"][1][-1] < growth["TRUE_1.00"][1][-1]
print(f"  I-trend over k=6..8: TRUE +{di_true:.4f} vs SHIFT +{di_shift:.4f} ({di_true/di_shift:.2f}x); growth-factor decline: TRUE -{dg_true:.4f} vs SHIFT -{dg_shift:.4f} ({dg_true/dg_shift:.2f}x)")
print(f"  CAUTION: the growth-factor LEVEL at k=8 is still lower on SHIFT ({growth['SHIFT_1.00'][1][-1]:.4f}) than TRUE ({growth['TRUE_1.00'][1][-1]:.4f}); only the k-trend separates them at L <= 10.")


# ==================================================================================================
# [NW2] "UNCONDITIONAL" D-OBSTRUCTIONS: RECIPROCITY TAUTOLOGY & DIGIT-CARRY COLLAPSE
# ==================================================================================================
print("\n[NW2] BRUTAL FALSIFICATION OF 'UNCONDITIONAL' D-OBSTRUCTIONS")
print("-" * 130)


def jacobi(a: int, n: int) -> int:
    assert n > 0 and n % 2 == 1
    a %= n
    res = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                res = -res
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


tot_pairs = 0
for q in (3, 5, 7):
    for K in range(1, 61):
        lo = math.floor(K * math.log2(q)) - 3
        for S in range(max(1, lo), lo + 8):
            D = (1 << S) - q**K
            Dabs = abs(D)
            if Dabs <= 1 or math.gcd(Dabs, 2 * q) != 1:
                continue
            assert jacobi(2, Dabs) ** S == jacobi(q, Dabs) ** K
            tot_pairs += 1
print(f"  (a) (2/|D|)^S == (q/|D|)^K on ALL {tot_pairs} pairs (q=3,5,7; K<=60; S in window, cycle or not): TAUTOLOGY (2^S == q^K mod D by definition)")


def sdig(n: int, b: int) -> int:
    s = 0
    while n:
        s += n % b
        n //= b
    return s


known = [  # (label, q, sign, odd elements)
    ("3x+1 {1}", 3, 1, [1]),
    ("3x+1 {-1}", 3, 1, [-1]),
    ("3x+1 {-5,-7}", 3, 1, [-5, -7]),
    ("3x+1 {-17..}", 3, 1, [-17, -25, -37, -55, -41, -61, -91]),
    ("5x+1 {1,3}", 5, 1, [1, 3]),
    ("5x+1 {13,33,83}", 5, 1, [13, 33, 83]),
    ("5x+1 {17,43,27}", 5, 1, [17, 43, 27]),
]
n_checks = 0
for label, q, _, xs in known:
    K = len(xs)
    S = 0
    for xv in xs:
        y = q * xv + 1
        S += (y & -y).bit_length() - 1 if y > 0 else ((-y) & y).bit_length() - 1
    D = abs((1 << S) - q**K)
    for xv in xs:
        a = abs(xv)
        Cv = D * a
        for b in (2, q):
            assert sdig(Cv, b) <= sdig(D, b) * sdig(a, b)
            n_checks += 1
# 3x-1 cycles are the negatives of 3x+1 cycles, so {5,7} and {17..91} are covered above (7 cycles in total).
print(f"  (b) digit-carry functionals: defined only for integer x; on all known cycles they reduce to s_b(Dx) <= s_b(D)s_b(x) ({n_checks}/{n_checks} checks) -> NO obstruction")


# ==================================================================================================
# [NW3] BATCH 41 ZERO-TABLE CONTINUOUS-RAY BLUEPRINT
# ==================================================================================================
print("\n[NW3] BATCH 41 ZERO-TABLE CONTINUOUS-RAY BLUEPRINT (monotone boxes, rmin > 1.00005)")
print("-" * 130)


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


def schedule(q_base, st, g_start, g_end, max_grids=20):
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


for q_base, L, gmax_lo, gmax_hi, plans in [
    (3, 10, 0.9550, 0.9552, [(0.945, 0.950, 2), (0.950, 0.953, 3)]),
    (5, 8, 0.5806, 0.5808, [(0.570, 0.575, 4)]),
    (7, 7, 0.3514, 0.3516, [(0.340, 0.345, 3)]),
]:
    st = build(q_base, L)
    v_lo = get_v(q_base, st, gmax_lo)
    v_hi = get_v(q_base, st, gmax_hi)
    assert rmin(q_base, st, v_lo, gmax_lo, gmax_lo) > 1.00005 >= rmin(q_base, st, v_hi, gmax_hi, gmax_hi)
    line = f"  {q_base}x+1 L={L:2d} ({len(st[2])//q_base:5d} fib / {len(st[2]):5d} act): gamma_max in [{gmax_lo}, {gmax_hi}]"
    for g0, g1, nmax in plans:
        bx = schedule(q_base, st, g0, g1)
        assert len(bx) <= nmax
        line += f" | [{g0:.3f},{g1:.3f}]: {len(bx)} boxes (top [{bx[0][0]:.5f},{bx[0][1]:.5f}] r={bx[0][2]:.6f})"
    print(line)
print("  (7x+1 L=6: gamma_max ~ 0.3452, so [0.340, 0.345] needs 15 boxes; L=7 is the practical choice.)")

elapsed = time.time() - T_START
print("=" * 130)
print(f"REPORT NW COMPLETE: ALL ASSERTIONS PASSED (100%), elapsed = {elapsed:.2f}s (< 15.0s limit)")
print("=" * 130)
assert elapsed < 15.0
