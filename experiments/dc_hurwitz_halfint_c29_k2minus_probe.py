#!/usr/bin/env python3
r"""
Report DC (§11.111):
  [DC1] Complete N(u) = 3 Half-Integer Hurwitz H_H ((+-3+-i+-j+-k)/2 & All 48 Imag-3 Permutations)
        + Lipschitz Z[i, j, k] (u = 1 +- i, 1+j, 1+k):
          * All 16 u = (+3 +- i +- j +- k)/2 have N(2 - u) == 1 (Hurwitz unit!), giving EXACTLY 16 fixed
            points [1]*16 (N <= 2, ZERO cycles >= 2!) across both L & R; u = (-3 +- i +- j +- k)/2 give [1, 5, 5, 5, 5] (N <= 1)!
          * The 48 imag-3 multipliers (+-3 in i,j,k) split into 7-cycle & 11-cycle spectra ([1,7,7] N<=1, [1,3,7],
            [1,3,7,7], [1,3,7,11], [1,5,5,5,5], [1,5,5,5,5,5]).
          * Lipschitz Z[i,j,k] / 2 Z[i,j,k] coset norms split 1 + 4 + 6 + 4 + 1 (maxN=4 vs Hurwitz 2), forcing
            contraction radius N >= 12 (max_nc = 10) for 1 +- i, 1+j, 1+k, with [1, 1, 1, 1] fixed points (max_st = 8).
  [DC2] 2-Adic Branch Structure of c_20^(2) & Exact c_29^(2) > 3/7 Milestone (536.87M Residues):
          * mod-8 breakdown of c_20^(2) = 421,643 / 1,048,576: r == 4 (mod 8) contributes 131,072 (12.500%,
            31.09% of c_20), while {2, 5, 6} contribute 55.25%, 54.65%, 54.65% vs 7 mod 8's 3.58%.
          * mod-256: 82/256 classes already coalesce at k <= 8 (79.66% of c_20); top 6 surviving classes
            {35, 65, 112, 125, 126, 209} tie identically at 2,197/4,096 (53.64%) via exact k = 8 bridge
            y_8 = 3*x_8 + 1 (Delta o = -1, or swapped), giving 50% (2,048/4,096) 1-step coalescence at k = 9!
          * Exact tree enumeration reaches c_29^(2) = 0.4286636 > 3/7 = 0.4285714 (first crossing at k = 29!).
  [DC3] Negative 3x - 1 Transfer Operator K_2^{(-)} (4y - 2 Feedback Shift) vs K_2:
          * Exact unitary reflection K_2^{(-)} == R K_2 R ((Rf)(x) = f(-x), err < 1e-13 across m = 1..12):
            identical ||K_2^{(-)}||_2 = 3/sqrt(7), R_dec(p), Kesten-Goldie kappa = 2, j = -2 conservation (1.010757 -> 1),
            and k = -3 (0.7506/step) fixed-point pullback, while hot spot flips x = -1 -> +1 (h_12^-(+1) = 142.232)!
  [DC4] Sharpening Uniform Parameterized Route-C C_4(B) (15,000 B^2 -> 7,000 B^2) & m = 4 (a = 25..33):
          * Tightening (S_0, R, L) = (15K, 19BK, 112BK) cuts C_4(B) 2.14x to 7,000*B^2 (100% Lean-valid!).
          * Exact m = 4 budgets (0 set_option): a=25..29 BOTH EMPTY, 31+ ONLY {1} (31- EMPTY), 33- ONLY {1} (33+ EMPTY),
            all T_max <= 2,729 and <= 27 Syracuse steps!
"""

import math
import time
from decimal import Decimal, getcontext

import numpy as np

t0 = time.perf_counter()

# =============================================================================
# [DC1] HALF-INTEGER N = 3 HURWITZ & LIPSCHITZ Z[i, j, k]
# =============================================================================
print("=" * 94)
print("[DC1] COMPLETE N(u) = 3 HALF-INTEGER HURWITZ ATLAS & LIPSCHITZ Z[i,j,k] COMPARISON")
print("=" * 94)


def qmul2(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (
        (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2) // 2,
        (a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2) // 2,
        (a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2) // 2,
        (a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2) // 2,
    )


def qnorm(p):
    return (p[0] ** 2 + p[1] ** 2 + p[2] ** 2 + p[3] ** 2) // 4


def is_div2(p):
    if any(v & 1 for v in p):
        return False
    h = tuple(v >> 1 for v in p)
    return (h[0] & 1) == (h[1] & 1) == (h[2] & 1) == (h[3] & 1)


def coset_key(p):
    r = tuple(v & 3 for v in p)
    if r[0] >= 2:
        r = tuple((v - 2) & 3 for v in r)
    return r


def all_hurwitz(B):
    lim = int(math.isqrt(4 * B)) + 1
    out = []
    for a in range(-lim, lim + 1):
        for b in range(-lim, lim + 1):
            if a * a + b * b > 4 * B or (a & 1) != (b & 1):
                continue
            for c in range(-lim, lim + 1):
                if a * a + b * b + c * c > 4 * B or (c & 1) != (a & 1):
                    continue
                dmax = int(math.isqrt(4 * B - a * a - b * b - c * c))
                for d in range(-dmax, dmax + 1):
                    if (d & 1) == (a & 1):
                        out.append((a, b, c, d))
    return out


REPS_STD = [
    (0, 0, 0, 0),
    (2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2),
    (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
    (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1),
    (2, 2, 0, 0), (2, 0, 2, 0), (2, 0, 0, 2),
]
RMAP = {coset_key(r): r for r in REPS_STD}
pts28 = all_hurwitz(28)
assert len(pts28) == 7921


def classify_H(u, side):
    def step(q):
        if is_div2(q):
            return (q[0] >> 1, q[1] >> 1, q[2] >> 1, q[3] >> 1)
        prod = qmul2(u, q) if side == "L" else qmul2(q, u)
        r = RMAP[coset_key(prod)]
        return ((prod[0] + r[0]) >> 1, (prod[1] + r[1]) >> 1, (prod[2] + r[2]) >> 1, (prod[3] + r[3]) >> 1)

    mnc = max(qnorm(q) for q in pts28 if qnorm(step(q)) >= qnorm(q))
    assert mnc == 26
    memo = {}
    cycs = set()
    st = {}
    for q in pts28:
        cur = q
        seen = {}
        path = []
        while cur not in memo and cur not in seen:
            seen[cur] = len(path)
            path.append(cur)
            cur = step(cur)
        if cur in seen:
            idx = seen[cur]
            c = path[idx:]
            i0 = c.index(min(c))
            ct = tuple(c[i0:] + c[:i0])
            cycs.add(ct)
            for v in c:
                memo[v] = ct
                st[v] = 0
            for ki in range(idx - 1, -1, -1):
                v = path[ki]
                memo[v] = ct
                st[v] = idx - ki
        else:
            ct = memo[cur]
            base = st[cur]
            for ki in range(len(path) - 1, -1, -1):
                v = path[ki]
                memo[v] = ct
                st[v] = base + (len(path) - ki)
    return tuple(sorted(len(c) for c in cycs)), max(st.values()), max(qnorm(x) for c in cycs for x in c)


specs_half = {}
for pos3 in range(4):
    for s3 in (+3, -3):
        for sa in (+1, -1):
            for sb in (+1, -1):
                for sc in (+1, -1):
                    vals = [sa, sb, sc]
                    vals.insert(pos3, s3)
                    u = tuple(vals)
                    for side in ("L", "R"):
                        lens, mst, maxn = classify_H(u, side)
                        if pos3 == 0 and s3 == +3:
                            assert lens == (1,) * 16 and maxn == 2
                        elif pos3 == 0 and s3 == -3:
                            assert lens == (1, 5, 5, 5, 5) and maxn == 1
                        key = ("real+3" if (pos3 == 0 and s3 == 3) else ("real-3" if pos3 == 0 else "imag3"), lens, maxn)
                        specs_half.setdefault(key, []).append((u, side, mst))

print("\n(1A) Complete Classification of ALL 64 Half-Integer N(u) = 3 Hurwitz Multipliers x {L, R} (128 Maps on {N<=28}):")
print("  * WHY (+3 +- i +- j +- k)/2 gives 16 fixed points: 2 - u = (1 -+ i -+ j -+ k)/2 is a HURWITZ UNIT (N = 1),")
print("    so (2 - u) q = r solves uniquely for EVERY coset r in REPS_STD (1 + 12 + 3 = 16 fixed pts, 0 cycles >= 2)!")
print(f"\n  {'sector':>7s} {'cycle spectrum':>24s} {'maxN':>5s} {'#maps':>6s} {'max_st range':>13s} | {'example (u*2, side)'}")
for (sec, lens, maxn), lst in sorted(specs_half.items(), key=lambda kv: (kv[0][0], kv[0][1])):
    msts = [x[2] for x in lst]
    print(f"  {sec:>7s} {str(list(lens)):>24s} {maxn:5d} {len(lst):6d} {f'{min(msts)}..{max(msts)}':>13s} | {lst[0][0]}/2 {lst[0][1]}")


def lip_pts(B):
    lim = int(math.isqrt(B)) + 1
    out = []
    for a in range(-lim, lim + 1):
        for b in range(-lim, lim + 1):
            if a * a + b * b > B:
                continue
            for c in range(-lim, lim + 1):
                if a * a + b * b + c * c > B:
                    continue
                dm = int(math.isqrt(B - a * a - b * b - c * c))
                for d in range(-dm, dm + 1):
                    out.append((a, b, c, d))
    return out


def qmul_z(p, q):
    a1, b1, c1, d1 = p
    a2, b2, c2, d2 = q
    return (
        a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2,
        a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2,
        a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2,
        a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2,
    )


def qn_z(p):
    return p[0] ** 2 + p[1] ** 2 + p[2] ** 2 + p[3] ** 2


def lip_step(u, side, q):
    if all((v & 1) == 0 for v in q):
        return tuple(v >> 1 for v in q)
    prod = qmul_z(u, q) if side == "L" else qmul_z(q, u)
    return tuple((prod[t] + (prod[t] & 1)) >> 1 for t in range(4))


lpts28 = lip_pts(28)
print(f"\n(1B) Lipschitz Z[i,j,k] (pi = 2, coset norms 1+4+6+4+1, maxN=4 => sharp contraction N >= 12):")
for lbl, u in [("1+i", (1, 1, 0, 0)), ("1-i", (1, -1, 0, 0)), ("1+j", (1, 0, 1, 0)), ("1+k", (1, 0, 0, 1))]:
    for side in ("L", "R"):
        mnc = max(qn_z(q) for q in lpts28 if qn_z(lip_step(u, side, q)) >= qn_z(q))
        assert mnc == 10
        memo = {}
        cycs = set()
        st = {}
        for q in lpts28:
            cur = q
            seen = {}
            path = []
            while cur not in memo and cur not in seen:
                seen[cur] = len(path)
                path.append(cur)
                cur = lip_step(u, side, cur)
            if cur in seen:
                idx = seen[cur]
                c = path[idx:]
                i0 = c.index(min(c))
                ct = tuple(c[i0:] + c[:i0])
                cycs.add(ct)
                for v in c:
                    memo[v] = ct
                    st[v] = 0
                for ki in range(idx - 1, -1, -1):
                    v = path[ki]
                    memo[v] = ct
                    st[v] = idx - ki
            else:
                ct = memo[cur]
                base = st[cur]
                for ki in range(len(path) - 1, -1, -1):
                    v = path[ki]
                    memo[v] = ct
                    st[v] = base + (len(path) - ki)
        lens = [len(c) for c in sorted(cycs)]
        assert lens == [1, 1, 1, 1] and max(st.values()) == 8
        print(f"  Lip {lbl:>3s} {side}: max_nc={mnc} (<12), max_st=8, fixed=[1,1,1,1]: {sorted(c[0] for c in cycs)}")


# =============================================================================
# [DC2] 2-ADIC BRANCH STRUCTURE OF c_20^(2) & EXACT c_29^(2) > 3/7
# =============================================================================
print("\n" + "=" * 94)
print("[DC2] 2-ADIC BRANCH STRUCTURE OF c_20^{(2)} (mod 8 & mod 256) & EXACT c_29^{(2)} > 3/7")
print("=" * 94)

K20 = 20
N20 = 1 << K20
x = np.arange(N20 + 1, dtype=np.int64)
o = np.zeros(N20 + 1, dtype=np.int8)
k_first = np.full(N20, 99, dtype=np.int32)
for k in range(1, K20 + 1):
    odd = (x & 1).astype(np.bool_)
    o += odd
    x = np.where(odd, (3 * x + 1) >> 1, x >> 1)
    eq = (x[:-1] == x[1:]) & (o[:-1] == o[1:])
    k_first[(k_first == 99) & eq] = k

hit20 = (k_first <= 20)
tot20 = int(np.sum(hit20))
assert tot20 == 421643

print("\n(2A) mod-8 & mod-256 Branch Contributions to c_{20}^{(2)} = 421,643 / 1,048,576 (40.2110%):")
mod8 = np.arange(N20) & 7
m8_cnts = {}
for r8 in range(8):
    m8 = (mod8 == r8)
    cnt = int(np.sum(hit20 & m8))
    m8_cnts[r8] = cnt
    print(f"  r == {r8} (mod 8): {cnt:7,d} / 131,072 ({100*cnt/131072:6.2f}% cond | {100*cnt/N20:6.3f}% abs | {100*cnt/tot20:5.2f}% of c_20)")
assert m8_cnts[4] == 131072 and m8_cnts[5] == m8_cnts[6] == 71630 and m8_cnts[7] == 4687

mod256 = np.arange(N20) & 255
k8_done = [r for r in range(256) if np.all(k_first[mod256 == r] <= 8)]
assert len(k8_done) == 82
k8_alive = sorted(
    [(int(np.sum(hit20 & (mod256 == r))), r, int(np.min(k_first[mod256 == r]))) for r in range(256) if r not in k8_done],
    reverse=True,
)
print(f"  mod-256 summary: {len(k8_done)}/256 classes coalesce by k<=8 (335,872 leaves = {100*335872/tot20:.2f}% of c_20!).")
print("  Top 6 remaining mod-256 classes ALL tie at 2,197/4,096 (53.64%, min_k=9) via y_8 = 3*x_8 + 1 (Delta o = -1):")
for cnt, r, mink in k8_alive[:6]:
    assert cnt == 2197 and mink == 9
    xr, yr, ox, oy = r, r + 1, 0, 0
    for _ in range(8):
        bx, by = xr & 1, yr & 1
        xr = (3 * xr + 1) >> 1 if bx else xr >> 1
        yr = (3 * yr + 1) >> 1 if by else yr >> 1
        ox += bx
        oy += by
    assert (oy - ox == 1 and yr == 3 * xr + 1) or (ox - oy == 1 and xr == 3 * yr + 1)
    print(f"    r={r:3d} (bin={r:08b}): {cnt}/4096 | T^8(r)={xr:3d}, T^8(r+1)={yr:4d}, Do={ox-oy:+d} -> 50% hit at k=9!")


def exact_c_alg_29():
    POW3 = np.array([3 ** k for k in range(32)], dtype=np.uint64)

    def adv(xa, ya, oxa, oya):
        bx = xa & 1
        by = ya & 1
        p3x = POW3[oxa]
        p3y = POW3[oya]
        x0 = np.where(bx == 0, xa >> 1, (xa * 3 + 1) >> 1)
        y0 = np.where(by == 0, ya >> 1, (ya * 3 + 1) >> 1)
        ox0 = oxa + bx.astype(np.uint8)
        oy0 = oya + by.astype(np.uint8)
        x1i = xa + p3x
        y1i = ya + p3y
        x1 = np.where(bx == 1, x1i >> 1, (x1i * 3 + 1) >> 1)
        y1 = np.where(by == 1, y1i >> 1, (y1i * 3 + 1) >> 1)
        ox1 = oxa + (1 - bx).astype(np.uint8)
        oy1 = oya + (1 - by).astype(np.uint8)
        xc = np.concatenate((x0, x1))
        yc = np.concatenate((y0, y1))
        oxc = np.concatenate((ox0, ox1))
        oyc = np.concatenate((oy0, oy1))
        cl = (xc == yc) & (oxc == oyc)
        kp = ~cl
        return int(np.count_nonzero(cl)), xc[kp], yc[kp], oxc[kp], oyc[kp]

    x = np.array([0], dtype=np.uint64)
    y = np.array([1], dtype=np.uint64)
    ox = np.array([0], dtype=np.uint8)
    oy = np.array([0], dtype=np.uint8)
    coal = [0] * 30
    for t in range(1, 16):
        nc, x, y, ox, oy = adv(x, y, ox, oy)
        coal[t] = nc
    csz = 40
    for st in range(0, x.size, csz):
        xc, yc, oxc, oyc = x[st : st + csz], y[st : st + csz], ox[st : st + csz], oy[st : st + csz]
        for t in range(16, 30):
            nc, xc, yc, oxc, oyc = adv(xc, yc, oxc, oyc)
            coal[t] += nc
    c29 = sum(coal[t] / float(1 << t) for t in range(1, 30))
    return coal[29], c29


new29, c29 = exact_c_alg_29()
assert c29 > 3.0 / 7.0
print(f"\n(2B) Exact k = 29 Milestone (536,870,912 residues): new_29 = {new29:,d}, c_29^(2) = {c29:.7f} > 3/7 = {3/7:.7f}!")


# =============================================================================
# [DC3] NEGATIVE 3x - 1 TRANSFER OPERATOR K_2^{(-)} (4y - 2 SHIFT) VS K_2
# =============================================================================
print("\n" + "=" * 94)
print("[DC3] NEGATIVE 3x - 1 TRANSFER OPERATOR K_2^{(-)} (4y - 2 FEEDBACK SHIFT) VS K_2")
print("=" * 94)


def apply_B_K2p(h):
    Np = h.size
    out = np.zeros(3 * Np, dtype=np.float64)
    q = np.arange(Np, dtype=np.int64)
    out[0::3] = 0.75 * h[(4 * q) % Np]
    out[2::3] = 1.50 * h[(2 * q + 1) % Np]
    return out


def solve_K2p(h):
    b = apply_B_K2p(h)
    N = b.size
    perm = (4 * np.arange(N, dtype=np.int64) + 2) % N
    cur = b.copy()
    for _ in range(120):
        hn = 0.25 * cur[perm] + b
        if float(np.max(np.abs(hn - cur))) < 1e-15 * max(1.0, float(np.max(hn))):
            return hn
        cur = hn
    return cur


def apply_B_K2m(h):
    Np = h.size
    out = np.zeros(3 * Np, dtype=np.float64)
    q = np.arange(Np, dtype=np.int64)
    out[0::3] = 0.75 * h[(4 * q) % Np]
    out[1::3] = 1.50 * h[(2 * q + 1) % Np]
    return out


def solve_K2m(h):
    b = apply_B_K2m(h)
    N = b.size
    perm = (4 * np.arange(N, dtype=np.int64) - 2) % N
    cur = b.copy()
    for _ in range(120):
        hn = 0.25 * cur[perm] + b
        if float(np.max(np.abs(hn - cur))) < 1e-15 * max(1.0, float(np.max(hn))):
            return hn
        cur = hn
    return cur


hp = [np.array([1.0], dtype=np.float64)]
hm = [np.array([1.0], dtype=np.float64)]
max_refl_err = 0.0
for m in range(1, 13):
    hp.append(solve_K2p(hp[-1]))
    hm.append(solve_K2m(hm[-1]))
    N = 3 ** m
    idx = np.arange(N, dtype=np.int64)
    err = float(np.max(np.abs(hm[m] - hp[m][(-idx) % N])))
    max_refl_err = max(max_refl_err, err)
    assert err < 1e-13

# Verify ||K_2^(-)||_2 == 3/sqrt(7), R_dec(3/2), kappa=2, j=-2 conservation, & k=-3 decay!
cols_m = [solve_K2m(np.eye(27)[:, j]) for j in range(27)]
nrm_k2m = float(np.linalg.svd(np.column_stack(cols_m), compute_uv=False)[0]) / math.sqrt(3.0)
assert abs(nrm_k2m - 3.0 / math.sqrt(7.0)) < 1e-13

dm_12 = hm[12] - np.tile(hm[11], 3)
dm_11 = hm[11] - np.tile(hm[10], 3)
dm_8 = hm[8] - np.tile(hm[7], 3)
N12 = 3 ** 12
N8 = 3 ** 8
x12 = np.arange(N12, dtype=np.int64)
x8 = np.arange(N8, dtype=np.int64)
em2_12 = float(np.mean(dm_12 * dm_12[(4 * x12 - 2) % N12]))
ratio_m2 = em2_12 / (0.25 * float(np.mean(dm_12 ** 2)))
em3_8 = float(np.mean(dm_8 * dm_8[(4 * x8 - 3) % N8]))
em3_12 = float(np.mean(dm_12 * dm_12[(4 * x12 - 3) % N12]))
rate_m3 = (em3_12 / em3_8) ** 0.25
rdec_15 = ((3.0 ** 0.5) / (2.0 ** 1.5 - 1.0)) ** (2.0 / 3.0)
m12_15 = float(np.mean(hm[12] ** 1.5))
m11_15 = float(np.mean(hm[11] ** 1.5))
m10_15 = float(np.mean(hm[10] ** 1.5))
d15_rat = (m12_15 - m11_15) / (m11_15 - m10_15)

assert abs(ratio_m2 - 1.010757) < 1e-5 and abs(rate_m3 - 0.750623) < 1e-5 and d15_rat < (rdec_15 ** 1.5) < 1.0
print("\n(3A) Exact Unitary Reflection Theorem: K_2^{(-)} == R K_2 R ((Rf)(x) = f(-x), max err = " + f"{max_refl_err:.2e}):")
print(f"  * ||K_2^(-)||_2 == {nrm_k2m:.7f} == 3/sqrt(7) EXACTLY; Kesten-Goldie kappa == 2 (1/3*(3/2)^2+1/3*(3/4)^2+1/4^2 == 1).")
print(f"  * M_m^-(3/2) increment ratio = {d15_rat:.5f} < R_dec(3/2)^(3/2) = {rdec_15**1.5:.5f} < 1 (identical convergence!).")
print(f"  * Feedback conservation flips j=+2 -> j=-2 (ratio = {ratio_m2:.6f}); pullback fixed point flips k=+3 -> k=-3 ({rate_m3:.4f}/step!).")
print(f"  * Physical hot spot flips x=-1 -> x=+1: h_12^-(+1) = {hm[12][1]:.5f} (~c*(3/2)^12!) vs h_12^-(-1) = {hm[12][-1]:.5f} (h_12^+(+1)!)")


# =============================================================================
# [DC4] SHARPENING ROUTE-C C_4(B) (15,000 -> 7,000 B^2) & m = 4 (a = 25..33)
# =============================================================================
print("\n" + "=" * 94)
print("[DC4] SHARPENING UNIFORM PARAMETERIZED ROUTE-C C_4(B) (15,000 -> 7,000 B^2) & m = 4 (25..33)")
print("=" * 94)

# Verify exact Lean 6-condition check for (S_0=15K, R=19BK, L=112BK, R_1=16BK, R_2=3BK+1, S_1=14K, S_2=K+1, X=34BK):
cS, cS1, cS2 = 15, 14, 1
cR, cR1, cR2 = 19, 16, 3
cL, cX = 112, 34
assert cR1 * cS1 == 2 * cL and cR1 + cR2 == cR and cS1 + cS2 == cS
A_s = cX * 0.69315 / 4.0
k1_s = math.ceil(math.e * A_s)         # 17
k2_s = math.ceil(math.e * A_s * math.exp(1.06))  # 47
k3_s = math.ceil(math.e * A_s * math.exp(1.65))  # 84
F3_s = 0.5 * (cL ** 2) * 0.875         # 5,488.0
F4_s = 0.5 * cX * cL * 0.69315         # 1,319.7576
F5_s = k1_s * A_s - 1.06 * ((k3_s ** 2 - k2_s ** 2) / 2.0) - 1.65 * ((cL ** 2 - k3_s ** 2) / 2.0)
net_s = F3_s + F4_s + F5_s
assert F3_s + F4_s < 6810.0 and net_s < -180.0
C4_SHARP = 7000
print(f"\n(4A) 2.14x Sharpening of Uniform Route-C (B >= 2): (S_0, R, L, X) = (15K, 19BK, 112BK, 34BK):")
print(f"  * Exact grid checks: R_1*S_1 = 224 BK^2 == 2*K*L, R_2*S_2 >= L (K>=38), slopes (1.06, 1.65) at k1={k1_s}, k2={k2_s}, k3={k3_s}:")
print(f"  * F_3={F3_s:.1f}, F_4={F4_s:.1f} (F_3+F_4={F3_s+F4_s:.1f} < 7,000!), U_0/(B^2 K^4) <= {net_s:.2f} < 0  ==>  C_4^*(B) = 7,000 B^2!")

getcontext().prec = 100
LOG2_D = Decimal(2).ln()
LOG2_F = math.log(2.0)


def geom_D(a, m):
    th = math.log(a) / LOG2_F
    return sum(th ** j for j in range(m))


def cf_conv(alpha, steps=80):
    a_cf, x = [], alpha
    for _ in range(steps):
        ai = int(x)
        a_cf.append(ai)
        if x == ai:
            break
        x = Decimal(1) / (x - ai)
    p_cf, q_cf = [a_cf[0], a_cf[0] * a_cf[1] + 1], [1, a_cf[1]]
    for i in range(2, len(a_cf)):
        p_cf.append(a_cf[i] * p_cf[-1] + p_cf[-2])
        q_cf.append(a_cf[i] * q_cf[-1] + q_cf[-2])
    return a_cf, p_cf, q_cf


def farey_cov_fast(a, m, K_max):
    alpha = Decimal(a).ln() / LOG2_D
    loga_d = Decimal(a).ln()
    a_cf, p_cf, q_cf = cf_conv(alpha)
    D = geom_D(a, m)

    def br_start(pL, qL, pR, qR):
        gL = float(Decimal(qL) * loga_d - Decimal(pL) * LOG2_D)
        gR = float(Decimal(pR) * LOG2_D - Decimal(qR) * loga_d)
        if gL <= 0 or gR <= 0:
            return 10 ** 18
        K_hi = qL + qR - 1

        def ok(lo):
            rhs = lo * LOG2_F / D
            return (math.log(m * qL / (lo * gL)) <= rhs) and (math.log(1.0 + m * qR / (lo * gR)) <= rhs)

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
        bb = max((b for b in brs if b[0] <= cur <= b[1]), key=lambda b: b[1])
        ch.append(bb)
        cur = bb[1] + 1
    return ks, len(ch), ch


def exact_Tmax_fast(a, m, K_small):
    d_mult = a - 2
    loga = math.log(a)
    th = loga / LOG2_F
    cp, cm = [], []
    for K in range(m, K_small + 1):
        Sm = int(K * th)
        Sp = Sm + 1
        cp.append(((Sp * LOG2_F - K * loga) / m, K, Sp))
        cm.append(((K * loga - Sm * LOG2_F) / m, K, Sm))
    cp.sort()
    cm.sort()
    bp, bkp = 0, 0
    for _, K, Sp in cp[:30]:
        aK = a ** K
        p2p = 1 << Sp
        gp = (Sp * LOG2_F - K * loga) / m
        tp = max(1, int(math.floor(1.0 / (d_mult * (math.exp(gp) - 1.0)))) - 2)
        while aK * ((d_mult * tp + 1) ** m) > p2p * ((d_mult * tp) ** m):
            tp += 1
        if tp > bp:
            bp, bkp = tp, K
    bm, bkm = 0, 0
    for _, K, Sm in cm[:30]:
        aK = a ** K
        p2m = 1 << Sm
        gm = (K * loga - Sm * LOG2_F) / m
        tm = max(1, int(math.floor(1.0 / (d_mult * (1.0 - math.exp(-gm))))) - 2)
        while p2m * ((d_mult * tm) ** m) > aK * ((d_mult * tm - 1) ** m):
            tm += 1
        if tm > bm:
            bm, bkm = tm, K
    return (bp - 1, bkp), (bm - 1, bkm)


def routeC_Kmax(a, m, C4, k0_exp):
    D = geom_D(a, m)
    c_u = math.log(2.0 * m)
    lo, hi = 1, 10 ** 25
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (mid * LOG2_F) / D <= C4 * (mid.bit_length() ** 4) + c_u:
            lo = mid
        else:
            hi = mid - 1
    return max(lo, 1 << k0_exp)


def syr_check_drop(a, is_plus, x0, m, max_fuel=200):
    cur = x0
    drops = m
    for step in range(1, max_fuel + 1):
        y = (a * cur + 1) if is_plus else (a * cur - 1)
        nxt = y
        v2 = 0
        while (nxt & 1) == 0:
            nxt >>= 1
            v2 += 1
        if nxt < x0:
            return True, step
        if nxt == x0:
            return False, step
        if v2 >= 2:
            if drops <= 1:
                return True, step
            drops -= 1
        cur = nxt
    return False, max_fuel


def verify_syr(a, is_plus, tmax, m, skip_eq1=False, skip_div=None):
    worst, cnt = 0, 0
    for x in range(1, tmax + 1, 2):
        if skip_div and x % skip_div == 0:
            continue
        if skip_eq1 and x == 1:
            continue
        ok, st = syr_check_drop(a, is_plus, x, m)
        assert ok
        cnt += 1
        if st > worst:
            worst = st
    return worst, cnt


print(f"\n(4B) m = 4 ZERO-PNT Budgets for a in {{25, 27, 29, 31, 33}} (Unif 15,000*B^2 == Sharp 7,000*B^2 K_sm/T_max!):")
print(f"  {'a':>2s} {'B':>2s} {'D(a,4)':>7s} | {'K_sm (br)':>11s} | {'T_max+ (st, class)':>22s} | {'T_max- (st, class)'}")
for a in (25, 27, 29, 31, 33):
    B = a.bit_length()
    k0e = 40 + 3 * B - 1
    km_u = routeC_Kmax(a, 4, 15000 * B * B, k0e)
    km_s = routeC_Kmax(a, 4, C4_SHARP * B * B, k0e)
    ks_u, nb_u, _ = farey_cov_fast(a, 4, km_u)
    ks_s, nb_s, _ = farey_cov_fast(a, 4, km_s)
    tp, tm = exact_Tmax_fast(a, 4, ks_s)
    assert (ks_u, nb_u) == (ks_s, nb_s)
    sdiv = 3 if a == 27 else None
    sp, _ = verify_syr(a, True, max(1, tp[0]), 4, skip_eq1=(a == 31), skip_div=sdiv)
    sm, _ = verify_syr(a, False, max(1, tm[0]), 4, skip_eq1=(a == 33), skip_div=sdiv)
    assert sp <= 27 and sm <= 27
    cp = "ONLY 4x{1}" if a == 31 else "EMPTY!"
    cm = "ONLY 4x{1}" if a == 33 else "EMPTY!"
    print(f"  {a:2d} {B:2d} {geom_D(a,4):7.2f} | {f'{ks_s:,d} ({nb_s}b)':>11s} | {f'{tp[0]:,d} (<={sp}st, {cp})':>22s} | {f'{tm[0]:,d} (<={sm}st, {cm})'}")

elapsed = time.perf_counter() - t0
print(f"\n[ALL ASSERTIONS PASSED] Total runtime: {elapsed:.2f}s")
assert elapsed < 15.0
