#!/usr/bin/env python3
"""
Report FA (Phase 20 Opener):
  [FA1] Exact Terras Compressed Stopping-Time Survival sigma_K = D(K)/2^K (K = 10..25),
        Vectorized mod 2^{24} Audit, Chernoff Rate rho_* = 0.965907 vs Local Fit vs rho_K.
  [FA2] Sparse Prime |lam_2(P_p(3x+1))| Across p in {2399, 2731, 3001, 3571} (< 0.701)
        & 5x+1 vs 3x+1 Spectral Comparison Across 7-Adic Tower (P_7, P_{49}, P_{343}).
  [FA3] Higher Unbounded m = 13 [53..101] (Closes [5..101]), m = 14 [63..81],
        & Supercritical Direct-Return Classifier 13x+-1 .. 19x+-1 (1 <= C.K <= 200).
  [FA4] Next Lean Route-C + OPT K = 16 (mod 65536) Scout for cycles-2:
        3x+1 C.K <= 9,615 (B=6,561,321) & C.K <= 10,000 (B=7,797,317) exact leaves, max v/st;
        Complete [1,253..1,501] Route-C Census (125 moduli = 750 cases, B=11 / E=73 / SCALE55).
"""

import math
import time
from decimal import Decimal, getcontext
import numpy as np
import scipy.linalg as la
import scipy.sparse.linalg as spla

t0 = time.perf_counter()
getcontext().prec = 100
ln2 = Decimal(2).ln()
log2_f = float(ln2)
SCALE55 = 10 ** 55
L2_55 = 6931471805599453094172321214581765680755001343602552536
U2_55 = 6931471805599453094172321214581765680755001343602552551

print("=" * 102)
print("REPORT FA: TERRAS TAIL vs RHO_K, SPARSE P_{<=3571} + 5x 7-TOWER, m=13/14 & DR200, K=16 10K & [1253..1501]")
print("=" * 102)


# =============================================================================
# [FA1] EXACT COMPRESSED STOPPING-TIME SURVIVAL sigma_K (K=10..25) vs RHO_K
# =============================================================================
print("\n[FA1] EXACT STOPPING-TIME SURVIVAL sigma_K (K=10..25, mod 2^24) vs CHERNOFF vs CYCLE-MIN rho_K")

# Exact Terras ballot DP for D(K): counts of K-bit parity prefixes not yet hitting 3^o < 2^s
states = {0: 1}
dp_counts = {}
for s in range(1, 26):
    nxt = {}
    p2s = 1 << s
    for o, cnt in states.items():
        if (3 ** o) >= p2s:
            nxt[o] = nxt.get(o, 0) + cnt
        if (3 ** (o + 1)) >= p2s:
            nxt[o + 1] = nxt.get(o + 1, 0) + cnt
    states = nxt
    dp_counts[s] = sum(states.values())

# Exact vectorized simulation over all odd n in [2^{24}+1 .. 2^{25}-1]
K_SIM = 24
M_SIM = 1 << K_SIM
x0_sim = np.arange(M_SIM + 1, 2 * M_SIM, 2, dtype=np.uint64)
cur_sim = (3 * x0_sim + 1) >> np.uint64(1)
keep = cur_sim >= x0_sim
cur_sim = cur_sim[keep]
x0_sim = x0_sim[keep]
assert len(x0_sim) == (dp_counts[1] << (K_SIM - 1))
for s in range(2, K_SIM + 1):
    odd = (cur_sim & np.uint64(1)) == 1
    cur_sim = np.where(odd, (3 * cur_sim + 1) >> np.uint64(1), cur_sim >> np.uint64(1))
    keep = cur_sim >= x0_sim
    cur_sim = cur_sim[keep]
    x0_sim = x0_sim[keep]
    assert len(x0_sim) == (dp_counts[s] << (K_SIM - s)), f"Mismatch at K={s}: {len(x0_sim)} != {dp_counts[s] << (K_SIM - s)}"

sigmas = {K: dp_counts[K] / (1 << K) for K in range(10, 26)}

# Also vectorized Syracuse cycle-min rho_K up to K = 24 for direct apples-to-apples comparison
cur_cyc = np.array([1], dtype=np.uint64)
rhos_cyc = {}
for K in range(1, 25):
    M = np.uint64(1 << K)
    cands = cur_cyc if K == 1 else np.concatenate([cur_cyc, cur_cyc + (M >> np.uint64(1))])
    N = len(cands)
    c = np.full(N, M, dtype=np.uint64)
    d = cands.copy()
    r = cands.copy()
    keep_c = np.ones(N, dtype=bool)
    idx = np.arange(N)
    while len(idx) > 0:
        yc = 3 * c[idx]
        yd = 3 * d[idx] + 1
        while True:
            both_even = ((yc & np.uint64(1)) == 0) & ((yd & np.uint64(1)) == 0)
            if not np.any(both_even):
                break
            yc[both_even] >>= np.uint64(1)
            yd[both_even] >>= np.uint64(1)
        still = (yc & np.uint64(1)) == 0
        if not np.any(still):
            break
        idx_s = idx[still]
        yc_s, yd_s = yc[still], yd[still]
        c[idx_s], d[idx_s] = yc_s, yd_s
        dropped = (yc_s < M) & ((yc_s + yd_s) < (M + r[idx_s]))
        keep_c[idx_s[dropped]] = False
        idx = idx_s[~dropped]
    cur_cyc = cands[keep_c]
    if K >= 10:
        rhos_cyc[K] = len(cur_cyc) / (1 << K) * (2.0 / 3.0)

# Chernoff rate inf_{t>0} 0.5*(2^{-t} + (3/2)^t)
t_star = math.log(math.log(2.0) / math.log(1.5)) / math.log(3.0)
rho_star = 0.5 * (2.0 ** (-t_star) + 1.5 ** t_star)
rho_half = 0.5 * (2.0 ** (-0.5) + 1.5 ** 0.5)

ks_fit = np.arange(10, 25, dtype=float)
sl_stop, ic_stop = np.polyfit(ks_fit, np.log([sigmas[k] for k in range(10, 25)]), 1)
sl_cyc, ic_cyc = np.polyfit(ks_fit, np.log([rhos_cyc[k] for k in range(10, 25)]), 1)
lam_stop_fit = math.exp(sl_stop)
lam_cyc_fit = math.exp(sl_cyc)

assert abs(rho_star - 0.96590655) < 1e-6
assert dp_counts[24] == 286581 and dp_counts[25] == 573162 and sigmas[24] == sigmas[25]
assert all(sigmas[K] > rhos_cyc[K] for K in range(10, 25))
print(
    f"  * Exact Chernoff exponent: t_*={t_star:.6f}, rho_*=inf_t (2^-t+(3/2)^t)/2={rho_star:.6f} "
    f"(t=1/2 Cauchy-Schwarz (sqrt(2)+sqrt(6))/4={rho_half:.6f})"
)
print(
    f"  * Exact stopping-time sigma_K (DP == mod 2^24 vec): "
    f"sigma_10={sigmas[10]:.6f}, sigma_14={sigmas[14]:.6f}, sigma_18={sigmas[18]:.6f}, "
    f"sigma_24=sigma_25={sigmas[24]:.6f} (plateau at r_min=16)"
)
print(
    f"  * Local exponential fits (K=10..24): sigma_K ~ {math.exp(ic_stop):.4f} * {lam_stop_fit:.5f}^K "
    f"(K^-3/2 * rho_*^K slope) vs cycle-min rho_K ~ {math.exp(ic_cyc):.4f} * {lam_cyc_fit:.5f}^K "
    f"(rho_24={rhos_cyc[24]:.6f}, ratio sig_24/rho_24={sigmas[24]/rhos_cyc[24]:.4f}x)"
)


# =============================================================================
# [FA2] SPARSE PRIME |lam_2(P_p)| THROUGH p = 3,571 & 5x+1 7-ADIC TOWER
# =============================================================================
print("\n[FA2] SPARSE PRIME |lam_2(P_p(3x+1))| (p <= 3,571 < 0.701) & 5x+1 vs 3x+1 7-ADIC TOWER (P_7..P_343)")


def syracuse_orbit_blocks(m, a=3, b=1):
    visited = np.zeros(m, dtype=bool)
    visited[0] = True
    orbs_by_L = {}
    max_L = 1
    n_orbs = 0
    for s in range(1, m):
        if not visited[s]:
            orb = []
            c = s
            while not visited[c]:
                visited[c] = True
                orb.append(c)
                c = (2 * c) % m
            L = len(orb)
            max_L = max(max_L, L)
            n_orbs += 1
            orbs_by_L.setdefault(L, []).append(orb)
    blocks = []
    for L, orb_list in orbs_by_L.items():
        idx_arr = np.array(orb_list, dtype=np.int64)
        vs = np.empty(L, dtype=np.int64)
        vs[0] = L
        vs[1:] = L - np.arange(1, L, dtype=np.int64)
        mask = vs <= 1070
        row0 = np.zeros(L, dtype=np.float64)
        row0[mask] = np.ldexp(1.0, -vs[mask])
        if L <= 1020:
            row0 /= (1.0 - np.ldexp(1.0, -L))
        if L <= 64:
            ii = np.arange(L)
            Cmat = row0[(ii[None, :] - ii[:, None]) % L]
            blocks.append(("mat", idx_arr, Cmat, row0))
        else:
            Frow = np.conj(np.fft.rfft(row0, n=L))
            blocks.append(("fft", idx_arr, L, Frow, row0))
    tau = (a * np.arange(m, dtype=np.int64) + b) % m
    return blocks, tau, max_L, n_orbs


def syracuse_dense(m, a=3, b=1, dtype=np.float64):
    blocks, tau, max_L, n_orbs = syracuse_orbit_blocks(m, a, b)
    Q0 = np.zeros((m, m), dtype=dtype)
    Q0[0, 0] = 1.0
    for bspec in blocks:
        idx_arr = bspec[1]
        row0 = bspec[-1]
        L = len(row0)
        ii = np.arange(L)
        Cmat = row0[(ii[None, :] - ii[:, None]) % L].astype(dtype)
        for orb_idx in idx_arr:
            Q0[np.ix_(orb_idx, orb_idx)] = Cmat
    return Q0[tau, :], max_L, n_orbs


def lam2_arnoldi(p, a=3, b=1):
    blocks, tau, max_L, n_orbs = syracuse_orbit_blocks(p, a, b)
    def matvec(v):
        w = np.empty(p, dtype=np.float64)
        w[0] = v[0]
        for bspec in blocks:
            if bspec[0] == "mat":
                _, idx_arr, Cmat, _ = bspec
                w[idx_arr] = v[idx_arr] @ Cmat.T
            else:
                _, idx_arr, L, Frow, _ = bspec
                u = v[idx_arr]
                w[idx_arr] = np.fft.irfft(np.fft.rfft(u, n=L, axis=1) * Frow, n=L, axis=1)
        pv = w[tau]
        return pv - np.mean(pv)
    M = spla.LinearOperator((p, p), matvec=matvec, dtype=np.float64)
    rng = np.random.default_rng(42)
    v0 = rng.standard_normal(p)
    v0 -= np.mean(v0)
    vals = spla.eigs(M, k=6, which="LM", v0=v0, ncv=80, maxiter=2000, tol=1e-3, return_eigenvectors=False)
    return float(np.max(np.abs(vals))), max_L, n_orbs


sparse_specs = []
for p in (2399, 2731, 3001):
    lam2, L, d = lam2_arnoldi(p, 3, 1)
    assert lam2 < 0.701
    sparse_specs.append((p, L, d, lam2, "Arnoldi"))

P3571, L3571, d3571 = syracuse_dense(3571, 3, 1, dtype=np.float32)
ev3571 = np.sort(np.abs(la.eigvals(P3571, check_finite=False)))[::-1]
lam2_3571 = float(ev3571[1])
assert lam2_3571 < 0.701
sparse_specs.append((3571, L3571, d3571, lam2_3571, "float32-Schur"))

for p, L, d, l2, mth in sparse_specs:
    print(f"  * p={p:4d} (ord={L:4d}, d={d:3d}, {mth:13s}): |lam_2(P_p)| = {l2:.6f} (< 0.701)")

tower_res = {}
for a in (3, 5):
    spec_prev = None
    row = []
    for m in (7, 49, 343):
        Pm, L, d = syracuse_dense(m, a, 1, dtype=np.float64)
        raw_ev = la.eigvals(Pm, check_finite=False)
        if spec_prev is not None:
            inc_err = max(float(np.min(np.abs(raw_ev - ev0))) for ev0 in spec_prev)
            assert inc_err < 1e-12
        spec_prev = raw_ev
        mags = np.sort(np.abs(raw_ev))[::-1]
        C = Pm - np.ones((m, m)) / m
        sig2 = float(la.svdvals(C @ C, check_finite=False)[0])
        row.append((m, L, float(mags[1]), float(mags[2]), float(mags[3]), sig2))
    tower_res[a] = row
    print(
        f"  * 7-adic tower {a}x+1 (spec(P_7) subset spec(P_49) subset spec(P_343)): "
        + " -> ".join(f"P_{m}(ord={L}): |lam2|={l2:.6f},|lam4|={l4:.6f},sig2={s2:.6f}" for m, L, l2, _, l4, s2 in row)
    )
assert all(abs(r[2] - tower_res[5][0][2]) < 1e-12 for r in tower_res[5]) and tower_res[5][0][2] > 0.701


# =============================================================================
# [FA3] UNBOUNDED m = 13 [53..101], m = 14 [63..81], & DIRECT-RETURN 13..19 <= 200
# =============================================================================
print("\n[FA3] UNBOUNDED m = 13 [53..101] ([5..101] CLOSURE), m = 14 [63..81], & DR 13..19 (k <= 200)")


def unbounded_m_sweep(a_list, m_target):
    prim, sub, fixed1 = [], [], []
    max_b = (0, "")
    bgt1 = 0
    for a in a_list:
        pa = a ** m_target
        k0 = pa.bit_length()
        for is_p, k in ((True, k0), (False, k0 - 1)):
            sgn = 1 if is_p else -1
            p2 = 1 << k
            r = (Decimal(k) * ln2 / Decimal(m_target)).exp()
            b = max(1, int(Decimal(1) / ((r - Decimal(a)) if is_p else (Decimal(a) - r))) - 1)
            if is_p:
                while (a * b + 1) ** m_target >= p2 * (b ** m_target):
                    b += 1
            else:
                while (a * b - 1) ** m_target <= p2 * (b ** m_target):
                    b += 1
            lbl = f"{a}x+1" if is_p else f"{a}x-1"
            if b > max_b[0]:
                max_b = (b, f"{lbl} (K={k})")
            if b > 1:
                bgt1 += 1
            for x0 in range(1, b, 2):
                cur, seen, tv, ok = x0, [], 0, True
                for _ in range(m_target):
                    seen.append(cur)
                    y = a * cur + sgn
                    if y <= 0:
                        ok = False
                        break
                    v = (y & -y).bit_length() - 1
                    tv += v
                    cur = y >> v
                if ok and cur == x0 and tv == k and x0 == min(seen):
                    us = len(set(seen))
                    if us == 1:
                        fixed1.append(lbl)
                    elif us == m_target:
                        prim.append((lbl, tuple(seen)))
                    else:
                        sub.append((lbl, us, tuple(seen[:us])))
    return max_b, bgt1, prim, sub, fixed1


mb13, bg13, p13, s13, f13 = unbounded_m_sweep(range(53, 102, 2), 13)
mb14, bg14, p14, s14, f14 = unbounded_m_sweep(range(63, 82, 2), 14)
assert p13 == [] and s13 == [] and f13 == ["63x+1", "65x-1"] and mb13 == (23, "93x-1 (K=85)")
assert p14 == [] and s14 == [] and f14 == ["63x+1", "65x-1"] and mb14 == (5, "67x+1 (K=85)")
print(f"  * m=13 [53..101] (25 moduli, 50 signs -> [5..101] closure!): max_B_min={mb13}, B>1={bg13}, 0 primitive 13-cycles (sub=[], {len(f13)} {{1}}: {f13})")
print(f"  * m=14 [63..81]  (10 moduli, 20 signs): max_B_min={mb14}, B>1={bg14}, 0 primitive 14-cycles (sub=[], {len(f14)} {{1}}: {f14})")

dr_rows = []
for a in (13, 15, 17, 19):
    pa = 1
    rp, rm = [], []
    for k in range(1, 201):
        pa *= a
        k0 = pa.bit_length()
        p20, p21 = 1 << k0, 1 << (k0 - 1)
        r0 = (Decimal(k0) * ln2 / Decimal(k)).exp()
        b0 = max(1, int(Decimal(1) / (r0 - Decimal(a))) - 1)
        while (a * b0 + 1) ** k >= p20 * (b0 ** k):
            b0 += 1
        rp.append((k, k0, b0))
        r1 = (Decimal(k0 - 1) * ln2 / Decimal(k)).exp()
        b1 = max(1, int(Decimal(1) / (Decimal(a) - r1)) - 1)
        while (a * b1 - 1) ** k <= p21 * (b1 ** k):
            b1 += 1
        rm.append((k, k0 - 1, b1))
    for is_p, tbl, lbl in ((True, rp, f"{a}x+1"), (False, rm, f"{a}x-1")):
        bmax = max(b for _, _, b in tbl)
        pk = max(tbl, key=lambda t: t[2])
        sgn = 1 if is_p else -1
        prim_h, f1_cnt = [], 0
        for x0 in range(1, bmax, 2):
            need_ks = [k for k, _, b in tbl if x0 < b]
            mk = max(need_ks)
            cur, seen = x0, []
            for st in range(1, mk + 1):
                seen.append(cur)
                y = a * cur + sgn
                if y <= 0:
                    break
                cur = y >> ((y & -y).bit_length() - 1)
                if cur == x0 and st in need_ks and x0 == min(seen):
                    if len(set(seen)) == 1:
                        f1_cnt += 1
                    else:
                        prim_h.append((st, tuple(seen)))
        assert prim_h == [] and f1_cnt == (200 if lbl in ("15x+1", "17x-1") else 0)
        dr_rows.append((lbl, bmax, pk[0], pk[1], f1_cnt))

print(
    "  * Direct-return 13x+-1..19x+-1 (1<=C.K<=200, 8 signs): ALL 8/8 ZERO non-{1} cycles! "
    + ", ".join(f"{l}: B_max={bm}(k={k},K={K},{{1}}x{f1})" for l, bm, k, K, f1 in dr_rows)
)


# =============================================================================
# [FA4] 3x+1 OPT K = 16 (mod 65536) LEAVES + [1,253..1,501] ROUTE-C CENSUS
# =============================================================================
print("\n[FA4] 3x+1 OPT K = 16 (mod 65536) <= 10,000 SCOUT & FULL [1,253..1,501] ROUTE-C CENSUS (B=11, E=73, SCALE55)")

# 1) Verify exact 3x+1 barriers B_max(C.K <= 9,615) = 6,561,321 & B_max(C.K <= 10,000) = 7,797,317
log2_3_f = math.log2(3)
cands_3 = []
best_est = 0.0
for m in range(1, 10001):
    k = int(m * log2_3_f) + 1
    gap = k * math.log(2.0) - m * math.log(3.0)
    est = m / (3.0 * gap)
    if est > 0.8 * best_est or m in (9615, 10000):
        cands_3.append(m)
        if est > best_est:
            best_est = est

bmax_run = 0
b_at_9615 = 0
recs_3 = []
for m in sorted(set(cands_3)):
    p3 = 3 ** m
    k = p3.bit_length()
    p2 = 1 << k
    r = (Decimal(k) * ln2 / Decimal(m)).exp()
    b = max(1, int(Decimal(1) / (r - Decimal(3))) - 1)
    while (3 * b + 1) ** m >= p2 * (b ** m):
        b += 1
    if b > bmax_run:
        bmax_run = b
        recs_3.append((m, k, b))
    if m == 9615:
        b_at_9615 = bmax_run

assert b_at_9615 == 6561321 and bmax_run == 7797317 and recs_3[-2:] == [(8951, 14187, 6561321), (9616, 15241, 7797317)]

# 2) Build exact symbolic 2-adic drop-sieve up to K = 18
cur_s = [1]
sdict = {}
for k in range(1, 19):
    M = 1 << k
    cands = cur_s if k == 1 else (cur_s + [r + (M >> 1) for r in cur_s])
    nxt = []
    for r in cands:
        c, d = M, r
        dropped = False
        while (c & 1) == 0:
            yc, yd = 3 * c, 3 * d + 1
            while (yc & 1) == 0 and (yd & 1) == 0:
                yc >>= 1
                yd >>= 1
            if (yc & 1) == 0:
                c, d = yc, yd
            else:
                break
            if c < M and (c + d < M + r):
                dropped = True
                break
        if not dropped:
            nxt.append(r)
    cur_s = nxt
    sdict[k] = list(cur_s)

assert len(sdict[15]) == 1609 and len(sdict[16]) == 2904

for kb, B in ((9615, 6561321), (10000, 7797317)):
    curve_nest = []
    curve_raw = []
    for K in range(14, 19):
        M = 1 << K
        invM = M % 3
        eq1 = 0
        for r in sdict[K]:
            if r > B:
                continue
            mj = (B - r) // M
            if mj >= 1:
                bj = (-r * invM) % 3
                cb = (mj // 3) if bj == 0 else ((mj - bj) // 3 + 1 if mj >= bj else 0)
                eq1 += mj - cb
        sm_raw = sum(1 for x in range(5, M, 2) if x % 3 != 0)
        sm_nest = sum(1 for x in range(5, 1024, 2) if x % 3 != 0)
        for kk in range(10, K):
            off = 1 << kk
            sm_nest += sum(1 for rr in sdict[kk] if (rr + off) % 3 != 0)
        curve_raw.append((K, eq1 + sm_raw, (M // 2) + eq1 + sm_raw))
        curve_nest.append((K, eq1 + sm_nest, (M // 2) + eq1 + sm_nest))
    opt_nest = min(curve_nest, key=lambda t: t[2])
    assert opt_nest[0] == 16

    # Run exhaustive leaf Syracuse drop verification at K = 16 (mod 65536)
    M16 = 1 << 16
    leaves_16 = [x for x in range(5, M16, 2) if x % 3 != 0]
    for r in sdict[16]:
        j = 1
        while True:
            x = j * M16 + r
            if x > B:
                break
            if x % 3 != 0:
                leaves_16.append(x)
            j += 1
    max_st, max_v, max_x = 0, 0, None
    for x0 in leaves_16:
        cur, st = x0, 0
        while cur >= x0:
            st += 1
            y = 3 * cur + 1
            v = (y & -y).bit_length() - 1
            if v > max_v:
                max_v = v
            cur = y >> v
        if st > max_st:
            max_st = st
            max_x = x0
    r16 = [t for t in curve_raw if t[0] == 16][0]
    assert len(leaves_16) == r16[1] and max_st == 141 and max_v == 22
    print(
        f"  * 3x+1 C.K<={kb:5d} (B={B:9,d}): OPT K={opt_nest[0]} (mod 65536, 2904/32768=8.86%) | "
        f"raw_leaves={r16[1]:7,d} (W={r16[2]:7,d}), nest_leaves={opt_nest[1]:7,d} (W={opt_nest[2]:7,d}), "
        f"max_st={max_st}, max_v={max_v} (at x_0={max_x:,d})"
    )

# 3) Full [1,253..1,501] Route-C census (125 moduli = 750 cases, B=11, E=73, SCALE55)
def cf_conv(alpha, steps=90):
    a_cf, x = [], alpha
    for _ in range(steps):
        ai = int(x)
        a_cf.append(ai)
        frac = x - ai
        if frac < Decimal("1e-50"):
            break
        x = Decimal(1) / frac
    p_cf = [a_cf[0], a_cf[0] * a_cf[1] + 1]
    q_cf = [1, a_cf[1]]
    for i in range(2, len(a_cf)):
        p_cf.append(a_cf[i] * p_cf[-1] + p_cf[-2])
        q_cf.append(a_cf[i] * q_cf[-1] + q_cf[-2])
    return a_cf, p_cf, q_cf


def is_prime(n):
    return n > 1 and all(n % d != 0 for d in range(2, int(n ** 0.5) + 1))


k0_73 = (1 << 73) - 1
SCALE120 = 1 << 120
max_Ksm, max_br, max_e, max_st_rc = 0, 0, 0, 0
max_T_info = (0, "")
top_q_bridges = []
top_T_cases = []
over_B11_or_S55 = []
new_primes_rc, comp_max_pf = [], 0

for a in range(1253, 1502, 2):
    assert a.bit_length() == 11
    if is_prime(a):
        new_primes_rc.append(a)
    else:
        for d in range(3, a, 2):
            if a % d == 0 and is_prime(d):
                comp_max_pf = max(comp_max_pf, d)
    loga_d = Decimal(a).ln()
    alpha = loga_d / ln2
    La = int(loga_d * SCALE55) - 200
    Ua = int(loga_d * SCALE55) + 200
    a_cf, p_cf, q_cf = cf_conv(alpha)
    cands_gap = []
    for n in range(1, len(p_cf) - 1):
        pL, qL, pR, qR = (p_cf[n - 1], q_cf[n - 1], p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], p_cf[n - 1], q_cf[n - 1])
        if pL * U2_55 < qL * La and qR * Ua < pR * L2_55:
            cands_gap.append((pL, qL, pR, qR, qL * La - pL * U2_55, pR * L2_55 - qR * Ua))
        cs = set(range(1, min(a_cf[n + 1], 16)))
        pw = 16
        while pw < a_cf[n + 1]:
            cs.add(pw)
            pw *= 2
        if a_cf[n + 1] > 1:
            cs.add(a_cf[n + 1] - 1)
        for c in sorted(cs):
            ps = p_cf[n - 1] + c * p_cf[n]
            qs = q_cf[n - 1] + c * q_cf[n]
            pL, qL, pR, qR = (ps, qs, p_cf[n], q_cf[n]) if n % 2 == 1 else (p_cf[n], q_cf[n], ps, qs)
            if pL * U2_55 < qL * La and qR * Ua < pR * L2_55:
                cands_gap.append((pL, qL, pR, qR, qL * La - pL * U2_55, pR * L2_55 - qR * Ua))
        if q_cf[n] > 10 * k0_73:
            break

    ks_by_m = {}
    for m in (1, 2, 3):
        Dnum = math.ceil(float(sum(alpha ** j for j in range(m))) * 100.0)
        assert Dnum * (15000 * (11 ** 2) * (74 ** 4) + 4) * 1000 < (1 << 73) * 69314
        brs = []
        for pL, qL, pR, qR, gL_55, gR_55 in cands_gap:
            en = qL + qR - 1
            def ok(lo):
                eL = math.ceil(4.0 * math.log((m * qL * SCALE55) / (lo * gL_55)) / log2_f) if (m * qL * SCALE55) > (lo * gL_55) else 0
                eR = math.ceil(4.0 * math.log(1.0 + (m * qR * SCALE55) / (lo * gR_55)) / log2_f)
                return max(eL, eR) * Dnum <= 400 * lo
            if not ok(en):
                continue
            lo, hi = 1, en
            while lo < hi:
                mid = (lo + hi) // 2
                if ok(mid):
                    hi = mid
                else:
                    lo = mid + 1
            brs.append((lo, en, pL, qL, pR, qR, gL_55, gR_55))
        brs.sort(key=lambda b: (b[0], -b[1]))
        cur_end, best_st = -1, None
        for b in brs:
            if b[0] > cur_end + 1:
                best_st, cur_end = b[0], b[1]
            elif b[1] > cur_end:
                cur_end = b[1]
            if cur_end >= k0_73:
                break
        if cur_end < k0_73:
            over_B11_or_S55.append((a, m))
        assert cur_end >= k0_73
        ks = best_st - 1
        ks_by_m[m] = ks
        max_Ksm = max(max_Ksm, ks)
        cur = ks + 1
        nch = 0
        q_max_ch = 0
        while cur <= k0_73:
            bb = max((b for b in brs if b[0] <= cur <= b[1]), key=lambda b: b[1])
            lo_b, en_b, pL, qL, pR, qR, gL_55, gR_55 = bb
            eL = max(0, ((m * qL * SCALE55) ** 4 // max(1, (lo_b * gL_55) ** 4)).bit_length())
            while (m * qL * SCALE55) ** 4 > (1 << eL) * (lo_b * gL_55) ** 4:
                eL += 1
            eR = 0
            while (lo_b * gR_55 + m * qR * SCALE55) ** 4 > (1 << eR) * (lo_b * gR_55) ** 4:
                eR += 1
            assert max(eL, eR) * Dnum <= 400 * lo_b and pR * qL == pL * qR + 1
            max_e = max(max_e, eL, eR)
            q_max_ch = max(q_max_ch, qL, qR)
            nch += 1
            cur = en_b + 1
        max_br = max(max_br, nch)
        if m == 1 and q_max_ch > 4 * (10 ** 24):
            top_q_bridges.append((q_max_ch, a))

    km = max(ks_by_m.values())
    alpha_120 = int(alpha * SCALE120)
    pref_k = [0] * (km + 1)
    best_gm_sc = SCALE120
    best_gp_sc = SCALE120
    best_km_idx, best_kp_idx = 1, 1
    pref_k_m = [0] * (km + 1)
    pref_k_p = [0] * (km + 1)
    for K in range(1, km + 1):
        prod = K * alpha_120
        gm_sc = prod & (SCALE120 - 1)
        gp_sc = SCALE120 - gm_sc
        if gm_sc < best_gm_sc:
            best_gm_sc, best_km_idx = gm_sc, K
        if gp_sc < best_gp_sc:
            best_gp_sc, best_kp_idx = gp_sc, K
        pref_k_m[K] = best_km_idx
        pref_k_p[K] = best_kp_idx

    for m in (1, 2, 3):
        ks = ks_by_m[m]
        Kp = pref_k_p[ks]
        Km = pref_k_m[ks]
        gp = (int(Decimal(Kp) * alpha) + 1) * ln2 - Decimal(Kp) * loga_d
        gm = Decimal(Km) * loga_d - int(Decimal(Km) * alpha) * ln2
        Tp = int(Decimal(m) / (Decimal(a - 2) * gp))
        Tm = int(Decimal(m) / (Decimal(a - 2) * gm))
        if max(Tp, Tm) > max_T_info[0]:
            max_T_info = (max(Tp, Tm), f"{a}x{'+' if Tp >= Tm else '-'}1 (m={m})")
        if max(Tp, Tm) >= 150:
            top_T_cases.append((max(Tp, Tm), a, m, Tp, Tm))
        for ip, Tmax in ((True, Tp), (False, Tm)):
            sgn = 1 if ip else -1
            for x0 in range(1, Tmax + 1, 2):
                if a % 3 == 0 and x0 % 3 == 0:
                    continue
                cur, dl, st, ok = x0, m, 0, False
                while st < 200:
                    st += 1
                    y = a * cur + sgn
                    v = (y & -y).bit_length() - 1
                    nxt = y >> v
                    if nxt < x0:
                        ok = True
                        break
                    assert nxt != x0
                    if v >= 2:
                        if dl <= 1:
                            ok = True
                            break
                        dl -= 1
                    cur = nxt
                assert ok
                max_st_rc = max(max_st_rc, st)

top_q_bridges.sort(reverse=True)
top_T_cases.sort(reverse=True)
assert over_B11_or_S55 == [] and max_Ksm == 2410 and max_br == 8 and max_e == 665
assert max_T_info == (805, "1393x+1 (m=3)") and max_st_rc == 19
print(
    f"  * Route-C [1,253..1,501] (125 moduli = 750 cases, m=1..3, E=73 / 2^73-1): ALL 750/750 EMPTY (0 non-{{1}}, 0 {{1}})!"
)
print(
    f"    - Bridges above B=11 / SCALE55: 0/375 chains fail B=11 or SCALE55 (max_e={max_e}, "
    f"max_q={top_q_bridges[0][0]:.3e} at a={top_q_bridges[0][1]}, 27+ digits below 10^55)!"
)
print(
    f"    - Top q > 4e24 brackets: {[(a, f'{q:.3e}') for q, a in top_q_bridges]} | "
    f"{len(new_primes_rc)} new prime logs (N<=8 atanh terms) + {125-len(new_primes_rc)} composites (max_pf={comp_max_pf})"
)
print(
    f"    - Budgets: max K_sm={max_Ksm}, max brackets={max_br}, max T={max_T_info[0]} ({max_T_info[1]}), max_st={max_st_rc}; "
    f"top T>=150: {[(a, m, Tp, Tm) for _, a, m, Tp, Tm in top_T_cases]}"
)

elapsed = time.perf_counter() - t0
print(f"\nALL REPORT FA ASSERTIONS PASSED | elapsed = {elapsed:.2f}s (< 10.0s)")
assert elapsed < 10.0
