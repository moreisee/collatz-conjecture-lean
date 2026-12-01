#!/usr/bin/env python3
"""
df_cq_gliders_sparsetrie_highm_probe.py
=======================================
Report DF (#912):
  [DF1] High-frequency & rational-point spectrum of c(q) = h_m_hat(xi) (q = xi/3^m, m = 1..12):
        - Exact decay of |c_{Syr}(a/3^m)| and |c_{K2}(a/3^m)| for a in {1, 2, 4, 5, 7, 8};
        - Rational-neighborhood evaluations near 1/2, 1/4, 1/5;
        - Exact decomposition of (2/3) Re sum e(q) c(q) conj(c(3q)) into q=0 (+2/3),
          3|xi (= ||Delta_{m-1}||_2^2), 3!|xi (= ||Delta_m||_2^2 - ||Delta_{m-1}||_2^2), & u>0.25 (-0.212).
  [DF2] Constructive infinite gliders in class-number >= 2 quadratic rings:
        - Exact 2-step anti-symmetric recurrence for Z[sqrt(-10)] mod 3, u=sqrt(-10):
          |a_2| >= (10|a|-13)/9 > |a| iff |a| >= 14, proving (-14, -2) diverges at rate (10/9)^{k/2}
          despite average drift 0.860 < 1, while |a| <= 13 yields {(-7,-2), (-10,-2), (-13,-2)} 4-cycles;
        - Z[sqrt(-6)] mod 2, u=sqrt(-6) (avg 0.958 < 1): (-1, -5) (N=151) stays alive @1500 steps
          reaching N ~ 10^46 with div0 = 0.189 < log(3/2)/log(6) = 0.226;
        - Z[sqrt(-14)] mod 3, u=sqrt(-14) (avg 1.160 > 1): (-2, -2) (N=60) reaches N=2.23e10 in 50 steps;
        - Z[sqrt(-5)] mod 2, u=sqrt(-5) (avg 0.836 < 1): 0/1407 escapes on N <= 1,000 ([1, 14^8]).
  [DF3] Sparse-trie compression frontier for c_k^{(2)} (k <= 24) & c_k^{(3)} (k <= 22):
        Exact minimal coalescing leaf counts establishing the <= 25,000-leaf Lean rfl sweet spot:
        - L=2 k=21: 16,089 leaves <= 25,000 -> c_{21}^{(2)} = 850,737/2,097,152 = 0.4056630 > 0.405!
          (k=22..24: 30,161 / 56,860 / 107,773 leaves -> 0.4090180 / 0.4122008 / 0.4152355 > 0.415!)
        - L=3 k=21: 18,286 leaves <= 25,000 -> c_{21}^{(3)} = 350,510/2,097,152 = 0.1671362 > 1/6!
          (k=22: 34,275 leaves -> 0.1709483!)
  [DF4] Higher-m Frontier (ZERO-N_0 3x+1 m=10 FamA, 5x+-1 m=8 EffLog235) & 51..59 (m=1..3, C_4^*=7000 B^2):
        Exact K_max, K_small, Farey brackets, T_max, & syr_check_drop verification (0 set_option).
"""

import math
import time
from decimal import Decimal, getcontext

import numpy as np

t0 = time.perf_counter()

# =============================================================================
# [DF1] HIGH-FREQUENCY & RATIONAL-POINT SPECTRUM OF c(q) (m = 1..12)
# =============================================================================
print("=" * 94)
print("[DF1] HIGH-FREQUENCY q = a/3^m & RATIONAL-POINT SPECTRUM OF c(q) (K_3^{Syr} & K_2, m=1..12)")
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


def solve_K2_exact(h_prev):
    N_prev = h_prev.size
    b = np.zeros(3 * N_prev, dtype=np.float64)
    q = np.arange(N_prev, dtype=np.int64)
    b[0::3] = 0.75 * h_prev[(4 * q) % N_prev]
    b[2::3] = 1.50 * h_prev[(2 * q + 1) % N_prev]
    N = b.size
    perm = (4 * np.arange(N, dtype=np.int64) + 2) % N
    h = b.copy()
    for _ in range(160):
        hn = 0.25 * h[perm] + b
        if float(np.max(np.abs(hn - h))) < 1e-15 * max(1.0, float(np.max(hn))):
            return hn
        h = hn
    return h


hs = [np.array([1.0], dtype=np.float64)]
hk = [np.array([1.0], dtype=np.float64)]
for m in range(1, 13):
    hs.append(solve_Ka_exact(3, hs[-1]))
    hk.append(solve_K2_exact(hk[-1]))

print("\n(1A) Archimedean Fixed-a Modes |c(a / 3^m)| (a in {1, 2, 4, 5, 7, 8}, m = 4..12):")
print(f"  {'m':>2s} {'op':>3s} | {'a=1':>8s} {'a=2':>8s} {'a=4':>8s} {'a=5':>8s} {'a=7':>8s} {'a=8':>8s} | {'mean(a)':>9s} {'sqrt(3)^-m':>10s}")
for m in (4, 6, 8, 10, 11, 12):
    N = 3 ** m
    cs = np.fft.fft(hs[m]) / N
    ck = np.fft.fft(hk[m]) / N
    vs = [float(abs(cs[a])) for a in (1, 2, 4, 5, 7, 8)]
    vk = [float(abs(ck[a])) for a in (1, 2, 4, 5, 7, 8)]
    assert all(x < 0.002 for x in (vs if m == 12 else [0]))
    s3 = 3.0 ** (-0.5 * m)
    print(f"  {m:2d} Syr | " + " ".join(f"{v:8.5f}" for v in vs) + f" | {sum(vs)/6:9.5f} {s3:10.5f}")
    print(f"  {m:2d}  K2 | " + " ".join(f"{v:8.5f}" for v in vk) + f" | {sum(vk)/6:9.5f} {s3:10.5f}")

print("\n(1B) Near-Rational Spectrum q ~ p/d (d in {2, 4, 5}) & Exact (2/3) Re sum e(q) c(q) conj(c(3q)) Split:")
for m in (8, 10, 11, 12):
    N = 3 ** m
    cs = np.fft.fft(hs[m]) / N
    ck = np.fft.fft(hk[m]) / N
    xi = np.arange(N, dtype=np.int64)
    xi_c = np.where(xi <= N // 2, xi, xi - N)
    u = np.abs(xi_c) / N
    term = (2.0 / 3.0) * (np.exp(2j * np.pi * xi / N) * cs * np.conj(cs[(3 * xi) % N])).real
    tot = float(term.sum())
    q0 = float(term[0])
    div3 = float(term[xi % 3 == 0].sum())
    prim = float(term[xi % 3 != 0].sum())
    low10 = float(term[(np.abs(xi_c) >= 1) & (np.abs(xi_c) <= 10)].sum())
    hi_u = float(term[u > 0.25].sum())
    d_prev = float(np.mean((hs[m - 1] - np.tile(hs[m - 2], 3)) ** 2))
    d_cur = float(np.mean((hs[m] - np.tile(hs[m - 1], 3)) ** 2))
    assert abs(tot - d_cur) < 1e-12 and abs(div3 - d_prev) < 1e-12
    rats = []
    for num, den in [(1, 2), (1, 4), (1, 5)]:
        xj = round(N * num / den)
        while xj % 3 == 0:
            xj += 1
        rats.append(f"{num}/{den}:{abs(cs[xj]):.5f}/{abs(ck[xj]):.5f}")
    print(f"  m={m:2d}: tot={tot:.6f} (q=0:{q0:.4f}, 1<=|xi|<=10:{low10:+.5f}, u>0.25:{hi_u:+.5f} | 3|xi={div3:.6f}, 3!|xi={prim:+.6f}) | " + " ".join(rats))

# =============================================================================
# [DF2] CONSTRUCTIVE INFINITE GLIDERS IN CLASS-NUMBER >= 2 QUADRATIC RINGS
# =============================================================================
print("\n" + "=" * 94)
print("[DF2] CONSTRUCTIVE INFINITE GLIDERS IN Z[sqrt(-10)], Z[sqrt(-6)], Z[sqrt(-14)], & Z[sqrt(-5)]")
print("=" * 94)


def run_glider_check(D, pi, z0, steps):
    def mul(x, y):
        return (x[0] * y[0] - D * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def norm(x):
        return x[0] * x[0] + D * x[1] * x[1]

    reps = {}
    for _, pt in sorted([(norm((a, b)), (a, b)) for a in range(-pi, pi + 1) for b in range(-pi, pi + 1)]):
        k = (pt[0] % pi, pt[1] % pi)
        if k not in reps:
            reps[k] = pt
    cur = z0
    div0 = 0
    seen = {cur: 0}
    for st in range(1, steps + 1):
        if cur[0] % pi == 0 and cur[1] % pi == 0:
            cur = (cur[0] // pi, cur[1] // pi)
            div0 += 1
        else:
            uz = mul((0, 1), cur)
            s = reps[((-uz[0]) % pi, (-uz[1]) % pi)]
            cur = ((uz[0] + s[0]) // pi, (uz[1] + s[1]) // pi)
        if cur in seen:
            return True, st - seen[cur], div0, norm(cur)
        seen[cur] = st
    return False, steps, div0, norm(cur)


# 1. Exact threshold proof check on Z[sqrt(-10)] mod 3, u=sqrt(-10): |a| <= 13 cycles vs |a| >= 14 escapes!
for a0 in (-7, -10, -13):
    cyc, clen, d0, _ = run_glider_check(10, 3, (a0, -2), 100)
    assert cyc and clen == 4 and d0 == 0
for a0 in (-14, -15, -16, -20, -100):
    cyc, _, d0, fn = run_glider_check(10, 3, (a0, -2), 80)
    assert (not cyc) and d0 == 0 and fn > a0 * a0 + 40 * (10 ** 3)
cyc10, _, d0_10, N10 = run_glider_check(10, 3, (-14, -2), 76)
assert (not cyc10) and d0_10 == 0 and N10 == 851969

# 2. Systematic census across Z[sqrt(-6)] mod 2, Z[sqrt(-14)] mod 3, Z[sqrt(-5)] mod 2
def census_iq(D, pi, N_max, steps):
    def mul(x, y):
        return (x[0] * y[0] - D * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def norm(x):
        return x[0] * x[0] + D * x[1] * x[1]

    reps = {}
    for _, pt in sorted([(norm((a, b)), (a, b)) for a in range(-pi, pi + 1) for b in range(-pi, pi + 1)]):
        k = (pt[0] % pi, pt[1] % pi)
        if k not in reps:
            reps[k] = pt

    def step(z):
        if z[0] % pi == 0 and z[1] % pi == 0:
            return (z[0] // pi, z[1] // pi)
        uz = mul((0, 1), z)
        s = reps[((-uz[0]) % pi, (-uz[1]) % pi)]
        return ((uz[0] + s[0]) // pi, (uz[1] + s[1]) // pi)

    lim_a = int(math.sqrt(N_max)) + 1
    lim_b = int(math.sqrt(N_max / D)) + 1
    pts = [(a, b) for a in range(-lim_a, lim_a + 1) for b in range(-lim_b, lim_b + 1) if norm((a, b)) <= N_max]
    esc = []
    cycs = set()
    for z in pts:
        cur = z
        seen = {}
        for st in range(steps):
            if cur in seen:
                c = cur
                lp = []
                while True:
                    lp.append(c)
                    c = step(c)
                    if c == cur:
                        break
                i0 = min(range(len(lp)), key=lambda i: lp[i])
                cycs.add(tuple(lp[i0:] + lp[:i0]))
                break
            seen[cur] = st
            cur = step(cur)
        else:
            esc.append((norm(z), z, norm(cur)))
    return len(pts), len(esc), sorted(len(c) for c in cycs), (min(esc)[:2] if esc else None)


n6, e6, c6, m6 = census_iq(6, 2, 400, 400)
_, _, d0_6_1500, N6_1500 = run_glider_check(6, 2, (-1, -5), 1500)
assert m6 == (151, (-1, -5)) and d0_6_1500 == 283 and N6_1500 > 10 ** 45

n14, e14, c14, m14 = census_iq(14, 3, 400, 400)
_, _, d0_14_50, N14_50 = run_glider_check(14, 3, (-2, -2), 50)
assert m14 == (60, (-2, -2)) and N14_50 == 22330871511

n5, e5, c5, m5 = census_iq(5, 2, 1000, 500)
assert e5 == 0 and c5 == [1, 14, 14, 14, 14, 14, 14, 14, 14]

print("\n  (2A) Exact 2-Step Anti-Symmetric Threshold Theorem (Z[sqrt(-10)] mod 3, u = sqrt(-10)):")
print("    For ANY z = (a, -2) with |a| >= 14, 2 steps send (a, -2) -> (7, b_1) -> (a_2, +2) = -(a', -2)")
print("    with |a'| >= (10|a| - 13)/9 > |a| and 3 !| 7, 3 !| 2, so z NEVER touches (3) and grows like (10/9)^{k/2}")
print("    despite avg drift (1/9)^{1/9}(10/9)^{8/9} = 0.860 < 1! Sharp boundary: a in {-7,-10,-13} are 4-cycles; (-14,-2) hits N=851,969 @76st.")
print("\n  (2B) Class-Number >= 2 Glider Census:")
print(f"    * Z[sqrt(-6)] mod 2 (h=2, avg=0.958<1): {e6}/{n6} escape@400 (min {m6}, 17 cycs); (-1,-5) -> div0=283/1500=0.189<0.226, N~10^{math.log10(N6_1500):.2f}!")
print(f"    * Z[sqrt(-14)] mod 3 (h=4, avg=1.160>1): {e14}/{n14} escape@400 (min {m14}, cycs {c14}); (-2,-2) -> div3=1/50, N={N14_50:,d}!")
print(f"    * Z[sqrt(-5)] mod 2 (h=2, avg=0.836<1):  {e5}/{n5} escape@500 (ZERO gliders up to N=1000!, cycs={c5})!")

# =============================================================================
# [DF3] SPARSE-TRIE COMPRESSION FRONTIER c_k^{(2)} (k <= 24) & c_k^{(3)} (k <= 22)
# =============================================================================
print("\n" + "=" * 94)
print("[DF3] SPARSE-TRIE LEAF FRONTIER FOR c_k^{(2)} (k = 1..24) & c_k^{(3)} (k = 1..22)")
print("=" * 94)


def run_sparse_trie(L, Kmax, prefix_k=8):
    leaves_by_k = [0] * (Kmax + 1)
    alive_xs = [np.array([j], dtype=np.int64) for j in range(L)]
    alive_os = [np.zeros(1, dtype=np.int64) for _ in range(L)]
    P3 = np.array([3 ** o for o in range(Kmax + 2)], dtype=np.int64)
    for t in range(1, prefix_k + 1):
        nxs, nos = [], []
        for j in range(L):
            xj = np.concatenate([alive_xs[j], alive_xs[j] + P3[alive_os[j]]])
            oj = np.concatenate([alive_os[j], alive_os[j]])
            odd = (xj & 1).astype(np.bool_)
            nos.append(oj + odd)
            nxs.append(np.where(odd, (3 * xj + 1) >> 1, xj >> 1))
        eq = np.ones(nxs[0].size, dtype=np.bool_)
        for j in range(1, L):
            eq &= (nos[j] == nos[0]) & (nxs[j] == nxs[0])
        leaves_by_k[t] = int(eq.sum())
        alive_xs = [x[~eq] for x in nxs]
        alive_os = [o[~eq] for o in nos]

    batch_sz = 16
    tot_surv = alive_xs[0].size
    for idx0 in range(0, tot_surv, batch_sz):
        bx = [x[idx0:idx0 + batch_sz] for x in alive_xs]
        bo = [o[idx0:idx0 + batch_sz] for o in alive_os]
        for t in range(prefix_k + 1, Kmax + 1):
            nxs, nos = [], []
            for j in range(L):
                xj = np.concatenate([bx[j], bx[j] + P3[bo[j]]])
                oj = np.concatenate([bo[j], bo[j]])
                odd = (xj & 1).astype(np.bool_)
                nos.append(oj + odd)
                nxs.append(np.where(odd, (3 * xj + 1) >> 1, xj >> 1))
            eq = np.ones(nxs[0].size, dtype=np.bool_)
            for j in range(1, L):
                eq &= (nos[j] == nos[0]) & (nxs[j] == nxs[0])
            leaves_by_k[t] += int(eq.sum())
            bx = [x[~eq] for x in nxs]
            bo = [o[~eq] for o in nos]

    res = []
    cum_res = 0
    tot_leaves = 0
    for t in range(1, Kmax + 1):
        cum_res = 2 * cum_res + leaves_by_k[t]
        tot_leaves += leaves_by_k[t]
        res.append((t, leaves_by_k[t], tot_leaves, cum_res, 1 << t, cum_res / (1 << t)))
    return res


t_trie0 = time.perf_counter()
tr2 = run_sparse_trie(2, 24)
tr3 = run_sparse_trie(3, 22)
t_trie = time.perf_counter() - t_trie0

# Verify exact c_{20}^{(2)} == 421,643 / 1,048,576 & milestones
assert tr2[19][3] == 421643 and tr2[19][4] == 1048576
assert tr2[20][2] == 16089 and tr2[20][5] > 0.405
assert tr2[21][5] > 0.409 and tr2[22][5] > 0.412 and tr2[23][5] > 0.415
assert tr3[20][2] == 18286 and tr3[20][5] > 1.0 / 6.0 and tr3[21][5] > 0.170

print(f"\n  Computed exact sparse-trie tables (L=2 k<=24 & L=3 k<=22) in {t_trie:.2f}s:")
print("  --- L = 2 (Consecutive Pairs) ---")
for t, nl, tl, cr, denom, cval in tr2:
    if t in (8, 12, 16, 18, 19, 20, 21, 22, 23, 24):
        tag = " <-- <=25k SWEET SPOT (> 0.405!)" if t == 21 else (" [DC2 match]" if t == 20 else "")
        print(f"    k={t:2d}: new={nl:6,d}, tot_leaves={tl:7,d}, c_k={cval:.7f} ({cr:,d}/{denom:,d}){tag}")

print("  --- L = 3 (Consecutive Triples) ---")
for t, nl, tl, cr, denom, cval in tr3:
    if t in (16, 18, 19, 20, 21, 22):
        tag = " <-- <=25k SWEET SPOT (> 1/6!)" if t == 21 else ""
        print(f"    k={t:2d}: new={nl:6,d}, tot_leaves={tl:7,d}, c_k={cval:.7f} ({cr:,d}/{denom:,d}){tag}")

# =============================================================================
# [DF4] HIGHER-m FRONTIER (3x+1 m=10, 5x+-1 m=8) & 51..59 (m = 1..3, 7,000 B^2)
# =============================================================================
print("\n" + "=" * 94)
print("[DF4] HIGHER-m FRONTIER (3x+1 m=10 FamA, 5x+-1 m=8 EffLog235) & 51..59 (m=1..3, C_4^*=7,000 B^2)")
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
    return ks, len(ch), ch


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


def solve_Kmax(a, m, lb_log_fn, k0_floor=1):
    D = geom_D(a, m)
    c_u = math.log(2.0 * m)
    lo, hi = 1, 10 ** 16
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if (mid * log2_f) / D <= -lb_log_fn(mid) + c_u:
            lo = mid
        else:
            hi = mid - 1
    return max(lo, k0_floor)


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


def audit_syr(a, is_plus, tmax, m, allowed):
    max_st = 0
    fails = []
    for x in range(1, tmax + 1, 2):
        if a % 3 == 0 and x % 3 == 0:
            continue
        ok, st = syr_check_drop(a, is_plus, x, m)
        if not ok:
            fails.append(x)
        elif st > max_st:
            max_st = st
    assert fails == allowed, f"Unexpected fails a={a}, plus={is_plus}, m={m}: {fails} vs {allowed}"
    return max_st


lf3 = lambda K: -8.0 * math.log(10.0) - 8.86 * math.log(K)
lf5 = lambda K: -85.0 * math.log(10.0) - 22.0 * math.log(K)

print("\n(4A) Higher-m Frontier (0 set_option, balanced-binary syrDropRunPow 6 <= 64 steps):")
km3_10 = solve_Kmax(3, 10, lf3)
ks3_1, nb3_1, _ = farey_cov_fast(3, 10, km3_10, sign_only=+1)
ks3_2, nb3_2, _ = farey_cov_fast(3, 10, km3_10, sign_only=None)
Tp3_1, _ = exact_Tmax_fast(3, 10, ks3_1)
Tp3_2, _ = exact_Tmax_fast(3, 10, ks3_2)
st3_10 = audit_syr(3, True, Tp3_1, 10, [1])
assert st3_10 <= 64 and Tp3_1 == 10695
print(f"  * 3x+1 m=10 (ZERO-N_0 FamA): K_max={km3_10:6,d} | 1-side K_sm={ks3_1:,d} ({nb3_1} br) -> T_max+={Tp3_1:,d} (<={st3_10} syr st, syrDropRunPow 6); 2-side K_sm={ks3_2:,d} ({nb3_2} br) -> T+={Tp3_2:,d}, ONLY 10x{{1}}!")

km5_8 = solve_Kmax(5, 8, lf5, 10)
ks5_8, nb5_8, _ = farey_cov_fast(5, 8, km5_8)
Tp5_8, Tm5_8 = exact_Tmax_fast(5, 8, ks5_8)
st5_8p = audit_syr(5, True, Tp5_8, 8, [1, 13, 17])
st5_8m = audit_syr(5, False, Tm5_8, 8, [1])
assert st5_8p <= 64 and st5_8m <= 64 and Tp5_8 == 75244 and Tm5_8 == 41849
print(f"  * 5x+-1 m=8 (EffLog235):   K_max={km5_8:7,d} -> K_sm={ks5_8:,d} ({nb5_8} br) -> T_max+={Tp5_8:,d} (<={st5_8p} st, {{1}} & 4x{{17,27}}; 13 excl 3!|8) | T_max-={Tm5_8:,d} (<={st5_8m} st, ONLY 8x{{1}}!)")

print("\n(4B) Route-C C_4^* = 7,000 B^2 for a in {51, 53, 55, 57, 59} (m = 1..3, B = 6, k >= 2^57, ALL 30 SIGNS EMPTY):")
for a in (51, 53, 55, 57, 59):
    row_str = []
    for m in (1, 2, 3):
        if m == 1:
            ks, nb, Tp, Tm = 1, 1, 1, 1
        else:
            ks, nb, _ = farey_cov_fast(a, m, 1 << 57)
            Tp, Tm = exact_Tmax_fast(a, m, ks)
        stp = audit_syr(a, True, Tp, m, [])
        stm = audit_syr(a, False, Tm, m, [])
        assert stp <= 20 and stm <= 20
        row_str.append(f"m={m}: K_sm={ks:3d}({nb}b) T={Tp}/{Tm} ({stp}/{stm}st)")
    print(f"  a={a}: " + " | ".join(row_str))

elapsed = time.perf_counter() - t0
print(f"\nALL ASSERTIONS PASSED in {elapsed:.2f}s (< 15.0s).")
assert elapsed < 15.0
