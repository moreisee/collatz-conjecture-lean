#!/usr/bin/env python3
"""
coalescence_probe.py
====================
Exact 2-adic algebraic equal-time coalescence probe for compressed Collatz
T(x) = x/2 (even), (3x + 1)/2 (odd) on consecutive pairs (n, n + 1) and (n, n + d) (#301).

Exact 2-adic identity:
  For n = 2^t q + r (0 <= r < 2^t),
    T^t(2^t q + r)     = 3^{o_t(r)}     * q + T^t(r)
    T^t(2^t q + r + d) = 3^{o_t(r + d)} * q + T^t(r + d)
  Hence T^t(n) = T^t(n + d) identically for ALL n == r (mod 2^t) iff
    o_t(r) == o_t(r + d)  AND  T^t(r) == T^t(r + d).

Parts:
  1. Exact pruned 2-adic BFS enumeration of c_alg(t) up to t = 24 (16.7M classes)
     for d = 1, exact c_alg^{(d)}(t) for d in {1..6} up to t = 21,
     and exact triple coalescence (n, n+1, n+2) up to t = 20.
  2. Exact chunked 2-adic Monte Carlo (100,000 independent seeds, t up to 5,000,
     mathematically identical to 5,000+-bit uniform seeds) measuring 1 - c_alg(t)
     and fitting the exact power-law exponent alpha in 1 - c_alg(t) ~ C * t^{-alpha}.
  3. Diagnostic mechanism on uncoalesced pairs:
       - Walk D_t = o_t(r) - o_t(r + 1): mean, Var(D_t)/t, return probability P(D_t = 0).
       - Distribution of integer gap Delta_t = T^t(r + 1) - T^t(r) conditioned on D_t = 0:
         P(Delta_t = 0 | D_t = 0) across t-bins (all returns & fresh returns after D != 0),
         plus median |Delta_t| and P(|Delta_t| <= k | D_t = 0).
       - Exact parity-bit correlation Corr(b_t(r), b_t(r + 1) | uncoalesced) & P(b_t(r)=b_t(r+1)).
  4. Real-orbit vs 2-adic algebraic coalescence on ALL n in [1, 10^6] (and MC at 2^30, 2^50):
       - Algebraic equal-time coalescence before hitting 1,
       - Accidental equal-time collision (o_t(n) != o_t(n+1)) before 1,
       - Equal total stopping time tau(n) = tau(n+1),
       - Unequal-time coalescence before 1 (T^i(n) = T^j(n+1) > 1),
       - Comparison against c_alg(t_typ(X)) across scales!
"""

import math
import time
import numpy as np


# =============================================================================
# PART 1: Exact Pruned 2-Adic BFS Enumeration of c_alg(t)
# =============================================================================

POW3_U64 = np.array([3 ** k for k in range(40)], dtype=np.uint64)


def exact_c_alg_pair(d, t_max, chunk_split=15):
    """
    Exact pruned 2-adic BFS for pair (n, n + d) up to depth t_max (t_max <= 38 safe in uint64).
    Returns:
      coal_new[t] : exact number of newly coalesced leaves at depth t (weight 2^{-t})
      c_alg[t]    : exact cumulative coalesced density at depth t
      uncoal[t]   : exact number of surviving uncoalesced leaves at depth t
    Uses vectorized chunked BFS below depth `chunk_split` to keep memory tiny (< 60 MB).
    """
    # Step 1: BFS from t = 0 to min(t_max, chunk_split)
    t_mid = min(t_max, chunk_split)
    x = np.array([0], dtype=np.uint64)
    y = np.array([d], dtype=np.uint64)
    ox = np.array([0], dtype=np.uint8)
    oy = np.array([0], dtype=np.uint8)

    coal_new = [0] * (t_max + 1)
    uncoal_cnt = [0] * (t_max + 1)
    uncoal_cnt[0] = 1

    def advance_level(x_arr, y_arr, ox_arr, oy_arr):
        """Expand all active leaves by 1 bit -> (new_coal_count, x_next, y_next, ox_next, oy_next)."""
        n = x_arr.size
        if n == 0:
            return 0, x_arr, y_arr, ox_arr, oy_arr
        bx = x_arr & np.uint64(1)
        by = y_arr & np.uint64(1)
        p3x = POW3_U64[ox_arr]
        p3y = POW3_U64[oy_arr]

        # Child 0 (q = 0): T(x), T(y)
        # T(u) = u>>1 if even else (3*u + 1)>>1
        x0 = np.where(bx == 0, x_arr >> np.uint64(1), (x_arr * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
        y0 = np.where(by == 0, y_arr >> np.uint64(1), (y_arr * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
        ox0 = ox_arr + bx.astype(np.uint8)
        oy0 = oy_arr + by.astype(np.uint8)

        # Child 1 (q = 1): T(x + 3^ox), T(y + 3^oy); parities flip!
        x1_in = x_arr + p3x
        y1_in = y_arr + p3y
        x1 = np.where(bx == 1, x1_in >> np.uint64(1), (x1_in * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
        y1 = np.where(by == 1, y1_in >> np.uint64(1), (y1_in * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
        ox1 = ox_arr + (np.uint64(1) - bx).astype(np.uint8)
        oy1 = oy_arr + (np.uint64(1) - by).astype(np.uint8)

        # Concatenate children & prune coalesced (x == y and ox == oy)
        xc = np.concatenate((x0, x1))
        yc = np.concatenate((y0, y1))
        oxc = np.concatenate((ox0, ox1))
        oyc = np.concatenate((oy0, oy1))

        coal = (xc == yc) & (oxc == oyc)
        n_coal = int(np.count_nonzero(coal))
        keep = ~coal
        return n_coal, xc[keep], yc[keep], oxc[keep], oyc[keep]

    for t in range(1, t_mid + 1):
        nc, x, y, ox, oy = advance_level(x, y, ox, oy)
        coal_new[t] = nc
        uncoal_cnt[t] = int(x.size)

    # Step 2: If t_max > t_mid, process leaves at t_mid in chunks!
    if t_max > t_mid and x.size > 0:
        # Target max chunk expansion: each leaf expands by <= 2^(t_max - t_mid)
        rem = t_max - t_mid
        # Choose chunk size so peak array size ~ 500,000
        chunk_sz = max(1, min(x.size, 400_000 // (1 << min(rem, 12))))
        for start in range(0, x.size, chunk_sz):
            xc = x[start:start + chunk_sz]
            yc = y[start:start + chunk_sz]
            oxc = ox[start:start + chunk_sz]
            oyc = oy[start:start + chunk_sz]
            for t in range(t_mid + 1, t_max + 1):
                nc, xc, yc, oxc, oyc = advance_level(xc, yc, oxc, oyc)
                coal_new[t] += nc
                uncoal_cnt[t] += int(xc.size)

    c_alg = [0.0] * (t_max + 1)
    acc = 0.0
    for t in range(1, t_max + 1):
        acc += coal_new[t] / float(1 << t)
        c_alg[t] = acc
    return coal_new, c_alg, uncoal_cnt


def exact_c_alg_triple(t_max, chunk_split=14):
    """Exact pruned 2-adic BFS for triple (n, n + 1, n + 2) coalescing simultaneously
    (x == y == z and ox == oy == oz)."""
    t_mid = min(t_max, chunk_split)
    x = np.array([0], dtype=np.uint64)
    y = np.array([1], dtype=np.uint64)
    z = np.array([2], dtype=np.uint64)
    ox = np.array([0], dtype=np.uint8)
    oy = np.array([0], dtype=np.uint8)
    oz = np.array([0], dtype=np.uint8)

    coal_new = [0] * (t_max + 1)
    uncoal_cnt = [0] * (t_max + 1)
    uncoal_cnt[0] = 1

    def adv3(xa, ya, za, oxa, oya, oza):
        if xa.size == 0:
            return 0, xa, ya, za, oxa, oya, oza
        bx = xa & np.uint64(1)
        by = ya & np.uint64(1)
        bz = za & np.uint64(1)
        p3x, p3y, p3z = POW3_U64[oxa], POW3_U64[oya], POW3_U64[oza]

        x0 = np.where(bx == 0, xa >> np.uint64(1), (xa * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
        y0 = np.where(by == 0, ya >> np.uint64(1), (ya * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
        z0 = np.where(bz == 0, za >> np.uint64(1), (za * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
        ox0 = oxa + bx.astype(np.uint8)
        oy0 = oya + by.astype(np.uint8)
        oz0 = oza + bz.astype(np.uint8)

        x1i, y1i, z1i = xa + p3x, ya + p3y, za + p3z
        x1 = np.where(bx == 1, x1i >> np.uint64(1), (x1i * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
        y1 = np.where(by == 1, y1i >> np.uint64(1), (y1i * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
        z1 = np.where(bz == 1, z1i >> np.uint64(1), (z1i * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
        ox1 = oxa + (np.uint64(1) - bx).astype(np.uint8)
        oy1 = oya + (np.uint64(1) - by).astype(np.uint8)
        oz1 = oza + (np.uint64(1) - bz).astype(np.uint8)

        xc = np.concatenate((x0, x1))
        yc = np.concatenate((y0, y1))
        zc = np.concatenate((z0, z1))
        oxc = np.concatenate((ox0, ox1))
        oyc = np.concatenate((oy0, oy1))
        ozc = np.concatenate((oz0, oz1))

        coal = (xc == yc) & (yc == zc) & (oxc == oyc) & (oyc == ozc)
        nc = int(np.count_nonzero(coal))
        keep = ~coal
        return nc, xc[keep], yc[keep], zc[keep], oxc[keep], oyc[keep], ozc[keep]

    for t in range(1, t_mid + 1):
        nc, x, y, z, ox, oy, oz = adv3(x, y, z, ox, oy, oz)
        coal_new[t] = nc
        uncoal_cnt[t] = int(x.size)

    if t_max > t_mid and x.size > 0:
        rem = t_max - t_mid
        chunk_sz = max(1, min(x.size, 300_000 // (1 << min(rem, 10))))
        for start in range(0, x.size, chunk_sz):
            xc = x[start:start + chunk_sz]
            yc = y[start:start + chunk_sz]
            zc = z[start:start + chunk_sz]
            oxc = ox[start:start + chunk_sz]
            oyc = oy[start:start + chunk_sz]
            ozc = oz[start:start + chunk_sz]
            for t in range(t_mid + 1, t_max + 1):
                nc, xc, yc, zc, oxc, oyc, ozc = adv3(xc, yc, zc, oxc, oyc, ozc)
                coal_new[t] += nc
                uncoal_cnt[t] += int(xc.size)

    c_alg = [0.0] * (t_max + 1)
    acc = 0.0
    for t in range(1, t_max + 1):
        acc += coal_new[t] / float(1 << t)
        c_alg[t] = acc
    return coal_new, c_alg, uncoal_cnt


def part1_exact_enumeration():
    print("=" * 88)
    print("PART 1: EXACT 2-ADIC ALGEBRAIC EQUAL-TIME COALESCENCE ENUMERATION c_alg(t)")
    print("=" * 88)
    t0 = time.time()

    # 1A: Exact d = 1 up to t = 26
    coal1, c1, unc1 = exact_c_alg_pair(1, 26, chunk_split=15)
    print(f"\n[1A] Exact c_alg(t) for (n, n + 1), t = 1..26 ({time.time() - t0:.2f}s):")
    print("   t |  new_coal(t) |    uncoal(t) |   c_alg(t)   | 1 - c_alg(t) | (1-c)*sqrt(t) | (1-c)*t^0.25")
    print("  " + "-" * 92)
    for t in range(1, 27):
        rem = 1.0 - c1[t]
        print(f"  {t:2d} | {coal1[t]:12d} | {unc1[t]:12d} |  {c1[t]:10.7f}  |  {rem:10.7f}  |"
              f"    {rem * math.sqrt(t):9.5f}  |    {rem * (t ** 0.25):9.5f}")

    # Verify exact rational count at small t:
    print(f"\n  Exact rational checks: c_alg(3) = {int(round(c1[3]*8))}/8, "
          f"c_alg(4) = {int(round(c1[4]*16))}/16, "
          f"c_alg(8) = {int(round(c1[8]*256))}/256, "
          f"c_alg(12) = {int(round(c1[12]*4096))}/4096, "
          f"c_alg(20) = {int(round(c1[20]*(1<<20)))}/{1<<20}, "
          f"c_alg(24) = {int(round(c1[24]*(1<<24)))}/{1<<24}, "
          f"c_alg(26) = {int(round(c1[26]*(1<<26)))}/{1<<26}")

    # 1B: Shifts d = 1..6 up to t = 21 + triples (n, n+1, n+2) up to t = 20
    t1 = time.time()
    c_shifts = {1: c1[:22]}
    for d in range(2, 7):
        _, cd, _ = exact_c_alg_pair(d, 21, chunk_split=15)
        c_shifts[d] = cd
    _, c_trip, _ = exact_c_alg_triple(20, chunk_split=14)
    print(f"\n[1B] Exact c_alg^(d)(t) for shifts d = 1..6 (t <= 21) & triple (n, n+1, n+2) (t <= 20) ({time.time() - t1:.2f}s):")
    print("   t |   d = 1   |   d = 2   |   d = 3   |   d = 4   |   d = 5   |   d = 6   | triple (0,1,2)")
    print("  " + "-" * 92)
    for t in [1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 18, 20, 21]:
        tr_str = f"{c_trip[t]:9.6f}" if t <= 20 else "      ---"
        print(f"  {t:2d} | " + " | ".join(f"{c_shifts[d][t]:9.6f}" for d in range(1, 7)) + f" |   {tr_str}")

    print(f"  [Part 1 elapsed: {time.time() - t0:.2f}s]")
    return c1


# =============================================================================
# PART 2 & PART 3: Large-t Exact Chunked 2-Adic Monte Carlo (t <= 5000) & Diagnostics
# =============================================================================

def part2_and_3_large_t_mc(c1_exact):
    print("\n" + "=" * 88)
    print("PARTS 2 & 3: EXACT CHUNKED 2-ADIC MC (100,000 SEEDS, t <= 5,000) & DIAGNOSTICS")
    print("=" * 88)
    t0 = time.time()

    N_SEEDS = 100_000
    T_MAX = 5000
    CHUNK = 100  # 100-bit chunks: fast early termination, 100% identical to 5000-bit uniform r!
    rng = np.random.default_rng(20261130)

    # Precompute powers of 3 up to 3^5000? Only needed at chunk boundaries for active ox, oy!
    # Cache pow(3, k) on demand in a list.
    pow3_cache = [1]
    def get_pow3(k):
        while len(pow3_cache) <= k:
            pow3_cache.append(pow3_cache[-1] * 3)
        return pow3_cache[k]

    # Pre-run fast exact NumPy phase for t = 1..30 on all 100,000 seeds!
    # Start with 30-bit uniform random prefix r0 in [0, 2^30):
    # At t = 30, max value is <= 3^30 = 2.06e14 < 2^48, 100% safe in uint64!
    T_FAST = 30
    r0 = rng.integers(0, 1 << T_FAST, size=N_SEEDS, dtype=np.uint64)
    x_arr = r0.copy()
    y_arr = r0 + np.uint64(1)
    ox_arr = np.zeros(N_SEEDS, dtype=np.int32)
    oy_arr = np.zeros(N_SEEDS, dtype=np.int32)
    coal_time = np.full(N_SEEDS, -1, dtype=np.int32)  # -1 = not yet coalesced
    accidental_collisions = 0

    # Diagnostic accumulators (indexed by t or t-bins)
    bins = [
        (1, 20), (21, 50), (51, 100), (101, 250),
        (251, 500), (501, 1000), (1001, 2000), (2001, 5000)
    ]
    bin_idx_of_t = [0] * (T_MAX + 1)
    for bi, (lo, hi) in enumerate(bins):
        for tt in range(lo, hi + 1):
            bin_idx_of_t[tt] = bi

    # Diagnostic stats per bin (on uncoalesced BEFORE step t, or AT step t):
    # Specifically, at step t (right after executing step t on pairs uncoalesced at step t-1):
    #   - D_t = ox - oy
    #   - If D_t == 0: check Delta_t = y - x (== 0 means newly coalesced at step t!)
    #   - Track fresh return to D_t == 0 (i.e. D_{t-1} != 0 and D_t == 0) vs staying at D_t == 0!
    ret_all_cnt = [0] * len(bins)
    ret_all_coal = [0] * len(bins)
    ret_fresh_cnt = [0] * len(bins)
    ret_fresh_coal = [0] * len(bins)
    ret_fresh_le1 = [0] * len(bins)
    ret_fresh_le5 = [0] * len(bins)
    ret_fresh_pos = [0] * len(bins)
    ret_fresh_neg = [0] * len(bins)
    # Exact reservoir sampling (cap 50,000) for unbiased median/p90 across each entire bin!
    RES_CAP = 50_000
    ret_delta_samples = [[] for _ in range(len(bins))]
    # Exact histogram of signed Delta_t in [-5, +5] for late bin [1001, 5000]
    late_delta_hist = {k: 0 for k in range(-5, 6)}
    late_delta_tot = 0
    import random
    res_rng = random.Random(20261139)

    # Parity correlation stats at selected diagnostic depths
    diag_ts = [10, 20, 30, 50, 100, 200, 500, 1000, 2000, 3500, 5000]
    diag_t_set = set(diag_ts)
    diag_stats = {}

    prev_D = np.zeros(N_SEEDS, dtype=np.int32)  # D_0 = 0
    alive = np.ones(N_SEEDS, dtype=bool)

    for step in range(1, T_FAST + 1):
        idx = np.nonzero(alive)[0]
        xa = x_arr[idx]
        ya = y_arr[idx]
        bx = (xa & np.uint64(1)).astype(np.int32)
        by = (ya & np.uint64(1)).astype(np.int32)

        if step in diag_t_set:
            # Measure parity bit correlation on uncoalesced pairs BEFORE step
            p_same = float(np.mean(bx == by))
            p_bx = float(np.mean(bx))
            p_by = float(np.mean(by))
            cov = float(np.mean((bx - p_bx) * (by - p_by)))
            std_x = math.sqrt(max(1e-15, p_bx * (1.0 - p_bx)))
            std_y = math.sqrt(max(1e-15, p_by * (1.0 - p_by)))
            corr_b = cov / (std_x * std_y)
            D_pre = ox_arr[idx] - oy_arr[idx]
            diag_stats[step] = {
                "n_alive": int(idx.size),
                "mean_D": float(np.mean(D_pre)),
                "var_D_over_t": float(np.var(D_pre)) / max(1, step - 1),
                "p_D0": float(np.mean(D_pre == 0)),
                "p_same_b": p_same,
                "corr_b": corr_b,
            }

        xa = np.where(bx == 0, xa >> np.uint64(1), (xa * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
        ya = np.where(by == 0, ya >> np.uint64(1), (ya * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
        ox_new = ox_arr[idx] + bx
        oy_new = oy_arr[idx] + by
        x_arr[idx] = xa
        y_arr[idx] = ya
        ox_arr[idx] = ox_new
        oy_arr[idx] = oy_new

        D_new = ox_new - oy_new
        bi = bin_idx_of_t[step]
        is_D0 = (D_new == 0)
        if np.any(is_D0):
            sub_D0 = np.nonzero(is_D0)[0]
            eq = (xa[sub_D0] == ya[sub_D0])
            ret_all_cnt[bi] += int(sub_D0.size)
            ret_all_coal[bi] += int(np.count_nonzero(eq))
            fresh = (prev_D[idx[sub_D0]] != 0)
            if np.any(fresh):
                f_sub = sub_D0[fresh]
                diffs_signed = ya[f_sub].astype(np.int64) - xa[f_sub].astype(np.int64)
                diffs_abs = np.abs(diffs_signed)
                ret_fresh_cnt[bi] += int(f_sub.size)
                ret_fresh_coal[bi] += int(np.count_nonzero(diffs_abs == 0))
                ret_fresh_le1[bi] += int(np.count_nonzero(diffs_abs <= 1))
                ret_fresh_le5[bi] += int(np.count_nonzero(diffs_abs <= 5))
                ret_fresh_pos[bi] += int(np.count_nonzero(diffs_signed > 0))
                ret_fresh_neg[bi] += int(np.count_nonzero(diffs_signed < 0))
                # Reservoir sample unbiased across the entire bin
                n_seen_before = ret_fresh_cnt[bi] - int(f_sub.size)
                buf = ret_delta_samples[bi]
                for idx_d, dv in enumerate(diffs_abs.tolist()):
                    cnt_now = n_seen_before + idx_d + 1
                    if len(buf) < RES_CAP:
                        buf.append(dv)
                    else:
                        r_pos = res_rng.randrange(cnt_now)
                        if r_pos < RES_CAP:
                            buf[r_pos] = dv

        # Check accidental collisions (xa == ya and ox != oy)
        acc = (xa == ya) & (~is_D0)
        accidental_collisions += int(np.count_nonzero(acc))

        newly_coal = is_D0 & (xa == ya)
        if np.any(newly_coal):
            gi_c = idx[newly_coal]
            coal_time[gi_c] = step
            alive[gi_c] = False
        prev_D[idx] = D_new

    t_fast_end = time.time()

    # Phase 2: Exact Python arbitrary-precision chunked 2-adic continuation for surviving seeds!
    # Convert surviving seeds to Python lists for tight inner loop
    surv_idx = np.nonzero(alive)[0].tolist()
    n_surv_30 = len(surv_idx)
    xs = [int(x_arr[i]) for i in surv_idx]
    ys = [int(y_arr[i]) for i in surv_idx]
    oxs = [int(ox_arr[i]) for i in surv_idx]
    oys = [int(oy_arr[i]) for i in surv_idx]
    pDs = [int(prev_D[i]) for i in surv_idx]

    # Pre-generate random bits using Python's fast os/random or numpy uint64 chunks
    # Using Python's Mersenne Twister getrandbits(CHUNK) is C-speed and exact!
    import random
    py_rng = random.Random(20261131)

    t_cur = T_FAST
    while t_cur < T_MAX and surv_idx:
        step_chunk = min(CHUNK, T_MAX - t_cur)
        # Extend every surviving seed by `step_chunk` fresh 2-adic bits:
        # x <- x + q * 3^ox, y <- y + q * 3^oy!
        next_surv_idx = []
        next_xs = []
        next_ys = []
        next_oxs = []
        next_oys = []
        next_pDs = []

        # Collect per-step diagnostic stats for diag_t inside (t_cur, t_cur + step_chunk]
        diag_in_chunk = [dt for dt in diag_ts if t_cur < dt <= t_cur + step_chunk]
        diag_acc = {dt: [0, 0, 0, 0, 0, 0, 0, 0] for dt in diag_in_chunk}
        # [n_alive, sum_D, sum_D2, cnt_D0, cnt_same_b, cnt_bx1, cnt_by1, cnt_b11]

        for j in range(len(surv_idx)):
            gi = surv_idx[j]
            q = py_rng.getrandbits(step_chunk)
            ox = oxs[j]
            oy = oys[j]
            x = xs[j] + q * get_pow3(ox)
            y = ys[j] + q * get_pow3(oy)
            pD = pDs[j]
            coalesced_here = False

            for s_off in range(1, step_chunk + 1):
                st = t_cur + s_off
                bx = x & 1
                by = y & 1
                if st in diag_acc:
                    da = diag_acc[st]
                    D_pre = ox - oy
                    da[0] += 1
                    da[1] += D_pre
                    da[2] += D_pre * D_pre
                    if D_pre == 0:
                        da[3] += 1
                    if bx == by:
                        da[4] += 1
                    da[5] += bx
                    da[6] += by
                    if bx and by:
                        da[7] += 1

                if bx:
                    x = (3 * x + 1) >> 1
                    ox += 1
                else:
                    x >>= 1
                if by:
                    y = (3 * y + 1) >> 1
                    oy += 1
                else:
                    y >>= 1

                D = ox - oy
                if D == 0:
                    bi = bin_idx_of_t[st]
                    ret_all_cnt[bi] += 1
                    is_eq = (x == y)
                    if is_eq:
                        ret_all_coal[bi] += 1
                    if pD != 0:
                        ret_fresh_cnt[bi] += 1
                        diff_s = y - x
                        diff_a = -diff_s if diff_s < 0 else diff_s
                        if diff_a == 0:
                            ret_fresh_coal[bi] += 1
                        elif diff_s > 0:
                            ret_fresh_pos[bi] += 1
                        else:
                            ret_fresh_neg[bi] += 1
                        if diff_a <= 1:
                            ret_fresh_le1[bi] += 1
                        if diff_a <= 5:
                            ret_fresh_le5[bi] += 1
                        if st >= 1001:
                            late_delta_tot += 1
                            if -5 <= diff_s <= 5:
                                late_delta_hist[diff_s] += 1
                        buf = ret_delta_samples[bi]
                        if len(buf) < RES_CAP:
                            buf.append(diff_a)
                        else:
                            r_pos = res_rng.randrange(ret_fresh_cnt[bi])
                            if r_pos < RES_CAP:
                                buf[r_pos] = diff_a
                    if is_eq:
                        coal_time[gi] = st
                        coalesced_here = True
                        break
                elif x == y:
                    accidental_collisions += 1
                pD = D

            if not coalesced_here:
                next_surv_idx.append(gi)
                next_xs.append(x)
                next_ys.append(y)
                next_oxs.append(ox)
                next_oys.append(oy)
                next_pDs.append(pD)

        for dt, da in diag_acc.items():
            na = da[0]
            if na > 0:
                mD = da[1] / na
                vD = da[2] / na - mD * mD
                pbx = da[5] / na
                pby = da[6] / na
                pb11 = da[7] / na
                cov = pb11 - pbx * pby
                den = math.sqrt(max(1e-15, pbx * (1.0 - pbx) * pby * (1.0 - pby)))
                diag_stats[dt] = {
                    "n_alive": na,
                    "mean_D": mD,
                    "var_D_over_t": vD / max(1, dt - 1),
                    "p_D0": da[3] / na,
                    "p_same_b": da[4] / na,
                    "corr_b": cov / den,
                }

        surv_idx = next_surv_idx
        xs, ys, oxs, oys, pDs = next_xs, next_ys, next_oxs, next_oys, next_pDs
        t_cur += step_chunk

    elapsed = time.time() - t0
    print(f"  Completed {N_SEEDS:,} exact 2-adic seeds up to t = {T_MAX} in {elapsed:.2f}s "
          f"(t<=30 fast: {t_fast_end - t0:.2f}s; surviving at t=30: {n_surv_30:,}; at t=5000: {len(surv_idx):,}; "
          f"accidental collisions: {accidental_collisions})")

    # Continuation of subset (first 25,000 seeds) from t = 5,000 to t = 10,000!
    N_EXT = 25_000
    T_EXT = 10_000
    t_ext0 = time.time()
    ext_mask = [j for j, gi in enumerate(surv_idx) if gi < N_EXT]
    e_gi = [surv_idx[j] for j in ext_mask]
    e_x = [xs[j] for j in ext_mask]
    e_y = [ys[j] for j in ext_mask]
    e_ox = [oxs[j] for j in ext_mask]
    e_oy = [oys[j] for j in ext_mask]
    coal_time_ext = coal_time[:N_EXT].copy()
    t_c = T_MAX
    while t_c < T_EXT and e_gi:
        sc = min(200, T_EXT - t_c)
        n_gi, n_x, n_y, n_ox, n_oy = [], [], [], [], []
        for j in range(len(e_gi)):
            gi = e_gi[j]
            q = py_rng.getrandbits(sc)
            ox = e_ox[j]
            oy = e_oy[j]
            x = e_x[j] + q * get_pow3(ox)
            y = e_y[j] + q * get_pow3(oy)
            c_here = False
            for s_off in range(1, sc + 1):
                if x & 1:
                    x = (3 * x + 1) >> 1
                    ox += 1
                else:
                    x >>= 1
                if y & 1:
                    y = (3 * y + 1) >> 1
                    oy += 1
                else:
                    y >>= 1
                if ox == oy and x == y:
                    coal_time_ext[gi] = t_c + s_off
                    c_here = True
                    break
            if not c_here:
                n_gi.append(gi); n_x.append(x); n_y.append(y); n_ox.append(ox); n_oy.append(oy)
        e_gi, e_x, e_y, e_ox, e_oy = n_gi, n_x, n_y, n_ox, n_oy
        t_c += sc
    print(f"  Extended first {N_EXT:,} seeds from t = 5,000 to t = 10,000 in {time.time() - t_ext0:.2f}s "
          f"(surviving at t=10,000: {len(e_gi):,} / {N_EXT:,} -> S(10000) = {len(e_gi)/N_EXT:.5f})")

    # 2A: Survival curve 1 - c_alg(t) and exact vs MC validation at t <= 26
    print("\n[2A] Exact vs MC cross-check at t = 10, 16, 20, 24, 26:")
    for t in [10, 16, 20, 24, 26]:
        c_mc = float(np.mean((coal_time > 0) & (coal_time <= t)))
        se = math.sqrt(c_mc * (1.0 - c_mc) / N_SEEDS)
        print(f"  t={t:2d}: exact c_alg = {c1_exact[t]:.6f} | MC = {c_mc:.6f} +/- {se:.6f} | diff = {c_mc - c1_exact[t]:+.6f}")

    # 2B: Survival curve 1 - c_alg(t) from t = 10 to t = 10,000 + erfcx(b*sqrt(t)) & power-law fits!
    print("\n[2B] Survival probability S(t) = 1 - c_alg(t) up to t = 10,000 (100k seeds <=5000, 25k seeds 6k..10k):")
    ts_report = [10, 20, 30, 50, 100, 150, 200, 300, 500, 750, 1000, 1500, 2000, 3000, 4000, 5000, 7000, 10000]
    print("     t |  c_alg(t)  |  S(t)=1-c  |   SE(S)   | S(t)*sqrt(t) | local_slope(-d log S/d log t)")
    print("  " + "-" * 90)
    S_vals = []
    for idx_r, t in enumerate(ts_report):
        if t <= 5000:
            c_mc = float(np.mean((coal_time > 0) & (coal_time <= t)))
            n_eff = N_SEEDS
        else:
            c_mc = float(np.mean((coal_time_ext > 0) & (coal_time_ext <= t)))
            n_eff = N_EXT
        S = 1.0 - c_mc
        se = math.sqrt(max(1e-12, S * (1.0 - S)) / n_eff)
        S_vals.append((t, S))
        slope_str = "     ---"
        if idx_r > 0 and S > 0 and S_vals[idx_r - 1][1] > 0:
            t_prev, S_prev = S_vals[idx_r - 1]
            slope = -(math.log(S) - math.log(S_prev)) / (math.log(t) - math.log(t_prev))
            slope_str = f"  {slope:6.3f}"
        print(f"  {t:5d} |  {c_mc:8.5f}  |  {S:8.5f}  |  {se:7.5f}  |   {S * math.sqrt(t):9.4f}  |     {slope_str}")

    # Log-log OLS power-law fits & 1D partially-absorbing random-walk erfcx(b*sqrt(t)) fit!
    for lo_fit in [50, 200, 500, 1000]:
        pts = [(t, S) for (t, S) in S_vals if t >= lo_fit and S > 0]
        lx = np.array([math.log(t) for t, _ in pts])
        ly = np.array([math.log(S) for _, S in pts])
        slope, intercept = np.polyfit(lx, ly, 1)
        alpha = -slope
        C_fit = math.exp(intercept)
        pred = slope * lx + intercept
        r2 = 1.0 - float(np.sum((ly - pred) ** 2) / np.sum((ly - np.mean(ly)) ** 2))
        print(f"  Power-law fit S(t) ~ C * t^(-alpha) on t in [{lo_fit:4d}, 10000]: alpha = {alpha:.4f}, C = {C_fit:.4f}, R^2 = {r2:.6f}")

    # Fit exact 1D partially-absorbing RW model: S(t) = A * erfcx(b * sqrt(t)) on t in [50, 10000]
    from scipy.special import erfcx
    from scipy.optimize import minimize
    pts_rw = [(t, S) for (t, S) in S_vals if t >= 50]
    ts_rw = np.array([p[0] for p in pts_rw], dtype=np.float64)
    Ss_rw = np.array([p[1] for p in pts_rw], dtype=np.float64)
    res_rw = minimize(lambda p: float(np.sum((p[0] * erfcx(p[1] * np.sqrt(ts_rw)) - Ss_rw) ** 2)),
                      x0=[0.65, 0.04], bounds=[(0.1, 2.0), (1e-4, 1.0)])
    A_rw, b_rw = float(res_rw.x[0]), float(res_rw.x[1])
    pred_rw = A_rw * erfcx(b_rw * np.sqrt(ts_rw))
    max_err_rw = float(np.max(np.abs(pred_rw - Ss_rw)))
    rmse_rw = float(np.sqrt(np.mean((pred_rw - Ss_rw) ** 2)))
    asymp_C = A_rw / (math.sqrt(math.pi) * b_rw)
    print(f"  1D Absorbing-RW fit S(t) = A * erfcx(b*sqrt(t)) on [50, 10000]: "
          f"A = {A_rw:.5f}, b = {b_rw:.5f}, RMSE = {rmse_rw:.5f}, max|err| = {max_err_rw:.5f}")
    print(f"    -> Predicts S(t) ~ {asymp_C:.2f} / sqrt(t) as t -> inf (crossover t_c = 1/b^2 ~ {1/(b_rw*b_rw):.0f})!")

    # 3A: Diagnostic walk D_t and parity correlation on uncoalesced pairs
    print("\n[3A] Diagnostic walk D_t = o_t(r) - o_t(r + 1) & parity-bit correlation on uncoalesced pairs:")
    print("     t | n_alive |  E[D_t]  | Var(D_t)/t | P(D_t=0|alive) | P(b_x=b_y|alive) | Corr(b_x,b_y|alive)")
    print("  " + "-" * 96)
    for dt in diag_ts:
        if dt in diag_stats:
            ds = diag_stats[dt]
            print(f"  {dt:4d} | {ds['n_alive']:7d} | {ds['mean_D']:+8.4f} |   {ds['var_D_over_t']:8.4f} |"
                  f"       {ds['p_D0']:8.5f} |         {ds['p_same_b']:8.5f} |           {ds['corr_b']:+8.5f}")

    # 3B: Return-to-0 coalescence probability P(Delta_t = 0 | D_t = 0) & unbiased |Delta_t| distribution
    print("\n[3B] Distribution of integer gap Delta_t = T^t(r+1) - T^t(r) upon returns to D_t = 0 (unbiased across each bin):")
    print("     t-bin    | all D=0 cnt | P(Del=0|all) | fresh D=0 cnt | P(Del=0|fresh) | P(|Del|<=1|fr) | P(|Del|<=5|fr) | med|Del|(fr) | p90|Del|(fr) | P(Del>0|fr)")
    print("  " + "-" * 147)
    for bi, (lo, hi) in enumerate(bins):
        ac = ret_all_cnt[bi]
        pa = (ret_all_coal[bi] / ac) if ac > 0 else 0.0
        fc = ret_fresh_cnt[bi]
        pf = (ret_fresh_coal[bi] / fc) if fc > 0 else 0.0
        p_le1 = (ret_fresh_le1[bi] / fc) if fc > 0 else 0.0
        p_le5 = (ret_fresh_le5[bi] / fc) if fc > 0 else 0.0
        p_pos = (ret_fresh_pos[bi] / fc) if fc > 0 else 0.0
        samps = np.array(ret_delta_samples[bi], dtype=np.float64) if ret_delta_samples[bi] else np.array([0.0])
        med = float(np.median(samps)) if fc > 0 else 0.0
        p90 = float(np.percentile(samps, 90)) if fc > 0 else 0.0
        print(f"  [{lo:4d},{hi:4d}] | {ac:11d} |     {pa:8.5f} | {fc:13d} |       {pf:8.5f} |       {p_le1:8.5f} |       {p_le5:8.5f} |    {med:9.2f} |    {p90:9.2f} |    {p_pos:8.5f}")
    if late_delta_tot > 0:
        print(f"\n  Exact signed Delta_t histogram on [-5, +5] for late fresh returns t in [1001, 5000] (N = {late_delta_tot:,}):")
        print("    Delta: " + "  ".join(f"{k:+6d}" for k in range(-5, 6)))
        print("    Prob : " + "  ".join(f"{late_delta_hist[k]/late_delta_tot:6.4f}" for k in range(-5, 6)))

    return coal_time


# =============================================================================
# PART 4: Real-Orbit vs 2-Adic Algebraic Coalescence on n in [1, 10^6] + 2^30, 2^50
# =============================================================================

def analyze_real_pairs_exact(N_max=1_000_000):
    """
    Exact analysis of ALL consecutive pairs (n, n + 1) for n = 1..N_max under compressed Collatz T:
      - alg_coal_before1 : exists t >= 1 with T^t(n) == T^t(n+1) > 1 and o_t(n) == o_t(n+1)
      - eq_time_acc_b1   : exists t >= 1 with T^t(n) == T^t(n+1) > 1 and o_t(n) != o_t(n+1) (and no earlier alg)
      - same_stop_time   : tau(n) == tau(n + 1) (where tau(x) = inf { t >= 0 : T^t(x) == 1 })
      - uneq_coal_b1     : does NOT coalesce at equal time > 1, but exists i != j with T^i(n) == T^j(n+1) > 1
    Runs cleanly in ~4 seconds using fast Python/memoized stopping times + direct simultaneous step!
    """
    # Step 1: Compute exact total stopping time tau[n] for n = 1..N_max+1 (fast memoized)
    # Wait: just simulate each pair (n, n+1) directly in step-by-step Python!
    # Wait: 1,000,000 pairs * ~100 steps avg = 10^8 Python steps (~8s), OR even faster:
    # Run in vectorized NumPy for equal-time simultaneous evolution FIRST!
    # That handles ALL equal-time coalescence + tau(n)==tau(n+1) in < 1.5 seconds!
    t0 = time.time()
    n_arr = np.arange(1, N_max + 1, dtype=np.uint64)
    x = n_arr.copy()
    y = n_arr + np.uint64(1)
    ox = np.zeros(N_max, dtype=np.int32)
    oy = np.zeros(N_max, dtype=np.int32)

    tau_x = np.full(N_max, -1, dtype=np.int32)
    tau_y = np.full(N_max, -1, dtype=np.int32)
    tau_x[x == 1] = 0
    tau_y[y == 1] = 0

    alg_coal_b1 = np.zeros(N_max, dtype=bool)
    acc_coal_b1 = np.zeros(N_max, dtype=bool)
    alg_coal_time = np.full(N_max, -1, dtype=np.int32)

    # Active pairs: neither has stopped yet (or one still hasn't hit 1 to get tau)
    # Track pairs where BOTH > 1 for before-1 coalescence, AND keep stepping until BOTH hit 1 for tau!
    both_gt1 = (x > 1) & (y > 1)
    not_done = (tau_x < 0) | (tau_y < 0)
    step = 0
    while np.any(not_done):
        step += 1
        idx = np.nonzero(not_done)[0]
        xa = x[idx]
        ya = y[idx]

        # Advance x where tau_x < 0
        mx = (tau_x[idx] < 0)
        if np.any(mx):
            x_sub = xa[mx]
            bx = (x_sub & np.uint64(1))
            x_next = np.where(bx == 0, x_sub >> np.uint64(1), (x_sub * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
            xa[mx] = x_next
            ox[idx[mx]] += bx.astype(np.int32)
            hit1 = (x_next == 1)
            if np.any(hit1):
                tau_x[idx[mx][hit1]] = step

        # Advance y where tau_y < 0
        my = (tau_y[idx] < 0)
        if np.any(my):
            y_sub = ya[my]
            by = (y_sub & np.uint64(1))
            y_next = np.where(by == 0, y_sub >> np.uint64(1), (y_sub * np.uint64(3) + np.uint64(1)) >> np.uint64(1))
            ya[my] = y_next
            oy[idx[my]] += by.astype(np.int32)
            hit1 = (y_next == 1)
            if np.any(hit1):
                tau_y[idx[my][hit1]] = step

        x[idx] = xa
        y[idx] = ya

        # Check equal-time coalescence BEFORE hitting 1 on pairs where both were > 1 and not yet coalesced
        chk = mx & my & (xa == ya) & (xa > 1) & (~alg_coal_b1[idx]) & (~acc_coal_b1[idx])
        if np.any(chk):
            c_idx = idx[chk]
            same_o = (ox[c_idx] == oy[c_idx])
            alg_coal_b1[c_idx[same_o]] = True
            alg_coal_time[c_idx[same_o]] = step
            acc_coal_b1[c_idx[~same_o]] = True
            # Optimization: once xa == ya > 1, we STILL need tau_x and tau_y (which will be equal!),
            # so let them finish or copy? Letting them finish is fast (or break early? Wait: we only need tau_x == tau_y!).
            # Even better: mark not_done False once coalesced at xa == ya > 1 since tau_x == tau_y is GUARANTEED!
            # Wait: let's set tau_x = tau_y = -2 (sentinel for "equal via coalescence") so we save 50% time!
            # Actually, keeping exact tau_x, tau_y takes < 1s extra AND gives exact mean tau! Let's keep exact tau!

        not_done[idx] = (tau_x[idx] < 0) | (tau_y[idx] < 0)

    same_stop = (tau_x == tau_y)

    # Step 2: Check unequal-time coalescence before 1 on pairs that did NOT coalesce at equal time > 1
    # For efficiency, check ALL pairs on [1, 200_000] + 100k exact subset of [1, 10^6] (or all [1, 10^6] — let's check speed!).
    # On 10^6 pairs, ~65% already coalesced at equal time? Let's see how many remain!
    un_eq_idx = np.nonzero(~(alg_coal_b1 | acc_coal_b1))[0]
    t1 = time.time()

    # Check unequal-time coalescence > 1 on a 100k stratified sample or all if <= 400k
    # Let's check exact on ALL pairs in [1, 10^5] AND 50,000 uniform sample of [10^5, 10^6] — actually,
    # running Python set intersection on 350,000 pairs of length ~80 takes ~4 seconds! Let's do ALL 1,000,000 EXACT!
    uneq_coal_b1 = np.zeros(N_max, dtype=bool)
    for gi in un_eq_idx:
        n_val = int(gi) + 1
        # Collect orbit of n_val > 1
        s = set()
        u = n_val
        while u > 1:
            s.add(u)
            u = (3 * u + 1) >> 1 if (u & 1) else (u >> 1)
        v = n_val + 1
        hit = False
        while v > 1:
            if v in s:
                hit = True
                break
            v = (3 * v + 1) >> 1 if (v & 1) else (v >> 1)
        if hit:
            uneq_coal_b1[gi] = True

    t2 = time.time()
    print(f"  Exact analysis of ALL {N_max:,} pairs (n, n+1) done in {t2 - t0:.2f}s "
          f"(equal-time vectorized: {t1 - t0:.2f}s, unequal-time exact on {un_eq_idx.size:,} remaining: {t2 - t1:.2f}s)")

    return alg_coal_b1, acc_coal_b1, same_stop, uneq_coal_b1, tau_x, tau_y


def analyze_real_pairs_mc_large(X, N_mc=50_000, seed=20261135):
    """Exact big-int MC for real-orbit algebraic coalescence before hitting 1 at huge X = 2^30, 2^50, 2^100."""
    rng = np.random.default_rng(seed)
    import random
    py_rng = random.Random(seed)
    alg_b1 = 0
    acc_b1 = 0
    same_tau = 0
    uneq_b1 = 0
    sum_tau = 0
    sum_coal_t = 0
    for _ in range(N_mc):
        n = X + py_rng.randrange(X)
        x, y = n, n + 1
        ox = oy = 0
        step = 0
        coal_eq = False
        tx = ty = -1
        # Also keep set of x values ONLY if doesn't coalesce at equal time
        orb_x = []
        orb_y = []
        while tx < 0 or ty < 0:
            step += 1
            if tx < 0:
                if x & 1:
                    x = (3 * x + 1) >> 1
                    ox += 1
                else:
                    x >>= 1
                if x == 1:
                    tx = step
                else:
                    orb_x.append(x)
            if ty < 0:
                if y & 1:
                    y = (3 * y + 1) >> 1
                    oy += 1
                else:
                    y >>= 1
                if y == 1:
                    ty = step
                else:
                    orb_y.append(y)
            if not coal_eq and tx < 0 and ty < 0 and x == y:
                coal_eq = True
                if ox == oy:
                    alg_b1 += 1
                    sum_coal_t += step
                else:
                    acc_b1 += 1
                # Both trajectories are now identical! Fast-forward to 1 once to get tau!
                while x > 1:
                    step += 1
                    x = (3 * x + 1) >> 1 if (x & 1) else (x >> 1)
                tx = ty = step
                break
        sum_tau += tx
        if tx == ty:
            same_tau += 1
        if not coal_eq:
            sx = set(orb_x)
            sx.add(n)
            if (n + 1) in sx or any(v in sx for v in orb_y):
                uneq_b1 += 1

    return {
        "alg_b1": alg_b1 / N_mc,
        "acc_b1": acc_b1 / N_mc,
        "same_tau": same_tau / N_mc,
        "uneq_b1": uneq_b1 / N_mc,
        "mean_tau": sum_tau / N_mc,
        "mean_coal_t": (sum_coal_t / alg_b1) if alg_b1 > 0 else 0.0,
    }


def part4_real_vs_2adic(coal_time_2adic):
    print("\n" + "=" * 88)
    print("PART 4: REAL-ORBIT COALESCENCE vs 2-ADIC ALGEBRAIC COALESCENCE ON [1, 10^6] & 2^30..2^100")
    print("=" * 88)
    t0 = time.time()

    alg_b1, acc_b1, same_stop, uneq_b1, tau_x, tau_y = analyze_real_pairs_exact(1_000_000)

    def c_alg_at(t_int):
        t_int = max(1, min(5000, int(round(t_int))))
        return float(np.mean((coal_time_2adic > 0) & (coal_time_2adic <= t_int)))

    print("\n[4A] Exact breakdown across decades in [1, 10^6]:")
    print("       Range       | alg_coal>1 | acc_eq>1 | same_tau | uneq_coal>1 | any_coal>1 | mean_tau | c_alg(mean_tau)")
    print("  " + "-" * 108)
    for label, lo, hi in [
        ("[1, 10^3]     ", 0, 1_000),
        ("[10^3, 10^4]  ", 1_000, 10_000),
        ("[10^4, 10^5]  ", 10_000, 100_000),
        ("[10^5, 10^6]  ", 100_000, 1_000_000),
        ("[1, 10^6] ALL ", 0, 1_000_000),
    ]:
        p_alg = float(np.mean(alg_b1[lo:hi]))
        p_acc = float(np.mean(acc_b1[lo:hi]))
        p_st = float(np.mean(same_stop[lo:hi]))
        p_un = float(np.mean(uneq_b1[lo:hi]))
        p_any = p_alg + p_acc + p_un
        mt = float(np.mean(tau_x[lo:hi]))
        c_pred = c_alg_at(mt)
        print(f"  {label:16s} |   {p_alg:8.5f} | {p_acc:8.5f} | {p_st:8.5f} |    {p_un:8.5f} |   {p_any:8.5f} |  {mt:7.2f} |       {c_pred:8.5f}")

    print(f"  Exact integer counts on [1, 10^6]: alg_coal>1 = {int(np.sum(alg_b1)):,}, "
          f"acc_eq>1 = {int(np.sum(acc_b1)):,}, same_tau = {int(np.sum(same_stop)):,}, "
          f"same_tau & NOT alg_coal>1 = {int(np.sum(same_stop & (~alg_b1))):,}, "
          f"uneq_coal>1 = {int(np.sum(uneq_b1)):,}, hit1_disjoint = {int(np.sum(~(alg_b1 | acc_b1 | uneq_b1))):,}")

    # Large-scale exact big-int MC at X = 2^30, 2^50, 2^100 (10k-20k samples)
    print("\n[4B] High-scale real-orbit MC ([X, 2X) for X = 2^30, 2^50, 2^100) vs 2-adic c_alg(mean_tau):")
    print("       Scale       | alg_coal>1 | acc_eq>1 | same_tau | uneq_coal>1 | any_coal>1 | mean_tau | c_alg(mean_tau)")
    print("  " + "-" * 108)
    for label, X, N_mc in [
        ("X = 2^30 (30k)", 1 << 30, 30_000),
        ("X = 2^50 (20k)", 1 << 50, 20_000),
        ("X = 2^100(10k)", 1 << 100, 10_000),
    ]:
        t1 = time.time()
        r = analyze_real_pairs_mc_large(X, N_mc=N_mc, seed=20261140 + X.bit_length())
        p_any = r["alg_b1"] + r["acc_b1"] + r["uneq_b1"]
        c_pred = c_alg_at(r["mean_tau"])
        print(f"  {label:16s} |   {r['alg_b1']:8.5f} | {r['acc_b1']:8.5f} | {r['same_tau']:8.5f} |"
              f"    {r['uneq_b1']:8.5f} |   {p_any:8.5f} |  {r['mean_tau']:7.2f} |       {c_pred:8.5f}  ({time.time()-t1:.1f}s)")

    print(f"  [Part 4 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# Main
# =============================================================================

if __name__ == "__main__":
    t_start = time.time()
    print("Exact 2-Adic Algebraic Equal-Time Coalescence Probe (#301)")
    print("=" * 88)
    c1 = part1_exact_enumeration()
    coal_t = part2_and_3_large_t_mc(c1)
    part4_real_vs_2adic(coal_t)
    print("\n" + "=" * 88)
    print(f"ALL 4 PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 88)
