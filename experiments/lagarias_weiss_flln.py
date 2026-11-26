#!/usr/bin/env python3
"""
Empirical verification and constant audit for the Unconditional Functional Law
of Large Numbers (FLLN) & Lagarias-Weiss (1992) Total-Descent-Time Law (#229).

Measures on ALL 1 <= n <= 10^6 (exact exhaustive census) plus large-n Monte
Carlo scales (10^12, 10^25, 10^50, 10^100):
  1. Exact Syracuse & Collatz hitting times tau_{n^eps}(n) / log n vs
     (1 - eps) / log(4/3) and 3*(1 - eps) / log(4/3), including tail decay
     and CLT variance scaling.
  2. Exact Syracuse & Collatz total-descent times tau_{N0}(n) / log n (N0 =
     1, 10, 100, 1000) and tau_{f(n)}(n) / log n (f(n) = log log n, log n) vs
     exact Lagarias-Weiss constants 1 / log(4/3) ~= 3.47606 and
     3 / log(4/3) ~= 10.42818.
  3. Uniform FLLN trajectory deviation
       D_eps(n) = sup_{0 <= m <= T_eps(n)}
                  |log(Syr^m(stripTwos n)) - (log n - m log(4/3))| / log n
     and peak excursion max_{0 <= m <= T_eps(n)} log(Syr^m(stripTwos n))/log n,
     plus exact verification of the 2-line log-telescoping inequality and
     exact deterministic Collatz step bound 2^{S_m} * Syr^m(M) <= 4^m * M.
  4. Exact TaoSection2 + TaoProp108 timed-block constant C_0 audit (Option 1
     goodTube n0 -> C_0 = 145; Option 2 I_y -> C_0 = 11 / 13) and empirical
     check of forward-invariance set B_{N0, C_0} = {M : tau_{N0}^{Syr}(M) > C_0 log M}.
"""

import array
import math
import random
import time
from fractions import Fraction

LOG2 = math.log(2.0)
LOG3 = math.log(3.0)
LOG43 = math.log(4.0 / 3.0)
INV_LOG43 = 1.0 / LOG43          # 3.476059496782207
THREE_INV_LOG43 = 3.0 / LOG43    # 10.428178490346621
# Exact renewal CLT SD prefactor for tau^{Syr}/log n: sqrt(2)*log(2)/log(4/3)^(3/2)
CLT_SD_SYR = math.sqrt(2.0) * LOG2 / (LOG43 ** 1.5)
CLT_SD_COL = (1.0 + LOG3 / LOG2) * CLT_SD_SYR


def collatz_hitting_direct(n: int, target: float) -> int:
    """Direct step-by-step Collatz hitting time min {k >= 0 : collatzIter k n <= target}."""
    k = 0
    x = n
    while x > target:
        if x & 1:
            x = 3 * x + 1
        else:
            x >>= 1
        k += 1
    return k


def syracuse_orbit_trace(m: int):
    """Return (vals_x, vals_a) for odd m >= 1 until hitting 1:
    vals_x = [m = x_0, x_1, ..., x_T = 1], vals_a = [a_0, ..., a_{T-1}]."""
    xs = [m]
    aas = []
    x = m
    while x != 1:
        y = 3 * x + 1
        tz = (y & -y).bit_length() - 1
        x = y >> tz
        aas.append(tz)
        xs.append(x)
    return xs, aas


def exact_collatz_hit_from_odd_trace(n: int, v2: int, xs, aas, target: float) -> int:
    """Exact min {k >= 0 : collatzIter k n <= target} reconstructed from odd trace of stripTwos(n)."""
    if n <= target:
        return 0
    m = xs[0]
    if m <= target:
        # Crossed during initial v2 halvings: find smallest j in 1..v2 with n / 2^j <= target.
        x = n
        for j in range(1, v2 + 1):
            x >>= 1
            if x <= target:
                return j
        return v2
    # Strictly above target at m = xs[0]; find first j >= 1 with xs[j] <= target.
    s_prev = 0
    for j in range(1, len(xs)):
        a_prev = aas[j - 1]
        if xs[j] <= target:
            # Crossed during 3*xs[j-1] + 1 -> divide by 2 repeatedly.
            y = 3 * xs[j - 1] + 1
            # Step v2 + (j-1) + s_prev reaches xs[j-1]; +1 reaches 3*xs[j-1]+1 > target.
            t = 0
            while y > target:
                y >>= 1
                t += 1
            return v2 + (j - 1) + s_prev + 1 + t
        s_prev += a_prev
    raise RuntimeError(f"Orbit of {n} did not reach target {target}")


def cross_check_exact_identities():
    """Verify:
      (a) exact_collatz_hit_from_odd_trace == collatz_hitting_direct on n = 1..5000,
      (b) deterministic Collatz-step bound 2^{S_m} * Syr^m(M) <= 4^m * M on odd M <= 50000,
      (c) 2-line FLLN log-telescoping inequality on odd M <= 50000.
    """
    mismatches_col = 0
    for n in range(1, 5001):
        v2 = (n & -n).bit_length() - 1
        m = n >> v2
        xs, aas = syracuse_orbit_trace(m)
        targets = [1.0, 10.0, n ** 0.5, n ** 0.25]
        for tgt in targets:
            c1 = collatz_hitting_direct(n, tgt)
            c2 = exact_collatz_hit_from_odd_trace(n, v2, xs, aas, tgt)
            if c1 != c2:
                mismatches_col += 1

    violations_4m = 0
    max_4m_ratio = 0.0
    violations_logtele = 0
    max_logtele_gap = 0.0
    for m in range(1, 50001, 2):
        x = m
        S = 0
        steps = 0
        m_min = m
        log_m0 = math.log(m)
        while True:
            # Check 2^S * x <= 4^steps * m  <=>  S + log2(x) <= 2*steps + log2(m)
            # Do exact integer check for small steps, bit_length/int check always:
            lhs = (x << S)
            rhs = (m << (2 * steps))
            if lhs > rhs:
                violations_4m += 1
            ratio = (S + math.log2(x)) - (2 * steps + math.log2(m))
            if ratio > max_4m_ratio:
                max_4m_ratio = ratio
            # Check 2-line log telescoping:
            # 0 <= log(x) - (log(m) + steps*log(3) - S*log(2)) <= steps / (3 * m_min)
            err = math.log(x) - (log_m0 + steps * LOG3 - S * LOG2)
            ub = steps / (3.0 * m_min) if steps > 0 else 0.0
            if err < -1e-12 or err > ub + 1e-12:
                violations_logtele += 1
            if err - ub > max_logtele_gap:
                max_logtele_gap = err - ub
            if x == 1:
                break
            if x < m_min:
                m_min = x
            y = 3 * x + 1
            a = (y & -y).bit_length() - 1
            x = y >> a
            S += a
            steps += 1

    print("=== PART 0: EXACT DETERMINISTIC IDENTITY CROSS-CHECKS ===")
    print(f"  Collatz hitting-time reconstruction vs direct (n=1..5000, 4 targets = 20,000 checks): "
          f"mismatches = {mismatches_col}")
    print(f"  Universal Collatz-step bound 2^(S_m)*Syr^m(M) <= 4^m*M (odd M<=50,000, all steps): "
          f"violations = {violations_4m}, max(S_m + log2(M_m) - 2m - log2(M)) = {max_4m_ratio:.6e}")
    print(f"  2-line FLLN log-telescoping 0 <= log(M_t)-(log M + t log 3 - S_t log 2) <= t/(3 M_min): "
          f"violations = {violations_logtele}, max(err - ub) = {max_logtele_gap:.6e}")
    assert mismatches_col == 0
    assert violations_4m == 0
    assert violations_logtele == 0


def run_exhaustive_census(N_MAX: int = 1_000_000):
    """Exhaustive exact census over ALL 1 <= n <= N_MAX."""
    t0 = time.time()
    n_odd = (N_MAX + 1) // 2

    # Per odd integer m = 2*idx + 1, store Syracuse & Collatz hitting times to N0=1,10,100,1000
    # and Syracuse trajectories on the fly for ALL 2^v * m <= N_MAX!
    # That way each odd trajectory is computed ONCE and reused for all n = 2^v * m <= N_MAX!
    # Wait: even better, compute for each odd m <= N_MAX its orbit once, then iterate
    # v = 0, 1, 2, ... while n = (m << v) <= N_MAX and accumulate stats into prefix buckets!

    scales = [1_000, 10_000, 100_000, 1_000_000]
    scale_idx = {s: i for i, s in enumerate(scales)}
    eps_list = [0.5, 0.25, 0.1]
    N0_list = [1, 10, 100, 1000]
    deltas_hit = [0.5, 1.0, 2.0]
    deltas_flln = [0.2, 0.35, 0.5]
    C0_list = [4.0, 6.0, 8.0, 11.0, 13.0, 145.0]

    def make_bucket():
        return {
            "count": 0,
            "count_odd": 0,
            # For each eps: [sum_syr, sum2_syr, sum_col, sum2_col, tail_syr[d], tail_col[d]]
            "eps_stats": {
                eps: {
                    "syr_sum": 0.0, "syr_sum2": 0.0,
                    "col_sum": 0.0, "col_sum2": 0.0,
                    "syr_tail": [0] * len(deltas_hit),
                    "col_tail": [0] * len(deltas_hit),
                } for eps in eps_list
            },
            # For each N0 (and "loglog", "log"):
            "cut_stats": {
                key: {
                    "count": 0,
                    "syr_sum": 0.0, "syr_sum2": 0.0,
                    "col_sum": 0.0, "col_sum2": 0.0,
                    "syr_tail": [0] * len(deltas_hit),
                    "col_tail": [0] * len(deltas_hit),
                } for key in [1, 10, 100, 1000, "loglog", "log"]
            },
            # Uniform FLLN sup deviation D_eps(n) & peak ratio M_eps(n) for eps in eps_list
            "flln_stats": {
                eps: {
                    "D_sum": 0.0, "D_sum2": 0.0, "D_max": 0.0,
                    "D_tail": [0] * len(deltas_flln),
                    "peak_sum": 0.0, "peak_max": 0.0,
                    "peak_gt_11": 0, "peak_gt_12": 0, "peak_gt_15": 0,
                    "hit1_early": 0,
                } for eps in eps_list
            },
            # B_{N0, C0} = {odd n : tau_{N0}^{Syr}(n) > C0 * log n} for N0 in {1, 10, 100}
            "B_counts": {
                N0: [0] * len(C0_list) for N0 in [1, 10, 100]
            },
            # Max ratio tau_{N0}^{Syr}(n) / log n among odd n >= 3
            "max_tau_ratio": {N0: (0.0, 0) for N0 in [1, 10, 100]},
            # Deterministic 4^m bound check over ALL odd n <= N_MAX
            "det_4m_violations": 0,
        }

    # Buckets by disjoint range: [3, 10^3], (10^3, 10^4], (10^4, 10^5], (10^5, 10^6]
    # Note: we track n >= 3 (so log n >= log 3 > 1, and log log n > 0 for n >= 3).
    range_buckets = [make_bucket() for _ in scales]

    # Precompute integer thresholds for bucket assignment
    s0, s1, s2, s3 = scales

    # Local bindings for speed
    _log = math.log
    _abs = abs

    for m in range(1, N_MAX + 1, 2):
        # Compute Syracuse orbit of odd m once
        xs = [m]
        aas = []
        cum_a = [0]
        x = m
        S_acc = 0
        steps = 0
        det_bad = 0
        while x != 1:
            y = 3 * x + 1
            a = (y & -y).bit_length() - 1
            x = y >> a
            S_acc += a
            steps += 1
            # Fast float-free check: S_acc + bit_length(x) <= 2*steps + bit_length(m) + 1
            # Exact check if close:
            if S_acc + x.bit_length() > 2 * steps + m.bit_length():
                if (x << S_acc) > (m << (2 * steps)):
                    det_bad += 1
            xs.append(x)
            aas.append(a)
            cum_a.append(S_acc)

        L_orb = len(xs)  # xs[L_orb - 1] == 1
        log_xs = [_log(v) for v in xs]

        # Precompute odd-m hitting times for fixed N0 in [1, 10, 100, 1000]
        odd_syr_N0 = {}
        odd_col_N0 = {}
        for N0 in N0_list:
            if m <= N0:
                odd_syr_N0[N0] = 0
                odd_col_N0[N0] = 0
            else:
                # Find first j with xs[j] <= N0
                for j in range(1, L_orb):
                    if xs[j] <= N0:
                        odd_syr_N0[N0] = j
                        # Exact Collatz hitting time from m
                        y = 3 * xs[j - 1] + 1
                        t = 0
                        while y > N0:
                            y >>= 1
                            t += 1
                        odd_col_N0[N0] = (j - 1) + cum_a[j - 1] + 1 + t
                        break

        # Now iterate all n = m * 2^v <= N_MAX (with n >= 3)
        n = m
        v2 = 0
        while n <= N_MAX:
            if n >= 3:
                if n <= s0:
                    b = range_buckets[0]
                elif n <= s1:
                    b = range_buckets[1]
                elif n <= s2:
                    b = range_buckets[2]
                else:
                    b = range_buckets[3]

                b["count"] += 1
                if v2 == 0:
                    b["count_odd"] += 1
                    b["det_4m_violations"] += det_bad

                log_n = _log(n)
                inv_log_n = 1.0 / log_n

                # 1. Fixed N0 and slowly diverging f(n) = log log n, log n
                for N0 in N0_list:
                    if n <= N0:
                        continue
                    cs = b["cut_stats"][N0]
                    cs["count"] += 1
                    ts = odd_syr_N0[N0]
                    if m <= N0:
                        # Crossed during initial halvings
                        tmp = n
                        tc = 0
                        while tmp > N0:
                            tmp >>= 1
                            tc += 1
                    else:
                        tc = v2 + odd_col_N0[N0]
                    rs = ts * inv_log_n
                    rc = tc * inv_log_n
                    cs["syr_sum"] += rs
                    cs["syr_sum2"] += rs * rs
                    cs["col_sum"] += rc
                    cs["col_sum2"] += rc * rc
                    ds = _abs(rs - INV_LOG43)
                    dc = _abs(rc - THREE_INV_LOG43)
                    for di, d in enumerate(deltas_hit):
                        if ds > d:
                            cs["syr_tail"][di] += 1
                        if dc > d:
                            cs["col_tail"][di] += 1

                    # B_{N0, C0} for odd n
                    if v2 == 0 and N0 in (1, 10, 100):
                        bc = b["B_counts"][N0]
                        for ci, C0 in enumerate(C0_list):
                            if ts > C0 * log_n:
                                bc[ci] += 1
                        if rs > b["max_tau_ratio"][N0][0]:
                            b["max_tau_ratio"][N0] = (rs, n)

                # Slow functions: f(n) = log(log(n)) (for n >= 16 so log log n > 1) and f(n) = log(n)
                for key, tgt in (("loglog", _log(log_n) if n >= 16 else -1.0), ("log", log_n)):
                    if tgt < 1.0 or n <= tgt:
                        continue
                    cs = b["cut_stats"][key]
                    cs["count"] += 1
                    if m <= tgt:
                        ts = 0
                        tmp = n
                        tc = 0
                        while tmp > tgt:
                            tmp >>= 1
                            tc += 1
                    else:
                        ts = 0
                        tc = 0
                        for j in range(1, L_orb):
                            if xs[j] <= tgt:
                                ts = j
                                y = 3 * xs[j - 1] + 1
                                t = 0
                                while y > tgt:
                                    y >>= 1
                                    t += 1
                                tc = v2 + (j - 1) + cum_a[j - 1] + 1 + t
                                break
                    rs = ts * inv_log_n
                    rc = tc * inv_log_n
                    cs["syr_sum"] += rs
                    cs["syr_sum2"] += rs * rs
                    cs["col_sum"] += rc
                    cs["col_sum2"] += rc * rc
                    ds = _abs(rs - INV_LOG43)
                    dc = _abs(rc - THREE_INV_LOG43)
                    for di, d in enumerate(deltas_hit):
                        if ds > d:
                            cs["syr_tail"][di] += 1
                        if dc > d:
                            cs["col_tail"][di] += 1

                # 2. Power targets n^eps and Uniform FLLN deviation
                for eps in eps_list:
                    tgt = n ** eps
                    es = b["eps_stats"][eps]
                    # Syracuse hitting time of stripTwos(n) to <= n^eps
                    if m <= tgt:
                        ts = 0
                        tmp = n
                        tc = 0
                        while tmp > tgt:
                            tmp >>= 1
                            tc += 1
                    else:
                        ts = 0
                        tc = 0
                        for j in range(1, L_orb):
                            if xs[j] <= tgt:
                                ts = j
                                y = 3 * xs[j - 1] + 1
                                t = 0
                                while y > tgt:
                                    y >>= 1
                                    t += 1
                                tc = v2 + (j - 1) + cum_a[j - 1] + 1 + t
                                break
                    rs = ts * inv_log_n
                    rc = tc * inv_log_n
                    es["syr_sum"] += rs
                    es["syr_sum2"] += rs * rs
                    es["col_sum"] += rc
                    es["col_sum2"] += rc * rc
                    c_syr = (1.0 - eps) * INV_LOG43
                    c_col = (1.0 - eps) * THREE_INV_LOG43
                    ds = _abs(rs - c_syr)
                    dc = _abs(rc - c_col)
                    for di, d in enumerate(deltas_hit):
                        if ds > d:
                            es["syr_tail"][di] += 1
                        if dc > d:
                            es["col_tail"][di] += 1

                    # Uniform FLLN deviation over 0 <= j <= T_eps = floor((1-eps)/log(4/3) * log n)
                    T_eps = int((1.0 - eps) * INV_LOG43 * log_n)
                    fs = b["flln_stats"][eps]
                    max_dev = 0.0
                    max_log_x = log_xs[0]
                    hit1 = (L_orb - 1 < T_eps)
                    if hit1:
                        fs["hit1_early"] += 1
                    # Note: after hitting 1, Syr^j(m) = 1 forever (log = 0).
                    lim_in = T_eps if T_eps < L_orb else (L_orb - 1)
                    for j in range(lim_in + 1):
                        lx = log_xs[j]
                        if lx > max_log_x:
                            max_log_x = lx
                        expected = log_n - j * LOG43
                        dev = _abs(lx - expected)
                        if dev > max_dev:
                            max_dev = dev
                    if T_eps >= L_orb:
                        # For j = L_orb .. T_eps, lx = 0, expected decreases from log_n - L_orb*LOG43 to log_n - T_eps*LOG43 >= eps*log_n > 0
                        # Max |0 - expected| occurs at j = L_orb (largest expected > 0) or j = T_eps
                        dev1 = _abs(log_n - L_orb * LOG43)
                        dev2 = _abs(log_n - T_eps * LOG43)
                        if dev1 > max_dev:
                            max_dev = dev1
                        if dev2 > max_dev:
                            max_dev = dev2
                    D_val = max_dev * inv_log_n
                    pk_val = max_log_x * inv_log_n
                    fs["D_sum"] += D_val
                    fs["D_sum2"] += D_val * D_val
                    if D_val > fs["D_max"]:
                        fs["D_max"] = D_val
                    for di, d in enumerate(deltas_flln):
                        if D_val > d:
                            fs["D_tail"][di] += 1
                    fs["peak_sum"] += pk_val
                    if pk_val > fs["peak_max"]:
                        fs["peak_max"] = pk_val
                    if pk_val > 1.1:
                        fs["peak_gt_11"] += 1
                    if pk_val > 1.2:
                        fs["peak_gt_12"] += 1
                    if pk_val > 1.5:
                        fs["peak_gt_15"] += 1

            n <<= 1
            v2 += 1

    # Merge range buckets into cumulative prefix buckets [3, X] for X in scales
    prefix_buckets = []
    acc = make_bucket()
    for rb in range_buckets:
        acc["count"] += rb["count"]
        acc["count_odd"] += rb["count_odd"]
        acc["det_4m_violations"] += rb["det_4m_violations"]
        for eps in eps_list:
            for k in ("syr_sum", "syr_sum2", "col_sum", "col_sum2"):
                acc["eps_stats"][eps][k] += rb["eps_stats"][eps][k]
            for di in range(len(deltas_hit)):
                acc["eps_stats"][eps]["syr_tail"][di] += rb["eps_stats"][eps]["syr_tail"][di]
                acc["eps_stats"][eps]["col_tail"][di] += rb["eps_stats"][eps]["col_tail"][di]
            for k in ("D_sum", "D_sum2", "peak_sum", "peak_gt_11", "peak_gt_12", "peak_gt_15", "hit1_early"):
                acc["flln_stats"][eps][k] += rb["flln_stats"][eps][k]
            if rb["flln_stats"][eps]["D_max"] > acc["flln_stats"][eps]["D_max"]:
                acc["flln_stats"][eps]["D_max"] = rb["flln_stats"][eps]["D_max"]
            if rb["flln_stats"][eps]["peak_max"] > acc["flln_stats"][eps]["peak_max"]:
                acc["flln_stats"][eps]["peak_max"] = rb["flln_stats"][eps]["peak_max"]
            for di in range(len(deltas_flln)):
                acc["flln_stats"][eps]["D_tail"][di] += rb["flln_stats"][eps]["D_tail"][di]
        for key in [1, 10, 100, 1000, "loglog", "log"]:
            for k in ("count", "syr_sum", "syr_sum2", "col_sum", "col_sum2"):
                acc["cut_stats"][key][k] += rb["cut_stats"][key][k]
            for di in range(len(deltas_hit)):
                acc["cut_stats"][key]["syr_tail"][di] += rb["cut_stats"][key]["syr_tail"][di]
                acc["cut_stats"][key]["col_tail"][di] += rb["cut_stats"][key]["col_tail"][di]
        for N0 in (1, 10, 100):
            for ci in range(len(C0_list)):
                acc["B_counts"][N0][ci] += rb["B_counts"][N0][ci]
            if rb["max_tau_ratio"][N0][0] > acc["max_tau_ratio"][N0][0]:
                acc["max_tau_ratio"][N0] = rb["max_tau_ratio"][N0]
        # Snapshot deep copy
        import copy
        prefix_buckets.append(copy.deepcopy(acc))

    elapsed = time.time() - t0
    print(f"\n=== PART 1: EXACT EXHAUSTIVE CENSUS OVER ALL 3 <= n <= {N_MAX:,} ({elapsed:.2f}s) ===")
    print(f"  Universal deterministic bound 2^(S_m)*Syr^m(M) <= 4^m*M across ALL 500,000 odd M <= 10^6: "
          f"violations = {prefix_buckets[-1]['det_4m_violations']}")
    assert prefix_buckets[-1]["det_4m_violations"] == 0

    # Print Table 1: tau_{n^eps}(n) / log n
    print("\n--- 1A. Power-Target Hitting Time tau_{n^eps}(n) / log n (all 3 <= n <= X) ---")
    for eps in eps_list:
        c_syr = (1.0 - eps) * INV_LOG43
        c_col = (1.0 - eps) * THREE_INV_LOG43
        print(f"  eps = {eps:.2f} | theory: Syr = {c_syr:.4f}, Col = {c_col:.4f}")
        print(f"    {'X':>9} | {'Syr mean':>8} {'Syr SD':>7} {'CLT SD':>7} {'P(|d|>1)':>9} {'P(|d|>2)':>9} "
              f"| {'Col mean':>8} {'Col SD':>7} {'P(|d|>2)':>9}")
        for X, pb in zip(scales, prefix_buckets):
            N = pb["count"]
            es = pb["eps_stats"][eps]
            ms = es["syr_sum"] / N
            sds = math.sqrt(max(0.0, es["syr_sum2"] / N - ms * ms))
            mc = es["col_sum"] / N
            sdc = math.sqrt(max(0.0, es["col_sum2"] / N - mc * mc))
            clt = CLT_SD_SYR * math.sqrt((1.0 - eps) / math.log(X))
            print(f"    {X:9,d} | {ms:8.4f} {sds:7.4f} {clt:7.4f} "
                  f"{es['syr_tail'][1]/N:9.4f} {es['syr_tail'][2]/N:9.4f} "
                  f"| {mc:8.4f} {sdc:7.4f} {es['col_tail'][2]/N:9.4f}")

    # Print Table 1B: tau_{N0}(n) / log n and tau_{f(n)}(n) / log n
    print(f"\n--- 1B. Total-Descent Hitting Time tau_f(n) / log n "
          f"(theory: Syr = {INV_LOG43:.4f}, Col = {THREE_INV_LOG43:.4f}) ---")
    for key in [1, 10, 100, 1000, "loglog", "log"]:
        label = f"N0={key}" if isinstance(key, int) else f"f(n)={key}(n)"
        print(f"  Target {label}:")
        print(f"    {'X':>9} {'cnt':>9} | {'Syr mean':>8} {'Syr SD':>7} {'P(|d|>1)':>9} {'P(|d|>2)':>9} "
              f"| {'Col mean':>8} {'Col SD':>7} {'P(|d|>2)':>9}")
        for X, pb in zip(scales, prefix_buckets):
            cs = pb["cut_stats"][key]
            N = cs["count"]
            if N == 0:
                continue
            ms = cs["syr_sum"] / N
            sds = math.sqrt(max(0.0, cs["syr_sum2"] / N - ms * ms))
            mc = cs["col_sum"] / N
            sdc = math.sqrt(max(0.0, cs["col_sum2"] / N - mc * mc))
            print(f"    {X:9,d} {N:9,d} | {ms:8.4f} {sds:7.4f} "
                  f"{cs['syr_tail'][1]/N:9.4f} {cs['syr_tail'][2]/N:9.4f} "
                  f"| {mc:8.4f} {sdc:7.4f} {cs['col_tail'][2]/N:9.4f}")

    # Print Table 1C: Uniform FLLN sup deviation D_eps(n) & peak excursion
    print("\n--- 1C. Uniform FLLN Deviation D_eps(n) & Peak Ratio max_m log(Syr^m(stripTwos n))/log n ---")
    for eps in eps_list:
        print(f"  eps = {eps:.2f} (T_eps = floor({(1-eps)*INV_LOG43:.4f} * log n)):")
        print(f"    {'X':>9} | {'mean D':>7} {'SD D':>7} {'P(D>.2)':>8} {'P(D>.35)':>8} {'P(D>.5)':>8} "
              f"| {'mean pk':>7} {'P(pk>1.2)':>9} {'P(pk>1.5)':>9} {'hit1<T':>8}")
        for X, pb in zip(scales, prefix_buckets):
            N = pb["count"]
            fs = pb["flln_stats"][eps]
            md = fs["D_sum"] / N
            sdd = math.sqrt(max(0.0, fs["D_sum2"] / N - md * md))
            mp = fs["peak_sum"] / N
            print(f"    {X:9,d} | {md:7.4f} {sdd:7.4f} "
                  f"{fs['D_tail'][0]/N:8.4f} {fs['D_tail'][1]/N:8.4f} {fs['D_tail'][2]/N:8.4f} "
                  f"| {mp:7.4f} {fs['peak_gt_12']/N:9.5f} {fs['peak_gt_15']/N:9.5f} "
                  f"{fs['hit1_early']/N:8.4f}")

    # Print Table 1D: Empirical density of forward-invariance bad set B_{N0, C0}
    print("\n--- 1D. Empirical Bad Set B_{N0, C0} = {odd n <= X : tau_{N0}^{Syr}(n) > C0 * log n} ---")
    hdr = "    " + f"{'N0':>4} {'X':>9} {'max tau/ln':>12} | " + " ".join(f"{'C0='+str(int(c)):>9}" for c in C0_list)
    print(hdr)
    for N0 in (1, 10, 100):
        for X, pb in zip(scales, prefix_buckets):
            Nodd = pb["count_odd"]
            mr, mn = pb["max_tau_ratio"][N0]
            cols = " ".join(f"{pb['B_counts'][N0][ci]/Nodd:9.6f}" for ci in range(len(C0_list)))
            print(f"    {N0:4d} {X:9,d} {mr:6.2f}({mn:>6d}) | {cols}")
        # Also print exact counts at X = 10^6
        pb = prefix_buckets[-1]
        cnts = " ".join(f"{pb['B_counts'][N0][ci]:9d}" for ci in range(len(C0_list)))
        print(f"    {N0:4d} {'counts@1e6':>9} {'':>12} | {cnts}")


def run_large_scale_mc():
    """Large-n Monte Carlo verification at n ~ 10^12, 10^25, 10^50, 10^100
    (showing clear O(1/sqrt(log n)) convergence of FLLN and Lagarias-Weiss laws)."""
    t0 = time.time()
    rng = random.Random(20261126)
    exps = [12, 25, 50, 100]
    samples_per_exp = {12: 4000, 25: 2000, 50: 1000, 100: 500}
    eps = 0.25
    c_syr_eps = (1.0 - eps) * INV_LOG43
    c_col_eps = (1.0 - eps) * THREE_INV_LOG43

    print("\n=== PART 2: LARGE-n MONTE CARLO CONVERGENCE (n ~ 10^12 .. 10^100) ===")
    print(f"  Theory: tau_{{n^0.25}}^{{Syr}}/log n -> {c_syr_eps:.4f}, tau_1^{{Syr}}/log n -> {INV_LOG43:.4f}, "
          f"tau_1^{{Col}}/log n -> {THREE_INV_LOG43:.4f}")
    print(f"  {'scale':>7} {'log n':>6} {'M':>5} | {'tau_.25 Syr':>11} {'SD':>6} {'CLT':>6} "
          f"| {'tau_1 Syr':>9} {'SD':>6} {'CLT':>6} {'P(|d|>.5)':>9} "
          f"| {'tau_1 Col':>9} {'SD':>6} {'CLT':>6} | {'mean D_.25':>10} {'P(D>.2)':>8} {'max pk':>7}")

    for E in exps:
        M = samples_per_exp[E]
        lo = 10 ** E
        hi = 2 * lo
        sum_ts_eps = sum2_ts_eps = 0.0
        sum_ts_1 = sum2_ts_1 = 0.0
        sum_tc_1 = sum2_tc_1 = 0.0
        tail_s1_05 = 0
        sum_D = 0.0
        tail_D_02 = 0
        max_pk = 0.0
        bad_C0_11 = 0

        for _ in range(M):
            n = rng.randrange(lo, hi)
            v2 = (n & -n).bit_length() - 1
            m = n >> v2
            log_n = math.log(n)
            inv_log_n = 1.0 / log_n
            tgt_eps = int(10 ** (E * eps) * ((n / lo) ** eps))
            T_eps = int(c_syr_eps * log_n)

            x = m
            j = 0
            S = 0
            ts_eps = 0 if m <= tgt_eps else -1
            max_dev = abs(math.log(x) - log_n)
            max_lx = math.log(x)

            while x != 1:
                y = 3 * x + 1
                a = (y & -y).bit_length() - 1
                x = y >> a
                j += 1
                S += a
                if ts_eps < 0 and x <= tgt_eps:
                    ts_eps = j
                if j <= T_eps:
                    lx = math.log(x)
                    if lx > max_lx:
                        max_lx = lx
                    dev = abs(lx - (log_n - j * LOG43))
                    if dev > max_dev:
                        max_dev = dev
            if j < T_eps:
                dev1 = abs(log_n - (j + 1) * LOG43)
                dev2 = abs(log_n - T_eps * LOG43)
                max_dev = max(max_dev, dev1, dev2)

            ts_1 = j
            tc_1 = v2 + j + S  # exact for hitting 1 (since 3x+1 >= 4, last halving reaches 1)
            if ts_eps < 0:
                ts_eps = ts_1

            r_se = ts_eps * inv_log_n
            r_s1 = ts_1 * inv_log_n
            r_c1 = tc_1 * inv_log_n
            D_val = max_dev * inv_log_n
            pk_val = max_lx * inv_log_n

            sum_ts_eps += r_se
            sum2_ts_eps += r_se * r_se
            sum_ts_1 += r_s1
            sum2_ts_1 += r_s1 * r_s1
            sum_tc_1 += r_c1
            sum2_tc_1 += r_c1 * r_c1
            if abs(r_s1 - INV_LOG43) > 0.5:
                tail_s1_05 += 1
            sum_D += D_val
            if D_val > 0.2:
                tail_D_02 += 1
            if pk_val > max_pk:
                max_pk = pk_val
            if r_s1 > 11.0:
                bad_C0_11 += 1

        avg_log = E * math.log(10.0) + math.log(1.5)
        m_se = sum_ts_eps / M
        sd_se = math.sqrt(max(0.0, sum2_ts_eps / M - m_se * m_se))
        clt_se = CLT_SD_SYR * math.sqrt((1.0 - eps) / avg_log)
        m_s1 = sum_ts_1 / M
        sd_s1 = math.sqrt(max(0.0, sum2_ts_1 / M - m_s1 * m_s1))
        clt_s1 = CLT_SD_SYR / math.sqrt(avg_log)
        m_c1 = sum_tc_1 / M
        sd_c1 = math.sqrt(max(0.0, sum2_tc_1 / M - m_c1 * m_c1))
        clt_c1 = CLT_SD_COL / math.sqrt(avg_log)
        print(f"  10^{E:<4d} {avg_log:6.1f} {M:5d} | {m_se:11.4f} {sd_se:6.3f} {clt_se:6.3f} "
              f"| {m_s1:9.4f} {sd_s1:6.3f} {clt_s1:6.3f} {tail_s1_05/M:9.4f} "
              f"| {m_c1:9.4f} {sd_c1:6.3f} {clt_c1:6.3f} | {sum_D/M:10.4f} {tail_D_02/M:8.4f} {max_pk:7.4f}"
              f"  [tau_1>11 ln: {bad_C0_11}/{M}]")

    print(f"  (Large-n MC completed in {time.time() - t0:.2f}s)")


def audit_taosection2_constants():
    """Exact rational + floating audit of TaoSection2 + TaoProp108 timed block constants C_0
    and forward-invariance drift margins."""
    print("\n=== PART 3: EXACT TaoSection2 / TaoProp108 BLOCK STEP-COUNT CONSTANT C_0 AUDIT ===")
    alpha = Fraction(1001, 1000)
    a_m1 = alpha - 1                       # 1/1000
    a2_m1 = alpha ** 2 - 1                 # 2001/10^6
    a3_m1 = alpha ** 3 - 1                 # 3003001/10^9
    a3_ratio = a3_m1 / a_m1                # alpha^2 + alpha + 1 = 3003001/10^6
    a2_ratio = a2_m1 / a_m1                # alpha + 1 = 2001/1000
    diff_ratio = (a3_m1 - (alpha ** 2 - alpha)) / a_m1  # alpha^2 + 1 = 2002001/10^6

    print(f"  taoAlpha = {alpha} ({float(alpha):.6f}), alpha - 1 = {a_m1}")
    print(f"  Critical Lagarias-Weiss / forward-invariance threshold: 1 / log(4/3) = {INV_LOG43:.9f}")
    print(f"  Collatz Lagarias-Weiss constant:                        3 / log(4/3) = {THREE_INV_LOG43:.9f}")
    print(f"  Renewal CLT SD prefactors: Syr = {CLT_SD_SYR:.6f} / sqrt(log n), "
          f"Col = {CLT_SD_COL:.6f} / sqrt(log n)")

    # Option 1: Direct reuse of TaoProp108.syracuseIter_n0_le_of_goodTube (n0 = floor(log x / (10 log 2)))
    c0_opt1_exact = 1.0 / (10.0 * float(a_m1) * LOG2)
    # Using elementary Lean bound log 2 > 2/3 -> 1/(10*(1/1000)*(2/3)) = 150
    c0_opt1_lean = 150
    # Option 2: Direct reuse of TaoProp108.logOddProb_firstPassageTime_not_mem_Iy
    # At y = x^(alpha^2): sup(Iy) <= ((alpha^3 - 1)/log(4/3)) * log x
    # Needs M(x) <= C_0 * (alpha - 1) * log x  <=>  C_0 >= (alpha^2 + alpha + 1) / log(4/3)
    c0_opt2_exact = float(a3_ratio) / LOG43
    # Using ONLY TaoProp108.log_four_thirds_gt_quarter (log(4/3) > 1/4):
    # (alpha^2 + alpha + 1) * 4 = 12.012004 -> C_0 = 13 works with zero new log bounds!
    c0_opt2_lean_quarter = float(a3_ratio) * 4.0
    # Option 3: Tracking T_2 - T_1 (using lower bound on T_1 >= ((alpha^2-alpha)/log(4/3)) log x)
    c0_opt3_exact = float(diff_ratio) / LOG43

    print("\n  Timed B_step recursion: B_timed(N0, C0, x) tracks k <= C0 * log x on [x^a, x^(a^2)]:")
    print("    Need per-block first-passage upper bound M(x) <= C0 * (alpha - 1) * log x.")
    print(f"    [Option 1: goodTube n0 = floor(log x / (10 log 2))]")
    print(f"      M(x)/log x <= 1/(10 log 2) = {1/(10*LOG2):.6f}")
    print(f"      Exact threshold: C_0 >= 100 / log 2 = {c0_opt1_exact:.6f}")
    print(f"      Clean Lean integer: C_0 = 145 (or C_0 = {c0_opt1_lean} using only log 2 > 2/3)")
    print(f"      Final block [u_J^a, u_J^(a^2)]: same n0(u_J) <= C_0*(a-1)*log(u_J) -> total <= C_0*log x <= C_0*log N.")
    print(f"    [Option 2: Iy upper bound from TaoProp108.logOddProb_firstPassageTime_not_mem_Iy (RECOMMENDED)]")
    print(f"      At y = x^(a^2): M(x)/log x <= (a^3 - 1)/log(4/3) = {float(a3_m1)/LOG43:.8f}")
    print(f"      Exact threshold: C_0 >= (a^2 + a + 1) / log(4/3) = {float(a3_ratio):.6f} / log(4/3) = {c0_opt2_exact:.6f}")
    print(f"      Clean Lean integer: C_0 = 11 (exact) or C_0 = 13 (using ONLY log(4/3) > 1/4: 4*(a^2+a+1) = {c0_opt2_lean_quarter:.6f} < 13!)")
    print(f"      Final block y = u_J^a: (a^2 - 1)/log(4/3) = {float(a2_m1)/LOG43:.8f} < (a^3 - 1)/log(4/3) -> SAME C_0 works!")
    print(f"    [Option 3: Iy difference T_2 - T_1]")
    print(f"      Exact threshold: C_0 >= (a^2 + 1) / log(4/3) = {c0_opt3_exact:.6f} (C_0 = 7; saves <2x over Opt 2)")

    print("\n  Forward-invariance check for B_{N0, C0} = {M : tau_{N0}^{Syr}(M) > C0 * log M}:")
    print("    For M' = Syr^n(M) with |S - 2n| <= C*sqrt(n), log M' <= log M - n*log(4/3) + C*sqrt(n)*log 2 + 2^S/M.")
    print("    n + C0 * log M' <= C0 * log M  iff  n * (C0 * log(4/3) - 1) >= C0 * C * sqrt(n) * log 2 + O(1).")
    for name, C0 in [("Opt 2 (exact)", 11.0), ("Opt 2 (1/4 bound)", 13.0),
                     ("Opt 1 (n0)", 145.0), ("Opt 1 (2/3 bound)", 150.0)]:
        drift = C0 * LOG43 - 1.0
        # For C = 4 (typical TaoNaturalDensityCore window): min n where drift * sqrt(n) > C0 * C * log 2 + 1
        n_min_C4 = math.ceil(((C0 * 4.0 * LOG2 + 1.0) / drift) ** 2)
        c0_col = 3.0 * C0 + 1.0 / LOG2
        print(f"    {name:18s} C0 = {C0:5.1f} | drift C0*log(4/3)-1 = {drift:7.4f} (> 0!) "
              f"| n_min(C=4) = {n_min_C4:3d} | det Col C0_Col = 3*C0 + 1/log 2 = {c0_col:6.2f}")

    # Verify exact block telescoping error multiplier from TaoSection2
    q = float(alpha) ** (-0.2)
    factor = (1.0 + 2.0 / (1.0 - q)) * (float(alpha) ** 0.2)
    print(f"\n  TaoSection2 telescoping factor: q = alpha^(-1/5) = {q:.8f}, 1/(1-q) = {1/(1-q):.2f}, "
          f"total C'/C = {factor:.2f} (plus +1 final block -> {(2.0 + 2.0/(1.0-q))*(float(alpha)**0.2):.2f})")

    # Check Theorem 1 Step 1 + Step 2 parameter matching for target tolerance delta
    print("\n  Theorem 2 Step 1 + Step 2 tolerance budget (eps = delta / (4 * C0_Col_eff)):")
    for C0 in (11.0, 13.0, 145.0):
        c0_col = 3.0 * C0 + 1.0 / LOG2
        for delta in (0.1, 0.01):
            eps_syr = delta / (4.0 * C0)
            eps_col = delta / (4.0 * c0_col)
            print(f"    C0 = {C0:5.1f}, delta = {delta:.2f} -> Syr eps = {eps_syr:.6f}, Col eps = {eps_col:.6f}")


if __name__ == "__main__":
    cross_check_exact_identities()
    run_exhaustive_census(1_000_000)
    run_large_scale_mc()
    audit_taosection2_constants()
