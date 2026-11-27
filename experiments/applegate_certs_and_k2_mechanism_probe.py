#!/usr/bin/env python3
"""
applegate_certs_and_k2_mechanism_probe.py
=========================================
Report AL Probe (#513):

  PART 1 — [AL1] Exact Compact Integer (N) Certificates for Collatz/ApplegateLagariasTreeGrowth.lean:
    1. Compressed Collatz T^{-k}(a) on (Z/3^m Z)^x:
         - m = 5 (162 states):
             * v5: 40 * (T_5^{min} v5)_a >= 53 * v5_a  (53/40 = 1.325, beats AL95 1.30208 by +0.023!)
             * w5: 250 * (T_5^{max} w5)_a <= 337 * w5_a (337/250 = 1.348, beats AL95 1.35838 by -0.010!)
             * w5_c1: ALSO satisfies 250 * w_{2a} + 250 <= 337 * w_a at a == 5 (mod 9) -> C = 1 pure-N induction
               250^k * N_k(a) <= 337^k * w5_c1[a mod 243] for ALL k >= 0, a >= 1 (3 nmid a)!
         - m = 6 (486 states):
             * v6: 125 * (T_6^{min} v6)_a >= 166 * v6_a (166/125 = 1.328)
             * w6 / w6_c1: 1000 * (T_6^{max} w6)_a <= 1343 * w6_a (1343/1000 = 1.343)
    2. Standard Collatz C^{-k}(a) on {a mod 2*3^m : 3 nmid a}:
         - m = 5 (324 states):
             * v5_std_1261: 1000 * (T_5^{std,min} v)_a >= 1261 * v_a (1.261)
             * v5_std_63:   50 * (T_5^{std,min} v)_a >= 63 * v_a     (1.260, ultra-compact!)
             * w5_std / w5_std_c1: 250 * (T_5^{std,max} w)_a <= 317 * w_a (1.268, +/-0.3% of (3+sqrt(21))/6!)
    3. 100% Pure-Python-int verification (zero floats!) + Exact Cycle-Free Root Check on a in {3..30} (T)
       and a in {5..30} (C) verifying exact recurrence, zero {0,1,2}/{0,1,2,4} collision, and direct
       pure-integer certificate inequality checks on every (a, k)!
    4. Export verified integer arrays cleanly to experiments/applegate_lagarias_certs.json and reload-verify!

  PART 2 — [AL2] Analytic Mechanism Behind K_2^2 Harnack Foster-Lyapunov Contraction (0.659 -> 0.343):
    [AL2-1] Inspect exact PGA maximizers f* of K_2^2 inside H(1/3, 39/25) at k = 6, 7, 8, 9 (q = 1):
            BOTH scale-saturated (z_target = 0.80 * 1.515^k) AND FIXED-Z_in (z_target = 9.65, 5.0)!
            Print coldest points, per-level sibling factors psi_j(f*) vs psi_j(K_2^2 f*) via exact
            P_{j+1} K_2 = K_2 P_j commutation, Harnack brackets [min M_j, max M_j], and r mod 9 / mod 27 breakdown!
    [AL2-2] Fixed-d Fine-Scale Shift Test: flat(r_flat) + extremal(d) (align_neg1, align_0, align_1, rand_blocks)
            for d = 5, 6 and r_flat = 0..5 (up to k = 11) to test asymptotic ceiling as r_flat -> inf!
    [AL2-3] Finite-Truncation (K_2^{(J)})^2 (J = 1, 2, 3, 4, inf) PGA inside H(1/3, 39/25) at k = 6, 7, 8,
            AND exact 2-step coarse-average / sibling inequality audit E[(K_2^2 f)^{-1}] vs E[f_{k-2}^{-1}]
            and E[(K_2^2 f_{k-2})^{-1}] for a candidate 100% analytic inequality E[(K_2^2 f)^{-1}] <= theta E[f^{-1}] + B!

Outputs:
  - experiments/applegate_certs_and_k2_mechanism_out.txt
  - experiments/applegate_lagarias_certs.json
  - experiments/REPORT.md §11.42
"""

import json
import math
import time
import numpy as np


# =============================================================================
# PART 1: [AL1] EXACT COMPACT INTEGER CERTIFICATES FOR APPLEGATE-LAGARIAS TREES
# =============================================================================

def build_compressed_graph(m):
    """Exact index map and transitions for Compressed Collatz on (Z/3^m Z)^x (size 2*3^{m-1})."""
    M = 3 ** m
    M_prev = 3 ** (m - 1)
    res = [a for a in range(M) if a % 3 != 0]
    idx_of = {a: idx for idx, a in enumerate(res)}
    N = len(res)
    even_idx = [idx_of[(2 * a) % M] for a in res]
    dead_end = [a % 9 == 5 for a in res]
    has_odd = [a % 9 in (2, 8) for a in res]
    odd_lifts = []
    for a in res:
        if a % 9 in (2, 8):
            r = ((2 * a - 1) // 3) % M_prev
            odd_lifts.append([idx_of[r + s * M_prev] for s in range(3)])
        else:
            odd_lifts.append(None)
    return {
        "kind": "compressed",
        "m": m,
        "modulus": M,
        "num_states": N,
        "residues": res,
        "idx_of": idx_of,
        "even_idx": even_idx,
        "dead_end": dead_end,
        "has_odd": has_odd,
        "odd_lifts": odd_lifts,
    }


def build_standard_graph(m):
    """Exact index map and transitions for Standard Collatz on {a mod 2*3^m : 3 nmid a} (size 4*3^{m-1})."""
    M3 = 3 ** m
    M3_prev = 3 ** (m - 1)
    M = 2 * M3
    res = [a for a in range(M) if a % 3 != 0]
    idx_of = {a: idx for idx, a in enumerate(res)}
    N = len(res)
    even_idx = [idx_of[(2 * a) % M] for a in res]
    dead_end = [(a % 2 == 0) and (a % 9 == 1) for a in res]  # a == 10 (mod 18)
    has_odd = [(a % 2 == 0) and (a % 9 in (4, 7)) for a in res]  # a == 4, 16 (mod 18)
    odd_lifts = []
    for a in res:
        if (a % 2 == 0) and (a % 9 in (4, 7)):
            r_mod = ((a - 1) // 3) % M3_prev
            lifts = []
            for s in range(3):
                cand = r_mod + s * M3_prev
                if cand % 2 == 0:
                    cand += M3
                assert cand % 2 == 1 and cand % M3_prev == r_mod and cand % 3 != 0
                lifts.append(idx_of[cand])
            odd_lifts.append(lifts)
        else:
            odd_lifts.append(None)
    return {
        "kind": "standard",
        "m": m,
        "modulus": M,
        "num_states": N,
        "residues": res,
        "idx_of": idx_of,
        "even_idx": even_idx,
        "dead_end": dead_end,
        "has_odd": has_odd,
        "odd_lifts": odd_lifts,
    }


def power_iter_float(graph, is_max):
    """Converged float Perron eigenvector for T^{min} (is_max=False) or T^{max} (is_max=True)."""
    N = graph["num_states"]
    even_idx = np.array(graph["even_idx"], dtype=np.int64)
    has_odd = np.array(graph["has_odd"], dtype=bool)
    lifts_arr = np.array([graph["odd_lifts"][i] for i in range(N) if graph["has_odd"][i]], dtype=np.int64)

    v = np.ones(N, dtype=np.float64)
    for _ in range(3000):
        out = v[even_idx].copy()
        if is_max:
            out[has_odd] += np.max(v[lifts_arr], axis=1)
        else:
            out[has_odd] += np.min(v[lifts_arr], axis=1)
        out /= float(np.mean(out))
        if float(np.max(np.abs(out - v))) < 1e-14:
            v = out
            break
        v = out
    out = v[even_idx].copy()
    if is_max:
        out[has_odd] += np.max(v[lifts_arr], axis=1)
    else:
        out[has_odd] += np.min(v[lifts_arr], axis=1)
    lo = float(np.min(out / v))
    hi = float(np.max(out / v))
    return v, lo, hi


def verify_cert_pure_int(graph, vec, P, Q, is_max, require_c1_dead_end=False):
    """
    100% PURE PYTHON INT VERIFIER (ZERO floats, ZERO numpy)!
    Checks:
      - len(vec) == N, every entry is Python int >= 1
      - If is_max=False: Q * (T^{min} vec)_i >= P * vec[i] for ALL i
      - If is_max=True:  Q * (T^{max} vec)_i <= P * vec[i] for ALL i
      - If is_max=True and require_c1_dead_end=True:
            at dead_end states (a == 5 mod 9 for T, a == 10 mod 18 for C),
            Q * vec[even_idx[i]] + Q <= P * vec[i]  (giving C = 1 pure-N induction Q^k N_k(a) <= P^k w_a!)
    Returns (ok: bool, min_slack: int, min_dead_end_slack: int, worst_idx: int).
    """
    N = graph["num_states"]
    assert len(vec) == N
    for x in vec:
        assert type(x) is int and x >= 1
    even_idx = graph["even_idx"]
    has_odd = graph["has_odd"]
    dead_end = graph["dead_end"]
    odd_lifts = graph["odd_lifts"]

    min_slack = None
    worst_idx = -1
    min_dead_slack = None
    for i in range(N):
        val = vec[even_idx[i]]
        if has_odd[i]:
            lifts = odd_lifts[i]
            if is_max:
                val = val + max(vec[lifts[0]], vec[lifts[1]], vec[lifts[2]])
            else:
                val = val + min(vec[lifts[0]], vec[lifts[1]], vec[lifts[2]])
        if is_max:
            slack = P * vec[i] - Q * val
            if dead_end[i]:
                d_slack = P * vec[i] - Q * val - Q
                if min_dead_slack is None or d_slack < min_dead_slack:
                    min_dead_slack = d_slack
                if require_c1_dead_end and d_slack < slack:
                    pass
        else:
            slack = Q * val - P * vec[i]
        if min_slack is None or slack < min_slack:
            min_slack = slack
            worst_idx = i

    ok = (min_slack >= 0) and ((not require_c1_dead_end) or (min_dead_slack >= 0))
    return ok, min_slack, min_dead_slack, worst_idx


def find_compact_int_cert(graph, v_float, P, Q, is_max, require_c1_dead_end=False):
    """
    Find the SMALLEST-entry exact integer certificate satisfying the pure-int inequality!
    Strategy:
      1. Try a geometric + fine ladder of scales S, rounding S * (v / min(v)).
      2. For each candidate S, also run a short pure-int monotone coordinate-repair pass:
           - For LB (is_max=False): if Q * (T_min v)_i < P * v_i, decrease v_i to floor(Q*(T_min v)_i / P) (>= 1).
           - For UB (is_max=True):  if Q * (T_max w)_i (+ Q if c1 & dead_end) > P * w_i,
             increase w_i to ceil((Q*(T_max w)_i + add) / P).
         (Note: monotone repair is a classic fixed-point / Bellman-Ford sub/super-solution relaxation!)
      3. Return the verified pure-int certificate with the smallest max(vec)!
    """
    v_norm = v_float / float(np.min(v_float))
    N = graph["num_states"]
    even_idx = graph["even_idx"]
    has_odd = graph["has_odd"]
    dead_end = graph["dead_end"]
    odd_lifts = graph["odd_lifts"]

    def repair(vec_init, max_rounds=80):
        vec = list(vec_init)
        for _ in range(max_rounds):
            changed = False
            for i in range(N):
                val = vec[even_idx[i]]
                if has_odd[i]:
                    lifts = odd_lifts[i]
                    if is_max:
                        val = val + max(vec[lifts[0]], vec[lifts[1]], vec[lifts[2]])
                    else:
                        val = val + min(vec[lifts[0]], vec[lifts[1]], vec[lifts[2]])
                if is_max:
                    rhs = Q * val + (Q if (require_c1_dead_end and dead_end[i]) else 0)
                    if P * vec[i] < rhs:
                        vec[i] = (rhs + P - 1) // P
                        changed = True
                else:
                    lhs = Q * val
                    if lhs < P * vec[i]:
                        new_v = lhs // P
                        if new_v < 1:
                            return None
                        vec[i] = new_v
                        changed = True
            if not changed:
                ok, ms, mds, _ = verify_cert_pure_int(graph, vec, P, Q, is_max, require_c1_dead_end)
                if ok:
                    return vec, ms, mds
                return None
        ok, ms, mds, _ = verify_cert_pure_int(graph, vec, P, Q, is_max, require_c1_dead_end)
        return (vec, ms, mds) if ok else None

    scales = [
        10, 15, 20, 30, 40, 50, 60, 80, 100, 120, 150, 200, 250, 300, 400, 500,
        600, 800, 1000, 1200, 1500, 2000, 2500, 3000, 4000, 5000, 7500, 10000,
        15000, 20000, 30000, 50000, 100000,
    ]
    best = None  # (max_val, vec, ms, mds, S, used_repair)
    for S in scales:
        raw = [max(1, int(round(S * float(x)))) for x in v_norm]
        ok, ms, mds, _ = verify_cert_pure_int(graph, raw, P, Q, is_max, require_c1_dead_end)
        if ok:
            mv = max(raw)
            if best is None or mv < best[0]:
                best = (mv, raw, ms, mds, S, False)
            continue
        res = repair(raw)
        if res is not None:
            vec, ms, mds = res
            mv = max(vec)
            if best is None or mv < best[0]:
                best = (mv, vec, ms, mds, S, True)
    assert best is not None, f"Failed to find integer cert for P/Q={P}/{Q}, is_max={is_max}"
    # Double-check independently!
    mv, vec, ms, mds, S_hit, used_rep = best
    ok, ms2, mds2, _ = verify_cert_pure_int(graph, vec, P, Q, is_max, require_c1_dead_end)
    assert ok and ms == ms2 and mds == mds2
    # Also compute implied C constant if not c1_dead_end
    c_needed = 1
    if is_max:
        if require_c1_dead_end:
            assert mds >= 0
            c_needed = 1
        else:
            # Need C * (P * w_i - Q * w_{even}) >= Q for all dead_end i
            min_de_raw = min(P * vec[i] - Q * vec[even_idx[i]] for i in range(N) if dead_end[i])
            c_needed = (Q + min_de_raw - 1) // min_de_raw if min_de_raw > 0 else -1
    return {
        "P": P,
        "Q": Q,
        "ratio": P / Q,
        "is_max": is_max,
        "require_c1_dead_end": require_c1_dead_end,
        "vec": vec,
        "min_val": min(vec),
        "max_val": max(vec),
        "max_bits": max(vec).bit_length(),
        "min_slack": ms,
        "min_dead_end_slack": mds,
        "C_upper": c_needed if is_max else None,
        "scale_seed": S_hit,
        "used_repair": used_rep,
    }


def exact_cycle_free_root_check(certs_bundle):
    """
    Exact brute-force verification on:
      - Compressed Collatz T: a in {3..30} (3 nmid a), k = 0..18
      - Standard Collatz C:   a in {5..30} (3 nmid a), k = 0..22
    Verifies:
      1. ZERO collision with {0, 1, 2} (for T) and {0, 1, 2, 4} (for C) across ALL depths!
      2. Exact backward recurrence N_{k+1}(a) == N_k(2a) + [odd preimage] N_k(odd_pre) holds identically
         (and N_k(3t) == 1 identically for multiples of 3!).
      3. Direct PURE-INTEGER certificate verification on every (a, k):
           - Compressed m=5: 53^k * v5[a] <= 40^k * v5_max * N_k(a)  and  250^k * N_k(a) <= 337^k * w5_c1[a]
           - Compressed m=6: 166^k * v6[a] <= 125^k * v6_max * N_k(a) and 1000^k * N_k(a) <= 1343^k * w6_c1[a]
           - Standard m=5:   1261^k * v5s[a] <= 1000^k * v5s_max * N_k(a) and 250^k * N_k(a) <= 317^k * w5s_c1[a]
    """
    g5c = build_compressed_graph(5)
    g6c = build_compressed_graph(6)
    g5s = build_standard_graph(5)

    v5 = certs_bundle["compressed_m5_lb_53_40"]["vec"]
    w5 = certs_bundle["compressed_m5_ub_337_250_c1"]["vec"]
    v6 = certs_bundle["compressed_m6_lb_166_125"]["vec"]
    w6 = certs_bundle["compressed_m6_ub_1343_1000_c1"]["vec"]
    v5s = certs_bundle["standard_m5_lb_1261_1000"]["vec"]
    w5s = certs_bundle["standard_m5_ub_317_250_c1"]["vec"]

    v5_max, v6_max, v5s_max = max(v5), max(v6), max(v5s)

    # 1. Compressed Collatz T: a in 3..30, 3 nmid a, k = 0..18
    K_c = 18
    comp_roots = [a for a in range(3, 31) if a % 3 != 0]
    comp_collisions = 0
    comp_max_nodes = 0
    comp_rec_ok = True
    # Also compute N_k by exact memoized recurrence to cross-check brute-force sets!
    memo_c = {}

    def rec_Nk_c(x, k):
        if k == 0:
            return 1
        if x % 3 == 0:
            return 1
        key = (x, k)
        if key not in memo_c:
            tot = rec_Nk_c(2 * x, k - 1)
            if x % 3 == 2:
                tot += rec_Nk_c((2 * x - 1) // 3, k - 1)
            memo_c[key] = tot
        return memo_c[key]

    min_lb_ratio_c5 = float("inf")
    max_ub_ratio_c5 = 0.0
    for a in comp_roots:
        cur = {a}
        i5 = g5c["idx_of"][a % 243]
        i6 = g6c["idx_of"][a % 729]
        for k in range(K_c + 1):
            if cur & {0, 1, 2}:
                comp_collisions += 1
            nk = len(cur)
            if nk > comp_max_nodes:
                comp_max_nodes = nk
            if nk != rec_Nk_c(a, k):
                comp_rec_ok = False
            # Pure integer certificate checks!
            assert (53 ** k) * v5[i5] <= (40 ** k) * v5_max * nk
            assert (250 ** k) * nk <= (337 ** k) * w5[i5]
            assert (166 ** k) * v6[i6] <= (125 ** k) * v6_max * nk
            assert (1000 ** k) * nk <= (1343 ** k) * w6[i6]
            if k == K_c:
                lb_r = nk / ((v5[i5] / v5_max) * ((53 / 40) ** k))
                ub_r = nk / (w5[i5] * ((337 / 250) ** k))
                min_lb_ratio_c5 = min(min_lb_ratio_c5, lb_r)
                max_ub_ratio_c5 = max(max_ub_ratio_c5, ub_r)
            if k < K_c:
                nxt = set()
                for x in cur:
                    nxt.add(2 * x)
                    if x % 3 == 2:
                        y = (2 * x - 1) // 3
                        if y >= 1:
                            nxt.add(y)
                # Verify T(y) == x for every generated preimage y on first 10 depths!
                if k < 10:
                    for y in nxt:
                        ty = (y // 2) if (y % 2 == 0) else ((3 * y + 1) // 2)
                        assert ty in cur
                cur = nxt

    # 2. Standard Collatz C: a in 5..30, 3 nmid a, k = 0..22
    K_s = 22
    std_roots = [a for a in range(5, 31) if a % 3 != 0]
    std_collisions = 0
    std_max_nodes = 0
    std_rec_ok = True
    memo_s = {}

    def rec_Nk_s(x, k):
        if k == 0:
            return 1
        if x % 3 == 0:
            return 1
        key = (x, k)
        if key not in memo_s:
            tot = rec_Nk_s(2 * x, k - 1)
            if x % 6 == 4:
                tot += rec_Nk_s((x - 1) // 3, k - 1)
            memo_s[key] = tot
        return memo_s[key]

    min_lb_ratio_s5 = float("inf")
    max_ub_ratio_s5 = 0.0
    for a in std_roots:
        cur = {a}
        i5 = g5s["idx_of"][a % 486]
        for k in range(K_s + 1):
            if cur & {0, 1, 2, 4}:
                std_collisions += 1
            nk = len(cur)
            if nk > std_max_nodes:
                std_max_nodes = nk
            if nk != rec_Nk_s(a, k):
                std_rec_ok = False
            assert (1261 ** k) * v5s[i5] <= (1000 ** k) * v5s_max * nk
            assert (250 ** k) * nk <= (317 ** k) * w5s[i5]
            if k == K_s:
                lb_r = nk / ((v5s[i5] / v5s_max) * ((1261 / 1000) ** k))
                ub_r = nk / (w5s[i5] * ((317 / 250) ** k))
                min_lb_ratio_s5 = min(min_lb_ratio_s5, lb_r)
                max_ub_ratio_s5 = max(max_ub_ratio_s5, ub_r)
            if k < K_s:
                nxt = set()
                for x in cur:
                    nxt.add(2 * x)
                    if x % 6 == 4:
                        y = (x - 1) // 3
                        if y >= 1 and y % 2 == 1:
                            nxt.add(y)
                if k < 12:
                    for y in nxt:
                        cy = (y // 2) if (y % 2 == 0) else (3 * y + 1)
                        assert cy in cur
                cur = nxt

    return {
        "compressed": {
            "num_roots": len(comp_roots),
            "K": K_c,
            "collisions_012": comp_collisions,
            "recurrence_exact": comp_rec_ok,
            "max_nodes": comp_max_nodes,
            "min_lb_margin_k18": min_lb_ratio_c5,
            "max_ub_frac_k18": max_ub_ratio_c5,
        },
        "standard": {
            "num_roots": len(std_roots),
            "K": K_s,
            "collisions_0124": std_collisions,
            "recurrence_exact": std_rec_ok,
            "max_nodes": std_max_nodes,
            "min_lb_margin_k22": min_lb_ratio_s5,
            "max_ub_frac_k22": max_ub_ratio_s5,
        },
    }


def part1_applegate_certs():
    print("=" * 118)
    print("PART 1: [AL1] EXACT COMPACT INTEGER (N) CERTIFICATES FOR Collatz/ApplegateLagariasTreeGrowth.lean")
    print("=" * 118)
    t0 = time.time()

    g5c = build_compressed_graph(5)
    g6c = build_compressed_graph(6)
    g5s = build_standard_graph(5)

    v5c_f, a5c_lo, _ = power_iter_float(g5c, is_max=False)
    w5c_f, _, b5c_hi = power_iter_float(g5c, is_max=True)
    v6c_f, a6c_lo, _ = power_iter_float(g6c, is_max=False)
    w6c_f, _, b6c_hi = power_iter_float(g6c, is_max=True)
    v5s_f, a5s_lo, _ = power_iter_float(g5s, is_max=False)
    w5s_f, _, b5s_hi = power_iter_float(g5s, is_max=True)

    specs = [
        ("compressed_m5_lb_53_40", g5c, v5c_f, 53, 40, False, False),
        ("compressed_m5_ub_337_250_min", g5c, w5c_f, 337, 250, True, False),
        ("compressed_m5_ub_337_250_c1", g5c, w5c_f, 337, 250, True, True),
        ("compressed_m6_lb_166_125", g6c, v6c_f, 166, 125, False, False),
        ("compressed_m6_ub_1343_1000_min", g6c, w6c_f, 1343, 1000, True, False),
        ("compressed_m6_ub_1343_1000_c1", g6c, w6c_f, 1343, 1000, True, True),
        ("standard_m5_lb_63_50", g5s, v5s_f, 63, 50, False, False),
        ("standard_m5_lb_1261_1000", g5s, v5s_f, 1261, 1000, False, False),
        ("standard_m5_ub_317_250_min", g5s, w5s_f, 317, 250, True, False),
        ("standard_m5_ub_317_250_c1", g5s, w5s_f, 317, 250, True, True),
    ]

    certs = {}
    print("\n  Exact Pure-Integer Certificate Summary (ALL verified with 100% pure Python int, ZERO float error!):")
    print("  Certificate Name               | States |   P / Q   |  ratio  |  [min, max]     | bits | min_slack | dead_slack | C_ub | repair")
    print("  " + "-" * 126)
    for name, g, vf, P, Q, is_max, req_c1 in specs:
        c = find_compact_int_cert(g, vf, P, Q, is_max, require_c1_dead_end=req_c1)
        certs[name] = c
        ds_str = f"{c['min_dead_end_slack']:10d}" if c["min_dead_end_slack"] is not None else "       N/A"
        cu_str = f"{c['C_upper']:4d}" if c["C_upper"] is not None else " N/A"
        print(
            f"  {name:30s} | {g['num_states']:6d} | {P:4d}/{Q:<4d} | {P/Q:7.4f} | "
            f"[{c['min_val']:5d}, {c['max_val']:6d}] | {c['max_bits']:4d} | "
            f"{c['min_slack']:9d} | {ds_str} | {cu_str} | {str(c['used_repair']):5s}"
        )

    # Save verified integer certificates cleanly to JSON!
    json_path = "experiments/applegate_lagarias_certs.json"
    export_obj = {
        "description": (
            "100% pure-integer verified Perron sub/super-eigenvector certificates for "
            "Applegate-Lagarias (1995) Collatz backward-tree bounds (Report AL #513)."
        ),
        "indexing_conventions": {
            "compressed_m5": "residues = [a for a in range(243) if a % 3 != 0] (length 162, 0-indexed)",
            "compressed_m6": "residues = [a for a in range(729) if a % 3 != 0] (length 486, 0-indexed)",
            "standard_m5": "residues = [a for a in range(486) if a % 3 != 0] (length 324, 0-indexed)",
            "pure_N_induction_LB": "P^k * v[idx(a)] <= Q^k * max(v) * N_k(a) for all k >= 0, a >= 1 (3 nmid a)",
            "pure_N_induction_UB_c1": "Q^k * N_k(a) <= P^k * w_c1[idx(a)] for all k >= 0, a >= 1 (3 nmid a) [C = 1!]",
            "pure_N_induction_UB_min": "Q^k * N_k(a) <= C_upper * P^k * w_min[idx(a)] for all k >= 0, a >= 1 (3 nmid a)",
        },
        "float_perron_benchmarks": {
            "compressed_m5": {"alpha_5": a5c_lo, "beta_5": b5c_hi},
            "compressed_m6": {"alpha_6": a6c_lo, "beta_6": b6c_hi},
            "standard_m5": {"alpha_5_std": a5s_lo, "beta_5_std": b5s_hi, "exact_avg": (3.0 + math.sqrt(21.0)) / 6.0},
        },
        "residues": {
            "compressed_m5": g5c["residues"],
            "compressed_m6": g6c["residues"],
            "standard_m5": g5s["residues"],
        },
        "certificates": certs,
    }
    with open(json_path, "w") as f:
        json.dump(export_obj, f, indent=2)

    # Reload JSON and re-verify EVERY certificate from disk in pure Python int!
    with open(json_path, "r") as f:
        reloaded = json.load(f)
    graph_map = {
        "compressed_m5": g5c,
        "compressed_m6": g6c,
        "standard_m5": g5s,
    }
    for name, c in reloaded["certificates"].items():
        g_key = "_".join(name.split("_")[:2])
        ok, ms, mds, _ = verify_cert_pure_int(
            graph_map[g_key], c["vec"], c["P"], c["Q"], c["is_max"], c["require_c1_dead_end"]
        )
        assert ok, f"Reload pure-int verification FAILED for {name}!"
    print(f"\n  [JSON Export + Reload Pure-Int Audit] Saved {len(certs)} certificates to {json_path} — 100% RELOAD PASS!")

    # Print first 12 entries of key m=5 vectors as a quick sanity preview
    print("\n  Sample First 12 Entries (index 0..11 -> residue a):")
    print(f"    compressed m=5 residues[:12]       = {g5c['residues'][:12]}")
    print(f"    v5 (53/40 LB)[:12]                 = {certs['compressed_m5_lb_53_40']['vec'][:12]}")
    print(f"    w5_c1 (337/250 UB, C=1)[:12]       = {certs['compressed_m5_ub_337_250_c1']['vec'][:12]}")
    print(f"    standard m=5 residues[:12]         = {g5s['residues'][:12]}")
    print(f"    v5_std (63/50 LB)[:12]             = {certs['standard_m5_lb_63_50']['vec'][:12]}")
    print(f"    v5_std (1261/1000 LB)[:12]         = {certs['standard_m5_lb_1261_1000']['vec'][:12]}")
    print(f"    w5_std_c1 (317/250 UB, C=1)[:12]   = {certs['standard_m5_ub_317_250_c1']['vec'][:12]}")

    # Exact Cycle-Free Root Check!
    cf = exact_cycle_free_root_check(certs)
    print("\n  [AL1-3] Exact Cycle-Free Root & Brute-Force Predecessor Verification:")
    cc = cf["compressed"]
    sc = cf["standard"]
    print(
        f"    Compressed T (a in {{3..30}}, 3 nmid a, {cc['num_roots']} roots, k = 0..{cc['K']}): "
        f"collisions with {{0,1,2}} = {cc['collisions_012']} | recurrence_exact = {cc['recurrence_exact']} | "
        f"max N_18 = {cc['max_nodes']} | ALL m=5 & m=6 pure-N cert bounds PASSED! "
        f"(k=18 margins: N_18/LB >= {cc['min_lb_margin_k18']:.3f}, N_18/UB <= {cc['max_ub_frac_k18']:.4f})"
    )
    print(
        f"    Standard   C (a in {{5..30}}, 3 nmid a, {sc['num_roots']} roots, k = 0..{sc['K']}): "
        f"collisions with {{0,1,2,4}} = {sc['collisions_0124']} | recurrence_exact = {sc['recurrence_exact']} | "
        f"max N_22 = {sc['max_nodes']} | ALL m=5 pure-N cert bounds PASSED! "
        f"(k=22 margins: N_22/LB >= {sc['min_lb_margin_k22']:.3f}, N_22/UB <= {sc['max_ub_frac_k22']:.4f})"
    )
    print(f"\n  [Part 1 elapsed: {time.time() - t0:.2f}s]")


# =============================================================================
# PART 2: [AL2] ANALYTIC MECHANISM BEHIND K_2^2 HARNACK CONTRACTION
# =============================================================================

def apply_B(h_prev, w1=0.75, w3=1.5):
    N_prev = h_prev.size
    N = 3 * N_prev
    out = np.zeros(N, dtype=np.float64)
    q = np.arange(N_prev, dtype=np.int64)
    out[0::3] = w1 * h_prev[(4 * q) % N_prev]
    out[2::3] = w3 * h_prev[(2 * q + 1) % N_prev]
    return out


def apply_B_adj(z, w1=0.75, w3=1.5):
    N = z.size
    N_prev = N // 3
    q = np.arange(N_prev, dtype=np.int64)
    out = np.zeros(N_prev, dtype=np.float64)
    out += np.bincount((4 * q) % N_prev, weights=w1 * z[0::3], minlength=N_prev)
    out += np.bincount((2 * q + 1) % N_prev, weights=w3 * z[2::3], minlength=N_prev)
    return out


def solve_K2(h_prev):
    b = apply_B(h_prev)
    N = b.size
    idx = np.arange(N, dtype=np.int64)
    perm = (4 * idx + 2) % N
    h = b.copy()
    for _ in range(80):
        h_new = 0.25 * h[perm] + b
        if float(np.max(np.abs(h_new - h))) < 1e-13 * max(1.0, float(np.max(h_new))):
            h = h_new
            break
        h = h_new
    return h


def solve_K2_adj(v_out):
    N = v_out.size
    idx = np.arange(N, dtype=np.int64)
    perm = (4 * idx + 2) % N
    inv_perm = np.empty(N, dtype=np.int64)
    inv_perm[perm] = idx
    z = v_out.copy()
    for _ in range(80):
        z_new = 0.25 * z[inv_perm] + v_out
        if float(np.max(np.abs(z_new - z))) < 1e-13 * max(1.0, float(np.max(np.abs(z_new)))):
            z = z_new
            break
        z = z_new
    return apply_B_adj(z)


def apply_K2_trunc(h_prev, J):
    """Exact finite truncation K_2^{(J)} f = sum_{j=0}^J (1/4)^j U_0^j B f (strictly positive for J >= 1!)."""
    if J is None:
        return solve_K2(h_prev)
    b = apply_B(h_prev)
    N = b.size
    idx = np.arange(N, dtype=np.int64)
    perm = (4 * idx + 2) % N
    out = b.copy()
    cur = b
    w = 1.0
    for _ in range(J):
        cur = cur[perm]
        w *= 0.25
        out += w * cur
    return out


def apply_K2_trunc_adj(v_out, J):
    """Exact adjoint of K_2^{(J)}."""
    if J is None:
        return solve_K2_adj(v_out)
    N = v_out.size
    idx = np.arange(N, dtype=np.int64)
    perm = (4 * idx + 2) % N
    inv_perm = np.empty(N, dtype=np.int64)
    inv_perm[perm] = idx
    z = v_out.copy()
    cur = v_out
    w = 1.0
    for _ in range(J):
        cur = cur[inv_perm]
        w *= 0.25
        z += w * cur
    return apply_B_adj(z)


def proj_box_simplex_3(triples, m_min, m_max):
    lo = np.min(triples, axis=1) - m_max - 1.0
    hi = np.max(triples, axis=1) - m_min + 1.0
    for _ in range(32):
        mid = 0.5 * (lo + hi)
        s = np.sum(np.clip(triples - mid[:, None], m_min, m_max), axis=1)
        lo = np.where(s > 3.0, mid, lo)
        hi = np.where(s <= 3.0, mid, hi)
    nu = 0.5 * (lo + hi)
    return np.clip(triples - nu[:, None], m_min, m_max)


def cascade_from_M_list(M_list):
    f = np.array([1.0], dtype=np.float64)
    for Mj in M_list:
        f = (Mj.T * f[None, :]).reshape(-1)
    return f


def cond_exp_levels(f):
    """Return [f_0, f_1, ..., f_k] where f_j = E[f | 3^j] (averaging over top k-j ternary digits)."""
    N = f.size
    k = int(round(math.log(N, 3)))
    assert 3 ** k == N
    lvls = [None] * (k + 1)
    lvls[k] = f
    cur = f
    for j in range(k - 1, -1, -1):
        cur = np.mean(cur.reshape(3, -1), axis=0)
        lvls[j] = cur
    return lvls


def pga_K2_2step_full(k, m_min, m_max, z_target, J=None, n_restarts=4, n_steps=80, seed=513):
    """
    Matrix-free PGA maximizing Z_out(-1) / Z_in(-1) for (K_2^{(J)})^2 inside H(m_min, m_max)
    subject to Z_in(-1) >= z_target. Returns best (R, Z_in, Z_out, f_star, out_star, M_list_star).
    """
    rng = np.random.default_rng(seed)
    N_in = 3 ** k
    N_out = 9 * N_in
    mid_v = 3.0 - m_min - m_max
    best = (0.0, 0.0, 0.0, None, None, None)

    for trial in range(n_restarts):
        M_list = []
        for j in range(1, k + 1):
            Np = 3 ** (j - 1)
            if trial == 0:
                raw = np.full((Np, 3), mid_v); raw[:, 0] = m_max; raw[:, 2] = m_min
            elif trial == 1:
                raw = np.where(rng.random((Np, 3)) < 0.5, m_min, m_max)
            elif trial == 2:
                # Coarse-flat (first 2 levels) + fine extremal!
                if j <= 2:
                    raw = 1.0 + rng.normal(0.0, 0.04, (Np, 3))
                else:
                    raw = np.full((Np, 3), mid_v); raw[:, 0] = m_max; raw[:, 2] = m_min
            elif trial == 3:
                # Fine-flat (last 2 levels) + coarse extremal!
                if j > k - 2:
                    raw = 1.0 + rng.normal(0.0, 0.04, (Np, 3))
                else:
                    raw = np.full((Np, 3), mid_v); raw[:, 0] = m_min; raw[:, 2] = m_max
            else:
                # Align_0 on fine levels + flat coarse!
                if j <= max(1, k - 6):
                    raw = 1.0 + rng.normal(0.0, 0.03, (Np, 3))
                else:
                    raw = np.full((Np, 3), mid_v); raw[:, 0] = m_min; raw[:, 2] = m_max
            M_list.append(proj_box_simplex_3(raw + rng.normal(0.0, 0.02, (Np, 3)), m_min, m_max))

        for step in range(n_steps):
            f_lvls = [np.array([1.0])]
            for Mj in M_list:
                f_lvls.append((Mj.T * f_lvls[-1][None, :]).reshape(-1))
            f = f_lvls[-1]
            cur = apply_K2_trunc(apply_K2_trunc(f, J), J)
            Z_in = float(np.mean(1.0 / f))
            Z_out = float(np.mean(1.0 / cur))
            R = Z_out / Z_in
            if Z_in >= z_target and R > best[0]:
                best = (R, Z_in, Z_out, f.copy(), cur.copy(), [m.copy() for m in M_list])

            v = (-1.0 / (N_out * Z_out)) * (cur ** (-2.0))
            v = apply_K2_trunc_adj(apply_K2_trunc_adj(v, J), J)
            g_in = (-1.0 / (N_in * Z_in)) * (f ** (-2.0))
            grad_f = (v - g_in) + (3.5 * g_in if Z_in < z_target else 0.0)
            g_cur = grad_f
            grads_M = [None] * k
            for j in range(k - 1, -1, -1):
                G = g_cur.reshape(3, -1)
                grads_M[j] = (G * f_lvls[j][None, :]).T
                g_cur = np.sum(G * M_list[j].T, axis=0)
            gn = math.sqrt(sum(float(np.sum(gm * gm)) for gm in grads_M))
            if gn < 1e-14:
                break
            sz = 0.45 * (0.985 ** step) / gn
            for j in range(k):
                M_list[j] = proj_box_simplex_3(M_list[j] + sz * grads_M[j], m_min, m_max)
    return best


def part2_k2_mechanism():
    print("\n" + "=" * 118)
    print("PART 2: [AL2] ANALYTIC MECHANISM BEHIND K_2^2 HARNACK FOSTER-LYAPUNOV CONTRACTION")
    print("=" * 118)
    t0 = time.time()
    m_min, m_max = 1.0 / 3.0, 39.0 / 25.0
    mid_v = 3.0 - m_min - m_max
    psi_e = (1.0 / m_min + 1.0 / mid_v + 1.0 / m_max) / 3.0  # 1.514880229...

    # First verify two foundational exact identities!
    rng_chk = np.random.default_rng(42)
    f_chk = np.exp(rng_chk.normal(0.0, 0.3, 243))
    v_chk = rng_chk.normal(0.0, 1.0, 729)
    for J_chk in [1, 2, 3, None]:
        lhs = float(np.dot(apply_K2_trunc(f_chk, J_chk), v_chk))
        rhs = float(np.dot(f_chk, apply_K2_trunc_adj(v_chk, J_chk)))
        assert abs(lhs - rhs) < 1e-12 * max(1.0, abs(lhs)), f"Adjoint failed for J={J_chk}"
    # Verify exact P_{j+1} K_2 = K_2 P_j commutation!
    k2_f = solve_K2(f_chk)
    lvls_in = cond_exp_levels(f_chk)
    lvls_out = cond_exp_levels(k2_f)
    max_comm_err = max(float(np.max(np.abs(lvls_out[j + 1] - solve_K2(lvls_in[j])))) for j in range(len(lvls_in)))
    assert max_comm_err < 1e-13
    print(f"\n  [Exact Identity Check] K_2^{{(J)}} adjoints (J=1,2,3,inf) err < 1e-12 | P_{{j+1}} K_2 == K_2 P_j max err = {max_comm_err:.2e}!")
    print(f"  [Harnack Cone] H(1/3, 39/25): mid = {mid_v:.6f}, max per-level sibling factor psi(-1) = {psi_e:.6f}, M_s1+M_s2 >= {3 - m_max:.4f} (= 36/25)")

    # -------------------------------------------------------------------------
    # [AL2-1] Inspect PGA maximizers f* at k = 6, 7, 8, 9: BOTH scale-saturated AND FIXED Z_in!
    # -------------------------------------------------------------------------
    print("\n[AL2-1] PGA Maximizers f* of K_2^2 inside H(1/3, 39/25) at k = 6, 7, 8, 9 (q = 1):")
    print("  Testing BOTH Scale-Saturated (Z_in >= 0.80 * psi^k) AND FIXED-Threshold (Z_in >= 9.65, Z_in >= 5.0)!")
    print("  (By lift_3 commutation, FIXED-Z_in max R is monotonically non-decreasing in k!)")
    print()

    sat_results = {}
    fix_results = {}
    for k in [6, 7, 8, 9]:
        z_sat = 0.80 * (psi_e ** k)
        nr = 5 if k <= 7 else (3 if k == 8 else 2)
        ns = 85 if k <= 7 else (55 if k == 8 else 40)
        res_sat = pga_K2_2step_full(k, m_min, m_max, z_sat, J=None, n_restarts=nr, n_steps=ns, seed=513 + 10 * k)
        sat_results[k] = res_sat

        # Fixed Z_in = 9.65 (the k=6 threshold!) and Z_in = 5.0!
        res_fix965 = pga_K2_2step_full(k, m_min, m_max, 9.65, J=None, n_restarts=nr, n_steps=ns, seed=613 + 10 * k)
        res_fix50 = pga_K2_2step_full(k, m_min, m_max, 5.00, J=None, n_restarts=nr, n_steps=ns, seed=713 + 10 * k)
        fix_results[k] = (res_fix965, res_fix50)

        R_s, zi_s, zo_s, fs, os_, _ = res_sat
        R_f9, zi_f9, zo_f9, ff9, of9, _ = res_fix965
        R_f5, zi_f5, zo_f5, ff5, of5, _ = res_fix50

        print(
            f"  k={k} (N={3**k:5d}): "
            f"SAT(Z>={z_sat:5.2f}): R={R_s:.4f} [Z={zi_s:5.2f}->{zo_s:5.2f}] | "
            f"FIX(Z>=9.65): R={R_f9:.4f} [Z={zi_f9:5.2f}->{zo_f9:5.2f}] | "
            f"FIX(Z>=5.0): R={R_f5:.4f} [Z={zi_f5:5.2f}->{zo_f5:5.2f}]"
        )

    # Detailed structural anatomy of f* for SAT and FIX(Z>=9.65) across k = 6, 7, 8, 9!
    print("\n  Detailed Per-Level Martingale Factor Anatomy: psi_j(f) = Z(f_j)/Z(f_{j-1}) vs psi_j(K_2^2 f) = Z(P_j K_2^2 f)/Z(P_{j-1} K_2^2 f):")
    print("  (Recall: P_j(K_2^2 f) == K_2^2(f_{j-2}) EXACTLY! So level j+2 of K_2^2 f is the 2-step image of level j of f!)")
    for label, res_dict in [("SCALE-SATURATED (Z >= 0.80*psi^k)", sat_results), ("FIXED Z_in >= 9.65", {k: v[0] for k, v in fix_results.items()})]:
        print(f"\n  --- {label} ---")
        for k in [6, 7, 8, 9]:
            R, zi, zo, f_st, out_st, _ = res_dict[k]
            li = cond_exp_levels(f_st)
            lo = cond_exp_levels(out_st)
            z_in_lvls = [float(np.mean(1.0 / x)) for x in li]
            z_out_lvls = [float(np.mean(1.0 / x)) for x in lo]
            psi_in = [z_in_lvls[j] / z_in_lvls[j - 1] for j in range(1, k + 1)]
            psi_out = [z_out_lvls[j] / z_out_lvls[j - 1] for j in range(1, k + 3)]
            # Also compute ratio of level-(j+2) output factor to level-j input factor!
            step_shrink = [psi_out[j + 1] / psi_in[j - 1] for j in range(1, k + 1)]
            # Coldest 3 points of f* and K_2^2 f*
            cold_in = np.argsort(f_st)[:3]
            cold_out = np.argsort(out_st)[:3]
            print(f"    k={k}: R={R:.4f} (Z_in={zi:.2f}, Z_out={zo:.2f}) | Z(f_{{k-2}})={z_in_lvls[k-2]:.2f}, Z(K2^2 f_{{k-2}})={z_out_lvls[k]:.2f}")
            print("      psi_in [j=1..k]    : " + " ".join(f"{x:.3f}" for x in psi_in))
            print("      psi_out[j=1..k+2]  : " + " ".join(f"{x:.3f}" for x in psi_out))
            print("      psi_out(j+2)/psi_in: " + " ".join(f"{x:.3f}" for x in step_shrink))
            print(
                "      coldest f* (x, mod27, val): "
                + ", ".join(f"({int(i)}, {int(i)%27:2d}, {f_st[i]:.5f})" for i in cold_in)
            )
            print(
                "      coldest K2^2 f* (r, mod27, val): "
                + ", ".join(f"({int(i)}, {int(i)%27:2d}, {out_st[i]:.5f})" for i in cold_out)
            )

    # Breakdown of Z_in(-1) and Z_out(-1) by r mod 9 (and worst/best r mod 27) on k=8 SAT & FIX!
    print("\n  Residue-Class Breakdown (r mod 9) of Z_in(-1) vs Z_out(-1) on k = 8 Maximizers:")
    for tag, (_, zi, zo, f_st, out_st, _) in [("k=8 SAT", sat_results[8]), ("k=8 FIX(Z>=9.65)", fix_results[8][0])]:
        z_in_m9 = [float(np.mean(1.0 / f_st[r::9])) for r in range(9)]
        z_out_m9 = [float(np.mean(1.0 / out_st[r::9])) for r in range(9)]
        z_out_m27 = [float(np.mean(1.0 / out_st[r::27])) for r in range(27)]
        h3 = solve_K2(solve_K2(np.array([1.0])))
        print(f"    [{tag}] Total Z_in={zi:.2f}, Z_out={zo:.2f} (R={zo/zi:.4f}):")
        print("      r mod 9 : " + " ".join(f"  r={r}  " for r in range(9)))
        print("      h_3(r)  : " + " ".join(f"{h3[r]:7.4f}" for r in range(9)))
        print("      Z_in    : " + " ".join(f"{x:7.2f}" for x in z_in_m9))
        print("      Z_out   : " + " ".join(f"{x:7.2f}" for x in z_out_m9))
        top3_27 = np.argsort(z_out_m27)[::-1][:4]
        bot3_27 = np.argsort(z_out_m27)[:3]
        print(
            "      mod 27 Z_out TOP 4: "
            + ", ".join(f"r={int(r):2d}({z_out_m27[r]:.2f})" for r in top3_27)
            + " | BOT 3: "
            + ", ".join(f"r={int(r):2d}({z_out_m27[r]:.2f})" for r in bot3_27)
        )

    # -------------------------------------------------------------------------
    # [AL2-2] Fixed-d Fine-Scale Shift Test: flat(r_flat) + extremal(d) as r_flat -> inf!
    # -------------------------------------------------------------------------
    print("\n[AL2-2] FIXED-d FINE-SCALE SHIFT TEST: flat(r_flat) + extremal(d) for d = 5, 6 and r_flat = 0..5 (up to k = 11!):")
    print("  (Tests whether pushing variance to arbitrarily fine scales r_flat -> inf keeps R(K_2^2) STRICTLY < 1!)")
    rng_b = np.random.default_rng(2026)
    for d in [5, 6]:
        print(f"\n  --- d = {d} extremal fine levels (Z_in(-1) = psi^{d} = {psi_e**d:.3f} FIXED!) ---")
        print("  r_flat |  k |  align_neg1 (K1 / K2 / K3) |   align_0   (K1 / K2 / K3) |   align_1   (K1 / K2 / K3) | rand_blocks (K1 / K2 / K3)")
        print("  " + "-" * 124)
        for r_flat in range(6):
            k = r_flat + d
            if k > 11:
                continue
            cols = []
            for mode in ["neg1", "zero", "one", "rand"]:
                M_list = []
                for j in range(1, k + 1):
                    Np = 3 ** (j - 1)
                    if j <= r_flat:
                        Mj = np.ones((Np, 3))
                    else:
                        if mode == "neg1":
                            Mj = np.full((Np, 3), mid_v); Mj[:, 0] = m_max; Mj[:, 2] = m_min
                        elif mode == "zero":
                            Mj = np.full((Np, 3), mid_v); Mj[:, 0] = m_min; Mj[:, 2] = m_max
                        elif mode == "one":
                            Mj = np.full((Np, 3), mid_v); Mj[:, 1] = m_min; Mj[:, 0] = m_max
                        else:
                            # Independent random permutation of (m_min, mid_v, m_max) per parent!
                            perms = np.array([[m_min, mid_v, m_max], [m_min, m_max, mid_v],
                                              [mid_v, m_min, m_max], [mid_v, m_max, m_min],
                                              [m_max, m_min, mid_v], [m_max, mid_v, m_min]])
                            Mj = perms[rng_b.integers(0, 6, size=Np)]
                    M_list.append(Mj)
                f = cascade_from_M_list(M_list)
                z0 = float(np.mean(1.0 / f))
                k1 = solve_K2(f)
                k2 = solve_K2(k1)
                k3 = solve_K2(k2)
                r1 = float(np.mean(1.0 / k1)) / z0
                r2 = float(np.mean(1.0 / k2)) / z0
                r3 = float(np.mean(1.0 / k3)) / z0
                cols.append(f"{r1:.4f} / {r2:.4f} / {r3:.4f}")
            print(f"    {r_flat:2d}   | {k:2d} |  " + "   |  ".join(cols))

    # -------------------------------------------------------------------------
    # [AL2-3] Finite-Truncation (K_2^{(J)})^2 PGA + Analytic Coarse-Average Inequality Audit!
    # -------------------------------------------------------------------------
    print("\n[AL2-3] FINITE-TRUNCATION (K_2^{(J)})^2 PGA (J = 1, 2, 3, 4, inf) INSIDE H(1/3, 39/25):")
    print("  (Pointwise K_2^{(J)} f <= K_2 f for all f > 0! So contracting (K_2^{(J)})^2 IMMEDIATELY implies K_2^2 contracts!)")
    print("  (Recall: J=1 has 2 terms on 0 mod 3, 1 term on 1,2 mod 3; J=2 has EXACTLY 2 terms on EVERY residue mod 3!)")
    print("   k | mode          |  J=1 (1-2 terms)  |   J=2 (2 terms)   |   J=3 (2-3 terms) |   J=4 (3 terms)   |   J=inf (exact)")
    print("  " + "-" * 116)
    for k in [6, 7, 8]:
        nr = 3 if k <= 7 else 2
        ns = 70 if k <= 7 else 50
        z_sat = 0.80 * (psi_e ** k)
        for m_label, zt in [(f"SAT(Z>={z_sat:5.2f})", z_sat), ("FIX(Z>= 9.65)", 9.65)]:
            vals = []
            for Jv in [1, 2, 3, 4, None]:
                if Jv is None:
                    res = sat_results[k] if "SAT" in m_label else fix_results[k][0]
                else:
                    res = pga_K2_2step_full(k, m_min, m_max, zt, J=Jv, n_restarts=nr, n_steps=ns, seed=813 + 100 * k + 7 * Jv)
                vals.append(f"{res[0]:6.4f} [{res[1]:5.1f}->{res[2]:4.1f}]")
            print(f"  {k:2d} | {m_label:13s} | " + " | ".join(vals))

    # Analytic 2-Step Coarse-Average & Foster-Lyapunov Slope/Intercept Audit!
    print("\n  [AL2-4] Exact 2-Step Coarse-Average & Foster-Lyapunov Envelope Audit (E[(K_2^2 f)^{-1}] <= theta * E[f^{-1}] + B):")
    print("  Sweep Z_target = 1.5, 2.0, 3.0, 5.0, 8.0, 12.0, 20.0 at k = 7, 8 to extract EXACT affine upper envelope (theta, B)!")
    print("   k | Z_target | max Z_out (K_2^2) | max R=Z_out/Z_in | Z(f_{k-2})/Z_in | Z(K2^2 f)/Z(f_{k-2}) | Z(K2^2 f)/Z(K2^2 f_{k-2})")
    print("  " + "-" * 120)
    envelope_pts = []
    for k in [7, 8]:
        z_cap = 0.85 * (psi_e ** k)
        targets = [1.5, 2.0, 3.0, 5.0, 8.0, 12.0, 20.0]
        for zt in targets:
            if zt > z_cap:
                continue
            nr = 4 if k == 7 else 2
            ns = 75 if k == 7 else 50
            R, zi, zo, f_st, out_st, _ = pga_K2_2step_full(k, m_min, m_max, zt, J=None, n_restarts=nr, n_steps=ns, seed=913 + 100 * k + int(10 * zt))
            li = cond_exp_levels(f_st)
            lo = cond_exp_levels(out_st)
            z_km2 = float(np.mean(1.0 / li[k - 2]))
            z_out_km2 = float(np.mean(1.0 / lo[k]))  # == Z(K_2^2 f_{k-2}) by exact commutation!
            envelope_pts.append((k, zi, zo, R, z_km2, z_out_km2))
            print(
                f"  {k:2d} |  {zt:6.2f}  |      {zo:8.4f}     |      {R:7.4f}     |     {z_km2/zi:7.4f}     |        {zo/z_km2:7.4f}       |          {zo/z_out_km2:7.4f}"
            )

    # Check empirical Foster-Lyapunov affine bound: for candidate theta in {0.40, 0.50, 0.60, 0.70, 0.80},
    # what is B(theta) = max (Z_out - theta * Z_in) across ALL tested k=6..9 PGA extremizers AND flat+extremal cascades?
    print("\n  Empirical Foster-Lyapunov Envelope B(theta) = max (Z_out(K_2^2 f) - theta * Z_in(f)) over ALL PGA extremizers:")
    all_pts = [(zi, zo) for (_, zi, zo, _, _, _) in envelope_pts]
    for k in [6, 7, 8, 9]:
        all_pts.append((sat_results[k][1], sat_results[k][2]))
        all_pts.append((fix_results[k][0][1], fix_results[k][0][2]))
        all_pts.append((fix_results[k][1][1], fix_results[k][1][2]))
    for th in [0.40, 0.50, 0.60, 0.70, 0.80, 0.85]:
        B_req = max(zo - th * zi for zi, zo in all_pts)
        # Stationary fixed-point ceiling Z_inf <= B / (1 - theta)
        z_ceil = B_req / (1.0 - th)
        print(f"    theta = {th:.2f} -> B_min = {B_req:6.3f}  ==>  implied uniform ceiling Z(-1) <= B/(1-theta) = {z_ceil:6.2f} (vs true tao(2) Z_inf ~ 2.48!)")

    # Also test 2-level sibling worst-case factor of K_2^2(f) / K_2^2(f_{k-2}) directly at small k=3 (exact local check)!
    print("\n  [AL2-5] Exact Local 2-Level Sibling Contraction Factor sup E[(K_2^2 f / K_2^2 f_{k-2})^{-1} | 3^k]:")
    print("  (Comparing raw 2-level Harnack factor psi(-1)^2 = 2.2949 vs K_2^2-mixed 2-level factor on f*!)")
    for k in [6, 7, 8]:
        for tag, res in [("SAT", sat_results[k]), ("FIX(9.65)", fix_results[k][0])]:
            _, _, _, f_st, out_st, _ = res
            lo = cond_exp_levels(out_st)
            # Ratio of out_st (level k+2) to lo[k] (level k, repeated 9 times via reshape(9, -1))
            base = lo[k]
            ratio_9 = out_st.reshape(9, -1) / base[None, :]
            fib_inv = np.mean(1.0 / ratio_9, axis=0)  # conditional E[(K2^2 f / K2^2 f_{k-2})^{-1} | 3^k]
            print(
                f"    k={k} {tag:9s}: E_r[fib_inv] = {float(np.mean(fib_inv)):.4f}, "
                f"max_r fib_inv = {float(np.max(fib_inv)):.4f} (vs raw psi^2 = {psi_e**2:.4f}!), "
                f"weighted Z(K2^2 f)/Z(K2^2 f_{{k-2}}) = {float(np.mean(1.0/out_st))/float(np.mean(1.0/base)):.4f}"
            )

    # [AL2-6] Adversarial Sparse-Scale (G=1,2,3 up to k=12) & Single-Level Infinitesimal alpha_0(K_2^m) Audit!
    print("\n  [AL2-6] Adversarial Sparse-Scale Stride Test (G = 1, 2, 3 up to k = 12) & Single-Level alpha_0(K_2^m) Warning:")
    h3 = solve_K2(solve_K2(np.array([1.0])))
    z3 = float(np.mean(1.0 / h3))
    for G, d_list in [(1, [4, 5]), (2, [4, 5]), (3, [3, 4])]:
        for d in d_list:
            k = G * d
            rows = []
            for mode, triple in [("neg1", [m_max, mid_v, m_min]), ("sym0", [1.0 / 3.0, 4.0 / 3.0, 4.0 / 3.0])]:
                M_list = [
                    np.tile(triple, (3 ** (j - 1), 1)) if (j % G == 0) else np.ones((3 ** (j - 1), 3))
                    for j in range(1, k + 1)
                ]
                f = cascade_from_M_list(M_list)
                z0 = float(np.mean(1.0 / f))
                k2 = solve_K2(solve_K2(f))
                zo = float(np.mean(1.0 / k2))
                a_eff = math.log(max(1e-9, zo / z3)) / math.log(z0)
                rows.append(f"{mode}: Z={z0:5.2f}->{zo:5.2f} (R={zo/z0:.4f}, a_eff={a_eff:.3f})")
            print(f"    stride G={G}, d={d} (k={k:2d}): " + " | ".join(rows))

    # Single-level infinitesimal perturbation norm alpha_0(K_2^m) = sup_{E[delta|3^{k-1}]=0} (1/Z_{m+1}) E[h_{m+1}^{-3} (K_2^m delta)^2] / E[delta^2]
    print("    Single-level infinitesimal norm alpha_0(K_2^m) for k = 1..7 (proving zero-carry u_even=(-2,1,1) approaches 1^-!):")
    for m_steps in [1, 2, 3]:
        hm = np.array([1.0])
        for _ in range(m_steps):
            hm = solve_K2(hm)
        zm = float(np.mean(1.0 / hm))
        M3 = 3 ** m_steps
        vals = []
        for k in range(1, 8):
            N = 3 ** k
            Np = 3 ** (k - 1)
            w = (np.tile(hm, N) ** (-3.0)) / (M3 * zm)
            v = np.zeros(N)
            v[:Np] = 1.0; v[2 * Np:] = -1.0
            v = (v.reshape(3, Np) - np.mean(v.reshape(3, Np), axis=0, keepdims=True)).reshape(-1)
            v /= float(np.linalg.norm(v))
            lam = 0.0
            for it in range(300):
                u = v
                for _ in range(m_steps):
                    u = solve_K2(u)
                u = w * u
                for _ in range(m_steps):
                    u = solve_K2_adj(u)
                u = (u.reshape(3, Np) - np.mean(u.reshape(3, Np), axis=0, keepdims=True)).reshape(-1)
                lam_new = float(np.dot(v, u))
                v = u / float(np.linalg.norm(u))
                if abs(lam_new - lam) < 1e-8 and it > 20:
                    lam = lam_new
                    break
                lam = lam_new
            vals.append(f"k={k}:{lam:.4f}")
        print(f"      m={m_steps} (Z_{m_steps+1}={zm:.4f}): " + ", ".join(vals))

    print(f"\n  [Part 2 elapsed: {time.time() - t0:.2f}s]")


if __name__ == "__main__":
    t_start = time.time()
    print("Report AL Probe: Exact Integer Applegate-Lagarias Certs & K_2^2 Harnack Mechanism (#513)")
    print("=" * 118)
    part1_applegate_certs()
    part2_k2_mechanism()
    print("\n" + "=" * 118)
    print(f"ALL PARTS COMPLETED SUCCESSFULLY in {time.time() - t_start:.2f}s")
    print("=" * 118)
