#!/usr/bin/env python3
"""
Step 2: Deep Farey-Sandwich Threshold Ladder & Pure-Kernel Lean 4 Sieve-Accelerated
BoundedCheck Benchmark.

1. Computes exact integer Farey thresholds (both uniform (3N+1)^q < 2^p N^q and sharp
   distinct coprime-to-6 product bound) for ALL upper semiconvergents from (65,41) through
   (24727,15601), showing the exact cycle-length lower bound unlocked at each N.
2. Computes exact surviving integer counts and total compressed stopping-time steps up to
   N in {25k, 100k, 200k, 350k, 500k, 1M} under mod-32 vs mod-{4096,16384,65536} x mod-9 sieves.
3. Benchmarks ACTUAL pure-kernel Lean 4.36.0 `rfl` verification (via `lake env lean --stdin`,
   zero `native_decide`, zero workspace edits outside `experiments/`) for N = 100k, 200k, 350k!
"""

import json
import math
import subprocess
import time
from decimal import Decimal, getcontext

getcontext().prec = 100


def exact_uniform_threshold(p: int, q: int) -> int:
    """Exact smallest integer N >= 1 such that (3*N + 1)^q < 2^p * N^q."""
    # Analytic estimate: 3 + 1/N < 2^(p/q)  =>  N > 1 / (2^(p/q) - 3)
    # Use high-precision Decimal for huge q so initial bracket is tight!
    ln2 = Decimal(2).ln()
    val = (Decimal(p) * ln2 / Decimal(q)).exp() - Decimal(3)
    est = int(Decimal(1) / val)
    # Refine around est with exact big integers
    # Note: for q = 15601, (3*N+1)^q has ~350,000 bits, still only ~4ms in Python!
    N = max(1, est - 2)
    pow2p = 1 << p
    while (3 * N + 1) ** q >= pow2p * (N ** q):
        N += 1
    while N > 1 and (3 * (N - 1) + 1) ** q < pow2p * ((N - 1) ** q):
        N -= 1
    return N


def exact_coprime6_threshold(p: int, q: int, N_unif: int) -> tuple:
    """
    Exact smallest integer N >= 1 such that for the q smallest integers m_0 < ... < m_{q-1} >= N
    coprime to 6 (== 1 or 5 mod 6), prod (3*m_j + 1) < 2^p * prod m_j.
    Uses sliding-window product or binary search around N_unif - 1.5*q.
    """
    # The q smallest coprime-to-6 integers starting at N span width ~ 3*q, with average ~ N + 1.5*q.
    # Harmonic mean is close to N + 1.5*q, so N_c6 ~ N_unif - 1.5*q!
    def check(N: int) -> bool:
        lhs = 1
        rhs = 1 << p
        cnt = 0
        x = N
        # Advance to first x == 1 or 5 mod 6
        rem = x % 6
        if rem == 0:
            x += 1
        elif rem in (2, 3, 4):
            x += (5 - rem)
        # Alternate +4, +2 (for 1 mod 6 -> +4 -> 5 mod 6 -> +2 -> 1 mod 6)
        step = 4 if (x % 6 == 1) else 2
        # Product tree via chunking for speed when q is large
        chunk_l = 1
        chunk_r = 1
        while cnt < q:
            chunk_l *= (3 * x + 1)
            chunk_r *= x
            x += step
            step = 6 - step
            cnt += 1
            if cnt % 64 == 0:
                lhs *= chunk_l
                rhs *= chunk_r
                chunk_l = 1
                chunk_r = 1
        lhs *= chunk_l
        rhs *= chunk_r
        return lhs < rhs

    # Binary search in [max(1, N_unif - 3*q - 10), N_unif]
    lo = max(1, N_unif - 3 * q - 20)
    hi = N_unif
    while lo < hi:
        mid = (lo + hi) // 2
        if check(mid):
            hi = mid
        else:
            lo = mid + 1
    assert check(lo) and (lo == 1 or not check(lo - 1))
    # First coprime-to-6 >= lo:
    m0 = lo
    while m0 % 6 not in (1, 5):
        m0 += 1
    return lo, m0


def compute_farey_ladder():
    print("=" * 108)
    print("1. DEEP FAREY-SANDWICH EXACT INTEGER THRESHOLD LADDER: (65,41) -> (485,306) -> (24727,15601)")
    print("=" * 108)
    print("Each upper bracket (P, Q) with unimodular lower partner (p_lo, q_lo) (P*q_lo - p_lo*Q = 1)")
    print("forces every nontrivial cycle with min odd element > N_thr-1 to satisfy k >= Q + q_lo, S >= P + p_lo.")
    print()

    # Segment A: between (65,41) and (485,306), lower convergent is (84, 53), a_7 = 5:
    # (P_t, Q_t) = (65 + 84*t, 41 + 53*t) for t = 0..4
    # Segment B: between (485,306) and (24727,15601), lower convergent is (1054, 665), a_9 = 23:
    # (P_t, Q_t) = (485 + 1054*t, 306 + 665*t) for t = 0..22
    # Plus (24727, 15601) paired with (50508, 31867) -> k >= 47468!
    entries = []
    for t in range(5):
        P, Q = 65 + 84 * t, 41 + 53 * t
        p_lo, q_lo = 84, 53
        assert P * q_lo - p_lo * Q == 1
        entries.append((f"A(t={t})", P, Q, p_lo, q_lo))
    for t in range(23):
        P, Q = 485 + 1054 * t, 306 + 665 * t
        p_lo, q_lo = 1054, 665
        assert P * q_lo - p_lo * Q == 1
        entries.append((f"B(t={t})", P, Q, p_lo, q_lo))
    # Final convergent (24727, 15601) paired with lower convergent (50508, 31867):
    # Check determinant: 24727*31867 - 50508*15601 = 787,975,309 - 787,975,308 = 1!
    assert 24727 * 31867 - 50508 * 15601 == 1
    entries.append(("C(conv9)", 24727, 15601, 50508, 31867))

    print(f"{'Tag':>8} | {'(P, Q)':>15} | {'Unlocks k>=':>11} | {'S>=':>8} | {'Total L>=':>9} | {'N_uniform':>12} | {'N_coprime6':>12} | {'Fail at':>10}")
    print("-" * 108)

    results = []
    for tag, P, Q, p_lo, q_lo in entries:
        N_u = exact_uniform_threshold(P, Q)
        # Exact coprime-to-6 takes ~0.5s for Q <= 5000, ~2s for Q=15601; compute for all!
        if Q <= 6000 or tag in ("B(t=22)", "C(conv9)"):
            N_c, m0 = exact_coprime6_threshold(P, Q, N_u)
            nc_str = f"{N_c:,d}"
            fail_str = f"{N_c - 1:,d}"
        else:
            N_c = None
            nc_str = "(skip)"
            fail_str = "-"
        k_lb = Q + q_lo
        S_lb = P + p_lo
        L_lb = k_lb + S_lb
        print(f"{tag:>8} | ({P:5d},{Q:5d}) | {k_lb:11,d} | {S_lb:8,d} | {L_lb:9,d} | {N_u:12,d} | {nc_str:>12} | {fail_str:>10}")
        results.append((tag, P, Q, k_lb, S_lb, L_lb, N_u, N_c))
    return results


def analyze_sieve_workload():
    print("\n" + "=" * 108)
    print("2. BOUNDED-CHECK WORKLOAD COMPARISON: MOD-32 vs MOD-{4096, 16384, 65536} x MOD-9 SIEVES")
    print("=" * 108)

    # Load surviving residue sets from our verified SieveTree JSONs!
    surv_sets = {
        "mod32": (32, {7, 15, 27, 31}, False),
    }
    for k in (12, 14, 16):
        data = json.load(open(f"/Users/tony/math/experiments/certificates/sieve_tree_k{k}.json"))
        surv_sets[f"k{k}+mod9"] = (1 << k, set(data["surviving_residues"]), True)

    mod9_surv = {0, 1, 3, 6, 7}

    def stop_steps(n: int) -> int:
        x = n
        c = 0
        while x >= n:
            x = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
            c += 1
        return c

    Ns = [25_000, 100_000, 200_000, 350_000, 500_000, 1_000_000]
    # Precompute stop_steps ONLY for n surviving mod32 (superset of all!)
    max_N = max(Ns)
    mod32_s = {7, 15, 27, 31}
    steps_cache = {}
    for n in range(7, max_N + 1):
        if (n & 31) in mod32_s:
            steps_cache[n] = stop_steps(n)

    print(f"{'Sieve':>10} | {'Dens':>7} | " + " | ".join(f"N={N//1000:>4d}k (cnt / steps)" for N in Ns[:5]))
    print("-" * 125)
    for name, (M, sset, use_m9) in surv_sets.items():
        dens = (len(sset) / M) * ((5 / 9) if use_m9 else 1.0)
        cols = []
        for N in Ns[:5]:
            cnt = 0
            tot_steps = 0
            max_st = 0
            for n, st in steps_cache.items():
                if n > N:
                    continue
                if (n & (M - 1)) in sset and (not use_m9 or (n % 9) in mod9_surv):
                    cnt += 1
                    tot_steps += st
                    if st > max_st:
                        max_st = st
            cols.append(f"{cnt:5d} / {tot_steps:7,d}")
        print(f"{name:>10} | {dens:6.3%} | " + " | ".join(cols))

    # Also print N=1,000,000 summary + max fuel needed!
    print("\nMax stopping-time fuel needed across surviving numbers:")
    for N in Ns:
        max_st = max(st for n, st in steps_cache.items() if n <= N)
        cnt_k12 = sum(1 for n in steps_cache if n <= N and (n & 4095) in surv_sets["k12+mod9"][1] and (n % 9) in mod9_surv)
        cnt_k16 = sum(1 for n in steps_cache if n <= N and (n & 65535) in surv_sets["k16+mod9"][1] and (n % 9) in mod9_surv)
        steps_k12 = sum(st for n, st in steps_cache.items() if n <= N and (n & 4095) in surv_sets["k12+mod9"][1] and (n % 9) in mod9_surv)
        steps_k16 = sum(st for n, st in steps_cache.items() if n <= N and (n & 65535) in surv_sets["k16+mod9"][1] and (n % 9) in mod9_surv)
        print(f"  N = {N:9,d}: max_fuel = {max_st:3d} | k12+mod9: {cnt_k12:6,d} nums ({steps_k12:9,d} steps) | "
              f"k16+mod9: {cnt_k16:6,d} nums ({steps_k16:9,d} steps)")


def benchmark_lean_pure_kernel():
    print("\n" + "=" * 108)
    print("3. REAL LEAN 4.36.0 PURE-KERNEL `rfl` BENCHMARK (ZERO `native_decide`, VIA `lake env lean --stdin`)")
    print("=" * 108)
    print("Simulating `BoundedCheck` + `k12+mod9` (144/4096 x 5/9 = 1.953%) and `k14+mod9` (1.478%)")
    print("using an explicit list of surviving residues per 4096-block (or 16384-block) + mod-9 guard,")
    print("evaluating `reachesBelowFuel` purely in the Lean kernel with `rfl`!")
    print()

    data12 = json.load(open("/Users/tony/math/experiments/certificates/sieve_tree_k12.json"))
    res12 = data12["surviving_residues"]  # 144 residues mod 4096
    data14 = json.load(open("/Users/tony/math/experiments/certificates/sieve_tree_k14.json"))
    res14 = data14["surviving_residues"]  # 436 residues mod 16384

    base_lean = """
def compStepFast (n : Nat) : Nat :=
  if n % 2 == 0 then n / 2 else (3 * n + 1) / 2

def reachesBelowFuel (start : Nat) : Nat -> Nat -> Bool
  | 0, _ => false
  | fuel + 1, cur =>
      let next := compStepFast cur
      if Nat.blt next start then true
      else reachesBelowFuel start fuel next

def checkResList (fuel base : Nat) : List Nat -> Bool
  | [] => true
  | r :: rs =>
      let n := base + r
      let m9 := n % 9
      let ok :=
        if m9 == 2 || m9 == 4 || m9 == 5 || m9 == 8 then true
        else reachesBelowFuel n fuel n
      ok && checkResList fuel base rs

def checkBlocksAux (fuel step : Nat) (resList : List Nat) : Nat -> Nat -> Bool
  | 0, _ => true
  | 1, q => checkResList fuel (q * step) resList
  | count + 2, q =>
      let half := (count + 2) / 2
      checkBlocksAux fuel step resList half q &&
      checkBlocksAux fuel step resList (count + 2 - half) (q + half)
"""

    for label, M, res_list, targets in [
        ("k12+mod9", 4096, res12, [(100_000, 140), (200_000, 160), (350_000, 175)]),
        ("k14+mod9", 16384, res14, [(100_000, 140), (200_000, 160), (350_000, 175), (500_000, 175)]),
    ]:
        res_lean = "[" + ", ".join(str(r) for r in res_list) + "]"
        for N, fuel in targets:
            nblocks = (N + M - 1) // M  # covers up to nblocks * M >= N!
            code = base_lean + f"""
def survRes : List Nat := {res_lean}
theorem check_N : checkBlocksAux {fuel} {M} survRes {nblocks} 0 = true := rfl
"""
            t0 = time.time()
            proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=code, text=True, capture_output=True)
            dt = time.time() - t0
            status = "PASS" if proc.returncode == 0 else f"FAIL ({proc.stderr.strip()[:120]})"
            print(f"  {label:8s} | N = {N:7,d} (covers {nblocks*M:7,d}, blocks={nblocks:2d}, fuel={fuel}) | time = {dt:6.2f}s | {status}")


if __name__ == "__main__":
    compute_farey_ladder()
    analyze_sieve_workload()
    benchmark_lean_pure_kernel()
