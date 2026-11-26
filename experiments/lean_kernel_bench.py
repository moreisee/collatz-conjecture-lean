#!/usr/bin/env python3
"""
Pure-kernel Lean 4.36.0 `rfl` benchmark (zero `native_decide`, default `maxRecDepth`)
combining `SieveTree` traversal + mod-9 guard + structural `2^depth`-block recursion.
Tests exact wall-clock verification times for:
  - N = 131,072 (> 99,781 -> unlocks k >= 971, S >= 1539, L >= 2510)
  - N = 344,064 / 524,288 (> 330,750 -> unlocks k >= 1636, S >= 2593, L >= 4229)
  - N = 655,360 (> 583,288 -> unlocks k >= 2301, S >= 3647, L >= 5948)
  - N = 1,048,576 (> 860,564 -> unlocks k >= 2966, S >= 4701, L >= 7667)
"""

import subprocess
import time

LEAN_HEADER = """
def compStepFast (n : Nat) : Nat :=
  if n % 2 == 0 then n / 2 else (3 * n + 1) / 2

def reachesBelowFuel (start : Nat) : Nat -> Nat -> Bool
  | 0, _ => false
  | fuel + 1, cur =>
      let next := compStepFast cur
      if Nat.blt next start then true
      else reachesBelowFuel start fuel next

inductive SieveTree
  | drop (k q0 : Nat)
  | coalesce (k u s B' q0 : Nat)
  | survive
  | split (even odd : SieveTree)

def checkTreeBlock (fuel base : Nat) : Nat -> Nat -> SieveTree -> Bool
  | _, _, .drop _ _ => true
  | _, _, .coalesce _ _ _ _ _ => true
  | _, r, .survive =>
      let n := base + r
      let m9 := n % 9
      if m9 == 2 || m9 == 4 || m9 == 5 || m9 == 8 then true
      else reachesBelowFuel n fuel n
  | d, r, .split ev od =>
      checkTreeBlock fuel base (d + 1) r ev &&
      checkTreeBlock fuel base (d + 1) (r + 2 ^ d) od

def checkPow2Blocks (fuel step : Nat) (t : SieveTree) : Nat -> Nat -> Bool
  | 0, q => checkTreeBlock fuel (q * step) 0 0 t
  | depth + 1, q =>
      checkPow2Blocks fuel step t depth q &&
      checkPow2Blocks fuel step t depth (q + 2 ^ depth)
"""


def main():
    tests = [
        (12, 4096, 5, 140),   # covers 131,072  (> 99,781 -> k>=971)
        (14, 16384, 3, 140),  # covers 131,072  (> 99,781 -> k>=971)
        (16, 65536, 1, 140),  # covers 131,072  (> 99,781 -> k>=971)
        (14, 16384, 5, 175),  # covers 524,288  (> 330,750 -> k>=1636)
        (16, 65536, 3, 175),  # covers 524,288  (> 330,750 -> k>=1636)
        (16, 65536, 4, 180),  # covers 1,048,576 (> 860,564 -> k>=2966)
    ]

    print(f"{'Sieve':>10} | {'Covers N':>11} | {'Blocks':>8} | {'Fuel':>4} | {'Lean rfl time':>13} | Status")
    print("-" * 75)
    for k, step, bdepth, fuel in tests:
        tree_def = open(f"/Users/tony/math/experiments/certificates/sieve_tree_k{k}.lean.txt").read()
        cov = step * (1 << bdepth)
        code = LEAN_HEADER + "\n" + tree_def + f"""
theorem check_cov : checkPow2Blocks {fuel} {step} sieveTreeK{k} {bdepth} 0 = true := rfl
"""
        t0 = time.time()
        proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=code, text=True, capture_output=True)
        dt = time.time() - t0
        status = "PASS (pure rfl!)" if proc.returncode == 0 else f"FAIL: {(proc.stdout + proc.stderr).strip()[:100]}"
        print(f"k={k:2d}+mod9  | {cov:11,d} | 2^{bdepth:<2d}={1<<bdepth:3d} | {fuel:4d} | {dt:12.2f}s | {status}")
        if proc.returncode != 0 and dt > 60:
            break


if __name__ == "__main__":
    main()
