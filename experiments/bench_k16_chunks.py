#!/usr/bin/env python3
"""
Benchmark pure-kernel Lean 4.36.0 `rfl` verification (ZERO `native_decide`,
default `maxRecDepth` and default `maxHeartbeats = 200,000`) using:
  - `sieveTreeK16` (1363 / 65536 = 2.080%)
  - `advancePow2` (balanced 2^depth stepper, depth=8 -> up to 256 steps in 8 stack frames)
  - comparing mod-9 guard (5/9 -> 1.155%) vs mod-81 guard (44/81 -> 1.130%)
  - testing exact wall-clock times for full chunked files covering:
      * N = 655,360 (> 583,288 -> unlocks k >= 2,301, S >= 3,647, L >= 5,948) [5 chunks of 131,072]
      * N = 917,504 (> 860,564 -> unlocks k >= 2,966, S >= 4,701, L >= 7,667) [7 chunks of 131,072]
"""

import subprocess
import time

LEAN_BASE = """
def compStepFast (n : Nat) : Nat :=
  if n % 2 == 0 then n / 2 else (3 * n + 1) / 2

def advancePow2 (start : Nat) : Nat -> Nat -> Nat
  | 0, cur => if Nat.blt cur start then cur else compStepFast cur
  | depth + 1, cur =>
      let mid := advancePow2 start depth cur
      if Nat.blt mid start then mid else advancePow2 start depth mid

def reachesBelowPow2 (depth n : Nat) : Bool :=
  Nat.blt (advancePow2 n depth n) n

inductive SieveTree
  | drop (k q0 : Nat)
  | coalesce (k u s B' q0 : Nat)
  | survive
  | split (even odd : SieveTree)

def checkTreeBlockMod9 (depth base : Nat) : Nat -> Nat -> SieveTree -> Bool
  | _, _, .drop _ _ => true
  | _, _, .coalesce _ _ _ _ _ => true
  | _, r, .survive =>
      let n := base + r
      let m9 := n % 9
      if m9 == 2 || m9 == 4 || m9 == 5 || m9 == 8 then true
      else reachesBelowPow2 depth n
  | d, r, .split ev od =>
      checkTreeBlockMod9 depth base (d + 1) r ev &&
      checkTreeBlockMod9 depth base (d + 1) (r + 2 ^ d) od

def checkTreeBlockMod81 (depth base : Nat) : Nat -> Nat -> SieveTree -> Bool
  | _, _, .drop _ _ => true
  | _, _, .coalesce _ _ _ _ _ => true
  | _, r, .survive =>
      let n := base + r
      let m9 := n % 9
      if m9 == 2 || m9 == 4 || m9 == 5 || m9 == 8 || n % 81 == 10 then true
      else reachesBelowPow2 depth n
  | d, r, .split ev od =>
      checkTreeBlockMod81 depth base (d + 1) r ev &&
      checkTreeBlockMod81 depth base (d + 1) (r + 2 ^ d) od

def checkPow2BlocksMod9 (depth step : Nat) (t : SieveTree) : Nat -> Nat -> Bool
  | 0, q => checkTreeBlockMod9 depth (q * step) 0 0 t
  | bdepth + 1, q =>
      checkPow2BlocksMod9 depth step t bdepth q &&
      checkPow2BlocksMod9 depth step t bdepth (q + 2 ^ bdepth)

def checkPow2BlocksMod81 (depth step : Nat) (t : SieveTree) : Nat -> Nat -> Bool
  | 0, q => checkTreeBlockMod81 depth (q * step) 0 0 t
  | bdepth + 1, q =>
      checkPow2BlocksMod81 depth step t bdepth q &&
      checkPow2BlocksMod81 depth step t bdepth (q + 2 ^ bdepth)
"""


def run_bench(label: str, fn_name: str, tree_def: str, num_chunks: int):
    # Each chunk covers 2^1 * 65536 = 131,072 integers (blocks 2*i and 2*i+1)
    # Using advancePow2 depth=8 (256 steps > max_fuel 176 for N <= 1,000,000!)
    lemmas = []
    for i in range(num_chunks):
        lemmas.append(f"theorem chunk_{i} : {fn_name} 8 65536 sieveTreeK16 1 {2*i} = true := rfl")
    code = LEAN_BASE + "\n" + tree_def + "\n" + "\n".join(lemmas) + "\n"
    t0 = time.time()
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=code, text=True, capture_output=True)
    dt = time.time() - t0
    cov = num_chunks * 131_072
    status = "PASS (pure rfl!)" if proc.returncode == 0 else f"FAIL: {(proc.stdout + proc.stderr).strip()[:120]}"
    print(f"  {label:24s} | chunks={num_chunks} | covers N={cov:9,d} | time={dt:6.2f}s ({dt/num_chunks:5.2f}s/chunk) | {status}")


def main():
    tree16 = open("/Users/tony/math/experiments/certificates/sieve_tree_k16.lean.txt").read()
    print("=== Pure-Kernel Lean 4.36.0 `rfl` Benchmark (sieveTreeK16 + advancePow2 depth=8) ===")
    run_bench("k16+mod9  (1 chunk)",  "checkPow2BlocksMod9",  tree16, 1)
    run_bench("k16+mod81 (1 chunk)",  "checkPow2BlocksMod81", tree16, 1)
    run_bench("k16+mod9  (5 chunks)", "checkPow2BlocksMod9",  tree16, 5)  # 655,360 > 583,288 -> k >= 2,301!
    run_bench("k16+mod9  (7 chunks)", "checkPow2BlocksMod9",  tree16, 7)  # 917,504 > 860,564 -> k >= 2,966!


if __name__ == "__main__":
    main()
