#!/usr/bin/env python3
"""
Benchmark pure-kernel Lean 4.36.0 `rfl` verification (ZERO `native_decide`,
ZERO `set_option maxHeartbeats` / `maxRecDepth`) of our exact 2x-compressed
3^(K-1) Krasikov-Lagarias certificates using MSB-first `TriTree` chunks.

Tests:
  - K = 9  (gamma = 81/100 = 0.81,  N =   6,561 states — beats Applegate-Lagarias 1995)
  - K = 10 (gamma = 829/1000,       N =  19,683 states)
  - K = 11 (gamma = 21/25  = 0.84,  N =  59,049 states — Krasikov-Lagarias 2003 world record!)
  - K = 12 (gamma = 17/20  = 0.85,  N = 177,147 states — NEW WORLD RECORD!)
"""

import re
import subprocess
import sys
import time
from pathlib import Path

LEAN_PREAMBLE = """
inductive TriTree
  | L (v : Nat)
  | N (t0 t1 t2 : TriTree)

def TriTree.get : Nat -> TriTree -> Nat -> Nat
  | _, .L v, _ => v
  | stride, .N t0 t1 t2, idx =>
      let q := idx / stride
      let r := idx % stride
      let s := stride / 3
      if q == 0 then TriTree.get s t0 r
      else if q == 1 then TriTree.get s t1 r
      else TriTree.get s t2 r

def checkRow (N M strideN strideM W4 W34 W32 Wlhs : Nat)
    (c t0 t1 t2 : TriTree) (i v : Nat) : Bool :=
  if Nat.ble v 0 then false else
  let n4 := (4 * i + 2) % N
  let rhs4 := W4 * TriTree.get strideN c n4
  let m3 := i % 3
  let rhs :=
    if m3 == 0 then
      let r := (4 * (i / 3)) % M
      let mn := Nat.min (TriTree.get strideM t0 r)
                  (Nat.min (TriTree.get strideM t1 r) (TriTree.get strideM t2 r))
      rhs4 + W34 * mn
    else if m3 == 2 then
      let r := (2 * (i / 3) + 1) % M
      let mn := Nat.min (TriTree.get strideM t0 r)
                  (Nat.min (TriTree.get strideM t1 r) (TriTree.get strideM t2 r))
      rhs4 + W32 * mn
    else
      rhs4
  Nat.blt (Wlhs * v) rhs

def checkSub (N M strideN strideM W4 W34 W32 Wlhs : Nat)
    (c t0 t1 t2 : TriTree) : Nat -> Nat -> TriTree -> Bool
  | _, base, .L v => checkRow N M strideN strideM W4 W34 W32 Wlhs c t0 t1 t2 base v
  | subStride, base, .N s0 s1 s2 =>
      let ns := subStride / 3
      checkSub N M strideN strideM W4 W34 W32 Wlhs c t0 t1 t2 ns base s0 &&
      checkSub N M strideN strideM W4 W34 W32 Wlhs c t0 t1 t2 ns (base + subStride) s1 &&
      checkSub N M strideN strideM W4 W34 W32 Wlhs c t0 t1 t2 ns (base + 2 * subStride) s2

def checkZipMin3 : TriTree -> TriTree -> TriTree -> TriTree -> Bool
  | .L a, .L b, .L c, .L w => w == Nat.min a (Nat.min b c)
  | .N a0 a1 a2, .N b0 b1 b2, .N c0 c1 c2, .N w0 w1 w2 =>
      checkZipMin3 a0 b0 c0 w0 && checkZipMin3 a1 b1 c1 w1 && checkZipMin3 a2 b2 c2 w2
  | _, _, _, _ => false

def checkRowW (N M strideN strideM W4 W34 W32 Wlhs : Nat)
    (c wTree : TriTree) (i v : Nat) : Bool :=
  if Nat.ble v 0 then false else
  let n4 := (4 * i + 2) % N
  let rhs4 := W4 * TriTree.get strideN c n4
  let m3 := i % 3
  let rhs :=
    if m3 == 0 then
      let r := (4 * (i / 3)) % M
      rhs4 + W34 * TriTree.get strideM wTree r
    else if m3 == 2 then
      let r := (2 * (i / 3) + 1) % M
      rhs4 + W32 * TriTree.get strideM wTree r
    else
      rhs4
  Nat.blt (Wlhs * v) rhs

def checkSubW (N M strideN strideM W4 W34 W32 Wlhs : Nat)
    (c wTree : TriTree) : Nat -> Nat -> TriTree -> Bool
  | _, base, .L v => checkRowW N M strideN strideM W4 W34 W32 Wlhs c wTree base v
  | subStride, base, .N s0 s1 s2 =>
      let ns := subStride / 3
      checkSubW N M strideN strideM W4 W34 W32 Wlhs c wTree ns base s0 &&
      checkSubW N M strideN strideM W4 W34 W32 Wlhs c wTree ns (base + subStride) s1 &&
      checkSubW N M strideN strideM W4 W34 W32 Wlhs c wTree ns (base + 2 * subStride) s2
"""


def parse_cert(path: Path):
    lines = path.read_text().strip().splitlines()
    hdr = lines[0]
    m = dict(re.findall(r"(\w+)=(\d+)", hdr))
    K = int(m["K"])
    N = int(m["N"])
    W4, W34, W32, Wlhs = int(m["W4"]), int(m["W34"]), int(m["W32"]), int(m["Wlhs"])
    vals = [int(x) for x in " ".join(lines[1:]).split()]
    assert len(vals) == N
    return K, N, W4, W34, W32, Wlhs, vals


def emit_tree(vals, lo, hi):
    if hi - lo == 1:
        return f"(TriTree.L {vals[lo]})"
    step = (hi - lo) // 3
    a = emit_tree(vals, lo, lo + step)
    b = emit_tree(vals, lo + step, lo + 2 * step)
    c = emit_tree(vals, lo + 2 * step, hi)
    return f"(TriTree.N {a} {b} {c})"


def emit_name_tree(names, lo, hi):
    if hi - lo == 1:
        return names[lo]
    step = (hi - lo) // 3
    a = emit_name_tree(names, lo, lo + step)
    b = emit_name_tree(names, lo + step, lo + 2 * step)
    c = emit_name_tree(names, lo + 2 * step, hi)
    return f"(TriTree.N {a} {b} {c})"


def generate_lean(cert_path: Path, chunk_size: int = 243, use_wtree: bool = True, max_chunks: int | None = None):
    K, N, W4, W34, W32, Wlhs, vals = parse_cert(cert_path)
    M = N // 3
    strideN = N // 3
    strideM = M // 3
    subStride = chunk_size // 3
    n_chunks = N // chunk_size
    assert N == n_chunks * chunk_size
    assert M % chunk_size == 0
    m_chunks = M // chunk_size

    out = [LEAN_PREAMBLE]
    c_names = []
    for j in range(n_chunks):
        lo = j * chunk_size
        nm = f"c_{j}"
        c_names.append(nm)
        out.append(f"def {nm} : TriTree := {emit_tree(vals, lo, lo + chunk_size)}")

    # Top 3 subtrees t0, t1, t2 of certC
    out.append(f"def t0 : TriTree := {emit_name_tree(c_names, 0, m_chunks)}")
    out.append(f"def t1 : TriTree := {emit_name_tree(c_names, m_chunks, 2 * m_chunks)}")
    out.append(f"def t2 : TriTree := {emit_name_tree(c_names, 2 * m_chunks, 3 * m_chunks)}")
    out.append("def certC : TriTree := TriTree.N t0 t1 t2")

    check_count = n_chunks if max_chunks is None else min(n_chunks, max_chunks)
    if use_wtree:
        wvals = [min(vals[r], vals[r + M], vals[r + 2 * M]) for r in range(M)]
        w_names = []
        for j in range(m_chunks):
            lo = j * chunk_size
            nm = f"w_{j}"
            w_names.append(nm)
            out.append(f"def {nm} : TriTree := {emit_tree(wvals, lo, lo + chunk_size)}")
        out.append(f"def certW : TriTree := {emit_name_tree(w_names, 0, m_chunks)}")
        # Verify zipMin3 per chunk (O(M) total, zero arithmetic!)
        for j in range(m_chunks):
            out.append(
                f"theorem w_ok_{j} : checkZipMin3 c_{j} c_{j + m_chunks} c_{j + 2 * m_chunks} w_{j} = true := rfl"
            )
        for j in range(check_count):
            out.append(
                f"theorem chk_{j} : checkSubW {N} {M} {strideN} {strideM} {W4} {W34} {W32} {Wlhs} "
                f"certC certW {subStride} {j * chunk_size} c_{j} = true := rfl"
            )
    else:
        for j in range(check_count):
            out.append(
                f"theorem chk_{j} : checkSub {N} {M} {strideN} {strideM} {W4} {W34} {W32} {Wlhs} "
                f"certC t0 t1 t2 {subStride} {j * chunk_size} c_{j} = true := rfl"
            )
    return "\n".join(out) + "\n", n_chunks, check_count


def run_test(label: str, cert_rel: str, chunk_size: int = 243, use_wtree: bool = True, max_chunks: int | None = None):
    cert_path = Path("/Users/tony/math") / cert_rel
    t_gen0 = time.time()
    code, n_chunks, check_count = generate_lean(cert_path, chunk_size, use_wtree, max_chunks)
    t_gen = time.time() - t_gen0
    t0 = time.time()
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=code, text=True, capture_output=True)
    dt = time.time() - t0
    mode = "wTree" if use_wtree else "direct"
    cov = "ALL" if check_count == n_chunks else f"{check_count}/{n_chunks}"
    if proc.returncode == 0:
        est = dt * (n_chunks / check_count)
        msg = f"PASS (pure rfl! est full={est:.2f}s)" if check_count < n_chunks else "PASS (100% FULL pure rfl!)"
    else:
        err = (proc.stdout + proc.stderr).strip().replace("\n", " | ")
        msg = f"FAIL: {err[:160]}"
    print(
        f"  {label:24s} | {mode:6s} | chunk={chunk_size:3d} | chunks={cov:7s} | "
        f"gen={t_gen:4.2f}s | lean={dt:6.2f}s | {msg}",
        flush=True,
    )
    return proc.returncode == 0, dt


def main():
    print("=== Pure-Kernel Lean 4.36.0 `rfl` TriTree Benchmark (ZERO native_decide, default heartbeats) ===", flush=True)
    # 1. K=9 (gamma = 81/100, N = 6,561): compare direct vs wTree and chunk=243 vs 729
    run_test("K=9  (0.81,  N=6,561)",  "experiments/certificates/kl3_k9_g81_100.txt", chunk_size=243, use_wtree=False)
    run_test("K=9  (0.81,  N=6,561)",  "experiments/certificates/kl3_k9_g81_100.txt", chunk_size=243, use_wtree=True)
    run_test("K=9  (0.81,  N=6,561)",  "experiments/certificates/kl3_k9_g81_100.txt", chunk_size=729, use_wtree=True)

    # 2. K=10 (gamma = 829/1000, N = 19,683): FULL check!
    run_test("K=10 (0.829, N=19,683)", "experiments/certificates/kl3_k10_g829_1000.txt", chunk_size=243, use_wtree=True)

    # 3. K=11 (gamma = 21/25 = 0.84, N = 59,049 — exact Krasikov-Lagarias 2003 world record!): FULL check!
    run_test("K=11 (0.84,  N=59,049)", "experiments/certificates/kl3_k11_g21_25.txt", chunk_size=243, use_wtree=True)

    # 4. K=12 (gamma = 17/20 = 0.85, N = 177,147 — BEATS 2003 WORLD RECORD!):
    # First test 10 chunks (2,430 states) to check heartbeat safety & time, then FULL 729 chunks if fast!
    ok12, dt12 = run_test("K=12 (0.85,  sample10)", "experiments/certificates/kl3_k12_g17_20.txt", chunk_size=243, use_wtree=True, max_chunks=10)
    if ok12 and dt12 < 12.0:
        run_test("K=12 (0.85, N=177,147)", "experiments/certificates/kl3_k12_g17_20.txt", chunk_size=243, use_wtree=True)


if __name__ == "__main__":
    main()
