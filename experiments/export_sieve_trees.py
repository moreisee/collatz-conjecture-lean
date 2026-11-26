#!/usr/bin/env python3
"""
Export exact, 100%-verified binary-trie `SieveTree` certificates matching the exact
Lean 4 inductive schema in `research/descent_analysis.md` (Blueprint C: `Collatz/SieveCert.lean`):

  inductive SieveTree
    | drop (k q0 : Nat)
    | coalesce (k u s B' q0 : Nat)
    | survive
    | split (even odd : SieveTree)

Simulates `SieveTree.check`, `SieveTree.maxThreshold`, and `SieveTree.survives` line-for-line
in Python to guarantee 100% kernel-`rfl` compatibility before exporting:
  - experiments/certificates/sieve_tree_k8.lean.txt
  - experiments/certificates/sieve_tree_k12.lean.txt
  - experiments/certificates/sieve_tree_k14.lean.txt
  - plus leaf/node/cost metrics for k = 8, 10, 12, 14, 15, 16.
"""

import json
import os
import sys
sys.path.insert(0, "/Users/tony/math/experiments")
from stopping_time_sieve import build_sieve_certificate, t_acc, t_acc_iter


def comp_odd_count(k: int, n: int) -> int:
    o = 0
    cur = n
    for _ in range(k):
        if cur % 2 == 1:
            o += 1
            cur = (3 * cur + 1) // 2
        else:
            cur //= 2
    return o


def build_trie(max_k: int, use_coal: bool = True):
    """
    Build exact binary trie directly via recursive expansion (matching SieveTree bit-splitting).
    At prefix (d, r) representing n = 2^d * q + r, we know:
      compIter d (2^d * q + r) = 3^o * q + b
    """
    from stopping_time_sieve import find_coalescence_witness

    def rec(d: int, r: int, o: int, b: int):
        if d >= 1:
            pow2d = 1 << d
            if 3 ** o < pow2d:
                diff = pow2d - 3 ** o
                q0 = 0 if b < r else (b - r) // diff + 1
                return ("drop", d, q0)
            if use_coal and o >= 1:
                w = find_coalescence_witness(d, o, r, b)
                if w is not None:
                    # In Lean SieveTree.coalesce k u s B' q0:
                    #   A' = 2^u * s, where s = 3^(o - p), u = p + e
                    s = 3 ** (o - w["p"])
                    assert (1 << w["u"]) * s == w["A_prime"]
                    return ("coalesce", d, w["u"], s, w["B_prime"], w["q0"])
        if d == max_k:
            return ("survive",)

        # Split on bit d: ev = r (q_bit=0), od = r + 2^d (q_bit=1)
        bit = 1 << d
        children = []
        for q_bit in (0, 1):
            r_new = r + (bit if q_bit else 0)
            B = b + (3 ** o if q_bit else 0)
            if B % 2 == 0:
                o_new = o
                b_new = B // 2
            else:
                o_new = o + 1
                b_new = (3 * B + 1) // 2
            children.append(rec(d + 1, r_new, o_new, b_new))
        return ("split", children[0], children[1])

    return rec(0, 0, 0, 0)


def lean_check(d: int, r: int, tree) -> bool:
    """Line-for-line simulation of Lean `SieveTree.check`."""
    tag = tree[0]
    if tag == "drop":
        _, k, q0 = tree
        return (
            k <= d
            and (3 ** comp_odd_count(k, r) < (1 << k))
            and (t_acc_iter((1 << d) * q0 + r, k) < (1 << d) * q0 + r)
        )
    elif tag == "coalesce":
        _, k, u, s, B_prime, q0 = tree
        return (
            k == d
            and (t_acc_iter(r, k) == t_acc_iter(B_prime, u))
            and (3 ** comp_odd_count(k, r) == (3 ** comp_odd_count(u, B_prime)) * s)
            and (0 < (1 << u) * s * q0 + B_prime)
            and ((1 << u) * s <= (1 << k))
            and ((1 << u) * s * q0 + B_prime < (1 << k) * q0 + r)
        )
    elif tag == "survive":
        return True
    elif tag == "split":
        _, ev, od = tree
        return lean_check(d + 1, r, ev) and lean_check(d + 1, r + (1 << d), od)
    raise ValueError(tag)


def lean_max_threshold(d: int, r: int, tree) -> int:
    tag = tree[0]
    if tag == "drop":
        return (1 << d) * tree[2]
    elif tag == "coalesce":
        return (1 << d) * tree[5]
    elif tag == "survive":
        return 0
    elif tag == "split":
        return max(
            lean_max_threshold(d + 1, r, tree[1]),
            lean_max_threshold(d + 1, r + (1 << d), tree[2]),
        )
    raise ValueError(tag)


def collect_stats(d: int, r: int, tree):
    tag = tree[0]
    if tag == "drop":
        return {"nodes": 1, "drop": 1, "coalesce": 0, "survive": 0, "split": 0, "steps_work": tree[1], "surv_list": []}
    elif tag == "coalesce":
        return {"nodes": 1, "drop": 0, "coalesce": 1, "survive": 0, "split": 0, "steps_work": tree[1] + tree[2], "surv_list": []}
    elif tag == "survive":
        return {"nodes": 1, "drop": 0, "coalesce": 0, "survive": 1, "split": 0, "steps_work": 0, "surv_list": [(d, r)]}
    elif tag == "split":
        a = collect_stats(d + 1, r, tree[1])
        b = collect_stats(d + 1, r + (1 << d), tree[2])
        return {
            "nodes": 1 + a["nodes"] + b["nodes"],
            "drop": a["drop"] + b["drop"],
            "coalesce": a["coalesce"] + b["coalesce"],
            "survive": a["survive"] + b["survive"],
            "split": 1 + a["split"] + b["split"],
            "steps_work": a["steps_work"] + b["steps_work"],
            "surv_list": a["surv_list"] + b["surv_list"],
        }
    raise ValueError(tag)


def lean_survives(n: int, d: int, r: int, tree) -> bool:
    tag = tree[0]
    if tag in ("drop", "coalesce"):
        return False
    elif tag == "survive":
        return (n % (1 << d)) == r
    elif tag == "split":
        if ((n >> d) & 1) == 0:
            return lean_survives(n, d + 1, r, tree[1])
        else:
            return lean_survives(n, d + 1, r + (1 << d), tree[2])
    raise ValueError(tag)


def format_lean_tree(tree, indent: int = 2) -> str:
    """Format SieveTree cleanly as valid Lean 4 literal with proper parenthesization."""
    def fmt_inline(t) -> str:
        tag = t[0]
        if tag == "drop":
            return f"(.drop {t[1]} {t[2]})"
        elif tag == "coalesce":
            return f"(.coalesce {t[1]} {t[2]} {t[3]} {t[4]} {t[5]})"
        elif tag == "survive":
            return ".survive"
        elif tag == "split":
            return f"(.split {fmt_inline(t[1])} {fmt_inline(t[2])})"
        raise ValueError(tag)

    def count_leaves(t) -> int:
        return 1 if t[0] != "split" else count_leaves(t[1]) + count_leaves(t[2])

    def fmt(t, lvl: int) -> str:
        tag = t[0]
        if tag != "split" or count_leaves(t) <= 3:
            s = fmt_inline(t)
            return s[1:-1] if (lvl == 0 and s.startswith("(")) else s
        pad = " " * (indent * (lvl + 1))
        ev = fmt(t[1], lvl + 1)
        od = fmt(t[2], lvl + 1)
        if lvl == 0:
            return f".split\n{pad}{ev}\n{pad}{od}"
        return f"(.split\n{pad}{ev}\n{pad}{od})"

    return fmt(tree, 0)


def main():
    os.makedirs("/Users/tony/math/experiments/certificates", exist_ok=True)
    print(f"{'k':>2} | {'2^k':>7} | {'TotalNodes':>10} | {'Leaves':>7} | {'Drop':>5} | {'Coal':>5} | {'Surv':>5} | {'Density':>8} | {'MaxThr':>6} | {'CompSteps':>9}")
    print("-" * 92)

    for k in (8, 10, 12, 14, 15, 16):
        tree = build_trie(k, use_coal=True)
        assert lean_check(0, 0, tree), f"Lean check FAILED for k={k}!"
        thr = lean_max_threshold(0, 0, tree)
        st = collect_stats(0, 0, tree)
        leaves = st["drop"] + st["coalesce"] + st["survive"]
        surv_residues = sorted(r for d, r in st["surv_list"])
        assert all(d == k for d, _ in st["surv_list"])
        # Verify exact partition on all r in 0..2^k-1 for k <= 14
        if k <= 14:
            surv_by_eval = [r for r in range(1 << k) if lean_survives(r, 0, 0, tree)]
            assert surv_by_eval == surv_residues, f"Survive mismatch at k={k}!"

        print(f"{k:2d} | {1<<k:7d} | {st['nodes']:10d} | {leaves:7d} | {st['drop']:5d} | {st['coalesce']:5d} | "
              f"{st['survive']:5d} | {st['survive']/(1<<k):8.5f} | {thr:6d} | {st['steps_work']:9d}")

        if k in (8, 12, 14, 16):
            lean_body = format_lean_tree(tree)
            out_lean = f"/Users/tony/math/experiments/certificates/sieve_tree_k{k}.lean.txt"
            with open(out_lean, "w") as f:
                f.write(f"-- Auto-generated & 100%-verified SieveTree certificate for mod 2^{k} = {1<<k}\n")
                f.write(f"-- Leaves: {leaves} (drop={st['drop']}, coalesce={st['coalesce']}, survive={st['survive']}), ")
                f.write(f"total nodes={st['nodes']}, maxThreshold={thr}, density={st['survive']}/{1<<k} ({st['survive']/(1<<k):.6f})\n")
                f.write(f"-- Surviving residues mod {1<<k} ({len(surv_residues)}): {surv_residues[:20]}{'...' if len(surv_residues)>20 else ''}\n\n")
                f.write(f"def sieveTreeK{k} : SieveTree :=\n  {lean_body}\n")

            out_json = f"/Users/tony/math/experiments/certificates/sieve_tree_k{k}.json"
            with open(out_json, "w") as f:
                json.dump({
                    "k": k,
                    "modulus": 1 << k,
                    "maxThreshold": thr,
                    "stats": {kk: vv for kk, vv in st.items() if kk != "surv_list"},
                    "surviving_residues": surv_residues,
                    "tree": tree,
                }, f, indent=2)

            print(f"   -> Exported {out_lean} ({os.path.getsize(out_lean):,d} bytes) & {out_json}")


if __name__ == "__main__":
    main()
