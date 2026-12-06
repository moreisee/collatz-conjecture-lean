module

public import Collatz.KrasikovLagariasDifferenceInequalitiesAndPiOneLowerBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive-Depth Biorthogonal `π*`-AMR Krasikov–Lagarias `KLMinTree` Engine

This module provides a reusable, zero-`wt`-tree, adaptive-depth discrete-Mellin certificate engine
over LSB-first `3`-adic cylinder trees (`KLMinTree`) with exact algebraic `r % 3 = 1` elimination:

1. **§1 Adaptive `KLMinTree` with Cached Subtree Minima and `l3` Leaf-Triple Compression**:
   - `KLMinTree` (`l v`, `l3 m v0 v1 v2`, `n m t0 t1 t2`) stores subtree minima directly at every
     internal node and compresses full bottom triples into a single `l3` constructor.
   - `KLMinTree.treeOk cmx dMax t` certifies in one pass that all leaves satisfy `1 ≤ v ≤ cmx`,
     all cached minima lower-bound their subtrees, and the tree depth is `≤ dMax`.
   - `KLMinTree.lookupMin d t r` reads only the bottom `d` base-`3` digits of `r` with **zero
     modulo `3^d` arithmetic** (`KLMinTree.lookupMin_mod`), and satisfies `lookupMin d t r ≤ t.eval r`.
2. **§2 Exact Algebraic `r % 3 = 1` Elimination (`t0` & `t2` Only)**:
   - For every `i ≡ 1 (mod 3)`, `(4 * i + 2) ≡ 0 (mod 3)` has no `w34`/`w32` term, so defining
     `klMinWeight t0 t2 wl w4 i := (w4 * t0.eval ((4 * i + 2) / 3) - 1) / wl` eliminates the entire
     `1 mod 3` subtree from both tree storage and leaf checking while strictly preserving or
     increasing slack on all `0 mod 3` and `2 mod 3` leaves.
   - `klMinCheckSub0` / `klMinCheckSub2` verify `t0` and `t2` via `Nat.ble` with composable
     `_node` rules for modular sharded verification.
3. **§3 Function-Based Discrete-Mellin Bridge**:
   - `piOne_pow_lower_bound_of_fn` lifts any verified weight function `c : ℕ → ℕ` at virtual level
     `P.k` (reusing `two_step_weighted_diff_ineq`) to `∀ X ≥ 1, X ^ P.a ≤ C * (piOne X) ^ P.b`.
   - `piOne_pow_lower_bound_of_minTree_elim` and `piOne_rpow_lower_bound_of_minTree_elim` connect
     sharded `KLMinTree` certificates directly to unconditional `ℕ` and `Real.rpow` bounds on `piOne`.
-/

@[expose] public section

/-!
## 1. Adaptive `KLMinTree` Representation, `treeOk`, and `lookupMin` Soundness
-/

/-- Adaptive-depth LSB-first `3`-adic Krasikov–Lagarias tree with cached subtree minima and
leaf-triple compression (`l3`). -/
inductive KLMinTree where
  | l (v : ℕ)
  | l3 (m v0 v1 v2 : ℕ)
  | n (m : ℕ) (t0 t1 t2 : KLMinTree)

/-- Cached subtree minimum at the root of a `KLMinTree`. -/
def KLMinTree.minVal : KLMinTree → ℕ
  | .l v => v
  | .l3 m _ _ _ => m
  | .n m _ _ _ => m

/-- LSB-first `3`-adic cylinder evaluation of a `KLMinTree`. -/
def KLMinTree.eval : KLMinTree → ℕ → ℕ
  | .l v, _ => v
  | .l3 _ v0 v1 v2, r =>
      match r % 3 with
      | 0 => v0
      | 1 => v1
      | _ => v2
  | .n _ t0 t1 t2, r =>
      match r % 3 with
      | 0 => t0.eval (r / 3)
      | 1 => t1.eval (r / 3)
      | _ => t2.eval (r / 3)

/-- Single-pass boolean verifier certifying `1 ≤ eval ≤ cmx`, valid cached subtree minima,
and maximum tree depth `≤ dMax`. -/
def KLMinTree.treeOk (cmx : ℕ) : ℕ → KLMinTree → Bool
  | _, .l v => Nat.ble 1 v && Nat.ble v cmx
  | _ + 1, .l3 m v0 v1 v2 =>
      Nat.ble 1 m && Nat.ble m v0 && Nat.ble m v1 && Nat.ble m v2 &&
      Nat.ble v0 cmx && Nat.ble v1 cmx && Nat.ble v2 cmx
  | 0, .l3 _ _ _ _ => false
  | d + 1, .n m t0 t1 t2 =>
      Nat.ble m t0.minVal && Nat.ble m t1.minVal && Nat.ble m t2.minVal &&
      t0.treeOk cmx d && t1.treeOk cmx d && t2.treeOk cmx d
  | 0, .n _ _ _ _ => false

/-- Compositional node rule for `KLMinTree.treeOk`. -/
theorem KLMinTree.treeOk_node {cmx d m : ℕ} {t0 t1 t2 : KLMinTree}
    (h0 : Nat.ble m t0.minVal = true) (h1 : Nat.ble m t1.minVal = true) (h2 : Nat.ble m t2.minVal = true)
    (ho0 : t0.treeOk cmx d = true) (ho1 : t1.treeOk cmx d = true) (ho2 : t2.treeOk cmx d = true) :
    (KLMinTree.n m t0 t1 t2).treeOk cmx (d + 1) = true := by
  simp [KLMinTree.treeOk, h0, h1, h2, ho0, ho1, ho2]

/-- Depth-bounded LSB-first minimum lookup (`0` modulo `3^d` arithmetic needed). -/
def KLMinTree.lookupMin : ℕ → KLMinTree → ℕ → ℕ
  | _, .l v, _ => v
  | 0, .l3 m _ _ _, _ => m
  | _ + 1, .l3 _ v0 v1 v2, r =>
      match r % 3 with
      | 0 => v0
      | 1 => v1
      | _ => v2
  | 0, .n m _ _ _, _ => m
  | d + 1, .n _ t0 t1 t2, r =>
      match r % 3 with
      | 0 => lookupMin d t0 (r / 3)
      | 1 => lookupMin d t1 (r / 3)
      | _ => lookupMin d t2 (r / 3)

section KLMinTreeLemmas

private theorem nat_le_of_ble {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem nat_div_mod_pow3 (r d : ℕ) : (r % 3 ^ (d + 1)) / 3 = (r / 3) % 3 ^ d := by
  have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ']
  rw [hpow]
  have h1 := Nat.mod_add_div r (3 * 3 ^ d)
  have h2 := Nat.mod_add_div (r / 3) (3 ^ d)
  have h3 := Nat.mod_add_div r 3
  have hdiv_eq : r / (3 * 3 ^ d) = (r / 3) / 3 ^ d := (Nat.div_div_eq_div_mul r 3 (3 ^ d)).symm
  have hq : r % (3 * 3 ^ d) = r % 3 + 3 * ((r / 3) % 3 ^ d) := by
    rw [hdiv_eq] at h1
    have hmul : 3 * 3 ^ d * (r / 3 / 3 ^ d) = 3 * (3 ^ d * (r / 3 / 3 ^ d)) := by ring
    omega
  rw [hq]
  have hr3 : r % 3 < 3 := Nat.mod_lt r (by decide)
  omega

private theorem nat_mod_pow3_mod3 (r d : ℕ) : (r % 3 ^ (d + 1)) % 3 = r % 3 := by
  have hd : 3 ∣ 3 ^ (d + 1) := ⟨3 ^ d, by rw [pow_succ']⟩
  exact Nat.mod_mod_of_dvd r hd

/-- Every cached subtree minimum lower-bounds all cylinder evaluations inside the subtree. -/
theorem KLMinTree.minVal_le_eval {cmx d : ℕ} {t : KLMinTree} (hok : t.treeOk cmx d = true) :
    ∀ r : ℕ, t.minVal ≤ t.eval r := by
  induction d generalizing t with
  | zero =>
      cases t with
      | l v => intro _; exact le_rfl
      | l3 _ _ _ _ => simp [KLMinTree.treeOk] at hok
      | n _ _ _ _ => simp [KLMinTree.treeOk] at hok
  | succ d ih =>
      cases t with
      | l v => intro _; exact le_rfl
      | l3 m v0 v1 v2 =>
          simp only [KLMinTree.treeOk, Bool.and_eq_true] at hok
          intro r
          dsimp only [KLMinTree.minVal, KLMinTree.eval]
          have h0 : m ≤ v0 := nat_le_of_ble hok.1.1.1.1.1.2
          have h1 : m ≤ v1 := nat_le_of_ble hok.1.1.1.1.2
          have h2 : m ≤ v2 := nat_le_of_ble hok.1.1.1.2
          have hm : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
          rcases hm with h | h | h <;> simp only [h]
          · exact h0
          · exact h1
          · exact h2
      | n m t0 t1 t2 =>
          simp only [KLMinTree.treeOk, Bool.and_eq_true] at hok
          intro r
          dsimp only [KLMinTree.minVal, KLMinTree.eval]
          have hm0 : m ≤ t0.minVal := nat_le_of_ble hok.1.1.1.1.1
          have hm1 : m ≤ t1.minVal := nat_le_of_ble hok.1.1.1.1.2
          have hm2 : m ≤ t2.minVal := nat_le_of_ble hok.1.1.1.2
          have hm : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
          rcases hm with h | h | h <;> simp only [h]
          · exact le_trans hm0 (ih hok.1.1.2 (r / 3))
          · exact le_trans hm1 (ih hok.1.2 (r / 3))
          · exact le_trans hm2 (ih hok.2 (r / 3))

/-- Every evaluation of a `treeOk` tree lies in `[1, cmx]`. -/
theorem KLMinTree.eval_bounds {cmx d : ℕ} {t : KLMinTree} (hok : t.treeOk cmx d = true) :
    ∀ r : ℕ, 1 ≤ t.eval r ∧ t.eval r ≤ cmx := by
  induction d generalizing t with
  | zero =>
      cases t with
      | l v =>
          simp only [KLMinTree.treeOk, Bool.and_eq_true] at hok
          intro _; exact ⟨nat_le_of_ble hok.1, nat_le_of_ble hok.2⟩
      | l3 _ _ _ _ => simp [KLMinTree.treeOk] at hok
      | n _ _ _ _ => simp [KLMinTree.treeOk] at hok
  | succ d ih =>
      cases t with
      | l v =>
          simp only [KLMinTree.treeOk, Bool.and_eq_true] at hok
          intro _; exact ⟨nat_le_of_ble hok.1, nat_le_of_ble hok.2⟩
      | l3 m v0 v1 v2 =>
          simp only [KLMinTree.treeOk, Bool.and_eq_true] at hok
          have h1m : 1 ≤ m := nat_le_of_ble hok.1.1.1.1.1.1
          have hm0 : m ≤ v0 := nat_le_of_ble hok.1.1.1.1.1.2
          have hm1 : m ≤ v1 := nat_le_of_ble hok.1.1.1.1.2
          have hm2 : m ≤ v2 := nat_le_of_ble hok.1.1.1.2
          have hc0 : v0 ≤ cmx := nat_le_of_ble hok.1.1.2
          have hc1 : v1 ≤ cmx := nat_le_of_ble hok.1.2
          have hc2 : v2 ≤ cmx := nat_le_of_ble hok.2
          intro r; dsimp only [KLMinTree.eval]
          have hm : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
          rcases hm with h | h | h <;> simp only [h]
          · exact ⟨le_trans h1m hm0, hc0⟩
          · exact ⟨le_trans h1m hm1, hc1⟩
          · exact ⟨le_trans h1m hm2, hc2⟩
      | n m t0 t1 t2 =>
          simp only [KLMinTree.treeOk, Bool.and_eq_true] at hok
          intro r; dsimp only [KLMinTree.eval]
          have hm : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
          rcases hm with h | h | h <;> simp only [h]
          · exact ih hok.1.1.2 (r / 3)
          · exact ih hok.1.2 (r / 3)
          · exact ih hok.2 (r / 3)

/-- `lookupMin d t r` depends only on `r % 3 ^ d`. -/
theorem KLMinTree.lookupMin_mod (d : ℕ) (t : KLMinTree) (r : ℕ) :
    t.lookupMin d (r % 3 ^ d) = t.lookupMin d r := by
  induction d generalizing t r with
  | zero => cases t <;> rfl
  | succ d ih =>
      cases t with
      | l v => rfl
      | l3 m v0 v1 v2 =>
          dsimp only [KLMinTree.lookupMin]
          rw [nat_mod_pow3_mod3]
      | n m t0 t1 t2 =>
          dsimp only [KLMinTree.lookupMin]
          rw [nat_mod_pow3_mod3, nat_div_mod_pow3]
          have hm : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
          rcases hm with h | h | h <;> simp only [h]
          · exact ih t0 (r / 3)
          · exact ih t1 (r / 3)
          · exact ih t2 (r / 3)

/-- `lookupMin d t` is invariant under congruence `mod 3 ^ d`. -/
theorem KLMinTree.lookupMin_of_mod_eq {d r₁ r₂ : ℕ} (t : KLMinTree)
    (h : r₁ % 3 ^ d = r₂ % 3 ^ d) : t.lookupMin d r₁ = t.lookupMin d r₂ := by
  rw [← KLMinTree.lookupMin_mod d t r₁, h, KLMinTree.lookupMin_mod d t r₂]

/-- `lookupMin d t r` always lower-bounds `t.eval r` when `t` is `treeOk`. -/
theorem KLMinTree.lookupMin_le_eval {cmx dMax : ℕ} {t : KLMinTree} (hok : t.treeOk cmx dMax = true) :
    ∀ d r : ℕ, t.lookupMin d r ≤ t.eval r := by
  intro d
  induction d generalizing dMax t with
  | zero =>
      intro r
      cases t with
      | l v => exact le_rfl
      | l3 m v0 v1 v2 => exact KLMinTree.minVal_le_eval hok r
      | n m t0 t1 t2 => exact KLMinTree.minVal_le_eval hok r
  | succ d ih =>
      intro r
      cases t with
      | l v => exact le_rfl
      | l3 m v0 v1 v2 => exact le_rfl
      | n m t0 t1 t2 =>
          cases dMax with
          | zero => simp [KLMinTree.treeOk] at hok
          | succ dMax' =>
              simp only [KLMinTree.treeOk, Bool.and_eq_true] at hok
              dsimp only [KLMinTree.lookupMin, KLMinTree.eval]
              have hm : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
              rcases hm with h | h | h <;> simp only [h]
              · exact ih hok.1.1.2 (r / 3)
              · exact ih hok.1.2 (r / 3)
              · exact ih hok.2 (r / 3)

/-- Every `treeOk cmx dMax` tree depends only on the bottom `dMax` base-`3` digits of `r`. -/
theorem KLMinTree.eval_mod_of_treeOk {cmx dMax : ℕ} {t : KLMinTree} (hok : t.treeOk cmx dMax = true) :
    ∀ r : ℕ, t.eval (r % 3 ^ dMax) = t.eval r := by
  induction dMax generalizing t with
  | zero =>
      cases t with
      | l v => intro _; rfl
      | l3 _ _ _ _ => simp [KLMinTree.treeOk] at hok
      | n _ _ _ _ => simp [KLMinTree.treeOk] at hok
  | succ dMax ih =>
      cases t with
      | l v => intro _; rfl
      | l3 m v0 v1 v2 =>
          intro r; dsimp only [KLMinTree.eval]; rw [nat_mod_pow3_mod3]
      | n m t0 t1 t2 =>
          simp only [KLMinTree.treeOk, Bool.and_eq_true] at hok
          intro r; dsimp only [KLMinTree.eval]
          rw [nat_mod_pow3_mod3, nat_div_mod_pow3]
          have hm : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
          rcases hm with h | h | h <;> simp only [h]
          · exact ih hok.1.1.2 (r / 3)
          · exact ih hok.1.2 (r / 3)
          · exact ih hok.2 (r / 3)

end KLMinTreeLemmas

/-!
## 2. Exact Algebraic `r % 3 = 1` Elimination & Sharded Leaf Verifiers
-/

/-- Virtual weight function `c : ℕ → ℕ` induced by `(t0, t2)` with exact algebraic `i % 3 = 1`
elimination (`c i = ⌊(w4 * t0.eval ((4*i + 2)/3) - 1) / wl⌋`). -/
def klMinWeight (t0 t2 : KLMinTree) (wl w4 : ℕ) (i : ℕ) : ℕ :=
  match i % 3 with
  | 0 => t0.eval (i / 3)
  | 2 => t2.eval (i / 3)
  | _ => (w4 * t0.eval ((4 * i + 2) / 3) - 1) / wl

/-- Depth-bounded minimum lookup into `klMinWeight t0 t2 wl w4` using only `(t0, t2)`. -/
def klMinLookupElim (t0 t2 : KLMinTree) (wl w4 : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, r =>
      match r % 3 with
      | 0 => t0.lookupMin d (r / 3)
      | 2 => t2.lookupMin d (r / 3)
      | _ => (w4 * t0.lookupMin d ((4 * r + 2) / 3) - 1) / wl

/-- Leaf inequality check for a cylinder `(d, q)` inside `t0` (`r = 3 * q`, `r % 3 = 0`). -/
def klMinCheckLeaf0 (t0 t2 : KLMinTree) (wl w4 w34 : ℕ) (d q v : ℕ) : Bool :=
  let q4 := 4 * q
  Nat.ble (wl * v + 1)
    (w4 * t2.lookupMin d q4 + w34 * klMinLookupElim t0 t2 wl w4 d q4)

/-- Subtree verifier for `t0` (`r % 3 = 0`). -/
def klMinCheckSub0 (t0 t2 : KLMinTree) (wl w4 w34 : ℕ) : ℕ → ℕ → ℕ → KLMinTree → Bool
  | d, _, q, .l v => klMinCheckLeaf0 t0 t2 wl w4 w34 d q v
  | d, p3, q, .l3 _ v0 v1 v2 =>
      klMinCheckLeaf0 t0 t2 wl w4 w34 (d + 1) q v0 &&
      klMinCheckLeaf0 t0 t2 wl w4 w34 (d + 1) (q + p3) v1 &&
      klMinCheckLeaf0 t0 t2 wl w4 w34 (d + 1) (q + 2 * p3) v2
  | d, p3, q, .n _ c0 c1 c2 =>
      let p3' := 3 * p3
      klMinCheckSub0 t0 t2 wl w4 w34 (d + 1) p3' q c0 &&
      klMinCheckSub0 t0 t2 wl w4 w34 (d + 1) p3' (q + p3) c1 &&
      klMinCheckSub0 t0 t2 wl w4 w34 (d + 1) p3' (q + 2 * p3) c2

/-- Compositional node rule for `klMinCheckSub0`. -/
theorem klMinCheckSub0_node {t0 t2 : KLMinTree} {wl w4 w34 d p3 q m : ℕ} {c0 c1 c2 : KLMinTree}
    (h0 : klMinCheckSub0 t0 t2 wl w4 w34 (d + 1) (3 * p3) q c0 = true)
    (h1 : klMinCheckSub0 t0 t2 wl w4 w34 (d + 1) (3 * p3) (q + p3) c1 = true)
    (h2 : klMinCheckSub0 t0 t2 wl w4 w34 (d + 1) (3 * p3) (q + 2 * p3) c2 = true) :
    klMinCheckSub0 t0 t2 wl w4 w34 d p3 q (.n m c0 c1 c2) = true := by
  simp [klMinCheckSub0, h0, h1, h2]

/-- Leaf inequality check for a cylinder `(d, q)` inside `t2` (`r = 3 * q + 2`, `r % 3 = 2`). -/
def klMinCheckLeaf2 (t0 t2 : KLMinTree) (wl w4 w32 : ℕ) (d q v : ℕ) : Bool :=
  Nat.ble (wl * v + 1)
    (w4 * ((w4 * t0.lookupMin d (16 * q + 14) - 1) / wl) +
      w32 * klMinLookupElim t0 t2 wl w4 d (2 * q + 1))

/-- Subtree verifier for `t2` (`r % 3 = 2`). -/
def klMinCheckSub2 (t0 t2 : KLMinTree) (wl w4 w32 : ℕ) : ℕ → ℕ → ℕ → KLMinTree → Bool
  | d, _, q, .l v => klMinCheckLeaf2 t0 t2 wl w4 w32 d q v
  | d, p3, q, .l3 _ v0 v1 v2 =>
      klMinCheckLeaf2 t0 t2 wl w4 w32 (d + 1) q v0 &&
      klMinCheckLeaf2 t0 t2 wl w4 w32 (d + 1) (q + p3) v1 &&
      klMinCheckLeaf2 t0 t2 wl w4 w32 (d + 1) (q + 2 * p3) v2
  | d, p3, q, .n _ c0 c1 c2 =>
      let p3' := 3 * p3
      klMinCheckSub2 t0 t2 wl w4 w32 (d + 1) p3' q c0 &&
      klMinCheckSub2 t0 t2 wl w4 w32 (d + 1) p3' (q + p3) c1 &&
      klMinCheckSub2 t0 t2 wl w4 w32 (d + 1) p3' (q + 2 * p3) c2

/-- Compositional node rule for `klMinCheckSub2`. -/
theorem klMinCheckSub2_node {t0 t2 : KLMinTree} {wl w4 w32 d p3 q m : ℕ} {c0 c1 c2 : KLMinTree}
    (h0 : klMinCheckSub2 t0 t2 wl w4 w32 (d + 1) (3 * p3) q c0 = true)
    (h1 : klMinCheckSub2 t0 t2 wl w4 w32 (d + 1) (3 * p3) (q + p3) c1 = true)
    (h2 : klMinCheckSub2 t0 t2 wl w4 w32 (d + 1) (3 * p3) (q + 2 * p3) c2 = true) :
    klMinCheckSub2 t0 t2 wl w4 w32 d p3 q (.n m c0 c1 c2) = true := by
  simp [klMinCheckSub2, h0, h1, h2]

section KLMinElimSoundness

private theorem nat_mod_eq_div3_mod {a b d : ℕ} (h : a % 3 ^ (d + 1) = b % 3 ^ (d + 1)) :
    (a / 3) % 3 ^ d = (b / 3) % 3 ^ d := by
  rw [← nat_div_mod_pow3 a d, ← nat_div_mod_pow3 b d, h]

private theorem nat_mod_eq_mod3 {a b d : ℕ} (h : a % 3 ^ (d + 1) = b % 3 ^ (d + 1)) :
    a % 3 = b % 3 := by
  rw [← nat_mod_pow3_mod3 a d, ← nat_mod_pow3_mod3 b d, h]

private theorem nat_mul_add_mod_eq {a b m c e : ℕ} (h : a % m = b % m) :
    (c * a + e) % m = (c * b + e) % m := by
  rw [Nat.add_mod, Nat.mul_mod, h, ← Nat.mul_mod, ← Nat.add_mod]

private theorem nat_div_sub1_mono {w4 wl v1 v2 : ℕ} (h : v1 ≤ v2) :
    (w4 * v1 - 1) / wl ≤ (w4 * v2 - 1) / wl :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left w4 h) 1)

private theorem nat_mod_succ_of_div_mod {m d q s : ℕ} (hq : q < 3 ^ d) (hm : m % 3 ^ d = q)
    (hs : (m / 3 ^ d) % 3 = s) :
    m % 3 ^ (d + 1) = q + s * 3 ^ d ∧ q + s * 3 ^ d < 3 ^ (d + 1) := by
  have hpow : 3 ^ (d + 1) = 3 ^ d * 3 := pow_succ 3 d
  have hs3 : s < 3 := by rw [← hs]; exact Nat.mod_lt _ (by decide)
  have hlt : q + s * 3 ^ d < 3 ^ (d + 1) := by rw [hpow]; nlinarith
  have h2 := Nat.mod_add_div m (3 ^ d)
  have h3 := Nat.mod_add_div (m / 3 ^ d) 3
  have hdiv_eq : m / 3 ^ (d + 1) = (m / 3 ^ d) / 3 := by
    rw [hpow]; exact (Nat.div_div_eq_div_mul m (3 ^ d) 3).symm
  have heq : m = (q + s * 3 ^ d) + 3 ^ (d + 1) * (m / 3 ^ (d + 1)) := by
    rw [hdiv_eq, hpow]
    have hstep : 3 ^ d * (m / 3 ^ d) = s * 3 ^ d + 3 ^ d * 3 * (m / 3 ^ d / 3) := by
      have : m / 3 ^ d = s + 3 * (m / 3 ^ d / 3) := by rw [← hs]; exact h3.symm
      calc 3 ^ d * (m / 3 ^ d) = 3 ^ d * (s + 3 * (m / 3 ^ d / 3)) := by nth_rw 1 [this]
        _ = s * 3 ^ d + 3 ^ d * 3 * (m / 3 ^ d / 3) := by ring
    omega
  refine ⟨?_, hlt⟩
  nth_rw 1 [heq]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem nat_div_pow3_succ (m d : ℕ) : m / 3 ^ (d + 1) = (m / 3 ^ d) / 3 := by
  rw [pow_succ]; exact (Nat.div_div_eq_div_mul m (3 ^ d) 3).symm

/-- Soundness of `klMinLookupElim`: any lookup at `(d, r)` lower-bounds `klMinWeight j`
for every `j ≡ r (mod 3 ^ d)`. -/
theorem klMinLookupElim_le_weight {cmx dMax wl w4 : ℕ} {t0 t2 : KLMinTree}
    (h0 : t0.treeOk cmx dMax = true) (h2 : t2.treeOk cmx dMax = true)
    {d r j : ℕ} (hmod : j % 3 ^ d = r % 3 ^ d) :
    klMinLookupElim t0 t2 wl w4 d r ≤ klMinWeight t0 t2 wl w4 j := by
  cases d with
  | zero => exact Nat.zero_le _
  | succ d' =>
      have hm3 : j % 3 = r % 3 := nat_mod_eq_mod3 hmod
      dsimp only [klMinLookupElim, klMinWeight]
      rw [hm3]
      have hcases : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases hcases with h | h | h <;> simp only [h]
      · have hd : (r / 3) % 3 ^ d' = (j / 3) % 3 ^ d' := (nat_mod_eq_div3_mod hmod).symm
        rw [KLMinTree.lookupMin_of_mod_eq t0 hd]
        exact KLMinTree.lookupMin_le_eval h0 d' (j / 3)
      · have h4 : (4 * r + 2) % 3 ^ (d' + 1) = (4 * j + 2) % 3 ^ (d' + 1) :=
          nat_mul_add_mod_eq hmod.symm
        have hd : ((4 * r + 2) / 3) % 3 ^ d' = ((4 * j + 2) / 3) % 3 ^ d' :=
          nat_mod_eq_div3_mod h4
        rw [KLMinTree.lookupMin_of_mod_eq t0 hd]
        exact nat_div_sub1_mono (KLMinTree.lookupMin_le_eval h0 d' ((4 * j + 2) / 3))
      · have hd : (r / 3) % 3 ^ d' = (j / 3) % 3 ^ d' := (nat_mod_eq_div3_mod hmod).symm
        rw [KLMinTree.lookupMin_of_mod_eq t2 hd]
        exact KLMinTree.lookupMin_le_eval h2 d' (j / 3)

private theorem klMinLookupElim_le_min3 {cmx dMax wl w4 d r idx : ℕ} {t0 t2 : KLMinTree}
    (h0 : t0.treeOk cmx dMax = true) (h2 : t2.treeOk cmx dMax = true)
    (hd : d ≤ dMax) (hmod : idx % 3 ^ d = r % 3 ^ d) :
    klMinLookupElim t0 t2 wl w4 d r ≤
      min3Val (3 ^ dMax) (klMinWeight t0 t2 wl w4) (idx % 3 ^ dMax) := by
  have hdvd : 3 ^ d ∣ 3 ^ dMax := Nat.pow_dvd_pow 3 hd
  have hbase : ∀ s : ℕ, (idx % 3 ^ dMax + s * 3 ^ dMax) % 3 ^ d = r % 3 ^ d := by
    intro s
    rcases hdvd with ⟨q, hq⟩
    have hmul : idx % 3 ^ dMax + s * 3 ^ dMax = idx % 3 ^ dMax + 3 ^ d * (s * q) := by
      rw [hq]; ring
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd idx ⟨q, hq⟩, hmod]
  unfold min3Val
  refine le_min ?_ (le_min ?_ ?_)
  · exact klMinLookupElim_le_weight h0 h2 (by simpa using hbase 0)
  · exact klMinLookupElim_le_weight h0 h2 (by simpa using hbase 1)
  · exact klMinLookupElim_le_weight h0 h2 (hbase 2)

private theorem klMinCheckLeaf0_sound {cmx dMax wl w4 w34 d q v m : ℕ} {t0 t2 : KLMinTree}
    (h0ok : t0.treeOk cmx dMax = true) (h2ok : t2.treeOk cmx dMax = true)
    (hd : d ≤ dMax) (hmod : m % 3 ^ d = q % 3 ^ d)
    (hchk : klMinCheckLeaf0 t0 t2 wl w4 w34 d q v = true) :
    wl * v + 1 ≤
      w4 * klMinWeight t0 t2 wl w4 (next4Idx (dMax + 2) (3 * m)) +
      w34 * min3Val (3 ^ dMax) (klMinWeight t0 t2 wl w4) (r1Idx (dMax + 2) (3 * m)) := by
  have hleaf : wl * v + 1 ≤ w4 * t2.lookupMin d (4 * q) + w34 * klMinLookupElim t0 t2 wl w4 d (4 * q) :=
    nat_le_of_ble hchk
  have h4_le : t2.lookupMin d (4 * q) ≤ klMinWeight t0 t2 wl w4 (next4Idx (dMax + 2) (3 * m)) := by
    unfold next4Idx
    have hK : dMax + 2 - 1 = dMax + 1 := by omega
    rw [hK]
    have hm3 : ((4 * (3 * m) + 2) % 3 ^ (dMax + 1)) % 3 = 2 := by
      rw [nat_mod_pow3_mod3]; omega
    have hdiv : ((4 * (3 * m) + 2) % 3 ^ (dMax + 1)) / 3 = (4 * m) % 3 ^ dMax := by
      rw [nat_div_mod_pow3]; congr 1; omega
    simp only [klMinWeight, hm3]
    rw [hdiv, KLMinTree.eval_mod_of_treeOk h2ok]
    have h4m : (4 * q) % 3 ^ d = (4 * m) % 3 ^ d := by
      rw [Nat.mul_mod, ← hmod, ← Nat.mul_mod]
    rw [KLMinTree.lookupMin_of_mod_eq t2 h4m]
    exact KLMinTree.lookupMin_le_eval h2ok d (4 * m)
  have hr1_le : klMinLookupElim t0 t2 wl w4 d (4 * q) ≤
      min3Val (3 ^ dMax) (klMinWeight t0 t2 wl w4) (r1Idx (dMax + 2) (3 * m)) := by
    unfold r1Idx
    have hK : dMax + 2 - 2 = dMax := by omega
    rw [hK, Nat.mul_div_cancel_left m (by decide)]
    have h4m : (4 * m) % 3 ^ d = (4 * q) % 3 ^ d := by
      rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
    exact klMinLookupElim_le_min3 h0ok h2ok hd h4m
  exact le_trans hleaf (Nat.add_le_add (Nat.mul_le_mul_left w4 h4_le) (Nat.mul_le_mul_left w34 hr1_le))

private theorem klMinCheckSub0_sound_aux {cmx dMax wl w4 w34 : ℕ} {t0 t2 : KLMinTree}
    (h0ok : t0.treeOk cmx dMax = true) (h2ok : t2.treeOk cmx dMax = true) :
    ∀ (sub : KLMinTree) (d q : ℕ),
      d ≤ dMax → q < 3 ^ d →
      sub.treeOk cmx (dMax - d) = true →
      klMinCheckSub0 t0 t2 wl w4 w34 d (3 ^ d) q sub = true →
      ∀ m : ℕ, m % 3 ^ d = q →
        wl * sub.eval (m / 3 ^ d) + 1 ≤
          w4 * klMinWeight t0 t2 wl w4 (next4Idx (dMax + 2) (3 * m)) +
          w34 * min3Val (3 ^ dMax) (klMinWeight t0 t2 wl w4) (r1Idx (dMax + 2) (3 * m)) := by
  intro sub
  induction sub with
  | l v =>
      intro d q hd hq _ hchk m hmod
      exact klMinCheckLeaf0_sound h0ok h2ok hd (by rw [hmod, Nat.mod_eq_of_lt hq]) hchk
  | l3 mval v0 v1 v2 =>
      intro d q hd hq hsub_ok hchk m hmod
      have hd1 : d + 1 ≤ dMax := by
        by_contra hgt; have h0 : dMax - d = 0 := by omega
        rw [h0] at hsub_ok; simp [KLMinTree.treeOk] at hsub_ok
      simp only [klMinCheckSub0, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨hchk0, hchk1⟩, hchk2⟩
      dsimp only [KLMinTree.eval]
      have hm : (m / 3 ^ d) % 3 = 0 ∨ (m / 3 ^ d) % 3 = 1 ∨ (m / 3 ^ d) % 3 = 2 := by omega
      rcases hm with h | h | h <;> simp only [h]
      · rcases nat_mod_succ_of_div_mod hq hmod h with ⟨hm1, hq1⟩
        simp only [zero_mul, add_zero] at hm1 hq1
        exact klMinCheckLeaf0_sound h0ok h2ok hd1 (by rw [hm1, Nat.mod_eq_of_lt hq1]) hchk0
      · rcases nat_mod_succ_of_div_mod hq hmod h with ⟨hm1, hq1⟩
        simp only [one_mul] at hm1 hq1
        exact klMinCheckLeaf0_sound h0ok h2ok hd1 (by rw [hm1, Nat.mod_eq_of_lt hq1]) hchk1
      · rcases nat_mod_succ_of_div_mod hq hmod h with ⟨hm1, hq1⟩
        exact klMinCheckLeaf0_sound h0ok h2ok hd1 (by rw [hm1, Nat.mod_eq_of_lt hq1]) hchk2
  | n mval c0 c1 c2 ih0 ih1 ih2 =>
      intro d q hd hq hsub_ok hchk m hmod
      have hd1 : d + 1 ≤ dMax := by
        by_contra hgt; have h0 : dMax - d = 0 := by omega
        rw [h0] at hsub_ok; simp [KLMinTree.treeOk] at hsub_ok
      have hsub_d : dMax - d = (dMax - (d + 1)) + 1 := by omega
      rw [hsub_d] at hsub_ok
      simp only [KLMinTree.treeOk, Bool.and_eq_true] at hsub_ok
      simp only [klMinCheckSub0, Bool.and_eq_true] at hchk
      have hpow : 3 * 3 ^ d = 3 ^ (d + 1) := (pow_succ' 3 d).symm
      rw [hpow] at hchk
      dsimp only [KLMinTree.eval]
      have hm : (m / 3 ^ d) % 3 = 0 ∨ (m / 3 ^ d) % 3 = 1 ∨ (m / 3 ^ d) % 3 = 2 := by omega
      rcases hm with h | h | h <;> simp only [h]
      · rcases nat_mod_succ_of_div_mod hq hmod h with ⟨hm1, hq1⟩
        simp only [zero_mul, add_zero] at hm1 hq1
        rw [← nat_div_pow3_succ]
        exact ih0 (d + 1) q hd1 hq1 hsub_ok.1.1.2 hchk.1.1 m hm1
      · rcases nat_mod_succ_of_div_mod hq hmod h with ⟨hm1, hq1⟩
        simp only [one_mul] at hm1 hq1
        rw [← nat_div_pow3_succ]
        exact ih1 (d + 1) (q + 3 ^ d) hd1 hq1 hsub_ok.1.2 hchk.1.2 m hm1
      · rcases nat_mod_succ_of_div_mod hq hmod h with ⟨hm1, hq1⟩
        rw [← nat_div_pow3_succ]
        exact ih2 (d + 1) (q + 2 * 3 ^ d) hd1 hq1 hsub_ok.2 hchk.2 m hm1

private theorem klMinCheckLeaf2_sound {cmx dMax wl w4 w32 d q v m : ℕ} {t0 t2 : KLMinTree}
    (h0ok : t0.treeOk cmx dMax = true) (h2ok : t2.treeOk cmx dMax = true)
    (hd : d ≤ dMax) (hmod : m % 3 ^ d = q % 3 ^ d)
    (hchk : klMinCheckLeaf2 t0 t2 wl w4 w32 d q v = true) :
    wl * v + 1 ≤
      w4 * klMinWeight t0 t2 wl w4 (next4Idx (dMax + 2) (3 * m + 2)) +
      w32 * min3Val (3 ^ dMax) (klMinWeight t0 t2 wl w4) (r3Idx (dMax + 2) (3 * m + 2)) := by
  have hleaf : wl * v + 1 ≤
      w4 * ((w4 * t0.lookupMin d (16 * q + 14) - 1) / wl) +
      w32 * klMinLookupElim t0 t2 wl w4 d (2 * q + 1) :=
    nat_le_of_ble hchk
  have h4_le : (w4 * t0.lookupMin d (16 * q + 14) - 1) / wl ≤
      klMinWeight t0 t2 wl w4 (next4Idx (dMax + 2) (3 * m + 2)) := by
    unfold next4Idx
    have hK : dMax + 2 - 1 = dMax + 1 := by omega
    rw [hK]
    let j := (4 * (3 * m + 2) + 2) % 3 ^ (dMax + 1)
    have hj_m3 : j % 3 = 1 := by
      dsimp [j]; rw [nat_mod_pow3_mod3]; omega
    change _ ≤ klMinWeight t0 t2 wl w4 j
    simp only [klMinWeight, hj_m3]
    have h4j_mod : (4 * j + 2) % 3 ^ (dMax + 1) = (4 * (4 * (3 * m + 2) + 2) + 2) % 3 ^ (dMax + 1) :=
      nat_mul_add_mod_eq (Nat.mod_mod _ _)
    have hdiv_mod : ((4 * j + 2) / 3) % 3 ^ dMax = (16 * m + 14) % 3 ^ dMax := by
      have h1 := nat_mod_eq_div3_mod h4j_mod
      have h2 : (4 * (4 * (3 * m + 2) + 2) + 2) / 3 = 16 * m + 14 := by omega
      rwa [h2] at h1
    rw [← KLMinTree.eval_mod_of_treeOk h0ok, hdiv_mod, KLMinTree.eval_mod_of_treeOk h0ok]
    have h16 : (16 * q + 14) % 3 ^ d = (16 * m + 14) % 3 ^ d := nat_mul_add_mod_eq hmod.symm
    rw [KLMinTree.lookupMin_of_mod_eq t0 h16]
    exact nat_div_sub1_mono (KLMinTree.lookupMin_le_eval h0ok d (16 * m + 14))
  have hr3_le : klMinLookupElim t0 t2 wl w4 d (2 * q + 1) ≤
      min3Val (3 ^ dMax) (klMinWeight t0 t2 wl w4) (r3Idx (dMax + 2) (3 * m + 2)) := by
    unfold r3Idx
    have hK : dMax + 2 - 2 = dMax := by omega
    rw [hK, show (3 * m + 2) / 3 = m by omega]
    have h2m : (2 * m + 1) % 3 ^ d = (2 * q + 1) % 3 ^ d := nat_mul_add_mod_eq hmod
    exact klMinLookupElim_le_min3 h0ok h2ok hd h2m
  exact le_trans hleaf (Nat.add_le_add (Nat.mul_le_mul_left w4 h4_le) (Nat.mul_le_mul_left w32 hr3_le))

private theorem klMinCheckSub2_sound_aux {cmx dMax wl w4 w32 : ℕ} {t0 t2 : KLMinTree}
    (h0ok : t0.treeOk cmx dMax = true) (h2ok : t2.treeOk cmx dMax = true) :
    ∀ (sub : KLMinTree) (d q : ℕ),
      d ≤ dMax → q < 3 ^ d →
      sub.treeOk cmx (dMax - d) = true →
      klMinCheckSub2 t0 t2 wl w4 w32 d (3 ^ d) q sub = true →
      ∀ m : ℕ, m % 3 ^ d = q →
        wl * sub.eval (m / 3 ^ d) + 1 ≤
          w4 * klMinWeight t0 t2 wl w4 (next4Idx (dMax + 2) (3 * m + 2)) +
          w32 * min3Val (3 ^ dMax) (klMinWeight t0 t2 wl w4) (r3Idx (dMax + 2) (3 * m + 2)) := by
  intro sub
  induction sub with
  | l v =>
      intro d q hd hq _ hchk m hmod
      exact klMinCheckLeaf2_sound h0ok h2ok hd (by rw [hmod, Nat.mod_eq_of_lt hq]) hchk
  | l3 mval v0 v1 v2 =>
      intro d q hd hq hsub_ok hchk m hmod
      have hd1 : d + 1 ≤ dMax := by
        by_contra hgt; have h0 : dMax - d = 0 := by omega
        rw [h0] at hsub_ok; simp [KLMinTree.treeOk] at hsub_ok
      simp only [klMinCheckSub2, Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨hchk0, hchk1⟩, hchk2⟩
      dsimp only [KLMinTree.eval]
      have hm : (m / 3 ^ d) % 3 = 0 ∨ (m / 3 ^ d) % 3 = 1 ∨ (m / 3 ^ d) % 3 = 2 := by omega
      rcases hm with h | h | h <;> simp only [h]
      · rcases nat_mod_succ_of_div_mod hq hmod h with ⟨hm1, hq1⟩
        simp only [zero_mul, add_zero] at hm1 hq1
        exact klMinCheckLeaf2_sound h0ok h2ok hd1 (by rw [hm1, Nat.mod_eq_of_lt hq1]) hchk0
      · rcases nat_mod_succ_of_div_mod hq hmod h with ⟨hm1, hq1⟩
        simp only [one_mul] at hm1 hq1
        exact klMinCheckLeaf2_sound h0ok h2ok hd1 (by rw [hm1, Nat.mod_eq_of_lt hq1]) hchk1
      · rcases nat_mod_succ_of_div_mod hq hmod h with ⟨hm1, hq1⟩
        exact klMinCheckLeaf2_sound h0ok h2ok hd1 (by rw [hm1, Nat.mod_eq_of_lt hq1]) hchk2
  | n mval c0 c1 c2 ih0 ih1 ih2 =>
      intro d q hd hq hsub_ok hchk m hmod
      have hd1 : d + 1 ≤ dMax := by
        by_contra hgt; have h0 : dMax - d = 0 := by omega
        rw [h0] at hsub_ok; simp [KLMinTree.treeOk] at hsub_ok
      have hsub_d : dMax - d = (dMax - (d + 1)) + 1 := by omega
      rw [hsub_d] at hsub_ok
      simp only [KLMinTree.treeOk, Bool.and_eq_true] at hsub_ok
      simp only [klMinCheckSub2, Bool.and_eq_true] at hchk
      have hpow : 3 * 3 ^ d = 3 ^ (d + 1) := (pow_succ' 3 d).symm
      rw [hpow] at hchk
      dsimp only [KLMinTree.eval]
      have hm : (m / 3 ^ d) % 3 = 0 ∨ (m / 3 ^ d) % 3 = 1 ∨ (m / 3 ^ d) % 3 = 2 := by omega
      rcases hm with h | h | h <;> simp only [h]
      · rcases nat_mod_succ_of_div_mod hq hmod h with ⟨hm1, hq1⟩
        simp only [zero_mul, add_zero] at hm1 hq1
        rw [← nat_div_pow3_succ]
        exact ih0 (d + 1) q hd1 hq1 hsub_ok.1.1.2 hchk.1.1 m hm1
      · rcases nat_mod_succ_of_div_mod hq hmod h with ⟨hm1, hq1⟩
        simp only [one_mul] at hm1 hq1
        rw [← nat_div_pow3_succ]
        exact ih1 (d + 1) (q + 3 ^ d) hd1 hq1 hsub_ok.1.2 hchk.1.2 m hm1
      · rcases nat_mod_succ_of_div_mod hq hmod h with ⟨hm1, hq1⟩
        rw [← nat_div_pow3_succ]
        exact ih2 (d + 1) (q + 2 * 3 ^ d) hd1 hq1 hsub_ok.2 hchk.2 m hm1

/-- Complete soundness of a sharded `(t0, t2)` `KLMinTree` certificate with `r % 3 = 1`
elimination: proves bounds and strict sub-eigenvector inequalities for ALL `i < 3 ^ (P.k - 1)`. -/
theorem klMinElim_sub_sound (P : KLParams) (t0 t2 : KLMinTree)
    (hk3 : 3 ≤ P.k) (hwl_pos : 0 < P.wl) (hw4_le : P.w4 ≤ P.wl)
    (ht0_min : P.wl + 1 ≤ P.w4 * t0.minVal)
    (h0ok : t0.treeOk P.cmx (P.k - 2) = true)
    (h2ok : t2.treeOk P.cmx (P.k - 2) = true)
    (hchk0 : klMinCheckSub0 t0 t2 P.wl P.w4 P.w34 0 1 0 t0 = true)
    (hchk2 : klMinCheckSub2 t0 t2 P.wl P.w4 P.w32 0 1 0 t2 = true) :
    ∀ i < 3 ^ (P.k - 1),
      1 ≤ klMinWeight t0 t2 P.wl P.w4 i ∧
      klMinWeight t0 t2 P.wl P.w4 i ≤ P.cmx ∧
      P.wl * klMinWeight t0 t2 P.wl P.w4 i + 1 ≤
        P.w4 * klMinWeight t0 t2 P.wl P.w4 (next4Idx P.k i) +
        (if i % 3 = 0 then P.w34 * min3Val (3 ^ (P.k - 2)) (klMinWeight t0 t2 P.wl P.w4) (r1Idx P.k i)
         else if i % 3 = 2 then P.w32 * min3Val (3 ^ (P.k - 2)) (klMinWeight t0 t2 P.wl P.w4) (r3Idx P.k i)
         else 0) := by
  let dMax := P.k - 2
  have hk_eq : P.k = dMax + 2 := by dsimp [dMax]; omega
  intro i _
  have hm : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases hm with h | h | h
  · have hi_eq : i = 3 * (i / 3) := by omega
    have hval : klMinWeight t0 t2 P.wl P.w4 i = t0.eval (i / 3) := by
      simp only [klMinWeight, h]
    rcases KLMinTree.eval_bounds h0ok (i / 3) with ⟨hlo, hhi⟩
    have hineq := klMinCheckSub0_sound_aux h0ok h2ok t0 0 0 (Nat.zero_le _) (by decide)
      (by simpa using h0ok) (by simpa using hchk0) (i / 3) (Nat.mod_one _)
    simp only [pow_zero, Nat.div_one] at hineq
    refine ⟨hval ▸ hlo, hval ▸ hhi, ?_⟩
    simp only [h, ↓reduceIte]
    have hn4 : next4Idx P.k i = next4Idx (dMax + 2) (3 * (i / 3)) := by rw [← hk_eq, ← hi_eq]
    have hr1 : r1Idx P.k i = r1Idx (dMax + 2) (3 * (i / 3)) := by rw [← hk_eq, ← hi_eq]
    rw [hval, hn4, hr1]; exact hineq
  · have hval : klMinWeight t0 t2 P.wl P.w4 i = (P.w4 * t0.eval ((4 * i + 2) / 3) - 1) / P.wl := by
      simp only [klMinWeight, h]
    have ht0_ge : t0.minVal ≤ t0.eval ((4 * i + 2) / 3) := KLMinTree.minVal_le_eval h0ok _
    have hprod_ge : P.wl + 1 ≤ P.w4 * t0.eval ((4 * i + 2) / 3) :=
      le_trans ht0_min (Nat.mul_le_mul_left P.w4 ht0_ge)
    have hlo : 1 ≤ klMinWeight t0 t2 P.wl P.w4 i := by
      rw [hval]
      exact (Nat.le_div_iff_mul_le hwl_pos).mpr (by omega)
    have hhi : klMinWeight t0 t2 P.wl P.w4 i ≤ P.cmx := by
      rw [hval]
      have hle_cmx : t0.eval ((4 * i + 2) / 3) ≤ P.cmx := (KLMinTree.eval_bounds h0ok _).2
      have hnum : P.w4 * t0.eval ((4 * i + 2) / 3) - 1 ≤ P.wl * P.cmx :=
        le_trans (Nat.sub_le _ 1) (Nat.mul_le_mul hw4_le hle_cmx)
      exact (Nat.div_le_iff_le_mul_add_pred hwl_pos).mpr (by omega)
    have hnxt_eq : klMinWeight t0 t2 P.wl P.w4 (next4Idx P.k i) = t0.eval ((4 * i + 2) / 3) := by
      unfold next4Idx
      have hK1 : P.k - 1 = dMax + 1 := by omega
      rw [hK1]
      have hm3 : ((4 * i + 2) % 3 ^ (dMax + 1)) % 3 = 0 := by rw [nat_mod_pow3_mod3]; omega
      have hdiv : ((4 * i + 2) % 3 ^ (dMax + 1)) / 3 = ((4 * i + 2) / 3) % 3 ^ dMax := nat_div_mod_pow3 _ _
      simp only [klMinWeight, hm3]
      rw [hdiv, KLMinTree.eval_mod_of_treeOk h0ok]
    refine ⟨hlo, hhi, ?_⟩
    simp only [h, show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, ↓reduceIte, add_zero]
    rw [hval, hnxt_eq]
    have hdiv_le : P.wl * ((P.w4 * t0.eval ((4 * i + 2) / 3) - 1) / P.wl) ≤
        P.w4 * t0.eval ((4 * i + 2) / 3) - 1 := Nat.mul_div_le _ _
    omega
  · have hi_eq : i = 3 * (i / 3) + 2 := by omega
    have hval : klMinWeight t0 t2 P.wl P.w4 i = t2.eval (i / 3) := by
      simp only [klMinWeight, h]
    rcases KLMinTree.eval_bounds h2ok (i / 3) with ⟨hlo, hhi⟩
    have hineq := klMinCheckSub2_sound_aux h0ok h2ok t2 0 0 (Nat.zero_le _) (by decide)
      (by simpa using h2ok) (by simpa using hchk2) (i / 3) (Nat.mod_one _)
    simp only [pow_zero, Nat.div_one] at hineq
    refine ⟨hval ▸ hlo, hval ▸ hhi, ?_⟩
    simp only [h, show ¬ (2 = 0) by decide, ↓reduceIte]
    have hn4 : next4Idx P.k i = next4Idx (dMax + 2) (3 * (i / 3) + 2) := by rw [← hk_eq, ← hi_eq]
    have hr3 : r3Idx P.k i = r3Idx (dMax + 2) (3 * (i / 3) + 2) := by rw [← hk_eq, ← hi_eq]
    rw [hval, hn4, hr3]; exact hineq

end KLMinElimSoundness

/-!
## 3. Function-Based Discrete-Mellin Theorem & `KLMinTree` Bounds on `piOne`
-/

section FunctionMellinEngine

private theorem mellin_backward_shift_am (f : ℚ → ℕ) (hmono : ∀ {a b}, a ≤ b → f a ≤ f b)
    (rho mu α : ℚ) (hrho : 1 ≤ rho) (hmu : 1 ≤ mu) (_hα : 0 < α) (d M : ℕ)
    (hstep : 1 ≤ α * rho ^ d) :
    (mu⁻¹) ^ d * (∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ))
      - (d : ℚ) * (mu⁻¹) ^ M * (f (rho ^ M) : ℚ)
    ≤ ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (f (α * rho ^ t) : ℚ) := by
  have hrho_pos : 0 < rho := lt_of_lt_of_le zero_lt_one hrho
  have hmu_pos : 0 < mu := lt_of_lt_of_le zero_lt_one hmu
  have hmu_inv_pos : 0 < mu⁻¹ := inv_pos.mpr hmu_pos
  have hmu_inv_le1 : mu⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hmu
  have hterm : ∀ t : ℕ, (f (rho ^ t) : ℚ) ≤ (f (α * rho ^ (t + d)) : ℚ) := fun t => by
    exact_mod_cast hmono (show rho ^ t ≤ α * rho ^ (t + d) by
      rw [pow_add, mul_left_comm]
      exact le_mul_of_one_le_right (pow_nonneg (le_of_lt hrho_pos) t) hstep)
  by_cases hMd : d ≤ M
  · have hsplit :
        ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ (t + d) * (f (rho ^ t) : ℚ) =
        (∑ t ∈ Finset.range (M + 1 - d), (mu⁻¹) ^ (t + d) * (f (rho ^ t) : ℚ)) +
        (∑ t ∈ Finset.Ico (M + 1 - d) (M + 1), (mu⁻¹) ^ (t + d) * (f (rho ^ t) : ℚ)) :=
      (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    have hmain :
        ∑ t ∈ Finset.range (M + 1 - d), (mu⁻¹) ^ (t + d) * (f (rho ^ t) : ℚ) ≤
        ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (f (α * rho ^ t) : ℚ) := by
      calc ∑ t ∈ Finset.range (M + 1 - d), (mu⁻¹) ^ (t + d) * (f (rho ^ t) : ℚ)
          ≤ ∑ t ∈ Finset.range (M + 1 - d), (mu⁻¹) ^ (t + d) * (f (α * rho ^ (t + d)) : ℚ) :=
              Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hterm t) (pow_nonneg (le_of_lt hmu_inv_pos) _)
        _ = ∑ s ∈ Finset.Ico d (M + 1), (mu⁻¹) ^ s * (f (α * rho ^ s) : ℚ) := by
              refine Finset.sum_bij (fun t _ => t + d) ?_ ?_ ?_ ?_
              · intro t ht; rw [Finset.mem_range] at ht; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              · intro _ _ _ _ h; omega
              · intro s hs; rw [Finset.mem_Ico] at hs
                exact ⟨s - d, Finset.mem_range.mpr (by omega), by omega⟩
              · intro _ _; rfl
        _ ≤ ∑ s ∈ Finset.range (M + 1), (mu⁻¹) ^ s * (f (α * rho ^ s) : ℚ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2)
                (fun _ _ _ => mul_nonneg (pow_nonneg (le_of_lt hmu_inv_pos) _) (Nat.cast_nonneg _))
    have htail :
        ∑ t ∈ Finset.Ico (M + 1 - d) (M + 1), (mu⁻¹) ^ (t + d) * (f (rho ^ t) : ℚ) ≤
        (d : ℚ) * (mu⁻¹) ^ M * (f (rho ^ M) : ℚ) := by
      have hpt : ∀ t ∈ Finset.Ico (M + 1 - d) (M + 1),
          (mu⁻¹) ^ (t + d) * (f (rho ^ t) : ℚ) ≤ (mu⁻¹) ^ M * (f (rho ^ M) : ℚ) := by
        intro t ht; rw [Finset.mem_Ico] at ht
        have hp1 : (mu⁻¹) ^ (t + d) ≤ (mu⁻¹) ^ M :=
          pow_le_pow_of_le_one (le_of_lt hmu_inv_pos) hmu_inv_le1 (by omega)
        have hp2 : (f (rho ^ t) : ℚ) ≤ (f (rho ^ M) : ℚ) := by
          exact_mod_cast hmono (pow_le_pow_right₀ hrho (by omega))
        exact mul_le_mul hp1 hp2 (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hmu_inv_pos) M)
      calc ∑ t ∈ Finset.Ico (M + 1 - d) (M + 1), (mu⁻¹) ^ (t + d) * (f (rho ^ t) : ℚ)
          ≤ ∑ _t ∈ Finset.Ico (M + 1 - d) (M + 1), (mu⁻¹) ^ M * (f (rho ^ M) : ℚ) := Finset.sum_le_sum hpt
        _ = (d : ℚ) * (mu⁻¹) ^ M * (f (rho ^ M) : ℚ) := by
              rw [Finset.sum_const, Nat.card_Ico, show M + 1 - (M + 1 - d) = d by omega, nsmul_eq_mul]; ring
    have hmul_eq :
        (mu⁻¹) ^ d * (∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ)) =
        ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ (t + d) * (f (rho ^ t) : ℚ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_; rw [pow_add]; ring
    linarith [hmul_eq, hsplit, hmain, htail]
  · have hsum_le :
        (mu⁻¹) ^ d * (∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ)) ≤
        (d : ℚ) * (mu⁻¹) ^ M * (f (rho ^ M) : ℚ) := by
      rw [Finset.mul_sum]
      have hpt : ∀ t ∈ Finset.range (M + 1),
          (mu⁻¹) ^ d * ((mu⁻¹) ^ t * (f (rho ^ t) : ℚ)) ≤ (mu⁻¹) ^ M * (f (rho ^ M) : ℚ) := by
        intro t ht; rw [Finset.mem_range] at ht
        rw [← mul_assoc, ← pow_add]
        have hp1 : (mu⁻¹) ^ (d + t) ≤ (mu⁻¹) ^ M :=
          pow_le_pow_of_le_one (le_of_lt hmu_inv_pos) hmu_inv_le1 (by omega)
        have hp2 : (f (rho ^ t) : ℚ) ≤ (f (rho ^ M) : ℚ) := by
          exact_mod_cast hmono (pow_le_pow_right₀ hrho (by omega))
        exact mul_le_mul hp1 hp2 (Nat.cast_nonneg _) (pow_nonneg (le_of_lt hmu_inv_pos) M)
      calc ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ d * ((mu⁻¹) ^ t * (f (rho ^ t) : ℚ))
          ≤ ∑ _t ∈ Finset.range (M + 1), (mu⁻¹) ^ M * (f (rho ^ M) : ℚ) := Finset.sum_le_sum hpt
        _ = ((M + 1 : ℕ) : ℚ) * ((mu⁻¹) ^ M * (f (rho ^ M) : ℚ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (d : ℚ) * ((mu⁻¹) ^ M * (f (rho ^ M) : ℚ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg (le_of_lt hmu_inv_pos) M) (Nat.cast_nonneg _))
              exact_mod_cast (show M + 1 ≤ d by omega)
        _ = (d : ℚ) * (mu⁻¹) ^ M * (f (rho ^ M) : ℚ) := by ring
    have hrhs_nn : 0 ≤ ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (f (α * rho ^ t) : ℚ) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (le_of_lt hmu_inv_pos) _) (Nat.cast_nonneg _)
    linarith [hsum_le, hrhs_nn]

private theorem mellin_forward_shift_am (f : ℚ → ℕ) (hmono : ∀ {a b}, a ≤ b → f a ≤ f b)
    (hvanish : ∀ {y}, y < 2 → f y = 0)
    (rho mu : ℚ) (hrho : 1 < rho) (hmu_pos : 0 < mu) (d M : ℕ)
    (hd_lt2 : rho ^ d < 2) (hstep : rho ^ d ≤ 3 / 2) :
    mu ^ d * (∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ)) ≤
    ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (f ((3 / 2 : ℚ) * rho ^ t) : ℚ) := by
  have hrho_pos : 0 < rho := lt_trans zero_lt_one hrho
  have hmu_ne : mu ≠ 0 := ne_of_gt hmu_pos
  have hmu_inv_pos : 0 < mu⁻¹ := inv_pos.mpr hmu_pos
  have hzero : ∀ t < d, f (rho ^ t) = 0 := fun t ht =>
    hvanish (lt_of_le_of_lt (pow_le_pow_right₀ (le_of_lt hrho) (le_of_lt ht)) hd_lt2)
  have hterm : ∀ s : ℕ, (f (rho ^ (s + d)) : ℚ) ≤ (f ((3 / 2 : ℚ) * rho ^ s) : ℚ) := fun s => by
    exact_mod_cast hmono (show rho ^ (s + d) ≤ (3 / 2 : ℚ) * rho ^ s by
      rw [pow_add, mul_comm (rho ^ s)]
      exact mul_le_mul_of_nonneg_right hstep (pow_nonneg (le_of_lt hrho_pos) s))
  by_cases hMd : d ≤ M
  · have hsplit :
        ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ) =
        ∑ t ∈ Finset.Ico d (M + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ) := by
      rw [← Finset.sum_range_add_sum_Ico _ (by omega : d ≤ M + 1)]
      have hz : ∑ t ∈ Finset.range d, (mu⁻¹) ^ t * (f (rho ^ t) : ℚ) = 0 :=
        Finset.sum_eq_zero fun t ht => by rw [hzero t (Finset.mem_range.mp ht), Nat.cast_zero, mul_zero]
      rw [hz, zero_add]
    rw [hsplit, Finset.mul_sum]
    calc ∑ t ∈ Finset.Ico d (M + 1), mu ^ d * ((mu⁻¹) ^ t * (f (rho ^ t) : ℚ))
        = ∑ s ∈ Finset.range (M + 1 - d), (mu⁻¹) ^ s * (f (rho ^ (s + d)) : ℚ) := by
            refine (Finset.sum_bij (fun s _ => s + d) ?_ ?_ ?_ ?_).symm
            · intro s hs; rw [Finset.mem_range] at hs; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
            · intro _ _ _ _ h; omega
            · intro t ht; rw [Finset.mem_Ico] at ht; exact ⟨t - d, Finset.mem_range.mpr (by omega), by omega⟩
            · intro s _
              have hpow_m : mu ^ d * (mu⁻¹) ^ (s + d) = (mu⁻¹) ^ s := by
                rw [pow_add, ← mul_assoc, mul_comm (mu ^ d) ((mu⁻¹) ^ s), mul_assoc,
                    ← mul_pow, mul_inv_cancel₀ hmu_ne, one_pow, mul_one]
              rw [← mul_assoc, hpow_m]
      _ ≤ ∑ s ∈ Finset.range (M + 1 - d), (mu⁻¹) ^ s * (f ((3 / 2 : ℚ) * rho ^ s) : ℚ) :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hterm s) (pow_nonneg (le_of_lt hmu_inv_pos) s)
      _ ≤ ∑ s ∈ Finset.range (M + 1), (mu⁻¹) ^ s * (f ((3 / 2 : ℚ) * rho ^ s) : ℚ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun _ _ _ => mul_nonneg (pow_nonneg (le_of_lt hmu_inv_pos) _) (Nat.cast_nonneg _))
  · have hz : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (f (rho ^ t) : ℚ) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [hzero t (by have := Finset.mem_range.mp ht; omega), Nat.cast_zero, mul_zero]
    rw [hz, mul_zero]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (le_of_lt hmu_inv_pos) _) (Nat.cast_nonneg _)

private theorem rat_pow_ge_one_add_mul_am {q : ℚ} (hq : 1 ≤ q) (n : ℕ) :
    1 + (n : ℚ) * (q - 1) ≤ q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    have hq_nn : 0 ≤ q := by linarith
    have hmul : q * (1 + (n : ℚ) * (q - 1)) ≤ q * q ^ n := mul_le_mul_of_nonneg_left ih hq_nn
    have hsq : 0 ≤ (n : ℚ) * (q - 1) ^ 2 := by positivity
    push_cast; nlinarith only [hmul, hsq]

private theorem exists_grid_bracket_am {rho : ℚ} (hrho : 1 < rho) {t0 X : ℕ}
    (hX : 3 ≤ X) (ht0_lt : rho ^ t0 < 3) :
    ∃ M : ℕ, t0 ≤ M ∧ rho ^ M ≤ (X : ℚ) ∧ (X : ℚ) < rho ^ (M + 1) := by
  have hrho_pos : 0 < rho := lt_trans zero_lt_one hrho
  have hX3 : (3 : ℚ) ≤ (X : ℚ) := by exact_mod_cast hX
  have hlt_X : rho ^ t0 < (X : ℚ) := lt_of_lt_of_le ht0_lt hX3
  have hex : ∃ n : ℕ, (X : ℚ) < rho ^ n := by
    let n := Nat.ceil ((X : ℚ) / (rho - 1)) + 1
    refine ⟨n, ?_⟩
    have h1 : (X : ℚ) / (rho - 1) ≤ (Nat.ceil ((X : ℚ) / (rho - 1)) : ℚ) := Nat.le_ceil _
    have h2 : (X : ℚ) ≤ (Nat.ceil ((X : ℚ) / (rho - 1)) : ℚ) * (rho - 1) :=
      (div_le_iff₀ (by linarith)).mp h1
    have h3 := rat_pow_ge_one_add_mul_am (le_of_lt hrho) n
    have hn : (n : ℚ) = (Nat.ceil ((X : ℚ) / (rho - 1)) : ℚ) + 1 := by dsimp [n]; push_cast; rfl
    nlinarith only [h2, h3, hn, hrho]
  let n0 := Nat.find hex
  have hn0_spec : (X : ℚ) < rho ^ n0 := Nat.find_spec hex
  have hn0_pos : 0 < n0 := by
    by_contra h0; have : n0 = 0 := by omega
    rw [this, pow_zero] at hn0_spec; linarith
  let M := n0 - 1
  have hM_le : rho ^ M ≤ (X : ℚ) := not_lt.mp (Nat.find_min hex (by omega : M < n0))
  have hM_lt : (X : ℚ) < rho ^ (M + 1) := by rwa [Nat.sub_add_cancel hn0_pos]
  have ht0_le : t0 ≤ M := by
    by_contra hgt
    have hle : M + 1 ≤ t0 := by omega
    have hpow : rho ^ (M + 1) ≤ rho ^ t0 := pow_le_pow_right₀ (le_of_lt hrho) hle
    linarith
  exact ⟨M, ht0_le, hM_le, hM_lt⟩

/-- **Function-Based Discrete-Mellin Lower Bound Theorem**: given verified `P : KLParams`
(`P.ok = true`) and ANY function `c : ℕ → ℕ` satisfying the pointwise `mod 3^(P.k - 1)` bounds
and strict sub-eigenvector inequality, unconditionally proves `X ^ P.a ≤ C * (piOne X) ^ P.b`
in pure `ℕ` for every `X ≥ 1`. -/
theorem piOne_pow_lower_bound_of_fn (P : KLParams) (c : ℕ → ℕ)
    (hok : P.ok = true)
    (hsub : ∀ i < 3 ^ (P.k - 1),
      1 ≤ c i ∧ c i ≤ P.cmx ∧
      P.wl * c i + 1 ≤
        P.w4 * c (next4Idx P.k i) +
        (if i % 3 = 0 then P.w34 * min3Val (3 ^ (P.k - 2)) c (r1Idx P.k i)
         else if i % 3 = 2 then P.w32 * min3Val (3 ^ (P.k - 2)) c (r3Idx P.k i)
         else 0)) :
    ∀ X : ℕ, 1 ≤ X →
      X ^ P.a ≤ (P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b) * (piOne X) ^ P.b := by
  simp only [KLParams.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk3, ha_pos⟩, hab⟩, hd4⟩, hd34⟩, hd32⟩, ht0⟩, hrhoD_pos⟩, hrho_lt⟩,
    hmuD_pos⟩, hmu_lt⟩, hwl_pos⟩, hcmx⟩, h_exp⟩, h_d4⟩, h_d34⟩, h_d32⟩, h_t0_ge2⟩, h_t0_lt3⟩,
    hw4⟩, hw34⟩, hw32⟩
  let rho : ℚ := (P.rhoN : ℚ) / (P.rhoD : ℚ)
  let mu : ℚ := (P.muN : ℚ) / (P.muD : ℚ)
  have hrhoD_q : (0 : ℚ) < (P.rhoD : ℚ) := by exact_mod_cast hrhoD_pos
  have hmuD_q : (0 : ℚ) < (P.muD : ℚ) := by exact_mod_cast hmuD_pos
  have hrho_gt1 : 1 < rho := (one_lt_div hrhoD_q).mpr (by exact_mod_cast hrho_lt)
  have hmu_gt1 : 1 < mu := (one_lt_div hmuD_q).mpr (by exact_mod_cast hmu_lt)
  have hmu_pos : 0 < mu := lt_trans zero_lt_one hmu_gt1
  have hrho_nn : 0 ≤ rho := le_trans zero_le_one (le_of_lt hrho_gt1)
  have hwl_q : (0 : ℚ) < (P.wl : ℚ) := by exact_mod_cast hwl_pos
  have hrho_exp_le : rho ^ P.a ≤ mu ^ P.b := by
    dsimp [rho, mu]; rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (pow_pos hmuD_q _)]
    exact_mod_cast h_exp
  have hstep_d4 : 1 ≤ (1 / 4 : ℚ) * rho ^ P.d4 := by
    dsimp [rho]; rw [div_pow, one_div_mul_eq_div, div_div, one_le_div (by positivity)]
    have : (4 : ℚ) * (P.rhoD : ℚ) ^ P.d4 ≤ (P.rhoN : ℚ) ^ P.d4 := by exact_mod_cast h_d4
    linarith only [this]
  have hstep_d34 : 1 ≤ (3 / 4 : ℚ) * rho ^ P.d34 := by
    dsimp [rho]; rw [div_pow, div_mul_div_comm, one_le_div (by positivity)]
    exact_mod_cast h_d34
  have hstep_d32 : rho ^ P.d32 ≤ (3 / 2 : ℚ) := by
    dsimp [rho]; rw [div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (by norm_num)]
    rw [mul_comm]; exact_mod_cast h_d32
  have ht0_ge2_q : (2 : ℚ) ≤ rho ^ P.t0 := by
    dsimp [rho]; rw [div_pow, le_div_iff₀ (pow_pos hrhoD_q _)]
    exact_mod_cast h_t0_ge2
  have ht0_lt3_q : rho ^ P.t0 < (3 : ℚ) := by
    dsimp [rho]; rw [div_pow, div_lt_iff₀ (pow_pos hrhoD_q _)]
    exact_mod_cast h_t0_lt3
  have hw4_q : (P.w4 : ℚ) / P.wl ≤ (mu⁻¹) ^ P.d4 := by
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos (by exact_mod_cast (show 0 < P.muN by omega)) _)]
    have : (P.w4 : ℚ) * (P.muN : ℚ) ^ P.d4 ≤ (P.wl : ℚ) * (P.muD : ℚ) ^ P.d4 := by exact_mod_cast hw4
    linarith only [this]
  have hw34_q : (P.w34 : ℚ) / P.wl ≤ (mu⁻¹) ^ P.d34 := by
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos (by exact_mod_cast (show 0 < P.muN by omega)) _)]
    have : (P.w34 : ℚ) * (P.muN : ℚ) ^ P.d34 ≤ (P.wl : ℚ) * (P.muD : ℚ) ^ P.d34 := by exact_mod_cast hw34
    linarith only [this]
  have hw32_q : (P.w32 : ℚ) / P.wl ≤ mu ^ P.d32 := by
    dsimp [mu]; rw [div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuD_q _)]
    have : (P.w32 : ℚ) * (P.muD : ℚ) ^ P.d32 ≤ (P.wl : ℚ) * (P.muN : ℚ) ^ P.d32 := by exact_mod_cast hw32
    linarith only [this]
  intro X hX1
  by_cases hX3 : X < 3
  · have hpi : 1 ≤ piOne X := piOne_pos hX1
    have hpow1 : 1 ≤ (piOne X) ^ P.b := Nat.one_le_pow P.b _ hpi
    have hrhoN2 : 2 ≤ P.rhoN := by omega
    have hC_ge : 2 ^ P.a ≤ P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b := by
      have h1 : 2 ^ P.a ≤ P.rhoN ^ P.a := Nat.pow_le_pow_left hrhoN2 P.a
      have h2 : 1 ≤ (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b :=
        Nat.one_le_pow _ _ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwl_pos (by omega)) hcmx)
          (Nat.pow_pos (by omega)))
      calc 2 ^ P.a ≤ P.rhoN ^ P.a := h1
        _ = P.rhoN ^ P.a * 1 := (mul_one _).symm
        _ ≤ P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b := Nat.mul_le_mul_left _ h2
    calc X ^ P.a ≤ 2 ^ P.a := Nat.pow_le_pow_left (by omega) P.a
      _ ≤ P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b := hC_ge
      _ = (P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b) * 1 := (mul_one _).symm
      _ ≤ (P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b) * (piOne X) ^ P.b :=
          Nat.mul_le_mul_left _ hpow1
  · have hX_ge3 : 3 ≤ X := by omega
    rcases exists_grid_bracket_am hrho_gt1 hX_ge3 ht0_lt3_q with ⟨M, ht0_le_M, hM_le, hM_lt⟩
    let N := 3 ^ (P.k - 1)
    let N1 := 3 ^ (P.k - 2)
    let S : ℕ → ℚ := fun i =>
      ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℚ)
    have hS_nn : ∀ i, 0 ≤ S i := fun i =>
      Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg (by positivity) t) (Nat.cast_nonneg _)
    have hmono_mod : ∀ i (y₁ y₂ : ℚ), y₁ ≤ y₂ →
        piOneMod (3 ^ P.k) (3 * i + 2) ⌊y₁⌋₊ ≤ piOneMod (3 ^ P.k) (3 * i + 2) ⌊y₂⌋₊ :=
      fun _ _ _ hle => piOneMod_mono (Nat.floor_mono hle)
    have hvanish : ∀ i (y : ℚ), y < 2 → piOneMod (3 ^ P.k) (3 * i + 2) ⌊y⌋₊ = 0 := by
      intro i y hy
      by_cases hneg : y ≤ 0
      · rw [Nat.floor_of_nonpos hneg]; exact piOneMod_zero_of_lt (by omega)
      · have hfl : ⌊y⌋₊ < 2 := (Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))).mpr hy
        exact piOneMod_zero_of_lt (by omega)
    have hstep_sum :
        (∑ i ∈ Finset.range N, (c (next4Idx P.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ))
        + (∑ i ∈ Finset.range N, if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0)
        + (∑ i ∈ Finset.range N, if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0)
        ≤ ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
      have hterm_t : ∀ t ∈ Finset.range (M + 1),
          (mu⁻¹) ^ t *
            ((∑ i ∈ Finset.range N, (c (next4Idx P.k i) : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ))
            + (∑ i ∈ Finset.range N, if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0)
            + (∑ i ∈ Finset.range N, if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0))
          ≤ (mu⁻¹) ^ t * ∑ i ∈ Finset.range N, (c i : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℚ) := by
        intro t _
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) t)
        have hnat := two_step_weighted_diff_ineq P.k (by omega) c (q := rho ^ t) (pow_nonneg hrho_nn t)
        have hq' : ((∑ i ∈ Finset.range N, c (next4Idx P.k i) * piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ t / 4⌋₊
            + ∑ i ∈ Finset.range N, (if i % 3 = 0 then min3Val N1 c (r1Idx P.k i) * piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ else 0)
            + ∑ i ∈ Finset.range N, (if i % 3 = 2 then min3Val N1 c (r3Idx P.k i) * piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ else 0) : ℕ) : ℚ)
            ≤ ((∑ i ∈ Finset.range N, c i * piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℕ) : ℚ) := by
          exact_mod_cast hnat
        have hdiv4 : rho ^ t / 4 = (1 / 4 : ℚ) * rho ^ t := by ring
        rw [hdiv4] at hq'
        simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, apply_ite Nat.cast, Nat.cast_zero] using hq'
      have hsum_t := Finset.sum_le_sum hterm_t
      have hswap1 : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (c (next4Idx P.k i) : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c (next4Idx P.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      have hswap2 : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) =
          ∑ i ∈ Finset.range N, if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · refine Finset.sum_congr rfl fun t _ => by ring
        · simp
      have hswap3 : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) =
          ∑ i ∈ Finset.range N, if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) *
            ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · refine Finset.sum_congr rfl fun t _ => by ring
        · simp
      have hswapR : ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (c i : ℚ) * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
        dsimp only [S]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      simp_rw [mul_add, Finset.sum_add_distrib] at hsum_t
      rw [hswap1, hswap2, hswap3, hswapR] at hsum_t; exact hsum_t
    have hbd1 : ∀ i ∈ Finset.range N,
        ((P.w4 : ℚ) / P.wl * S i - (P.d4 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) *
          (c (next4Idx P.k i) : ℚ) ≤
        (c (next4Idx P.k i) : ℚ) * ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(1 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) := by
      intro i _; rw [mul_comm _ (c _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hsh := mellin_backward_shift_am (fun y => piOneMod (3 ^ P.k) (3 * i + 2) ⌊y⌋₊)
        (fun h => hmono_mod i _ _ h) rho mu (1 / 4 : ℚ) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by norm_num) P.d4 M hstep_d4
      have hmul_w : (P.w4 : ℚ) / P.wl * S i ≤ (mu⁻¹) ^ P.d4 * S i := mul_le_mul_of_nonneg_right hw4_q (hS_nn i)
      linarith only [hsh, hmul_w]
    have hbd2 : ∀ i ∈ Finset.range N,
        (if i % 3 = 0 then ((P.w34 : ℚ) / P.wl * S i - (P.d34 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) *
          (min3Val N1 c (r1Idx P.k i) : ℚ) else 0) ≤
        (if i % 3 = 0 then (min3Val N1 c (r1Idx P.k i) : ℚ) *
          ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 4 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) := by
      intro i _; split_ifs
      · rw [mul_comm _ (min3Val _ _ _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_backward_shift_am (fun y => piOneMod (3 ^ P.k) (3 * i + 2) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) rho mu (3 / 4 : ℚ) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by norm_num) P.d34 M hstep_d34
        have hmul_w : (P.w34 : ℚ) / P.wl * S i ≤ (mu⁻¹) ^ P.d34 * S i := mul_le_mul_of_nonneg_right hw34_q (hS_nn i)
        linarith only [hsh, hmul_w]
      · exact le_rfl
    have hbd3 : ∀ i ∈ Finset.range N,
        (if i % 3 = 2 then ((P.w32 : ℚ) / P.wl * S i) * (min3Val N1 c (r3Idx P.k i) : ℚ) else 0) ≤
        (if i % 3 = 2 then (min3Val N1 c (r3Idx P.k i) : ℚ) *
          ∑ t ∈ Finset.range (M + 1), (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊(3 / 2 : ℚ) * rho ^ t⌋₊ : ℚ) else 0) := by
      intro i _; split_ifs
      · rw [mul_comm _ (min3Val _ _ _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_forward_shift_am (fun y => piOneMod (3 ^ P.k) (3 * i + 2) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) (fun h => hvanish i _ h)
          rho mu hrho_gt1 hmu_pos P.d32 M (lt_of_le_of_lt hstep_d32 (by norm_num)) hstep_d32
        have hmul_w : (P.w32 : ℚ) / P.wl * S i ≤ mu ^ P.d32 * S i := mul_le_mul_of_nonneg_right hw32_q (hS_nn i)
        exact le_trans hmul_w hsh
      · exact le_rfl
    have htot := le_trans (add_le_add (add_le_add (Finset.sum_le_sum hbd1) (Finset.sum_le_sum hbd2)) (Finset.sum_le_sum hbd3)) hstep_sum
    have hN_pos : 0 < N := Nat.pow_pos (by decide)
    have hN1_pos : 0 < N1 := Nat.pow_pos (by decide)
    have hN_eq : N = 3 * N1 := by
      calc N = 3 ^ ((P.k - 2) + 1) := by dsimp [N]; congr 1; omega
        _ = 3 ^ (P.k - 2) * 3 := pow_succ 3 (P.k - 2)
        _ = 3 * N1 := mul_comm _ _
    have hcoeff_ge : ∀ i ∈ Finset.range N,
        (1 : ℚ) / P.wl * S i ≤
          (((P.w4 : ℚ) / P.wl * c (next4Idx P.k i) +
            (if i % 3 = 0 then (P.w34 : ℚ) / P.wl * min3Val N1 c (r1Idx P.k i) else 0) +
            (if i % 3 = 2 then (P.w32 : ℚ) / P.wl * min3Val N1 c (r3Idx P.k i) else 0)) - c i) * S i := by
      intro i hi; rw [Finset.mem_range] at hi
      refine mul_le_mul_of_nonneg_right ?_ (hS_nn i)
      have hsub_i := (hsub i hi).2.2
      have hsub_q : (P.wl : ℚ) * c i + 1 ≤
          (P.w4 : ℚ) * c (next4Idx P.k i) +
          (if i % 3 = 0 then (P.w34 : ℚ) * min3Val N1 c (r1Idx P.k i) else 0) +
          (if i % 3 = 2 then (P.w32 : ℚ) * min3Val N1 c (r3Idx P.k i) else 0) := by
        have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
        rcases hmod with hm | hm | hm <;> simp only [hm, ↓reduceIte, show ¬ (0 = 2) by decide,
          show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, show ¬ (2 = 0) by decide, add_zero] at hsub_i ⊢
        · have : ((P.wl * c i + 1 : ℕ) : ℚ) ≤ ((P.w4 * c (next4Idx P.k i) + P.w34 * min3Val N1 c (r1Idx P.k i) : ℕ) : ℚ) := by
            exact_mod_cast hsub_i
          push_cast at this; linarith only [this]
        · have : ((P.wl * c i + 1 : ℕ) : ℚ) ≤ ((P.w4 * c (next4Idx P.k i) : ℕ) : ℚ) := by exact_mod_cast hsub_i
          push_cast at this; linarith only [this]
        · have : ((P.wl * c i + 1 : ℕ) : ℚ) ≤ ((P.w4 * c (next4Idx P.k i) + P.w32 * min3Val N1 c (r3Idx P.k i) : ℕ) : ℚ) := by
            exact_mod_cast hsub_i
          push_cast at this; linarith only [this]
      have hdiv := div_le_div_of_nonneg_right hsub_q (le_of_lt hwl_q)
      have hwl_ne : (P.wl : ℚ) ≠ 0 := ne_of_gt hwl_q
      have hl : ((P.wl : ℚ) * c i + 1) / P.wl = (c i : ℚ) + 1 / P.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
      rw [hl] at hdiv
      have hmod : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
      rcases hmod with hm | hm | hm <;> simp only [hm, ↓reduceIte, show ¬ (0 = 2) by decide,
        show ¬ (1 = 0) by decide, show ¬ (1 = 2) by decide, show ¬ (2 = 0) by decide, add_zero] at hdiv ⊢
      · have hr : ((P.w4 : ℚ) * c (next4Idx P.k i) + (P.w34 : ℚ) * min3Val N1 c (r1Idx P.k i)) / P.wl =
            (P.w4 : ℚ) / P.wl * c (next4Idx P.k i) + (P.w34 : ℚ) / P.wl * min3Val N1 c (r1Idx P.k i) := by ring
        linarith only [hdiv, hr]
      · have hr : ((P.w4 : ℚ) * c (next4Idx P.k i)) / P.wl = (P.w4 : ℚ) / P.wl * c (next4Idx P.k i) := by ring
        linarith only [hdiv, hr]
      · have hr : ((P.w4 : ℚ) * c (next4Idx P.k i) + (P.w32 : ℚ) * min3Val N1 c (r3Idx P.k i)) / P.wl =
            (P.w4 : ℚ) / P.wl * c (next4Idx P.k i) + (P.w32 : ℚ) / P.wl * min3Val N1 c (r3Idx P.k i) := by ring
        linarith only [hdiv, hr]
    have hc_le_cmx : ∀ j < N, c j ≤ P.cmx := fun j hj => (hsub j hj).2.1
    have hmin_le_cmx : ∀ r < N1, min3Val N1 c r ≤ P.cmx := fun r hr =>
      le_trans (min_le_left _ _) (hc_le_cmx r (by rw [hN_eq]; omega))
    have hsum_pi : ∑ i ∈ Finset.range N, piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ ≤ piOne X := by
      have h3k_eq : 3 ^ P.k = 3 * N := by
        calc 3 ^ P.k = 3 ^ ((P.k - 1) + 1) := by congr 1; omega
          _ = 3 ^ (P.k - 1) * 3 := pow_succ 3 (P.k - 1)
          _ = 3 * N := mul_comm _ _
      have hfl_le : ⌊rho ^ M⌋₊ ≤ X := by rw [← Nat.floor_natCast (R := ℚ) X]; exact Nat.floor_mono hM_le
      have hmap : Finset.image (fun i : Fin N => (⟨3 * i.val + 2, by rw [h3k_eq]; omega⟩ : Fin (3 ^ P.k))) Finset.univ ⊆ Finset.univ :=
        Finset.subset_univ _
      have hsum_eq :
          ∑ i ∈ Finset.range N, piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ =
          ∑ r ∈ Finset.image (fun i : Fin N => (⟨3 * i.val + 2, by rw [h3k_eq]; omega⟩ : Fin (3 ^ P.k))) Finset.univ,
            piOneMod (3 ^ P.k) r.val ⌊rho ^ M⌋₊ := by
        rw [Finset.sum_image (fun i₁ _ i₂ _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega))]
        rw [Fin.sum_univ_eq_sum_range (fun i => piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊) N]
      rw [hsum_eq]
      exact le_trans (sum_piOneMod_le_piOne (3 ^ P.k) _ ⌊rho ^ M⌋₊) (piOne_mono hfl_le)
    have hsum_pi_q : ∑ i ∈ Finset.range N, (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) ≤ (piOne X : ℚ) := by
      exact_mod_cast hsum_pi
    have htail_ub :
        (∑ i ∈ Finset.range N, (P.d4 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx P.k i) : ℚ)) +
        (∑ i ∈ Finset.range N, if i % 3 = 0 then (P.d34 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (min3Val N1 c (r1Idx P.k i) : ℚ) else 0)
        ≤ ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (mu⁻¹) ^ M * piOne X := by
      have hcomb_i : ∀ i ∈ Finset.range N,
          ((P.d4 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx P.k i) : ℚ)) +
          (if i % 3 = 0 then (P.d34 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (min3Val N1 c (r1Idx P.k i) : ℚ) else 0)
          ≤ ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) := by
        intro i _
        have hc1 : (c (next4Idx P.k i) : ℚ) ≤ P.cmx := by exact_mod_cast hc_le_cmx _ (Nat.mod_lt _ hN_pos)
        have hm1 : (min3Val N1 c (r1Idx P.k i) : ℚ) ≤ P.cmx := by exact_mod_cast hmin_le_cmx _ (Nat.mod_lt _ hN1_pos)
        let qx : ℚ := (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)
        have hnn : 0 ≤ qx := by dsimp [qx]; positivity
        split_ifs
        · have h1 : (P.d4 : ℚ) * qx * (c (next4Idx P.k i) : ℚ) ≤ (P.d4 : ℚ) * qx * P.cmx :=
            mul_le_mul_of_nonneg_left hc1 (mul_nonneg (Nat.cast_nonneg _) hnn)
          have h2 : (P.d34 : ℚ) * qx * (min3Val N1 c (r1Idx P.k i) : ℚ) ≤ (P.d34 : ℚ) * qx * P.cmx :=
            mul_le_mul_of_nonneg_left hm1 (mul_nonneg (Nat.cast_nonneg _) hnn)
          have hL : (P.d4 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx P.k i) : ℚ) +
              (P.d34 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (min3Val N1 c (r1Idx P.k i) : ℚ) =
              (P.d4 : ℚ) * qx * (c (next4Idx P.k i) : ℚ) + (P.d34 : ℚ) * qx * (min3Val N1 c (r1Idx P.k i) : ℚ) := by dsimp [qx]; ring
          have hR : (P.d4 : ℚ) * qx * P.cmx + (P.d34 : ℚ) * qx * P.cmx =
              ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) := by dsimp [qx]; push_cast; ring
          rw [hL, ← hR]; exact add_le_add h1 h2
        · simp only [add_zero]
          have hd_le : (P.d4 : ℚ) ≤ ((P.d4 + P.d34 : ℕ) : ℚ) := by exact_mod_cast Nat.le_add_right P.d4 P.d34
          have h1 : (P.d4 : ℚ) * qx * (c (next4Idx P.k i) : ℚ) ≤ ((P.d4 + P.d34 : ℕ) : ℚ) * qx * P.cmx :=
            mul_le_mul (mul_le_mul_of_nonneg_right hd_le hnn) hc1 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hnn)
          have hL : (P.d4 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) * (c (next4Idx P.k i) : ℚ) =
              (P.d4 : ℚ) * qx * (c (next4Idx P.k i) : ℚ) := by dsimp [qx]; ring
          have hR : ((P.d4 + P.d34 : ℕ) : ℚ) * qx * P.cmx =
              ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) := by dsimp [qx]; ring
          rw [hL, ← hR]; exact h1
      rw [← Finset.sum_add_distrib]
      refine le_trans (Finset.sum_le_sum hcomb_i) ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_pi_q (by positivity)
    have hrearr :
        ∑ i ∈ Finset.range N,
          (((P.w4 : ℚ) / P.wl * c (next4Idx P.k i) +
            (if i % 3 = 0 then (P.w34 : ℚ) / P.wl * min3Val N1 c (r1Idx P.k i) else 0) +
            (if i % 3 = 2 then (P.w32 : ℚ) / P.wl * min3Val N1 c (r3Idx P.k i) else 0) - c i) * S i)
        = (∑ i ∈ Finset.range N,
            ((P.w4 : ℚ) / P.wl * S i - (P.d4 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) *
              (c (next4Idx P.k i) : ℚ))
          + (∑ i ∈ Finset.range N,
              if i % 3 = 0 then ((P.w34 : ℚ) / P.wl * S i - (P.d34 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ)) *
                (min3Val N1 c (r1Idx P.k i) : ℚ) else 0)
          + (∑ i ∈ Finset.range N,
              if i % 3 = 2 then ((P.w32 : ℚ) / P.wl * S i) * (min3Val N1 c (r3Idx P.k i) : ℚ) else 0)
          - (∑ i ∈ Finset.range N, (c i : ℚ) * S i)
          + ((∑ i ∈ Finset.range N, (P.d4 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) *
                (c (next4Idx P.k i) : ℚ)) +
             (∑ i ∈ Finset.range N, if i % 3 = 0 then (P.d34 : ℚ) * (mu⁻¹) ^ M * (piOneMod (3 ^ P.k) (3 * i + 2) ⌊rho ^ M⌋₊ : ℚ) *
                (min3Val N1 c (r1Idx P.k i) : ℚ) else 0)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    have hcomb_S :
        ∑ i ∈ Finset.range N, (1 : ℚ) / P.wl * S i ≤ ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (mu⁻¹) ^ M * piOne X := by
      have h1 := Finset.sum_le_sum hcoeff_ge
      rw [hrearr] at h1; linarith only [h1, htail_ub, htot]
    have hS0_lb : (mu⁻¹) ^ P.t0 ≤ S 0 := by
      have ht0_mem : P.t0 ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      have hterm_le : (mu⁻¹) ^ P.t0 * (piOneMod (3 ^ P.k) 2 ⌊rho ^ P.t0⌋₊ : ℚ) ≤ S 0 :=
        Finset.single_le_sum (f := fun t => (mu⁻¹) ^ t * (piOneMod (3 ^ P.k) (3 * 0 + 2) ⌊rho ^ t⌋₊ : ℚ))
          (fun _ _ => mul_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)) ht0_mem
      have h2_le_fl : 2 ≤ ⌊rho ^ P.t0⌋₊ := (Nat.le_floor_iff (pow_nonneg hrho_nn P.t0)).mpr ht0_ge2_q
      have hpi_q : (1 : ℚ) ≤ (piOneMod (3 ^ P.k) 2 ⌊rho ^ P.t0⌋₊ : ℚ) := by
        exact_mod_cast piOneMod_two_pos (by omega) h2_le_fl
      calc (mu⁻¹) ^ P.t0 = (mu⁻¹) ^ P.t0 * 1 := (mul_one _).symm
        _ ≤ (mu⁻¹) ^ P.t0 * (piOneMod (3 ^ P.k) 2 ⌊rho ^ P.t0⌋₊ : ℚ) :=
            mul_le_mul_of_nonneg_left hpi_q (pow_nonneg (by positivity) P.t0)
        _ ≤ S 0 := hterm_le
    have hS_sum_lb : (1 : ℚ) / P.wl * (mu⁻¹) ^ P.t0 ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / P.wl * S i := by
      have hstep1 : (1 : ℚ) / P.wl * (mu⁻¹) ^ P.t0 ≤ (1 : ℚ) / P.wl * S 0 :=
        mul_le_mul_of_nonneg_left hS0_lb (by positivity)
      have hstep2 : (1 : ℚ) / P.wl * S 0 ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / P.wl * S i :=
        Finset.single_le_sum (f := fun i => (1 : ℚ) / P.wl * S i)
          (fun i _ => mul_nonneg (by positivity) (hS_nn i)) (Finset.mem_range.mpr hN_pos)
      exact le_trans hstep1 hstep2
    have hbound := le_trans hS_sum_lb hcomb_S
    have hmuM_le : mu ^ M ≤ (P.wl : ℚ) * ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * mu ^ P.t0 * piOne X := by
      have hmul := mul_le_mul_of_nonneg_left hbound (mul_nonneg (mul_nonneg (le_of_lt hwl_q) (pow_nonneg (le_of_lt hmu_pos) M)) (pow_nonneg (le_of_lt hmu_pos) P.t0))
      have hwl_ne : (P.wl : ℚ) ≠ 0 := ne_of_gt hwl_q
      have hmu_ne : mu ≠ 0 := ne_of_gt hmu_pos
      have hL : (P.wl : ℚ) * mu ^ M * mu ^ P.t0 * (1 / P.wl * (mu⁻¹) ^ P.t0) = mu ^ M := by
        rw [inv_pow]; field_simp [hwl_ne, pow_ne_zero P.t0 hmu_ne]
      have hR : (P.wl : ℚ) * mu ^ M * mu ^ P.t0 * (((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (mu⁻¹) ^ M * piOne X) =
          (P.wl : ℚ) * ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * mu ^ P.t0 * piOne X := by
        rw [inv_pow]; field_simp [pow_ne_zero M hmu_ne]
      rw [hL, hR] at hmul; exact hmul
    have hmu_le_N : mu ≤ (P.muN : ℚ) := by
      dsimp [mu]; exact div_le_self (by positivity) (by exact_mod_cast hmuD_pos)
    have hmuM_le2 : mu ^ M ≤ ((P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0 : ℕ) : ℚ) * (piOne X : ℚ) := by
      have h1 : mu ^ P.t0 ≤ (P.muN : ℚ) ^ P.t0 := pow_le_pow_left₀ (le_of_lt hmu_pos) hmu_le_N P.t0
      have h2 : (P.wl : ℚ) * ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * mu ^ P.t0 * piOne X ≤
          (P.wl : ℚ) * ((P.d4 + P.d34 : ℕ) : ℚ) * P.cmx * (P.muN : ℚ) ^ P.t0 * piOne X := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (Nat.cast_nonneg _)
      simpa only [Nat.cast_mul, Nat.cast_pow] using le_trans hmuM_le h2
    have hpow_b : (mu ^ P.b) ^ M ≤ (((P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b : ℕ) : ℚ) * (piOne X : ℚ) ^ P.b := by
      rw [← pow_mul, mul_comm P.b M, pow_mul]
      have h := pow_le_pow_left₀ (pow_nonneg (le_of_lt hmu_pos) M) hmuM_le2 P.b
      rw [mul_pow] at h; push_cast at h ⊢; exact h
    have hX_pow_q : (X : ℚ) ^ P.a ≤ ((P.rhoN : ℚ) ^ P.a) * (rho ^ P.a) ^ M := by
      have hrho_le_N : rho ^ (M + 1) ≤ (P.rhoN : ℚ) * rho ^ M := by
        rw [pow_succ']
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hrho_nn M)
        dsimp [rho]; exact div_le_self (by positivity) (by exact_mod_cast hrhoD_pos)
      have hXa := pow_le_pow_left₀ (Nat.cast_nonneg X) (le_trans (le_of_lt hM_lt) hrho_le_N) P.a
      rw [mul_pow, ← pow_mul, mul_comm M P.a, pow_mul] at hXa; exact hXa
    have hmid : (rho ^ P.a) ^ M ≤ (mu ^ P.b) ^ M :=
      pow_le_pow_left₀ (pow_nonneg hrho_nn P.a) hrho_exp_le M
    have hfinal : (X : ℚ) ^ P.a ≤ ((P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b * (piOne X) ^ P.b : ℕ) : ℚ) := by
      have hle := le_trans hX_pow_q (mul_le_mul_of_nonneg_left (le_trans hmid hpow_b) (by positivity))
      simpa only [Nat.cast_mul, Nat.cast_pow, mul_assoc] using hle
    exact_mod_cast hfinal

/-- **Adaptive `KLMinTree` Pure-`ℕ` Power-Law Bound on `piOne` (with `r % 3 = 1` Elimination)**:
connects a sharded `(t0, t2)` certificate directly to `∃ C > 0, ∀ X ≥ 1, X ^ P.a ≤ C * (piOne X) ^ P.b`. -/
theorem piOne_pow_lower_bound_of_minTree_elim (P : KLParams) (t0 t2 : KLMinTree)
    (hok : P.ok = true)
    (hw4_le : P.w4 ≤ P.wl)
    (ht0_min : P.wl + 1 ≤ P.w4 * t0.minVal)
    (h0ok : t0.treeOk P.cmx (P.k - 2) = true)
    (h2ok : t2.treeOk P.cmx (P.k - 2) = true)
    (hchk0 : klMinCheckSub0 t0 t2 P.wl P.w4 P.w34 0 1 0 t0 = true)
    (hchk2 : klMinCheckSub2 t0 t2 P.wl P.w4 P.w32 0 1 0 t2 = true) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ P.a ≤ C * (piOne X) ^ P.b := by
  have hok' := hok
  simp only [KLParams.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk3, _⟩, _⟩, hd4⟩, _⟩, _⟩, _⟩, hrhoD_pos⟩, hrho_lt⟩,
    hmuD_pos⟩, hmu_lt⟩, hwl_pos⟩, hcmx⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  refine ⟨P.rhoN ^ P.a * (P.wl * (P.d4 + P.d34) * P.cmx * P.muN ^ P.t0) ^ P.b, ?_,
    piOne_pow_lower_bound_of_fn P (klMinWeight t0 t2 P.wl P.w4) hok
      (klMinElim_sub_sound P t0 t2 hk3 hwl_pos hw4_le ht0_min h0ok h2ok hchk0 hchk2)⟩
  exact Nat.mul_pos (Nat.pow_pos (by omega))
    (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwl_pos (by omega)) hcmx)
      (Nat.pow_pos (by omega))))

/-- **Adaptive `KLMinTree` `Real.rpow` Lower Bound on `piOne` (with `r % 3 = 1` Elimination)**. -/
theorem piOne_rpow_lower_bound_of_minTree_elim (P : KLParams) (t0 t2 : KLMinTree)
    (hok : P.ok = true)
    (hw4_le : P.w4 ≤ P.wl)
    (ht0_min : P.wl + 1 ≤ P.w4 * t0.minVal)
    (h0ok : t0.treeOk P.cmx (P.k - 2) = true)
    (h2ok : t2.treeOk P.cmx (P.k - 2) = true)
    (hchk0 : klMinCheckSub0 t0 t2 P.wl P.w4 P.w34 0 1 0 t0 = true)
    (hchk2 : klMinCheckSub2 t0 t2 P.wl P.w4 P.w32 0 1 0 t2 = true) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((P.a : ℝ) / (P.b : ℝ)) ≤ (piOne X : ℝ) := by
  have hok' := hok
  simp only [KLParams.ok, Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ha_pos⟩, hab⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rcases piOne_pow_lower_bound_of_minTree_elim P t0 t2 hok hw4_le ht0_min h0ok h2ok hchk0 hchk2 with ⟨C, hC, h⟩
  exact rpow_lower_bound_of_nat_pow_le (by omega) hC h

/-- Exponent-strengthening helper in pure `ℕ`: if `a' * b ≤ a * b'` (`a'/b' ≤ a/b`) then
`X ^ a ≤ C * (piOne X) ^ b` implies `X ^ a' ≤ C ^ b' * (piOne X) ^ b'`. -/
theorem piOne_pow_weaken_exp {a b a' b' C : ℕ} (hb : 0 < b) (hC : 0 < C)
    (hle : a' * b ≤ a * b')
    (h : ∀ X : ℕ, 1 ≤ X → X ^ a ≤ C * (piOne X) ^ b) :
    ∃ C' : ℕ, 0 < C' ∧ ∀ X : ℕ, 1 ≤ X → X ^ a' ≤ C' * (piOne X) ^ b' := by
  refine ⟨C ^ b', Nat.pow_pos hC, fun X hX => ?_⟩
  have hstep : (X ^ a') ^ b ≤ (C ^ b' * (piOne X) ^ b') ^ b := by
    calc (X ^ a') ^ b = X ^ (a' * b) := (pow_mul X a' b).symm
      _ ≤ X ^ (a * b') := Nat.pow_le_pow_right hX hle
      _ = (X ^ a) ^ b' := pow_mul X a b'
      _ ≤ (C * (piOne X) ^ b) ^ b' := Nat.pow_le_pow_left (h X hX) b'
      _ = C ^ b' * ((piOne X) ^ b) ^ b' := mul_pow C _ b'
      _ = C ^ b' * ((piOne X) ^ b') ^ b := by rw [← pow_mul, ← pow_mul, mul_comm b b']
      _ ≤ (C ^ b') ^ b * ((piOne X) ^ b') ^ b :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) (C ^ b'))
      _ = (C ^ b' * (piOne X) ^ b') ^ b := (mul_pow _ _ b).symm
  by_contra hgt
  have hlt : C ^ b' * (piOne X) ^ b' < X ^ a' := lt_of_not_ge hgt
  have hlt_pow : (C ^ b' * (piOne X) ^ b') ^ b < (X ^ a') ^ b := Nat.pow_lt_pow_left hlt (by omega)
  omega

end FunctionMellinEngine

end
