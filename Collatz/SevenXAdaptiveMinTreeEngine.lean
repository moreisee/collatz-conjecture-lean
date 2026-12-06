module

public import Collatz.Basic
public import Collatz.KrasikovLagariasDifferenceInequalitiesAndPiOneLowerBound
public import Collatz.FiveXSevenXFractalBasinAndThreeXMinusOneMultiBasinBounds
public import Collatz.UniversalBasinEightySixHundredthsAndFractalZeroOneDichotomies
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive-Depth Biorthogonal `π*`-AMR `7x + 1` Engine (`KLMinTree7`, `4/7` Depth-3 DAG Elimination)

This module provides a reusable, zero-`wt`-tree, adaptive-depth discrete-Mellin certificate engine
for the supercritical `7x + 1` map (`collatz7`) over LSB-first `7`-adic cylinder trees
(`KLMinTree7`) with exact `4/7 = 57.1%` depth-3 DAG algebraic elimination (`2 → 6 → 3 → 0`, `1 → 5`):

1. **§1 Adaptive `KLMinTree7` with Cached Subtree Minima and `l7` Leaf-7-Tuple Compression**:
   - `KLMinTree7` (`l v`, `l7 m v0 v1 v2 v3 v4 v5 v6`, `n m t0 t1 t2 t3 t4 t5 t6`) stores subtree
     minima at every internal node and packs full bottom 7-tuples into a single `l7` constructor.
   - `KLMinTree7.treeOk`, `treeOk_node`, `lookupMin`, `minVal_le_eval`, `eval_bounds`,
     `lookupMin_mod`, `lookupMin_mono_depth`, `lookupMin_le_eval`, and `eval_mod`.
2. **§2 Exact `4/7` Depth-3 DAG Elimination Over `(t0, t4, t5)` Only**:
   - Four of the seven residues mod `7` (`r % 7 ∈ {1, 2, 3, 6}`) have no odd-preimage term under
     `7x + 1` and form an acyclic depth-3 DAG (`1 → 5`, `2 → 6 → 3 → 0`) terminating strictly inside
     the 3 stored trees `(t0, t4, t5)`.
   - Defining `elim7 wl w8 v := (w8 * v - 1) / wl` eliminates all 4 subtrees from storage and
     leaf checking while automatically satisfying their state inequalities by Euclidean division.
   - First-order `Nat.ble` checkers `klMin7CheckSub0`, `klMin7CheckSub4`, `klMin7CheckSub5` with
     composable `_node` rules verify `(t0, t4, t5)` across modular shards.
3. **§3 Universal Backward-Closed `7x + 1` Discrete-Mellin Bridge**:
   - `sevenX_weighted_diff_ineq_pred` and `piPred7_pow_lower_bound_of_fn` lift any verified weight
     function at virtual level `P7.k` to ANY backward-closed predicate `P` under `collatz7`.
   - `piOne7_rpow_lower_bound_of_minTree7_elim`, `backwardTree7_rpow_lower_bound_of_minTree7_elim`,
     `orbit_invariant7_zero_one_of_minTree7_elim`, `divergentOrbit7_zero_one_of_minTree7_elim`,
     and `not_reachesOne7_zero_one_of_minTree7_elim` upgrade all `7x + 1` basin & zero-one laws.
-/

@[expose] public section

/-!
## 1. Adaptive `KLMinTree7` Representation, `treeOk`, and `lookupMin` Soundness
-/

/-- Adaptive-depth LSB-first `7`-adic Krasikov–Lagarias tree with cached subtree minima and
leaf-7-tuple compression (`l7`). -/
inductive KLMinTree7 where
  | l (v : ℕ)
  | l7 (m v0 v1 v2 v3 v4 v5 v6 : ℕ)
  | n (m : ℕ) (t0 t1 t2 t3 t4 t5 t6 : KLMinTree7)

/-- Cached subtree minimum at the root of a `KLMinTree7`. -/
def KLMinTree7.minVal : KLMinTree7 → ℕ
  | .l v => v
  | .l7 m _ _ _ _ _ _ _ => m
  | .n m _ _ _ _ _ _ _ => m

/-- LSB-first `7`-adic cylinder evaluation of a `KLMinTree7`. -/
def KLMinTree7.eval : KLMinTree7 → ℕ → ℕ
  | .l v, _ => v
  | .l7 _ v0 v1 v2 v3 v4 v5 v6, r =>
      match r % 7 with
      | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | _ => v6
  | .n _ t0 t1 t2 t3 t4 t5 t6, r =>
      match r % 7 with
      | 0 => t0.eval (r / 7)
      | 1 => t1.eval (r / 7)
      | 2 => t2.eval (r / 7)
      | 3 => t3.eval (r / 7)
      | 4 => t4.eval (r / 7)
      | 5 => t5.eval (r / 7)
      | _ => t6.eval (r / 7)

/-- Single-pass boolean verifier certifying `1 ≤ eval ≤ cmx`, valid cached subtree minima,
and maximum tree depth `≤ dMax`. -/
def KLMinTree7.treeOk (cmx : ℕ) : ℕ → KLMinTree7 → Bool
  | _, .l v => Nat.ble 1 v && Nat.ble v cmx
  | _ + 1, .l7 m v0 v1 v2 v3 v4 v5 v6 =>
      Nat.ble 1 m && Nat.ble m v0 && Nat.ble m v1 && Nat.ble m v2 && Nat.ble m v3 &&
      Nat.ble m v4 && Nat.ble m v5 && Nat.ble m v6 &&
      Nat.ble v0 cmx && Nat.ble v1 cmx && Nat.ble v2 cmx && Nat.ble v3 cmx &&
      Nat.ble v4 cmx && Nat.ble v5 cmx && Nat.ble v6 cmx
  | 0, .l7 _ _ _ _ _ _ _ _ => false
  | d + 1, .n m t0 t1 t2 t3 t4 t5 t6 =>
      Nat.ble m t0.minVal && Nat.ble m t1.minVal && Nat.ble m t2.minVal &&
      Nat.ble m t3.minVal && Nat.ble m t4.minVal && Nat.ble m t5.minVal && Nat.ble m t6.minVal &&
      t0.treeOk cmx d && t1.treeOk cmx d && t2.treeOk cmx d &&
      t3.treeOk cmx d && t4.treeOk cmx d && t5.treeOk cmx d && t6.treeOk cmx d
  | 0, .n _ _ _ _ _ _ _ _ => false

/-- Compositional node rule for `KLMinTree7.treeOk`. -/
theorem KLMinTree7.treeOk_node {cmx d m : ℕ} {t0 t1 t2 t3 t4 t5 t6 : KLMinTree7}
    (h0 : Nat.ble m t0.minVal = true) (h1 : Nat.ble m t1.minVal = true)
    (h2 : Nat.ble m t2.minVal = true) (h3 : Nat.ble m t3.minVal = true)
    (h4 : Nat.ble m t4.minVal = true) (h5 : Nat.ble m t5.minVal = true)
    (h6 : Nat.ble m t6.minVal = true)
    (ho0 : t0.treeOk cmx d = true) (ho1 : t1.treeOk cmx d = true)
    (ho2 : t2.treeOk cmx d = true) (ho3 : t3.treeOk cmx d = true)
    (ho4 : t4.treeOk cmx d = true) (ho5 : t5.treeOk cmx d = true)
    (ho6 : t6.treeOk cmx d = true) :
    (KLMinTree7.n m t0 t1 t2 t3 t4 t5 t6).treeOk cmx (d + 1) = true := by
  simp [KLMinTree7.treeOk, h0, h1, h2, h3, h4, h5, h6, ho0, ho1, ho2, ho3, ho4, ho5, ho6]

/-- Depth-bounded LSB-first minimum lookup (`0` modulo `7^d` arithmetic needed). -/
def KLMinTree7.lookupMin : ℕ → KLMinTree7 → ℕ → ℕ
  | _, .l v, _ => v
  | 0, .l7 m _ _ _ _ _ _ _, _ => m
  | _ + 1, .l7 _ v0 v1 v2 v3 v4 v5 v6, r =>
      match r % 7 with
      | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | _ => v6
  | 0, .n m _ _ _ _ _ _ _, _ => m
  | d + 1, .n _ t0 t1 t2 t3 t4 t5 t6, r =>
      match r % 7 with
      | 0 => lookupMin d t0 (r / 7)
      | 1 => lookupMin d t1 (r / 7)
      | 2 => lookupMin d t2 (r / 7)
      | 3 => lookupMin d t3 (r / 7)
      | 4 => lookupMin d t4 (r / 7)
      | 5 => lookupMin d t5 (r / 7)
      | _ => lookupMin d t6 (r / 7)

section KLMinTree7Lemmas

private theorem nat_le_of_ble7 {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem nat_div_mod_pow7 (r d : ℕ) : (r % 7 ^ (d + 1)) / 7 = (r / 7) % 7 ^ d := by
  have hpow : 7 ^ (d + 1) = 7 * 7 ^ d := by rw [pow_succ']
  rw [hpow]
  have h1 := Nat.mod_add_div r (7 * 7 ^ d)
  have h2 := Nat.mod_add_div (r / 7) (7 ^ d)
  have h3 := Nat.mod_add_div r 7
  have hdiv_eq : r / (7 * 7 ^ d) = (r / 7) / 7 ^ d := (Nat.div_div_eq_div_mul r 7 (7 ^ d)).symm
  have hq : r % (7 * 7 ^ d) = r % 7 + 7 * ((r / 7) % 7 ^ d) := by
    rw [hdiv_eq] at h1
    have hmul : 7 * 7 ^ d * (r / 7 / 7 ^ d) = 7 * (7 ^ d * (r / 7 / 7 ^ d)) := by ring
    omega
  rw [hq]
  have hr7 : r % 7 < 7 := Nat.mod_lt r (by decide)
  omega

private theorem nat_mod_pow7_mod7 (r d : ℕ) : (r % 7 ^ (d + 1)) % 7 = r % 7 := by
  have hd : 7 ∣ 7 ^ (d + 1) := ⟨7 ^ d, by rw [pow_succ']⟩
  exact Nat.mod_mod_of_dvd r hd

/-- Every cached subtree minimum lower-bounds all cylinder evaluations inside the subtree. -/
theorem KLMinTree7.minVal_le_eval {cmx d : ℕ} {t : KLMinTree7} (hok : t.treeOk cmx d = true) :
    ∀ r : ℕ, t.minVal ≤ t.eval r := by
  induction d generalizing t with
  | zero =>
      cases t with
      | l v => intro _; exact le_rfl
      | l7 _ _ _ _ _ _ _ _ => simp [KLMinTree7.treeOk] at hok
      | n _ _ _ _ _ _ _ _ => simp [KLMinTree7.treeOk] at hok
  | succ d ih =>
      cases t with
      | l v => intro _; exact le_rfl
      | l7 m v0 v1 v2 v3 v4 v5 v6 =>
          simp only [KLMinTree7.treeOk, Bool.and_eq_true] at hok
          intro r; dsimp only [KLMinTree7.minVal, KLMinTree7.eval]
          have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
          rcases hm with h | h | h | h | h | h | h <;> simp only [h]
          · exact nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.1.1.2
          · exact nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.1.2
          · exact nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.2
          · exact nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.2
          · exact nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.2
          · exact nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.2
          · exact nat_le_of_ble7 hok.1.1.1.1.1.1.1.2
      | n m t0 t1 t2 t3 t4 t5 t6 =>
          simp only [KLMinTree7.treeOk, Bool.and_eq_true] at hok
          intro r; dsimp only [KLMinTree7.minVal, KLMinTree7.eval]
          have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
          rcases hm with h | h | h | h | h | h | h <;> simp only [h]
          · exact le_trans (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.1.1) (ih hok.1.1.1.1.1.1.2 (r / 7))
          · exact le_trans (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.1.2) (ih hok.1.1.1.1.1.2 (r / 7))
          · exact le_trans (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.2) (ih hok.1.1.1.1.2 (r / 7))
          · exact le_trans (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.2) (ih hok.1.1.1.2 (r / 7))
          · exact le_trans (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.2) (ih hok.1.1.2 (r / 7))
          · exact le_trans (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.2) (ih hok.1.2 (r / 7))
          · exact le_trans (nat_le_of_ble7 hok.1.1.1.1.1.1.1.2) (ih hok.2 (r / 7))

/-- Every evaluation of a `treeOk` tree lies in `[1, cmx]`. -/
theorem KLMinTree7.eval_bounds {cmx d : ℕ} {t : KLMinTree7} (hok : t.treeOk cmx d = true) :
    ∀ r : ℕ, 1 ≤ t.eval r ∧ t.eval r ≤ cmx := by
  induction d generalizing t with
  | zero =>
      cases t with
      | l v =>
          simp only [KLMinTree7.treeOk, Bool.and_eq_true] at hok
          intro _; exact ⟨nat_le_of_ble7 hok.1, nat_le_of_ble7 hok.2⟩
      | l7 _ _ _ _ _ _ _ _ => simp [KLMinTree7.treeOk] at hok
      | n _ _ _ _ _ _ _ _ => simp [KLMinTree7.treeOk] at hok
  | succ d ih =>
      cases t with
      | l v =>
          simp only [KLMinTree7.treeOk, Bool.and_eq_true] at hok
          intro _; exact ⟨nat_le_of_ble7 hok.1, nat_le_of_ble7 hok.2⟩
      | l7 m v0 v1 v2 v3 v4 v5 v6 =>
          simp only [KLMinTree7.treeOk, Bool.and_eq_true] at hok
          have h1m : 1 ≤ m := nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.1.1.1
          intro r; dsimp only [KLMinTree7.eval]
          have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
          rcases hm with h | h | h | h | h | h | h <;> simp only [h]
          · exact ⟨le_trans h1m (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.1.1.2), nat_le_of_ble7 hok.1.1.1.1.1.1.2⟩
          · exact ⟨le_trans h1m (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.1.2), nat_le_of_ble7 hok.1.1.1.1.1.2⟩
          · exact ⟨le_trans h1m (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.2), nat_le_of_ble7 hok.1.1.1.1.2⟩
          · exact ⟨le_trans h1m (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.2), nat_le_of_ble7 hok.1.1.1.2⟩
          · exact ⟨le_trans h1m (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.2), nat_le_of_ble7 hok.1.1.2⟩
          · exact ⟨le_trans h1m (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.2), nat_le_of_ble7 hok.1.2⟩
          · exact ⟨le_trans h1m (nat_le_of_ble7 hok.1.1.1.1.1.1.1.2), nat_le_of_ble7 hok.2⟩
      | n m t0 t1 t2 t3 t4 t5 t6 =>
          simp only [KLMinTree7.treeOk, Bool.and_eq_true] at hok
          intro r; dsimp only [KLMinTree7.eval]
          have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
          rcases hm with h | h | h | h | h | h | h <;> simp only [h]
          · exact ih hok.1.1.1.1.1.1.2 (r / 7)
          · exact ih hok.1.1.1.1.1.2 (r / 7)
          · exact ih hok.1.1.1.1.2 (r / 7)
          · exact ih hok.1.1.1.2 (r / 7)
          · exact ih hok.1.1.2 (r / 7)
          · exact ih hok.1.2 (r / 7)
          · exact ih hok.2 (r / 7)

/-- `lookupMin d t r` depends only on `r % 7 ^ d`. -/
theorem KLMinTree7.lookupMin_mod (d : ℕ) (t : KLMinTree7) (r : ℕ) :
    t.lookupMin d (r % 7 ^ d) = t.lookupMin d r := by
  induction d generalizing t r with
  | zero => cases t <;> rfl
  | succ d ih =>
      cases t with
      | l v => rfl
      | l7 m v0 v1 v2 v3 v4 v5 v6 =>
          dsimp only [KLMinTree7.lookupMin]; rw [nat_mod_pow7_mod7]
      | n m t0 t1 t2 t3 t4 t5 t6 =>
          dsimp only [KLMinTree7.lookupMin]
          rw [nat_mod_pow7_mod7, nat_div_mod_pow7]
          have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
          rcases hm with h | h | h | h | h | h | h <;> simp only [h]
          · exact ih t0 (r / 7)
          · exact ih t1 (r / 7)
          · exact ih t2 (r / 7)
          · exact ih t3 (r / 7)
          · exact ih t4 (r / 7)
          · exact ih t5 (r / 7)
          · exact ih t6 (r / 7)

/-- `lookupMin d t` is invariant under congruence `mod 7 ^ d`. -/
theorem KLMinTree7.lookupMin_of_mod_eq {d r₁ r₂ : ℕ} (t : KLMinTree7)
    (h : r₁ % 7 ^ d = r₂ % 7 ^ d) : t.lookupMin d r₁ = t.lookupMin d r₂ := by
  rw [← KLMinTree7.lookupMin_mod d t r₁, h, KLMinTree7.lookupMin_mod d t r₂]

/-- Every cached root minimum lower-bounds `lookupMin d t r` for all `d, r`. -/
theorem KLMinTree7.minVal_le_lookupMin {cmx dMax : ℕ} {t : KLMinTree7}
    (hok : t.treeOk cmx dMax = true) : ∀ d r : ℕ, t.minVal ≤ t.lookupMin d r := by
  intro d
  induction d generalizing dMax t with
  | zero => intro r; cases t <;> exact le_rfl
  | succ d ih =>
      intro r
      cases t with
      | l v => exact le_rfl
      | l7 m v0 v1 v2 v3 v4 v5 v6 =>
          cases dMax with
          | zero => simp [KLMinTree7.treeOk] at hok
          | succ dMax =>
              simp only [KLMinTree7.treeOk, Bool.and_eq_true] at hok
              dsimp only [KLMinTree7.minVal, KLMinTree7.lookupMin]
              have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
              rcases hm with h | h | h | h | h | h | h <;> simp only [h]
              · exact nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.1.1.2
              · exact nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.1.2
              · exact nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.2
              · exact nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.2
              · exact nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.2
              · exact nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.2
              · exact nat_le_of_ble7 hok.1.1.1.1.1.1.1.2
      | n m t0 t1 t2 t3 t4 t5 t6 =>
          cases dMax with
          | zero => simp [KLMinTree7.treeOk] at hok
          | succ dMax =>
              simp only [KLMinTree7.treeOk, Bool.and_eq_true] at hok
              dsimp only [KLMinTree7.minVal, KLMinTree7.lookupMin]
              have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
              rcases hm with h | h | h | h | h | h | h <;> simp only [h]
              · exact le_trans (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.1.1) (ih hok.1.1.1.1.1.1.2 (r / 7))
              · exact le_trans (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.1.2) (ih hok.1.1.1.1.1.2 (r / 7))
              · exact le_trans (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.1.2) (ih hok.1.1.1.1.2 (r / 7))
              · exact le_trans (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.1.2) (ih hok.1.1.1.2 (r / 7))
              · exact le_trans (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.1.2) (ih hok.1.1.2 (r / 7))
              · exact le_trans (nat_le_of_ble7 hok.1.1.1.1.1.1.1.1.2) (ih hok.1.2 (r / 7))
              · exact le_trans (nat_le_of_ble7 hok.1.1.1.1.1.1.1.2) (ih hok.2 (r / 7))

/-- `lookupMin` is monotone increasing in depth `d` for any `treeOk` tree. -/
theorem KLMinTree7.lookupMin_mono_depth {cmx dMax : ℕ} {t : KLMinTree7}
    (hok : t.treeOk cmx dMax = true) :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → ∀ r : ℕ, t.lookupMin d₁ r ≤ t.lookupMin d₂ r := by
  intro d₁
  induction d₁ generalizing dMax t with
  | zero =>
      intro d₂ _ r
      have h0 : t.lookupMin 0 r = t.minVal := by cases t <;> rfl
      rw [h0]; exact KLMinTree7.minVal_le_lookupMin hok d₂ r
  | succ d₁ ih =>
      intro d₂ hle r
      cases d₂ with
      | zero => omega
      | succ d₂ =>
          cases t with
          | l v => exact le_rfl
          | l7 _ _ _ _ _ _ _ _ => exact le_rfl
          | n m t0 t1 t2 t3 t4 t5 t6 =>
              cases dMax with
              | zero => simp [KLMinTree7.treeOk] at hok
              | succ dMax =>
                  simp only [KLMinTree7.treeOk, Bool.and_eq_true] at hok
                  dsimp only [KLMinTree7.lookupMin]
                  have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
                  rcases hm with h | h | h | h | h | h | h <;> simp only [h]
                  · exact ih hok.1.1.1.1.1.1.2 (by omega) (r / 7)
                  · exact ih hok.1.1.1.1.1.2 (by omega) (r / 7)
                  · exact ih hok.1.1.1.1.2 (by omega) (r / 7)
                  · exact ih hok.1.1.1.2 (by omega) (r / 7)
                  · exact ih hok.1.1.2 (by omega) (r / 7)
                  · exact ih hok.1.2 (by omega) (r / 7)
                  · exact ih hok.2 (by omega) (r / 7)

/-- `lookupMin d t r` always lower-bounds `t.eval r` when `t` is `treeOk`. -/
theorem KLMinTree7.lookupMin_le_eval {cmx dMax : ℕ} {t : KLMinTree7}
    (hok : t.treeOk cmx dMax = true) : ∀ d r : ℕ, t.lookupMin d r ≤ t.eval r := by
  intro d
  induction d generalizing dMax t with
  | zero =>
      intro r
      have h0 : t.lookupMin 0 r = t.minVal := by cases t <;> rfl
      rw [h0]; exact KLMinTree7.minVal_le_eval hok r
  | succ d ih =>
      intro r
      cases t with
      | l v => exact le_rfl
      | l7 _ _ _ _ _ _ _ _ => exact le_rfl
      | n m t0 t1 t2 t3 t4 t5 t6 =>
          cases dMax with
          | zero => simp [KLMinTree7.treeOk] at hok
          | succ dMax =>
              simp only [KLMinTree7.treeOk, Bool.and_eq_true] at hok
              dsimp only [KLMinTree7.lookupMin, KLMinTree7.eval]
              have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
              rcases hm with h | h | h | h | h | h | h <;> simp only [h]
              · exact ih hok.1.1.1.1.1.1.2 (r / 7)
              · exact ih hok.1.1.1.1.1.2 (r / 7)
              · exact ih hok.1.1.1.1.2 (r / 7)
              · exact ih hok.1.1.1.2 (r / 7)
              · exact ih hok.1.1.2 (r / 7)
              · exact ih hok.1.2 (r / 7)
              · exact ih hok.2 (r / 7)

/-- `t.eval r` depends only on `r % 7 ^ dMax` whenever `t.treeOk cmx dMax = true`. -/
theorem KLMinTree7.eval_mod {cmx dMax : ℕ} {t : KLMinTree7} (hok : t.treeOk cmx dMax = true) :
    ∀ r : ℕ, t.eval (r % 7 ^ dMax) = t.eval r := by
  induction dMax generalizing t with
  | zero =>
      intro r; cases t with
      | l v => rfl
      | l7 _ _ _ _ _ _ _ _ => simp [KLMinTree7.treeOk] at hok
      | n _ _ _ _ _ _ _ _ => simp [KLMinTree7.treeOk] at hok
  | succ dMax ih =>
      intro r; cases t with
      | l v => rfl
      | l7 _ _ _ _ _ _ _ _ => dsimp only [KLMinTree7.eval]; rw [nat_mod_pow7_mod7]
      | n m t0 t1 t2 t3 t4 t5 t6 =>
          simp only [KLMinTree7.treeOk, Bool.and_eq_true] at hok
          dsimp only [KLMinTree7.eval]; rw [nat_mod_pow7_mod7, nat_div_mod_pow7]
          have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
          rcases hm with h | h | h | h | h | h | h <;> simp only [h]
          · exact ih hok.1.1.1.1.1.1.2 (r / 7)
          · exact ih hok.1.1.1.1.1.2 (r / 7)
          · exact ih hok.1.1.1.1.2 (r / 7)
          · exact ih hok.1.1.1.2 (r / 7)
          · exact ih hok.1.1.2 (r / 7)
          · exact ih hok.1.2 (r / 7)
          · exact ih hok.2 (r / 7)

end KLMinTree7Lemmas

/-!
## 2. Exact `4/7` Depth-3 DAG Algebraic Elimination (`2 → 6 → 3 → 0`, `1 → 5`) & Composable Checkers
-/

/-- One algebraic elimination step `v ↦ (w8 * v - 1) / wl`. -/
def elim7Step (wl w8 v : ℕ) : ℕ := (w8 * v - 1) / wl

/-- Minimum of seven natural numbers. -/
def min7Nat (a b c d e f g : ℕ) : ℕ :=
  min a (min b (min c (min d (min e (min f g)))))

/-- Virtual `7`-adic weight function on `ℕ` reconstructed from ONLY `(t0, t4, t5)` via exact
`4/7` depth-3 DAG elimination (`1 → 5`, `2 → 6 → 3 → 0`). -/
def klMin7Weight (t0 t4 t5 : KLMinTree7) (wl w8 : ℕ) (i : ℕ) : ℕ :=
  let q := i / 7
  match i % 7 with
  | 0 => t0.eval q
  | 1 => elim7Step wl w8 (t5.eval (8 * q + 1))
  | 2 => elim7Step wl w8 (elim7Step wl w8 (elim7Step wl w8 (t0.eval (512 * q + 188))))
  | 3 => elim7Step wl w8 (t0.eval (8 * q + 4))
  | 4 => t4.eval q
  | 5 => t5.eval q
  | _ => elim7Step wl w8 (elim7Step wl w8 (t0.eval (64 * q + 60)))

/-- Depth-bounded eliminated minimum lookup matching `klMin7Weight` at precision `7 ^ d`. -/
def klMin7LookupElim (t0 t4 t5 : KLMinTree7) (wl w8 : ℕ) : ℕ → ℕ → ℕ
  | 0, _ =>
      let e01 := elim7Step wl w8 t0.minVal
      let e02 := elim7Step wl w8 e01
      let e03 := elim7Step wl w8 e02
      let e51 := elim7Step wl w8 t5.minVal
      min7Nat t0.minVal e51 e03 e01 t4.minVal t5.minVal e02
  | d + 1, r =>
      let q := r / 7
      match r % 7 with
      | 0 => t0.lookupMin d q
      | 1 => elim7Step wl w8 (t5.lookupMin d (8 * q + 1))
      | 2 => elim7Step wl w8 (elim7Step wl w8 (elim7Step wl w8 (t0.lookupMin d (512 * q + 188))))
      | 3 => elim7Step wl w8 (t0.lookupMin d (8 * q + 4))
      | 4 => t4.lookupMin d q
      | 5 => t5.lookupMin d q
      | _ => elim7Step wl w8 (elim7Step wl w8 (t0.lookupMin d (64 * q + 60)))

/-- Leaf checker for `i ≡ 0 (mod 7)` (`i = 7*q`). -/
def klMin7Leaf0 (t0 t4 t5 : KLMinTree7) (wl w8 w7_8 : ℕ) (d q v : ℕ) : Bool :=
  Nat.ble (wl * v + 1)
    (w8 * t4.lookupMin d (8 * q) + w7_8 * klMin7LookupElim t0 t4 t5 wl w8 d (8 * q))

/-- Leaf checker for `i ≡ 4 (mod 7)` (`i = 7*q + 4`; `nxt` lands in eliminated `1 → 5`). -/
def klMin7Leaf4 (t0 t4 t5 : KLMinTree7) (wl w8 w7_4 : ℕ) (d q v : ℕ) : Bool :=
  Nat.ble (wl * v + 1)
    (w8 * elim7Step wl w8 (t5.lookupMin d (64 * q + 41)) +
      w7_4 * klMin7LookupElim t0 t4 t5 wl w8 d (4 * q + 2))

/-- Leaf checker for `i ≡ 5 (mod 7)` (`i = 7*q + 5`; `nxt` lands in eliminated `2 → 6 → 3 → 0`). -/
def klMin7Leaf5 (t0 t4 t5 : KLMinTree7) (wl w8 w7_2 : ℕ) (d q v : ℕ) : Bool :=
  Nat.ble (wl * v + 1)
    (w8 * elim7Step wl w8 (elim7Step wl w8 (elim7Step wl w8 (t0.lookupMin d (4096 * q + 3260)))) +
      w7_2 * klMin7LookupElim t0 t4 t5 wl w8 d (2 * q + 1))

/-- Generic adaptive `7`-ary tree checker used for unified soundness proof. -/
def klMin7CheckSub (leafOk : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → KLMinTree7 → Bool
  | d, q, _, .l v => leafOk d q v
  | d, q, p7, .l7 _ v0 v1 v2 v3 v4 v5 v6 =>
      let d1 := d + 1
      leafOk d1 q v0 &&
      leafOk d1 (q + p7) v1 &&
      leafOk d1 (q + 2 * p7) v2 &&
      leafOk d1 (q + 3 * p7) v3 &&
      leafOk d1 (q + 4 * p7) v4 &&
      leafOk d1 (q + 5 * p7) v5 &&
      leafOk d1 (q + 6 * p7) v6
  | d, q, p7, .n _ s0 s1 s2 s3 s4 s5 s6 =>
      let d1 := d + 1
      let p7' := 7 * p7
      klMin7CheckSub leafOk d1 q p7' s0 &&
      klMin7CheckSub leafOk d1 (q + p7) p7' s1 &&
      klMin7CheckSub leafOk d1 (q + 2 * p7) p7' s2 &&
      klMin7CheckSub leafOk d1 (q + 3 * p7) p7' s3 &&
      klMin7CheckSub leafOk d1 (q + 4 * p7) p7' s4 &&
      klMin7CheckSub leafOk d1 (q + 5 * p7) p7' s5 &&
      klMin7CheckSub leafOk d1 (q + 6 * p7) p7' s6

/-- First-order adaptive subtree checker for `t0` (`i ≡ 0 (mod 7)`). -/
def klMin7CheckSub0 (t0 t4 t5 : KLMinTree7) (wl w8 w7_8 : ℕ) :
    ℕ → ℕ → ℕ → KLMinTree7 → Bool
  | d, q, _, .l v => klMin7Leaf0 t0 t4 t5 wl w8 w7_8 d q v
  | d, q, p7, .l7 _ v0 v1 v2 v3 v4 v5 v6 =>
      let d1 := d + 1
      klMin7Leaf0 t0 t4 t5 wl w8 w7_8 d1 q v0 &&
      klMin7Leaf0 t0 t4 t5 wl w8 w7_8 d1 (q + p7) v1 &&
      klMin7Leaf0 t0 t4 t5 wl w8 w7_8 d1 (q + 2 * p7) v2 &&
      klMin7Leaf0 t0 t4 t5 wl w8 w7_8 d1 (q + 3 * p7) v3 &&
      klMin7Leaf0 t0 t4 t5 wl w8 w7_8 d1 (q + 4 * p7) v4 &&
      klMin7Leaf0 t0 t4 t5 wl w8 w7_8 d1 (q + 5 * p7) v5 &&
      klMin7Leaf0 t0 t4 t5 wl w8 w7_8 d1 (q + 6 * p7) v6
  | d, q, p7, .n _ s0 s1 s2 s3 s4 s5 s6 =>
      let d1 := d + 1; let p7' := 7 * p7
      klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 d1 q p7' s0 &&
      klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 d1 (q + p7) p7' s1 &&
      klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 d1 (q + 2 * p7) p7' s2 &&
      klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 d1 (q + 3 * p7) p7' s3 &&
      klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 d1 (q + 4 * p7) p7' s4 &&
      klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 d1 (q + 5 * p7) p7' s5 &&
      klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 d1 (q + 6 * p7) p7' s6

/-- First-order adaptive subtree checker for `t4` (`i ≡ 4 (mod 7)`). -/
def klMin7CheckSub4 (t0 t4 t5 : KLMinTree7) (wl w8 w7_4 : ℕ) :
    ℕ → ℕ → ℕ → KLMinTree7 → Bool
  | d, q, _, .l v => klMin7Leaf4 t0 t4 t5 wl w8 w7_4 d q v
  | d, q, p7, .l7 _ v0 v1 v2 v3 v4 v5 v6 =>
      let d1 := d + 1
      klMin7Leaf4 t0 t4 t5 wl w8 w7_4 d1 q v0 &&
      klMin7Leaf4 t0 t4 t5 wl w8 w7_4 d1 (q + p7) v1 &&
      klMin7Leaf4 t0 t4 t5 wl w8 w7_4 d1 (q + 2 * p7) v2 &&
      klMin7Leaf4 t0 t4 t5 wl w8 w7_4 d1 (q + 3 * p7) v3 &&
      klMin7Leaf4 t0 t4 t5 wl w8 w7_4 d1 (q + 4 * p7) v4 &&
      klMin7Leaf4 t0 t4 t5 wl w8 w7_4 d1 (q + 5 * p7) v5 &&
      klMin7Leaf4 t0 t4 t5 wl w8 w7_4 d1 (q + 6 * p7) v6
  | d, q, p7, .n _ s0 s1 s2 s3 s4 s5 s6 =>
      let d1 := d + 1; let p7' := 7 * p7
      klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 d1 q p7' s0 &&
      klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 d1 (q + p7) p7' s1 &&
      klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 d1 (q + 2 * p7) p7' s2 &&
      klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 d1 (q + 3 * p7) p7' s3 &&
      klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 d1 (q + 4 * p7) p7' s4 &&
      klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 d1 (q + 5 * p7) p7' s5 &&
      klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 d1 (q + 6 * p7) p7' s6

/-- First-order adaptive subtree checker for `t5` (`i ≡ 5 (mod 7)`). -/
def klMin7CheckSub5 (t0 t4 t5 : KLMinTree7) (wl w8 w7_2 : ℕ) :
    ℕ → ℕ → ℕ → KLMinTree7 → Bool
  | d, q, _, .l v => klMin7Leaf5 t0 t4 t5 wl w8 w7_2 d q v
  | d, q, p7, .l7 _ v0 v1 v2 v3 v4 v5 v6 =>
      let d1 := d + 1
      klMin7Leaf5 t0 t4 t5 wl w8 w7_2 d1 q v0 &&
      klMin7Leaf5 t0 t4 t5 wl w8 w7_2 d1 (q + p7) v1 &&
      klMin7Leaf5 t0 t4 t5 wl w8 w7_2 d1 (q + 2 * p7) v2 &&
      klMin7Leaf5 t0 t4 t5 wl w8 w7_2 d1 (q + 3 * p7) v3 &&
      klMin7Leaf5 t0 t4 t5 wl w8 w7_2 d1 (q + 4 * p7) v4 &&
      klMin7Leaf5 t0 t4 t5 wl w8 w7_2 d1 (q + 5 * p7) v5 &&
      klMin7Leaf5 t0 t4 t5 wl w8 w7_2 d1 (q + 6 * p7) v6
  | d, q, p7, .n _ s0 s1 s2 s3 s4 s5 s6 =>
      let d1 := d + 1; let p7' := 7 * p7
      klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 d1 q p7' s0 &&
      klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 d1 (q + p7) p7' s1 &&
      klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 d1 (q + 2 * p7) p7' s2 &&
      klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 d1 (q + 3 * p7) p7' s3 &&
      klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 d1 (q + 4 * p7) p7' s4 &&
      klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 d1 (q + 5 * p7) p7' s5 &&
      klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 d1 (q + 6 * p7) p7' s6

/-- Compositional node rule for `klMin7CheckSub0`. -/
theorem klMin7CheckSub0_node {t0 t4 t5 : KLMinTree7} {wl w8 w7_8 d q p7 m : ℕ}
    {s0 s1 s2 s3 s4 s5 s6 : KLMinTree7}
    (h0 : klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 (d + 1) q (7 * p7) s0 = true)
    (h1 : klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 (d + 1) (q + p7) (7 * p7) s1 = true)
    (h2 : klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 (d + 1) (q + 2 * p7) (7 * p7) s2 = true)
    (h3 : klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 (d + 1) (q + 3 * p7) (7 * p7) s3 = true)
    (h4 : klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 (d + 1) (q + 4 * p7) (7 * p7) s4 = true)
    (h5 : klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 (d + 1) (q + 5 * p7) (7 * p7) s5 = true)
    (h6 : klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 (d + 1) (q + 6 * p7) (7 * p7) s6 = true) :
    klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 d q p7 (.n m s0 s1 s2 s3 s4 s5 s6) = true := by
  simp [klMin7CheckSub0, h0, h1, h2, h3, h4, h5, h6]

/-- Compositional node rule for `klMin7CheckSub4`. -/
theorem klMin7CheckSub4_node {t0 t4 t5 : KLMinTree7} {wl w8 w7_4 d q p7 m : ℕ}
    {s0 s1 s2 s3 s4 s5 s6 : KLMinTree7}
    (h0 : klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 (d + 1) q (7 * p7) s0 = true)
    (h1 : klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 (d + 1) (q + p7) (7 * p7) s1 = true)
    (h2 : klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 (d + 1) (q + 2 * p7) (7 * p7) s2 = true)
    (h3 : klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 (d + 1) (q + 3 * p7) (7 * p7) s3 = true)
    (h4 : klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 (d + 1) (q + 4 * p7) (7 * p7) s4 = true)
    (h5 : klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 (d + 1) (q + 5 * p7) (7 * p7) s5 = true)
    (h6 : klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 (d + 1) (q + 6 * p7) (7 * p7) s6 = true) :
    klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 d q p7 (.n m s0 s1 s2 s3 s4 s5 s6) = true := by
  simp [klMin7CheckSub4, h0, h1, h2, h3, h4, h5, h6]

/-- Compositional node rule for `klMin7CheckSub5`. -/
theorem klMin7CheckSub5_node {t0 t4 t5 : KLMinTree7} {wl w8 w7_2 d q p7 m : ℕ}
    {s0 s1 s2 s3 s4 s5 s6 : KLMinTree7}
    (h0 : klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 (d + 1) q (7 * p7) s0 = true)
    (h1 : klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 (d + 1) (q + p7) (7 * p7) s1 = true)
    (h2 : klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 (d + 1) (q + 2 * p7) (7 * p7) s2 = true)
    (h3 : klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 (d + 1) (q + 3 * p7) (7 * p7) s3 = true)
    (h4 : klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 (d + 1) (q + 4 * p7) (7 * p7) s4 = true)
    (h5 : klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 (d + 1) (q + 5 * p7) (7 * p7) s5 = true)
    (h6 : klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 (d + 1) (q + 6 * p7) (7 * p7) s6 = true) :
    klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 d q p7 (.n m s0 s1 s2 s3 s4 s5 s6) = true := by
  simp [klMin7CheckSub5, h0, h1, h2, h3, h4, h5, h6]

section KLMin7ElimSoundness

private theorem elim7Step_mono {wl w8 x y : ℕ} (h : x ≤ y) :
    elim7Step wl w8 x ≤ elim7Step wl w8 y :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left w8 h) 1)

private theorem elim7Step_le_self {wl w8 v : ℕ} (_hwl : 0 < wl) (hle : w8 ≤ wl) :
    elim7Step wl w8 v ≤ v := by
  unfold elim7Step
  refine Nat.div_le_of_le_mul ?_
  calc w8 * v - 1 ≤ w8 * v := Nat.sub_le _ _
    _ ≤ wl * v := Nat.mul_le_mul_right v hle

private theorem elim7Step_step_ineq {wl w8 v : ℕ} (hwl : 0 < wl) (hpos : 1 ≤ elim7Step wl w8 v) :
    wl * elim7Step wl w8 v + 1 ≤ w8 * v := by
  unfold elim7Step at hpos ⊢
  have hge : wl ≤ w8 * v - 1 := by
    have := (Nat.le_div_iff_mul_le hwl).mp hpos; omega
  have h1 : 1 ≤ w8 * v := by omega
  have hdiv := Nat.mul_div_le (w8 * v - 1) wl
  omega

private theorem mod_pow7_congr_affine {a b x y d : ℕ} (h : x % 7 ^ d = y % 7 ^ d) :
    (a * x + b) % 7 ^ d = (a * y + b) % 7 ^ d := by
  calc (a * x + b) % 7 ^ d
      = ((a * x) % 7 ^ d + b % 7 ^ d) % 7 ^ d := Nat.add_mod _ _ _
    _ = ((a * (x % 7 ^ d)) % 7 ^ d + b % 7 ^ d) % 7 ^ d := by rw [Nat.mul_mod_mod]
    _ = ((a * (y % 7 ^ d)) % 7 ^ d + b % 7 ^ d) % 7 ^ d := by rw [h]
    _ = ((a * y) % 7 ^ d + b % 7 ^ d) % 7 ^ d := by rw [Nat.mul_mod_mod]
    _ = (a * y + b) % 7 ^ d := (Nat.add_mod _ _ _).symm

/-- `klMin7LookupElim` depends only on `r % 7 ^ d`. -/
theorem klMin7LookupElim_mod (t0 t4 t5 : KLMinTree7) (wl w8 d r : ℕ) :
    klMin7LookupElim t0 t4 t5 wl w8 d (r % 7 ^ d) = klMin7LookupElim t0 t4 t5 wl w8 d r := by
  cases d with
  | zero => rfl
  | succ d =>
      dsimp only [klMin7LookupElim]
      rw [nat_mod_pow7_mod7, nat_div_mod_pow7]
      have hcon : ((r / 7) % 7 ^ d) % 7 ^ d = (r / 7) % 7 ^ d := Nat.mod_mod _ _
      have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
      rcases hm with h | h | h | h | h | h | h <;> simp only [h]
      · exact KLMinTree7.lookupMin_mod d t0 (r / 7)
      · rw [KLMinTree7.lookupMin_of_mod_eq t5 (mod_pow7_congr_affine hcon)]
      · rw [KLMinTree7.lookupMin_of_mod_eq t0 (mod_pow7_congr_affine hcon)]
      · rw [KLMinTree7.lookupMin_of_mod_eq t0 (mod_pow7_congr_affine hcon)]
      · exact KLMinTree7.lookupMin_mod d t4 (r / 7)
      · exact KLMinTree7.lookupMin_mod d t5 (r / 7)
      · rw [KLMinTree7.lookupMin_of_mod_eq t0 (mod_pow7_congr_affine hcon)]

/-- `klMin7LookupElim` is invariant under congruence `mod 7 ^ d`. -/
theorem klMin7LookupElim_of_mod_eq (t0 t4 t5 : KLMinTree7) (wl w8 : ℕ) {d r₁ r₂ : ℕ}
    (h : r₁ % 7 ^ d = r₂ % 7 ^ d) :
    klMin7LookupElim t0 t4 t5 wl w8 d r₁ = klMin7LookupElim t0 t4 t5 wl w8 d r₂ := by
  rw [← klMin7LookupElim_mod t0 t4 t5 wl w8 d r₁, h, klMin7LookupElim_mod t0 t4 t5 wl w8 d r₂]

/-- `klMin7LookupElim` lower-bounds `klMin7Weight` for all `d, r`. -/
theorem klMin7LookupElim_le_weight {cmx dMax : ℕ} {t0 t4 t5 : KLMinTree7}
    (h0 : t0.treeOk cmx dMax = true) (h4 : t4.treeOk cmx dMax = true)
    (h5 : t5.treeOk cmx dMax = true) (wl w8 d r : ℕ) :
    klMin7LookupElim t0 t4 t5 wl w8 d r ≤ klMin7Weight t0 t4 t5 wl w8 r := by
  cases d with
  | zero =>
      dsimp only [klMin7LookupElim, klMin7Weight, min7Nat]
      have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
      rcases hm with h | h | h | h | h | h | h <;> simp only [h]
      · exact le_trans (min_le_left _ _) (KLMinTree7.minVal_le_eval h0 _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
          (elim7Step_mono (KLMinTree7.minVal_le_eval h5 _)))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
          (elim7Step_mono (elim7Step_mono (elim7Step_mono (KLMinTree7.minVal_le_eval h0 _))))))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_left _ _) (elim7Step_mono (KLMinTree7.minVal_le_eval h0 _)))))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (KLMinTree7.minVal_le_eval h4 _)))))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
            (KLMinTree7.minVal_le_eval h5 _))))))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
            (elim7Step_mono (elim7Step_mono (KLMinTree7.minVal_le_eval h0 _))))))))
  | succ d =>
      dsimp only [klMin7LookupElim, klMin7Weight]
      have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
      rcases hm with h | h | h | h | h | h | h <;> simp only [h]
      · exact KLMinTree7.lookupMin_le_eval h0 d _
      · exact elim7Step_mono (KLMinTree7.lookupMin_le_eval h5 d _)
      · exact elim7Step_mono (elim7Step_mono (elim7Step_mono (KLMinTree7.lookupMin_le_eval h0 d _)))
      · exact elim7Step_mono (KLMinTree7.lookupMin_le_eval h0 d _)
      · exact KLMinTree7.lookupMin_le_eval h4 d _
      · exact KLMinTree7.lookupMin_le_eval h5 d _
      · exact elim7Step_mono (elim7Step_mono (KLMinTree7.lookupMin_le_eval h0 d _))

/-- `klMin7LookupElim` is monotone increasing in depth `d`. -/
theorem klMin7LookupElim_mono_depth {cmx dMax : ℕ} {t0 t4 t5 : KLMinTree7}
    (h0 : t0.treeOk cmx dMax = true) (h4 : t4.treeOk cmx dMax = true)
    (h5 : t5.treeOk cmx dMax = true) (wl w8 : ℕ) {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (r : ℕ) :
    klMin7LookupElim t0 t4 t5 wl w8 d₁ r ≤ klMin7LookupElim t0 t4 t5 wl w8 d₂ r := by
  cases d₁ with
  | zero =>
      cases d₂ with
      | zero => exact le_rfl
      | succ d₂ =>
          dsimp only [klMin7LookupElim, min7Nat]
          have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
          rcases hm with h | h | h | h | h | h | h <;> simp only [h]
          · exact le_trans (min_le_left _ _) (KLMinTree7.minVal_le_lookupMin h0 d₂ _)
          · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
              (elim7Step_mono (KLMinTree7.minVal_le_lookupMin h5 d₂ _)))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
              (elim7Step_mono (elim7Step_mono (elim7Step_mono (KLMinTree7.minVal_le_lookupMin h0 d₂ _))))))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
              (le_trans (min_le_left _ _) (elim7Step_mono (KLMinTree7.minVal_le_lookupMin h0 d₂ _)))))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
              (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (KLMinTree7.minVal_le_lookupMin h4 d₂ _)))))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
              (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
                (KLMinTree7.minVal_le_lookupMin h5 d₂ _))))))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
              (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
                (elim7Step_mono (elim7Step_mono (KLMinTree7.minVal_le_lookupMin h0 d₂ _))))))))
  | succ d₁ =>
      cases d₂ with
      | zero => omega
      | succ d₂ =>
          dsimp only [klMin7LookupElim]
          have hle' : d₁ ≤ d₂ := by omega
          have hm : r % 7 = 0 ∨ r % 7 = 1 ∨ r % 7 = 2 ∨ r % 7 = 3 ∨ r % 7 = 4 ∨ r % 7 = 5 ∨ r % 7 = 6 := by omega
          rcases hm with h | h | h | h | h | h | h <;> simp only [h]
          · exact KLMinTree7.lookupMin_mono_depth h0 hle' _
          · exact elim7Step_mono (KLMinTree7.lookupMin_mono_depth h5 hle' _)
          · exact elim7Step_mono (elim7Step_mono (elim7Step_mono (KLMinTree7.lookupMin_mono_depth h0 hle' _)))
          · exact elim7Step_mono (KLMinTree7.lookupMin_mono_depth h0 hle' _)
          · exact KLMinTree7.lookupMin_mono_depth h4 hle' _
          · exact KLMinTree7.lookupMin_mono_depth h5 hle' _
          · exact elim7Step_mono (elim7Step_mono (KLMinTree7.lookupMin_mono_depth h0 hle' _))

/-- `klMin7Weight` depends only on `i % 7 ^ (dMax + 1)` when all 3 stored subtrees have depth `≤ dMax`. -/
theorem klMin7Weight_mod {cmx dMax : ℕ} {t0 t4 t5 : KLMinTree7}
    (h0 : t0.treeOk cmx dMax = true) (h4 : t4.treeOk cmx dMax = true)
    (h5 : t5.treeOk cmx dMax = true) (wl w8 i : ℕ) :
    klMin7Weight t0 t4 t5 wl w8 (i % 7 ^ (dMax + 1)) = klMin7Weight t0 t4 t5 wl w8 i := by
  dsimp only [klMin7Weight]
  rw [nat_mod_pow7_mod7, nat_div_mod_pow7]
  have hcon : ((i / 7) % 7 ^ dMax) % 7 ^ dMax = (i / 7) % 7 ^ dMax := Nat.mod_mod _ _
  have heval_con : ∀ {t : KLMinTree7}, t.treeOk cmx dMax = true → ∀ a b,
      t.eval (a * ((i / 7) % 7 ^ dMax) + b) = t.eval (a * (i / 7) + b) := by
    intro t ht a b
    rw [← KLMinTree7.eval_mod ht, mod_pow7_congr_affine hcon, KLMinTree7.eval_mod ht]
  have hm : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
  rcases hm with h | h | h | h | h | h | h <;> simp only [h]
  · exact KLMinTree7.eval_mod h0 (i / 7)
  · rw [heval_con h5 8 1]
  · rw [heval_con h0 512 188]
  · rw [heval_con h0 8 4]
  · exact KLMinTree7.eval_mod h4 (i / 7)
  · exact KLMinTree7.eval_mod h5 (i / 7)
  · rw [heval_con h0 64 60]

/-- Uniform `[1, cmx]` bounds on `klMin7Weight` across all 7 residues mod `7` (including the 4 eliminated branches). -/
theorem klMin7Weight_bounds {cmx dMax wl w8 : ℕ} {t0 t4 t5 : KLMinTree7}
    (h0 : t0.treeOk cmx dMax = true) (h4 : t4.treeOk cmx dMax = true)
    (h5 : t5.treeOk cmx dMax = true)
    (hwl : 0 < wl) (hw8_le : w8 ≤ wl)
    (hmin5 : 1 ≤ elim7Step wl w8 t5.minVal)
    (hmin0 : 1 ≤ elim7Step wl w8 (elim7Step wl w8 (elim7Step wl w8 t0.minVal))) :
    ∀ i : ℕ, 1 ≤ klMin7Weight t0 t4 t5 wl w8 i ∧ klMin7Weight t0 t4 t5 wl w8 i ≤ cmx := by
  intro i
  have he1 : ∀ v, elim7Step wl w8 v ≤ v := fun v => elim7Step_le_self hwl hw8_le
  have hmin0_2 : 1 ≤ elim7Step wl w8 (elim7Step wl w8 t0.minVal) := le_trans hmin0 (he1 _)
  have hmin0_1 : 1 ≤ elim7Step wl w8 t0.minVal := le_trans hmin0_2 (he1 _)
  dsimp only [klMin7Weight]
  have hm : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
  rcases hm with h | h | h | h | h | h | h <;> simp only [h]
  · exact KLMinTree7.eval_bounds h0 _
  · exact ⟨le_trans hmin5 (elim7Step_mono (KLMinTree7.minVal_le_eval h5 _)),
      le_trans (he1 _) (KLMinTree7.eval_bounds h5 _).2⟩
  · exact ⟨le_trans hmin0 (elim7Step_mono (elim7Step_mono (elim7Step_mono (KLMinTree7.minVal_le_eval h0 _)))),
      le_trans (he1 _) (le_trans (he1 _) (le_trans (he1 _) (KLMinTree7.eval_bounds h0 _).2))⟩
  · exact ⟨le_trans hmin0_1 (elim7Step_mono (KLMinTree7.minVal_le_eval h0 _)),
      le_trans (he1 _) (KLMinTree7.eval_bounds h0 _).2⟩
  · exact KLMinTree7.eval_bounds h4 _
  · exact KLMinTree7.eval_bounds h5 _
  · exact ⟨le_trans hmin0_2 (elim7Step_mono (elim7Step_mono (KLMinTree7.minVal_le_eval h0 _))),
      le_trans (he1 _) (le_trans (he1 _) (KLMinTree7.eval_bounds h0 _).2)⟩

private theorem klMin7CheckSub0_eq (t0 t4 t5 : KLMinTree7) (wl w8 w7_8 d q p7 : ℕ) (sub : KLMinTree7) :
    klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 d q p7 sub =
      klMin7CheckSub (klMin7Leaf0 t0 t4 t5 wl w8 w7_8) d q p7 sub := by
  induction sub generalizing d q p7 with
  | l _ => rfl
  | l7 _ _ _ _ _ _ _ _ => rfl
  | n _ s0 s1 s2 s3 s4 s5 s6 ih0 ih1 ih2 ih3 ih4 ih5 ih6 =>
      simp only [klMin7CheckSub0, klMin7CheckSub, ih0, ih1, ih2, ih3, ih4, ih5, ih6]

private theorem klMin7CheckSub4_eq (t0 t4 t5 : KLMinTree7) (wl w8 w7_4 d q p7 : ℕ) (sub : KLMinTree7) :
    klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 d q p7 sub =
      klMin7CheckSub (klMin7Leaf4 t0 t4 t5 wl w8 w7_4) d q p7 sub := by
  induction sub generalizing d q p7 with
  | l _ => rfl
  | l7 _ _ _ _ _ _ _ _ => rfl
  | n _ s0 s1 s2 s3 s4 s5 s6 ih0 ih1 ih2 ih3 ih4 ih5 ih6 =>
      simp only [klMin7CheckSub4, klMin7CheckSub, ih0, ih1, ih2, ih3, ih4, ih5, ih6]

private theorem klMin7CheckSub5_eq (t0 t4 t5 : KLMinTree7) (wl w8 w7_2 d q p7 : ℕ) (sub : KLMinTree7) :
    klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 d q p7 sub =
      klMin7CheckSub (klMin7Leaf5 t0 t4 t5 wl w8 w7_2) d q p7 sub := by
  induction sub generalizing d q p7 with
  | l _ => rfl
  | l7 _ _ _ _ _ _ _ _ => rfl
  | n _ s0 s1 s2 s3 s4 s5 s6 ih0 ih1 ih2 ih3 ih4 ih5 ih6 =>
      simp only [klMin7CheckSub5, klMin7CheckSub, ih0, ih1, ih2, ih3, ih4, ih5, ih6]

private theorem klMin7CheckSub_sound {leafOk : ℕ → ℕ → ℕ → Bool} {cmx dSub d q : ℕ} {sub : KLMinTree7}
    (hok : sub.treeOk cmx dSub = true) (hq : q < 7 ^ d)
    (hchk : klMin7CheckSub leafOk d q (7 ^ d) sub = true) :
    ∀ x : ℕ, ∃ d' q' : ℕ, d' ≤ d + dSub ∧ (q + 7 ^ d * x) % 7 ^ d' = q' ∧
      leafOk d' q' (sub.eval x) = true := by
  induction sub generalizing dSub d q with
  | l v =>
      intro x
      refine ⟨d, q, Nat.le_add_right d dSub, ?_, hchk⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  | l7 m v0 v1 v2 v3 v4 v5 v6 =>
      cases dSub with
      | zero => simp [KLMinTree7.treeOk] at hok
      | succ dSub =>
          simp only [klMin7CheckSub, Bool.and_eq_true] at hchk
          intro x
          have hpow1 : 7 ^ (d + 1) = 7 * 7 ^ d := by rw [pow_succ']
          have h7x : x = x % 7 + 7 * (x / 7) := (Nat.mod_add_div x 7).symm
          have hsplit : q + 7 ^ d * x = (q + (x % 7) * 7 ^ d) + 7 ^ (d + 1) * (x / 7) := by
            conv_lhs => rw [h7x]
            rw [hpow1]; ring
          have hq1 : q + (x % 7) * 7 ^ d < 7 ^ (d + 1) := by
            have hx7 : x % 7 < 7 := Nat.mod_lt x (by decide)
            rw [hpow1]; nlinarith
          have hmod1 : (q + 7 ^ d * x) % 7 ^ (d + 1) = q + (x % 7) * 7 ^ d := by
            rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq1]
          dsimp only [KLMinTree7.eval]
          have hm : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
          rcases hm with h | h | h | h | h | h | h
          · refine ⟨d + 1, q, by omega, by simpa [h] using hmod1, ?_⟩; simp only [h]; exact hchk.1.1.1.1.1.1
          · refine ⟨d + 1, q + 7 ^ d, by omega, by simpa [h] using hmod1, ?_⟩; simp only [h]; exact hchk.1.1.1.1.1.2
          · refine ⟨d + 1, q + 2 * 7 ^ d, by omega, by simpa [h] using hmod1, ?_⟩; simp only [h]; exact hchk.1.1.1.1.2
          · refine ⟨d + 1, q + 3 * 7 ^ d, by omega, by simpa [h] using hmod1, ?_⟩; simp only [h]; exact hchk.1.1.1.2
          · refine ⟨d + 1, q + 4 * 7 ^ d, by omega, by simpa [h] using hmod1, ?_⟩; simp only [h]; exact hchk.1.1.2
          · refine ⟨d + 1, q + 5 * 7 ^ d, by omega, by simpa [h] using hmod1, ?_⟩; simp only [h]; exact hchk.1.2
          · refine ⟨d + 1, q + 6 * 7 ^ d, by omega, by simpa [h] using hmod1, ?_⟩; simp only [h]; exact hchk.2
  | n m s0 s1 s2 s3 s4 s5 s6 ih0 ih1 ih2 ih3 ih4 ih5 ih6 =>
      cases dSub with
      | zero => simp [KLMinTree7.treeOk] at hok
      | succ dSub =>
          simp only [KLMinTree7.treeOk, Bool.and_eq_true] at hok
          simp only [klMin7CheckSub, Bool.and_eq_true] at hchk
          have hpow1 : 7 * 7 ^ d = 7 ^ (d + 1) := (pow_succ' 7 d).symm
          rw [hpow1] at hchk
          intro x
          have h7x : x = x % 7 + 7 * (x / 7) := (Nat.mod_add_div x 7).symm
          have hsplit : q + 7 ^ d * x = (q + (x % 7) * 7 ^ d) + 7 ^ (d + 1) * (x / 7) := by
            conv_lhs => rw [h7x]
            rw [← hpow1]; ring
          dsimp only [KLMinTree7.eval]
          have hm : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6 := by omega
          rcases hm with h | h | h | h | h | h | h <;> simp only [h]
          · rcases ih0 hok.1.1.1.1.1.1.2 (by rw [← hpow1]; nlinarith) hchk.1.1.1.1.1.1 (x / 7) with ⟨d', q', hd', hmod', hl'⟩
            exact ⟨d', q', by omega, by rwa [hsplit, h, zero_mul, add_zero], hl'⟩
          · rcases ih1 hok.1.1.1.1.1.2 (by rw [← hpow1]; nlinarith) hchk.1.1.1.1.1.2 (x / 7) with ⟨d', q', hd', hmod', hl'⟩
            exact ⟨d', q', by omega, by rwa [hsplit, h, one_mul], hl'⟩
          · rcases ih2 hok.1.1.1.1.2 (by rw [← hpow1]; nlinarith) hchk.1.1.1.1.2 (x / 7) with ⟨d', q', hd', hmod', hl'⟩
            exact ⟨d', q', by omega, by rwa [hsplit, h], hl'⟩
          · rcases ih3 hok.1.1.1.2 (by rw [← hpow1]; nlinarith) hchk.1.1.1.2 (x / 7) with ⟨d', q', hd', hmod', hl'⟩
            exact ⟨d', q', by omega, by rwa [hsplit, h], hl'⟩
          · rcases ih4 hok.1.1.2 (by rw [← hpow1]; nlinarith) hchk.1.1.2 (x / 7) with ⟨d', q', hd', hmod', hl'⟩
            exact ⟨d', q', by omega, by rwa [hsplit, h], hl'⟩
          · rcases ih5 hok.1.2 (by rw [← hpow1]; nlinarith) hchk.1.2 (x / 7) with ⟨d', q', hd', hmod', hl'⟩
            exact ⟨d', q', by omega, by rwa [hsplit, h], hl'⟩
          · rcases ih6 hok.2 (by rw [← hpow1]; nlinarith) hchk.2 (x / 7) with ⟨d', q', hd', hmod', hl'⟩
            exact ⟨d', q', by omega, by rwa [hsplit, h], hl'⟩

/-- Master soundness bridge: verified `(t0, t4, t5)` satisfy the exact `7x + 1` state
inequality on ALL `7 ^ (dMax + 1)` virtual states, including all 4 DAG-eliminated branches! -/
theorem klMin7Weight_step_ineq {cmx dMax wl w8 w7_8 w7_4 w7_2 : ℕ}
    {t0 t4 t5 : KLMinTree7}
    (h0 : t0.treeOk cmx dMax = true) (h4 : t4.treeOk cmx dMax = true)
    (h5 : t5.treeOk cmx dMax = true)
    (hwl : 0 < wl) (hw8_le : w8 ≤ wl)
    (hmin5 : 1 ≤ elim7Step wl w8 t5.minVal)
    (hmin0 : 1 ≤ elim7Step wl w8 (elim7Step wl w8 (elim7Step wl w8 t0.minVal)))
    (hc0 : klMin7CheckSub0 t0 t4 t5 wl w8 w7_8 0 0 1 t0 = true)
    (hc4 : klMin7CheckSub4 t0 t4 t5 wl w8 w7_4 0 0 1 t4 = true)
    (hc5 : klMin7CheckSub5 t0 t4 t5 wl w8 w7_2 0 0 1 t5 = true) :
    let N := 7 ^ (dMax + 1)
    let M := 7 ^ dMax
    let c := klMin7Weight t0 t4 t5 wl w8
    let wt := klMin7LookupElim t0 t4 t5 wl w8 dMax
    ∀ i < N,
      wl * c i + 1 ≤
        w8 * c ((8 * i + 4) % N) +
        match i % 7 with
        | 0 => w7_8 * wt ((8 * (i / 7)) % M)
        | 4 => w7_4 * wt ((4 * (i / 7) + 2) % M)
        | 5 => w7_2 * wt ((2 * (i / 7) + 1) % M)
        | _ => 0 := by
  intro N M c wt i _
  have hc_mod : c ((8 * i + 4) % N) = c (8 * i + 4) := klMin7Weight_mod h0 h4 h5 wl w8 (8 * i + 4)
  rw [hc_mod]
  let q := i / 7
  have hi_dec : i = 7 * q + i % 7 := by have := Nat.div_add_mod i 7; omega
  have he1 : ∀ v, elim7Step wl w8 v ≤ v := fun v => elim7Step_le_self hwl hw8_le
  have hmin0_2 : 1 ≤ elim7Step wl w8 (elim7Step wl w8 t0.minVal) := le_trans hmin0 (he1 _)
  have hmin0_1 : 1 ≤ elim7Step wl w8 t0.minVal := le_trans hmin0_2 (he1 _)
  have hwt_le : ∀ {d' q' a b : ℕ}, d' ≤ dMax → q % 7 ^ d' = q' →
      klMin7LookupElim t0 t4 t5 wl w8 d' (a * q' + b) ≤ wt ((a * q + b) % M) := by
    intro d' q' a b hd' hq'
    have hq'm : q' % 7 ^ d' = q % 7 ^ d' := by rw [← hq', Nat.mod_mod]
    have hcon1 : (a * q' + b) % 7 ^ d' = (a * q + b) % 7 ^ d' := mod_pow7_congr_affine hq'm
    have hcon2 : (a * q + b) % 7 ^ d' = ((a * q + b) % M) % 7 ^ d' :=
      (Nat.mod_mod_of_dvd (a * q + b) (Nat.pow_dvd_pow 7 hd')).symm
    rw [klMin7LookupElim_of_mod_eq t0 t4 t5 wl w8 (hcon1.trans hcon2)]
    exact klMin7LookupElim_mono_depth h0 h4 h5 wl w8 hd' ((a * q + b) % M)
  have hlk_le : ∀ {t : KLMinTree7} (_ht : t.treeOk cmx dMax = true) {d' q' a b : ℕ},
      q % 7 ^ d' = q' → t.lookupMin d' (a * q' + b) ≤ t.eval (a * q + b) := by
    intro t ht d' q' a b hq'
    have hq'm : q' % 7 ^ d' = q % 7 ^ d' := by rw [← hq', Nat.mod_mod]
    rw [KLMinTree7.lookupMin_of_mod_eq t (mod_pow7_congr_affine hq'm)]
    exact KLMinTree7.lookupMin_le_eval ht d' (a * q + b)
  have hm : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
  rcases hm with h | h | h | h | h | h | h
  · -- i % 7 = 0
    have hc0' : klMin7CheckSub (klMin7Leaf0 t0 t4 t5 wl w8 w7_8) 0 0 (7 ^ 0) t0 = true := by
      simpa [klMin7CheckSub0_eq] using hc0
    rcases klMin7CheckSub_sound h0 (by decide) hc0' q with ⟨d', q', hd', hq', hl⟩
    simp only [zero_add, pow_zero, one_mul] at hd' hq'
    have hle := nat_le_of_ble7 hl
    have hci : c i = t0.eval q := by simp [c, klMin7Weight, h, q]
    have hnxt_m : (8 * i + 4) % 7 = 4 := by omega
    have hnxt_q : (8 * i + 4) / 7 = 8 * q := by omega
    have hcn : c (8 * i + 4) = t4.eval (8 * q) := by simp [c, klMin7Weight, hnxt_m, hnxt_q]
    simp only [h]; rw [hci, hcn]
    have hlk4 : t4.lookupMin d' (8 * q') ≤ t4.eval (8 * q) := by
      simpa only [add_zero] using hlk_le h4 (a := 8) (b := 0) hq'
    have hwt8 : klMin7LookupElim t0 t4 t5 wl w8 d' (8 * q') ≤ wt ((8 * q) % M) := by
      simpa only [add_zero] using hwt_le (a := 8) (b := 0) hd' hq'
    exact le_trans hle (Nat.add_le_add (Nat.mul_le_mul_left w8 hlk4) (Nat.mul_le_mul_left w7_8 hwt8))
  · -- i % 7 = 1 (eliminated: 1 → 5)
    have hci : c i = elim7Step wl w8 (t5.eval (8 * q + 1)) := by simp [c, klMin7Weight, h, q]
    have hnxt_m : (8 * i + 4) % 7 = 5 := by omega
    have hnxt_q : (8 * i + 4) / 7 = 8 * q + 1 := by omega
    have hcn : c (8 * i + 4) = t5.eval (8 * q + 1) := by simp [c, klMin7Weight, hnxt_m, hnxt_q]
    simp only [h, add_zero]; rw [hci, hcn]
    exact elim7Step_step_ineq hwl (le_trans hmin5 (elim7Step_mono (KLMinTree7.minVal_le_eval h5 _)))
  · -- i % 7 = 2 (eliminated: 2 → 6 → 3 → 0)
    have hci : c i = elim7Step wl w8 (elim7Step wl w8 (elim7Step wl w8 (t0.eval (512 * q + 188)))) := by
      simp [c, klMin7Weight, h, q]
    have hnxt_m : (8 * i + 4) % 7 = 6 := by omega
    have hnxt_q : (8 * i + 4) / 7 = 8 * q + 2 := by omega
    have hcn : c (8 * i + 4) = elim7Step wl w8 (elim7Step wl w8 (t0.eval (512 * q + 188))) := by
      have harg : 64 * (8 * q + 2) + 60 = 512 * q + 188 := by ring
      simp [c, klMin7Weight, hnxt_m, hnxt_q, harg]
    simp only [h, add_zero]; rw [hci, hcn]
    exact elim7Step_step_ineq hwl
      (le_trans hmin0 (elim7Step_mono (elim7Step_mono (elim7Step_mono (KLMinTree7.minVal_le_eval h0 _)))))
  · -- i % 7 = 3 (eliminated: 3 → 0)
    have hci : c i = elim7Step wl w8 (t0.eval (8 * q + 4)) := by simp [c, klMin7Weight, h, q]
    have hnxt_m : (8 * i + 4) % 7 = 0 := by omega
    have hnxt_q : (8 * i + 4) / 7 = 8 * q + 4 := by omega
    have hcn : c (8 * i + 4) = t0.eval (8 * q + 4) := by simp [c, klMin7Weight, hnxt_m, hnxt_q]
    simp only [h, add_zero]; rw [hci, hcn]
    exact elim7Step_step_ineq hwl (le_trans hmin0_1 (elim7Step_mono (KLMinTree7.minVal_le_eval h0 _)))
  · -- i % 7 = 4
    have hc4' : klMin7CheckSub (klMin7Leaf4 t0 t4 t5 wl w8 w7_4) 0 0 (7 ^ 0) t4 = true := by
      simpa [klMin7CheckSub4_eq] using hc4
    rcases klMin7CheckSub_sound h4 (by decide) hc4' q with ⟨d', q', hd', hq', hl⟩
    simp only [zero_add, pow_zero, one_mul] at hd' hq'
    have hle := nat_le_of_ble7 hl
    have hci : c i = t4.eval q := by simp [c, klMin7Weight, h, q]
    have hnxt_m : (8 * i + 4) % 7 = 1 := by omega
    have hnxt_q : (8 * i + 4) / 7 = 8 * q + 5 := by omega
    have hcn : c (8 * i + 4) = elim7Step wl w8 (t5.eval (64 * q + 41)) := by
      have harg : 8 * (8 * q + 5) + 1 = 64 * q + 41 := by ring
      simp [c, klMin7Weight, hnxt_m, hnxt_q, harg]
    simp only [h]; rw [hci, hcn]
    exact le_trans hle (Nat.add_le_add
      (Nat.mul_le_mul_left w8 (elim7Step_mono (hlk_le h5 hq')))
      (Nat.mul_le_mul_left w7_4 (hwt_le hd' hq')))
  · -- i % 7 = 5
    have hc5' : klMin7CheckSub (klMin7Leaf5 t0 t4 t5 wl w8 w7_2) 0 0 (7 ^ 0) t5 = true := by
      simpa [klMin7CheckSub5_eq] using hc5
    rcases klMin7CheckSub_sound h5 (by decide) hc5' q with ⟨d', q', hd', hq', hl⟩
    simp only [zero_add, pow_zero, one_mul] at hd' hq'
    have hle := nat_le_of_ble7 hl
    have hci : c i = t5.eval q := by simp [c, klMin7Weight, h, q]
    have hnxt_m : (8 * i + 4) % 7 = 2 := by omega
    have hnxt_q : (8 * i + 4) / 7 = 8 * q + 6 := by omega
    have hcn : c (8 * i + 4) =
        elim7Step wl w8 (elim7Step wl w8 (elim7Step wl w8 (t0.eval (4096 * q + 3260)))) := by
      have harg : 512 * (8 * q + 6) + 188 = 4096 * q + 3260 := by ring
      simp [c, klMin7Weight, hnxt_m, hnxt_q, harg]
    simp only [h]; rw [hci, hcn]
    exact le_trans hle (Nat.add_le_add
      (Nat.mul_le_mul_left w8 (elim7Step_mono (elim7Step_mono (elim7Step_mono (hlk_le h0 hq')))))
      (Nat.mul_le_mul_left w7_2 (hwt_le hd' hq')))
  · -- i % 7 = 6 (eliminated: 6 → 3 → 0)
    have hci : c i = elim7Step wl w8 (elim7Step wl w8 (t0.eval (64 * q + 60))) := by
      simp [c, klMin7Weight, h, q]
    have hnxt_m : (8 * i + 4) % 7 = 3 := by omega
    have hnxt_q : (8 * i + 4) / 7 = 8 * q + 7 := by omega
    have hcn : c (8 * i + 4) = elim7Step wl w8 (t0.eval (64 * q + 60)) := by
      have harg : 8 * (8 * q + 7) + 4 = 64 * q + 60 := by ring
      simp [c, klMin7Weight, hnxt_m, hnxt_q, harg]
    simp only [h, add_zero]; rw [hci, hcn]
    exact elim7Step_step_ineq hwl
      (le_trans hmin0_2 (elim7Step_mono (elim7Step_mono (KLMinTree7.minVal_le_eval h0 _))))

end KLMin7ElimSoundness

/-!
## 3. `KL7Params` and Universal Backward-Closed `7x + 1` Discrete-Mellin Bridge
-/

/-- Pure-`ℕ` parameter bundle for a `7x + 1` discrete-Mellin certificate with exponent `a / b`. -/
structure KL7Params where
  k : ℕ
  a : ℕ
  b : ℕ
  d8 : ℕ
  d7_8 : ℕ
  d7_4 : ℕ
  d7_2 : ℕ
  rhoN : ℕ
  rhoD : ℕ
  muN : ℕ
  muD : ℕ
  wl : ℕ
  w8 : ℕ
  w7_8 : ℕ
  w7_4 : ℕ
  w7_2 : ℕ
  cmx : ℕ

/-- Decidable pure-`ℕ` validity predicate for `KL7Params`. -/
def KL7Params.ok (P : KL7Params) : Bool :=
  (2 ≤ P.k) && (0 < P.a) && (P.a < P.b) &&
  (0 < P.rhoD) && (P.rhoD < P.rhoN) &&
  (0 < P.muD) && (P.muD < P.muN) &&
  (0 < P.wl) && (1 ≤ P.cmx) && (0 < P.d8) && (P.w8 ≤ P.wl) &&
  (P.rhoN ^ P.a * P.muD ^ P.b ≤ P.muN ^ P.b * P.rhoD ^ P.a) &&
  (8 * P.rhoD ^ P.d8 ≤ P.rhoN ^ P.d8) &&
  (P.w8 * P.muN ^ P.d8 ≤ P.wl * P.muD ^ P.d8) &&
  (8 * P.rhoD ^ P.d7_8 ≤ 7 * P.rhoN ^ P.d7_8) &&
  (P.w7_8 * P.muN ^ P.d7_8 ≤ P.wl * P.muD ^ P.d7_8) &&
  (4 * P.rhoN ^ P.d7_4 ≤ 7 * P.rhoD ^ P.d7_4) &&
  (P.w7_4 * P.muD ^ P.d7_4 ≤ P.wl * P.muN ^ P.d7_4) &&
  (2 * P.rhoN ^ P.d7_2 ≤ 7 * P.rhoD ^ P.d7_2) &&
  (P.w7_2 * P.muD ^ P.d7_2 ≤ P.wl * P.muN ^ P.d7_2)

section SevenXDiscreteMellin

open scoped Classical

private noncomputable def piPredEvenMod7 (P : ℕ → Prop) (M r x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ P n)).card

private noncomputable def piPredOddMod7 (P : ℕ → Prop) (M r x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ P n)).card

private theorem piPredMod7_mono {P : ℕ → Prop} {M r x y : ℕ} (h : x ≤ y) :
    piPredMod P M r x ≤ piPredMod P M r y := by
  unfold piPredMod; apply Finset.card_le_card; intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

private theorem piPredMod7_zero_of_lt {P : ℕ → Prop} {M r x : ℕ} (hr : x < r) :
    piPredMod P M r x = 0 := by
  unfold piPredMod; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn hcond; simp only [Finset.mem_Icc] at hn
  have := Nat.mod_le n M; omega

private theorem piPredMod7_split_parity (P : ℕ → Prop) (M r x : ℕ) :
    piPredMod P M r x = piPredEvenMod7 P M r x + piPredOddMod7 P M r x := by
  unfold piPredMod piPredEvenMod7 piPredOddMod7
  have hdisj : Disjoint
      ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ P n))
      ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ P n)) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext n
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hI, hm, hP⟩
    by_cases he : n % 2 = 0
    · left; exact ⟨hI, hm, he, hP⟩
    · right; exact ⟨hI, hm, by omega, hP⟩
  · rintro (⟨hI, hm, _, hP⟩ | ⟨hI, hm, _, hP⟩) <;> exact ⟨hI, hm, hP⟩

private theorem pow7_odd (k : ℕ) : 7 ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem mul_mod_eq_cancel7 {c M x y : ℕ} (hcop : Nat.Coprime c M)
    (hx : x < M) (hy : y < M) (h : (c * x) % M = (c * y) % M) : x = y := by
  by_cases hle : y ≤ x
  · have hsub : M ∣ c * (x - y) := by
      rw [Nat.mul_sub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h)
    have hz : x - y = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hsub) (by omega)
    omega
  · have hsub : M ∣ c * (y - x) := by
      rw [Nat.mul_sub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h.symm)
    have hz : y - x = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hsub) (by omega)
    omega

private theorem inv2_pow_lt7 {M r t : ℕ} (hM : M % 2 = 1) (hr : r < M) :
    ((inv2Mod M)^[t]) r < M := by
  induction t generalizing r with
  | zero => simpa using hr
  | succ t ih => simp only [Function.iterate_succ_apply']; exact inv2Mod_lt hM (ih hr)

private theorem two_pow_inv2_pow7 {M r t : ℕ} (hM : M % 2 = 1) (hr : r < M) :
    (2 ^ t * ((inv2Mod M)^[t]) r) % M = r := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt hr]
  | succ t ih =>
      calc (2 ^ (t + 1) * ((inv2Mod M)^[t + 1]) r) % M
          = (2 ^ t * (2 * inv2Mod M ((inv2Mod M)^[t] r))) % M := by
              rw [pow_succ', Function.iterate_succ_apply']; ring_nf
        _ = ((2 ^ t % M) * ((2 * inv2Mod M ((inv2Mod M)^[t] r)) % M)) % M := Nat.mul_mod _ _ _
        _ = ((2 ^ t % M) * ((((inv2Mod M)^[t]) r) % M)) % M := by
              rw [two_mul_inv2Mod hM (inv2_pow_lt7 hM hr), Nat.mod_eq_of_lt (inv2_pow_lt7 hM hr)]
        _ = (2 ^ t * ((inv2Mod M)^[t]) r) % M := (Nat.mul_mod _ _ _).symm
        _ = r := ih

private theorem two_pow_mod_eq_iff_inv2_pow7 {M r m t : ℕ} (hM : M % 2 = 1) (hr : r < M) :
    (2 ^ t * m) % M = r ↔ m % M = ((inv2Mod M)^[t]) r := by
  have hcop : Nat.Coprime (2 ^ t) M := Nat.Coprime.pow_left t (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hM))
  have hM_pos : 0 < M := by omega
  have hinv_lt : ((inv2Mod M)^[t]) r < M := inv2_pow_lt7 hM hr
  constructor
  · intro h
    have heq : (2 ^ t * (m % M)) % M = (2 ^ t * ((inv2Mod M)^[t]) r) % M := by
      rw [Nat.mul_mod_mod, h, two_pow_inv2_pow7 hM hr]
    exact mul_mod_eq_cancel7 hcop (Nat.mod_lt m hM_pos) hinv_lt heq
  · intro h
    rw [← Nat.mul_mod_mod, h, two_pow_inv2_pow7 hM hr]

private theorem piPredMod7_le_evenMod {P : ℕ → Prop} (hdouble : ∀ m, 1 ≤ m → P m → P (2 * m))
    {M r : ℕ} (hM : M % 2 = 1) (hr : r < M) (q : ℚ) :
    piPredMod P M (inv2Mod M r) ⌊q / 2⌋₊ ≤ piPredEvenMod7 P M r ⌊q⌋₊ := by
  unfold piPredMod piPredEvenMod7
  by_cases hq : 0 ≤ q
  · have hq2 : 0 ≤ q / 2 := by linarith
    refine Finset.card_le_card_of_injOn (fun m => 2 * m) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hm_le : (m : ℚ) ≤ q / 2 := (Nat.le_floor_iff hq2).mp hm.1.2
      have h2m_le : ((2 * m : ℕ) : ℚ) ≤ q := by push_cast; linarith only [hm_le]
      exact ⟨⟨by omega, (Nat.le_floor_iff hq).mpr h2m_le⟩,
        (two_mul_mod_eq_iff_inv2 hM hr).mpr hm.2.1, by omega, hdouble m hm.1.1 hm.2.2⟩
    · intro m₁ _ m₂ _ h; dsimp only at h; omega
  · have hq0 : q / 2 ≤ 0 := by linarith
    rw [Nat.floor_of_nonpos hq0]; simp

private theorem piPredMod7_iter_split_ge {P : ℕ → Prop} (hdouble : ∀ m, 1 ≤ m → P m → P (2 * m))
    {M r : ℕ} (hM : M % 2 = 1) (hr : r < M) (s : ℕ) (q : ℚ) :
    piPredMod P M ((inv2Mod M)^[s] r) ⌊q / (2 ^ s : ℚ)⌋₊ +
      ∑ t ∈ Finset.range s, piPredOddMod7 P M ((inv2Mod M)^[t] r) ⌊q / (2 ^ t : ℚ)⌋₊ ≤
      piPredMod P M r ⌊q⌋₊ := by
  induction s generalizing r q with
  | zero => simp
  | succ s ih =>
      have hstep : piPredMod P M (inv2Mod M r) ⌊q / 2⌋₊ + piPredOddMod7 P M r ⌊q⌋₊ ≤
          piPredMod P M r ⌊q⌋₊ := by
        rw [piPredMod7_split_parity P M r ⌊q⌋₊]
        exact Nat.add_le_add_right (piPredMod7_le_evenMod hdouble hM hr q) _
      have ih' := ih (inv2Mod_lt hM hr) (q / 2)
      have h_inv_step : ((inv2Mod M)^[s]) (inv2Mod M r) = ((inv2Mod M)^[s + 1]) r :=
        (Function.iterate_succ_apply (inv2Mod M) s r).symm
      have h_q_div : q / 2 / (2 ^ s : ℚ) = q / (2 ^ (s + 1) : ℚ) := by rw [div_div, pow_succ']
      rw [h_inv_step, h_q_div] at ih'
      have hsum_congr :
          ∑ t ∈ Finset.range s, piPredOddMod7 P M ((inv2Mod M)^[t] (inv2Mod M r)) ⌊q / 2 / (2 ^ t : ℚ)⌋₊ =
          ∑ t ∈ Finset.range s, piPredOddMod7 P M ((inv2Mod M)^[t + 1] r) ⌊q / (2 ^ (t + 1) : ℚ)⌋₊ := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Function.iterate_succ_apply (inv2Mod M) t r, div_div,
            show (2 : ℚ) * (2 : ℚ) ^ t = (2 ^ (t + 1) : ℚ) by rw [pow_succ']]
      rw [hsum_congr] at ih'
      have hsr : ∑ t ∈ Finset.range (s + 1), piPredOddMod7 P M ((inv2Mod M)^[t] r) ⌊q / (2 ^ t : ℚ)⌋₊ =
          piPredOddMod7 P M r ⌊q⌋₊ +
          ∑ t ∈ Finset.range s, piPredOddMod7 P M ((inv2Mod M)^[t + 1] r) ⌊q / (2 ^ (t + 1) : ℚ)⌋₊ := by
        rw [Finset.sum_range_succ']; simp only [Function.iterate_zero, id_eq, pow_zero, div_one]; ring
      rw [hsr]; omega

private theorem sum_piPredOddMod7_fiber_collapse (P : ℕ → Prop) (M1 c0 x : ℕ)
    (hM1 : 0 < M1) (hc0 : c0 < M1) :
    ∑ s : Fin 7, piPredOddMod7 P (7 * M1) (c0 + s.val * M1) x =
      ((Finset.Icc 1 x).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ P n)).card := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 7)) : Set (Fin 7))
      (fun s : Fin 7 =>
        (Finset.Icc 1 x).filter (fun n => n % (7 * M1) = c0 + s.val * M1 ∧ n % 2 = 1 ∧ P n)) := by
    intro s₁ _ s₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have heq : c0 + s₁.val * M1 = c0 + s₂.val * M1 := h1.2.1.symm.trans h2.2.1
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hM1 (Nat.add_left_cancel heq)))
  unfold piPredOddMod7
  rw [← Finset.card_biUnion hdisj]; congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨s, hI, hmod, hodd, hP⟩
    have hm1 : n % M1 = c0 := by
      rw [← Nat.mod_mod_of_dvd n (dvd_mul_left M1 7), hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0]
    exact ⟨hI, hm1, hodd, hP⟩
  · rintro ⟨hI, hm1, hodd, hP⟩
    have hdiv_lt : (n % (7 * M1)) / M1 < 7 := by
      rw [Nat.div_lt_iff_lt_mul hM1, mul_comm]; exact Nat.mod_lt n (by omega)
    refine ⟨⟨(n % (7 * M1)) / M1, hdiv_lt⟩, hI, ?_, hodd, hP⟩
    have hmod2 : (n % (7 * M1)) % M1 = c0 := by
      rw [Nat.mod_mod_of_dvd n (dvd_mul_left M1 7)]; exact hm1
    have hq := Nat.mod_add_div (n % (7 * M1)) M1
    rw [hmod2, mul_comm M1 _] at hq; exact hq.symm

private theorem piPredMod7_le_sum_odd_fiber {P : ℕ → Prop}
    (hback : ∀ n, 1 ≤ n → P (collatz7 n) → P n)
    {k r : ℕ} (hk : 2 ≤ k) (_hr : r < 7 ^ k) (hr_mod : r % 7 = 4) (y : ℚ) :
    piPredMod P (7 ^ k) r ⌊((7 : ℚ) * y + 1) / 2⌋₊ ≤
      ∑ s : Fin 7, piPredOddMod7 P (7 ^ k) (((2 * r - 1) / 7) % 7 ^ (k - 1) + s.val * 7 ^ (k - 1)) ⌊y⌋₊ := by
  let M1 := 7 ^ (k - 1)
  let c0 := ((2 * r - 1) / 7) % M1
  have hM1_pos : 0 < M1 := Nat.pow_pos (by decide)
  have hM_eq : 7 ^ k = 7 * M1 := by
    calc 7 ^ k = 7 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 7 ^ (k - 1) * 7 := pow_succ 7 (k - 1)
      _ = 7 * M1 := mul_comm _ _
  have hc0_lt : c0 < M1 := Nat.mod_lt _ hM1_pos
  have hdiv_r : 7 ∣ 2 * r - 1 := by omega
  have h7r_sub : 7 * ((2 * r - 1) / 7) = 2 * r - 1 := Nat.mul_div_cancel' hdiv_r
  rw [show ∑ s : Fin 7, piPredOddMod7 P (7 ^ k) (c0 + s.val * M1) ⌊y⌋₊ =
        ((Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ P n)).card by
      rw [hM_eq]; exact sum_piPredOddMod7_fiber_collapse P M1 c0 ⌊y⌋₊ hM1_pos hc0_lt]
  unfold piPredMod
  by_cases hy : 0 ≤ y
  · have hy2 : 0 ≤ ((7 : ℚ) * y + 1) / 2 := by positivity
    refine Finset.card_le_card_of_injOn (fun m => (2 * m - 1) / 7) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hd : 7 ∣ 7 ^ k := by rw [hM_eq]; exact dvd_mul_right 7 M1
      have hm_mod : m % 7 = 4 := by rw [← Nat.mod_mod_of_dvd m hd, hm.2.1, hr_mod]
      have hm_ge : 4 ≤ m := by have := Nat.mod_le m 7; omega
      let n := (2 * m - 1) / 7
      have h7n : 7 * n = 2 * m - 1 := by dsimp [n]; omega
      have hn_ge1 : 1 ≤ n := by omega
      have hn_odd : n % 2 = 1 := by omega
      have hm_le : (m : ℚ) ≤ ((7 : ℚ) * y + 1) / 2 := (Nat.le_floor_iff hy2).mp hm.1.2
      have hn_le : (n : ℚ) ≤ y := by
        have hq : (7 : ℚ) * (n : ℚ) + 1 = 2 * (m : ℚ) := by exact_mod_cast (show 7 * n + 1 = 2 * m by omega)
        linarith only [hm_le, hq]
      have hn_mod_c0 : n % M1 = c0 := by
        let um := m / 7 ^ k
        have hm_decomp : m = r + 7 * (M1 * um) := by
          have hdm := (Nat.mod_add_div m (7 ^ k)).symm; rw [hm.2.1] at hdm
          calc m = r + 7 ^ k * um := hdm
            _ = r + 7 * (M1 * um) := by rw [hM_eq]; ring
        have h2m_sub : 2 * m - 1 = 7 * ((2 * r - 1) / 7 + 2 * M1 * um) := by
          have hr1 : 1 ≤ 2 * r := by have := Nat.mod_le r 7; omega
          have h2m : 2 * m = 2 * r + 7 * (2 * M1 * um) := by rw [hm_decomp]; ring
          have hsub : 2 * m - 1 = (2 * r - 1) + 7 * (2 * M1 * um) := by omega
          rw [hsub]; nth_rw 1 [← h7r_sub]; rw [← mul_add]
        have hquot : n = (2 * r - 1) / 7 + M1 * (2 * um) := by
          dsimp [n]; rw [h2m_sub, Nat.mul_div_cancel_left _ (by decide : 0 < 7)]; ring
        rw [hquot, Nat.add_mul_mod_self_left]
      have hstep : collatz7 n = m := by
        unfold collatz7 collatzA; simp only [hn_odd, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; omega
      exact ⟨⟨hn_ge1, (Nat.le_floor_iff hy).mpr hn_le⟩, hn_mod_c0, hn_odd, hback n hn_ge1 (hstep ▸ hm.2.2)⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      have hd : 7 ∣ 7 ^ k := by rw [hM_eq]; exact dvd_mul_right 7 M1
      have hm1 : m₁ % 7 = 4 := by rw [← Nat.mod_mod_of_dvd m₁ hd, hm₁.2.1, hr_mod]
      have hm2 : m₂ % 7 = 4 := by rw [← Nat.mod_mod_of_dvd m₂ hd, hm₂.2.1, hr_mod]
      dsimp only at heq; omega
  · have hy0 : y < 0 := lt_of_not_ge hy
    have hm_empty : ((Finset.Icc 1 ⌊((7 : ℚ) * y + 1) / 2⌋₊).filter (fun m => m % 7 ^ k = r ∧ P m)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm hcond; simp only [Finset.mem_Icc] at hm
      have hd : 7 ∣ 7 ^ k := by rw [hM_eq]; exact dvd_mul_right 7 M1
      have hm_mod : m % 7 = 4 := by rw [← Nat.mod_mod_of_dvd m hd, hcond.1, hr_mod]
      have hfl_lt : ⌊((7 : ℚ) * y + 1) / 2⌋₊ < 1 := by
        by_cases hneg : ((7 : ℚ) * y + 1) / 2 ≤ 0
        · rw [Nat.floor_of_nonpos hneg]; decide
        · rw [Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))]; linarith
      have := Nat.mod_le m 7; omega
    rw [hm_empty]; exact Nat.zero_le _

private theorem next7_mod_spec (k i : ℕ) (hk : 2 ≤ k) :
    (8 * (7 * i + 4)) % 7 ^ k = 7 * ((8 * i + 4) % 7 ^ (k - 1)) + 4 := by
  let N := 7 ^ (k - 1)
  have hM : 7 ^ k = 7 * N := by
    calc 7 ^ k = 7 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 7 ^ (k - 1) * 7 := pow_succ 7 (k - 1)
      _ = 7 * N := mul_comm _ _
  have hdiv : 8 * i + 4 = (8 * i + 4) % N + N * ((8 * i + 4) / N) := (Nat.mod_add_div _ N).symm
  have h4eq : 8 * (7 * i + 4) = 7 * ((8 * i + 4) % N) + 4 + 7 ^ k * ((8 * i + 4) / N) := by
    have h1 : 8 * (7 * i + 4) = 7 * (8 * i + 4) + 4 := by ring
    rw [h1]; nth_rw 1 [hdiv]; rw [hM]; ring
  have hlt : 7 * ((8 * i + 4) % N) + 4 < 7 ^ k := by
    have hltN : (8 * i + 4) % N < N := Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 7))
    rw [hM]; omega
  rw [h4eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem next7_bijective (k : ℕ) (hk : 2 ≤ k) :
    let N := 7 ^ (k - 1)
    ∀ j ∈ Finset.range N, ∃! i ∈ Finset.range N, (8 * i + 4) % N = j := by
  intro N j hj; rw [Finset.mem_range] at hj
  have hM : 7 ^ k = 7 * N := by
    calc 7 ^ k = 7 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 7 ^ (k - 1) * 7 := pow_succ 7 (k - 1)
      _ = 7 * N := mul_comm _ _
  have hMK_odd : 7 ^ k % 2 = 1 := pow7_odd k
  have hN_odd : N % 2 = 1 := pow7_odd (k - 1)
  have h7j_lt : 7 * j + 4 < 7 ^ k := by rw [hM]; omega
  let x := ((inv2Mod (7 ^ k))^[3]) (7 * j + 4)
  have hpx : (8 * x) % 7 ^ k = 7 * j + 4 := by
    simpa only [show 2 ^ 3 = 8 by decide] using two_pow_inv2_pow7 hMK_odd h7j_lt (t := 3)
  have hx_lt : x < 7 ^ k := inv2_pow_lt7 hMK_odd h7j_lt
  have hx_mod7 : x % 7 = 4 := by
    have hd : 7 ∣ 7 ^ k := by rw [hM]; exact dvd_mul_right 7 N
    have hpx7 : (8 * x) % 7 = (7 * j + 4) % 7 := by rw [← Nat.mod_mod_of_dvd (8 * x) hd, hpx]
    omega
  let i0 := x / 7
  have hi0_lt : i0 < N := by rw [hM] at hx_lt; exact Nat.div_lt_of_lt_mul hx_lt
  have hx_eq : x = 7 * i0 + 4 := by dsimp [i0]; omega
  have hnxt : (8 * i0 + 4) % N = j := by
    have hspec : (8 * (7 * i0 + 4)) % 7 ^ k = 7 * ((8 * i0 + 4) % N) + 4 := next7_mod_spec k i0 hk
    rw [← hx_eq, hpx] at hspec; omega
  refine ⟨i0, ⟨Finset.mem_range.mpr hi0_lt, hnxt⟩, ?_⟩
  intro i₁ ⟨hi₁_mem, hi₁_eq⟩; rw [Finset.mem_range] at hi₁_mem
  have hi_eq : (8 * i₁ + 4) % N = (8 * i0 + 4) % N := hi₁_eq.trans hnxt.symm
  have hcop : Nat.Coprime 8 N :=
    by simpa only [show 2 ^ 3 = 8 by decide] using
      Nat.Coprime.pow_left 3 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd))
  have h8 : (8 * i₁) % N = (8 * i0) % N := by
    by_cases hle : i₁ ≤ i0
    · have hd : N ∣ 8 * (i0 - i₁) := by
        have hsub : (8 * i0 + 4) - (8 * i₁ + 4) = 8 * (i0 - i₁) := by omega
        rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hi_eq.symm)
      have : i0 - i₁ = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hd) (by omega)
      rw [show i₁ = i0 by omega]
    · have hd : N ∣ 8 * (i₁ - i0) := by
        have hsub : (8 * i₁ + 4) - (8 * i0 + 4) = 8 * (i₁ - i0) := by omega
        rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hi_eq)
      have : i₁ - i0 = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hd) (by omega)
      rw [show i₁ = i0 by omega]
  exact mul_mod_eq_cancel7 hcop hi₁_mem hi0_lt h8

private theorem sum_inv2Pow_fiber7_pred (P : ℕ → Prop) (k r0 c0 x t : ℕ) (hk : 2 ≤ k)
    (hr0 : r0 < 7 ^ (k - 2)) (hc0 : c0 < 7 ^ (k - 1))
    (hrel : (2 ^ t * c0) % 7 ^ (k - 1) = (7 * r0 + 4) % 7 ^ (k - 1)) :
    let MK := 7 ^ k; let N := 7 ^ (k - 1); let M := 7 ^ (k - 2)
    ∑ s : Fin 7, piPredOddMod7 P MK (((inv2Mod MK)^[t]) (7 * (r0 + s.val * M) + 4)) x =
      ∑ j : Fin 7, piPredOddMod7 P MK (c0 + j.val * N) x := by
  intro MK N M
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  have hN_eq : N = 7 * M := by
    calc N = 7 ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = 7 ^ (k - 2) * 7 := pow_succ 7 (k - 2)
      _ = 7 * M := mul_comm _ _
  have hMK_eq : MK = 7 * N := by
    calc MK = 7 ^ ((k - 1) + 1) := by dsimp [MK]; congr 1; omega
      _ = 7 ^ (k - 1) * 7 := pow_succ 7 (k - 1)
      _ = 7 * N := mul_comm _ _
  have hMK_odd : MK % 2 = 1 := pow7_odd k
  have hN_odd : N % 2 = 1 := pow7_odd (k - 1)
  have h7r0 : 7 * r0 + 4 < N := by rw [hN_eq]; omega
  rw [hMK_eq, sum_piPredOddMod7_fiber_collapse P N c0 x hN_pos hc0, ← hMK_eq]
  have hlt_fib : ∀ s : Fin 7, 7 * (r0 + s.val * M) + 4 < MK := fun s => by
    have hsN : r0 + s.val * M < N := by
      rw [hN_eq]; calc r0 + s.val * M < M + s.val * M := Nat.add_lt_add_right hr0 _
        _ = (s.val + 1) * M := by ring
        _ ≤ 7 * M := Nat.mul_le_mul_right _ s.isLt
    rw [hMK_eq]; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 7)) : Set (Fin 7))
      (fun s : Fin 7 =>
        (Finset.Icc 1 x).filter (fun n => n % MK = ((inv2Mod MK)^[t]) (7 * (r0 + s.val * M) + 4) ∧ n % 2 = 1 ∧ P n)) := by
    intro s₁ _ s₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have heq := congrArg (fun z => (2 ^ t * z) % MK) (h1.2.1.symm.trans h2.2.1)
    rw [two_pow_inv2_pow7 hMK_odd (hlt_fib s₁), two_pow_inv2_pow7 hMK_odd (hlt_fib s₂)] at heq
    have hmulM : s₁.val * M = s₂.val * M := by omega
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hM_pos hmulM))
  unfold piPredOddMod7; rw [← Finset.card_biUnion hdisj]; congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨s, hI, hmod, hodd, hP⟩
    have h2n : (2 ^ t * n) % MK = 7 * (r0 + s.val * M) + 4 :=
      (two_pow_mod_eq_iff_inv2_pow7 hMK_odd (hlt_fib s)).mpr hmod
    have hd : N ∣ MK := by rw [hMK_eq]; exact dvd_mul_left N 7
    have h2n_N : (2 ^ t * n) % N = 7 * r0 + 4 := by
      rw [← Nat.mod_mod_of_dvd (2 ^ t * n) hd, h2n,
          show 7 * (r0 + s.val * M) + 4 = (7 * r0 + 4) + N * s.val by rw [hN_eq]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h7r0]
    have hcongr : (2 ^ t * (n % N)) % N = (2 ^ t * c0) % N := by
      rw [Nat.mul_mod_mod, h2n_N, hrel, Nat.mod_eq_of_lt h7r0]
    exact ⟨hI, mul_mod_eq_cancel7 (Nat.Coprime.pow_left t (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd)))
      (Nat.mod_lt n hN_pos) hc0 hcongr, hodd, hP⟩
  · rintro ⟨hI, hn_N, hodd, hP⟩
    have h2n_N : (2 ^ t * n) % N = 7 * r0 + 4 := by
      calc (2 ^ t * n) % N = (2 ^ t * (n % N)) % N := (Nat.mul_mod_mod _ _ _).symm
        _ = (2 ^ t * c0) % N := by rw [hn_N]
        _ = (7 * r0 + 4) % N := hrel
        _ = 7 * r0 + 4 := Nat.mod_eq_of_lt h7r0
    have hd : N ∣ MK := by rw [hMK_eq]; exact dvd_mul_left N 7
    have hdiv : (2 ^ t * n) % MK = 7 * r0 + 4 + N * (((2 ^ t * n) % MK) / N) := by
      have hm := Nat.mod_mod_of_dvd (2 ^ t * n) hd
      have hq := (Nat.mod_add_div ((2 ^ t * n) % MK) N).symm
      rwa [hm, h2n_N] at hq
    have hq_lt : ((2 ^ t * n) % MK) / N < 7 := by
      rw [Nat.div_lt_iff_lt_mul hN_pos, mul_comm, ← hMK_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    let s : Fin 7 := ⟨((2 ^ t * n) % MK) / N, hq_lt⟩
    refine ⟨s, hI, ?_, hodd, hP⟩
    refine (two_pow_mod_eq_iff_inv2_pow7 hMK_odd (hlt_fib s)).mp ?_
    rw [hdiv]; dsimp [s]; rw [hN_eq]; ring

private def sevenXHitShift (i : ℕ) : Option ℕ :=
  match i % 7 with
  | 0 => some 2
  | 4 => some 1
  | 5 => some 0
  | _ => none

private theorem sevenXHitShift_iff (i t : ℕ) :
    sevenXHitShift i = some t ↔ t < 3 ∧ (2 ^ t * (2 * i + 1)) % 7 = 4 := by
  unfold sevenXHitShift
  have hm : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
  rcases hm with h | h | h | h | h | h | h
  · simp only [h, Option.some.injEq]; constructor
    · rintro rfl; exact ⟨by decide, by omega⟩
    · rintro ⟨ht, hmod⟩; have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht3 with rfl | rfl | rfl <;> omega
  · simp only [h, reduceCtorEq, false_iff, not_and]; intro ht
    have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht3 with rfl | rfl | rfl <;> omega
  · simp only [h, reduceCtorEq, false_iff, not_and]; intro ht
    have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht3 with rfl | rfl | rfl <;> omega
  · simp only [h, reduceCtorEq, false_iff, not_and]; intro ht
    have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht3 with rfl | rfl | rfl <;> omega
  · simp only [h, Option.some.injEq]; constructor
    · rintro rfl; exact ⟨by decide, by omega⟩
    · rintro ⟨ht, hmod⟩; have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht3 with rfl | rfl | rfl <;> omega
  · simp only [h, Option.some.injEq]; constructor
    · rintro rfl; exact ⟨by decide, by omega⟩
    · rintro ⟨ht, hmod⟩; have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases ht3 with rfl | rfl | rfl <;> omega
  · simp only [h, reduceCtorEq, false_iff, not_and]; intro ht
    have ht3 : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht3 with rfl | rfl | rfl <;> omega

/-- **Universal Backward-Closed `7x + 1` Weighted Difference Inequality**: holds for ANY
backward-closed predicate `P` under `collatz7` and ANY weight functions `(c, wt)` with
`wt r ≤ c (r + s * 7 ^ (k - 2))`. -/
theorem sevenX_weighted_diff_ineq_pred {P : ℕ → Prop} (k : ℕ)
    (hback : ∀ n, 1 ≤ n → P (collatz7 n) → P n) (hk : 2 ≤ k)
    (c wt : ℕ → ℕ) (hwt : ∀ r < 7 ^ (k - 2), ∀ s < 7, wt r ≤ c (r + s * 7 ^ (k - 2)))
    {q : ℚ} (_hq : 0 ≤ q) :
    let N := 7 ^ (k - 1)
    let M := 7 ^ (k - 2)
    ∑ i ∈ Finset.range N, c ((8 * i + 4) % N) * piPredMod P (7 ^ k) (7 * i + 4) ⌊q / (8 : ℚ)⌋₊ +
    ∑ i ∈ Finset.range N,
      (match i % 7 with
       | 0 => wt ((8 * (i / 7)) % M) * piPredMod P (7 ^ k) (7 * i + 4) ⌊((7 : ℚ) / 8) * q⌋₊
       | 4 => wt ((4 * (i / 7) + 2) % M) * piPredMod P (7 ^ k) (7 * i + 4) ⌊((7 : ℚ) / 4) * q⌋₊
       | 5 => wt ((2 * (i / 7) + 1) % M) * piPredMod P (7 ^ k) (7 * i + 4) ⌊((7 : ℚ) / 2) * q⌋₊
       | _ => 0)
    ≤ ∑ i ∈ Finset.range N, c i * piPredMod P (7 ^ k) (7 * i + 4) ⌊q⌋₊ := by
  intro N M
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  have hN_eq : N = 7 * M := by
    calc N = 7 ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = 7 ^ (k - 2) * 7 := pow_succ 7 (k - 2)
      _ = 7 * M := mul_comm _ _
  have hMK_eq : 7 ^ k = 7 * N := by
    calc 7 ^ k = 7 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 7 ^ (k - 1) * 7 := pow_succ 7 (k - 1)
      _ = 7 * N := mul_comm _ _
  have hMK_odd : 7 ^ k % 2 = 1 := pow7_odd k
  have hN_odd : N % 2 = 1 := pow7_odd (k - 1)
  have hdouble : ∀ m, 1 ≤ m → P m → P (2 * m) := fun m hm hPm =>
    hback (2 * m) (by omega) (by rw [show collatz7 (2 * m) = m by simp [collatz7, collatzA]]; exact hPm)
  have hrhs_ge :
      (∑ i ∈ Finset.range N, c i * piPredMod P (7 ^ k) ((inv2Mod (7 ^ k))^[3] (7 * i + 4)) ⌊q / (8 : ℚ)⌋₊) +
      ∑ t ∈ Finset.range 3, ∑ j ∈ Finset.range N,
        c j * piPredOddMod7 P (7 ^ k) ((inv2Mod (7 ^ k))^[t] (7 * j + 4)) ⌊q / (2 ^ t : ℚ)⌋₊
      ≤ ∑ i ∈ Finset.range N, c i * piPredMod P (7 ^ k) (7 * i + 4) ⌊q⌋₊ := by
    rw [Finset.sum_comm (s := Finset.range 3), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hlt : 7 * i + 4 < 7 ^ k := by rw [hMK_eq]; omega
    have h1 := Nat.mul_le_mul_left (c i) (piPredMod7_iter_split_ge hdouble hMK_odd hlt 3 q)
    rw [mul_add, Finset.mul_sum] at h1
    simpa only [show (2 ^ 3 : ℚ) = 8 by norm_num] using h1
  have hterm1 :
      ∑ i ∈ Finset.range N, c ((8 * i + 4) % N) * piPredMod P (7 ^ k) (7 * i + 4) ⌊q / (8 : ℚ)⌋₊ =
        ∑ j ∈ Finset.range N, c j * piPredMod P (7 ^ k) ((inv2Mod (7 ^ k))^[3] (7 * j + 4)) ⌊q / (8 : ℚ)⌋₊ := by
    refine Finset.sum_bij (fun i _ => (8 * i + 4) % N) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)
    · intro i₁ hi₁ i₂ hi₂ heq
      rcases next7_bijective k hk ((8 * i₁ + 4) % N) (Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)) with ⟨i0, _, uniq⟩
      exact (uniq i₁ ⟨hi₁, rfl⟩).trans (uniq i₂ ⟨hi₂, heq.symm⟩).symm
    · intro j hj
      rcases next7_bijective k hk j hj with ⟨i0, ⟨hi0, hi0_eq⟩, _⟩
      exact ⟨i0, hi0, hi0_eq⟩
    · intro i hi; rw [Finset.mem_range] at hi
      have hlt_i : 7 * i + 4 < 7 ^ k := by rw [hMK_eq]; omega
      have hnxt_lt : (8 * i + 4) % N < N := Nat.mod_lt _ hN_pos
      have hlt_n : 7 * ((8 * i + 4) % N) + 4 < 7 ^ k := by rw [hMK_eq]; omega
      have hspec : (2 ^ 3 * (7 * i + 4)) % 7 ^ k = 7 * ((8 * i + 4) % N) + 4 := by
        simpa only [show 2 ^ 3 = 8 by decide] using next7_mod_spec k i hk
      have hinv := (two_pow_mod_eq_iff_inv2_pow7 hMK_odd hlt_n (m := 7 * i + 4) (t := 3)).mp hspec
      rw [Nat.mod_eq_of_lt hlt_i] at hinv; rw [← hinv]
  have hodd_rewrite : ∀ i : ℕ,
      (match i % 7 with
       | 0 => wt ((8 * (i / 7)) % M) * piPredMod P (7 ^ k) (7 * i + 4) ⌊((7 : ℚ) / 8) * q⌋₊
       | 4 => wt ((4 * (i / 7) + 2) % M) * piPredMod P (7 ^ k) (7 * i + 4) ⌊((7 : ℚ) / 4) * q⌋₊
       | 5 => wt ((2 * (i / 7) + 1) % M) * piPredMod P (7 ^ k) (7 * i + 4) ⌊((7 : ℚ) / 2) * q⌋₊
       | _ => 0) =
      (match sevenXHitShift i with
       | some t => wt (((2 ^ t * (2 * i + 1) - 4) / 7) % M) *
           piPredMod P (7 ^ k) (7 * i + 4) ⌊((7 : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
       | none => 0) := by
    intro i
    have hm : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
    rcases hm with h | h | h | h | h | h | h
    · simp only [sevenXHitShift, h, show (2 ^ (2 + 1) : ℚ) = 8 by norm_num]
      rw [show (2 ^ 2 * (2 * i + 1) - 4) / 7 = 8 * (i / 7) by omega]
    · simp only [sevenXHitShift, h]
    · simp only [sevenXHitShift, h]
    · simp only [sevenXHitShift, h]
    · simp only [sevenXHitShift, h, show (2 ^ (1 + 1) : ℚ) = 4 by norm_num]
      rw [show (2 ^ 1 * (2 * i + 1) - 4) / 7 = 4 * (i / 7) + 2 by omega]
    · simp only [sevenXHitShift, h, show (2 ^ (0 + 1) : ℚ) = 2 by norm_num]
      rw [show (2 ^ 0 * (2 * i + 1) - 4) / 7 = 2 * (i / 7) + 1 by omega]
    · simp only [sevenXHitShift, h]
  have hregroup : ∀ f : ℕ → ℕ,
      ∑ j ∈ Finset.range N, f j = ∑ r ∈ Finset.range M, ∑ s : Fin 7, f (r + s.val * M) := by
    intro f; rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun (p : Σ _ : ℕ, Fin 7) _ => p.1 + p.2.val * M) ?_ ?_ ?_ ?_).symm
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      refine Finset.mem_range.mpr ?_; rw [hN_eq]
      calc p.1 + p.2.val * M < M + p.2.val * M := Nat.add_lt_add_right hp.1 _
        _ = (p.2.val + 1) * M := by ring
        _ ≤ 7 * M := Nat.mul_le_mul_right _ p.2.isLt
    · intro ⟨r₁, s₁⟩ hp₁ ⟨r₂, s₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hdiv := congrArg (· / M) heq; have hmod := congrArg (· % M) heq
      rw [Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hp₁.1, zero_add,
          Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hp₂.1, zero_add] at hdiv
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₂.1] at hmod
      subst hmod; congr 1; exact Fin.ext hdiv
    · intro j hj; rw [Finset.mem_range] at hj
      have hlt_s : j / M < 7 := by rw [Nat.div_lt_iff_lt_mul hM_pos, ← hN_eq]; exact hj
      refine ⟨⟨j % M, ⟨j / M, hlt_s⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hM_pos), Finset.mem_univ _⟩, ?_⟩
      dsimp only; rw [mul_comm (j / M) M, Nat.mod_add_div]
    · intro _ _; rfl
  let idxMap : (Σ _ : ℕ, ℕ) → ℕ := fun p =>
    let w := ((inv2Mod N)^[p.1]) (7 * p.2 + 4)
    inv2Mod N (if w = 0 then N - 1 else w - 1)
  have hterm2 :
      ∑ i ∈ Finset.range N,
        (match sevenXHitShift i with
         | some t => wt (((2 ^ t * (2 * i + 1) - 4) / 7) % M) *
             piPredMod P (7 ^ k) (7 * i + 4) ⌊((7 : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
         | none => 0)
      ≤ ∑ t ∈ Finset.range 3, ∑ j ∈ Finset.range N,
          c j * piPredOddMod7 P (7 ^ k) ((inv2Mod (7 ^ k))^[t] (7 * j + 4)) ⌊q / (2 ^ t : ℚ)⌋₊ := by
    have hrhs_step :
        ∑ t ∈ Finset.range 3, ∑ j ∈ Finset.range N,
          c j * piPredOddMod7 P (7 ^ k) ((inv2Mod (7 ^ k))^[t] (7 * j + 4)) ⌊q / (2 ^ t : ℚ)⌋₊ =
        ∑ t ∈ Finset.range 3, ∑ r ∈ Finset.range M, ∑ s : Fin 7,
          c (r + s.val * M) * piPredOddMod7 P (7 ^ k) ((inv2Mod (7 ^ k))^[t] (7 * (r + s.val * M) + 4)) ⌊q / (2 ^ t : ℚ)⌋₊ :=
      Finset.sum_congr rfl fun _ _ => hregroup _
    rw [hrhs_step, Finset.sum_sigma']
    have hpt_le : ∀ p ∈ (Finset.range 3).sigma (fun _ => Finset.range M),
        (match sevenXHitShift (idxMap p) with
         | some t => wt (((2 ^ t * (2 * idxMap p + 1) - 4) / 7) % M) *
             piPredMod P (7 ^ k) (7 * idxMap p + 4) ⌊((7 : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
         | none => 0)
        ≤ ∑ s : Fin 7, c (p.2 + s.val * M) *
            piPredOddMod7 P (7 ^ k) ((inv2Mod (7 ^ k))^[p.1] (7 * (p.2 + s.val * M) + 4)) ⌊q / (2 ^ p.1 : ℚ)⌋₊ := by
      rintro ⟨t, r0⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rcases hp with ⟨ht, hr0⟩
      let w := ((inv2Mod N)^[t]) (7 * r0 + 4)
      have h7r0 : 7 * r0 + 4 < N := by rw [hN_eq]; omega
      have hw_lt : w < N := inv2_pow_lt7 hN_odd h7r0
      have hw_pos : 1 ≤ w := by
        by_contra h0; have hw0 : w = 0 := by omega
        have hp2 := two_pow_inv2_pow7 hN_odd h7r0 (t := t)
        change (2 ^ t * w) % N = 7 * r0 + 4 at hp2
        rw [hw0, mul_zero, Nat.zero_mod] at hp2; omega
      have hidx_eq : idxMap ⟨t, r0⟩ = inv2Mod N (w - 1) := by
        dsimp only [idxMap]; change inv2Mod N (if w = 0 then N - 1 else w - 1) = _
        simp only [show w ≠ 0 by omega, ↓reduceIte]
      have hi_lt : idxMap ⟨t, r0⟩ < N := by rw [hidx_eq]; exact inv2Mod_lt hN_odd (by omega)
      have hi_21 : (2 * idxMap ⟨t, r0⟩ + 1) % N = w := by
        rw [hidx_eq]
        have h2 := two_mul_inv2Mod hN_odd (by omega : w - 1 < N)
        have hadd : (2 * inv2Mod N (w - 1) + 1) % N = ((2 * inv2Mod N (w - 1)) % N + 1) % N := by
          rw [Nat.add_mod]; simp
        rw [hadd, h2, Nat.sub_add_cancel hw_pos, Nat.mod_eq_of_lt hw_lt]
      have h2t_rel : (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) % N = 7 * r0 + 4 := by
        calc (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) % N
            = (2 ^ t * ((2 * idxMap ⟨t, r0⟩ + 1) % N)) % N := (Nat.mul_mod_mod _ _ _).symm
          _ = (2 ^ t * w) % N := by rw [hi_21]
          _ = 7 * r0 + 4 := two_pow_inv2_pow7 hN_odd h7r0
      have h2t_7 : (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) % 7 = 4 := by
        have hd : 7 ∣ N := by rw [hN_eq]; exact dvd_mul_right 7 M
        rw [← Nat.mod_mod_of_dvd _ hd, h2t_rel]; omega
      have hthit_eq : sevenXHitShift (idxMap ⟨t, r0⟩) = some t :=
        (sevenXHitShift_iff _ _).mpr ⟨ht, h2t_7⟩
      have hdiv_r0 : ((2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1) - 4) / 7) % M = r0 := by
        let X := 2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)
        have hX_decomp : X = 7 * r0 + 4 + N * (X / N) := by
          have := (Nat.mod_add_div X N).symm; rwa [h2t_rel] at this
        have hsub : X - 4 = 7 * (r0 + M * (X / N)) := by
          have h1 : 7 * r0 + 4 + N * (X / N) = 7 * (r0 + M * (X / N)) + 4 := by rw [hN_eq]; ring
          omega
        rw [hsub, Nat.mul_div_cancel_left _ (by decide : 0 < 7), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0]
      rw [hthit_eq]; dsimp only; rw [hdiv_r0]
      have hfib_lb :
          wt r0 * ∑ s : Fin 7, piPredOddMod7 P (7 ^ k) ((inv2Mod (7 ^ k))^[t] (7 * (r0 + s.val * M) + 4)) ⌊q / (2 ^ t : ℚ)⌋₊ ≤
          ∑ s : Fin 7, c (r0 + s.val * M) * piPredOddMod7 P (7 ^ k) ((inv2Mod (7 ^ k))^[t] (7 * (r0 + s.val * M) + 4)) ⌊q / (2 ^ t : ℚ)⌋₊ := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ (hwt r0 hr0 s.val s.isLt)
      refine le_trans ?_ hfib_lb
      have hfib_eq := sum_inv2Pow_fiber7_pred P k r0 w ⌊q / (2 ^ t : ℚ)⌋₊ t hk hr0 hw_lt
        (by rw [two_pow_inv2_pow7 hN_odd h7r0 (t := t), Nat.mod_eq_of_lt h7r0])
      have hr_lt : 7 * idxMap ⟨t, r0⟩ + 4 < 7 ^ k := by rw [hMK_eq]; omega
      have hc0_eq : ((2 * (7 * idxMap ⟨t, r0⟩ + 4) - 1) / 7) % N = w := by
        have hnum : (2 * (7 * idxMap ⟨t, r0⟩ + 4) - 1) / 7 = 2 * idxMap ⟨t, r0⟩ + 1 := by omega
        rw [hnum, hi_21]
      have hfib_m := piPredMod7_le_sum_odd_fiber hback hk hr_lt (by omega) (q / (2 ^ t : ℚ))
      rw [hfib_eq, ← hc0_eq]
      refine Nat.mul_le_mul_left _ (le_trans ?_ hfib_m)
      refine piPredMod7_mono (Nat.floor_mono ?_)
      have hdiv_eq : (7 : ℚ) / (2 ^ (t + 1) : ℚ) * q = ((7 : ℚ) * (q / (2 ^ t : ℚ))) / 2 := by
        rw [pow_succ']; ring
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    have hinj : Set.InjOn idxMap (↑((Finset.range 3).sigma (fun _ => Finset.range M)) : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨t₁, r₁⟩ hp₁ ⟨t₂, r₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have h7r1 : 7 * r₁ + 4 < N := by rw [hN_eq]; omega
      have h7r2 : 7 * r₂ + 4 < N := by rw [hN_eq]; omega
      have hw_pos_of : ∀ t r0 (har : 7 * r0 + 4 < N), 1 ≤ ((inv2Mod N)^[t]) (7 * r0 + 4) := by
        intro t r0 har; by_contra h0; have hw0 : ((inv2Mod N)^[t]) (7 * r0 + 4) = 0 := by omega
        have hp := two_pow_inv2_pow7 hN_odd har (t := t)
        rw [hw0, mul_zero, Nat.zero_mod] at hp; omega
      have hhi_21 : ∀ t r0 (har : 7 * r0 + 4 < N),
          (2 * idxMap ⟨t, r0⟩ + 1) % N = ((inv2Mod N)^[t]) (7 * r0 + 4) := by
        intro t r0 har
        have hw_lt := inv2_pow_lt7 hN_odd har (t := t)
        have hw_pos := hw_pos_of t r0 har
        dsimp only [idxMap]; simp only [show ((inv2Mod N)^[t]) (7 * r0 + 4) ≠ 0 by omega, ↓reduceIte]
        have h2 := two_mul_inv2Mod hN_odd (by omega : ((inv2Mod N)^[t]) (7 * r0 + 4) - 1 < N)
        have hadd : (2 * inv2Mod N (((inv2Mod N)^[t]) (7 * r0 + 4) - 1) + 1) % N =
            ((2 * inv2Mod N (((inv2Mod N)^[t]) (7 * r0 + 4) - 1)) % N + 1) % N := by rw [Nat.add_mod]; simp
        rw [hadd, h2, Nat.sub_add_cancel hw_pos, Nat.mod_eq_of_lt hw_lt]
      have hd : 7 ∣ N := by rw [hN_eq]; exact dvd_mul_right 7 M
      have hrel1 : (2 ^ t₁ * (2 * idxMap ⟨t₁, r₁⟩ + 1)) % N = 7 * r₁ + 4 := by
        rw [← Nat.mul_mod_mod, hhi_21 t₁ r₁ h7r1, two_pow_inv2_pow7 hN_odd h7r1]
      have hrel2 : (2 ^ t₂ * (2 * idxMap ⟨t₂, r₂⟩ + 1)) % N = 7 * r₂ + 4 := by
        rw [← Nat.mul_mod_mod, hhi_21 t₂ r₂ h7r2, two_pow_inv2_pow7 hN_odd h7r2]
      have hth1 : sevenXHitShift (idxMap ⟨t₁, r₁⟩) = some t₁ :=
        (sevenXHitShift_iff _ _).mpr ⟨hp₁.1, by rw [← Nat.mod_mod_of_dvd _ hd, hrel1]; omega⟩
      have hth2 : sevenXHitShift (idxMap ⟨t₂, r₂⟩) = some t₂ :=
        (sevenXHitShift_iff _ _).mpr ⟨hp₂.1, by rw [← Nat.mod_mod_of_dvd _ hd, hrel2]; omega⟩
      rw [heq] at hth1
      have ht_eq : t₁ = t₂ := Option.some.inj (hth1.symm.trans hth2)
      subst ht_eq; rw [heq] at hrel1
      have hr_eq : r₁ = r₂ := by omega
      subst hr_eq; rfl
    have hsum_eq_img :
        ∑ i ∈ Finset.range N,
          (match sevenXHitShift i with
           | some t => wt (((2 ^ t * (2 * i + 1) - 4) / 7) % M) *
               piPredMod P (7 ^ k) (7 * i + 4) ⌊((7 : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
           | none => 0) =
        ∑ i ∈ ((Finset.range 3).sigma (fun _ => Finset.range M)).image idxMap,
          (match sevenXHitShift i with
           | some t => wt (((2 ^ t * (2 * i + 1) - 4) / 7) % M) *
               piPredMod P (7 ^ k) (7 * i + 4) ⌊((7 : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
           | none => 0) := by
      have himg_sub : ((Finset.range 3).sigma (fun _ => Finset.range M)).image idxMap ⊆ Finset.range N := by
        intro i hi; rw [Finset.mem_image] at hi; rcases hi with ⟨⟨t, r0⟩, hp, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        have h7r0 : 7 * r0 + 4 < N := by rw [hN_eq]; omega
        have hw_lt : ((inv2Mod N)^[t]) (7 * r0 + 4) < N := inv2_pow_lt7 hN_odd h7r0
        refine Finset.mem_range.mpr ?_; dsimp only [idxMap]; split_ifs
        · exact inv2Mod_lt hN_odd (by omega)
        · exact inv2Mod_lt hN_odd (by omega)
      symm; refine Finset.sum_subset himg_sub ?_
      intro i hi hnot
      cases hth : sevenXHitShift i with
      | none => rfl
      | some t =>
          exfalso; apply hnot
          have hth_p := (sevenXHitShift_iff i t).mp hth
          let r0 := ((2 ^ t * (2 * i + 1) - 4) / 7) % M
          have hr0_lt : r0 < M := Nat.mod_lt _ hM_pos
          rw [Finset.mem_image]
          refine ⟨⟨t, r0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hth_p.1, Finset.mem_range.mpr hr0_lt⟩, ?_⟩
          have h7r0 : 7 * r0 + 4 < N := by rw [hN_eq]; omega
          have h2ti_N : (2 ^ t * (2 * i + 1)) % N = 7 * r0 + 4 := by
            let X := 2 ^ t * (2 * i + 1)
            have hX_eq : X = 7 * ((X - 4) / 7) + 4 := by have := hth_p.2; omega
            have hdm : (X - 4) / 7 = r0 + M * (((X - 4) / 7) / M) := (Nat.mod_add_div _ M).symm
            have hX_full : X = (7 * r0 + 4) + N * (((X - 4) / 7) / M) := by
              calc X = 7 * (r0 + M * (((X - 4) / 7) / M)) + 4 := by rw [← hdm]; exact hX_eq
                _ = (7 * r0 + 4) + (7 * M) * (((X - 4) / 7) / M) := by ring
                _ = (7 * r0 + 4) + N * (((X - 4) / 7) / M) := by rw [← hN_eq]
            change X % N = 7 * r0 + 4
            rw [hX_full, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h7r0]
          have hrel_w : (2 * i + 1) % N = ((inv2Mod N)^[t]) (7 * r0 + 4) :=
            (two_pow_mod_eq_iff_inv2_pow7 hN_odd h7r0 (m := 2 * i + 1) (t := t)).mp h2ti_N
          let w := ((inv2Mod N)^[t]) (7 * r0 + 4)
          have hw_lt : w < N := inv2_pow_lt7 hN_odd h7r0
          have hw_pos : 1 ≤ w := by
            by_contra h0; have : w = 0 := by omega
            have hp := two_pow_inv2_pow7 hN_odd h7r0 (t := t)
            change (2 ^ t * w) % N = 7 * r0 + 4 at hp
            rw [this, mul_zero, Nat.zero_mod] at hp; omega
          have hsub1 : (2 * i) % N = w - 1 := by
            have h2i_sub : (2 * i) % N < N := Nat.mod_lt _ hN_pos
            have hadd : (2 * i + 1) % N = ((2 * i) % N + 1) % N := by rw [Nat.add_mod]; simp
            rw [hadd] at hrel_w; change ((2 * i) % N + 1) % N = w at hrel_w
            by_cases hwrap : (2 * i) % N + 1 < N
            · rw [Nat.mod_eq_of_lt hwrap] at hrel_w; omega
            · have : (2 * i) % N + 1 = N := by omega
              rw [this, Nat.mod_self] at hrel_w; omega
          dsimp only [idxMap]; change inv2Mod N (if w = 0 then N - 1 else w - 1) = i
          simp only [show w ≠ 0 by omega, ↓reduceIte]
          have hiff := (two_mul_mod_eq_iff_inv2 hN_odd (by omega : w - 1 < N) (m := i)).mp hsub1
          rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)] at hiff; exact hiff.symm
    rw [hsum_eq_img, Finset.sum_image hinj]
    exact Finset.sum_le_sum hpt_le
  rw [hterm1, Finset.sum_congr rfl (fun i _ => hodd_rewrite i)]
  exact le_trans (Nat.add_le_add_left hterm2 _) hrhs_ge

private theorem rat_pow_ge_one_add_mul7 {q : ℚ} (hq : 1 ≤ q) (n : ℕ) :
    1 + (n : ℚ) * (q - 1) ≤ q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ']; have hq_nn : 0 ≤ q := by linarith
      have hmul := mul_le_mul_of_nonneg_left ih hq_nn
      have hsq : 0 ≤ (n : ℚ) * (q - 1) ^ 2 := by positivity
      push_cast; nlinarith

private theorem exists_tSeed_ge_nat7 {rho : ℚ} (hrho : 1 < rho) (b : ℕ) :
    ∃ t : ℕ, (b : ℚ) ≤ rho ^ t := by
  let t := Nat.ceil ((b : ℚ) / (rho - 1))
  refine ⟨t, ?_⟩
  have h1 : (b : ℚ) / (rho - 1) ≤ (t : ℚ) := Nat.le_ceil _
  have h2 : (b : ℚ) ≤ (t : ℚ) * (rho - 1) := (div_le_iff₀ (by linarith)).mp h1
  have h3 := rat_pow_ge_one_add_mul7 (le_of_lt hrho) t
  linarith

/-- **Function-Based Universal Backward-Closed `7x + 1` Discrete-Mellin Theorem**:
lifts ANY verified weight functions `(c, wt)` for `P7 : KL7Params` to
`∃ C > 0, ∀ X ≥ b, X ^ P7.a ≤ C * (piPred P X) ^ P7.b`. -/
theorem piPred7_pow_lower_bound_of_fn (P7 : KL7Params) (hok : P7.ok = true)
    (c wt : ℕ → ℕ)
    (hwt : ∀ r < 7 ^ (P7.k - 2), ∀ s < 7, wt r ≤ c (r + s * 7 ^ (P7.k - 2)))
    (hc_bd : ∀ i < 7 ^ (P7.k - 1), 1 ≤ c i ∧ c i ≤ P7.cmx)
    (hstep : ∀ i < 7 ^ (P7.k - 1),
      P7.wl * c i + 1 ≤
        P7.w8 * c ((8 * i + 4) % 7 ^ (P7.k - 1)) +
        match i % 7 with
        | 0 => P7.w7_8 * wt ((8 * (i / 7)) % 7 ^ (P7.k - 2))
        | 4 => P7.w7_4 * wt ((4 * (i / 7) + 2) % 7 ^ (P7.k - 2))
        | 5 => P7.w7_2 * wt ((2 * (i / 7) + 1) % 7 ^ (P7.k - 2))
        | _ => 0)
    {P : ℕ → Prop} (hback : ∀ n, 1 ≤ n → P (collatz7 n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb7 : b % 7 = 4) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ P7.a ≤ C * (piPred P X) ^ P7.b := by
  have hok' := hok
  unfold KL7Params.ok at hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk2, ha_pos⟩, hab⟩, hrhoD_pos⟩, hrho_lt⟩, hmuD_pos⟩, hmu_lt⟩,
    hwl_pos⟩, hcmx_pos⟩, hd8_pos⟩, _hw8_le⟩, hexp⟩, hd8_step⟩, hw8_le⟩,
    hd7_8_step⟩, hw7_8_le⟩, hd7_4_step⟩, hw7_4_le⟩, hd7_2_step⟩, hw7_2_le⟩
  let rho : ℚ := (P7.rhoN : ℚ) / (P7.rhoD : ℚ)
  let mu : ℚ := (P7.muN : ℚ) / (P7.muD : ℚ)
  let N : ℕ := 7 ^ (P7.k - 1)
  let M : ℕ := 7 ^ (P7.k - 2)
  have hrhoD_q : (0 : ℚ) < P7.rhoD := by exact_mod_cast hrhoD_pos
  have hmuD_q : (0 : ℚ) < P7.muD := by exact_mod_cast hmuD_pos
  have hmuN_q : (0 : ℚ) < P7.muN := by exact_mod_cast (show 0 < P7.muN by omega)
  have hwl_q : (0 : ℚ) < P7.wl := by exact_mod_cast hwl_pos
  have hrho_gt1 : 1 < rho := (one_lt_div hrhoD_q).mpr (by exact_mod_cast hrho_lt)
  have hmu_gt1 : 1 < mu := (one_lt_div hmuD_q).mpr (by exact_mod_cast hmu_lt)
  have hmu_pos : 0 < mu := lt_trans zero_lt_one hmu_gt1
  have hrho_nn : 0 ≤ rho := le_trans zero_le_one (le_of_lt hrho_gt1)
  have hrho_exp_le : rho ^ P7.a ≤ mu ^ P7.b := by
    dsimp [rho, mu]; rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (pow_pos hmuD_q _)]
    exact_mod_cast hexp
  have hstep_d8 : 1 ≤ ((1 : ℚ) / 8) * rho ^ P7.d8 := by
    dsimp [rho]; rw [div_pow, one_div_mul_eq_div, div_div, one_le_div (by positivity), mul_comm]
    exact_mod_cast hd8_step
  have hstep_d7_8 : 1 ≤ ((7 : ℚ) / 8) * rho ^ P7.d7_8 := by
    dsimp [rho]; rw [div_pow, div_mul_div_comm, one_le_div (by positivity)]
    exact_mod_cast hd7_8_step
  have hstep_d7_4 : rho ^ P7.d7_4 ≤ (7 : ℚ) / 4 := by
    dsimp [rho]; rw [div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (by positivity)]
    have hq : (4 : ℚ) * (P7.rhoN : ℚ) ^ P7.d7_4 ≤ 7 * (P7.rhoD : ℚ) ^ P7.d7_4 := by exact_mod_cast hd7_4_step
    linarith only [hq]
  have hstep_d7_2 : rho ^ P7.d7_2 ≤ (7 : ℚ) / 2 := by
    dsimp [rho]; rw [div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (by positivity)]
    have hq : (2 : ℚ) * (P7.rhoN : ℚ) ^ P7.d7_2 ≤ 7 * (P7.rhoD : ℚ) ^ P7.d7_2 := by exact_mod_cast hd7_2_step
    linarith only [hq]
  have hw8_q : (P7.w8 : ℚ) / P7.wl ≤ (mu⁻¹) ^ P7.d8 := by
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuN_q _)]
    have : (P7.w8 : ℚ) * P7.muN ^ P7.d8 ≤ P7.wl * P7.muD ^ P7.d8 := by exact_mod_cast hw8_le
    linarith only [this]
  have hw7_8_q : (P7.w7_8 : ℚ) / P7.wl ≤ (mu⁻¹) ^ P7.d7_8 := by
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuN_q _)]
    have : (P7.w7_8 : ℚ) * P7.muN ^ P7.d7_8 ≤ P7.wl * P7.muD ^ P7.d7_8 := by exact_mod_cast hw7_8_le
    linarith only [this]
  have hw7_4_q : (P7.w7_4 : ℚ) / P7.wl ≤ mu ^ P7.d7_4 := by
    dsimp [mu]; rw [div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuD_q _)]
    have : (P7.w7_4 : ℚ) * P7.muD ^ P7.d7_4 ≤ P7.wl * P7.muN ^ P7.d7_4 := by exact_mod_cast hw7_4_le
    linarith only [this]
  have hw7_2_q : (P7.w7_2 : ℚ) / P7.wl ≤ mu ^ P7.d7_2 := by
    dsimp [mu]; rw [div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuD_q _)]
    have : (P7.w7_2 : ℚ) * P7.muD ^ P7.d7_2 ≤ P7.wl * P7.muN ^ P7.d7_2 := by exact_mod_cast hw7_2_le
    linarith only [this]
  let dSum : ℕ := P7.d8 + P7.d7_8
  rcases exists_tSeed_ge_nat7 hrho_gt1 b with ⟨tSeed, hb_le_rho⟩
  let Xcut : ℕ := ⌊rho ^ tSeed⌋₊ + 1
  have hXcut_pos : 1 ≤ Xcut := Nat.succ_le_succ (Nat.zero_le _)
  have hcut_lt : rho ^ tSeed < (Xcut : ℚ) := by dsimp [Xcut]; push_cast; exact Nat.lt_floor_add_one _
  let Cbig : ℕ := P7.rhoN ^ P7.a * (P7.wl * dSum * P7.cmx * P7.muN ^ tSeed) ^ P7.b
  let C : ℕ := max Cbig (Xcut ^ P7.a)
  have hCbig_pos : 0 < Cbig :=
    Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwl_pos (by omega)) hcmx_pos)
        (Nat.pow_pos (by omega))))
  refine ⟨C, lt_of_lt_of_le hCbig_pos (le_max_left _ _), fun X hX => ?_⟩
  by_cases hX_lt : X < Xcut
  · have hpi1 : 1 ≤ piPred P X := by
      unfold piPred
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hX⟩, hPb⟩⟩
    have hpow1 : 1 ≤ (piPred P X) ^ P7.b := Nat.one_le_pow P7.b _ hpi1
    calc X ^ P7.a ≤ Xcut ^ P7.a := Nat.pow_le_pow_left (le_of_lt hX_lt) P7.a
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (piPred P X) ^ P7.b := Nat.mul_le_mul_left C hpow1
  · have hX_ge : Xcut ≤ X := not_lt.mp hX_lt
    rcases exists_grid_bracket_gen hrho_gt1 hXcut_pos hX_ge hcut_lt with ⟨K_end, htSeed_le, hK_le, hK_lt⟩
    let S : ℕ → ℚ := fun i =>
      ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ t⌋₊ : ℚ)
    have hS_nn : ∀ i, 0 ≤ S i := fun i =>
      Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg (by positivity) t) (Nat.cast_nonneg _)
    have hmono_mod : ∀ i (y₁ y₂ : ℚ), y₁ ≤ y₂ →
        piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊y₁⌋₊ ≤ piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊y₂⌋₊ :=
      fun _ _ _ hle => piPredMod7_mono (Nat.floor_mono hle)
    have hvanish : ∀ i (y : ℚ), y < (4 : ℚ) → piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊y⌋₊ = 0 := by
      intro i y hy
      by_cases hneg : y ≤ 0
      · rw [Nat.floor_of_nonpos hneg]; exact piPredMod7_zero_of_lt (by omega)
      · have hfl : ⌊y⌋₊ < 4 := (Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))).mpr hy
        exact piPredMod7_zero_of_lt (by omega)
    have hstep_sum :
        (∑ i ∈ Finset.range N, (c ((8 * i + 4) % N) : ℚ) *
            ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((1 : ℚ) / 8) * rho ^ t⌋₊ : ℚ)) +
        (∑ i ∈ Finset.range N,
            (match i % 7 with
             | 0 => (wt ((8 * (i / 7)) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 8) * rho ^ t⌋₊ : ℚ)
             | 4 => (wt ((4 * (i / 7) + 2) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 4) * rho ^ t⌋₊ : ℚ)
             | 5 => (wt ((2 * (i / 7) + 1) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 2) * rho ^ t⌋₊ : ℚ)
             | _ => 0))
        ≤ ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
      have hterm_t : ∀ t ∈ Finset.range (K_end + 1),
          (mu⁻¹) ^ t *
            ((∑ i ∈ Finset.range N, (c ((8 * i + 4) % N) : ℚ) * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((1 : ℚ) / 8) * rho ^ t⌋₊ : ℚ)) +
             (∑ i ∈ Finset.range N,
               (match i % 7 with
                | 0 => (wt ((8 * (i / 7)) % M) : ℚ) * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 8) * rho ^ t⌋₊ : ℚ)
                | 4 => (wt ((4 * (i / 7) + 2) % M) : ℚ) * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 4) * rho ^ t⌋₊ : ℚ)
                | 5 => (wt ((2 * (i / 7) + 1) % M) : ℚ) * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 2) * rho ^ t⌋₊ : ℚ)
                | _ => 0)))
          ≤ (mu⁻¹) ^ t * ∑ i ∈ Finset.range N, (c i : ℚ) * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ t⌋₊ : ℚ) := by
        intro t _; refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) t)
        have hnat := sevenX_weighted_diff_ineq_pred P7.k hback hk2 c wt hwt (pow_nonneg hrho_nn t)
        have hq' : ((∑ i ∈ Finset.range N, c ((8 * i + 4) % N) * piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ t / (8 : ℚ)⌋₊ +
            ∑ i ∈ Finset.range N,
              (match i % 7 with
               | 0 => wt ((8 * (i / 7)) % M) * piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 8) * rho ^ t⌋₊
               | 4 => wt ((4 * (i / 7) + 2) % M) * piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 4) * rho ^ t⌋₊
               | 5 => wt ((2 * (i / 7) + 1) % M) * piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 2) * rho ^ t⌋₊
               | _ => 0) : ℕ) : ℚ)
            ≤ ((∑ i ∈ Finset.range N, c i * piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ t⌋₊ : ℕ) : ℚ) := by
          exact_mod_cast hnat
        have hdiv : rho ^ t / (8 : ℚ) = ((1 : ℚ) / 8) * rho ^ t := by ring
        rw [hdiv] at hq'
        have hcast_m : ∀ i,
            ((match i % 7 with
              | 0 => wt ((8 * (i / 7)) % M) * piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 8) * rho ^ t⌋₊
              | 4 => wt ((4 * (i / 7) + 2) % M) * piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 4) * rho ^ t⌋₊
              | 5 => wt ((2 * (i / 7) + 1) % M) * piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 2) * rho ^ t⌋₊
              | _ => 0 : ℕ) : ℚ) =
            (match i % 7 with
              | 0 => (wt ((8 * (i / 7)) % M) : ℚ) * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 8) * rho ^ t⌋₊ : ℚ)
              | 4 => (wt ((4 * (i / 7) + 2) % M) : ℚ) * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 4) * rho ^ t⌋₊ : ℚ)
              | 5 => (wt ((2 * (i / 7) + 1) % M) : ℚ) * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 2) * rho ^ t⌋₊ : ℚ)
              | _ => 0) := by
          intro i
          have hm : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
          rcases hm with h | h | h | h | h | h | h <;> simp [h]
        simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, hcast_m] using hq'
      have hsum_t := Finset.sum_le_sum hterm_t
      have hswap1 : ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (c ((8 * i + 4) % N) : ℚ) * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((1 : ℚ) / 8) * rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c ((8 * i + 4) % N) : ℚ) *
            ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((1 : ℚ) / 8) * rho ^ t⌋₊ : ℚ) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      have hswap2 : ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N,
              (match i % 7 with
               | 0 => (wt ((8 * (i / 7)) % M) : ℚ) * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 8) * rho ^ t⌋₊ : ℚ)
               | 4 => (wt ((4 * (i / 7) + 2) % M) : ℚ) * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 4) * rho ^ t⌋₊ : ℚ)
               | 5 => (wt ((2 * (i / 7) + 1) % M) : ℚ) * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 2) * rho ^ t⌋₊ : ℚ)
               | _ => 0) =
          ∑ i ∈ Finset.range N,
            (match i % 7 with
             | 0 => (wt ((8 * (i / 7)) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 8) * rho ^ t⌋₊ : ℚ)
             | 4 => (wt ((4 * (i / 7) + 2) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 4) * rho ^ t⌋₊ : ℚ)
             | 5 => (wt ((2 * (i / 7) + 1) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 2) * rho ^ t⌋₊ : ℚ)
             | _ => 0) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hm : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
        rcases hm with h | h | h | h | h | h | h <;> simp only [h]
        · refine Finset.sum_congr rfl fun t _ => by ring
        · simp
        · simp
        · simp
        · refine Finset.sum_congr rfl fun t _ => by ring
        · refine Finset.sum_congr rfl fun t _ => by ring
        · simp
      have hswapR : ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (c i : ℚ) * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
        dsimp only [S]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      rw [← hswap1, ← hswap2, ← hswapR, ← Finset.sum_add_distrib]
      simpa only [← mul_add] using hsum_t
    have hbd1 : ∀ i ∈ Finset.range N,
        ((P7.w8 : ℚ) / P7.wl * S i - (P7.d8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ)) *
          (c ((8 * i + 4) % N) : ℚ) ≤
        (c ((8 * i + 4) % N) : ℚ) *
          ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((1 : ℚ) / 8) * rho ^ t⌋₊ : ℚ) := by
      intro i _; rw [mul_comm _ (c _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hsh := mellin_backward_shift_ge (fun y => piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊y⌋₊)
        (fun h => hmono_mod i _ _ h) rho mu ((1 : ℚ) / 8) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by positivity) P7.d8 K_end hstep_d8
      have hmul_w : (P7.w8 : ℚ) / P7.wl * S i ≤ (mu⁻¹) ^ P7.d8 * S i := mul_le_mul_of_nonneg_right hw8_q (hS_nn i)
      linarith only [hsh, hmul_w]
    have hbd2 : ∀ i ∈ Finset.range N,
        (match i % 7 with
         | 0 => ((P7.w7_8 : ℚ) / P7.wl * S i - (P7.d7_8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ)) *
             (wt ((8 * (i / 7)) % M) : ℚ)
         | 4 => ((P7.w7_4 : ℚ) / P7.wl * S i) * (wt ((4 * (i / 7) + 2) % M) : ℚ)
         | 5 => ((P7.w7_2 : ℚ) / P7.wl * S i) * (wt ((2 * (i / 7) + 1) % M) : ℚ)
         | _ => 0) ≤
        (match i % 7 with
         | 0 => (wt ((8 * (i / 7)) % M) : ℚ) *
             ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 8) * rho ^ t⌋₊ : ℚ)
         | 4 => (wt ((4 * (i / 7) + 2) % M) : ℚ) *
             ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 4) * rho ^ t⌋₊ : ℚ)
         | 5 => (wt ((2 * (i / 7) + 1) % M) : ℚ) *
             ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊((7 : ℚ) / 2) * rho ^ t⌋₊ : ℚ)
         | _ => 0) := by
      intro i _
      have hm : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
      rcases hm with h | h | h | h | h | h | h <;> simp only [h]
      · rw [mul_comm _ (wt _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_backward_shift_ge (fun y => piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) rho mu ((7 : ℚ) / 8) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by positivity) P7.d7_8 K_end hstep_d7_8
        have hw := mul_le_mul_of_nonneg_right hw7_8_q (hS_nn i)
        linarith only [hsh, hw]
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · rw [mul_comm _ (wt _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_forward_shift_gen (fun y => piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) (y0 := (4 : ℚ)) (fun h => hvanish i _ h)
          rho mu ((7 : ℚ) / 4) hrho_gt1 hmu_pos P7.d7_4 K_end (lt_of_le_of_lt hstep_d7_4 (by norm_num)) hstep_d7_4
        exact le_trans (mul_le_mul_of_nonneg_right hw7_4_q (hS_nn i)) hsh
      · rw [mul_comm _ (wt _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_forward_shift_gen (fun y => piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) (y0 := (4 : ℚ)) (fun h => hvanish i _ h)
          rho mu ((7 : ℚ) / 2) hrho_gt1 hmu_pos P7.d7_2 K_end (lt_of_le_of_lt hstep_d7_2 (by norm_num)) hstep_d7_2
        exact le_trans (mul_le_mul_of_nonneg_right hw7_2_q (hS_nn i)) hsh
      · exact le_rfl
    have htot := le_trans (add_le_add (Finset.sum_le_sum hbd1) (Finset.sum_le_sum hbd2)) hstep_sum
    have hcoeff_ge : ∀ i ∈ Finset.range N,
        (1 : ℚ) / P7.wl * S i ≤
          (((P7.w8 : ℚ) / P7.wl * c ((8 * i + 4) % N) +
            (match i % 7 with
             | 0 => (P7.w7_8 : ℚ) / P7.wl * wt ((8 * (i / 7)) % M)
             | 4 => (P7.w7_4 : ℚ) / P7.wl * wt ((4 * (i / 7) + 2) % M)
             | 5 => (P7.w7_2 : ℚ) / P7.wl * wt ((2 * (i / 7) + 1) % M)
             | _ => 0)) - c i) * S i := by
      intro i hi; rw [Finset.mem_range] at hi
      refine mul_le_mul_of_nonneg_right ?_ (hS_nn i)
      have hst := hstep i hi; have hwl_ne : (P7.wl : ℚ) ≠ 0 := ne_of_gt hwl_q
      have hm : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
      rcases hm with h | h | h | h | h | h | h <;> simp only [h] at hst ⊢
      · have hq : (P7.wl : ℚ) * c i + 1 ≤ P7.w8 * c ((8 * i + 4) % N) + P7.w7_8 * wt ((8 * (i / 7)) % M) := by exact_mod_cast hst
        have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hwl_q)
        have h1 : ((P7.wl : ℚ) * c i + 1) / P7.wl = (c i : ℚ) + 1 / P7.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
        have h2 : ((P7.w8 : ℚ) * c ((8 * i + 4) % N) + P7.w7_8 * wt ((8 * (i / 7)) % M)) / P7.wl =
            (P7.w8 : ℚ) / P7.wl * c ((8 * i + 4) % N) + (P7.w7_8 : ℚ) / P7.wl * wt ((8 * (i / 7)) % M) := by ring
        linarith only [hdiv, h1, h2]
      · have hq : (P7.wl : ℚ) * c i + 1 ≤ P7.w8 * c ((8 * i + 4) % N) := by exact_mod_cast (by omega : P7.wl * c i + 1 ≤ P7.w8 * c ((8 * i + 4) % N))
        have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hwl_q)
        have h1 : ((P7.wl : ℚ) * c i + 1) / P7.wl = (c i : ℚ) + 1 / P7.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
        have h2 : ((P7.w8 : ℚ) * c ((8 * i + 4) % N)) / P7.wl = (P7.w8 : ℚ) / P7.wl * c ((8 * i + 4) % N) := by ring
        linarith only [hdiv, h1, h2]
      · have hq : (P7.wl : ℚ) * c i + 1 ≤ P7.w8 * c ((8 * i + 4) % N) := by exact_mod_cast (by omega : P7.wl * c i + 1 ≤ P7.w8 * c ((8 * i + 4) % N))
        have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hwl_q)
        have h1 : ((P7.wl : ℚ) * c i + 1) / P7.wl = (c i : ℚ) + 1 / P7.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
        have h2 : ((P7.w8 : ℚ) * c ((8 * i + 4) % N)) / P7.wl = (P7.w8 : ℚ) / P7.wl * c ((8 * i + 4) % N) := by ring
        linarith only [hdiv, h1, h2]
      · have hq : (P7.wl : ℚ) * c i + 1 ≤ P7.w8 * c ((8 * i + 4) % N) := by exact_mod_cast (by omega : P7.wl * c i + 1 ≤ P7.w8 * c ((8 * i + 4) % N))
        have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hwl_q)
        have h1 : ((P7.wl : ℚ) * c i + 1) / P7.wl = (c i : ℚ) + 1 / P7.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
        have h2 : ((P7.w8 : ℚ) * c ((8 * i + 4) % N)) / P7.wl = (P7.w8 : ℚ) / P7.wl * c ((8 * i + 4) % N) := by ring
        linarith only [hdiv, h1, h2]
      · have hq : (P7.wl : ℚ) * c i + 1 ≤ P7.w8 * c ((8 * i + 4) % N) + P7.w7_4 * wt ((4 * (i / 7) + 2) % M) := by exact_mod_cast hst
        have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hwl_q)
        have h1 : ((P7.wl : ℚ) * c i + 1) / P7.wl = (c i : ℚ) + 1 / P7.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
        have h2 : ((P7.w8 : ℚ) * c ((8 * i + 4) % N) + P7.w7_4 * wt ((4 * (i / 7) + 2) % M)) / P7.wl =
            (P7.w8 : ℚ) / P7.wl * c ((8 * i + 4) % N) + (P7.w7_4 : ℚ) / P7.wl * wt ((4 * (i / 7) + 2) % M) := by ring
        linarith only [hdiv, h1, h2]
      · have hq : (P7.wl : ℚ) * c i + 1 ≤ P7.w8 * c ((8 * i + 4) % N) + P7.w7_2 * wt ((2 * (i / 7) + 1) % M) := by exact_mod_cast hst
        have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hwl_q)
        have h1 : ((P7.wl : ℚ) * c i + 1) / P7.wl = (c i : ℚ) + 1 / P7.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
        have h2 : ((P7.w8 : ℚ) * c ((8 * i + 4) % N) + P7.w7_2 * wt ((2 * (i / 7) + 1) % M)) / P7.wl =
            (P7.w8 : ℚ) / P7.wl * c ((8 * i + 4) % N) + (P7.w7_2 : ℚ) / P7.wl * wt ((2 * (i / 7) + 1) % M) := by ring
        linarith only [hdiv, h1, h2]
      · have hq : (P7.wl : ℚ) * c i + 1 ≤ P7.w8 * c ((8 * i + 4) % N) := by exact_mod_cast (by omega : P7.wl * c i + 1 ≤ P7.w8 * c ((8 * i + 4) % N))
        have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hwl_q)
        have h1 : ((P7.wl : ℚ) * c i + 1) / P7.wl = (c i : ℚ) + 1 / P7.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
        have h2 : ((P7.w8 : ℚ) * c ((8 * i + 4) % N)) / P7.wl = (P7.w8 : ℚ) / P7.wl * c ((8 * i + 4) % N) := by ring
        linarith only [hdiv, h1, h2]
    have hwt_le_cmx : ∀ r < M, wt r ≤ P7.cmx := fun r hr => by
      have hNM : N = 7 * M := by
        calc N = 7 ^ ((P7.k - 2) + 1) := by dsimp [N]; congr 1; omega
          _ = 7 ^ (P7.k - 2) * 7 := pow_succ 7 (P7.k - 2)
          _ = 7 * M := mul_comm _ _
      have hrN : r < N := by omega
      have hz := hwt r hr 0 (by decide); rw [zero_mul, add_zero] at hz
      exact le_trans hz (hc_bd r hrN).2
    have hsum_pi : ∑ i ∈ Finset.range N, piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ ≤ piPred P X := by
      have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
          (fun i => (Finset.Icc 1 ⌊rho ^ K_end⌋₊).filter (fun n => n % 7 ^ P7.k = 7 * i + 4 ∧ P n)) := by
        intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      have hfl_le : ⌊rho ^ K_end⌋₊ ≤ X := by rw [← Nat.floor_natCast (R := ℚ) X]; exact Nat.floor_mono hK_le
      unfold piPredMod piPred; rw [← Finset.card_biUnion hdisj_i]; apply Finset.card_le_card
      intro n hn; rcases Finset.mem_biUnion.mp hn with ⟨i, _, hni⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hni ⊢
      exact ⟨⟨hni.1.1, le_trans hni.1.2 hfl_le⟩, hni.2.2⟩
    have hsum_pi_q : ∑ i ∈ Finset.range N, (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ) ≤ (piPred P X : ℚ) := by
      exact_mod_cast hsum_pi
    have htail_ub :
        (∑ i ∈ Finset.range N, (P7.d8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ) *
            (c ((8 * i + 4) % N) : ℚ)) +
        (∑ i ∈ Finset.range N,
            (match i % 7 with
             | 0 => (P7.d7_8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ) *
                 (wt ((8 * (i / 7)) % M) : ℚ)
             | _ => 0))
        ≤ (dSum : ℚ) * P7.cmx * (mu⁻¹) ^ K_end * piPred P X := by
      have hcomb_i : ∀ i ∈ Finset.range N,
          ((P7.d8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ) *
              (c ((8 * i + 4) % N) : ℚ)) +
          (match i % 7 with
           | 0 => (P7.d7_8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ) *
               (wt ((8 * (i / 7)) % M) : ℚ)
           | _ => 0)
          ≤ (dSum : ℚ) * P7.cmx * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ) := by
        intro i _
        have hc1 : (c ((8 * i + 4) % N) : ℚ) ≤ P7.cmx := by
          exact_mod_cast (hc_bd _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))).2
        have hw1 : (wt ((8 * (i / 7)) % M) : ℚ) ≤ P7.cmx := by
          exact_mod_cast hwt_le_cmx _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        let qx : ℚ := (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ)
        have hnn : 0 ≤ qx := by dsimp [qx]; positivity
        have hdSum_q : (dSum : ℚ) = (P7.d8 : ℚ) + P7.d7_8 := by dsimp [dSum]; push_cast; ring
        have hm : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
        rcases hm with h | h | h | h | h | h | h <;> simp only [h]
        · have h1 := mul_le_mul_of_nonneg_left hc1 (mul_nonneg (Nat.cast_nonneg P7.d8) hnn)
          have h2 := mul_le_mul_of_nonneg_left hw1 (mul_nonneg (Nat.cast_nonneg P7.d7_8) hnn)
          have hL : (P7.d8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ) * (c ((8 * i + 4) % N) : ℚ) +
              (P7.d7_8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ) * (wt ((8 * (i / 7)) % M) : ℚ) =
              (P7.d8 : ℚ) * qx * (c ((8 * i + 4) % N) : ℚ) + (P7.d7_8 : ℚ) * qx * (wt ((8 * (i / 7)) % M) : ℚ) := by dsimp [qx]; ring
          have hR : (dSum : ℚ) * P7.cmx * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ) =
              (P7.d8 : ℚ) * qx * P7.cmx + (P7.d7_8 : ℚ) * qx * P7.cmx := by rw [hdSum_q]; dsimp [qx]; ring
          linarith only [h1, h2, hL, hR]
        all_goals
          have h1 := mul_le_mul_of_nonneg_left hc1 (mul_nonneg (Nat.cast_nonneg P7.d8) hnn)
          have h3 : (0 : ℚ) ≤ (P7.d7_8 : ℚ) * (qx * P7.cmx) := by positivity
          have hL : (P7.d8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ) * (c ((8 * i + 4) % N) : ℚ) + 0 =
              (P7.d8 : ℚ) * qx * (c ((8 * i + 4) % N) : ℚ) := by dsimp [qx]; ring
          have hR : (dSum : ℚ) * P7.cmx * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ) =
              (P7.d8 : ℚ) * qx * P7.cmx + (P7.d7_8 : ℚ) * (qx * P7.cmx) := by rw [hdSum_q]; dsimp [qx]; ring
          linarith only [h1, h3, hL, hR]
      rw [← Finset.sum_add_distrib]
      refine le_trans (Finset.sum_le_sum hcomb_i) ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_pi_q (by positivity)
    have hrearr :
        ∑ i ∈ Finset.range N,
          (((P7.w8 : ℚ) / P7.wl * c ((8 * i + 4) % N) +
            (match i % 7 with
             | 0 => (P7.w7_8 : ℚ) / P7.wl * wt ((8 * (i / 7)) % M)
             | 4 => (P7.w7_4 : ℚ) / P7.wl * wt ((4 * (i / 7) + 2) % M)
             | 5 => (P7.w7_2 : ℚ) / P7.wl * wt ((2 * (i / 7) + 1) % M)
             | _ => 0)) - c i) * S i =
        (∑ i ∈ Finset.range N,
            ((P7.w8 : ℚ) / P7.wl * S i - (P7.d8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ)) *
              (c ((8 * i + 4) % N) : ℚ)) +
        (∑ i ∈ Finset.range N,
            (match i % 7 with
             | 0 => ((P7.w7_8 : ℚ) / P7.wl * S i - (P7.d7_8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ)) *
                 (wt ((8 * (i / 7)) % M) : ℚ)
             | 4 => ((P7.w7_4 : ℚ) / P7.wl * S i) * (wt ((4 * (i / 7) + 2) % M) : ℚ)
             | 5 => ((P7.w7_2 : ℚ) / P7.wl * S i) * (wt ((2 * (i / 7) + 1) % M) : ℚ)
             | _ => 0)) -
        (∑ i ∈ Finset.range N, (c i : ℚ) * S i) +
        ((∑ i ∈ Finset.range N, (P7.d8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ) *
              (c ((8 * i + 4) % N) : ℚ)) +
         (∑ i ∈ Finset.range N,
            (match i % 7 with
             | 0 => (P7.d7_8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (7 ^ P7.k) (7 * i + 4) ⌊rho ^ K_end⌋₊ : ℚ) *
                 (wt ((8 * (i / 7)) % M) : ℚ)
             | _ => 0))) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm : i % 7 = 0 ∨ i % 7 = 1 ∨ i % 7 = 2 ∨ i % 7 = 3 ∨ i % 7 = 4 ∨ i % 7 = 5 ∨ i % 7 = 6 := by omega
      rcases hm with h | h | h | h | h | h | h <;> simp only [h] <;> ring
    have hcomb_S :
        ∑ i ∈ Finset.range N, (1 : ℚ) / P7.wl * S i ≤ (dSum : ℚ) * P7.cmx * (mu⁻¹) ^ K_end * piPred P X := by
      have h1 := Finset.sum_le_sum hcoeff_ge
      rw [hrearr] at h1; linarith only [h1, htail_ub, htot]
    have hMK_eq : 7 ^ P7.k = 7 * N := by
      calc 7 ^ P7.k = 7 ^ ((P7.k - 1) + 1) := by congr 1; omega
        _ = 7 ^ (P7.k - 1) * 7 := pow_succ 7 (P7.k - 1)
        _ = 7 * N := mul_comm _ _
    let i0 : ℕ := (b % 7 ^ P7.k) / 7
    have hi0_lt : i0 < N := by
      have hlt : b % 7 ^ P7.k < 7 ^ P7.k := Nat.mod_lt b (Nat.pow_pos (by decide))
      dsimp [i0]; rw [hMK_eq] at hlt; omega
    have hb_mod_eq : b % 7 ^ P7.k = 7 * i0 + 4 := by
      have hd : 7 ∣ 7 ^ P7.k := by rw [hMK_eq]; exact dvd_mul_right 7 N
      have hma : (b % 7 ^ P7.k) % 7 = 4 := by rw [Nat.mod_mod_of_dvd b hd]; exact hb7
      dsimp [i0]; omega
    have hSi0_lb : (mu⁻¹) ^ tSeed ≤ S i0 := by
      have hts_mem : tSeed ∈ Finset.range (K_end + 1) := Finset.mem_range.mpr (by omega)
      have hterm_le : (mu⁻¹) ^ tSeed * (piPredMod P (7 ^ P7.k) (7 * i0 + 4) ⌊rho ^ tSeed⌋₊ : ℚ) ≤ S i0 :=
        Finset.single_le_sum (f := fun t => (mu⁻¹) ^ t * (piPredMod P (7 ^ P7.k) (7 * i0 + 4) ⌊rho ^ t⌋₊ : ℚ))
          (fun _ _ => mul_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)) hts_mem
      have hpi_seed : 1 ≤ piPredMod P (7 ^ P7.k) (7 * i0 + 4) ⌊rho ^ tSeed⌋₊ := by
        unfold piPredMod
        have hb_le_fl : b ≤ ⌊rho ^ tSeed⌋₊ := (Nat.le_floor_iff (pow_nonneg hrho_nn tSeed)).mpr hb_le_rho
        exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hb_le_fl⟩, hb_mod_eq, hPb⟩⟩
      have hpi_q : (1 : ℚ) ≤ (piPredMod P (7 ^ P7.k) (7 * i0 + 4) ⌊rho ^ tSeed⌋₊ : ℚ) := by exact_mod_cast hpi_seed
      calc (mu⁻¹) ^ tSeed = (mu⁻¹) ^ tSeed * 1 := (mul_one _).symm
        _ ≤ (mu⁻¹) ^ tSeed * (piPredMod P (7 ^ P7.k) (7 * i0 + 4) ⌊rho ^ tSeed⌋₊ : ℚ) :=
            mul_le_mul_of_nonneg_left hpi_q (pow_nonneg (by positivity) tSeed)
        _ ≤ S i0 := hterm_le
    have hS_sum_lb : (1 : ℚ) / P7.wl * (mu⁻¹) ^ tSeed ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / P7.wl * S i := by
      have hstep1 := mul_le_mul_of_nonneg_left hSi0_lb (by positivity : (0 : ℚ) ≤ (1 : ℚ) / P7.wl)
      have hstep2 := Finset.single_le_sum (f := fun i => (1 : ℚ) / P7.wl * S i)
        (fun i _ => mul_nonneg (by positivity) (hS_nn i)) (Finset.mem_range.mpr hi0_lt)
      exact le_trans hstep1 hstep2
    have hmain := mellin_finish_nat_pow_gen (piPred P) hrhoD_pos hmuD_pos hmu_pos hrho_nn hwl_pos
      rfl rfl hrho_exp_le hK_lt (le_trans hS_sum_lb hcomb_S)
    exact le_trans hmain (Nat.mul_le_mul_right _ (le_max_left Cbig (Xcut ^ P7.a)))

/-- **Universal Backward-Closed `KLMinTree7` Theorem (pure `ℕ`)**: connects a verified
`(t0, t4, t5)` `4/7`-eliminated `KLMinTree7` certificate directly to ANY backward-closed `P`. -/
theorem piPred7_pow_lower_bound_of_minTree7_elim (P7 : KL7Params) (t0 t4 t5 : KLMinTree7)
    (hok : P7.ok = true)
    (ht0 : t0.treeOk P7.cmx (P7.k - 2) = true)
    (ht4 : t4.treeOk P7.cmx (P7.k - 2) = true)
    (ht5 : t5.treeOk P7.cmx (P7.k - 2) = true)
    (hmin5 : 1 ≤ elim7Step P7.wl P7.w8 t5.minVal)
    (hmin0 : 1 ≤ elim7Step P7.wl P7.w8 (elim7Step P7.wl P7.w8 (elim7Step P7.wl P7.w8 t0.minVal)))
    (hc0 : klMin7CheckSub0 t0 t4 t5 P7.wl P7.w8 P7.w7_8 0 0 1 t0 = true)
    (hc4 : klMin7CheckSub4 t0 t4 t5 P7.wl P7.w8 P7.w7_4 0 0 1 t4 = true)
    (hc5 : klMin7CheckSub5 t0 t4 t5 P7.wl P7.w8 P7.w7_2 0 0 1 t5 = true)
    {P : ℕ → Prop} (hback : ∀ n, 1 ≤ n → P (collatz7 n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb7 : b % 7 = 4) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ P7.a ≤ C * (piPred P X) ^ P7.b := by
  have hok' := hok
  unfold KL7Params.ok at hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk2, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hwl_pos⟩, _⟩, _⟩, hw8_le⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  let dMax := P7.k - 2
  have hk1 : P7.k - 1 = dMax + 1 := by dsimp [dMax]; omega
  let c := klMin7Weight t0 t4 t5 P7.wl P7.w8
  let wt := klMin7LookupElim t0 t4 t5 P7.wl P7.w8 dMax
  have hwt : ∀ r < 7 ^ dMax, ∀ s < 7, wt r ≤ c (r + s * 7 ^ dMax) := by
    intro r hr s _
    have hmod : r % 7 ^ dMax = (r + s * 7 ^ dMax) % 7 ^ dMax := by rw [Nat.add_mul_mod_self_right]
    dsimp only [wt, c]
    rw [klMin7LookupElim_of_mod_eq t0 t4 t5 P7.wl P7.w8 hmod]
    exact klMin7LookupElim_le_weight ht0 ht4 ht5 P7.wl P7.w8 dMax (r + s * 7 ^ dMax)
  have hc_bd : ∀ i < 7 ^ (P7.k - 1), 1 ≤ c i ∧ c i ≤ P7.cmx := fun i _ =>
    klMin7Weight_bounds ht0 ht4 ht5 hwl_pos hw8_le hmin5 hmin0 i
  have hstep : ∀ i < 7 ^ (P7.k - 1),
      P7.wl * c i + 1 ≤
        P7.w8 * c ((8 * i + 4) % 7 ^ (P7.k - 1)) +
        match i % 7 with
        | 0 => P7.w7_8 * wt ((8 * (i / 7)) % 7 ^ (P7.k - 2))
        | 4 => P7.w7_4 * wt ((4 * (i / 7) + 2) % 7 ^ (P7.k - 2))
        | 5 => P7.w7_2 * wt ((2 * (i / 7) + 1) % 7 ^ (P7.k - 2))
        | _ => 0 := by
    intro i hi
    have hi' : i < 7 ^ (dMax + 1) := by rwa [← hk1]
    have hs := klMin7Weight_step_ineq ht0 ht4 ht5 hwl_pos hw8_le hmin5 hmin0 hc0 hc4 hc5 i hi'
    have hpow_eq : 7 ^ (P7.k - 2 + 1) = 7 ^ (P7.k - 1) := by congr 1; omega
    simpa only [c, wt, dMax, hpow_eq] using hs
  exact piPred7_pow_lower_bound_of_fn P7 hok c wt hwt hc_bd hstep hback hb1 hb7 hPb

private theorem piOne7_eq_piPred (x : ℕ) : piOne7 x = piPred (ReachesA 7 1) x := by
  unfold piOne7 piOneA piPred; congr 1

/-- Unconditional `ℕ` power-law lower bound on `piOne7` for all `X ≥ 1` from a verified `KLMinTree7`. -/
theorem piOne7_pow_lower_bound_of_minTree7_elim (P7 : KL7Params) (t0 t4 t5 : KLMinTree7)
    (hok : P7.ok = true)
    (ht0 : t0.treeOk P7.cmx (P7.k - 2) = true)
    (ht4 : t4.treeOk P7.cmx (P7.k - 2) = true)
    (ht5 : t5.treeOk P7.cmx (P7.k - 2) = true)
    (hmin5 : 1 ≤ elim7Step P7.wl P7.w8 t5.minVal)
    (hmin0 : 1 ≤ elim7Step P7.wl P7.w8 (elim7Step P7.wl P7.w8 (elim7Step P7.wl P7.w8 t0.minVal)))
    (hc0 : klMin7CheckSub0 t0 t4 t5 P7.wl P7.w8 P7.w7_8 0 0 1 t0 = true)
    (hc4 : klMin7CheckSub4 t0 t4 t5 P7.wl P7.w8 P7.w7_4 0 0 1 t4 = true)
    (hc5 : klMin7CheckSub5 t0 t4 t5 P7.wl P7.w8 P7.w7_2 0 0 1 t5 = true) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ P7.a ≤ C * (piOne7 X) ^ P7.b := by
  have hback : ∀ n, 1 ≤ n → ReachesA 7 1 (collatz7 n) → ReachesA 7 1 n := by
    intro n _ ⟨j, hj⟩; exact ⟨j + 1, by simpa [collatz7, Function.iterate_succ_apply] using hj⟩
  have h4 : ReachesA 7 1 4 := ⟨2, rfl⟩
  rcases piPred7_pow_lower_bound_of_minTree7_elim P7 t0 t4 t5 hok ht0 ht4 ht5 hmin5 hmin0
      hc0 hc4 hc5 hback (b := 4) (by decide) (by decide) h4 with ⟨C0, hC0, h⟩
  refine ⟨max C0 (3 ^ P7.a), lt_of_lt_of_le hC0 (le_max_left _ _), fun X hX => ?_⟩
  rw [piOne7_eq_piPred]
  by_cases hX4 : 4 ≤ X
  · exact le_trans (h X hX4) (Nat.mul_le_mul_right _ (le_max_left _ _))
  · have hpi1 : 1 ≤ piPred (ReachesA 7 1) X := by
      unfold piPred
      exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX⟩, ⟨0, rfl⟩⟩⟩
    have hpow1 : 1 ≤ (piPred (ReachesA 7 1) X) ^ P7.b := Nat.one_le_pow P7.b _ hpi1
    calc X ^ P7.a ≤ 3 ^ P7.a := Nat.pow_le_pow_left (by omega) P7.a
      _ ≤ max C0 (3 ^ P7.a) := le_max_right _ _
      _ = max C0 (3 ^ P7.a) * 1 := (mul_one _).symm
      _ ≤ max C0 (3 ^ P7.a) * (piPred (ReachesA 7 1) X) ^ P7.b := Nat.mul_le_mul_left _ hpow1

/-- Unconditional `ℝ` `rpow` lower bound on `piOne7` for all `X ≥ 1` from a verified `KLMinTree7`. -/
theorem piOne7_rpow_lower_bound_of_minTree7_elim (P7 : KL7Params) (t0 t4 t5 : KLMinTree7)
    (hok : P7.ok = true)
    (ht0 : t0.treeOk P7.cmx (P7.k - 2) = true)
    (ht4 : t4.treeOk P7.cmx (P7.k - 2) = true)
    (ht5 : t5.treeOk P7.cmx (P7.k - 2) = true)
    (hmin5 : 1 ≤ elim7Step P7.wl P7.w8 t5.minVal)
    (hmin0 : 1 ≤ elim7Step P7.wl P7.w8 (elim7Step P7.wl P7.w8 (elim7Step P7.wl P7.w8 t0.minVal)))
    (hc0 : klMin7CheckSub0 t0 t4 t5 P7.wl P7.w8 P7.w7_8 0 0 1 t0 = true)
    (hc4 : klMin7CheckSub4 t0 t4 t5 P7.wl P7.w8 P7.w7_4 0 0 1 t4 = true)
    (hc5 : klMin7CheckSub5 t0 t4 t5 P7.wl P7.w8 P7.w7_2 0 0 1 t5 = true) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((P7.a : ℝ) / (P7.b : ℝ)) ≤ (piOne7 X : ℝ) := by
  have hb_pos : 0 < P7.b := by
    have hok' := hok; unfold KL7Params.ok at hok'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'; omega
  rcases piOne7_pow_lower_bound_of_minTree7_elim P7 t0 t4 t5 hok ht0 ht4 ht5 hmin5 hmin0
      hc0 hc4 hc5 with ⟨C, hC, h⟩
  exact rpow_lower_bound_of_nat_pow_le_gen piOne7 hb_pos hC h

/-- Universal quadratic-residue (`a % 7 ∈ {1, 2, 4}`) backward-tree growth `c · X^{a/b}` for `7x + 1`. -/
theorem backwardTree7_rpow_lower_bound_of_minTree7_elim (P7 : KL7Params) (t0 t4 t5 : KLMinTree7)
    (hok : P7.ok = true)
    (ht0 : t0.treeOk P7.cmx (P7.k - 2) = true)
    (ht4 : t4.treeOk P7.cmx (P7.k - 2) = true)
    (ht5 : t5.treeOk P7.cmx (P7.k - 2) = true)
    (hmin5 : 1 ≤ elim7Step P7.wl P7.w8 t5.minVal)
    (hmin0 : 1 ≤ elim7Step P7.wl P7.w8 (elim7Step P7.wl P7.w8 (elim7Step P7.wl P7.w8 t0.minVal)))
    (hc0 : klMin7CheckSub0 t0 t4 t5 P7.wl P7.w8 P7.w7_8 0 0 1 t0 = true)
    (hc4 : klMin7CheckSub4 t0 t4 t5 P7.wl P7.w8 P7.w7_4 0 0 1 t4 = true)
    (hc5 : klMin7CheckSub5 t0 t4 t5 P7.wl P7.w8 P7.w7_2 0 0 1 t5 = true)
    {a : ℕ} (ha : 1 ≤ a) (ha7 : a % 7 = 1 ∨ a % 7 = 2 ∨ a % 7 = 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 4 * a ≤ X →
      c * (X : ℝ) ^ ((P7.a : ℝ) / (P7.b : ℝ)) ≤ (piBasinA 7 a X : ℝ) := by
  have hb_pos : 0 < P7.b := by
    have hok' := hok; unfold KL7Params.ok at hok'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'; omega
  have hback : ∀ n, 1 ≤ n → ReachesA 7 a (collatz7 n) → ReachesA 7 a n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by simpa [collatz7, Function.iterate_succ_apply] using hk⟩
  have h2a : ReachesA 7 a (2 * a) := hback (2 * a) (by omega)
    (by rw [show collatz7 (2 * a) = a by simp [collatz7, collatzA]]; exact ⟨0, rfl⟩)
  have h4a : ReachesA 7 a (4 * a) := hback (4 * a) (by omega)
    (by rw [show collatz7 (4 * a) = 2 * a by unfold collatz7 collatzA; simp only [show (4 * a) % 2 = 0 by omega, ↓reduceIte]; omega]; exact h2a)
  have hex_b : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 4 * a ∧ b % 7 = 4 ∧ ReachesA 7 a b := by
    rcases ha7 with h | h | h
    · exact ⟨4 * a, by omega, le_rfl, by omega, h4a⟩
    · exact ⟨2 * a, by omega, by omega, by omega, h2a⟩
    · exact ⟨a, ha, by omega, h, ⟨0, rfl⟩⟩
  rcases hex_b with ⟨b, hb1, hb_le, hb7, hrb⟩
  rcases piPred7_pow_lower_bound_of_minTree7_elim P7 t0 t4 t5 hok ht0 ht4 ht5 hmin5 hmin0
      hc0 hc4 hc5 hback hb1 hb7 hrb with ⟨C, hC, h⟩
  exact rpow_lower_bound_of_nat_pow_le_gen (piBasinA 7 a) hb_pos hC (fun X hX => h X (le_trans hb_le hX))

private theorem exists_odd_of_collatz7_inv {P : ℕ → Prop}
    (hinv : ∀ k n, P ((collatz7^[k]) n) ↔ P n) :
    ∀ n : ℕ, 0 < n → P n → ∃ u : ℕ, 0 < u ∧ u % 2 = 1 ∧ P u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn hP
      by_cases he : n % 2 = 0
      · have hstep : (collatz7^[1]) n = n / 2 := by simp [collatz7, collatzA, he]
        exact ih (n / 2) (by omega) (by omega) (by rw [← hstep]; exact (hinv 1 n).mpr hP)
      · exact ⟨n, hn, by omega, hP⟩

/-- Master `7x + 1` fractal zero-one power-law dichotomy from any verified `KLMinTree7`. -/
theorem orbit_invariant7_zero_one_of_minTree7_elim (P7 : KL7Params) (t0 t4 t5 : KLMinTree7)
    (hok : P7.ok = true)
    (ht0 : t0.treeOk P7.cmx (P7.k - 2) = true)
    (ht4 : t4.treeOk P7.cmx (P7.k - 2) = true)
    (ht5 : t5.treeOk P7.cmx (P7.k - 2) = true)
    (hmin5 : 1 ≤ elim7Step P7.wl P7.w8 t5.minVal)
    (hmin0 : 1 ≤ elim7Step P7.wl P7.w8 (elim7Step P7.wl P7.w8 (elim7Step P7.wl P7.w8 t0.minVal)))
    (hc0 : klMin7CheckSub0 t0 t4 t5 P7.wl P7.w8 P7.w7_8 0 0 1 t0 = true)
    (hc4 : klMin7CheckSub4 t0 t4 t5 P7.wl P7.w8 P7.w7_4 0 0 1 t4 = true)
    (hc5 : klMin7CheckSub5 t0 t4 t5 P7.wl P7.w8 P7.w7_2 0 0 1 t5 = true)
    {P : ℕ → Prop} (hinv : ∀ k n, P ((collatz7^[k]) n) ↔ P n)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((P7.a : ℝ) / (P7.b : ℝ)) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := by
  have hb_pos : 0 < P7.b := by
    have hok' := hok; unfold KL7Params.ok at hok'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'; omega
  rcases hex with ⟨n₀, hn₀, hPn₀⟩
  rcases exists_odd_of_collatz7_inv hinv n₀ hn₀ hPn₀ with ⟨u, hu_pos, hu_odd, hPu⟩
  let b : ℕ := (7 * u + 1) / 2
  have hb_step : (collatz7^[1]) u = b := by simp [collatz7, collatzA, hu_odd, b]
  have hPb : P b := hb_step ▸ (hinv 1 u).mpr hPu
  have hback : ∀ n, 1 ≤ n → P (collatz7 n) → P n := fun n _ h => (hinv 1 n).mp (by simpa using h)
  rcases piPred7_pow_lower_bound_of_minTree7_elim P7 t0 t4 t5 hok ht0 ht4 ht5 hmin5 hmin0
      hc0 hc4 hc5 hback (b := b) (by dsimp [b]; omega) (by dsimp [b]; omega) hPb with ⟨C, hC, h⟩
  rcases rpow_lower_bound_of_nat_pow_le_gen (piPred P) hb_pos hC h with ⟨c, hc, hlb⟩
  refine ⟨c, hc, b, fun X hX => ?_⟩
  have hcard : piPred P X = ((Finset.Icc 1 X).filter P).card := by unfold piPred; congr 1
  rw [← hcard]; exact hlb X hX

/-- `7x + 1` divergent-orbit zero-one dichotomy from any verified `KLMinTree7`. -/
theorem divergentOrbit7_zero_one_of_minTree7_elim (P7 : KL7Params) (t0 t4 t5 : KLMinTree7)
    (hok : P7.ok = true)
    (ht0 : t0.treeOk P7.cmx (P7.k - 2) = true)
    (ht4 : t4.treeOk P7.cmx (P7.k - 2) = true)
    (ht5 : t5.treeOk P7.cmx (P7.k - 2) = true)
    (hmin5 : 1 ≤ elim7Step P7.wl P7.w8 t5.minVal)
    (hmin0 : 1 ≤ elim7Step P7.wl P7.w8 (elim7Step P7.wl P7.w8 (elim7Step P7.wl P7.w8 t0.minVal)))
    (hc0 : klMin7CheckSub0 t0 t4 t5 P7.wl P7.w8 P7.w7_8 0 0 1 t0 = true)
    (hc4 : klMin7CheckSub4 t0 t4 t5 P7.wl P7.w8 P7.w7_4 0 0 1 t4 = true)
    (hc5 : klMin7CheckSub5 t0 t4 t5 P7.wl P7.w8 P7.w7_2 0 0 1 t5 = true)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit7 n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((P7.a : ℝ) / (P7.b : ℝ)) ≤ (((Finset.Icc 1 X).filter DivergentOrbit7).card : ℝ) := by
  have hinv : ∀ k n, DivergentOrbit7 ((collatz7^[k]) n) ↔ DivergentOrbit7 n := by
    intro k n; unfold DivergentOrbit7 DivergentOrbitA
    have heq : (collatz7^[k]) n = ((collatzA 7)^[k]) n := rfl
    rw [heq]; constructor
    · intro h B; rcases h B with ⟨K, hK⟩
      refine ⟨K + k, fun m hm => ?_⟩
      have hs : m = (m - k) + k := by omega
      rw [hs, Function.iterate_add_apply]; exact hK (m - k) (by omega)
    · intro h B; rcases h B with ⟨K, hK⟩
      refine ⟨K, fun m hm => ?_⟩
      rw [← Function.iterate_add_apply]; exact hK (m + k) (by omega)
  exact orbit_invariant7_zero_one_of_minTree7_elim P7 t0 t4 t5 hok ht0 ht4 ht5 hmin5 hmin0
    hc0 hc4 hc5 hinv hex

/-- `7x + 1` non-`{1}` zero-one dichotomy from any verified `KLMinTree7`. -/
theorem not_reachesOne7_zero_one_of_minTree7_elim (P7 : KL7Params) (t0 t4 t5 : KLMinTree7)
    (hok : P7.ok = true)
    (ht0 : t0.treeOk P7.cmx (P7.k - 2) = true)
    (ht4 : t4.treeOk P7.cmx (P7.k - 2) = true)
    (ht5 : t5.treeOk P7.cmx (P7.k - 2) = true)
    (hmin5 : 1 ≤ elim7Step P7.wl P7.w8 t5.minVal)
    (hmin0 : 1 ≤ elim7Step P7.wl P7.w8 (elim7Step P7.wl P7.w8 (elim7Step P7.wl P7.w8 t0.minVal)))
    (hc0 : klMin7CheckSub0 t0 t4 t5 P7.wl P7.w8 P7.w7_8 0 0 1 t0 = true)
    (hc4 : klMin7CheckSub4 t0 t4 t5 P7.wl P7.w8 P7.w7_4 0 0 1 t4 = true)
    (hc5 : klMin7CheckSub5 t0 t4 t5 P7.wl P7.w8 P7.w7_2 0 0 1 t5 = true)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ ¬ ReachesOne7 n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((P7.a : ℝ) / (P7.b : ℝ)) ≤
        (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne7 n)).card : ℝ) := by
  have hcyc1 : ReachesA 7 1 (collatzA 7 1) := ⟨2, rfl⟩
  have hstep_iff : ∀ m, ReachesA 7 1 (collatz7 m) ↔ ReachesA 7 1 m := by
    intro m; constructor
    · rintro ⟨j, hj⟩; exact ⟨j + 1, by simpa [collatz7, Function.iterate_succ_apply] using hj⟩
    · rintro ⟨j, hj⟩
      cases j with
      | zero => simp only [Function.iterate_zero, id_eq] at hj; subst hj; exact hcyc1
      | succ j => exact ⟨j, by simpa [collatz7, Function.iterate_succ_apply] using hj⟩
  have hinv_r : ∀ k n, ReachesOne7 ((collatz7^[k]) n) ↔ ReachesOne7 n := by
    intro k; induction k with
    | zero => intro n; simp
    | succ k ih => intro n; rw [Function.iterate_succ_apply]; exact (ih (collatz7 n)).trans (hstep_iff n)
  rcases orbit_invariant7_zero_one_of_minTree7_elim P7 t0 t4 t5 hok ht0 ht4 ht5 hmin5 hmin0
      hc0 hc4 hc5 (P := fun n => ¬ ReachesOne7 n) (fun k n => not_congr (hinv_r k n)) hex with ⟨c, hc, X₀, h⟩
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  have hcard : @Finset.card ℕ (@Finset.filter ℕ (fun n => ¬ ReachesOne7 n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) =
      ((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne7 n)).card := by congr 1; ext n; simp
  rw [← hcard]; exact h X hX

end SevenXDiscreteMellin

end
