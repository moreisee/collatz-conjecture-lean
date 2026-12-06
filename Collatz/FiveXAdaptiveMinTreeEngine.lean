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
# Adaptive-Depth Biorthogonal `π*`-AMR `5x + 1` Engine (`KLMinTree5`)

This module provides a reusable, zero-`wt`-tree, adaptive-depth discrete-Mellin certificate engine
for the supercritical `5x + 1` map (`collatz5`) over LSB-first `5`-adic cylinder trees
(`KLMinTree5`) with exact algebraic `r % 5 = 2` elimination:

1. **§1 Adaptive `KLMinTree5` with Cached Subtree Minima and `l5` Leaf-5-Tuple Compression**:
   - `KLMinTree5` (`l v`, `l5 m v0 v1 v2 v3 v4`, `n m t0 t1 t2 t3 t4`) stores subtree minima at
     every internal node and compresses full bottom 5-tuples into a single `l5` constructor.
   - `KLMinTree5.treeOk cmx dMax t` certifies `1 ≤ eval ≤ cmx`, valid cached minima, and
     depth `≤ dMax` in a single pass, with compositional `treeOk_node`.
   - `KLMinTree5.lookupMin d t r` reads only the bottom `d` base-`5` digits with zero modulo
     `5^d` arithmetic (`lookupMin_mod`), satisfies `lookupMin d t r ≤ t.eval r`, and is monotone
     in `d` (`lookupMin_mono_depth`).
2. **§2 Exact Algebraic `r % 5 = 2` Elimination Over `(t0, t1, t3, t4)`**:
   - For `i ≡ 2 (mod 5)`, `2 * i + 1 ≡ 0 (mod 5)` has no odd-preimage term, and
     `16 * i + 9 ≡ 1 (mod 5)` lands strictly inside `t1`, so defining
     `klMin5Weight ... i := (w16 * t1.eval ((16 * i + 9) / 5) - 1) / wl` eliminates the entire
     `2 mod 5` subtree from storage and checking while automatically satisfying the state inequality.
   - First-order `Nat.ble` checkers `klMin5CheckSub0`, `klMin5CheckSub1`, `klMin5CheckSub3`,
     `klMin5CheckSub4` verify `(t0, t1, t3, t4)` with composable `_node` rules for sharded builds.
3. **§3 Universal Backward-Closed `5x + 1` Discrete-Mellin Bridge**:
   - `fiveX_weighted_diff_ineq_pred` and `piPred5_pow_lower_bound_of_fn` lift any verified weight
     function at virtual level `P.k` to ANY backward-closed predicate `P` under `collatz5` with a
     witness `b ≥ 1, b % 5 = 3, P b`.
   - `piOne5_rpow_lower_bound_of_minTree5_elim`, `backwardTree5_rpow_lower_bound_of_minTree5_elim`,
     `three_disjoint_cycle_basins5_of_minTree5_elim`, `orbit_invariant5_zero_one_of_minTree5_elim`,
     `divergentOrbit5_zero_one_of_minTree5_elim`, and `not_reachesOne5_rpow_lower_bound_of_minTree5_elim`
     immediately upgrade all `5x + 1` basin & zero-one laws to any certified exponent `P.a / P.b`.
-/

@[expose] public section

/-!
## 1. Adaptive `KLMinTree5` Representation, `treeOk`, and `lookupMin` Soundness
-/

/-- Adaptive-depth LSB-first `5`-adic Krasikov–Lagarias tree with cached subtree minima and
leaf-5-tuple compression (`l5`). -/
inductive KLMinTree5 where
  | l (v : ℕ)
  | l5 (m v0 v1 v2 v3 v4 : ℕ)
  | n (m : ℕ) (t0 t1 t2 t3 t4 : KLMinTree5)

/-- Cached subtree minimum at the root of a `KLMinTree5`. -/
def KLMinTree5.minVal : KLMinTree5 → ℕ
  | .l v => v
  | .l5 m _ _ _ _ _ => m
  | .n m _ _ _ _ _ => m

/-- LSB-first `5`-adic cylinder evaluation of a `KLMinTree5`. -/
def KLMinTree5.eval : KLMinTree5 → ℕ → ℕ
  | .l v, _ => v
  | .l5 _ v0 v1 v2 v3 v4, r =>
      match r % 5 with
      | 0 => v0
      | 1 => v1
      | 2 => v2
      | 3 => v3
      | _ => v4
  | .n _ t0 t1 t2 t3 t4, r =>
      match r % 5 with
      | 0 => t0.eval (r / 5)
      | 1 => t1.eval (r / 5)
      | 2 => t2.eval (r / 5)
      | 3 => t3.eval (r / 5)
      | _ => t4.eval (r / 5)

/-- Single-pass boolean verifier certifying `1 ≤ eval ≤ cmx`, valid cached subtree minima,
and maximum tree depth `≤ dMax`. -/
def KLMinTree5.treeOk (cmx : ℕ) : ℕ → KLMinTree5 → Bool
  | _, .l v => Nat.ble 1 v && Nat.ble v cmx
  | _ + 1, .l5 m v0 v1 v2 v3 v4 =>
      Nat.ble 1 m && Nat.ble m v0 && Nat.ble m v1 && Nat.ble m v2 && Nat.ble m v3 && Nat.ble m v4 &&
      Nat.ble v0 cmx && Nat.ble v1 cmx && Nat.ble v2 cmx && Nat.ble v3 cmx && Nat.ble v4 cmx
  | 0, .l5 _ _ _ _ _ _ => false
  | d + 1, .n m t0 t1 t2 t3 t4 =>
      Nat.ble m t0.minVal && Nat.ble m t1.minVal && Nat.ble m t2.minVal &&
      Nat.ble m t3.minVal && Nat.ble m t4.minVal &&
      t0.treeOk cmx d && t1.treeOk cmx d && t2.treeOk cmx d && t3.treeOk cmx d && t4.treeOk cmx d
  | 0, .n _ _ _ _ _ _ => false

/-- Compositional node rule for `KLMinTree5.treeOk`. -/
theorem KLMinTree5.treeOk_node {cmx d m : ℕ} {t0 t1 t2 t3 t4 : KLMinTree5}
    (h0 : Nat.ble m t0.minVal = true) (h1 : Nat.ble m t1.minVal = true)
    (h2 : Nat.ble m t2.minVal = true) (h3 : Nat.ble m t3.minVal = true)
    (h4 : Nat.ble m t4.minVal = true)
    (ho0 : t0.treeOk cmx d = true) (ho1 : t1.treeOk cmx d = true)
    (ho2 : t2.treeOk cmx d = true) (ho3 : t3.treeOk cmx d = true)
    (ho4 : t4.treeOk cmx d = true) :
    (KLMinTree5.n m t0 t1 t2 t3 t4).treeOk cmx (d + 1) = true := by
  simp [KLMinTree5.treeOk, h0, h1, h2, h3, h4, ho0, ho1, ho2, ho3, ho4]

/-- Depth-bounded LSB-first minimum lookup (`0` modulo `5^d` arithmetic needed). -/
def KLMinTree5.lookupMin : ℕ → KLMinTree5 → ℕ → ℕ
  | _, .l v, _ => v
  | 0, .l5 m _ _ _ _ _, _ => m
  | _ + 1, .l5 _ v0 v1 v2 v3 v4, r =>
      match r % 5 with
      | 0 => v0
      | 1 => v1
      | 2 => v2
      | 3 => v3
      | _ => v4
  | 0, .n m _ _ _ _ _, _ => m
  | d + 1, .n _ t0 t1 t2 t3 t4, r =>
      match r % 5 with
      | 0 => lookupMin d t0 (r / 5)
      | 1 => lookupMin d t1 (r / 5)
      | 2 => lookupMin d t2 (r / 5)
      | 3 => lookupMin d t3 (r / 5)
      | _ => lookupMin d t4 (r / 5)

section KLMinTree5Lemmas

private theorem nat_le_of_ble5 {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

private theorem nat_div_mod_pow5 (r d : ℕ) : (r % 5 ^ (d + 1)) / 5 = (r / 5) % 5 ^ d := by
  have hpow : 5 ^ (d + 1) = 5 * 5 ^ d := by rw [pow_succ']
  rw [hpow]
  have h1 := Nat.mod_add_div r (5 * 5 ^ d)
  have h2 := Nat.mod_add_div (r / 5) (5 ^ d)
  have h3 := Nat.mod_add_div r 5
  have hdiv_eq : r / (5 * 5 ^ d) = (r / 5) / 5 ^ d := (Nat.div_div_eq_div_mul r 5 (5 ^ d)).symm
  have hq : r % (5 * 5 ^ d) = r % 5 + 5 * ((r / 5) % 5 ^ d) := by
    rw [hdiv_eq] at h1
    have hmul : 5 * 5 ^ d * (r / 5 / 5 ^ d) = 5 * (5 ^ d * (r / 5 / 5 ^ d)) := by ring
    omega
  rw [hq]
  have hr5 : r % 5 < 5 := Nat.mod_lt r (by decide)
  omega

private theorem nat_mod_pow5_mod5 (r d : ℕ) : (r % 5 ^ (d + 1)) % 5 = r % 5 := by
  have hd : 5 ∣ 5 ^ (d + 1) := ⟨5 ^ d, by rw [pow_succ']⟩
  exact Nat.mod_mod_of_dvd r hd

/-- Every cached subtree minimum lower-bounds all cylinder evaluations inside the subtree. -/
theorem KLMinTree5.minVal_le_eval {cmx d : ℕ} {t : KLMinTree5} (hok : t.treeOk cmx d = true) :
    ∀ r : ℕ, t.minVal ≤ t.eval r := by
  induction d generalizing t with
  | zero =>
      cases t with
      | l v => intro _; exact le_rfl
      | l5 _ _ _ _ _ _ => simp [KLMinTree5.treeOk] at hok
      | n _ _ _ _ _ _ => simp [KLMinTree5.treeOk] at hok
  | succ d ih =>
      cases t with
      | l v => intro _; exact le_rfl
      | l5 m v0 v1 v2 v3 v4 =>
          simp only [KLMinTree5.treeOk, Bool.and_eq_true] at hok
          intro r; dsimp only [KLMinTree5.minVal, KLMinTree5.eval]
          have h0 : m ≤ v0 := nat_le_of_ble5 hok.1.1.1.1.1.1.1.1.1.2
          have h1 : m ≤ v1 := nat_le_of_ble5 hok.1.1.1.1.1.1.1.1.2
          have h2 : m ≤ v2 := nat_le_of_ble5 hok.1.1.1.1.1.1.1.2
          have h3 : m ≤ v3 := nat_le_of_ble5 hok.1.1.1.1.1.1.2
          have h4 : m ≤ v4 := nat_le_of_ble5 hok.1.1.1.1.1.2
          have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
          rcases hm with h | h | h | h | h <;> simp only [h]
          · exact h0
          · exact h1
          · exact h2
          · exact h3
          · exact h4
      | n m t0 t1 t2 t3 t4 =>
          simp only [KLMinTree5.treeOk, Bool.and_eq_true] at hok
          intro r; dsimp only [KLMinTree5.minVal, KLMinTree5.eval]
          have hm0 : m ≤ t0.minVal := nat_le_of_ble5 hok.1.1.1.1.1.1.1.1.1
          have hm1 : m ≤ t1.minVal := nat_le_of_ble5 hok.1.1.1.1.1.1.1.1.2
          have hm2 : m ≤ t2.minVal := nat_le_of_ble5 hok.1.1.1.1.1.1.1.2
          have hm3 : m ≤ t3.minVal := nat_le_of_ble5 hok.1.1.1.1.1.1.2
          have hm4 : m ≤ t4.minVal := nat_le_of_ble5 hok.1.1.1.1.1.2
          have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
          rcases hm with h | h | h | h | h <;> simp only [h]
          · exact le_trans hm0 (ih hok.1.1.1.1.2 (r / 5))
          · exact le_trans hm1 (ih hok.1.1.1.2 (r / 5))
          · exact le_trans hm2 (ih hok.1.1.2 (r / 5))
          · exact le_trans hm3 (ih hok.1.2 (r / 5))
          · exact le_trans hm4 (ih hok.2 (r / 5))

/-- Every evaluation of a `treeOk` tree lies in `[1, cmx]`. -/
theorem KLMinTree5.eval_bounds {cmx d : ℕ} {t : KLMinTree5} (hok : t.treeOk cmx d = true) :
    ∀ r : ℕ, 1 ≤ t.eval r ∧ t.eval r ≤ cmx := by
  induction d generalizing t with
  | zero =>
      cases t with
      | l v =>
          simp only [KLMinTree5.treeOk, Bool.and_eq_true] at hok
          intro _; exact ⟨nat_le_of_ble5 hok.1, nat_le_of_ble5 hok.2⟩
      | l5 _ _ _ _ _ _ => simp [KLMinTree5.treeOk] at hok
      | n _ _ _ _ _ _ => simp [KLMinTree5.treeOk] at hok
  | succ d ih =>
      cases t with
      | l v =>
          simp only [KLMinTree5.treeOk, Bool.and_eq_true] at hok
          intro _; exact ⟨nat_le_of_ble5 hok.1, nat_le_of_ble5 hok.2⟩
      | l5 m v0 v1 v2 v3 v4 =>
          simp only [KLMinTree5.treeOk, Bool.and_eq_true] at hok
          have h1m : 1 ≤ m := nat_le_of_ble5 hok.1.1.1.1.1.1.1.1.1.1
          have h0 : m ≤ v0 := nat_le_of_ble5 hok.1.1.1.1.1.1.1.1.1.2
          have h1 : m ≤ v1 := nat_le_of_ble5 hok.1.1.1.1.1.1.1.1.2
          have h2 : m ≤ v2 := nat_le_of_ble5 hok.1.1.1.1.1.1.1.2
          have h3 : m ≤ v3 := nat_le_of_ble5 hok.1.1.1.1.1.1.2
          have h4 : m ≤ v4 := nat_le_of_ble5 hok.1.1.1.1.1.2
          have hc0 : v0 ≤ cmx := nat_le_of_ble5 hok.1.1.1.1.2
          have hc1 : v1 ≤ cmx := nat_le_of_ble5 hok.1.1.1.2
          have hc2 : v2 ≤ cmx := nat_le_of_ble5 hok.1.1.2
          have hc3 : v3 ≤ cmx := nat_le_of_ble5 hok.1.2
          have hc4 : v4 ≤ cmx := nat_le_of_ble5 hok.2
          intro r; dsimp only [KLMinTree5.eval]
          have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
          rcases hm with h | h | h | h | h <;> simp only [h]
          · exact ⟨le_trans h1m h0, hc0⟩
          · exact ⟨le_trans h1m h1, hc1⟩
          · exact ⟨le_trans h1m h2, hc2⟩
          · exact ⟨le_trans h1m h3, hc3⟩
          · exact ⟨le_trans h1m h4, hc4⟩
      | n m t0 t1 t2 t3 t4 =>
          simp only [KLMinTree5.treeOk, Bool.and_eq_true] at hok
          intro r; dsimp only [KLMinTree5.eval]
          have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
          rcases hm with h | h | h | h | h <;> simp only [h]
          · exact ih hok.1.1.1.1.2 (r / 5)
          · exact ih hok.1.1.1.2 (r / 5)
          · exact ih hok.1.1.2 (r / 5)
          · exact ih hok.1.2 (r / 5)
          · exact ih hok.2 (r / 5)

/-- `lookupMin d t r` depends only on `r % 5 ^ d`. -/
theorem KLMinTree5.lookupMin_mod (d : ℕ) (t : KLMinTree5) (r : ℕ) :
    t.lookupMin d (r % 5 ^ d) = t.lookupMin d r := by
  induction d generalizing t r with
  | zero => cases t <;> rfl
  | succ d ih =>
      cases t with
      | l v => rfl
      | l5 m v0 v1 v2 v3 v4 =>
          dsimp only [KLMinTree5.lookupMin]
          rw [nat_mod_pow5_mod5]
      | n m t0 t1 t2 t3 t4 =>
          dsimp only [KLMinTree5.lookupMin]
          rw [nat_mod_pow5_mod5, nat_div_mod_pow5]
          have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
          rcases hm with h | h | h | h | h <;> simp only [h]
          · exact ih t0 (r / 5)
          · exact ih t1 (r / 5)
          · exact ih t2 (r / 5)
          · exact ih t3 (r / 5)
          · exact ih t4 (r / 5)

/-- `lookupMin d t` is invariant under congruence `mod 5 ^ d`. -/
theorem KLMinTree5.lookupMin_of_mod_eq {d r₁ r₂ : ℕ} (t : KLMinTree5)
    (h : r₁ % 5 ^ d = r₂ % 5 ^ d) : t.lookupMin d r₁ = t.lookupMin d r₂ := by
  rw [← KLMinTree5.lookupMin_mod d t r₁, h, KLMinTree5.lookupMin_mod d t r₂]

/-- Every cached root minimum lower-bounds `lookupMin d t r` for all `d, r`. -/
theorem KLMinTree5.minVal_le_lookupMin {cmx dMax : ℕ} {t : KLMinTree5}
    (hok : t.treeOk cmx dMax = true) : ∀ d r : ℕ, t.minVal ≤ t.lookupMin d r := by
  intro d
  induction d generalizing dMax t with
  | zero =>
      intro r
      cases t <;> exact le_rfl
  | succ d ih =>
      intro r
      cases t with
      | l v => exact le_rfl
      | l5 m v0 v1 v2 v3 v4 =>
          cases dMax with
          | zero => simp [KLMinTree5.treeOk] at hok
          | succ dMax =>
              simp only [KLMinTree5.treeOk, Bool.and_eq_true] at hok
              dsimp only [KLMinTree5.minVal, KLMinTree5.lookupMin]
              have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
              rcases hm with h | h | h | h | h <;> simp only [h]
              · exact nat_le_of_ble5 hok.1.1.1.1.1.1.1.1.1.2
              · exact nat_le_of_ble5 hok.1.1.1.1.1.1.1.1.2
              · exact nat_le_of_ble5 hok.1.1.1.1.1.1.1.2
              · exact nat_le_of_ble5 hok.1.1.1.1.1.1.2
              · exact nat_le_of_ble5 hok.1.1.1.1.1.2
      | n m t0 t1 t2 t3 t4 =>
          cases dMax with
          | zero => simp [KLMinTree5.treeOk] at hok
          | succ dMax =>
              simp only [KLMinTree5.treeOk, Bool.and_eq_true] at hok
              dsimp only [KLMinTree5.minVal, KLMinTree5.lookupMin]
              have hm0 : m ≤ t0.minVal := nat_le_of_ble5 hok.1.1.1.1.1.1.1.1.1
              have hm1 : m ≤ t1.minVal := nat_le_of_ble5 hok.1.1.1.1.1.1.1.1.2
              have hm2 : m ≤ t2.minVal := nat_le_of_ble5 hok.1.1.1.1.1.1.1.2
              have hm3 : m ≤ t3.minVal := nat_le_of_ble5 hok.1.1.1.1.1.1.2
              have hm4 : m ≤ t4.minVal := nat_le_of_ble5 hok.1.1.1.1.1.2
              have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
              rcases hm with h | h | h | h | h <;> simp only [h]
              · exact le_trans hm0 (ih hok.1.1.1.1.2 (r / 5))
              · exact le_trans hm1 (ih hok.1.1.1.2 (r / 5))
              · exact le_trans hm2 (ih hok.1.1.2 (r / 5))
              · exact le_trans hm3 (ih hok.1.2 (r / 5))
              · exact le_trans hm4 (ih hok.2 (r / 5))

/-- `lookupMin` is monotone increasing in depth `d` for any `treeOk` tree. -/
theorem KLMinTree5.lookupMin_mono_depth {cmx dMax : ℕ} {t : KLMinTree5}
    (hok : t.treeOk cmx dMax = true) :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → ∀ r : ℕ, t.lookupMin d₁ r ≤ t.lookupMin d₂ r := by
  intro d₁
  induction d₁ generalizing dMax t with
  | zero =>
      intro d₂ _ r
      have h0 : t.lookupMin 0 r = t.minVal := by cases t <;> rfl
      rw [h0]
      exact KLMinTree5.minVal_le_lookupMin hok d₂ r
  | succ d₁ ih =>
      intro d₂ hle r
      cases d₂ with
      | zero => omega
      | succ d₂ =>
          cases t with
          | l v => exact le_rfl
          | l5 m v0 v1 v2 v3 v4 => exact le_rfl
          | n m t0 t1 t2 t3 t4 =>
              cases dMax with
              | zero => simp [KLMinTree5.treeOk] at hok
              | succ dMax =>
                  simp only [KLMinTree5.treeOk, Bool.and_eq_true] at hok
                  dsimp only [KLMinTree5.lookupMin]
                  have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
                  rcases hm with h | h | h | h | h <;> simp only [h]
                  · exact ih hok.1.1.1.1.2 (by omega) (r / 5)
                  · exact ih hok.1.1.1.2 (by omega) (r / 5)
                  · exact ih hok.1.1.2 (by omega) (r / 5)
                  · exact ih hok.1.2 (by omega) (r / 5)
                  · exact ih hok.2 (by omega) (r / 5)

/-- `lookupMin d t r` always lower-bounds `t.eval r` when `t` is `treeOk`. -/
theorem KLMinTree5.lookupMin_le_eval {cmx dMax : ℕ} {t : KLMinTree5}
    (hok : t.treeOk cmx dMax = true) : ∀ d r : ℕ, t.lookupMin d r ≤ t.eval r := by
  intro d
  induction d generalizing dMax t with
  | zero =>
      intro r
      have h0 : t.lookupMin 0 r = t.minVal := by cases t <;> rfl
      rw [h0]
      exact KLMinTree5.minVal_le_eval hok r
  | succ d ih =>
      intro r
      cases t with
      | l v => exact le_rfl
      | l5 m v0 v1 v2 v3 v4 => exact le_rfl
      | n m t0 t1 t2 t3 t4 =>
          cases dMax with
          | zero => simp [KLMinTree5.treeOk] at hok
          | succ dMax =>
              simp only [KLMinTree5.treeOk, Bool.and_eq_true] at hok
              dsimp only [KLMinTree5.lookupMin, KLMinTree5.eval]
              have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
              rcases hm with h | h | h | h | h <;> simp only [h]
              · exact ih hok.1.1.1.1.2 (r / 5)
              · exact ih hok.1.1.1.2 (r / 5)
              · exact ih hok.1.1.2 (r / 5)
              · exact ih hok.1.2 (r / 5)
              · exact ih hok.2 (r / 5)

/-- `t.eval r` depends only on `r % 5 ^ dMax` whenever `t.treeOk cmx dMax = true`. -/
theorem KLMinTree5.eval_mod {cmx dMax : ℕ} {t : KLMinTree5} (hok : t.treeOk cmx dMax = true) :
    ∀ r : ℕ, t.eval (r % 5 ^ dMax) = t.eval r := by
  induction dMax generalizing t with
  | zero =>
      intro r
      cases t with
      | l v => rfl
      | l5 _ _ _ _ _ _ => simp [KLMinTree5.treeOk] at hok
      | n _ _ _ _ _ _ => simp [KLMinTree5.treeOk] at hok
  | succ dMax ih =>
      intro r
      cases t with
      | l v => rfl
      | l5 m v0 v1 v2 v3 v4 =>
          dsimp only [KLMinTree5.eval]
          rw [nat_mod_pow5_mod5]
      | n m t0 t1 t2 t3 t4 =>
          simp only [KLMinTree5.treeOk, Bool.and_eq_true] at hok
          dsimp only [KLMinTree5.eval]
          rw [nat_mod_pow5_mod5, nat_div_mod_pow5]
          have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
          rcases hm with h | h | h | h | h <;> simp only [h]
          · exact ih hok.1.1.1.1.2 (r / 5)
          · exact ih hok.1.1.1.2 (r / 5)
          · exact ih hok.1.1.2 (r / 5)
          · exact ih hok.1.2 (r / 5)
          · exact ih hok.2 (r / 5)

end KLMinTree5Lemmas

/-!
## 2. Exact Algebraic `r % 5 = 2` Elimination and Composable Checkers
-/

/-- Minimum of five natural numbers. -/
def min5Nat (a b c d e : ℕ) : ℕ :=
  min a (min b (min c (min d e)))

/-- Virtual `5`-adic weight function on `ℕ` reconstructed from `(t0, t1, t3, t4)` by exact
algebraic elimination of `i % 5 = 2` (`c(i) = (w16 * t1.eval ((16 * i + 9) / 5) - 1) / wl`). -/
def klMin5Weight (t0 t1 t3 t4 : KLMinTree5) (wl w16 : ℕ) (i : ℕ) : ℕ :=
  match i % 5 with
  | 0 => t0.eval (i / 5)
  | 1 => t1.eval (i / 5)
  | 2 => (w16 * t1.eval ((16 * i + 9) / 5) - 1) / wl
  | 3 => t3.eval (i / 5)
  | _ => t4.eval (i / 5)

/-- Depth-bounded eliminated minimum lookup matching `klMin5Weight` at precision `5 ^ d`. -/
def klMin5LookupElim (t0 t1 t3 t4 : KLMinTree5) (wl w16 : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => min5Nat t0.minVal t1.minVal ((w16 * t1.minVal - 1) / wl) t3.minVal t4.minVal
  | d + 1, r =>
      match r % 5 with
      | 0 => t0.lookupMin d (r / 5)
      | 1 => t1.lookupMin d (r / 5)
      | 2 => (w16 * t1.lookupMin d ((16 * r + 9) / 5) - 1) / wl
      | 3 => t3.lookupMin d (r / 5)
      | _ => t4.lookupMin d (r / 5)

/-- Leaf checker for `i ≡ 0 (mod 5)` (`i = 5*q`). -/
def klMin5Leaf0 (t0 t1 t3 t4 : KLMinTree5) (wl w16 w5_16 : ℕ) (d q v : ℕ) : Bool :=
  Nat.ble (wl * v + 1)
    (w16 * t4.lookupMin d (16 * q + 1) +
      w5_16 * klMin5LookupElim t0 t1 t3 t4 wl w16 d (16 * q + 1))

/-- Leaf checker for `i ≡ 1 (mod 5)` (`i = 5*q + 1`). -/
def klMin5Leaf1 (t0 t1 t3 t4 : KLMinTree5) (wl w16 w5_2 : ℕ) (d q v : ℕ) : Bool :=
  Nat.ble (wl * v + 1)
    (w16 * t0.lookupMin d (16 * q + 5) +
      w5_2 * klMin5LookupElim t0 t1 t3 t4 wl w16 d (2 * q))

/-- Leaf checker for `i ≡ 3 (mod 5)` (`i = 5*q + 3`, next state lands in eliminated `2 mod 5`). -/
def klMin5Leaf3 (t0 t1 t3 t4 : KLMinTree5) (wl w16 w5_8 : ℕ) (d q v : ℕ) : Bool :=
  Nat.ble (wl * v + 1)
    (w16 * ((w16 * t1.lookupMin d (256 * q + 184) - 1) / wl) +
      w5_8 * klMin5LookupElim t0 t1 t3 t4 wl w16 d (8 * q + 5))

/-- Leaf checker for `i ≡ 4 (mod 5)` (`i = 5*q + 4`). -/
def klMin5Leaf4 (t0 t1 t3 t4 : KLMinTree5) (wl w16 w5_4 : ℕ) (d q v : ℕ) : Bool :=
  Nat.ble (wl * v + 1)
    (w16 * t3.lookupMin d (16 * q + 14) +
      w5_4 * klMin5LookupElim t0 t1 t3 t4 wl w16 d (4 * q + 3))

/-- Generic adaptive tree checker used for unified soundness proof. -/
def klMin5CheckSub (leafOk : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → KLMinTree5 → Bool
  | d, q, _, .l v => leafOk d q v
  | d, q, p5, .l5 _ v0 v1 v2 v3 v4 =>
      let d1 := d + 1
      leafOk d1 q v0 &&
      leafOk d1 (q + p5) v1 &&
      leafOk d1 (q + 2 * p5) v2 &&
      leafOk d1 (q + 3 * p5) v3 &&
      leafOk d1 (q + 4 * p5) v4
  | d, q, p5, .n _ s0 s1 s2 s3 s4 =>
      let d1 := d + 1
      let p5' := 5 * p5
      klMin5CheckSub leafOk d1 q p5' s0 &&
      klMin5CheckSub leafOk d1 (q + p5) p5' s1 &&
      klMin5CheckSub leafOk d1 (q + 2 * p5) p5' s2 &&
      klMin5CheckSub leafOk d1 (q + 3 * p5) p5' s3 &&
      klMin5CheckSub leafOk d1 (q + 4 * p5) p5' s4

/-- First-order adaptive subtree checker for `t0` (`i ≡ 0 (mod 5)`). -/
def klMin5CheckSub0 (t0 t1 t3 t4 : KLMinTree5) (wl w16 w5_16 : ℕ) :
    ℕ → ℕ → ℕ → KLMinTree5 → Bool
  | d, q, _, .l v => klMin5Leaf0 t0 t1 t3 t4 wl w16 w5_16 d q v
  | d, q, p5, .l5 _ v0 v1 v2 v3 v4 =>
      let d1 := d + 1
      klMin5Leaf0 t0 t1 t3 t4 wl w16 w5_16 d1 q v0 &&
      klMin5Leaf0 t0 t1 t3 t4 wl w16 w5_16 d1 (q + p5) v1 &&
      klMin5Leaf0 t0 t1 t3 t4 wl w16 w5_16 d1 (q + 2 * p5) v2 &&
      klMin5Leaf0 t0 t1 t3 t4 wl w16 w5_16 d1 (q + 3 * p5) v3 &&
      klMin5Leaf0 t0 t1 t3 t4 wl w16 w5_16 d1 (q + 4 * p5) v4
  | d, q, p5, .n _ s0 s1 s2 s3 s4 =>
      let d1 := d + 1
      let p5' := 5 * p5
      klMin5CheckSub0 t0 t1 t3 t4 wl w16 w5_16 d1 q p5' s0 &&
      klMin5CheckSub0 t0 t1 t3 t4 wl w16 w5_16 d1 (q + p5) p5' s1 &&
      klMin5CheckSub0 t0 t1 t3 t4 wl w16 w5_16 d1 (q + 2 * p5) p5' s2 &&
      klMin5CheckSub0 t0 t1 t3 t4 wl w16 w5_16 d1 (q + 3 * p5) p5' s3 &&
      klMin5CheckSub0 t0 t1 t3 t4 wl w16 w5_16 d1 (q + 4 * p5) p5' s4

/-- First-order adaptive subtree checker for `t1` (`i ≡ 1 (mod 5)`). -/
def klMin5CheckSub1 (t0 t1 t3 t4 : KLMinTree5) (wl w16 w5_2 : ℕ) :
    ℕ → ℕ → ℕ → KLMinTree5 → Bool
  | d, q, _, .l v => klMin5Leaf1 t0 t1 t3 t4 wl w16 w5_2 d q v
  | d, q, p5, .l5 _ v0 v1 v2 v3 v4 =>
      let d1 := d + 1
      klMin5Leaf1 t0 t1 t3 t4 wl w16 w5_2 d1 q v0 &&
      klMin5Leaf1 t0 t1 t3 t4 wl w16 w5_2 d1 (q + p5) v1 &&
      klMin5Leaf1 t0 t1 t3 t4 wl w16 w5_2 d1 (q + 2 * p5) v2 &&
      klMin5Leaf1 t0 t1 t3 t4 wl w16 w5_2 d1 (q + 3 * p5) v3 &&
      klMin5Leaf1 t0 t1 t3 t4 wl w16 w5_2 d1 (q + 4 * p5) v4
  | d, q, p5, .n _ s0 s1 s2 s3 s4 =>
      let d1 := d + 1
      let p5' := 5 * p5
      klMin5CheckSub1 t0 t1 t3 t4 wl w16 w5_2 d1 q p5' s0 &&
      klMin5CheckSub1 t0 t1 t3 t4 wl w16 w5_2 d1 (q + p5) p5' s1 &&
      klMin5CheckSub1 t0 t1 t3 t4 wl w16 w5_2 d1 (q + 2 * p5) p5' s2 &&
      klMin5CheckSub1 t0 t1 t3 t4 wl w16 w5_2 d1 (q + 3 * p5) p5' s3 &&
      klMin5CheckSub1 t0 t1 t3 t4 wl w16 w5_2 d1 (q + 4 * p5) p5' s4

/-- First-order adaptive subtree checker for `t3` (`i ≡ 3 (mod 5)`). -/
def klMin5CheckSub3 (t0 t1 t3 t4 : KLMinTree5) (wl w16 w5_8 : ℕ) :
    ℕ → ℕ → ℕ → KLMinTree5 → Bool
  | d, q, _, .l v => klMin5Leaf3 t0 t1 t3 t4 wl w16 w5_8 d q v
  | d, q, p5, .l5 _ v0 v1 v2 v3 v4 =>
      let d1 := d + 1
      klMin5Leaf3 t0 t1 t3 t4 wl w16 w5_8 d1 q v0 &&
      klMin5Leaf3 t0 t1 t3 t4 wl w16 w5_8 d1 (q + p5) v1 &&
      klMin5Leaf3 t0 t1 t3 t4 wl w16 w5_8 d1 (q + 2 * p5) v2 &&
      klMin5Leaf3 t0 t1 t3 t4 wl w16 w5_8 d1 (q + 3 * p5) v3 &&
      klMin5Leaf3 t0 t1 t3 t4 wl w16 w5_8 d1 (q + 4 * p5) v4
  | d, q, p5, .n _ s0 s1 s2 s3 s4 =>
      let d1 := d + 1
      let p5' := 5 * p5
      klMin5CheckSub3 t0 t1 t3 t4 wl w16 w5_8 d1 q p5' s0 &&
      klMin5CheckSub3 t0 t1 t3 t4 wl w16 w5_8 d1 (q + p5) p5' s1 &&
      klMin5CheckSub3 t0 t1 t3 t4 wl w16 w5_8 d1 (q + 2 * p5) p5' s2 &&
      klMin5CheckSub3 t0 t1 t3 t4 wl w16 w5_8 d1 (q + 3 * p5) p5' s3 &&
      klMin5CheckSub3 t0 t1 t3 t4 wl w16 w5_8 d1 (q + 4 * p5) p5' s4

/-- First-order adaptive subtree checker for `t4` (`i ≡ 4 (mod 5)`). -/
def klMin5CheckSub4 (t0 t1 t3 t4 : KLMinTree5) (wl w16 w5_4 : ℕ) :
    ℕ → ℕ → ℕ → KLMinTree5 → Bool
  | d, q, _, .l v => klMin5Leaf4 t0 t1 t3 t4 wl w16 w5_4 d q v
  | d, q, p5, .l5 _ v0 v1 v2 v3 v4 =>
      let d1 := d + 1
      klMin5Leaf4 t0 t1 t3 t4 wl w16 w5_4 d1 q v0 &&
      klMin5Leaf4 t0 t1 t3 t4 wl w16 w5_4 d1 (q + p5) v1 &&
      klMin5Leaf4 t0 t1 t3 t4 wl w16 w5_4 d1 (q + 2 * p5) v2 &&
      klMin5Leaf4 t0 t1 t3 t4 wl w16 w5_4 d1 (q + 3 * p5) v3 &&
      klMin5Leaf4 t0 t1 t3 t4 wl w16 w5_4 d1 (q + 4 * p5) v4
  | d, q, p5, .n _ s0 s1 s2 s3 s4 =>
      let d1 := d + 1
      let p5' := 5 * p5
      klMin5CheckSub4 t0 t1 t3 t4 wl w16 w5_4 d1 q p5' s0 &&
      klMin5CheckSub4 t0 t1 t3 t4 wl w16 w5_4 d1 (q + p5) p5' s1 &&
      klMin5CheckSub4 t0 t1 t3 t4 wl w16 w5_4 d1 (q + 2 * p5) p5' s2 &&
      klMin5CheckSub4 t0 t1 t3 t4 wl w16 w5_4 d1 (q + 3 * p5) p5' s3 &&
      klMin5CheckSub4 t0 t1 t3 t4 wl w16 w5_4 d1 (q + 4 * p5) p5' s4

/-- Compositional node rule for `klMin5CheckSub0`. -/
theorem klMin5CheckSub0_node {t0 t1 t3 t4 : KLMinTree5} {wl w16 w5_16 d q p5 m : ℕ}
    {s0 s1 s2 s3 s4 : KLMinTree5}
    (h0 : klMin5CheckSub0 t0 t1 t3 t4 wl w16 w5_16 (d + 1) q (5 * p5) s0 = true)
    (h1 : klMin5CheckSub0 t0 t1 t3 t4 wl w16 w5_16 (d + 1) (q + p5) (5 * p5) s1 = true)
    (h2 : klMin5CheckSub0 t0 t1 t3 t4 wl w16 w5_16 (d + 1) (q + 2 * p5) (5 * p5) s2 = true)
    (h3 : klMin5CheckSub0 t0 t1 t3 t4 wl w16 w5_16 (d + 1) (q + 3 * p5) (5 * p5) s3 = true)
    (h4 : klMin5CheckSub0 t0 t1 t3 t4 wl w16 w5_16 (d + 1) (q + 4 * p5) (5 * p5) s4 = true) :
    klMin5CheckSub0 t0 t1 t3 t4 wl w16 w5_16 d q p5 (.n m s0 s1 s2 s3 s4) = true := by
  simp [klMin5CheckSub0, h0, h1, h2, h3, h4]

/-- Compositional node rule for `klMin5CheckSub1`. -/
theorem klMin5CheckSub1_node {t0 t1 t3 t4 : KLMinTree5} {wl w16 w5_2 d q p5 m : ℕ}
    {s0 s1 s2 s3 s4 : KLMinTree5}
    (h0 : klMin5CheckSub1 t0 t1 t3 t4 wl w16 w5_2 (d + 1) q (5 * p5) s0 = true)
    (h1 : klMin5CheckSub1 t0 t1 t3 t4 wl w16 w5_2 (d + 1) (q + p5) (5 * p5) s1 = true)
    (h2 : klMin5CheckSub1 t0 t1 t3 t4 wl w16 w5_2 (d + 1) (q + 2 * p5) (5 * p5) s2 = true)
    (h3 : klMin5CheckSub1 t0 t1 t3 t4 wl w16 w5_2 (d + 1) (q + 3 * p5) (5 * p5) s3 = true)
    (h4 : klMin5CheckSub1 t0 t1 t3 t4 wl w16 w5_2 (d + 1) (q + 4 * p5) (5 * p5) s4 = true) :
    klMin5CheckSub1 t0 t1 t3 t4 wl w16 w5_2 d q p5 (.n m s0 s1 s2 s3 s4) = true := by
  simp [klMin5CheckSub1, h0, h1, h2, h3, h4]

/-- Compositional node rule for `klMin5CheckSub3`. -/
theorem klMin5CheckSub3_node {t0 t1 t3 t4 : KLMinTree5} {wl w16 w5_8 d q p5 m : ℕ}
    {s0 s1 s2 s3 s4 : KLMinTree5}
    (h0 : klMin5CheckSub3 t0 t1 t3 t4 wl w16 w5_8 (d + 1) q (5 * p5) s0 = true)
    (h1 : klMin5CheckSub3 t0 t1 t3 t4 wl w16 w5_8 (d + 1) (q + p5) (5 * p5) s1 = true)
    (h2 : klMin5CheckSub3 t0 t1 t3 t4 wl w16 w5_8 (d + 1) (q + 2 * p5) (5 * p5) s2 = true)
    (h3 : klMin5CheckSub3 t0 t1 t3 t4 wl w16 w5_8 (d + 1) (q + 3 * p5) (5 * p5) s3 = true)
    (h4 : klMin5CheckSub3 t0 t1 t3 t4 wl w16 w5_8 (d + 1) (q + 4 * p5) (5 * p5) s4 = true) :
    klMin5CheckSub3 t0 t1 t3 t4 wl w16 w5_8 d q p5 (.n m s0 s1 s2 s3 s4) = true := by
  simp [klMin5CheckSub3, h0, h1, h2, h3, h4]

/-- Compositional node rule for `klMin5CheckSub4`. -/
theorem klMin5CheckSub4_node {t0 t1 t3 t4 : KLMinTree5} {wl w16 w5_4 d q p5 m : ℕ}
    {s0 s1 s2 s3 s4 : KLMinTree5}
    (h0 : klMin5CheckSub4 t0 t1 t3 t4 wl w16 w5_4 (d + 1) q (5 * p5) s0 = true)
    (h1 : klMin5CheckSub4 t0 t1 t3 t4 wl w16 w5_4 (d + 1) (q + p5) (5 * p5) s1 = true)
    (h2 : klMin5CheckSub4 t0 t1 t3 t4 wl w16 w5_4 (d + 1) (q + 2 * p5) (5 * p5) s2 = true)
    (h3 : klMin5CheckSub4 t0 t1 t3 t4 wl w16 w5_4 (d + 1) (q + 3 * p5) (5 * p5) s3 = true)
    (h4 : klMin5CheckSub4 t0 t1 t3 t4 wl w16 w5_4 (d + 1) (q + 4 * p5) (5 * p5) s4 = true) :
    klMin5CheckSub4 t0 t1 t3 t4 wl w16 w5_4 d q p5 (.n m s0 s1 s2 s3 s4) = true := by
  simp [klMin5CheckSub4, h0, h1, h2, h3, h4]

section KLMin5ElimSoundness

private theorem elim_formula_mono {wl w16 x y : ℕ} (h : x ≤ y) :
    (w16 * x - 1) / wl ≤ (w16 * y - 1) / wl :=
  Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_left w16 h) 1)

private theorem div5_affine16_mod_pow5 (r d : ℕ) :
    ((16 * (r % 5 ^ (d + 1)) + 9) / 5) % 5 ^ d = ((16 * r + 9) / 5) % 5 ^ d := by
  have hdm := (Nat.mod_add_div r (5 ^ (d + 1))).symm
  have hpow : 5 ^ (d + 1) = 5 * 5 ^ d := by rw [pow_succ']
  have hrel : 16 * r + 9 = (16 * (r % 5 ^ (d + 1)) + 9) + 5 * (5 ^ d * (16 * (r / 5 ^ (d + 1)))) := by
    nth_rw 1 [hdm]
    nth_rw 2 [hpow]
    ring
  rw [hrel, Nat.add_mul_div_left _ _ (by decide : 0 < 5), Nat.add_mul_mod_self_left]

/-- `klMin5LookupElim` depends only on `r % 5 ^ d`. -/
theorem klMin5LookupElim_mod (t0 t1 t3 t4 : KLMinTree5) (wl w16 d r : ℕ) :
    klMin5LookupElim t0 t1 t3 t4 wl w16 d (r % 5 ^ d) =
      klMin5LookupElim t0 t1 t3 t4 wl w16 d r := by
  cases d with
  | zero => rfl
  | succ d =>
      dsimp only [klMin5LookupElim]
      rw [nat_mod_pow5_mod5]
      have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
      rcases hm with h | h | h | h | h <;> simp only [h]
      · rw [nat_div_mod_pow5, KLMinTree5.lookupMin_mod]
      · rw [nat_div_mod_pow5, KLMinTree5.lookupMin_mod]
      · rw [KLMinTree5.lookupMin_of_mod_eq t1 (div5_affine16_mod_pow5 r d)]
      · rw [nat_div_mod_pow5, KLMinTree5.lookupMin_mod]
      · rw [nat_div_mod_pow5, KLMinTree5.lookupMin_mod]

/-- `klMin5LookupElim` is invariant under congruence `mod 5 ^ d`. -/
theorem klMin5LookupElim_of_mod_eq (t0 t1 t3 t4 : KLMinTree5) (wl w16 : ℕ) {d r₁ r₂ : ℕ}
    (h : r₁ % 5 ^ d = r₂ % 5 ^ d) :
    klMin5LookupElim t0 t1 t3 t4 wl w16 d r₁ = klMin5LookupElim t0 t1 t3 t4 wl w16 d r₂ := by
  rw [← klMin5LookupElim_mod t0 t1 t3 t4 wl w16 d r₁, h,
      klMin5LookupElim_mod t0 t1 t3 t4 wl w16 d r₂]

/-- `klMin5LookupElim` lower-bounds `klMin5Weight` for all `d, r`. -/
theorem klMin5LookupElim_le_weight {cmx dMax : ℕ} {t0 t1 t3 t4 : KLMinTree5}
    (h0 : t0.treeOk cmx dMax = true) (h1 : t1.treeOk cmx dMax = true)
    (h3 : t3.treeOk cmx dMax = true) (h4 : t4.treeOk cmx dMax = true)
    (wl w16 d r : ℕ) :
    klMin5LookupElim t0 t1 t3 t4 wl w16 d r ≤ klMin5Weight t0 t1 t3 t4 wl w16 r := by
  cases d with
  | zero =>
      dsimp only [klMin5LookupElim, klMin5Weight, min5Nat]
      have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
      rcases hm with h | h | h | h | h <;> simp only [h]
      · exact le_trans (min_le_left _ _) (KLMinTree5.minVal_le_eval h0 _)
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (KLMinTree5.minVal_le_eval h1 _))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_left _ _) (elim_formula_mono (KLMinTree5.minVal_le_eval h1 _))))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (KLMinTree5.minVal_le_eval h3 _))))
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (KLMinTree5.minVal_le_eval h4 _))))
  | succ d =>
      dsimp only [klMin5LookupElim, klMin5Weight]
      have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
      rcases hm with h | h | h | h | h <;> simp only [h]
      · exact KLMinTree5.lookupMin_le_eval h0 d (r / 5)
      · exact KLMinTree5.lookupMin_le_eval h1 d (r / 5)
      · exact elim_formula_mono (KLMinTree5.lookupMin_le_eval h1 d ((16 * r + 9) / 5))
      · exact KLMinTree5.lookupMin_le_eval h3 d (r / 5)
      · exact KLMinTree5.lookupMin_le_eval h4 d (r / 5)

/-- `klMin5LookupElim` is monotone increasing in depth `d`. -/
theorem klMin5LookupElim_mono_depth {cmx dMax : ℕ} {t0 t1 t3 t4 : KLMinTree5}
    (h0 : t0.treeOk cmx dMax = true) (h1 : t1.treeOk cmx dMax = true)
    (h3 : t3.treeOk cmx dMax = true) (h4 : t4.treeOk cmx dMax = true)
    (wl w16 : ℕ) {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (r : ℕ) :
    klMin5LookupElim t0 t1 t3 t4 wl w16 d₁ r ≤ klMin5LookupElim t0 t1 t3 t4 wl w16 d₂ r := by
  cases d₁ with
  | zero =>
      cases d₂ with
      | zero => exact le_rfl
      | succ d₂ =>
          dsimp only [klMin5LookupElim, min5Nat]
          have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
          rcases hm with h | h | h | h | h <;> simp only [h]
          · exact le_trans (min_le_left _ _) (KLMinTree5.minVal_le_lookupMin h0 d₂ _)
          · exact le_trans (min_le_right _ _)
              (le_trans (min_le_left _ _) (KLMinTree5.minVal_le_lookupMin h1 d₂ _))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
              (le_trans (min_le_left _ _) (elim_formula_mono (KLMinTree5.minVal_le_lookupMin h1 d₂ _))))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
              (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (KLMinTree5.minVal_le_lookupMin h3 d₂ _))))
          · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
              (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (KLMinTree5.minVal_le_lookupMin h4 d₂ _))))
  | succ d₁ =>
      cases d₂ with
      | zero => omega
      | succ d₂ =>
          dsimp only [klMin5LookupElim]
          have hle' : d₁ ≤ d₂ := by omega
          have hm : r % 5 = 0 ∨ r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
          rcases hm with h | h | h | h | h <;> simp only [h]
          · exact KLMinTree5.lookupMin_mono_depth h0 hle' (r / 5)
          · exact KLMinTree5.lookupMin_mono_depth h1 hle' (r / 5)
          · exact elim_formula_mono (KLMinTree5.lookupMin_mono_depth h1 hle' ((16 * r + 9) / 5))
          · exact KLMinTree5.lookupMin_mono_depth h3 hle' (r / 5)
          · exact KLMinTree5.lookupMin_mono_depth h4 hle' (r / 5)

/-- `klMin5Weight` depends only on `i % 5 ^ (dMax + 1)` when all four subtrees have depth `≤ dMax`. -/
theorem klMin5Weight_mod {cmx dMax : ℕ} {t0 t1 t3 t4 : KLMinTree5}
    (h0 : t0.treeOk cmx dMax = true) (h1 : t1.treeOk cmx dMax = true)
    (h3 : t3.treeOk cmx dMax = true) (h4 : t4.treeOk cmx dMax = true)
    (wl w16 i : ℕ) :
    klMin5Weight t0 t1 t3 t4 wl w16 (i % 5 ^ (dMax + 1)) =
      klMin5Weight t0 t1 t3 t4 wl w16 i := by
  dsimp only [klMin5Weight]
  rw [nat_mod_pow5_mod5]
  have hm : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  rcases hm with h | h | h | h | h <;> simp only [h]
  · rw [nat_div_mod_pow5, KLMinTree5.eval_mod h0]
  · rw [nat_div_mod_pow5, KLMinTree5.eval_mod h1]
  · rw [← KLMinTree5.eval_mod h1 ((16 * (i % 5 ^ (dMax + 1)) + 9) / 5),
        div5_affine16_mod_pow5 i dMax, KLMinTree5.eval_mod h1]
  · rw [nat_div_mod_pow5, KLMinTree5.eval_mod h3]
  · rw [nat_div_mod_pow5, KLMinTree5.eval_mod h4]

/-- Uniform `[1, cmx]` bounds on `klMin5Weight` including the algebraically eliminated `i % 5 = 2` branch. -/
theorem klMin5Weight_bounds {cmx dMax wl w16 : ℕ} {t0 t1 t3 t4 : KLMinTree5}
    (h0 : t0.treeOk cmx dMax = true) (h1 : t1.treeOk cmx dMax = true)
    (h3 : t3.treeOk cmx dMax = true) (h4 : t4.treeOk cmx dMax = true)
    (hwl : 0 < wl) (hw16_le : w16 ≤ wl) (hmin1 : wl + 1 ≤ w16 * t1.minVal) :
    ∀ i : ℕ, 1 ≤ klMin5Weight t0 t1 t3 t4 wl w16 i ∧ klMin5Weight t0 t1 t3 t4 wl w16 i ≤ cmx := by
  intro i
  dsimp only [klMin5Weight]
  have hm : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  rcases hm with h | h | h | h | h <;> simp only [h]
  · exact KLMinTree5.eval_bounds h0 (i / 5)
  · exact KLMinTree5.eval_bounds h1 (i / 5)
  · have hmv : t1.minVal ≤ t1.eval ((16 * i + 9) / 5) := KLMinTree5.minVal_le_eval h1 _
    have hbd := KLMinTree5.eval_bounds h1 ((16 * i + 9) / 5)
    have hge : wl + 1 ≤ w16 * t1.eval ((16 * i + 9) / 5) :=
      le_trans hmin1 (Nat.mul_le_mul_left w16 hmv)
    have hlo : 1 ≤ (w16 * t1.eval ((16 * i + 9) / 5) - 1) / wl :=
      (Nat.le_div_iff_mul_le hwl).mpr (by omega)
    have hhi : (w16 * t1.eval ((16 * i + 9) / 5) - 1) / wl ≤ cmx := by
      refine Nat.div_le_of_le_mul ?_
      calc w16 * t1.eval ((16 * i + 9) / 5) - 1
          ≤ w16 * t1.eval ((16 * i + 9) / 5) := Nat.sub_le _ _
        _ ≤ wl * cmx := Nat.mul_le_mul hw16_le hbd.2
    exact ⟨hlo, hhi⟩
  · exact KLMinTree5.eval_bounds h3 (i / 5)
  · exact KLMinTree5.eval_bounds h4 (i / 5)

private theorem klMin5CheckSub0_eq (t0 t1 t3 t4 : KLMinTree5) (wl w16 w5_16 d q p5 : ℕ) (sub : KLMinTree5) :
    klMin5CheckSub0 t0 t1 t3 t4 wl w16 w5_16 d q p5 sub =
      klMin5CheckSub (klMin5Leaf0 t0 t1 t3 t4 wl w16 w5_16) d q p5 sub := by
  induction sub generalizing d q p5 with
  | l _ => rfl
  | l5 _ _ _ _ _ _ => rfl
  | n _ s0 s1 s2 s3 s4 ih0 ih1 ih2 ih3 ih4 =>
      simp only [klMin5CheckSub0, klMin5CheckSub, ih0, ih1, ih2, ih3, ih4]

private theorem klMin5CheckSub1_eq (t0 t1 t3 t4 : KLMinTree5) (wl w16 w5_2 d q p5 : ℕ) (sub : KLMinTree5) :
    klMin5CheckSub1 t0 t1 t3 t4 wl w16 w5_2 d q p5 sub =
      klMin5CheckSub (klMin5Leaf1 t0 t1 t3 t4 wl w16 w5_2) d q p5 sub := by
  induction sub generalizing d q p5 with
  | l _ => rfl
  | l5 _ _ _ _ _ _ => rfl
  | n _ s0 s1 s2 s3 s4 ih0 ih1 ih2 ih3 ih4 =>
      simp only [klMin5CheckSub1, klMin5CheckSub, ih0, ih1, ih2, ih3, ih4]

private theorem klMin5CheckSub3_eq (t0 t1 t3 t4 : KLMinTree5) (wl w16 w5_8 d q p5 : ℕ) (sub : KLMinTree5) :
    klMin5CheckSub3 t0 t1 t3 t4 wl w16 w5_8 d q p5 sub =
      klMin5CheckSub (klMin5Leaf3 t0 t1 t3 t4 wl w16 w5_8) d q p5 sub := by
  induction sub generalizing d q p5 with
  | l _ => rfl
  | l5 _ _ _ _ _ _ => rfl
  | n _ s0 s1 s2 s3 s4 ih0 ih1 ih2 ih3 ih4 =>
      simp only [klMin5CheckSub3, klMin5CheckSub, ih0, ih1, ih2, ih3, ih4]

private theorem klMin5CheckSub4_eq (t0 t1 t3 t4 : KLMinTree5) (wl w16 w5_4 d q p5 : ℕ) (sub : KLMinTree5) :
    klMin5CheckSub4 t0 t1 t3 t4 wl w16 w5_4 d q p5 sub =
      klMin5CheckSub (klMin5Leaf4 t0 t1 t3 t4 wl w16 w5_4) d q p5 sub := by
  induction sub generalizing d q p5 with
  | l _ => rfl
  | l5 _ _ _ _ _ _ => rfl
  | n _ s0 s1 s2 s3 s4 ih0 ih1 ih2 ih3 ih4 =>
      simp only [klMin5CheckSub4, klMin5CheckSub, ih0, ih1, ih2, ih3, ih4]

private theorem klMin5CheckSub_sound {leafOk : ℕ → ℕ → ℕ → Bool} {cmx dSub d q : ℕ} {sub : KLMinTree5}
    (hok : sub.treeOk cmx dSub = true) (hq : q < 5 ^ d)
    (hchk : klMin5CheckSub leafOk d q (5 ^ d) sub = true) :
    ∀ x : ℕ, ∃ d' q' : ℕ, d' ≤ d + dSub ∧ (q + 5 ^ d * x) % 5 ^ d' = q' ∧
      leafOk d' q' (sub.eval x) = true := by
  induction sub generalizing dSub d q with
  | l v =>
      intro x
      refine ⟨d, q, Nat.le_add_right d dSub, ?_, hchk⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]
  | l5 m v0 v1 v2 v3 v4 =>
      cases dSub with
      | zero => simp [KLMinTree5.treeOk] at hok
      | succ dSub =>
          simp only [klMin5CheckSub, Bool.and_eq_true] at hchk
          intro x
          have hpow1 : 5 ^ (d + 1) = 5 * 5 ^ d := by rw [pow_succ']
          have h5x : x = x % 5 + 5 * (x / 5) := (Nat.mod_add_div x 5).symm
          have hsplit : q + 5 ^ d * x = (q + (x % 5) * 5 ^ d) + 5 ^ (d + 1) * (x / 5) := by
            conv_lhs => rw [h5x]
            rw [hpow1]; ring
          have hq1 : q + (x % 5) * 5 ^ d < 5 ^ (d + 1) := by
            have hx5 : x % 5 < 5 := Nat.mod_lt x (by decide)
            rw [hpow1]; nlinarith
          have hmod1 : (q + 5 ^ d * x) % 5 ^ (d + 1) = q + (x % 5) * 5 ^ d := by
            rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq1]
          dsimp only [KLMinTree5.eval]
          have hm : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
          rcases hm with h | h | h | h | h
          · refine ⟨d + 1, q, by omega, by simpa [h] using hmod1, ?_⟩
            simp only [h]; exact hchk.1.1.1.1
          · refine ⟨d + 1, q + 5 ^ d, by omega, by simpa [h] using hmod1, ?_⟩
            simp only [h]; exact hchk.1.1.1.2
          · refine ⟨d + 1, q + 2 * 5 ^ d, by omega, by simpa [h] using hmod1, ?_⟩
            simp only [h]; exact hchk.1.1.2
          · refine ⟨d + 1, q + 3 * 5 ^ d, by omega, by simpa [h] using hmod1, ?_⟩
            simp only [h]; exact hchk.1.2
          · refine ⟨d + 1, q + 4 * 5 ^ d, by omega, by simpa [h] using hmod1, ?_⟩
            simp only [h]; exact hchk.2
  | n m s0 s1 s2 s3 s4 ih0 ih1 ih2 ih3 ih4 =>
      cases dSub with
      | zero => simp [KLMinTree5.treeOk] at hok
      | succ dSub =>
          simp only [KLMinTree5.treeOk, Bool.and_eq_true] at hok
          simp only [klMin5CheckSub, Bool.and_eq_true] at hchk
          have hpow1 : 5 * 5 ^ d = 5 ^ (d + 1) := (pow_succ' 5 d).symm
          rw [hpow1] at hchk
          intro x
          have h5x : x = x % 5 + 5 * (x / 5) := (Nat.mod_add_div x 5).symm
          have hsplit : q + 5 ^ d * x = (q + (x % 5) * 5 ^ d) + 5 ^ (d + 1) * (x / 5) := by
            conv_lhs => rw [h5x]
            rw [← hpow1]; ring
          dsimp only [KLMinTree5.eval]
          have hm : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
          rcases hm with h | h | h | h | h <;> simp only [h]
          · rcases ih0 hok.1.1.1.1.2 (by rw [← hpow1]; nlinarith) hchk.1.1.1.1 (x / 5) with ⟨d', q', hd', hmod', hl'⟩
            exact ⟨d', q', by omega, by rwa [hsplit, h, zero_mul, add_zero], hl'⟩
          · rcases ih1 hok.1.1.1.2 (by rw [← hpow1]; nlinarith) hchk.1.1.1.2 (x / 5) with ⟨d', q', hd', hmod', hl'⟩
            exact ⟨d', q', by omega, by rwa [hsplit, h, one_mul], hl'⟩
          · rcases ih2 hok.1.1.2 (by rw [← hpow1]; nlinarith) hchk.1.1.2 (x / 5) with ⟨d', q', hd', hmod', hl'⟩
            exact ⟨d', q', by omega, by rwa [hsplit, h], hl'⟩
          · rcases ih3 hok.1.2 (by rw [← hpow1]; nlinarith) hchk.1.2 (x / 5) with ⟨d', q', hd', hmod', hl'⟩
            exact ⟨d', q', by omega, by rwa [hsplit, h], hl'⟩
          · rcases ih4 hok.2 (by rw [← hpow1]; nlinarith) hchk.2 (x / 5) with ⟨d', q', hd', hmod', hl'⟩
            exact ⟨d', q', by omega, by rwa [hsplit, h], hl'⟩

private theorem pow5_dvd_of_le {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : 5 ^ d₁ ∣ 5 ^ d₂ :=
  Nat.pow_dvd_pow 5 h

private theorem mod_pow5_congr_affine {a b x y d : ℕ} (h : x % 5 ^ d = y % 5 ^ d) :
    (a * x + b) % 5 ^ d = (a * y + b) % 5 ^ d := by
  calc (a * x + b) % 5 ^ d
      = ((a * x) % 5 ^ d + b % 5 ^ d) % 5 ^ d := Nat.add_mod _ _ _
    _ = ((a * (x % 5 ^ d)) % 5 ^ d + b % 5 ^ d) % 5 ^ d := by rw [Nat.mul_mod_mod]
    _ = ((a * (y % 5 ^ d)) % 5 ^ d + b % 5 ^ d) % 5 ^ d := by rw [h]
    _ = ((a * y) % 5 ^ d + b % 5 ^ d) % 5 ^ d := by rw [Nat.mul_mod_mod]
    _ = (a * y + b) % 5 ^ d := (Nat.add_mod _ _ _).symm

/-- Master soundness bridge: verified `(t0, t1, t3, t4)` satisfy the exact `5x + 1` state
inequality on ALL `5 ^ (dMax + 1)` virtual states, including the eliminated `i % 5 = 2` branch. -/
theorem klMin5Weight_step_ineq {cmx dMax wl w16 w5_16 w5_8 w5_4 w5_2 : ℕ}
    {t0 t1 t3 t4 : KLMinTree5}
    (h0 : t0.treeOk cmx dMax = true) (h1 : t1.treeOk cmx dMax = true)
    (h3 : t3.treeOk cmx dMax = true) (h4 : t4.treeOk cmx dMax = true)
    (hmin1 : wl + 1 ≤ w16 * t1.minVal)
    (hc0 : klMin5CheckSub0 t0 t1 t3 t4 wl w16 w5_16 0 0 1 t0 = true)
    (hc1 : klMin5CheckSub1 t0 t1 t3 t4 wl w16 w5_2 0 0 1 t1 = true)
    (hc3 : klMin5CheckSub3 t0 t1 t3 t4 wl w16 w5_8 0 0 1 t3 = true)
    (hc4 : klMin5CheckSub4 t0 t1 t3 t4 wl w16 w5_4 0 0 1 t4 = true) :
    let N := 5 ^ (dMax + 1)
    let M := 5 ^ dMax
    let c := klMin5Weight t0 t1 t3 t4 wl w16
    let wt := klMin5LookupElim t0 t1 t3 t4 wl w16 dMax
    ∀ i < N,
      wl * c i + 1 ≤
        w16 * c ((16 * i + 9) % N) +
        match i % 5 with
        | 0 => w5_16 * wt ((16 * (i / 5) + 1) % M)
        | 1 => w5_2 * wt ((2 * (i / 5)) % M)
        | 2 => 0
        | 3 => w5_8 * wt ((8 * (i / 5) + 5) % M)
        | _ => w5_4 * wt ((4 * (i / 5) + 3) % M) := by
  intro N M c wt i _
  have hc_mod : c ((16 * i + 9) % N) = c (16 * i + 9) :=
    klMin5Weight_mod h0 h1 h3 h4 wl w16 (16 * i + 9)
  rw [hc_mod]
  let q := i / 5
  have hi_decomp : i = 5 * q + i % 5 := by
    have := Nat.div_add_mod i 5; omega
  have hwt_le : ∀ {d' q' a b : ℕ}, d' ≤ dMax → q % 5 ^ d' = q' →
      klMin5LookupElim t0 t1 t3 t4 wl w16 d' (a * q' + b) ≤ wt ((a * q + b) % M) := by
    intro d' q' a b hd' hq'
    have hcon1 : (a * q' + b) % 5 ^ d' = (a * q + b) % 5 ^ d' := by
      have hq'm : q' % 5 ^ d' = q % 5 ^ d' := by
        rw [← hq', Nat.mod_mod]
      exact mod_pow5_congr_affine hq'm
    have hcon2 : (a * q + b) % 5 ^ d' = ((a * q + b) % M) % 5 ^ d' :=
      (Nat.mod_mod_of_dvd (a * q + b) (pow5_dvd_of_le hd')).symm
    rw [klMin5LookupElim_of_mod_eq t0 t1 t3 t4 wl w16 (hcon1.trans hcon2)]
    exact klMin5LookupElim_mono_depth h0 h1 h3 h4 wl w16 hd' ((a * q + b) % M)
  have hlk_le : ∀ {t : KLMinTree5} (_ht : t.treeOk cmx dMax = true) {d' q' a b : ℕ},
      q % 5 ^ d' = q' → t.lookupMin d' (a * q' + b) ≤ t.eval (a * q + b) := by
    intro t ht d' q' a b hq'
    have hq'm : q' % 5 ^ d' = q % 5 ^ d' := by rw [← hq', Nat.mod_mod]
    rw [KLMinTree5.lookupMin_of_mod_eq t (mod_pow5_congr_affine hq'm)]
    exact KLMinTree5.lookupMin_le_eval ht d' (a * q + b)
  have hm : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  rcases hm with h | h | h | h | h
  · -- i % 5 = 0
    have hc0' : klMin5CheckSub (klMin5Leaf0 t0 t1 t3 t4 wl w16 w5_16) 0 0 (5 ^ 0) t0 = true := by
      simpa [klMin5CheckSub0_eq] using hc0
    rcases klMin5CheckSub_sound h0 (by decide) hc0' q with ⟨d', q', hd', hq', hl⟩
    simp only [zero_add, pow_zero, one_mul] at hd' hq'
    have hle := nat_le_of_ble5 hl
    have hci : c i = t0.eval q := by simp [c, klMin5Weight, h, q]
    have hnxt_m : (16 * i + 9) % 5 = 4 := by omega
    have hnxt_q : (16 * i + 9) / 5 = 16 * q + 1 := by omega
    have hcn : c (16 * i + 9) = t4.eval (16 * q + 1) := by
      simp [c, klMin5Weight, hnxt_m, hnxt_q]
    simp only [h]
    rw [hci, hcn]
    exact le_trans hle (Nat.add_le_add
      (Nat.mul_le_mul_left w16 (hlk_le h4 hq'))
      (Nat.mul_le_mul_left w5_16 (hwt_le hd' hq')))
  · -- i % 5 = 1
    have hc1' : klMin5CheckSub (klMin5Leaf1 t0 t1 t3 t4 wl w16 w5_2) 0 0 (5 ^ 0) t1 = true := by
      simpa [klMin5CheckSub1_eq] using hc1
    rcases klMin5CheckSub_sound h1 (by decide) hc1' q with ⟨d', q', hd', hq', hl⟩
    simp only [zero_add, pow_zero, one_mul] at hd' hq'
    have hle := nat_le_of_ble5 hl
    have hci : c i = t1.eval q := by simp [c, klMin5Weight, h, q]
    have hnxt_m : (16 * i + 9) % 5 = 0 := by omega
    have hnxt_q : (16 * i + 9) / 5 = 16 * q + 5 := by omega
    have hcn : c (16 * i + 9) = t0.eval (16 * q + 5) := by
      simp [c, klMin5Weight, hnxt_m, hnxt_q]
    simp only [h]
    rw [hci, hcn]
    have hwt2 : klMin5LookupElim t0 t1 t3 t4 wl w16 d' (2 * q') ≤ wt ((2 * q) % M) := by
      simpa only [add_zero] using hwt_le (a := 2) (b := 0) hd' hq'
    exact le_trans hle (Nat.add_le_add
      (Nat.mul_le_mul_left w16 (hlk_le h0 hq'))
      (Nat.mul_le_mul_left w5_2 hwt2))
  · -- i % 5 = 2 (algebraically eliminated!)
    have hci : c i = (w16 * t1.eval ((16 * i + 9) / 5) - 1) / wl := by
      simp [c, klMin5Weight, h]
    have hnxt_m : (16 * i + 9) % 5 = 1 := by omega
    have hcn : c (16 * i + 9) = t1.eval ((16 * i + 9) / 5) := by
      simp [c, klMin5Weight, hnxt_m]
    simp only [h, add_zero]
    rw [hci, hcn]
    have hge1 : 1 ≤ w16 * t1.eval ((16 * i + 9) / 5) := by
      have hmv := KLMinTree5.minVal_le_eval h1 ((16 * i + 9) / 5)
      have := le_trans hmin1 (Nat.mul_le_mul_left w16 hmv)
      omega
    have hdiv := Nat.mul_div_le (w16 * t1.eval ((16 * i + 9) / 5) - 1) wl
    omega
  · -- i % 5 = 3
    have hc3' : klMin5CheckSub (klMin5Leaf3 t0 t1 t3 t4 wl w16 w5_8) 0 0 (5 ^ 0) t3 = true := by
      simpa [klMin5CheckSub3_eq] using hc3
    rcases klMin5CheckSub_sound h3 (by decide) hc3' q with ⟨d', q', hd', hq', hl⟩
    simp only [zero_add, pow_zero, one_mul] at hd' hq'
    have hle := nat_le_of_ble5 hl
    have hci : c i = t3.eval q := by simp [c, klMin5Weight, h, q]
    have hnxt_m : (16 * i + 9) % 5 = 2 := by omega
    have hnxt2_q : (16 * (16 * i + 9) + 9) / 5 = 256 * q + 184 := by omega
    have hcn : c (16 * i + 9) = (w16 * t1.eval (256 * q + 184) - 1) / wl := by
      simp [c, klMin5Weight, hnxt_m, hnxt2_q]
    simp only [h]
    rw [hci, hcn]
    exact le_trans hle (Nat.add_le_add
      (Nat.mul_le_mul_left w16 (elim_formula_mono (hlk_le h1 hq')))
      (Nat.mul_le_mul_left w5_8 (hwt_le hd' hq')))
  · -- i % 5 = 4
    have hc4' : klMin5CheckSub (klMin5Leaf4 t0 t1 t3 t4 wl w16 w5_4) 0 0 (5 ^ 0) t4 = true := by
      simpa [klMin5CheckSub4_eq] using hc4
    rcases klMin5CheckSub_sound h4 (by decide) hc4' q with ⟨d', q', hd', hq', hl⟩
    simp only [zero_add, pow_zero, one_mul] at hd' hq'
    have hle := nat_le_of_ble5 hl
    have hci : c i = t4.eval q := by simp [c, klMin5Weight, h, q]
    have hnxt_m : (16 * i + 9) % 5 = 3 := by omega
    have hnxt_q : (16 * i + 9) / 5 = 16 * q + 14 := by omega
    have hcn : c (16 * i + 9) = t3.eval (16 * q + 14) := by
      simp [c, klMin5Weight, hnxt_m, hnxt_q]
    simp only [h]
    rw [hci, hcn]
    exact le_trans hle (Nat.add_le_add
      (Nat.mul_le_mul_left w16 (hlk_le h3 hq'))
      (Nat.mul_le_mul_left w5_4 (hwt_le hd' hq')))

end KLMin5ElimSoundness

/-!
## 3. `KL5Params` and Universal Backward-Closed `5x + 1` Discrete-Mellin Bridge
-/

/-- Pure-`ℕ` parameter bundle for a `5x + 1` discrete-Mellin certificate with exponent `a / b`. -/
structure KL5Params where
  k : ℕ
  a : ℕ
  b : ℕ
  d16 : ℕ
  d5_16 : ℕ
  d5_8 : ℕ
  d5_4 : ℕ
  d5_2 : ℕ
  rhoN : ℕ
  rhoD : ℕ
  muN : ℕ
  muD : ℕ
  wl : ℕ
  w16 : ℕ
  w5_16 : ℕ
  w5_8 : ℕ
  w5_4 : ℕ
  w5_2 : ℕ
  cmx : ℕ

/-- Decidable pure-`ℕ` validity predicate for `KL5Params`. -/
def KL5Params.ok (P : KL5Params) : Bool :=
  (2 ≤ P.k) && (0 < P.a) && (P.a < P.b) &&
  (0 < P.rhoD) && (P.rhoD < P.rhoN) &&
  (0 < P.muD) && (P.muD < P.muN) &&
  (0 < P.wl) && (1 ≤ P.cmx) && (0 < P.d16) && (P.w16 ≤ P.wl) &&
  (P.rhoN ^ P.a * P.muD ^ P.b ≤ P.muN ^ P.b * P.rhoD ^ P.a) &&
  (16 * P.rhoD ^ P.d16 ≤ P.rhoN ^ P.d16) &&
  (P.w16 * P.muN ^ P.d16 ≤ P.wl * P.muD ^ P.d16) &&
  (16 * P.rhoD ^ P.d5_16 ≤ 5 * P.rhoN ^ P.d5_16) &&
  (P.w5_16 * P.muN ^ P.d5_16 ≤ P.wl * P.muD ^ P.d5_16) &&
  (8 * P.rhoD ^ P.d5_8 ≤ 5 * P.rhoN ^ P.d5_8) &&
  (P.w5_8 * P.muN ^ P.d5_8 ≤ P.wl * P.muD ^ P.d5_8) &&
  (4 * P.rhoN ^ P.d5_4 ≤ 5 * P.rhoD ^ P.d5_4) &&
  (P.w5_4 * P.muD ^ P.d5_4 ≤ P.wl * P.muN ^ P.d5_4) &&
  (2 * P.rhoN ^ P.d5_2 ≤ 5 * P.rhoD ^ P.d5_2) &&
  (P.w5_2 * P.muD ^ P.d5_2 ≤ P.wl * P.muN ^ P.d5_2)

section FiveXDiscreteMellin

open scoped Classical

private noncomputable def piPredEvenMod5 (P : ℕ → Prop) (M r x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 0 ∧ P n)).card

private noncomputable def piPredOddMod5 (P : ℕ → Prop) (M r x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun n => n % M = r ∧ n % 2 = 1 ∧ P n)).card

private theorem piPredMod5_mono {P : ℕ → Prop} {M r x y : ℕ} (h : x ≤ y) :
    piPredMod P M r x ≤ piPredMod P M r y := by
  unfold piPredMod; apply Finset.card_le_card; intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

private theorem piPredMod5_zero_of_lt {P : ℕ → Prop} {M r x : ℕ} (hr : x < r) :
    piPredMod P M r x = 0 := by
  unfold piPredMod; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn hcond; simp only [Finset.mem_Icc] at hn
  have := Nat.mod_le n M; omega

private theorem piPredMod5_split_parity (P : ℕ → Prop) (M r x : ℕ) :
    piPredMod P M r x = piPredEvenMod5 P M r x + piPredOddMod5 P M r x := by
  unfold piPredMod piPredEvenMod5 piPredOddMod5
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

private theorem pow5_odd (k : ℕ) : 5 ^ k % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem mul_mod_eq_cancel5 {c M x y : ℕ} (hcop : Nat.Coprime c M)
    (hx : x < M) (hy : y < M) (h : (c * x) % M = (c * y) % M) : x = y := by
  by_cases hle : y ≤ x
  · have hsub : M ∣ c * (x - y) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h)
    have hz : x - y = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hsub) (by omega)
    omega
  · have hsub : M ∣ c * (y - x) := by
      rw [Nat.mul_sub]
      exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h.symm)
    have hz : y - x = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hsub) (by omega)
    omega

private theorem inv2_pow_lt5 {M r t : ℕ} (hM : M % 2 = 1) (hr : r < M) :
    ((inv2Mod M)^[t]) r < M := by
  induction t generalizing r with
  | zero => simpa using hr
  | succ t ih => simp only [Function.iterate_succ_apply']; exact inv2Mod_lt hM (ih hr)

private theorem two_pow_inv2_pow5 {M r t : ℕ} (hM : M % 2 = 1) (hr : r < M) :
    (2 ^ t * ((inv2Mod M)^[t]) r) % M = r := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt hr]
  | succ t ih =>
      calc (2 ^ (t + 1) * ((inv2Mod M)^[t + 1]) r) % M
          = (2 ^ t * (2 * inv2Mod M ((inv2Mod M)^[t] r))) % M := by
              rw [pow_succ', Function.iterate_succ_apply']; ring_nf
        _ = ((2 ^ t % M) * ((2 * inv2Mod M ((inv2Mod M)^[t] r)) % M)) % M := Nat.mul_mod _ _ _
        _ = ((2 ^ t % M) * ((((inv2Mod M)^[t]) r) % M)) % M := by
              rw [two_mul_inv2Mod hM (inv2_pow_lt5 hM hr), Nat.mod_eq_of_lt (inv2_pow_lt5 hM hr)]
        _ = (2 ^ t * ((inv2Mod M)^[t]) r) % M := (Nat.mul_mod _ _ _).symm
        _ = r := ih

private theorem two_pow_mod_eq_iff_inv2_pow5 {M r m t : ℕ} (hM : M % 2 = 1) (hr : r < M) :
    (2 ^ t * m) % M = r ↔ m % M = ((inv2Mod M)^[t]) r := by
  have hcop : Nat.Coprime (2 ^ t) M := Nat.Coprime.pow_left t (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hM))
  have hM_pos : 0 < M := by omega
  have hinv_lt : ((inv2Mod M)^[t]) r < M := inv2_pow_lt5 hM hr
  constructor
  · intro h
    have heq : (2 ^ t * (m % M)) % M = (2 ^ t * ((inv2Mod M)^[t]) r) % M := by
      rw [Nat.mul_mod_mod, h, two_pow_inv2_pow5 hM hr]
    exact mul_mod_eq_cancel5 hcop (Nat.mod_lt m hM_pos) hinv_lt heq
  · intro h
    rw [← Nat.mul_mod_mod, h, two_pow_inv2_pow5 hM hr]

private theorem piPredMod5_le_evenMod {P : ℕ → Prop} (hdouble : ∀ m, 1 ≤ m → P m → P (2 * m))
    {M r : ℕ} (hM : M % 2 = 1) (hr : r < M) (q : ℚ) :
    piPredMod P M (inv2Mod M r) ⌊q / 2⌋₊ ≤ piPredEvenMod5 P M r ⌊q⌋₊ := by
  unfold piPredMod piPredEvenMod5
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

private theorem piPredMod5_iter_split_ge {P : ℕ → Prop} (hdouble : ∀ m, 1 ≤ m → P m → P (2 * m))
    {M r : ℕ} (hM : M % 2 = 1) (hr : r < M) (s : ℕ) (q : ℚ) :
    piPredMod P M ((inv2Mod M)^[s] r) ⌊q / (2 ^ s : ℚ)⌋₊ +
      ∑ t ∈ Finset.range s, piPredOddMod5 P M ((inv2Mod M)^[t] r) ⌊q / (2 ^ t : ℚ)⌋₊ ≤
      piPredMod P M r ⌊q⌋₊ := by
  induction s generalizing r q with
  | zero => simp
  | succ s ih =>
      have hstep : piPredMod P M (inv2Mod M r) ⌊q / 2⌋₊ + piPredOddMod5 P M r ⌊q⌋₊ ≤
          piPredMod P M r ⌊q⌋₊ := by
        rw [piPredMod5_split_parity P M r ⌊q⌋₊]
        exact Nat.add_le_add_right (piPredMod5_le_evenMod hdouble hM hr q) _
      have ih' := ih (inv2Mod_lt hM hr) (q / 2)
      have h_inv_step : ((inv2Mod M)^[s]) (inv2Mod M r) = ((inv2Mod M)^[s + 1]) r :=
        (Function.iterate_succ_apply (inv2Mod M) s r).symm
      have h_q_div : q / 2 / (2 ^ s : ℚ) = q / (2 ^ (s + 1) : ℚ) := by rw [div_div, pow_succ']
      rw [h_inv_step, h_q_div] at ih'
      have hsum_congr :
          ∑ t ∈ Finset.range s, piPredOddMod5 P M ((inv2Mod M)^[t] (inv2Mod M r)) ⌊q / 2 / (2 ^ t : ℚ)⌋₊ =
          ∑ t ∈ Finset.range s, piPredOddMod5 P M ((inv2Mod M)^[t + 1] r) ⌊q / (2 ^ (t + 1) : ℚ)⌋₊ := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Function.iterate_succ_apply (inv2Mod M) t r, div_div,
            show (2 : ℚ) * (2 : ℚ) ^ t = (2 ^ (t + 1) : ℚ) by rw [pow_succ']]
      rw [hsum_congr] at ih'
      have hsr : ∑ t ∈ Finset.range (s + 1), piPredOddMod5 P M ((inv2Mod M)^[t] r) ⌊q / (2 ^ t : ℚ)⌋₊ =
          piPredOddMod5 P M r ⌊q⌋₊ +
          ∑ t ∈ Finset.range s, piPredOddMod5 P M ((inv2Mod M)^[t + 1] r) ⌊q / (2 ^ (t + 1) : ℚ)⌋₊ := by
        rw [Finset.sum_range_succ']; simp only [Function.iterate_zero, id_eq, pow_zero, div_one]
        ring
      rw [hsr]; omega

private theorem sum_piPredOddMod5_fiber_collapse (P : ℕ → Prop) (M1 c0 x : ℕ)
    (hM1 : 0 < M1) (hc0 : c0 < M1) :
    ∑ s : Fin 5, piPredOddMod5 P (5 * M1) (c0 + s.val * M1) x =
      ((Finset.Icc 1 x).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ P n)).card := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5))
      (fun s : Fin 5 =>
        (Finset.Icc 1 x).filter (fun n => n % (5 * M1) = c0 + s.val * M1 ∧ n % 2 = 1 ∧ P n)) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have heq : c0 + s₁.val * M1 = c0 + s₂.val * M1 := h1.2.1.symm.trans h2.2.1
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hM1 (Nat.add_left_cancel heq)))
  unfold piPredOddMod5
  rw [← Finset.card_biUnion hdisj]; congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨s, hI, hmod, hodd, hP⟩
    have hm1 : n % M1 = c0 := by
      rw [← Nat.mod_mod_of_dvd n (dvd_mul_left M1 5), hmod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc0]
    exact ⟨hI, hm1, hodd, hP⟩
  · rintro ⟨hI, hm1, hodd, hP⟩
    have hdiv_lt : (n % (5 * M1)) / M1 < 5 := by
      rw [Nat.div_lt_iff_lt_mul hM1, mul_comm]; exact Nat.mod_lt n (by omega)
    refine ⟨⟨(n % (5 * M1)) / M1, hdiv_lt⟩, hI, ?_, hodd, hP⟩
    have hmod2 : (n % (5 * M1)) % M1 = c0 := by
      rw [Nat.mod_mod_of_dvd n (dvd_mul_left M1 5)]; exact hm1
    have hq := Nat.mod_add_div (n % (5 * M1)) M1
    rw [hmod2, mul_comm M1 _] at hq
    exact hq.symm

private theorem piPredMod5_le_sum_odd_fiber {P : ℕ → Prop}
    (hback : ∀ n, 1 ≤ n → P (collatz5 n) → P n)
    {k r : ℕ} (hk : 2 ≤ k) (_hr : r < 5 ^ k) (hr_mod : r % 5 = 3) (y : ℚ) :
    piPredMod P (5 ^ k) r ⌊((5 : ℚ) * y + 1) / 2⌋₊ ≤
      ∑ s : Fin 5, piPredOddMod5 P (5 ^ k) (((2 * r - 1) / 5) % 5 ^ (k - 1) + s.val * 5 ^ (k - 1)) ⌊y⌋₊ := by
  let M1 := 5 ^ (k - 1)
  let c0 := ((2 * r - 1) / 5) % M1
  have hM1_pos : 0 < M1 := Nat.pow_pos (by decide)
  have hM_eq : 5 ^ k = 5 * M1 := by
    calc 5 ^ k = 5 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 5 ^ (k - 1) * 5 := pow_succ 5 (k - 1)
      _ = 5 * M1 := mul_comm _ _
  have hc0_lt : c0 < M1 := Nat.mod_lt _ hM1_pos
  have hdiv_r : 5 ∣ 2 * r - 1 := by omega
  have h5r_sub : 5 * ((2 * r - 1) / 5) = 2 * r - 1 := Nat.mul_div_cancel' hdiv_r
  rw [show ∑ s : Fin 5, piPredOddMod5 P (5 ^ k) (c0 + s.val * M1) ⌊y⌋₊ =
        ((Finset.Icc 1 ⌊y⌋₊).filter (fun n => n % M1 = c0 ∧ n % 2 = 1 ∧ P n)).card by
      rw [hM_eq]; exact sum_piPredOddMod5_fiber_collapse P M1 c0 ⌊y⌋₊ hM1_pos hc0_lt]
  unfold piPredMod
  by_cases hy : 0 ≤ y
  · have hy2 : 0 ≤ ((5 : ℚ) * y + 1) / 2 := by positivity
    refine Finset.card_le_card_of_injOn (fun m => (2 * m - 1) / 5) ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hd : 5 ∣ 5 ^ k := by rw [hM_eq]; exact dvd_mul_right 5 M1
      have hm_mod : m % 5 = 3 := by rw [← Nat.mod_mod_of_dvd m hd, hm.2.1, hr_mod]
      have hm_ge : 3 ≤ m := by have := Nat.mod_le m 5; omega
      let n := (2 * m - 1) / 5
      have h5n : 5 * n = 2 * m - 1 := by dsimp [n]; omega
      have hn_ge1 : 1 ≤ n := by omega
      have hn_odd : n % 2 = 1 := by omega
      have hm_le : (m : ℚ) ≤ ((5 : ℚ) * y + 1) / 2 := (Nat.le_floor_iff hy2).mp hm.1.2
      have hn_le : (n : ℚ) ≤ y := by
        have hq : (5 : ℚ) * (n : ℚ) + 1 = 2 * (m : ℚ) := by exact_mod_cast (show 5 * n + 1 = 2 * m by omega)
        linarith only [hm_le, hq]
      have hn_mod_c0 : n % M1 = c0 := by
        let um := m / 5 ^ k
        have hm_decomp : m = r + 5 * (M1 * um) := by
          have hdm := (Nat.mod_add_div m (5 ^ k)).symm; rw [hm.2.1] at hdm
          calc m = r + 5 ^ k * um := hdm
            _ = r + 5 * (M1 * um) := by rw [hM_eq]; ring
        have h2m_sub : 2 * m - 1 = 5 * ((2 * r - 1) / 5 + 2 * M1 * um) := by
          have hr1 : 1 ≤ 2 * r := by have := Nat.mod_le r 5; omega
          have h2m : 2 * m = 2 * r + 5 * (2 * M1 * um) := by rw [hm_decomp]; ring
          have hsub : 2 * m - 1 = (2 * r - 1) + 5 * (2 * M1 * um) := by omega
          rw [hsub]; nth_rw 1 [← h5r_sub]; rw [← mul_add]
        have hquot : n = (2 * r - 1) / 5 + M1 * (2 * um) := by
          dsimp [n]; rw [h2m_sub, Nat.mul_div_cancel_left _ (by decide : 0 < 5)]; ring
        rw [hquot, Nat.add_mul_mod_self_left]
      have hstep : collatz5 n = m := by
        unfold collatz5 collatzA
        simp only [hn_odd, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
        omega
      exact ⟨⟨hn_ge1, (Nat.le_floor_iff hy).mpr hn_le⟩, hn_mod_c0, hn_odd, hback n hn_ge1 (hstep ▸ hm.2.2)⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      have hd : 5 ∣ 5 ^ k := by rw [hM_eq]; exact dvd_mul_right 5 M1
      have hm1 : m₁ % 5 = 3 := by rw [← Nat.mod_mod_of_dvd m₁ hd, hm₁.2.1, hr_mod]
      have hm2 : m₂ % 5 = 3 := by rw [← Nat.mod_mod_of_dvd m₂ hd, hm₂.2.1, hr_mod]
      dsimp only at heq; omega
  · have hy0 : y < 0 := lt_of_not_ge hy
    have hm_empty : ((Finset.Icc 1 ⌊((5 : ℚ) * y + 1) / 2⌋₊).filter (fun m => m % 5 ^ k = r ∧ P m)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm hcond; simp only [Finset.mem_Icc] at hm
      have hd : 5 ∣ 5 ^ k := by rw [hM_eq]; exact dvd_mul_right 5 M1
      have hm_mod : m % 5 = 3 := by rw [← Nat.mod_mod_of_dvd m hd, hcond.1, hr_mod]
      have hfl_lt : ⌊((5 : ℚ) * y + 1) / 2⌋₊ < 1 := by
        by_cases hneg : ((5 : ℚ) * y + 1) / 2 ≤ 0
        · rw [Nat.floor_of_nonpos hneg]; decide
        · rw [Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))]; linarith
      have := Nat.mod_le m 5; omega
    rw [hm_empty]; exact Nat.zero_le _

private theorem next5_mod_spec (k i : ℕ) (hk : 2 ≤ k) :
    (16 * (5 * i + 3)) % 5 ^ k = 5 * ((16 * i + 9) % 5 ^ (k - 1)) + 3 := by
  let N := 5 ^ (k - 1)
  have hM : 5 ^ k = 5 * N := by
    calc 5 ^ k = 5 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 5 ^ (k - 1) * 5 := pow_succ 5 (k - 1)
      _ = 5 * N := mul_comm _ _
  have hdiv : 16 * i + 9 = (16 * i + 9) % N + N * ((16 * i + 9) / N) := (Nat.mod_add_div _ N).symm
  have h4eq : 16 * (5 * i + 3) = 5 * ((16 * i + 9) % N) + 3 + 5 ^ k * ((16 * i + 9) / N) := by
    have h1 : 16 * (5 * i + 3) = 5 * (16 * i + 9) + 3 := by ring
    rw [h1]; nth_rw 1 [hdiv]; rw [hM]; ring
  have hlt : 5 * ((16 * i + 9) % N) + 3 < 5 ^ k := by
    have hltN : (16 * i + 9) % N < N := Nat.mod_lt (16 * i + 9) (Nat.pow_pos (by decide : 0 < 5))
    rw [hM]; omega
  rw [h4eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem next5_bijective (k : ℕ) (hk : 2 ≤ k) :
    let N := 5 ^ (k - 1)
    ∀ j ∈ Finset.range N, ∃! i ∈ Finset.range N, (16 * i + 9) % N = j := by
  intro N j hj
  rw [Finset.mem_range] at hj
  have hM : 5 ^ k = 5 * N := by
    calc 5 ^ k = 5 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 5 ^ (k - 1) * 5 := pow_succ 5 (k - 1)
      _ = 5 * N := mul_comm _ _
  have hMK_odd : 5 ^ k % 2 = 1 := pow5_odd k
  have hN_odd : N % 2 = 1 := pow5_odd (k - 1)
  have h5j_lt : 5 * j + 3 < 5 ^ k := by rw [hM]; omega
  let x := ((inv2Mod (5 ^ k))^[4]) (5 * j + 3)
  have hpx : (16 * x) % 5 ^ k = 5 * j + 3 := by
    simpa only [show 2 ^ 4 = 16 by decide] using two_pow_inv2_pow5 hMK_odd h5j_lt (t := 4)
  have hx_lt : x < 5 ^ k := inv2_pow_lt5 hMK_odd h5j_lt
  have hx_mod5 : x % 5 = 3 := by
    have hd : 5 ∣ 5 ^ k := by rw [hM]; exact dvd_mul_right 5 N
    have hpx5 : (16 * x) % 5 = (5 * j + 3) % 5 := by rw [← Nat.mod_mod_of_dvd (16 * x) hd, hpx]
    omega
  let i0 := x / 5
  have hi0_lt : i0 < N := by rw [hM] at hx_lt; exact Nat.div_lt_of_lt_mul hx_lt
  have hx_eq : x = 5 * i0 + 3 := by dsimp [i0]; omega
  have hnxt : (16 * i0 + 9) % N = j := by
    have hspec : (16 * (5 * i0 + 3)) % 5 ^ k = 5 * ((16 * i0 + 9) % N) + 3 := next5_mod_spec k i0 hk
    rw [← hx_eq, hpx] at hspec; omega
  refine ⟨i0, ⟨Finset.mem_range.mpr hi0_lt, hnxt⟩, ?_⟩
  intro i₁ ⟨hi₁_mem, hi₁_eq⟩
  rw [Finset.mem_range] at hi₁_mem
  have hi_eq : (16 * i₁ + 9) % N = (16 * i0 + 9) % N := hi₁_eq.trans hnxt.symm
  have hcop : Nat.Coprime 16 N :=
    by simpa only [show 2 ^ 4 = 16 by decide] using
      Nat.Coprime.pow_left 4 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd))
  have h16 : (16 * i₁) % N = (16 * i0) % N := by
    by_cases hle : i₁ ≤ i0
    · have hd : N ∣ 16 * (i0 - i₁) := by
        have hsub : (16 * i0 + 9) - (16 * i₁ + 9) = 16 * (i0 - i₁) := by omega
        rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hi_eq.symm)
      have : i0 - i₁ = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hd) (by omega)
      rw [show i₁ = i0 by omega]
    · have hd : N ∣ 16 * (i₁ - i0) := by
        have hsub : (16 * i₁ + 9) - (16 * i0 + 9) = 16 * (i₁ - i0) := by omega
        rw [← hsub]; exact Nat.dvd_of_mod_eq_zero (by simpa using Nat.sub_mod_eq_zero_of_mod_eq hi_eq)
      have : i₁ - i0 = 0 := Nat.eq_zero_of_dvd_of_lt (hcop.symm.dvd_of_dvd_mul_left hd) (by omega)
      rw [show i₁ = i0 by omega]
  exact mul_mod_eq_cancel5 hcop hi₁_mem hi0_lt h16

private theorem sum_inv2Pow_fiber5_pred (P : ℕ → Prop) (k r0 c0 x t : ℕ) (hk : 2 ≤ k)
    (hr0 : r0 < 5 ^ (k - 2)) (hc0 : c0 < 5 ^ (k - 1))
    (hrel : (2 ^ t * c0) % 5 ^ (k - 1) = (5 * r0 + 3) % 5 ^ (k - 1)) :
    let MK := 5 ^ k; let N := 5 ^ (k - 1); let M := 5 ^ (k - 2)
    ∑ s : Fin 5, piPredOddMod5 P MK (((inv2Mod MK)^[t]) (5 * (r0 + s.val * M) + 3)) x =
      ∑ j : Fin 5, piPredOddMod5 P MK (c0 + j.val * N) x := by
  intro MK N M
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  have hN_eq : N = 5 * M := by
    calc N = 5 ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = 5 ^ (k - 2) * 5 := pow_succ 5 (k - 2)
      _ = 5 * M := mul_comm _ _
  have hMK_eq : MK = 5 * N := by
    calc MK = 5 ^ ((k - 1) + 1) := by dsimp [MK]; congr 1; omega
      _ = 5 ^ (k - 1) * 5 := pow_succ 5 (k - 1)
      _ = 5 * N := mul_comm _ _
  have hMK_odd : MK % 2 = 1 := pow5_odd k
  have hN_odd : N % 2 = 1 := pow5_odd (k - 1)
  have h5r0 : 5 * r0 + 3 < N := by rw [hN_eq]; omega
  rw [hMK_eq, sum_piPredOddMod5_fiber_collapse P N c0 x hN_pos hc0, ← hMK_eq]
  have hlt_fib : ∀ s : Fin 5, 5 * (r0 + s.val * M) + 3 < MK := fun s => by
    have hsN : r0 + s.val * M < N := by
      rw [hN_eq]; calc r0 + s.val * M < M + s.val * M := Nat.add_lt_add_right hr0 _
        _ = (s.val + 1) * M := by ring
        _ ≤ 5 * M := Nat.mul_le_mul_right _ s.isLt
    rw [hMK_eq]; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5))
      (fun s : Fin 5 =>
        (Finset.Icc 1 x).filter (fun n => n % MK = ((inv2Mod MK)^[t]) (5 * (r0 + s.val * M) + 3) ∧ n % 2 = 1 ∧ P n)) := by
    intro s₁ _ s₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    have heq := congrArg (fun z => (2 ^ t * z) % MK) (h1.2.1.symm.trans h2.2.1)
    rw [two_pow_inv2_pow5 hMK_odd (hlt_fib s₁), two_pow_inv2_pow5 hMK_odd (hlt_fib s₂)] at heq
    have hmulM : s₁.val * M = s₂.val * M := by omega
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hM_pos hmulM))
  unfold piPredOddMod5; rw [← Finset.card_biUnion hdisj]; congr 1; ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨s, hI, hmod, hodd, hP⟩
    have h2n : (2 ^ t * n) % MK = 5 * (r0 + s.val * M) + 3 :=
      (two_pow_mod_eq_iff_inv2_pow5 hMK_odd (hlt_fib s)).mpr hmod
    have hd : N ∣ MK := by rw [hMK_eq]; exact dvd_mul_left N 5
    have h2n_N : (2 ^ t * n) % N = 5 * r0 + 3 := by
      rw [← Nat.mod_mod_of_dvd (2 ^ t * n) hd, h2n,
          show 5 * (r0 + s.val * M) + 3 = (5 * r0 + 3) + N * s.val by rw [hN_eq]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h5r0]
    have hcongr : (2 ^ t * (n % N)) % N = (2 ^ t * c0) % N := by
      rw [Nat.mul_mod_mod, h2n_N, hrel, Nat.mod_eq_of_lt h5r0]
    exact ⟨hI, mul_mod_eq_cancel5 (Nat.Coprime.pow_left t (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hN_odd)))
      (Nat.mod_lt n hN_pos) hc0 hcongr, hodd, hP⟩
  · rintro ⟨hI, hn_N, hodd, hP⟩
    have h2n_N : (2 ^ t * n) % N = 5 * r0 + 3 := by
      calc (2 ^ t * n) % N = (2 ^ t * (n % N)) % N := (Nat.mul_mod_mod _ _ _).symm
        _ = (2 ^ t * c0) % N := by rw [hn_N]
        _ = (5 * r0 + 3) % N := hrel
        _ = 5 * r0 + 3 := Nat.mod_eq_of_lt h5r0
    have hd : N ∣ MK := by rw [hMK_eq]; exact dvd_mul_left N 5
    have hdiv : (2 ^ t * n) % MK = 5 * r0 + 3 + N * (((2 ^ t * n) % MK) / N) := by
      have hm := Nat.mod_mod_of_dvd (2 ^ t * n) hd
      have hq := (Nat.mod_add_div ((2 ^ t * n) % MK) N).symm
      rwa [hm, h2n_N] at hq
    have hq_lt : ((2 ^ t * n) % MK) / N < 5 := by
      rw [Nat.div_lt_iff_lt_mul hN_pos, mul_comm, ← hMK_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
    let s : Fin 5 := ⟨((2 ^ t * n) % MK) / N, hq_lt⟩
    refine ⟨s, hI, ?_, hodd, hP⟩
    refine (two_pow_mod_eq_iff_inv2_pow5 hMK_odd (hlt_fib s)).mp ?_
    rw [hdiv]; dsimp [s]; rw [hN_eq]; ring

/-- Helper computing the unique odd-preimage exponent `t ∈ {0, 1, 2, 3}` for `i % 5`. -/
private def fiveXHitShift (i : ℕ) : Option ℕ :=
  match i % 5 with
  | 0 => some 3
  | 1 => some 0
  | 2 => none
  | 3 => some 2
  | _ => some 1

private theorem fiveXHitShift_iff (i t : ℕ) :
    fiveXHitShift i = some t ↔ t < 4 ∧ (2 ^ t * (2 * i + 1)) % 5 = 3 := by
  unfold fiveXHitShift
  have hm : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
  rcases hm with h | h | h | h | h
  · simp only [h, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨by decide, by omega⟩
    · rintro ⟨ht, hmod⟩; have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht4 with rfl | rfl | rfl | rfl <;> omega
  · simp only [h, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨by decide, by omega⟩
    · rintro ⟨ht, hmod⟩; have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht4 with rfl | rfl | rfl | rfl <;> omega
  · simp only [h, reduceCtorEq, false_iff, not_and]
    intro ht; have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht4 with rfl | rfl | rfl | rfl <;> omega
  · simp only [h, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨by decide, by omega⟩
    · rintro ⟨ht, hmod⟩; have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht4 with rfl | rfl | rfl | rfl <;> omega
  · simp only [h, Option.some.injEq]
    constructor
    · rintro rfl; exact ⟨by decide, by omega⟩
    · rintro ⟨ht, hmod⟩; have ht4 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
      rcases ht4 with rfl | rfl | rfl | rfl <;> omega

/-- **Universal Backward-Closed `5x + 1` Weighted Difference Inequality**: holds for ANY
backward-closed predicate `P` under `collatz5` and ANY weight functions `(c, wt)` with
`wt r ≤ c (r + s * 5 ^ (k - 2))`. -/
theorem fiveX_weighted_diff_ineq_pred {P : ℕ → Prop} (k : ℕ)
    (hback : ∀ n, 1 ≤ n → P (collatz5 n) → P n) (hk : 2 ≤ k)
    (c wt : ℕ → ℕ) (hwt : ∀ r < 5 ^ (k - 2), ∀ s < 5, wt r ≤ c (r + s * 5 ^ (k - 2)))
    {q : ℚ} (_hq : 0 ≤ q) :
    let N := 5 ^ (k - 1)
    let M := 5 ^ (k - 2)
    ∑ i ∈ Finset.range N, c ((16 * i + 9) % N) * piPredMod P (5 ^ k) (5 * i + 3) ⌊q / (16 : ℚ)⌋₊ +
    ∑ i ∈ Finset.range N,
      (match i % 5 with
       | 0 => wt ((16 * (i / 5) + 1) % M) * piPredMod P (5 ^ k) (5 * i + 3) ⌊((5 : ℚ) / 16) * q⌋₊
       | 1 => wt ((2 * (i / 5)) % M) * piPredMod P (5 ^ k) (5 * i + 3) ⌊((5 : ℚ) / 2) * q⌋₊
       | 2 => 0
       | 3 => wt ((8 * (i / 5) + 5) % M) * piPredMod P (5 ^ k) (5 * i + 3) ⌊((5 : ℚ) / 8) * q⌋₊
       | _ => wt ((4 * (i / 5) + 3) % M) * piPredMod P (5 ^ k) (5 * i + 3) ⌊((5 : ℚ) / 4) * q⌋₊)
    ≤ ∑ i ∈ Finset.range N, c i * piPredMod P (5 ^ k) (5 * i + 3) ⌊q⌋₊ := by
  intro N M
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have hN_pos : 0 < N := Nat.pow_pos (by decide)
  have hN_eq : N = 5 * M := by
    calc N = 5 ^ ((k - 2) + 1) := by dsimp [N]; congr 1; omega
      _ = 5 ^ (k - 2) * 5 := pow_succ 5 (k - 2)
      _ = 5 * M := mul_comm _ _
  have hMK_eq : 5 ^ k = 5 * N := by
    calc 5 ^ k = 5 ^ ((k - 1) + 1) := by congr 1; omega
      _ = 5 ^ (k - 1) * 5 := pow_succ 5 (k - 1)
      _ = 5 * N := mul_comm _ _
  have hMK_odd : 5 ^ k % 2 = 1 := pow5_odd k
  have hN_odd : N % 2 = 1 := pow5_odd (k - 1)
  have hdouble : ∀ m, 1 ≤ m → P m → P (2 * m) := fun m hm hPm =>
    hback (2 * m) (by omega) (by rw [show collatz5 (2 * m) = m by simp [collatz5, collatzA]]; exact hPm)
  have hrhs_ge :
      (∑ i ∈ Finset.range N, c i * piPredMod P (5 ^ k) ((inv2Mod (5 ^ k))^[4] (5 * i + 3)) ⌊q / (16 : ℚ)⌋₊) +
      ∑ t ∈ Finset.range 4, ∑ j ∈ Finset.range N,
        c j * piPredOddMod5 P (5 ^ k) ((inv2Mod (5 ^ k))^[t] (5 * j + 3)) ⌊q / (2 ^ t : ℚ)⌋₊
      ≤ ∑ i ∈ Finset.range N, c i * piPredMod P (5 ^ k) (5 * i + 3) ⌊q⌋₊ := by
    rw [Finset.sum_comm (s := Finset.range 4), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hlt : 5 * i + 3 < 5 ^ k := by rw [hMK_eq]; omega
    have h1 := Nat.mul_le_mul_left (c i) (piPredMod5_iter_split_ge hdouble hMK_odd hlt 4 q)
    rw [mul_add, Finset.mul_sum] at h1
    simpa only [show (2 ^ 4 : ℚ) = 16 by norm_num] using h1
  have hterm1 :
      ∑ i ∈ Finset.range N, c ((16 * i + 9) % N) * piPredMod P (5 ^ k) (5 * i + 3) ⌊q / (16 : ℚ)⌋₊ =
        ∑ j ∈ Finset.range N, c j * piPredMod P (5 ^ k) ((inv2Mod (5 ^ k))^[4] (5 * j + 3)) ⌊q / (16 : ℚ)⌋₊ := by
    refine Finset.sum_bij (fun i _ => (16 * i + 9) % N) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)
    · intro i₁ hi₁ i₂ hi₂ heq
      rcases next5_bijective k hk ((16 * i₁ + 9) % N) (Finset.mem_range.mpr (Nat.mod_lt _ hN_pos)) with ⟨i0, _, uniq⟩
      exact (uniq i₁ ⟨hi₁, rfl⟩).trans (uniq i₂ ⟨hi₂, heq.symm⟩).symm
    · intro j hj
      rcases next5_bijective k hk j hj with ⟨i0, ⟨hi0, hi0_eq⟩, _⟩
      exact ⟨i0, hi0, hi0_eq⟩
    · intro i hi; rw [Finset.mem_range] at hi
      have hlt_i : 5 * i + 3 < 5 ^ k := by rw [hMK_eq]; omega
      have hnxt_lt : (16 * i + 9) % N < N := Nat.mod_lt _ hN_pos
      have hlt_n : 5 * ((16 * i + 9) % N) + 3 < 5 ^ k := by rw [hMK_eq]; omega
      have hspec : (2 ^ 4 * (5 * i + 3)) % 5 ^ k = 5 * ((16 * i + 9) % N) + 3 := by
        simpa only [show 2 ^ 4 = 16 by decide] using next5_mod_spec k i hk
      have hinv := (two_pow_mod_eq_iff_inv2_pow5 hMK_odd hlt_n (m := 5 * i + 3) (t := 4)).mp hspec
      rw [Nat.mod_eq_of_lt hlt_i] at hinv; rw [← hinv]
  have hodd_rewrite : ∀ i : ℕ,
      (match i % 5 with
       | 0 => wt ((16 * (i / 5) + 1) % M) * piPredMod P (5 ^ k) (5 * i + 3) ⌊((5 : ℚ) / 16) * q⌋₊
       | 1 => wt ((2 * (i / 5)) % M) * piPredMod P (5 ^ k) (5 * i + 3) ⌊((5 : ℚ) / 2) * q⌋₊
       | 2 => 0
       | 3 => wt ((8 * (i / 5) + 5) % M) * piPredMod P (5 ^ k) (5 * i + 3) ⌊((5 : ℚ) / 8) * q⌋₊
       | _ => wt ((4 * (i / 5) + 3) % M) * piPredMod P (5 ^ k) (5 * i + 3) ⌊((5 : ℚ) / 4) * q⌋₊) =
      (match fiveXHitShift i with
       | some t => wt (((2 ^ t * (2 * i + 1) - 3) / 5) % M) *
           piPredMod P (5 ^ k) (5 * i + 3) ⌊((5 : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
       | none => 0) := by
    intro i
    have hm : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
    rcases hm with h | h | h | h | h
    · simp only [fiveXHitShift, h, show (2 ^ (3 + 1) : ℚ) = 16 by norm_num]
      rw [show (2 ^ 3 * (2 * i + 1) - 3) / 5 = 16 * (i / 5) + 1 by omega]
    · simp only [fiveXHitShift, h, show (2 ^ (0 + 1) : ℚ) = 2 by norm_num]
      rw [show (2 ^ 0 * (2 * i + 1) - 3) / 5 = 2 * (i / 5) by omega]
    · simp only [fiveXHitShift, h]
    · simp only [fiveXHitShift, h, show (2 ^ (2 + 1) : ℚ) = 8 by norm_num]
      rw [show (2 ^ 2 * (2 * i + 1) - 3) / 5 = 8 * (i / 5) + 5 by omega]
    · simp only [fiveXHitShift, h, show (2 ^ (1 + 1) : ℚ) = 4 by norm_num]
      rw [show (2 ^ 1 * (2 * i + 1) - 3) / 5 = 4 * (i / 5) + 3 by omega]
  have hregroup : ∀ f : ℕ → ℕ,
      ∑ j ∈ Finset.range N, f j = ∑ r ∈ Finset.range M, ∑ s : Fin 5, f (r + s.val * M) := by
    intro f; rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun (p : Σ _ : ℕ, Fin 5) _ => p.1 + p.2.val * M) ?_ ?_ ?_ ?_).symm
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      refine Finset.mem_range.mpr ?_; rw [hN_eq]
      calc p.1 + p.2.val * M < M + p.2.val * M := Nat.add_lt_add_right hp.1 _
        _ = (p.2.val + 1) * M := by ring
        _ ≤ 5 * M := Nat.mul_le_mul_right _ p.2.isLt
    · intro ⟨r₁, s₁⟩ hp₁ ⟨r₂, s₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have hdiv := congrArg (· / M) heq
      have hmod := congrArg (· % M) heq
      rw [Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hp₁.1, zero_add,
          Nat.add_mul_div_right _ _ hM_pos, Nat.div_eq_of_lt hp₂.1, zero_add] at hdiv
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₁.1,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp₂.1] at hmod
      subst hmod; congr 1; exact Fin.ext hdiv
    · intro j hj; rw [Finset.mem_range] at hj
      have hlt_s : j / M < 5 := by rw [Nat.div_lt_iff_lt_mul hM_pos, ← hN_eq]; exact hj
      refine ⟨⟨j % M, ⟨j / M, hlt_s⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hM_pos), Finset.mem_univ _⟩, ?_⟩
      dsimp only; rw [mul_comm (j / M) M, Nat.mod_add_div]
    · intro _ _; rfl
  let idxMap : (Σ _ : ℕ, ℕ) → ℕ := fun p =>
    let w := ((inv2Mod N)^[p.1]) (5 * p.2 + 3)
    inv2Mod N (if w = 0 then N - 1 else w - 1)
  have hterm2 :
      ∑ i ∈ Finset.range N,
        (match fiveXHitShift i with
         | some t => wt (((2 ^ t * (2 * i + 1) - 3) / 5) % M) *
             piPredMod P (5 ^ k) (5 * i + 3) ⌊((5 : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
         | none => 0)
      ≤ ∑ t ∈ Finset.range 4, ∑ j ∈ Finset.range N,
          c j * piPredOddMod5 P (5 ^ k) ((inv2Mod (5 ^ k))^[t] (5 * j + 3)) ⌊q / (2 ^ t : ℚ)⌋₊ := by
    have hrhs_step :
        ∑ t ∈ Finset.range 4, ∑ j ∈ Finset.range N,
          c j * piPredOddMod5 P (5 ^ k) ((inv2Mod (5 ^ k))^[t] (5 * j + 3)) ⌊q / (2 ^ t : ℚ)⌋₊ =
        ∑ t ∈ Finset.range 4, ∑ r ∈ Finset.range M, ∑ s : Fin 5,
          c (r + s.val * M) * piPredOddMod5 P (5 ^ k) ((inv2Mod (5 ^ k))^[t] (5 * (r + s.val * M) + 3)) ⌊q / (2 ^ t : ℚ)⌋₊ :=
      Finset.sum_congr rfl fun _ _ => hregroup _
    rw [hrhs_step, Finset.sum_sigma']
    have hpt_le : ∀ p ∈ (Finset.range 4).sigma (fun _ => Finset.range M),
        (match fiveXHitShift (idxMap p) with
         | some t => wt (((2 ^ t * (2 * idxMap p + 1) - 3) / 5) % M) *
             piPredMod P (5 ^ k) (5 * idxMap p + 3) ⌊((5 : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
         | none => 0)
        ≤ ∑ s : Fin 5, c (p.2 + s.val * M) *
            piPredOddMod5 P (5 ^ k) ((inv2Mod (5 ^ k))^[p.1] (5 * (p.2 + s.val * M) + 3)) ⌊q / (2 ^ p.1 : ℚ)⌋₊ := by
      rintro ⟨t, r0⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      rcases hp with ⟨ht, hr0⟩
      let w := ((inv2Mod N)^[t]) (5 * r0 + 3)
      have h5r0 : 5 * r0 + 3 < N := by rw [hN_eq]; omega
      have hw_lt : w < N := inv2_pow_lt5 hN_odd h5r0
      have hw_pos : 1 ≤ w := by
        by_contra h0; have hw0 : w = 0 := by omega
        have hp2 := two_pow_inv2_pow5 hN_odd h5r0 (t := t)
        change (2 ^ t * w) % N = 5 * r0 + 3 at hp2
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
      have h2t_rel : (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) % N = 5 * r0 + 3 := by
        calc (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) % N
            = (2 ^ t * ((2 * idxMap ⟨t, r0⟩ + 1) % N)) % N := (Nat.mul_mod_mod _ _ _).symm
          _ = (2 ^ t * w) % N := by rw [hi_21]
          _ = 5 * r0 + 3 := two_pow_inv2_pow5 hN_odd h5r0
      have h2t_5 : (2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)) % 5 = 3 := by
        have hd : 5 ∣ N := by rw [hN_eq]; exact dvd_mul_right 5 M
        rw [← Nat.mod_mod_of_dvd _ hd, h2t_rel]; omega
      have hthit_eq : fiveXHitShift (idxMap ⟨t, r0⟩) = some t :=
        (fiveXHitShift_iff _ _).mpr ⟨ht, h2t_5⟩
      have hdiv_r0 : ((2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1) - 3) / 5) % M = r0 := by
        let X := 2 ^ t * (2 * idxMap ⟨t, r0⟩ + 1)
        have hX_decomp : X = 5 * r0 + 3 + N * (X / N) := by
          have := (Nat.mod_add_div X N).symm; rwa [h2t_rel] at this
        have hsub : X - 3 = 5 * (r0 + M * (X / N)) := by
          have h1 : 5 * r0 + 3 + N * (X / N) = 5 * (r0 + M * (X / N)) + 3 := by rw [hN_eq]; ring
          omega
        rw [hsub, Nat.mul_div_cancel_left _ (by decide : 0 < 5), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr0]
      rw [hthit_eq]; dsimp only; rw [hdiv_r0]
      have hfib_lb :
          wt r0 * ∑ s : Fin 5, piPredOddMod5 P (5 ^ k) ((inv2Mod (5 ^ k))^[t] (5 * (r0 + s.val * M) + 3)) ⌊q / (2 ^ t : ℚ)⌋₊ ≤
          ∑ s : Fin 5, c (r0 + s.val * M) * piPredOddMod5 P (5 ^ k) ((inv2Mod (5 ^ k))^[t] (5 * (r0 + s.val * M) + 3)) ⌊q / (2 ^ t : ℚ)⌋₊ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ (hwt r0 hr0 s.val s.isLt)
      refine le_trans ?_ hfib_lb
      have hfib_eq := sum_inv2Pow_fiber5_pred P k r0 w ⌊q / (2 ^ t : ℚ)⌋₊ t hk hr0 hw_lt
        (by rw [two_pow_inv2_pow5 hN_odd h5r0 (t := t), Nat.mod_eq_of_lt h5r0])
      have hr_lt : 5 * idxMap ⟨t, r0⟩ + 3 < 5 ^ k := by rw [hMK_eq]; omega
      have hc0_eq : ((2 * (5 * idxMap ⟨t, r0⟩ + 3) - 1) / 5) % N = w := by
        have hnum : (2 * (5 * idxMap ⟨t, r0⟩ + 3) - 1) / 5 = 2 * idxMap ⟨t, r0⟩ + 1 := by omega
        rw [hnum, hi_21]
      have hfib_m := piPredMod5_le_sum_odd_fiber hback hk hr_lt (by omega) (q / (2 ^ t : ℚ))
      rw [hfib_eq, ← hc0_eq]
      refine Nat.mul_le_mul_left _ (le_trans ?_ hfib_m)
      refine piPredMod5_mono (Nat.floor_mono ?_)
      have hdiv_eq : (5 : ℚ) / (2 ^ (t + 1) : ℚ) * q = ((5 : ℚ) * (q / (2 ^ t : ℚ))) / 2 := by
        rw [pow_succ']; ring
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    have hinj : Set.InjOn idxMap (↑((Finset.range 4).sigma (fun _ => Finset.range M)) : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨t₁, r₁⟩ hp₁ ⟨t₂, r₂⟩ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
      have h5r1 : 5 * r₁ + 3 < N := by rw [hN_eq]; omega
      have h5r2 : 5 * r₂ + 3 < N := by rw [hN_eq]; omega
      have hw_pos_of : ∀ t r0 (har : 5 * r0 + 3 < N), 1 ≤ ((inv2Mod N)^[t]) (5 * r0 + 3) := by
        intro t r0 har; by_contra h0; have hw0 : ((inv2Mod N)^[t]) (5 * r0 + 3) = 0 := by omega
        have hp := two_pow_inv2_pow5 hN_odd har (t := t)
        rw [hw0, mul_zero, Nat.zero_mod] at hp; omega
      have hhi_21 : ∀ t r0 (har : 5 * r0 + 3 < N),
          (2 * idxMap ⟨t, r0⟩ + 1) % N = ((inv2Mod N)^[t]) (5 * r0 + 3) := by
        intro t r0 har
        have hw_lt := inv2_pow_lt5 hN_odd har (t := t)
        have hw_pos := hw_pos_of t r0 har
        dsimp only [idxMap]; simp only [show ((inv2Mod N)^[t]) (5 * r0 + 3) ≠ 0 by omega, ↓reduceIte]
        have h2 := two_mul_inv2Mod hN_odd (by omega : ((inv2Mod N)^[t]) (5 * r0 + 3) - 1 < N)
        have hadd : (2 * inv2Mod N (((inv2Mod N)^[t]) (5 * r0 + 3) - 1) + 1) % N =
            ((2 * inv2Mod N (((inv2Mod N)^[t]) (5 * r0 + 3) - 1)) % N + 1) % N := by rw [Nat.add_mod]; simp
        rw [hadd, h2, Nat.sub_add_cancel hw_pos, Nat.mod_eq_of_lt hw_lt]
      have hd : 5 ∣ N := by rw [hN_eq]; exact dvd_mul_right 5 M
      have hrel1 : (2 ^ t₁ * (2 * idxMap ⟨t₁, r₁⟩ + 1)) % N = 5 * r₁ + 3 := by
        rw [← Nat.mul_mod_mod, hhi_21 t₁ r₁ h5r1, two_pow_inv2_pow5 hN_odd h5r1]
      have hrel2 : (2 ^ t₂ * (2 * idxMap ⟨t₂, r₂⟩ + 1)) % N = 5 * r₂ + 3 := by
        rw [← Nat.mul_mod_mod, hhi_21 t₂ r₂ h5r2, two_pow_inv2_pow5 hN_odd h5r2]
      have hth1 : fiveXHitShift (idxMap ⟨t₁, r₁⟩) = some t₁ :=
        (fiveXHitShift_iff _ _).mpr ⟨hp₁.1, by rw [← Nat.mod_mod_of_dvd _ hd, hrel1]; omega⟩
      have hth2 : fiveXHitShift (idxMap ⟨t₂, r₂⟩) = some t₂ :=
        (fiveXHitShift_iff _ _).mpr ⟨hp₂.1, by rw [← Nat.mod_mod_of_dvd _ hd, hrel2]; omega⟩
      rw [heq] at hth1
      have ht_eq : t₁ = t₂ := Option.some.inj (hth1.symm.trans hth2)
      subst ht_eq; rw [heq] at hrel1
      have hr_eq : r₁ = r₂ := by omega
      subst hr_eq; rfl
    have hsum_eq_img :
        ∑ i ∈ Finset.range N,
          (match fiveXHitShift i with
           | some t => wt (((2 ^ t * (2 * i + 1) - 3) / 5) % M) *
               piPredMod P (5 ^ k) (5 * i + 3) ⌊((5 : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
           | none => 0) =
        ∑ i ∈ ((Finset.range 4).sigma (fun _ => Finset.range M)).image idxMap,
          (match fiveXHitShift i with
           | some t => wt (((2 ^ t * (2 * i + 1) - 3) / 5) % M) *
               piPredMod P (5 ^ k) (5 * i + 3) ⌊((5 : ℚ) / (2 ^ (t + 1) : ℚ)) * q⌋₊
           | none => 0) := by
      have himg_sub : ((Finset.range 4).sigma (fun _ => Finset.range M)).image idxMap ⊆ Finset.range N := by
        intro i hi; rw [Finset.mem_image] at hi; rcases hi with ⟨⟨t, r0⟩, hp, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        have h5r0 : 5 * r0 + 3 < N := by rw [hN_eq]; omega
        have hw_lt : ((inv2Mod N)^[t]) (5 * r0 + 3) < N := inv2_pow_lt5 hN_odd h5r0
        refine Finset.mem_range.mpr ?_; dsimp only [idxMap]; split_ifs
        · exact inv2Mod_lt hN_odd (by omega)
        · exact inv2Mod_lt hN_odd (by omega)
      symm; refine Finset.sum_subset himg_sub ?_
      intro i hi hnot
      cases hth : fiveXHitShift i with
      | none => rfl
      | some t =>
          exfalso; apply hnot
          have hth_p := (fiveXHitShift_iff i t).mp hth
          let r0 := ((2 ^ t * (2 * i + 1) - 3) / 5) % M
          have hr0_lt : r0 < M := Nat.mod_lt _ hM_pos
          rw [Finset.mem_image]
          refine ⟨⟨t, r0⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hth_p.1, Finset.mem_range.mpr hr0_lt⟩, ?_⟩
          have h5r0 : 5 * r0 + 3 < N := by rw [hN_eq]; omega
          have h2ti_N : (2 ^ t * (2 * i + 1)) % N = 5 * r0 + 3 := by
            let X := 2 ^ t * (2 * i + 1)
            have hX_eq : X = 5 * ((X - 3) / 5) + 3 := by have := hth_p.2; omega
            have hdm : (X - 3) / 5 = r0 + M * (((X - 3) / 5) / M) := (Nat.mod_add_div _ M).symm
            have hX_full : X = (5 * r0 + 3) + N * (((X - 3) / 5) / M) := by
              calc X = 5 * (r0 + M * (((X - 3) / 5) / M)) + 3 := by rw [← hdm]; exact hX_eq
                _ = (5 * r0 + 3) + (5 * M) * (((X - 3) / 5) / M) := by ring
                _ = (5 * r0 + 3) + N * (((X - 3) / 5) / M) := by rw [← hN_eq]
            change X % N = 5 * r0 + 3
            rw [hX_full, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h5r0]
          have hrel_w : (2 * i + 1) % N = ((inv2Mod N)^[t]) (5 * r0 + 3) :=
            (two_pow_mod_eq_iff_inv2_pow5 hN_odd h5r0 (m := 2 * i + 1) (t := t)).mp h2ti_N
          let w := ((inv2Mod N)^[t]) (5 * r0 + 3)
          have hw_lt : w < N := inv2_pow_lt5 hN_odd h5r0
          have hw_pos : 1 ≤ w := by
            by_contra h0; have : w = 0 := by omega
            have hp := two_pow_inv2_pow5 hN_odd h5r0 (t := t)
            change (2 ^ t * w) % N = 5 * r0 + 3 at hp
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

private theorem rat_pow_ge_one_add_mul5 {q : ℚ} (hq : 1 ≤ q) (n : ℕ) :
    1 + (n : ℚ) * (q - 1) ≤ q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ']
      have hq_nn : 0 ≤ q := by linarith
      have hmul := mul_le_mul_of_nonneg_left ih hq_nn
      have hsq : 0 ≤ (n : ℚ) * (q - 1) ^ 2 := by positivity
      push_cast; nlinarith

private theorem exists_tSeed_ge_nat5 {rho : ℚ} (hrho : 1 < rho) (b : ℕ) :
    ∃ t : ℕ, (b : ℚ) ≤ rho ^ t := by
  let t := Nat.ceil ((b : ℚ) / (rho - 1))
  refine ⟨t, ?_⟩
  have h1 : (b : ℚ) / (rho - 1) ≤ (t : ℚ) := Nat.le_ceil _
  have h2 : (b : ℚ) ≤ (t : ℚ) * (rho - 1) := (div_le_iff₀ (by linarith)).mp h1
  have h3 := rat_pow_ge_one_add_mul5 (le_of_lt hrho) t
  linarith

/-- **Function-Based Universal Backward-Closed `5x + 1` Discrete-Mellin Theorem**:
lifts ANY verified weight functions `(c, wt)` for `P5 : KL5Params` to
`∃ C > 0, ∀ X ≥ b, X ^ P5.a ≤ C * (piPred P X) ^ P5.b`. -/
theorem piPred5_pow_lower_bound_of_fn (P5 : KL5Params) (hok : P5.ok = true)
    (c wt : ℕ → ℕ)
    (hwt : ∀ r < 5 ^ (P5.k - 2), ∀ s < 5, wt r ≤ c (r + s * 5 ^ (P5.k - 2)))
    (hc_bd : ∀ i < 5 ^ (P5.k - 1), 1 ≤ c i ∧ c i ≤ P5.cmx)
    (hstep : ∀ i < 5 ^ (P5.k - 1),
      P5.wl * c i + 1 ≤
        P5.w16 * c ((16 * i + 9) % 5 ^ (P5.k - 1)) +
        match i % 5 with
        | 0 => P5.w5_16 * wt ((16 * (i / 5) + 1) % 5 ^ (P5.k - 2))
        | 1 => P5.w5_2 * wt ((2 * (i / 5)) % 5 ^ (P5.k - 2))
        | 2 => 0
        | 3 => P5.w5_8 * wt ((8 * (i / 5) + 5) % 5 ^ (P5.k - 2))
        | _ => P5.w5_4 * wt ((4 * (i / 5) + 3) % 5 ^ (P5.k - 2)))
    {P : ℕ → Prop} (hback : ∀ n, 1 ≤ n → P (collatz5 n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb5 : b % 5 = 3) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ P5.a ≤ C * (piPred P X) ^ P5.b := by
  have hok' := hok
  unfold KL5Params.ok at hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk2, ha_pos⟩, hab⟩, hrhoD_pos⟩, hrho_lt⟩, hmuD_pos⟩, hmu_lt⟩,
    hwl_pos⟩, hcmx_pos⟩, hd16_pos⟩, _hw16_le⟩, hexp⟩, hd16_step⟩, hw16_le⟩,
    hd5_16_step⟩, hw5_16_le⟩, hd5_8_step⟩, hw5_8_le⟩, hd5_4_step⟩, hw5_4_le⟩, hd5_2_step⟩, hw5_2_le⟩
  let rho : ℚ := (P5.rhoN : ℚ) / (P5.rhoD : ℚ)
  let mu : ℚ := (P5.muN : ℚ) / (P5.muD : ℚ)
  let N : ℕ := 5 ^ (P5.k - 1)
  let M : ℕ := 5 ^ (P5.k - 2)
  have hrhoD_q : (0 : ℚ) < P5.rhoD := by exact_mod_cast hrhoD_pos
  have hmuD_q : (0 : ℚ) < P5.muD := by exact_mod_cast hmuD_pos
  have hmuN_q : (0 : ℚ) < P5.muN := by exact_mod_cast (show 0 < P5.muN by omega)
  have hwl_q : (0 : ℚ) < P5.wl := by exact_mod_cast hwl_pos
  have hrho_gt1 : 1 < rho := (one_lt_div hrhoD_q).mpr (by exact_mod_cast hrho_lt)
  have hmu_gt1 : 1 < mu := (one_lt_div hmuD_q).mpr (by exact_mod_cast hmu_lt)
  have hmu_pos : 0 < mu := lt_trans zero_lt_one hmu_gt1
  have hrho_nn : 0 ≤ rho := le_trans zero_le_one (le_of_lt hrho_gt1)
  have hrho_exp_le : rho ^ P5.a ≤ mu ^ P5.b := by
    dsimp [rho, mu]; rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (pow_pos hmuD_q _)]
    exact_mod_cast hexp
  have hstep_d16 : 1 ≤ ((1 : ℚ) / 16) * rho ^ P5.d16 := by
    dsimp [rho]; rw [div_pow, one_div_mul_eq_div, div_div, one_le_div (by positivity), mul_comm]
    exact_mod_cast hd16_step
  have hstep_d5_16 : 1 ≤ ((5 : ℚ) / 16) * rho ^ P5.d5_16 := by
    dsimp [rho]; rw [div_pow, div_mul_div_comm, one_le_div (by positivity)]
    exact_mod_cast hd5_16_step
  have hstep_d5_8 : 1 ≤ ((5 : ℚ) / 8) * rho ^ P5.d5_8 := by
    dsimp [rho]; rw [div_pow, div_mul_div_comm, one_le_div (by positivity)]
    exact_mod_cast hd5_8_step
  have hstep_d5_4 : rho ^ P5.d5_4 ≤ (5 : ℚ) / 4 := by
    dsimp [rho]; rw [div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (by positivity)]
    have hq : (4 : ℚ) * (P5.rhoN : ℚ) ^ P5.d5_4 ≤ 5 * (P5.rhoD : ℚ) ^ P5.d5_4 := by exact_mod_cast hd5_4_step
    linarith only [hq]
  have hstep_d5_2 : rho ^ P5.d5_2 ≤ (5 : ℚ) / 2 := by
    dsimp [rho]; rw [div_pow, div_le_div_iff₀ (pow_pos hrhoD_q _) (by positivity)]
    have hq : (2 : ℚ) * (P5.rhoN : ℚ) ^ P5.d5_2 ≤ 5 * (P5.rhoD : ℚ) ^ P5.d5_2 := by exact_mod_cast hd5_2_step
    linarith only [hq]
  have hw16_q : (P5.w16 : ℚ) / P5.wl ≤ (mu⁻¹) ^ P5.d16 := by
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuN_q _)]
    have : (P5.w16 : ℚ) * P5.muN ^ P5.d16 ≤ P5.wl * P5.muD ^ P5.d16 := by exact_mod_cast hw16_le
    linarith only [this]
  have hw5_16_q : (P5.w5_16 : ℚ) / P5.wl ≤ (mu⁻¹) ^ P5.d5_16 := by
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuN_q _)]
    have : (P5.w5_16 : ℚ) * P5.muN ^ P5.d5_16 ≤ P5.wl * P5.muD ^ P5.d5_16 := by exact_mod_cast hw5_16_le
    linarith only [this]
  have hw5_8_q : (P5.w5_8 : ℚ) / P5.wl ≤ (mu⁻¹) ^ P5.d5_8 := by
    dsimp [mu]; rw [inv_div, div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuN_q _)]
    have : (P5.w5_8 : ℚ) * P5.muN ^ P5.d5_8 ≤ P5.wl * P5.muD ^ P5.d5_8 := by exact_mod_cast hw5_8_le
    linarith only [this]
  have hw5_4_q : (P5.w5_4 : ℚ) / P5.wl ≤ mu ^ P5.d5_4 := by
    dsimp [mu]; rw [div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuD_q _)]
    have : (P5.w5_4 : ℚ) * P5.muD ^ P5.d5_4 ≤ P5.wl * P5.muN ^ P5.d5_4 := by exact_mod_cast hw5_4_le
    linarith only [this]
  have hw5_2_q : (P5.w5_2 : ℚ) / P5.wl ≤ mu ^ P5.d5_2 := by
    dsimp [mu]; rw [div_pow, div_le_div_iff₀ hwl_q (pow_pos hmuD_q _)]
    have : (P5.w5_2 : ℚ) * P5.muD ^ P5.d5_2 ≤ P5.wl * P5.muN ^ P5.d5_2 := by exact_mod_cast hw5_2_le
    linarith only [this]
  let dSum : ℕ := P5.d16 + P5.d5_16 + P5.d5_8
  rcases exists_tSeed_ge_nat5 hrho_gt1 b with ⟨tSeed, hb_le_rho⟩
  let Xcut : ℕ := ⌊rho ^ tSeed⌋₊ + 1
  have hXcut_pos : 1 ≤ Xcut := Nat.succ_le_succ (Nat.zero_le _)
  have hcut_lt : rho ^ tSeed < (Xcut : ℚ) := by dsimp [Xcut]; push_cast; exact Nat.lt_floor_add_one _
  let Cbig : ℕ := P5.rhoN ^ P5.a * (P5.wl * dSum * P5.cmx * P5.muN ^ tSeed) ^ P5.b
  let C : ℕ := max Cbig (Xcut ^ P5.a)
  have hCbig_pos : 0 < Cbig :=
    Nat.mul_pos (Nat.pow_pos (by omega))
      (Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hwl_pos (by omega)) hcmx_pos)
        (Nat.pow_pos (by omega))))
  refine ⟨C, lt_of_lt_of_le hCbig_pos (le_max_left _ _), fun X hX => ?_⟩
  by_cases hX_lt : X < Xcut
  · have hpi1 : 1 ≤ piPred P X := by
      unfold piPred
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hX⟩, hPb⟩⟩
    have hpow1 : 1 ≤ (piPred P X) ^ P5.b := Nat.one_le_pow P5.b _ hpi1
    calc X ^ P5.a ≤ Xcut ^ P5.a := Nat.pow_le_pow_left (le_of_lt hX_lt) P5.a
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (piPred P X) ^ P5.b := Nat.mul_le_mul_left C hpow1
  · have hX_ge : Xcut ≤ X := not_lt.mp hX_lt
    rcases exists_grid_bracket_gen hrho_gt1 hXcut_pos hX_ge hcut_lt with ⟨K_end, htSeed_le, hK_le, hK_lt⟩
    let S : ℕ → ℚ := fun i =>
      ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ t⌋₊ : ℚ)
    have hS_nn : ∀ i, 0 ≤ S i := fun i =>
      Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg (by positivity) t) (Nat.cast_nonneg _)
    have hmono_mod : ∀ i (y₁ y₂ : ℚ), y₁ ≤ y₂ →
        piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊y₁⌋₊ ≤ piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊y₂⌋₊ :=
      fun _ _ _ hle => piPredMod5_mono (Nat.floor_mono hle)
    have hvanish : ∀ i (y : ℚ), y < (3 : ℚ) → piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊y⌋₊ = 0 := by
      intro i y hy
      by_cases hneg : y ≤ 0
      · rw [Nat.floor_of_nonpos hneg]; exact piPredMod5_zero_of_lt (by omega)
      · have hfl : ⌊y⌋₊ < 3 := (Nat.floor_lt (le_of_lt (lt_of_not_ge hneg))).mpr hy
        exact piPredMod5_zero_of_lt (by omega)
    have hstep_sum :
        (∑ i ∈ Finset.range N, (c ((16 * i + 9) % N) : ℚ) *
            ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((1 : ℚ) / 16) * rho ^ t⌋₊ : ℚ)) +
        (∑ i ∈ Finset.range N,
            (match i % 5 with
             | 0 => (wt ((16 * (i / 5) + 1) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 16) * rho ^ t⌋₊ : ℚ)
             | 1 => (wt ((2 * (i / 5)) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 2) * rho ^ t⌋₊ : ℚ)
             | 2 => 0
             | 3 => (wt ((8 * (i / 5) + 5) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 8) * rho ^ t⌋₊ : ℚ)
             | _ => (wt ((4 * (i / 5) + 3) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 4) * rho ^ t⌋₊ : ℚ)))
        ≤ ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
      have hterm_t : ∀ t ∈ Finset.range (K_end + 1),
          (mu⁻¹) ^ t *
            ((∑ i ∈ Finset.range N, (c ((16 * i + 9) % N) : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((1 : ℚ) / 16) * rho ^ t⌋₊ : ℚ)) +
             (∑ i ∈ Finset.range N,
               (match i % 5 with
                | 0 => (wt ((16 * (i / 5) + 1) % M) : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 16) * rho ^ t⌋₊ : ℚ)
                | 1 => (wt ((2 * (i / 5)) % M) : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 2) * rho ^ t⌋₊ : ℚ)
                | 2 => 0
                | 3 => (wt ((8 * (i / 5) + 5) % M) : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 8) * rho ^ t⌋₊ : ℚ)
                | _ => (wt ((4 * (i / 5) + 3) % M) : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 4) * rho ^ t⌋₊ : ℚ))))
          ≤ (mu⁻¹) ^ t * ∑ i ∈ Finset.range N, (c i : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ t⌋₊ : ℚ) := by
        intro t _
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by positivity) t)
        have hnat := fiveX_weighted_diff_ineq_pred P5.k hback hk2 c wt hwt (pow_nonneg hrho_nn t)
        have hq' : ((∑ i ∈ Finset.range N, c ((16 * i + 9) % N) * piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ t / (16 : ℚ)⌋₊ +
            ∑ i ∈ Finset.range N,
              (match i % 5 with
               | 0 => wt ((16 * (i / 5) + 1) % M) * piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 16) * rho ^ t⌋₊
               | 1 => wt ((2 * (i / 5)) % M) * piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 2) * rho ^ t⌋₊
               | 2 => 0
               | 3 => wt ((8 * (i / 5) + 5) % M) * piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 8) * rho ^ t⌋₊
               | _ => wt ((4 * (i / 5) + 3) % M) * piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 4) * rho ^ t⌋₊) : ℕ) : ℚ)
            ≤ ((∑ i ∈ Finset.range N, c i * piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ t⌋₊ : ℕ) : ℚ) := by
          exact_mod_cast hnat
        have hdiv : rho ^ t / (16 : ℚ) = ((1 : ℚ) / 16) * rho ^ t := by ring
        rw [hdiv] at hq'
        have hcast_m : ∀ i,
            ((match i % 5 with
              | 0 => wt ((16 * (i / 5) + 1) % M) * piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 16) * rho ^ t⌋₊
              | 1 => wt ((2 * (i / 5)) % M) * piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 2) * rho ^ t⌋₊
              | 2 => 0
              | 3 => wt ((8 * (i / 5) + 5) % M) * piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 8) * rho ^ t⌋₊
              | _ => wt ((4 * (i / 5) + 3) % M) * piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 4) * rho ^ t⌋₊ : ℕ) : ℚ) =
            (match i % 5 with
              | 0 => (wt ((16 * (i / 5) + 1) % M) : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 16) * rho ^ t⌋₊ : ℚ)
              | 1 => (wt ((2 * (i / 5)) % M) : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 2) * rho ^ t⌋₊ : ℚ)
              | 2 => 0
              | 3 => (wt ((8 * (i / 5) + 5) % M) : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 8) * rho ^ t⌋₊ : ℚ)
              | _ => (wt ((4 * (i / 5) + 3) % M) : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 4) * rho ^ t⌋₊ : ℚ)) := by
          intro i
          have hm : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
          rcases hm with h | h | h | h | h <;> simp [h]
        simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, hcast_m] using hq'
      have hsum_t := Finset.sum_le_sum hterm_t
      have hswap1 : ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (c ((16 * i + 9) % N) : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((1 : ℚ) / 16) * rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c ((16 * i + 9) % N) : ℚ) *
            ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((1 : ℚ) / 16) * rho ^ t⌋₊ : ℚ) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      have hswap2 : ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N,
              (match i % 5 with
               | 0 => (wt ((16 * (i / 5) + 1) % M) : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 16) * rho ^ t⌋₊ : ℚ)
               | 1 => (wt ((2 * (i / 5)) % M) : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 2) * rho ^ t⌋₊ : ℚ)
               | 2 => 0
               | 3 => (wt ((8 * (i / 5) + 5) % M) : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 8) * rho ^ t⌋₊ : ℚ)
               | _ => (wt ((4 * (i / 5) + 3) % M) : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 4) * rho ^ t⌋₊ : ℚ)) =
          ∑ i ∈ Finset.range N,
            (match i % 5 with
             | 0 => (wt ((16 * (i / 5) + 1) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 16) * rho ^ t⌋₊ : ℚ)
             | 1 => (wt ((2 * (i / 5)) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 2) * rho ^ t⌋₊ : ℚ)
             | 2 => 0
             | 3 => (wt ((8 * (i / 5) + 5) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 8) * rho ^ t⌋₊ : ℚ)
             | _ => (wt ((4 * (i / 5) + 3) % M) : ℚ) *
                 ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 4) * rho ^ t⌋₊ : ℚ)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hm : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
        rcases hm with h | h | h | h | h <;> simp only [h]
        · refine Finset.sum_congr rfl fun t _ => by ring
        · refine Finset.sum_congr rfl fun t _ => by ring
        · simp
        · refine Finset.sum_congr rfl fun t _ => by ring
        · refine Finset.sum_congr rfl fun t _ => by ring
      have hswapR : ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t *
            ∑ i ∈ Finset.range N, (c i : ℚ) * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ t⌋₊ : ℚ) =
          ∑ i ∈ Finset.range N, (c i : ℚ) * S i := by
        dsimp only [S]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
      rw [← hswap1, ← hswap2, ← hswapR, ← Finset.sum_add_distrib]
      simpa only [← mul_add] using hsum_t
    have hbd1 : ∀ i ∈ Finset.range N,
        ((P5.w16 : ℚ) / P5.wl * S i - (P5.d16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ)) *
          (c ((16 * i + 9) % N) : ℚ) ≤
        (c ((16 * i + 9) % N) : ℚ) *
          ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((1 : ℚ) / 16) * rho ^ t⌋₊ : ℚ) := by
      intro i _; rw [mul_comm _ (c _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hsh := mellin_backward_shift_ge (fun y => piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊y⌋₊)
        (fun h => hmono_mod i _ _ h) rho mu ((1 : ℚ) / 16) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by positivity) P5.d16 K_end hstep_d16
      have hmul_w : (P5.w16 : ℚ) / P5.wl * S i ≤ (mu⁻¹) ^ P5.d16 * S i := mul_le_mul_of_nonneg_right hw16_q (hS_nn i)
      linarith only [hsh, hmul_w]
    have hbd2 : ∀ i ∈ Finset.range N,
        (match i % 5 with
         | 0 => ((P5.w5_16 : ℚ) / P5.wl * S i - (P5.d5_16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ)) *
             (wt ((16 * (i / 5) + 1) % M) : ℚ)
         | 1 => ((P5.w5_2 : ℚ) / P5.wl * S i) * (wt ((2 * (i / 5)) % M) : ℚ)
         | 2 => 0
         | 3 => ((P5.w5_8 : ℚ) / P5.wl * S i - (P5.d5_8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ)) *
             (wt ((8 * (i / 5) + 5) % M) : ℚ)
         | _ => ((P5.w5_4 : ℚ) / P5.wl * S i) * (wt ((4 * (i / 5) + 3) % M) : ℚ)) ≤
        (match i % 5 with
         | 0 => (wt ((16 * (i / 5) + 1) % M) : ℚ) *
             ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 16) * rho ^ t⌋₊ : ℚ)
         | 1 => (wt ((2 * (i / 5)) % M) : ℚ) *
             ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 2) * rho ^ t⌋₊ : ℚ)
         | 2 => 0
         | 3 => (wt ((8 * (i / 5) + 5) % M) : ℚ) *
             ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 8) * rho ^ t⌋₊ : ℚ)
         | _ => (wt ((4 * (i / 5) + 3) % M) : ℚ) *
             ∑ t ∈ Finset.range (K_end + 1), (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊((5 : ℚ) / 4) * rho ^ t⌋₊ : ℚ)) := by
      intro i _
      have hm : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
      rcases hm with h | h | h | h | h <;> simp only [h]
      · rw [mul_comm _ (wt _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_backward_shift_ge (fun y => piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) rho mu ((5 : ℚ) / 16) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by positivity) P5.d5_16 K_end hstep_d5_16
        have hw := mul_le_mul_of_nonneg_right hw5_16_q (hS_nn i)
        linarith only [hsh, hw]
      · rw [mul_comm _ (wt _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_forward_shift_gen (fun y => piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) (y0 := (3 : ℚ)) (fun h => hvanish i _ h)
          rho mu ((5 : ℚ) / 2) hrho_gt1 hmu_pos P5.d5_2 K_end (lt_of_le_of_lt hstep_d5_2 (by norm_num)) hstep_d5_2
        exact le_trans (mul_le_mul_of_nonneg_right hw5_2_q (hS_nn i)) hsh
      · exact le_rfl
      · rw [mul_comm _ (wt _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_backward_shift_ge (fun y => piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) rho mu ((5 : ℚ) / 8) (le_of_lt hrho_gt1) (le_of_lt hmu_gt1) (by positivity) P5.d5_8 K_end hstep_d5_8
        have hw := mul_le_mul_of_nonneg_right hw5_8_q (hS_nn i)
        linarith only [hsh, hw]
      · rw [mul_comm _ (wt _ : ℚ)]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hsh := mellin_forward_shift_gen (fun y => piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊y⌋₊)
          (fun h => hmono_mod i _ _ h) (y0 := (3 : ℚ)) (fun h => hvanish i _ h)
          rho mu ((5 : ℚ) / 4) hrho_gt1 hmu_pos P5.d5_4 K_end (lt_of_le_of_lt hstep_d5_4 (by norm_num)) hstep_d5_4
        exact le_trans (mul_le_mul_of_nonneg_right hw5_4_q (hS_nn i)) hsh
    have htot := le_trans (add_le_add (Finset.sum_le_sum hbd1) (Finset.sum_le_sum hbd2)) hstep_sum
    have hcoeff_ge : ∀ i ∈ Finset.range N,
        (1 : ℚ) / P5.wl * S i ≤
          (((P5.w16 : ℚ) / P5.wl * c ((16 * i + 9) % N) +
            (match i % 5 with
             | 0 => (P5.w5_16 : ℚ) / P5.wl * wt ((16 * (i / 5) + 1) % M)
             | 1 => (P5.w5_2 : ℚ) / P5.wl * wt ((2 * (i / 5)) % M)
             | 2 => 0
             | 3 => (P5.w5_8 : ℚ) / P5.wl * wt ((8 * (i / 5) + 5) % M)
             | _ => (P5.w5_4 : ℚ) / P5.wl * wt ((4 * (i / 5) + 3) % M))) - c i) * S i := by
      intro i hi; rw [Finset.mem_range] at hi
      refine mul_le_mul_of_nonneg_right ?_ (hS_nn i)
      have hst := hstep i hi
      have hwl_ne : (P5.wl : ℚ) ≠ 0 := ne_of_gt hwl_q
      have hm : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
      rcases hm with h | h | h | h | h <;> simp only [h] at hst ⊢
      · have hq : (P5.wl : ℚ) * c i + 1 ≤ P5.w16 * c ((16 * i + 9) % N) + P5.w5_16 * wt ((16 * (i / 5) + 1) % M) := by exact_mod_cast hst
        have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hwl_q)
        have h1 : ((P5.wl : ℚ) * c i + 1) / P5.wl = (c i : ℚ) + 1 / P5.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
        have h2 : ((P5.w16 : ℚ) * c ((16 * i + 9) % N) + P5.w5_16 * wt ((16 * (i / 5) + 1) % M)) / P5.wl =
            (P5.w16 : ℚ) / P5.wl * c ((16 * i + 9) % N) + (P5.w5_16 : ℚ) / P5.wl * wt ((16 * (i / 5) + 1) % M) := by ring
        linarith only [hdiv, h1, h2]
      · have hq : (P5.wl : ℚ) * c i + 1 ≤ P5.w16 * c ((16 * i + 9) % N) + P5.w5_2 * wt ((2 * (i / 5)) % M) := by exact_mod_cast hst
        have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hwl_q)
        have h1 : ((P5.wl : ℚ) * c i + 1) / P5.wl = (c i : ℚ) + 1 / P5.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
        have h2 : ((P5.w16 : ℚ) * c ((16 * i + 9) % N) + P5.w5_2 * wt ((2 * (i / 5)) % M)) / P5.wl =
            (P5.w16 : ℚ) / P5.wl * c ((16 * i + 9) % N) + (P5.w5_2 : ℚ) / P5.wl * wt ((2 * (i / 5)) % M) := by ring
        linarith only [hdiv, h1, h2]
      · have hq : (P5.wl : ℚ) * c i + 1 ≤ P5.w16 * c ((16 * i + 9) % N) := by exact_mod_cast (by omega : P5.wl * c i + 1 ≤ P5.w16 * c ((16 * i + 9) % N))
        have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hwl_q)
        have h1 : ((P5.wl : ℚ) * c i + 1) / P5.wl = (c i : ℚ) + 1 / P5.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
        have h2 : ((P5.w16 : ℚ) * c ((16 * i + 9) % N)) / P5.wl = (P5.w16 : ℚ) / P5.wl * c ((16 * i + 9) % N) := by ring
        linarith only [hdiv, h1, h2]
      · have hq : (P5.wl : ℚ) * c i + 1 ≤ P5.w16 * c ((16 * i + 9) % N) + P5.w5_8 * wt ((8 * (i / 5) + 5) % M) := by exact_mod_cast hst
        have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hwl_q)
        have h1 : ((P5.wl : ℚ) * c i + 1) / P5.wl = (c i : ℚ) + 1 / P5.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
        have h2 : ((P5.w16 : ℚ) * c ((16 * i + 9) % N) + P5.w5_8 * wt ((8 * (i / 5) + 5) % M)) / P5.wl =
            (P5.w16 : ℚ) / P5.wl * c ((16 * i + 9) % N) + (P5.w5_8 : ℚ) / P5.wl * wt ((8 * (i / 5) + 5) % M) := by ring
        linarith only [hdiv, h1, h2]
      · have hq : (P5.wl : ℚ) * c i + 1 ≤ P5.w16 * c ((16 * i + 9) % N) + P5.w5_4 * wt ((4 * (i / 5) + 3) % M) := by exact_mod_cast hst
        have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hwl_q)
        have h1 : ((P5.wl : ℚ) * c i + 1) / P5.wl = (c i : ℚ) + 1 / P5.wl := by rw [add_div, mul_div_cancel_left₀ _ hwl_ne]
        have h2 : ((P5.w16 : ℚ) * c ((16 * i + 9) % N) + P5.w5_4 * wt ((4 * (i / 5) + 3) % M)) / P5.wl =
            (P5.w16 : ℚ) / P5.wl * c ((16 * i + 9) % N) + (P5.w5_4 : ℚ) / P5.wl * wt ((4 * (i / 5) + 3) % M) := by ring
        linarith only [hdiv, h1, h2]
    have hwt_le_cmx : ∀ r < M, wt r ≤ P5.cmx := fun r hr => by
      have hNM : N = 5 * M := by
        calc N = 5 ^ ((P5.k - 2) + 1) := by dsimp [N]; congr 1; omega
          _ = 5 ^ (P5.k - 2) * 5 := pow_succ 5 (P5.k - 2)
          _ = 5 * M := mul_comm _ _
      have hrN : r < N := by omega
      have hz := hwt r hr 0 (by decide)
      rw [zero_mul, add_zero] at hz
      exact le_trans hz (hc_bd r hrN).2
    have hsum_pi : ∑ i ∈ Finset.range N, piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ ≤ piPred P X := by
      have hdisj_i : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
          (fun i => (Finset.Icc 1 ⌊rho ^ K_end⌋₊).filter (fun n => n % 5 ^ P5.k = 5 * i + 3 ∧ P n)) := by
        intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      have hfl_le : ⌊rho ^ K_end⌋₊ ≤ X := by rw [← Nat.floor_natCast (R := ℚ) X]; exact Nat.floor_mono hK_le
      unfold piPredMod piPred; rw [← Finset.card_biUnion hdisj_i]; apply Finset.card_le_card
      intro n hn; rcases Finset.mem_biUnion.mp hn with ⟨i, _, hni⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hni ⊢
      exact ⟨⟨hni.1.1, le_trans hni.1.2 hfl_le⟩, hni.2.2⟩
    have hsum_pi_q : ∑ i ∈ Finset.range N, (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) ≤ (piPred P X : ℚ) := by
      exact_mod_cast hsum_pi
    have htail_ub :
        (∑ i ∈ Finset.range N, (P5.d16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) *
            (c ((16 * i + 9) % N) : ℚ)) +
        (∑ i ∈ Finset.range N,
            (match i % 5 with
             | 0 => (P5.d5_16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) *
                 (wt ((16 * (i / 5) + 1) % M) : ℚ)
             | 3 => (P5.d5_8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) *
                 (wt ((8 * (i / 5) + 5) % M) : ℚ)
             | _ => 0))
        ≤ (dSum : ℚ) * P5.cmx * (mu⁻¹) ^ K_end * piPred P X := by
      have hcomb_i : ∀ i ∈ Finset.range N,
          ((P5.d16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) *
              (c ((16 * i + 9) % N) : ℚ)) +
          (match i % 5 with
           | 0 => (P5.d5_16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) *
               (wt ((16 * (i / 5) + 1) % M) : ℚ)
           | 3 => (P5.d5_8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) *
               (wt ((8 * (i / 5) + 5) % M) : ℚ)
           | _ => 0)
          ≤ (dSum : ℚ) * P5.cmx * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) := by
        intro i _
        have hc1 : (c ((16 * i + 9) % N) : ℚ) ≤ P5.cmx := by
          exact_mod_cast (hc_bd _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))).2
        have hw1 : ∀ r, (wt (r % M) : ℚ) ≤ P5.cmx := fun r => by
          exact_mod_cast hwt_le_cmx _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        let qx : ℚ := (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ)
        have hnn : 0 ≤ qx := by dsimp [qx]; positivity
        have hdSum_q : (dSum : ℚ) = (P5.d16 : ℚ) + P5.d5_16 + P5.d5_8 := by dsimp [dSum]; push_cast; ring
        have hm : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
        rcases hm with h | h | h | h | h <;> simp only [h]
        · have h1 := mul_le_mul_of_nonneg_left hc1 (mul_nonneg (Nat.cast_nonneg P5.d16) hnn)
          have h2 := mul_le_mul_of_nonneg_left (hw1 (16 * (i / 5) + 1)) (mul_nonneg (Nat.cast_nonneg P5.d5_16) hnn)
          have h3 : (0 : ℚ) ≤ (P5.d5_8 : ℚ) * (qx * P5.cmx) := by positivity
          have hL : (P5.d16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) * (c ((16 * i + 9) % N) : ℚ) +
              (P5.d5_16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) * (wt ((16 * (i / 5) + 1) % M) : ℚ) =
              (P5.d16 : ℚ) * qx * (c ((16 * i + 9) % N) : ℚ) + (P5.d5_16 : ℚ) * qx * (wt ((16 * (i / 5) + 1) % M) : ℚ) := by dsimp [qx]; ring
          have hR : (dSum : ℚ) * P5.cmx * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) =
              (P5.d16 : ℚ) * qx * P5.cmx + (P5.d5_16 : ℚ) * qx * P5.cmx + (P5.d5_8 : ℚ) * (qx * P5.cmx) := by rw [hdSum_q]; dsimp [qx]; ring
          linarith only [h1, h2, h3, hL, hR]
        · have h1 := mul_le_mul_of_nonneg_left hc1 (mul_nonneg (Nat.cast_nonneg P5.d16) hnn)
          have h3 : (0 : ℚ) ≤ ((P5.d5_16 : ℚ) + P5.d5_8) * (qx * P5.cmx) := by positivity
          have hL : (P5.d16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) * (c ((16 * i + 9) % N) : ℚ) + 0 =
              (P5.d16 : ℚ) * qx * (c ((16 * i + 9) % N) : ℚ) := by dsimp [qx]; ring
          have hR : (dSum : ℚ) * P5.cmx * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) =
              (P5.d16 : ℚ) * qx * P5.cmx + ((P5.d5_16 : ℚ) + P5.d5_8) * (qx * P5.cmx) := by rw [hdSum_q]; dsimp [qx]; ring
          linarith only [h1, h3, hL, hR]
        · have h1 := mul_le_mul_of_nonneg_left hc1 (mul_nonneg (Nat.cast_nonneg P5.d16) hnn)
          have h3 : (0 : ℚ) ≤ ((P5.d5_16 : ℚ) + P5.d5_8) * (qx * P5.cmx) := by positivity
          have hL : (P5.d16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) * (c ((16 * i + 9) % N) : ℚ) + 0 =
              (P5.d16 : ℚ) * qx * (c ((16 * i + 9) % N) : ℚ) := by dsimp [qx]; ring
          have hR : (dSum : ℚ) * P5.cmx * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) =
              (P5.d16 : ℚ) * qx * P5.cmx + ((P5.d5_16 : ℚ) + P5.d5_8) * (qx * P5.cmx) := by rw [hdSum_q]; dsimp [qx]; ring
          linarith only [h1, h3, hL, hR]
        · have h1 := mul_le_mul_of_nonneg_left hc1 (mul_nonneg (Nat.cast_nonneg P5.d16) hnn)
          have h2 := mul_le_mul_of_nonneg_left (hw1 (8 * (i / 5) + 5)) (mul_nonneg (Nat.cast_nonneg P5.d5_8) hnn)
          have h3 : (0 : ℚ) ≤ (P5.d5_16 : ℚ) * (qx * P5.cmx) := by positivity
          have hL : (P5.d16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) * (c ((16 * i + 9) % N) : ℚ) +
              (P5.d5_8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) * (wt ((8 * (i / 5) + 5) % M) : ℚ) =
              (P5.d16 : ℚ) * qx * (c ((16 * i + 9) % N) : ℚ) + (P5.d5_8 : ℚ) * qx * (wt ((8 * (i / 5) + 5) % M) : ℚ) := by dsimp [qx]; ring
          have hR : (dSum : ℚ) * P5.cmx * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) =
              (P5.d16 : ℚ) * qx * P5.cmx + (P5.d5_8 : ℚ) * qx * P5.cmx + (P5.d5_16 : ℚ) * (qx * P5.cmx) := by rw [hdSum_q]; dsimp [qx]; ring
          linarith only [h1, h2, h3, hL, hR]
        · have h1 := mul_le_mul_of_nonneg_left hc1 (mul_nonneg (Nat.cast_nonneg P5.d16) hnn)
          have h3 : (0 : ℚ) ≤ ((P5.d5_16 : ℚ) + P5.d5_8) * (qx * P5.cmx) := by positivity
          have hL : (P5.d16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) * (c ((16 * i + 9) % N) : ℚ) + 0 =
              (P5.d16 : ℚ) * qx * (c ((16 * i + 9) % N) : ℚ) := by dsimp [qx]; ring
          have hR : (dSum : ℚ) * P5.cmx * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) =
              (P5.d16 : ℚ) * qx * P5.cmx + ((P5.d5_16 : ℚ) + P5.d5_8) * (qx * P5.cmx) := by rw [hdSum_q]; dsimp [qx]; ring
          linarith only [h1, h3, hL, hR]
      rw [← Finset.sum_add_distrib]
      refine le_trans (Finset.sum_le_sum hcomb_i) ?_
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_pi_q (by positivity)
    have hrearr :
        ∑ i ∈ Finset.range N,
          (((P5.w16 : ℚ) / P5.wl * c ((16 * i + 9) % N) +
            (match i % 5 with
             | 0 => (P5.w5_16 : ℚ) / P5.wl * wt ((16 * (i / 5) + 1) % M)
             | 1 => (P5.w5_2 : ℚ) / P5.wl * wt ((2 * (i / 5)) % M)
             | 2 => 0
             | 3 => (P5.w5_8 : ℚ) / P5.wl * wt ((8 * (i / 5) + 5) % M)
             | _ => (P5.w5_4 : ℚ) / P5.wl * wt ((4 * (i / 5) + 3) % M))) - c i) * S i =
        (∑ i ∈ Finset.range N,
            ((P5.w16 : ℚ) / P5.wl * S i - (P5.d16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ)) *
              (c ((16 * i + 9) % N) : ℚ)) +
        (∑ i ∈ Finset.range N,
            (match i % 5 with
             | 0 => ((P5.w5_16 : ℚ) / P5.wl * S i - (P5.d5_16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ)) *
                 (wt ((16 * (i / 5) + 1) % M) : ℚ)
             | 1 => ((P5.w5_2 : ℚ) / P5.wl * S i) * (wt ((2 * (i / 5)) % M) : ℚ)
             | 2 => 0
             | 3 => ((P5.w5_8 : ℚ) / P5.wl * S i - (P5.d5_8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ)) *
                 (wt ((8 * (i / 5) + 5) % M) : ℚ)
             | _ => ((P5.w5_4 : ℚ) / P5.wl * S i) * (wt ((4 * (i / 5) + 3) % M) : ℚ))) -
        (∑ i ∈ Finset.range N, (c i : ℚ) * S i) +
        ((∑ i ∈ Finset.range N, (P5.d16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) *
              (c ((16 * i + 9) % N) : ℚ)) +
         (∑ i ∈ Finset.range N,
            (match i % 5 with
             | 0 => (P5.d5_16 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) *
                 (wt ((16 * (i / 5) + 1) % M) : ℚ)
             | 3 => (P5.d5_8 : ℚ) * (mu⁻¹) ^ K_end * (piPredMod P (5 ^ P5.k) (5 * i + 3) ⌊rho ^ K_end⌋₊ : ℚ) *
                 (wt ((8 * (i / 5) + 5) % M) : ℚ)
             | _ => 0))) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hm : i % 5 = 0 ∨ i % 5 = 1 ∨ i % 5 = 2 ∨ i % 5 = 3 ∨ i % 5 = 4 := by omega
      rcases hm with h | h | h | h | h <;> simp only [h] <;> ring
    have hcomb_S :
        ∑ i ∈ Finset.range N, (1 : ℚ) / P5.wl * S i ≤ (dSum : ℚ) * P5.cmx * (mu⁻¹) ^ K_end * piPred P X := by
      have h1 := Finset.sum_le_sum hcoeff_ge
      rw [hrearr] at h1; linarith only [h1, htail_ub, htot]
    have hMK_eq : 5 ^ P5.k = 5 * N := by
      calc 5 ^ P5.k = 5 ^ ((P5.k - 1) + 1) := by congr 1; omega
        _ = 5 ^ (P5.k - 1) * 5 := pow_succ 5 (P5.k - 1)
        _ = 5 * N := mul_comm _ _
    let i0 : ℕ := (b % 5 ^ P5.k) / 5
    have hi0_lt : i0 < N := by
      have hlt : b % 5 ^ P5.k < 5 ^ P5.k := Nat.mod_lt b (Nat.pow_pos (by decide))
      dsimp [i0]; rw [hMK_eq] at hlt; omega
    have hb_mod_eq : b % 5 ^ P5.k = 5 * i0 + 3 := by
      have hd : 5 ∣ 5 ^ P5.k := by rw [hMK_eq]; exact dvd_mul_right 5 N
      have hma : (b % 5 ^ P5.k) % 5 = 3 := by rw [Nat.mod_mod_of_dvd b hd]; exact hb5
      dsimp [i0]; omega
    have hSi0_lb : (mu⁻¹) ^ tSeed ≤ S i0 := by
      have hts_mem : tSeed ∈ Finset.range (K_end + 1) := Finset.mem_range.mpr (by omega)
      have hterm_le : (mu⁻¹) ^ tSeed * (piPredMod P (5 ^ P5.k) (5 * i0 + 3) ⌊rho ^ tSeed⌋₊ : ℚ) ≤ S i0 :=
        Finset.single_le_sum (f := fun t => (mu⁻¹) ^ t * (piPredMod P (5 ^ P5.k) (5 * i0 + 3) ⌊rho ^ t⌋₊ : ℚ))
          (fun _ _ => mul_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)) hts_mem
      have hpi_seed : 1 ≤ piPredMod P (5 ^ P5.k) (5 * i0 + 3) ⌊rho ^ tSeed⌋₊ := by
        unfold piPredMod
        have hb_le_fl : b ≤ ⌊rho ^ tSeed⌋₊ := (Nat.le_floor_iff (pow_nonneg hrho_nn tSeed)).mpr hb_le_rho
        exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, hb_le_fl⟩, hb_mod_eq, hPb⟩⟩
      have hpi_q : (1 : ℚ) ≤ (piPredMod P (5 ^ P5.k) (5 * i0 + 3) ⌊rho ^ tSeed⌋₊ : ℚ) := by exact_mod_cast hpi_seed
      calc (mu⁻¹) ^ tSeed = (mu⁻¹) ^ tSeed * 1 := (mul_one _).symm
        _ ≤ (mu⁻¹) ^ tSeed * (piPredMod P (5 ^ P5.k) (5 * i0 + 3) ⌊rho ^ tSeed⌋₊ : ℚ) :=
            mul_le_mul_of_nonneg_left hpi_q (pow_nonneg (by positivity) tSeed)
        _ ≤ S i0 := hterm_le
    have hS_sum_lb : (1 : ℚ) / P5.wl * (mu⁻¹) ^ tSeed ≤ ∑ i ∈ Finset.range N, (1 : ℚ) / P5.wl * S i := by
      have hstep1 := mul_le_mul_of_nonneg_left hSi0_lb (by positivity : (0 : ℚ) ≤ (1 : ℚ) / P5.wl)
      have hstep2 := Finset.single_le_sum (f := fun i => (1 : ℚ) / P5.wl * S i)
        (fun i _ => mul_nonneg (by positivity) (hS_nn i)) (Finset.mem_range.mpr hi0_lt)
      exact le_trans hstep1 hstep2
    have hmain := mellin_finish_nat_pow_gen (piPred P) hrhoD_pos hmuD_pos hmu_pos hrho_nn hwl_pos
      rfl rfl hrho_exp_le hK_lt (le_trans hS_sum_lb hcomb_S)
    exact le_trans hmain (Nat.mul_le_mul_right _ (le_max_left Cbig (Xcut ^ P5.a)))

/-- **Universal Backward-Closed `KLMinTree5` Theorem (pure `ℕ`)**: connects a verified
`(t0, t1, t3, t4)` eliminated `KLMinTree5` certificate directly to ANY backward-closed `P`. -/
theorem piPred5_pow_lower_bound_of_minTree5_elim (P5 : KL5Params) (t0 t1 t3 t4 : KLMinTree5)
    (hok : P5.ok = true)
    (ht0 : t0.treeOk P5.cmx (P5.k - 2) = true) (ht1 : t1.treeOk P5.cmx (P5.k - 2) = true)
    (ht3 : t3.treeOk P5.cmx (P5.k - 2) = true) (ht4 : t4.treeOk P5.cmx (P5.k - 2) = true)
    (hmin1 : P5.wl + 1 ≤ P5.w16 * t1.minVal)
    (hc0 : klMin5CheckSub0 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_16 0 0 1 t0 = true)
    (hc1 : klMin5CheckSub1 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_2 0 0 1 t1 = true)
    (hc3 : klMin5CheckSub3 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_8 0 0 1 t3 = true)
    (hc4 : klMin5CheckSub4 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_4 0 0 1 t4 = true)
    {P : ℕ → Prop} (hback : ∀ n, 1 ≤ n → P (collatz5 n) → P n)
    {b : ℕ} (hb1 : 1 ≤ b) (hb5 : b % 5 = 3) (hPb : P b) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, b ≤ X → X ^ P5.a ≤ C * (piPred P X) ^ P5.b := by
  have hok' := hok
  unfold KL5Params.ok at hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
  rcases hok' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hk2, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hwl_pos⟩, _⟩, _⟩, hw16_le⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  let dMax := P5.k - 2
  have hk1 : P5.k - 1 = dMax + 1 := by dsimp [dMax]; omega
  let c := klMin5Weight t0 t1 t3 t4 P5.wl P5.w16
  let wt := klMin5LookupElim t0 t1 t3 t4 P5.wl P5.w16 dMax
  have hwt : ∀ r < 5 ^ dMax, ∀ s < 5, wt r ≤ c (r + s * 5 ^ dMax) := by
    intro r hr s _
    have hmod : r % 5 ^ dMax = (r + s * 5 ^ dMax) % 5 ^ dMax := by
      rw [Nat.add_mul_mod_self_right]
    dsimp only [wt, c]
    rw [klMin5LookupElim_of_mod_eq t0 t1 t3 t4 P5.wl P5.w16 hmod]
    exact klMin5LookupElim_le_weight ht0 ht1 ht3 ht4 P5.wl P5.w16 dMax (r + s * 5 ^ dMax)
  have hc_bd : ∀ i < 5 ^ (P5.k - 1), 1 ≤ c i ∧ c i ≤ P5.cmx := fun i _ =>
    klMin5Weight_bounds ht0 ht1 ht3 ht4 hwl_pos hw16_le hmin1 i
  have hstep : ∀ i < 5 ^ (P5.k - 1),
      P5.wl * c i + 1 ≤
        P5.w16 * c ((16 * i + 9) % 5 ^ (P5.k - 1)) +
        match i % 5 with
        | 0 => P5.w5_16 * wt ((16 * (i / 5) + 1) % 5 ^ (P5.k - 2))
        | 1 => P5.w5_2 * wt ((2 * (i / 5)) % 5 ^ (P5.k - 2))
        | 2 => 0
        | 3 => P5.w5_8 * wt ((8 * (i / 5) + 5) % 5 ^ (P5.k - 2))
        | _ => P5.w5_4 * wt ((4 * (i / 5) + 3) % 5 ^ (P5.k - 2)) := by
    intro i hi
    have hi' : i < 5 ^ (dMax + 1) := by rwa [← hk1]
    have hs := klMin5Weight_step_ineq ht0 ht1 ht3 ht4 hmin1 hc0 hc1 hc3 hc4 i hi'
    have hpow_eq : 5 ^ (P5.k - 2 + 1) = 5 ^ (P5.k - 1) := by congr 1; omega
    simpa only [c, wt, dMax, hpow_eq] using hs
  exact piPred5_pow_lower_bound_of_fn P5 hok c wt hwt hc_bd hstep hback hb1 hb5 hPb

private theorem piOne5_eq_piPred (x : ℕ) : piOne5 x = piPred (ReachesA 5 1) x := by
  unfold piOne5 piOneA piPred; congr 1

/-- Unconditional `ℕ` power-law lower bound on `piOne5` for all `X ≥ 1` from a verified `KLMinTree5`. -/
theorem piOne5_pow_lower_bound_of_minTree5_elim (P5 : KL5Params) (t0 t1 t3 t4 : KLMinTree5)
    (hok : P5.ok = true)
    (ht0 : t0.treeOk P5.cmx (P5.k - 2) = true) (ht1 : t1.treeOk P5.cmx (P5.k - 2) = true)
    (ht3 : t3.treeOk P5.cmx (P5.k - 2) = true) (ht4 : t4.treeOk P5.cmx (P5.k - 2) = true)
    (hmin1 : P5.wl + 1 ≤ P5.w16 * t1.minVal)
    (hc0 : klMin5CheckSub0 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_16 0 0 1 t0 = true)
    (hc1 : klMin5CheckSub1 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_2 0 0 1 t1 = true)
    (hc3 : klMin5CheckSub3 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_8 0 0 1 t3 = true)
    (hc4 : klMin5CheckSub4 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_4 0 0 1 t4 = true) :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ P5.a ≤ C * (piOne5 X) ^ P5.b := by
  have hback : ∀ n, 1 ≤ n → ReachesA 5 1 (collatz5 n) → ReachesA 5 1 n := by
    intro n _ ⟨j, hj⟩; exact ⟨j + 1, by simpa [collatz5, Function.iterate_succ_apply] using hj⟩
  have h3 : ReachesA 5 1 3 := ⟨4, rfl⟩
  rcases piPred5_pow_lower_bound_of_minTree5_elim P5 t0 t1 t3 t4 hok ht0 ht1 ht3 ht4 hmin1
      hc0 hc1 hc3 hc4 hback (b := 3) (by decide) (by decide) h3 with ⟨C0, hC0, h⟩
  refine ⟨max C0 (2 ^ P5.a), lt_of_lt_of_le hC0 (le_max_left _ _), fun X hX => ?_⟩
  rw [piOne5_eq_piPred]
  by_cases hX3 : 3 ≤ X
  · exact le_trans (h X hX3) (Nat.mul_le_mul_right _ (le_max_left _ _))
  · have hpi1 : 1 ≤ piPred (ReachesA 5 1) X := by
      unfold piPred
      exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX⟩, ⟨0, rfl⟩⟩⟩
    have hpow1 : 1 ≤ (piPred (ReachesA 5 1) X) ^ P5.b := Nat.one_le_pow P5.b _ hpi1
    calc X ^ P5.a ≤ 2 ^ P5.a := Nat.pow_le_pow_left (by omega) P5.a
      _ ≤ max C0 (2 ^ P5.a) := le_max_right _ _
      _ = max C0 (2 ^ P5.a) * 1 := (mul_one _).symm
      _ ≤ max C0 (2 ^ P5.a) * (piPred (ReachesA 5 1) X) ^ P5.b := Nat.mul_le_mul_left _ hpow1

/-- Unconditional `ℝ` `rpow` lower bound on `piOne5` for all `X ≥ 1` from a verified `KLMinTree5`. -/
theorem piOne5_rpow_lower_bound_of_minTree5_elim (P5 : KL5Params) (t0 t1 t3 t4 : KLMinTree5)
    (hok : P5.ok = true)
    (ht0 : t0.treeOk P5.cmx (P5.k - 2) = true) (ht1 : t1.treeOk P5.cmx (P5.k - 2) = true)
    (ht3 : t3.treeOk P5.cmx (P5.k - 2) = true) (ht4 : t4.treeOk P5.cmx (P5.k - 2) = true)
    (hmin1 : P5.wl + 1 ≤ P5.w16 * t1.minVal)
    (hc0 : klMin5CheckSub0 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_16 0 0 1 t0 = true)
    (hc1 : klMin5CheckSub1 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_2 0 0 1 t1 = true)
    (hc3 : klMin5CheckSub3 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_8 0 0 1 t3 = true)
    (hc4 : klMin5CheckSub4 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_4 0 0 1 t4 = true) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((P5.a : ℝ) / (P5.b : ℝ)) ≤ (piOne5 X : ℝ) := by
  have hb_pos : 0 < P5.b := by
    have hok' := hok; unfold KL5Params.ok at hok'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'; omega
  rcases piOne5_pow_lower_bound_of_minTree5_elim P5 t0 t1 t3 t4 hok ht0 ht1 ht3 ht4 hmin1
      hc0 hc1 hc3 hc4 with ⟨C, hC, h⟩
  exact rpow_lower_bound_of_nat_pow_le_gen piOne5 hb_pos hC h

/-- Universal `5 ∤ a` backward-tree lower bound `c · X^{a/b}` from a verified `KLMinTree5`. -/
theorem backwardTree5_rpow_lower_bound_of_minTree5_elim (P5 : KL5Params) (t0 t1 t3 t4 : KLMinTree5)
    (hok : P5.ok = true)
    (ht0 : t0.treeOk P5.cmx (P5.k - 2) = true) (ht1 : t1.treeOk P5.cmx (P5.k - 2) = true)
    (ht3 : t3.treeOk P5.cmx (P5.k - 2) = true) (ht4 : t4.treeOk P5.cmx (P5.k - 2) = true)
    (hmin1 : P5.wl + 1 ≤ P5.w16 * t1.minVal)
    (hc0 : klMin5CheckSub0 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_16 0 0 1 t0 = true)
    (hc1 : klMin5CheckSub1 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_2 0 0 1 t1 = true)
    (hc3 : klMin5CheckSub3 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_8 0 0 1 t3 = true)
    (hc4 : klMin5CheckSub4 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_4 0 0 1 t4 = true)
    {a : ℕ} (ha : 1 ≤ a) (ha5 : a % 5 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 8 * a ≤ X →
      c * (X : ℝ) ^ ((P5.a : ℝ) / (P5.b : ℝ)) ≤ (piBasinA 5 a X : ℝ) := by
  have hb_pos : 0 < P5.b := by
    have hok' := hok; unfold KL5Params.ok at hok'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'; omega
  have hback : ∀ n, 1 ≤ n → ReachesA 5 a (collatz5 n) → ReachesA 5 a n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by simpa [collatz5, Function.iterate_succ_apply] using hk⟩
  have hpow2 : ∀ t : ℕ, ReachesA 5 a (2 ^ t * a) := by
    intro t; induction t with
    | zero => exact ⟨0, by simp⟩
    | succ t ih =>
        refine hback (2 ^ (t + 1) * a) (by have := Nat.one_le_pow (t + 1) 2 (by decide); nlinarith) ?_
        have heq : collatz5 (2 ^ (t + 1) * a) = 2 ^ t * a := by
          unfold collatz5 collatzA; rw [pow_succ', mul_assoc]; simp
        rw [heq]; exact ih
  have hex_b : ∃ b : ℕ, 1 ≤ b ∧ b ≤ 8 * a ∧ b % 5 = 3 ∧ ReachesA 5 a b := by
    have hm : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases hm with h | h | h | h
    · exact ⟨8 * a, by omega, le_rfl, by omega, by simpa using hpow2 3⟩
    · exact ⟨4 * a, by omega, by omega, by omega, by simpa using hpow2 2⟩
    · exact ⟨a, ha, by omega, h, ⟨0, rfl⟩⟩
    · exact ⟨2 * a, by omega, by omega, by omega, by simpa using hpow2 1⟩
  rcases hex_b with ⟨b, hb1, hb_le, hb5, hrb⟩
  rcases piPred5_pow_lower_bound_of_minTree5_elim P5 t0 t1 t3 t4 hok ht0 ht1 ht3 ht4 hmin1
      hc0 hc1 hc3 hc4 hback hb1 hb5 hrb with ⟨C, hC, h⟩
  exact rpow_lower_bound_of_nat_pow_le_gen (piBasinA 5 a) hb_pos hC (fun X hX => h X (le_trans hb_le hX))

private theorem exists_odd_of_collatz5_inv {P : ℕ → Prop}
    (hinv : ∀ k n, P ((collatz5^[k]) n) ↔ P n) :
    ∀ n : ℕ, 0 < n → P n → ∃ u : ℕ, 0 < u ∧ u % 2 = 1 ∧ P u := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn hP
      by_cases he : n % 2 = 0
      · have hstep : (collatz5^[1]) n = n / 2 := by simp [collatz5, collatzA, he]
        exact ih (n / 2) (by omega) (by omega) (by rw [← hstep]; exact (hinv 1 n).mpr hP)
      · exact ⟨n, hn, by omega, hP⟩

/-- Master `5x + 1` fractal zero-one power-law dichotomy from any verified `KLMinTree5`. -/
theorem orbit_invariant5_zero_one_of_minTree5_elim (P5 : KL5Params) (t0 t1 t3 t4 : KLMinTree5)
    (hok : P5.ok = true)
    (ht0 : t0.treeOk P5.cmx (P5.k - 2) = true) (ht1 : t1.treeOk P5.cmx (P5.k - 2) = true)
    (ht3 : t3.treeOk P5.cmx (P5.k - 2) = true) (ht4 : t4.treeOk P5.cmx (P5.k - 2) = true)
    (hmin1 : P5.wl + 1 ≤ P5.w16 * t1.minVal)
    (hc0 : klMin5CheckSub0 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_16 0 0 1 t0 = true)
    (hc1 : klMin5CheckSub1 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_2 0 0 1 t1 = true)
    (hc3 : klMin5CheckSub3 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_8 0 0 1 t3 = true)
    (hc4 : klMin5CheckSub4 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_4 0 0 1 t4 = true)
    {P : ℕ → Prop} (hinv : ∀ k n, P ((collatz5^[k]) n) ↔ P n)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ P n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((P5.a : ℝ) / (P5.b : ℝ)) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := by
  have hb_pos : 0 < P5.b := by
    have hok' := hok; unfold KL5Params.ok at hok'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'; omega
  rcases hex with ⟨n₀, hn₀, hPn₀⟩
  rcases exists_odd_of_collatz5_inv hinv n₀ hn₀ hPn₀ with ⟨u, hu_pos, hu_odd, hPu⟩
  let b : ℕ := (5 * u + 1) / 2
  have hb_step : (collatz5^[1]) u = b := by simp [collatz5, collatzA, hu_odd, b]
  have hPb : P b := hb_step ▸ (hinv 1 u).mpr hPu
  have hback : ∀ n, 1 ≤ n → P (collatz5 n) → P n := fun n _ h => (hinv 1 n).mp (by simpa using h)
  rcases piPred5_pow_lower_bound_of_minTree5_elim P5 t0 t1 t3 t4 hok ht0 ht1 ht3 ht4 hmin1
      hc0 hc1 hc3 hc4 hback (b := b) (by dsimp [b]; omega) (by dsimp [b]; omega) hPb with ⟨C, hC, h⟩
  rcases rpow_lower_bound_of_nat_pow_le_gen (piPred P) hb_pos hC h with ⟨c, hc, hlb⟩
  refine ⟨c, hc, b, fun X hX => ?_⟩
  have hcard : piPred P X = ((Finset.Icc 1 X).filter P).card := by unfold piPred; congr 1
  rw [← hcard]; exact hlb X hX

/-- `5x + 1` divergent-orbit zero-one dichotomy from any verified `KLMinTree5`. -/
theorem divergentOrbit5_zero_one_of_minTree5_elim (P5 : KL5Params) (t0 t1 t3 t4 : KLMinTree5)
    (hok : P5.ok = true)
    (ht0 : t0.treeOk P5.cmx (P5.k - 2) = true) (ht1 : t1.treeOk P5.cmx (P5.k - 2) = true)
    (ht3 : t3.treeOk P5.cmx (P5.k - 2) = true) (ht4 : t4.treeOk P5.cmx (P5.k - 2) = true)
    (hmin1 : P5.wl + 1 ≤ P5.w16 * t1.minVal)
    (hc0 : klMin5CheckSub0 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_16 0 0 1 t0 = true)
    (hc1 : klMin5CheckSub1 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_2 0 0 1 t1 = true)
    (hc3 : klMin5CheckSub3 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_8 0 0 1 t3 = true)
    (hc4 : klMin5CheckSub4 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_4 0 0 1 t4 = true)
    (hex : ∃ n₀ : ℕ, 0 < n₀ ∧ DivergentOrbit5 n₀) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((P5.a : ℝ) / (P5.b : ℝ)) ≤ (((Finset.Icc 1 X).filter DivergentOrbit5).card : ℝ) := by
  have hinv : ∀ k n, DivergentOrbit5 ((collatz5^[k]) n) ↔ DivergentOrbit5 n := by
    intro k n; unfold DivergentOrbit5 DivergentOrbitA
    have heq : (collatz5^[k]) n = ((collatzA 5)^[k]) n := rfl
    rw [heq]; constructor
    · intro h B; rcases h B with ⟨K, hK⟩
      refine ⟨K + k, fun m hm => ?_⟩
      have hs : m = (m - k) + k := by omega
      rw [hs, Function.iterate_add_apply]; exact hK (m - k) (by omega)
    · intro h B; rcases h B with ⟨K, hK⟩
      refine ⟨K, fun m hm => ?_⟩
      rw [← Function.iterate_add_apply]; exact hK (m + k) (by omega)
  exact orbit_invariant5_zero_one_of_minTree5_elim P5 t0 t1 t3 t4 hok ht0 ht1 ht3 ht4 hmin1
    hc0 hc1 hc3 hc4 hinv hex

/-- Unconditional `¬ ReachesOne5` lower bound (realized by `13`) from any verified `KLMinTree5`. -/
theorem not_reachesOne5_rpow_lower_bound_of_minTree5_elim (P5 : KL5Params) (t0 t1 t3 t4 : KLMinTree5)
    (hok : P5.ok = true)
    (ht0 : t0.treeOk P5.cmx (P5.k - 2) = true) (ht1 : t1.treeOk P5.cmx (P5.k - 2) = true)
    (ht3 : t3.treeOk P5.cmx (P5.k - 2) = true) (ht4 : t4.treeOk P5.cmx (P5.k - 2) = true)
    (hmin1 : P5.wl + 1 ≤ P5.w16 * t1.minVal)
    (hc0 : klMin5CheckSub0 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_16 0 0 1 t0 = true)
    (hc1 : klMin5CheckSub1 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_2 0 0 1 t1 = true)
    (hc3 : klMin5CheckSub3 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_8 0 0 1 t3 = true)
    (hc4 : klMin5CheckSub4 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_4 0 0 1 t4 = true) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((P5.a : ℝ) / (P5.b : ℝ)) ≤
        (((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne5 n)).card : ℝ) := by
  have hcyc1 : ReachesA 5 1 (collatzA 5 1) := ⟨4, rfl⟩
  have hstep_iff : ∀ m, ReachesA 5 1 (collatz5 m) ↔ ReachesA 5 1 m := by
    intro m; constructor
    · rintro ⟨j, hj⟩; exact ⟨j + 1, by simpa [collatz5, Function.iterate_succ_apply] using hj⟩
    · rintro ⟨j, hj⟩
      cases j with
      | zero => simp only [Function.iterate_zero, id_eq] at hj; subst hj; exact hcyc1
      | succ j => exact ⟨j, by simpa [collatz5, Function.iterate_succ_apply] using hj⟩
  have hinv_r : ∀ k n, ReachesOne5 ((collatz5^[k]) n) ↔ ReachesOne5 n := by
    intro k; induction k with
    | zero => intro n; simp
    | succ k ih => intro n; rw [Function.iterate_succ_apply]; exact (ih (collatz5 n)).trans (hstep_iff n)
  have hinv : ∀ k n, (¬ ReachesOne5 ((collatz5^[k]) n)) ↔ ¬ ReachesOne5 n := fun k n =>
    not_congr (hinv_r k n)
  have h13 : ¬ ReachesOne5 13 := fun h => (reaches5_disjoint_1_13_17 13).1 ⟨h, ⟨0, rfl⟩⟩
  rcases orbit_invariant5_zero_one_of_minTree5_elim P5 t0 t1 t3 t4 hok ht0 ht1 ht3 ht4 hmin1
      hc0 hc1 hc3 hc4 (P := fun n => ¬ ReachesOne5 n) hinv ⟨13, by decide, h13⟩ with ⟨c, hc, X₀, h⟩
  refine ⟨c, hc, X₀, fun X hX => ?_⟩
  have hcard : @Finset.card ℕ (@Finset.filter ℕ (fun n => ¬ ReachesOne5 n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) =
      ((Finset.Icc 1 X).filter (fun n => ¬ ReachesOne5 n)).card := by congr 1; ext n; simp
  rw [← hcard]; exact h X hX

/-- Simultaneous lower bounds on ALL THREE pairwise-disjoint `5x + 1` cycle basins `{1}`, `{13}`, `{17}`
from any verified `KLMinTree5` certificate. -/
theorem three_disjoint_cycle_basins5_of_minTree5_elim (P5 : KL5Params) (t0 t1 t3 t4 : KLMinTree5)
    (hok : P5.ok = true)
    (ht0 : t0.treeOk P5.cmx (P5.k - 2) = true) (ht1 : t1.treeOk P5.cmx (P5.k - 2) = true)
    (ht3 : t3.treeOk P5.cmx (P5.k - 2) = true) (ht4 : t4.treeOk P5.cmx (P5.k - 2) = true)
    (hmin1 : P5.wl + 1 ≤ P5.w16 * t1.minVal)
    (hc0 : klMin5CheckSub0 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_16 0 0 1 t0 = true)
    (hc1 : klMin5CheckSub1 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_2 0 0 1 t1 = true)
    (hc3 : klMin5CheckSub3 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_8 0 0 1 t3 = true)
    (hc4 : klMin5CheckSub4 t0 t1 t3 t4 P5.wl P5.w16 P5.w5_4 0 0 1 t4 = true) :
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((P5.a : ℝ) / (P5.b : ℝ)) ≤ (piOne5 X : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 13 ≤ X → c * (X : ℝ) ^ ((P5.a : ℝ) / (P5.b : ℝ)) ≤ (piBasinA 5 13 X : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 43 ≤ X → c * (X : ℝ) ^ ((P5.a : ℝ) / (P5.b : ℝ)) ≤ (piBasinA 5 17 X : ℝ)) := by
  have hb_pos : 0 < P5.b := by
    have hok' := hok; unfold KL5Params.ok at hok'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'; omega
  have h1 := piOne5_rpow_lower_bound_of_minTree5_elim P5 t0 t1 t3 t4 hok ht0 ht1 ht3 ht4 hmin1 hc0 hc1 hc3 hc4
  have hback13 : ∀ n, 1 ≤ n → ReachesA 5 13 (collatz5 n) → ReachesA 5 13 n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by simpa [collatz5, Function.iterate_succ_apply] using hk⟩
  rcases piPred5_pow_lower_bound_of_minTree5_elim P5 t0 t1 t3 t4 hok ht0 ht1 ht3 ht4 hmin1
      hc0 hc1 hc3 hc4 hback13 (b := 13) (by decide) (by decide) ⟨0, rfl⟩ with ⟨C13, hC13, h13⟩
  have h13r := rpow_lower_bound_of_nat_pow_le_gen (piBasinA 5 13) hb_pos hC13 h13
  have hback17 : ∀ n, 1 ≤ n → ReachesA 5 17 (collatz5 n) → ReachesA 5 17 n := by
    intro n _ ⟨k, hk⟩; exact ⟨k + 1, by simpa [collatz5, Function.iterate_succ_apply] using hk⟩
  have h43 : ReachesA 5 17 43 := ⟨6, rfl⟩
  rcases piPred5_pow_lower_bound_of_minTree5_elim P5 t0 t1 t3 t4 hok ht0 ht1 ht3 ht4 hmin1
      hc0 hc1 hc3 hc4 hback17 (b := 43) (by decide) (by decide) h43 with ⟨C17, hC17, h17⟩
  have h17r := rpow_lower_bound_of_nat_pow_le_gen (piBasinA 5 17) hb_pos hC17 h17
  exact ⟨h1, h13r, h17r⟩

end FiveXDiscreteMellin

end
