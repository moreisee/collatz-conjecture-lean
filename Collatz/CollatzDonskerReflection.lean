module

public import Collatz.CollatzDonskerTightness

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Collatz Donsker Invariance Principle: Tier 3
## Zero-Smoothing Lindeberg Coordinate Swap, André's Exact Discrete Reflection, and Brownian Extremal Laws

This module establishes Tier 3 of the unconditional Collatz Donsker Invariance Principle
(`research/collatz_donsker_blueprint.md`, Report V PASS) using purely elementary finite sums,
exact discrete bijections, and single-variable calculus (no measure-theoretic machinery, no
infinite series, no integral API, and default compiler options):

1. **Elementary Simple Symmetric Random Walk (`ssrw`) & 1D De Moivre–Laplace Berry–Esseen**:
   - Exact finite-space `ssrwProb` / `ssrwExp` on `Fin N → Bool`, Hoeffding tail (`ssrw_hoeffding`),
     Etemadi maximal inequality (`ssrw_etemadi_maximal`), and elementary 1D Berry–Esseen
     (`ssrw_berry_esseen`, `ssrw_berry_esseen_lt`).
2. **Zero-Smoothing Single-Interval Lindeberg Coordinate Swap (`lindeberg_coord_interval_swap`)**:
   - Exploits `IsCoordInterval K E` to swap `K` independent `2d - S_d` blocks with variance-matched
     `2d`-step SSRW blocks by pure discrete induction and finite-sum linearity of `syrSumExp`.
3. **André's Exact Discrete Reflection Bijection, Exact Iterated Two-Sided Reflection, & `bmSupCDF`**:
   - Exact discrete bijections `ssrw_reflection_joint_max_endpoint`, `ssrw_reflection_max`,
     `ssrw_reflection_min`, and `ssrw_two_sided_reflection`.
   - Order-theoretic alternating-sum Brownian two-sided supremum CDF `bmSupCDF` (globally `2`-Lipschitz).
4. **Tier 3 Syracuse Extremal Laws on `oddIcc X`**:
   - `syracuse_running_max_clt` (`2 Φ(z) - 1`), `syracuse_running_min_clt` (`2 Φ(z) - 1`),
     `syracuse_joint_max_endpoint_clt` (`Φ(b - 2a)`), and `syracuse_two_sided_sup_clt` (`bmSupCDF z`).
5. **Tier 3 Compressed & Standard Collatz Extremal Laws on ALL `[1, X]` (`probIcc X`)**:
   - `compressed_running_max_clt`, `compressed_running_min_clt`, `compressed_two_sided_sup_clt`,
     `standard_running_max_clt`, `standard_running_min_clt`, `standard_two_sided_sup_clt`.
-/

@[expose] public section

/-! ### Section 1: Elementary Simple Symmetric Random Walk (`ssrw`) & 1D Berry–Esseen -/

section SSRWAndBerryEsseen

open scoped Classical

/-- Single ±1 step of a simple symmetric random walk indexed by `Bool`. -/
def ssrwStep (b : Bool) : ℤ := if b then 1 else -1

/-- Position of a length-`N` simple symmetric random walk after `k` steps (`0 ≤ k ≤ N`). -/
def ssrwPos {N : ℕ} (k : ℕ) (w : Fin N → Bool) : ℤ :=
  ∑ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => i.val < k), ssrwStep (w i)

/-- Exact uniform probability on `Fin N → Bool`. -/
noncomputable def ssrwProb (N : ℕ) (E : (Fin N → Bool) → Prop) : ℝ :=
  (((Finset.univ : Finset (Fin N → Bool)).filter E).card : ℝ) / (2 : ℝ) ^ N

/-- Exact uniform expectation on `Fin N → Bool`. -/
noncomputable def ssrwExp (N : ℕ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ w : Fin N → Bool, f w) / (2 : ℝ) ^ N

/-- Exact splitting equivalence `Fin (a + b) → Bool ≃ (Fin a → Bool) × (Fin b → Bool)`. -/
def ssrwSplitEquiv (a b : ℕ) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun w := (fun i => w ⟨i.val, by omega⟩, fun j => w ⟨a + j.val, by omega⟩)
  invFun p k :=
    if hk : k.val < a then p.1 ⟨k.val, hk⟩
    else p.2 ⟨k.val - a, by omega⟩
  left_inv w := by
    funext k; by_cases hk : k.val < a
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      have hidx : (⟨a + (k.val - a), by omega⟩ : Fin (a + b)) = k := Fin.ext (by dsimp; omega)
      rw [hidx]
  right_inv p := by
    ext i
    · simp [i.isLt]
    · have hge : ¬ (a + i.val < a) := by omega
      simp only [hge, ↓reduceDIte]
      have hidx : (⟨a + i.val - a, by omega⟩ : Fin b) = i := Fin.ext (by dsimp; omega)
      rw [hidx]

private theorem gaussianCDF_lipschitz_one_rf (x y : ℝ) :
    |gaussianCDF x - gaussianCDF y| ≤ |x - y| := by
  have h1 := gaussianCDF_lipschitz x y
  have hsq : (1 : ℝ) ^ 2 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hrt : (1 : ℝ) < Real.sqrt (2 * Real.pi) := by
    have := Real.sqrt_lt_sqrt (by norm_num) hsq; rwa [Real.sqrt_sq (by norm_num)] at this
  have hinv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := (div_le_one (by linarith)).mpr (le_of_lt hrt)
  have hmul := mul_le_mul_of_nonneg_right hinv (abs_nonneg (x - y))
  linarith

private theorem ssrwStep_neg (b : Bool) : ssrwStep (!b) = -ssrwStep b := by
  cases b <;> rfl

theorem ssrwPos_zero {N : ℕ} (w : Fin N → Bool) : ssrwPos 0 w = 0 := by
  simp [ssrwPos]

theorem ssrwPos_succ {N : ℕ} {k : ℕ} (hk : k < N) (w : Fin N → Bool) :
    ssrwPos (k + 1) w = ssrwPos k w + ssrwStep (w ⟨k, hk⟩) := by
  unfold ssrwPos
  have hsplit :
      (Finset.univ : Finset (Fin N)).filter (fun i => i.val < k + 1) =
        insert ⟨k, hk⟩ ((Finset.univ : Finset (Fin N)).filter (fun i => i.val < k)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm]

theorem ssrwPos_of_ge {N : ℕ} {k : ℕ} (hk : N ≤ k) (w : Fin N → Bool) :
    ssrwPos k w = ∑ i : Fin N, ssrwStep (w i) := by
  unfold ssrwPos
  have hfilt : (Finset.univ : Finset (Fin N)).filter (fun i => i.val < k) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact lt_of_lt_of_le i.isLt hk
  rw [hfilt]

theorem ssrwPos_neg {N : ℕ} (k : ℕ) (w : Fin N → Bool) :
    ssrwPos k (fun i => !(w i)) = -ssrwPos k w := by
  unfold ssrwPos
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => ssrwStep_neg (w i)

theorem ssrwPos_eq_two_mul_card_sub {N : ℕ} (w : Fin N → Bool) :
    ssrwPos N w = 2 * (((Finset.univ : Finset (Fin N)).filter (fun i => w i = true)).card : ℤ) - (N : ℤ) := by
  rw [ssrwPos_of_ge le_rfl]
  have hstep : ∀ i : Fin N, ssrwStep (w i) = (if w i = true then (2 : ℤ) else 0) - 1 := by
    intro i; cases w i <;> simp [ssrwStep]
  calc ∑ i : Fin N, ssrwStep (w i)
      = ∑ i : Fin N, ((if w i = true then (2 : ℤ) else 0) - 1) := Finset.sum_congr rfl fun i _ => hstep i
    _ = (∑ i : Fin N, if w i = true then (2 : ℤ) else 0) - ∑ _i : Fin N, (1 : ℤ) := Finset.sum_sub_distrib _ _
    _ = 2 * (((Finset.univ : Finset (Fin N)).filter (fun i => w i = true)).card : ℤ) - (N : ℤ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem ssrwProb_nonneg (N : ℕ) (E : (Fin N → Bool) → Prop) : 0 ≤ ssrwProb N E := by
  unfold ssrwProb; positivity

theorem ssrwProb_le_one (N : ℕ) (E : (Fin N → Bool) → Prop) : ssrwProb N E ≤ 1 := by
  unfold ssrwProb
  rw [div_le_one (by positivity)]
  have hle : ((Finset.univ : Finset (Fin N → Bool)).filter E).card ≤ (Finset.univ : Finset (Fin N → Bool)).card :=
    Finset.card_filter_le _ _
  have hcard : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard] at hle
  exact_mod_cast hle

theorem ssrwProb_mono (N : ℕ) {E F : (Fin N → Bool) → Prop} (h : ∀ w, E w → F w) :
    ssrwProb N E ≤ ssrwProb N F := by
  unfold ssrwProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (Finset.card_le_card fun w hw => by
    rcases Finset.mem_filter.mp hw with ⟨hu, hE⟩
    exact Finset.mem_filter.mpr ⟨hu, h w hE⟩)

theorem ssrwProb_congr (N : ℕ) {E F : (Fin N → Bool) → Prop} (h : ∀ w, E w ↔ F w) :
    ssrwProb N E = ssrwProb N F := by
  unfold ssrwProb; congr 1
  exact_mod_cast congrArg Finset.card (show (Finset.univ : Finset (Fin N → Bool)).filter E =
    (Finset.univ : Finset (Fin N → Bool)).filter F by ext w; simp [h w])

theorem ssrwProb_compl (N : ℕ) (E : (Fin N → Bool) → Prop) :
    ssrwProb N (fun w => ¬ E w) = 1 - ssrwProb N E := by
  unfold ssrwProb
  have hcard : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N → Bool))) E
  rw [hcard] at hadd
  have hR : (((Finset.univ : Finset (Fin N → Bool)).filter E).card : ℝ) +
      (((Finset.univ : Finset (Fin N → Bool)).filter (fun w => ¬ E w)).card : ℝ) = (2 : ℝ) ^ N := by
    exact_mod_cast hadd
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hdiv := congrArg (· / (2 : ℝ) ^ N) hR
  rw [add_div, div_self (ne_of_gt hpos)] at hdiv
  have hsub : (((Finset.univ : Finset (Fin N → Bool)).filter (fun w => ¬ E w)).card : ℝ) / (2 : ℝ) ^ N =
      1 - (((Finset.univ : Finset (Fin N → Bool)).filter E).card : ℝ) / (2 : ℝ) ^ N := by linarith
  have heq1 : (((Finset.univ : Finset (Fin N → Bool)).filter E).card : ℝ) =
      ((@Finset.filter _ E (Classical.decPred _) (Finset.univ : Finset (Fin N → Bool))).card : ℝ) := by
    exact_mod_cast congrArg Finset.card (show (Finset.univ : Finset (Fin N → Bool)).filter E =
      @Finset.filter _ E (Classical.decPred _) Finset.univ by ext; simp)
  have heq2 : (((Finset.univ : Finset (Fin N → Bool)).filter (fun w => ¬ E w)).card : ℝ) =
      ((@Finset.filter _ (fun w => ¬ E w) (Classical.decPred _) (Finset.univ : Finset (Fin N → Bool))).card : ℝ) := by
    exact_mod_cast congrArg Finset.card (show (Finset.univ : Finset (Fin N → Bool)).filter (fun w => ¬ E w) =
      @Finset.filter _ (fun w => ¬ E w) (Classical.decPred _) Finset.univ by ext; simp)
  rw [heq1, heq2] at hsub; exact hsub

theorem ssrwProb_union_le (N : ℕ) (E F : (Fin N → Bool) → Prop) :
    ssrwProb N (fun w => E w ∨ F w) ≤ ssrwProb N E + ssrwProb N F := by
  unfold ssrwProb; rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : (Finset.univ : Finset (Fin N → Bool)).filter (fun w => E w ∨ F w) ⊆
      (Finset.univ : Finset (Fin N → Bool)).filter E ∪ (Finset.univ : Finset (Fin N → Bool)).filter F := by
    intro w hw; rcases Finset.mem_filter.mp hw with ⟨hu, hEF⟩
    rcases hEF with hE | hF
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hE⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hF⟩)
  have hnat : ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => E w ∨ F w)).card ≤
      ((Finset.univ : Finset (Fin N → Bool)).filter E).card +
        ((Finset.univ : Finset (Fin N → Bool)).filter F).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hR : (((Finset.univ : Finset (Fin N → Bool)).filter (fun w => E w ∨ F w)).card : ℝ) ≤
      (((Finset.univ : Finset (Fin N → Bool)).filter E).card : ℝ) +
        (((Finset.univ : Finset (Fin N → Bool)).filter F).card : ℝ) := by exact_mod_cast hnat
  have h1 : (((Finset.univ : Finset (Fin N → Bool)).filter (fun w => E w ∨ F w)).card : ℝ) =
      ((@Finset.filter _ (fun w => E w ∨ F w) (Classical.decPred _) Finset.univ).card : ℝ) := by
    exact_mod_cast congrArg Finset.card (by ext; simp)
  have h2 : (((Finset.univ : Finset (Fin N → Bool)).filter E).card : ℝ) =
      ((@Finset.filter _ E (Classical.decPred _) Finset.univ).card : ℝ) := by
    exact_mod_cast congrArg Finset.card (by ext; simp)
  have h3 : (((Finset.univ : Finset (Fin N → Bool)).filter F).card : ℝ) =
      ((@Finset.filter _ F (Classical.decPred _) Finset.univ).card : ℝ) := by
    exact_mod_cast congrArg Finset.card (by ext; simp)
  rw [h1, h2, h3] at hR; exact hR

theorem ssrwProb_neg (N : ℕ) (E : (Fin N → Bool) → Prop) :
    ssrwProb N (fun w => E (fun i => !(w i))) = ssrwProb N E := by
  unfold ssrwProb; congr 2
  refine Finset.card_bij (fun w _ => fun i => !(w i)) ?_ ?_ ?_
  · intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
  · intro w₁ _ w₂ _ heq; funext i
    have hi := congrFun heq i; cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
  · intro w hw
    refine ⟨fun i => !(w i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hinv : (fun i => !(!(w i))) = w := by funext i; simp
      rw [hinv]; exact (Finset.mem_filter.mp hw).2
    · funext i; simp

theorem ssrwExp_indicator (N : ℕ) (E : (Fin N → Bool) → Prop) :
    ssrwExp N (fun w => if E w then (1 : ℝ) else 0) = ssrwProb N E := by
  unfold ssrwExp ssrwProb
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact binomial count on `Fin N → Bool`: walks with `k` `true` steps have cardinality `Nat.choose N k`. -/
theorem ssrw_card_eq_choose (N k : ℕ) :
    ((Finset.univ : Finset (Fin N → Bool)).filter
        (fun w => ((Finset.univ : Finset (Fin N)).filter (fun i => w i = true)).card = k)).card =
      Nat.choose N k := by
  have hpow : (Finset.powersetCard k (Finset.univ : Finset (Fin N))).card = Nat.choose N k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hpow]
  refine Finset.card_bij (fun w _ => (Finset.univ : Finset (Fin N)).filter (fun i => w i = true)) ?_ ?_ ?_
  · intro w hw
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
  · intro w₁ _ w₂ _ heq
    funext i
    have hmem : i ∈ (Finset.univ : Finset (Fin N)).filter (fun j => w₁ j = true) ↔
        i ∈ (Finset.univ : Finset (Fin N)).filter (fun j => w₂ j = true) := by rw [heq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all
  · intro s hs
    rcases Finset.mem_powersetCard.mp hs with ⟨_, hscard⟩
    refine ⟨fun i => decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hfeq : (Finset.univ : Finset (Fin N)).filter (fun i => decide (i ∈ s) = true) = s := by
        ext i; simp
      rw [hfeq]; exact hscard
    · ext i; simp

private theorem ssrwPos_split_left {a b k : ℕ} (hk : k ≤ a) (w : Fin (a + b) → Bool) :
    ssrwPos k w = ssrwPos k (ssrwSplitEquiv a b w).1 := by
  by_cases ha : a = 0
  · subst ha; have hk0 : k = 0 := by omega
    subst hk0; simp [ssrwPos_zero]
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
    unfold ssrwPos
    refine Finset.sum_nbij (fun i => if hi : i.val < a then ⟨i.val, hi⟩ else ⟨0, ha_pos⟩) ?_ ?_ ?_ ?_
    · intro i hi
      have hlt : i.val < k := (Finset.mem_filter.mp hi).2
      have hia : i.val < a := lt_of_lt_of_le hlt hk
      simp only [hia, ↓reduceDIte]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    · intro i₁ h1 i₂ h2 heq
      have hlt1 : i₁.val < a := lt_of_lt_of_le (Finset.mem_filter.mp h1).2 hk
      have hlt2 : i₂.val < a := lt_of_lt_of_le (Finset.mem_filter.mp h2).2 hk
      simp only [hlt1, hlt2, ↓reduceDIte] at heq
      exact Fin.ext (by simpa [Fin.ext_iff] using heq)
    · intro j hj
      have hlt : j.val < k := (Finset.mem_filter.mp hj).2
      have hja : j.val < a := j.isLt
      refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
      simp only [hja, ↓reduceDIte]
    · intro i hi
      have hia : i.val < a := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hk
      simp only [hia, ↓reduceDIte]; rfl

private theorem ssrwPos_split_add {a b k : ℕ} (hk : k ≤ b) (w : Fin (a + b) → Bool) :
    ssrwPos (a + k) w = ssrwPos a (ssrwSplitEquiv a b w).1 + ssrwPos k (ssrwSplitEquiv a b w).2 := by
  by_cases hb : b = 0
  · subst hb; have hk0 : k = 0 := by omega
    subst hk0; simp [ssrwPos_zero, ssrwPos_split_left le_rfl]
  · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
    unfold ssrwPos
    have hpart :
        (Finset.univ : Finset (Fin (a + b))).filter (fun i => i.val < a + k) =
          ((Finset.univ : Finset (Fin (a + b))).filter (fun i => i.val < a)) ∪
            ((Finset.univ : Finset (Fin (a + b))).filter (fun i => a ≤ i.val ∧ i.val < a + k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin (a + b))).filter (fun i => i.val < a))
        ((Finset.univ : Finset (Fin (a + b))).filter (fun i => a ≤ i.val ∧ i.val < a + k)) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    rw [hpart, Finset.sum_union hdisj]
    congr 1
    · exact ssrwPos_split_left le_rfl w
    · refine Finset.sum_nbij (fun i => if hi : i.val - a < b then ⟨i.val - a, hi⟩ else ⟨0, hb_pos⟩) ?_ ?_ ?_ ?_
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        have hib : i.val - a < b := by omega
        simp only [hib, ↓reduceDIte]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro i₁ h1 i₂ h2 heq
        have hlt1 := (Finset.mem_filter.mp h1).2; have hlt2 := (Finset.mem_filter.mp h2).2
        have hb1 : i₁.val - a < b := by omega
        have hb2 : i₂.val - a < b := by omega
        simp only [hb1, hb2, ↓reduceDIte] at heq
        have hval : i₁.val - a = i₂.val - a := by simpa [Fin.ext_iff] using heq
        exact Fin.ext (by omega)
      · intro j hj
        have hlt : j.val < k := (Finset.mem_filter.mp hj).2
        have hjb : (a + j.val) - a < b := by omega
        refine ⟨⟨a + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        simp only [hjb, ↓reduceDIte]
        exact Fin.ext (by dsimp; omega)
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        have hib : i.val - a < b := by omega
        simp only [hib, ↓reduceDIte]
        have hidx : (⟨a + (i.val - a), by omega⟩ : Fin (a + b)) = i := Fin.ext (by dsimp; omega)
        change ssrwStep (w i) = ssrwStep (w ⟨a + (i.val - a), by omega⟩)
        rw [hidx]

theorem ssrwExp_split_add (a b : ℕ) (f : (Fin (a + b) → Bool) → ℝ) :
    ssrwExp (a + b) f =
      ssrwExp a (fun w₁ => ssrwExp b (fun w₂ => f ((ssrwSplitEquiv a b).symm (w₁, w₂)))) := by
  unfold ssrwExp
  rw [pow_add, Fintype.sum_equiv (ssrwSplitEquiv a b) _
    (fun p => f ((ssrwSplitEquiv a b).symm p)) (fun w => by simp),
    Fintype.sum_prod_type]
  simp only [Finset.sum_div, div_div, mul_comm ((2 : ℝ) ^ b) ((2 : ℝ) ^ a)]

/-- Elementary calculus inequality `cosh t ≤ exp(t^2 / 2)` for ALL `t : ℝ`. -/
private theorem cosh_le_exp_sq_half_rf (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  wlog ht : 0 ≤ t generalizing t
  · have h := this (-t) (by linarith)
    simpa [neg_sq, add_comm] using h
  have hg : ∀ u : ℝ, 0 ≤ u → (Real.exp u - Real.exp (-u)) / 2 ≤ u * ((Real.exp u + Real.exp (-u)) / 2) := by
    intro u hu
    let g : ℝ → ℝ := fun x => x * ((Real.exp x + Real.exp (-x)) / 2) - (Real.exp x - Real.exp (-x)) / 2
    have hdg : ∀ x : ℝ, HasDerivAt g (x * ((Real.exp x - Real.exp (-x)) / 2)) x := by
      intro x
      have hexp_neg : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa [mul_neg_one] using (hasDerivAt_neg x).exp
      have hc : HasDerivAt (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2) ((Real.exp x - Real.exp (-x)) / 2) x := by
        have h := ((Real.hasDerivAt_exp x).add hexp_neg).div_const 2
        have hrew : (Real.exp x + -Real.exp (-x)) / 2 = (Real.exp x - Real.exp (-x)) / 2 := by ring
        rwa [hrew] at h
      have hs : HasDerivAt (fun y : ℝ => (Real.exp y - Real.exp (-y)) / 2) ((Real.exp x + Real.exp (-x)) / 2) x := by
        have h := ((Real.hasDerivAt_exp x).sub hexp_neg).div_const 2
        have hrew : (Real.exp x - -Real.exp (-x)) / 2 = (Real.exp x + Real.exp (-x)) / 2 := by ring
        rwa [hrew] at h
      have hsub := ((hasDerivAt_id x).mul hc).sub hs
      have hfn : ((id * fun y => (Real.exp y + Real.exp (-y)) / 2) - fun y => (Real.exp y - Real.exp (-y)) / 2) = g := by
        funext y; rfl
      rw [hfn, id_eq] at hsub
      have hrew : 1 * ((Real.exp x + Real.exp (-x)) / 2) + x * ((Real.exp x - Real.exp (-x)) / 2) -
          (Real.exp x + Real.exp (-x)) / 2 = x * ((Real.exp x - Real.exp (-x)) / 2) := by ring
      rwa [hrew] at hsub
    have hmono : MonotoneOn g (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact (continuous_iff_continuousAt.mpr fun x => (hdg x).continuousAt).continuousOn
      · intro x _; exact (hdg x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hdg x).deriv]
        have hx0 : 0 ≤ x := le_of_lt hx.1
        have he : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
        nlinarith
    have hge := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    have hg0 : g 0 = 0 := by simp [g]
    dsimp only [g] at hge hg0; linarith
  let h : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2)
  have hdh : ∀ x : ℝ, HasDerivAt h
      (Real.exp (-(x ^ 2 / 2)) * ((Real.exp x - Real.exp (-x)) / 2 - x * ((Real.exp x + Real.exp (-x)) / 2))) x := by
    intro x
    have hexp_sq : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) (-x * Real.exp (-(x ^ 2 / 2))) x := by
      have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        have hd := (hp.div_const 2).neg
        have hrew : -(2 * x / 2) = -x := by ring
        rwa [hrew] at hd
      have h2 := h1.exp
      have hrew : Real.exp (-(x ^ 2 / 2)) * -x = -x * Real.exp (-(x ^ 2 / 2)) := by ring
      rwa [hrew] at h2
    have hexp_neg : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa [mul_neg_one] using (hasDerivAt_neg x).exp
    have hc : HasDerivAt (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2) ((Real.exp x - Real.exp (-x)) / 2) x := by
      have h1 := ((Real.hasDerivAt_exp x).add hexp_neg).div_const 2
      have hrew : (Real.exp x + -Real.exp (-x)) / 2 = (Real.exp x - Real.exp (-x)) / 2 := by ring
      rwa [hrew] at h1
    have hmul := hexp_sq.mul hc
    have hrew : -x * Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2) +
        Real.exp (-(x ^ 2 / 2)) * ((Real.exp x - Real.exp (-x)) / 2) =
        Real.exp (-(x ^ 2 / 2)) * ((Real.exp x - Real.exp (-x)) / 2 - x * ((Real.exp x + Real.exp (-x)) / 2)) := by ring
    rwa [hrew] at hmul
  have hanti : AntitoneOn h (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · exact (continuous_iff_continuousAt.mpr fun x => (hdh x).continuousAt).continuousOn
    · intro x _; exact (hdh x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hdh x).deriv]
      have hgu := hg x (le_of_lt hx.1)
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
  have hle := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hh0 : h 0 = 1 := by simp [h]
  rw [hh0] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (t ^ 2 / 2)))
  dsimp only [h] at hmul
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

/-- Exact MGF of `ssrwPos N`: `E[exp(θ W_N)] = cosh(θ)^N`. -/
private theorem ssrwExp_exp_eq (N : ℕ) (θ : ℝ) :
    ssrwExp N (fun w => Real.exp (θ * (ssrwPos N w : ℝ))) =
      ((Real.exp θ + Real.exp (-θ)) / 2) ^ N := by
  induction N with
  | zero =>
      unfold ssrwExp
      simp [ssrwPos_zero]
  | succ N ih =>
      rw [ssrwExp_split_add N 1]
      have hinner : ∀ w₁ : Fin N → Bool,
          ssrwExp 1 (fun w₂ => Real.exp (θ * (ssrwPos (N + 1) ((ssrwSplitEquiv N 1).symm (w₁, w₂)) : ℝ))) =
            Real.exp (θ * (ssrwPos N w₁ : ℝ)) * ((Real.exp θ + Real.exp (-θ)) / 2) := by
        intro w₁
        have hpt : ∀ w₂ : Fin 1 → Bool,
            Real.exp (θ * (ssrwPos (N + 1) ((ssrwSplitEquiv N 1).symm (w₁, w₂)) : ℝ)) =
              Real.exp (θ * (ssrwPos N w₁ : ℝ)) * Real.exp (θ * (ssrwStep (w₂ 0) : ℝ)) := by
          intro w₂
          have hadd := ssrwPos_split_add (a := N) (b := 1) (k := 1) le_rfl ((ssrwSplitEquiv N 1).symm (w₁, w₂))
          simp only [Equiv.apply_symm_apply] at hadd
          have h1 : ssrwPos 1 w₂ = ssrwStep (w₂ 0) := by
            rw [ssrwPos_of_ge le_rfl, Fin.sum_univ_one]
          rw [hadd, h1, Int.cast_add, mul_add, Real.exp_add]
        unfold ssrwExp
        simp_rw [hpt, ← Finset.mul_sum]
        have hsum1 : ∑ w₂ : Fin 1 → Bool, Real.exp (θ * (ssrwStep (w₂ 0) : ℝ)) =
            Real.exp θ + Real.exp (-θ) := by
          let e : (Fin 1 → Bool) ≃ Bool :=
            { toFun := fun f => f 0, invFun := fun b _ => b,
              left_inv := fun f => by funext i; rw [Fin.eq_zero i], right_inv := fun _ => rfl }
          rw [Fintype.sum_equiv e (fun w₂ => Real.exp (θ * (ssrwStep (w₂ 0) : ℝ)))
            (fun b => Real.exp (θ * (ssrwStep b : ℝ))) (fun _ => rfl)]
          simp [ssrwStep]
        rw [hsum1, pow_one, mul_div_assoc]
      simp_rw [hinner]
      unfold ssrwExp at ih ⊢
      rw [← Finset.sum_mul, mul_div_right_comm, ih, pow_succ]

/-- **Hoeffding's Exponential Tail for SSRW (`ssrw_hoeffding_one_sided`, `ssrw_hoeffding`)**:
For every `N ≥ 1` and `lam ≥ 0`, `P(W_N ≥ lam) ≤ exp(-lam^2 / (2 N))` and `P(|W_N| ≥ lam) ≤ 2 exp(-lam^2 / (2 N))`. -/
theorem ssrw_hoeffding_one_sided {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) :
    ssrwProb N (fun w => lam ≤ (ssrwPos N w : ℝ)) ≤ Real.exp (-(lam ^ 2 / (2 * (N : ℝ)))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set θ : ℝ := lam / (N : ℝ)
  have hθ : 0 ≤ θ := by positivity
  have hmarkov : Real.exp (θ * lam) * ssrwProb N (fun w => lam ≤ (ssrwPos N w : ℝ)) ≤
      ssrwExp N (fun w => Real.exp (θ * (ssrwPos N w : ℝ))) := by
    rw [← ssrwExp_indicator]
    unfold ssrwExp
    rw [← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum; intro w _
    split_ifs with h
    · rw [mul_one]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hθ)
    · rw [mul_zero]; exact le_of_lt (Real.exp_pos _)
  have hmgf : ssrwExp N (fun w => Real.exp (θ * (ssrwPos N w : ℝ))) ≤ Real.exp ((N : ℝ) * (θ ^ 2 / 2)) := by
    rw [ssrwExp_exp_eq]
    calc ((Real.exp θ + Real.exp (-θ)) / 2) ^ N
        ≤ (Real.exp (θ ^ 2 / 2)) ^ N := pow_le_pow_left₀ (by positivity) (cosh_le_exp_sq_half_rf θ) N
      _ = Real.exp ((N : ℝ) * (θ ^ 2 / 2)) := (Real.exp_nat_mul _ N).symm
  have hle : Real.exp (θ * lam) * ssrwProb N (fun w => lam ≤ (ssrwPos N w : ℝ)) ≤
      Real.exp ((N : ℝ) * (θ ^ 2 / 2)) := le_trans hmarkov hmgf
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-(θ * lam))))
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
  refine le_trans hmul (le_of_eq ?_)
  congr 1; dsimp only [θ]; field_simp [ne_of_gt hNpos]; ring

theorem ssrw_hoeffding {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) :
    ssrwProb N (fun w => lam ≤ |(ssrwPos N w : ℝ)|) ≤ 2 * Real.exp (-(lam ^ 2 / (2 * (N : ℝ)))) := by
  have h1 : ssrwProb N (fun w => lam ≤ |(ssrwPos N w : ℝ)|) ≤
      ssrwProb N (fun w => lam ≤ (ssrwPos N w : ℝ)) + ssrwProb N (fun w => lam ≤ -(ssrwPos N w : ℝ)) := by
    refine le_trans (ssrwProb_mono N (fun w h => ?_)) (ssrwProb_union_le N _ _)
    exact le_abs.mp h
  have hsym : ssrwProb N (fun w => lam ≤ -(ssrwPos N w : ℝ)) = ssrwProb N (fun w => lam ≤ (ssrwPos N w : ℝ)) := by
    rw [← ssrwProb_neg N (fun w => lam ≤ (ssrwPos N w : ℝ))]
    apply ssrwProb_congr; intro w; rw [ssrwPos_neg, Int.cast_neg]
  have hpos := ssrw_hoeffding_one_sided hN hlam
  linarith

/-- **Finite-Space Etemadi Maximal Inequality for SSRW (`ssrw_etemadi_maximal`)**:
For every `N ≥ 1` and `Λ ≥ 0`, `P(∃ k ≤ N, |W_k| ≥ Λ) ≤ 6 exp(-Λ^2 / (18 N))`. -/
theorem ssrw_etemadi_maximal {N : ℕ} (_hN : 1 ≤ N) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ssrwProb N (fun w => ∃ k ≤ N, Λ ≤ |(ssrwPos k w : ℝ)|) ≤
      6 * Real.exp (-(Λ ^ 2 / (18 * (N : ℝ)))) := by
  by_cases hΛ0 : Λ = 0
  · subst hΛ0; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one]
    exact le_trans (ssrwProb_le_one N _) (by norm_num)
  have hΛ_pos : 0 < Λ := lt_of_le_of_ne hΛ (Ne.symm hΛ0)
  set lam : ℝ := Λ / 3
  have hlam_pos : 0 < lam := by positivity
  let A : ℕ → (Fin N → Bool) → Prop := fun k w =>
    3 * lam ≤ |(ssrwPos k w : ℝ)| ∧ ∀ j < k, |(ssrwPos j w : ℝ)| < 3 * lam
  have hpt : ∀ w : Fin N → Bool,
      (if ∃ k ≤ N, Λ ≤ |(ssrwPos k w : ℝ)| then (1 : ℝ) else 0) ≤
        (if lam ≤ |(ssrwPos N w : ℝ)| then (1 : ℝ) else 0) +
          ∑ k ∈ Finset.Icc 1 N,
            (if A k w then (1 : ℝ) else 0) * (if lam ≤ |((ssrwPos N w : ℝ) - (ssrwPos k w : ℝ))| then (1 : ℝ) else 0) := by
    intro w
    by_cases hex : ∃ k ≤ N, Λ ≤ |(ssrwPos k w : ℝ)|
    · simp only [hex, ↓reduceIte]
      by_cases hend : lam ≤ |(ssrwPos N w : ℝ)|
      · simp only [hend, ↓reduceIte]
        have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 N,
            (if A k w then (1 : ℝ) else 0) * (if lam ≤ |((ssrwPos N w : ℝ) - (ssrwPos k w : ℝ))| then (1 : ℝ) else 0) :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        linarith
      · push Not at hend
        have hfind : ∃ k : ℕ, k ≤ N ∧ 3 * lam ≤ |(ssrwPos k w : ℝ)| := by
          rcases hex with ⟨k, hk, hdev⟩; exact ⟨k, hk, by dsimp only [lam]; linarith⟩
        set k₁ := Nat.find hfind
        have hk₁ : k₁ ≤ N ∧ 3 * lam ≤ |(ssrwPos k₁ w : ℝ)| := Nat.find_spec hfind
        have hk₁_pos : 1 ≤ k₁ := by
          by_contra h0; have hk0 : k₁ = 0 := by omega
          have hdev := hk₁.2
          rw [hk0, ssrwPos_zero] at hdev
          simp only [Int.cast_zero, abs_zero] at hdev; linarith
        have hAk₁ : A k₁ w := ⟨hk₁.2, fun j hj => by
          by_contra hge; push Not at hge
          exact Nat.find_min hfind hj ⟨by omega, hge⟩⟩
        have hdiff : lam ≤ |((ssrwPos N w : ℝ) - (ssrwPos k₁ w : ℝ))| := by
          have htri := abs_sub_le (ssrwPos k₁ w : ℝ) (ssrwPos N w : ℝ) 0
          rw [sub_zero, sub_zero, abs_sub_comm] at htri
          linarith [hk₁.2, hend]
        have hterm : (1 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 N,
            (if A k w then (1 : ℝ) else 0) * (if lam ≤ |((ssrwPos N w : ℝ) - (ssrwPos k w : ℝ))| then (1 : ℝ) else 0) := by
          have hmem : k₁ ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hk₁_pos, hk₁.1⟩
          have hge := Finset.single_le_sum (f := fun k =>
            (if A k w then (1 : ℝ) else 0) * (if lam ≤ |((ssrwPos N w : ℝ) - (ssrwPos k w : ℝ))| then (1 : ℝ) else 0))
            (fun _ _ => by split_ifs <;> norm_num) hmem
          simpa [hAk₁, hdiff] using hge
        have h0 : 0 ≤ (if lam ≤ |(ssrwPos N w : ℝ)| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        linarith
    · simp only [hex, ↓reduceIte]
      have h0 : 0 ≤ (if lam ≤ |(ssrwPos N w : ℝ)| then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h1 : 0 ≤ ∑ k ∈ Finset.Icc 1 N,
          (if A k w then (1 : ℝ) else 0) * (if lam ≤ |((ssrwPos N w : ℝ) - (ssrwPos k w : ℝ))| then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      linarith
  have havg : ssrwProb N (fun w => ∃ k ≤ N, Λ ≤ |(ssrwPos k w : ℝ)|) ≤
      ssrwProb N (fun w => lam ≤ |(ssrwPos N w : ℝ)|) +
        ∑ k ∈ Finset.Icc 1 N,
          ssrwExp N (fun w => (if A k w then (1 : ℝ) else 0) *
            (if lam ≤ |((ssrwPos N w : ℝ) - (ssrwPos k w : ℝ))| then (1 : ℝ) else 0)) := by
    rw [← ssrwExp_indicator, ← ssrwExp_indicator]
    unfold ssrwExp
    rw [← Finset.sum_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsum_le :
        ∑ w : Fin N → Bool, (if ∃ k ≤ N, Λ ≤ |(ssrwPos k w : ℝ)| then (1 : ℝ) else 0) ≤
          ∑ w : Fin N → Bool, ((if lam ≤ |(ssrwPos N w : ℝ)| then (1 : ℝ) else 0) +
            ∑ k ∈ Finset.Icc 1 N,
              (if A k w then (1 : ℝ) else 0) * (if lam ≤ |((ssrwPos N w : ℝ) - (ssrwPos k w : ℝ))| then (1 : ℝ) else 0)) :=
      Finset.sum_le_sum fun w _ => hpt w
    rw [Finset.sum_add_distrib, Finset.sum_comm] at hsum_le
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => by
      dsimp only; by_cases h : ∃ k ≤ N, Λ ≤ |(ssrwPos k w : ℝ)| <;> simp [h])) hsum_le
  have hM : ∀ m : ℕ, m ≤ N → ssrwProb m (fun w => lam ≤ |(ssrwPos m w : ℝ)|) ≤
      2 * Real.exp (-(lam ^ 2 / (2 * (N : ℝ)))) := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      have hzero : ssrwProb 0 (fun w => lam ≤ |(ssrwPos 0 w : ℝ)|) = 0 := by
        rw [ssrwProb_congr 0 (F := fun _ => False) (by intro w; simp [ssrwPos_zero]; linarith)]
        unfold ssrwProb; simp
      rw [hzero]; positivity
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      refine le_trans (ssrw_hoeffding hm1 (le_of_lt hlam_pos)) ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr; apply neg_le_neg
      exact div_le_div_of_nonneg_left (sq_nonneg lam) (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num))
  have hfac : ∀ k ∈ Finset.Icc 1 N,
      ssrwExp N (fun w => (if A k w then (1 : ℝ) else 0) *
        (if lam ≤ |((ssrwPos N w : ℝ) - (ssrwPos k w : ℝ))| then (1 : ℝ) else 0)) ≤
        ssrwProb N (A k) * (2 * Real.exp (-(lam ^ 2 / (2 * (N : ℝ))))) := by
    intro k hk
    have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
    have hNk : k + (N - k) = N := by omega
    let eN : (Fin (k + (N - k)) → Bool) ≃ (Fin N → Bool) :=
      Equiv.arrowCongr (finCongr hNk) (Equiv.refl Bool)
    have hpos_eN : ∀ (j : ℕ) (w : Fin (k + (N - k)) → Bool),
        ssrwPos j (eN w) = ssrwPos j w := by
      intro j w; unfold ssrwPos
      refine Finset.sum_nbij (fun i => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa [Fin.ext_iff] using h)
      · intro i hi; refine ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, by ext; rfl⟩
      · intro i _; rfl
    have hpow : (2 : ℝ) ^ N = (2 : ℝ) ^ (k + (N - k)) := by rw [hNk]
    have hExp_eq :
        ssrwExp N (fun w => (if A k w then (1 : ℝ) else 0) *
          (if lam ≤ |((ssrwPos N w : ℝ) - (ssrwPos k w : ℝ))| then (1 : ℝ) else 0)) =
        ssrwExp (k + (N - k)) (fun w =>
          (if (3 * lam ≤ |(ssrwPos k w : ℝ)| ∧ ∀ j < k, |(ssrwPos j w : ℝ)| < 3 * lam) then (1 : ℝ) else 0) *
            (if lam ≤ |((ssrwPos (k + (N - k)) w : ℝ) - (ssrwPos k w : ℝ))| then (1 : ℝ) else 0)) := by
      unfold ssrwExp; rw [hpow]; congr 1
      refine (Fintype.sum_equiv eN _ _ (fun w => ?_)).symm
      dsimp only [A]
      have hNpos : ssrwPos N (eN w) = ssrwPos (k + (N - k)) w := by
        rw [hpos_eN N w]; exact congrArg (fun n => ssrwPos n w) hNk.symm
      rw [hNpos, hpos_eN k w]
      congr 2; exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj => by rw [hpos_eN j w]; exact h2 j hj⟩,
        fun ⟨h1, h2⟩ => ⟨h1, fun j hj => by rw [← hpos_eN j w]; exact h2 j hj⟩⟩
    rw [hExp_eq, ssrwExp_split_add k (N - k)]
    have hinner : ∀ w₁ : Fin k → Bool,
        ssrwExp (N - k) (fun w₂ =>
          (if (3 * lam ≤ |(ssrwPos k ((ssrwSplitEquiv k (N - k)).symm (w₁, w₂)) : ℝ)| ∧
                ∀ j < k, |(ssrwPos j ((ssrwSplitEquiv k (N - k)).symm (w₁, w₂)) : ℝ)| < 3 * lam)
            then (1 : ℝ) else 0) *
          (if lam ≤ |((ssrwPos (k + (N - k)) ((ssrwSplitEquiv k (N - k)).symm (w₁, w₂)) : ℝ) -
                (ssrwPos k ((ssrwSplitEquiv k (N - k)).symm (w₁, w₂)) : ℝ))|
            then (1 : ℝ) else 0)) =
        (if (3 * lam ≤ |(ssrwPos k w₁ : ℝ)| ∧ ∀ j < k, |(ssrwPos j w₁ : ℝ)| < 3 * lam) then (1 : ℝ) else 0) *
          ssrwProb (N - k) (fun w₂ => lam ≤ |(ssrwPos (N - k) w₂ : ℝ)|) := by
      intro w₁
      have hrew : ∀ w₂ : Fin (N - k) → Bool,
          (if (3 * lam ≤ |(ssrwPos k ((ssrwSplitEquiv k (N - k)).symm (w₁, w₂)) : ℝ)| ∧
                ∀ j < k, |(ssrwPos j ((ssrwSplitEquiv k (N - k)).symm (w₁, w₂)) : ℝ)| < 3 * lam)
            then (1 : ℝ) else 0) *
          (if lam ≤ |((ssrwPos (k + (N - k)) ((ssrwSplitEquiv k (N - k)).symm (w₁, w₂)) : ℝ) -
                (ssrwPos k ((ssrwSplitEquiv k (N - k)).symm (w₁, w₂)) : ℝ))|
            then (1 : ℝ) else 0) =
          (if (3 * lam ≤ |(ssrwPos k w₁ : ℝ)| ∧ ∀ j < k, |(ssrwPos j w₁ : ℝ)| < 3 * lam) then (1 : ℝ) else 0) *
            (if lam ≤ |(ssrwPos (N - k) w₂ : ℝ)| then (1 : ℝ) else 0) := by
        intro w₂
        have hL : ∀ j ≤ k, ssrwPos j ((ssrwSplitEquiv k (N - k)).symm (w₁, w₂)) = ssrwPos j w₁ := by
          intro j hj; rw [ssrwPos_split_left hj]; simp
        have hR := ssrwPos_split_add (a := k) (b := N - k) (k := N - k) le_rfl ((ssrwSplitEquiv k (N - k)).symm (w₁, w₂))
        simp only [Equiv.apply_symm_apply] at hR
        rw [hL k le_rfl, hR, Int.cast_add, add_sub_cancel_left]
        congr 2; exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj => by rw [← hL j (le_of_lt hj)]; exact h2 j hj⟩,
          fun ⟨h1, h2⟩ => ⟨h1, fun j hj => by rw [hL j (le_of_lt hj)]; exact h2 j hj⟩⟩
      simp_rw [hrew]
      rw [← ssrwExp_indicator]; unfold ssrwExp; rw [← Finset.mul_sum, mul_div_assoc]
    simp_rw [hinner]
    have hprobAk : ssrwExp k (fun w₁ =>
        if (3 * lam ≤ |(ssrwPos k w₁ : ℝ)| ∧ ∀ j < k, |(ssrwPos j w₁ : ℝ)| < 3 * lam) then (1 : ℝ) else 0) =
        ssrwProb N (A k) := by
      rw [← ssrwExp_indicator]
      have h1 : ssrwExp N (fun w => @ite ℝ (A k w) (Classical.propDecidable _) 1 0) =
          ssrwExp (k + (N - k)) (fun w =>
            if (3 * lam ≤ |(ssrwPos k w : ℝ)| ∧ ∀ j < k, |(ssrwPos j w : ℝ)| < 3 * lam) then (1 : ℝ) else 0) := by
        unfold ssrwExp; rw [hpow]; congr 1
        refine (Fintype.sum_equiv eN _ _ (fun w => ?_)).symm
        have heq : (3 * lam ≤ |(ssrwPos k w : ℝ)| ∧ ∀ j < k, |(ssrwPos j w : ℝ)| < 3 * lam) ↔ A k (eN w) := by
          dsimp only [A]; rw [hpos_eN k w]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj => by rw [hpos_eN j w]; exact h2 j hj⟩,
            fun ⟨h1, h2⟩ => ⟨h1, fun j hj => by rw [← hpos_eN j w]; exact h2 j hj⟩⟩
        by_cases hP : (3 * lam ≤ |(ssrwPos k w : ℝ)| ∧ ∀ j < k, |(ssrwPos j w : ℝ)| < 3 * lam)
        · have hQ : A k (eN w) := heq.mp hP
          have hL : (if 3 * lam ≤ |(ssrwPos k w : ℝ)| ∧ ∀ j < k, |(ssrwPos j w : ℝ)| < 3 * lam then (1 : ℝ) else 0) = 1 :=
            ite_eq_left_iff.mpr fun hn => absurd hP hn
          have hR : (@ite ℝ (A k (eN w)) (Classical.propDecidable _) 1 0) = 1 :=
            (@ite_eq_left_iff _ (A k (eN w)) (Classical.propDecidable _) (1 : ℝ) 0).mpr fun hn => absurd hQ hn
          rw [hL, hR]
        · have hQ : ¬ A k (eN w) := fun h => hP (heq.mpr h)
          have hL : (if 3 * lam ≤ |(ssrwPos k w : ℝ)| ∧ ∀ j < k, |(ssrwPos j w : ℝ)| < 3 * lam then (1 : ℝ) else 0) = 0 :=
            ite_eq_right_iff.mpr fun hp => absurd hp hP
          have hR : (@ite ℝ (A k (eN w)) (Classical.propDecidable _) 1 0) = 0 :=
            (@ite_eq_right_iff _ (A k (eN w)) (Classical.propDecidable _) (1 : ℝ) 0).mpr fun hq => absurd hq hQ
          rw [hL, hR]
      rw [h1, ssrwExp_split_add k (N - k)]
      congr 1; funext w₁
      have hconst : ∀ w₂ : Fin (N - k) → Bool,
          (if (3 * lam ≤ |(ssrwPos k ((ssrwSplitEquiv k (N - k)).symm (w₁, w₂)) : ℝ)| ∧
                ∀ j < k, |(ssrwPos j ((ssrwSplitEquiv k (N - k)).symm (w₁, w₂)) : ℝ)| < 3 * lam)
            then (1 : ℝ) else 0) =
          (if (3 * lam ≤ |(ssrwPos k w₁ : ℝ)| ∧ ∀ j < k, |(ssrwPos j w₁ : ℝ)| < 3 * lam) then (1 : ℝ) else 0) := by
        intro w₂
        have hL : ∀ j ≤ k, ssrwPos j ((ssrwSplitEquiv k (N - k)).symm (w₁, w₂)) = ssrwPos j w₁ := by
          intro j hj; rw [ssrwPos_split_left hj]; simp
        rw [hL k le_rfl]
        congr 1; exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj => by rw [← hL j (le_of_lt hj)]; exact h2 j hj⟩,
          fun ⟨h1, h2⟩ => ⟨h1, fun j hj => by rw [hL j (le_of_lt hj)]; exact h2 j hj⟩⟩
      simp_rw [hconst]; unfold ssrwExp
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
    have hfactor : ssrwExp k (fun w₁ =>
        (if (3 * lam ≤ |(ssrwPos k w₁ : ℝ)| ∧ ∀ j < k, |(ssrwPos j w₁ : ℝ)| < 3 * lam) then (1 : ℝ) else 0) *
          ssrwProb (N - k) (fun w₂ => lam ≤ |(ssrwPos (N - k) w₂ : ℝ)|)) =
        ssrwProb N (A k) * ssrwProb (N - k) (fun w₂ => lam ≤ |(ssrwPos (N - k) w₂ : ℝ)|) := by
      rw [← hprobAk]; unfold ssrwExp; rw [← Finset.sum_mul, mul_div_right_comm]
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left (hM (N - k) (by omega)) (ssrwProb_nonneg N (A k))
  have hsum_A_le1 : ∑ k ∈ Finset.Icc 1 N, ssrwProb N (A k) ≤ 1 := by
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ)
        (fun k => (Finset.univ : Finset (Fin N → Bool)).filter (A k)) := by
      intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro w h1 h2
      have hA1 := (Finset.mem_filter.mp h1).2; have hA2 := (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hA1.1, hA2.2 k₁ hlt]
      · linarith [hA2.1, hA1.2 k₂ hgt]
    unfold ssrwProb; rw [← Finset.sum_div, div_le_one (by positivity)]
    rw [← Nat.cast_sum]
    have hcard : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hnat : ∑ k ∈ Finset.Icc 1 N, ((Finset.univ : Finset (Fin N → Bool)).filter (A k)).card ≤ 2 ^ N := by
      rw [← Finset.card_biUnion hdisj, ← hcard]; exact Finset.card_le_card (Finset.subset_univ _)
    have hfeq : ∑ k ∈ Finset.Icc 1 N, (@Finset.filter _ (A k) (Classical.decPred _) Finset.univ).card =
        ∑ k ∈ Finset.Icc 1 N, ((Finset.univ : Finset (Fin N → Bool)).filter (A k)).card :=
      Finset.sum_congr rfl fun k _ => congrArg Finset.card (by ext; simp)
    rw [← hfeq] at hnat
    have hR : ((∑ k ∈ Finset.Icc 1 N, (@Finset.filter _ (A k) (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) ≤
        ((2 ^ N : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hR
  have hsum_bd : ∑ k ∈ Finset.Icc 1 N,
      ssrwExp N (fun w => (if A k w then (1 : ℝ) else 0) *
        (if lam ≤ |((ssrwPos N w : ℝ) - (ssrwPos k w : ℝ))| then (1 : ℝ) else 0)) ≤
      2 * Real.exp (-(lam ^ 2 / (2 * (N : ℝ)))) := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 N, ssrwProb N (A k) * (2 * Real.exp (-(lam ^ 2 / (2 * (N : ℝ))))) :=
          Finset.sum_le_sum hfac
      _ = (∑ k ∈ Finset.Icc 1 N, ssrwProb N (A k)) * (2 * Real.exp (-(lam ^ 2 / (2 * (N : ℝ))))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (2 * Real.exp (-(lam ^ 2 / (2 * (N : ℝ))))) :=
          mul_le_mul_of_nonneg_right hsum_A_le1 (by positivity)
      _ = 2 * Real.exp (-(lam ^ 2 / (2 * (N : ℝ)))) := one_mul _
  have hN_bd := hM N le_rfl
  have hexp_eq : lam ^ 2 / (2 * (N : ℝ)) = Λ ^ 2 / (18 * (N : ℝ)) := by dsimp only [lam]; ring
  rw [hexp_eq] at hN_bd hsum_bd
  have h4 : (4 : ℝ) * Real.exp (-(Λ ^ 2 / (18 * (N : ℝ)))) ≤ 6 * Real.exp (-(Λ ^ 2 / (18 * (N : ℝ)))) := by
    linarith [Real.exp_pos (-(Λ ^ 2 / (18 * (N : ℝ))))]
  linarith

/-! #### Elementary 1D De Moivre–Laplace Berry–Esseen for `ssrwProb` -/

/-- Exact cubic error bound for `Real.log (1 + u)` on `|u| ≤ 1 / 2`. -/
private theorem abs_log_one_add_sub_quad_le_rf {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ |u| ^ 3 := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2 / 2)
  have hdf : ∀ x : ℝ, -(1 / 2 : ℝ) ≤ x → HasDerivAt f (x ^ 2 / (1 + x)) x := by
    intro x hx
    have hpos : 0 < 1 + x := by linarith
    have hlog : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((1 + x)⁻¹) x := by
      have h := ((hasDerivAt_id x).const_add 1).log (ne_of_gt hpos)
      rwa [one_div] at h
    have hq : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) (1 - x) x := by
      have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      have h1 := (hasDerivAt_id x).sub (hp.div_const 2)
      have hrew : (1 : ℝ) - 2 * x / 2 = 1 - x := by ring
      rwa [hrew] at h1
    have hsub := hlog.sub hq
    have hrew : (1 + x)⁻¹ - (1 - x) = x ^ 2 / (1 + x) := by
      rw [inv_eq_one_div]; field_simp [ne_of_gt hpos]; ring
    rwa [hrew] at hsub
  have hf0 : f 0 = 0 := by simp [f]
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu ⊢
    have hlo : 0 ≤ f u := by
      have hmono : MonotoneOn f (Set.Icc 0 u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        · exact fun x hx => (hdf x (by linarith [hx.1])).continuousAt.continuousWithinAt
        · intro x hx; rw [interior_Icc] at hx
          exact (hdf x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          rw [(hdf x (by linarith [hx.1])).deriv]; exact div_nonneg (sq_nonneg x) (by linarith [hx.1])
      have := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0; rwa [hf0] at this
    have hhi : f u ≤ u ^ 3 := by
      let g : ℝ → ℝ := fun x => x ^ 3 - f x
      have hdg : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (3 * x ^ 2 - x ^ 2 / (1 + x)) x := by
        intro x hx
        have hp : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
        exact hp.sub (hdf x (by linarith))
      have hmono : MonotoneOn g (Set.Icc 0 u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        · exact fun x hx => (hdg x hx.1).continuousAt.continuousWithinAt
        · intro x hx; rw [interior_Icc] at hx
          exact (hdg x (le_of_lt hx.1)).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          rw [(hdg x (le_of_lt hx.1)).deriv]
          have hdiv : x ^ 2 / (1 + x) ≤ x ^ 2 := div_le_self (sq_nonneg x) (by linarith [hx.1])
          nlinarith [sq_nonneg x]
      have hge := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
      have hg0 : g 0 = 0 := by simp [g, hf0]
      dsimp only [g] at hge hg0; linarith
    dsimp only [f] at hlo hhi
    exact abs_le.mpr ⟨by linarith [pow_nonneg hu0 3], hhi⟩
  · rw [abs_of_neg hu0] at hu ⊢
    have hu_le0 : u ≤ 0 := le_of_lt hu0
    have hhi : f u ≤ 0 := by
      have hmono : MonotoneOn f (Set.Icc u 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc u 0)
        · exact fun x hx => (hdf x (by linarith [hx.1, hu])).continuousAt.continuousWithinAt
        · intro x hx; rw [interior_Icc] at hx
          exact (hdf x (by linarith [hx.1, hu])).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          have hxm : -(1 / 2 : ℝ) ≤ x := by linarith [hx.1, hu]
          rw [(hdf x hxm).deriv]; exact div_nonneg (sq_nonneg x) (by linarith)
      have := hmono ⟨le_rfl, hu_le0⟩ ⟨hu_le0, le_rfl⟩ hu_le0; rwa [hf0] at this
    have hlo : -((-u) ^ 3) ≤ f u := by
      let g : ℝ → ℝ := fun x => f x - x ^ 3
      have hdg : ∀ x : ℝ, -(1 / 2 : ℝ) ≤ x → HasDerivAt g (x ^ 2 / (1 + x) - 3 * x ^ 2) x := by
        intro x hx
        have hp : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
        exact (hdf x hx).sub hp
      have hanti : AntitoneOn g (Set.Icc u 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc u 0)
        · exact fun x hx => (hdg x (by linarith [hx.1, hu])).continuousAt.continuousWithinAt
        · intro x hx; rw [interior_Icc] at hx
          exact (hdg x (by linarith [hx.1, hu])).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          have hxm : -(1 / 2 : ℝ) ≤ x := by linarith [hx.1, hu]
          rw [(hdg x hxm).deriv]
          have hdiv : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
            rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg x]
          nlinarith [sq_nonneg x]
      have hge := hanti ⟨le_rfl, hu_le0⟩ ⟨hu_le0, le_rfl⟩ hu_le0
      have hg0 : g 0 = 0 := by simp [g, hf0]
      dsimp only [g] at hge hg0
      have hneg3 : -((-u) ^ 3) = u ^ 3 := by ring
      linarith
    dsimp only [f] at hlo hhi
    exact abs_le.mpr ⟨hlo, by linarith [pow_nonneg (show 0 ≤ -u by linarith) 3]⟩

private theorem abs_exp_sub_one_le_two_abs_rf {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have hlo : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx ⊢
    have hhi : Real.exp x ≤ 1 + 2 * x := by
      have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos x))
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      have h3 : Real.exp x ≤ 1 / (1 - x) := (le_div_iff₀ (by linarith)).mpr (by linarith)
      have h4 : 1 / (1 - x) ≤ 1 + 2 * x := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_of_neg hx0] at hx ⊢
    have hhi : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (le_of_lt hx0)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Elementary bound `Real.log m ≤ 4 * √(√m)` for all `m ≥ 1`. -/
private theorem log_le_four_sqrt_sqrt_rf {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hx0 : 0 ≤ x := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith : 0 < x)))
  rw [Real.log_sqrt (Real.sqrt_nonneg x), Real.log_sqrt hx0] at h1
  linarith

/-- Monotonicity Riemann-sum sandwich for `gaussianCDF` on `[0, K * h]` (`h > 0`). -/
private theorem gaussianCDF_riemann_sandwich_rf {h : ℝ} (hh : 0 < h) (K : ℕ) :
    h * ∑ r ∈ Finset.Icc 1 K, gaussianPDF ((r : ℝ) * h) ≤ gaussianCDF ((K : ℝ) * h) - 1 / 2 ∧
      gaussianCDF ((K : ℝ) * h) - 1 / 2 ≤
        h * gaussianPDF 0 + h * ∑ r ∈ Finset.Icc 1 K, gaussianPDF ((r : ℝ) * h) := by
  have hanti : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → gaussianPDF b ≤ gaussianPDF a := by
    intro a b ha hab; unfold gaussianPDF
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hstep : ∀ r : ℕ, h * gaussianPDF (((r + 1 : ℕ) : ℝ) * h) ≤
      gaussianCDF (((r + 1 : ℕ) : ℝ) * h) - gaussianCDF ((r : ℝ) * h) ∧
      gaussianCDF (((r + 1 : ℕ) : ℝ) * h) - gaussianCDF ((r : ℝ) * h) ≤
        h * gaussianPDF ((r : ℝ) * h) := by
    intro r
    have hlt : (r : ℝ) * h < ((r + 1 : ℕ) : ℝ) * h := by push_cast; linarith
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope gaussianCDF gaussianPDF hlt
      (gaussianCDF_continuous.continuousOn) (fun x _ => hasDerivAt_gaussianCDF x)
    have hdiff : ((r + 1 : ℕ) : ℝ) * h - (r : ℝ) * h = h := by push_cast; ring
    rw [hdiff, eq_div_iff (ne_of_gt hh)] at hmv
    have hlo := hanti (le_of_lt (lt_of_le_of_lt (by positivity) hξ.1)) (le_of_lt hξ.2)
    have hhi := hanti (by positivity) (le_of_lt hξ.1)
    constructor <;> nlinarith
  have htel : ∀ M : ℕ, ∑ r ∈ Finset.range M,
      (gaussianCDF (((r + 1 : ℕ) : ℝ) * h) - gaussianCDF ((r : ℝ) * h)) =
      gaussianCDF ((M : ℝ) * h) - 1 / 2 := by
    intro M; induction M with
    | zero => simp [gaussianCDF_zero]
    | succ M ih => rw [Finset.sum_range_succ, ih]; ring
  have hshift : ∀ M : ℕ, ∑ r ∈ Finset.range M, gaussianPDF (((r + 1 : ℕ) : ℝ) * h) =
      ∑ r ∈ Finset.Icc 1 M, gaussianPDF ((r : ℝ) * h) := by
    intro M
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro r hr; exact Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Finset.mem_range.mp hr)⟩
    · intro r₁ _ r₂ _ heq; dsimp only at heq; omega
    · intro r hr; rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
      exact ⟨r - 1, Finset.mem_range.mpr (by omega), by dsimp; omega⟩
    · intro _ _; rfl
  constructor
  · rw [← htel K, ← hshift K, Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => (hstep r).1
  · rw [← htel K]
    calc ∑ r ∈ Finset.range K, (gaussianCDF (((r + 1 : ℕ) : ℝ) * h) - gaussianCDF ((r : ℝ) * h))
        ≤ ∑ r ∈ Finset.range K, h * gaussianPDF ((r : ℝ) * h) := Finset.sum_le_sum fun r _ => (hstep r).2
      _ = h * ∑ r ∈ Finset.range K, gaussianPDF ((r : ℝ) * h) := (Finset.mul_sum _ _ _).symm
      _ ≤ h * gaussianPDF 0 + h * ∑ r ∈ Finset.Icc 1 K, gaussianPDF ((r : ℝ) * h) := by
          cases K with
          | zero => simp [le_of_lt (mul_pos hh (gaussianPDF_pos 0))]
          | succ K' =>
              rw [Finset.sum_range_succ']
              simp only [Nat.cast_zero, zero_mul]
              rw [hshift K']
              have hsub : ∑ r ∈ Finset.Icc 1 K', gaussianPDF ((r : ℝ) * h) ≤
                  ∑ r ∈ Finset.Icc 1 (K' + 1), gaussianPDF ((r : ℝ) * h) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
                  (fun _ _ _ => le_of_lt (gaussianPDF_pos _))
              nlinarith

/-- Exact probability of `{W_{2m} ≤ t √(2m)}` for `t ≥ 0` in terms of central binomial terms `p_r`. -/
private theorem ssrwProb_even_nonneg_eq_rf (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let p : ℕ → ℝ := fun r => ((Nat.choose (2 * m) (m + r) : ℕ) : ℝ) / (4 : ℝ) ^ m
    ssrwProb (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) ≤ t * Real.sqrt (2 * (m : ℝ))) =
      (1 + p 0) / 2 + ∑ r ∈ Finset.Icc 1 (min ⌊t * Real.sqrt (2 * (m : ℝ)) / 2⌋₊ m), p r := by
  intro p
  have h2pow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
  have hsum_bin : ∑ k ∈ Finset.range (2 * m + 1), ((Nat.choose (2 * m) k : ℕ) : ℝ) / (4 : ℝ) ^ m = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat, h2pow,
      div_self (by positivity)]
  have hsym_p : ∀ r ∈ Finset.Icc 1 m,
      ((Nat.choose (2 * m) (m - r) : ℕ) : ℝ) / (4 : ℝ) ^ m = p r := by
    intro r hr; rcases Finset.mem_Icc.mp hr with ⟨_, hrm⟩
    dsimp only [p]; congr 2
    rw [← Nat.choose_symm (by omega : m - r ≤ 2 * m)]; congr 1; omega
  have hsplit_all : p 0 + 2 * ∑ r ∈ Finset.Icc 1 m, p r = 1 := by
    have hpart : Finset.range (2 * m + 1) =
        {m} ∪ ((Finset.Icc 1 m).image (fun r => m - r) ∪ (Finset.Icc 1 m).image (fun r => m + r)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
      constructor
      · intro hk
        rcases lt_trichotomy k m with hlt | rfl | hgt
        · right; left; exact ⟨m - k, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; right; exact ⟨k - m, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨r, ⟨_, _⟩, rfl⟩ | ⟨r, ⟨_, _⟩, rfl⟩) <;> omega
    have hd1 : Disjoint ({m} : Finset ℕ) ((Finset.Icc 1 m).image (fun r => m - r) ∪ (Finset.Icc 1 m).image (fun r => m + r)) := by
      rw [Finset.disjoint_singleton_left]; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
      exact ⟨fun r ⟨_, _⟩ h => by omega, fun r ⟨_, _⟩ h => by omega⟩
    have hd2 : Disjoint ((Finset.Icc 1 m).image (fun r => m - r)) ((Finset.Icc 1 m).image (fun r => m + r)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      rcases Finset.mem_image.mp h1 with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨r₂, hr₂, heq⟩
      have := (Finset.mem_Icc.mp hr₁).1; have := (Finset.mem_Icc.mp hr₂).1; omega
    have hs1 : ∑ k ∈ (Finset.Icc 1 m).image (fun r => m - r), ((Nat.choose (2 * m) k : ℕ) : ℝ) / (4 : ℝ) ^ m =
        ∑ r ∈ Finset.Icc 1 m, p r := by
      rw [Finset.sum_image (by
        intro r₁ h1 r₂ h2 heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at h1 h2; dsimp only at heq; omega)]
      exact Finset.sum_congr rfl hsym_p
    have hs2 : ∑ k ∈ (Finset.Icc 1 m).image (fun r => m + r), ((Nat.choose (2 * m) k : ℕ) : ℝ) / (4 : ℝ) ^ m =
        ∑ r ∈ Finset.Icc 1 m, p r := by
      rw [Finset.sum_image (by intro r₁ _ r₂ _ heq; dsimp only at heq; omega)]
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, hs1, hs2] at hsum_bin
    have hp0 : p 0 = ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m := by dsimp only [p]; simp
    linarith
  set K' : ℕ := min ⌊t * Real.sqrt (2 * (m : ℝ)) / 2⌋₊ m
  have hprob_sum : ssrwProb (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) ≤ t * Real.sqrt (2 * (m : ℝ))) =
      ∑ k ∈ Finset.range (m + K' + 1), ((Nat.choose (2 * m) k : ℕ) : ℝ) / (4 : ℝ) ^ m := by
    unfold ssrwProb; rw [h2pow, ← Finset.sum_div, ← Nat.cast_sum]
    congr 2
    have hpart : (Finset.univ : Finset (Fin (2 * m) → Bool)).filter
        (fun w => (ssrwPos (2 * m) w : ℝ) ≤ t * Real.sqrt (2 * (m : ℝ))) =
        (Finset.range (m + K' + 1)).biUnion (fun k =>
          (Finset.univ : Finset (Fin (2 * m) → Bool)).filter
            (fun w => ((Finset.univ : Finset (Fin (2 * m))).filter (fun i => w i = true)).card = k)) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
      set c := ((Finset.univ : Finset (Fin (2 * m))).filter (fun i => w i = true)).card
      have hc_le : c ≤ 2 * m := by
        calc c ≤ (Finset.univ : Finset (Fin (2 * m))).card := Finset.card_filter_le _ _
          _ = 2 * m := by rw [Finset.card_univ, Fintype.card_fin]
      have hW : (ssrwPos (2 * m) w : ℝ) = 2 * (c : ℝ) - 2 * (m : ℝ) := by
        have h := ssrwPos_eq_two_mul_card_sub w
        exact_mod_cast (show ssrwPos (2 * m) w = 2 * (c : ℤ) - 2 * (m : ℤ) by omega)
      rw [hW]
      constructor
      · intro hle
        refine ⟨c, ?_, rfl⟩
        by_cases hcm : c ≤ m
        · omega
        · have hsub : ((c - m : ℕ) : ℝ) ≤ t * Real.sqrt (2 * (m : ℝ)) / 2 := by
            have hcast : ((c - m : ℕ) : ℝ) = (c : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
            linarith
          have hfl : c - m ≤ ⌊t * Real.sqrt (2 * (m : ℝ)) / 2⌋₊ := Nat.le_floor hsub
          have hmin : c - m ≤ K' := le_min hfl (by omega)
          omega
      · rintro ⟨k, hk, rfl⟩
        have h1 : (c : ℝ) - (m : ℝ) ≤ (K' : ℝ) := by
          have : c ≤ m + K' := by omega
          have hR : (c : ℝ) ≤ (m : ℝ) + (K' : ℝ) := by exact_mod_cast this
          linarith
        have h2 : (K' : ℝ) ≤ t * Real.sqrt (2 * (m : ℝ)) / 2 :=
          le_trans (Nat.cast_le.mpr (min_le_left _ _)) (Nat.floor_le (by positivity))
        linarith
    have hdisj : Set.PairwiseDisjoint (Finset.range (m + K' + 1) : Set ℕ)
        (fun k => (Finset.univ : Finset (Fin (2 * m) → Bool)).filter
          (fun w => ((Finset.univ : Finset (Fin (2 * m))).filter (fun i => w i = true)).card = k)) := by
      intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro w h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl fun k _ => ssrw_card_eq_choose (2 * m) k
  rw [hprob_sum]
  have hpartK : Finset.range (m + K' + 1) =
      {m} ∪ ((Finset.Icc 1 m).image (fun r => m - r) ∪ (Finset.Icc 1 K').image (fun r => m + r)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hk
      rcases lt_trichotomy k m with hlt | rfl | hgt
      · right; left; exact ⟨m - k, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; right; exact ⟨k - m, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨r, ⟨_, _⟩, rfl⟩ | ⟨r, ⟨_, _⟩, rfl⟩) <;> omega
  have hd1 : Disjoint ({m} : Finset ℕ) ((Finset.Icc 1 m).image (fun r => m - r) ∪ (Finset.Icc 1 K').image (fun r => m + r)) := by
    rw [Finset.disjoint_singleton_left]; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
    exact ⟨fun r ⟨_, _⟩ h => by omega, fun r ⟨_, _⟩ h => by omega⟩
  have hd2 : Disjoint ((Finset.Icc 1 m).image (fun r => m - r)) ((Finset.Icc 1 K').image (fun r => m + r)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    rcases Finset.mem_image.mp h1 with ⟨r₁, hr₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨r₂, hr₂, heq⟩
    have := (Finset.mem_Icc.mp hr₁).1; have := (Finset.mem_Icc.mp hr₂).1; omega
  have hs1 : ∑ k ∈ (Finset.Icc 1 m).image (fun r => m - r), ((Nat.choose (2 * m) k : ℕ) : ℝ) / (4 : ℝ) ^ m =
      ∑ r ∈ Finset.Icc 1 m, p r := by
    rw [Finset.sum_image (by
      intro r₁ h1 r₂ h2 heq
      simp only [Finset.mem_coe, Finset.mem_Icc] at h1 h2; dsimp only at heq; omega)]
    exact Finset.sum_congr rfl hsym_p
  have hs2 : ∑ k ∈ (Finset.Icc 1 K').image (fun r => m + r), ((Nat.choose (2 * m) k : ℕ) : ℝ) / (4 : ℝ) ^ m =
      ∑ r ∈ Finset.Icc 1 K', p r := by
    rw [Finset.sum_image (by intro r₁ _ r₂ _ heq; dsimp only at heq; omega)]
  rw [hpartK, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, hs1, hs2]
  have hp0 : p 0 = ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m := by dsimp only [p]; simp
  linarith

private theorem central_binom_eq_two_syrSumProb_rf {m : ℕ} (hm : 1 ≤ m) :
    ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m = 2 * syrSumProb m (2 * m) := by
  have hnat : Nat.choose (2 * m) m = 2 * Nat.choose (2 * m - 1) (m - 1) := by
    have h1 : Nat.choose (2 * m) m = Nat.choose (2 * m - 1) (m - 1) + Nat.choose (2 * m - 1) m := by
      have := Nat.choose_succ_succ (2 * m - 1) (m - 1)
      simp only [Nat.succ_eq_add_one] at this
      rwa [show 2 * m - 1 + 1 = 2 * m by omega, show m - 1 + 1 = m by omega] at this
    have hsym : Nat.choose (2 * m - 1) m = Nat.choose (2 * m - 1) (m - 1) := by
      rw [← Nat.choose_symm (show m ≤ 2 * m - 1 by omega)]; congr 1; omega
    omega
  unfold syrSumProb
  simp only [show m ≠ 0 by omega, show ¬ (2 * m < m) by omega, ↓reduceIte]
  have hR : ((Nat.choose (2 * m) m : ℕ) : ℝ) = 2 * ((Nat.choose (2 * m - 1) (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hpow : (1 / 2 : ℝ) ^ (2 * m) = 1 / (4 : ℝ) ^ m := by
    rw [pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, one_div_pow]
  rw [hR, hpow]; ring

private theorem ssrw_binom_step_rf (m j : ℕ) (hjm : j < m) :
    ((Nat.choose (2 * m) (m + j + 1) : ℕ) : ℝ) / (4 : ℝ) ^ m =
      (((m - j : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ)) * (((Nat.choose (2 * m) (m + j) : ℕ) : ℝ) / (4 : ℝ) ^ m) := by
  have hnat : (m + j + 1) * Nat.choose (2 * m) (m + j + 1) = (m - j) * Nat.choose (2 * m) (m + j) := by
    have h2 := Nat.choose_succ_right_eq (2 * m) (m + j)
    have hsub : 2 * m - (m + j) = m - j := by omega
    rw [hsub] at h2; linarith
  have hR : ((m + j + 1 : ℕ) : ℝ) * ((Nat.choose (2 * m) (m + j + 1) : ℕ) : ℝ) =
      ((m - j : ℕ) : ℝ) * ((Nat.choose (2 * m) (m + j) : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  have hmul := congrArg (· * (4 : ℝ) ^ m) hR
  linarith

/-- Peak ratio bound for `p 0 / (h * φ 0)` derived directly from `syrSumProb_peak_bounds`. -/
private theorem ssrw_peak_ratio_rf {m : ℕ} (hm : 1 ≤ m) :
    let h : ℝ := Real.sqrt (2 / (m : ℝ))
    let p0 : ℝ := ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m
    p0 / (h * gaussianPDF 0) ≤ 1 ∧ 1 - 1 / (2 * (m : ℝ)) ≤ p0 / (h * gaussianPDF 0) := by
  intro h p0
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp0_eq : p0 = 2 * syrSumProb m (2 * m) := central_binom_eq_two_syrSumProb_rf hm
  have hpk := syrSumProb_peak_bounds hm
  have hhφ0 : h * gaussianPDF 0 = 2 / Real.sqrt (4 * Real.pi * (m : ℝ)) := by
    unfold gaussianPDF; dsimp only [h]
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, mul_one]
    have h1 : Real.sqrt (2 / (m : ℝ)) * (1 / Real.sqrt (2 * Real.pi)) =
        Real.sqrt (2 / (m : ℝ)) / Real.sqrt (2 * Real.pi) := by ring
    rw [h1]
    have hsq : (Real.sqrt (2 / (m : ℝ)) / Real.sqrt (2 * Real.pi)) ^ 2 =
        (2 / Real.sqrt (4 * Real.pi * (m : ℝ))) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by have := Real.pi_pos; positivity),
        Real.sq_sqrt (by have := Real.pi_pos; positivity)]
      field_simp [ne_of_gt hm_pos, ne_of_gt Real.pi_pos]; ring
    have hrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (by have := Real.pi_pos; positivity), Real.sqrt_sq (by have := Real.pi_pos; positivity)] at hrt
  have hhφ0_pos : 0 < h * gaussianPDF 0 := mul_pos (Real.sqrt_pos.mpr (by positivity)) (gaussianPDF_pos 0)
  constructor
  · rw [div_le_one hhφ0_pos, hp0_eq, hhφ0]
    have h2 : 2 * (1 / Real.sqrt (4 * Real.pi * (m : ℝ))) = 2 / Real.sqrt (4 * Real.pi * (m : ℝ)) := by ring
    linarith [hpk.2]
  · have h1 : Real.sqrt ((m : ℝ) / ((m : ℝ) + 1 / 2)) ≤ p0 / (h * gaussianPDF 0) := by
      rw [hp0_eq, hhφ0, le_div_iff₀ (by have := Real.pi_pos; positivity)]
      have hrew : Real.sqrt ((m : ℝ) / ((m : ℝ) + 1 / 2)) * (2 / Real.sqrt (4 * Real.pi * (m : ℝ))) =
          2 / Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) := by
        have hsq : (Real.sqrt ((m : ℝ) / ((m : ℝ) + 1 / 2)) * (2 / Real.sqrt (4 * Real.pi * (m : ℝ)))) ^ 2 =
            (2 / Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2))) ^ 2 := by
          rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by have := Real.pi_pos; positivity),
            Real.sq_sqrt (by have := Real.pi_pos; positivity)]
          field_simp [ne_of_gt hm_pos, ne_of_gt Real.pi_pos]
        have hrt := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (by have := Real.pi_pos; positivity), Real.sqrt_sq (by have := Real.pi_pos; positivity)] at hrt
      rw [hrew]
      have h2 : 2 * (1 / Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2))) = 2 / Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) := by ring
      linarith [hpk.1]
    have h2 : 1 - 1 / (2 * (m : ℝ)) ≤ Real.sqrt ((m : ℝ) / ((m : ℝ) + 1 / 2)) := by
      have hsq : (1 - 1 / (2 * (m : ℝ))) ^ 2 ≤ (m : ℝ) / ((m : ℝ) + 1 / 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hrew : (1 - 1 / (2 * (m : ℝ))) ^ 2 * ((m : ℝ) + 1 / 2) =
            (m : ℝ) - (1 / 2 + 1 / (4 * (m : ℝ)) - 1 / (8 * (m : ℝ) ^ 2)) := by
          field_simp [ne_of_gt hm_pos]; ring
        have h18 : 1 / (8 * (m : ℝ) ^ 2) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have h14 : 0 ≤ 1 / (4 * (m : ℝ)) := by positivity
        linarith
      have hrt := Real.sqrt_le_sqrt hsq
      have hnn : 0 ≤ 1 - 1 / (2 * (m : ℝ)) := by
        have : 1 / (2 * (m : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      rwa [Real.sqrt_sq hnn] at hrt
    linarith

/-- Log-ratio telescoping error bound for central binomial weights on `0 ≤ r ≤ ⌊√(m log m)⌋₊`. -/
private theorem ssrw_log_ratio_err_rf {m : ℕ} (hm : 10000 ≤ m) {r : ℕ}
    (hr : r ≤ ⌊Real.sqrt ((m : ℝ) * Real.log (m : ℝ))⌋₊) :
    let h : ℝ := Real.sqrt (2 / (m : ℝ))
    let p : ℕ → ℝ := fun k => ((Nat.choose (2 * m) (m + k) : ℕ) : ℝ) / (4 : ℝ) ^ m
    |Real.log (p r / p 0) + ((r : ℝ) * h) ^ 2 / 2| ≤ 34 / Real.sqrt (m : ℝ) := by
  intro h p
  have hmR : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hrtm_ge100 : (100 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have := Real.sqrt_le_sqrt hmR; rwa [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := by linarith
  have hlog_le : Real.log (m : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (m : ℝ)) := log_le_four_sqrt_sqrt_rf (by linarith)
  have hlog_ge0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith)
  have hlog_sq_le : (Real.log (m : ℝ)) ^ 2 ≤ 16 * Real.sqrt (m : ℝ) := by
    calc (Real.log (m : ℝ)) ^ 2 ≤ (4 * Real.sqrt (Real.sqrt (m : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hlog_ge0 hlog_le 2
      _ = 16 * (Real.sqrt (Real.sqrt (m : ℝ))) ^ 2 := by ring
      _ = 16 * Real.sqrt (m : ℝ) := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hrR : (r : ℝ) ≤ Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) :=
    le_trans (Nat.cast_le.mpr hr) (Nat.floor_le (by positivity))
  have hr_sq : (r : ℝ) ^ 2 ≤ (m : ℝ) * Real.log (m : ℝ) := by
    calc (r : ℝ) ^ 2 ≤ (Real.sqrt ((m : ℝ) * Real.log (m : ℝ))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg r) hrR 2
      _ = (m : ℝ) * Real.log (m : ℝ) := Real.sq_sqrt (by positivity)
  have hr_le_quarter : (r : ℝ) ≤ (m : ℝ) / 4 := by
    have hsq : (r : ℝ) ^ 2 ≤ ((m : ℝ) / 4) ^ 2 := by
      have h1 : Real.sqrt (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.sq_sqrt (le_of_lt hm_pos)])
      have hlog_le_m : Real.log (m : ℝ) ≤ (m : ℝ) / 16 := by nlinarith [Real.sq_sqrt (le_of_lt hm_pos)]
      nlinarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Nat.cast_nonneg r), Real.sqrt_sq (by linarith)] at this
  have hrm : r < m := by
    have : (r : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast this
  have hpr_pos : ∀ k ≤ r, 0 < p k := by
    intro k hk; dsimp only [p]
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
  have hlog_tel : Real.log (p r / p 0) =
      ∑ j ∈ Finset.range r, (Real.log (1 - (j : ℝ) / (m : ℝ)) - Real.log (1 + ((j + 1 : ℕ) : ℝ) / (m : ℝ))) := by
    have hstep_log : ∀ j < r, Real.log (p (j + 1)) - Real.log (p j) =
        Real.log (1 - (j : ℝ) / (m : ℝ)) - Real.log (1 + ((j + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      intro j hj
      have hrat := ssrw_binom_step_rf m j (by omega)
      have hj_pos : 0 < p j := hpr_pos j (le_of_lt hj)
      have h1 : (((m - j : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ)) =
          (1 - (j : ℝ) / (m : ℝ)) / (1 + ((j + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        rw [Nat.cast_sub (by omega : j ≤ m)]; push_cast
        field_simp [ne_of_gt hm_pos]; ring
      have hnum_pos : 0 < 1 - (j : ℝ) / (m : ℝ) := by
        have : (j : ℝ) < (m : ℝ) := by exact_mod_cast (show j < m by omega)
        rw [sub_pos, div_lt_one hm_pos]; exact this
      have hden_pos : 0 < 1 + ((j + 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
      have hlog : Real.log (p (j + 1)) =
          Real.log ((1 - (j : ℝ) / (m : ℝ)) / (1 + ((j + 1 : ℕ) : ℝ) / (m : ℝ))) + Real.log (p j) := by
        have hp_step : p (j + 1) = ((1 - (j : ℝ) / (m : ℝ)) / (1 + ((j + 1 : ℕ) : ℝ) / (m : ℝ))) * p j := by
          dsimp only [p]; rw [← h1, show m + (j + 1) = m + j + 1 by omega]; exact hrat
        rw [hp_step, Real.log_mul (ne_of_gt (div_pos hnum_pos hden_pos)) (ne_of_gt hj_pos)]
      rw [hlog, add_sub_cancel_right, Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos)]
    have hsum_tel : ∀ k ≤ r, ∑ j ∈ Finset.range k, (Real.log (p (j + 1)) - Real.log (p j)) =
        Real.log (p k) - Real.log (p 0) := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih (by omega)]; ring
    rw [Real.log_div (ne_of_gt (hpr_pos r le_rfl)) (ne_of_gt (hpr_pos 0 (Nat.zero_le r))), ← hsum_tel r le_rfl]
    exact Finset.sum_congr rfl fun j hj => hstep_log j (Finset.mem_range.mp hj)
  have hmain_sum : ∑ j ∈ Finset.range r, (-((j : ℝ) / (m : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ))) =
      -((r : ℝ) * h) ^ 2 / 2 := by
    have htel : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((((j + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) / (m : ℝ)) =
        (k : ℝ) ^ 2 / (m : ℝ) := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hrew : ∀ j : ℕ, -((j : ℝ) / (m : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ)) =
        -((((j + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) / (m : ℝ)) := by
      intro j; push_cast; ring
    simp_rw [hrew, Finset.sum_neg_distrib, htel]
    dsimp only [h]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hquad_sum : ∑ j ∈ Finset.range r, (((((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 - ((j : ℝ) / (m : ℝ)) ^ 2) / 2) =
      (r : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) := by
    have htel : ∀ k : ℕ, ∑ j ∈ Finset.range k, (((((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 - ((j : ℝ) / (m : ℝ)) ^ 2) / 2) =
        ((k : ℝ) / (m : ℝ)) ^ 2 / 2 := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htel r, div_pow]; ring
  rw [hlog_tel]
  have hsplit : (∑ j ∈ Finset.range r, (Real.log (1 - (j : ℝ) / (m : ℝ)) - Real.log (1 + ((j + 1 : ℕ) : ℝ) / (m : ℝ)))) +
      ((r : ℝ) * h) ^ 2 / 2 =
      (r : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) +
        ∑ j ∈ Finset.range r,
          ((Real.log (1 + (-(j : ℝ) / (m : ℝ))) - (-(j : ℝ) / (m : ℝ) - (-(j : ℝ) / (m : ℝ)) ^ 2 / 2)) -
           (Real.log (1 + ((j + 1 : ℕ) : ℝ) / (m : ℝ)) - (((j + 1 : ℕ) : ℝ) / (m : ℝ) - (((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 2))) := by
    rw [← hquad_sum, ← Finset.sum_add_distrib]
    have hsub : ((r : ℝ) * h) ^ 2 / 2 = -∑ j ∈ Finset.range r, (-((j : ℝ) / (m : ℝ) + ((j + 1 : ℕ) : ℝ) / (m : ℝ))) := by
      linarith only [hmain_sum]
    rw [hsub, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [show (1 : ℝ) + -(j : ℝ) / (m : ℝ) = 1 - (j : ℝ) / (m : ℝ) by ring]; ring
  rw [hsplit]
  have hcubic : |∑ j ∈ Finset.range r,
      ((Real.log (1 + (-(j : ℝ) / (m : ℝ))) - (-(j : ℝ) / (m : ℝ) - (-(j : ℝ) / (m : ℝ)) ^ 2 / 2)) -
       (Real.log (1 + ((j + 1 : ℕ) : ℝ) / (m : ℝ)) - (((j + 1 : ℕ) : ℝ) / (m : ℝ) - (((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 2)))| ≤
      2 * (r : ℝ) ^ 4 / (m : ℝ) ^ 3 := by
    calc _ ≤ ∑ j ∈ Finset.range r,
          |(Real.log (1 + (-(j : ℝ) / (m : ℝ))) - (-(j : ℝ) / (m : ℝ) - (-(j : ℝ) / (m : ℝ)) ^ 2 / 2)) -
           (Real.log (1 + ((j + 1 : ℕ) : ℝ) / (m : ℝ)) - (((j + 1 : ℕ) : ℝ) / (m : ℝ) - (((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 2))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range r, 2 * ((r : ℝ) / (m : ℝ)) ^ 3 := by
          apply Finset.sum_le_sum; intro j hj
          have hjr : j < r := Finset.mem_range.mp hj
          have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hjr
          have hu1 : |-(j : ℝ) / (m : ℝ)| ≤ 1 / 2 := by
            rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos hm_pos, div_le_iff₀ hm_pos]
            have : (j : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (le_of_lt hjr); linarith only [this, hr_le_quarter]
          have hu2 : |((j + 1 : ℕ) : ℝ) / (m : ℝ)| ≤ 1 / 2 := by
            rw [abs_of_nonneg (by positivity), div_le_iff₀ hm_pos]; linarith only [hj1, hr_le_quarter]
          have h1 := abs_log_one_add_sub_quad_le_rf hu1
          have h2 := abs_log_one_add_sub_quad_le_rf hu2
          have ha1 : |-(j : ℝ) / (m : ℝ)| ^ 3 ≤ ((r : ℝ) / (m : ℝ)) ^ 3 := by
            apply pow_le_pow_left₀ (abs_nonneg _) _ 3
            rw [abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos hm_pos]
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hjr)) (le_of_lt hm_pos)
          have ha2 : |((j + 1 : ℕ) : ℝ) / (m : ℝ)| ^ 3 ≤ ((r : ℝ) / (m : ℝ)) ^ 3 := by
            apply pow_le_pow_left₀ (abs_nonneg _) _ 3
            rw [abs_of_nonneg (by positivity)]
            exact div_le_div_of_nonneg_right hj1 (le_of_lt hm_pos)
          have htri := abs_sub
            (Real.log (1 + (-(j : ℝ) / (m : ℝ))) - (-(j : ℝ) / (m : ℝ) - (-(j : ℝ) / (m : ℝ)) ^ 2 / 2))
            (Real.log (1 + ((j + 1 : ℕ) : ℝ) / (m : ℝ)) - (((j + 1 : ℕ) : ℝ) / (m : ℝ) - (((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 2))
          linarith only [htri, h1, h2, ha1, ha2]
      _ = 2 * (r : ℝ) ^ 4 / (m : ℝ) ^ 3 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, div_pow]; ring
  have hq_bd : (r : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2) ≤ 2 / Real.sqrt (m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hrtm_pos]
    have h1 : Real.sqrt (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (by nlinarith only [Real.sq_sqrt (le_of_lt hm_pos), hrtm_ge100])
    have hlog_rt : Real.log (m : ℝ) ≤ 4 * Real.sqrt (m : ℝ) := by linarith only [hlog_le, h1]
    have h2 : (r : ℝ) ^ 2 * Real.sqrt (m : ℝ) ≤ (m : ℝ) * (4 * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) := by
      have := mul_le_mul_of_nonneg_right (le_trans hr_sq (mul_le_mul_of_nonneg_left hlog_rt (le_of_lt hm_pos)))
        (le_of_lt hrtm_pos)
      linarith only [this]
    have hsq := Real.mul_self_sqrt (le_of_lt hm_pos)
    have h3 : (m : ℝ) * (4 * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) = 4 * (m : ℝ) ^ 2 := by nlinarith only [hsq]
    linarith only [h2, h3]
  have hc_bd : 2 * (r : ℝ) ^ 4 / (m : ℝ) ^ 3 ≤ 32 / Real.sqrt (m : ℝ) := by
    have hr4 : (r : ℝ) ^ 4 ≤ (m : ℝ) ^ 2 * (16 * Real.sqrt (m : ℝ)) := by
      calc (r : ℝ) ^ 4 = ((r : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ ((m : ℝ) * Real.log (m : ℝ)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hr_sq 2
        _ = (m : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2 := by ring
        _ ≤ (m : ℝ) ^ 2 * (16 * Real.sqrt (m : ℝ)) := mul_le_mul_of_nonneg_left hlog_sq_le (sq_nonneg _)
    rw [div_le_div_iff₀ (by positivity) hrtm_pos]
    have hsq := Real.mul_self_sqrt (le_of_lt hm_pos)
    have h1 := mul_le_mul_of_nonneg_right hr4 (le_of_lt hrtm_pos)
    have h2 : (m : ℝ) ^ 2 * (16 * Real.sqrt (m : ℝ)) * Real.sqrt (m : ℝ) = 16 * (m : ℝ) ^ 3 := by nlinarith only [hsq]
    linarith only [h1, h2]
  have htri := abs_add_le ((r : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2))
    (∑ j ∈ Finset.range r,
      ((Real.log (1 + (-(j : ℝ) / (m : ℝ))) - (-(j : ℝ) / (m : ℝ) - (-(j : ℝ) / (m : ℝ)) ^ 2 / 2)) -
       (Real.log (1 + ((j + 1 : ℕ) : ℝ) / (m : ℝ)) - (((j + 1 : ℕ) : ℝ) / (m : ℝ) - (((j + 1 : ℕ) : ℝ) / (m : ℝ)) ^ 2 / 2))))
  rw [abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) ^ 2 / (2 * (m : ℝ) ^ 2))] at htri
  have h34 : 2 / Real.sqrt (m : ℝ) + 32 / Real.sqrt (m : ℝ) = 34 / Real.sqrt (m : ℝ) := by ring
  linarith only [htri, hq_bd, hc_bd, hcubic, h34]

/-- Pointwise local CLT for central binomial weights `p_r` on `0 ≤ r ≤ ⌊√(m log m)⌋₊` (`m ≥ 10000`). -/
private theorem ssrw_local_clt_even_rf {m : ℕ} (hm : 10000 ≤ m) {r : ℕ}
    (hr : r ≤ ⌊Real.sqrt ((m : ℝ) * Real.log (m : ℝ))⌋₊) :
    let h : ℝ := Real.sqrt (2 / (m : ℝ))
    let p : ℕ → ℝ := fun k => ((Nat.choose (2 * m) (m + k) : ℕ) : ℝ) / (4 : ℝ) ^ m
    |p r - h * gaussianPDF ((r : ℝ) * h)| ≤ (100 / Real.sqrt (m : ℝ)) * (h * gaussianPDF ((r : ℝ) * h)) := by
  intro h p
  have hmR : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hrtm_ge100 : (100 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have := Real.sqrt_le_sqrt hmR; rwa [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := by linarith
  have hrm : r < m := by
    have hrR : (r : ℝ) ≤ Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) :=
      le_trans (Nat.cast_le.mpr hr) (Nat.floor_le (by positivity))
    have hlog_le : Real.log (m : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (m : ℝ)) := log_le_four_sqrt_sqrt_rf (by linarith)
    have h1 : Real.sqrt (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) :=
      Real.sqrt_le_sqrt (by nlinarith only [Real.sq_sqrt (le_of_lt hm_pos), hrtm_ge100])
    have h4m : 4 * Real.sqrt (m : ℝ) < (m : ℝ) := by nlinarith only [Real.sq_sqrt (le_of_lt hm_pos), hrtm_ge100]
    have hlog_lt : Real.log (m : ℝ) < (m : ℝ) := by linarith only [hlog_le, h1, h4m]
    have hsq : (r : ℝ) ^ 2 < (m : ℝ) ^ 2 := by
      have h2 : (r : ℝ) ^ 2 ≤ (m : ℝ) * Real.log (m : ℝ) := by
        calc (r : ℝ) ^ 2 ≤ (Real.sqrt ((m : ℝ) * Real.log (m : ℝ))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg r) hrR 2
          _ = (m : ℝ) * Real.log (m : ℝ) := Real.sq_sqrt (by positivity)
      nlinarith only [h2, hlog_lt, hm_pos]
    have hltR : (r : ℝ) < (m : ℝ) := by nlinarith only [hsq, Nat.cast_nonneg (α := ℝ) r, hm_pos]
    exact_mod_cast hltR
  have hp0_pos : 0 < p 0 := by
    dsimp only [p]; simp only [add_zero]
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
  have hpr_pos : 0 < p r := by
    dsimp only [p]
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
  have hpk := ssrw_peak_ratio_rf (show 1 ≤ m by omega)
  have hlog_err := ssrw_log_ratio_err_rf hm hr
  dsimp only at hlog_err
  set E_r : ℝ := Real.log (p r / p 0) + ((r : ℝ) * h) ^ 2 / 2
  have hEr_half : |E_r| ≤ 1 / 2 := by
    refine le_trans hlog_err ?_; rw [div_le_iff₀ hrtm_pos]; linarith
  have hexp_Er : |Real.exp E_r - 1| ≤ 68 / Real.sqrt (m : ℝ) := by
    have h1 := abs_exp_sub_one_le_two_abs_rf hEr_half
    have h68 : 2 * (34 / Real.sqrt (m : ℝ)) = 68 / Real.sqrt (m : ℝ) := by ring
    linarith only [h1, hlog_err, h68]
  have hhφ0_pos : 0 < h * gaussianPDF 0 := mul_pos (Real.sqrt_pos.mpr (by positivity)) (gaussianPDF_pos 0)
  have hpr_eq : p r = (p 0 / (h * gaussianPDF 0)) * Real.exp E_r * (h * gaussianPDF ((r : ℝ) * h)) := by
    have hφ_ratio : gaussianPDF ((r : ℝ) * h) = gaussianPDF 0 * Real.exp (-(((r : ℝ) * h) ^ 2 / 2)) := by
      unfold gaussianPDF; simp
    have h1 : p r / p 0 = Real.exp (E_r - ((r : ℝ) * h) ^ 2 / 2) := by
      have : E_r - ((r : ℝ) * h) ^ 2 / 2 = Real.log (p r / p 0) := by dsimp only [E_r]; ring
      rw [this, Real.exp_log (div_pos hpr_pos hp0_pos)]
    have h2 : p r = p 0 * Real.exp E_r * Real.exp (-(((r : ℝ) * h) ^ 2 / 2)) := by
      have hmul := congrArg (p 0 * ·) h1
      rw [mul_div_cancel₀ _ (ne_of_gt hp0_pos), sub_eq_add_neg, Real.exp_add, ← mul_assoc] at hmul
      exact hmul
    rw [hφ_ratio, h2]
    have hne : h * gaussianPDF 0 ≠ 0 := ne_of_gt hhφ0_pos
    calc p 0 * Real.exp E_r * Real.exp (-(((r : ℝ) * h) ^ 2 / 2))
        = p 0 / (h * gaussianPDF 0) * (h * gaussianPDF 0) * Real.exp E_r * Real.exp (-(((r : ℝ) * h) ^ 2 / 2)) := by
          rw [div_mul_cancel₀ _ hne]
      _ = p 0 / (h * gaussianPDF 0) * Real.exp E_r * (h * (gaussianPDF 0 * Real.exp (-(((r : ℝ) * h) ^ 2 / 2)))) := by ring
  set α := p 0 / (h * gaussianPDF 0)
  have hα_le1 : α ≤ 1 := by simpa only [α, p, add_zero] using hpk.1
  have hα_ge : 1 - 1 / (2 * (m : ℝ)) ≤ α := by simpa only [α, p, add_zero] using hpk.2
  have hα_nn : 0 ≤ α := div_nonneg (le_of_lt hp0_pos) (le_of_lt hhφ0_pos)
  have hα_err : |α - 1| ≤ 1 / Real.sqrt (m : ℝ) := by
    have h1 : 1 / (2 * (m : ℝ)) ≤ 1 / Real.sqrt (m : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hrtm_pos]; nlinarith only [Real.sq_sqrt (le_of_lt hm_pos), hrtm_ge100]
    have hinv_pos : 0 < 1 / Real.sqrt (m : ℝ) := div_pos one_pos hrtm_pos
    exact abs_le.mpr ⟨by linarith only [hα_ge, h1], by linarith only [hα_le1, hinv_pos]⟩
  have hprod_err : |α * Real.exp E_r - 1| ≤ 100 / Real.sqrt (m : ℝ) := by
    have hrew : α * Real.exp E_r - 1 = α * (Real.exp E_r - 1) + (α - 1) := by ring
    rw [hrew]
    have htri := abs_add_le (α * (Real.exp E_r - 1)) (α - 1)
    rw [abs_mul, abs_of_nonneg hα_nn] at htri
    have h1 : α * |Real.exp E_r - 1| ≤ 1 * (68 / Real.sqrt (m : ℝ)) :=
      mul_le_mul hα_le1 hexp_Er (abs_nonneg _) zero_le_one
    have h69 : 68 / Real.sqrt (m : ℝ) + 1 / Real.sqrt (m : ℝ) ≤ 100 / Real.sqrt (m : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hrtm_pos)
    linarith only [htri, h1, hα_err, h69]
  have hhφr_pos : 0 < h * gaussianPDF ((r : ℝ) * h) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (gaussianPDF_pos _)
  rw [hpr_eq, show α * Real.exp E_r * (h * gaussianPDF ((r : ℝ) * h)) - h * gaussianPDF ((r : ℝ) * h) =
      (α * Real.exp E_r - 1) * (h * gaussianPDF ((r : ℝ) * h)) by ring,
    abs_mul, abs_of_pos hhφr_pos]
  exact mul_le_mul_of_nonneg_right hprod_err (le_of_lt hhφr_pos)

/-- Even-length 1D Berry–Esseen for `ssrwProb (2 * m)` (`m ≥ 1`, ALL `t : ℝ`). -/
private theorem ssrw_berry_esseen_even_rf {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    |ssrwProb (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) ≤ t * Real.sqrt (2 * (m : ℝ))) - gaussianCDF t| ≤
      300 / Real.sqrt (2 * (m : ℝ)) := by
  by_cases hmlarge : 10000 ≤ m
  · have hnonneg : ∀ u : ℝ, 0 ≤ u →
        |ssrwProb (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) ≤ u * Real.sqrt (2 * (m : ℝ))) - gaussianCDF u| ≤
          100 / Real.sqrt (2 * (m : ℝ)) := by
      intro u hu
      have hmR : (10000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmlarge
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hrtm_ge100 : (100 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        have := Real.sqrt_le_sqrt hmR; rwa [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      have hrtm_pos : 0 < Real.sqrt (m : ℝ) := by linarith
      have hrt2_le2 : Real.sqrt 2 ≤ 2 := by
        have := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)
        rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      have hrt2m : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) := Real.sqrt_mul (by norm_num) _
      set R : ℕ := ⌊Real.sqrt ((m : ℝ) * Real.log (m : ℝ))⌋₊
      set K : ℕ := ⌊u * Real.sqrt (2 * (m : ℝ)) / 2⌋₊
      set h : ℝ := Real.sqrt (2 / (m : ℝ))
      have hh_pos : 0 < h := Real.sqrt_pos.mpr (by positivity)
      have hh_le : h ≤ 2 / Real.sqrt (m : ℝ) := by
        dsimp only [h]; rw [Real.sqrt_div (by norm_num)]; exact div_le_div_of_nonneg_right hrt2_le2 (le_of_lt hrtm_pos)
      have hmul_id : Real.sqrt (2 * (m : ℝ)) / 2 * h = 1 := by
        dsimp only [h]
        have hsq : (Real.sqrt (2 * (m : ℝ)) / 2 * Real.sqrt (2 / (m : ℝ))) ^ 2 = 1 := by
          rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [ne_of_gt hm_pos]
        have hrt := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_one] at hrt
      have hlog_ge8 : 8 ≤ Real.log (m : ℝ) := by
        have he8 : Real.exp 8 ≤ (m : ℝ) := by
          have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
          have hpow : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
          rw [hpow]
          calc (Real.exp 1) ^ 8 ≤ (3 : ℝ) ^ 8 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he1 8
            _ = 6561 := by norm_num
            _ ≤ (m : ℝ) := by linarith
        have := Real.log_le_log (Real.exp_pos 8) he8; rwa [Real.log_exp] at this
      by_cases hKR : K ≤ R
      · have hRm : R ≤ m := by
          have hlog_le : Real.log (m : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (m : ℝ)) := log_le_four_sqrt_sqrt_rf (by linarith)
          have h1 : Real.sqrt (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) :=
            Real.sqrt_le_sqrt (by nlinarith only [Real.sq_sqrt (le_of_lt hm_pos), hrtm_ge100])
          have h4m : 4 * Real.sqrt (m : ℝ) ≤ (m : ℝ) := by nlinarith only [Real.sq_sqrt (le_of_lt hm_pos), hrtm_ge100]
          have hlog_m : Real.log (m : ℝ) ≤ (m : ℝ) := by linarith only [hlog_le, h1, h4m]
          have h2 : (m : ℝ) * Real.log (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hlog_m, hm_pos]
          have h3 : Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) ≤ (m : ℝ) := by
            have := Real.sqrt_le_sqrt h2; rwa [Real.sqrt_sq (le_of_lt hm_pos)] at this
          exact Nat.floor_le_of_le (by exact_mod_cast h3)
        have hminK : min K m = K := min_eq_left (le_trans hKR hRm)
        have heq := ssrwProb_even_nonneg_eq_rf m hu
        dsimp only at heq; rw [hminK] at heq; rw [heq]
        set p : ℕ → ℝ := fun k => ((Nat.choose (2 * m) (m + k) : ℕ) : ℝ) / (4 : ℝ) ^ m
        have hriem := gaussianCDF_riemann_sandwich_rf hh_pos K
        have hsum_hφ_le : h * ∑ r ∈ Finset.Icc 1 K, gaussianPDF ((r : ℝ) * h) ≤ 1 / 2 := by
          have h1 := (gaussianCDF_pos_and_lt_one ((K : ℝ) * h)).2; linarith [hriem.1]
        have hsum_err : |∑ r ∈ Finset.Icc 1 K, p r - h * ∑ r ∈ Finset.Icc 1 K, gaussianPDF ((r : ℝ) * h)| ≤
            50 / Real.sqrt (m : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          calc |∑ r ∈ Finset.Icc 1 K, (p r - h * gaussianPDF ((r : ℝ) * h))|
              ≤ ∑ r ∈ Finset.Icc 1 K, |p r - h * gaussianPDF ((r : ℝ) * h)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ r ∈ Finset.Icc 1 K, (100 / Real.sqrt (m : ℝ)) * (h * gaussianPDF ((r : ℝ) * h)) := by
                apply Finset.sum_le_sum; intro r hr
                exact ssrw_local_clt_even_rf hmlarge (le_trans (Finset.mem_Icc.mp hr).2 hKR)
            _ = (100 / Real.sqrt (m : ℝ)) * (h * ∑ r ∈ Finset.Icc 1 K, gaussianPDF ((r : ℝ) * h)) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ (100 / Real.sqrt (m : ℝ)) * (1 / 2) :=
                mul_le_mul_of_nonneg_left hsum_hφ_le (by positivity)
            _ = 50 / Real.sqrt (m : ℝ) := by ring
        have hKh_le_u : (K : ℝ) * h ≤ u ∧ u ≤ ((K : ℝ) + 1) * h := by
          have h1 : (K : ℝ) ≤ u * Real.sqrt (2 * (m : ℝ)) / 2 := Nat.floor_le (by positivity)
          have h2 : u * Real.sqrt (2 * (m : ℝ)) / 2 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
          constructor
          · have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt hh_pos)
            have hrew : u * Real.sqrt (2 * (m : ℝ)) / 2 * h = u * (Real.sqrt (2 * (m : ℝ)) / 2 * h) := by ring
            rw [hrew, hmul_id, mul_one] at h3; exact h3
          · have h3 := mul_le_mul_of_nonneg_right (le_of_lt h2) (le_of_lt hh_pos)
            have hrew : u * Real.sqrt (2 * (m : ℝ)) / 2 * h = u * (Real.sqrt (2 * (m : ℝ)) / 2 * h) := by ring
            rw [hrew, hmul_id, mul_one] at h3; exact h3
        have hΦ_diff : |gaussianCDF u - gaussianCDF ((K : ℝ) * h)| ≤ 2 / Real.sqrt (m : ℝ) := by
          have hlip := gaussianCDF_lipschitz_one_rf u ((K : ℝ) * h)
          have hdu : |u - (K : ℝ) * h| ≤ h := by
            rw [abs_of_nonneg (by linarith [hKh_le_u.1])]; linarith [hKh_le_u.2]
          linarith
        have hφ0_le1 : gaussianPDF 0 ≤ 1 := by
          have := gaussianPDF_le 0
          have hsq : (1 : ℝ) ^ 2 < 2 * Real.pi := by linarith [Real.pi_gt_three]
          have h2 : (1 : ℝ) < Real.sqrt (2 * Real.pi) := by
            have := Real.sqrt_lt_sqrt (by norm_num) hsq; rwa [Real.sqrt_sq (by norm_num)] at this
          have h3 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := (div_le_one (by linarith)).mpr (le_of_lt h2)
          linarith
        have hp0_le : p 0 / 2 ≤ 1 / Real.sqrt (m : ℝ) := by
          have hp0_eq : p 0 = 2 * syrSumProb m (2 * m) := by
            simpa only [p, add_zero] using central_binom_eq_two_syrSumProb_rf (show 1 ≤ m by omega)
          have hpk := (syrSumProb_peak_bounds (show 1 ≤ m by omega)).2
          have hge : Real.sqrt (m : ℝ) ≤ Real.sqrt (4 * Real.pi * (m : ℝ)) :=
            Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
          have hdiv : 1 / Real.sqrt (4 * Real.pi * (m : ℝ)) ≤ 1 / Real.sqrt (m : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one hrtm_pos hge
          linarith
        have hriem_err : |h * ∑ r ∈ Finset.Icc 1 K, gaussianPDF ((r : ℝ) * h) - (gaussianCDF ((K : ℝ) * h) - 1 / 2)| ≤
            2 / Real.sqrt (m : ℝ) := by
          have h1 : h * gaussianPDF 0 ≤ 2 / Real.sqrt (m : ℝ) := by
            calc h * gaussianPDF 0 ≤ h * 1 := mul_le_mul_of_nonneg_left hφ0_le1 (le_of_lt hh_pos)
              _ = h := mul_one h
              _ ≤ 2 / Real.sqrt (m : ℝ) := hh_le
          exact abs_le.mpr ⟨by linarith [hriem.2], by linarith [hriem.1, hrtm_pos]⟩
        have hrew : ((1 + p 0) / 2 + ∑ r ∈ Finset.Icc 1 K, p r) - gaussianCDF u =
            p 0 / 2 + (∑ r ∈ Finset.Icc 1 K, p r - h * ∑ r ∈ Finset.Icc 1 K, gaussianPDF ((r : ℝ) * h)) +
              (h * ∑ r ∈ Finset.Icc 1 K, gaussianPDF ((r : ℝ) * h) - (gaussianCDF ((K : ℝ) * h) - 1 / 2)) -
              (gaussianCDF u - gaussianCDF ((K : ℝ) * h)) := by ring
        rw [hrew]
        have hp0_nn : 0 ≤ p 0 / 2 := by dsimp only [p]; positivity
        have htri1 := abs_sub
          (p 0 / 2 + (∑ r ∈ Finset.Icc 1 K, p r - h * ∑ r ∈ Finset.Icc 1 K, gaussianPDF ((r : ℝ) * h)) +
            (h * ∑ r ∈ Finset.Icc 1 K, gaussianPDF ((r : ℝ) * h) - (gaussianCDF ((K : ℝ) * h) - 1 / 2)))
          (gaussianCDF u - gaussianCDF ((K : ℝ) * h))
        have htri2 := abs_add_le
          (p 0 / 2 + (∑ r ∈ Finset.Icc 1 K, p r - h * ∑ r ∈ Finset.Icc 1 K, gaussianPDF ((r : ℝ) * h)))
          (h * ∑ r ∈ Finset.Icc 1 K, gaussianPDF ((r : ℝ) * h) - (gaussianCDF ((K : ℝ) * h) - 1 / 2))
        have htri3 := abs_add_le (p 0 / 2)
          (∑ r ∈ Finset.Icc 1 K, p r - h * ∑ r ∈ Finset.Icc 1 K, gaussianPDF ((r : ℝ) * h))
        rw [abs_of_nonneg hp0_nn] at htri3
        have h55_le : 55 / Real.sqrt (m : ℝ) ≤ 100 / Real.sqrt (2 * (m : ℝ)) := by
          rw [hrt2m, div_le_div_iff₀ hrtm_pos (by positivity)]
          have hrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
            have := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)
            rwa [Real.sqrt_sq (by norm_num)] at this
          nlinarith
        have h55_eq : 1 / Real.sqrt (m : ℝ) + 50 / Real.sqrt (m : ℝ) + 2 / Real.sqrt (m : ℝ) + 2 / Real.sqrt (m : ℝ) =
            55 / Real.sqrt (m : ℝ) := by ring
        linarith only [htri1, htri2, htri3, hp0_le, hsum_err, hriem_err, hΦ_diff, h55_eq, h55_le]
      · push Not at hKR
        have hu_ge_Rh : ((R + 1 : ℕ) : ℝ) * h ≤ u := by
          have h1 : ((R + 1 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hKR
          have h2 : (K : ℝ) ≤ u * Real.sqrt (2 * (m : ℝ)) / 2 := Nat.floor_le (by positivity)
          have h3 := mul_le_mul_of_nonneg_right (le_trans h1 h2) (le_of_lt hh_pos)
          have hrew : u * Real.sqrt (2 * (m : ℝ)) / 2 * h = u * (Real.sqrt (2 * (m : ℝ)) / 2 * h) := by ring
          rwa [hrew, hmul_id, mul_one] at h3
        have hu_sq : 2 * Real.log (m : ℝ) ≤ u ^ 2 := by
          have hR1 : Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) ≤ ((R + 1 : ℕ) : ℝ) := by
            push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
          have hu_ge : Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) * h ≤ u :=
            le_trans (mul_le_mul_of_nonneg_right hR1 (le_of_lt hh_pos)) hu_ge_Rh
          have hsq : (Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) * h) ^ 2 = 2 * Real.log (m : ℝ) := by
            dsimp only [h]; rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            field_simp [ne_of_gt hm_pos]
          calc 2 * Real.log (m : ℝ) = (Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) * h) ^ 2 := hsq.symm
            _ ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hu_ge 2
        have hu_ge1 : 1 ≤ u := by
          have : (1 : ℝ) ^ 2 ≤ u ^ 2 := by linarith
          have := Real.sqrt_le_sqrt this; rwa [Real.sqrt_sq zero_le_one, Real.sqrt_sq hu] at this
        have hΦ_tail : 1 - gaussianCDF u ≤ 1 / (m : ℝ) := by
          refine le_trans (one_sub_gaussianCDF_le hu_ge1) ?_
          calc Real.exp (-(u ^ 2 / 2)) ≤ Real.exp (-Real.log (m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
            _ = 1 / (m : ℝ) := by rw [Real.exp_neg, Real.exp_log hm_pos, one_div]
        have hP_tail : 1 - ssrwProb (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) ≤ u * Real.sqrt (2 * (m : ℝ))) ≤
            1 / (m : ℝ) := by
          have hcompl := ssrwProb_compl (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) ≤ u * Real.sqrt (2 * (m : ℝ)))
          rw [← hcompl]
          refine le_trans (ssrwProb_mono (2 * m) (fun w h => le_of_lt (not_le.mp h))) ?_
          refine le_trans (ssrw_hoeffding_one_sided (show 1 ≤ 2 * m by omega) (by positivity)) ?_
          have hexp_eq : (u * Real.sqrt (2 * (m : ℝ))) ^ 2 / (2 * ((2 * m : ℕ) : ℝ)) = u ^ 2 / 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; field_simp [ne_of_gt hm_pos]
          rw [hexp_eq]
          calc Real.exp (-(u ^ 2 / 2)) ≤ Real.exp (-Real.log (m : ℝ)) := Real.exp_le_exp.mpr (by linarith)
            _ = 1 / (m : ℝ) := by rw [Real.exp_neg, Real.exp_log hm_pos, one_div]
        have hΦ_le1 := le_of_lt (gaussianCDF_pos_and_lt_one u).2
        have hP_le1 := ssrwProb_le_one (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) ≤ u * Real.sqrt (2 * (m : ℝ)))
        have h1m_le : 1 / (m : ℝ) ≤ 100 / Real.sqrt (2 * (m : ℝ)) := by
          rw [div_le_div_iff₀ hm_pos (by positivity)]
          have h1 : Real.sqrt (2 * (m : ℝ)) ≤ 2 * (m : ℝ) := by
            rw [hrt2m]; nlinarith [Real.sq_sqrt (le_of_lt hm_pos)]
          linarith
        exact le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) h1m_le
    rcases le_or_gt 0 t with ht | ht
    · refine le_trans (hnonneg t ht) ?_
      exact div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    · set u : ℝ := -t
      have hu : 0 < u := by linarith
      have hsym : ssrwProb (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) ≤ t * Real.sqrt (2 * (m : ℝ))) =
          ssrwProb (2 * m) (fun w => u * Real.sqrt (2 * (m : ℝ)) ≤ (ssrwPos (2 * m) w : ℝ)) := by
        rw [← ssrwProb_neg]
        apply ssrwProb_congr; intro w; rw [ssrwPos_neg, Int.cast_neg]; dsimp only [u]; constructor <;> intro h <;> linarith
      have hpoint : ssrwProb (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) = u * Real.sqrt (2 * (m : ℝ))) ≤
          1 / Real.sqrt (2 * (m : ℝ)) := by
        have hmax_p : ∀ k : ℕ, ((Nat.choose (2 * m) k : ℕ) : ℝ) / (4 : ℝ) ^ m ≤ 2 / Real.sqrt (4 * Real.pi * (m : ℝ)) := by
          intro k
          have hch_le : Nat.choose (2 * m) k ≤ Nat.choose (2 * m) m := by
            have := Nat.choose_le_middle k (2 * m); rwa [Nat.mul_div_cancel_left m (by norm_num)] at this
          have h1 : ((Nat.choose (2 * m) k : ℕ) : ℝ) / (4 : ℝ) ^ m ≤
              ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hch_le) (by positivity)
          have hpk := (syrSumProb_peak_bounds (show 1 ≤ m by omega)).2
          rw [central_binom_eq_two_syrSumProb_rf (show 1 ≤ m by omega)] at h1
          have h2 : 2 * (1 / Real.sqrt (4 * Real.pi * (m : ℝ))) = 2 / Real.sqrt (4 * Real.pi * (m : ℝ)) := by ring
          linarith
        by_cases hex : ∃ w : Fin (2 * m) → Bool, (ssrwPos (2 * m) w : ℝ) = u * Real.sqrt (2 * (m : ℝ))
        · rcases hex with ⟨w₀, hw₀⟩
          set k₀ := ((Finset.univ : Finset (Fin (2 * m))).filter (fun i => w₀ i = true)).card
          have hsub : ssrwProb (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) = u * Real.sqrt (2 * (m : ℝ))) ≤
              ssrwProb (2 * m) (fun w => ((Finset.univ : Finset (Fin (2 * m))).filter (fun i => w i = true)).card = k₀) := by
            apply ssrwProb_mono; intro w hw
            have h1 := ssrwPos_eq_two_mul_card_sub w
            have h2 := ssrwPos_eq_two_mul_card_sub w₀
            have heqR : (ssrwPos (2 * m) w : ℝ) = (ssrwPos (2 * m) w₀ : ℝ) := by linarith
            have heqZ : ssrwPos (2 * m) w = ssrwPos (2 * m) w₀ := by exact_mod_cast heqR
            omega
          have hcard : ssrwProb (2 * m) (fun w => ((Finset.univ : Finset (Fin (2 * m))).filter (fun i => w i = true)).card = k₀) =
              ((Nat.choose (2 * m) k₀ : ℕ) : ℝ) / (4 : ℝ) ^ m := by
            unfold ssrwProb
            have h2pow : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
            have hch : (@Finset.filter _ (fun w : Fin (2 * m) → Bool =>
                ((Finset.univ : Finset (Fin (2 * m))).filter (fun i => w i = true)).card = k₀)
                (Classical.decPred _) Finset.univ).card = Nat.choose (2 * m) k₀ := by
              rw [← ssrw_card_eq_choose (2 * m) k₀]
              exact congrArg Finset.card (by ext; simp)
            rw [hch, h2pow]
          have h2pi : 2 / Real.sqrt (4 * Real.pi * (m : ℝ)) ≤ 1 / Real.sqrt (2 * (m : ℝ)) := by
            rw [div_le_div_iff₀ (by have := Real.pi_pos; positivity) (by positivity), one_mul]
            have hsq : (2 * Real.sqrt (2 * (m : ℝ))) ^ 2 ≤ (Real.sqrt (4 * Real.pi * (m : ℝ))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by have := Real.pi_pos; positivity)]
              nlinarith [Real.pi_gt_three]
            have hrt := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by have := Real.pi_pos; positivity)] at hrt
          linarith [hsub, hcard, hmax_p k₀, h2pi]
        · rw [ssrwProb_congr (2 * m) (F := fun _ => False) (by intro w; simp only [iff_false]; exact fun h => hex ⟨w, h⟩)]
          unfold ssrwProb; simp
      have hge_lo : 1 - ssrwProb (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) ≤ u * Real.sqrt (2 * (m : ℝ))) ≤
          ssrwProb (2 * m) (fun w => u * Real.sqrt (2 * (m : ℝ)) ≤ (ssrwPos (2 * m) w : ℝ)) := by
        rw [← ssrwProb_compl]
        exact ssrwProb_mono _ fun w h => le_of_lt (not_le.mp h)
      have hge_hi : ssrwProb (2 * m) (fun w => u * Real.sqrt (2 * (m : ℝ)) ≤ (ssrwPos (2 * m) w : ℝ)) ≤
          (1 - ssrwProb (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) ≤ u * Real.sqrt (2 * (m : ℝ)))) +
            ssrwProb (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) = u * Real.sqrt (2 * (m : ℝ))) := by
        rw [← ssrwProb_compl]
        refine le_trans (ssrwProb_mono _ (fun w h => ?_)) (ssrwProb_union_le _ _ _)
        rcases lt_or_eq_of_le h with hlt | heq
        · exact Or.inl (not_le.mpr hlt)
        · exact Or.inr heq.symm
      have hΦ_sym : gaussianCDF t = 1 - gaussianCDF u := by
        have : t = -u := by dsimp only [u]; ring
        rw [this, gaussianCDF_neg]
      have hu_bd := hnonneg u (le_of_lt hu)
      rw [hsym, hΦ_sym]
      have h101 : 101 / Real.sqrt (2 * (m : ℝ)) ≤ 300 / Real.sqrt (2 * (m : ℝ)) :=
        div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
      have hsum101 : 100 / Real.sqrt (2 * (m : ℝ)) + 1 / Real.sqrt (2 * (m : ℝ)) = 101 / Real.sqrt (2 * (m : ℝ)) := by ring
      exact le_trans (abs_le.mpr ⟨by linarith [(abs_le.mp hu_bd).1, (abs_le.mp hu_bd).2, hge_lo, hsum101],
        by linarith [(abs_le.mp hu_bd).1, (abs_le.mp hu_bd).2, hge_hi, hpoint, hsum101]⟩) h101
  · push Not at hmlarge
    have hP0 := ssrwProb_nonneg (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) ≤ t * Real.sqrt (2 * (m : ℝ)))
    have hP1 := ssrwProb_le_one (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) ≤ t * Real.sqrt (2 * (m : ℝ)))
    have hΦ := gaussianCDF_pos_and_lt_one t
    have h1 : |ssrwProb (2 * m) (fun w => (ssrwPos (2 * m) w : ℝ) ≤ t * Real.sqrt (2 * (m : ℝ))) - gaussianCDF t| ≤ 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hrt : Real.sqrt (2 * (m : ℝ)) ≤ 300 := by
      have hsq : 2 * (m : ℝ) ≤ 300 ^ 2 := by
        have : (m : ℝ) ≤ 10000 := by exact_mod_cast le_of_lt hmlarge
        linarith
      have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (by norm_num)] at this
    have hdiv : (1 : ℝ) ≤ 300 / Real.sqrt (2 * (m : ℝ)) :=
      (one_le_div (Real.sqrt_pos.mpr (by positivity))).mpr hrt
    linarith

/-- **Theorem 4.2 (`ssrw_berry_esseen`) — Elementary 1D De Moivre–Laplace Berry–Esseen on `Fin N → Bool`**:
For every `N ≥ 1` and every `t : ℝ`,
`|ssrwProb N (W_N ≤ t √N) - gaussianCDF t| ≤ 600 / √N`. -/
theorem ssrw_berry_esseen {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    |ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ t * Real.sqrt (N : ℝ)) - gaussianCDF t| ≤
      600 / Real.sqrt (N : ℝ) := by
  by_cases hN2 : N < 2
  · have hN1 : N = 1 := by omega
    subst hN1
    have hP0 := ssrwProb_nonneg 1 (fun w => (ssrwPos 1 w : ℝ) ≤ t * Real.sqrt ((1 : ℕ) : ℝ))
    have hP1 := ssrwProb_le_one 1 (fun w => (ssrwPos 1 w : ℝ) ≤ t * Real.sqrt ((1 : ℕ) : ℝ))
    have hΦ := gaussianCDF_pos_and_lt_one t
    rw [Nat.cast_one, Real.sqrt_one] at hP0 hP1 ⊢
    rw [div_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · push Not at hN2
    rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hN2m : N = 2 * m := by omega
      subst hN2m
      have hm1 : 1 ≤ m := by omega
      have h := ssrw_berry_esseen_even_rf hm1 t
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact le_trans h (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))
    · subst hm
      have hm1 : 1 ≤ m := by omega
      have hcond : ssrwProb (2 * m + 1) (fun w => (ssrwPos (2 * m + 1) w : ℝ) ≤ t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) =
          (1 / 2 : ℝ) * ssrwProb (2 * m) (fun w₁ => (ssrwPos (2 * m) w₁ : ℝ) ≤ t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - 1) +
          (1 / 2 : ℝ) * ssrwProb (2 * m) (fun w₁ => (ssrwPos (2 * m) w₁ : ℝ) ≤ t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + 1) := by
        rw [← ssrwExp_indicator, ssrwExp_split_add (2 * m) 1]
        have hinner : ∀ w₁ : Fin (2 * m) → Bool,
            ssrwExp 1 (fun w₂ =>
              if (ssrwPos (2 * m + 1) ((ssrwSplitEquiv (2 * m) 1).symm (w₁, w₂)) : ℝ) ≤ t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)
              then (1 : ℝ) else 0) =
            (1 / 2 : ℝ) * (if (ssrwPos (2 * m) w₁ : ℝ) ≤ t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - 1 then (1 : ℝ) else 0) +
            (1 / 2 : ℝ) * (if (ssrwPos (2 * m) w₁ : ℝ) ≤ t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + 1 then (1 : ℝ) else 0) := by
          intro w₁
          unfold ssrwExp; rw [pow_one]
          let e : (Fin 1 → Bool) ≃ Bool :=
            { toFun := fun f => f 0, invFun := fun b _ => b,
              left_inv := fun f => by funext i; rw [Fin.eq_zero i], right_inv := fun _ => rfl }
          have hpt : ∀ w₂ : Fin 1 → Bool,
              (ssrwPos (2 * m + 1) ((ssrwSplitEquiv (2 * m) 1).symm (w₁, w₂)) : ℝ) =
                (ssrwPos (2 * m) w₁ : ℝ) + (ssrwStep (w₂ 0) : ℝ) := by
            intro w₂
            have hadd := ssrwPos_split_add (a := 2 * m) (b := 1) (k := 1) le_rfl ((ssrwSplitEquiv (2 * m) 1).symm (w₁, w₂))
            simp only [Equiv.apply_symm_apply] at hadd
            have h1 : ssrwPos 1 w₂ = ssrwStep (w₂ 0) := by rw [ssrwPos_of_ge le_rfl, Fin.sum_univ_one]
            rw [hadd, h1, Int.cast_add]
          simp_rw [hpt]
          rw [Fintype.sum_equiv e
            (fun w₂ => if (ssrwPos (2 * m) w₁ : ℝ) + (ssrwStep (w₂ 0) : ℝ) ≤ t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) then (1 : ℝ) else 0)
            (fun b => if (ssrwPos (2 * m) w₁ : ℝ) + (ssrwStep b : ℝ) ≤ t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) then (1 : ℝ) else 0)
            (fun _ => rfl)]
          simp only [Fintype.sum_bool, ssrwStep, ↓reduceIte, Bool.false_eq_true, Int.cast_one, Int.cast_neg]
          have h1 : ((ssrwPos (2 * m) w₁ : ℝ) + 1 ≤ t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ↔
              ((ssrwPos (2 * m) w₁ : ℝ) ≤ t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - 1) := by constructor <;> intro h <;> linarith
          have h2 : ((ssrwPos (2 * m) w₁ : ℝ) + -1 ≤ t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) ↔
              ((ssrwPos (2 * m) w₁ : ℝ) ≤ t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + 1) := by constructor <;> intro h <;> linarith
          simp only [h1, h2]; ring
        simp_rw [hinner, ← ssrwExp_indicator]
        unfold ssrwExp
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, add_div, mul_div_assoc, mul_div_assoc]
      rw [hcond]
      set α : ℝ := Real.sqrt (((2 * m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)))
      have hα_ge1 : 1 ≤ α := by
        dsimp only [α]; rw [Real.one_le_sqrt, one_le_div (by positivity)]; push_cast; linarith
      have hα_le2 : α ≤ 2 := by
        dsimp only [α]
        have hsq : ((2 * m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) ≤ 4 := by
          rw [div_le_iff₀ (by positivity)]; push_cast
          have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          linarith
        have := Real.sqrt_le_sqrt hsq; rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      have hα_sub : α - 1 ≤ 1 / (2 * (m : ℝ)) := by
        have hsq : α ^ 2 = 1 + 1 / (2 * (m : ℝ)) := by
          dsimp only [α]; rw [Real.sq_sqrt (by positivity)]; push_cast; field_simp [show (m : ℝ) ≠ 0 by positivity]
        have h1 : (α - 1) * (α + 1) = 1 / (2 * (m : ℝ)) := by nlinarith
        nlinarith [hα_ge1]
      have hrt2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      set t₁ : ℝ := t * α - 1 / Real.sqrt (2 * (m : ℝ))
      set t₂ : ℝ := t * α + 1 / Real.sqrt (2 * (m : ℝ))
      have hmul_rt : α * Real.sqrt (2 * (m : ℝ)) = Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
        dsimp only [α]; rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
      have ht₁_eq : t₁ * Real.sqrt (2 * (m : ℝ)) = t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) - 1 := by
        dsimp only [t₁]; rw [sub_mul, mul_assoc, hmul_rt, div_mul_cancel₀ _ (ne_of_gt hrt2m_pos)]
      have ht₂_eq : t₂ * Real.sqrt (2 * (m : ℝ)) = t * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) + 1 := by
        dsimp only [t₂]; rw [add_mul, mul_assoc, hmul_rt, div_mul_cancel₀ _ (ne_of_gt hrt2m_pos)]
      rw [← ht₁_eq, ← ht₂_eq]
      have hb1 := ssrw_berry_esseen_even_rf hm1 t₁
      have hb2 := ssrw_berry_esseen_even_rf hm1 t₂
      have hlip1 : |gaussianCDF t₁ - gaussianCDF (t * α)| ≤ 1 / Real.sqrt (2 * (m : ℝ)) := by
        have h1 := gaussianCDF_lipschitz_one_rf t₁ (t * α)
        have hsub : t₁ - t * α = -(1 / Real.sqrt (2 * (m : ℝ))) := by dsimp only [t₁]; ring
        rw [hsub, abs_neg, abs_of_pos (div_pos one_pos hrt2m_pos)] at h1; exact h1
      have hlip2 : |gaussianCDF t₂ - gaussianCDF (t * α)| ≤ 1 / Real.sqrt (2 * (m : ℝ)) := by
        have h1 := gaussianCDF_lipschitz_one_rf t₂ (t * α)
        have hsub : t₂ - t * α = 1 / Real.sqrt (2 * (m : ℝ)) := by dsimp only [t₂]; ring
        rw [hsub, abs_of_pos (div_pos one_pos hrt2m_pos)] at h1; exact h1
      have hscale : |gaussianCDF (t * α) - gaussianCDF t| ≤ 2 / Real.sqrt (2 * (m : ℝ)) := by
        have hs := gaussianCDF_scale_lipschitz hα_ge1 hα_le2 t
        rw [mul_comm α t] at hs
        have h2m_le : 2 * (1 / (2 * (m : ℝ))) ≤ 2 / Real.sqrt (2 * (m : ℝ)) := by
          have hrew : 2 * (1 / (2 * (m : ℝ))) = 2 / (2 * (m : ℝ)) := by ring
          rw [hrew, div_le_div_iff₀ (by positivity) hrt2m_pos]
          have h1 : (1 : ℝ) ≤ 2 * (m : ℝ) := by
            have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            linarith
          have hrt_le : Real.sqrt (2 * (m : ℝ)) ≤ 2 * (m : ℝ) := by
            have hsq : Real.sqrt (2 * (m : ℝ)) ^ 2 ≤ (2 * (m : ℝ)) ^ 2 := by
              rw [Real.sq_sqrt (by positivity)]; nlinarith
            have h2 := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (le_of_lt hrt2m_pos), Real.sqrt_sq (by positivity)] at h2
          linarith
        linarith
      have h303_le : 303 / Real.sqrt (2 * (m : ℝ)) ≤ 600 / Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
        have hα_32 : α ≤ 3 / 2 := by
          dsimp only [α]
          have hsq : ((2 * m + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) ≤ (3 / 2) ^ 2 := by
            rw [div_le_iff₀ (by positivity)]; push_cast
            have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            linarith
          have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (by norm_num)] at this
        have hrt32 : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ≤ (3 / 2) * Real.sqrt (2 * (m : ℝ)) := by
          rw [← hmul_rt]; exact mul_le_mul_of_nonneg_right hα_32 (le_of_lt hrt2m_pos)
        rw [div_le_div_iff₀ hrt2m_pos (Real.sqrt_pos.mpr (by positivity))]; nlinarith
      have h1 := (abs_le.mp hb1).1; have h2 := (abs_le.mp hb1).2
      have h3 := (abs_le.mp hb2).1; have h4 := (abs_le.mp hb2).2
      have h5 := (abs_le.mp hlip1).1; have h6 := (abs_le.mp hlip1).2
      have h7 := (abs_le.mp hlip2).1; have h8 := (abs_le.mp hlip2).2
      have h9 := (abs_le.mp hscale).1; have h10 := (abs_le.mp hscale).2
      have hsum : 300 / Real.sqrt (2 * (m : ℝ)) + 1 / Real.sqrt (2 * (m : ℝ)) + 2 / Real.sqrt (2 * (m : ℝ)) =
          303 / Real.sqrt (2 * (m : ℝ)) := by ring
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Strict-inequality 1D Berry–Esseen for `ssrwProb N (W_N < t √N)` (derived directly from `ssrw_berry_esseen`). -/
theorem ssrw_berry_esseen_lt {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    |ssrwProb N (fun w => (ssrwPos N w : ℝ) < t * Real.sqrt (N : ℝ)) - gaussianCDF t| ≤
      601 / Real.sqrt (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  let S_lt : Finset (Fin N → Bool) :=
    (Finset.univ : Finset (Fin N → Bool)).filter (fun w => (ssrwPos N w : ℝ) < t * Real.sqrt (N : ℝ))
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / Real.sqrt (N : ℝ) ∧
      ∀ w : Fin N → Bool, (ssrwPos N w : ℝ) < t * Real.sqrt (N : ℝ) ↔
        (ssrwPos N w : ℝ) ≤ (t - δ) * Real.sqrt (N : ℝ) := by
    by_cases hne : S_lt.Nonempty
    · set m_gap : ℝ := S_lt.inf' hne (fun w => t * Real.sqrt (N : ℝ) - (ssrwPos N w : ℝ))
      have hgap_pos : 0 < m_gap := by
        rw [Finset.lt_inf'_iff]; intro w hw
        have hlt := (Finset.mem_filter.mp hw).2; linarith
      set δ : ℝ := min (1 / Real.sqrt (N : ℝ)) (m_gap / (2 * Real.sqrt (N : ℝ)))
      refine ⟨δ, lt_min (by positivity) (by positivity), min_le_left _ _, fun w => ?_⟩
      have hδ_le : δ * Real.sqrt (N : ℝ) ≤ m_gap / 2 := by
        have h1 : δ ≤ m_gap / (2 * Real.sqrt (N : ℝ)) := min_le_right _ _
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hrt_pos)
        have hrew : m_gap / (2 * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) = m_gap / 2 := by
          field_simp [ne_of_gt hrt_pos]
        linarith
      constructor
      · intro hlt
        have hw : w ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle := Finset.inf'_le (f := fun w' => t * Real.sqrt (N : ℝ) - (ssrwPos N w' : ℝ)) hw
        rw [sub_mul]; linarith
      · intro hle
        have hδpos : 0 < δ * Real.sqrt (N : ℝ) := mul_pos (lt_min (by positivity) (by positivity)) hrt_pos
        rw [sub_mul] at hle; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / Real.sqrt (N : ℝ), by positivity, le_rfl, fun w => ?_⟩
      have hnot : ¬ (ssrwPos N w : ℝ) < t * Real.sqrt (N : ℝ) := fun h => by
        have hw : w ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hne] at hw; exact Finset.notMem_empty w hw
      have hnot2 : ¬ (ssrwPos N w : ℝ) ≤ (t - 1 / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) := by
        rw [sub_mul, one_div, inv_mul_cancel₀ (ne_of_gt hrt_pos)]; linarith [not_lt.mp hnot]
      exact iff_of_false hnot hnot2
  rcases hex_δ with ⟨δ, hδ_pos, hδ_le, hiff⟩
  rw [ssrwProb_congr N hiff]
  have hbe := ssrw_berry_esseen hN (t - δ)
  have hlip := gaussianCDF_lipschitz_one_rf (t - δ) t
  have hsub : |t - δ - t| = δ := by rw [show t - δ - t = -δ by ring, abs_neg, abs_of_pos hδ_pos]
  rw [hsub] at hlip
  have htri := abs_sub_le (ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ (t - δ) * Real.sqrt (N : ℝ)))
    (gaussianCDF (t - δ)) (gaussianCDF t)
  have hsum : 600 / Real.sqrt (N : ℝ) + 1 / Real.sqrt (N : ℝ) = 601 / Real.sqrt (N : ℝ) := by ring
  linarith

end SSRWAndBerryEsseen

/-! ### Section 2: Zero-Smoothing Single-Interval Lindeberg Coordinate Swap -/

section LindebergCoordIntervalSwap

open scoped Classical

/-- Coordinatewise single-interval slice property for a length-`K` increment-list event `E : List ℝ → Prop`.
Every running-max, running-min, joint `(max, endpoint)`, and two-sided supremum event satisfies
`IsCoordInterval K`, enabling exact zero-smoothing 1D Berry–Esseen coordinate swaps. -/
def IsCoordInterval (K : ℕ) (E : List ℝ → Prop) : Prop :=
  ∀ (pre suf : List ℝ), pre.length + 1 + suf.length = K →
    ∃ S_int : ℝ → Prop,
      (∀ x : ℝ, E (pre ++ x :: suf) ↔ S_int x) ∧
      ((∀ x, ¬ S_int x) ∨ (∀ x, S_int x) ∨
        (∃ u : ℝ, (∀ x, S_int x ↔ x ≤ u) ∨ (∀ x, S_int x ↔ x < u)) ∨
        (∃ l : ℝ, (∀ x, S_int x ↔ l ≤ x) ∨ (∀ x, S_int x ↔ l < x)) ∨
        (∃ l u : ℝ,
          (∀ x, S_int x ↔ l ≤ x ∧ x ≤ u) ∨ (∀ x, S_int x ↔ l ≤ x ∧ x < u) ∨
          (∀ x, S_int x ↔ l < x ∧ x ≤ u) ∨ (∀ x, S_int x ↔ l < x ∧ x < u)))

/-- Syracuse i.i.d. grid probability for `K` blocks of length `d` evaluated on centered increments `2d - S_r`. -/
noncomputable def syrGridProb (K d : ℕ) (E : List ℝ → Prop) : ℝ :=
  syrProcessLaw (List.replicate K d) (fun ss => E (ss.map (fun s => 2 * (d : ℝ) - (s : ℝ))))

/-- List of `K` consecutive length-`M` SSRW block increments extracted from `w : Fin (K * M) → Bool`. -/
def ssrwBlocks (K M : ℕ) (w : Fin (K * M) → Bool) : List ℝ :=
  (List.finRange K).map (fun r =>
    ((∑ i ∈ (Finset.univ : Finset (Fin (K * M))).filter
        (fun i => r.val * M ≤ i.val ∧ i.val < (r.val + 1) * M), ssrwStep (w i) : ℤ) : ℝ))

/-- Variance-matched SSRW grid probability for `K` blocks of length `2d` (`Var = 2d = Var(2d - S_d)`). -/
noncomputable def ssrwGridProb (K d : ℕ) (E : List ℝ → Prop) : ℝ :=
  ssrwProb (K * (2 * d)) (fun w => E (ssrwBlocks K (2 * d) w))

theorem ssrwBlocks_length (K M : ℕ) (w : Fin (K * M) → Bool) :
    (ssrwBlocks K M w).length = K := by
  simp [ssrwBlocks]

/-- Exact cumulative-sum identity: the first `r` block increments of `ssrwBlocks K M w` sum to `ssrwPos (r * M) w`. -/
theorem ssrwBlocks_take_sum {K M : ℕ} (w : Fin (K * M) → Bool) :
    ∀ {r : ℕ}, r ≤ K → ((ssrwBlocks K M w).take r).sum = (ssrwPos (r * M) w : ℝ) := by
  intro r hr
  induction r with
  | zero => simp [ssrwPos_zero]
  | succ r ih =>
      have hrK : r < K := by omega
      have hlen : (ssrwBlocks K M w).length = K := ssrwBlocks_length K M w
      have htake : (ssrwBlocks K M w).take (r + 1) =
          (ssrwBlocks K M w).take r ++ [(ssrwBlocks K M w)[r]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
      rw [htake, List.sum_append, List.sum_singleton, ih (by omega)]
      have hget : (ssrwBlocks K M w)[r]'(by omega) =
          ((∑ i ∈ (Finset.univ : Finset (Fin (K * M))).filter
              (fun i => r * M ≤ i.val ∧ i.val < (r + 1) * M), ssrwStep (w i) : ℤ) : ℝ) := by
        simp [ssrwBlocks]
      rw [hget, ← Int.cast_add]
      congr 1
      unfold ssrwPos
      have hpart :
          (Finset.univ : Finset (Fin (K * M))).filter (fun i => i.val < (r + 1) * M) =
            ((Finset.univ : Finset (Fin (K * M))).filter (fun i => i.val < r * M)) ∪
              ((Finset.univ : Finset (Fin (K * M))).filter (fun i => r * M ≤ i.val ∧ i.val < (r + 1) * M)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        have : r * M ≤ (r + 1) * M := Nat.mul_le_mul_right M (by omega)
        omega
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin (K * M))).filter (fun i => i.val < r * M))
          ((Finset.univ : Finset (Fin (K * M))).filter (fun i => r * M ≤ i.val ∧ i.val < (r + 1) * M)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [hpart, Finset.sum_union hdisj]

private theorem ssrwBlocks_zero (M : ℕ) (w : Fin (0 * M) → Bool) :
    ssrwBlocks 0 M w = [] := by
  simp [ssrwBlocks]

/-- Splitting equivalence for `(m + 1) * M` into first block `Fin M` and remaining `m` blocks `Fin (m * M)`. -/
private def ssrwBlockHeadEquiv (m M : ℕ) :
    (Fin ((m + 1) * M) → Bool) ≃ (Fin M → Bool) × (Fin (m * M) → Bool) :=
  (Equiv.arrowCongr (finCongr (show (m + 1) * M = M + m * M by ring)) (Equiv.refl Bool)).trans
    (ssrwSplitEquiv M (m * M))

private theorem ssrwBlocks_succ_eq (m M : ℕ) (w₀ : Fin M → Bool) (w_rest : Fin (m * M) → Bool) :
    ssrwBlocks (m + 1) M ((ssrwBlockHeadEquiv m M).symm (w₀, w_rest)) =
      (ssrwPos M w₀ : ℝ) :: ssrwBlocks m M w_rest := by
  set w : Fin ((m + 1) * M) → Bool := (ssrwBlockHeadEquiv m M).symm (w₀, w_rest)
  have hw_lt : ∀ (i : Fin ((m + 1) * M)) (hi : i.val < M), w i = w₀ ⟨i.val, hi⟩ := by
    intro i hi
    change ((ssrwSplitEquiv M (m * M)).symm (w₀, w_rest)) ⟨i.val, by omega⟩ = w₀ ⟨i.val, hi⟩
    simp [ssrwSplitEquiv, hi]
  have hmul_eq : (m + 1) * M = m * M + M := Nat.succ_mul m M
  have hw_ge : ∀ (i : Fin ((m + 1) * M)) (hi : M ≤ i.val), w i = w_rest ⟨i.val - M, by
      have hi_lt := i.isLt; omega⟩ := by
    intro i hi
    change ((ssrwSplitEquiv M (m * M)).symm (w₀, w_rest)) ⟨i.val, by have := i.isLt; omega⟩ = _
    have hnot : ¬ (i.val < M) := by omega
    simp [ssrwSplitEquiv, hnot]
  unfold ssrwBlocks
  rw [List.finRange_succ, List.map_cons, List.map_map]
  congr 1
  · congr 1
    rw [ssrwPos_of_ge le_rfl]
    by_cases hM : M = 0
    · subst hM; simp
    · have hMpos : 0 < M := Nat.pos_of_ne_zero hM
      refine Finset.sum_nbij (fun i => if hi : i.val < M then ⟨i.val, hi⟩ else ⟨0, hMpos⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ h1 i₂ h2 heq
        have ht1 : i₁.val < M := by have := (Finset.mem_filter.mp h1).2; simp at this; exact this
        have ht2 : i₂.val < M := by have := (Finset.mem_filter.mp h2).2; simp at this; exact this
        simp only [ht1, ht2, ↓reduceDIte] at heq
        exact Fin.ext (by simpa [Fin.ext_iff] using heq)
      · intro j _
        refine ⟨⟨j.val, by have := j.isLt; omega⟩, ?_, ?_⟩
        · simp [j.isLt]
        · simp [j.isLt]
      · intro i hi
        have ht : i.val < M := by have := (Finset.mem_filter.mp hi).2; simp at this; exact this
        simp only [ht, ↓reduceDIte]; exact congrArg ssrwStep (hw_lt i ht)
  · apply List.map_congr_left; intro r _
    dsimp only [Function.comp_def, Fin.val_succ]
    congr 1
    by_cases hmM : m * M = 0
    · have hM0 : M = 0 := by
        rcases Nat.mul_eq_zero.mp hmM with rfl | hM0
        · exact absurd r.isLt (by omega)
        · exact hM0
      subst hM0; simp
    · have hmMpos : 0 < m * M := Nat.pos_of_ne_zero hmM
      have hr1_eq : (r.val + 1) * M = r.val * M + M := Nat.succ_mul r.val M
      have hr2_eq : (r.val + 1 + 1) * M = (r.val + 1) * M + M := Nat.succ_mul (r.val + 1) M
      refine Finset.sum_nbij (fun i => if hi : i.val - M < m * M then ⟨i.val - M, hi⟩ else ⟨0, hmMpos⟩) ?_ ?_ ?_ ?_
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        have hi_lt := i.isLt
        have hsub : i.val - M < m * M := by omega
        simp only [hsub, ↓reduceDIte]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro i₁ h1 i₂ h2 heq
        have hlt1 := (Finset.mem_filter.mp h1).2; have hlt2 := (Finset.mem_filter.mp h2).2
        have hi1 := i₁.isLt; have hi2 := i₂.isLt
        have hs1 : i₁.val - M < m * M := by omega
        have hs2 : i₂.val - M < m * M := by omega
        simp only [hs1, hs2, ↓reduceDIte] at heq
        have hval : i₁.val - M = i₂.val - M := by simpa [Fin.ext_iff] using heq
        exact Fin.ext (by omega)
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        have hj_lt := j.isLt
        have hjlt : M + j.val < (m + 1) * M := by omega
        have hs : (M + j.val) - M < m * M := by omega
        refine ⟨⟨M + j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        simp only [hs, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      · intro i hi
        have hlt := (Finset.mem_filter.mp hi).2
        have hi_lt := i.isLt
        have hge : M ≤ i.val := by omega
        have hs : i.val - M < m * M := by omega
        simp only [hs, ↓reduceDIte]; exact congrArg ssrwStep (hw_ge i hge)

private theorem ssrwExp_block_succ (m M : ℕ) (f : (Fin ((m + 1) * M) → Bool) → ℝ) :
    ssrwExp ((m + 1) * M) f =
      ssrwExp M (fun w₀ => ssrwExp (m * M) (fun w_rest => f ((ssrwBlockHeadEquiv m M).symm (w₀, w_rest)))) := by
  unfold ssrwExp
  have hpow : (2 : ℝ) ^ ((m + 1) * M) = (2 : ℝ) ^ M * (2 : ℝ) ^ (m * M) := by
    rw [← pow_add]; congr 1; ring
  rw [hpow, Fintype.sum_equiv (ssrwBlockHeadEquiv m M) _
    (fun p => f ((ssrwBlockHeadEquiv m M).symm p)) (fun w => by simp),
    Fintype.sum_prod_type]
  simp only [Finset.sum_div, div_div, mul_comm ((2 : ℝ) ^ (m * M)) ((2 : ℝ) ^ M)]

/-! #### Finite-Sum Linearity and Contraction of `syrSumExp` & `syrProcessExp` -/

private theorem syrSumExp_add_rf (m : ℕ) {f g : ℕ → ℝ}
    (hf0 : ∀ S, 0 ≤ f S) (hg0 : ∀ S, 0 ≤ g S) (hfg1 : ∀ S, f S + g S ≤ 1) :
    syrSumExp m (fun S => f S + g S) = syrSumExp m f + syrSumExp m g := by
  have hf1 : ∀ S, f S ≤ 1 := fun S => by linarith [hg0 S, hfg1 S]
  have hg1 : ∀ S, g S ≤ 1 := fun S => by linarith [hf0 S, hfg1 S]
  have hbf : BddAbove (Set.range (syrSumExpTrunc m f)) := ⟨1, by rintro _ ⟨L, rfl⟩; exact syrSumExpTrunc_le_one m hf1 L⟩
  have hbg : BddAbove (Set.range (syrSumExpTrunc m g)) := ⟨1, by rintro _ ⟨L, rfl⟩; exact syrSumExpTrunc_le_one m hg1 L⟩
  have hbfg : BddAbove (Set.range (syrSumExpTrunc m (fun S => f S + g S))) :=
    ⟨1, by rintro _ ⟨L, rfl⟩; exact syrSumExpTrunc_le_one m hfg1 L⟩
  have htr_add : ∀ L, syrSumExpTrunc m (fun S => f S + g S) L = syrSumExpTrunc m f L + syrSumExpTrunc m g L := by
    intro L; unfold syrSumExpTrunc
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun S _ => by ring
  have hmono : ∀ {v : ℕ → ℝ}, (∀ S, 0 ≤ v S) → Monotone (syrSumExpTrunc m v) := by
    intro v hv0 L₁ L₂ hL; unfold syrSumExpTrunc
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hL)
      (fun S _ _ => mul_nonneg (syrSumProb_nonneg m S) (hv0 S))
  apply le_antisymm
  · unfold syrSumExp; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩; rw [htr_add L]
    exact add_le_add (le_csSup hbf ⟨L, rfl⟩) (le_csSup hbg ⟨L, rfl⟩)
  · have hle1 : ∀ L₂ : ℕ, syrSumExp m f + syrSumExpTrunc m g L₂ ≤ syrSumExp m (fun S => f S + g S) := by
      intro L₂
      have : syrSumExp m f ≤ syrSumExp m (fun S => f S + g S) - syrSumExpTrunc m g L₂ := by
        unfold syrSumExp; refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨L₁, rfl⟩
        have h1 : syrSumExpTrunc m f L₁ + syrSumExpTrunc m g L₂ ≤
            syrSumExpTrunc m (fun S => f S + g S) (max L₁ L₂) := by
          rw [htr_add]; exact add_le_add (hmono hf0 (le_max_left _ _)) (hmono hg0 (le_max_right _ _))
        have h2 : syrSumExpTrunc m (fun S => f S + g S) (max L₁ L₂) ≤ sSup (Set.range (syrSumExpTrunc m (fun S => f S + g S))) :=
          le_csSup hbfg ⟨max L₁ L₂, rfl⟩
        linarith
      linarith
    have : syrSumExp m g ≤ syrSumExp m (fun S => f S + g S) - syrSumExp m f := by
      unfold syrSumExp; refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨L₂, rfl⟩; have h2 := hle1 L₂; unfold syrSumExp at h2; linarith
    linarith

private theorem syrSumExp_finset_sum_rf {ι : Type*} (m : ℕ) (s : Finset ι) (g : ι → ℕ → ℝ)
    (hg0 : ∀ i ∈ s, ∀ S, 0 ≤ g i S) (hsum1 : ∀ S, ∑ i ∈ s, g i S ≤ 1) :
    syrSumExp m (fun S => ∑ i ∈ s, g i S) = ∑ i ∈ s, syrSumExp m (g i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold syrSumExp
      have htr : syrSumExpTrunc m (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
        funext L; unfold syrSumExpTrunc; simp
      rw [htr, Set.range_const, csSup_singleton]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hga0 : ∀ S, 0 ≤ g a S := hg0 a (Finset.mem_insert_self a s)
      have hgs0 : ∀ S, 0 ≤ ∑ i ∈ s, g i S := fun S =>
        Finset.sum_nonneg fun i hi => hg0 i (Finset.mem_insert_of_mem hi) S
      have hsum_ins : ∀ S, g a S + ∑ i ∈ s, g i S ≤ 1 := fun S => by
        have := hsum1 S; rwa [Finset.sum_insert ha] at this
      rw [syrSumExp_add_rf m hga0 hgs0 hsum_ins]
      congr 1
      exact ih (fun i hi => hg0 i (Finset.mem_insert_of_mem hi)) (fun S => by linarith [hga0 S, hsum_ins S])

private theorem syrSumExp_mul_const_rf (m : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {v : ℕ → ℝ} (_hv0 : ∀ S, 0 ≤ v S) (hv1 : ∀ S, v S ≤ 1) :
    syrSumExp m (fun S => c * v S) = c * syrSumExp m v := by
  by_cases h0 : c = 0
  · subst h0
    have htr : syrSumExpTrunc m (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
      funext L; unfold syrSumExpTrunc; simp
    unfold syrSumExp; simp only [zero_mul, htr, Set.range_const, csSup_singleton]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm h0)
    have hbv : BddAbove (Set.range (syrSumExpTrunc m v)) := ⟨1, by rintro _ ⟨L, rfl⟩; exact syrSumExpTrunc_le_one m hv1 L⟩
    have hbcv : BddAbove (Set.range (syrSumExpTrunc m (fun S => c * v S))) :=
      ⟨1, by rintro _ ⟨L, rfl⟩; exact syrSumExpTrunc_le_one m (fun S => by nlinarith [_hv0 S, hv1 S]) L⟩
    have htr : ∀ L, syrSumExpTrunc m (fun S => c * v S) L = c * syrSumExpTrunc m v L := by
      intro L; unfold syrSumExpTrunc; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by ring
    apply le_antisymm
    · unfold syrSumExp; refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨L, rfl⟩; rw [htr L]; exact mul_le_mul_of_nonneg_left (le_csSup hbv ⟨L, rfl⟩) hc0
    · rw [← le_div_iff₀' hc_pos]; unfold syrSumExp; refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨L, rfl⟩; rw [le_div_iff₀' hc_pos, ← htr L]; exact le_csSup hbcv ⟨L, rfl⟩

/-- Exact `syrSumExp` contraction: `|syrSumExp m f - syrSumExp m g| ≤ ε` whenever `|f S - g S| ≤ ε` pointwise. -/
private theorem syrSumExp_abs_sub_le_rf (m : ℕ) {f g : ℕ → ℝ} {ε : ℝ}
    (hf0 : ∀ S, 0 ≤ f S) (hf1 : ∀ S, f S ≤ 1) (hg0 : ∀ S, 0 ≤ g S) (hg1 : ∀ S, g S ≤ 1)
    (hε : 0 ≤ ε) (hdiff : ∀ S, |f S - g S| ≤ ε) :
    |syrSumExp m f - syrSumExp m g| ≤ ε := by
  have h1 : ∀ {u v : ℕ → ℝ}, (∀ S, 0 ≤ u S) → (∀ S, u S ≤ 1) → (∀ S, 0 ≤ v S) → (∀ S, v S ≤ 1) →
      (∀ S, u S ≤ v S + ε) → syrSumExp m u ≤ syrSumExp m v + ε := by
    intro u v hu0 hu1 hv0 hv1 hle
    have hbv : BddAbove (Set.range (syrSumExpTrunc m v)) := ⟨1, by rintro _ ⟨L, rfl⟩; exact syrSumExpTrunc_le_one m hv1 L⟩
    unfold syrSumExp; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    have htr : syrSumExpTrunc m u L ≤ syrSumExpTrunc m v L + ε := by
      unfold syrSumExpTrunc
      calc ∑ S ∈ Finset.range L, syrSumProb m S * u S
          ≤ ∑ S ∈ Finset.range L, syrSumProb m S * (v S + ε) :=
            Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hle S) (syrSumProb_nonneg m S)
        _ = (∑ S ∈ Finset.range L, syrSumProb m S * v S) + ε * ∑ S ∈ Finset.range L, syrSumProb m S := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun S _ => by ring
        _ ≤ (∑ S ∈ Finset.range L, syrSumProb m S * v S) + ε * 1 := by
            have hsum1 : ∑ S ∈ Finset.range L, syrSumProb m S ≤ 1 := by
              have := syrSumExpTrunc_le_one m (v := fun _ => (1 : ℝ)) (fun _ => le_rfl) L
              unfold syrSumExpTrunc at this; simpa using this
            linarith [mul_le_mul_of_nonneg_left hsum1 hε]
        _ = (∑ S ∈ Finset.range L, syrSumProb m S * v S) + ε := by rw [mul_one]
    linarith [le_csSup hbv ⟨L, rfl⟩]
  exact abs_le.mpr ⟨by linarith [h1 hg0 hg1 hf0 hf1 (fun S => by linarith [(abs_le.mp (hdiff S)).1])],
    by linarith [h1 hf0 hf1 hg0 hg1 (fun S => by linarith [(abs_le.mp (hdiff S)).2])]⟩

private theorem syrProcessExp_bounds_rf : ∀ (ds : List ℕ) (f : List ℕ → ℝ),
    (∀ xs, 0 ≤ f xs) → (∀ xs, f xs ≤ 1) →
    0 ≤ syrProcessExp ds f ∧ syrProcessExp ds f ≤ 1
  | [], f, hf0, hf1 => ⟨hf0 [], hf1 []⟩
  | d :: ds, f, hf0, hf1 => by
      have hinner : ∀ s, 0 ≤ syrProcessExp ds (fun rest => f (s :: rest)) ∧
          syrProcessExp ds (fun rest => f (s :: rest)) ≤ 1 :=
        fun s => syrProcessExp_bounds_rf ds (fun rest => f (s :: rest)) (fun rest => hf0 _) (fun rest => hf1 _)
      exact ⟨syrSumExp_nonneg d (fun s => (hinner s).1) (fun s => (hinner s).2),
        syrSumExp_le_one d (fun s => (hinner s).2)⟩

private theorem syrProcessExp_abs_sub_le_rf : ∀ (ds : List ℕ) {f g : List ℕ → ℝ} {ε : ℝ},
    (∀ xs, 0 ≤ f xs) → (∀ xs, f xs ≤ 1) → (∀ xs, 0 ≤ g xs) → (∀ xs, g xs ≤ 1) →
    0 ≤ ε → (∀ xs, xs.length = ds.length → |f xs - g xs| ≤ ε) →
    |syrProcessExp ds f - syrProcessExp ds g| ≤ ε
  | [], f, g, ε, _, _, _, _, _, hdiff => hdiff [] rfl
  | d :: ds, f, g, ε, hf0, hf1, hg0, hg1, hε, hdiff => by
      dsimp only [syrProcessExp]
      refine syrSumExp_abs_sub_le_rf d
        (fun s => (syrProcessExp_bounds_rf ds _ (fun _ => hf0 _) (fun _ => hf1 _)).1)
        (fun s => (syrProcessExp_bounds_rf ds _ (fun _ => hf0 _) (fun _ => hf1 _)).2)
        (fun s => (syrProcessExp_bounds_rf ds _ (fun _ => hg0 _) (fun _ => hg1 _)).1)
        (fun s => (syrProcessExp_bounds_rf ds _ (fun _ => hg0 _) (fun _ => hg1 _)).2)
        hε (fun s => syrProcessExp_abs_sub_le_rf ds (fun _ => hf0 _) (fun _ => hf1 _)
          (fun _ => hg0 _) (fun _ => hg1 _) hε (fun rest hlen => hdiff (s :: rest) (by simp [hlen])))

private theorem syrSumLaw_false_rf (d : ℕ) : syrSumLaw d (fun _ => False) = 0 := by
  rw [← syrSumExp_indicator]
  unfold syrSumExp
  have htr : syrSumExpTrunc d (fun _ => @ite ℝ False (Classical.propDecidable False) 1 0) = fun _ => (0 : ℝ) := by
    funext L; unfold syrSumExpTrunc; simp
  rw [htr, Set.range_const, csSup_singleton]

/-- Exact 1D single-interval comparison between `2d - S_d` (`syrSumLaw d`) and `W_{2d}` (`ssrwProb (2 * d)`). -/
private theorem single_interval_syr_ssrw_diff_rf :
    ∃ C_1D : ℝ, 0 < C_1D ∧
      ∀ {d : ℕ}, 1 ≤ d → ∀ (S_int : ℝ → Prop),
        ((∀ x, ¬ S_int x) ∨ (∀ x, S_int x) ∨
          (∃ u : ℝ, (∀ x, S_int x ↔ x ≤ u) ∨ (∀ x, S_int x ↔ x < u)) ∨
          (∃ l : ℝ, (∀ x, S_int x ↔ l ≤ x) ∨ (∀ x, S_int x ↔ l < x)) ∨
          (∃ l u : ℝ,
            (∀ x, S_int x ↔ l ≤ x ∧ x ≤ u) ∨ (∀ x, S_int x ↔ l ≤ x ∧ x < u) ∨
            (∀ x, S_int x ↔ l < x ∧ x ≤ u) ∨ (∀ x, S_int x ↔ l < x ∧ x < u))) →
        |syrSumLaw d (fun s => S_int (2 * (d : ℝ) - (s : ℝ))) -
            ssrwProb (2 * d) (fun w => S_int (ssrwPos (2 * d) w : ℝ))| ≤
          C_1D / Real.sqrt (d : ℝ) := by
  obtain ⟨C_BE, hCBE_pos, hBE⟩ := syrSumLaw_berry_esseen
  refine ⟨2 * (C_BE + 603), by positivity, fun {d} hd S_int hS => ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrt_d : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hrt_2d : 0 < Real.sqrt (2 * (d : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hrt_2d_ge : Real.sqrt (d : ℝ) ≤ Real.sqrt (2 * (d : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  have hrt_2d_cast : Real.sqrt ((2 * d : ℕ) : ℝ) = Real.sqrt (2 * (d : ℝ)) := by push_cast; rfl
  have hsyr_le : ∀ u : ℝ,
      |syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ u) - gaussianCDF (u / Real.sqrt (2 * (d : ℝ)))| ≤
        (C_BE + 1) / Real.sqrt (d : ℝ) := by
    intro u
    set a : ℝ := 2 * (d : ℝ) - u
    have hcompl := syrSumLaw_add_compl d (fun s => (s : ℝ) < a)
    have hrew_ge : syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ u) = 1 - syrSumLaw d (fun s => (s : ℝ) < a) := by
      have hcongr : syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ u) = syrSumLaw d (fun s => ¬ ((s : ℝ) < a)) := by
        apply syrSumLaw_congr; intro s; dsimp only [a]; constructor <;> intro h <;> linarith
      rw [hcongr]; linarith
    rw [hrew_ge]
    by_cases ha : a ≤ 0
    · have h0 : syrSumLaw d (fun s => (s : ℝ) < a) = 0 := by
        rw [syrSumLaw_congr d (F := fun _ => False) (by
          intro s; simp only [iff_false, not_lt]; linarith [Nat.cast_nonneg (α := ℝ) s]), syrSumLaw_false_rf]
      have hle0 : syrSumLaw d (fun s => (s : ℝ) ≤ a) = 0 := by
        have hsub : syrSumLaw d (fun s => (s : ℝ) ≤ a) ≤ syrSumLaw d (fun s => s = 0) :=
          syrSumLaw_mono d (fun s hs => by
            have : (s : ℝ) ≤ 0 := le_trans hs ha
            exact_mod_cast le_antisymm this (Nat.cast_nonneg s))
        have hz : syrSumLaw d (fun s => s = 0) = 0 := by
          rw [← syrSumExp_indicator]
          unfold syrSumExp
          have htr : syrSumExpTrunc d (fun S => @ite ℝ (S = 0) (Classical.propDecidable _) 1 0) = fun _ => (0 : ℝ) := by
            funext L; unfold syrSumExpTrunc
            apply Finset.sum_eq_zero; intro S _
            by_cases hS0 : S = 0
            · subst hS0; unfold syrSumProb; simp [show d ≠ 0 by omega, show 0 < d by omega]
            · simp [hS0]
          rw [htr, Set.range_const, csSup_singleton]
        linarith [syrSumLaw_nonneg d (fun s => (s : ℝ) ≤ a)]
      have hbe := hBE hd (-u / Real.sqrt (2 * (d : ℝ)))
      have ha_eq : 2 * (d : ℝ) + (-u / Real.sqrt (2 * (d : ℝ))) * Real.sqrt (2 * (d : ℝ)) = a := by
        rw [div_mul_cancel₀ _ (ne_of_gt hrt_2d)]; dsimp only [a]; ring
      rw [ha_eq, hle0] at hbe
      have hΦneg : gaussianCDF (-u / Real.sqrt (2 * (d : ℝ))) = 1 - gaussianCDF (u / Real.sqrt (2 * (d : ℝ))) := by
        rw [neg_div, gaussianCDF_neg]
      rw [hΦneg] at hbe; rw [h0]
      have hrew : 1 - 0 - gaussianCDF (u / Real.sqrt (2 * (d : ℝ))) = -(0 - (1 - gaussianCDF (u / Real.sqrt (2 * (d : ℝ))))) := by ring
      rw [hrew, abs_neg]
      exact le_trans hbe (div_le_div_of_nonneg_right (by linarith) (le_of_lt hrt_d))
    · push Not at ha
      set n : ℕ := ⌈a⌉₊ - 1
      have hceil_pos : 1 ≤ ⌈a⌉₊ := Nat.ceil_pos.mpr ha
      have hlt_iff : ∀ s : ℕ, (s : ℝ) < a ↔ (s : ℝ) ≤ (n : ℝ) := by
        intro s
        have h1 : (n : ℝ) < a := by
          by_contra hge; push Not at hge
          have : ⌈a⌉₊ ≤ n := Nat.ceil_le.mpr hge; omega
        have h2 : a ≤ ((n + 1 : ℕ) : ℝ) := by
          have : ⌈a⌉₊ = n + 1 := by omega
          rw [← this]; exact Nat.le_ceil a
        constructor
        · intro hs
          have hlt_n1 : s < n + 1 := by
            have : (s : ℝ) < ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hs h2
            exact_mod_cast this
          exact Nat.cast_le.mpr (by omega)
        · intro hs; exact lt_of_le_of_lt hs h1
      rw [syrSumLaw_congr d hlt_iff]
      set t' : ℝ := ((n : ℝ) - 2 * (d : ℝ)) / Real.sqrt (2 * (d : ℝ))
      have ht'_eq : 2 * (d : ℝ) + t' * Real.sqrt (2 * (d : ℝ)) = (n : ℝ) := by
        dsimp only [t']; rw [div_mul_cancel₀ _ (ne_of_gt hrt_2d)]; ring
      have hbe := hBE hd t'
      rw [ht'_eq] at hbe
      have hdiff_t : |t' - (-u / Real.sqrt (2 * (d : ℝ)))| ≤ 1 / Real.sqrt (d : ℝ) := by
        have hna : |((n : ℝ) - a)| ≤ 1 := by
          have h1 : (n : ℝ) < a := by
            by_contra hge; push Not at hge; have : ⌈a⌉₊ ≤ n := Nat.ceil_le.mpr hge; omega
          have h2 : a ≤ ((n + 1 : ℕ) : ℝ) := by
            have : ⌈a⌉₊ = n + 1 := by omega
            rw [← this]; exact Nat.le_ceil a
          push_cast at h2; exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hsub : t' - (-u / Real.sqrt (2 * (d : ℝ))) = ((n : ℝ) - a) / Real.sqrt (2 * (d : ℝ)) := by
          dsimp only [t', a]; ring
        rw [hsub, abs_div, abs_of_pos hrt_2d]
        exact le_trans (div_le_div_of_nonneg_right hna (le_of_lt hrt_2d))
          (div_le_div_of_nonneg_left zero_le_one hrt_d hrt_2d_ge)
      have hlip := le_trans (gaussianCDF_lipschitz_one_rf t' (-u / Real.sqrt (2 * (d : ℝ)))) hdiff_t
      have hΦneg : gaussianCDF (-u / Real.sqrt (2 * (d : ℝ))) = 1 - gaussianCDF (u / Real.sqrt (2 * (d : ℝ))) := by
        rw [neg_div, gaussianCDF_neg]
      rw [hΦneg] at hlip
      have hsum : C_BE / Real.sqrt (d : ℝ) + 1 / Real.sqrt (d : ℝ) = (C_BE + 1) / Real.sqrt (d : ℝ) := by ring
      have h1 := (abs_le.mp hbe).1; have h2 := (abs_le.mp hbe).2
      have h3 := (abs_le.mp hlip).1; have h4 := (abs_le.mp hlip).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsyr_lt : ∀ u : ℝ,
      |syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < u) - gaussianCDF (u / Real.sqrt (2 * (d : ℝ)))| ≤
        (C_BE + 1) / Real.sqrt (d : ℝ) := by
    intro u
    have hcompl := syrSumLaw_add_compl d (fun s => (s : ℝ) ≤ 2 * (d : ℝ) - u)
    have hrew : syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < u) =
        1 - syrSumLaw d (fun s => (s : ℝ) ≤ 2 * (d : ℝ) - u) := by
      have hcongr : syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < u) =
          syrSumLaw d (fun s => ¬ ((s : ℝ) ≤ 2 * (d : ℝ) - u)) := by
        apply syrSumLaw_congr; intro s; constructor <;> intro h <;> linarith
      rw [hcongr]; linarith
    rw [hrew]
    have hbe := hBE hd (-u / Real.sqrt (2 * (d : ℝ)))
    have ha_eq : 2 * (d : ℝ) + (-u / Real.sqrt (2 * (d : ℝ))) * Real.sqrt (2 * (d : ℝ)) = 2 * (d : ℝ) - u := by
      rw [div_mul_cancel₀ _ (ne_of_gt hrt_2d)]; ring
    rw [ha_eq, neg_div, gaussianCDF_neg] at hbe
    have h1 := (abs_le.mp hbe).1; have h2 := (abs_le.mp hbe).2
    have hle : C_BE / Real.sqrt (d : ℝ) ≤ (C_BE + 1) / Real.sqrt (d : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hrt_d)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hssrw_le : ∀ u : ℝ,
      |ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ u) - gaussianCDF (u / Real.sqrt (2 * (d : ℝ)))| ≤
        601 / Real.sqrt (d : ℝ) := by
    intro u
    have h := ssrw_berry_esseen (show 1 ≤ 2 * d by omega) (u / Real.sqrt (2 * (d : ℝ)))
    rw [hrt_2d_cast, div_mul_cancel₀ _ (ne_of_gt hrt_2d)] at h
    exact le_trans h (le_trans (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hrt_2d))
      (div_le_div_of_nonneg_left (by norm_num) hrt_d hrt_2d_ge))
  have hssrw_lt : ∀ u : ℝ,
      |ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < u) - gaussianCDF (u / Real.sqrt (2 * (d : ℝ)))| ≤
        601 / Real.sqrt (d : ℝ) := by
    intro u
    have h := ssrw_berry_esseen_lt (show 1 ≤ 2 * d by omega) (u / Real.sqrt (2 * (d : ℝ)))
    rw [hrt_2d_cast, div_mul_cancel₀ _ (ne_of_gt hrt_2d)] at h
    exact le_trans h (div_le_div_of_nonneg_left (by norm_num) hrt_d hrt_2d_ge)
  have hray_le : ∀ u : ℝ,
      |syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ u) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ u)| ≤
        (C_BE + 603) / Real.sqrt (d : ℝ) := by
    intro u
    have h1 := hsyr_le u; have h2 := hssrw_le u
    have htri := abs_sub_le (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ u))
      (gaussianCDF (u / Real.sqrt (2 * (d : ℝ)))) (ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ u))
    rw [abs_sub_comm (gaussianCDF _)] at htri
    have hsum : (C_BE + 1) / Real.sqrt (d : ℝ) + 601 / Real.sqrt (d : ℝ) ≤ (C_BE + 603) / Real.sqrt (d : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hrt_d)
    linarith
  have hray_lt : ∀ u : ℝ,
      |syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < u) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < u)| ≤
        (C_BE + 603) / Real.sqrt (d : ℝ) := by
    intro u
    have h1 := hsyr_lt u; have h2 := hssrw_lt u
    have htri := abs_sub_le (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < u))
      (gaussianCDF (u / Real.sqrt (2 * (d : ℝ)))) (ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < u))
    rw [abs_sub_comm (gaussianCDF _)] at htri
    have hsum : (C_BE + 1) / Real.sqrt (d : ℝ) + 601 / Real.sqrt (d : ℝ) ≤ (C_BE + 603) / Real.sqrt (d : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hrt_d)
    linarith
  have hhalf : (C_BE + 603) / Real.sqrt (d : ℝ) ≤ 2 * (C_BE + 603) / Real.sqrt (d : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hrt_d)
  have hdouble : (C_BE + 603) / Real.sqrt (d : ℝ) + (C_BE + 603) / Real.sqrt (d : ℝ) =
      2 * (C_BE + 603) / Real.sqrt (d : ℝ) := by ring
  have hsyr_diff : ∀ {A B : ℕ → Prop}, (∀ s, B s → A s) →
      syrSumLaw d (fun s => A s ∧ ¬ B s) = syrSumLaw d A - syrSumLaw d B := by
    intro A B hBA
    have hadd : syrSumLaw d (fun s => A s ∧ ¬ B s) + syrSumLaw d B = syrSumLaw d A := by
      rw [← syrSumExp_indicator, ← syrSumExp_indicator, ← syrSumExp_indicator]
      rw [← syrSumExp_add_rf d (fun s => by split_ifs <;> norm_num) (fun s => by split_ifs <;> norm_num)
        (fun s => by
          by_cases hB : B s
          · simp [hB]
          · by_cases hA : A s <;> simp [hA, hB])]
      congr 1; funext s
      by_cases hB : B s
      · have hA : A s := hBA s hB
        simp [hB, hA]
      · by_cases hA : A s <;> simp [hA, hB]
    linarith
  have hssrw_diff : ∀ {A B : (Fin (2 * d) → Bool) → Prop}, (∀ w, B w → A w) →
      ssrwProb (2 * d) (fun w => A w ∧ ¬ B w) = ssrwProb (2 * d) A - ssrwProb (2 * d) B := by
    intro A B hBA
    have hadd : ssrwProb (2 * d) (fun w => A w ∧ ¬ B w) + ssrwProb (2 * d) B = ssrwProb (2 * d) A := by
      rw [← ssrwExp_indicator, ← ssrwExp_indicator, ← ssrwExp_indicator]
      unfold ssrwExp; rw [← add_div, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro w _
      by_cases hB : B w
      · have hA : A w := hBA w hB
        simp [hB, hA]
      · by_cases hA : A w <;> simp [hA, hB]
    linarith
  rcases hS with hfalse | htrue | ⟨u, hu | hu⟩ | ⟨l, hl | hl⟩ | ⟨l, u, hlu | hlu | hlu | hlu⟩
  · rw [syrSumLaw_congr d (F := fun _ => False) (fun s => iff_of_false (hfalse _) id),
      ssrwProb_congr (2 * d) (F := fun _ => False) (fun w => iff_of_false (hfalse _) id), syrSumLaw_false_rf]
    have h1 : ssrwProb (2 * d) (fun _ => False) = 0 := by unfold ssrwProb; simp
    rw [h1, sub_self, abs_zero]; positivity
  · rw [syrSumLaw_congr d (F := fun _ => True) (fun s => iff_of_true (htrue _) trivial),
      ssrwProb_congr (2 * d) (F := fun _ => True) (fun w => iff_of_true (htrue _) trivial), syrSumLaw_true]
    have h1 : ssrwProb (2 * d) (fun _ => True) = 1 := by
      unfold ssrwProb; simp [Fintype.card_bool, Fintype.card_fin]
    rw [h1, sub_self, abs_zero]; positivity
  · rw [syrSumLaw_congr d (fun s => hu _), ssrwProb_congr (2 * d) (fun w => hu _)]
    exact le_trans (hray_le u) hhalf
  · rw [syrSumLaw_congr d (fun s => hu _), ssrwProb_congr (2 * d) (fun w => hu _)]
    exact le_trans (hray_lt u) hhalf
  · rw [syrSumLaw_congr d (F := fun s => ¬ (2 * (d : ℝ) - (s : ℝ) < l)) (fun s => (hl _).trans not_lt.symm),
      ssrwProb_congr (2 * d) (F := fun w => ¬ ((ssrwPos (2 * d) w : ℝ) < l)) (fun w => (hl _).trans not_lt.symm),
      ssrwProb_compl]
    have hcompl := syrSumLaw_add_compl d (fun s => 2 * (d : ℝ) - (s : ℝ) < l)
    have hrew : syrSumLaw d (fun s => ¬ (2 * (d : ℝ) - (s : ℝ) < l)) -
        (1 - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < l)) =
        -(syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < l) -
          ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < l)) := by linarith
    rw [hrew, abs_neg]; exact le_trans (hray_lt l) hhalf
  · rw [syrSumLaw_congr d (F := fun s => ¬ (2 * (d : ℝ) - (s : ℝ) ≤ l)) (fun s => (hl _).trans not_le.symm),
      ssrwProb_congr (2 * d) (F := fun w => ¬ ((ssrwPos (2 * d) w : ℝ) ≤ l)) (fun w => (hl _).trans not_le.symm),
      ssrwProb_compl]
    have hcompl := syrSumLaw_add_compl d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ l)
    have hrew : syrSumLaw d (fun s => ¬ (2 * (d : ℝ) - (s : ℝ) ≤ l)) -
        (1 - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ l)) =
        -(syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ l) -
          ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ l)) := by linarith
    rw [hrew, abs_neg]; exact le_trans (hray_le l) hhalf
  · by_cases hord : l ≤ u
    · rw [syrSumLaw_congr d (F := fun s => 2 * (d : ℝ) - (s : ℝ) ≤ u ∧ ¬ (2 * (d : ℝ) - (s : ℝ) < l))
          (fun s => (hlu _).trans ⟨fun ⟨h1, h2⟩ => ⟨h2, not_lt.mpr h1⟩, fun ⟨h2, h1⟩ => ⟨not_lt.mp h1, h2⟩⟩),
        ssrwProb_congr (2 * d) (F := fun w => (ssrwPos (2 * d) w : ℝ) ≤ u ∧ ¬ ((ssrwPos (2 * d) w : ℝ) < l))
          (fun w => (hlu _).trans ⟨fun ⟨h1, h2⟩ => ⟨h2, not_lt.mpr h1⟩, fun ⟨h2, h1⟩ => ⟨not_lt.mp h1, h2⟩⟩),
        hsyr_diff (fun s hs => le_trans (le_of_lt hs) hord),
        hssrw_diff (fun w hw => le_trans (le_of_lt hw) hord)]
      have hrew : (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ u) - syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < l)) -
          (ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ u) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < l)) =
          (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ u) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ u)) -
          (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < l) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < l)) := by ring
      rw [hrew]
      have htri := abs_sub
        (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ u) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ u))
        (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < l) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < l))
      linarith [htri, hray_le u, hray_lt l, hdouble]
    · rw [syrSumLaw_congr d (F := fun _ => False) (fun s => (hlu _).trans (iff_of_false (fun ⟨h1, h2⟩ => hord (le_trans h1 h2)) id)),
        ssrwProb_congr (2 * d) (F := fun _ => False) (fun w => (hlu _).trans (iff_of_false (fun ⟨h1, h2⟩ => hord (le_trans h1 h2)) id)),
        syrSumLaw_false_rf]
      have h1 : ssrwProb (2 * d) (fun _ => False) = 0 := by unfold ssrwProb; simp
      rw [h1, sub_self, abs_zero]; positivity
  · by_cases hord : l < u
    · rw [syrSumLaw_congr d (F := fun s => 2 * (d : ℝ) - (s : ℝ) < u ∧ ¬ (2 * (d : ℝ) - (s : ℝ) < l))
          (fun s => (hlu _).trans ⟨fun ⟨h1, h2⟩ => ⟨h2, not_lt.mpr h1⟩, fun ⟨h2, h1⟩ => ⟨not_lt.mp h1, h2⟩⟩),
        ssrwProb_congr (2 * d) (F := fun w => (ssrwPos (2 * d) w : ℝ) < u ∧ ¬ ((ssrwPos (2 * d) w : ℝ) < l))
          (fun w => (hlu _).trans ⟨fun ⟨h1, h2⟩ => ⟨h2, not_lt.mpr h1⟩, fun ⟨h2, h1⟩ => ⟨not_lt.mp h1, h2⟩⟩),
        hsyr_diff (fun s hs => lt_trans hs hord),
        hssrw_diff (fun w hw => lt_trans hw hord)]
      have hrew : (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < u) - syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < l)) -
          (ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < u) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < l)) =
          (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < u) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < u)) -
          (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < l) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < l)) := by ring
      rw [hrew]
      have htri := abs_sub
        (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < u) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < u))
        (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < l) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < l))
      linarith [htri, hray_lt u, hray_lt l, hdouble]
    · rw [syrSumLaw_congr d (F := fun _ => False) (fun s => (hlu _).trans (iff_of_false (fun ⟨h1, h2⟩ => hord (lt_of_le_of_lt h1 h2)) id)),
        ssrwProb_congr (2 * d) (F := fun _ => False) (fun w => (hlu _).trans (iff_of_false (fun ⟨h1, h2⟩ => hord (lt_of_le_of_lt h1 h2)) id)),
        syrSumLaw_false_rf]
      have h1 : ssrwProb (2 * d) (fun _ => False) = 0 := by unfold ssrwProb; simp
      rw [h1, sub_self, abs_zero]; positivity
  · by_cases hord : l < u
    · rw [syrSumLaw_congr d (F := fun s => 2 * (d : ℝ) - (s : ℝ) ≤ u ∧ ¬ (2 * (d : ℝ) - (s : ℝ) ≤ l))
          (fun s => (hlu _).trans ⟨fun ⟨h1, h2⟩ => ⟨h2, not_le.mpr h1⟩, fun ⟨h2, h1⟩ => ⟨not_le.mp h1, h2⟩⟩),
        ssrwProb_congr (2 * d) (F := fun w => (ssrwPos (2 * d) w : ℝ) ≤ u ∧ ¬ ((ssrwPos (2 * d) w : ℝ) ≤ l))
          (fun w => (hlu _).trans ⟨fun ⟨h1, h2⟩ => ⟨h2, not_le.mpr h1⟩, fun ⟨h2, h1⟩ => ⟨not_le.mp h1, h2⟩⟩),
        hsyr_diff (fun s hs => le_trans hs (le_of_lt hord)),
        hssrw_diff (fun w hw => le_trans hw (le_of_lt hord))]
      have hrew : (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ u) - syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ l)) -
          (ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ u) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ l)) =
          (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ u) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ u)) -
          (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ l) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ l)) := by ring
      rw [hrew]
      have htri := abs_sub
        (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ u) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ u))
        (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ l) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ l))
      linarith [htri, hray_le u, hray_le l, hdouble]
    · rw [syrSumLaw_congr d (F := fun _ => False) (fun s => (hlu _).trans (iff_of_false (fun ⟨h1, h2⟩ => hord (lt_of_lt_of_le h1 h2)) id)),
        ssrwProb_congr (2 * d) (F := fun _ => False) (fun w => (hlu _).trans (iff_of_false (fun ⟨h1, h2⟩ => hord (lt_of_lt_of_le h1 h2)) id)),
        syrSumLaw_false_rf]
      have h1 : ssrwProb (2 * d) (fun _ => False) = 0 := by unfold ssrwProb; simp
      rw [h1, sub_self, abs_zero]; positivity
  · by_cases hord : l < u
    · rw [syrSumLaw_congr d (F := fun s => 2 * (d : ℝ) - (s : ℝ) < u ∧ ¬ (2 * (d : ℝ) - (s : ℝ) ≤ l))
          (fun s => (hlu _).trans ⟨fun ⟨h1, h2⟩ => ⟨h2, not_le.mpr h1⟩, fun ⟨h2, h1⟩ => ⟨not_le.mp h1, h2⟩⟩),
        ssrwProb_congr (2 * d) (F := fun w => (ssrwPos (2 * d) w : ℝ) < u ∧ ¬ ((ssrwPos (2 * d) w : ℝ) ≤ l))
          (fun w => (hlu _).trans ⟨fun ⟨h1, h2⟩ => ⟨h2, not_le.mpr h1⟩, fun ⟨h2, h1⟩ => ⟨not_le.mp h1, h2⟩⟩),
        hsyr_diff (fun s hs => lt_of_le_of_lt hs hord),
        hssrw_diff (fun w hw => lt_of_le_of_lt hw hord)]
      have hrew : (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < u) - syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ l)) -
          (ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < u) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ l)) =
          (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < u) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < u)) -
          (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ l) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ l)) := by ring
      rw [hrew]
      have htri := abs_sub
        (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) < u) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) < u))
        (syrSumLaw d (fun s => 2 * (d : ℝ) - (s : ℝ) ≤ l) - ssrwProb (2 * d) (fun w => (ssrwPos (2 * d) w : ℝ) ≤ l))
      linarith [htri, hray_lt u, hray_le l, hdouble]
    · rw [syrSumLaw_congr d (F := fun _ => False) (fun s => (hlu _).trans (iff_of_false (fun ⟨h1, h2⟩ => hord (lt_trans h1 h2)) id)),
        ssrwProb_congr (2 * d) (F := fun _ => False) (fun w => (hlu _).trans (iff_of_false (fun ⟨h1, h2⟩ => hord (lt_trans h1 h2)) id)),
        syrSumLaw_false_rf]
      have h1 : ssrwProb (2 * d) (fun _ => False) = 0 := by unfold ssrwProb; simp
      rw [h1, sub_self, abs_zero]; positivity

/-- Hybrid interpolation expectation: first `k` coordinates drawn from `syrSumExp d`, remaining `m` coordinates
drawn from variance-matched `2d`-step SSRW blocks. -/
private noncomputable def hybridExp (d k m : ℕ) (E : List ℝ → Prop) : ℝ :=
  syrProcessExp (List.replicate k d) (fun ss =>
    ssrwExp (m * (2 * d)) (fun w => if E (ss.map (fun s => 2 * (d : ℝ) - (s : ℝ)) ++ ssrwBlocks m (2 * d) w) then 1 else 0))

/-- **Theorem 4.4 (`lindeberg_coord_interval_swap`) — Exact Zero-Smoothing Single-Interval Lindeberg Swap**:
There exists an absolute constant `C_L > 0` such that for EVERY `K ≥ 1`, EVERY `d ≥ 1`, and EVERY
event `E : List ℝ → Prop` satisfying `IsCoordInterval K E`,
`|syrGridProb K d E - ssrwGridProb K d E| ≤ C_L * K / √d`. -/
theorem lindeberg_coord_interval_swap :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ {K d : ℕ}, 1 ≤ K → 1 ≤ d → ∀ {E : List ℝ → Prop}, IsCoordInterval K E →
        |syrGridProb K d E - ssrwGridProb K d E| ≤ C_L * (K : ℝ) / Real.sqrt (d : ℝ) := by
  obtain ⟨C_1D, hC1D_pos, h1D⟩ := single_interval_syr_ssrw_diff_rf
  refine ⟨C_1D, hC1D_pos, fun {K d} hK hd {E} hE => ?_⟩
  -- Endpoints of `hybridExp`: `k = K, m = 0` is `syrGridProb K d E`; `k = 0, m = K` is `ssrwGridProb K d E`!
  have hstart : hybridExp d K 0 E = syrGridProb K d E := by
    unfold hybridExp syrGridProb syrProcessLaw
    congr 1; funext ss
    simp only [ssrwBlocks_zero, List.append_nil]
    unfold ssrwExp
    simp
  have hend : hybridExp d 0 K E = ssrwGridProb K d E := by
    unfold hybridExp ssrwGridProb
    simp only [List.replicate_zero, syrProcessExp]
    exact ssrwExp_indicator (K * (2 * d)) _
  -- One-step swap: `|hybridExp d (k + 1) m E - hybridExp d k (m + 1) E| ≤ C_1D / √d` whenever `k + 1 + m = K`!
  have hstep : ∀ k m : ℕ, k + 1 + m = K →
      |hybridExp d (k + 1) m E - hybridExp d k (m + 1) E| ≤ C_1D / Real.sqrt (d : ℝ) := by
    intro k m hkm
    have hrep_append : ∀ (a : ℕ) (f : List ℕ → ℝ),
        syrProcessExp (List.replicate a d ++ [d]) f =
          syrProcessExp (List.replicate a d) (fun ss => syrSumExp d (fun s => f (ss ++ [s]))) := by
      intro a; induction a with
      | zero => intro f; simp [syrProcessExp]
      | succ a ih =>
          intro f
          rw [List.replicate_succ, List.cons_append, syrProcessExp, syrProcessExp]
          congr 1; funext s₀
          exact ih (fun rest => f (s₀ :: rest))
    have hrep_eq : List.replicate (k + 1) d = List.replicate k d ++ [d] := by
      rw [List.replicate_add]; rfl
    have hL : hybridExp d (k + 1) m E =
        syrProcessExp (List.replicate k d) (fun ss =>
          syrSumExp d (fun s =>
            ssrwExp (m * (2 * d)) (fun w =>
              if E (ss.map (fun t => 2 * (d : ℝ) - (t : ℝ)) ++ (2 * (d : ℝ) - (s : ℝ)) :: ssrwBlocks m (2 * d) w)
              then 1 else 0))) := by
      unfold hybridExp; rw [hrep_eq, hrep_append k]
      congr 1; funext ss; congr 1; funext s; congr 1; funext w
      simp [List.map_append]
    have hR : hybridExp d k (m + 1) E =
        syrProcessExp (List.replicate k d) (fun ss =>
          ssrwExp (2 * d) (fun w₀ =>
            ssrwExp (m * (2 * d)) (fun w =>
              if E (ss.map (fun t => 2 * (d : ℝ) - (t : ℝ)) ++ (ssrwPos (2 * d) w₀ : ℝ) :: ssrwBlocks m (2 * d) w)
              then 1 else 0))) := by
      unfold hybridExp
      congr 1; funext ss
      rw [ssrwExp_block_succ m (2 * d)]
      congr 1; funext w₀; congr 1; funext w
      rw [ssrwBlocks_succ_eq m (2 * d) w₀ w]
    rw [hL, hR]
    have hssrw_bd : ∀ (N : ℕ) (P : (Fin N → Bool) → Prop),
        0 ≤ ssrwExp N (fun w => if P w then (1 : ℝ) else 0) ∧
          ssrwExp N (fun w => if P w then (1 : ℝ) else 0) ≤ 1 := by
      intro N P; rw [ssrwExp_indicator]; exact ⟨ssrwProb_nonneg N P, ssrwProb_le_one N P⟩
    refine syrProcessExp_abs_sub_le_rf (List.replicate k d)
      (fun ss => syrSumExp_nonneg d (fun s => (hssrw_bd _ _).1) (fun s => (hssrw_bd _ _).2))
      (fun ss => syrSumExp_le_one d fun s => (hssrw_bd _ _).2)
      (fun ss => by
        unfold ssrwExp; exact div_nonneg (Finset.sum_nonneg fun w₀ _ => (hssrw_bd _ _).1) (by positivity))
      (fun ss => by
        unfold ssrwExp; rw [div_le_one (by positivity)]
        have h1 : ∑ w₀ : Fin (2 * d) → Bool,
            ssrwExp (m * (2 * d)) (fun w => if E (ss.map (fun t => 2 * (d : ℝ) - (t : ℝ)) ++
              (ssrwPos (2 * d) w₀ : ℝ) :: ssrwBlocks m (2 * d) w) then (1 : ℝ) else 0) ≤
            ∑ _w₀ : Fin (2 * d) → Bool, (1 : ℝ) := Finset.sum_le_sum fun w₀ _ => (hssrw_bd _ _).2
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at h1; exact h1)
      (by positivity) ?_
    intro ss hlen
    have hpre_len : (ss.map (fun t => 2 * (d : ℝ) - (t : ℝ))).length = k := by
      simp [hlen]
    set pre : List ℝ := ss.map (fun t => 2 * (d : ℝ) - (t : ℝ))
    set W_fin : Finset (Fin (m * (2 * d)) → Bool) := Finset.univ
    have hcardW : (W_fin.card : ℝ) = (2 : ℝ) ^ (m * (2 * d)) := by
      dsimp only [W_fin]; rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast; rfl
    have hc_pos : (0 : ℝ) < 1 / (2 : ℝ) ^ (m * (2 * d)) := by positivity
    have hc_le1 : 1 / (2 : ℝ) ^ (m * (2 * d)) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have hL_swap :
        syrSumExp d (fun s : ℕ => ssrwExp (m * (2 * d)) (fun w => if E (pre ++ (2 * (d : ℝ) - (s : ℝ)) :: ssrwBlocks m (2 * d) w) then (1 : ℝ) else 0)) =
        ssrwExp (m * (2 * d)) (fun w => syrSumLaw d (fun s : ℕ => E (pre ++ (2 * (d : ℝ) - (s : ℝ)) :: ssrwBlocks m (2 * d) w))) := by
      have hrew : (fun s : ℕ => ssrwExp (m * (2 * d)) (fun w => if E (pre ++ (2 * (d : ℝ) - (s : ℝ)) :: ssrwBlocks m (2 * d) w) then (1 : ℝ) else 0)) =
          fun s : ℕ => ∑ w ∈ W_fin, (1 / (2 : ℝ) ^ (m * (2 * d))) * (if E (pre ++ (2 * (d : ℝ) - (s : ℝ)) :: ssrwBlocks m (2 * d) w) then (1 : ℝ) else 0) := by
        funext s; unfold ssrwExp; rw [← Finset.mul_sum, one_div_mul_eq_div]
      rw [hrew, syrSumExp_finset_sum_rf d W_fin
        (fun w (s : ℕ) => (1 / (2 : ℝ) ^ (m * (2 * d))) * (if E (pre ++ (2 * (d : ℝ) - (s : ℝ)) :: ssrwBlocks m (2 * d) w) then (1 : ℝ) else 0))
        (fun w _ s => by split_ifs <;> positivity)
        (fun s => by
          calc ∑ w ∈ W_fin, (1 / (2 : ℝ) ^ (m * (2 * d))) * (if E (pre ++ (2 * (d : ℝ) - (s : ℝ)) :: ssrwBlocks m (2 * d) w) then (1 : ℝ) else 0)
              ≤ ∑ _w ∈ W_fin, (1 / (2 : ℝ) ^ (m * (2 * d))) :=
                Finset.sum_le_sum fun w _ => by split_ifs <;> linarith
            _ = (W_fin.card : ℝ) * (1 / (2 : ℝ) ^ (m * (2 * d))) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = 1 := by rw [hcardW, mul_one_div_cancel (by positivity)])]
      unfold ssrwExp
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [syrSumExp_mul_const_rf d (le_of_lt hc_pos) hc_le1 (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num),
        syrSumExp_indicator, one_div_mul_eq_div]
    have hR_swap :
        ssrwExp (2 * d) (fun w₀ => ssrwExp (m * (2 * d)) (fun w => if E (pre ++ (ssrwPos (2 * d) w₀ : ℝ) :: ssrwBlocks m (2 * d) w) then (1 : ℝ) else 0)) =
        ssrwExp (m * (2 * d)) (fun w => ssrwProb (2 * d) (fun w₀ => E (pre ++ (ssrwPos (2 * d) w₀ : ℝ) :: ssrwBlocks m (2 * d) w))) := by
      simp_rw [← ssrwExp_indicator]; unfold ssrwExp
      rw [← Finset.sum_div, div_div, Finset.sum_comm, ← Finset.sum_div, div_div, mul_comm ((2 : ℝ) ^ (2 * d))]
    rw [hL_swap, hR_swap]
    unfold ssrwExp
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m * (2 * d))),
      div_le_iff₀ (by positivity)]
    calc |∑ w : Fin (m * (2 * d)) → Bool,
            (syrSumLaw d (fun s => E (pre ++ (2 * (d : ℝ) - (s : ℝ)) :: ssrwBlocks m (2 * d) w)) -
             ssrwProb (2 * d) (fun w₀ => E (pre ++ (ssrwPos (2 * d) w₀ : ℝ) :: ssrwBlocks m (2 * d) w)))|
        ≤ ∑ w : Fin (m * (2 * d)) → Bool,
            |syrSumLaw d (fun s => E (pre ++ (2 * (d : ℝ) - (s : ℝ)) :: ssrwBlocks m (2 * d) w)) -
             ssrwProb (2 * d) (fun w₀ => E (pre ++ (ssrwPos (2 * d) w₀ : ℝ) :: ssrwBlocks m (2 * d) w))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w : Fin (m * (2 * d)) → Bool, C_1D / Real.sqrt (d : ℝ) := by
          apply Finset.sum_le_sum; intro w _
          have hsuf_len : (ssrwBlocks m (2 * d) w).length = m := ssrwBlocks_length m (2 * d) w
          obtain ⟨S_int, hiff, hshape⟩ := hE pre (ssrwBlocks m (2 * d) w) (by omega)
          rw [syrSumLaw_congr d (fun s => hiff _), ssrwProb_congr (2 * d) (fun w₀ => hiff _)]
          exact h1D hd S_int hshape
      _ = C_1D / Real.sqrt (d : ℝ) * (2 : ℝ) ^ (m * (2 * d)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  -- Telescope `hybridExp d K 0 E - hybridExp d 0 K E = ∑_{j < K} (hybridExp d (j + 1) (K - 1 - j) - hybridExp d j (K - j))`!
  rw [← hstart, ← hend]
  have htel : ∀ r ≤ K, |hybridExp d r (K - r) E - hybridExp d 0 K E| ≤ C_1D * (r : ℝ) / Real.sqrt (d : ℝ) := by
    intro r hr; induction r with
    | zero => simp
    | succ r ih =>
        have h1 := hstep r (K - (r + 1)) (by omega)
        have h2 := ih (by omega)
        have hsub : K - r = (K - (r + 1)) + 1 := by omega
        rw [hsub] at h2
        have htri := abs_sub_le (hybridExp d (r + 1) (K - (r + 1)) E) (hybridExp d r (K - (r + 1) + 1) E) (hybridExp d 0 K E)
        have hadd : C_1D / Real.sqrt (d : ℝ) + C_1D * (r : ℝ) / Real.sqrt (d : ℝ) =
            C_1D * ((r + 1 : ℕ) : ℝ) / Real.sqrt (d : ℝ) := by push_cast; ring
        linarith
  simpa using htel K le_rfl

/-! #### Verification of `IsCoordInterval K` for All Four Extremal Events -/

/-- Prefix sum helper: when `xs = pre ++ x :: suf`, `(xs.take j).sum` is independent of `x` for `j ≤ pre.length`,
and equals `x + (pre.sum + (suf.take (j - pre.length - 1)).sum)` for `pre.length < j`. -/
private theorem take_sum_append_cons_rf (pre suf : List ℝ) (x : ℝ) (j : ℕ) :
    ((pre ++ x :: suf).take j).sum =
      if j ≤ pre.length then (pre.take j).sum
      else x + (pre.sum + (suf.take (j - pre.length - 1)).sum) := by
  by_cases hj : j ≤ pre.length
  · simp only [hj, ↓reduceIte, List.take_append_of_le_length hj]
  · simp only [hj, ↓reduceIte]
    have hj_gt : pre.length < j := not_le.mp hj
    have htake : (pre ++ x :: suf).take j = pre ++ x :: suf.take (j - pre.length - 1) := by
      rw [List.take_append]
      have h1 : pre.take j = pre := List.take_of_length_le (le_of_lt hj_gt)
      have h2 : j - pre.length = (j - pre.length - 1) + 1 := by omega
      rw [h1, h2]; rfl
    rw [htake, List.sum_append, List.sum_cons]; ring

theorem isCoordInterval_running_max (K : ℕ) (a : ℝ) :
    IsCoordInterval K (fun xs => ∀ j ∈ Finset.Icc 1 K, (xs.take j).sum ≤ a) := by
  intro pre suf hlen
  set J_hi : Finset ℕ := (Finset.Icc 1 K).filter (fun j => pre.length < j)
  have hJ_ne : J_hi.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega⟩⟩
  by_cases hpre : ∀ j ∈ Finset.Icc 1 K, j ≤ pre.length → (pre.take j).sum ≤ a
  · set u : ℝ := J_hi.inf' hJ_ne (fun j => a - (pre.sum + (suf.take (j - pre.length - 1)).sum))
    refine ⟨fun x => x ≤ u, fun x => ?_, Or.inr (Or.inr (Or.inl ⟨u, Or.inl fun _ => Iff.rfl⟩))⟩
    constructor
    · intro h
      refine Finset.le_inf' hJ_ne _ fun j hj => ?_
      rcases Finset.mem_filter.mp hj with ⟨hjI, hjgt⟩
      have h1 := h j hjI
      have hnot : ¬ j ≤ pre.length := not_le.mpr hjgt
      rw [take_sum_append_cons_rf] at h1; simp only [hnot, ↓reduceIte] at h1; linarith
    · intro hx j hjI
      rw [take_sum_append_cons_rf]
      by_cases hj : j ≤ pre.length
      · simp only [hj, ↓reduceIte]; exact hpre j hjI hj
      · simp only [hj, ↓reduceIte]
        have hjmem : j ∈ J_hi := Finset.mem_filter.mpr ⟨hjI, not_le.mp hj⟩
        have hle := Finset.inf'_le (f := fun j => a - (pre.sum + (suf.take (j - pre.length - 1)).sum)) hjmem
        linarith
  · refine ⟨fun _ => False, fun x => ?_, Or.inl fun _ => id⟩
    simp only [iff_false]; intro h; apply hpre; intro j hjI hj
    have h1 := h j hjI; rw [take_sum_append_cons_rf] at h1; simpa only [hj, ↓reduceIte] using h1

theorem isCoordInterval_running_max_lt (K : ℕ) (a : ℝ) :
    IsCoordInterval K (fun xs => ∀ j ∈ Finset.Icc 1 K, (xs.take j).sum < a) := by
  intro pre suf hlen
  set J_hi : Finset ℕ := (Finset.Icc 1 K).filter (fun j => pre.length < j)
  have hJ_ne : J_hi.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega⟩⟩
  by_cases hpre : ∀ j ∈ Finset.Icc 1 K, j ≤ pre.length → (pre.take j).sum < a
  · set u : ℝ := J_hi.inf' hJ_ne (fun j => a - (pre.sum + (suf.take (j - pre.length - 1)).sum))
    refine ⟨fun x => x < u, fun x => ?_, Or.inr (Or.inr (Or.inl ⟨u, Or.inr fun _ => Iff.rfl⟩))⟩
    constructor
    · intro h; dsimp only [u]
      rw [Finset.lt_inf'_iff]; intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjI, hjgt⟩
      have h1 := h j hjI
      have hnot : ¬ j ≤ pre.length := not_le.mpr hjgt
      rw [take_sum_append_cons_rf] at h1; simp only [hnot, ↓reduceIte] at h1; linarith
    · intro hx j hjI
      rw [take_sum_append_cons_rf]
      by_cases hj : j ≤ pre.length
      · simp only [hj, ↓reduceIte]; exact hpre j hjI hj
      · simp only [hj, ↓reduceIte]
        have hjmem : j ∈ J_hi := Finset.mem_filter.mpr ⟨hjI, not_le.mp hj⟩
        have hle := Finset.inf'_le (f := fun j => a - (pre.sum + (suf.take (j - pre.length - 1)).sum)) hjmem
        linarith
  · refine ⟨fun _ => False, fun x => ?_, Or.inl fun _ => id⟩
    simp only [iff_false]; intro h; apply hpre; intro j hjI hj
    have h1 := h j hjI; rw [take_sum_append_cons_rf] at h1; simpa only [hj, ↓reduceIte] using h1

theorem isCoordInterval_running_min (K : ℕ) (b : ℝ) :
    IsCoordInterval K (fun xs => ∀ j ∈ Finset.Icc 1 K, -b ≤ (xs.take j).sum) := by
  intro pre suf hlen
  set J_hi : Finset ℕ := (Finset.Icc 1 K).filter (fun j => pre.length < j)
  have hJ_ne : J_hi.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega⟩⟩
  by_cases hpre : ∀ j ∈ Finset.Icc 1 K, j ≤ pre.length → -b ≤ (pre.take j).sum
  · set l : ℝ := J_hi.sup' hJ_ne (fun j => -b - (pre.sum + (suf.take (j - pre.length - 1)).sum))
    refine ⟨fun x => l ≤ x, fun x => ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨l, Or.inl fun _ => Iff.rfl⟩)))⟩
    constructor
    · intro h
      refine Finset.sup'_le hJ_ne _ fun j hj => ?_
      rcases Finset.mem_filter.mp hj with ⟨hjI, hjgt⟩
      have h1 := h j hjI
      have hnot : ¬ j ≤ pre.length := not_le.mpr hjgt
      rw [take_sum_append_cons_rf] at h1; simp only [hnot, ↓reduceIte] at h1; linarith
    · intro hx j hjI
      rw [take_sum_append_cons_rf]
      by_cases hj : j ≤ pre.length
      · simp only [hj, ↓reduceIte]; exact hpre j hjI hj
      · simp only [hj, ↓reduceIte]
        have hjmem : j ∈ J_hi := Finset.mem_filter.mpr ⟨hjI, not_le.mp hj⟩
        have hle := Finset.le_sup' (f := fun j => -b - (pre.sum + (suf.take (j - pre.length - 1)).sum)) hjmem
        linarith
  · refine ⟨fun _ => False, fun x => ?_, Or.inl fun _ => id⟩
    simp only [iff_false]; intro h; apply hpre; intro j hjI hj
    have h1 := h j hjI; rw [take_sum_append_cons_rf] at h1; simpa only [hj, ↓reduceIte] using h1

theorem isCoordInterval_joint_max_lt_end_le (K : ℕ) (a b : ℝ) :
    IsCoordInterval K (fun xs => (∀ j ∈ Finset.Icc 1 K, (xs.take j).sum < a) ∧ xs.sum ≤ b) := by
  intro pre suf hlen
  set J_hi : Finset ℕ := (Finset.Icc 1 K).filter (fun j => pre.length < j)
  have hJ_ne : J_hi.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega⟩⟩
  by_cases hpre : ∀ j ∈ Finset.Icc 1 K, j ≤ pre.length → (pre.take j).sum < a
  · set u₁ : ℝ := J_hi.inf' hJ_ne (fun j => a - (pre.sum + (suf.take (j - pre.length - 1)).sum))
    set u₂ : ℝ := b - (pre.sum + suf.sum)
    have hequiv : ∀ x : ℝ, ((∀ j ∈ Finset.Icc 1 K, ((pre ++ x :: suf).take j).sum < a) ∧ (pre ++ x :: suf).sum ≤ b) ↔
        (x < u₁ ∧ x ≤ u₂) := by
      intro x
      have hsum : (pre ++ x :: suf).sum = x + (pre.sum + suf.sum) := by rw [List.sum_append, List.sum_cons]; ring
      rw [hsum]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, by linarith⟩
        rw [Finset.lt_inf'_iff]; intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjI, hjgt⟩
        have hj1 := h1 j hjI
        have hnot : ¬ j ≤ pre.length := not_le.mpr hjgt
        rw [take_sum_append_cons_rf] at hj1; simp only [hnot, ↓reduceIte] at hj1; linarith
      · rintro ⟨hx1, hx2⟩
        refine ⟨fun j hjI => ?_, by linarith⟩
        rw [take_sum_append_cons_rf]
        by_cases hj : j ≤ pre.length
        · simp only [hj, ↓reduceIte]; exact hpre j hjI hj
        · simp only [hj, ↓reduceIte]
          have hjmem : j ∈ J_hi := Finset.mem_filter.mpr ⟨hjI, not_le.mp hj⟩
          have hle := Finset.inf'_le (f := fun j => a - (pre.sum + (suf.take (j - pre.length - 1)).sum)) hjmem
          linarith
    by_cases hcmp : u₁ ≤ u₂
    · refine ⟨fun x => x < u₁, fun x => ?_, Or.inr (Or.inr (Or.inl ⟨u₁, Or.inr fun _ => Iff.rfl⟩))⟩
      dsimp only; rw [hequiv x]; constructor <;> intro h
      · exact h.1
      · exact ⟨h, le_trans (le_of_lt h) hcmp⟩
    · refine ⟨fun x => x ≤ u₂, fun x => ?_, Or.inr (Or.inr (Or.inl ⟨u₂, Or.inl fun _ => Iff.rfl⟩))⟩
      dsimp only; rw [hequiv x]; constructor <;> intro h
      · exact h.2
      · exact ⟨lt_of_le_of_lt h (not_le.mp hcmp), h⟩
  · refine ⟨fun _ => False, fun x => ?_, Or.inl fun _ => id⟩
    simp only [iff_false]; rintro ⟨h, _⟩; apply hpre; intro j hjI hj
    have h1 := h j hjI; rw [take_sum_append_cons_rf] at h1; simpa only [hj, ↓reduceIte] using h1

theorem isCoordInterval_two_sided (K : ℕ) (a b : ℝ) :
    IsCoordInterval K (fun xs => ∀ j ∈ Finset.Icc 1 K, -b ≤ (xs.take j).sum ∧ (xs.take j).sum ≤ a) := by
  intro pre suf hlen
  set J_hi : Finset ℕ := (Finset.Icc 1 K).filter (fun j => pre.length < j)
  have hJ_ne : J_hi.Nonempty := ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by omega⟩⟩
  by_cases hpre : ∀ j ∈ Finset.Icc 1 K, j ≤ pre.length → -b ≤ (pre.take j).sum ∧ (pre.take j).sum ≤ a
  · set l : ℝ := J_hi.sup' hJ_ne (fun j => -b - (pre.sum + (suf.take (j - pre.length - 1)).sum))
    set u : ℝ := J_hi.inf' hJ_ne (fun j => a - (pre.sum + (suf.take (j - pre.length - 1)).sum))
    refine ⟨fun x => l ≤ x ∧ x ≤ u, fun x => ?_,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨l, u, Or.inl fun _ => Iff.rfl⟩)))⟩
    constructor
    · intro h
      refine ⟨Finset.sup'_le hJ_ne _ fun j hj => ?_, Finset.le_inf' hJ_ne _ fun j hj => ?_⟩
      · rcases Finset.mem_filter.mp hj with ⟨hjI, hjgt⟩
        have h1 := (h j hjI).1; have hnot : ¬ j ≤ pre.length := not_le.mpr hjgt
        rw [take_sum_append_cons_rf] at h1; simp only [hnot, ↓reduceIte] at h1; linarith
      · rcases Finset.mem_filter.mp hj with ⟨hjI, hjgt⟩
        have h1 := (h j hjI).2; have hnot : ¬ j ≤ pre.length := not_le.mpr hjgt
        rw [take_sum_append_cons_rf] at h1; simp only [hnot, ↓reduceIte] at h1; linarith
    · rintro ⟨hl, hu⟩ j hjI
      rw [take_sum_append_cons_rf]
      by_cases hj : j ≤ pre.length
      · simp only [hj, ↓reduceIte]; exact hpre j hjI hj
      · simp only [hj, ↓reduceIte]
        have hjmem : j ∈ J_hi := Finset.mem_filter.mpr ⟨hjI, not_le.mp hj⟩
        have h1 := Finset.le_sup' (f := fun j => -b - (pre.sum + (suf.take (j - pre.length - 1)).sum)) hjmem
        have h2 := Finset.inf'_le (f := fun j => a - (pre.sum + (suf.take (j - pre.length - 1)).sum)) hjmem
        exact ⟨by linarith, by linarith⟩
  · refine ⟨fun _ => False, fun x => ?_, Or.inl fun _ => id⟩
    simp only [iff_false]; intro h; apply hpre; intro j hjI hj
    have h1 := h j hjI; rw [take_sum_append_cons_rf] at h1; simpa only [hj, ↓reduceIte] using h1

end LindebergCoordIntervalSwap

/-! ### Section 3: André's Exact Discrete Reflection Bijection, Exact Iterated Two-Sided Reflection, & `bmSupCDF` -/

section AndreReflectionAndBMSupCDF

open scoped Classical

private theorem ssrwPos_ivt_up {N : ℕ} (w : Fin N → Bool) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ N → ∀ {y : ℤ}, ssrwPos a w ≤ y → y ≤ ssrwPos b w →
      ∃ k, a ≤ k ∧ k ≤ b ∧ ssrwPos k w = y := by
  intro a b hab hbN y hlo hhi
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact ⟨0, le_rfl, le_rfl, le_antisymm hlo hhi⟩
  | succ b ih =>
      by_cases hab' : a = b + 1
      · subst hab'; exact ⟨b + 1, le_rfl, le_rfl, le_antisymm hlo hhi⟩
      · have hab_le : a ≤ b := by omega
        by_cases hyb : y ≤ ssrwPos b w
        · rcases ih hab_le (by omega) hyb with ⟨k, hka, hkb, hk⟩
          exact ⟨k, hka, by omega, hk⟩
        · push Not at hyb
          have hstep := ssrwPos_succ (show b < N by omega) w
          have hst1 : ssrwStep (w ⟨b, by omega⟩) ≤ 1 := by cases w ⟨b, by omega⟩ <;> decide
          exact ⟨b + 1, by omega, le_rfl, by omega⟩

private theorem ssrwPos_ivt_down {N : ℕ} (w : Fin N → Bool) {a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N)
    {y : ℤ} (hlo : ssrwPos b w ≤ y) (hhi : y ≤ ssrwPos a w) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ ssrwPos k w = y := by
  have hup := ssrwPos_ivt_up (fun i => !(w i)) hab hbN (y := -y)
    (by rw [ssrwPos_neg]; omega) (by rw [ssrwPos_neg]; omega)
  rcases hup with ⟨k, hka, hkb, hk⟩
  rw [ssrwPos_neg] at hk
  exact ⟨k, hka, hkb, by omega⟩

/-- Reflect a walk `w : Fin N → Bool` strictly after step `τ` (`i.val ≥ τ`). -/
def ssrwReflectAt {N : ℕ} (τ : ℕ) (w : Fin N → Bool) : Fin N → Bool :=
  fun i => if i.val < τ then w i else !(w i)

private theorem ssrwReflectAt_invol {N : ℕ} (τ : ℕ) (w : Fin N → Bool) :
    ssrwReflectAt τ (ssrwReflectAt τ w) = w := by
  funext i; unfold ssrwReflectAt; by_cases h : i.val < τ <;> simp [h]

private theorem ssrwPos_reflectAt_le {N : ℕ} {τ k : ℕ} (hk : k ≤ τ) (w : Fin N → Bool) :
    ssrwPos k (ssrwReflectAt τ w) = ssrwPos k w := by
  unfold ssrwPos ssrwReflectAt
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i.val < τ := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hk
  simp [hlt]

private theorem ssrwPos_reflectAt_ge {N : ℕ} {τ k : ℕ} (hτk : τ ≤ k) (hkN : k ≤ N) (w : Fin N → Bool) :
    ssrwPos k (ssrwReflectAt τ w) = 2 * ssrwPos τ w - ssrwPos k w := by
  induction k, hτk using Nat.le_induction with
  | base => rw [ssrwPos_reflectAt_le le_rfl w]; ring
  | succ k hτk ih =>
      have hklt : k < N := by omega
      rw [ssrwPos_succ hklt (ssrwReflectAt τ w), ssrwPos_succ hklt w, ih (by omega)]
      have hnot : ¬ (k < τ) := by omega
      have hst : ssrwReflectAt τ w ⟨k, hklt⟩ = !(w ⟨k, hklt⟩) := by unfold ssrwReflectAt; simp [hnot]
      rw [hst, ssrwStep_neg]; ring

/-- **Theorem 4.5(a) (`ssrw_reflection_joint_max_endpoint`) — André's Exact Discrete Reflection Bijection**:
For every `N : ℕ`, `0 ≤ h`, and `b ≤ h`,
`P((∃ k ≤ N, h ≤ W_k) ∧ W_N ≤ b) = P(W_N ≥ 2h - b)`. -/
theorem ssrw_reflection_joint_max_endpoint (N : ℕ) {h b : ℤ} (hh : 0 ≤ h) (hbh : b ≤ h) :
    ssrwProb N (fun w => (∃ k ≤ N, h ≤ ssrwPos k w) ∧ ssrwPos N w ≤ b) =
      ssrwProb N (fun w => 2 * h - b ≤ ssrwPos N w) := by
  have hhit_iff : ∀ w : Fin N → Bool, (∃ k ≤ N, h ≤ ssrwPos k w) ↔ ∃ k, k ≤ N ∧ ssrwPos k w = h := by
    intro w; constructor
    · rintro ⟨k, hkN, hkh⟩
      rcases ssrwPos_ivt_up w (Nat.zero_le k) hkN (by rw [ssrwPos_zero]; exact hh) hkh with ⟨j, _, hjk, hj⟩
      exact ⟨j, le_trans hjk hkN, hj⟩
    · rintro ⟨k, hkN, hkh⟩; exact ⟨k, hkN, le_of_eq hkh.symm⟩
  -- Canonical first-hit reflection map `Φ(w)`: reflect at `τ(w) = Nat.find (∃ k, k ≤ N ∧ W_k = h)`.
  let τOf : (Fin N → Bool) → ℕ := fun w =>
    if hw : ∃ k, k ≤ N ∧ ssrwPos k w = h then Nat.find hw else N
  have hτ_spec : ∀ w : Fin N → Bool, (∃ k, k ≤ N ∧ ssrwPos k w = h) →
      τOf w ≤ N ∧ ssrwPos (τOf w) w = h ∧ ∀ j < τOf w, ssrwPos j w ≠ h := by
    intro w hw; dsimp only [τOf]; simp only [hw, ↓reduceDIte]
    have hs := Nat.find_spec hw
    exact ⟨hs.1, hs.2, fun j hj hEq => Nat.find_min hw hj ⟨by omega, hEq⟩⟩
  have hτ_refl : ∀ w : Fin N → Bool, (∃ k, k ≤ N ∧ ssrwPos k w = h) →
      τOf (ssrwReflectAt (τOf w) w) = τOf w := by
    intro w hw
    rcases hτ_spec w hw with ⟨hτN, hτh, hτmin⟩
    have hw' : ∃ k, k ≤ N ∧ ssrwPos k (ssrwReflectAt (τOf w) w) = h :=
      ⟨τOf w, hτN, by rw [ssrwPos_reflectAt_le le_rfl w]; exact hτh⟩
    rcases hτ_spec (ssrwReflectAt (τOf w) w) hw' with ⟨_, hτ'h, hτ'min⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ssrwPos_reflectAt_le (le_of_lt hlt) w] at hτ'h
      exact hτmin _ hlt hτ'h
    · have h1 := hτ'min (τOf w) hgt
      rw [ssrwPos_reflectAt_le le_rfl w] at h1
      exact h1 hτh
  unfold ssrwProb; congr 1; apply congrArg (Nat.cast (R := ℝ))
  refine Finset.card_bij (fun w _ => ssrwReflectAt (τOf w) w) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rcases hw with ⟨hmax, hNb⟩
    have hhit := (hhit_iff w).mp hmax
    rcases hτ_spec w hhit with ⟨hτN, hτh, _⟩
    rw [ssrwPos_reflectAt_ge hτN le_rfl w, hτh]; omega
  · intro w₁ h1 w₂ h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hhit1 := (hhit_iff w₁).mp h1.1
    have hhit2 := (hhit_iff w₂).mp h2.1
    have hτeq : τOf w₁ = τOf w₂ := by
      rw [← hτ_refl w₁ hhit1, ← hτ_refl w₂ hhit2, heq]
    have hinv := congrArg (ssrwReflectAt (τOf w₁)) heq
    rw [ssrwReflectAt_invol, hτeq, ssrwReflectAt_invol] at hinv
    exact hinv
  · intro w' hw'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
    have hhit' : ∃ k, k ≤ N ∧ ssrwPos k w' = h :=
      (hhit_iff w').mp ⟨N, le_rfl, by omega⟩
    rcases hτ_spec w' hhit' with ⟨hτN, hτh, _⟩
    set w : Fin N → Bool := ssrwReflectAt (τOf w') w'
    have hτ_eq : τOf w = τOf w' := hτ_refl w' hhit'
    refine ⟨w, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(hhit_iff w).mpr ⟨τOf w', hτN, by dsimp only [w]; rw [ssrwPos_reflectAt_le le_rfl w']; exact hτh⟩, ?_⟩
      dsimp only [w]; rw [ssrwPos_reflectAt_ge hτN le_rfl w', hτh]; omega
    · dsimp only [w]; rw [hτ_eq, ssrwReflectAt_invol]

/-- Exact exceedance identity `P(∃ k ≤ N, h ≤ W_k) = P(W_N ≥ h) + P(W_N > h)` for `0 ≤ h`. -/
theorem ssrw_reflection_max_ge (N : ℕ) {h : ℤ} (hh : 0 ≤ h) :
    ssrwProb N (fun w => ∃ k ≤ N, h ≤ ssrwPos k w) =
      ssrwProb N (fun w => h ≤ ssrwPos N w) + ssrwProb N (fun w => h < ssrwPos N w) := by
  have hadd : ssrwProb N (fun w => ∃ k ≤ N, h ≤ ssrwPos k w) =
      ssrwProb N (fun w => (∃ k ≤ N, h ≤ ssrwPos k w) ∧ ssrwPos N w ≤ h) +
        ssrwProb N (fun w => h < ssrwPos N w) := by
    simp_rw [← ssrwExp_indicator]; unfold ssrwExp
    rw [← add_div, ← Finset.sum_add_distrib]; congr 1
    apply Finset.sum_congr rfl; intro w _
    have hpt : ∀ (A AB C : Prop) {dA : Decidable A} {dAB : Decidable AB} {dC : Decidable C},
        (AB ↔ A ∧ ¬ C) → (C → A) →
        (@ite ℝ A dA 1 0) = (@ite ℝ AB dAB 1 0) + (@ite ℝ C dC 1 0) := by
      intro A AB C _ _ _ hAB hCA; by_cases a : A <;> by_cases ab : AB <;> by_cases c : C <;> simp_all
    exact hpt _ _ _ ⟨fun ⟨h1, h2⟩ => ⟨h1, not_lt.mpr h2⟩, fun ⟨h1, h2⟩ => ⟨h1, not_lt.mp h2⟩⟩
      (fun hgt => ⟨N, le_rfl, le_of_lt hgt⟩)
  rw [hadd, ssrw_reflection_joint_max_endpoint N hh le_rfl]
  have h2h : (2 * h - h : ℤ) = h := by ring
  simp_rw [h2h]

/-- **Theorem 4.5(b) (`ssrw_reflection_max`) — Exact Running-Maximum Reflection Identity**:
For every `N : ℕ` and `1 ≤ h`, `P(∀ k ≤ N, W_k < h) = P(-h ≤ W_N ∧ W_N < h)`. -/
theorem ssrw_reflection_max (N : ℕ) {h : ℤ} (hh : 1 ≤ h) :
    ssrwProb N (fun w => ∀ k ≤ N, ssrwPos k w < h) =
      ssrwProb N (fun w => -h ≤ ssrwPos N w ∧ ssrwPos N w < h) := by
  have hcompl := ssrwProb_compl N (fun w => ∃ k ≤ N, h ≤ ssrwPos k w)
  have heq_lt : ssrwProb N (fun w => ∀ k ≤ N, ssrwPos k w < h) =
      1 - ssrwProb N (fun w => ∃ k ≤ N, h ≤ ssrwPos k w) := by
    rw [← hcompl]; apply ssrwProb_congr; intro w; simp
  rw [heq_lt, ssrw_reflection_max_ge N (by omega : 0 ≤ h)]
  have hsym : ssrwProb N (fun w => h < ssrwPos N w) = ssrwProb N (fun w => ssrwPos N w < -h) := by
    rw [← ssrwProb_neg]; apply ssrwProb_congr; intro w; rw [ssrwPos_neg]; omega
  rw [hsym]
  -- Partition `Finset.univ` into `{W_N < -h}`, `{-h ≤ W_N < h}`, `{h ≤ W_N}`!
  have hpart : (Finset.univ : Finset (Fin N → Bool)) =
      ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => ssrwPos N w < -h)) ∪
        (((Finset.univ : Finset (Fin N → Bool)).filter (fun w => -h ≤ ssrwPos N w ∧ ssrwPos N w < h)) ∪
          ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => h ≤ ssrwPos N w))) := by
    ext w; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
  have hd1 : Disjoint
      ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => ssrwPos N w < -h))
      (((Finset.univ : Finset (Fin N → Bool)).filter (fun w => -h ≤ ssrwPos N w ∧ ssrwPos N w < h)) ∪
        ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => h ≤ ssrwPos N w))) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have hlt := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with h2a | h2b
    · have := (Finset.mem_filter.mp h2a).2; omega
    · have := (Finset.mem_filter.mp h2b).2; omega
  have hd2 : Disjoint
      ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => -h ≤ ssrwPos N w ∧ ssrwPos N w < h))
      ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => h ≤ ssrwPos N w)) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hsum1 : ssrwProb N (fun w => ssrwPos N w < -h) +
      ssrwProb N (fun w => -h ≤ ssrwPos N w ∧ ssrwPos N w < h) +
      ssrwProb N (fun w => h ≤ ssrwPos N w) = 1 := by
    unfold ssrwProb; rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, div_eq_one_iff_eq (by positivity)]
    have hcard : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hnat : ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => ssrwPos N w < -h)).card +
        ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => -h ≤ ssrwPos N w ∧ ssrwPos N w < h)).card +
        ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => h ≤ ssrwPos N w)).card = 2 ^ N := by
      rw [add_assoc, ← Finset.card_union_of_disjoint hd2, ← Finset.card_union_of_disjoint hd1, ← hpart, hcard]
    have hR : ((((Finset.univ : Finset (Fin N → Bool)).filter (fun w => ssrwPos N w < -h)).card +
        ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => -h ≤ ssrwPos N w ∧ ssrwPos N w < h)).card +
        ((Finset.univ : Finset (Fin N → Bool)).filter (fun w => h ≤ ssrwPos N w)).card : ℕ) : ℝ) = (2 : ℝ) ^ N := by
      exact_mod_cast hnat
    convert hR using 1
    exact_mod_cast congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg Finset.card (by ext; simp)) (congrArg Finset.card (by ext; simp)))
      (congrArg Finset.card (by ext; simp))
  linarith

/-- **Theorem 4.5(c) (`ssrw_reflection_min`) — Exact Running-Minimum Reflection Identity**:
For every `N : ℕ` and `1 ≤ h`, `P(∀ k ≤ N, -h < W_k) = P(-h ≤ W_N ∧ W_N < h)`. -/
theorem ssrw_reflection_min (N : ℕ) {h : ℤ} (hh : 1 ≤ h) :
    ssrwProb N (fun w => ∀ k ≤ N, -h < ssrwPos k w) =
      ssrwProb N (fun w => -h ≤ ssrwPos N w ∧ ssrwPos N w < h) := by
  rw [← ssrw_reflection_max N hh, ← ssrwProb_neg]
  apply ssrwProb_congr; intro w; constructor <;> intro hW k hk
  · have := hW k hk; rw [ssrwPos_neg] at this; linarith
  · rw [ssrwPos_neg]; linarith [hW k hk]

/-! #### Exact Iterated Alternating Two-Sided Reflection (`ssrw_two_sided_reflection`) -/

/-- `HasTargetSeq t₀ Ls w` means `w` visits the sequence of levels `Ls` in order at times `t₀ ≤ τ₁ ≤ ... ≤ N`. -/
private def HasTargetSeq {N : ℕ} : ℕ → List ℤ → (Fin N → Bool) → Prop
  | _, [], _ => True
  | t₀, L :: Ls, w => ∃ τ, t₀ ≤ τ ∧ τ ≤ N ∧ ssrwPos τ w = L ∧ HasTargetSeq τ Ls w

private theorem hasTargetSeq_mono_time {N : ℕ} :
    ∀ {Ls : List ℤ} {t₁ t₂ : ℕ} {w : Fin N → Bool}, t₁ ≤ t₂ → HasTargetSeq t₂ Ls w → HasTargetSeq t₁ Ls w
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, _, _, h12, ⟨τ, hτ, hτN, hL, hrest⟩ => ⟨τ, le_trans h12 hτ, hτN, hL, hrest⟩

private theorem hasTargetSeq_reflectAt {N : ℕ} {τ : ℕ} {L₀ : ℤ} {w : Fin N → Bool}
    (hτL : ssrwPos τ w = L₀) :
    ∀ (Ls : List ℤ) {t : ℕ}, τ ≤ t →
      (HasTargetSeq t Ls w ↔ HasTargetSeq t (Ls.map (fun x => 2 * L₀ - x)) (ssrwReflectAt τ w))
  | [], _, _ => Iff.rfl
  | L :: Ls, t, hτt => by
      simp only [List.map_cons, HasTargetSeq]
      constructor
      · rintro ⟨σ, htσ, hσN, hσL, hrest⟩
        refine ⟨σ, htσ, hσN, ?_, (hasTargetSeq_reflectAt hτL Ls (le_trans hτt htσ)).mp hrest⟩
        rw [ssrwPos_reflectAt_ge (le_trans hτt htσ) hσN w, hτL, hσL]
      · rintro ⟨σ, htσ, hσN, hσL, hrest⟩
        refine ⟨σ, htσ, hσN, ?_, (hasTargetSeq_reflectAt hτL Ls (le_trans hτt htσ)).mpr hrest⟩
        rw [ssrwPos_reflectAt_ge (le_trans hτt htσ) hσN w, hτL] at hσL; omega

/-- Universal 1-step reflection bijection on `HasTargetSeq 0 (L₀ :: Ls)` for ANY `L₀ : ℤ` and ANY `Ls : List ℤ`! -/
private theorem ssrwProb_reflect_targetSeq (N : ℕ) (L₀ : ℤ) (Ls : List ℤ) :
    ssrwProb N (HasTargetSeq 0 (L₀ :: Ls)) =
      ssrwProb N (HasTargetSeq 0 (L₀ :: Ls.map (fun x => 2 * L₀ - x))) := by
  let τOf : (Fin N → Bool) → ℕ := fun w =>
    if hw : ∃ k, k ≤ N ∧ ssrwPos k w = L₀ then Nat.find hw else N
  have hτ_spec : ∀ w : Fin N → Bool, (∃ k, k ≤ N ∧ ssrwPos k w = L₀) →
      τOf w ≤ N ∧ ssrwPos (τOf w) w = L₀ ∧ ∀ j < τOf w, ssrwPos j w ≠ L₀ := by
    intro w hw; dsimp only [τOf]; simp only [hw, ↓reduceDIte]
    have hs := Nat.find_spec hw
    exact ⟨hs.1, hs.2, fun j hj hEq => Nat.find_min hw hj ⟨by omega, hEq⟩⟩
  have hτ_refl : ∀ w : Fin N → Bool, (∃ k, k ≤ N ∧ ssrwPos k w = L₀) →
      τOf (ssrwReflectAt (τOf w) w) = τOf w := by
    intro w hw
    rcases hτ_spec w hw with ⟨hτN, hτL, hτmin⟩
    have hw' : ∃ k, k ≤ N ∧ ssrwPos k (ssrwReflectAt (τOf w) w) = L₀ :=
      ⟨τOf w, hτN, by rw [ssrwPos_reflectAt_le le_rfl w]; exact hτL⟩
    rcases hτ_spec (ssrwReflectAt (τOf w) w) hw' with ⟨_, hτ'L, hτ'min⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ssrwPos_reflectAt_le (le_of_lt hlt) w] at hτ'L; exact hτmin _ hlt hτ'L
    · have h1 := hτ'min (τOf w) hgt; rw [ssrwPos_reflectAt_le le_rfl w] at h1; exact h1 hτL
  have hiff_first : ∀ (Ms : List ℤ) (w : Fin N → Bool),
      HasTargetSeq 0 (L₀ :: Ms) w ↔ (∃ k, k ≤ N ∧ ssrwPos k w = L₀) ∧ HasTargetSeq (τOf w) Ms w := by
    intro Ms w; constructor
    · rintro ⟨σ, _, hσN, hσL, hrest⟩
      have hw : ∃ k, k ≤ N ∧ ssrwPos k w = L₀ := ⟨σ, hσN, hσL⟩
      rcases hτ_spec w hw with ⟨_, _, hτmin⟩
      have hle : τOf w ≤ σ := by by_contra hgt; push Not at hgt; exact hτmin σ hgt hσL
      exact ⟨hw, hasTargetSeq_mono_time hle hrest⟩
    · rintro ⟨hw, hrest⟩
      rcases hτ_spec w hw with ⟨hτN, hτL, _⟩
      exact ⟨τOf w, Nat.zero_le _, hτN, hτL, hrest⟩
  unfold ssrwProb; congr 1
  exact_mod_cast (show
    ((Finset.univ : Finset (Fin N → Bool)).filter (HasTargetSeq 0 (L₀ :: Ls))).card =
      ((Finset.univ : Finset (Fin N → Bool)).filter (HasTargetSeq 0 (L₀ :: Ls.map (fun x => 2 * L₀ - x)))).card by
    refine Finset.card_bij (fun w _ => ssrwReflectAt (τOf w) w) ?_ ?_ ?_
    · intro w hw
      rcases (hiff_first Ls w).mp (Finset.mem_filter.mp hw).2 with ⟨hhit, hrest⟩
      rcases hτ_spec w hhit with ⟨hτN, hτL, _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff_first _ _).mpr ?_⟩
      have hhit' : ∃ k, k ≤ N ∧ ssrwPos k (ssrwReflectAt (τOf w) w) = L₀ :=
        ⟨τOf w, hτN, by rw [ssrwPos_reflectAt_le le_rfl w]; exact hτL⟩
      refine ⟨hhit', ?_⟩
      rw [hτ_refl w hhit]
      exact (hasTargetSeq_reflectAt hτL Ls le_rfl).mp hrest
    · intro w₁ h1 w₂ h2 heq
      have hhit1 := ((hiff_first Ls w₁).mp (Finset.mem_filter.mp h1).2).1
      have hhit2 := ((hiff_first Ls w₂).mp (Finset.mem_filter.mp h2).2).1
      have hτeq : τOf w₁ = τOf w₂ := by rw [← hτ_refl w₁ hhit1, ← hτ_refl w₂ hhit2, heq]
      have hinv := congrArg (ssrwReflectAt (τOf w₁)) heq
      rw [ssrwReflectAt_invol, hτeq, ssrwReflectAt_invol] at hinv; exact hinv
    · intro w' hw'
      rcases (hiff_first _ w').mp (Finset.mem_filter.mp hw').2 with ⟨hhit', hrest'⟩
      rcases hτ_spec w' hhit' with ⟨hτN, hτL, _⟩
      set w : Fin N → Bool := ssrwReflectAt (τOf w') w'
      have hτ_eq : τOf w = τOf w' := hτ_refl w' hhit'
      have hhit : ∃ k, k ≤ N ∧ ssrwPos k w = L₀ :=
        ⟨τOf w', hτN, by dsimp only [w]; rw [ssrwPos_reflectAt_le le_rfl w']; exact hτL⟩
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff_first Ls w).mpr ⟨hhit, ?_⟩⟩, ?_⟩
      · rw [hτ_eq]
        have hτLw : ssrwPos (τOf w') w = L₀ := by dsimp only [w]; rw [ssrwPos_reflectAt_le le_rfl w']; exact hτL
        have h1 := (hasTargetSeq_reflectAt hτLw Ls le_rfl).mpr
        dsimp only [w] at h1; rw [ssrwReflectAt_invol] at h1; exact h1 hrest'
      · dsimp only [w]; rw [hτ_eq, ssrwReflectAt_invol])

/-- Alternating level sequence `zigzag a b r = [a, b, a, b, ...]` of length `r`. -/
private def zigzag : ℤ → ℤ → ℕ → List ℤ
  | _, _, 0 => []
  | a, b, r + 1 => a :: zigzag b a r

private theorem zigzag_map (f : ℤ → ℤ) : ∀ (a b : ℤ) (r : ℕ),
    (zigzag a b r).map f = zigzag (f a) (f b) r
  | _, _, 0 => rfl
  | a, b, r + 1 => by simp [zigzag, zigzag_map f b a r]

/-- Iterated reflection collapse: hitting `[(2k-1)h, (2k-3)h, ...]` (`m + 1` steps) has the exact same
probability as hitting the single high level `(2(k+m) - 1)h`! -/
private theorem ssrwProb_zigzag_eq_single (N : ℕ) {h : ℤ} (hh : 1 ≤ h) :
    ∀ (m k : ℕ), 1 ≤ k →
      ssrwProb N (HasTargetSeq 0 (zigzag (((2 * k - 1 : ℕ) : ℤ) * h) ((((2 * k : ℤ) - 3)) * h) (m + 1))) =
        ssrwProb N (HasTargetSeq 0 [((2 * (k + m) - 1 : ℕ) : ℤ) * h])
  | 0, k, _ => by simp [zigzag]
  | m + 1, k, hk => by
      rw [zigzag]
      rw [ssrwProb_reflect_targetSeq N (((2 * k - 1 : ℕ) : ℤ) * h)]
      rw [zigzag_map]
      have ha : 2 * (((2 * k - 1 : ℕ) : ℤ) * h) - (((2 * k : ℤ) - 3) * h) = ((2 * (k + 1) - 1 : ℕ) : ℤ) * h := by
        have h1 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
        have h2 : ((2 * (k + 1) - 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by omega
        rw [h1, h2]; ring
      have hb : 2 * (((2 * k - 1 : ℕ) : ℤ) * h) - (((2 * k - 1 : ℕ) : ℤ) * h) = ((2 * (k + 1) : ℤ) - 3) * h := by
        have h1 : ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by omega
        rw [h1]; ring
      rw [ha, hb]
      -- Drop redundant leading `(2k - 1) h` before `(2(k + 1) - 1) h` via Discrete IVT!
      have hdrop : ssrwProb N (HasTargetSeq 0 (((2 * k - 1 : ℕ) : ℤ) * h ::
          zigzag (((2 * (k + 1) - 1 : ℕ) : ℤ) * h) (((2 * (k + 1) : ℤ) - 3) * h) (m + 1))) =
          ssrwProb N (HasTargetSeq 0 (zigzag (((2 * (k + 1) - 1 : ℕ) : ℤ) * h) (((2 * (k + 1) : ℤ) - 3) * h) (m + 1))) := by
        apply ssrwProb_congr; intro w; simp only [zigzag, HasTargetSeq]; constructor
        · rintro ⟨τ₁, _, _, _, τ₂, h12, h2N, h2L, hrest⟩
          exact ⟨τ₂, Nat.zero_le _, h2N, h2L, hrest⟩
        · rintro ⟨τ₂, _, h2N, h2L, hrest⟩
          have hlo : ssrwPos 0 w ≤ ((2 * k - 1 : ℕ) : ℤ) * h := by
            rw [ssrwPos_zero]; exact mul_nonneg (by omega) (by omega)
          have hhi : ((2 * k - 1 : ℕ) : ℤ) * h ≤ ssrwPos τ₂ w := by
            rw [h2L]; exact mul_le_mul_of_nonneg_right (by omega) (by omega)
          rcases ssrwPos_ivt_up w (Nat.zero_le τ₂) h2N hlo hhi with ⟨τ₁, _, h12, h1L⟩
          exact ⟨τ₁, Nat.zero_le _, le_trans h12 h2N, h1L, τ₂, h12, h2N, h2L, hrest⟩
      rw [hdrop, show (2 * ((k : ℤ) + 1) - 3) = (2 * ((k + 1 : ℕ) : ℤ) - 3) by push_cast; ring,
        ssrwProb_zigzag_eq_single N hh m (k + 1) (by omega)]
      congr 2; congr 1; congr 1; congr 1; omega

/-- **Theorem 4.6 (`ssrw_two_sided_reflection`) — Exact Finite Alternating Two-Sided Reflection Identity**:
For every `N : ℕ` and every `1 ≤ h`,
`P(∀ k ≤ N, |W_k| < h) = 1 + 2 ∑_{r = 1}^N (-1)^r P(∃ k ≤ N, (2r - 1) h ≤ W_k)`. -/
theorem ssrw_two_sided_reflection (N : ℕ) {h : ℤ} (hh : 1 ≤ h) :
    ssrwProb N (fun w => ∀ k ≤ N, |ssrwPos k w| < h) =
      1 + 2 * ∑ r ∈ Finset.Icc 1 N,
        (-1 : ℝ) ^ r * ssrwProb N (fun w => ∃ k ≤ N, ((2 * r - 1 : ℕ) : ℤ) * h ≤ ssrwPos k w) := by
  let Apos : ℕ → (Fin N → Bool) → Prop := fun r w => HasTargetSeq 0 (zigzag h (-h) r) w
  let Aneg : ℕ → (Fin N → Bool) → Prop := fun r w => HasTargetSeq 0 (zigzag (-h) h r) w
  -- Fact 1: Every `HasTargetSeq t₀ (zigzag a b r) w` with `W_{t₀} ≠ a ≠ b` and `t₀ ≤ N` needs `t₀ + r ≤ N`!
  have hsteps_aux : ∀ (r : ℕ) (a b : ℤ) (t₀ : ℕ) (w : Fin N → Bool),
      t₀ ≤ N → ssrwPos t₀ w ≠ a → a ≠ b → HasTargetSeq t₀ (zigzag a b r) w → t₀ + r ≤ N := by
    intro r; induction r with
    | zero => intro _ _ _ _ htN _ _ _; omega
    | succ r ih =>
        intro a b t₀ w _ hne0 hab ⟨τ, htτ, hτN, hτa, hrest⟩
        have hlt : t₀ < τ := by
          by_contra hle; have heq : t₀ = τ := by omega
          subst heq; exact hne0 hτa
        have hsub := ih b a τ w hτN (by rw [hτa]; exact hab) hab.symm hrest
        omega
  have hlen_le_N : ∀ (r : ℕ) (a b : ℤ) (w : Fin N → Bool),
      a ≠ 0 → a ≠ b → HasTargetSeq 0 (zigzag a b r) w → r ≤ N := by
    intro r a b w ha0 hab hseq
    have h := hsteps_aux r a b 0 w (Nat.zero_le N) (by rw [ssrwPos_zero]; exact ha0.symm) hab hseq
    omega
  -- Fact 2: Monotonicity and cross-implications between `Apos` and `Aneg`!
  have hdrop_last : ∀ (r : ℕ) (a b : ℤ) (t₀ : ℕ) (w : Fin N → Bool),
      HasTargetSeq t₀ (zigzag a b (r + 1)) w → HasTargetSeq t₀ (zigzag a b r) w := by
    intro r; induction r with
    | zero => intro _ _ _ _ _; trivial
    | succ r ih =>
        intro a b t₀ w ⟨τ, htτ, hτN, hτa, hrest⟩
        exact ⟨τ, htτ, hτN, hτa, ih b a τ w hrest⟩
  have hpos_to_neg : ∀ (r : ℕ) (w : Fin N → Bool), Apos (r + 1) w → Aneg r w := by
    intro r w ⟨τ, _, _, _, hrest⟩; exact hasTargetSeq_mono_time (Nat.zero_le τ) hrest
  have hneg_to_pos : ∀ (r : ℕ) (w : Fin N → Bool), Aneg (r + 1) w → Apos r w := by
    intro r w ⟨τ, _, _, _, hrest⟩; exact hasTargetSeq_mono_time (Nat.zero_le τ) hrest
  have hboth_imp_succ : ∀ (r : ℕ) (w : Fin N → Bool), 1 ≤ r → Apos r w → Aneg r w →
      Apos (r + 1) w ∨ Aneg (r + 1) w := by
    intro r w hr hP hN
    cases r with
    | zero => omega
    | succ r' =>
        rcases hP with ⟨τ₁, _, hτ₁N, hτ₁h, hrestP⟩
        rcases hN with ⟨τ₂, _, hτ₂N, hτ₂h, hrestN⟩
        have hne : τ₁ ≠ τ₂ := by intro heq; subst heq; omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; exact ⟨τ₁, Nat.zero_le _, hτ₁N, hτ₁h, τ₂, le_of_lt hlt, hτ₂N, hτ₂h, hrestN⟩
        · right; exact ⟨τ₂, Nat.zero_le _, hτ₂N, hτ₂h, τ₁, le_of_lt hgt, hτ₁N, hτ₁h, hrestP⟩
  -- Fact 3: Pointwise exact alternating identity for EVERY `w : Fin N → Bool`!
  have hpt : ∀ w : Fin N → Bool,
      (if ∀ k ≤ N, |ssrwPos k w| < h then (1 : ℝ) else 0) =
        1 + ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Apos r w then (1 : ℝ) else 0) +
            ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Aneg r w then (1 : ℝ) else 0) := by
    intro w
    have halt_sum : ∀ m : ℕ, 1 ≤ m →
        1 + (∑ r ∈ Finset.Icc 1 m, (-1 : ℝ) ^ r) + (∑ r ∈ Finset.Icc 1 (m - 1), (-1 : ℝ) ^ r) = 0 := by
      intro m hm; induction m, hm using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
          have hI1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hI2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot1 : m + 1 ∉ Finset.Icc 1 m := by simp
          have hnot2 : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
          rw [show m + 1 - 1 = m by omega, hI1, Finset.sum_insert hnot1, hI2, Finset.sum_insert hnot2,
            pow_succ]
          rw [hI2, Finset.sum_insert hnot2] at ih
          linarith
    have hdown_sum : ∀ (Q : ℕ → Prop), (∀ r, Q (r + 1) → Q r) →
        let m := ((Finset.Icc 1 N).filter Q).card
        (∀ r ∈ Finset.Icc 1 N, Q r ↔ r ≤ m) ∧
          ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Q r then (1 : ℝ) else 0) =
            ∑ r ∈ Finset.Icc 1 m, (-1 : ℝ) ^ r := by
      intro Q hQ m
      have hQmono : ∀ {a b : ℕ}, a ≤ b → Q b → Q a := by
        intro a b hab; induction b, hab using Nat.le_induction with
        | base => exact id
        | succ b hab ih => intro h; exact ih (hQ b h)
      have hflt : (Finset.Icc 1 N).filter Q = Finset.Icc 1 m := by
        by_cases hem : ((Finset.Icc 1 N).filter Q).Nonempty
        · set M := ((Finset.Icc 1 N).filter Q).max' hem
          have hM_mem := Finset.max'_mem _ hem
          have hM_leN : M ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).2
          have hQM : Q M := (Finset.mem_filter.mp hM_mem).2
          have heqM : (Finset.Icc 1 N).filter Q = Finset.Icc 1 M := by
            ext r; simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨h1, hN⟩, hQr⟩
              exact ⟨h1, Finset.le_max' _ r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hN⟩, hQr⟩)⟩
            · rintro ⟨h1, hrM⟩; exact ⟨⟨h1, le_trans hrM hM_leN⟩, hQmono hrM hQM⟩
          have hmM : m = M := by dsimp only [m]; rw [heqM, Nat.card_Icc, Nat.add_sub_cancel]
          rw [hmM]; exact heqM
        · rw [Finset.not_nonempty_iff_eq_empty] at hem
          have hm0 : m = 0 := by dsimp only [m]; rw [hem]; simp
          rw [hm0, hem]; simp
      have hiff : ∀ r ∈ Finset.Icc 1 N, Q r ↔ r ≤ m := by
        intro r hr
        have h1 : r ∈ (Finset.Icc 1 N).filter Q ↔ r ∈ Finset.Icc 1 m := by rw [hflt]
        simp only [Finset.mem_filter, hr, true_and, Finset.mem_Icc] at h1
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        exact h1.trans ⟨fun h => h.2, fun h => ⟨hr1, h⟩⟩
      refine ⟨hiff, ?_⟩
      have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 N := by rw [← hflt]; exact Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub (fun r hr hrm => by
        have hnot : ¬ Q r := fun hQr => hrm (by rw [← hflt]; exact Finset.mem_filter.mpr ⟨hr, hQr⟩)
        simp [hnot])]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hQr : Q r := (Finset.mem_filter.mp (hflt.symm ▸ hr)).2
      simp [hQr]
    have hP := hdown_sum (fun r => Apos r w) (fun r => hdrop_last r h (-h) 0 w)
    have hN := hdown_sum (fun r => Aneg r w) (fun r => hdrop_last r (-h) h 0 w)
    set mp := ((Finset.Icc 1 N).filter (fun r => Apos r w)).card
    set mn := ((Finset.Icc 1 N).filter (fun r => Aneg r w)).card
    rw [hP.2, hN.2]
    have hmp_le : mp ≤ N := by
      calc mp ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
        _ = N := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hmn_le : mn ≤ N := by
      calc mn ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
        _ = N := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    split_ifs with hstay
    · have hmp0 : mp = 0 := by
        by_contra h0; have h1 : 1 ≤ mp := Nat.pos_of_ne_zero h0
        have hA1 : Apos 1 w := (hP.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).mpr h1
        rcases hA1 with ⟨τ, _, hτN, hτh, _⟩
        have := hstay τ hτN; rw [hτh, abs_of_pos (by omega)] at this; omega
      have hmn0 : mn = 0 := by
        by_contra h0; have h1 : 1 ≤ mn := Nat.pos_of_ne_zero h0
        have hA1 : Aneg 1 w := (hN.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).mpr h1
        rcases hA1 with ⟨τ, _, hτN, hτh, _⟩
        have := hstay τ hτN; rw [hτh, abs_neg, abs_of_pos (by omega)] at this; omega
      rw [hmp0, hmn0]; simp
    · -- At least one of `mp, mn` is `≥ 1`!
      have hge1 : 1 ≤ mp ∨ 1 ≤ mn := by
        push Not at hstay; rcases hstay with ⟨k, hkN, hkh⟩
        rcases le_abs.mp hkh with hhi | hlo
        · rcases ssrwPos_ivt_up w (Nat.zero_le k) hkN (by rw [ssrwPos_zero]; omega) hhi with ⟨τ, _, hτk, hτh⟩
          have hA1 : Apos 1 w := ⟨τ, Nat.zero_le _, le_trans hτk hkN, hτh, trivial⟩
          have hN1 : 1 ≤ N := hlen_le_N 1 h (-h) w (by omega) (by omega) hA1
          exact Or.inl ((hP.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩)).mp hA1)
        · rcases ssrwPos_ivt_down w (y := -h) (Nat.zero_le k) hkN (by omega) (by rw [ssrwPos_zero]; omega) with ⟨τ, _, hτk, hτh⟩
          have hA1 : Aneg 1 w := ⟨τ, Nat.zero_le _, le_trans hτk hkN, hτh, trivial⟩
          have hN1 : 1 ≤ N := hlen_le_N 1 (-h) h w (by omega) (by omega) hA1
          exact Or.inr ((hN.1 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩)).mp hA1)
      -- Cross-bounds: `mp ≤ mn + 1` and `mn ≤ mp + 1`, AND `mp ≠ mn`!
      have hmp_le_mn1 : mp ≤ mn + 1 := by
        by_cases h2 : mp ≤ 1
        · omega
        · have hAmp : Apos mp w := (hP.1 mp (Finset.mem_Icc.mpr ⟨by omega, hmp_le⟩)).mpr le_rfl
          have hAneg : Aneg (mp - 1) w := hpos_to_neg (mp - 1) w (by rwa [show mp - 1 + 1 = mp by omega])
          have hle := (hN.1 (mp - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mp hAneg
          omega
      have hmn_le_mp1 : mn ≤ mp + 1 := by
        by_cases h2 : mn ≤ 1
        · omega
        · have hAmn : Aneg mn w := (hN.1 mn (Finset.mem_Icc.mpr ⟨by omega, hmn_le⟩)).mpr le_rfl
          have hApos : Apos (mn - 1) w := hneg_to_pos (mn - 1) w (by rwa [show mn - 1 + 1 = mn by omega])
          have hle := (hP.1 (mn - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mp hApos
          omega
      have hne_m : mp ≠ mn := by
        intro heq
        have hm1 : 1 ≤ mp := by omega
        have hAP : Apos mp w := (hP.1 mp (Finset.mem_Icc.mpr ⟨hm1, hmp_le⟩)).mpr le_rfl
        have hAN : Aneg mp w := (hN.1 mp (Finset.mem_Icc.mpr ⟨hm1, hmp_le⟩)).mpr (by omega)
        rcases hboth_imp_succ mp w hm1 hAP hAN with hP1 | hN1
        · have hleN : mp + 1 ≤ N := hlen_le_N (mp + 1) h (-h) w (by omega) (by omega) hP1
          have := (hP.1 (mp + 1) (Finset.mem_Icc.mpr ⟨by omega, hleN⟩)).mp hP1; omega
        · have hleN : mp + 1 ≤ N := hlen_le_N (mp + 1) (-h) h w (by omega) (by omega) hN1
          have := (hN.1 (mp + 1) (Finset.mem_Icc.mpr ⟨by omega, hleN⟩)).mp hN1; omega
      rcases lt_or_gt_of_ne hne_m with hlt | hgt
      · have heq : mp = mn - 1 := by omega
        have hmn1 : 1 ≤ mn := by omega
        rw [heq]; linarith [halt_sum mn hmn1]
      · have heq : mn = mp - 1 := by omega
        have hmp1 : 1 ≤ mp := by omega
        rw [heq]; linarith [halt_sum mp hmp1]
  -- Average `hpt` over `w : Fin N → Bool`!
  have havg : ssrwProb N (fun w => ∀ k ≤ N, |ssrwPos k w| < h) =
      1 + ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * ssrwProb N (Apos r) +
          ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * ssrwProb N (Aneg r) := by
    rw [← ssrwExp_indicator]
    simp_rw [← ssrwExp_indicator]
    unfold ssrwExp
    have hsum_pt :
        ∑ w : Fin N → Bool, (if ∀ k ≤ N, |ssrwPos k w| < h then (1 : ℝ) else 0) =
          (2 : ℝ) ^ N +
            ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (∑ w : Fin N → Bool, if Apos r w then (1 : ℝ) else 0) +
            ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (∑ w : Fin N → Bool, if Aneg r w then (1 : ℝ) else 0) := by
      calc ∑ w : Fin N → Bool, (if ∀ k ≤ N, |ssrwPos k w| < h then (1 : ℝ) else 0)
          = ∑ w : Fin N → Bool,
              (1 + ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Apos r w then (1 : ℝ) else 0) +
                ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (if Aneg r w then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl fun w _ => hpt w
        _ = (∑ _w : Fin N → Bool, (1 : ℝ)) +
              (∑ r ∈ Finset.Icc 1 N, ∑ w : Fin N → Bool, (-1 : ℝ) ^ r * (if Apos r w then (1 : ℝ) else 0)) +
              (∑ r ∈ Finset.Icc 1 N, ∑ w : Fin N → Bool, (-1 : ℝ) ^ r * (if Aneg r w then (1 : ℝ) else 0)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            congr 1
            · congr 1; exact Finset.sum_comm
            · exact Finset.sum_comm
        _ = (2 : ℝ) ^ N +
              ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (∑ w : Fin N → Bool, if Apos r w then (1 : ℝ) else 0) +
              ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * (∑ w : Fin N → Bool, if Aneg r w then (1 : ℝ) else 0) := by
            simp_rw [← Finset.mul_sum]
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
              nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    have hdec : ∑ w : Fin N → Bool, (@ite ℝ (∀ k ≤ N, |ssrwPos k w| < h) (Classical.propDecidable _) 1 0) =
        ∑ w : Fin N → Bool, (if ∀ k ≤ N, |ssrwPos k w| < h then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun w _ => by by_cases hW : ∀ k ≤ N, |ssrwPos k w| < h <;> simp [hW]
    rw [hdec, hsum_pt, add_div, add_div, div_self (by positivity), Finset.sum_div, Finset.sum_div]
    simp_rw [mul_div_assoc]
  rw [havg]
  -- Step 2: `ssrwProb N (Aneg r) = ssrwProb N (Apos r)` by bit-flip symmetry, and
  -- `ssrwProb N (Apos r) = ssrwProb N (∃ k ≤ N, (2r - 1) h ≤ W_k)` by `ssrwProb_zigzag_eq_single`!
  have hsym_r : ∀ r : ℕ, ssrwProb N (Aneg r) = ssrwProb N (Apos r) := by
    intro r; rw [← ssrwProb_neg]; apply ssrwProb_congr; intro w
    have haux : ∀ (m : ℕ) (a b : ℤ) (t₀ : ℕ),
        HasTargetSeq t₀ (zigzag a b m) (fun i => !(w i)) ↔ HasTargetSeq t₀ (zigzag (-a) (-b) m) w := by
      intro m; induction m with
      | zero => intro _ _ _; exact Iff.rfl
      | succ m ih =>
          intro a b t₀; simp only [zigzag, HasTargetSeq]
          constructor <;> rintro ⟨τ, htτ, hτN, hτ, hrest⟩
          · rw [ssrwPos_neg] at hτ
            exact ⟨τ, htτ, hτN, by omega, (ih b a τ).mp hrest⟩
          · exact ⟨τ, htτ, hτN, by rw [ssrwPos_neg]; omega, (ih b a τ).mpr hrest⟩
    simpa only [Aneg, Apos, neg_neg] using haux r (-h) h 0
  have hcollapse : ∀ r ∈ Finset.Icc 1 N,
      ssrwProb N (Apos r) = ssrwProb N (fun w => ∃ k ≤ N, ((2 * r - 1 : ℕ) : ℤ) * h ≤ ssrwPos k w) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hzig := ssrwProb_zigzag_eq_single N hh (r - 1) 1 le_rfl
    have hrew1 : ((2 * 1 - 1 : ℕ) : ℤ) * h = h := by norm_num
    have hrew2 : ((2 * (1 : ℕ) : ℤ) - 3) * h = -h := by ring
    have hrew3 : r - 1 + 1 = r := by omega
    have hrew4 : 1 + (r - 1) = r := by omega
    rw [hrew1, hrew2, hrew3, hrew4] at hzig
    change ssrwProb N (HasTargetSeq 0 (zigzag h (-h) r)) = _
    rw [hzig]
    apply ssrwProb_congr; intro w; simp only [HasTargetSeq, and_true]; constructor
    · rintro ⟨τ, _, hτN, hτL⟩; exact ⟨τ, hτN, le_of_eq hτL.symm⟩
    · rintro ⟨k, hkN, hkh⟩
      have hnn : ssrwPos 0 w ≤ ((2 * r - 1 : ℕ) : ℤ) * h := by
        rw [ssrwPos_zero]; exact mul_nonneg (by omega) (by omega)
      rcases ssrwPos_ivt_up w (Nat.zero_le k) hkN hnn hkh with ⟨τ, _, hτk, hτL⟩
      exact ⟨τ, Nat.zero_le _, le_trans hτk hkN, hτL⟩
  simp_rw [hsym_r]
  have hsum_eq :
      ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * ssrwProb N (Apos r) =
        ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * ssrwProb N (fun w => ∃ k ≤ N, ((2 * r - 1 : ℕ) : ℤ) * h ≤ ssrwPos k w) :=
    Finset.sum_congr rfl fun r hr => by rw [hcollapse r hr]
  rw [hsum_eq]; ring

/-! #### Zero-Infinite-Series Brownian Two-Sided Supremum CDF `bmSupCDF` & Global `2`-Lipschitzness -/

/-- Finite alternating truncation `1 + 4 ∑_{r = 1}^R (-1)^r (1 - Φ((2r - 1) z))` of the Brownian
two-sided supremum CDF `P(sup_{0 ≤ t ≤ 1} |B_t| ≤ z)`. -/
noncomputable def bmSupCDFTrunc (z : ℝ) (R : ℕ) : ℝ :=
  1 + 4 * ∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ r * (1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z))

/-- Canonical zero-infinite-series Brownian two-sided supremum CDF `Θ_BM(z) = P(sup_{0 ≤ t ≤ 1} |B_t| ≤ z)`,
defined order-theoretically as the `sSup` of monotone-increasing odd-truncated alternating finite sums. -/
noncomputable def bmSupCDF (z : ℝ) : ℝ :=
  if 0 < z then sSup (Set.range (fun k : ℕ => bmSupCDFTrunc z (2 * k + 1))) else 0

theorem bmSupCDF_nonpos {z : ℝ} (hz : z ≤ 0) : bmSupCDF z = 0 := by
  unfold bmSupCDF; simp [not_lt.mpr hz]

private theorem bmSupCDFTrunc_step_rf (z : ℝ) (R : ℕ) :
    bmSupCDFTrunc z (R + 1) =
      bmSupCDFTrunc z R + 4 * ((-1 : ℝ) ^ (R + 1) * (1 - gaussianCDF (((2 * (R + 1) - 1 : ℕ) : ℝ) * z))) := by
  unfold bmSupCDFTrunc
  have hI : Finset.Icc 1 (R + 1) = insert (R + 1) (Finset.Icc 1 R) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hI, Finset.sum_insert (by simp)]; ring

/-- Exact alternating sandwich for `bmSupCDF z` (`z > 0`):
for every `k : ℕ`, `bmSupCDFTrunc z (2k + 1) ≤ bmSupCDF z ≤ bmSupCDFTrunc z (2k)`,
with gap `4 (1 - Φ((4k + 1) z))`. -/
theorem bmSupCDF_sandwich {z : ℝ} (hz : 0 < z) (k : ℕ) :
    bmSupCDFTrunc z (2 * k + 1) ≤ bmSupCDF z ∧ bmSupCDF z ≤ bmSupCDFTrunc z (2 * k) := by
  have hterm_pos : ∀ r : ℕ, 0 < 1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z) := fun r => by
    linarith [(gaussianCDF_pos_and_lt_one (((2 * r - 1 : ℕ) : ℝ) * z)).2]
  have hterm_anti : ∀ r : ℕ, 1 ≤ r →
      1 - gaussianCDF (((2 * (r + 1) - 1 : ℕ) : ℝ) * z) ≤ 1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z) := by
    intro r hr
    have hle : (((2 * r - 1 : ℕ) : ℝ) * z) ≤ (((2 * (r + 1) - 1 : ℕ) : ℝ) * z) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (le_of_lt hz)
    linarith [gaussianCDF_mono hle]
  have hodd_mono : Monotone (fun j : ℕ => bmSupCDFTrunc z (2 * j + 1)) := by
    refine monotone_nat_of_le_succ fun j => ?_
    have hstep : bmSupCDFTrunc z (2 * (j + 1) + 1) =
        bmSupCDFTrunc z (2 * j + 1) +
          4 * ((-1 : ℝ) ^ (2 * j + 2) * (1 - gaussianCDF (((2 * (2 * j + 2) - 1 : ℕ) : ℝ) * z))) +
          4 * ((-1 : ℝ) ^ (2 * j + 3) * (1 - gaussianCDF (((2 * (2 * j + 3) - 1 : ℕ) : ℝ) * z))) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, bmSupCDFTrunc_step_rf,
        show 2 * j + 2 = (2 * j + 1) + 1 by omega, bmSupCDFTrunc_step_rf]
    rw [hstep]
    have hp1 : (-1 : ℝ) ^ (2 * j + 2) = 1 := by rw [show 2 * j + 2 = 2 * (j + 1) by omega, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * j + 3) = -1 := by rw [show 2 * j + 3 = (2 * j + 2) + 1 by omega, pow_succ, hp1]; ring
    rw [hp1, hp2]
    have ha := hterm_anti (2 * j + 2) (by omega)
    rw [show 2 * j + 2 + 1 = 2 * j + 3 by omega] at ha
    linarith
  have heven_anti : Antitone (fun j : ℕ => bmSupCDFTrunc z (2 * j)) := by
    refine antitone_nat_of_succ_le fun j => ?_
    have hstep : bmSupCDFTrunc z (2 * (j + 1)) =
        bmSupCDFTrunc z (2 * j) +
          4 * ((-1 : ℝ) ^ (2 * j + 1) * (1 - gaussianCDF (((2 * (2 * j + 1) - 1 : ℕ) : ℝ) * z))) +
          4 * ((-1 : ℝ) ^ (2 * j + 2) * (1 - gaussianCDF (((2 * (2 * j + 2) - 1 : ℕ) : ℝ) * z))) := by
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, bmSupCDFTrunc_step_rf, bmSupCDFTrunc_step_rf]
    rw [hstep]
    have hp1 : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * j + 2) = 1 := by rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, pow_succ, hp1]; ring
    rw [hp1, hp2]
    have ha := hterm_anti (2 * j + 1) (by omega)
    rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega] at ha
    linarith
  have hodd_le_even_same : ∀ j : ℕ, bmSupCDFTrunc z (2 * j + 1) ≤ bmSupCDFTrunc z (2 * j) := by
    intro j; rw [bmSupCDFTrunc_step_rf]
    have hp : (-1 : ℝ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hp]; linarith [hterm_pos (2 * j + 1)]
  have hodd_le_even : ∀ i j : ℕ, bmSupCDFTrunc z (2 * i + 1) ≤ bmSupCDFTrunc z (2 * j) := by
    intro i j
    calc bmSupCDFTrunc z (2 * i + 1) ≤ bmSupCDFTrunc z (2 * max i j + 1) := hodd_mono (le_max_left i j)
      _ ≤ bmSupCDFTrunc z (2 * max i j) := hodd_le_even_same (max i j)
      _ ≤ bmSupCDFTrunc z (2 * j) := heven_anti (le_max_right i j)
  have hbdd : BddAbove (Set.range (fun j : ℕ => bmSupCDFTrunc z (2 * j + 1))) :=
    ⟨bmSupCDFTrunc z 0, by rintro _ ⟨j, rfl⟩; exact hodd_le_even j 0⟩
  unfold bmSupCDF; simp only [hz, ↓reduceIte]
  exact ⟨le_csSup hbdd ⟨k, rfl⟩, csSup_le (Set.range_nonempty _) (by rintro _ ⟨j, rfl⟩; exact hodd_le_even j k)⟩

/-- Exact convergence of SSRW two-sided supremum `P(∀ k ≤ N, |W_k| < z √N)` to `bmSupCDF z` for ALL `z > 0`! -/
theorem ssrw_two_sided_sup_lt_tendsto {z : ℝ} (hz : 0 < z) :
    Filter.Tendsto
      (fun N : ℕ => ssrwProb N (fun w => ∀ k ≤ N, |(ssrwPos k w : ℝ)| < z * Real.sqrt (N : ℝ)))
      Filter.atTop (nhds (bmSupCDF z)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `K : ℕ` so `16 * exp(-((4 * K + 1) * z)^2 / 2) < ε / 4` and `(4 * K + 1) * z ≥ 2`!
  set K : ℕ := max (⌈2 / z⌉₊ + 1) (⌈Real.sqrt (2 * Real.log (64 / ε + 1)) / z⌉₊ + 1)
  have hKz_ge2 : 2 ≤ ((4 * K + 1 : ℕ) : ℝ) * z := by
    have h1 : 2 / z ≤ (K : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_max_left _ _)))
    have h2 : 2 ≤ (K : ℝ) * z := (div_le_iff₀ hz).mp h1
    have h3 : (K : ℝ) ≤ ((4 * K + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    nlinarith
  have htail_bm : 4 * (1 - gaussianCDF (((4 * K + 1 : ℕ) : ℝ) * z)) < ε / 4 := by
    have h1 := one_sub_gaussianCDF_le (show 1 ≤ ((4 * K + 1 : ℕ) : ℝ) * z by linarith)
    have h2 : Real.sqrt (2 * Real.log (64 / ε + 1)) ≤ ((4 * K + 1 : ℕ) : ℝ) * z := by
      have ha : Real.sqrt (2 * Real.log (64 / ε + 1)) / z ≤ (K : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_max_right _ _)))
      have hb : Real.sqrt (2 * Real.log (64 / ε + 1)) ≤ (K : ℝ) * z := (div_le_iff₀ hz).mp ha
      have hc : (K : ℝ) ≤ ((4 * K + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith
    have hsq : 2 * Real.log (64 / ε + 1) ≤ (((4 * K + 1 : ℕ) : ℝ) * z) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (64 / ε + 1) := Real.log_nonneg (by have : 0 < 64 / ε := (by positivity); linarith)
      calc 2 * Real.log (64 / ε + 1) = (Real.sqrt (2 * Real.log (64 / ε + 1))) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (((4 * K + 1 : ℕ) : ℝ) * z) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    have hexp : Real.exp (-((((4 * K + 1 : ℕ) : ℝ) * z) ^ 2 / 2)) ≤ 1 / (64 / ε + 1) := by
      calc Real.exp (-((((4 * K + 1 : ℕ) : ℝ) * z) ^ 2 / 2))
          ≤ Real.exp (-Real.log (64 / ε + 1)) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / (64 / ε + 1) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    have hlt : 4 * (1 / (64 / ε + 1)) < ε / 4 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hrew : ε * (64 / ε + 1) = 64 + ε := by field_simp [ne_of_gt hε]
      linarith
    linarith
  -- Choose `N₀` large enough so `h_N = ⌈z √N⌉₊ ≥ 1`, `2K + 1 ≤ N`, `4K / √N` small, and Berry–Esseen error small!
  set M_K : ℕ := 2 * K + 1
  set N₀ : ℕ := max (max (M_K + 2) (⌈(4 / z) ^ 2⌉₊ + 2))
    (⌈((5000 * (M_K : ℝ) ^ 2) / ε) ^ 2⌉₊ + 2)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_pos : 1 ≤ N := by
    have : M_K + 2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN; omega
  have hN_gt_MK : M_K < N := by
    have : M_K + 2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN; omega
  have hrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos)
  have hrtN_ge_4z : 4 / z ≤ Real.sqrt (N : ℝ) := by
    have h1 : (4 / z) ^ 2 ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hN)))
    have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at this
  have hrtN_ge_err : 5000 * (M_K : ℝ) ^ 2 / ε ≤ Real.sqrt (N : ℝ) := by
    have h1 : (5000 * (M_K : ℝ) ^ 2 / ε) ^ 2 ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hN)))
    have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at this
  -- Exact integer cutoff `h := ⌈z √N⌉₊`: for `x : ℤ`, `|x| < z √N ↔ |x| < h`!
  set hNat : ℕ := ⌈z * Real.sqrt (N : ℝ)⌉₊
  have hzrt_ge4 : 4 ≤ z * Real.sqrt (N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hrtN_ge_4z (le_of_lt hz)
    rwa [mul_div_cancel₀ _ (ne_of_gt hz)] at this
  have hh_ge1 : (1 : ℤ) ≤ (hNat : ℤ) := by
    have : 1 ≤ hNat := Nat.ceil_pos.mpr (by linarith)
    exact_mod_cast this
  have hh_bounds : z * Real.sqrt (N : ℝ) ≤ (hNat : ℝ) ∧ (hNat : ℝ) < z * Real.sqrt (N : ℝ) + 1 :=
    ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  have hiff_h : ∀ w : Fin N → Bool,
      (∀ k ≤ N, |(ssrwPos k w : ℝ)| < z * Real.sqrt (N : ℝ)) ↔ (∀ k ≤ N, |ssrwPos k w| < (hNat : ℤ)) := by
    intro w; constructor <;> intro hW k hk
    · have h1 := hW k hk
      have h2 : ((|ssrwPos k w| : ℤ) : ℝ) < (hNat : ℝ) := by
        rw [Int.cast_abs]; exact lt_of_lt_of_le h1 hh_bounds.1
      exact_mod_cast h2
    · have h1 : |ssrwPos k w| ≤ (hNat : ℤ) - 1 := by have := hW k hk; omega
      have h2 : (hNat : ℝ) - 1 < z * Real.sqrt (N : ℝ) := by linarith [hh_bounds.2]
      have h3 : ((|ssrwPos k w| : ℤ) : ℝ) ≤ (hNat : ℝ) - 1 := by exact_mod_cast h1
      rw [Int.cast_abs] at h3; linarith
  rw [Real.dist_eq, ssrwProb_congr N hiff_h, ssrw_two_sided_reflection N hh_ge1]
  -- Alternating sum properties of `p_r := ssrwProb N (∃ k ≤ N, (2r - 1) h ≤ W_k)`!
  let p : ℕ → ℝ := fun r => ssrwProb N (fun w => ∃ k ≤ N, ((2 * r - 1 : ℕ) : ℤ) * (hNat : ℤ) ≤ ssrwPos k w)
  have hp_anti : ∀ {r₁ r₂ : ℕ}, 1 ≤ r₁ → r₁ ≤ r₂ → p r₂ ≤ p r₁ := by
    intro r₁ r₂ hr1 h12; apply ssrwProb_mono; intro w ⟨k, hkN, hge⟩
    refine ⟨k, hkN, le_trans (mul_le_mul_of_nonneg_right ?_ (by omega)) hge⟩
    exact_mod_cast (show 2 * r₁ - 1 ≤ 2 * r₂ - 1 by omega)
  have hp_nn : ∀ r : ℕ, 0 ≤ p r := fun r => ssrwProb_nonneg N _
  -- Standard alternating-tail sandwich: for ANY `A < B` with `p` antitone & nonneg,
  -- `|∑_{r = A + 1}^B (-1)^r p r| ≤ p (A + 1)`!
  have halt_tail : ∀ (A L : ℕ), 1 ≤ A →
      |∑ r ∈ Finset.Icc (A + 1) (A + L), (-1 : ℝ) ^ r * p r| ≤ p (A + 1) := by
    intro A L hA
    -- Even simpler: prove `0 ≤ ∑_{j = 0}^{L-1} (-1)^j p(A + 1 + j) ≤ p(A + 1)` by 2-step induction on `L`!
    have haux : ∀ (n m : ℕ), 1 ≤ n →
        0 ≤ ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * p (n + j) ∧
          ∑ j ∈ Finset.range m, (-1 : ℝ) ^ j * p (n + j) ≤ p n := by
      intro n m hn
      induction m using Nat.strongRecOn generalizing n with
      | ind m ih =>
          rcases m with _ | _ | m'
          · simp [hp_nn n]
          · simp [hp_nn n]
          · have hsub := ih m' (by omega) (n + 2) (by omega)
            have hrew : ∑ j ∈ Finset.range (m' + 2), (-1 : ℝ) ^ j * p (n + j) =
                (p n - p (n + 1)) + ∑ j ∈ Finset.range m', (-1 : ℝ) ^ j * p (n + 2 + j) := by
              rw [Finset.sum_range_succ', Finset.sum_range_succ']
              simp only [pow_zero, one_mul, add_zero]
              have hshift : ∀ j : ℕ, (-1 : ℝ) ^ (j + 1 + 1) * p (n + (j + 1 + 1)) = (-1 : ℝ) ^ j * p (n + 2 + j) := by
                intro j; rw [pow_succ, pow_succ, show n + (j + 1 + 1) = n + 2 + j by omega]; ring
              simp_rw [hshift]; ring
            rw [hrew]
            have h1 : p (n + 1) ≤ p n := hp_anti hn (by omega)
            have h2 : p (n + 2) ≤ p (n + 1) := hp_anti (by omega) (by omega)
            exact ⟨by linarith [hsub.1], by linarith [hsub.2]⟩
    have hshift : ∑ r ∈ Finset.Icc (A + 1) (A + L), (-1 : ℝ) ^ r * p r =
        (-1 : ℝ) ^ (A + 1) * ∑ j ∈ Finset.range L, (-1 : ℝ) ^ j * p (A + 1 + j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun r => r - (A + 1)) ?_ ?_ ?_ ?_
      · intro r hr; rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩; exact Finset.mem_range.mpr (by omega)
      · intro r₁ h1 r₂ h2 heq
        have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; dsimp only at heq; omega
      · intro j hj
        refine ⟨A + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by dsimp; omega⟩
      · intro r hr
        have h1 : A + 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have heq : A + 1 + (r - (A + 1)) = r := by omega
        rw [← mul_assoc, ← pow_add, heq]
    rw [hshift, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hbd := haux (A + 1) L (by omega)
    rw [abs_of_nonneg hbd.1]; exact hbd.2
  -- Split `∑_{r=1}^N = ∑_{r=1}^{M_K} + ∑_{r=M_K+1}^N`!
  have hsum_split : ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * p r =
      (∑ r ∈ Finset.Icc 1 M_K, (-1 : ℝ) ^ r * p r) +
        ∑ r ∈ Finset.Icc (M_K + 1) (M_K + (N - M_K)), (-1 : ℝ) ^ r * p r := by
    have hpart : Finset.Icc 1 N = Finset.Icc 1 M_K ∪ Finset.Icc (M_K + 1) (M_K + (N - M_K)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 M_K) (Finset.Icc (M_K + 1) (M_K + (N - M_K))) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    rw [hpart, Finset.sum_union hdisj]
  -- Bound tail `2 * p (M_K + 1)` via `ssrw_reflection_max_ge` + `ssrw_hoeffding_one_sided`!
  have htail_ssrw : 2 * p (M_K + 1) < ε / 4 := by
    have hge_eq := ssrw_reflection_max_ge N (h := ((2 * (M_K + 1) - 1 : ℕ) : ℤ) * (hNat : ℤ)) (by positivity)
    have hle2 : p (M_K + 1) ≤ 2 * ssrwProb N (fun w => ((2 * (M_K + 1) - 1 : ℕ) : ℤ) * (hNat : ℤ) ≤ ssrwPos N w) := by
      dsimp only [p]; rw [hge_eq]
      have hmono := ssrwProb_mono N (fun w (h : ((2 * (M_K + 1) - 1 : ℕ) : ℤ) * (hNat : ℤ) < ssrwPos N w) => le_of_lt h)
      linarith
    have hhoeff : ssrwProb N (fun w => ((2 * (M_K + 1) - 1 : ℕ) : ℤ) * (hNat : ℤ) ≤ ssrwPos N w) ≤
        Real.exp (-((((4 * K + 1 : ℕ) : ℝ) * z) ^ 2 / 2)) := by
      have hcast_eq : ssrwProb N (fun w => ((2 * (M_K + 1) - 1 : ℕ) : ℤ) * (hNat : ℤ) ≤ ssrwPos N w) ≤
          ssrwProb N (fun w => (((4 * K + 1 : ℕ) : ℝ) * z * Real.sqrt (N : ℝ)) ≤ (ssrwPos N w : ℝ)) := by
        apply ssrwProb_mono; intro w hw
        have hwR : (((2 * (M_K + 1) - 1 : ℕ) : ℝ) * (hNat : ℝ)) ≤ (ssrwPos N w : ℝ) := by exact_mod_cast hw
        have h1 : ((4 * K + 1 : ℕ) : ℝ) ≤ ((2 * (M_K + 1) - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by dsimp only [M_K]; omega)
        have h2 : ((4 * K + 1 : ℕ) : ℝ) * (z * Real.sqrt (N : ℝ)) ≤ ((2 * (M_K + 1) - 1 : ℕ) : ℝ) * (hNat : ℝ) :=
          mul_le_mul h1 hh_bounds.1 (by positivity) (by positivity)
        linarith
      refine le_trans hcast_eq (le_trans (ssrw_hoeffding_one_sided hN_pos (by positivity)) (le_of_eq ?_))
      congr 1; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; field_simp [show (N : ℝ) ≠ 0 by positivity]
    have h2_bd : Real.sqrt (2 * Real.log (64 / ε + 1)) ≤ ((4 * K + 1 : ℕ) : ℝ) * z := by
      have ha : Real.sqrt (2 * Real.log (64 / ε + 1)) / z ≤ (K : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_max_right _ _)))
      have hb : Real.sqrt (2 * Real.log (64 / ε + 1)) ≤ (K : ℝ) * z := (div_le_iff₀ hz).mp ha
      have hc : (K : ℝ) ≤ ((4 * K + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith
    have hsq : 2 * Real.log (64 / ε + 1) ≤ (((4 * K + 1 : ℕ) : ℝ) * z) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (64 / ε + 1) := Real.log_nonneg (by have : 0 < 64 / ε := (by positivity); linarith)
      calc 2 * Real.log (64 / ε + 1) = (Real.sqrt (2 * Real.log (64 / ε + 1))) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (((4 * K + 1 : ℕ) : ℝ) * z) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2_bd 2
    have hexp : Real.exp (-((((4 * K + 1 : ℕ) : ℝ) * z) ^ 2 / 2)) ≤ 1 / (64 / ε + 1) := by
      calc Real.exp (-((((4 * K + 1 : ℕ) : ℝ) * z) ^ 2 / 2))
          ≤ Real.exp (-Real.log (64 / ε + 1)) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / (64 / ε + 1) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    have hlt : 4 * (1 / (64 / ε + 1)) < ε / 4 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hrew : ε * (64 / ε + 1) = 64 + ε := by field_simp [ne_of_gt hε]
      linarith
    linarith
  -- Bound each head term `|p r - 2 * (1 - Φ((2r - 1) z))| ≤ (1205 + 4 r) / √N` for `r ∈ Icc 1 M_K`!
  have hhead_term : ∀ r ∈ Finset.Icc 1 M_K,
      |p r - 2 * (1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z))| ≤
        (1205 + 4 * (M_K : ℝ)) / Real.sqrt (N : ℝ) := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrM⟩
    dsimp only [p]
    rw [ssrw_reflection_max_ge N (by positivity)]
    set t_r : ℝ := (((2 * r - 1 : ℕ) : ℝ) * (hNat : ℝ)) / Real.sqrt (N : ℝ)
    have htr_mul : t_r * Real.sqrt (N : ℝ) = ((2 * r - 1 : ℕ) : ℝ) * (hNat : ℝ) :=
      div_mul_cancel₀ _ (ne_of_gt hrtN_pos)
    have h1 : ssrwProb N (fun w => ((2 * r - 1 : ℕ) : ℤ) * (hNat : ℤ) ≤ ssrwPos N w) =
        1 - ssrwProb N (fun w => (ssrwPos N w : ℝ) < t_r * Real.sqrt (N : ℝ)) := by
      rw [← ssrwProb_compl]; apply ssrwProb_congr; intro w; rw [htr_mul, not_lt]
      exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
    have h2 : ssrwProb N (fun w => ((2 * r - 1 : ℕ) : ℤ) * (hNat : ℤ) < ssrwPos N w) =
        1 - ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ t_r * Real.sqrt (N : ℝ)) := by
      rw [← ssrwProb_compl]; apply ssrwProb_congr; intro w; rw [htr_mul, not_le]
      exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
    rw [h1, h2]
    have hbe1 := ssrw_berry_esseen_lt hN_pos t_r
    have hbe2 := ssrw_berry_esseen hN_pos t_r
    have htr_diff : |t_r - ((2 * r - 1 : ℕ) : ℝ) * z| ≤ 2 * (M_K : ℝ) / Real.sqrt (N : ℝ) := by
      have hsub : t_r - ((2 * r - 1 : ℕ) : ℝ) * z =
          ((2 * r - 1 : ℕ) : ℝ) * ((hNat : ℝ) - z * Real.sqrt (N : ℝ)) / Real.sqrt (N : ℝ) := by
        dsimp only [t_r]; field_simp [ne_of_gt hrtN_pos]
      rw [hsub, abs_div, abs_mul, abs_of_pos hrtN_pos, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (by linarith [hh_bounds.1])]
      apply div_le_div_of_nonneg_right _ (le_of_lt hrtN_pos)
      have h2r : ((2 * r - 1 : ℕ) : ℝ) ≤ 2 * (M_K : ℝ) := by exact_mod_cast (show 2 * r - 1 ≤ 2 * M_K by omega)
      nlinarith [hh_bounds.2]
    have hlip := le_trans (gaussianCDF_lipschitz_one_rf t_r (((2 * r - 1 : ℕ) : ℝ) * z)) htr_diff
    have hsum_c : 601 / Real.sqrt (N : ℝ) + 600 / Real.sqrt (N : ℝ) + 2 * (2 * (M_K : ℝ) / Real.sqrt (N : ℝ)) ≤
        (1205 + 4 * (M_K : ℝ)) / Real.sqrt (N : ℝ) := by
      have hrew : 601 / Real.sqrt (N : ℝ) + 600 / Real.sqrt (N : ℝ) + 2 * (2 * (M_K : ℝ) / Real.sqrt (N : ℝ)) =
          (1201 + 4 * (M_K : ℝ)) / Real.sqrt (N : ℝ) := by ring
      rw [hrew]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hrtN_pos)
    have ha1 := (abs_le.mp hbe1).1; have ha2 := (abs_le.mp hbe1).2
    have hb1 := (abs_le.mp hbe2).1; have hb2 := (abs_le.mp hbe2).2
    have hc1 := (abs_le.mp hlip).1; have hc2 := (abs_le.mp hlip).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hhead_err : |1 + 2 * (∑ r ∈ Finset.Icc 1 M_K, (-1 : ℝ) ^ r * p r) - bmSupCDFTrunc z M_K| < ε / 2 := by
    unfold bmSupCDFTrunc
    have hrew : (1 + 2 * ∑ r ∈ Finset.Icc 1 M_K, (-1 : ℝ) ^ r * p r) -
        (1 + 4 * ∑ r ∈ Finset.Icc 1 M_K, (-1 : ℝ) ^ r * (1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z))) =
        2 * ∑ r ∈ Finset.Icc 1 M_K, (-1 : ℝ) ^ r * (p r - 2 * (1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z))) := by
      have hsub1 : (1 + 2 * ∑ r ∈ Finset.Icc 1 M_K, (-1 : ℝ) ^ r * p r) -
          (1 + 4 * ∑ r ∈ Finset.Icc 1 M_K, (-1 : ℝ) ^ r * (1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z))) =
          (∑ r ∈ Finset.Icc 1 M_K, 2 * ((-1 : ℝ) ^ r * p r)) -
          (∑ r ∈ Finset.Icc 1 M_K, 4 * ((-1 : ℝ) ^ r * (1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z)))) := by
        rw [Finset.mul_sum, Finset.mul_sum]; ring
      rw [hsub1, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum_le : |∑ r ∈ Finset.Icc 1 M_K, (-1 : ℝ) ^ r * (p r - 2 * (1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z)))| ≤
        (M_K : ℝ) * ((1205 + 4 * (M_K : ℝ)) / Real.sqrt (N : ℝ)) := by
      calc _ ≤ ∑ r ∈ Finset.Icc 1 M_K, |(-1 : ℝ) ^ r * (p r - 2 * (1 - gaussianCDF (((2 * r - 1 : ℕ) : ℝ) * z)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.Icc 1 M_K, (1205 + 4 * (M_K : ℝ)) / Real.sqrt (N : ℝ) := by
            apply Finset.sum_le_sum; intro r hr
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hhead_term r hr
        _ = (M_K : ℝ) * ((1205 + 4 * (M_K : ℝ)) / Real.sqrt (N : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hMK_ge1 : (1 : ℝ) ≤ (M_K : ℝ) := by exact_mod_cast (show 1 ≤ M_K by dsimp only [M_K]; omega)
    have h2M_lt : 2 * ((M_K : ℝ) * ((1205 + 4 * (M_K : ℝ)) / Real.sqrt (N : ℝ))) < ε / 2 := by
      have h1 : 2 * ((M_K : ℝ) * ((1205 + 4 * (M_K : ℝ)) / Real.sqrt (N : ℝ))) =
          (2 * (M_K : ℝ) * (1205 + 4 * (M_K : ℝ))) / Real.sqrt (N : ℝ) := by ring
      rw [h1, div_lt_div_iff₀ hrtN_pos (by norm_num)]
      have h2 := (div_le_iff₀ hε).mp hrtN_ge_err
      nlinarith
    linarith
  -- Combine head + SSRW tail + `bmSupCDF` sandwich (`|bmSupCDFTrunc z (2K+1) - bmSupCDF z| ≤ 4(1 - Φ((4K+1)z)) < ε/4`)!
  have hsand := bmSupCDF_sandwich hz K
  have hbm_gap : |bmSupCDFTrunc z M_K - bmSupCDF z| < ε / 4 := by
    have hstep := bmSupCDFTrunc_step_rf z (2 * K)
    have hp : (-1 : ℝ) ^ (2 * K + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hp] at hstep
    have hgap : bmSupCDFTrunc z (2 * K) - bmSupCDFTrunc z (2 * K + 1) =
        4 * (1 - gaussianCDF (((4 * K + 1 : ℕ) : ℝ) * z)) := by
      have : 2 * (2 * K + 1) - 1 = 4 * K + 1 := by omega
      rw [this] at hstep; linarith
    dsimp only [M_K]
    rw [abs_of_nonpos (by linarith [hsand.1])]
    linarith [hsand.2, htail_bm]
  have htail_abs := halt_tail M_K (N - M_K) (by dsimp only [M_K]; omega)
  have htotal : (1 + 2 * ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * p r) - bmSupCDF z =
      (1 + 2 * ∑ r ∈ Finset.Icc 1 M_K, (-1 : ℝ) ^ r * p r - bmSupCDFTrunc z M_K) +
      2 * (∑ r ∈ Finset.Icc (M_K + 1) (M_K + (N - M_K)), (-1 : ℝ) ^ r * p r) +
      (bmSupCDFTrunc z M_K - bmSupCDF z) := by
    rw [hsum_split]; ring
  change |(1 + 2 * ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * p r) - bmSupCDF z| < ε
  rw [htotal]
  have htri1 := abs_add_le
    ((1 + 2 * ∑ r ∈ Finset.Icc 1 M_K, (-1 : ℝ) ^ r * p r - bmSupCDFTrunc z M_K) +
      2 * (∑ r ∈ Finset.Icc (M_K + 1) (M_K + (N - M_K)), (-1 : ℝ) ^ r * p r))
    (bmSupCDFTrunc z M_K - bmSupCDF z)
  have htri2 := abs_add_le
    (1 + 2 * ∑ r ∈ Finset.Icc 1 M_K, (-1 : ℝ) ^ r * p r - bmSupCDFTrunc z M_K)
    (2 * (∑ r ∈ Finset.Icc (M_K + 1) (M_K + (N - M_K)), (-1 : ℝ) ^ r * p r))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
  linarith

/-- **Global `2`-Lipschitzness & Monotonicity of `bmSupCDF` on `[0, ∞)` (`bmSupCDF_lipschitz`)**:
For every `0 ≤ z₁ ≤ z₂`, `0 ≤ bmSupCDF z₂ - bmSupCDF z₁ ≤ 4 (Φ(z₂) - Φ(z₁)) ≤ 2 (z₂ - z₁)`. -/
theorem bmSupCDF_lipschitz {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (h12 : z₁ ≤ z₂) :
    0 ≤ bmSupCDF z₂ - bmSupCDF z₁ ∧
      bmSupCDF z₂ - bmSupCDF z₁ ≤ 4 * (gaussianCDF z₂ - gaussianCDF z₁) ∧
      4 * (gaussianCDF z₂ - gaussianCDF z₁) ≤ 2 * (z₂ - z₁) := by
  have h2lip : 4 * (gaussianCDF z₂ - gaussianCDF z₁) ≤ 2 * (z₂ - z₁) := by
    have h1 := gaussianCDF_lipschitz z₂ z₁
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono h12)), abs_of_nonneg (by linarith)] at h1
    have hgt2 : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
      have hsq : (2 : ℝ) ^ 2 < 2 * Real.pi := by linarith [Real.pi_gt_three]
      have := Real.sqrt_lt_sqrt (by norm_num) hsq; rwa [Real.sqrt_sq (by norm_num)] at this
    have hinv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    nlinarith
  -- First prove for `0 < z₁ ≤ z₂` by passing to the limit from `ssrw_two_sided_sup_lt_tendsto` + `ssrw_reflection_max`!
  have hpos_case : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      0 ≤ bmSupCDF b - bmSupCDF a ∧ bmSupCDF b - bmSupCDF a ≤ 4 * (gaussianCDF b - gaussianCDF a) := by
    intro a b ha hab
    have hb : 0 < b := lt_of_lt_of_le ha hab
    -- For every `N ≥ 1`, let `P_N(u) := ssrwProb N (∀ k ≤ N, |W_k| < u √N)`.
    -- Then `0 ≤ P_N(b) - P_N(a) ≤ P_N(a √N ≤ max W < b √N) + P_N(a √N ≤ -min W < b √N) = 2 * (M_N(b) - M_N(a))`
    -- where `M_N(u) := ssrwProb N (∀ k ≤ N, W_k < u √N) → 2 Φ(u) - 1`!
    have hmax_lim : ∀ {u : ℝ}, 0 < u →
        Filter.Tendsto
          (fun N : ℕ => ssrwProb N (fun w => ∀ k ≤ N, (ssrwPos k w : ℝ) < u * Real.sqrt (N : ℝ)))
          Filter.atTop (nhds (2 * gaussianCDF u - 1)) := by
      intro u hu
      rw [Metric.tendsto_atTop]; intro ε hε
      set N₀ : ℕ := max (⌈(2 / u) ^ 2⌉₊ + 2) (⌈(1300 / ε) ^ 2⌉₊ + 2)
      refine ⟨N₀, fun N hN => ?_⟩
      have hN1 : 1 ≤ N := by have : 2 ≤ N := le_trans (by omega) (le_trans (le_max_left _ _) hN); omega
      have hrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
      have hrt_err : 1300 / ε ≤ Real.sqrt (N : ℝ) := by
        have h1 : (1300 / ε) ^ 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hN)))
        have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at this
      set hNat : ℕ := ⌈u * Real.sqrt (N : ℝ)⌉₊
      have hh1 : (1 : ℤ) ≤ (hNat : ℤ) := by exact_mod_cast Nat.ceil_pos.mpr (mul_pos hu hrtN)
      have hh_bd : u * Real.sqrt (N : ℝ) ≤ (hNat : ℝ) ∧ (hNat : ℝ) < u * Real.sqrt (N : ℝ) + 1 :=
        ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
      have hiff : ∀ w : Fin N → Bool,
          (∀ k ≤ N, (ssrwPos k w : ℝ) < u * Real.sqrt (N : ℝ)) ↔ (∀ k ≤ N, ssrwPos k w < (hNat : ℤ)) := by
        intro w; constructor <;> intro hW k hk
        · have : (ssrwPos k w : ℝ) < (hNat : ℝ) := lt_of_lt_of_le (hW k hk) hh_bd.1
          exact_mod_cast this
        · have h1 : ssrwPos k w ≤ (hNat : ℤ) - 1 := by have := hW k hk; omega
          have h2 : (ssrwPos k w : ℝ) ≤ (hNat : ℝ) - 1 := by exact_mod_cast h1
          linarith [hh_bd.2]
      rw [Real.dist_eq, ssrwProb_congr N hiff, ssrw_reflection_max N hh1]
      set t : ℝ := (hNat : ℝ) / Real.sqrt (N : ℝ)
      have ht_mul : t * Real.sqrt (N : ℝ) = (hNat : ℝ) := div_mul_cancel₀ _ (ne_of_gt hrtN)
      have hsplit : ssrwProb N (fun w => -(hNat : ℤ) ≤ ssrwPos N w ∧ ssrwPos N w < (hNat : ℤ)) =
          ssrwProb N (fun w => (ssrwPos N w : ℝ) < t * Real.sqrt (N : ℝ)) -
            ssrwProb N (fun w => (ssrwPos N w : ℝ) < (-t) * Real.sqrt (N : ℝ)) := by
        have hadd : ssrwProb N (fun w => -(hNat : ℤ) ≤ ssrwPos N w ∧ ssrwPos N w < (hNat : ℤ)) +
            ssrwProb N (fun w => (ssrwPos N w : ℝ) < (-t) * Real.sqrt (N : ℝ)) =
            ssrwProb N (fun w => (ssrwPos N w : ℝ) < t * Real.sqrt (N : ℝ)) := by
          rw [← ssrwExp_indicator, ← ssrwExp_indicator, ← ssrwExp_indicator]
          unfold ssrwExp; rw [← add_div, ← Finset.sum_add_distrib]
          congr 1; apply Finset.sum_congr rfl; intro w _
          rw [neg_mul, ht_mul]
          by_cases hlt : ssrwPos N w < -(hNat : ℤ)
          · have h1 : ¬ (-(hNat : ℤ) ≤ ssrwPos N w ∧ ssrwPos N w < (hNat : ℤ)) := by omega
            have h2 : (ssrwPos N w : ℝ) < -(hNat : ℝ) := by exact_mod_cast hlt
            have h3 : (ssrwPos N w : ℝ) < (hNat : ℝ) := by
              have hlt' : ssrwPos N w < (hNat : ℤ) := by omega
              exact_mod_cast hlt'
            simp [h1, h2, h3]
          · push Not at hlt
            have h2 : ¬ ((ssrwPos N w : ℝ) < -(hNat : ℝ)) := by
              rw [not_lt]; exact_mod_cast hlt
            by_cases hhi : ssrwPos N w < (hNat : ℤ)
            · have h3 : (ssrwPos N w : ℝ) < (hNat : ℝ) := by exact_mod_cast hhi
              simp [hlt, hhi, h2, h3]
            · have h3 : ¬ ((ssrwPos N w : ℝ) < (hNat : ℝ)) := by rw [not_lt]; exact_mod_cast (not_lt.mp hhi)
              simp [hhi, h2, h3]
        linarith
      rw [hsplit]
      have hb1 := ssrw_berry_esseen_lt hN1 t
      have hb2 := ssrw_berry_esseen_lt hN1 (-t)
      rw [gaussianCDF_neg] at hb2
      have htu : |t - u| ≤ 1 / Real.sqrt (N : ℝ) := by
        have hsub : t - u = ((hNat : ℝ) - u * Real.sqrt (N : ℝ)) / Real.sqrt (N : ℝ) := by
          dsimp only [t]; field_simp [ne_of_gt hrtN]
        rw [hsub, abs_div, abs_of_pos hrtN, abs_of_nonneg (by linarith [hh_bd.1])]
        exact div_le_div_of_nonneg_right (by linarith [hh_bd.2]) (le_of_lt hrtN)
      have hlip := le_trans (gaussianCDF_lipschitz_one_rf t u) htu
      have hlt_ε : 1204 / Real.sqrt (N : ℝ) < ε := by
        rw [div_lt_iff₀ hrtN]; have := (div_le_iff₀ hε).mp hrt_err; linarith
      have h1 := (abs_le.mp hb1).1; have h2 := (abs_le.mp hb1).2
      have h3 := (abs_le.mp hb2).1; have h4 := (abs_le.mp hb2).2
      have h5 := (abs_le.mp hlip).1; have h6 := (abs_le.mp hlip).2
      have hsum : 601 / Real.sqrt (N : ℝ) + 601 / Real.sqrt (N : ℝ) + 2 * (1 / Real.sqrt (N : ℝ)) =
          1204 / Real.sqrt (N : ℝ) := by ring
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hpt_ineq : ∀ N : ℕ,
        0 ≤ ssrwProb N (fun w => ∀ k ≤ N, |(ssrwPos k w : ℝ)| < b * Real.sqrt (N : ℝ)) -
              ssrwProb N (fun w => ∀ k ≤ N, |(ssrwPos k w : ℝ)| < a * Real.sqrt (N : ℝ)) ∧
        ssrwProb N (fun w => ∀ k ≤ N, |(ssrwPos k w : ℝ)| < b * Real.sqrt (N : ℝ)) -
          ssrwProb N (fun w => ∀ k ≤ N, |(ssrwPos k w : ℝ)| < a * Real.sqrt (N : ℝ)) ≤
          2 * (ssrwProb N (fun w => ∀ k ≤ N, (ssrwPos k w : ℝ) < b * Real.sqrt (N : ℝ)) -
               ssrwProb N (fun w => ∀ k ≤ N, (ssrwPos k w : ℝ) < a * Real.sqrt (N : ℝ))) := by
      intro N
      have hmono : ssrwProb N (fun w => ∀ k ≤ N, |(ssrwPos k w : ℝ)| < a * Real.sqrt (N : ℝ)) ≤
          ssrwProb N (fun w => ∀ k ≤ N, |(ssrwPos k w : ℝ)| < b * Real.sqrt (N : ℝ)) :=
        ssrwProb_mono N fun w hw k hk => lt_of_lt_of_le (hw k hk) (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))
      refine ⟨by linarith, ?_⟩
      -- Pointwise: `1_{|W|<b} - 1_{|W|<a} ≤ (1_{W<b} - 1_{W<a}) + (1_{-W<b} - 1_{-W<a})`!
      have hdiff_le : ssrwProb N (fun w => ∀ k ≤ N, |(ssrwPos k w : ℝ)| < b * Real.sqrt (N : ℝ)) -
            ssrwProb N (fun w => ∀ k ≤ N, |(ssrwPos k w : ℝ)| < a * Real.sqrt (N : ℝ)) ≤
          (ssrwProb N (fun w => ∀ k ≤ N, (ssrwPos k w : ℝ) < b * Real.sqrt (N : ℝ)) -
            ssrwProb N (fun w => ∀ k ≤ N, (ssrwPos k w : ℝ) < a * Real.sqrt (N : ℝ))) +
          (ssrwProb N (fun w => ∀ k ≤ N, -(ssrwPos k w : ℝ) < b * Real.sqrt (N : ℝ)) -
            ssrwProb N (fun w => ∀ k ≤ N, -(ssrwPos k w : ℝ) < a * Real.sqrt (N : ℝ))) := by
        simp_rw [← ssrwExp_indicator]; unfold ssrwExp
        rw [← sub_div, ← sub_div, ← sub_div, ← add_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply Finset.sum_le_sum; intro w _
        have himp_pos : (∀ k ≤ N, (ssrwPos k w : ℝ) < a * Real.sqrt (N : ℝ)) →
            (∀ k ≤ N, (ssrwPos k w : ℝ) < b * Real.sqrt (N : ℝ)) := fun h k hk =>
          lt_of_lt_of_le (h k hk) (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))
        have himp_neg : (∀ k ≤ N, -(ssrwPos k w : ℝ) < a * Real.sqrt (N : ℝ)) →
            (∀ k ≤ N, -(ssrwPos k w : ℝ) < b * Real.sqrt (N : ℝ)) := fun h k hk =>
          lt_of_lt_of_le (h k hk) (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))
        have habs_iff : ∀ u : ℝ, (∀ k ≤ N, |(ssrwPos k w : ℝ)| < u * Real.sqrt (N : ℝ)) ↔
            (∀ k ≤ N, (ssrwPos k w : ℝ) < u * Real.sqrt (N : ℝ)) ∧
              (∀ k ≤ N, -(ssrwPos k w : ℝ) < u * Real.sqrt (N : ℝ)) := fun u =>
          ⟨fun h => ⟨fun k hk => (abs_lt.mp (h k hk)).2, fun k hk => by linarith [(abs_lt.mp (h k hk)).1]⟩,
           fun ⟨h1, h2⟩ k hk => abs_lt.mpr ⟨by linarith [h2 k hk], h1 k hk⟩⟩
        have hbool : ∀ (Ab Aa Pb Pa Qb Qa : Prop)
            {d1 : Decidable Ab} {d2 : Decidable Aa} {d3 : Decidable Pb}
            {d4 : Decidable Pa} {d5 : Decidable Qb} {d6 : Decidable Qa},
            (Ab ↔ Pb ∧ Qb) → (Aa ↔ Pa ∧ Qa) → (Pa → Pb) → (Qa → Qb) →
            (@ite ℝ Ab d1 1 0) - (@ite ℝ Aa d2 1 0) ≤
              ((@ite ℝ Pb d3 1 0) - (@ite ℝ Pa d4 1 0)) + ((@ite ℝ Qb d5 1 0) - (@ite ℝ Qa d6 1 0)) := by
          intro Ab Aa Pb Pa Qb Qa _ _ _ _ _ _ hAb hAa hP hQ
          by_cases ab : Ab <;> by_cases aa : Aa <;> by_cases pb : Pb <;> by_cases pa : Pa <;>
            by_cases qb : Qb <;> by_cases qa : Qa <;> simp_all
        exact hbool _ _ _ _ _ _ (habs_iff b) (habs_iff a) himp_pos himp_neg
      have hsym_u : ∀ u : ℝ, ssrwProb N (fun w => ∀ k ≤ N, -(ssrwPos k w : ℝ) < u * Real.sqrt (N : ℝ)) =
          ssrwProb N (fun w => ∀ k ≤ N, (ssrwPos k w : ℝ) < u * Real.sqrt (N : ℝ)) := by
        intro u; rw [← ssrwProb_neg]; apply ssrwProb_congr; intro w
        constructor <;> intro h k hk <;> simpa [ssrwPos_neg] using h k hk
      rw [hsym_u b, hsym_u a] at hdiff_le; linarith
    have hlimL := (ssrw_two_sided_sup_lt_tendsto hb).sub (ssrw_two_sided_sup_lt_tendsto ha)
    have hlimR := ((hmax_lim hb).sub (hmax_lim ha)).const_mul (2 : ℝ)
    have hR_val : 2 * ((2 * gaussianCDF b - 1) - (2 * gaussianCDF a - 1)) = 4 * (gaussianCDF b - gaussianCDF a) := by ring
    rw [hR_val] at hlimR
    exact ⟨ge_of_tendsto' hlimL (fun N => (hpt_ineq N).1), le_of_tendsto_of_tendsto' hlimL hlimR (fun N => (hpt_ineq N).2)⟩
  rcases eq_or_lt_of_le hz₁ with rfl | hz₁_pos
  · -- `z₁ = 0`: `bmSupCDF 0 = 0`, and for `z₂ > 0`, `bmSupCDF z₂ ≤ 4 (Φ(z₂) - 1/2)` by taking `a → 0⁺`!
    rw [bmSupCDF_nonpos le_rfl, sub_zero]
    rcases eq_or_lt_of_le h12 with rfl | hz₂_pos
    · simp [bmSupCDF_nonpos le_rfl]
    · -- Notice `0 ≤ bmSupCDF z₂ ≤ bmSupCDFTrunc z₂ 0 = 1`, AND even sharper:
      -- `bmSupCDF z₂ ≤ 2 Φ(z₂) - 1 ≤ 4 (Φ(z₂) - Φ(0))` directly from `bmSupCDFTrunc z₂ 1 = 1 - 4 (1 - Φ(z₂))`?
      -- Even cleaner: for ANY `a ∈ (0, z₂)`, `0 ≤ bmSupCDF a`? Wait: check `bmSupCDF a → 0` as `a → 0⁺`!
      -- Actually `ssrwProb N (∀ k ≤ N, |W_k| < z₂ √N) ≤ ssrwProb N (∀ k ≤ N, W_k < z₂ √N) → 2 Φ(z₂) - 1 = 2 (Φ(z₂) - Φ(0)) ≤ 4 (Φ(z₂) - Φ(0))`!
      have hge0 : 0 ≤ bmSupCDF z₂ := by
        exact ge_of_tendsto' (ssrw_two_sided_sup_lt_tendsto hz₂_pos) (fun N => ssrwProb_nonneg N _)
      have hle4 : bmSupCDF z₂ ≤ 4 * (gaussianCDF z₂ - gaussianCDF 0) := by
        -- Compare `|W_k| < z₂ √N` against `|W_N| < z₂ √N`!
        have h1 : ∀ N : ℕ, 1 ≤ N →
            ssrwProb N (fun w => ∀ k ≤ N, |(ssrwPos k w : ℝ)| < z₂ * Real.sqrt (N : ℝ)) ≤
              ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ z₂ * Real.sqrt (N : ℝ)) -
                ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ (-z₂) * Real.sqrt (N : ℝ)) := by
          intro N _
          have hsub : ssrwProb N (fun w => ∀ k ≤ N, |(ssrwPos k w : ℝ)| < z₂ * Real.sqrt (N : ℝ)) +
              ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ (-z₂) * Real.sqrt (N : ℝ)) ≤
              ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ z₂ * Real.sqrt (N : ℝ)) := by
            simp_rw [← ssrwExp_indicator]; unfold ssrwExp
            rw [← add_div, ← Finset.sum_add_distrib]
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply Finset.sum_le_sum; intro w _
            have hbool : ∀ (A B C : Prop) {dA : Decidable A} {dB : Decidable B} {dC : Decidable C},
                (A → ¬ B) → (A → C) → (B → C) →
                (@ite ℝ A dA 1 0) + (@ite ℝ B dB 1 0) ≤ (@ite ℝ C dC 1 0) := by
              intro A B C _ _ _ hAB hAC hBC; by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp_all
            exact hbool _ _ _
              (fun hA hB => by have hN := abs_lt.mp (hA N le_rfl); rw [neg_mul] at hB; linarith [hN.1])
              (fun hA => le_of_lt (abs_lt.mp (hA N le_rfl)).2)
              (fun hB => le_trans hB (by nlinarith [Real.sqrt_nonneg (N : ℝ)]))
          linarith
        have hlimR : Filter.Tendsto (fun N : ℕ =>
            ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ z₂ * Real.sqrt (N : ℝ)) -
              ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ (-z₂) * Real.sqrt (N : ℝ)))
            Filter.atTop (nhds (2 * gaussianCDF z₂ - 1)) := by
          have hbe_lim : ∀ u : ℝ, Filter.Tendsto
              (fun N : ℕ => ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ u * Real.sqrt (N : ℝ)))
              Filter.atTop (nhds (gaussianCDF u)) := by
            intro u; rw [Metric.tendsto_atTop]; intro ε hε
            refine ⟨⌈(600 / ε) ^ 2⌉₊ + 2, fun N hN => ?_⟩
            have hN1 : 1 ≤ N := by omega
            have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
            have hrt_gt : 600 / ε < Real.sqrt (N : ℝ) := by
              have h1 : (600 / ε) ^ 2 < (N : ℝ) := by
                have hc := Nat.le_ceil ((600 / ε) ^ 2)
                have h2 : (⌈(600 / ε) ^ 2⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show ⌈(600 / ε) ^ 2⌉₊ + 1 ≤ N by omega)
                linarith
              have := Real.sqrt_lt_sqrt (by positivity) h1; rwa [Real.sqrt_sq (by positivity)] at this
            rw [Real.dist_eq]
            exact lt_of_le_of_lt (ssrw_berry_esseen hN1 u) ((div_lt_iff₀ hrt_pos).mpr ((div_lt_iff₀ hε).mp hrt_gt |>.trans_eq (mul_comm _ _)))
          have hsub := (hbe_lim z₂).sub (hbe_lim (-z₂))
          rwa [gaussianCDF_neg, show gaussianCDF z₂ - (1 - gaussianCDF z₂) = 2 * gaussianCDF z₂ - 1 by ring] at hsub
        have hle2 := le_of_tendsto_of_tendsto (ssrw_two_sided_sup_lt_tendsto hz₂_pos) hlimR
          (Filter.eventually_atTop.mpr ⟨1, h1⟩)
        have hΦ0 : gaussianCDF 0 = 1 / 2 := gaussianCDF_zero
        have hΦge : 1 / 2 ≤ gaussianCDF z₂ := by rw [← hΦ0]; exact gaussianCDF_mono (le_of_lt hz₂_pos)
        linarith
      exact ⟨hge0, hle4, h2lip⟩
  · have hp := hpos_case hz₁_pos h12
    exact ⟨hp.1, hp.2, h2lip⟩

end AndreReflectionAndBMSupCDF


/-! ## §4. Tier 3: Unconditional Syracuse Extremal Functional Limit Theorems

Bridges the finite-space SSRW reflection laws (§3) to the Syracuse valuation walk `W_X^{syr}`
and detrended log-orbit process `B_X^{syr}` (`syrLogProcess`) on `oddIcc X` for every
`0 < c < 1 / log(4/3)` via:
1. `tv_donsker_increments` on fixed-count dyadic shells (`probOddIcc_sub_le_of_dyadic`),
2. zero-smoothing `lindeberg_coord_interval_swap` (§2),
3. Tier 2 exponential modulus-of-continuity tightness `collatz_donsker_tightness_walk` and
   SSRW within-block Etemadi maximal inequality (`ssrw_etemadi_maximal`), and
4. uniform sup-norm log-orbit linearization `probOddIcc_log_orbit_approx`. -/

section Tier3SyracuseExtremalLaws

/-- Centered Syracuse valuation walk at integer step `j` (normalized by `√(2 log X)`). -/
private noncomputable def syrWalkVal (X j N : ℕ) : ℝ :=
  (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ))

private theorem floor_div_log_mul_log_rf {X : ℕ} (hX : 2 ≤ X) (j : ℕ) :
    ⌊((j : ℝ) / Real.log (X : ℝ)) * Real.log (X : ℝ)⌋₊ = j := by
  have hL : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  rw [div_mul_cancel₀ _ (ne_of_gt hL), Nat.floor_natCast]

private theorem syracuseIncrements_replicate_take_sum_nat_rf :
    ∀ (K d j N : ℕ), j ≤ K →
      ((syracuseIncrements (List.replicate K d) N).take j).sum = (syracuseVals (j * d) N).sum
  | 0, _, j, N, hj => by
      have hj0 : j = 0 := by omega
      subst hj0; simp [syracuseVals]
  | K + 1, d, j, N, hj => by
      rw [List.replicate_succ, syracuseIncrements]
      cases j with
      | zero => simp [syracuseVals]
      | succ j' =>
          simp only [List.take_succ_cons, List.sum_cons]
          rw [syracuseIncrements_replicate_take_sum_nat_rf K d j' (syracuseIter d N) (by omega),
            ← syracuseVals_sum_add d (j' * d) N]
          congr 2; ring

private theorem syracuseIncrements_replicate_length_rf :
    ∀ (K d N : ℕ), (syracuseIncrements (List.replicate K d) N).length = K
  | 0, _, _ => rfl
  | K + 1, d, N => by
      rw [List.replicate_succ, syracuseIncrements, List.length_cons,
        syracuseIncrements_replicate_length_rf K d (syracuseIter d N)]

private theorem syracuseIncrements_replicate_take_sum_rf (K d j N : ℕ) (hj : j ≤ K) :
    (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take j).sum =
      2 * ((j * d : ℕ) : ℝ) - ((syracuseVals (j * d) N).sum : ℝ) := by
  rw [← List.map_take]
  have hsum_map : ∀ (xs : List ℕ),
      (xs.map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).sum =
        (xs.length : ℝ) * (2 * (d : ℝ)) - (xs.sum : ℝ) := by
    intro xs; induction xs with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
  rw [hsum_map, List.length_take, syracuseIncrements_replicate_length_rf, Nat.min_eq_left hj,
    syracuseIncrements_replicate_take_sum_nat_rf K d j N hj]
  push_cast; ring

private theorem syracuseIncrements_replicate_sum_rf (K d N : ℕ) :
    ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).sum =
      2 * ((K * d : ℕ) : ℝ) - ((syracuseVals (K * d) N).sum : ℝ) := by
  have hlen : ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).length = K := by
    rw [List.length_map, syracuseIncrements_replicate_length_rf]
  have h := syracuseIncrements_replicate_take_sum_rf K d K N le_rfl
  rwa [List.take_of_length_le (le_of_eq hlen)] at h

private theorem isCoordInterval_end_le_rf (K : ℕ) (b : ℝ) :
    IsCoordInterval K (fun xs => xs.sum ≤ b) := by
  intro pre suf _
  refine ⟨fun x => x ≤ b - (pre.sum + suf.sum), fun x => ?_,
    Or.inr (Or.inr (Or.inl ⟨b - (pre.sum + suf.sum), Or.inl fun _ => Iff.rfl⟩))⟩
  dsimp only; rw [List.sum_append, List.sum_cons]; constructor <;> intro h <;> linarith

/-! #### Elementary `probOddIcc` Union / Compl Helpers -/

private theorem probOddIcc_union_le_rf (X : ℕ) (P Q : ℕ → Prop) :
    probOddIcc X (fun N => P N ∨ Q N) ≤ probOddIcc X P + probOddIcc X Q := by
  unfold probOddIcc
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (@Finset.filter ℕ (fun N => P N ∨ Q N) (Classical.decPred _) (oddIcc X)) ⊆
      (@Finset.filter ℕ P (Classical.decPred _) (oddIcc X)) ∪
        (@Finset.filter ℕ Q (Classical.decPred _) (oddIcc X)) := by
    intro N hN
    simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
    rcases hN.2 with hP | hQ
    · exact Or.inl ⟨hN.1, hP⟩
    · exact Or.inr ⟨hN.1, hQ⟩
  exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem probOddIcc_diff_eq_rf (X : ℕ) {P Q : ℕ → Prop} (hQP : ∀ N ∈ oddIcc X, Q N → P N) :
    probOddIcc X (fun N => P N ∧ ¬ Q N) = probOddIcc X P - probOddIcc X Q := by
  unfold probOddIcc
  rw [← sub_div]
  have hpart : (@Finset.filter ℕ P (Classical.decPred _) (oddIcc X)) =
      (@Finset.filter ℕ (fun N => P N ∧ ¬ Q N) (Classical.decPred _) (oddIcc X)) ∪
        (@Finset.filter ℕ Q (Classical.decPred _) (oddIcc X)) := by
    ext N; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hI, hP⟩
      by_cases hQ : Q N
      · exact Or.inr ⟨hI, hQ⟩
      · exact Or.inl ⟨hI, hP, hQ⟩
    · rintro (⟨hI, hP, _⟩ | ⟨hI, hQ⟩)
      · exact ⟨hI, hP⟩
      · exact ⟨hI, hQP N hI hQ⟩
  have hdisj : Disjoint
      (@Finset.filter ℕ (fun N => P N ∧ ¬ Q N) (Classical.decPred _) (oddIcc X))
      (@Finset.filter ℕ Q (Classical.decPred _) (oddIcc X)) := by
    rw [Finset.disjoint_left]; intro N h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact h1.2.2 h2.2
  have hnat : (@Finset.filter ℕ P (Classical.decPred _) (oddIcc X)).card =
      (@Finset.filter ℕ (fun N => P N ∧ ¬ Q N) (Classical.decPred _) (oddIcc X)).card +
        (@Finset.filter ℕ Q (Classical.decPred _) (oddIcc X)).card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hR : ((@Finset.filter ℕ P (Classical.decPred _) (oddIcc X)).card : ℝ) =
      ((@Finset.filter ℕ (fun N => P N ∧ ¬ Q N) (Classical.decPred _) (oddIcc X)).card : ℝ) +
        ((@Finset.filter ℕ Q (Classical.decPred _) (oddIcc X)).card : ℝ) := by exact_mod_cast hnat
  congr 1; linarith

private theorem ssrwProb_union_le_rf (N : ℕ) (P Q : (Fin N → Bool) → Prop) :
    ssrwProb N (fun w => P w ∨ Q w) ≤ ssrwProb N P + ssrwProb N Q := by
  simp_rw [← ssrwExp_indicator]; unfold ssrwExp
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum; intro w _
  have hbool : ∀ (A B AB : Prop) {dA : Decidable A} {dB : Decidable B} {dAB : Decidable AB},
      (AB ↔ A ∨ B) → (@ite ℝ AB dAB 1 0) ≤ (@ite ℝ A dA 1 0) + (@ite ℝ B dB 1 0) := by
    intro A B AB _ _ _ h; by_cases a : A <;> by_cases b : B <;> by_cases ab : AB <;> simp_all
  exact hbool _ _ _ Iff.rfl

private theorem ssrwProb_diff_eq_rf (N : ℕ) {P Q : (Fin N → Bool) → Prop} (hQP : ∀ w, Q w → P w) :
    ssrwProb N (fun w => P w ∧ ¬ Q w) = ssrwProb N P - ssrwProb N Q := by
  have hadd : ssrwProb N (fun w => P w ∧ ¬ Q w) + ssrwProb N Q = ssrwProb N P := by
    simp_rw [← ssrwExp_indicator]; unfold ssrwExp
    rw [← add_div, ← Finset.sum_add_distrib]; congr 1
    apply Finset.sum_congr rfl; intro w _
    have hbool : ∀ (A B AB : Prop) {dA : Decidable A} {dB : Decidable B} {dAB : Decidable AB},
        (B → A) → (AB ↔ A ∧ ¬ B) → (@ite ℝ AB dAB 1 0) + (@ite ℝ B dB 1 0) = (@ite ℝ A dA 1 0) := by
      intro A B AB _ _ _ h1 h2; by_cases a : A <;> by_cases b : B <;> by_cases ab : AB <;> simp_all
    exact hbool _ _ _ (hQP w) Iff.rfl
  linarith

/-! #### Exact SSRW Extremal Limits (`max`, `min`, `joint`) -/

private theorem ssrw_max_lt_tendsto_rf {u : ℝ} (hu : 0 < u) :
    Filter.Tendsto
      (fun N : ℕ => ssrwProb N (fun w => ∀ k ≤ N, (ssrwPos k w : ℝ) < u * Real.sqrt (N : ℝ)))
      Filter.atTop (nhds (2 * gaussianCDF u - 1)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set N₀ : ℕ := max (⌈(2 / u) ^ 2⌉₊ + 2) (⌈(1300 / ε) ^ 2⌉₊ + 2)
  refine ⟨N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by have : 2 ≤ N := le_trans (by omega) (le_trans (le_max_left _ _) hN); omega
  have hrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
  have hrt_err : 1300 / ε ≤ Real.sqrt (N : ℝ) := by
    have h1 : (1300 / ε) ^ 2 ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hN)))
    have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at this
  set hNat : ℕ := ⌈u * Real.sqrt (N : ℝ)⌉₊
  have hh1 : (1 : ℤ) ≤ (hNat : ℤ) := by exact_mod_cast Nat.ceil_pos.mpr (mul_pos hu hrtN)
  have hh_bd : u * Real.sqrt (N : ℝ) ≤ (hNat : ℝ) ∧ (hNat : ℝ) < u * Real.sqrt (N : ℝ) + 1 :=
    ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hiff : ∀ w : Fin N → Bool,
      (∀ k ≤ N, (ssrwPos k w : ℝ) < u * Real.sqrt (N : ℝ)) ↔ (∀ k ≤ N, ssrwPos k w < (hNat : ℤ)) := by
    intro w; constructor <;> intro hW k hk
    · have : (ssrwPos k w : ℝ) < (hNat : ℝ) := lt_of_lt_of_le (hW k hk) hh_bd.1
      exact_mod_cast this
    · have h1 : ssrwPos k w ≤ (hNat : ℤ) - 1 := by have := hW k hk; omega
      have h2 : (ssrwPos k w : ℝ) ≤ (hNat : ℝ) - 1 := by exact_mod_cast h1
      linarith [hh_bd.2]
  rw [Real.dist_eq, ssrwProb_congr N hiff, ssrw_reflection_max N hh1]
  set t : ℝ := (hNat : ℝ) / Real.sqrt (N : ℝ)
  have ht_mul : t * Real.sqrt (N : ℝ) = (hNat : ℝ) := div_mul_cancel₀ _ (ne_of_gt hrtN)
  have hsplit : ssrwProb N (fun w => -(hNat : ℤ) ≤ ssrwPos N w ∧ ssrwPos N w < (hNat : ℤ)) =
      ssrwProb N (fun w => (ssrwPos N w : ℝ) < t * Real.sqrt (N : ℝ)) -
        ssrwProb N (fun w => (ssrwPos N w : ℝ) < (-t) * Real.sqrt (N : ℝ)) := by
    have hrew : ssrwProb N (fun w => -(hNat : ℤ) ≤ ssrwPos N w ∧ ssrwPos N w < (hNat : ℤ)) =
        ssrwProb N (fun w => (ssrwPos N w : ℝ) < t * Real.sqrt (N : ℝ) ∧
          ¬ ((ssrwPos N w : ℝ) < (-t) * Real.sqrt (N : ℝ))) := by
      apply ssrwProb_congr; intro w; rw [neg_mul, ht_mul, not_lt]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [hrew]
    exact ssrwProb_diff_eq_rf N fun w hw => by
      rw [neg_mul, ht_mul] at hw; rw [ht_mul]; linarith [show (0 : ℝ) < (hNat : ℝ) by exact_mod_cast hh1]
  rw [hsplit]
  have hb1 := ssrw_berry_esseen_lt hN1 t
  have hb2 := ssrw_berry_esseen_lt hN1 (-t)
  rw [gaussianCDF_neg] at hb2
  have htu : |t - u| ≤ 1 / Real.sqrt (N : ℝ) := by
    have hsub : t - u = ((hNat : ℝ) - u * Real.sqrt (N : ℝ)) / Real.sqrt (N : ℝ) := by
      dsimp only [t]; field_simp [ne_of_gt hrtN]
    rw [hsub, abs_div, abs_of_pos hrtN, abs_of_nonneg (by linarith [hh_bd.1])]
    exact div_le_div_of_nonneg_right (by linarith [hh_bd.2]) (le_of_lt hrtN)
  have hlip := le_trans (gaussianCDF_lipschitz_one_rf t u) htu
  have hlt_ε : 1204 / Real.sqrt (N : ℝ) < ε := by
    rw [div_lt_iff₀ hrtN]; have := (div_le_iff₀ hε).mp hrt_err; linarith
  have h1 := (abs_le.mp hb1).1; have h2 := (abs_le.mp hb1).2
  have h3 := (abs_le.mp hb2).1; have h4 := (abs_le.mp hb2).2
  have h5 := (abs_le.mp hlip).1; have h6 := (abs_le.mp hlip).2
  have hsum : 601 / Real.sqrt (N : ℝ) + 601 / Real.sqrt (N : ℝ) + 2 * (1 / Real.sqrt (N : ℝ)) =
      1204 / Real.sqrt (N : ℝ) := by ring
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private theorem ssrw_min_gt_tendsto_rf {u : ℝ} (hu : 0 < u) :
    Filter.Tendsto
      (fun N : ℕ => ssrwProb N (fun w => ∀ k ≤ N, -(u * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ)))
      Filter.atTop (nhds (2 * gaussianCDF u - 1)) := by
  have heq : (fun N : ℕ => ssrwProb N (fun w => ∀ k ≤ N, -(u * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ))) =
      (fun N : ℕ => ssrwProb N (fun w => ∀ k ≤ N, (ssrwPos k w : ℝ) < u * Real.sqrt (N : ℝ))) := by
    funext N; rw [← ssrwProb_neg]; apply ssrwProb_congr; intro w
    constructor <;> intro hW k hk
    · have := hW k hk; rw [ssrwPos_neg, Int.cast_neg] at this; linarith
    · rw [ssrwPos_neg, Int.cast_neg]; linarith [hW k hk]
  rw [heq]; exact ssrw_max_lt_tendsto_rf hu

private theorem ssrw_joint_max_ge_end_le_tendsto_rf {a b : ℝ} (ha : 0 < a) (hba : b ≤ a) :
    Filter.Tendsto
      (fun N : ℕ => ssrwProb N (fun w =>
        (∃ k ≤ N, a * Real.sqrt (N : ℝ) ≤ (ssrwPos k w : ℝ)) ∧
          (ssrwPos N w : ℝ) ≤ b * Real.sqrt (N : ℝ)))
      Filter.atTop (nhds (gaussianCDF (b - 2 * a))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set N₀ : ℕ := ⌈(700 / ε) ^ 2⌉₊ + 2
  refine ⟨N₀, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
  have hrt_err : 700 / ε ≤ Real.sqrt (N : ℝ) := by
    have h1 : (700 / ε) ^ 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at this
  set hNat : ℕ := ⌈a * Real.sqrt (N : ℝ)⌉₊
  set bInt : ℤ := ⌊b * Real.sqrt (N : ℝ)⌋
  have hh_bd : a * Real.sqrt (N : ℝ) ≤ (hNat : ℝ) ∧ (hNat : ℝ) < a * Real.sqrt (N : ℝ) + 1 :=
    ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hb_bd : b * Real.sqrt (N : ℝ) - 1 < (bInt : ℝ) ∧ (bInt : ℝ) ≤ b * Real.sqrt (N : ℝ) :=
    ⟨by linarith [Int.lt_floor_add_one (b * Real.sqrt (N : ℝ))], Int.floor_le _⟩
  have hble : bInt ≤ (hNat : ℤ) := by
    have hR : (bInt : ℝ) ≤ (hNat : ℝ) := by
      have := mul_le_mul_of_nonneg_right hba (le_of_lt hrtN); linarith [hb_bd.2, hh_bd.1]
    exact_mod_cast hR
  have hiff : ∀ w : Fin N → Bool,
      ((∃ k ≤ N, a * Real.sqrt (N : ℝ) ≤ (ssrwPos k w : ℝ)) ∧ (ssrwPos N w : ℝ) ≤ b * Real.sqrt (N : ℝ)) ↔
      ((∃ k ≤ N, (hNat : ℤ) ≤ ssrwPos k w) ∧ ssrwPos N w ≤ bInt) := by
    intro w; constructor
    · rintro ⟨⟨k, hkN, hk⟩, hNb⟩
      refine ⟨⟨k, hkN, ?_⟩, ?_⟩
      · by_contra hlt; push Not at hlt
        have h1 : ssrwPos k w ≤ (hNat : ℤ) - 1 := by omega
        have h2 : (ssrwPos k w : ℝ) ≤ (hNat : ℝ) - 1 := by exact_mod_cast h1
        linarith [hh_bd.2]
      · exact Int.le_floor.mpr hNb
    · rintro ⟨⟨k, hkN, hk⟩, hNb⟩
      refine ⟨⟨k, hkN, le_trans hh_bd.1 (by exact_mod_cast hk)⟩, le_trans (by exact_mod_cast hNb) hb_bd.2⟩
  rw [Real.dist_eq, ssrwProb_congr N hiff, ssrw_reflection_joint_max_endpoint N (by omega) hble]
  set t : ℝ := ((bInt : ℝ) - 2 * (hNat : ℝ)) / Real.sqrt (N : ℝ)
  have ht_mul : t * Real.sqrt (N : ℝ) = (bInt : ℝ) - 2 * (hNat : ℝ) := div_mul_cancel₀ _ (ne_of_gt hrtN)
  have hsym : ssrwProb N (fun w => 2 * (hNat : ℤ) - bInt ≤ ssrwPos N w) =
      ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ t * Real.sqrt (N : ℝ)) := by
    rw [← ssrwProb_neg]; apply ssrwProb_congr; intro w
    rw [ssrwPos_neg, ht_mul]
    constructor <;> intro h
    · have hR : 2 * (hNat : ℝ) - (bInt : ℝ) ≤ -((ssrwPos N w : ℝ)) := by exact_mod_cast h
      linarith
    · have hR : 2 * (hNat : ℝ) - (bInt : ℝ) ≤ ((-ssrwPos N w : ℤ) : ℝ) := by rw [Int.cast_neg]; linarith
      exact_mod_cast hR
  rw [hsym]
  have hbe := ssrw_berry_esseen hN1 t
  have htdiff : |t - (b - 2 * a)| ≤ 3 / Real.sqrt (N : ℝ) := by
    have hsub : t - (b - 2 * a) =
        (((bInt : ℝ) - b * Real.sqrt (N : ℝ)) - 2 * ((hNat : ℝ) - a * Real.sqrt (N : ℝ))) / Real.sqrt (N : ℝ) := by
      dsimp only [t]; field_simp [ne_of_gt hrtN]; ring
    rw [hsub, abs_div, abs_of_pos hrtN]
    apply div_le_div_of_nonneg_right _ (le_of_lt hrtN)
    exact abs_le.mpr ⟨by linarith [hb_bd.1, hh_bd.2], by linarith [hb_bd.2, hh_bd.1]⟩
  have hlip := le_trans (gaussianCDF_lipschitz_one_rf t (b - 2 * a)) htdiff
  have hlt_ε : 603 / Real.sqrt (N : ℝ) < ε := by
    rw [div_lt_iff₀ hrtN]; have := (div_le_iff₀ hε).mp hrt_err; linarith
  have htri := abs_sub_le (ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ t * Real.sqrt (N : ℝ))) (gaussianCDF t) (gaussianCDF (b - 2 * a))
  have hsum : 600 / Real.sqrt (N : ℝ) + 3 / Real.sqrt (N : ℝ) = 603 / Real.sqrt (N : ℝ) := by ring
  linarith

/-! #### SSRW Within-Block Modulus of Continuity via `ssrw_etemadi_maximal` -/

private theorem ssrwPos_blockHead_lt_rf {m M : ℕ} (w₀ : Fin M → Bool) (w_rest : Fin (m * M) → Bool)
    {t : ℕ} (ht : t ≤ M) :
    ssrwPos t ((ssrwBlockHeadEquiv m M).symm (w₀, w_rest)) = ssrwPos t w₀ := by
  by_cases hM : M = 0
  · subst hM; have ht0 : t = 0 := by omega
    subst ht0; simp [ssrwPos_zero]
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  set w := (ssrwBlockHeadEquiv m M).symm (w₀, w_rest)
  have hmul : (m + 1) * M = M + m * M := by ring
  have hw_lt : ∀ (i : Fin ((m + 1) * M)) (hi : i.val < M), w i = w₀ ⟨i.val, hi⟩ := by
    intro i hi; change ((ssrwSplitEquiv M (m * M)).symm (w₀, w_rest)) ⟨i.val, by have := i.isLt; omega⟩ = w₀ ⟨i.val, hi⟩
    simp [ssrwSplitEquiv, hi]
  unfold ssrwPos
  refine Finset.sum_nbij (fun i => if hi : i.val < M then ⟨i.val, hi⟩ else ⟨0, hMpos⟩) ?_ ?_ ?_ ?_
  · intro i hi
    have hlt : i.val < t := (Finset.mem_filter.mp hi).2
    have hiM : i.val < M := lt_of_lt_of_le hlt ht
    simp only [hiM, ↓reduceDIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
  · intro i₁ h1 i₂ h2 heq
    have h1M : i₁.val < M := lt_of_lt_of_le (Finset.mem_filter.mp h1).2 ht
    have h2M : i₂.val < M := lt_of_lt_of_le (Finset.mem_filter.mp h2).2 ht
    simp only [h1M, h2M, ↓reduceDIte] at heq
    exact Fin.ext (by simpa [Fin.ext_iff] using heq)
  · intro j hj
    have hjM : j.val < M := j.isLt
    have hjlt : j.val < (m + 1) * M := lt_of_lt_of_le hjM (by nlinarith)
    refine ⟨⟨j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, ?_⟩
    simp only [hjM, ↓reduceDIte]
  · intro i hi
    have hiM : i.val < M := lt_of_lt_of_le (Finset.mem_filter.mp hi).2 ht
    simp only [hiM, ↓reduceDIte]; exact congrArg ssrwStep (hw_lt i hiM)

private theorem ssrwPos_blockHead_sub_rf {m M : ℕ} (w₀ : Fin M → Bool) (w_rest : Fin (m * M) → Bool)
    (s : ℕ) :
    ssrwPos (M + s) ((ssrwBlockHeadEquiv m M).symm (w₀, w_rest)) -
      ssrwPos M ((ssrwBlockHeadEquiv m M).symm (w₀, w_rest)) = ssrwPos s w_rest := by
  set w := (ssrwBlockHeadEquiv m M).symm (w₀, w_rest)
  have hmul : (m + 1) * M = M + m * M := by ring
  have hw_ge : ∀ (i : Fin ((m + 1) * M)) (hi : M ≤ i.val), w i = w_rest ⟨i.val - M, by have := i.isLt; omega⟩ := by
    intro i hi
    change ((ssrwSplitEquiv M (m * M)).symm (w₀, w_rest)) ⟨i.val, by have := i.isLt; omega⟩ =
      w_rest ⟨i.val - M, by have := i.isLt; omega⟩
    have hnot : ¬ (i.val < M) := not_lt.mpr hi
    simp [ssrwSplitEquiv, hnot]
  have hpart : (Finset.univ : Finset (Fin ((m + 1) * M))).filter (fun i => i.val < M + s) =
      ((Finset.univ : Finset (Fin ((m + 1) * M))).filter (fun i => i.val < M)) ∪
        ((Finset.univ : Finset (Fin ((m + 1) * M))).filter (fun i => M ≤ i.val ∧ i.val < M + s)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin ((m + 1) * M))).filter (fun i => i.val < M))
      ((Finset.univ : Finset (Fin ((m + 1) * M))).filter (fun i => M ≤ i.val ∧ i.val < M + s)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  unfold ssrwPos
  rw [hpart, Finset.sum_union hdisj, add_sub_cancel_left]
  by_cases hmM : m * M = 0
  · have hleft : ((Finset.univ : Finset (Fin ((m + 1) * M))).filter (fun i => M ≤ i.val ∧ i.val < M + s)) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have := i.isLt; omega
    have hright : ((Finset.univ : Finset (Fin (m * M))).filter (fun i => i.val < s)) = ∅ := by
      ext i; exact absurd i.isLt (by omega)
    rw [hleft, hright, Finset.sum_empty, Finset.sum_empty]
  · have hmMpos : 0 < m * M := Nat.pos_of_ne_zero hmM
    refine Finset.sum_nbij (fun i => if hi : i.val - M < m * M then ⟨i.val - M, hi⟩ else ⟨0, hmMpos⟩) ?_ ?_ ?_ ?_
    · intro i hi
      have hbd := (Finset.mem_filter.mp hi).2
      have hsub : i.val - M < m * M := by have := i.isLt; omega
      simp only [hsub, ↓reduceDIte]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro i₁ h1 i₂ h2 heq
      have h1b := (Finset.mem_filter.mp h1).2; have h2b := (Finset.mem_filter.mp h2).2
      have hs1 : i₁.val - M < m * M := by have := i₁.isLt; omega
      have hs2 : i₂.val - M < m * M := by have := i₂.isLt; omega
      simp only [hs1, hs2, ↓reduceDIte] at heq
      have hval : i₁.val - M = i₂.val - M := by simpa [Fin.ext_iff] using heq
      exact Fin.ext (by omega)
    · intro j hj
      have hjlt : M + j.val < (m + 1) * M := by have := j.isLt; omega
      have hs : (M + j.val) - M < m * M := by have := j.isLt; omega
      refine ⟨⟨M + j.val, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := (Finset.mem_filter.mp hj).2; omega⟩, ?_⟩
      simp only [hs, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
    · intro i hi
      have hbd := (Finset.mem_filter.mp hi).2
      have hs : i.val - M < m * M := by have := i.isLt; omega
      simp only [hs, ↓reduceDIte]; exact congrArg ssrwStep (hw_ge i hbd.1)

private theorem ssrw_block_osc_bound_rf (K : ℕ) {M : ℕ} (hM : 1 ≤ M) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ssrwProb (K * M) (fun w => ∃ r < K, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w : ℝ) - (ssrwPos (r * M) w : ℝ)|) ≤
      (K : ℝ) * (6 * Real.exp (-(Λ ^ 2 / (18 * (M : ℝ))))) := by
  induction K with
  | zero =>
      simp only [Nat.cast_zero, zero_mul]
      have h0 : ssrwProb (0 * M) (fun w => ∃ r < 0, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w : ℝ) - (ssrwPos (r * M) w : ℝ)|) = 0 := by
        unfold ssrwProb; simp
      linarith
  | succ K ih =>
      have hsplit : ssrwProb ((K + 1) * M)
          (fun w => ∃ r < K + 1, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w : ℝ) - (ssrwPos (r * M) w : ℝ)|) ≤
          ssrwProb ((K + 1) * M) (fun w => ∃ t ≤ M, Λ ≤ |(ssrwPos t w : ℝ)|) +
          ssrwProb ((K + 1) * M) (fun w => ∃ r < K, ∃ t ≤ M,
            Λ ≤ |(ssrwPos (M + (r * M + t)) w : ℝ) - (ssrwPos (M + r * M) w : ℝ)|) := by
        refine le_trans (ssrwProb_mono ((K + 1) * M) ?_) (ssrwProb_union_le_rf ((K + 1) * M) _ _)
        intro w ⟨r, hr, t, ht, hge⟩
        cases r with
        | zero =>
            left; refine ⟨t, ht, ?_⟩
            simpa [ssrwPos_zero] using hge
        | succ r' =>
            right; refine ⟨r', by omega, t, ht, ?_⟩
            have h1 : (r' + 1) * M + t = M + (r' * M + t) := by ring
            have h2 : (r' + 1) * M = M + r' * M := by ring
            rwa [h1, h2] at hge
      have hite_eq : ∀ (P Q : Prop) {dP : Decidable P} {dQ : Decidable Q},
          (P ↔ Q) → (@ite ℝ P dP 1 0) = (@ite ℝ Q dQ 1 0) := by
        intro P Q _ _ h; by_cases p : P <;> by_cases q : Q <;> simp_all
      have hfirst : ssrwProb ((K + 1) * M) (fun w => ∃ t ≤ M, Λ ≤ |(ssrwPos t w : ℝ)|) =
          ssrwProb M (fun w₀ => ∃ t ≤ M, Λ ≤ |(ssrwPos t w₀ : ℝ)|) := by
        simp_rw [← ssrwExp_indicator]
        rw [ssrwExp_block_succ K M]
        congr 1; funext w₀
        have hfeq : (fun w_rest : Fin (K * M) → Bool =>
            @ite ℝ (∃ t ≤ M, Λ ≤ |(ssrwPos t ((ssrwBlockHeadEquiv K M).symm (w₀, w_rest)) : ℝ)|)
              (Classical.propDecidable _) 1 0) =
            fun _ => @ite ℝ (∃ t ≤ M, Λ ≤ |(ssrwPos t w₀ : ℝ)|) (Classical.propDecidable _) 1 0 := by
          funext w_rest; exact hite_eq _ _
            ⟨fun ⟨t, ht, hge⟩ => ⟨t, ht, by rwa [ssrwPos_blockHead_lt_rf w₀ w_rest ht] at hge⟩,
             fun ⟨t, ht, hge⟩ => ⟨t, ht, by rwa [ssrwPos_blockHead_lt_rf w₀ w_rest ht]⟩⟩
        rw [hfeq]; unfold ssrwExp
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
      have hsecond : ssrwProb ((K + 1) * M) (fun w => ∃ r < K, ∃ t ≤ M,
          Λ ≤ |(ssrwPos (M + (r * M + t)) w : ℝ) - (ssrwPos (M + r * M) w : ℝ)|) =
          ssrwProb (K * M) (fun w_rest => ∃ r < K, ∃ t ≤ M,
            Λ ≤ |(ssrwPos (r * M + t) w_rest : ℝ) - (ssrwPos (r * M) w_rest : ℝ)|) := by
        simp_rw [← ssrwExp_indicator]
        rw [ssrwExp_block_succ K M]
        have hinner : ∀ w₀ : Fin M → Bool,
            ssrwExp (K * M) (fun w_rest =>
              @ite ℝ (∃ r < K, ∃ t ≤ M,
                Λ ≤ |(ssrwPos (M + (r * M + t)) ((ssrwBlockHeadEquiv K M).symm (w₀, w_rest)) : ℝ) -
                     (ssrwPos (M + r * M) ((ssrwBlockHeadEquiv K M).symm (w₀, w_rest)) : ℝ)|)
                (Classical.propDecidable _) 1 0) =
            ssrwExp (K * M) (fun w_rest =>
              @ite ℝ (∃ r < K, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w_rest : ℝ) - (ssrwPos (r * M) w_rest : ℝ)|)
                (Classical.propDecidable _) 1 0) := by
          intro w₀; congr 1; funext w_rest; apply hite_eq
          have hsub : ∀ r t,
              (ssrwPos (M + (r * M + t)) ((ssrwBlockHeadEquiv K M).symm (w₀, w_rest)) : ℝ) -
                (ssrwPos (M + r * M) ((ssrwBlockHeadEquiv K M).symm (w₀, w_rest)) : ℝ) =
              (ssrwPos (r * M + t) w_rest : ℝ) - (ssrwPos (r * M) w_rest : ℝ) := by
            intro r t
            have h1 := ssrwPos_blockHead_sub_rf w₀ w_rest (r * M + t)
            have h2 := ssrwPos_blockHead_sub_rf w₀ w_rest (r * M)
            have h1R : (ssrwPos (M + (r * M + t)) ((ssrwBlockHeadEquiv K M).symm (w₀, w_rest)) : ℝ) -
                (ssrwPos M ((ssrwBlockHeadEquiv K M).symm (w₀, w_rest)) : ℝ) = (ssrwPos (r * M + t) w_rest : ℝ) := by
              exact_mod_cast h1
            have h2R : (ssrwPos (M + r * M) ((ssrwBlockHeadEquiv K M).symm (w₀, w_rest)) : ℝ) -
                (ssrwPos M ((ssrwBlockHeadEquiv K M).symm (w₀, w_rest)) : ℝ) = (ssrwPos (r * M) w_rest : ℝ) := by
              exact_mod_cast h2
            linarith
          constructor <;> rintro ⟨r, hr, t, ht, hge⟩ <;> exact ⟨r, hr, t, ht, by simpa [hsub r t] using hge⟩
        have hconst : (fun w₀ : Fin M → Bool =>
            ssrwExp (K * M) (fun w_rest =>
              @ite ℝ (∃ r < K, ∃ t ≤ M,
                Λ ≤ |(ssrwPos (M + (r * M + t)) ((ssrwBlockHeadEquiv K M).symm (w₀, w_rest)) : ℝ) -
                     (ssrwPos (M + r * M) ((ssrwBlockHeadEquiv K M).symm (w₀, w_rest)) : ℝ)|)
                (Classical.propDecidable _) 1 0)) =
            fun _ => ssrwExp (K * M) (fun w_rest =>
              @ite ℝ (∃ r < K, ∃ t ≤ M, Λ ≤ |(ssrwPos (r * M + t) w_rest : ℝ) - (ssrwPos (r * M) w_rest : ℝ)|)
                (Classical.propDecidable _) 1 0) := funext hinner
        rw [hconst]; unfold ssrwExp
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
      have h1 := ssrw_etemadi_maximal hM hΛ
      rw [hfirst, hsecond] at hsplit
      push_cast; linarith

/-! #### Core `oddIcc X` Grid-to-SSRW Coupling & Uniform Log-to-Walk Sup Coupling -/

private theorem log_two_pos_rf : 0 < Real.log 2 := Real.log_pos (by norm_num)
private theorem log_four_thirds_pos_rf : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)

/-- Uniform sup-norm coupling between `syrLogProcess` and `syrWalkVal` on `oddIcc X`. -/
private theorem probOddIcc_log_walk_sup_diff_rf {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      probOddIcc X (fun N =>
        ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
          δ < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|) < ε := by
  obtain ⟨K_log, hK_pos, hlog⟩ := probOddIcc_log_orbit_approx 1 le_rfl hc0 hc1
  set ε_c : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hεc_pos : 0 < ε_c := by
    dsimp only [ε_c]; have := (lt_div_iff₀ log_four_thirds_pos_rf).mp hc1; linarith
  set κ : ℝ := Real.sqrt 2 * Real.log 2
  have hκ_pos : 0 < κ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) log_two_pos_rf
  -- Need `K_log / log X < ε` AND `X^(-ε_c/4) / (κ √(log X)) ≤ δ` (in fact `1 / (κ √(log X)) ≤ δ` suffices since `X^(-ε_c/4) ≤ 1`!).
  set L_thr : ℝ := max (max 4 (2 * K_log / ε)) ((2 / (δ * κ)) ^ 2)
  set X₀ : ℕ := ⌈Real.exp L_thr⌉₊ + 2
  refine ⟨X₀, by omega, fun {X} hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL_ge : L_thr ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge))
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hrpow_le1 : (X : ℝ) ^ (-(ε_c / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX_ge1 (by linarith)
  have hinv_le_δ : (X : ℝ) ^ (-(ε_c / 4)) / (κ * Real.sqrt (Real.log (X : ℝ))) ≤ δ := by
    have hsq : (2 / (δ * κ)) ^ 2 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hL_ge
    have hrt : 2 / (δ * κ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
      have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (by positivity)] at this
    have h1 : 1 ≤ δ * (κ * Real.sqrt (Real.log (X : ℝ))) := by
      have h2 := (div_le_iff₀ (show 0 < δ * κ by positivity)).mp hrt
      nlinarith
    rw [div_le_iff₀ (mul_pos hκ_pos (Real.sqrt_pos.mpr hL_pos))]
    linarith
  have hsub : probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
        δ < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|) ≤
      probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
        (X : ℝ) ^ (-(ε_c / 4)) <
          Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
    apply probOddIcc_mono; intro N hN ⟨j, hjm, hgt⟩
    have hodd : Odd N := (Finset.mem_filter.mp hN).2
    refine ⟨j, hjm, ?_⟩
    set Δ : ℝ := Real.log (syracuseIter j N : ℝ) -
      (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
    have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; linarith [log_syracuseIter_ge_linear (k := j) hodd]
    have hdiff_eq : syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N =
        Δ / (κ * Real.sqrt (Real.log (X : ℝ))) := by
      unfold syrLogProcess syrWalkVal
      rw [floor_div_log_mul_log_rf hX2 j]
      have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
      have hrt2 : Real.sqrt (2 * Real.log (X : ℝ)) = Real.sqrt 2 * Real.sqrt (Real.log (X : ℝ)) :=
        Real.sqrt_mul (by norm_num) _
      dsimp only [Δ, κ]; rw [hlog43, hrt2]
      have hne1 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      have hne2 : Real.log 2 ≠ 0 := ne_of_gt log_two_pos_rf
      have hne3 : Real.sqrt (Real.log (X : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL_pos)
      field_simp [hne1, hne2, hne3]; ring
    rw [hdiff_eq, abs_of_nonneg (div_nonneg hΔ_nn (by positivity))] at hgt
    have h1 : (X : ℝ) ^ (-(ε_c / 4)) / (κ * Real.sqrt (Real.log (X : ℝ))) < Δ / (κ * Real.sqrt (Real.log (X : ℝ))) :=
      lt_of_le_of_lt hinv_le_δ hgt
    exact (div_lt_div_iff_of_pos_right (mul_pos hκ_pos (Real.sqrt_pos.mpr hL_pos))).mp h1
  have hbd := hlog hX2 le_rfl
  have hrpow_inv : (Real.log (X : ℝ)) ^ (-(1 : ℝ)) = 1 / Real.log (X : ℝ) := by
    rw [Real.rpow_neg_one, one_div]
  have hlt_ε : K_log * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) < ε := by
    rw [hrpow_inv, mul_one_div, div_lt_iff₀ hL_pos]
    have h1 : 2 * K_log / ε ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge)
    have h2 := (div_le_iff₀ hε).mp h1
    linarith
  have h1 : (-(1 : ℕ) : ℝ) = -(1 : ℝ) := by norm_num
  have hbd' : probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
      (X : ℝ) ^ (-(ε_c / 4)) <
        Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
      K_log * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by simpa only [Nat.cast_one] using hbd
  linarith

/-- **Core Grid-to-SSRW Coupling (`syr_grid_to_ssrw_grid_rf`)**:
Couples ANY `IsCoordInterval K` event on the `K`-grid Syracuse increments `List.replicate K d`
(`d = ⌊(c / K) log X⌋₊`) on `oddIcc X` directly to the variance-matched `2d`-block SSRW grid `ssrwGridProb K d E`,
uniformly over ALL `IsCoordInterval K` events `E`. -/
private theorem syr_grid_to_ssrw_grid_rf {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {K : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let d := ⌊(c / (K : ℝ)) * Real.log (X : ℝ)⌋₊
      1 ≤ d ∧ K * d ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
        ⌊c * Real.log (X : ℝ)⌋₊ - K * d ≤ d ∧
        ∀ {E : List ℝ → Prop}, IsCoordInterval K E →
          |probOddIcc X (fun N => E ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
            ssrwGridProb K d E| < ε := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set ε_c : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hεc_pos : 0 < ε_c := by
    dsimp only [ε_c]; have := (lt_div_iff₀ log_four_thirds_pos_rf).mp hc1; linarith
  have htvBeta_pos : 0 < tvBeta := div_pos (by norm_num) log_two_pos_rf
  set ρ : ℝ := min ((2 / 5 : ℝ) * tvBeta) (c / (4 * (K : ℝ)))
  have hρ_pos : 0 < ρ := lt_min (mul_pos (by norm_num) htvBeta_pos) (by positivity)
  have hρ_le : ρ ≤ (2 / 5 : ℝ) * tvBeta := min_le_left _ _
  have hρ_le_c : ρ ≤ c / (4 * (K : ℝ)) := min_le_right _ _
  obtain ⟨D_1, L_0, C_dyn, hD1_pos, hL0_400, hCdyn_pos, htv⟩ := tv_donsker_increments 1 le_rfl hρ_pos hρ_le
  obtain ⟨C_L, hCL_pos, hlind⟩ := lindeberg_coord_interval_swap
  -- Fixed shell count `K_sh` so `4 / 2^K_sh < ε / 4`!
  set K_sh : ℕ := ⌈Real.log (16 / ε) / Real.log 2⌉₊ + 2
  have h2Ksh_gt : 16 / ε < (2 : ℝ) ^ K_sh := by
    have h1 : Real.log (16 / ε) / Real.log 2 < (K_sh : ℝ) := by
      have hc := Nat.le_ceil (Real.log (16 / ε) / Real.log 2)
      have h2 : (⌈Real.log (16 / ε) / Real.log 2⌉₊ : ℝ) + 1 ≤ (K_sh : ℝ) := by
        exact_mod_cast (show ⌈Real.log (16 / ε) / Real.log 2⌉₊ + 1 ≤ K_sh by omega)
      linarith
    have h2 : Real.log (16 / ε) < (K_sh : ℝ) * Real.log 2 := (div_lt_iff₀ log_two_pos_rf).mp h1
    have h3 := Real.exp_lt_exp.mpr h2
    rw [Real.exp_log (by positivity), ← Real.log_pow, Real.exp_log (by positivity)] at h3
    exact h3
  -- Threshold `L_thr` large enough for: `d ≥ K + 1`, `L_end ≥ L_0`, slack on every shell `k < K_sh`, TV `< ε/4`, Lindeberg `< ε/2`!
  set M_sh : ℝ := ((K_sh : ℝ) + 2) * Real.log 2
  set L_thr : ℝ := max (max (max (max (2 * (K : ℝ) * ((K : ℝ) + 2) / c) (2 * L_0 / ε_c))
    (8 * (K : ℝ) * C_dyn / (ε * ε_c) + 4))
    (max (8 * M_sh / ε_c + 4) ((16 * (K : ℝ) * D_1 / ε_c) ^ 4 + 4)))
    ((2 * (K : ℝ) / c) * ((4 * C_L * (K : ℝ) / ε) ^ 2 + 4))
  set X₀ : ℕ := max (⌈Real.exp L_thr⌉₊ + 2) (4 * 2 ^ K_sh + 4)
  refine ⟨X₀, by omega, fun {X} hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX_ge_sh : 4 * 2 ^ K_sh + 4 ≤ X := le_trans (le_max_right _ _) hX
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L_thr ≤ L := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_left _ _) hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_ge4 : 4 ≤ L := by
    have h1 : 8 * M_sh / ε_c + 4 ≤ L_thr :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hMnn : 0 ≤ M_sh := by dsimp only [M_sh]; positivity
    linarith [show 0 ≤ 8 * M_sh / ε_c by positivity]
  have hL_pos : 0 < L := by linarith
  set d : ℕ := ⌊(c / (K : ℝ)) * L⌋₊
  have hcKL_ge : 2 * ((K : ℝ) + 2) ≤ (c / (K : ℝ)) * L := by
    have h1 : 2 * (K : ℝ) * ((K : ℝ) + 2) / c ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hL_ge
    have h2 := (div_le_iff₀ hc0).mp h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]; nlinarith
  have hd_ge_half : (c / (2 * (K : ℝ))) * L ≤ (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
    have h1 : 2 ≤ (c / (K : ℝ)) * L := by linarith
    have hhalf : (c / (2 * (K : ℝ))) * L = ((c / (K : ℝ)) * L) / 2 := by ring
    linarith
  have hd_geK : K + 1 ≤ d := by
    have h1 : ((K + 1 : ℕ) : ℝ) ≤ (c / (K : ℝ)) * L - 1 := by push_cast; linarith
    have hlt := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
    have h2 : ((K + 1 : ℕ) : ℝ) < (d : ℝ) + 1 := by linarith
    have : K + 1 < d + 1 := by exact_mod_cast h2
    omega
  have hd1 : 1 ≤ d := by omega
  have hKd_le : K * d ≤ ⌊c * L⌋₊ := by
    have h1 : ((K * d : ℕ) : ℝ) ≤ c * L := by
      rw [Nat.cast_mul]
      have h2 := Nat.floor_le (show 0 ≤ (c / (K : ℝ)) * L by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hK_pos)
      have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
      dsimp only [d]; linarith
    exact Nat.le_floor h1
  have htail_le : ⌊c * L⌋₊ - K * d ≤ d := by
    have h1 : c * L - (K : ℝ) < ((K * d : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      have h2 := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
      have h3 := mul_lt_mul_of_pos_left h2 hK_pos
      have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
      linarith
    have hfl : (⌊c * L⌋₊ : ℝ) ≤ c * L := Nat.floor_le (by positivity)
    have hlt : (⌊c * L⌋₊ : ℝ) < ((K * d + K : ℕ) : ℝ) := by push_cast at h1 ⊢; linarith
    have hnat : ⌊c * L⌋₊ < K * d + K := by exact_mod_cast hlt
    omega
  refine ⟨hd1, hKd_le, htail_le, fun {E} hE => ?_⟩
  -- Step 1: Apply `tv_donsker_increments` on every dyadic shell `k < K_sh` with `L_end = (ε_c / 2) * L`!
  set L_end : ℝ := (ε_c / 2) * L
  have hLend_ge_L0 : L_0 ≤ L_end := by
    have h1 : 2 * L_0 / ε_c ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hL_ge
    have h2 := (div_le_iff₀ hεc_pos).mp h1
    dsimp only [L_end]; linarith
  have htv_err_lt : (K : ℝ) * C_dyn * L_end ^ (-(1 : ℝ)) < ε / 4 := by
    have hLend_pos : 0 < L_end := by dsimp only [L_end]; positivity
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hLend_pos]
    have h1 : 8 * (K : ℝ) * C_dyn / (ε * ε_c) + 4 ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hL_ge
    have h2 : 8 * (K : ℝ) * C_dyn / (ε * ε_c) < L := by linarith
    have h3 := (div_lt_iff₀ (mul_pos hε hεc_pos)).mp h2
    dsimp only [L_end]; nlinarith
  have hshells : ∀ k < K_sh,
      |probDyadicOddMod3 (X / 2 ^ k) 0 0
          (fun N => E ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
        syrGridProb K d E| ≤ (K : ℝ) * C_dyn * L_end ^ (-(1 : ℝ)) := by
    intro k hk
    set Xk : ℕ := X / 2 ^ k
    have h2k_le : 2 ^ k ≤ 2 ^ K_sh := Nat.pow_le_pow_right (by decide) (le_of_lt hk)
    have hXk_ge : 4 ≤ Xk := by
      dsimp only [Xk]; rw [Nat.le_div_iff_mul_le (by positivity)]
      calc 4 * 2 ^ k ≤ 4 * 2 ^ K_sh := Nat.mul_le_mul_left 4 h2k_le
        _ ≤ X := by omega
    have hXk_le : (Xk : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (Nat.div_le_self X (2 ^ k))
    have hlogXk_le : Real.log (Xk : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast (show 0 < Xk by omega)) hXk_le
    have hlogXk_ge : L - M_sh ≤ Real.log (Xk : ℝ) := by
      have hX_le : (X : ℝ) ≤ ((Xk : ℝ) + 1) * (2 : ℝ) ^ k := by
        have hnat : X < (Xk + 1) * 2 ^ k := by
          dsimp only [Xk]; rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ X (by positivity)
        exact_mod_cast le_of_lt hnat
      have h1 : (X : ℝ) ≤ 2 * (Xk : ℝ) * (2 : ℝ) ^ K_sh := by
        have hXk1 : (1 : ℝ) ≤ (Xk : ℝ) := by exact_mod_cast (show 1 ≤ Xk by omega)
        have h2p : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K_sh := by exact_mod_cast h2k_le
        have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        nlinarith
      have hlog1 := Real.log_le_log hX_pos h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog1
      dsimp only [M_sh, L]; linarith [log_two_pos_rf]
    have hMsh_le : M_sh ≤ (ε_c / 4) * L := by
      have h1 : 8 * M_sh / ε_c + 4 ≤ L :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hL_ge
      have h2 := (div_le_iff₀ hεc_pos).mp (show 8 * M_sh / ε_c ≤ L by linarith)
      linarith
    have hsqrt_le : (K : ℝ) * D_1 * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤ (ε_c / 4) * L := by
      have hlogXk_pos : 0 < Real.log (Xk : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Xk by omega))
      have hlog_le_2rt : Real.log L ≤ 2 * Real.sqrt L := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
        have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
          calc Real.log L = Real.log (Real.sqrt L ^ 2) := by rw [Real.sq_sqrt (le_of_lt hL_pos)]
            _ = 2 * Real.log (Real.sqrt L) := by rw [Real.log_pow]; norm_num
        linarith
      have hprod_le : Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)) ≤ 2 * L * Real.sqrt L := by
        have hloglog : Real.log (Real.log (Xk : ℝ)) ≤ Real.log L := Real.log_le_log hlogXk_pos hlogXk_le
        have h1 : Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)) ≤ Real.log (Xk : ℝ) * (2 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left (le_trans hloglog hlog_le_2rt) (le_of_lt hlogXk_pos)
        have h2 : Real.log (Xk : ℝ) * (2 * Real.sqrt L) ≤ L * (2 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_right hlogXk_le (by positivity)
        linarith
      have hrt4 : 16 * (K : ℝ) * D_1 / ε_c ≤ Real.sqrt (Real.sqrt L) := by
        have h1 : (16 * (K : ℝ) * D_1 / ε_c) ^ 4 ≤ L := by
          have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hL_ge
          linarith
        have h2 := Real.sqrt_le_sqrt h1
        have hsq1 : Real.sqrt ((16 * (K : ℝ) * D_1 / ε_c) ^ 4) = (16 * (K : ℝ) * D_1 / ε_c) ^ 2 := by
          rw [show (16 * (K : ℝ) * D_1 / ε_c) ^ 4 = ((16 * (K : ℝ) * D_1 / ε_c) ^ 2) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
        rw [hsq1] at h2
        have h3 := Real.sqrt_le_sqrt h2
        rwa [Real.sqrt_sq (by positivity)] at h3
      have hsq_goal : ((K : ℝ) * D_1 * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)))) ^ 2 ≤ ((ε_c / 4) * L) ^ 2 := by
        have hnonneg : 0 ≤ Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)) := by
          have h1 : (1 : ℝ) ≤ Real.log (Xk : ℝ) := by
            have hexp : Real.exp 1 ≤ (Xk : ℝ) := by
              have h4 : (4 : ℝ) ≤ (Xk : ℝ) := by exact_mod_cast hXk_ge
              linarith [Real.exp_one_lt_d9]
            have := Real.log_le_log (Real.exp_pos 1) hexp; rwa [Real.log_exp] at this
          exact mul_nonneg (le_of_lt hlogXk_pos) (Real.log_nonneg h1)
        rw [mul_pow, Real.sq_sqrt hnonneg]
        have h4 : 16 * (K : ℝ) * D_1 ≤ ε_c * Real.sqrt (Real.sqrt L) := by
          have := (div_le_iff₀ hεc_pos).mp hrt4; linarith
        have h4sq : (16 * (K : ℝ) * D_1) ^ 2 ≤ (ε_c * Real.sqrt (Real.sqrt L)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h4 2
        have hrhs : (ε_c * Real.sqrt (Real.sqrt L)) ^ 2 = ε_c ^ 2 * Real.sqrt L := by
          rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg L)]
        rw [hrhs] at h4sq
        have hmul := mul_le_mul_of_nonneg_right h4sq (show 0 ≤ L * Real.sqrt L by positivity)
        have hL2 : Real.sqrt L * (L * Real.sqrt L) = L ^ 2 := by
          calc Real.sqrt L * (L * Real.sqrt L) = L * (Real.sqrt L * Real.sqrt L) := by ring
            _ = L * L := by rw [Real.mul_self_sqrt (le_of_lt hL_pos)]
            _ = L ^ 2 := by ring
        have hstep1 : ((K : ℝ) * D_1) ^ 2 * (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤
            ((K : ℝ) * D_1) ^ 2 * (2 * L * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
        have h256 : (16 * (K : ℝ) * D_1) ^ 2 * (L * Real.sqrt L) =
            256 * (((K : ℝ) * D_1) ^ 2 * (L * Real.sqrt L)) := by ring
        have hεsq : ε_c ^ 2 * Real.sqrt L * (L * Real.sqrt L) = 16 * ((ε_c / 4) * L) ^ 2 := by
          rw [mul_assoc, hL2]; ring
        have hstep2 : 256 * (((K : ℝ) * D_1) ^ 2 * (L * Real.sqrt L)) ≤ 16 * ((ε_c / 4) * L) ^ 2 := by
          rw [← h256, ← hεsq]; exact hmul
        have hstep1' : ((K : ℝ) * D_1) ^ 2 * (2 * L * Real.sqrt L) =
            2 * (((K : ℝ) * D_1) ^ 2 * (L * Real.sqrt L)) := by ring
        have hnn_term : 0 ≤ ((K : ℝ) * D_1) ^ 2 * (L * Real.sqrt L) := by positivity
        linarith only [hstep1, hstep1', hstep2, hnn_term]
      have h1 := Real.sqrt_le_sqrt hsq_goal
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
    have hslack : L_end + ((List.replicate K d).sum : ℝ) * Real.log (4 / 3 : ℝ) +
        ((List.replicate K d).length : ℝ) * D_1 * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤
        Real.log (Xk : ℝ) := by
      simp only [List.sum_replicate, smul_eq_mul, List.length_replicate]
      have hKd_R : ((K * d : ℕ) : ℝ) ≤ c * L := by
        rw [Nat.cast_mul]
        have h2 := Nat.floor_le (show 0 ≤ (c / (K : ℝ)) * L by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hK_pos)
        have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
        dsimp only [d]; linarith only [h3, hrew]
      have hprod : ((K * d : ℕ) : ℝ) * Real.log (4 / 3 : ℝ) ≤ c * L * Real.log (4 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hKd_R (le_of_lt log_four_thirds_pos_rf)
      have hLend_eq : L_end = (ε_c / 2) * L := rfl
      have hεc_eq : ε_c = 1 - c * Real.log (4 / 3 : ℝ) := rfl
      linarith only [hlogXk_ge, hMsh_le, hsqrt_le, hprod, hLend_eq, hεc_eq]
    have hd_cond : ∀ d' ∈ List.replicate K d, d' = 0 ∨ ρ * Real.log (Xk : ℝ) ≤ (d' : ℝ) := by
      intro d' hd'
      rcases List.mem_replicate.mp hd' with ⟨_, rfl⟩
      right
      calc ρ * Real.log (Xk : ℝ) ≤ (c / (4 * (K : ℝ))) * L :=
            mul_le_mul hρ_le_c hlogXk_le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Xk by omega))) (by positivity)
        _ ≤ (c / (2 * (K : ℝ))) * L := by
            have : c / (4 * (K : ℝ)) ≤ c / (2 * (K : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
            exact mul_le_mul_of_nonneg_right this (le_of_lt hL_pos)
        _ ≤ (d : ℝ) := hd_ge_half
    have htv_k := htv hLend_ge_L0 (List.replicate K d) (X := Xk) (m₀ := 0) hslack hd_cond (Nat.zero_le _) 0
      (fun ss => E (ss.map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))))
    simp only [List.length_replicate, Nat.cast_one] at htv_k
    have hmap_eq : syrGridProb K d E = syrProcessLaw (List.replicate K d)
        (fun ss : List ℕ => E (ss.map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) := by
      unfold syrGridProb; congr 1; funext ss; congr 1
      induction ss with
      | nil => rfl
      | cons a as ih =>
          change (2 * (d : ℝ) - (a : ℝ)) :: _ = (2 * (d : ℝ) - (a : ℝ)) :: _
          exact congrArg _ ih
    rw [hmap_eq]; exact htv_k
  -- Step 2: Lift from dyadic shells to `oddIcc X` via `probOddIcc_sub_le_of_dyadic`!
  have hodd_tv := probOddIcc_sub_le_of_dyadic (X := X) (K := K_sh) (by omega)
    (fun N => E ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))))
    (p := syrGridProb K d E) (ε := (K : ℝ) * C_dyn * L_end ^ (-(1 : ℝ)))
    (by unfold syrGridProb; exact syrProcessLaw_nonneg _ _)
    (by unfold syrGridProb; exact syrProcessLaw_le_one _ _)
    (by positivity) hshells
  have hcore_lt : ((oddIcc (X / 2 ^ K_sh)).card : ℝ) / ((oddIcc X).card : ℝ) < ε / 4 := by
    rw [oddIcc_card_eq, oddIcc_card_eq]
    have hnum_le : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_sh + 1 := by
      have h1 : (X / 2 ^ K_sh + 1) / 2 ≤ X / 2 ^ K_sh + 1 := Nat.div_le_self (X / 2 ^ K_sh + 1) 2
      have h2 : ((X / 2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_sh := by
        rw [le_div_iff₀ (by positivity)]
        have : (X / 2 ^ K_sh) * 2 ^ K_sh ≤ X := Nat.div_mul_le_self X (2 ^ K_sh)
        exact_mod_cast this
      have h1R : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ K_sh : ℕ) : ℝ) + 1 := by exact_mod_cast h1
      linarith only [h1R, h2]
    have hden_ge : (X : ℝ) / 2 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
      have hnat : X ≤ 2 * ((X + 1) / 2) := by omega
      have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hden_pos : (0 : ℝ) < (((X + 1) / 2 : ℕ) : ℝ) := by linarith only [hden_ge, hX_pos]
    have h1_le : (1 : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_sh := by
      rw [one_le_div (by positivity)]; exact_mod_cast (show 2 ^ K_sh ≤ X by omega)
    have h2 : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) / (((X + 1) / 2 : ℕ) : ℝ) ≤ 4 / (2 : ℝ) ^ K_sh := by
      rw [div_le_div_iff₀ hden_pos (by positivity)]
      have h3 : (X : ℝ) / (2 : ℝ) ^ K_sh * (2 : ℝ) ^ K_sh = (X : ℝ) := div_mul_cancel₀ _ (by positivity)
      have hnum2 : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ 2 * ((X : ℝ) / (2 : ℝ) ^ K_sh) := by linarith only [hnum_le, h1_le]
      have hmul := mul_le_mul_of_nonneg_right hnum2 (show (0 : ℝ) ≤ (2 : ℝ) ^ K_sh by positivity)
      have h4 : 2 * ((X : ℝ) / (2 : ℝ) ^ K_sh) * (2 : ℝ) ^ K_sh = 2 * (X : ℝ) := by rw [mul_assoc, h3]
      linarith only [hmul, h4, hden_ge]
    have h4lt : 4 / (2 : ℝ) ^ K_sh < ε / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hmul := (div_lt_iff₀ hε).mp h2Ksh_gt
      have hrew : ε * (2 : ℝ) ^ K_sh = (2 : ℝ) ^ K_sh * ε := mul_comm _ _
      linarith only [hmul, hrew]
    linarith only [h2, h4lt]
  -- Step 3: Zero-smoothing Lindeberg swap `|syrGridProb K d E - ssrwGridProb K d E| ≤ C_L * K / √d < ε / 2`!
  have hlind_d := hlind hK hd1 hE
  have hlind_lt : C_L * (K : ℝ) / Real.sqrt (d : ℝ) < ε / 2 := by
    have hd_ge_sq : (4 * C_L * (K : ℝ) / ε) ^ 2 + 4 ≤ (d : ℝ) := by
      have h1 : (2 * (K : ℝ) / c) * ((4 * C_L * (K : ℝ) / ε) ^ 2 + 4) ≤ L := le_trans (le_max_right _ _) hL_ge
      have h2 : (c / (2 * (K : ℝ))) * ((2 * (K : ℝ) / c) * ((4 * C_L * (K : ℝ) / ε) ^ 2 + 4)) =
          (4 * C_L * (K : ℝ) / ε) ^ 2 + 4 := by field_simp [ne_of_gt hc0, ne_of_gt hK_pos]
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / (2 * (K : ℝ)) by positivity)
      linarith only [h2, h3, hd_ge_half]
    have hrt_gt : 4 * C_L * (K : ℝ) / ε < Real.sqrt (d : ℝ) := by
      have h1 : (4 * C_L * (K : ℝ) / ε) ^ 2 < (d : ℝ) := by linarith only [hd_ge_sq]
      have := Real.sqrt_lt_sqrt (by positivity) h1; rwa [Real.sqrt_sq (by positivity)] at this
    have hrtd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd1)
    rw [div_lt_div_iff₀ hrtd_pos (by norm_num)]
    have hmul := (div_lt_iff₀ hε).mp hrt_gt
    have hrew : ε * Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) * ε := mul_comm _ _
    have hnn : 0 < C_L * (K : ℝ) := mul_pos hCL_pos hK_pos
    linarith only [hmul, hrew, hnn]
  have htri := abs_sub_le
    (probOddIcc X (fun N => E ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))))
    (syrGridProb K d E) (ssrwGridProb K d E)
  linarith only [htri, hodd_tv, htv_err_lt, hcore_lt, hlind_d, hlind_lt]

/-! #### Unified Mesh-Refinement Package (`syr_and_ssrw_mesh_package_rf`) -/

private theorem exp_neg_le_two_div_sq_rf {y : ℝ} (hy : 0 < y) :
    Real.exp (-y) ≤ 2 / y ^ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hy) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.mul_one] at hsum
  have hsq : y ^ 2 / 2 ≤ Real.exp y := by linarith
  rw [Real.exp_neg, le_div_iff₀ (by positivity)]
  have hpos : 0 < Real.exp y := Real.exp_pos y
  have h1 := mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (le_of_lt hpos))
  rw [inv_mul_cancel₀ (ne_of_gt hpos)] at h1
  linarith

/-- Unified mesh-refinement package giving a single `K ≥ 1` and `X₀ ≥ 2` where simultaneously:
- `1 ≤ d`, `K * d ≤ m`, `m - K * d ≤ d`, `N_target ≤ K * (2 * d)`,
- `s_N ≤ s_X` and `M_bd * (s_X - s_N) ≤ (δ / 4) * s_N`,
- Syracuse modulus of continuity `< ε`,
- SSRW within-block modulus of continuity `< ε`, and
- uniform `IsCoordInterval K` grid coupling error `< ε`. -/
private theorem syr_and_ssrw_mesh_package_rf {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {δ ε M_bd : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hM : 1 ≤ M_bd) (N_target : ℕ) :
    ∃ K X₀ : ℕ, 1 ≤ K ∧ 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let d := ⌊(c / (K : ℝ)) * Real.log (X : ℝ)⌋₊
      let m := ⌊c * Real.log (X : ℝ)⌋₊
      let N_s := K * (2 * d)
      let s_X := Real.sqrt (2 * c * Real.log (X : ℝ))
      let s_N := Real.sqrt (N_s : ℝ)
      1 ≤ d ∧ K * d ≤ m ∧ m - K * d ≤ d ∧ 1 ≤ N_s ∧ N_target ≤ N_s ∧
      s_N ≤ s_X ∧ M_bd * (s_X - s_N) ≤ (δ / 4) * s_N ∧
      probOddIcc X (fun N =>
        ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) < ε ∧
      ssrwProb N_s (fun w =>
        ∃ r < K, ∃ t ≤ 2 * d,
          (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) < ε ∧
      ∀ {E : List ℝ → Prop}, IsCoordInterval K E →
        |probOddIcc X (fun N => E ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
          ssrwGridProb K d E| < ε := by
  obtain ⟨C_t, hCt_pos, htight⟩ := collatz_donsker_tightness_walk hc0 hc1 1 le_rfl
  set α_syr : ℝ := (δ / 2) ^ 2 / 972
  set α_ssrw : ℝ := (δ / 4) ^ 2 / 18
  have hαsyr_pos : 0 < α_syr := by dsimp only [α_syr]; positivity
  have hαssrw_pos : 0 < α_ssrw := by dsimp only [α_ssrw]; positivity
  set K_min : ℕ := ⌈25 * c * Real.log 2 / (1 - c * Real.log (4 / 3 : ℝ))⌉₊ + 2
  set K : ℕ := max (max K_min (⌈48 / (α_syr ^ 2 * ε)⌉₊ + 2)) (⌈24 / (α_ssrw ^ 2 * ε)⌉₊ + 2)
  have hK_ge_min : K_min ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  obtain ⟨X₁, hX₁_ge2, hgrid⟩ := syr_grid_to_ssrw_grid_rf hc0 hc1 hK1 hε
  -- Choose `X₀ ≥ X₁` so `log X` is large enough for: `8 M_bd / δ ≤ d`, `N_target ≤ 2 K d`,
  -- `(δ/2) √(c log X) / 54 ≥ α_syr K`, and `C_t K / log X < ε / 2`!
  set L_thr : ℝ := max (max (max ((2 * (K : ℝ) / c) * (8 * M_bd / δ + 2))
    ((2 * (K : ℝ) / c) * ((N_target : ℝ) + 2)))
    (((54 * α_syr * (K : ℝ)) / ((δ / 2) * Real.sqrt c)) ^ 2 + 2))
    (4 * C_t * (K : ℝ) / ε + 4)
  set X₀ : ℕ := max X₁ (⌈Real.exp L_thr⌉₊ + 2)
  refine ⟨K, X₀, hK1, by omega, fun {X} hX => ?_⟩
  have hX₁_le : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := by omega
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L_thr ≤ L := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < L := by
    have : 4 * C_t * (K : ℝ) / ε + 4 ≤ L := le_trans (le_max_right _ _) hL_ge
    linarith [show 0 < 4 * C_t * (K : ℝ) / ε by positivity]
  obtain ⟨hd1, hKd_le, htail_le, hgrid_X⟩ := hgrid hX₁_le
  set d := ⌊(c / (K : ℝ)) * L⌋₊
  set m := ⌊c * L⌋₊
  set N_s := K * (2 * d)
  set s_X := Real.sqrt (2 * c * L)
  set s_N := Real.sqrt (N_s : ℝ)
  have hNs1 : 1 ≤ N_s := by dsimp only [N_s]; nlinarith
  have hd_ge_half : (c / (2 * (K : ℝ))) * L ≤ (d : ℝ) := by
    have h1 : (2 * (K : ℝ) / c) * (8 * M_bd / δ + 2) ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hL_ge
    have h2 : 8 * M_bd / δ + 2 ≤ (c / (2 * (K : ℝ))) * L := by
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / (2 * (K : ℝ)) by positivity)
      have hrew : (c / (2 * (K : ℝ))) * ((2 * (K : ℝ) / c) * (8 * M_bd / δ + 2)) = 8 * M_bd / δ + 2 := by
        field_simp [ne_of_gt hc0, ne_of_gt hK_pos]
      linarith
    have hlt := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
    have hhalf : (c / (2 * (K : ℝ))) * L = ((c / (K : ℝ)) * L) / 2 := by ring
    have hge1 : 1 ≤ (c / (2 * (K : ℝ))) * L := by linarith [show 0 < 8 * M_bd / δ by positivity]
    dsimp only [d]; linarith
  have hd_ge_M : 8 * M_bd / δ ≤ (d : ℝ) := by
    have h1 : (2 * (K : ℝ) / c) * (8 * M_bd / δ + 2) ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hL_ge
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / (2 * (K : ℝ)) by positivity)
    have hrew : (c / (2 * (K : ℝ))) * ((2 * (K : ℝ) / c) * (8 * M_bd / δ + 2)) = 8 * M_bd / δ + 2 := by
      field_simp [ne_of_gt hc0, ne_of_gt hK_pos]
    linarith
  have hNs_ge_target : N_target ≤ N_s := by
    have h1 : (2 * (K : ℝ) / c) * ((N_target : ℝ) + 2) ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hL_ge
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c / (2 * (K : ℝ)) by positivity)
    have hrew : (c / (2 * (K : ℝ))) * ((2 * (K : ℝ) / c) * ((N_target : ℝ) + 2)) = (N_target : ℝ) + 2 := by
      field_simp [ne_of_gt hc0, ne_of_gt hK_pos]
    have hd_ge_Nt : (N_target : ℝ) ≤ (d : ℝ) := by linarith
    have hd_nat : N_target ≤ d := by exact_mod_cast hd_ge_Nt
    dsimp only [N_s]; nlinarith
  -- Scale bounds: `s_N ≤ s_X` and `M_bd * (s_X - s_N) ≤ (δ / 4) * s_N`!
  have hNs_le_2cL : (N_s : ℝ) ≤ 2 * c * L := by
    have h1 : ((K * d : ℕ) : ℝ) ≤ c * L := by
      rw [Nat.cast_mul]
      have h2 := Nat.floor_le (show 0 ≤ (c / (K : ℝ)) * L by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hK_pos)
      have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
      dsimp only [d]; linarith
    have hcast : (N_s : ℝ) = 2 * ((K * d : ℕ) : ℝ) := by dsimp only [N_s]; push_cast; ring
    linarith
  have hsN_le_sX : s_N ≤ s_X := Real.sqrt_le_sqrt hNs_le_2cL
  have hscale_diff : M_bd * (s_X - s_N) ≤ (δ / 4) * s_N := by
    have h2cL_sub : 2 * c * L - (N_s : ℝ) ≤ 2 * (K : ℝ) := by
      have h2 := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
      have h3 := mul_lt_mul_of_pos_left h2 hK_pos
      have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
      have hcast : (N_s : ℝ) = 2 * ((K : ℝ) * (d : ℝ)) := by dsimp only [N_s]; push_cast; ring
      dsimp only [d] at *; linarith
    have hsN_pos : 0 < s_N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNs1)
    have hsX_pos : 0 < s_X := Real.sqrt_pos.mpr (by positivity)
    have hdiff_sq : (s_X - s_N) * (s_X + s_N) = 2 * c * L - (N_s : ℝ) := by
      calc (s_X - s_N) * (s_X + s_N) = s_X ^ 2 - s_N ^ 2 := by ring
        _ = 2 * c * L - (N_s : ℝ) := by rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hdiff_le : s_X - s_N ≤ 2 * (K : ℝ) / s_N := by
      rw [le_div_iff₀ hsN_pos]
      have h1 : (s_X - s_N) * s_N ≤ (s_X - s_N) * (s_X + s_N) :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hsN_le_sX)
      linarith
    have hMd : 8 * M_bd ≤ δ * (d : ℝ) := by
      have := (div_le_iff₀ hδ).mp hd_ge_M; linarith
    have hNs_eq : s_N * s_N = 2 * (K : ℝ) * (d : ℝ) := by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]; dsimp only [N_s]; push_cast; ring
    have hgoal_mul : M_bd * (2 * (K : ℝ) / s_N) ≤ (δ / 4) * s_N := by
      rw [mul_div_assoc', div_le_iff₀ hsN_pos]
      have h1 : (δ / 4) * s_N * s_N = (δ / 4) * (2 * (K : ℝ) * (d : ℝ)) := by rw [mul_assoc, hNs_eq]
      nlinarith
    have hM_nn : 0 ≤ M_bd := by linarith
    exact le_trans (mul_le_mul_of_nonneg_left hdiff_le hM_nn) hgoal_mul
  -- Syracuse modulus of continuity `< ε`!
  have hsyr_osc : probOddIcc X (fun N =>
      ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
        (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                          (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) < ε := by
    set η : ℝ := (δ / 2) * Real.sqrt c
    have hη_pos : 0 < η := mul_pos (by positivity) (Real.sqrt_pos.mpr hc0)
    have ht := htight hX2 hK_ge_min hη_pos
    have hrt2L_pos : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
    have hη_mul : η * Real.sqrt (2 * L) = (δ / 2) * s_X := by
      dsimp only [η, s_X]; rw [mul_assoc, ← Real.sqrt_mul (le_of_lt hc0)]; congr 2; ring
    have hcongr : probOddIcc X (fun N =>
        ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) =
        probOddIcc X (fun N =>
          ∃ i j : ℕ, i ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧ j ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
            Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * Real.log (X : ℝ)⌋₊ ∧
            η ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ)) -
                 (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ))|) := by
      apply probOddIcc_congr; intro N _
      refine exists_congr fun i => exists_congr fun j =>
        and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
      rw [← sub_div, abs_div, abs_of_pos hrt2L_pos, le_div_iff₀ hrt2L_pos, hη_mul]
    rw [hcongr]
    have hmin_eq : min (η ^ 2 * (K : ℝ) / (972 * c)) (η * Real.sqrt L / 54) = α_syr * (K : ℝ) := by
      have hleft : η ^ 2 * (K : ℝ) / (972 * c) = α_syr * (K : ℝ) := by
        dsimp only [η, α_syr]; rw [mul_pow, Real.sq_sqrt (le_of_lt hc0)]; field_simp [ne_of_gt hc0]
      rw [hleft, min_eq_left_iff]
      have h1 : ((54 * α_syr * (K : ℝ)) / ((δ / 2) * Real.sqrt c)) ^ 2 ≤ L := by
        have := le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hL_ge; linarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by positivity)] at h2
      have h3 := (div_le_iff₀ (show 0 < (δ / 2) * Real.sqrt c by positivity)).mp h2
      dsimp only [η]; linarith
    have hexp_lt : 12 * (K : ℝ) * Real.exp (-(α_syr * (K : ℝ))) < ε / 2 := by
      have h1 := exp_neg_le_two_div_sq_rf (mul_pos hαsyr_pos hK_pos)
      have h2 : 12 * (K : ℝ) * (2 / (α_syr * (K : ℝ)) ^ 2) = 24 / (α_syr ^ 2 * (K : ℝ)) := by
        field_simp [ne_of_gt hαsyr_pos, ne_of_gt hK_pos]; ring
      have hK_gt : 48 / (α_syr ^ 2 * ε) < (K : ℝ) := by
        have hle : ⌈48 / (α_syr ^ 2 * ε)⌉₊ + 2 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
        have hc := Nat.le_ceil (48 / (α_syr ^ 2 * ε))
        have hR : (⌈48 / (α_syr ^ 2 * ε)⌉₊ : ℝ) + 2 ≤ (K : ℝ) := by exact_mod_cast hle
        linarith
      have h3 : 24 / (α_syr ^ 2 * (K : ℝ)) < ε / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hmul := (div_lt_iff₀ (show 0 < α_syr ^ 2 * ε by positivity)).mp hK_gt
        have hrew : ε * (α_syr ^ 2 * (K : ℝ)) = (K : ℝ) * (α_syr ^ 2 * ε) := by ring
        linarith only [hmul, hrew]
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * (K : ℝ) by positivity)
      linarith only [h4, h2, h3]
    have hpoly_lt : C_t * (K : ℝ) * L ^ (-(1 : ℝ)) < ε / 2 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_div_iff₀ hL_pos (by norm_num)]
      have h1 : 4 * C_t * (K : ℝ) / ε + 4 ≤ L := le_trans (le_max_right _ _) hL_ge
      have h2 : 4 * C_t * (K : ℝ) / ε < L := by linarith only [h1]
      have h3 := (div_lt_iff₀ hε).mp h2
      have hrew : ε * L = L * ε := mul_comm ε L
      have hnn : 0 < C_t * (K : ℝ) := mul_pos hCt_pos hK_pos
      linarith only [h3, hrew, hnn]
    rw [hmin_eq] at ht
    have ht' : probOddIcc X (fun N =>
        ∃ i j : ℕ, i ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧ j ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
          Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * Real.log (X : ℝ)⌋₊ ∧
          η ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ)) -
               (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ))|) ≤
        12 * (K : ℝ) * Real.exp (-(α_syr * (K : ℝ))) + C_t * (K : ℝ) * L ^ (-(1 : ℝ)) := by
      simpa only [Nat.cast_one] using ht
    linarith only [ht', hexp_lt, hpoly_lt]
  -- SSRW within-block modulus of continuity `< ε`!
  have hssrw_osc : ssrwProb N_s (fun w =>
      ∃ r < K, ∃ t ≤ 2 * d,
        (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) < ε := by
    have hbd := ssrw_block_osc_bound_rf K (M := 2 * d) (by omega) (show 0 ≤ (δ / 4) * s_N by positivity)
    have hratio : ((δ / 4) * s_N) ^ 2 / (18 * ((2 * d : ℕ) : ℝ)) = α_ssrw * (K : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      dsimp only [N_s, α_ssrw]
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hd_ne]
    rw [hratio] at hbd
    have h1 := exp_neg_le_two_div_sq_rf (mul_pos hαssrw_pos hK_pos)
    have h2 : (K : ℝ) * (6 * (2 / (α_ssrw * (K : ℝ)) ^ 2)) = 12 / (α_ssrw ^ 2 * (K : ℝ)) := by
      field_simp [ne_of_gt hαssrw_pos, ne_of_gt hK_pos]; ring
    have hK_gt : 24 / (α_ssrw ^ 2 * ε) < (K : ℝ) := by
      have hle : ⌈24 / (α_ssrw ^ 2 * ε)⌉₊ + 2 ≤ K := le_max_right _ _
      have hc := Nat.le_ceil (24 / (α_ssrw ^ 2 * ε))
      have hR : (⌈24 / (α_ssrw ^ 2 * ε)⌉₊ : ℝ) + 2 ≤ (K : ℝ) := by exact_mod_cast hle
      linarith only [hc, hR]
    have h3 : 12 / (α_ssrw ^ 2 * (K : ℝ)) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul := (div_lt_iff₀ (show 0 < α_ssrw ^ 2 * ε by positivity)).mp hK_gt
      have hrew : ε * (α_ssrw ^ 2 * (K : ℝ)) = (K : ℝ) * (α_ssrw ^ 2 * ε) := by ring
      linarith only [hmul, hrew]
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 6)) (le_of_lt hK_pos)
    linarith only [hbd, h4, h2, h3]
  exact ⟨hd1, hKd_le, htail_le, hNs1, hNs_ge_target, hsN_le_sX, hscale_diff, hsyr_osc, hssrw_osc, hgrid_X⟩

/-! #### Syracuse Valuation-Walk Extremal CLTs (`syrWalkVal`) -/

private theorem syracuse_walk_running_max_clt_rf {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrWalkVal X j N ≤ z * Real.sqrt c))
      Filter.atTop (nhds (2 * gaussianCDF z - 1)) := by
  have hpos_case : ∀ {u : ℝ}, 0 < u →
      Filter.Tendsto
        (fun X : ℕ => probOddIcc X (fun N =>
          ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrWalkVal X j N ≤ u * Real.sqrt c))
        Filter.atTop (nhds (2 * gaussianCDF u - 1)) := by
    intro u hu
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (u / 4) (ε / 32)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_u : δ ≤ u / 4 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 32 := min_le_right _ _
    have hu_lo : 0 < u - 2 * δ := by linarith
    have hu_hi : 0 < u + 2 * δ := by linarith
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (ssrw_max_lt_tendsto_rf hu_lo)) (ε / 8) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (ssrw_max_lt_tendsto_rf hu_hi)) (ε / 8) (by positivity)
    obtain ⟨K, X₀, hK1, hX₀2, hpkg⟩ :=
      syr_and_ssrw_mesh_package_rf hc0 hc1 hδ_pos (show 0 < ε / 8 by positivity) (show 1 ≤ u + 2 by linarith) (max N₁ N₂)
    refine ⟨X₀, fun X hX => ?_⟩
    obtain ⟨hd1, hKd_le, htail_le, hNs1, hNs_ge, hsN_le_sX, hscale, hsyr_osc, hssrw_osc, hgrid⟩ := hpkg hX
    set L : ℝ := Real.log (X : ℝ)
    set d : ℕ := ⌊(c / (K : ℝ)) * L⌋₊
    set m : ℕ := ⌊c * L⌋₊
    set N_s : ℕ := K * (2 * d)
    set s_X : ℝ := Real.sqrt (2 * c * L)
    set s_N : ℝ := Real.sqrt (N_s : ℝ)
    have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hrt2L : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
    have hsN_pos : 0 < s_N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNs1)
    have hsX_eq : u * Real.sqrt c * Real.sqrt (2 * L) = u * s_X := by
      dsimp only [s_X]; rw [mul_assoc, ← Real.sqrt_mul (le_of_lt hc0)]; congr 2; ring
    have hev_eq : probOddIcc X (fun N => ∀ j ≤ m, syrWalkVal X j N ≤ u * Real.sqrt c) =
        probOddIcc X (fun N => ∀ j ≤ m, 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ≤ u * s_X) := by
      apply probOddIcc_congr; intro N _
      refine forall₂_congr fun j _ => ?_
      unfold syrWalkVal; rw [div_le_iff₀ hrt2L, hsX_eq]
    rw [Real.dist_eq, hev_eq]
    -- Upper bound!
    have hup : probOddIcc X (fun N => ∀ j ≤ m, 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ≤ u * s_X) <
        (2 * gaussianCDF u - 1) + ε := by
      have h1 : probOddIcc X (fun N => ∀ j ≤ m, 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ≤ u * s_X) ≤
          probOddIcc X (fun N => ∀ r ∈ Finset.Icc 1 K,
            (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum ≤ u * s_X) := by
        apply probOddIcc_mono; intro N _ hN r hr
        have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
        rw [syracuseIncrements_replicate_take_sum_rf K d r N hrK]
        exact hN (r * d) (le_trans (Nat.mul_le_mul_right d hrK) hKd_le)
      have h2 := (abs_lt.mp (hgrid (isCoordInterval_running_max K (u * s_X)))).2
      have h3 : ssrwGridProb K d (fun xs => ∀ r ∈ Finset.Icc 1 K, (xs.take r).sum ≤ u * s_X) ≤
          ssrwProb N_s (fun w => ∀ k ≤ N_s, (ssrwPos k w : ℝ) < (u + 2 * δ) * s_N) +
            ssrwProb N_s (fun w => ∃ r < K, ∃ t ≤ 2 * d,
              (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) := by
        refine le_trans (ssrwProb_mono N_s ?_) (ssrwProb_union_le_rf N_s _ _)
        intro w hw
        by_cases hosc : ∃ r < K, ∃ t ≤ 2 * d,
            (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
        · exact Or.inr hosc
        · left; push Not at hosc; intro k hk
          have hu_sX : u * s_X ≤ (u + δ / 4) * s_N := by
            have : u * (s_X - s_N) ≤ (u + 2) * (s_X - s_N) :=
              mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hsN_le_sX)
            linarith
          by_cases hk0 : k < 2 * d
          · have h0 := hosc 0 (by omega) k (le_of_lt hk0)
            simp only [zero_mul, zero_add, ssrwPos_zero, Int.cast_zero, sub_zero] at h0
            have hlt : (ssrwPos k w : ℝ) < (δ / 4) * s_N := lt_of_le_of_lt (le_abs_self _) h0
            nlinarith
          · by_cases hkN : k = N_s
            · subst hkN
              have hKmem : K ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩
              have hKw := hw K hKmem
              rw [ssrwBlocks_take_sum w le_rfl] at hKw
              nlinarith
            · set r : ℕ := k / (2 * d)
              have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hk0) (by omega)
              have hrK : r < K := Nat.div_lt_of_lt_mul (by dsimp only [N_s] at hk hkN; rw [mul_comm]; omega)
              set t : ℕ := k % (2 * d)
              have ht_le : t ≤ 2 * d := le_of_lt (Nat.mod_lt k (by omega))
              have hkt : r * (2 * d) + t = k := by
                have := Nat.div_add_mod k (2 * d); dsimp only [r, t]; linarith
              have hosc_r := hosc r hrK t ht_le
              rw [hkt] at hosc_r
              have hrw := hw r (Finset.mem_Icc.mpr ⟨hr1, le_of_lt hrK⟩)
              rw [ssrwBlocks_take_sum w (le_of_lt hrK)] at hrw
              have hdiff := (abs_lt.mp hosc_r).2
              nlinarith only [hu_sX, hrw, hdiff, hδ_pos, hsN_pos]
      have h4 := (abs_lt.mp (by have hd := hN₂ N_s (le_trans (le_max_right _ _) hNs_ge); rwa [Real.dist_eq] at hd)).2
      have hlip := gaussianCDF_lipschitz_one_rf (u + 2 * δ) u
      rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith))), abs_of_nonneg (by linarith : 0 ≤ (u + 2 * δ) - u)] at hlip
      linarith only [h1, h2, h3, h4, hssrw_osc, hlip, hδ_ε, hε]
    -- Lower bound!
    have hlo : (2 * gaussianCDF u - 1) - ε <
        probOddIcc X (fun N => ∀ j ≤ m, 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ≤ u * s_X) := by
      have h1 : ssrwProb N_s (fun w => ∀ k ≤ N_s, (ssrwPos k w : ℝ) < (u - 2 * δ) * s_N) ≤
          ssrwGridProb K d (fun xs => ∀ r ∈ Finset.Icc 1 K, (xs.take r).sum ≤ (u - δ) * s_X) := by
        apply ssrwProb_mono; intro w hw r hr
        have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
        rw [ssrwBlocks_take_sum w hrK]
        have hlt := hw (r * (2 * d)) (Nat.mul_le_mul_right (2 * d) hrK)
        have hle : (u - 2 * δ) * s_N ≤ (u - δ) * s_X := by
          have : (u - 2 * δ) * s_N ≤ (u - 2 * δ) * s_X := mul_le_mul_of_nonneg_left hsN_le_sX (le_of_lt hu_lo)
          nlinarith [show 0 < s_X by positivity]
        linarith
      have h2 := (abs_lt.mp (hgrid (isCoordInterval_running_max K ((u - δ) * s_X)))).1
      have h3 : probOddIcc X (fun N => ∀ r ∈ Finset.Icc 1 K,
            (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum ≤ (u - δ) * s_X) ≤
          probOddIcc X (fun N => ∀ j ≤ m, 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) ≤ u * s_X) +
            probOddIcc X (fun N => ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
              (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                                (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) := by
        refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
        intro N _ hN
        by_cases hosc : ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
            (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                              (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|
        · exact Or.inr hosc
        · left; push Not at hosc; intro j hjm
          by_cases hj0 : j < d
          · have h0 := hosc j 0 hjm (Nat.zero_le m) (by omega)
            simp only [Nat.cast_zero, mul_zero, syracuseVals, List.sum_nil, sub_zero] at h0
            have hlt : 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ) < (δ / 2) * s_X :=
              lt_of_le_of_lt (le_abs_self _) h0
            nlinarith [show 0 < s_X by positivity]
          · by_cases hjK : j ≤ K * d
            · set r : ℕ := j / d
              have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hj0) (by omega)
              have hrK : r ≤ K := Nat.div_le_of_le_mul (by rwa [mul_comm])
              have hgrid_r := hN r (Finset.mem_Icc.mpr ⟨hr1, hrK⟩)
              rw [syracuseIncrements_replicate_take_sum_rf K d r N hrK] at hgrid_r
              have hdist : Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d := by
                have h1 : r * d ≤ j := by dsimp only [r]; rw [mul_comm]; exact Nat.mul_div_le j d
                have h2 : j < (r + 1) * d := by dsimp only [r]; rw [mul_comm]; exact Nat.lt_mul_div_succ j (by omega)
                have h3 : (r + 1) * d = r * d + d := by ring
                omega
              have hosc_r := hosc j (r * d) hjm (le_trans (Nat.mul_le_mul_right d hrK) hKd_le) hdist
              have hdiff := (abs_lt.mp hosc_r).2
              nlinarith [show 0 < s_X by positivity]
            · have hgrid_K := hN K (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)
              rw [syracuseIncrements_replicate_take_sum_rf K d K N le_rfl] at hgrid_K
              have hdist : Int.natAbs ((j : ℤ) - ((K * d : ℕ) : ℤ)) ≤ d := by omega
              have hosc_K := hosc j (K * d) hjm hKd_le hdist
              have hdiff := (abs_lt.mp hosc_K).2
              nlinarith [show 0 < s_X by positivity]
      have h4 := (abs_lt.mp (by have hd := hN₁ N_s (le_trans (le_max_left _ _) hNs_ge); rwa [Real.dist_eq] at hd)).1
      have hlip := gaussianCDF_lipschitz_one_rf u (u - 2 * δ)
      rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith))), abs_of_nonneg (by linarith : 0 ≤ u - (u - 2 * δ))] at hlip
      linarith only [h1, h2, h3, h4, hsyr_osc, hlip, hδ_ε, hε]
    exact abs_lt.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [gaussianCDF_zero, show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, Metric.tendsto_atTop]
    intro ε hε
    set u : ℝ := ε / 4
    have hu : 0 < u := by positivity
    obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hpos_case hu)) (ε / 4) (by positivity)
    refine ⟨X₀, fun X hX => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOddIcc_nonneg X _)]
    have hmono : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrWalkVal X j N ≤ 0 * Real.sqrt c) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrWalkVal X j N ≤ u * Real.sqrt c) :=
      probOddIcc_mono X fun N _ hN j hj => le_trans (hN j hj) (by rw [zero_mul]; positivity)
    have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
    have hlip := gaussianCDF_lipschitz_one_rf u 0
    rw [gaussianCDF_zero, abs_of_nonneg (by linarith [gaussianCDF_mono (le_of_lt hu), gaussianCDF_zero]),
      sub_zero, abs_of_pos hu] at hlip
    dsimp only [u] at hlip; linarith
  · exact hpos_case hz_pos

private theorem syracuse_walk_running_min_clt_rf {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, -(z * Real.sqrt c) ≤ syrWalkVal X j N))
      Filter.atTop (nhds (2 * gaussianCDF z - 1)) := by
  have hpos_case : ∀ {u : ℝ}, 0 < u →
      Filter.Tendsto
        (fun X : ℕ => probOddIcc X (fun N =>
          ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, -(u * Real.sqrt c) ≤ syrWalkVal X j N))
        Filter.atTop (nhds (2 * gaussianCDF u - 1)) := by
    intro u hu
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (u / 4) (ε / 32)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_u : δ ≤ u / 4 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 32 := min_le_right _ _
    have hu_lo : 0 < u - 2 * δ := by linarith
    have hu_hi : 0 < u + 2 * δ := by linarith
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (ssrw_min_gt_tendsto_rf hu_lo)) (ε / 8) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (ssrw_min_gt_tendsto_rf hu_hi)) (ε / 8) (by positivity)
    obtain ⟨K, X₀, hK1, hX₀2, hpkg⟩ :=
      syr_and_ssrw_mesh_package_rf hc0 hc1 hδ_pos (show 0 < ε / 8 by positivity) (show 1 ≤ u + 2 by linarith) (max N₁ N₂)
    refine ⟨X₀, fun X hX => ?_⟩
    obtain ⟨hd1, hKd_le, htail_le, hNs1, hNs_ge, hsN_le_sX, hscale, hsyr_osc, hssrw_osc, hgrid⟩ := hpkg hX
    set L : ℝ := Real.log (X : ℝ)
    set d : ℕ := ⌊(c / (K : ℝ)) * L⌋₊
    set m : ℕ := ⌊c * L⌋₊
    set N_s : ℕ := K * (2 * d)
    set s_X : ℝ := Real.sqrt (2 * c * L)
    set s_N : ℝ := Real.sqrt (N_s : ℝ)
    have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hrt2L : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
    have hsN_pos : 0 < s_N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNs1)
    have hsX_eq : -(u * Real.sqrt c) * Real.sqrt (2 * L) = -(u * s_X) := by
      dsimp only [s_X]; rw [neg_mul, mul_assoc, ← Real.sqrt_mul (le_of_lt hc0)]; congr 3; ring
    have hev_eq : probOddIcc X (fun N => ∀ j ≤ m, -(u * Real.sqrt c) ≤ syrWalkVal X j N) =
        probOddIcc X (fun N => ∀ j ≤ m, -(u * s_X) ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) := by
      apply probOddIcc_congr; intro N _
      refine forall₂_congr fun j _ => ?_
      unfold syrWalkVal; rw [le_div_iff₀ hrt2L, hsX_eq]
    rw [Real.dist_eq, hev_eq]
    -- Upper bound!
    have hup : probOddIcc X (fun N => ∀ j ≤ m, -(u * s_X) ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) <
        (2 * gaussianCDF u - 1) + ε := by
      have h1 : probOddIcc X (fun N => ∀ j ≤ m, -(u * s_X) ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ≤
          probOddIcc X (fun N => ∀ r ∈ Finset.Icc 1 K,
            -(u * s_X) ≤ (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum) := by
        apply probOddIcc_mono; intro N _ hN r hr
        have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
        rw [syracuseIncrements_replicate_take_sum_rf K d r N hrK]
        exact hN (r * d) (le_trans (Nat.mul_le_mul_right d hrK) hKd_le)
      have h2 := (abs_lt.mp (hgrid (isCoordInterval_running_min K (u * s_X)))).2
      have h3 : ssrwGridProb K d (fun xs => ∀ r ∈ Finset.Icc 1 K, -(u * s_X) ≤ (xs.take r).sum) ≤
          ssrwProb N_s (fun w => ∀ k ≤ N_s, -((u + 2 * δ) * s_N) < (ssrwPos k w : ℝ)) +
            ssrwProb N_s (fun w => ∃ r < K, ∃ t ≤ 2 * d,
              (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) := by
        refine le_trans (ssrwProb_mono N_s ?_) (ssrwProb_union_le_rf N_s _ _)
        intro w hw
        by_cases hosc : ∃ r < K, ∃ t ≤ 2 * d,
            (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
        · exact Or.inr hosc
        · left; push Not at hosc; intro k hk
          have hu_sX : u * s_X ≤ (u + δ / 4) * s_N := by
            have : u * (s_X - s_N) ≤ (u + 2) * (s_X - s_N) :=
              mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hsN_le_sX)
            linarith
          by_cases hk0 : k < 2 * d
          · have h0 := hosc 0 (by omega) k (le_of_lt hk0)
            simp only [zero_mul, zero_add, ssrwPos_zero, Int.cast_zero, sub_zero] at h0
            have hlt := (abs_lt.mp h0).1
            nlinarith
          · by_cases hkN : k = N_s
            · subst hkN
              have hKw := hw K (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)
              rw [ssrwBlocks_take_sum w le_rfl] at hKw
              nlinarith
            · set r : ℕ := k / (2 * d)
              have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hk0) (by omega)
              have hrK : r < K := Nat.div_lt_of_lt_mul (by dsimp only [N_s] at hk hkN; rw [mul_comm]; omega)
              set t : ℕ := k % (2 * d)
              have ht_le : t ≤ 2 * d := le_of_lt (Nat.mod_lt k (by omega))
              have hkt : r * (2 * d) + t = k := by
                have := Nat.div_add_mod k (2 * d); dsimp only [r, t]; linarith
              have hosc_r := hosc r hrK t ht_le
              rw [hkt] at hosc_r
              have hrw := hw r (Finset.mem_Icc.mpr ⟨hr1, le_of_lt hrK⟩)
              rw [ssrwBlocks_take_sum w (le_of_lt hrK)] at hrw
              have hdiff := (abs_lt.mp hosc_r).1
              nlinarith only [hu_sX, hrw, hdiff, hδ_pos, hsN_pos]
      have h4 := (abs_lt.mp (by have hd := hN₂ N_s (le_trans (le_max_right _ _) hNs_ge); rwa [Real.dist_eq] at hd)).2
      have hlip := gaussianCDF_lipschitz_one_rf (u + 2 * δ) u
      rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith))), abs_of_nonneg (by linarith : 0 ≤ (u + 2 * δ) - u)] at hlip
      linarith only [h1, h2, h3, h4, hssrw_osc, hlip, hδ_ε, hε]
    -- Lower bound!
    have hlo : (2 * gaussianCDF u - 1) - ε <
        probOddIcc X (fun N => ∀ j ≤ m, -(u * s_X) ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) := by
      have h1 : ssrwProb N_s (fun w => ∀ k ≤ N_s, -((u - 2 * δ) * s_N) < (ssrwPos k w : ℝ)) ≤
          ssrwGridProb K d (fun xs => ∀ r ∈ Finset.Icc 1 K, -((u - δ) * s_X) ≤ (xs.take r).sum) := by
        apply ssrwProb_mono; intro w hw r hr
        have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
        rw [ssrwBlocks_take_sum w hrK]
        have hlt := hw (r * (2 * d)) (Nat.mul_le_mul_right (2 * d) hrK)
        have hle : (u - 2 * δ) * s_N ≤ (u - δ) * s_X := by
          have : (u - 2 * δ) * s_N ≤ (u - 2 * δ) * s_X := mul_le_mul_of_nonneg_left hsN_le_sX (le_of_lt hu_lo)
          nlinarith [show 0 < s_X by positivity]
        linarith
      have h2 := (abs_lt.mp (hgrid (isCoordInterval_running_min K ((u - δ) * s_X)))).1
      have h3 : probOddIcc X (fun N => ∀ r ∈ Finset.Icc 1 K,
            -((u - δ) * s_X) ≤ (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum) ≤
          probOddIcc X (fun N => ∀ j ≤ m, -(u * s_X) ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) +
            probOddIcc X (fun N => ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
              (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                                (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) := by
        refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
        intro N _ hN
        by_cases hosc : ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
            (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                              (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|
        · exact Or.inr hosc
        · left; push Not at hosc; intro j hjm
          by_cases hj0 : j < d
          · have h0 := hosc j 0 hjm (Nat.zero_le m) (by omega)
            simp only [Nat.cast_zero, mul_zero, syracuseVals, List.sum_nil, sub_zero] at h0
            have hlt := (abs_lt.mp h0).1
            nlinarith [show 0 < s_X by positivity]
          · by_cases hjK : j ≤ K * d
            · set r : ℕ := j / d
              have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hj0) (by omega)
              have hrK : r ≤ K := Nat.div_le_of_le_mul (by rwa [mul_comm])
              have hgrid_r := hN r (Finset.mem_Icc.mpr ⟨hr1, hrK⟩)
              rw [syracuseIncrements_replicate_take_sum_rf K d r N hrK] at hgrid_r
              have hdist : Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d := by
                have h1 : r * d ≤ j := by dsimp only [r]; rw [mul_comm]; exact Nat.mul_div_le j d
                have h2 : j < (r + 1) * d := by dsimp only [r]; rw [mul_comm]; exact Nat.lt_mul_div_succ j (by omega)
                have h3 : (r + 1) * d = r * d + d := by ring
                omega
              have hosc_r := hosc j (r * d) hjm (le_trans (Nat.mul_le_mul_right d hrK) hKd_le) hdist
              have hdiff := (abs_lt.mp hosc_r).1
              nlinarith [show 0 < s_X by positivity]
            · have hgrid_K := hN K (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)
              rw [syracuseIncrements_replicate_take_sum_rf K d K N le_rfl] at hgrid_K
              have hdist : Int.natAbs ((j : ℤ) - ((K * d : ℕ) : ℤ)) ≤ d := by omega
              have hosc_K := hosc j (K * d) hjm hKd_le hdist
              have hdiff := (abs_lt.mp hosc_K).1
              nlinarith [show 0 < s_X by positivity]
      have h4 := (abs_lt.mp (by have hd := hN₁ N_s (le_trans (le_max_left _ _) hNs_ge); rwa [Real.dist_eq] at hd)).1
      have hlip := gaussianCDF_lipschitz_one_rf u (u - 2 * δ)
      rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith))), abs_of_nonneg (by linarith : 0 ≤ u - (u - 2 * δ))] at hlip
      linarith only [h1, h2, h3, h4, hsyr_osc, hlip, hδ_ε, hε]
    exact abs_lt.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [gaussianCDF_zero, show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, Metric.tendsto_atTop]
    intro ε hε
    set u : ℝ := ε / 4
    have hu : 0 < u := by positivity
    obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hpos_case hu)) (ε / 4) (by positivity)
    refine ⟨X₀, fun X hX => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOddIcc_nonneg X _)]
    have hmono : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, -(0 * Real.sqrt c) ≤ syrWalkVal X j N) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, -(u * Real.sqrt c) ≤ syrWalkVal X j N) :=
      probOddIcc_mono X fun N _ hN j hj => le_trans (by nlinarith [Real.sqrt_nonneg c]) (hN j hj)
    have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
    have hlip := gaussianCDF_lipschitz_one_rf u 0
    rw [gaussianCDF_zero, abs_of_nonneg (by linarith [gaussianCDF_mono (le_of_lt hu), gaussianCDF_zero]),
      sub_zero, abs_of_pos hu] at hlip
    dsimp only [u] at hlip; linarith
  · exact hpos_case hz_pos

private theorem syracuse_walk_two_sided_sup_clt_rf {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrWalkVal X j N| ≤ z * Real.sqrt c))
      Filter.atTop (nhds (bmSupCDF z)) := by
  have hpos_case : ∀ {u : ℝ}, 0 < u →
      Filter.Tendsto
        (fun X : ℕ => probOddIcc X (fun N =>
          ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrWalkVal X j N| ≤ u * Real.sqrt c))
        Filter.atTop (nhds (bmSupCDF u)) := by
    intro u hu
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (u / 4) (ε / 32)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_u : δ ≤ u / 4 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 32 := min_le_right _ _
    have hu_lo : 0 < u - 2 * δ := by linarith
    have hu_hi : 0 < u + 2 * δ := by linarith
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (ssrw_two_sided_sup_lt_tendsto hu_lo)) (ε / 8) (by positivity)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (ssrw_two_sided_sup_lt_tendsto hu_hi)) (ε / 8) (by positivity)
    obtain ⟨K, X₀, hK1, hX₀2, hpkg⟩ :=
      syr_and_ssrw_mesh_package_rf hc0 hc1 hδ_pos (show 0 < ε / 8 by positivity) (show 1 ≤ u + 2 by linarith) (max N₁ N₂)
    refine ⟨X₀, fun X hX => ?_⟩
    obtain ⟨hd1, hKd_le, htail_le, hNs1, hNs_ge, hsN_le_sX, hscale, hsyr_osc, hssrw_osc, hgrid⟩ := hpkg hX
    set L : ℝ := Real.log (X : ℝ)
    set d : ℕ := ⌊(c / (K : ℝ)) * L⌋₊
    set m : ℕ := ⌊c * L⌋₊
    set N_s : ℕ := K * (2 * d)
    set s_X : ℝ := Real.sqrt (2 * c * L)
    set s_N : ℝ := Real.sqrt (N_s : ℝ)
    have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hrt2L : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
    have hsN_pos : 0 < s_N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNs1)
    have hsX_eq : u * Real.sqrt c * Real.sqrt (2 * L) = u * s_X := by
      dsimp only [s_X]; rw [mul_assoc, ← Real.sqrt_mul (le_of_lt hc0)]; congr 2; ring
    have hev_eq : probOddIcc X (fun N => ∀ j ≤ m, |syrWalkVal X j N| ≤ u * Real.sqrt c) =
        probOddIcc X (fun N => ∀ j ≤ m, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ u * s_X) := by
      apply probOddIcc_congr; intro N _
      refine forall₂_congr fun j _ => ?_
      unfold syrWalkVal; rw [abs_div, abs_of_pos hrt2L, div_le_iff₀ hrt2L, hsX_eq]
    rw [Real.dist_eq, hev_eq]
    -- Upper bound!
    have hup : probOddIcc X (fun N => ∀ j ≤ m, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ u * s_X) <
        bmSupCDF u + ε := by
      have h1 : probOddIcc X (fun N => ∀ j ≤ m, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ u * s_X) ≤
          probOddIcc X (fun N => ∀ r ∈ Finset.Icc 1 K,
            -(u * s_X) ≤ (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum ∧
              (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum ≤ u * s_X) := by
        apply probOddIcc_mono; intro N _ hN r hr
        have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
        rw [syracuseIncrements_replicate_take_sum_rf K d r N hrK]
        exact abs_le.mp (hN (r * d) (le_trans (Nat.mul_le_mul_right d hrK) hKd_le))
      have h2 := (abs_lt.mp (hgrid (isCoordInterval_two_sided K (u * s_X) (u * s_X)))).2
      have h3 : ssrwGridProb K d (fun xs => ∀ r ∈ Finset.Icc 1 K, -(u * s_X) ≤ (xs.take r).sum ∧ (xs.take r).sum ≤ u * s_X) ≤
          ssrwProb N_s (fun w => ∀ k ≤ N_s, |(ssrwPos k w : ℝ)| < (u + 2 * δ) * s_N) +
            ssrwProb N_s (fun w => ∃ r < K, ∃ t ≤ 2 * d,
              (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) := by
        refine le_trans (ssrwProb_mono N_s ?_) (ssrwProb_union_le_rf N_s _ _)
        intro w hw
        by_cases hosc : ∃ r < K, ∃ t ≤ 2 * d,
            (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
        · exact Or.inr hosc
        · left; push Not at hosc; intro k hk
          have hu_sX : u * s_X ≤ (u + δ / 4) * s_N := by
            have : u * (s_X - s_N) ≤ (u + 2) * (s_X - s_N) :=
              mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hsN_le_sX)
            linarith
          by_cases hk0 : k < 2 * d
          · have h0 := hosc 0 (by omega) k (le_of_lt hk0)
            simp only [zero_mul, zero_add, ssrwPos_zero, Int.cast_zero, sub_zero] at h0
            nlinarith
          · by_cases hkN : k = N_s
            · subst hkN
              have hKw := hw K (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)
              rw [ssrwBlocks_take_sum w le_rfl] at hKw
              exact abs_lt.mpr ⟨by nlinarith [hKw.1], by nlinarith [hKw.2]⟩
            · set r : ℕ := k / (2 * d)
              have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hk0) (by omega)
              have hrK : r < K := Nat.div_lt_of_lt_mul (by dsimp only [N_s] at hk hkN; rw [mul_comm]; omega)
              set t : ℕ := k % (2 * d)
              have ht_le : t ≤ 2 * d := le_of_lt (Nat.mod_lt k (by omega))
              have hkt : r * (2 * d) + t = k := by
                have := Nat.div_add_mod k (2 * d); dsimp only [r, t]; linarith
              have hosc_r := hosc r hrK t ht_le
              rw [hkt] at hosc_r
              have hrw := hw r (Finset.mem_Icc.mpr ⟨hr1, le_of_lt hrK⟩)
              rw [ssrwBlocks_take_sum w (le_of_lt hrK)] at hrw
              have hdiff := abs_lt.mp hosc_r
              exact abs_lt.mpr ⟨by nlinarith only [hu_sX, hrw.1, hdiff.1, hδ_pos, hsN_pos],
                by nlinarith only [hu_sX, hrw.2, hdiff.2, hδ_pos, hsN_pos]⟩
      have h4 := (abs_lt.mp (by have hd := hN₂ N_s (le_trans (le_max_right _ _) hNs_ge); rwa [Real.dist_eq] at hd)).2
      have hlip := bmSupCDF_lipschitz (le_of_lt hu) (by linarith only [hδ_pos] : u ≤ u + 2 * δ)
      linarith only [h1, h2, h3, h4, hssrw_osc, hlip.2.1, hlip.2.2, hδ_ε, hε]
    -- Lower bound!
    have hlo : bmSupCDF u - ε <
        probOddIcc X (fun N => ∀ j ≤ m, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ u * s_X) := by
      have hsX_pos : 0 < s_X := Real.sqrt_pos.mpr (by positivity)
      have h1 : ssrwProb N_s (fun w => ∀ k ≤ N_s, |(ssrwPos k w : ℝ)| < (u - 2 * δ) * s_N) ≤
          ssrwGridProb K d (fun xs => ∀ r ∈ Finset.Icc 1 K, -((u - δ) * s_X) ≤ (xs.take r).sum ∧ (xs.take r).sum ≤ (u - δ) * s_X) := by
        apply ssrwProb_mono; intro w hw r hr
        have hrK : r ≤ K := (Finset.mem_Icc.mp hr).2
        rw [ssrwBlocks_take_sum w hrK]
        have hlt := abs_lt.mp (hw (r * (2 * d)) (Nat.mul_le_mul_right (2 * d) hrK))
        have hle : (u - 2 * δ) * s_N ≤ (u - δ) * s_X := by
          have h1a : (u - 2 * δ) * s_N ≤ (u - 2 * δ) * s_X := mul_le_mul_of_nonneg_left hsN_le_sX (le_of_lt hu_lo)
          have h1b : (u - 2 * δ) * s_X ≤ (u - δ) * s_X := mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsX_pos)
          linarith only [h1a, h1b]
        exact ⟨by linarith only [hlt.1, hle], by linarith only [hlt.2, hle]⟩
      have h2 := (abs_lt.mp (hgrid (isCoordInterval_two_sided K ((u - δ) * s_X) ((u - δ) * s_X)))).1
      have h3 : probOddIcc X (fun N => ∀ r ∈ Finset.Icc 1 K,
            -((u - δ) * s_X) ≤ (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum ∧
              (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum ≤ (u - δ) * s_X) ≤
          probOddIcc X (fun N => ∀ j ≤ m, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ u * s_X) +
            probOddIcc X (fun N => ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
              (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                                (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) := by
        refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
        intro N _ hN
        by_cases hosc : ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
            (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                              (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|
        · exact Or.inr hosc
        · left; push Not at hosc; intro j hjm
          have hδ_mul : (δ / 2) * s_X ≤ u * s_X := mul_le_mul_of_nonneg_right (by linarith only [hδ_u, hδ_pos]) (le_of_lt hsX_pos)
          have hsub_mul : (u - δ) * s_X + (δ / 2) * s_X ≤ u * s_X := by
            have : (u - δ) + δ / 2 ≤ u := by linarith only [hδ_pos]
            rw [← add_mul]; exact mul_le_mul_of_nonneg_right this (le_of_lt hsX_pos)
          by_cases hj0 : j < d
          · have h0 := hosc j 0 hjm (Nat.zero_le m) (by omega)
            simp only [Nat.cast_zero, mul_zero, syracuseVals, List.sum_nil, sub_zero] at h0
            linarith only [h0, hδ_mul]
          · by_cases hjK : j ≤ K * d
            · set r : ℕ := j / d
              have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hj0) (by omega)
              have hrK : r ≤ K := Nat.div_le_of_le_mul (by rwa [mul_comm])
              have hgrid_r := hN r (Finset.mem_Icc.mpr ⟨hr1, hrK⟩)
              rw [syracuseIncrements_replicate_take_sum_rf K d r N hrK] at hgrid_r
              have hdist : Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d := by
                have h1 : r * d ≤ j := by dsimp only [r]; rw [mul_comm]; exact Nat.mul_div_le j d
                have h2 : j < (r + 1) * d := by dsimp only [r]; rw [mul_comm]; exact Nat.lt_mul_div_succ j (by omega)
                have h3 : (r + 1) * d = r * d + d := by ring
                omega
              have hosc_r := abs_lt.mp (hosc j (r * d) hjm (le_trans (Nat.mul_le_mul_right d hrK) hKd_le) hdist)
              exact abs_le.mpr ⟨by linarith only [hgrid_r.1, hosc_r.1, hsub_mul],
                by linarith only [hgrid_r.2, hosc_r.2, hsub_mul]⟩
            · have hgrid_K := hN K (Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩)
              rw [syracuseIncrements_replicate_take_sum_rf K d K N le_rfl] at hgrid_K
              have hdist : Int.natAbs ((j : ℤ) - ((K * d : ℕ) : ℤ)) ≤ d := by omega
              have hosc_K := abs_lt.mp (hosc j (K * d) hjm hKd_le hdist)
              exact abs_le.mpr ⟨by linarith only [hgrid_K.1, hosc_K.1, hsub_mul],
                by linarith only [hgrid_K.2, hosc_K.2, hsub_mul]⟩
      have h4 := (abs_lt.mp (by have hd := hN₁ N_s (le_trans (le_max_left _ _) hNs_ge); rwa [Real.dist_eq] at hd)).1
      have hlip := bmSupCDF_lipschitz (le_of_lt hu_lo) (by linarith only [hδ_pos] : u - 2 * δ ≤ u)
      linarith only [h1, h2, h3, h4, hsyr_osc, hlip.2.1, hlip.2.2, hδ_ε, hε]
    exact abs_lt.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [bmSupCDF_nonpos le_rfl, Metric.tendsto_atTop]
    intro ε hε
    set u : ℝ := ε / 4
    have hu : 0 < u := by positivity
    obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hpos_case hu)) (ε / 4) (by positivity)
    refine ⟨X₀, fun X hX => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOddIcc_nonneg X _)]
    have hmono : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrWalkVal X j N| ≤ 0 * Real.sqrt c) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrWalkVal X j N| ≤ u * Real.sqrt c) :=
      probOddIcc_mono X fun N _ hN j hj => le_trans (hN j hj) (by rw [zero_mul]; positivity)
    have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
    have hlip := bmSupCDF_lipschitz le_rfl (le_of_lt hu)
    rw [bmSupCDF_nonpos le_rfl, sub_zero, sub_zero] at hlip
    dsimp only [u] at hlip; linarith [hlip.2.1, hlip.2.2]
  · exact hpos_case hz_pos

/-- Helper: SSRW endpoint slab bound `P(l * √N < W_N ≤ u * √N) ≤ (u - l) + ε / 8` for `N ≥ (20000 / ε)^2 + 2`. -/
private theorem ssrw_endpoint_slab_le_rf {N : ℕ} (hN : 1 ≤ N) {l u ε : ℝ} (hε : 0 < ε)
    (hN_ge : ⌈(20000 / ε) ^ 2⌉₊ + 2 ≤ N) :
    ssrwProb N (fun w => l * Real.sqrt (N : ℝ) < (ssrwPos N w : ℝ) ∧ (ssrwPos N w : ℝ) ≤ u * Real.sqrt (N : ℝ)) ≤
      max 0 (u - l) + ε / 8 := by
  have hsN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  by_cases hord : l ≤ u
  · have hdiff : ssrwProb N (fun w => l * Real.sqrt (N : ℝ) < (ssrwPos N w : ℝ) ∧
        (ssrwPos N w : ℝ) ≤ u * Real.sqrt (N : ℝ)) =
        ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ u * Real.sqrt (N : ℝ)) -
          ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ l * Real.sqrt (N : ℝ)) := by
      rw [← ssrwProb_diff_eq_rf N (fun w hw => le_trans hw (mul_le_mul_of_nonneg_right hord (le_of_lt hsN_pos)))]
      apply ssrwProb_congr; intro w; rw [not_le, and_comm]
    rw [hdiff]
    have hbe1 := ssrw_berry_esseen hN u
    have hbe2 := ssrw_berry_esseen hN l
    have hlip := gaussianCDF_lipschitz_one_rf u l
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono hord)), abs_of_nonneg (by linarith only [hord])] at hlip
    have hsN_ge : 20000 / ε ≤ Real.sqrt (N : ℝ) := by
      have h1 : (20000 / ε) ^ 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
      have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at this
    have h1200 : 1200 / Real.sqrt (N : ℝ) < ε / 8 := by
      rw [div_lt_div_iff₀ hsN_pos (by norm_num)]
      have hmul := (div_le_iff₀ hε).mp hsN_ge
      have hrew : ε * Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) * ε := mul_comm _ _
      linarith only [hmul, hrew]
    have ha1 := (abs_le.mp hbe1).2; have ha2 := (abs_le.mp hbe2).1
    have hsum : 600 / Real.sqrt (N : ℝ) + 600 / Real.sqrt (N : ℝ) = 1200 / Real.sqrt (N : ℝ) := by ring
    have hmax : u - l ≤ max 0 (u - l) := le_max_right _ _
    linarith only [ha1, ha2, hlip, h1200, hsum, hmax]
  · have h0 : ssrwProb N (fun w => l * Real.sqrt (N : ℝ) < (ssrwPos N w : ℝ) ∧
        (ssrwPos N w : ℝ) ≤ u * Real.sqrt (N : ℝ)) = 0 := by
      have : ssrwProb N (fun w => l * Real.sqrt (N : ℝ) < (ssrwPos N w : ℝ) ∧
          (ssrwPos N w : ℝ) ≤ u * Real.sqrt (N : ℝ)) = ssrwProb N (fun _ => False) := by
        apply ssrwProb_congr; intro w; simp only [iff_false]; rintro ⟨h1, h2⟩
        have := mul_lt_mul_of_pos_right (not_le.mp hord) hsN_pos; linarith only [this, h1, h2]
      rw [this]; unfold ssrwProb; simp
    have hmax : (0 : ℝ) ≤ max 0 (u - l) := le_max_left _ _
    linarith only [h0, hmax, hε]

/-- Helper: Grid-level joint `(max ≥ A, end ≤ B)` transfer via two `IsCoordInterval K` swaps. -/
private theorem syr_joint_grid_swap_rf {X K d : ℕ} {ε A B : ℝ}
    (hgrid : ∀ {E : List ℝ → Prop}, IsCoordInterval K E →
      |probOddIcc X (fun N => E ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
        ssrwGridProb K d E| < ε) :
    |probOddIcc X (fun N =>
        (∃ r ∈ Finset.Icc 1 K, A ≤ 2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ)) ∧
          2 * ((K * d : ℕ) : ℝ) - ((syracuseVals (K * d) N).sum : ℝ) ≤ B) -
      ssrwProb (K * (2 * d)) (fun w => (∃ r ∈ Finset.Icc 1 K, A ≤ (ssrwPos (r * (2 * d)) w : ℝ)) ∧
        (ssrwPos (K * (2 * d)) w : ℝ) ≤ B)| < 2 * ε := by
  have hP_syr : probOddIcc X (fun N =>
      (∃ r ∈ Finset.Icc 1 K, A ≤ 2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ)) ∧
        2 * ((K * d : ℕ) : ℝ) - ((syracuseVals (K * d) N).sum : ℝ) ≤ B) =
      probOddIcc X (fun N => ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).sum ≤ B) -
        probOddIcc X (fun N =>
          (∀ r ∈ Finset.Icc 1 K, (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum < A) ∧
            ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).sum ≤ B) := by
    rw [← probOddIcc_diff_eq_rf X (fun N _ h => h.2)]
    apply probOddIcc_congr; intro N _
    simp_rw [syracuseIncrements_replicate_sum_rf K d N]
    have h1 : ∀ r ∈ Finset.Icc 1 K,
        (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum =
          2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ) :=
      fun r hr => syracuseIncrements_replicate_take_sum_rf K d r N (Finset.mem_Icc.mp hr).2
    constructor
    · rintro ⟨⟨r, hr, hge⟩, hle⟩
      refine ⟨hle, fun hbad => ?_⟩
      have hlt := hbad.1 r hr; rw [h1 r hr] at hlt; linarith
    · rintro ⟨hle, hnot⟩
      refine ⟨?_, hle⟩
      by_contra hall; push Not at hall
      apply hnot; exact ⟨fun r hr => by rw [h1 r hr]; exact hall r hr, hle⟩
  have hP_ssrw : ssrwProb (K * (2 * d)) (fun w => (∃ r ∈ Finset.Icc 1 K, A ≤ (ssrwPos (r * (2 * d)) w : ℝ)) ∧
        (ssrwPos (K * (2 * d)) w : ℝ) ≤ B) =
      ssrwGridProb K d (fun xs => xs.sum ≤ B) -
        ssrwGridProb K d (fun xs => (∀ r ∈ Finset.Icc 1 K, (xs.take r).sum < A) ∧ xs.sum ≤ B) := by
    unfold ssrwGridProb
    rw [← ssrwProb_diff_eq_rf (K * (2 * d)) (fun w h => h.2)]
    apply ssrwProb_congr; intro w
    have hsum_eq : (ssrwBlocks K (2 * d) w).sum = (ssrwPos (K * (2 * d)) w : ℝ) := by
      have h := ssrwBlocks_take_sum w (M := 2 * d) le_rfl
      rwa [List.take_of_length_le (le_of_eq (ssrwBlocks_length K (2 * d) w))] at h
    dsimp only; rw [hsum_eq]
    constructor
    · rintro ⟨⟨r, hr, hge⟩, hle⟩
      refine ⟨hle, fun hbad => ?_⟩
      have hlt := hbad.1 r hr; rw [ssrwBlocks_take_sum w (Finset.mem_Icc.mp hr).2] at hlt; linarith
    · rintro ⟨hle, hnot⟩
      refine ⟨?_, hle⟩
      by_contra hall; push Not at hall
      apply hnot; exact ⟨fun r hr => by rw [ssrwBlocks_take_sum w (Finset.mem_Icc.mp hr).2]; exact hall r hr, hle⟩
  rw [hP_syr, hP_ssrw]
  have hA := abs_lt.mp (hgrid (isCoordInterval_end_le_rf K B))
  have hB := abs_lt.mp (hgrid (isCoordInterval_joint_max_lt_end_le K A B))
  exact abs_lt.mpr ⟨by linarith only [hA.1, hB.2], by linarith only [hA.2, hB.1]⟩

/-- Joint `(Running Maximum, Endpoint)` walk CLT for `0 < a`, `b ≤ a`, with explicit `b = a` boundary split! -/
private theorem syracuse_walk_joint_max_endpoint_clt_pos_rf {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {a b : ℝ} (ha : 0 < a) (hba : b ≤ a) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        (∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, a * Real.sqrt c ≤ syrWalkVal X j N) ∧
          syrWalkVal X ⌊c * Real.log (X : ℝ)⌋₊ N ≤ b * Real.sqrt c))
      Filter.atTop (nhds (gaussianCDF (b - 2 * a))) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := min (min (a / 4) 1) (ε / 64)
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have hδ_a : δ ≤ a / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ_le1 : δ ≤ 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_ε : δ ≤ ε / 64 := min_le_right _ _
  have ha_lo : 0 < a - 2 * δ := by linarith only [ha, hδ_a]
  have ha_hi : 0 < a + 2 * δ := by linarith only [ha, hδ_pos]
  set b_up : ℝ := min (b + 2 * δ) (a - 2 * δ)
  have hbup_le : b_up ≤ a - 2 * δ := min_le_right _ _
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (ssrw_joint_max_ge_end_le_tendsto_rf ha_hi (by linarith only [hba, hδ_pos] : b - 2 * δ ≤ a + 2 * δ))) (ε / 16) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (ssrw_joint_max_ge_end_le_tendsto_rf ha_lo hbup_le)) (ε / 16) (by positivity)
  set N₃ : ℕ := ⌈(20000 / ε) ^ 2⌉₊ + 2
  set M_bd : ℝ := |a| + |b| + 4
  have hM_ge1 : 1 ≤ M_bd := by dsimp only [M_bd]; linarith only [abs_nonneg a, abs_nonneg b]
  obtain ⟨K, X₀, hK1, hX₀2, hpkg⟩ :=
    syr_and_ssrw_mesh_package_rf hc0 hc1 hδ_pos (show 0 < ε / 16 by positivity) hM_ge1 (max (max N₁ N₂) N₃)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hd1, hKd_le, htail_le, hNs1, hNs_ge, hsN_le_sX, hscale, hsyr_osc, hssrw_osc, hgrid⟩ := hpkg hX
  set L : ℝ := Real.log (X : ℝ)
  set d : ℕ := ⌊(c / (K : ℝ)) * L⌋₊
  set m : ℕ := ⌊c * L⌋₊
  set N_s : ℕ := K * (2 * d)
  set s_X : ℝ := Real.sqrt (2 * c * L)
  set s_N : ℝ := Real.sqrt (N_s : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hrt2L : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
  have hsN_pos : 0 < s_N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNs1)
  have hsX_pos : 0 < s_X := Real.sqrt_pos.mpr (by positivity)
  have hscale_u : ∀ u : ℝ, |u| ≤ M_bd → |u * s_X - u * s_N| ≤ (δ / 4) * s_N := by
    intro u hu
    rw [show u * s_X - u * s_N = u * (s_X - s_N) by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hsN_le_sX)]
    exact le_trans (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hsN_le_sX)) hscale
  have hgrid_joint : ∀ A B : ℝ,
      |probOddIcc X (fun N =>
          (∃ r ∈ Finset.Icc 1 K, A ≤ 2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ)) ∧
            2 * ((K * d : ℕ) : ℝ) - ((syracuseVals (K * d) N).sum : ℝ) ≤ B) -
        ssrwProb N_s (fun w => (∃ r ∈ Finset.Icc 1 K, A ≤ (ssrwPos (r * (2 * d)) w : ℝ)) ∧
          (ssrwPos N_s w : ℝ) ≤ B)| < ε / 8 := fun A B => by
    have h := syr_joint_grid_swap_rf (A := A) (B := B) hgrid
    linarith only [h]
  have hev_eq : probOddIcc X (fun N =>
      (∃ j ≤ m, a * Real.sqrt c ≤ syrWalkVal X j N) ∧ syrWalkVal X m N ≤ b * Real.sqrt c) =
      probOddIcc X (fun N =>
        (∃ j ≤ m, a * s_X ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ∧
          2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ) ≤ b * s_X) := by
    apply probOddIcc_congr; intro N _
    have hsc : ∀ u : ℝ, u * Real.sqrt c * Real.sqrt (2 * L) = u * s_X := fun u => by
      dsimp only [s_X]; rw [mul_assoc, ← Real.sqrt_mul (le_of_lt hc0)]; congr 2; ring
    refine and_congr (exists_congr fun j => and_congr Iff.rfl ?_) ?_
    · unfold syrWalkVal; rw [le_div_iff₀ hrt2L, hsc a]
    · unfold syrWalkVal; rw [div_le_iff₀ hrt2L, hsc b]
  rw [Real.dist_eq, hev_eq]
  -- Upper bound with explicit `b = a` boundary split!
  have hup : probOddIcc X (fun N =>
      (∃ j ≤ m, a * s_X ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ∧
        2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ) ≤ b * s_X) < gaussianCDF (b - 2 * a) + ε := by
    have h1 : probOddIcc X (fun N =>
        (∃ j ≤ m, a * s_X ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ∧
          2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ) ≤ b * s_X) ≤
        probOddIcc X (fun N =>
          (∃ r ∈ Finset.Icc 1 K, (a - δ) * s_X ≤ 2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ)) ∧
            2 * ((K * d : ℕ) : ℝ) - ((syracuseVals (K * d) N).sum : ℝ) ≤ (b + δ) * s_X) +
        probOddIcc X (fun N => ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
      intro N _ ⟨⟨j, hjm, hja⟩, hmb⟩
      by_cases hosc : ∃ i j' : ℕ, i ≤ m ∧ j' ≤ m ∧ Int.natAbs ((i : ℤ) - (j' : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j' : ℝ) - ((syracuseVals j' N).sum : ℝ))|
      · exact Or.inr hosc
      · left; push Not at hosc
        have hb_gap : b * s_X + (δ / 2) * s_X ≤ (b + δ) * s_X := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsX_pos)
        have ha_gap : (a - δ) * s_X + (δ / 2) * s_X ≤ a * s_X := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsX_pos)
        have hEnd : 2 * ((K * d : ℕ) : ℝ) - ((syracuseVals (K * d) N).sum : ℝ) ≤ (b + δ) * s_X := by
          have hosc_m := abs_lt.mp (hosc (K * d) m hKd_le le_rfl (by omega))
          linarith only [hmb, hosc_m.2, hb_gap]
        refine ⟨?_, hEnd⟩
        by_cases hj0 : j < d
        · exfalso
          have h0 := hosc j 0 hjm (Nat.zero_le m) (by omega)
          simp only [Nat.cast_zero, mul_zero, syracuseVals, List.sum_nil, sub_zero] at h0
          have hlt := (abs_lt.mp h0).2
          have hδ_lt_a : (δ / 2) * s_X < a * s_X := mul_lt_mul_of_pos_right (by linarith only [ha, hδ_a]) hsX_pos
          linarith only [hlt, hja, hδ_lt_a]
        · by_cases hjK : j ≤ K * d
          · set r : ℕ := j / d
            have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hj0) (by omega)
            have hrK : r ≤ K := Nat.div_le_of_le_mul (by rwa [mul_comm])
            have hdist : Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d := by
              have h1 : r * d ≤ j := by dsimp only [r]; rw [mul_comm]; exact Nat.mul_div_le j d
              have h2 : j < (r + 1) * d := by dsimp only [r]; rw [mul_comm]; exact Nat.lt_mul_div_succ j (by omega)
              have h3 : (r + 1) * d = r * d + d := by ring
              omega
            have hosc_r := abs_lt.mp (hosc j (r * d) hjm (le_trans (Nat.mul_le_mul_right d hrK) hKd_le) hdist)
            exact ⟨r, Finset.mem_Icc.mpr ⟨hr1, hrK⟩, by linarith only [hja, hosc_r.2, ha_gap]⟩
          · have hosc_K := abs_lt.mp (hosc j (K * d) hjm hKd_le (by omega))
            exact ⟨K, Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩, by linarith only [hja, hosc_K.2, ha_gap]⟩
    have h2 := (abs_lt.mp (hgrid_joint ((a - δ) * s_X) ((b + δ) * s_X))).2
    have ha_sc : (a - 2 * δ) * s_N ≤ (a - δ) * s_X := by
      have hsc := (abs_le.mp (hscale_u (a - δ) (by rw [abs_of_pos (by linarith only [ha, hδ_a])]; dsimp only [M_bd]; linarith only [le_abs_self a, abs_nonneg b, hδ_pos]))).1
      have hδm : (δ / 4) * s_N ≤ δ * s_N := mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsN_pos)
      have hrew : (a - δ) * s_N - δ * s_N = (a - 2 * δ) * s_N := by ring
      linarith only [hsc, hδm, hrew]
    have hb_sc : (b + δ) * s_X ≤ (b + 2 * δ) * s_N := by
      have hbd : |b + δ| ≤ M_bd := by
        dsimp only [M_bd]; linarith only [abs_add_le b δ, abs_of_pos hδ_pos, abs_nonneg a, hδ_le1]
      have hsc := (abs_le.mp (hscale_u (b + δ) hbd)).2
      have hδm : (δ / 4) * s_N ≤ δ * s_N := mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsN_pos)
      have hrew : (b + δ) * s_N + δ * s_N = (b + 2 * δ) * s_N := by ring
      linarith only [hsc, hδm, hrew]
    have h3 : ssrwProb N_s (fun w => (∃ r ∈ Finset.Icc 1 K, (a - δ) * s_X ≤ (ssrwPos (r * (2 * d)) w : ℝ)) ∧
          (ssrwPos N_s w : ℝ) ≤ (b + δ) * s_X) ≤
        ssrwProb N_s (fun w => (∃ k ≤ N_s, (a - 2 * δ) * s_N ≤ (ssrwPos k w : ℝ)) ∧
          (ssrwPos N_s w : ℝ) ≤ b_up * s_N) +
        ssrwProb N_s (fun w => (a - 2 * δ) * s_N < (ssrwPos N_s w : ℝ) ∧
          (ssrwPos N_s w : ℝ) ≤ (b + 2 * δ) * s_N) := by
      refine le_trans (ssrwProb_mono N_s ?_) (ssrwProb_union_le_rf N_s _ _)
      intro w ⟨⟨r, hr, hge⟩, hle⟩
      have hmax : ∃ k ≤ N_s, (a - 2 * δ) * s_N ≤ (ssrwPos k w : ℝ) :=
        ⟨r * (2 * d), Nat.mul_le_mul_right (2 * d) (Finset.mem_Icc.mp hr).2, le_trans ha_sc hge⟩
      have hNb : (ssrwPos N_s w : ℝ) ≤ (b + 2 * δ) * s_N := le_trans hle hb_sc
      by_cases hsplit : (ssrwPos N_s w : ℝ) ≤ (a - 2 * δ) * s_N
      · left; refine ⟨hmax, ?_⟩
        dsimp only [b_up]; rw [min_mul_of_nonneg _ _ (le_of_lt hsN_pos)]
        exact le_min hNb hsplit
      · right; exact ⟨not_le.mp hsplit, hNb⟩
    have hslab : ssrwProb N_s (fun w => (a - 2 * δ) * s_N < (ssrwPos N_s w : ℝ) ∧
        (ssrwPos N_s w : ℝ) ≤ (b + 2 * δ) * s_N) ≤ 4 * δ + ε / 8 := by
      have h := ssrw_endpoint_slab_le_rf hNs1 hε (le_trans (le_max_right _ _) hNs_ge) (l := a - 2 * δ) (u := b + 2 * δ)
      have hmax : max 0 ((b + 2 * δ) - (a - 2 * δ)) ≤ 4 * δ := max_le (by linarith only [hδ_pos]) (by linarith only [hba])
      linarith only [h, hmax]
    have h4 := (abs_lt.mp (by have hd := hN₂ N_s (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNs_ge); rwa [Real.dist_eq] at hd)).2
    have hΦ_le : gaussianCDF (b_up - 2 * (a - 2 * δ)) ≤ gaussianCDF (b - 2 * a) + 6 * δ := by
      have hmono : gaussianCDF (b_up - 2 * (a - 2 * δ)) ≤ gaussianCDF (b - 2 * a + 6 * δ) :=
        gaussianCDF_mono (by linarith only [min_le_left (b + 2 * δ) (a - 2 * δ)])
      have hlip := gaussianCDF_lipschitz_one_rf (b - 2 * a + 6 * δ) (b - 2 * a)
      rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith only [hδ_pos]))),
        abs_of_nonneg (by linarith only [hδ_pos] : 0 ≤ (b - 2 * a + 6 * δ) - (b - 2 * a))] at hlip
      linarith only [hmono, hlip]
    linarith only [h1, h2, h3, hslab, h4, hΦ_le, hsyr_osc, hδ_ε, hε]
  -- Lower bound (`b - 2 δ ≤ a < a + 2 δ`, zero split needed)!
  have hlo : gaussianCDF (b - 2 * a) - ε <
      probOddIcc X (fun N =>
        (∃ j ≤ m, a * s_X ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ∧
          2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ) ≤ b * s_X) := by
    have ha_sc : (a + δ) * s_X ≤ (a + 3 * δ / 2) * s_N := by
      have hbd : |a + δ| ≤ M_bd := by rw [abs_of_pos (by linarith only [ha, hδ_pos])]; dsimp only [M_bd]; linarith only [le_abs_self a, abs_nonneg b, hδ_le1]
      have hsc := (abs_le.mp (hscale_u (a + δ) hbd)).2
      have hδmul : (δ / 4) * s_N ≤ (δ / 2) * s_N := mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsN_pos)
      have hrew : (a + δ) * s_N + (δ / 2) * s_N = (a + 3 * δ / 2) * s_N := by ring
      linarith only [hsc, hδmul, hrew]
    have hb_sc : (b - 2 * δ) * s_N ≤ (b - δ) * s_X := by
      have hbd : |b - δ| ≤ M_bd := by
        dsimp only [M_bd]; linarith only [abs_sub b δ, abs_of_pos hδ_pos, abs_nonneg a, hδ_le1]
      have hsc := (abs_le.mp (hscale_u (b - δ) hbd)).1
      have hδmul : (δ / 4) * s_N ≤ δ * s_N := mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsN_pos)
      have hrew : (b - δ) * s_N - δ * s_N = (b - 2 * δ) * s_N := by ring
      linarith only [hsc, hδmul, hrew]
    have h1 : ssrwProb N_s (fun w => (∃ k ≤ N_s, (a + 2 * δ) * s_N ≤ (ssrwPos k w : ℝ)) ∧
          (ssrwPos N_s w : ℝ) ≤ (b - 2 * δ) * s_N) ≤
        ssrwProb N_s (fun w => (∃ r ∈ Finset.Icc 1 K, (a + δ) * s_X ≤ (ssrwPos (r * (2 * d)) w : ℝ)) ∧
          (ssrwPos N_s w : ℝ) ≤ (b - δ) * s_X) +
        ssrwProb N_s (fun w => ∃ r < K, ∃ t ≤ 2 * d,
          (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) := by
      refine le_trans (ssrwProb_mono N_s ?_) (ssrwProb_union_le_rf N_s _ _)
      intro w ⟨⟨k, hkN, hka⟩, hNb⟩
      by_cases hosc : ∃ r < K, ∃ t ≤ 2 * d,
          (δ / 4) * s_N ≤ |(ssrwPos (r * (2 * d) + t) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
      · exact Or.inr hosc
      · left; push Not at hosc; refine ⟨?_, le_trans hNb hb_sc⟩
        have hδ_lt_a : (δ / 4) * s_N < (a + 2 * δ) * s_N := mul_lt_mul_of_pos_right (by linarith only [ha, hδ_pos]) hsN_pos
        have hgap : (a + 3 * δ / 2) * s_N + (δ / 4) * s_N ≤ (a + 2 * δ) * s_N := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsN_pos)
        by_cases hk0 : k < 2 * d
        · exfalso
          have h0 := hosc 0 (by omega) k (le_of_lt hk0)
          simp only [zero_mul, zero_add, ssrwPos_zero, Int.cast_zero, sub_zero] at h0
          have hlt := (abs_lt.mp h0).2
          linarith only [hlt, hka, hδ_lt_a]
        · by_cases hkE : k = N_s
          · subst hkE
            have hle_a : (a + 3 * δ / 2) * s_N ≤ (a + 2 * δ) * s_N := mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsN_pos)
            exact ⟨K, Finset.mem_Icc.mpr ⟨hK1, le_rfl⟩, by linarith only [ha_sc, hle_a, hka]⟩
          · set r : ℕ := k / (2 * d)
            have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hk0) (by omega)
            have hrK : r < K := Nat.div_lt_of_lt_mul (by dsimp only [N_s] at hkN hkE; rw [mul_comm]; omega)
            set t : ℕ := k % (2 * d)
            have ht_le : t ≤ 2 * d := le_of_lt (Nat.mod_lt k (by omega))
            have hkt : r * (2 * d) + t = k := by
              have := Nat.div_add_mod k (2 * d); dsimp only [r, t]; linarith
            have hosc_r := hosc r hrK t ht_le
            rw [hkt] at hosc_r
            have hdiff := (abs_lt.mp hosc_r).2
            exact ⟨r, Finset.mem_Icc.mpr ⟨hr1, le_of_lt hrK⟩, by linarith only [ha_sc, hgap, hka, hdiff]⟩
    have h2 := (abs_lt.mp (hgrid_joint ((a + δ) * s_X) ((b - δ) * s_X))).1
    have h3 : probOddIcc X (fun N =>
          (∃ r ∈ Finset.Icc 1 K, (a + δ) * s_X ≤ 2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ)) ∧
            2 * ((K * d : ℕ) : ℝ) - ((syracuseVals (K * d) N).sum : ℝ) ≤ (b - δ) * s_X) ≤
        probOddIcc X (fun N =>
          (∃ j ≤ m, a * s_X ≤ 2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) ∧
            2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ) ≤ b * s_X) +
        probOddIcc X (fun N => ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
      intro N _ ⟨⟨r, hr, hge⟩, hle⟩
      by_cases hosc : ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
          (δ / 2) * s_X ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) -
                            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))|
      · exact Or.inr hosc
      · left; push Not at hosc
        have hosc_m := abs_lt.mp (hosc m (K * d) le_rfl hKd_le (by omega))
        have ha_le : a * s_X ≤ (a + δ) * s_X := mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsX_pos)
        have hb_le : (b - δ) * s_X + (δ / 2) * s_X ≤ b * s_X := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith only [hδ_pos]) (le_of_lt hsX_pos)
        refine ⟨⟨r * d, le_trans (Nat.mul_le_mul_right d (Finset.mem_Icc.mp hr).2) hKd_le, by linarith only [ha_le, hge]⟩,
          by linarith only [hle, hosc_m.2, hb_le]⟩
    have h4 := (abs_lt.mp (by have hd := hN₁ N_s (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNs_ge); rwa [Real.dist_eq] at hd)).1
    have hlip := gaussianCDF_lipschitz_one_rf (b - 2 * a) ((b - 2 * δ) - 2 * (a + 2 * δ))
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith only [hδ_pos]))),
      abs_of_nonneg (by linarith only [hδ_pos] : 0 ≤ (b - 2 * a) - ((b - 2 * δ) - 2 * (a + 2 * δ)))] at hlip
    linarith only [h1, h2, h3, h4, hssrw_osc, hsyr_osc, hlip, hδ_ε, hε]
  exact abs_lt.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩

/-! #### Public Tier 3 Syracuse Extremal Limit Theorems (`syrLogProcess` on `oddIcc X`) -/

/-- **Theorem 4.7 (`syracuse_running_max_clt`) — Unconditional Syracuse Running-Maximum Half-Normal Law**:
For every `0 < c < 1 / log(4/3)` and every `z ≥ 0`,
`lim_{X → ∞} probOddIcc X (∀ j ≤ ⌊c log X⌋, syrLogProcess X (j / log X) N ≤ z √c) = 2 Φ(z) - 1`. -/
theorem syracuse_running_max_clt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ z * Real.sqrt c))
      Filter.atTop (nhds (2 * gaussianCDF z - 1)) := by
  have hpos_case : ∀ {u : ℝ}, 0 < u →
      Filter.Tendsto
        (fun X : ℕ => probOddIcc X (fun N =>
          ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ u * Real.sqrt c))
        Filter.atTop (nhds (2 * gaussianCDF u - 1)) := by
    intro u hu
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (u / 2) (ε / 8)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_u : δ ≤ u / 2 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 8 := min_le_right _ _
    obtain ⟨X₁, _, hlog⟩ := probOddIcc_log_walk_sup_diff_rf hc0 hc1 (mul_pos hδ_pos (Real.sqrt_pos.mpr hc0)) (show 0 < ε / 4 by positivity)
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_running_max_clt_rf hc0 hc1 (show 0 ≤ u - δ by linarith))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_running_max_clt_rf hc0 hc1 (show 0 ≤ u + δ by linarith))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    have hdiff := hlog hX1
    have hup : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ u * Real.sqrt c) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrWalkVal X j N ≤ (u + δ) * Real.sqrt c) +
          probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
      intro N _ hN
      by_cases hb : ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|
      · exact Or.inr hb
      · left; push Not at hb; intro j hj
        have h1 := (abs_le.mp (hb j hj)).1; have h2 := hN j hj; linarith [add_mul u δ (Real.sqrt c)]
    have hlo : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrWalkVal X j N ≤ (u - δ) * Real.sqrt c) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ u * Real.sqrt c) +
          probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
      intro N _ hN
      by_cases hb : ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|
      · exact Or.inr hb
      · left; push Not at hb; intro j hj
        have h1 := (abs_le.mp (hb j hj)).2; have h2 := hN j hj; linarith [sub_mul u δ (Real.sqrt c)]
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    have hlip1 := gaussianCDF_lipschitz_one_rf (u + δ) u
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith))), abs_of_nonneg (by linarith : 0 ≤ (u + δ) - u)] at hlip1
    have hlip2 := gaussianCDF_lipschitz_one_rf u (u - δ)
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith))), abs_of_nonneg (by linarith : 0 ≤ u - (u - δ))] at hlip2
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [gaussianCDF_zero, show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, Metric.tendsto_atTop]
    intro ε hε
    set u : ℝ := ε / 4
    have hu : 0 < u := by positivity
    obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hpos_case hu)) (ε / 4) (by positivity)
    refine ⟨X₀, fun X hX => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOddIcc_nonneg X _)]
    have hmono : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ 0 * Real.sqrt c) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N ≤ u * Real.sqrt c) :=
      probOddIcc_mono X fun N _ hN j hj => le_trans (hN j hj) (by rw [zero_mul]; positivity)
    have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
    have hlip := gaussianCDF_lipschitz_one_rf u 0
    rw [gaussianCDF_zero, abs_of_nonneg (by linarith [gaussianCDF_mono (le_of_lt hu), gaussianCDF_zero]),
      sub_zero, abs_of_pos hu] at hlip
    dsimp only [u] at hlip; linarith
  · exact hpos_case hz_pos

/-- **Theorem 4.8 (`syracuse_running_min_clt`) — Unconditional Syracuse Running-Minimum Half-Normal Law**:
For every `0 < c < 1 / log(4/3)` and every `z ≥ 0`,
`lim_{X → ∞} probOddIcc X (∀ j ≤ ⌊c log X⌋, -(z √c) ≤ syrLogProcess X (j / log X) N) = 2 Φ(z) - 1`. -/
theorem syracuse_running_min_clt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, -(z * Real.sqrt c) ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N))
      Filter.atTop (nhds (2 * gaussianCDF z - 1)) := by
  have hpos_case : ∀ {u : ℝ}, 0 < u →
      Filter.Tendsto
        (fun X : ℕ => probOddIcc X (fun N =>
          ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, -(u * Real.sqrt c) ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N))
        Filter.atTop (nhds (2 * gaussianCDF u - 1)) := by
    intro u hu
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (u / 2) (ε / 8)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_u : δ ≤ u / 2 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 8 := min_le_right _ _
    obtain ⟨X₁, _, hlog⟩ := probOddIcc_log_walk_sup_diff_rf hc0 hc1 (mul_pos hδ_pos (Real.sqrt_pos.mpr hc0)) (show 0 < ε / 4 by positivity)
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_running_min_clt_rf hc0 hc1 (show 0 ≤ u - δ by linarith))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_running_min_clt_rf hc0 hc1 (show 0 ≤ u + δ by linarith))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    have hdiff := hlog hX1
    have hup : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, -(u * Real.sqrt c) ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, -((u + δ) * Real.sqrt c) ≤ syrWalkVal X j N) +
          probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
      intro N _ hN
      by_cases hb : ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|
      · exact Or.inr hb
      · left; push Not at hb; intro j hj
        have h1 := (abs_le.mp (hb j hj)).2; have h2 := hN j hj; linarith [add_mul u δ (Real.sqrt c)]
    have hlo : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, -((u - δ) * Real.sqrt c) ≤ syrWalkVal X j N) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, -(u * Real.sqrt c) ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) +
          probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
      intro N _ hN
      by_cases hb : ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|
      · exact Or.inr hb
      · left; push Not at hb; intro j hj
        have h1 := (abs_le.mp (hb j hj)).1; have h2 := hN j hj; linarith [sub_mul u δ (Real.sqrt c)]
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    have hlip1 := gaussianCDF_lipschitz_one_rf (u + δ) u
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith))), abs_of_nonneg (by linarith : 0 ≤ (u + δ) - u)] at hlip1
    have hlip2 := gaussianCDF_lipschitz_one_rf u (u - δ)
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith))), abs_of_nonneg (by linarith : 0 ≤ u - (u - δ))] at hlip2
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [gaussianCDF_zero, show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, Metric.tendsto_atTop]
    intro ε hε
    set u : ℝ := ε / 4
    have hu : 0 < u := by positivity
    obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hpos_case hu)) (ε / 4) (by positivity)
    refine ⟨X₀, fun X hX => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOddIcc_nonneg X _)]
    have hmono : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, -(0 * Real.sqrt c) ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, -(u * Real.sqrt c) ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) :=
      probOddIcc_mono X fun N _ hN j hj => le_trans (by nlinarith [Real.sqrt_nonneg c]) (hN j hj)
    have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
    have hlip := gaussianCDF_lipschitz_one_rf u 0
    rw [gaussianCDF_zero, abs_of_nonneg (by linarith [gaussianCDF_mono (le_of_lt hu), gaussianCDF_zero]),
      sub_zero, abs_of_pos hu] at hlip
    dsimp only [u] at hlip; linarith
  · exact hpos_case hz_pos

/-- **Theorem 4.9 (`syracuse_joint_max_endpoint_clt`) — Unconditional Joint `(Max, Endpoint)` Reflection Law**:
For every `0 < c < 1 / log(4/3)` and every `0 ≤ a`, `b ≤ a`,
`lim_{X → ∞} probOddIcc X ((∃ j ≤ ⌊c log X⌋, a √c ≤ syrLogProcess X (j / log X) N) ∧ syrLogProcess X c N ≤ b √c) = Φ(b - 2a)`. -/
theorem syracuse_joint_max_endpoint_clt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hba : b ≤ a) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        (∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, a * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ∧
          syrLogProcess X c N ≤ b * Real.sqrt c))
      Filter.atTop (nhds (gaussianCDF (b - 2 * a))) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · -- `a = 0`: `syrLogProcess X 0 N = 0`, so the max event always holds; reduce to 1D `donsker_fin_dim_clt`!
    rw [show b - 2 * (0 : ℝ) = b by ring]
    have h1d := donsker_fin_dim_clt (K := 1) le_rfl (fun _ => c) (fun i j h => absurd h (by omega)) hc0 hc1
    rcases h1d with ⟨C_t, hCt_pos, hbd⟩
    rw [Metric.tendsto_atTop]; intro ε hε
    set X₀ : ℕ := ⌈Real.exp ((C_t / ε) ^ 2 + 2)⌉₊ + 2
    refine ⟨X₀, fun X hX => ?_⟩
    have hX2 : 2 ≤ X := by omega
    have hL_gt : (C_t / ε) ^ 2 < Real.log (X : ℝ) := by
      have h1 : Real.exp ((C_t / ε) ^ 2 + 2) ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
      have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2; linarith only [h2]
    have hrtL : C_t / ε < Real.sqrt (Real.log (X : ℝ)) := by
      have := Real.sqrt_lt_sqrt (by positivity) hL_gt; rwa [Real.sqrt_sq (by positivity)] at this
    have hrtL_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := lt_of_le_of_lt (by positivity) hrtL
    have heq : probOddIcc X (fun N =>
        (∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, (0 : ℝ) * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ∧
          syrLogProcess X c N ≤ b * Real.sqrt c) =
        probOddIcc X (fun N => ∀ r : Fin 1,
          (syrLogProcess X c N - syrLogProcess X (prevTime (fun _ : Fin 1 => c) r) N) /
            Real.sqrt (timeGap (fun _ : Fin 1 => c) r) ≤ b) := by
      apply probOddIcc_congr; intro N _
      have h0 : syrLogProcess X ((0 : ℕ) / Real.log (X : ℝ)) N = 0 := by
        unfold syrLogProcess; simp [syracuseIter_zero]
      have hprev : prevTime (fun _ : Fin 1 => c) ⟨0, by omega⟩ = 0 := by unfold prevTime; simp
      have hgap : timeGap (fun _ : Fin 1 => c) ⟨0, by omega⟩ = c := by unfold timeGap; simp
      have hlog0 : syrLogProcess X 0 N = 0 := by unfold syrLogProcess; simp [syracuseIter_zero]
      constructor
      · rintro ⟨_, hle⟩ r
        have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by omega)
        subst hr0; rw [hprev, hgap, hlog0, sub_zero, div_le_iff₀ (Real.sqrt_pos.mpr hc0)]; exact hle
      · intro hall
        refine ⟨⟨0, Nat.zero_le _, by rw [h0]; simp⟩, ?_⟩
        have h := hall ⟨0, by omega⟩
        rwa [hprev, hgap, hlog0, sub_zero, div_le_iff₀ (Real.sqrt_pos.mpr hc0)] at h
    rw [Real.dist_eq, heq]
    have hb1 := hbd hX2 (fun _ => b)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hb1
    have hlt : C_t / Real.sqrt (Real.log (X : ℝ)) < ε := by
      rw [div_lt_iff₀ hrtL_pos]
      have hmul := (div_lt_iff₀ hε).mp hrtL
      have hrew : ε * Real.sqrt (Real.log (X : ℝ)) = Real.sqrt (Real.log (X : ℝ)) * ε := mul_comm _ _
      linarith only [hmul, hrew]
    linarith only [hb1, hlt]
  · -- `a > 0`: sandwich via `syracuse_walk_joint_max_endpoint_clt_pos_rf` + `probOddIcc_log_walk_sup_diff_rf`!
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (a / 4) (ε / 16)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_a : δ ≤ a / 4 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 16 := min_le_right _ _
    have ha_lo : 0 < a - δ := by linarith only [ha_pos, hδ_a]
    have ha_hi : 0 < a + δ := by linarith only [ha_pos, hδ_pos]
    set b_up : ℝ := min (b + δ) (a - δ)
    obtain ⟨X₁, hX₁2, hlog⟩ := probOddIcc_log_walk_sup_diff_rf hc0 hc1 (mul_pos hδ_pos (Real.sqrt_pos.mpr hc0)) (show 0 < ε / 8 by positivity)
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_joint_max_endpoint_clt_pos_rf hc0 hc1 ha_hi (by linarith only [hba, hδ_pos] : b - δ ≤ a + δ))) (ε / 8) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_joint_max_endpoint_clt_pos_rf hc0 hc1 ha_lo (show b_up ≤ a - δ from min_le_right _ _))) (ε / 8) (by positivity)
    -- Also 1D CLT for endpoint slab `(a - δ) √c < W_X(c) ≤ (b + δ) √c` when `b + δ > a - δ`!
    obtain ⟨C_1d, hC1d_pos, h1d⟩ := donsker_fin_dim_clt_walk (K := 1) le_rfl (fun _ => c) (fun i j h => absurd h (by omega)) hc0 hc1
    set X₄ : ℕ := ⌈Real.exp ((32 * C_1d / ε) ^ 2 + 2)⌉₊ + 2
    refine ⟨max (max (max X₁ X₂) X₃) X₄, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX4 : X₄ ≤ X := le_trans (le_max_right _ _) hX
    have hX2_ge : 2 ≤ X := by omega
    set m : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
    have hdiff := hlog hX1
    have hlog_c_eq : ∀ N, syrLogProcess X c N = syrLogProcess X ((m : ℝ) / Real.log (X : ℝ)) N := fun N => by
      unfold syrLogProcess; rw [floor_div_log_mul_log_rf hX2_ge m]
    -- Upper bound with boundary split on `b + δ` vs `a - δ`!
    have hup : probOddIcc X (fun N => (∃ j ≤ m, a * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ∧
          syrLogProcess X c N ≤ b * Real.sqrt c) < gaussianCDF (b - 2 * a) + ε := by
      have h1 : probOddIcc X (fun N => (∃ j ≤ m, a * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ∧
            syrLogProcess X c N ≤ b * Real.sqrt c) ≤
          probOddIcc X (fun N => (∃ j ≤ m, (a - δ) * Real.sqrt c ≤ syrWalkVal X j N) ∧
            syrWalkVal X m N ≤ b_up * Real.sqrt c) +
          probOddIcc X (fun N => (a - δ) * Real.sqrt c < syrWalkVal X m N ∧
            syrWalkVal X m N ≤ (b + δ) * Real.sqrt c) +
          probOddIcc X (fun N => ∃ j ≤ m, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|) := by
        have hstep1 : probOddIcc X (fun N => (∃ j ≤ m, a * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ∧
              syrLogProcess X c N ≤ b * Real.sqrt c) ≤
            probOddIcc X (fun N => ((∃ j ≤ m, (a - δ) * Real.sqrt c ≤ syrWalkVal X j N) ∧
                syrWalkVal X m N ≤ b_up * Real.sqrt c) ∨
              ((a - δ) * Real.sqrt c < syrWalkVal X m N ∧ syrWalkVal X m N ≤ (b + δ) * Real.sqrt c)) +
            probOddIcc X (fun N => ∃ j ≤ m, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|) := by
          refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
          intro N _ ⟨⟨j, hjm, hja⟩, hcb⟩
          by_cases hb : ∃ j' ≤ m, δ * Real.sqrt c < |syrLogProcess X ((j' : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j' N|
          · exact Or.inr hb
          · left; push Not at hb
            have hjw : (a - δ) * Real.sqrt c ≤ syrWalkVal X j N := by
              have hjb := (abs_le.mp (hb j hjm)).2; linarith only [hja, hjb, sub_mul a δ (Real.sqrt c)]
            have hmw : syrWalkVal X m N ≤ (b + δ) * Real.sqrt c := by
              have hmb := (abs_le.mp (hb m le_rfl)).1; rw [hlog_c_eq N] at hcb; linarith only [hcb, hmb, add_mul b δ (Real.sqrt c)]
            by_cases hsp : syrWalkVal X m N ≤ (a - δ) * Real.sqrt c
            · left; refine ⟨⟨j, hjm, hjw⟩, ?_⟩
              dsimp only [b_up]; rw [min_mul_of_nonneg _ _ (Real.sqrt_nonneg c)]; exact le_min hmw hsp
            · right; exact ⟨not_le.mp hsp, hmw⟩
        have hu := probOddIcc_union_le_rf X
          (fun N => (∃ j ≤ m, (a - δ) * Real.sqrt c ≤ syrWalkVal X j N) ∧ syrWalkVal X m N ≤ b_up * Real.sqrt c)
          (fun N => (a - δ) * Real.sqrt c < syrWalkVal X m N ∧ syrWalkVal X m N ≤ (b + δ) * Real.sqrt c)
        linarith only [hstep1, hu]
      have hslab : probOddIcc X (fun N => (a - δ) * Real.sqrt c < syrWalkVal X m N ∧
            syrWalkVal X m N ≤ (b + δ) * Real.sqrt c) ≤ 2 * δ + ε / 8 := by
        by_cases hord : a - δ ≤ b + δ
        · have hsub : probOddIcc X (fun N => (a - δ) * Real.sqrt c < syrWalkVal X m N ∧
              syrWalkVal X m N ≤ (b + δ) * Real.sqrt c) =
              probOddIcc X (fun N => syrWalkVal X m N ≤ (b + δ) * Real.sqrt c) -
                probOddIcc X (fun N => syrWalkVal X m N ≤ (a - δ) * Real.sqrt c) := by
            rw [← probOddIcc_diff_eq_rf X (fun N _ h => le_trans h (mul_le_mul_of_nonneg_right hord (Real.sqrt_nonneg c)))]
            apply probOddIcc_congr; intro N _; rw [not_le, and_comm]
          rw [hsub]
          have h1d_eq : ∀ u : ℝ, probOddIcc X (fun N => syrWalkVal X m N ≤ u * Real.sqrt c) =
              probOddIcc X (fun N => ∀ r : Fin 1,
                (syrWalkProcess X c N - syrWalkProcess X (prevTime (fun _ : Fin 1 => c) r) N) /
                  Real.sqrt (timeGap (fun _ : Fin 1 => c) r) ≤ u) := by
            intro u; apply probOddIcc_congr; intro N _
            have hprev : prevTime (fun _ : Fin 1 => c) ⟨0, by omega⟩ = 0 := by unfold prevTime; simp
            have hgap : timeGap (fun _ : Fin 1 => c) ⟨0, by omega⟩ = c := by unfold timeGap; simp
            have hw0 : syrWalkProcess X 0 N = 0 := by unfold syrWalkProcess; simp [syracuseVals]
            have hwc : syrWalkProcess X c N = syrWalkVal X m N := rfl
            constructor
            · intro h r; have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by omega)
              subst hr0; rw [hprev, hgap, hw0, hwc, sub_zero, div_le_iff₀ (Real.sqrt_pos.mpr hc0)]; exact h
            · intro h; have h0 := h ⟨0, by omega⟩
              rwa [hprev, hgap, hw0, hwc, sub_zero, div_le_iff₀ (Real.sqrt_pos.mpr hc0)] at h0
          rw [h1d_eq (b + δ), h1d_eq (a - δ)]
          have hc1 := h1d hX2_ge (fun _ => b + δ)
          have hc2 := h1d hX2_ge (fun _ => a - δ)
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at hc1 hc2
          have hL_gt : (32 * C_1d / ε) ^ 2 < Real.log (X : ℝ) := by
            have h1 : Real.exp ((32 * C_1d / ε) ^ 2 + 2) ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp only [X₄] at hX4; omega))
            have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2; linarith only [h2]
          have hrtL : 32 * C_1d / ε < Real.sqrt (Real.log (X : ℝ)) := by
            have := Real.sqrt_lt_sqrt (by positivity) hL_gt; rwa [Real.sqrt_sq (by positivity)] at this
          have hC_lt : 2 * (C_1d / Real.sqrt (Real.log (X : ℝ))) < ε / 8 := by
            have hrt_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := lt_of_le_of_lt (by positivity) hrtL
            have h1 : 2 * (C_1d / Real.sqrt (Real.log (X : ℝ))) = (2 * C_1d) / Real.sqrt (Real.log (X : ℝ)) := by ring
            rw [h1, div_lt_div_iff₀ hrt_pos (by norm_num)]
            have hmul := (div_lt_iff₀ hε).mp hrtL
            have hrew : ε * Real.sqrt (Real.log (X : ℝ)) = Real.sqrt (Real.log (X : ℝ)) * ε := mul_comm _ _
            linarith only [hmul, hrew, hC1d_pos]
          have hlip := gaussianCDF_lipschitz_one_rf (b + δ) (a - δ)
          rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono hord)), abs_of_nonneg (by linarith only [hord])] at hlip
          have h1a := (abs_le.mp hc1).2; have h2a := (abs_le.mp hc2).1
          linarith only [h1a, h2a, hlip, hba, hC_lt]
        · have h0 : probOddIcc X (fun N => (a - δ) * Real.sqrt c < syrWalkVal X m N ∧
              syrWalkVal X m N ≤ (b + δ) * Real.sqrt c) = 0 := by
            have : probOddIcc X (fun N => (a - δ) * Real.sqrt c < syrWalkVal X m N ∧
                syrWalkVal X m N ≤ (b + δ) * Real.sqrt c) = probOddIcc X (fun _ => False) := by
              apply probOddIcc_congr; intro N _; simp only [iff_false]; rintro ⟨h1, h2⟩
              have hlt := mul_lt_mul_of_pos_right (not_le.mp hord) (Real.sqrt_pos.mpr hc0); linarith only [h1, h2, hlt]
            rw [this]; unfold probOddIcc; simp
          linarith only [h0, hδ_pos, hε]
      have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
      have hΦ_le : gaussianCDF (b_up - 2 * (a - δ)) ≤ gaussianCDF (b - 2 * a) + 3 * δ := by
        have hmono := gaussianCDF_mono (show b_up - 2 * (a - δ) ≤ b - 2 * a + 3 * δ by linarith only [min_le_left (b + δ) (a - δ)])
        have hlip := gaussianCDF_lipschitz_one_rf (b - 2 * a + 3 * δ) (b - 2 * a)
        rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith only [hδ_pos]))),
          abs_of_nonneg (by linarith only [hδ_pos] : 0 ≤ (b - 2 * a + 3 * δ) - (b - 2 * a))] at hlip
        linarith only [hmono, hlip]
      dsimp only [m, b_up] at h1 hslab hΦ_le ⊢
      linarith only [h1, hslab, hdiff, hb3, hΦ_le, hδ_ε, hε]
    -- Lower bound!
    have hlo : gaussianCDF (b - 2 * a) - ε <
        probOddIcc X (fun N => (∃ j ≤ m, a * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ∧
          syrLogProcess X c N ≤ b * Real.sqrt c) := by
      have h1 : probOddIcc X (fun N => (∃ j ≤ m, (a + δ) * Real.sqrt c ≤ syrWalkVal X j N) ∧
            syrWalkVal X m N ≤ (b - δ) * Real.sqrt c) ≤
          probOddIcc X (fun N => (∃ j ≤ m, a * Real.sqrt c ≤ syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N) ∧
            syrLogProcess X c N ≤ b * Real.sqrt c) +
          probOddIcc X (fun N => ∃ j ≤ m, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|) := by
        refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
        intro N _ ⟨⟨j, hjm, hja⟩, hmb⟩
        by_cases hb : ∃ j' ≤ m, δ * Real.sqrt c < |syrLogProcess X ((j' : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j' N|
        · exact Or.inr hb
        · left; push Not at hb
          have hj1 := (abs_le.mp (hb j hjm)).1
          have hm2 := (abs_le.mp (hb m le_rfl)).2
          rw [hlog_c_eq N]
          exact ⟨⟨j, hjm, by linarith only [hja, hj1, add_mul a δ (Real.sqrt c)]⟩,
            by linarith only [hmb, hm2, sub_mul b δ (Real.sqrt c)]⟩
      have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
      have hlip := gaussianCDF_lipschitz_one_rf (b - 2 * a) ((b - δ) - 2 * (a + δ))
      rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith only [hδ_pos]))),
        abs_of_nonneg (by linarith only [hδ_pos] : 0 ≤ (b - 2 * a) - ((b - δ) - 2 * (a + δ)))] at hlip
      dsimp only [m] at h1 ⊢
      linarith only [h1, hdiff, hb2, hlip, hδ_ε, hε]
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith only [hlo], by linarith only [hup]⟩

/-- **Theorem 4.10 (`syracuse_two_sided_sup_clt`) — Unconditional Syracuse Two-Sided Supremum Brownian Law**:
For every `0 < c < 1 / log(4/3)` and every `z ≥ 0`,
`lim_{X → ∞} probOddIcc X (∀ j ≤ ⌊c log X⌋, |syrLogProcess X (j / log X) N| ≤ z √c) = bmSupCDF z`. -/
theorem syracuse_two_sided_sup_clt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N =>
        ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N| ≤ z * Real.sqrt c))
      Filter.atTop (nhds (bmSupCDF z)) := by
  have hpos_case : ∀ {u : ℝ}, 0 < u →
      Filter.Tendsto
        (fun X : ℕ => probOddIcc X (fun N =>
          ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N| ≤ u * Real.sqrt c))
        Filter.atTop (nhds (bmSupCDF u)) := by
    intro u hu
    rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (u / 2) (ε / 8)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_u : δ ≤ u / 2 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 8 := min_le_right _ _
    obtain ⟨X₁, _, hlog⟩ := probOddIcc_log_walk_sup_diff_rf hc0 hc1 (mul_pos hδ_pos (Real.sqrt_pos.mpr hc0)) (show 0 < ε / 4 by positivity)
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_two_sided_sup_clt_rf hc0 hc1 (show 0 ≤ u - δ by linarith))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (syracuse_walk_two_sided_sup_clt_rf hc0 hc1 (show 0 ≤ u + δ by linarith))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    have hdiff := hlog hX1
    have hup : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N| ≤ u * Real.sqrt c) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrWalkVal X j N| ≤ (u + δ) * Real.sqrt c) +
          probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
      intro N _ hN
      by_cases hb : ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|
      · exact Or.inr hb
      · left; push Not at hb; intro j hj
        have h1 := abs_le.mp (hb j hj); have h2 := abs_le.mp (hN j hj)
        exact abs_le.mpr ⟨by linarith [add_mul u δ (Real.sqrt c)], by linarith [add_mul u δ (Real.sqrt c)]⟩
    have hlo : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrWalkVal X j N| ≤ (u - δ) * Real.sqrt c) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N| ≤ u * Real.sqrt c) +
          probOddIcc X (fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
      intro N _ hN
      by_cases hb : ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, δ * Real.sqrt c < |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N - syrWalkVal X j N|
      · exact Or.inr hb
      · left; push Not at hb; intro j hj
        have h1 := abs_le.mp (hb j hj); have h2 := abs_le.mp (hN j hj)
        exact abs_le.mpr ⟨by linarith [sub_mul u δ (Real.sqrt c)], by linarith [sub_mul u δ (Real.sqrt c)]⟩
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    have hlip1 := bmSupCDF_lipschitz (le_of_lt hu) (by linarith : u ≤ u + δ)
    have hlip2 := bmSupCDF_lipschitz (show 0 ≤ u - δ by linarith) (by linarith : u - δ ≤ u)
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith [hlip2.2.1, hlip2.2.2], by linarith [hlip1.2.1, hlip1.2.2]⟩
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [bmSupCDF_nonpos le_rfl, Metric.tendsto_atTop]
    intro ε hε
    set u : ℝ := ε / 4
    have hu : 0 < u := by positivity
    obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hpos_case hu)) (ε / 4) (by positivity)
    refine ⟨X₀, fun X hX => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOddIcc_nonneg X _)]
    have hmono : probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N| ≤ 0 * Real.sqrt c) ≤
        probOddIcc X (fun N => ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |syrLogProcess X ((j : ℝ) / Real.log (X : ℝ)) N| ≤ u * Real.sqrt c) :=
      probOddIcc_mono X fun N _ hN j hj => le_trans (hN j hj) (by rw [zero_mul]; positivity)
    have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
    have hlip := bmSupCDF_lipschitz le_rfl (le_of_lt hu)
    rw [bmSupCDF_nonpos le_rfl, sub_zero, sub_zero] at hlip
    dsimp only [u] at hlip; linarith [hlip.2.1, hlip.2.2]
  · exact hpos_case hz_pos

end Tier3SyracuseExtremalLaws


/-! ## §5. Tier 3: Unconditional Compressed & Standard Collatz Extremal Laws on ALL `[1, X]` (`probIcc X`)

Extends the running-maximum, running-minimum, and two-sided supremum functional limit theorems
from Syracuse odd orbits (`oddIcc X`) to:
- **Compressed Collatz** (`compLogProcess`, horizon `0 < c_T < 2 / log(4/3)`, normalization `(log 3 / 2) √(log X)`), and
- **Standard Collatz** (`collatzLogProcess`, horizon `0 < c_C < 3 / log(4/3)`, normalization `(√2 log 6 / (3 √3)) √(log X)`),
across **ALL positive integers `n ∈ [1, X]` (`probIcc X`)**, via exact algebraic landmark cancellations,
Tier 2 modulus of continuity for the random landmark time-change, deterministic `k`-step log-Lipschitz bounds,
and fixed-`K₂` `2^v`-shell lifting. -/

section Tier3CompressedAndStandardCollatzLaws

/-- Detrended compressed-Collatz log-orbit process `B_X^{comp}(t; n)` (`0 < c_T < 2 / log(4/3)`). -/
noncomputable def compLogProcess (X : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  (Real.log (compIter ⌊t * Real.log (X : ℝ)⌋₊ n : ℝ) - Real.log (n : ℝ) +
    (⌊t * Real.log (X : ℝ)⌋₊ : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
    ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ)))

/-- Detrended standard-Collatz log-orbit process `B_X^{col}(t; n)` (`0 < c_C < 3 / log(4/3)`). -/
noncomputable def collatzLogProcess (X : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  (Real.log (collatzIter ⌊t * Real.log (X : ℝ)⌋₊ n : ℝ) - Real.log (n : ℝ) +
    (⌊t * Real.log (X : ℝ)⌋₊ : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
    ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ)))

/-! #### Deterministic Step-Lipschitz, `2^v`-Halving, and Exact Landmark Bounds -/

private theorem log_three_pos_rf : 0 < Real.log 3 := Real.log_pos (by norm_num)
private theorem log_six_pos_rf : 0 < Real.log 6 := Real.log_pos (by norm_num)

private theorem compIter_two_pow_mul_le_rf (M : ℕ) :
    ∀ {v r : ℕ}, r ≤ v → compIter r (2 ^ v * M) = 2 ^ (v - r) * M := by
  intro v r; induction r generalizing v with
  | zero => intro _; simp [compIter_zero]
  | succ r ih =>
      intro hr
      have hv1 : 1 ≤ v := by omega
      have hpow : 2 ^ v * M = 2 * (2 ^ (v - 1) * M) := by
        calc 2 ^ v * M = 2 ^ ((v - 1) + 1) * M := by rw [Nat.sub_add_cancel hv1]
          _ = 2 * (2 ^ (v - 1) * M) := by rw [pow_succ', mul_assoc]
      rw [compIter_succ, hpow, compStep_even (Nat.mul_mod_right 2 _), Nat.mul_div_cancel_left _ (by norm_num),
        ih (by omega), show v - 1 - r = v - (r + 1) by omega]

private theorem collatzIter_two_pow_mul_le_rf (M : ℕ) :
    ∀ {v r : ℕ}, r ≤ v → collatzIter r (2 ^ v * M) = 2 ^ (v - r) * M := by
  intro v r; induction r generalizing v with
  | zero => intro _; simp [collatzIter_zero]
  | succ r ih =>
      intro hr
      have hv1 : 1 ≤ v := by omega
      have hpow : 2 ^ v * M = 2 * (2 ^ (v - 1) * M) := by
        calc 2 ^ v * M = 2 ^ ((v - 1) + 1) * M := by rw [Nat.sub_add_cancel hv1]
          _ = 2 * (2 ^ (v - 1) * M) := by rw [pow_succ', mul_assoc]
      rw [collatzIter_succ, hpow, collatzStep_even (Nat.mul_mod_right 2 _), Nat.mul_div_cancel_left _ (by norm_num),
        ih (by omega), show v - 1 - r = v - (r + 1) by omega]

private theorem compIter_log_step_bound_rf {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, 1 ≤ compIter k m ∧ |Real.log (compIter k m : ℝ) - Real.log (m : ℝ)| ≤ (k : ℝ) * Real.log 2 := by
  have h1step : ∀ {n : ℕ}, 1 ≤ n →
      1 ≤ compStep n ∧ |Real.log (compStep n : ℝ) - Real.log (n : ℝ)| ≤ Real.log 2 := by
    intro n hn
    have hpos : 1 ≤ compStep n := compStep_pos hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hstep_pos : (0 : ℝ) < (compStep n : ℝ) := Nat.cast_pos.mpr hpos
    have hbounds : (n : ℝ) / 2 ≤ (compStep n : ℝ) ∧ (compStep n : ℝ) ≤ 2 * (n : ℝ) := by
      rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · rw [compStep_even hev]
        have h2 : 2 * (n / 2) = n := by omega
        have h2R : 2 * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h2
        exact ⟨by linarith only [h2R], by linarith only [h2R, hn_pos]⟩
      · rw [compStep_odd hodd]
        have h2 : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
        have h2R : 2 * (((3 * n + 1) / 2 : ℕ) : ℝ) = 3 * (n : ℝ) + 1 := by exact_mod_cast h2
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        exact ⟨by linarith only [h2R, hn1], by linarith only [h2R, hn1]⟩
    refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hlog := Real.log_le_log (by positivity) hbounds.1
      rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at hlog
      linarith only [hlog]
    · have hlog := Real.log_le_log hstep_pos hbounds.2
      rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at hlog
      linarith only [hlog]
  intro k; induction k with
  | zero => simp [compIter_zero, hm]
  | succ k ih =>
      rcases ih with ⟨hpos_k, hlog_k⟩
      rcases h1step hpos_k with ⟨hpos_s, hlog_s⟩
      rw [compIter_succ']
      refine ⟨hpos_s, ?_⟩
      have htri := abs_sub_le (Real.log (compStep (compIter k m) : ℝ)) (Real.log (compIter k m : ℝ)) (Real.log (m : ℝ))
      push_cast; linarith only [htri, hlog_s, hlog_k]

private theorem collatzIter_log_step_bound_rf {m : ℕ} (hm : 1 ≤ m) :
    ∀ k : ℕ, 1 ≤ collatzIter k m ∧ |Real.log (collatzIter k m : ℝ) - Real.log (m : ℝ)| ≤ 2 * (k : ℝ) * Real.log 2 := by
  have h1step : ∀ {n : ℕ}, 1 ≤ n →
      1 ≤ collatzStep n ∧ |Real.log (collatzStep n : ℝ) - Real.log (n : ℝ)| ≤ 2 * Real.log 2 := by
    intro n hn
    have hpos : 1 ≤ collatzStep n := collatzStep_pos hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hstep_pos : (0 : ℝ) < (collatzStep n : ℝ) := Nat.cast_pos.mpr hpos
    have hbounds : (n : ℝ) / 2 ≤ (collatzStep n : ℝ) ∧ (collatzStep n : ℝ) ≤ 4 * (n : ℝ) := by
      rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
      · rw [collatzStep_even hev]
        have h2 : 2 * (n / 2) = n := by omega
        have h2R : 2 * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h2
        exact ⟨by linarith only [h2R], by linarith only [h2R, hn_pos]⟩
      · rw [collatzStep_odd hodd]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        push_cast; exact ⟨by linarith only [hn1], by linarith only [hn1]⟩
    refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hlog := Real.log_le_log (by positivity) hbounds.1
      rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at hlog
      linarith only [hlog, log_two_pos_rf]
    · have hlog := Real.log_le_log hstep_pos hbounds.2
      rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
      push_cast at hlog; linarith only [hlog]
  intro k; induction k with
  | zero => simp [collatzIter_zero, hm]
  | succ k ih =>
      rcases ih with ⟨hpos_k, hlog_k⟩
      rcases h1step hpos_k with ⟨hpos_s, hlog_s⟩
      rw [collatzIter_succ']
      refine ⟨hpos_s, ?_⟩
      have htri := abs_sub_le (Real.log (collatzStep (collatzIter k m) : ℝ)) (Real.log (collatzIter k m : ℝ)) (Real.log (m : ℝ))
      push_cast; linarith only [htri, hlog_s, hlog_k]

private theorem comp_between_landmarks_rf {X N j r : ℕ} (hX2 : 2 ≤ X) (hodd : Odd N)
    (hlo : (syracuseVals j N).sum ≤ r) (hhi : r ≤ (syracuseVals (j + 1) N).sum) :
    |compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 2 * syrWalkVal X j N| ≤
      (|Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| +
        2 * (syracuseVal (syracuseIter j N) : ℝ) * Real.log 2) /
      ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) := by
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hden_pos : 0 < (Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ)) :=
    mul_pos (div_pos log_three_pos_rf (by norm_num)) (Real.sqrt_pos.mpr hL_pos)
  set S_j : ℕ := (syracuseVals j N).sum
  set v_j : ℕ := syracuseVal (syracuseIter j N)
  have hS_succ : (syracuseVals (j + 1) N).sum = S_j + v_j := syracuseVals_sum_succ j N
  set t : ℕ := r - S_j
  have ht_le : t ≤ v_j := by omega
  have hcomp_eq : compIter r N = compIter t (syracuseIter j N) := by
    rw [show r = t + S_j by omega, compIter_add, compIter_syracuseVals_eq (Nat.odd_iff.mp hodd) j]
  have hlog_step := (compIter_log_step_bound_rf (syracuseIter_pos_of_odd (k := j) hodd) t).2
  rw [← hcomp_eq] at hlog_step
  set Δ : ℝ := Real.log (syracuseIter j N : ℝ) -
    (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - (S_j : ℝ) * Real.log 2)
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hrt2 : Real.sqrt (2 * Real.log (X : ℝ)) = Real.sqrt 2 * Real.sqrt (Real.log (X : ℝ)) :=
    Real.sqrt_mul (by norm_num) _
  have hwalk_eq : Real.sqrt 2 * syrWalkVal X j N =
      ((Real.log 3 / 2) * (2 * (j : ℝ) - (S_j : ℝ))) / ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) := by
    unfold syrWalkVal; rw [hrt2]; dsimp only [S_j]
    have hne1 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hne2 : Real.log 3 ≠ 0 := ne_of_gt log_three_pos_rf
    have hne3 : Real.sqrt (Real.log (X : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL_pos)
    field_simp [hne1, hne2, hne3]
  have hdiff_eq : compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 2 * syrWalkVal X j N =
      ((Real.log (compIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)) +
        ((t : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) + Δ) /
      ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) := by
    unfold compLogProcess
    rw [floor_div_log_mul_log_rf hX2 r, hwalk_eq, ← sub_div]
    congr 1
    have hr_eq : (r : ℝ) = (S_j : ℝ) + (t : ℝ) := by exact_mod_cast (show r = S_j + t by omega)
    dsimp only [Δ]; rw [hr_eq, hlog43]; ring
  rw [hdiff_eq, abs_div, abs_of_pos hden_pos]
  apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
  have ht_le_R : (t : ℝ) ≤ (v_j : ℝ) := Nat.cast_le.mpr ht_le
  have hdrift_le : |(t : ℝ) * (Real.log (4 / 3 : ℝ) / 2)| ≤ (v_j : ℝ) * Real.log 2 := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg t) (div_nonneg (le_of_lt log_four_thirds_pos_rf) (by norm_num)))]
    have h1 : Real.log (4 / 3 : ℝ) / 2 ≤ Real.log 2 := by rw [hlog43]; linarith only [log_three_pos_rf]
    exact mul_le_mul ht_le_R h1 (div_nonneg (le_of_lt log_four_thirds_pos_rf) (by norm_num)) (Nat.cast_nonneg v_j)
  have hstep_le : |Real.log (compIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)| ≤ (v_j : ℝ) * Real.log 2 :=
    le_trans hlog_step (mul_le_mul_of_nonneg_right ht_le_R (le_of_lt log_two_pos_rf))
  have htri1 := abs_add_le ((Real.log (compIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)) + (t : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) Δ
  have htri2 := abs_add_le (Real.log (compIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)) ((t : ℝ) * (Real.log (4 / 3 : ℝ) / 2))
  linarith only [htri1, htri2, hstep_le, hdrift_le]

private theorem collatz_between_landmarks_rf {X N j r : ℕ} (hX2 : 2 ≤ X) (hodd : Odd N)
    (hlo : j + (syracuseVals j N).sum ≤ r) (hhi : r ≤ (j + 1) + (syracuseVals (j + 1) N).sum) :
    |collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 3 * syrWalkVal X j N| ≤
      (|Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| +
        3 * ((syracuseVal (syracuseIter j N) : ℝ) + 1) * Real.log 2) /
      ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ))) := by
  have hL_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hden_pos : 0 < (Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ)) := by
    have := log_six_pos_rf; positivity
  set S_j : ℕ := (syracuseVals j N).sum
  set v_j : ℕ := syracuseVal (syracuseIter j N)
  have hS_succ : (syracuseVals (j + 1) N).sum = S_j + v_j := syracuseVals_sum_succ j N
  set t : ℕ := r - (j + S_j)
  have ht_le : t ≤ v_j + 1 := by omega
  have hcol_eq : collatzIter r N = collatzIter t (syracuseIter j N) := by
    rw [show r = t + (j + S_j) by omega, collatzIter_add, collatzIter_syracuseVals_eq (Nat.odd_iff.mp hodd) j]
  have hlog_step := (collatzIter_log_step_bound_rf (syracuseIter_pos_of_odd (k := j) hodd) t).2
  rw [← hcol_eq] at hlog_step
  set Δ : ℝ := Real.log (syracuseIter j N : ℝ) -
    (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - (S_j : ℝ) * Real.log 2)
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hrt2 : Real.sqrt (2 * Real.log (X : ℝ)) = Real.sqrt 2 * Real.sqrt (Real.log (X : ℝ)) :=
    Real.sqrt_mul (by norm_num) _
  have hwalk_eq : Real.sqrt 3 * syrWalkVal X j N =
      ((Real.log 6 / 3) * (2 * (j : ℝ) - (S_j : ℝ))) /
        ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ))) := by
    unfold syrWalkVal; rw [hrt2]; dsimp only [S_j]
    have hne1 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hne2 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hne3 : Real.log 6 ≠ 0 := ne_of_gt log_six_pos_rf
    have hne4 : Real.sqrt (Real.log (X : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL_pos)
    field_simp [hne1, hne2, hne3, hne4]
  have hdiff_eq : collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 3 * syrWalkVal X j N =
      ((Real.log (collatzIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)) +
        ((t : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) + Δ) /
      ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ))) := by
    unfold collatzLogProcess
    rw [floor_div_log_mul_log_rf hX2 r, hwalk_eq, ← sub_div]
    congr 1
    have hr_eq : (r : ℝ) = (j : ℝ) + (S_j : ℝ) + (t : ℝ) := by exact_mod_cast (show r = j + S_j + t by omega)
    dsimp only [Δ]; rw [hr_eq, hlog43, hlog6]; ring
  rw [hdiff_eq, abs_div, abs_of_pos hden_pos]
  apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
  have ht_le_R : (t : ℝ) ≤ (v_j : ℝ) + 1 := by exact_mod_cast ht_le
  have hdrift_le : |(t : ℝ) * (Real.log (4 / 3 : ℝ) / 3)| ≤ ((v_j : ℝ) + 1) * Real.log 2 := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg t) (div_nonneg (le_of_lt log_four_thirds_pos_rf) (by norm_num)))]
    have h1 : Real.log (4 / 3 : ℝ) / 3 ≤ Real.log 2 := by rw [hlog43]; linarith only [log_two_pos_rf, log_three_pos_rf]
    exact mul_le_mul ht_le_R h1 (div_nonneg (le_of_lt log_four_thirds_pos_rf) (by norm_num)) (by positivity)
  have hstep_le : |Real.log (collatzIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)| ≤ 2 * ((v_j : ℝ) + 1) * Real.log 2 := by
    have h1 : 2 * (t : ℝ) * Real.log 2 ≤ 2 * ((v_j : ℝ) + 1) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_right ht_le_R (le_of_lt log_two_pos_rf); linarith only [this]
    exact le_trans hlog_step h1
  have htri1 := abs_add_le ((Real.log (collatzIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)) + (t : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) Δ
  have htri2 := abs_add_le (Real.log (collatzIter r N : ℝ) - Real.log (syracuseIter j N : ℝ)) ((t : ℝ) * (Real.log (4 / 3 : ℝ) / 3))
  linarith only [htri1, htri2, hstep_le, hdrift_le]

/-! #### Unified Syracuse Good Event & Universal Hausdorff-Coupling Transfer -/

/-- Good Syracuse path event on `[0, ⌊c_+ log X⌋₊]`: uniform linearization `|Δ_j| ≤ 1`,
sup-deviation `|2j - S_j| ≤ M_dev √(log X)`, and `h_K`-mesh modulus of continuity `< η`. -/
private theorem syr_good_event_for_transfer_rf {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    let c_p := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
    ∃ (M_dev : ℝ) (K X₀ : ℕ), 1 ≤ M_dev ∧ 1 ≤ K ∧ 2 ≤ X₀ ∧
      ∀ {X : ℕ}, X₀ ≤ X →
        let L := Real.log (X : ℝ)
        let m_p := ⌊c_p * L⌋₊
        let h_K := ⌊(c_p / (K : ℝ)) * L⌋₊
        1 ≤ h_K ∧ ⌊c * L⌋₊ + 2 ≤ m_p ∧
        4 * M_dev * Real.sqrt L + 10 ≤ (h_K : ℝ) ∧
        4 * M_dev * Real.sqrt L + 10 ≤ (c_p - c) * L ∧
        probOddIcc X (fun N =>
          ¬ ((∀ j ≤ m_p, |Real.log (syracuseIter j N : ℝ) -
                (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| ≤ 1) ∧
             (∀ j ≤ m_p, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ M_dev * Real.sqrt L) ∧
             (∀ i j : ℕ, i ≤ m_p → j ≤ m_p → Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ h_K →
               |syrWalkVal X i N - syrWalkVal X j N| < η))) < ε := by
  set c_p : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcp0 : 0 < c_p := by dsimp only [c_p]; linarith only [hc0, hc1]
  have hcp1 : c_p < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_p]; linarith only [hc1]
  have hgap_c : 0 < c_p - c := by dsimp only [c_p]; linarith only [hc1]
  obtain ⟨K_log, hKlog_pos, hlog⟩ := probOddIcc_log_orbit_approx 1 le_rfl hcp0 hcp1
  obtain ⟨C_s, c₁, hCs_pos, hc₁_pos, hsup⟩ := collatz_sup_dev_tail hcp0 hcp1 1 le_rfl
  obtain ⟨C_t, hCt_pos, htight⟩ := collatz_donsker_tightness_walk hcp0 hcp1 1 le_rfl
  -- Choose `M₀ ≥ 1` so `C_s * exp(-c₁ M₀^2) < ε / 6`!
  set M₀ : ℝ := max 1 (Real.sqrt (Real.log (12 * C_s / ε + 2) / c₁) + 1)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := by linarith only [hM₀_ge1]
  have hsup_exp_lt : C_s * Real.exp (-c₁ * M₀ ^ 2) < ε / 6 := by
    have h1 : Real.sqrt (Real.log (12 * C_s / ε + 2) / c₁) < M₀ := by
      have := le_max_right (1 : ℝ) (Real.sqrt (Real.log (12 * C_s / ε + 2) / c₁) + 1); linarith only [this]
    have hlog_nn : 0 ≤ Real.log (12 * C_s / ε + 2) :=
      Real.log_nonneg (by have : 0 < 12 * C_s / ε := (by positivity); linarith)
    have hsq : Real.log (12 * C_s / ε + 2) / c₁ ≤ M₀ ^ 2 := by
      calc Real.log (12 * C_s / ε + 2) / c₁ = (Real.sqrt (Real.log (12 * C_s / ε + 2) / c₁)) ^ 2 :=
            (Real.sq_sqrt (div_nonneg hlog_nn (le_of_lt hc₁_pos))).symm
        _ ≤ M₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_of_lt h1) 2
    have hmul : Real.log (12 * C_s / ε + 2) ≤ c₁ * M₀ ^ 2 := by
      have := (div_le_iff₀ hc₁_pos).mp hsq; linarith only [this, mul_comm (M₀ ^ 2) c₁]
    have hexp : Real.exp (-c₁ * M₀ ^ 2) ≤ 1 / (12 * C_s / ε + 2) := by
      calc Real.exp (-c₁ * M₀ ^ 2) ≤ Real.exp (-Real.log (12 * C_s / ε + 2)) := Real.exp_le_exp.mpr (by linarith only [hmul])
        _ = 1 / (12 * C_s / ε + 2) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    have hlt : C_s * (1 / (12 * C_s / ε + 2)) < ε / 6 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hrew : ε * (12 * C_s / ε + 2) = 12 * C_s + 2 * ε := by field_simp [ne_of_gt hε]
      linarith only [hrew, hCs_pos, hε]
    have hstep := mul_le_mul_of_nonneg_left hexp (le_of_lt hCs_pos)
    linarith only [hstep, hlt]
  set M_dev : ℝ := M₀ / Real.log 2 + 2
  have hMdev_ge1 : 1 ≤ M_dev := by dsimp only [M_dev]; linarith only [div_pos hM₀_pos log_two_pos_rf]
  -- Choose `K ≥ K_min(c_p)` so `12 K exp(-α_t K) < ε / 6`!
  set α_t : ℝ := η ^ 2 / (972 * c_p)
  have hαt_pos : 0 < α_t := by dsimp only [α_t]; positivity
  set K_min : ℕ := ⌈25 * c_p * Real.log 2 / (1 - c_p * Real.log (4 / 3 : ℝ))⌉₊ + 2
  set K : ℕ := max K_min (⌈144 / (α_t ^ 2 * ε)⌉₊ + 2)
  have hK_ge_min : K_min ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  -- Threshold `L_thr` for all asymptotic inequalities!
  set L_thr : ℝ := max (max (max (max 4 (M₀ ^ 2 + 1)) (max (6 * K_log / ε + 2) (12 * C_s / ε + 2)))
    (max (12 * C_t * (K : ℝ) / ε + 2) (((54 * α_t * (K : ℝ)) / η) ^ 2 + 2)))
    (max (((2 * (K : ℝ) / c_p) * (4 * M_dev + 12)) ^ 2 + 4) (((4 * M_dev + 16) / (c_p - c)) ^ 2 + 4))
  set X₀ : ℕ := ⌈Real.exp L_thr⌉₊ + 2
  refine ⟨M_dev, K, X₀, hMdev_ge1, hK1, by omega, fun {X} hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L_thr ≤ L := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_ge4 : 4 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge)))
  have hL_pos : 0 < L := by linarith only [hL_ge4]
  have hrtL_ge1 : 1 ≤ Real.sqrt L := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ L by linarith only [hL_ge4]); rwa [Real.sqrt_one] at this
  have hrtL_le_L : Real.sqrt L ≤ L := by
    have h1 : Real.sqrt L * 1 ≤ Real.sqrt L * Real.sqrt L := mul_le_mul_of_nonneg_left hrtL_ge1 (Real.sqrt_nonneg L)
    rwa [mul_one, Real.mul_self_sqrt (le_of_lt hL_pos)] at h1
  set m_p : ℕ := ⌊c_p * L⌋₊
  set h_K : ℕ := ⌊(c_p / (K : ℝ)) * L⌋₊
  -- Geometric inequalities on `h_K` and `m_p`!
  have h_geom1 : 4 * M_dev * Real.sqrt L + 10 ≤ (h_K : ℝ) := by
    have h1 : ((2 * (K : ℝ) / c_p) * (4 * M_dev + 12)) ^ 2 + 4 ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge)
    have h2 : (2 * (K : ℝ) / c_p) * (4 * M_dev + 12) ≤ Real.sqrt L := by
      have := Real.sqrt_le_sqrt (show ((2 * (K : ℝ) / c_p) * (4 * M_dev + 12)) ^ 2 ≤ L by linarith only [h1])
      rwa [Real.sqrt_sq (by positivity)] at this
    have h3 : 4 * M_dev + 12 ≤ (c_p / (2 * (K : ℝ))) * Real.sqrt L := by
      have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ c_p / (2 * (K : ℝ)) by positivity)
      have hrew : (c_p / (2 * (K : ℝ))) * ((2 * (K : ℝ) / c_p) * (4 * M_dev + 12)) = 4 * M_dev + 12 := by
        field_simp [ne_of_gt hcp0, ne_of_gt hK_pos]
      linarith only [hm, hrew]
    have h4 : (4 * M_dev + 12) * Real.sqrt L ≤ (c_p / (2 * (K : ℝ))) * L := by
      have hm := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg L)
      rwa [mul_assoc, Real.mul_self_sqrt (le_of_lt hL_pos)] at hm
    have hlt := Nat.lt_floor_add_one ((c_p / (K : ℝ)) * L)
    have hhalf : (c_p / (2 * (K : ℝ))) * L = ((c_p / (K : ℝ)) * L) / 2 := by ring
    have hge2 : 12 ≤ (c_p / (2 * (K : ℝ))) * L := by
      have h5 : (4 * M_dev + 12) * 1 ≤ (4 * M_dev + 12) * Real.sqrt L :=
        mul_le_mul_of_nonneg_left hrtL_ge1 (by positivity)
      linarith only [h4, h5, hMdev_ge1]
    dsimp only [h_K]
    have h12 : 10 + 1 ≤ 12 * Real.sqrt L := by linarith only [hrtL_ge1]
    linarith only [h4, hlt, hhalf, hge2, h12, show (4 * M_dev + 12) * Real.sqrt L = 4 * M_dev * Real.sqrt L + 12 * Real.sqrt L by ring]
  have hhK1 : 1 ≤ h_K := by
    have : (1 : ℝ) ≤ (h_K : ℝ) := by linarith only [h_geom1, show 0 ≤ 4 * M_dev * Real.sqrt L by positivity]
    exact_mod_cast this
  have h_geom2 : 4 * M_dev * Real.sqrt L + 10 ≤ (c_p - c) * L := by
    have h1 : ((4 * M_dev + 16) / (c_p - c)) ^ 2 + 4 ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge)
    have h2 : (4 * M_dev + 16) / (c_p - c) ≤ Real.sqrt L := by
      have := Real.sqrt_le_sqrt (show ((4 * M_dev + 16) / (c_p - c)) ^ 2 ≤ L by linarith only [h1])
      rwa [Real.sqrt_sq (by positivity)] at this
    have h3 : 4 * M_dev + 16 ≤ (c_p - c) * Real.sqrt L := by
      have := (div_le_iff₀ hgap_c).mp h2; linarith only [this, mul_comm (Real.sqrt L) (c_p - c)]
    have h4 : (4 * M_dev + 16) * Real.sqrt L ≤ (c_p - c) * L := by
      have hm := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg L)
      rwa [mul_assoc, Real.mul_self_sqrt (le_of_lt hL_pos)] at hm
    have h16 : 10 ≤ 16 * Real.sqrt L := by linarith only [hrtL_ge1]
    linarith only [h4, h16, show (4 * M_dev + 16) * Real.sqrt L = 4 * M_dev * Real.sqrt L + 16 * Real.sqrt L by ring]
  have hmp_ge : ⌊c * L⌋₊ + 2 ≤ m_p := by
    have hlt := Nat.lt_floor_add_one (c_p * L)
    have hfl := Nat.floor_le (show 0 ≤ c * L by positivity)
    have hR : ((⌊c * L⌋₊ + 2 : ℕ) : ℝ) < (m_p : ℝ) + 1 := by
      push_cast; dsimp only [m_p]
      linarith only [hlt, hfl, h_geom2, show 0 ≤ 4 * M_dev * Real.sqrt L by positivity]
    have hnat : ⌊c * L⌋₊ + 2 < m_p + 1 := by exact_mod_cast hR
    omega
  refine ⟨hhK1, hmp_ge, h_geom1, h_geom2, ?_⟩
  -- Bound the 3 bad events by `< ε / 3` each!
  set B1 : ℕ → Prop := fun N => ∃ j ≤ m_p,
    1 < |Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)|
  set B2 : ℕ → Prop := fun N => ∃ j ≤ m_p,
    M₀ * Real.sqrt L < |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|
  set B3 : ℕ → Prop := fun N => ∃ i j : ℕ, i ≤ m_p ∧ j ≤ m_p ∧
    Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ h_K ∧ η ≤ |syrWalkVal X i N - syrWalkVal X j N|
  have hB1_lt : probOddIcc X B1 < ε / 3 := by
    have hsub : probOddIcc X B1 ≤ probOddIcc X (fun N => ∃ j ≤ m_p,
        (X : ℝ) ^ (-((1 - c_p * Real.log (4 / 3 : ℝ)) / 4)) <
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
      apply probOddIcc_mono; intro N hN ⟨j, hjm, hgt⟩
      have hodd : Odd N := (Finset.mem_filter.mp hN).2
      have hnn : 0 ≤ Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) := by
        linarith [log_syracuseIter_ge_linear (k := j) hodd]
      rw [abs_of_nonneg hnn] at hgt
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      have hε_pos : 0 < 1 - c_p * Real.log (4 / 3 : ℝ) := by
        have := (lt_div_iff₀ log_four_thirds_pos_rf).mp hcp1; linarith only [this]
      have hrp : (X : ℝ) ^ (-((1 - c_p * Real.log (4 / 3 : ℝ)) / 4)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith only [hε_pos])
      exact ⟨j, hjm, lt_of_le_of_lt hrp hgt⟩
    have hbd := hlog hX2 le_rfl
    have hbd' : probOddIcc X (fun N => ∃ j ≤ m_p,
        (X : ℝ) ^ (-((1 - c_p * Real.log (4 / 3 : ℝ)) / 4)) <
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
        K_log / L := by
      have hinv : L ^ (-(1 : ℝ)) = 1 / L := by rw [Real.rpow_neg_one, one_div]
      dsimp only [m_p, L] at hinv ⊢
      simpa only [Nat.cast_one, hinv, mul_one_div] using hbd
    have hlt : K_log / L < ε / 3 := by
      rw [div_lt_div_iff₀ hL_pos (by norm_num)]
      have h1 : 6 * K_log / ε + 2 ≤ L :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge)))
      have h2 := (div_lt_iff₀ hε).mp (show 6 * K_log / ε < L by linarith only [h1])
      have hrew : ε * L = L * ε := mul_comm _ _
      linarith only [h2, hrew, hKlog_pos]
    linarith only [hsub, hbd', hlt]
  have hB2_lt : probOddIcc X B2 < ε / 3 := by
    have hsub : probOddIcc X B2 ≤ probOddIcc X (fun N => ∃ j ≤ m_p,
        M₀ * Real.sqrt L ≤ |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|) :=
      probOddIcc_mono X fun N _ ⟨j, hjm, hgt⟩ => ⟨j, hjm, le_of_lt hgt⟩
    have hbd := hsup hX2 hM₀_pos
    have hM₀_le_rt : M₀ ≤ Real.sqrt L := by
      have h1 : M₀ ^ 2 + 1 ≤ L :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge)))
      have := Real.sqrt_le_sqrt (show M₀ ^ 2 ≤ L by linarith only [h1]); rwa [Real.sqrt_sq (le_of_lt hM₀_pos)] at this
    have hmin_eq : min (M₀ ^ 2) (M₀ * Real.sqrt L) = M₀ ^ 2 :=
      min_eq_left (by rw [sq]; exact mul_le_mul_of_nonneg_left hM₀_le_rt (le_of_lt hM₀_pos))
    have hinv : L ^ (-(1 : ℝ)) = 1 / L := by rw [Real.rpow_neg_one, one_div]
    have hbd' : probOddIcc X (fun N => ∃ j ≤ m_p,
        M₀ * Real.sqrt L ≤ |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|) ≤
        C_s * Real.exp (-c₁ * M₀ ^ 2) + C_s / L := by
      rw [hmin_eq] at hbd
      have hcast : C_s * (Real.exp (-c₁ * M₀ ^ 2) + L ^ (-(1 : ℝ))) = C_s * Real.exp (-c₁ * M₀ ^ 2) + C_s / L := by
        rw [hinv]; ring
      dsimp only [m_p, L] at hcast ⊢
      simpa only [Nat.cast_one, hcast] using hbd
    have hpoly : C_s / L < ε / 6 := by
      rw [div_lt_div_iff₀ hL_pos (by norm_num)]
      have h1 : 12 * C_s / ε + 2 ≤ L :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge)))
      have h2 := (div_lt_iff₀ hε).mp (show 12 * C_s / ε < L by linarith only [h1])
      have hrew : ε * L = L * ε := mul_comm _ _
      linarith only [h2, hrew, hCs_pos]
    linarith only [hsub, hbd', hsup_exp_lt, hpoly]
  have hB3_lt : probOddIcc X B3 < ε / 3 := by
    have ht := htight hX2 hK_ge_min hη
    have hmin_eq : min (η ^ 2 * (K : ℝ) / (972 * c_p)) (η * Real.sqrt L / 54) = α_t * (K : ℝ) := by
      have hleft : η ^ 2 * (K : ℝ) / (972 * c_p) = α_t * (K : ℝ) := by dsimp only [α_t]; ring
      rw [hleft, min_eq_left_iff]
      have h1 : ((54 * α_t * (K : ℝ)) / η) ^ 2 + 2 ≤ L :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge))
      have h2 := Real.sqrt_le_sqrt (show ((54 * α_t * (K : ℝ)) / η) ^ 2 ≤ L by linarith only [h1])
      rw [Real.sqrt_sq (by positivity)] at h2
      have h3 := (div_le_iff₀ hη).mp h2
      have hrew : η * Real.sqrt L = Real.sqrt L * η := mul_comm _ _
      linarith only [h3, hrew]
    have hexp_lt : 12 * (K : ℝ) * Real.exp (-(α_t * (K : ℝ))) < ε / 6 := by
      have h1 := exp_neg_le_two_div_sq_rf (mul_pos hαt_pos hK_pos)
      have h2 : 12 * (K : ℝ) * (2 / (α_t * (K : ℝ)) ^ 2) = 24 / (α_t ^ 2 * (K : ℝ)) := by
        field_simp [ne_of_gt hαt_pos, ne_of_gt hK_pos]; ring
      have hK_gt : 144 / (α_t ^ 2 * ε) < (K : ℝ) := by
        have hle : ⌈144 / (α_t ^ 2 * ε)⌉₊ + 2 ≤ K := le_max_right _ _
        have hc := Nat.le_ceil (144 / (α_t ^ 2 * ε))
        have hR : (⌈144 / (α_t ^ 2 * ε)⌉₊ : ℝ) + 2 ≤ (K : ℝ) := by exact_mod_cast hle
        linarith only [hc, hR]
      have h3 : 24 / (α_t ^ 2 * (K : ℝ)) < ε / 6 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hmul := (div_lt_iff₀ (show 0 < α_t ^ 2 * ε by positivity)).mp hK_gt
        have hrew : ε * (α_t ^ 2 * (K : ℝ)) = (K : ℝ) * (α_t ^ 2 * ε) := by ring
        linarith only [hmul, hrew]
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * (K : ℝ) by positivity)
      linarith only [h4, h2, h3]
    have hpoly_lt : C_t * (K : ℝ) * L ^ (-(1 : ℝ)) < ε / 6 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_div_iff₀ hL_pos (by norm_num)]
      have h1 : 12 * C_t * (K : ℝ) / ε + 2 ≤ L :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge))
      have h2 := (div_lt_iff₀ hε).mp (show 12 * C_t * (K : ℝ) / ε < L by linarith only [h1])
      have hrew : ε * L = L * ε := mul_comm _ _
      have hnn : 0 < C_t * (K : ℝ) := mul_pos hCt_pos hK_pos
      linarith only [h2, hrew, hnn]
    rw [hmin_eq] at ht
    have ht' : probOddIcc X B3 ≤ 12 * (K : ℝ) * Real.exp (-(α_t * (K : ℝ))) + C_t * (K : ℝ) * L ^ (-(1 : ℝ)) := by
      dsimp only [B3, m_p, h_K, syrWalkVal, L]
      simpa only [Nat.cast_one] using ht
    linarith only [ht', hexp_lt, hpoly_lt]
  -- Combine `¬ Good ⊆ B1 ∪ B2 ∪ B3`!
  have hsub_all : probOddIcc X (fun N =>
      ¬ ((∀ j ≤ m_p, |Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| ≤ 1) ∧
         (∀ j ≤ m_p, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ M_dev * Real.sqrt L) ∧
         (∀ i j : ℕ, i ≤ m_p → j ≤ m_p → Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ h_K →
           |syrWalkVal X i N - syrWalkVal X j N| < η))) ≤
      probOddIcc X B1 + probOddIcc X B2 + probOddIcc X B3 := by
    have h1 : probOddIcc X (fun N =>
        ¬ ((∀ j ≤ m_p, |Real.log (syracuseIter j N : ℝ) -
              (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| ≤ 1) ∧
           (∀ j ≤ m_p, |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ M_dev * Real.sqrt L) ∧
           (∀ i j : ℕ, i ≤ m_p → j ≤ m_p → Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ h_K →
             |syrWalkVal X i N - syrWalkVal X j N| < η))) ≤
        probOddIcc X (fun N => (B1 N ∨ B2 N) ∨ B3 N) := by
      apply probOddIcc_mono; intro N _ hnot
      by_cases h1 : B1 N
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : B2 N
        · exact Or.inl (Or.inr h2)
        · by_cases h3 : B3 N
          · exact Or.inr h3
          · exfalso; apply hnot
            dsimp only [B1, B2, B3] at h1 h2 h3; push Not at h1 h2 h3
            refine ⟨h1, fun j hjm => ?_, h3⟩
            have hΔ := h1 j hjm
            have hdev := h2 j hjm
            have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
              rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
            have hident : (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) * Real.log 2 =
                (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) -
                (Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
              rw [hlog43]; ring
            have hmul_le : |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| * Real.log 2 ≤ M₀ * Real.sqrt L + 1 := by
              rw [← abs_of_pos log_two_pos_rf, ← abs_mul, hident]
              have htri := abs_sub
                (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ))
                (Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))
              linarith only [htri, hdev, hΔ]
            have hdiv : |2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)| ≤ (M₀ * Real.sqrt L + 1) / Real.log 2 :=
              (le_div_iff₀ log_two_pos_rf).mpr hmul_le
            have h1_le : 1 / Real.log 2 ≤ 2 * Real.sqrt L := by
              have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
                have := Real.log_two_gt_d9; linarith only [this]
              have hinv2 : 1 / Real.log 2 < 2 := by rw [div_lt_iff₀ log_two_pos_rf]; linarith only [hlog2_gt]
              linarith only [hinv2, hrtL_ge1]
            have hrew : (M₀ * Real.sqrt L + 1) / Real.log 2 = (M₀ / Real.log 2) * Real.sqrt L + 1 / Real.log 2 := by ring
            have hrew2 : M_dev * Real.sqrt L = (M₀ / Real.log 2) * Real.sqrt L + 2 * Real.sqrt L := by dsimp only [M_dev]; ring
            linarith only [hdiv, hrew, h1_le, hrew2]
    have hu1 := probOddIcc_union_le_rf X (fun N => B1 N ∨ B2 N) B3
    have hu2 := probOddIcc_union_le_rf X B1 B2
    linarith only [h1, hu1, hu2]
  linarith only [hsub_all, hB1_lt, hB2_lt, hB3_lt]

/-- Universal Hausdorff-coupling limit transfer for running-max, running-min, and two-sided sup on `oddIcc X`! -/
private theorem tendsto_extremals_of_hausdorff_oddIcc_rf
    (F G : ℕ → ℕ → ℕ → ℝ) (R m : ℕ → ℕ) {scale : ℝ} (hscale : 0 < scale)
    (hhaus : ∀ {δ ε : ℝ}, 0 < δ → 0 < ε → ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
      probOddIcc X (fun N =>
        ¬ ((∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ) ∧
           (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ))) < ε)
    (hG_max : ∀ {u : ℝ}, 0 ≤ u → Filter.Tendsto (fun X => probOddIcc X (fun N => ∀ j ≤ m X, G X j N ≤ u * scale))
      Filter.atTop (nhds (2 * gaussianCDF u - 1)))
    (hG_min : ∀ {u : ℝ}, 0 ≤ u → Filter.Tendsto (fun X => probOddIcc X (fun N => ∀ j ≤ m X, -(u * scale) ≤ G X j N))
      Filter.atTop (nhds (2 * gaussianCDF u - 1)))
    (hG_two : ∀ {u : ℝ}, 0 ≤ u → Filter.Tendsto (fun X => probOddIcc X (fun N => ∀ j ≤ m X, |G X j N| ≤ u * scale))
      Filter.atTop (nhds (bmSupCDF u))) :
    (∀ {z : ℝ}, 0 ≤ z → Filter.Tendsto (fun X => probOddIcc X (fun N => ∀ r ≤ R X, F X r N ≤ z * scale))
      Filter.atTop (nhds (2 * gaussianCDF z - 1))) ∧
    (∀ {z : ℝ}, 0 ≤ z → Filter.Tendsto (fun X => probOddIcc X (fun N => ∀ r ≤ R X, -(z * scale) ≤ F X r N))
      Filter.atTop (nhds (2 * gaussianCDF z - 1))) ∧
    (∀ {z : ℝ}, 0 ≤ z → Filter.Tendsto (fun X => probOddIcc X (fun N => ∀ r ≤ R X, |F X r N| ≤ z * scale))
      Filter.atTop (nhds (bmSupCDF z))) := by
  have hmax_pos : ∀ {u : ℝ}, 0 < u → Filter.Tendsto (fun X => probOddIcc X (fun N => ∀ r ≤ R X, F X r N ≤ u * scale))
      Filter.atTop (nhds (2 * gaussianCDF u - 1)) := by
    intro u hu; rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (u / 2) (ε / 8)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_u : δ ≤ u / 2 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 8 := min_le_right _ _
    obtain ⟨X₁, hh1⟩ := hhaus (mul_pos hδ_pos hscale) (show 0 < ε / 4 by positivity)
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (hG_max (show 0 ≤ u - δ by linarith only [hδ_u, hu]))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (hG_max (show 0 ≤ u + δ by linarith only [hδ_pos, hu]))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    have hbad := hh1 hX1
    have hup : probOddIcc X (fun N => ∀ r ≤ R X, F X r N ≤ u * scale) ≤
        probOddIcc X (fun N => ∀ j ≤ m X, G X j N ≤ (u + δ) * scale) +
          probOddIcc X (fun N => ¬ ((∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
            (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale))) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
      intro N _ hF
      by_cases hg : (∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
          (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale)
      · left; intro j hj; rcases hg.2 j hj with ⟨r, hr, hdiff⟩
        have h1 := (abs_le.mp hdiff).1; have h2 := hF r hr; linarith only [h1, h2, add_mul u δ scale]
      · exact Or.inr hg
    have hlo : probOddIcc X (fun N => ∀ j ≤ m X, G X j N ≤ (u - δ) * scale) ≤
        probOddIcc X (fun N => ∀ r ≤ R X, F X r N ≤ u * scale) +
          probOddIcc X (fun N => ¬ ((∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
            (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale))) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
      intro N _ hG
      by_cases hg : (∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
          (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale)
      · left; intro r hr; rcases hg.1 r hr with ⟨j, hj, hdiff⟩
        have h1 := (abs_le.mp hdiff).2; have h2 := hG j hj; linarith only [h1, h2, sub_mul u δ scale]
      · exact Or.inr hg
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    have hlip1 := gaussianCDF_lipschitz_one_rf (u + δ) u
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith only [hδ_pos]))),
      abs_of_nonneg (by linarith only [hδ_pos] : 0 ≤ (u + δ) - u)] at hlip1
    have hlip2 := gaussianCDF_lipschitz_one_rf u (u - δ)
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith only [hδ_pos]))),
      abs_of_nonneg (by linarith only [hδ_pos] : 0 ≤ u - (u - δ))] at hlip2
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith only [hlo, hbad, hb2, hlip2, hδ_ε, hε],
      by linarith only [hup, hbad, hb3, hlip1, hδ_ε, hε]⟩
  have hmin_pos : ∀ {u : ℝ}, 0 < u → Filter.Tendsto (fun X => probOddIcc X (fun N => ∀ r ≤ R X, -(u * scale) ≤ F X r N))
      Filter.atTop (nhds (2 * gaussianCDF u - 1)) := by
    intro u hu; rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (u / 2) (ε / 8)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_u : δ ≤ u / 2 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 8 := min_le_right _ _
    obtain ⟨X₁, hh1⟩ := hhaus (mul_pos hδ_pos hscale) (show 0 < ε / 4 by positivity)
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (hG_min (show 0 ≤ u - δ by linarith only [hδ_u, hu]))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (hG_min (show 0 ≤ u + δ by linarith only [hδ_pos, hu]))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    have hbad := hh1 hX1
    have hup : probOddIcc X (fun N => ∀ r ≤ R X, -(u * scale) ≤ F X r N) ≤
        probOddIcc X (fun N => ∀ j ≤ m X, -((u + δ) * scale) ≤ G X j N) +
          probOddIcc X (fun N => ¬ ((∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
            (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale))) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
      intro N _ hF
      by_cases hg : (∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
          (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale)
      · left; intro j hj; rcases hg.2 j hj with ⟨r, hr, hdiff⟩
        have h1 := (abs_le.mp hdiff).2; have h2 := hF r hr; linarith only [h1, h2, add_mul u δ scale]
      · exact Or.inr hg
    have hlo : probOddIcc X (fun N => ∀ j ≤ m X, -((u - δ) * scale) ≤ G X j N) ≤
        probOddIcc X (fun N => ∀ r ≤ R X, -(u * scale) ≤ F X r N) +
          probOddIcc X (fun N => ¬ ((∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
            (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale))) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
      intro N _ hG
      by_cases hg : (∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
          (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale)
      · left; intro r hr; rcases hg.1 r hr with ⟨j, hj, hdiff⟩
        have h1 := (abs_le.mp hdiff).1; have h2 := hG j hj; linarith only [h1, h2, sub_mul u δ scale]
      · exact Or.inr hg
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    have hlip1 := gaussianCDF_lipschitz_one_rf (u + δ) u
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith only [hδ_pos]))),
      abs_of_nonneg (by linarith only [hδ_pos] : 0 ≤ (u + δ) - u)] at hlip1
    have hlip2 := gaussianCDF_lipschitz_one_rf u (u - δ)
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith only [hδ_pos]))),
      abs_of_nonneg (by linarith only [hδ_pos] : 0 ≤ u - (u - δ))] at hlip2
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith only [hlo, hbad, hb2, hlip2, hδ_ε, hε],
      by linarith only [hup, hbad, hb3, hlip1, hδ_ε, hε]⟩
  have htwo_pos : ∀ {u : ℝ}, 0 < u → Filter.Tendsto (fun X => probOddIcc X (fun N => ∀ r ≤ R X, |F X r N| ≤ u * scale))
      Filter.atTop (nhds (bmSupCDF u)) := by
    intro u hu; rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (u / 2) (ε / 8)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_u : δ ≤ u / 2 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 8 := min_le_right _ _
    obtain ⟨X₁, hh1⟩ := hhaus (mul_pos hδ_pos hscale) (show 0 < ε / 4 by positivity)
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp (hG_two (show 0 ≤ u - δ by linarith only [hδ_u, hu]))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp (hG_two (show 0 ≤ u + δ by linarith only [hδ_pos, hu]))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    have hbad := hh1 hX1
    have hup : probOddIcc X (fun N => ∀ r ≤ R X, |F X r N| ≤ u * scale) ≤
        probOddIcc X (fun N => ∀ j ≤ m X, |G X j N| ≤ (u + δ) * scale) +
          probOddIcc X (fun N => ¬ ((∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
            (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale))) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
      intro N _ hF
      by_cases hg : (∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
          (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale)
      · left; intro j hj; rcases hg.2 j hj with ⟨r, hr, hdiff⟩
        have h1 := abs_le.mp hdiff; have h2 := abs_le.mp (hF r hr)
        exact abs_le.mpr ⟨by linarith only [h1.2, h2.1, add_mul u δ scale], by linarith only [h1.1, h2.2, add_mul u δ scale]⟩
      · exact Or.inr hg
    have hlo : probOddIcc X (fun N => ∀ j ≤ m X, |G X j N| ≤ (u - δ) * scale) ≤
        probOddIcc X (fun N => ∀ r ≤ R X, |F X r N| ≤ u * scale) +
          probOddIcc X (fun N => ¬ ((∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
            (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale))) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_rf X _ _)
      intro N _ hG
      by_cases hg : (∀ r ≤ R X, ∃ j ≤ m X, |F X r N - G X j N| ≤ δ * scale) ∧
          (∀ j ≤ m X, ∃ r ≤ R X, |F X r N - G X j N| ≤ δ * scale)
      · left; intro r hr; rcases hg.1 r hr with ⟨j, hj, hdiff⟩
        have h1 := abs_le.mp hdiff; have h2 := abs_le.mp (hG j hj)
        exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, sub_mul u δ scale], by linarith only [h1.2, h2.2, sub_mul u δ scale]⟩
      · exact Or.inr hg
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    have hlip1 := bmSupCDF_lipschitz (le_of_lt hu) (by linarith only [hδ_pos] : u ≤ u + δ)
    have hlip2 := bmSupCDF_lipschitz (show 0 ≤ u - δ by linarith only [hδ_u, hu]) (by linarith only [hδ_pos] : u - δ ≤ u)
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith only [hlo, hbad, hb2, hlip2.2.1, hlip2.2.2, hδ_ε, hε],
      by linarith only [hup, hbad, hb3, hlip1.2.1, hlip1.2.2, hδ_ε, hε]⟩
  refine ⟨fun {z} hz => ?_, fun {z} hz => ?_, fun {z} hz => ?_⟩
  · rcases eq_or_lt_of_le hz with rfl | hz_pos
    · rw [gaussianCDF_zero, show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, Metric.tendsto_atTop]; intro ε hε
      set u : ℝ := ε / 4; have hu : 0 < u := by positivity
      obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hmax_pos hu)) (ε / 4) (by positivity)
      refine ⟨X₀, fun X hX => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOddIcc_nonneg X _)]
      have hmono : probOddIcc X (fun N => ∀ r ≤ R X, F X r N ≤ 0 * scale) ≤
          probOddIcc X (fun N => ∀ r ≤ R X, F X r N ≤ u * scale) :=
        probOddIcc_mono X fun N _ hN r hr => le_trans (hN r hr) (by rw [zero_mul]; positivity)
      have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
      have hlip := gaussianCDF_lipschitz_one_rf u 0
      rw [gaussianCDF_zero, abs_of_nonneg (by linarith [gaussianCDF_mono (le_of_lt hu), gaussianCDF_zero]),
        sub_zero, abs_of_pos hu] at hlip
      dsimp only [u] at hlip; linarith only [hmono, hbd, hlip, hε]
    · exact hmax_pos hz_pos
  · rcases eq_or_lt_of_le hz with rfl | hz_pos
    · rw [gaussianCDF_zero, show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, Metric.tendsto_atTop]; intro ε hε
      set u : ℝ := ε / 4; have hu : 0 < u := by positivity
      obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hmin_pos hu)) (ε / 4) (by positivity)
      refine ⟨X₀, fun X hX => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOddIcc_nonneg X _)]
      have hmono : probOddIcc X (fun N => ∀ r ≤ R X, -(0 * scale) ≤ F X r N) ≤
          probOddIcc X (fun N => ∀ r ≤ R X, -(u * scale) ≤ F X r N) :=
        probOddIcc_mono X fun N _ hN r hr => le_trans (by rw [zero_mul, neg_zero]; linarith [mul_pos hu hscale]) (hN r hr)
      have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
      have hlip := gaussianCDF_lipschitz_one_rf u 0
      rw [gaussianCDF_zero, abs_of_nonneg (by linarith [gaussianCDF_mono (le_of_lt hu), gaussianCDF_zero]),
        sub_zero, abs_of_pos hu] at hlip
      dsimp only [u] at hlip; linarith only [hmono, hbd, hlip, hε]
    · exact hmin_pos hz_pos
  · rcases eq_or_lt_of_le hz with rfl | hz_pos
    · rw [bmSupCDF_nonpos le_rfl, Metric.tendsto_atTop]; intro ε hε
      set u : ℝ := ε / 4; have hu : 0 < u := by positivity
      obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (htwo_pos hu)) (ε / 4) (by positivity)
      refine ⟨X₀, fun X hX => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (probOddIcc_nonneg X _)]
      have hmono : probOddIcc X (fun N => ∀ r ≤ R X, |F X r N| ≤ 0 * scale) ≤
          probOddIcc X (fun N => ∀ r ≤ R X, |F X r N| ≤ u * scale) :=
        probOddIcc_mono X fun N _ hN r hr => le_trans (hN r hr) (by rw [zero_mul]; positivity)
      have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
      have hlip := bmSupCDF_lipschitz le_rfl (le_of_lt hu)
      rw [bmSupCDF_nonpos le_rfl, sub_zero, sub_zero] at hlip
      dsimp only [u] at hlip; linarith only [hmono, hbd, hlip.2.1, hlip.2.2, hε]
    · exact htwo_pos hz_pos

/-! #### Hausdorff Couplings: `compLogProcess` & `collatzLogProcess` to `syrWalkVal` on `oddIcc X` -/

/-- Helper: given strictly increasing `f : ℕ → ℕ` with `f 0 = 0` and `r < f m_p`, find `j < m_p` with `f j ≤ r ≤ f (j + 1)`. -/
private theorem exists_bracket_of_strictMono_rf {f : ℕ → ℕ} (hf0 : f 0 = 0)
    (hstep : ∀ j, f j < f (j + 1)) {m_p r : ℕ} (hr : r ≤ f m_p) :
    ∃ j ≤ m_p, (j < m_p ∧ f j ≤ r ∧ r ≤ f (j + 1)) ∨ (j = m_p ∧ f m_p = r) := by
  induction m_p with
  | zero =>
      have hr0 : r = 0 := by omega
      exact ⟨0, le_rfl, Or.inr ⟨rfl, by omega⟩⟩
  | succ m_p ih =>
      by_cases hle : r ≤ f m_p
      · rcases ih hle with ⟨j, hjm, ⟨hjl, h1, h2⟩ | ⟨rfl, heq⟩⟩
        · exact ⟨j, by omega, Or.inl ⟨by omega, h1, h2⟩⟩
        · exact ⟨j, by omega, Or.inl ⟨by omega, le_of_eq heq, heq ▸ le_of_lt (hstep j)⟩⟩
      · exact ⟨m_p, by omega, Or.inl ⟨by omega, le_of_lt (not_le.mp hle), hr⟩⟩

private theorem comp_hausdorff_oddIcc_rf {c_T : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
      probOddIcc X (fun N =>
        ¬ ((∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, ∃ j ≤ ⌊(c_T / 2) * Real.log (X : ℝ)⌋₊,
              |compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 2 * syrWalkVal X j N| ≤ δ) ∧
           (∀ j ≤ ⌊(c_T / 2) * Real.log (X : ℝ)⌋₊, ∃ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊,
              |compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 2 * syrWalkVal X j N| ≤ δ))) < ε := by
  set c : ℝ := c_T / 2
  have hc0' : 0 < c := by dsimp only [c]; positivity
  have hc1' : c < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c]; rw [div_lt_div_iff₀ (by norm_num) log_four_thirds_pos_rf]
    have := (lt_div_iff₀ log_four_thirds_pos_rf).mp hc1; linarith only [this]
  set σ : ℝ := Real.log 3 / 2
  have hσ_pos : 0 < σ := div_pos log_three_pos_rf (by norm_num)
  -- Pick `η` small enough so `2 * √2 * (log 2 / σ) * η + √2 * η ≤ δ / 2`!
  set C_η : ℝ := 2 * Real.sqrt 2 * Real.log 2 / σ + Real.sqrt 2
  have hCη_pos : 0 < C_η := by dsimp only [C_η]; have := log_two_pos_rf; positivity
  set η : ℝ := δ / (2 * C_η)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  obtain ⟨M_dev, K, X₁, hMdev1, hK1, hX₁2, hgood⟩ := syr_good_event_for_transfer_rf hc0' hc1' hη_pos hε
  set L_extra : ℝ := ((1 + 4 * Real.log 2) / (σ * (δ / 2))) ^ 2 + 4
  set X₀ : ℕ := max X₁ (⌈Real.exp L_extra⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := by omega
  set L : ℝ := Real.log (X : ℝ) with hL_def
  have hL_ge : L_extra ≤ L := by
    have h1 : Real.exp L_extra ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < L := lt_of_lt_of_le (by dsimp only [L_extra]; positivity) hL_ge
  have hrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsmall : (1 + 4 * Real.log 2) / (σ * Real.sqrt L) ≤ δ / 2 := by
    have h1 : ((1 + 4 * Real.log 2) / (σ * (δ / 2))) ^ 2 ≤ L := by dsimp only [L_extra] at hL_ge; linarith only [hL_ge]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by have := log_two_pos_rf; positivity)] at h2
    have h3 := (div_le_iff₀ (show 0 < σ * (δ / 2) by positivity)).mp h2
    rw [div_le_iff₀ (mul_pos hσ_pos hrtL_pos)]
    have hrew : (δ / 2) * (σ * Real.sqrt L) = Real.sqrt L * (σ * (δ / 2)) := by ring
    linarith only [h3, hrew]
  obtain ⟨hhK1, hmp_ge, hgeom1, hgeom2, hprob⟩ := hgood hX1
  simp only [← hL_def] at hhK1 hmp_ge hgeom1 hgeom2 hprob
  set c_p : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  set m_p : ℕ := ⌊c_p * L⌋₊
  set h_K : ℕ := ⌊(c_p / (K : ℝ)) * L⌋₊
  refine lt_of_le_of_lt (probOddIcc_mono X ?_) hprob
  intro N hN hnot hG
  apply hnot
  have hodd : Odd N := (Finset.mem_filter.mp hN).2
  rcases hG with ⟨hΔ, hdev, hosc⟩
  -- Key consequences of `hG`: (a) `v_j ≤ 2 + η √(2 L)` for `j < m_p`, (b) `⌊c_T L⌋₊ ≤ S_{m_p}`!
  have hv_bd : ∀ j < m_p, (syracuseVal (syracuseIter j N) : ℝ) ≤ 2 + η * Real.sqrt (2 * L) := by
    intro j hj
    have h1 : Int.natAbs (((j + 1 : ℕ) : ℤ) - (j : ℤ)) ≤ h_K := by omega
    have ho := hosc (j + 1) j (by omega) (by omega) h1
    have hrt2L : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
    have hdiff : syrWalkVal X (j + 1) N - syrWalkVal X j N =
        (2 - (syracuseVal (syracuseIter j N) : ℝ)) / Real.sqrt (2 * L) := by
      unfold syrWalkVal; rw [← sub_div, syracuseVals_sum_succ]; push_cast; ring
    rw [hdiff, abs_div, abs_of_pos hrt2L, div_lt_iff₀ hrt2L] at ho
    have hneg := (abs_lt.mp ho).1
    linarith only [hneg]
  have hSmp_ge : ⌊c_T * L⌋₊ ≤ (syracuseVals m_p N).sum := by
    have hdev_mp := (abs_le.mp (hdev m_p le_rfl)).2
    have hmp_gt : c_p * L - 1 < (m_p : ℝ) := by have := Nat.lt_floor_add_one (c_p * L); dsimp only [m_p]; linarith only [this]
    have hfl_cT : (⌊c_T * L⌋₊ : ℝ) ≤ c_T * L := Nat.floor_le (by positivity)
    have h2c : c_T * L = 2 * (c * L) := by dsimp only [c]; ring
    have hR : (⌊c_T * L⌋₊ : ℝ) < ((syracuseVals m_p N).sum : ℝ) + 1 := by
      have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
      linarith only [hdev_mp, hmp_gt, hfl_cT, h2c, hgeom2, hMnn, sub_mul c_p c L]
    have hnat : ⌊c_T * L⌋₊ < (syracuseVals m_p N).sum + 1 := by exact_mod_cast hR
    omega
  have hland_err : ∀ j r, j < m_p → (syracuseVals j N).sum ≤ r → r ≤ (syracuseVals (j + 1) N).sum →
      |compLogProcess X ((r : ℝ) / L) N - Real.sqrt 2 * syrWalkVal X j N| ≤
        δ / 2 + (2 * Real.sqrt 2 * Real.log 2 / σ) * η := by
    intro j r hj hlo hhi
    have hb := comp_between_landmarks_rf hX2 hodd hlo hhi
    have hΔj := hΔ j (by omega)
    have hvj := hv_bd j hj
    have hrt2 : Real.sqrt (2 * L) = Real.sqrt 2 * Real.sqrt L := Real.sqrt_mul (by norm_num) L
    have hnum : |Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| +
        2 * (syracuseVal (syracuseIter j N) : ℝ) * Real.log 2 ≤
        (1 + 4 * Real.log 2) + 2 * Real.sqrt 2 * Real.log 2 * η * Real.sqrt L := by
      have hm := mul_le_mul_of_nonneg_right hvj (le_of_lt log_two_pos_rf)
      rw [hrt2] at hm; linarith only [hΔj, hm]
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hσ_pos hrtL_pos))
    have hsplit : ((1 + 4 * Real.log 2) + 2 * Real.sqrt 2 * Real.log 2 * η * Real.sqrt L) / (σ * Real.sqrt L) =
        (1 + 4 * Real.log 2) / (σ * Real.sqrt L) + (2 * Real.sqrt 2 * Real.log 2 / σ) * η := by
      field_simp [ne_of_gt hσ_pos, ne_of_gt hrtL_pos]
    dsimp only [σ] at *; linarith only [hb, hdiv, hsplit, hsmall]
  have hη_budget : (2 * Real.sqrt 2 * Real.log 2 / σ) * η + Real.sqrt 2 * η = δ / 2 := by
    have h1 : (2 * Real.sqrt 2 * Real.log 2 / σ) * η + Real.sqrt 2 * η = C_η * η := by dsimp only [C_η]; ring
    rw [h1]; dsimp only [η]; field_simp [ne_of_gt hCη_pos]
  have hstep_S : ∀ j, (syracuseVals j N).sum < (syracuseVals (j + 1) N).sum := fun j => by
    rw [syracuseVals_sum_succ]; have := syracuseVal_pos (syracuseIter_mod_two (Nat.odd_iff.mp hodd) j); omega
  constructor
  · -- Direction 1: for every `r ≤ ⌊c_T L⌋₊`, pick `j ≤ ⌊c L⌋₊`!
    intro r hr
    rcases exists_bracket_of_strictMono_rf (f := fun j => (syracuseVals j N).sum) (by simp [syracuseVals]) hstep_S (le_trans hr hSmp_ge) with
      ⟨j, hjm_p, ⟨hj_lt, hlo, hhi⟩ | ⟨rfl, heq⟩⟩
    · set j' : ℕ := min j ⌊c * L⌋₊
      refine ⟨j', min_le_right _ _, ?_⟩
      have herr := hland_err j r hj_lt hlo hhi
      have hj_dist : Int.natAbs ((j : ℤ) - (j' : ℤ)) ≤ h_K := by
        by_cases hle : j ≤ ⌊c * L⌋₊
        · simp [j', hle]
        · have hmin : j' = ⌊c * L⌋₊ := min_eq_right (le_of_not_ge hle)
          rw [hmin]
          have hdev_j := (abs_le.mp (hdev j (by omega))).2
          have hfl_c : c * L - 1 < (⌊c * L⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (c * L); linarith only [this]
          have hfl_cT : (⌊c_T * L⌋₊ : ℝ) ≤ c_T * L := Nat.floor_le (by positivity)
          have h2c : c_T * L = 2 * (c * L) := by dsimp only [c]; ring
          have hlo_R : ((syracuseVals j N).sum : ℝ) ≤ (⌊c_T * L⌋₊ : ℝ) := Nat.cast_le.mpr (le_trans hlo hr)
          have hdiff_R : (j : ℝ) - (⌊c * L⌋₊ : ℝ) ≤ (h_K : ℝ) := by
            have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
            linarith only [hdev_j, hfl_c, hfl_cT, h2c, hlo_R, hgeom1, hMnn]
          have hj_le_nat : j - ⌊c * L⌋₊ ≤ h_K := by
            have h1 : ((j - ⌊c * L⌋₊ : ℕ) : ℝ) ≤ (h_K : ℝ) := by
              rw [Nat.cast_sub (le_of_not_ge hle)]; exact hdiff_R
            exact_mod_cast h1
          omega
      have hosc_jj' := hosc j j' (by omega) (le_trans (min_le_right _ _) (by omega)) hj_dist
      have htri := abs_sub_le (compLogProcess X ((r : ℝ) / L) N) (Real.sqrt 2 * syrWalkVal X j N) (Real.sqrt 2 * syrWalkVal X j' N)
      have hmul_osc : |Real.sqrt 2 * syrWalkVal X j N - Real.sqrt 2 * syrWalkVal X j' N| ≤ Real.sqrt 2 * η := by
        rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
        exact le_of_lt (mul_lt_mul_of_pos_left hosc_jj' (Real.sqrt_pos.mpr (by norm_num)))
      linarith only [htri, herr, hmul_osc, hη_budget]
    · -- `r = S_{m_p}`: impossible unless `⌊c_T L⌋₊ = S_{m_p}`, handled by `j = m_p - 1` (`S_{m_p - 1} ≤ S_{m_p} = r`)!
      have hmp1 : 1 ≤ m_p := by omega
      have hlo : (syracuseVals (m_p - 1) N).sum ≤ r := by
        rw [← heq]; exact le_of_lt (by simpa [Nat.sub_add_cancel hmp1] using hstep_S (m_p - 1))
      have hhi : r ≤ (syracuseVals ((m_p - 1) + 1) N).sum := by rw [Nat.sub_add_cancel hmp1, heq]
      have herr := hland_err (m_p - 1) r (by omega) hlo hhi
      refine ⟨⌊c * L⌋₊, le_rfl, ?_⟩
      have hdev_j := (abs_le.mp (hdev (m_p - 1) (by omega))).2
      have hfl_c : c * L - 1 < (⌊c * L⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (c * L); linarith only [this]
      have hfl_cT : (⌊c_T * L⌋₊ : ℝ) ≤ c_T * L := Nat.floor_le (by positivity)
      have h2c : c_T * L = 2 * (c * L) := by dsimp only [c]; ring
      have hlo_R : ((syracuseVals (m_p - 1) N).sum : ℝ) ≤ (⌊c_T * L⌋₊ : ℝ) := Nat.cast_le.mpr (le_trans hlo hr)
      have hdiff_R : ((m_p - 1 : ℕ) : ℝ) - (⌊c * L⌋₊ : ℝ) ≤ (h_K : ℝ) := by
        have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
        linarith only [hdev_j, hfl_c, hfl_cT, h2c, hlo_R, hgeom1, hMnn]
      have hj_dist : Int.natAbs (((m_p - 1 : ℕ) : ℤ) - (⌊c * L⌋₊ : ℤ)) ≤ h_K := by
        have hle1 : ⌊c * L⌋₊ ≤ m_p - 1 := by omega
        have h1 : ((m_p - 1 - ⌊c * L⌋₊ : ℕ) : ℝ) ≤ (h_K : ℝ) := by rw [Nat.cast_sub hle1]; exact hdiff_R
        have hnat : m_p - 1 - ⌊c * L⌋₊ ≤ h_K := by exact_mod_cast h1
        omega
      have hosc_jj' := hosc (m_p - 1) ⌊c * L⌋₊ (by omega) (by omega) hj_dist
      have htri := abs_sub_le (compLogProcess X ((r : ℝ) / L) N) (Real.sqrt 2 * syrWalkVal X (m_p - 1) N) (Real.sqrt 2 * syrWalkVal X ⌊c * L⌋₊ N)
      have hmul_osc : |Real.sqrt 2 * syrWalkVal X (m_p - 1) N - Real.sqrt 2 * syrWalkVal X ⌊c * L⌋₊ N| ≤ Real.sqrt 2 * η := by
        rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
        exact le_of_lt (mul_lt_mul_of_pos_left hosc_jj' (Real.sqrt_pos.mpr (by norm_num)))
      linarith only [htri, herr, hmul_osc, hη_budget]
  · -- Direction 2: for every `j ≤ ⌊c L⌋₊`, pick `r := min (S_j) ⌊c_T L⌋₊`!
    intro j hj
    by_cases hSj : (syracuseVals j N).sum ≤ ⌊c_T * L⌋₊
    · refine ⟨(syracuseVals j N).sum, hSj, ?_⟩
      have herr := hland_err j (syracuseVals j N).sum (by omega) le_rfl (le_of_lt (hstep_S j))
      have hnn : 0 ≤ Real.sqrt 2 * η := by positivity
      linarith only [herr, hη_budget, hnn]
    · -- `S_j > ⌊c_T L⌋₊`: take `r := ⌊c_T L⌋₊`, bracket `r` by `j_r < j` (`S_{j_r} ≤ r ≤ S_{j_r + 1}`), and bound `j - j_r ≤ h_K`!
      refine ⟨⌊c_T * L⌋₊, le_rfl, ?_⟩
      rcases exists_bracket_of_strictMono_rf (f := fun i => (syracuseVals i N).sum) (by simp [syracuseVals]) hstep_S hSmp_ge with
        ⟨j_r, hjrm, ⟨hjr_lt, hlo, hhi⟩ | ⟨rfl, heq⟩⟩
      · have herr := hland_err j_r ⌊c_T * L⌋₊ hjr_lt hlo hhi
        have hdev_jr := (abs_le.mp (hdev (j_r + 1) (by omega))).1
        have hfl_c : (⌊c * L⌋₊ : ℝ) ≤ c * L := Nat.floor_le (by positivity)
        have hfl_cT : c_T * L - 1 < (⌊c_T * L⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (c_T * L); linarith only [this]
        have h2c : c_T * L = 2 * (c * L) := by dsimp only [c]; ring
        have hj_R : (j : ℝ) ≤ c * L := le_trans (Nat.cast_le.mpr hj) hfl_c
        have hhi_R : (⌊c_T * L⌋₊ : ℝ) ≤ ((syracuseVals (j_r + 1) N).sum : ℝ) := Nat.cast_le.mpr hhi
        have hj_gt_jr : j_r < j := by
          by_contra hle; push Not at hle
          have hmono : ∀ a b, a ≤ b → (syracuseVals a N).sum ≤ (syracuseVals b N).sum := by
            intro a b hab; induction b, hab using Nat.le_induction with
            | base => exact le_rfl
            | succ b _ ih => exact le_trans ih (le_of_lt (hstep_S b))
          have := le_trans (hmono j j_r hle) hlo; omega
        have hdiff_R : (j : ℝ) - (j_r : ℝ) ≤ (h_K : ℝ) := by
          have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
          rw [Nat.cast_add, Nat.cast_one] at hdev_jr
          linarith only [hdev_jr, hj_R, hfl_cT, h2c, hhi_R, hgeom1, hMnn]
        have hj_dist : Int.natAbs ((j_r : ℤ) - (j : ℤ)) ≤ h_K := by
          have h1 : ((j - j_r : ℕ) : ℝ) ≤ (h_K : ℝ) := by rw [Nat.cast_sub (le_of_lt hj_gt_jr)]; exact hdiff_R
          have hnat : j - j_r ≤ h_K := by exact_mod_cast h1
          omega
        have hosc_jj' := hosc j_r j (by omega) (by omega) hj_dist
        have htri := abs_sub_le (compLogProcess X ((⌊c_T * L⌋₊ : ℝ) / L) N) (Real.sqrt 2 * syrWalkVal X j_r N) (Real.sqrt 2 * syrWalkVal X j N)
        have hmul_osc : |Real.sqrt 2 * syrWalkVal X j_r N - Real.sqrt 2 * syrWalkVal X j N| ≤ Real.sqrt 2 * η := by
          rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
          exact le_of_lt (mul_lt_mul_of_pos_left hosc_jj' (Real.sqrt_pos.mpr (by norm_num)))
        linarith only [htri, herr, hmul_osc, hη_budget]
      · exfalso
        have hmono : ∀ a b, a ≤ b → (syracuseVals a N).sum ≤ (syracuseVals b N).sum := by
          intro a b hab; induction b, hab using Nat.le_induction with
          | base => exact le_rfl
          | succ b _ ih => exact le_trans ih (le_of_lt (hstep_S b))
        have := hmono j m_p (by omega); omega

private theorem collatz_hausdorff_oddIcc_rf {c_C : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ))
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
      probOddIcc X (fun N =>
        ¬ ((∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, ∃ j ≤ ⌊(c_C / 3) * Real.log (X : ℝ)⌋₊,
              |collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 3 * syrWalkVal X j N| ≤ δ) ∧
           (∀ j ≤ ⌊(c_C / 3) * Real.log (X : ℝ)⌋₊, ∃ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊,
              |collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N - Real.sqrt 3 * syrWalkVal X j N| ≤ δ))) < ε := by
  set c : ℝ := c_C / 3
  have hc0' : 0 < c := by dsimp only [c]; positivity
  have hc1' : c < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c]; rw [div_lt_div_iff₀ (by norm_num) log_four_thirds_pos_rf]
    have := (lt_div_iff₀ log_four_thirds_pos_rf).mp hc1; linarith only [this]
  set σ : ℝ := Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)
  have hσ_pos : 0 < σ := by dsimp only [σ]; have := log_six_pos_rf; positivity
  set C_η : ℝ := 3 * Real.sqrt 2 * Real.log 2 / σ + Real.sqrt 3
  have hCη_pos : 0 < C_η := by dsimp only [C_η]; have := log_two_pos_rf; positivity
  set η : ℝ := δ / (2 * C_η)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  obtain ⟨M_dev, K, X₁, hMdev1, hK1, hX₁2, hgood⟩ := syr_good_event_for_transfer_rf hc0' hc1' hη_pos hε
  set L_extra : ℝ := ((1 + 9 * Real.log 2) / (σ * (δ / 2))) ^ 2 + 4
  set X₀ : ℕ := max X₁ (⌈Real.exp L_extra⌉₊ + 2)
  refine ⟨X₀, fun {X} hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := by omega
  set L : ℝ := Real.log (X : ℝ) with hL_def
  have hL_ge : L_extra ≤ L := by
    have h1 : Real.exp L_extra ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < L := lt_of_lt_of_le (by dsimp only [L_extra]; positivity) hL_ge
  have hrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsmall : (1 + 9 * Real.log 2) / (σ * Real.sqrt L) ≤ δ / 2 := by
    have h1 : ((1 + 9 * Real.log 2) / (σ * (δ / 2))) ^ 2 ≤ L := by dsimp only [L_extra] at hL_ge; linarith only [hL_ge]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by have := log_two_pos_rf; positivity)] at h2
    have h3 := (div_le_iff₀ (show 0 < σ * (δ / 2) by positivity)).mp h2
    rw [div_le_iff₀ (mul_pos hσ_pos hrtL_pos)]
    have hrew : (δ / 2) * (σ * Real.sqrt L) = Real.sqrt L * (σ * (δ / 2)) := by ring
    linarith only [h3, hrew]
  obtain ⟨hhK1, hmp_ge, hgeom1, hgeom2, hprob⟩ := hgood hX1
  simp only [← hL_def] at hhK1 hmp_ge hgeom1 hgeom2 hprob
  set c_p : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  set m_p : ℕ := ⌊c_p * L⌋₊
  set h_K : ℕ := ⌊(c_p / (K : ℝ)) * L⌋₊
  refine lt_of_le_of_lt (probOddIcc_mono X ?_) hprob
  intro N hN hnot hG
  apply hnot
  have hodd : Odd N := (Finset.mem_filter.mp hN).2
  rcases hG with ⟨hΔ, hdev, hosc⟩
  have hv_bd : ∀ j < m_p, (syracuseVal (syracuseIter j N) : ℝ) ≤ 2 + η * Real.sqrt (2 * L) := by
    intro j hj
    have h1 : Int.natAbs (((j + 1 : ℕ) : ℤ) - (j : ℤ)) ≤ h_K := by omega
    have ho := hosc (j + 1) j (by omega) (by omega) h1
    have hrt2L : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
    have hdiff : syrWalkVal X (j + 1) N - syrWalkVal X j N =
        (2 - (syracuseVal (syracuseIter j N) : ℝ)) / Real.sqrt (2 * L) := by
      unfold syrWalkVal; rw [← sub_div, syracuseVals_sum_succ]; push_cast; ring
    rw [hdiff, abs_div, abs_of_pos hrt2L, div_lt_iff₀ hrt2L] at ho
    have hneg := (abs_lt.mp ho).1
    linarith only [hneg]
  have hLmp_ge : ⌊c_C * L⌋₊ ≤ m_p + (syracuseVals m_p N).sum := by
    have hdev_mp := (abs_le.mp (hdev m_p le_rfl)).2
    have hmp_gt : c_p * L - 1 < (m_p : ℝ) := by have := Nat.lt_floor_add_one (c_p * L); dsimp only [m_p]; linarith only [this]
    have hfl_cC : (⌊c_C * L⌋₊ : ℝ) ≤ c_C * L := Nat.floor_le (by positivity)
    have h3c : c_C * L = 3 * (c * L) := by dsimp only [c]; ring
    have hR : (⌊c_C * L⌋₊ : ℝ) < ((m_p + (syracuseVals m_p N).sum : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_add]
      have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
      linarith only [hdev_mp, hmp_gt, hfl_cC, h3c, hgeom2, hMnn, sub_mul c_p c L]
    have hnat : ⌊c_C * L⌋₊ < m_p + (syracuseVals m_p N).sum + 1 := by exact_mod_cast hR
    omega
  have hland_err : ∀ j r, j < m_p → j + (syracuseVals j N).sum ≤ r → r ≤ (j + 1) + (syracuseVals (j + 1) N).sum →
      |collatzLogProcess X ((r : ℝ) / L) N - Real.sqrt 3 * syrWalkVal X j N| ≤
        δ / 2 + (3 * Real.sqrt 2 * Real.log 2 / σ) * η := by
    intro j r hj hlo hhi
    have hb := collatz_between_landmarks_rf hX2 hodd hlo hhi
    have hΔj := hΔ j (by omega)
    have hvj := hv_bd j hj
    have hrt2 : Real.sqrt (2 * L) = Real.sqrt 2 * Real.sqrt L := Real.sqrt_mul (by norm_num) L
    have hnum : |Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)| +
        3 * ((syracuseVal (syracuseIter j N) : ℝ) + 1) * Real.log 2 ≤
        (1 + 9 * Real.log 2) + 3 * Real.sqrt 2 * Real.log 2 * η * Real.sqrt L := by
      have hm := mul_le_mul_of_nonneg_right hvj (le_of_lt log_two_pos_rf)
      rw [hrt2] at hm; linarith only [hΔj, hm]
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hσ_pos hrtL_pos))
    have hsplit : ((1 + 9 * Real.log 2) + 3 * Real.sqrt 2 * Real.log 2 * η * Real.sqrt L) / (σ * Real.sqrt L) =
        (1 + 9 * Real.log 2) / (σ * Real.sqrt L) + (3 * Real.sqrt 2 * Real.log 2 / σ) * η := by
      field_simp [ne_of_gt hσ_pos, ne_of_gt hrtL_pos]
    dsimp only [σ] at *; linarith only [hb, hdiv, hsplit, hsmall]
  have hη_budget : (3 * Real.sqrt 2 * Real.log 2 / σ) * η + Real.sqrt 3 * η = δ / 2 := by
    have h1 : (3 * Real.sqrt 2 * Real.log 2 / σ) * η + Real.sqrt 3 * η = C_η * η := by dsimp only [C_η]; ring
    rw [h1]; dsimp only [η]; field_simp [ne_of_gt hCη_pos]
  have hstep_L : ∀ j, j + (syracuseVals j N).sum < (j + 1) + (syracuseVals (j + 1) N).sum := fun j => by
    rw [syracuseVals_sum_succ]; have := syracuseVal_pos (syracuseIter_mod_two (Nat.odd_iff.mp hodd) j); omega
  constructor
  · intro r hr
    rcases exists_bracket_of_strictMono_rf (f := fun j => j + (syracuseVals j N).sum) (by simp [syracuseVals]) hstep_L (le_trans hr hLmp_ge) with
      ⟨j, hjm_p, ⟨hj_lt, hlo, hhi⟩ | ⟨rfl, heq⟩⟩
    · set j' : ℕ := min j ⌊c * L⌋₊
      refine ⟨j', min_le_right _ _, ?_⟩
      have herr := hland_err j r hj_lt hlo hhi
      have hj_dist : Int.natAbs ((j : ℤ) - (j' : ℤ)) ≤ h_K := by
        by_cases hle : j ≤ ⌊c * L⌋₊
        · simp [j', hle]
        · have hmin : j' = ⌊c * L⌋₊ := min_eq_right (le_of_not_ge hle)
          rw [hmin]
          have hdev_j := (abs_le.mp (hdev j (by omega))).2
          have hfl_c : c * L - 1 < (⌊c * L⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (c * L); linarith only [this]
          have hfl_cC : (⌊c_C * L⌋₊ : ℝ) ≤ c_C * L := Nat.floor_le (by positivity)
          have h3c : c_C * L = 3 * (c * L) := by dsimp only [c]; ring
          have hlo_R : ((j + (syracuseVals j N).sum : ℕ) : ℝ) ≤ (⌊c_C * L⌋₊ : ℝ) := Nat.cast_le.mpr (le_trans hlo hr)
          have hdiff_R : (j : ℝ) - (⌊c * L⌋₊ : ℝ) ≤ (h_K : ℝ) := by
            rw [Nat.cast_add] at hlo_R
            have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
            linarith only [hdev_j, hfl_c, hfl_cC, h3c, hlo_R, hgeom1, hMnn]
          have hj_le_nat : j - ⌊c * L⌋₊ ≤ h_K := by
            have h1 : ((j - ⌊c * L⌋₊ : ℕ) : ℝ) ≤ (h_K : ℝ) := by
              rw [Nat.cast_sub (le_of_not_ge hle)]; exact hdiff_R
            exact_mod_cast h1
          omega
      have hosc_jj' := hosc j j' (by omega) (le_trans (min_le_right _ _) (by omega)) hj_dist
      have htri := abs_sub_le (collatzLogProcess X ((r : ℝ) / L) N) (Real.sqrt 3 * syrWalkVal X j N) (Real.sqrt 3 * syrWalkVal X j' N)
      have hmul_osc : |Real.sqrt 3 * syrWalkVal X j N - Real.sqrt 3 * syrWalkVal X j' N| ≤ Real.sqrt 3 * η := by
        rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
        exact le_of_lt (mul_lt_mul_of_pos_left hosc_jj' (Real.sqrt_pos.mpr (by norm_num)))
      linarith only [htri, herr, hmul_osc, hη_budget]
    · have hmp1 : 1 ≤ m_p := by omega
      have hlo : (m_p - 1) + (syracuseVals (m_p - 1) N).sum ≤ r := by
        rw [← heq]; exact le_of_lt (by simpa [Nat.sub_add_cancel hmp1] using hstep_L (m_p - 1))
      have hhi : r ≤ ((m_p - 1) + 1) + (syracuseVals ((m_p - 1) + 1) N).sum := by rw [Nat.sub_add_cancel hmp1, heq]
      have herr := hland_err (m_p - 1) r (by omega) hlo hhi
      refine ⟨⌊c * L⌋₊, le_rfl, ?_⟩
      have hdev_j := (abs_le.mp (hdev (m_p - 1) (by omega))).2
      have hfl_c : c * L - 1 < (⌊c * L⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (c * L); linarith only [this]
      have hfl_cC : (⌊c_C * L⌋₊ : ℝ) ≤ c_C * L := Nat.floor_le (by positivity)
      have h3c : c_C * L = 3 * (c * L) := by dsimp only [c]; ring
      have hlo_R : (((m_p - 1) + (syracuseVals (m_p - 1) N).sum : ℕ) : ℝ) ≤ (⌊c_C * L⌋₊ : ℝ) := Nat.cast_le.mpr (le_trans hlo hr)
      have hdiff_R : ((m_p - 1 : ℕ) : ℝ) - (⌊c * L⌋₊ : ℝ) ≤ (h_K : ℝ) := by
        rw [Nat.cast_add] at hlo_R
        have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
        linarith only [hdev_j, hfl_c, hfl_cC, h3c, hlo_R, hgeom1, hMnn]
      have hj_dist : Int.natAbs (((m_p - 1 : ℕ) : ℤ) - (⌊c * L⌋₊ : ℤ)) ≤ h_K := by
        have hle1 : ⌊c * L⌋₊ ≤ m_p - 1 := by omega
        have h1 : ((m_p - 1 - ⌊c * L⌋₊ : ℕ) : ℝ) ≤ (h_K : ℝ) := by rw [Nat.cast_sub hle1]; exact hdiff_R
        have hnat : m_p - 1 - ⌊c * L⌋₊ ≤ h_K := by exact_mod_cast h1
        omega
      have hosc_jj' := hosc (m_p - 1) ⌊c * L⌋₊ (by omega) (by omega) hj_dist
      have htri := abs_sub_le (collatzLogProcess X ((r : ℝ) / L) N) (Real.sqrt 3 * syrWalkVal X (m_p - 1) N) (Real.sqrt 3 * syrWalkVal X ⌊c * L⌋₊ N)
      have hmul_osc : |Real.sqrt 3 * syrWalkVal X (m_p - 1) N - Real.sqrt 3 * syrWalkVal X ⌊c * L⌋₊ N| ≤ Real.sqrt 3 * η := by
        rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
        exact le_of_lt (mul_lt_mul_of_pos_left hosc_jj' (Real.sqrt_pos.mpr (by norm_num)))
      linarith only [htri, herr, hmul_osc, hη_budget]
  · intro j hj
    by_cases hLj : j + (syracuseVals j N).sum ≤ ⌊c_C * L⌋₊
    · refine ⟨j + (syracuseVals j N).sum, hLj, ?_⟩
      have herr := hland_err j (j + (syracuseVals j N).sum) (by omega) le_rfl (le_of_lt (hstep_L j))
      have hnn : 0 ≤ Real.sqrt 3 * η := by positivity
      linarith only [herr, hη_budget, hnn]
    · refine ⟨⌊c_C * L⌋₊, le_rfl, ?_⟩
      rcases exists_bracket_of_strictMono_rf (f := fun i => i + (syracuseVals i N).sum) (by simp [syracuseVals]) hstep_L hLmp_ge with
        ⟨j_r, hjrm, ⟨hjr_lt, hlo, hhi⟩ | ⟨rfl, heq⟩⟩
      · have herr := hland_err j_r ⌊c_C * L⌋₊ hjr_lt hlo hhi
        have hdev_jr := (abs_le.mp (hdev (j_r + 1) (by omega))).1
        have hfl_c : (⌊c * L⌋₊ : ℝ) ≤ c * L := Nat.floor_le (by positivity)
        have hfl_cC : c_C * L - 1 < (⌊c_C * L⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (c_C * L); linarith only [this]
        have h3c : c_C * L = 3 * (c * L) := by dsimp only [c]; ring
        have hj_R : (j : ℝ) ≤ c * L := le_trans (Nat.cast_le.mpr hj) hfl_c
        have hhi_R : (⌊c_C * L⌋₊ : ℝ) ≤ (((j_r + 1) + (syracuseVals (j_r + 1) N).sum : ℕ) : ℝ) := Nat.cast_le.mpr hhi
        have hj_gt_jr : j_r < j := by
          by_contra hle; push Not at hle
          have hmono : ∀ a b, a ≤ b → a + (syracuseVals a N).sum ≤ b + (syracuseVals b N).sum := by
            intro a b hab; induction b, hab using Nat.le_induction with
            | base => exact le_rfl
            | succ b _ ih => exact le_trans ih (le_of_lt (hstep_L b))
          have := le_trans (hmono j j_r hle) hlo; omega
        have hdiff_R : (j : ℝ) - (j_r : ℝ) ≤ (h_K : ℝ) := by
          push_cast at hdev_jr hhi_R
          have hMnn : 0 ≤ M_dev * Real.sqrt L := by positivity
          linarith only [hdev_jr, hj_R, hfl_cC, h3c, hhi_R, hgeom1, hMnn]
        have hj_dist : Int.natAbs ((j_r : ℤ) - (j : ℤ)) ≤ h_K := by
          have h1 : ((j - j_r : ℕ) : ℝ) ≤ (h_K : ℝ) := by rw [Nat.cast_sub (le_of_lt hj_gt_jr)]; exact hdiff_R
          have hnat : j - j_r ≤ h_K := by exact_mod_cast h1
          omega
        have hosc_jj' := hosc j_r j (by omega) (by omega) hj_dist
        have htri := abs_sub_le (collatzLogProcess X ((⌊c_C * L⌋₊ : ℝ) / L) N) (Real.sqrt 3 * syrWalkVal X j_r N) (Real.sqrt 3 * syrWalkVal X j N)
        have hmul_osc : |Real.sqrt 3 * syrWalkVal X j_r N - Real.sqrt 3 * syrWalkVal X j N| ≤ Real.sqrt 3 * η := by
          rw [← mul_sub, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
          exact le_of_lt (mul_lt_mul_of_pos_left hosc_jj' (Real.sqrt_pos.mpr (by norm_num)))
        linarith only [htri, herr, hmul_osc, hη_budget]
      · exfalso
        have hmono : ∀ a b, a ≤ b → a + (syracuseVals a N).sum ≤ b + (syracuseVals b N).sum := by
          intro a b hab; induction b, hab using Nat.le_induction with
          | base => exact le_rfl
          | succ b _ ih => exact le_trans ih (le_of_lt (hstep_L b))
        have := hmono j m_p (by omega); omega

/-! #### Universal `2^v`-Shell Lifting from `oddIcc (X / 2^v)` to ALL `[1, X]` (`probIcc X`) -/

private theorem twoVal_two_pow_mul_rf {M : ℕ} (hodd : Odd M) : ∀ v : ℕ, twoVal (2 ^ v * M) = v := by
  intro v; induction v with
  | zero => simp [twoVal_odd (Nat.odd_iff.mp hodd)]
  | succ v ih =>
      have hMpos : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hodd (by decide))
      have hne : 2 ^ (v + 1) * M ≠ 0 := by positivity
      have hev : (2 ^ (v + 1) * M) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      rw [twoVal_even hne hev, show 2 ^ (v + 1) * M / 2 = 2 ^ v * M by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)], ih]

/-- Universal fixed-`K₂` `2^v`-shell lift: if `probOddIcc (X / 2^v) (fun M => P X (2^v * M)) → p`
for every fixed `v : ℕ`, then `probIcc X (P X) → p`. -/
private theorem probIcc_tendsto_of_oddIcc_shells_rf (P : ℕ → ℕ → Prop) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hshell : ∀ v : ℕ, Filter.Tendsto (fun X : ℕ => probOddIcc (X / 2 ^ v) (fun M => P X (2 ^ v * M)))
      Filter.atTop (nhds p)) :
    Filter.Tendsto (fun X : ℕ => probIcc X (P X)) Filter.atTop (nhds p) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set K : ℕ := ⌈Real.log (4 / ε) / Real.log 2⌉₊ + 2
  have h2K_gt : 4 / ε < (2 : ℝ) ^ K := by
    have h1 : Real.log (4 / ε) / Real.log 2 < (K : ℝ) := by
      have hc := Nat.le_ceil (Real.log (4 / ε) / Real.log 2)
      have h2 : (⌈Real.log (4 / ε) / Real.log 2⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast (show ⌈Real.log (4 / ε) / Real.log 2⌉₊ + 1 ≤ K by omega)
      linarith only [hc, h2]
    have h2 := Real.exp_lt_exp.mpr ((div_lt_iff₀ log_two_pos_rf).mp h1)
    rwa [Real.exp_log (by positivity), ← Real.log_pow, Real.exp_log (by positivity)] at h2
  have hshell_X : ∀ v : ℕ, ∃ X_v : ℕ, ∀ X ≥ X_v,
      |probOddIcc (X / 2 ^ v) (fun M => P X (2 ^ v * M)) - p| < ε / 2 := fun v => by
    obtain ⟨X_v, hXv⟩ := (Metric.tendsto_atTop.mp (hshell v)) (ε / 2) (by positivity)
    exact ⟨X_v, fun X hX => by have := hXv X hX; rwa [Real.dist_eq] at this⟩
  choose Xv hXv using hshell_X
  set X₀ : ℕ := max (2 ^ K + 2) ((Finset.range K).sup Xv)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by have : 2 ^ K + 2 ≤ X := le_trans (le_max_left _ _) hX; have := Nat.two_pow_pos K; omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  set S_hi : Finset ℕ := (Finset.Icc 1 X).filter (fun n => K ≤ twoVal n)
  set S_v : ℕ → Finset ℕ := fun v => (oddIcc (X / 2 ^ v)).image (fun M => 2 ^ v * M)
  have hinj : ∀ v : ℕ, Set.InjOn (fun M => 2 ^ v * M) (oddIcc (X / 2 ^ v) : Set ℕ) := fun v a _ b _ h =>
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) h
  have hS_v_mem : ∀ v n, n ∈ S_v v ↔ n ∈ Finset.Icc 1 X ∧ twoVal n = v := by
    intro v n; simp only [S_v, Finset.mem_image, oddIcc, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨M, ⟨⟨hM1, hMX⟩, hModd⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos (Nat.two_pow_pos v) hM1, ?_⟩, twoVal_two_pow_mul_rf hModd v⟩
      have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mp hMX; linarith [Nat.mul_comm M (2 ^ v)]
    · rintro ⟨⟨hn1, hnX⟩, htv⟩
      refine ⟨stripTwos n, ⟨⟨stripTwos_pos hn1, ?_⟩, Nat.odd_iff.mpr (stripTwos_mod_two hn1)⟩, ?_⟩
      · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos v), Nat.mul_comm, ← htv, twoVal_mul_stripTwos n]; exact hnX
      · rw [← htv, twoVal_mul_stripTwos n]
  have hpart : Finset.Icc 1 X = S_hi ∪ (Finset.range K).biUnion S_v := by
    ext n; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, S_hi, Finset.mem_filter]
    constructor
    · intro hn
      by_cases hK : K ≤ twoVal n
      · exact Or.inl ⟨hn, hK⟩
      · exact Or.inr ⟨twoVal n, not_le.mp hK, (hS_v_mem (twoVal n) n).mpr ⟨hn, rfl⟩⟩
    · rintro (⟨hn, _⟩ | ⟨v, _, hnv⟩)
      · exact hn
      · exact ((hS_v_mem v n).mp hnv).1
  have hdisj : Disjoint S_hi ((Finset.range K).biUnion S_v) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have hge := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_biUnion.mp h2 with ⟨v, hv, hnv⟩
    have := Finset.mem_range.mp hv; have := ((hS_v_mem v n).mp hnv).2; omega
  have hpair : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S_v := by
    intro v₁ _ v₂ _ hne; show Disjoint (S_v v₁) (S_v v₂)
    rw [Finset.disjoint_left]; intro n h1 h2
    exact hne (((hS_v_mem v₁ n).mp h1).2.symm.trans ((hS_v_mem v₂ n).mp h2).2)
  have hcard_Sv : ∀ v, (S_v v).card = (oddIcc (X / 2 ^ v)).card := fun v => Finset.card_image_of_injOn (hinj v)
  have hcard_Sv_P : ∀ v, (@Finset.filter ℕ (P X) (Classical.decPred _) (S_v v)).card =
      (@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card := by
    intro v
    classical
    have hfilt : @Finset.filter ℕ (P X) (Classical.decPred _) (S_v v) =
        (@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).image (fun M => 2 ^ v * M) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_image, S_v]
      constructor
      · rintro ⟨⟨M, hM, rfl⟩, hp⟩; exact ⟨M, ⟨hM, hp⟩, rfl⟩
      · rintro ⟨M, ⟨hM, hp⟩, rfl⟩; exact ⟨⟨M, hM, rfl⟩, hp⟩
    rw [hfilt]; exact Finset.card_image_of_injOn ((hinj v).mono (fun M hM => (Finset.mem_filter.mp hM).1))
  have hcard_total : (X : ℝ) = (S_hi.card : ℝ) + ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
    have hnat : X = S_hi.card + ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card := by
      calc X = (Finset.Icc 1 X).card := by rw [Nat.card_Icc]; omega
        _ = S_hi.card + ∑ v ∈ Finset.range K, (S_v v).card := by
              rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
        _ = S_hi.card + ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card := by
              congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv v
    exact_mod_cast hnat
  have hcard_P : ((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) =
      ((@Finset.filter ℕ (P X) (Classical.decPred _) S_hi).card : ℝ) +
        ∑ v ∈ Finset.range K, ((@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) := by
    have hpartP : @Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X) =
        (@Finset.filter ℕ (P X) (Classical.decPred _) S_hi) ∪
          (Finset.range K).biUnion (fun v => @Finset.filter ℕ (P X) (Classical.decPred _) (S_v v)) := by
      rw [hpart, Finset.filter_union, Finset.filter_biUnion]
    have hdisjP : Disjoint (@Finset.filter ℕ (P X) (Classical.decPred _) S_hi)
        ((Finset.range K).biUnion (fun v => @Finset.filter ℕ (P X) (Classical.decPred _) (S_v v))) := by
      classical
      rw [← Finset.filter_biUnion]; exact Finset.disjoint_filter_filter hdisj
    have hpairP : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun v => @Finset.filter ℕ (P X) (Classical.decPred _) (S_v v)) := by
      classical
      exact fun v₁ hv₁ v₂ hv₂ hne => Finset.disjoint_filter_filter (hpair hv₁ hv₂ hne)
    have hnat : (@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card =
        (@Finset.filter ℕ (P X) (Classical.decPred _) S_hi).card +
          ∑ v ∈ Finset.range K, (@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card := by
      rw [hpartP, Finset.card_union_of_disjoint hdisjP, Finset.card_biUnion hpairP]
      congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv_P v
    exact_mod_cast hnat
  have hShi_le : (S_hi.card : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K := by
    have hsub : S_hi ⊆ (Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hKge⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
      have hdvd : 2 ^ K ∣ n := by rw [← twoVal_mul_stripTwos n]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hKge) _
      refine Finset.mem_image.mpr ⟨n / 2 ^ K, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnX⟩, Nat.mul_div_cancel' hdvd⟩
      rcases hdvd with ⟨q, hq⟩
      have hqpos : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq; omega
      rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos K)]; exact hqpos
    have hnat : S_hi.card ≤ X / 2 ^ K := by
      calc S_hi.card ≤ ((Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / 2 ^ K)).card := Finset.card_image_le
        _ = X / 2 ^ K := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ K by positivity)]
    have hmul : S_hi.card * 2 ^ K ≤ X := le_trans (Nat.mul_le_mul_right (2 ^ K) hnat) (Nat.div_mul_le_self X (2 ^ K))
    exact_mod_cast hmul
  have hnum : |((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) - p * (X : ℝ)| ≤
      (ε / 2) * (X : ℝ) + (S_hi.card : ℝ) := by
    have hsplit : ((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) - p * (X : ℝ) =
        (((@Finset.filter ℕ (P X) (Classical.decPred _) S_hi).card : ℝ) - p * (S_hi.card : ℝ)) +
          ∑ v ∈ Finset.range K,
            (((@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) -
              p * ((oddIcc (X / 2 ^ v)).card : ℝ)) := by
      rw [hcard_P, hcard_total, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    have hcore : |((@Finset.filter ℕ (P X) (Classical.decPred _) S_hi).card : ℝ) - p * (S_hi.card : ℝ)| ≤ (S_hi.card : ℝ) := by
      classical
      have hle : ((@Finset.filter ℕ (P X) (Classical.decPred _) S_hi).card : ℝ) ≤ (S_hi.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_filter_le _ _)
      have hnn1 : (0 : ℝ) ≤ ((@Finset.filter ℕ (P X) (Classical.decPred _) S_hi).card : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ (S_hi.card : ℝ) := Nat.cast_nonneg _
      exact abs_le.mpr ⟨by nlinarith only [hp0, hp1, hnn1, hnn2], by nlinarith only [hp0, hle, hnn2]⟩
    have hsum_le : |∑ v ∈ Finset.range K,
          (((@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) -
            p * ((oddIcc (X / 2 ^ v)).card : ℝ))| ≤
        (ε / 2) * ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
      calc _ ≤ ∑ v ∈ Finset.range K,
              |((@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) -
                p * ((oddIcc (X / 2 ^ v)).card : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ Finset.range K, (ε / 2) * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
              apply Finset.sum_le_sum; intro v hv
              by_cases hc : (oddIcc (X / 2 ^ v)).card = 0
              · have hf0 : (@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card = 0 := by
                  classical
                  exact Nat.eq_zero_of_le_zero (hc ▸ Finset.card_filter_le _ _)
                rw [hc, hf0]; simp
              · have hc_pos : (0 : ℝ) < ((oddIcc (X / 2 ^ v)).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
                have hXv_le : Xv v ≤ X := le_trans (Finset.le_sup (f := Xv) hv) (le_trans (le_max_right _ _) hX)
                have hsh := hXv v X hXv_le
                unfold probOddIcc at hsh
                have heq : ((@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) -
                    p * ((oddIcc (X / 2 ^ v)).card : ℝ) =
                    (((@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) /
                      ((oddIcc (X / 2 ^ v)).card : ℝ) - p) * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
                  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hc_pos)]
                rw [heq, abs_mul, abs_of_pos hc_pos]
                exact mul_le_mul_of_nonneg_right (le_of_lt hsh) (le_of_lt hc_pos)
        _ = (ε / 2) * ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by rw [Finset.mul_sum]
    have hsum_le_X : ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
      linarith only [hcard_total, Nat.cast_nonneg (α := ℝ) S_hi.card]
    have htri := abs_add_le
      (((@Finset.filter ℕ (P X) (Classical.decPred _) S_hi).card : ℝ) - p * (S_hi.card : ℝ))
      (∑ v ∈ Finset.range K,
        (((@Finset.filter ℕ (fun M => P X (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) -
          p * ((oddIcc (X / 2 ^ v)).card : ℝ)))
    have hmul_X := mul_le_mul_of_nonneg_left hsum_le_X (show 0 ≤ ε / 2 by positivity)
    linarith only [htri, hcore, hsum_le, hmul_X]
  rw [Real.dist_eq]; unfold probIcc
  have hdiv : |((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) / (X : ℝ) - p| =
      |((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) - p * (X : ℝ)| / (X : ℝ) := by
    have heq : ((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) / (X : ℝ) - p =
        (((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) - p * (X : ℝ)) / (X : ℝ) := by
      rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hX_pos)]
    rw [heq, abs_div, abs_of_pos hX_pos]
  rw [hdiv, div_lt_iff₀ hX_pos]
  have h1_lt : 1 / (2 : ℝ) ^ K < ε / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hmul := (div_lt_iff₀ hε).mp h2K_gt
    have hrew : ε * (2 : ℝ) ^ K = (2 : ℝ) ^ K * ε := mul_comm _ _
    linarith only [hmul, hrew]
  have hShi_lt : (S_hi.card : ℝ) < (ε / 2) * (X : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right h1_lt hX_pos
    rw [one_div_mul_eq_div] at h1
    linarith only [hShi_le, h1]
  linarith only [hnum, hShi_lt]

/-! #### Deterministic `2^v`-Shell Hausdorff Coupling (`compLogProcess` & `collatzLogProcess`) -/

/-- Universal deterministic `2^v`-shell transfer: if `F X r (2^v M)` is deterministically Hausdorff-close
to `(√(log Y) / √(log X)) * F Y r' M` (for `Y = X / 2^v` and all `M ≥ 1`), then all 3 extremal laws
on `oddIcc Y` lift directly to the `v`-shell `oddIcc (X / 2^v)` and hence to `probIcc X`! -/
private theorem probIcc_extremals_of_shell_hausdorff_rf
    (F : ℕ → ℕ → ℕ → ℝ) (R : ℕ → ℕ) {scale : ℝ} (hscale : 0 < scale)
    (hshell_det : ∀ (v : ℕ) {δ : ℝ}, 0 < δ → ∃ X₀ : ℕ, 2 * 2 ^ v + 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let Y := X / 2 ^ v
      let α := Real.sqrt (Real.log (Y : ℝ)) / Real.sqrt (Real.log (X : ℝ))
      (1 / 2 : ℝ) ≤ α ∧ α ≤ 1 ∧ 1 - α ≤ δ ∧
      ∀ M : ℕ, 1 ≤ M →
        (∀ r ≤ R X, ∃ r' ≤ R Y, |F X r (2 ^ v * M) - α * F Y r' M| ≤ δ) ∧
        (∀ r' ≤ R Y, ∃ r ≤ R X, |F X r (2 ^ v * M) - α * F Y r' M| ≤ δ))
    (hodd_max : ∀ {u : ℝ}, 0 ≤ u → Filter.Tendsto (fun Y => probOddIcc Y (fun M => ∀ r ≤ R Y, F Y r M ≤ u * scale))
      Filter.atTop (nhds (2 * gaussianCDF u - 1)))
    (hodd_min : ∀ {u : ℝ}, 0 ≤ u → Filter.Tendsto (fun Y => probOddIcc Y (fun M => ∀ r ≤ R Y, -(u * scale) ≤ F Y r M))
      Filter.atTop (nhds (2 * gaussianCDF u - 1)))
    (hodd_two : ∀ {u : ℝ}, 0 ≤ u → Filter.Tendsto (fun Y => probOddIcc Y (fun M => ∀ r ≤ R Y, |F Y r M| ≤ u * scale))
      Filter.atTop (nhds (bmSupCDF u))) :
    (∀ {z : ℝ}, 0 ≤ z → Filter.Tendsto (fun X => probIcc X (fun n => ∀ r ≤ R X, F X r n ≤ z * scale))
      Filter.atTop (nhds (2 * gaussianCDF z - 1))) ∧
    (∀ {z : ℝ}, 0 ≤ z → Filter.Tendsto (fun X => probIcc X (fun n => ∀ r ≤ R X, -(z * scale) ≤ F X r n))
      Filter.atTop (nhds (2 * gaussianCDF z - 1))) ∧
    (∀ {z : ℝ}, 0 ≤ z → Filter.Tendsto (fun X => probIcc X (fun n => ∀ r ≤ R X, |F X r n| ≤ z * scale))
      Filter.atTop (nhds (bmSupCDF z))) := by
  have hdiv_tendsto : ∀ v : ℕ, Filter.Tendsto (fun X : ℕ => X / 2 ^ v) Filter.atTop Filter.atTop := fun v =>
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b * 2 ^ v, fun X hX => (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr hX⟩
  have hmax_shell_pos : ∀ (v : ℕ) {u : ℝ}, 0 < u →
      Filter.Tendsto (fun X => probOddIcc (X / 2 ^ v) (fun M => ∀ r ≤ R X, F X r (2 ^ v * M) ≤ u * scale))
        Filter.atTop (nhds (2 * gaussianCDF u - 1)) := by
    intro v u hu; rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (u / 4) (ε / 16)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_u : δ ≤ u / 4 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 16 := min_le_right _ _
    set δ_det : ℝ := min (δ * scale / 2) (δ / (2 * (u + 1)))
    have hδdet_pos : 0 < δ_det := lt_min (by positivity) (by positivity)
    obtain ⟨X₁, _, hdet⟩ := hshell_det v hδdet_pos
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp ((hodd_max (show 0 ≤ u - 2 * δ by linarith only [hu, hδ_u])).comp (hdiv_tendsto v))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp ((hodd_max (show 0 ≤ u + 2 * δ by linarith only [hu, hδ_pos])).comp (hdiv_tendsto v))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    obtain ⟨hα_lo, hα_le1, h1mα, hM_det⟩ := hdet hX1
    set Y : ℕ := X / 2 ^ v with hY_def
    set α : ℝ := Real.sqrt (Real.log (Y : ℝ)) / Real.sqrt (Real.log (X : ℝ))
    have hα_pos : 0 < α := by linarith only [hα_lo]
    have hup_ineq : (u + δ_det / scale) / α ≤ u + 2 * δ := by
      rw [div_le_iff₀ hα_pos]
      have h1 : δ_det / scale ≤ δ / 2 := (div_le_iff₀ hscale).mpr (by linarith only [min_le_left (δ * scale / 2) (δ / (2 * (u + 1)))])
      have h2 : (1 - α) * (u + 2 * δ) ≤ δ := by
        have h3 : 1 - α ≤ δ / (2 * (u + 1)) := le_trans h1mα (min_le_right _ _)
        have h4 : u + 2 * δ ≤ 2 * (u + 1) := by linarith only [hu, hδ_u]
        have h5 := mul_le_mul h3 h4 (by linarith only [hu, hδ_pos]) (by positivity)
        rwa [div_mul_cancel₀ _ (show 2 * (u + 1) ≠ 0 by linarith only [hu])] at h5
      have hexp : (1 - α) * (u + 2 * δ) = (u + 2 * δ) - (u + 2 * δ) * α := by ring
      linarith only [h1, h2, hexp, hδ_pos]
    have hlo_ineq : α * ((u - 2 * δ) * scale) + δ_det ≤ u * scale := by
      have h1 : δ_det ≤ δ * scale / 2 := min_le_left _ _
      have h2 : α * ((u - 2 * δ) * scale) ≤ (u - 2 * δ) * scale :=
        mul_le_of_le_one_left (mul_nonneg (by linarith only [hu, hδ_u]) (le_of_lt hscale)) hα_le1
      have h3 : (u - 2 * δ) * scale + δ * scale / 2 ≤ u * scale := by
        have := mul_le_mul_of_nonneg_right (show (u - 2 * δ) + δ / 2 ≤ u by linarith only [hδ_pos]) (le_of_lt hscale)
        linarith only [this, add_mul (u - 2 * δ) (δ / 2) scale]
      linarith only [h1, h2, h3]
    have hup : probOddIcc Y (fun M => ∀ r ≤ R X, F X r (2 ^ v * M) ≤ u * scale) ≤
        probOddIcc Y (fun M => ∀ r' ≤ R Y, F Y r' M ≤ (u + 2 * δ) * scale) := by
      apply probOddIcc_mono; intro M hM hF r' hr'
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
      rcases (hM_det M hM1).2 r' hr' with ⟨r, hr, hdiff⟩
      have h1 := (abs_le.mp hdiff).1; have h2 := hF r hr
      have h3 : α * F Y r' M ≤ (u + δ_det / scale) * scale := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hscale)]; linarith only [h1, h2]
      have h4 : F Y r' M ≤ ((u + δ_det / scale) / α) * scale := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos, mul_comm]; exact h3
      exact le_trans h4 (mul_le_mul_of_nonneg_right hup_ineq (le_of_lt hscale))
    have hlo : probOddIcc Y (fun M => ∀ r' ≤ R Y, F Y r' M ≤ (u - 2 * δ) * scale) ≤
        probOddIcc Y (fun M => ∀ r ≤ R X, F X r (2 ^ v * M) ≤ u * scale) := by
      apply probOddIcc_mono; intro M hM hF r hr
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
      rcases (hM_det M hM1).1 r hr with ⟨r', hr', hdiff⟩
      have h1 := (abs_le.mp hdiff).2; have h2 := mul_le_mul_of_nonneg_left (hF r' hr') (le_of_lt hα_pos)
      linarith only [h1, h2, hlo_ineq]
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    dsimp only [Function.comp] at hb2 hb3; rw [← hY_def] at hb2 hb3
    have hlip1 := gaussianCDF_lipschitz_one_rf (u + 2 * δ) u
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith only [hδ_pos]))),
      abs_of_nonneg (by linarith only [hδ_pos] : 0 ≤ (u + 2 * δ) - u)] at hlip1
    have hlip2 := gaussianCDF_lipschitz_one_rf u (u - 2 * δ)
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith only [hδ_pos]))),
      abs_of_nonneg (by linarith only [hδ_pos] : 0 ≤ u - (u - 2 * δ))] at hlip2
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith only [hlo, hb2, hlip2, hδ_ε, hε],
      by linarith only [hup, hb3, hlip1, hδ_ε, hε]⟩
  have hmin_shell_pos : ∀ (v : ℕ) {u : ℝ}, 0 < u →
      Filter.Tendsto (fun X => probOddIcc (X / 2 ^ v) (fun M => ∀ r ≤ R X, -(u * scale) ≤ F X r (2 ^ v * M)))
        Filter.atTop (nhds (2 * gaussianCDF u - 1)) := by
    intro v u hu; rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (u / 4) (ε / 16)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_u : δ ≤ u / 4 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 16 := min_le_right _ _
    set δ_det : ℝ := min (δ * scale / 2) (δ / (2 * (u + 1)))
    have hδdet_pos : 0 < δ_det := lt_min (by positivity) (by positivity)
    obtain ⟨X₁, _, hdet⟩ := hshell_det v hδdet_pos
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp ((hodd_min (show 0 ≤ u - 2 * δ by linarith only [hu, hδ_u])).comp (hdiv_tendsto v))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp ((hodd_min (show 0 ≤ u + 2 * δ by linarith only [hu, hδ_pos])).comp (hdiv_tendsto v))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    obtain ⟨hα_lo, hα_le1, h1mα, hM_det⟩ := hdet hX1
    set Y : ℕ := X / 2 ^ v with hY_def
    set α : ℝ := Real.sqrt (Real.log (Y : ℝ)) / Real.sqrt (Real.log (X : ℝ))
    have hα_pos : 0 < α := by linarith only [hα_lo]
    have hup_ineq : (u + δ_det / scale) / α ≤ u + 2 * δ := by
      rw [div_le_iff₀ hα_pos]
      have h1 : δ_det / scale ≤ δ / 2 := (div_le_iff₀ hscale).mpr (by linarith only [min_le_left (δ * scale / 2) (δ / (2 * (u + 1)))])
      have h2 : (1 - α) * (u + 2 * δ) ≤ δ := by
        have h3 : 1 - α ≤ δ / (2 * (u + 1)) := le_trans h1mα (min_le_right _ _)
        have h4 : u + 2 * δ ≤ 2 * (u + 1) := by linarith only [hu, hδ_u]
        have h5 := mul_le_mul h3 h4 (by linarith only [hu, hδ_pos]) (by positivity)
        rwa [div_mul_cancel₀ _ (show 2 * (u + 1) ≠ 0 by linarith only [hu])] at h5
      have hexp : (1 - α) * (u + 2 * δ) = (u + 2 * δ) - (u + 2 * δ) * α := by ring
      linarith only [h1, h2, hexp, hδ_pos]
    have hlo_ineq : α * ((u - 2 * δ) * scale) + δ_det ≤ u * scale := by
      have h1 : δ_det ≤ δ * scale / 2 := min_le_left _ _
      have h2 : α * ((u - 2 * δ) * scale) ≤ (u - 2 * δ) * scale :=
        mul_le_of_le_one_left (mul_nonneg (by linarith only [hu, hδ_u]) (le_of_lt hscale)) hα_le1
      have h3 : (u - 2 * δ) * scale + δ * scale / 2 ≤ u * scale := by
        have := mul_le_mul_of_nonneg_right (show (u - 2 * δ) + δ / 2 ≤ u by linarith only [hδ_pos]) (le_of_lt hscale)
        linarith only [this, add_mul (u - 2 * δ) (δ / 2) scale]
      linarith only [h1, h2, h3]
    have hup : probOddIcc Y (fun M => ∀ r ≤ R X, -(u * scale) ≤ F X r (2 ^ v * M)) ≤
        probOddIcc Y (fun M => ∀ r' ≤ R Y, -((u + 2 * δ) * scale) ≤ F Y r' M) := by
      apply probOddIcc_mono; intro M hM hF r' hr'
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
      rcases (hM_det M hM1).2 r' hr' with ⟨r, hr, hdiff⟩
      have h1 := (abs_le.mp hdiff).2; have h2 := hF r hr
      have h3 : α * (-F Y r' M) ≤ (u + δ_det / scale) * scale := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hscale)]; linarith only [h1, h2]
      have h4 : -F Y r' M ≤ ((u + δ_det / scale) / α) * scale := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos, mul_comm]; exact h3
      have h5 := le_trans h4 (mul_le_mul_of_nonneg_right hup_ineq (le_of_lt hscale))
      linarith only [h5]
    have hlo : probOddIcc Y (fun M => ∀ r' ≤ R Y, -((u - 2 * δ) * scale) ≤ F Y r' M) ≤
        probOddIcc Y (fun M => ∀ r ≤ R X, -(u * scale) ≤ F X r (2 ^ v * M)) := by
      apply probOddIcc_mono; intro M hM hF r hr
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
      rcases (hM_det M hM1).1 r hr with ⟨r', hr', hdiff⟩
      have h1 := (abs_le.mp hdiff).1; have h2 := mul_le_mul_of_nonneg_left (hF r' hr') (le_of_lt hα_pos)
      linarith only [h1, h2, hlo_ineq]
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    dsimp only [Function.comp] at hb2 hb3; rw [← hY_def] at hb2 hb3
    have hlip1 := gaussianCDF_lipschitz_one_rf (u + 2 * δ) u
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith only [hδ_pos]))),
      abs_of_nonneg (by linarith only [hδ_pos] : 0 ≤ (u + 2 * δ) - u)] at hlip1
    have hlip2 := gaussianCDF_lipschitz_one_rf u (u - 2 * δ)
    rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono (by linarith only [hδ_pos]))),
      abs_of_nonneg (by linarith only [hδ_pos] : 0 ≤ u - (u - 2 * δ))] at hlip2
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith only [hlo, hb2, hlip2, hδ_ε, hε],
      by linarith only [hup, hb3, hlip1, hδ_ε, hε]⟩
  have htwo_shell_pos : ∀ (v : ℕ) {u : ℝ}, 0 < u →
      Filter.Tendsto (fun X => probOddIcc (X / 2 ^ v) (fun M => ∀ r ≤ R X, |F X r (2 ^ v * M)| ≤ u * scale))
        Filter.atTop (nhds (bmSupCDF u)) := by
    intro v u hu; rw [Metric.tendsto_atTop]; intro ε hε
    set δ : ℝ := min (u / 4) (ε / 16)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
    have hδ_u : δ ≤ u / 4 := min_le_left _ _
    have hδ_ε : δ ≤ ε / 16 := min_le_right _ _
    set δ_det : ℝ := min (δ * scale / 2) (δ / (2 * (u + 1)))
    have hδdet_pos : 0 < δ_det := lt_min (by positivity) (by positivity)
    obtain ⟨X₁, _, hdet⟩ := hshell_det v hδdet_pos
    obtain ⟨X₂, hX₂⟩ := (Metric.tendsto_atTop.mp ((hodd_two (show 0 ≤ u - 2 * δ by linarith only [hu, hδ_u])).comp (hdiv_tendsto v))) (ε / 4) (by positivity)
    obtain ⟨X₃, hX₃⟩ := (Metric.tendsto_atTop.mp ((hodd_two (show 0 ≤ u + 2 * δ by linarith only [hu, hδ_pos])).comp (hdiv_tendsto v))) (ε / 4) (by positivity)
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hX1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    obtain ⟨hα_lo, hα_le1, h1mα, hM_det⟩ := hdet hX1
    set Y : ℕ := X / 2 ^ v with hY_def
    set α : ℝ := Real.sqrt (Real.log (Y : ℝ)) / Real.sqrt (Real.log (X : ℝ))
    have hα_pos : 0 < α := by linarith only [hα_lo]
    have hup_ineq : (u + δ_det / scale) / α ≤ u + 2 * δ := by
      rw [div_le_iff₀ hα_pos]
      have h1 : δ_det / scale ≤ δ / 2 := (div_le_iff₀ hscale).mpr (by linarith only [min_le_left (δ * scale / 2) (δ / (2 * (u + 1)))])
      have h2 : (1 - α) * (u + 2 * δ) ≤ δ := by
        have h3 : 1 - α ≤ δ / (2 * (u + 1)) := le_trans h1mα (min_le_right _ _)
        have h4 : u + 2 * δ ≤ 2 * (u + 1) := by linarith only [hu, hδ_u]
        have h5 := mul_le_mul h3 h4 (by linarith only [hu, hδ_pos]) (by positivity)
        rwa [div_mul_cancel₀ _ (show 2 * (u + 1) ≠ 0 by linarith only [hu])] at h5
      have hexp : (1 - α) * (u + 2 * δ) = (u + 2 * δ) - (u + 2 * δ) * α := by ring
      linarith only [h1, h2, hexp, hδ_pos]
    have hlo_ineq : α * ((u - 2 * δ) * scale) + δ_det ≤ u * scale := by
      have h1 : δ_det ≤ δ * scale / 2 := min_le_left _ _
      have h2 : α * ((u - 2 * δ) * scale) ≤ (u - 2 * δ) * scale :=
        mul_le_of_le_one_left (mul_nonneg (by linarith only [hu, hδ_u]) (le_of_lt hscale)) hα_le1
      have h3 : (u - 2 * δ) * scale + δ * scale / 2 ≤ u * scale := by
        have := mul_le_mul_of_nonneg_right (show (u - 2 * δ) + δ / 2 ≤ u by linarith only [hδ_pos]) (le_of_lt hscale)
        linarith only [this, add_mul (u - 2 * δ) (δ / 2) scale]
      linarith only [h1, h2, h3]
    have hup : probOddIcc Y (fun M => ∀ r ≤ R X, |F X r (2 ^ v * M)| ≤ u * scale) ≤
        probOddIcc Y (fun M => ∀ r' ≤ R Y, |F Y r' M| ≤ (u + 2 * δ) * scale) := by
      apply probOddIcc_mono; intro M hM hF r' hr'
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
      rcases (hM_det M hM1).2 r' hr' with ⟨r, hr, hdiff⟩
      have h1 := abs_le.mp hdiff; have h2 := abs_le.mp (hF r hr)
      have h3 : α * |F Y r' M| ≤ (u + δ_det / scale) * scale := by
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hscale), ← abs_of_pos hα_pos, ← abs_mul]
        exact abs_le.mpr ⟨by linarith only [h1.2, h2.1], by linarith only [h1.1, h2.2]⟩
      have h4 : |F Y r' M| ≤ ((u + δ_det / scale) / α) * scale := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos, mul_comm]; exact h3
      exact le_trans h4 (mul_le_mul_of_nonneg_right hup_ineq (le_of_lt hscale))
    have hlo : probOddIcc Y (fun M => ∀ r' ≤ R Y, |F Y r' M| ≤ (u - 2 * δ) * scale) ≤
        probOddIcc Y (fun M => ∀ r ≤ R X, |F X r (2 ^ v * M)| ≤ u * scale) := by
      apply probOddIcc_mono; intro M hM hF r hr
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
      rcases (hM_det M hM1).1 r hr with ⟨r', hr', hdiff⟩
      have h1 := abs_le.mp hdiff; have h2 := abs_le.mp (hF r' hr')
      have h2a := mul_le_mul_of_nonneg_left h2.1 (le_of_lt hα_pos)
      have h2b := mul_le_mul_of_nonneg_left h2.2 (le_of_lt hα_pos)
      exact abs_le.mpr ⟨by linarith only [h1.1, h2a, hlo_ineq], by linarith only [h1.2, h2b, hlo_ineq]⟩
    have hb2 := (abs_lt.mp (by have hd := hX₂ X hX2; rwa [Real.dist_eq] at hd)).1
    have hb3 := (abs_lt.mp (by have hd := hX₃ X hX3; rwa [Real.dist_eq] at hd)).2
    dsimp only [Function.comp] at hb2 hb3; rw [← hY_def] at hb2 hb3
    have hlip1 := bmSupCDF_lipschitz (le_of_lt hu) (by linarith only [hδ_pos] : u ≤ u + 2 * δ)
    have hlip2 := bmSupCDF_lipschitz (show 0 ≤ u - 2 * δ by linarith only [hu, hδ_u]) (by linarith only [hδ_pos] : u - 2 * δ ≤ u)
    rw [Real.dist_eq]; exact abs_lt.mpr ⟨by linarith only [hlo, hb2, hlip2.2.1, hlip2.2.2, hδ_ε, hε],
      by linarith only [hup, hb3, hlip1.2.1, hlip1.2.2, hδ_ε, hε]⟩
  refine ⟨fun {z} hz => ?_, fun {z} hz => ?_, fun {z} hz => ?_⟩
  · rcases eq_or_lt_of_le hz with rfl | hz_pos
    · rw [gaussianCDF_zero, show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, Metric.tendsto_atTop]; intro ε hε
      set u : ℝ := ε / 4; have hu : 0 < u := by positivity
      have hp0 : 0 ≤ 2 * gaussianCDF u - 1 := by linarith [gaussianCDF_mono (le_of_lt hu), gaussianCDF_zero]
      have hp1 : 2 * gaussianCDF u - 1 ≤ 1 := by linarith [(gaussianCDF_pos_and_lt_one u).2]
      have hlim := probIcc_tendsto_of_oddIcc_shells_rf (fun X n => ∀ r ≤ R X, F X r n ≤ u * scale) hp0 hp1 (fun v => hmax_shell_pos v hu)
      obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 4) (by positivity)
      refine ⟨X₀, fun X hX => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (probIcc_nonneg X _)]
      have hmono : probIcc X (fun n => ∀ r ≤ R X, F X r n ≤ 0 * scale) ≤ probIcc X (fun n => ∀ r ≤ R X, F X r n ≤ u * scale) :=
        probIcc_mono X fun n _ hN r hr => le_trans (hN r hr) (by rw [zero_mul]; positivity)
      have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
      have hlip := gaussianCDF_lipschitz_one_rf u 0
      rw [gaussianCDF_zero, abs_of_nonneg (by linarith [gaussianCDF_mono (le_of_lt hu), gaussianCDF_zero]),
        sub_zero, abs_of_pos hu] at hlip
      dsimp only [u] at hlip; linarith only [hmono, hbd, hlip, hε]
    · have hp0 : 0 ≤ 2 * gaussianCDF z - 1 := by linarith [gaussianCDF_mono (le_of_lt hz_pos), gaussianCDF_zero]
      have hp1 : 2 * gaussianCDF z - 1 ≤ 1 := by linarith [(gaussianCDF_pos_and_lt_one z).2]
      exact probIcc_tendsto_of_oddIcc_shells_rf (fun X n => ∀ r ≤ R X, F X r n ≤ z * scale) hp0 hp1 (fun v => hmax_shell_pos v hz_pos)
  · rcases eq_or_lt_of_le hz with rfl | hz_pos
    · rw [gaussianCDF_zero, show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, Metric.tendsto_atTop]; intro ε hε
      set u : ℝ := ε / 4; have hu : 0 < u := by positivity
      have hp0 : 0 ≤ 2 * gaussianCDF u - 1 := by linarith [gaussianCDF_mono (le_of_lt hu), gaussianCDF_zero]
      have hp1 : 2 * gaussianCDF u - 1 ≤ 1 := by linarith [(gaussianCDF_pos_and_lt_one u).2]
      have hlim := probIcc_tendsto_of_oddIcc_shells_rf (fun X n => ∀ r ≤ R X, -(u * scale) ≤ F X r n) hp0 hp1 (fun v => hmin_shell_pos v hu)
      obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 4) (by positivity)
      refine ⟨X₀, fun X hX => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (probIcc_nonneg X _)]
      have hmono : probIcc X (fun n => ∀ r ≤ R X, -(0 * scale) ≤ F X r n) ≤ probIcc X (fun n => ∀ r ≤ R X, -(u * scale) ≤ F X r n) :=
        probIcc_mono X fun n _ hN r hr => le_trans (by rw [zero_mul, neg_zero]; linarith [mul_pos hu hscale]) (hN r hr)
      have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
      have hlip := gaussianCDF_lipschitz_one_rf u 0
      rw [gaussianCDF_zero, abs_of_nonneg (by linarith [gaussianCDF_mono (le_of_lt hu), gaussianCDF_zero]),
        sub_zero, abs_of_pos hu] at hlip
      dsimp only [u] at hlip; linarith only [hmono, hbd, hlip, hε]
    · have hp0 : 0 ≤ 2 * gaussianCDF z - 1 := by linarith [gaussianCDF_mono (le_of_lt hz_pos), gaussianCDF_zero]
      have hp1 : 2 * gaussianCDF z - 1 ≤ 1 := by linarith [(gaussianCDF_pos_and_lt_one z).2]
      exact probIcc_tendsto_of_oddIcc_shells_rf (fun X n => ∀ r ≤ R X, -(z * scale) ≤ F X r n) hp0 hp1 (fun v => hmin_shell_pos v hz_pos)
  · rcases eq_or_lt_of_le hz with rfl | hz_pos
    · rw [bmSupCDF_nonpos le_rfl, Metric.tendsto_atTop]; intro ε hε
      set u : ℝ := ε / 4; have hu : 0 < u := by positivity
      have hp0 : 0 ≤ bmSupCDF u := by have := (bmSupCDF_lipschitz le_rfl (le_of_lt hu)).1; rwa [bmSupCDF_nonpos le_rfl, sub_zero] at this
      have hp1 : bmSupCDF u ≤ 1 := by have := (bmSupCDF_sandwich hu 0).2; unfold bmSupCDFTrunc at this; simp at this; exact this
      have hlim := probIcc_tendsto_of_oddIcc_shells_rf (fun X n => ∀ r ≤ R X, |F X r n| ≤ u * scale) hp0 hp1 (fun v => htwo_shell_pos v hu)
      obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 4) (by positivity)
      refine ⟨X₀, fun X hX => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (probIcc_nonneg X _)]
      have hmono : probIcc X (fun n => ∀ r ≤ R X, |F X r n| ≤ 0 * scale) ≤ probIcc X (fun n => ∀ r ≤ R X, |F X r n| ≤ u * scale) :=
        probIcc_mono X fun n _ hN r hr => le_trans (hN r hr) (by rw [zero_mul]; positivity)
      have hbd := (abs_lt.mp (by have hd := hX₀ X hX; rwa [Real.dist_eq] at hd)).2
      have hlip := bmSupCDF_lipschitz le_rfl (le_of_lt hu)
      rw [bmSupCDF_nonpos le_rfl, sub_zero, sub_zero] at hlip
      dsimp only [u] at hlip; linarith only [hmono, hbd, hlip.2.1, hlip.2.2, hε]
    · have hp0 : 0 ≤ bmSupCDF z := by have := (bmSupCDF_lipschitz le_rfl (le_of_lt hz_pos)).1; rwa [bmSupCDF_nonpos le_rfl, sub_zero] at this
      have hp1 : bmSupCDF z ≤ 1 := by have := (bmSupCDF_sandwich hz_pos 0).2; unfold bmSupCDFTrunc at this; simp at this; exact this
      exact probIcc_tendsto_of_oddIcc_shells_rf (fun X n => ∀ r ≤ R X, |F X r n| ≤ z * scale) hp0 hp1 (fun v => htwo_shell_pos v hz_pos)

private theorem comp_shell_det_hausdorff_rf {c_T : ℝ} (hc0 : 0 < c_T) (v : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℕ, 2 * 2 ^ v + 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let Y := X / 2 ^ v
      let α := Real.sqrt (Real.log (Y : ℝ)) / Real.sqrt (Real.log (X : ℝ))
      (1 / 2 : ℝ) ≤ α ∧ α ≤ 1 ∧ 1 - α ≤ δ ∧
      ∀ M : ℕ, 1 ≤ M →
        (∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, ∃ r' ≤ ⌊c_T * Real.log (Y : ℝ)⌋₊,
          |compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) (2 ^ v * M) -
            α * compLogProcess Y ((r' : ℝ) / Real.log (Y : ℝ)) M| ≤ δ) ∧
        (∀ r' ≤ ⌊c_T * Real.log (Y : ℝ)⌋₊, ∃ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊,
          |compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) (2 ^ v * M) -
            α * compLogProcess Y ((r' : ℝ) / Real.log (Y : ℝ)) M| ≤ δ) := by
  set σ : ℝ := Real.log 3 / 2
  have hσ_pos : 0 < σ := div_pos log_three_pos_rf (by norm_num)
  set B_v : ℝ := ((v : ℝ) + 1) * Real.log 2
  have hBv_pos : 0 < B_v := mul_pos (by positivity) log_two_pos_rf
  set C_v : ℝ := (4 * (v : ℝ) + 2 * c_T * B_v + 6) * Real.log 2 / σ
  have hCv_pos : 0 < C_v := by dsimp only [C_v]; have := log_two_pos_rf; positivity
  set L_thr : ℝ := max (max (4 * B_v + 4) (2 * B_v / δ + 4)) ((C_v / δ) ^ 2 + 4)
  set X₀ : ℕ := max (2 * 2 ^ v + 2) (⌈Real.exp L_thr⌉₊ + 2)
  refine ⟨X₀, le_max_left _ _, fun {X} hX => ?_⟩
  have hX_ge : 2 * 2 ^ v + 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := by have := Nat.two_pow_pos v; omega
  set Y : ℕ := X / 2 ^ v
  have hY2 : 2 ≤ Y := by dsimp only [Y]; rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos v)]; omega
  have hY_le_X : (Y : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (Nat.div_le_self X (2 ^ v))
  set LX : ℝ := Real.log (X : ℝ) with hLX_def
  set LY : ℝ := Real.log (Y : ℝ) with hLY_def
  have hLX_ge : L_thr ≤ LX := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hLX_pos : 0 < LX := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hLY_pos : 0 < LY := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hLY_le_LX : LY ≤ LX := Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) hY_le_X
  have hLX_sub_LY : LX - LY ≤ B_v := by
    have hX_le : (X : ℝ) ≤ 2 * (Y : ℝ) * (2 : ℝ) ^ v := by
      have hnat : X < (Y + 1) * 2 ^ v := by dsimp only [Y]; rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ X (Nat.two_pow_pos v)
      have hR : (X : ℝ) ≤ ((Y : ℝ) + 1) * (2 : ℝ) ^ v := by exact_mod_cast le_of_lt hnat
      have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
      nlinarith only [hR, hY1, show (0 : ℝ) < (2 : ℝ) ^ v by positivity]
    have hlog := Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) hX_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    dsimp only [LX, LY, B_v]; linarith only [hlog]
  set α : ℝ := Real.sqrt LY / Real.sqrt LX
  have hrtLX_pos : 0 < Real.sqrt LX := Real.sqrt_pos.mpr hLX_pos
  have hrtLY_pos : 0 < Real.sqrt LY := Real.sqrt_pos.mpr hLY_pos
  have hα_le1 : α ≤ 1 := (div_le_one hrtLX_pos).mpr (Real.sqrt_le_sqrt hLY_le_LX)
  have hα_lo : (1 / 2 : ℝ) ≤ α := by
    have h1 : 4 * B_v + 4 ≤ LX := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLX_ge)
    have h2 : LX / 4 ≤ LY := by linarith only [h1, hLX_sub_LY, hBv_pos]
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_div (le_of_lt hLX_pos), show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h3
    rw [le_div_iff₀ hrtLX_pos]; linarith only [h3]
  have h1mα : 1 - α ≤ δ := by
    have hdiff : 1 - α = (LX - LY) / (Real.sqrt LX * (Real.sqrt LX + Real.sqrt LY)) := by
      dsimp only [α]
      have hsq : Real.sqrt LX * Real.sqrt LX - Real.sqrt LY * Real.sqrt LY = LX - LY := by
        rw [Real.mul_self_sqrt (le_of_lt hLX_pos), Real.mul_self_sqrt (le_of_lt hLY_pos)]
      have hne1 : Real.sqrt LX ≠ 0 := ne_of_gt hrtLX_pos
      have hne2 : Real.sqrt LX + Real.sqrt LY ≠ 0 := ne_of_gt (add_pos hrtLX_pos hrtLY_pos)
      field_simp [hne1, hne2]; linarith only [hsq]
    have hden : LX ≤ Real.sqrt LX * (Real.sqrt LX + Real.sqrt LY) := by
      rw [mul_add, Real.mul_self_sqrt (le_of_lt hLX_pos)]; linarith only [mul_pos hrtLX_pos hrtLY_pos]
    have h1 : 1 - α ≤ B_v / LX := by
      rw [hdiff]
      exact le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hLY_le_LX) hLX_pos hden)
        (div_le_div_of_nonneg_right hLX_sub_LY (le_of_lt hLX_pos))
    have h2 : 2 * B_v / δ + 4 ≤ LX := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLX_ge)
    have h3 : B_v / LX ≤ δ := by
      rw [div_le_iff₀ hLX_pos]
      have hmul := (div_le_iff₀ hδ).mp (show 2 * B_v / δ ≤ LX by linarith only [h2])
      have hrew : δ * LX = LX * δ := mul_comm _ _
      linarith only [hmul, hrew, hBv_pos]
    linarith only [h1, h3]
  have hCv_div : C_v / Real.sqrt LX ≤ δ := by
    have h1 : (C_v / δ) ^ 2 + 4 ≤ LX := le_trans (le_max_right _ _) hLX_ge
    have h2 := Real.sqrt_le_sqrt (show (C_v / δ) ^ 2 ≤ LX by linarith only [h1])
    rw [Real.sqrt_sq (by positivity)] at h2
    rw [div_le_iff₀ hrtLX_pos]
    have hmul := (div_le_iff₀ hδ).mp h2
    have hrew : δ * Real.sqrt LX = Real.sqrt LX * δ := mul_comm _ _
    linarith only [hmul, hrew]
  refine ⟨hα_lo, hα_le1, h1mα, fun M hM1 => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hlog2vM : Real.log ((2 ^ v * M : ℕ) : ℝ) = (v : ℝ) * Real.log 2 + Real.log (M : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow]
  have hlog43_half : Real.log (4 / 3 : ℝ) / 2 ≤ Real.log 2 := by
    have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [hlog43]; linarith only [log_three_pos_rf]
  -- Helper: exact numerator difference when `v ≤ r` (`compIter r (2^v M) = compIter (r - v) M`)!
  have hpair_diff : ∀ r r' : ℕ, v ≤ r → ((Int.natAbs (((r - v : ℕ) : ℤ) - (r' : ℤ)) : ℕ) : ℝ) ≤ c_T * B_v + (v : ℝ) + 2 →
      |compLogProcess X ((r : ℝ) / LX) (2 ^ v * M) - α * compLogProcess Y ((r' : ℝ) / LY) M| ≤ δ := by
    intro r r' hvr hgap
    set d_rr : ℕ := Int.natAbs (((r - v : ℕ) : ℤ) - (r' : ℤ))
    have hiter_eq : compIter r (2 ^ v * M) = compIter (r - v) M := by
      conv_lhs => rw [show r = (r - v) + v by omega]
      rw [compIter_add, compIter_two_pow_mul_le_rf M le_rfl, Nat.sub_self, pow_zero, one_mul]
    have hlog_step : |Real.log (compIter (r - v) M : ℝ) - Real.log (compIter r' M : ℝ)| ≤ (d_rr : ℝ) * Real.log 2 := by
      rcases le_total r' (r - v) with hle | hle
      · have heq : compIter (r - v) M = compIter d_rr (compIter r' M) := by
          rw [← compIter_add, show d_rr + r' = r - v by dsimp only [d_rr]; omega]
        rw [heq]; exact (compIter_log_step_bound_rf (compIter_log_step_bound_rf hM1 r').1 d_rr).2
      · have heq : compIter r' M = compIter d_rr (compIter (r - v) M) := by
          rw [← compIter_add, show d_rr + (r - v) = r' by dsimp only [d_rr]; omega]
        rw [heq, abs_sub_comm]; exact (compIter_log_step_bound_rf (compIter_log_step_bound_rf hM1 (r - v)).1 d_rr).2
    have hα_cancel : α * compLogProcess Y ((r' : ℝ) / LY) M =
        (Real.log (compIter r' M : ℝ) - Real.log (M : ℝ) + (r' : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) / (σ * Real.sqrt LX) := by
      unfold compLogProcess; rw [floor_div_log_mul_log_rf hY2 r', ← hLY_def]
      dsimp only [α, σ]; field_simp [ne_of_gt hσ_pos, ne_of_gt hrtLY_pos, ne_of_gt hrtLX_pos]
    have hsub_eq : compLogProcess X ((r : ℝ) / LX) (2 ^ v * M) - α * compLogProcess Y ((r' : ℝ) / LY) M =
        ((Real.log (compIter (r - v) M : ℝ) - Real.log (compIter r' M : ℝ)) - (v : ℝ) * Real.log 2 +
          (((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 2))) / (σ * Real.sqrt LX) := by
      rw [hα_cancel]; unfold compLogProcess; rw [floor_div_log_mul_log_rf hX2 r, hiter_eq, hlog2vM, ← hLX_def]
      dsimp only [σ]; rw [← sub_div]; congr 1; ring
    rw [hsub_eq, abs_div, abs_of_pos (mul_pos hσ_pos hrtLX_pos)]
    have hrr'_abs : |(r : ℝ) - (r' : ℝ)| ≤ (d_rr : ℝ) + (v : ℝ) := by
      have h1 : (r : ℝ) - (r' : ℝ) = (((r - v : ℕ) : ℝ) - (r' : ℝ)) + (v : ℝ) := by rw [Nat.cast_sub hvr]; ring
      have h2 : |((r - v : ℕ) : ℝ) - (r' : ℝ)| = (d_rr : ℝ) := by
        dsimp only [d_rr]
        rw [show ((r - v : ℕ) : ℝ) - (r' : ℝ) = ((((r - v : ℕ) : ℤ) - (r' : ℤ) : ℤ) : ℝ) by push_cast; rfl,
          ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h1]; linarith only [abs_add_le (((r - v : ℕ) : ℝ) - (r' : ℝ)) (v : ℝ), h2, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v)]
    have hnum_le : |(Real.log (compIter (r - v) M : ℝ) - Real.log (compIter r' M : ℝ)) - (v : ℝ) * Real.log 2 +
        ((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 2)| ≤ C_v * σ := by
      have ht1 := abs_add_le ((Real.log (compIter (r - v) M : ℝ) - Real.log (compIter r' M : ℝ)) - (v : ℝ) * Real.log 2)
        (((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 2))
      have ht2 := abs_sub (Real.log (compIter (r - v) M : ℝ) - Real.log (compIter r' M : ℝ)) ((v : ℝ) * Real.log 2)
      have h3 : |((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 2)| ≤ ((d_rr : ℝ) + (v : ℝ)) * Real.log 2 := by
        rw [abs_mul, abs_of_pos (div_pos log_four_thirds_pos_rf (by norm_num))]
        exact mul_le_mul hrr'_abs hlog43_half (div_nonneg (le_of_lt log_four_thirds_pos_rf) (by norm_num)) (by positivity)
      have hv_nn : |(v : ℝ) * Real.log 2| = (v : ℝ) * Real.log 2 := abs_of_nonneg (by positivity)
      have hCv_eq : C_v * σ = (4 * (v : ℝ) + 2 * c_T * B_v + 6) * Real.log 2 := by
        dsimp only [C_v]; exact div_mul_cancel₀ _ (ne_of_gt hσ_pos)
      have hgap_log := mul_le_mul_of_nonneg_right hgap (le_of_lt log_two_pos_rf)
      linarith only [ht1, ht2, hlog_step, h3, hv_nn, hCv_eq, hgap_log, log_two_pos_rf]
    have hdiv := div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos hσ_pos hrtLX_pos))
    have hsimp : C_v * σ / (σ * Real.sqrt LX) = C_v / Real.sqrt LX := by
      rw [mul_comm C_v σ, mul_div_mul_left _ _ (ne_of_gt hσ_pos)]
    linarith only [hdiv, hsimp, hCv_div]
  have hfloor_gap : ((⌊c_T * LX⌋₊ - ⌊c_T * LY⌋₊ : ℕ) : ℝ) ≤ c_T * B_v + 2 := by
    have hle_fl : ⌊c_T * LY⌋₊ ≤ ⌊c_T * LX⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hLY_le_LX (le_of_lt hc0))
    rw [Nat.cast_sub hle_fl]
    have h1 := Nat.floor_le (show 0 ≤ c_T * LX by positivity)
    have h2 := Nat.lt_floor_add_one (c_T * LY)
    have h3 : c_T * (LX - LY) ≤ c_T * B_v := mul_le_mul_of_nonneg_left hLX_sub_LY (le_of_lt hc0)
    linarith only [h1, h2, h3]
  constructor
  · intro r hr
    by_cases hrv : r < v
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have h0 : compLogProcess Y ((0 : ℕ) / LY) M = 0 := by unfold compLogProcess; simp [compIter_zero]
      rw [h0, mul_zero, sub_zero]
      unfold compLogProcess; rw [floor_div_log_mul_log_rf hX2 r, compIter_two_pow_mul_le_rf M (le_of_lt hrv)]
      have hlog_vr : Real.log ((2 ^ (v - r) * M : ℕ) : ℝ) = ((v - r : ℕ) : ℝ) * Real.log 2 + Real.log (M : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow]
      rw [hlog_vr, hlog2vM, abs_div, abs_of_pos (mul_pos hσ_pos hrtLX_pos)]
      have hnum : |((v - r : ℕ) : ℝ) * Real.log 2 + Real.log (M : ℝ) - ((v : ℝ) * Real.log 2 + Real.log (M : ℝ)) +
          (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2)| ≤ C_v * σ := by
        have hrew : ((v - r : ℕ) : ℝ) * Real.log 2 + Real.log (M : ℝ) - ((v : ℝ) * Real.log 2 + Real.log (M : ℝ)) +
            (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2) = (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2 - Real.log 2) := by
          rw [Nat.cast_sub (le_of_lt hrv)]; ring
        rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        have habs : |Real.log (4 / 3 : ℝ) / 2 - Real.log 2| ≤ Real.log 2 :=
          abs_le.mpr ⟨by linarith only [log_four_thirds_pos_rf, log_two_pos_rf], by linarith only [hlog43_half, log_two_pos_rf]⟩
        have hr_le : (r : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr (le_of_lt hrv)
        have hCv_eq : C_v * σ = (4 * (v : ℝ) + 2 * c_T * B_v + 6) * Real.log 2 := by
          dsimp only [C_v]; exact div_mul_cancel₀ _ (ne_of_gt hσ_pos)
        have hprod := mul_le_mul hr_le habs (abs_nonneg _) (Nat.cast_nonneg v)
        have hnn : 0 ≤ (2 * c_T * B_v + 6) * Real.log 2 := by have := log_two_pos_rf; positivity
        linarith only [hprod, hCv_eq, hnn, mul_nonneg (Nat.cast_nonneg (α := ℝ) v) (le_of_lt log_two_pos_rf)]
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hσ_pos hrtLX_pos))
      have hsimp : C_v * σ / (σ * Real.sqrt LX) = C_v / Real.sqrt LX := by
        rw [mul_comm C_v σ, mul_div_mul_left _ _ (ne_of_gt hσ_pos)]
      linarith only [hdiv, hsimp, hCv_div]
    · set r' : ℕ := min (r - v) ⌊c_T * LY⌋₊
      refine ⟨r', min_le_right _ _, hpair_diff r r' (not_lt.mp hrv) ?_⟩
      by_cases hle : r - v ≤ ⌊c_T * LY⌋₊
      · have : r' = r - v := min_eq_left hle; rw [this]; simp; positivity
      · have hr' : r' = ⌊c_T * LY⌋₊ := min_eq_right (le_of_not_ge hle)
        rw [hr']
        have hsub : Int.natAbs (((r - v : ℕ) : ℤ) - (⌊c_T * LY⌋₊ : ℤ)) ≤ ⌊c_T * LX⌋₊ - ⌊c_T * LY⌋₊ := by omega
        have hR : ((Int.natAbs (((r - v : ℕ) : ℤ) - (⌊c_T * LY⌋₊ : ℤ)) : ℕ) : ℝ) ≤ ((⌊c_T * LX⌋₊ - ⌊c_T * LY⌋₊ : ℕ) : ℝ) :=
          Nat.cast_le.mpr hsub
        linarith only [hR, hfloor_gap, Nat.cast_nonneg (α := ℝ) v]
  · intro r' hr'
    rw [← hLY_def] at hr'
    set r : ℕ := min (r' + v) ⌊c_T * LX⌋₊
    have hle_fl : ⌊c_T * LY⌋₊ ≤ ⌊c_T * LX⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hLY_le_LX (le_of_lt hc0))
    by_cases hv_le : v ≤ ⌊c_T * LX⌋₊
    · refine ⟨r, min_le_right _ _, hpair_diff r r' (le_min (by omega) hv_le) ?_⟩
      by_cases hle : r' + v ≤ ⌊c_T * LX⌋₊
      · have : r = r' + v := min_eq_left hle; rw [this, Nat.add_sub_cancel]; simp; positivity
      · have hr : r = ⌊c_T * LX⌋₊ := min_eq_right (le_of_not_ge hle)
        rw [hr]
        have hsub : Int.natAbs (((⌊c_T * LX⌋₊ - v : ℕ) : ℤ) - (r' : ℤ)) ≤ v := by omega
        have hR : ((Int.natAbs (((⌊c_T * LX⌋₊ - v : ℕ) : ℤ) - (r' : ℤ)) : ℕ) : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hsub
        linarith only [hR, show 0 ≤ c_T * B_v by positivity]
    · -- `⌊c_T * LX⌋₊ < v`: impossible once `L_thr` is large? Actually handle directly via `r = r' = 0` or `⌊c_T LY⌋₊ < v`!
      -- Even better: `r := 0`, since `r' ≤ ⌊c_T LY⌋₊ ≤ ⌊c_T LX⌋₊ < v`, `compLogProcess Y (r'/LY) M` has `≤ v * log 2`!
      refine ⟨0, Nat.zero_le _, ?_⟩
      have h0 : compLogProcess X ((0 : ℕ) / LX) (2 ^ v * M) = 0 := by unfold compLogProcess; simp [compIter_zero]
      rw [h0, zero_sub, abs_neg]
      have hα_cancel : α * compLogProcess Y ((r' : ℝ) / LY) M =
          (Real.log (compIter r' M : ℝ) - Real.log (M : ℝ) + (r' : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) / (σ * Real.sqrt LX) := by
        unfold compLogProcess; rw [floor_div_log_mul_log_rf hY2 r', ← hLY_def]
        dsimp only [α, σ]; field_simp [ne_of_gt hσ_pos, ne_of_gt hrtLY_pos, ne_of_gt hrtLX_pos]
      rw [hα_cancel, abs_div, abs_of_pos (mul_pos hσ_pos hrtLX_pos)]
      have hstep := (compIter_log_step_bound_rf hM1 r').2
      have hr'_lt : (r' : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr (by omega)
      have hnum : |Real.log (compIter r' M : ℝ) - Real.log (M : ℝ) + (r' : ℝ) * (Real.log (4 / 3 : ℝ) / 2)| ≤ C_v * σ := by
        have ht := abs_add_le (Real.log (compIter r' M : ℝ) - Real.log (M : ℝ)) ((r' : ℝ) * (Real.log (4 / 3 : ℝ) / 2))
        have h1 : |(r' : ℝ) * (Real.log (4 / 3 : ℝ) / 2)| ≤ (v : ℝ) * Real.log 2 := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul hr'_lt hlog43_half (div_nonneg (le_of_lt log_four_thirds_pos_rf) (by norm_num)) (Nat.cast_nonneg v)
        have h2 : (r' : ℝ) * Real.log 2 ≤ (v : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hr'_lt (le_of_lt log_two_pos_rf)
        have hCv_eq : C_v * σ = (4 * (v : ℝ) + 2 * c_T * B_v + 6) * Real.log 2 := by
          dsimp only [C_v]; exact div_mul_cancel₀ _ (ne_of_gt hσ_pos)
        have hnn : 0 ≤ (2 * (v : ℝ) + 2 * c_T * B_v + 6) * Real.log 2 := by have := log_two_pos_rf; positivity
        linarith only [ht, hstep, h1, h2, hCv_eq, hnn]
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hσ_pos hrtLX_pos))
      have hsimp : C_v * σ / (σ * Real.sqrt LX) = C_v / Real.sqrt LX := by
        rw [mul_comm C_v σ, mul_div_mul_left _ _ (ne_of_gt hσ_pos)]
      linarith only [hdiv, hsimp, hCv_div]

private theorem collatz_shell_det_hausdorff_rf {c_C : ℝ} (hc0 : 0 < c_C) (v : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℕ, 2 * 2 ^ v + 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let Y := X / 2 ^ v
      let α := Real.sqrt (Real.log (Y : ℝ)) / Real.sqrt (Real.log (X : ℝ))
      (1 / 2 : ℝ) ≤ α ∧ α ≤ 1 ∧ 1 - α ≤ δ ∧
      ∀ M : ℕ, 1 ≤ M →
        (∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, ∃ r' ≤ ⌊c_C * Real.log (Y : ℝ)⌋₊,
          |collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) (2 ^ v * M) -
            α * collatzLogProcess Y ((r' : ℝ) / Real.log (Y : ℝ)) M| ≤ δ) ∧
        (∀ r' ≤ ⌊c_C * Real.log (Y : ℝ)⌋₊, ∃ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊,
          |collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) (2 ^ v * M) -
            α * collatzLogProcess Y ((r' : ℝ) / Real.log (Y : ℝ)) M| ≤ δ) := by
  set σ : ℝ := Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)
  have hσ_pos : 0 < σ := by dsimp only [σ]; have := log_six_pos_rf; positivity
  set B_v : ℝ := ((v : ℝ) + 1) * Real.log 2
  have hBv_pos : 0 < B_v := mul_pos (by positivity) log_two_pos_rf
  set C_v : ℝ := (5 * (v : ℝ) + 3 * c_C * B_v + 8) * Real.log 2 / σ
  have hCv_pos : 0 < C_v := by dsimp only [C_v]; have := log_two_pos_rf; positivity
  set L_thr : ℝ := max (max (4 * B_v + 4) (2 * B_v / δ + 4)) ((C_v / δ) ^ 2 + 4)
  set X₀ : ℕ := max (2 * 2 ^ v + 2) (⌈Real.exp L_thr⌉₊ + 2)
  refine ⟨X₀, le_max_left _ _, fun {X} hX => ?_⟩
  have hX_ge : 2 * 2 ^ v + 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := by have := Nat.two_pow_pos v; omega
  set Y : ℕ := X / 2 ^ v
  have hY2 : 2 ≤ Y := by dsimp only [Y]; rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos v)]; omega
  have hY_le_X : (Y : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (Nat.div_le_self X (2 ^ v))
  set LX : ℝ := Real.log (X : ℝ) with hLX_def
  set LY : ℝ := Real.log (Y : ℝ) with hLY_def
  have hLX_ge : L_thr ≤ LX := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hLX_pos : 0 < LX := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hLY_pos : 0 < LY := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hLY_le_LX : LY ≤ LX := Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) hY_le_X
  have hLX_sub_LY : LX - LY ≤ B_v := by
    have hX_le : (X : ℝ) ≤ 2 * (Y : ℝ) * (2 : ℝ) ^ v := by
      have hnat : X < (Y + 1) * 2 ^ v := by dsimp only [Y]; rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ X (Nat.two_pow_pos v)
      have hR : (X : ℝ) ≤ ((Y : ℝ) + 1) * (2 : ℝ) ^ v := by exact_mod_cast le_of_lt hnat
      have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
      nlinarith only [hR, hY1, show (0 : ℝ) < (2 : ℝ) ^ v by positivity]
    have hlog := Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) hX_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    dsimp only [LX, LY, B_v]; linarith only [hlog]
  set α : ℝ := Real.sqrt LY / Real.sqrt LX
  have hrtLX_pos : 0 < Real.sqrt LX := Real.sqrt_pos.mpr hLX_pos
  have hrtLY_pos : 0 < Real.sqrt LY := Real.sqrt_pos.mpr hLY_pos
  have hα_le1 : α ≤ 1 := (div_le_one hrtLX_pos).mpr (Real.sqrt_le_sqrt hLY_le_LX)
  have hα_lo : (1 / 2 : ℝ) ≤ α := by
    have h1 : 4 * B_v + 4 ≤ LX := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLX_ge)
    have h2 : LX / 4 ≤ LY := by linarith only [h1, hLX_sub_LY, hBv_pos]
    have h3 := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_div (le_of_lt hLX_pos), show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h3
    rw [le_div_iff₀ hrtLX_pos]; linarith only [h3]
  have h1mα : 1 - α ≤ δ := by
    have hdiff : 1 - α = (LX - LY) / (Real.sqrt LX * (Real.sqrt LX + Real.sqrt LY)) := by
      dsimp only [α]
      have hsq : Real.sqrt LX * Real.sqrt LX - Real.sqrt LY * Real.sqrt LY = LX - LY := by
        rw [Real.mul_self_sqrt (le_of_lt hLX_pos), Real.mul_self_sqrt (le_of_lt hLY_pos)]
      have hne1 : Real.sqrt LX ≠ 0 := ne_of_gt hrtLX_pos
      have hne2 : Real.sqrt LX + Real.sqrt LY ≠ 0 := ne_of_gt (add_pos hrtLX_pos hrtLY_pos)
      field_simp [hne1, hne2]; linarith only [hsq]
    have hden : LX ≤ Real.sqrt LX * (Real.sqrt LX + Real.sqrt LY) := by
      rw [mul_add, Real.mul_self_sqrt (le_of_lt hLX_pos)]; linarith only [mul_pos hrtLX_pos hrtLY_pos]
    have h1 : 1 - α ≤ B_v / LX := by
      rw [hdiff]
      exact le_trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hLY_le_LX) hLX_pos hden)
        (div_le_div_of_nonneg_right hLX_sub_LY (le_of_lt hLX_pos))
    have h2 : 2 * B_v / δ + 4 ≤ LX := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLX_ge)
    have h3 : B_v / LX ≤ δ := by
      rw [div_le_iff₀ hLX_pos]
      have hmul := (div_le_iff₀ hδ).mp (show 2 * B_v / δ ≤ LX by linarith only [h2])
      have hrew : δ * LX = LX * δ := mul_comm _ _
      linarith only [hmul, hrew, hBv_pos]
    linarith only [h1, h3]
  have hCv_div : C_v / Real.sqrt LX ≤ δ := by
    have h1 : (C_v / δ) ^ 2 + 4 ≤ LX := le_trans (le_max_right _ _) hLX_ge
    have h2 := Real.sqrt_le_sqrt (show (C_v / δ) ^ 2 ≤ LX by linarith only [h1])
    rw [Real.sqrt_sq (by positivity)] at h2
    rw [div_le_iff₀ hrtLX_pos]
    have hmul := (div_le_iff₀ hδ).mp h2
    have hrew : δ * Real.sqrt LX = Real.sqrt LX * δ := mul_comm _ _
    linarith only [hmul, hrew]
  refine ⟨hα_lo, hα_le1, h1mα, fun M hM1 => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hlog2vM : Real.log ((2 ^ v * M : ℕ) : ℝ) = (v : ℝ) * Real.log 2 + Real.log (M : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow]
  have hlog43_third : Real.log (4 / 3 : ℝ) / 3 ≤ Real.log 2 := by
    have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [hlog43]; linarith only [log_two_pos_rf, log_three_pos_rf]
  have hpair_diff : ∀ r r' : ℕ, v ≤ r → ((Int.natAbs (((r - v : ℕ) : ℤ) - (r' : ℤ)) : ℕ) : ℝ) ≤ c_C * B_v + (v : ℝ) + 2 →
      |collatzLogProcess X ((r : ℝ) / LX) (2 ^ v * M) - α * collatzLogProcess Y ((r' : ℝ) / LY) M| ≤ δ := by
    intro r r' hvr hgap
    set d_rr : ℕ := Int.natAbs (((r - v : ℕ) : ℤ) - (r' : ℤ))
    have hiter_eq : collatzIter r (2 ^ v * M) = collatzIter (r - v) M := by
      conv_lhs => rw [show r = (r - v) + v by omega]
      rw [collatzIter_add, collatzIter_two_pow_mul_le_rf M le_rfl, Nat.sub_self, pow_zero, one_mul]
    have hlog_step : |Real.log (collatzIter (r - v) M : ℝ) - Real.log (collatzIter r' M : ℝ)| ≤ 2 * (d_rr : ℝ) * Real.log 2 := by
      rcases le_total r' (r - v) with hle | hle
      · have heq : collatzIter (r - v) M = collatzIter d_rr (collatzIter r' M) := by
          rw [← collatzIter_add, show d_rr + r' = r - v by dsimp only [d_rr]; omega]
        rw [heq]; exact (collatzIter_log_step_bound_rf (collatzIter_log_step_bound_rf hM1 r').1 d_rr).2
      · have heq : collatzIter r' M = collatzIter d_rr (collatzIter (r - v) M) := by
          rw [← collatzIter_add, show d_rr + (r - v) = r' by dsimp only [d_rr]; omega]
        rw [heq, abs_sub_comm]; exact (collatzIter_log_step_bound_rf (collatzIter_log_step_bound_rf hM1 (r - v)).1 d_rr).2
    have hα_cancel : α * collatzLogProcess Y ((r' : ℝ) / LY) M =
        (Real.log (collatzIter r' M : ℝ) - Real.log (M : ℝ) + (r' : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) / (σ * Real.sqrt LX) := by
      unfold collatzLogProcess; rw [floor_div_log_mul_log_rf hY2 r', ← hLY_def]
      dsimp only [α, σ]; field_simp [ne_of_gt hσ_pos, ne_of_gt hrtLY_pos, ne_of_gt hrtLX_pos]
    have hsub_eq : collatzLogProcess X ((r : ℝ) / LX) (2 ^ v * M) - α * collatzLogProcess Y ((r' : ℝ) / LY) M =
        ((Real.log (collatzIter (r - v) M : ℝ) - Real.log (collatzIter r' M : ℝ)) - (v : ℝ) * Real.log 2 +
          (((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 3))) / (σ * Real.sqrt LX) := by
      rw [hα_cancel]; unfold collatzLogProcess; rw [floor_div_log_mul_log_rf hX2 r, hiter_eq, hlog2vM, ← hLX_def]
      dsimp only [σ]; rw [← sub_div]; congr 1; ring
    rw [hsub_eq, abs_div, abs_of_pos (mul_pos hσ_pos hrtLX_pos)]
    have hrr'_abs : |(r : ℝ) - (r' : ℝ)| ≤ (d_rr : ℝ) + (v : ℝ) := by
      have h1 : (r : ℝ) - (r' : ℝ) = (((r - v : ℕ) : ℝ) - (r' : ℝ)) + (v : ℝ) := by rw [Nat.cast_sub hvr]; ring
      have h2 : |((r - v : ℕ) : ℝ) - (r' : ℝ)| = (d_rr : ℝ) := by
        dsimp only [d_rr]
        rw [show ((r - v : ℕ) : ℝ) - (r' : ℝ) = ((((r - v : ℕ) : ℤ) - (r' : ℤ) : ℤ) : ℝ) by push_cast; rfl,
          ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h1]; linarith only [abs_add_le (((r - v : ℕ) : ℝ) - (r' : ℝ)) (v : ℝ), h2, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v)]
    have hnum_le : |(Real.log (collatzIter (r - v) M : ℝ) - Real.log (collatzIter r' M : ℝ)) - (v : ℝ) * Real.log 2 +
        ((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 3)| ≤ C_v * σ := by
      have ht1 := abs_add_le ((Real.log (collatzIter (r - v) M : ℝ) - Real.log (collatzIter r' M : ℝ)) - (v : ℝ) * Real.log 2)
        (((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 3))
      have ht2 := abs_sub (Real.log (collatzIter (r - v) M : ℝ) - Real.log (collatzIter r' M : ℝ)) ((v : ℝ) * Real.log 2)
      have h3 : |((r : ℝ) - (r' : ℝ)) * (Real.log (4 / 3 : ℝ) / 3)| ≤ ((d_rr : ℝ) + (v : ℝ)) * Real.log 2 := by
        rw [abs_mul, abs_of_pos (div_pos log_four_thirds_pos_rf (by norm_num))]
        exact mul_le_mul hrr'_abs hlog43_third (div_nonneg (le_of_lt log_four_thirds_pos_rf) (by norm_num)) (by positivity)
      have hv_nn : |(v : ℝ) * Real.log 2| = (v : ℝ) * Real.log 2 := abs_of_nonneg (by positivity)
      have hCv_eq : C_v * σ = (5 * (v : ℝ) + 3 * c_C * B_v + 8) * Real.log 2 := by
        dsimp only [C_v]; exact div_mul_cancel₀ _ (ne_of_gt hσ_pos)
      have hgap_log := mul_le_mul_of_nonneg_right hgap (le_of_lt log_two_pos_rf)
      linarith only [ht1, ht2, hlog_step, h3, hv_nn, hCv_eq, hgap_log, log_two_pos_rf]
    have hdiv := div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos hσ_pos hrtLX_pos))
    have hsimp : C_v * σ / (σ * Real.sqrt LX) = C_v / Real.sqrt LX := by
      rw [mul_comm C_v σ, mul_div_mul_left _ _ (ne_of_gt hσ_pos)]
    linarith only [hdiv, hsimp, hCv_div]
  have hfloor_gap : ((⌊c_C * LX⌋₊ - ⌊c_C * LY⌋₊ : ℕ) : ℝ) ≤ c_C * B_v + 2 := by
    have hle_fl : ⌊c_C * LY⌋₊ ≤ ⌊c_C * LX⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hLY_le_LX (le_of_lt hc0))
    rw [Nat.cast_sub hle_fl]
    have h1 := Nat.floor_le (show 0 ≤ c_C * LX by positivity)
    have h2 := Nat.lt_floor_add_one (c_C * LY)
    have h3 : c_C * (LX - LY) ≤ c_C * B_v := mul_le_mul_of_nonneg_left hLX_sub_LY (le_of_lt hc0)
    linarith only [h1, h2, h3]
  constructor
  · intro r hr
    by_cases hrv : r < v
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have h0 : collatzLogProcess Y ((0 : ℕ) / LY) M = 0 := by unfold collatzLogProcess; simp [collatzIter_zero]
      rw [h0, mul_zero, sub_zero]
      unfold collatzLogProcess; rw [floor_div_log_mul_log_rf hX2 r, collatzIter_two_pow_mul_le_rf M (le_of_lt hrv)]
      have hlog_vr : Real.log ((2 ^ (v - r) * M : ℕ) : ℝ) = ((v - r : ℕ) : ℝ) * Real.log 2 + Real.log (M : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow]
      rw [hlog_vr, hlog2vM, abs_div, abs_of_pos (mul_pos hσ_pos hrtLX_pos)]
      have hnum : |((v - r : ℕ) : ℝ) * Real.log 2 + Real.log (M : ℝ) - ((v : ℝ) * Real.log 2 + Real.log (M : ℝ)) +
          (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3)| ≤ C_v * σ := by
        have hrew : ((v - r : ℕ) : ℝ) * Real.log 2 + Real.log (M : ℝ) - ((v : ℝ) * Real.log 2 + Real.log (M : ℝ)) +
            (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3) = (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3 - Real.log 2) := by
          rw [Nat.cast_sub (le_of_lt hrv)]; ring
        rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
        have habs : |Real.log (4 / 3 : ℝ) / 3 - Real.log 2| ≤ Real.log 2 :=
          abs_le.mpr ⟨by linarith only [log_four_thirds_pos_rf, log_two_pos_rf], by linarith only [hlog43_third, log_two_pos_rf]⟩
        have hr_le : (r : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr (le_of_lt hrv)
        have hCv_eq : C_v * σ = (5 * (v : ℝ) + 3 * c_C * B_v + 8) * Real.log 2 := by
          dsimp only [C_v]; exact div_mul_cancel₀ _ (ne_of_gt hσ_pos)
        have hprod := mul_le_mul hr_le habs (abs_nonneg _) (Nat.cast_nonneg v)
        have hnn : 0 ≤ (4 * (v : ℝ) + 3 * c_C * B_v + 8) * Real.log 2 := by have := log_two_pos_rf; positivity
        linarith only [hprod, hCv_eq, hnn]
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hσ_pos hrtLX_pos))
      have hsimp : C_v * σ / (σ * Real.sqrt LX) = C_v / Real.sqrt LX := by
        rw [mul_comm C_v σ, mul_div_mul_left _ _ (ne_of_gt hσ_pos)]
      linarith only [hdiv, hsimp, hCv_div]
    · set r' : ℕ := min (r - v) ⌊c_C * LY⌋₊
      refine ⟨r', min_le_right _ _, hpair_diff r r' (not_lt.mp hrv) ?_⟩
      by_cases hle : r - v ≤ ⌊c_C * LY⌋₊
      · have : r' = r - v := min_eq_left hle; rw [this]; simp; positivity
      · have hr' : r' = ⌊c_C * LY⌋₊ := min_eq_right (le_of_not_ge hle)
        rw [hr']
        have hsub : Int.natAbs (((r - v : ℕ) : ℤ) - (⌊c_C * LY⌋₊ : ℤ)) ≤ ⌊c_C * LX⌋₊ - ⌊c_C * LY⌋₊ := by omega
        have hR : ((Int.natAbs (((r - v : ℕ) : ℤ) - (⌊c_C * LY⌋₊ : ℤ)) : ℕ) : ℝ) ≤ ((⌊c_C * LX⌋₊ - ⌊c_C * LY⌋₊ : ℕ) : ℝ) :=
          Nat.cast_le.mpr hsub
        linarith only [hR, hfloor_gap, Nat.cast_nonneg (α := ℝ) v]
  · intro r' hr'
    rw [← hLY_def] at hr'
    set r : ℕ := min (r' + v) ⌊c_C * LX⌋₊
    have hle_fl : ⌊c_C * LY⌋₊ ≤ ⌊c_C * LX⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left hLY_le_LX (le_of_lt hc0))
    by_cases hv_le : v ≤ ⌊c_C * LX⌋₊
    · refine ⟨r, min_le_right _ _, hpair_diff r r' (le_min (by omega) hv_le) ?_⟩
      by_cases hle : r' + v ≤ ⌊c_C * LX⌋₊
      · have : r = r' + v := min_eq_left hle; rw [this, Nat.add_sub_cancel]; simp; positivity
      · have hr : r = ⌊c_C * LX⌋₊ := min_eq_right (le_of_not_ge hle)
        rw [hr]
        have hsub : Int.natAbs (((⌊c_C * LX⌋₊ - v : ℕ) : ℤ) - (r' : ℤ)) ≤ v := by omega
        have hR : ((Int.natAbs (((⌊c_C * LX⌋₊ - v : ℕ) : ℤ) - (r' : ℤ)) : ℕ) : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr hsub
        linarith only [hR, show 0 ≤ c_C * B_v by positivity]
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have h0 : collatzLogProcess X ((0 : ℕ) / LX) (2 ^ v * M) = 0 := by unfold collatzLogProcess; simp [collatzIter_zero]
      rw [h0, zero_sub, abs_neg]
      have hα_cancel : α * collatzLogProcess Y ((r' : ℝ) / LY) M =
          (Real.log (collatzIter r' M : ℝ) - Real.log (M : ℝ) + (r' : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) / (σ * Real.sqrt LX) := by
        unfold collatzLogProcess; rw [floor_div_log_mul_log_rf hY2 r', ← hLY_def]
        dsimp only [α, σ]; field_simp [ne_of_gt hσ_pos, ne_of_gt hrtLY_pos, ne_of_gt hrtLX_pos]
      rw [hα_cancel, abs_div, abs_of_pos (mul_pos hσ_pos hrtLX_pos)]
      have hstep := (collatzIter_log_step_bound_rf hM1 r').2
      have hr'_lt : (r' : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr (by omega)
      have hnum : |Real.log (collatzIter r' M : ℝ) - Real.log (M : ℝ) + (r' : ℝ) * (Real.log (4 / 3 : ℝ) / 3)| ≤ C_v * σ := by
        have ht := abs_add_le (Real.log (collatzIter r' M : ℝ) - Real.log (M : ℝ)) ((r' : ℝ) * (Real.log (4 / 3 : ℝ) / 3))
        have h1 : |(r' : ℝ) * (Real.log (4 / 3 : ℝ) / 3)| ≤ (v : ℝ) * Real.log 2 := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul hr'_lt hlog43_third (div_nonneg (le_of_lt log_four_thirds_pos_rf) (by norm_num)) (Nat.cast_nonneg v)
        have h2 : 2 * (r' : ℝ) * Real.log 2 ≤ 2 * (v : ℝ) * Real.log 2 := by
          have := mul_le_mul_of_nonneg_right hr'_lt (le_of_lt log_two_pos_rf); linarith only [this]
        have hCv_eq : C_v * σ = (5 * (v : ℝ) + 3 * c_C * B_v + 8) * Real.log 2 := by
          dsimp only [C_v]; exact div_mul_cancel₀ _ (ne_of_gt hσ_pos)
        have hnn : 0 ≤ (2 * (v : ℝ) + 3 * c_C * B_v + 8) * Real.log 2 := by have := log_two_pos_rf; positivity
        linarith only [ht, hstep, h1, h2, hCv_eq, hnn]
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt (mul_pos hσ_pos hrtLX_pos))
      have hsimp : C_v * σ / (σ * Real.sqrt LX) = C_v / Real.sqrt LX := by
        rw [mul_comm C_v σ, mul_div_mul_left _ _ (ne_of_gt hσ_pos)]
      linarith only [hdiv, hsimp, hCv_div]

/-! #### Public Tier 3 Compressed & Standard Collatz Extremal Laws on ALL `[1, X]` (`probIcc X`) -/

private theorem compressed_all_extremals_rf {c_T : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ)) :
    (∀ {z : ℝ}, 0 ≤ z → Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
      ∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n ≤ z * Real.sqrt c_T))
      Filter.atTop (nhds (2 * gaussianCDF z - 1))) ∧
    (∀ {z : ℝ}, 0 ≤ z → Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
      ∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, -(z * Real.sqrt c_T) ≤ compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n))
      Filter.atTop (nhds (2 * gaussianCDF z - 1))) ∧
    (∀ {z : ℝ}, 0 ≤ z → Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
      ∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, |compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n| ≤ z * Real.sqrt c_T))
      Filter.atTop (nhds (bmSupCDF z))) := by
  set c : ℝ := c_T / 2
  have hc0' : 0 < c := by dsimp only [c]; positivity
  have hc1' : c < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c]; rw [div_lt_div_iff₀ (by norm_num) log_four_thirds_pos_rf]
    have := (lt_div_iff₀ log_four_thirds_pos_rf).mp hc1; linarith only [this]
  have hsqrt_eq : Real.sqrt 2 * Real.sqrt c = Real.sqrt c_T := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; dsimp only [c]; ring
  have hodd := tendsto_extremals_of_hausdorff_oddIcc_rf
    (fun X r N => compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N)
    (fun X j N => Real.sqrt 2 * syrWalkVal X j N)
    (fun X => ⌊c_T * Real.log (X : ℝ)⌋₊)
    (fun X => ⌊c * Real.log (X : ℝ)⌋₊)
    (Real.sqrt_pos.mpr hc0)
    (fun hδ hε => comp_hausdorff_oddIcc_rf hc0 hc1 hδ hε)
    (fun {u} hu => by
      have h := syracuse_walk_running_max_clt_rf hc0' hc1' hu
      refine h.congr fun X => probOddIcc_congr X fun N _ => forall₂_congr fun j _ => ?_
      rw [← hsqrt_eq, ← mul_assoc, mul_comm u (Real.sqrt 2), mul_assoc]
      exact mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num)) |>.symm)
    (fun {u} hu => by
      have h := syracuse_walk_running_min_clt_rf hc0' hc1' hu
      refine h.congr fun X => probOddIcc_congr X fun N _ => forall₂_congr fun j _ => ?_
      rw [show -(u * Real.sqrt c_T) = Real.sqrt 2 * -(u * Real.sqrt c) by rw [← hsqrt_eq]; ring]
      exact mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num)) |>.symm)
    (fun {u} hu => by
      have h := syracuse_walk_two_sided_sup_clt_rf hc0' hc1' hu
      refine h.congr fun X => probOddIcc_congr X fun N _ => forall₂_congr fun j _ => ?_
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), ← hsqrt_eq, ← mul_assoc,
        mul_comm u (Real.sqrt 2), mul_assoc]
      exact mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num)) |>.symm)
  exact probIcc_extremals_of_shell_hausdorff_rf
    (fun X r n => compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n)
    (fun X => ⌊c_T * Real.log (X : ℝ)⌋₊)
    (Real.sqrt_pos.mpr hc0)
    (fun v {_} hδ => comp_shell_det_hausdorff_rf hc0 v hδ)
    hodd.1 hodd.2.1 hodd.2.2

private theorem standard_all_extremals_rf {c_C : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ)) :
    (∀ {z : ℝ}, 0 ≤ z → Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
      ∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n ≤ z * Real.sqrt c_C))
      Filter.atTop (nhds (2 * gaussianCDF z - 1))) ∧
    (∀ {z : ℝ}, 0 ≤ z → Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
      ∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, -(z * Real.sqrt c_C) ≤ collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n))
      Filter.atTop (nhds (2 * gaussianCDF z - 1))) ∧
    (∀ {z : ℝ}, 0 ≤ z → Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
      ∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, |collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n| ≤ z * Real.sqrt c_C))
      Filter.atTop (nhds (bmSupCDF z))) := by
  set c : ℝ := c_C / 3
  have hc0' : 0 < c := by dsimp only [c]; positivity
  have hc1' : c < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c]; rw [div_lt_div_iff₀ (by norm_num) log_four_thirds_pos_rf]
    have := (lt_div_iff₀ log_four_thirds_pos_rf).mp hc1; linarith only [this]
  have hsqrt_eq : Real.sqrt 3 * Real.sqrt c = Real.sqrt c_C := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; dsimp only [c]; ring
  have hodd := tendsto_extremals_of_hausdorff_oddIcc_rf
    (fun X r N => collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) N)
    (fun X j N => Real.sqrt 3 * syrWalkVal X j N)
    (fun X => ⌊c_C * Real.log (X : ℝ)⌋₊)
    (fun X => ⌊c * Real.log (X : ℝ)⌋₊)
    (Real.sqrt_pos.mpr hc0)
    (fun hδ hε => collatz_hausdorff_oddIcc_rf hc0 hc1 hδ hε)
    (fun {u} hu => by
      have h := syracuse_walk_running_max_clt_rf hc0' hc1' hu
      refine h.congr fun X => probOddIcc_congr X fun N _ => forall₂_congr fun j _ => ?_
      rw [← hsqrt_eq, ← mul_assoc, mul_comm u (Real.sqrt 3), mul_assoc]
      exact mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num)) |>.symm)
    (fun {u} hu => by
      have h := syracuse_walk_running_min_clt_rf hc0' hc1' hu
      refine h.congr fun X => probOddIcc_congr X fun N _ => forall₂_congr fun j _ => ?_
      rw [show -(u * Real.sqrt c_C) = Real.sqrt 3 * -(u * Real.sqrt c) by rw [← hsqrt_eq]; ring]
      exact mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num)) |>.symm)
    (fun {u} hu => by
      have h := syracuse_walk_two_sided_sup_clt_rf hc0' hc1' hu
      refine h.congr fun X => probOddIcc_congr X fun N _ => forall₂_congr fun j _ => ?_
      rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), ← hsqrt_eq, ← mul_assoc,
        mul_comm u (Real.sqrt 3), mul_assoc]
      exact mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (by norm_num)) |>.symm)
  exact probIcc_extremals_of_shell_hausdorff_rf
    (fun X r n => collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n)
    (fun X => ⌊c_C * Real.log (X : ℝ)⌋₊)
    (Real.sqrt_pos.mpr hc0)
    (fun v {_} hδ => collatz_shell_det_hausdorff_rf hc0 v hδ)
    hodd.1 hodd.2.1 hodd.2.2

/-- **Theorem 5.1 (`compressed_running_max_clt`) — Unconditional Compressed-Collatz Running-Maximum Law on ALL `[1, X]`**:
For every `0 < c_T < 2 / log(4/3)` and every `z ≥ 0`,
`lim_{X → ∞} probIcc X (∀ r ≤ ⌊c_T log X⌋, compLogProcess X (r / log X) n ≤ z √c_T) = 2 Φ(z) - 1`. -/
theorem compressed_running_max_clt {c_T : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n ≤ z * Real.sqrt c_T))
      Filter.atTop (nhds (2 * gaussianCDF z - 1)) :=
  (compressed_all_extremals_rf hc0 hc1).1 hz

/-- **Theorem 5.2 (`compressed_running_min_clt`) — Unconditional Compressed-Collatz Running-Minimum Law on ALL `[1, X]`**:
For every `0 < c_T < 2 / log(4/3)` and every `z ≥ 0`,
`lim_{X → ∞} probIcc X (∀ r ≤ ⌊c_T log X⌋, -(z √c_T) ≤ compLogProcess X (r / log X) n) = 2 Φ(z) - 1`. -/
theorem compressed_running_min_clt {c_T : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, -(z * Real.sqrt c_T) ≤ compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n))
      Filter.atTop (nhds (2 * gaussianCDF z - 1)) :=
  (compressed_all_extremals_rf hc0 hc1).2.1 hz

/-- **Theorem 5.3 (`compressed_two_sided_sup_clt`) — Unconditional Compressed-Collatz Two-Sided Supremum Law on ALL `[1, X]`**:
For every `0 < c_T < 2 / log(4/3)` and every `z ≥ 0`,
`lim_{X → ∞} probIcc X (∀ r ≤ ⌊c_T log X⌋, |compLogProcess X (r / log X) n| ≤ z √c_T) = bmSupCDF z`. -/
theorem compressed_two_sided_sup_clt {c_T : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, |compLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n| ≤ z * Real.sqrt c_T))
      Filter.atTop (nhds (bmSupCDF z)) :=
  (compressed_all_extremals_rf hc0 hc1).2.2 hz

/-- **Theorem 5.4 (`standard_running_max_clt`) — Unconditional Standard-Collatz Running-Maximum Law on ALL `[1, X]`**:
For every `0 < c_C < 3 / log(4/3)` and every `z ≥ 0`,
`lim_{X → ∞} probIcc X (∀ r ≤ ⌊c_C log X⌋, collatzLogProcess X (r / log X) n ≤ z √c_C) = 2 Φ(z) - 1`. -/
theorem standard_running_max_clt {c_C : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n ≤ z * Real.sqrt c_C))
      Filter.atTop (nhds (2 * gaussianCDF z - 1)) :=
  (standard_all_extremals_rf hc0 hc1).1 hz

/-- **Theorem 5.5 (`standard_running_min_clt`) — Unconditional Standard-Collatz Running-Minimum Law on ALL `[1, X]`**:
For every `0 < c_C < 3 / log(4/3)` and every `z ≥ 0`,
`lim_{X → ∞} probIcc X (∀ r ≤ ⌊c_C log X⌋, -(z √c_C) ≤ collatzLogProcess X (r / log X) n) = 2 Φ(z) - 1`. -/
theorem standard_running_min_clt {c_C : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, -(z * Real.sqrt c_C) ≤ collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n))
      Filter.atTop (nhds (2 * gaussianCDF z - 1)) :=
  (standard_all_extremals_rf hc0 hc1).2.1 hz

/-- **Theorem 5.6 (`standard_two_sided_sup_clt`) — Unconditional Standard-Collatz Two-Sided Supremum Law on ALL `[1, X]`**:
For every `0 < c_C < 3 / log(4/3)` and every `z ≥ 0`,
`lim_{X → ∞} probIcc X (∀ r ≤ ⌊c_C log X⌋, |collatzLogProcess X (r / log X) n| ≤ z √c_C) = bmSupCDF z`. -/
theorem standard_two_sided_sup_clt {c_C : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ))
    {z : ℝ} (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, |collatzLogProcess X ((r : ℝ) / Real.log (X : ℝ)) n| ≤ z * Real.sqrt c_C))
      Filter.atTop (nhds (bmSupCDF z)) :=
  (standard_all_extremals_rf hc0 hc1).2.2 hz

end Tier3CompressedAndStandardCollatzLaws

end
