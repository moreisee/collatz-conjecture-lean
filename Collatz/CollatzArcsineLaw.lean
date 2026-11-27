module

public import Collatz.CollatzDonskerReflection

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Collatz Lévy Arcsine Laws
## First (Occupation Time), Second (Peak/Argmax Time), and Third (Last Zero Crossing)

This module proves ALL THREE classical Lévy Arcsine Laws unconditionally for the Syracuse map on
odd integers (`oddIcc X`, `0 < c < 1 / log(4/3)`), the Compressed Collatz map on ALL integers
`[1, X]` (`0 < c_T < 2 / log(4/3)`), and the Standard Collatz map on ALL integers `[1, X]`
(`0 < c_C < 3 / log(4/3)`), using purely elementary finite sums, exact Feller combinatorial
identities on `Fin (2K) → Bool`, single-variable calculus (mean value theorem on `arcsin(√x)`),
and the zero-smoothing `IsCoordInterval` Lindeberg swap (`CollatzDonskerReflection`):

1. **Exact Combinatorial Feller Arcsine Identities on `Fin (2K) → Bool` & Elementary Arcsine Limit**:
   - `centralBinomProb j = C(2j, j) / 4^j`, `discreteArcsineCDF K m = ∑_{j ≤ m} u_{2j} u_{2(K-j)}`.
   - Exact First (`ssrw_first_arcsine_exact`), Second (`ssrw_second_arcsine_exact`), and Third
     (`ssrw_third_arcsine_exact`) Arcsine formulas on `ssrw`, plus `discreteArcsineCDF_self` (`= 1`)
     and `tendsto_discreteArcsineCDF` (`→ (2 / π) arcsin(√u)` via MVT on `(2 / π) arcsin(√x)`).
2. **`IsCoordInterval` Verifications & Fixed-`K` Lindeberg Bridge**:
   - `isCoordInterval_occTime`, `isCoordInterval_argmax_gap`, `isCoordInterval_tail_pos`,
     `isCoordInterval_tail_neg`, transferring all three grid functionals between Syracuse and SSRW.
3. **Unconditional Syracuse Lévy Arcsine Laws on `oddIcc X`**:
   - `syracuse_first_arcsine_law`, `syracuse_second_arcsine_law`, `syracuse_third_arcsine_law`.
4. **Unconditional Compressed & Standard Collatz Lévy Arcsine Laws on ALL `[1, X]` (`probIcc X`)**:
   - `compressed_first_arcsine_law`, `compressed_second_arcsine_law`, `compressed_third_arcsine_law`,
   - `standard_first_arcsine_law`, `standard_second_arcsine_law`, `standard_third_arcsine_law`.
-/

@[expose] public section

/-! ### Section 1: Exact Feller Arcsine Identities on `ssrw` & Elementary `(2 / π) arcsin(√u)` Limit -/

section FellerArcsineSSRW

open scoped Classical

/-- Central binomial return probability `u_{2j} = C(2j, j) / 4^j`. -/
noncomputable def centralBinomProb (j : ℕ) : ℝ :=
  ((Nat.choose (2 * j) j : ℕ) : ℝ) / (4 : ℝ) ^ j

/-- Feller's discrete arcsine CDF `∑_{j=0}^{m} u_{2j} u_{2(K-j)}`. -/
noncomputable def discreteArcsineCDF (K m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), centralBinomProb j * centralBinomProb (K - j)

/-- Number of edges `(i, i + 1)` (`0 ≤ i < N`) of `w : Fin N → Bool` on the positive side
(`max(W_i, W_{i+1}) > 0`). -/
def ssrwPosEdgeCount {N : ℕ} (w : Fin N → Bool) : ℕ :=
  ((Finset.range N).filter (fun i => 0 < ssrwPos i w ∨ 0 < ssrwPos (i + 1) w)).card

/-- First index `0 ≤ k ≤ m` attaining the maximum of `f : ℕ → ℝ` on `{0, ..., m}`. -/
noncomputable def firstArgmaxIdx (f : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
      let best := firstArgmaxIdx f m
      if f best < f (m + 1) then m + 1 else best

/-- Last index `0 ≤ k ≤ m` where `f` equals `0` or strictly changes sign across `(k - 1, k)`. -/
noncomputable def lastZeroCrossIdx (f : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
      if f (m + 1) = 0 ∨ f m * f (m + 1) < 0 then m + 1 else lastZeroCrossIdx f m

/-- First index `0 ≤ k ≤ N` attaining the maximum of `ssrwPos · w`. -/
noncomputable def ssrwFirstArgmax {N : ℕ} (w : Fin N → Bool) : ℕ :=
  firstArgmaxIdx (fun k => (ssrwPos k w : ℝ)) N

/-- Last index `0 ≤ k ≤ N` where `ssrwPos k w = 0`. -/
noncomputable def ssrwLastZero {N : ℕ} (w : Fin N → Bool) : ℕ :=
  lastZeroCrossIdx (fun k => (ssrwPos k w : ℝ)) N

/-! #### Basic Characterization of `firstArgmaxIdx` and `lastZeroCrossIdx` -/

theorem firstArgmaxIdx_le (f : ℕ → ℝ) (m : ℕ) : firstArgmaxIdx f m ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
      unfold firstArgmaxIdx; dsimp only
      split_ifs <;> omega

theorem firstArgmaxIdx_is_max (f : ℕ → ℝ) (m : ℕ) : ∀ i ≤ m, f i ≤ f (firstArgmaxIdx f m) := by
  induction m with
  | zero => intro i hi; have h0 : i = 0 := (by omega); subst h0; exact le_rfl
  | succ m ih =>
      intro i hi; unfold firstArgmaxIdx; dsimp only
      split_ifs with hlt
      · rcases eq_or_lt_of_le hi with rfl | hlti
        · exact le_rfl
        · exact le_trans (ih i (by omega)) (le_of_lt hlt)
      · rcases eq_or_lt_of_le hi with rfl | hlti
        · exact not_lt.mp hlt
        · exact ih i (by omega)

theorem firstArgmaxIdx_strict_before (f : ℕ → ℝ) (m : ℕ) :
    ∀ i < firstArgmaxIdx f m, f i < f (firstArgmaxIdx f m) := by
  induction m with
  | zero => intro i hi; simp [firstArgmaxIdx] at hi
  | succ m ih =>
      intro i hi; unfold firstArgmaxIdx at hi ⊢; dsimp only at hi ⊢
      split_ifs at hi ⊢ with hlt
      · exact lt_of_le_of_lt (firstArgmaxIdx_is_max f m i (by omega)) hlt
      · exact ih i hi

theorem firstArgmaxIdx_eq_iff (f : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m) :
    firstArgmaxIdx f m = k ↔ (∀ i < k, f i < f k) ∧ (∀ i ≤ m, f i ≤ f k) := by
  constructor
  · rintro rfl; exact ⟨firstArgmaxIdx_strict_before f m, firstArgmaxIdx_is_max f m⟩
  · rintro ⟨hstrict, hmax⟩
    have hle := firstArgmaxIdx_le f m
    rcases lt_trichotomy (firstArgmaxIdx f m) k with hlt | heq | hgt
    · exact absurd (firstArgmaxIdx_is_max f m k hk) (not_le.mpr (hstrict _ hlt))
    · exact heq
    · exact absurd (hmax _ hle) (not_le.mpr (firstArgmaxIdx_strict_before f m k hgt))

theorem lastZeroCrossIdx_le (f : ℕ → ℝ) (m : ℕ) : lastZeroCrossIdx f m ≤ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
      unfold lastZeroCrossIdx
      split_ifs <;> omega

theorem lastZeroCrossIdx_le_iff (f : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m) :
    lastZeroCrossIdx f m ≤ k ↔ ∀ i, k < i → i ≤ m → f i ≠ 0 ∧ 0 ≤ f (i - 1) * f i := by
  induction m with
  | zero =>
      simp only [lastZeroCrossIdx, Nat.zero_le, true_iff]
      intro i hi1 hi2; omega
  | succ m ih =>
      rcases eq_or_lt_of_le hk with rfl | hkm
      · simp only [lastZeroCrossIdx_le, true_iff]
        intro i hi1 hi2; omega
      · unfold lastZeroCrossIdx
        constructor
        · intro h i hi1 hi2
          split_ifs at h with hc
          · omega
          · push Not at hc
            rcases eq_or_lt_of_le hi2 with rfl | hilt
            · exact ⟨hc.1, hc.2⟩
            · exact (ih (by omega)).mp h i hi1 (by omega)
        · intro hall
          have htop := hall (m + 1) (by omega) le_rfl
          have hcond : ¬ (f (m + 1) = 0 ∨ f m * f (m + 1) < 0) := by
            push Not; exact ⟨htop.1, htop.2⟩
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc hcond)]
          exact (ih (by omega)).mpr (fun i hi1 hi2 => hall i hi1 (by omega))

theorem lastZeroCrossIdx_le_of_pos (f : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m)
    (hpos : ∀ i, k ≤ i → i ≤ m → 0 < f i) : lastZeroCrossIdx f m ≤ k := by
  rw [lastZeroCrossIdx_le_iff f hk]
  intro i hi1 hi2
  exact ⟨ne_of_gt (hpos i (by omega) hi2), mul_nonneg (le_of_lt (hpos (i - 1) (by omega) (by omega))) (le_of_lt (hpos i (by omega) hi2))⟩

theorem lastZeroCrossIdx_le_of_neg (f : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m)
    (hneg : ∀ i, k ≤ i → i ≤ m → f i < 0) : lastZeroCrossIdx f m ≤ k := by
  rw [lastZeroCrossIdx_le_iff f hk]
  intro i hi1 hi2
  exact ⟨ne_of_lt (hneg i (by omega) hi2), mul_nonneg_of_nonpos_of_nonpos (le_of_lt (hneg (i - 1) (by omega) (by omega))) (le_of_lt (hneg i (by omega) hi2))⟩

theorem lastZeroCrossIdx_tail_same_sign (f : ℕ → ℝ) {m k : ℕ} (hk : k < m)
    (hle : lastZeroCrossIdx f m ≤ k) :
    (∀ i, k + 1 ≤ i → i ≤ m → 0 < f i) ∨ (∀ i, k + 1 ≤ i → i ≤ m → f i < 0) := by
  have hall := (lastZeroCrossIdx_le_iff f (le_of_lt hk)).mp hle
  have hstart : f (k + 1) ≠ 0 := (hall (k + 1) (by omega) (by omega)).1
  rcases lt_or_gt_of_ne hstart with hneg0 | hpos0
  · right; intro i hi1 hi2
    induction i, hi1 using Nat.le_induction with
    | base => exact hneg0
    | succ i hi1' ih =>
        have hi_c := hall (i + 1) (by omega) hi2
        have hprev := ih (by omega)
        rcases lt_or_gt_of_ne hi_c.1 with hlt | hgt
        · exact hlt
        · exfalso; have hprod : f i * f (i + 1) < 0 := mul_neg_of_neg_of_pos hprev hgt
          have hge := hi_c.2; simp only [Nat.add_sub_cancel] at hge; linarith only [hprod, hge]
  · left; intro i hi1 hi2
    induction i, hi1 using Nat.le_induction with
    | base => exact hpos0
    | succ i hi1' ih =>
        have hi_c := hall (i + 1) (by omega) hi2
        have hprev := ih (by omega)
        rcases lt_or_gt_of_ne hi_c.1 with hlt | hgt
        · exfalso; have hprod : f i * f (i + 1) < 0 := mul_neg_of_pos_of_neg hprev hlt
          have hge := hi_c.2; simp only [Nat.add_sub_cancel] at hge; linarith only [hprod, hge]
        · exact hgt

/-! #### Exact `ssrw` Structural Lemmas (Parity, Splitting, Reversal, Non-Return) -/

private theorem ssrwPos_parity_as {N : ℕ} (k : ℕ) (hk : k ≤ N) (w : Fin N → Bool) :
    ssrwPos k w % 2 = (k : ℤ) % 2 := by
  induction k with
  | zero => simp [ssrwPos_zero]
  | succ k ih =>
      rw [ssrwPos_succ (by omega : k < N)]
      have hprev := ih (by omega)
      unfold ssrwStep; cases w ⟨k, by omega⟩ <;> simp <;> omega

private theorem ssrwPos_odd_ne_zero_as {N k : ℕ} (hk : 2 * k + 1 ≤ N) (w : Fin N → Bool) :
    ssrwPos (2 * k + 1) w ≠ 0 := by
  have hp := ssrwPos_parity_as (2 * k + 1) hk w; omega

private theorem ssrwPos_step_prod_nonneg_as {N i : ℕ} (hi : i < N) (w : Fin N → Bool) :
    0 ≤ (ssrwPos i w : ℝ) * (ssrwPos (i + 1) w : ℝ) := by
  rw [ssrwPos_succ hi]
  have h1 : (0 : ℤ) ≤ ssrwPos i w * (ssrwPos i w + ssrwStep (w ⟨i, hi⟩)) := by
    unfold ssrwStep
    set x : ℤ := ssrwPos i w
    cases w ⟨i, hi⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rcases le_or_gt x 0 with hx | hx
      · have : x + -1 ≤ 0 := by omega
        nlinarith only [hx, this]
      · have : 0 ≤ x + -1 := by omega
        nlinarith only [hx, this]
    · rcases lt_or_ge x 0 with hx | hx
      · have : x + 1 ≤ 0 := by omega
        nlinarith only [hx, this]
      · have : 0 ≤ x + 1 := by omega
        nlinarith only [hx, this]
  exact_mod_cast h1

private theorem ssrwLastZero_eq_iff_as {N k : ℕ} (hk : k ≤ N) (w : Fin N → Bool) :
    ssrwLastZero w = k ↔ ssrwPos k w = 0 ∧ ∀ i, k < i → i ≤ N → ssrwPos i w ≠ 0 := by
  unfold ssrwLastZero
  have hstep : ∀ m ≤ N, lastZeroCrossIdx (fun j => (ssrwPos j w : ℝ)) m =
      k → ssrwPos k w = 0 ∧ ∀ i, k < i → i ≤ m → ssrwPos i w ≠ 0 := by
    intro m hm
    induction m with
    | zero =>
        intro h; unfold lastZeroCrossIdx at h; subst h
        exact ⟨ssrwPos_zero w, fun i h1 h2 => by omega⟩
    | succ m ih =>
        intro h; unfold lastZeroCrossIdx at h
        have hnn := ssrwPos_step_prod_nonneg_as (by omega : m < N) w
        have hcond : ((ssrwPos (m + 1) w : ℝ) = 0 ∨ (ssrwPos m w : ℝ) * (ssrwPos (m + 1) w : ℝ) < 0) ↔
            ssrwPos (m + 1) w = 0 := by
          constructor
          · rintro (h0 | hlt)
            · exact_mod_cast h0
            · exfalso; linarith only [hnn, hlt]
          · intro h0; left; exact_mod_cast h0
        by_cases hz : ssrwPos (m + 1) w = 0
        · rw [ite_eq_left_iff.mpr (fun hn => absurd (hcond.mpr hz) hn)] at h; subst h
          exact ⟨hz, fun i h1 h2 => by omega⟩
        · rw [ite_eq_right_iff.mpr (fun hc => absurd (hcond.mp hc) hz)] at h
          rcases ih (by omega) h with ⟨hzk, htail⟩
          refine ⟨hzk, fun i h1 h2 => ?_⟩
          rcases eq_or_lt_of_le h2 with rfl | hilt
          · exact hz
          · exact htail i h1 (by omega)
  constructor
  · exact hstep N le_rfl
  · rintro ⟨hzk, htail⟩
    have hle : lastZeroCrossIdx (fun j => (ssrwPos j w : ℝ)) N ≤ k := by
      rw [lastZeroCrossIdx_le_iff _ hk]
      intro i h1 h2
      refine ⟨by exact_mod_cast htail i h1 h2, ?_⟩
      have := ssrwPos_step_prod_nonneg_as (by omega : i - 1 < N) w
      rwa [Nat.sub_add_cancel (by omega)] at this
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq
    · exfalso
      have hbad := (lastZeroCrossIdx_le_iff _ (by omega : lastZeroCrossIdx (fun j => (ssrwPos j w : ℝ)) N ≤ N)).mp le_rfl k hlt hk
      exact hbad.1 (by exact_mod_cast hzk)

private theorem ssrwLastZero_even_as {K : ℕ} (w : Fin (2 * K) → Bool) :
    ∃ j ≤ K, ssrwLastZero w = 2 * j := by
  have hle : ssrwLastZero w ≤ 2 * K := lastZeroCrossIdx_le _ _
  have hz : ssrwPos (ssrwLastZero w) w = 0 := ((ssrwLastZero_eq_iff_as hle w).mp rfl).1
  have hp := ssrwPos_parity_as (ssrwLastZero w) hle w
  rw [hz] at hp
  exact ⟨ssrwLastZero w / 2, by omega, by omega⟩

private theorem ssrwPos_split_left_as {a b : ℕ} (w : Fin (a + b) → Bool) {k : ℕ} (hk : k ≤ a) :
    ssrwPos k w = ssrwPos k (ssrwSplitEquiv a b w).1 := by
  induction k with
  | zero => simp [ssrwPos_zero]
  | succ k ih =>
      rw [ssrwPos_succ (by omega : k < a + b), ssrwPos_succ (by omega : k < a), ih (by omega)]
      rfl

private theorem ssrwPos_split_right_as {a b : ℕ} (w : Fin (a + b) → Bool) {t : ℕ} (ht : t ≤ b) :
    ssrwPos (a + t) w = ssrwPos a (ssrwSplitEquiv a b w).1 + ssrwPos t (ssrwSplitEquiv a b w).2 := by
  induction t with
  | zero => rw [Nat.add_zero, ssrwPos_zero, add_zero]; exact ssrwPos_split_left_as w le_rfl
  | succ t ih =>
      rw [show a + (t + 1) = (a + t) + 1 by omega, ssrwPos_succ (by omega : a + t < a + b),
        ssrwPos_succ (by omega : t < b), ih (by omega), add_assoc]
      congr 2

private theorem ssrwPos_cast_as {N₁ N₂ : ℕ} (hN : N₁ = N₂) (w : Fin N₁ → Bool) {k : ℕ} (hk : k ≤ N₁) :
    ssrwPos k (fun i : Fin N₂ => w ⟨i.val, by omega⟩) = ssrwPos k w := by
  induction k with
  | zero => simp [ssrwPos_zero]
  | succ k ih => rw [ssrwPos_succ (by omega : k < N₂), ssrwPos_succ (by omega : k < N₁), ih (by omega)]

private theorem ssrwPos_no_zero_sign_as {N m : ℕ} (hm : m ≤ N) (w : Fin N → Bool)
    (hne : ∀ k, 1 ≤ k → k ≤ m → ssrwPos k w ≠ 0) :
    (∀ k, 1 ≤ k → k ≤ m → 0 < ssrwPos k w) ∨ (∀ k, 1 ≤ k → k ≤ m → ssrwPos k w < 0) := by
  cases m with
  | zero => left; intro k h1 h2; omega
  | succ m =>
      have h1 := hne 1 le_rfl (by omega)
      rcases lt_or_gt_of_ne h1 with hneg1 | hpos1
      · right; intro k hk1 hk2
        revert hk2
        induction k, hk1 using Nat.le_induction with
        | base => intro _; exact hneg1
        | succ k hk1' ih =>
            intro hk2
            have hp := ih (by omega)
            have hcur := hne (k + 1) (by omega) hk2
            rw [ssrwPos_succ (by omega : k < N)] at hcur ⊢
            unfold ssrwStep at hcur ⊢
            cases hbit : w ⟨k, by omega⟩ <;> simp [hbit] at hcur ⊢ <;> omega
      · left; intro k hk1 hk2
        revert hk2
        induction k, hk1 using Nat.le_induction with
        | base => intro _; exact hpos1
        | succ k hk1' ih =>
            intro hk2
            have hp := ih (by omega)
            have hcur := hne (k + 1) (by omega) hk2
            rw [ssrwPos_succ (by omega : k < N)] at hcur ⊢
            unfold ssrwStep at hcur ⊢
            cases hbit : w ⟨k, by omega⟩ <;> simp [hbit] at hcur ⊢ <;> omega

private theorem ssrwProb_split_prod_as (a b : ℕ) (E₁ : (Fin a → Bool) → Prop) (E₂ : (Fin b → Bool) → Prop) :
    ssrwProb (a + b) (fun w => E₁ (ssrwSplitEquiv a b w).1 ∧ E₂ (ssrwSplitEquiv a b w).2) =
      ssrwProb a E₁ * ssrwProb b E₂ := by
  rw [← ssrwExp_indicator, ← ssrwExp_indicator, ← ssrwExp_indicator]
  have heq : ssrwExp (a + b) (fun w => @ite ℝ (E₁ (ssrwSplitEquiv a b w).1 ∧ E₂ (ssrwSplitEquiv a b w).2) (Classical.propDecidable _) 1 0) =
      ssrwExp (a + b) (fun w => (@ite ℝ (E₁ (ssrwSplitEquiv a b w).1) (Classical.propDecidable _) 1 0) *
        (@ite ℝ (E₂ (ssrwSplitEquiv a b w).2) (Classical.propDecidable _) 1 0)) := by
    unfold ssrwExp; congr 1; apply Finset.sum_congr rfl; intro w _; dsimp only; split_ifs <;> simp_all
  rw [heq, ssrwExp_split_add]
  simp only [Equiv.apply_symm_apply]
  unfold ssrwExp
  have hinner : ∀ w₁ : Fin a → Bool,
      (∑ w₂ : Fin b → Bool, (@ite ℝ (E₁ w₁) (Classical.propDecidable _) 1 0) * (@ite ℝ (E₂ w₂) (Classical.propDecidable _) 1 0)) / (2 : ℝ) ^ b =
        (@ite ℝ (E₁ w₁) (Classical.propDecidable _) 1 0) * ((∑ w₂ : Fin b → Bool, @ite ℝ (E₂ w₂) (Classical.propDecidable _) 1 0) / (2 : ℝ) ^ b) := fun w₁ => by
    rw [← Finset.mul_sum, mul_div_assoc]
  simp_rw [hinner, ← Finset.sum_mul, mul_div_right_comm]

private theorem ssrwProb_cast_eq_as {N₁ N₂ : ℕ} (hN : N₁ = N₂) (E : (Fin N₂ → Bool) → Prop) :
    ssrwProb N₁ (fun w => E (fun i => w ⟨i.val, by omega⟩)) = ssrwProb N₂ E := by
  subst hN; exact ssrwProb_congr _ fun w => Iff.rfl

/-- Exact return-to-zero probability at even time `2j`: `ℙ(W_{2j} = 0) = centralBinomProb j`. -/
theorem ssrwProb_return_zero (j : ℕ) :
    ssrwProb (2 * j) (fun w => ssrwPos (2 * j) w = 0) = centralBinomProb j := by
  unfold ssrwProb centralBinomProb
  have hfilt : (@Finset.filter _ (fun w : Fin (2 * j) → Bool => ssrwPos (2 * j) w = 0) (Classical.decPred _) Finset.univ).card =
      Nat.choose (2 * j) j := by
    rw [← ssrw_card_eq_choose (2 * j) j]; congr 1
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ssrwPos_eq_two_mul_card_sub]
    omega
  rw [hfilt, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]

private theorem centralBinomProb_succ_eq_as (m : ℕ) :
    centralBinomProb (m + 1) = (((Nat.choose (2 * m + 1) (m + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ (2 * m + 1) := by
  unfold centralBinomProb
  have hnat : Nat.choose (2 * (m + 1)) (m + 1) = 2 * Nat.choose (2 * m + 1) (m + 1) := by
    have h1 : Nat.choose (2 * (m + 1)) (m + 1) = Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := by
      simpa only [Nat.succ_eq_add_one, show 2 * (m + 1) = 2 * m + 1 + 1 by omega] using
        Nat.choose_succ_succ (2 * m + 1) m
    have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
      rw [← Nat.choose_symm (show m + 1 ≤ 2 * m + 1 by omega)]; congr 1; omega
    omega
  have hR : ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) = 2 * ((Nat.choose (2 * m + 1) (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hpow : (4 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ (2 * m + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ]; ring
  rw [hR, hpow, mul_div_mul_left _ _ (by norm_num)]

/-- Exact probability that an `ssrw` stays `≤ 0` through time `2m` equals `u_{2m}`. -/
theorem ssrwProb_stay_nonpos_even (m : ℕ) :
    ssrwProb (2 * m) (fun w => ∀ k ≤ 2 * m, ssrwPos k w ≤ 0) = centralBinomProb m := by
  have href := ssrw_reflection_max (2 * m) (h := 1) le_rfl
  have hcongr1 : ssrwProb (2 * m) (fun w => ∀ k ≤ 2 * m, ssrwPos k w ≤ 0) =
      ssrwProb (2 * m) (fun w => ∀ k ≤ 2 * m, ssrwPos k w < 1) :=
    ssrwProb_congr _ fun w => forall₂_congr fun k _ => by omega
  have hcongr2 : ssrwProb (2 * m) (fun w => -1 ≤ ssrwPos (2 * m) w ∧ ssrwPos (2 * m) w < 1) =
      ssrwProb (2 * m) (fun w => ssrwPos (2 * m) w = 0) :=
    ssrwProb_congr _ fun w => by
      have hp := ssrwPos_parity_as (2 * m) le_rfl w; omega
  rw [hcongr1, href, hcongr2, ssrwProb_return_zero]

/-- Exact probability that an `ssrw` stays `≤ 0` through odd time `2m + 1` equals `u_{2(m+1)}`. -/
theorem ssrwProb_stay_nonpos_odd (m : ℕ) :
    ssrwProb (2 * m + 1) (fun w => ∀ k ≤ 2 * m + 1, ssrwPos k w ≤ 0) = centralBinomProb (m + 1) := by
  have href := ssrw_reflection_max (2 * m + 1) (h := 1) le_rfl
  have hcongr1 : ssrwProb (2 * m + 1) (fun w => ∀ k ≤ 2 * m + 1, ssrwPos k w ≤ 0) =
      ssrwProb (2 * m + 1) (fun w => ∀ k ≤ 2 * m + 1, ssrwPos k w < 1) :=
    ssrwProb_congr _ fun w => forall₂_congr fun k _ => by omega
  have hcongr2 : ssrwProb (2 * m + 1) (fun w => -1 ≤ ssrwPos (2 * m + 1) w ∧ ssrwPos (2 * m + 1) w < 1) =
      ssrwProb (2 * m + 1) (fun w => ssrwPos (2 * m + 1) w = -1) :=
    ssrwProb_congr _ fun w => by
      have hp := ssrwPos_parity_as (2 * m + 1) le_rfl w; omega
  have hsym : ssrwProb (2 * m + 1) (fun w => ssrwPos (2 * m + 1) w = -1) =
      ssrwProb (2 * m + 1) (fun w => ssrwPos (2 * m + 1) w = 1) := by
    rw [← ssrwProb_neg]; exact ssrwProb_congr _ fun w => by rw [ssrwPos_neg]; omega
  have h1 : ssrwProb (2 * m + 1) (fun w => ssrwPos (2 * m + 1) w = 1) = centralBinomProb (m + 1) := by
    rw [centralBinomProb_succ_eq_as]; unfold ssrwProb
    have hfilt : (@Finset.filter _ (fun w : Fin (2 * m + 1) → Bool => ssrwPos (2 * m + 1) w = 1) (Classical.decPred _) Finset.univ).card =
        Nat.choose (2 * m + 1) (m + 1) := by
      rw [← ssrw_card_eq_choose (2 * m + 1) (m + 1)]; congr 1
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ssrwPos_eq_two_mul_card_sub]
      omega
    rw [hfilt]
  rw [hcongr1, href, hcongr2, hsym, h1]

/-- Exact probability that an `ssrw` stays strictly positive for `1 ≤ k ≤ N` (`N ≥ 1`). -/
theorem ssrwProb_strict_pos_even {m : ℕ} (hm : 1 ≤ m) :
    ssrwProb (2 * m) (fun w => ∀ k, 1 ≤ k → k ≤ 2 * m → 0 < ssrwPos k w) = centralBinomProb m / 2 := by
  have hN : 1 + (2 * (m - 1) + 1) = 2 * m := by omega
  have hcast : ssrwProb (2 * m) (fun w => ∀ k, 1 ≤ k → k ≤ 2 * m → 0 < ssrwPos k w) =
      ssrwProb (1 + (2 * (m - 1) + 1)) (fun w =>
        (ssrwSplitEquiv 1 (2 * (m - 1) + 1) w).1 ⟨0, by omega⟩ = true ∧
        ∀ t ≤ 2 * (m - 1) + 1, 0 ≤ ssrwPos t (ssrwSplitEquiv 1 (2 * (m - 1) + 1) w).2) := by
    rw [← ssrwProb_cast_eq_as hN]
    apply ssrwProb_congr; intro w
    constructor
    · intro h
      have h1 : 0 < ssrwPos 1 w := by
        have := h 1 le_rfl (by omega); rwa [ssrwPos_cast_as hN w (by omega)] at this
      have hw0 : (ssrwSplitEquiv 1 (2 * (m - 1) + 1) w).1 ⟨0, by omega⟩ = true := by
        have hs : ssrwPos 1 w = ssrwStep (w ⟨0, by omega⟩) := by
          rw [ssrwPos_succ (by omega : 0 < 1 + (2 * (m - 1) + 1)), ssrwPos_zero, zero_add]
        rw [hs] at h1; unfold ssrwStep at h1
        change w ⟨0, by omega⟩ = true
        cases hcase : w ⟨0, by omega⟩ <;> simp_all
      refine ⟨hw0, fun t ht => ?_⟩
      have hpos : 0 < ssrwPos (1 + t) w := by
        have := h (1 + t) (by omega) (by omega); rwa [ssrwPos_cast_as hN w (by omega)] at this
      rw [ssrwPos_split_right_as w ht] at hpos
      have hs1 : ssrwPos 1 (ssrwSplitEquiv 1 (2 * (m - 1) + 1) w).1 = 1 := by
        rw [ssrwPos_succ (by omega : 0 < 1), ssrwPos_zero, zero_add, hw0]; rfl
      omega
    · rintro ⟨hw0, htail⟩ k hk1 hk2
      rw [ssrwPos_cast_as hN w (by omega)]
      have hk_eq : k = 1 + (k - 1) := by omega
      rw [hk_eq, ssrwPos_split_right_as w (by omega : k - 1 ≤ 2 * (m - 1) + 1)]
      have hs1 : ssrwPos 1 (ssrwSplitEquiv 1 (2 * (m - 1) + 1) w).1 = 1 := by
        rw [ssrwPos_succ (by omega : 0 < 1), ssrwPos_zero, zero_add, hw0]; rfl
      have := htail (k - 1) (by omega); omega
  rw [hcast, ssrwProb_split_prod_as 1 (2 * (m - 1) + 1)
    (fun w₁ => w₁ ⟨0, by omega⟩ = true)
    (fun w₂ => ∀ t ≤ 2 * (m - 1) + 1, 0 ≤ ssrwPos t w₂)]
  have hfirst : ssrwProb 1 (fun w : Fin 1 → Bool => w ⟨0, by omega⟩ = true) = 1 / 2 := by
    unfold ssrwProb
    have hcard : (@Finset.filter _ (fun w : Fin 1 → Bool => w ⟨0, by omega⟩ = true) (Classical.decPred _) Finset.univ).card = 1 := by
      have heq : (@Finset.filter _ (fun w : Fin 1 → Bool => w ⟨0, by omega⟩ = true) (Classical.decPred _) Finset.univ) = {fun _ => true} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; funext i; have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega); subst hi0; exact h
        · rintro rfl; rfl
      rw [heq, Finset.card_singleton]
    rw [hcard]; norm_num
  have hsecond : ssrwProb (2 * (m - 1) + 1) (fun w => ∀ t ≤ 2 * (m - 1) + 1, 0 ≤ ssrwPos t w) =
      centralBinomProb m := by
    rw [← ssrwProb_neg]
    have hcongr : ssrwProb (2 * (m - 1) + 1) (fun w => ∀ t ≤ 2 * (m - 1) + 1, 0 ≤ ssrwPos t (fun i => !w i)) =
        ssrwProb (2 * (m - 1) + 1) (fun w => ∀ t ≤ 2 * (m - 1) + 1, ssrwPos t w ≤ 0) :=
      ssrwProb_congr _ fun w => forall₂_congr fun t _ => by rw [ssrwPos_neg]; omega
    rw [hcongr, ssrwProb_stay_nonpos_odd, Nat.sub_add_cancel hm]
  rw [hfirst, hsecond]; ring

theorem ssrwProb_strict_pos_odd (m : ℕ) :
    ssrwProb (2 * m + 1) (fun w => ∀ k, 1 ≤ k → k ≤ 2 * m + 1 → 0 < ssrwPos k w) = centralBinomProb m / 2 := by
  have hN : 1 + 2 * m = 2 * m + 1 := by omega
  have hcast : ssrwProb (2 * m + 1) (fun w => ∀ k, 1 ≤ k → k ≤ 2 * m + 1 → 0 < ssrwPos k w) =
      ssrwProb (1 + 2 * m) (fun w =>
        (ssrwSplitEquiv 1 (2 * m) w).1 ⟨0, by omega⟩ = true ∧
        ∀ t ≤ 2 * m, 0 ≤ ssrwPos t (ssrwSplitEquiv 1 (2 * m) w).2) := by
    rw [← ssrwProb_cast_eq_as hN]
    apply ssrwProb_congr; intro w
    constructor
    · intro h
      have h1 : 0 < ssrwPos 1 w := by
        have := h 1 le_rfl (by omega); rwa [ssrwPos_cast_as hN w (by omega)] at this
      have hw0 : (ssrwSplitEquiv 1 (2 * m) w).1 ⟨0, by omega⟩ = true := by
        have hs : ssrwPos 1 w = ssrwStep (w ⟨0, by omega⟩) := by
          rw [ssrwPos_succ (by omega : 0 < 1 + 2 * m), ssrwPos_zero, zero_add]
        rw [hs] at h1; unfold ssrwStep at h1
        change w ⟨0, by omega⟩ = true
        cases hcase : w ⟨0, by omega⟩ <;> simp_all
      refine ⟨hw0, fun t ht => ?_⟩
      have hpos : 0 < ssrwPos (1 + t) w := by
        have := h (1 + t) (by omega) (by omega); rwa [ssrwPos_cast_as hN w (by omega)] at this
      rw [ssrwPos_split_right_as w ht] at hpos
      have hs1 : ssrwPos 1 (ssrwSplitEquiv 1 (2 * m) w).1 = 1 := by
        rw [ssrwPos_succ (by omega : 0 < 1), ssrwPos_zero, zero_add, hw0]; rfl
      omega
    · rintro ⟨hw0, htail⟩ k hk1 hk2
      rw [ssrwPos_cast_as hN w (by omega)]
      have hk_eq : k = 1 + (k - 1) := by omega
      rw [hk_eq, ssrwPos_split_right_as w (by omega : k - 1 ≤ 2 * m)]
      have hs1 : ssrwPos 1 (ssrwSplitEquiv 1 (2 * m) w).1 = 1 := by
        rw [ssrwPos_succ (by omega : 0 < 1), ssrwPos_zero, zero_add, hw0]; rfl
      have := htail (k - 1) (by omega); omega
  rw [hcast, ssrwProb_split_prod_as 1 (2 * m)
    (fun w₁ => w₁ ⟨0, by omega⟩ = true)
    (fun w₂ => ∀ t ≤ 2 * m, 0 ≤ ssrwPos t w₂)]
  have hfirst : ssrwProb 1 (fun w : Fin 1 → Bool => w ⟨0, by omega⟩ = true) = 1 / 2 := by
    unfold ssrwProb
    have hcard : (@Finset.filter _ (fun w : Fin 1 → Bool => w ⟨0, by omega⟩ = true) (Classical.decPred _) Finset.univ).card = 1 := by
      have heq : (@Finset.filter _ (fun w : Fin 1 → Bool => w ⟨0, by omega⟩ = true) (Classical.decPred _) Finset.univ) = {fun _ => true} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; funext i; have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega); subst hi0; exact h
        · rintro rfl; rfl
      rw [heq, Finset.card_singleton]
    rw [hcard]; norm_num
  have hsecond : ssrwProb (2 * m) (fun w => ∀ t ≤ 2 * m, 0 ≤ ssrwPos t w) = centralBinomProb m := by
    rw [← ssrwProb_neg]
    have hcongr : ssrwProb (2 * m) (fun w => ∀ t ≤ 2 * m, 0 ≤ ssrwPos t (fun i => !w i)) =
        ssrwProb (2 * m) (fun w => ∀ t ≤ 2 * m, ssrwPos t w ≤ 0) :=
      ssrwProb_congr _ fun w => forall₂_congr fun t _ => by rw [ssrwPos_neg]; omega
    rw [hcongr, ssrwProb_stay_nonpos_even]
  rw [hfirst, hsecond]; ring

private theorem ssrwProb_disjoint_union_as (N : ℕ) (E F : (Fin N → Bool) → Prop)
    (hdisj : ∀ w, ¬ (E w ∧ F w)) :
    ssrwProb N (fun w => E w ∨ F w) = ssrwProb N E + ssrwProb N F := by
  unfold ssrwProb
  have hpart : (@Finset.filter _ (fun w : Fin N → Bool => E w ∨ F w) (Classical.decPred _) Finset.univ) =
      (@Finset.filter _ E (Classical.decPred _) Finset.univ) ∪
      (@Finset.filter _ F (Classical.decPred _) Finset.univ) := by
    ext w; simp [Finset.mem_union, Finset.mem_filter]
  have hd : Disjoint (@Finset.filter _ E (Classical.decPred _) Finset.univ)
      (@Finset.filter _ F (Classical.decPred _) Finset.univ) := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact hdisj w ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  rw [hpart, Finset.card_union_of_disjoint hd, Nat.cast_add, add_div]

private theorem ssrwProb_finset_biUnion_as {α : Type*} (N : ℕ) (S : Finset α) (E : α → (Fin N → Bool) → Prop)
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ w, ¬ (E a w ∧ E b w)) :
    ssrwProb N (fun w => ∃ a ∈ S, E a w) = ∑ a ∈ S, ssrwProb N (E a) := by
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
      unfold ssrwProb; simp
  | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      have hcongr : ssrwProb N (fun w => ∃ x ∈ insert a S, E x w) =
          ssrwProb N (fun w => E a w ∨ ∃ x ∈ S, E x w) :=
        ssrwProb_congr _ fun w => by simp
      rw [hcongr, ssrwProb_disjoint_union_as, ih]
      · intro x hx y hy hxy w; exact hdisj x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy w
      · intro w ⟨hEa, x, hx, hEx⟩
        exact hdisj a (Finset.mem_insert_self a S) x (Finset.mem_insert_of_mem hx) (fun heq => ha (heq ▸ hx)) w ⟨hEa, hEx⟩

/-- Exact non-return probability through even time `2m`: `ℙ(∀ 1 ≤ k ≤ 2m, W_k ≠ 0) = centralBinomProb m`. -/
theorem ssrwProb_no_return_even (m : ℕ) :
    ssrwProb (2 * m) (fun w => ∀ k, 1 ≤ k → k ≤ 2 * m → ssrwPos k w ≠ 0) = centralBinomProb m := by
  cases m with
  | zero =>
      unfold ssrwProb centralBinomProb
      have : (Finset.univ.filter (fun w : Fin 0 → Bool => ∀ k, 1 ≤ k → k ≤ 0 → ssrwPos k w ≠ 0)) = Finset.univ := by
        ext w; simp; intro k h1 h2; omega
      rw [this]; simp
  | succ m =>
      have hsplit : ssrwProb (2 * (m + 1)) (fun w => ∀ k, 1 ≤ k → k ≤ 2 * (m + 1) → ssrwPos k w ≠ 0) =
          ssrwProb (2 * (m + 1)) (fun w =>
            (∀ k, 1 ≤ k → k ≤ 2 * (m + 1) → 0 < ssrwPos k w) ∨
            (∀ k, 1 ≤ k → k ≤ 2 * (m + 1) → ssrwPos k w < 0)) := by
        apply ssrwProb_congr; intro w; constructor
        · exact ssrwPos_no_zero_sign_as le_rfl w
        · rintro (hpos | hneg) k hk1 hk2
          · exact ne_of_gt (hpos k hk1 hk2)
          · exact ne_of_lt (hneg k hk1 hk2)
      rw [hsplit, ssrwProb_disjoint_union_as]
      · have hsym : ssrwProb (2 * (m + 1)) (fun w => ∀ k, 1 ≤ k → k ≤ 2 * (m + 1) → ssrwPos k w < 0) =
            ssrwProb (2 * (m + 1)) (fun w => ∀ k, 1 ≤ k → k ≤ 2 * (m + 1) → 0 < ssrwPos k w) := by
          rw [← ssrwProb_neg]; exact ssrwProb_congr _ fun w =>
            forall₃_congr fun k _ _ => by rw [ssrwPos_neg]; omega
        rw [hsym, ssrwProb_strict_pos_even (Nat.succ_pos m)]; ring
      · intro w ⟨h1, h2⟩; have := h1 1 le_rfl (by omega); have := h2 1 le_rfl (by omega); omega

/-! #### Exact Third, Second, and First Discrete Arcsine Laws on `ssrw` -/

/-- **Feller's Exact Discrete Third Arcsine Law** (point mass):
`ℙ_{2K}(ssrwLastZero w = 2j) = u_{2j} * u_{2(K - j)}` for all `j ≤ K`. -/
theorem ssrw_third_arcsine_point (K j : ℕ) (hj : j ≤ K) :
    ssrwProb (2 * K) (fun w => ssrwLastZero w = 2 * j) =
      centralBinomProb j * centralBinomProb (K - j) := by
  have hN : 2 * j + 2 * (K - j) = 2 * K := by omega
  have hcast : ssrwProb (2 * K) (fun w => ssrwLastZero w = 2 * j) =
      ssrwProb (2 * j + 2 * (K - j)) (fun w =>
        ssrwPos (2 * j) (ssrwSplitEquiv (2 * j) (2 * (K - j)) w).1 = 0 ∧
        ∀ t, 1 ≤ t → t ≤ 2 * (K - j) → ssrwPos t (ssrwSplitEquiv (2 * j) (2 * (K - j)) w).2 ≠ 0) := by
    rw [← ssrwProb_cast_eq_as hN]
    apply ssrwProb_congr; intro w
    rw [ssrwLastZero_eq_iff_as (by omega : 2 * j ≤ 2 * K)]
    constructor
    · rintro ⟨hz, htail⟩
      have hz' : ssrwPos (2 * j) (ssrwSplitEquiv (2 * j) (2 * (K - j)) w).1 = 0 := by
        rw [← ssrwPos_split_left_as w le_rfl, ← ssrwPos_cast_as hN w (by omega)]; exact hz
      refine ⟨hz', fun t ht1 ht2 => ?_⟩
      have hne := htail (2 * j + t) (by omega) (by omega)
      rw [ssrwPos_cast_as hN w (by omega), ssrwPos_split_right_as w ht2, hz', zero_add] at hne
      exact hne
    · rintro ⟨hz', htail'⟩
      have hz : ssrwPos (2 * j) (fun i : Fin (2 * K) => w ⟨i.val, by omega⟩) = 0 := by
        rw [ssrwPos_cast_as hN w (by omega), ssrwPos_split_left_as w le_rfl]; exact hz'
      refine ⟨hz, fun i hi1 hi2 => ?_⟩
      rw [ssrwPos_cast_as hN w (by omega), show i = 2 * j + (i - 2 * j) by omega,
        ssrwPos_split_right_as w (by omega : i - 2 * j ≤ 2 * (K - j)), hz', zero_add]
      exact htail' (i - 2 * j) (by omega) (by omega)
  rw [hcast, ssrwProb_split_prod_as (2 * j) (2 * (K - j))
    (fun w₁ => ssrwPos (2 * j) w₁ = 0)
    (fun w₂ => ∀ t, 1 ≤ t → t ≤ 2 * (K - j) → ssrwPos t w₂ ≠ 0),
    ssrwProb_return_zero, ssrwProb_no_return_even]

/-- **Feller's Exact Discrete Third Arcsine Law** (CDF):
`ℙ_{2K}(ssrwLastZero w ≤ 2m) = discreteArcsineCDF K m` for all `m ≤ K`. -/
theorem ssrw_third_arcsine_exact (K m : ℕ) (hm : m ≤ K) :
    ssrwProb (2 * K) (fun w => ssrwLastZero w ≤ 2 * m) = discreteArcsineCDF K m := by
  have hcongr : ssrwProb (2 * K) (fun w => ssrwLastZero w ≤ 2 * m) =
      ssrwProb (2 * K) (fun w => ∃ j ∈ Finset.range (m + 1), ssrwLastZero w = 2 * j) := by
    apply ssrwProb_congr; intro w; constructor
    · intro hle
      rcases ssrwLastZero_even_as w with ⟨j, _, hj⟩
      exact ⟨j, Finset.mem_range.mpr (by omega), hj⟩
    · rintro ⟨j, hj, heq⟩; have := Finset.mem_range.mp hj; omega
  rw [hcongr, ssrwProb_finset_biUnion_as]
  · unfold discreteArcsineCDF
    exact Finset.sum_congr rfl fun j hj => ssrw_third_arcsine_point K j (by have := Finset.mem_range.mp hj; omega)
  · intro a _ b _ hab w ⟨h1, h2⟩; omega

/-- Feller's convolution identity: `discreteArcsineCDF K K = ∑_{j=0}^K u_{2j} u_{2(K-j)} = 1`. -/
theorem discreteArcsineCDF_self (K : ℕ) : discreteArcsineCDF K K = 1 := by
  rw [← ssrw_third_arcsine_exact K K le_rfl]
  unfold ssrwProb
  have hall : (@Finset.filter _ (fun w : Fin (2 * K) → Bool => ssrwLastZero w ≤ 2 * K) (Classical.decPred _) Finset.univ) = Finset.univ := by
    ext w; simp [ssrwLastZero, lastZeroCrossIdx_le]
  rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hne : (2 : ℝ) ^ (2 * K) ≠ 0 := by positivity
  simp [hne]

/-- Reversal symmetry for `ssrw`: reversing `w : Fin k → Bool` preserves `ssrwProb k` and
maps `W_k - W_{k - t}` to `W_t(w_rev)`. -/
private theorem ssrwPos_rev_as {k : ℕ} (w : Fin k → Bool) {t : ℕ} (ht : t ≤ k) :
    ssrwPos t (fun i : Fin k => w (Fin.rev i)) = ssrwPos k w - ssrwPos (k - t) w := by
  induction t with
  | zero => simp [ssrwPos_zero]
  | succ t ih =>
      rw [ssrwPos_succ (by omega : t < k), ih (by omega)]
      have hprev : ssrwPos (k - t) w = ssrwPos (k - (t + 1)) w + ssrwStep (w ⟨k - (t + 1), by omega⟩) := by
        have heq : k - t = (k - (t + 1)) + 1 := by omega
        rw [heq, ssrwPos_succ (by omega : k - (t + 1) < k)]
      have hrev : Fin.rev (⟨t, by omega⟩ : Fin k) = ⟨k - (t + 1), by omega⟩ := by
        ext; simp [Fin.rev]
      rw [hrev, hprev]; ring

private theorem ssrwProb_rev_as (k : ℕ) (E : (Fin k → Bool) → Prop) :
    ssrwProb k (fun w => E (fun i => w (Fin.rev i))) = ssrwProb k E := by
  unfold ssrwProb; congr 1; exact_mod_cast
    Finset.card_bij (fun (w : Fin k → Bool) _ => fun i => w (Fin.rev i))
      (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
      (fun w₁ _ w₂ _ heq => by
        funext i; have := congrFun heq (Fin.rev i); simpa only [Fin.rev_rev] using this)
      (fun w hw => ⟨fun i => w (Fin.rev i),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have : (fun i : Fin k => w (Fin.rev (Fin.rev i))) = w := by funext i; simp
          rw [this]; exact (Finset.mem_filter.mp hw).2⟩,
        by funext i; simp⟩)

/-- **Feller's Exact Discrete Second Arcsine Law** (point mass):
For any `N` and `k ≤ N`, `ℙ_N(ssrwFirstArgmax w = k)` factors into strict-pos prefix × nonpos suffix! -/
theorem ssrw_second_arcsine_point (N k : ℕ) (hk : k ≤ N) :
    ssrwProb N (fun w => ssrwFirstArgmax w = k) =
      ssrwProb k (fun w => ∀ t, 1 ≤ t → t ≤ k → 0 < ssrwPos t w) *
        ssrwProb (N - k) (fun w => ∀ t ≤ N - k, ssrwPos t w ≤ 0) := by
  have hN : k + (N - k) = N := by omega
  have hcast : ssrwProb N (fun w => ssrwFirstArgmax w = k) =
      ssrwProb (k + (N - k)) (fun w =>
        (∀ t, 1 ≤ t → t ≤ k → 0 < ssrwPos t (fun i => (ssrwSplitEquiv k (N - k) w).1 (Fin.rev i))) ∧
        (∀ t ≤ N - k, ssrwPos t (ssrwSplitEquiv k (N - k) w).2 ≤ 0)) := by
    rw [← ssrwProb_cast_eq_as hN]
    apply ssrwProb_congr; intro w
    unfold ssrwFirstArgmax
    rw [firstArgmaxIdx_eq_iff _ hk]
    constructor
    · rintro ⟨hstrict, hmax⟩
      constructor
      · intro t ht1 ht2
        rw [ssrwPos_rev_as _ ht2, ← ssrwPos_split_left_as w le_rfl, ← ssrwPos_split_left_as w (by omega : k - t ≤ k)]
        have hlt : (ssrwPos (k - t) w : ℝ) < (ssrwPos k w : ℝ) := by
          rw [← ssrwPos_cast_as hN w (by omega), ← ssrwPos_cast_as hN w (by omega)]; exact hstrict (k - t) (by omega)
        have hltZ : ssrwPos (k - t) w < ssrwPos k w := by exact_mod_cast hlt
        omega
      · intro t ht
        have hle : (ssrwPos (k + t) w : ℝ) ≤ (ssrwPos k w : ℝ) := by
          rw [← ssrwPos_cast_as hN w (by omega), ← ssrwPos_cast_as hN w (by omega)]; exact hmax (k + t) (by omega)
        have hleZ : ssrwPos (k + t) w ≤ ssrwPos k w := by exact_mod_cast hle
        rw [ssrwPos_split_right_as w ht, ssrwPos_split_left_as w le_rfl] at hleZ; omega
    · rintro ⟨hpref, hsuff⟩
      constructor
      · intro i hi
        rw [ssrwPos_cast_as hN w (by omega), ssrwPos_cast_as hN w (by omega)]
        have hpos := hpref (k - i) (by omega) (by omega)
        rw [ssrwPos_rev_as _ (by omega : k - i ≤ k), Nat.sub_sub_self (le_of_lt hi),
          ← ssrwPos_split_left_as w le_rfl, ← ssrwPos_split_left_as w (le_of_lt hi)] at hpos
        exact_mod_cast (show ssrwPos i w < ssrwPos k w by omega)
      · intro i hi
        rw [ssrwPos_cast_as hN w (by omega), ssrwPos_cast_as hN w (by omega)]
        by_cases hik : i ≤ k
        · rcases eq_or_lt_of_le hik with rfl | hlt
          · exact le_rfl
          · have hpos := hpref (k - i) (by omega) (by omega)
            rw [ssrwPos_rev_as _ (by omega : k - i ≤ k), Nat.sub_sub_self (le_of_lt hlt),
              ← ssrwPos_split_left_as w le_rfl, ← ssrwPos_split_left_as w (le_of_lt hlt)] at hpos
            exact_mod_cast (show ssrwPos i w ≤ ssrwPos k w by omega)
        · have hle := hsuff (i - k) (by omega)
          have hadd := ssrwPos_split_right_as w (by omega : i - k ≤ N - k)
          rw [Nat.add_sub_cancel' (by omega : k ≤ i), ← ssrwPos_split_left_as w le_rfl] at hadd
          exact_mod_cast (show ssrwPos i w ≤ ssrwPos k w by omega)
  rw [hcast, ssrwProb_split_prod_as k (N - k)
    (fun w₁ => ∀ t, 1 ≤ t → t ≤ k → 0 < ssrwPos t (fun i => w₁ (Fin.rev i)))
    (fun w₂ => ∀ t ≤ N - k, ssrwPos t w₂ ≤ 0),
    ssrwProb_rev_as k (fun w => ∀ t, 1 ≤ t → t ≤ k → 0 < ssrwPos t w)]

/-- **Feller's Exact Discrete Second Arcsine Law** (CDF):
For all `K` and `m ≤ K`,
`ℙ_{2K}(ssrwFirstArgmax w ≤ 2m) = discreteArcsineCDF K m + (u_{2K} - u_{2m} * u_{2(K - m)}) / 2`! -/
theorem ssrw_second_arcsine_exact (K m : ℕ) (hm : m ≤ K) :
    ssrwProb (2 * K) (fun w => ssrwFirstArgmax w ≤ 2 * m) =
      discreteArcsineCDF K m + (centralBinomProb K - centralBinomProb m * centralBinomProb (K - m)) / 2 := by
  induction m with
  | zero =>
      have hcongr : ssrwProb (2 * K) (fun w => ssrwFirstArgmax w ≤ 0) =
          ssrwProb (2 * K) (fun w => ssrwFirstArgmax w = 0) :=
        ssrwProb_congr _ fun w => Nat.le_zero
      rw [hcongr, ssrw_second_arcsine_point (2 * K) 0 (Nat.zero_le _), Nat.sub_zero, ssrwProb_stay_nonpos_even]
      have h0 : ssrwProb 0 (fun w => ∀ t, 1 ≤ t → t ≤ 0 → 0 < ssrwPos t w) = 1 := by
        unfold ssrwProb
        have : (@Finset.filter _ (fun w : Fin 0 → Bool => ∀ t, 1 ≤ t → t ≤ 0 → 0 < ssrwPos t w) (Classical.decPred _) Finset.univ) = Finset.univ := by
          ext w; simp; intro t h1 h2; omega
        rw [this]; simp
      rw [h0, one_mul]; unfold discreteArcsineCDF centralBinomProb; simp
  | succ m ih =>
      have hsplit1 : ssrwProb (2 * K) (fun w => ssrwFirstArgmax w ≤ 2 * (m + 1)) =
          ssrwProb (2 * K) (fun w => ssrwFirstArgmax w ≤ 2 * m) +
            ssrwProb (2 * K) (fun w => ssrwFirstArgmax w = 2 * m + 1) +
            ssrwProb (2 * K) (fun w => ssrwFirstArgmax w = 2 * m + 2) := by
        have heq1 : ssrwProb (2 * K) (fun w => ssrwFirstArgmax w ≤ 2 * (m + 1)) =
            ssrwProb (2 * K) (fun w => ssrwFirstArgmax w ≤ 2 * m + 1 ∨ ssrwFirstArgmax w = 2 * m + 2) :=
          ssrwProb_congr _ fun w => by omega
        have heq2 : ssrwProb (2 * K) (fun w => ssrwFirstArgmax w ≤ 2 * m + 1) =
            ssrwProb (2 * K) (fun w => ssrwFirstArgmax w ≤ 2 * m ∨ ssrwFirstArgmax w = 2 * m + 1) :=
          ssrwProb_congr _ fun w => by omega
        rw [heq1, ssrwProb_disjoint_union_as _ _ _ (fun w ⟨h1, h2⟩ => by omega),
          heq2, ssrwProb_disjoint_union_as _ _ _ (fun w ⟨h1, h2⟩ => by omega)]
      have hpt1 : ssrwProb (2 * K) (fun w => ssrwFirstArgmax w = 2 * m + 1) =
          centralBinomProb m * centralBinomProb (K - m) / 2 := by
        rw [ssrw_second_arcsine_point (2 * K) (2 * m + 1) (by omega), ssrwProb_strict_pos_odd m]
        have hsub : 2 * K - (2 * m + 1) = 2 * (K - m - 1) + 1 := by omega
        rw [hsub, ssrwProb_stay_nonpos_odd (K - m - 1), show K - m - 1 + 1 = K - m by omega]; ring
      have hpt2 : ssrwProb (2 * K) (fun w => ssrwFirstArgmax w = 2 * m + 2) =
          centralBinomProb (m + 1) * centralBinomProb (K - (m + 1)) / 2 := by
        rw [ssrw_second_arcsine_point (2 * K) (2 * m + 2) (by omega),
          show 2 * m + 2 = 2 * (m + 1) by omega, ssrwProb_strict_pos_even (Nat.succ_pos m),
          show 2 * K - 2 * (m + 1) = 2 * (K - (m + 1)) by omega, ssrwProb_stay_nonpos_even]; ring
      rw [hsplit1, ih (by omega), hpt1, hpt2]
      unfold discreteArcsineCDF
      conv_rhs => rw [Finset.sum_range_succ]
      ring

/-! #### Exact First Discrete Arcsine Law on `ssrw` (`ssrwPosEdgeCount`) -/

/-- Exact first-return-to-zero time `τ₀(w)` for walks that hit `0` in `[1, N]`. -/
private noncomputable def ssrwFirstReturn {N : ℕ} (w : Fin N → Bool) : ℕ :=
  if h : ∃ k, 1 ≤ k ∧ k ≤ N ∧ ssrwPos k w = 0 then Nat.find h else 0

private theorem ssrwFirstReturn_spec_as {N : ℕ} {w : Fin N → Bool}
    (h : ∃ k, 1 ≤ k ∧ k ≤ N ∧ ssrwPos k w = 0) :
    1 ≤ ssrwFirstReturn w ∧ ssrwFirstReturn w ≤ N ∧ ssrwPos (ssrwFirstReturn w) w = 0 ∧
      ∀ t, 1 ≤ t → t < ssrwFirstReturn w → ssrwPos t w ≠ 0 := by
  unfold ssrwFirstReturn; split_ifs
  have hs := Nat.find_spec h
  refine ⟨hs.1, hs.2.1, hs.2.2, fun t ht1 ht2 hzt => Nat.find_min h ht2 ⟨ht1, by omega, hzt⟩⟩

private theorem ssrwFirstReturn_eq_iff_as {N k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ N) (w : Fin N → Bool) :
    ssrwFirstReturn w = k ↔ ssrwPos k w = 0 ∧ ∀ t, 1 ≤ t → t < k → ssrwPos t w ≠ 0 := by
  constructor
  · intro heq
    have hex : ∃ m, 1 ≤ m ∧ m ≤ N ∧ ssrwPos m w = 0 := by
      by_contra hno
      unfold ssrwFirstReturn at heq
      split_ifs at heq; omega
    have hs := ssrwFirstReturn_spec_as hex; rw [heq] at hs; exact ⟨hs.2.2.1, hs.2.2.2⟩
  · rintro ⟨hzk, hmin⟩
    have hex : ∃ m, 1 ≤ m ∧ m ≤ N ∧ ssrwPos m w = 0 := ⟨k, hk1, hk2, hzk⟩
    have hs := ssrwFirstReturn_spec_as hex
    rcases lt_trichotomy (ssrwFirstReturn w) k with hlt | heq | hgt
    · exact absurd hs.2.2.1 (hmin _ hs.1 hlt)
    · exact heq
    · exact absurd hzk (hs.2.2.2 k hk1 hgt)

/-- First-return probability at even time `2r` (`r ≥ 1`): `f_{2r} := ℙ_{2r}(τ₀ = 2r)`. -/
private noncomputable def firstReturnProb_as (r : ℕ) : ℝ :=
  ssrwProb (2 * r) (fun w => ssrwPos (2 * r) w = 0 ∧ ∀ t, 1 ≤ t → t < 2 * r → ssrwPos t w ≠ 0)

/-- Feller's convolution recurrence for returns to zero: `u_{2m} = ∑_{r=1}^m f_{2r} u_{2(m-r)}` (`m ≥ 1`). -/
private theorem centralBinomProb_renewal_as {m : ℕ} (hm : 1 ≤ m) :
    centralBinomProb m = ∑ r ∈ Finset.Icc 1 m, firstReturnProb_as r * centralBinomProb (m - r) := by
  rw [← ssrwProb_return_zero m]
  have hpart : ssrwProb (2 * m) (fun w => ssrwPos (2 * m) w = 0) =
      ssrwProb (2 * m) (fun w => ∃ r ∈ Finset.Icc 1 m, ssrwFirstReturn w = 2 * r ∧ ssrwPos (2 * m) w = 0) := by
    apply ssrwProb_congr; intro w; constructor
    · intro hz
      have hex : ∃ k, 1 ≤ k ∧ k ≤ 2 * m ∧ ssrwPos k w = 0 := ⟨2 * m, by omega, le_rfl, hz⟩
      have hs := ssrwFirstReturn_spec_as hex
      have hp := ssrwPos_parity_as (ssrwFirstReturn w) hs.2.1 w
      rw [hs.2.2.1] at hp
      exact ⟨ssrwFirstReturn w / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hz⟩
    · rintro ⟨_, _, _, hz⟩; exact hz
  rw [hpart, ssrwProb_finset_biUnion_as]
  · apply Finset.sum_congr rfl; intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrm⟩
    have hN : 2 * r + 2 * (m - r) = 2 * m := by omega
    have hcast : ssrwProb (2 * m) (fun w => ssrwFirstReturn w = 2 * r ∧ ssrwPos (2 * m) w = 0) =
        ssrwProb (2 * r + 2 * (m - r)) (fun w =>
          (ssrwPos (2 * r) (ssrwSplitEquiv (2 * r) (2 * (m - r)) w).1 = 0 ∧
            ∀ t, 1 ≤ t → t < 2 * r → ssrwPos t (ssrwSplitEquiv (2 * r) (2 * (m - r)) w).1 ≠ 0) ∧
          ssrwPos (2 * (m - r)) (ssrwSplitEquiv (2 * r) (2 * (m - r)) w).2 = 0) := by
      rw [← ssrwProb_cast_eq_as hN]
      apply ssrwProb_congr; intro w
      rw [ssrwFirstReturn_eq_iff_as (by omega : 1 ≤ 2 * r) (by omega : 2 * r ≤ 2 * m)]
      constructor
      · rintro ⟨⟨hzr, hmin⟩, hzm⟩
        have hzr' : ssrwPos (2 * r) (ssrwSplitEquiv (2 * r) (2 * (m - r)) w).1 = 0 := by
          rw [← ssrwPos_split_left_as w le_rfl, ← ssrwPos_cast_as hN w (by omega)]; exact hzr
        refine ⟨⟨hzr', fun t ht1 ht2 => ?_⟩, ?_⟩
        · rw [← ssrwPos_split_left_as w (le_of_lt ht2), ← ssrwPos_cast_as hN w (by omega)]; exact hmin t ht1 ht2
        · rw [ssrwPos_cast_as hN w (by omega), ← hN, ssrwPos_split_right_as w le_rfl, hzr', zero_add] at hzm; exact hzm
      · rintro ⟨⟨hzr', hmin'⟩, hzm'⟩
        refine ⟨⟨?_, fun t ht1 ht2 => ?_⟩, ?_⟩
        · rw [ssrwPos_cast_as hN w (by omega), ssrwPos_split_left_as w le_rfl]; exact hzr'
        · rw [ssrwPos_cast_as hN w (by omega), ssrwPos_split_left_as w (le_of_lt ht2)]; exact hmin' t ht1 ht2
        · rw [ssrwPos_cast_as hN w (by omega), ← hN, ssrwPos_split_right_as w le_rfl, hzr', zero_add]; exact hzm'
    rw [hcast, ssrwProb_split_prod_as (2 * r) (2 * (m - r))
      (fun w₁ => ssrwPos (2 * r) w₁ = 0 ∧ ∀ t, 1 ≤ t → t < 2 * r → ssrwPos t w₁ ≠ 0)
      (fun w₂ => ssrwPos (2 * (m - r)) w₂ = 0),
      ssrwProb_return_zero]; rfl
  · intro a _ b _ hab w ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; omega

private theorem ssrwPosEdgeCount_split_as {a b : ℕ} (w : Fin (a + b) → Bool)
    (hza : ssrwPos a (ssrwSplitEquiv a b w).1 = 0) :
    ssrwPosEdgeCount w =
      ssrwPosEdgeCount (ssrwSplitEquiv a b w).1 + ssrwPosEdgeCount (ssrwSplitEquiv a b w).2 := by
  unfold ssrwPosEdgeCount
  have hpart : (Finset.range (a + b)).filter (fun i => 0 < ssrwPos i w ∨ 0 < ssrwPos (i + 1) w) =
      ((Finset.range a).filter (fun i => 0 < ssrwPos i (ssrwSplitEquiv a b w).1 ∨
          0 < ssrwPos (i + 1) (ssrwSplitEquiv a b w).1)) ∪
      ((Finset.range b).filter (fun t => 0 < ssrwPos t (ssrwSplitEquiv a b w).2 ∨
          0 < ssrwPos (t + 1) (ssrwSplitEquiv a b w).2)).image (fun t => a + t) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hi, hpos⟩
      by_cases hia : i < a
      · left; refine ⟨hia, ?_⟩
        rwa [← ssrwPos_split_left_as w (le_of_lt hia), ← ssrwPos_split_left_as w (by omega : i + 1 ≤ a)]
      · right; refine ⟨i - a, ⟨by omega, ?_⟩, by omega⟩
        have h1 : ssrwPos (a + (i - a)) w = ssrwPos (i - a) (ssrwSplitEquiv a b w).2 := by
          rw [ssrwPos_split_right_as w (by omega : i - a ≤ b), hza, zero_add]
        have h2 : ssrwPos (a + (i - a + 1)) w = ssrwPos (i - a + 1) (ssrwSplitEquiv a b w).2 := by
          rw [ssrwPos_split_right_as w (by omega : i - a + 1 ≤ b), hza, zero_add]
        rw [show a + (i - a) = i by omega] at h1
        rw [show a + (i - a + 1) = i + 1 by omega] at h2
        rwa [← h1, ← h2]
    · rintro (⟨hia, hpos⟩ | ⟨t, ⟨ht, hpos⟩, rfl⟩)
      · refine ⟨by omega, ?_⟩
        rwa [ssrwPos_split_left_as w (le_of_lt hia), ssrwPos_split_left_as w (by omega : i + 1 ≤ a)]
      · refine ⟨by omega, ?_⟩
        have h1 : ssrwPos (a + t) w = ssrwPos t (ssrwSplitEquiv a b w).2 := by
          rw [ssrwPos_split_right_as w (le_of_lt ht), hza, zero_add]
        have h2 : ssrwPos (a + t + 1) w = ssrwPos (t + 1) (ssrwSplitEquiv a b w).2 := by
          rw [show a + t + 1 = a + (t + 1) by omega, ssrwPos_split_right_as w (by omega : t + 1 ≤ b), hza, zero_add]
        rwa [h1, h2]
  rw [hpart, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  rw [Finset.disjoint_left]; intro i h1 h2
  have hi1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
  rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩; omega

private theorem ssrwPosEdgeCount_eq_zero_iff_as {N : ℕ} (w : Fin N → Bool) :
    ssrwPosEdgeCount w = 0 ↔ ∀ k ≤ N, ssrwPos k w ≤ 0 := by
  unfold ssrwPosEdgeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h k hk
    cases k with
    | zero => simp [ssrwPos_zero]
    | succ k =>
        have h' := h (Finset.mem_range.mpr (by omega : k < N))
        push Not at h'; exact h'.2
  · intro h i hi; have := Finset.mem_range.mp hi
    push Not; exact ⟨h i (by omega), h (i + 1) (by omega)⟩

private theorem ssrwPosEdgeCount_eq_full_iff_as {N : ℕ} (w : Fin N → Bool) :
    ssrwPosEdgeCount w = N ↔ ∀ k ≤ N, 0 ≤ ssrwPos k w := by
  unfold ssrwPosEdgeCount
  have hle : ((Finset.range N).filter (fun i => 0 < ssrwPos i w ∨ 0 < ssrwPos (i + 1) w)).card ≤ (Finset.range N).card :=
    Finset.card_filter_le _ _
  constructor
  · intro h k hk
    have heq : (Finset.range N).filter (fun i => 0 < ssrwPos i w ∨ 0 < ssrwPos (i + 1) w) = Finset.range N :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h, Finset.card_range])
    have hall : ∀ i < N, 0 < ssrwPos i w ∨ 0 < ssrwPos (i + 1) w := fun i hi => by
      have hm : i ∈ (Finset.range N).filter (fun i => 0 < ssrwPos i w ∨ 0 < ssrwPos (i + 1) w) := by
        rw [heq]; exact Finset.mem_range.mpr hi
      exact (Finset.mem_filter.mp hm).2
    induction k with
    | zero => simp [ssrwPos_zero]
    | succ k ih =>
        have hp := ih (by omega)
        have hstep := hall k (by omega)
        rw [ssrwPos_succ (by omega : k < N)] at hstep ⊢
        unfold ssrwStep at hstep ⊢
        cases hb : w ⟨k, by omega⟩ <;> simp [hb] at hstep ⊢ <;> omega
  · intro h
    have heq : (Finset.range N).filter (fun i => 0 < ssrwPos i w ∨ 0 < ssrwPos (i + 1) w) = Finset.range N := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
      intro hi
      have h1 := h i (by omega); have h2 := h (i + 1) (by omega)
      rw [ssrwPos_succ hi] at h2 ⊢; unfold ssrwStep at h2 ⊢
      cases hb : w ⟨i, hi⟩ <;> simp [hb] at h2 ⊢ <;> omega
    rw [heq, Finset.card_range]

private theorem ssrwPosEdgeCount_cast_as {N₁ N₂ : ℕ} (hN : N₁ = N₂) (w : Fin N₁ → Bool) :
    ssrwPosEdgeCount (fun i : Fin N₂ => w ⟨i.val, by omega⟩) = ssrwPosEdgeCount w := by
  subst hN; rfl

private theorem ssrwPosEdgeCount_even_as {K : ℕ} (w : Fin (2 * K) → Bool) :
    ∃ j ≤ K, ssrwPosEdgeCount w = 2 * j := by
  induction K using Nat.strong_induction_on with
  | ind K ih =>
      by_cases hret : ∃ k, 1 ≤ k ∧ k ≤ 2 * K ∧ ssrwPos k w = 0
      · have hs := ssrwFirstReturn_spec_as hret
        have hp := ssrwPos_parity_as (ssrwFirstReturn w) hs.2.1 w
        rw [hs.2.2.1] at hp
        set r : ℕ := ssrwFirstReturn w / 2
        have hr1 : 1 ≤ r := by omega
        have hrK : r ≤ K := by omega
        have h2r : 2 * r = ssrwFirstReturn w := by omega
        have hN : 2 * r + 2 * (K - r) = 2 * K := by omega
        let w' : Fin (2 * r + 2 * (K - r)) → Bool := fun i => w ⟨i.val, by omega⟩
        have hcnt_eq : ssrwPosEdgeCount w = ssrwPosEdgeCount w' := (ssrwPosEdgeCount_cast_as hN.symm w).symm
        have hz1 : ssrwPos (2 * r) (ssrwSplitEquiv (2 * r) (2 * (K - r)) w').1 = 0 := by
          rw [← ssrwPos_split_left_as w' le_rfl, ssrwPos_cast_as hN.symm w (by omega), h2r]; exact hs.2.2.1
        rw [hcnt_eq, ssrwPosEdgeCount_split_as w' hz1]
        rcases ih (K - r) (by omega) (ssrwSplitEquiv (2 * r) (2 * (K - r)) w').2 with ⟨j₂, hj₂K, hj₂⟩
        have hne : ∀ t, 1 ≤ t → t ≤ 2 * r - 1 → ssrwPos t (ssrwSplitEquiv (2 * r) (2 * (K - r)) w').1 ≠ 0 := by
          intro t ht1 ht2
          rw [← ssrwPos_split_left_as w' (by omega), ssrwPos_cast_as hN.symm w (by omega)]
          exact hs.2.2.2 t ht1 (by omega)
        rcases ssrwPos_no_zero_sign_as (by omega : 2 * r - 1 ≤ 2 * r) _ hne with hpos | hneg
        · have hfull : ssrwPosEdgeCount (ssrwSplitEquiv (2 * r) (2 * (K - r)) w').1 = 2 * r := by
            rw [ssrwPosEdgeCount_eq_full_iff_as]; intro k hk
            rcases Nat.eq_zero_or_pos k with rfl | hk1
            · simp [ssrwPos_zero]
            · rcases eq_or_lt_of_le hk with rfl | hlt
              · rw [hz1]
              · exact le_of_lt (hpos k hk1 (by omega))
          exact ⟨r + j₂, by omega, by omega⟩
        · have h0 : ssrwPosEdgeCount (ssrwSplitEquiv (2 * r) (2 * (K - r)) w').1 = 0 := by
            rw [ssrwPosEdgeCount_eq_zero_iff_as]; intro k hk
            rcases Nat.eq_zero_or_pos k with rfl | hk1
            · simp [ssrwPos_zero]
            · rcases eq_or_lt_of_le hk with rfl | hlt
              · rw [hz1]
              · exact le_of_lt (hneg k hk1 (by omega))
          exact ⟨j₂, by omega, by omega⟩
      · push Not at hret
        rcases ssrwPos_no_zero_sign_as le_rfl w hret with hpos | hneg
        · refine ⟨K, le_rfl, ?_⟩
          rw [ssrwPosEdgeCount_eq_full_iff_as]; intro k hk
          rcases Nat.eq_zero_or_pos k with rfl | hk1
          · simp [ssrwPos_zero]
          · exact le_of_lt (hpos k hk1 hk)
        · refine ⟨0, Nat.zero_le _, ?_⟩
          rw [ssrwPosEdgeCount_eq_zero_iff_as]; intro k hk
          rcases Nat.eq_zero_or_pos k with rfl | hk1
          · simp [ssrwPos_zero]
          · exact le_of_lt (hneg k hk1 hk)

/-- **Feller's Exact Discrete First Arcsine Law** (point mass):
`ℙ_{2K}(ssrwPosEdgeCount w = 2j) = u_{2j} * u_{2(K - j)}` for all `j ≤ K`! -/
theorem ssrw_first_arcsine_point (K j : ℕ) (hj : j ≤ K) :
    ssrwProb (2 * K) (fun w => ssrwPosEdgeCount w = 2 * j) =
      centralBinomProb j * centralBinomProb (K - j) := by
  induction K using Nat.strong_induction_on generalizing j with
  | ind K ih =>
      by_cases hj0 : j = 0
      · subst hj0
        have hcongr : ssrwProb (2 * K) (fun w => ssrwPosEdgeCount w = 0) =
            ssrwProb (2 * K) (fun w => ∀ k ≤ 2 * K, ssrwPos k w ≤ 0) :=
          ssrwProb_congr _ fun w => ssrwPosEdgeCount_eq_zero_iff_as w
        rw [Nat.mul_zero, hcongr, ssrwProb_stay_nonpos_even, Nat.sub_zero]
        unfold centralBinomProb; simp
      · by_cases hjK : j = K
        · subst hjK
          have hcongr : ssrwProb (2 * j) (fun w => ssrwPosEdgeCount w = 2 * j) =
              ssrwProb (2 * j) (fun w => ∀ k ≤ 2 * j, 0 ≤ ssrwPos k w) :=
            ssrwProb_congr _ fun w => ssrwPosEdgeCount_eq_full_iff_as w
          rw [hcongr, ← ssrwProb_neg]
          have hneg : ssrwProb (2 * j) (fun w => ∀ k ≤ 2 * j, 0 ≤ ssrwPos k (fun i => !w i)) =
              ssrwProb (2 * j) (fun w => ∀ k ≤ 2 * j, ssrwPos k w ≤ 0) :=
            ssrwProb_congr _ fun w => forall₂_congr fun k _ => by rw [ssrwPos_neg]; omega
          rw [hneg, ssrwProb_stay_nonpos_even, Nat.sub_self]
          unfold centralBinomProb; simp
        · have hj1 : 1 ≤ j := by omega
          have hKj1 : 1 ≤ K - j := by omega
          have hpref_sign_full : ∀ (r : ℕ) (hr1 : 1 ≤ r) (w₁ : Fin (2 * r) → Bool),
              ssrwPos (2 * r) w₁ = 0 → (∀ t, 1 ≤ t → t < 2 * r → ssrwPos t w₁ ≠ 0) →
              w₁ ⟨0, by omega⟩ = true → ssrwPosEdgeCount w₁ = 2 * r := by
            intro r hr1 w₁ h1 h2 h3
            have hne : ∀ t, 1 ≤ t → t ≤ 2 * r - 1 → ssrwPos t w₁ ≠ 0 := fun t ht1 ht2 => h2 t ht1 (by omega)
            rcases ssrwPos_no_zero_sign_as (by omega : 2 * r - 1 ≤ 2 * r) w₁ hne with hpos | hneg
            · rw [ssrwPosEdgeCount_eq_full_iff_as]; intro k hk
              rcases Nat.eq_zero_or_pos k with rfl | hk1
              · simp [ssrwPos_zero]
              · rcases eq_or_lt_of_le hk with rfl | hlt
                · rw [h1]
                · exact le_of_lt (hpos k hk1 (by omega))
            · exfalso
              have h1pos : 0 < ssrwPos 1 w₁ := by
                rw [ssrwPos_succ (by omega : 0 < 2 * r), ssrwPos_zero, zero_add, h3]; decide
              have := hneg 1 le_rfl (by omega); omega
          have hpref_sign_zero : ∀ (r : ℕ) (hr1 : 1 ≤ r) (w₁ : Fin (2 * r) → Bool),
              ssrwPos (2 * r) w₁ = 0 → (∀ t, 1 ≤ t → t < 2 * r → ssrwPos t w₁ ≠ 0) →
              w₁ ⟨0, by omega⟩ = false → ssrwPosEdgeCount w₁ = 0 := by
            intro r hr1 w₁ h1 h2 h3
            have hne : ∀ t, 1 ≤ t → t ≤ 2 * r - 1 → ssrwPos t w₁ ≠ 0 := fun t ht1 ht2 => h2 t ht1 (by omega)
            rcases ssrwPos_no_zero_sign_as (by omega : 2 * r - 1 ≤ 2 * r) w₁ hne with hpos | hneg
            · exfalso
              have h1neg : ssrwPos 1 w₁ < 0 := by
                rw [ssrwPos_succ (by omega : 0 < 2 * r), ssrwPos_zero, zero_add, h3]; decide
              have := hpos 1 le_rfl (by omega); omega
            · rw [ssrwPosEdgeCount_eq_zero_iff_as]; intro k hk
              rcases Nat.eq_zero_or_pos k with rfl | hk1
              · simp [ssrwPos_zero]
              · rcases eq_or_lt_of_le hk with rfl | hlt
                · rw [h1]
                · exact le_of_lt (hneg k hk1 (by omega))
          have hpart : ssrwProb (2 * K) (fun w => ssrwPosEdgeCount w = 2 * j) =
              ssrwProb (2 * K) (fun w =>
                (∃ r ∈ Finset.Icc 1 j, ssrwFirstReturn w = 2 * r ∧ w ⟨0, by omega⟩ = true ∧ ssrwPosEdgeCount w = 2 * j) ∨
                (∃ r ∈ Finset.Icc 1 (K - j), ssrwFirstReturn w = 2 * r ∧ w ⟨0, by omega⟩ = false ∧ ssrwPosEdgeCount w = 2 * j)) := by
            apply ssrwProb_congr; intro w; constructor
            · intro hcnt
              have hret : ∃ k, 1 ≤ k ∧ k ≤ 2 * K ∧ ssrwPos k w = 0 := by
                by_contra hno; push Not at hno
                rcases ssrwPos_no_zero_sign_as le_rfl w hno with hpos | hneg
                · have := (ssrwPosEdgeCount_eq_full_iff_as w).mpr (fun k hk => by
                    rcases Nat.eq_zero_or_pos k with rfl | hk1
                    · simp [ssrwPos_zero]
                    · exact le_of_lt (hpos k hk1 hk))
                  omega
                · have := (ssrwPosEdgeCount_eq_zero_iff_as w).mpr (fun k hk => by
                    rcases Nat.eq_zero_or_pos k with rfl | hk1
                    · simp [ssrwPos_zero]
                    · exact le_of_lt (hneg k hk1 hk))
                  omega
              have hs := ssrwFirstReturn_spec_as hret
              have hp := ssrwPos_parity_as (ssrwFirstReturn w) hs.2.1 w
              rw [hs.2.2.1] at hp
              set r : ℕ := ssrwFirstReturn w / 2
              have hr1 : 1 ≤ r := by omega
              have hrK : r ≤ K := by omega
              have h2r : 2 * r = ssrwFirstReturn w := by omega
              have hN : 2 * r + 2 * (K - r) = 2 * K := by omega
              let w' : Fin (2 * r + 2 * (K - r)) → Bool := fun i => w ⟨i.val, by omega⟩
              have hcnt_eq : ssrwPosEdgeCount w = ssrwPosEdgeCount w' := (ssrwPosEdgeCount_cast_as hN.symm w).symm
              have hz1 : ssrwPos (2 * r) (ssrwSplitEquiv (2 * r) (2 * (K - r)) w').1 = 0 := by
                rw [← ssrwPos_split_left_as w' le_rfl, ssrwPos_cast_as hN.symm w (by omega), h2r]; exact hs.2.2.1
              have hmin1 : ∀ t, 1 ≤ t → t < 2 * r → ssrwPos t (ssrwSplitEquiv (2 * r) (2 * (K - r)) w').1 ≠ 0 := by
                intro t ht1 ht2
                rw [← ssrwPos_split_left_as w' (le_of_lt ht2), ssrwPos_cast_as hN.symm w (by omega)]
                exact hs.2.2.2 t ht1 (by omega)
              have hsplit_cnt := ssrwPosEdgeCount_split_as w' hz1
              have hcnt_le2 : ssrwPosEdgeCount (ssrwSplitEquiv (2 * r) (2 * (K - r)) w').2 ≤ 2 * (K - r) := by
                unfold ssrwPosEdgeCount; exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
              cases hw0 : w ⟨0, by omega⟩
              · right
                have hw0' : (ssrwSplitEquiv (2 * r) (2 * (K - r)) w').1 ⟨0, by omega⟩ = false := hw0
                have hpref0 := hpref_sign_zero r hr1 _ hz1 hmin1 hw0'
                refine ⟨r, Finset.mem_Icc.mpr ⟨hr1, by omega⟩, h2r.symm, rfl, hcnt⟩
              · left
                have hw0' : (ssrwSplitEquiv (2 * r) (2 * (K - r)) w').1 ⟨0, by omega⟩ = true := hw0
                have hpref1 := hpref_sign_full r hr1 _ hz1 hmin1 hw0'
                refine ⟨r, Finset.mem_Icc.mpr ⟨hr1, by omega⟩, h2r.symm, rfl, hcnt⟩
            · rintro (⟨_, _, _, _, hcnt⟩ | ⟨_, _, _, _, hcnt⟩) <;> exact hcnt
          rw [hpart, ssrwProb_disjoint_union_as, ssrwProb_finset_biUnion_as, ssrwProb_finset_biUnion_as]
          · have hhalf_pos : ∀ (r : ℕ) (hr1 : 1 ≤ r),
                ssrwProb (2 * r) (fun w => ssrwPos (2 * r) w = 0 ∧ (∀ t, 1 ≤ t → t < 2 * r → ssrwPos t w ≠ 0) ∧
                  w ⟨0, by omega⟩ = true) = firstReturnProb_as r / 2 := by
              intro r hr1
              have hsplit : firstReturnProb_as r =
                  ssrwProb (2 * r) (fun w => ssrwPos (2 * r) w = 0 ∧ (∀ t, 1 ≤ t → t < 2 * r → ssrwPos t w ≠ 0) ∧ w ⟨0, by omega⟩ = true) +
                  ssrwProb (2 * r) (fun w => ssrwPos (2 * r) w = 0 ∧ (∀ t, 1 ≤ t → t < 2 * r → ssrwPos t w ≠ 0) ∧ w ⟨0, by omega⟩ = false) := by
                rw [← ssrwProb_disjoint_union_as (2 * r)
                  (fun w => ssrwPos (2 * r) w = 0 ∧ (∀ t, 1 ≤ t → t < 2 * r → ssrwPos t w ≠ 0) ∧ w ⟨0, by omega⟩ = true)
                  (fun w => ssrwPos (2 * r) w = 0 ∧ (∀ t, 1 ≤ t → t < 2 * r → ssrwPos t w ≠ 0) ∧ w ⟨0, by omega⟩ = false)
                  (fun w h => by rw [h.1.2.2] at h; cases h.2.2.2)]
                unfold firstReturnProb_as; apply ssrwProb_congr; intro w
                cases w ⟨0, by omega⟩ <;> simp
              have hsym : ssrwProb (2 * r) (fun w => ssrwPos (2 * r) w = 0 ∧ (∀ t, 1 ≤ t → t < 2 * r → ssrwPos t w ≠ 0) ∧ w ⟨0, by omega⟩ = false) =
                  ssrwProb (2 * r) (fun w => ssrwPos (2 * r) w = 0 ∧ (∀ t, 1 ≤ t → t < 2 * r → ssrwPos t w ≠ 0) ∧ w ⟨0, by omega⟩ = true) := by
                rw [← ssrwProb_neg]; apply ssrwProb_congr; intro w
                simp only [ssrwPos_neg, neg_eq_zero]
                cases w ⟨0, by omega⟩ <;> simp
              linarith only [hsplit, hsym]
            have hhalf_neg : ∀ (r : ℕ) (hr1 : 1 ≤ r),
                ssrwProb (2 * r) (fun w => ssrwPos (2 * r) w = 0 ∧ (∀ t, 1 ≤ t → t < 2 * r → ssrwPos t w ≠ 0) ∧
                  w ⟨0, by omega⟩ = false) = firstReturnProb_as r / 2 := by
              intro r hr1
              rw [← hhalf_pos r hr1, ← ssrwProb_neg]; apply ssrwProb_congr; intro w
              simp only [ssrwPos_neg, neg_eq_zero]
              cases w ⟨0, by omega⟩ <;> simp
            have hsum1 : ∑ r ∈ Finset.Icc 1 j,
                  ssrwProb (2 * K) (fun w => ssrwFirstReturn w = 2 * r ∧ w ⟨0, by omega⟩ = true ∧ ssrwPosEdgeCount w = 2 * j) =
                (centralBinomProb j * centralBinomProb (K - j)) / 2 := by
              have hterm : ∀ r ∈ Finset.Icc 1 j,
                  ssrwProb (2 * K) (fun w => ssrwFirstReturn w = 2 * r ∧ w ⟨0, by omega⟩ = true ∧ ssrwPosEdgeCount w = 2 * j) =
                    (firstReturnProb_as r / 2) * (centralBinomProb (j - r) * centralBinomProb (K - j)) := by
                intro r hr; rcases Finset.mem_Icc.mp hr with ⟨hr1, hrj⟩
                have hN : 2 * r + 2 * (K - r) = 2 * K := by omega
                have hcast : ssrwProb (2 * K) (fun w => ssrwFirstReturn w = 2 * r ∧ w ⟨0, by omega⟩ = true ∧ ssrwPosEdgeCount w = 2 * j) =
                    ssrwProb (2 * r + 2 * (K - r)) (fun w =>
                      (ssrwPos (2 * r) (ssrwSplitEquiv (2 * r) (2 * (K - r)) w).1 = 0 ∧
                        (∀ t, 1 ≤ t → t < 2 * r → ssrwPos t (ssrwSplitEquiv (2 * r) (2 * (K - r)) w).1 ≠ 0) ∧
                        (ssrwSplitEquiv (2 * r) (2 * (K - r)) w).1 ⟨0, by omega⟩ = true) ∧
                      ssrwPosEdgeCount (ssrwSplitEquiv (2 * r) (2 * (K - r)) w).2 = 2 * (j - r)) := by
                  rw [← ssrwProb_cast_eq_as hN]
                  apply ssrwProb_congr; intro w
                  rw [ssrwFirstReturn_eq_iff_as (by omega : 1 ≤ 2 * r) (by omega : 2 * r ≤ 2 * K)]
                  have hcnt_eq : ssrwPosEdgeCount (fun i : Fin (2 * K) => w ⟨i.val, by omega⟩) = ssrwPosEdgeCount w :=
                    ssrwPosEdgeCount_cast_as hN w
                  constructor
                  · rintro ⟨⟨hzr, hmin⟩, hw0, hcnt⟩
                    have hzr' : ssrwPos (2 * r) (ssrwSplitEquiv (2 * r) (2 * (K - r)) w).1 = 0 := by
                      rw [← ssrwPos_split_left_as w le_rfl, ← ssrwPos_cast_as hN w (by omega)]; exact hzr
                    have hmin' : ∀ t, 1 ≤ t → t < 2 * r → ssrwPos t (ssrwSplitEquiv (2 * r) (2 * (K - r)) w).1 ≠ 0 := by
                      intro t ht1 ht2; rw [← ssrwPos_split_left_as w (le_of_lt ht2), ← ssrwPos_cast_as hN w (by omega)]; exact hmin t ht1 ht2
                    have hw0' : (ssrwSplitEquiv (2 * r) (2 * (K - r)) w).1 ⟨0, by omega⟩ = true := hw0
                    refine ⟨⟨hzr', hmin', hw0'⟩, ?_⟩
                    rw [hcnt_eq, ssrwPosEdgeCount_split_as w hzr', hpref_sign_full r hr1 _ hzr' hmin' hw0'] at hcnt; omega
                  · rintro ⟨⟨hzr', hmin', hw0'⟩, hcnt2⟩
                    refine ⟨⟨?_, fun t ht1 ht2 => ?_⟩, hw0', ?_⟩
                    · rw [ssrwPos_cast_as hN w (by omega), ssrwPos_split_left_as w le_rfl]; exact hzr'
                    · rw [ssrwPos_cast_as hN w (by omega), ssrwPos_split_left_as w (le_of_lt ht2)]; exact hmin' t ht1 ht2
                    · rw [hcnt_eq, ssrwPosEdgeCount_split_as w hzr', hpref_sign_full r hr1 _ hzr' hmin' hw0', hcnt2]; omega
                rw [hcast, ssrwProb_split_prod_as (2 * r) (2 * (K - r))
                  (fun w₁ => ssrwPos (2 * r) w₁ = 0 ∧ (∀ t, 1 ≤ t → t < 2 * r → ssrwPos t w₁ ≠ 0) ∧ w₁ ⟨0, by omega⟩ = true)
                  (fun w₂ => ssrwPosEdgeCount w₂ = 2 * (j - r)),
                  hhalf_pos r hr1, ih (K - r) (by omega) (j - r) (by omega),
                  show K - r - (j - r) = K - j by omega]
              rw [Finset.sum_congr rfl hterm]
              have hfact : ∑ r ∈ Finset.Icc 1 j, (firstReturnProb_as r / 2) * (centralBinomProb (j - r) * centralBinomProb (K - j)) =
                  (∑ r ∈ Finset.Icc 1 j, firstReturnProb_as r * centralBinomProb (j - r)) * (centralBinomProb (K - j) / 2) := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; ring
              rw [hfact, ← centralBinomProb_renewal_as hj1]; ring
            have hsum2 : ∑ r ∈ Finset.Icc 1 (K - j),
                  ssrwProb (2 * K) (fun w => ssrwFirstReturn w = 2 * r ∧ w ⟨0, by omega⟩ = false ∧ ssrwPosEdgeCount w = 2 * j) =
                (centralBinomProb j * centralBinomProb (K - j)) / 2 := by
              have hterm : ∀ r ∈ Finset.Icc 1 (K - j),
                  ssrwProb (2 * K) (fun w => ssrwFirstReturn w = 2 * r ∧ w ⟨0, by omega⟩ = false ∧ ssrwPosEdgeCount w = 2 * j) =
                    (firstReturnProb_as r / 2) * (centralBinomProb j * centralBinomProb (K - j - r)) := by
                intro r hr; rcases Finset.mem_Icc.mp hr with ⟨hr1, hrKj⟩
                have hN : 2 * r + 2 * (K - r) = 2 * K := by omega
                have hcast : ssrwProb (2 * K) (fun w => ssrwFirstReturn w = 2 * r ∧ w ⟨0, by omega⟩ = false ∧ ssrwPosEdgeCount w = 2 * j) =
                    ssrwProb (2 * r + 2 * (K - r)) (fun w =>
                      (ssrwPos (2 * r) (ssrwSplitEquiv (2 * r) (2 * (K - r)) w).1 = 0 ∧
                        (∀ t, 1 ≤ t → t < 2 * r → ssrwPos t (ssrwSplitEquiv (2 * r) (2 * (K - r)) w).1 ≠ 0) ∧
                        (ssrwSplitEquiv (2 * r) (2 * (K - r)) w).1 ⟨0, by omega⟩ = false) ∧
                      ssrwPosEdgeCount (ssrwSplitEquiv (2 * r) (2 * (K - r)) w).2 = 2 * j) := by
                  rw [← ssrwProb_cast_eq_as hN]
                  apply ssrwProb_congr; intro w
                  rw [ssrwFirstReturn_eq_iff_as (by omega : 1 ≤ 2 * r) (by omega : 2 * r ≤ 2 * K)]
                  have hcnt_eq : ssrwPosEdgeCount (fun i : Fin (2 * K) => w ⟨i.val, by omega⟩) = ssrwPosEdgeCount w :=
                    ssrwPosEdgeCount_cast_as hN w
                  constructor
                  · rintro ⟨⟨hzr, hmin⟩, hw0, hcnt⟩
                    have hzr' : ssrwPos (2 * r) (ssrwSplitEquiv (2 * r) (2 * (K - r)) w).1 = 0 := by
                      rw [← ssrwPos_split_left_as w le_rfl, ← ssrwPos_cast_as hN w (by omega)]; exact hzr
                    have hmin' : ∀ t, 1 ≤ t → t < 2 * r → ssrwPos t (ssrwSplitEquiv (2 * r) (2 * (K - r)) w).1 ≠ 0 := by
                      intro t ht1 ht2; rw [← ssrwPos_split_left_as w (le_of_lt ht2), ← ssrwPos_cast_as hN w (by omega)]; exact hmin t ht1 ht2
                    have hw0' : (ssrwSplitEquiv (2 * r) (2 * (K - r)) w).1 ⟨0, by omega⟩ = false := hw0
                    refine ⟨⟨hzr', hmin', hw0'⟩, ?_⟩
                    rw [hcnt_eq, ssrwPosEdgeCount_split_as w hzr', hpref_sign_zero r hr1 _ hzr' hmin' hw0', zero_add] at hcnt; exact hcnt
                  · rintro ⟨⟨hzr', hmin', hw0'⟩, hcnt2⟩
                    refine ⟨⟨?_, fun t ht1 ht2 => ?_⟩, hw0', ?_⟩
                    · rw [ssrwPos_cast_as hN w (by omega), ssrwPos_split_left_as w le_rfl]; exact hzr'
                    · rw [ssrwPos_cast_as hN w (by omega), ssrwPos_split_left_as w (le_of_lt ht2)]; exact hmin' t ht1 ht2
                    · rw [hcnt_eq, ssrwPosEdgeCount_split_as w hzr', hpref_sign_zero r hr1 _ hzr' hmin' hw0', zero_add]; exact hcnt2
                rw [hcast, ssrwProb_split_prod_as (2 * r) (2 * (K - r))
                  (fun w₁ => ssrwPos (2 * r) w₁ = 0 ∧ (∀ t, 1 ≤ t → t < 2 * r → ssrwPos t w₁ ≠ 0) ∧ w₁ ⟨0, by omega⟩ = false)
                  (fun w₂ => ssrwPosEdgeCount w₂ = 2 * j),
                  hhalf_neg r hr1, ih (K - r) (by omega) j (by omega),
                  show K - r - j = K - j - r by omega]
              rw [Finset.sum_congr rfl hterm]
              have hfact : ∑ r ∈ Finset.Icc 1 (K - j), (firstReturnProb_as r / 2) * (centralBinomProb j * centralBinomProb (K - j - r)) =
                  (∑ r ∈ Finset.Icc 1 (K - j), firstReturnProb_as r * centralBinomProb (K - j - r)) * (centralBinomProb j / 2) := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro r _; ring
              rw [hfact, ← centralBinomProb_renewal_as hKj1]; ring
            rw [hsum1, hsum2]; ring
          · intro a _ b _ hab w ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; omega
          · intro a _ b _ hab w ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; omega
          · intro w ⟨⟨_, _, _, h1, _⟩, ⟨_, _, _, h2, _⟩⟩; rw [h1] at h2; cases h2

/-- **Feller's Exact Discrete First Arcsine Law** (CDF):
`ℙ_{2K}(ssrwPosEdgeCount w ≤ 2m) = discreteArcsineCDF K m` for all `m ≤ K`. -/
theorem ssrw_first_arcsine_exact (K m : ℕ) (hm : m ≤ K) :
    ssrwProb (2 * K) (fun w => ssrwPosEdgeCount w ≤ 2 * m) = discreteArcsineCDF K m := by
  have hcongr : ssrwProb (2 * K) (fun w => ssrwPosEdgeCount w ≤ 2 * m) =
      ssrwProb (2 * K) (fun w => ∃ j ∈ Finset.range (m + 1), ssrwPosEdgeCount w = 2 * j) := by
    apply ssrwProb_congr; intro w; constructor
    · intro hle
      rcases ssrwPosEdgeCount_even_as w with ⟨j, _, hj⟩
      exact ⟨j, Finset.mem_range.mpr (by omega), hj⟩
    · rintro ⟨j, hj, heq⟩; have := Finset.mem_range.mp hj; omega
  rw [hcongr, ssrwProb_finset_biUnion_as]
  · unfold discreteArcsineCDF
    exact Finset.sum_congr rfl fun j hj => ssrw_first_arcsine_point K j (by have := Finset.mem_range.mp hj; omega)
  · intro a _ b _ hab w ⟨h1, h2⟩; omega

/-! #### Elementary `(2 / π) arcsin(√u)` Limit of `discreteArcsineCDF` (Pure Finite Sums & MVT) -/

private theorem centralBinomProb_nonneg_as (j : ℕ) : 0 ≤ centralBinomProb j := by
  unfold centralBinomProb; positivity

/-- Explicit two-sided bounds on `u_{2j} = C(2j, j) / 4^j` for all `j ≥ 1`, directly from `syrSumProb_peak_bounds`. -/
theorem centralBinomProb_bounds {j : ℕ} (hj : 1 ≤ j) :
    (1 - 1 / (2 * (j : ℝ))) / Real.sqrt (Real.pi * (j : ℝ)) ≤ centralBinomProb j ∧
      centralBinomProb j ≤ 1 / Real.sqrt (Real.pi * (j : ℝ)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hnat : Nat.choose (2 * j) j = 2 * Nat.choose (2 * j - 1) (j - 1) := by
    have h1 : Nat.choose (2 * j) j = Nat.choose (2 * j - 1) (j - 1) + Nat.choose (2 * j - 1) j := by
      have := Nat.choose_succ_succ (2 * j - 1) (j - 1)
      simp only [Nat.succ_eq_add_one] at this
      rwa [show 2 * j - 1 + 1 = 2 * j by omega, show j - 1 + 1 = j by omega] at this
    have hsym : Nat.choose (2 * j - 1) j = Nat.choose (2 * j - 1) (j - 1) := by
      rw [← Nat.choose_symm (show j ≤ 2 * j - 1 by omega)]; congr 1; omega
    omega
  have heq : centralBinomProb j = 2 * syrSumProb j (2 * j) := by
    unfold centralBinomProb syrSumProb
    simp only [show j ≠ 0 by omega, show ¬ (2 * j < j) by omega, ↓reduceIte]
    have hR : ((Nat.choose (2 * j) j : ℕ) : ℝ) = 2 * ((Nat.choose (2 * j - 1) (j - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hpow : (1 / 2 : ℝ) ^ (2 * j) = 1 / (4 : ℝ) ^ j := by
      rw [pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, one_div_pow]
    rw [hR, hpow]; ring
  have hrt : Real.sqrt (4 * Real.pi * (j : ℝ)) = 2 * Real.sqrt (Real.pi * (j : ℝ)) := by
    rw [show 4 * Real.pi * (j : ℝ) = 4 * (Real.pi * (j : ℝ)) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hpk := syrSumProb_peak_bounds hj
  rw [hrt] at hpk
  have hrt_pos : 0 < Real.sqrt (Real.pi * (j : ℝ)) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hj_pos)
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hpk.1 (by norm_num : (0 : ℝ) ≤ 2)
    have hrt_half : Real.sqrt (4 * Real.pi * ((j : ℝ) + 1 / 2)) = 2 * Real.sqrt (Real.pi * ((j : ℝ) + 1 / 2)) := by
      rw [show 4 * Real.pi * ((j : ℝ) + 1 / 2) = 4 * (Real.pi * ((j : ℝ) + 1 / 2)) by ring, Real.sqrt_mul (by norm_num),
        show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h2 : 2 * (1 / Real.sqrt (4 * Real.pi * ((j : ℝ) + 1 / 2))) = 1 / Real.sqrt (Real.pi * ((j : ℝ) + 1 / 2)) := by
      rw [hrt_half]; field_simp [ne_of_gt (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by positivity : (0 : ℝ) < (j : ℝ) + 1 / 2)))]
    have h3 : (1 - 1 / (2 * (j : ℝ))) / Real.sqrt (Real.pi * (j : ℝ)) ≤ 1 / Real.sqrt (Real.pi * ((j : ℝ) + 1 / 2)) := by
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      have hfac_nn : 0 ≤ 1 - 1 / (2 * (j : ℝ)) := by rw [sub_nonneg, div_le_one (by positivity)]; linarith only [hj1]
      have hrt_h_pos : 0 < Real.sqrt (Real.pi * ((j : ℝ) + 1 / 2)) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by positivity))
      rw [div_le_div_iff₀ hrt_pos hrt_h_pos, one_mul]
      have hsq : ((1 - 1 / (2 * (j : ℝ))) * Real.sqrt (Real.pi * ((j : ℝ) + 1 / 2))) ^ 2 ≤ (Real.sqrt (Real.pi * (j : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by have := Real.pi_pos; positivity), Real.sq_sqrt (by have := Real.pi_pos; positivity)]
        have hrel : (1 - 1 / (2 * (j : ℝ))) ^ 2 * ((j : ℝ) + 1 / 2) ≤ (j : ℝ) := by
          have hrew : (1 - 1 / (2 * (j : ℝ))) ^ 2 * ((j : ℝ) + 1 / 2) =
              (j : ℝ) - 1 / 2 - 1 / (4 * (j : ℝ)) + 1 / (8 * (j : ℝ) ^ 2) := by
            field_simp [ne_of_gt hj_pos]; ring
          have h8 : 1 / (8 * (j : ℝ) ^ 2) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hj1]
          have h4 : 0 ≤ 1 / (4 * (j : ℝ)) := by positivity
          linarith only [hrew, h8, h4]
        have hm := mul_le_mul_of_nonneg_left hrel (le_of_lt Real.pi_pos)
        linarith only [hm, show (1 - 1 / (2 * (j : ℝ))) ^ 2 * (Real.pi * ((j : ℝ) + 1 / 2)) =
            Real.pi * ((1 - 1 / (2 * (j : ℝ))) ^ 2 * ((j : ℝ) + 1 / 2)) by ring]
      have hrt_sq := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (mul_nonneg hfac_nn (le_of_lt hrt_h_pos)), Real.sqrt_sq (le_of_lt hrt_pos)] at hrt_sq
    rw [heq]; linarith only [h1, h2, h3]
  · have h1 := mul_le_mul_of_nonneg_left hpk.2 (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : 2 * (1 / (2 * Real.sqrt (Real.pi * (j : ℝ)))) = 1 / Real.sqrt (Real.pi * (j : ℝ)) := by
      field_simp [ne_of_gt hrt_pos]
    rw [heq]; linarith only [h1, h2]

private theorem hasDerivAt_arcsin_sqrt_as {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t => (2 / Real.pi) * Real.arcsin (Real.sqrt t))
      (1 / (Real.pi * Real.sqrt (x * (1 - x)))) x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq_lt1 : Real.sqrt x < 1 := by
    have := Real.sqrt_lt_sqrt (le_of_lt hx0) hx1; rwa [Real.sqrt_one] at this
  have h1 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (Real.sqrt x) ^ 2)) (Real.sqrt x) :=
    Real.hasDerivAt_arcsin (by linarith only [hsq_pos]) (ne_of_lt hsq_lt1)
  have h2 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt (ne_of_gt hx0)
  have h3 : HasDerivAt (fun t => (2 / Real.pi) * Real.arcsin (Real.sqrt t))
      ((2 / Real.pi) * (1 / Real.sqrt (1 - (Real.sqrt x) ^ 2) * (1 / (2 * Real.sqrt x)))) x :=
    (h1.comp x h2).const_mul (2 / Real.pi)
  convert h3 using 1
  rw [Real.sq_sqrt (le_of_lt hx0), Real.sqrt_mul (le_of_lt hx0)]
  have hne1 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hne2 : Real.sqrt x ≠ 0 := ne_of_gt hsq_pos
  have hne3 : Real.sqrt (1 - x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith only [hx1]))
  field_simp [hne1, hne2, hne3]

private theorem sum_inv_sqrt_le_two_sqrt_as (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, 1 / Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hpart : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hpart, Finset.sum_insert (by simp)]
      have hstep : 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) - 2 * Real.sqrt (m : ℝ) := by
        have hpos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hsum_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) := add_pos_of_pos_of_nonneg hpos (Real.sqrt_nonneg _)
        have hdiff : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) * (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) = 1 := by
          have h1 : (Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ)) * (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) =
              (Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt (m : ℝ)) ^ 2 := by ring
          rw [h1, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg m)]; push_cast; ring
        have hle2 : Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          have := Real.sqrt_le_sqrt (show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by push_cast; linarith)
          linarith only [this]
        have hdiv : 1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤ 1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) :=
          one_div_le_one_div_of_le hsum_pos hle2
        have hrew : Real.sqrt ((m + 1 : ℕ) : ℝ) - Real.sqrt (m : ℝ) = 1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt (m : ℝ)) := by
          rw [eq_div_iff (ne_of_gt hsum_pos)]; exact hdiff
        linarith only [hdiv, hrew, show 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) = 2 * (1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ))) by ring]
      linarith only [ih, hstep]

private theorem arcsin_sqrt_mvt_cell_as {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) :
    ∃ ξ ∈ Set.Ioo a b,
      (2 / Real.pi) * Real.arcsin (Real.sqrt b) - (2 / Real.pi) * Real.arcsin (Real.sqrt a) =
        (b - a) / (Real.pi * Real.sqrt (ξ * (1 - ξ))) := by
  have hcont : ContinuousOn (fun t => (2 / Real.pi) * Real.arcsin (Real.sqrt t)) (Set.Icc a b) :=
    ((Real.continuous_arcsin.comp Real.continuous_sqrt).const_mul (2 / Real.pi)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt (fun t => (2 / Real.pi) * Real.arcsin (Real.sqrt t))
      (1 / (Real.pi * Real.sqrt (x * (1 - x)))) x := fun x hx =>
    hasDerivAt_arcsin_sqrt_as (lt_trans ha0 hx.1) (lt_trans hx.2 hb1)
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope (fun t => (2 / Real.pi) * Real.arcsin (Real.sqrt t))
    (fun x => 1 / (Real.pi * Real.sqrt (x * (1 - x)))) hab hcont hderiv
  refine ⟨ξ, hξ, ?_⟩
  have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  have hmul := (eq_div_iff hne).mp heq
  rw [div_mul_eq_mul_div, one_mul] at hmul
  exact hmul.symm

private theorem arcsin_density_lip_as {δ x y : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hx1 : δ ≤ x) (hx2 : x ≤ 1 - δ) (hy1 : δ ≤ y) (hy2 : y ≤ 1 - δ) :
    |1 / (Real.pi * Real.sqrt (x * (1 - x))) - 1 / (Real.pi * Real.sqrt (y * (1 - y)))| ≤
      |x - y| / (δ ^ 2) := by
  have hx_prod : δ / 2 ≤ x * (1 - x) := by nlinarith only [hδ, hδ4, hx1, hx2]
  have hy_prod : δ / 2 ≤ y * (1 - y) := by nlinarith only [hδ, hδ4, hy1, hy2]
  have hpx_pos : 0 < x * (1 - x) := by linarith only [hδ, hx_prod]
  have hpy_pos : 0 < y * (1 - y) := by linarith only [hδ, hy_prod]
  have hrx_pos : 0 < Real.sqrt (x * (1 - x)) := Real.sqrt_pos.mpr hpx_pos
  have hry_pos : 0 < Real.sqrt (y * (1 - y)) := Real.sqrt_pos.mpr hpy_pos
  have hpi_gt1 : 1 < Real.pi := lt_trans (by norm_num : (1 : ℝ) < 3) Real.pi_gt_three
  have hdiff : 1 / (Real.pi * Real.sqrt (x * (1 - x))) - 1 / (Real.pi * Real.sqrt (y * (1 - y))) =
      (y * (1 - y) - x * (1 - x)) /
        (Real.pi * Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y)) *
          (Real.sqrt (x * (1 - x)) + Real.sqrt (y * (1 - y)))) := by
    have hsq : Real.sqrt (y * (1 - y)) * Real.sqrt (y * (1 - y)) - Real.sqrt (x * (1 - x)) * Real.sqrt (x * (1 - x)) =
        y * (1 - y) - x * (1 - x) := by
      rw [Real.mul_self_sqrt (le_of_lt hpy_pos), Real.mul_self_sqrt (le_of_lt hpx_pos)]
    have hne1 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hne2 : Real.sqrt (x * (1 - x)) ≠ 0 := ne_of_gt hrx_pos
    have hne3 : Real.sqrt (y * (1 - y)) ≠ 0 := ne_of_gt hry_pos
    have hne4 : Real.sqrt (x * (1 - x)) + Real.sqrt (y * (1 - y)) ≠ 0 := ne_of_gt (add_pos hrx_pos hry_pos)
    rw [← hsq]; field_simp [hne1, hne2, hne3, hne4]; ring
  have hden_pos : 0 < Real.pi * Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y)) *
      (Real.sqrt (x * (1 - x)) + Real.sqrt (y * (1 - y))) :=
    mul_pos (mul_pos (mul_pos Real.pi_pos hrx_pos) hry_pos) (add_pos hrx_pos hry_pos)
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  have hnum : |y * (1 - y) - x * (1 - x)| ≤ |x - y| := by
    have hfac : y * (1 - y) - x * (1 - x) = (x - y) * (x + y - 1) := by ring
    rw [hfac, abs_mul]
    have hbd : |x + y - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hδ, hx1, hy1], by linarith only [hδ, hx2, hy2]⟩
    calc |x - y| * |x + y - 1| ≤ |x - y| * 1 := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ = |x - y| := mul_one _
  have hden : δ ^ 2 ≤ Real.pi * Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y)) *
      (Real.sqrt (x * (1 - x)) + Real.sqrt (y * (1 - y))) := by
    have hrx_ge : Real.sqrt (δ / 2) ≤ Real.sqrt (x * (1 - x)) := Real.sqrt_le_sqrt hx_prod
    have hry_ge : Real.sqrt (δ / 2) ≤ Real.sqrt (y * (1 - y)) := Real.sqrt_le_sqrt hy_prod
    have hmul1 : δ / 2 ≤ Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y)) := by
      calc δ / 2 = Real.sqrt (δ / 2) * Real.sqrt (δ / 2) := (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y)) := mul_le_mul hrx_ge hry_ge (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hrt_ge : Real.sqrt (δ / 2) ≥ δ := by
      have hsq : δ ^ 2 ≤ δ / 2 := by nlinarith only [hδ, hδ4]
      have := Real.sqrt_le_sqrt hsq; rwa [Real.sqrt_sq (le_of_lt hδ)] at this
    have hsum_ge : 2 * δ ≤ Real.sqrt (x * (1 - x)) + Real.sqrt (y * (1 - y)) := by linarith only [hrx_ge, hry_ge, hrt_ge]
    have hpi_ge : 1 ≤ Real.pi := le_of_lt hpi_gt1
    have hprod2 : δ ^ 2 ≤ (Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y))) * (Real.sqrt (x * (1 - x)) + Real.sqrt (y * (1 - y))) := by
      calc δ ^ 2 = (δ / 2) * (2 * δ) := by ring
        _ ≤ (Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y))) * (Real.sqrt (x * (1 - x)) + Real.sqrt (y * (1 - y))) :=
          mul_le_mul hmul1 hsum_ge (by positivity) (by positivity)
    have hpi_mul : 1 * ((Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y))) * (Real.sqrt (x * (1 - x)) + Real.sqrt (y * (1 - y)))) ≤
        Real.pi * ((Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y))) * (Real.sqrt (x * (1 - x)) + Real.sqrt (y * (1 - y)))) :=
      mul_le_mul_of_nonneg_right hpi_ge (by positivity)
    linarith only [hprod2, hpi_mul, show Real.pi * ((Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y))) *
        (Real.sqrt (x * (1 - x)) + Real.sqrt (y * (1 - y)))) =
      Real.pi * Real.sqrt (x * (1 - x)) * Real.sqrt (y * (1 - y)) *
        (Real.sqrt (x * (1 - x)) + Real.sqrt (y * (1 - y))) by ring]
  exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hden_pos))
    (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden)

/-- **Elementary Convergence of Feller's Discrete Arcsine CDF to `(2 / π) arcsin(√u)`**
(pure MVT telescoping on `(2 / π) arcsin(√x)` + explicit `centralBinomProb_bounds` over finite sums)! -/
theorem tendsto_discreteArcsineCDF {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Filter.Tendsto (fun R : ℕ => discreteArcsineCDF R ⌊u * (R : ℝ)⌋₊)
      Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · -- `u = 0`: `u_0 * u_{2R} = u_{2R} ≤ 1 / √(π R) → 0`!
    rw [Real.sqrt_zero, Real.arcsin_zero, mul_zero, Metric.tendsto_atTop]
    intro ε hε
    refine ⟨⌈1 / (Real.pi * ε ^ 2)⌉₊ + 2, fun R hR => ?_⟩
    have hR1 : 1 ≤ R := by omega
    rw [zero_mul, Nat.floor_zero, Real.dist_eq, sub_zero]
    have heq : discreteArcsineCDF R 0 = centralBinomProb R := by
      unfold discreteArcsineCDF centralBinomProb; simp
    rw [heq, abs_of_nonneg (centralBinomProb_nonneg_as R)]
    have hbd := (centralBinomProb_bounds hR1).2
    have hlt : 1 / Real.sqrt (Real.pi * (R : ℝ)) < ε := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hR1)))]
      have h1 : 1 / (Real.pi * ε ^ 2) < (R : ℝ) := by
        have hc := Nat.le_ceil (1 / (Real.pi * ε ^ 2))
        have hle : (⌈1 / (Real.pi * ε ^ 2)⌉₊ : ℝ) + 2 ≤ (R : ℝ) := by exact_mod_cast hR
        linarith only [hc, hle]
      have h2 : 1 < ε ^ 2 * (Real.pi * (R : ℝ)) := by
        have hm := (div_lt_iff₀ (mul_pos Real.pi_pos (sq_pos_of_pos hε))).mp h1
        linarith only [hm, show (R : ℝ) * (Real.pi * ε ^ 2) = ε ^ 2 * (Real.pi * (R : ℝ)) by ring]
      have h3 := Real.sqrt_lt_sqrt (by norm_num) h2
      rw [Real.sqrt_one, Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hε)] at h3
      exact h3
    linarith only [hbd, hlt]
  · rcases eq_or_lt_of_le hu1 with rfl | hu_lt1
    · -- `u = 1`: `discreteArcsineCDF R R = 1 = (2 / π) * (π / 2)` identically!
      have hval : (2 / Real.pi) * Real.arcsin (Real.sqrt 1) = 1 := by
        rw [Real.sqrt_one, Real.arcsin_one]; field_simp [ne_of_gt Real.pi_pos]
      rw [hval]
      refine tendsto_const_nhds.congr fun R => ?_
      rw [one_mul, Nat.floor_natCast, discreteArcsineCDF_self]
    · -- Interior `0 < u < 1`: cut tiny left tail `[0, δ R]` and compare interior `[δ R, u R]` via MVT!
      rw [Metric.tendsto_atTop]; intro ε hε
      -- Choose `δ ∈ (0, min (u / 4) ((1 - u) / 4))` so tail contribution + `(2/π) arcsin(√δ) < ε / 4`!
      set δ : ℝ := min (min (u / 4) ((1 - u) / 4)) (min (1 / 4) ((ε / 32) ^ 2))
      have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by linarith only [hu_lt1])) (lt_min (by norm_num) (by positivity))
      have hδ_u : δ ≤ u / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
      have hδ_1mu : δ ≤ (1 - u) / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
      have hδ_4 : δ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hδ_eps : Real.sqrt δ ≤ ε / 32 := by
        have h1 : δ ≤ (ε / 32) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        have h2 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at h2
      -- Continuity of `g(t) = (2/π) arcsin(√t)` near `0` and `u`:
      have hg_small : (2 / Real.pi) * Real.arcsin (Real.sqrt (2 * δ)) < ε / 4 := by
        have h2δ_lt : 2 * δ < 1 := by linarith only [hδ_4]
        obtain ⟨ξ, hξ, heq⟩ := arcsin_sqrt_mvt_cell_as (a := δ / 2) (b := 2 * δ) (by positivity) (by linarith only [hδ_pos]) h2δ_lt
        -- Even simpler: direct bound `arcsin x ≤ π / 2 * x`? Even simpler: MVT on `[0, √(2δ)]` for `arcsin`: `arcsin t ≤ 2 t` for `t ≤ 1/2`!
        have hrt2δ_le : Real.sqrt (2 * δ) ≤ 1 / √2 := by
          have := Real.sqrt_le_sqrt (show 2 * δ ≤ 1 / 2 by linarith only [hδ_4])
          rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at this
        have harcsin_le : Real.arcsin (Real.sqrt (2 * δ)) ≤ Real.sqrt 2 * Real.sqrt (2 * δ) := by
          have hpos : 0 < Real.sqrt (2 * δ) := Real.sqrt_pos.mpr (by positivity)
          obtain ⟨ζ, hζ, hslope⟩ := exists_hasDerivAt_eq_slope Real.arcsin
            (fun t => 1 / Real.sqrt (1 - t ^ 2)) hpos Real.continuous_arcsin.continuousOn
            (fun t ht => Real.hasDerivAt_arcsin (by linarith only [ht.1])
              (ne_of_lt (lt_of_lt_of_le ht.2 (le_trans hrt2δ_le (by
                rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
                have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num); rwa [Real.sqrt_one] at this)))))
          rw [Real.arcsin_zero, sub_zero, sub_zero, eq_div_iff (ne_of_gt hpos)] at hslope
          have hζ_sq : ζ ^ 2 ≤ 1 / 2 := by
            have hlt : ζ ≤ 1 / Real.sqrt 2 := le_trans (le_of_lt hζ.2) hrt2δ_le
            have h1 := pow_le_pow_left₀ (le_of_lt hζ.1) hlt 2
            rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at h1
          have hden : 1 / Real.sqrt 2 ≤ Real.sqrt (1 - ζ ^ 2) := by
            have := Real.sqrt_le_sqrt (show 1 / 2 ≤ 1 - ζ ^ 2 by linarith only [hζ_sq])
            rwa [Real.sqrt_div (by norm_num), Real.sqrt_one] at this
          have hinv : 1 / Real.sqrt (1 - ζ ^ 2) ≤ Real.sqrt 2 := by
            have h1 := one_div_le_one_div_of_le (show 0 < 1 / Real.sqrt 2 by positivity) hden
            rwa [one_div_one_div] at h1
          have hmul := mul_le_mul_of_nonneg_right hinv (le_of_lt hpos)
          linarith only [hslope, hmul]
        have hrt_eq : Real.sqrt 2 * Real.sqrt (2 * δ) = 2 * Real.sqrt δ := by
          rw [Real.sqrt_mul (by norm_num), ← mul_assoc, Real.mul_self_sqrt (by norm_num)]
        have hpi_gt2 : 2 < Real.pi := lt_trans (by norm_num : (2 : ℝ) < 3) Real.pi_gt_three
        have h1 : (2 / Real.pi) * Real.arcsin (Real.sqrt (2 * δ)) ≤ (2 / Real.pi) * (2 * Real.sqrt δ) := by
          rw [← hrt_eq]; exact mul_le_mul_of_nonneg_left harcsin_le (div_nonneg (by norm_num) (le_of_lt Real.pi_pos))
        have h2 : (2 / Real.pi) * (2 * Real.sqrt δ) ≤ 2 * Real.sqrt δ := by
          have : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr (le_of_lt hpi_gt2)
          have := mul_le_mul_of_nonneg_right this (show 0 ≤ 2 * Real.sqrt δ by positivity)
          linarith only [this]
        linarith only [h1, h2, hδ_eps, hε]
      set R₀ : ℕ := ⌈max (16 / δ) (max (32 / (δ ^ 2 * ε)) (32 / (δ * ε)))⌉₊ + 8
      refine ⟨R₀, fun R hR => ?_⟩
      have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
      have hR_ge1 : 16 / δ ≤ (R : ℝ) := by
        have h1 := Nat.le_ceil (max (16 / δ) (max (32 / (δ ^ 2 * ε)) (32 / (δ * ε))))
        have h2 : (⌈max (16 / δ) (max (32 / (δ ^ 2 * ε)) (32 / (δ * ε)))⌉₊ : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show R₀ - 8 ≤ R by omega)
        exact le_trans (le_max_left _ _) (le_trans h1 h2)
      have hR_ge2 : 32 / (δ ^ 2 * ε) ≤ (R : ℝ) := by
        have h1 := Nat.le_ceil (max (16 / δ) (max (32 / (δ ^ 2 * ε)) (32 / (δ * ε))))
        have h2 : (⌈max (16 / δ) (max (32 / (δ ^ 2 * ε)) (32 / (δ * ε)))⌉₊ : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show R₀ - 8 ≤ R by omega)
        exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans h1 h2))
      have hR_ge3 : 32 / (δ * ε) ≤ (R : ℝ) := by
        have h1 := Nat.le_ceil (max (16 / δ) (max (32 / (δ ^ 2 * ε)) (32 / (δ * ε))))
        have h2 : (⌈max (16 / δ) (max (32 / (δ ^ 2 * ε)) (32 / (δ * ε)))⌉₊ : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show R₀ - 8 ≤ R by omega)
        exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans h1 h2))
      have hδR_ge16 : 16 ≤ δ * (R : ℝ) := by
        have := (div_le_iff₀ hδ_pos).mp hR_ge1; linarith only [this, mul_comm (R : ℝ) δ]
      set a : ℕ := ⌈δ * (R : ℝ)⌉₊
      set b : ℕ := ⌊u * (R : ℝ)⌋₊
      have ha_ge1 : 1 ≤ a := by
        have : (1 : ℝ) < (a : ℝ) := lt_of_lt_of_le (by linarith only [hδR_ge16]) (Nat.le_ceil _)
        exact_mod_cast le_of_lt this
      have ha_le_b : a + 2 ≤ b := by
        have ha_lt : (a : ℝ) < δ * (R : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hb_gt : u * (R : ℝ) - 1 < (b : ℝ) := by have := Nat.lt_floor_add_one (u * (R : ℝ)); dsimp only [b]; linarith only [this]
        have hu_sub : 3 * δ * (R : ℝ) ≤ (u - δ) * (R : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hδ_u]) (le_of_lt hR_pos)
        have hR' : ((a + 2 : ℕ) : ℝ) < (b : ℝ) + 1 := by
          push_cast; linarith only [ha_lt, hb_gt, hu_sub, hδR_ge16, sub_mul u δ (R : ℝ)]
        have hnat : a + 2 < b + 1 := by exact_mod_cast hR'
        omega
      have hb_lt_R : b + 2 ≤ R - a := by
        have ha_lt : (a : ℝ) < δ * (R : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have hb_le : (b : ℝ) ≤ u * (R : ℝ) := Nat.floor_le (by positivity)
        have h1mu : 4 * δ * (R : ℝ) ≤ (1 - u) * (R : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hδ_1mu]) (le_of_lt hR_pos)
        have hR' : ((b + a + 2 : ℕ) : ℝ) < (R : ℝ) := by
          push_cast; linarith only [ha_lt, hb_le, h1mu, hδR_ge16, sub_mul (1 : ℝ) u (R : ℝ)]
        have hnat : b + a + 2 < R := by exact_mod_cast hR'
        omega
      -- Split `discreteArcsineCDF R b = tail [0, a-1] + bulk [a, b]`!
      have hsplit_sum : discreteArcsineCDF R b =
          (∑ j ∈ Finset.range a, centralBinomProb j * centralBinomProb (R - j)) +
          (∑ j ∈ Finset.Icc a b, centralBinomProb j * centralBinomProb (R - j)) := by
        unfold discreteArcsineCDF
        have hpart : Finset.range (b + 1) = Finset.range a ∪ Finset.Icc a b := by
          ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
        have hd : Disjoint (Finset.range a) (Finset.Icc a b) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega
        rw [hpart, Finset.sum_union hd]
      -- Bound 1: Left tail `[0, a-1]` is `≤ 4 √δ ≤ ε / 8`!
      have htail_le : ∑ j ∈ Finset.range a, centralBinomProb j * centralBinomProb (R - j) < ε / 4 := by
        have hpi_gt3 : 3 < Real.pi := Real.pi_gt_three
        have hterm0 : centralBinomProb 0 * centralBinomProb R ≤ 1 / Real.sqrt (Real.pi * (R : ℝ)) := by
          have : centralBinomProb 0 = 1 := by unfold centralBinomProb; simp
          rw [this, one_mul]; exact (centralBinomProb_bounds (by omega : 1 ≤ R)).2
        have hsplit0 : ∑ j ∈ Finset.range a, centralBinomProb j * centralBinomProb (R - j) =
            centralBinomProb 0 * centralBinomProb R +
              ∑ j ∈ Finset.Icc 1 (a - 1), centralBinomProb j * centralBinomProb (R - j) := by
          have hp : Finset.range a = insert 0 (Finset.Icc 1 (a - 1)) := by
            ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hp, Finset.sum_insert (by simp), Nat.sub_zero]
        have htail_mid : ∑ j ∈ Finset.Icc 1 (a - 1), centralBinomProb j * centralBinomProb (R - j) ≤
            (1 / (Real.pi * Real.sqrt ((R : ℝ) / 2))) * (2 * Real.sqrt (a : ℝ)) := by
          have hle1 : ∑ j ∈ Finset.Icc 1 (a - 1), centralBinomProb j * centralBinomProb (R - j) ≤
              ∑ j ∈ Finset.Icc 1 (a - 1), (1 / (Real.pi * Real.sqrt ((R : ℝ) / 2))) * (1 / Real.sqrt (j : ℝ)) := by
            apply Finset.sum_le_sum; intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hja⟩
            have hRj_ge : (R : ℝ) / 2 ≤ ((R - j : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega : j ≤ R)]
              have ha_lt : (a : ℝ) < δ * (R : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
              have hj_le : (j : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr (by omega)
              have hδR : δ * (R : ℝ) ≤ (R : ℝ) / 4 := by
                have := mul_le_mul_of_nonneg_right hδ_4 (le_of_lt hR_pos); linarith only [this]
              have h1R : (1 : ℝ) ≤ (R : ℝ) / 4 := by linarith only [hδR_ge16, hδR]
              linarith only [ha_lt, hj_le, hδR, h1R]
            have hb1 := (centralBinomProb_bounds hj1).2
            have hb2 := (centralBinomProb_bounds (by omega : 1 ≤ R - j)).2
            have hrt_le : Real.sqrt (Real.pi * ((R : ℝ) / 2)) ≤ Real.sqrt (Real.pi * ((R - j : ℕ) : ℝ)) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hRj_ge (le_of_lt Real.pi_pos))
            have hb2' : centralBinomProb (R - j) ≤ 1 / Real.sqrt (Real.pi * ((R : ℝ) / 2)) :=
              le_trans hb2 (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)) hrt_le)
            have hprod := mul_le_mul hb1 hb2' (centralBinomProb_nonneg_as _) (by positivity)
            refine le_trans hprod (le_of_eq ?_)
            rw [Real.sqrt_mul (le_of_lt Real.pi_pos), Real.sqrt_mul (le_of_lt Real.pi_pos),
              div_mul_div_comm, one_mul, div_mul_div_comm, one_mul]
            congr 1
            have hpi := Real.mul_self_sqrt (le_of_lt Real.pi_pos)
            calc Real.sqrt Real.pi * Real.sqrt (j : ℝ) * (Real.sqrt Real.pi * Real.sqrt ((R : ℝ) / 2))
                = (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt ((R : ℝ) / 2) * Real.sqrt (j : ℝ) := by ring
              _ = Real.pi * Real.sqrt ((R : ℝ) / 2) * Real.sqrt (j : ℝ) := by rw [hpi]
          rw [← Finset.mul_sum] at hle1
          have hsum := sum_inv_sqrt_le_two_sqrt_as (a - 1)
          have hrt_a : Real.sqrt ((a - 1 : ℕ) : ℝ) ≤ Real.sqrt (a : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
          exact le_trans hle1 (mul_le_mul_of_nonneg_left (by linarith only [hsum, hrt_a]) (by positivity))
        have ha_le_2δR : (a : ℝ) ≤ 2 * δ * (R : ℝ) := by
          have ha_lt : (a : ℝ) < δ * (R : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          linarith only [ha_lt, hδR_ge16]
        have hmid_bd : (1 / (Real.pi * Real.sqrt ((R : ℝ) / 2))) * (2 * Real.sqrt (a : ℝ)) ≤ 4 * Real.sqrt δ / Real.pi := by
          have h1 : Real.sqrt (a : ℝ) ≤ Real.sqrt (2 * δ * (R : ℝ)) := Real.sqrt_le_sqrt ha_le_2δR
          have h2 : Real.sqrt (2 * δ * (R : ℝ)) / Real.sqrt ((R : ℝ) / 2) = 2 * Real.sqrt δ := by
            rw [show 2 * δ * (R : ℝ) = (4 * δ) * ((R : ℝ) / 2) by ring, Real.sqrt_mul (by positivity),
              mul_div_cancel_right₀ _ (ne_of_gt (Real.sqrt_pos.mpr (by positivity))),
              Real.sqrt_mul (by norm_num), show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2))
            (show 0 ≤ 1 / (Real.pi * Real.sqrt ((R : ℝ) / 2)) by positivity)
          refine le_trans h3 (le_of_eq ?_)
          have hne1 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
          have hne2 : Real.sqrt ((R : ℝ) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
          calc (1 / (Real.pi * Real.sqrt ((R : ℝ) / 2))) * (2 * Real.sqrt (2 * δ * (R : ℝ)))
              = (2 / Real.pi) * (Real.sqrt (2 * δ * (R : ℝ)) / Real.sqrt ((R : ℝ) / 2)) := by field_simp [hne1, hne2]
            _ = (2 / Real.pi) * (2 * Real.sqrt δ) := by rw [h2]
            _ = 4 * Real.sqrt δ / Real.pi := by ring
        have h4div : 4 * Real.sqrt δ / Real.pi ≤ 2 * Real.sqrt δ := by
          rw [div_le_iff₀ Real.pi_pos]; nlinarith only [hpi_gt3, Real.sqrt_nonneg δ]
        have h0_lt : 1 / Real.sqrt (Real.pi * (R : ℝ)) < ε / 8 := by
          have h1 : (8 / ε) ^ 2 < Real.pi * (R : ℝ) := by
            have hR_gt : 32 / (δ * ε) ≤ (R : ℝ) := hR_ge3
            have hδ_le_eps : δ ≤ ε / 32 := by
              have hsq : δ ≤ (ε / 32) ^ 2 := le_trans (min_le_right _ _) (min_le_right _ _)
              have hrt := Real.sqrt_le_sqrt hsq
              rw [Real.sqrt_sq (by positivity)] at hrt
              have hle1 : δ ≤ Real.sqrt δ := by
                have h2 : δ ^ 2 ≤ δ := by nlinarith only [hδ_pos, hδ_4]
                have := Real.sqrt_le_sqrt h2; rwa [Real.sqrt_sq (le_of_lt hδ_pos)] at this
              linarith only [hle1, hrt]
            have hinv : 32 / ((ε / 32) * ε) ≤ 32 / (δ * ε) :=
              div_le_div_of_nonneg_left (by norm_num) (mul_pos hδ_pos hε) (mul_le_mul_of_nonneg_right hδ_le_eps (le_of_lt hε))
            have hR_big : 1024 / ε ^ 2 ≤ (R : ℝ) := by
              refine le_trans ?_ (le_trans hinv hR_gt)
              have : 32 / ((ε / 32) * ε) = 1024 / ε ^ 2 := by field_simp [ne_of_gt hε]; ring
              linarith only [this]
            have hpiR : 3 * (1024 / ε ^ 2) < Real.pi * (R : ℝ) := by
              have h1' : 3 * (1024 / ε ^ 2) < Real.pi * (1024 / ε ^ 2) := mul_lt_mul_of_pos_right hpi_gt3 (by positivity)
              have h2' : Real.pi * (1024 / ε ^ 2) ≤ Real.pi * (R : ℝ) := mul_le_mul_of_nonneg_left hR_big (le_of_lt Real.pi_pos)
              linarith only [h1', h2']
            have hsq_eq : (8 / ε) ^ 2 = 64 / ε ^ 2 := by ring
            have hpos_inv : 0 < 1 / ε ^ 2 := by positivity
            linarith only [hpiR, hsq_eq, hpos_inv, show 3 * (1024 / ε ^ 2) = 3072 * (1 / ε ^ 2) by ring,
              show 64 / ε ^ 2 = 64 * (1 / ε ^ 2) by ring]
          have h2 := Real.sqrt_lt_sqrt (by positivity) h1
          rw [Real.sqrt_sq (by positivity), div_lt_iff₀ hε] at h2
          rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hR_pos)) (by norm_num)]
          have hrew : ε * Real.sqrt (Real.pi * (R : ℝ)) = Real.sqrt (Real.pi * (R : ℝ)) * ε := mul_comm _ _
          linarith only [h2, hrew]
        linarith only [hsplit0, hterm0, htail_mid, hmid_bd, h4div, h0_lt, hδ_eps, hε]
      -- Bound 2: Interior `[a, b]` compared to telescoping `g((b + 1) / R) - g(a / R)`!
      set g : ℝ → ℝ := fun t => (2 / Real.pi) * Real.arcsin (Real.sqrt t)
      have hbulk : |(∑ j ∈ Finset.Icc a b, centralBinomProb j * centralBinomProb (R - j)) -
          (g (((b + 1 : ℕ) : ℝ) / (R : ℝ)) - g ((a : ℝ) / (R : ℝ)))| < ε / 4 := by
        have htele : g (((b + 1 : ℕ) : ℝ) / (R : ℝ)) - g ((a : ℝ) / (R : ℝ)) =
            ∑ j ∈ Finset.Icc a b, (g (((j + 1 : ℕ) : ℝ) / (R : ℝ)) - g ((j : ℝ) / (R : ℝ))) := by
          have hind : ∀ k : ℕ, ∑ j ∈ Finset.Icc a (a + k), (g (((j + 1 : ℕ) : ℝ) / (R : ℝ)) - g ((j : ℝ) / (R : ℝ))) =
              g (((a + k + 1 : ℕ) : ℝ) / (R : ℝ)) - g ((a : ℝ) / (R : ℝ)) := by
            intro k; induction k with
            | zero => simp
            | succ k ihk =>
                have hadd : a + (k + 1) = a + k + 1 := by omega
                have hp : Finset.Icc a (a + k + 1) = insert (a + k + 1) (Finset.Icc a (a + k)) := by
                  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hadd, hp, Finset.sum_insert (by simp), ihk, sub_add_sub_cancel]
          have := hind (b - a); rw [Nat.add_sub_cancel' (by omega : a ≤ b)] at this; exact this.symm
        rw [htele, ← Finset.sum_sub_distrib]
        have hterm_bd : ∀ j ∈ Finset.Icc a b,
            |centralBinomProb j * centralBinomProb (R - j) -
              (g (((j + 1 : ℕ) : ℝ) / (R : ℝ)) - g ((j : ℝ) / (R : ℝ)))| ≤
              2 / (δ ^ 2 * (R : ℝ) ^ 2) := by
          intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hja, hjb⟩
          have hj_pos : 1 ≤ j := by omega
          have hRj_pos : 1 ≤ R - j := by omega
          have hx_ge : δ ≤ (j : ℝ) / (R : ℝ) := by
            rw [le_div_iff₀ hR_pos]; exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hja)
          have hx1_le : ((j + 1 : ℕ) : ℝ) / (R : ℝ) ≤ 1 - δ := by
            rw [div_le_iff₀ hR_pos]
            have h1 : (j + 1 : ℕ) + a ≤ R := by omega
            have h2 : ((j + 1 : ℕ) : ℝ) + (a : ℝ) ≤ (R : ℝ) := by exact_mod_cast h1
            have h3 : δ * (R : ℝ) ≤ (a : ℝ) := Nat.le_ceil _
            linarith only [h2, h3, sub_mul (1 : ℝ) δ (R : ℝ)]
          have hx_lt_x1 : (j : ℝ) / (R : ℝ) < ((j + 1 : ℕ) : ℝ) / (R : ℝ) := by
            apply div_lt_div_of_pos_right _ hR_pos; push_cast; linarith
          obtain ⟨ξ, hξ, hmvt⟩ := arcsin_sqrt_mvt_cell_as (lt_of_lt_of_le hδ_pos hx_ge) hx_lt_x1 (by linarith only [hx1_le, hδ_pos])
          have hg_eq : g (((j + 1 : ℕ) : ℝ) / (R : ℝ)) - g ((j : ℝ) / (R : ℝ)) =
              (1 / (R : ℝ)) * (1 / (Real.pi * Real.sqrt (ξ * (1 - ξ)))) := by
            dsimp only [g]; rw [hmvt]
            have hsub : ((j + 1 : ℕ) : ℝ) / (R : ℝ) - (j : ℝ) / (R : ℝ) = 1 / (R : ℝ) := by
              rw [← sub_div]; push_cast; ring
            rw [hsub]; ring
          set x : ℝ := (j : ℝ) / (R : ℝ)
          have hdens_eq : (1 / Real.sqrt (Real.pi * (j : ℝ))) * (1 / Real.sqrt (Real.pi * ((R - j : ℕ) : ℝ))) =
              (1 / (R : ℝ)) * (1 / (Real.pi * Real.sqrt (x * (1 - x)))) := by
            have h1mx : 1 - x = ((R - j : ℕ) : ℝ) / (R : ℝ) := by
              dsimp only [x]; rw [Nat.cast_sub (by omega : j ≤ R), sub_div, div_self (ne_of_gt hR_pos)]
            have hprod : x * (1 - x) = (j : ℝ) * ((R - j : ℕ) : ℝ) / (R : ℝ) ^ 2 := by
              rw [h1mx]; dsimp only [x]; ring
            rw [hprod, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hR_pos),
              Real.sqrt_mul (Nat.cast_nonneg j), Real.sqrt_mul (le_of_lt Real.pi_pos), Real.sqrt_mul (le_of_lt Real.pi_pos),
              div_mul_div_comm, one_mul, div_mul_div_comm, one_mul]
            have hpi := Real.mul_self_sqrt (le_of_lt Real.pi_pos)
            have hne4 : (R : ℝ) ≠ 0 := ne_of_gt hR_pos
            congr 1
            calc Real.sqrt Real.pi * Real.sqrt (j : ℝ) * (Real.sqrt Real.pi * Real.sqrt ((R - j : ℕ) : ℝ))
                = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Real.sqrt (j : ℝ) * Real.sqrt ((R - j : ℕ) : ℝ)) := by ring
              _ = Real.pi * (Real.sqrt (j : ℝ) * Real.sqrt ((R - j : ℕ) : ℝ)) := by rw [hpi]
              _ = (R : ℝ) * (Real.pi * (Real.sqrt (j : ℝ) * Real.sqrt ((R - j : ℕ) : ℝ) / (R : ℝ))) := by
                    rw [mul_div_assoc', mul_div_assoc', mul_div_cancel_left₀ _ hne4]
          -- Part (i): `|u_{2j} u_{2(R-j)} - (1/R) h(x)| ≤ 1 / (δ^2 R^2)`!
          have hpart1 : |centralBinomProb j * centralBinomProb (R - j) -
              (1 / (R : ℝ)) * (1 / (Real.pi * Real.sqrt (x * (1 - x))))| ≤ 1 / (δ ^ 2 * (R : ℝ) ^ 2) := by
            rw [← hdens_eq]
            have hbj := centralBinomProb_bounds hj_pos
            have hbRj := centralBinomProb_bounds hRj_pos
            have hhi : centralBinomProb j * centralBinomProb (R - j) ≤
                (1 / Real.sqrt (Real.pi * (j : ℝ))) * (1 / Real.sqrt (Real.pi * ((R - j : ℕ) : ℝ))) :=
              mul_le_mul hbj.2 hbRj.2 (centralBinomProb_nonneg_as _) (by positivity)
            have hlo_fac1 : 0 ≤ 1 - 1 / (2 * (j : ℝ)) := by
              have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_pos
              rw [sub_nonneg, div_le_one (by positivity)]; linarith only [this]
            have hlo_fac2 : 0 ≤ 1 - 1 / (2 * ((R - j : ℕ) : ℝ)) := by
              have : (1 : ℝ) ≤ ((R - j : ℕ) : ℝ) := by exact_mod_cast hRj_pos
              rw [sub_nonneg, div_le_one (by positivity)]; linarith only [this]
            have hlo : ((1 - 1 / (2 * (j : ℝ))) * (1 - 1 / (2 * ((R - j : ℕ) : ℝ)))) *
                ((1 / Real.sqrt (Real.pi * (j : ℝ))) * (1 / Real.sqrt (Real.pi * ((R - j : ℕ) : ℝ)))) ≤
                centralBinomProb j * centralBinomProb (R - j) := by
              have hm := mul_le_mul hbj.1 hbRj.1 (div_nonneg hlo_fac2 (Real.sqrt_nonneg _)) (centralBinomProb_nonneg_as j)
              refine le_trans (le_of_eq ?_) hm; ring
            have hprod_ge : 1 - 1 / (2 * (j : ℝ)) - 1 / (2 * ((R - j : ℕ) : ℝ)) ≤
                (1 - 1 / (2 * (j : ℝ))) * (1 - 1 / (2 * ((R - j : ℕ) : ℝ))) := by
              have : 0 ≤ (1 / (2 * (j : ℝ))) * (1 / (2 * ((R - j : ℕ) : ℝ))) := by positivity
              nlinarith only [this]
            have hdens_le : (1 / (R : ℝ)) * (1 / (Real.pi * Real.sqrt (x * (1 - x)))) ≤ 1 / (δ * (R : ℝ)) := by
              have hx_le : x ≤ 1 - δ := le_trans (le_of_lt hx_lt_x1) hx1_le
              have hx_prod : δ / 2 ≤ x * (1 - x) := by nlinarith only [hδ_pos, hδ_4, hx_ge, hx_le]
              have hrt_ge : δ ≤ Real.sqrt (x * (1 - x)) := by
                have h1 : δ ^ 2 ≤ x * (1 - x) := by nlinarith only [hδ_pos, hδ_4, hx_prod]
                have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (le_of_lt hδ_pos)] at this
              have hpi_ge1 : 1 ≤ Real.pi := le_of_lt (lt_trans (by norm_num : (1 : ℝ) < 3) Real.pi_gt_three)
              have hden_ge : δ ≤ Real.pi * Real.sqrt (x * (1 - x)) := by nlinarith only [hrt_ge, hpi_ge1, hδ_pos]
              have h1 := one_div_le_one_div_of_le hδ_pos hden_ge
              have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (R : ℝ) by positivity)
              refine le_trans h2 (le_of_eq ?_); ring
            have hj_ge_δR : δ * (R : ℝ) ≤ (j : ℝ) := (le_div_iff₀ hR_pos).mp hx_ge
            have hRj_ge_δR : δ * (R : ℝ) ≤ ((R - j : ℕ) : ℝ) := by
              have h1 : (j : ℝ) ≤ (1 - δ) * (R : ℝ) := (div_le_iff₀ hR_pos).mp (le_trans (le_of_lt hx_lt_x1) hx1_le)
              rw [Nat.cast_sub (by omega : j ≤ R)]; linarith only [h1, sub_mul (1 : ℝ) δ (R : ℝ)]
            have hinv_sum : 1 / (2 * (j : ℝ)) + 1 / (2 * ((R - j : ℕ) : ℝ)) ≤ 1 / (δ * (R : ℝ)) := by
              have h1 := one_div_le_one_div_of_le (show 0 < 2 * (δ * (R : ℝ)) by positivity) (show 2 * (δ * (R : ℝ)) ≤ 2 * (j : ℝ) by linarith only [hj_ge_δR])
              have h2 := one_div_le_one_div_of_le (show 0 < 2 * (δ * (R : ℝ)) by positivity) (show 2 * (δ * (R : ℝ)) ≤ 2 * ((R - j : ℕ) : ℝ) by linarith only [hRj_ge_δR])
              have h3 : 1 / (2 * (δ * (R : ℝ))) + 1 / (2 * (δ * (R : ℝ))) = 1 / (δ * (R : ℝ)) := by ring
              linarith only [h1, h2, h3]
            rw [abs_le]; constructor
            · have hdens_nn : 0 ≤ (1 / Real.sqrt (Real.pi * (j : ℝ))) * (1 / Real.sqrt (Real.pi * ((R - j : ℕ) : ℝ))) := by positivity
              have hstep1 := mul_le_mul_of_nonneg_right hprod_ge hdens_nn
              have hsub : (1 / Real.sqrt (Real.pi * (j : ℝ))) * (1 / Real.sqrt (Real.pi * ((R - j : ℕ) : ℝ))) -
                  centralBinomProb j * centralBinomProb (R - j) ≤
                  (1 / (2 * (j : ℝ)) + 1 / (2 * ((R - j : ℕ) : ℝ))) *
                    ((1 / Real.sqrt (Real.pi * (j : ℝ))) * (1 / Real.sqrt (Real.pi * ((R - j : ℕ) : ℝ)))) := by
                linarith only [hlo, hstep1, show (1 - 1 / (2 * (j : ℝ)) - 1 / (2 * ((R - j : ℕ) : ℝ))) *
                    ((1 / Real.sqrt (Real.pi * (j : ℝ))) * (1 / Real.sqrt (Real.pi * ((R - j : ℕ) : ℝ)))) =
                  (1 / Real.sqrt (Real.pi * (j : ℝ))) * (1 / Real.sqrt (Real.pi * ((R - j : ℕ) : ℝ))) -
                    (1 / (2 * (j : ℝ)) + 1 / (2 * ((R - j : ℕ) : ℝ))) *
                      ((1 / Real.sqrt (Real.pi * (j : ℝ))) * (1 / Real.sqrt (Real.pi * ((R - j : ℕ) : ℝ)))) by ring]
              have hprod_bd : (1 / (2 * (j : ℝ)) + 1 / (2 * ((R - j : ℕ) : ℝ))) *
                  ((1 / (R : ℝ)) * (1 / (Real.pi * Real.sqrt (x * (1 - x))))) ≤
                  (1 / (δ * (R : ℝ))) * (1 / (δ * (R : ℝ))) :=
                mul_le_mul hinv_sum hdens_le (by rw [← hdens_eq]; exact hdens_nn) (by positivity)
              have hrew2 : (1 / (δ * (R : ℝ))) * (1 / (δ * (R : ℝ))) = 1 / (δ ^ 2 * (R : ℝ) ^ 2) := by ring
              rw [← hdens_eq] at hprod_bd
              linarith only [hsub, hprod_bd, hrew2]
            · linarith only [hhi, show (0 : ℝ) ≤ 1 / (δ ^ 2 * (R : ℝ) ^ 2) by positivity]
          -- Part (ii): `|(1/R) h(x) - (1/R) h(ξ)| ≤ 1 / (δ^2 R^2)`!
          have hpart2 : |(1 / (R : ℝ)) * (1 / (Real.pi * Real.sqrt (x * (1 - x)))) -
              (g (((j + 1 : ℕ) : ℝ) / (R : ℝ)) - g ((j : ℝ) / (R : ℝ)))| ≤ 1 / (δ ^ 2 * (R : ℝ) ^ 2) := by
            rw [hg_eq, ← mul_sub, abs_mul, abs_of_pos (show 0 < 1 / (R : ℝ) by positivity)]
            have hlip := arcsin_density_lip_as hδ_pos hδ_4 hx_ge (le_trans (le_of_lt hx_lt_x1) hx1_le)
              (le_trans hx_ge (le_of_lt hξ.1)) (le_trans (le_of_lt hξ.2) hx1_le)
            have hgap : |x - ξ| ≤ 1 / (R : ℝ) := by
              rw [abs_le]; constructor
              · have hsub : ((j + 1 : ℕ) : ℝ) / (R : ℝ) - x = 1 / (R : ℝ) := by dsimp only [x]; rw [← sub_div]; push_cast; ring
                linarith only [hξ.2, hsub]
              · linarith only [hξ.1, show (0 : ℝ) ≤ 1 / (R : ℝ) by positivity]
            have hbd := le_trans hlip (div_le_div_of_nonneg_right hgap (by positivity))
            have hm := mul_le_mul_of_nonneg_left hbd (show 0 ≤ 1 / (R : ℝ) by positivity)
            refine le_trans hm (le_of_eq ?_); ring
          have htri := abs_sub_le (centralBinomProb j * centralBinomProb (R - j))
            ((1 / (R : ℝ)) * (1 / (Real.pi * Real.sqrt (x * (1 - x)))))
            (g (((j + 1 : ℕ) : ℝ) / (R : ℝ)) - g ((j : ℝ) / (R : ℝ)))
          linarith only [htri, hpart1, hpart2,
            show 1 / (δ ^ 2 * (R : ℝ) ^ 2) + 1 / (δ ^ 2 * (R : ℝ) ^ 2) = 2 / (δ ^ 2 * (R : ℝ) ^ 2) by ring]
        have hsum_bd := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm_bd)
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum_bd
        have hcard_le : ((b + 1 - a : ℕ) : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (by omega)
        have htot : ((b + 1 - a : ℕ) : ℝ) * (2 / (δ ^ 2 * (R : ℝ) ^ 2)) ≤ 2 / (δ ^ 2 * (R : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_right hcard_le (by positivity : 0 ≤ 2 / (δ ^ 2 * (R : ℝ) ^ 2))
          refine le_trans hm (le_of_eq ?_); field_simp [ne_of_gt hδ_pos, ne_of_gt hR_pos]
        have hlt1 : 2 / (δ ^ 2 * (R : ℝ)) < ε / 4 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have hm := (div_le_iff₀ (mul_pos (sq_pos_of_pos hδ_pos) hε)).mp hR_ge2
          linarith only [hm, show ε * (δ ^ 2 * (R : ℝ)) = (R : ℝ) * (δ ^ 2 * ε) by ring]
        linarith only [hsum_bd, htot, hlt1]
      -- Bound 3: Endpoint continuity `|g(a / R)| < ε / 4` and `|g((b + 1) / R) - g(u)| < ε / 4`!
      have hg_a : |g ((a : ℝ) / (R : ℝ))| < ε / 4 := by
        have ha_le : (a : ℝ) / (R : ℝ) ≤ 2 * δ := by
          rw [div_le_iff₀ hR_pos]
          have := Nat.ceil_lt_add_one (show 0 ≤ δ * (R : ℝ) by positivity)
          linarith only [this, hδR_ge16]
        have hnn : 0 ≤ g ((a : ℝ) / (R : ℝ)) :=
          mul_nonneg (div_nonneg (by norm_num) (le_of_lt Real.pi_pos)) (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _))
        rw [abs_of_nonneg hnn]
        have hmono : g ((a : ℝ) / (R : ℝ)) ≤ g (2 * δ) :=
          mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin (Real.sqrt_le_sqrt ha_le)) (div_nonneg (by norm_num) (le_of_lt Real.pi_pos))
        linarith only [hmono, hg_small]
      have hg_b : |g (((b + 1 : ℕ) : ℝ) / (R : ℝ)) - g u| < ε / 4 := by
        have hu_lt_b1 : u < ((b + 1 : ℕ) : ℝ) / (R : ℝ) := by
          rw [lt_div_iff₀ hR_pos]; push_cast; exact Nat.lt_floor_add_one (u * (R : ℝ))
        have hb1_lt1 : ((b + 1 : ℕ) : ℝ) / (R : ℝ) ≤ 1 - δ := by
          rw [div_le_iff₀ hR_pos]
          have h1 : (b + 1 : ℕ) + a ≤ R := by omega
          have h2 : ((b + 1 : ℕ) : ℝ) + (a : ℝ) ≤ (R : ℝ) := by exact_mod_cast h1
          have h3 : δ * (R : ℝ) ≤ (a : ℝ) := Nat.le_ceil _
          linarith only [h2, h3, sub_mul (1 : ℝ) δ (R : ℝ)]
        obtain ⟨ξ, hξ, hmvt⟩ := arcsin_sqrt_mvt_cell_as hu_pos hu_lt_b1 (by linarith only [hb1_lt1, hδ_pos])
        have hsub_le : ((b + 1 : ℕ) : ℝ) / (R : ℝ) - u ≤ 1 / (R : ℝ) := by
          have hb_le : (b : ℝ) ≤ u * (R : ℝ) := Nat.floor_le (by positivity)
          rw [sub_le_iff_le_add, show 1 / (R : ℝ) + u = (1 + u * (R : ℝ)) / (R : ℝ) by field_simp [ne_of_gt hR_pos]]
          apply div_le_div_of_nonneg_right _ (le_of_lt hR_pos); push_cast; linarith only [hb_le]
        have hξ_lo : δ ≤ ξ := le_trans (by linarith only [hδ_u, hu_pos]) (le_of_lt hξ.1)
        have hξ_hi : ξ ≤ 1 - δ := le_trans (le_of_lt hξ.2) hb1_lt1
        have hden : δ ≤ Real.pi * Real.sqrt (ξ * (1 - ξ)) := by
          have hprod : δ / 2 ≤ ξ * (1 - ξ) := by nlinarith only [hδ_pos, hδ_4, hξ_lo, hξ_hi]
          have hrt : δ ≤ Real.sqrt (ξ * (1 - ξ)) := by
            have := Real.sqrt_le_sqrt (show δ ^ 2 ≤ ξ * (1 - ξ) by nlinarith only [hδ_pos, hδ_4, hprod])
            rwa [Real.sqrt_sq (le_of_lt hδ_pos)] at this
          have hpi : 1 ≤ Real.pi := le_of_lt (lt_trans (by norm_num : (1 : ℝ) < 3) Real.pi_gt_three)
          nlinarith only [hrt, hpi, hδ_pos]
        dsimp only [g]; rw [hmvt, abs_of_pos (div_pos (sub_pos.mpr hu_lt_b1) (by linarith only [hδ_pos, hden]))]
        have h1 : (((b + 1 : ℕ) : ℝ) / (R : ℝ) - u) / (Real.pi * Real.sqrt (ξ * (1 - ξ))) ≤ (1 / (R : ℝ)) / δ :=
          le_trans (div_le_div_of_nonneg_right hsub_le (by linarith only [hδ_pos, hden]))
            (div_le_div_of_nonneg_left (by positivity) hδ_pos hden)
        have h2 : (1 / (R : ℝ)) / δ = 1 / (δ * (R : ℝ)) := by ring
        have h3 : 1 / (δ * (R : ℝ)) < ε / 4 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          have hm := (div_le_iff₀ (mul_pos hδ_pos hε)).mp hR_ge3
          linarith only [hm, show ε * (δ * (R : ℝ)) = (R : ℝ) * (δ * ε) by ring]
        linarith only [h1, h2, h3]
      -- Combine!
      rw [Real.dist_eq, hsplit_sum]
      have htail_nn : 0 ≤ ∑ j ∈ Finset.range a, centralBinomProb j * centralBinomProb (R - j) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (centralBinomProb_nonneg_as _) (centralBinomProb_nonneg_as _)
      have hbulk_b := abs_lt.mp hbulk
      have hga_b := abs_lt.mp hg_a
      have hgb_b := abs_lt.mp hg_b
      dsimp only [g] at hbulk_b hga_b hgb_b
      exact abs_lt.mpr ⟨by linarith only [htail_nn, hbulk_b.1, hga_b.2, hgb_b.1, hε],
        by linarith only [htail_le, hbulk_b.2, hga_b.1, hgb_b.2, hε]⟩

end FellerArcsineSSRW


/-! ### Section 2: `IsCoordInterval` Verifications & Fixed-`K` Lindeberg Arcsine Bridge -/

section IsCoordIntervalAndLindebergBridge

open scoped Classical

/-! #### Order-Statistic Helper & Exact `IsCoordInterval` Proofs for All 3 Arcsine Events -/

private theorem take_sum_append_cons_as (pre suf : List ℝ) (x : ℝ) (r : ℕ) :
    ((pre ++ x :: suf).take r).sum =
      if r ≤ pre.length then (pre.take r).sum
      else x + (pre.sum + (suf.take (r - (pre.length + 1))).sum) := by
  split_ifs with hle
  · rw [List.take_append_of_le_length hle]
  · rw [List.take_append, List.take_of_length_le (by omega : pre.length ≤ r), List.sum_append]
    have hgt : 1 ≤ r - pre.length := by omega
    rw [show r - pre.length = (r - (pre.length + 1)) + 1 by omega, List.take_succ_cons, List.sum_cons]
    ring

private theorem card_filter_lt_le_iff_le_orderStat_as {α : Type*} [DecidableEq α]
    (S : Finset α) (a : α → ℝ) {t : ℕ} (ht : t < S.card) :
    ∃ u : ℝ, ∀ x : ℝ, (S.filter (fun r => a r < x)).card ≤ t ↔ x ≤ u := by
  set T : Finset (Finset α) := S.powersetCard (t + 1)
  have hTne : T.Nonempty := by
    rcases Finset.exists_subset_card_eq (show t + 1 ≤ S.card by omega) with ⟨A, hAS, hAc⟩
    exact ⟨A, Finset.mem_powersetCard.mpr ⟨hAS, hAc⟩⟩
  have hAne : ∀ A ∈ T, A.Nonempty := fun A hA =>
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hA).2]; omega)
  set M : Finset α → ℝ := fun A => if h : A.Nonempty then A.sup' h a else 0
  set vals : Finset ℝ := T.image M
  have hvals_ne : vals.Nonempty := hTne.image M
  refine ⟨vals.min' hvals_ne, fun x => ?_⟩
  constructor
  · intro hle
    apply Finset.le_min'; intro y hy
    rcases Finset.mem_image.mp hy with ⟨A, hAT, rfl⟩
    have hAn : A.Nonempty := hAne A hAT
    dsimp only [M]; split_ifs
    by_contra hlt; push Not at hlt
    have hsub : A ⊆ S.filter (fun r => a r < x) := fun r hr =>
      Finset.mem_filter.mpr ⟨(Finset.mem_powersetCard.mp hAT).1 hr, lt_of_le_of_lt (Finset.le_sup' a hr) hlt⟩
    have hc := Finset.card_le_card hsub
    rw [(Finset.mem_powersetCard.mp hAT).2] at hc; omega
  · intro hxu
    by_contra hgt; push Not at hgt
    rcases Finset.exists_subset_card_eq (show t + 1 ≤ (S.filter (fun r => a r < x)).card by omega) with ⟨A, hAsub, hAc⟩
    have hAT : A ∈ T := Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hAsub (Finset.filter_subset _ _), hAc⟩
    have hAn : A.Nonempty := hAne A hAT
    have hmin_le : vals.min' hvals_ne ≤ M A := Finset.min'_le vals (M A) (Finset.mem_image_of_mem M hAT)
    dsimp only [M] at hmin_le; split_ifs at hmin_le
    rcases Finset.exists_mem_eq_sup' hAn a with ⟨r₀, hr₀A, hsup_eq⟩
    have hr₀_lt : a r₀ < x := (Finset.mem_filter.mp (hAsub hr₀A)).2
    linarith only [hxu, hmin_le, hsup_eq, hr₀_lt]

/-- **First Arcsine `IsCoordInterval` Verification**:
For any grid size `K`, threshold `thr`, and count bound `j`, the occupation-time event
`#{1 ≤ r ≤ K | thr < S_r(xs)} ≤ j` is a single downward half-line in every coordinate `x`. -/
theorem isCoordInterval_occTime (K j : ℕ) (thr : ℝ) :
    IsCoordInterval K (fun xs => ((Finset.Icc 1 K).filter (fun r => thr < (xs.take r).sum)).card ≤ j) := by
  intro pre suf hlen
  set p : ℕ := pre.length
  set S_pre : Finset ℕ := (Finset.Icc 1 p).filter (fun r => thr < (pre.take r).sum)
  set S_suf : Finset ℕ := Finset.Icc (p + 1) K
  set a : ℕ → ℝ := fun r => thr - (pre.sum + (suf.take (r - (p + 1))).sum)
  have hcount : ∀ x : ℝ, ((Finset.Icc 1 K).filter (fun r => thr < ((pre ++ x :: suf).take r).sum)).card =
      S_pre.card + (S_suf.filter (fun r => a r < x)).card := by
    intro x
    have hpart : (Finset.Icc 1 K).filter (fun r => thr < ((pre ++ x :: suf).take r).sum) =
        S_pre ∪ S_suf.filter (fun r => a r < x) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, S_pre, S_suf, a]
      rw [take_sum_append_cons_as]
      by_cases hrp : r ≤ pre.length
      · rw [ite_eq_left_iff.mpr (fun hc => absurd hrp hc)]
        have hrp' : r ≤ p := hrp
        constructor
        · rintro ⟨⟨h1, _⟩, hlt⟩; left; exact ⟨⟨h1, hrp'⟩, hlt⟩
        · rintro (⟨⟨h1, _⟩, hlt⟩ | ⟨⟨h1, _⟩, _⟩)
          · exact ⟨⟨h1, by omega⟩, hlt⟩
          · omega
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hrp)]
        have hrp' : ¬ r ≤ p := hrp
        constructor
        · rintro ⟨⟨_, hK⟩, hlt⟩; right; exact ⟨⟨by omega, hK⟩, by linarith only [hlt]⟩
        · rintro (⟨⟨_, hp'⟩, _⟩ | ⟨⟨h1, hK⟩, hlt⟩)
          · omega
          · exact ⟨⟨by omega, hK⟩, by linarith only [hlt]⟩
    have hd : Disjoint S_pre (S_suf.filter (fun r => a r < x)) := by
      rw [Finset.disjoint_left]; intro r h1 h2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
    rw [hpart, Finset.card_union_of_disjoint hd]
  by_cases hj1 : j < S_pre.card
  · refine ⟨fun _ => False, fun x => ?_, Or.inl (fun _ => id)⟩
    dsimp only; rw [hcount x, iff_false]; omega
  · by_cases hj2 : S_pre.card + S_suf.card ≤ j
    · refine ⟨fun _ => True, fun x => ?_, Or.inr (Or.inl fun _ => trivial)⟩
      dsimp only; rw [hcount x, iff_true]; have := Finset.card_filter_le S_suf (fun r => a r < x); omega
    · obtain ⟨u, hu⟩ := card_filter_lt_le_iff_le_orderStat_as S_suf a (t := j - S_pre.card) (by omega)
      refine ⟨fun x => x ≤ u, fun x => ?_, Or.inr (Or.inr (Or.inl ⟨u, Or.inl fun _ => Iff.rfl⟩))⟩
      dsimp only; rw [hcount x, show S_pre.card + (S_suf.filter (fun r => a r < x)).card ≤ j ↔
        (S_suf.filter (fun r => a r < x)).card ≤ j - S_pre.card by omega]
      exact hu x

/-- **Second Arcsine `IsCoordInterval` Verification**:
For any grid size `K`, split index `j`, and shift `shift : ℝ`, the shifted argmax event
`∃ r₁ ≤ j, ∀ r₂ ∈ (j, K], S_{r₂}(xs) + shift ≤ S_{r₁}(xs)` is a single downward half-line in every coordinate `x`. -/
theorem isCoordInterval_argmax_gap (K j : ℕ) (shift : ℝ) :
    IsCoordInterval K (fun xs => ∃ r₁ ≤ j, ∀ r₂, j < r₂ → r₂ ≤ K → (xs.take r₂).sum + shift ≤ (xs.take r₁).sum) := by
  intro pre suf hlen
  set p : ℕ := pre.length
  set c_suf : ℕ → ℝ := fun r => pre.sum + (suf.take (r - (p + 1))).sum
  by_cases hjK : K ≤ j
  · refine ⟨fun _ => True, fun x => ?_, Or.inr (Or.inl fun _ => trivial)⟩
    simp only [iff_true]; exact ⟨0, Nat.zero_le j, fun r₂ h1 h2 => by omega⟩
  · by_cases hpj : p < j
    · -- `x` is in the first `j` increments (`p + 1 ≤ j < K`):
      -- `r₁ ∈ [p+1, j]` cancels `x` (constant condition); `r₁ ≤ p` gives `x ≤ S_{r₁} - c_{r₂} - shift`!
      by_cases hconst : ∃ r₁, p + 1 ≤ r₁ ∧ r₁ ≤ j ∧ ∀ r₂, j < r₂ → r₂ ≤ K → c_suf r₂ + shift ≤ c_suf r₁
      · refine ⟨fun _ => True, fun x => ?_, Or.inr (Or.inl fun _ => trivial)⟩
        simp only [iff_true]
        rcases hconst with ⟨r₁, hr₁1, hr₁2, hall⟩
        refine ⟨r₁, hr₁2, fun r₂ h1 h2 => ?_⟩
        rw [take_sum_append_cons_as, take_sum_append_cons_as,
          ite_eq_right_iff.mpr (fun hc => by omega), ite_eq_right_iff.mpr (fun hc => by omega)]
        linarith only [hall r₂ h1 h2]
      · -- Only `r₁ ≤ p` can work; for each `r₁ ≤ p`, `∀ r₂ ∈ (j, K], x ≤ (pre.take r₁).sum - c_suf r₂ - shift`!
        set R₂ : Finset ℕ := Finset.Icc (j + 1) K
        have hR₂_ne : R₂.Nonempty := ⟨K, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
        set R₁ : Finset ℕ := Finset.range (p + 1)
        have hR₁_ne : R₁.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
        set u_r₁ : ℕ → ℝ := fun r₁ => (R₂.image (fun r₂ => (pre.take r₁).sum - c_suf r₂ - shift)).min' (hR₂_ne.image _)
        set u : ℝ := (R₁.image u_r₁).max' (hR₁_ne.image _)
        refine ⟨fun x => x ≤ u, fun x => ?_, Or.inr (Or.inr (Or.inl ⟨u, Or.inl fun _ => Iff.rfl⟩))⟩
        constructor
        · rintro ⟨r₁, hr₁j, hall⟩
          have hr₁p : r₁ ≤ p := by
            by_contra hgt; apply hconst
            refine ⟨r₁, by omega, hr₁j, fun r₂ h1 h2 => ?_⟩
            have h := hall r₂ h1 h2
            rw [take_sum_append_cons_as, take_sum_append_cons_as,
              ite_eq_right_iff.mpr (fun hc => by omega), ite_eq_right_iff.mpr (fun hc => by omega)] at h
            linarith only [h]
          have hle_u1 : x ≤ u_r₁ r₁ := by
            apply Finset.le_min'; intro y hy
            rcases Finset.mem_image.mp hy with ⟨r₂, hr₂, rfl⟩
            rcases Finset.mem_Icc.mp hr₂ with ⟨h1, h2⟩
            have h := hall r₂ (by omega) h2
            rw [take_sum_append_cons_as, take_sum_append_cons_as,
              ite_eq_right_iff.mpr (fun hc => by omega), ite_eq_left_iff.mpr (fun hc => absurd hr₁p hc)] at h
            linarith only [h]
          exact le_trans hle_u1 (Finset.le_max' _ _ (Finset.mem_image_of_mem u_r₁ (Finset.mem_range.mpr (by omega))))
        · intro hxu
          rcases Finset.mem_image.mp (Finset.max'_mem (R₁.image u_r₁) (hR₁_ne.image _)) with ⟨r₁, hr₁, hu_eq⟩
          have hr₁p : r₁ ≤ p := by have := Finset.mem_range.mp hr₁; omega
          refine ⟨r₁, by omega, fun r₂ h1 h2 => ?_⟩
          rw [take_sum_append_cons_as, take_sum_append_cons_as,
            ite_eq_right_iff.mpr (fun hc => by omega), ite_eq_left_iff.mpr (fun hc => absurd hr₁p hc)]
          have hle := Finset.min'_le (R₂.image (fun r₂ => (pre.take r₁).sum - c_suf r₂ - shift))
            ((pre.take r₁).sum - c_suf r₂ - shift) (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, h2⟩))
          linarith only [hxu, hu_eq, hle]
    · -- `x` is in the AFTER-`j` increments (`j ≤ p < K`):
      -- Filter `r₁ ≤ j` passing the constant check `∀ r₂ ∈ (j, p], (pre.take r₂).sum + shift ≤ (pre.take r₁).sum`!
      set R₁_ok : Finset ℕ := (Finset.range (j + 1)).filter
        (fun r₁ => ∀ r₂, j < r₂ → r₂ ≤ p → (pre.take r₂).sum + shift ≤ (pre.take r₁).sum)
      set R₂_suf : Finset ℕ := Finset.Icc (p + 1) K
      have hR₂_ne : R₂_suf.Nonempty := ⟨K, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
      by_cases hne : R₁_ok.Nonempty
      · set u_r₁ : ℕ → ℝ := fun r₁ => (R₂_suf.image (fun r₂ => (pre.take r₁).sum - c_suf r₂ - shift)).min' (hR₂_ne.image _)
        set u : ℝ := (R₁_ok.image u_r₁).max' (hne.image _)
        refine ⟨fun x => x ≤ u, fun x => ?_, Or.inr (Or.inr (Or.inl ⟨u, Or.inl fun _ => Iff.rfl⟩))⟩
        constructor
        · rintro ⟨r₁, hr₁j, hall⟩
          have hr₁_ok : r₁ ∈ R₁_ok := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun r₂ h1 h2 => by
            have h := hall r₂ h1 (by omega)
            rw [take_sum_append_cons_as, take_sum_append_cons_as,
              ite_eq_left_iff.mpr (fun hc => absurd h2 hc),
              ite_eq_left_iff.mpr (fun hc => absurd (show r₁ ≤ p by omega) hc)] at h
            exact h⟩
          have hle_u1 : x ≤ u_r₁ r₁ := by
            apply Finset.le_min'; intro y hy
            rcases Finset.mem_image.mp hy with ⟨r₂, hr₂, rfl⟩
            rcases Finset.mem_Icc.mp hr₂ with ⟨h1, h2⟩
            have h := hall r₂ (by omega) h2
            rw [take_sum_append_cons_as, take_sum_append_cons_as,
              ite_eq_right_iff.mpr (fun hc => by omega),
              ite_eq_left_iff.mpr (fun hc => absurd (show r₁ ≤ p by omega) hc)] at h
            linarith only [h]
          exact le_trans hle_u1 (Finset.le_max' _ _ (Finset.mem_image_of_mem u_r₁ hr₁_ok))
        · intro hxu
          rcases Finset.mem_image.mp (Finset.max'_mem (R₁_ok.image u_r₁) (hne.image _)) with ⟨r₁, hr₁, hu_eq⟩
          rcases Finset.mem_filter.mp hr₁ with ⟨hr₁_rng, hr₁_pre⟩
          have hr₁j : r₁ ≤ j := by have := Finset.mem_range.mp hr₁_rng; omega
          refine ⟨r₁, hr₁j, fun r₂ h1 h2 => ?_⟩
          by_cases hr₂p : r₂ ≤ p
          · rw [take_sum_append_cons_as, take_sum_append_cons_as,
              ite_eq_left_iff.mpr (fun hc => absurd hr₂p hc),
              ite_eq_left_iff.mpr (fun hc => absurd (show r₁ ≤ p by omega) hc)]
            exact hr₁_pre r₂ h1 hr₂p
          · rw [take_sum_append_cons_as, take_sum_append_cons_as,
              ite_eq_right_iff.mpr (fun hc => by omega),
              ite_eq_left_iff.mpr (fun hc => absurd (show r₁ ≤ p by omega) hc)]
            have hle := Finset.min'_le (R₂_suf.image (fun r₂ => (pre.take r₁).sum - c_suf r₂ - shift))
              ((pre.take r₁).sum - c_suf r₂ - shift) (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, h2⟩))
            linarith only [hxu, hu_eq, hle]
      · refine ⟨fun _ => False, fun x => ?_, Or.inl (fun _ => id)⟩
        simp only [iff_false]; rintro ⟨r₁, hr₁j, hall⟩
        apply hne; refine ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun r₂ h1 h2 => ?_⟩⟩
        have h := hall r₂ h1 (by omega)
        rw [take_sum_append_cons_as, take_sum_append_cons_as,
          ite_eq_left_iff.mpr (fun hc => absurd h2 hc),
          ite_eq_left_iff.mpr (fun hc => absurd (show r₁ ≤ p by omega) hc)] at h
        exact h

/-- **Third Arcsine Positive-Tail `IsCoordInterval` Verification**:
For any `K`, `j`, and `thr : ℝ`, the tail-positivity event `∀ r ∈ [j, K], thr < S_r(xs)`
is a single upward half-line in every coordinate `x`. -/
theorem isCoordInterval_tail_pos (K j : ℕ) (thr : ℝ) :
    IsCoordInterval K (fun xs => ∀ r, j ≤ r → r ≤ K → thr < (xs.take r).sum) := by
  intro pre suf hlen
  set p : ℕ := pre.length
  set c_suf : ℕ → ℝ := fun r => pre.sum + (suf.take (r - (p + 1))).sum
  by_cases hpre_ok : ∀ r, j ≤ r → r ≤ p → thr < (pre.take r).sum
  · set S_suf : Finset ℕ := Finset.Icc (max j (p + 1)) K
    by_cases hne : S_suf.Nonempty
    · set l : ℝ := (S_suf.image (fun r => thr - c_suf r)).max' (hne.image _)
      refine ⟨fun x => l < x, fun x => ?_, Or.inr (Or.inr (Or.inr (Or.inl ⟨l, Or.inr fun _ => Iff.rfl⟩)))⟩
      constructor
      · intro hall
        rcases Finset.mem_image.mp (Finset.max'_mem (S_suf.image (fun r => thr - c_suf r)) (hne.image _)) with ⟨r, hr, hl_eq⟩
        rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
        have hr_ge_j : j ≤ r := le_trans (le_max_left _ _) h1
        have hr_gt_p : p + 1 ≤ r := le_trans (le_max_right _ _) h1
        have h := hall r hr_ge_j h2
        rw [take_sum_append_cons_as, ite_eq_right_iff.mpr (fun hc => by omega)] at h
        linarith only [h, hl_eq]
      · intro hlx r hrj hrK
        rw [take_sum_append_cons_as]
        by_cases hrp : r ≤ p
        · rw [ite_eq_left_iff.mpr (fun hc => absurd hrp hc)]; exact hpre_ok r hrj hrp
        · rw [ite_eq_right_iff.mpr (fun hc => by omega)]
          have hmem : r ∈ S_suf := Finset.mem_Icc.mpr ⟨max_le hrj (by omega), hrK⟩
          have hle := Finset.le_max' (S_suf.image (fun r => thr - c_suf r)) (thr - c_suf r) (Finset.mem_image_of_mem _ hmem)
          linarith only [hlx, hle]
    · refine ⟨fun _ => True, fun x => ?_, Or.inr (Or.inl fun _ => trivial)⟩
      simp only [iff_true]; intro r hrj hrK
      have hrp : r ≤ p := by
        by_contra hgt; exact hne ⟨r, Finset.mem_Icc.mpr ⟨max_le hrj (by omega), hrK⟩⟩
      rw [take_sum_append_cons_as, ite_eq_left_iff.mpr (fun hc => absurd hrp hc)]
      exact hpre_ok r hrj hrp
  · refine ⟨fun _ => False, fun x => ?_, Or.inl (fun _ => id)⟩
    simp only [iff_false]; intro hall; apply hpre_ok; intro r hrj hrp
    have h := hall r hrj (by omega)
    rwa [take_sum_append_cons_as, ite_eq_left_iff.mpr (fun hc => absurd hrp hc)] at h

/-- **Third Arcsine Negative-Tail `IsCoordInterval` Verification**:
For any `K`, `j`, and `thr : ℝ`, the tail-negativity event `∀ r ∈ [j, K], S_r(xs) < thr`
is a single downward half-line in every coordinate `x`. -/
theorem isCoordInterval_tail_neg (K j : ℕ) (thr : ℝ) :
    IsCoordInterval K (fun xs => ∀ r, j ≤ r → r ≤ K → (xs.take r).sum < thr) := by
  intro pre suf hlen
  set p : ℕ := pre.length
  set c_suf : ℕ → ℝ := fun r => pre.sum + (suf.take (r - (p + 1))).sum
  by_cases hpre_ok : ∀ r, j ≤ r → r ≤ p → (pre.take r).sum < thr
  · set S_suf : Finset ℕ := Finset.Icc (max j (p + 1)) K
    by_cases hne : S_suf.Nonempty
    · set u : ℝ := (S_suf.image (fun r => thr - c_suf r)).min' (hne.image _)
      refine ⟨fun x => x < u, fun x => ?_, Or.inr (Or.inr (Or.inl ⟨u, Or.inr fun _ => Iff.rfl⟩))⟩
      constructor
      · intro hall
        rcases Finset.mem_image.mp (Finset.min'_mem (S_suf.image (fun r => thr - c_suf r)) (hne.image _)) with ⟨r, hr, hu_eq⟩
        rcases Finset.mem_Icc.mp hr with ⟨h1, h2⟩
        have hr_ge_j : j ≤ r := le_trans (le_max_left _ _) h1
        have hr_gt_p : p + 1 ≤ r := le_trans (le_max_right _ _) h1
        have h := hall r hr_ge_j h2
        rw [take_sum_append_cons_as, ite_eq_right_iff.mpr (fun hc => by omega)] at h
        linarith only [h, hu_eq]
      · intro hxu r hrj hrK
        rw [take_sum_append_cons_as]
        by_cases hrp : r ≤ p
        · rw [ite_eq_left_iff.mpr (fun hc => absurd hrp hc)]; exact hpre_ok r hrj hrp
        · rw [ite_eq_right_iff.mpr (fun hc => by omega)]
          have hmem : r ∈ S_suf := Finset.mem_Icc.mpr ⟨max_le hrj (by omega), hrK⟩
          have hle := Finset.min'_le (S_suf.image (fun r => thr - c_suf r)) (thr - c_suf r) (Finset.mem_image_of_mem _ hmem)
          linarith only [hxu, hle]
    · refine ⟨fun _ => True, fun x => ?_, Or.inr (Or.inl fun _ => trivial)⟩
      simp only [iff_true]; intro r hrj hrK
      have hrp : r ≤ p := by
        by_contra hgt; exact hne ⟨r, Finset.mem_Icc.mpr ⟨max_le hrj (by omega), hrK⟩⟩
      rw [take_sum_append_cons_as, ite_eq_left_iff.mpr (fun hc => absurd hrp hc)]
      exact hpre_ok r hrj hrp
  · refine ⟨fun _ => False, fun x => ?_, Or.inl (fun _ => id)⟩
    simp only [iff_false]; intro hall; apply hpre_ok; intro r hrj hrp
    have h := hall r hrj (by omega)
    rwa [take_sum_append_cons_as, ite_eq_left_iff.mpr (fun hc => absurd hrp hc)] at h

/-! #### Elementary SSRW Oscillation, Slab, and Near-Zero Markov Helpers -/

private theorem gaussianCDF_lip1_as (x y : ℝ) : |gaussianCDF x - gaussianCDF y| ≤ |x - y| := by
  wlog hle : y ≤ x generalizing x y
  · rw [abs_sub_comm (gaussianCDF x), abs_sub_comm x]; exact this y x (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · have hcont : ContinuousOn gaussianCDF (Set.Icc y x) :=
      (fun t _ => (hasDerivAt_gaussianCDF t).continuousAt.continuousWithinAt)
    obtain ⟨ξ, _, hslope⟩ := exists_hasDerivAt_eq_slope gaussianCDF gaussianPDF hlt hcont
      (fun t _ => hasDerivAt_gaussianCDF t)
    have hne : x - y ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    have heq : gaussianCDF x - gaussianCDF y = gaussianPDF ξ * (x - y) := (eq_div_iff hne).mp hslope |>.symm
    rw [heq, abs_mul, abs_of_pos (gaussianPDF_pos ξ), abs_of_pos (sub_pos.mpr hlt)]
    have hpdf : gaussianPDF ξ ≤ 1 := by
      unfold gaussianPDF
      have hexp : Real.exp (-(ξ ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ])
      have hrt : 1 ≤ Real.sqrt (2 * Real.pi) := by
        have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * Real.pi by linarith only [Real.pi_gt_three])
        rwa [Real.sqrt_one] at this
      have hinv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := (div_le_one (Real.sqrt_pos.mpr (by linarith only [Real.pi_gt_three]))).mpr hrt
      nlinarith only [hexp, hinv, Real.exp_pos (-(ξ ^ 2 / 2))]
    nlinarith only [hpdf, hlt]

private theorem exp_neg_le_two_div_sq_as {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 2 / x ^ 2 := by
  have h1 : x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg (le_of_lt hx) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, pow_zero, pow_one,
      zero_add, div_one] at h
    linarith only [h, hx]
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (sq_pos_of_pos hx)]
  linarith only [h1]

private theorem ssrwProb_shift_window_as {N a M : ℕ} (hNM : a + M ≤ N) (E : (Fin M → Bool) → Prop) :
    ssrwProb N (fun w => E (fun i : Fin M => w ⟨a + i.val, by omega⟩)) = ssrwProb M E := by
  have hN1 : a + (N - a) = N := by omega
  have hN2 : M + (N - a - M) = N - a := by omega
  rw [← ssrwProb_cast_eq_as hN1]
  have hcongr1 : ssrwProb (a + (N - a)) (fun w => E (fun i : Fin M => w ⟨a + i.val, by omega⟩)) =
      ssrwProb (a + (N - a)) (fun w => True ∧ E (fun i : Fin M => (ssrwSplitEquiv a (N - a) w).2 ⟨i.val, by omega⟩)) :=
    ssrwProb_congr _ fun w => by simp [ssrwSplitEquiv]
  rw [hcongr1, ssrwProb_split_prod_as a (N - a) (fun _ => True)
    (fun w₂ => E (fun i : Fin M => w₂ ⟨i.val, by omega⟩))]
  have htr : ssrwProb a (fun _ => True) = 1 := by
    unfold ssrwProb
    have : (@Finset.filter _ (fun _ : Fin a → Bool => True) (Classical.decPred _) Finset.univ) = Finset.univ := by ext; simp
    rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hne : (2 : ℝ) ^ a ≠ 0 := by positivity
    simp [hne]
  rw [htr, one_mul, ← ssrwProb_cast_eq_as hN2]
  have hcongr2 : ssrwProb (M + (N - a - M)) (fun w => E (fun i : Fin M => w ⟨i.val, by omega⟩)) =
      ssrwProb (M + (N - a - M)) (fun w => E (ssrwSplitEquiv M (N - a - M) w).1 ∧ True) :=
    ssrwProb_congr _ fun w => by simp [ssrwSplitEquiv]
  rw [hcongr2, ssrwProb_split_prod_as M (N - a - M) E (fun _ => True)]
  have htr2 : ssrwProb (N - a - M) (fun _ => True) = 1 := by
    unfold ssrwProb
    have : (@Finset.filter _ (fun _ : Fin (N - a - M) → Bool => True) (Classical.decPred _) Finset.univ) = Finset.univ := by ext; simp
    rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hne : (2 : ℝ) ^ (N - a - M) ≠ 0 := by positivity
    simp [hne]
  rw [htr2, mul_one]

private theorem ssrwPos_window_diff_as {N a M : ℕ} (hNM : a + M ≤ N) (w : Fin N → Bool) {s : ℕ} (hs : s ≤ M) :
    ssrwPos (a + s) w - ssrwPos a w = ssrwPos s (fun i : Fin M => w ⟨a + i.val, by omega⟩) := by
  induction s with
  | zero => simp [ssrwPos_zero]
  | succ s ih =>
      rw [show a + (s + 1) = (a + s) + 1 by omega, ssrwPos_succ (by omega : a + s < N),
        ssrwPos_succ (by omega : s < M), ← ih (by omega)]
      ring

private theorem ssrwProb_finset_union_le_as {α : Type*} (N : ℕ) (S : Finset α) (E : α → (Fin N → Bool) → Prop) :
    ssrwProb N (fun w => ∃ a ∈ S, E a w) ≤ ∑ a ∈ S, ssrwProb N (E a) := by
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
      unfold ssrwProb; simp
  | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      have hcongr : ssrwProb N (fun w => ∃ x ∈ insert a S, E x w) =
          ssrwProb N (fun w => E a w ∨ ∃ x ∈ S, E x w) := ssrwProb_congr _ fun w => by simp
      rw [hcongr]
      exact le_trans (ssrwProb_union_le N _ _) (add_le_add le_rfl ih)

/-- Blockwise modulus of continuity for `ssrw` on `K` blocks of length `M` (`K, M ≥ 1`). -/
private theorem ssrw_block_osc_bound_as {K M : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) {η : ℝ} (hη : 0 < η) :
    ssrwProb (K * M) (fun w => ∃ r < K, ∃ s ≤ M,
      η * Real.sqrt ((K * M : ℕ) : ℝ) ≤ |(ssrwPos (r * M + s) w : ℝ) - (ssrwPos (r * M) w : ℝ)|) ≤
      6 * (K : ℝ) * Real.exp (-(η ^ 2 * (K : ℝ) / 18)) := by
  have hcongr : ssrwProb (K * M) (fun w => ∃ r < K, ∃ s ≤ M,
        η * Real.sqrt ((K * M : ℕ) : ℝ) ≤ |(ssrwPos (r * M + s) w : ℝ) - (ssrwPos (r * M) w : ℝ)|) =
      ssrwProb (K * M) (fun w => ∃ r ∈ Finset.range K, ∃ s ≤ M,
        η * Real.sqrt ((K * M : ℕ) : ℝ) ≤ |(ssrwPos (r * M + s) w : ℝ) - (ssrwPos (r * M) w : ℝ)|) :=
    ssrwProb_congr _ fun w => by simp
  rw [hcongr]
  refine le_trans (ssrwProb_finset_union_le_as _ _ _) ?_
  have hterm : ∀ r ∈ Finset.range K,
      ssrwProb (K * M) (fun w => ∃ s ≤ M,
        η * Real.sqrt ((K * M : ℕ) : ℝ) ≤ |(ssrwPos (r * M + s) w : ℝ) - (ssrwPos (r * M) w : ℝ)|) ≤
        6 * Real.exp (-(η ^ 2 * (K : ℝ) / 18)) := by
    intro r hr
    have hrK : r < K := Finset.mem_range.mp hr
    have hleN : r * M + M ≤ K * M := by nlinarith
    have heq : ssrwProb (K * M) (fun w => ∃ s ≤ M,
          η * Real.sqrt ((K * M : ℕ) : ℝ) ≤ |(ssrwPos (r * M + s) w : ℝ) - (ssrwPos (r * M) w : ℝ)|) =
        ssrwProb M (fun w' => ∃ s ≤ M, η * Real.sqrt ((K * M : ℕ) : ℝ) ≤ |(ssrwPos s w' : ℝ)|) := by
      rw [← ssrwProb_shift_window_as hleN (fun w' => ∃ s ≤ M, η * Real.sqrt ((K * M : ℕ) : ℝ) ≤ |(ssrwPos s w' : ℝ)|)]
      apply ssrwProb_congr; intro w; apply exists_congr; intro s; apply and_congr_right; intro hs
      rw [← Int.cast_sub, ssrwPos_window_diff_as hleN w hs]
    rw [heq]
    have hete := ssrw_etemadi_maximal hM (show 0 ≤ η * Real.sqrt ((K * M : ℕ) : ℝ) by positivity)
    have hsq_eq : (η * Real.sqrt ((K * M : ℕ) : ℝ)) ^ 2 / (18 * (M : ℝ)) = η ^ 2 * (K : ℝ) / 18 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_mul]
      have hMne : (M : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hM)
      field_simp [hMne]
    rwa [hsq_eq] at hete
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  linarith only [hsum, show (K : ℝ) * (6 * Real.exp (-(η ^ 2 * (K : ℝ) / 18))) =
    6 * (K : ℝ) * Real.exp (-(η ^ 2 * (K : ℝ) / 18)) by ring]

/-- 1D Berry–Esseen slab bound for `ssrwPos N`:
`ℙ(a √N ≤ W_N ≤ b √N) ≤ (b - a) + 1201 / √N`. -/
private theorem ssrw_pos_slab_bound_as :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {a b : ℝ}, a ≤ b →
      ssrwProb N (fun w => a * Real.sqrt (N : ℝ) ≤ (ssrwPos N w : ℝ) ∧ (ssrwPos N w : ℝ) ≤ b * Real.sqrt (N : ℝ)) ≤
        (b - a) + C_s / Real.sqrt (N : ℝ) := by
  refine ⟨1201, by norm_num, fun {N} hN {a b} hab => ?_⟩
  have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hdisj : ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ b * Real.sqrt (N : ℝ)) =
      ssrwProb N (fun w => (ssrwPos N w : ℝ) < a * Real.sqrt (N : ℝ)) +
        ssrwProb N (fun w => a * Real.sqrt (N : ℝ) ≤ (ssrwPos N w : ℝ) ∧ (ssrwPos N w : ℝ) ≤ b * Real.sqrt (N : ℝ)) := by
    have hdu := ssrwProb_disjoint_union_as N
      (fun w => (ssrwPos N w : ℝ) < a * Real.sqrt (N : ℝ))
      (fun w => a * Real.sqrt (N : ℝ) ≤ (ssrwPos N w : ℝ) ∧ (ssrwPos N w : ℝ) ≤ b * Real.sqrt (N : ℝ))
      (fun w ⟨h1, h2, _⟩ => by linarith only [h1, h2])
    rw [← hdu]
    apply ssrwProb_congr; intro w; constructor
    · intro hb; by_cases ha : (ssrwPos N w : ℝ) < a * Real.sqrt (N : ℝ)
      · exact Or.inl ha
      · exact Or.inr ⟨not_lt.mp ha, hb⟩
    · rintro (ha | ⟨_, hb⟩)
      · exact le_of_lt (lt_of_lt_of_le ha (mul_le_mul_of_nonneg_right hab (le_of_lt hrt_pos)))
      · exact hb
  have h1 := (abs_le.mp (ssrw_berry_esseen hN b)).2
  have h2 := (abs_le.mp (ssrw_berry_esseen_lt hN a)).1
  have hlip := gaussianCDF_lip1_as b a
  rw [abs_of_nonneg (sub_nonneg.mpr (gaussianCDF_mono hab)), abs_of_nonneg (sub_nonneg.mpr hab)] at hlip
  linarith only [hdisj, h1, h2, hlip, show (1201 : ℝ) / Real.sqrt (N : ℝ) = 600 / Real.sqrt (N : ℝ) + 601 / Real.sqrt (N : ℝ) by ring]

/-- Running-maximum slab bound for `ssrw` via André's exact reflection + Berry–Esseen:
for `0 ≤ a ≤ b`, `ℙ(a √N ≤ max_{k ≤ N} W_k ≤ b √N) ≤ 2 (b - a) + C_m / √N`. -/
private theorem ssrw_max_slab_bound_as :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      ssrwProb N (fun w => (∃ k ≤ N, a * Real.sqrt (N : ℝ) ≤ (ssrwPos k w : ℝ)) ∧
        (∀ k ≤ N, (ssrwPos k w : ℝ) ≤ b * Real.sqrt (N : ℝ))) ≤
        2 * (b - a) + C_m / Real.sqrt (N : ℝ) := by
  obtain ⟨C_s, hCs_pos, hslab⟩ := ssrw_pos_slab_bound_as
  refine ⟨2 * C_s + 4, by positivity, fun {N} hN {a b} ha hab => ?_⟩
  have hrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  set h_lo : ℤ := (⌈a * Real.sqrt (N : ℝ)⌉₊ : ℤ)
  set h_hi : ℤ := (⌊b * Real.sqrt (N : ℝ)⌋₊ + 1 : ℤ)
  have hhlo_nn : 0 ≤ h_lo := Nat.cast_nonneg _
  have hhhi_nn : 0 ≤ h_hi := by dsimp only [h_hi]; omega
  have hlo_ge : a * Real.sqrt (N : ℝ) ≤ (h_lo : ℝ) := by exact_mod_cast Nat.le_ceil (a * Real.sqrt (N : ℝ))
  have hhi_gt : b * Real.sqrt (N : ℝ) < (h_hi : ℝ) := by
    dsimp only [h_hi]; push_cast; exact Nat.lt_floor_add_one (b * Real.sqrt (N : ℝ))
  have hlo_le_hi : h_lo ≤ h_hi := by
    have hR : (h_lo : ℝ) < (h_hi : ℝ) + 1 := by
      have h1 : (h_lo : ℝ) < a * Real.sqrt (N : ℝ) + 1 := by
        dsimp only [h_lo]; exact_mod_cast Nat.ceil_lt_add_one (mul_nonneg ha (le_of_lt hrt_pos))
      have h2 := mul_le_mul_of_nonneg_right hab (le_of_lt hrt_pos)
      linarith only [h1, h2, hhi_gt]
    have hZ : h_lo < h_hi + 1 := by exact_mod_cast hR
    omega
  have hsub : ssrwProb N (fun w => (∃ k ≤ N, a * Real.sqrt (N : ℝ) ≤ (ssrwPos k w : ℝ)) ∧
        (∀ k ≤ N, (ssrwPos k w : ℝ) ≤ b * Real.sqrt (N : ℝ))) ≤
      ssrwProb N (fun w => ∃ k ≤ N, h_lo ≤ ssrwPos k w) -
        ssrwProb N (fun w => ∃ k ≤ N, h_hi ≤ ssrwPos k w) := by
    have hdisj : ssrwProb N (fun w => ∃ k ≤ N, h_lo ≤ ssrwPos k w) =
        ssrwProb N (fun w => ∃ k ≤ N, h_hi ≤ ssrwPos k w) +
          ssrwProb N (fun w => (∃ k ≤ N, h_lo ≤ ssrwPos k w) ∧ ¬ ∃ k ≤ N, h_hi ≤ ssrwPos k w) := by
      have hdu := ssrwProb_disjoint_union_as N
        (fun w => ∃ k ≤ N, h_hi ≤ ssrwPos k w)
        (fun w => (∃ k ≤ N, h_lo ≤ ssrwPos k w) ∧ ¬ ∃ k ≤ N, h_hi ≤ ssrwPos k w)
        (fun w ⟨h1, _, h2⟩ => h2 h1)
      rw [← hdu]
      apply ssrwProb_congr; intro w; constructor
      · intro h; by_cases h2 : ∃ k ≤ N, h_hi ≤ ssrwPos k w
        · exact Or.inl h2
        · exact Or.inr ⟨h, h2⟩
      · rintro (⟨k, hk, hge⟩ | ⟨h, _⟩)
        · exact ⟨k, hk, le_trans hlo_le_hi hge⟩
        · exact h
    have hmono : ssrwProb N (fun w => (∃ k ≤ N, a * Real.sqrt (N : ℝ) ≤ (ssrwPos k w : ℝ)) ∧
          (∀ k ≤ N, (ssrwPos k w : ℝ) ≤ b * Real.sqrt (N : ℝ))) ≤
        ssrwProb N (fun w => (∃ k ≤ N, h_lo ≤ ssrwPos k w) ∧ ¬ ∃ k ≤ N, h_hi ≤ ssrwPos k w) := by
      apply ssrwProb_mono; intro w ⟨⟨k, hk, hka⟩, hkb⟩
      refine ⟨⟨k, hk, ?_⟩, ?_⟩
      · have hnn : 0 ≤ ssrwPos k w := by
          have : (0 : ℝ) ≤ (ssrwPos k w : ℝ) := le_trans (mul_nonneg ha (le_of_lt hrt_pos)) hka
          exact_mod_cast this
        have hnat : ⌈a * Real.sqrt (N : ℝ)⌉₊ ≤ (ssrwPos k w).toNat := by
          have h1 : a * Real.sqrt (N : ℝ) ≤ ((ssrwPos k w).toNat : ℝ) := by
            have hcast : ((ssrwPos k w).toNat : ℝ) = (ssrwPos k w : ℝ) := by
              have hZ : ((ssrwPos k w).toNat : ℤ) = ssrwPos k w := Int.toNat_of_nonneg hnn
              exact_mod_cast hZ
            rwa [hcast]
          exact Nat.ceil_le.mpr h1
        dsimp only [h_lo]; omega
      · rintro ⟨k', hk', hge⟩
        have hR : (h_hi : ℝ) ≤ (ssrwPos k' w : ℝ) := by exact_mod_cast hge
        linarith only [hkb k' hk', hhi_gt, hR]
    linarith only [hdisj, hmono]
  rw [ssrw_reflection_max_ge N hhlo_nn, ssrw_reflection_max_ge N hhhi_nn] at hsub
  have hd1 : ssrwProb N (fun w => h_lo ≤ ssrwPos N w) - ssrwProb N (fun w => h_hi ≤ ssrwPos N w) ≤
      ssrwProb N (fun w => ((h_lo : ℝ) / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) ≤ (ssrwPos N w : ℝ) ∧
        (ssrwPos N w : ℝ) ≤ ((h_hi : ℝ) / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)) := by
    have hdisj : ssrwProb N (fun w => h_lo ≤ ssrwPos N w) =
        ssrwProb N (fun w => h_hi ≤ ssrwPos N w) + ssrwProb N (fun w => h_lo ≤ ssrwPos N w ∧ ssrwPos N w < h_hi) := by
      have hdu := ssrwProb_disjoint_union_as N
        (fun w => h_hi ≤ ssrwPos N w) (fun w => h_lo ≤ ssrwPos N w ∧ ssrwPos N w < h_hi) (fun w ⟨h1, _, h2⟩ => by omega)
      rw [← hdu]
      apply ssrwProb_congr; intro w; omega
    have hm : ssrwProb N (fun w => h_lo ≤ ssrwPos N w ∧ ssrwPos N w < h_hi) ≤
        ssrwProb N (fun w => ((h_lo : ℝ) / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) ≤ (ssrwPos N w : ℝ) ∧
          (ssrwPos N w : ℝ) ≤ ((h_hi : ℝ) / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)) := by
      apply ssrwProb_mono; intro w ⟨h1, h2⟩
      rw [div_mul_cancel₀ _ (ne_of_gt hrt_pos), div_mul_cancel₀ _ (ne_of_gt hrt_pos)]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast le_of_lt h2⟩
    linarith only [hdisj, hm]
  have hd2 : ssrwProb N (fun w => h_lo < ssrwPos N w) - ssrwProb N (fun w => h_hi < ssrwPos N w) ≤
      ssrwProb N (fun w => ((h_lo : ℝ) / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) ≤ (ssrwPos N w : ℝ) ∧
        (ssrwPos N w : ℝ) ≤ ((h_hi : ℝ) / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)) := by
    have hdisj : ssrwProb N (fun w => h_lo < ssrwPos N w) =
        ssrwProb N (fun w => h_hi < ssrwPos N w) + ssrwProb N (fun w => h_lo < ssrwPos N w ∧ ssrwPos N w ≤ h_hi) := by
      have hdu := ssrwProb_disjoint_union_as N
        (fun w => h_hi < ssrwPos N w) (fun w => h_lo < ssrwPos N w ∧ ssrwPos N w ≤ h_hi) (fun w ⟨h1, _, h2⟩ => by omega)
      rw [← hdu]
      apply ssrwProb_congr; intro w; omega
    have hm : ssrwProb N (fun w => h_lo < ssrwPos N w ∧ ssrwPos N w ≤ h_hi) ≤
        ssrwProb N (fun w => ((h_lo : ℝ) / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) ≤ (ssrwPos N w : ℝ) ∧
          (ssrwPos N w : ℝ) ≤ ((h_hi : ℝ) / Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)) := by
      apply ssrwProb_mono; intro w ⟨h1, h2⟩
      rw [div_mul_cancel₀ _ (ne_of_gt hrt_pos), div_mul_cancel₀ _ (ne_of_gt hrt_pos)]
      exact ⟨by exact_mod_cast le_of_lt h1, by exact_mod_cast h2⟩
    linarith only [hdisj, hm]
  have hsl := hslab hN (div_le_div_of_nonneg_right (show (h_lo : ℝ) ≤ (h_hi : ℝ) by exact_mod_cast hlo_le_hi) (le_of_lt hrt_pos))
  have hgap : (h_hi : ℝ) / Real.sqrt (N : ℝ) - (h_lo : ℝ) / Real.sqrt (N : ℝ) ≤ (b - a) + 2 / Real.sqrt (N : ℝ) := by
    rw [← sub_div]
    have hhi_le : (h_hi : ℝ) ≤ b * Real.sqrt (N : ℝ) + 1 := by
      dsimp only [h_hi]; push_cast; linarith only [Nat.floor_le (mul_nonneg (le_trans ha hab) (le_of_lt hrt_pos))]
    have hnum : (h_hi : ℝ) - (h_lo : ℝ) ≤ (b - a) * Real.sqrt (N : ℝ) + 2 := by
      linarith only [hhi_le, hlo_ge, sub_mul b a (Real.sqrt (N : ℝ))]
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hrt_pos)
    rwa [add_div, mul_div_cancel_right₀ _ (ne_of_gt hrt_pos)] at hdiv
  linarith only [hsub, hd1, hd2, hsl, hgap,
    show (2 * C_s + 4) / Real.sqrt (N : ℝ) = 2 * (C_s / Real.sqrt (N : ℝ)) + 2 * (2 / Real.sqrt (N : ℝ)) by ring]

/-- Markov bound on the fraction of `K` grid points `W_{r (2d)}` falling in `[-η √N, η √N]`. -/
private theorem ssrw_near_zero_markov_as :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ {K d : ℕ}, 1 ≤ K → 1 ≤ d → ∀ {η γ : ℝ}, 0 < η → 0 < γ →
      ssrwProb (K * (2 * d)) (fun w => γ * (K : ℝ) <
        (((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt ((K * (2 * d) : ℕ) : ℝ))).card : ℝ)) ≤
        (4 * η + C_m / Real.sqrt (d : ℝ)) / γ := by
  obtain ⟨C_s, hCs_pos, hslab⟩ := ssrw_pos_slab_bound_as
  refine ⟨2 * C_s, by positivity, fun {K d} hK hd {η γ} hη hγ => ?_⟩
  set N : ℕ := K * (2 * d)
  set F : (Fin N → Bool) → ℝ := fun w =>
    (((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card : ℝ)
  have hmarkov : γ * (K : ℝ) * ssrwProb N (fun w => γ * (K : ℝ) < F w) ≤ ssrwExp N F := by
    rw [← ssrwExp_indicator]
    unfold ssrwExp
    rw [← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum; intro w _
    split_ifs with hlt
    · rw [mul_one]; exact le_of_lt hlt
    · rw [mul_zero]; exact Nat.cast_nonneg _
  have hexp_eq : ssrwExp N F = ∑ r ∈ Finset.Icc 1 K,
      ssrwProb N (fun w => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ)) := by
    have hF_sum : ∀ w : Fin N → Bool, F w = ∑ r ∈ Finset.Icc 1 K,
        if |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ) then (1 : ℝ) else 0 := fun w => by
      dsimp only [F]; rw [Finset.sum_boole]
    unfold ssrwExp
    simp_rw [hF_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    apply Finset.sum_congr rfl; intro r _
    exact ssrwExp_indicator N _
  have hterm : ∀ r ∈ Finset.Icc 1 K,
      ssrwProb N (fun w => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ)) ≤
        2 * η * Real.sqrt (K : ℝ) * (1 / Real.sqrt (r : ℝ)) + C_s / Real.sqrt (d : ℝ) := by
    intro r hr; rcases Finset.mem_Icc.mp hr with ⟨hr1, hrK⟩
    have hleN : 0 + r * (2 * d) ≤ N := by dsimp only [N]; nlinarith
    have hproj : ssrwProb N (fun w => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ)) =
        ssrwProb (r * (2 * d)) (fun w' => |(ssrwPos (r * (2 * d)) w' : ℝ)| ≤ η * Real.sqrt (N : ℝ)) := by
      rw [← ssrwProb_shift_window_as hleN (fun w' => |(ssrwPos (r * (2 * d)) w' : ℝ)| ≤ η * Real.sqrt (N : ℝ))]
      apply ssrwProb_congr; intro w
      have hdiff := ssrwPos_window_diff_as hleN w (le_rfl : r * (2 * d) ≤ r * (2 * d))
      rw [zero_add, ssrwPos_zero, sub_zero] at hdiff
      rw [hdiff]
    rw [hproj]
    have hrt_r : 0 < Real.sqrt ((r * (2 * d) : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    set t : ℝ := η * Real.sqrt (N : ℝ) / Real.sqrt ((r * (2 * d) : ℕ) : ℝ)
    have ht_nn : 0 ≤ t := by positivity
    have heq_slab : ssrwProb (r * (2 * d)) (fun w' => |(ssrwPos (r * (2 * d)) w' : ℝ)| ≤ η * Real.sqrt (N : ℝ)) =
        ssrwProb (r * (2 * d)) (fun w' => (-t) * Real.sqrt ((r * (2 * d) : ℕ) : ℝ) ≤ (ssrwPos (r * (2 * d)) w' : ℝ) ∧
          (ssrwPos (r * (2 * d)) w' : ℝ) ≤ t * Real.sqrt ((r * (2 * d) : ℕ) : ℝ)) := by
      apply ssrwProb_congr; intro w'
      rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hrt_r), abs_le]
    rw [heq_slab]
    have hsl := hslab (show 1 ≤ r * (2 * d) by nlinarith) (show -t ≤ t by linarith only [ht_nn])
    have ht_eq : t - -t = 2 * η * Real.sqrt (K : ℝ) * (1 / Real.sqrt (r : ℝ)) := by
      dsimp only [t, N]; push_cast
      rw [Real.sqrt_mul (Nat.cast_nonneg K), Real.sqrt_mul (Nat.cast_nonneg r)]
      have hne1 : Real.sqrt (r : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr1))
      have hne2 : Real.sqrt (2 * (d : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      field_simp [hne1, hne2]; ring
    have hCs_le : C_s / Real.sqrt ((r * (2 * d) : ℕ) : ℝ) ≤ C_s / Real.sqrt (d : ℝ) := by
      apply div_le_div_of_nonneg_left (le_of_lt hCs_pos) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show d ≤ r * (2 * d) by nlinarith))
    linarith only [hsl, ht_eq, hCs_le]
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    show K + 1 - 1 = K by omega] at hsum
  have hinv := sum_inv_sqrt_le_two_sqrt_as K
  have hterm1 : 2 * η * Real.sqrt (K : ℝ) * (∑ r ∈ Finset.Icc 1 K, 1 / Real.sqrt (r : ℝ)) ≤ 4 * η * (K : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 2 * η * Real.sqrt (K : ℝ) by positivity)
    refine le_trans hm (le_of_eq ?_)
    calc 2 * η * Real.sqrt (K : ℝ) * (2 * Real.sqrt (K : ℝ))
        = 4 * η * (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) := by ring
      _ = 4 * η * (K : ℝ) := by rw [Real.mul_self_sqrt (Nat.cast_nonneg K)]
  have hexp_bd : ssrwExp N F ≤ (4 * η + 2 * C_s / Real.sqrt (d : ℝ)) * (K : ℝ) := by
    rw [hexp_eq]
    have hnn : 0 ≤ C_s / Real.sqrt (d : ℝ) * (K : ℝ) := by positivity
    linarith only [hsum, hterm1, hnn,
      show (K : ℝ) * (C_s / Real.sqrt (d : ℝ)) = C_s / Real.sqrt (d : ℝ) * (K : ℝ) by ring,
      show (4 * η + 2 * C_s / Real.sqrt (d : ℝ)) * (K : ℝ) = 4 * η * (K : ℝ) + 2 * (C_s / Real.sqrt (d : ℝ) * (K : ℝ)) by ring]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [le_div_iff₀ hγ]
  have h1 : γ * (K : ℝ) * ssrwProb N (fun w => γ * (K : ℝ) < F w) ≤ (4 * η + 2 * C_s / Real.sqrt (d : ℝ)) * (K : ℝ) :=
    le_trans hmarkov hexp_bd
  have h2 : ssrwProb N (fun w => γ * (K : ℝ) < F w) * γ * (K : ℝ) ≤ (4 * η + 2 * C_s / Real.sqrt (d : ℝ)) * (K : ℝ) := by
    linarith only [h1, show γ * (K : ℝ) * ssrwProb N (fun w => γ * (K : ℝ) < F w) =
      ssrwProb N (fun w => γ * (K : ℝ) < F w) * γ * (K : ℝ) by ring]
  exact le_of_mul_le_mul_right h2 hK_pos

/-! #### Continuity of `(2 / π) arcsin(√u)` on `(0, 1)` -/

private theorem arcsin_sqrt_continuous_at_as {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ γ < min u (1 - u) / 4 ∧
      (2 / Real.pi) * Real.arcsin (Real.sqrt (u + 3 * γ)) - (2 / Real.pi) * Real.arcsin (Real.sqrt u) < ε ∧
      (2 / Real.pi) * Real.arcsin (Real.sqrt u) - (2 / Real.pi) * Real.arcsin (Real.sqrt (u - 3 * γ)) < ε := by
  have hcont : ContinuousAt (fun t => (2 / Real.pi) * Real.arcsin (Real.sqrt t)) u :=
    ((Real.continuous_arcsin.comp Real.continuous_sqrt).const_mul (2 / Real.pi)).continuousAt
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  set γ : ℝ := min (min u (1 - u) / 8) (ρ / 4)
  have hγ_pos : 0 < γ := lt_min (by have := lt_min hu0 (sub_pos.mpr hu1); positivity) (by positivity)
  have hγ_lt : γ < min u (1 - u) / 4 := lt_of_le_of_lt (min_le_left _ _) (by have := lt_min hu0 (sub_pos.mpr hu1); linarith only [this])
  have h3γ_lt : 3 * γ < ρ := by have : γ ≤ ρ / 4 := min_le_right _ _; linarith only [this, hρ_pos]
  have h1 := hρ (show dist (u + 3 * γ) u < ρ by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; exact h3γ_lt)
  have h2 := hρ (show dist (u - 3 * γ) u < ρ by rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]; exact h3γ_lt)
  rw [Real.dist_eq] at h1 h2
  exact ⟨γ, hγ_pos, hγ_lt, (abs_lt.mp h1).2, by linarith only [(abs_lt.mp h2).1]⟩

/-! #### Three Master Fixed-`K` `syrGridProb` ↔ `(2 / π) arcsin(√u)` Bridge Theorems -/

/-- **Master Grid Bridge 1 (First Arcsine — Occupation Time)**:
For every `0 < u < 1` and `ε > 0`, there exist `γ, η > 0` and `K₀ ≥ 1` such that for EVERY `K ≥ K₀`,
eventually in `d`, the shifted `K`-grid Syracuse occupation-time probabilities sandwich `(2 / π) arcsin(√u)` within `ε`. -/
private theorem syrGrid_first_arcsine_bounds_as {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ η : ℝ), 0 < γ ∧ γ < min u (1 - u) / 4 ∧ 0 < η ∧
      ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ {K : ℕ}, K₀ ≤ K →
        ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ {d : ℕ}, d₀ ≤ d →
          let N := K * (2 * d)
          let j_lo := ⌊(u - γ) * (K : ℝ)⌋₊
          let j_hi := ⌈(u + γ) * (K : ℝ)⌉₊
          syrGridProb K d (fun xs => ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (xs.take r).sum)).card ≤ j_hi) ≤
            (2 / Real.pi) * Real.arcsin (Real.sqrt u) + ε ∧
          (2 / Real.pi) * Real.arcsin (Real.sqrt u) - ε ≤
            syrGridProb K d (fun xs => ((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) < (xs.take r).sum)).card ≤ j_lo) := by
  obtain ⟨γ, hγ_pos, hγ_lt, hcont_hi, hcont_lo⟩ := arcsin_sqrt_continuous_at_as hu0 hu1 (show 0 < ε / 4 by positivity)
  have hu_hi_lt1 : u + 3 * γ < 1 := by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_right u (1 - u)) (by norm_num)); linarith only [this, hu1]
  have hu_lo_pos : 0 < u - 3 * γ := by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left u (1 - u)) (by norm_num)); linarith only [this, hu0]
  obtain ⟨C_L, hCL_pos, hLind⟩ := lindeberg_coord_interval_swap
  obtain ⟨C_m, hCm_pos, hMarkov⟩ := ssrw_near_zero_markov_as
  set η : ℝ := γ * ε / 64
  have hη_pos : 0 < η := by positivity
  set α : ℝ := η ^ 2 / 18
  have hα_pos : 0 < α := by positivity
  set K₀ : ℕ := max (⌈4 / γ⌉₊ + 4) (⌈96 / (α ^ 2 * ε)⌉₊ + 4)
  refine ⟨γ, η, hγ_pos, hγ_lt, hη_pos, K₀, by omega, fun {K} hK => ?_⟩
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK_gt_γ : 4 / γ < (K : ℝ) := by
    have h1 : ⌈4 / γ⌉₊ + 4 ≤ K := le_trans (le_max_left _ _) hK
    have h2 := Nat.le_ceil (4 / γ)
    have h3 : (⌈4 / γ⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast h1
    linarith only [h2, h3]
  have hosc_lt : 6 * (K : ℝ) * Real.exp (-(η ^ 2 * (K : ℝ) / 18)) < ε / 8 := by
    have h1 := exp_neg_le_two_div_sq_as (mul_pos hα_pos hK_pos)
    have h2 : η ^ 2 * (K : ℝ) / 18 = α * (K : ℝ) := by dsimp only [α]; ring
    rw [h2]
    have hK_gt : 96 / (α ^ 2 * ε) < (K : ℝ) := by
      have hle : ⌈96 / (α ^ 2 * ε)⌉₊ + 4 ≤ K := le_trans (le_max_right _ _) hK
      have hc := Nat.le_ceil (96 / (α ^ 2 * ε))
      have hR : (⌈96 / (α ^ 2 * ε)⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast hle
      linarith only [hc, hR]
    have h3 : 6 * (K : ℝ) * (2 / (α * (K : ℝ)) ^ 2) = 12 / (α ^ 2 * (K : ℝ)) := by
      field_simp [ne_of_gt hα_pos, ne_of_gt hK_pos]; ring
    have h4 : 12 / (α ^ 2 * (K : ℝ)) < ε / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hm := (div_lt_iff₀ (show 0 < α ^ 2 * ε by positivity)).mp hK_gt
      linarith only [hm, show ε * (α ^ 2 * (K : ℝ)) = (K : ℝ) * (α ^ 2 * ε) by ring]
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 * (K : ℝ) by positivity)
    linarith only [hm, h3, h4]
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp (tendsto_discreteArcsineCDF (show 0 ≤ u + 3 * γ by linarith only [hu0, hγ_pos]) (le_of_lt hu_hi_lt1))) (ε / 8) (by positivity)
  obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp (tendsto_discreteArcsineCDF (le_of_lt hu_lo_pos) (show u - 3 * γ ≤ 1 by linarith only [hu1, hγ_pos]))) (ε / 8) (by positivity)
  set d₀ : ℕ := max (max (R₁ + 1) (R₂ + 1)) (max (⌈(8 * C_L * (K : ℝ) / ε) ^ 2⌉₊ + 2) (⌈(16 * C_m / (γ * ε)) ^ 2⌉₊ + 2))
  refine ⟨d₀, by omega, fun {d} hd => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  set N : ℕ := K * (2 * d)
  set R : ℕ := K * d
  have hN_eq : N = 2 * R := by dsimp only [N, R]; ring
  set j_lo : ℕ := ⌊(u - γ) * (K : ℝ)⌋₊
  set j_hi : ℕ := ⌈(u + γ) * (K : ℝ)⌉₊
  have hLind_lt : C_L * (K : ℝ) / Real.sqrt (d : ℝ) < ε / 8 := by
    have h1 : (8 * C_L * (K : ℝ) / ε) ^ 2 < (d : ℝ) := by
      have hle : ⌈(8 * C_L * (K : ℝ) / ε) ^ 2⌉₊ + 2 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
      have hc := Nat.le_ceil ((8 * C_L * (K : ℝ) / ε) ^ 2)
      have hR : (⌈(8 * C_L * (K : ℝ) / ε) ^ 2⌉₊ : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hle
      linarith only [hc, hR]
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    rw [Real.sqrt_sq (by positivity)] at h2
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hd_pos) (by norm_num)]
    have hm := (div_lt_iff₀ hε).mp h2
    linarith only [hm, show ε * Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) * ε by ring]
  have hMarkov_lt : (4 * η + C_m / Real.sqrt (d : ℝ)) / γ < ε / 8 := by
    have h1 : (16 * C_m / (γ * ε)) ^ 2 < (d : ℝ) := by
      have hle : ⌈(16 * C_m / (γ * ε)) ^ 2⌉₊ + 2 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
      have hc := Nat.le_ceil ((16 * C_m / (γ * ε)) ^ 2)
      have hR : (⌈(16 * C_m / (γ * ε)) ^ 2⌉₊ : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hle
      linarith only [hc, hR]
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    rw [Real.sqrt_sq (by positivity)] at h2
    have hCm_lt : C_m / Real.sqrt (d : ℝ) < γ * ε / 16 := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hd_pos) (by norm_num)]
      have hm := (div_lt_iff₀ (mul_pos hγ_pos hε)).mp h2
      linarith only [hm, show γ * ε * Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) * (γ * ε) by ring]
    rw [div_lt_iff₀ hγ_pos]; dsimp only [η]; linarith only [hCm_lt, mul_pos hγ_pos hε]
  have hR_ge1 : R₁ ≤ R := by
    have : R₁ + 1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
    exact le_trans (by omega : R₁ ≤ d) (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right d hK1))
  have hR_ge2 : R₂ ≤ R := by
    have : R₂ + 1 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
    exact le_trans (by omega : R₂ ≤ d) (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right d hK1))
  -- Key deterministic block comparison on `ssrw`: if `ω_{2d}(w) < η √N`, then:
  -- on block `r` (`0 ≤ r < K`), edges in `[r*(2d), (r+1)*(2d))`:
  -- (a) `W_{(r+1)(2d)} > η √N` ⇒ ALL `2d` edges are positive!
  -- (b) `W_{(r+1)(2d)} < -η √N` ⇒ ZERO of the `2d` edges are positive!
  have hedge_block : ∀ (w : Fin N → Bool),
      (¬ ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) →
      (2 * d) * (((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card) - 2 * d ≤
        ssrwPosEdgeCount w ∧
      ssrwPosEdgeCount w ≤
        (2 * d) * (((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) ≤ (ssrwPos (r * (2 * d)) w : ℝ))).card) + 2 * d := by
    intro w hgood; push Not at hgood
    -- Actually, look at block `r` (`1 ≤ r < K`): edges `i ∈ [r*(2d), (r+1)*(2d))` all start near `W_{r*(2d)}`!
    -- For every `i ∈ [r*(2d), (r+1)*(2d))`, `|W_i - W_{r*(2d)}| < η √N` AND `|W_{i+1} - W_{r*(2d)}| < η √N`!
    -- Wait: block `r = 0` has only `2d` edges (`≤ 2d`), so ignoring `r = 0` shifts `ssrwPosEdgeCount w` by at most `2d`!
    have hblk_pos : ∀ r, 1 ≤ r → r < K → η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ) →
        ∀ s < 2 * d, 0 < ssrwPos (r * (2 * d) + s) w ∨ 0 < ssrwPos (r * (2 * d) + s + 1) w := by
      intro r _ hrK hgt s hs
      left
      have hosc := hgood r hrK s (le_of_lt hs)
      have hlow := (abs_lt.mp hosc).1
      have hR : (0 : ℝ) < (ssrwPos (r * (2 * d) + s) w : ℝ) := by linarith only [hgt, hlow]
      exact_mod_cast hR
    have hblk_neg : ∀ r, 1 ≤ r → r < K → (ssrwPos (r * (2 * d)) w : ℝ) < -(η * Real.sqrt (N : ℝ)) →
        ∀ s < 2 * d, ¬ (0 < ssrwPos (r * (2 * d) + s) w ∨ 0 < ssrwPos (r * (2 * d) + s + 1) w) := by
      intro r _ hrK hlt s hs
      have hosc1 := (abs_lt.mp (hgood r hrK s (le_of_lt hs))).2
      have hosc2 := (abs_lt.mp (hgood r hrK (s + 1) (by omega))).2
      have hR1 : (ssrwPos (r * (2 * d) + s) w : ℝ) < 0 := by linarith only [hlt, hosc1]
      have hR2 : (ssrwPos (r * (2 * d) + s + 1) w : ℝ) < 0 := by
        rw [show r * (2 * d) + s + 1 = r * (2 * d) + (s + 1) by omega]; linarith only [hlt, hosc2]
      have hZ1 : ssrwPos (r * (2 * d) + s) w < 0 := by exact_mod_cast hR1
      have hZ2 : ssrwPos (r * (2 * d) + s + 1) w < 0 := by exact_mod_cast hR2
      omega
    set S_pos : Finset ℕ := (Finset.Icc 1 (K - 1)).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))
    set S_nneg : Finset ℕ := (Finset.Icc 1 (K - 1)).filter (fun r => -(η * Real.sqrt (N : ℝ)) ≤ (ssrwPos (r * (2 * d)) w : ℝ))
    constructor
    · -- Lower bound: `((Icc 1 K).filter ...).card ≤ S_pos.card + 1`, and `S_pos` contributes `(2*d) * S_pos.card` positive edges!
      have hsub_idx : ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card ≤ S_pos.card + 1 := by
        have hsub : (Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ)) ⊆
            insert K S_pos := fun r hr => by
          rcases Finset.mem_filter.mp hr with ⟨hrIcc, hgt⟩
          rcases Finset.mem_Icc.mp hrIcc with ⟨hr1, hrK⟩
          by_cases hEq : r = K
          · exact Finset.mem_insert.mpr (Or.inl hEq)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, by omega⟩, hgt⟩))
        exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le K S_pos)
      have hbi_sub : S_pos.biUnion (fun r => (Finset.range (2 * d)).image (fun s => r * (2 * d) + s)) ⊆
          (Finset.range N).filter (fun i => 0 < ssrwPos i w ∨ 0 < ssrwPos (i + 1) w) := by
        intro i hi
        rcases Finset.mem_biUnion.mp hi with ⟨r, hr, hir⟩
        rcases Finset.mem_image.mp hir with ⟨s, hs, rfl⟩
        rcases Finset.mem_filter.mp hr with ⟨hrIcc, hgt⟩
        rcases Finset.mem_Icc.mp hrIcc with ⟨hr1, hrK⟩
        have hs' : s < 2 * d := Finset.mem_range.mp hs
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hblk_pos r hr1 (by omega) hgt s hs'⟩
        have hr_lt : r + 1 ≤ K := by omega
        calc r * (2 * d) + s < r * (2 * d) + 2 * d := by omega
          _ = (r + 1) * (2 * d) := by ring
          _ ≤ K * (2 * d) := Nat.mul_le_mul_right _ hr_lt
      have hpair : Set.PairwiseDisjoint (↑S_pos : Set ℕ) (fun r => (Finset.range (2 * d)).image (fun s => r * (2 * d) + s)) := by
        intro r₁ _ r₂ _ hne; show Disjoint _ _
        rw [Finset.disjoint_left]; intro i h1 h2
        rcases Finset.mem_image.mp h1 with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨s₂, hs₂, heq⟩
        have := Finset.mem_range.mp hs₁; have := Finset.mem_range.mp hs₂
        have : r₁ = r₂ := by
          have hd_pos_nat : 0 < 2 * d := by omega
          have hq1 : (r₁ * (2 * d) + s₁) / (2 * d) = r₁ := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd_pos_nat, Nat.div_eq_of_lt (by omega), zero_add]
          have hq2 : (r₂ * (2 * d) + s₂) / (2 * d) = r₂ := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd_pos_nat, Nat.div_eq_of_lt (by omega), zero_add]
          rw [← hq1, ← heq, hq2]
        exact hne this
      have hcard_bi : (S_pos.biUnion (fun r => (Finset.range (2 * d)).image (fun s => r * (2 * d) + s))).card =
          2 * d * S_pos.card := by
        rw [Finset.card_biUnion hpair]
        have heach : ∀ r ∈ S_pos, ((Finset.range (2 * d)).image (fun s => r * (2 * d) + s)).card = 2 * d := fun r _ => by
          rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hge := le_trans (le_of_eq hcard_bi.symm) (Finset.card_le_card hbi_sub)
      unfold ssrwPosEdgeCount
      have hmul : 2 * d * ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card ≤
          2 * d * (S_pos.card + 1) := Nat.mul_le_mul_left _ hsub_idx
      have hdist : 2 * d * (S_pos.card + 1) = 2 * d * S_pos.card + 2 * d := by ring
      omega
    · -- Upper bound: every positive edge is EITHER in block `0` (`< 2d`) OR in block `r ∈ S_nneg`!
      have hsub_all : (Finset.range N).filter (fun i => 0 < ssrwPos i w ∨ 0 < ssrwPos (i + 1) w) ⊆
          Finset.range (2 * d) ∪ S_nneg.biUnion (fun r => (Finset.range (2 * d)).image (fun s => r * (2 * d) + s)) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiN, hpos⟩
        have hiN' : i < K * (2 * d) := Finset.mem_range.mp hiN
        by_cases hi0 : i < 2 * d
        · exact Finset.mem_union_left _ (Finset.mem_range.mpr hi0)
        · apply Finset.mem_union_right
          set r : ℕ := i / (2 * d)
          set s : ℕ := i % (2 * d)
          have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hi0) (by omega)
          have hrK : r < K := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hiN')
          have hs : s < 2 * d := Nat.mod_lt i (by omega)
          have hi_eq : r * (2 * d) + s = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i (2 * d)
          have hr_nneg : -(η * Real.sqrt (N : ℝ)) ≤ (ssrwPos (r * (2 * d)) w : ℝ) := by
            by_contra hlt; push Not at hlt
            exact hblk_neg r hr1 hrK hlt s hs (by rwa [hi_eq])
          exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, by omega⟩, hr_nneg⟩,
            Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, hi_eq⟩⟩
      have hcard_le : ssrwPosEdgeCount w ≤ 2 * d + 2 * d * S_nneg.card := by
        unfold ssrwPosEdgeCount
        refine le_trans (Finset.card_le_card hsub_all) (le_trans (Finset.card_union_le _ _) ?_)
        rw [Finset.card_range]; apply Nat.add_le_add_left
        refine le_trans Finset.card_biUnion_le ?_
        have hle_each : ∀ r ∈ S_nneg, ((Finset.range (2 * d)).image (fun s => r * (2 * d) + s)).card ≤ 2 * d := fun r _ =>
          le_trans Finset.card_image_le (by rw [Finset.card_range])
        have hs := Finset.sum_le_sum hle_each
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm S_nneg.card (2 * d)] at hs; exact hs
      have hSnneg_le : S_nneg.card ≤ ((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) ≤ (ssrwPos (r * (2 * d)) w : ℝ))).card :=
        Finset.card_le_card fun r hr => Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2; omega⟩,
            (Finset.mem_filter.mp hr).2⟩
      have hmul := Nat.mul_le_mul_left (2 * d) hSnneg_le
      omega
  -- Now prove both inequalities via `lindeberg_coord_interval_swap` + `hedge_block` + `ssrw_first_arcsine_exact`!
  constructor
  · -- Upper bound: `syrGridProb (occ > η ≤ j_hi) ≤ (2/π) arcsin(√u) + ε`!
    have hsw := (abs_le.mp (hLind hK1 hd1 (isCoordInterval_occTime K j_hi (η * Real.sqrt (N : ℝ))))).2
    have hssrw_le : ssrwGridProb K d (fun xs => ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (xs.take r).sum)).card ≤ j_hi) ≤
        ssrwProb N (fun w => ssrwPosEdgeCount w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊) +
        ssrwProb N (fun w => ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) +
        ssrwProb N (fun w => γ * (K : ℝ) < (((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card : ℝ)) := by
      unfold ssrwGridProb
      have hmono : ssrwProb N (fun w => ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < ((ssrwBlocks K (2 * d) w).take r).sum)).card ≤ j_hi) ≤
          ssrwProb N (fun w => (ssrwPosEdgeCount w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊ ∨
            (∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|)) ∨
            γ * (K : ℝ) < (((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card : ℝ)) := by
        apply ssrwProb_mono; intro w hocc
        by_cases hbad1 : ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
        · exact Or.inl (Or.inr hbad1)
        · by_cases hbad2 : γ * (K : ℝ) < (((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card : ℝ)
          · exact Or.inr hbad2
          · left; left; push Not at hbad2
            have hcnt_eq : ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < ((ssrwBlocks K (2 * d) w).take r).sum)).card =
                ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card := by
              congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_Icc]
              constructor <;> rintro ⟨⟨h1, h2⟩, hlt⟩ <;> exact ⟨⟨h1, h2⟩, by simpa [ssrwBlocks_take_sum w h2] using hlt⟩
            rw [hcnt_eq] at hocc
            have hnneg_split : ((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) ≤ (ssrwPos (r * (2 * d)) w : ℝ))).card ≤
                ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card +
                ((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card := by
              have hsub : (Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) ≤ (ssrwPos (r * (2 * d)) w : ℝ)) ⊆
                  (Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ)) ∪
                  (Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ)) := fun r hr => by
                rcases Finset.mem_filter.mp hr with ⟨hrI, hge⟩
                by_cases hgt : η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ)
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrI, hgt⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrI, abs_le.mpr ⟨hge, not_lt.mp hgt⟩⟩)
              exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
            have hedge := (hedge_block w hbad1).2
            have hjhi_lt : (j_hi : ℝ) < (u + γ) * (K : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
            have hγK_gt : 4 < γ * (K : ℝ) := by
              have := (div_lt_iff₀ hγ_pos).mp hK_gt_γ; linarith only [this, mul_comm (K : ℝ) γ]
            have htot_R : ((ssrwPosEdgeCount w : ℕ) : ℝ) < 2 * (((u + 3 * γ) * (R : ℝ) - 1) + 1) := by
              have h1 : (ssrwPosEdgeCount w : ℝ) ≤ 2 * (d : ℝ) * (((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) ≤ (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) + 2 * (d : ℝ) := by
                exact_mod_cast hedge
              have h2 : (((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) ≤ (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) ≤
                  (j_hi : ℝ) + γ * (K : ℝ) := by
                have hcast : (((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) ≤ (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) ≤
                    (((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) +
                    (((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card : ℝ) := by exact_mod_cast hnneg_split
                have hoccR : (((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) ≤ (j_hi : ℝ) := Nat.cast_le.mpr hocc
                linarith only [hcast, hoccR, hbad2]
              have h3 : (j_hi : ℝ) + γ * (K : ℝ) + 1 < (u + 3 * γ) * (K : ℝ) - 1 := by
                linarith only [hjhi_lt, hγK_gt]
              have hmul := mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < 2 * (d : ℝ) by positivity)
              have hR_cast : (R : ℝ) = (K : ℝ) * (d : ℝ) := by dsimp only [R]; push_cast; rfl
              have h2d1 : 2 * (d : ℝ) * ((j_hi : ℝ) + γ * (K : ℝ)) + 2 * (d : ℝ) = 2 * (d : ℝ) * ((j_hi : ℝ) + γ * (K : ℝ) + 1) := by ring
              have h2d2 : 2 * (d : ℝ) * ((u + 3 * γ) * (K : ℝ) - 1) ≤ 2 * ((u + 3 * γ) * (R : ℝ)) := by
                rw [hR_cast]; nlinarith only [hd_pos]
              have hm2 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity)
              linarith only [h1, hm2, h2d1, hmul, h2d2]
            have hfl_gt : (u + 3 * γ) * (R : ℝ) - 1 < (⌊(u + 3 * γ) * (R : ℝ)⌋₊ : ℝ) := by
              have := Nat.lt_floor_add_one ((u + 3 * γ) * (R : ℝ)); linarith only [this]
            -- Wait: we need `ssrwPosEdgeCount w ≤ 2 * ⌊(u + 3γ) R⌋`! Since `h3` had `- 1` on `K`, `2d * ((u + 3γ) K - 1) = 2(u + 3γ) R - 2d ≤ 2(u + 3γ) R - 2 < 2 ⌊(u + 3γ) R⌋`!
            have htot_R' : (ssrwPosEdgeCount w : ℝ) < 2 * (⌊(u + 3 * γ) * (R : ℝ)⌋₊ : ℝ) := by
              have h1 : (ssrwPosEdgeCount w : ℝ) ≤ 2 * (d : ℝ) * (((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) ≤ (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) + 2 * (d : ℝ) := by exact_mod_cast hedge
              have h2 : (((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) ≤ (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) ≤ (j_hi : ℝ) + γ * (K : ℝ) := by
                have hcast : (((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) ≤ (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) ≤
                    (((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) +
                    (((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card : ℝ) := by exact_mod_cast hnneg_split
                have hoccR : (((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) ≤ (j_hi : ℝ) := Nat.cast_le.mpr hocc
                linarith only [hcast, hoccR, hbad2]
              have h3 : (j_hi : ℝ) + γ * (K : ℝ) + 1 < (u + 3 * γ) * (K : ℝ) - 1 := by linarith only [hjhi_lt, hγK_gt]
              have hmul := mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < 2 * (d : ℝ) by positivity)
              have hm2 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity)
              have hR_cast : (R : ℝ) = (K : ℝ) * (d : ℝ) := by dsimp only [R]; push_cast; rfl
              have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
              have h2d_eq : 2 * (d : ℝ) * ((u + 3 * γ) * (K : ℝ) - 1) = 2 * ((u + 3 * γ) * (R : ℝ)) - 2 * (d : ℝ) := by rw [hR_cast]; ring
              linarith only [h1, hm2, hmul, h2d_eq, hfl_gt, hd_ge1,
                show 2 * (d : ℝ) * ((j_hi : ℝ) + γ * (K : ℝ)) + 2 * (d : ℝ) = 2 * (d : ℝ) * ((j_hi : ℝ) + γ * (K : ℝ) + 1) by ring]
            have hnat : ssrwPosEdgeCount w < 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊ := by exact_mod_cast htot_R'
            omega
      have hu1' := ssrwProb_union_le N
        (fun w => ssrwPosEdgeCount w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊ ∨
          ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|)
        (fun w => γ * (K : ℝ) < (((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card : ℝ))
      have hu2' := ssrwProb_union_le N (fun w => ssrwPosEdgeCount w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊)
        (fun w => ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|)
      linarith only [hmono, hu1', hu2']
    have hfeller : ssrwProb N (fun w => ssrwPosEdgeCount w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊) =
        discreteArcsineCDF R ⌊(u + 3 * γ) * (R : ℝ)⌋₊ := by
      have hcast : ssrwProb N (fun w => ssrwPosEdgeCount w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊) =
          ssrwProb (2 * R) (fun w => ssrwPosEdgeCount w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊) := by
        rw [← ssrwProb_cast_eq_as hN_eq]
        exact ssrwProb_congr _ fun w => by rw [ssrwPosEdgeCount_cast_as hN_eq w]
      rw [hcast, ssrw_first_arcsine_exact R _ (Nat.floor_le_of_le (by nlinarith only [hu_hi_lt1, show (0 : ℝ) ≤ (R : ℝ) by positivity]))]
    have hlim1 := (abs_lt.mp (by have := hR₁ R hR_ge1; rwa [Real.dist_eq] at this)).2
    have hosc_bd : ssrwProb N (fun w => ∃ r < K, ∃ s ≤ 2 * d,
          η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) ≤
        6 * (K : ℝ) * Real.exp (-(η ^ 2 * (K : ℝ) / 18)) := ssrw_block_osc_bound_as hK1 (show 1 ≤ 2 * d by omega) hη_pos
    have hmk_bd : ssrwProb N (fun w => γ * (K : ℝ) <
          (((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card : ℝ)) ≤
        (4 * η + C_m / Real.sqrt (d : ℝ)) / γ := hMarkov hK1 hd1 hη_pos hγ_pos
    have hgoal : syrGridProb K d (fun xs => ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (xs.take r).sum)).card ≤ j_hi) ≤
        (2 / Real.pi) * Real.arcsin (Real.sqrt u) + ε := by
      linarith only [hsw, hLind_lt, hssrw_le, hfeller, hlim1, hcont_hi, hosc_bd, hosc_lt, hmk_bd, hMarkov_lt, hε]
    exact hgoal
  · -- Lower bound: `(2/π) arcsin(√u) - ε ≤ syrGridProb (occ > -η ≤ j_lo)`!
    have hsw := (abs_le.mp (hLind hK1 hd1 (isCoordInterval_occTime K j_lo (-(η * Real.sqrt (N : ℝ)))))).1
    have hssrw_ge : ssrwProb N (fun w => ssrwPosEdgeCount w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) ≤
        ssrwGridProb K d (fun xs => ((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) < (xs.take r).sum)).card ≤ j_lo) +
        ssrwProb N (fun w => ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) +
        ssrwProb N (fun w => γ * (K : ℝ) < (((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card : ℝ)) := by
      unfold ssrwGridProb
      have hmono : ssrwProb N (fun w => ssrwPosEdgeCount w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) ≤
          ssrwProb N (fun w => (((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) < ((ssrwBlocks K (2 * d) w).take r).sum)).card ≤ j_lo ∨
            (∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|)) ∨
            γ * (K : ℝ) < (((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card : ℝ)) := by
        apply ssrwProb_mono; intro w hedge_le
        by_cases hbad1 : ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
        · exact Or.inl (Or.inr hbad1)
        · by_cases hbad2 : γ * (K : ℝ) < (((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card : ℝ)
          · exact Or.inr hbad2
          · left; left; push Not at hbad2
            have hcnt_eq : ((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) < ((ssrwBlocks K (2 * d) w).take r).sum)).card =
                ((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) < (ssrwPos (r * (2 * d)) w : ℝ))).card := by
              congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_Icc]
              constructor <;> rintro ⟨⟨h1, h2⟩, hlt⟩ <;> exact ⟨⟨h1, h2⟩, by simpa [ssrwBlocks_take_sum w h2] using hlt⟩
            rw [hcnt_eq]
            have hsplit : ((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) < (ssrwPos (r * (2 * d)) w : ℝ))).card ≤
                ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card +
                ((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card := by
              have hsub : (Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) < (ssrwPos (r * (2 * d)) w : ℝ)) ⊆
                  (Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ)) ∪
                  (Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ)) := fun r hr => by
                rcases Finset.mem_filter.mp hr with ⟨hrI, hgt⟩
                by_cases hgt2 : η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ)
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrI, hgt2⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hrI, abs_le.mpr ⟨le_of_lt hgt, not_lt.mp hgt2⟩⟩)
              exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
            have hedge_lo := (hedge_block w hbad1).1
            have hpos_le : (2 * d) * ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card ≤
                2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊ + 2 * d := by omega
            have hpos_R : (((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) ≤
                (u - 3 * γ) * (K : ℝ) + 1 := by
              have h1 : 2 * (d : ℝ) * (((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) ≤
                  2 * (⌊(u - 3 * γ) * (R : ℝ)⌋₊ : ℝ) + 2 * (d : ℝ) := by exact_mod_cast hpos_le
              have hfl := Nat.floor_le (show 0 ≤ (u - 3 * γ) * (R : ℝ) by positivity)
              have hR_cast : (R : ℝ) = (K : ℝ) * (d : ℝ) := by dsimp only [R]; push_cast; rfl
              have hfl_eq : (u - 3 * γ) * (R : ℝ) = (u - 3 * γ) * ((K : ℝ) * (d : ℝ)) := by rw [hR_cast]
              have h2 : 2 * (d : ℝ) * (((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) ≤
                  2 * (d : ℝ) * ((u - 3 * γ) * (K : ℝ) + 1) := by
                linarith only [h1, hfl, hfl_eq, show 2 * (d : ℝ) * ((u - 3 * γ) * (K : ℝ) + 1) =
                  2 * ((u - 3 * γ) * ((K : ℝ) * (d : ℝ))) + 2 * (d : ℝ) by ring]
              exact le_of_mul_le_mul_left h2 (show (0 : ℝ) < 2 * (d : ℝ) by positivity)
            have hγK_gt : 4 < γ * (K : ℝ) := by
              have := (div_lt_iff₀ hγ_pos).mp hK_gt_γ; linarith only [this, mul_comm (K : ℝ) γ]
            have hjlo_gt : (u - γ) * (K : ℝ) - 1 < (j_lo : ℝ) := by
              have := Nat.lt_floor_add_one ((u - γ) * (K : ℝ)); dsimp only [j_lo]; linarith only [this]
            have htot_R : (((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) < (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) <
                (j_lo : ℝ) + 1 := by
              have hcast : (((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) < (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) ≤
                  (((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N : ℝ) < (ssrwPos (r * (2 * d)) w : ℝ))).card : ℝ) +
                  (((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card : ℝ) := by exact_mod_cast hsplit
              linarith only [hcast, hpos_R, hbad2, hγK_gt, hjlo_gt]
            have hnat : ((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) < (ssrwPos (r * (2 * d)) w : ℝ))).card < j_lo + 1 := by
              exact_mod_cast htot_R
            omega
      exact le_trans hmono (le_trans (ssrwProb_union_le N _ _) (add_le_add (ssrwProb_union_le N _ _) le_rfl))
    have hfeller : ssrwProb N (fun w => ssrwPosEdgeCount w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) =
        discreteArcsineCDF R ⌊(u - 3 * γ) * (R : ℝ)⌋₊ := by
      have hcast : ssrwProb N (fun w => ssrwPosEdgeCount w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) =
          ssrwProb (2 * R) (fun w => ssrwPosEdgeCount w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) := by
        rw [← ssrwProb_cast_eq_as hN_eq]
        exact ssrwProb_congr _ fun w => by rw [ssrwPosEdgeCount_cast_as hN_eq w]
      rw [hcast, ssrw_first_arcsine_exact R _ (Nat.floor_le_of_le (by nlinarith only [hu1, hγ_pos, show (0 : ℝ) ≤ (R : ℝ) by positivity]))]
    have hlim2 := (abs_lt.mp (by have := hR₂ R hR_ge2; rwa [Real.dist_eq] at this)).1
    have hosc_bd : ssrwProb N (fun w => ∃ r < K, ∃ s ≤ 2 * d,
          η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) ≤
        6 * (K : ℝ) * Real.exp (-(η ^ 2 * (K : ℝ) / 18)) := ssrw_block_osc_bound_as hK1 (show 1 ≤ 2 * d by omega) hη_pos
    have hmk_bd : ssrwProb N (fun w => γ * (K : ℝ) <
          (((Finset.Icc 1 K).filter (fun r => |(ssrwPos (r * (2 * d)) w : ℝ)| ≤ η * Real.sqrt (N : ℝ))).card : ℝ)) ≤
        (4 * η + C_m / Real.sqrt (d : ℝ)) / γ := hMarkov hK1 hd1 hη_pos hγ_pos
    have hgoal : (2 / Real.pi) * Real.arcsin (Real.sqrt u) - ε ≤
        syrGridProb K d (fun xs => ((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N : ℝ)) < (xs.take r).sum)).card ≤ j_lo) := by
      linarith only [hsw, hLind_lt, hssrw_ge, hfeller, hlim2, hcont_lo, hosc_bd, hosc_lt, hmk_bd, hMarkov_lt, hε]
    exact hgoal

/-- **Master Grid Bridge 2 (Second Arcsine — Peak/Argmax Time)**:
For every `0 < u < 1` and `ε > 0`, there exist `γ, η > 0` and `K₀ ≥ 1` such that for EVERY `K ≥ K₀`,
eventually in `d`, the shifted `K`-grid Syracuse argmax-gap probabilities sandwich `(2 / π) arcsin(√u)` within `ε`. -/
private theorem syrGrid_second_arcsine_bounds_as {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ η : ℝ), 0 < γ ∧ γ < min u (1 - u) / 4 ∧ 0 < η ∧
      ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ {K : ℕ}, K₀ ≤ K →
        ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ {d : ℕ}, d₀ ≤ d →
          let N := K * (2 * d)
          let j_lo := ⌊(u - γ) * (K : ℝ)⌋₊
          let j_hi := ⌈(u + γ) * (K : ℝ)⌉₊
          syrGridProb K d (fun xs => ∃ r₁ ≤ j_hi, ∀ r₂, j_hi < r₂ → r₂ ≤ K →
            (xs.take r₂).sum + (-(4 * η * Real.sqrt (N : ℝ))) ≤ (xs.take r₁).sum) ≤
            (2 / Real.pi) * Real.arcsin (Real.sqrt u) + ε ∧
          (2 / Real.pi) * Real.arcsin (Real.sqrt u) - ε ≤
            syrGridProb K d (fun xs => ∃ r₁ ≤ j_lo, ∀ r₂, j_lo < r₂ → r₂ ≤ K →
              (xs.take r₂).sum + (4 * η * Real.sqrt (N : ℝ)) ≤ (xs.take r₁).sum) := by
  obtain ⟨γ, hγ_pos, hγ_lt, hcont_hi, hcont_lo⟩ := arcsin_sqrt_continuous_at_as hu0 hu1 (show 0 < ε / 4 by positivity)
  have hu_hi_lt1 : u + 3 * γ < 1 := by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_right u (1 - u)) (by norm_num)); linarith only [this, hu1]
  have hu_lo_pos : 0 < u - 3 * γ := by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left u (1 - u)) (by norm_num)); linarith only [this, hu0]
  obtain ⟨C_L, hCL_pos, hLind⟩ := lindeberg_coord_interval_swap
  obtain ⟨C_m, hCm_pos, hMaxSlab⟩ := ssrw_max_slab_bound_as
  set η : ℝ := ε * Real.sqrt (u / 2) / 512
  have hη_pos : 0 < η := by positivity
  set α : ℝ := η ^ 2 / 18
  have hα_pos : 0 < α := by positivity
  set K₀ : ℕ := max (max (⌈8 / γ⌉₊ + 4) (⌈8 / u⌉₊ + 4)) (⌈96 / (α ^ 2 * ε)⌉₊ + 4)
  refine ⟨γ, η, hγ_pos, hγ_lt, hη_pos, K₀, by omega, fun {K} hK => ?_⟩
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK_gt_γ : 8 / γ < (K : ℝ) := by
    have hle : ⌈8 / γ⌉₊ + 4 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
    have hc := Nat.le_ceil (8 / γ); have hR : (⌈8 / γ⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast hle
    linarith only [hc, hR]
  have hK_gt_u : 8 / u < (K : ℝ) := by
    have hle : ⌈8 / u⌉₊ + 4 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
    have hc := Nat.le_ceil (8 / u); have hR : (⌈8 / u⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast hle
    linarith only [hc, hR]
  have hosc_lt : 6 * (K : ℝ) * Real.exp (-(η ^ 2 * (K : ℝ) / 18)) < ε / 8 := by
    have h1 := exp_neg_le_two_div_sq_as (mul_pos hα_pos hK_pos)
    have h2 : η ^ 2 * (K : ℝ) / 18 = α * (K : ℝ) := by dsimp only [α]; ring
    rw [h2]
    have hK_gt : 96 / (α ^ 2 * ε) < (K : ℝ) := by
      have hle : ⌈96 / (α ^ 2 * ε)⌉₊ + 4 ≤ K := le_trans (le_max_right _ _) hK
      have hc := Nat.le_ceil (96 / (α ^ 2 * ε)); have hR : (⌈96 / (α ^ 2 * ε)⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast hle
      linarith only [hc, hR]
    have h3 : 6 * (K : ℝ) * (2 / (α * (K : ℝ)) ^ 2) = 12 / (α ^ 2 * (K : ℝ)) := by
      field_simp [ne_of_gt hα_pos, ne_of_gt hK_pos]; ring
    have h4 : 12 / (α ^ 2 * (K : ℝ)) < ε / 8 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hm := (div_lt_iff₀ (show 0 < α ^ 2 * ε by positivity)).mp hK_gt
      linarith only [hm, show ε * (α ^ 2 * (K : ℝ)) = (K : ℝ) * (α ^ 2 * ε) by ring]
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 * (K : ℝ) by positivity)
    linarith only [hm, h3, h4]
  set j_lo : ℕ := ⌊(u - γ) * (K : ℝ)⌋₊
  set j_hi : ℕ := ⌈(u + γ) * (K : ℝ)⌉₊
  have hjlo_ge : (u / 2) * (K : ℝ) ≤ (j_lo : ℝ) := by
    have h1 : (u - γ) * (K : ℝ) - 1 < (j_lo : ℝ) := by have := Nat.lt_floor_add_one ((u - γ) * (K : ℝ)); dsimp only [j_lo]; linarith only [this]
    have hγu : γ ≤ u / 4 := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left u (1 - u)) (by norm_num))
    have huK : 8 < u * (K : ℝ) := by have := (div_lt_iff₀ hu0).mp hK_gt_u; linarith only [this, mul_comm (K : ℝ) u]
    have h2 : γ * (K : ℝ) ≤ (u / 4) * (K : ℝ) := mul_le_mul_of_nonneg_right hγu (le_of_lt hK_pos)
    linarith only [h1, h2, huK, sub_mul u γ (K : ℝ)]
  have hjlo_ge1 : 1 ≤ j_lo := by
    have huK : 8 < u * (K : ℝ) := by have := (div_lt_iff₀ hu0).mp hK_gt_u; linarith only [this, mul_comm (K : ℝ) u]
    have : (1 : ℝ) < (j_lo : ℝ) := by linarith only [hjlo_ge, huK]
    exact_mod_cast le_of_lt this
  have hjlo_ltK : j_lo < K := by
    have h1 : (j_lo : ℝ) ≤ (u - γ) * (K : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith only [hu_lo_pos, hγ_pos]) (le_of_lt hK_pos))
    have h2 : (u - γ) * (K : ℝ) < (K : ℝ) := by nlinarith only [hu1, hγ_pos, hK_pos]
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hjhi_ge1 : 1 ≤ j_hi := by
    have h1 : (u + γ) * (K : ℝ) ≤ (j_hi : ℝ) := Nat.le_ceil _
    have huK : 8 < u * (K : ℝ) := by have := (div_lt_iff₀ hu0).mp hK_gt_u; linarith only [this, mul_comm (K : ℝ) u]
    have : (1 : ℝ) < (j_hi : ℝ) := by nlinarith only [h1, huK, hγ_pos, hK_pos]
    exact_mod_cast le_of_lt this
  have hjhi_ltK : j_hi + 1 < K := by
    have h1 : (j_hi : ℝ) < (u + γ) * (K : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hγK : 8 < γ * (K : ℝ) := by have := (div_lt_iff₀ hγ_pos).mp hK_gt_γ; linarith only [this, mul_comm (K : ℝ) γ]
    have h2 : (u + 3 * γ) * (K : ℝ) < (K : ℝ) := by nlinarith only [hu_hi_lt1, hK_pos]
    have hR : ((j_hi + 1 : ℕ) : ℝ) < (K : ℝ) := by push_cast; linarith only [h1, hγK, h2]
    exact_mod_cast hR
  have hjhi_ge : (u / 2) * (K : ℝ) ≤ (j_hi : ℝ) := by
    have h1 : (u + γ) * (K : ℝ) ≤ (j_hi : ℝ) := Nat.le_ceil _
    nlinarith only [h1, hu0, hγ_pos, hK_pos]
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp (tendsto_discreteArcsineCDF (show 0 ≤ u + 3 * γ by linarith only [hu0, hγ_pos]) (le_of_lt hu_hi_lt1))) (ε / 16) (by positivity)
  obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp (tendsto_discreteArcsineCDF (le_of_lt hu_lo_pos) (show u - 3 * γ ≤ 1 by linarith only [hu1, hγ_pos]))) (ε / 16) (by positivity)
  set d₀ : ℕ := max (max (R₁ + 1) (R₂ + 1))
    (max (max (⌈(8 * C_L * (K : ℝ) / ε) ^ 2⌉₊ + 2) (⌈(16 * C_m / ε) ^ 2⌉₊ + 2))
      (⌈(16 / (Real.sqrt Real.pi * ε)) ^ 2 / (u / 8)⌉₊ + 2))
  refine ⟨d₀, by omega, fun {d} hd => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  set N : ℕ := K * (2 * d)
  set R : ℕ := K * d
  have hN_eq : N = 2 * R := by dsimp only [N, R]; ring
  have hLind_lt : C_L * (K : ℝ) / Real.sqrt (d : ℝ) < ε / 8 := by
    have h1 : (8 * C_L * (K : ℝ) / ε) ^ 2 < (d : ℝ) := by
      have hle : ⌈(8 * C_L * (K : ℝ) / ε) ^ 2⌉₊ + 2 ≤ d :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hd
      have hc := Nat.le_ceil ((8 * C_L * (K : ℝ) / ε) ^ 2)
      have hR : (⌈(8 * C_L * (K : ℝ) / ε) ^ 2⌉₊ : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hle
      linarith only [hc, hR]
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    rw [Real.sqrt_sq (by positivity)] at h2
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hd_pos) (by norm_num)]
    have hm := (div_lt_iff₀ hε).mp h2
    linarith only [hm, show ε * Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) * ε by ring]
  have hCm_lt : C_m / Real.sqrt (d : ℝ) < ε / 16 := by
    have h1 : (16 * C_m / ε) ^ 2 < (d : ℝ) := by
      have hle : ⌈(16 * C_m / ε) ^ 2⌉₊ + 2 ≤ d :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hd
      have hc := Nat.le_ceil ((16 * C_m / ε) ^ 2)
      have hR : (⌈(16 * C_m / ε) ^ 2⌉₊ : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hle
      linarith only [hc, hR]
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    rw [Real.sqrt_sq (by positivity)] at h2
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hd_pos) (by norm_num)]
    have hm := (div_lt_iff₀ hε).mp h2
    linarith only [hm, show ε * Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) * ε by ring]
  -- Helper: on `ssrw`, the split-max slab `|U_full - V_full| ≤ 6 η √N` at any index `j` (`(u/2) K ≤ j < K`) has prob `< ε / 8`!
  have hslab_UV : ∀ (j : ℕ), 1 ≤ j → j < K → (u / 2) * (K : ℝ) ≤ (j : ℝ) →
      ssrwProb N (fun w =>
        (∃ k₁ ≤ j * (2 * d), ∀ k₂, j * (2 * d) ≤ k₂ → k₂ ≤ N →
          (ssrwPos k₂ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₁ w : ℝ)) ∧
        (∃ k₂, j * (2 * d) ≤ k₂ ∧ k₂ ≤ N ∧ ∀ k₁ ≤ j * (2 * d),
          (ssrwPos k₁ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₂ w : ℝ))) < ε / 8 := by
    intro j hj1 hjK hj_ge
    set a_n : ℕ := j * (2 * d)
    set b_n : ℕ := (K - j) * (2 * d)
    have hN_ab : a_n + b_n = N := by dsimp only [a_n, b_n, N]; rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hjK)]
    have ha1 : 1 ≤ a_n := Nat.mul_pos hj1 (by omega)
    have hrt_a : 0 < Real.sqrt (a_n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha1)
    set V_fn : (Fin b_n → Bool) → ℝ := fun w₂ =>
      (Finset.image (fun t => (ssrwPos t w₂ : ℝ)) (Finset.range (b_n + 1))).max' (by simp)
    have hV_nn : ∀ w₂, 0 ≤ V_fn w₂ := fun w₂ => by
      have h0 : (0 : ℝ) ∈ Finset.image (fun t => (ssrwPos t w₂ : ℝ)) (Finset.range (b_n + 1)) :=
        Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp [ssrwPos_zero]⟩
      exact Finset.le_max' _ _ h0
    have hcast : ssrwProb N (fun w =>
          (∃ k₁ ≤ j * (2 * d), ∀ k₂, j * (2 * d) ≤ k₂ → k₂ ≤ N →
            (ssrwPos k₂ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₁ w : ℝ)) ∧
          (∃ k₂, j * (2 * d) ≤ k₂ ∧ k₂ ≤ N ∧ ∀ k₁ ≤ j * (2 * d),
            (ssrwPos k₁ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₂ w : ℝ))) =
        ssrwProb (a_n + b_n) (fun w =>
          let w₁ := (ssrwSplitEquiv a_n b_n w).1
          let w₂ := (ssrwSplitEquiv a_n b_n w).2
          let w₁rn : Fin a_n → Bool := fun i => !(w₁ (Fin.rev i))
          (∃ t ≤ a_n, V_fn w₂ - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos t w₁rn : ℝ)) ∧
          (∀ t ≤ a_n, (ssrwPos t w₁rn : ℝ) ≤ V_fn w₂ + 6 * η * Real.sqrt (N : ℝ))) := by
      rw [← ssrwProb_cast_eq_as hN_ab]
      apply ssrwProb_congr; intro w
      dsimp only
      set w₁ := (ssrwSplitEquiv a_n b_n w).1
      set w₂ := (ssrwSplitEquiv a_n b_n w).2
      set w₁rn : Fin a_n → Bool := fun i => !(w₁ (Fin.rev i))
      have hV_ge : ∀ t ≤ b_n, (ssrwPos t w₂ : ℝ) ≤ V_fn w₂ := fun t ht =>
        Finset.le_max' (Finset.image (fun t => (ssrwPos t w₂ : ℝ)) (Finset.range (b_n + 1))) _
          (Finset.mem_image_of_mem (fun t => (ssrwPos t w₂ : ℝ)) (Finset.mem_range.mpr (by omega)))
      have hV_mem : ∃ t₀ ≤ b_n, (ssrwPos t₀ w₂ : ℝ) = V_fn w₂ := by
        rcases Finset.mem_image.mp (Finset.max'_mem (Finset.image (fun t => (ssrwPos t w₂ : ℝ)) (Finset.range (b_n + 1))) (by simp)) with ⟨t₀, ht₀, heq⟩
        exact ⟨t₀, by have := Finset.mem_range.mp ht₀; omega, heq⟩
      have hrew1 : ∀ k₁ ≤ a_n, (ssrwPos k₁ w : ℝ) - (ssrwPos a_n w : ℝ) = (ssrwPos (a_n - k₁) w₁rn : ℝ) := fun k₁ hk₁ => by
        have h1 : ssrwPos (a_n - k₁) w₁rn = -(ssrwPos (a_n - k₁) (fun i => w₁ (Fin.rev i))) :=
          ssrwPos_neg (a_n - k₁) (fun i => w₁ (Fin.rev i))
        rw [ssrwPos_rev_as w₁ (by omega : a_n - k₁ ≤ a_n), Nat.sub_sub_self hk₁,
          ← ssrwPos_split_left_as w le_rfl, ← ssrwPos_split_left_as w hk₁] at h1
        have h2 : ssrwPos k₁ w - ssrwPos a_n w = ssrwPos (a_n - k₁) w₁rn := by omega
        exact_mod_cast h2
      have hrew2 : ∀ t ≤ b_n, (ssrwPos (a_n + t) w : ℝ) - (ssrwPos a_n w : ℝ) = (ssrwPos t w₂ : ℝ) := fun t ht => by
        have h1 := ssrwPos_split_right_as w ht
        rw [← ssrwPos_split_left_as w le_rfl] at h1
        have h2 : ssrwPos (a_n + t) w - ssrwPos a_n w = ssrwPos t w₂ := by dsimp only [w₂]; omega
        exact_mod_cast h2
      constructor
      · rintro ⟨⟨k₁, hk₁, hall2⟩, ⟨k₂, hk₂1, hk₂2, hall1⟩⟩
        constructor
        · refine ⟨a_n - k₁, by omega, ?_⟩
          rcases hV_mem with ⟨t₀, ht₀, hVt₀⟩
          have h := hall2 (a_n + t₀) (by omega) (by omega)
          rw [ssrwPos_cast_as hN_ab w (by omega), ssrwPos_cast_as hN_ab w (by omega)] at h
          have h1 := hrew1 k₁ hk₁; have h2 := hrew2 t₀ ht₀
          linarith only [h, h1, h2, hVt₀]
        · intro t ht
          have h := hall1 (a_n - t) (by omega)
          rw [ssrwPos_cast_as hN_ab w (by omega), ssrwPos_cast_as hN_ab w (by omega)] at h
          have h1 := hrew1 (a_n - t) (by omega)
          rw [Nat.sub_sub_self ht] at h1
          have h2 := hrew2 (k₂ - a_n) (by omega)
          rw [Nat.add_sub_cancel' hk₂1] at h2
          have hV := hV_ge (k₂ - a_n) (by omega)
          linarith only [h, h1, h2, hV]
      · rintro ⟨⟨t₁, ht₁, hge⟩, hall⟩
        constructor
        · refine ⟨a_n - t₁, by omega, fun k₂ hk₂1 hk₂2 => ?_⟩
          rw [ssrwPos_cast_as hN_ab w (by omega), ssrwPos_cast_as hN_ab w (by omega)]
          have h1 := hrew1 (a_n - t₁) (by omega); rw [Nat.sub_sub_self ht₁] at h1
          have h2 := hrew2 (k₂ - a_n) (by omega); rw [Nat.add_sub_cancel' hk₂1] at h2
          have hV := hV_ge (k₂ - a_n) (by omega)
          linarith only [hge, h1, h2, hV]
        · rcases hV_mem with ⟨t₀, ht₀, hVt₀⟩
          refine ⟨a_n + t₀, by omega, by omega, fun k₁ hk₁ => ?_⟩
          rw [ssrwPos_cast_as hN_ab w (by omega), ssrwPos_cast_as hN_ab w (by omega)]
          have h1 := hrew1 k₁ hk₁; have h2 := hrew2 t₀ ht₀
          have h := hall (a_n - k₁) (by omega)
          linarith only [h, h1, h2, hVt₀]
    rw [hcast, ← ssrwExp_indicator, ssrwExp_split_add]
    simp only [Equiv.apply_symm_apply]
    -- Swap sum order so `w₂` is outer, bound inner `ssrwExp a_n` uniformly by `< ε / 8`!
    have hcond_bd : ∀ w₂ : Fin b_n → Bool,
        ssrwProb a_n (fun w₁ =>
          (∃ t ≤ a_n, V_fn w₂ - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos t (fun i => !(w₁ (Fin.rev i))) : ℝ)) ∧
          (∀ t ≤ a_n, (ssrwPos t (fun i => !(w₁ (Fin.rev i))) : ℝ) ≤ V_fn w₂ + 6 * η * Real.sqrt (N : ℝ))) ≤
        24 * η / Real.sqrt (u / 2) + C_m / Real.sqrt (d : ℝ) := by
      intro w₂
      have hsym : ssrwProb a_n (fun w₁ =>
            (∃ t ≤ a_n, V_fn w₂ - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos t (fun i => !(w₁ (Fin.rev i))) : ℝ)) ∧
            (∀ t ≤ a_n, (ssrwPos t (fun i => !(w₁ (Fin.rev i))) : ℝ) ≤ V_fn w₂ + 6 * η * Real.sqrt (N : ℝ))) =
          ssrwProb a_n (fun w₁ =>
            (∃ t ≤ a_n, V_fn w₂ - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos t w₁ : ℝ)) ∧
            (∀ t ≤ a_n, (ssrwPos t w₁ : ℝ) ≤ V_fn w₂ + 6 * η * Real.sqrt (N : ℝ))) := by
        rw [ssrwProb_rev_as a_n (fun w₁ =>
          (∃ t ≤ a_n, V_fn w₂ - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos t (fun i => !(w₁ i)) : ℝ)) ∧
          (∀ t ≤ a_n, (ssrwPos t (fun i => !(w₁ i)) : ℝ) ≤ V_fn w₂ + 6 * η * Real.sqrt (N : ℝ)))]
        exact ssrwProb_neg a_n (fun w₁ =>
          (∃ t ≤ a_n, V_fn w₂ - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos t w₁ : ℝ)) ∧
          (∀ t ≤ a_n, (ssrwPos t w₁ : ℝ) ≤ V_fn w₂ + 6 * η * Real.sqrt (N : ℝ)))
      rw [hsym]
      set a_sl : ℝ := max 0 ((V_fn w₂ - 6 * η * Real.sqrt (N : ℝ)) / Real.sqrt (a_n : ℝ))
      set b_sl : ℝ := (V_fn w₂ + 6 * η * Real.sqrt (N : ℝ)) / Real.sqrt (a_n : ℝ)
      have ha_nn : 0 ≤ a_sl := le_max_left _ _
      have hab : a_sl ≤ b_sl := max_le (div_nonneg (by linarith only [hV_nn w₂, show 0 ≤ 6 * η * Real.sqrt (N : ℝ) by positivity]) (le_of_lt hrt_a))
        (div_le_div_of_nonneg_right (by linarith only [show 0 ≤ 6 * η * Real.sqrt (N : ℝ) by positivity]) (le_of_lt hrt_a))
      have hmono : ssrwProb a_n (fun w₁ =>
            (∃ t ≤ a_n, V_fn w₂ - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos t w₁ : ℝ)) ∧
            (∀ t ≤ a_n, (ssrwPos t w₁ : ℝ) ≤ V_fn w₂ + 6 * η * Real.sqrt (N : ℝ))) ≤
          ssrwProb a_n (fun w₁ => (∃ t ≤ a_n, a_sl * Real.sqrt (a_n : ℝ) ≤ (ssrwPos t w₁ : ℝ)) ∧
            (∀ t ≤ a_n, (ssrwPos t w₁ : ℝ) ≤ b_sl * Real.sqrt (a_n : ℝ))) := by
        apply ssrwProb_mono; intro w₁ ⟨h1, h2⟩
        refine ⟨?_, fun t ht => by dsimp only [b_sl]; rw [div_mul_cancel₀ _ (ne_of_gt hrt_a)]; exact h2 t ht⟩
        by_cases hneg : V_fn w₂ - 6 * η * Real.sqrt (N : ℝ) ≤ 0
        · have ha0 : a_sl = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg hneg (le_of_lt hrt_a))
          exact ⟨0, Nat.zero_le _, by rw [ha0, zero_mul, ssrwPos_zero]; simp⟩
        · have ha_eq : a_sl = (V_fn w₂ - 6 * η * Real.sqrt (N : ℝ)) / Real.sqrt (a_n : ℝ) :=
            max_eq_right (div_nonneg (le_of_lt (not_le.mp hneg)) (le_of_lt hrt_a))
          rw [ha_eq, div_mul_cancel₀ _ (ne_of_gt hrt_a)]; exact h1
      have hsl := hMaxSlab ha1 ha_nn hab
      have hgap : b_sl - a_sl ≤ 12 * η / Real.sqrt (u / 2) := by
        have h1 : b_sl - a_sl ≤ 12 * η * Real.sqrt (N : ℝ) / Real.sqrt (a_n : ℝ) := by
          have ha_ge : (V_fn w₂ - 6 * η * Real.sqrt (N : ℝ)) / Real.sqrt (a_n : ℝ) ≤ a_sl := le_max_right _ _
          dsimp only [b_sl]; rw [show 12 * η * Real.sqrt (N : ℝ) / Real.sqrt (a_n : ℝ) =
            (V_fn w₂ + 6 * η * Real.sqrt (N : ℝ)) / Real.sqrt (a_n : ℝ) -
              (V_fn w₂ - 6 * η * Real.sqrt (N : ℝ)) / Real.sqrt (a_n : ℝ) by ring]
          linarith only [ha_ge]
        have ha_ge_uN : (u / 2) * (N : ℝ) ≤ (a_n : ℝ) := by
          dsimp only [a_n, N]; push_cast
          have hm := mul_le_mul_of_nonneg_right hj_ge (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity)
          linarith only [hm, show (u / 2) * ((K : ℝ) * (2 * (d : ℝ))) = (u / 2) * (K : ℝ) * (2 * (d : ℝ)) by ring]
        have hrt_ge : Real.sqrt (u / 2) * Real.sqrt (N : ℝ) ≤ Real.sqrt (a_n : ℝ) := by
          rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt ha_ge_uN
        have hdiv_le : Real.sqrt (N : ℝ) / Real.sqrt (a_n : ℝ) ≤ 1 / Real.sqrt (u / 2) := by
          rw [div_le_div_iff₀ hrt_a (Real.sqrt_pos.mpr (by positivity)), one_mul, mul_comm]; exact hrt_ge
        have hm := mul_le_mul_of_nonneg_left hdiv_le (show 0 ≤ 12 * η by positivity)
        refine le_trans h1 (le_trans (le_of_eq (by ring)) (le_trans hm (le_of_eq (by ring))))
      have hCm_a : C_m / Real.sqrt (a_n : ℝ) ≤ C_m / Real.sqrt (d : ℝ) :=
        div_le_div_of_nonneg_left (le_of_lt hCm_pos) (Real.sqrt_pos.mpr hd_pos)
          (Real.sqrt_le_sqrt (by exact_mod_cast (show d ≤ a_n by
            calc d = 1 * d := (one_mul d).symm
              _ ≤ j * (2 * d) := Nat.mul_le_mul hj1 (by omega))))
      linarith only [hmono, hsl, hgap, hCm_a, show 2 * (12 * η / Real.sqrt (u / 2)) = 24 * η / Real.sqrt (u / 2) by ring]
    have havg : ssrwExp a_n (fun w₁ => ssrwExp b_n (fun w₂ =>
          if (∃ t ≤ a_n, V_fn w₂ - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos t (fun i => !(w₁ (Fin.rev i))) : ℝ)) ∧
            (∀ t ≤ a_n, (ssrwPos t (fun i => !(w₁ (Fin.rev i))) : ℝ) ≤ V_fn w₂ + 6 * η * Real.sqrt (N : ℝ))
          then (1 : ℝ) else 0)) ≤
        24 * η / Real.sqrt (u / 2) + C_m / Real.sqrt (d : ℝ) := by
      unfold ssrwExp
      have hswap : (∑ w₁ : Fin a_n → Bool, (∑ w₂ : Fin b_n → Bool,
            if (∃ t ≤ a_n, V_fn w₂ - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos t (fun i => !(w₁ (Fin.rev i))) : ℝ)) ∧
              (∀ t ≤ a_n, (ssrwPos t (fun i => !(w₁ (Fin.rev i))) : ℝ) ≤ V_fn w₂ + 6 * η * Real.sqrt (N : ℝ))
            then (1 : ℝ) else 0) / (2 : ℝ) ^ b_n) / (2 : ℝ) ^ a_n =
          (∑ w₂ : Fin b_n → Bool, ssrwProb a_n (fun w₁ =>
            (∃ t ≤ a_n, V_fn w₂ - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos t (fun i => !(w₁ (Fin.rev i))) : ℝ)) ∧
            (∀ t ≤ a_n, (ssrwPos t (fun i => !(w₁ (Fin.rev i))) : ℝ) ≤ V_fn w₂ + 6 * η * Real.sqrt (N : ℝ)))) / (2 : ℝ) ^ b_n := by
        rw [← Finset.sum_div, Finset.sum_comm, div_div, mul_comm ((2 : ℝ) ^ b_n), ← div_div, Finset.sum_div]
        congr 1; apply Finset.sum_congr rfl; intro w₂ _
        have hind := ssrwExp_indicator a_n (fun w₁ =>
          (∃ t ≤ a_n, V_fn w₂ - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos t (fun i => !(w₁ (Fin.rev i))) : ℝ)) ∧
          (∀ t ≤ a_n, (ssrwPos t (fun i => !(w₁ (Fin.rev i))) : ℝ) ≤ V_fn w₂ + 6 * η * Real.sqrt (N : ℝ)))
        unfold ssrwExp at hind; rw [← hind]; congr 1; apply Finset.sum_congr rfl; intro w₁ _; dsimp only; split_ifs <;> rfl
      rw [hswap]
      have hsum := Finset.sum_le_sum (fun w₂ (_ : w₂ ∈ (Finset.univ : Finset (Fin b_n → Bool))) => hcond_bd w₂)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
      have hdiv := div_le_div_of_nonneg_right hsum (show (0 : ℝ) ≤ (2 : ℝ) ^ b_n by positivity)
      rwa [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ b_n ≠ 0)] at hdiv
    have hη_bd : 24 * η / Real.sqrt (u / 2) < ε / 16 := by
      dsimp only [η]
      have hne : Real.sqrt (u / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have heq : 24 * (ε * Real.sqrt (u / 2) / 512) / Real.sqrt (u / 2) = 3 * ε / 64 := by field_simp [hne]; ring
      linarith only [heq, hε]
    have hlt_tot : 24 * η / Real.sqrt (u / 2) + C_m / Real.sqrt (d : ℝ) < ε / 8 := by linarith only [hη_bd, hCm_lt]
    exact lt_of_le_of_lt havg hlt_tot
  have hR_ge1 : R₁ ≤ R := by
    have : R₁ + 1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
    exact le_trans (by omega : R₁ ≤ d) (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right d hK1))
  have hR_ge2 : R₂ ≤ R := by
    have : R₂ + 1 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
    exact le_trans (by omega : R₂ ≤ d) (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right d hK1))
  -- Error bound on `centralBinomProb` remainder in `ssrw_second_arcsine_exact`: `u_{2 m} < ε / 8` for `m ≥ (u/8) R`!
  have hu2_small : ∀ m : ℕ, (u / 8) * (R : ℝ) ≤ (m : ℝ) → centralBinomProb m < ε / 8 := by
    intro m hm
    have hm_gt : (16 / (Real.sqrt Real.pi * ε)) ^ 2 < (m : ℝ) := by
      have hle : ⌈(16 / (Real.sqrt Real.pi * ε)) ^ 2 / (u / 8)⌉₊ + 2 ≤ d :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
      have hc := Nat.le_ceil ((16 / (Real.sqrt Real.pi * ε)) ^ 2 / (u / 8))
      have hd_gt : (16 / (Real.sqrt Real.pi * ε)) ^ 2 / (u / 8) < (d : ℝ) := by
        have hR' : (⌈(16 / (Real.sqrt Real.pi * ε)) ^ 2 / (u / 8)⌉₊ : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hle
        linarith only [hc, hR']
      have h1 : (16 / (Real.sqrt Real.pi * ε)) ^ 2 < (u / 8) * (d : ℝ) := by
        have := (div_lt_iff₀ (show 0 < u / 8 by positivity)).mp hd_gt
        linarith only [this, mul_comm (d : ℝ) (u / 8)]
      have hd_le_R : (d : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right d hK1))
      have h2 := mul_le_mul_of_nonneg_left hd_le_R (show 0 ≤ u / 8 by positivity)
      linarith only [h1, h2, hm]
    have hm1 : 1 ≤ m := by
      have : (0 : ℝ) < (m : ℝ) := lt_of_le_of_lt (by positivity) hm_gt
      exact Nat.cast_pos.mp this
    have hbd := (centralBinomProb_bounds hm1).2
    have hrt := Real.sqrt_lt_sqrt (by positivity) hm_gt
    rw [Real.sqrt_sq (by have := Real.pi_pos; positivity)] at hrt
    have hlt : 1 / Real.sqrt (Real.pi * (m : ℝ)) < ε / 8 := by
      rw [Real.sqrt_mul (le_of_lt Real.pi_pos), div_lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm1))) (by norm_num)]
      have hm' := (div_lt_iff₀ (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hε)).mp hrt
      linarith only [hm', show ε * (Real.sqrt Real.pi * Real.sqrt (m : ℝ)) = Real.sqrt (m : ℝ) * (Real.sqrt Real.pi * ε) by ring]
    linarith only [hbd, hlt]
  have h1_u2 : ∀ m : ℕ, centralBinomProb m ≤ 1 := fun m => by
    cases m with
    | zero => unfold centralBinomProb; simp
    | succ m =>
        have hbd := (centralBinomProb_bounds (Nat.succ_pos m)).2
        have h1 : 1 ≤ Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) := by
          have : (1 : ℝ) ≤ Real.pi * ((m + 1 : ℕ) : ℝ) := by
            have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            nlinarith only [Real.pi_gt_three, hm1]
          have := Real.sqrt_le_sqrt this; rwa [Real.sqrt_one] at this
        have hinv : 1 / Real.sqrt (Real.pi * ((m + 1 : ℕ) : ℝ)) ≤ 1 :=
          (div_le_one (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by positivity)))).mpr h1
        linarith only [hbd, hinv]
  constructor
  · -- Upper bound!
    have hsw := (abs_le.mp (hLind hK1 hd1 (isCoordInterval_argmax_gap K j_hi (-(4 * η * Real.sqrt (N : ℝ)))))).2
    have hjhi_le_fl : j_hi * d ≤ ⌊(u + 3 * γ) * (R : ℝ)⌋₊ := by
      have h1 : (j_hi : ℝ) < (u + γ) * (K : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hγK : 8 < γ * (K : ℝ) := by have := (div_lt_iff₀ hγ_pos).mp hK_gt_γ; linarith only [this, mul_comm (K : ℝ) γ]
      have h2 : (j_hi : ℝ) < (u + 3 * γ) * (K : ℝ) - 1 := by linarith only [h1, hγK]
      have hmul := mul_lt_mul_of_pos_right h2 hd_pos
      have hR_cast : (R : ℝ) = (K : ℝ) * (d : ℝ) := by dsimp only [R]; push_cast; rfl
      have hfl := Nat.lt_floor_add_one ((u + 3 * γ) * (R : ℝ))
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hfl_eq : (u + 3 * γ) * (R : ℝ) = (u + 3 * γ) * ((K : ℝ) * (d : ℝ)) := by rw [hR_cast]
      have hlt_R : ((j_hi * d : ℕ) : ℝ) < (⌊(u + 3 * γ) * (R : ℝ)⌋₊ : ℝ) + 1 := by
        push_cast
        linarith only [hmul, hfl, hfl_eq, hd_ge1, show ((u + 3 * γ) * (K : ℝ) - 1) * (d : ℝ) = (u + 3 * γ) * ((K : ℝ) * (d : ℝ)) - (d : ℝ) by ring]
      have hnat : j_hi * d < ⌊(u + 3 * γ) * (R : ℝ)⌋₊ + 1 := by exact_mod_cast hlt_R
      omega
    have hssrw_le : ssrwGridProb K d (fun xs => ∃ r₁ ≤ j_hi, ∀ r₂, j_hi < r₂ → r₂ ≤ K →
          (xs.take r₂).sum + (-(4 * η * Real.sqrt (N : ℝ))) ≤ (xs.take r₁).sum) ≤
        ssrwProb N (fun w => ssrwFirstArgmax w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊) +
        ssrwProb N (fun w => ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) +
        ssrwProb N (fun w =>
          (∃ k₁ ≤ j_hi * (2 * d), ∀ k₂, j_hi * (2 * d) ≤ k₂ → k₂ ≤ N → (ssrwPos k₂ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₁ w : ℝ)) ∧
          (∃ k₂, j_hi * (2 * d) ≤ k₂ ∧ k₂ ≤ N ∧ ∀ k₁ ≤ j_hi * (2 * d), (ssrwPos k₁ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₂ w : ℝ))) := by
      unfold ssrwGridProb
      have hmono : ssrwProb N (fun w => ∃ r₁ ≤ j_hi, ∀ r₂, j_hi < r₂ → r₂ ≤ K →
            ((ssrwBlocks K (2 * d) w).take r₂).sum + (-(4 * η * Real.sqrt (N : ℝ))) ≤ ((ssrwBlocks K (2 * d) w).take r₁).sum) ≤
          ssrwProb N (fun w => (ssrwFirstArgmax w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊ ∨
            (∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|)) ∨
            ((∃ k₁ ≤ j_hi * (2 * d), ∀ k₂, j_hi * (2 * d) ≤ k₂ → k₂ ≤ N → (ssrwPos k₂ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₁ w : ℝ)) ∧
             (∃ k₂, j_hi * (2 * d) ≤ k₂ ∧ k₂ ≤ N ∧ ∀ k₁ ≤ j_hi * (2 * d), (ssrwPos k₁ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₂ w : ℝ)))) := by
        apply ssrwProb_mono; intro w ⟨r₁, hr₁, hall⟩
        by_cases hbad1 : ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
        · exact Or.inl (Or.inr hbad1)
        · push Not at hbad1
          have hfirst : ∃ k₁ ≤ j_hi * (2 * d), ∀ k₂, j_hi * (2 * d) ≤ k₂ → k₂ ≤ N →
              (ssrwPos k₂ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₁ w : ℝ) := by
            refine ⟨r₁ * (2 * d), Nat.mul_le_mul_right _ hr₁, fun k₂ hk₂1 hk₂2 => ?_⟩
            by_cases hk₂N : k₂ = N
            · subst hk₂N
              have h := hall K (by omega) le_rfl
              rw [ssrwBlocks_take_sum w le_rfl, ssrwBlocks_take_sum w (by omega)] at h
              linarith only [h, show 0 ≤ η * Real.sqrt (N : ℝ) by positivity]
            · set r₂ : ℕ := k₂ / (2 * d)
              set s₂ : ℕ := k₂ % (2 * d)
              have hr₂K : r₂ < K := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; dsimp only [N] at hk₂2 hk₂N; omega)
              have hs₂ : s₂ < 2 * d := Nat.mod_lt k₂ (by omega)
              have hk₂_eq : r₂ * (2 * d) + s₂ = k₂ := by rw [Nat.mul_comm]; exact Nat.div_add_mod k₂ (2 * d)
              have hr₂_ge : j_hi ≤ r₂ := Nat.le_div_iff_mul_le (by omega : 0 < 2 * d) |>.mpr hk₂1
              by_cases hr₂_gt : j_hi < r₂
              · have h := hall r₂ hr₂_gt (le_of_lt hr₂K)
                rw [ssrwBlocks_take_sum w (le_of_lt hr₂K), ssrwBlocks_take_sum w (by omega)] at h
                have hosc := (abs_lt.mp (hbad1 r₂ hr₂K s₂ (le_of_lt hs₂))).2
                rw [hk₂_eq] at hosc
                linarith only [h, hosc, show 0 ≤ η * Real.sqrt (N : ℝ) by positivity]
              · have hr₂_eq : r₂ = j_hi := by omega
                have h := hall (j_hi + 1) (by omega) (by omega)
                rw [ssrwBlocks_take_sum w (by omega), ssrwBlocks_take_sum w (by omega)] at h
                have hosc1 := (abs_lt.mp (hbad1 r₂ hr₂K s₂ (le_of_lt hs₂))).2
                have hosc2 := (abs_lt.mp (hbad1 j_hi (by omega) (2 * d) le_rfl)).1
                rw [hk₂_eq, hr₂_eq] at hosc1
                rw [show j_hi * (2 * d) + 2 * d = (j_hi + 1) * (2 * d) by ring] at hosc2
                linarith only [h, hosc1, hosc2]
          by_cases hbad2 : ∃ k₂, j_hi * (2 * d) ≤ k₂ ∧ k₂ ≤ N ∧ ∀ k₁ ≤ j_hi * (2 * d),
              (ssrwPos k₁ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₂ w : ℝ)
          · exact Or.inr ⟨hfirst, hbad2⟩
          · left; left; push Not at hbad2
            have hle_jhi : ssrwFirstArgmax w ≤ j_hi * (2 * d) := by
              by_contra hgt; push Not at hgt
              have hleN := firstArgmaxIdx_le (fun k => (ssrwPos k w : ℝ)) N
              rcases hbad2 (ssrwFirstArgmax w) (le_of_lt hgt) hleN with ⟨k₁, hk₁, hlt⟩
              have hmax : (ssrwPos k₁ w : ℝ) ≤ (ssrwPos (ssrwFirstArgmax w) w : ℝ) :=
                firstArgmaxIdx_is_max (fun k => (ssrwPos k w : ℝ)) N k₁ (le_trans hk₁ (Nat.mul_le_mul_right (2 * d) (by omega)))
              linarith only [hmax, hlt, show 0 ≤ 6 * η * Real.sqrt (N : ℝ) by positivity]
            have hmul2 : j_hi * (2 * d) = 2 * (j_hi * d) := by ring
            omega
      exact le_trans hmono (le_trans (ssrwProb_union_le N _ _) (add_le_add (ssrwProb_union_le N _ _) le_rfl))
    have hfeller : ssrwProb N (fun w => ssrwFirstArgmax w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊) =
        discreteArcsineCDF R ⌊(u + 3 * γ) * (R : ℝ)⌋₊ +
          (centralBinomProb R - centralBinomProb ⌊(u + 3 * γ) * (R : ℝ)⌋₊ * centralBinomProb (R - ⌊(u + 3 * γ) * (R : ℝ)⌋₊)) / 2 := by
      have hcast : ssrwProb N (fun w => ssrwFirstArgmax w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊) =
          ssrwProb (2 * R) (fun w => ssrwFirstArgmax w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊) := by
        rw [← ssrwProb_cast_eq_as hN_eq]
        apply ssrwProb_congr; intro w
        have heq : ssrwFirstArgmax (fun i : Fin (2 * R) => w ⟨i.val, by omega⟩) = ssrwFirstArgmax w := by
          unfold ssrwFirstArgmax
          have h1 : ∀ m ≤ 2 * R, firstArgmaxIdx (fun k => (ssrwPos k (fun i : Fin (2 * R) => w ⟨i.val, by omega⟩) : ℝ)) m =
              firstArgmaxIdx (fun k => (ssrwPos k w : ℝ)) m := by
            intro m hm; induction m with
            | zero => rfl
            | succ m ihm =>
                unfold firstArgmaxIdx; dsimp only; rw [ihm (by omega)]
                have hbest_le : firstArgmaxIdx (fun k => (ssrwPos k w : ℝ)) m ≤ m := firstArgmaxIdx_le _ _
                rw [ssrwPos_cast_as hN_eq w (by omega), ssrwPos_cast_as hN_eq w (by omega)]
          have h2 := h1 (2 * R) le_rfl
          simpa only [← hN_eq] using h2
        rw [heq]
      rw [hcast, ssrw_second_arcsine_exact R _ (Nat.floor_le_of_le (by nlinarith only [hu_hi_lt1, show (0 : ℝ) ≤ (R : ℝ) by positivity]))]
    have hlim1 := (abs_lt.mp (by have := hR₁ R hR_ge1; rwa [Real.dist_eq] at this)).2
    have hosc_bd : ssrwProb N (fun w => ∃ r < K, ∃ s ≤ 2 * d,
          η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) ≤
        6 * (K : ℝ) * Real.exp (-(η ^ 2 * (K : ℝ) / 18)) := ssrw_block_osc_bound_as hK1 (show 1 ≤ 2 * d by omega) hη_pos
    have hslab_bd := hslab_UV j_hi hjhi_ge1 (by omega) hjhi_ge
    have huR_lt := hu2_small R (by nlinarith only [hu1, show (0 : ℝ) ≤ (R : ℝ) by positivity])
    have hprod_nn : 0 ≤ centralBinomProb ⌊(u + 3 * γ) * (R : ℝ)⌋₊ * centralBinomProb (R - ⌊(u + 3 * γ) * (R : ℝ)⌋₊) :=
      mul_nonneg (centralBinomProb_nonneg_as _) (centralBinomProb_nonneg_as _)
    have hgoal : syrGridProb K d (fun xs => ∃ r₁ ≤ j_hi, ∀ r₂, j_hi < r₂ → r₂ ≤ K →
          (xs.take r₂).sum + (-(4 * η * Real.sqrt (N : ℝ))) ≤ (xs.take r₁).sum) ≤
        (2 / Real.pi) * Real.arcsin (Real.sqrt u) + ε := by
      linarith only [hsw, hLind_lt, hssrw_le, hfeller, hlim1, hcont_hi, hosc_bd, hosc_lt, hslab_bd, huR_lt, hprod_nn, hε]
    exact hgoal
  · -- Lower bound!
    have hsw := (abs_le.mp (hLind hK1 hd1 (isCoordInterval_argmax_gap K j_lo (4 * η * Real.sqrt (N : ℝ))))).1
    have hfl_le_jlo : ⌊(u - 3 * γ) * (R : ℝ)⌋₊ ≤ j_lo * d := by
      have h1 : (u - γ) * (K : ℝ) - 1 < (j_lo : ℝ) := by have := Nat.lt_floor_add_one ((u - γ) * (K : ℝ)); dsimp only [j_lo]; linarith only [this]
      have hγK : 8 < γ * (K : ℝ) := by have := (div_lt_iff₀ hγ_pos).mp hK_gt_γ; linarith only [this, mul_comm (K : ℝ) γ]
      have h2 : (u - 3 * γ) * (K : ℝ) < (j_lo : ℝ) := by linarith only [h1, hγK]
      have hmul := mul_lt_mul_of_pos_right h2 hd_pos
      have hR_cast : (R : ℝ) = (K : ℝ) * (d : ℝ) := by dsimp only [R]; push_cast; rfl
      have hfl := Nat.floor_le (show 0 ≤ (u - 3 * γ) * (R : ℝ) by positivity)
      have hfl_eq : (u - 3 * γ) * (R : ℝ) = (u - 3 * γ) * ((K : ℝ) * (d : ℝ)) := by rw [hR_cast]
      have hle_R : (⌊(u - 3 * γ) * (R : ℝ)⌋₊ : ℝ) < ((j_lo * d : ℕ) : ℝ) := by
        push_cast
        linarith only [hmul, hfl, hfl_eq, show (u - 3 * γ) * (K : ℝ) * (d : ℝ) = (u - 3 * γ) * ((K : ℝ) * (d : ℝ)) by ring]
      exact_mod_cast le_of_lt hle_R
    have hssrw_ge : ssrwProb N (fun w => ssrwFirstArgmax w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) ≤
        ssrwGridProb K d (fun xs => ∃ r₁ ≤ j_lo, ∀ r₂, j_lo < r₂ → r₂ ≤ K →
          (xs.take r₂).sum + (4 * η * Real.sqrt (N : ℝ)) ≤ (xs.take r₁).sum) +
        ssrwProb N (fun w => ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) +
        ssrwProb N (fun w =>
          (∃ k₁ ≤ j_lo * (2 * d), ∀ k₂, j_lo * (2 * d) ≤ k₂ → k₂ ≤ N → (ssrwPos k₂ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₁ w : ℝ)) ∧
          (∃ k₂, j_lo * (2 * d) ≤ k₂ ∧ k₂ ≤ N ∧ ∀ k₁ ≤ j_lo * (2 * d), (ssrwPos k₁ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₂ w : ℝ))) := by
      unfold ssrwGridProb
      have hmono : ssrwProb N (fun w => ssrwFirstArgmax w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) ≤
          ssrwProb N (fun w => ((∃ r₁ ≤ j_lo, ∀ r₂, j_lo < r₂ → r₂ ≤ K →
              ((ssrwBlocks K (2 * d) w).take r₂).sum + (4 * η * Real.sqrt (N : ℝ)) ≤ ((ssrwBlocks K (2 * d) w).take r₁).sum) ∨
            (∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|)) ∨
            ((∃ k₁ ≤ j_lo * (2 * d), ∀ k₂, j_lo * (2 * d) ≤ k₂ → k₂ ≤ N → (ssrwPos k₂ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₁ w : ℝ)) ∧
             (∃ k₂, j_lo * (2 * d) ≤ k₂ ∧ k₂ ≤ N ∧ ∀ k₁ ≤ j_lo * (2 * d), (ssrwPos k₁ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₂ w : ℝ)))) := by
        apply ssrwProb_mono; intro w harg
        by_cases hbad1 : ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
        · exact Or.inl (Or.inr hbad1)
        · push Not at hbad1
          have hmul2_lo : j_lo * (2 * d) = 2 * (j_lo * d) := by ring
          have harg_le : ssrwFirstArgmax w ≤ j_lo * (2 * d) := by omega
          have hfirst : ∃ k₁ ≤ j_lo * (2 * d), ∀ k₂, j_lo * (2 * d) ≤ k₂ → k₂ ≤ N →
              (ssrwPos k₂ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₁ w : ℝ) :=
            ⟨ssrwFirstArgmax w, harg_le, fun k₂ _ hk₂ => by
              have hm : (ssrwPos k₂ w : ℝ) ≤ (ssrwPos (ssrwFirstArgmax w) w : ℝ) :=
                firstArgmaxIdx_is_max (fun k => (ssrwPos k w : ℝ)) N k₂ hk₂
              linarith only [hm, show 0 ≤ 6 * η * Real.sqrt (N : ℝ) by positivity]⟩
          by_cases hbad2 : ∃ k₂, j_lo * (2 * d) ≤ k₂ ∧ k₂ ≤ N ∧ ∀ k₁ ≤ j_lo * (2 * d),
              (ssrwPos k₁ w : ℝ) - 6 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos k₂ w : ℝ)
          · exact Or.inr ⟨hfirst, hbad2⟩
          · left; left; push Not at hbad2
            set k_star : ℕ := ssrwFirstArgmax w
            have hstar_gap : ∀ k₂, j_lo * (2 * d) ≤ k₂ → k₂ ≤ N →
                (ssrwPos k₂ w : ℝ) + 6 * η * Real.sqrt (N : ℝ) < (ssrwPos k_star w : ℝ) := fun k₂ hk₂1 hk₂2 => by
              rcases hbad2 k₂ hk₂1 hk₂2 with ⟨k₁, hk₁, hlt⟩
              have hmax : (ssrwPos k₁ w : ℝ) ≤ (ssrwPos k_star w : ℝ) :=
                firstArgmaxIdx_is_max (fun k => (ssrwPos k w : ℝ)) N k₁ (le_trans hk₁ (Nat.mul_le_mul_right (2 * d) (le_of_lt hjlo_ltK)))
              linarith only [hlt, hmax]
            by_cases hkeq : k_star = j_lo * (2 * d)
            · refine ⟨j_lo, le_rfl, fun r₂ hr₂1 hr₂2 => ?_⟩
              rw [ssrwBlocks_take_sum w hr₂2, ssrwBlocks_take_sum w (le_of_lt hjlo_ltK), ← hkeq]
              have hg := hstar_gap (r₂ * (2 * d)) (Nat.mul_le_mul_right _ (le_of_lt hr₂1)) (Nat.mul_le_mul_right _ hr₂2)
              linarith only [hg, show 0 ≤ η * Real.sqrt (N : ℝ) by positivity]
            · set r₁ : ℕ := k_star / (2 * d)
              set s₁ : ℕ := k_star % (2 * d)
              have hr₁_lt : r₁ < j_lo := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
              have hs₁ : s₁ < 2 * d := Nat.mod_lt k_star (by omega)
              have hk_eq : r₁ * (2 * d) + s₁ = k_star := by rw [Nat.mul_comm]; exact Nat.div_add_mod k_star (2 * d)
              have hosc := (abs_lt.mp (hbad1 r₁ (by omega) s₁ (le_of_lt hs₁))).2
              rw [hk_eq] at hosc
              refine ⟨r₁, le_of_lt hr₁_lt, fun r₂ hr₂1 hr₂2 => ?_⟩
              rw [ssrwBlocks_take_sum w hr₂2, ssrwBlocks_take_sum w (by omega)]
              have hg := hstar_gap (r₂ * (2 * d)) (Nat.mul_le_mul_right _ (le_of_lt hr₂1)) (Nat.mul_le_mul_right _ hr₂2)
              linarith only [hg, hosc, show 0 ≤ η * Real.sqrt (N : ℝ) by positivity]
      exact le_trans hmono (le_trans (ssrwProb_union_le N _ _) (add_le_add (ssrwProb_union_le N _ _) le_rfl))
    have hfeller : ssrwProb N (fun w => ssrwFirstArgmax w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) =
        discreteArcsineCDF R ⌊(u - 3 * γ) * (R : ℝ)⌋₊ +
          (centralBinomProb R - centralBinomProb ⌊(u - 3 * γ) * (R : ℝ)⌋₊ * centralBinomProb (R - ⌊(u - 3 * γ) * (R : ℝ)⌋₊)) / 2 := by
      have hcast : ssrwProb N (fun w => ssrwFirstArgmax w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) =
          ssrwProb (2 * R) (fun w => ssrwFirstArgmax w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) := by
        rw [← ssrwProb_cast_eq_as hN_eq]
        apply ssrwProb_congr; intro w
        have heq : ssrwFirstArgmax (fun i : Fin (2 * R) => w ⟨i.val, by omega⟩) = ssrwFirstArgmax w := by
          unfold ssrwFirstArgmax
          have h1 : ∀ m ≤ 2 * R, firstArgmaxIdx (fun k => (ssrwPos k (fun i : Fin (2 * R) => w ⟨i.val, by omega⟩) : ℝ)) m =
              firstArgmaxIdx (fun k => (ssrwPos k w : ℝ)) m := by
            intro m hm; induction m with
            | zero => rfl
            | succ m ihm =>
                unfold firstArgmaxIdx; dsimp only; rw [ihm (by omega)]
                have hbest_le : firstArgmaxIdx (fun k => (ssrwPos k w : ℝ)) m ≤ m := firstArgmaxIdx_le _ _
                rw [ssrwPos_cast_as hN_eq w (by omega), ssrwPos_cast_as hN_eq w (by omega)]
          have h2 := h1 (2 * R) le_rfl
          simpa only [← hN_eq] using h2
        rw [heq]
      rw [hcast, ssrw_second_arcsine_exact R _ (Nat.floor_le_of_le (by nlinarith only [hu1, hγ_pos, show (0 : ℝ) ≤ (R : ℝ) by positivity]))]
    have hlim2 := (abs_lt.mp (by have := hR₂ R hR_ge2; rwa [Real.dist_eq] at this)).1
    have hosc_bd : ssrwProb N (fun w => ∃ r < K, ∃ s ≤ 2 * d,
          η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) ≤
        6 * (K : ℝ) * Real.exp (-(η ^ 2 * (K : ℝ) / 18)) := ssrw_block_osc_bound_as hK1 (show 1 ≤ 2 * d by omega) hη_pos
    have hslab_bd := hslab_UV j_lo hjlo_ge1 hjlo_ltK hjlo_ge
    have hm_ge : (u / 8) * (R : ℝ) ≤ (⌊(u - 3 * γ) * (R : ℝ)⌋₊ : ℝ) := by
      have hfl_gt : (u - 3 * γ) * (R : ℝ) - 1 < (⌊(u - 3 * γ) * (R : ℝ)⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one ((u - 3 * γ) * (R : ℝ)); linarith only [this]
      have hγu : γ ≤ u / 4 := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left u (1 - u)) (by norm_num))
      have huK : 8 < u * (K : ℝ) := by have := (div_lt_iff₀ hu0).mp hK_gt_u; linarith only [this, mul_comm (K : ℝ) u]
      have hK_le_R : (K : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (le_trans (by rw [mul_one]) (Nat.mul_le_mul_left K hd1))
      have huR : 8 < u * (R : ℝ) := lt_of_lt_of_le huK (mul_le_mul_of_nonneg_left hK_le_R (le_of_lt hu0))
      have h3γR : 3 * γ * (R : ℝ) ≤ (3 * u / 4) * (R : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [hγu]) (show (0 : ℝ) ≤ (R : ℝ) by positivity)
      linarith only [hfl_gt, huR, h3γR, show (u - 3 * γ) * (R : ℝ) = u * (R : ℝ) - 3 * γ * (R : ℝ) by ring]
    have hu_m_lt : centralBinomProb ⌊(u - 3 * γ) * (R : ℝ)⌋₊ < ε / 8 := hu2_small _ hm_ge
    have hprod_lt : centralBinomProb ⌊(u - 3 * γ) * (R : ℝ)⌋₊ * centralBinomProb (R - ⌊(u - 3 * γ) * (R : ℝ)⌋₊) < ε / 8 := by
      have hle := mul_le_mul_of_nonneg_left (h1_u2 (R - ⌊(u - 3 * γ) * (R : ℝ)⌋₊))
        (centralBinomProb_nonneg_as ⌊(u - 3 * γ) * (R : ℝ)⌋₊)
      linarith only [hle, hu_m_lt]
    have huR_nn : 0 ≤ centralBinomProb R := centralBinomProb_nonneg_as R
    have hgoal : (2 / Real.pi) * Real.arcsin (Real.sqrt u) - ε ≤
        syrGridProb K d (fun xs => ∃ r₁ ≤ j_lo, ∀ r₂, j_lo < r₂ → r₂ ≤ K →
          (xs.take r₂).sum + (4 * η * Real.sqrt (N : ℝ)) ≤ (xs.take r₁).sum) := by
      linarith only [hsw, hLind_lt, hssrw_ge, hfeller, hlim2, hcont_lo, hosc_bd, hosc_lt, hslab_bd, hprod_lt, huR_nn, hε]
    exact hgoal

/-- **Master Grid Bridge 3 (Third Arcsine — Last Zero Crossing)**:
For every `0 < u < 1` and `ε > 0`, there exist `γ, η > 0` and `K₀ ≥ 1` such that for EVERY `K ≥ K₀`,
eventually in `d`, the shifted `K`-grid Syracuse positive/negative tail probabilities sandwich `(2 / π) arcsin(√u)` within `ε`. -/
private theorem syrGrid_third_arcsine_bounds_as {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ η : ℝ), 0 < γ ∧ γ < min u (1 - u) / 4 ∧ 0 < η ∧
      ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ {K : ℕ}, K₀ ≤ K →
        ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ {d : ℕ}, d₀ ≤ d →
          let N := K * (2 * d)
          let j_lo := ⌊(u - γ) * (K : ℝ)⌋₊
          let j_hi := ⌈(u + γ) * (K : ℝ)⌉₊
          syrGridProb K d (fun xs => ∀ r, j_hi ≤ r → r ≤ K → -(2 * η * Real.sqrt (N : ℝ)) < (xs.take r).sum) +
            syrGridProb K d (fun xs => ∀ r, j_hi ≤ r → r ≤ K → (xs.take r).sum < 2 * η * Real.sqrt (N : ℝ)) ≤
            (2 / Real.pi) * Real.arcsin (Real.sqrt u) + ε ∧
          (2 / Real.pi) * Real.arcsin (Real.sqrt u) - ε ≤
            syrGridProb K d (fun xs => ∀ r, j_lo ≤ r → r ≤ K → 2 * η * Real.sqrt (N : ℝ) < (xs.take r).sum) +
            syrGridProb K d (fun xs => ∀ r, j_lo ≤ r → r ≤ K → (xs.take r).sum < -(2 * η * Real.sqrt (N : ℝ))) := by
  obtain ⟨γ, hγ_pos, hγ_lt, hcont_hi, hcont_lo⟩ := arcsin_sqrt_continuous_at_as hu0 hu1 (show 0 < ε / 4 by positivity)
  have hu_hi_lt1 : u + 3 * γ < 1 := by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_right u (1 - u)) (by norm_num)); linarith only [this, hu1]
  have hu_lo_pos : 0 < u - 3 * γ := by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left u (1 - u)) (by norm_num)); linarith only [this, hu0]
  obtain ⟨C_L, hCL_pos, hLind⟩ := lindeberg_coord_interval_swap
  obtain ⟨C_s, hCs_pos, hPosSlab⟩ := ssrw_pos_slab_bound_as
  set η : ℝ := ε * Real.sqrt (u / 2) / 512
  have hη_pos : 0 < η := by positivity
  set α : ℝ := η ^ 2 / 18
  have hα_pos : 0 < α := by positivity
  set K₀ : ℕ := max (max (⌈8 / γ⌉₊ + 4) (⌈8 / u⌉₊ + 4)) (⌈192 / (α ^ 2 * ε)⌉₊ + 4)
  refine ⟨γ, η, hγ_pos, hγ_lt, hη_pos, K₀, by omega, fun {K} hK => ?_⟩
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hK_gt_γ : 8 / γ < (K : ℝ) := by
    have hle : ⌈8 / γ⌉₊ + 4 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
    have hc := Nat.le_ceil (8 / γ); have hR : (⌈8 / γ⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast hle
    linarith only [hc, hR]
  have hK_gt_u : 8 / u < (K : ℝ) := by
    have hle : ⌈8 / u⌉₊ + 4 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
    have hc := Nat.le_ceil (8 / u); have hR : (⌈8 / u⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast hle
    linarith only [hc, hR]
  have hosc_lt : 6 * (K : ℝ) * Real.exp (-(η ^ 2 * (K : ℝ) / 18)) < ε / 16 := by
    have h1 := exp_neg_le_two_div_sq_as (mul_pos hα_pos hK_pos)
    have h2 : η ^ 2 * (K : ℝ) / 18 = α * (K : ℝ) := by dsimp only [α]; ring
    rw [h2]
    have hK_gt : 192 / (α ^ 2 * ε) < (K : ℝ) := by
      have hle : ⌈192 / (α ^ 2 * ε)⌉₊ + 4 ≤ K := le_trans (le_max_right _ _) hK
      have hc := Nat.le_ceil (192 / (α ^ 2 * ε)); have hR : (⌈192 / (α ^ 2 * ε)⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast hle
      linarith only [hc, hR]
    have h3 : 6 * (K : ℝ) * (2 / (α * (K : ℝ)) ^ 2) = 12 / (α ^ 2 * (K : ℝ)) := by
      field_simp [ne_of_gt hα_pos, ne_of_gt hK_pos]; ring
    have h4 : 12 / (α ^ 2 * (K : ℝ)) < ε / 16 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hm := (div_lt_iff₀ (show 0 < α ^ 2 * ε by positivity)).mp hK_gt
      linarith only [hm, show ε * (α ^ 2 * (K : ℝ)) = (K : ℝ) * (α ^ 2 * ε) by ring]
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 * (K : ℝ) by positivity)
    linarith only [hm, h3, h4]
  set j_lo : ℕ := ⌊(u - γ) * (K : ℝ)⌋₊
  set j_hi : ℕ := ⌈(u + γ) * (K : ℝ)⌉₊
  have hjlo_ge : (u / 2) * (K : ℝ) ≤ (j_lo : ℝ) := by
    have h1 : (u - γ) * (K : ℝ) - 1 < (j_lo : ℝ) := by have := Nat.lt_floor_add_one ((u - γ) * (K : ℝ)); dsimp only [j_lo]; linarith only [this]
    have hγu : γ ≤ u / 4 := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left u (1 - u)) (by norm_num))
    have huK : 8 < u * (K : ℝ) := by have := (div_lt_iff₀ hu0).mp hK_gt_u; linarith only [this, mul_comm (K : ℝ) u]
    have h2 : γ * (K : ℝ) ≤ (u / 4) * (K : ℝ) := mul_le_mul_of_nonneg_right hγu (le_of_lt hK_pos)
    linarith only [h1, h2, huK, sub_mul u γ (K : ℝ)]
  have hjlo_ge1 : 1 ≤ j_lo := by
    have huK : 8 < u * (K : ℝ) := by have := (div_lt_iff₀ hu0).mp hK_gt_u; linarith only [this, mul_comm (K : ℝ) u]
    have : (1 : ℝ) < (j_lo : ℝ) := by linarith only [hjlo_ge, huK]
    exact_mod_cast le_of_lt this
  have hjlo_ltK : j_lo < K := by
    have h1 : (j_lo : ℝ) ≤ (u - γ) * (K : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith only [hu_lo_pos, hγ_pos]) (le_of_lt hK_pos))
    have h2 : (u - γ) * (K : ℝ) < (K : ℝ) := by nlinarith only [hu1, hγ_pos, hK_pos]
    exact_mod_cast lt_of_le_of_lt h1 h2
  have hjhi_ge1 : 1 ≤ j_hi := by
    have h1 : (u + γ) * (K : ℝ) ≤ (j_hi : ℝ) := Nat.le_ceil _
    have huK : 8 < u * (K : ℝ) := by have := (div_lt_iff₀ hu0).mp hK_gt_u; linarith only [this, mul_comm (K : ℝ) u]
    have : (1 : ℝ) < (j_hi : ℝ) := by nlinarith only [h1, huK, hγ_pos, hK_pos]
    exact_mod_cast le_of_lt this
  have hjhi_ltK : j_hi + 1 < K := by
    have h1 : (j_hi : ℝ) < (u + γ) * (K : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hγK : 8 < γ * (K : ℝ) := by have := (div_lt_iff₀ hγ_pos).mp hK_gt_γ; linarith only [this, mul_comm (K : ℝ) γ]
    have h2 : (u + 3 * γ) * (K : ℝ) < (K : ℝ) := by nlinarith only [hu_hi_lt1, hK_pos]
    have hR : ((j_hi + 1 : ℕ) : ℝ) < (K : ℝ) := by push_cast; linarith only [h1, hγK, h2]
    exact_mod_cast hR
  have hjhi_ge : (u / 2) * (K : ℝ) ≤ (j_hi : ℝ) := by
    have h1 : (u + γ) * (K : ℝ) ≤ (j_hi : ℝ) := Nat.le_ceil _
    nlinarith only [h1, hu0, hγ_pos, hK_pos]
  obtain ⟨R₁, hR₁⟩ := (Metric.tendsto_atTop.mp (tendsto_discreteArcsineCDF (show 0 ≤ u + 3 * γ by linarith only [hu0, hγ_pos]) (le_of_lt hu_hi_lt1))) (ε / 16) (by positivity)
  obtain ⟨R₂, hR₂⟩ := (Metric.tendsto_atTop.mp (tendsto_discreteArcsineCDF (le_of_lt hu_lo_pos) (show u - 3 * γ ≤ 1 by linarith only [hu1, hγ_pos]))) (ε / 16) (by positivity)
  set d₀ : ℕ := max (max (R₁ + 1) (R₂ + 1))
    (max (⌈(16 * C_L * (K : ℝ) / ε) ^ 2⌉₊ + 2) (⌈(32 * C_s / ε) ^ 2⌉₊ + 2))
  refine ⟨d₀, by omega, fun {d} hd => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  set N : ℕ := K * (2 * d)
  set R : ℕ := K * d
  have hN_eq : N = 2 * R := by dsimp only [N, R]; ring
  have hLind_lt : C_L * (K : ℝ) / Real.sqrt (d : ℝ) < ε / 16 := by
    have h1 : (16 * C_L * (K : ℝ) / ε) ^ 2 < (d : ℝ) := by
      have hle : ⌈(16 * C_L * (K : ℝ) / ε) ^ 2⌉₊ + 2 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
      have hc := Nat.le_ceil ((16 * C_L * (K : ℝ) / ε) ^ 2)
      have hR : (⌈(16 * C_L * (K : ℝ) / ε) ^ 2⌉₊ : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hle
      linarith only [hc, hR]
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    rw [Real.sqrt_sq (by positivity)] at h2
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hd_pos) (by norm_num)]
    have hm := (div_lt_iff₀ hε).mp h2
    linarith only [hm, show ε * Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) * ε by ring]
  have hCs_lt : C_s / Real.sqrt (d : ℝ) < ε / 32 := by
    have h1 : (32 * C_s / ε) ^ 2 < (d : ℝ) := by
      have hle : ⌈(32 * C_s / ε) ^ 2⌉₊ + 2 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
      have hc := Nat.le_ceil ((32 * C_s / ε) ^ 2)
      have hR : (⌈(32 * C_s / ε) ^ 2⌉₊ : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hle
      linarith only [hc, hR]
    have h2 := Real.sqrt_lt_sqrt (by positivity) h1
    rw [Real.sqrt_sq (by positivity)] at h2
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hd_pos) (by norm_num)]
    have hm := (div_lt_iff₀ hε).mp h2
    linarith only [hm, show ε * Real.sqrt (d : ℝ) = Real.sqrt (d : ℝ) * ε by ring]
  -- Helper: on `ssrw`, the positive-tail slab `(∀ k ≥ a_n, W_k > -3η√N) ∧ (∃ k ≥ a_n, W_k ≤ 3η√N)` has prob `< ε / 16`!
  have hslab_pos : ∀ (j : ℕ), 1 ≤ j → j < K → (u / 2) * (K : ℝ) ≤ (j : ℝ) →
      ssrwProb N (fun w =>
        (∀ k, j * (2 * d) ≤ k → k ≤ N → -(3 * η * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ)) ∧
        (∃ k, j * (2 * d) ≤ k ∧ k ≤ N ∧ (ssrwPos k w : ℝ) ≤ 3 * η * Real.sqrt (N : ℝ))) < ε / 16 := by
    intro j hj1 hjK hj_ge
    set a_n : ℕ := j * (2 * d)
    set b_n : ℕ := (K - j) * (2 * d)
    have hN_ab : a_n + b_n = N := by dsimp only [a_n, b_n, N]; rw [← Nat.add_mul, Nat.add_sub_cancel' (le_of_lt hjK)]
    have ha1 : 1 ≤ a_n := Nat.mul_pos hj1 (by omega)
    have hrt_a : 0 < Real.sqrt (a_n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha1)
    set B_fn : (Fin b_n → Bool) → ℝ := fun w₂ =>
      (Finset.image (fun t => -(ssrwPos t w₂ : ℝ)) (Finset.range (b_n + 1))).max' (by simp)
    have hcast : ssrwProb N (fun w =>
          (∀ k, j * (2 * d) ≤ k → k ≤ N → -(3 * η * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ)) ∧
          (∃ k, j * (2 * d) ≤ k ∧ k ≤ N ∧ (ssrwPos k w : ℝ) ≤ 3 * η * Real.sqrt (N : ℝ))) ≤
        ssrwProb (a_n + b_n) (fun w =>
          let w₁ := (ssrwSplitEquiv a_n b_n w).1
          let w₂ := (ssrwSplitEquiv a_n b_n w).2
          B_fn w₂ - 3 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos a_n w₁ : ℝ) ∧
          (ssrwPos a_n w₁ : ℝ) ≤ B_fn w₂ + 3 * η * Real.sqrt (N : ℝ)) := by
      rw [← ssrwProb_cast_eq_as hN_ab]
      apply ssrwProb_mono; intro w ⟨hall, k, hk1, hk2, hkle⟩
      dsimp only
      set w₁ := (ssrwSplitEquiv a_n b_n w).1
      set w₂ := (ssrwSplitEquiv a_n b_n w).2
      have hB_mem : ∃ t₀ ≤ b_n, -(ssrwPos t₀ w₂ : ℝ) = B_fn w₂ := by
        rcases Finset.mem_image.mp (Finset.max'_mem (Finset.image (fun t => -(ssrwPos t w₂ : ℝ)) (Finset.range (b_n + 1))) (by simp)) with ⟨t₀, ht₀, heq⟩
        exact ⟨t₀, by have := Finset.mem_range.mp ht₀; omega, heq⟩
      have hB_ge : ∀ t ≤ b_n, -(ssrwPos t w₂ : ℝ) ≤ B_fn w₂ := fun t ht =>
        Finset.le_max' (Finset.image (fun t => -(ssrwPos t w₂ : ℝ)) (Finset.range (b_n + 1))) _
          (Finset.mem_image_of_mem (fun t => -(ssrwPos t w₂ : ℝ)) (Finset.mem_range.mpr (by omega)))
      constructor
      · rcases hB_mem with ⟨t₀, ht₀, hBt₀⟩
        have h := hall (a_n + t₀) (by omega) (by omega)
        rw [ssrwPos_cast_as hN_ab w (by omega), ssrwPos_split_right_as w ht₀, Int.cast_add] at h
        linarith only [h, hBt₀]
      · rw [ssrwPos_cast_as hN_ab w (by omega), show k = a_n + (k - a_n) by omega,
          ssrwPos_split_right_as w (by omega : k - a_n ≤ b_n), Int.cast_add] at hkle
        have hB := hB_ge (k - a_n) (by omega)
        linarith only [hkle, hB]
    refine lt_of_le_of_lt hcast ?_
    rw [← ssrwExp_indicator, ssrwExp_split_add]; simp only [Equiv.apply_symm_apply]
    have hcond_bd : ∀ w₂ : Fin b_n → Bool,
        ssrwProb a_n (fun w₁ => B_fn w₂ - 3 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos a_n w₁ : ℝ) ∧
          (ssrwPos a_n w₁ : ℝ) ≤ B_fn w₂ + 3 * η * Real.sqrt (N : ℝ)) ≤
        6 * η / Real.sqrt (u / 2) + C_s / Real.sqrt (d : ℝ) := by
      intro w₂
      set a_sl : ℝ := (B_fn w₂ - 3 * η * Real.sqrt (N : ℝ)) / Real.sqrt (a_n : ℝ)
      set b_sl : ℝ := (B_fn w₂ + 3 * η * Real.sqrt (N : ℝ)) / Real.sqrt (a_n : ℝ)
      have hab : a_sl ≤ b_sl := div_le_div_of_nonneg_right (by linarith only [show 0 ≤ 3 * η * Real.sqrt (N : ℝ) by positivity]) (le_of_lt hrt_a)
      have hcongr : ssrwProb a_n (fun w₁ => B_fn w₂ - 3 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos a_n w₁ : ℝ) ∧
            (ssrwPos a_n w₁ : ℝ) ≤ B_fn w₂ + 3 * η * Real.sqrt (N : ℝ)) =
          ssrwProb a_n (fun w₁ => a_sl * Real.sqrt (a_n : ℝ) ≤ (ssrwPos a_n w₁ : ℝ) ∧
            (ssrwPos a_n w₁ : ℝ) ≤ b_sl * Real.sqrt (a_n : ℝ)) :=
        ssrwProb_congr _ fun w₁ => by dsimp only [a_sl, b_sl]; rw [div_mul_cancel₀ _ (ne_of_gt hrt_a), div_mul_cancel₀ _ (ne_of_gt hrt_a)]
      rw [hcongr]
      have hsl := hPosSlab ha1 hab
      have hgap : b_sl - a_sl ≤ 6 * η / Real.sqrt (u / 2) := by
        have h1 : b_sl - a_sl = 6 * η * (Real.sqrt (N : ℝ) / Real.sqrt (a_n : ℝ)) := by dsimp only [a_sl, b_sl]; ring
        have ha_ge_uN : (u / 2) * (N : ℝ) ≤ (a_n : ℝ) := by
          dsimp only [a_n, N]; push_cast
          have hm := mul_le_mul_of_nonneg_right hj_ge (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity)
          linarith only [hm, show (u / 2) * ((K : ℝ) * (2 * (d : ℝ))) = (u / 2) * (K : ℝ) * (2 * (d : ℝ)) by ring]
        have hrt_ge : Real.sqrt (u / 2) * Real.sqrt (N : ℝ) ≤ Real.sqrt (a_n : ℝ) := by
          rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt ha_ge_uN
        have hdiv_le : Real.sqrt (N : ℝ) / Real.sqrt (a_n : ℝ) ≤ 1 / Real.sqrt (u / 2) := by
          rw [div_le_div_iff₀ hrt_a (Real.sqrt_pos.mpr (by positivity)), one_mul, mul_comm]; exact hrt_ge
        rw [h1]; have hm := mul_le_mul_of_nonneg_left hdiv_le (show 0 ≤ 6 * η by positivity)
        refine le_trans hm (le_of_eq (by ring))
      have hCs_a : C_s / Real.sqrt (a_n : ℝ) ≤ C_s / Real.sqrt (d : ℝ) :=
        div_le_div_of_nonneg_left (le_of_lt hCs_pos) (Real.sqrt_pos.mpr hd_pos)
          (Real.sqrt_le_sqrt (by exact_mod_cast (show d ≤ a_n by
            calc d = 1 * d := (one_mul d).symm
              _ ≤ j * (2 * d) := Nat.mul_le_mul hj1 (by omega))))
      linarith only [hsl, hgap, hCs_a]
    have havg : ssrwExp a_n (fun w₁ => ssrwExp b_n (fun w₂ =>
          if B_fn w₂ - 3 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos a_n w₁ : ℝ) ∧
            (ssrwPos a_n w₁ : ℝ) ≤ B_fn w₂ + 3 * η * Real.sqrt (N : ℝ)
          then (1 : ℝ) else 0)) ≤
        6 * η / Real.sqrt (u / 2) + C_s / Real.sqrt (d : ℝ) := by
      unfold ssrwExp
      have hswap : (∑ w₁ : Fin a_n → Bool, (∑ w₂ : Fin b_n → Bool,
            if B_fn w₂ - 3 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos a_n w₁ : ℝ) ∧
              (ssrwPos a_n w₁ : ℝ) ≤ B_fn w₂ + 3 * η * Real.sqrt (N : ℝ)
            then (1 : ℝ) else 0) / (2 : ℝ) ^ b_n) / (2 : ℝ) ^ a_n =
          (∑ w₂ : Fin b_n → Bool, ssrwProb a_n (fun w₁ => B_fn w₂ - 3 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos a_n w₁ : ℝ) ∧
            (ssrwPos a_n w₁ : ℝ) ≤ B_fn w₂ + 3 * η * Real.sqrt (N : ℝ))) / (2 : ℝ) ^ b_n := by
        rw [← Finset.sum_div, Finset.sum_comm, div_div, mul_comm ((2 : ℝ) ^ b_n), ← div_div, Finset.sum_div]
        congr 1; apply Finset.sum_congr rfl; intro w₂ _
        have hind := ssrwExp_indicator a_n (fun w₁ =>
          B_fn w₂ - 3 * η * Real.sqrt (N : ℝ) ≤ (ssrwPos a_n w₁ : ℝ) ∧
          (ssrwPos a_n w₁ : ℝ) ≤ B_fn w₂ + 3 * η * Real.sqrt (N : ℝ))
        unfold ssrwExp at hind; rw [← hind]; congr 1; apply Finset.sum_congr rfl; intro w₁ _; dsimp only; split_ifs <;> rfl
      rw [hswap]
      have hsum := Finset.sum_le_sum (fun w₂ (_ : w₂ ∈ (Finset.univ : Finset (Fin b_n → Bool))) => hcond_bd w₂)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
      have hdiv := div_le_div_of_nonneg_right hsum (show (0 : ℝ) ≤ (2 : ℝ) ^ b_n by positivity)
      rwa [mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ b_n ≠ 0)] at hdiv
    have hη_bd : 6 * η / Real.sqrt (u / 2) < ε / 32 := by
      dsimp only [η]
      have hne : Real.sqrt (u / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have heq : 6 * (ε * Real.sqrt (u / 2) / 512) / Real.sqrt (u / 2) = 3 * ε / 256 := by field_simp [hne]; ring
      linarith only [heq, hε]
    have hlt_tot : 6 * η / Real.sqrt (u / 2) + C_s / Real.sqrt (d : ℝ) < ε / 16 := by linarith only [hη_bd, hCs_lt]
    exact lt_of_le_of_lt havg hlt_tot
  -- By symmetry `w ↦ !w`, negative-tail slab has the EXACT same `< ε / 16` bound!
  have hslab_neg : ∀ (j : ℕ), 1 ≤ j → j < K → (u / 2) * (K : ℝ) ≤ (j : ℝ) →
      ssrwProb N (fun w =>
        (∀ k, j * (2 * d) ≤ k → k ≤ N → (ssrwPos k w : ℝ) < 3 * η * Real.sqrt (N : ℝ)) ∧
        (∃ k, j * (2 * d) ≤ k ∧ k ≤ N ∧ -(3 * η * Real.sqrt (N : ℝ)) ≤ (ssrwPos k w : ℝ))) < ε / 16 := by
    intro j hj1 hjK hj_ge
    rw [← ssrwProb_neg]
    have hcongr : ssrwProb N (fun w =>
          (∀ k, j * (2 * d) ≤ k → k ≤ N → (ssrwPos k (fun i => !w i) : ℝ) < 3 * η * Real.sqrt (N : ℝ)) ∧
          (∃ k, j * (2 * d) ≤ k ∧ k ≤ N ∧ -(3 * η * Real.sqrt (N : ℝ)) ≤ (ssrwPos k (fun i => !w i) : ℝ))) =
        ssrwProb N (fun w =>
          (∀ k, j * (2 * d) ≤ k → k ≤ N → -(3 * η * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ)) ∧
          (∃ k, j * (2 * d) ≤ k ∧ k ≤ N ∧ (ssrwPos k w : ℝ) ≤ 3 * η * Real.sqrt (N : ℝ))) := by
      apply ssrwProb_congr; intro w
      simp only [ssrwPos_neg, Int.cast_neg]
      constructor
      · rintro ⟨h1, k, hk1, hk2, hle⟩; exact ⟨fun m hm1 hm2 => by linarith only [h1 m hm1 hm2], k, hk1, hk2, by linarith only [hle]⟩
      · rintro ⟨h1, k, hk1, hk2, hle⟩; exact ⟨fun m hm1 hm2 => by linarith only [h1 m hm1 hm2], k, hk1, hk2, by linarith only [hle]⟩
    rw [hcongr]; exact hslab_pos j hj1 hjK hj_ge
  have hR_ge1 : R₁ ≤ R := by
    have : R₁ + 1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
    exact le_trans (by omega : R₁ ≤ d) (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right d hK1))
  have hR_ge2 : R₂ ≤ R := by
    have : R₂ + 1 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
    exact le_trans (by omega : R₂ ≤ d) (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right d hK1))
  constructor
  · -- Upper bound!
    have hsw1 := (abs_le.mp (hLind hK1 hd1 (isCoordInterval_tail_pos K j_hi (-(2 * η * Real.sqrt (N : ℝ)))))).2
    have hsw2 := (abs_le.mp (hLind hK1 hd1 (isCoordInterval_tail_neg K j_hi (2 * η * Real.sqrt (N : ℝ))))).2
    have hjhi_le_fl : j_hi * d ≤ ⌊(u + 3 * γ) * (R : ℝ)⌋₊ := by
      have h1 : (j_hi : ℝ) < (u + γ) * (K : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have hγK : 8 < γ * (K : ℝ) := by have := (div_lt_iff₀ hγ_pos).mp hK_gt_γ; linarith only [this, mul_comm (K : ℝ) γ]
      have h2 : (j_hi : ℝ) < (u + 3 * γ) * (K : ℝ) - 1 := by linarith only [h1, hγK]
      have hmul := mul_lt_mul_of_pos_right h2 hd_pos
      have hR_cast : (R : ℝ) = (K : ℝ) * (d : ℝ) := by dsimp only [R]; push_cast; rfl
      have hfl := Nat.lt_floor_add_one ((u + 3 * γ) * (R : ℝ))
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hfl_eq : (u + 3 * γ) * (R : ℝ) = (u + 3 * γ) * ((K : ℝ) * (d : ℝ)) := by rw [hR_cast]
      have hlt_R : ((j_hi * d : ℕ) : ℝ) < (⌊(u + 3 * γ) * (R : ℝ)⌋₊ : ℝ) + 1 := by
        push_cast
        linarith only [hmul, hfl, hfl_eq, hd_ge1, show ((u + 3 * γ) * (K : ℝ) - 1) * (d : ℝ) = (u + 3 * γ) * ((K : ℝ) * (d : ℝ)) - (d : ℝ) by ring]
      have hnat : j_hi * d < ⌊(u + 3 * γ) * (R : ℝ)⌋₊ + 1 := by exact_mod_cast hlt_R
      omega
    have hpos_le : ssrwGridProb K d (fun xs => ∀ r, j_hi ≤ r → r ≤ K → -(2 * η * Real.sqrt (N : ℝ)) < (xs.take r).sum) ≤
        ssrwProb N (fun w => ∀ k, j_hi * (2 * d) ≤ k → k ≤ N → 0 < ssrwPos k w) +
        ssrwProb N (fun w => ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) +
        ssrwProb N (fun w =>
          (∀ k, j_hi * (2 * d) ≤ k → k ≤ N → -(3 * η * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ)) ∧
          (∃ k, j_hi * (2 * d) ≤ k ∧ k ≤ N ∧ (ssrwPos k w : ℝ) ≤ 3 * η * Real.sqrt (N : ℝ))) := by
      unfold ssrwGridProb
      have hmono : ssrwProb N (fun w => ∀ r, j_hi ≤ r → r ≤ K → -(2 * η * Real.sqrt (N : ℝ)) < ((ssrwBlocks K (2 * d) w).take r).sum) ≤
          ssrwProb N (fun w => ((∀ k, j_hi * (2 * d) ≤ k → k ≤ N → 0 < ssrwPos k w) ∨
            (∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|)) ∨
            ((∀ k, j_hi * (2 * d) ≤ k → k ≤ N → -(3 * η * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ)) ∧
             (∃ k, j_hi * (2 * d) ≤ k ∧ k ≤ N ∧ (ssrwPos k w : ℝ) ≤ 3 * η * Real.sqrt (N : ℝ)))) := by
        apply ssrwProb_mono; intro w hall
        by_cases hbad1 : ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
        · exact Or.inl (Or.inr hbad1)
        · push Not at hbad1
          have hgt3 : ∀ k, j_hi * (2 * d) ≤ k → k ≤ N → -(3 * η * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ) := by
            intro k hk1 hk2
            by_cases hkN : k = N
            · subst hkN; have h := hall K (by omega) le_rfl
              rw [ssrwBlocks_take_sum w le_rfl] at h; linarith only [h, show 0 ≤ η * Real.sqrt (N : ℝ) by positivity]
            · set r : ℕ := k / (2 * d); set s : ℕ := k % (2 * d)
              have hrK : r < K := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; dsimp only [N] at hk2 hkN; omega)
              have hs : s < 2 * d := Nat.mod_lt k (by omega)
              have hk_eq : r * (2 * d) + s = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k (2 * d)
              have hr_ge : j_hi ≤ r := Nat.le_div_iff_mul_le (by omega : 0 < 2 * d) |>.mpr hk1
              have h := hall r hr_ge (le_of_lt hrK)
              rw [ssrwBlocks_take_sum w (le_of_lt hrK)] at h
              have hosc := (abs_lt.mp (hbad1 r hrK s (le_of_lt hs))).1
              rw [hk_eq] at hosc; linarith only [h, hosc]
          by_cases hbad2 : ∃ k, j_hi * (2 * d) ≤ k ∧ k ≤ N ∧ (ssrwPos k w : ℝ) ≤ 3 * η * Real.sqrt (N : ℝ)
          · exact Or.inr ⟨hgt3, hbad2⟩
          · left; left; push Not at hbad2; intro k hk1 hk2
            have hR : (0 : ℝ) < (ssrwPos k w : ℝ) := lt_of_le_of_lt (by positivity) (hbad2 k hk1 hk2)
            exact_mod_cast hR
      exact le_trans hmono (le_trans (ssrwProb_union_le N _ _) (add_le_add (ssrwProb_union_le N _ _) le_rfl))
    have hneg_le : ssrwGridProb K d (fun xs => ∀ r, j_hi ≤ r → r ≤ K → (xs.take r).sum < 2 * η * Real.sqrt (N : ℝ)) ≤
        ssrwProb N (fun w => ∀ k, j_hi * (2 * d) ≤ k → k ≤ N → ssrwPos k w < 0) +
        ssrwProb N (fun w => ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) +
        ssrwProb N (fun w =>
          (∀ k, j_hi * (2 * d) ≤ k → k ≤ N → (ssrwPos k w : ℝ) < 3 * η * Real.sqrt (N : ℝ)) ∧
          (∃ k, j_hi * (2 * d) ≤ k ∧ k ≤ N ∧ -(3 * η * Real.sqrt (N : ℝ)) ≤ (ssrwPos k w : ℝ))) := by
      unfold ssrwGridProb
      have hmono : ssrwProb N (fun w => ∀ r, j_hi ≤ r → r ≤ K → ((ssrwBlocks K (2 * d) w).take r).sum < 2 * η * Real.sqrt (N : ℝ)) ≤
          ssrwProb N (fun w => ((∀ k, j_hi * (2 * d) ≤ k → k ≤ N → ssrwPos k w < 0) ∨
            (∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|)) ∨
            ((∀ k, j_hi * (2 * d) ≤ k → k ≤ N → (ssrwPos k w : ℝ) < 3 * η * Real.sqrt (N : ℝ)) ∧
             (∃ k, j_hi * (2 * d) ≤ k ∧ k ≤ N ∧ -(3 * η * Real.sqrt (N : ℝ)) ≤ (ssrwPos k w : ℝ)))) := by
        apply ssrwProb_mono; intro w hall
        by_cases hbad1 : ∃ r < K, ∃ s ≤ 2 * d, η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|
        · exact Or.inl (Or.inr hbad1)
        · push Not at hbad1
          have hlt3 : ∀ k, j_hi * (2 * d) ≤ k → k ≤ N → (ssrwPos k w : ℝ) < 3 * η * Real.sqrt (N : ℝ) := by
            intro k hk1 hk2
            by_cases hkN : k = N
            · subst hkN; have h := hall K (by omega) le_rfl
              rw [ssrwBlocks_take_sum w le_rfl] at h; linarith only [h, show 0 ≤ η * Real.sqrt (N : ℝ) by positivity]
            · set r : ℕ := k / (2 * d); set s : ℕ := k % (2 * d)
              have hrK : r < K := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; dsimp only [N] at hk2 hkN; omega)
              have hs : s < 2 * d := Nat.mod_lt k (by omega)
              have hk_eq : r * (2 * d) + s = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k (2 * d)
              have hr_ge : j_hi ≤ r := Nat.le_div_iff_mul_le (by omega : 0 < 2 * d) |>.mpr hk1
              have h := hall r hr_ge (le_of_lt hrK)
              rw [ssrwBlocks_take_sum w (le_of_lt hrK)] at h
              have hosc := (abs_lt.mp (hbad1 r hrK s (le_of_lt hs))).2
              rw [hk_eq] at hosc; linarith only [h, hosc]
          by_cases hbad2 : ∃ k, j_hi * (2 * d) ≤ k ∧ k ≤ N ∧ -(3 * η * Real.sqrt (N : ℝ)) ≤ (ssrwPos k w : ℝ)
          · exact Or.inr ⟨hlt3, hbad2⟩
          · left; left; push Not at hbad2; intro k hk1 hk2
            have hR : (ssrwPos k w : ℝ) < 0 := lt_of_lt_of_le (hbad2 k hk1 hk2) (by linarith only [show 0 ≤ 3 * η * Real.sqrt (N : ℝ) by positivity])
            exact_mod_cast hR
      exact le_trans hmono (le_trans (ssrwProb_union_le N _ _) (add_le_add (ssrwProb_union_le N _ _) le_rfl))
    have hdisj_sum : ssrwProb N (fun w => ∀ k, j_hi * (2 * d) ≤ k → k ≤ N → 0 < ssrwPos k w) +
        ssrwProb N (fun w => ∀ k, j_hi * (2 * d) ≤ k → k ≤ N → ssrwPos k w < 0) ≤
        ssrwProb N (fun w => ssrwLastZero w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊) := by
      have hjhi_N : j_hi * (2 * d) ≤ N := Nat.mul_le_mul_right (2 * d) (by omega)
      have hdu := ssrwProb_disjoint_union_as N
        (fun w => ∀ k, j_hi * (2 * d) ≤ k → k ≤ N → 0 < ssrwPos k w)
        (fun w => ∀ k, j_hi * (2 * d) ≤ k → k ≤ N → ssrwPos k w < 0)
        (fun w ⟨h1, h2⟩ => by have := h1 N hjhi_N le_rfl; have := h2 N hjhi_N le_rfl; omega)
      rw [← hdu]
      apply ssrwProb_mono; intro w h
      have hle_j : ssrwLastZero w ≤ j_hi * (2 * d) := by
        unfold ssrwLastZero
        rcases h with hpos | hneg
        · exact lastZeroCrossIdx_le_of_pos _ hjhi_N (fun i hi1 hi2 => by exact_mod_cast hpos i hi1 hi2)
        · exact lastZeroCrossIdx_le_of_neg _ hjhi_N (fun i hi1 hi2 => by exact_mod_cast hneg i hi1 hi2)
      have hmul2 : j_hi * (2 * d) = 2 * (j_hi * d) := by ring
      omega
    have hfeller : ssrwProb N (fun w => ssrwLastZero w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊) =
        discreteArcsineCDF R ⌊(u + 3 * γ) * (R : ℝ)⌋₊ := by
      have hcast : ssrwProb N (fun w => ssrwLastZero w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊) =
          ssrwProb (2 * R) (fun w => ssrwLastZero w ≤ 2 * ⌊(u + 3 * γ) * (R : ℝ)⌋₊) := by
        rw [← ssrwProb_cast_eq_as hN_eq]
        apply ssrwProb_congr; intro w
        have heq : ssrwLastZero (fun i : Fin (2 * R) => w ⟨i.val, by omega⟩) = ssrwLastZero w := by
          unfold ssrwLastZero
          have h1 : ∀ m ≤ 2 * R, lastZeroCrossIdx (fun k => (ssrwPos k (fun i : Fin (2 * R) => w ⟨i.val, by omega⟩) : ℝ)) m =
              lastZeroCrossIdx (fun k => (ssrwPos k w : ℝ)) m := by
            intro m hm; induction m with
            | zero => rfl
            | succ m ihm =>
                unfold lastZeroCrossIdx; rw [ihm (by omega), ssrwPos_cast_as hN_eq w (by omega : m + 1 ≤ N), ssrwPos_cast_as hN_eq w (by omega : m ≤ N)]
          have h2 := h1 (2 * R) le_rfl
          simpa only [← hN_eq] using h2
        rw [heq]
      rw [hcast, ssrw_third_arcsine_exact R _ (Nat.floor_le_of_le (by nlinarith only [hu_hi_lt1, show (0 : ℝ) ≤ (R : ℝ) by positivity]))]
    have hlim1 := (abs_lt.mp (by have := hR₁ R hR_ge1; rwa [Real.dist_eq] at this)).2
    have hosc_bd : ssrwProb N (fun w => ∃ r < K, ∃ s ≤ 2 * d,
          η * Real.sqrt (N : ℝ) ≤ |(ssrwPos (r * (2 * d) + s) w : ℝ) - (ssrwPos (r * (2 * d)) w : ℝ)|) ≤
        6 * (K : ℝ) * Real.exp (-(η ^ 2 * (K : ℝ) / 18)) := ssrw_block_osc_bound_as hK1 (show 1 ≤ 2 * d by omega) hη_pos
    have hsl1 := hslab_pos j_hi hjhi_ge1 (by omega) hjhi_ge
    have hsl2 := hslab_neg j_hi hjhi_ge1 (by omega) hjhi_ge
    have hgoal : syrGridProb K d (fun xs => ∀ r, j_hi ≤ r → r ≤ K → -(2 * η * Real.sqrt (N : ℝ)) < (xs.take r).sum) +
        syrGridProb K d (fun xs => ∀ r, j_hi ≤ r → r ≤ K → (xs.take r).sum < 2 * η * Real.sqrt (N : ℝ)) ≤
        (2 / Real.pi) * Real.arcsin (Real.sqrt u) + ε := by
      linarith only [hsw1, hsw2, hLind_lt, hpos_le, hneg_le, hdisj_sum, hfeller, hlim1, hcont_hi, hosc_bd, hosc_lt, hsl1, hsl2, hε]
    exact hgoal
  · -- Lower bound!
    have hsw1 := (abs_le.mp (hLind hK1 hd1 (isCoordInterval_tail_pos K j_lo (2 * η * Real.sqrt (N : ℝ))))).1
    have hsw2 := (abs_le.mp (hLind hK1 hd1 (isCoordInterval_tail_neg K j_lo (-(2 * η * Real.sqrt (N : ℝ)))))).1
    have hfl_lt_jlo : 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊ < j_lo * (2 * d) := by
      have h1 : (u - γ) * (K : ℝ) - 1 < (j_lo : ℝ) := by have := Nat.lt_floor_add_one ((u - γ) * (K : ℝ)); dsimp only [j_lo]; linarith only [this]
      have hγK : 8 < γ * (K : ℝ) := by have := (div_lt_iff₀ hγ_pos).mp hK_gt_γ; linarith only [this, mul_comm (K : ℝ) γ]
      have h2 : (u - 3 * γ) * (K : ℝ) < (j_lo : ℝ) := by linarith only [h1, hγK]
      have hmul := mul_lt_mul_of_pos_right h2 (show (0 : ℝ) < 2 * (d : ℝ) by positivity)
      have hR_cast : (R : ℝ) = (K : ℝ) * (d : ℝ) := by dsimp only [R]; push_cast; rfl
      have hfl := Nat.floor_le (show 0 ≤ (u - 3 * γ) * (R : ℝ) by positivity)
      have hfl_eq : (u - 3 * γ) * (R : ℝ) = (u - 3 * γ) * ((K : ℝ) * (d : ℝ)) := by rw [hR_cast]
      have hlt_R : ((2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊ : ℕ) : ℝ) < ((j_lo * (2 * d) : ℕ) : ℝ) := by
        push_cast
        linarith only [hmul, hfl, hfl_eq, show (u - 3 * γ) * (K : ℝ) * (2 * (d : ℝ)) = 2 * ((u - 3 * γ) * ((K : ℝ) * (d : ℝ))) by ring]
      exact_mod_cast hlt_R
    have hssrw_ge : ssrwProb N (fun w => ssrwLastZero w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) ≤
        ssrwGridProb K d (fun xs => ∀ r, j_lo ≤ r → r ≤ K → 2 * η * Real.sqrt (N : ℝ) < (xs.take r).sum) +
        ssrwGridProb K d (fun xs => ∀ r, j_lo ≤ r → r ≤ K → (xs.take r).sum < -(2 * η * Real.sqrt (N : ℝ))) +
        ssrwProb N (fun w =>
          (∀ k, j_lo * (2 * d) ≤ k → k ≤ N → -(3 * η * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ)) ∧
          (∃ k, j_lo * (2 * d) ≤ k ∧ k ≤ N ∧ (ssrwPos k w : ℝ) ≤ 3 * η * Real.sqrt (N : ℝ))) +
        ssrwProb N (fun w =>
          (∀ k, j_lo * (2 * d) ≤ k → k ≤ N → (ssrwPos k w : ℝ) < 3 * η * Real.sqrt (N : ℝ)) ∧
          (∃ k, j_lo * (2 * d) ≤ k ∧ k ≤ N ∧ -(3 * η * Real.sqrt (N : ℝ)) ≤ (ssrwPos k w : ℝ))) := by
      unfold ssrwGridProb
      have hmono : ssrwProb N (fun w => ssrwLastZero w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) ≤
          ssrwProb N (fun w =>
            (((∀ r, j_lo ≤ r → r ≤ K → 2 * η * Real.sqrt (N : ℝ) < ((ssrwBlocks K (2 * d) w).take r).sum) ∨
              (∀ r, j_lo ≤ r → r ≤ K → ((ssrwBlocks K (2 * d) w).take r).sum < -(2 * η * Real.sqrt (N : ℝ)))) ∨
             ((∀ k, j_lo * (2 * d) ≤ k → k ≤ N → -(3 * η * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ)) ∧
              (∃ k, j_lo * (2 * d) ≤ k ∧ k ≤ N ∧ (ssrwPos k w : ℝ) ≤ 3 * η * Real.sqrt (N : ℝ)))) ∨
            ((∀ k, j_lo * (2 * d) ≤ k → k ≤ N → (ssrwPos k w : ℝ) < 3 * η * Real.sqrt (N : ℝ)) ∧
             (∃ k, j_lo * (2 * d) ≤ k ∧ k ≤ N ∧ -(3 * η * Real.sqrt (N : ℝ)) ≤ (ssrwPos k w : ℝ)))) := by
        apply ssrwProb_mono; intro w hlz
        have hlt_N : 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊ < N := by
          have : j_lo * (2 * d) ≤ N := Nat.mul_le_mul_right _ (le_of_lt hjlo_ltK); omega
        rcases lastZeroCrossIdx_tail_same_sign (fun k => (ssrwPos k w : ℝ)) hlt_N hlz with hpos | hneg
        · have hall_gt : ∀ k, j_lo * (2 * d) ≤ k → k ≤ N → -(3 * η * Real.sqrt (N : ℝ)) < (ssrwPos k w : ℝ) := fun k hk1 hk2 =>
            lt_trans (by linarith only [show 0 < 3 * η * Real.sqrt (N : ℝ) by positivity]) (hpos k (by omega) hk2)
          by_cases hbad : ∃ k, j_lo * (2 * d) ≤ k ∧ k ≤ N ∧ (ssrwPos k w : ℝ) ≤ 3 * η * Real.sqrt (N : ℝ)
          · exact Or.inl (Or.inr ⟨hall_gt, hbad⟩)
          · left; left; left; push Not at hbad; intro r hr1 hr2
            rw [ssrwBlocks_take_sum w hr2]
            have h := hbad (r * (2 * d)) (Nat.mul_le_mul_right _ hr1) (Nat.mul_le_mul_right _ hr2)
            linarith only [h, show 0 ≤ η * Real.sqrt (N : ℝ) by positivity]
        · have hall_lt : ∀ k, j_lo * (2 * d) ≤ k → k ≤ N → (ssrwPos k w : ℝ) < 3 * η * Real.sqrt (N : ℝ) := fun k hk1 hk2 =>
            lt_trans (hneg k (by omega) hk2) (by positivity)
          by_cases hbad : ∃ k, j_lo * (2 * d) ≤ k ∧ k ≤ N ∧ -(3 * η * Real.sqrt (N : ℝ)) ≤ (ssrwPos k w : ℝ)
          · exact Or.inr ⟨hall_lt, hbad⟩
          · left; left; right; push Not at hbad; intro r hr1 hr2
            rw [ssrwBlocks_take_sum w hr2]
            have h := hbad (r * (2 * d)) (Nat.mul_le_mul_right _ hr1) (Nat.mul_le_mul_right _ hr2)
            linarith only [h, show 0 ≤ η * Real.sqrt (N : ℝ) by positivity]
      exact le_trans hmono (le_trans (ssrwProb_union_le N _ _)
        (add_le_add (le_trans (ssrwProb_union_le N _ _) (add_le_add (ssrwProb_union_le N _ _) le_rfl)) le_rfl))
    have hfeller : ssrwProb N (fun w => ssrwLastZero w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) =
        discreteArcsineCDF R ⌊(u - 3 * γ) * (R : ℝ)⌋₊ := by
      have hcast : ssrwProb N (fun w => ssrwLastZero w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) =
          ssrwProb (2 * R) (fun w => ssrwLastZero w ≤ 2 * ⌊(u - 3 * γ) * (R : ℝ)⌋₊) := by
        rw [← ssrwProb_cast_eq_as hN_eq]
        apply ssrwProb_congr; intro w
        have heq : ssrwLastZero (fun i : Fin (2 * R) => w ⟨i.val, by omega⟩) = ssrwLastZero w := by
          unfold ssrwLastZero
          have h1 : ∀ m ≤ 2 * R, lastZeroCrossIdx (fun k => (ssrwPos k (fun i : Fin (2 * R) => w ⟨i.val, by omega⟩) : ℝ)) m =
              lastZeroCrossIdx (fun k => (ssrwPos k w : ℝ)) m := by
            intro m hm; induction m with
            | zero => rfl
            | succ m ihm =>
                unfold lastZeroCrossIdx; rw [ihm (by omega), ssrwPos_cast_as hN_eq w (by omega : m + 1 ≤ N), ssrwPos_cast_as hN_eq w (by omega : m ≤ N)]
          have h2 := h1 (2 * R) le_rfl
          simpa only [← hN_eq] using h2
        rw [heq]
      rw [hcast, ssrw_third_arcsine_exact R _ (Nat.floor_le_of_le (by nlinarith only [hu1, hγ_pos, show (0 : ℝ) ≤ (R : ℝ) by positivity]))]
    have hlim2 := (abs_lt.mp (by have := hR₂ R hR_ge2; rwa [Real.dist_eq] at this)).1
    have hsl1 := hslab_pos j_lo hjlo_ge1 hjlo_ltK hjlo_ge
    have hsl2 := hslab_neg j_lo hjlo_ge1 hjlo_ltK hjlo_ge
    have hgoal : (2 / Real.pi) * Real.arcsin (Real.sqrt u) - ε ≤
        syrGridProb K d (fun xs => ∀ r, j_lo ≤ r → r ≤ K → 2 * η * Real.sqrt (N : ℝ) < (xs.take r).sum) +
        syrGridProb K d (fun xs => ∀ r, j_lo ≤ r → r ≤ K → (xs.take r).sum < -(2 * η * Real.sqrt (N : ℝ))) := by
      linarith only [hsw1, hsw2, hLind_lt, hssrw_ge, hfeller, hlim2, hcont_lo, hsl1, hsl2, hε]
    exact hgoal

end IsCoordIntervalAndLindebergBridge


/-! ### §3 Unconditional Syracuse Lévy Arcsine Laws (`SyracuseArcsineLaws`)

All three Lévy Arcsine laws (First = occupation time, Second = first peak/argmax time, Third = last
zero-crossing time) for the exact Syracuse log-orbit across every horizon `0 < c < 1 / log (4 / 3)`. -/

section SyracuseArcsineLaws

/-- **Syracuse Positive-Time Occupation Fraction** (`First Arcsine` observable):
fraction of steps `j ∈ {1, ..., m}` where the drift-corrected Syracuse log-orbit
`log (syracuseIter j n) - log n + j * log (4 / 3)` is strictly positive. -/
noncomputable def syrOccTime (m n : ℕ) : ℝ :=
  (((Finset.Icc 1 m).filter (fun j =>
    0 < Real.log (syracuseIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ))).card : ℝ) / (m : ℝ)

/-- **Syracuse First Peak / Argmax Time Fraction** (`Second Arcsine` observable):
normalized index `(firstArgmaxIdx f m) / m` of the first global maximum of the drift-corrected
Syracuse log-orbit `j ↦ log (syracuseIter j n) - log n + j * log (4 / 3)` on `{0, ..., m}`. -/
noncomputable def syrArgmaxTime (m n : ℕ) : ℝ :=
  (firstArgmaxIdx (fun j =>
    Real.log (syracuseIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) m : ℝ) / (m : ℝ)

/-- **Syracuse Last Zero-Crossing Time Fraction** (`Third Arcsine` observable):
normalized index `(lastZeroCrossIdx f m) / m` of the last hit or sign change of the drift-corrected
Syracuse log-orbit `j ↦ log (syracuseIter j n) - log n + j * log (4 / 3)` on `{0, ..., m}`. -/
noncomputable def syrLastZeroTime (m n : ℕ) : ℝ :=
  (lastZeroCrossIdx (fun j =>
    Real.log (syracuseIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) m : ℝ) / (m : ℝ)

private theorem log_two_pos_as : 0 < Real.log 2 := Real.log_pos (by norm_num)
private theorem log_three_pos_as : 0 < Real.log 3 := Real.log_pos (by norm_num)
private theorem log_four_thirds_pos_as : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
private theorem log_six_pos_as : 0 < Real.log 6 := Real.log_pos (by norm_num)

private theorem syracuseIncrements_replicate_take_sum_nat_as :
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
          rw [syracuseIncrements_replicate_take_sum_nat_as K d j' (syracuseIter d N) (by omega),
            ← syracuseVals_sum_add d (j' * d) N]
          congr 2; ring

private theorem syracuseIncrements_replicate_length_as :
    ∀ (K d N : ℕ), (syracuseIncrements (List.replicate K d) N).length = K
  | 0, _, _ => rfl
  | K + 1, d, N => by
      rw [List.replicate_succ, syracuseIncrements, List.length_cons,
        syracuseIncrements_replicate_length_as K d (syracuseIter d N)]

private theorem syracuseIncrements_replicate_take_sum_as (K d j N : ℕ) (hj : j ≤ K) :
    (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take j).sum =
      2 * ((j * d : ℕ) : ℝ) - ((syracuseVals (j * d) N).sum : ℝ) := by
  rw [← List.map_take]
  have hsum_map : ∀ (xs : List ℕ),
      (xs.map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).sum =
        (xs.length : ℝ) * (2 * (d : ℝ)) - (xs.sum : ℝ) := by
    intro xs; induction xs with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
  rw [hsum_map, List.length_take, syracuseIncrements_replicate_length_as, Nat.min_eq_left hj,
    syracuseIncrements_replicate_take_sum_nat_as K d j N hj]
  push_cast; ring

private theorem probOddIcc_union_le_as (X : ℕ) (P Q : ℕ → Prop) :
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

private theorem probOddIcc_disjoint_union_as (X : ℕ) (P Q : ℕ → Prop)
    (hd : ∀ N ∈ oddIcc X, ¬ (P N ∧ Q N)) :
    probOddIcc X (fun N => P N ∨ Q N) = probOddIcc X P + probOddIcc X Q := by
  classical
  unfold probOddIcc; rw [← add_div]; congr 1
  have hpart : (@Finset.filter ℕ (fun N => P N ∨ Q N) (Classical.decPred _) (oddIcc X)) =
      (@Finset.filter ℕ P (Classical.decPred _) (oddIcc X)) ∪
        (@Finset.filter ℕ Q (Classical.decPred _) (oddIcc X)) := by
    ext N; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  have hdisj : Disjoint (@Finset.filter ℕ P (Classical.decPred _) (oddIcc X))
      (@Finset.filter ℕ Q (Classical.decPred _) (oddIcc X)) := by
    rw [Finset.disjoint_left]; intro N h1 h2
    exact hd N (Finset.mem_filter.mp h1).1 ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  rw [hpart, Finset.card_union_of_disjoint hdisj, Nat.cast_add]

private theorem probOddIcc_nonneg_as (X : ℕ) (P : ℕ → Prop) : 0 ≤ probOddIcc X P := by
  unfold probOddIcc; positivity

private theorem probOddIcc_le_one_as (X : ℕ) (P : ℕ → Prop) : probOddIcc X P ≤ 1 := by
  classical
  unfold probOddIcc
  by_cases h0 : (oddIcc X).card = 0
  · rw [h0]; simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact_mod_cast Finset.card_filter_le _ _

private theorem probOddIcc_eq_one_of_forall_as {X : ℕ} (hX1 : 1 ≤ X) {P : ℕ → Prop}
    (hP : ∀ N ∈ oddIcc X, P N) : probOddIcc X P = 1 := by
  classical
  unfold probOddIcc
  have hcard_pos : 0 < (oddIcc X).card := by rw [oddIcc_card_eq]; omega
  have hfilt : (@Finset.filter ℕ P (Classical.decPred _) (oddIcc X)) = oddIcc X := by
    ext N; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hP N
  rw [hfilt, div_self (ne_of_gt (Nat.cast_pos.mpr hcard_pos))]

private theorem probIcc_nonneg_as (X : ℕ) (P : ℕ → Prop) : 0 ≤ probIcc X P := by
  unfold probIcc; positivity

private theorem probIcc_le_one_as (X : ℕ) (P : ℕ → Prop) : probIcc X P ≤ 1 := by
  classical
  unfold probIcc
  by_cases h0 : X = 0
  · rw [h0]; simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    have hle : (@Finset.filter ℕ P (Classical.decPred _) (Finset.Icc 1 X)).card ≤ (Finset.Icc 1 X).card :=
      Finset.card_filter_le _ _
    rw [Nat.card_Icc] at hle
    exact_mod_cast (show (@Finset.filter ℕ P (Classical.decPred _) (Finset.Icc 1 X)).card ≤ X by omega)

private theorem probIcc_eq_one_of_forall_as {X : ℕ} (hX1 : 1 ≤ X) {P : ℕ → Prop}
    (hP : ∀ n ∈ Finset.Icc 1 X, P n) : probIcc X P = 1 := by
  classical
  unfold probIcc
  have hfilt : (@Finset.filter ℕ P (Classical.decPred _) (Finset.Icc 1 X)) = Finset.Icc 1 X := by
    ext n; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hP n
  rw [hfilt, Nat.card_Icc, show X + 1 - 1 = X by omega, div_self (ne_of_gt (Nat.cast_pos.mpr hX1))]

/-- Universal boundary completion: if a monotone `[0, 1]`-valued CDF family `F X u` converges to
`(2 / π) arcsin(√u)` for every `u ∈ (0, 1)` and equals `1` at `u = 1` for large `X`, then it
converges to `(2 / π) arcsin(√u)` for ALL `u ∈ [0, 1]`. -/
private theorem tendsto_arcsine_of_Ioo_as (F : ℕ → ℝ → ℝ)
    (h0 : ∀ X u, 0 ≤ F X u)
    (hmono : ∀ X {u₁ u₂}, u₁ ≤ u₂ → F X u₁ ≤ F X u₂)
    (h1 : ∀ᶠ X in Filter.atTop, F X 1 = 1)
    (hIoo : ∀ {u : ℝ}, 0 < u → u < 1 →
      Filter.Tendsto (fun X => F X u) Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u)))) :
    ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      Filter.Tendsto (fun X => F X u) Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) := by
  intro u hu0 hu1
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · rw [Real.sqrt_zero, Real.arcsin_zero, mul_zero]
    rw [Metric.tendsto_atTop]; intro ε hε
    have hcont : Continuous (fun t : ℝ => (2 / Real.pi) * Real.arcsin (Real.sqrt t)) :=
      continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_sqrt)
    have ht0 : Filter.Tendsto (fun t : ℝ => (2 / Real.pi) * Real.arcsin (Real.sqrt t)) (nhds 0) (nhds 0) := by
      have := hcont.tendsto 0; rwa [Real.sqrt_zero, Real.arcsin_zero, mul_zero] at this
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp ht0 (ε / 2) (by positivity)
    set u' : ℝ := min (1 / 2) (δ / 2)
    have hu'_pos : 0 < u' := lt_min (by norm_num) (by positivity)
    have hu'_lt1 : u' < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hlim_u' : (2 / Real.pi) * Real.arcsin (Real.sqrt u') < ε / 2 := by
      have hd := hδ (show dist u' 0 < δ by rw [Real.dist_eq, sub_zero, abs_of_pos hu'_pos]; linarith only [min_le_right (1 / 2 : ℝ) (δ / 2), hδ_pos])
      rw [Real.dist_eq, sub_zero] at hd; exact (abs_lt.mp hd).2
    obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp (hIoo hu'_pos hu'_lt1)) (ε / 2) (by positivity)
    refine ⟨X₀, fun X hX => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 X 0)]
    have hle := hmono X (le_of_lt hu'_pos)
    have hX' := (abs_lt.mp (by have := hX₀ X hX; rwa [Real.dist_eq] at this)).2
    linarith only [hle, hX', hlim_u']
  · rcases eq_or_lt_of_le hu1 with rfl | hu_lt1
    · have hval : (2 / Real.pi) * Real.arcsin (Real.sqrt 1) = 1 := by
        rw [Real.sqrt_one, Real.arcsin_one]; field_simp [ne_of_gt Real.pi_pos]
      rw [hval]
      exact tendsto_const_nhds.congr' (h1.mono fun _ h => h.symm)
    · exact hIoo hu_pos hu_lt1

/-- **Uniform Syracuse Grid TV Coupling (`syr_grid_tv_oddIcc_as`)**:
Couples ANY event `E : List ℝ → Prop` on the `K`-grid Syracuse increments `List.replicate K d`
(`d = ⌊(c / K) log X⌋₊`) on `oddIcc X` directly to `syrGridProb K d E` within `< ε`, while
simultaneously guaranteeing `d₀ ≤ d`, `K * d ≤ ⌊c log X⌋₊`, `⌊c log X⌋₊ - K * d ≤ d`, and
`c * log X ≤ 2 * (K * d)`. -/
private theorem syr_grid_tv_oddIcc_as {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {K d₀ : ℕ} (hK : 1 ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let d := ⌊(c / (K : ℝ)) * Real.log (X : ℝ)⌋₊
      1 ≤ d ∧ d₀ ≤ d ∧ K * d ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
        ⌊c * Real.log (X : ℝ)⌋₊ - K * d ≤ d ∧
        c * Real.log (X : ℝ) ≤ 2 * ((K * d : ℕ) : ℝ) ∧
        ∀ (E : List ℝ → Prop),
          |probOddIcc X (fun N => E ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
            syrGridProb K d E| < ε := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set ε_c : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hεc_pos : 0 < ε_c := by
    dsimp only [ε_c]; have := (lt_div_iff₀ log_four_thirds_pos_as).mp hc1; linarith
  have htvBeta_pos : 0 < tvBeta := div_pos (by norm_num) log_two_pos_as
  set ρ : ℝ := min ((2 / 5 : ℝ) * tvBeta) (c / (4 * (K : ℝ)))
  have hρ_pos : 0 < ρ := lt_min (mul_pos (by norm_num) htvBeta_pos) (by positivity)
  have hρ_le : ρ ≤ (2 / 5 : ℝ) * tvBeta := min_le_left _ _
  have hρ_le_c : ρ ≤ c / (4 * (K : ℝ)) := min_le_right _ _
  obtain ⟨D_1, L_0, C_dyn, hD1_pos, hL0_400, hCdyn_pos, htv⟩ := tv_donsker_increments 1 le_rfl hρ_pos hρ_le
  set K_sh : ℕ := ⌈Real.log (16 / ε) / Real.log 2⌉₊ + 2
  have h2Ksh_gt : 16 / ε < (2 : ℝ) ^ K_sh := by
    have h1 : Real.log (16 / ε) / Real.log 2 < (K_sh : ℝ) := by
      have hc := Nat.le_ceil (Real.log (16 / ε) / Real.log 2)
      have h2 : (⌈Real.log (16 / ε) / Real.log 2⌉₊ : ℝ) + 1 ≤ (K_sh : ℝ) := by
        exact_mod_cast (show ⌈Real.log (16 / ε) / Real.log 2⌉₊ + 1 ≤ K_sh by omega)
      linarith only [hc, h2]
    have h2 := Real.exp_lt_exp.mpr ((div_lt_iff₀ log_two_pos_as).mp h1)
    rwa [Real.exp_log (by positivity), ← Real.log_pow, Real.exp_log (by positivity)] at h2
  set M_sh : ℝ := ((K_sh : ℝ) + 2) * Real.log 2
  set L_thr : ℝ := max (max (max (max (2 * (K : ℝ) * ((K : ℝ) + (d₀ : ℝ) + 4) / c) (2 * L_0 / ε_c))
    (8 * (K : ℝ) * C_dyn / (ε * ε_c) + 4))
    (max (8 * M_sh / ε_c + 4) ((16 * (K : ℝ) * D_1 / ε_c) ^ 4 + 4))) 4
  set X₀ : ℕ := max (⌈Real.exp L_thr⌉₊ + 2) (4 * 2 ^ K_sh + 4)
  refine ⟨X₀, by omega, fun {X} hX => ?_⟩
  dsimp only
  have hX2 : 2 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX_ge_sh : 4 * 2 ^ K_sh + 4 ≤ X := le_trans (le_max_right _ _) hX
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L_thr ≤ L := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_left _ _) hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_ge4 : 4 ≤ L := le_trans (le_max_right _ _) hL_ge
  have hL_pos : 0 < L := by linarith only [hL_ge4]
  set d : ℕ := ⌊(c / (K : ℝ)) * L⌋₊
  have hcKL_ge : 2 * ((K : ℝ) + (d₀ : ℝ) + 4) ≤ (c / (K : ℝ)) * L := by
    have h1 : 2 * (K : ℝ) * ((K : ℝ) + (d₀ : ℝ) + 4) / c ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hL_ge
    have h2 := (div_le_iff₀ hc0).mp h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]; nlinarith only [h2, hc0, hK_pos]
  have hd_ge_half : (c / (2 * (K : ℝ))) * L ≤ (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
    have h1 : 2 ≤ (c / (K : ℝ)) * L := by linarith only [hcKL_ge, hK_pos, Nat.cast_nonneg (α := ℝ) d₀]
    have hhalf : (c / (2 * (K : ℝ))) * L = ((c / (K : ℝ)) * L) / 2 := by ring
    linarith only [hlt, h1, hhalf]
  have hd_ge_Kd0 : K + d₀ + 1 ≤ d := by
    have h1 : ((K + d₀ + 1 : ℕ) : ℝ) ≤ (c / (K : ℝ)) * L - 1 := by
      push_cast; linarith only [hcKL_ge, hK_pos, Nat.cast_nonneg (α := ℝ) d₀]
    have hlt := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
    have h2 : ((K + d₀ + 1 : ℕ) : ℝ) < (d : ℝ) + 1 := by linarith only [h1, hlt]
    have : K + d₀ + 1 < d + 1 := by exact_mod_cast h2
    omega
  have hd1 : 1 ≤ d := by omega
  have hd_ge_d0 : d₀ ≤ d := by omega
  have hKd_le : K * d ≤ ⌊c * L⌋₊ := by
    have h1 : ((K * d : ℕ) : ℝ) ≤ c * L := by
      rw [Nat.cast_mul]
      have h2 := Nat.floor_le (show 0 ≤ (c / (K : ℝ)) * L by positivity)
      have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hK_pos)
      have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
      dsimp only [d]; linarith only [h3, hrew]
    exact Nat.le_floor h1
  have htail_le : ⌊c * L⌋₊ - K * d ≤ d := by
    have h1 : c * L - (K : ℝ) < ((K * d : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      have h2 := Nat.lt_floor_add_one ((c / (K : ℝ)) * L)
      have h3 := mul_lt_mul_of_pos_left h2 hK_pos
      have hrew : (K : ℝ) * ((c / (K : ℝ)) * L) = c * L := by field_simp [ne_of_gt hK_pos]
      linarith only [h3, hrew, mul_add (K : ℝ) (d : ℝ) 1]
    have hfl : (⌊c * L⌋₊ : ℝ) ≤ c * L := Nat.floor_le (by positivity)
    have hlt : (⌊c * L⌋₊ : ℝ) < ((K * d + K : ℕ) : ℝ) := by push_cast at h1 ⊢; linarith only [h1, hfl]
    have hnat : ⌊c * L⌋₊ < K * d + K := by exact_mod_cast hlt
    omega
  have hcL_le_2Kd : c * L ≤ 2 * ((K * d : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    have h1 := mul_le_mul_of_nonneg_left hd_ge_half (show 0 ≤ 2 * (K : ℝ) by positivity)
    have hrew : 2 * (K : ℝ) * ((c / (2 * (K : ℝ))) * L) = c * L := by field_simp [ne_of_gt hK_pos]
    linarith only [h1, hrew, show 2 * (K : ℝ) * (d : ℝ) = 2 * ((K : ℝ) * (d : ℝ)) by ring]
  refine ⟨hd1, hd_ge_d0, hKd_le, htail_le, hcL_le_2Kd, fun E => ?_⟩
  set L_end : ℝ := (ε_c / 2) * L
  have hLend_ge_L0 : L_0 ≤ L_end := by
    have h1 : 2 * L_0 / ε_c ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hL_ge
    have h2 := (div_le_iff₀ hεc_pos).mp h1
    dsimp only [L_end]; linarith only [h2]
  have htv_err_lt : (K : ℝ) * C_dyn * L_end ^ (-(1 : ℝ)) < ε / 4 := by
    have hLend_pos : 0 < L_end := by dsimp only [L_end]; positivity
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hLend_pos]
    have h1 : 8 * (K : ℝ) * C_dyn / (ε * ε_c) + 4 ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)) |>.trans hL_ge
    have h2 : 8 * (K : ℝ) * C_dyn / (ε * ε_c) < L := by linarith only [h1]
    have h3 := (div_lt_iff₀ (mul_pos hε hεc_pos)).mp h2
    dsimp only [L_end]
    linarith only [h3, show ε / 4 * (ε_c / 2 * L) = L * (ε * ε_c) / 8 by ring]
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
        nlinarith only [hX_le, hXk1, h2p, h2k_pos]
      have hlog1 := Real.log_le_log hX_pos h1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog1
      dsimp only [M_sh, L]; linarith only [hlog1, log_two_pos_as]
    have hMsh_le : M_sh ≤ (ε_c / 4) * L := by
      have h1 : 8 * M_sh / ε_c + 4 ≤ L :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hL_ge
      have h2 := (div_le_iff₀ hεc_pos).mp (show 8 * M_sh / ε_c ≤ L by linarith only [h1])
      have hnn : 0 ≤ ε_c * L := mul_nonneg (le_of_lt hεc_pos) (le_of_lt hL_pos)
      linarith only [h2, mul_comm L ε_c, hnn]
    have hsqrt_le : (K : ℝ) * D_1 * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤ (ε_c / 4) * L := by
      have hlogXk_pos : 0 < Real.log (Xk : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Xk by omega))
      have hlog_le_2rt : Real.log L ≤ 2 * Real.sqrt L := by
        have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
        have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
          calc Real.log L = Real.log (Real.sqrt L ^ 2) := by rw [Real.sq_sqrt (le_of_lt hL_pos)]
            _ = 2 * Real.log (Real.sqrt L) := by rw [Real.log_pow]; norm_num
        linarith only [h1, h2]
      have hprod_le : Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)) ≤ 2 * L * Real.sqrt L := by
        have hloglog : Real.log (Real.log (Xk : ℝ)) ≤ Real.log L := Real.log_le_log hlogXk_pos hlogXk_le
        have h1 : Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)) ≤ Real.log (Xk : ℝ) * (2 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left (le_trans hloglog hlog_le_2rt) (le_of_lt hlogXk_pos)
        have h2 : Real.log (Xk : ℝ) * (2 * Real.sqrt L) ≤ L * (2 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_right hlogXk_le (by positivity)
        linarith only [h1, h2]
      have hrt4 : 16 * (K : ℝ) * D_1 / ε_c ≤ Real.sqrt (Real.sqrt L) := by
        have h1 : (16 * (K : ℝ) * D_1 / ε_c) ^ 4 ≤ L := by
          have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hL_ge
          linarith only [this]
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
            have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
              have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
              rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h; linarith only [h]
            have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith only [hlog2_ge]
            exact le_trans hlog4 (Real.log_le_log (by norm_num) (by exact_mod_cast hXk_ge))
          exact mul_nonneg (le_of_lt hlogXk_pos) (Real.log_nonneg h1)
        rw [mul_pow, Real.sq_sqrt hnonneg]
        have h4 : 16 * (K : ℝ) * D_1 ≤ ε_c * Real.sqrt (Real.sqrt L) := by
          have := (div_le_iff₀ hεc_pos).mp hrt4; linarith only [this, mul_comm (Real.sqrt (Real.sqrt L)) ε_c]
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
        mul_le_mul_of_nonneg_right hKd_R (le_of_lt log_four_thirds_pos_as)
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
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hc0, hK_pos]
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
  linarith only [hodd_tv, htv_err_lt, hcore_lt, hε]

/-- **Syracuse Good Path Package (`syr_arc_good_event_as`)**:
Given `0 < c < 1 / log (4 / 3)`, `η > 0`, `ε > 0`, and minimum grid size `K₀ ≥ 1`, produces a fixed
grid size `K ≥ K₀` such that for any further `d₀ : ℕ`, eventually in `X` (`d = ⌊(c / K) log X⌋₊`,
`m = ⌊c log X⌋₊`, `N_grid = K * (2 * d)`), BOTH the TV grid coupling to `syrGridProb K d` holds
within `< ε` AND the uniform linearization + `d`-modulus Good Event holds with error `< ε`! -/
private theorem syr_arc_good_event_as {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (K₀ : ℕ) :
    ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧ ∀ (d₀ : ℕ), ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
      let L := Real.log (X : ℝ)
      let m := ⌊c * L⌋₊
      let d := ⌊(c / (K : ℝ)) * L⌋₊
      let N_grid := K * (2 * d)
      1 ≤ d ∧ d₀ ≤ d ∧ 1 ≤ m ∧ K * d ≤ m ∧ m - K * d ≤ d ∧
        (∀ (E : List ℝ → Prop),
          |probOddIcc X (fun N => E ((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
            syrGridProb K d E| < ε) ∧
        probOddIcc X (fun N =>
          ¬ (∀ j ≤ m, ∀ r ≤ K, Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d →
              |(Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) / Real.log 2 -
                (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ))| <
                (3 * η / 4) * Real.sqrt (N_grid : ℝ))) < ε := by
  obtain ⟨K_log, hKlog_pos, hlog⟩ := probOddIcc_log_orbit_approx 1 le_rfl hc0 hc1
  obtain ⟨C_t, hCt_pos, htight⟩ := collatz_donsker_tightness_walk hc0 hc1 1 le_rfl
  set η_w : ℝ := (η / 2) * Real.sqrt (c / 2)
  have hηw_pos : 0 < η_w := by positivity
  set α_t : ℝ := η_w ^ 2 / (972 * c)
  have hαt_pos : 0 < α_t := by positivity
  set K_min : ℕ := ⌈25 * c * Real.log 2 / (1 - c * Real.log (4 / 3 : ℝ))⌉₊ + 2
  set K : ℕ := max (max K₀ 1) (max K_min (⌈144 / (α_t ^ 2 * ε)⌉₊ + 2))
  have hK_ge_K0 : K₀ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK_ge_min : K_min ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  refine ⟨K, hK_ge_K0, hK1, fun d₀ => ?_⟩
  obtain ⟨X_tv, hXtv2, htv⟩ := syr_grid_tv_oddIcc_as hc0 hc1 hK1 hε
  set L_thr : ℝ := max (max (max 4 (4 * K_log / ε + 2)) (max (4 * C_t * (K : ℝ) / ε + 2) (((54 * α_t * (K : ℝ)) / η_w) ^ 2 + 2)))
    (max (4 / c + 2) ((8 / (η * Real.log 2)) ^ 2 / c + 2))
  set X₀ : ℕ := max X_tv (⌈Real.exp L_thr⌉₊ + 2)
  refine ⟨X₀, by omega, fun {X} hX => ?_⟩
  dsimp only
  have hX_tv : X_tv ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := by omega
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L_thr ≤ L := by
    have h1 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_max_right _ _ |>.trans hX)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_ge4 : 4 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge))
  have hL_pos : 0 < L := by linarith only [hL_ge4]
  rcases htv hX_tv with ⟨hd1, hd_d0, hKd_le, htail_le, hcL_le_2Kd, htv_E⟩
  set m : ℕ := ⌊c * L⌋₊
  set d : ℕ := ⌊(c / (K : ℝ)) * L⌋₊
  set N_grid : ℕ := K * (2 * d)
  have hm1 : 1 ≤ m := by
    have : 1 ≤ K * d := Nat.mul_pos hK1 hd1
    exact le_trans this hKd_le
  refine ⟨hd1, hd_d0, hm1, hKd_le, htail_le, htv_E, ?_⟩
  -- Bound B1: linearization `|Δ_j| > 1` (`< ε / 2`)
  set ε_c : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hεc_pos : 0 < ε_c := by dsimp only [ε_c]; have := (lt_div_iff₀ log_four_thirds_pos_as).mp hc1; linarith
  set B1 : ℕ → Prop := fun N => ∃ j ≤ m,
    1 < |Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)|
  have hB1_lt : probOddIcc X B1 < ε / 2 := by
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hrpow_le1 : (X : ℝ) ^ (-(ε_c / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX_ge1 (by linarith only [hεc_pos])
    have hsub : probOddIcc X B1 ≤ probOddIcc X (fun N => ∃ j ≤ m,
        (X : ℝ) ^ (-(ε_c / 4)) < Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
      apply probOddIcc_mono; intro N hN ⟨j, hjm, hgt⟩
      have hodd : Odd N := (Finset.mem_filter.mp hN).2
      have hnn : 0 ≤ Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) := by
        linarith only [log_syracuseIter_ge_linear (k := j) hodd]
      rw [abs_of_nonneg hnn] at hgt
      exact ⟨j, hjm, lt_of_le_of_lt hrpow_le1 hgt⟩
    have hbd := hlog hX2 le_rfl
    have hbd' : probOddIcc X (fun N => ∃ j ≤ m,
        (X : ℝ) ^ (-(ε_c / 4)) < Real.log (syracuseIter j N : ℝ) -
          (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
        K_log * L ^ (-(1 : ℝ)) := by simpa only [Nat.cast_one] using hbd
    have hlt : K_log * L ^ (-(1 : ℝ)) < ε / 2 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_div_iff₀ hL_pos (by norm_num)]
      have h1 : 4 * K_log / ε + 2 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL_ge))
      have h2 := (div_lt_iff₀ hε).mp (show 4 * K_log / ε < L by linarith only [h1])
      linarith only [h2, mul_comm L ε, hKlog_pos]
    linarith only [hsub, hbd', hlt]
  -- Bound B2: `d`-modulus of normalized Syracuse walk ≥ `η_w` (`< ε / 2`)
  set B2 : ℕ → Prop := fun N => ∃ i j : ℕ, i ≤ m ∧ j ≤ m ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ d ∧
    η_w ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * L) -
           (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * L)|
  have hB2_lt : probOddIcc X B2 < ε / 2 := by
    have ht := htight hX2 hK_ge_min hηw_pos
    have hmin_eq : min (η_w ^ 2 * (K : ℝ) / (972 * c)) (η_w * Real.sqrt L / 54) = α_t * (K : ℝ) := by
      have heq1 : η_w ^ 2 * (K : ℝ) / (972 * c) = α_t * (K : ℝ) := by dsimp only [α_t]; ring
      rw [heq1, min_eq_left_iff]
      have h1 : ((54 * α_t * (K : ℝ)) / η_w) ^ 2 + 2 ≤ L :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge))
      have hrt := Real.sqrt_le_sqrt (show ((54 * α_t * (K : ℝ)) / η_w) ^ 2 ≤ L by linarith only [h1])
      rw [Real.sqrt_sq (by positivity)] at hrt
      have h2 := (div_le_iff₀ hηw_pos).mp hrt
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 54)]
      linarith only [h2, mul_comm (Real.sqrt L) η_w]
    have hexp_lt : 12 * (K : ℝ) * Real.exp (-(α_t * (K : ℝ))) < ε / 4 := by
      have h1 := exp_neg_le_two_div_sq_as (mul_pos hαt_pos hK_pos)
      have hK_gt : 144 / (α_t ^ 2 * ε) < (K : ℝ) := by
        have hle : ⌈144 / (α_t ^ 2 * ε)⌉₊ + 2 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
        have hc := Nat.le_ceil (144 / (α_t ^ 2 * ε))
        have hR : (⌈144 / (α_t ^ 2 * ε)⌉₊ : ℝ) + 2 ≤ (K : ℝ) := by exact_mod_cast hle
        linarith only [hc, hR]
      have h3 : 12 * (K : ℝ) * (2 / (α_t * (K : ℝ)) ^ 2) = 24 / (α_t ^ 2 * (K : ℝ)) := by
        field_simp [ne_of_gt hαt_pos, ne_of_gt hK_pos]; ring
      have h4 : 24 / (α_t ^ 2 * (K : ℝ)) < ε / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hm := (div_lt_iff₀ (show 0 < α_t ^ 2 * ε by positivity)).mp hK_gt
        linarith only [hm, show ε * (α_t ^ 2 * (K : ℝ)) = (K : ℝ) * (α_t ^ 2 * ε) by ring, hε, hαt_pos]
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * (K : ℝ) by positivity)
      linarith only [hm, h3, h4]
    have hpoly_lt : C_t * (K : ℝ) * L ^ (-(1 : ℝ)) < ε / 4 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_div_iff₀ hL_pos (by norm_num)]
      have h1 : 4 * C_t * (K : ℝ) / ε + 2 ≤ L :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL_ge))
      have h2 := (div_lt_iff₀ hε).mp (show 4 * C_t * (K : ℝ) / ε < L by linarith only [h1])
      linarith only [h2, mul_comm L ε, hCt_pos, hK_pos]
    rw [hmin_eq] at ht
    have ht' : probOddIcc X B2 ≤ 12 * (K : ℝ) * Real.exp (-(α_t * (K : ℝ))) + C_t * (K : ℝ) * L ^ (-(1 : ℝ)) := by
      dsimp only [B2, m, d, L]; simpa only [Nat.cast_one] using ht
    linarith only [ht', hexp_lt, hpoly_lt]
  -- Deterministic constants: `1 / log 2 < (η / 4) √N_grid` and `η_w √(2 L) ≤ (η / 2) √N_grid`!
  have hNgrid_ge_cL : c * L ≤ (N_grid : ℝ) := by
    have : N_grid = 2 * (K * d) := by dsimp only [N_grid]; ring
    rw [this, Nat.cast_mul, Nat.cast_ofNat]; exact hcL_le_2Kd
  have h1_log2_lt : 1 / Real.log 2 < (η / 4) * Real.sqrt (N_grid : ℝ) := by
    have hsq : (8 / (η * Real.log 2)) ^ 2 < c * L := by
      have h1 : (8 / (η * Real.log 2)) ^ 2 / c + 2 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge)
      have h2 := (div_lt_iff₀ hc0).mp (show (8 / (η * Real.log 2)) ^ 2 / c < L by linarith only [h1])
      linarith only [h2, mul_comm L c]
    have hrt := Real.sqrt_lt_sqrt (by positivity) (lt_of_lt_of_le hsq hNgrid_ge_cL)
    rw [Real.sqrt_sq (by have := log_two_pos_as; positivity)] at hrt
    rw [div_lt_iff₀ log_two_pos_as]
    have hm := (div_lt_iff₀ (mul_pos hη log_two_pos_as)).mp hrt
    linarith only [hm, show (η / 4) * Real.sqrt (N_grid : ℝ) * Real.log 2 = Real.sqrt (N_grid : ℝ) * (η * Real.log 2) / 4 by ring]
  have hηw_rt : η_w * Real.sqrt (2 * L) ≤ (η / 2) * Real.sqrt (N_grid : ℝ) := by
    have hprod : η_w * Real.sqrt (2 * L) = (η / 2) * Real.sqrt (c * L) := by
      dsimp only [η_w]
      rw [mul_assoc, ← Real.sqrt_mul (by positivity), show (c / 2) * (2 * L) = c * L by ring]
    rw [hprod]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNgrid_ge_cL) (by positivity)
  have hsub : probOddIcc X (fun N =>
        ¬ (∀ j ≤ m, ∀ r ≤ K, Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d →
            |(Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) / Real.log 2 -
              (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ))| <
              (3 * η / 4) * Real.sqrt (N_grid : ℝ))) ≤
      probOddIcc X (fun N => B1 N ∨ B2 N) := by
    apply probOddIcc_mono; intro N _ hnot
    by_cases h1 : B1 N
    · exact Or.inl h1
    · by_cases h2 : B2 N
      · exact Or.inr h2
      · exfalso; apply hnot
        dsimp only [B1, B2] at h1 h2; push Not at h1 h2
        intro j hjm r hrK hdist
        have hrd_m : r * d ≤ m := le_trans (Nat.mul_le_mul_right d hrK) hKd_le
        have hΔ := h1 j hjm
        have hosc := h2 j (r * d) hjm hrd_m hdist
        have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
          rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
        have hident : (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) / Real.log 2 -
            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) =
            (Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) / Real.log 2 := by
          rw [hlog43]; field_simp [ne_of_gt log_two_pos_as]; ring
        have hpart1 : |(Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) / Real.log 2 -
            (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))| < (η / 4) * Real.sqrt (N_grid : ℝ) := by
          rw [hident, abs_div, abs_of_pos log_two_pos_as]
          exact lt_of_le_of_lt (div_le_div_of_nonneg_right hΔ (le_of_lt log_two_pos_as)) h1_log2_lt
        have hpart2 : |(2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) -
            (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ))| < (η / 2) * Real.sqrt (N_grid : ℝ) := by
          rw [← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * L)),
            div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * L))] at hosc
          exact lt_of_lt_of_le hosc hηw_rt
        have htri := abs_sub_le
          ((Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) / Real.log 2)
          (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ))
          (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ))
        linarith only [htri, hpart1, hpart2]
  have hu := probOddIcc_union_le_as X B1 B2
  linarith only [hsub, hu, hB1_lt, hB2_lt]

/-- **Unconditional Syracuse First Lévy Arcsine Law (Occupation Time)**:
For every `0 < c < 1 / log (4 / 3)` and every `u ∈ [0, 1]`, the proportion of odd integers
`N ∈ [1, X]` whose drift-corrected Syracuse log-orbit spends at most fraction `u` of steps
`1, ..., ⌊c log X⌋₊` strictly above `0` converges to `(2 / π) arcsin(√u)`. -/
theorem syracuse_first_arcsine_law {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N => syrOccTime ⌊c * Real.log (X : ℝ)⌋₊ N ≤ u))
      Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) := by
  refine tendsto_arcsine_of_Ioo_as
    (fun X v => probOddIcc X (fun N => syrOccTime ⌊c * Real.log (X : ℝ)⌋₊ N ≤ v))
    (fun X v => probOddIcc_nonneg_as X _)
    (fun X {_ _} h12 => probOddIcc_mono X (fun _ _ h => le_trans h h12)) ?_ ?_ hu0 hu1
  · -- Eventually `u = 1` gives probability `1` identically!
    filter_upwards [Filter.eventually_ge_atTop (⌈Real.exp (2 / c)⌉₊ + 2)] with X hX
    have hX1 : 1 ≤ X := by omega
    apply probOddIcc_eq_one_of_forall_as hX1; intro N _
    unfold syrOccTime
    set m : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
    have hm_pos : 0 < m := by
      have h1 : Real.exp (2 / c) ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
      have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
      have h3 : 2 ≤ c * Real.log (X : ℝ) := by have := (div_le_iff₀ hc0).mp h2; linarith only [this, mul_comm (Real.log (X : ℝ)) c]
      exact Nat.pos_of_ne_zero (by intro h0; dsimp only [m] at h0; have := Nat.lt_floor_add_one (c * Real.log (X : ℝ)); rw [h0] at this; norm_num at this; linarith only [h3, this])
    rw [div_le_one (Nat.cast_pos.mpr hm_pos)]
    have hle : ((Finset.Icc 1 m).filter (fun j => 0 < Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ))).card ≤
        (Finset.Icc 1 m).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc, show m + 1 - 1 = m by omega] at hle
    exact_mod_cast hle
  · -- Core `0 < u < 1` case via `syrGrid_first_arcsine_bounds_as` + `syr_arc_good_event_as`!
    intro v hv0 hv1
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨γ, η, hγ_pos, hγ_lt, hη_pos, K₀, _, hgrid⟩ :=
      syrGrid_first_arcsine_bounds_as hv0 hv1 (show 0 < ε / 4 by positivity)
    obtain ⟨K, hK_ge, hK1, hgood_pkg⟩ :=
      syr_arc_good_event_as hc0 hc1 hη_pos (show 0 < ε / 4 by positivity) (max K₀ (⌈8 / γ⌉₊ + 4))
    have hK_ge_K0 : K₀ ≤ K := le_trans (le_max_left _ _) hK_ge
    have hγK : 8 < γ * (K : ℝ) := by
      have h1 : ⌈8 / γ⌉₊ + 4 ≤ K := le_trans (le_max_right _ _) hK_ge
      have h2 := Nat.le_ceil (8 / γ)
      have h3 : (⌈8 / γ⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast h1
      have h4 := (div_lt_iff₀ hγ_pos).mp (show 8 / γ < (K : ℝ) by linarith only [h2, h3])
      linarith only [h4, mul_comm (K : ℝ) γ]
    obtain ⟨d₀, _, hd₀_bd⟩ := hgrid hK_ge_K0
    obtain ⟨X₀, _, hX₀⟩ := hgood_pkg d₀
    refine ⟨X₀, fun X hX => ?_⟩
    rcases hX₀ hX with ⟨hd1, hd_ge_d0, hm1, hKd_le, htail_le, htv_E, hbad_lt⟩
    set L : ℝ := Real.log (X : ℝ)
    set m : ℕ := ⌊c * L⌋₊
    set d : ℕ := ⌊(c / (K : ℝ)) * L⌋₊
    set N_grid : ℕ := K * (2 * d)
    set j_lo : ℕ := ⌊(v - γ) * (K : ℝ)⌋₊
    set j_hi : ℕ := ⌈(v + γ) * (K : ℝ)⌉₊
    rcases hd₀_bd hd_ge_d0 with ⟨hgrid_up, hgrid_lo⟩
    set Good : ℕ → Prop := fun N =>
      ∀ j ≤ m, ∀ r ≤ K, Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d →
        |(Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) / Real.log 2 -
          (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ))| <
          (3 * η / 4) * Real.sqrt (N_grid : ℝ)
    set F_syr : ℕ → ℕ → ℝ := fun N j =>
      Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)
    -- Upper bound: `syrOccTime m N ≤ v ∧ Good N` ⇒ grid occ > `η √N_grid` ≤ `j_hi`!
    have hup_inc : probOddIcc X (fun N => syrOccTime m N ≤ v) ≤
        probOddIcc X (fun N => ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N_grid : ℝ) <
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum)).card ≤ j_hi) +
        probOddIcc X (fun N => ¬ Good N) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_as X _ _)
      intro N _ hocc
      by_cases hg : Good N
      · left
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hocc_cnt : (((Finset.Icc 1 m).filter (fun j => 0 < F_syr N j)).card : ℝ) ≤ v * (m : ℝ) := by
          unfold syrOccTime at hocc; exact (div_le_iff₀ hm_pos).mp hocc
        set S_pos : Finset ℕ := (Finset.Icc 1 (K - 1)).filter (fun r => η * Real.sqrt (N_grid : ℝ) <
          2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ))
        have hbi_sub : S_pos.biUnion (fun r => (Finset.range d).image (fun s => r * d + s)) ⊆
            (Finset.Icc 1 m).filter (fun j => 0 < F_syr N j) := by
          intro j hj
          rcases Finset.mem_biUnion.mp hj with ⟨r, hr, hjr⟩
          rcases Finset.mem_image.mp hjr with ⟨s, hs, rfl⟩
          rcases Finset.mem_filter.mp hr with ⟨hrI, hgt⟩
          rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrK⟩
          have hs' : s < d := Finset.mem_range.mp hs
          have hj_le_m : r * d + s ≤ m := by
            calc r * d + s ≤ r * d + d := by omega
              _ = (r + 1) * d := by ring
              _ ≤ K * d := Nat.mul_le_mul_right d (by omega)
              _ ≤ m := hKd_le
          have hj1 : 1 ≤ r * d + s := le_trans (Nat.mul_pos hr1 hd1) (Nat.le_add_right _ _)
          have hdist : Int.natAbs (((r * d + s : ℕ) : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d := by
            have : ((r * d + s : ℕ) : ℤ) - ((r * d : ℕ) : ℤ) = (s : ℤ) := by push_cast; ring
            rw [this, Int.natAbs_natCast]; omega
          have hlow := (abs_lt.mp (hg (r * d + s) hj_le_m r (by omega) hdist)).1
          have hdiv_pos : 0 < F_syr N (r * d + s) / Real.log 2 := by
            dsimp only [F_syr]; linarith only [hgt, hlow, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
          have hF_pos : 0 < F_syr N (r * d + s) := (div_pos_iff_of_pos_right log_two_pos_as).mp hdiv_pos
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj_le_m⟩, hF_pos⟩
        have hpair : Set.PairwiseDisjoint (↑S_pos : Set ℕ) (fun r => (Finset.range d).image (fun s => r * d + s)) := by
          intro r₁ _ r₂ _ hne; show Disjoint _ _
          rw [Finset.disjoint_left]; intro j h1 h2
          rcases Finset.mem_image.mp h1 with ⟨s₁, hs₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨s₂, hs₂, heq⟩
          have := Finset.mem_range.mp hs₁; have := Finset.mem_range.mp hs₂
          have hq1 : (r₁ * d + s₁) / d = r₁ := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd1, Nat.div_eq_of_lt (by omega), zero_add]
          have hq2 : (r₂ * d + s₂) / d = r₂ := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd1, Nat.div_eq_of_lt (by omega), zero_add]
          exact hne (by rw [← hq1, ← heq, hq2])
        have hcard_bi : (S_pos.biUnion (fun r => (Finset.range d).image (fun s => r * d + s))).card = d * S_pos.card := by
          rw [Finset.card_biUnion hpair]
          have heach : ∀ r ∈ S_pos, ((Finset.range d).image (fun s => r * d + s)).card = d := fun r _ => by
            rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
          rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        have hdS_le : (d : ℝ) * (S_pos.card : ℝ) ≤ v * (m : ℝ) := by
          have hnat := le_trans (le_of_eq hcard_bi.symm) (Finset.card_le_card hbi_sub)
          have hR : (d : ℝ) * (S_pos.card : ℝ) ≤ (((Finset.Icc 1 m).filter (fun j => 0 < F_syr N j)).card : ℝ) := by exact_mod_cast hnat
          linarith only [hR, hocc_cnt]
        have hm_le_K1d : (m : ℝ) ≤ ((K : ℝ) + 1) * (d : ℝ) := by
          have hnat : m ≤ (K + 1) * d := by rw [Nat.add_mul, one_mul]; omega
          exact_mod_cast hnat
        have hS_le : (S_pos.card : ℝ) ≤ v * ((K : ℝ) + 1) := by
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          have h1 : (d : ℝ) * (S_pos.card : ℝ) ≤ (d : ℝ) * (v * ((K : ℝ) + 1)) := by
            have := mul_le_mul_of_nonneg_left hm_le_K1d (le_of_lt hv0)
            linarith only [hdS_le, this, show v * (((K : ℝ) + 1) * (d : ℝ)) = (d : ℝ) * (v * ((K : ℝ) + 1)) by ring]
          exact le_of_mul_le_mul_left h1 hd_pos
        have hcnt_le : ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N_grid : ℝ) <
            (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum)).card ≤ S_pos.card + 1 := by
          have hsub : (Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N_grid : ℝ) <
              (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum) ⊆
              insert K S_pos := by
            intro r hr
            rcases Finset.mem_filter.mp hr with ⟨hrI, hgt⟩
            rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrK⟩
            rw [syracuseIncrements_replicate_take_sum_as K d r N hrK] at hgt
            by_cases hEq : r = K
            · exact Finset.mem_insert.mpr (Or.inl hEq)
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, by omega⟩, hgt⟩))
          exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le K S_pos)
        have hjhi_ge : (v + γ) * (K : ℝ) ≤ (j_hi : ℝ) := Nat.le_ceil _
        have htot_R : (((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N_grid : ℝ) <
            (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum)).card : ℝ) ≤ (j_hi : ℝ) := by
          have hcR : (((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N_grid : ℝ) <
              (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum)).card : ℝ) ≤ (S_pos.card : ℝ) + 1 := by
            exact_mod_cast hcnt_le
          linarith only [hcR, hS_le, hjhi_ge, hγK, hv1, mul_add v (K : ℝ) 1, add_mul v γ (K : ℝ)]
        exact_mod_cast htot_R
      · exact Or.inr hg
    -- Lower bound: grid occ > `-η √N_grid` ≤ `j_lo` ∧ `Good N` ⇒ `syrOccTime m N ≤ v`!
    have hlo_inc : probOddIcc X (fun N => ((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N_grid : ℝ)) <
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum)).card ≤ j_lo) ≤
        probOddIcc X (fun N => syrOccTime m N ≤ v) + probOddIcc X (fun N => ¬ Good N) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_as X _ _)
      intro N _ hgrid_ok
      by_cases hg : Good N
      · left
        set S_nneg : Finset ℕ := (Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N_grid : ℝ)) <
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum)
        have hsub_all : (Finset.Icc 1 m).filter (fun j => 0 < F_syr N j) ⊆
            (Finset.range d ∪ Finset.Icc (K * d) m) ∪
              S_nneg.biUnion (fun r => (Finset.range d).image (fun s => r * d + s)) := by
          intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hjI, hF_pos⟩
          rcases Finset.mem_Icc.mp hjI with ⟨hj1, hjm⟩
          by_cases hj_lo : j < d
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hj_lo))
          · by_cases hj_hi : K * d ≤ j
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hj_hi, hjm⟩))
            · apply Finset.mem_union_right
              set r : ℕ := j / d; set s : ℕ := j % d
              have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hj_lo) hd1
              have hrK : r < K := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
              have hs : s < d := Nat.mod_lt j hd1
              have hj_eq : r * d + s = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j d
              have hdist : Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d := by
                have : (j : ℤ) - ((r * d : ℕ) : ℤ) = (s : ℤ) := by
                  have hZ : (r * d + s : ℤ) = (j : ℤ) := by exact_mod_cast hj_eq
                  push_cast at hZ ⊢; linarith only [hZ]
                rw [this, Int.natAbs_natCast]; omega
              have hhi := (abs_lt.mp (hg j hjm r (le_of_lt hrK) hdist)).2
              have hdiv_pos : 0 < F_syr N j / Real.log 2 := div_pos hF_pos log_two_pos_as
              have hr_mem : r ∈ S_nneg := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, le_of_lt hrK⟩, ?_⟩
                rw [syracuseIncrements_replicate_take_sum_as K d r N (le_of_lt hrK)]
                dsimp only [F_syr] at hdiv_pos; linarith only [hdiv_pos, hhi, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
              exact Finset.mem_biUnion.mpr ⟨r, hr_mem, Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, hj_eq⟩⟩
        have hcard_le : ((Finset.Icc 1 m).filter (fun j => 0 < F_syr N j)).card ≤ d + (d + 1) + d * j_lo := by
          refine le_trans (Finset.card_le_card hsub_all) (le_trans (Finset.card_union_le _ _) ?_)
          have h1 : (Finset.range d ∪ Finset.Icc (K * d) m).card ≤ d + (d + 1) := by
            refine le_trans (Finset.card_union_le _ _) ?_
            rw [Finset.card_range, Nat.card_Icc]; omega
          have h2 : (S_nneg.biUnion (fun r => (Finset.range d).image (fun s => r * d + s))).card ≤ d * j_lo := by
            refine le_trans Finset.card_biUnion_le ?_
            have hle_each : ∀ r ∈ S_nneg, ((Finset.range d).image (fun s => r * d + s)).card ≤ d := fun r _ =>
              le_trans Finset.card_image_le (by rw [Finset.card_range])
            have hs := Finset.sum_le_sum hle_each
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm S_nneg.card d] at hs
            exact le_trans hs (Nat.mul_le_mul_left d hgrid_ok)
          omega
        unfold syrOccTime
        rw [div_le_iff₀ (Nat.cast_pos.mpr hm1)]
        have hcR : (((Finset.Icc 1 m).filter (fun j => 0 < F_syr N j)).card : ℝ) ≤ (d : ℝ) * ((j_lo : ℝ) + 3) := by
          have hnat : ((Finset.Icc 1 m).filter (fun j => 0 < F_syr N j)).card ≤ d * (j_lo + 3) := by
            have : d * (j_lo + 3) = d * j_lo + 3 * d := by ring
            omega
          exact_mod_cast hnat
        have hjlo_le : (j_lo : ℝ) ≤ (v - γ) * (K : ℝ) :=
          Nat.floor_le (mul_nonneg (by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left v (1 - v)) (by norm_num)); linarith only [this, hv0]) (Nat.cast_nonneg K))
        have hKd_R : (K : ℝ) * (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hKd_le
        have hmul1 : (d : ℝ) * ((j_lo : ℝ) + 3) ≤ v * ((K : ℝ) * (d : ℝ)) := by
          have h1 : (j_lo : ℝ) + 3 ≤ v * (K : ℝ) := by linarith only [hjlo_le, hγK, sub_mul v γ (K : ℝ)]
          have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) d)
          linarith only [h2, show (d : ℝ) * (v * (K : ℝ)) = v * ((K : ℝ) * (d : ℝ)) by ring]
        have hmul2 := mul_le_mul_of_nonneg_left hKd_R (le_of_lt hv0)
        dsimp only [F_syr] at hcR; linarith only [hcR, hmul1, hmul2]
      · exact Or.inr hg
    have htv1 := (abs_lt.mp (htv_E (fun xs => ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N_grid : ℝ) < (xs.take r).sum)).card ≤ j_hi))).2
    have htv2 := (abs_lt.mp (htv_E (fun xs => ((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N_grid : ℝ)) < (xs.take r).sum)).card ≤ j_lo))).1
    rw [Real.dist_eq]; apply abs_lt.mpr; constructor
    · linarith only [hlo_inc, htv2, hgrid_lo, hbad_lt, hε]
    · linarith only [hup_inc, htv1, hgrid_up, hbad_lt, hε]

/-- **Unconditional Syracuse Second Lévy Arcsine Law (First Peak / Argmax Time)**:
For every `0 < c < 1 / log (4 / 3)` and every `u ∈ [0, 1]`, the proportion of odd integers
`N ∈ [1, X]` whose drift-corrected Syracuse log-orbit achieves its first global maximum on
`{0, ..., ⌊c log X⌋₊}` at normalized time `≤ u` converges to `(2 / π) arcsin(√u)`. -/
theorem syracuse_second_arcsine_law {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N => syrArgmaxTime ⌊c * Real.log (X : ℝ)⌋₊ N ≤ u))
      Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) := by
  refine tendsto_arcsine_of_Ioo_as
    (fun X v => probOddIcc X (fun N => syrArgmaxTime ⌊c * Real.log (X : ℝ)⌋₊ N ≤ v))
    (fun X v => probOddIcc_nonneg_as X _)
    (fun X {_ _} h12 => probOddIcc_mono X (fun _ _ h => le_trans h h12)) ?_ ?_ hu0 hu1
  · filter_upwards [Filter.eventually_ge_atTop (⌈Real.exp (2 / c)⌉₊ + 2)] with X hX
    have hX1 : 1 ≤ X := by omega
    apply probOddIcc_eq_one_of_forall_as hX1; intro N _
    unfold syrArgmaxTime
    set m : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
    have hm_pos : 0 < m := by
      have h1 : Real.exp (2 / c) ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
      have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
      have h3 : 2 ≤ c * Real.log (X : ℝ) := by have := (div_le_iff₀ hc0).mp h2; linarith only [this, mul_comm (Real.log (X : ℝ)) c]
      exact Nat.pos_of_ne_zero (by intro h0; dsimp only [m] at h0; have := Nat.lt_floor_add_one (c * Real.log (X : ℝ)); rw [h0] at this; norm_num at this; linarith only [h3, this])
    rw [div_le_one (Nat.cast_pos.mpr hm_pos)]
    exact_mod_cast firstArgmaxIdx_le _ m
  · intro v hv0 hv1
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨γ, η, hγ_pos, hγ_lt, hη_pos, K₀, _, hgrid⟩ :=
      syrGrid_second_arcsine_bounds_as hv0 hv1 (show 0 < ε / 4 by positivity)
    obtain ⟨K, hK_ge, hK1, hgood_pkg⟩ :=
      syr_arc_good_event_as hc0 hc1 hη_pos (show 0 < ε / 4 by positivity) (max K₀ (⌈8 / γ⌉₊ + 4))
    have hK_ge_K0 : K₀ ≤ K := le_trans (le_max_left _ _) hK_ge
    have hγK : 8 < γ * (K : ℝ) := by
      have h1 : ⌈8 / γ⌉₊ + 4 ≤ K := le_trans (le_max_right _ _) hK_ge
      have h2 := Nat.le_ceil (8 / γ)
      have h3 : (⌈8 / γ⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast h1
      have h4 := (div_lt_iff₀ hγ_pos).mp (show 8 / γ < (K : ℝ) by linarith only [h2, h3])
      linarith only [h4, mul_comm (K : ℝ) γ]
    obtain ⟨d₀, _, hd₀_bd⟩ := hgrid hK_ge_K0
    obtain ⟨X₀, _, hX₀⟩ := hgood_pkg d₀
    refine ⟨X₀, fun X hX => ?_⟩
    rcases hX₀ hX with ⟨hd1, hd_ge_d0, hm1, hKd_le, htail_le, htv_E, hbad_lt⟩
    set L : ℝ := Real.log (X : ℝ)
    set m : ℕ := ⌊c * L⌋₊
    set d : ℕ := ⌊(c / (K : ℝ)) * L⌋₊
    set N_grid : ℕ := K * (2 * d)
    set j_lo : ℕ := ⌊(v - γ) * (K : ℝ)⌋₊
    set j_hi : ℕ := ⌈(v + γ) * (K : ℝ)⌉₊
    rcases hd₀_bd hd_ge_d0 with ⟨hgrid_up, hgrid_lo⟩
    have hjlo_ltK : j_lo < K := by
      have h1 : (j_lo : ℝ) ≤ (v - γ) * (K : ℝ) :=
        Nat.floor_le (mul_nonneg (by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left v (1 - v)) (by norm_num)); linarith only [this, hv0]) (Nat.cast_nonneg K))
      have h2 : (v - γ) * (K : ℝ) < (K : ℝ) := by nlinarith only [hv1, hγ_pos, show (0 : ℝ) < (K : ℝ) from Nat.cast_pos.mpr hK1]
      exact_mod_cast lt_of_le_of_lt h1 h2
    have hvm_lt_jhi : v * (m : ℝ) < ((j_hi * d : ℕ) : ℝ) := by
      have hm_le : (m : ℝ) ≤ ((K : ℝ) + 1) * (d : ℝ) := by
        have : m ≤ (K + 1) * d := by rw [Nat.add_mul, one_mul]; omega
        exact_mod_cast this
      have hjhi_ge : (v + γ) * (K : ℝ) ≤ (j_hi : ℝ) := Nat.le_ceil _
      have h1 : v * ((K : ℝ) + 1) < (j_hi : ℝ) := by linarith only [hjhi_ge, hγK, hv1, mul_add v (K : ℝ) 1, add_mul v γ (K : ℝ)]
      have h2 := mul_lt_mul_of_pos_right h1 (Nat.cast_pos.mpr hd1)
      have h3 := mul_le_mul_of_nonneg_left hm_le (le_of_lt hv0)
      push_cast; linarith only [h2, h3, show v * (((K : ℝ) + 1) * (d : ℝ)) = v * ((K : ℝ) + 1) * (d : ℝ) by ring]
    have hjlo_lt_vm : ((j_lo * d : ℕ) : ℝ) ≤ v * (m : ℝ) := by
      have hjlo_le : (j_lo : ℝ) ≤ (v - γ) * (K : ℝ) :=
        Nat.floor_le (mul_nonneg (by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left v (1 - v)) (by norm_num)); linarith only [this, hv0]) (Nat.cast_nonneg K))
      have hKd_R : ((K * d : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hKd_le
      have h1 : (j_lo : ℝ) ≤ v * (K : ℝ) := by linarith only [hjlo_le, hγK, sub_mul v γ (K : ℝ)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) d)
      have h3 := mul_le_mul_of_nonneg_left hKd_R (le_of_lt hv0)
      push_cast at h3 ⊢; linarith only [h2, h3, show v * ((K : ℝ) * (d : ℝ)) = v * (K : ℝ) * (d : ℝ) by ring]
    set Good : ℕ → Prop := fun N =>
      ∀ j ≤ m, ∀ r ≤ K, Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d →
        |(Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) / Real.log 2 -
          (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ))| <
          (3 * η / 4) * Real.sqrt (N_grid : ℝ)
    set F_syr : ℕ → ℕ → ℝ := fun N j =>
      Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)
    -- Upper bound: `syrArgmaxTime m N ≤ v ∧ Good N` ⇒ grid argmax-gap `-(4 η √N_grid)` at `j_hi`!
    have hup_inc : probOddIcc X (fun N => syrArgmaxTime m N ≤ v) ≤
        probOddIcc X (fun N => ∃ r₁ ≤ j_hi, ∀ r₂, j_hi < r₂ → r₂ ≤ K →
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r₂).sum +
            (-(4 * η * Real.sqrt (N_grid : ℝ))) ≤
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r₁).sum) +
        probOddIcc X (fun N => ¬ Good N) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_as X _ _)
      intro N _ harg
      by_cases hg : Good N
      · left
        set k_star : ℕ := firstArgmaxIdx (F_syr N) m
        have hk_le_m : k_star ≤ m := firstArgmaxIdx_le (F_syr N) m
        have hk_le_vm : (k_star : ℝ) ≤ v * (m : ℝ) := by
          unfold syrArgmaxTime at harg; exact (div_le_iff₀ (Nat.cast_pos.mpr hm1)).mp harg
        have hk_lt_jhi : k_star < j_hi * d := by exact_mod_cast lt_of_le_of_lt hk_le_vm hvm_lt_jhi
        set r₁ : ℕ := k_star / d
        have hr₁_le : r₁ ≤ j_hi := le_of_lt (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk_lt_jhi))
        have hjhi_le_K : j_hi ≤ K := by
          have h1 : (j_hi : ℝ) < (v + γ) * (K : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          have h2 : v + 2 * γ < 1 := by
            have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_right v (1 - v)) (by norm_num))
            linarith only [this, hv1]
          have h3 : (v + 2 * γ) * (K : ℝ) < (K : ℝ) := by nlinarith only [h2, show (0 : ℝ) < (K : ℝ) from Nat.cast_pos.mpr hK1]
          have h4 : (j_hi : ℝ) < (K : ℝ) := by linarith only [h1, hγK, h3]
          exact_mod_cast le_of_lt h4
        have hdist1 : Int.natAbs ((k_star : ℤ) - ((r₁ * d : ℕ) : ℤ)) ≤ d := by
          have heq : r₁ * d + k_star % d = k_star := by rw [Nat.mul_comm]; exact Nat.div_add_mod k_star d
          have hsub : (k_star : ℤ) - ((r₁ * d : ℕ) : ℤ) = ((k_star % d : ℕ) : ℤ) := by
            have hZ : (r₁ * d + k_star % d : ℤ) = (k_star : ℤ) := by exact_mod_cast heq
            push_cast at hZ ⊢; linarith only [hZ]
          rw [hsub, Int.natAbs_natCast]; exact le_of_lt (Nat.mod_lt k_star hd1)
        refine ⟨r₁, hr₁_le, fun r₂ hr₂1 hr₂2 => ?_⟩
        rw [syracuseIncrements_replicate_take_sum_as K d r₂ N hr₂2,
          syracuseIncrements_replicate_take_sum_as K d r₁ N (le_trans hr₁_le hjhi_le_K)]
        have hmax := firstArgmaxIdx_is_max (F_syr N) m (r₂ * d) (le_trans (Nat.mul_le_mul_right d hr₂2) hKd_le)
        have hmax_div : F_syr N (r₂ * d) / Real.log 2 ≤ F_syr N k_star / Real.log 2 :=
          div_le_div_of_nonneg_right hmax (le_of_lt log_two_pos_as)
        have hg1 := (abs_lt.mp (hg k_star hk_le_m r₁ (le_trans hr₁_le hjhi_le_K) hdist1)).2
        have hg2 := (abs_lt.mp (hg (r₂ * d) (le_trans (Nat.mul_le_mul_right d hr₂2) hKd_le) r₂ hr₂2 (by simp))).1
        dsimp only [F_syr] at hmax_div
        linarith only [hmax_div, hg1, hg2, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
      · exact Or.inr hg
    -- Lower bound: grid argmax-gap `4 η √N_grid` at `j_lo` ∧ `Good N` ⇒ `syrArgmaxTime m N ≤ v`!
    have hlo_inc : probOddIcc X (fun N => ∃ r₁ ≤ j_lo, ∀ r₂, j_lo < r₂ → r₂ ≤ K →
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r₂).sum +
            (4 * η * Real.sqrt (N_grid : ℝ)) ≤
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r₁).sum) ≤
        probOddIcc X (fun N => syrArgmaxTime m N ≤ v) + probOddIcc X (fun N => ¬ Good N) := by
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_as X _ _)
      intro N _ ⟨r₁, hr₁, hall⟩
      by_cases hg : Good N
      · left
        have harg_le : firstArgmaxIdx (F_syr N) m ≤ j_lo * d := by
          by_contra hgt; push Not at hgt
          set k₂ : ℕ := firstArgmaxIdx (F_syr N) m
          have hk₂_le : k₂ ≤ m := firstArgmaxIdx_le (F_syr N) m
          set r₂ : ℕ := min K (k₂ / d + 1)
          have hr₂_gt : j_lo < r₂ := by
            dsimp only [r₂]; rw [lt_min_iff]; refine ⟨hjlo_ltK, ?_⟩
            have hq : j_lo ≤ k₂ / d := (Nat.le_div_iff_mul_le hd1).mpr (le_of_lt hgt)
            omega
          have hr₂_le : r₂ ≤ K := min_le_left _ _
          have hdist2 : Int.natAbs ((k₂ : ℤ) - ((r₂ * d : ℕ) : ℤ)) ≤ d := by
            by_cases hleK : k₂ / d + 1 ≤ K
            · have hr₂_eq : r₂ = k₂ / d + 1 := min_eq_right hleK
              have heq : (k₂ / d) * d + k₂ % d = k₂ := by rw [Nat.mul_comm]; exact Nat.div_add_mod k₂ d
              have hle : k₂ ≤ r₂ * d := by rw [hr₂_eq, Nat.add_mul, one_mul]; have := Nat.mod_lt k₂ hd1; omega
              have hdiff : r₂ * d - k₂ ≤ d := by rw [hr₂_eq, Nat.add_mul, one_mul]; omega
              have hZ : (k₂ : ℤ) - ((r₂ * d : ℕ) : ℤ) = -(((r₂ * d - k₂ : ℕ) : ℤ)) := by
                have : ((r₂ * d : ℕ) : ℤ) = (k₂ : ℤ) + ((r₂ * d - k₂ : ℕ) : ℤ) := by exact_mod_cast (Nat.add_sub_of_le hle).symm
                linarith only [this]
              rw [hZ, Int.natAbs_neg, Int.natAbs_natCast]; exact hdiff
            · have hr₂_eq : r₂ = K := min_eq_left (by omega)
              have hle : K * d ≤ k₂ := by
                have hq : K ≤ k₂ / d := by omega
                exact (Nat.le_div_iff_mul_le hd1).mp hq
              have hdiff : k₂ - K * d ≤ d := by omega
              have hZ : (k₂ : ℤ) - ((r₂ * d : ℕ) : ℤ) = ((k₂ - K * d : ℕ) : ℤ) := by
                rw [hr₂_eq]
                have : (k₂ : ℤ) = (K * d : ℤ) + ((k₂ - K * d : ℕ) : ℤ) := by exact_mod_cast (Nat.add_sub_of_le hle).symm
                push_cast at this ⊢; linarith only [this]
              rw [hZ, Int.natAbs_natCast]; exact hdiff
          have hgap := hall r₂ hr₂_gt hr₂_le
          rw [syracuseIncrements_replicate_take_sum_as K d r₂ N hr₂_le,
            syracuseIncrements_replicate_take_sum_as K d r₁ N (le_trans hr₁ (le_of_lt hjlo_ltK))] at hgap
          have hg2 := (abs_lt.mp (hg k₂ hk₂_le r₂ hr₂_le hdist2)).2
          have hg1 := (abs_lt.mp (hg (r₁ * d) (le_trans (Nat.mul_le_mul_right d (le_trans hr₁ (le_of_lt hjlo_ltK))) hKd_le)
            r₁ (le_trans hr₁ (le_of_lt hjlo_ltK)) (by simp))).1
          have hmax := firstArgmaxIdx_is_max (F_syr N) m (r₁ * d)
            (le_trans (Nat.mul_le_mul_right d (le_trans hr₁ (le_of_lt hjlo_ltK))) hKd_le)
          have hmax_div : F_syr N (r₁ * d) / Real.log 2 ≤ F_syr N k₂ / Real.log 2 :=
            div_le_div_of_nonneg_right hmax (le_of_lt log_two_pos_as)
          dsimp only [F_syr] at hmax_div
          linarith only [hgap, hg1, hg2, hmax_div, show 0 < η * Real.sqrt (N_grid : ℝ) by positivity]
        unfold syrArgmaxTime
        rw [div_le_iff₀ (Nat.cast_pos.mpr hm1)]
        have hR : ((firstArgmaxIdx (F_syr N) m : ℕ) : ℝ) ≤ ((j_lo * d : ℕ) : ℝ) := Nat.cast_le.mpr harg_le
        dsimp only [F_syr] at hR; linarith only [hR, hjlo_lt_vm]
      · exact Or.inr hg
    have htv1 := (abs_lt.mp (htv_E (fun xs => ∃ r₁ ≤ j_hi, ∀ r₂, j_hi < r₂ → r₂ ≤ K →
      (xs.take r₂).sum + (-(4 * η * Real.sqrt (N_grid : ℝ))) ≤ (xs.take r₁).sum))).2
    have htv2 := (abs_lt.mp (htv_E (fun xs => ∃ r₁ ≤ j_lo, ∀ r₂, j_lo < r₂ → r₂ ≤ K →
      (xs.take r₂).sum + (4 * η * Real.sqrt (N_grid : ℝ)) ≤ (xs.take r₁).sum))).1
    rw [Real.dist_eq]; apply abs_lt.mpr; constructor
    · linarith only [hlo_inc, htv2, hgrid_lo, hbad_lt, hε]
    · linarith only [hup_inc, htv1, hgrid_up, hbad_lt, hε]

/-- **Unconditional Syracuse Third Lévy Arcsine Law (Last Zero-Crossing Time)**:
For every `0 < c < 1 / log (4 / 3)` and every `u ∈ [0, 1]`, the proportion of odd integers
`N ∈ [1, X]` whose drift-corrected Syracuse log-orbit has its last zero-crossing on
`{0, ..., ⌊c log X⌋₊}` at normalized time `≤ u` converges to `(2 / π) arcsin(√u)`. -/
theorem syracuse_third_arcsine_law {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N => syrLastZeroTime ⌊c * Real.log (X : ℝ)⌋₊ N ≤ u))
      Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) := by
  refine tendsto_arcsine_of_Ioo_as
    (fun X v => probOddIcc X (fun N => syrLastZeroTime ⌊c * Real.log (X : ℝ)⌋₊ N ≤ v))
    (fun X v => probOddIcc_nonneg_as X _)
    (fun X {_ _} h12 => probOddIcc_mono X (fun _ _ h => le_trans h h12)) ?_ ?_ hu0 hu1
  · filter_upwards [Filter.eventually_ge_atTop (⌈Real.exp (2 / c)⌉₊ + 2)] with X hX
    have hX1 : 1 ≤ X := by omega
    apply probOddIcc_eq_one_of_forall_as hX1; intro N _
    unfold syrLastZeroTime
    set m : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
    have hm_pos : 0 < m := by
      have h1 : Real.exp (2 / c) ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
      have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
      have h3 : 2 ≤ c * Real.log (X : ℝ) := by have := (div_le_iff₀ hc0).mp h2; linarith only [this, mul_comm (Real.log (X : ℝ)) c]
      exact Nat.pos_of_ne_zero (by intro h0; dsimp only [m] at h0; have := Nat.lt_floor_add_one (c * Real.log (X : ℝ)); rw [h0] at this; norm_num at this; linarith only [h3, this])
    rw [div_le_one (Nat.cast_pos.mpr hm_pos)]
    exact_mod_cast lastZeroCrossIdx_le _ m
  · intro v hv0 hv1
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨γ, η, hγ_pos, hγ_lt, hη_pos, K₀, _, hgrid⟩ :=
      syrGrid_third_arcsine_bounds_as hv0 hv1 (show 0 < ε / 4 by positivity)
    obtain ⟨K, hK_ge, hK1, hgood_pkg⟩ :=
      syr_arc_good_event_as hc0 hc1 hη_pos (show 0 < ε / 8 by positivity) (max K₀ (⌈8 / γ⌉₊ + 4))
    have hK_ge_K0 : K₀ ≤ K := le_trans (le_max_left _ _) hK_ge
    have hγK : 8 < γ * (K : ℝ) := by
      have h1 : ⌈8 / γ⌉₊ + 4 ≤ K := le_trans (le_max_right _ _) hK_ge
      have h2 := Nat.le_ceil (8 / γ)
      have h3 : (⌈8 / γ⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast h1
      have h4 := (div_lt_iff₀ hγ_pos).mp (show 8 / γ < (K : ℝ) by linarith only [h2, h3])
      linarith only [h4, mul_comm (K : ℝ) γ]
    obtain ⟨d₀, _, hd₀_bd⟩ := hgrid hK_ge_K0
    obtain ⟨X₀, _, hX₀⟩ := hgood_pkg d₀
    refine ⟨X₀, fun X hX => ?_⟩
    rcases hX₀ hX with ⟨hd1, hd_ge_d0, hm1, hKd_le, htail_le, htv_E, hbad_lt⟩
    set L : ℝ := Real.log (X : ℝ)
    set m : ℕ := ⌊c * L⌋₊
    set d : ℕ := ⌊(c / (K : ℝ)) * L⌋₊
    set N_grid : ℕ := K * (2 * d)
    set j_lo : ℕ := ⌊(v - γ) * (K : ℝ)⌋₊
    set j_hi : ℕ := ⌈(v + γ) * (K : ℝ)⌉₊
    rcases hd₀_bd hd_ge_d0 with ⟨hgrid_up, hgrid_lo⟩
    have hjlo_ltK : j_lo < K := by
      have h1 : (j_lo : ℝ) ≤ (v - γ) * (K : ℝ) :=
        Nat.floor_le (mul_nonneg (by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left v (1 - v)) (by norm_num)); linarith only [this, hv0]) (Nat.cast_nonneg K))
      have h2 : (v - γ) * (K : ℝ) < (K : ℝ) := by nlinarith only [hv1, hγ_pos, show (0 : ℝ) < (K : ℝ) from Nat.cast_pos.mpr hK1]
      exact_mod_cast lt_of_le_of_lt h1 h2
    have hjhi_le_K : j_hi ≤ K := by
      have h1 : (j_hi : ℝ) < (v + γ) * (K : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : v + 2 * γ < 1 := by
        have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_right v (1 - v)) (by norm_num))
        linarith only [this, hv1]
      have h3 : (v + 2 * γ) * (K : ℝ) < (K : ℝ) := by nlinarith only [h2, show (0 : ℝ) < (K : ℝ) from Nat.cast_pos.mpr hK1]
      exact_mod_cast le_of_lt (show (j_hi : ℝ) < (K : ℝ) by linarith only [h1, hγK, h3])
    have hvm_lt_jhi : v * (m : ℝ) < ((j_hi * d : ℕ) : ℝ) := by
      have hm_le : (m : ℝ) ≤ ((K : ℝ) + 1) * (d : ℝ) := by
        have : m ≤ (K + 1) * d := by rw [Nat.add_mul, one_mul]; omega
        exact_mod_cast this
      have hjhi_ge : (v + γ) * (K : ℝ) ≤ (j_hi : ℝ) := Nat.le_ceil _
      have h1 : v * ((K : ℝ) + 1) < (j_hi : ℝ) := by linarith only [hjhi_ge, hγK, hv1, mul_add v (K : ℝ) 1, add_mul v γ (K : ℝ)]
      have h2 := mul_lt_mul_of_pos_right h1 (Nat.cast_pos.mpr hd1)
      have h3 := mul_le_mul_of_nonneg_left hm_le (le_of_lt hv0)
      push_cast; linarith only [h2, h3, show v * (((K : ℝ) + 1) * (d : ℝ)) = v * ((K : ℝ) + 1) * (d : ℝ) by ring]
    have hjlo_lt_vm : ((j_lo * d : ℕ) : ℝ) ≤ v * (m : ℝ) := by
      have hjlo_le : (j_lo : ℝ) ≤ (v - γ) * (K : ℝ) :=
        Nat.floor_le (mul_nonneg (by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left v (1 - v)) (by norm_num)); linarith only [this, hv0]) (Nat.cast_nonneg K))
      have hKd_R : ((K * d : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hKd_le
      have h1 : (j_lo : ℝ) ≤ v * (K : ℝ) := by linarith only [hjlo_le, hγK, sub_mul v γ (K : ℝ)]
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) d)
      have h3 := mul_le_mul_of_nonneg_left hKd_R (le_of_lt hv0)
      push_cast at h3 ⊢; linarith only [h2, h3, show v * ((K : ℝ) * (d : ℝ)) = v * (K : ℝ) * (d : ℝ) by ring]
    set Good : ℕ → Prop := fun N =>
      ∀ j ≤ m, ∀ r ≤ K, Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d →
        |(Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) / Real.log 2 -
          (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) N).sum : ℝ))| <
          (3 * η / 4) * Real.sqrt (N_grid : ℝ)
    set F_syr : ℕ → ℕ → ℝ := fun N j =>
      Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)
    -- Upper bound: `syrLastZeroTime m N ≤ v ∧ Good N` ⇒ grid tail pos (`> -2 η √N_grid`) OR grid tail neg (`< 2 η √N_grid`) at `j_hi`!
    have hup_inc : probOddIcc X (fun N => syrLastZeroTime m N ≤ v) ≤
        probOddIcc X (fun N => ∀ r, j_hi ≤ r → r ≤ K → -(2 * η * Real.sqrt (N_grid : ℝ)) <
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum) +
        probOddIcc X (fun N => ∀ r, j_hi ≤ r → r ≤ K →
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum < 2 * η * Real.sqrt (N_grid : ℝ)) +
        probOddIcc X (fun N => ¬ Good N) := by
      have hmono : probOddIcc X (fun N => syrLastZeroTime m N ≤ v) ≤
          probOddIcc X (fun N =>
            ((∀ r, j_hi ≤ r → r ≤ K → -(2 * η * Real.sqrt (N_grid : ℝ)) <
              (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum) ∨
             (∀ r, j_hi ≤ r → r ≤ K →
              (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum < 2 * η * Real.sqrt (N_grid : ℝ))) ∨
            ¬ Good N) := by
        apply probOddIcc_mono; intro N _ hlz
        by_cases hg : Good N
        · left
          have hlz_le_vm : (lastZeroCrossIdx (F_syr N) m : ℝ) ≤ v * (m : ℝ) := by
            unfold syrLastZeroTime at hlz; exact (div_le_iff₀ (Nat.cast_pos.mpr hm1)).mp hlz
          have hlz_lt_jhi : lastZeroCrossIdx (F_syr N) m < j_hi * d := by exact_mod_cast lt_of_le_of_lt hlz_le_vm hvm_lt_jhi
          have hlz_lt_m : lastZeroCrossIdx (F_syr N) m < m :=
            lt_of_lt_of_le hlz_lt_jhi (le_trans (Nat.mul_le_mul_right d hjhi_le_K) hKd_le)
          rcases lastZeroCrossIdx_tail_same_sign (F_syr N) hlz_lt_m le_rfl with hpos | hneg
          · left; intro r hr1 hr2
            rw [syracuseIncrements_replicate_take_sum_as K d r N hr2]
            have hrd_m : r * d ≤ m := le_trans (Nat.mul_le_mul_right d hr2) hKd_le
            have hF := hpos (r * d) (lt_of_lt_of_le hlz_lt_jhi (Nat.mul_le_mul_right d hr1)) hrd_m
            have hdiv : 0 < F_syr N (r * d) / Real.log 2 := div_pos hF log_two_pos_as
            have hhi := (abs_lt.mp (hg (r * d) hrd_m r hr2 (by simp))).2
            dsimp only [F_syr] at hdiv; linarith only [hdiv, hhi, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
          · right; intro r hr1 hr2
            rw [syracuseIncrements_replicate_take_sum_as K d r N hr2]
            have hrd_m : r * d ≤ m := le_trans (Nat.mul_le_mul_right d hr2) hKd_le
            have hF := hneg (r * d) (lt_of_lt_of_le hlz_lt_jhi (Nat.mul_le_mul_right d hr1)) hrd_m
            have hdiv : F_syr N (r * d) / Real.log 2 < 0 := div_neg_of_neg_of_pos hF log_two_pos_as
            have hlo := (abs_lt.mp (hg (r * d) hrd_m r hr2 (by simp))).1
            dsimp only [F_syr] at hdiv; linarith only [hdiv, hlo, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
        · exact Or.inr hg
      exact le_trans hmono (le_trans (probOddIcc_union_le_as X _ _) (add_le_add (probOddIcc_union_le_as X _ _) le_rfl))
    -- Lower bound: disjoint sum of grid tail pos (`> 2 η √N_grid`) + grid tail neg (`< -2 η √N_grid`) at `j_lo`!
    have hlo_inc : probOddIcc X (fun N => ∀ r, j_lo ≤ r → r ≤ K → 2 * η * Real.sqrt (N_grid : ℝ) <
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum) +
        probOddIcc X (fun N => ∀ r, j_lo ≤ r → r ≤ K →
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum < -(2 * η * Real.sqrt (N_grid : ℝ))) ≤
        probOddIcc X (fun N => syrLastZeroTime m N ≤ v) + probOddIcc X (fun N => ¬ Good N) := by
      have hdisj := probOddIcc_disjoint_union_as X
        (fun N => ∀ r, j_lo ≤ r → r ≤ K → 2 * η * Real.sqrt (N_grid : ℝ) <
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum)
        (fun N => ∀ r, j_lo ≤ r → r ≤ K →
          (((syracuseIncrements (List.replicate K d) N).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum < -(2 * η * Real.sqrt (N_grid : ℝ)))
        (fun N _ ⟨h1, h2⟩ => by
          have ha := h1 K (le_of_lt hjlo_ltK) le_rfl
          have hb := h2 K (le_of_lt hjlo_ltK) le_rfl
          linarith only [ha, hb, show 0 ≤ 2 * η * Real.sqrt (N_grid : ℝ) by positivity])
      rw [← hdisj]
      refine le_trans (probOddIcc_mono X ?_) (probOddIcc_union_le_as X _ _)
      intro N _ htail
      by_cases hg : Good N
      · left
        have hjlo_d_le_m : j_lo * d ≤ m := le_trans (Nat.mul_le_mul_right d (le_of_lt hjlo_ltK)) hKd_le
        have hdist_r : ∀ j, j_lo * d ≤ j → j ≤ m →
            j_lo ≤ min K (j / d) ∧ min K (j / d) ≤ K ∧ Int.natAbs ((j : ℤ) - ((min K (j / d) * d : ℕ) : ℤ)) ≤ d := by
          intro j hj1 hj2
          refine ⟨le_min (le_of_lt hjlo_ltK) ((Nat.le_div_iff_mul_le hd1).mpr hj1), min_le_left _ _, ?_⟩
          by_cases hleK : j / d ≤ K
          · rw [min_eq_right hleK]
            have heq : (j / d) * d + j % d = j := by rw [Nat.mul_comm]; exact Nat.div_add_mod j d
            have hZ : (j : ℤ) - (((j / d) * d : ℕ) : ℤ) = ((j % d : ℕ) : ℤ) := by
              have : ((j / d) * d + j % d : ℤ) = (j : ℤ) := by exact_mod_cast heq
              push_cast at this ⊢; linarith only [this]
            rw [hZ, Int.natAbs_natCast]; exact le_of_lt (Nat.mod_lt j hd1)
          · rw [min_eq_left (by omega)]
            have hle : K * d ≤ j := (Nat.le_div_iff_mul_le hd1).mp (by omega)
            have hdiff : j - K * d ≤ d := by omega
            have hZ : (j : ℤ) - ((K * d : ℕ) : ℤ) = ((j - K * d : ℕ) : ℤ) := by
              have : (j : ℤ) = (K * d : ℤ) + ((j - K * d : ℕ) : ℤ) := by exact_mod_cast (Nat.add_sub_of_le hle).symm
              push_cast at this ⊢; linarith only [this]
            rw [hZ, Int.natAbs_natCast]; exact hdiff
        have hlz_le : lastZeroCrossIdx (F_syr N) m ≤ j_lo * d := by
          rcases htail with hpos | hneg
          · refine lastZeroCrossIdx_le_of_pos (F_syr N) hjlo_d_le_m fun j hj1 hj2 => ?_
            rcases hdist_r j hj1 hj2 with ⟨hr1, hr2, hdist⟩
            have hgt := hpos (min K (j / d)) hr1 hr2
            rw [syracuseIncrements_replicate_take_sum_as K d _ N hr2] at hgt
            have hlow := (abs_lt.mp (hg j hj2 _ hr2 hdist)).1
            have hdiv : 0 < F_syr N j / Real.log 2 := by
              dsimp only [F_syr]; linarith only [hgt, hlow, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
            exact (div_pos_iff_of_pos_right log_two_pos_as).mp hdiv
          · refine lastZeroCrossIdx_le_of_neg (F_syr N) hjlo_d_le_m fun j hj1 hj2 => ?_
            rcases hdist_r j hj1 hj2 with ⟨hr1, hr2, hdist⟩
            have hlt := hneg (min K (j / d)) hr1 hr2
            rw [syracuseIncrements_replicate_take_sum_as K d _ N hr2] at hlt
            have hhi := (abs_lt.mp (hg j hj2 _ hr2 hdist)).2
            have hdiv : F_syr N j / Real.log 2 < 0 := by
              dsimp only [F_syr]; linarith only [hlt, hhi, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
            exact (div_neg_iff.mp hdiv).resolve_left (by intro ⟨_, h⟩; linarith only [h, log_two_pos_as]) |>.1
        unfold syrLastZeroTime
        rw [div_le_iff₀ (Nat.cast_pos.mpr hm1)]
        have hR : ((lastZeroCrossIdx (F_syr N) m : ℕ) : ℝ) ≤ ((j_lo * d : ℕ) : ℝ) := Nat.cast_le.mpr hlz_le
        dsimp only [F_syr] at hR; linarith only [hR, hjlo_lt_vm]
      · exact Or.inr hg
    have htv1a := (abs_lt.mp (htv_E (fun xs => ∀ r, j_hi ≤ r → r ≤ K → -(2 * η * Real.sqrt (N_grid : ℝ)) < (xs.take r).sum))).2
    have htv1b := (abs_lt.mp (htv_E (fun xs => ∀ r, j_hi ≤ r → r ≤ K → (xs.take r).sum < 2 * η * Real.sqrt (N_grid : ℝ)))).2
    have htv2a := (abs_lt.mp (htv_E (fun xs => ∀ r, j_lo ≤ r → r ≤ K → 2 * η * Real.sqrt (N_grid : ℝ) < (xs.take r).sum))).1
    have htv2b := (abs_lt.mp (htv_E (fun xs => ∀ r, j_lo ≤ r → r ≤ K → (xs.take r).sum < -(2 * η * Real.sqrt (N_grid : ℝ))))).1
    rw [Real.dist_eq]; apply abs_lt.mpr; constructor
    · linarith only [hlo_inc, htv2a, htv2b, hgrid_lo, hbad_lt, hε]
    · linarith only [hup_inc, htv1a, htv1b, hgrid_up, hbad_lt, hε]

end SyracuseArcsineLaws


/-! ### §4 Unconditional Compressed & Standard Collatz Lévy Arcsine Laws (`CompressedAndStandardArcsineLaws`)

All three Lévy Arcsine laws (First = occupation time, Second = first peak/argmax time, Third = last
zero-crossing time) lifted to ALL positive integers `n ∈ [1, X]` (`probIcc X`) for both:
- **Compressed Collatz (`compIter`)** across every `0 < c_T < 2 / log (4 / 3)`, and
- **Standard Collatz (`collatzIter`)** across every `0 < c_C < 3 / log (4 / 3)`. -/

section CompressedAndStandardArcsineLaws

/-- **Compressed Collatz Positive-Time Occupation Fraction** (`First Arcsine` observable on `compIter`). -/
noncomputable def compOccTime (m n : ℕ) : ℝ :=
  (((Finset.Icc 1 m).filter (fun r =>
    0 < Real.log (compIter r n : ℝ) - Real.log (n : ℝ) + (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2))).card : ℝ) / (m : ℝ)

/-- **Compressed Collatz First Peak / Argmax Time Fraction** (`Second Arcsine` observable on `compIter`). -/
noncomputable def compArgmaxTime (m n : ℕ) : ℝ :=
  (firstArgmaxIdx (fun r =>
    Real.log (compIter r n : ℝ) - Real.log (n : ℝ) + (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) m : ℝ) / (m : ℝ)

/-- **Compressed Collatz Last Zero-Crossing Time Fraction** (`Third Arcsine` observable on `compIter`). -/
noncomputable def compLastZeroTime (m n : ℕ) : ℝ :=
  (lastZeroCrossIdx (fun r =>
    Real.log (compIter r n : ℝ) - Real.log (n : ℝ) + (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) m : ℝ) / (m : ℝ)

/-- **Standard Collatz Positive-Time Occupation Fraction** (`First Arcsine` observable on `collatzIter`). -/
noncomputable def collatzOccTime (m n : ℕ) : ℝ :=
  (((Finset.Icc 1 m).filter (fun r =>
    0 < Real.log (collatzIter r n : ℝ) - Real.log (n : ℝ) + (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3))).card : ℝ) / (m : ℝ)

/-- **Standard Collatz First Peak / Argmax Time Fraction** (`Second Arcsine` observable on `collatzIter`). -/
noncomputable def collatzArgmaxTime (m n : ℕ) : ℝ :=
  (firstArgmaxIdx (fun r =>
    Real.log (collatzIter r n : ℝ) - Real.log (n : ℝ) + (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) m : ℝ) / (m : ℝ)

/-- **Standard Collatz Last Zero-Crossing Time Fraction** (`Third Arcsine` observable on `collatzIter`). -/
noncomputable def collatzLastZeroTime (m n : ℕ) : ℝ :=
  (lastZeroCrossIdx (fun r =>
    Real.log (collatzIter r n : ℝ) - Real.log (n : ℝ) + (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) m : ℝ) / (m : ℝ)

/-! #### `2^v`-Shell Lifter (`oddIcc (X / 2^v)` → `probIcc X`) -/

private theorem twoVal_two_pow_mul_as {M : ℕ} (hodd : Odd M) : ∀ v : ℕ, twoVal (2 ^ v * M) = v := by
  intro v; induction v with
  | zero => rw [pow_zero, one_mul]; exact twoVal_odd (Nat.odd_iff.mp hodd)
  | succ v ih =>
      have hM_pos : 0 < M := by rcases hodd with ⟨k, rfl⟩; omega
      have hne : 2 ^ (v + 1) * M ≠ 0 := by positivity
      have hev : (2 ^ (v + 1) * M) % 2 = 0 := by rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      rw [twoVal_even hne hev, show 2 ^ (v + 1) * M = 2 * (2 ^ v * M) by rw [pow_succ', mul_assoc],
        Nat.mul_div_cancel_left _ (by norm_num), ih]

private theorem probIcc_tendsto_of_oddIcc_shells_as (P : ℕ → ℕ → Prop) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hshell : ∀ v : ℕ, Filter.Tendsto (fun X : ℕ => probOddIcc (X / 2 ^ v) (fun M => P X (2 ^ v * M)))
      Filter.atTop (nhds p)) :
    Filter.Tendsto (fun X : ℕ => probIcc X (P X)) Filter.atTop (nhds p) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  set K : ℕ := ⌈Real.log (4 / ε) / Real.log 2⌉₊ + 2
  have h2K_gt : 4 / ε < (2 : ℝ) ^ K := by
    have h1 : Real.log (4 / ε) / Real.log 2 < (K : ℝ) := by
      have hc := Nat.le_ceil (Real.log (4 / ε) / Real.log 2)
      have h2 : (⌈Real.log (4 / ε) / Real.log 2⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by
        exact_mod_cast (show ⌈Real.log (4 / ε) / Real.log 2⌉₊ + 1 ≤ K by omega)
      linarith only [hc, h2]
    have h2 := Real.exp_lt_exp.mpr ((div_lt_iff₀ log_two_pos_as).mp h1)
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
      refine ⟨⟨Nat.mul_pos (Nat.two_pow_pos v) hM1, ?_⟩, twoVal_two_pow_mul_as hModd v⟩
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
    intro v; classical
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
    classical
    have hpartP : @Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X) =
        (@Finset.filter ℕ (P X) (Classical.decPred _) S_hi) ∪
          (Finset.range K).biUnion (fun v => @Finset.filter ℕ (P X) (Classical.decPred _) (S_v v)) := by
      rw [hpart, Finset.filter_union, Finset.filter_biUnion]
    have hdisjP : Disjoint (@Finset.filter ℕ (P X) (Classical.decPred _) S_hi)
        ((Finset.range K).biUnion (fun v => @Finset.filter ℕ (P X) (Classical.decPred _) (S_v v))) := by
      rw [← Finset.filter_biUnion]; exact Finset.disjoint_filter_filter hdisj
    have hpairP : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun v => @Finset.filter ℕ (P X) (Classical.decPred _) (S_v v)) :=
      fun v₁ hv₁ v₂ hv₂ hne => Finset.disjoint_filter_filter (hpair hv₁ hv₂ hne)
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
        by_contra h0; have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq; omega
      rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos K)]; exact hqpos
    have hnat : S_hi.card ≤ X / 2 ^ K := by
      calc S_hi.card ≤ ((Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / 2 ^ K)).card := Finset.card_image_le
        _ = X / 2 ^ K := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ K by positivity)]
    exact_mod_cast le_trans (Nat.mul_le_mul_right (2 ^ K) hnat) (Nat.div_mul_le_self X (2 ^ K))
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
                have hsh := hXv v X hXv_le; unfold probOddIcc at hsh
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
    calc |((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) / (X : ℝ) - p|
        = |(((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) - p * (X : ℝ)) / (X : ℝ)| := by
          congr 1; rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hX_pos)]
      _ = |((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) - p * (X : ℝ)| / (X : ℝ) := by
          rw [abs_div, abs_of_pos hX_pos]
  rw [hdiv]
  have h1 : |((@Finset.filter ℕ (P X) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) - p * (X : ℝ)| / (X : ℝ) ≤
      ε / 2 + 1 / (2 : ℝ) ^ K := by
    have hle := div_le_div_of_nonneg_right (le_trans hnum (add_le_add le_rfl hShi_le)) (le_of_lt hX_pos)
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hX_pos), div_div, mul_comm ((2 : ℝ) ^ K), ← div_div,
      div_self (ne_of_gt hX_pos)] at hle
    exact hle
  have h2 : 1 / (2 : ℝ) ^ K < ε / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hm := (div_lt_iff₀ hε).mp h2K_gt; linarith only [hm, mul_comm ((2 : ℝ) ^ K) ε]
  linarith only [h1, h2, hε]

/-! #### Deterministic Step & Landmark Bracketing Lemmas -/

private theorem exists_landmark_bracket_as (τ : ℕ → ℕ) (h0 : τ 0 = 0)
    (_hmono : ∀ j, τ j ≤ τ (j + 1)) {m_p t : ℕ} (hm : 1 ≤ m_p) (ht : t ≤ τ m_p) :
    ∃ j < m_p, τ j ≤ t ∧ t ≤ τ (j + 1) := by
  induction m_p with
  | zero => omega
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact ⟨0, Nat.zero_lt_one, by rw [h0]; exact Nat.zero_le t, ht⟩
      · by_cases hle : t ≤ τ m
        · rcases ih (by omega) hle with ⟨j, hj, h1, h2⟩
          exact ⟨j, by omega, h1, h2⟩
        · exact ⟨m, Nat.lt_succ_self m, le_of_lt (not_le.mp hle), ht⟩

private theorem compIter_two_pow_mul_le_as (M : ℕ) :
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

private theorem collatzIter_two_pow_mul_le_as (M : ℕ) :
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

private theorem compIter_log_step_bound_as {m : ℕ} (hm : 1 ≤ m) :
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
        have h2R : 2 * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (show 2 * (n / 2) = n by omega)
        exact ⟨by linarith only [h2R], by linarith only [h2R, hn_pos]⟩
      · rw [compStep_odd hodd]
        have h2R : 2 * (((3 * n + 1) / 2 : ℕ) : ℝ) = 3 * (n : ℝ) + 1 := by
          exact_mod_cast (show 2 * ((3 * n + 1) / 2) = 3 * n + 1 by omega)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        exact ⟨by linarith only [h2R, hn1], by linarith only [h2R, hn1]⟩
    refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hlog := Real.log_le_log (by positivity) hbounds.1
      rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at hlog; linarith only [hlog]
    · have hlog := Real.log_le_log hstep_pos hbounds.2
      rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos)] at hlog; linarith only [hlog]
  intro k; induction k with
  | zero => simp [compIter_zero, hm]
  | succ k ih =>
      rcases ih with ⟨hpos_k, hlog_k⟩; rcases h1step hpos_k with ⟨hpos_s, hlog_s⟩
      rw [compIter_succ']; refine ⟨hpos_s, ?_⟩
      have htri := abs_sub_le (Real.log (compStep (compIter k m) : ℝ)) (Real.log (compIter k m : ℝ)) (Real.log (m : ℝ))
      push_cast; linarith only [htri, hlog_s, hlog_k]

private theorem collatzIter_log_step_bound_as {m : ℕ} (hm : 1 ≤ m) :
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
        have h2R : 2 * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (show 2 * (n / 2) = n by omega)
        exact ⟨by linarith only [h2R], by linarith only [h2R, hn_pos]⟩
      · rw [collatzStep_odd hodd]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        push_cast; exact ⟨by linarith only [hn1], by linarith only [hn1]⟩
    refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
    · have hlog := Real.log_le_log (by positivity) hbounds.1
      rw [Real.log_div (ne_of_gt hn_pos) (by norm_num)] at hlog; linarith only [hlog, log_two_pos_as]
    · have hlog := Real.log_le_log hstep_pos hbounds.2
      rw [Real.log_mul (by norm_num) (ne_of_gt hn_pos), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog
      push_cast at hlog; linarith only [hlog]
  intro k; induction k with
  | zero => simp [collatzIter_zero, hm]
  | succ k ih =>
      rcases ih with ⟨hpos_k, hlog_k⟩; rcases h1step hpos_k with ⟨hpos_s, hlog_s⟩
      rw [collatzIter_succ']; refine ⟨hpos_s, ?_⟩
      have htri := abs_sub_le (Real.log (collatzStep (collatzIter k m) : ℝ)) (Real.log (collatzIter k m : ℝ)) (Real.log (m : ℝ))
      push_cast; linarith only [htri, hlog_s, hlog_k]

private theorem comp_between_landmarks_raw_as {M j t : ℕ} (hodd : Odd M)
    (hlo : (syracuseVals j M).sum ≤ t) (hhi : t ≤ (syracuseVals (j + 1) M).sum) :
    |(Real.log (compIter t M : ℝ) - Real.log (M : ℝ) + (t : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) -
      (Real.log 3 / 2) * (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ))| ≤
      |Real.log (syracuseIter j M : ℝ) - (Real.log (M : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j M).sum : ℝ) * Real.log 2)| +
        2 * (syracuseVal (syracuseIter j M) : ℝ) * Real.log 2 := by
  set S_j : ℕ := (syracuseVals j M).sum
  set v_j : ℕ := syracuseVal (syracuseIter j M)
  have hS_succ : (syracuseVals (j + 1) M).sum = S_j + v_j := syracuseVals_sum_succ j M
  set s : ℕ := t - S_j
  have hs_le : s ≤ v_j := by omega
  have hcomp_eq : compIter t M = compIter s (syracuseIter j M) := by
    rw [show t = s + S_j by omega, compIter_add, compIter_syracuseVals_eq (Nat.odd_iff.mp hodd) j]
  have hlog_step := (compIter_log_step_bound_as (syracuseIter_pos_of_odd (k := j) hodd) s).2
  rw [← hcomp_eq] at hlog_step
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  set Δ : ℝ := Real.log (syracuseIter j M : ℝ) - (Real.log (M : ℝ) + (j : ℝ) * Real.log 3 - (S_j : ℝ) * Real.log 2)
  have hident : (Real.log (compIter t M : ℝ) - Real.log (M : ℝ) + (t : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) -
      (Real.log 3 / 2) * (2 * (j : ℝ) - (S_j : ℝ)) =
      (Real.log (compIter t M : ℝ) - Real.log (syracuseIter j M : ℝ)) + ((s : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) + Δ := by
    have ht_eq : (t : ℝ) = (S_j : ℝ) + (s : ℝ) := by exact_mod_cast (show t = S_j + s by omega)
    dsimp only [Δ]; rw [ht_eq, hlog43]; ring
  rw [hident]
  have hs_le_R : (s : ℝ) ≤ (v_j : ℝ) := Nat.cast_le.mpr hs_le
  have hdrift_le : |(s : ℝ) * (Real.log (4 / 3 : ℝ) / 2)| ≤ (v_j : ℝ) * Real.log 2 := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg s) (div_nonneg (le_of_lt log_four_thirds_pos_as) (by norm_num)))]
    have h1 : Real.log (4 / 3 : ℝ) / 2 ≤ Real.log 2 := by rw [hlog43]; linarith only [log_three_pos_as]
    exact mul_le_mul hs_le_R h1 (div_nonneg (le_of_lt log_four_thirds_pos_as) (by norm_num)) (Nat.cast_nonneg v_j)
  have hstep_le : |Real.log (compIter t M : ℝ) - Real.log (syracuseIter j M : ℝ)| ≤ (v_j : ℝ) * Real.log 2 :=
    le_trans hlog_step (mul_le_mul_of_nonneg_right hs_le_R (le_of_lt log_two_pos_as))
  have htri1 := abs_add_le ((Real.log (compIter t M : ℝ) - Real.log (syracuseIter j M : ℝ)) + (s : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) Δ
  have htri2 := abs_add_le (Real.log (compIter t M : ℝ) - Real.log (syracuseIter j M : ℝ)) ((s : ℝ) * (Real.log (4 / 3 : ℝ) / 2))
  linarith only [htri1, htri2, hstep_le, hdrift_le]

private theorem collatz_between_landmarks_raw_as {M j t : ℕ} (hodd : Odd M)
    (hlo : j + (syracuseVals j M).sum ≤ t) (hhi : t ≤ (j + 1) + (syracuseVals (j + 1) M).sum) :
    |(Real.log (collatzIter t M : ℝ) - Real.log (M : ℝ) + (t : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) -
      (Real.log 6 / 3) * (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ))| ≤
      |Real.log (syracuseIter j M : ℝ) - (Real.log (M : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j M).sum : ℝ) * Real.log 2)| +
        3 * ((syracuseVal (syracuseIter j M) : ℝ) + 1) * Real.log 2 := by
  set S_j : ℕ := (syracuseVals j M).sum
  set v_j : ℕ := syracuseVal (syracuseIter j M)
  have hS_succ : (syracuseVals (j + 1) M).sum = S_j + v_j := syracuseVals_sum_succ j M
  set s : ℕ := t - (j + S_j)
  have hs_le : s ≤ v_j + 1 := by omega
  have hcol_eq : collatzIter t M = collatzIter s (syracuseIter j M) := by
    rw [show t = s + (j + S_j) by omega, collatzIter_add, collatzIter_syracuseVals_eq (Nat.odd_iff.mp hodd) j]
  have hlog_step := (collatzIter_log_step_bound_as (syracuseIter_pos_of_odd (k := j) hodd) s).2
  rw [← hcol_eq] at hlog_step
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  set Δ : ℝ := Real.log (syracuseIter j M : ℝ) - (Real.log (M : ℝ) + (j : ℝ) * Real.log 3 - (S_j : ℝ) * Real.log 2)
  have hident : (Real.log (collatzIter t M : ℝ) - Real.log (M : ℝ) + (t : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) -
      (Real.log 6 / 3) * (2 * (j : ℝ) - (S_j : ℝ)) =
      (Real.log (collatzIter t M : ℝ) - Real.log (syracuseIter j M : ℝ)) + ((s : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) + Δ := by
    have ht_eq : (t : ℝ) = (j : ℝ) + (S_j : ℝ) + (s : ℝ) := by exact_mod_cast (show t = j + S_j + s by omega)
    dsimp only [Δ]; rw [ht_eq, hlog43, hlog6]; ring
  rw [hident]
  have hs_le_R : (s : ℝ) ≤ (v_j : ℝ) + 1 := by exact_mod_cast hs_le
  have hdrift_le : |(s : ℝ) * (Real.log (4 / 3 : ℝ) / 3)| ≤ ((v_j : ℝ) + 1) * Real.log 2 := by
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg s) (div_nonneg (le_of_lt log_four_thirds_pos_as) (by norm_num)))]
    have h1 : Real.log (4 / 3 : ℝ) / 3 ≤ Real.log 2 := by rw [hlog43]; linarith only [log_two_pos_as, log_three_pos_as]
    exact mul_le_mul hs_le_R h1 (div_nonneg (le_of_lt log_four_thirds_pos_as) (by norm_num)) (by positivity)
  have hstep_le : |Real.log (collatzIter t M : ℝ) - Real.log (syracuseIter j M : ℝ)| ≤ 2 * ((v_j : ℝ) + 1) * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hs_le_R (le_of_lt log_two_pos_as); linarith only [hlog_step, this]
  have htri1 := abs_add_le ((Real.log (collatzIter t M : ℝ) - Real.log (syracuseIter j M : ℝ)) + (s : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) Δ
  have htri2 := abs_add_le (Real.log (collatzIter t M : ℝ) - Real.log (syracuseIter j M : ℝ)) ((s : ℝ) * (Real.log (4 / 3 : ℝ) / 3))
  linarith only [htri1, htri2, hstep_le, hdrift_le]

/-! #### Unified All-Three-Arcsine Macro-Grid Engine (`arcsine_all_three_of_macro_bridge_as`) -/

private theorem arcsine_01_bounds_as {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (2 / Real.pi) * Real.arcsin (Real.sqrt u) ∧ (2 / Real.pi) * Real.arcsin (Real.sqrt u) ≤ 1 := by
  refine ⟨mul_nonneg (div_nonneg (by norm_num) (le_of_lt Real.pi_pos)) (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg u)), ?_⟩
  have h1 : Real.arcsin (Real.sqrt u) ≤ Real.arcsin 1 :=
    Real.arcsin_le_arcsin (by have := Real.sqrt_le_sqrt hu1; rwa [Real.sqrt_one] at this)
  rw [Real.arcsin_one] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt Real.pi_pos))
  have heq : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [ne_of_gt Real.pi_pos]
  linarith only [h2, heq]

private theorem eventually_floor_c_log_pos_as {c_map : ℝ} (hc_pos : 0 < c_map) :
    ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ ⌊c_map * Real.log (X : ℝ)⌋₊ := by
  filter_upwards [Filter.eventually_ge_atTop (⌈Real.exp (2 / c_map)⌉₊ + 2)] with X hX
  have h1 : Real.exp (2 / c_map) ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
  have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
  have h3 : 2 ≤ c_map * Real.log (X : ℝ) := by
    have := (div_le_iff₀ hc_pos).mp h2; linarith only [this, mul_comm (Real.log (X : ℝ)) c_map]
  exact Nat.pos_of_ne_zero (by intro h0; have := Nat.lt_floor_add_one (c_map * Real.log (X : ℝ)); rw [h0] at this; norm_num at this; linarith only [h3, this])

private theorem macro_first_arcsine_as
    (F : ℕ → ℕ → ℝ) (lam : ℕ) (hlam : 1 ≤ lam) {σ c_map : ℝ} (hσ : 0 < σ) (hc_pos : 0 < c_map)
    (hmacro : ∀ (v : ℕ) {η ε : ℝ}, 0 < η → 0 < ε → ∀ (K₀ : ℕ),
      ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧ ∀ (d₀ : ℕ), ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
        let Y := X / 2 ^ v
        let m := ⌊c_map * Real.log (X : ℝ)⌋₊
        let d := ⌊((c_map / (lam : ℝ)) / (K : ℝ)) * Real.log (Y : ℝ)⌋₊
        let N_grid := K * (2 * d)
        1 ≤ d ∧ d₀ ≤ d ∧ 1 ≤ m ∧ v < d ∧ K * (lam * d) ≤ m ∧ m - K * (lam * d) ≤ lam * d ∧
          (∀ (E : List ℝ → Prop),
            |probOddIcc Y (fun M => E ((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
              syrGridProb K d E| < ε) ∧
          probOddIcc Y (fun M =>
            ¬ (∀ i, v ≤ i → i ≤ m → ∀ r ≤ K, Int.natAbs ((i : ℤ) - ((r * (lam * d) : ℕ) : ℤ)) ≤ lam * d →
                |F (2 ^ v * M) i / σ - (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) M).sum : ℝ))| <
                  (3 * η / 4) * Real.sqrt (N_grid : ℝ))) < ε) :
    ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
        (((Finset.Icc 1 ⌊c_map * Real.log (X : ℝ)⌋₊).filter (fun r => 0 < F n r)).card : ℝ) /
          (⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) ≤ u))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) := by
  refine tendsto_arcsine_of_Ioo_as
    (fun X v => probIcc X (fun n => (((Finset.Icc 1 ⌊c_map * Real.log (X : ℝ)⌋₊).filter (fun r => 0 < F n r)).card : ℝ) / (⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) ≤ v))
    (fun X _ => probIcc_nonneg_as X _)
    (fun X {_ _} h12 => probIcc_mono X (fun _ _ h => le_trans h h12)) ?_ ?_
  · filter_upwards [eventually_floor_c_log_pos_as hc_pos, Filter.eventually_ge_atTop 1] with X hm1 hX1
    apply probIcc_eq_one_of_forall_as hX1; intro n _
    rw [div_le_one (Nat.cast_pos.mpr hm1)]
    have hle := Finset.card_filter_le (Finset.Icc 1 ⌊c_map * Real.log (X : ℝ)⌋₊) (fun r => 0 < F n r)
    rw [Nat.card_Icc, show ⌊c_map * Real.log (X : ℝ)⌋₊ + 1 - 1 = ⌊c_map * Real.log (X : ℝ)⌋₊ by omega] at hle
    exact_mod_cast hle
  ·   intro u hu0 hu1
      rcases arcsine_01_bounds_as (le_of_lt hu0) (le_of_lt hu1) with ⟨hp0, hp1⟩
      apply probIcc_tendsto_of_oddIcc_shells_as _ hp0 hp1; intro v
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨γ, η, hγ_pos, hγ_lt, hη_pos, K₀, _, hgrid⟩ :=
        syrGrid_first_arcsine_bounds_as hu0 hu1 (show 0 < ε / 4 by positivity)
      obtain ⟨K, hK_ge, hK1, hpkg⟩ := hmacro v hη_pos (show 0 < ε / 4 by positivity) (max K₀ (⌈8 / γ⌉₊ + 4))
      have hγK : 8 < γ * (K : ℝ) := by
        have h1 : ⌈8 / γ⌉₊ + 4 ≤ K := le_trans (le_max_right _ _) hK_ge
        have h2 := Nat.le_ceil (8 / γ)
        have h3 : (⌈8 / γ⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast h1
        have h4 := (div_lt_iff₀ hγ_pos).mp (show 8 / γ < (K : ℝ) by linarith only [h2, h3])
        linarith only [h4, mul_comm (K : ℝ) γ]
      obtain ⟨d₀, _, hd₀_bd⟩ := hgrid (le_trans (le_max_left _ _) hK_ge)
      obtain ⟨X₀, _, hX₀⟩ := hpkg d₀
      refine ⟨X₀, fun X hX => ?_⟩
      rcases hX₀ hX with ⟨hd1, hd_d0, hm1, hv_lt_d, hKd_le, htail_le, htv_E, hbad_lt⟩
      set Y : ℕ := X / 2 ^ v
      set m : ℕ := ⌊c_map * Real.log (X : ℝ)⌋₊
      set d : ℕ := ⌊((c_map / (lam : ℝ)) / (K : ℝ)) * Real.log (Y : ℝ)⌋₊
      set D : ℕ := lam * d
      have hD1 : 1 ≤ D := Nat.mul_pos hlam hd1
      set N_grid : ℕ := K * (2 * d)
      set j_lo : ℕ := ⌊(u - γ) * (K : ℝ)⌋₊
      set j_hi : ℕ := ⌈(u + γ) * (K : ℝ)⌉₊
      rcases hd₀_bd hd_d0 with ⟨hgrid_up, hgrid_lo⟩
      set Good : ℕ → Prop := fun M =>
        ∀ i, v ≤ i → i ≤ m → ∀ r ≤ K, Int.natAbs ((i : ℤ) - ((r * D : ℕ) : ℤ)) ≤ D →
          |F (2 ^ v * M) i / σ - (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) M).sum : ℝ))| <
            (3 * η / 4) * Real.sqrt (N_grid : ℝ)
      have hup_inc : probOddIcc Y (fun M => (((Finset.Icc 1 m).filter (fun i => 0 < F (2 ^ v * M) i)).card : ℝ) / (m : ℝ) ≤ u) ≤
          probOddIcc Y (fun M => ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N_grid : ℝ) <
            (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum)).card ≤ j_hi) +
          probOddIcc Y (fun M => ¬ Good M) := by
        refine le_trans (probOddIcc_mono Y ?_) (probOddIcc_union_le_as Y _ _)
        intro M _ hocc
        by_cases hg : Good M
        · left
          have hocc_cnt : (((Finset.Icc 1 m).filter (fun i => 0 < F (2 ^ v * M) i)).card : ℝ) ≤ u * (m : ℝ) :=
            (div_le_iff₀ (Nat.cast_pos.mpr hm1)).mp hocc
          set S_pos : Finset ℕ := (Finset.Icc 1 (K - 1)).filter (fun r => η * Real.sqrt (N_grid : ℝ) <
            2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) M).sum : ℝ))
          have hbi_sub : S_pos.biUnion (fun r => (Finset.range D).image (fun s => r * D + s)) ⊆
              (Finset.Icc 1 m).filter (fun i => 0 < F (2 ^ v * M) i) := by
            intro i hi
            rcases Finset.mem_biUnion.mp hi with ⟨r, hr, hir⟩
            rcases Finset.mem_image.mp hir with ⟨s, hs, rfl⟩
            rcases Finset.mem_filter.mp hr with ⟨hrI, hgt⟩
            rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrK⟩
            have hs' : s < D := Finset.mem_range.mp hs
            have hi_ge_v : v ≤ r * D + s := by
              have h1 : D ≤ r * D := le_trans (by rw [one_mul]) (Nat.mul_le_mul_right D hr1)
              have h2 : d ≤ D := le_trans (by rw [one_mul]) (Nat.mul_le_mul_right d hlam)
              omega
            have hi_le_m : r * D + s ≤ m := by
              calc r * D + s ≤ r * D + D := by omega
                _ = (r + 1) * D := by ring
                _ ≤ K * D := Nat.mul_le_mul_right D (by omega)
                _ ≤ m := hKd_le
            have hi1 : 1 ≤ r * D + s := le_trans (Nat.mul_pos hr1 hD1) (Nat.le_add_right _ _)
            have hdist : Int.natAbs (((r * D + s : ℕ) : ℤ) - ((r * D : ℕ) : ℤ)) ≤ D := by
              have : ((r * D + s : ℕ) : ℤ) - ((r * D : ℕ) : ℤ) = (s : ℤ) := by push_cast; ring
              rw [this, Int.natAbs_natCast]; omega
            have hlow := (abs_lt.mp (hg (r * D + s) hi_ge_v hi_le_m r (by omega) hdist)).1
            have hdiv_pos : 0 < F (2 ^ v * M) (r * D + s) / σ := by
              linarith only [hgt, hlow, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hi_le_m⟩, (div_pos_iff_of_pos_right hσ).mp hdiv_pos⟩
          have hpair : Set.PairwiseDisjoint (↑S_pos : Set ℕ) (fun r => (Finset.range D).image (fun s => r * D + s)) := by
            intro r₁ _ r₂ _ hne; show Disjoint _ _
            rw [Finset.disjoint_left]; intro i h1 h2
            rcases Finset.mem_image.mp h1 with ⟨s₁, hs₁, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨s₂, hs₂, heq⟩
            have := Finset.mem_range.mp hs₁; have := Finset.mem_range.mp hs₂
            have hq1 : (r₁ * D + s₁) / D = r₁ := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hD1, Nat.div_eq_of_lt (by omega), zero_add]
            have hq2 : (r₂ * D + s₂) / D = r₂ := by
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hD1, Nat.div_eq_of_lt (by omega), zero_add]
            exact hne (by rw [← hq1, ← heq, hq2])
          have hcard_bi : (S_pos.biUnion (fun r => (Finset.range D).image (fun s => r * D + s))).card = D * S_pos.card := by
            rw [Finset.card_biUnion hpair]
            have heach : ∀ r ∈ S_pos, ((Finset.range D).image (fun s => r * D + s)).card = D := fun r _ => by
              rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
            rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
          have hDS_le : (D : ℝ) * (S_pos.card : ℝ) ≤ u * (m : ℝ) := by
            have hnat := le_trans (le_of_eq hcard_bi.symm) (Finset.card_le_card hbi_sub)
            have hR : (D : ℝ) * (S_pos.card : ℝ) ≤ (((Finset.Icc 1 m).filter (fun i => 0 < F (2 ^ v * M) i)).card : ℝ) := by exact_mod_cast hnat
            linarith only [hR, hocc_cnt]
          have hm_le_K1D : (m : ℝ) ≤ ((K : ℝ) + 1) * (D : ℝ) := by
            have hnat : m ≤ (K + 1) * D := by rw [Nat.add_mul, one_mul]; omega
            exact_mod_cast hnat
          have hS_le : (S_pos.card : ℝ) ≤ u * ((K : ℝ) + 1) := by
            have h1 : (D : ℝ) * (S_pos.card : ℝ) ≤ (D : ℝ) * (u * ((K : ℝ) + 1)) := by
              have := mul_le_mul_of_nonneg_left hm_le_K1D (le_of_lt hu0)
              linarith only [hDS_le, this, show u * (((K : ℝ) + 1) * (D : ℝ)) = (D : ℝ) * (u * ((K : ℝ) + 1)) by ring]
            exact le_of_mul_le_mul_left h1 (Nat.cast_pos.mpr hD1)
          have hcnt_le : ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N_grid : ℝ) <
              (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum)).card ≤ S_pos.card + 1 := by
            have hsub : (Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N_grid : ℝ) <
                (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum) ⊆
                insert K S_pos := by
              intro r hr
              rcases Finset.mem_filter.mp hr with ⟨hrI, hgt⟩
              rcases Finset.mem_Icc.mp hrI with ⟨hr1, hrK⟩
              rw [syracuseIncrements_replicate_take_sum_as K d r M hrK] at hgt
              by_cases hEq : r = K
              · exact Finset.mem_insert.mpr (Or.inl hEq)
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, by omega⟩, hgt⟩))
            exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le K S_pos)
          have hjhi_ge : (u + γ) * (K : ℝ) ≤ (j_hi : ℝ) := Nat.le_ceil _
          have htot_R : (((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N_grid : ℝ) <
              (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum)).card : ℝ) ≤ (j_hi : ℝ) := by
            have hcR : (((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N_grid : ℝ) <
                (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum)).card : ℝ) ≤ (S_pos.card : ℝ) + 1 := by
              exact_mod_cast hcnt_le
            linarith only [hcR, hS_le, hjhi_ge, hγK, hu1, mul_add u (K : ℝ) 1, add_mul u γ (K : ℝ)]
          exact_mod_cast htot_R
        · exact Or.inr hg
      have hlo_inc : probOddIcc Y (fun M => ((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N_grid : ℝ)) <
            (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum)).card ≤ j_lo) ≤
          probOddIcc Y (fun M => (((Finset.Icc 1 m).filter (fun i => 0 < F (2 ^ v * M) i)).card : ℝ) / (m : ℝ) ≤ u) +
          probOddIcc Y (fun M => ¬ Good M) := by
        refine le_trans (probOddIcc_mono Y ?_) (probOddIcc_union_le_as Y _ _)
        intro M _ hgrid_ok
        by_cases hg : Good M
        · left
          set S_nneg : Finset ℕ := (Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N_grid : ℝ)) <
            (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum)
          have hsub_all : (Finset.Icc 1 m).filter (fun i => 0 < F (2 ^ v * M) i) ⊆
              (Finset.range D ∪ Finset.Icc (K * D) m) ∪
                S_nneg.biUnion (fun r => (Finset.range D).image (fun s => r * D + s)) := by
            intro i hi
            rcases Finset.mem_filter.mp hi with ⟨hiI, hF_pos⟩
            rcases Finset.mem_Icc.mp hiI with ⟨hi1, him⟩
            by_cases hi_lo : i < D
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hi_lo))
            · by_cases hi_hi : K * D ≤ i
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hi_hi, him⟩))
              · apply Finset.mem_union_right
                have hi_ge_v : v ≤ i := by
                  have h2 : d ≤ D := le_trans (by rw [one_mul]) (Nat.mul_le_mul_right d hlam); omega
                set r : ℕ := i / D; set s : ℕ := i % D
                have hr1 : 1 ≤ r := Nat.div_pos (not_lt.mp hi_lo) hD1
                have hrK : r < K := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
                have hs : s < D := Nat.mod_lt i hD1
                have hi_eq : r * D + s = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i D
                have hdist : Int.natAbs ((i : ℤ) - ((r * D : ℕ) : ℤ)) ≤ D := by
                  have : (i : ℤ) - ((r * D : ℕ) : ℤ) = (s : ℤ) := by
                    have hZ : (r * D + s : ℤ) = (i : ℤ) := by exact_mod_cast hi_eq
                    push_cast at hZ ⊢; linarith only [hZ]
                  rw [this, Int.natAbs_natCast]; omega
                have hhi := (abs_lt.mp (hg i hi_ge_v him r (le_of_lt hrK) hdist)).2
                have hdiv_pos : 0 < F (2 ^ v * M) i / σ := div_pos hF_pos hσ
                have hr_mem : r ∈ S_nneg := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, le_of_lt hrK⟩, ?_⟩
                  rw [syracuseIncrements_replicate_take_sum_as K d r M (le_of_lt hrK)]
                  linarith only [hdiv_pos, hhi, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
                exact Finset.mem_biUnion.mpr ⟨r, hr_mem, Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, hi_eq⟩⟩
          have hcard_le : ((Finset.Icc 1 m).filter (fun i => 0 < F (2 ^ v * M) i)).card ≤ D + (D + 1) + D * j_lo := by
            refine le_trans (Finset.card_le_card hsub_all) (le_trans (Finset.card_union_le _ _) ?_)
            have h1 : (Finset.range D ∪ Finset.Icc (K * D) m).card ≤ D + (D + 1) := by
              refine le_trans (Finset.card_union_le _ _) ?_
              rw [Finset.card_range, Nat.card_Icc]; omega
            have h2 : (S_nneg.biUnion (fun r => (Finset.range D).image (fun s => r * D + s))).card ≤ D * j_lo := by
              refine le_trans Finset.card_biUnion_le ?_
              have hle_each : ∀ r ∈ S_nneg, ((Finset.range D).image (fun s => r * D + s)).card ≤ D := fun r _ =>
                le_trans Finset.card_image_le (by rw [Finset.card_range])
              have hs := Finset.sum_le_sum hle_each
              rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm S_nneg.card D] at hs
              exact le_trans hs (Nat.mul_le_mul_left D hgrid_ok)
            omega
          rw [div_le_iff₀ (Nat.cast_pos.mpr hm1)]
          have hcR : (((Finset.Icc 1 m).filter (fun i => 0 < F (2 ^ v * M) i)).card : ℝ) ≤ (D : ℝ) * ((j_lo : ℝ) + 3) := by
            have hnat : ((Finset.Icc 1 m).filter (fun i => 0 < F (2 ^ v * M) i)).card ≤ D * (j_lo + 3) := by
              have : D * (j_lo + 3) = D * j_lo + 3 * D := by ring
              omega
            exact_mod_cast hnat
          have hjlo_le : (j_lo : ℝ) ≤ (u - γ) * (K : ℝ) :=
            Nat.floor_le (mul_nonneg (by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left u (1 - u)) (by norm_num)); linarith only [this, hu0]) (Nat.cast_nonneg K))
          have hKD_R : (K : ℝ) * (D : ℝ) ≤ (m : ℝ) := by exact_mod_cast hKd_le
          have hmul1 : (D : ℝ) * ((j_lo : ℝ) + 3) ≤ u * ((K : ℝ) * (D : ℝ)) := by
            have h1 : (j_lo : ℝ) + 3 ≤ u * (K : ℝ) := by linarith only [hjlo_le, hγK, sub_mul u γ (K : ℝ)]
            have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) D)
            linarith only [h2, show (D : ℝ) * (u * (K : ℝ)) = u * ((K : ℝ) * (D : ℝ)) by ring]
          have hmul2 := mul_le_mul_of_nonneg_left hKD_R (le_of_lt hu0)
          linarith only [hcR, hmul1, hmul2]
        · exact Or.inr hg
      have htv1 := (abs_lt.mp (htv_E (fun xs => ((Finset.Icc 1 K).filter (fun r => η * Real.sqrt (N_grid : ℝ) < (xs.take r).sum)).card ≤ j_hi))).2
      have htv2 := (abs_lt.mp (htv_E (fun xs => ((Finset.Icc 1 K).filter (fun r => -(η * Real.sqrt (N_grid : ℝ)) < (xs.take r).sum)).card ≤ j_lo))).1
      rw [Real.dist_eq]; apply abs_lt.mpr; constructor
      · linarith only [hlo_inc, htv2, hgrid_lo, hbad_lt, hε]
      · linarith only [hup_inc, htv1, hgrid_up, hbad_lt, hε]

private theorem macro_second_arcsine_as
    (F : ℕ → ℕ → ℝ) (lam : ℕ) (hlam : 1 ≤ lam) {σ c_map : ℝ} (hσ : 0 < σ) (hc_pos : 0 < c_map)
    (hF0 : ∀ n, F n 0 = 0)
    (hF_le0 : ∀ v M, 1 ≤ M → ∀ i ≤ v, F (2 ^ v * M) i ≤ 0)
    (hmacro : ∀ (v : ℕ) {η ε : ℝ}, 0 < η → 0 < ε → ∀ (K₀ : ℕ),
      ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧ ∀ (d₀ : ℕ), ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
        let Y := X / 2 ^ v
        let m := ⌊c_map * Real.log (X : ℝ)⌋₊
        let d := ⌊((c_map / (lam : ℝ)) / (K : ℝ)) * Real.log (Y : ℝ)⌋₊
        let N_grid := K * (2 * d)
        1 ≤ d ∧ d₀ ≤ d ∧ 1 ≤ m ∧ v < d ∧ K * (lam * d) ≤ m ∧ m - K * (lam * d) ≤ lam * d ∧
          (∀ (E : List ℝ → Prop),
            |probOddIcc Y (fun M => E ((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
              syrGridProb K d E| < ε) ∧
          probOddIcc Y (fun M =>
            ¬ (∀ i, v ≤ i → i ≤ m → ∀ r ≤ K, Int.natAbs ((i : ℤ) - ((r * (lam * d) : ℕ) : ℤ)) ≤ lam * d →
                |F (2 ^ v * M) i / σ - (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) M).sum : ℝ))| <
                  (3 * η / 4) * Real.sqrt (N_grid : ℝ))) < ε) :
    ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
        (firstArgmaxIdx (F n) ⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) / (⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) ≤ u))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) := by
  refine tendsto_arcsine_of_Ioo_as
    (fun X v => probIcc X (fun n => (firstArgmaxIdx (F n) ⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) / (⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) ≤ v))
    (fun X _ => probIcc_nonneg_as X _)
    (fun X {_ _} h12 => probIcc_mono X (fun _ _ h => le_trans h h12)) ?_ ?_
  · filter_upwards [eventually_floor_c_log_pos_as hc_pos, Filter.eventually_ge_atTop 1] with X hm1 hX1
    apply probIcc_eq_one_of_forall_as hX1; intro n _
    rw [div_le_one (Nat.cast_pos.mpr hm1)]
    exact_mod_cast firstArgmaxIdx_le (F n) _
  ·   intro u hu0 hu1
      rcases arcsine_01_bounds_as (le_of_lt hu0) (le_of_lt hu1) with ⟨hp0, hp1⟩
      apply probIcc_tendsto_of_oddIcc_shells_as _ hp0 hp1; intro v
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨γ, η, hγ_pos, hγ_lt, hη_pos, K₀, _, hgrid⟩ :=
        syrGrid_second_arcsine_bounds_as hu0 hu1 (show 0 < ε / 4 by positivity)
      obtain ⟨K, hK_ge, hK1, hpkg⟩ := hmacro v hη_pos (show 0 < ε / 4 by positivity) (max K₀ (max (⌈8 / γ⌉₊ + 4) (⌈8 / u⌉₊ + 4)))
      have hγK : 8 < γ * (K : ℝ) := by
        have h1 : ⌈8 / γ⌉₊ + 4 ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hK_ge)
        have h2 := Nat.le_ceil (8 / γ)
        have h3 : (⌈8 / γ⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast h1
        have h4 := (div_lt_iff₀ hγ_pos).mp (show 8 / γ < (K : ℝ) by linarith only [h2, h3])
        linarith only [h4, mul_comm (K : ℝ) γ]
      have huK : 8 < u * (K : ℝ) := by
        have h1 : ⌈8 / u⌉₊ + 4 ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hK_ge)
        have h2 := Nat.le_ceil (8 / u)
        have h3 : (⌈8 / u⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast h1
        have h4 := (div_lt_iff₀ hu0).mp (show 8 / u < (K : ℝ) by linarith only [h2, h3])
        linarith only [h4, mul_comm (K : ℝ) u]
      obtain ⟨d₀, _, hd₀_bd⟩ := hgrid (le_trans (le_max_left _ _) hK_ge)
      obtain ⟨X₀, _, hX₀⟩ := hpkg d₀
      refine ⟨X₀, fun X hX => ?_⟩
      rcases hX₀ hX with ⟨hd1, hd_d0, hm1, hv_lt_d, hKd_le, htail_le, htv_E, hbad_lt⟩
      set Y : ℕ := X / 2 ^ v
      set m : ℕ := ⌊c_map * Real.log (X : ℝ)⌋₊
      set d : ℕ := ⌊((c_map / (lam : ℝ)) / (K : ℝ)) * Real.log (Y : ℝ)⌋₊
      set D : ℕ := lam * d
      have hD1 : 1 ≤ D := Nat.mul_pos hlam hd1
      have hv_lt_D : v < D := lt_of_lt_of_le hv_lt_d (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right d hlam))
      set N_grid : ℕ := K * (2 * d)
      set j_lo : ℕ := ⌊(u - γ) * (K : ℝ)⌋₊
      set j_hi : ℕ := ⌈(u + γ) * (K : ℝ)⌉₊
      rcases hd₀_bd hd_d0 with ⟨hgrid_up, hgrid_lo⟩
      have hjlo_ge1 : 1 ≤ j_lo := by
        have h1 : (u - γ) * (K : ℝ) - 1 < (j_lo : ℝ) := by have := Nat.lt_floor_add_one ((u - γ) * (K : ℝ)); dsimp only [j_lo]; linarith only [this]
        have hγu : γ ≤ u / 4 := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left u (1 - u)) (by norm_num))
        have h2 : γ * (K : ℝ) ≤ (u / 4) * (K : ℝ) := mul_le_mul_of_nonneg_right hγu (Nat.cast_nonneg K)
        have h3 : (1 : ℝ) < (j_lo : ℝ) := by linarith only [h1, h2, huK, sub_mul u γ (K : ℝ)]
        exact_mod_cast le_of_lt h3
      have hjlo_ltK : j_lo < K := by
        have h1 : (j_lo : ℝ) ≤ (u - γ) * (K : ℝ) :=
          Nat.floor_le (mul_nonneg (by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left u (1 - u)) (by norm_num)); linarith only [this, hu0]) (Nat.cast_nonneg K))
        have h2 : (u - γ) * (K : ℝ) < (K : ℝ) := by nlinarith only [hu1, hγ_pos, show (0 : ℝ) < (K : ℝ) from Nat.cast_pos.mpr hK1]
        exact_mod_cast lt_of_le_of_lt h1 h2
      have hjhi_le_K : j_hi ≤ K := by
        have h1 : (j_hi : ℝ) < (u + γ) * (K : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : u + 2 * γ < 1 := by
          have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_right u (1 - u)) (by norm_num))
          linarith only [this, hu1]
        have h3 : (u + 2 * γ) * (K : ℝ) < (K : ℝ) := by nlinarith only [h2, show (0 : ℝ) < (K : ℝ) from Nat.cast_pos.mpr hK1]
        exact_mod_cast le_of_lt (show (j_hi : ℝ) < (K : ℝ) by linarith only [h1, hγK, h3])
      have hum_lt_jhi : u * (m : ℝ) < ((j_hi * D : ℕ) : ℝ) := by
        have hm_le : (m : ℝ) ≤ ((K : ℝ) + 1) * (D : ℝ) := by
          have : m ≤ (K + 1) * D := by rw [Nat.add_mul, one_mul]; omega
          exact_mod_cast this
        have hjhi_ge : (u + γ) * (K : ℝ) ≤ (j_hi : ℝ) := Nat.le_ceil _
        have h1 : u * ((K : ℝ) + 1) < (j_hi : ℝ) := by linarith only [hjhi_ge, hγK, hu1, mul_add u (K : ℝ) 1, add_mul u γ (K : ℝ)]
        have h2 := mul_lt_mul_of_pos_right h1 (Nat.cast_pos.mpr hD1)
        have h3 := mul_le_mul_of_nonneg_left hm_le (le_of_lt hu0)
        push_cast; linarith only [h2, h3, show u * (((K : ℝ) + 1) * (D : ℝ)) = u * ((K : ℝ) + 1) * (D : ℝ) by ring]
      have hjlo_lt_um : ((j_lo * D : ℕ) : ℝ) ≤ u * (m : ℝ) := by
        have hjlo_le : (j_lo : ℝ) ≤ (u - γ) * (K : ℝ) :=
          Nat.floor_le (mul_nonneg (by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left u (1 - u)) (by norm_num)); linarith only [this, hu0]) (Nat.cast_nonneg K))
        have hKD_R : ((K * D : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hKd_le
        have h1 : (j_lo : ℝ) ≤ u * (K : ℝ) := by linarith only [hjlo_le, hγK, sub_mul u γ (K : ℝ)]
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) D)
        have h3 := mul_le_mul_of_nonneg_left hKD_R (le_of_lt hu0)
        push_cast at h3 ⊢; linarith only [h2, h3, show u * ((K : ℝ) * (D : ℝ)) = u * (K : ℝ) * (D : ℝ) by ring]
      set Good : ℕ → Prop := fun M =>
        ∀ i, v ≤ i → i ≤ m → ∀ r ≤ K, Int.natAbs ((i : ℤ) - ((r * D : ℕ) : ℤ)) ≤ D →
          |F (2 ^ v * M) i / σ - (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) M).sum : ℝ))| <
            (3 * η / 4) * Real.sqrt (N_grid : ℝ)
      have hup_inc : probOddIcc Y (fun M => (firstArgmaxIdx (F (2 ^ v * M)) m : ℝ) / (m : ℝ) ≤ u) ≤
          probOddIcc Y (fun M => ∃ r₁ ≤ j_hi, ∀ r₂, j_hi < r₂ → r₂ ≤ K →
            (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r₂).sum +
              (-(4 * η * Real.sqrt (N_grid : ℝ))) ≤
            (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r₁).sum) +
          probOddIcc Y (fun M => ¬ Good M) := by
        refine le_trans (probOddIcc_mono Y ?_) (probOddIcc_union_le_as Y _ _)
        intro M hM harg
        have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
        by_cases hg : Good M
        · left
          set k_star : ℕ := firstArgmaxIdx (F (2 ^ v * M)) m
          have hk_le_m : k_star ≤ m := firstArgmaxIdx_le _ m
          have hk_le_um : (k_star : ℝ) ≤ u * (m : ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr hm1)).mp harg
          have hk_lt_jhi : k_star < j_hi * D := by exact_mod_cast lt_of_le_of_lt hk_le_um hum_lt_jhi
          -- Either `k_star < v` (then `k_star = 0`, use `r₁ = 0`!) or `v ≤ k_star` (use `r₁ = k_star / D`!)
          by_cases hkv : k_star < v
          · have hk0 : k_star = 0 := by
              by_contra hne
              have hlt := firstArgmaxIdx_strict_before (F (2 ^ v * M)) m 0 (by omega)
              have hle0 := hF_le0 v M hM1 k_star (le_of_lt hkv)
              rw [hF0] at hlt; linarith only [hlt, hle0]
            refine ⟨0, Nat.zero_le j_hi, fun r₂ hr₂1 hr₂2 => ?_⟩
            rw [syracuseIncrements_replicate_take_sum_as K d r₂ M hr₂2, syracuseIncrements_replicate_take_sum_as K d 0 M (Nat.zero_le K)]
            simp only [zero_mul, Nat.cast_zero, mul_zero, syracuseVals, List.sum_nil, sub_zero]
            have hr₂_ge1 : 1 ≤ r₂ := by omega
            have hr₂D_v : v ≤ r₂ * D := le_trans (le_of_lt hv_lt_D) (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right D hr₂_ge1))
            have hr₂D_m : r₂ * D ≤ m := le_trans (Nat.mul_le_mul_right D hr₂2) hKd_le
            have hmax := firstArgmaxIdx_is_max (F (2 ^ v * M)) m (r₂ * D) hr₂D_m
            have hmax0 : F (2 ^ v * M) (r₂ * D) ≤ 0 := by
              have : firstArgmaxIdx (F (2 ^ v * M)) m = 0 := hk0
              rw [this, hF0] at hmax; exact hmax
            have hg2 := (abs_lt.mp (hg (r₂ * D) hr₂D_v hr₂D_m r₂ hr₂2 (by simp))).1
            have hdiv0 : F (2 ^ v * M) (r₂ * D) / σ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hmax0 (le_of_lt hσ)
            linarith only [hdiv0, hg2, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
          · have hkv' : v ≤ k_star := not_lt.mp hkv
            set r₁ : ℕ := k_star / D
            have hr₁_le : r₁ ≤ j_hi := le_of_lt (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk_lt_jhi))
            have hdist1 : Int.natAbs ((k_star : ℤ) - ((r₁ * D : ℕ) : ℤ)) ≤ D := by
              have heq : r₁ * D + k_star % D = k_star := by rw [Nat.mul_comm]; exact Nat.div_add_mod k_star D
              have hsub : (k_star : ℤ) - ((r₁ * D : ℕ) : ℤ) = ((k_star % D : ℕ) : ℤ) := by
                have hZ : (r₁ * D + k_star % D : ℤ) = (k_star : ℤ) := by exact_mod_cast heq
                push_cast at hZ ⊢; linarith only [hZ]
              rw [hsub, Int.natAbs_natCast]; exact le_of_lt (Nat.mod_lt k_star hD1)
            refine ⟨r₁, hr₁_le, fun r₂ hr₂1 hr₂2 => ?_⟩
            rw [syracuseIncrements_replicate_take_sum_as K d r₂ M hr₂2,
              syracuseIncrements_replicate_take_sum_as K d r₁ M (le_trans hr₁_le hjhi_le_K)]
            have hr₂_ge1 : 1 ≤ r₂ := by omega
            have hr₂D_v : v ≤ r₂ * D := le_trans (le_of_lt hv_lt_D) (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right D hr₂_ge1))
            have hr₂D_m : r₂ * D ≤ m := le_trans (Nat.mul_le_mul_right D hr₂2) hKd_le
            have hmax := firstArgmaxIdx_is_max (F (2 ^ v * M)) m (r₂ * D) hr₂D_m
            have hmax_div : F (2 ^ v * M) (r₂ * D) / σ ≤ F (2 ^ v * M) k_star / σ := div_le_div_of_nonneg_right hmax (le_of_lt hσ)
            have hg1 := (abs_lt.mp (hg k_star hkv' hk_le_m r₁ (le_trans hr₁_le hjhi_le_K) hdist1)).2
            have hg2 := (abs_lt.mp (hg (r₂ * D) hr₂D_v hr₂D_m r₂ hr₂2 (by simp))).1
            linarith only [hmax_div, hg1, hg2, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
        · exact Or.inr hg
      have hlo_inc : probOddIcc Y (fun M => ∃ r₁ ≤ j_lo, ∀ r₂, j_lo < r₂ → r₂ ≤ K →
            (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r₂).sum +
              (4 * η * Real.sqrt (N_grid : ℝ)) ≤
            (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r₁).sum) ≤
          probOddIcc Y (fun M => (firstArgmaxIdx (F (2 ^ v * M)) m : ℝ) / (m : ℝ) ≤ u) +
          probOddIcc Y (fun M => ¬ Good M) := by
        refine le_trans (probOddIcc_mono Y ?_) (probOddIcc_union_le_as Y _ _)
        intro M _ ⟨r₁, hr₁, hall⟩
        by_cases hg : Good M
        · left
          have harg_le : firstArgmaxIdx (F (2 ^ v * M)) m ≤ j_lo * D := by
            by_contra hgt; push Not at hgt
            set k₂ : ℕ := firstArgmaxIdx (F (2 ^ v * M)) m
            have hk₂_le : k₂ ≤ m := firstArgmaxIdx_le _ m
            have hk₂_v : v ≤ k₂ := by
              have h1 : D ≤ j_lo * D := le_trans (by rw [one_mul]) (Nat.mul_le_mul_right D hjlo_ge1); omega
            set r₂ : ℕ := min K (k₂ / D + 1)
            have hr₂_gt : j_lo < r₂ := by
              dsimp only [r₂]; rw [lt_min_iff]; refine ⟨hjlo_ltK, ?_⟩
              have hq : j_lo ≤ k₂ / D := (Nat.le_div_iff_mul_le hD1).mpr (le_of_lt hgt); omega
            have hr₂_le : r₂ ≤ K := min_le_left _ _
            have hdist2 : Int.natAbs ((k₂ : ℤ) - ((r₂ * D : ℕ) : ℤ)) ≤ D := by
              by_cases hleK : k₂ / D + 1 ≤ K
              · have hr₂_eq : r₂ = k₂ / D + 1 := min_eq_right hleK
                have heq : (k₂ / D) * D + k₂ % D = k₂ := by rw [Nat.mul_comm]; exact Nat.div_add_mod k₂ D
                have hle : k₂ ≤ r₂ * D := by rw [hr₂_eq, Nat.add_mul, one_mul]; have := Nat.mod_lt k₂ hD1; omega
                have hdiff : r₂ * D - k₂ ≤ D := by rw [hr₂_eq, Nat.add_mul, one_mul]; omega
                have hZ : (k₂ : ℤ) - ((r₂ * D : ℕ) : ℤ) = -(((r₂ * D - k₂ : ℕ) : ℤ)) := by
                  have : ((r₂ * D : ℕ) : ℤ) = (k₂ : ℤ) + ((r₂ * D - k₂ : ℕ) : ℤ) := by exact_mod_cast (Nat.add_sub_of_le hle).symm
                  linarith only [this]
                rw [hZ, Int.natAbs_neg, Int.natAbs_natCast]; exact hdiff
              · have hr₂_eq : r₂ = K := min_eq_left (by omega)
                have hle : K * D ≤ k₂ := (Nat.le_div_iff_mul_le hD1).mp (by omega)
                have hdiff : k₂ - K * D ≤ D := by omega
                have hZ : (k₂ : ℤ) - ((r₂ * D : ℕ) : ℤ) = ((k₂ - K * D : ℕ) : ℤ) := by
                  rw [hr₂_eq]
                  have : (k₂ : ℤ) = ((K * D : ℕ) : ℤ) + ((k₂ - K * D : ℕ) : ℤ) := by exact_mod_cast (Nat.add_sub_of_le hle).symm
                  linarith only [this]
                rw [hZ, Int.natAbs_natCast]; exact hdiff
            have hgap := hall r₂ hr₂_gt hr₂_le
            rw [syracuseIncrements_replicate_take_sum_as K d r₂ M hr₂_le,
              syracuseIncrements_replicate_take_sum_as K d r₁ M (le_trans hr₁ (le_of_lt hjlo_ltK))] at hgap
            have hg2 := (abs_lt.mp (hg k₂ hk₂_v hk₂_le r₂ hr₂_le hdist2)).2
            have hg1_low : -(3 * η / 4 * Real.sqrt (N_grid : ℝ)) <
                F (2 ^ v * M) (r₁ * D) / σ - (2 * ((r₁ * d : ℕ) : ℝ) - ((syracuseVals (r₁ * d) M).sum : ℝ)) := by
              by_cases hr₁0 : r₁ = 0
              · subst hr₁0; simp only [zero_mul, hF0, zero_div, Nat.cast_zero, mul_zero, syracuseVals, List.sum_nil, sub_zero]
                have : 0 < (3 * η / 4) * Real.sqrt (N_grid : ℝ) := by positivity
                linarith only [this]
              · have hr₁_ge1 : 1 ≤ r₁ := by omega
                have hr₁D_v : v ≤ r₁ * D := le_trans (le_of_lt hv_lt_D) (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right D hr₁_ge1))
                have hr₁D_m : r₁ * D ≤ m := le_trans (Nat.mul_le_mul_right D (le_trans hr₁ (le_of_lt hjlo_ltK))) hKd_le
                exact (abs_lt.mp (hg (r₁ * D) hr₁D_v hr₁D_m r₁ (le_trans hr₁ (le_of_lt hjlo_ltK)) (by simp))).1
            have hmax := firstArgmaxIdx_is_max (F (2 ^ v * M)) m (r₁ * D)
              (le_trans (Nat.mul_le_mul_right D (le_trans hr₁ (le_of_lt hjlo_ltK))) hKd_le)
            have hmax_div : F (2 ^ v * M) (r₁ * D) / σ ≤ F (2 ^ v * M) k₂ / σ := div_le_div_of_nonneg_right hmax (le_of_lt hσ)
            linarith only [hgap, hg1_low, hg2, hmax_div, show 0 < η * Real.sqrt (N_grid : ℝ) by positivity]
          rw [div_le_iff₀ (Nat.cast_pos.mpr hm1)]
          have hR : ((firstArgmaxIdx (F (2 ^ v * M)) m : ℕ) : ℝ) ≤ ((j_lo * D : ℕ) : ℝ) := Nat.cast_le.mpr harg_le
          linarith only [hR, hjlo_lt_um]
        · exact Or.inr hg
      have htv1 := (abs_lt.mp (htv_E (fun xs => ∃ r₁ ≤ j_hi, ∀ r₂, j_hi < r₂ → r₂ ≤ K →
        (xs.take r₂).sum + (-(4 * η * Real.sqrt (N_grid : ℝ))) ≤ (xs.take r₁).sum))).2
      have htv2 := (abs_lt.mp (htv_E (fun xs => ∃ r₁ ≤ j_lo, ∀ r₂, j_lo < r₂ → r₂ ≤ K →
        (xs.take r₂).sum + (4 * η * Real.sqrt (N_grid : ℝ)) ≤ (xs.take r₁).sum))).1
      rw [Real.dist_eq]; apply abs_lt.mpr; constructor
      · linarith only [hlo_inc, htv2, hgrid_lo, hbad_lt, hε]
      · linarith only [hup_inc, htv1, hgrid_up, hbad_lt, hε]

private theorem macro_third_arcsine_as
    (F : ℕ → ℕ → ℝ) (lam : ℕ) (hlam : 1 ≤ lam) {σ c_map : ℝ} (hσ : 0 < σ) (hc_pos : 0 < c_map)
    (hmacro : ∀ (v : ℕ) {η ε : ℝ}, 0 < η → 0 < ε → ∀ (K₀ : ℕ),
      ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧ ∀ (d₀ : ℕ), ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
        let Y := X / 2 ^ v
        let m := ⌊c_map * Real.log (X : ℝ)⌋₊
        let d := ⌊((c_map / (lam : ℝ)) / (K : ℝ)) * Real.log (Y : ℝ)⌋₊
        let N_grid := K * (2 * d)
        1 ≤ d ∧ d₀ ≤ d ∧ 1 ≤ m ∧ v < d ∧ K * (lam * d) ≤ m ∧ m - K * (lam * d) ≤ lam * d ∧
          (∀ (E : List ℝ → Prop),
            |probOddIcc Y (fun M => E ((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
              syrGridProb K d E| < ε) ∧
          probOddIcc Y (fun M =>
            ¬ (∀ i, v ≤ i → i ≤ m → ∀ r ≤ K, Int.natAbs ((i : ℤ) - ((r * (lam * d) : ℕ) : ℤ)) ≤ lam * d →
                |F (2 ^ v * M) i / σ - (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) M).sum : ℝ))| <
                  (3 * η / 4) * Real.sqrt (N_grid : ℝ))) < ε) :
    ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
        (lastZeroCrossIdx (F n) ⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) / (⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) ≤ u))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) := by
  refine tendsto_arcsine_of_Ioo_as
    (fun X v => probIcc X (fun n => (lastZeroCrossIdx (F n) ⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) / (⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) ≤ v))
    (fun X _ => probIcc_nonneg_as X _)
    (fun X {_ _} h12 => probIcc_mono X (fun _ _ h => le_trans h h12)) ?_ ?_
  · filter_upwards [eventually_floor_c_log_pos_as hc_pos, Filter.eventually_ge_atTop 1] with X hm1 hX1
    apply probIcc_eq_one_of_forall_as hX1; intro n _
    rw [div_le_one (Nat.cast_pos.mpr hm1)]
    exact_mod_cast lastZeroCrossIdx_le (F n) _
  ·   intro u hu0 hu1
      rcases arcsine_01_bounds_as (le_of_lt hu0) (le_of_lt hu1) with ⟨hp0, hp1⟩
      apply probIcc_tendsto_of_oddIcc_shells_as _ hp0 hp1; intro v
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨γ, η, hγ_pos, hγ_lt, hη_pos, K₀, _, hgrid⟩ :=
        syrGrid_third_arcsine_bounds_as hu0 hu1 (show 0 < ε / 4 by positivity)
      obtain ⟨K, hK_ge, hK1, hpkg⟩ := hmacro v hη_pos (show 0 < ε / 8 by positivity) (max K₀ (max (⌈8 / γ⌉₊ + 4) (⌈8 / u⌉₊ + 4)))
      have hγK : 8 < γ * (K : ℝ) := by
        have h1 : ⌈8 / γ⌉₊ + 4 ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hK_ge)
        have h2 := Nat.le_ceil (8 / γ)
        have h3 : (⌈8 / γ⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast h1
        have h4 := (div_lt_iff₀ hγ_pos).mp (show 8 / γ < (K : ℝ) by linarith only [h2, h3])
        linarith only [h4, mul_comm (K : ℝ) γ]
      have huK : 8 < u * (K : ℝ) := by
        have h1 : ⌈8 / u⌉₊ + 4 ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hK_ge)
        have h2 := Nat.le_ceil (8 / u)
        have h3 : (⌈8 / u⌉₊ : ℝ) + 4 ≤ (K : ℝ) := by exact_mod_cast h1
        have h4 := (div_lt_iff₀ hu0).mp (show 8 / u < (K : ℝ) by linarith only [h2, h3])
        linarith only [h4, mul_comm (K : ℝ) u]
      obtain ⟨d₀, _, hd₀_bd⟩ := hgrid (le_trans (le_max_left _ _) hK_ge)
      obtain ⟨X₀, _, hX₀⟩ := hpkg d₀
      refine ⟨X₀, fun X hX => ?_⟩
      rcases hX₀ hX with ⟨hd1, hd_d0, hm1, hv_lt_d, hKd_le, htail_le, htv_E, hbad_lt⟩
      set Y : ℕ := X / 2 ^ v
      set m : ℕ := ⌊c_map * Real.log (X : ℝ)⌋₊
      set d : ℕ := ⌊((c_map / (lam : ℝ)) / (K : ℝ)) * Real.log (Y : ℝ)⌋₊
      set D : ℕ := lam * d
      have hD1 : 1 ≤ D := Nat.mul_pos hlam hd1
      have hv_lt_D : v < D := lt_of_lt_of_le hv_lt_d (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right d hlam))
      set N_grid : ℕ := K * (2 * d)
      set j_lo : ℕ := ⌊(u - γ) * (K : ℝ)⌋₊
      set j_hi : ℕ := ⌈(u + γ) * (K : ℝ)⌉₊
      rcases hd₀_bd hd_d0 with ⟨hgrid_up, hgrid_lo⟩
      have hjlo_ge1 : 1 ≤ j_lo := by
        have h1 : (u - γ) * (K : ℝ) - 1 < (j_lo : ℝ) := by have := Nat.lt_floor_add_one ((u - γ) * (K : ℝ)); dsimp only [j_lo]; linarith only [this]
        have hγu : γ ≤ u / 4 := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left u (1 - u)) (by norm_num))
        have h2 : γ * (K : ℝ) ≤ (u / 4) * (K : ℝ) := mul_le_mul_of_nonneg_right hγu (Nat.cast_nonneg K)
        exact_mod_cast le_of_lt (show (1 : ℝ) < (j_lo : ℝ) by linarith only [h1, h2, huK, sub_mul u γ (K : ℝ)])
      have hjlo_ltK : j_lo < K := by
        have h1 : (j_lo : ℝ) ≤ (u - γ) * (K : ℝ) :=
          Nat.floor_le (mul_nonneg (by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left u (1 - u)) (by norm_num)); linarith only [this, hu0]) (Nat.cast_nonneg K))
        have h2 : (u - γ) * (K : ℝ) < (K : ℝ) := by nlinarith only [hu1, hγ_pos, show (0 : ℝ) < (K : ℝ) from Nat.cast_pos.mpr hK1]
        exact_mod_cast lt_of_le_of_lt h1 h2
      have hjhi_ge1 : 1 ≤ j_hi := by
        have h1 : (u + γ) * (K : ℝ) ≤ (j_hi : ℝ) := Nat.le_ceil _
        exact_mod_cast le_of_lt (show (1 : ℝ) < (j_hi : ℝ) by nlinarith only [h1, huK, hγ_pos, show (0 : ℝ) < (K : ℝ) from Nat.cast_pos.mpr hK1])
      have hjhi_le_K : j_hi ≤ K := by
        have h1 : (j_hi : ℝ) < (u + γ) * (K : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2 : u + 2 * γ < 1 := by
          have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_right u (1 - u)) (by norm_num))
          linarith only [this, hu1]
        have h3 : (u + 2 * γ) * (K : ℝ) < (K : ℝ) := by nlinarith only [h2, show (0 : ℝ) < (K : ℝ) from Nat.cast_pos.mpr hK1]
        exact_mod_cast le_of_lt (show (j_hi : ℝ) < (K : ℝ) by linarith only [h1, hγK, h3])
      have hum_lt_jhi : u * (m : ℝ) < ((j_hi * D : ℕ) : ℝ) := by
        have hm_le : (m : ℝ) ≤ ((K : ℝ) + 1) * (D : ℝ) := by
          have : m ≤ (K + 1) * D := by rw [Nat.add_mul, one_mul]; omega
          exact_mod_cast this
        have hjhi_ge : (u + γ) * (K : ℝ) ≤ (j_hi : ℝ) := Nat.le_ceil _
        have h1 : u * ((K : ℝ) + 1) < (j_hi : ℝ) := by linarith only [hjhi_ge, hγK, hu1, mul_add u (K : ℝ) 1, add_mul u γ (K : ℝ)]
        have h2 := mul_lt_mul_of_pos_right h1 (Nat.cast_pos.mpr hD1)
        have h3 := mul_le_mul_of_nonneg_left hm_le (le_of_lt hu0)
        push_cast; linarith only [h2, h3, show u * (((K : ℝ) + 1) * (D : ℝ)) = u * ((K : ℝ) + 1) * (D : ℝ) by ring]
      have hjlo_lt_um : ((j_lo * D : ℕ) : ℝ) ≤ u * (m : ℝ) := by
        have hjlo_le : (j_lo : ℝ) ≤ (u - γ) * (K : ℝ) :=
          Nat.floor_le (mul_nonneg (by have := le_trans (le_of_lt hγ_lt) (div_le_div_of_nonneg_right (min_le_left u (1 - u)) (by norm_num)); linarith only [this, hu0]) (Nat.cast_nonneg K))
        have hKD_R : ((K * D : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hKd_le
        have h1 : (j_lo : ℝ) ≤ u * (K : ℝ) := by linarith only [hjlo_le, hγK, sub_mul u γ (K : ℝ)]
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) D)
        have h3 := mul_le_mul_of_nonneg_left hKD_R (le_of_lt hu0)
        push_cast at h3 ⊢; linarith only [h2, h3, show u * ((K : ℝ) * (D : ℝ)) = u * (K : ℝ) * (D : ℝ) by ring]
      set Good : ℕ → Prop := fun M =>
        ∀ i, v ≤ i → i ≤ m → ∀ r ≤ K, Int.natAbs ((i : ℤ) - ((r * D : ℕ) : ℤ)) ≤ D →
          |F (2 ^ v * M) i / σ - (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) M).sum : ℝ))| <
            (3 * η / 4) * Real.sqrt (N_grid : ℝ)
      have hup_inc : probOddIcc Y (fun M => (lastZeroCrossIdx (F (2 ^ v * M)) m : ℝ) / (m : ℝ) ≤ u) ≤
          probOddIcc Y (fun M => ∀ r, j_hi ≤ r → r ≤ K → -(2 * η * Real.sqrt (N_grid : ℝ)) <
            (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum) +
          probOddIcc Y (fun M => ∀ r, j_hi ≤ r → r ≤ K →
            (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum < 2 * η * Real.sqrt (N_grid : ℝ)) +
          probOddIcc Y (fun M => ¬ Good M) := by
        have hmono : probOddIcc Y (fun M => (lastZeroCrossIdx (F (2 ^ v * M)) m : ℝ) / (m : ℝ) ≤ u) ≤
            probOddIcc Y (fun M =>
              ((∀ r, j_hi ≤ r → r ≤ K → -(2 * η * Real.sqrt (N_grid : ℝ)) <
                (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum) ∨
               (∀ r, j_hi ≤ r → r ≤ K →
                (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum < 2 * η * Real.sqrt (N_grid : ℝ))) ∨
              ¬ Good M) := by
          apply probOddIcc_mono; intro M _ hlz
          by_cases hg : Good M
          · left
            have hlz_le_um : (lastZeroCrossIdx (F (2 ^ v * M)) m : ℝ) ≤ u * (m : ℝ) := (div_le_iff₀ (Nat.cast_pos.mpr hm1)).mp hlz
            have hlz_lt_jhi : lastZeroCrossIdx (F (2 ^ v * M)) m < j_hi * D := by exact_mod_cast lt_of_le_of_lt hlz_le_um hum_lt_jhi
            have hlz_lt_m : lastZeroCrossIdx (F (2 ^ v * M)) m < m :=
              lt_of_lt_of_le hlz_lt_jhi (le_trans (Nat.mul_le_mul_right D hjhi_le_K) hKd_le)
            rcases lastZeroCrossIdx_tail_same_sign (F (2 ^ v * M)) hlz_lt_m le_rfl with hpos | hneg
            · left; intro r hr1 hr2
              rw [syracuseIncrements_replicate_take_sum_as K d r M hr2]
              have hrD_v : v ≤ r * D := le_trans (le_of_lt hv_lt_D) (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right D (le_trans hjhi_ge1 hr1)))
              have hrD_m : r * D ≤ m := le_trans (Nat.mul_le_mul_right D hr2) hKd_le
              have hF := hpos (r * D) (lt_of_lt_of_le hlz_lt_jhi (Nat.mul_le_mul_right D hr1)) hrD_m
              have hdiv : 0 < F (2 ^ v * M) (r * D) / σ := div_pos hF hσ
              have hhi := (abs_lt.mp (hg (r * D) hrD_v hrD_m r hr2 (by simp))).2
              linarith only [hdiv, hhi, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
            · right; intro r hr1 hr2
              rw [syracuseIncrements_replicate_take_sum_as K d r M hr2]
              have hrD_v : v ≤ r * D := le_trans (le_of_lt hv_lt_D) (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right D (le_trans hjhi_ge1 hr1)))
              have hrD_m : r * D ≤ m := le_trans (Nat.mul_le_mul_right D hr2) hKd_le
              have hF := hneg (r * D) (lt_of_lt_of_le hlz_lt_jhi (Nat.mul_le_mul_right D hr1)) hrD_m
              have hdiv : F (2 ^ v * M) (r * D) / σ < 0 := div_neg_of_neg_of_pos hF hσ
              have hlo := (abs_lt.mp (hg (r * D) hrD_v hrD_m r hr2 (by simp))).1
              linarith only [hdiv, hlo, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
          · exact Or.inr hg
        exact le_trans hmono (le_trans (probOddIcc_union_le_as Y _ _) (add_le_add (probOddIcc_union_le_as Y _ _) le_rfl))
      have hlo_inc : probOddIcc Y (fun M => ∀ r, j_lo ≤ r → r ≤ K → 2 * η * Real.sqrt (N_grid : ℝ) <
            (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum) +
          probOddIcc Y (fun M => ∀ r, j_lo ≤ r → r ≤ K →
            (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum < -(2 * η * Real.sqrt (N_grid : ℝ))) ≤
          probOddIcc Y (fun M => (lastZeroCrossIdx (F (2 ^ v * M)) m : ℝ) / (m : ℝ) ≤ u) +
          probOddIcc Y (fun M => ¬ Good M) := by
        have hdisj := probOddIcc_disjoint_union_as Y
          (fun M => ∀ r, j_lo ≤ r → r ≤ K → 2 * η * Real.sqrt (N_grid : ℝ) <
            (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum)
          (fun M => ∀ r, j_lo ≤ r → r ≤ K →
            (((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ))).take r).sum < -(2 * η * Real.sqrt (N_grid : ℝ)))
          (fun M _ ⟨h1, h2⟩ => by
            have ha := h1 K (le_of_lt hjlo_ltK) le_rfl; have hb := h2 K (le_of_lt hjlo_ltK) le_rfl
            linarith only [ha, hb, show 0 ≤ 2 * η * Real.sqrt (N_grid : ℝ) by positivity])
        rw [← hdisj]
        refine le_trans (probOddIcc_mono Y ?_) (probOddIcc_union_le_as Y _ _)
        intro M _ htail
        by_cases hg : Good M
        · left
          have hjlo_D_le_m : j_lo * D ≤ m := le_trans (Nat.mul_le_mul_right D (le_of_lt hjlo_ltK)) hKd_le
          have hdist_r : ∀ i, j_lo * D ≤ i → i ≤ m →
              v ≤ i ∧ j_lo ≤ min K (i / D) ∧ min K (i / D) ≤ K ∧ Int.natAbs ((i : ℤ) - ((min K (i / D) * D : ℕ) : ℤ)) ≤ D := by
            intro i hi1 hi2
            have hiv : v ≤ i := le_trans (le_of_lt hv_lt_D) (le_trans (le_trans (by rw [one_mul]) (Nat.mul_le_mul_right D hjlo_ge1)) hi1)
            refine ⟨hiv, le_min (le_of_lt hjlo_ltK) ((Nat.le_div_iff_mul_le hD1).mpr hi1), min_le_left _ _, ?_⟩
            by_cases hleK : i / D ≤ K
            · rw [min_eq_right hleK]
              have heq : (i / D) * D + i % D = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i D
              have hZ : (i : ℤ) - (((i / D) * D : ℕ) : ℤ) = ((i % D : ℕ) : ℤ) := by
                have : ((i / D) * D + i % D : ℤ) = (i : ℤ) := by exact_mod_cast heq
                push_cast at this ⊢; linarith only [this]
              rw [hZ, Int.natAbs_natCast]; exact le_of_lt (Nat.mod_lt i hD1)
            · rw [min_eq_left (by omega)]
              have hle : K * D ≤ i := (Nat.le_div_iff_mul_le hD1).mp (by omega)
              have hdiff : i - K * D ≤ D := by omega
              have hZ : (i : ℤ) - ((K * D : ℕ) : ℤ) = ((i - K * D : ℕ) : ℤ) := by
                have : (i : ℤ) = ((K * D : ℕ) : ℤ) + ((i - K * D : ℕ) : ℤ) := by exact_mod_cast (Nat.add_sub_of_le hle).symm
                linarith only [this]
              rw [hZ, Int.natAbs_natCast]; exact hdiff
          have hlz_le : lastZeroCrossIdx (F (2 ^ v * M)) m ≤ j_lo * D := by
            rcases htail with hpos | hneg
            · refine lastZeroCrossIdx_le_of_pos (F (2 ^ v * M)) hjlo_D_le_m fun i hi1 hi2 => ?_
              rcases hdist_r i hi1 hi2 with ⟨hiv, hr1, hr2, hdist⟩
              have hgt := hpos (min K (i / D)) hr1 hr2
              rw [syracuseIncrements_replicate_take_sum_as K d _ M hr2] at hgt
              have hlow := (abs_lt.mp (hg i hiv hi2 _ hr2 hdist)).1
              have hdiv : 0 < F (2 ^ v * M) i / σ := by linarith only [hgt, hlow, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
              exact (div_pos_iff_of_pos_right hσ).mp hdiv
            · refine lastZeroCrossIdx_le_of_neg (F (2 ^ v * M)) hjlo_D_le_m fun i hi1 hi2 => ?_
              rcases hdist_r i hi1 hi2 with ⟨hiv, hr1, hr2, hdist⟩
              have hlt := hneg (min K (i / D)) hr1 hr2
              rw [syracuseIncrements_replicate_take_sum_as K d _ M hr2] at hlt
              have hhi := (abs_lt.mp (hg i hiv hi2 _ hr2 hdist)).2
              have hdiv : F (2 ^ v * M) i / σ < 0 := by linarith only [hlt, hhi, show 0 ≤ η * Real.sqrt (N_grid : ℝ) by positivity]
              exact (div_neg_iff.mp hdiv).resolve_left (by intro ⟨_, h⟩; linarith only [h, hσ]) |>.1
          rw [div_le_iff₀ (Nat.cast_pos.mpr hm1)]
          have hR : ((lastZeroCrossIdx (F (2 ^ v * M)) m : ℕ) : ℝ) ≤ ((j_lo * D : ℕ) : ℝ) := Nat.cast_le.mpr hlz_le
          linarith only [hR, hjlo_lt_um]
        · exact Or.inr hg
      have htv1a := (abs_lt.mp (htv_E (fun xs => ∀ r, j_hi ≤ r → r ≤ K → -(2 * η * Real.sqrt (N_grid : ℝ)) < (xs.take r).sum))).2
      have htv1b := (abs_lt.mp (htv_E (fun xs => ∀ r, j_hi ≤ r → r ≤ K → (xs.take r).sum < 2 * η * Real.sqrt (N_grid : ℝ)))).2
      have htv2a := (abs_lt.mp (htv_E (fun xs => ∀ r, j_lo ≤ r → r ≤ K → 2 * η * Real.sqrt (N_grid : ℝ) < (xs.take r).sum))).1
      have htv2b := (abs_lt.mp (htv_E (fun xs => ∀ r, j_lo ≤ r → r ≤ K → (xs.take r).sum < -(2 * η * Real.sqrt (N_grid : ℝ))))).1
      rw [Real.dist_eq]; apply abs_lt.mpr; constructor
      · linarith only [hlo_inc, htv2a, htv2b, hgrid_lo, hbad_lt, hε]
      · linarith only [hup_inc, htv1a, htv1b, hgrid_up, hbad_lt, hε]

private theorem arcsine_all_three_of_macro_bridge_as
    (F : ℕ → ℕ → ℝ) (lam : ℕ) (hlam : 1 ≤ lam) {σ c_map : ℝ} (hσ : 0 < σ) (hc_pos : 0 < c_map)
    (hF0 : ∀ n, F n 0 = 0)
    (hF_le0 : ∀ v M, 1 ≤ M → ∀ i ≤ v, F (2 ^ v * M) i ≤ 0)
    (hmacro : ∀ (v : ℕ) {η ε : ℝ}, 0 < η → 0 < ε → ∀ (K₀ : ℕ),
      ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧ ∀ (d₀ : ℕ), ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
        let Y := X / 2 ^ v
        let m := ⌊c_map * Real.log (X : ℝ)⌋₊
        let d := ⌊((c_map / (lam : ℝ)) / (K : ℝ)) * Real.log (Y : ℝ)⌋₊
        let N_grid := K * (2 * d)
        1 ≤ d ∧ d₀ ≤ d ∧ 1 ≤ m ∧ v < d ∧ K * (lam * d) ≤ m ∧ m - K * (lam * d) ≤ lam * d ∧
          (∀ (E : List ℝ → Prop),
            |probOddIcc Y (fun M => E ((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
              syrGridProb K d E| < ε) ∧
          probOddIcc Y (fun M =>
            ¬ (∀ i, v ≤ i → i ≤ m → ∀ r ≤ K, Int.natAbs ((i : ℤ) - ((r * (lam * d) : ℕ) : ℤ)) ≤ lam * d →
                |F (2 ^ v * M) i / σ - (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) M).sum : ℝ))| <
                  (3 * η / 4) * Real.sqrt (N_grid : ℝ))) < ε) :
    (∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
        (((Finset.Icc 1 ⌊c_map * Real.log (X : ℝ)⌋₊).filter (fun r => 0 < F n r)).card : ℝ) /
          (⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) ≤ u))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u)))) ∧
    (∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
        (firstArgmaxIdx (F n) ⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) / (⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) ≤ u))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u)))) ∧
    (∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
        (lastZeroCrossIdx (F n) ⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) / (⌊c_map * Real.log (X : ℝ)⌋₊ : ℝ) ≤ u))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u)))) :=
  ⟨macro_first_arcsine_as F lam hlam hσ hc_pos hmacro,
   macro_second_arcsine_as F lam hlam hσ hc_pos hF0 hF_le0 hmacro,
   macro_third_arcsine_as F lam hlam hσ hc_pos hmacro⟩

/-! #### Macro-Grid Bridge Verification for Compressed (`λ = 2`) & Standard (`λ = 3`) Collatz -/

/-- Unified Syracuse Good-Event-to-Macro-Grid bridge on fixed shell `v` for both Compressed (`λ = 2`)
and Standard (`λ = 3`) Collatz! -/
private theorem syr_macro_shell_good_event_as
    (F : ℕ → ℕ → ℝ) (τ : ℕ → ℕ → ℕ) (lam : ℕ) (hlam : 1 ≤ lam)
    {σ c_map C_jump : ℝ} (hσ : 0 < σ) (hc_pos : 0 < c_map)
    (hc_lt : c_map / (lam : ℝ) < 1 / Real.log (4 / 3 : ℝ)) (hCjump : 1 ≤ C_jump)
    (hτ0 : ∀ M, τ M 0 = 0)
    (hτ_mono : ∀ M j, τ M j ≤ τ M (j + 1))
    (hτ_step : ∀ M j, τ M (j + 1) - τ M j ≤ syracuseVal (syracuseIter j M) + 1)
    (hτ_dev : ∀ M j, |((τ M j : ℝ) - (lam : ℝ) * (j : ℝ))| = |2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ)|)
    (hF_btwn : ∀ v M, Odd M → ∀ i, v ≤ i → ∀ j, τ M j ≤ i - v → i - v ≤ τ M (j + 1) →
      |F (2 ^ v * M) i - σ * (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ))| ≤
        |Real.log (syracuseIter j M : ℝ) - (Real.log (M : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j M).sum : ℝ) * Real.log 2)| +
        C_jump * ((syracuseVal (syracuseIter j M) : ℝ) + 1) * Real.log 2 + (v : ℝ) * Real.log 2) :
    ∀ (v : ℕ) {η ε : ℝ}, 0 < η → 0 < ε → ∀ (K₀ : ℕ),
      ∃ K : ℕ, K₀ ≤ K ∧ 1 ≤ K ∧ ∀ (d₀ : ℕ), ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ {X : ℕ}, X₀ ≤ X →
        let Y := X / 2 ^ v
        let m := ⌊c_map * Real.log (X : ℝ)⌋₊
        let d := ⌊((c_map / (lam : ℝ)) / (K : ℝ)) * Real.log (Y : ℝ)⌋₊
        let N_grid := K * (2 * d)
        1 ≤ d ∧ d₀ ≤ d ∧ 1 ≤ m ∧ v < d ∧ K * (lam * d) ≤ m ∧ m - K * (lam * d) ≤ lam * d ∧
          (∀ (E : List ℝ → Prop),
            |probOddIcc Y (fun M => E ((syracuseIncrements (List.replicate K d) M).map (fun s : ℕ => 2 * (d : ℝ) - (s : ℝ)))) -
              syrGridProb K d E| < ε) ∧
          probOddIcc Y (fun M =>
            ¬ (∀ i, v ≤ i → i ≤ m → ∀ r ≤ K, Int.natAbs ((i : ℤ) - ((r * (lam * d) : ℕ) : ℤ)) ≤ lam * d →
                |F (2 ^ v * M) i / σ - (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) M).sum : ℝ))| <
                  (3 * η / 4) * Real.sqrt (N_grid : ℝ))) < ε := by
  intro v η ε hη hε K₀
  set c : ℝ := c_map / (lam : ℝ)
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr hlam
  have hc0 : 0 < c := div_pos hc_pos hlam_pos
  have hc1 : c < 1 / Real.log (4 / 3 : ℝ) := hc_lt
  set c_p : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcp0 : 0 < c_p := by dsimp only [c_p]; linarith only [hc0, hc1]
  have hcp1 : c_p < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_p]; linarith only [hc1]
  have hgap_c : 0 < c_p - c := by dsimp only [c_p]; linarith only [hc1]
  obtain ⟨K_log, hKlog_pos, hlog⟩ := probOddIcc_log_orbit_approx 1 le_rfl hcp0 hcp1
  obtain ⟨C_s, c₁, hCs_pos, hc₁_pos, hsup⟩ := collatz_sup_dev_tail hcp0 hcp1 1 le_rfl
  obtain ⟨C_t, hCt_pos, htight⟩ := collatz_donsker_tightness_walk hcp0 hcp1 1 le_rfl
  -- Choose `M₀ ≥ 1` so `C_s exp(-c₁ M₀^2) < ε / 6`!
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
  have hMdev_ge1 : 1 ≤ M_dev := by dsimp only [M_dev]; linarith only [div_pos hM₀_pos log_two_pos_as]
  -- Choose `η_w` so `(1 + C_jump * log 2 / (2 * σ)) * η_w * √(2 L_Y) ≤ (η / 2) * √N_grid`!
  set η_w : ℝ := (η / 2) * Real.sqrt (c / 2) / (1 + C_jump * Real.log 2 / σ)
  have hηw_pos : 0 < η_w := by have := log_two_pos_as; positivity
  set η_half : ℝ := η_w / 2
  have hηhalf_pos : 0 < η_half := by positivity
  set α_t : ℝ := η_half ^ 2 / (972 * c_p)
  have hαt_pos : 0 < α_t := by positivity
  set K_min : ℕ := ⌈25 * c_p * Real.log 2 / (1 - c_p * Real.log (4 / 3 : ℝ))⌉₊ + 2
  set K : ℕ := max (max K₀ 1) (max K_min (⌈288 / (α_t ^ 2 * ε)⌉₊ + 2))
  have hK_ge_K0 : K₀ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK1 : 1 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK_ge_min : K_min ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  refine ⟨K, hK_ge_K0, hK1, fun d₀ => ?_⟩
  set d_min : ℕ := max d₀ (v + 4)
  obtain ⟨Y_tv, hYtv2, htv⟩ := syr_grid_tv_oddIcc_as hc0 hc1 (K := K) (d₀ := d_min) hK1 hε
  set C_const : ℝ := (1 + 3 * C_jump * Real.log 2 + (v : ℝ) * Real.log 2) / σ
  have hCconst_pos : 0 < C_const := by have := log_two_pos_as; positivity
  set M_sh_v : ℝ := ((v : ℝ) + 2) * Real.log 2
  have hMshv_pos : 0 < M_sh_v := by have := log_two_pos_as; positivity
  -- Threshold `L_Y_thr` on `Real.log (Y : ℝ)` (`Y = X / 2^v`)!
  set L_thr : ℝ := max
    (max (max (max 4 (M₀ ^ 2 + 1)) (max (6 * K_log / ε + 2) (12 * C_s / ε + 2)))
      (max (12 * C_t * (K : ℝ) / ε + 2) (((54 * α_t * (K : ℝ)) / η_half) ^ 2 + 2)))
    (max (max ((8 * C_const / η) ^ 2 / c + 4) ((2 * (K : ℝ) / c) * (c * M_sh_v + (K : ℝ) + 4) + 4))
      (max (((2 * (K : ℝ) / c) * (M_dev + η_half * 2 + (v : ℝ) + 8)) ^ 2 + 4)
        (((M_dev + 2 * c * M_sh_v + 8) / (c_p - c)) ^ 2 + 4)))
  set Y₀ : ℕ := max Y_tv (⌈Real.exp L_thr⌉₊ + 4)
  set X₀ : ℕ := 2 ^ v * Y₀ + 4
  refine ⟨X₀, by omega, fun {X} hX => ?_⟩
  dsimp only
  set Y : ℕ := X / 2 ^ v
  have hY_ge_Y0 : Y₀ ≤ Y := by
    dsimp only [Y]; rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos v)]
    have : Y₀ * 2 ^ v = 2 ^ v * Y₀ := Nat.mul_comm _ _; omega
  have hY_tv : Y_tv ≤ Y := le_trans (le_max_left _ _) hY_ge_Y0
  have hY2 : 2 ≤ Y := le_trans hYtv2 hY_tv
  set L_Y : ℝ := Real.log (Y : ℝ)
  set L_X : ℝ := Real.log (X : ℝ)
  have hLY_ge : L_thr ≤ L_Y := by
    have h1 : Real.exp L_thr ≤ (Y : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (by omega) (le_trans (le_max_right _ _) hY_ge_Y0)))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hLY_ge4 : 4 ≤ L_Y :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hLY_ge
  have hLY_pos : 0 < L_Y := by linarith only [hLY_ge4]
  have hrtLY_ge1 : 1 ≤ Real.sqrt L_Y := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ L_Y by linarith only [hLY_ge4]); rwa [Real.sqrt_one] at this
  have hrtLY_le_LY : Real.sqrt L_Y ≤ L_Y := by
    have h1 : Real.sqrt L_Y * 1 ≤ Real.sqrt L_Y * Real.sqrt L_Y := mul_le_mul_of_nonneg_left hrtLY_ge1 (Real.sqrt_nonneg L_Y)
    rwa [mul_one, Real.mul_self_sqrt (le_of_lt hLY_pos)] at h1
  have hLY_le_LX : L_Y ≤ L_X := Real.log_le_log (by exact_mod_cast (show 0 < Y by omega)) (Nat.cast_le.mpr (Nat.div_le_self X (2 ^ v)))
  have hLX_le_LY : L_X ≤ L_Y + M_sh_v := by
    have hX_lt : (X : ℝ) ≤ ((Y : ℝ) + 1) * (2 : ℝ) ^ v := by
      have hnat : X < (Y + 1) * 2 ^ v := by dsimp only [Y]; rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ X (Nat.two_pow_pos v)
      exact_mod_cast le_of_lt hnat
    have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
    have h1 : (X : ℝ) ≤ 2 * (Y : ℝ) * (2 : ℝ) ^ v := by nlinarith only [hX_lt, hY1, show (0 : ℝ) < (2 : ℝ) ^ v by positivity]
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hlog := Real.log_le_log hX_pos h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    dsimp only [L_X, L_Y, M_sh_v]; linarith only [hlog, log_two_pos_as]
  rcases htv hY_tv with ⟨hd1, hd_dmin, hKd_le_Y, htail_Y, hcLY_le_2Kd, htv_E⟩
  set d : ℕ := ⌊c / (K : ℝ) * L_Y⌋₊
  set D : ℕ := lam * d
  set m : ℕ := ⌊c_map * L_X⌋₊
  set m_p : ℕ := ⌊c_p * L_Y⌋₊
  set N_grid : ℕ := K * (2 * d)
  have hd_d0 : d₀ ≤ d := le_trans (le_max_left _ _) hd_dmin
  have hv_lt_d : v < d := by have : v + 4 ≤ d := le_trans (le_max_right _ _) hd_dmin; omega
  have hc_eq_lam : c_map = (lam : ℝ) * c := by dsimp only [c]; field_simp [ne_of_gt hlam_pos]
  have hKd_le_m : K * D ≤ m := by
    have h1 : ((K * D : ℕ) : ℝ) ≤ c_map * L_X := by
      have h2 : ((K * d : ℕ) : ℝ) ≤ c * L_Y := le_trans (Nat.cast_le.mpr hKd_le_Y) (Nat.floor_le (by positivity))
      have h3 : ((K * D : ℕ) : ℝ) = (lam : ℝ) * ((K * d : ℕ) : ℝ) := by dsimp only [D]; push_cast; ring
      rw [h3, hc_eq_lam, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_trans h2 (mul_le_mul_of_nonneg_left hLY_le_LX (le_of_lt hc0))) (le_of_lt hlam_pos)
    exact Nat.le_floor h1
  have hm1 : 1 ≤ m := le_trans (Nat.mul_pos hK1 (Nat.mul_pos hlam hd1)) hKd_le_m
  have hd_ge_half : (c / (2 * (K : ℝ))) * L_Y ≤ (d : ℝ) := by
    have h1 : c * L_Y ≤ 2 * (K : ℝ) * (d : ℝ) := by rw [Nat.cast_mul] at hcLY_le_2Kd; linarith only [hcLY_le_2Kd]
    rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < 2 * (K : ℝ) by positivity)]
    linarith only [h1, mul_comm (d : ℝ) (2 * (K : ℝ))]
  have htail_m : m - K * D ≤ D := by
    have h1 : c * L_Y - (K : ℝ) < ((K * d : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one (c / (K : ℝ) * L_Y)
      have hm := mul_lt_mul_of_pos_left hfl hK_pos
      have hrew : (K : ℝ) * (c / (K : ℝ) * L_Y) = c * L_Y := by field_simp [ne_of_gt hK_pos]
      push_cast; linarith only [hm, hrew, mul_add (K : ℝ) (d : ℝ) 1]
    have h2 : c * M_sh_v + (K : ℝ) + 4 ≤ (d : ℝ) := by
      have hL : (2 * (K : ℝ) / c) * (c * M_sh_v + (K : ℝ) + 4) + 4 ≤ L_Y :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans hLY_ge
      have h3 := mul_le_mul_of_nonneg_left (show (2 * (K : ℝ) / c) * (c * M_sh_v + (K : ℝ) + 4) ≤ L_Y by linarith only [hL])
        (show 0 ≤ c / (2 * (K : ℝ)) by positivity)
      have hrew : c / (2 * (K : ℝ)) * (2 * (K : ℝ) / c * (c * M_sh_v + (K : ℝ) + 4)) = c * M_sh_v + (K : ℝ) + 4 := by
        field_simp [ne_of_gt hc0, ne_of_gt hK_pos]
      linarith only [h3, hrew, hd_ge_half]
    have hfl_m : (m : ℝ) ≤ c_map * L_X := Nat.floor_le (by positivity)
    have hlt_R : (m : ℝ) < ((K * D + D : ℕ) : ℝ) := by
      have h3 : c * L_X < ((K * d : ℕ) : ℝ) + (d : ℝ) := by
        have h4 := mul_le_mul_of_nonneg_left hLX_le_LY (le_of_lt hc0)
        linarith only [h4, h1, h2, mul_add c L_Y M_sh_v]
      have h4 := mul_lt_mul_of_pos_left h3 hlam_pos
      have hrew : (lam : ℝ) * (((K * d : ℕ) : ℝ) + (d : ℝ)) = ((K * D + D : ℕ) : ℝ) := by dsimp only [D]; push_cast; ring
      rw [hc_eq_lam, mul_assoc] at hfl_m; linarith only [hfl_m, h4, hrew]
    have hnat : m < K * D + D := by exact_mod_cast hlt_R
    omega
  refine ⟨hd1, hd_d0, hm1, hv_lt_d, hKd_le_m, htail_m, htv_E, ?_⟩
  -- Build the 3 bad events on `oddIcc Y` (`B1` linearization, `B2` sup-dev, `B3` `d`-modulus on `[0, m_p]`)!
  set ε_cp : ℝ := 1 - c_p * Real.log (4 / 3 : ℝ)
  have hεcp_pos : 0 < ε_cp := by dsimp only [ε_cp]; have := (lt_div_iff₀ log_four_thirds_pos_as).mp hcp1; linarith
  set B1 : ℕ → Prop := fun M => ∃ j ≤ m_p,
    1 < |Real.log (syracuseIter j M : ℝ) - (Real.log (M : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j M).sum : ℝ) * Real.log 2)|
  set B2 : ℕ → Prop := fun M => ∃ j ≤ m_p,
    M₀ * Real.sqrt L_Y < |Real.log (syracuseIter j M : ℝ) - Real.log (M : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|
  set B3 : ℕ → Prop := fun M => ∃ i j : ℕ, i ≤ m_p ∧ j ≤ m_p ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c_p / (K : ℝ)) * L_Y⌋₊ ∧
    η_half ≤ |(2 * (i : ℝ) - ((syracuseVals i M).sum : ℝ)) / Real.sqrt (2 * L_Y) -
              (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ)) / Real.sqrt (2 * L_Y)|
  have hB1_lt : probOddIcc Y B1 < ε / 3 := by
    have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
    have hrpow_le1 : (Y : ℝ) ^ (-(ε_cp / 4)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY_ge1 (by linarith only [hεcp_pos])
    have hsub : probOddIcc Y B1 ≤ probOddIcc Y (fun M => ∃ j ≤ m_p,
        (Y : ℝ) ^ (-(ε_cp / 4)) < Real.log (syracuseIter j M : ℝ) -
          (Real.log (M : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j M).sum : ℝ) * Real.log 2)) := by
      apply probOddIcc_mono; intro M hM ⟨j, hjm, hgt⟩
      have hodd : Odd M := (Finset.mem_filter.mp hM).2
      have hnn : 0 ≤ Real.log (syracuseIter j M : ℝ) -
          (Real.log (M : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j M).sum : ℝ) * Real.log 2) := by
        linarith only [log_syracuseIter_ge_linear (k := j) hodd]
      rw [abs_of_nonneg hnn] at hgt
      exact ⟨j, hjm, lt_of_le_of_lt hrpow_le1 hgt⟩
    have hbd := hlog hY2 le_rfl
    have hbd' : probOddIcc Y (fun M => ∃ j ≤ m_p,
        (Y : ℝ) ^ (-(ε_cp / 4)) < Real.log (syracuseIter j M : ℝ) -
          (Real.log (M : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j M).sum : ℝ) * Real.log 2)) ≤
        K_log * L_Y ^ (-(1 : ℝ)) := by simpa only [Nat.cast_one] using hbd
    have hlt : K_log * L_Y ^ (-(1 : ℝ)) < ε / 3 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_div_iff₀ hLY_pos (by norm_num)]
      have h1 : 6 * K_log / ε + 2 ≤ L_Y :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hLY_ge
      have h2 := (div_lt_iff₀ hε).mp (show 6 * K_log / ε < L_Y by linarith only [h1])
      linarith only [h2, mul_comm L_Y ε, hKlog_pos]
    linarith only [hsub, hbd', hlt]
  have hB2_lt : probOddIcc Y B2 < ε / 3 := by
    have hM0_le : M₀ ≤ Real.sqrt L_Y := by
      have h1 : M₀ ^ 2 + 1 ≤ L_Y :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hLY_ge
      have := Real.sqrt_le_sqrt (show M₀ ^ 2 ≤ L_Y by linarith only [h1])
      rwa [Real.sqrt_sq (le_of_lt hM₀_pos)] at this
    have hs := hsup hY2 hM₀_pos
    have hmin_M0 : min (M₀ ^ 2) (M₀ * Real.sqrt L_Y) = M₀ ^ 2 :=
      min_eq_left (by nlinarith only [hM₀_pos, hM0_le])
    rw [hmin_M0] at hs
    have hB2_le : probOddIcc Y B2 ≤ probOddIcc Y (fun M => ∃ j ≤ m_p,
        M₀ * Real.sqrt L_Y ≤ |Real.log (syracuseIter j M : ℝ) - Real.log (M : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|) :=
      probOddIcc_mono Y (fun _ _ ⟨j, hj, hlt⟩ => ⟨j, hj, le_of_lt hlt⟩)
    have hs' : probOddIcc Y B2 ≤ C_s * Real.exp (-c₁ * M₀ ^ 2) + C_s * L_Y ^ (-(1 : ℝ)) := by
      have hs1 : probOddIcc Y (fun M => ∃ j ≤ m_p,
          M₀ * Real.sqrt L_Y ≤ |Real.log (syracuseIter j M : ℝ) - Real.log (M : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|) ≤
          C_s * (Real.exp (-c₁ * M₀ ^ 2) + L_Y ^ (-(1 : ℝ))) := by
        dsimp only [m_p, L_Y]; simpa only [Nat.cast_one] using hs
      linarith only [hB2_le, hs1, mul_add C_s (Real.exp (-c₁ * M₀ ^ 2)) (L_Y ^ (-(1 : ℝ)))]
    have hpoly : C_s * L_Y ^ (-(1 : ℝ)) < ε / 6 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_div_iff₀ hLY_pos (by norm_num)]
      have h1 : 12 * C_s / ε + 2 ≤ L_Y :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) |>.trans hLY_ge
      have h2 := (div_lt_iff₀ hε).mp (show 12 * C_s / ε < L_Y by linarith only [h1])
      linarith only [h2, mul_comm L_Y ε, hCs_pos]
    linarith only [hs', hsup_exp_lt, hpoly]
  have hB3_lt : probOddIcc Y B3 < ε / 3 := by
    have ht := htight hY2 hK_ge_min hηhalf_pos
    have hmin_eq : min (η_half ^ 2 * (K : ℝ) / (972 * c_p)) (η_half * Real.sqrt L_Y / 54) = α_t * (K : ℝ) := by
      have heq1 : η_half ^ 2 * (K : ℝ) / (972 * c_p) = α_t * (K : ℝ) := by dsimp only [α_t]; ring
      rw [heq1, min_eq_left_iff]
      have h1 : ((54 * α_t * (K : ℝ)) / η_half) ^ 2 + 2 ≤ L_Y :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hLY_ge
      have hrt := Real.sqrt_le_sqrt (show ((54 * α_t * (K : ℝ)) / η_half) ^ 2 ≤ L_Y by linarith only [h1])
      rw [Real.sqrt_sq (by positivity)] at hrt
      have h2 := (div_le_iff₀ hηhalf_pos).mp hrt
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 54)]
      linarith only [h2, mul_comm (Real.sqrt L_Y) η_half]
    have hexp_lt : 12 * (K : ℝ) * Real.exp (-(α_t * (K : ℝ))) < ε / 6 := by
      have h1 := exp_neg_le_two_div_sq_as (mul_pos hαt_pos hK_pos)
      have hK_gt : 288 / (α_t ^ 2 * ε) < (K : ℝ) := by
        have hle : ⌈288 / (α_t ^ 2 * ε)⌉₊ + 2 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
        have hc := Nat.le_ceil (288 / (α_t ^ 2 * ε))
        have hR : (⌈288 / (α_t ^ 2 * ε)⌉₊ : ℝ) + 2 ≤ (K : ℝ) := by exact_mod_cast hle
        linarith only [hc, hR]
      have h3 : 12 * (K : ℝ) * (2 / (α_t * (K : ℝ)) ^ 2) = 24 / (α_t ^ 2 * (K : ℝ)) := by
        field_simp [ne_of_gt hαt_pos, ne_of_gt hK_pos]; ring
      have h4 : 24 / (α_t ^ 2 * (K : ℝ)) < ε / 6 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        have hm := (div_lt_iff₀ (show 0 < α_t ^ 2 * ε by positivity)).mp hK_gt
        linarith only [hm, show ε * (α_t ^ 2 * (K : ℝ)) = (K : ℝ) * (α_t ^ 2 * ε) by ring, hε, hαt_pos]
      have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 12 * (K : ℝ) by positivity)
      linarith only [hm, h3, h4]
    have hpoly_lt : C_t * (K : ℝ) * L_Y ^ (-(1 : ℝ)) < ε / 6 := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_div_iff₀ hLY_pos (by norm_num)]
      have h1 : 12 * C_t * (K : ℝ) / ε + 2 ≤ L_Y :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)) |>.trans hLY_ge
      have h2 := (div_lt_iff₀ hε).mp (show 12 * C_t * (K : ℝ) / ε < L_Y by linarith only [h1])
      linarith only [h2, mul_comm L_Y ε, mul_pos hCt_pos hK_pos]
    rw [hmin_eq] at ht
    have ht' : probOddIcc Y B3 ≤ 12 * (K : ℝ) * Real.exp (-(α_t * (K : ℝ))) + C_t * (K : ℝ) * L_Y ^ (-(1 : ℝ)) := by
      dsimp only [B3, m_p, L_Y]; simpa only [Nat.cast_one] using ht
    linarith only [ht', hexp_lt, hpoly_lt]
  -- Deterministic bounds connecting `¬ (B1 ∨ B2 ∨ B3)` to the macro-grid property!
  have hNgrid_ge_cLY : c * L_Y ≤ (N_grid : ℝ) := by
    have : N_grid = 2 * (K * d) := by dsimp only [N_grid]; ring
    rw [this, Nat.cast_mul, Nat.cast_ofNat]; exact hcLY_le_2Kd
  have hCconst_lt : C_const < (η / 4) * Real.sqrt (N_grid : ℝ) := by
    have h1 : (8 * C_const / η) ^ 2 / c + 4 ≤ L_Y :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) |>.trans hLY_ge
    have h2 : (8 * C_const / η) ^ 2 < c * L_Y := by
      have := (div_lt_iff₀ hc0).mp (show (8 * C_const / η) ^ 2 / c < L_Y by linarith only [h1])
      linarith only [this, mul_comm L_Y c]
    have hrt := Real.sqrt_lt_sqrt (by positivity) (lt_of_lt_of_le h2 hNgrid_ge_cLY)
    rw [Real.sqrt_sq (by positivity)] at hrt
    have h3 := (div_lt_iff₀ hη).mp hrt
    linarith only [h3, show Real.sqrt (N_grid : ℝ) * η = η * Real.sqrt (N_grid : ℝ) by ring, hCconst_pos]
  have hηw_rt : (1 + C_jump * Real.log 2 / σ) * η_w * Real.sqrt (2 * L_Y) ≤ (η / 2) * Real.sqrt (N_grid : ℝ) := by
    have hne : 1 + C_jump * Real.log 2 / σ ≠ 0 := ne_of_gt (by have := log_two_pos_as; positivity)
    have hprod : (1 + C_jump * Real.log 2 / σ) * η_w * Real.sqrt (2 * L_Y) = (η / 2) * Real.sqrt (c * L_Y) := by
      dsimp only [η_w]
      rw [mul_div_cancel₀ _ hne, mul_assoc, ← Real.sqrt_mul (by positivity), show (c / 2) * (2 * L_Y) = c * L_Y by ring]
    rw [hprod]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNgrid_ge_cLY) (by positivity)
  have hslack_d : M_dev * Real.sqrt L_Y + η_half * Real.sqrt (2 * L_Y) + (v : ℝ) + 4 ≤ (d : ℝ) := by
    have h1 : ((2 * (K : ℝ) / c) * (M_dev + η_half * 2 + (v : ℝ) + 8)) ^ 2 + 4 ≤ L_Y :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hLY_ge
    have hrt := Real.sqrt_le_sqrt (show ((2 * (K : ℝ) / c) * (M_dev + η_half * 2 + (v : ℝ) + 8)) ^ 2 ≤ L_Y by linarith only [h1])
    rw [Real.sqrt_sq (by positivity)] at hrt
    have hmul := mul_le_mul_of_nonneg_left hrt (show 0 ≤ c / (2 * (K : ℝ)) by positivity)
    have hrew : c / (2 * (K : ℝ)) * (2 * (K : ℝ) / c * (M_dev + η_half * 2 + (v : ℝ) + 8)) = M_dev + η_half * 2 + (v : ℝ) + 8 := by
      field_simp [ne_of_gt hc0, ne_of_gt hK_pos]
    have hmul2 := mul_le_mul_of_nonneg_right (show M_dev + η_half * 2 + (v : ℝ) + 8 ≤ c / (2 * (K : ℝ)) * Real.sqrt L_Y by linarith only [hmul, hrew]) (Real.sqrt_nonneg L_Y)
    have hsqLY : c / (2 * (K : ℝ)) * Real.sqrt L_Y * Real.sqrt L_Y = c / (2 * (K : ℝ)) * L_Y := by
      rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hLY_pos)]
    have hrt2_le2 : Real.sqrt (2 * L_Y) ≤ 2 * Real.sqrt L_Y := by
      rw [Real.sqrt_mul (by norm_num)]
      have hrt2 : Real.sqrt 2 ≤ 2 := by
        have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num); rwa [Real.sqrt_sq (by norm_num)] at this
      exact mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg L_Y)
    have hterm1 : η_half * Real.sqrt (2 * L_Y) ≤ η_half * 2 * Real.sqrt L_Y := by
      have := mul_le_mul_of_nonneg_left hrt2_le2 (le_of_lt hηhalf_pos); linarith only [this]
    have hterm2 : (v : ℝ) + 4 ≤ ((v : ℝ) + 8) * Real.sqrt L_Y := by nlinarith only [hrtLY_ge1, Nat.cast_nonneg (α := ℝ) v]
    linarith only [hmul2, hsqLY, hd_ge_half, hterm1, hterm2,
      show (M_dev + η_half * 2 + (v : ℝ) + 8) * Real.sqrt L_Y = M_dev * Real.sqrt L_Y + η_half * 2 * Real.sqrt L_Y + ((v : ℝ) + 8) * Real.sqrt L_Y by ring]
  have hmp_ge_m : (m : ℝ) + M_dev * Real.sqrt L_Y + 2 ≤ (lam : ℝ) * (m_p : ℝ) := by
    have h1 : ((M_dev + 2 * c * M_sh_v + 8) / (c_p - c)) ^ 2 + 4 ≤ L_Y :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |>.trans hLY_ge
    have hrt := Real.sqrt_le_sqrt (show ((M_dev + 2 * c * M_sh_v + 8) / (c_p - c)) ^ 2 ≤ L_Y by linarith only [h1])
    rw [Real.sqrt_sq (by positivity)] at hrt
    have h2 := (div_le_iff₀ hgap_c).mp hrt
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg L_Y)
    have hsqLY : Real.sqrt L_Y * (c_p - c) * Real.sqrt L_Y = (c_p - c) * L_Y := by
      calc Real.sqrt L_Y * (c_p - c) * Real.sqrt L_Y = (c_p - c) * (Real.sqrt L_Y * Real.sqrt L_Y) := by ring
        _ = (c_p - c) * L_Y := by rw [Real.mul_self_sqrt (le_of_lt hLY_pos)]
    have hgap_bd : M_dev * Real.sqrt L_Y + c * M_sh_v + 4 ≤ (c_p - c) * L_Y := by
      have hpos1 : c * M_sh_v + 4 ≤ (2 * c * M_sh_v + 8) * Real.sqrt L_Y := by
        have hcm : 0 < c * M_sh_v := mul_pos hc0 hMshv_pos
        nlinarith only [hrtLY_ge1, hcm]
      linarith only [hmul, hsqLY, hpos1,
        show (M_dev + 2 * c * M_sh_v + 8) * Real.sqrt L_Y = M_dev * Real.sqrt L_Y + (2 * c * M_sh_v + 8) * Real.sqrt L_Y by ring]
    have hfl_mp : c_p * L_Y - 1 < (m_p : ℝ) := by have := Nat.lt_floor_add_one (c_p * L_Y); dsimp only [m_p]; linarith only [this]
    have hfl_m : (m : ℝ) ≤ (lam : ℝ) * (c * L_X) := by rw [← mul_assoc, ← hc_eq_lam]; exact Nat.floor_le (by positivity)
    have h1_le_lam : (1 : ℝ) ≤ (lam : ℝ) := Nat.one_le_cast.mpr hlam
    have hstep1 : c * L_X + M_dev * Real.sqrt L_Y + 2 ≤ c_p * L_Y - 1 := by
      have hLX := mul_le_mul_of_nonneg_left hLX_le_LY (le_of_lt hc0)
      linarith only [hLX, hgap_bd, mul_add c L_Y M_sh_v, sub_mul c_p c L_Y]
    have hstep2 := mul_le_mul_of_nonneg_left (show c * L_X + M_dev * Real.sqrt L_Y + 2 ≤ (m_p : ℝ) by linarith only [hstep1, hfl_mp]) (le_of_lt hlam_pos)
    have hstep3 : M_dev * Real.sqrt L_Y + 2 ≤ (lam : ℝ) * (M_dev * Real.sqrt L_Y + 2) := by
      have hnn : 0 ≤ M_dev * Real.sqrt L_Y + 2 := by positivity
      nlinarith only [h1_le_lam, hnn]
    linarith only [hfl_m, hstep2, hstep3, mul_add (lam : ℝ) (c * L_X) (M_dev * Real.sqrt L_Y + 2)]
  have hmp1 : 1 ≤ m_p := by
    have : (1 : ℝ) ≤ (lam : ℝ) * (m_p : ℝ) := by linarith only [hmp_ge_m, Nat.cast_nonneg (α := ℝ) m, show (0 : ℝ) ≤ M_dev * Real.sqrt L_Y by positivity]
    by_contra h0; have hm0 : m_p = 0 := by omega
    rw [hm0, Nat.cast_zero, mul_zero] at this; linarith
  have hKd_le_mp : K * d ≤ m_p := le_trans hKd_le_Y (Nat.floor_mono (mul_le_mul_of_nonneg_right (le_of_lt (by linarith only [hgap_c])) (le_of_lt hLY_pos)))
  have hd_le_hK : d ≤ ⌊(c_p / (K : ℝ)) * L_Y⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_of_lt (by linarith only [hgap_c])) (le_of_lt hK_pos)) (le_of_lt hLY_pos))
  -- Show `¬ Good_macro ⊆ (B1 ∨ B2) ∨ B3`!
  have hsub : probOddIcc Y (fun M =>
        ¬ (∀ i, v ≤ i → i ≤ m → ∀ r ≤ K, Int.natAbs ((i : ℤ) - ((r * D : ℕ) : ℤ)) ≤ D →
            |F (2 ^ v * M) i / σ - (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) M).sum : ℝ))| <
              (3 * η / 4) * Real.sqrt (N_grid : ℝ))) ≤
      probOddIcc Y (fun M => (B1 M ∨ B2 M) ∨ B3 M) := by
    apply probOddIcc_mono; intro M hM hnot
    have hodd : Odd M := (Finset.mem_filter.mp hM).2
    by_cases h1 : B1 M
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : B2 M
      · exact Or.inl (Or.inr h2)
      · by_cases h3 : B3 M
        · exact Or.inr h3
        · exfalso; apply hnot
          dsimp only [B1, B2, B3] at h1 h2 h3; push Not at h1 h2 h3
          -- First derive `|2 j - S_j| ≤ M_dev √L_Y` for all `j ≤ m_p`!
          have hdev_mp : ∀ j ≤ m_p, |2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ)| ≤ M_dev * Real.sqrt L_Y := by
            intro j hjm
            have hΔ := h1 j hjm; have hdev := h2 j hjm
            have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
              rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
            have hident : (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ)) * Real.log 2 =
                (Real.log (syracuseIter j M : ℝ) - Real.log (M : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) -
                (Real.log (syracuseIter j M : ℝ) - (Real.log (M : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j M).sum : ℝ) * Real.log 2)) := by
              rw [hlog43]; ring
            have hmul_le : |2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ)| * Real.log 2 ≤ M₀ * Real.sqrt L_Y + 1 := by
              rw [← abs_of_pos log_two_pos_as, ← abs_mul, hident]
              have htri := abs_sub
                (Real.log (syracuseIter j M : ℝ) - Real.log (M : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ))
                (Real.log (syracuseIter j M : ℝ) - (Real.log (M : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j M).sum : ℝ) * Real.log 2))
              linarith only [htri, hdev, hΔ]
            have hdiv := (le_div_iff₀ log_two_pos_as).mpr hmul_le
            have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
              have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
              rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h; linarith only [h]
            have h1_le : 1 / Real.log 2 ≤ 2 * Real.sqrt L_Y := by
              have hinv : 1 / Real.log 2 ≤ 2 := by rw [div_le_iff₀ log_two_pos_as]; linarith only [hlog2_ge]
              linarith only [hinv, hrtLY_ge1]
            linarith only [hdiv, h1_le,
              show (M₀ * Real.sqrt L_Y + 1) / Real.log 2 = (M₀ / Real.log 2) * Real.sqrt L_Y + 1 / Real.log 2 by ring,
              show M_dev * Real.sqrt L_Y = (M₀ / Real.log 2) * Real.sqrt L_Y + 2 * Real.sqrt L_Y by dsimp only [M_dev]; ring]
          have hosc_d : ∀ a b, a ≤ m_p → b ≤ m_p → Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ d →
              |(2 * (a : ℝ) - ((syracuseVals a M).sum : ℝ)) - (2 * (b : ℝ) - ((syracuseVals b M).sum : ℝ))| <
                η_half * Real.sqrt (2 * L_Y) := by
            intro a b ha hb hdist
            have ho := h3 a b ha hb (le_trans hdist hd_le_hK)
            rw [← sub_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * L_Y)),
              div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * L_Y))] at ho
            exact ho
          -- Now verify the macro-grid bound at arbitrary `i ∈ [v, m]` and `r ≤ K` with `|i - r * D| ≤ D`!
          intro i hiv him r hrK hdist_i
          have hτ_mp : i - v ≤ τ M m_p := by
            have hdev := hdev_mp m_p le_rfl
            rw [← hτ_dev M m_p] at hdev
            have hlow := (abs_le.mp hdev).1
            have hR : ((i - v : ℕ) : ℝ) ≤ (τ M m_p : ℝ) := by
              have hi_le : ((i - v : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
              linarith only [hi_le, hlow, hmp_ge_m]
            exact_mod_cast hR
          obtain ⟨j, hj_lt, hj_lo, hj_hi⟩ := exists_landmark_bracket_as (τ M) (hτ0 M) (hτ_mono M) hmp1 hτ_mp
          have hj_le_mp : j ≤ m_p := le_of_lt hj_lt
          -- Bound `v_j` using 1-step `d`-modulus!
          have hvj_bd : (syracuseVal (syracuseIter j M) : ℝ) < 2 + η_half * Real.sqrt (2 * L_Y) := by
            have hstep_dist : Int.natAbs ((((j + 1 : ℕ) : ℤ) - (j : ℤ))) ≤ d := by
              have : ((j + 1 : ℕ) : ℤ) - (j : ℤ) = 1 := by push_cast; ring
              rw [this]; exact hd1
            have ho := hosc_d (j + 1) j hj_lt hj_le_mp hstep_dist
            have hS_eq : ((syracuseVals (j + 1) M).sum : ℝ) = ((syracuseVals j M).sum : ℝ) + (syracuseVal (syracuseIter j M) : ℝ) := by
              exact_mod_cast syracuseVals_sum_succ j M
            have hdiff : (2 * ((j + 1 : ℕ) : ℝ) - ((syracuseVals (j + 1) M).sum : ℝ)) -
                (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ)) = 2 - (syracuseVal (syracuseIter j M) : ℝ) := by
              rw [hS_eq]; push_cast; ring
            rw [hdiff] at ho; linarith only [(abs_lt.mp ho).1]
          -- Bound `|j - r * d| ≤ 2 * d`!
          have hdist_j : Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ 2 * d := by
            have hdev_j := hdev_mp j hj_le_mp
            rw [← hτ_dev M j] at hdev_j
            have hstep_j : ((τ M (j + 1) - τ M j : ℕ) : ℝ) ≤ (syracuseVal (syracuseIter j M) : ℝ) + 1 := by
              exact_mod_cast hτ_step M j
            have hi_sub_τ : |(i : ℝ) - (v : ℝ) - (τ M j : ℝ)| ≤ (syracuseVal (syracuseIter j M) : ℝ) + 1 := by
              have h1 : (τ M j : ℝ) ≤ (i : ℝ) - (v : ℝ) := by
                have hnat : τ M j ≤ i - v := hj_lo
                have hR : (τ M j : ℝ) ≤ ((i - v : ℕ) : ℝ) := Nat.cast_le.mpr hnat
                rwa [Nat.cast_sub hiv] at hR
              have h2 : (i : ℝ) - (v : ℝ) ≤ (τ M (j + 1) : ℝ) := by
                have hR : ((i - v : ℕ) : ℝ) ≤ (τ M (j + 1) : ℝ) := Nat.cast_le.mpr hj_hi
                rwa [Nat.cast_sub hiv] at hR
              rw [Nat.cast_sub (hτ_mono M j)] at hstep_j
              exact abs_le.mpr ⟨by linarith only [h1, Nat.cast_nonneg (α := ℝ) (syracuseVal (syracuseIter j M))],
                by linarith only [h2, hstep_j]⟩
            have hdist_iR : |(i : ℝ) - (lam : ℝ) * ((r * d : ℕ) : ℝ)| ≤ (lam : ℝ) * (d : ℝ) := by
              have h1 : (Int.natAbs ((i : ℤ) - ((r * D : ℕ) : ℤ)) : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hdist_i
              have h2 : |(i : ℝ) - ((r * D : ℕ) : ℝ)| = (Int.natAbs ((i : ℤ) - ((r * D : ℕ) : ℤ)) : ℝ) := by
                symm
                rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
              have h3 : ((r * D : ℕ) : ℝ) = (lam : ℝ) * ((r * d : ℕ) : ℝ) := by dsimp only [D]; push_cast; ring
              have h4 : (D : ℝ) = (lam : ℝ) * (d : ℝ) := by dsimp only [D]; push_cast; rfl
              rw [h4] at h1; rw [h3] at h2; linarith only [h1, h2]
            have hlam_diff : |(lam : ℝ) * ((j : ℝ) - ((r * d : ℕ) : ℝ))| ≤ (lam : ℝ) * (2 * (d : ℝ)) := by
              have hrew : (lam : ℝ) * ((j : ℝ) - ((r * d : ℕ) : ℝ)) =
                  -((τ M j : ℝ) - (lam : ℝ) * (j : ℝ)) - ((i : ℝ) - (v : ℝ) - (τ M j : ℝ)) - (v : ℝ) +
                    ((i : ℝ) - (lam : ℝ) * ((r * d : ℕ) : ℝ)) := by ring
              rw [hrew]
              have ht1 := abs_add_le (-((τ M j : ℝ) - (lam : ℝ) * (j : ℝ)) - ((i : ℝ) - (v : ℝ) - (τ M j : ℝ)) - (v : ℝ))
                ((i : ℝ) - (lam : ℝ) * ((r * d : ℕ) : ℝ))
              have ht2 := abs_sub (-((τ M j : ℝ) - (lam : ℝ) * (j : ℝ)) - ((i : ℝ) - (v : ℝ) - (τ M j : ℝ))) (v : ℝ)
              have ht3 := abs_sub (-((τ M j : ℝ) - (lam : ℝ) * (j : ℝ))) ((i : ℝ) - (v : ℝ) - (τ M j : ℝ))
              have habs_v : |(v : ℝ)| = (v : ℝ) := abs_of_nonneg (Nat.cast_nonneg v)
              rw [habs_v] at ht2
              rw [abs_neg] at ht3
              have h1_le_lam : (1 : ℝ) ≤ (lam : ℝ) := Nat.one_le_cast.mpr hlam
              have hd_le_lamd : (d : ℝ) ≤ (lam : ℝ) * (d : ℝ) := by nlinarith only [h1_le_lam, Nat.cast_nonneg (α := ℝ) d]
              linarith only [ht1, ht2, ht3, hdev_j, hi_sub_τ, hvj_bd, hdist_iR, hslack_d, hd_le_lamd]
            rw [abs_mul, abs_of_pos hlam_pos] at hlam_diff
            have hle_2d : |(j : ℝ) - ((r * d : ℕ) : ℝ)| ≤ 2 * (d : ℝ) := le_of_mul_le_mul_left hlam_diff hlam_pos
            have hZ : (Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) : ℝ) = |(j : ℝ) - ((r * d : ℕ) : ℝ)| := by
              rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
            have h2d_cast : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; rfl
            have hR : (Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by
              linarith only [hZ, hle_2d, h2d_cast]
            exact_mod_cast hR
          -- Midpoint `q := (j + r * d) / 2` gives `|Z(j) - Z(r * d)| < η_w √(2 L_Y)`!
          set q : ℕ := (j + r * d) / 2
          have hrd_le_mp : r * d ≤ m_p := le_trans (Nat.mul_le_mul_right d hrK) hKd_le_mp
          have hq_le_mp : q ≤ m_p := by dsimp only [q]; omega
          have hdist_jq : Int.natAbs ((j : ℤ) - (q : ℤ)) ≤ d := by
            have : Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ 2 * d := hdist_j
            dsimp only [q]; omega
          have hdist_qr : Int.natAbs ((q : ℤ) - ((r * d : ℕ) : ℤ)) ≤ d := by
            have : Int.natAbs ((j : ℤ) - ((r * d : ℕ) : ℤ)) ≤ 2 * d := hdist_j
            dsimp only [q]; omega
          have hosc1 := hosc_d j q hj_le_mp hq_le_mp hdist_jq
          have hosc2 := hosc_d q (r * d) hq_le_mp hrd_le_mp hdist_qr
          have hosc_jr : |(2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ)) -
              (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) M).sum : ℝ))| < η_w * Real.sqrt (2 * L_Y) := by
            have htri := abs_sub_le (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ))
              (2 * (q : ℝ) - ((syracuseVals q M).sum : ℝ)) (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) M).sum : ℝ))
            dsimp only [η_half] at hosc1 hosc2; linarith only [htri, hosc1, hosc2]
          -- Combine with `hF_btwn`!
          have hbt := hF_btwn v M hodd i hiv j hj_lo hj_hi
          have hΔ := h1 j hj_le_mp
          have hF_div : |F (2 ^ v * M) i / σ - (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ))| ≤
              C_const + (C_jump * Real.log 2 / σ) * η_w * Real.sqrt (2 * L_Y) := by
            have hrew : F (2 ^ v * M) i / σ - (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ)) =
                (F (2 ^ v * M) i - σ * (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ))) / σ := by
              field_simp [ne_of_gt hσ]
            rw [hrew, abs_div, abs_of_pos hσ]
            have hnum_le : |F (2 ^ v * M) i - σ * (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ))| ≤
                (1 + 3 * C_jump * Real.log 2 + (v : ℝ) * Real.log 2) + C_jump * Real.log 2 * η_w * Real.sqrt (2 * L_Y) := by
              have hmul_v : C_jump * ((syracuseVal (syracuseIter j M) : ℝ) + 1) * Real.log 2 ≤
                  3 * C_jump * Real.log 2 + C_jump * Real.log 2 * η_w * Real.sqrt (2 * L_Y) := by
                have h1' : (syracuseVal (syracuseIter j M) : ℝ) + 1 ≤ 3 + η_w * Real.sqrt (2 * L_Y) := by
                  dsimp only [η_half] at hvj_bd
                  linarith only [hvj_bd, show 0 ≤ η_w * Real.sqrt (2 * L_Y) by positivity]
                have h2' := mul_le_mul_of_nonneg_left h1' (show 0 ≤ C_jump * Real.log 2 by have := log_two_pos_as; positivity)
                linarith only [h2',
                  show C_jump * ((syracuseVal (syracuseIter j M) : ℝ) + 1) * Real.log 2 =
                    C_jump * Real.log 2 * ((syracuseVal (syracuseIter j M) : ℝ) + 1) by ring,
                  show C_jump * Real.log 2 * (3 + η_w * Real.sqrt (2 * L_Y)) =
                    3 * C_jump * Real.log 2 + C_jump * Real.log 2 * η_w * Real.sqrt (2 * L_Y) by ring]
              linarith only [hbt, hΔ, hmul_v]
            have hdiv := div_le_div_of_nonneg_right hnum_le (le_of_lt hσ)
            rw [add_div] at hdiv
            dsimp only [C_const]
            linarith only [hdiv, show C_jump * Real.log 2 * η_w * Real.sqrt (2 * L_Y) / σ =
              C_jump * Real.log 2 / σ * η_w * Real.sqrt (2 * L_Y) by ring]
          have htri := abs_sub_le (F (2 ^ v * M) i / σ) (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ))
            (2 * ((r * d : ℕ) : ℝ) - ((syracuseVals (r * d) M).sum : ℝ))
          linarith only [htri, hF_div, hosc_jr, hCconst_lt, hηw_rt,
            show (1 + C_jump * Real.log 2 / σ) * η_w * Real.sqrt (2 * L_Y) =
              η_w * Real.sqrt (2 * L_Y) + C_jump * Real.log 2 / σ * η_w * Real.sqrt (2 * L_Y) by ring]
  have hu1 := probOddIcc_union_le_as Y (fun M => B1 M ∨ B2 M) B3
  have hu2 := probOddIcc_union_le_as Y B1 B2
  linarith only [hsub, hu1, hu2, hB1_lt, hB2_lt, hB3_lt]

private theorem compressed_all_three_arcsine_laws_as {c_T : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ)) :
    (∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n => compOccTime ⌊c_T * Real.log (X : ℝ)⌋₊ n ≤ u))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u)))) ∧
    (∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n => compArgmaxTime ⌊c_T * Real.log (X : ℝ)⌋₊ n ≤ u))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u)))) ∧
    (∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n => compLastZeroTime ⌊c_T * Real.log (X : ℝ)⌋₊ n ≤ u))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u)))) := by
  set F_c : ℕ → ℕ → ℝ := fun n r =>
    Real.log (compIter r n : ℝ) - Real.log (n : ℝ) + (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2)
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hF0 : ∀ n, F_c n 0 = 0 := fun n => by dsimp only [F_c]; simp [compIter_zero]
  have hF_le0 : ∀ v M, 1 ≤ M → ∀ i ≤ v, F_c (2 ^ v * M) i ≤ 0 := by
    intro v M hM1 i hiv
    dsimp only [F_c]; rw [compIter_two_pow_mul_le_as M hiv]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    push_cast
    rw [Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_mul (by positivity) (ne_of_gt hM_pos),
      Real.log_pow, Real.log_pow, Nat.cast_sub hiv]
    have hdiff : ((v : ℝ) - (i : ℝ)) * Real.log 2 + Real.log (M : ℝ) - ((v : ℝ) * Real.log 2 + Real.log (M : ℝ)) +
        (i : ℝ) * (Real.log (4 / 3 : ℝ) / 2) = -(i : ℝ) * (Real.log 3 / 2) := by rw [hlog43]; ring
    rw [hdiff]; have := log_three_pos_as; nlinarith only [this, Nat.cast_nonneg (α := ℝ) i]
  have hmacro := syr_macro_shell_good_event_as F_c (fun M j => (syracuseVals j M).sum) 2 (by norm_num)
    (σ := Real.log 3 / 2) (c_map := c_T) (C_jump := 2) (div_pos log_three_pos_as (by norm_num)) hc0
    (by rw [Nat.cast_ofNat, div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)]; linarith only [hc1, show 1 / Real.log (4 / 3 : ℝ) * 2 = 2 / Real.log (4 / 3 : ℝ) by ring])
    (by norm_num)
    (fun M => by simp [syracuseVals])
    (fun M j => by rw [syracuseVals_sum_succ]; exact Nat.le_add_right _ _)
    (fun M j => by rw [syracuseVals_sum_succ, Nat.add_sub_cancel_left]; omega)
    (fun M j => by push_cast; rw [abs_sub_comm])
    (fun v M hodd i hiv j hlo hhi => by
      dsimp only [F_c]
      have hM1 : 1 ≤ M := by rcases hodd with ⟨k, rfl⟩; omega
      have hcomp_sh : compIter i (2 ^ v * M) = compIter (i - v) M := by
        calc compIter i (2 ^ v * M) = compIter ((i - v) + v) (2 ^ v * M) := by congr 1; omega
          _ = compIter (i - v) (compIter v (2 ^ v * M)) := compIter_add (i - v) v (2 ^ v * M)
          _ = compIter (i - v) M := by rw [compIter_two_pow_mul_le_as M le_rfl, Nat.sub_self, pow_zero, one_mul]
      rw [hcomp_sh]
      have hlog_sh : Real.log ((2 ^ v * M : ℕ) : ℝ) = (v : ℝ) * Real.log 2 + Real.log (M : ℝ) := by
        push_cast; rw [Real.log_mul (by positivity) (ne_of_gt (Nat.cast_pos.mpr hM1)), Real.log_pow]
      rw [hlog_sh]
      have hi_eq : (i : ℝ) = ((i - v : ℕ) : ℝ) + (v : ℝ) := by exact_mod_cast (show i = (i - v) + v by omega)
      have hrew : (Real.log (compIter (i - v) M : ℝ) - ((v : ℝ) * Real.log 2 + Real.log (M : ℝ)) + (i : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) -
          (Real.log 3 / 2) * (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ)) =
          ((Real.log (compIter (i - v) M : ℝ) - Real.log (M : ℝ) + ((i - v : ℕ) : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) -
            (Real.log 3 / 2) * (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ))) +
          ((v : ℝ) * (Real.log (4 / 3 : ℝ) / 2 - Real.log 2)) := by rw [hi_eq]; ring
      rw [hrew]
      have htri := abs_add_le
        ((Real.log (compIter (i - v) M : ℝ) - Real.log (M : ℝ) + ((i - v : ℕ) : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) -
          (Real.log 3 / 2) * (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ)))
        ((v : ℝ) * (Real.log (4 / 3 : ℝ) / 2 - Real.log 2))
      have hv_bd : |(v : ℝ) * (Real.log (4 / 3 : ℝ) / 2 - Real.log 2)| ≤ (v : ℝ) * Real.log 2 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg v)]
        have h1 : |Real.log (4 / 3 : ℝ) / 2 - Real.log 2| ≤ Real.log 2 := by
          rw [abs_le]; constructor
          · linarith only [log_four_thirds_pos_as]
          · rw [hlog43]; linarith only [log_three_pos_as, log_two_pos_as]
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg v)
      have hbt := comp_between_landmarks_raw_as hodd hlo hhi
      have h2_le : 2 * (syracuseVal (syracuseIter j M) : ℝ) * Real.log 2 ≤
          2 * ((syracuseVal (syracuseIter j M) : ℝ) + 1) * Real.log 2 := by
        linarith only [log_two_pos_as]
      linarith only [htri, hbt, hv_bd, h2_le])
  exact arcsine_all_three_of_macro_bridge_as F_c 2 (by norm_num) (div_pos log_three_pos_as (by norm_num)) hc0 hF0 hF_le0 hmacro

private theorem standard_all_three_arcsine_laws_as {c_C : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ)) :
    (∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n => collatzOccTime ⌊c_C * Real.log (X : ℝ)⌋₊ n ≤ u))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u)))) ∧
    (∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n => collatzArgmaxTime ⌊c_C * Real.log (X : ℝ)⌋₊ n ≤ u))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u)))) ∧
    (∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      Filter.Tendsto (fun X : ℕ => probIcc X (fun n => collatzLastZeroTime ⌊c_C * Real.log (X : ℝ)⌋₊ n ≤ u))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u)))) := by
  set F_s : ℕ → ℕ → ℝ := fun n r =>
    Real.log (collatzIter r n : ℝ) - Real.log (n : ℝ) + (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3)
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hF0 : ∀ n, F_s n 0 = 0 := fun n => by dsimp only [F_s]; simp [collatzIter_zero]
  have hF_le0 : ∀ v M, 1 ≤ M → ∀ i ≤ v, F_s (2 ^ v * M) i ≤ 0 := by
    intro v M hM1 i hiv
    dsimp only [F_s]; rw [collatzIter_two_pow_mul_le_as M hiv]
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    push_cast
    rw [Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_mul (by positivity) (ne_of_gt hM_pos),
      Real.log_pow, Real.log_pow, Nat.cast_sub hiv]
    have hdiff : ((v : ℝ) - (i : ℝ)) * Real.log 2 + Real.log (M : ℝ) - ((v : ℝ) * Real.log 2 + Real.log (M : ℝ)) +
        (i : ℝ) * (Real.log (4 / 3 : ℝ) / 3) = -(i : ℝ) * ((Real.log 2 + Real.log 3) / 3) := by rw [hlog43]; ring
    rw [hdiff]; have := log_two_pos_as; have := log_three_pos_as; nlinarith only [log_two_pos_as, log_three_pos_as, Nat.cast_nonneg (α := ℝ) i]
  have hmacro := syr_macro_shell_good_event_as F_s (fun M j => j + (syracuseVals j M).sum) 3 (by norm_num)
    (σ := Real.log 6 / 3) (c_map := c_C) (C_jump := 3) (div_pos log_six_pos_as (by norm_num)) hc0
    (by rw [Nat.cast_ofNat, div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]; linarith only [hc1, show 1 / Real.log (4 / 3 : ℝ) * 3 = 3 / Real.log (4 / 3 : ℝ) by ring])
    (by norm_num)
    (fun M => by simp [syracuseVals])
    (fun M j => by rw [syracuseVals_sum_succ]; omega)
    (fun M j => by rw [syracuseVals_sum_succ]; omega)
    (fun M j => by
      rw [Nat.cast_add, Nat.cast_ofNat,
        show (j : ℝ) + ((syracuseVals j M).sum : ℝ) - 3 * (j : ℝ) = -(2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ)) by ring,
        abs_neg])
    (fun v M hodd i hiv j hlo hhi => by
      dsimp only [F_s]
      have hM1 : 1 ≤ M := by rcases hodd with ⟨k, rfl⟩; omega
      have hcol_sh : collatzIter i (2 ^ v * M) = collatzIter (i - v) M := by
        calc collatzIter i (2 ^ v * M) = collatzIter ((i - v) + v) (2 ^ v * M) := by congr 1; omega
          _ = collatzIter (i - v) (collatzIter v (2 ^ v * M)) := collatzIter_add (i - v) v (2 ^ v * M)
          _ = collatzIter (i - v) M := by rw [collatzIter_two_pow_mul_le_as M le_rfl, Nat.sub_self, pow_zero, one_mul]
      rw [hcol_sh]
      have hlog_sh : Real.log ((2 ^ v * M : ℕ) : ℝ) = (v : ℝ) * Real.log 2 + Real.log (M : ℝ) := by
        push_cast; rw [Real.log_mul (by positivity) (ne_of_gt (Nat.cast_pos.mpr hM1)), Real.log_pow]
      rw [hlog_sh]
      have hi_eq : (i : ℝ) = ((i - v : ℕ) : ℝ) + (v : ℝ) := by exact_mod_cast (show i = (i - v) + v by omega)
      have hrew : (Real.log (collatzIter (i - v) M : ℝ) - ((v : ℝ) * Real.log 2 + Real.log (M : ℝ)) + (i : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) -
          (Real.log 6 / 3) * (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ)) =
          ((Real.log (collatzIter (i - v) M : ℝ) - Real.log (M : ℝ) + ((i - v : ℕ) : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) -
            (Real.log 6 / 3) * (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ))) +
          ((v : ℝ) * (Real.log (4 / 3 : ℝ) / 3 - Real.log 2)) := by rw [hi_eq]; ring
      rw [hrew]
      have htri := abs_add_le
        ((Real.log (collatzIter (i - v) M : ℝ) - Real.log (M : ℝ) + ((i - v : ℕ) : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) -
          (Real.log 6 / 3) * (2 * (j : ℝ) - ((syracuseVals j M).sum : ℝ)))
        ((v : ℝ) * (Real.log (4 / 3 : ℝ) / 3 - Real.log 2))
      have hv_bd : |(v : ℝ) * (Real.log (4 / 3 : ℝ) / 3 - Real.log 2)| ≤ (v : ℝ) * Real.log 2 := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg v)]
        have h1 : |Real.log (4 / 3 : ℝ) / 3 - Real.log 2| ≤ Real.log 2 := by
          rw [abs_le]; constructor
          · linarith only [log_four_thirds_pos_as]
          · rw [hlog43]; linarith only [log_three_pos_as, log_two_pos_as]
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg v)
      have hbt := collatz_between_landmarks_raw_as hodd hlo hhi
      linarith only [htri, hbt, hv_bd])
  exact arcsine_all_three_of_macro_bridge_as F_s 3 (by norm_num) (div_pos log_six_pos_as (by norm_num)) hc0 hF0 hF_le0 hmacro

/-- **Unconditional Compressed Collatz First Lévy Arcsine Law (Occupation Time on ALL `[1, X]`)**:
For every `0 < c_T < 2 / log (4 / 3)` and every `u ∈ [0, 1]`, the proportion of ALL positive integers
`n ∈ [1, X]` whose drift-corrected Compressed Collatz log-orbit spends at most fraction `u` of steps
`1, ..., ⌊c_T log X⌋₊` strictly above `0` converges to `(2 / π) arcsin(√u)`. -/
theorem compressed_first_arcsine_law {c_T : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => compOccTime ⌊c_T * Real.log (X : ℝ)⌋₊ n ≤ u))
      Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) :=
  (compressed_all_three_arcsine_laws_as hc0 hc1).1 hu0 hu1

/-- **Unconditional Compressed Collatz Second Lévy Arcsine Law (First Peak / Argmax Time on ALL `[1, X]`)**:
For every `0 < c_T < 2 / log (4 / 3)` and every `u ∈ [0, 1]`, the proportion of ALL positive integers
`n ∈ [1, X]` whose drift-corrected Compressed Collatz log-orbit achieves its first global maximum on
`{0, ..., ⌊c_T log X⌋₊}` at normalized time `≤ u` converges to `(2 / π) arcsin(√u)`. -/
theorem compressed_second_arcsine_law {c_T : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => compArgmaxTime ⌊c_T * Real.log (X : ℝ)⌋₊ n ≤ u))
      Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) :=
  (compressed_all_three_arcsine_laws_as hc0 hc1).2.1 hu0 hu1

/-- **Unconditional Compressed Collatz Third Lévy Arcsine Law (Last Zero-Crossing Time on ALL `[1, X]`)**:
For every `0 < c_T < 2 / log (4 / 3)` and every `u ∈ [0, 1]`, the proportion of ALL positive integers
`n ∈ [1, X]` whose drift-corrected Compressed Collatz log-orbit has its last zero-crossing on
`{0, ..., ⌊c_T log X⌋₊}` at normalized time `≤ u` converges to `(2 / π) arcsin(√u)`. -/
theorem compressed_third_arcsine_law {c_T : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => compLastZeroTime ⌊c_T * Real.log (X : ℝ)⌋₊ n ≤ u))
      Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) :=
  (compressed_all_three_arcsine_laws_as hc0 hc1).2.2 hu0 hu1

/-- **Unconditional Standard Collatz First Lévy Arcsine Law (Occupation Time on ALL `[1, X]`)**:
For every `0 < c_C < 3 / log (4 / 3)` and every `u ∈ [0, 1]`, the proportion of ALL positive integers
`n ∈ [1, X]` whose drift-corrected Standard Collatz log-orbit spends at most fraction `u` of steps
`1, ..., ⌊c_C log X⌋₊` strictly above `0` converges to `(2 / π) arcsin(√u)`. -/
theorem standard_first_arcsine_law {c_C : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => collatzOccTime ⌊c_C * Real.log (X : ℝ)⌋₊ n ≤ u))
      Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) :=
  (standard_all_three_arcsine_laws_as hc0 hc1).1 hu0 hu1

/-- **Unconditional Standard Collatz Second Lévy Arcsine Law (First Peak / Argmax Time on ALL `[1, X]`)**:
For every `0 < c_C < 3 / log (4 / 3)` and every `u ∈ [0, 1]`, the proportion of ALL positive integers
`n ∈ [1, X]` whose drift-corrected Standard Collatz log-orbit achieves its first global maximum on
`{0, ..., ⌊c_C log X⌋₊}` at normalized time `≤ u` converges to `(2 / π) arcsin(√u)`. -/
theorem standard_second_arcsine_law {c_C : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => collatzArgmaxTime ⌊c_C * Real.log (X : ℝ)⌋₊ n ≤ u))
      Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) :=
  (standard_all_three_arcsine_laws_as hc0 hc1).2.1 hu0 hu1

/-- **Unconditional Standard Collatz Third Lévy Arcsine Law (Last Zero-Crossing Time on ALL `[1, X]`)**:
For every `0 < c_C < 3 / log (4 / 3)` and every `u ∈ [0, 1]`, the proportion of ALL positive integers
`n ∈ [1, X]` whose drift-corrected Standard Collatz log-orbit has its last zero-crossing on
`{0, ..., ⌊c_C log X⌋₊}` at normalized time `≤ u` converges to `(2 / π) arcsin(√u)`. -/
theorem standard_third_arcsine_law {c_C : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => collatzLastZeroTime ⌊c_C * Real.log (X : ℝ)⌋₊ n ≤ u))
      Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) :=
  (standard_all_three_arcsine_laws_as hc0 hc1).2.2 hu0 hu1

end CompressedAndStandardArcsineLaws

end
