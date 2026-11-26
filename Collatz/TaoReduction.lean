module

public import Collatz.LogDensity

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tao (2019) Logarithmic-Density Cutoff Reduction, Syracuse Reduction, and Exact 3-Adic Pushforward

Building directly on `Collatz.LogDensity`, this file formalizes the three foundational reductions
underlying Tao's (2019) almost-all Collatz descent theorem:

1. **Upper Logarithmic Density & Tao's Master Cutoff Reduction**:
   - `logRatio`, `upperLogDensity`, boundedness in `[0, 1]`, monotonicity, finite subadditivity
     (`upperLogDensity_or_le`, `upperLogDensity_union_le`), `upperLogDensity_eq_zero_iff`,
     vanishing on finite sets (`hasLogDensityZero_of_bddAbove`, `hasLogDensityZero_finite`),
     and `collatzMin`.
   - `tao_reduction_to_constant_cutoff`: if `∀ ε > 0, ∃ M, upperLogDensity {n | ∀ k, M ≤ collatzIter k n} < ε`,
     then for every `f : ℕ → ℝ` with `Filter.Tendsto f Filter.atTop Filter.atTop`,
     `HasLogDensityOne (fun n => ∃ k, (collatzIter k n : ℝ) < f n)`.
2. **Exact Odd-Number / Syracuse Reduction**:
   - Exact orbit minimum equivalence `forall_collatzIter_ge_iff_syracuseIter` for every `n ≥ 1`.
   - Pointwise upper bound `logWeight_collatz_ge_le_two_mul_syracuse` and exact factor-`2`
     equality `upperLogDensity_collatz_eq_two_mul_syracuse` (plus `upperLogDensity_collatz_le_syracuse`
     and `tao_reduction_to_syracuse_cutoff`).
3. **Exact Logarithmic Equidistribution & Finite-Horizon Pushforward to `syrMeasure m`**:
   - `logDensity_mod_eq`: exact logarithmic equidistribution of every arithmetic progression
     `n % q = r` (`0 < q, r < q`) with density `1 / q`, and `logDensity_odd` (`1 / 2`).
   - `exists_unique_mod_of_syracuseVals` & `logDensity_syracuseVals`: exact `2`-adic cylinder
     characterization and logarithmic density `(1 / 2) * 2 ^ (-as.sum)` of every valuation prefix.
   - `syracuseIter_mod_three_pow_logDensity` & `syracuseIter_mod_three_pow_cond_logDensity`:
     for every `m ≥ 1`, `k ≥ m`, and `r : ZMod (3^m)`, the logarithmic density of odd `n` with
     `(syracuseIter k n : ZMod (3^m)) = r` converges **exactly** to `(1 / 2) * syrMeasure m r`
     (and conditioned on odd `n`, converges exactly to Tao's `3`-adic limiting measure `syrMeasure m r`).
-/

@[expose] public section

/-!
## 1. Upper Logarithmic Density and Tao's Master Cutoff Reduction
-/

section UpperLogDensity

open scoped Classical

/-- Normalized logarithmic weight `logWeight A N / harmonicSum N`. -/
noncomputable def logRatio (A : ℕ → Prop) (N : ℕ) : ℝ :=
  logWeight A N / harmonicSum N

/-- Upper logarithmic density `limsup_{N → ∞} (logWeight A N / harmonicSum N)` in `ℝ`. -/
noncomputable def upperLogDensity (A : ℕ → Prop) : ℝ :=
  Filter.limsup (logRatio A) Filter.atTop

/-- Minimum value attained along the Collatz orbit of `n`: `inf {collatzIter k n | k : ℕ}`. -/
noncomputable def collatzMin (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ k : ℕ, collatzIter k n = m}

theorem logRatio_nonneg (A : ℕ → Prop) (N : ℕ) : 0 ≤ logRatio A N := by
  unfold logRatio
  by_cases hN : 1 ≤ N
  · exact div_nonneg (logWeight_nonneg A N) (le_of_lt (harmonicSum_pos hN))
  · have hN0 : N = 0 := by omega
    subst hN0
    simp [harmonicSum_zero]

theorem logRatio_le_one (A : ℕ → Prop) (N : ℕ) : logRatio A N ≤ 1 := by
  unfold logRatio
  by_cases hN : 1 ≤ N
  · exact (div_le_one (harmonicSum_pos hN)).mpr (logWeight_le_harmonicSum A N)
  · have hN0 : N = 0 := by omega
    subst hN0
    simp [harmonicSum_zero]

theorem logRatio_isBoundedUnder_le (A : ℕ → Prop) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (logRatio A) :=
  ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (logRatio_le_one A))⟩

theorem logRatio_isCoboundedUnder_le (A : ℕ → Prop) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (logRatio A) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (logRatio_nonneg A)

theorem upperLogDensity_nonneg (A : ℕ → Prop) : 0 ≤ upperLogDensity A := by
  unfold upperLogDensity
  exact Filter.le_limsup_of_le (logRatio_isBoundedUnder_le A) fun b hb => by
    rcases Filter.eventually_atTop.mp hb with ⟨N, hN⟩
    exact le_trans (logRatio_nonneg A N) (hN N le_rfl)

theorem upperLogDensity_le_one (A : ℕ → Prop) : upperLogDensity A ≤ 1 := by
  unfold upperLogDensity
  exact Filter.limsup_le_of_le (logRatio_isCoboundedUnder_le A)
    (Filter.Eventually.of_forall (logRatio_le_one A))

theorem upperLogDensity_le_of_eventually {A : ℕ → Prop} {c : ℝ}
    (h : ∃ N₀, ∀ N ≥ N₀, logRatio A N ≤ c) :
    upperLogDensity A ≤ c := by
  unfold upperLogDensity
  exact Filter.limsup_le_of_le (logRatio_isCoboundedUnder_le A)
    (Filter.eventually_atTop.mpr h)

theorem eventually_logRatio_lt_of_upperLogDensity_lt {A : ℕ → Prop} {c : ℝ}
    (h : upperLogDensity A < c) :
    ∃ N₀, ∀ N ≥ N₀, logRatio A N < c :=
  Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt h (logRatio_isBoundedUnder_le A))

theorem upperLogDensity_mono {A B : ℕ → Prop} (h : ∀ n, 1 ≤ n → A n → B n) :
    upperLogDensity A ≤ upperLogDensity B := by
  unfold upperLogDensity
  apply Filter.limsup_le_limsup
  · refine Filter.Eventually.of_forall fun N => ?_
    unfold logRatio
    by_cases hN : 1 ≤ N
    · exact div_le_div_of_nonneg_right (logWeight_mono h N) (le_of_lt (harmonicSum_pos hN))
    · have hN0 : N = 0 := by omega
      subst hN0
      simp [harmonicSum_zero]
  · exact logRatio_isCoboundedUnder_le A
  · exact logRatio_isBoundedUnder_le B

theorem logWeight_or_le (A B : ℕ → Prop) (N : ℕ) :
    logWeight (fun n => A n ∨ B n) N ≤ logWeight A N + logWeight B N := by
  let SA := (Finset.Icc 1 N).filter A
  let SB := (Finset.Icc 1 N).filter B
  let SAB := (Finset.Icc 1 N).filter (fun n => A n ∨ B n)
  have hsub : SAB ⊆ SA ∪ SB := by
    intro n hn
    simp only [SAB, SA, SB, Finset.mem_filter, Finset.mem_union] at hn ⊢
    rcases hn.2 with hA | hB
    · exact Or.inl ⟨hn.1, hA⟩
    · exact Or.inr ⟨hn.1, hB⟩
  have hle : ∑ n ∈ SAB, (1 : ℝ) / (n : ℝ) ≤ ∑ n ∈ SA ∪ SB, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hunion := Finset.sum_union_inter (s₁ := SA) (s₂ := SB) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ))
  have hinter : 0 ≤ ∑ n ∈ SA ∩ SB, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hEqAB : logWeight (fun n => A n ∨ B n) N = ∑ n ∈ SAB, (1 : ℝ) / (n : ℝ) := by
    unfold logWeight; exact Finset.sum_congr (by ext x; simp [SAB]) (fun _ _ => rfl)
  have hEqA : logWeight A N = ∑ n ∈ SA, (1 : ℝ) / (n : ℝ) := by
    unfold logWeight; exact Finset.sum_congr (by ext x; simp [SA]) (fun _ _ => rfl)
  have hEqB : logWeight B N = ∑ n ∈ SB, (1 : ℝ) / (n : ℝ) := by
    unfold logWeight; exact Finset.sum_congr (by ext x; simp [SB]) (fun _ _ => rfl)
  rw [hEqAB, hEqA, hEqB]
  linarith

theorem logRatio_or_le (A B : ℕ → Prop) (N : ℕ) :
    logRatio (fun n => A n ∨ B n) N ≤ logRatio A N + logRatio B N := by
  unfold logRatio
  by_cases hN : 1 ≤ N
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (logWeight_or_le A B N) (le_of_lt (harmonicSum_pos hN))
  · have hN0 : N = 0 := by omega
    subst hN0
    simp [harmonicSum_zero]

/-- Finite subadditivity of upper logarithmic density for predicates. -/
theorem upperLogDensity_or_le (A B : ℕ → Prop) :
    upperLogDensity (fun n => A n ∨ B n) ≤ upperLogDensity A + upperLogDensity B := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N₁, hN₁⟩ :=
    eventually_logRatio_lt_of_upperLogDensity_lt (A := A) (c := upperLogDensity A + ε / 2)
      (by linarith)
  obtain ⟨N₂, hN₂⟩ :=
    eventually_logRatio_lt_of_upperLogDensity_lt (A := B) (c := upperLogDensity B + ε / 2)
      (by linarith)
  apply upperLogDensity_le_of_eventually
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
  have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
  have hsum := logRatio_or_le A B N
  linarith

/-- Finite subadditivity of upper logarithmic density for sets `A ∪ B`. -/
theorem upperLogDensity_union_le (A B : Set ℕ) :
    upperLogDensity (fun n => n ∈ A ∪ B) ≤
      upperLogDensity (fun n => n ∈ A) + upperLogDensity (fun n => n ∈ B) :=
  upperLogDensity_or_le (fun n => n ∈ A) (fun n => n ∈ B)

/-- Upper logarithmic density equals `0` if and only if logarithmic density is `0`. -/
theorem upperLogDensity_eq_zero_iff (A : ℕ → Prop) :
    upperLogDensity A = 0 ↔ HasLogDensityZero A := by
  constructor
  · intro h0
    rw [HasLogDensityZero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ :=
      eventually_logRatio_lt_of_upperLogDensity_lt (A := A) (c := ε) (by linarith)
    refine ⟨N₀, fun N hN => ?_⟩
    have hlt : logWeight A N / harmonicSum N < ε := hN₀ N hN
    have hnn : 0 ≤ logWeight A N / harmonicSum N := logRatio_nonneg A N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hlt
  · intro h0
    apply le_antisymm _ (upperLogDensity_nonneg A)
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [HasLogDensityZero, Metric.tendsto_atTop] at h0
    obtain ⟨N₀, hN₀⟩ := h0 ε hε
    apply upperLogDensity_le_of_eventually
    refine ⟨N₀, fun N hN => ?_⟩
    have hd := hN₀ N hN
    rw [Real.dist_eq, sub_zero] at hd
    have hlt : logRatio A N < ε := lt_of_le_of_lt (le_abs_self _) hd
    linarith

/-- If `logRatio A N → L`, then `upperLogDensity A = L`. -/
theorem upperLogDensity_eq_of_tendsto {A : ℕ → Prop} {L : ℝ}
    (h : Filter.Tendsto (logRatio A) Filter.atTop (nhds L)) :
    upperLogDensity A = L := by
  rw [Metric.tendsto_atTop] at h
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := h ε hε
    apply upperLogDensity_le_of_eventually
    refine ⟨N₀, fun N hN => ?_⟩
    have hd := hN₀ N hN
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := h (ε / 2) (by linarith)
    obtain ⟨N₁, hN₁⟩ :=
      eventually_logRatio_lt_of_upperLogDensity_lt (A := A) (c := upperLogDensity A + ε / 2)
        (by linarith)
    have h1 := hN₀ (max N₀ N₁) (le_max_left _ _)
    have h2 := hN₁ (max N₀ N₁) (le_max_right _ _)
    rw [Real.dist_eq, abs_lt] at h1
    linarith

/-- Any bounded-above predicate has logarithmic density `0`. -/
theorem hasLogDensityZero_of_bddAbove {A : ℕ → Prop} {M : ℕ} (hM : ∀ n, M < n → ¬ A n) :
    HasLogDensityZero A := by
  rw [HasLogDensityZero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ :=
    (Filter.tendsto_atTop_atTop.mp harmonicSum_tendsto_atTop) ((harmonicSum M + 1) / ε + 1)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN1
  have hlw_le : logWeight A N ≤ harmonicSum M := by
    unfold logWeight harmonicSum
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      refine ⟨hn.1.1, ?_⟩
      by_contra hgt
      exact hM n (by omega) hn.2
    · intro _ _ _; positivity
  have hHN_big : (harmonicSum M + 1) / ε < harmonicSum N := by
    have := hN₀ N (le_trans (le_max_left _ _) hN)
    linarith
  have hmul : harmonicSum M + 1 < ε * harmonicSum N := by
    have := (div_lt_iff₀ hε).mp hHN_big
    linarith
  have hnn : 0 ≤ logWeight A N / harmonicSum N :=
    div_nonneg (logWeight_nonneg A N) (le_of_lt hHN_pos)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  rw [div_lt_iff₀ hHN_pos]
  linarith

/-- Every finite set of natural numbers has logarithmic density `0`. -/
theorem hasLogDensityZero_finite {A : Set ℕ} (hfin : A.Finite) :
    HasLogDensityZero (fun n => n ∈ A) := by
  rcases hfin.bddAbove with ⟨M, hM⟩
  refine hasLogDensityZero_of_bddAbove (M := M) fun n hgt hAn => ?_
  have hle : n ≤ M := hM hAn
  omega

/-- Every finite set of natural numbers has upper logarithmic density `0`. -/
theorem upperLogDensity_finite {A : Set ℕ} (hfin : A.Finite) :
    upperLogDensity (fun n => n ∈ A) = 0 :=
  (upperLogDensity_eq_zero_iff (fun n => n ∈ A)).mpr (hasLogDensityZero_finite hfin)

/-- Eventual inclusion implies monotonicity of upper logarithmic density. -/
theorem upperLogDensity_mono_eventually {A B : ℕ → Prop} {N₀ : ℕ}
    (h : ∀ n ≥ N₀, A n → B n) :
    upperLogDensity A ≤ upperLogDensity B := by
  have hsub : ∀ n, 1 ≤ n → A n → (n < N₀) ∨ B n := by
    intro n _ hAn
    by_cases hlt : n < N₀
    · exact Or.inl hlt
    · exact Or.inr (h n (by omega) hAn)
  have h1 : upperLogDensity A ≤ upperLogDensity (fun n => n < N₀ ∨ B n) :=
    upperLogDensity_mono hsub
  have h2 := upperLogDensity_or_le (fun n => n < N₀) B
  have h3 : upperLogDensity (fun n => n < N₀) = 0 :=
    (upperLogDensity_eq_zero_iff _).mpr
      (hasLogDensityZero_of_bddAbove (M := N₀) fun n hgt hlt => by omega)
  linarith

theorem le_collatzMin_iff (M n : ℕ) : M ≤ collatzMin n ↔ ∀ k : ℕ, M ≤ collatzIter k n := by
  unfold collatzMin
  have hne : {m : ℕ | ∃ k : ℕ, collatzIter k n = m}.Nonempty := ⟨n, 0, rfl⟩
  constructor
  · intro h k
    exact le_trans h (Nat.sInf_le ⟨k, rfl⟩)
  · intro h
    exact le_csInf hne fun m ⟨k, hk⟩ => hk ▸ h k

theorem collatzMin_lt_iff (M n : ℕ) : collatzMin n < M ↔ ∃ k : ℕ, collatzIter k n < M := by
  have h := le_collatzMin_iff M n
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have := h.mpr hno
    omega
  · rintro ⟨k, hk⟩
    by_contra hge
    have := h.mp (by omega) k
    omega

/-- **Tao (2019) Master Cutoff Reduction**:
if for every `ε > 0` there is a constant threshold `M : ℕ` such that
`upperLogDensity {n | ∀ k, M ≤ collatzIter k n} < ε`, then for **every** diverging function
`f : ℕ → ℝ` (`f n → +∞`), the set `{n | ∃ k, (collatzIter k n : ℝ) < f n}` has logarithmic
density `1`. -/
theorem tao_reduction_to_constant_cutoff
    (hcut : ∀ ε > 0, ∃ M : ℕ, upperLogDensity (fun n => ∀ k : ℕ, M ≤ collatzIter k n) < ε)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) := by
  rw [hasLogDensityOne_iff_compl_zero]
  rw [← upperLogDensity_eq_zero_iff]
  apply le_antisymm _ (upperLogDensity_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨M, hM⟩ := hcut ε hε
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.mp hf) (M : ℝ)
  have hmono : upperLogDensity (fun n => ¬ ∃ k : ℕ, (collatzIter k n : ℝ) < f n) ≤
      upperLogDensity (fun n => ∀ k : ℕ, M ≤ collatzIter k n) := by
    apply upperLogDensity_mono_eventually (N₀ := N₀)
    intro n hn hnot k
    push Not at hnot
    have hfk : f n ≤ (collatzIter k n : ℝ) := hnot k
    have hMf : (M : ℝ) ≤ f n := hN₀ n hn
    exact Nat.cast_le.mp (le_trans hMf hfk)
  linarith

/-- Equivalent formulation of `tao_reduction_to_constant_cutoff` via `collatzMin`. -/
theorem tao_reduction_to_collatzMin_cutoff
    (hcut : ∀ ε > 0, ∃ M : ℕ, upperLogDensity (fun n => M ≤ collatzMin n) < ε)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityOne (fun n => (collatzMin n : ℝ) < f n) := by
  have h1 : HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) := by
    apply tao_reduction_to_constant_cutoff _ hf
    intro ε hε
    obtain ⟨M, hM⟩ := hcut ε hε
    refine ⟨M, ?_⟩
    have heq : (fun n => ∀ k : ℕ, M ≤ collatzIter k n) = (fun n => M ≤ collatzMin n) :=
      funext fun n => propext (le_collatzMin_iff M n).symm
    rwa [heq]
  have heq : (fun n => (collatzMin n : ℝ) < f n) =
      (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) := by
    funext n
    apply propext
    constructor
    · intro hlt
      have hne : {m : ℕ | ∃ k : ℕ, collatzIter k n = m}.Nonempty := ⟨n, 0, rfl⟩
      have hmem : collatzMin n ∈ {m : ℕ | ∃ k : ℕ, collatzIter k n = m} := Nat.sInf_mem hne
      rcases hmem with ⟨k, hk⟩
      exact ⟨k, hk.symm ▸ hlt⟩
    · rintro ⟨k, hk⟩
      have hle : (collatzMin n : ℝ) ≤ (collatzIter k n : ℝ) :=
        Nat.cast_le.mpr (Nat.sInf_le ⟨k, rfl⟩)
      exact lt_of_le_of_lt hle hk
  rwa [heq]

end UpperLogDensity

/-!
## 2. Exact Odd-Number / Syracuse Reduction
-/

section SyracuseReduction

open scoped Classical

private theorem twoVal_mul_pow_two_odd' {a y : ℕ} (hy : y % 2 = 1) :
    twoVal (2 ^ a * y) = a := by
  induction a with
  | zero => simpa using twoVal_odd hy
  | succ a ih =>
    have hne : 2 ^ (a + 1) * y ≠ 0 := by
      have : 0 < y := by omega
      positivity
    have hev : (2 ^ (a + 1) * y) % 2 = 0 := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
    rw [twoVal_even hne hev]
    have hdiv : 2 ^ (a + 1) * y / 2 = 2 ^ a * y := by
      rw [pow_succ', mul_assoc]; exact Nat.mul_div_cancel_left _ (by omega)
    rw [hdiv, ih]

private theorem stripTwos_mul_pow_two_odd' {a y : ℕ} (hy : y % 2 = 1) :
    stripTwos (2 ^ a * y) = y := by
  have h1 := twoVal_mul_stripTwos (2 ^ a * y)
  rw [twoVal_mul_pow_two_odd' hy] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) h1

private theorem syracuseCollatzSteps_succ_right (j m : ℕ) :
    syracuseCollatzSteps (j + 1) m = syracuseCollatzSteps j m + (1 + syracuseVal (syracuseIter j m)) := by
  induction j generalizing m with
  | zero => simp [syracuseCollatzSteps]; omega
  | succ j ih =>
    conv_lhs => unfold syracuseCollatzSteps
    rw [ih (syracuseStep m)]
    conv_rhs => unfold syracuseCollatzSteps
    rw [syracuseIter_succ]
    omega

private theorem collatzIter_pow_two_mul (a m : ℕ) :
    ∀ k ≤ a, collatzIter k (2 ^ a * m) = 2 ^ (a - k) * m := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [collatzIter_succ', ih (by omega)]
    have hsub : a - k = (a - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ', mul_assoc]
    have hev : (2 * (2 ^ (a - (k + 1)) * m)) % 2 = 0 := Nat.mul_mod_right 2 _
    rw [collatzStep_even hev]
    exact Nat.mul_div_cancel_left _ (by omega)

private theorem collatzIter_within_syracuse_step {x : ℕ} (hodd : x % 2 = 1) :
    ∀ r ≤ syracuseVal x,
      collatzIter (r + 1) x = 2 ^ (syracuseVal x - r) * syracuseStep x := by
  intro r hr
  have h1 : collatzIter 1 x = 2 ^ syracuseVal x * syracuseStep x := by
    rw [collatzIter_succ, collatzIter_zero, collatzStep_odd hodd]
    exact (syracuseVal_mul_syracuseStep x).symm
  rw [collatzIter_add, h1]
  exact collatzIter_pow_two_mul (syracuseVal x) (syracuseStep x) r hr

/-- Exact orbit-minimum equivalence between `collatzIter` on `n ≥ 1` and `syracuseIter` on
`stripTwos n`: every intermediate value along a Collatz trajectory is at least the minimum of
its Syracuse odd iterates! -/
theorem forall_collatzIter_ge_iff_syracuseIter {M n : ℕ} (hn : 1 ≤ n) :
    (∀ k : ℕ, M ≤ collatzIter k n) ↔ ∀ j : ℕ, M ≤ syracuseIter j (stripTwos n) := by
  constructor
  · intro h j
    have heq : collatzIter (syracuseCollatzSteps j (stripTwos n) + twoVal n) n =
        syracuseIter j (stripTwos n) := by
      rw [collatzIter_add, collatzIter_twoVal, collatzIter_syracuseCollatzSteps]
      exact stripTwos_mod_two hn
    rw [← heq]
    exact h _
  · intro h k
    set a := twoVal n
    set m := stripTwos n
    have hm_odd : m % 2 = 1 := stripTwos_mod_two hn
    have hn_eq : n = 2 ^ a * m := (twoVal_mul_stripTwos n).symm
    by_cases hka : k ≤ a
    · rw [hn_eq, collatzIter_pow_two_mul a m k hka]
      have h0 : M ≤ m := by simpa using h 0
      have h1 : 1 ≤ 2 ^ (a - k) := Nat.one_le_two_pow
      exact le_trans h0 (Nat.le_mul_of_pos_left m h1)
    · have ht_eq : k = (k - a) + a := by omega
      rw [ht_eq, collatzIter_add, collatzIter_twoVal]
      -- Now prove `∀ t, M ≤ collatzIter t m` by finding the Syracuse block `j` containing `t`.
      have haux : ∀ t : ℕ, M ≤ collatzIter t m := by
        intro t
        have hstep_pos : ∀ j, syracuseCollatzSteps j m < syracuseCollatzSteps (j + 1) m := by
          intro j
          rw [syracuseCollatzSteps_succ_right]
          omega
        -- Find the largest `j` with `syracuseCollatzSteps j m ≤ t`.
        have hex : ∃ j, syracuseCollatzSteps j m ≤ t ∧ t < syracuseCollatzSteps (j + 1) m := by
          have hsub : ∀ d, syracuseCollatzSteps d m ≤ t →
              ∃ j, syracuseCollatzSteps j m ≤ t ∧ t < syracuseCollatzSteps (j + 1) m := by
            intro d
            induction hrem : t - syracuseCollatzSteps d m using Nat.strongRecOn generalizing d with
            | ind rem ih =>
              intro hd
              by_cases hlt : t < syracuseCollatzSteps (d + 1) m
              · exact ⟨d, hd, hlt⟩
              · have hge : syracuseCollatzSteps (d + 1) m ≤ t := by omega
                have hgt := hstep_pos d
                exact ih (t - syracuseCollatzSteps (d + 1) m) (by omega) (d + 1) rfl hge
          exact hsub 0 (by simp [syracuseCollatzSteps])
        rcases hex with ⟨j, hj_le, hj_lt⟩
        set r := t - syracuseCollatzSteps j m
        have ht_split : t = r + syracuseCollatzSteps j m := by omega
        rw [ht_split, collatzIter_add, collatzIter_syracuseCollatzSteps hm_odd]
        cases hr_eq : r with
        | zero =>
          simpa using h j
        | succ r' =>
          have hr'_le : r' ≤ syracuseVal (syracuseIter j m) := by
            rw [syracuseCollatzSteps_succ_right] at hj_lt
            omega
          have hj_odd : syracuseIter j m % 2 = 1 := syracuseIter_mod_two hm_odd j
          rw [collatzIter_within_syracuse_step hj_odd r' hr'_le]
          have hnext : M ≤ syracuseStep (syracuseIter j m) := by
            have := h (j + 1)
            rwa [syracuseIter_succ'] at this
          exact le_trans hnext (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
      exact haux (k - a)

/-- Exact finite-`N` geometric decomposition of `logWeight` for `stripTwos`-invariant predicates:
if `∀ n ≥ 1, A n ↔ A (stripTwos n)`, then
`logWeight A N = ∑ a ∈ Finset.range K, (1 / 2^a) * logWeight (Odd ∧ A) (N / 2^a)` whenever `N < 2^K`. -/
theorem logWeight_eq_sum_pow_two_odd {A : ℕ → Prop}
    (hinv : ∀ n, 1 ≤ n → (A n ↔ A (stripTwos n))) {N K : ℕ} (hNK : N < 2 ^ K) :
    logWeight A N =
      ∑ a ∈ Finset.range K,
        (1 / ((2 : ℝ) ^ a)) * logWeight (fun m => Odd m ∧ A m) (N / 2 ^ a) := by
  unfold logWeight
  let S := (Finset.Icc 1 N).filter A
  have hpart :
      ∑ n ∈ S, (1 : ℝ) / (n : ℝ) =
        ∑ a ∈ Finset.range K,
          ∑ n ∈ S.filter (fun n => twoVal n = a), (1 : ℝ) / (n : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range K) (g := twoVal)]
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    refine Finset.mem_range.mpr ?_
    have hmul := twoVal_mul_stripTwos n
    have hst : 1 ≤ stripTwos n := stripTwos_pos hn.1.1
    have h2le : 2 ^ twoVal n ≤ n := by
      calc
        2 ^ twoVal n = 2 ^ twoVal n * 1 := (mul_one _).symm
        _ ≤ 2 ^ twoVal n * stripTwos n := Nat.mul_le_mul_left _ hst
        _ = n := hmul
    have hlt : 2 ^ twoVal n < 2 ^ K := lt_of_le_of_lt (le_trans h2le hn.1.2) hNK
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  change ∑ n ∈ S, (1 : ℝ) / (n : ℝ) = _
  rw [hpart]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun n _ => stripTwos n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hmul := twoVal_mul_stripTwos n
    rw [hn.2] at hmul
    have hdiv : stripTwos n ≤ N / 2 ^ a :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos a)).mpr (by rw [mul_comm, hmul]; exact hn.1.1.2)
    refine ⟨⟨stripTwos_pos hn.1.1.1, hdiv⟩,
      Nat.odd_iff.mpr (stripTwos_mod_two hn.1.1.1), (hinv n hn.1.1.1).mp hn.1.2⟩
  · intro x hx y hy hst
    simp only [Finset.mem_filter] at hx hy
    have hx_eq := twoVal_mul_stripTwos x
    have hy_eq := twoVal_mul_stripTwos y
    rw [hx.2] at hx_eq
    rw [hy.2] at hy_eq
    rw [← hx_eq, ← hy_eq, hst]
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have h2a_pos : 0 < 2 ^ a := Nat.two_pow_pos a
    have hodd_m : m % 2 = 1 := Nat.odd_iff.mp hm.2.1
    have htv : twoVal (2 ^ a * m) = a := twoVal_mul_pow_two_odd' hodd_m
    have hst : stripTwos (2 ^ a * m) = m := stripTwos_mul_pow_two_odd' hodd_m
    refine ⟨2 ^ a * m, ?_, hst⟩
    have hmul_le : 2 ^ a * m ≤ N := by
      have := (Nat.le_div_iff_mul_le h2a_pos).mp hm.1.2
      linarith [mul_comm m (2 ^ a)]
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨⟨by nlinarith, hmul_le⟩, (hinv (2 ^ a * m) (by nlinarith)).mpr ?_⟩, htv⟩
    rw [hst]
    exact hm.2.2
  · intro n hn
    simp only [Finset.mem_filter] at hn
    have hmul := twoVal_mul_stripTwos n
    rw [hn.2] at hmul
    have hcast : (n : ℝ) = (2 : ℝ) ^ a * (stripTwos n : ℝ) := by
      have : ((2 ^ a * stripTwos n : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul
      push_cast at this
      exact this.symm
    rw [hcast]
    ring

private theorem sum_inv_two_pow (K : ℕ) :
    ∑ a ∈ Finset.range K, (1 : ℝ) / ((2 : ℝ) ^ a) = 2 - (2 : ℝ) / ((2 : ℝ) ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hpos : (2 : ℝ) ^ K ≠ 0 := by positivity
    field_simp [hpos]
    ring

private theorem logWeight_mono_N (A : ℕ → Prop) {M N : ℕ} (h : M ≤ N) :
    logWeight A M ≤ logWeight A N := by
  unfold logWeight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩
  · intro _ _ _; positivity

private theorem logWeight_sub_le_harmonicSum_sub (A : ℕ → Prop) {M N : ℕ} (h : M ≤ N) :
    logWeight A N - logWeight A M ≤ harmonicSum N - harmonicSum M := by
  have hcompl := logWeight_mono_N (fun n => ¬ A n) h
  have h1 := logWeight_add_compl A N
  have h2 := logWeight_add_compl A M
  linarith

private theorem harmonicSum_sub_div_le {c N : ℕ} (hc : 1 ≤ c) (hN : c ≤ N) :
    harmonicSum N - harmonicSum (N / c) ≤ 2 * (c : ℝ) := by
  have hdiv1 : 1 ≤ N / c := (Nat.le_div_iff_mul_le hc).mpr (by omega)
  have hN_le : N ≤ (2 * c) * (N / c) := by
    have hdm := Nat.div_add_mod N c
    have hmlt := Nat.mod_lt N hc
    have h1 : c ≤ c * (N / c) := Nat.le_mul_of_pos_right c hdiv1
    have h2 : (2 * c) * (N / c) = c * (N / c) + c * (N / c) := by ring
    omega
  have hmono := harmonicSum_mono hN_le
  have hmul := harmonicSum_mul_sub_le (c := 2 * c) (N := N / c) (by omega) hdiv1
  push_cast at hmul
  linarith

/-- **Pointwise Exact Odd-Reduction Upper Bound**: for every `M` and every `N`,
`logWeight {n | ∀ k, M ≤ collatzIter k n} N ≤ 2 * logWeight {n | Odd n ∧ ∀ k, M ≤ syracuseIter k n} N`. -/
theorem logWeight_collatz_ge_le_two_mul_syracuse (M N : ℕ) :
    logWeight (fun n => ∀ k : ℕ, M ≤ collatzIter k n) N ≤
      2 * logWeight (fun n => Odd n ∧ ∀ k : ℕ, M ≤ syracuseIter k n) N := by
  have hinv : ∀ n, 1 ≤ n →
      ((∀ k : ℕ, M ≤ collatzIter k n) ↔ (∀ k : ℕ, M ≤ collatzIter k (stripTwos n))) := by
    intro n hn
    rw [forall_collatzIter_ge_iff_syracuseIter hn,
      forall_collatzIter_ge_iff_syracuseIter (stripTwos_pos hn),
      stripTwos_odd_self (stripTwos_mod_two hn)]
  have hodd_eq :
      logWeight (fun m => Odd m ∧ ∀ k : ℕ, M ≤ collatzIter k m) =
        logWeight (fun m => Odd m ∧ ∀ k : ℕ, M ≤ syracuseIter k m) := by
    funext L
    unfold logWeight
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hm, hodd, hc⟩
      refine ⟨hm, hodd, ?_⟩
      have hst : stripTwos m = m := stripTwos_odd_self (Nat.odd_iff.mp hodd)
      have := (forall_collatzIter_ge_iff_syracuseIter hm.1).mp hc
      rwa [hst] at this
    · rintro ⟨hm, hodd, hs⟩
      refine ⟨hm, hodd, ?_⟩
      have hst : stripTwos m = m := stripTwos_odd_self (Nat.odd_iff.mp hodd)
      rw [forall_collatzIter_ge_iff_syracuseIter hm.1, hst]
      exact hs
  have hNK : N < 2 ^ (N + 1) := lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (by omega))
  rw [logWeight_eq_sum_pow_two_odd hinv hNK, hodd_eq]
  calc
    ∑ a ∈ Finset.range (N + 1),
        (1 / ((2 : ℝ) ^ a)) * logWeight (fun m => Odd m ∧ ∀ k : ℕ, M ≤ syracuseIter k m) (N / 2 ^ a)
        ≤ ∑ a ∈ Finset.range (N + 1),
            (1 / ((2 : ℝ) ^ a)) * logWeight (fun m => Odd m ∧ ∀ k : ℕ, M ≤ syracuseIter k m) N := by
          apply Finset.sum_le_sum
          intro a _
          exact mul_le_mul_of_nonneg_left
            (logWeight_mono_N _ (Nat.div_le_self N (2 ^ a))) (by positivity)
    _ = (∑ a ∈ Finset.range (N + 1), (1 : ℝ) / ((2 : ℝ) ^ a)) *
          logWeight (fun m => Odd m ∧ ∀ k : ℕ, M ≤ syracuseIter k m) N := by
          rw [← Finset.sum_mul]
    _ ≤ 2 * logWeight (fun m => Odd m ∧ ∀ k : ℕ, M ≤ syracuseIter k m) N := by
          rw [sum_inv_two_pow]
          have hpos : (0 : ℝ) < (2 : ℝ) / ((2 : ℝ) ^ (N + 1)) := by positivity
          have hnn : 0 ≤ logWeight (fun m => Odd m ∧ ∀ k : ℕ, M ≤ syracuseIter k m) N :=
            logWeight_nonneg _ _
          nlinarith

/-- **Odd-Number / Syracuse Upper-Density Reduction**:
`upperLogDensity {n | ∀ k, M ≤ collatzIter k n} ≤ 2 * upperLogDensity {n | Odd n ∧ ∀ k, M ≤ syracuseIter k n}`. -/
theorem upperLogDensity_collatz_le_syracuse (M : ℕ) :
    upperLogDensity (fun n => ∀ k : ℕ, M ≤ collatzIter k n) ≤
      2 * upperLogDensity (fun n => Odd n ∧ ∀ k : ℕ, M ≤ syracuseIter k n) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N₀, hN₀⟩ :=
    eventually_logRatio_lt_of_upperLogDensity_lt
      (A := fun n => Odd n ∧ ∀ k : ℕ, M ≤ syracuseIter k n)
      (c := upperLogDensity (fun n => Odd n ∧ ∀ k : ℕ, M ≤ syracuseIter k n) + ε / 2)
      (by linarith)
  apply upperLogDensity_le_of_eventually
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN1
  have hlt := hN₀ N (le_trans (le_max_left _ _) hN)
  have hle : logRatio (fun n => ∀ k : ℕ, M ≤ collatzIter k n) N ≤
      2 * logRatio (fun n => Odd n ∧ ∀ k : ℕ, M ≤ syracuseIter k n) N := by
    unfold logRatio
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (logWeight_collatz_ge_le_two_mul_syracuse M N) (le_of_lt hHN_pos)
  linarith

/-- **Exact Factor-2 Odd/Syracuse Equality**:
`upperLogDensity {n | ∀ k, M ≤ collatzIter k n} = 2 * upperLogDensity {n | Odd n ∧ ∀ k, M ≤ syracuseIter k n}`. -/
theorem upperLogDensity_collatz_eq_two_mul_syracuse (M : ℕ) :
    upperLogDensity (fun n => ∀ k : ℕ, M ≤ collatzIter k n) =
      2 * upperLogDensity (fun n => Odd n ∧ ∀ k : ℕ, M ≤ syracuseIter k n) := by
  apply le_antisymm (upperLogDensity_collatz_le_syracuse M)
  let O : ℕ → Prop := fun n => Odd n ∧ ∀ k : ℕ, M ≤ syracuseIter k n
  let E : ℕ → Prop := fun n => ∀ k : ℕ, M ≤ collatzIter k n
  have hinv : ∀ n, 1 ≤ n → (E n ↔ E (stripTwos n)) := by
    intro n hn
    dsimp only [E]
    rw [forall_collatzIter_ge_iff_syracuseIter hn,
      forall_collatzIter_ge_iff_syracuseIter (stripTwos_pos hn),
      stripTwos_odd_self (stripTwos_mod_two hn)]
  have hodd_eq : logWeight (fun m => Odd m ∧ E m) = logWeight O := by
    funext L
    unfold logWeight
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, O, E]
    constructor
    · rintro ⟨hm, hodd, hc⟩
      refine ⟨hm, hodd, ?_⟩
      have hst : stripTwos m = m := stripTwos_odd_self (Nat.odd_iff.mp hodd)
      have := (forall_collatzIter_ge_iff_syracuseIter hm.1).mp hc
      rwa [hst] at this
    · rintro ⟨hm, hodd, hs⟩
      refine ⟨hm, hodd, ?_⟩
      have hst : stripTwos m = m := stripTwos_odd_self (Nat.odd_iff.mp hodd)
      rw [forall_collatzIter_ge_iff_syracuseIter hm.1, hst]
      exact hs
  -- Show `(2 - 2 / 2^A) * upperLogDensity O ≤ upperLogDensity E` for every `A ≥ 1`.
  have happrox : ∀ A : ℕ, 1 ≤ A →
      (2 - (2 : ℝ) / ((2 : ℝ) ^ A)) * upperLogDensity O ≤ upperLogDensity E := by
    intro A hA
    have hcoeff_pos : 0 < 2 - (2 : ℝ) / ((2 : ℝ) ^ A) := by
      have h2A : (2 : ℝ) ≤ (2 : ℝ) ^ A := by
        have : 2 ^ 1 ≤ 2 ^ A := Nat.pow_le_pow_right (by omega) hA
        exact_mod_cast this
      have hle1 : (2 : ℝ) / ((2 : ℝ) ^ A) ≤ 1 := (div_le_one (by positivity)).mpr h2A
      linarith
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨N₁, hN₁⟩ :=
      eventually_logRatio_lt_of_upperLogDensity_lt (A := E) (c := upperLogDensity E + ε / 2)
        (by linarith)
    obtain ⟨N₂, hN₂⟩ :=
      (Filter.tendsto_atTop_atTop.mp harmonicSum_tendsto_atTop) ((2 * (A : ℝ)) / (ε / 2) + 1)
    have hO_le : upperLogDensity O ≤
        (upperLogDensity E + ε) / (2 - (2 : ℝ) / ((2 : ℝ) ^ A)) := by
      apply upperLogDensity_le_of_eventually
      refine ⟨max (max N₁ N₂) (2 ^ A), fun N hN => ?_⟩
      have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
      have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
      have hN2A : 2 ^ A ≤ N := le_trans (le_max_right _ _) hN
      have hN_pos : 1 ≤ N := le_trans Nat.one_le_two_pow hN2A
      have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN_pos
      have hNK : N < 2 ^ (N + 1) :=
        lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (by omega))
      have hA_le : A ≤ N + 1 := by
        have hlt : A < 2 ^ A := Nat.lt_two_pow_self
        omega
      have hlw_ge :
          (2 - (2 : ℝ) / ((2 : ℝ) ^ A)) * logWeight O N - 2 * (A : ℝ) ≤ logWeight E N := by
        rw [logWeight_eq_sum_pow_two_odd hinv hNK, hodd_eq]
        have hsub_sum :
            ∑ a ∈ Finset.range A, (1 / ((2 : ℝ) ^ a)) * logWeight O (N / 2 ^ a) ≤
              ∑ a ∈ Finset.range (N + 1), (1 / ((2 : ℝ) ^ a)) * logWeight O (N / 2 ^ a) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hA_le)
          intro a _ _
          exact mul_nonneg (by positivity) (logWeight_nonneg _ _)
        have hper_a : ∀ a ∈ Finset.range A,
            (1 / ((2 : ℝ) ^ a)) * logWeight O N - 2 ≤
              (1 / ((2 : ℝ) ^ a)) * logWeight O (N / 2 ^ a) := by
          intro a ha
          have ha_lt : a < A := Finset.mem_range.mp ha
          have h2a_le_N : 2 ^ a ≤ N :=
            le_trans (Nat.pow_le_pow_right (by omega) (le_of_lt ha_lt)) hN2A
          have hdiff :=
            le_trans (logWeight_sub_le_harmonicSum_sub O (Nat.div_le_self N (2 ^ a)))
              (harmonicSum_sub_div_le (c := 2 ^ a) Nat.one_le_two_pow h2a_le_N)
          have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
          have hdiff' : logWeight O N - logWeight O (N / 2 ^ a) ≤ 2 * (2 : ℝ) ^ a := by
            simpa using hdiff
          have hmul := mul_le_mul_of_nonneg_left hdiff' (le_of_lt (one_div_pos.mpr h2a_pos))
          have hcancel : (1 / ((2 : ℝ) ^ a)) * (2 * (2 : ℝ) ^ a) = 2 := by
            field_simp [ne_of_gt h2a_pos]
          linarith
        have hsum_ge := Finset.sum_le_sum hper_a
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_inv_two_pow, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul] at hsum_ge
        linarith
      have hdiv_ge :
          (2 - (2 : ℝ) / ((2 : ℝ) ^ A)) * logRatio O N - 2 * (A : ℝ) / harmonicSum N ≤
            logRatio E N := by
        unfold logRatio
        have h1 := div_le_div_of_nonneg_right hlw_ge (le_of_lt hHN_pos)
        rw [sub_div, mul_div_assoc] at h1
        exact h1
      have hE_lt : logRatio E N < upperLogDensity E + ε / 2 := hN₁ N hN1
      have htail_lt : 2 * (A : ℝ) / harmonicSum N < ε / 2 := by
        have hbig : (2 * (A : ℝ)) / (ε / 2) < harmonicSum N := by
          have := hN₂ N hN2
          linarith
        rw [div_lt_iff₀ hHN_pos]
        have := (div_lt_iff₀ (by linarith : (0 : ℝ) < ε / 2)).mp hbig
        linarith
      rw [le_div_iff₀ hcoeff_pos]
      linarith
    linarith [(le_div_iff₀ hcoeff_pos).mp hO_le]
  -- Let `A → ∞` to obtain `2 * upperLogDensity O ≤ upperLogDensity E`.
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨A, hA⟩ := exists_nat_gt (2 / ε)
  have hA1 : 1 ≤ max A 1 := le_max_right _ _
  have hstep := happrox (max A 1) hA1
  have h2A_gt : 2 / ε < (2 : ℝ) ^ (max A 1) := by
    have hlt : ((max A 1 : ℕ) : ℝ) < (2 : ℝ) ^ (max A 1) := by
      have : max A 1 < 2 ^ (max A 1) := Nat.lt_two_pow_self
      exact_mod_cast this
    have hleA : (A : ℝ) ≤ ((max A 1 : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    linarith
  have hsmall : (2 : ℝ) / ((2 : ℝ) ^ (max A 1)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp h2A_gt
    linarith
  have hO_le1 : upperLogDensity O ≤ 1 := upperLogDensity_le_one O
  have hO_nn : 0 ≤ upperLogDensity O := upperLogDensity_nonneg O
  nlinarith

/-- **Combined Tao (2019) Syracuse Cutoff Reduction**:
if `∀ ε > 0, ∃ M, upperLogDensity {n | Odd n ∧ ∀ k, M ≤ syracuseIter k n} < ε`, then
for every diverging `f : ℕ → ℝ`, `HasLogDensityOne {n | ∃ k, (collatzIter k n : ℝ) < f n}`! -/
theorem tao_reduction_to_syracuse_cutoff
    (hcut : ∀ ε > 0, ∃ M : ℕ,
      upperLogDensity (fun n => Odd n ∧ ∀ k : ℕ, M ≤ syracuseIter k n) < ε)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) := by
  apply tao_reduction_to_constant_cutoff _ hf
  intro ε hε
  obtain ⟨M, hM⟩ := hcut (ε / 2) (by linarith)
  refine ⟨M, ?_⟩
  have hle := upperLogDensity_collatz_le_syracuse M
  linarith

end SyracuseReduction

/-!
## 3. Exact Logarithmic Equidistribution & Finite-Horizon Pushforward to `syrMeasure m`
-/

section ExactSyracusePushforward

open scoped Classical

private theorem harmonicSum_div_ratio_tendsto_one {q : ℕ} (hq : 0 < q) :
    Filter.Tendsto (fun N : ℕ => harmonicSum (N / q) / harmonicSum N) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ :=
    (Filter.tendsto_atTop_atTop.mp harmonicSum_tendsto_atTop) ((2 * (q : ℝ)) / ε + 1)
  refine ⟨max N₀ q, fun N hN => ?_⟩
  have hNq : q ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : 1 ≤ N := le_trans hq hNq
  have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN1
  have hle : harmonicSum (N / q) ≤ harmonicSum N := harmonicSum_mono (Nat.div_le_self N q)
  have hdiff := harmonicSum_sub_div_le hq hNq
  rw [Real.dist_eq]
  have hrew : harmonicSum (N / q) / harmonicSum N - 1 =
      -((harmonicSum N - harmonicSum (N / q)) / harmonicSum N) := by
    field_simp [ne_of_gt hHN_pos]
    ring
  rw [hrew, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hHN_pos))]
  rw [div_lt_iff₀ hHN_pos]
  have hbig : (2 * (q : ℝ)) / ε < harmonicSum N := by
    have := hN₀ N (le_trans (le_max_left _ _) hN)
    linarith
  have := (div_lt_iff₀ hε).mp hbig
  linarith

private theorem logWeight_mod_zero (q N : ℕ) (hq : 0 < q) :
    logWeight (fun n => n % q = 0) N = (1 / (q : ℝ)) * harmonicSum (N / q) := by
  unfold logWeight harmonicSum
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun n _ => n / q) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    have hq_le : q ≤ n := Nat.le_of_dvd hn.1.1 (Nat.dvd_of_mod_eq_zero hn.2)
    exact ⟨(Nat.le_div_iff_mul_le hq).mpr (by simpa using hq_le),
      (Nat.le_div_iff_mul_le hq).mpr (by
        have hmul : n / q * q ≤ n := by rw [mul_comm]; exact Nat.mul_div_le n q
        exact le_trans hmul hn.1.2)⟩
  · intro a ha b hb hdiv
    simp only [Finset.mem_filter] at ha hb
    have ha_eq := Nat.div_add_mod a q
    have hb_eq := Nat.div_add_mod b q
    rw [ha.2, add_zero] at ha_eq
    rw [hb.2, add_zero, ← hdiv] at hb_eq
    exact ha_eq.symm.trans hb_eq
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨q * j, ?_, Nat.mul_div_right j hq⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hmul_le : q * j ≤ N := by
      have := (Nat.le_div_iff_mul_le hq).mp hj.2
      linarith [mul_comm j q]
    exact ⟨⟨by nlinarith, hmul_le⟩, Nat.mul_mod_right q j⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    have hn_eq : n = q * (n / q) := by
      have := Nat.div_add_mod n q
      omega
    have hcast : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) := by
      have : ((q * (n / q) : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq.symm
      push_cast at this
      exact this.symm
    rw [hcast]
    ring

private theorem logWeight_mod_le {q r : ℕ} (hq : 0 < q) (hr_pos : 0 < r) (hr : r < q) (N : ℕ) :
    logWeight (fun n => n % q = r) N ≤ 1 + (1 / (q : ℝ)) * harmonicSum N := by
  let S := (Finset.Icc 1 N).filter (fun n => n % q = r)
  let S0 := S.filter (fun n => n < q)
  let S1 := S.filter (fun n => ¬ (n < q))
  have hSeq : logWeight (fun n => n % q = r) N = ∑ n ∈ S, (1 : ℝ) / (n : ℝ) := by
    unfold logWeight; exact Finset.sum_congr (by ext x; simp [S]) (fun _ _ => rfl)
  have hsplit : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) =
      ∑ n ∈ S0, (1 : ℝ) / (n : ℝ) + ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not S (fun n => n < q) (fun n : ℕ => (1 : ℝ) / (n : ℝ))).symm
  rw [hSeq, hsplit]
  have hS0 : ∑ n ∈ S0, (1 : ℝ) / (n : ℝ) ≤ 1 := by
    have hcard : S0.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [S0, S, Finset.mem_filter] at hx hy
      rw [← Nat.mod_eq_of_lt hx.2, ← Nat.mod_eq_of_lt hy.2, hx.1.2, hy.1.2]
    calc
      ∑ n ∈ S0, (1 : ℝ) / (n : ℝ) ≤ ∑ _n ∈ S0, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [S0, S, Finset.mem_filter, Finset.mem_Icc] at hn
        exact div_le_one_of_le₀ (Nat.one_le_cast.mpr hn.1.1.1) (by positivity)
      _ = (S0.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  have hS1 : ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) ≤ (1 / (q : ℝ)) * harmonicSum N := by
    unfold harmonicSum
    rw [Finset.mul_sum]
    have hterm : ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) ≤
        ∑ n ∈ S1, (1 / (q : ℝ)) * ((1 : ℝ) / ((n / q : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro n hn
      simp only [S1, S, Finset.mem_filter, Finset.mem_Icc] at hn
      have hq1 : 1 ≤ n / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
      have hle : q * (n / q) ≤ n := Nat.mul_div_le n q
      have hle_R : (q : ℝ) * ((n / q : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      have hposL : (0 : ℝ) < (q : ℝ) * ((n / q : ℕ) : ℝ) := by positivity
      have hrew : (1 / (q : ℝ)) * ((1 : ℝ) / ((n / q : ℕ) : ℝ)) =
          1 / ((q : ℝ) * ((n / q : ℕ) : ℝ)) := by ring
      rw [hrew]
      exact one_div_le_one_div_of_le hposL hle_R
    refine le_trans hterm ?_
    have hinj : Set.InjOn (fun n => n / q) S1 := by
      intro x hx y hy hxy
      simp only [S1, S, Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only at hxy
      have hdx := Nat.div_add_mod x q
      have hdy := Nat.div_add_mod y q
      rw [hxy, hx.1.2] at hdx
      rw [hy.1.2] at hdy
      exact hdx.symm.trans hdy
    rw [← Finset.sum_image (f := fun j : ℕ => (1 / (q : ℝ)) * ((1 : ℝ) / (j : ℝ))) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      rcases Finset.mem_image.mp hj with ⟨n, hn, rfl⟩
      simp only [S1, S, Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_Icc]
      exact ⟨(Nat.le_div_iff_mul_le hq).mpr (by omega), le_trans (Nat.div_le_self n q) hn.1.1.2⟩
    · intro _ _ _; positivity
  have _ := hr_pos
  have _ := hr
  linarith

private theorem logWeight_mod_ge {q r : ℕ} (hq : 0 < q) (hr : r < q) {N : ℕ} (hN : q ≤ N) :
    (1 / (q : ℝ)) * (harmonicSum (N / q) - 1) ≤ logWeight (fun n => n % q = r) N := by
  have hdiv1 : 1 ≤ N / q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have hH_sub : harmonicSum (N / q) - 1 = ∑ m ∈ Finset.Icc 2 (N / q), (1 : ℝ) / (m : ℝ) := by
    unfold harmonicSum
    have hsplit : Finset.Icc 1 (N / q) = insert 1 (Finset.Icc 2 (N / q)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    norm_num
  rw [hH_sub, Finset.mul_sum]
  unfold logWeight
  let f : ℕ → ℕ := fun m => q * (m - 1) + r
  have hterm :
      ∑ m ∈ Finset.Icc 2 (N / q), (1 / (q : ℝ)) * ((1 : ℝ) / (m : ℝ)) ≤
        ∑ m ∈ Finset.Icc 2 (N / q), (1 : ℝ) / (f m : ℝ) := by
    apply Finset.sum_le_sum
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hm1_pos : 0 < m - 1 := by omega
    have hq_mul_pos : 0 < q * (m - 1) := Nat.mul_pos hq hm1_pos
    have hf_pos : (0 : ℝ) < (f m : ℝ) := Nat.cast_pos.mpr (by dsimp only [f]; omega)
    have hf_le : f m ≤ q * m := by
      dsimp only [f]
      have hmul : q * m = q * (m - 1) + q := by
        have hm1 : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm1]
        ring
      omega
    have hf_le_R : (f m : ℝ) ≤ (q : ℝ) * (m : ℝ) := by exact_mod_cast hf_le
    have hrew : (1 / (q : ℝ)) * ((1 : ℝ) / (m : ℝ)) = 1 / ((q : ℝ) * (m : ℝ)) := by ring
    rw [hrew]
    exact one_div_le_one_div_of_le hf_pos hf_le_R
  refine le_trans hterm ?_
  have hinj : Set.InjOn f (Finset.Icc 2 (N / q)) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    dsimp only [f] at hab
    have hmul : q * (a - 1) = q * (b - 1) := by omega
    have hsub := Nat.eq_of_mul_eq_mul_left hq hmul
    omega
  rw [← Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
    simp only [Finset.mem_Icc] at hm
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have hqm : q * m ≤ N := by
      have := (Nat.le_div_iff_mul_le hq).mp hm.2
      linarith [mul_comm m q]
    have hf_le : f m ≤ q * m := by
      dsimp only [f]
      have hmul : q * m = q * (m - 1) + q := by
        have hm1 : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm1]
        ring
      omega
    have hm1_pos : 0 < m - 1 := by omega
    have hq_mul_pos : 0 < q * (m - 1) := Nat.mul_pos hq hm1_pos
    refine ⟨⟨by dsimp only [f]; omega, le_trans hf_le hqm⟩, ?_⟩
    dsimp only [f]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · intro _ _ _; positivity

/-- **Exact Logarithmic Equidistribution of Arithmetic Progressions**:
for every `q ≥ 1` and `r < q`, the logarithmic density of `{n | n % q = r}` converges
exactly to `1 / q`. -/
theorem logDensity_mod_eq {q r : ℕ} (hq : 0 < q) (hr : r < q) :
    Filter.Tendsto (fun N : ℕ => logWeight (fun n => n % q = r) N / harmonicSum N)
      Filter.atTop (nhds (1 / (q : ℝ))) := by
  by_cases hr0 : r = 0
  · subst hr0
    have hcongr : ∀ N, logWeight (fun n => n % q = 0) N / harmonicSum N =
        (1 / (q : ℝ)) * (harmonicSum (N / q) / harmonicSum N) := by
      intro N
      rw [logWeight_mod_zero q N hq]
      ring
    simp_rw [hcongr]
    simpa using (harmonicSum_div_ratio_tendsto_one hq).const_mul (1 / (q : ℝ))
  · have hr_pos : 0 < r := by omega
    have hlow : Filter.Tendsto
        (fun N : ℕ => (1 / (q : ℝ)) * (harmonicSum (N / q) / harmonicSum N) -
          (1 / (q : ℝ)) * (1 / harmonicSum N))
        Filter.atTop (nhds (1 / (q : ℝ))) := by
      have h1 := (harmonicSum_div_ratio_tendsto_one hq).const_mul (1 / (q : ℝ))
      have h2 := (tendsto_const_nhds (x := (1 : ℝ)).div_atTop harmonicSum_tendsto_atTop).const_mul
        (1 / (q : ℝ))
      simpa using h1.sub h2
    have hhigh : Filter.Tendsto
        (fun N : ℕ => 1 / harmonicSum N + (1 / (q : ℝ)))
        Filter.atTop (nhds (1 / (q : ℝ))) := by
      have h1 := tendsto_const_nhds (x := (1 : ℝ)).div_atTop harmonicSum_tendsto_atTop
      simpa using h1.add (tendsto_const_nhds (x := 1 / (q : ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop q] with N hN
      have hHN_pos : 0 < harmonicSum N := harmonicSum_pos (le_trans hq hN)
      have hge := logWeight_mod_ge hq hr hN
      have hdiv := div_le_div_of_nonneg_right hge (le_of_lt hHN_pos)
      have hrew : (1 / (q : ℝ)) * (harmonicSum (N / q) - 1) / harmonicSum N =
          (1 / (q : ℝ)) * (harmonicSum (N / q) / harmonicSum N) -
            (1 / (q : ℝ)) * (1 / harmonicSum N) := by ring
      rwa [hrew] at hdiv
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN
      have hle := logWeight_mod_le hq hr_pos hr N
      have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hHN_pos)
      have hrew : (1 + (1 / (q : ℝ)) * harmonicSum N) / harmonicSum N =
          1 / harmonicSum N + 1 / (q : ℝ) := by
        field_simp [ne_of_gt hHN_pos]
      rwa [hrew] at hdiv

/-- Exact logarithmic density of the odd integers is `1 / 2`. -/
theorem logDensity_odd :
    Filter.Tendsto (fun N : ℕ => logWeight Odd N / harmonicSum N)
      Filter.atTop (nhds (1 / 2)) := by
  have heq : Odd = (fun n : ℕ => n % 2 = 1) := funext fun n => propext Nat.odd_iff
  rw [heq]
  simpa using logDensity_mod_eq (q := 2) (r := 1) (by omega) (by omega)

/-! ### Exact 2-Adic Cylinder Characterization of `syracuseVals` -/

/-- Every odd integer has `1 ≤ syracuseVal n`. -/
theorem syracuseVal_pos_of_odd {n : ℕ} (hodd : Odd n) : 1 ≤ syracuseVal n := by
  unfold syracuseVal
  have hn_mod : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hne : 3 * n + 1 ≠ 0 := by omega
  have hev : (3 * n + 1) % 2 = 0 := by omega
  rw [twoVal_even hne hev]
  omega

/-- Every entry of `syracuseVals k n` is `≥ 1` whenever `Odd n`. -/
theorem syracuseVals_pos_of_odd {k n : ℕ} (hodd : Odd n) :
    ∀ a ∈ syracuseVals k n, 1 ≤ a := by
  induction k generalizing n with
  | zero => simp [syracuseVals]
  | succ k ih =>
    intro a ha
    simp only [syracuseVals, List.mem_cons] at ha
    rcases ha with rfl | hrest
    · exact syracuseVal_pos_of_odd hodd
    · exact ih (Nat.odd_iff.mpr (syracuseStep_mod_two n)) a hrest

theorem syracuseVals_length (k n : ℕ) : (syracuseVals k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [syracuseVals, ih]

/-- **Exact 2-Adic Cylinder Theorem for Syracuse Valuation Prefixes**:
for any valuation list `as : List ℕ` with all entries `≥ 1`, there exists a unique odd residue
`u < 2 ^ (1 + as.sum)` such that for every `n : ℕ`,
`(Odd n ∧ syracuseVals as.length n = as) ↔ n % 2 ^ (1 + as.sum) = u`. -/
theorem exists_unique_mod_of_syracuseVals (as : List ℕ) (hpos : ∀ a ∈ as, 1 ≤ a) :
    ∃ u < 2 ^ (1 + as.sum), u % 2 = 1 ∧
      ∀ n : ℕ, (Odd n ∧ syracuseVals as.length n = as) ↔ n % 2 ^ (1 + as.sum) = u := by
  induction as with
  | nil =>
    refine ⟨1, by decide, rfl, fun n => ?_⟩
    simp only [List.length_nil, syracuseVals, and_true, List.sum_nil, add_zero, pow_one]
    exact Nat.odd_iff
  | cons a rest ih =>
    have ha1 : 1 ≤ a := hpos a (by simp)
    have hrest_pos : ∀ b ∈ rest, 1 ≤ b := fun b hb => hpos b (by simp [hb])
    rcases ih hrest_pos with ⟨u', hu'_lt, hu'_odd, hu'_iff⟩
    set T := 1 + rest.sum
    set E := a + T
    have hE_eq : 1 + (a :: rest).sum = E := by simp [E, T]; ring
    rw [hE_eq]
    have : NeZero (2 ^ E) := ⟨by positivity⟩
    have hcop3 : Nat.Coprime 3 (2 ^ E) := (by decide : Nat.Coprime 3 2).pow_right E
    let u3 : (ZMod (2 ^ E))ˣ := ZMod.unitOfCoprime 3 hcop3
    have hu3_val : (u3 : ZMod (2 ^ E)) = (3 : ZMod (2 ^ E)) := ZMod.coe_unitOfCoprime 3 hcop3
    let uZ : ZMod (2 ^ E) := ((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) * (((2 ^ a * u' : ℕ) : ZMod (2 ^ E)) - 1)
    let u : ℕ := uZ.val
    have hu_lt : u < 2 ^ E := ZMod.val_lt uZ
    have h3u : (3 : ZMod (2 ^ E)) * (u : ZMod (2 ^ E)) + 1 = ((2 ^ a * u' : ℕ) : ZMod (2 ^ E)) := by
      have hu_cast : (u : ZMod (2 ^ E)) = uZ := ZMod.natCast_zmod_val uZ
      rw [hu_cast]
      dsimp only [uZ]
      rw [← hu3_val, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      ring
    have h2au'_lt : 2 ^ a * u' < 2 ^ E := by
      calc
        2 ^ a * u' < 2 ^ a * 2 ^ T := Nat.mul_lt_mul_of_pos_left hu'_lt (Nat.two_pow_pos a)
        _ = 2 ^ E := (pow_add 2 a T).symm
    have hcong : ∀ n : ℕ, n % 2 ^ E = u ↔ (3 * n + 1) % 2 ^ E = 2 ^ a * u' := by
      intro n
      have h1 : n % 2 ^ E = u ↔ (n : ZMod (2 ^ E)) = (u : ZMod (2 ^ E)) := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hu_lt]
      have h2 : (n : ZMod (2 ^ E)) = (u : ZMod (2 ^ E)) ↔
          ((3 * n + 1 : ℕ) : ZMod (2 ^ E)) = ((2 ^ a * u' : ℕ) : ZMod (2 ^ E)) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← h3u]
        constructor
        · intro h; rw [h]
        · intro h
          have hmul : (u3 : ZMod (2 ^ E)) * (n : ZMod (2 ^ E)) =
              (u3 : ZMod (2 ^ E)) * (u : ZMod (2 ^ E)) := by
            rw [hu3_val]; exact add_right_cancel h
          have hinv := congrArg (fun z => ((u3⁻¹ : (ZMod (2 ^ E))ˣ) : ZMod (2 ^ E)) * z) hmul
          simpa [← mul_assoc, ← Units.val_mul] using hinv
      have h3 : ((3 * n + 1 : ℕ) : ZMod (2 ^ E)) = ((2 ^ a * u' : ℕ) : ZMod (2 ^ E)) ↔
          (3 * n + 1) % 2 ^ E = 2 ^ a * u' := by
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h2au'_lt]
      exact h1.trans (h2.trans h3)
    have hmain : ∀ n : ℕ,
        (Odd n ∧ syracuseVals (a :: rest).length n = a :: rest) ↔ n % 2 ^ E = u := by
      intro n
      rw [hcong n]
      simp only [List.length_cons, syracuseVals, List.cons.injEq]
      constructor
      · rintro ⟨_, hval, hrest_eq⟩
        have hy_odd : Odd (syracuseStep n) := Nat.odd_iff.mpr (syracuseStep_mod_two n)
        have hy_mod : syracuseStep n % 2 ^ T = u' := (hu'_iff (syracuseStep n)).mp ⟨hy_odd, hrest_eq⟩
        have hdm := Nat.div_add_mod (syracuseStep n) (2 ^ T)
        rw [hy_mod] at hdm
        have hmul := syracuseVal_mul_syracuseStep n
        rw [hval, ← hdm, mul_add, ← mul_assoc, ← pow_add] at hmul
        have h3eq : 3 * n + 1 = 2 ^ E * (syracuseStep n / 2 ^ T) + 2 ^ a * u' := by
          simpa [E, mul_comm] using hmul.symm
        rw [h3eq, Nat.mul_add_mod, Nat.mod_eq_of_lt h2au'_lt]
      · intro hmod
        set q := (3 * n + 1) / 2 ^ E
        have hdm : 3 * n + 1 = 2 ^ E * q + 2 ^ a * u' := by
          have h := Nat.div_add_mod (3 * n + 1) (2 ^ E)
          rw [hmod] at h
          exact h.symm
        have hfac : 3 * n + 1 = 2 ^ a * (2 ^ T * q + u') := by
          rw [hdm, show E = a + T from rfl, pow_add]; ring
        have h2T_even : 2 ∣ 2 ^ T := dvd_pow_self 2 (by omega)
        have hy_odd_mod : (2 ^ T * q + u') % 2 = 1 := by
          rcases h2T_even with ⟨t, ht⟩
          have heq : 2 ^ T * q + u' = 2 * (t * q) + u' := by rw [ht]; ring
          rw [heq]; omega
        have h3n1_even : (3 * n + 1) % 2 = 0 := by
          rw [hfac]
          have h2a : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
          rcases h2a with ⟨t, ht⟩
          have heq : 2 ^ a * (2 ^ T * q + u') = 2 * (t * (2 ^ T * q + u')) := by rw [ht]; ring
          rw [heq]; omega
        have hn_odd : Odd n := Nat.odd_iff.mpr (by omega)
        have hval : syracuseVal n = a := by
          unfold syracuseVal
          rw [hfac]
          exact twoVal_mul_pow_two_odd' hy_odd_mod
        have hstep : syracuseStep n = 2 ^ T * q + u' := by
          unfold syracuseStep
          rw [hfac]
          exact stripTwos_mul_pow_two_odd' hy_odd_mod
        have hstep_mod : syracuseStep n % 2 ^ T = u' := by
          rw [hstep, Nat.mul_add_mod, Nat.mod_eq_of_lt hu'_lt]
        have hrest_eq : syracuseVals rest.length (syracuseStep n) = rest :=
          ((hu'_iff (syracuseStep n)).mpr hstep_mod).2
        exact ⟨hn_odd, hval, hrest_eq⟩
    have hu_odd : u % 2 = 1 := by
      have hu_self : u % 2 ^ E = u := Nat.mod_eq_of_lt hu_lt
      exact Nat.odd_iff.mp ((hmain u).mpr hu_self).1
    exact ⟨u, hu_lt, hu_odd, hmain⟩

/-- Exact logarithmic density of every positive Syracuse valuation cylinder `{n | Odd n ∧ syracuseVals k n = as}`
equals `(1 / 2) * (1 / 2 ^ as.sum)`. -/
theorem logDensity_syracuseVals (as : List ℕ) (hpos : ∀ a ∈ as, 1 ≤ a) :
    Filter.Tendsto
      (fun N : ℕ => logWeight (fun n => Odd n ∧ syracuseVals as.length n = as) N / harmonicSum N)
      Filter.atTop (nhds ((1 / 2 : ℝ) * (1 / ((2 : ℝ) ^ as.sum)))) := by
  rcases exists_unique_mod_of_syracuseVals as hpos with ⟨u, hu_lt, _, hu_iff⟩
  have heq : (fun n => Odd n ∧ syracuseVals as.length n = as) =
      (fun n => n % 2 ^ (1 + as.sum) = u) :=
    funext fun n => propext (hu_iff n)
  rw [heq]
  have hlim := logDensity_mod_eq (q := 2 ^ (1 + as.sum)) (r := u) (Nat.two_pow_pos _) hu_lt
  have hval : (1 : ℝ) / ((2 ^ (1 + as.sum) : ℕ) : ℝ) = (1 / 2 : ℝ) * (1 / ((2 : ℝ) ^ as.sum)) := by
    push_cast
    rw [pow_add, pow_one]
    ring
  rwa [hval] at hlim

/-! ### Euler Periodicity of `2` Modulo `3^m` and Finite-Truncation Kernel Factorization -/

private theorem two_pow_syrPeriod_mod_three_pow :
    ∀ m : ℕ, 1 ≤ m → 2 ^ syrPeriod m % 3 ^ m = 1 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hper : syrPeriod (m + 1) = 3 * syrPeriod m := by
      unfold syrPeriod
      have h1 : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [h1, pow_succ]
      ring
    set x := 2 ^ syrPeriod m
    set c := x / 3 ^ m
    have hx : x = 3 ^ m * c + 1 := by
      have h := Nat.div_add_mod x (3 ^ m)
      rw [ih] at h
      exact h.symm
    have hx3 : x ^ 3 = 3 ^ (m + 1) * (c + 3 ^ m * c ^ 2 + 3 ^ (2 * m - 1) * c ^ 3) + 1 := by
      have h2m : 3 ^ (m + 1) * 3 ^ (2 * m - 1) = (3 ^ m) ^ 3 := by
        rw [← pow_add, ← pow_mul]
        congr 1
        omega
      have h2m2 : 3 ^ (m + 1) * 3 ^ m = 3 * (3 ^ m) ^ 2 := by
        rw [pow_succ, pow_two]; ring
      rw [hx]
      calc
        (3 ^ m * c + 1) ^ 3 = (3 ^ m) ^ 3 * c ^ 3 + 3 * (3 ^ m) ^ 2 * c ^ 2 + 3 * 3 ^ m * c + 1 := by
          ring
        _ = 3 ^ (m + 1) * 3 ^ (2 * m - 1) * c ^ 3 + 3 ^ (m + 1) * 3 ^ m * c ^ 2 +
              3 ^ (m + 1) * c + 1 := by
          rw [h2m, h2m2, pow_succ]; ring
        _ = 3 ^ (m + 1) * (c + 3 ^ m * c ^ 2 + 3 ^ (2 * m - 1) * c ^ 3) + 1 := by ring
    have hpow : 2 ^ syrPeriod (m + 1) = x ^ 3 := by
      rw [hper, mul_comm, pow_mul]
    rw [hpow, hx3, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by
      have : 3 ^ 1 ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega)

theorem inv2ModThreePow_pow_syrPeriod {m : ℕ} (hm : 1 ≤ m) :
    inv2ModThreePow m ^ syrPeriod m = 1 := by
  have h2 : (2 : ZMod (3 ^ m)) ^ syrPeriod m = 1 := by
    have hnat := two_pow_syrPeriod_mod_three_pow m hm
    have hcast : ((2 ^ syrPeriod m : ℕ) : ZMod (3 ^ m)) = ((1 : ℕ) : ZMod (3 ^ m)) := by
      have hsub : 3 ^ m ∣ 2 ^ syrPeriod m - 1 := by
        have hdm := Nat.div_add_mod (2 ^ syrPeriod m) (3 ^ m)
        rw [hnat] at hdm
        exact ⟨2 ^ syrPeriod m / 3 ^ m, by omega⟩
      have h1 : 1 ≤ 2 ^ syrPeriod m := Nat.one_le_two_pow
      have h0 : ((2 ^ syrPeriod m - 1 : ℕ) : ZMod (3 ^ m)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hsub
      rw [Nat.cast_sub h1] at h0
      exact sub_eq_zero.mp h0
    simpa using hcast
  calc
    inv2ModThreePow m ^ syrPeriod m
        = 1 * inv2ModThreePow m ^ syrPeriod m := (one_mul _).symm
    _ = (2 : ZMod (3 ^ m)) ^ syrPeriod m * inv2ModThreePow m ^ syrPeriod m := by rw [h2]
    _ = ((2 : ZMod (3 ^ m)) * inv2ModThreePow m) ^ syrPeriod m := (mul_pow _ _ _).symm
    _ = 1 := by rw [two_mul_inv2ModThreePow, one_pow]

theorem syrMod_add_mul_syrPeriod {m : ℕ} (hm : 1 ≤ m) (q a : ℕ) (x : ZMod (3 ^ m)) :
    syrMod m (q * syrPeriod m + a) x = syrMod m a x := by
  unfold syrMod
  rw [pow_add, mul_comm q (syrPeriod m), pow_mul, inv2ModThreePow_pow_syrPeriod hm, one_pow, one_mul]

private theorem geom_block_sum {P Q : ℕ} (hP : 0 < P) (j : Fin P) :
    ∑ q : Fin Q, (1 : ℝ) / ((2 : ℝ) ^ (q.val * P + j.val + 1)) =
      (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) * geomWeight P j := by
  unfold geomWeight
  have h2P_gt1 : (1 : ℝ) < (2 : ℝ) ^ P := by
    have : 2 ^ 1 ≤ 2 ^ P := Nat.pow_le_pow_right (by omega) hP
    have hR : (2 : ℝ) ≤ (2 : ℝ) ^ P := by exact_mod_cast this
    linarith
  have hden_ne : ((2 ^ P - 1 : ℕ) : ℝ) ≠ 0 := by
    have h1 : 1 ≤ 2 ^ P := Nat.one_le_two_pow
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    linarith
  have hden_eq : ((2 ^ P - 1 : ℕ) : ℝ) = (2 : ℝ) ^ P - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have h2QP_ne : (2 : ℝ) ^ (Q * P) ≠ 0 := by positivity
  have hgeom :
      ∑ q : Fin Q, (1 : ℝ) / ((2 : ℝ) ^ (q.val * P)) =
        (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) / (1 - (1 : ℝ) / ((2 : ℝ) ^ P)) := by
    have hr_ne : (1 : ℝ) / ((2 : ℝ) ^ P) ≠ 1 := by
      intro h
      have := (div_eq_one_iff_eq (by positivity : (2 : ℝ) ^ P ≠ 0)).mp h
      linarith
    have hsum :
        ∑ q : Fin Q, ((1 : ℝ) / ((2 : ℝ) ^ P)) ^ q.val =
          (1 - ((1 : ℝ) / ((2 : ℝ) ^ P)) ^ Q) / (1 - (1 : ℝ) / ((2 : ℝ) ^ P)) := by
      rw [Fin.sum_univ_eq_sum_range (fun q => ((1 : ℝ) / ((2 : ℝ) ^ P)) ^ q) Q]
      have hg := geom_sum_mul ((1 : ℝ) / ((2 : ℝ) ^ P)) Q
      have hne : (1 : ℝ) - (1 : ℝ) / ((2 : ℝ) ^ P) ≠ 0 := sub_ne_zero.mpr hr_ne.symm
      rw [eq_div_iff hne]
      linarith
    have hlhs :
        ∑ q : Fin Q, (1 : ℝ) / ((2 : ℝ) ^ (q.val * P)) =
          ∑ q : Fin Q, ((1 : ℝ) / ((2 : ℝ) ^ P)) ^ q.val := by
      apply Finset.sum_congr rfl
      intro q _
      rw [one_div_pow, ← pow_mul, mul_comm P q.val]
    have hrhs : ((1 : ℝ) / ((2 : ℝ) ^ P)) ^ Q = (1 : ℝ) / ((2 : ℝ) ^ (Q * P)) := by
      rw [one_div_pow, ← pow_mul, mul_comm P Q]
    rw [hlhs, hsum, hrhs]
  have hfactor :
      ∑ q : Fin Q, (1 : ℝ) / ((2 : ℝ) ^ (q.val * P + j.val + 1)) =
        ((1 : ℝ) / ((2 : ℝ) ^ (j.val + 1))) * ∑ q : Fin Q, (1 : ℝ) / ((2 : ℝ) ^ (q.val * P)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [show q.val * P + j.val + 1 = q.val * P + (j.val + 1) by omega, pow_add]
    ring
  rw [hfactor, hgeom, hden_eq]
  have hj_cast : ((2 ^ (P - 1 - j.val) : ℕ) : ℝ) * (2 : ℝ) ^ (j.val + 1) = (2 : ℝ) ^ P := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    congr 1
    have := j.isLt
    omega
  have h2j_ne : (2 : ℝ) ^ (j.val + 1) ≠ 0 := by positivity
  have h2P_ne : (2 : ℝ) ^ P ≠ 0 := by positivity
  have h1m_ne : (2 : ℝ) ^ P - 1 ≠ 0 := by linarith
  have h1d_ne : (1 : ℝ) - 1 / (2 : ℝ) ^ P ≠ 0 := by
    intro h
    have : (1 : ℝ) / (2 : ℝ) ^ P = 1 := by linarith
    have := (div_eq_one_iff_eq h2P_ne).mp this
    linarith
  field_simp [h2j_ne, h2P_ne, h1m_ne, h1d_ne, h2QP_ne]
  rw [← hj_cast]
  ring

/-- Exact finite-truncation factorization relating bounded-valuation tuples in `[1, Q * syrPeriod m]^k`
directly to Tao's `k`-step Markov kernel `syrKernel m k x r`! -/
theorem sum_bounded_tuples_eq_syrKernel {m : ℕ} (hm : 1 ≤ m) (Q k : ℕ) (x r : ZMod (3 ^ m)) :
    ∑ t : Fin k → Fin (Q * syrPeriod m),
      (if syrWalkMod m (List.ofFn (fun i => (t i).val + 1)) x = r then
         (1 : ℝ) / ((2 : ℝ) ^ (List.ofFn (fun i => (t i).val + 1)).sum)
       else 0)
      = (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * syrPeriod m))) ^ k * syrKernel m k x r := by
  set P := syrPeriod m
  have hP_pos : 0 < P := by unfold P syrPeriod; positivity
  induction k generalizing x with
  | zero =>
    simp [syrWalkMod, syrKernel]
  | succ k ih =>
    let e : Fin (Q * P) × (Fin k → Fin (Q * P)) ≃ (Fin (k + 1) → Fin (Q * P)) :=
      Fin.consEquiv (fun _ : Fin (k + 1) => Fin (Q * P))
    rw [← Fintype.sum_equiv e
      (fun p => if syrWalkMod m (List.ofFn (fun i => (e p i).val + 1)) x = r then
        (1 : ℝ) / ((2 : ℝ) ^ (List.ofFn (fun i => (e p i).val + 1)).sum) else 0)
      (fun t => if syrWalkMod m (List.ofFn (fun i => (t i).val + 1)) x = r then
        (1 : ℝ) / ((2 : ℝ) ^ (List.ofFn (fun i => (t i).val + 1)).sum) else 0)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hsplit_inner : ∀ a₀ : Fin (Q * P),
        ∑ t' : Fin k → Fin (Q * P),
          (if syrWalkMod m (List.ofFn (fun i => (e (a₀, t') i).val + 1)) x = r then
            (1 : ℝ) / ((2 : ℝ) ^ (List.ofFn (fun i => (e (a₀, t') i).val + 1)).sum) else 0) =
        ((1 : ℝ) / ((2 : ℝ) ^ (a₀.val + 1))) *
          ((1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) ^ k *
            syrKernel m k (syrMod m (a₀.val + 1) x) r) := by
      intro a₀
      rw [← ih (syrMod m (a₀.val + 1) x), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t' _
      have hlist : List.ofFn (fun i => (e (a₀, t') i).val + 1) =
          (a₀.val + 1) :: List.ofFn (fun i => (t' i).val + 1) := by
        rw [List.ofFn_succ]
        rfl
      rw [hlist, syrWalkMod, List.sum_cons, pow_add]
      split_ifs <;> ring
    simp_rw [hsplit_inner]
    -- Split `a₀ : Fin (Q * P)` into `(q : Fin Q, j : Fin P)` via `finProdFinEquiv`.
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun p : Fin Q × Fin P =>
        ((1 : ℝ) / ((2 : ℝ) ^ (p.1.val * P + p.2.val + 1))) *
          ((1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) ^ k *
            syrKernel m k (syrMod m (p.1.val * P + p.2.val + 1) x) r))
      (fun a₀ : Fin (Q * P) =>
        ((1 : ℝ) / ((2 : ℝ) ^ (a₀.val + 1))) *
          ((1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) ^ k *
            syrKernel m k (syrMod m (a₀.val + 1) x) r))
      (fun p => by
        have hv : (finProdFinEquiv p).val = p.1.val * P + p.2.val := by
          simp [finProdFinEquiv, mul_comm, add_comm]
        simp only [hv])]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hper_j : ∀ j : Fin P,
        ∑ q : Fin Q,
          ((1 : ℝ) / ((2 : ℝ) ^ (q.val * P + j.val + 1))) *
            ((1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) ^ k *
              syrKernel m k (syrMod m (q.val * P + j.val + 1) x) r) =
        (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) ^ (k + 1) *
          (geomWeight P j * syrKernel m k (syrMod m (j.val + 1) x) r) := by
      intro j
      have hmod : ∀ q : Fin Q,
          syrMod m (q.val * P + j.val + 1) x = syrMod m (j.val + 1) x := by
        intro q
        rw [show q.val * P + j.val + 1 = q.val * P + (j.val + 1) by omega]
        exact syrMod_add_mul_syrPeriod hm q.val (j.val + 1) x
      simp_rw [hmod]
      rw [← Finset.sum_mul, geom_block_sum hP_pos j, pow_succ]
      ring
    simp_rw [hper_j]
    rw [← Finset.mul_sum]
    rfl

private theorem syrKernel_eq_syrMeasure_of_le (m k : ℕ) (hk : m ≤ k) (r : ZMod (3 ^ m)) :
    syrKernel m k 0 r = syrMeasure m r := by
  let δ : ZMod (3 ^ m) → ℝ := fun x => if x = 0 then 1 else 0
  have hsum : ∑ x : ZMod (3 ^ m), δ x = 1 := by simp [δ]
  have h1 := congrFun (syrMarkov_iter_eq_syrMeasure m k hk δ hsum) r
  rw [syrMarkov_iter_eq_sum_kernel] at h1
  simpa [δ] using h1

private theorem logWeight_finset_disjoint_sum {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n, ¬ (P i n ∧ P j n)) (N : ℕ) :
    logWeight (fun n => ∃ i ∈ s, P i n) N = ∑ i ∈ s, logWeight (P i) N := by
  induction s using Finset.induction_on with
  | empty =>
    simp [logWeight]
  | insert a s ha ih =>
    have hdisj_sub : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n, ¬ (P i n ∧ P j n) :=
      fun i hi j hj hne n =>
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne n
    rw [Finset.sum_insert ha, ← ih hdisj_sub]
    unfold logWeight
    have hfilt :
        (Finset.Icc 1 N).filter (fun n => ∃ i ∈ insert a s, P i n) =
          (Finset.Icc 1 N).filter (P a) ∪ (Finset.Icc 1 N).filter (fun n => ∃ i ∈ s, P i n) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro ⟨hn, i, rfl | his, hi⟩
        · exact Or.inl ⟨hn, hi⟩
        · exact Or.inr ⟨hn, i, his, hi⟩
      · rintro (⟨hn, ha'⟩ | ⟨hn, i, his, hi⟩)
        · exact ⟨hn, a, Or.inl rfl, ha'⟩
        · exact ⟨hn, i, Or.inr his, hi⟩
    have hdisj_f : Disjoint ((Finset.Icc 1 N).filter (P a))
        ((Finset.Icc 1 N).filter (fun n => ∃ i ∈ s, P i n)) := by
      rw [Finset.disjoint_left]
      intro n hna hns
      simp only [Finset.mem_filter] at hna hns
      rcases hns.2 with ⟨i, his, hni⟩
      have hne : a ≠ i := fun h => ha (h ▸ his)
      exact hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem his) hne n ⟨hna.2, hni⟩
    have hsum_u := Finset.sum_union (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) hdisj_f
    rw [← hfilt] at hsum_u
    have hL : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∃ i ∈ insert a s, P i n), (1 : ℝ) / (n : ℝ) =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∃ i ∈ insert a s, P i n), (1 : ℝ) / (n : ℝ) := rfl
    exact (Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)).trans
      (hsum_u.trans (congrArg₂ (· + ·)
        (Finset.sum_congr (by ext x; simp) (fun _ _ => rfl))
        (Finset.sum_congr (by ext x; simp) (fun _ _ => rfl))))

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → ℕ → ℝ} {L : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (L i))) :
    Filter.Tendsto (fun N => ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, L i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem logDensity_bounded_syracuse_residue {m k Q : ℕ} (hm : 1 ≤ m) (hk : m ≤ k)
    (r : ZMod (3 ^ m)) :
    Filter.Tendsto
      (fun N : ℕ =>
        logWeight
          (fun n => Odd n ∧ (∀ a ∈ syracuseVals k n, a ≤ Q * syrPeriod m) ∧
            (syracuseIter k n : ZMod (3 ^ m)) = r) N / harmonicSum N)
      Filter.atTop
      (nhds ((1 / 2 : ℝ) * (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * syrPeriod m))) ^ k * syrMeasure m r)) := by
  set B := Q * syrPeriod m
  let pred : (Fin k → Fin B) → ℕ → Prop :=
    fun t n => Odd n ∧ syracuseVals k n = List.ofFn (fun i => (t i).val + 1)
  let S_r : Finset (Fin k → Fin B) :=
    Finset.univ.filter (fun t => syrWalkMod m (List.ofFn (fun i => (t i).val + 1)) 0 = r)
  have heq_pred :
      (fun n => Odd n ∧ (∀ a ∈ syracuseVals k n, a ≤ B) ∧ (syracuseIter k n : ZMod (3 ^ m)) = r) =
      (fun n => ∃ t ∈ S_r, pred t n) := by
    funext n
    apply propext
    constructor
    · rintro ⟨hodd, hle, hres⟩
      have hlen : (syracuseVals k n).length = k := syracuseVals_length k n
      have hpos := syracuseVals_pos_of_odd (k := k) hodd
      let t : Fin k → Fin B := fun i =>
        ⟨(syracuseVals k n)[i.val]'(by omega) - 1, by
          have hmem : (syracuseVals k n)[i.val]'(by omega) ∈ syracuseVals k n :=
            List.getElem_mem _
          have h1 := hpos _ hmem
          have h2 := hle _ hmem
          omega⟩
      have hlist : List.ofFn (fun i => (t i).val + 1) = syracuseVals k n := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 hi2
          simp only [List.getElem_ofFn, t]
          have hmem : (syracuseVals k n)[i]'hi2 ∈ syracuseVals k n := List.getElem_mem _
          have h1 := hpos _ hmem
          omega
      refine ⟨t, ?_, hodd, hlist.symm⟩
      simp only [S_r, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hlist]
      have hreal := syrWalkMod_realizes_syracuseIter m k n
      rw [syrWalkMod_indep_of_le_length m (syracuseVals k n) (by rw [hlen]; exact hk)
        (n : ZMod (3 ^ m)) 0] at hreal
      rw [← hreal, hres]
    · rintro ⟨t, ht, hodd, hlist⟩
      simp only [S_r, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨hodd, ?_, ?_⟩
      · intro a ha
        rw [hlist] at ha
        rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
        have := (t i).isLt
        omega
      · rw [syrWalkMod_realizes_syracuseIter m k n,
          syrWalkMod_indep_of_le_length m (syracuseVals k n)
            (by rw [syracuseVals_length]; exact hk) (n : ZMod (3 ^ m)) 0,
          hlist, ht]
  have hdisj : ∀ t₁ ∈ S_r, ∀ t₂ ∈ S_r, t₁ ≠ t₂ → ∀ n, ¬ (pred t₁ n ∧ pred t₂ n) := by
    intro t₁ _ t₂ _ hne n ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    have hlist : List.ofFn (fun i => (t₁ i).val + 1) = List.ofFn (fun i => (t₂ i).val + 1) :=
      h1.symm.trans h2
    apply hne
    funext i
    have hget := congrArg (fun l => l[i.val]?) hlist
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hget
    have hi_eq : (⟨i.val, i.isLt⟩ : Fin k) = i := Fin.eta i i.isLt
    rw [hi_eq] at hget
    exact Fin.ext (by omega)
  have hlw_sum : ∀ N,
      logWeight
        (fun n => Odd n ∧ (∀ a ∈ syracuseVals k n, a ≤ B) ∧ (syracuseIter k n : ZMod (3 ^ m)) = r) N /
          harmonicSum N =
      ∑ t ∈ S_r, logWeight (pred t) N / harmonicSum N := by
    intro N
    rw [heq_pred, logWeight_finset_disjoint_sum S_r pred hdisj N, Finset.sum_div]
  simp_rw [hlw_sum]
  have hterm_lim : ∀ t ∈ S_r,
      Filter.Tendsto (fun N => logWeight (pred t) N / harmonicSum N) Filter.atTop
        (nhds ((1 / 2 : ℝ) * (1 / ((2 : ℝ) ^ (List.ofFn (fun i => (t i).val + 1)).sum)))) := by
    intro t _
    have hpos_t : ∀ a ∈ List.ofFn (fun i => (t i).val + 1), 1 ≤ a := by
      intro a ha
      rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
      omega
    have hlim := logDensity_syracuseVals (List.ofFn (fun i => (t i).val + 1)) hpos_t
    simpa [pred, List.length_ofFn] using hlim
  have hsum_lim := tendsto_finset_sum_real S_r hterm_lim
  have hval_sum :
      ∑ t ∈ S_r, (1 / 2 : ℝ) * (1 / ((2 : ℝ) ^ (List.ofFn (fun i => (t i).val + 1)).sum)) =
        (1 / 2 : ℝ) * (1 - (1 : ℝ) / ((2 : ℝ) ^ B)) ^ k * syrMeasure m r := by
    rw [← Finset.mul_sum]
    have hrew :
        ∑ t ∈ S_r, (1 : ℝ) / ((2 : ℝ) ^ (List.ofFn (fun i => (t i).val + 1)).sum) =
          ∑ t : Fin k → Fin B,
            (if syrWalkMod m (List.ofFn (fun i => (t i).val + 1)) 0 = r then
              (1 : ℝ) / ((2 : ℝ) ^ (List.ofFn (fun i => (t i).val + 1)).sum)
            else 0) := by
      rw [← Finset.sum_filter]
    rw [hrew, sum_bounded_tuples_eq_syrKernel hm Q k 0 r, syrKernel_eq_syrMeasure_of_le m k hk r]
    ring
  rwa [hval_sum] at hsum_lim

private theorem logDensity_bounded_syracuse_all {m k Q : ℕ} (hm : 1 ≤ m) (hk : m ≤ k) :
    Filter.Tendsto
      (fun N : ℕ =>
        logWeight (fun n => Odd n ∧ ∀ a ∈ syracuseVals k n, a ≤ Q * syrPeriod m) N /
          harmonicSum N)
      Filter.atTop
      (nhds ((1 / 2 : ℝ) * (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * syrPeriod m))) ^ k)) := by
  have heq :
      (fun n => Odd n ∧ ∀ a ∈ syracuseVals k n, a ≤ Q * syrPeriod m) =
      (fun n => ∃ r ∈ (Finset.univ : Finset (ZMod (3 ^ m))),
        Odd n ∧ (∀ a ∈ syracuseVals k n, a ≤ Q * syrPeriod m) ∧
          (syracuseIter k n : ZMod (3 ^ m)) = r) := by
    funext n
    apply propext
    constructor
    · rintro ⟨hodd, hle⟩
      exact ⟨(syracuseIter k n : ZMod (3 ^ m)), Finset.mem_univ _, hodd, hle, rfl⟩
    · rintro ⟨_, _, hodd, hle, _⟩
      exact ⟨hodd, hle⟩
  have hdisj : ∀ r₁ ∈ (Finset.univ : Finset (ZMod (3 ^ m))),
      ∀ r₂ ∈ (Finset.univ : Finset (ZMod (3 ^ m))), r₁ ≠ r₂ → ∀ n,
        ¬ ((Odd n ∧ (∀ a ∈ syracuseVals k n, a ≤ Q * syrPeriod m) ∧
              (syracuseIter k n : ZMod (3 ^ m)) = r₁) ∧
           (Odd n ∧ (∀ a ∈ syracuseVals k n, a ≤ Q * syrPeriod m) ∧
              (syracuseIter k n : ZMod (3 ^ m)) = r₂)) := by
    intro r₁ _ r₂ _ hne n ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩⟩
    exact hne (h1.symm.trans h2)
  have hsum_lw : ∀ N,
      logWeight (fun n => Odd n ∧ ∀ a ∈ syracuseVals k n, a ≤ Q * syrPeriod m) N / harmonicSum N =
      ∑ r : ZMod (3 ^ m),
        logWeight
          (fun n => Odd n ∧ (∀ a ∈ syracuseVals k n, a ≤ Q * syrPeriod m) ∧
            (syracuseIter k n : ZMod (3 ^ m)) = r) N / harmonicSum N := by
    intro N
    rw [heq, logWeight_finset_disjoint_sum _ _ hdisj N, Finset.sum_div]
  simp_rw [hsum_lw]
  have hlim := tendsto_finset_sum_real (Finset.univ : Finset (ZMod (3 ^ m)))
    (fun r _ => logDensity_bounded_syracuse_residue (Q := Q) hm hk r)
  have hval :
      ∑ r : ZMod (3 ^ m),
        (1 / 2 : ℝ) * (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * syrPeriod m))) ^ k * syrMeasure m r =
        (1 / 2 : ℝ) * (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * syrPeriod m))) ^ k := by
    rw [← Finset.mul_sum, syrMeasure_sum_eq_one, mul_one]
  rwa [hval] at hlim

private theorem pow_one_sub_inv_two_pow_tendsto_one (P k : ℕ) (hP : 0 < P) :
    Filter.Tendsto (fun Q : ℕ => (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) ^ k)
      Filter.atTop (nhds 1) := by
  have hpow_atTop : Filter.Tendsto (fun Q : ℕ => (2 : ℝ) ^ (Q * P)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨Q₀, hQ₀⟩ := exists_nat_gt B
    refine ⟨Q₀, fun Q hQ => ?_⟩
    have hlt : Q < 2 ^ (Q * P) := by
      calc
        Q < 2 ^ Q := Nat.lt_two_pow_self
        _ ≤ 2 ^ (Q * P) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right Q hP)
    have hR : (Q : ℝ) < (2 : ℝ) ^ (Q * P) := by exact_mod_cast hlt
    have hQ_R : (Q₀ : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hQ
    linarith
  have hinv : Filter.Tendsto (fun Q : ℕ => (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hpow_atTop
  have hsub : Filter.Tendsto (fun Q : ℕ => 1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  simpa using hsub.pow k

/-- **Exact Finite-Horizon Syracuse Residue Distribution Theorem**:
for every `m ≥ 1`, `k ≥ m`, and residue `r : ZMod (3^m)`, as `N → ∞`, the logarithmic density of
odd integers `n` with `(syracuseIter k n : ZMod (3^m)) = r` converges **exactly** to
`(1 / 2) * syrMeasure m r`. -/
theorem syracuseIter_mod_three_pow_logDensity {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k)
    (r : ZMod (3 ^ m)) :
    Filter.Tendsto
      (fun N : ℕ =>
        logWeight (fun n => Odd n ∧ (syracuseIter k n : ZMod (3 ^ m)) = r) N / harmonicSum N)
      Filter.atTop (nhds ((1 / 2 : ℝ) * syrMeasure m r)) := by
  set P := syrPeriod m
  have hP_pos : 0 < P := by unfold P syrPeriod; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hQ_lim := pow_one_sub_inv_two_pow_tendsto_one P k hP_pos
  rw [Metric.tendsto_atTop] at hQ_lim
  obtain ⟨Q, hQ⟩ := hQ_lim (ε / 2) (by linarith)
  have hQ_close : 1 - (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) ^ k < ε / 2 := by
    have hd := hQ Q le_rfl
    rw [Real.dist_eq] at hd
    have hle1 : (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) ^ k ≤ 1 :=
      pow_le_one₀ (by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (Q * P) := by
          have : 1 ≤ 2 ^ (Q * P) := Nat.one_le_two_pow
          exact_mod_cast this
        have : (1 : ℝ) / ((2 : ℝ) ^ (Q * P)) ≤ 1 := (div_le_one (by positivity)).mpr h1
        linarith)
        (by
          have : (0 : ℝ) ≤ (1 : ℝ) / ((2 : ℝ) ^ (Q * P)) := by positivity
          linarith)
    have habs : |(1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) ^ k - 1| =
        1 - (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) ^ k := by
      rw [abs_of_nonpos (by linarith)]; ring
    linarith
  set α : ℝ := (1 - (1 : ℝ) / ((2 : ℝ) ^ (Q * P))) ^ k
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (Q * P) := by
      have : 1 ≤ 2 ^ (Q * P) := Nat.one_le_two_pow
      exact_mod_cast this
    have hdiv_le : (1 : ℝ) / ((2 : ℝ) ^ (Q * P)) ≤ 1 := (div_le_one (by positivity)).mpr h1
    have hdiv_nn : (0 : ℝ) ≤ (1 : ℝ) / ((2 : ℝ) ^ (Q * P)) := by positivity
    exact pow_le_one₀ (by linarith) (by linarith)
  have hμ_le1 : syrMeasure m r ≤ 1 := by
    rw [← syrMeasure_sum_eq_one m]
    exact Finset.single_le_sum (fun y _ => syrMeasure_nonneg m y) (Finset.mem_univ r)
  have hμ_nn : 0 ≤ syrMeasure m r := syrMeasure_nonneg m r
  have hGood := logDensity_bounded_syracuse_residue (Q := Q) hm hk r
  have hAll := logDensity_bounded_syracuse_all (Q := Q) hm hk
  have hOdd := logDensity_odd
  -- Upper bound sequence: `good(N) + (odd(N) - all(N)) → (1/2) * α * μ + (1/2) * (1 - α)`.
  have hUp : Filter.Tendsto
      (fun N : ℕ =>
        logWeight
          (fun n => Odd n ∧ (∀ a ∈ syracuseVals k n, a ≤ Q * P) ∧
            (syracuseIter k n : ZMod (3 ^ m)) = r) N / harmonicSum N +
        (logWeight Odd N / harmonicSum N -
          logWeight (fun n => Odd n ∧ ∀ a ∈ syracuseVals k n, a ≤ Q * P) N / harmonicSum N))
      Filter.atTop (nhds ((1 / 2 : ℝ) * α * syrMeasure m r + (1 / 2 - (1 / 2 : ℝ) * α))) :=
    hGood.add (hOdd.sub hAll)
  rw [Metric.tendsto_atTop] at hGood hUp
  obtain ⟨N₁, hN₁⟩ := hGood (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hUp (ε / 2) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_pos : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hHN_pos : 0 < harmonicSum N := harmonicSum_pos hN_pos
  -- Pointwise sandwich on `logWeight`:
  -- `good(N) ≤ target(N) ≤ good(N) + (odd(N) - all(N))`.
  have hlow_pt :
      logWeight
        (fun n => Odd n ∧ (∀ a ∈ syracuseVals k n, a ≤ Q * P) ∧
          (syracuseIter k n : ZMod (3 ^ m)) = r) N / harmonicSum N ≤
      logWeight (fun n => Odd n ∧ (syracuseIter k n : ZMod (3 ^ m)) = r) N / harmonicSum N :=
    div_le_div_of_nonneg_right
      (logWeight_mono (fun _ _ ⟨hodd, _, hres⟩ => ⟨hodd, hres⟩) N) (le_of_lt hHN_pos)
  have hhigh_pt :
      logWeight (fun n => Odd n ∧ (syracuseIter k n : ZMod (3 ^ m)) = r) N / harmonicSum N ≤
      logWeight
        (fun n => Odd n ∧ (∀ a ∈ syracuseVals k n, a ≤ Q * P) ∧
          (syracuseIter k n : ZMod (3 ^ m)) = r) N / harmonicSum N +
      (logWeight Odd N / harmonicSum N -
        logWeight (fun n => Odd n ∧ ∀ a ∈ syracuseVals k n, a ≤ Q * P) N / harmonicSum N) := by
    rw [← sub_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hHN_pos)
    have hsplit_odd :
        logWeight Odd N =
          logWeight (fun n => Odd n ∧ ∀ a ∈ syracuseVals k n, a ≤ Q * P) N +
            logWeight (fun n => Odd n ∧ ¬ ∀ a ∈ syracuseVals k n, a ≤ Q * P) N := by
      unfold logWeight
      have h1 :=
        (Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 N).filter Odd)
          (fun n => ∀ a ∈ syracuseVals k n, a ≤ Q * P) (fun n : ℕ => (1 : ℝ) / (n : ℝ))).symm
      rw [Finset.filter_filter, Finset.filter_filter] at h1
      exact (Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)).trans
        (h1.trans (congrArg₂ (· + ·)
          (Finset.sum_congr (by ext x; simp) (fun _ _ => rfl))
          (Finset.sum_congr (by ext x; simp) (fun _ _ => rfl))))
    have hsub_tar :
        logWeight (fun n => Odd n ∧ (syracuseIter k n : ZMod (3 ^ m)) = r) N ≤
          logWeight
            (fun n => Odd n ∧ (∀ a ∈ syracuseVals k n, a ≤ Q * P) ∧
              (syracuseIter k n : ZMod (3 ^ m)) = r) N +
          logWeight (fun n => Odd n ∧ ¬ ∀ a ∈ syracuseVals k n, a ≤ Q * P) N := by
      refine le_trans (logWeight_mono (fun n _ ⟨hodd, hres⟩ => ?_) N) (logWeight_or_le _ _ N)
      by_cases hb : ∀ a ∈ syracuseVals k n, a ≤ Q * P
      · exact Or.inl ⟨hodd, hb, hres⟩
      · exact Or.inr ⟨hodd, hb⟩
    linarith
  have hd1 := hN₁ N hN1
  have hd2 := hN₂ N hN2
  rw [Real.dist_eq, abs_lt] at hd1 hd2
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hgap : (1 / 2 : ℝ) * (1 - α) * syrMeasure m r < ε / 2 := by nlinarith
    linarith
  · have hgap : (1 / 2 : ℝ) * (1 - α) * (1 - syrMeasure m r) < ε / 2 := by nlinarith
    linarith

/-- **Conditioned Exact Finite-Horizon Syracuse Residue Distribution Theorem**:
conditioned on odd `n`, the logarithmic density of `(syracuseIter k n : ZMod (3^m)) = r`
converges **exactly** to Tao's `3`-adic limiting measure `syrMeasure m r` for every `m ≥ 1`,
`k ≥ m`, and `r : ZMod (3^m)`. -/
theorem syracuseIter_mod_three_pow_cond_logDensity {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k)
    (r : ZMod (3 ^ m)) :
    Filter.Tendsto
      (fun N : ℕ =>
        logWeight (fun n => Odd n ∧ (syracuseIter k n : ZMod (3 ^ m)) = r) N / logWeight Odd N)
      Filter.atTop (nhds (syrMeasure m r)) := by
  have hdiv := (syracuseIter_mod_three_pow_logDensity hm hk r).div logDensity_odd (by norm_num)
  have hval : (1 / 2 : ℝ) * syrMeasure m r / (1 / 2) = syrMeasure m r := by ring
  rw [hval] at hdiv
  refine Filter.Tendsto.congr' ?_ hdiv
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hHN_ne : harmonicSum N ≠ 0 := ne_of_gt (harmonicSum_pos hN)
  dsimp only [Pi.div_apply]
  field_simp [hHN_ne]

end ExactSyracusePushforward

end
