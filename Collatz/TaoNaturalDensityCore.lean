module

public import Collatz.TaoProp114
public import Collatz.TaoProp117
public import Collatz.TaoTheorem11
public import Collatz.TaoDivergence

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Natural-Density Upgrade of Tao (2019/2022) — Core Pushforward & Corollaries (§§3–4)

This module formalizes the complete log-density-to-natural-density upgrade machinery and all
natural-density corollaries resolving Terence Tao (2019 / *Forum of Mathematics, Pi* 2022),
Remark 1.16, conditional on the single explicit sum-conditioned `3`-adic mixing hypothesis
`SyrCondMixingHyp` (which `Collatz.TaoSumCondMixing` proves unconditionally and
`Collatz.TaoNaturalDensity` discharges):

1. **Natural-Density Toolkit**: `natRatio`, `upperNatDensity`, `lowerNatDensity`, exact duality
   `lowerNatDensity_eq_one_sub_upperNatDensity_compl`, equivalence `hasNatDensityOne_iff_compl_zero`,
   and elementary harmonic-sum bound `harmonicSum_le_one_add_log`.
2. **Sum-Conditioned `3`-Adic Distribution & Interface**: `ndSumProb`, `ndSumWeight`,
   `ndCondMeasure`, `SyrCondMixingHyp`, Stars-and-Bars total mass, universal peak bound
   `ndSumProb_le_inv_sqrt`, and two-sided Chernoff tail `ndSumProb_two_sided_chernoff`.
3. **Exact Dyadic Pushforward & Scale Averaging (Lemmas 3.1–3.3)**:
   - `syr_atypical_sum_count_le`: `2`-adic cylinder tail on `dyadicOdd X`.
   - `syr_pushforward_dyadic_bound`: exact affine pushforward bound splitting `ndCondMeasure` into
     coarse fiber average `avg3` and fine oscillation `osc3`.
   - `syr_scale_average_le_logRatio`: `n`-averaged overlap bound reducing scale averages to
     `logRatio E X`.
4. **Dyadic Cover, Odd-to-All Lift & Master Metatheorem (Lemma 3.4 & Theorem 3)**:
   - `upperNatDensity_le_of_dyadic_Ioc` & `upperNatDensity_le_two_mul_of_stripTwos`.
   - `upperNatDensity_lt_of_upperLogDensity_lt_of_bounded_syr_inv_of_mixing` &
     `upperNatDensity_lt_of_upperLogDensity_lt_of_mixing`.
   - `hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant_of_mixing`.
5. **Tao Remark 1.16 & Arithmetic Progressions (Theorems 4.1–4.2)**:
   - `tao_remark_1_16_cutoff_natural_density_of_mixing`, `tao_remark_1_16_natural_density_of_mixing`,
     `tao_remark_1_16_natural_density_iter_of_mixing`, `tao_remark_1_16_natural_density_syracuse_of_mixing`, and
     `tao_natural_density_ap_of_mixing`.
6. **Natural-Density Upgrade of `Collatz.TaoDivergence` (Theorem 4.3)**:
   - Delayed, consecutive-window, and infinitely-often natural density `1` theorems.
   - Exact `HasLogDensityZero ↔ HasNatDensityZero` equivalences for `DivergentOrbit`,
     `¬ IsBoundedOrbit`, `¬ ReachesOne`, `ReachesNontrivialCycle`, and `BackwardTree m` (`m ≥ 1`).
   - Finite-verification lower natural density bridge `exists_threshold_lowerNatDensity_reachesOne_gt_of_mixing`.

Everything uses pure finite `Finset` sums on `ℕ`, `ℝ`, and `ZMod (3^n)` with zero measure-theoretic
machinery and strictly standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

/-!
## 1. Natural Density Ratios, Upper/Lower Natural Density, and Harmonic-Log Bound
-/

section NaturalDensityBasics

open scoped Classical

/-- Natural-density counting ratio `|{n ∈ [1, N] | A n}| / N`. -/
noncomputable def natRatio (A : ℕ → Prop) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N).filter A).card : ℝ) / (N : ℝ)

/-- Upper natural (asymptotic) density `limsup_{N → ∞} natRatio A N`. -/
noncomputable def upperNatDensity (A : ℕ → Prop) : ℝ :=
  Filter.limsup (natRatio A) Filter.atTop

/-- Lower natural (asymptotic) density `liminf_{N → ∞} natRatio A N`. -/
noncomputable def lowerNatDensity (A : ℕ → Prop) : ℝ :=
  Filter.liminf (natRatio A) Filter.atTop

theorem natRatio_nonneg (A : ℕ → Prop) (N : ℕ) : 0 ≤ natRatio A N := by
  unfold natRatio
  positivity

theorem natRatio_le_one (A : ℕ → Prop) (N : ℕ) : natRatio A N ≤ 1 := by
  unfold natRatio
  by_cases hN : N = 0
  · subst hN; simp
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [div_le_one hN_pos]
    have hcard : ((Finset.Icc 1 N).filter A).card ≤ (Finset.Icc 1 N).card :=
      Finset.card_filter_le _ _
    have hIcc : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
    rw [hIcc] at hcard
    exact_mod_cast hcard

theorem natRatio_add_compl (A : ℕ → Prop) {N : ℕ} (hN : 1 ≤ N) :
    natRatio A N + natRatio (fun n => ¬ A n) N = 1 := by
  unfold natRatio
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hadd := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N) (p := A)
  have hIcc : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  rw [hIcc] at hadd
  rw [← add_div, div_eq_one_iff_eq hN_ne]
  have hcast : (((Finset.Icc 1 N).filter A).card : ℝ) +
      (((Finset.Icc 1 N).filter (fun n => ¬ A n)).card : ℝ) = (N : ℝ) := by
    exact_mod_cast hadd
  convert hcast using 2
  congr 1; congr 1; ext n; simp

theorem natRatio_isBoundedUnder_le (A : ℕ → Prop) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (natRatio A) :=
  ⟨1, Filter.eventually_atTop.mpr ⟨0, fun N _ => natRatio_le_one A N⟩⟩

theorem natRatio_isCoboundedUnder_le (A : ℕ → Prop) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (natRatio A) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop (fun N => natRatio_nonneg A N)

theorem natRatio_isBoundedUnder_ge (A : ℕ → Prop) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (natRatio A) :=
  ⟨0, Filter.eventually_atTop.mpr ⟨0, fun N _ => natRatio_nonneg A N⟩⟩

theorem natRatio_isCoboundedUnder_ge (A : ℕ → Prop) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (natRatio A) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (fun N => natRatio_le_one A N)

theorem upperNatDensity_nonneg (A : ℕ → Prop) : 0 ≤ upperNatDensity A := by
  unfold upperNatDensity
  exact Filter.le_limsup_of_le (natRatio_isBoundedUnder_le A) fun b hb => by
    rcases Filter.eventually_atTop.mp hb with ⟨N, hN⟩
    exact le_trans (natRatio_nonneg A N) (hN N le_rfl)

theorem upperNatDensity_le_one (A : ℕ → Prop) : upperNatDensity A ≤ 1 := by
  unfold upperNatDensity
  exact Filter.limsup_le_of_le (natRatio_isCoboundedUnder_le A)
    (Filter.eventually_atTop.mpr ⟨0, fun N _ => natRatio_le_one A N⟩)

theorem lowerNatDensity_nonneg (A : ℕ → Prop) : 0 ≤ lowerNatDensity A := by
  unfold lowerNatDensity
  exact Filter.le_liminf_of_le (natRatio_isCoboundedUnder_ge A)
    (Filter.eventually_atTop.mpr ⟨0, fun N _ => natRatio_nonneg A N⟩)

theorem lowerNatDensity_le_one (A : ℕ → Prop) : lowerNatDensity A ≤ 1 := by
  unfold lowerNatDensity
  exact Filter.liminf_le_of_le (natRatio_isBoundedUnder_ge A) fun b hb => by
    rcases Filter.eventually_atTop.mp hb with ⟨N, hN⟩
    exact le_trans (hN N le_rfl) (natRatio_le_one A N)

theorem upperNatDensity_le_of_eventually {A : ℕ → Prop} {c : ℝ}
    (h : ∃ N₀ : ℕ, ∀ N ≥ N₀, natRatio A N ≤ c) : upperNatDensity A ≤ c := by
  unfold upperNatDensity
  exact Filter.limsup_le_of_le (natRatio_isCoboundedUnder_le A) (Filter.eventually_atTop.mpr h)

theorem eventually_natRatio_lt_of_upperNatDensity_lt {A : ℕ → Prop} {c : ℝ}
    (h : upperNatDensity A < c) : ∃ N₀ : ℕ, ∀ N ≥ N₀, natRatio A N < c :=
  Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_limsup_lt h (natRatio_isBoundedUnder_le A))

theorem upperNatDensity_mono {A B : ℕ → Prop} (h : ∀ n : ℕ, 1 ≤ n → A n → B n) :
    upperNatDensity A ≤ upperNatDensity B := by
  unfold upperNatDensity
  apply Filter.limsup_le_limsup _ (natRatio_isCoboundedUnder_le A) (natRatio_isBoundedUnder_le B)
  filter_upwards with N
  unfold natRatio
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have hsub : (Finset.Icc 1 N).filter A ⊆ (Finset.Icc 1 N).filter B := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, h n hn.1.1 hn.2⟩
  exact_mod_cast Finset.card_le_card hsub

theorem natRatio_or_le (A B : ℕ → Prop) (N : ℕ) :
    natRatio (fun n => A n ∨ B n) N ≤ natRatio A N + natRatio B N := by
  unfold natRatio
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  have hsub : (Finset.Icc 1 N).filter (fun n => A n ∨ B n) ⊆
      (Finset.Icc 1 N).filter A ∪ (Finset.Icc 1 N).filter B := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
    rcases hn.2 with hA | hB
    · exact Or.inl ⟨hn.1, hA⟩
    · exact Or.inr ⟨hn.1, hB⟩
  have hcard : ((Finset.Icc 1 N).filter (fun n => A n ∨ B n)).card ≤
      ((Finset.Icc 1 N).filter A).card + ((Finset.Icc 1 N).filter B).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcast : (((Finset.Icc 1 N).filter (fun n => A n ∨ B n)).card : ℝ) ≤
      (((Finset.Icc 1 N).filter A).card : ℝ) + (((Finset.Icc 1 N).filter B).card : ℝ) := by
    exact_mod_cast hcard
  convert hcast using 2
  congr 1; ext n; simp

theorem upperNatDensity_or_le (A B : ℕ → Prop) :
    upperNatDensity (fun n => A n ∨ B n) ≤ upperNatDensity A + upperNatDensity B := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N₁, hN₁⟩ :=
    eventually_natRatio_lt_of_upperNatDensity_lt (A := A) (c := upperNatDensity A + ε / 2)
      (by linarith)
  obtain ⟨N₂, hN₂⟩ :=
    eventually_natRatio_lt_of_upperNatDensity_lt (A := B) (c := upperNatDensity B + ε / 2)
      (by linarith)
  apply upperNatDensity_le_of_eventually
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
  have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
  have hor := natRatio_or_le A B N
  linarith

theorem upperNatDensity_eq_zero_iff (A : ℕ → Prop) :
    upperNatDensity A = 0 ↔ HasNatDensityZero A := by
  constructor
  · intro h0
    change Filter.Tendsto (natRatio A) Filter.atTop (nhds 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := eventually_natRatio_lt_of_upperNatDensity_lt (A := A) (c := ε)
      (by rw [h0]; exact hε)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (natRatio_nonneg A N)]
    exact hN₀ N hN
  · intro hz
    change Filter.Tendsto (natRatio A) Filter.atTop (nhds 0) at hz
    apply le_antisymm _ (upperNatDensity_nonneg A)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hz ε hε
    have hle : upperNatDensity A ≤ ε := by
      apply upperNatDensity_le_of_eventually
      refine ⟨N₀, fun N hN => ?_⟩
      have hd := hN₀ N hN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (natRatio_nonneg A N)] at hd
      exact le_of_lt hd
    linarith

theorem hasNatDensityOne_iff_compl_zero (P : ℕ → Prop) :
    HasNatDensityOne P ↔ HasNatDensityZero (fun n => ¬ P n) := by
  rw [hasNatDensityOne_iff_tendsto_one]
  change Filter.Tendsto (natRatio P) Filter.atTop (nhds 1) ↔
    Filter.Tendsto (natRatio (fun n => ¬ P n)) Filter.atTop (nhds 0)
  constructor
  · intro h1
    have hsub : Filter.Tendsto (fun N : ℕ => 1 - natRatio P N) Filter.atTop (nhds (1 - 1)) :=
      tendsto_const_nhds.sub h1
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hadd := natRatio_add_compl P hN
    linarith
  · intro h0
    have hsub : Filter.Tendsto (fun N : ℕ => 1 - natRatio (fun n => ¬ P n) N)
        Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub h0
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hadd := natRatio_add_compl P hN
    linarith

theorem hasNatDensityZero_mono {A B : ℕ → Prop} (hB : HasNatDensityZero B)
    (h : ∀ n : ℕ, 1 ≤ n → A n → B n) : HasNatDensityZero A := by
  rw [← upperNatDensity_eq_zero_iff] at hB ⊢
  apply le_antisymm _ (upperNatDensity_nonneg A)
  rw [← hB]
  exact upperNatDensity_mono h

theorem hasNatDensityZero_or {A B : ℕ → Prop}
    (hA : HasNatDensityZero A) (hB : HasNatDensityZero B) :
    HasNatDensityZero (fun n => A n ∨ B n) := by
  rw [← upperNatDensity_eq_zero_iff] at hA hB ⊢
  apply le_antisymm _ (upperNatDensity_nonneg _)
  have hor := upperNatDensity_or_le A B
  linarith

theorem hasNatDensityZero_of_bddAbove {A : ℕ → Prop} {M : ℕ} (hM : ∀ n : ℕ, M < n → ¬ A n) :
    HasNatDensityZero A := by
  rw [← upperNatDensity_eq_zero_iff]
  apply le_antisymm _ (upperNatDensity_nonneg A)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((M : ℝ) / ε)
  have hle : upperNatDensity A ≤ ε := by
    apply upperNatDensity_le_of_eventually
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hsub : (Finset.Icc 1 N).filter A ⊆ Finset.Icc 1 M := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      refine ⟨hn.1.1, ?_⟩
      by_contra hgt
      exact hM n (by omega) hn.2
    have hcard : ((Finset.Icc 1 N).filter A).card ≤ M := by
      have h1 := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    have hNR : (M : ℝ) / ε < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
    have hmul : (M : ℝ) < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp hNR
      linarith
    unfold natRatio
    rw [div_le_iff₀ hN_pos]
    have hcast : (((Finset.Icc 1 N).filter A).card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
    linarith
  linarith

theorem upperNatDensity_mono_eventually {A B : ℕ → Prop} {N₀ : ℕ}
    (h : ∀ n : ℕ, N₀ ≤ n → A n → B n) : upperNatDensity A ≤ upperNatDensity B := by
  have hcov : upperNatDensity A ≤
      upperNatDensity (fun n => (A n ∧ n < N₀) ∨ B n) := by
    apply upperNatDensity_mono
    intro n _ hA
    by_cases hlt : n < N₀
    · exact Or.inl ⟨hA, hlt⟩
    · exact Or.inr (h n (by omega) hA)
  have hfin : upperNatDensity (fun n => A n ∧ n < N₀) = 0 := by
    rw [upperNatDensity_eq_zero_iff]
    exact hasNatDensityZero_of_bddAbove (M := N₀) fun n hn ⟨_, hlt⟩ => by omega
  have hor := upperNatDensity_or_le (fun n => A n ∧ n < N₀) B
  linarith

/-- Exact duality: `lowerNatDensity A = 1 - upperNatDensity (¬ A)`. -/
theorem lowerNatDensity_eq_one_sub_upperNatDensity_compl (A : ℕ → Prop) :
    lowerNatDensity A = 1 - upperNatDensity (fun n => ¬ A n) := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hlt : lowerNatDensity A - ε < lowerNatDensity A := by linarith
    have hev : ∀ᶠ N in Filter.atTop, lowerNatDensity A - ε < natRatio A N :=
      Filter.eventually_lt_of_lt_liminf hlt (natRatio_isBoundedUnder_ge A)
    have hev_compl : ∀ᶠ N in Filter.atTop,
        natRatio (fun n => ¬ A n) N ≤ 1 - (lowerNatDensity A - ε) := by
      filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN hN1
      have hadd := natRatio_add_compl A hN1
      linarith
    have hup := upperNatDensity_le_of_eventually (Filter.eventually_atTop.mp hev_compl)
    linarith
  · apply le_of_forall_pos_le_add
    intro ε hε
    have hlt : upperNatDensity (fun n => ¬ A n) < upperNatDensity (fun n => ¬ A n) + ε := by
      linarith
    have hev : ∀ᶠ N in Filter.atTop,
        natRatio (fun n => ¬ A n) N < upperNatDensity (fun n => ¬ A n) + ε :=
      Filter.eventually_atTop.mpr (eventually_natRatio_lt_of_upperNatDensity_lt hlt)
    have hev_A : ∀ᶠ N in Filter.atTop,
        1 - (upperNatDensity (fun n => ¬ A n) + ε) ≤ natRatio A N := by
      filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN hN1
      have hadd := natRatio_add_compl A hN1
      linarith
    have hlo : 1 - (upperNatDensity (fun n => ¬ A n) + ε) ≤ lowerNatDensity A :=
      Filter.le_liminf_of_le (natRatio_isCoboundedUnder_ge A) hev_A
    linarith

/-- Elementary upper bound `harmonicSum N ≤ 1 + Real.log N` for all `N ≥ 1`. -/
theorem harmonicSum_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    harmonicSum N ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h0 : N = 0
    · subst h0
      simp [harmonicSum_one]
    · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero h0
      have hih := ih hN1
      rw [harmonicSum_succ]
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤
          Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
        have hratio_pos : (0 : ℝ) < (N : ℝ) / ((N + 1 : ℕ) : ℝ) := div_pos hN_pos hN1_pos
        have h1 := Real.log_le_sub_one_of_pos hratio_pos
        rw [Real.log_div (ne_of_gt hN_pos) (ne_of_gt hN1_pos)] at h1
        have hsub : (N : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((N + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [ne_of_gt hN1_pos]
          ring
        linarith
      linarith

end NaturalDensityBasics

/-!
## 2. Sum-Conditioned `3`-Adic Distribution (`ndSumProb`, `ndSumWeight`, `ndCondMeasure`)
-/

section SumCondDistribution

open scoped Classical

/-- Exact geometric probability `p_{n, S}` that `n` i.i.d. `Geom(1/2)` positive integers sum to `S`. -/
noncomputable def ndSumProb (n S : ℕ) : ℝ :=
  if n = 0 then (if S = 0 then 1 else 0)
  else if S < n then 0
  else (Nat.choose (S - 1) (n - 1) : ℝ) / (2 : ℝ) ^ S

/-- Unnormalized sum-conditioned `3`-adic weight `W_{n, S}(Y)` on `ZMod (3^n)`. -/
noncomputable def ndSumWeight (n S : ℕ) (Y : ZMod (3 ^ n)) : ℝ :=
  if n = 0 then (if S = 0 then 1 else 0)
  else
    ∑ _u ∈ Finset.univ.filter
      (fun u : Fin n → Fin S =>
        (∑ i : Fin n, ((u i).val + 1)) = S ∧ syrPrefixMod n u = Y),
      ((2 : ℝ) ^ S)⁻¹

/-- Sum-conditioned `3`-adic probability measure `μ_{n, S}(Y) = W_{n, S}(Y) / p_{n, S}`. -/
noncomputable def ndCondMeasure (n S : ℕ) (Y : ZMod (3 ^ n)) : ℝ :=
  ndSumWeight n S Y / ndSumProb n S

/-- Sum-conditioned fine-scale `3`-adic mixing interface (Theorem 2 of the blueprint,
discharged unconditionally by `Collatz.TaoSumCondMixing.osc3_syrCondMeasure_superpoly`). -/
def SyrCondMixingHyp : Prop :=
  ∀ (A : ℕ), 1 ≤ A → ∀ (C : ℝ), 0 ≤ C →
    ∃ Cmix : ℝ, 0 < Cmix ∧ ∃ Nmix : ℕ,
      ∀ (n : ℕ), Nmix ≤ n → ∀ (m : ℕ) (hmn : m ≤ n), 1 ≤ m →
        ∀ (S : ℕ), |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
          osc3 m n hmn (ndCondMeasure n S) ≤ Cmix * (m : ℝ) ^ (-(A : ℝ))

theorem ndSumProb_nonneg (n S : ℕ) : 0 ≤ ndSumProb n S := by
  unfold ndSumProb
  split_ifs <;> positivity

theorem ndSumProb_pos {n S : ℕ} (hn : 1 ≤ n) (hS : n ≤ S) : 0 < ndSumProb n S := by
  unfold ndSumProb
  have hn0 : n ≠ 0 := by omega
  have hnotlt : ¬ S < n := by omega
  simp only [hn0, hnotlt, ↓reduceIte]
  have hch : 0 < Nat.choose (S - 1) (n - 1) := Nat.choose_pos (by omega)
  positivity

theorem ndSumWeight_nonneg (n S : ℕ) (Y : ZMod (3 ^ n)) : 0 ≤ ndSumWeight n S Y := by
  unfold ndSumWeight
  split_ifs
  · norm_num
  · norm_num
  · exact Finset.sum_nonneg fun _ _ => by positivity

theorem ndCondMeasure_nonneg (n S : ℕ) (Y : ZMod (3 ^ n)) : 0 ≤ ndCondMeasure n S Y := by
  unfold ndCondMeasure
  exact div_nonneg (ndSumWeight_nonneg n S Y) (ndSumProb_nonneg n S)

private theorem hockey_stick_nat (m r : ℕ) :
    ∑ j ∈ Finset.range m, Nat.choose (r + j) r = Nat.choose (r + m) (r + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show r + (m + 1) = (r + m) + 1 by omega,
      Nat.choose_succ_succ, add_comm]

private theorem card_tuples_sum_eq_aux :
    ∀ (n : ℕ), 1 ≤ n → ∀ (S P : ℕ), S ≤ P →
      ((Finset.univ : Finset (Fin n → Fin P)).filter
        (fun u => (∑ i : Fin n, ((u i).val + 1)) = S)).card =
        if S < n then 0 else Nat.choose (S - 1) (n - 1) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ S P hSP
    by_cases hn0 : n = 0
    · subst hn0
      by_cases hS0 : S = 0
      · subst hS0
        simp only [zero_add, Nat.zero_lt_one, ↓reduceIte, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro u _
        rw [Fin.sum_univ_one]
        omega
      · have hS1 : 1 ≤ S := Nat.pos_of_ne_zero hS0
        have hnotlt : ¬ S < 1 := by omega
        simp only [hnotlt, ↓reduceIte]
        have hflt : (Finset.univ : Finset (Fin 1 → Fin P)).filter
            (fun u => (∑ i : Fin 1, ((u i).val + 1)) = S) =
            {fun _ => ⟨S - 1, by omega⟩} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.sum_univ_one]
          constructor
          · intro hu
            funext i
            rw [Fin.eq_zero i]
            exact Fin.ext (by dsimp only; omega)
          · rintro rfl
            simp [Nat.sub_add_cancel hS1]
        rw [hflt, Finset.card_singleton, Nat.sub_self, Nat.choose_zero_right]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      by_cases hSlt : S < n + 1
      · simp only [hSlt, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ hsum
        have hge : n + 1 ≤ ∑ i : Fin (n + 1), ((u i).val + 1) := by
          calc
            n + 1 = ∑ _i : Fin (n + 1), 1 := by simp
            _ ≤ ∑ i : Fin (n + 1), ((u i).val + 1) :=
                Finset.sum_le_sum fun _ _ => by omega
        omega
      · simp only [hSlt, ↓reduceIte]
        have hSge : n + 1 ≤ S := by omega
        -- Split `u : Fin (n + 1) → Fin P` by `k = ∑_{i < n} (u i.castSucc + 1) ∈ [n, S - 1]`.
        let F := (Finset.univ : Finset (Fin (n + 1) → Fin P)).filter
          (fun u => (∑ i : Fin (n + 1), ((u i).val + 1)) = S)
        have hcard_eq : F.card =
            ∑ j ∈ Finset.range (S - n),
              ((Finset.univ : Finset (Fin n → Fin P)).filter
                (fun v => (∑ i : Fin n, ((v i).val + 1)) = n + j)).card := by
          have hfib := Finset.card_eq_sum_card_fiberwise
            (s := F) (t := Finset.range (S - n))
            (f := fun u : Fin (n + 1) → Fin P => (∑ i : Fin n, ((u i.castSucc).val + 1)) - n)
            (fun u hu => by
              simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
              rw [Fin.sum_univ_castSucc] at hu
              have hge : n ≤ ∑ i : Fin n, ((u i.castSucc).val + 1) := by
                calc
                  n = ∑ _i : Fin n, 1 := by simp
                  _ ≤ ∑ i : Fin n, ((u i.castSucc).val + 1) :=
                      Finset.sum_le_sum fun _ _ => by omega
              rw [Finset.mem_coe, Finset.mem_range]
              dsimp only
              omega)
          rw [hfib]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          refine Finset.card_bij
            (fun u _ => fun i : Fin n => u i.castSucc) ?_ ?_ ?_
          · intro u hu
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            have hge : n ≤ ∑ i : Fin n, ((u i.castSucc).val + 1) := by
              calc
                n = ∑ _i : Fin n, 1 := by simp
                _ ≤ ∑ i : Fin n, ((u i.castSucc).val + 1) :=
                    Finset.sum_le_sum fun _ _ => by omega
            omega
          · intro u₁ hu₁ u₂ hu₂ heq
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
            have hsum₁ := hu₁.1
            have hsum₂ := hu₂.1
            rw [Fin.sum_univ_castSucc] at hsum₁ hsum₂
            have hpre : ∑ i : Fin n, ((u₁ i.castSucc).val + 1) =
                ∑ i : Fin n, ((u₂ i.castSucc).val + 1) := by
              apply Finset.sum_congr rfl
              intro i _
              have := congrFun heq i
              rw [this]
            funext i
            refine Fin.lastCases ?_ (fun k => congrFun heq k) i
            exact Fin.ext (by omega)
          · intro v hv
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            let lastVal : Fin P := ⟨S - (n + j) - 1, by omega⟩
            let u : Fin (n + 1) → Fin P := Fin.snoc v lastVal
            refine ⟨u, ?_, ?_⟩
            · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
              have hpre : ∑ i : Fin n, ((u i.castSucc).val + 1) = n + j := by
                have hcongr : ∑ i : Fin n, ((u i.castSucc).val + 1) =
                    ∑ i : Fin n, ((v i).val + 1) :=
                  Finset.sum_congr rfl fun i _ => by simp [u]
                rw [hcongr, hv]
              constructor
              · rw [Fin.sum_univ_castSucc, hpre]
                simp only [u, Fin.snoc_last, lastVal]
                omega
              · rw [hpre]; omega
            · funext i
              simp [u]
        change F.card = Nat.choose (S - 1) n
        rw [hcard_eq]
        have hsum_ch :
            ∑ j ∈ Finset.range (S - n),
              ((Finset.univ : Finset (Fin n → Fin P)).filter
                (fun v => (∑ i : Fin n, ((v i).val + 1)) = n + j)).card =
            ∑ j ∈ Finset.range (S - n), Nat.choose ((n - 1) + j) (n - 1) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          rw [ih hn1 (n + j) P (by omega)]
          have hnotlt' : ¬ n + j < n := by omega
          simp only [hnotlt', ↓reduceIte]
          congr 1
          omega
        rw [hsum_ch, hockey_stick_nat (S - n) (n - 1)]
        congr 1 <;> omega

theorem sum_ndSumWeight_eq_ndSumProb (n S : ℕ) :
    ∑ Y : ZMod (3 ^ n), ndSumWeight n S Y = ndSumProb n S := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [ndSumWeight, ndSumProb, ↓reduceIte]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, pow_zero, one_smul]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    unfold ndSumWeight ndSumProb
    simp only [hn0, ↓reduceIte]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n → Fin S)).filter
        (fun u => (∑ i : Fin n, ((u i).val + 1)) = S))
      (t := (Finset.univ : Finset (ZMod (3 ^ n))))
      (g := fun u : Fin n → Fin S => syrPrefixMod n u)
      (f := fun _ => ((2 : ℝ) ^ S)⁻¹)
      (fun _ _ => Finset.mem_univ _)
    have hlhs :
        ∑ Y : ZMod (3 ^ n),
          ∑ _u ∈ Finset.univ.filter
            (fun u : Fin n → Fin S =>
              (∑ i : Fin n, ((u i).val + 1)) = S ∧ syrPrefixMod n u = Y),
            ((2 : ℝ) ^ S)⁻¹ =
        ∑ _u ∈ Finset.univ.filter
          (fun u : Fin n → Fin S => (∑ i : Fin n, ((u i).val + 1)) = S),
          ((2 : ℝ) ^ S)⁻¹ := by
      rw [← hfib]
      apply Finset.sum_congr rfl
      intro Y _
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u
      simp [Finset.mem_filter]
    rw [hlhs, Finset.sum_const, nsmul_eq_mul, card_tuples_sum_eq_aux n hn1 S S le_rfl]
    split_ifs with hlt
    · simp
    · rw [div_eq_mul_inv]

theorem sum_ndCondMeasure_eq_one {n S : ℕ} (hn : 1 ≤ n) (hS : n ≤ S) :
    ∑ Y : ZMod (3 ^ n), ndCondMeasure n S Y = 1 := by
  unfold ndCondMeasure
  rw [← Finset.sum_div, sum_ndSumWeight_eq_ndSumProb,
    div_self (ne_of_gt (ndSumProb_pos hn hS))]

theorem avg3_ndCondMeasure_le {m n S : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hS : n ≤ S)
    (Y : ZMod (3 ^ n)) :
    avg3 m n hmn (ndCondMeasure n S) Y ≤ (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ := by
  unfold avg3
  have hsum_le :
      ∑ Y' ∈ Finset.univ.filter
        (fun Y' : ZMod (3 ^ n) => projThreePow m n hmn Y' = projThreePow m n hmn Y),
        ndCondMeasure n S Y' ≤ 1 := by
    calc
      ∑ Y' ∈ Finset.univ.filter
          (fun Y' : ZMod (3 ^ n) => projThreePow m n hmn Y' = projThreePow m n hmn Y),
          ndCondMeasure n S Y'
          ≤ ∑ Y' : ZMod (3 ^ n), ndCondMeasure n S Y' :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun Y' _ _ => ndCondMeasure_nonneg n S Y')
      _ = 1 := sum_ndCondMeasure_eq_one (le_trans hm hmn) hS
  have hinv_nn : (0 : ℝ) ≤ (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ := by positivity
  calc
    (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ *
        ∑ Y' ∈ Finset.univ.filter
          (fun Y' : ZMod (3 ^ n) => projThreePow m n hmn Y' = projThreePow m n hmn Y),
          ndCondMeasure n S Y'
        ≤ (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ * 1 := mul_le_mul_of_nonneg_left hsum_le hinv_nn
    _ = (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ := mul_one _

private theorem sum_geomTupleWeight_filter_sum_eq {n S P : ℕ} (hn : 1 ≤ n) (hSP : S ≤ P) :
    ∑ u ∈ (Finset.univ : Finset (Fin n → Fin P)).filter
        (fun u => (∑ i : Fin n, ((u i).val + 1)) = S),
      geomTupleWeight u = ndSumProb n S := by
  have hcongr :
      ∑ u ∈ (Finset.univ : Finset (Fin n → Fin P)).filter
          (fun u => (∑ i : Fin n, ((u i).val + 1)) = S),
        geomTupleWeight u =
      ∑ _u ∈ (Finset.univ : Finset (Fin n → Fin P)).filter
          (fun u => (∑ i : Fin n, ((u i).val + 1)) = S),
        ((2 : ℝ) ^ S)⁻¹ := by
    apply Finset.sum_congr rfl
    intro u hu
    have hsum : (∑ i : Fin n, ((u i).val + 1)) = S := (Finset.mem_filter.mp hu).2
    unfold geomTupleWeight
    rw [hsum, one_div, inv_pow]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_tuples_sum_eq_aux n hn S P hSP]
  unfold ndSumProb
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte]
  split_ifs
  · simp
  · rw [div_eq_mul_inv]

theorem sum_ndSumProb_le_one (n : ℕ) (s : Finset ℕ) :
    ∑ S ∈ s, ndSumProb n S ≤ 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    by_cases h0 : (0 : ℕ) ∈ s
    · have heq : ∑ S ∈ s, ndSumProb 0 S = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [ndSumProb]
        · intro S _ hS0; simp [ndSumProb, hS0]
        · intro h; exact absurd h0 h
      linarith
    · have heq : ∑ S ∈ s, ndSumProb 0 S = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        have hS0 : S ≠ 0 := fun h => h0 (h ▸ hS)
        simp [ndSumProb, hS0]
      linarith
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let P : ℕ := s.sup id + 1
    have hP : ∀ S ∈ s, S ≤ P := fun S hS =>
      le_trans (Finset.le_sup (f := id) hS) (Nat.le_succ _)
    have hsum_eq :
        ∑ S ∈ s, ndSumProb n S =
          ∑ u ∈ (Finset.univ : Finset (Fin n → Fin P)).filter
              (fun u => (∑ i : Fin n, ((u i).val + 1)) ∈ s),
            geomTupleWeight u := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin n → Fin P)).filter
          (fun u => (∑ i : Fin n, ((u i).val + 1)) ∈ s))
        (t := s)
        (g := fun u : Fin n → Fin P => ∑ i : Fin n, ((u i).val + 1))
        (f := geomTupleWeight)
        (fun u hu => (Finset.mem_filter.mp hu).2)]
      apply Finset.sum_congr rfl
      intro S hS
      rw [← sum_geomTupleWeight_filter_sum_eq hn1 (hP S hS)]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h ▸ hS, h⟩, fun h => h.2⟩
    rw [hsum_eq]
    calc
      ∑ u ∈ (Finset.univ : Finset (Fin n → Fin P)).filter
          (fun u => (∑ i : Fin n, ((u i).val + 1)) ∈ s),
          geomTupleWeight u
          ≤ ∑ u : Fin n → Fin P, geomTupleWeight u :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun u _ _ => geomTupleWeight_nonneg u)
      _ = (1 - (1 / 2 : ℝ) ^ P) ^ n := sum_geomTupleWeight n P
      _ ≤ 1 ^ n := by
            apply pow_le_pow_left₀
            · have : (1 / 2 : ℝ) ^ P ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
              linarith
            · have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ P := by positivity
              linarith
      _ = 1 := one_pow n

private theorem nat_choose_odd_le_two_central (t k : ℕ) :
    Nat.choose (2 * t + 1) k ≤ 2 * Nat.choose (2 * t) t := by
  have hle_central : ∀ j : ℕ, Nat.choose (2 * t) j ≤ Nat.choose (2 * t) t := by
    intro j
    have hb := binomProb_le_central t j
    unfold binomProb at hb
    have h4 : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
    have hR : (Nat.choose (2 * t) j : ℝ) ≤ (Nat.choose (2 * t) t : ℝ) :=
      (div_le_div_iff_of_pos_right h4).mp hb
    exact_mod_cast hR
  cases k with
  | zero =>
    rw [Nat.choose_zero_right]
    have hpos : 1 ≤ Nat.choose (2 * t) t := Nat.choose_pos (by omega)
    omega
  | succ k =>
    rw [Nat.choose_succ_succ]
    have h1 := hle_central k
    have h2 := hle_central (k + 1)
    change Nat.choose (2 * t) k + Nat.choose (2 * t) (k + 1) ≤ 2 * Nat.choose (2 * t) t
    omega

/-- Universal peak upper bound (Lemma 2.2(2), zero Stirling):
for ALL `n ≥ 1` and ALL `S : ℕ`, `ndSumProb n S ≤ 1 / Real.sqrt n`. -/
theorem ndSumProb_le_inv_sqrt {n : ℕ} (hn : 1 ≤ n) (S : ℕ) :
    ndSumProb n S ≤ 1 / Real.sqrt (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  by_cases hSlt : S < n
  · unfold ndSumProb
    simp only [hn0, hSlt, ↓reduceIte]
    positivity
  · have hSn : n ≤ S := by omega
    have hS1 : 1 ≤ S := by omega
    unfold ndSumProb
    simp only [hn0, hSlt, ↓reduceIte]
    set N := S - 1
    have hSN : S = N + 1 := by omega
    -- Bound `(choose N (n-1) / 2^S) ≤ (1 / 2) * binomProb (N / 2) (N / 2)`.
    set t := N / 2
    have hhalf : (Nat.choose N (n - 1) : ℝ) / (2 : ℝ) ^ S ≤ (1 / 2 : ℝ) * binomProb t t := by
      rcases Nat.even_or_odd N with ⟨q, hq⟩ | ⟨q, hq⟩
      · have hqt : q = t := by omega
        subst hqt
        have hN2 : N = 2 * t := by omega
        have hS2 : S = 2 * t + 1 := by omega
        rw [hN2, hS2]
        have hpow : (2 : ℝ) ^ (2 * t + 1) = 2 * (4 : ℝ) ^ t := by
          rw [pow_succ, pow_mul]; norm_num; ring
        rw [hpow]
        have h1 : (Nat.choose (2 * t) (n - 1) : ℝ) / (2 * (4 : ℝ) ^ t) =
            (1 / 2 : ℝ) * binomProb t (n - 1) := by
          unfold binomProb; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left (binomProb_le_central t (n - 1)) (by norm_num)
      · have hqt : q = t := by omega
        subst hqt
        have hN2 : N = 2 * t + 1 := by omega
        have hS2 : S = 2 * t + 2 := by omega
        rw [hN2, hS2]
        have hpow : (2 : ℝ) ^ (2 * t + 2) = 4 * (4 : ℝ) ^ t := by
          rw [pow_add, pow_mul]; norm_num; ring
        rw [hpow]
        have hch : (Nat.choose (2 * t + 1) (n - 1) : ℝ) ≤ 2 * (Nat.choose (2 * t) t : ℝ) := by
          exact_mod_cast nat_choose_odd_le_two_central t (n - 1)
        unfold binomProb
        have h4t : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
        rw [div_le_iff₀ (by positivity)]
        have hrhs : (1 / 2 : ℝ) * ((Nat.choose (2 * t) t : ℝ) / (4 : ℝ) ^ t) *
            (4 * (4 : ℝ) ^ t) = 2 * (Nat.choose (2 * t) t : ℝ) := by
          field_simp [ne_of_gt h4t]
          ring
        linarith
    have hsq : ((1 / 2 : ℝ) * binomProb t t) ^ 2 ≤ (1 / Real.sqrt (n : ℝ)) ^ 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [mul_pow, div_pow, div_pow, one_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      have hbc := binomProb_central_sq_le t
      have hmul : (1 / 2 : ℝ) ^ 2 * (binomProb t t) ^ 2 ≤
          (1 / 4 : ℝ) * (1 / (3 * (t : ℝ) + 1)) := by
        nlinarith
      have hden : (n : ℝ) ≤ 4 * (3 * (t : ℝ) + 1) := by
        have hnat : n ≤ 4 * (3 * t + 1) := by omega
        exact_mod_cast hnat
      have hfrac : (1 / 4 : ℝ) * (1 / (3 * (t : ℝ) + 1)) ≤ 1 / (n : ℝ) := by
        rw [show (1 / 4 : ℝ) * (1 / (3 * (t : ℝ) + 1)) = 1 / (4 * (3 * (t : ℝ) + 1)) by
          field_simp]
        exact one_div_le_one_div_of_le hn_pos hden
      have h14 : (1 : ℝ) ^ 2 / 2 ^ 2 = (1 / 2 : ℝ) ^ 2 := by norm_num
      linarith
    have hnn1 : 0 ≤ (1 / 2 : ℝ) * binomProb t t :=
      mul_nonneg (by norm_num) (binomProb_nonneg t t)
    have hnn2 : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
    have hbound : (1 / 2 : ℝ) * binomProb t t ≤ 1 / Real.sqrt (n : ℝ) := by nlinarith
    exact le_trans hhalf hbound

private theorem one_sub_pow_ge_one_sub_mul {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have h1x : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hnx2 : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
    nlinarith

private theorem nat_succ_le_two_pow (P : ℕ) : (P : ℝ) + 1 ≤ (2 : ℝ) ^ P := by
  induction P with
  | zero => norm_num
  | succ P ih =>
    rw [pow_succ]
    push_cast
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ P := one_le_pow₀ (by norm_num)
    linarith

/-- Two-sided Chernoff tail bound for `ndSumProb` (Lemma 2.2(5)):
for all `n ≥ 1` and `lam ≥ 0`,
`1 - ∑_{|S - 2n| ≤ lam} ndSumProb n S ≤ 2 * (exp(-lam^2 / (12 n)) + exp(-lam / 6))`. -/
theorem ndSumProb_two_sided_chernoff {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    1 - ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + lam⌋₊ + 1)).filter
        (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam), ndSumProb n S ≤
      2 * (Real.exp (-(lam ^ 2 / (12 * (n : ℝ)))) + Real.exp (-(lam / 6))) := by
  set T : ℕ := ⌊2 * (n : ℝ) + lam⌋₊ + 1
  set goodS : Finset ℕ :=
    (Finset.range T).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam)
  apply le_of_forall_pos_le_add
  intro ε hε
  set P : ℕ := max T ⌈(n : ℝ) / ε⌉₊
  have hTP : T ≤ P := le_max_left _ _
  have hP_eps : (n : ℝ) * (1 / 2 : ℝ) ^ P ≤ ε := by
    have h1 : (n : ℝ) / ε ≤ (P : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right _ _))
    have h2 : (P : ℝ) + 1 ≤ (2 : ℝ) ^ P := nat_succ_le_two_pow P
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ P := by positivity
    have h3 : (n : ℝ) ≤ ε * (2 : ℝ) ^ P := by
      have := (div_le_iff₀ hε).mp h1
      nlinarith
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h2pos]
    linarith
  -- Express `∑ S ∈ goodS, ndSumProb n S` inside `Fin n → Fin P`.
  have hgood_eq :
      ∑ S ∈ goodS, ndSumProb n S =
        ∑ u ∈ (Finset.univ : Finset (Fin n → Fin P)).filter
            (fun u => |((∑ i : Fin n, ((u i).val + 1) : ℕ) : ℝ) - 2 * (n : ℝ)| ≤ lam),
          geomTupleWeight u := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin n → Fin P)).filter
        (fun u => |((∑ i : Fin n, ((u i).val + 1) : ℕ) : ℝ) - 2 * (n : ℝ)| ≤ lam))
      (t := goodS)
      (g := fun u : Fin n → Fin P => ∑ i : Fin n, ((u i).val + 1))
      (f := geomTupleWeight)
      (fun u hu => by
        have hcond : |((∑ i : Fin n, ((u i).val + 1) : ℕ) : ℝ) - 2 * (n : ℝ)| ≤ lam :=
          (Finset.mem_filter.mp hu).2
        have hle : ((∑ i : Fin n, ((u i).val + 1) : ℕ) : ℝ) ≤ 2 * (n : ℝ) + lam := by
          linarith [(abs_le.mp hcond).2]
        have hlt : ∑ i : Fin n, ((u i).val + 1) < T := by
          have : ∑ i : Fin n, ((u i).val + 1) ≤ ⌊2 * (n : ℝ) + lam⌋₊ :=
            Nat.le_floor hle
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hcond⟩)]
    apply Finset.sum_congr rfl
    intro S hS
    have hSlt : S < T := Finset.mem_range.mp (Finset.mem_filter.mp hS).1
    have hScond : |(S : ℝ) - 2 * (n : ℝ)| ≤ lam := (Finset.mem_filter.mp hS).2
    rw [← sum_geomTupleWeight_filter_sum_eq hn (by omega : S ≤ P)]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ hScond, h⟩, fun h => h.2⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin n → Fin P)))
    (p := fun u : Fin n → Fin P =>
      |((∑ i : Fin n, ((u i).val + 1) : ℕ) : ℝ) - 2 * (n : ℝ)| ≤ lam)
    (f := geomTupleWeight)
  rw [sum_geomTupleWeight n P, ← hgood_eq] at hsplit
  have htail_le :
      ∑ u ∈ (Finset.univ : Finset (Fin n → Fin P)).filter
          (fun u => ¬ |((∑ i : Fin n, ((u i).val + 1) : ℕ) : ℝ) - 2 * (n : ℝ)| ≤ lam),
        geomTupleWeight u ≤
      2 * (Real.exp (-(lam ^ 2 / (12 * (n : ℝ)))) + Real.exp (-(lam / 6))) := by
    calc
      ∑ u ∈ (Finset.univ : Finset (Fin n → Fin P)).filter
            (fun u => ¬ |((∑ i : Fin n, ((u i).val + 1) : ℕ) : ℝ) - 2 * (n : ℝ)| ≤ lam),
          geomTupleWeight u
          ≤ ∑ u ∈ (Finset.univ : Finset (Fin n → Fin P)).filter
              (fun u => lam ≤ |((∑ i : Fin n, ((u i).val + 1) : ℕ) : ℝ) - 2 * (n : ℝ)|),
            geomTupleWeight u := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro u hu
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu ⊢
              exact le_of_lt hu
            · intro u _ _; exact geomTupleWeight_nonneg u
      _ ≤ 2 * (Real.exp (-(lam ^ 2 / (12 * (n : ℝ)))) + Real.exp (-(lam / 6))) :=
            geomTrunc_two_sided_chernoff hn P hlam
  have hbern : 1 - (n : ℝ) * (1 / 2 : ℝ) ^ P ≤ (1 - (1 / 2 : ℝ) ^ P) ^ n :=
    one_sub_pow_ge_one_sub_mul (pow_le_one₀ (by norm_num) (by norm_num)) n
  linarith

end SumCondDistribution

/-!
## 3. AP Counting Helpers, Dyadic Pushforward, and Scale Averaging (Lemmas 3.1–3.3)
-/

section PushforwardAndAveraging

open scoped Classical

/-- Exact lower bound on residues `≡ r (mod d)` in `(a, b]`: `(b - a) / d ≤ card`. -/
private theorem card_Ioc_mod_ge_nat {a b d r : ℕ} (hd : 0 < d) (hr : r < d) (hab : a ≤ b) :
    (b - a) / d ≤ ((Finset.Ioc a b).filter (fun n => n % d = r)).card := by
  let off : ℕ := (r + d - (a + 1) % d) % d
  have hoff_lt : off < d := Nat.mod_lt _ hd
  rw [← Finset.card_range ((b - a) / d)]
  refine Finset.card_le_card_of_injOn (fun j => a + j * d + 1 + off) ?_ ?_
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_range] at hj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
    have hjd : (j + 1) * d ≤ b - a := by
      calc
        (j + 1) * d ≤ ((b - a) / d) * d := Nat.mul_le_mul_right d hj
        _ ≤ b - a := Nat.div_mul_le_self (b - a) d
    have hstep_le : a + j * d + 1 + off ≤ a + (j + 1) * d := by nlinarith
    dsimp only
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hmod_add : (a + j * d + 1 + off) % d = ((a + 1) % d + off) % d := by
      rw [show a + j * d + 1 + off = (a + 1) + off + j * d by ring,
        Nat.add_mul_mod_self_right, Nat.add_mod, Nat.mod_eq_of_lt hoff_lt]
    rw [hmod_add]
    have hlt_a1 : (a + 1) % d < d := Nat.mod_lt _ hd
    have hmod2 : ((a + 1) % d + off) % d = ((a + 1) % d + (r + d - (a + 1) % d)) % d := by
      dsimp only [off]
      rw [Nat.add_mod, Nat.mod_mod (r + d - (a + 1) % d) d, ← Nat.add_mod]
    rw [hmod2, show (a + 1) % d + (r + d - (a + 1) % d) = r + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · intro j₁ _ j₂ _ heq
    dsimp only at heq
    have hmul : j₁ * d = j₂ * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd hmul

private theorem card_Ioc_mod_ge_real {a b d r : ℕ} (hd : 0 < d) (hr : r < d) (hab : a ≤ b) :
    ((b - a : ℕ) : ℝ) / (d : ℝ) - 1 ≤
      (((Finset.Ioc a b).filter (fun n => n % d = r)).card : ℝ) := by
  have hnat := card_Ioc_mod_ge_nat hd hr hab
  have hdiv : b - a < ((b - a) / d + 1) * d := by
    have h1 := Nat.div_add_mod (b - a) d
    have h2 := Nat.mod_lt (b - a) hd
    nlinarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdivR : ((b - a : ℕ) : ℝ) < (((b - a) / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by
    have : ((b - a : ℕ) : ℝ) < ((((b - a) / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast hdiv
    push_cast at this
    linarith
  have hquot : ((b - a : ℕ) : ℝ) / (d : ℝ) - 1 < (((b - a) / d : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]
    linarith
  have hcast : (((b - a) / d : ℕ) : ℝ) ≤
      (((Finset.Ioc a b).filter (fun n => n % d = r)).card : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Exact upper bound on residues `≡ r (mod d)` in `(a, b]`: `card ≤ (b - a - 1) / d + 1` (for `a < b`). -/
private theorem card_Ioc_mod_le_nat {a b d r : ℕ} (hd : 0 < d) (hab : a < b) :
    ((Finset.Ioc a b).filter (fun n => n % d = r)).card ≤ (b - a - 1) / d + 1 := by
  have hcard_range : (Finset.range ((b - a - 1) / d + 1)).card = (b - a - 1) / d + 1 :=
    Finset.card_range _
  rw [← hcard_range]
  refine Finset.card_le_card_of_injOn (fun n => (n - (a + 1)) / d) ?_ ?_
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn
    rw [Finset.mem_coe, Finset.mem_range]
    dsimp only
    have hle : (n - (a + 1)) / d ≤ (b - a - 1) / d := Nat.div_le_div_right (by omega)
    omega
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hn₁ hn₂
    dsimp only at heq
    have h1 := Nat.div_add_mod (n₁ - (a + 1)) d
    have h2 := Nat.div_add_mod (n₂ - (a + 1)) d
    have hlt1 := Nat.mod_lt (n₁ - (a + 1)) hd
    have hlt2 := Nat.mod_lt (n₂ - (a + 1)) hd
    have hmod_eq : (n₁ - (a + 1)) % d = (n₂ - (a + 1)) % d := by
      have hm1 : ((n₁ - (a + 1)) % d + (a + 1) % d) % d = n₁ % d := by
        rw [← Nat.add_mod, Nat.sub_add_cancel (by omega)]
      have hm2 : ((n₂ - (a + 1)) % d + (a + 1) % d) % d = n₂ % d := by
        rw [← Nat.add_mod, Nat.sub_add_cancel (by omega)]
      have hsame : ((n₁ - (a + 1)) % d + (a + 1) % d) % d =
          ((n₂ - (a + 1)) % d + (a + 1) % d) % d := by
        rw [hm1, hm2, hn₁.2, hn₂.2]
      have ha_lt := Nat.mod_lt (a + 1) hd
      by_cases hc1 : (n₁ - (a + 1)) % d + (a + 1) % d < d <;>
      by_cases hc2 : (n₂ - (a + 1)) % d + (a + 1) % d < d
      · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hsame; omega
      · rw [Nat.mod_eq_of_lt hc1] at hsame
        have hsub2 : ((n₂ - (a + 1)) % d + (a + 1) % d) % d =
            (n₂ - (a + 1)) % d + (a + 1) % d - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub2] at hsame; omega
      · rw [Nat.mod_eq_of_lt hc2] at hsame
        have hsub1 : ((n₁ - (a + 1)) % d + (a + 1) % d) % d =
            (n₁ - (a + 1)) % d + (a + 1) % d - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub1] at hsame; omega
      · have hsub1 : ((n₁ - (a + 1)) % d + (a + 1) % d) % d =
            (n₁ - (a + 1)) % d + (a + 1) % d - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hsub2 : ((n₂ - (a + 1)) % d + (a + 1) % d) % d =
            (n₂ - (a + 1)) % d + (a + 1) % d - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub1, hsub2] at hsame; omega
    have hdiff : n₁ - (a + 1) = n₂ - (a + 1) := by
      rw [← h1, ← h2, heq, hmod_eq]
    omega

private theorem card_Ioc_mod_le_real {a b d r : ℕ} (hd : 0 < d) (hab : a ≤ b) :
    (((Finset.Ioc a b).filter (fun n => n % d = r)).card : ℝ) ≤
      ((b - a : ℕ) : ℝ) / (d : ℝ) + 1 := by
  by_cases heq : a = b
  · subst heq; simp
  · have hnat := card_Ioc_mod_le_nat (r := r) hd (by omega : a < b)
    have hdiv : (((b - a - 1) / d : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / (d : ℝ) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      rw [le_div_iff₀ hd_pos]
      have h1 : (b - a - 1) / d * d ≤ b - a - 1 := Nat.div_mul_le_self _ _
      have h2 : (b - a - 1) / d * d ≤ b - a := by omega
      exact_mod_cast h2
    have hcast : (((Finset.Ioc a b).filter (fun n => n % d = r)).card : ℝ) ≤
        (((b - a - 1) / d : ℕ) : ℝ) + 1 := by
      have : (((Finset.Ioc a b).filter (fun n => n % d = r)).card : ℝ) ≤
          (((b - a - 1) / d + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at this
      exact this
    linarith

/-- Dyadic odd interval `I(X) = {N ∈ (X / 2, X] | Odd N}`. -/
def dyadicOdd (X : ℕ) : Finset ℕ :=
  (Finset.Ioc (X / 2) X).filter Odd

/-- Target pushforward scale `Y_S = (3^n / 2^S) * X`. -/
noncomputable def targetScale (n S X : ℕ) : ℝ :=
  ((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ) * (X : ℝ)

theorem card_dyadicOdd_le (X : ℕ) : ((dyadicOdd X).card : ℝ) ≤ (X : ℝ) / 4 + 1 := by
  by_cases hX0 : X = 0
  · subst hX0; simp [dyadicOdd]
  · have hlt : X / 2 < X := by omega
    have hflt : dyadicOdd X = (Finset.Ioc (X / 2) X).filter (fun n => n % 2 = 1) := by
      ext n
      simp only [dyadicOdd, Finset.mem_filter, Nat.odd_iff]
    rw [hflt]
    have hnat := card_Ioc_mod_le_nat (a := X / 2) (b := X) (d := 2) (r := 1) (by decide) hlt
    have h4 : 4 * ((X - X / 2 - 1) / 2 + 1) ≤ X + 4 := by omega
    have h4R : (4 : ℝ) * (((Finset.Ioc (X / 2) X).filter (fun n => n % 2 = 1)).card : ℝ) ≤
        (X : ℝ) + 4 := by
      have hnat2 : 4 * ((Finset.Ioc (X / 2) X).filter (fun n => n % 2 = 1)).card ≤ X + 4 :=
        le_trans (Nat.mul_le_mul_left 4 hnat) h4
      exact_mod_cast hnat2
    linarith

private theorem list_sum_ofFn_eq_sum {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

private theorem list_getElem_le_sum {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l[i] ≤ l.sum := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_cons_succ, List.sum_cons]
      have h := ih (by simp at hi; omega)
      omega

private theorem sum_pow_two_sub_one_le (M : ℕ) :
    (∑ S ∈ Finset.range (M + 1), if 1 ≤ S then (2 : ℝ) ^ (S - 1) else 0) ≤ (2 : ℝ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hM1 : 1 ≤ M + 1 := by omega
    rw [Finset.sum_range_succ]
    simp only [hM1, ↓reduceIte, Nat.add_sub_cancel]
    rw [pow_succ]
    linarith

/-- **Lemma 3.1 (`syr_atypical_sum_count_le`)**: exact `2`-adic cylinder tail on `dyadicOdd X`. -/
theorem syr_atypical_sum_count_le {n X : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    (((dyadicOdd X).filter (fun N =>
        C * Real.sqrt (n : ℝ) < |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)|)).card : ℝ) ≤
      ((X : ℝ) / 4) *
        (2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6)))) +
      (2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1 := by
  set lam : ℝ := C * Real.sqrt (n : ℝ)
  have hlam : 0 ≤ lam := by positivity
  set Smax : ℕ := ⌊2 * (n : ℝ) + lam⌋₊
  set goodS : Finset ℕ :=
    (Finset.range (Smax + 1)).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam)
  -- For each `S ∈ goodS`, lower-bound `#{N ∈ dyadicOdd X | (syracuseVals n N).sum = S}`.
  have hgood_fiber : ∀ S ∈ goodS,
      ((X : ℝ) / 4) * ndSumProb n S - (if 1 ≤ S then (2 : ℝ) ^ (S - 1) else 0) ≤
        (((dyadicOdd X).filter (fun N => (syracuseVals n N).sum = S)).card : ℝ) := by
    intro S hS
    have hn0 : n ≠ 0 := by omega
    by_cases hSlt : S < n
    · unfold ndSumProb
      simp only [hn0, hSlt, ↓reduceIte, mul_zero, zero_sub]
      have h1 : (0 : ℝ) ≤ if 1 ≤ S then (2 : ℝ) ^ (S - 1) else 0 := by split_ifs <;> positivity
      have h2 : (0 : ℝ) ≤ (((dyadicOdd X).filter (fun N => (syracuseVals n N).sum = S)).card : ℝ) :=
        Nat.cast_nonneg _
      linarith
    · have hSn : n ≤ S := by omega
      have hS1 : 1 ≤ S := by omega
      let U : Finset (Fin n → Fin S) :=
        Finset.univ.filter (fun u => (∑ i : Fin n, ((u i).val + 1)) = S)
      -- Each `u ∈ U` gives a disjoint residue class `N % 2^(1 + S) = r(u)` inside `dyadicOdd X`.
      let asOf : (Fin n → Fin S) → List ℕ := fun u => List.ofFn (fun i : Fin n => (u i).val + 1)
      have hsub_union :
          U.biUnion (fun u => (dyadicOdd X).filter (fun N => syracuseVals n N = asOf u)) ⊆
            (dyadicOdd X).filter (fun N => (syracuseVals n N).sum = S) := by
        intro N hN
        rcases Finset.mem_biUnion.mp hN with ⟨u, hu, hNu⟩
        simp only [Finset.mem_filter] at hNu ⊢
        refine ⟨hNu.1, ?_⟩
        rw [hNu.2]
        dsimp only [asOf]
        rw [list_sum_ofFn_eq_sum]
        exact (Finset.mem_filter.mp hu).2
      have hdisj : Set.PairwiseDisjoint (U : Set (Fin n → Fin S))
          (fun u => (dyadicOdd X).filter (fun N => syracuseVals n N = asOf u)) := by
        intro u₁ _ u₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro N h1 h2
        have heq1 : syracuseVals n N = asOf u₁ := (Finset.mem_filter.mp h1).2
        have heq2 : syracuseVals n N = asOf u₂ := (Finset.mem_filter.mp h2).2
        have hlist : asOf u₁ = asOf u₂ := heq1.symm.trans heq2
        apply hne
        funext i
        have hget := congrArg (fun l => l[i.val]?) hlist
        simp only [asOf, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, Fin.eta] at hget
        exact Fin.ext (by omega)
      have hcard_ge :
          ∑ u ∈ U, (((dyadicOdd X).filter (fun N => syracuseVals n N = asOf u)).card : ℝ) ≤
            (((dyadicOdd X).filter (fun N => (syracuseVals n N).sum = S)).card : ℝ) := by
        have hnat : ∑ u ∈ U, ((dyadicOdd X).filter (fun N => syracuseVals n N = asOf u)).card ≤
            ((dyadicOdd X).filter (fun N => (syracuseVals n N).sum = S)).card := by
          rw [← Finset.card_biUnion hdisj]
          exact Finset.card_le_card hsub_union
        exact_mod_cast hnat
      have hu_bound : ∀ u ∈ U,
          ((X : ℝ) / 4) * ((2 : ℝ) ^ S)⁻¹ - 1 ≤
            (((dyadicOdd X).filter (fun N => syracuseVals n N = asOf u)).card : ℝ) := by
        intro u hu
        have hsum_as : (asOf u).sum = S := by
          dsimp only [asOf]; rw [list_sum_ofFn_eq_sum]; exact (Finset.mem_filter.mp hu).2
        have hlen_as : (asOf u).length = n := List.length_ofFn
        have hpos_as : ∀ a ∈ asOf u, 1 ≤ a := by
          intro a ha
          rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
          omega
        rcases exists_unique_mod_of_syracuseVals (asOf u) hpos_as with ⟨r, hr_lt, _, hr_iff⟩
        rw [hsum_as] at hr_lt hr_iff
        rw [hlen_as] at hr_iff
        have hflt_eq : (dyadicOdd X).filter (fun N => syracuseVals n N = asOf u) =
            (Finset.Ioc (X / 2) X).filter (fun N => N % 2 ^ (1 + S) = r) := by
          ext N
          simp only [dyadicOdd, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hI, hodd⟩, hvals⟩
            exact ⟨hI, (hr_iff N).mp ⟨hodd, hvals⟩⟩
          · rintro ⟨hI, hmod⟩
            rcases (hr_iff N).mpr hmod with ⟨hodd, hvals⟩
            exact ⟨⟨hI, hodd⟩, hvals⟩
        rw [hflt_eq]
        have hge := card_Ioc_mod_ge_real (a := X / 2) (b := X) (d := 2 ^ (1 + S)) (r := r)
          (Nat.two_pow_pos _) hr_lt (Nat.div_le_self X 2)
        have hXhalf : (X : ℝ) / 2 ≤ ((X - X / 2 : ℕ) : ℝ) := by
          have hnat : X ≤ 2 * (X - X / 2) := by omega
          have hcast : (X : ℝ) ≤ 2 * ((X - X / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        have h2pow : ((2 ^ (1 + S) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ S := by
          push_cast [pow_add, pow_one]; ring
        have hquot : ((X : ℝ) / 4) * ((2 : ℝ) ^ S)⁻¹ ≤
            ((X - X / 2 : ℕ) : ℝ) / ((2 ^ (1 + S) : ℕ) : ℝ) := by
          rw [h2pow]
          have h2S : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
          rw [le_div_iff₀ (by positivity)]
          have hrew : ((X : ℝ) / 4) * ((2 : ℝ) ^ S)⁻¹ * (2 * (2 : ℝ) ^ S) = (X : ℝ) / 2 := by
            field_simp [ne_of_gt h2S]; ring
          linarith
        linarith
      have hsum_u :
          (U.card : ℝ) * (((X : ℝ) / 4) * ((2 : ℝ) ^ S)⁻¹ - 1) ≤
            ∑ u ∈ U, (((dyadicOdd X).filter (fun N => syracuseVals n N = asOf u)).card : ℝ) := by
        calc
          (U.card : ℝ) * (((X : ℝ) / 4) * ((2 : ℝ) ^ S)⁻¹ - 1)
              = ∑ _u ∈ U, (((X : ℝ) / 4) * ((2 : ℝ) ^ S)⁻¹ - 1) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ U, (((dyadicOdd X).filter (fun N => syracuseVals n N = asOf u)).card : ℝ) :=
                Finset.sum_le_sum hu_bound
      have hU_card : U.card = Nat.choose (S - 1) (n - 1) := by
        have h := card_tuples_sum_eq_aux n hn S S le_rfl
        simp only [hSlt, ↓reduceIte] at h
        exact h
      have hprob_eq : (U.card : ℝ) * (((X : ℝ) / 4) * ((2 : ℝ) ^ S)⁻¹) =
          ((X : ℝ) / 4) * ndSumProb n S := by
        rw [hU_card]
        unfold ndSumProb
        simp only [hn0, hSlt, ↓reduceIte]
        ring
      have hchoose_le : (U.card : ℝ) ≤ (2 : ℝ) ^ (S - 1) := by
        rw [hU_card]
        have hnat : Nat.choose (S - 1) (n - 1) ≤ 2 ^ (S - 1) := by
          have hsum := Nat.sum_range_choose (S - 1)
          have hmem : n - 1 ∈ Finset.range (S - 1 + 1) := Finset.mem_range.mpr (by omega)
          exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem) (le_of_eq hsum)
        exact_mod_cast hnat
      simp only [hS1, ↓reduceIte]
      linarith
  -- Sum over `S ∈ goodS` to lower-bound the typical count in `dyadicOdd X`.
  have htyp_card :
      ∑ S ∈ goodS, (((dyadicOdd X).filter (fun N => (syracuseVals n N).sum = S)).card : ℝ) ≤
        (((dyadicOdd X).filter (fun N =>
          |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ lam)).card : ℝ) := by
    have hnat :
        ∑ S ∈ goodS, ((dyadicOdd X).filter (fun N => (syracuseVals n N).sum = S)).card ≤
          ((dyadicOdd X).filter (fun N =>
            |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ lam)).card := by
      rw [← Finset.card_biUnion]
      · apply Finset.card_le_card
        intro N hN
        rcases Finset.mem_biUnion.mp hN with ⟨S, hS, hNS⟩
        simp only [Finset.mem_filter] at hNS ⊢
        refine ⟨hNS.1, ?_⟩
        rw [hNS.2]
        exact (Finset.mem_filter.mp hS).2
      · intro S₁ _ S₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro N h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        exact hne (e1.symm.trans e2)
    exact_mod_cast hnat
  have hsum_good := Finset.sum_le_sum hgood_fiber
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_good
  have hpow_sum :
      (∑ S ∈ goodS, if 1 ≤ S then (2 : ℝ) ^ (S - 1) else 0) ≤ (2 : ℝ) ^ Smax := by
    calc
      (∑ S ∈ goodS, if 1 ≤ S then (2 : ℝ) ^ (S - 1) else 0)
          ≤ ∑ S ∈ Finset.range (Smax + 1), if 1 ≤ S then (2 : ℝ) ^ (S - 1) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by split_ifs <;> positivity)
      _ ≤ (2 : ℝ) ^ Smax := sum_pow_two_sub_one_le Smax
  have hcompl := Finset.card_filter_add_card_filter_not (s := dyadicOdd X)
    (p := fun N => |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ lam)
  have hcomplR :
      (((dyadicOdd X).filter (fun N =>
          |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ lam)).card : ℝ) +
      (((dyadicOdd X).filter (fun N =>
          lam < |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)|)).card : ℝ) =
      ((dyadicOdd X).card : ℝ) := by
    have hnot : (dyadicOdd X).filter (fun N =>
        ¬ |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ lam) =
      (dyadicOdd X).filter (fun N =>
        lam < |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)|) := by
      ext N; simp only [Finset.mem_filter, not_le]
    rw [hnot] at hcompl
    exact_mod_cast hcompl
  have hchern := ndSumProb_two_sided_chernoff hn hlam
  have hlam_sq : lam ^ 2 / (12 * (n : ℝ)) = C ^ 2 / 12 := by
    dsimp only [lam]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
    field_simp [ne_of_gt hn_pos]
  rw [hlam_sq] at hchern
  have hdyad := card_dyadicOdd_le X
  have hX4 : (0 : ℝ) ≤ (X : ℝ) / 4 := by positivity
  have hmul_ch : ((X : ℝ) / 4) * (1 - ∑ S ∈ goodS, ndSumProb n S) ≤
      ((X : ℝ) / 4) * (2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(lam / 6)))) :=
    mul_le_mul_of_nonneg_left hchern hX4
  linarith

private theorem three_pow_mod_two_nd (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem syracuseIter_odd_of_pos {n N : ℕ} (hn : 1 ≤ n) : Odd (syracuseIter n N) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [syracuseIter_succ', Nat.odd_iff]
  exact syracuseStep_mod_two _

private theorem mod_two_mul_three_pow_crt {n M : ℕ} {Y : ZMod (3 ^ n)}
    (hodd : Odd M) (hY : (M : ZMod (3 ^ n)) = Y) :
    M % (2 * 3 ^ n) = if Y.val % 2 = 1 then Y.val else Y.val + 3 ^ n := by
  have h3pos : 0 < 3 ^ n := Nat.pow_pos (by decide)
  have h3odd : 3 ^ n % 2 = 1 := three_pow_mod_two_nd n
  have hMmod3 : M % 3 ^ n = Y.val := by
    have h1 := congrArg ZMod.val hY
    rw [ZMod.val_natCast] at h1
    exact h1
  have hModd : M % 2 = 1 := Nat.odd_iff.mp hodd
  set x := M % (2 * 3 ^ n)
  have hx_lt : x < 2 * 3 ^ n := Nat.mod_lt M (by positivity)
  have hx_mod3 : x % 3 ^ n = Y.val := by
    have hdvd : 3 ^ n ∣ 2 * 3 ^ n := dvd_mul_left _ _
    rw [Nat.mod_mod_of_dvd M hdvd, hMmod3]
  have hx_mod2 : x % 2 = 1 := by
    have hdvd : 2 ∣ 2 * 3 ^ n := dvd_mul_right _ _
    rw [Nat.mod_mod_of_dvd M hdvd, hModd]
  obtain ⟨q, hq_eq⟩ : ∃ q : ℕ, q = x / 3 ^ n := ⟨x / 3 ^ n, rfl⟩
  have hdiv : x = 3 ^ n * q + Y.val := by
    rw [hq_eq, ← hx_mod3]
    exact (Nat.div_add_mod x (3 ^ n)).symm
  have hq_lt : q < 2 := by
    rw [hq_eq, Nat.div_lt_iff_lt_mul h3pos]
    omega
  split_ifs with hYv
  · have hq0 : q = 0 := by
      by_contra hne
      have hq1 : q = 1 := by omega
      rw [hq1, mul_one] at hdiv
      have hm := Nat.add_mod (3 ^ n) Y.val 2
      rw [← hdiv, hx_mod2, h3odd, hYv] at hm
      omega
    rw [hq0, mul_zero, zero_add] at hdiv
    exact hdiv
  · have hq1 : q = 1 := by
      by_contra hne
      have hq0 : q = 0 := by omega
      rw [hq0, mul_zero, zero_add] at hdiv
      omega
    rw [hq1, mul_one] at hdiv
    omega

/-- **Lemma 3.2 (`syr_pushforward_dyadic_bound`)**: exact pushforward bound on `dyadicOdd X`
splitting `ndCondMeasure` into coarse fiber average `avg3` and fine oscillation `osc3`. -/
theorem syr_pushforward_dyadic_bound {E : ℕ → Prop} {m n X : ℕ} {C η_osc : ℝ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hC : 0 ≤ C) (hX : 16 ≤ X) (hη : 0 ≤ η_osc)
    (hX_pow : 8 * 2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ X)
    (hstep : ∀ N ∈ dyadicOdd X, E N →
      |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
      E (syracuseIter n N))
    (hosc : ∀ S : ℕ, |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
      osc3 m n hmn (ndCondMeasure n S) ≤ η_osc) :
    (((dyadicOdd X).filter E).card : ℝ) / ((X : ℝ) / 4) ≤
      2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) +
      (4 * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 4) / (X : ℝ) +
      2 * η_osc +
      4 * ((3 ^ m : ℕ) : ℝ) *
        ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
            (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
          ndSumProb n S *
            ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                  (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
  have hn1 : 1 ≤ n := le_trans hm hmn
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX4_pos : (0 : ℝ) < (X : ℝ) / 4 := by positivity
  set lam : ℝ := C * Real.sqrt (n : ℝ)
  set Smax : ℕ := ⌊2 * (n : ℝ) + lam⌋₊
  set goodS : Finset ℕ :=
    (Finset.range (Smax + 1)).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam)
  -- Split `(dyadicOdd X).filter E` into atypical `|S - 2n| > lam` and typical `|S - 2n| ≤ lam`.
  have hsplit_card :
      (((dyadicOdd X).filter E).card : ℝ) ≤
        (((dyadicOdd X).filter (fun N =>
            lam < |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)|)).card : ℝ) +
        ∑ S ∈ goodS,
          (((dyadicOdd X).filter (fun N => E N ∧ (syracuseVals n N).sum = S)).card : ℝ) := by
    have hnat :
        ((dyadicOdd X).filter E).card ≤
          ((dyadicOdd X).filter (fun N =>
              lam < |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)|)).card +
          ∑ S ∈ goodS,
            ((dyadicOdd X).filter (fun N => E N ∧ (syracuseVals n N).sum = S)).card := by
      have hdisj : Set.PairwiseDisjoint (goodS : Set ℕ)
          (fun S => (dyadicOdd X).filter (fun N => E N ∧ (syracuseVals n N).sum = S)) := by
        intro S₁ _ S₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro N h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
      rw [← Finset.card_biUnion hdisj]
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro N hN
      simp only [Finset.mem_filter] at hN
      rw [Finset.mem_union]
      by_cases htyp : |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ lam
      · right
        rw [Finset.mem_biUnion]
        have hle_Smax : (syracuseVals n N).sum ≤ Smax := by
          apply Nat.le_floor
          linarith [(abs_le.mp htyp).2]
        refine ⟨(syracuseVals n N).sum,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htyp⟩,
          Finset.mem_filter.mpr ⟨hN.1, hN.2, rfl⟩⟩
      · left
        exact Finset.mem_filter.mpr ⟨hN.1, lt_of_not_ge htyp⟩
    exact_mod_cast hnat
  -- Fixed-`S` pushforward bound for every `S ∈ goodS`.
  have hS_bound : ∀ S ∈ goodS,
      (((dyadicOdd X).filter (fun N => E N ∧ (syracuseVals n N).sum = S)).card : ℝ) /
        ((X : ℝ) / 4) ≤
      2 * ndSumProb n S * η_osc +
      4 * ((3 ^ m : ℕ) : ℝ) * ndSumProb n S *
        ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
            (fun M => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
              (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
    intro S hS
    have hS_cond : |(S : ℝ) - 2 * (n : ℝ)| ≤ lam := (Finset.mem_filter.mp hS).2
    have hS_le_Smax : S ≤ Smax := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hS).1
      omega
    set YS : ℝ := targetScale n S X
    have hYS_pos : 0 < YS := by
      unfold YS targetScale
      positivity
    by_cases hSlt : S < n
    · -- No `N ∈ dyadicOdd X` has `(syracuseVals n N).sum = S` since each entry is `≥ 1`.
      have hempty : (dyadicOdd X).filter (fun N => E N ∧ (syracuseVals n N).sum = S) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro N hN ⟨_, hsum⟩
        have hodd : Odd N := (Finset.mem_filter.mp hN).2
        have hpos := syracuseVals_pos_of_odd (k := n) hodd
        have hge : (syracuseVals n N).length ≤ (syracuseVals n N).sum := by
          have : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → l.length ≤ l.sum := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons a rest ih =>
              intro hp
              simp only [List.length_cons, List.sum_cons]
              have ha := hp a (by simp)
              have hr := ih (fun b hb => hp b (by simp [hb]))
              omega
          exact this _ hpos
        rw [syracuseVals_length] at hge
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      have h1 : 0 ≤ 2 * ndSumProb n S * η_osc := mul_nonneg (mul_nonneg (by norm_num) (ndSumProb_nonneg n S)) hη
      have h2 : 0 ≤ 4 * ((3 ^ m : ℕ) : ℝ) * ndSumProb n S *
          ((((Finset.range (⌊2 * YS⌋₊ + 1)).filter
            (fun M => E M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) / YS) := by
        exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (ndSumProb_nonneg n S))
          (div_nonneg (Nat.cast_nonneg _) (le_of_lt hYS_pos))
      linarith
    · have hSn : n ≤ S := by omega
      have h8_2S : 8 * 2 ^ S ≤ X :=
        le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hS_le_Smax)) hX_pow
      have h8_2SR : 8 * ((2 ^ S : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h8_2S
      have h3n_le_YS : 8 * ((3 ^ n : ℕ) : ℝ) ≤ YS := by
        unfold YS targetScale
        have h2pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
        rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
        have h3nn : (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) := by positivity
        nlinarith
      -- Target `M`-set `Mset ⊆ (YS / 2, YS + 3^n] ∩ Odd`.
      let Mset : Finset ℕ :=
        (Finset.range (⌊YS + ((3 ^ n : ℕ) : ℝ)⌋₊ + 1)).filter
          (fun M => YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ YS + ((3 ^ n : ℕ) : ℝ) ∧ Odd M)
      -- Inject `{N ∈ dyadicOdd X | E N ∧ (syracuseVals n N).sum = S}` into
      -- `(Mset.filter E).sigma (fun M => fiber_u(M))`.
      let fiberU : ℕ → Finset (Fin n → Fin S) := fun M =>
        Finset.univ.filter (fun u : Fin n → Fin S =>
          (∑ i : Fin n, ((u i).val + 1)) = S ∧ syrPrefixMod n u = (M : ZMod (3 ^ n)))
      let mapN : ℕ → Σ _M : ℕ, (Fin n → Fin S) := fun N =>
        ⟨syracuseIter n N, fun i : Fin n =>
          if h : (syracuseVals n N)[i.rev.val]?.getD 1 - 1 < S then
            ⟨(syracuseVals n N)[i.rev.val]?.getD 1 - 1, h⟩
          else ⟨0, by omega⟩⟩
      have hcard_sigma :
          ((dyadicOdd X).filter (fun N => E N ∧ (syracuseVals n N).sum = S)).card ≤
            ((Mset.filter E).sigma fiberU).card := by
        refine Finset.card_le_card_of_injOn mapN ?_ ?_
        · intro N hN
          simp only [Finset.mem_coe, Finset.mem_filter] at hN ⊢
          rcases hN with ⟨hN_dyad, hEN, hsumN⟩
          have hN_Ioc := (Finset.mem_filter.mp hN_dyad).1
          have hN_odd : Odd N := (Finset.mem_filter.mp hN_dyad).2
          have hN_lo : X / 2 < N := (Finset.mem_Ioc.mp hN_Ioc).1
          have hN_hi : N ≤ X := (Finset.mem_Ioc.mp hN_Ioc).2
          set M := syracuseIter n N
          set as := syracuseVals n N
          have hEM : E M := hstep N hN_dyad hEN (by rwa [hsumN])
          have hModd : Odd M := syracuseIter_odd_of_pos hn1
          have haff := syracuseIter_affine_eq n N
          rw [hsumN] at haff
          have haffR : ((2 ^ S : ℕ) : ℝ) * (M : ℝ) =
              ((3 ^ n : ℕ) : ℝ) * (N : ℝ) + (syrAffineConst as : ℝ) := by
            exact_mod_cast haff
          have hN_gt_half : (X : ℝ) / 2 < (N : ℝ) := by
            have hnat : X < 2 * N := by omega
            have hcast : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast hnat
            linarith
          have hM_lo : YS / 2 < (M : ℝ) := by
            have h2pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
            have h3pos : (0 : ℝ) < ((3 ^ n : ℕ) : ℝ) := by positivity
            have hc_nn : (0 : ℝ) ≤ (syrAffineConst as : ℝ) := Nat.cast_nonneg _
            unfold YS targetScale
            have hmul : ((2 ^ S : ℕ) : ℝ) * ((((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ) * (X : ℝ)) / 2) =
                ((3 ^ n : ℕ) : ℝ) * ((X : ℝ) / 2) := by
              field_simp [ne_of_gt h2pos]
            nlinarith
          have hM_hi : (M : ℝ) ≤ YS + ((3 ^ n : ℕ) : ℝ) := by
            have hc_lt : syrAffineConst as < 3 ^ n * 2 ^ S := by
              have h := syrAffineConst_lt as
              rwa [syracuseVals_length, hsumN] at h
            have hc_ltR : (syrAffineConst as : ℝ) < ((3 ^ n : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) := by
              exact_mod_cast hc_lt
            have h2pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
            have hNR : (N : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hN_hi
            have h3nn : (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) := by positivity
            unfold YS targetScale
            have hmul : ((2 ^ S : ℕ) : ℝ) *
                (((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ) * (X : ℝ) + ((3 ^ n : ℕ) : ℝ)) =
                ((3 ^ n : ℕ) : ℝ) * (X : ℝ) + ((3 ^ n : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) := by
              field_simp [ne_of_gt h2pos]
            nlinarith
          have hM_mem : M ∈ Mset.filter E := by
            simp only [Mset, Finset.mem_filter, Finset.mem_range]
            refine ⟨⟨?_, hM_lo, hM_hi, hModd⟩, hEM⟩
            have hle : M ≤ ⌊YS + ((3 ^ n : ℕ) : ℝ)⌋₊ := Nat.le_floor hM_hi
            omega
          -- Verify `u` has sum `S` and `syrPrefixMod n u = (M : ZMod (3^n))`.
          set u := (mapN N).2
          have hlen_as : as.length = n := syracuseVals_length n N
          have hpos_as : ∀ a ∈ as, 1 ≤ a := syracuseVals_pos_of_odd hN_odd
          have hu_val : ∀ i : Fin n, (u i).val + 1 = as[i.rev.val]'(by rw [hlen_as]; exact i.rev.isLt) := by
            intro i
            have hi : i.rev.val < as.length := by rw [hlen_as]; exact i.rev.isLt
            have hgetD : (as[i.rev.val]?).getD 1 = as[i.rev.val]'hi := by
              rw [List.getElem?_eq_getElem hi]; rfl
            have ha_ge1 : 1 ≤ as[i.rev.val]'hi := hpos_as _ (List.getElem_mem hi)
            have ha_leS : as[i.rev.val]'hi ≤ S := by
              rw [← hsumN]; exact list_getElem_le_sum hi
            have hltS : (as[i.rev.val]?).getD 1 - 1 < S := by rw [hgetD]; omega
            dsimp only [u, mapN]
            change (if h : (as[i.rev.val]?).getD 1 - 1 < S then
              (⟨(as[i.rev.val]?).getD 1 - 1, h⟩ : Fin S) else ⟨0, by omega⟩).val + 1 = as[i.rev.val]'hi
            simp only [hltS, ↓reduceDIte]
            rw [hgetD]
            omega
          have hlist_rev : List.ofFn (fun i : Fin n => (u i.rev).val + 1) = as := by
            refine List.ext_getElem ?_ ?_
            · rw [List.length_ofFn, hlen_as]
            · intro i hi1 hi2
              rw [List.getElem_ofFn]
              have h := hu_val (⟨i, by rw [List.length_ofFn] at hi1; exact hi1⟩ : Fin n).rev
              simp only [Fin.rev_rev] at h
              exact h
          have hu_sum : (∑ i : Fin n, ((u i).val + 1)) = S := by
            have hrev_sum : (∑ i : Fin n, ((u i).val + 1)) =
                ∑ i : Fin n, ((u i.rev).val + 1) :=
              (Equiv.sum_comp Fin.revPerm (fun i : Fin n => (u i).val + 1)).symm
            rw [hrev_sum, ← list_sum_ofFn_eq_sum, hlist_rev, hsumN]
          have hu_mod : syrPrefixMod n u = (M : ZMod (3 ^ n)) := by
            rw [syrPrefixMod_eq_syrWalkMod_rev, hlist_rev]
            have hcast : (((2 ^ S * M : ℕ) : ZMod (3 ^ n))) =
                (((3 ^ n * N + syrAffineConst as : ℕ) : ZMod (3 ^ n))) := by
              rw [haff]
            push_cast at hcast
            have h3zero : ((3 : ZMod (3 ^ n)) ^ n) = 0 := by
              have h0 : ((3 ^ n : ℕ) : ZMod (3 ^ n)) = 0 := ZMod.natCast_self (3 ^ n)
              rw [Nat.cast_pow, Nat.cast_ofNat] at h0
              exact h0
            rw [h3zero, zero_mul, zero_add, syrAffineConst_mod_three_pow, hsumN] at hcast
            have hmul := congrArg (fun z : ZMod (3 ^ n) => inv2ModThreePow n ^ S * z) hcast
            have hcancel : inv2ModThreePow n ^ S * (2 : ZMod (3 ^ n)) ^ S = 1 := by
              rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
            calc
              syrWalkMod n as 0
                  = 1 * syrWalkMod n as 0 := (one_mul _).symm
              _ = (inv2ModThreePow n ^ S * (2 : ZMod (3 ^ n)) ^ S) * syrWalkMod n as 0 := by
                    rw [hcancel]
              _ = inv2ModThreePow n ^ S * ((2 : ZMod (3 ^ n)) ^ S * syrWalkMod n as 0) := by ring
              _ = inv2ModThreePow n ^ S * ((2 : ZMod (3 ^ n)) ^ S * (M : ZMod (3 ^ n))) :=
                    hmul.symm
              _ = (inv2ModThreePow n ^ S * (2 : ZMod (3 ^ n)) ^ S) * (M : ZMod (3 ^ n)) := by ring
              _ = (M : ZMod (3 ^ n)) := by rw [hcancel, one_mul]
          rw [Finset.mem_sigma]
          exact ⟨hM_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_sum, hu_mod⟩⟩
        · intro N₁ hN₁ N₂ hN₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter] at hN₁ hN₂
          have hM_eq : syracuseIter n N₁ = syracuseIter n N₂ := congrArg Sigma.fst heq
          have hu_eq : (mapN N₁).2 = (mapN N₂).2 := by
            have hsig := (Sigma.mk.inj_iff.mp heq).2
            exact eq_of_heq hsig
          have hvals_eq : syracuseVals n N₁ = syracuseVals n N₂ := by
            have hlen₁ : (syracuseVals n N₁).length = n := syracuseVals_length n N₁
            have hlen₂ : (syracuseVals n N₂).length = n := syracuseVals_length n N₂
            have hpos₁ := syracuseVals_pos_of_odd (k := n) (Finset.mem_filter.mp hN₁.1).2
            have hpos₂ := syracuseVals_pos_of_odd (k := n) (Finset.mem_filter.mp hN₂.1).2
            refine List.ext_getElem (by omega) fun i hi₁ hi₂ => ?_
            let j : Fin n := (⟨i, by omega⟩ : Fin n).rev
            have hj := congrArg Fin.val (congrFun hu_eq j)
            have hrev : j.rev.val = i := by simp [j]
            have hget₁ : ((syracuseVals n N₁)[j.rev.val]?).getD 1 = (syracuseVals n N₁)[i]'hi₁ := by
              rw [hrev, List.getElem?_eq_getElem hi₁]; rfl
            have hget₂ : ((syracuseVals n N₂)[j.rev.val]?).getD 1 = (syracuseVals n N₂)[i]'hi₂ := by
              rw [hrev, List.getElem?_eq_getElem hi₂]; rfl
            have ha₁ : 1 ≤ (syracuseVals n N₁)[i]'hi₁ := hpos₁ _ (List.getElem_mem hi₁)
            have ha₂ : 1 ≤ (syracuseVals n N₂)[i]'hi₂ := hpos₂ _ (List.getElem_mem hi₂)
            have hle₁ : (syracuseVals n N₁)[i]'hi₁ ≤ S := by
              rw [← hN₁.2.2]; exact list_getElem_le_sum hi₁
            have hle₂ : (syracuseVals n N₂)[i]'hi₂ ≤ S := by
              rw [← hN₂.2.2]; exact list_getElem_le_sum hi₂
            have hlt₁ : ((syracuseVals n N₁)[j.rev.val]?).getD 1 - 1 < S := by rw [hget₁]; omega
            have hlt₂ : ((syracuseVals n N₂)[j.rev.val]?).getD 1 - 1 < S := by rw [hget₂]; omega
            dsimp only [mapN] at hj
            simp only [hlt₁, hlt₂, ↓reduceDIte] at hj
            rw [hget₁, hget₂] at hj
            omega
          have haff₁ := syracuseIter_affine_eq n N₁
          have haff₂ := syracuseIter_affine_eq n N₂
          rw [hvals_eq, hM_eq] at haff₁
          have h3mul : 3 ^ n * N₁ = 3 ^ n * N₂ := by omega
          exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h3mul
      -- Translate `card_sigma` to `2^S * ndSumProb n S * ∑ M ∈ Mset.filter E, ndCondMeasure n S M`.
      have hcard_cond :
          (((dyadicOdd X).filter (fun N => E N ∧ (syracuseVals n N).sum = S)).card : ℝ) ≤
            (2 : ℝ) ^ S * ndSumProb n S *
              ∑ M ∈ Mset.filter E, ndCondMeasure n S (M : ZMod (3 ^ n)) := by
        rw [Finset.card_sigma] at hcard_sigma
        have hcast : (((dyadicOdd X).filter (fun N => E N ∧ (syracuseVals n N).sum = S)).card : ℝ) ≤
            ∑ M ∈ Mset.filter E, ((fiberU M).card : ℝ) := by
          exact_mod_cast hcard_sigma
        have hfib_eq : ∀ M : ℕ,
            ((fiberU M).card : ℝ) =
              (2 : ℝ) ^ S * ndSumProb n S * ndCondMeasure n S (M : ZMod (3 ^ n)) := by
          intro M
          have hprob_ne : ndSumProb n S ≠ 0 := ne_of_gt (ndSumProb_pos hn1 hSn)
          have hn0 : n ≠ 0 := by omega
          have hW : ndSumWeight n S (M : ZMod (3 ^ n)) =
              ((fiberU M).card : ℝ) * ((2 : ℝ) ^ S)⁻¹ := by
            unfold ndSumWeight
            simp only [hn0, ↓reduceIte]
            rw [Finset.sum_const, nsmul_eq_mul]
          unfold ndCondMeasure
          rw [hW]
          have h2S : (2 : ℝ) ^ S ≠ 0 := by positivity
          field_simp [hprob_ne, h2S]
        simp_rw [hfib_eq, ← Finset.mul_sum] at hcast
        exact hcast
      -- Divide by `X / 4` and apply `ndCondMeasure ≤ avg3 + |ndCondMeasure - avg3|`.
      have hratio_id : (2 : ℝ) ^ S / ((X : ℝ) / 4) = 4 * ((3 ^ n : ℕ) : ℝ) / YS := by
        unfold YS targetScale
        have h2S : ((2 ^ S : ℕ) : ℝ) = (2 : ℝ) ^ S := by push_cast; rfl
        rw [h2S]
        have h2pos : (2 : ℝ) ^ S ≠ 0 := by positivity
        have h3pos : ((3 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [h2pos, h3pos, ne_of_gt hX_pos]
      have hdiv_step :
          (((dyadicOdd X).filter (fun N => E N ∧ (syracuseVals n N).sum = S)).card : ℝ) /
            ((X : ℝ) / 4) ≤
          ndSumProb n S * (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
            ((∑ M ∈ Mset.filter E, avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n))) +
             (∑ M ∈ Mset.filter E,
               |ndCondMeasure n S (M : ZMod (3 ^ n)) -
                 avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n))|)) := by
        have h1 : (((dyadicOdd X).filter (fun N => E N ∧ (syracuseVals n N).sum = S)).card : ℝ) /
            ((X : ℝ) / 4) ≤
            ndSumProb n S * (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
              ∑ M ∈ Mset.filter E, ndCondMeasure n S (M : ZMod (3 ^ n)) := by
          have h := div_le_div_of_nonneg_right hcard_cond (le_of_lt hX4_pos)
          have hrew : ((2 : ℝ) ^ S * ndSumProb n S *
              ∑ M ∈ Mset.filter E, ndCondMeasure n S (M : ZMod (3 ^ n))) / ((X : ℝ) / 4) =
              ndSumProb n S * ((2 : ℝ) ^ S / ((X : ℝ) / 4)) *
                ∑ M ∈ Mset.filter E, ndCondMeasure n S (M : ZMod (3 ^ n)) := by ring
          rw [hrew, hratio_id] at h
          exact h
        have htri : ∑ M ∈ Mset.filter E, ndCondMeasure n S (M : ZMod (3 ^ n)) ≤
            (∑ M ∈ Mset.filter E, avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n))) +
            (∑ M ∈ Mset.filter E,
              |ndCondMeasure n S (M : ZMod (3 ^ n)) -
                avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n))|) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro M _
          have habs := le_abs_self
            (ndCondMeasure n S (M : ZMod (3 ^ n)) -
              avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n)))
          linarith
        have hfac_nn : 0 ≤ ndSumProb n S * (4 * ((3 ^ n : ℕ) : ℝ) / YS) :=
          mul_nonneg (ndSumProb_nonneg n S) (by positivity)
        exact le_trans h1 (mul_le_mul_of_nonneg_left htri hfac_nn)
      -- Coarse part bound.
      have hcoarse :
          ndSumProb n S * (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
            (∑ M ∈ Mset.filter E, avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n))) ≤
          4 * ((3 ^ m : ℕ) : ℝ) * ndSumProb n S *
            ((((Finset.range (⌊2 * YS⌋₊ + 1)).filter
                (fun M => E M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) / YS) := by
        have havg_sum :
            ∑ M ∈ Mset.filter E, avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n)) ≤
              ((Mset.filter E).card : ℝ) * (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ := by
          calc
            ∑ M ∈ Mset.filter E, avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n))
                ≤ ∑ _M ∈ Mset.filter E, (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ :=
                  Finset.sum_le_sum fun M _ => avg3_ndCondMeasure_le hm hmn hSn _
            _ = ((Mset.filter E).card : ℝ) * (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        have hMsub : Mset.filter E ⊆
            (Finset.range (⌊2 * YS⌋₊ + 1)).filter
              (fun M => E M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS) := by
          intro M hM
          simp only [Mset, Finset.mem_filter, Finset.mem_range] at hM ⊢
          have hM_2YS : (M : ℝ) ≤ 2 * YS := by linarith
          refine ⟨?_, hM.2, hM.1.2.1, hM_2YS⟩
          have hle : M ≤ ⌊2 * YS⌋₊ := Nat.le_floor hM_2YS
          omega
        have hcard_le : ((Mset.filter E).card : ℝ) ≤
            (((Finset.range (⌊2 * YS⌋₊ + 1)).filter
              (fun M => E M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hMsub
        have h3pow : ((3 ^ n : ℕ) : ℝ) * (((3 ^ (n - m) : ℕ) : ℝ))⁻¹ = ((3 ^ m : ℕ) : ℝ) := by
          have hnat : 3 ^ n = 3 ^ m * 3 ^ (n - m) := by rw [← pow_add, Nat.add_sub_of_le hmn]
          have hcast : ((3 ^ n : ℕ) : ℝ) = ((3 ^ m : ℕ) : ℝ) * ((3 ^ (n - m) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          have hne : ((3 ^ (n - m) : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hcast]
          field_simp [hne]
        have hfac_nn : 0 ≤ ndSumProb n S * (4 * ((3 ^ n : ℕ) : ℝ) / YS) :=
          mul_nonneg (ndSumProb_nonneg n S) (by positivity)
        calc
          ndSumProb n S * (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
              (∑ M ∈ Mset.filter E, avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n)))
              ≤ ndSumProb n S * (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
                  (((Mset.filter E).card : ℝ) * (((3 ^ (n - m) : ℕ) : ℝ))⁻¹) :=
                mul_le_mul_of_nonneg_left havg_sum hfac_nn
          _ = 4 * (((3 ^ n : ℕ) : ℝ) * (((3 ^ (n - m) : ℕ) : ℝ))⁻¹) *
                ndSumProb n S * (((Mset.filter E).card : ℝ) / YS) := by ring
          _ = 4 * ((3 ^ m : ℕ) : ℝ) * ndSumProb n S * (((Mset.filter E).card : ℝ) / YS) := by
                rw [h3pow]
          _ ≤ 4 * ((3 ^ m : ℕ) : ℝ) * ndSumProb n S *
                ((((Finset.range (⌊2 * YS⌋₊ + 1)).filter
                  (fun M => E M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) / YS) := by
                apply mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hcard_le (le_of_lt hYS_pos))
                exact mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (ndSumProb_nonneg n S)
      -- Fine oscillation part bound via CRT mod `2 * 3^n`.
      have hfine :
          ndSumProb n S * (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
            (∑ M ∈ Mset.filter E,
              |ndCondMeasure n S (M : ZMod (3 ^ n)) -
                avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n))|) ≤
          2 * ndSumProb n S * η_osc := by
        have hdrop :
            ∑ M ∈ Mset.filter E,
              |ndCondMeasure n S (M : ZMod (3 ^ n)) -
                avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n))| ≤
            ∑ Y : ZMod (3 ^ n),
              ((Mset.filter (fun M : ℕ => (M : ZMod (3 ^ n)) = Y)).card : ℝ) *
                |ndCondMeasure n S Y - avg3 m n hmn (ndCondMeasure n S) Y| := by
          have h1 :
              ∑ M ∈ Mset.filter E,
                |ndCondMeasure n S (M : ZMod (3 ^ n)) -
                  avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n))| ≤
              ∑ M ∈ Mset,
                |ndCondMeasure n S (M : ZMod (3 ^ n)) -
                  avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n))| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => abs_nonneg _)
          rw [← Finset.sum_fiberwise_of_maps_to
            (s := Mset) (t := (Finset.univ : Finset (ZMod (3 ^ n))))
            (g := fun M : ℕ => (M : ZMod (3 ^ n)))
            (fun _ _ => Finset.mem_univ _)] at h1
          refine le_trans h1 (le_of_eq ?_)
          apply Finset.sum_congr rfl
          intro Y _
          have hcongr :
              ∑ M ∈ Mset.filter (fun M : ℕ => (M : ZMod (3 ^ n)) = Y),
                |ndCondMeasure n S (M : ZMod (3 ^ n)) -
                  avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n))| =
              ∑ _M ∈ Mset.filter (fun M : ℕ => (M : ZMod (3 ^ n)) = Y),
                |ndCondMeasure n S Y - avg3 m n hmn (ndCondMeasure n S) Y| :=
            Finset.sum_congr rfl fun M hM => by rw [(Finset.mem_filter.mp hM).2]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        have hfiber_card : ∀ Y : ZMod (3 ^ n),
            ((Mset.filter (fun M : ℕ => (M : ZMod (3 ^ n)) = Y)).card : ℝ) ≤
              YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 2 := by
          intro Y
          let a : ℕ := ⌊YS / 2⌋₊
          let b : ℕ := ⌊YS + ((3 ^ n : ℕ) : ℝ)⌋₊
          have hab : a ≤ b := Nat.floor_mono (by
            have h3nn : (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) := by positivity
            linarith)
          let r : ℕ := if Y.val % 2 = 1 then Y.val else Y.val + 3 ^ n
          have hsub : Mset.filter (fun M : ℕ => (M : ZMod (3 ^ n)) = Y) ⊆
              (Finset.Ioc a b).filter (fun M : ℕ => M % (2 * 3 ^ n) = r) := by
            intro M hM
            simp only [Mset, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hM ⊢
            refine ⟨⟨(Nat.floor_lt (by positivity)).mpr hM.1.2.1,
              Nat.le_floor hM.1.2.2.1⟩, ?_⟩
            exact mod_two_mul_three_pow_crt hM.1.2.2.2 hM.2
          have hle1 : ((Mset.filter (fun M : ℕ => (M : ZMod (3 ^ n)) = Y)).card : ℝ) ≤
              (((Finset.Ioc a b).filter (fun M : ℕ => M % (2 * 3 ^ n) = r)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          have hle2 := card_Ioc_mod_le_real (a := a) (b := b) (d := 2 * 3 ^ n) (r := r)
            (by positivity) hab
          have hba : ((b - a : ℕ) : ℝ) ≤ YS / 2 + 2 * ((3 ^ n : ℕ) : ℝ) := by
            rw [Nat.cast_sub hab]
            have hb_le : (b : ℝ) ≤ YS + ((3 ^ n : ℕ) : ℝ) := Nat.floor_le (by positivity)
            have ha_gt : YS / 2 < (a : ℝ) + 1 := Nat.lt_floor_add_one (YS / 2)
            have h3ge1 : (1 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ) := by
              exact_mod_cast Nat.one_le_pow n 3 (by decide)
            linarith
          have hfrac : ((b - a : ℕ) : ℝ) / ((2 * 3 ^ n : ℕ) : ℝ) + 1 ≤
              YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 2 := by
            have h1 : ((b - a : ℕ) : ℝ) / ((2 * 3 ^ n : ℕ) : ℝ) ≤
                (YS / 2 + 2 * ((3 ^ n : ℕ) : ℝ)) / (2 * ((3 ^ n : ℕ) : ℝ)) := by
              rw [Nat.cast_mul, Nat.cast_ofNat]
              exact div_le_div_of_nonneg_right hba (by positivity)
            have h2 : (YS / 2 + 2 * ((3 ^ n : ℕ) : ℝ)) / (2 * ((3 ^ n : ℕ) : ℝ)) =
                YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 1 := by
              have h3ne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [h3ne]
              ring
            linarith
          linarith
        have hosc_sum :
            ∑ Y : ZMod (3 ^ n),
              ((Mset.filter (fun M : ℕ => (M : ZMod (3 ^ n)) = Y)).card : ℝ) *
                |ndCondMeasure n S Y - avg3 m n hmn (ndCondMeasure n S) Y| ≤
            (YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 2) * osc3 m n hmn (ndCondMeasure n S) := by
          unfold osc3
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun Y _ =>
            mul_le_mul_of_nonneg_right (hfiber_card Y) (abs_nonneg _)
        have hmult_le :
            (4 * ((3 ^ n : ℕ) : ℝ) / YS) * (YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 2) ≤ 2 := by
          have h3ne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
          have hrew : (4 * ((3 ^ n : ℕ) : ℝ) / YS) * (YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 2) =
              1 + 8 * ((3 ^ n : ℕ) : ℝ) / YS := by
            field_simp [h3ne, ne_of_gt hYS_pos]
            ring
          rw [hrew]
          have hdiv1 : 8 * ((3 ^ n : ℕ) : ℝ) / YS ≤ 1 := by
            rw [div_le_one hYS_pos]
            exact h3n_le_YS
          linarith
        have hosc_le : osc3 m n hmn (ndCondMeasure n S) ≤ η_osc := hosc S hS_cond
        have hosc_nn : 0 ≤ osc3 m n hmn (ndCondMeasure n S) := by
          unfold osc3; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hfac_nn : 0 ≤ ndSumProb n S * (4 * ((3 ^ n : ℕ) : ℝ) / YS) :=
          mul_nonneg (ndSumProb_nonneg n S) (by positivity)
        calc
          ndSumProb n S * (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
              (∑ M ∈ Mset.filter E,
                |ndCondMeasure n S (M : ZMod (3 ^ n)) -
                  avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n))|)
              ≤ ndSumProb n S * (4 * ((3 ^ n : ℕ) : ℝ) / YS) *
                  ((YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 2) * osc3 m n hmn (ndCondMeasure n S)) :=
                mul_le_mul_of_nonneg_left (le_trans hdrop hosc_sum) hfac_nn
          _ = ndSumProb n S *
                ((4 * ((3 ^ n : ℕ) : ℝ) / YS) * (YS / (4 * ((3 ^ n : ℕ) : ℝ)) + 2)) *
                osc3 m n hmn (ndCondMeasure n S) := by ring
          _ ≤ ndSumProb n S * 2 * osc3 m n hmn (ndCondMeasure n S) := by
                apply mul_le_mul_of_nonneg_right _ hosc_nn
                exact mul_le_mul_of_nonneg_left hmult_le (ndSumProb_nonneg n S)
          _ ≤ ndSumProb n S * 2 * η_osc := by
                apply mul_le_mul_of_nonneg_left hosc_le
                exact mul_nonneg (ndSumProb_nonneg n S) (by norm_num)
          _ = 2 * ndSumProb n S * η_osc := by ring
      -- Combine coarse and fine bounds.
      have hdist := mul_add (ndSumProb n S * (4 * ((3 ^ n : ℕ) : ℝ) / YS))
        (∑ M ∈ Mset.filter E, avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n)))
        (∑ M ∈ Mset.filter E,
          |ndCondMeasure n S (M : ZMod (3 ^ n)) -
            avg3 m n hmn (ndCondMeasure n S) (M : ZMod (3 ^ n))|)
      rw [hdist] at hdiv_step
      linarith
  -- Assemble Term A (Lemma 3.1) and Term B (sum of `hS_bound` over `S ∈ goodS`).
  have hdiv_all := div_le_div_of_nonneg_right hsplit_card (le_of_lt hX4_pos)
  rw [add_div, Finset.sum_div] at hdiv_all
  have htermA := div_le_div_of_nonneg_right (syr_atypical_sum_count_le (X := X) hn1 hC)
    (le_of_lt hX4_pos)
  have htermA_simp :
      (((X : ℝ) / 4) *
          (2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6)))) +
        (2 : ℝ) ^ Smax + 1) / ((X : ℝ) / 4) =
      2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) +
        (4 * (2 : ℝ) ^ Smax + 4) / (X : ℝ) := by
    field_simp [ne_of_gt hX_pos]
    ring
  rw [htermA_simp] at htermA
  have hsumB := Finset.sum_le_sum hS_bound
  rw [Finset.sum_add_distrib] at hsumB
  have hosc_tot : ∑ S ∈ goodS, 2 * ndSumProb n S * η_osc ≤ 2 * η_osc := by
    have hrew : ∑ S ∈ goodS, 2 * ndSumProb n S * η_osc =
        (2 * η_osc) * ∑ S ∈ goodS, ndSumProb n S := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro S _; ring
    rw [hrew]
    calc
      (2 * η_osc) * ∑ S ∈ goodS, ndSumProb n S ≤ (2 * η_osc) * 1 :=
        mul_le_mul_of_nonneg_left (sum_ndSumProb_le_one n goodS) (by linarith)
      _ = 2 * η_osc := mul_one _
  have hcoarse_rew :
      ∑ S ∈ goodS,
        4 * ((3 ^ m : ℕ) : ℝ) * ndSumProb n S *
          ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
              (fun M => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) =
      4 * ((3 ^ m : ℕ) : ℝ) *
        ∑ S ∈ goodS,
          ndSumProb n S *
            ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                (fun M => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                  (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro S _; ring
  rw [hcoarse_rew] at hsumB
  linarith

private theorem card_filter_abs_sub_le (F : Finset ℕ) (c R : ℝ) (hR : 0 ≤ R) :
    ((F.filter (fun k : ℕ => |(k : ℝ) - c| ≤ R)).card : ℝ) ≤ 2 * R + 1 := by
  set s := F.filter (fun k : ℕ => |(k : ℝ) - c| ≤ R)
  by_cases hne : s.Nonempty
  · set kmin := s.min' hne
    set kmax := s.max' hne
    have hmin_le : kmin ≤ kmax := Finset.min'_le s kmax (Finset.max'_mem s hne)
    have hsub : s ⊆ Finset.Icc kmin kmax := fun k hk =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le s k hk, Finset.le_max' s k hk⟩
    have hcard : s.card ≤ kmax - kmin + 1 := by
      have h := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h
      omega
    have hmin_c : |(kmin : ℝ) - c| ≤ R := (Finset.mem_filter.mp (Finset.min'_mem s hne)).2
    have hmax_c : |(kmax : ℝ) - c| ≤ R := (Finset.mem_filter.mp (Finset.max'_mem s hne)).2
    have hlo := (abs_le.mp hmin_c).1
    have hhi := (abs_le.mp hmax_c).2
    have hcast : (s.card : ℝ) ≤ ((kmax - kmin + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hmin_le] at hcast
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    linarith

/-- Pointwise overlap-weight bound `W(M) ≤ 45 * C + 18` factored out of Lemma 3.3 for fast
kernel elaboration. -/
private theorem overlap_weight_le {C : ℝ} (hC : 0 ≤ C) {X M n₁ n₂ : ℕ}
    (hX : 1 ≤ X) (hM : 1 ≤ M) (hn1 : 1 ≤ n₁) (hn2_9 : n₂ ≤ 9 * n₁) :
    ∑ n ∈ Finset.Icc n₁ n₂,
      ∑ S ∈ ((Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
          (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ))).filter
          (fun S : ℕ => targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X),
        ndSumProb n S ≤
      45 * C + 18 := by
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set u : ℝ := Real.log ((X : ℝ) / (M : ℝ)) / Real.log 2
  set α : ℝ := 2 - Real.log 3 / Real.log 2
  have hα_gt : (2 / 5 : ℝ) < α := by
    dsimp only [α]; linarith [log_three_div_log_two_lt]
  have hα_pos : 0 < α := by linarith
  have hS_loc : ∀ n S : ℕ,
      targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X →
      |(S : ℝ) - (u + (n : ℝ) * (Real.log 3 / Real.log 2))| ≤ 1 := by
    intro n S ⟨hlo, hhi⟩
    have hYS_pos : 0 < targetScale n S X := by unfold targetScale; positivity
    have hlog_eq : Real.log (targetScale n S X / (M : ℝ)) =
        (u + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ)) * Real.log 2 := by
      unfold targetScale
      have hrew : ((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ) * (X : ℝ) / (M : ℝ) =
          ((X : ℝ) / (M : ℝ)) * (((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ)) := by ring
      rw [hrew, Real.log_mul (by positivity) (by positivity)]
      have hlog32 : Real.log (((3 ^ n : ℕ) : ℝ) / ((2 ^ S : ℕ) : ℝ)) =
          (n : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 := by
        rw [Real.log_div (by positivity) (by positivity),
          Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
          Real.log_pow, Real.log_pow]
      rw [hlog32]
      dsimp only [u]
      field_simp [ne_of_gt hlog2_pos]
      ring
    have h1 : Real.log (targetScale n S X / (M : ℝ)) < Real.log 2 := by
      apply Real.log_lt_log (by positivity)
      rw [div_lt_iff₀ hM_pos]; linarith
    have h2 : -Real.log 2 ≤ Real.log (targetScale n S X / (M : ℝ)) := by
      rw [← Real.log_inv]
      apply Real.log_le_log (by positivity)
      rw [inv_eq_one_div, div_le_div_iff₀ (by norm_num) hM_pos]
      linarith
    rw [hlog_eq] at h1 h2
    have hlo' : -1 ≤ u + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ) := by
      nlinarith only [h2, hlog2_pos]
    have hhi' : u + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ) ≤ 1 := by
      nlinarith only [h1, hlog2_pos]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  set Rn : ℝ := (15 / 2 : ℝ) * C * Real.sqrt (n₁ : ℝ) + 5 / 2
  have hRn_nn : 0 ≤ Rn := by positivity
  have hsqrt_n2 : Real.sqrt (n₂ : ℝ) ≤ 3 * Real.sqrt (n₁ : ℝ) := by
    calc
      Real.sqrt (n₂ : ℝ) ≤ Real.sqrt (9 * (n₁ : ℝ)) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hn2_9)
      _ = Real.sqrt 9 * Real.sqrt (n₁ : ℝ) := Real.sqrt_mul (by norm_num) _
      _ = 3 * Real.sqrt (n₁ : ℝ) := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let goodSOf : ℕ → Finset ℕ := fun n =>
    (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
      (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ))
  have hterm_n : ∀ n ∈ Finset.Icc n₁ n₂,
      (∑ S ∈ (goodSOf n).filter (fun S : ℕ =>
          targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X),
        ndSumProb n S) ≤
      if |(n : ℝ) - u / α| ≤ Rn then 3 / Real.sqrt (n₁ : ℝ) else 0 := by
    intro n hn
    have hn_lo : n₁ ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_hi : n ≤ n₂ := (Finset.mem_Icc.mp hn).2
    set Sn := (goodSOf n).filter (fun S : ℕ =>
      targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X)
    by_cases hne : Sn.Nonempty
    · rcases hne with ⟨S₀, hS₀⟩
      have hS₀_g : |(S₀ : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hS₀).1).2
      have hS₀_l := hS_loc n S₀ (Finset.mem_filter.mp hS₀).2
      have hC_n1 : C * Real.sqrt (n : ℝ) ≤ 3 * C * Real.sqrt (n₁ : ℝ) := by
        have hs : Real.sqrt (n : ℝ) ≤ 3 * Real.sqrt (n₁ : ℝ) :=
          le_trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hn_hi)) hsqrt_n2
        nlinarith only [hC, hs]
      have htri : |u - α * (n : ℝ)| ≤ 3 * C * Real.sqrt (n₁ : ℝ) + 1 := by
        have heq : u - α * (n : ℝ) =
            ((S₀ : ℝ) - 2 * (n : ℝ)) - ((S₀ : ℝ) - (u + (n : ℝ) * (Real.log 3 / Real.log 2))) := by
          dsimp only [α]; ring
        rw [heq]
        have h := abs_sub ((S₀ : ℝ) - 2 * (n : ℝ))
          ((S₀ : ℝ) - (u + (n : ℝ) * (Real.log 3 / Real.log 2)))
        linarith only [h, hS₀_g, hS₀_l, hC_n1]
      have hn_in : |(n : ℝ) - u / α| ≤ Rn := by
        have hrew : |(n : ℝ) - u / α| = |u - α * (n : ℝ)| / α := by
          rw [show (n : ℝ) - u / α = -((u - α * (n : ℝ)) / α) by field_simp [ne_of_gt hα_pos]; ring,
            abs_neg, abs_div, abs_of_pos hα_pos]
        rw [hrew, div_le_iff₀ hα_pos]
        have h1 : (2 / 5 : ℝ) * Rn ≤ α * Rn := by nlinarith only [hα_gt, hRn_nn]
        have h2 : 3 * C * Real.sqrt (n₁ : ℝ) + 1 = (2 / 5 : ℝ) * Rn := by
          dsimp only [Rn]; ring
        linarith only [htri, h1, h2]
      simp only [hn_in, ↓reduceIte]
      have hSn_sub : Sn ⊆ (goodSOf n).filter
          (fun S : ℕ => |(S : ℝ) - (u + (n : ℝ) * (Real.log 3 / Real.log 2))| ≤ 1) := by
        intro S hS
        simp only [Sn, Finset.mem_filter] at hS ⊢
        exact ⟨hS.1, hS_loc n S hS.2⟩
      have hSn_card : (Sn.card : ℝ) ≤ 3 := by
        have h1 : (Sn.card : ℝ) ≤
            (((goodSOf n).filter
              (fun S : ℕ => |(S : ℝ) - (u + (n : ℝ) * (Real.log 3 / Real.log 2))| ≤ 1)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hSn_sub
        have h2 := card_filter_abs_sub_le (goodSOf n)
          (u + (n : ℝ) * (Real.log 3 / Real.log 2)) 1 (by norm_num)
        linarith only [h1, h2]
      have hn1_pos : (0 : ℝ) < Real.sqrt (n₁ : ℝ) := Real.sqrt_pos.mpr (by positivity)
      calc
        ∑ S ∈ Sn, ndSumProb n S
            ≤ ∑ _S ∈ Sn, (1 / Real.sqrt (n₁ : ℝ)) := by
              apply Finset.sum_le_sum
              intro S _
              refine le_trans (ndSumProb_le_inv_sqrt (by omega : 1 ≤ n) S) ?_
              exact one_div_le_one_div_of_le hn1_pos (Real.sqrt_le_sqrt (Nat.cast_le.mpr hn_lo))
        _ = (Sn.card : ℝ) * (1 / Real.sqrt (n₁ : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 3 * (1 / Real.sqrt (n₁ : ℝ)) :=
              mul_le_mul_of_nonneg_right hSn_card (by positivity)
        _ = 3 / Real.sqrt (n₁ : ℝ) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      split_ifs <;> positivity
  calc
    ∑ n ∈ Finset.Icc n₁ n₂,
        ∑ S ∈ (goodSOf n).filter (fun S : ℕ =>
            targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X),
          ndSumProb n S
        ≤ ∑ n ∈ Finset.Icc n₁ n₂,
            if |(n : ℝ) - u / α| ≤ Rn then 3 / Real.sqrt (n₁ : ℝ) else 0 :=
          Finset.sum_le_sum hterm_n
    _ = (((Finset.Icc n₁ n₂).filter (fun n : ℕ => |(n : ℝ) - u / α| ≤ Rn)).card : ℝ) *
          (3 / Real.sqrt (n₁ : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Rn + 1) * (3 / Real.sqrt (n₁ : ℝ)) :=
          mul_le_mul_of_nonneg_right (card_filter_abs_sub_le _ (u / α) Rn hRn_nn) (by positivity)
    _ = 45 * C + 18 / Real.sqrt (n₁ : ℝ) := by
          dsimp only [Rn]
          have hne : Real.sqrt (n₁ : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
          field_simp [hne]
          ring
    _ ≤ 45 * C + 18 := by
          have hsq1 : (1 : ℝ) ≤ Real.sqrt (n₁ : ℝ) := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
          have hdiv : 18 / Real.sqrt (n₁ : ℝ) ≤ 18 := div_le_self (by norm_num) hsq1
          linarith only [hdiv]

/-- **Lemma 3.3 (`syr_scale_average_le_logRatio`)**: exact `n`-averaged scale-overlap bound
over `n ∈ [⌊(log_2 X)/20⌋, ⌊(log_2 X)/5⌋]`, with headroom for `N₀` and `B`. -/
theorem syr_scale_average_le_logRatio {C : ℝ} (hC : 0 ≤ C) (N₀ B : ℕ) (hB : 1 ≤ B) :
    ∃ X₁ : ℕ, 16 ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      let L : ℝ := Real.log (X : ℝ) / Real.log 2
      let n₁ : ℕ := ⌊L / 20⌋₊
      let n₂ : ℕ := ⌊L / 5⌋₊
      N₀ ≤ n₁ ∧ 20 ≤ n₁ ∧ n₁ ≤ n₂ ∧ n₂ ≤ 9 * n₁ ∧
      (∀ n ∈ Finset.Icc n₁ n₂,
        8 * 2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ X ∧
        2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ * B < X / 2 ∧
        ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ ⌊(9 / 20 : ℝ) * L⌋₊) ∧
      (1 / 10 : ℝ) * harmonicSum X ≤ ((n₂ - n₁ + 1 : ℕ) : ℝ) ∧
      ∀ E : ℕ → Prop,
        (∑ n ∈ Finset.Icc n₁ n₂,
          ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
              (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
            ndSumProb n S *
              ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                  (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                    (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X)) /
          ((n₂ - n₁ + 1 : ℕ) : ℝ) ≤
        20 * (45 * C + 18) * logRatio E X := by
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  let Lmin : ℝ :=
    max (20 * ((max N₀ 20 : ℕ) : ℝ) + 40)
      (max (10000 * (C + 2) ^ 2)
        (max 1000 (20 * (Real.log ((2 * B : ℕ) : ℝ) / Real.log 2 + 2))))
  let X₁ : ℕ := max 16 (⌈Real.exp (Lmin * Real.log 2)⌉₊ + 1)
  refine ⟨X₁, le_max_left _ _, fun X hX => ?_⟩
  intro L n₁ n₂
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge : Lmin ≤ L := by
    have hXexp : Real.exp (Lmin * Real.log 2) ≤ (X : ℝ) := by
      have h1 : ⌈Real.exp (Lmin * Real.log 2)⌉₊ ≤ X :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hX)
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
    have hlog := Real.log_le_log (Real.exp_pos _) hXexp
    rw [Real.log_exp] at hlog
    dsimp only [L]
    exact (le_div_iff₀ hlog2_pos).mpr hlog
  have hL_N0 : 20 * ((max N₀ 20 : ℕ) : ℝ) + 40 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_C : 10000 * (C + 2) ^ 2 ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL_ge)
  have hL_1000 : 1000 ≤ L :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge))
  have hL_B : 20 * (Real.log ((2 * B : ℕ) : ℝ) / Real.log 2 + 2) ≤ L :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL_ge))
  have hL_pos : 0 < L := by linarith
  -- Bounds on `n₁` and `n₂`.
  have hn1_max : max N₀ 20 ≤ n₁ := by
    apply Nat.le_floor
    linarith
  have hn1_N0 : N₀ ≤ n₁ := le_trans (le_max_left _ _) hn1_max
  have hn1_20 : 20 ≤ n₁ := le_trans (le_max_right _ _) hn1_max
  have hn1_le_n2 : n₁ ≤ n₂ := Nat.floor_mono (by linarith)
  have hn1_lo : L / 25 ≤ (n₁ : ℝ) := by
    have h := Nat.lt_floor_add_one (L / 20)
    linarith
  have hn1_hi : (n₁ : ℝ) ≤ L / 20 := Nat.floor_le (by positivity)
  have hn2_lo : L / 5 - 1 ≤ (n₂ : ℝ) := by
    have h := Nat.lt_floor_add_one (L / 5)
    linarith
  have hn2_hi : (n₂ : ℝ) ≤ L / 5 := Nat.floor_le (by positivity)
  have hn2_le_9n1 : n₂ ≤ 9 * n₁ := by
    have hR : (n₂ : ℝ) ≤ 9 * (n₁ : ℝ) := by linarith
    exact_mod_cast hR
  -- Upper bound `C * √n ≤ L / 100` for all `n ≤ n₂`.
  have hCsqrt_le : ∀ n : ℕ, n ≤ n₂ → C * Real.sqrt (n : ℝ) ≤ L / 100 := by
    intro n hn
    have hsq_n : Real.sqrt (n : ℝ) ≤ Real.sqrt L :=
      Real.sqrt_le_sqrt (by linarith [show (n : ℝ) ≤ (n₂ : ℝ) from Nat.cast_le.mpr hn])
    have hC2_le : C + 2 ≤ Real.sqrt L / 100 := by
      have hsq : (C + 2) ^ 2 ≤ (Real.sqrt L / 100) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (le_of_lt hL_pos)]
        linarith
      have hnn : 0 ≤ Real.sqrt L / 100 := by positivity
      nlinarith only [hsq, hnn, hC]
    have hmul : C * Real.sqrt (n : ℝ) ≤ (Real.sqrt L / 100) * Real.sqrt L :=
      mul_le_mul (by linarith) hsq_n (Real.sqrt_nonneg _) (by positivity)
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt (le_of_lt hL_pos)] at hmul
    exact hmul
  -- Power bounds on `n ∈ [n₁, n₂]`.
  have hpow_bounds : ∀ n ∈ Finset.Icc n₁ n₂,
      8 * 2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ X ∧
      2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ * B < X / 2 ∧
      ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ ⌊(9 / 20 : ℝ) * L⌋₊ := by
    intro n hn
    have hn_le : n ≤ n₂ := (Finset.mem_Icc.mp hn).2
    have hCs := hCsqrt_le n hn_le
    have harg_le : 2 * (n : ℝ) + C * Real.sqrt (n : ℝ) ≤ (9 / 20 : ℝ) * L := by
      have hnR : (n : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hn_le
      linarith
    set Sm := ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊
    have hSm_le : (Sm : ℝ) ≤ (9 / 20 : ℝ) * L :=
      le_trans (Nat.floor_le (by positivity)) harg_le
    have hSm_floor : Sm ≤ ⌊(9 / 20 : ℝ) * L⌋₊ := Nat.floor_mono harg_le
    have h2Sm_exp : ((2 ^ Sm : ℕ) : ℝ) = Real.exp ((Sm : ℝ) * Real.log 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm, Real.exp_mul, Real.exp_log (by norm_num),
        Real.rpow_natCast]
    have hX_exp : (X : ℝ) = Real.exp (L * Real.log 2) := by
      dsimp only [L]
      rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos), Real.exp_log hX_pos]
    have h8_le : 8 * 2 ^ Sm ≤ X := by
      have hR : (8 : ℝ) * ((2 ^ Sm : ℕ) : ℝ) ≤ (X : ℝ) := by
        have h8eq : (8 : ℝ) * ((2 ^ Sm : ℕ) : ℝ) = Real.exp (((Sm : ℝ) + 3) * Real.log 2) := by
          rw [h2Sm_exp, add_mul, Real.exp_add, show (3 : ℝ) * Real.log 2 = Real.log (2 ^ 3) by
            rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num)]
          norm_num; ring
        rw [h8eq, hX_exp]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hlog2_pos))
      exact_mod_cast hR
    have hB_lt : 2 ^ Sm * B < X / 2 := by
      have h2B_pos : (0 : ℝ) < ((2 * B : ℕ) : ℝ) := by positivity
      have hR : ((2 ^ Sm : ℕ) : ℝ) * ((2 * B : ℕ) : ℝ) * 2 < (X : ℝ) := by
        have hlhs : ((2 ^ Sm : ℕ) : ℝ) * ((2 * B : ℕ) : ℝ) * 2 =
            Real.exp (((Sm : ℝ) + Real.log ((2 * B : ℕ) : ℝ) / Real.log 2 + 1) * Real.log 2) := by
          rw [h2Sm_exp, add_mul, add_mul, Real.exp_add, Real.exp_add,
            div_mul_cancel₀ _ (ne_of_gt hlog2_pos), one_mul,
            Real.exp_log h2B_pos, Real.exp_log (by norm_num)]
        rw [hlhs, hX_exp]
        apply Real.exp_lt_exp.mpr
        apply mul_lt_mul_of_pos_right _ hlog2_pos
        linarith
      have hnat : 4 * (2 ^ Sm * B) < X := by
        have hcast : ((4 * (2 ^ Sm * B) : ℕ) : ℝ) < (X : ℝ) := by
          push_cast at hR ⊢; linarith
        exact_mod_cast hcast
      omega
    exact ⟨h8_le, hB_lt, hSm_floor⟩
  -- Harmonic-sum lower bound on `n₂ - n₁ + 1`.
  have hharm_le : (1 / 10 : ℝ) * harmonicSum X ≤ ((n₂ - n₁ + 1 : ℕ) : ℝ) := by
    have hspan : (3 / 20 : ℝ) * L ≤ ((n₂ - n₁ + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hn1_le_n2]
      linarith
    have hlogX_big : 1 ≤ Real.log (X : ℝ) := by
      have h := log_two_gt_069
      have hrew : Real.log (X : ℝ) = L * Real.log 2 := by
        dsimp only [L]; rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]
      rw [hrew]; nlinarith only [h, hL_1000]
    have hH_le : harmonicSum X ≤ 2 * Real.log (X : ℝ) := by
      have := harmonicSum_le_one_add_log (by omega : 1 ≤ X)
      linarith
    have hL_logX : (10 / 7 : ℝ) * Real.log (X : ℝ) ≤ L := by
      have hlt := log_two_lt_070
      dsimp only [L]
      rw [le_div_iff₀ hlog2_pos]
      nlinarith only [hlt, hlogX_big]
    linarith
  refine ⟨hn1_N0, hn1_20, hn1_le_n2, hn2_le_9n1, hpow_bounds, hharm_le, fun E => ?_⟩
  -- Check `1 ≤ targetScale n S X / 2` and `2 * targetScale n S X ≤ X` for all `n ∈ [n₁, n₂]` and `S ∈ goodS n`.
  have hYS_window : ∀ n ∈ Finset.Icc n₁ n₂,
      ∀ S : ℕ, |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
        1 ≤ targetScale n S X / 2 ∧ 2 * targetScale n S X ≤ (X : ℝ) := by
    intro n hn S hS
    have hn_lo : n₁ ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_hi : n ≤ n₂ := (Finset.mem_Icc.mp hn).2
    have hCs := hCsqrt_le n hn_hi
    have hS_lo : 2 * (n : ℝ) - C * Real.sqrt (n : ℝ) ≤ (S : ℝ) := by linarith [(abs_le.mp hS).1]
    have hS_hi : (S : ℝ) ≤ 2 * (n : ℝ) + C * Real.sqrt (n : ℝ) := by linarith [(abs_le.mp hS).2]
    have hn_ge : L / 25 ≤ (n : ℝ) := le_trans hn1_lo (Nat.cast_le.mpr hn_lo)
    have hn_le : (n : ℝ) ≤ L / 5 := le_trans (Nat.cast_le.mpr hn_hi) hn2_hi
    have hYS_pos : 0 < targetScale n S X := by unfold targetScale; positivity
    have hlogYS : Real.log (targetScale n S X) =
        (L + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ)) * Real.log 2 := by
      unfold targetScale
      rw [Real.log_mul (by positivity) (ne_of_gt hX_pos),
        Real.log_div (by positivity) (by positivity),
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
        Real.log_pow, Real.log_pow]
      dsimp only [L]
      field_simp [ne_of_gt hlog2_pos]
      ring
    constructor
    · have hlog_ge : Real.log 2 ≤ Real.log (targetScale n S X) := by
        rw [hlogYS]
        have h3_nn : 0 ≤ (n : ℝ) * (Real.log 3 / Real.log 2) := by
          have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
          positivity
        have hcoef : 1 ≤ L + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ) := by
          linarith only [hL_1000, h3_nn, hS_hi, hn_le, hCs]
        nlinarith only [hcoef, hlog2_pos]
      have h2le := (Real.log_le_log_iff (by norm_num) hYS_pos).mp hlog_ge
      linarith
    · have hlog_le : Real.log (2 * targetScale n S X) ≤ Real.log (X : ℝ) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hYS_pos), hlogYS]
        have hlogX_eq : Real.log (X : ℝ) = L * Real.log 2 := by
          dsimp only [L]; rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)]
        rw [hlogX_eq]
        have h32 := log_three_div_log_two_lt
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have h1 : (n : ℝ) * (Real.log 3 / Real.log 2) ≤ (8 / 5 : ℝ) * (n : ℝ) := by
          nlinarith only [h32, hn_nn]
        have hcoef : 1 + (L + (n : ℝ) * (Real.log 3 / Real.log 2) - (S : ℝ)) ≤ L := by
          linarith only [h1, hS_lo, hn_ge, hCs, hL_1000]
        nlinarith only [hcoef, hlog2_pos]
      exact (Real.log_le_log_iff (by positivity) hX_pos).mp hlog_le
  -- Swap finite sums over `n`, `S`, and `M ∈ (Finset.Icc 1 X).filter E`.
  let goodSOf : ℕ → Finset ℕ := fun n =>
    (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
      (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ))
  let W : ℕ → ℝ := fun M =>
    ∑ n ∈ Finset.Icc n₁ n₂,
      ∑ S ∈ (goodSOf n).filter (fun S : ℕ =>
          targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X),
        ndSumProb n S
  have hswap :
      ∑ n ∈ Finset.Icc n₁ n₂,
        ∑ S ∈ goodSOf n,
          ndSumProb n S *
            ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                  (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
      2 * ∑ M ∈ (Finset.Icc 1 X).filter E, ((1 : ℝ) / (M : ℝ)) * W M := by
    have hstep1 :
        ∑ n ∈ Finset.Icc n₁ n₂,
          ∑ S ∈ goodSOf n,
            ndSumProb n S *
              ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                  (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                    (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
        ∑ n ∈ Finset.Icc n₁ n₂,
          ∑ S ∈ goodSOf n,
            ∑ M ∈ (Finset.Icc 1 X).filter E,
              if targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X then
                2 * ((1 : ℝ) / (M : ℝ)) * ndSumProb n S
              else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      apply Finset.sum_le_sum
      intro S hS
      have hS_cond : |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) :=
        (Finset.mem_filter.mp hS).2
      rcases hYS_window n hn S hS_cond with ⟨hlo1, hhiX⟩
      have hYS_pos : 0 < targetScale n S X := by unfold targetScale; positivity
      have hflt_eq :
          (Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
            (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
              (M : ℝ) ≤ 2 * targetScale n S X) =
          ((Finset.Icc 1 X).filter E).filter
            (fun M : ℕ => targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X) := by
        ext M
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨_, hEM, hMlo, hMhi⟩
          have hM1 : 1 ≤ M := by
            have : (1 : ℝ) < (M : ℝ) := by linarith
            exact_mod_cast le_of_lt this
          have hMX : M ≤ X := by
            have : (M : ℝ) ≤ (X : ℝ) := by linarith
            exact_mod_cast this
          exact ⟨⟨⟨hM1, hMX⟩, hEM⟩, hMlo, hMhi⟩
        · rintro ⟨⟨_, hEM⟩, hMlo, hMhi⟩
          refine ⟨?_, hEM, hMlo, hMhi⟩
          have hle : M ≤ ⌊2 * targetScale n S X⌋₊ := Nat.le_floor hMhi
          omega
      rw [hflt_eq, ← Finset.sum_filter]
      have hlhs_sum :
          ndSumProb n S *
            (((((Finset.Icc 1 X).filter E).filter
                (fun M : ℕ => targetScale n S X / 2 < (M : ℝ) ∧
                  (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) =
          ∑ _M ∈ ((Finset.Icc 1 X).filter E).filter
              (fun M : ℕ => targetScale n S X / 2 < (M : ℝ) ∧
                (M : ℝ) ≤ 2 * targetScale n S X),
            ndSumProb n S / targetScale n S X := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hlhs_sum]
      apply Finset.sum_le_sum
      intro M hM
      simp only [Finset.mem_filter, Finset.mem_Icc] at hM
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM.1.1.1
      have hinv : 1 / targetScale n S X ≤ 2 * (1 / (M : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ hYS_pos hM_pos]
        linarith [hM.2.2]
      have hmul := mul_le_mul_of_nonneg_right hinv (ndSumProb_nonneg n S)
      linarith [show ndSumProb n S / targetScale n S X = (1 / targetScale n S X) * ndSumProb n S by ring,
                show 2 * ((1 : ℝ) / (M : ℝ)) * ndSumProb n S = (2 * (1 / (M : ℝ))) * ndSumProb n S by ring]
    refine le_trans hstep1 (le_of_eq ?_)
    have hinner : ∀ n : ℕ,
        ∑ S ∈ goodSOf n,
          ∑ M ∈ (Finset.Icc 1 X).filter E,
            (if targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X then
              2 * ((1 : ℝ) / (M : ℝ)) * ndSumProb n S
            else 0) =
        ∑ M ∈ (Finset.Icc 1 X).filter E,
          ∑ S ∈ goodSOf n,
            (if targetScale n S X / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * targetScale n S X then
              2 * ((1 : ℝ) / (M : ℝ)) * ndSumProb n S
            else 0) := fun _ => Finset.sum_comm
    simp_rw [hinner]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro M _
    dsimp only [W]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    ring
  -- Finish by combining `hswap`, `overlap_weight_le`, and `hharm_le`.
  have hsum_le :
      2 * ∑ M ∈ (Finset.Icc 1 X).filter E, ((1 : ℝ) / (M : ℝ)) * W M ≤
        2 * (45 * C + 18) * logWeight E X := by
    have hmul :
        ∑ M ∈ (Finset.Icc 1 X).filter E, ((1 : ℝ) / (M : ℝ)) * W M ≤
          ∑ M ∈ (Finset.Icc 1 X).filter E, (45 * C + 18) * ((1 : ℝ) / (M : ℝ)) := by
      apply Finset.sum_le_sum
      intro M hM
      have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
      have hW : W M ≤ 45 * C + 18 :=
        overlap_weight_le hC (by omega) hM1 (by omega) hn2_le_9n1
      have hinv : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
      nlinarith only [hW, hinv]
    calc
      2 * ∑ M ∈ (Finset.Icc 1 X).filter E, ((1 : ℝ) / (M : ℝ)) * W M
          ≤ 2 * ∑ M ∈ (Finset.Icc 1 X).filter E, (45 * C + 18) * ((1 : ℝ) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = 2 * (45 * C + 18) * logWeight E X := by
            unfold logWeight
            rw [← Finset.mul_sum]
            ring
  have htot := le_trans hswap hsum_le
  have hspan_pos : (0 : ℝ) < ((n₂ - n₁ + 1 : ℕ) : ℝ) := by positivity
  have hHX_pos : 0 < harmonicSum X := harmonicSum_pos (by omega)
  calc
    (∑ n ∈ Finset.Icc n₁ n₂,
        ∑ S ∈ goodSOf n,
          ndSumProb n S *
            ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                  (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X)) /
        ((n₂ - n₁ + 1 : ℕ) : ℝ)
        ≤ (2 * (45 * C + 18) * logWeight E X) / ((n₂ - n₁ + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right htot (le_of_lt hspan_pos)
    _ ≤ (2 * (45 * C + 18) * logWeight E X) / ((1 / 10 : ℝ) * harmonicSum X) := by
          apply div_le_div_of_nonneg_left _ (by positivity) hharm_le
          exact mul_nonneg (by positivity) (logWeight_nonneg E X)
    _ = 20 * (45 * C + 18) * logRatio E X := by
          unfold logRatio
          field_simp [ne_of_gt hHX_pos]
          ring

end PushforwardAndAveraging

/-!
## 4. Dyadic Cover, Odd-to-All Lift, and Master Log-to-Natural Upgrade (Lemma 3.4 & Theorem 3)
-/

section MasterUpgrade

open scoped Classical

/-- **Lemma 3.4(1) (Dyadic Cover)**: if `|A ∩ (X/2, X]| ≤ η * X` for all `X ≥ X₀`, then
`upperNatDensity A ≤ 2 * η`. -/
theorem upperNatDensity_le_of_dyadic_Ioc {A : ℕ → Prop} {η : ℝ} (hη : 0 ≤ η)
    (hdyad : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (((Finset.Ioc (X / 2) X).filter A).card : ℝ) ≤ η * (X : ℝ)) :
    upperNatDensity A ≤ 2 * η := by
  rcases hdyad with ⟨X₀, hX₀⟩
  -- Strong induction on `X`: `card (Icc 1 X ∩ A) ≤ X₀ + 2 * η * X`.
  have hprefix : ∀ X : ℕ,
      (((Finset.Icc 1 X).filter A).card : ℝ) ≤ (X₀ : ℝ) + 2 * η * (X : ℝ) := by
    intro X
    induction X using Nat.strongRecOn with
    | ind X ih =>
      by_cases hlt : X < X₀
      · have hcard : ((Finset.Icc 1 X).filter A).card ≤ X := by
          have h := Finset.card_filter_le (Finset.Icc 1 X) A
          rw [Nat.card_Icc] at h
          omega
        have hcast : (((Finset.Icc 1 X).filter A).card : ℝ) ≤ (X₀ : ℝ) := by
          exact_mod_cast le_trans hcard (le_of_lt hlt)
        have h2 : 0 ≤ 2 * η * (X : ℝ) := by positivity
        linarith
      · have hge : X₀ ≤ X := by omega
        by_cases h0 : X = 0
        · subst h0; simp
        · have hhalf_lt : X / 2 < X := by omega
          have hih := ih (X / 2) hhalf_lt
          have hpart : Finset.Icc 1 X = Finset.Icc 1 (X / 2) ∪ Finset.Ioc (X / 2) X := by
            ext k
            simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
            omega
          have hdisj : Disjoint (Finset.Icc 1 (X / 2)) (Finset.Ioc (X / 2) X) := by
            rw [Finset.disjoint_left]
            intro k h1 h2
            simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
            omega
          have hflt : (Finset.Icc 1 X).filter A =
              (Finset.Icc 1 (X / 2)).filter A ∪ (Finset.Ioc (X / 2) X).filter A := by
            rw [hpart, Finset.filter_union]
          have hcard_add :
              (((Finset.Icc 1 X).filter A).card : ℝ) =
                (((Finset.Icc 1 (X / 2)).filter A).card : ℝ) +
                (((Finset.Ioc (X / 2) X).filter A).card : ℝ) := by
            rw [hflt, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
            push_cast; rfl
          have hhalf_R : (2 : ℝ) * ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by
            have hnat : 2 * (X / 2) ≤ X := by omega
            exact_mod_cast hnat
          have htop := hX₀ X hge
          rw [hcard_add]
          nlinarith
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((X₀ : ℝ) / ε)
  apply upperNatDensity_le_of_eventually
  refine ⟨max N₁ 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hXN₁ : (X₀ : ℝ) / ε < (X : ℝ) :=
    lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hX))
  have hX0_eps : (X₀ : ℝ) / (X : ℝ) < ε := by
    rw [div_lt_iff₀ hX_pos]
    have := (div_lt_iff₀ hε).mp hXN₁
    linarith
  have hp := div_le_div_of_nonneg_right (hprefix X) (le_of_lt hX_pos)
  unfold natRatio
  rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hX_pos)] at hp
  linarith

private theorem sq_le_two_mul_two_pow (k : ℕ) : k ^ 2 ≤ 2 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 3
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num
    · have hk3 : 3 ≤ k := by omega
      have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      rw [pow_succ 2 k]
      omega

private theorem sum_inv_two_pow_le_two (K : ℕ) :
    ∑ a ∈ Finset.range K, ((1 / 2 : ℝ) ^ a) ≤ 2 := by
  have heq : ∑ a ∈ Finset.range K, ((1 / 2 : ℝ) ^ a) = 2 - 2 * (1 / 2 : ℝ) ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [heq]
  have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ K := by positivity
  linarith

/-- **Lemma 3.4(2) (Odd-to-All-`ℕ` Lift)**: if `A_all N → A_odd (stripTwos N)` for all `N ≥ 1`,
then `upperNatDensity A_all ≤ 2 * upperNatDensity A_odd`. -/
theorem upperNatDensity_le_two_mul_of_stripTwos {A_all A_odd : ℕ → Prop}
    (h : ∀ N : ℕ, 1 ≤ N → A_all N → A_odd (stripTwos N)) :
    upperNatDensity A_all ≤ 2 * upperNatDensity A_odd := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set β : ℝ := upperNatDensity A_odd + ε / 4
  have hβ_nn : 0 ≤ β := by dsimp only [β]; linarith [upperNatDensity_nonneg A_odd]
  obtain ⟨X₁, hX₁⟩ := eventually_natRatio_lt_of_upperNatDensity_lt (A := A_odd) (c := β)
    (by dsimp only [β]; linarith)
  -- Pick `X₀` so that `((Nat.log 2 X + 1) * X₁) / X ≤ ε / 2` for all `X ≥ X₀`.
  set X₀ : ℕ := max 1 (⌈((4 * ((X₁ : ℝ) + 1) / ε) ^ 2) * 2⌉₊ + 1)
  apply upperNatDensity_le_of_eventually
  refine ⟨X₀, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  set K : ℕ := Nat.log 2 X + 1
  -- Inject `(Icc 1 X).filter A_all` into `(range K).sigma (fun a => (Icc 1 (X / 2^a)).filter A_odd)`.
  have hcard_sigma :
      ((Finset.Icc 1 X).filter A_all).card ≤
        ((Finset.range K).sigma (fun a => (Finset.Icc 1 (X / 2 ^ a)).filter A_odd)).card := by
    refine Finset.card_le_card_of_injOn (fun n => (⟨twoVal n, stripTwos n⟩ : Σ _a : ℕ, ℕ)) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_sigma,
        Finset.mem_range] at hn ⊢
      have hmul := twoVal_mul_stripTwos n
      have hst_pos : 1 ≤ stripTwos n := stripTwos_pos (by omega)
      have hpow_le : 2 ^ twoVal n ≤ X := by
        calc
          2 ^ twoVal n ≤ 2 ^ twoVal n * stripTwos n := Nat.le_mul_of_pos_right _ hst_pos
          _ = n := hmul
          _ ≤ X := hn.1.2
      have hlt_K : twoVal n < K := by
        have hlt : X < 2 ^ K := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
        by_contra hge
        have hpow_ge : 2 ^ K ≤ 2 ^ twoVal n := Nat.pow_le_pow_right (by decide) (by omega)
        have hcontra : 2 ^ K ≤ X := le_trans hpow_ge hpow_le
        omega
      have hst_le : stripTwos n ≤ X / 2 ^ twoVal n := by
        rw [stripTwos_eq_div]
        exact Nat.div_le_div_right hn.1.2
      exact ⟨hlt_K, ⟨hst_pos, hst_le⟩, h n hn.1.1 hn.2⟩
    · intro n₁ _ n₂ _ heq
      have ha : twoVal n₁ = twoVal n₂ := congrArg Sigma.fst heq
      have hs : stripTwos n₁ = stripTwos n₂ := by
        have := (Sigma.mk.inj_iff.mp heq).2
        exact eq_of_heq this
      rw [← twoVal_mul_stripTwos n₁, ← twoVal_mul_stripTwos n₂, ha, hs]
  rw [Finset.card_sigma] at hcard_sigma
  have hsum_R :
      (((Finset.Icc 1 X).filter A_all).card : ℝ) ≤
        ∑ a ∈ Finset.range K, (β * (X : ℝ) * (1 / 2 : ℝ) ^ a + (X₁ : ℝ)) := by
    have hcast : (((Finset.Icc 1 X).filter A_all).card : ℝ) ≤
        ∑ a ∈ Finset.range K, (((Finset.Icc 1 (X / 2 ^ a)).filter A_odd).card : ℝ) := by
      exact_mod_cast hcard_sigma
    refine le_trans hcast (Finset.sum_le_sum fun a _ => ?_)
    by_cases hbig : X₁ ≤ X / 2 ^ a
    · have h1 := hX₁ (X / 2 ^ a) hbig
      unfold natRatio at h1
      have hY_le : ((X / 2 ^ a : ℕ) : ℝ) ≤ (X : ℝ) * (1 / 2 : ℝ) ^ a := by
        have hnat : (X / 2 ^ a) * 2 ^ a ≤ X := Nat.div_mul_le_self X (2 ^ a)
        have hcast' : ((X / 2 ^ a : ℕ) : ℝ) * (2 : ℝ) ^ a ≤ (X : ℝ) := by exact_mod_cast hnat
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact hcast'
      have hcard_le : (((Finset.Icc 1 (X / 2 ^ a)).filter A_odd).card : ℝ) ≤
          β * ((X / 2 ^ a : ℕ) : ℝ) := by
        by_cases hY0 : X / 2 ^ a = 0
        · rw [hY0]; simp
        · have hYpos : (0 : ℝ) < ((X / 2 ^ a : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero hY0)
          exact le_of_lt ((div_lt_iff₀ hYpos).mp h1)
      have hmul := mul_le_mul_of_nonneg_left hY_le hβ_nn
      have hX1_nn : (0 : ℝ) ≤ (X₁ : ℝ) := Nat.cast_nonneg _
      linarith
    · have hcard_le : ((Finset.Icc 1 (X / 2 ^ a)).filter A_odd).card ≤ X₁ := by
        have h1 := Finset.card_filter_le (Finset.Icc 1 (X / 2 ^ a)) A_odd
        rw [Nat.card_Icc] at h1
        omega
      have hcast' : (((Finset.Icc 1 (X / 2 ^ a)).filter A_odd).card : ℝ) ≤ (X₁ : ℝ) := by
        exact_mod_cast hcard_le
      have hnn : 0 ≤ β * (X : ℝ) * (1 / 2 : ℝ) ^ a := by positivity
      linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum_R
  have hgeom := sum_inv_two_pow_le_two K
  have hK_le : (K : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) + 1 := by
    have hsq : (Nat.log 2 X) ^ 2 ≤ 2 * X :=
      le_trans (sq_le_two_mul_two_pow (Nat.log 2 X))
        (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega)))
    have hsqR : ((Nat.log 2 X : ℕ) : ℝ) ^ 2 ≤ 2 * (X : ℝ) := by exact_mod_cast hsq
    have h1 : ((Nat.log 2 X : ℕ) : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt hsqR
    dsimp only [K]
    push_cast
    linarith
  have htail : (K : ℝ) * (X₁ : ℝ) / (X : ℝ) ≤ ε / 2 := by
    have hK2 : (K : ℝ) ≤ 2 * Real.sqrt (2 * (X : ℝ)) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ (X : ℝ) from by exact_mod_cast hX1])
      linarith
    have hX_big : ((4 * ((X₁ : ℝ) + 1) / ε) ^ 2) * 2 ≤ (X : ℝ) := by
      have h1 : ⌈((4 * ((X₁ : ℝ) + 1) / ε) ^ 2) * 2⌉₊ ≤ X :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hX)
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
    have hsqrt_big : 4 * ((X₁ : ℝ) + 1) / ε * Real.sqrt 2 ≤ Real.sqrt (X : ℝ) := by
      have hsq : (4 * ((X₁ : ℝ) + 1) / ε * Real.sqrt 2) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (le_of_lt hX_pos)]
        exact hX_big
      have hnn : 0 ≤ 4 * ((X₁ : ℝ) + 1) / ε * Real.sqrt 2 := by positivity
      nlinarith [Real.sqrt_nonneg (X : ℝ)]
    rw [div_le_iff₀ hX_pos]
    have hX_sq : (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
      (Real.mul_self_sqrt (le_of_lt hX_pos)).symm
    have h2X_sq : Real.sqrt (2 * (X : ℝ)) = Real.sqrt 2 * Real.sqrt (X : ℝ) :=
      Real.sqrt_mul (by norm_num) (X : ℝ)
    have hmul_eps : 4 * ((X₁ : ℝ) + 1) * Real.sqrt 2 ≤ ε * Real.sqrt (X : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsqrt_big (le_of_lt hε)
      have hrew : ε * (4 * ((X₁ : ℝ) + 1) / ε * Real.sqrt 2) = 4 * ((X₁ : ℝ) + 1) * Real.sqrt 2 := by
        field_simp [ne_of_gt hε]
      linarith
    have hmul_rtX : (4 * ((X₁ : ℝ) + 1) * Real.sqrt 2) * Real.sqrt (X : ℝ) ≤
        (ε * Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) :=
      mul_le_mul_of_nonneg_right hmul_eps (Real.sqrt_nonneg _)
    have hK_mul : (K : ℝ) * (X₁ : ℝ) ≤ (2 * Real.sqrt 2 * Real.sqrt (X : ℝ)) * ((X₁ : ℝ) + 1) := by
      have h1 : (K : ℝ) * (X₁ : ℝ) ≤ (2 * Real.sqrt (2 * (X : ℝ))) * (X₁ : ℝ) :=
        mul_le_mul_of_nonneg_right hK2 (Nat.cast_nonneg _)
      rw [h2X_sq] at h1
      have h2 : (0 : ℝ) ≤ 2 * Real.sqrt 2 * Real.sqrt (X : ℝ) := by positivity
      nlinarith
    nlinarith
  have hdiv := div_le_div_of_nonneg_right hsum_R (le_of_lt hX_pos)
  unfold natRatio
  rw [add_div] at hdiv
  have hfirst : β * (X : ℝ) * (∑ a ∈ Finset.range K, (1 / 2 : ℝ) ^ a) / (X : ℝ) ≤ 2 * β := by
    rw [show β * (X : ℝ) * (∑ a ∈ Finset.range K, (1 / 2 : ℝ) ^ a) / (X : ℝ) =
        β * (∑ a ∈ Finset.range K, (1 / 2 : ℝ) ^ a) by field_simp [ne_of_gt hX_pos]]
    nlinarith
  dsimp only [β] at hfirst
  linarith

/-- **Theorem 3 (Unified Master Log-to-Natural Upgrade, with optional bounded no-early-exit `B`)**:
given `SyrCondMixingHyp`, for every `B ≥ 1` and `ε > 0`, there exists `δ > 0` such that every
odd predicate `E` satisfying `E N ∧ 2^S * B < N → E (syracuseIter n N)` with
`upperLogDensity E < δ` has `upperNatDensity E < ε`!
Covers BOTH exact Syracuse-forward-invariant sets (`B = 1`) and `BackwardTree m` (`B = m`). -/
theorem upperNatDensity_lt_of_upperLogDensity_lt_of_bounded_syr_inv_of_mixing
    (hMix : SyrCondMixingHyp) (B : ℕ) (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ E : ℕ → Prop,
        (∀ N : ℕ, E N → Odd N) →
        (∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, E N → 2 ^ (syracuseVals n N).sum * B < N →
          E (syracuseIter n N)) →
        upperLogDensity E < δ →
        upperNatDensity E < ε := by
  -- Step 1: Choose `C > 0` with `2 * exp(-C^2 / 12) < ε / 8` and `C ≥ 3`.
  set C : ℝ := Real.sqrt (12 * (max 0 (Real.log (16 / ε)) + 1))
  have hC_sq : C ^ 2 = 12 * (max 0 (Real.log (16 / ε)) + 1) :=
    Real.sq_sqrt (by positivity)
  have hC_ge3 : 3 ≤ C := by
    have h9 : (9 : ℝ) ≤ 12 * (max 0 (Real.log (16 / ε)) + 1) := by
      have : (0 : ℝ) ≤ max 0 (Real.log (16 / ε)) := le_max_left _ _
      linarith
    have h := Real.sqrt_le_sqrt h9
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    exact h
  have hC_nn : 0 ≤ C := by linarith
  have hterm1 : 2 * Real.exp (-(C ^ 2 / 12)) < ε / 8 := by
    have hgt : Real.log (16 / ε) < C ^ 2 / 12 := by
      rw [hC_sq]
      have : Real.log (16 / ε) ≤ max 0 (Real.log (16 / ε)) := le_max_right _ _
      linarith
    have hexp : Real.exp (-(C ^ 2 / 12)) < Real.exp (-Real.log (16 / ε)) :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_neg (Real.log (16 / ε)), Real.exp_log (by positivity), inv_div] at hexp
    linarith
  -- Step 2: Apply `hMix` with `A = 2` and `C`, and choose `m ≥ 1` with `2 * Cmix * m^(-2) < ε / 4`.
  rcases hMix 2 (by decide) C hC_nn with ⟨Cmix, hCmix_pos, Nmix, hmix⟩
  set m : ℕ := max 1 (⌈Real.sqrt (8 * Cmix / ε)⌉₊ + 1)
  have hm1 : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hterm4 : 2 * (Cmix * (m : ℝ) ^ (-(2 : ℝ))) < ε / 4 := by
    have hm_gt : Real.sqrt (8 * Cmix / ε) < (m : ℝ) := by
      have h1 : ⌈Real.sqrt (8 * Cmix / ε)⌉₊ + 1 ≤ m := le_max_right _ _
      have h2 : Real.sqrt (8 * Cmix / ε) ≤ (⌈Real.sqrt (8 * Cmix / ε)⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : ((⌈Real.sqrt (8 * Cmix / ε)⌉₊ : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast h1
      linarith
    have hm_sq : 8 * Cmix / ε < (m : ℝ) ^ 2 := by
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (8 * Cmix / ε)]) hm_gt
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hrpow : (m : ℝ) ^ (-(2 : ℝ)) = ((m : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hm_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv]
    have hmul : 2 * (Cmix / (m : ℝ) ^ 2) = (2 * Cmix) / (m : ℝ) ^ 2 := by ring
    rw [hmul, div_lt_iff₀ (by positivity)]
    have hmul2 := (div_lt_iff₀ hε).mp hm_sq
    linarith
  -- Step 3: Define `δ > 0` depending ONLY on `ε` (and `hMix`).
  set δ : ℝ := ε / (320 * ((3 ^ m : ℕ) : ℝ) * (45 * C + 18))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun E hE_odd hE_step hlog_lt => ?_⟩
  -- Step 4: Eventually `logRatio E X < δ`.
  obtain ⟨X₂, hX₂⟩ := eventually_logRatio_lt_of_upperLogDensity_lt hlog_lt
  -- Step 5: Apply Lemma 3.3 with `N₀ := max Nmix m` and `B`.
  rcases syr_scale_average_le_logRatio hC_nn (max Nmix m) B hB with ⟨X₁, hX₁16, hL33⟩
  -- Step 6: Choose `X₃` so the vanishing tails `2 * exp(-C √n₁ / 6)` and `(4 * 2^Sm + 4) / X` are `< ε / 16`.
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  set Ltail : ℝ := 100 * (max 0 (Real.log (32 / ε)) + 1) ^ 2
  set X₃ : ℕ := max (⌈Real.exp (Ltail * Real.log 2)⌉₊ + 1) (⌈(128 / ε) ^ 2⌉₊ + 1)
  set X₀ : ℕ := max (max X₁ X₂) X₃
  -- Step 7: Show `card (Ioc (X/2) X ∩ E) ≤ (3 * ε / 16) * X` for all `X ≥ X₀`.
  have hdyad_bound : ∀ X : ℕ, X₀ ≤ X →
      (((Finset.Ioc (X / 2) X).filter E).card : ℝ) ≤ (3 * ε / 16) * (X : ℝ) := by
    intro X hX
    have hX_X1 : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hX_X2 : X₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hX_X3 : X₃ ≤ X := le_trans (le_max_right _ _) hX
    have hX16 : 16 ≤ X := le_trans hX₁16 hX_X1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hX4_pos : (0 : ℝ) < (X : ℝ) / 4 := by positivity
    set L : ℝ := Real.log (X : ℝ) / Real.log 2
    set n₁ : ℕ := ⌊L / 20⌋₊
    set n₂ : ℕ := ⌊L / 5⌋₊
    rcases hL33 X hX_X1 with ⟨hn1_max, hn1_20, hn1_le_n2, _, hpow_b, _, havg_le⟩
    change max Nmix m ≤ n₁ at hn1_max
    change n₁ ≤ n₂ at hn1_le_n2
    have hn1_Nmix : Nmix ≤ n₁ := le_trans (le_max_left _ _) hn1_max
    have hn1_m : m ≤ n₁ := le_trans (le_max_right _ _) hn1_max
    -- Tail 2: `2 * exp(-C * √n₁ / 6) < ε / 16`.
    have hL_ge_tail : Ltail ≤ L := by
      have h1 : ⌈Real.exp (Ltail * Real.log 2)⌉₊ ≤ X :=
        le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hX_X3)
      have h2 : Real.exp (Ltail * Real.log 2) ≤ (X : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rw [Real.log_exp] at h3
      exact (le_div_iff₀ hlog2_pos).mpr h3
    have hL_ge_100 : 100 ≤ L := by
      have h0 : (0 : ℝ) ≤ max 0 (Real.log (32 / ε)) := le_max_left _ _
      have h1 : (100 : ℝ) ≤ Ltail := by dsimp only [Ltail]; nlinarith only [h0]
      linarith only [h1, hL_ge_tail]
    have hn1_ge_L25 : L / 25 ≤ (n₁ : ℝ) := by
      have h := Nat.lt_floor_add_one (L / 20)
      linarith only [h, hL_ge_100]
    have hterm2 : 2 * Real.exp (-(C * Real.sqrt (n₁ : ℝ) / 6)) < ε / 16 := by
      have hsqrt_L : 10 * (max 0 (Real.log (32 / ε)) + 1) ≤ Real.sqrt L := by
        have hsq : (10 * (max 0 (Real.log (32 / ε)) + 1)) ^ 2 ≤ (Real.sqrt L) ^ 2 := by
          rw [Real.sq_sqrt (by linarith only [hL_ge_100])]
          dsimp only [Ltail] at hL_ge_tail
          nlinarith only [hL_ge_tail]
        have hnn : 0 ≤ 10 * (max 0 (Real.log (32 / ε)) + 1) := by positivity
        nlinarith only [hsq, hnn, Real.sqrt_nonneg L]
      have hsqrt_n1 : Real.sqrt L / 5 ≤ Real.sqrt (n₁ : ℝ) := by
        have h := Real.sqrt_le_sqrt hn1_ge_L25
        rw [Real.sqrt_div (by linarith only [hL_ge_100]), show (25 : ℝ) = 5 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)] at h
        exact h
      have hgt : Real.log (32 / ε) < C * Real.sqrt (n₁ : ℝ) / 6 := by
        have h1 : Real.log (32 / ε) ≤ max 0 (Real.log (32 / ε)) := le_max_right _ _
        have hnn : 0 ≤ Real.sqrt (n₁ : ℝ) := Real.sqrt_nonneg _
        have h3mul : 3 * Real.sqrt (n₁ : ℝ) ≤ C * Real.sqrt (n₁ : ℝ) :=
          mul_le_mul_of_nonneg_right hC_ge3 hnn
        linarith only [h1, hsqrt_L, hsqrt_n1, h3mul]
      have hexp : Real.exp (-(C * Real.sqrt (n₁ : ℝ) / 6)) < Real.exp (-Real.log (32 / ε)) :=
        Real.exp_lt_exp.mpr (by linarith only [hgt])
      rw [Real.exp_neg (Real.log (32 / ε)), Real.exp_log (by positivity), inv_div] at hexp
      linarith only [hexp]
    -- Tail 3: `(4 * 2^⌊(9/20) * L⌋₊ + 4) / X < ε / 16`.
    have hterm3 : (4 * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4) / (X : ℝ) < ε / 16 := by
      have h2le : (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ ≤ Real.sqrt (X : ℝ) := by
        have hfl : (⌊(9 / 20 : ℝ) * L⌋₊ : ℝ) ≤ (9 / 20 : ℝ) * L :=
          Nat.floor_le (by linarith only [hL_ge_100])
        have hpow_exp : (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ =
            Real.exp ((⌊(9 / 20 : ℝ) * L⌋₊ : ℝ) * Real.log 2) := by
          rw [mul_comm (⌊(9 / 20 : ℝ) * L⌋₊ : ℝ) (Real.log 2),
            Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
        have hsqrt_exp : Real.sqrt (X : ℝ) = Real.exp ((L / 2) * Real.log 2) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hX_pos]
          congr 1
          dsimp only [L]
          field_simp [ne_of_gt hlog2_pos]
        rw [hpow_exp, hsqrt_exp]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (by linarith only [hfl, hL_ge_100]) (le_of_lt hlog2_pos))
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ X))
      have hnum : 4 * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4 ≤ 8 * Real.sqrt (X : ℝ) := by
        linarith only [h2le, hsqrt_ge1]
      have hsqrt_big : 128 / ε < Real.sqrt (X : ℝ) := by
        have h1 : ⌈(128 / ε) ^ 2⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX_X3
        have h2 : (128 / ε) ^ 2 < (X : ℝ) := by
          have hceil : (128 / ε) ^ 2 ≤ (⌈(128 / ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
          have hcast : ((⌈(128 / ε) ^ 2⌉₊ : ℝ) + 1) ≤ (X : ℝ) := by exact_mod_cast h1
          linarith only [hceil, hcast]
        have hsq : (128 / ε) ^ 2 < (Real.sqrt (X : ℝ)) ^ 2 := by
          rwa [Real.sq_sqrt (le_of_lt hX_pos)]
        have hnn : 0 ≤ 128 / ε := by positivity
        nlinarith only [hsq, hnn, Real.sqrt_nonneg (X : ℝ)]
      have hdiv_le : (4 * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4) / (X : ℝ) ≤
          8 / Real.sqrt (X : ℝ) := by
        calc
          (4 * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4) / (X : ℝ)
              ≤ (8 * Real.sqrt (X : ℝ)) / (X : ℝ) :=
                div_le_div_of_nonneg_right hnum (le_of_lt hX_pos)
          _ = 8 / Real.sqrt (X : ℝ) := by
                have hne : Real.sqrt (X : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hX_pos)
                have hXsq : (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
                  (Real.mul_self_sqrt (le_of_lt hX_pos)).symm
                rw [show (8 * Real.sqrt (X : ℝ)) / (X : ℝ) =
                    (8 * Real.sqrt (X : ℝ)) / (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) by
                  rw [← hXsq]]
                field_simp [hne]
      have hlt_eps : 8 / Real.sqrt (X : ℝ) < ε / 16 := by
        rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hX_pos) (by norm_num)]
        have := (div_lt_iff₀ hε).mp hsqrt_big
        linarith only [this]
      linarith only [hdiv_le, hlt_eps]
    -- Apply Lemma 3.2 for every `n ∈ Finset.Icc n₁ n₂` and average over `n`.
    have hper_n : ∀ n ∈ Finset.Icc n₁ n₂,
        (((dyadicOdd X).filter E).card : ℝ) / ((X : ℝ) / 4) ≤
          (ε / 8 + ε / 16 + ε / 16 + ε / 4) +
          4 * ((3 ^ m : ℕ) : ℝ) *
            ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
                (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
              ndSumProb n S *
                ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                    (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                      (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
      intro n hn
      have hn_lo : n₁ ≤ n := (Finset.mem_Icc.mp hn).1
      have hmn : m ≤ n := le_trans hn1_m hn_lo
      have hn_Nmix : Nmix ≤ n := le_trans hn1_Nmix hn_lo
      rcases hpow_b n hn with ⟨h8pow, hBpow, hSm_le⟩
      have hL32 := syr_pushforward_dyadic_bound (E := E) hm1 hmn hC_nn hX16
        (by positivity : 0 ≤ Cmix * (m : ℝ) ^ (-(2 : ℝ))) h8pow
        (fun N hN_dyad hEN hS_cond => by
          have hN_gt : X / 2 < N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN_dyad).1).1
          have hS_le : (syracuseVals n N).sum ≤ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ := by
            apply Nat.le_floor
            linarith [(abs_le.mp hS_cond).2]
          have h2B_lt : 2 ^ (syracuseVals n N).sum * B < N := by
            have h1 : 2 ^ (syracuseVals n N).sum * B ≤
                2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ * B :=
              Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) hS_le)
            omega
          exact hE_step n (le_trans hm1 hmn) N hEN h2B_lt)
        (fun S hS_cond => hmix n hn_Nmix m hmn hm1 S hS_cond)
      have h2_le : 2 * Real.exp (-(C * Real.sqrt (n : ℝ) / 6)) ≤
          2 * Real.exp (-(C * Real.sqrt (n₁ : ℝ) / 6)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have hs : Real.sqrt (n₁ : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.sqrt_le_sqrt (Nat.cast_le.mpr hn_lo)
        nlinarith only [hC_nn, hs]
      have h3_le : (4 * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 4) / (X : ℝ) ≤
          (4 * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4) / (X : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hX_pos)
        have hp : (2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤
            (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ :=
          pow_le_pow_right₀ (by norm_num) hSm_le
        linarith only [hp]
      linarith only [hL32, hterm1, hterm2, hterm3, hterm4, h2_le, h3_le]
    have hsum_n := Finset.sum_le_sum hper_n
    rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum,
      Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul] at hsum_n
    have hspan_pos : (0 : ℝ) < ((n₂ + 1 - n₁ : ℕ) : ℝ) := by
      have : 1 ≤ n₂ + 1 - n₁ := by omega
      exact_mod_cast this
    have hspan_eq : n₂ + 1 - n₁ = n₂ - n₁ + 1 := by omega
    have hdiv_n := div_le_div_of_nonneg_right hsum_n (le_of_lt hspan_pos)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hspan_pos), add_div,
      mul_div_cancel_left₀ _ (ne_of_gt hspan_pos), mul_div_assoc, hspan_eq] at hdiv_n
    have havgE := havg_le E
    have hlogE : logRatio E X < δ := hX₂ X hX_X2
    have hterm5 : 4 * ((3 ^ m : ℕ) : ℝ) * (20 * (45 * C + 18) * logRatio E X) < ε / 4 := by
      have h1 : 4 * ((3 ^ m : ℕ) : ℝ) * (20 * (45 * C + 18) * logRatio E X) <
          4 * ((3 ^ m : ℕ) : ℝ) * (20 * (45 * C + 18) * δ) := by
        have hc_pos : 0 < 4 * ((3 ^ m : ℕ) : ℝ) * (20 * (45 * C + 18)) := by positivity
        nlinarith only [hc_pos, hlogE]
      have h2 : 4 * ((3 ^ m : ℕ) : ℝ) * (20 * (45 * C + 18) * δ) = ε / 4 := by
        dsimp only [δ]
        have h3ne : ((3 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
        have hCne : 45 * C + 18 ≠ 0 := by positivity
        field_simp [h3ne, hCne]
        ring
      linarith only [h1, h2]
    have havg_mul :
        4 * ((3 ^ m : ℕ) : ℝ) *
          ((∑ n ∈ Finset.Icc n₁ n₂,
            ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
                (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)),
              ndSumProb n S *
                ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                    (fun M : ℕ => E M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                      (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X)) /
            ((n₂ - n₁ + 1 : ℕ) : ℝ)) ≤
        4 * ((3 ^ m : ℕ) : ℝ) * (20 * (45 * C + 18) * logRatio E X) :=
      mul_le_mul_of_nonneg_left havgE (by positivity)
    have hdyad_le : (((dyadicOdd X).filter E).card : ℝ) / ((X : ℝ) / 4) ≤ 3 * ε / 4 := by
      linarith only [hdiv_n, havg_mul, hterm5]
    -- Since every `N ∈ E` is odd, `(dyadicOdd X).filter E = (Finset.Ioc (X/2) X).filter E`.
    have hflt_eq : (dyadicOdd X).filter E = (Finset.Ioc (X / 2) X).filter E := by
      ext N
      simp only [dyadicOdd, Finset.mem_filter]
      exact ⟨fun ⟨⟨hI, _⟩, hE⟩ => ⟨hI, hE⟩, fun ⟨hI, hE⟩ => ⟨⟨hI, hE_odd N hE⟩, hE⟩⟩
    rw [hflt_eq, div_le_iff₀ hX4_pos] at hdyad_le
    linarith only [hdyad_le]
  have hup := upperNatDensity_le_of_dyadic_Ioc (A := E) (η := 3 * ε / 16) (by positivity)
    ⟨X₀, hdyad_bound⟩
  linarith only [hup, hε]

/-- **Theorem 3 (Syracuse-Forward-Invariant Master Log-to-Natural Upgrade)**:
for every `ε > 0`, there exists `δ > 0` such that EVERY Syracuse-forward-invariant odd predicate
`E` with `upperLogDensity E < δ` has `upperNatDensity E < ε`. -/
theorem upperNatDensity_lt_of_upperLogDensity_lt_of_mixing
    (hMix : SyrCondMixingHyp) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ E : ℕ → Prop,
        (∀ N : ℕ, E N → Odd N ∧ E (syracuseStep N)) →
        upperLogDensity E < δ →
        upperNatDensity E < ε := by
  rcases upperNatDensity_lt_of_upperLogDensity_lt_of_bounded_syr_inv_of_mixing hMix 1 le_rfl hε with
    ⟨δ, hδ, hmain⟩
  refine ⟨δ, hδ, fun E hE hlog => hmain E (fun N hEN => (hE N hEN).1) ?_ hlog⟩
  have hiter : ∀ k N : ℕ, E N → E (syracuseIter k N) := by
    intro k
    induction k with
    | zero => intro N hEN; exact hEN
    | succ k ih =>
      intro N hEN
      rw [syracuseIter_succ]
      exact ih (syracuseStep N) (hE N hEN).2
  intro n _ N hEN _
  exact hiter n N hEN

/-- **Theorem 3 (Master `HasLogDensityZero ↔ HasNatDensityZero` Metatheorem)**:
for EVERY Collatz-forward-invariant predicate `A` (`∀ N ≥ 1, A N → A (collatzStep N)`),
`HasNatDensityZero A ↔ HasLogDensityZero A`! -/
theorem hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant_of_mixing
    (hMix : SyrCondMixingHyp) {A : ℕ → Prop}
    (hinv : ∀ N : ℕ, 1 ≤ N → A N → A (collatzStep N)) :
    HasNatDensityZero A ↔ HasLogDensityZero A := by
  constructor
  · exact hasLogDensityZero_of_hasNatDensityZero
  · intro hlog0
    have hiter : ∀ k N : ℕ, 1 ≤ N → A N → A (collatzIter k N) := by
      intro k
      induction k with
      | zero => intro N _ hA; exact hA
      | succ k ih =>
        intro N hN hA
        rw [collatzIter_succ]
        exact ih (collatzStep N) (collatzIter_pos_of_pos (by omega) 1) (hinv N hN hA)
    let E : ℕ → Prop := fun N => Odd N ∧ A N
    have hE_inv : ∀ N : ℕ, E N → Odd N ∧ E (syracuseStep N) := by
      intro N ⟨hodd, hAN⟩
      have hN1 : 1 ≤ N := by
        rcases hodd with ⟨k, rfl⟩; omega
      have hodd_mod : N % 2 = 1 := Nat.odd_iff.mp hodd
      refine ⟨hodd, Nat.odd_iff.mpr (syracuseStep_mod_two N), ?_⟩
      rw [← collatzIter_syracuseStep hodd_mod]
      exact hiter (syracuseVal N + 1) N hN1 hAN
    have hE_log0 : upperLogDensity E = 0 := by
      apply le_antisymm _ (upperLogDensity_nonneg E)
      have hmono : upperLogDensity E ≤ upperLogDensity A :=
        upperLogDensity_mono fun N _ hEN => hEN.2
      rw [(upperLogDensity_eq_zero_iff A).mpr hlog0] at hmono
      exact hmono
    have hE_nat0 : upperNatDensity E = 0 := by
      apply le_antisymm _ (upperNatDensity_nonneg E)
      apply le_of_forall_pos_le_add
      intro ε hε
      rcases upperNatDensity_lt_of_upperLogDensity_lt_of_mixing hMix hε with ⟨δ, hδ, hup⟩
      have hlt := hup E hE_inv (by rw [hE_log0]; exact hδ)
      linarith
    have hlift : upperNatDensity A ≤ 2 * upperNatDensity E := by
      apply upperNatDensity_le_two_mul_of_stripTwos
      intro N hN hAN
      refine ⟨Nat.odd_iff.mpr (stripTwos_mod_two (by omega)), ?_⟩
      rw [← collatzIter_twoVal N]
      exact hiter (twoVal N) N hN hAN
    rw [← upperNatDensity_eq_zero_iff]
    apply le_antisymm _ (upperNatDensity_nonneg A)
    linarith

end MasterUpgrade

/-!
## 5. Resolution of Tao (2019/2022) Remark 1.16 & Arithmetic Progressions (Theorems 4.1–4.2)
-/

section TaoRemark116

open scoped Classical

private theorem tendsto_rpow_neg_one_fifth_log_nd :
    Filter.Tendsto (fun M : ℕ => (Real.log (M : ℝ)) ^ (-(1 / 5 : ℝ))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.exp (Real.log x * (-(1 / 5 : ℝ))))
      Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun x : ℝ => Real.log x * (-(1 / 5 : ℝ)))
        Filter.atTop Filter.atBot :=
      Real.tendsto_log_atTop.atTop_mul_const_of_neg (by norm_num)
    exact Real.tendsto_exp_atBot.comp hmul
  have h2 : Filter.Tendsto (fun x : ℝ => x ^ (-(1 / 5 : ℝ))) Filter.atTop (nhds 0) := by
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact (Real.rpow_def_of_pos hx _).symm
  exact h2.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- **Theorem 4.1(1) (Constant-Cutoff Natural Density Decay)**:
for every `ε > 0`, there exists `N₀ : ℕ` such that the set of integers whose entire Collatz orbit
stays strictly above `N₀` has upper natural density `< ε`. -/
theorem tao_remark_1_16_cutoff_natural_density_of_mixing (hMix : SyrCondMixingHyp)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, upperNatDensity (fun n => ∀ k : ℕ, N₀ < collatzIter k n) < ε := by
  rcases upperNatDensity_lt_of_upperLogDensity_lt_of_mixing hMix (by linarith : 0 < ε / 2) with
    ⟨δ, hδ, hup⟩
  rcases tao_theorem_1_7_unconditional with ⟨C, hC, N₁, h17⟩
  have htend : Filter.Tendsto (fun M : ℕ => C * (Real.log (M : ℝ)) ^ (-(1 / 5 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_rpow_neg_one_fifth_log_nd.const_mul C
  have hev := (htend.eventually (Iio_mem_nhds hδ)).and (Filter.eventually_ge_atTop N₁)
  rcases hev.exists with ⟨N₀, hN₀_lt, hN₀_N1⟩
  refine ⟨N₀, ?_⟩
  let Eodd : ℕ → Prop := fun n => Odd n ∧ ∀ k : ℕ, N₀ < syracuseIter k n
  have hEodd_inv : ∀ n : ℕ, Eodd n → Odd n ∧ Eodd (syracuseStep n) := by
    intro n ⟨hodd, hall⟩
    refine ⟨hodd, Nat.odd_iff.mpr (syracuseStep_mod_two n), fun k => ?_⟩
    rw [← syracuseIter_succ]
    exact hall (k + 1)
  have hlog_lt : upperLogDensity Eodd < δ := lt_of_le_of_lt (h17 N₀ hN₀_N1) hN₀_lt
  have hnat_odd : upperNatDensity Eodd < ε / 2 := hup Eodd hEodd_inv hlog_lt
  have hlift : upperNatDensity (fun n => ∀ k : ℕ, N₀ < collatzIter k n) ≤
      2 * upperNatDensity Eodd := by
    apply upperNatDensity_le_two_mul_of_stripTwos
    intro n hn hall
    refine ⟨Nat.odd_iff.mpr (stripTwos_mod_two (by omega)), ?_⟩
    have hiff := (forall_collatzIter_ge_iff_syracuseIter (M := N₀ + 1) hn).mp
      (fun k => Nat.succ_le_of_lt (hall k))
    intro k
    exact Nat.lt_of_succ_le (hiff k)
  linarith

/-- **Theorem 4.1(2) (Resolution of Terence Tao 2019/2022, Remark 1.16 — `collatzMin` Form)**:
for EVERY diverging function `f : ℕ → ℝ` (`Filter.Tendsto f Filter.atTop Filter.atTop`),
almost all positive integers in **natural (asymptotic) density** satisfy `(collatzMin n : ℝ) < f n`! -/
theorem tao_remark_1_16_natural_density_of_mixing (hMix : SyrCondMixingHyp)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => (collatzMin n : ℝ) < f n) := by
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff]
  apply le_antisymm _ (upperNatDensity_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rcases tao_remark_1_16_cutoff_natural_density_of_mixing hMix hε with ⟨N₀, hN₀⟩
  obtain ⟨Xf, hXf⟩ := (Filter.tendsto_atTop_atTop.mp hf) ((N₀ + 1 : ℕ) : ℝ)
  have hmono : upperNatDensity (fun n => ¬ (collatzMin n : ℝ) < f n) ≤
      upperNatDensity (fun n => ∀ k : ℕ, N₀ < collatzIter k n) := by
    apply upperNatDensity_mono_eventually (N₀ := Xf)
    intro n hn hnot k
    push Not at hnot
    have h1 : ((N₀ + 1 : ℕ) : ℝ) ≤ (collatzMin n : ℝ) := le_trans (hXf n hn) hnot
    have h2 : N₀ + 1 ≤ collatzMin n := Nat.cast_le.mp h1
    have h3 : N₀ + 1 ≤ collatzIter k n := (le_collatzMin_iff (N₀ + 1) n).mp h2 k
    omega
  linarith

/-- **Theorem 4.1(2) (`collatzIter` Form)**: for every diverging `f : ℕ → ℝ`,
`HasNatDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n)`. -/
theorem tao_remark_1_16_natural_density_iter_of_mixing (hMix : SyrCondMixingHyp)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) := by
  have h1 := tao_remark_1_16_natural_density_of_mixing hMix f hf
  have heq : (fun n => (collatzMin n : ℝ) < f n) =
      (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) := by
    funext n
    apply propext
    constructor
    · intro hlt
      rcases backwardTree_collatzMin n with ⟨k, hk⟩
      exact ⟨k, hk.symm ▸ hlt⟩
    · rintro ⟨k, hk⟩
      exact lt_of_le_of_lt (Nat.cast_le.mpr (Nat.sInf_le ⟨k, rfl⟩)) hk
  rwa [← heq]

/-- **Theorem 4.1(2) (Odd Syracuse Form)**: for every diverging `f : ℕ → ℝ`,
`HasNatDensityOne (fun n => Odd n → ∃ k : ℕ, (syracuseIter k n : ℝ) < f n)`. -/
theorem tao_remark_1_16_natural_density_syracuse_of_mixing (hMix : SyrCondMixingHyp)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => Odd n → ∃ k : ℕ, (syracuseIter k n : ℝ) < f n) := by
  have h1 := tao_remark_1_16_natural_density_iter_of_mixing hMix f hf
  rw [hasNatDensityOne_iff_compl_zero] at h1 ⊢
  refine hasNatDensityZero_mono h1 fun n hn hnot => ?_
  push Not at hnot
  rcases hnot with ⟨hodd, hge⟩
  intro ⟨k, hk⟩
  have hst : stripTwos n = n := stripTwos_odd_self (Nat.odd_iff.mp hodd)
  have hall : ∀ j : ℕ, ⌈f n⌉₊ ≤ syracuseIter j (stripTwos n) := by
    intro j
    rw [hst]
    exact Nat.ceil_le.mpr (hge j)
  have hcol := (forall_collatzIter_ge_iff_syracuseIter hn).mpr hall k
  have hle : f n ≤ (collatzIter k n : ℝ) := le_trans (Nat.le_ceil (f n)) (Nat.cast_le.mpr hcol)
  linarith

/-- **Theorem 4.2 (Natural Density `1` in Every Arithmetic Progression)**:
for every `a ≥ 1`, `b : ℕ`, and every diverging `f : ℕ → ℝ`,
`HasNatDensityOne (fun n => (collatzMin (a * n + b) : ℝ) < f n)`. -/
theorem tao_natural_density_ap_of_mixing (hMix : SyrCondMixingHyp)
    {a : ℕ} (ha : 1 ≤ a) (b : ℕ)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => (collatzMin (a * n + b) : ℝ) < f n) := by
  let fTilde : ℕ → ℝ := fun m => f ((m - b) / a)
  have hfTilde : Filter.Tendsto fTilde Filter.atTop Filter.atTop := by
    refine hf.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro K
    refine ⟨a * K + b, fun m hm => ?_⟩
    have hsub : a * K ≤ m - b := by omega
    calc
      K = (a * K) / a := (Nat.mul_div_right K (by omega)).symm
      _ ≤ (m - b) / a := Nat.div_le_div_right hsub
  have hB : HasNatDensityZero (fun m => ¬ (collatzMin m : ℝ) < fTilde m) :=
    (hasNatDensityOne_iff_compl_zero _).mp (tao_remark_1_16_natural_density_of_mixing hMix fTilde hfTilde)
  rw [hasNatDensityOne_iff_compl_zero]
  unfold HasNatDensityZero at hB ⊢
  rw [Metric.tendsto_atTop] at hB ⊢
  intro ε hε
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  obtain ⟨M₀, hM₀⟩ := hB (ε / ((a : ℝ) + (b : ℝ) + 1)) (by positivity)
  refine ⟨max M₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hM_ge : M₀ ≤ a * N + b := by
    have h1 : M₀ ≤ N := le_trans (le_max_left _ _) hN
    have h2 : N ≤ a * N := Nat.le_mul_of_pos_left N ha
    omega
  have hcard_le :
      ((Finset.Icc 1 N).filter (fun n => ¬ (collatzMin (a * n + b) : ℝ) < f n)).card ≤
        ((Finset.Icc 1 (a * N + b)).filter (fun m => ¬ (collatzMin m : ℝ) < fTilde m)).card := by
    refine Finset.card_le_card_of_injOn (fun n => a * n + b) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      have hdiv : (a * n + b - b) / a = n := by
        rw [Nat.add_sub_cancel, Nat.mul_div_right n (by omega)]
      dsimp only [fTilde]
      rw [hdiv]
      exact hn.2
    · intro n₁ _ n₂ _ heq
      dsimp only at heq
      have hmul : a * n₁ = a * n₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hdist := hM₀ (a * N + b) hM_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hAB_pos : (0 : ℝ) < ((a * N + b : ℕ) : ℝ) := by positivity
  have hAB_le : ((a * N + b : ℕ) : ℝ) / (N : ℝ) ≤ (a : ℝ) + (b : ℝ) + 1 := by
    push_cast
    rw [div_le_iff₀ hN_pos]
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    nlinarith
  have hcard_R :
      (((Finset.Icc 1 N).filter (fun n => ¬ (collatzMin (a * n + b) : ℝ) < f n)).card : ℝ) ≤
        (((Finset.Icc 1 (a * N + b)).filter (fun m => ¬ (collatzMin m : ℝ) < fTilde m)).card : ℝ) := by
    exact_mod_cast hcard_le
  have hcast :
      (((Finset.Icc 1 N).filter (fun n => ¬ (collatzMin (a * n + b) : ℝ) < f n)).card : ℝ) / (N : ℝ) ≤
        (((Finset.Icc 1 (a * N + b)).filter (fun m => ¬ (collatzMin m : ℝ) < fTilde m)).card : ℝ) /
          ((a * N + b : ℕ) : ℝ) * (((a * N + b : ℕ) : ℝ) / (N : ℝ)) := by
    rw [div_mul_div_cancel₀ (ne_of_gt hAB_pos)]
    exact div_le_div_of_nonneg_right hcard_R (le_of_lt hN_pos)
  have hdist' :
      (((Finset.Icc 1 (a * N + b)).filter (fun m => ¬ (collatzMin m : ℝ) < fTilde m)).card : ℝ) /
        ((a * N + b : ℕ) : ℝ) < ε / ((a : ℝ) + (b : ℝ) + 1) := by
    convert hdist using 4
    ext m; simp
  have hmul_lt :
      (((Finset.Icc 1 (a * N + b)).filter (fun m => ¬ (collatzMin m : ℝ) < fTilde m)).card : ℝ) /
        ((a * N + b : ℕ) : ℝ) * (((a * N + b : ℕ) : ℝ) / (N : ℝ)) < ε := by
    calc
      (((Finset.Icc 1 (a * N + b)).filter (fun m => ¬ (collatzMin m : ℝ) < fTilde m)).card : ℝ) /
          ((a * N + b : ℕ) : ℝ) * (((a * N + b : ℕ) : ℝ) / (N : ℝ))
          ≤ (((Finset.Icc 1 (a * N + b)).filter (fun m => ¬ (collatzMin m : ℝ) < fTilde m)).card : ℝ) /
              ((a * N + b : ℕ) : ℝ) * ((a : ℝ) + (b : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hAB_le (by positivity)
      _ < (ε / ((a : ℝ) + (b : ℝ) + 1)) * ((a : ℝ) + (b : ℝ) + 1) :=
            mul_lt_mul_of_pos_right hdist' (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hfin :
      (((Finset.Icc 1 N).filter (fun n => ¬ (collatzMin (a * n + b) : ℝ) < f n)).card : ℝ) / (N : ℝ) < ε :=
    lt_of_le_of_lt hcast hmul_lt
  convert hfin using 4
  ext n; simp

end TaoRemark116

/-!
## 6. Full Natural-Density Upgrade of `Collatz.TaoDivergence` (Theorem 4.3)
-/

section TaoDivergenceNaturalDensity

open scoped Classical

/-- **Theorem 4.3(1a) (Fixed-Delay Natural Density `1`)**:
for EVERY fixed delay `K : ℕ` and EVERY diverging `f : ℕ → ℝ`, almost all positive integers
(in **natural density**) have a Collatz iterate at step `k ≥ K` strictly below `f n`. -/
theorem tao_natural_density_delayed_almost_bounded_of_mixing (hMix : SyrCondMixingHyp) (K : ℕ)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => ∃ k : ℕ, K ≤ k ∧ (collatzIter k n : ℝ) < f n) := by
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff]
  apply le_antisymm _ (upperNatDensity_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rcases upperNatDensity_lt_of_upperLogDensity_lt_of_mixing hMix (by linarith : 0 < ε / 2) with
    ⟨δ, hδ, hup⟩
  rcases tao_theorem_1_7_delayed with ⟨C, hC, N₁, hdel⟩
  have htend : Filter.Tendsto
      (fun M : ℕ => ((9 / 2 : ℝ) ^ K * C) * (Real.log (M : ℝ)) ^ (-(1 / 5 : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa using tendsto_rpow_neg_one_fifth_log_nd.const_mul ((9 / 2 : ℝ) ^ K * C)
  have hev := (htend.eventually (Iio_mem_nhds hδ)).and (Filter.eventually_ge_atTop N₁)
  rcases hev.exists with ⟨M, hM_lt, hM_N1⟩
  let A : ℕ → Prop := fun n => ∀ k : ℕ, K ≤ k → M < collatzIter k n
  have hA_iter : ∀ j n : ℕ, A n → A (collatzIter j n) := by
    intro j n hAn k hk
    rw [← collatzIter_add]
    exact hAn (k + j) (by omega)
  let E : ℕ → Prop := fun n => Odd n ∧ A n
  have hE_inv : ∀ n : ℕ, E n → Odd n ∧ E (syracuseStep n) := by
    intro n ⟨hodd, hAn⟩
    refine ⟨hodd, Nat.odd_iff.mpr (syracuseStep_mod_two n), ?_⟩
    rw [← collatzIter_syracuseStep (Nat.odd_iff.mp hodd)]
    exact hA_iter (syracuseVal n + 1) n hAn
  have hE_log : upperLogDensity E < δ := by
    have h1 : upperLogDensity E ≤ upperLogDensity A := upperLogDensity_mono fun _ _ h => h.2
    have h2 := hdel K M hM_N1
    linarith
  have hE_nat : upperNatDensity E < ε / 2 := hup E hE_inv hE_log
  have hA_nat : upperNatDensity A < ε := by
    have hlift : upperNatDensity A ≤ 2 * upperNatDensity E := by
      apply upperNatDensity_le_two_mul_of_stripTwos
      intro n hn hAn
      refine ⟨Nat.odd_iff.mpr (stripTwos_mod_two (by omega)), ?_⟩
      rw [← collatzIter_twoVal n]
      exact hA_iter (twoVal n) n hAn
    linarith
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.mp hf) ((M + 1 : ℕ) : ℝ)
  have hmono : upperNatDensity (fun n => ¬ ∃ k : ℕ, K ≤ k ∧ (collatzIter k n : ℝ) < f n) ≤
      upperNatDensity A := by
    apply upperNatDensity_mono_eventually (N₀ := N₀)
    intro n hn hnot k hk
    push Not at hnot
    have hfk : f n ≤ (collatzIter k n : ℝ) := hnot k hk
    have hMf : ((M + 1 : ℕ) : ℝ) ≤ f n := hN₀ n hn
    have hle : M + 1 ≤ collatzIter k n := Nat.cast_le.mp (le_trans hMf hfk)
    omega
  linarith

/-- **Theorem 4.3(1b) (Consecutive-Window Natural Density `1`)**:
for EVERY fixed delay `K : ℕ`, EVERY window length `r : ℕ`, and EVERY diverging `f : ℕ → ℝ`,
almost all positive integers (in **natural density**) stay strictly below `f n` for `r + 1`
consecutive steps starting at some `k ≥ K`. -/
theorem tao_natural_density_consecutive_window_almost_bounded_of_mixing (hMix : SyrCondMixingHyp)
    (K r : ℕ) (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => ∃ k : ℕ, K ≤ k ∧ ∀ j ≤ r, (collatzIter (k + j) n : ℝ) < f n) := by
  let g : ℕ → ℝ := fun n => f n / ((4 ^ r : ℕ) : ℝ)
  have h4r_pos : (0 : ℝ) < ((4 ^ r : ℕ) : ℝ) := by positivity
  have hg : Filter.Tendsto g Filter.atTop Filter.atTop := by
    have hmul := hf.atTop_mul_const (inv_pos.mpr h4r_pos)
    refine hmul.congr fun n => ?_
    dsimp only [g]
    ring
  have hdel := tao_natural_density_delayed_almost_bounded_of_mixing hMix K g hg
  rw [hasNatDensityOne_iff_compl_zero] at hdel ⊢
  refine hasNatDensityZero_mono hdel fun n hn hnot => ?_
  intro ⟨k, hk, hlt⟩
  apply hnot
  refine ⟨k, hk, fun j hj => ?_⟩
  have hk_pos : 1 ≤ collatzIter k n := collatzIter_pos_of_pos (by omega) k
  have hstep : collatzIter (k + j) n ≤ 4 ^ j * collatzIter k n := by
    rw [Nat.add_comm, collatzIter_add]
    exact collatzIter_le_four_pow_mul hk_pos j
  have hpow : 4 ^ j ≤ 4 ^ r := Nat.pow_le_pow_right (by decide) hj
  have hle_nat : collatzIter (k + j) n ≤ 4 ^ r * collatzIter k n :=
    le_trans hstep (Nat.mul_le_mul_right _ hpow)
  have hle_real : (collatzIter (k + j) n : ℝ) ≤ ((4 ^ r : ℕ) : ℝ) * (collatzIter k n : ℝ) := by
    exact_mod_cast hle_nat
  have hmul_lt : ((4 ^ r : ℕ) : ℝ) * (collatzIter k n : ℝ) < f n := by
    have := mul_lt_mul_of_pos_left hlt h4r_pos
    dsimp only [g] at this
    rwa [mul_div_cancel₀ _ (ne_of_gt h4r_pos)] at this
  exact lt_of_le_of_lt hle_real hmul_lt

/-- **Theorem 4.3(1c) (Infinitely-Often Dichotomy in Natural Density `1`)**:
for EVERY diverging `f : ℕ → ℝ`, almost all positive integers (in **natural density**) EITHER
have a divergent orbit OR drop strictly below `f n` infinitely often! -/
theorem tao_natural_density_divergent_or_frequently_below_of_mixing (hMix : SyrCondMixingHyp)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne
      (fun n => DivergentOrbit n ∨ ∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n) := by
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff]
  apply le_antisymm _ (upperNatDensity_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rcases tao_remark_1_16_cutoff_natural_density_of_mixing hMix hε with ⟨M, hM_eps⟩
  let S := (Finset.Icc 1 M).filter (fun m => ¬ DivergentOrbit m)
  have hex_B : ∀ m : ℕ, ¬ DivergentOrbit m → ∃ B : ℕ, ∀ K : ℕ, ∃ k ≥ K, collatzIter k m < B := by
    intro m hndiv
    rw [divergentOrbit_iff_forall_exists_ge] at hndiv
    push Not at hndiv
    exact hndiv
  let Bfn : ℕ → ℕ := fun m =>
    if h : ¬ DivergentOrbit m then Classical.choose (hex_B m h) else 0
  have hBfn_spec : ∀ m : ℕ, ¬ DivergentOrbit m →
      ∀ K : ℕ, ∃ k ≥ K, collatzIter k m < Bfn m := by
    intro m hndiv
    simp only [Bfn, hndiv]
    exact Classical.choose_spec (hex_B m hndiv)
  let Bmax : ℕ := S.sup Bfn
  obtain ⟨N₀, hN₀⟩ := (Filter.tendsto_atTop_atTop.mp hf) (Bmax : ℝ)
  have hmono :
      upperNatDensity
        (fun n => ¬ (DivergentOrbit n ∨ ∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n)) ≤
      upperNatDensity (fun n => ∀ k : ℕ, M < collatzIter k n) := by
    apply upperNatDensity_mono_eventually (N₀ := max 1 N₀)
    intro n hn hnot
    push Not at hnot
    rcases hnot with ⟨hndiv, hnf⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
    have hnN0 : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn
    intro k₀
    by_contra hle
    push Not at hle
    set m := collatzIter k₀ n
    have hm1 : 1 ≤ m := collatzIter_pos_of_pos (by omega) k₀
    have hm_ndiv : ¬ DivergentOrbit m := fun hdm =>
      hndiv ((divergentOrbit_collatzIter_iff k₀ n).mp hdm)
    have hm_mem : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hle⟩, hm_ndiv⟩
    have hBm_le : Bfn m ≤ Bmax := Finset.le_sup hm_mem
    rcases Filter.eventually_atTop.mp hnf with ⟨K, hK⟩
    obtain ⟨j, hjK, hjlt⟩ := hBfn_spec m hm_ndiv K
    have hge_f : f n ≤ (collatzIter (j + k₀) n : ℝ) := hK (j + k₀) (by omega)
    have hiter : collatzIter (j + k₀) n = collatzIter j m := collatzIter_add j k₀ n
    rw [hiter] at hge_f
    have hlt_Bmax : collatzIter j m < Bmax := lt_of_lt_of_le hjlt hBm_le
    have hcast : (collatzIter j m : ℝ) < (Bmax : ℝ) := by exact_mod_cast hlt_Bmax
    have hBf : (Bmax : ℝ) ≤ f n := hN₀ n hnN0
    linarith
  linarith

/-- **Theorem 4.3(2a)**: `HasNatDensityZero DivergentOrbit ↔ HasLogDensityZero DivergentOrbit`. -/
theorem hasNatDensityZero_divergentOrbit_iff_log_of_mixing (hMix : SyrCondMixingHyp) :
    HasNatDensityZero DivergentOrbit ↔ HasLogDensityZero DivergentOrbit :=
  hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant_of_mixing hMix fun N _ h =>
    (divergentOrbit_collatzIter_iff 1 N).mpr h

/-- **Theorem 4.3(2b)**: `HasNatDensityZero (¬ IsBoundedOrbit) ↔ HasLogDensityZero (¬ IsBoundedOrbit)`. -/
theorem hasNatDensityZero_not_isBoundedOrbit_iff_log_of_mixing (hMix : SyrCondMixingHyp) :
    HasNatDensityZero (fun n => ¬ IsBoundedOrbit n) ↔
      HasLogDensityZero (fun n => ¬ IsBoundedOrbit n) :=
  hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant_of_mixing hMix fun N _ h =>
    (not_congr (isBoundedOrbit_collatzIter_iff 1 N)).mpr h

/-- **Theorem 4.3(2c)**: `HasNatDensityZero (¬ ReachesOne) ↔ HasLogDensityZero (¬ ReachesOne)`. -/
theorem hasNatDensityZero_not_reachesOne_iff_log_of_mixing (hMix : SyrCondMixingHyp) :
    HasNatDensityZero (fun n => ¬ ReachesOne n) ↔
      HasLogDensityZero (fun n => ¬ ReachesOne n) :=
  hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant_of_mixing hMix fun N _ h =>
    (not_congr (reachesOne_collatzIter_iff 1 N)).mpr h

/-- **Theorem 4.3(2d)**: `HasNatDensityZero ReachesNontrivialCycle ↔ HasLogDensityZero ReachesNontrivialCycle`. -/
theorem hasNatDensityZero_reachesNontrivialCycle_iff_log_of_mixing (hMix : SyrCondMixingHyp) :
    HasNatDensityZero ReachesNontrivialCycle ↔ HasLogDensityZero ReachesNontrivialCycle := by
  refine hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant_of_mixing hMix fun N _ h => ?_
  rw [reachesNontrivialCycle_iff_bounded_and_not_reachesOne] at h ⊢
  exact ⟨(isBoundedOrbit_collatzIter_iff 1 N).mpr h.1,
    (not_congr (reachesOne_collatzIter_iff 1 N)).mpr h.2⟩

private theorem le_two_pow_mul_collatzIter (j x : ℕ) : x ≤ 2 ^ j * collatzIter j x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [collatzIter_succ, pow_succ]
    have hstep : x ≤ 2 * collatzStep x := by
      unfold collatzStep
      split_ifs <;> omega
    have hih := ih (collatzStep x)
    calc
      x ≤ 2 * collatzStep x := hstep
      _ ≤ 2 * (2 ^ j * collatzIter j (collatzStep x)) := Nat.mul_le_mul_left 2 hih
      _ = 2 ^ j * 2 * collatzIter j (collatzStep x) := by ring

private theorem le_two_pow_sum_mul_collatzIter_of_le_syrSteps :
    ∀ (n N : ℕ), N % 2 = 1 → ∀ t : ℕ, t ≤ syracuseCollatzSteps n N →
      N ≤ 2 ^ (syracuseVals n N).sum * collatzIter t N := by
  intro n
  induction n with
  | zero =>
    intro N _ t ht
    have ht0 : t = 0 := by simp [syracuseCollatzSteps] at ht; omega
    subst ht0
    simp [syracuseVals]
  | succ n ih =>
    intro N hodd t ht
    simp only [syracuseCollatzSteps, syracuseVals, List.sum_cons, pow_add] at ht ⊢
    by_cases htle : t ≤ syracuseVal N + 1
    · cases t with
      | zero =>
        simp only [collatzIter_zero]
        exact Nat.le_mul_of_pos_left N (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
      | succ j =>
        rw [collatzIter_succ, collatzStep_odd hodd]
        have hj : j ≤ syracuseVal N := by omega
        have h1 : 3 * N + 1 ≤ 2 ^ j * collatzIter j (3 * N + 1) :=
          le_two_pow_mul_collatzIter j (3 * N + 1)
        have h2 : 2 ^ j ≤ 2 ^ syracuseVal N := Nat.pow_le_pow_right (by decide) hj
        have h3 : 2 ^ syracuseVal N ≤
            2 ^ syracuseVal N * 2 ^ (syracuseVals n (syracuseStep N)).sum :=
          Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
        have h4 : 2 ^ j * collatzIter j (3 * N + 1) ≤
            2 ^ syracuseVal N * 2 ^ (syracuseVals n (syracuseStep N)).sum *
              collatzIter j (3 * N + 1) :=
          Nat.mul_le_mul_right _ (le_trans h2 h3)
        omega
    · set t' := t - (syracuseVal N + 1)
      have ht_split : t = t' + (syracuseVal N + 1) := by omega
      have ht'_le : t' ≤ syracuseCollatzSteps n (syracuseStep N) := by omega
      have hiter_eq : collatzIter t N = collatzIter t' (syracuseStep N) := by
        rw [ht_split, collatzIter_add, collatzIter_syracuseStep hodd]
      rw [hiter_eq]
      have hih := ih (syracuseStep N) (syracuseStep_mod_two N) t' ht'_le
      have hmul := syracuseVal_mul_syracuseStep N
      calc
        N ≤ 3 * N + 1 := by omega
        _ = 2 ^ syracuseVal N * syracuseStep N := hmul.symm
        _ ≤ 2 ^ syracuseVal N *
              (2 ^ (syracuseVals n (syracuseStep N)).sum * collatzIter t' (syracuseStep N)) :=
            Nat.mul_le_mul_left _ hih
        _ = 2 ^ syracuseVal N * 2 ^ (syracuseVals n (syracuseStep N)).sum *
              collatzIter t' (syracuseStep N) := by ring

private theorem collatzIter_mul_pow_two_of_le_twoVal {t N : ℕ} (ht : t ≤ twoVal N) :
    2 ^ t * collatzIter t N = N := by
  induction t generalizing N with
  | zero => simp
  | succ t ih =>
    have hN0 : N ≠ 0 := by
      intro h; subst h; rw [twoVal_zero] at ht; omega
    have hNeven : N % 2 = 0 := by
      by_contra h
      have hodd : N % 2 = 1 := by omega
      rw [twoVal_odd hodd] at ht
      omega
    rw [twoVal_even hN0 hNeven] at ht
    rw [collatzIter_succ, collatzStep_even hNeven, pow_succ]
    have hih := ih (by omega : t ≤ twoVal (N / 2))
    have hrew : 2 ^ t * 2 * collatzIter t (N / 2) = 2 * (2 ^ t * collatzIter t (N / 2)) := by ring
    rw [hrew, hih]
    omega

private theorem twoVal_two_pow_nd (t : ℕ) : twoVal (2 ^ t) = t := by
  induction t with
  | zero => rfl
  | succ t iht =>
    rw [twoVal_even (by positivity) (by rw [pow_succ]; omega)]
    have hq : 2 ^ (t + 1) / 2 = 2 ^ t := by
      rw [pow_succ]; exact Nat.mul_div_left _ (by decide)
    rw [hq, iht]

private theorem hasNatDensityZero_pow_two_mul {m : ℕ} (hm : 1 ≤ m) :
    HasNatDensityZero (fun N : ℕ => ∃ t : ℕ, N = 2 ^ t * m) := by
  rw [← upperNatDensity_eq_zero_iff]
  apply le_antisymm _ (upperNatDensity_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  set X₀ : ℕ := max 1 (⌈(4 / ε) ^ 2 * 2⌉₊ + 1)
  apply upperNatDensity_le_of_eventually
  refine ⟨X₀, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hcard :
      ((Finset.Icc 1 X).filter (fun N : ℕ => ∃ t : ℕ, N = 2 ^ t * m)).card ≤ Nat.log 2 X + 1 := by
    rw [← Finset.card_range (Nat.log 2 X + 1)]
    refine Finset.card_le_card_of_injOn (fun N => twoVal (N / m)) ?_ ?_
    · intro N hN
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hN
      rcases hN.2 with ⟨t, rfl⟩
      have hdiv : (2 ^ t * m) / m = 2 ^ t := Nat.mul_div_left (2 ^ t) hm
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only
      rw [hdiv, twoVal_two_pow_nd t]
      have h2t_le : 2 ^ t ≤ X := by
        calc
          2 ^ t ≤ 2 ^ t * m := Nat.le_mul_of_pos_right _ hm
          _ ≤ X := hN.1.2
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
      by_contra hge
      have hpow_ge : 2 ^ (Nat.log 2 X + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · intro N₁ hN₁ N₂ hN₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hN₁ hN₂
      rcases hN₁.2 with ⟨t₁, rfl⟩
      rcases hN₂.2 with ⟨t₂, rfl⟩
      dsimp only at heq
      have hdiv1 : (2 ^ t₁ * m) / m = 2 ^ t₁ := Nat.mul_div_left (2 ^ t₁) hm
      have hdiv2 : (2 ^ t₂ * m) / m = 2 ^ t₂ := Nat.mul_div_left (2 ^ t₂) hm
      rw [hdiv1, hdiv2, twoVal_two_pow_nd t₁, twoVal_two_pow_nd t₂] at heq
      rw [heq]
  have hsq : (Nat.log 2 X) ^ 2 ≤ 2 * X :=
    le_trans (sq_le_two_mul_two_pow (Nat.log 2 X))
      (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega)))
  have hlog_le : ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (2 * (X : ℝ)) := by
    have hsqR : ((Nat.log 2 X : ℕ) : ℝ) ^ 2 ≤ 2 * (X : ℝ) := by exact_mod_cast hsq
    have h1 : ((Nat.log 2 X : ℕ) : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt hsqR
    have h2 : (1 : ℝ) ≤ Real.sqrt (2 * (X : ℝ)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ (X : ℝ) from by exact_mod_cast hX1])
    push_cast
    linarith
  have hX_big : (4 / ε) ^ 2 * 2 ≤ (X : ℝ) := by
    have h1 : ⌈(4 / ε) ^ 2 * 2⌉₊ ≤ X := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hX)
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have hsqrt_big : (4 / ε) * Real.sqrt 2 ≤ Real.sqrt (X : ℝ) := by
    have hsq' : ((4 / ε) * Real.sqrt 2) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (le_of_lt hX_pos)]
      exact hX_big
    have hnn : 0 ≤ (4 / ε) * Real.sqrt 2 := by positivity
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  unfold natRatio
  have hcast : (((Finset.Icc 1 X).filter (fun N : ℕ => ∃ t : ℕ, N = 2 ^ t * m)).card : ℝ) ≤
      2 * Real.sqrt (2 * (X : ℝ)) :=
    le_trans (Nat.cast_le.mpr hcard) hlog_le
  rw [div_le_iff₀ hX_pos]
  have h2X : Real.sqrt (2 * (X : ℝ)) = Real.sqrt 2 * Real.sqrt (X : ℝ) :=
    Real.sqrt_mul (by norm_num) (X : ℝ)
  have hXsq : (X : ℝ) = Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
    (Real.mul_self_sqrt (le_of_lt hX_pos)).symm
  have hmul : 4 * Real.sqrt 2 ≤ ε * Real.sqrt (X : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hsqrt_big (le_of_lt hε)
    have hrew : ε * ((4 / ε) * Real.sqrt 2) = 4 * Real.sqrt 2 := by field_simp [ne_of_gt hε]
    linarith
  have hmul2 : (4 * Real.sqrt 2) * Real.sqrt (X : ℝ) ≤ (ε * Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) :=
    mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg _)
  have hpos_rt : 0 ≤ Real.sqrt 2 * Real.sqrt (X : ℝ) := by positivity
  nlinarith

/-- **Theorem 4.3(2e) (Exact Single-Seed Backward-Tree Equivalence — All `m ≥ 1`, Even or Odd)**:
for EVERY `m ≥ 1`, `HasNatDensityZero (BackwardTree m) ↔ HasLogDensityZero (BackwardTree m)`! -/
theorem hasNatDensityZero_backwardTree_iff_log_of_mixing (hMix : SyrCondMixingHyp)
    {m : ℕ} (hm : 1 ≤ m) :
    HasNatDensityZero (BackwardTree m) ↔ HasLogDensityZero (BackwardTree m) := by
  constructor
  · exact hasLogDensityZero_of_hasNatDensityZero
  · intro hlog0
    let E : ℕ → Prop := fun N => Odd N ∧ BackwardTree m N
    have hE_log0 : upperLogDensity E = 0 := by
      apply le_antisymm _ (upperLogDensity_nonneg E)
      have hmono : upperLogDensity E ≤ upperLogDensity (BackwardTree m) :=
        upperLogDensity_mono fun _ _ h => h.2
      rw [(upperLogDensity_eq_zero_iff (BackwardTree m)).mpr hlog0] at hmono
      exact hmono
    have hE_step : ∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, E N → 2 ^ (syracuseVals n N).sum * m < N →
        E (syracuseIter n N) := by
      intro n hn N ⟨hodd, ⟨t, ht⟩⟩ hbig
      refine ⟨syracuseIter_odd_of_pos hn, ?_⟩
      have hodd_mod : N % 2 = 1 := Nat.odd_iff.mp hodd
      have ht_gt : syracuseCollatzSteps n N < t := by
        by_contra hle
        have hbound := le_two_pow_sum_mul_collatzIter_of_le_syrSteps n N hodd_mod t (by omega)
        rw [ht] at hbound
        omega
      refine ⟨t - syracuseCollatzSteps n N, ?_⟩
      rw [← collatzIter_syracuseCollatzSteps hodd_mod n, ← collatzIter_add,
        Nat.sub_add_cancel (le_of_lt ht_gt), ht]
    have hE_nat0 : upperNatDensity E = 0 := by
      apply le_antisymm _ (upperNatDensity_nonneg E)
      apply le_of_forall_pos_le_add
      intro ε hε
      rcases upperNatDensity_lt_of_upperLogDensity_lt_of_bounded_syr_inv_of_mixing hMix m hm hε with
        ⟨δ, hδ, hup⟩
      have hlt := hup E (fun _ h => h.1) hE_step (by rw [hE_log0]; exact hδ)
      linarith
    -- Lift from `E` (odd part) to `BackwardTree m`: every `N ≥ 1` in `BackwardTree m` either
    -- has `stripTwos N ∈ E` or satisfies `N = 2^t * m` (a zero-density geometric progression).
    let A1 : ℕ → Prop := fun N => E (stripTwos N)
    let A2 : ℕ → Prop := fun N => ∃ t : ℕ, N = 2 ^ t * m
    have hA1_nat0 : upperNatDensity A1 = 0 := by
      apply le_antisymm _ (upperNatDensity_nonneg A1)
      have hlift : upperNatDensity A1 ≤ 2 * upperNatDensity E :=
        upperNatDensity_le_two_mul_of_stripTwos fun _ _ h => h
      linarith
    have hA2_nat0 : upperNatDensity A2 = 0 :=
      (upperNatDensity_eq_zero_iff A2).mpr (hasNatDensityZero_pow_two_mul hm)
    have hcov : upperNatDensity (BackwardTree m) ≤ upperNatDensity (fun N => A1 N ∨ A2 N) := by
      apply upperNatDensity_mono
      intro N hN ⟨t, ht⟩
      by_cases hle : twoVal N ≤ t
      · left
        refine ⟨Nat.odd_iff.mpr (stripTwos_mod_two (by omega)), t - twoVal N, ?_⟩
        rw [← collatzIter_twoVal N, ← collatzIter_add, Nat.sub_add_cancel hle, ht]
      · right
        refine ⟨t, ?_⟩
        have heq := collatzIter_mul_pow_two_of_le_twoVal (by omega : t ≤ twoVal N)
        rw [ht] at heq
        exact heq.symm
    have hor := upperNatDensity_or_le A1 A2
    rw [← upperNatDensity_eq_zero_iff]
    apply le_antisymm _ (upperNatDensity_nonneg _)
    linarith

/-- **Theorem 4.3(3) (Finite-Verification Bridge for Positive Lower Natural Density of `ReachesOne`)**:
for EVERY `ε > 0`, there exists a single finite threshold `M₀ : ℕ` such that verifying `ReachesOne`
on `[1, M₀]` implies `1 - ε < lowerNatDensity ReachesOne`! -/
theorem exists_threshold_lowerNatDensity_reachesOne_gt_of_mixing (hMix : SyrCondMixingHyp)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, (∀ n : ℕ, 0 < n → n ≤ M₀ → ReachesOne n) →
      1 - ε < lowerNatDensity ReachesOne := by
  rcases tao_remark_1_16_cutoff_natural_density_of_mixing hMix hε with ⟨M₀, hM₀⟩
  refine ⟨M₀, fun hver => ?_⟩
  rw [lowerNatDensity_eq_one_sub_upperNatDensity_compl]
  have hmono : upperNatDensity (fun n => ¬ ReachesOne n) ≤
      upperNatDensity (fun n => ∀ k : ℕ, M₀ < collatzIter k n) := by
    apply upperNatDensity_mono
    intro n hn1 hnot k
    by_contra hle
    push Not at hle
    have hpos : 0 < collatzIter k n := collatzIter_pos_of_pos (by omega) k
    have hrk : ReachesOne (collatzIter k n) := hver (collatzIter k n) hpos hle
    exact hnot ((reachesOne_collatzIter_iff k n).mp hrk)
  linarith

end TaoDivergenceNaturalDensity

end
