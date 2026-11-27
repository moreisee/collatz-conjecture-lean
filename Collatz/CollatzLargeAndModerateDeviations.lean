module

public import Collatz.Terras
public import Collatz.StoppingTimeSpectrum
public import Collatz.TaoReduction
public import Collatz.CollatzMultiBlockTV
public import Collatz.CollatzCLT
public import Collatz.CollatzDonskerTightness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Exact Large & Moderate Deviations Principles for Collatz

Completing the classical probabilistic pentalogy for the Collatz dynamics (FLLN + CLT +
Donsker/Reflection + LIL/Arcsine + **LDP/MDP**) using purely finite sums and elementary real
analysis, this module establishes:

1. **§1 Exact Multiplicative `2`-Adic Large Deviations Principle (`LDP`) for Compressed Collatz**:
   - Exact binary Cramér/KL rate function `binRate p = log 2 - binEntropy p` on `[0, 1]`.
   - Exact multiplicative `2`-adic rounding `probIcc_compOddCount_mul_equiv` (uniform relative
     error `≤ 2^m / X` across EVERY `0 ≤ k ≤ m`, even on exponentially rare fibers!).
   - Exact two-sided interval LDP `compressed_oddCount_ldp_interval` for ALL `0 < c < 1` and
     ALL `0 ≤ a < b ≤ 1`, plus exact growth-factor LDPs `compressed_growth_ldp_upper`
     (`R ∈ (√3 / 2, 3/2)`) and `compressed_growth_ldp_lower` (`R ∈ (1/2, √3 / 2)`).
2. **§2 Exact Multiplicative `2`-Adic LDP for Syracuse & Lagarias–Weiss Peak-Growth Excursions**:
   - Exact Syracuse Cramér rate function `syrRate a = a log 2 + (a - 1) log(a - 1) - a log a`
     on `(1, ∞)`.
   - Exact multiplicative `2`-adic rounding `probOddIcc_syrValSum_mul_equiv` via
     `TaoReduction.exists_unique_mod_of_syracuseVals` (uniform relative error `≤ 4 · 2^s / X`!).
   - Exact two-sided interval LDP `syracuse_valSum_ldp_interval` (`1 < a < b`,
     `0 < c < 1 / (b log 2)`) and exact Lagarias–Weiss peak-growth excursion LDP
     `syracuse_peak_growth_ldp` across the ENTIRE upward spectrum `R ∈ (3/4, 3/2)` for every
     `0 < c < 1 / (2 log 2)`.
3. **§3 Exact Two-Sided Moderate Deviations Principle (`MDP`) `4.82×` Past Terras**:
   - Exploits `CollatzMultiBlockTV.tv_fixed_horizon_odd_Icc` (arbitrary-`A` superpolynomial TV
     error `O_A((log X)^{-A})`) + exact finite-truncation exponential-tilting upper tails and
     uniform sharp-variance local-window lower tails for `2 - Geom(1/2)` to prove the exact
     Gaussian quadratic rate `-1 / 2` for upper, lower, and absolute tails at EVERY horizon
     `0 < c < 1 / log(4/3)` and EVERY moderate-deviation scale `b(X) → ∞` with
     `b(X) ≤ M √(log log X)`, on both `oddIcc X` and ALL `[1, X]` (`probIcc X`), plus the
     exact Brownian variance-`c` rate `-1 / (2 * c)` (`syracuse_mdp_brownian_rate_odd_Icc`).
4. **§4 Exact Terras Stopping-Time LDP Rate Function (`StoppingTimeSpectrum` Bridge)**:
   - Bridges `StoppingTimeSpectrum.tendsto_log_terrasDensity_div_beatty32` to `binRate`
     (`terras_fiber_ldp_rate`) and establishes the exact survival-tail LDP
     `terras_stoppingTime_tail_ldp`: `(1 / K) * log (terrasTailDensity K) → -binRate (log 2 / log 3)`.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Exact Multiplicative `2`-Adic Large Deviations Principle for Compressed Collatz
-/

section CompressedLDP

private theorem log_two_pos_ldp : 0 < Real.log 2 := Real.log_pos (by norm_num)
private theorem log_three_pos_ldp : 0 < Real.log 3 := Real.log_pos (by norm_num)
private theorem log_four_thirds_pos_ldp : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)

/-- Exact binary Cramér / Kullback–Leibler large-deviation rate function for `Bernoulli(1/2)`:
`binRate p = p log p + (1 - p) log (1 - p) + log 2` (with `0 log 0 = 0` at `p = 0, 1`). -/
noncomputable def binRate (p : ℝ) : ℝ :=
  (if p ≤ 0 then 0 else p * Real.log p) +
  (if 1 ≤ p then 0 else (1 - p) * Real.log (1 - p)) + Real.log 2

theorem binRate_zero : binRate 0 = Real.log 2 := by
  unfold binRate; simp

theorem binRate_one : binRate 1 = Real.log 2 := by
  unfold binRate; simp

theorem binRate_half : binRate (1 / 2 : ℝ) = 0 := by
  unfold binRate
  have h1 : ¬ ((1 / 2 : ℝ) ≤ 0) := by norm_num
  have h2 : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
  simp only [h1, h2, ↓reduceIte]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]
  ring

theorem binRate_eq_log_two_sub_binEntropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binRate p = Real.log 2 - binEntropy p := by
  unfold binRate binEntropy
  have h1 : ¬ (p ≤ 0) := not_le.mpr hp0
  have h2 : ¬ (1 ≤ p) := not_le.mpr hp1
  simp only [h1, h2, ↓reduceIte]; ring

/-- Derivative of `binRate` on the open interval `(0, 1)`: `binRate'(p) = log (p / (1 - p))`. -/
private theorem hasDerivAt_binRate {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt binRate (Real.log (p / (1 - p))) p := by
  have heq : binRate =ᶠ[nhds p] (fun t => t * Real.log t + (1 - t) * Real.log (1 - t) + Real.log 2) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with t ht
    unfold binRate
    simp only [not_le.mpr ht.1, not_le.mpr ht.2, ↓reduceIte]
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log p + p * p⁻¹) p :=
    (hasDerivAt_id p).mul (Real.hasDerivAt_log hp0.ne')
  have h1p : 0 < 1 - p := by linarith only [hp1]
  have h2a : HasDerivAt (fun t : ℝ => 1 - t) (-1) p := by
    exact (hasDerivAt_id p).const_sub (1 : ℝ)
  have h2b : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - p)⁻¹ * (-1)) p :=
    (Real.hasDerivAt_log h1p.ne').comp p h2a
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - p) + (1 - p) * ((1 - p)⁻¹ * (-1))) p := h2a.mul h2b
  have hsum := (h1.add h2).add_const (Real.log 2)
  refine (hsum.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [Real.log_div hp0.ne' h1p.ne', mul_inv_cancel₀ hp0.ne',
      show (1 - p) * ((1 - p)⁻¹ * (-1)) = -((1 - p) * (1 - p)⁻¹) by ring,
      mul_inv_cancel₀ h1p.ne']
  ring

/-- Continuity of `x * log x` at `0` from the right (zero-limit via `log x ≥ -1 / √x`). -/
private theorem tendsto_mul_log_zero_right :
    Filter.Tendsto (fun x : ℝ => x * Real.log x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  refine ⟨min (1 / 2) ((ε / 4) ^ 2), lt_min (by norm_num) (by positivity), fun x hx hdist => ?_⟩
  have hx0 : 0 < x := hx
  have hdx : x < min (1 / 2) ((ε / 4) ^ 2) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hdist; exact hdist
  have hx_lt1 : x < 1 := lt_trans (lt_of_lt_of_le hdx (min_le_left _ _)) (by norm_num)
  have hlog_neg : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx_lt1.le
  -- `Real.log (1 / √x) ≤ 1 / √x`, so `-Real.log x = 2 * Real.log (1 / √x) ≤ 2 / √x`!
  have hrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlog_inv : -Real.log x ≤ 2 / Real.sqrt x := by
    have h1 : Real.log (1 / Real.sqrt x) ≤ 1 / Real.sqrt x := by
      linarith only [Real.log_le_sub_one_of_pos (div_pos one_pos hrt_pos)]
    have h2 : Real.log (1 / Real.sqrt x) = -(Real.log x) / 2 := by
      rw [one_div, Real.log_inv, Real.log_sqrt hx0.le]; ring
    linarith only [h1, h2, show 2 * (1 / Real.sqrt x) = 2 / Real.sqrt x by ring]
  have hmul : -(x * Real.log x) ≤ 2 * Real.sqrt x := by
    have h := mul_le_mul_of_nonneg_left hlog_inv hx0.le
    have hrew : x * (2 / Real.sqrt x) = 2 * Real.sqrt x := by
      conv_lhs => arg 1; rw [← Real.mul_self_sqrt hx0.le]
      field_simp [hrt_pos.ne']
    linarith only [h, hrew]
  have hrt_lt : Real.sqrt x < ε / 4 := by
    have hlt : x < (ε / 4) ^ 2 := lt_of_lt_of_le hdx (min_le_right _ _)
    calc Real.sqrt x < Real.sqrt ((ε / 4) ^ 2) := Real.sqrt_lt_sqrt hx0.le hlt
      _ = ε / 4 := Real.sqrt_sq (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx0.le hlog_neg)]
  linarith only [hmul, hrt_lt, hε]

theorem continuousOn_binRate : ContinuousOn binRate (Set.Icc 0 1) := by
  intro p hp
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · -- Continuity at `p = 0` within `[0, 1]`:
    rw [ContinuousWithinAt, binRate_zero]
    have h1 : Filter.Tendsto (fun t : ℝ => if t ≤ 0 then 0 else t * Real.log t)
        (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp tendsto_mul_log_zero_right ε hε
      refine ⟨δ, hδ0, fun x hx hdist => ?_⟩
      by_cases hx0 : x ≤ 0
      · simp [hx0, hε]
      · simp only [hx0, ↓reduceIte]
        exact hδ (lt_of_not_ge hx0) hdist
    have h2 : Filter.Tendsto (fun t : ℝ => if 1 ≤ t then 0 else (1 - t) * Real.log (1 - t))
        (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) := by
      have heq : (fun t : ℝ => if 1 ≤ t then 0 else (1 - t) * Real.log (1 - t)) =ᶠ[nhdsWithin 0 (Set.Icc 0 1)]
          (fun t : ℝ => (1 - t) * Real.log (1 - t)) := by
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht
        simp [not_le.mpr ht]
      have hc : ContinuousAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) 0 :=
        (continuousAt_const.sub continuousAt_id).mul
          ((Real.continuousAt_log (by norm_num)).comp (continuousAt_const.sub continuousAt_id))
      have hval : (1 - (0 : ℝ)) * Real.log (1 - 0) = 0 := by simp
      have hten : Filter.Tendsto (fun t : ℝ => (1 - t) * Real.log (1 - t))
          (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) := by
        simpa only [hval] using (hc.continuousWithinAt (s := Set.Icc 0 1)).tendsto
      exact hten.congr' heq.symm
    have hsum := (h1.add h2).add (tendsto_const_nhds (x := Real.log 2))
    change Filter.Tendsto (fun x : ℝ =>
      (if x ≤ 0 then 0 else x * Real.log x) +
      (if 1 ≤ x then 0 else (1 - x) * Real.log (1 - x)) + Real.log 2) _ _
    simpa only [zero_add] using hsum
  · rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · -- Continuity at `p = 1` within `[0, 1]`:
      rw [ContinuousWithinAt, binRate_one]
      have h1 : Filter.Tendsto (fun t : ℝ => if t ≤ 0 then 0 else t * Real.log t)
          (nhdsWithin 1 (Set.Icc 0 1)) (nhds 0) := by
        have heq : (fun t : ℝ => if t ≤ 0 then 0 else t * Real.log t) =ᶠ[nhdsWithin 1 (Set.Icc 0 1)]
            (fun t : ℝ => t * Real.log t) := by
          filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht
          simp [not_le.mpr ht]
        have hc : ContinuousAt (fun t : ℝ => t * Real.log t) 1 :=
          continuousAt_id.mul (Real.continuousAt_log (by norm_num))
        have hval : (1 : ℝ) * Real.log 1 = 0 := by simp
        have hten : Filter.Tendsto (fun t : ℝ => t * Real.log t)
            (nhdsWithin 1 (Set.Icc 0 1)) (nhds 0) := by
          simpa only [hval] using (hc.continuousWithinAt (s := Set.Icc 0 1)).tendsto
        exact hten.congr' heq.symm
      have h2 : Filter.Tendsto (fun t : ℝ => if 1 ≤ t then 0 else (1 - t) * Real.log (1 - t))
          (nhdsWithin 1 (Set.Icc 0 1)) (nhds 0) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ0, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp tendsto_mul_log_zero_right ε hε
        refine ⟨δ, hδ0, fun x hx hdist => ?_⟩
        by_cases hx1 : 1 ≤ x
        · simp [hx1, hε]
        · simp only [hx1, ↓reduceIte]
          have h1x : 0 < 1 - x := by linarith only [lt_of_not_ge hx1]
          have hd : dist (1 - x) 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos h1x]
            rw [Real.dist_eq] at hdist
            have := abs_sub_comm x 1; rw [this] at hdist; rwa [abs_of_pos h1x] at hdist
          exact hδ h1x hd
      have hsum := (h1.add h2).add (tendsto_const_nhds (x := Real.log 2))
      change Filter.Tendsto (fun x : ℝ =>
        (if x ≤ 0 then 0 else x * Real.log x) +
        (if 1 ≤ x then 0 else (1 - x) * Real.log (1 - x)) + Real.log 2) _ _
      simpa only [zero_add] using hsum
    · exact (hasDerivAt_binRate hp0 hp1).continuousAt.continuousWithinAt

theorem binRate_strictAntiOn : StrictAntiOn binRate (Set.Icc 0 (1 / 2 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2 : ℝ))
    (continuousOn_binRate.mono (Set.Icc_subset_Icc_right (by norm_num))) ?_
  intro x hx
  rw [interior_Icc] at hx
  have hx1 : x < 1 := lt_trans hx.2 (by norm_num)
  rw [(hasDerivAt_binRate hx.1 hx1).deriv]
  refine Real.log_neg (div_pos hx.1 (by linarith only [hx1])) ?_
  rw [div_lt_one (by linarith only [hx1])]; linarith only [hx.2]

theorem binRate_strictMonoOn : StrictMonoOn binRate (Set.Icc (1 / 2 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (1 / 2 : ℝ) 1)
    (continuousOn_binRate.mono (Set.Icc_subset_Icc_left (by norm_num))) ?_
  intro x hx
  rw [interior_Icc] at hx
  have hx0 : 0 < x := lt_trans (by norm_num) hx.1
  rw [(hasDerivAt_binRate hx0 hx.2).deriv]
  refine Real.log_pos ?_
  rw [one_lt_div (by linarith only [hx.2])]; linarith only [hx.1]

theorem binRate_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binRate p := by
  rw [← binRate_half]
  by_cases h : p ≤ 1 / 2
  · exact binRate_strictAntiOn.antitoneOn ⟨hp0, h⟩ ⟨by norm_num, le_rfl⟩ h
  · push Not at h
    exact binRate_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨h.le, hp1⟩ h.le

theorem binRate_le_log_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binRate p ≤ Real.log 2 := by
  by_cases h : p ≤ 1 / 2
  · rw [← binRate_zero]
    exact binRate_strictAntiOn.antitoneOn ⟨le_rfl, by norm_num⟩ ⟨hp0, h⟩ hp0
  · push Not at h
    rw [← binRate_one]
    exact binRate_strictMonoOn.monotoneOn ⟨h.le, hp1⟩ ⟨by norm_num, le_rfl⟩ hp1

theorem binRate_eq_zero_iff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binRate p = 0 ↔ p = 1 / 2 := by
  constructor
  · intro h0
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := binRate_strictAntiOn ⟨hp0, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
      rw [binRate_half] at this; linarith only [h0, this]
    · have := binRate_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hgt.le, hp1⟩ hgt
      rw [binRate_half] at this; linarith only [h0, this]
  · rintro rfl; exact binRate_half

/-- Helper: exact `Icc 1 X` residue-class counting error `≤ 1`. -/
private theorem card_Icc_mod_abs_diff_le_ldp {M r : ℕ} (hM : 0 < M) (hr : r < M) (X : ℕ) :
    |(((Finset.Icc 1 X).filter (fun n => n % M = r)).card : ℝ) - (X : ℝ) / (M : ℝ)| ≤ 1 := by
  set q := X / M
  have hdm : M * q + X % M = X := Nat.div_add_mod X M
  have hxm : X % M < M := Nat.mod_lt X hM
  have hlo : q ≤ ((Finset.Icc 1 X).filter (fun n => n % M = r)).card := by
    by_cases hr0 : r = 0
    · subst hr0
      have hinj : (Finset.Icc 1 q).card ≤ ((Finset.Icc 1 X).filter (fun n => n % M = 0)).card := by
        refine Finset.card_le_card_of_injOn (fun j => M * j) ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_filter] at hj ⊢
          exact ⟨⟨Nat.mul_pos hM hj.1, le_trans (Nat.mul_le_mul_left M hj.2) (by omega)⟩, Nat.mul_mod_right M j⟩
        · intro j₁ _ j₂ _ h; exact Nat.eq_of_mul_eq_mul_left hM h
      simpa using hinj
    · have hinj : (Finset.range q).card ≤ ((Finset.Icc 1 X).filter (fun n => n % M = r)).card := by
        refine Finset.card_le_card_of_injOn (fun j => M * j + r) ?_ ?_
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          refine ⟨⟨by omega, ?_⟩, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
          have h1 : M * (j + 1) ≤ M * q := Nat.mul_le_mul_left M hj
          rw [Nat.mul_succ] at h1; omega
        · intro j₁ _ j₂ _ h
          dsimp only at h
          exact Nat.eq_of_mul_eq_mul_left hM (by omega)
      simpa using hinj
  have hhi : ((Finset.Icc 1 X).filter (fun n => n % M = r)).card ≤ q + 1 := by
    have hinj : ((Finset.Icc 1 X).filter (fun n => n % M = r)).card ≤ (Finset.range (q + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun n => n / M) ?_ ?_
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hn ⊢
        have := Nat.div_le_div_right (c := M) hn.1.2; omega
      · intro n₁ hn₁ n₂ hn₂ hdiv
        simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
        have h1 := Nat.div_add_mod n₁ M; have h2 := Nat.div_add_mod n₂ M
        rw [hn₁.2] at h1; rw [hn₂.2] at h2; dsimp only at hdiv; rw [← h1, ← h2, hdiv]
    simpa using hinj
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hq_le : (q : ℝ) ≤ (X : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]; exact_mod_cast (show q * M ≤ X by rw [mul_comm]; omega)
  have hdiv_lt : (X : ℝ) / (M : ℝ) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hM_pos]
    have hnat : X < (q + 1) * M := by rw [Nat.succ_mul, mul_comm]; omega
    exact_mod_cast hnat
  have hloR : (q : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n => n % M = r)).card : ℝ) := Nat.cast_le.mpr hlo
  have hhiR : (((Finset.Icc 1 X).filter (fun n => n % M = r)).card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hhi
  exact abs_le.mpr ⟨by linarith only [hloR, hdiv_lt], by linarith only [hhiR, hq_le]⟩

/-- **Exact Multiplicative `2`-Adic Rounding Theorem for Compressed Collatz (`probIcc_compOddCount_mul_equiv`)**:
for EVERY `m, k : ℕ` and EVERY `X ≥ 1`,
`|probIcc X (fun n => compOddCount m n = k) - C(m, k) / 2^m| ≤ C(m, k) / X`
— uniform relative error `≤ 2^m / X` EVEN on exponentially rare fibers! -/
theorem probIcc_compOddCount_mul_equiv (m k : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    |probIcc X (fun n => compOddCount m n = k) - (Nat.choose m k : ℝ) / (2 : ℝ) ^ m| ≤
      (Nat.choose m k : ℝ) / (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  let Rk : Finset (Fin (2 ^ m)) := Finset.univ.filter (fun r => compOddCount m r.1 = k)
  have hRk_card : Rk.card = Nat.choose m k := card_compOddCount_eq m k
  have hpart : (@Finset.filter ℕ (fun n => compOddCount m n = k)
        (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) =
      Rk.biUnion (fun r => (Finset.Icc 1 X).filter (fun n => n % 2 ^ m = r.1)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion, Rk, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hIcc, hodd⟩
      refine ⟨⟨n % 2 ^ m, Nat.mod_lt n h2m_pos⟩, ?_, hIcc, rfl⟩
      rw [compOddCount_mod]; exact hodd
    · rintro ⟨r, hr, hIcc, hmod⟩
      refine ⟨hIcc, ?_⟩
      rw [← compOddCount_mod m n, hmod]; exact hr
  have hdisj : Set.PairwiseDisjoint (↑Rk : Set (Fin (2 ^ m)))
      (fun r => (Finset.Icc 1 X).filter (fun n => n % 2 ^ m = r.1)) := by
    intro r₁ _ r₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro n h1 h2
    exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  have hcard_eq : ((@Finset.filter ℕ (fun n => compOddCount m n = k)
        (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) =
      ∑ r ∈ Rk, (((Finset.Icc 1 X).filter (fun n => n % 2 ^ m = r.1)).card : ℝ) := by
    rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hexp_eq : ((Nat.choose m k : ℝ) / (2 : ℝ) ^ m) * (X : ℝ) =
      ∑ _r ∈ Rk, (X : ℝ) / (2 : ℝ) ^ m := by
    rw [Finset.sum_const, nsmul_eq_mul, hRk_card]; ring
  have hdiff_sum :
      |((@Finset.filter ℕ (fun n => compOddCount m n = k)
          (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) -
        ((Nat.choose m k : ℝ) / (2 : ℝ) ^ m) * (X : ℝ)| ≤ (Nat.choose m k : ℝ) := by
    rw [hcard_eq, hexp_eq, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ Rk, ((((Finset.Icc 1 X).filter (fun n => n % 2 ^ m = r.1)).card : ℝ) - (X : ℝ) / (2 : ℝ) ^ m)|
        ≤ ∑ r ∈ Rk, |(((Finset.Icc 1 X).filter (fun n => n % 2 ^ m = r.1)).card : ℝ) - (X : ℝ) / (2 : ℝ) ^ m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Rk, (1 : ℝ) := Finset.sum_le_sum fun r _ => by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using card_Icc_mod_abs_diff_le_ldp h2m_pos r.2 X
      _ = (Nat.choose m k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hRk_card]
  unfold probIcc
  have hrew : ((@Finset.filter ℕ (fun n => compOddCount m n = k)
        (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) / (X : ℝ) -
      (Nat.choose m k : ℝ) / (2 : ℝ) ^ m =
      (((@Finset.filter ℕ (fun n => compOddCount m n = k)
        (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) -
        ((Nat.choose m k : ℝ) / (2 : ℝ) ^ m) * (X : ℝ)) / (X : ℝ) := by
    field_simp [hX_pos.ne']
  rw [hrew, abs_div, abs_of_pos hX_pos]
  exact div_le_div_of_nonneg_right hdiff_sum hX_pos.le

/-- Elementary `log(m + 1) / m → 0` as `m → ∞`. -/
private theorem tendsto_log_add_one_div_ldp :
    Filter.Tendsto (fun m : ℕ => Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℕ := ⌈(4 / ε) ^ 2⌉₊ + 4
  refine ⟨M, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 1 by omega)
  have hlog_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) := Real.log_nonneg hm1_ge1
  -- `log(m + 1) = 2 * log(√(m + 1)) ≤ 2 * √(m + 1) ≤ 4 * √m`:
  have hrt_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hlog_ub : Real.log ((m + 1 : ℕ) : ℝ) ≤ 4 * Real.sqrt (m : ℝ) := by
    have h1 : Real.log (Real.sqrt ((m + 1 : ℕ) : ℝ)) ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      linarith only [Real.log_le_sub_one_of_pos hrt_pos]
    rw [Real.log_sqrt (by positivity)] at h1
    have h2 : Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      have hle : ((m + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by push_cast; linarith only [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast (show 1 ≤ m by omega)]
      calc Real.sqrt ((m + 1 : ℕ) : ℝ) ≤ Real.sqrt (4 * (m : ℝ)) := Real.sqrt_le_sqrt hle
        _ = 2 * Real.sqrt (m : ℝ) := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    linarith only [h1, h2]
  have hrt_gt : 4 / ε < Real.sqrt (m : ℝ) := by
    have hlt : (4 / ε) ^ 2 < (m : ℝ) := by
      have h1 : (4 / ε) ^ 2 ≤ (⌈(4 / ε) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(4 / ε) ^ 2⌉₊ : ℝ) + 4 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith only [h1, h2]
    calc 4 / ε = Real.sqrt ((4 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt (m : ℝ) := Real.sqrt_lt_sqrt (by positivity) hlt
  have hdiv_lt : 4 * Real.sqrt (m : ℝ) / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_pos]
    have h1 : 4 < ε * Real.sqrt (m : ℝ) := by linarith only [(div_lt_iff₀ hε).mp hrt_gt]
    have h2 := mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr hm_pos)
    rw [mul_assoc, Real.mul_self_sqrt hm_pos.le] at h2
    linarith only [h2]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hm_pos.le)]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hlog_ub hm_pos.le) hdiv_lt

/-- **Elementary Binomial Stirling Asymptotics (`tendsto_log_choose_div_pow_two`)**:
for EVERY `p ∈ [0, 1]` and EVERY sequence `k : ℕ → ℕ` with `∀ᶠ m, k m ≤ m` and `k m / m → p`,
`(1 / m) * Real.log ((Nat.choose m (k m) : ℝ) / 2^m) → -binRate p` as `m → ∞`! -/
theorem tendsto_log_choose_div_pow_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ → ℕ} (hk_le : ∀ᶠ m : ℕ in Filter.atTop, k m ≤ m)
    (hk_lim : Filter.Tendsto (fun m : ℕ => (k m : ℝ) / (m : ℝ)) Filter.atTop (nhds p)) :
    Filter.Tendsto (fun m : ℕ =>
      (1 / (m : ℝ)) * Real.log ((Nat.choose m (k m) : ℝ) / (2 : ℝ) ^ m))
      Filter.atTop (nhds (-binRate p)) := by
  have hrate_lim : Filter.Tendsto (fun m : ℕ => -binRate ((k m : ℝ) / (m : ℝ)))
      Filter.atTop (nhds (-binRate p)) := by
    have hcont : ContinuousWithinAt (fun x => -binRate x) (Set.Icc 0 1) p :=
      (continuousOn_binRate p ⟨hp0, hp1⟩).neg
    have hmem : ∀ᶠ m : ℕ in Filter.atTop, (k m : ℝ) / (m : ℝ) ∈ Set.Icc 0 1 := by
      filter_upwards [hk_le, Filter.eventually_ge_atTop 1] with m hkm hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      exact ⟨div_nonneg (Nat.cast_nonneg _) hm_pos.le,
             (div_le_one hm_pos).mpr (Nat.cast_le.mpr hkm)⟩
    exact hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hk_lim hmem)
  have hlo_lim : Filter.Tendsto (fun m : ℕ => -binRate ((k m : ℝ) / (m : ℝ)) -
      Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (nhds (-binRate p)) := by
    simpa only [sub_zero] using hrate_lim.sub tendsto_log_add_one_div_ldp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hrate_lim ?_ ?_
  · filter_upwards [hk_le, Filter.eventually_ge_atTop 1] with m hkm hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hlog_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ m + 1 by omega))
    rcases Nat.eq_zero_or_pos (k m) with hk0 | hk_pos
    · rw [hk0, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_div, binRate_zero, one_div,
          Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, Real.log_pow]
      have h1 : (m : ℝ)⁻¹ * -((m : ℝ) * Real.log 2) = -Real.log 2 := by field_simp [hm_pos.ne']
      rw [h1]; linarith only [div_nonneg hlog_nn hm_pos.le]
    · rcases eq_or_lt_of_le hkm with hkeq | hk_lt
      · rw [hkeq, Nat.choose_self, Nat.cast_one, div_self hm_pos.ne', binRate_one, one_div,
            Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, Real.log_pow]
        have h1 : (m : ℝ)⁻¹ * -((m : ℝ) * Real.log 2) = -Real.log 2 := by field_simp [hm_pos.ne']
        rw [h1]; linarith only [div_nonneg hlog_nn hm_pos.le]
      · have hsand := (choose_binEntropy_sandwich hk_pos hk_lt).1
        have hp_pos : 0 < (k m : ℝ) / (m : ℝ) := div_pos (Nat.cast_pos.mpr hk_pos) hm_pos
        have hp_lt1 : (k m : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hk_lt)
        have hch_pos : (0 : ℝ) < (Nat.choose m (k m) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkm)
        have hlog_ge : (m : ℝ) * binEntropy ((k m : ℝ) / (m : ℝ)) - Real.log ((m + 1 : ℕ) : ℝ) ≤
            Real.log (Nat.choose m (k m) : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hsand
          rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h1
        rw [Real.log_div hch_pos.ne' (by positivity), Real.log_pow,
            binRate_eq_log_two_sub_binEntropy hp_pos hp_lt1, one_div]
        have hmul := mul_le_mul_of_nonneg_left (show (m : ℝ) * binEntropy ((k m : ℝ) / (m : ℝ)) -
            Real.log ((m + 1 : ℕ) : ℝ) - (m : ℝ) * Real.log 2 ≤
            Real.log (Nat.choose m (k m) : ℝ) - (m : ℝ) * Real.log 2 by linarith only [hlog_ge])
          (inv_nonneg.mpr hm_pos.le)
        have hrew : (m : ℝ)⁻¹ * ((m : ℝ) * binEntropy ((k m : ℝ) / (m : ℝ)) -
            Real.log ((m + 1 : ℕ) : ℝ) - (m : ℝ) * Real.log 2) =
            -(Real.log 2 - binEntropy ((k m : ℝ) / (m : ℝ))) - Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
          field_simp [hm_pos.ne']; ring
        linarith only [hmul, hrew]
  · filter_upwards [hk_le, Filter.eventually_ge_atTop 1] with m hkm hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    rcases Nat.eq_zero_or_pos (k m) with hk0 | hk_pos
    · rw [hk0, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_div, binRate_zero, one_div,
          Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, Real.log_pow]
      have h1 : (m : ℝ)⁻¹ * -((m : ℝ) * Real.log 2) = -Real.log 2 := by field_simp [hm_pos.ne']
      linarith only [h1]
    · rcases eq_or_lt_of_le hkm with hkeq | hk_lt
      · rw [hkeq, Nat.choose_self, Nat.cast_one, div_self hm_pos.ne', binRate_one, one_div,
            Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, Real.log_pow]
        have h1 : (m : ℝ)⁻¹ * -((m : ℝ) * Real.log 2) = -Real.log 2 := by field_simp [hm_pos.ne']
        linarith only [h1]
      · have hsand := (choose_binEntropy_sandwich hk_pos hk_lt).2
        have hp_pos : 0 < (k m : ℝ) / (m : ℝ) := div_pos (Nat.cast_pos.mpr hk_pos) hm_pos
        have hp_lt1 : (k m : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hk_lt)
        have hch_pos : (0 : ℝ) < (Nat.choose m (k m) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkm)
        have hlog_le : Real.log (Nat.choose m (k m) : ℝ) ≤ (m : ℝ) * binEntropy ((k m : ℝ) / (m : ℝ)) := by
          have h1 := Real.log_le_log hch_pos hsand
          rwa [Real.log_exp] at h1
        rw [Real.log_div hch_pos.ne' (by positivity), Real.log_pow,
            binRate_eq_log_two_sub_binEntropy hp_pos hp_lt1, one_div]
        have hmul := mul_le_mul_of_nonneg_left (show Real.log (Nat.choose m (k m) : ℝ) - (m : ℝ) * Real.log 2 ≤
            (m : ℝ) * binEntropy ((k m : ℝ) / (m : ℝ)) - (m : ℝ) * Real.log 2 by linarith only [hlog_le])
          (inv_nonneg.mpr hm_pos.le)
        have hrew : (m : ℝ)⁻¹ * ((m : ℝ) * binEntropy ((k m : ℝ) / (m : ℝ)) - (m : ℝ) * Real.log 2) =
            -(Real.log 2 - binEntropy ((k m : ℝ) / (m : ℝ))) := by
          field_simp [hm_pos.ne']; ring
        linarith only [hmul, hrew]

/-- Helper: `⌊c * log X / log 2⌋₊ → ∞` for `c > 0`. -/
private theorem tendsto_floor_c_log2 {c : ℝ} (hc0 : 0 < c) :
    Filter.Tendsto (fun X : ℕ => ⌊c * Real.log (X : ℝ) / Real.log 2⌋₊) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨⌈Real.exp ((M : ℝ) * Real.log 2 / c + 1)⌉₊ + 2, fun X hX => ?_⟩
  have hL : (M : ℝ) * Real.log 2 / c ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp ((M : ℝ) * Real.log 2 / c + 1) ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp ((M : ℝ) * Real.log 2 / c + 1)⌉₊ ≤ X by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2; linarith only [h2]
  have hmul : (M : ℝ) * Real.log 2 ≤ c * Real.log (X : ℝ) := by linarith only [(div_le_iff₀ hc0).mp hL]
  have hdiv : (M : ℝ) ≤ c * Real.log (X : ℝ) / Real.log 2 := (le_div_iff₀ log_two_pos_ldp).mpr hmul
  exact (Nat.le_floor_iff (by positivity)).mpr hdiv

/-- Helper: `2^⌊c * log X / log 2⌋₊ / X ≤ X^(c - 1) → 0` for `0 < c < 1`. -/
private theorem tendsto_pow_two_floor_div {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ ⌊c * Real.log (X : ℝ) / Real.log 2⌋₊ / (X : ℝ))
      Filter.atTop (nhds 0) := by
  have h1c : 0 < 1 - c := by linarith only [hc1]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set L₀ : ℝ := max 1 (Real.log (2 / ε + 1) / (1 - c) + 1)
  refine ⟨⌈Real.exp L₀⌉₊ + 2, fun X hX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge : L₀ ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L₀ ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L₀⌉₊ ≤ X by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  have hL_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hL_ge)
  set m : ℕ := ⌊c * Real.log (X : ℝ) / Real.log 2⌋₊
  have h2m_le : (2 : ℝ) ^ m ≤ Real.exp (c * Real.log (X : ℝ)) := by
    have hfl : (m : ℝ) ≤ c * Real.log (X : ℝ) / Real.log 2 := Nat.floor_le (by positivity)
    have hmul : (m : ℝ) * Real.log 2 ≤ c * Real.log (X : ℝ) := (le_div_iff₀ log_two_pos_ldp).mp hfl
    calc (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (c * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hmul
  have hquot : (2 : ℝ) ^ m / (X : ℝ) ≤ Real.exp (-((1 - c) * Real.log (X : ℝ))) := by
    calc (2 : ℝ) ^ m / (X : ℝ) ≤ Real.exp (c * Real.log (X : ℝ)) / Real.exp (Real.log (X : ℝ)) := by
          rw [Real.exp_log hX_pos]; exact div_le_div_of_nonneg_right h2m_le hX_pos.le
      _ = Real.exp (c * Real.log (X : ℝ) - Real.log (X : ℝ)) := (Real.exp_sub _ _).symm
      _ = Real.exp (-((1 - c) * Real.log (X : ℝ))) := by congr 1; ring
  have hL2 : Real.log (2 / ε + 1) ≤ (1 - c) * Real.log (X : ℝ) := by
    have h1 : Real.log (2 / ε + 1) / (1 - c) ≤ Real.log (X : ℝ) := by
      have hle : Real.log (2 / ε + 1) / (1 - c) + 1 ≤ L₀ := le_max_right _ _
      linarith only [hle, hL_ge]
    linarith only [(div_le_iff₀ h1c).mp h1]
  have hexp_lt : Real.exp (-((1 - c) * Real.log (X : ℝ))) < ε := by
    rw [Real.exp_neg]
    calc (Real.exp ((1 - c) * Real.log (X : ℝ)))⁻¹ ≤ (2 / ε + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by
            calc 2 / ε + 1 = Real.exp (Real.log (2 / ε + 1)) := (Real.exp_log (by positivity)).symm
              _ ≤ Real.exp ((1 - c) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hL2)
      _ < ε := by
          rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
          have hrew : ε * (2 / ε + 1) = 2 + ε := by field_simp [hε.ne']
          linarith only [hrew, hε]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt hquot hexp_lt

/-- **Theorem 1.1 (`compressed_oddCount_ldp_interval`) — Exact Two-Sided Large Deviations Principle
for Compressed Collatz Odd-Step Proportions (`0 < c < 1`, ALL `0 ≤ a < b ≤ 1`)**:
letting `m X := ⌊c * log X / log 2⌋₊`,
`(1 / m X) * log (probIcc X (a ≤ compOddCount (m X) n / m X ≤ b))` converges to the exact
closed-form Cramér rate `-(if a ≤ 1/2 ∧ 1/2 ≤ b then 0 else if b < 1/2 then binRate b else binRate a)`! -/
theorem compressed_oddCount_ldp_interval {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    let m : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ) / Real.log 2⌋₊
    let I_ab : ℝ := if a ≤ 1 / 2 ∧ 1 / 2 ≤ b then 0 else if b < 1 / 2 then binRate b else binRate a
    Filter.Tendsto (fun X : ℕ =>
      (1 / (m X : ℝ)) * Real.log (probIcc X (fun n =>
        a ≤ (compOddCount (m X) n : ℝ) / (m X : ℝ) ∧
        (compOddCount (m X) n : ℝ) / (m X : ℝ) ≤ b)))
      Filter.atTop (nhds (-I_ab)) := by
  intro m I_ab
  have hm_inf : Filter.Tendsto m Filter.atTop Filter.atTop := tendsto_floor_c_log2 hc0
  have hrel : Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ (m X) / (X : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_pow_two_floor_div hc0 hc1
  -- Identify the optimal rate point `p* ∈ (0, 1) ∩ [a, b]` with `binRate p* = I_ab` AND `∀ p ∈ [a, b], I_ab ≤ binRate p`:
  set p_star : ℝ := if a ≤ 1 / 2 ∧ 1 / 2 ≤ b then 1 / 2 else if b < 1 / 2 then b else a
  have hp_mem : p_star ∈ Set.Icc a b := by
    dsimp only [p_star]; split_ifs with h1 h2
    · exact ⟨h1.1, h1.2⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact ⟨le_rfl, hab.le⟩
  have hp_int : 0 < p_star ∧ p_star < 1 := by
    dsimp only [p_star]; split_ifs with h1 h2
    · norm_num
    · exact ⟨lt_of_le_of_lt ha0 hab, lt_trans h2 (by norm_num)⟩
    · have ha_gt : 1 / 2 < a := by
        by_contra hle; push Not at hle
        exact h1 ⟨hle, le_of_not_gt h2⟩
      exact ⟨lt_trans (by norm_num) ha_gt, lt_of_lt_of_le hab hb1⟩
  have hrate_eq : binRate p_star = I_ab := by
    dsimp only [p_star, I_ab]; split_ifs <;> first | exact binRate_half | rfl
  have hrate_min : ∀ p ∈ Set.Icc a b, I_ab ≤ binRate p := by
    intro p hp
    have hp01 : 0 ≤ p ∧ p ≤ 1 := ⟨le_trans ha0 hp.1, le_trans hp.2 hb1⟩
    dsimp only [I_ab]; split_ifs with h1 h2
    · exact binRate_nonneg hp01.1 hp01.2
    · exact binRate_strictAntiOn.antitoneOn ⟨hp01.1, le_trans hp.2 h2.le⟩ ⟨le_trans ha0 hab.le, h2.le⟩ hp.2
    · have ha_gt : 1 / 2 < a := by
        by_contra hle; push Not at hle; exact h1 ⟨hle, le_of_not_gt h2⟩
      exact binRate_strictMonoOn.monotoneOn ⟨ha_gt.le, le_trans hab.le hb1⟩ ⟨le_trans ha_gt.le hp.1, hp01.2⟩ hp.1
  -- Pick a single witness integer `k* m ∈ [a * m, b * m]` with `k* m / m → p_star`:
  let k_wit : ℕ → ℕ := fun n =>
    if a ≤ 1 / 2 ∧ 1 / 2 ≤ b then
      if a < 1 / 2 then ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊ else ⌈(1 / 2 : ℝ) * (n : ℝ)⌉₊
    else if b < 1 / 2 then ⌊b * (n : ℝ)⌋₊ else ⌈a * (n : ℝ)⌉₊
  have hkwit_props : (∀ᶠ n : ℕ in Filter.atTop, k_wit n ≤ n ∧
        a ≤ (k_wit n : ℝ) / (n : ℝ) ∧ (k_wit n : ℝ) / (n : ℝ) ≤ b) ∧
      Filter.Tendsto (fun n : ℕ => (k_wit n : ℝ) / (n : ℝ)) Filter.atTop (nhds p_star) := by
    have hfl_tendsto : ∀ q : ℝ, 0 ≤ q →
        Filter.Tendsto (fun n : ℕ => (⌊q * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) Filter.atTop (nhds q) := by
      intro q hq
      have hlo : Filter.Tendsto (fun n : ℕ => q - 1 / (n : ℝ)) Filter.atTop (nhds q) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hlt := Nat.lt_floor_add_one (q * (n : ℝ))
        rw [sub_div' hn_pos.ne', div_le_div_iff_of_pos_right hn_pos]; linarith only [hlt]
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [div_le_iff₀ hn_pos]; exact Nat.floor_le (by positivity)
    have hcl_tendsto : ∀ q : ℝ, 0 ≤ q →
        Filter.Tendsto (fun n : ℕ => (⌈q * (n : ℝ)⌉₊ : ℝ) / (n : ℝ)) Filter.atTop (nhds q) := by
      intro q hq
      have hhi : Filter.Tendsto (fun n : ℕ => q + 1 / (n : ℝ)) Filter.atTop (nhds q) := by
        simpa only [add_zero] using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [le_div_iff₀ hn_pos]; exact Nat.le_ceil _
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ q * (n : ℝ) by positivity)
        rw [div_le_iff₀ hn_pos, add_mul, one_div_mul_cancel hn_pos.ne']; linarith only [hlt]
    have hlim : Filter.Tendsto (fun n : ℕ => (k_wit n : ℝ) / (n : ℝ)) Filter.atTop (nhds p_star) := by
      dsimp only [k_wit, p_star]; split_ifs with h1 h1' h2
      · exact hfl_tendsto (1 / 2) (by norm_num)
      · exact hcl_tendsto (1 / 2) (by norm_num)
      · exact hfl_tendsto b (le_trans ha0 hab.le)
      · exact hcl_tendsto a ha0
    refine ⟨?_, hlim⟩
    dsimp only [k_wit] at hlim ⊢
    split_ifs with h1 h1' h2
    · filter_upwards [Filter.eventually_ge_atTop (⌈2 / (1 / 2 - a)⌉₊ + 2)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfl : (⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊ : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
      have hlt := Nat.lt_floor_add_one ((1 / 2 : ℝ) * (n : ℝ))
      have h1n : 1 / (n : ℝ) ≤ 1 / 2 - a := by
        have hge : 2 / (1 / 2 - a) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈2 / (1 / 2 - a)⌉₊ ≤ n by omega))
        rw [div_le_iff₀ hn_pos]; have := (div_le_iff₀ (by linarith only [h1'])).mp hge; linarith only [this]
      refine ⟨by exact_mod_cast (by linarith only [hfl, hn_pos] : (⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ)), ?_, ?_⟩
      · rw [le_div_iff₀ hn_pos]; have hmul := (div_le_iff₀ hn_pos).mp h1n; linarith only [hlt, hmul]
      · rw [div_le_iff₀ hn_pos]; nlinarith only [hfl, h1.2, hn_pos]
    · have hb_gt : 1 / 2 < b := by linarith only [h1.1, h1', hab]
      filter_upwards [Filter.eventually_ge_atTop (⌈2 / (b - 1 / 2)⌉₊ + 2)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcl : (1 / 2 : ℝ) * (n : ℝ) ≤ (⌈(1 / 2 : ℝ) * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ (1 / 2 : ℝ) * (n : ℝ) by positivity)
      have h1n : 1 / (n : ℝ) ≤ b - 1 / 2 := by
        have hge : 2 / (b - 1 / 2) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈2 / (b - 1 / 2)⌉₊ ≤ n by omega))
        rw [div_le_iff₀ hn_pos]; have := (div_le_iff₀ (by linarith only [hb_gt])).mp hge; linarith only [this]
      have hle_b : (⌈(1 / 2 : ℝ) * (n : ℝ)⌉₊ : ℝ) / (n : ℝ) ≤ b := by
        rw [div_le_iff₀ hn_pos]; have hmul := (div_le_iff₀ hn_pos).mp h1n; linarith only [hlt, hmul]
      refine ⟨by exact_mod_cast (show (⌈(1 / 2 : ℝ) * (n : ℝ)⌉₊ : ℝ) ≤ (n : ℝ) by
            have := (div_le_iff₀ hn_pos).mp hle_b; nlinarith only [this, hb1, hn_pos]), ?_, hle_b⟩
      rw [le_div_iff₀ hn_pos]; nlinarith only [hcl, h1.1, hn_pos]
    · filter_upwards [Filter.eventually_ge_atTop (⌈2 / (b - a)⌉₊ + 2)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfl : (⌊b * (n : ℝ)⌋₊ : ℝ) ≤ b * (n : ℝ) := Nat.floor_le (mul_nonneg (le_trans ha0 hab.le) hn_pos.le)
      have hlt := Nat.lt_floor_add_one (b * (n : ℝ))
      have h1n : 1 / (n : ℝ) ≤ b - a := by
        have hge : 2 / (b - a) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈2 / (b - a)⌉₊ ≤ n by omega))
        rw [div_le_iff₀ hn_pos]; have := (div_le_iff₀ (by linarith only [hab])).mp hge; linarith only [this]
      refine ⟨by exact_mod_cast (show (⌊b * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) by nlinarith only [hfl, hb1, hn_pos]), ?_, ?_⟩
      · rw [le_div_iff₀ hn_pos]; have hmul := (div_le_iff₀ hn_pos).mp h1n; linarith only [hlt, hmul]
      · rw [div_le_iff₀ hn_pos]; exact hfl
    · filter_upwards [Filter.eventually_ge_atTop (⌈2 / (b - a)⌉₊ + 2)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcl : a * (n : ℝ) ≤ (⌈a * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ a * (n : ℝ) by positivity)
      have h1n : 1 / (n : ℝ) ≤ b - a := by
        have hge : 2 / (b - a) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈2 / (b - a)⌉₊ ≤ n by omega))
        rw [div_le_iff₀ hn_pos]; have := (div_le_iff₀ (by linarith only [hab])).mp hge; linarith only [this]
      have hle_b : (⌈a * (n : ℝ)⌉₊ : ℝ) / (n : ℝ) ≤ b := by
        rw [div_le_iff₀ hn_pos]; have hmul := (div_le_iff₀ hn_pos).mp h1n; linarith only [hlt, hmul]
      refine ⟨by exact_mod_cast (show (⌈a * (n : ℝ)⌉₊ : ℝ) ≤ (n : ℝ) by
            have := (div_le_iff₀ hn_pos).mp hle_b; nlinarith only [this, hb1, hn_pos]), ?_, hle_b⟩
      rw [le_div_iff₀ hn_pos]; exact hcl
  -- Assemble lower bound (single witness `k_wit (m X)`) and upper bound (sum over all `k ∈ Icc 0 (m X)`):
  have hlo_lim : Filter.Tendsto (fun X : ℕ =>
      (1 / (m X : ℝ)) * Real.log (1 / 2 : ℝ) +
      (1 / (m X : ℝ)) * Real.log ((Nat.choose (m X) (k_wit (m X)) : ℝ) / (2 : ℝ) ^ (m X)))
      Filter.atTop (nhds (-I_ab)) := by
    have hch : Filter.Tendsto (fun X : ℕ =>
        (1 / (m X : ℝ)) * Real.log ((Nat.choose (m X) (k_wit (m X)) : ℝ) / (2 : ℝ) ^ (m X)))
        Filter.atTop (nhds (-I_ab)) := by
      rw [← hrate_eq]
      exact (tendsto_log_choose_div_pow_two hp_int.1.le hp_int.2.le
        (hkwit_props.1.mono fun _ h => h.1) hkwit_props.2).comp hm_inf
    have hzero : Filter.Tendsto (fun X : ℕ => (1 / (m X : ℝ)) * Real.log (1 / 2 : ℝ))
        Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun X : ℕ => 1 / (m X : ℝ)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm_inf
      simpa only [zero_mul] using hinv.mul tendsto_const_nhds
    simpa only [zero_add] using hzero.add hch
  have hhi_lim : Filter.Tendsto (fun X : ℕ =>
      Real.log ((m X + 1 : ℕ) : ℝ) / (m X : ℝ) +
      (1 / (m X : ℝ)) * Real.log 2 - I_ab) Filter.atTop (nhds (-I_ab)) := by
    have h1 : Filter.Tendsto (fun X : ℕ => Real.log ((m X + 1 : ℕ) : ℝ) / (m X : ℝ))
        Filter.atTop (nhds 0) := tendsto_log_add_one_div_ldp.comp hm_inf
    have h2 : Filter.Tendsto (fun X : ℕ => (1 / (m X : ℝ)) * Real.log 2) Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun X : ℕ => 1 / (m X : ℝ)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm_inf
      simpa only [zero_mul] using hinv.mul tendsto_const_nhds
    simpa only [add_zero, zero_sub] using (h1.add h2).sub tendsto_const_nhds
  have hev_rel : ∀ᶠ X : ℕ in Filter.atTop, (2 : ℝ) ^ (m X) / (X : ℝ) ≤ 1 / 2 := by
    have := Metric.tendsto_atTop.mp hrel (1 / 2) (by norm_num)
    obtain ⟨X₀, hX₀⟩ := this
    filter_upwards [Filter.eventually_ge_atTop X₀] with X hX
    have h := hX₀ X hX
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; exact h.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · -- Lower bound: `probIcc X (interval) ≥ probIcc X (compOddCount = k_wit) ≥ (1 / 2) * C(m, k_wit) / 2^m`:
    filter_upwards [hm_inf.eventually hkwit_props.1, hm_inf.eventually_ge_atTop 1,
      Filter.eventually_ge_atTop 1, hev_rel] with X hkw hm1 hX1 hrelX
    have hm_pos : (0 : ℝ) < (m X : ℝ) := Nat.cast_pos.mpr hm1
    have hprob_ge_wit : probIcc X (fun n => compOddCount (m X) n = k_wit (m X)) ≤
        probIcc X (fun n => a ≤ (compOddCount (m X) n : ℝ) / (m X : ℝ) ∧
          (compOddCount (m X) n : ℝ) / (m X : ℝ) ≤ b) := by
      unfold probIcc
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_)) (Nat.cast_nonneg _)
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, by rw [hn.2]; exact hkw.2.1, by rw [hn.2]; exact hkw.2.2⟩
    have hmul_eq := probIcc_compOddCount_mul_equiv (m X) (k_wit (m X)) hX1
    have hch_pos : (0 : ℝ) < (Nat.choose (m X) (k_wit (m X)) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hkw.1)
    have hlb : (1 / 2 : ℝ) * ((Nat.choose (m X) (k_wit (m X)) : ℝ) / (2 : ℝ) ^ (m X)) ≤
        probIcc X (fun n => compOddCount (m X) n = k_wit (m X)) := by
      have h1 := (abs_le.mp hmul_eq).1
      have h2 : (Nat.choose (m X) (k_wit (m X)) : ℝ) / (X : ℝ) ≤
          (1 / 2 : ℝ) * ((Nat.choose (m X) (k_wit (m X)) : ℝ) / (2 : ℝ) ^ (m X)) := by
        have hmul := mul_le_mul_of_nonneg_left hrelX
          (div_nonneg hch_pos.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m X)))
        have hrew : (Nat.choose (m X) (k_wit (m X)) : ℝ) / (2 : ℝ) ^ (m X) * ((2 : ℝ) ^ (m X) / (X : ℝ)) =
            (Nat.choose (m X) (k_wit (m X)) : ℝ) / (X : ℝ) := by field_simp [pow_ne_zero (m X) (by norm_num : (2 : ℝ) ≠ 0)]
        linarith only [hmul, hrew]
      linarith only [h1, h2]
    have hlog := Real.log_le_log (by positivity) (le_trans hlb hprob_ge_wit)
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (m X : ℝ))
    linarith only [hmul]
  · -- Upper bound: sum `probIcc X (compOddCount = k)` over `k ∈ Icc 0 (m X)` with `k / m ∈ [a, b]`:
    filter_upwards [hm_inf.eventually_ge_atTop 1, Filter.eventually_ge_atTop 1, hev_rel,
      hm_inf.eventually hkwit_props.1] with X hm1 hX1 hrelX hkw
    have hm_pos : (0 : ℝ) < (m X : ℝ) := Nat.cast_pos.mpr hm1
    have hprob_pos : 0 < probIcc X (fun n => a ≤ (compOddCount (m X) n : ℝ) / (m X : ℝ) ∧
        (compOddCount (m X) n : ℝ) / (m X : ℝ) ≤ b) := by
      have hprob_ge_wit : probIcc X (fun n => compOddCount (m X) n = k_wit (m X)) ≤
          probIcc X (fun n => a ≤ (compOddCount (m X) n : ℝ) / (m X : ℝ) ∧
            (compOddCount (m X) n : ℝ) / (m X : ℝ) ≤ b) := by
        unfold probIcc
        refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_)) (Nat.cast_nonneg _)
        simp only [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, by rw [hn.2]; exact hkw.2.1, by rw [hn.2]; exact hkw.2.2⟩
      have hmul_eq := probIcc_compOddCount_mul_equiv (m X) (k_wit (m X)) hX1
      have hch_pos : (0 : ℝ) < (Nat.choose (m X) (k_wit (m X)) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkw.1)
      have h2 : (Nat.choose (m X) (k_wit (m X)) : ℝ) / (X : ℝ) ≤
          (1 / 2 : ℝ) * ((Nat.choose (m X) (k_wit (m X)) : ℝ) / (2 : ℝ) ^ (m X)) := by
        have hmul := mul_le_mul_of_nonneg_left hrelX (div_nonneg hch_pos.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m X)))
        have hrew : (Nat.choose (m X) (k_wit (m X)) : ℝ) / (2 : ℝ) ^ (m X) * ((2 : ℝ) ^ (m X) / (X : ℝ)) =
            (Nat.choose (m X) (k_wit (m X)) : ℝ) / (X : ℝ) := by field_simp [pow_ne_zero (m X) (by norm_num : (2 : ℝ) ≠ 0)]
        linarith only [hmul, hrew]
      exact lt_of_lt_of_le (show (0 : ℝ) < (1 / 2 : ℝ) * ((Nat.choose (m X) (k_wit (m X)) : ℝ) / (2 : ℝ) ^ (m X)) by positivity)
        (le_trans (by linarith only [(abs_le.mp hmul_eq).1, h2]) hprob_ge_wit)
    let Kset : Finset ℕ := (Finset.range (m X + 1)).filter (fun k =>
      a ≤ (k : ℝ) / (m X : ℝ) ∧ (k : ℝ) / (m X : ℝ) ≤ b)
    have hsum_le : probIcc X (fun n => a ≤ (compOddCount (m X) n : ℝ) / (m X : ℝ) ∧
          (compOddCount (m X) n : ℝ) / (m X : ℝ) ≤ b) ≤
        ∑ k ∈ Kset, probIcc X (fun n => compOddCount (m X) n = k) := by
      unfold probIcc; rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [← Nat.cast_sum]; refine Nat.cast_le.mpr ?_
      have hsub : (@Finset.filter ℕ (fun n => a ≤ (compOddCount (m X) n : ℝ) / (m X : ℝ) ∧
            (compOddCount (m X) n : ℝ) / (m X : ℝ) ≤ b) (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) ⊆
          Kset.biUnion (fun k => @Finset.filter ℕ (fun n => compOddCount (m X) n = k)
            (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_biUnion, Kset, Finset.mem_range] at hn ⊢
        exact ⟨compOddCount (m X) n, ⟨Nat.lt_succ_of_le (compOddCount_le (m X) n), hn.2⟩, hn.1, rfl⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hterm_ub : ∀ k ∈ Kset,
        probIcc X (fun n => compOddCount (m X) n = k) ≤ 2 * Real.exp (-(m X : ℝ) * I_ab) := by
      intro k hk
      simp only [Kset, Finset.mem_filter, Finset.mem_range] at hk
      have hkm : k ≤ m X := Nat.lt_succ_iff.mp hk.1
      have hmul_eq := (abs_le.mp (probIcc_compOddCount_mul_equiv (m X) k hX1)).2
      have h1 : probIcc X (fun n => compOddCount (m X) n = k) ≤
          2 * ((Nat.choose (m X) k : ℝ) / (2 : ℝ) ^ (m X)) := by
        have hch_nn : 0 ≤ (Nat.choose (m X) k : ℝ) := Nat.cast_nonneg _
        have h2 : (Nat.choose (m X) k : ℝ) / (X : ℝ) ≤
            (1 / 2 : ℝ) * ((Nat.choose (m X) k : ℝ) / (2 : ℝ) ^ (m X)) := by
          have hm := mul_le_mul_of_nonneg_left hrelX (div_nonneg hch_nn (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m X)))
          have hrew : (Nat.choose (m X) k : ℝ) / (2 : ℝ) ^ (m X) * ((2 : ℝ) ^ (m X) / (X : ℝ)) =
              (Nat.choose (m X) k : ℝ) / (X : ℝ) := by field_simp [pow_ne_zero (m X) (by norm_num : (2 : ℝ) ≠ 0)]
          linarith only [hm, hrew]
        linarith only [hmul_eq, h2, show (0 : ℝ) ≤ (Nat.choose (m X) k : ℝ) / (2 : ℝ) ^ (m X) by positivity]
      have h2 : (Nat.choose (m X) k : ℝ) / (2 : ℝ) ^ (m X) ≤ Real.exp (-(m X : ℝ) * I_ab) := by
        have hrate_k : I_ab ≤ binRate ((k : ℝ) / (m X : ℝ)) := hrate_min _ hk.2
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rw [Nat.choose_zero_right, Nat.cast_one]
          have hI_le : I_ab ≤ Real.log 2 := by
            rw [Nat.cast_zero, zero_div, binRate_zero] at hrate_k; exact hrate_k
          calc (1 : ℝ) / (2 : ℝ) ^ (m X) = Real.exp (-((m X : ℝ) * Real.log 2)) := by
                rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
            _ ≤ Real.exp (-(m X : ℝ) * I_ab) := Real.exp_le_exp.mpr (by nlinarith only [hI_le, hm_pos])
        · rcases eq_or_lt_of_le hkm with rfl | hk_lt
          · rw [Nat.choose_self, Nat.cast_one]
            have hI_le : I_ab ≤ Real.log 2 := by
              rw [div_self hm_pos.ne', binRate_one] at hrate_k; exact hrate_k
            calc (1 : ℝ) / (2 : ℝ) ^ (m X) = Real.exp (-((m X : ℝ) * Real.log 2)) := by
                  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
              _ ≤ Real.exp (-(m X : ℝ) * I_ab) := Real.exp_le_exp.mpr (by nlinarith only [hI_le, hm_pos])
          · have hsand := (choose_binEntropy_sandwich hk_pos hk_lt).2
            have hp_pos : 0 < (k : ℝ) / (m X : ℝ) := div_pos (Nat.cast_pos.mpr hk_pos) hm_pos
            have hp_lt1 : (k : ℝ) / (m X : ℝ) < 1 := (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr hk_lt)
            calc (Nat.choose (m X) k : ℝ) / (2 : ℝ) ^ (m X)
                ≤ Real.exp ((m X : ℝ) * binEntropy ((k : ℝ) / (m X : ℝ))) / Real.exp ((m X : ℝ) * Real.log 2) := by
                  conv_rhs => arg 2; rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
                  exact div_le_div_of_nonneg_right hsand (by positivity)
              _ = Real.exp (-(m X : ℝ) * binRate ((k : ℝ) / (m X : ℝ))) := by
                  rw [← Real.exp_sub, binRate_eq_log_two_sub_binEntropy hp_pos hp_lt1]; congr 1; ring
              _ ≤ Real.exp (-(m X : ℝ) * I_ab) := Real.exp_le_exp.mpr (by nlinarith only [hrate_k, hm_pos])
      linarith only [h1, h2]
    have htot_ub : probIcc X (fun n => a ≤ (compOddCount (m X) n : ℝ) / (m X : ℝ) ∧
          (compOddCount (m X) n : ℝ) / (m X : ℝ) ≤ b) ≤
        ((m X + 1 : ℕ) : ℝ) * 2 * Real.exp (-(m X : ℝ) * I_ab) := by
      have hKcard : (Kset.card : ℝ) ≤ ((m X + 1 : ℕ) : ℝ) := by
        exact_mod_cast le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
      calc _ ≤ ∑ _k ∈ Kset, (2 * Real.exp (-(m X : ℝ) * I_ab)) := le_trans hsum_le (Finset.sum_le_sum hterm_ub)
        _ = (Kset.card : ℝ) * (2 * Real.exp (-(m X : ℝ) * I_ab)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((m X + 1 : ℕ) : ℝ) * (2 * Real.exp (-(m X : ℝ) * I_ab)) :=
            mul_le_mul_of_nonneg_right hKcard (by positivity)
        _ = ((m X + 1 : ℕ) : ℝ) * 2 * Real.exp (-(m X : ℝ) * I_ab) := by ring
    have hlog := Real.log_le_log hprob_pos htot_ub
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) (by norm_num), Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (m X : ℝ))
    have hrew : (1 / (m X : ℝ)) * (Real.log ((m X + 1 : ℕ) : ℝ) + Real.log 2 + -(m X : ℝ) * I_ab) =
        Real.log ((m X + 1 : ℕ) : ℝ) / (m X : ℝ) + (1 / (m X : ℝ)) * Real.log 2 - I_ab := by
      field_simp [hm_pos.ne']; ring
    linarith only [hmul, hrew]

/-- Sharp deterministic upper bound on the Terras affine constant:
`compConst m n ≤ 2 ^ (m - compOddCount m n) * 3 ^ compOddCount m n` for ALL `m, n : ℕ`. -/
private theorem compConst_le_two_pow_sub_mul_three_pow : ∀ (m n : ℕ),
    compConst m n ≤ 2 ^ (m - compOddCount m n) * 3 ^ compOddCount m n
  | 0, _ => by simp [compConst, compOddCount]
  | m + 1, n => by
    simp only [compConst, compOddCount]
    have hle := compOddCount_le m (compStep n)
    have ih := compConst_le_two_pow_sub_mul_three_pow m (compStep n)
    split_ifs with hev
    · simp only [zero_add]
      have hsub : m + 1 - compOddCount m (compStep n) = (m - compOddCount m (compStep n)) + 1 := by omega
      rw [hsub, pow_succ', mul_assoc]
      exact Nat.mul_le_mul_left 2 ih
    · rw [add_comm 1 (compOddCount m (compStep n))]
      have hsub : m + 1 - (compOddCount m (compStep n) + 1) = m - compOddCount m (compStep n) := by omega
      rw [hsub, pow_succ']
      have h1 : 1 ≤ 2 ^ (m - compOddCount m (compStep n)) := Nat.one_le_two_pow
      calc 3 ^ compOddCount m (compStep n) + 2 * compConst m (compStep n)
          ≤ 2 ^ (m - compOddCount m (compStep n)) * 3 ^ compOddCount m (compStep n) +
            2 * (2 ^ (m - compOddCount m (compStep n)) * 3 ^ compOddCount m (compStep n)) :=
            Nat.add_le_add (Nat.le_mul_of_pos_left _ h1) (Nat.mul_le_mul_left 2 ih)
        _ = 2 ^ (m - compOddCount m (compStep n)) * (3 * 3 ^ compOddCount m (compStep n)) := by ring

/-- Exact 2-line upper bound `binRate p ≤ p * Real.log 2` for every `p ∈ [1 / 2, 1]`. -/
private theorem binRate_le_mul_log_two {p : ℝ} (hp_half : 1 / 2 ≤ p) (hp1 : p ≤ 1) :
    binRate p ≤ p * Real.log 2 := by
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · rw [binRate_one, one_mul]
  · have hp0 : 0 < p := by linarith only [hp_half]
    rw [binRate_eq_log_two_sub_binEntropy hp0 hp_lt1]
    unfold binEntropy
    have h1 : p * Real.log p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0.le (Real.log_nonpos hp0.le hp1)
    have h1p_pos : 0 < 1 - p := by linarith only [hp_lt1]
    have hlog1p : Real.log (1 - p) ≤ -Real.log 2 := by
      have hle : 1 - p ≤ (2 : ℝ)⁻¹ := by linarith only [hp_half]
      have h := Real.log_le_log h1p_pos hle
      rwa [Real.log_inv] at h
    have h2 : (1 - p) * Real.log (1 - p) ≤ (1 - p) * (-Real.log 2) :=
      mul_le_mul_of_nonneg_left hlog1p h1p_pos.le
    linarith only [h1, h2]

/-- **Theorem 1.2 (`compressed_growth_ldp_upper`) — Exact Upper-Growth Large Deviations Principle
for Compressed Collatz (`R ∈ (√3 / 2, 3 / 2)`, `0 < c < 1`)**:
`(1 / m X) * log (probIcc X (n * R^(m X) ≤ compIter (m X) n)) → -binRate (log (2 * R) / log 3)`! -/
theorem compressed_growth_ldp_upper {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {R : ℝ} (hR_lo : Real.sqrt 3 / 2 < R) (hR_hi : R < 3 / 2) :
    let m : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ) / Real.log 2⌋₊
    Filter.Tendsto (fun X : ℕ =>
      (1 / (m X : ℝ)) * Real.log (probIcc X (fun n => (n : ℝ) * R ^ (m X) ≤ (compIter (m X) n : ℝ))))
      Filter.atTop (nhds (-binRate (Real.log (2 * R) / Real.log 3))) := by
  intro m
  set p_R : ℝ := Real.log (2 * R) / Real.log 3
  have hR_pos : 0 < R := lt_trans (by positivity) hR_lo
  have hpR_gt : 1 / 2 < p_R := by
    dsimp only [p_R]; rw [lt_div_iff₀ log_three_pos_ldp]
    have h1 : Real.sqrt 3 < 2 * R := by linarith only [hR_lo]
    have h2 := Real.log_lt_log (Real.sqrt_pos.mpr (by norm_num)) h1
    rw [Real.log_sqrt (by norm_num)] at h2; linarith only [h2]
  have hpR_lt : p_R < 1 := by
    dsimp only [p_R]; rw [div_lt_one log_three_pos_ldp]
    exact Real.log_lt_log (by positivity) (by linarith only [hR_hi])
  have h3pR : (3 : ℝ) ^ p_R = 2 * R := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    dsimp only [p_R]; rw [mul_div_cancel₀ _ log_three_pos_ldp.ne', Real.exp_log (by positivity)]
  have hm_inf : Filter.Tendsto m Filter.atTop Filter.atTop := tendsto_floor_c_log2 hc0
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `δ > 0` small enough so `p_R - δ ∈ (1/2, p_R)` and `binRate p_R - binRate (p_R - δ) < ε / 2`:
  have hcont_pR : ContinuousAt binRate p_R :=
    (hasDerivAt_binRate (by linarith only [hpR_gt]) hpR_lt).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_pR (ε / 2) (by positivity)
  set δ : ℝ := min (δ₀ / 2) ((p_R - 1 / 2) / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith only [hpR_gt])
  have hp_sub_gt : 1 / 2 < p_R - δ := by
    have : δ ≤ (p_R - 1 / 2) / 2 := min_le_right _ _; linarith only [this, hpR_gt]
  have hp_sub_lt : p_R - δ < 1 := by linarith only [hpR_lt, hδ_pos]
  have hrate_close : |binRate (p_R - δ) - binRate p_R| < ε / 2 := by
    apply hδ₀; rw [Real.dist_eq, show p_R - δ - p_R = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith only [hδ₀_pos])
  -- Lower bound directly from `compressed_oddCount_ldp_interval` on `[p_R, 1]`:
  have hlo_ldp := compressed_oddCount_ldp_interval hc0 hc1 (le_trans (by norm_num) hpR_gt.le) hpR_lt le_rfl
  have hlo_simp : (if p_R ≤ 1 / 2 ∧ 1 / 2 ≤ (1 : ℝ) then (0 : ℝ) else if (1 : ℝ) < 1 / 2 then binRate 1 else binRate p_R) =
      binRate p_R := by
    simp only [show ¬ (p_R ≤ 1 / 2 ∧ 1 / 2 ≤ (1 : ℝ)) from fun h => not_le.mpr hpR_gt h.1,
      show ¬ ((1 : ℝ) < 1 / 2) by norm_num, ↓reduceIte]
  rw [hlo_simp] at hlo_ldp
  -- Upper bound from `compressed_oddCount_ldp_interval` on `[p_R - δ, 1]`:
  have hhi_ldp := compressed_oddCount_ldp_interval hc0 hc1 (le_trans (by norm_num) hp_sub_gt.le) hp_sub_lt le_rfl
  have hhi_simp : (if p_R - δ ≤ 1 / 2 ∧ 1 / 2 ≤ (1 : ℝ) then (0 : ℝ) else if (1 : ℝ) < 1 / 2 then binRate 1 else binRate (p_R - δ)) =
      binRate (p_R - δ) := by
    simp only [show ¬ (p_R - δ ≤ 1 / 2 ∧ 1 / 2 ≤ (1 : ℝ)) from fun h => not_le.mpr hp_sub_gt h.1,
      show ¬ ((1 : ℝ) < 1 / 2) by norm_num, ↓reduceIte]
  rw [hhi_simp] at hhi_ldp
  obtain ⟨X_lo, hXlo⟩ := Metric.tendsto_atTop.mp hlo_ldp ε hε
  obtain ⟨X_hi, hXhi⟩ := Metric.tendsto_atTop.mp hhi_ldp (ε / 4) (by positivity)
  -- Threshold so `3^(-δ * m) ≤ 1/2`, `log 2 / m < ε / 4`, and `2 * 2^(-(1/c - 1 + p_R) * m) ≤ exp(-m * (binRate(p_R - δ) + ε/4))`:
  have hgap_pos : 0 < (1 / c - 1) * Real.log 2 := by
    have h1c : 1 < 1 / c := by rw [one_lt_div hc0]; exact hc1
    exact mul_pos (by linarith only [h1c]) log_two_pos_ldp
  have hrate_gap : binRate (p_R - δ) < (1 / c - 1 + p_R) * Real.log 2 := by
    have h1 : binRate (p_R - δ) ≤ binRate p_R :=
      binRate_strictMonoOn.monotoneOn ⟨hp_sub_gt.le, hp_sub_lt.le⟩ ⟨hpR_gt.le, hpR_lt.le⟩ (by linarith only [hδ_pos])
    have h2 : binRate p_R ≤ p_R * Real.log 2 := binRate_le_mul_log_two hpR_gt.le hpR_lt.le
    linarith only [h1, h2, hgap_pos]
  set m_req : ℕ := max 4 (max (⌈Real.log 2 / (δ * Real.log 3)⌉₊ + 1)
    (max (⌈4 * Real.log 2 / ε⌉₊ + 1)
      (⌈Real.log 4 / ((1 / c - 1 + p_R) * Real.log 2 - binRate (p_R - δ))⌉₊ + 1)))
  obtain ⟨X_m, hXm⟩ := Filter.eventually_atTop.mp (hm_inf.eventually_ge_atTop m_req)
  refine ⟨max (max X_lo X_hi) (max X_m 2), fun X hX => ?_⟩
  have hm_ge : m_req ≤ m X := hXm X (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
  have hm_pos : (0 : ℝ) < (m X : ℝ) := Nat.cast_pos.mpr (by dsimp only [m_req] at hm_ge; omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set E_grow : ℕ → Prop := fun n => (n : ℝ) * R ^ (m X) ≤ (compIter (m X) n : ℝ)
  set E_pR : ℕ → Prop := fun n => p_R ≤ (compOddCount (m X) n : ℝ) / (m X : ℝ) ∧ (compOddCount (m X) n : ℝ) / (m X : ℝ) ≤ 1
  set E_sub : ℕ → Prop := fun n => p_R - δ ≤ (compOddCount (m X) n : ℝ) / (m X : ℝ) ∧ (compOddCount (m X) n : ℝ) / (m X : ℝ) ≤ 1
  -- Deterministic lower inclusion `E_pR ⊆ E_grow`:
  have hlo_inc : probIcc X E_pR ≤ probIcc X E_grow := by
    unfold probIcc
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_)) (Nat.cast_nonneg _)
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have haff : (2 : ℝ) ^ (m X) * (compIter (m X) n : ℝ) =
        (3 : ℝ) ^ compOddCount (m X) n * (n : ℝ) + (compConst (m X) n : ℝ) := by
      exact_mod_cast comp_affine (m X) n
    have hk_ge : p_R * (m X : ℝ) ≤ (compOddCount (m X) n : ℝ) := (le_div_iff₀ hm_pos).mp hn.2.1
    have h3_ge : (2 * R) ^ (m X) ≤ (3 : ℝ) ^ compOddCount (m X) n := by
      calc (2 * R) ^ (m X) = ((3 : ℝ) ^ p_R) ^ (m X) := by rw [h3pR]
        _ = (3 : ℝ) ^ (p_R * (m X : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ ≤ (3 : ℝ) ^ ((compOddCount (m X) n : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_ge
        _ = (3 : ℝ) ^ compOddCount (m X) n := Real.rpow_natCast 3 _
    have hmul : (2 : ℝ) ^ (m X) * ((n : ℝ) * R ^ (m X)) ≤ (2 : ℝ) ^ (m X) * (compIter (m X) n : ℝ) := by
      have h1 : (2 * R) ^ (m X) * (n : ℝ) ≤ (3 : ℝ) ^ compOddCount (m X) n * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h3_ge (Nat.cast_nonneg n)
      rw [mul_pow] at h1
      linarith only [haff, h1, Nat.cast_nonneg (α := ℝ) (compConst (m X) n)]
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hEpR_pos : 0 < probIcc X E_pR := by
    by_contra h0; push Not at h0
    have hnn : 0 ≤ probIcc X E_pR := by unfold probIcc; positivity
    have heq : probIcc X E_pR = 0 := le_antisymm h0 hnn
    have h := hXlo X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
    rw [heq, Real.log_zero, mul_zero, Real.dist_eq, zero_sub, abs_neg] at h
    -- Wait: `probIcc X E_pR` can be bounded below directly via `hXlo` if `binRate p_R ≠ 0`, AND `binRate p_R > 0`!
    -- Even better: `hEpR_pos` holds for `X` large because `E_pR` contains `n = 2^(m X) - 1` (`compOddCount = m X`, ratio `1 ∈ [p_R, 1]`)?
    -- Check `2^(m X) ≤ X^c < X`, so `2^(m X) - 1 ∈ Icc 1 X`!
    exfalso
    have h2m_lt_X : 2 ^ (m X) ≤ X := by
      have hfl : (m X : ℝ) ≤ c * Real.log (X : ℝ) / Real.log 2 := Nat.floor_le (by positivity)
      have hmul : (m X : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) := by
        have := (le_div_iff₀ log_two_pos_ldp).mp hfl
        have hL_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
        nlinarith only [this, hc1, hL_nn]
      have hR : (2 : ℝ) ^ (m X) ≤ (X : ℝ) := by
        calc (2 : ℝ) ^ (m X) = Real.exp ((m X : ℝ) * Real.log 2) := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          _ ≤ Real.exp (Real.log (X : ℝ)) := Real.exp_le_exp.mpr hmul
          _ = (X : ℝ) := Real.exp_log hX_pos
      exact_mod_cast hR
    have hmem : 2 ^ (m X) - 1 ∈ (@Finset.filter ℕ E_pR (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have h2m_ge2 : 2 ≤ 2 ^ (m X) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (m X) := Nat.pow_le_pow_right (by decide) (by dsimp only [m_req] at hm_ge; omega)
      have hodd_all : compOddCount (m X) (2 ^ (m X) - 1) = m X := by
        have hall : ∀ k : ℕ, compOddCount k (2 ^ k - 1) = k := by
          intro k; induction k with
          | zero => rfl
          | succ k ih =>
            have hge2 : 2 ≤ 2 ^ (k + 1) := by calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            have hmod : (2 ^ (k + 1) - 1) % 2 = 1 := by
              have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
              omega
            have hstep : compStep (2 ^ (k + 1) - 1) = 3 * 2 ^ k - 1 := by
              unfold compStep; simp only [hmod, show ¬ (1 = 0) by decide, ↓reduceIte]
              have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
              omega
            have hmod_eq : (3 * 2 ^ k - 1) % 2 ^ k = 2 ^ k - 1 := by
              have h1 : 3 * 2 ^ k - 1 = (2 ^ k - 1) + 2 ^ k * 2 := by
                have := Nat.one_le_two_pow (n := k); omega
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.one_le_two_pow (n := k); omega)]
            simp only [compOddCount, hmod, show ¬ (1 = 0) by decide, ↓reduceIte, hstep]
            rw [← compOddCount_mod k (3 * 2 ^ k - 1), hmod_eq, ih]; omega
        exact hall (m X)
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      dsimp only [E_pR]; rw [hodd_all, div_self hm_pos.ne']; exact ⟨hpR_lt.le, le_rfl⟩
    have hcard_pos : 0 < (@Finset.filter ℕ E_pR (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card :=
      Finset.card_pos.mpr ⟨_, hmem⟩
    unfold probIcc at heq
    have hpos : 0 < ((@Finset.filter ℕ E_pR (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) / (X : ℝ) :=
      div_pos (Nat.cast_pos.mpr hcard_pos) hX_pos
    linarith only [heq, hpos]
  -- Lower bound on `(1 / m) * log (probIcc X E_grow)`:
  have hlb_log : -binRate p_R - ε < (1 / (m X : ℝ)) * Real.log (probIcc X E_grow) := by
    have h1 := hXlo X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
    rw [Real.dist_eq] at h1
    have h2 : (1 / (m X : ℝ)) * Real.log (probIcc X E_pR) ≤ (1 / (m X : ℝ)) * Real.log (probIcc X E_grow) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hEpR_pos hlo_inc) (by positivity)
    linarith only [(abs_lt.mp h1).1, h2]
  -- Deterministic upper split: `E_grow n → E_sub n ∨ n ≤ ⌊2 * 2^((1 - p_R) * m X)⌋₊`!
  set N_cut : ℕ := ⌊2 * (2 : ℝ) ^ ((1 - p_R) * (m X : ℝ))⌋₊
  have hup_split : probIcc X E_grow ≤ probIcc X E_sub + ((N_cut : ℝ) / (X : ℝ)) := by
    unfold probIcc; rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Nat.cast_add]; refine Nat.cast_le.mpr ?_
    have hsub : (@Finset.filter ℕ E_grow (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) ⊆
        (@Finset.filter ℕ E_sub (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) ∪ Finset.Icc 1 N_cut := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc] at hn ⊢
      by_cases hEs : E_sub n
      · exact Or.inl ⟨hn.1, hEs⟩
      · right; refine ⟨hn.1.1, ?_⟩
        -- Since `¬ E_sub n`, `k := compOddCount (m X) n < (p_R - δ) * m X`!
        set k := compOddCount (m X) n
        have hk_le_m : k ≤ m X := compOddCount_le (m X) n
        have hk_lt : (k : ℝ) < (p_R - δ) * (m X : ℝ) := by
          by_contra hge; push Not at hge
          apply hEs; dsimp only [E_sub]
          exact ⟨(le_div_iff₀ hm_pos).mpr hge, (div_le_one hm_pos).mpr (Nat.cast_le.mpr hk_le_m)⟩
        have haff : (2 : ℝ) ^ (m X) * (compIter (m X) n : ℝ) = (3 : ℝ) ^ k * (n : ℝ) + (compConst (m X) n : ℝ) := by
          exact_mod_cast comp_affine (m X) n
        have hc_ub : (compConst (m X) n : ℝ) ≤ (2 : ℝ) ^ (m X - k) * (3 : ℝ) ^ k := by
          exact_mod_cast compConst_le_two_pow_sub_mul_three_pow (m X) n
        have h3k_ub : (3 : ℝ) ^ k ≤ (2 * R) ^ (m X) * (3 : ℝ) ^ (-(δ * (m X : ℝ))) := by
          calc (3 : ℝ) ^ k = (3 : ℝ) ^ ((k : ℝ)) := (Real.rpow_natCast 3 k).symm
            _ ≤ (3 : ℝ) ^ ((p_R - δ) * (m X : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_lt.le
            _ = (3 : ℝ) ^ (p_R * (m X : ℝ)) * (3 : ℝ) ^ (-(δ * (m X : ℝ))) := by
                rw [← Real.rpow_add (by norm_num)]; congr 1; ring
            _ = (2 * R) ^ (m X) * (3 : ℝ) ^ (-(δ * (m X : ℝ))) := by
                rw [Real.rpow_mul (by norm_num), h3pR, Real.rpow_natCast]
        have h3_half : (3 : ℝ) ^ (-(δ * (m X : ℝ))) ≤ 1 / 2 := by
          have hm_δ : Real.log 2 / (δ * Real.log 3) ≤ (m X : ℝ) := by
            have h1 : ⌈Real.log 2 / (δ * Real.log 3)⌉₊ ≤ m X := by
              have : ⌈Real.log 2 / (δ * Real.log 3)⌉₊ + 1 ≤ m_req := le_trans (le_max_left _ _) (le_max_right _ _)
              omega
            exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
          have hmul : Real.log 2 ≤ δ * (m X : ℝ) * Real.log 3 := by
            have := (div_le_iff₀ (mul_pos hδ_pos log_three_pos_ldp)).mp hm_δ; linarith only [this]
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
              show Real.log 3 * -(δ * (m X : ℝ)) = -(δ * (m X : ℝ) * Real.log 3) by ring, Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by
            calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
              _ ≤ Real.exp (δ * (m X : ℝ) * Real.log 3) := Real.exp_le_exp.mpr hmul)
        have hterm1 : (3 : ℝ) ^ k / (2 : ℝ) ^ (m X) ≤ (1 / 2 : ℝ) * R ^ (m X) := by
          rw [div_le_iff₀ (by positivity)]
          have h1 := mul_le_mul_of_nonneg_left h3_half (by positivity : (0 : ℝ) ≤ (2 * R) ^ (m X))
          rw [mul_pow] at h3k_ub h1
          have hrew : (2 : ℝ) ^ (m X) * R ^ (m X) * (1 / 2) = (1 / 2 : ℝ) * R ^ (m X) * (2 : ℝ) ^ (m X) := by ring
          linarith only [h3k_ub, h1, hrew]
        have hterm2 : (compConst (m X) n : ℝ) / (2 : ℝ) ^ (m X) ≤ (3 / 2 : ℝ) ^ k := by
          rw [div_le_iff₀ (by positivity)]
          have hpow : (2 : ℝ) ^ (m X - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ (m X) := by
            rw [← pow_add, Nat.sub_add_cancel hk_le_m]
          calc (compConst (m X) n : ℝ) ≤ (2 : ℝ) ^ (m X - k) * (3 : ℝ) ^ k := hc_ub
            _ = (3 / 2 : ℝ) ^ k * ((2 : ℝ) ^ (m X - k) * (2 : ℝ) ^ k) := by rw [div_pow]; field_simp [pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0)]
            _ = (3 / 2 : ℝ) ^ k * (2 : ℝ) ^ (m X) := by rw [hpow]
        have h32_le : (3 / 2 : ℝ) ^ k ≤ (2 : ℝ) ^ ((1 - p_R) * (m X : ℝ)) * R ^ (m X) := by
          calc (3 / 2 : ℝ) ^ k = (3 / 2 : ℝ) ^ ((k : ℝ)) := (Real.rpow_natCast _ _).symm
            _ ≤ (3 / 2 : ℝ) ^ (p_R * (m X : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hk_lt, hδ_pos, hm_pos])
            _ = ((3 : ℝ) ^ (p_R * (m X : ℝ))) / ((2 : ℝ) ^ (p_R * (m X : ℝ))) := Real.div_rpow (by norm_num) (by norm_num) _
            _ = (2 * R) ^ (m X) / (2 : ℝ) ^ (p_R * (m X : ℝ)) := by rw [Real.rpow_mul (by norm_num), h3pR, Real.rpow_natCast]
            _ = (2 : ℝ) ^ ((1 - p_R) * (m X : ℝ)) * R ^ (m X) := by
                rw [mul_pow, ← Real.rpow_natCast (2 : ℝ) (m X), mul_div_right_comm, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
                congr 2; ring
        have hcomp_eq : (compIter (m X) n : ℝ) = (3 : ℝ) ^ k / (2 : ℝ) ^ (m X) * (n : ℝ) + (compConst (m X) n : ℝ) / (2 : ℝ) ^ (m X) := by
          rw [eq_comm, div_mul_eq_mul_div, ← add_div, div_eq_iff (by positivity)]; linarith only [haff]
        have hhalf_n : (1 / 2 : ℝ) * (n : ℝ) * R ^ (m X) ≤ (2 : ℝ) ^ ((1 - p_R) * (m X : ℝ)) * R ^ (m X) := by
          have hm1 := mul_le_mul_of_nonneg_right hterm1 (Nat.cast_nonneg n)
          have hgr : (n : ℝ) * R ^ (m X) ≤ (compIter (m X) n : ℝ) := hn.2
          linarith only [hgr, hcomp_eq, hm1, hterm2, h32_le]
        have hn_le : (n : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 - p_R) * (m X : ℝ)) := by
          have hdiv := le_of_mul_le_mul_right hhalf_n (pow_pos hR_pos (m X))
          linarith only [hdiv]
        exact (Nat.le_floor_iff (by positivity)).mpr hn_le
    calc _ ≤ (@Finset.filter ℕ E_sub (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card + (Finset.Icc 1 N_cut).card :=
          le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      _ = _ + N_cut := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  -- Compare `N_cut / X` with `exp(-m X * binRate (p_R - δ))`:
  have hX_lb : (2 : ℝ) ^ ((m X : ℝ) / c) ≤ (X : ℝ) := by
    have hfl : (m X : ℝ) ≤ c * Real.log (X : ℝ) / Real.log 2 := Nat.floor_le (by positivity)
    have hmul : (m X : ℝ) / c * Real.log 2 ≤ Real.log (X : ℝ) := by
      have h1 : (m X : ℝ) * Real.log 2 ≤ c * Real.log (X : ℝ) := (le_div_iff₀ log_two_pos_ldp).mp hfl
      rw [div_mul_eq_mul_div, div_le_iff₀ hc0]; linarith only [h1]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc Real.exp (Real.log 2 * ((m X : ℝ) / c)) ≤ Real.exp (Real.log (X : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hmul])
      _ = (X : ℝ) := Real.exp_log hX_pos
  have hNcut_ub : (N_cut : ℝ) / (X : ℝ) ≤ (1 / 2 : ℝ) * Real.exp (-(m X : ℝ) * binRate (p_R - δ)) := by
    have hfl : (N_cut : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 - p_R) * (m X : ℝ)) := Nat.floor_le (by positivity)
    have hdiv : (N_cut : ℝ) / (X : ℝ) ≤ 2 * Real.exp (-(m X : ℝ) * ((1 / c - 1 + p_R) * Real.log 2)) := by
      calc (N_cut : ℝ) / (X : ℝ) ≤ (2 * (2 : ℝ) ^ ((1 - p_R) * (m X : ℝ))) / (2 : ℝ) ^ ((m X : ℝ) / c) :=
            div_le_div₀ (by positivity) hfl (by positivity) hX_lb
        _ = 2 * ((2 : ℝ) ^ ((1 - p_R) * (m X : ℝ) - (m X : ℝ) / c)) := by
            rw [mul_div_assoc, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        _ = 2 * Real.exp (-(m X : ℝ) * ((1 / c - 1 + p_R) * Real.log 2)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 2; ring
    have hgap_m : Real.log 4 ≤ (m X : ℝ) * ((1 / c - 1 + p_R) * Real.log 2 - binRate (p_R - δ)) := by
      have hm_g : Real.log 4 / ((1 / c - 1 + p_R) * Real.log 2 - binRate (p_R - δ)) ≤ (m X : ℝ) := by
        have h1 : ⌈Real.log 4 / ((1 / c - 1 + p_R) * Real.log 2 - binRate (p_R - δ))⌉₊ ≤ m X := by
          have : ⌈Real.log 4 / ((1 / c - 1 + p_R) * Real.log 2 - binRate (p_R - δ))⌉₊ + 1 ≤ m_req :=
            le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          omega
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
      exact (div_le_iff₀ (by linarith only [hrate_gap])).mp hm_g
    have hexp_le : 2 * Real.exp (-(m X : ℝ) * ((1 / c - 1 + p_R) * Real.log 2)) ≤
        (1 / 2 : ℝ) * Real.exp (-(m X : ℝ) * binRate (p_R - δ)) := by
      have h1 : Real.exp (Real.log 4) * Real.exp (-(m X : ℝ) * ((1 / c - 1 + p_R) * Real.log 2)) ≤
          Real.exp (-(m X : ℝ) * binRate (p_R - δ)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hgap_m])
      rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h1; linarith only [h1]
    exact le_trans hdiv hexp_le
  -- Combine `hXhi` (bound on `probIcc X E_sub`) with `hNcut_ub`:
  have hEsub_ub : probIcc X E_sub ≤ Real.exp (-(m X : ℝ) * (binRate (p_R - δ) - ε / 4)) := by
    have hdist := hXhi X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
    rw [Real.dist_eq, abs_lt] at hdist
    have h1 := hdist.2
    have hEsub_pos : 0 < probIcc X E_sub := by
      have hinc : probIcc X E_pR ≤ probIcc X E_sub := by
        unfold probIcc
        refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_)) (Nat.cast_nonneg _)
        simp only [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, by linarith only [hn.2.1, hδ_pos], hn.2.2⟩
      exact lt_of_lt_of_le hEpR_pos hinc
    have hlog_ub : Real.log (probIcc X E_sub) ≤ -(m X : ℝ) * (binRate (p_R - δ) - ε / 4) := by
      have h1' : (1 / (m X : ℝ)) * Real.log (probIcc X E_sub) ≤ -(binRate (p_R - δ) - ε / 4) := by
        dsimp only [m, E_sub] at h1 ⊢; linarith only [h1]
      have hmul := mul_le_mul_of_nonneg_left h1' hm_pos.le
      rw [one_div, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul
      linarith only [hmul]
    calc probIcc X E_sub = Real.exp (Real.log (probIcc X E_sub)) := (Real.exp_log hEsub_pos).symm
      _ ≤ Real.exp (-(m X : ℝ) * (binRate (p_R - δ) - ε / 4)) := Real.exp_le_exp.mpr hlog_ub
  have htot_ub : probIcc X E_grow ≤ 2 * Real.exp (-(m X : ℝ) * (binRate (p_R - δ) - ε / 4)) := by
    have he1 : Real.exp (-(m X : ℝ) * binRate (p_R - δ)) ≤ Real.exp (-(m X : ℝ) * (binRate (p_R - δ) - ε / 4)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hm_pos, hε])
    have he_pos : 0 < Real.exp (-(m X : ℝ) * (binRate (p_R - δ) - ε / 4)) := Real.exp_pos _
    linarith only [hup_split, hEsub_ub, hNcut_ub, he1, he_pos]
  have hub_log : (1 / (m X : ℝ)) * Real.log (probIcc X E_grow) < -binRate p_R + ε := by
    have hlog := Real.log_le_log (lt_of_lt_of_le hEpR_pos hlo_inc) htot_ub
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (m X : ℝ))
    have hrew : (1 / (m X : ℝ)) * (Real.log 2 + -(m X : ℝ) * (binRate (p_R - δ) - ε / 4)) =
        Real.log 2 / (m X : ℝ) - binRate (p_R - δ) + ε / 4 := by field_simp [hm_pos.ne']; ring
    have hlog2_lt : Real.log 2 / (m X : ℝ) < ε / 4 := by
      have hm_e : 4 * Real.log 2 / ε < (m X : ℝ) := by
        have h1 : ⌈4 * Real.log 2 / ε⌉₊ + 1 ≤ m X := by
          have : ⌈4 * Real.log 2 / ε⌉₊ + 1 ≤ m_req := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
          omega
        have h2 : 4 * Real.log 2 / ε ≤ (⌈4 * Real.log 2 / ε⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : (⌈4 * Real.log 2 / ε⌉₊ : ℝ) + 1 ≤ (m X : ℝ) := by exact_mod_cast h1
        linarith only [h2, h3]
      rw [div_lt_iff₀ hm_pos]; have := (div_lt_iff₀ hε).mp hm_e; linarith only [this]
    linarith only [hmul, hrew, hlog2_lt, (abs_lt.mp hrate_close).1]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hlb_log], by linarith only [hub_log]⟩

/-- **Theorem 1.3 (`compressed_growth_ldp_lower`) — Exact Lower-Growth Large Deviations Principle
for Compressed Collatz (`R ∈ (1 / 2, √3 / 2)`, `0 < c < 1`)**:
`(1 / m X) * log (probIcc X (compIter (m X) n ≤ n * R^(m X))) → -binRate (log (2 * R) / log 3)`! -/
theorem compressed_growth_ldp_lower {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    {R : ℝ} (hR_lo : 1 / 2 < R) (hR_hi : R < Real.sqrt 3 / 2) :
    let m : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ) / Real.log 2⌋₊
    Filter.Tendsto (fun X : ℕ =>
      (1 / (m X : ℝ)) * Real.log (probIcc X (fun n => (compIter (m X) n : ℝ) ≤ (n : ℝ) * R ^ (m X))))
      Filter.atTop (nhds (-binRate (Real.log (2 * R) / Real.log 3))) := by
  intro m
  set p_R : ℝ := Real.log (2 * R) / Real.log 3
  have hR_pos : 0 < R := by linarith only [hR_lo]
  have hpR_pos : 0 < p_R := div_pos (Real.log_pos (by linarith only [hR_lo])) log_three_pos_ldp
  have hpR_lt : p_R < 1 / 2 := by
    dsimp only [p_R]; rw [div_lt_iff₀ log_three_pos_ldp]
    have h1 : 2 * R < Real.sqrt 3 := by linarith only [hR_hi]
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_sqrt (by norm_num)] at h2; linarith only [h2]
  have h3pR : (3 : ℝ) ^ p_R = 2 * R := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
    dsimp only [p_R]; rw [mul_div_cancel₀ _ log_three_pos_ldp.ne', Real.exp_log (by positivity)]
  have hm_inf : Filter.Tendsto m Filter.atTop Filter.atTop := tendsto_floor_c_log2 hc0
  have hrel : Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ (m X) / (X : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_pow_two_floor_div hc0 hc1
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `δ > 0` small enough so `p_R - δ ∈ (0, p_R)` and `binRate (p_R - δ) - binRate p_R < ε / 2`:
  have hcont_pR : ContinuousAt binRate p_R :=
    (hasDerivAt_binRate hpR_pos (lt_trans hpR_lt (by norm_num))).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_pR (ε / 2) (by positivity)
  set δ : ℝ := min (δ₀ / 2) (p_R / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hp_sub_pos : 0 < p_R - δ := by
    have : δ ≤ p_R / 2 := min_le_right _ _; linarith only [this, hpR_pos]
  have hp_sub_lt : p_R - δ < 1 / 2 := by linarith only [hpR_lt, hδ_pos]
  have hrate_close : |binRate (p_R - δ) - binRate p_R| < ε / 2 := by
    apply hδ₀; rw [Real.dist_eq, show p_R - δ - p_R = -δ by ring, abs_neg, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith only [hδ₀_pos])
  -- Upper bound directly from `compressed_oddCount_ldp_interval` on `[0, p_R]`:
  have hhi_ldp := compressed_oddCount_ldp_interval hc0 hc1 le_rfl hpR_pos (le_trans hpR_lt.le (by norm_num))
  have hhi_simp : (if (0 : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ p_R then (0 : ℝ) else if p_R < 1 / 2 then binRate p_R else binRate 0) =
      binRate p_R := by
    simp only [show ¬ ((0 : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ p_R) from fun h => not_le.mpr hpR_lt h.2, hpR_lt, ↓reduceIte]
  rw [hhi_simp] at hhi_ldp
  -- Lower bound from a SINGLE witness `k_w := ⌊(p_R - δ) * m X⌋₊` restricted to `n ∈ (X / 2, X]`!
  -- Because on `n > X / 2`, `compConst / 2^m ≤ (3/2)^k ≤ 2^{m - k} * R^m`, so `compConst / (2^m * n * R^m) ≤ 2 * 2^m / X → 0`!
  -- And `probIcc X (n > X / 2 ∧ compOddCount = k_w) = (card on (X/2, X]) / X = probIcc X (k_w) - (X/2)/X * probIcc (X/2) (k_w) ≥ (1/4) C(m, k_w) / 2^m`!
  have hkw_lim : Filter.Tendsto (fun n : ℕ => (⌊(p_R - δ) * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) Filter.atTop (nhds (p_R - δ)) := by
    have hlo : Filter.Tendsto (fun n : ℕ => (p_R - δ) - 1 / (n : ℝ)) Filter.atTop (nhds (p_R - δ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hlt := Nat.lt_floor_add_one ((p_R - δ) * (n : ℝ))
      rw [sub_div' hn_pos.ne', div_le_div_iff_of_pos_right hn_pos]; linarith only [hlt]
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ hn_pos]; exact Nat.floor_le (by positivity)
  have hkw_le : ∀ᶠ n : ℕ in Filter.atTop, ⌊(p_R - δ) * (n : ℝ)⌋₊ ≤ n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hfl : (⌊(p_R - δ) * (n : ℝ)⌋₊ : ℝ) ≤ (p_R - δ) * (n : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast (show (⌊(p_R - δ) * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) by nlinarith only [hfl, hp_sub_lt, Nat.cast_nonneg (α := ℝ) n])
  have hch_lim := (tendsto_log_choose_div_pow_two hp_sub_pos.le (le_trans hp_sub_lt.le (by norm_num)) hkw_le hkw_lim).comp hm_inf
  obtain ⟨X_hi, hXhi⟩ := Metric.tendsto_atTop.mp hhi_ldp ε hε
  obtain ⟨X_ch, hXch⟩ := Metric.tendsto_atTop.mp hch_lim (ε / 4) (by positivity)
  obtain ⟨X_rel, hXrel⟩ := Metric.tendsto_atTop.mp hrel (1 / 16) (by norm_num)
  set m_req : ℕ := max 4 (max (⌈Real.log 2 / (δ * Real.log 3)⌉₊ + 1) (⌈4 * Real.log 4 / ε⌉₊ + 1))
  obtain ⟨X_m, hXm⟩ := Filter.eventually_atTop.mp (hm_inf.eventually_ge_atTop m_req)
  refine ⟨max (max X_hi X_ch) (max (max X_rel X_m) 8), fun X hX => ?_⟩
  have hX8 : 8 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : m_req ≤ m X := hXm X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)))
  have hm_pos : (0 : ℝ) < (m X : ℝ) := Nat.cast_pos.mpr (by dsimp only [m_req] at hm_ge; omega)
  have hrelX : (2 : ℝ) ^ (m X) / (X : ℝ) < 1 / 16 := by
    have h := hXrel X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  set E_drop : ℕ → Prop := fun n => (compIter (m X) n : ℝ) ≤ (n : ℝ) * R ^ (m X)
  set E_pR : ℕ → Prop := fun n => 0 ≤ (compOddCount (m X) n : ℝ) / (m X : ℝ) ∧ (compOddCount (m X) n : ℝ) / (m X : ℝ) ≤ p_R
  set kw : ℕ := ⌊(p_R - δ) * (m X : ℝ)⌋₊
  have hkw_le_m : kw ≤ m X := by
    have hfl : (kw : ℝ) ≤ (p_R - δ) * (m X : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast (show (kw : ℝ) ≤ (m X : ℝ) by nlinarith only [hfl, hp_sub_lt, hm_pos])
  -- Upper inclusion `E_drop ⊆ E_pR`:
  have hhi_inc : probIcc X E_drop ≤ probIcc X E_pR := by
    unfold probIcc
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_)) (Nat.cast_nonneg _)
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨hn.1, div_nonneg (Nat.cast_nonneg _) hm_pos.le, ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1.1
    have haff : (2 : ℝ) ^ (m X) * (compIter (m X) n : ℝ) =
        (3 : ℝ) ^ compOddCount (m X) n * (n : ℝ) + (compConst (m X) n : ℝ) := by
      exact_mod_cast comp_affine (m X) n
    have h3_le : (3 : ℝ) ^ compOddCount (m X) n ≤ (2 * R) ^ (m X) := by
      have h1 : (3 : ℝ) ^ compOddCount (m X) n * (n : ℝ) ≤ (2 * R) ^ (m X) * (n : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_left hn.2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m X))
        rw [mul_pow]; linarith only [haff, h2, Nat.cast_nonneg (α := ℝ) (compConst (m X) n)]
      exact le_of_mul_le_mul_right h1 hn_pos
    have hlog := Real.log_le_log (by positivity) h3_le
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [div_le_iff₀ hm_pos]; dsimp only [p_R]
    have hdiv := (le_div_iff₀ log_three_pos_ldp).mpr (by linarith only [hlog] :
      (compOddCount (m X) n : ℝ) * Real.log 3 ≤ (m X : ℝ) * Real.log (2 * R))
    linarith only [hdiv, show (m X : ℝ) * Real.log (2 * R) / Real.log 3 = Real.log (2 * R) / Real.log 3 * (m X : ℝ) by ring]
  -- Lower bound: EVERY `n ∈ (X / 2, X]` with `compOddCount (m X) n = kw` satisfies `E_drop n`!
  have hlb_prob : (1 / 4 : ℝ) * ((Nat.choose (m X) kw : ℝ) / (2 : ℝ) ^ (m X)) ≤ probIcc X E_drop := by
    have hsub_drop : ((@Finset.filter ℕ (fun n => compOddCount (m X) n = kw)
          (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) \
          (@Finset.filter ℕ (fun n => compOddCount (m X) n = kw)
          (fun a => Classical.propDecidable _) (Finset.Icc 1 (X / 2)))) ⊆
        (@Finset.filter ℕ E_drop (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) := by
      intro n hn
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, not_and] at hn ⊢
      have hn_gt : X / 2 < n := by
        by_contra hle; push Not at hle; exact hn.2 ⟨hn.1.1.1, hle⟩ hn.1.2
      have hn_ge_half : (X : ℝ) / 2 ≤ (n : ℝ) := by
        have hnat : X ≤ 2 * n := by omega
        have hR : (X : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hnat
        linarith only [hR]
      refine ⟨hn.1.1, ?_⟩
      have haff : (2 : ℝ) ^ (m X) * (compIter (m X) n : ℝ) =
          (3 : ℝ) ^ kw * (n : ℝ) + (compConst (m X) n : ℝ) := by
        have := comp_affine (m X) n; rw [hn.1.2] at this; exact_mod_cast this
      have hc_ub : (compConst (m X) n : ℝ) ≤ (2 : ℝ) ^ (m X - kw) * (3 : ℝ) ^ kw := by
        have := compConst_le_two_pow_sub_mul_three_pow (m X) n; rw [hn.1.2] at this; exact_mod_cast this
      have hkw_le_R : (kw : ℝ) ≤ (p_R - δ) * (m X : ℝ) := Nat.floor_le (by positivity)
      have h3k_ub : (3 : ℝ) ^ kw ≤ (2 * R) ^ (m X) * (3 : ℝ) ^ (-(δ * (m X : ℝ))) := by
        calc (3 : ℝ) ^ kw = (3 : ℝ) ^ ((kw : ℝ)) := (Real.rpow_natCast 3 kw).symm
          _ ≤ (3 : ℝ) ^ ((p_R - δ) * (m X : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hkw_le_R
          _ = (3 : ℝ) ^ (p_R * (m X : ℝ)) * (3 : ℝ) ^ (-(δ * (m X : ℝ))) := by
              rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ = (2 * R) ^ (m X) * (3 : ℝ) ^ (-(δ * (m X : ℝ))) := by
              rw [Real.rpow_mul (by norm_num), h3pR, Real.rpow_natCast]
      have h3_half : (3 : ℝ) ^ (-(δ * (m X : ℝ))) ≤ 1 / 2 := by
        have hm_δ : Real.log 2 / (δ * Real.log 3) ≤ (m X : ℝ) := by
          have h1 : ⌈Real.log 2 / (δ * Real.log 3)⌉₊ ≤ m X := by
            have : ⌈Real.log 2 / (δ * Real.log 3)⌉₊ + 1 ≤ m_req := le_trans (le_max_left _ _) (le_max_right _ _)
            omega
          exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
        have hmul : Real.log 2 ≤ δ * (m X : ℝ) * Real.log 3 := by
          have := (div_le_iff₀ (mul_pos hδ_pos log_three_pos_ldp)).mp hm_δ; linarith only [this]
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
            show Real.log 3 * -(δ * (m X : ℝ)) = -(δ * (m X : ℝ) * Real.log 3) by ring, Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) (by
          calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
            _ ≤ Real.exp (δ * (m X : ℝ) * Real.log 3) := Real.exp_le_exp.mpr hmul)
      have hterm1 : (3 : ℝ) ^ kw ≤ (1 / 2 : ℝ) * (2 * R) ^ (m X) := by
        have h1 := mul_le_mul_of_nonneg_left h3_half (by positivity : (0 : ℝ) ≤ (2 * R) ^ (m X))
        linarith only [h3k_ub, h1]
      have h2m_le_n : (2 : ℝ) ^ (m X - kw) ≤ (n : ℝ) := by
        have h1 : (2 : ℝ) ^ (m X - kw) ≤ (2 : ℝ) ^ (m X) :=
          pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
        have h2 : (2 : ℝ) ^ (m X) ≤ (X : ℝ) / 16 := by linarith only [(div_lt_iff₀ hX_pos).mp hrelX]
        linarith only [h1, h2, hn_ge_half, hX_pos]
      have hterm2 : (compConst (m X) n : ℝ) ≤ (1 / 2 : ℝ) * (2 * R) ^ (m X) * (n : ℝ) := by
        calc (compConst (m X) n : ℝ) ≤ (2 : ℝ) ^ (m X - kw) * (3 : ℝ) ^ kw := hc_ub
          _ ≤ (n : ℝ) * ((1 / 2 : ℝ) * (2 * R) ^ (m X)) := mul_le_mul h2m_le_n hterm1 (by positivity) (Nat.cast_nonneg n)
          _ = (1 / 2 : ℝ) * (2 * R) ^ (m X) * (n : ℝ) := by ring
      have hmul : (2 : ℝ) ^ (m X) * (compIter (m X) n : ℝ) ≤ (2 : ℝ) ^ (m X) * ((n : ℝ) * R ^ (m X)) := by
        have h1 := mul_le_mul_of_nonneg_right hterm1 (Nat.cast_nonneg n)
        rw [mul_pow] at h1 hterm2
        linarith only [haff, h1, hterm2]
      exact le_of_mul_le_mul_left hmul (by positivity)
    -- Bound the sdiff cardinality using `probIcc_compOddCount_mul_equiv` at `X` and `X / 2`:
    have hcard_sdiff :
        ((@Finset.filter ℕ (fun n => compOddCount (m X) n = kw)
            (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) -
        ((@Finset.filter ℕ (fun n => compOddCount (m X) n = kw)
            (fun a => Classical.propDecidable _) (Finset.Icc 1 (X / 2))).card : ℝ) ≤
        ((@Finset.filter ℕ E_drop (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) := by
      have h1 : ((@Finset.filter ℕ (fun n => compOddCount (m X) n = kw)
            (fun a => Classical.propDecidable _) (Finset.Icc 1 X)) \
            (@Finset.filter ℕ (fun n => compOddCount (m X) n = kw)
            (fun a => Classical.propDecidable _) (Finset.Icc 1 (X / 2)))).card ≤
          (@Finset.filter ℕ E_drop (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card :=
        Finset.card_le_card hsub_drop
      have h2 := Finset.le_card_sdiff
        (@Finset.filter ℕ (fun n => compOddCount (m X) n = kw) (fun a => Classical.propDecidable _) (Finset.Icc 1 (X / 2)))
        (@Finset.filter ℕ (fun n => compOddCount (m X) n = kw) (fun a => Classical.propDecidable _) (Finset.Icc 1 X))
      have hnat : ((@Finset.filter ℕ (fun n => compOddCount (m X) n = kw)
            (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card) ≤
          (@Finset.filter ℕ E_drop (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card +
          (@Finset.filter ℕ (fun n => compOddCount (m X) n = kw)
            (fun a => Classical.propDecidable _) (Finset.Icc 1 (X / 2))).card := by omega
      have hR : ((@Finset.filter ℕ (fun n => compOddCount (m X) n = kw)
            (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) ≤
          ((@Finset.filter ℕ E_drop (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) +
          ((@Finset.filter ℕ (fun n => compOddCount (m X) n = kw)
            (fun a => Classical.propDecidable _) (Finset.Icc 1 (X / 2))).card : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hmul_X := (abs_le.mp (probIcc_compOddCount_mul_equiv (m X) kw (by omega : 1 ≤ X))).1
    have hmul_h := (abs_le.mp (probIcc_compOddCount_mul_equiv (m X) kw (by omega : 1 ≤ X / 2))).2
    have hXh_pos : (0 : ℝ) < ((X / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hXh_le : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
      have : 2 * (X / 2) ≤ X := Nat.mul_div_le X 2
      have hR : 2 * ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hcard_X : ((Nat.choose (m X) kw : ℝ) / (2 : ℝ) ^ (m X)) * (X : ℝ) - (Nat.choose (m X) kw : ℝ) ≤
        ((@Finset.filter ℕ (fun n => compOddCount (m X) n = kw)
            (fun a => Classical.propDecidable _) (Finset.Icc 1 X)).card : ℝ) := by
      unfold probIcc at hmul_X
      have := mul_le_mul_of_nonneg_right hmul_X hX_pos.le
      rw [neg_mul, sub_mul, div_mul_cancel₀ _ hX_pos.ne', div_mul_cancel₀ _ hX_pos.ne'] at this
      linarith only [this]
    have hcard_h : ((@Finset.filter ℕ (fun n => compOddCount (m X) n = kw)
            (fun a => Classical.propDecidable _) (Finset.Icc 1 (X / 2))).card : ℝ) ≤
        ((Nat.choose (m X) kw : ℝ) / (2 : ℝ) ^ (m X)) * ((X : ℝ) / 2) + (Nat.choose (m X) kw : ℝ) := by
      unfold probIcc at hmul_h
      have h1 := mul_le_mul_of_nonneg_right hmul_h hXh_pos.le
      rw [sub_mul, div_mul_cancel₀ _ hXh_pos.ne', div_mul_cancel₀ _ hXh_pos.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left hXh_le (by positivity : (0 : ℝ) ≤ (Nat.choose (m X) kw : ℝ) / (2 : ℝ) ^ (m X))
      linarith only [h1, h2]
    have hch_err : 2 * (Nat.choose (m X) kw : ℝ) ≤
        (1 / 4 : ℝ) * ((Nat.choose (m X) kw : ℝ) / (2 : ℝ) ^ (m X)) * (X : ℝ) := by
      have h2m_le : 2 * (2 : ℝ) ^ (m X) ≤ (1 / 4 : ℝ) * (X : ℝ) := by
        have := (div_lt_iff₀ hX_pos).mp hrelX; linarith only [this]
      have hmul := mul_le_mul_of_nonneg_left h2m_le (by positivity : (0 : ℝ) ≤ (Nat.choose (m X) kw : ℝ) / (2 : ℝ) ^ (m X))
      have hrew : (Nat.choose (m X) kw : ℝ) / (2 : ℝ) ^ (m X) * (2 * (2 : ℝ) ^ (m X)) = 2 * (Nat.choose (m X) kw : ℝ) := by
        field_simp [pow_ne_zero (m X) (by norm_num : (2 : ℝ) ≠ 0)]
      linarith only [hmul, hrew]
    unfold probIcc
    rw [le_div_iff₀ hX_pos]
    linarith only [hcard_sdiff, hcard_X, hcard_h, hch_err]
  have hEdrop_pos : 0 < probIcc X E_drop := by
    have hch_pos : (0 : ℝ) < (Nat.choose (m X) kw : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkw_le_m)
    exact lt_of_lt_of_le (by positivity) hlb_prob
  -- Upper bound on `(1 / m) * log (probIcc X E_drop)`:
  have hub_log : (1 / (m X : ℝ)) * Real.log (probIcc X E_drop) < -binRate p_R + ε := by
    have h1 := hXhi X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
    rw [Real.dist_eq] at h1
    have h2 : (1 / (m X : ℝ)) * Real.log (probIcc X E_drop) ≤ (1 / (m X : ℝ)) * Real.log (probIcc X E_pR) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hEdrop_pos hhi_inc) (by positivity)
    linarith only [(abs_lt.mp h1).2, h2]
  -- Lower bound on `(1 / m) * log (probIcc X E_drop)`:
  have hlb_log : -binRate p_R - ε < (1 / (m X : ℝ)) * Real.log (probIcc X E_drop) := by
    have hch_pos : (0 : ℝ) < (Nat.choose (m X) kw : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkw_le_m)
    have hlog := Real.log_le_log (by positivity) hlb_prob
    rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (m X : ℝ))
    have hdist_ch := hXch X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
    rw [Real.dist_eq, abs_lt] at hdist_ch
    have hch_bd : -(ε / 4) < (1 / (m X : ℝ)) * Real.log ((Nat.choose (m X) kw : ℝ) / (2 : ℝ) ^ (m X)) - (-binRate (p_R - δ)) := by
      dsimp only [Function.comp_def, kw] at hdist_ch ⊢; exact hdist_ch.1
    have hlog4_lt : Real.log 4 / (m X : ℝ) < ε / 4 := by
      have hm_e : 4 * Real.log 4 / ε < (m X : ℝ) := by
        have h1 : ⌈4 * Real.log 4 / ε⌉₊ + 1 ≤ m X := by
          have : ⌈4 * Real.log 4 / ε⌉₊ + 1 ≤ m_req := le_trans (le_max_right _ _) (le_max_right _ _)
          omega
        have h2 : 4 * Real.log 4 / ε ≤ (⌈4 * Real.log 4 / ε⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : (⌈4 * Real.log 4 / ε⌉₊ : ℝ) + 1 ≤ (m X : ℝ) := by exact_mod_cast h1
        linarith only [h2, h3]
      rw [div_lt_iff₀ hm_pos]; have := (div_lt_iff₀ hε).mp hm_e; linarith only [this]
    have hrew : (1 / (m X : ℝ)) * (-Real.log 4 + Real.log ((Nat.choose (m X) kw : ℝ) / (2 : ℝ) ^ (m X))) =
        -(Real.log 4 / (m X : ℝ)) + (1 / (m X : ℝ)) * Real.log ((Nat.choose (m X) kw : ℝ) / (2 : ℝ) ^ (m X)) := by ring
    linarith only [hmul, hrew, hch_bd, hlog4_lt, (abs_lt.mp hrate_close).2]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hlb_log], by linarith only [hub_log]⟩

end CompressedLDP


/-!
## 2. Exact Multiplicative `2`-Adic Large Deviations Principle for Syracuse & Lagarias–Weiss Peak-Growth Excursions
-/

section SyracuseLDP

open scoped Classical

private theorem log_two_pos_syr : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private theorem log_three_pos_syr : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)

/-- Exact Cramér/Legendre rate function for the Syracuse valuation average `S_m / m` (`G ~ Geom(1/2)`,
mean `2`) on `[1, ∞)`:
`syrRate a = a * log 2 + (a - 1) * log (a - 1) - a * log a = a * binRate (1 / a)` for `a > 1`,
and `syrRate a = log 2` for `a ≤ 1`. -/
noncomputable def syrRate (a : ℝ) : ℝ :=
  if a ≤ 1 then Real.log 2
  else a * Real.log 2 + (a - 1) * Real.log (a - 1) - a * Real.log a

theorem syrRate_one : syrRate 1 = Real.log 2 := by
  unfold syrRate; simp

theorem syrRate_two : syrRate 2 = 0 := by
  unfold syrRate
  have h1 : ¬ ((2 : ℝ) ≤ 1) := by norm_num
  simp only [h1, ↓reduceIte, show (2 : ℝ) - 1 = 1 by norm_num, Real.log_one, mul_zero, add_zero, sub_self]

/-- Exact duality between the Syracuse geometric rate function and the binary rate function:
for every `a ≥ 1`, `syrRate a = a * binRate (1 / a)`. -/
theorem syrRate_eq_mul_binRate {a : ℝ} (ha : 1 ≤ a) : syrRate a = a * binRate (1 / a) := by
  rcases eq_or_lt_of_le ha with rfl | ha1
  · rw [syrRate_one, div_one, binRate_one, one_mul]
  · have ha0 : 0 < a := lt_trans zero_lt_one ha1
    have h1a0 : 0 < 1 / a := div_pos one_pos ha0
    have h1a1 : 1 / a < 1 := (div_lt_one ha0).mpr ha1
    have ham1 : 0 < a - 1 := by linarith only [ha1]
    unfold syrRate
    simp only [not_le.mpr ha1, ↓reduceIte]
    unfold binRate
    simp only [not_le.mpr h1a0, not_le.mpr h1a1, ↓reduceIte]
    have hsub : 1 - 1 / a = (a - 1) / a := by field_simp [ha0.ne']
    rw [hsub, one_div, Real.log_inv, Real.log_div ham1.ne' ha0.ne']
    field_simp [ha0.ne']
    ring

/-- Derivative of `syrRate` on `(1, ∞)`: `syrRate'(a) = log (2 * (a - 1) / a)`. -/
private theorem hasDerivAt_syrRate {a : ℝ} (ha1 : 1 < a) :
    HasDerivAt syrRate (Real.log (2 * (a - 1) / a)) a := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha1
  have ham1 : 0 < a - 1 := by linarith only [ha1]
  have heq : syrRate =ᶠ[nhds a] (fun t => t * Real.log 2 + (t - 1) * Real.log (t - 1) - t * Real.log t) := by
    filter_upwards [Ioi_mem_nhds ha1] with t ht
    unfold syrRate
    simp only [not_le.mpr ht, ↓reduceIte]
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log 2) (1 * Real.log 2) a :=
    (hasDerivAt_id a).mul_const (Real.log 2)
  have h2a : HasDerivAt (fun t : ℝ => t - 1) 1 a := (hasDerivAt_id a).sub_const (1 : ℝ)
  have h2b : HasDerivAt (fun t : ℝ => Real.log (t - 1)) ((a - 1)⁻¹ * 1) a := by
    have h := h2a.log ham1.ne'
    simpa only [div_eq_inv_mul] using h
  have h2 : HasDerivAt (fun t : ℝ => (t - 1) * Real.log (t - 1))
      (1 * Real.log (a - 1) + (a - 1) * ((a - 1)⁻¹ * 1)) a := h2a.mul h2b
  have h3 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log a + a * a⁻¹) a :=
    (hasDerivAt_id a).mul (Real.hasDerivAt_log ha0.ne')
  have htot := (h1.add h2).sub h3
  refine (htot.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [Real.log_div (mul_pos (by norm_num) ham1).ne' ha0.ne', Real.log_mul (by norm_num) ham1.ne',
      mul_one, mul_inv_cancel₀ ham1.ne', mul_inv_cancel₀ ha0.ne']
  ring

theorem continuousOn_syrRate : ContinuousOn syrRate (Set.Ici 1) := by
  have hinv : ContinuousOn (fun a : ℝ => 1 / a) (Set.Ici 1) :=
    continuousOn_const.div continuousOn_id (fun a ha => (lt_of_lt_of_le zero_lt_one ha).ne')
  have hmaps : Set.MapsTo (fun a : ℝ => 1 / a) (Set.Ici 1) (Set.Icc 0 1) := fun a ha =>
    ⟨div_nonneg zero_le_one (le_trans zero_le_one ha),
      (div_le_one (lt_of_lt_of_le zero_lt_one ha)).mpr ha⟩
  have hcomp : ContinuousOn (fun a : ℝ => a * binRate (1 / a)) (Set.Ici 1) :=
    continuousOn_id.mul (continuousOn_binRate.comp hinv hmaps)
  exact hcomp.congr (fun a ha => syrRate_eq_mul_binRate ha)

theorem syrRate_strictAntiOn : StrictAntiOn syrRate (Set.Icc 1 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 1 2)
    (continuousOn_syrRate.mono (fun _ hx => hx.1)) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_syrRate hx.1).deriv]
  apply Real.log_neg
  · exact div_pos (mul_pos (by norm_num) (by linarith only [hx.1])) (by linarith only [hx.1])
  · rw [div_lt_one (by linarith only [hx.1])]; linarith only [hx.2]

theorem syrRate_strictMonoOn : StrictMonoOn syrRate (Set.Ici 2) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 2)
    (continuousOn_syrRate.mono (fun _ hx => le_trans (by norm_num) hx)) ?_
  intro x hx
  rw [interior_Ici, Set.mem_Ioi] at hx
  rw [(hasDerivAt_syrRate (lt_trans (by norm_num) hx)).deriv]
  apply Real.log_pos
  rw [one_lt_div (by linarith only [hx])]; linarith only [hx]

theorem syrRate_nonneg {a : ℝ} (ha : 1 ≤ a) : 0 ≤ syrRate a := by
  rw [syrRate_eq_mul_binRate ha]
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  exact mul_nonneg ha0.le (binRate_nonneg (div_nonneg zero_le_one ha0.le) ((div_le_one ha0).mpr ha))

theorem syrRate_eq_zero_iff {a : ℝ} (ha : 1 ≤ a) : syrRate a = 0 ↔ a = 2 := by
  constructor
  · intro h0
    rcases lt_trichotomy a 2 with hlt | rfl | hgt
    · have hpos := syrRate_strictAntiOn ⟨ha, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt
      rw [syrRate_two] at hpos; linarith only [h0, hpos]
    · rfl
    · have hpos := syrRate_strictMonoOn (le_refl 2) hgt.le hgt
      rw [syrRate_two] at hpos; linarith only [h0, hpos]
  · rintro rfl; exact syrRate_two

theorem syrRate_lt_log_two {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2) : syrRate a < Real.log 2 := by
  rw [← syrRate_one]
  exact syrRate_strictAntiOn ⟨le_rfl, by norm_num⟩ ⟨ha1.le, ha2⟩ ha1

/-- Exact zero-error exponential upper bound on the negative-binomial probability mass `syrSumProb m s`:
for EVERY `1 ≤ m ≤ s`, `syrSumProb m s ≤ exp(-m * syrRate (s / m))`. -/
private theorem syrSumProb_le_exp_neg_syrRate {m s : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) :
    syrSumProb m s ≤ Real.exp (-(m : ℝ) * syrRate ((s : ℝ) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold syrSumProb
  simp only [show m ≠ 0 by omega, show ¬ s < m by omega, ↓reduceIte]
  rcases eq_or_lt_of_le hms with rfl | hlt
  · rw [Nat.choose_self, Nat.cast_one, one_mul, div_self hm_pos.ne', syrRate_one, one_div, inv_pow,
        show -(m : ℝ) * Real.log 2 = -((m : ℝ) * Real.log 2) by ring,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  · have hch_le : Nat.choose (s - 1) (m - 1) ≤ Nat.choose s m := by
      have h1 : s = (s - 1) + 1 := by omega
      have h2 : m = (m - 1) + 1 := by omega
      conv_rhs => rw [h1, h2, Nat.choose_succ_succ]
      omega
    have hchR : (Nat.choose (s - 1) (m - 1) : ℝ) ≤ (Nat.choose s m : ℝ) := Nat.cast_le.mpr hch_le
    have hsand := (choose_binEntropy_sandwich hm hlt).2
    have hms_pos : 0 < (m : ℝ) / (s : ℝ) := div_pos hm_pos hs_pos
    have hms_lt1 : (m : ℝ) / (s : ℝ) < 1 := (div_lt_one hs_pos).mpr (Nat.cast_lt.mpr hlt)
    have hge1 : 1 ≤ (s : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr (Nat.cast_le.mpr hms)
    calc (Nat.choose (s - 1) (m - 1) : ℝ) * (1 / 2 : ℝ) ^ s
        ≤ (Nat.choose s m : ℝ) * (1 / 2 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right hchR (by positivity)
      _ ≤ Real.exp ((s : ℝ) * binEntropy ((m : ℝ) / (s : ℝ))) * Real.exp (-((s : ℝ) * Real.log 2)) := by
          have hpow : (1 / 2 : ℝ) ^ s = Real.exp (-((s : ℝ) * Real.log 2)) := by
            rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
          rw [hpow]
          exact mul_le_mul_of_nonneg_right hsand (Real.exp_pos _).le
      _ = Real.exp (-(s : ℝ) * binRate ((m : ℝ) / (s : ℝ))) := by
          rw [← Real.exp_add, binRate_eq_log_two_sub_binEntropy hms_pos hms_lt1]; congr 1; ring
      _ = Real.exp (-(m : ℝ) * syrRate ((s : ℝ) / (m : ℝ))) := by
          rw [syrRate_eq_mul_binRate hge1, one_div_div]
          congr 1; field_simp [hm_pos.ne']

/-- Exact residue-class count on `Finset.range M`:
for any `q ≥ 1` and `r < q`, `|((range M).filter (k % q = r)).card - M / q| ≤ 1`. -/
private theorem card_range_mod_eq_bounds (M q r : ℕ) (hq : 1 ≤ q) (hr : r < q) :
    |(((Finset.range M).filter (fun k => k % q = r)).card : ℝ) - (M : ℝ) / (q : ℝ)| ≤ 1 := by
  have hq_pos : 0 < q := by omega
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  -- Count `Finset.range M` via the explicit bijection `j ↦ j * q + r`:
  let m_cnt : ℕ := if r < M % q then M / q + 1 else M / q
  have hcard_eq : ((Finset.range M).filter (fun k => k % q = r)).card = m_cnt := by
    rw [← Finset.card_range m_cnt]
    refine Finset.card_bij (fun k _ => k / q) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_range]
      have hdiv := Nat.div_add_mod k q
      have hdivM := Nat.div_add_mod M q
      have hmod_lt := Nat.mod_lt M hq_pos
      dsimp only [m_cnt]; split_ifs with hrm
      · by_contra hge; push Not at hge
        have hmul : q * (M / q + 1) ≤ q * (k / q) := Nat.mul_le_mul_left q hge
        nlinarith only [hk.1, hk.2, hdiv, hdivM, hmul, hmod_lt]
      · by_contra hge; push Not at hge
        have hmul : q * (M / q) ≤ q * (k / q) := Nat.mul_le_mul_left q hge
        nlinarith only [hk.1, hk.2, hdiv, hdivM, hmul, hrm]
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter] at hk₁ hk₂
      have h1 := Nat.div_add_mod k₁ q
      have h2 := Nat.div_add_mod k₂ q
      rw [heq, hk₁.2, ← hk₂.2] at h1; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨j * q + r, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have hdivM := Nat.div_add_mod M q
        have hlt : j * q + r < M := by
          dsimp only [m_cnt] at hj; split_ifs at hj with hrm
          · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt' | rfl
            · have hmul : j * q + q ≤ q * (M / q) := by
                rw [show j * q + q = q * (j + 1) by ring]; exact Nat.mul_le_mul_left q hlt'
              omega
            · rw [mul_comm]; omega
          · have hmul : j * q + q ≤ q * (M / q) := by
              rw [show j * q + q = q * (j + 1) by ring]; exact Nat.mul_le_mul_left q hj
            omega
        refine ⟨hlt, ?_⟩
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      · rw [mul_comm j q, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt hr, add_zero]
  have hdiv_le : ((M / q : ℕ) : ℝ) ≤ (M : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hqR_pos]
    exact_mod_cast Nat.div_mul_le_self M q
  have hdiv_lt : (M : ℝ) / (q : ℝ) < ((M / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hqR_pos]
    have hnat : M < (M / q + 1) * q := by
      have h1 := Nat.div_add_mod M q
      have h2 := Nat.mod_lt M hq_pos
      nlinarith only [h1, h2]
    have hR : (M : ℝ) < ((M / q : ℕ) : ℝ) * (q : ℝ) + (q : ℝ) := by
      have : (M : ℝ) < (((M / q + 1) * q : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
      push_cast at this; linarith only [this]
    linarith only [hR]
  rw [hcard_eq]
  dsimp only [m_cnt]; split_ifs
  · push_cast; rw [abs_le]; constructor <;> linarith only [hdiv_le, hdiv_lt]
  · rw [abs_le]; constructor <;> linarith only [hdiv_le, hdiv_lt]

/-- **Exact Multiplicative `2`-Adic Syracuse Cylinder Equidistribution (`probOddIcc_syrValSum_mul_equiv`)**:
For EVERY `1 ≤ m ≤ s` and EVERY `1 ≤ X`,
`|probOddIcc X (fun N => (syracuseVals m N).sum = s) - syrSumProb m s| ≤ C(s - 1, m - 1) / (oddIcc X).card`!
Because `syrSumProb m s = C(s - 1, m - 1) / 2^s`, the **relative** error is uniformly `≤ 2^s / (oddIcc X).card`
across ALL `1 ≤ m ≤ s`, even on exponentially rare valuation-sum fibers! -/
theorem probOddIcc_syrValSum_mul_equiv {m s X : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hX : 1 ≤ X) :
    |probOddIcc X (fun N => (syracuseVals m N).sum = s) - syrSumProb m s| ≤
      (Nat.choose (s - 1) (m - 1) : ℝ) / ((oddIcc X).card : ℝ) := by
  let M : ℕ := (X + 1) / 2
  have hcard_odd : (oddIcc X).card = M := oddIcc_card_eq X
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (show 0 < M by dsimp only [M]; omega)
  let T_set : Finset (Fin m → Fin s) :=
    Finset.univ.filter (fun u => (∑ i : Fin m, ((u i).val + 1)) = s)
  have hT_card : T_set.card = Nat.choose (s - 1) (m - 1) := by
    have h := card_pos_tuples_sum_eq s m s le_rfl
    simp only [show m ≠ 0 by omega, show ¬ s < m by omega, ↓reduceIte] at h
    exact h
  let toList : (Fin m → Fin s) → List ℕ := fun u => List.ofFn (fun i => (u i).val + 1)
  have htoList_len : ∀ u, (toList u).length = m := fun u => by simp [toList]
  have htoList_sum : ∀ u, (toList u).sum = ∑ i : Fin m, ((u i).val + 1) := fun u => by
    simp [toList, List.sum_ofFn]
  have htoList_pos : ∀ u, ∀ a ∈ toList u, 1 ≤ a := by
    intro u a ha; simp only [toList, List.mem_ofFn] at ha
    rcases ha with ⟨i, rfl⟩; omega
  have htoList_inj : Function.Injective toList := by
    intro u₁ u₂ heq
    funext i
    have hget : (toList u₁)[i.val]'(by rw [htoList_len]; exact i.isLt) =
        (toList u₂)[i.val]'(by rw [htoList_len]; exact i.isLt) := by simp [heq]
    simp only [toList, List.getElem_ofFn, Fin.eta] at hget
    exact Fin.ext (by omega)
  -- Partition `(oddIcc X).filter (sum = s)` over `u ∈ T_set`:
  let F : (Fin m → Fin s) → Finset ℕ :=
    fun u => (oddIcc X).filter (fun N => syracuseVals m N = toList u)
  have hpart : ((oddIcc X).filter (fun N => (syracuseVals m N).sum = s)) = T_set.biUnion F := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_biUnion, F, T_set, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hN, hsum⟩
      have hodd : Odd N := (Finset.mem_filter.mp hN).2
      have hlen : (syracuseVals m N).length = m := syracuseVals_length m N
      have hpos : ∀ a ∈ syracuseVals m N, 1 ≤ a := syracuseVals_pos_of_odd hodd
      have hle_s : ∀ i : Fin m, (syracuseVals m N)[i.val]'(by omega) - 1 < s := by
        intro i
        have hmem : (syracuseVals m N)[i.val]'(by omega) ∈ syracuseVals m N := List.getElem_mem _
        have hge1 : 1 ≤ (syracuseVals m N)[i.val]'(by omega) := hpos _ hmem
        have hle : (syracuseVals m N)[i.val]'(by omega) ≤ (syracuseVals m N).sum :=
          List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
        omega
      let u : Fin m → Fin s := fun i => ⟨(syracuseVals m N)[i.val]'(by omega) - 1, hle_s i⟩
      have hu_eq : syracuseVals m N = toList u := by
        refine List.ext_getElem (by rw [hlen, htoList_len]) (fun idx h1 h2 => ?_)
        simp only [toList, List.getElem_ofFn, u]
        have hge1 : 1 ≤ (syracuseVals m N)[idx]'h1 := hpos _ (List.getElem_mem _)
        omega
      refine ⟨u, ?_, hN, hu_eq⟩
      rw [← htoList_sum, ← hu_eq, hsum]
    · rintro ⟨u, hu_sum, hN, heq⟩
      exact ⟨hN, by rw [heq, htoList_sum, hu_sum]⟩
  have hdisj : Set.PairwiseDisjoint (T_set : Set (Fin m → Fin s)) F := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro N h1 h2
    simp only [F, Finset.mem_filter] at h1 h2
    exact hne (htoList_inj (h1.2.symm.trans h2.2))
  -- For EVERY `u ∈ T_set`, `|(F u).card - M / 2^s| ≤ 1` via `k ↦ 2 * k + 1` bijection!
  have hF_bound : ∀ u ∈ T_set, |((F u).card : ℝ) - (M : ℝ) / (2 : ℝ) ^ s| ≤ 1 := by
    intro u hu
    have hu_sum : (toList u).sum = s := by
      rw [htoList_sum]; exact (Finset.mem_filter.mp hu).2
    obtain ⟨r, hr_lt, hr_odd, hr_iff⟩ := exists_unique_mod_of_syracuseVals (toList u) (htoList_pos u)
    rw [hu_sum] at hr_lt hr_iff
    rw [htoList_len] at hr_iff
    let r₀ : ℕ := r / 2
    have hr₀_lt : r₀ < 2 ^ s := by
      have : 2 ^ (1 + s) = 2 * 2 ^ s := by rw [add_comm, pow_succ']
      dsimp only [r₀]; omega
    have hcard_F : (F u).card = ((Finset.range M).filter (fun k => k % 2 ^ s = r₀)).card := by
      refine Finset.card_bij (fun N _ => N / 2) ?_ ?_ ?_
      · intro N hN
        simp only [F, oddIcc, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hN ⊢
        have hmod : N % 2 ^ (1 + s) = r := (hr_iff N).mp ⟨hN.1.2, hN.2⟩
        have hN_odd : N % 2 = 1 := Nat.odd_iff.mp hN.1.2
        have hdiv : N = 2 * (N / 2) + 1 := by omega
        have hpow : 2 ^ (1 + s) = 2 * 2 ^ s := by rw [add_comm, pow_succ']
        have hmod_eq : (2 * (N / 2) + 1) % (2 * 2 ^ s) = 2 * ((N / 2) % 2 ^ s) + 1 := by
          have h1 := Nat.div_add_mod (N / 2) (2 ^ s)
          have h2 := Nat.mod_lt (N / 2) (Nat.two_pow_pos s)
          have h3 : 2 * (N / 2) + 1 = (2 * 2 ^ s) * ((N / 2) / 2 ^ s) + (2 * ((N / 2) % 2 ^ s) + 1) := by
            nlinarith only [h1]
          rw [h3, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hpow, hdiv, hmod_eq] at hmod
        refine ⟨by dsimp only [M]; omega, by dsimp only [r₀]; omega⟩
      · intro N₁ hN₁ N₂ hN₂ heq
        simp only [F, oddIcc, Finset.mem_filter] at hN₁ hN₂
        have h1 : N₁ % 2 = 1 := Nat.odd_iff.mp hN₁.1.2
        have h2 : N₂ % 2 = 1 := Nat.odd_iff.mp hN₂.1.2
        omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨2 * k + 1, ?_, by omega⟩
        simp only [F, oddIcc, Finset.mem_filter, Finset.mem_Icc]
        have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
        have hpow : 2 ^ (1 + s) = 2 * 2 ^ s := by rw [add_comm, pow_succ']
        have hmod_eq : (2 * k + 1) % (2 * 2 ^ s) = r := by
          have h1 := Nat.div_add_mod k (2 ^ s)
          have h2 : 2 * k + 1 = (2 * 2 ^ s) * (k / 2 ^ s) + (2 * (k % 2 ^ s) + 1) := by
            nlinarith only [h1]
          rw [h2, Nat.mul_add_mod, hk.2, Nat.mod_eq_of_lt (by dsimp only [r₀] at hr₀_lt ⊢; omega)]
          dsimp only [r₀]; omega
        rw [← hpow] at hmod_eq
        have hsyr := ((hr_iff (2 * k + 1)).mpr hmod_eq).2
        exact ⟨⟨⟨by omega, by dsimp only [M] at hk; omega⟩, hodd⟩, hsyr⟩
    rw [hcard_F]
    exact_mod_cast card_range_mod_eq_bounds M (2 ^ s) r₀ (Nat.one_le_two_pow) hr₀_lt
  -- Sum over `u ∈ T_set` and divide by `M`:
  have hsum_card : (((oddIcc X).filter (fun N => (syracuseVals m N).sum = s)).card : ℝ) =
      ∑ u ∈ T_set, ((F u).card : ℝ) := by
    rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hnum_err : |(((oddIcc X).filter (fun N => (syracuseVals m N).sum = s)).card : ℝ) -
        (T_set.card : ℝ) * ((M : ℝ) / (2 : ℝ) ^ s)| ≤ (T_set.card : ℝ) := by
    rw [hsum_card]
    have hrew : (∑ u ∈ T_set, ((F u).card : ℝ)) - (T_set.card : ℝ) * ((M : ℝ) / (2 : ℝ) ^ s) =
        ∑ u ∈ T_set, (((F u).card : ℝ) - (M : ℝ) / (2 : ℝ) ^ s) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hrew]
    calc |∑ u ∈ T_set, (((F u).card : ℝ) - (M : ℝ) / (2 : ℝ) ^ s)|
        ≤ ∑ u ∈ T_set, |((F u).card : ℝ) - (M : ℝ) / (2 : ℝ) ^ s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u ∈ T_set, (1 : ℝ) := Finset.sum_le_sum hF_bound
      _ = (T_set.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold probOddIcc syrSumProb
  simp only [show m ≠ 0 by omega, show ¬ s < m by omega, ↓reduceIte, hcard_odd]
  have hfilt_eq : (((@Finset.filter ℕ (fun N => (syracuseVals m N).sum = s) (fun _ => Classical.propDecidable _) (oddIcc X)).card : ℝ)) =
      (((oddIcc X).filter (fun N => (syracuseVals m N).sum = s)).card : ℝ) := by
    congr 2; ext N; simp only [Finset.mem_filter]
  have hdiv := div_le_div_of_nonneg_right hnum_err hM_pos.le
  rw [hT_card] at hdiv
  have hlhs : |(((oddIcc X).filter (fun N => (syracuseVals m N).sum = s)).card : ℝ) -
        (Nat.choose (s - 1) (m - 1) : ℝ) * ((M : ℝ) / (2 : ℝ) ^ s)| / (M : ℝ) =
      |(((oddIcc X).filter (fun N => (syracuseVals m N).sum = s)).card : ℝ) / (M : ℝ) -
        (Nat.choose (s - 1) (m - 1) : ℝ) * (1 / 2 : ℝ) ^ s| := by
    conv_lhs => arg 2; rw [← abs_of_pos hM_pos]
    rw [← abs_div, sub_div]
    congr 2
    rw [one_div, inv_pow]; field_simp [hM_pos.ne', pow_ne_zero s (by norm_num : (2 : ℝ) ≠ 0)]
  convert hlhs ▸ hdiv using 2
  rw [hfilt_eq]

/-- Multiplicative two-sided sandwich from `probOddIcc_syrValSum_mul_equiv` whenever `2^s / (oddIcc X).card ≤ 1/2`. -/
private theorem probOddIcc_syrValSum_bounds_of_rel {m s X : ℕ} (hm : 1 ≤ m) (hms : m ≤ s) (hX : 1 ≤ X)
    (hrel : (2 : ℝ) ^ s / ((oddIcc X).card : ℝ) ≤ 1 / 2) :
    (1 / 2 : ℝ) * syrSumProb m s ≤ probOddIcc X (fun N => (syracuseVals m N).sum = s) ∧
    probOddIcc X (fun N => (syracuseVals m N).sum = s) ≤ (3 / 2 : ℝ) * syrSumProb m s := by
  have hmul_eq := abs_le.mp (probOddIcc_syrValSum_mul_equiv hm hms hX)
  have hsp_nn : 0 ≤ syrSumProb m s := syrSumProb_nonneg m s
  have herr_le : (Nat.choose (s - 1) (m - 1) : ℝ) / ((oddIcc X).card : ℝ) ≤ (1 / 2 : ℝ) * syrSumProb m s := by
    have hmul := mul_le_mul_of_nonneg_left hrel hsp_nn
    have hrew : syrSumProb m s * ((2 : ℝ) ^ s / ((oddIcc X).card : ℝ)) =
        (Nat.choose (s - 1) (m - 1) : ℝ) / ((oddIcc X).card : ℝ) := by
      unfold syrSumProb
      simp only [show m ≠ 0 by omega, show ¬ s < m by omega, ↓reduceIte, one_div, inv_pow]
      field_simp [pow_ne_zero s (by norm_num : (2 : ℝ) ≠ 0)]
    linarith only [hmul, hrew]
  exact ⟨by linarith only [hmul_eq.1, herr_le], by linarith only [hmul_eq.2, herr_le]⟩

/-- Exact asymptotic log-rate of `syrSumProb m (s m)` for any `a > 1` and `s m / m → a`:
`(1 / m) * log (syrSumProb m (s m)) → -syrRate a`. -/
theorem tendsto_log_syrSumProb_div {a : ℝ} (ha : 1 < a) {s : ℕ → ℕ}
    (hs_ge : ∀ᶠ m : ℕ in Filter.atTop, m ≤ s m)
    (hs_lim : Filter.Tendsto (fun m : ℕ => (s m : ℝ) / (m : ℝ)) Filter.atTop (nhds a)) :
    Filter.Tendsto (fun m : ℕ => (1 / (m : ℝ)) * Real.log (syrSumProb m (s m)))
      Filter.atTop (nhds (-syrRate a)) := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hinv_pos : 0 < 1 / a := div_pos one_pos ha0
  have hinv_lt1 : 1 / a < 1 := (div_lt_one ha0).mpr ha
  -- Show `(s m - 1) / m → a`, `(m - 1) / (s m - 1) → 1 / a`, and `log (s m) / m → 0`:
  have hs_gt_m : ∀ᶠ m : ℕ in Filter.atTop, m < s m := by
    have hgt : ∀ᶠ m : ℕ in Filter.atTop, (1 + a) / 2 < (s m : ℝ) / (m : ℝ) :=
      hs_lim.eventually (lt_mem_nhds (by linarith only [ha]))
    filter_upwards [hgt, Filter.eventually_ge_atTop 1] with m hm hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have h1 : 1 < (s m : ℝ) / (m : ℝ) := lt_trans (by linarith only [ha]) hm
    exact Nat.cast_lt.mp ((one_lt_div hm_pos).mp h1)
  have hsm1_div_m : Filter.Tendsto (fun m : ℕ => ((s m - 1 : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (nhds a) := by
    have hsub : Filter.Tendsto (fun m : ℕ => (s m : ℝ) / (m : ℝ) - 1 / (m : ℝ)) Filter.atTop (nhds a) := by
      simpa only [sub_zero] using hs_lim.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine hsub.congr' ?_
    filter_upwards [hs_ge, Filter.eventually_ge_atTop 1] with m hms hm1
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div]
  have hratio_lim : Filter.Tendsto (fun m : ℕ => ((m - 1 : ℕ) : ℝ) / ((s m - 1 : ℕ) : ℝ))
      Filter.atTop (nhds (1 / a)) := by
    have hnum : Filter.Tendsto (fun m : ℕ => ((m - 1 : ℕ) : ℝ) / (m : ℝ)) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun m : ℕ => 1 - 1 / (m : ℝ)) Filter.atTop (nhds 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      rw [Nat.cast_sub hm1, Nat.cast_one, sub_div, div_self hm_pos.ne']
    have hdiv := hnum.div hsm1_div_m ha0.ne'
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2, hs_gt_m] with m hm2 hlt
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs1_pos : (0 : ℝ) < ((s m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [Pi.div_apply]
    field_simp [hm_pos.ne', hs1_pos.ne']
  have hlog_sm_zero : Filter.Tendsto (fun m : ℕ => Real.log (s m : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun m : ℕ => Real.log ((s m : ℝ) / (m : ℝ)) / (m : ℝ)) Filter.atTop (nhds 0) := by
      have hlog := (Real.continuousAt_log ha0.ne').tendsto.comp hs_lim
      have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hmul : Filter.Tendsto (fun m : ℕ => Real.log ((s m : ℝ) / (m : ℝ)) * (1 / (m : ℝ)))
          Filter.atTop (nhds (Real.log a * 0)) := hlog.mul hinv
      simpa only [mul_zero, mul_one_div] using hmul
    have h2 : Filter.Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
      have hle : Filter.Tendsto (fun m : ℕ => 2 / Real.sqrt (m : ℝ)) Filter.atTop (nhds 0) := by
        have hsqrt : Filter.Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop :=
          Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
        simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
          (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hsqrt)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hle ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
        exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hm1)) (Nat.cast_nonneg _)
      · filter_upwards [Filter.eventually_ge_atTop 1] with m hm1
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
        have hlog_rt : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) := by
          linarith only [Real.log_le_sub_one_of_pos hrt_pos]
        rw [Real.log_sqrt hm_pos.le] at hlog_rt
        rw [div_le_div_iff₀ hm_pos hrt_pos]
        have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
        nlinarith only [hlog_rt, hsq, hrt_pos]
    have hsum : Filter.Tendsto (fun m : ℕ => Real.log ((s m : ℝ) / (m : ℝ)) / (m : ℝ) + Real.log (m : ℝ) / (m : ℝ))
        Filter.atTop (nhds 0) := by simpa only [add_zero] using h1.add h2
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hs_ge] with m hm1 hms
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hs_pos : (0 : ℝ) < (s m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.log_div hs_pos.ne' hm_pos.ne']; ring
  -- Main term limit: `((s m - 1)/m) * binEntropy((m - 1)/(s m - 1)) - (s m / m) * log 2 → -syrRate a`:
  have hcont_H : ContinuousAt binEntropy (1 / a) := by
    unfold binEntropy
    refine (continuousAt_id.neg.mul (Real.continuousAt_log hinv_pos.ne')).sub ?_
    exact (continuousAt_const.sub continuousAt_id).mul
      ((Real.continuousAt_log (by linarith only [hinv_lt1])).comp (continuousAt_const.sub continuousAt_id))
  have hmain_lim : Filter.Tendsto (fun m : ℕ =>
      ((s m - 1 : ℕ) : ℝ) / (m : ℝ) * binEntropy (((m - 1 : ℕ) : ℝ) / ((s m - 1 : ℕ) : ℝ)) -
      (s m : ℝ) / (m : ℝ) * Real.log 2) Filter.atTop (nhds (-syrRate a)) := by
    have h1 := hsm1_div_m.mul (hcont_H.tendsto.comp hratio_lim)
    have h2 := hs_lim.mul (tendsto_const_nhds (x := Real.log 2))
    have hsub := h1.sub h2
    have hval : a * binEntropy (1 / a) - a * Real.log 2 = -syrRate a := by
      rw [syrRate_eq_mul_binRate ha.le, binRate_eq_log_two_sub_binEntropy hinv_pos hinv_lt1]; ring
    rwa [hval] at hsub
  have hlo_lim : Filter.Tendsto (fun m : ℕ =>
      (((s m - 1 : ℕ) : ℝ) / (m : ℝ) * binEntropy (((m - 1 : ℕ) : ℝ) / ((s m - 1 : ℕ) : ℝ)) -
      (s m : ℝ) / (m : ℝ) * Real.log 2) - Real.log (s m : ℝ) / (m : ℝ))
      Filter.atTop (nhds (-syrRate a)) := by
    simpa only [sub_zero] using hmain_lim.sub hlog_sm_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hmain_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2, hs_gt_m] with m hm2 hlt
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_pos : (0 : ℝ) < (s m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsand := (choose_binEntropy_sandwich (n := s m - 1) (k := m - 1) (by omega) (by omega)).1
    have hsm_eq : (((s m - 1) + 1 : ℕ) : ℝ) = (s m : ℝ) := by
      exact_mod_cast (show (s m - 1) + 1 = s m by omega)
    rw [hsm_eq] at hsand
    unfold syrSumProb
    simp only [show m ≠ 0 by omega, show ¬ s m < m by omega, ↓reduceIte]
    have hch_pos : (0 : ℝ) < (Nat.choose (s m - 1) (m - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hlog_ch : ((s m - 1 : ℕ) : ℝ) * binEntropy (((m - 1 : ℕ) : ℝ) / ((s m - 1 : ℕ) : ℝ)) - Real.log (s m : ℝ) ≤
        Real.log (Nat.choose (s m - 1) (m - 1) : ℝ) := by
      have h := Real.log_le_log (by positivity) hsand
      rwa [Real.log_div (Real.exp_pos _).ne' hs_pos.ne', Real.log_exp] at h
    rw [Real.log_mul hch_pos.ne' (by positivity), Real.log_pow,
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, one_div]
    have hmul := mul_le_mul_of_nonneg_left hlog_ch (inv_nonneg.mpr hm_pos.le)
    have hrew1 : (m : ℝ)⁻¹ * (((s m - 1 : ℕ) : ℝ) * binEntropy (((m - 1 : ℕ) : ℝ) / ((s m - 1 : ℕ) : ℝ)) -
        Real.log (s m : ℝ)) + (m : ℝ)⁻¹ * ((s m : ℝ) * -Real.log 2) =
        (((s m - 1 : ℕ) : ℝ) / (m : ℝ) * binEntropy (((m - 1 : ℕ) : ℝ) / ((s m - 1 : ℕ) : ℝ)) -
        (s m : ℝ) / (m : ℝ) * Real.log 2) - Real.log (s m : ℝ) / (m : ℝ) := by
      field_simp [hm_pos.ne']; ring
    linarith only [hmul, hrew1]
  · filter_upwards [Filter.eventually_ge_atTop 2, hs_gt_m] with m hm2 hlt
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsand := (choose_binEntropy_sandwich (n := s m - 1) (k := m - 1) (by omega) (by omega)).2
    unfold syrSumProb
    simp only [show m ≠ 0 by omega, show ¬ s m < m by omega, ↓reduceIte]
    have hch_pos : (0 : ℝ) < (Nat.choose (s m - 1) (m - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hlog_ch : Real.log (Nat.choose (s m - 1) (m - 1) : ℝ) ≤
        ((s m - 1 : ℕ) : ℝ) * binEntropy (((m - 1 : ℕ) : ℝ) / ((s m - 1 : ℕ) : ℝ)) := by
      have h := Real.log_le_log hch_pos hsand
      rwa [Real.log_exp] at h
    rw [Real.log_mul hch_pos.ne' (by positivity), Real.log_pow,
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, one_div]
    have hmul := mul_le_mul_of_nonneg_left hlog_ch (inv_nonneg.mpr hm_pos.le)
    have hrew1 : (m : ℝ)⁻¹ * (((s m - 1 : ℕ) : ℝ) * binEntropy (((m - 1 : ℕ) : ℝ) / ((s m - 1 : ℕ) : ℝ))) +
        (m : ℝ)⁻¹ * ((s m : ℝ) * -Real.log 2) =
        ((s m - 1 : ℕ) : ℝ) / (m : ℝ) * binEntropy (((m - 1 : ℕ) : ℝ) / ((s m - 1 : ℕ) : ℝ)) -
        (s m : ℝ) / (m : ℝ) * Real.log 2 := by
      field_simp [hm_pos.ne']; ring
    linarith only [hmul, hrew1]

/-- Elementary helper: `⌊c * log X⌋₊ → ∞` for any `c > 0`. -/
private theorem tendsto_floor_c_log {c : ℝ} (hc0 : 0 < c) :
    Filter.Tendsto (fun X : ℕ => ⌊c * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨⌈Real.exp (((M : ℝ) + 1) / c)⌉₊ + 2, fun X hX => ?_⟩
  have hX_ge : Real.exp (((M : ℝ) + 1) / c) ≤ (X : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp (((M : ℝ) + 1) / c)⌉₊ ≤ X by omega))
  have hlog : ((M : ℝ) + 1) / c ≤ Real.log (X : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hX_ge
    rwa [Real.log_exp] at h
  have hmul : (M : ℝ) + 1 ≤ c * Real.log (X : ℝ) := by
    have := (div_le_iff₀ hc0).mp hlog; linarith only [this]
  exact Nat.le_floor (by linarith only [hmul])

/-- Elementary helper: for `b > 0` and `0 < c < 1 / (b * log 2)`,
`2 ^ (b * ⌊c * log X⌋₊) / ((oddIcc X).card : ℝ) → 0`. -/
private theorem tendsto_two_pow_bm_div_oddIcc {c b : ℝ} (hc0 : 0 < c) (hb0 : 0 < b)
    (hcb : c < 1 / (b * Real.log 2)) :
    Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ (b * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) / ((oddIcc X).card : ℝ))
      Filter.atTop (nhds 0) := by
  set α : ℝ := 1 - b * c * Real.log 2
  have hα_pos : 0 < α := by
    dsimp only [α]
    have h1 := (lt_div_iff₀ (mul_pos hb0 log_two_pos_syr)).mp hcb
    linarith only [h1]
  have hpow0 : Filter.Tendsto (fun X : ℕ => 2 * (X : ℝ) ^ (-α)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨⌈Real.exp (Real.log (4 / ε) / α)⌉₊ + 2, fun X hX => ?_⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hX_ge : Real.exp (Real.log (4 / ε) / α) ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp (Real.log (4 / ε) / α)⌉₊ ≤ X by omega))
    have hlog : Real.log (4 / ε) / α ≤ Real.log (X : ℝ) := by
      have h := Real.log_le_log (Real.exp_pos _) hX_ge
      rwa [Real.log_exp] at h
    have hmul : Real.log (4 / ε) ≤ α * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hα_pos).mp hlog; linarith only [this]
    have hlt : 2 * (X : ℝ) ^ (-α) < ε := by
      rw [Real.rpow_def_of_pos hX_pos, show Real.log (X : ℝ) * -α = -(α * Real.log (X : ℝ)) by ring, Real.exp_neg]
      have hexp : 4 / ε ≤ Real.exp (α * Real.log (X : ℝ)) := by
        calc 4 / ε = Real.exp (Real.log (4 / ε)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (α * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hmul
      have hinv : (Real.exp (α * Real.log (X : ℝ)))⁻¹ ≤ ε / 4 := by
        have h1 := inv_anti₀ (by positivity : (0 : ℝ) < 4 / ε) hexp
        rwa [inv_div] at h1
      linarith only [hinv, hε]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact hlt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow0 ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with X _
    positivity
  · filter_upwards [Filter.eventually_ge_atTop 2] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
    have hcard_ge : (X : ℝ) / 2 ≤ ((oddIcc X).card : ℝ) := by
      rw [oddIcc_card_eq]
      have hnat : X ≤ 2 * ((X + 1) / 2) := by omega
      have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hfl : (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) ≤ c * Real.log (X : ℝ) := Nat.floor_le (by positivity)
    have hnum : (2 : ℝ) ^ (b * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) ≤ (X : ℝ) ^ (b * c * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hX_pos]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_left hfl (mul_nonneg log_two_pos_syr.le hb0.le)
      linarith only [hmul, show Real.log 2 * (b * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) =
        Real.log 2 * b * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) by ring,
        show Real.log 2 * b * (c * Real.log (X : ℝ)) = Real.log (X : ℝ) * (b * c * Real.log 2) by ring]
    calc (2 : ℝ) ^ (b * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) / ((oddIcc X).card : ℝ)
        ≤ (X : ℝ) ^ (b * c * Real.log 2) / ((X : ℝ) / 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hcard_ge
      _ = 2 * ((X : ℝ) ^ (b * c * Real.log 2) / (X : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 2 * (X : ℝ) ^ (-α) := by
          rw [← Real.rpow_sub hX_pos]; congr 2; dsimp only [α]; ring

/-- Helper: `log (A * n + B) / n → 0` for any `A > 0` and `B ≥ 1`. -/
private theorem tendsto_log_linear_div_nat {A B : ℝ} (hA : 0 < A) (hB : 1 ≤ B) :
    Filter.Tendsto (fun n : ℕ => Real.log (A * (n : ℝ) + B) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hle : Filter.Tendsto (fun n : ℕ => 2 * Real.sqrt (A + B) / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) := by
    have hsqrt : Filter.Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := 2 * Real.sqrt (A + B))).mul (tendsto_inv_atTop_zero.comp hsqrt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hle ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact div_nonneg (Real.log_nonneg (by nlinarith only [hA, hB, hn1])) (Nat.cast_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlin : A * (n : ℝ) + B ≤ (A + B) * (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; nlinarith only [hB, hn1]
    have hlog1 : Real.log (A * (n : ℝ) + B) ≤ Real.log ((A + B) * (n : ℝ)) :=
      Real.log_le_log (by linarith only [mul_pos hA hn_pos, hB]) hlin
    have hrt2 : Real.log ((A + B) * (n : ℝ)) ≤ 2 * Real.sqrt ((A + B) * (n : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (A + B) * (n : ℝ)))
      rw [Real.log_sqrt (by positivity)] at h; linarith only [h]
    rw [Real.sqrt_mul (by positivity)] at hrt2
    rw [div_le_div_iff₀ hn_pos hrt_pos]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hassoc : 2 * (Real.sqrt (A + B) * Real.sqrt (n : ℝ)) = 2 * Real.sqrt (A + B) * Real.sqrt (n : ℝ) := by ring
    have hmul : Real.log (A * (n : ℝ) + B) * Real.sqrt (n : ℝ) ≤
        (2 * Real.sqrt (A + B) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_trans hlog1 (by linarith only [hrt2, hassoc])) hrt_pos.le
    have hrew : (2 * Real.sqrt (A + B) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) =
        2 * Real.sqrt (A + B) * (n : ℝ) := by
      rw [mul_assoc, hsq]
    linarith only [hmul, hrew]

/-- Reusable finite union bound for `probOddIcc` (avoids `DecidablePred` unification overhead). -/
private theorem probOddIcc_le_sum_biUnion (X : ℕ) (P : ℕ → Prop) {ι : Type*} (s : Finset ι)
    (Q : ι → ℕ → Prop) (hsub : ∀ N ∈ oddIcc X, P N → ∃ i ∈ s, Q i N) :
    probOddIcc X P ≤ ∑ i ∈ s, probOddIcc X (Q i) := by
  unfold probOddIcc
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]
  refine Nat.cast_le.mpr ?_
  have hinc : (@Finset.filter ℕ P (fun a => Classical.propDecidable _) (oddIcc X)) ⊆
      s.biUnion (fun i => @Finset.filter ℕ (Q i) (fun a => Classical.propDecidable _) (oddIcc X)) := by
    intro N hN
    simp only [Finset.mem_filter, Finset.mem_biUnion] at hN ⊢
    obtain ⟨i, hi, hQ⟩ := hsub N hN.1 hN.2
    exact ⟨i, hi, hN.1, hQ⟩
  exact le_trans (Finset.card_le_card hinc) Finset.card_biUnion_le

/-- Helper: integer witness sequence `s_wit n ∈ [a * n, b * n]` approaching `a_star`. -/
private theorem exists_syr_witness_seq {a b : ℝ} (ha1 : 1 < a) (hab : a < b) :
    let a_star : ℝ := if a ≤ 2 ∧ 2 ≤ b then 2 else if b < 2 then b else a
    ∃ s_wit : ℕ → ℕ,
      (∀ᶠ n : ℕ in Filter.atTop, n ≤ s_wit n ∧
        a ≤ (s_wit n : ℝ) / (n : ℝ) ∧ (s_wit n : ℝ) / (n : ℝ) ≤ b) ∧
      Filter.Tendsto (fun n : ℕ => (s_wit n : ℝ) / (n : ℝ)) Filter.atTop (nhds a_star) := by
  intro a_star
  have hb0 : 0 < b := lt_trans (lt_trans zero_lt_one ha1) hab
  let s_wit : ℕ → ℕ := fun n =>
    if a ≤ 2 ∧ 2 ≤ b then
      if a < 2 then ⌊(2 : ℝ) * (n : ℝ)⌋₊ else ⌈(2 : ℝ) * (n : ℝ)⌉₊
    else if b < 2 then ⌊b * (n : ℝ)⌋₊ else ⌈a * (n : ℝ)⌉₊
  refine ⟨s_wit, ?_, ?_⟩
  · dsimp only [s_wit]
    split_ifs with h1 h1' h2
    · filter_upwards [Filter.eventually_ge_atTop (⌈2 / (2 - a)⌉₊ + 2)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfl : (⌊(2 : ℝ) * (n : ℝ)⌋₊ : ℝ) ≤ 2 * (n : ℝ) := Nat.floor_le (by positivity)
      have hlt := Nat.lt_floor_add_one ((2 : ℝ) * (n : ℝ))
      have h1n : 1 / (n : ℝ) ≤ 2 - a := by
        have hge : 2 / (2 - a) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈2 / (2 - a)⌉₊ ≤ n by omega))
        rw [div_le_iff₀ hn_pos]; have := (div_le_iff₀ (by linarith only [h1'])).mp hge; linarith only [this]
      have hge_a : a ≤ (⌊(2 : ℝ) * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]; have hmul := (div_le_iff₀ hn_pos).mp h1n; linarith only [hlt, hmul]
      refine ⟨by exact_mod_cast (show (n : ℝ) ≤ (⌊(2 : ℝ) * (n : ℝ)⌋₊ : ℝ) by
            have := (le_div_iff₀ hn_pos).mp hge_a; nlinarith only [this, ha1, hn_pos]), hge_a, ?_⟩
      rw [div_le_iff₀ hn_pos]; nlinarith only [hfl, h1.2, hn_pos]
    · have hb_gt : 2 < b := by linarith only [h1.1, h1', hab]
      filter_upwards [Filter.eventually_ge_atTop (⌈2 / (b - 2)⌉₊ + 2)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcl : (2 : ℝ) * (n : ℝ) ≤ (⌈(2 : ℝ) * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ (2 : ℝ) * (n : ℝ) by positivity)
      have h1n : 1 / (n : ℝ) ≤ b - 2 := by
        have hge : 2 / (b - 2) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈2 / (b - 2)⌉₊ ≤ n by omega))
        rw [div_le_iff₀ hn_pos]; have := (div_le_iff₀ (by linarith only [hb_gt])).mp hge; linarith only [this]
      refine ⟨by exact_mod_cast (show (n : ℝ) ≤ (⌈(2 : ℝ) * (n : ℝ)⌉₊ : ℝ) by linarith only [hcl, hn_pos]), ?_, ?_⟩
      · rw [le_div_iff₀ hn_pos]; nlinarith only [hcl, h1.1, hn_pos]
      · rw [div_le_iff₀ hn_pos]; have hmul := (div_le_iff₀ hn_pos).mp h1n; linarith only [hlt, hmul]
    · filter_upwards [Filter.eventually_ge_atTop (⌈2 / (b - a)⌉₊ + 2)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfl : (⌊b * (n : ℝ)⌋₊ : ℝ) ≤ b * (n : ℝ) := Nat.floor_le (by positivity)
      have hlt := Nat.lt_floor_add_one (b * (n : ℝ))
      have h1n : 1 / (n : ℝ) ≤ b - a := by
        have hge : 2 / (b - a) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈2 / (b - a)⌉₊ ≤ n by omega))
        rw [div_le_iff₀ hn_pos]; have := (div_le_iff₀ (by linarith only [hab])).mp hge; linarith only [this]
      have hge_a : a ≤ (⌊b * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]; have hmul := (div_le_iff₀ hn_pos).mp h1n; linarith only [hlt, hmul]
      refine ⟨by exact_mod_cast (show (n : ℝ) ≤ (⌊b * (n : ℝ)⌋₊ : ℝ) by
            have := (le_div_iff₀ hn_pos).mp hge_a; nlinarith only [this, ha1, hn_pos]), hge_a, ?_⟩
      rw [div_le_iff₀ hn_pos]; exact hfl
    · filter_upwards [Filter.eventually_ge_atTop (⌈2 / (b - a)⌉₊ + 2)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hcl : a * (n : ℝ) ≤ (⌈a * (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ a * (n : ℝ) by positivity)
      have h1n : 1 / (n : ℝ) ≤ b - a := by
        have hge : 2 / (b - a) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈2 / (b - a)⌉₊ ≤ n by omega))
        rw [div_le_iff₀ hn_pos]; have := (div_le_iff₀ (by linarith only [hab])).mp hge; linarith only [this]
      refine ⟨by exact_mod_cast (show (n : ℝ) ≤ (⌈a * (n : ℝ)⌉₊ : ℝ) by nlinarith only [hcl, ha1, hn_pos]), ?_, ?_⟩
      · rw [le_div_iff₀ hn_pos]; exact hcl
      · rw [div_le_iff₀ hn_pos]; have hmul := (div_le_iff₀ hn_pos).mp h1n; linarith only [hlt, hmul]
  · have hfl_tendsto : ∀ q : ℝ, 0 ≤ q →
        Filter.Tendsto (fun n : ℕ => (⌊q * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) Filter.atTop (nhds q) := by
      intro q hq
      have hlo : Filter.Tendsto (fun n : ℕ => q - 1 / (n : ℝ)) Filter.atTop (nhds q) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hlt := Nat.lt_floor_add_one (q * (n : ℝ))
        rw [sub_div' hn_pos.ne', div_le_div_iff_of_pos_right hn_pos]; linarith only [hlt]
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [div_le_iff₀ hn_pos]; exact Nat.floor_le (by positivity)
    have hcl_tendsto : ∀ q : ℝ, 0 ≤ q →
        Filter.Tendsto (fun n : ℕ => (⌈q * (n : ℝ)⌉₊ : ℝ) / (n : ℝ)) Filter.atTop (nhds q) := by
      intro q hq
      have hhi : Filter.Tendsto (fun n : ℕ => q + 1 / (n : ℝ)) Filter.atTop (nhds q) := by
        simpa only [add_zero] using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        rw [le_div_iff₀ hn_pos]; exact Nat.le_ceil _
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hlt := Nat.ceil_lt_add_one (show 0 ≤ q * (n : ℝ) by positivity)
        rw [div_le_iff₀ hn_pos, add_mul, one_div_mul_cancel hn_pos.ne']; linarith only [hlt]
    dsimp only [s_wit, a_star]; split_ifs with h1 h1' h2
    · exact hfl_tendsto 2 (by norm_num)
    · exact hcl_tendsto 2 (by norm_num)
    · exact hfl_tendsto b hb0.le
    · exact hcl_tendsto a (le_trans zero_le_one ha1.le)

/-- **Theorem 2.1 (`syracuse_valSum_ldp_interval`) — Exact Multiplicative `2`-Adic Large Deviations
Principle for Syracuse Valuation Sums (`1 < a < b`, `0 < c < 1 / (b * log 2)`)**:
Let `m X := ⌊c * log X⌋₊` and `I_ab := inf_{u ∈ [a, b]} syrRate u`. Then
`(1 / m X) * log (probOddIcc X (a ≤ (syracuseVals (m X) N).sum / m X ≤ b)) → -I_ab`! -/
theorem syracuse_valSum_ldp_interval {c : ℝ} (hc0 : 0 < c)
    {a b : ℝ} (ha1 : 1 < a) (hab : a < b) (hcb : c < 1 / (b * Real.log 2)) :
    let m : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ)⌋₊
    let I_ab : ℝ := if a ≤ 2 ∧ 2 ≤ b then 0 else if b < 2 then syrRate b else syrRate a
    Filter.Tendsto (fun X : ℕ =>
      (1 / (m X : ℝ)) * Real.log (probOddIcc X (fun N =>
        a ≤ ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ∧
        ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ≤ b)))
      Filter.atTop (nhds (-I_ab)) := by
  intro m I_ab
  have hb0 : 0 < b := lt_trans (lt_trans zero_lt_one ha1) hab
  have hm_inf : Filter.Tendsto m Filter.atTop Filter.atTop := tendsto_floor_c_log hc0
  have hrel : Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ (b * (m X : ℝ)) / ((oddIcc X).card : ℝ))
      Filter.atTop (nhds 0) := tendsto_two_pow_bm_div_oddIcc hc0 hb0 hcb
  let a_star : ℝ := if a ≤ 2 ∧ 2 ≤ b then 2 else if b < 2 then b else a
  have ha_star_gt1 : 1 < a_star := by
    dsimp only [a_star]; split_ifs with h1 h2
    · norm_num
    · exact lt_trans ha1 hab
    · exact ha1
  have hrate_eq : syrRate a_star = I_ab := by
    dsimp only [a_star, I_ab]; split_ifs <;> first | exact syrRate_two | rfl
  have hrate_min : ∀ u ∈ Set.Icc a b, I_ab ≤ syrRate u := by
    intro u hu
    have hu1 : 1 ≤ u := le_trans ha1.le hu.1
    dsimp only [I_ab]; split_ifs with h1 h2
    · exact syrRate_nonneg hu1
    · exact syrRate_strictAntiOn.antitoneOn ⟨hu1, le_trans hu.2 h2.le⟩ ⟨le_trans ha1.le hab.le, h2.le⟩ hu.2
    · have ha_gt : 2 < a := by
        by_contra hle; push Not at hle; exact h1 ⟨hle, le_of_not_gt h2⟩
      exact syrRate_strictMonoOn.monotoneOn ha_gt.le (le_trans ha_gt.le hu.1) hu.1
  obtain ⟨s_wit, hswit_ev, hswit_lim⟩ := exists_syr_witness_seq ha1 hab
  have hlo_lim : Filter.Tendsto (fun X : ℕ =>
      (1 / (m X : ℝ)) * Real.log (1 / 2 : ℝ) +
      (1 / (m X : ℝ)) * Real.log (syrSumProb (m X) (s_wit (m X))))
      Filter.atTop (nhds (-I_ab)) := by
    have hch : Filter.Tendsto (fun X : ℕ =>
        (1 / (m X : ℝ)) * Real.log (syrSumProb (m X) (s_wit (m X))))
        Filter.atTop (nhds (-I_ab)) := by
      rw [← hrate_eq]
      exact (tendsto_log_syrSumProb_div ha_star_gt1
        (hswit_ev.mono fun _ h => h.1) hswit_lim).comp hm_inf
    have hzero : Filter.Tendsto (fun X : ℕ => (1 / (m X : ℝ)) * Real.log (1 / 2 : ℝ))
        Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun X : ℕ => 1 / (m X : ℝ)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm_inf
      simpa only [zero_mul] using hinv.mul tendsto_const_nhds
    simpa only [zero_add] using hzero.add hch
  have hhi_lim : Filter.Tendsto (fun X : ℕ =>
      Real.log (b * (m X : ℝ) + 1) / (m X : ℝ) + (1 / (m X : ℝ)) * Real.log (3 / 2 : ℝ) - I_ab)
      Filter.atTop (nhds (-I_ab)) := by
    have h1 : Filter.Tendsto (fun X : ℕ => Real.log (b * (m X : ℝ) + 1) / (m X : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_log_linear_div_nat hb0 le_rfl).comp hm_inf
    have h2 : Filter.Tendsto (fun X : ℕ => (1 / (m X : ℝ)) * Real.log (3 / 2 : ℝ)) Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun X : ℕ => 1 / (m X : ℝ)) Filter.atTop (nhds 0) :=
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm_inf
      simpa only [zero_mul] using hinv.mul tendsto_const_nhds
    simpa only [add_zero, zero_sub] using (h1.add h2).sub tendsto_const_nhds
  have hev_rel : ∀ᶠ X : ℕ in Filter.atTop, (2 : ℝ) ^ (b * (m X : ℝ)) / ((oddIcc X).card : ℝ) ≤ 1 / 2 := by
    obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hrel (1 / 2) (by norm_num)
    filter_upwards [Filter.eventually_ge_atTop X₀] with X hX
    have h := hX₀ X hX
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _))] at h
    exact h.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · -- Lower bound via single witness `s_wit (m X)`:
    filter_upwards [hm_inf.eventually hswit_ev, hm_inf.eventually_ge_atTop 1,
      Filter.eventually_ge_atTop 1, hev_rel] with X hsw hm1 hX1 hrelX
    have hm_pos : (0 : ℝ) < (m X : ℝ) := Nat.cast_pos.mpr hm1
    have hsw_le_bm : (s_wit (m X) : ℝ) ≤ b * (m X : ℝ) := (div_le_iff₀ hm_pos).mp hsw.2.2
    have hprob_ge : probOddIcc X (fun N => (syracuseVals (m X) N).sum = s_wit (m X)) ≤
        probOddIcc X (fun N => a ≤ ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ∧
          ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ≤ b) :=
      probOddIcc_mono X fun N _ hN => by rw [hN]; exact hsw.2
    have hsp_pos : 0 < syrSumProb (m X) (s_wit (m X)) := syrSumProb_pos hm1 hsw.1
    have h2s_le : (2 : ℝ) ^ (s_wit (m X)) / ((oddIcc X).card : ℝ) ≤ 1 / 2 := by
      have hpow : (2 : ℝ) ^ (s_wit (m X)) ≤ (2 : ℝ) ^ (b * (m X : ℝ)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsw_le_bm
      exact le_trans (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)) hrelX
    have hlb := (probOddIcc_syrValSum_bounds_of_rel hm1 hsw.1 hX1 h2s_le).1
    have hlog := Real.log_le_log (by positivity) (le_trans hlb hprob_ge)
    rw [Real.log_mul (by norm_num) hsp_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (m X : ℝ))
    linarith only [hmul]
  · -- Upper bound by summing over `s ∈ Finset.range (⌊b * m X⌋₊ + 1)` with `a ≤ s / m X ≤ b`:
    filter_upwards [hm_inf.eventually hswit_ev, hm_inf.eventually_ge_atTop 1,
      Filter.eventually_ge_atTop 1, hev_rel] with X hsw hm1 hX1 hrelX
    have hm_pos : (0 : ℝ) < (m X : ℝ) := Nat.cast_pos.mpr hm1
    have hprob_pos : 0 < probOddIcc X (fun N => a ≤ ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ∧
        ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ≤ b) := by
      have hprob_ge : probOddIcc X (fun N => (syracuseVals (m X) N).sum = s_wit (m X)) ≤
          probOddIcc X (fun N => a ≤ ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ∧
            ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ≤ b) :=
        probOddIcc_mono X fun N _ hN => by rw [hN]; exact hsw.2
      have hsp_pos : 0 < syrSumProb (m X) (s_wit (m X)) := syrSumProb_pos hm1 hsw.1
      have hsw_le_bm : (s_wit (m X) : ℝ) ≤ b * (m X : ℝ) := (div_le_iff₀ hm_pos).mp hsw.2.2
      have h2s_le : (2 : ℝ) ^ (s_wit (m X)) / ((oddIcc X).card : ℝ) ≤ 1 / 2 := by
        have hpow : (2 : ℝ) ^ (s_wit (m X)) ≤ (2 : ℝ) ^ (b * (m X : ℝ)) := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsw_le_bm
        exact le_trans (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)) hrelX
      have hlb := (probOddIcc_syrValSum_bounds_of_rel hm1 hsw.1 hX1 h2s_le).1
      exact lt_of_lt_of_le (show (0 : ℝ) < (1 / 2 : ℝ) * syrSumProb (m X) (s_wit (m X)) by positivity)
        (le_trans hlb hprob_ge)
    let Sset : Finset ℕ := (Finset.range (⌊b * (m X : ℝ)⌋₊ + 1)).filter (fun s =>
      a ≤ (s : ℝ) / (m X : ℝ) ∧ (s : ℝ) / (m X : ℝ) ≤ b)
    have hsum_le : probOddIcc X (fun N => a ≤ ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ∧
          ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ≤ b) ≤
        ∑ s ∈ Sset, probOddIcc X (fun N => (syracuseVals (m X) N).sum = s) := by
      refine probOddIcc_le_sum_biUnion X _ Sset _ (fun N _ hN => ?_)
      have hs_le : ((syracuseVals (m X) N).sum : ℝ) ≤ b * (m X : ℝ) := (div_le_iff₀ hm_pos).mp hN.2
      have hs_fl : (syracuseVals (m X) N).sum ≤ ⌊b * (m X : ℝ)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr hs_le
      exact ⟨(syracuseVals (m X) N).sum,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs_fl), hN⟩, rfl⟩
    have hterm_ub : ∀ s ∈ Sset,
        probOddIcc X (fun N => (syracuseVals (m X) N).sum = s) ≤
          (3 / 2 : ℝ) * Real.exp (-(m X : ℝ) * I_ab) := by
      intro s hs
      simp only [Sset, Finset.mem_filter, Finset.mem_range] at hs
      have hms : m X ≤ s := by
        have h1 : a * (m X : ℝ) ≤ (s : ℝ) := (le_div_iff₀ hm_pos).mp hs.2.1
        exact (Nat.cast_le (α := ℝ)).mp (by nlinarith only [h1, ha1, hm_pos])
      have hs_le_bm : (s : ℝ) ≤ b * (m X : ℝ) := (div_le_iff₀ hm_pos).mp hs.2.2
      have h2s_le : (2 : ℝ) ^ s / ((oddIcc X).card : ℝ) ≤ 1 / 2 := by
        have hpow : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (b * (m X : ℝ)) := by
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_le_bm
        exact le_trans (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)) hrelX
      have hub := (probOddIcc_syrValSum_bounds_of_rel hm1 hms hX1 h2s_le).2
      have hsp_ub : syrSumProb (m X) s ≤ Real.exp (-(m X : ℝ) * I_ab) :=
        le_trans (syrSumProb_le_exp_neg_syrRate hm1 hms)
          (Real.exp_le_exp.mpr (by have := hrate_min _ hs.2; nlinarith only [this, hm_pos]))
      linarith only [hub, hsp_ub]
    have htot_ub : probOddIcc X (fun N => a ≤ ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ∧
          ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ≤ b) ≤
        (b * (m X : ℝ) + 1) * (3 / 2 : ℝ) * Real.exp (-(m X : ℝ) * I_ab) := by
      have hScard : (Sset.card : ℝ) ≤ b * (m X : ℝ) + 1 := by
        have h1 : Sset.card ≤ ⌊b * (m X : ℝ)⌋₊ + 1 :=
          le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
        have h2 : (Sset.card : ℝ) ≤ (⌊b * (m X : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast h1
        have h3 : (⌊b * (m X : ℝ)⌋₊ : ℝ) ≤ b * (m X : ℝ) := Nat.floor_le (by positivity)
        linarith only [h2, h3]
      calc _ ≤ ∑ _s ∈ Sset, ((3 / 2 : ℝ) * Real.exp (-(m X : ℝ) * I_ab)) :=
            le_trans hsum_le (Finset.sum_le_sum hterm_ub)
        _ = (Sset.card : ℝ) * ((3 / 2 : ℝ) * Real.exp (-(m X : ℝ) * I_ab)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (b * (m X : ℝ) + 1) * ((3 / 2 : ℝ) * Real.exp (-(m X : ℝ) * I_ab)) :=
            mul_le_mul_of_nonneg_right hScard (by positivity)
        _ = (b * (m X : ℝ) + 1) * (3 / 2 : ℝ) * Real.exp (-(m X : ℝ) * I_ab) := by ring
    have hlog := Real.log_le_log hprob_pos htot_ub
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by positivity) (by norm_num), Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (m X : ℝ))
    have hrew : (1 / (m X : ℝ)) * (Real.log (b * (m X : ℝ) + 1) + Real.log (3 / 2 : ℝ) + -(m X : ℝ) * I_ab) =
        Real.log (b * (m X : ℝ) + 1) / (m X : ℝ) + (1 / (m X : ℝ)) * Real.log (3 / 2 : ℝ) - I_ab := by
      field_simp [hm_pos.ne']; ring
    linarith only [hmul, hrew]

/-- Elementary helper: a list of positive naturals has `length ≤ sum`. -/
private theorem list_length_le_sum_of_pos : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum
  | [], _ => le_rfl
  | x :: xs, hpos => by
      have hx1 : 1 ≤ x := hpos x (by simp)
      have hxs : xs.length ≤ xs.sum := list_length_le_sum_of_pos xs (fun y hy => hpos y (by simp [hy]))
      simp only [List.length_cons, List.sum_cons]; omega

/-- Sharp deterministic lower & upper Syracuse orbit sandwich for ALL odd `N` and ALL `m : ℕ`:
`(3^m / 2^S) * N ≤ syracuseIter m N ≤ (3^m / 2^S) * N + (3 / 2)^m`, where `S = (syracuseVals m N).sum`! -/
private theorem syracuseIter_bounds_of_odd : ∀ (m N : ℕ), Odd N →
    (3 : ℝ) ^ m / (2 : ℝ) ^ (syracuseVals m N).sum * (N : ℝ) ≤ (syracuseIter m N : ℝ) ∧
    (syracuseIter m N : ℝ) ≤ (3 : ℝ) ^ m / (2 : ℝ) ^ (syracuseVals m N).sum * (N : ℝ) + (3 / 2 : ℝ) ^ m
  | 0, N, _ => by
      simp only [syracuseIter_zero, syracuseVals, List.sum_nil, pow_zero, div_one, one_mul]
      exact ⟨le_rfl, by linarith only⟩
  | m + 1, N, hodd => by
      have hN_odd_mod : N % 2 = 1 := Nat.odd_iff.mp hodd
      have hstep_odd : Odd (syracuseStep N) :=
        Nat.odd_iff.mpr (stripTwos_mod_two (by omega : 0 < 3 * N + 1))
      have hih := syracuseIter_bounds_of_odd m (syracuseStep N) hstep_odd
      have hva : 1 ≤ syracuseVal N := syracuseVal_pos_of_odd hodd
      have hS'_ge : m ≤ (syracuseVals m (syracuseStep N)).sum :=
        calc m = (syracuseVals m (syracuseStep N)).length := (syracuseVals_length m (syracuseStep N)).symm
          _ ≤ (syracuseVals m (syracuseStep N)).sum :=
              list_length_le_sum_of_pos _ (syracuseVals_pos_of_odd hstep_odd)
      have hstep_eq : (syracuseStep N : ℝ) = (3 * (N : ℝ) + 1) / (2 : ℝ) ^ (syracuseVal N) := by
        have hnat : 2 ^ syracuseVal N * syracuseStep N = 3 * N + 1 := syracuseVal_mul_syracuseStep N
        have hR : (2 : ℝ) ^ (syracuseVal N) * (syracuseStep N : ℝ) = 3 * (N : ℝ) + 1 := by exact_mod_cast hnat
        rw [eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]
        linarith only [hR]
      rw [syracuseIter_succ, syracuseVals, List.sum_cons]
      set a := syracuseVal N
      set S' := (syracuseVals m (syracuseStep N)).sum
      rw [show (2 : ℝ) ^ (a + S') = (2 : ℝ) ^ a * (2 : ℝ) ^ S' from pow_add 2 a S']
      have hmul_eq : (3 : ℝ) ^ m / (2 : ℝ) ^ S' * ((3 * (N : ℝ) + 1) / (2 : ℝ) ^ a) =
          (3 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ a * (2 : ℝ) ^ S') * (N : ℝ) +
          (3 : ℝ) ^ m / ((2 : ℝ) ^ a * (2 : ℝ) ^ S') := by
        rw [pow_succ]; field_simp [pow_ne_zero a (by norm_num : (2 : ℝ) ≠ 0),
          pow_ne_zero S' (by norm_num : (2 : ℝ) ≠ 0)]
      constructor
      · have h1 := hih.1
        rw [hstep_eq, hmul_eq] at h1
        have hnn : (0 : ℝ) ≤ (3 : ℝ) ^ m / ((2 : ℝ) ^ a * (2 : ℝ) ^ S') := by positivity
        linarith only [h1, hnn]
      · have h2 := hih.2
        rw [hstep_eq, hmul_eq] at h2
        have hpow_ge : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ a * (2 : ℝ) ^ S' := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hrem : (3 : ℝ) ^ m / ((2 : ℝ) ^ a * (2 : ℝ) ^ S') ≤ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ m := by
          calc (3 : ℝ) ^ m / ((2 : ℝ) ^ a * (2 : ℝ) ^ S')
              ≤ (3 : ℝ) ^ m / (2 : ℝ) ^ (m + 1) := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
            _ = (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ m := by rw [pow_succ, div_pow]; ring
        have h32 : (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ m + (3 / 2 : ℝ) ^ m = (3 / 2 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; ring
        linarith only [h2, hrem, h32]

/-- **Theorem 2.2 (`syracuse_peak_growth_ldp`) — Exact Lagarias–Weiss Peak-Growth Excursion Large
Deviations Principle (`R ∈ (3 / 4, 3 / 2)`, `0 < c < 1 / (2 * log 2)`)**:
Let `m X := ⌊c * log X⌋₊` and `a_R := log (3 / R) / log 2 ∈ (1, 2)`. Then
`(1 / m X) * log (probOddIcc X (N * R^(m X) ≤ syracuseIter (m X) N)) → -syrRate a_R`! -/
theorem syracuse_peak_growth_ldp {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / (2 * Real.log 2))
    {R : ℝ} (hR_lo : 3 / 4 < R) (hR_hi : R < 3 / 2) :
    let m : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ)⌋₊
    Filter.Tendsto (fun X : ℕ =>
      (1 / (m X : ℝ)) * Real.log (probOddIcc X (fun N =>
        (N : ℝ) * R ^ (m X) ≤ (syracuseIter (m X) N : ℝ))))
      Filter.atTop (nhds (-syrRate (Real.log (3 / R) / Real.log 2))) := by
  intro m
  set a_R : ℝ := Real.log (3 / R) / Real.log 2
  have hR_pos : 0 < R := by linarith only [hR_lo]
  have haR_gt1 : 1 < a_R := by
    dsimp only [a_R]; rw [one_lt_div log_two_pos_syr]
    apply Real.log_lt_log (by norm_num)
    rw [lt_div_iff₀ hR_pos]; linarith only [hR_hi]
  have haR_lt2 : a_R < 2 := by
    dsimp only [a_R]; rw [div_lt_iff₀ log_two_pos_syr]
    have h4 : (3 : ℝ) / R < 4 := by rw [div_lt_iff₀ hR_pos]; linarith only [hR_lo]
    have hlog := Real.log_lt_log (by positivity) h4
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at hlog
    push_cast at hlog; linarith only [hlog]
  have h2aR : (2 : ℝ) ^ a_R = 3 / R := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    dsimp only [a_R]; rw [mul_div_cancel₀ _ log_two_pos_syr.ne', Real.exp_log (by positivity)]
  have hm_inf : Filter.Tendsto m Filter.atTop Filter.atTop := tendsto_floor_c_log hc0
  have hrel2 : Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ ((2 : ℝ) * (m X : ℝ)) / ((oddIcc X).card : ℝ))
      Filter.atTop (nhds 0) := tendsto_two_pow_bm_div_oddIcc hc0 (by norm_num) hc_hi
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `δ > 0` small enough so `a_R + δ < 2` and `|syrRate (a_R + δ) - syrRate a_R| < ε / 2`:
  have hcont_aR : ContinuousAt syrRate a_R := (hasDerivAt_syrRate haR_gt1).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_aR (ε / 2) (by positivity)
  set δ : ℝ := min (δ₀ / 2) ((2 - a_R) / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith only [haR_lt2])
  have ha_add_lt2 : a_R + δ < 2 := by
    have : δ ≤ (2 - a_R) / 2 := min_le_right _ _; linarith only [this, haR_lt2]
  have ha_add_gt1 : 1 < a_R + δ := by linarith only [haR_gt1, hδ_pos]
  have hrate_close : |syrRate (a_R + δ) - syrRate a_R| < ε / 2 := by
    apply hδ₀; rw [Real.dist_eq, show a_R + δ - a_R = δ by ring, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith only [hδ₀_pos])
  -- Lower bound directly from `syracuse_valSum_ldp_interval` on `[a₀, a_R]` with `a₀ = (1 + a_R) / 2`:
  set a₀ : ℝ := (1 + a_R) / 2
  have ha₀_gt1 : 1 < a₀ := by dsimp only [a₀]; linarith only [haR_gt1]
  have ha₀_lt : a₀ < a_R := by dsimp only [a₀]; linarith only [haR_gt1]
  have hc_aR : c < 1 / (a_R * Real.log 2) := lt_trans hc_hi
    (one_div_lt_one_div_of_lt (mul_pos (lt_trans zero_lt_one haR_gt1) log_two_pos_syr)
      (mul_lt_mul_of_pos_right haR_lt2 log_two_pos_syr))
  have hlo_ldp := syracuse_valSum_ldp_interval hc0 ha₀_gt1 ha₀_lt hc_aR
  have hlo_simp : (if a₀ ≤ 2 ∧ 2 ≤ a_R then (0 : ℝ) else if a_R < 2 then syrRate a_R else syrRate a₀) =
      syrRate a_R := by
    simp only [show ¬ (a₀ ≤ 2 ∧ 2 ≤ a_R) from fun h => not_le.mpr haR_lt2 h.2, haR_lt2, ↓reduceIte]
  rw [hlo_simp] at hlo_ldp
  obtain ⟨X_lo, hXlo⟩ := Metric.tendsto_atTop.mp hlo_ldp ε hε
  obtain ⟨X_rel, hXrel⟩ := Metric.tendsto_atTop.mp hrel2 (1 / 2) (by norm_num)
  -- Gap for Event B: `1 / c - (a_R - 1) * log 2 > log 2 > syrRate (a_R + δ)`:
  have hB_gap : syrRate (a_R + δ) < 1 / c - (a_R - 1) * Real.log 2 := by
    have h1 : syrRate (a_R + δ) < Real.log 2 := syrRate_lt_log_two ha_add_gt1 ha_add_lt2.le
    have h2 : 2 * Real.log 2 < 1 / c := (lt_div_iff₀ hc0).mpr (by
      have := (lt_div_iff₀ (mul_pos (by norm_num) log_two_pos_syr)).mp hc_hi; linarith only [this])
    have h3 : (a_R - 1) * Real.log 2 < Real.log 2 := by nlinarith only [haR_lt2, log_two_pos_syr]
    linarith only [h1, h2, h3]
  -- Choose `m_req` large enough so all small errors are `< ε / 2` and Event B ≤ Event A bound:
  obtain ⟨m_log, hm_log⟩ := Metric.tendsto_atTop.mp (tendsto_log_linear_div_nat (A := 3) (B := 4) (by norm_num) (by norm_num)) (ε / 2) (by positivity)
  set m_req : ℕ := max (max (max m_log 4) (⌈2 / (a_R - a₀)⌉₊ + 2))
    (max (⌈1 / δ⌉₊ + 1)
      (⌈Real.log 4 / (1 / c - (a_R - 1) * Real.log 2 - syrRate (a_R + δ))⌉₊ + 1))
  obtain ⟨X_m, hXm⟩ := Filter.eventually_atTop.mp (hm_inf.eventually_ge_atTop m_req)
  refine ⟨max (max X_lo X_rel) (max X_m 4), fun X hX => ?_⟩
  have hX4 : 4 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge : m_req ≤ m X := hXm X (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
  have hm1 : 1 ≤ m X := by dsimp only [m_req] at hm_ge; omega
  have hm_pos : (0 : ℝ) < (m X : ℝ) := Nat.cast_pos.mpr hm1
  have hrelX : (2 : ℝ) ^ ((2 : ℝ) * (m X : ℝ)) / ((oddIcc X).card : ℝ) ≤ 1 / 2 := by
    have h := hXrel X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; exact h.le
  set E_grow : ℕ → Prop := fun N => (N : ℝ) * R ^ (m X) ≤ (syracuseIter (m X) N : ℝ)
  set E_int : ℕ → Prop := fun N =>
    a₀ ≤ ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ∧ ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ≤ a_R
  set E_A : ℕ → Prop := fun N => ((syracuseVals (m X) N).sum : ℝ) ≤ (a_R + δ) * (m X : ℝ)
  -- Deterministic lower inclusion `E_int ⊆ E_grow` on `oddIcc X`:
  have hlo_inc : probOddIcc X E_int ≤ probOddIcc X E_grow := by
    refine probOddIcc_mono X fun N hN hE => ?_
    have hodd : Odd N := (Finset.mem_filter.mp hN).2
    have hlb := (syracuseIter_bounds_of_odd (m X) N hodd).1
    have hS_le : ((syracuseVals (m X) N).sum : ℝ) ≤ a_R * (m X : ℝ) := (div_le_iff₀ hm_pos).mp hE.2
    have h2S_le : (2 : ℝ) ^ (syracuseVals (m X) N).sum ≤ (3 / R) ^ (m X) := by
      calc (2 : ℝ) ^ (syracuseVals (m X) N).sum = (2 : ℝ) ^ (((syracuseVals (m X) N).sum : ℕ) : ℝ) :=
            (Real.rpow_natCast 2 _).symm
        _ ≤ (2 : ℝ) ^ (a_R * (m X : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hS_le
        _ = (3 / R) ^ (m X) := by rw [Real.rpow_mul (by norm_num), h2aR, Real.rpow_natCast]
    have hratio : R ^ (m X) ≤ (3 : ℝ) ^ (m X) / (2 : ℝ) ^ (syracuseVals (m X) N).sum := by
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left h2S_le (pow_nonneg hR_pos.le (m X))
      rw [← mul_pow, mul_div_cancel₀ _ hR_pos.ne'] at hmul
      exact hmul
    have hmulN := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg N)
    linarith only [hlb, hmulN, show (N : ℝ) * R ^ (m X) = R ^ (m X) * (N : ℝ) by ring]
  -- Positivity of `probOddIcc X E_int` via witness `s_w := ⌊a_R * m X⌋₊`:
  have hEint_pos : 0 < probOddIcc X E_int := by
    set s_w : ℕ := ⌊a_R * (m X : ℝ)⌋₊
    have hfl : (s_w : ℝ) ≤ a_R * (m X : ℝ) := Nat.floor_le (by positivity)
    have hlt := Nat.lt_floor_add_one (a_R * (m X : ℝ))
    have h1m : 1 / (m X : ℝ) ≤ a_R - a₀ := by
      have hge : 2 / (a_R - a₀) ≤ (m X : ℝ) := by
        have h1 : ⌈2 / (a_R - a₀)⌉₊ ≤ m X := by
          have : ⌈2 / (a_R - a₀)⌉₊ + 2 ≤ m_req := le_trans (le_max_right _ _) (le_max_left _ _)
          omega
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
      rw [div_le_iff₀ hm_pos]; have := (div_le_iff₀ (by linarith only [ha₀_lt])).mp hge; linarith only [this]
    have hge_a0 : a₀ ≤ (s_w : ℝ) / (m X : ℝ) := by
      rw [le_div_iff₀ hm_pos]; have hmul := (div_le_iff₀ hm_pos).mp h1m; linarith only [hlt, hmul]
    have hle_aR : (s_w : ℝ) / (m X : ℝ) ≤ a_R := (div_le_iff₀ hm_pos).mpr hfl
    have hms : m X ≤ s_w := (Nat.cast_le (α := ℝ)).mp (by
      have := (le_div_iff₀ hm_pos).mp hge_a0; nlinarith only [this, ha₀_gt1, hm_pos])
    have hprob_ge : probOddIcc X (fun N => (syracuseVals (m X) N).sum = s_w) ≤ probOddIcc X E_int :=
      probOddIcc_mono X fun N _ hN => by dsimp only [E_int]; rw [hN]; exact ⟨hge_a0, hle_aR⟩
    have hmul_eq := probOddIcc_syrValSum_mul_equiv hm1 hms (by omega : 1 ≤ X)
    have hsp_pos : 0 < syrSumProb (m X) s_w := syrSumProb_pos hm1 hms
    have h2s_le : (2 : ℝ) ^ s_w / ((oddIcc X).card : ℝ) ≤ 1 / 2 := by
      have hpow : (2 : ℝ) ^ s_w ≤ (2 : ℝ) ^ ((2 : ℝ) * (m X : ℝ)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hfl, haR_lt2, hm_pos])
      exact le_trans (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)) hrelX
    have herr_le : (Nat.choose (s_w - 1) (m X - 1) : ℝ) / ((oddIcc X).card : ℝ) ≤
        (1 / 2 : ℝ) * syrSumProb (m X) s_w := by
      have hmul := mul_le_mul_of_nonneg_left h2s_le hsp_pos.le
      have hrew : syrSumProb (m X) s_w * ((2 : ℝ) ^ s_w / ((oddIcc X).card : ℝ)) =
          (Nat.choose (s_w - 1) (m X - 1) : ℝ) / ((oddIcc X).card : ℝ) := by
        unfold syrSumProb
        simp only [show m X ≠ 0 by omega, show ¬ s_w < m X by omega, ↓reduceIte, one_div, inv_pow]
        field_simp [pow_ne_zero s_w (by norm_num : (2 : ℝ) ≠ 0)]
      linarith only [hmul, hrew]
    exact lt_of_lt_of_le (show (0 : ℝ) < (1 / 2 : ℝ) * syrSumProb (m X) s_w by positivity)
      (le_trans (by linarith only [(abs_le.mp hmul_eq).1, herr_le]) hprob_ge)
  -- Lower bound on `(1 / m X) * log (probOddIcc X E_grow)`:
  have hlb_log : -syrRate a_R - ε < (1 / (m X : ℝ)) * Real.log (probOddIcc X E_grow) := by
    have hdist := hXlo X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
    rw [Real.dist_eq, abs_lt] at hdist
    have h2 : (1 / (m X : ℝ)) * Real.log (probOddIcc X E_int) ≤ (1 / (m X : ℝ)) * Real.log (probOddIcc X E_grow) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hEint_pos hlo_inc) (by positivity)
    linarith only [hdist.1, h2]
  -- Deterministic upper split `E_grow ⊆ E_A ∪ {N ≤ N_cut}` on `oddIcc X`:
  set N_cut : ℕ := ⌊2 * (2 : ℝ) ^ ((a_R - 1) * (m X : ℝ))⌋₊
  have hup_split : probOddIcc X E_grow ≤ probOddIcc X E_A + ((N_cut : ℝ) / ((oddIcc X).card : ℝ)) := by
    unfold probOddIcc; rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [← Nat.cast_add]; refine Nat.cast_le.mpr ?_
    have hsub : ((oddIcc X).filter E_grow) ⊆ ((oddIcc X).filter E_A) ∪ Finset.Icc 1 N_cut := by
      intro N hN
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc] at hN ⊢
      by_cases hA : E_A N
      · exact Or.inl ⟨hN.1, hA⟩
      · right
        have hN_ge1 : 1 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hN.1).1).1
        refine ⟨hN_ge1, ?_⟩
        have hodd : Odd N := (Finset.mem_filter.mp hN.1).2
        have hS_gt : (a_R + δ) * (m X : ℝ) < ((syracuseVals (m X) N).sum : ℝ) := by
          by_contra hle; push Not at hle; exact hA hle
        have hδm : 1 ≤ δ * (m X : ℝ) := by
          have hm_δ : 1 / δ ≤ (m X : ℝ) := by
            have h1 : ⌈1 / δ⌉₊ ≤ m X := by
              have : ⌈1 / δ⌉₊ + 1 ≤ m_req := le_trans (le_max_left _ _) (le_max_right _ _)
              omega
            exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
          have := (div_le_iff₀ hδ_pos).mp hm_δ; linarith only [this]
        have h2S_ge : 2 * (3 / R) ^ (m X) ≤ (2 : ℝ) ^ (syracuseVals (m X) N).sum := by
          have h2δ : (2 : ℝ) ≤ (2 : ℝ) ^ (δ * (m X : ℝ)) := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
              _ ≤ (2 : ℝ) ^ (δ * (m X : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδm
          calc 2 * (3 / R) ^ (m X) = 2 * (2 : ℝ) ^ (a_R * (m X : ℝ)) := by
                rw [Real.rpow_mul (by norm_num), h2aR, Real.rpow_natCast]
            _ ≤ (2 : ℝ) ^ (δ * (m X : ℝ)) * (2 : ℝ) ^ (a_R * (m X : ℝ)) :=
                mul_le_mul_of_nonneg_right h2δ (by positivity)
            _ = (2 : ℝ) ^ ((a_R + δ) * (m X : ℝ)) := by
                rw [← Real.rpow_add (by norm_num)]; congr 1; ring
            _ ≤ (2 : ℝ) ^ (((syracuseVals (m X) N).sum : ℕ) : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hS_gt.le
            _ = (2 : ℝ) ^ (syracuseVals (m X) N).sum := Real.rpow_natCast 2 _
        have hratio_le : (3 : ℝ) ^ (m X) / (2 : ℝ) ^ (syracuseVals (m X) N).sum ≤ (1 / 2 : ℝ) * R ^ (m X) := by
          rw [div_le_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left h2S_ge (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * R ^ (m X))
          have hrew : (1 / 2 : ℝ) * R ^ (m X) * (2 * (3 / R) ^ (m X)) = (3 : ℝ) ^ (m X) := by
            rw [div_pow]; field_simp [pow_ne_zero (m X) hR_pos.ne']
          linarith only [hmul, hrew]
        have hub := (syracuseIter_bounds_of_odd (m X) N hodd).2
        have hgr : (N : ℝ) * R ^ (m X) ≤ (syracuseIter (m X) N : ℝ) := hN.2
        have hmulN := mul_le_mul_of_nonneg_right hratio_le (Nat.cast_nonneg N)
        have hhalf : (1 / 2 : ℝ) * (N : ℝ) * R ^ (m X) ≤ (3 / 2 : ℝ) ^ (m X) := by
          linarith only [hgr, hub, hmulN]
        have hN_le : (N : ℝ) ≤ 2 * (2 : ℝ) ^ ((a_R - 1) * (m X : ℝ)) := by
          have h32R : (3 / 2 : ℝ) ^ (m X) = (2 : ℝ) ^ ((a_R - 1) * (m X : ℝ)) * R ^ (m X) := by
            calc (3 / 2 : ℝ) ^ (m X) = ((3 / R) / 2 * R) ^ (m X) := by
                  congr 1; field_simp [hR_pos.ne']
              _ = ((3 / R) / 2) ^ (m X) * R ^ (m X) := mul_pow _ _ _
              _ = ((2 : ℝ) ^ (a_R - 1)) ^ (m X) * R ^ (m X) := by
                  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), h2aR, Real.rpow_one]
              _ = (2 : ℝ) ^ ((a_R - 1) * (m X : ℝ)) * R ^ (m X) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          rw [h32R] at hhalf
          have hdiv := le_of_mul_le_mul_right hhalf (pow_pos hR_pos (m X))
          linarith only [hdiv]
        exact (Nat.le_floor_iff (by positivity)).mpr hN_le
    calc _ ≤ ((oddIcc X).filter E_A).card + (Finset.Icc 1 N_cut).card :=
          le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      _ = _ + N_cut := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  -- Bound Event A via `probOddIcc_syrValSum_mul_equiv` and `syrSumProb_le_exp_neg_syrRate`:
  have hEA_ub : probOddIcc X E_A ≤ (3 * (m X : ℝ) + 2) * Real.exp (-(m X : ℝ) * syrRate (a_R + δ)) := by
    let Sset : Finset ℕ := Finset.Icc (m X) ⌊(a_R + δ) * (m X : ℝ)⌋₊
    have hsum_le : probOddIcc X E_A ≤ ∑ s ∈ Sset, probOddIcc X (fun N => (syracuseVals (m X) N).sum = s) := by
      refine probOddIcc_le_sum_biUnion X E_A Sset _ (fun N hN hEA => ?_)
      have hodd : Odd N := (Finset.mem_filter.mp hN).2
      have hS_ge : m X ≤ (syracuseVals (m X) N).sum :=
        calc m X = (syracuseVals (m X) N).length := (syracuseVals_length (m X) N).symm
          _ ≤ (syracuseVals (m X) N).sum := list_length_le_sum_of_pos _ (syracuseVals_pos_of_odd hodd)
      have hS_fl : (syracuseVals (m X) N).sum ≤ ⌊(a_R + δ) * (m X : ℝ)⌋₊ :=
        (Nat.le_floor_iff (by positivity)).mpr hEA
      exact ⟨(syracuseVals (m X) N).sum, Finset.mem_Icc.mpr ⟨hS_ge, hS_fl⟩, rfl⟩
    have hterm_ub : ∀ s ∈ Sset,
        probOddIcc X (fun N => (syracuseVals (m X) N).sum = s) ≤
          (3 / 2 : ℝ) * Real.exp (-(m X : ℝ) * syrRate (a_R + δ)) := by
      intro s hs
      simp only [Sset, Finset.mem_Icc] at hs
      have hms : m X ≤ s := hs.1
      have hs_le : (s : ℝ) ≤ (a_R + δ) * (m X : ℝ) :=
        le_trans (Nat.cast_le.mpr hs.2) (Nat.floor_le (by positivity))
      have hmul_eq := (abs_le.mp (probOddIcc_syrValSum_mul_equiv hm1 hms (by omega : 1 ≤ X))).2
      have hsp_nn : 0 ≤ syrSumProb (m X) s := syrSumProb_nonneg (m X) s
      have h2s_le : (2 : ℝ) ^ s / ((oddIcc X).card : ℝ) ≤ 1 / 2 := by
        have hpow : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ ((2 : ℝ) * (m X : ℝ)) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hs_le, ha_add_lt2, hm_pos])
        exact le_trans (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)) hrelX
      have herr_le : (Nat.choose (s - 1) (m X - 1) : ℝ) / ((oddIcc X).card : ℝ) ≤
          (1 / 2 : ℝ) * syrSumProb (m X) s := by
        have hmul := mul_le_mul_of_nonneg_left h2s_le hsp_nn
        have hrew : syrSumProb (m X) s * ((2 : ℝ) ^ s / ((oddIcc X).card : ℝ)) =
            (Nat.choose (s - 1) (m X - 1) : ℝ) / ((oddIcc X).card : ℝ) := by
          unfold syrSumProb
          simp only [show m X ≠ 0 by omega, show ¬ s < m X by omega, ↓reduceIte, one_div, inv_pow]
          field_simp [pow_ne_zero s (by norm_num : (2 : ℝ) ≠ 0)]
        linarith only [hmul, hrew]
      have hrate_ge : syrRate (a_R + δ) ≤ syrRate ((s : ℝ) / (m X : ℝ)) := by
        have h1 : 1 ≤ (s : ℝ) / (m X : ℝ) := (one_le_div hm_pos).mpr (Nat.cast_le.mpr hms)
        have h2 : (s : ℝ) / (m X : ℝ) ≤ a_R + δ := (div_le_iff₀ hm_pos).mpr hs_le
        exact syrRate_strictAntiOn.antitoneOn ⟨h1, le_trans h2 ha_add_lt2.le⟩ ⟨ha_add_gt1.le, ha_add_lt2.le⟩ h2
      have hsp_ub : syrSumProb (m X) s ≤ Real.exp (-(m X : ℝ) * syrRate (a_R + δ)) :=
        le_trans (syrSumProb_le_exp_neg_syrRate hm1 hms) (Real.exp_le_exp.mpr (by nlinarith only [hrate_ge, hm_pos]))
      linarith only [hmul_eq, herr_le, hsp_ub]
    have hScard : (Sset.card : ℝ) ≤ 2 * (m X : ℝ) + 1 := by
      have h1 : Sset.card ≤ ⌊(a_R + δ) * (m X : ℝ)⌋₊ + 1 := by
        dsimp only [Sset]; rw [Nat.card_Icc]; omega
      have h2 : (Sset.card : ℝ) ≤ (⌊(a_R + δ) * (m X : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast h1
      have h3 : (⌊(a_R + δ) * (m X : ℝ)⌋₊ : ℝ) ≤ (a_R + δ) * (m X : ℝ) := Nat.floor_le (by positivity)
      nlinarith only [h2, h3, ha_add_lt2, hm_pos]
    calc probOddIcc X E_A
        ≤ ∑ _s ∈ Sset, ((3 / 2 : ℝ) * Real.exp (-(m X : ℝ) * syrRate (a_R + δ))) :=
          le_trans hsum_le (Finset.sum_le_sum hterm_ub)
      _ = (Sset.card : ℝ) * ((3 / 2 : ℝ) * Real.exp (-(m X : ℝ) * syrRate (a_R + δ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (m X : ℝ) + 1) * ((3 / 2 : ℝ) * Real.exp (-(m X : ℝ) * syrRate (a_R + δ))) :=
          mul_le_mul_of_nonneg_right hScard (by positivity)
      _ ≤ (3 * (m X : ℝ) + 2) * Real.exp (-(m X : ℝ) * syrRate (a_R + δ)) := by
          have he_pos : 0 < Real.exp (-(m X : ℝ) * syrRate (a_R + δ)) := Real.exp_pos _
          nlinarith only [he_pos]
  -- Bound Event B: `N_cut / (oddIcc X).card ≤ exp(-m X * syrRate (a_R + δ))`:
  have hEB_ub : (N_cut : ℝ) / ((oddIcc X).card : ℝ) ≤ Real.exp (-(m X : ℝ) * syrRate (a_R + δ)) := by
    have hcard_ge : (X : ℝ) / 2 ≤ ((oddIcc X).card : ℝ) := by
      rw [oddIcc_card_eq]
      have hnat : X ≤ 2 * ((X + 1) / 2) := by omega
      have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hX_lb : Real.exp ((m X : ℝ) / c) ≤ (X : ℝ) := by
      have hfl : (m X : ℝ) ≤ c * Real.log (X : ℝ) := Nat.floor_le (by
        have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega) : (1 : ℝ) ≤ (X : ℝ)); positivity)
      have hdiv : (m X : ℝ) / c ≤ Real.log (X : ℝ) := (div_le_iff₀ hc0).mpr (by linarith only [hfl])
      calc Real.exp ((m X : ℝ) / c) ≤ Real.exp (Real.log (X : ℝ)) := Real.exp_le_exp.mpr hdiv
        _ = (X : ℝ) := Real.exp_log hX_pos
    have hfl_N : (N_cut : ℝ) ≤ 2 * (2 : ℝ) ^ ((a_R - 1) * (m X : ℝ)) := Nat.floor_le (by positivity)
    have hdiv : (N_cut : ℝ) / ((oddIcc X).card : ℝ) ≤
        4 * Real.exp (-(m X : ℝ) * (1 / c - (a_R - 1) * Real.log 2)) := by
      calc (N_cut : ℝ) / ((oddIcc X).card : ℝ)
          ≤ (2 * (2 : ℝ) ^ ((a_R - 1) * (m X : ℝ))) / (Real.exp ((m X : ℝ) / c) / 2) :=
            div_le_div₀ (by positivity) hfl_N (by positivity) (le_trans (by linarith only [hX_lb]) hcard_ge)
        _ = 4 * (Real.exp (Real.log 2 * ((a_R - 1) * (m X : ℝ))) / Real.exp ((m X : ℝ) / c)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
        _ = 4 * Real.exp (-(m X : ℝ) * (1 / c - (a_R - 1) * Real.log 2)) := by
            rw [← Real.exp_sub]; congr 2; ring
    have hgap_m : Real.log 4 ≤ (m X : ℝ) * (1 / c - (a_R - 1) * Real.log 2 - syrRate (a_R + δ)) := by
      have hm_g : Real.log 4 / (1 / c - (a_R - 1) * Real.log 2 - syrRate (a_R + δ)) ≤ (m X : ℝ) := by
        have h1 : ⌈Real.log 4 / (1 / c - (a_R - 1) * Real.log 2 - syrRate (a_R + δ))⌉₊ ≤ m X := by
          have : ⌈Real.log 4 / (1 / c - (a_R - 1) * Real.log 2 - syrRate (a_R + δ))⌉₊ + 1 ≤ m_req :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          omega
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
      exact (div_le_iff₀ (by linarith only [hB_gap])).mp hm_g
    calc (N_cut : ℝ) / ((oddIcc X).card : ℝ)
        ≤ Real.exp (Real.log 4) * Real.exp (-(m X : ℝ) * (1 / c - (a_R - 1) * Real.log 2)) := by
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 4)]; exact hdiv
      _ = Real.exp (Real.log 4 + -(m X : ℝ) * (1 / c - (a_R - 1) * Real.log 2)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(m X : ℝ) * syrRate (a_R + δ)) := Real.exp_le_exp.mpr (by linarith only [hgap_m])
  -- Combine Event A + Event B and conclude upper bound:
  have htot_ub : probOddIcc X E_grow ≤ (3 * (m X : ℝ) + 4) * Real.exp (-(m X : ℝ) * syrRate (a_R + δ)) := by
    have he_pos : 0 < Real.exp (-(m X : ℝ) * syrRate (a_R + δ)) := Real.exp_pos _
    linarith only [hup_split, hEA_ub, hEB_ub, he_pos]
  have hub_log : (1 / (m X : ℝ)) * Real.log (probOddIcc X E_grow) < -syrRate a_R + ε := by
    have hlog := Real.log_le_log (lt_of_lt_of_le hEint_pos hlo_inc) htot_ub
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (m X : ℝ))
    have hrew : (1 / (m X : ℝ)) * (Real.log (3 * (m X : ℝ) + 4) + -(m X : ℝ) * syrRate (a_R + δ)) =
        Real.log (3 * (m X : ℝ) + 4) / (m X : ℝ) - syrRate (a_R + δ) := by
      field_simp [hm_pos.ne']; ring
    have hlog_lt : Real.log (3 * (m X : ℝ) + 4) / (m X : ℝ) < ε / 2 := by
      have hm_l : m_log ≤ m X := by
        have : m_log ≤ m_req := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
        omega
      have hd := hm_log (m X) hm_l
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg (by linarith only [hm_pos])) hm_pos.le)] at hd
      exact hd
    linarith only [hmul, hrew, hlog_lt, (abs_lt.mp hrate_close).1]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hlb_log], by linarith only [hub_log]⟩

end SyracuseLDP


/-!
## 3. Exact Two-Sided Moderate Deviations Principle (`4.82×` Past Terras: `0 < c < 1 / log(4/3)`)
-/

section ModerateDeviationsPastTerras

open scoped Classical

private theorem log_two_pos_mdp : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

private theorem log_four_thirds_pos_mdp : (0 : ℝ) < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)

private theorem log_four_thirds_eq_mdp : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  push_cast; ring

/-- Exact finite-truncation MGF upper bound for `syrSumProb m`:
for any `m ≥ 1`, `L : ℕ`, and `t < log 2`,
`∑ S ∈ range L, syrSumProb m S * exp (t * S) ≤ (exp t / (2 - exp t)) ^ m`. -/
private theorem sum_syrSumProb_mul_exp_le {m : ℕ} (hm : 1 ≤ m) (L : ℕ) {t : ℝ} (ht : t < Real.log 2) :
    ∑ S ∈ Finset.range L, syrSumProb m S * Real.exp (t * (S : ℝ)) ≤
      (Real.exp t / (2 - Real.exp t)) ^ m := by
  have hexp_lt2 : Real.exp t < 2 := by
    calc Real.exp t < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr ht
      _ = 2 := Real.exp_log (by norm_num)
  have h2sub_pos : 0 < 2 - Real.exp t := by linarith only [hexp_lt2]
  -- Single-step truncated geometric sum:
  set r : ℝ := Real.exp t / 2
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by dsimp only [r]; rw [div_lt_one (by norm_num)]; exact hexp_lt2
  have h1d : ∑ k : Fin L, (1 / 2 : ℝ) ^ (k.val + 1) * Real.exp (t * ((k.val + 1 : ℕ) : ℝ)) ≤
      Real.exp t / (2 - Real.exp t) := by
    have hrew : ∑ k : Fin L, (1 / 2 : ℝ) ^ (k.val + 1) * Real.exp (t * ((k.val + 1 : ℕ) : ℝ)) =
        r * ∑ k ∈ Finset.range L, r ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ (k + 1) * Real.exp (t * ((k + 1 : ℕ) : ℝ))),
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm t, Real.exp_nat_mul, ← mul_pow, pow_succ']
      dsimp only [r]; ring
    rw [hrew, geom_sum_eq hr_lt1.ne]
    have h1mr : 0 < 1 - r := by linarith only [hr_lt1]
    have hnum : (r ^ L - 1) / (r - 1) = (1 - r ^ L) / (1 - r) := by
      have : r - 1 = -(1 - r) := by ring
      have : r ^ L - 1 = -(1 - r ^ L) := by ring
      rw [‹r ^ L - 1 = _›, ‹r - 1 = _›, neg_div_neg_eq]
    rw [hnum]
    have hle1 : 1 - r ^ L ≤ 1 := by linarith only [pow_nonneg hr_pos.le L]
    calc r * ((1 - r ^ L) / (1 - r)) ≤ r * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle1 h1mr.le) hr_pos.le
      _ = Real.exp t / (2 - Real.exp t) := by dsimp only [r]; field_simp [h2sub_pos.ne']
  -- Product over `m` coordinates via `Fintype.prod_sum` (bounded above by `(exp t / (2 - exp t))^m`):
  have hprod : ∑ u : Fin m → Fin L, (1 / 2 : ℝ) ^ (∑ i : Fin m, ((u i).val + 1)) *
        Real.exp (t * ((∑ i : Fin m, ((u i).val + 1) : ℕ) : ℝ)) ≤
      (Real.exp t / (2 - Real.exp t)) ^ m := by
    have hterm : ∀ u : Fin m → Fin L,
        (1 / 2 : ℝ) ^ (∑ i : Fin m, ((u i).val + 1)) *
          Real.exp (t * ((∑ i : Fin m, ((u i).val + 1) : ℕ) : ℝ)) =
        ∏ i : Fin m, ((1 / 2 : ℝ) ^ ((u i).val + 1) * Real.exp (t * (((u i).val + 1 : ℕ) : ℝ))) := by
      intro u
      rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, ← Real.exp_sum]
      congr 2; push_cast; rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (k : Fin L) =>
      (1 / 2 : ℝ) ^ (k.val + 1) * Real.exp (t * ((k.val + 1 : ℕ) : ℝ)))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h1d m
  -- Partition `∑_{S < L}` into fiber sums over `u : Fin m → Fin L`:
  have hsum_eq : ∑ S ∈ Finset.range L, syrSumProb m S * Real.exp (t * (S : ℝ)) =
      ∑ S ∈ Finset.range L,
        ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin L => (∑ i : Fin m, ((u i).val + 1)) = S),
          (1 / 2 : ℝ) ^ (∑ i : Fin m, ((u i).val + 1)) *
            Real.exp (t * ((∑ i : Fin m, ((u i).val + 1) : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSL : S ≤ L := (Finset.mem_range.mp hS).le
    have hcongr : ∑ u ∈ Finset.univ.filter (fun u : Fin m → Fin L => (∑ i : Fin m, ((u i).val + 1)) = S),
          (1 / 2 : ℝ) ^ (∑ i : Fin m, ((u i).val + 1)) *
            Real.exp (t * ((∑ i : Fin m, ((u i).val + 1) : ℕ) : ℝ)) =
        ((Finset.univ.filter (fun u : Fin m → Fin L => (∑ i : Fin m, ((u i).val + 1)) = S)).card : ℝ) *
          ((1 / 2 : ℝ) ^ S * Real.exp (t * (S : ℝ))) := by
      have h1 : ∀ u ∈ Finset.univ.filter (fun u : Fin m → Fin L => (∑ i : Fin m, ((u i).val + 1)) = S),
          (1 / 2 : ℝ) ^ (∑ i : Fin m, ((u i).val + 1)) *
            Real.exp (t * ((∑ i : Fin m, ((u i).val + 1) : ℕ) : ℝ)) =
          (1 / 2 : ℝ) ^ S * Real.exp (t * (S : ℝ)) := by
        intro u hu; rw [(Finset.mem_filter.mp hu).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    rw [hcongr, card_pos_tuples_sum_eq S m L hSL]
    unfold syrSumProb
    simp only [show m ≠ 0 by omega, ↓reduceIte]
    split_ifs <;> ring
  rw [hsum_eq, ← Finset.sum_biUnion]
  · exact le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity) hprod
  · intro S₁ _ S₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro u h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Sharp quadratic cumulant bound near `t = 0`:
for EVERY `δ > 0`, there exists `θ ∈ (0, log 2 / 2)` such that for ALL `|t| ≤ θ`,
`exp (-t) / (2 - exp t) ≤ exp ((1 + δ) * t^2)`. -/
private theorem geom_centered_mgf_le_exp_quad {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.log 2 / 2 ∧
      ∀ t : ℝ, |t| ≤ θ → Real.exp (-t) / (2 - Real.exp t) ≤ Real.exp ((1 + δ) * t ^ 2) := by
  -- `ψ(t) = -t - log(2 - exp t)`, `ψ'(t) = 2 (exp t - 1) / (2 - exp t)`, `ψ''(t) = 2 exp t / (2 - exp t)^2`.
  have hcont_d2 : ContinuousAt (fun t : ℝ => 2 * Real.exp t / (2 - Real.exp t) ^ 2) 0 := by
    have hnum : ContinuousAt (fun t : ℝ => 2 * Real.exp t) 0 := continuousAt_const.mul Real.continuous_exp.continuousAt
    have hden : ContinuousAt (fun t : ℝ => (2 - Real.exp t) ^ 2) 0 :=
      ((continuousAt_const.sub Real.continuous_exp.continuousAt).pow 2)
    exact hnum.div hden (by norm_num)
  obtain ⟨θ₀, hθ₀_pos, hθ₀⟩ := Metric.continuousAt_iff.mp hcont_d2 (2 * δ) (by positivity)
  set θ : ℝ := min (θ₀ / 2) (Real.log 2 / 4)
  have hθ_pos : 0 < θ := lt_min (by positivity) (by linarith only [log_two_pos_mdp])
  have hθ_lt : θ < Real.log 2 / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith only [log_two_pos_mdp])
  have h2sub_pos : ∀ t ∈ Set.Icc (-θ) θ, 0 < 2 - Real.exp t := by
    intro t ht
    have hlt : t < Real.log 2 := lt_of_le_of_lt ht.2 (lt_trans hθ_lt (by linarith only [log_two_pos_mdp]))
    have : Real.exp t < 2 := by
      calc Real.exp t < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlt
        _ = 2 := Real.exp_log (by norm_num)
    linarith only [this]
  -- Define `g(t) := (1 + δ) * t^2 + t + log (2 - exp t)` so `g'(t) = 2(1+δ)t - 2(e^t - 1)/(2 - e^t)`:
  let g : ℝ → ℝ := fun t => (1 + δ) * t ^ 2 + t + Real.log (2 - Real.exp t)
  let g' : ℝ → ℝ := fun t => 2 * (1 + δ) * t - 2 * (Real.exp t - 1) / (2 - Real.exp t)
  have hderiv_g : ∀ t ∈ Set.Icc (-θ) θ, HasDerivAt g (g' t) t := by
    intro t ht
    have hp := h2sub_pos t ht
    have h1 : HasDerivAt (fun x : ℝ => (1 + δ) * x ^ 2) ((1 + δ) * (2 * t)) t := by
      simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one] using (hasDerivAt_pow 2 t).const_mul (1 + δ)
    have h2 : HasDerivAt (fun x : ℝ => 2 - Real.exp x) (-Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_sub 2
    have h3 : HasDerivAt (fun x : ℝ => Real.log (2 - Real.exp x)) ((-Real.exp t) / (2 - Real.exp t)) t :=
      h2.log hp.ne'
    refine ((h1.add (hasDerivAt_id t)).add h3).congr_deriv ?_
    dsimp only [g']; field_simp [hp.ne']; ring
  have hderiv_g' : ∀ t ∈ Set.Icc (-θ) θ,
      HasDerivAt g' (2 * (1 + δ) - 2 * Real.exp t / (2 - Real.exp t) ^ 2) t := by
    intro t ht
    have hp := h2sub_pos t ht
    have h1 : HasDerivAt (fun x : ℝ => 2 * (1 + δ) * x) (2 * (1 + δ)) t := by
      have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
      simpa only [mul_one] using hid.const_mul (2 * (1 + δ))
    have hnum : HasDerivAt (fun x : ℝ => 2 * (Real.exp x - 1)) (2 * Real.exp t) t :=
      ((Real.hasDerivAt_exp t).sub_const 1).const_mul 2
    have hden : HasDerivAt (fun x : ℝ => 2 - Real.exp x) (-Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_sub 2
    have hq := hnum.div hden hp.ne'
    refine (h1.sub hq).congr_deriv ?_
    field_simp [hp.ne']; ring
  have hd2_nonneg : ∀ t ∈ Set.Icc (-θ) θ, 0 ≤ 2 * (1 + δ) - 2 * Real.exp t / (2 - Real.exp t) ^ 2 := by
    intro t ht
    have hd : dist t 0 < θ₀ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (abs_le.mpr ht) (lt_of_le_of_lt (min_le_left _ _) (by linarith only [hθ₀_pos]))
    have hv := hθ₀ hd
    rw [Real.dist_eq, show (2 : ℝ) * Real.exp 0 / (2 - Real.exp 0) ^ 2 = 2 by norm_num] at hv
    linarith only [(abs_lt.mp hv).2]
  have hg'_mono : MonotoneOn g' (Set.Icc (-θ) θ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-θ) θ)
      (fun t ht => (hderiv_g' t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv_g' t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hderiv_g' t (interior_subset ht)).deriv]
    exact hd2_nonneg t (interior_subset ht)
  have hg'_zero : g' 0 = 0 := by dsimp only [g']; norm_num
  have hg_zero : g 0 = 0 := by dsimp only [g]; norm_num
  refine ⟨θ, hθ_pos, hθ_lt, fun t ht => ?_⟩
  have ht_mem : t ∈ Set.Icc (-θ) θ := abs_le.mp ht
  have hp := h2sub_pos t ht_mem
  have hg_nn : 0 ≤ g t := by
    rcases le_total 0 t with ht0 | ht0
    · have hmono : MonotoneOn g (Set.Icc 0 θ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
          (fun x hx => (hderiv_g x ⟨by linarith only [hx.1, hθ_pos], hx.2⟩).continuousAt.continuousWithinAt)
          (fun x hx => (hderiv_g x ⟨by linarith only [(interior_subset hx).1, hθ_pos], (interior_subset hx).2⟩).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        have hxm : x ∈ Set.Icc (-θ) θ := ⟨by linarith only [(interior_subset hx).1, hθ_pos], (interior_subset hx).2⟩
        rw [(hderiv_g x hxm).deriv, ← hg'_zero]
        exact hg'_mono ⟨by linarith only [hθ_pos], hθ_pos.le⟩ hxm (interior_subset hx).1
      rw [← hg_zero]
      exact hmono ⟨le_rfl, hθ_pos.le⟩ ⟨ht0, ht_mem.2⟩ ht0
    · have hanti : AntitoneOn g (Set.Icc (-θ) 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (-θ) 0)
          (fun x hx => (hderiv_g x ⟨hx.1, by linarith only [hx.2, hθ_pos]⟩).continuousAt.continuousWithinAt)
          (fun x hx => (hderiv_g x ⟨(interior_subset hx).1, by linarith only [(interior_subset hx).2, hθ_pos]⟩).differentiableAt.differentiableWithinAt) ?_
        intro x hx
        have hxm : x ∈ Set.Icc (-θ) θ := ⟨(interior_subset hx).1, by linarith only [(interior_subset hx).2, hθ_pos]⟩
        rw [(hderiv_g x hxm).deriv, ← hg'_zero]
        exact hg'_mono hxm ⟨by linarith only [hθ_pos], hθ_pos.le⟩ (interior_subset hx).2
      rw [← hg_zero]
      exact hanti ⟨ht_mem.1, ht0⟩ ⟨by linarith only [hθ_pos], le_rfl⟩ ht0
  have hexp_ge : 1 ≤ Real.exp (g t) := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr hg_nn
  have hg_exp : Real.exp (g t) = Real.exp ((1 + δ) * t ^ 2) * Real.exp t * (2 - Real.exp t) := by
    dsimp only [g]; rw [Real.exp_add, Real.exp_add, Real.exp_log hp]
  rw [hg_exp] at hexp_ge
  rw [div_le_iff₀ hp, Real.exp_neg]
  have he_pos : 0 < Real.exp t := Real.exp_pos t
  have hmul := mul_le_mul_of_nonneg_left hexp_ge (inv_nonneg.mpr he_pos.le)
  have hrew : (Real.exp t)⁻¹ * (Real.exp ((1 + δ) * t ^ 2) * Real.exp t * (2 - Real.exp t)) =
      Real.exp ((1 + δ) * t ^ 2) * (2 - Real.exp t) := by
    field_simp [he_pos.ne']
  linarith only [hmul, hrew]

/-- **Sharp-Variance Two-Sided Exponential Tail Upper Bounds for `syrSumLaw` (Prefactor `1`)**:
For EVERY `δ > 0`, there exists `θ > 0` such that for ALL `m ≥ 1` and ALL `0 ≤ u ≤ θ * √(2 * m)`:
1. `syrSumLaw m (fun S => 2 * m + u * √(2 * m) ≤ S) ≤ exp (-u^2 / (2 * (1 + δ)))`,
2. `syrSumLaw m (fun S => S ≤ 2 * m - u * √(2 * m)) ≤ exp (-u^2 / (2 * (1 + δ)))`. -/
private theorem syrSumLaw_sharp_upper_tails {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ {u : ℝ}, 0 ≤ u → u ≤ θ * Real.sqrt (2 * (m : ℝ)) →
        syrSumLaw m (fun S => 2 * (m : ℝ) + u * Real.sqrt (2 * (m : ℝ)) ≤ (S : ℝ)) ≤
          Real.exp (-u ^ 2 / (2 * (1 + δ))) ∧
        syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ))) ≤
          Real.exp (-u ^ 2 / (2 * (1 + δ))) := by
  obtain ⟨θ, hθ_pos, hθ_lt, hmgf⟩ := geom_centered_mgf_le_exp_quad hδ
  refine ⟨θ, hθ_pos, fun {m} hm {u} hu0 hu_le => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrt_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (2 * (m : ℝ)) ^ 2 = 2 * (m : ℝ) := Real.sq_sqrt (by positivity)
  set t : ℝ := u / ((1 + δ) * Real.sqrt (2 * (m : ℝ)))
  have ht_nn : 0 ≤ t := by positivity
  have ht_le : t ≤ θ := by
    dsimp only [t]; rw [div_le_iff₀ (by positivity)]
    have hrew : θ * ((1 + δ) * Real.sqrt (2 * (m : ℝ))) =
        θ * Real.sqrt (2 * (m : ℝ)) + δ * (θ * Real.sqrt (2 * (m : ℝ))) := by ring
    have hpos_term : 0 < δ * (θ * Real.sqrt (2 * (m : ℝ))) := by positivity
    linarith only [hu_le, hrew, hpos_term]
  have ht_lt_log2 : t < Real.log 2 := lt_of_le_of_lt ht_le (lt_trans hθ_lt (by linarith only [log_two_pos_mdp]))
  have hquad_id : -t * (u * Real.sqrt (2 * (m : ℝ))) + (m : ℝ) * ((1 + δ) * t ^ 2) =
      -u ^ 2 / (2 * (1 + δ)) := by
    dsimp only [t]
    rw [div_pow, mul_pow, hsq]
    field_simp [(show (1 + δ) ≠ 0 by linarith only [hδ]), hrt_pos.ne', hm_pos.ne']
    ring
  constructor
  · -- Upper tail `S ≥ 2 m + u √(2 m)` via positive tilt `t`:
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨L, rfl⟩
    unfold syrSumLawTrunc
    have hmarkov : ∑ S ∈ (Finset.range L).filter (fun S : ℕ => 2 * (m : ℝ) + u * Real.sqrt (2 * (m : ℝ)) ≤ (S : ℝ)),
          syrSumProb m S ≤
        Real.exp (-t * (2 * (m : ℝ) + u * Real.sqrt (2 * (m : ℝ)))) *
          ∑ S ∈ Finset.range L, syrSumProb m S * Real.exp (t * (S : ℝ)) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun S hS => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ =>
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (syrSumProb_nonneg m S) (Real.exp_pos _).le))
      have hge := (Finset.mem_filter.mp hS).2
      have h1 : 1 ≤ Real.exp (-t * (2 * (m : ℝ) + u * Real.sqrt (2 * (m : ℝ)))) * Real.exp (t * (S : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith only [hge, ht_nn])
      calc syrSumProb m S = syrSumProb m S * 1 := (mul_one _).symm
        _ ≤ syrSumProb m S * (Real.exp (-t * (2 * (m : ℝ) + u * Real.sqrt (2 * (m : ℝ)))) * Real.exp (t * (S : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (syrSumProb_nonneg m S)
        _ = Real.exp (-t * (2 * (m : ℝ) + u * Real.sqrt (2 * (m : ℝ)))) * (syrSumProb m S * Real.exp (t * (S : ℝ))) := by ring
    have hmgf_t := hmgf t (by rw [abs_of_nonneg ht_nn]; exact ht_le)
    have h2sub_pos : 0 < 2 - Real.exp t := by
      have : Real.exp t < 2 := by calc Real.exp t < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr ht_lt_log2
        _ = 2 := Real.exp_log (by norm_num)
      linarith only [this]
    calc _ ≤ Real.exp (-t * (2 * (m : ℝ) + u * Real.sqrt (2 * (m : ℝ)))) * (Real.exp t / (2 - Real.exp t)) ^ m :=
          le_trans hmarkov (mul_le_mul_of_nonneg_left (sum_syrSumProb_mul_exp_le hm L ht_lt_log2) (Real.exp_pos _).le)
      _ = Real.exp (-t * (u * Real.sqrt (2 * (m : ℝ)))) * (Real.exp (-t) / (2 - Real.exp t)) ^ m := by
          have hsplit : Real.exp (-t * (2 * (m : ℝ) + u * Real.sqrt (2 * (m : ℝ)))) =
              Real.exp (-t * (u * Real.sqrt (2 * (m : ℝ)))) * (Real.exp (-2 * t)) ^ m := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          rw [hsplit, mul_assoc, ← mul_pow]
          congr 2; rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-t * (u * Real.sqrt (2 * (m : ℝ)))) * (Real.exp ((1 + δ) * t ^ 2)) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmgf_t m) (Real.exp_pos _).le
      _ = Real.exp (-u ^ 2 / (2 * (1 + δ))) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, hquad_id]
  · -- Lower tail `S ≤ 2 m - u √(2 m)` via negative tilt `-t`:
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨L, rfl⟩
    unfold syrSumLawTrunc
    have hneg_lt : -t < Real.log 2 := lt_of_le_of_lt (by linarith only [ht_nn]) log_two_pos_mdp
    have hmarkov : ∑ S ∈ (Finset.range L).filter (fun S : ℕ => (S : ℝ) ≤ 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ))),
          syrSumProb m S ≤
        Real.exp (t * (2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ)))) *
          ∑ S ∈ Finset.range L, syrSumProb m S * Real.exp (-t * (S : ℝ)) := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun S hS => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S _ _ =>
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (syrSumProb_nonneg m S) (Real.exp_pos _).le))
      have hle := (Finset.mem_filter.mp hS).2
      have h1 : 1 ≤ Real.exp (t * (2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ)))) * Real.exp (-t * (S : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith only [hle, ht_nn])
      calc syrSumProb m S = syrSumProb m S * 1 := (mul_one _).symm
        _ ≤ syrSumProb m S * (Real.exp (t * (2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ)))) * Real.exp (-t * (S : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (syrSumProb_nonneg m S)
        _ = Real.exp (t * (2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ)))) * (syrSumProb m S * Real.exp (-t * (S : ℝ))) := by ring
    have hmgf_nt := hmgf (-t) (by rw [abs_neg, abs_of_nonneg ht_nn]; exact ht_le)
    rw [neg_neg, neg_sq] at hmgf_nt
    have h2sub_pos : 0 < 2 - Real.exp (-t) := by
      have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht_nn])
      linarith only [this]
    calc _ ≤ Real.exp (t * (2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ)))) * (Real.exp (-t) / (2 - Real.exp (-t))) ^ m :=
          le_trans hmarkov (mul_le_mul_of_nonneg_left (sum_syrSumProb_mul_exp_le hm L hneg_lt) (Real.exp_pos _).le)
      _ = Real.exp (-t * (u * Real.sqrt (2 * (m : ℝ)))) * (Real.exp t / (2 - Real.exp (-t))) ^ m := by
          have hsplit : Real.exp (t * (2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ)))) =
              Real.exp (-t * (u * Real.sqrt (2 * (m : ℝ)))) * (Real.exp (2 * t)) ^ m := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          rw [hsplit, mul_assoc, ← mul_pow]
          congr 2; rw [mul_div_assoc', ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-t * (u * Real.sqrt (2 * (m : ℝ)))) * (Real.exp ((1 + δ) * t ^ 2)) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmgf_nt m) (Real.exp_pos _).le
      _ = Real.exp (-u ^ 2 / (2 * (1 + δ))) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, hquad_id]

/-- Exact one-step ratio identity for `syrSumProb`:
`syrSumProb m (S + 1) = (S / (2 * (S - m + 1))) * syrSumProb m S` for `1 ≤ m ≤ S`. -/
private theorem syrSumProb_step_ratio_mdp {m S : ℕ} (hm : 1 ≤ m) (hmS : m ≤ S) :
    syrSumProb m (S + 1) = ((S : ℝ) / (2 * ((S - m + 1 : ℕ) : ℝ))) * syrSumProb m S := by
  unfold syrSumProb
  simp only [show m ≠ 0 by omega, show ¬ (S + 1 < m) by omega, show ¬ (S < m) by omega, ↓reduceIte]
  have hnat : Nat.choose S (m - 1) * (S - m + 1) = S * Nat.choose (S - 1) (m - 1) := by
    set n := S - 1
    set r := S - m
    have hn1 : n + 1 = S := Nat.sub_add_cancel (by omega)
    have hnr : n - r = m - 1 := by omega
    have hr1 : r + 1 = S - m + 1 := by omega
    have hch1 : Nat.choose (n + 1) (n - r) = Nat.choose (n + 1) (r + 1) := by
      have hs := Nat.choose_symm (n := n + 1) (k := r + 1) (by omega)
      have hsub : n + 1 - (r + 1) = n - r := by omega
      rwa [hsub] at hs
    have hch2 : Nat.choose n (n - r) = Nat.choose n r := Nat.choose_symm (n := n) (k := r) (by omega)
    have hmul := Nat.add_one_mul_choose_eq n r
    rw [← hn1, ← hnr, ← hr1, hch1, hch2]
    linarith [Nat.add_sub_cancel n 1]
  have hcast : ((Nat.choose S (m - 1) : ℕ) : ℝ) * ((S - m + 1 : ℕ) : ℝ) =
      (S : ℝ) * ((Nat.choose (S - 1) (m - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hsub : S + 1 - 1 = S := by omega
  rw [hsub, pow_succ]
  have hne : ((S - m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]; nlinarith only [hcast]

/-- Elementary 4-line exponential lower bound for `1 - x`:
for `γ > 0` and `0 ≤ x ≤ γ / (1 + γ)`, `exp (-(1 + γ) * x) ≤ 1 - x`. -/
private theorem exp_neg_one_add_le_one_sub {γ x : ℝ} (hγ : 0 < γ) (hx0 : 0 ≤ x) (hx : x ≤ γ / (1 + γ)) :
    Real.exp (-(1 + γ) * x) ≤ 1 - x := by
  have h1γ : 0 < 1 + γ := by linarith only [hγ]
  have h1mx : 0 ≤ 1 - x := by
    have : γ / (1 + γ) < 1 := (div_lt_one h1γ).mpr (by linarith only)
    linarith only [hx, this]
  have hquad : 1 ≤ (1 - x) * (1 + (1 + γ) * x) := by
    have hx_le : (1 + γ) * x ≤ γ := by have := (le_div_iff₀ h1γ).mp hx; linarith only [this]
    have : 0 ≤ x * (γ - (1 + γ) * x) := mul_nonneg hx0 (by linarith only [hx_le])
    nlinarith only [this]
  have hexp : 1 ≤ (1 - x) * Real.exp ((1 + γ) * x) :=
    le_trans hquad (mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp ((1 + γ) * x)]) h1mx)
  have hpos : 0 < Real.exp ((1 + γ) * x) := Real.exp_pos _
  rw [show -(1 + γ) * x = -((1 + γ) * x) by ring, Real.exp_neg]
  have hmul := mul_le_mul_of_nonneg_right hexp (inv_nonneg.mpr hpos.le)
  rw [one_mul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one] at hmul
  exact hmul

/-- **Sharp-Variance Two-Sided Tail Lower Bounds for `syrSumLaw` (Uniform across ALL `1 ≤ u ≤ θ √(2 m)`)**:
For EVERY `δ ∈ (0, 1 / 2)`, there exist `θ > 0` and `m₀ ≥ 17` such that for ALL `m ≥ m₀` and
ALL `1 ≤ u ≤ θ * √(2 * m)`:
1. `(exp (-1) / (4 * (u + 1))) * exp (-(1 + δ) * (u + 2)^2 / 2) ≤ syrSumLaw m (S ≥ 2 m + u √(2 m))`,
2. `(exp (-1) / (4 * (u + 1))) * exp (-(1 + δ) * (u + 2)^2 / 2) ≤ syrSumLaw m (S ≤ 2 m - u √(2 m))`. -/
private theorem syrSumLaw_sharp_lower_tails {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ m₀ : ℕ, 17 ≤ m₀ ∧
      ∀ {m : ℕ}, m₀ ≤ m → ∀ {u : ℝ}, 1 ≤ u → u ≤ θ * Real.sqrt (2 * (m : ℝ)) →
        (Real.exp (-1) / (4 * (u + 1))) * Real.exp (-(1 + δ) * (u + 2) ^ 2 / 2) ≤
          syrSumLaw m (fun S => 2 * (m : ℝ) + u * Real.sqrt (2 * (m : ℝ)) ≤ (S : ℝ)) ∧
        (Real.exp (-1) / (4 * (u + 1))) * Real.exp (-(1 + δ) * (u + 2) ^ 2 / 2) ≤
          syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ))) := by
  set θ : ℝ := min (1 / 32) (δ / 16)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have h4θ_le_δ4 : 4 * θ ≤ δ / 4 := by have : θ ≤ δ / 16 := min_le_right _ _; linarith only [this]
  have h4θ_le_18 : 4 * θ ≤ 1 / 8 := by have : θ ≤ 1 / 32 := min_le_left _ _; linarith only [this]
  set m₀ : ℕ := max 64 (max (⌈16 / δ⌉₊ + 1) (⌈8 / θ ^ 2⌉₊ + 16))
  refine ⟨θ, hθ_pos, m₀, by dsimp only [m₀]; omega, fun {m} hm {u} hu1 hu_le => ?_⟩
  have hm17 : 17 ≤ m := by dsimp only [m₀] at hm; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrt2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  -- Central mass `syrSumProb m (2 * m) ≥ exp(-1) / (4 * √m)` from `TaoSumCondMixing.syrSumProb_ge_of_window`:
  have hcent : Real.exp (-1) / (4 * Real.sqrt (m : ℝ)) ≤ syrSumProb m (2 * m) := by
    have h := syrSumProb_ge_of_window (C := 0) le_rfl (n := m) (S := 2 * m)
      (by norm_num; exact_mod_cast hm17) (by simp)
    simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_sub] using h
  -- Define window `[k₀, k₀ + W)` of width `W = ⌈√(2 m) / (u + 1)⌉₊`:
  set k₀ : ℕ := ⌈u * Real.sqrt (2 * (m : ℝ))⌉₊
  set W : ℕ := ⌈Real.sqrt (2 * (m : ℝ)) / (u + 1)⌉₊
  have hW_ge : Real.sqrt (2 * (m : ℝ)) / (u + 1) ≤ (W : ℝ) := Nat.le_ceil _
  have hk₀_le : (k₀ : ℝ) ≤ u * Real.sqrt (2 * (m : ℝ)) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hW_le : (W : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) / (u + 1) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  set k_max : ℕ := k₀ + W
  have hrt2m_ge5 : 5 ≤ Real.sqrt (2 * (m : ℝ)) := by
    have hm64 : (64 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 64 ≤ m by dsimp only [m₀] at hm; omega)
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_le_sqrt (by linarith only [hm64])
  have hkmax_le_u2 : (k_max : ℝ) + 3 ≤ (u + 2) * Real.sqrt (2 * (m : ℝ)) := by
    have hdiv1 : Real.sqrt (2 * (m : ℝ)) / (u + 1) ≤ Real.sqrt (2 * (m : ℝ)) := by
      rw [div_le_iff₀ (by linarith only [hu1])]; nlinarith only [hu1, hrt2m_pos]
    dsimp only [k_max]; push_cast; nlinarith only [hk₀_le, hW_le, hdiv1, hrt2m_ge5]
  have hkmax_le_4θm : (k_max : ℝ) ≤ 4 * θ * (m : ℝ) := by
    have h8θ : 8 / θ ^ 2 ≤ (m : ℝ) := by
      have h1 : ⌈8 / θ ^ 2⌉₊ ≤ m := by
        have : ⌈8 / θ ^ 2⌉₊ + 16 ≤ m₀ := le_trans (le_max_right _ _) (le_max_right _ _)
        omega
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
    have hrt_le_θm : 2 * Real.sqrt (2 * (m : ℝ)) ≤ 2 * θ * (m : ℝ) := by
      have hsq : (2 * Real.sqrt (2 * (m : ℝ))) ^ 2 ≤ (2 * θ * (m : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow]
        have hmul : 8 ≤ θ ^ 2 * (m : ℝ) := by have := (div_le_iff₀ (sq_pos_of_pos hθ_pos)).mp h8θ; linarith only [this]
        nlinarith only [hmul, hm_pos]
      have hpos_r : 0 < 2 * θ * (m : ℝ) := by positivity
      nlinarith only [hsq, hrt2m_pos, hpos_r]
    have h2m : Real.sqrt (2 * (m : ℝ)) * Real.sqrt (2 * (m : ℝ)) = 2 * (m : ℝ) := Real.mul_self_sqrt (by positivity)
    have hu_rt : u * Real.sqrt (2 * (m : ℝ)) ≤ 2 * θ * (m : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hu_le hrt2m_pos.le
      rw [mul_assoc, h2m] at h; linarith only [h]
    nlinarith only [hkmax_le_u2, hu_rt, hrt_le_θm]
  have hkmax_le_δ4m : (k_max : ℝ) ≤ (δ / 4) * (m : ℝ) := by nlinarith only [hkmax_le_4θm, h4θ_le_δ4, hm_pos]
  have hkmax_le_m8 : k_max ≤ m / 2 := by
    have h1 : (k_max : ℝ) ≤ (1 / 8 : ℝ) * (m : ℝ) := by nlinarith only [hkmax_le_4θm, h4θ_le_18, hm_pos]
    have h2 : (k_max : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by
      have : (m : ℝ) / 2 - 1 ≤ ((m / 2 : ℕ) : ℝ) := by
        have hnat : m ≤ 2 * (m / 2) + 1 := by omega
        have hR : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
        linarith only [hR]
      have hm64 : (64 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 64 ≤ m by dsimp only [m₀] at hm; omega)
      linarith only [h1, this, hm64]
    exact Nat.cast_le.mp h2
  have h16δ : 16 / δ ≤ (m : ℝ) := by
    have h1 : ⌈16 / δ⌉₊ ≤ m := by
      have : ⌈16 / δ⌉₊ + 1 ≤ m₀ := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have hquad_kmax : (k_max : ℝ) * ((k_max : ℝ) + 3) / (4 * (m : ℝ)) ≤ (u + 2) ^ 2 / 2 := by
    have hsq : ((k_max : ℝ) + 3) ^ 2 ≤ ((u + 2) * Real.sqrt (2 * (m : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hkmax_le_u2 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hsq, Nat.cast_nonneg (α := ℝ) k_max]
  -- Inductive lower bound on `syrSumProb m (2 * m + k)` for `k ≤ k_max`:
  have hright_ind : ∀ k : ℕ, k ≤ k_max →
      syrSumProb m (2 * m) * Real.exp (-(1 + δ) * ((k : ℝ) * ((k : ℝ) + 3)) / (4 * (m : ℝ))) ≤
        syrSumProb m (2 * m + k) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hstep := syrSumProb_step_ratio_mdp (m := m) (S := 2 * m + k) (by omega) (by omega)
        rw [show 2 * m + k + 1 = 2 * m + (k + 1) by omega] at hstep
        have hsub : 2 * m + k - m + 1 = m + k + 1 := by omega
        rw [hsub] at hstep
        have hratio_ge : 1 - ((k : ℝ) + 2) / (2 * (m : ℝ)) ≤
            ((2 * m + k : ℕ) : ℝ) / (2 * ((m + k + 1 : ℕ) : ℝ)) := by
          have h1 : ((2 * m + k : ℕ) : ℝ) / (2 * ((m + k + 1 : ℕ) : ℝ)) =
              1 - ((k : ℝ) + 2) / (2 * ((m : ℝ) + (k : ℝ) + 1)) := by
            push_cast; field_simp [(show (m : ℝ) + (k : ℝ) + 1 ≠ 0 by positivity)]; ring
          rw [h1]
          have hden : 2 * (m : ℝ) ≤ 2 * ((m : ℝ) + (k : ℝ) + 1) := by linarith only [Nat.cast_nonneg (α := ℝ) k]
          have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (k : ℝ) + 2) (by positivity) hden
          linarith only [hdiv]
        have hx_le : ((k : ℝ) + 2) / (2 * (m : ℝ)) ≤ (δ / 2) / (1 + δ / 2) := by
          have hk_le : (k : ℝ) ≤ (δ / 4) * (m : ℝ) := le_trans (Nat.cast_le.mpr (by omega)) hkmax_le_δ4m
          have h2_le : (2 : ℝ) ≤ (δ / 8) * (m : ℝ) := by
            have := (div_le_iff₀ hδ0).mp h16δ; linarith only [this]
          have h1 : ((k : ℝ) + 2) / (2 * (m : ℝ)) ≤ (3 / 16 : ℝ) * δ := by
            rw [div_le_iff₀ (by positivity)]; linarith only [hk_le, h2_le]
          have h2 : (3 / 16 : ℝ) * δ ≤ (δ / 2) / (1 + δ / 2) := by
            rw [le_div_iff₀ (by linarith only [hδ0])]; nlinarith only [hδ0, hδ1]
          linarith only [h1, h2]
        have hexp_step : Real.exp (-(1 + δ) * ((k : ℝ) + 2) / (2 * (m : ℝ))) ≤
            ((2 * m + k : ℕ) : ℝ) / (2 * ((m + k + 1 : ℕ) : ℝ)) := by
          have h1 := exp_neg_one_add_le_one_sub (γ := δ / 2) (by positivity) (by positivity) hx_le
          have h2 : Real.exp (-(1 + δ) * ((k : ℝ) + 2) / (2 * (m : ℝ))) ≤
              Real.exp (-(1 + δ / 2) * (((k : ℝ) + 2) / (2 * (m : ℝ)))) := by
            apply Real.exp_le_exp.mpr
            rw [show -(1 + δ) * ((k : ℝ) + 2) / (2 * (m : ℝ)) = -(1 + δ) * (((k : ℝ) + 2) / (2 * (m : ℝ))) by ring]
            have hnn : 0 ≤ ((k : ℝ) + 2) / (2 * (m : ℝ)) := by positivity
            nlinarith only [hδ0, hnn]
          exact le_trans h2 (le_trans h1 hratio_ge)
        rw [hstep]
        calc syrSumProb m (2 * m) * Real.exp (-(1 + δ) * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 3)) / (4 * (m : ℝ)))
            = Real.exp (-(1 + δ) * ((k : ℝ) + 2) / (2 * (m : ℝ))) *
                (syrSumProb m (2 * m) * Real.exp (-(1 + δ) * ((k : ℝ) * ((k : ℝ) + 3)) / (4 * (m : ℝ)))) := by
              conv_rhs => rw [mul_left_comm, ← Real.exp_add]
              congr 2; push_cast; field_simp [hm_pos.ne']; ring
          _ ≤ ((2 * m + k : ℕ) : ℝ) / (2 * ((m + k + 1 : ℕ) : ℝ)) * syrSumProb m (2 * m + k) :=
              mul_le_mul hexp_step hih (mul_nonneg (syrSumProb_nonneg _ _) (Real.exp_pos _).le) (by positivity)
  -- Inductive lower bound on `syrSumProb m (2 * m - k)` for `k ≤ k_max`:
  have hleft_ind : ∀ k : ℕ, k ≤ k_max →
      syrSumProb m (2 * m) * Real.exp (-(1 + δ) * ((k : ℝ) * ((k : ℝ) + 1)) / (4 * (m : ℝ))) ≤
        syrSumProb m (2 * m - k) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hS_ge_m : m ≤ 2 * m - (k + 1) := by omega
        have hstep := syrSumProb_step_ratio_mdp (m := m) (S := 2 * m - (k + 1)) (by omega) hS_ge_m
        have hS1 : 2 * m - (k + 1) + 1 = 2 * m - k := by omega
        have hSm1 : 2 * m - (k + 1) - m + 1 = m - k := by omega
        rw [hS1, hSm1] at hstep
        have h2mk_pos : (0 : ℝ) < ((2 * m - (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hinv_eq : syrSumProb m (2 * m - (k + 1)) =
            (2 * ((m - k : ℕ) : ℝ) / ((2 * m - (k + 1) : ℕ) : ℝ)) * syrSumProb m (2 * m - k) := by
          have hmk_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [hstep]; field_simp [h2mk_pos.ne', hmk_pos.ne']
        have hratio_ge : 1 - (1 + δ / 4) * ((k : ℝ) + 1) / (2 * (m : ℝ)) ≤
            2 * ((m - k : ℕ) : ℝ) / ((2 * m - (k + 1) : ℕ) : ℝ) := by
          have hk_le_δ : ((k : ℝ) + 1) ≤ (δ / 4) * (m : ℝ) := by
            have : (k + 1 : ℕ) ≤ k_max := hk
            have hR : ((k + 1 : ℕ) : ℝ) ≤ (k_max : ℝ) := Nat.cast_le.mpr this
            push_cast at hR; linarith only [hR, hkmax_le_δ4m]
          have hden_ge : 2 * (m : ℝ) ≤ (1 + δ / 4) * ((2 * m - (k + 1) : ℕ) : ℝ) := by
            have hcast : ((2 * m - (k + 1) : ℕ) : ℝ) = 2 * (m : ℝ) - ((k : ℝ) + 1) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [hcast]; nlinarith only [hk_le_δ, hδ0, hδ1, hm_pos]
          have h1 : 1 - ((k : ℝ) + 1) / ((2 * m - (k + 1) : ℕ) : ℝ) ≤
              2 * ((m - k : ℕ) : ℝ) / ((2 * m - (k + 1) : ℕ) : ℝ) := by
            rw [sub_div' h2mk_pos.ne', div_le_div_iff_of_pos_right h2mk_pos]
            have hcast1 : ((2 * m - (k + 1) : ℕ) : ℝ) = 2 * (m : ℝ) - ((k : ℝ) + 1) := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            have hcast2 : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := by rw [Nat.cast_sub (by omega)]
            rw [hcast1, hcast2]; linarith only
          have h2 : ((k : ℝ) + 1) / ((2 * m - (k + 1) : ℕ) : ℝ) ≤
              (1 + δ / 4) * ((k : ℝ) + 1) / (2 * (m : ℝ)) := by
            rw [div_le_div_iff₀ h2mk_pos (by positivity)]
            have hmul := mul_le_mul_of_nonneg_left hden_ge (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
            linarith only [hmul]
          linarith only [h1, h2]
        have hx_le : (1 + δ / 4) * ((k : ℝ) + 1) / (2 * (m : ℝ)) ≤ (δ / 4) / (1 + δ / 4) := by
          have hk_le_δ : ((k : ℝ) + 1) ≤ (δ / 4) * (m : ℝ) := by
            have hR : ((k + 1 : ℕ) : ℝ) ≤ (k_max : ℝ) := Nat.cast_le.mpr hk
            push_cast at hR; linarith only [hR, hkmax_le_δ4m]
          have h1 : (1 + δ / 4) * ((k : ℝ) + 1) / (2 * (m : ℝ)) ≤ (1 + δ / 4) * (δ / 8) := by
            rw [div_le_iff₀ (by positivity)]; nlinarith only [hk_le_δ, hδ0]
          have h2 : (1 + δ / 4) * (δ / 8) ≤ (δ / 4) / (1 + δ / 4) := by
            rw [le_div_iff₀ (by linarith only [hδ0])]
            have hsq2 : (1 + δ / 4) * (1 + δ / 4) ≤ 2 := by nlinarith only [hδ0, hδ1]
            have hrew : (1 + δ / 4) * (δ / 8) * (1 + δ / 4) = ((1 + δ / 4) * (1 + δ / 4)) * (δ / 8) := by ring
            nlinarith only [hsq2, hrew, hδ0]
          linarith only [h1, h2]
        have hexp_step : Real.exp (-(1 + δ) * ((k : ℝ) + 1) / (2 * (m : ℝ))) ≤
            2 * ((m - k : ℕ) : ℝ) / ((2 * m - (k + 1) : ℕ) : ℝ) := by
          have h1 := exp_neg_one_add_le_one_sub (γ := δ / 4) (by positivity) (by positivity) hx_le
          have h2 : Real.exp (-(1 + δ) * ((k : ℝ) + 1) / (2 * (m : ℝ))) ≤
              Real.exp (-(1 + δ / 4) * ((1 + δ / 4) * ((k : ℝ) + 1) / (2 * (m : ℝ)))) := by
            apply Real.exp_le_exp.mpr
            have hsq_le : (1 + δ / 4) * (1 + δ / 4) ≤ 1 + δ := by nlinarith only [hδ0, hδ1]
            have hnn : 0 ≤ ((k : ℝ) + 1) / (2 * (m : ℝ)) := by positivity
            have hrew1 : -(1 + δ) * ((k : ℝ) + 1) / (2 * (m : ℝ)) = -(1 + δ) * (((k : ℝ) + 1) / (2 * (m : ℝ))) := by ring
            have hrew2 : -(1 + δ / 4) * ((1 + δ / 4) * ((k : ℝ) + 1) / (2 * (m : ℝ))) =
                -((1 + δ / 4) * (1 + δ / 4)) * (((k : ℝ) + 1) / (2 * (m : ℝ))) := by ring
            rw [hrew1, hrew2]; nlinarith only [hsq_le, hnn]
          exact le_trans h2 (le_trans h1 hratio_ge)
        rw [hinv_eq]
        calc syrSumProb m (2 * m) * Real.exp (-(1 + δ) * (((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) / (4 * (m : ℝ)))
            = Real.exp (-(1 + δ) * ((k : ℝ) + 1) / (2 * (m : ℝ))) *
                (syrSumProb m (2 * m) * Real.exp (-(1 + δ) * ((k : ℝ) * ((k : ℝ) + 1)) / (4 * (m : ℝ)))) := by
              conv_rhs => rw [mul_left_comm, ← Real.exp_add]
              congr 2; push_cast; field_simp [hm_pos.ne']; ring
          _ ≤ 2 * ((m - k : ℕ) : ℝ) / ((2 * m - (k + 1) : ℕ) : ℝ) * syrSumProb m (2 * m - k) :=
              mul_le_mul hexp_step hih (mul_nonneg (syrSumProb_nonneg _ _) (Real.exp_pos _).le) (by positivity)
  -- Sum over `W` terms on BOTH sides:
  have hW_div : Real.exp (-1) / (4 * (u + 1)) ≤ (W : ℝ) * (Real.exp (-1) / (4 * Real.sqrt (m : ℝ))) := by
    have hrt2_ge1 : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hrt_mul : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) := Real.sqrt_mul (by norm_num) (m : ℝ)
    have h1 : Real.sqrt (m : ℝ) / (u + 1) ≤ (W : ℝ) := by
      calc Real.sqrt (m : ℝ) / (u + 1) ≤ Real.sqrt (2 * (m : ℝ)) / (u + 1) := by
            rw [hrt_mul]; exact div_le_div_of_nonneg_right (by nlinarith only [hrt2_ge1, hrtm_pos]) (by positivity)
        _ ≤ (W : ℝ) := hW_ge
    calc Real.exp (-1) / (4 * (u + 1)) = (Real.sqrt (m : ℝ) / (u + 1)) * (Real.exp (-1) / (4 * Real.sqrt (m : ℝ))) := by
          field_simp [hrtm_pos.ne', (show u + 1 ≠ 0 by linarith only [hu1])]
      _ ≤ (W : ℝ) * (Real.exp (-1) / (4 * Real.sqrt (m : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  constructor
  · -- Right tail `2 m + u √(2 m) ≤ S`:
    refine le_trans ?_ (syrSumLawTrunc_le_syrSumLaw m _ (2 * m + k_max + 1))
    unfold syrSumLawTrunc
    have hsub : (Finset.range W).image (fun r => 2 * m + k₀ + r) ⊆
        (Finset.range (2 * m + k_max + 1)).filter (fun S : ℕ => 2 * (m : ℝ) + u * Real.sqrt (2 * (m : ℝ)) ≤ (S : ℝ)) := by
      intro S hS
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter] at hS ⊢
      rcases hS with ⟨r, hr, rfl⟩
      refine ⟨by dsimp only [k_max]; omega, ?_⟩
      have hk0_ge : u * Real.sqrt (2 * (m : ℝ)) ≤ (k₀ : ℝ) := Nat.le_ceil _
      push_cast; linarith only [hk0_ge, Nat.cast_nonneg (α := ℝ) r]
    have hsum_ge : ∑ r ∈ Finset.range W, syrSumProb m (2 * m + k₀ + r) ≤
        ∑ S ∈ (Finset.range (2 * m + k_max + 1)).filter (fun S : ℕ => 2 * (m : ℝ) + u * Real.sqrt (2 * (m : ℝ)) ≤ (S : ℝ)),
          syrSumProb m S := by
      rw [← Finset.sum_image (f := fun S => syrSumProb m S) (fun _ _ _ _ h => by omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => syrSumProb_nonneg m _
    have hterm_ge : ∀ r ∈ Finset.range W,
        (Real.exp (-1) / (4 * Real.sqrt (m : ℝ))) * Real.exp (-(1 + δ) * (u + 2) ^ 2 / 2) ≤
          syrSumProb m (2 * m + k₀ + r) := by
      intro r hr
      have hrW : r < W := Finset.mem_range.mp hr
      have hk_le : k₀ + r ≤ k_max := by dsimp only [k_max]; omega
      have hind := hright_ind (k₀ + r) hk_le
      rw [← add_assoc] at hind
      have hmon : (-(1 + δ) * (u + 2) ^ 2 / 2) ≤
          -(1 + δ) * (((k₀ + r : ℕ) : ℝ) * (((k₀ + r : ℕ) : ℝ) + 3)) / (4 * (m : ℝ)) := by
        have hkr_le : (((k₀ + r : ℕ) : ℝ) * (((k₀ + r : ℕ) : ℝ) + 3)) / (4 * (m : ℝ)) ≤ (u + 2) ^ 2 / 2 := by
          have hkrR : ((k₀ + r : ℕ) : ℝ) ≤ (k_max : ℝ) := Nat.cast_le.mpr hk_le
          have hprod_le : ((k₀ + r : ℕ) : ℝ) * (((k₀ + r : ℕ) : ℝ) + 3) ≤ (k_max : ℝ) * ((k_max : ℝ) + 3) :=
            mul_le_mul hkrR (by linarith only [hkrR]) (by positivity) (by positivity)
          exact le_trans (div_le_div_of_nonneg_right hprod_le (by positivity)) hquad_kmax
        have hrew : -(1 + δ) * (((k₀ + r : ℕ) : ℝ) * (((k₀ + r : ℕ) : ℝ) + 3)) / (4 * (m : ℝ)) =
            -(1 + δ) * ((((k₀ + r : ℕ) : ℝ) * (((k₀ + r : ℕ) : ℝ) + 3)) / (4 * (m : ℝ))) := by ring
        rw [hrew]; nlinarith only [hkr_le, hδ0]
      exact le_trans (mul_le_mul hcent (Real.exp_le_exp.mpr hmon) (Real.exp_pos _).le (syrSumProb_nonneg _ _)) hind
    calc (Real.exp (-1) / (4 * (u + 1))) * Real.exp (-(1 + δ) * (u + 2) ^ 2 / 2)
        ≤ (W : ℝ) * ((Real.exp (-1) / (4 * Real.sqrt (m : ℝ))) * Real.exp (-(1 + δ) * (u + 2) ^ 2 / 2)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hW_div (Real.exp_pos _).le
      _ = ∑ _r ∈ Finset.range W, ((Real.exp (-1) / (4 * Real.sqrt (m : ℝ))) * Real.exp (-(1 + δ) * (u + 2) ^ 2 / 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.range W, syrSumProb m (2 * m + k₀ + r) := Finset.sum_le_sum hterm_ge
      _ ≤ _ := hsum_ge
  · -- Left tail `S ≤ 2 m - u √(2 m)`:
    refine le_trans ?_ (syrSumLawTrunc_le_syrSumLaw m _ (2 * m + 1))
    unfold syrSumLawTrunc
    have hsub : (Finset.range W).image (fun r => 2 * m - (k₀ + r)) ⊆
        (Finset.range (2 * m + 1)).filter (fun S : ℕ => (S : ℝ) ≤ 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ))) := by
      intro S hS
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter] at hS ⊢
      rcases hS with ⟨r, hr, rfl⟩
      have hk_le : k₀ + r ≤ k_max := by dsimp only [k_max]; omega
      refine ⟨by omega, ?_⟩
      have hk0_ge : u * Real.sqrt (2 * (m : ℝ)) ≤ (k₀ : ℝ) := Nat.le_ceil _
      rw [Nat.cast_sub (by omega)]; push_cast; linarith only [hk0_ge, Nat.cast_nonneg (α := ℝ) r]
    have hsum_ge : ∑ r ∈ Finset.range W, syrSumProb m (2 * m - (k₀ + r)) ≤
        ∑ S ∈ (Finset.range (2 * m + 1)).filter (fun S : ℕ => (S : ℝ) ≤ 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ))),
          syrSumProb m S := by
      rw [← Finset.sum_image (f := fun S => syrSumProb m S) (fun r₁ hr₁ r₂ hr₂ h => by
        have h1 := Finset.mem_range.mp hr₁; have h2 := Finset.mem_range.mp hr₂
        dsimp only [k_max] at hkmax_le_m8; omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => syrSumProb_nonneg m _
    have hterm_ge : ∀ r ∈ Finset.range W,
        (Real.exp (-1) / (4 * Real.sqrt (m : ℝ))) * Real.exp (-(1 + δ) * (u + 2) ^ 2 / 2) ≤
          syrSumProb m (2 * m - (k₀ + r)) := by
      intro r hr
      have hrW : r < W := Finset.mem_range.mp hr
      have hk_le : k₀ + r ≤ k_max := by dsimp only [k_max]; omega
      have hind := hleft_ind (k₀ + r) hk_le
      have hmon : (-(1 + δ) * (u + 2) ^ 2 / 2) ≤
          -(1 + δ) * (((k₀ + r : ℕ) : ℝ) * (((k₀ + r : ℕ) : ℝ) + 1)) / (4 * (m : ℝ)) := by
        have hkr_le : (((k₀ + r : ℕ) : ℝ) * (((k₀ + r : ℕ) : ℝ) + 1)) / (4 * (m : ℝ)) ≤ (u + 2) ^ 2 / 2 := by
          have hkrR : ((k₀ + r : ℕ) : ℝ) ≤ (k_max : ℝ) := Nat.cast_le.mpr hk_le
          have hprod_le : ((k₀ + r : ℕ) : ℝ) * (((k₀ + r : ℕ) : ℝ) + 1) ≤ (k_max : ℝ) * ((k_max : ℝ) + 3) :=
            mul_le_mul hkrR (by linarith only [hkrR]) (by positivity) (by positivity)
          exact le_trans (div_le_div_of_nonneg_right hprod_le (by positivity)) hquad_kmax
        have hrew : -(1 + δ) * (((k₀ + r : ℕ) : ℝ) * (((k₀ + r : ℕ) : ℝ) + 1)) / (4 * (m : ℝ)) =
            -(1 + δ) * ((((k₀ + r : ℕ) : ℝ) * (((k₀ + r : ℕ) : ℝ) + 1)) / (4 * (m : ℝ))) := by ring
        rw [hrew]; nlinarith only [hkr_le, hδ0]
      exact le_trans (mul_le_mul hcent (Real.exp_le_exp.mpr hmon) (Real.exp_pos _).le (syrSumProb_nonneg _ _)) hind
    calc (Real.exp (-1) / (4 * (u + 1))) * Real.exp (-(1 + δ) * (u + 2) ^ 2 / 2)
        ≤ (W : ℝ) * ((Real.exp (-1) / (4 * Real.sqrt (m : ℝ))) * Real.exp (-(1 + δ) * (u + 2) ^ 2 / 2)) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hW_div (Real.exp_pos _).le
      _ = ∑ _r ∈ Finset.range W, ((Real.exp (-1) / (4 * Real.sqrt (m : ℝ))) * Real.exp (-(1 + δ) * (u + 2) ^ 2 / 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ r ∈ Finset.range W, syrSumProb m (2 * m - (k₀ + r)) := Finset.sum_le_sum hterm_ge
      _ ≤ _ := hsum_ge

/-- Normalized Syracuse log-orbit process extended to ALL positive integers `n` via `stripTwos n`,
retaining the full `-log n` drop (including the initial `twoVal n` divisions by `2`). -/
noncomputable def syrLogProcessFull (X : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  (Real.log (syracuseIter ⌊t * Real.log (X : ℝ)⌋₊ (stripTwos n) : ℝ) - Real.log (n : ℝ) +
      (⌊t * Real.log (X : ℝ)⌋₊ : ℝ) * Real.log (4 / 3 : ℝ)) /
    (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))

theorem syrLogProcessFull_of_odd (X : ℕ) (t : ℝ) {N : ℕ} (hodd : Odd N) :
    syrLogProcessFull X t N = syrLogProcess X t N := by
  unfold syrLogProcessFull syrLogProcess
  rw [stripTwos_odd_self (Nat.odd_iff.mp hodd)]

private theorem twoVal_mul_pow_two_odd_mdp {v N : ℕ} (hodd : Odd N) :
    twoVal (2 ^ v * N) = v := by
  have hN_mod : N % 2 = 1 := Nat.odd_iff.mp hodd
  induction v with
  | zero => simp [twoVal_odd hN_mod]
  | succ v ih =>
      have hpos : 2 ^ (v + 1) * N ≠ 0 :=
        Nat.mul_ne_zero (Nat.two_pow_pos (v + 1)).ne' (by omega)
      have hev : (2 ^ (v + 1) * N) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; omega
      rw [twoVal_even hpos hev]
      have hdiv : 2 ^ (v + 1) * N / 2 = 2 ^ v * N := by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
      rw [hdiv, ih]

private theorem stripTwos_mul_pow_two_odd_mdp {v N : ℕ} (hodd : Odd N) :
    stripTwos (2 ^ v * N) = N := by
  have h1 := twoVal_mul_stripTwos (2 ^ v * N)
  rw [twoVal_mul_pow_two_odd_mdp hodd] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) h1

/-- Exact decomposition of `syrLogProcessFull X c (2^v * N)` for odd `N`! -/
private theorem syrLogProcessFull_pow_two_mul {X v N : ℕ} {c : ℝ} (hX : 2 ≤ X) (hodd : Odd N) :
    syrLogProcessFull X c (2 ^ v * N) =
      syrLogProcess X c N - (v : ℝ) / (Real.sqrt 2 * Real.sqrt (Real.log (X : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by have := Nat.odd_iff.mp hodd; omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  unfold syrLogProcessFull syrLogProcess
  rw [stripTwos_mul_pow_two_odd_mdp hodd]
  have hlog_mul : Real.log ((2 ^ v * N : ℕ) : ℝ) = (v : ℝ) * Real.log 2 + Real.log (N : ℝ) := by
    push_cast; rw [Real.log_mul (by positivity) hN_pos.ne', Real.log_pow]
  rw [hlog_mul]
  field_simp [log_two_pos_mdp.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
    (Real.sqrt_pos.mpr hlogX_pos).ne']
  ring

/-- Exact decomposition of `syrLogProcess X c N` into the `2 * m - S_m` walk plus nonnegative orbit error. -/
private theorem syrLogProcess_decomp {X N : ℕ} {c : ℝ} (hX : 2 ≤ X) (hodd : Odd N) :
    let m := ⌊c * Real.log (X : ℝ)⌋₊
    let err := Real.log (syracuseIter m N : ℝ) -
      (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2)
    0 ≤ err ∧
    syrLogProcess X c N =
      (2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ)) +
      err / (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) := by
  intro m err
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  refine ⟨sub_nonneg.mpr (log_syracuseIter_ge_linear hodd), ?_⟩
  unfold syrLogProcess
  rw [log_four_thirds_eq_mdp, Real.sqrt_mul (by norm_num) (Real.log (X : ℝ))]
  dsimp only [err]
  field_simp [log_two_pos_mdp.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
    (Real.sqrt_pos.mpr hlogX_pos).ne']
  ring

/-- Elementary growth lemma: for any `M > 0`, `A : ℕ` with `(A : ℝ) ≥ 2 * M^2 + 4`, `C > 0`,
and any `b : ℕ → ℝ` with `b X → ∞` and `b X ≤ M √(log log X)`, eventually:
`C * (log X)^(-A) ≤ (1 / 4) * exp (-(b X)^2)` AND `(1 / 4) * exp (-(b X)^2) ≤ ...`! -/
private theorem eventually_log_pow_neg_le_exp_neg_sq {M C : ℝ} (hC : 0 < C)
    {A : ℕ} (hA : 2 * M ^ 2 + 4 ≤ (A : ℝ))
    {b : ℕ → ℝ} (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hb_bd : ∀ᶠ X : ℕ in Filter.atTop, b X ≤ M * Real.sqrt (Real.log (Real.log (X : ℝ)))) :
    ∀ᶠ X : ℕ in Filter.atTop,
      C * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ (1 / 4 : ℝ) * Real.exp (-(2 * (b X) ^ 2)) := by
  have hlogX_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hb_bd, hb_top.eventually_ge_atTop 0,
    hlogX_top.eventually_ge_atTop (max 4 (4 * C + 1))] with X hbd hb0 hL
  have hL4 : 4 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hL
  have hL_pos : 0 < Real.log (X : ℝ) := by linarith only [hL4]
  have hLL_pos : 0 < Real.log (Real.log (X : ℝ)) := Real.log_pos (by linarith only [hL4])
  have h4C : 4 * C ≤ Real.log (X : ℝ) ^ (4 : ℝ) := by
    have h1 : 4 * C ≤ Real.log (X : ℝ) := by have := le_trans (le_max_right _ _) hL; linarith only [this]
    have h2 : Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ (4 : ℝ) := by
      calc Real.log (X : ℝ) = Real.log (X : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ Real.log (X : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL4]) (by norm_num)
    linarith only [h1, h2]
  have hb_sq : (b X) ^ 2 ≤ M ^ 2 * Real.log (Real.log (X : ℝ)) := by
    have hsq := pow_le_pow_left₀ hb0 hbd 2
    rwa [mul_pow, Real.sq_sqrt hLL_pos.le] at hsq
  have hexp_ge : (Real.log (X : ℝ)) ^ (-(2 * M ^ 2)) ≤ Real.exp (-(2 * (b X) ^ 2)) := by
    rw [Real.rpow_def_of_pos hL_pos]
    apply Real.exp_le_exp.mpr
    nlinarith only [hb_sq]
  have hA_split : (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤
      (Real.log (X : ℝ)) ^ (-(4 : ℝ)) * (Real.log (X : ℝ)) ^ (-(2 * M ^ 2)) := by
    rw [← Real.rpow_add hL_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL4]) (by linarith only [hA])
  have hC4 : C * (Real.log (X : ℝ)) ^ (-(4 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith only [h4C]
  calc C * (Real.log (X : ℝ)) ^ (-(A : ℝ))
      ≤ C * ((Real.log (X : ℝ)) ^ (-(4 : ℝ)) * (Real.log (X : ℝ)) ^ (-(2 * M ^ 2))) :=
        mul_le_mul_of_nonneg_left hA_split hC.le
    _ = (C * (Real.log (X : ℝ)) ^ (-(4 : ℝ))) * (Real.log (X : ℝ)) ^ (-(2 * M ^ 2)) := by ring
    _ ≤ (1 / 4 : ℝ) * Real.exp (-(2 * (b X) ^ 2)) :=
        mul_le_mul hC4 hexp_ge (by positivity) (by norm_num)

/-- Universal lower bound on `probIcc X` from the `v = 0` odd shell `probOddIcc X`:
`(1 / 2) * probOddIcc X P ≤ probIcc X P` for every `X ≥ 1` and `P : ℕ → Prop`. -/
private theorem probIcc_ge_half_probOddIcc {X : ℕ} (hX : 1 ≤ X) (P : ℕ → Prop) :
    (1 / 2 : ℝ) * probOddIcc X P ≤ probIcc X P := by
  unfold probIcc probOddIcc
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hodd_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]; exact Nat.cast_pos.mpr (by omega)
  have hcard_ge : (X : ℝ) / 2 ≤ ((oddIcc X).card : ℝ) := by
    rw [oddIcc_card_eq]
    have hnat : X ≤ 2 * ((X + 1) / 2) := by omega
    have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hsub : ((oddIcc X).filter P).card ≤ ((Finset.Icc 1 X).filter P).card := by
    refine Finset.card_le_card fun n hn => ?_
    simp only [oddIcc, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1.1, hn.2⟩
  have hsubR : (((oddIcc X).filter P).card : ℝ) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := Nat.cast_le.mpr hsub
  have hmul : (1 / 2 : ℝ) * ((((oddIcc X).filter P).card : ℝ) / ((oddIcc X).card : ℝ)) ≤
      (((oddIcc X).filter P).card : ℝ) / (X : ℝ) := by
    have h1 : (1 / 2 : ℝ) * (((oddIcc X).filter P).card : ℝ) * (X : ℝ) ≤
        (((oddIcc X).filter P).card : ℝ) * ((oddIcc X).card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hcard_ge (Nat.cast_nonneg (α := ℝ) ((oddIcc X).filter P).card)
      linarith only [this]
    have hrew : (1 / 2 : ℝ) * ((((oddIcc X).filter P).card : ℝ) / ((oddIcc X).card : ℝ)) =
        ((1 / 2 : ℝ) * (((oddIcc X).filter P).card : ℝ)) / ((oddIcc X).card : ℝ) := by ring
    rw [hrew, div_le_div_iff₀ hodd_pos hX_pos]; exact h1
  exact le_trans hmul (div_le_div_of_nonneg_right hsubR hX_pos.le)

/-- Reusable binary union bound for `probOddIcc`. -/
private theorem probOddIcc_le_add_of_imp {X : ℕ} {P Q R : ℕ → Prop}
    (h : ∀ N ∈ oddIcc X, P N → Q N ∨ R N) :
    probOddIcc X P ≤ probOddIcc X Q + probOddIcc X R := by
  unfold probOddIcc; rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_add]; refine Nat.cast_le.mpr ?_
  have hsub : (@Finset.filter ℕ P (fun a => Classical.propDecidable _) (oddIcc X)) ⊆
      (@Finset.filter ℕ Q (fun a => Classical.propDecidable _) (oddIcc X)) ∪
      (@Finset.filter ℕ R (fun a => Classical.propDecidable _) (oddIcc X)) := by
    intro N hN
    simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
    rcases h N hN.1 hN.2 with hQ | hR
    · exact Or.inl ⟨hN.1, hQ⟩
    · exact Or.inr ⟨hN.1, hR⟩
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Universal `2^v`-shell upper lifting lemma from `oddIcc (X / 2^v)` to ALL `[1, X]`:
if `probOddIcc (X / 2^v) (fun N => P (2^v * N)) ≤ U` uniformly for every `v < K₂`, then
`probIcc X P ≤ (1 / 2)^K₂ + U`! -/
private theorem probIcc_le_pow_two_tail_add_uniform_odd {X K₂ : ℕ} (hX : 1 ≤ X)
    (P : ℕ → Prop) {U : ℝ} (hU : 0 ≤ U)
    (hshells : ∀ v < K₂, probOddIcc (X / 2 ^ v) (fun N => P (2 ^ v * N)) ≤ U) :
    probIcc X P ≤ (1 / 2 : ℝ) ^ K₂ + U := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  let S_deep : Finset ℕ := (Finset.Icc 1 X).filter (fun n => K₂ ≤ twoVal n)
  let S_sh : ℕ → Finset ℕ := fun v => (oddIcc (X / 2 ^ v)).image (fun N => 2 ^ v * N)
  let S_shP : ℕ → Finset ℕ := fun v => ((oddIcc (X / 2 ^ v)).filter (fun N => P (2 ^ v * N))).image (fun N => 2 ^ v * N)
  have hpair_sh : Set.PairwiseDisjoint (Finset.range K₂ : Set ℕ) S_sh := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]; intro n h1 h2
    simp only [S_sh, Finset.mem_image] at h1 h2
    rcases h1 with ⟨N₁, hN₁, rfl⟩
    rcases h2 with ⟨N₂, hN₂, heq⟩
    have hv1 : twoVal (2 ^ v₁ * N₁) = v₁ := twoVal_mul_pow_two_odd_mdp (Finset.mem_filter.mp hN₁).2
    have hv2 : twoVal (2 ^ v₂ * N₂) = v₂ := twoVal_mul_pow_two_odd_mdp (Finset.mem_filter.mp hN₂).2
    rw [heq] at hv2; exact hne (hv1.symm.trans hv2)
  have hsub_tot : (Finset.range K₂).biUnion S_sh ⊆ Finset.Icc 1 X := by
    intro n hn
    simp only [Finset.mem_biUnion, Finset.mem_range, S_sh, Finset.mem_image, oddIcc, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    rcases hn with ⟨v, _, N, ⟨⟨hN1, hNle⟩, _⟩, rfl⟩
    have h2pos : 1 ≤ 2 ^ v := Nat.one_le_two_pow
    have hmul : 2 ^ v * N ≤ 2 ^ v * (X / 2 ^ v) := Nat.mul_le_mul_left _ hNle
    exact ⟨Nat.mul_pos h2pos hN1, le_trans hmul (Nat.mul_div_le X (2 ^ v))⟩
  have hsum_shells_le_X : ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
    have hcard_sh : ∀ v ∈ Finset.range K₂, (S_sh v).card = (oddIcc (X / 2 ^ v)).card := fun v _ =>
      Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) h)
    have hnat : ∑ v ∈ Finset.range K₂, (oddIcc (X / 2 ^ v)).card ≤ X := by
      calc ∑ v ∈ Finset.range K₂, (oddIcc (X / 2 ^ v)).card
          = ∑ v ∈ Finset.range K₂, (S_sh v).card := (Finset.sum_congr rfl hcard_sh).symm
        _ = ((Finset.range K₂).biUnion S_sh).card := (Finset.card_biUnion hpair_sh).symm
        _ ≤ (Finset.Icc 1 X).card := Finset.card_le_card hsub_tot
        _ = X := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact_mod_cast hnat
  have hdeep_card : (S_deep.card : ℝ) ≤ (1 / 2 : ℝ) ^ K₂ * (X : ℝ) := by
    have hinj : S_deep.card ≤ (Finset.Icc 1 (X / 2 ^ K₂)).card := by
      refine Finset.card_le_card_of_injOn (fun n => n / 2 ^ K₂) ?_ ?_
      · intro n hn
        simp only [Finset.mem_coe, S_deep, Finset.mem_filter, Finset.mem_Icc] at hn
        have hfac := twoVal_mul_stripTwos n
        have hdvd : 2 ^ K₂ ∣ n := by
          rw [← hfac]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn.2) _
        have hpos_q : 1 ≤ n / 2 ^ K₂ := by
          rcases hdvd with ⟨q, hq⟩
          rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos K₂)]
          have : 0 < n := by omega
          by_contra hq0; push Not at hq0; have : q = 0 := by omega
          rw [this, mul_zero] at hq; omega
        exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hpos_q, Nat.div_le_div_right hn.1.2⟩)
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_coe, S_deep, Finset.mem_filter] at hn₁ hn₂
        have hd1 : 2 ^ K₂ ∣ n₁ := by rw [← twoVal_mul_stripTwos n₁]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn₁.2) _
        have hd2 : 2 ^ K₂ ∣ n₂ := by rw [← twoVal_mul_stripTwos n₂]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hn₂.2) _
        dsimp only at heq
        rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
    have hnat : S_deep.card ≤ X / 2 ^ K₂ := by rwa [Nat.card_Icc, Nat.add_sub_cancel] at hinj
    have hR : (S_deep.card : ℝ) ≤ ((X / 2 ^ K₂ : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    have hdiv : ((X / 2 ^ K₂ : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K₂ := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X (2 ^ K₂)
    rw [one_div, inv_pow, inv_mul_eq_div]
    exact le_trans hR hdiv
  have hcoverP : (Finset.Icc 1 X).filter P ⊆ S_deep ∪ (Finset.range K₂).biUnion S_shP := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_range, S_deep, S_shP, Finset.mem_image, oddIcc] at hn ⊢
    by_cases hv : K₂ ≤ twoVal n
    · exact Or.inl ⟨hn.1, hv⟩
    · right
      refine ⟨twoVal n, by omega, stripTwos n, ?_, twoVal_mul_stripTwos n⟩
      have hfac := twoVal_mul_stripTwos n
      have hst_odd : Odd (stripTwos n) := Nat.odd_iff.mpr (stripTwos_mod_two (by omega))
      have hst_pos : 1 ≤ stripTwos n := stripTwos_pos (by omega)
      have hst_le : stripTwos n ≤ X / 2 ^ twoVal n := by
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), mul_comm, hfac]; exact hn.1.2
      exact ⟨⟨⟨hst_pos, hst_le⟩, hst_odd⟩, by rw [hfac]; exact hn.2⟩
  have hcardP : (((Finset.Icc 1 X).filter P).card : ℝ) ≤
      (S_deep.card : ℝ) + ∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).filter (fun N => P (2 ^ v * N))).card : ℝ) := by
    have hnat : ((Finset.Icc 1 X).filter P).card ≤
        S_deep.card + ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).filter (fun N => P (2 ^ v * N))).card := by
      calc ((Finset.Icc 1 X).filter P).card
          ≤ (S_deep ∪ (Finset.range K₂).biUnion S_shP).card := Finset.card_le_card hcoverP
        _ ≤ S_deep.card + ((Finset.range K₂).biUnion S_shP).card := Finset.card_union_le _ _
        _ ≤ S_deep.card + ∑ v ∈ Finset.range K₂, (S_shP v).card := Nat.add_le_add_left Finset.card_biUnion_le _
        _ = S_deep.card + ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).filter (fun N => P (2 ^ v * N))).card := by
            congr 1; refine Finset.sum_congr rfl fun v _ =>
              Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) h)
    exact_mod_cast hnat
  have hshP_le : ∑ v ∈ Finset.range K₂, (((oddIcc (X / 2 ^ v)).filter (fun N => P (2 ^ v * N))).card : ℝ) ≤
      U * (X : ℝ) := by
    have hterm : ∀ v ∈ Finset.range K₂,
        (((oddIcc (X / 2 ^ v)).filter (fun N => P (2 ^ v * N))).card : ℝ) ≤
          U * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
      intro v hv
      by_cases h0 : (oddIcc (X / 2 ^ v)).card = 0
      · have hf0 : ((oddIcc (X / 2 ^ v)).filter (fun N => P (2 ^ v * N))).card = 0 :=
          Nat.eq_zero_of_le_zero (by rw [← h0]; exact Finset.card_filter_le _ _)
        simp [h0, hf0]
      · have hpos : (0 : ℝ) < ((oddIcc (X / 2 ^ v)).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hsh := hshells v (Finset.mem_range.mp hv)
        unfold probOddIcc at hsh
        exact (div_le_iff₀ hpos).mp hsh
    calc _ ≤ ∑ v ∈ Finset.range K₂, U * ((oddIcc (X / 2 ^ v)).card : ℝ) := Finset.sum_le_sum hterm
      _ = U * ∑ v ∈ Finset.range K₂, ((oddIcc (X / 2 ^ v)).card : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ U * (X : ℝ) := mul_le_mul_of_nonneg_left hsum_shells_le_X hU
  unfold probIcc
  rw [div_le_iff₀ hX_pos]
  linarith only [hcardP, hdeep_card, hshP_le]


/-- Shared helper: `b X = O(√(log log X))` implies `(1 + η) * b X ≤ θ * √(2 * ⌊c * log X⌋₊)` eventually. -/
private theorem mdp_scale_small {c M θ η : ℝ} (hc0 : 0 < c) (hM_pos : 0 < M) (hθ_pos : 0 < θ)
    (hη_lt : η < 1 / 4) {b : ℕ → ℝ} (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hbd : ∀ᶠ X : ℕ in Filter.atTop, b X ≤ M * Real.sqrt (Real.log (Real.log (X : ℝ)))) :
    ∀ᶠ X : ℕ in Filter.atTop, (1 + η) * b X ≤ θ * Real.sqrt (2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) := by
  have hlogX_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hbd, hb_top.eventually_ge_atTop 1,
    hlogX_top.eventually_ge_atTop (max (4 / c) ((8 * M / (θ * Real.sqrt c)) ^ (4 : ℕ) + 16))] with X hbdX hb1 hL
  have hL4c : 4 / c ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hL
  have hL_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by positivity) hL4c
  have hm_ge : (c / 2) * Real.log (X : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (c * Real.log (X : ℝ))
    have h1 : 4 ≤ c * Real.log (X : ℝ) := by have := (div_le_iff₀ hc0).mp hL4c; linarith only [this]
    linarith only [hlt, h1]
  have hrt_ge : Real.sqrt c * Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) := by
    rw [← Real.sqrt_mul hc0.le]; exact Real.sqrt_le_sqrt (by linarith only [hm_ge])
  have hLL_le : Real.sqrt (Real.log (Real.log (X : ℝ))) ≤ 2 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (Real.log (X : ℝ)) ≤ 4 * Real.sqrt (Real.log (X : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
      rw [Real.log_sqrt hL_pos.le] at h
      linarith only [h, Real.sqrt_pos.mpr hL_pos]
    calc Real.sqrt (Real.log (Real.log (X : ℝ))) ≤ Real.sqrt (4 * Real.sqrt (Real.log (X : ℝ))) := Real.sqrt_le_sqrt h1
      _ = 2 * Real.sqrt (Real.sqrt (Real.log (X : ℝ))) := by
          rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ = 2 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]; norm_num
  have hq_ge : 8 * M / (θ * Real.sqrt c) ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
    have h4 : (8 * M / (θ * Real.sqrt c)) ^ (4 : ℕ) ≤ Real.log (X : ℝ) := by
      have := le_trans (le_max_right _ _) hL; linarith only [this]
    have hr := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
    exact hr
  have hmul_rt : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) = Real.sqrt (Real.log (X : ℝ)) := by
    rw [← Real.rpow_add hL_pos, Real.sqrt_eq_rpow]; norm_num
  have h4M : 4 * M * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ θ * Real.sqrt c * Real.sqrt (Real.log (X : ℝ)) := by
    have h1 : 8 * M ≤ θ * Real.sqrt c * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
      have := (div_le_iff₀ (mul_pos hθ_pos (Real.sqrt_pos.mpr hc0))).mp hq_ge; linarith only [this]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL_pos.le (1 / 4 : ℝ))
    rw [mul_assoc (θ * Real.sqrt c), hmul_rt] at h2
    linarith only [h2, mul_pos hM_pos (Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ))]
  have h1η : (1 + η) * b X ≤ 2 * M * Real.sqrt (Real.log (Real.log (X : ℝ))) := by
    nlinarith only [hbdX, hη_lt, hb1, hM_pos, Real.sqrt_nonneg (Real.log (Real.log (X : ℝ)))]
  calc (1 + η) * b X ≤ 2 * M * Real.sqrt (Real.log (Real.log (X : ℝ))) := h1η
    _ ≤ 2 * M * (2 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hLL_le (by positivity)
    _ = 4 * M * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by ring
    _ ≤ θ * Real.sqrt c * Real.sqrt (Real.log (X : ℝ)) := h4M
    _ = θ * (Real.sqrt c * Real.sqrt (Real.log (X : ℝ))) := by ring
    _ ≤ θ * Real.sqrt (2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left hrt_ge hθ_pos.le

/-- Shared helper: square-root horizon comparison and orbit-error smallness. -/
private theorem mdp_sqrt_ratio_and_orb {c η bX : ℝ} {X : ℕ} (hc0 : 0 < c) (hη_pos : 0 < η) (hη_lt : η < 1 / 4)
    (hb64 : 64 ≤ bX) (hL_ge : max (4 / (c * η)) (16 / (c * η ^ 2 * (Real.log 2) ^ 2) + 4) ≤ Real.log (X : ℝ)) :
    let m := ⌊c * Real.log (X : ℝ)⌋₊
    Real.sqrt (2 * (m : ℝ)) ≤ Real.sqrt c * Real.sqrt (2 * Real.log (X : ℝ)) ∧
    Real.sqrt c * Real.sqrt (2 * Real.log (X : ℝ)) ≤ (1 + η) * Real.sqrt (2 * (m : ℝ)) ∧
    1 / (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) ≤ η * bX * Real.sqrt c := by
  intro m
  have hL4 : 4 / (c * η) ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hL_ge
  have hL_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by positivity) hL4
  have hm_le : (m : ℝ) ≤ c * Real.log (X : ℝ) := Nat.floor_le (by positivity)
  have hm_ge_frac : (1 - η) * (c * Real.log (X : ℝ)) ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one (c * Real.log (X : ℝ))
    have h1 : 4 ≤ c * η * Real.log (X : ℝ) := by have := (div_le_iff₀ (mul_pos hc0 hη_pos)).mp hL4; linarith only [this]
    have hrew : (1 - η) * (c * Real.log (X : ℝ)) = c * Real.log (X : ℝ) - c * η * Real.log (X : ℝ) := by ring
    linarith only [hlt, h1, hrew]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.sqrt_mul hc0.le]; exact Real.sqrt_le_sqrt (by linarith only [hm_le])
  · rw [← Real.sqrt_mul hc0.le]
    have hsq : c * (2 * Real.log (X : ℝ)) ≤ ((1 + η) * Real.sqrt (2 * (m : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : 1 ≤ (1 + η) ^ 2 * (1 - η) := by
        have hsqη : η ^ 2 ≤ η / 4 := by nlinarith only [hη_pos, hη_lt]
        have hcbη : η ^ 3 ≤ η / 4 := by nlinarith only [hsqη, hη_pos, hη_lt]
        have hrew : (1 + η) ^ 2 * (1 - η) = 1 + η - η ^ 2 - η ^ 3 := by ring
        linarith only [hsqη, hcbη, hrew, hη_pos]
      have h2 : c * (2 * Real.log (X : ℝ)) ≤ (1 + η) ^ 2 * ((1 - η) * (c * (2 * Real.log (X : ℝ)))) := by
        have hcL : 0 < c * (2 * Real.log (X : ℝ)) := by positivity
        have hmul := mul_le_mul_of_nonneg_right h1 hcL.le
        linarith only [hmul, show (1 + η) ^ 2 * (1 - η) * (c * (2 * Real.log (X : ℝ))) =
          (1 + η) ^ 2 * ((1 - η) * (c * (2 * Real.log (X : ℝ)))) by ring]
      have h3 : (1 - η) * (c * (2 * Real.log (X : ℝ))) ≤ 2 * (m : ℝ) := by linarith only [hm_ge_frac]
      nlinarith only [h2, h3, sq_nonneg (1 + η)]
    have hpos_r : 0 ≤ (1 + η) * Real.sqrt (2 * (m : ℝ)) := by positivity
    calc Real.sqrt (c * (2 * Real.log (X : ℝ))) ≤ Real.sqrt (((1 + η) * Real.sqrt (2 * (m : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = (1 + η) * Real.sqrt (2 * (m : ℝ)) := Real.sqrt_sq hpos_r
  · have hL2 : 16 / (c * η ^ 2 * (Real.log 2) ^ 2) ≤ Real.log (X : ℝ) := by
      have := le_trans (le_max_right _ _) hL_ge; linarith only [this]
    have hsq : 1 ≤ (η * Real.sqrt c * (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))) ^ 2 := by
      have hmul : 16 ≤ c * η ^ 2 * (Real.log 2) ^ 2 * Real.log (X : ℝ) := by
        have := (div_le_iff₀ (by positivity : 0 < c * η ^ 2 * (Real.log 2) ^ 2)).mp hL2; linarith only [this]
      have hrew : (η * Real.sqrt c * (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))) ^ 2 =
          2 * (c * η ^ 2 * (Real.log 2) ^ 2 * Real.log (X : ℝ)) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc0.le, Real.sq_sqrt (by norm_num),
            Real.sq_sqrt hL_pos.le]; ring
      rw [hrew]; linarith only [hmul]
    have hpos_p : 0 < η * Real.sqrt c * (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) := by positivity
    have h1 : 1 ≤ η * Real.sqrt c * (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) := by
      nlinarith only [hsq, hpos_p]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [h1, hb64, hpos_p]

/-- Shared helper: `exp (-(2 b^2))` is dominated by BOTH the sharp lower-tail and upper-tail exponentials. -/
private theorem mdp_exp_dominance {bX δ η : ℝ} (hb64 : 64 ≤ bX) (hδ_pos : 0 < δ) (hδ18 : δ ≤ 1 / 8)
    (hη_pos : 0 < η) (hη18 : η ≤ 1 / 8) :
    Real.exp (-(2 * bX ^ 2)) ≤
      (Real.exp (-1) / (4 * ((1 + η) * bX + 1))) * Real.exp (-(1 + δ) * ((1 + η) * bX + 2) ^ 2 / 2) ∧
    Real.exp (-(2 * bX ^ 2)) ≤ Real.exp (-((1 - η) * bX) ^ 2 / (2 * (1 + δ))) := by
  have hb_pos : 0 < bX := by linarith only [hb64]
  constructor
  · have hlin_u : 4 * ((1 + η) * bX + 1) ≤ Real.exp (bX / 2) := by
      have h1 : 1 + bX / 2 + (bX / 2) ^ 2 / 2 ≤ Real.exp (bX / 2) := by
        have hs := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ bX / 2) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          Nat.factorial_two, Nat.cast_ofNat] at hs
        linarith only [hs]
      nlinarith only [h1, hb64, hη18]
    have hdiv_ge : Real.exp (-1 - bX / 2) ≤ Real.exp (-1) / (4 * ((1 + η) * bX + 1)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      conv_lhs => arg 2; rw [Real.exp_neg]
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hlin_u
    have hexp_comb : Real.exp (-(2 * bX ^ 2)) ≤
        Real.exp (-1 - bX / 2) * Real.exp (-(1 + δ) * ((1 + η) * bX + 2) ^ 2 / 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hsq_ub : ((1 + η) * bX + 2) ^ 2 ≤ (5 / 4 * bX) ^ 2 := by
        have : (1 + η) * bX + 2 ≤ 5 / 4 * bX := by nlinarith only [hη18, hb64]
        exact pow_le_pow_left₀ (by positivity) this 2
      nlinarith only [hδ18, hsq_ub, hb64]
    exact le_trans hexp_comb (mul_le_mul_of_nonneg_right hdiv_ge (Real.exp_pos _).le)
  · apply Real.exp_le_exp.mpr
    have h1 : ((1 - η) * bX) ^ 2 / (2 * (1 + δ)) ≤ bX ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : ((1 - η) * bX) ^ 2 ≤ bX ^ 2 :=
        pow_le_pow_left₀ (by nlinarith only [hb_pos, hη18]) (by nlinarith only [hb_pos, hη_pos]) 2
      nlinarith only [hsq, hδ_pos]
    have hrew : -((1 - η) * bX) ^ 2 / (2 * (1 + δ)) = -(((1 - η) * bX) ^ 2 / (2 * (1 + δ))) := by ring
    linarith only [h1, hrew, sq_nonneg bX]

/-- Shared helper: convert upper exponential bound into `(1 / b^2) * log p < -1/2 + ε`. -/
private theorem mdp_log_ub_step {ε bX p : ℝ} (hε : 0 < ε)
    (hb_ge : max 64 (max (16 / ε) ((⌈Real.log 4 / (ε / 4)⌉₊ + 1 : ℕ) : ℝ)) ≤ bX)
    (hp_pos : 0 < p)
    (hp_ub : p ≤ 2 * Real.exp (-((1 - min (1 / 8) (ε / 16)) * bX) ^ 2 / (2 * (1 + min (1 / 8) (ε / 8))))) :
    (1 / bX ^ 2) * Real.log p < -(1 / 2 : ℝ) + ε := by
  set δ : ℝ := min (1 / 8) (ε / 8)
  set η : ℝ := min (1 / 8) (ε / 16)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hb64 : 64 ≤ bX := le_trans (le_max_left _ _) hb_ge
  have hb_pos : 0 < bX := by linarith only [hb64]
  have hlog := Real.log_le_log hp_pos hp_ub
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / bX ^ 2)
  have hrew : (1 / bX ^ 2) * (Real.log 2 + -((1 - η) * bX) ^ 2 / (2 * (1 + δ))) =
      Real.log 2 / bX ^ 2 - (1 - η) ^ 2 / (2 * (1 + δ)) := by
    field_simp [hb_pos.ne']; ring
  have hlog2_lt : Real.log 2 / bX ^ 2 < ε / 4 := by
    have hb_log4 : Real.log 4 / (ε / 4) ≤ bX := by
      have h1 : (⌈Real.log 4 / (ε / 4)⌉₊ : ℝ) + 1 ≤ bX := by
        have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb_ge)
        push_cast at this; linarith only [this]
      linarith only [Nat.le_ceil (Real.log 4 / (ε / 4)), h1]
    have hlog2_le4 : Real.log 2 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
    have h1 : Real.log 4 ≤ (ε / 4) * bX := by
      have := (div_le_iff₀ (by positivity : 0 < ε / 4)).mp hb_log4; linarith only [this]
    rw [div_lt_iff₀ (sq_pos_of_pos hb_pos)]
    have h2 : Real.log 2 < (ε / 4) * bX := lt_of_lt_of_le hlog2_le4 h1
    have h3 : (ε / 4) * bX ≤ (ε / 4) * bX ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hb64]) (by positivity)
    linarith only [h2, h3]
  have hrate_ub : -(1 - η) ^ 2 / (2 * (1 + δ)) ≤ -(1 / 2 : ℝ) + ε / 2 := by
    have hδe : δ ≤ ε / 8 := min_le_right _ _
    have hηe : η ≤ ε / 16 := min_le_right _ _
    have h1 : (1 - η) ^ 2 ≥ 1 - 2 * η := by nlinarith only [sq_nonneg η]
    have h2 : (1 / 2 - ε / 2) * (2 * (1 + δ)) ≤ (1 - η) ^ 2 := by
      nlinarith only [h1, hδe, hηe, hδ_pos, hδ_lt, hε]
    have hdiv : 1 / 2 - ε / 2 ≤ (1 - η) ^ 2 / (2 * (1 + δ)) := (le_div_iff₀ (by positivity)).mpr h2
    have hrew2 : -(1 - η) ^ 2 / (2 * (1 + δ)) = -((1 - η) ^ 2 / (2 * (1 + δ))) := by ring
    linarith only [hdiv, hrew2]
  have hrew3 : Real.log 2 / bX ^ 2 - (1 - η) ^ 2 / (2 * (1 + δ)) =
      Real.log 2 / bX ^ 2 + (-(1 - η) ^ 2 / (2 * (1 + δ))) := by ring
  linarith only [hmul, hrew, hrew3, hlog2_lt, hrate_ub, hε]

/-- Shared helper: convert lower exponential bound into `0 < p ∧ -1/2 - ε < (1 / b^2) * log p`. -/
private theorem mdp_log_lb_step {ε bX p : ℝ} (hε : 0 < ε)
    (hb_ge : max 64 (max (16 / ε) ((⌈Real.log 4 / (ε / 4)⌉₊ + 1 : ℕ) : ℝ)) ≤ bX)
    (hp_lb : (1 / 2 : ℝ) * ((Real.exp (-1) / (4 * ((1 + min (1 / 8) (ε / 16)) * bX + 1))) *
      Real.exp (-(1 + min (1 / 8) (ε / 8)) * ((1 + min (1 / 8) (ε / 16)) * bX + 2) ^ 2 / 2)) ≤ p) :
    0 < p ∧ -(1 / 2 : ℝ) - ε < (1 / bX ^ 2) * Real.log p := by
  set δ : ℝ := min (1 / 8) (ε / 8)
  set η : ℝ := min (1 / 8) (ε / 16)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hδ18 : δ ≤ 1 / 8 := min_le_left _ _
  have hη18 : η ≤ 1 / 8 := min_le_left _ _
  have hb64 : 64 ≤ bX := le_trans (le_max_left _ _) hb_ge
  have hb_pos : 0 < bX := by linarith only [hb64]
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lb
  refine ⟨hp_pos, ?_⟩
  have hlog := Real.log_le_log (by positivity) hp_lb
  rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / bX ^ 2)
  have hpref : (Real.log 2 + 1 + Real.log (4 * ((1 + η) * bX + 1))) / bX ^ 2 < ε / 4 := by
    have hlog_lin : Real.log (4 * ((1 + η) * bX + 1)) ≤ 2 * bX := by
      have h1 : 4 * ((1 + η) * bX + 1) ≤ 8 * bX := by nlinarith only [hη18, hb64]
      have h2 : Real.log (4 * ((1 + η) * bX + 1)) ≤ Real.log (8 * bX) := Real.log_le_log (by positivity) h1
      have h3 : Real.log (8 * bX) ≤ 2 * Real.sqrt (8 * bX) := by
        have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < 8 * bX))
        rw [Real.log_sqrt (by positivity)] at this; linarith only [this]
      have h4 : Real.sqrt (8 * bX) ≤ 3 * Real.sqrt bX := by
        rw [Real.sqrt_mul (by norm_num)]; have : Real.sqrt 8 ≤ 3 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith only [this, Real.sqrt_nonneg bX]
      have hrt4 : 4 ≤ Real.sqrt bX := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith only [hb64])
      have hsq : Real.sqrt bX * Real.sqrt bX = bX := Real.mul_self_sqrt hb_pos.le
      have h6 : 6 * Real.sqrt bX ≤ 2 * bX := by nlinarith only [hrt4, hsq]
      linarith only [h2, h3, h4, h6]
    have hb_e : 16 / ε ≤ bX := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb_ge)
    have h16 : 16 ≤ ε * bX := by have := (div_le_iff₀ hε).mp hb_e; linarith only [this]
    rw [div_lt_iff₀ (sq_pos_of_pos hb_pos)]
    have hlog2_lt1 : Real.log 2 < 1 := by
      have : (2 : ℝ) < Real.exp 1 := by linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have h := Real.log_lt_log (by norm_num) this; rwa [Real.log_exp] at h
    nlinarith only [hlog_lin, hlog2_lt1, h16, hb64, hε]
  have hquad_lb : -(1 / 2 : ℝ) - (3 / 4 : ℝ) * ε ≤ -(1 + δ) * ((1 + η) + 2 / bX) ^ 2 / 2 := by
    have hδe : δ ≤ ε / 8 := min_le_right _ _
    have hηe : η ≤ ε / 16 := min_le_right _ _
    have hb_e : 16 / ε ≤ bX := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb_ge)
    have h2b : 2 / bX ≤ ε / 8 := by
      rw [div_le_iff₀ hb_pos]; have := (div_le_iff₀ hε).mp hb_e; linarith only [this]
    have h2b_18 : 2 / bX ≤ 1 / 8 := by rw [div_le_iff₀ hb_pos]; linarith only [hb64]
    have hsum_ub : (1 + η) + 2 / bX ≤ 1 + (3 / 16 : ℝ) * ε := by linarith only [hηe, h2b]
    have hsum_54 : (1 + η) + 2 / bX ≤ 5 / 4 := by linarith only [hη18, h2b_18]
    have hsq_ub : ((1 + η) + 2 / bX) ^ 2 ≤ 1 + (1 / 2 : ℝ) * ε := by
      have h1 : ((1 + η) + 2 / bX) ^ 2 - 1 = ((1 + η) + 2 / bX - 1) * ((1 + η) + 2 / bX + 1) := by ring
      have h2 : (1 + η) + 2 / bX - 1 ≤ (3 / 16 : ℝ) * ε := by linarith only [hsum_ub]
      have h3 : (1 + η) + 2 / bX + 1 ≤ 9 / 4 := by linarith only [hsum_54]
      have h4 : 0 ≤ (1 + η) + 2 / bX - 1 := by linarith only [hη_pos, show (0 : ℝ) < 2 / bX by positivity]
      nlinarith only [h1, h2, h3, h4]
    nlinarith only [hsq_ub, hδe, hδ18, hδ_pos, hε]
  have hrew : (1 / bX ^ 2) * (Real.log (1 / 2 : ℝ) + (-1 - Real.log (4 * ((1 + η) * bX + 1)) +
        -(1 + δ) * ((1 + η) * bX + 2) ^ 2 / 2)) =
      -((Real.log 2 + 1 + Real.log (4 * ((1 + η) * bX + 1))) / bX ^ 2) +
      -(1 + δ) * ((1 + η) + 2 / bX) ^ 2 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; field_simp [hb_pos.ne']; ring
  linarith only [hmul, hrew, hpref, hquad_lb]

/-- **Theorem 3.1 (`syracuse_mdp_upper_tail_odd_Icc`) — Exact Upper-Tail Moderate Deviations Principle
`4.82×` Past Terras (`0 < c < 1 / log(4/3)`)**:
For EVERY `0 < c < 1 / log(4/3)` and EVERY moderate-deviation scale `b : ℕ → ℝ` with `b X → ∞` and
`∃ M > 0, ∀ᶠ X, b X ≤ M √(log log X)`,
`(1 / (b X)^2) * log (probOddIcc X (fun N => b X * √c ≤ syrLogProcess X c N)) → -(1 / 2)`! -/
theorem syracuse_mdp_upper_tail_odd_Icc {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {b : ℕ → ℝ} (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hb_bd : ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℕ in Filter.atTop, b X ≤ M * Real.sqrt (Real.log (Real.log (X : ℝ)))) :
    Filter.Tendsto (fun X : ℕ =>
      (1 / (b X) ^ 2) * Real.log (probOddIcc X (fun N => b X * Real.sqrt c ≤ syrLogProcess X c N)))
      Filter.atTop (nhds (-(1 / 2 : ℝ))) := by
  obtain ⟨M, hM_pos, hbd⟩ := hb_bd
  set A : ℕ := ⌈2 * M ^ 2⌉₊ + 4
  have hA1 : 1 ≤ A := by dsimp only [A]; omega
  have hA_ge : 2 * M ^ 2 + 4 ≤ (A : ℝ) := by
    have h1 : 2 * M ^ 2 ≤ (⌈2 * M ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [A]; push_cast; linarith only [h1]
  obtain ⟨K_tv, hK_tv_pos, htv⟩ := tv_fixed_horizon_odd_Icc A hA1 hc0 hc_hi
  obtain ⟨K_orb, hK_orb_pos, horb⟩ := probOddIcc_log_orbit_approx A hA1 hc0 hc_hi
  have hlogX_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm_top : Filter.Tendsto (fun X : ℕ => ⌊c * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    tendsto_floor_c_log hc0
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 8) (ε / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ18 : δ ≤ 1 / 8 := min_le_left _ _
  set η : ℝ := min (1 / 8) (ε / 16)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη18 : η ≤ 1 / 8 := min_le_left _ _
  obtain ⟨θ_u, hθu_pos, hsharp_u⟩ := syrSumLaw_sharp_upper_tails hδ_pos
  obtain ⟨θ_l, hθl_pos, m₀, hm₀17, hsharp_l⟩ := syrSumLaw_sharp_lower_tails hδ_pos (by linarith only [hδ18])
  have hb_small := mdp_scale_small hc0 hM_pos (lt_min hθu_pos hθl_pos) (η := η) (by linarith only [hη18]) hb_top hbd
  have hev_err := eventually_log_pow_neg_le_exp_neg_sq (show 0 < K_tv + K_orb by positivity) hA_ge hb_top hbd
  have hev_main : ∀ᶠ X : ℕ in Filter.atTop,
      dist ((1 / (b X) ^ 2) * Real.log (probOddIcc X (fun N => b X * Real.sqrt c ≤ syrLogProcess X c N)))
        (-(1 / 2 : ℝ)) < ε := by
    filter_upwards [Filter.eventually_ge_atTop 4, hm_top.eventually_ge_atTop m₀,
      hb_top.eventually_ge_atTop (max 64 (max (16 / ε) ((⌈Real.log 4 / (ε / 4)⌉₊ + 1 : ℕ) : ℝ))),
      hlogX_top.eventually_ge_atTop (max (4 / (c * η)) (16 / (c * η ^ 2 * (Real.log 2) ^ 2) + 4)),
      hb_small, hev_err] with X hX4 hm_ge hb_ge hL_ge hb_sm herr
    have hb64 : 64 ≤ b X := le_trans (le_max_left _ _) hb_ge
    have hb_pos : 0 < b X := by linarith only [hb64]
    set m := ⌊c * Real.log (X : ℝ)⌋₊
    obtain ⟨hrt_le_c, hrt_c_le, horb_small⟩ :=
      mdp_sqrt_ratio_and_orb hc0 hη_pos (by linarith only [hη18]) hb64 hL_ge
    have hL_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hL_ge)
    set E_tar : ℕ → Prop := fun N => b X * Real.sqrt c ≤ syrLogProcess X c N
    set E_loS : ℕ → Prop := fun S => (S : ℝ) ≤ 2 * (m : ℝ) - ((1 + η) * b X) * Real.sqrt (2 * (m : ℝ))
    set E_hiS : ℕ → Prop := fun S => (S : ℝ) ≤ 2 * (m : ℝ) - ((1 - η) * b X) * Real.sqrt (2 * (m : ℝ))
    have hlo_inc : probOddIcc X (fun N => E_loS (syracuseVals m N).sum) ≤ probOddIcc X E_tar := by
      refine probOddIcc_mono X fun N hN hS => ?_
      obtain ⟨herr_nn, hdec⟩ := syrLogProcess_decomp (c := c) (by omega : 2 ≤ X) (Finset.mem_filter.mp hN).2
      dsimp only [E_tar]; rw [hdec]
      have hterm_nn : 0 ≤ (Real.log (syracuseIter m N : ℝ) -
          (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2)) /
          (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) := by positivity
      have hwalk : b X * Real.sqrt c ≤ (2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ)) := by
        rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        have h1 : ((1 + η) * b X) * Real.sqrt (2 * (m : ℝ)) ≤ 2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ) := by
          dsimp only [E_loS] at hS; linarith only [hS]
        have h2 := mul_le_mul_of_nonneg_left hrt_c_le hb_pos.le
        linarith only [h1, h2, show b X * Real.sqrt c * Real.sqrt (2 * Real.log (X : ℝ)) = b X * (Real.sqrt c * Real.sqrt (2 * Real.log (X : ℝ))) by ring,
          show b X * ((1 + η) * Real.sqrt (2 * (m : ℝ))) = ((1 + η) * b X) * Real.sqrt (2 * (m : ℝ)) by ring]
      linarith only [hwalk, hterm_nn]
    have hhi_inc : probOddIcc X E_tar ≤ probOddIcc X (fun N => E_hiS (syracuseVals m N).sum) +
        K_orb * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      set E_bad : ℕ → Prop := fun N => ∃ j ≤ m,
        (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
          Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
      have hbad_le : probOddIcc X E_bad ≤ K_orb * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := horb (by omega : 2 ≤ X) le_rfl
      have hsub : probOddIcc X E_tar ≤ probOddIcc X (fun N => E_hiS (syracuseVals m N).sum) + probOddIcc X E_bad := by
        refine probOddIcc_le_add_of_imp fun N hN hE => ?_
        by_cases hbN : E_bad N
        · exact Or.inr hbN
        · left
          obtain ⟨_, hdec⟩ := syrLogProcess_decomp (c := c) (by omega : 2 ≤ X) (Finset.mem_filter.mp hN).2
          have herr_le1 : Real.log (syracuseIter m N : ℝ) -
              (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2) ≤ 1 := by
            have hnot : ¬ ((X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
                Real.log (syracuseIter m N : ℝ) -
                  (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2)) :=
              fun h => hbN ⟨m, le_rfl, h⟩
            push Not at hnot
            have hexp_le1 : (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) ≤ 1 := by
              have hneg : -((1 - c * Real.log (4 / 3 : ℝ)) / 4) ≤ 0 := by
                have h1 := (lt_div_iff₀ log_four_thirds_pos_mdp).mp hc_hi; linarith only [h1]
              calc (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) ≤ (X : ℝ) ^ (0 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) hneg
                _ = 1 := Real.rpow_zero _
            linarith only [hnot, hexp_le1]
          dsimp only [E_tar] at hE; rw [hdec] at hE
          have herr_div : (Real.log (syracuseIter m N : ℝ) -
              (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2)) /
              (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) ≤ η * b X * Real.sqrt c :=
            le_trans (div_le_div_of_nonneg_right herr_le1 (by positivity)) horb_small
          have hwalk : (1 - η) * b X * Real.sqrt c ≤
              (2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ)) := by
            linarith only [hE, herr_div]
          have hmul := (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.log (X : ℝ)))).mp hwalk
          have h1 := mul_le_mul_of_nonneg_left hrt_le_c (by nlinarith only [hb_pos, hη18] : 0 ≤ (1 - η) * b X)
          dsimp only [E_hiS]
          linarith only [hmul, h1, show (1 - η) * b X * Real.sqrt c * Real.sqrt (2 * Real.log (X : ℝ)) =
            ((1 - η) * b X) * (Real.sqrt c * Real.sqrt (2 * Real.log (X : ℝ))) by ring]
      linarith only [hsub, hbad_le]
    have htv_lo := (abs_le.mp (htv (m := m) (by omega : 2 ≤ X) le_rfl E_loS)).1
    have htv_hi := (abs_le.mp (htv (m := m) (by omega : 2 ≤ X) le_rfl E_hiS)).2
    have hlow_law := (hsharp_l hm_ge (u := (1 + η) * b X) (by nlinarith only [hb64, hη_pos])
      (le_trans hb_sm (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)))).2
    change _ ≤ syrSumLaw m E_loS at hlow_law
    have hup_law := (hsharp_u (by omega : 1 ≤ m) (u := (1 - η) * b X) (by nlinarith only [hb64, hη18])
      (le_trans (by nlinarith only [hb_pos, hη_pos])
        (le_trans hb_sm (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))))).2
    change syrSumLaw m E_hiS ≤ _ at hup_law
    obtain ⟨hexp_lo, hexp_hi⟩ := mdp_exp_dominance hb64 hδ_pos hδ18 hη_pos hη18
    have hprob_lb : (1 / 2 : ℝ) * ((Real.exp (-1) / (4 * ((1 + η) * b X + 1))) *
          Real.exp (-(1 + δ) * ((1 + η) * b X + 2) ^ 2 / 2)) ≤ probOddIcc X E_tar := by
      have hKtv_le : K_tv * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ (1 / 4 : ℝ) * Real.exp (-(2 * (b X) ^ 2)) :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith only [hK_orb_pos]) (by positivity)) herr
      have hL_nn : 0 ≤ (Real.exp (-1) / (4 * ((1 + η) * b X + 1))) *
          Real.exp (-(1 + δ) * ((1 + η) * b X + 2) ^ 2 / 2) := by positivity
      linarith only [hlo_inc, htv_lo, hlow_law, hKtv_le, hexp_lo, hL_nn]
    have hprob_ub : probOddIcc X E_tar ≤ 2 * Real.exp (-((1 - η) * b X) ^ 2 / (2 * (1 + δ))) := by
      have herr_rew : (K_tv + K_orb) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) =
          K_tv * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + K_orb * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by ring
      have hU_nn : 0 ≤ Real.exp (-((1 - η) * b X) ^ 2 / (2 * (1 + δ))) := (Real.exp_pos _).le
      linarith only [hhi_inc, htv_hi, hup_law, herr, herr_rew, hexp_hi, hU_nn]
    obtain ⟨hprob_pos, hlog_lb⟩ := mdp_log_lb_step hε hb_ge hprob_lb
    have hlog_ub := mdp_log_ub_step hε hb_ge hprob_pos hprob_ub
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hlog_lb], by linarith only [hlog_ub]⟩
  exact Filter.eventually_atTop.mp hev_main

/-- **Theorem 3.2 (`syracuse_mdp_lower_tail_odd_Icc`) — Exact Lower-Tail Moderate Deviations Principle
`4.82×` Past Terras (`0 < c < 1 / log(4/3)`)**:
`(1 / (b X)^2) * log (probOddIcc X (fun N => syrLogProcess X c N ≤ -(b X * √c))) → -(1 / 2)`! -/
theorem syracuse_mdp_lower_tail_odd_Icc {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {b : ℕ → ℝ} (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hb_bd : ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℕ in Filter.atTop, b X ≤ M * Real.sqrt (Real.log (Real.log (X : ℝ)))) :
    Filter.Tendsto (fun X : ℕ =>
      (1 / (b X) ^ 2) * Real.log (probOddIcc X (fun N => syrLogProcess X c N ≤ -(b X * Real.sqrt c))))
      Filter.atTop (nhds (-(1 / 2 : ℝ))) := by
  obtain ⟨M, hM_pos, hbd⟩ := hb_bd
  set A : ℕ := ⌈2 * M ^ 2⌉₊ + 4
  have hA1 : 1 ≤ A := by dsimp only [A]; omega
  have hA_ge : 2 * M ^ 2 + 4 ≤ (A : ℝ) := by
    have h1 : 2 * M ^ 2 ≤ (⌈2 * M ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [A]; push_cast; linarith only [h1]
  obtain ⟨K_tv, hK_tv_pos, htv⟩ := tv_fixed_horizon_odd_Icc A hA1 hc0 hc_hi
  obtain ⟨K_orb, hK_orb_pos, horb⟩ := probOddIcc_log_orbit_approx A hA1 hc0 hc_hi
  have hlogX_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm_top : Filter.Tendsto (fun X : ℕ => ⌊c * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    tendsto_floor_c_log hc0
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 8) (ε / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ18 : δ ≤ 1 / 8 := min_le_left _ _
  set η : ℝ := min (1 / 8) (ε / 16)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη18 : η ≤ 1 / 8 := min_le_left _ _
  set η' : ℝ := η / 3
  have hη'_pos : 0 < η' := by dsimp only [η']; positivity
  have hη'_lt : η' < 1 / 4 := by dsimp only [η']; linarith only [hη18]
  obtain ⟨θ_u, hθu_pos, hsharp_u⟩ := syrSumLaw_sharp_upper_tails hδ_pos
  obtain ⟨θ_l, hθl_pos, m₀, hm₀17, hsharp_l⟩ := syrSumLaw_sharp_lower_tails hδ_pos (by linarith only [hδ18])
  have hb_small := mdp_scale_small hc0 hM_pos (lt_min hθu_pos hθl_pos) (η := η) (by linarith only [hη18]) hb_top hbd
  have hev_err := eventually_log_pow_neg_le_exp_neg_sq (show 0 < K_tv + K_orb by positivity) hA_ge hb_top hbd
  have hev_main : ∀ᶠ X : ℕ in Filter.atTop,
      dist ((1 / (b X) ^ 2) * Real.log (probOddIcc X (fun N => syrLogProcess X c N ≤ -(b X * Real.sqrt c))))
        (-(1 / 2 : ℝ)) < ε := by
    filter_upwards [Filter.eventually_ge_atTop 4, hm_top.eventually_ge_atTop m₀,
      hb_top.eventually_ge_atTop (max 64 (max (16 / ε) ((⌈Real.log 4 / (ε / 4)⌉₊ + 1 : ℕ) : ℝ))),
      hlogX_top.eventually_ge_atTop (max (4 / (c * η')) (16 / (c * η' ^ 2 * (Real.log 2) ^ 2) + 4)),
      hb_small, hev_err] with X hX4 hm_ge hb_ge hL_ge hb_sm herr
    have hb64 : 64 ≤ b X := le_trans (le_max_left _ _) hb_ge
    have hb_pos : 0 < b X := by linarith only [hb64]
    set m := ⌊c * Real.log (X : ℝ)⌋₊
    obtain ⟨hrt_le_c, hrt_c_le, horb_small⟩ :=
      mdp_sqrt_ratio_and_orb hc0 hη'_pos hη'_lt hb64 hL_ge
    have hL_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hL_ge)
    set E_tar : ℕ → Prop := fun N => syrLogProcess X c N ≤ -(b X * Real.sqrt c)
    set E_hiS : ℕ → Prop := fun S => 2 * (m : ℝ) + ((1 - η) * b X) * Real.sqrt (2 * (m : ℝ)) ≤ (S : ℝ)
    set E_loS : ℕ → Prop := fun S => 2 * (m : ℝ) + ((1 + η) * b X) * Real.sqrt (2 * (m : ℝ)) ≤ (S : ℝ)
    have hhi_inc : probOddIcc X E_tar ≤ probOddIcc X (fun N => E_hiS (syracuseVals m N).sum) := by
      refine probOddIcc_mono X fun N hN hE => ?_
      obtain ⟨herr_nn, hdec⟩ := syrLogProcess_decomp (c := c) (by omega : 2 ≤ X) (Finset.mem_filter.mp hN).2
      dsimp only [E_tar] at hE; rw [hdec] at hE
      have hterm_nn : 0 ≤ (Real.log (syracuseIter m N : ℝ) -
          (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2)) /
          (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) := by positivity
      have hwalk : (2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ)) ≤ -(b X * Real.sqrt c) := by
        linarith only [hE, hterm_nn]
      have hmul := (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.log (X : ℝ)))).mp hwalk
      have h1 : ((1 - η) * b X) * Real.sqrt (2 * (m : ℝ)) ≤ b X * (Real.sqrt c * Real.sqrt (2 * Real.log (X : ℝ))) := by
        have h1a := mul_le_mul_of_nonneg_left hrt_le_c hb_pos.le
        have h1b : ((1 - η) * b X) * Real.sqrt (2 * (m : ℝ)) ≤ b X * Real.sqrt (2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hb_pos, hη_pos]) (Real.sqrt_nonneg _)
        linarith only [h1a, h1b]
      dsimp only [E_hiS]
      linarith only [hmul, h1, show -(b X * Real.sqrt c) * Real.sqrt (2 * Real.log (X : ℝ)) =
        -(b X * (Real.sqrt c * Real.sqrt (2 * Real.log (X : ℝ)))) by ring]
    have hlo_inc : probOddIcc X (fun N => E_loS (syracuseVals m N).sum) ≤
        probOddIcc X E_tar + K_orb * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      set E_bad : ℕ → Prop := fun N => ∃ j ≤ m,
        (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
          Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
      have hbad_le : probOddIcc X E_bad ≤ K_orb * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := horb (by omega : 2 ≤ X) le_rfl
      have hsub : probOddIcc X (fun N => E_loS (syracuseVals m N).sum) ≤ probOddIcc X E_tar + probOddIcc X E_bad := by
        refine probOddIcc_le_add_of_imp fun N hN hS => ?_
        by_cases hbN : E_bad N
        · exact Or.inr hbN
        · left
          obtain ⟨_, hdec⟩ := syrLogProcess_decomp (c := c) (by omega : 2 ≤ X) (Finset.mem_filter.mp hN).2
          have herr_le1 : Real.log (syracuseIter m N : ℝ) -
              (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2) ≤ 1 := by
            have hnot : ¬ ((X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) <
                Real.log (syracuseIter m N : ℝ) -
                  (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2)) :=
              fun h => hbN ⟨m, le_rfl, h⟩
            push Not at hnot
            have hexp_le1 : (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) ≤ 1 := by
              have hneg : -((1 - c * Real.log (4 / 3 : ℝ)) / 4) ≤ 0 := by
                have h1 := (lt_div_iff₀ log_four_thirds_pos_mdp).mp hc_hi; linarith only [h1]
              calc (X : ℝ) ^ (-((1 - c * Real.log (4 / 3 : ℝ)) / 4)) ≤ (X : ℝ) ^ (0 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) hneg
                _ = 1 := Real.rpow_zero _
            linarith only [hnot, hexp_le1]
          have herr_div : (Real.log (syracuseIter m N : ℝ) -
              (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2)) /
              (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) ≤ η' * b X * Real.sqrt c :=
            le_trans (div_le_div_of_nonneg_right herr_le1 (by positivity)) horb_small
          -- Since `(1 + η') ^ 2 ≤ 1 + η`, `(1 + η') * b X * √c * √(2 log X) ≤ (1 + η) * b X * √(2 m)`:
          have hsq_η : (1 + η') * (1 + η') ≤ 1 + η := by dsimp only [η']; nlinarith only [hη_pos, hη18]
          have hwalk_num : ((1 + η') * b X) * (Real.sqrt c * Real.sqrt (2 * Real.log (X : ℝ))) ≤
              ((1 + η) * b X) * Real.sqrt (2 * (m : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hrt_c_le (by positivity : 0 ≤ (1 + η') * b X)
            have h2 : ((1 + η') * b X) * ((1 + η') * Real.sqrt (2 * (m : ℝ))) ≤
                ((1 + η) * b X) * Real.sqrt (2 * (m : ℝ)) := by
              have hrt_nn : 0 ≤ b X * Real.sqrt (2 * (m : ℝ)) := by positivity
              have hrew1 : ((1 + η') * b X) * ((1 + η') * Real.sqrt (2 * (m : ℝ))) =
                  ((1 + η') * (1 + η')) * (b X * Real.sqrt (2 * (m : ℝ))) := by ring
              have hrew2 : ((1 + η) * b X) * Real.sqrt (2 * (m : ℝ)) =
                  (1 + η) * (b X * Real.sqrt (2 * (m : ℝ))) := by ring
              rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_right hsq_η hrt_nn
            exact le_trans h1 h2
          have hwalk : (2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ)) ≤
              -((1 + η') * b X * Real.sqrt c) := by
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
            dsimp only [E_loS] at hS
            linarith only [hS, hwalk_num, show -((1 + η') * b X * Real.sqrt c) * Real.sqrt (2 * Real.log (X : ℝ)) =
              -(((1 + η') * b X) * (Real.sqrt c * Real.sqrt (2 * Real.log (X : ℝ)))) by ring]
          dsimp only [E_tar]; rw [hdec]; linarith only [hwalk, herr_div]
      linarith only [hsub, hbad_le]
    have htv_lo := (abs_le.mp (htv (m := m) (by omega : 2 ≤ X) le_rfl E_loS)).1
    have htv_hi := (abs_le.mp (htv (m := m) (by omega : 2 ≤ X) le_rfl E_hiS)).2
    have hlow_law := (hsharp_l hm_ge (u := (1 + η) * b X) (by nlinarith only [hb64, hη_pos])
      (le_trans hb_sm (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)))).1
    change _ ≤ syrSumLaw m E_loS at hlow_law
    have hup_law := (hsharp_u (by omega : 1 ≤ m) (u := (1 - η) * b X) (by nlinarith only [hb64, hη18])
      (le_trans (by nlinarith only [hb_pos, hη_pos])
        (le_trans hb_sm (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))))).1
    change syrSumLaw m E_hiS ≤ _ at hup_law
    obtain ⟨hexp_lo, hexp_hi⟩ := mdp_exp_dominance hb64 hδ_pos hδ18 hη_pos hη18
    have hprob_lb : (1 / 2 : ℝ) * ((Real.exp (-1) / (4 * ((1 + η) * b X + 1))) *
          Real.exp (-(1 + δ) * ((1 + η) * b X + 2) ^ 2 / 2)) ≤ probOddIcc X E_tar := by
      have herr_rew : (K_tv + K_orb) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) =
          K_tv * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + K_orb * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by ring
      have hL_nn : 0 ≤ (Real.exp (-1) / (4 * ((1 + η) * b X + 1))) *
          Real.exp (-(1 + δ) * ((1 + η) * b X + 2) ^ 2 / 2) := by positivity
      linarith only [hlo_inc, htv_lo, hlow_law, herr, herr_rew, hexp_lo, hL_nn]
    have hprob_ub : probOddIcc X E_tar ≤ 2 * Real.exp (-((1 - η) * b X) ^ 2 / (2 * (1 + δ))) := by
      have hKtv_le : K_tv * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ (1 / 4 : ℝ) * Real.exp (-(2 * (b X) ^ 2)) :=
        le_trans (mul_le_mul_of_nonneg_right (by linarith only [hK_orb_pos]) (by positivity)) herr
      have hU_nn : 0 ≤ Real.exp (-((1 - η) * b X) ^ 2 / (2 * (1 + δ))) := (Real.exp_pos _).le
      linarith only [hhi_inc, htv_hi, hup_law, hKtv_le, hexp_hi, hU_nn]
    obtain ⟨hprob_pos, hlog_lb⟩ := mdp_log_lb_step hε hb_ge hprob_lb
    have hlog_ub := mdp_log_ub_step hε hb_ge hprob_pos hprob_ub
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hlog_lb], by linarith only [hlog_ub]⟩
  exact Filter.eventually_atTop.mp hev_main

/-- **Theorem 3.3 (`syracuse_mdp_abs_tail_odd_Icc`) — Exact Two-Sided Absolute-Value Moderate
Deviations Principle `4.82×` Past Terras (`0 < c < 1 / log(4/3)`)**:
`(1 / (b X)^2) * log (probOddIcc X (fun N => b X * √c ≤ |syrLogProcess X c N|)) → -(1 / 2)`! -/
theorem syracuse_mdp_abs_tail_odd_Icc {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {b : ℕ → ℝ} (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hb_bd : ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℕ in Filter.atTop, b X ≤ M * Real.sqrt (Real.log (Real.log (X : ℝ)))) :
    Filter.Tendsto (fun X : ℕ =>
      (1 / (b X) ^ 2) * Real.log (probOddIcc X (fun N => b X * Real.sqrt c ≤ |syrLogProcess X c N|)))
      Filter.atTop (nhds (-(1 / 2 : ℝ))) := by
  have hup := syracuse_mdp_upper_tail_odd_Icc hc0 hc_hi hb_top hb_bd
  have hlo := syracuse_mdp_lower_tail_odd_Icc hc0 hc_hi hb_top hb_bd
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' : ℝ := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_14 : ε' ≤ 1 / 4 := min_le_right _ _
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hup (ε' / 2) (by positivity)
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp hlo (ε' / 2) (by positivity)
  obtain ⟨X₃, hX₃⟩ := Filter.eventually_atTop.mp (hb_top.eventually_ge_atTop (max 4 (Real.sqrt (2 * Real.log 2 / ε') + 1)))
  refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
  have hb_ge : max 4 (Real.sqrt (2 * Real.log 2 / ε') + 1) ≤ b X := hX₃ X (le_trans (le_max_right _ _) hX)
  have hb4 : 4 ≤ b X := le_trans (le_max_left _ _) hb_ge
  have hb_pos : 0 < b X := by linarith only [hb4]
  have hd1 := hX₁ X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hd2 := hX₂ X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  rw [Real.dist_eq, abs_lt] at hd1 hd2
  set p_up := probOddIcc X (fun N => b X * Real.sqrt c ≤ syrLogProcess X c N)
  set p_lo := probOddIcc X (fun N => syrLogProcess X c N ≤ -(b X * Real.sqrt c))
  set p_abs := probOddIcc X (fun N => b X * Real.sqrt c ≤ |syrLogProcess X c N|)
  have hup_le : p_up ≤ p_abs := probOddIcc_mono X fun N _ h => le_trans h (le_abs_self _)
  have hsum_ge : p_abs ≤ p_up + p_lo := probOddIcc_le_add_of_imp fun N _ h => by
    rcases le_abs.mp h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith only [h2])
  have hup_pos : 0 < p_up := by
    by_contra h0; push Not at h0
    have heq : p_up = 0 := le_antisymm h0 (probOddIcc_nonneg _ _)
    have hzero : (1 / (b X) ^ 2) * Real.log p_up = 0 := by rw [heq, Real.log_zero, mul_zero]
    linarith only [hd1.2, hzero, hε'_14]
  have hlog2_small : Real.log 2 / (b X) ^ 2 < ε' / 2 := by
    have h1 : Real.sqrt (2 * Real.log 2 / ε') < b X := by
      have := le_trans (le_max_right _ _) hb_ge; linarith only [this]
    have hsq : 2 * Real.log 2 / ε' < (b X) ^ 2 := by
      have h := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt (by positivity)] at h
    rw [div_lt_iff₀ (sq_pos_of_pos hb_pos)]
    have := (div_lt_iff₀ hε'_pos).mp hsq; linarith only [this]
  have hlb : -(1 / 2 : ℝ) - ε < (1 / (b X) ^ 2) * Real.log p_abs := by
    have hlog := Real.log_le_log hup_pos hup_le
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (b X) ^ 2)
    linarith only [hmul, hd1.1, hε'_pos, hε'_le]
  have hub : (1 / (b X) ^ 2) * Real.log p_abs < -(1 / 2 : ℝ) + ε := by
    have hmax_le : p_abs ≤ 2 * max p_up p_lo := by
      linarith only [hsum_ge, le_max_left p_up p_lo, le_max_right p_up p_lo]
    have hmax_pos : 0 < max p_up p_lo := lt_of_lt_of_le hup_pos (le_max_left _ _)
    have hlog := Real.log_le_log (lt_of_lt_of_le hup_pos hup_le) hmax_le
    rw [Real.log_mul (by norm_num) hmax_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (b X) ^ 2)
    have hlog_max : (1 / (b X) ^ 2) * Real.log (max p_up p_lo) < -(1 / 2 : ℝ) + ε' / 2 := by
      rcases le_total p_up p_lo with hle | hle
      · rw [max_eq_right hle]; linarith only [hd2.2]
      · rw [max_eq_left hle]; linarith only [hd1.2]
    have hrew : (1 / (b X) ^ 2) * (Real.log 2 + Real.log (max p_up p_lo)) =
        Real.log 2 / (b X) ^ 2 + (1 / (b X) ^ 2) * Real.log (max p_up p_lo) := by ring
    linarith only [hmul, hrew, hlog2_small, hlog_max, hε'_le]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hlb], by linarith only [hub]⟩

/-- **Corollary 3.4 (`syracuse_mdp_brownian_rate_odd_Icc`) — Exact Brownian Variance-`c` MDP Rate `-1 / (2 * c)`**:
For `syrLogProcess X c N ~ B_c ~ N(0, c)`,
`(1 / (b X)^2) * log (probOddIcc X (fun N => b X ≤ |syrLogProcess X c N|)) → -(1 / (2 * c))`! -/
theorem syracuse_mdp_brownian_rate_odd_Icc {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {b : ℕ → ℝ} (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hb_bd : ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℕ in Filter.atTop, b X ≤ M * Real.sqrt (Real.log (Real.log (X : ℝ)))) :
    Filter.Tendsto (fun X : ℕ =>
      (1 / (b X) ^ 2) * Real.log (probOddIcc X (fun N => b X ≤ |syrLogProcess X c N|)))
      Filter.atTop (nhds (-(1 / (2 * c)))) := by
  let b' : ℕ → ℝ := fun X => b X / Real.sqrt c
  have hrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc0
  have hb'_top : Filter.Tendsto b' Filter.atTop Filter.atTop := by
    have h := Filter.Tendsto.atTop_mul_const (inv_pos.mpr hrt_pos) hb_top
    simpa only [b', div_eq_mul_inv] using h
  have hb'_bd : ∃ M' : ℝ, 0 < M' ∧ ∀ᶠ X : ℕ in Filter.atTop, b' X ≤ M' * Real.sqrt (Real.log (Real.log (X : ℝ))) := by
    obtain ⟨M, hM, hbd⟩ := hb_bd
    refine ⟨M / Real.sqrt c, by positivity, hbd.mono fun X hX => ?_⟩
    dsimp only [b']; rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hX hrt_pos.le
  have hmain := syracuse_mdp_abs_tail_odd_Icc hc0 hc_hi hb'_top hb'_bd
  have hscaled := hmain.const_mul (1 / c)
  have hlim_eq : (1 / c) * (-(1 / 2 : ℝ)) = -(1 / (2 * c)) := by ring
  rw [hlim_eq] at hscaled
  refine hscaled.congr fun X => ?_
  dsimp only [b']
  have hpred : (fun N => b X / Real.sqrt c * Real.sqrt c ≤ |syrLogProcess X c N|) =
      (fun N => b X ≤ |syrLogProcess X c N|) := by
    funext N; rw [div_mul_cancel₀ _ hrt_pos.ne']
  rw [hpred, div_pow, Real.sq_sqrt hc0.le]
  field_simp [hc0.ne']

/-- Shared `2^v`-shell cutoff properties and shell geometry for lifting MDP from `oddIcc` to ALL `[1, X]`. -/
private theorem mdp_shell_cutoff_and_geom {c c' : ℝ} (hc0 : 0 < c) (hc_lt : c < c')
    {b : ℕ → ℝ} (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    {M : ℝ}
    (hbd : ∀ᶠ X : ℕ in Filter.atTop, b X ≤ M * Real.sqrt (Real.log (Real.log (X : ℝ))))
    {A : ℕ} (hA_ge : 2 * M ^ 2 + 4 ≤ (A : ℝ)) :
    let γ : ℝ := min (1 / 2) (1 - c / c')
    let K₂ : ℕ → ℕ := fun X => ⌈(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌉₊ + 4
    (∀ᶠ X : ℕ in Filter.atTop,
      (1 / 2 : ℝ) ^ (K₂ X) ≤ (1 / 4 : ℝ) * Real.exp (-(2 * (b X) ^ 2)) ∧
      ((K₂ X : ℝ) * Real.log 2 + 2 ≤ γ * Real.log (X : ℝ)) ∧
      ((K₂ X : ℝ) / (Real.sqrt 2 * Real.sqrt (Real.log (X : ℝ))) ≤ 1)) ∧
    (∀ {X v : ℕ}, 16 ≤ X → 0 < Real.log (X : ℝ) →
      (K₂ X : ℝ) * Real.log 2 + 2 ≤ γ * Real.log (X : ℝ) → v < K₂ X →
      2 ≤ X / 2 ^ v ∧
      ⌊c * Real.log (X : ℝ)⌋₊ ≤ ⌊c' * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ ∧
      (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(A : ℝ)) ≤ (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ))) := by
  intro γ K₂
  have hc'_pos : 0 < c' := lt_trans hc0 hc_lt
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by rw [sub_pos, div_lt_one hc'_pos]; exact hc_lt)
  have hlogX_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨?_, ?_⟩
  · have hev_t := eventually_log_pow_neg_le_exp_neg_sq (C := 1) one_pos hA_ge hb_top hbd
    set B_k : ℝ := (A : ℝ) / Real.log 2
    have hBk_pos : 0 < B_k := by
      have hA_pos : (0 : ℝ) < (A : ℝ) := by nlinarith only [hA_ge, sq_nonneg M]
      exact div_pos hA_pos log_two_pos_mdp
    filter_upwards [hev_t, hlogX_top.eventually_ge_atTop
      (max 16 (max ((16 * ((A : ℝ) + 8) / γ) ^ (2 : ℕ) + 16)
        ((16 * (B_k + 6)) ^ (4 : ℕ) + 16)))] with X ht hL
    have hL16 : 16 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hL
    have hL_pos : 0 < Real.log (X : ℝ) := by linarith only [hL16]
    have hLL_pos : 0 < Real.log (Real.log (X : ℝ)) := Real.log_pos (by linarith only [hL16])
    have hK₂_ge : (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 ≤ (K₂ X : ℝ) := by
      dsimp only [K₂]; push_cast; linarith only [Nat.le_ceil ((A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2)]
    have hK₂_le : (K₂ X : ℝ) ≤ B_k * Real.log (Real.log (X : ℝ)) + 5 := by
      dsimp only [K₂, B_k]; push_cast
      have hlt := Nat.ceil_lt_add_one (show 0 ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 by positivity)
      have hrew : (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 =
          (A : ℝ) / Real.log 2 * Real.log (Real.log (X : ℝ)) := by ring
      linarith only [hlt, hrew]
    have hLL_rt : Real.log (Real.log (X : ℝ)) ≤ 4 * Real.sqrt (Real.log (X : ℝ)) := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)
      rw [Real.log_sqrt hL_pos.le] at h; linarith only [h, Real.sqrt_pos.mpr hL_pos]
    have hLL_4 : Real.log (Real.log (X : ℝ)) ≤ 4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hL_pos] at h; linarith only [h, Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)]
    refine ⟨?_, ?_, ?_⟩
    · have hmul : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (K₂ X : ℝ) * Real.log 2 := by
        have := (div_le_iff₀ log_two_pos_mdp).mp hK₂_ge; linarith only [this]
      have hpow_ge : (Real.log (X : ℝ)) ^ (A : ℝ) ≤ (2 : ℝ) ^ (K₂ X) := by
        rw [Real.rpow_def_of_pos hL_pos, show (2 : ℝ) ^ (K₂ X) = Real.exp ((K₂ X : ℝ) * Real.log 2) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
        exact Real.exp_le_exp.mpr (by linarith only [hmul])
      have hinv : (1 / 2 : ℝ) ^ (K₂ X) ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        rw [one_div, inv_pow, Real.rpow_neg hL_pos.le]
        exact inv_anti₀ (by positivity) hpow_ge
      linarith only [hinv, ht]
    · have hlog2_lt1 : Real.log 2 < 1 := by
        have : (2 : ℝ) < Real.exp 1 := by linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        have h := Real.log_lt_log (by norm_num) this; rwa [Real.log_exp] at h
      have hK_log2 : (K₂ X : ℝ) * Real.log 2 + 2 ≤ ((A : ℝ) + 8) * 4 * Real.sqrt (Real.log (X : ℝ)) := by
        have h1 : (K₂ X : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) + 5 * Real.log 2 := by
          have := mul_le_mul_of_nonneg_right hK₂_le log_two_pos_mdp.le
          dsimp only [B_k] at this
          rw [add_mul, mul_comm ((A : ℝ) / Real.log 2), mul_assoc, div_mul_cancel₀ _ log_two_pos_mdp.ne'] at this
          linarith only [this]
        have hrt4 : 4 ≤ Real.sqrt (Real.log (X : ℝ)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith only [hL16])
        nlinarith only [h1, hLL_rt, hlog2_lt1, hrt4, Nat.cast_nonneg (α := ℝ) A]
      have hrt_ge : 16 * ((A : ℝ) + 8) / γ ≤ Real.sqrt (Real.log (X : ℝ)) := by
        have h2 : (16 * ((A : ℝ) + 8) / γ) ^ (2 : ℕ) ≤ Real.log (X : ℝ) := by
          have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL); linarith only [this]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 * ((A : ℝ) + 8) / γ)]
        exact Real.sqrt_le_sqrt h2
      have hsq : Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
        Real.mul_self_sqrt hL_pos.le
      have hmul : 16 * ((A : ℝ) + 8) ≤ γ * Real.sqrt (Real.log (X : ℝ)) := by
        have := (div_le_iff₀ hγ_pos).mp hrt_ge; linarith only [this]
      have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (Real.log (X : ℝ)))
      rw [mul_assoc γ, hsq] at hmul2
      nlinarith only [hK_log2, hmul2, Real.sqrt_nonneg (Real.log (X : ℝ))]
    · rw [div_le_iff₀ (by positivity)]
      have hq4 : 16 * (B_k + 6) ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        have h4 : (16 * (B_k + 6)) ^ (4 : ℕ) ≤ Real.log (X : ℝ) := by
          have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL); linarith only [this]
        have hr := Real.rpow_le_rpow (by positivity) h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at hr
        exact hr
      have hL14_ge1 : 1 ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hL16]) (by norm_num)
      have hmul_rt : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) = Real.sqrt (Real.log (X : ℝ)) := by
        rw [← Real.rpow_add hL_pos, Real.sqrt_eq_rpow]; norm_num
      have hK_le4 : (K₂ X : ℝ) ≤ 4 * (B_k + 6) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
        nlinarith only [hK₂_le, hLL_4, hL14_ge1, hBk_pos]
      have hrt2_ge1 : 1 ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hmul2 := mul_le_mul_of_nonneg_right hq4 (Real.rpow_nonneg hL_pos.le (1 / 4 : ℝ))
      rw [hmul_rt] at hmul2
      nlinarith only [hK_le4, hmul2, hrt2_ge1, Real.sqrt_nonneg (Real.log (X : ℝ))]
  · intro X v hX16 hL_pos hK_γ hv
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2v_le : (2 : ℝ) ^ v * 4 ≤ (X : ℝ) := by
      have hv_log : (v : ℝ) * Real.log 2 + 2 ≤ Real.log (X : ℝ) := by
        have h1 : (v : ℝ) ≤ (K₂ X : ℝ) := Nat.cast_le.mpr hv.le
        have hγ1 : γ ≤ 1 / 2 := min_le_left _ _
        nlinarith only [h1, hK_γ, hγ1, hL_pos, log_two_pos_mdp]
      have hlog4 : Real.log 4 ≤ 2 := by
        have : (4 : ℝ) ≤ Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          nlinarith only [h1]
        have h := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at h
      calc (2 : ℝ) ^ v * 4 = Real.exp ((v : ℝ) * Real.log 2 + Real.log 4) := by
            rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        _ ≤ Real.exp (Real.log (X : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hv_log, hlog4])
        _ = (X : ℝ) := Real.exp_log hX_pos
    have hXv2 : 2 ≤ X / 2 ^ v := by
      have hnat : 2 * 2 ^ v ≤ X := by
        have : (2 : ℝ) * (2 : ℝ) ^ v ≤ (X : ℝ) := by linarith only [h2v_le, pow_pos (by norm_num : (0 : ℝ) < 2) v]
        exact_mod_cast this
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr hnat
    have hlogXv_ge : (1 - γ) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
      have hhalf : (X : ℝ) / ((2 : ℝ) ^ v * 2) ≤ ((X / 2 ^ v : ℕ) : ℝ) := by
        have hnat : X ≤ 2 ^ v * (X / 2 ^ v + 1) := by
          have h1 := Nat.div_add_mod X (2 ^ v); have h2 := Nat.mod_lt X (Nat.two_pow_pos v)
          nlinarith only [h1, h2]
        have hR : (X : ℝ) ≤ (2 : ℝ) ^ v * (((X / 2 ^ v : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
        have h1ge : (2 : ℝ) ≤ ((X / 2 ^ v : ℕ) : ℝ) := by exact_mod_cast hXv2
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hR, h1ge, pow_pos (by norm_num : (0 : ℝ) < 2) v]
      have hlog_ge := Real.log_le_log (by positivity) hhalf
      rw [Real.log_div hX_pos.ne' (by positivity), Real.log_mul (by positivity) (by norm_num), Real.log_pow] at hlog_ge
      have hlog2_lt1 : Real.log 2 < 1 := by
        have : (2 : ℝ) < Real.exp 1 := by linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        have h := Real.log_lt_log (by norm_num) this; rwa [Real.log_exp] at h
      have hv_le : (v : ℝ) ≤ (K₂ X : ℝ) := Nat.cast_le.mpr hv.le
      nlinarith only [hlog_ge, hK_γ, hv_le, hlog2_lt1, log_two_pos_mdp]
    have hlogXv_half : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
      have hγ1 : γ ≤ 1 / 2 := min_le_left _ _
      nlinarith only [hlogXv_ge, hγ1, hL_pos]
    refine ⟨hXv2, ?_, ?_⟩
    · have hγ2 : γ ≤ 1 - c / c' := min_le_right _ _
      have h1 : c / c' ≤ 1 - γ := by linarith only [hγ2]
      have h2 : c * Real.log (X : ℝ) ≤ c' * Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 hL_pos.le
        have hmul2 := mul_le_mul_of_nonneg_left hlogXv_ge hc'_pos.le
        have hrew : c' * (Real.log (X : ℝ) * (c / c')) = c * Real.log (X : ℝ) := by field_simp [hc'_pos.ne']
        nlinarith only [hmul, hmul2, hrew, hc'_pos]
      exact Nat.floor_mono h2
    · rw [Real.rpow_neg (by linarith only [hlogXv_half, hL_pos]), Real.rpow_neg hL_pos.le]
      have h1 : ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (A : ℝ) ≤ (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (A : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlogXv_half (Nat.cast_nonneg A)
      have h2 : ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ (A : ℝ) = ((2 : ℝ) ^ A)⁻¹ * (Real.log (X : ℝ)) ^ (A : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hL_pos.le, Real.rpow_natCast, Real.rpow_natCast, one_div, inv_pow]
      rw [h2] at h1
      have hinv := inv_anti₀ (by positivity) h1
      rwa [mul_inv, inv_inv] at hinv

/-- Upper-tail MDP on ALL `[1, X]` via growing `2^v`-shell lifting. -/
private theorem syracuse_mdp_Icc_upper {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {b : ℕ → ℝ} (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    {M : ℝ} (hM_pos : 0 < M)
    (hbd : ∀ᶠ X : ℕ in Filter.atTop, b X ≤ M * Real.sqrt (Real.log (Real.log (X : ℝ)))) :
    Filter.Tendsto (fun X : ℕ =>
      (1 / (b X) ^ 2) * Real.log (probIcc X (fun n => b X * Real.sqrt c ≤ syrLogProcessFull X c n)))
      Filter.atTop (nhds (-(1 / 2 : ℝ))) := by
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith only [hc_hi]
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_hi : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hc_hi]
  set A : ℕ := ⌈2 * M ^ 2⌉₊ + 4
  have hA1 : 1 ≤ A := by dsimp only [A]; omega
  have hA_ge : 2 * M ^ 2 + 4 ≤ (A : ℝ) := by
    have h1 : 2 * M ^ 2 ≤ (⌈2 * M ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [A]; push_cast; linarith only [h1]
  obtain ⟨K_tv', hK_tv'_pos, htv'⟩ := tv_fixed_horizon_odd_Icc A hA1 hc'_pos hc'_hi
  obtain ⟨K_orb', hK_orb'_pos, horb'⟩ := probOddIcc_log_orbit_approx A hA1 hc'_pos hc'_hi
  have hlogX_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm_top : Filter.Tendsto (fun X : ℕ => ⌊c * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    tendsto_floor_c_log hc0
  have hodd_up := syracuse_mdp_upper_tail_odd_Icc hc0 hc_hi hb_top ⟨M, hM_pos, hbd⟩
  obtain ⟨hK₂_props, hshell_geom⟩ := mdp_shell_cutoff_and_geom hc0 hc'_gt hb_top hbd hA_ge
  let K₂ : ℕ → ℕ := fun X => ⌈(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌉₊ + 4
  rw [Metric.tendsto_atTop]; intro ε hε
  set ε' : ℝ := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_14 : ε' ≤ 1 / 4 := min_le_right _ _
  set δ : ℝ := min (1 / 8) (ε' / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ18 : δ ≤ 1 / 8 := min_le_left _ _
  set η : ℝ := min (1 / 8) (ε' / 16)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη18 : η ≤ 1 / 8 := min_le_left _ _
  obtain ⟨θ_u, hθu_pos, hsharp_u⟩ := syrSumLaw_sharp_upper_tails hδ_pos
  have hb_small := mdp_scale_small hc0 hM_pos hθu_pos (η := η) (by linarith only [hη18]) hb_top hbd
  have hev_err := eventually_log_pow_neg_le_exp_neg_sq
    (C := (K_tv' + K_orb') * (2 : ℝ) ^ A) (by positivity) hA_ge hb_top hbd
  obtain ⟨X_lo, hXlo⟩ := Metric.tendsto_atTop.mp hodd_up (ε' / 2) (by positivity)
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      dist ((1 / (b X) ^ 2) * Real.log (probIcc X (fun n => b X * Real.sqrt c ≤ syrLogProcessFull X c n)))
        (-(1 / 2 : ℝ)) < ε := by
    filter_upwards [Filter.eventually_ge_atTop (max X_lo 16), hm_top.eventually_ge_atTop 4,
      hb_top.eventually_ge_atTop (max 64 (max (16 / ε') ((⌈Real.log 4 / (ε' / 4)⌉₊ + 1 : ℕ) : ℝ))),
      hlogX_top.eventually_ge_atTop (max (4 / (c * η)) (16 / (c * η ^ 2 * (Real.log 2) ^ 2) + 4)),
      hb_small, hev_err, hK₂_props] with X hX hm4 hb_ge hL_ge hb_sm herr hK₂
    have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
    have hb64 : 64 ≤ b X := le_trans (le_max_left _ _) hb_ge
    have hb_pos : 0 < b X := by linarith only [hb64]
    set m := ⌊c * Real.log (X : ℝ)⌋₊
    obtain ⟨hrt_le_c, _, horb_small⟩ := mdp_sqrt_ratio_and_orb hc0 hη_pos (by linarith only [hη18]) hb64 hL_ge
    have hL_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hL_ge)
    have hodd_eq : probOddIcc X (fun N => b X * Real.sqrt c ≤ syrLogProcessFull X c N) =
        probOddIcc X (fun N => b X * Real.sqrt c ≤ syrLogProcess X c N) :=
      probOddIcc_congr X fun N hN => by rw [syrLogProcessFull_of_odd X c (Finset.mem_filter.mp hN).2]
    have hlb_prob : (1 / 2 : ℝ) * probOddIcc X (fun N => b X * Real.sqrt c ≤ syrLogProcess X c N) ≤
        probIcc X (fun n => b X * Real.sqrt c ≤ syrLogProcessFull X c n) := by
      rw [← hodd_eq]; exact probIcc_ge_half_probOddIcc (by omega) _
    have hd_odd := hXlo X (le_trans (le_max_left _ _) hX)
    rw [Real.dist_eq, abs_lt] at hd_odd
    have hodd_pos : 0 < probOddIcc X (fun N => b X * Real.sqrt c ≤ syrLogProcess X c N) := by
      by_contra h0; push Not at h0
      have heq : probOddIcc X (fun N => b X * Real.sqrt c ≤ syrLogProcess X c N) = 0 :=
        le_antisymm h0 (probOddIcc_nonneg _ _)
      have hzero : (1 / (b X) ^ 2) * Real.log (probOddIcc X (fun N => b X * Real.sqrt c ≤ syrLogProcess X c N)) = 0 := by
        rw [heq, Real.log_zero, mul_zero]
      linarith only [hd_odd.2, hzero, hε'_14]
    have hp_pos : 0 < probIcc X (fun n => b X * Real.sqrt c ≤ syrLogProcessFull X c n) :=
      lt_of_lt_of_le (by positivity) hlb_prob
    have hlog_lb : -(1 / 2 : ℝ) - ε < (1 / (b X) ^ 2) *
        Real.log (probIcc X (fun n => b X * Real.sqrt c ≤ syrLogProcessFull X c n)) := by
      have hlog := Real.log_le_log (by positivity) hlb_prob
      rw [Real.log_mul (by norm_num) hodd_pos.ne', show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (b X) ^ 2)
      have hlog2_lt : Real.log 2 / (b X) ^ 2 < ε' / 4 := by
        have hb_log4 : Real.log 4 / (ε' / 4) ≤ b X := by
          have h1 : (⌈Real.log 4 / (ε' / 4)⌉₊ : ℝ) + 1 ≤ b X := by
            have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb_ge)
            push_cast at this; linarith only [this]
          linarith only [Nat.le_ceil (Real.log 4 / (ε' / 4)), h1]
        have hlog2_le4 : Real.log 2 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
        have h1 : Real.log 4 ≤ (ε' / 4) * b X := by
          have := (div_le_iff₀ (by positivity : 0 < ε' / 4)).mp hb_log4; linarith only [this]
        rw [div_lt_iff₀ (sq_pos_of_pos hb_pos)]
        have h2 : Real.log 2 < (ε' / 4) * b X := lt_of_lt_of_le hlog2_le4 h1
        have h3 : (ε' / 4) * b X ≤ (ε' / 4) * (b X) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hb64]) (by positivity)
        linarith only [h2, h3]
      have hrew : (1 / (b X) ^ 2) * (-Real.log 2 + Real.log (probOddIcc X (fun N => b X * Real.sqrt c ≤ syrLogProcess X c N))) =
          -(Real.log 2 / (b X) ^ 2) + (1 / (b X) ^ 2) * Real.log (probOddIcc X (fun N => b X * Real.sqrt c ≤ syrLogProcess X c N)) := by ring
      linarith only [hmul, hrew, hlog2_lt, hd_odd.1, hε'_pos, hε'_le]
    set E_hiS : ℕ → Prop := fun S => (S : ℝ) ≤ 2 * (m : ℝ) - ((1 - η) * b X) * Real.sqrt (2 * (m : ℝ))
    set U_X : ℝ := Real.exp (-((1 - η) * b X) ^ 2 / (2 * (1 + δ))) +
      (K_tv' + K_orb') * (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ))
    have hU_nn : 0 ≤ U_X := by dsimp only [U_X]; positivity
    have hshells : ∀ v < K₂ X,
        probOddIcc (X / 2 ^ v) (fun N => b X * Real.sqrt c ≤ syrLogProcessFull X c (2 ^ v * N)) ≤ U_X := by
      intro v hv
      obtain ⟨hXv2, hm_le_c', hpow_Xv⟩ := hshell_geom hX16 hL_pos hK₂.2.1 hv
      set E_badv : ℕ → Prop := fun N => ∃ j ≤ m,
        ((X / 2 ^ v : ℕ) : ℝ) ^ (-((1 - c' * Real.log (4 / 3 : ℝ)) / 4)) <
          Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
      have hbadv_le : probOddIcc (X / 2 ^ v) E_badv ≤ K_orb' * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(A : ℝ)) :=
        horb' hXv2 hm_le_c'
      have hsubv : probOddIcc (X / 2 ^ v) (fun N => b X * Real.sqrt c ≤ syrLogProcessFull X c (2 ^ v * N)) ≤
          probOddIcc (X / 2 ^ v) (fun N => E_hiS (syracuseVals m N).sum) + probOddIcc (X / 2 ^ v) E_badv := by
        refine probOddIcc_le_add_of_imp fun N hN hE => ?_
        by_cases hbN : E_badv N
        · exact Or.inr hbN
        · left
          have hodd : Odd N := (Finset.mem_filter.mp hN).2
          rw [syrLogProcessFull_pow_two_mul (by omega : 2 ≤ X) hodd] at hE
          have hE_syr : b X * Real.sqrt c ≤ syrLogProcess X c N := by
            have hnn : 0 ≤ (v : ℝ) / (Real.sqrt 2 * Real.sqrt (Real.log (X : ℝ))) := by positivity
            linarith only [hE, hnn]
          obtain ⟨_, hdec⟩ := syrLogProcess_decomp (c := c) (by omega : 2 ≤ X) hodd
          have herr_le1 : Real.log (syracuseIter m N : ℝ) -
              (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2) ≤ 1 := by
            have hnot : ¬ (((X / 2 ^ v : ℕ) : ℝ) ^ (-((1 - c' * Real.log (4 / 3 : ℝ)) / 4)) <
                Real.log (syracuseIter m N : ℝ) -
                  (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2)) :=
              fun h => hbN ⟨m, le_rfl, h⟩
            push Not at hnot
            have hexp_le1 : ((X / 2 ^ v : ℕ) : ℝ) ^ (-((1 - c' * Real.log (4 / 3 : ℝ)) / 4)) ≤ 1 := by
              have hneg : -((1 - c' * Real.log (4 / 3 : ℝ)) / 4) ≤ 0 := by
                have h1 := (lt_div_iff₀ log_four_thirds_pos_mdp).mp hc'_hi; linarith only [h1]
              calc ((X / 2 ^ v : ℕ) : ℝ) ^ (-((1 - c' * Real.log (4 / 3 : ℝ)) / 4))
                  ≤ ((X / 2 ^ v : ℕ) : ℝ) ^ (0 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X / 2 ^ v by omega)) hneg
                _ = 1 := Real.rpow_zero _
            linarith only [hnot, hexp_le1]
          rw [hdec] at hE_syr
          have herr_div : (Real.log (syracuseIter m N : ℝ) -
              (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2)) /
              (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) ≤ η * b X * Real.sqrt c :=
            le_trans (div_le_div_of_nonneg_right herr_le1 (by positivity)) horb_small
          have hwalk : (1 - η) * b X * Real.sqrt c ≤
              (2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ)) := by
            linarith only [hE_syr, herr_div]
          have hmul := (le_div_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.log (X : ℝ)))).mp hwalk
          have h1 := mul_le_mul_of_nonneg_left hrt_le_c (by nlinarith only [hb_pos, hη18] : 0 ≤ (1 - η) * b X)
          dsimp only [E_hiS]
          linarith only [hmul, h1, show (1 - η) * b X * Real.sqrt c * Real.sqrt (2 * Real.log (X : ℝ)) =
            ((1 - η) * b X) * (Real.sqrt c * Real.sqrt (2 * Real.log (X : ℝ))) by ring]
      have htv_hi := (abs_le.mp (htv' (m := m) hXv2 hm_le_c' E_hiS)).2
      have hup_law := (hsharp_u (by omega : 1 ≤ m) (u := (1 - η) * b X) (by nlinarith only [hb64, hη18])
        (le_trans (by nlinarith only [hb_pos, hη_pos]) hb_sm)).2
      change syrSumLaw m E_hiS ≤ _ at hup_law
      have hsum_err : (K_tv' + K_orb') * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(A : ℝ)) ≤
          (K_tv' + K_orb') * (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hpow_Xv (by positivity : 0 ≤ K_tv' + K_orb')
        linarith only [this, show (K_tv' + K_orb') * ((2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ))) =
          (K_tv' + K_orb') * (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) by ring]
      dsimp only [U_X]
      linarith only [hsubv, hbadv_le, htv_hi, hup_law, hsum_err,
        show (K_tv' + K_orb') * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(A : ℝ)) =
          K_tv' * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(A : ℝ)) +
          K_orb' * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(A : ℝ)) by ring]
    have htot := probIcc_le_pow_two_tail_add_uniform_odd (X := X) (K₂ := K₂ X) (by omega : 1 ≤ X)
      (fun n => b X * Real.sqrt c ≤ syrLogProcessFull X c n) (U := U_X) hU_nn hshells
    obtain ⟨_, hexp_hi⟩ := mdp_exp_dominance hb64 hδ_pos hδ18 hη_pos hη18
    have hp_ub : probIcc X (fun n => b X * Real.sqrt c ≤ syrLogProcessFull X c n) ≤
        2 * Real.exp (-((1 - η) * b X) ^ 2 / (2 * (1 + δ))) := by
      dsimp only [K₂, U_X] at htot
      have hE_nn : 0 ≤ Real.exp (-((1 - η) * b X) ^ 2 / (2 * (1 + δ))) := (Real.exp_pos _).le
      linarith only [htot, hK₂.1, herr, hexp_hi, hE_nn]
    have hlog_ub : (1 / (b X) ^ 2) * Real.log (probIcc X (fun n => b X * Real.sqrt c ≤ syrLogProcessFull X c n)) <
        -(1 / 2 : ℝ) + ε :=
      lt_of_lt_of_le (mdp_log_ub_step hε'_pos hb_ge hp_pos hp_ub) (by linarith only [hε'_le])
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hlog_lb], by linarith only [hlog_ub]⟩
  exact Filter.eventually_atTop.mp hev

/-- Lower-tail MDP on ALL `[1, X]` via growing `2^v`-shell lifting. -/
private theorem syracuse_mdp_Icc_lower {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {b : ℕ → ℝ} (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    {M : ℝ} (hM_pos : 0 < M)
    (hbd : ∀ᶠ X : ℕ in Filter.atTop, b X ≤ M * Real.sqrt (Real.log (Real.log (X : ℝ)))) :
    Filter.Tendsto (fun X : ℕ =>
      (1 / (b X) ^ 2) * Real.log (probIcc X (fun n => syrLogProcessFull X c n ≤ -(b X * Real.sqrt c))))
      Filter.atTop (nhds (-(1 / 2 : ℝ))) := by
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith only [hc_hi]
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_hi : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hc_hi]
  set A : ℕ := ⌈2 * M ^ 2⌉₊ + 4
  have hA1 : 1 ≤ A := by dsimp only [A]; omega
  have hA_ge : 2 * M ^ 2 + 4 ≤ (A : ℝ) := by
    have h1 : 2 * M ^ 2 ≤ (⌈2 * M ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [A]; push_cast; linarith only [h1]
  obtain ⟨K_tv', hK_tv'_pos, htv'⟩ := tv_fixed_horizon_odd_Icc A hA1 hc'_pos hc'_hi
  have hlogX_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm_top : Filter.Tendsto (fun X : ℕ => ⌊c * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop :=
    tendsto_floor_c_log hc0
  have hodd_lo := syracuse_mdp_lower_tail_odd_Icc hc0 hc_hi hb_top ⟨M, hM_pos, hbd⟩
  obtain ⟨hK₂_props, hshell_geom⟩ := mdp_shell_cutoff_and_geom hc0 hc'_gt hb_top hbd hA_ge
  let K₂ : ℕ → ℕ := fun X => ⌈(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌉₊ + 4
  rw [Metric.tendsto_atTop]; intro ε hε
  set ε' : ℝ := min ε (1 / 4)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_14 : ε' ≤ 1 / 4 := min_le_right _ _
  set δ : ℝ := min (1 / 8) (ε' / 8)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ18 : δ ≤ 1 / 8 := min_le_left _ _
  set η : ℝ := min (1 / 8) (ε' / 16)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη18 : η ≤ 1 / 8 := min_le_left _ _
  obtain ⟨θ_u, hθu_pos, hsharp_u⟩ := syrSumLaw_sharp_upper_tails hδ_pos
  have hb_small := mdp_scale_small hc0 hM_pos hθu_pos (η := η) (by linarith only [hη18]) hb_top hbd
  have hev_err := eventually_log_pow_neg_le_exp_neg_sq
    (C := K_tv' * (2 : ℝ) ^ A) (by positivity) hA_ge hb_top hbd
  obtain ⟨X_lo, hXlo⟩ := Metric.tendsto_atTop.mp hodd_lo (ε' / 2) (by positivity)
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      dist ((1 / (b X) ^ 2) * Real.log (probIcc X (fun n => syrLogProcessFull X c n ≤ -(b X * Real.sqrt c))))
        (-(1 / 2 : ℝ)) < ε := by
    filter_upwards [Filter.eventually_ge_atTop (max X_lo 16), hm_top.eventually_ge_atTop 4,
      hb_top.eventually_ge_atTop (max 64 (max (max (16 / ε') (2 / (η * Real.sqrt c)))
        ((⌈Real.log 4 / (ε' / 4)⌉₊ + 1 : ℕ) : ℝ))),
      hlogX_top.eventually_ge_atTop (max (4 / (c * η)) (16 / (c * η ^ 2 * (Real.log 2) ^ 2) + 4)),
      hb_small, hev_err, hK₂_props] with X hX hm4 hb_ge hL_ge hb_sm herr hK₂
    have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
    have hb64 : 64 ≤ b X := le_trans (le_max_left _ _) hb_ge
    have hb_pos : 0 < b X := by linarith only [hb64]
    have hb_ge' : max 64 (max (16 / ε') ((⌈Real.log 4 / (ε' / 4)⌉₊ + 1 : ℕ) : ℝ)) ≤ b X :=
      max_le hb64 (max_le (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb_ge)))
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb_ge)))
    have h1_le_ηbc : 1 ≤ η * b X * Real.sqrt c := by
      have h1 : 2 / (η * Real.sqrt c) ≤ b X :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hb_ge))
      have := (div_le_iff₀ (mul_pos hη_pos (Real.sqrt_pos.mpr hc0))).mp h1
      linarith only [this, show b X * (η * Real.sqrt c) = η * b X * Real.sqrt c by ring]
    set m := ⌊c * Real.log (X : ℝ)⌋₊
    obtain ⟨hrt_le_c, _, _⟩ := mdp_sqrt_ratio_and_orb hc0 hη_pos (by linarith only [hη18]) hb64 hL_ge
    have hL_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by positivity) (le_trans (le_max_left _ _) hL_ge)
    have hodd_eq : probOddIcc X (fun N => syrLogProcessFull X c N ≤ -(b X * Real.sqrt c)) =
        probOddIcc X (fun N => syrLogProcess X c N ≤ -(b X * Real.sqrt c)) :=
      probOddIcc_congr X fun N hN => by rw [syrLogProcessFull_of_odd X c (Finset.mem_filter.mp hN).2]
    have hlb_prob : (1 / 2 : ℝ) * probOddIcc X (fun N => syrLogProcess X c N ≤ -(b X * Real.sqrt c)) ≤
        probIcc X (fun n => syrLogProcessFull X c n ≤ -(b X * Real.sqrt c)) := by
      rw [← hodd_eq]; exact probIcc_ge_half_probOddIcc (by omega) _
    have hd_odd := hXlo X (le_trans (le_max_left _ _) hX)
    rw [Real.dist_eq, abs_lt] at hd_odd
    have hodd_pos : 0 < probOddIcc X (fun N => syrLogProcess X c N ≤ -(b X * Real.sqrt c)) := by
      by_contra h0; push Not at h0
      have heq : probOddIcc X (fun N => syrLogProcess X c N ≤ -(b X * Real.sqrt c)) = 0 :=
        le_antisymm h0 (probOddIcc_nonneg _ _)
      have hzero : (1 / (b X) ^ 2) * Real.log (probOddIcc X (fun N => syrLogProcess X c N ≤ -(b X * Real.sqrt c))) = 0 := by
        rw [heq, Real.log_zero, mul_zero]
      linarith only [hd_odd.2, hzero, hε'_14]
    have hp_pos : 0 < probIcc X (fun n => syrLogProcessFull X c n ≤ -(b X * Real.sqrt c)) :=
      lt_of_lt_of_le (by positivity) hlb_prob
    have hlog_lb : -(1 / 2 : ℝ) - ε < (1 / (b X) ^ 2) *
        Real.log (probIcc X (fun n => syrLogProcessFull X c n ≤ -(b X * Real.sqrt c))) := by
      have hlog := Real.log_le_log (by positivity) hlb_prob
      rw [Real.log_mul (by norm_num) hodd_pos.ne', show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (b X) ^ 2)
      have hlog2_lt : Real.log 2 / (b X) ^ 2 < ε' / 4 := by
        have hb_log4 : Real.log 4 / (ε' / 4) ≤ b X := by
          have h1 : (⌈Real.log 4 / (ε' / 4)⌉₊ : ℝ) + 1 ≤ b X := by
            have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hb_ge)
            push_cast at this; linarith only [this]
          linarith only [Nat.le_ceil (Real.log 4 / (ε' / 4)), h1]
        have hlog2_le4 : Real.log 2 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
        have h1 : Real.log 4 ≤ (ε' / 4) * b X := by
          have := (div_le_iff₀ (by positivity : 0 < ε' / 4)).mp hb_log4; linarith only [this]
        rw [div_lt_iff₀ (sq_pos_of_pos hb_pos)]
        have h2 : Real.log 2 < (ε' / 4) * b X := lt_of_lt_of_le hlog2_le4 h1
        have h3 : (ε' / 4) * b X ≤ (ε' / 4) * (b X) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hb64]) (by positivity)
        linarith only [h2, h3]
      have hrew : (1 / (b X) ^ 2) * (-Real.log 2 + Real.log (probOddIcc X (fun N => syrLogProcess X c N ≤ -(b X * Real.sqrt c)))) =
          -(Real.log 2 / (b X) ^ 2) + (1 / (b X) ^ 2) * Real.log (probOddIcc X (fun N => syrLogProcess X c N ≤ -(b X * Real.sqrt c))) := by ring
      linarith only [hmul, hrew, hlog2_lt, hd_odd.1, hε'_pos, hε'_le]
    set E_hiS : ℕ → Prop := fun S => 2 * (m : ℝ) + ((1 - η) * b X) * Real.sqrt (2 * (m : ℝ)) ≤ (S : ℝ)
    set U_X : ℝ := Real.exp (-((1 - η) * b X) ^ 2 / (2 * (1 + δ))) +
      K_tv' * (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ))
    have hU_nn : 0 ≤ U_X := by dsimp only [U_X]; positivity
    have hshells : ∀ v < K₂ X,
        probOddIcc (X / 2 ^ v) (fun N => syrLogProcessFull X c (2 ^ v * N) ≤ -(b X * Real.sqrt c)) ≤ U_X := by
      intro v hv
      obtain ⟨hXv2, hm_le_c', hpow_Xv⟩ := hshell_geom hX16 hL_pos hK₂.2.1 hv
      have hinc : probOddIcc (X / 2 ^ v) (fun N => syrLogProcessFull X c (2 ^ v * N) ≤ -(b X * Real.sqrt c)) ≤
          probOddIcc (X / 2 ^ v) (fun N => E_hiS (syracuseVals m N).sum) := by
        refine probOddIcc_mono (X / 2 ^ v) fun N hN hE => ?_
        have hodd : Odd N := (Finset.mem_filter.mp hN).2
        rw [syrLogProcessFull_pow_two_mul (by omega : 2 ≤ X) hodd] at hE
        have hv_shift : (v : ℝ) / (Real.sqrt 2 * Real.sqrt (Real.log (X : ℝ))) ≤ η * b X * Real.sqrt c := by
          have h1 : (v : ℝ) / (Real.sqrt 2 * Real.sqrt (Real.log (X : ℝ))) ≤
              (K₂ X : ℝ) / (Real.sqrt 2 * Real.sqrt (Real.log (X : ℝ))) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr hv.le) (by positivity)
          linarith only [h1, hK₂.2.2, h1_le_ηbc]
        have hE_syr : syrLogProcess X c N ≤ -((1 - η) * b X * Real.sqrt c) := by linarith only [hE, hv_shift]
        obtain ⟨herr_nn, hdec⟩ := syrLogProcess_decomp (c := c) (by omega : 2 ≤ X) hodd
        rw [hdec] at hE_syr
        have hterm_nn : 0 ≤ (Real.log (syracuseIter m N : ℝ) -
            (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2)) /
            (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) := by positivity
        have hwalk : (2 * (m : ℝ) - ((syracuseVals m N).sum : ℝ)) / Real.sqrt (2 * Real.log (X : ℝ)) ≤
            -((1 - η) * b X * Real.sqrt c) := by linarith only [hE_syr, hterm_nn]
        have hmul := (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.log (X : ℝ)))).mp hwalk
        have h1 := mul_le_mul_of_nonneg_left hrt_le_c (by nlinarith only [hb_pos, hη18] : 0 ≤ (1 - η) * b X)
        dsimp only [E_hiS]
        linarith only [hmul, h1, show -((1 - η) * b X * Real.sqrt c) * Real.sqrt (2 * Real.log (X : ℝ)) =
          -(((1 - η) * b X) * (Real.sqrt c * Real.sqrt (2 * Real.log (X : ℝ)))) by ring]
      have htv_hi := (abs_le.mp (htv' (m := m) hXv2 hm_le_c' E_hiS)).2
      have hup_law := (hsharp_u (by omega : 1 ≤ m) (u := (1 - η) * b X) (by nlinarith only [hb64, hη18])
        (le_trans (by nlinarith only [hb_pos, hη_pos]) hb_sm)).1
      change syrSumLaw m E_hiS ≤ _ at hup_law
      have hmul_err := mul_le_mul_of_nonneg_left hpow_Xv hK_tv'_pos.le
      dsimp only [U_X]
      linarith only [hinc, htv_hi, hup_law, hmul_err,
        show K_tv' * ((2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ))) =
          K_tv' * (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) by ring]
    have htot := probIcc_le_pow_two_tail_add_uniform_odd (X := X) (K₂ := K₂ X) (by omega : 1 ≤ X)
      (fun n => syrLogProcessFull X c n ≤ -(b X * Real.sqrt c)) (U := U_X) hU_nn hshells
    obtain ⟨_, hexp_hi⟩ := mdp_exp_dominance hb64 hδ_pos hδ18 hη_pos hη18
    have hp_ub : probIcc X (fun n => syrLogProcessFull X c n ≤ -(b X * Real.sqrt c)) ≤
        2 * Real.exp (-((1 - η) * b X) ^ 2 / (2 * (1 + δ))) := by
      dsimp only [K₂, U_X] at htot
      have hE_nn : 0 ≤ Real.exp (-((1 - η) * b X) ^ 2 / (2 * (1 + δ))) := (Real.exp_pos _).le
      linarith only [htot, hK₂.1, herr, hexp_hi, hE_nn]
    have hlog_ub : (1 / (b X) ^ 2) * Real.log (probIcc X (fun n => syrLogProcessFull X c n ≤ -(b X * Real.sqrt c))) <
        -(1 / 2 : ℝ) + ε :=
      lt_of_lt_of_le (mdp_log_ub_step hε'_pos hb_ge' hp_pos hp_ub) (by linarith only [hε'_le])
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hlog_lb], by linarith only [hlog_ub]⟩
  exact Filter.eventually_atTop.mp hev

/-- **Theorem 3.5 (`syracuse_mdp_Icc`) — Exact Two-Sided Moderate Deviations Principle on ALL `[1, X]`
(`probIcc X`) `4.82×` Past Terras (`0 < c < 1 / log(4/3)`)**:
Using a growing `2^v`-shell cutoff `K₂(X) = ⌈(2 M^2 + 4) log(log X) / log 2⌉₊ + 4` whose omitted tail
`2^(-K₂(X)) ≤ (log X)^(-(2 M^2 + 4)) ≪ exp(-2 (b X)^2)` is uniformly negligible, ALL THREE moderate
deviation tails (upper, lower, and absolute) of `syrLogProcessFull X c n` on ALL `n ∈ [1, X]` satisfy
exact Gaussian quadratic rate `-(1 / 2)`! -/
theorem syracuse_mdp_Icc {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {b : ℕ → ℝ} (hb_top : Filter.Tendsto b Filter.atTop Filter.atTop)
    (hb_bd : ∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℕ in Filter.atTop, b X ≤ M * Real.sqrt (Real.log (Real.log (X : ℝ)))) :
    Filter.Tendsto (fun X : ℕ =>
      (1 / (b X) ^ 2) * Real.log (probIcc X (fun n => b X * Real.sqrt c ≤ syrLogProcessFull X c n)))
      Filter.atTop (nhds (-(1 / 2 : ℝ))) ∧
    Filter.Tendsto (fun X : ℕ =>
      (1 / (b X) ^ 2) * Real.log (probIcc X (fun n => syrLogProcessFull X c n ≤ -(b X * Real.sqrt c))))
      Filter.atTop (nhds (-(1 / 2 : ℝ))) ∧
    Filter.Tendsto (fun X : ℕ =>
      (1 / (b X) ^ 2) * Real.log (probIcc X (fun n => b X * Real.sqrt c ≤ |syrLogProcessFull X c n|)))
      Filter.atTop (nhds (-(1 / 2 : ℝ))) := by
  obtain ⟨M, hM_pos, hbd⟩ := hb_bd
  have hIcc_up := syracuse_mdp_Icc_upper hc0 hc_hi hb_top hM_pos hbd
  have hIcc_lo := syracuse_mdp_Icc_lower hc0 hc_hi hb_top hM_pos hbd
  -- Absolute tail on `probIcc X`:
  have hIcc_abs : Filter.Tendsto (fun X : ℕ =>
      (1 / (b X) ^ 2) * Real.log (probIcc X (fun n => b X * Real.sqrt c ≤ |syrLogProcessFull X c n|)))
      Filter.atTop (nhds (-(1 / 2 : ℝ))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    set ε' : ℝ := min ε (1 / 4)
    have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
    have hε'_le : ε' ≤ ε := min_le_left _ _
    have hε'_14 : ε' ≤ 1 / 4 := min_le_right _ _
    obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hIcc_up (ε' / 2) (by positivity)
    obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp hIcc_lo (ε' / 2) (by positivity)
    obtain ⟨X₃, hX₃⟩ := Filter.eventually_atTop.mp (hb_top.eventually_ge_atTop (max 4 (Real.sqrt (2 * Real.log 2 / ε') + 1)))
    refine ⟨max (max X₁ X₂) X₃, fun X hX => ?_⟩
    have hb_ge : max 4 (Real.sqrt (2 * Real.log 2 / ε') + 1) ≤ b X := hX₃ X (le_trans (le_max_right _ _) hX)
    have hb4 : 4 ≤ b X := le_trans (le_max_left _ _) hb_ge
    have hb_pos : 0 < b X := by linarith only [hb4]
    have hd1 := hX₁ X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
    have hd2 := hX₂ X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
    rw [Real.dist_eq, abs_lt] at hd1 hd2
    set p_up := probIcc X (fun n => b X * Real.sqrt c ≤ syrLogProcessFull X c n)
    set p_lo := probIcc X (fun n => syrLogProcessFull X c n ≤ -(b X * Real.sqrt c))
    set p_abs := probIcc X (fun n => b X * Real.sqrt c ≤ |syrLogProcessFull X c n|)
    have hup_le : p_up ≤ p_abs := by
      dsimp only [p_up, p_abs]; unfold probIcc
      refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun n hn => ?_)) (Nat.cast_nonneg _)
      simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, le_trans hn.2 (le_abs_self _)⟩
    have hsum_ge : p_abs ≤ p_up + p_lo := by
      dsimp only [p_up, p_lo, p_abs]; unfold probIcc; rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [← Nat.cast_add]; refine Nat.cast_le.mpr ?_
      have hsub : (@Finset.filter ℕ (fun n => b X * Real.sqrt c ≤ |syrLogProcessFull X c n|) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) ⊆
          (@Finset.filter ℕ (fun n => b X * Real.sqrt c ≤ syrLogProcessFull X c n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) ∪
          (@Finset.filter ℕ (fun n => syrLogProcessFull X c n ≤ -(b X * Real.sqrt c)) (fun _ => Classical.propDecidable _) (Finset.Icc 1 X)) := by
        intro n hn; simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
        rcases le_abs.mp hn.2 with h1 | h2
        · exact Or.inl ⟨hn.1, h1⟩
        · exact Or.inr ⟨hn.1, by linarith only [h2]⟩
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hup_pos : 0 < p_up := by
      by_contra h0; push Not at h0
      have hnn : 0 ≤ p_up := by dsimp only [p_up]; unfold probIcc; positivity
      have heq : p_up = 0 := le_antisymm h0 hnn
      have hzero : (1 / (b X) ^ 2) * Real.log p_up = 0 := by rw [heq, Real.log_zero, mul_zero]
      linarith only [hd1.2, hzero, hε'_14]
    have hlog2_small : Real.log 2 / (b X) ^ 2 < ε' / 2 := by
      have h1 : Real.sqrt (2 * Real.log 2 / ε') < b X := by
        have := le_trans (le_max_right _ _) hb_ge; linarith only [this]
      have hsq : 2 * Real.log 2 / ε' < (b X) ^ 2 := by
        have h := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at h
      rw [div_lt_iff₀ (sq_pos_of_pos hb_pos)]
      have := (div_lt_iff₀ hε'_pos).mp hsq; linarith only [this]
    have hlb : -(1 / 2 : ℝ) - ε < (1 / (b X) ^ 2) * Real.log p_abs := by
      have hlog := Real.log_le_log hup_pos hup_le
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (b X) ^ 2)
      linarith only [hmul, hd1.1, hε'_pos, hε'_le]
    have hub : (1 / (b X) ^ 2) * Real.log p_abs < -(1 / 2 : ℝ) + ε := by
      have hmax_le : p_abs ≤ 2 * max p_up p_lo := by
        linarith only [hsum_ge, le_max_left p_up p_lo, le_max_right p_up p_lo]
      have hmax_pos : 0 < max p_up p_lo := lt_of_lt_of_le hup_pos (le_max_left _ _)
      have hlog := Real.log_le_log (lt_of_lt_of_le hup_pos hup_le) hmax_le
      rw [Real.log_mul (by norm_num) hmax_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (b X) ^ 2)
      have hlog_max : (1 / (b X) ^ 2) * Real.log (max p_up p_lo) < -(1 / 2 : ℝ) + ε' / 2 := by
        rcases le_total p_up p_lo with hle | hle
        · rw [max_eq_right hle]; linarith only [hd2.2]
        · rw [max_eq_left hle]; linarith only [hd1.2]
      have hrew : (1 / (b X) ^ 2) * (Real.log 2 + Real.log (max p_up p_lo)) =
          Real.log 2 / (b X) ^ 2 + (1 / (b X) ^ 2) * Real.log (max p_up p_lo) := by ring
      linarith only [hmul, hrew, hlog2_small, hlog_max, hε'_le]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hlb], by linarith only [hub]⟩
  exact ⟨hIcc_up, hIcc_lo, hIcc_abs⟩

end ModerateDeviationsPastTerras

/-!
## §4. Exact Terras Stopping-Time Large Deviations Rate Function (`StoppingTimeSpectrum` Bridge)
-/

section TerrasStoppingTimeLDP

/-- Exact Terras stopping-time survival tail density `P(σ_c > K) = 1 - ∑_{j=1}^K terrasDensity j`. -/
noncomputable def terrasTailDensity (K : ℕ) : ℝ :=
  1 - terrasCumDensity K

/-- **Exact Identification of Terras's Shannon-Entropy Decay Rate with the Binary Cramér Rate**:
`terrasEntropyRate = -binRate (Real.log 2 / Real.log 3)` (`≈ -0.034688` nats/step). -/
theorem terrasEntropyRate_eq_neg_binRate :
    terrasEntropyRate = -binRate (Real.log 2 / Real.log 3) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hp0 : 0 < Real.log 2 / Real.log 3 := div_pos hlog2_pos hlog3_pos
  have hp1 : Real.log 2 / Real.log 3 < 1 :=
    (div_lt_one hlog3_pos).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  rw [binRate_eq_log_two_sub_binEntropy hp0 hp1]
  unfold terrasEntropyRate
  ring

/-- **Theorem 4.1 (`terras_fiber_ldp_rate`) — Exact Terras Stopping-Time Fiber LDP Rate**:
along the Beatty stopping-time spectrum `B(o) = ⌊o · log₂ 3⌋ + 1`,
`(1 / B(o)) * log (terrasDensity (B(o))) → -binRate (log 2 / log 3)`. -/
theorem terras_fiber_ldp_rate :
    Filter.Tendsto
      (fun o : ℕ => (1 / (beatty32 o : ℝ)) * Real.log (terrasDensity (beatty32 o)))
      Filter.atTop (nhds (-binRate (Real.log 2 / Real.log 3))) := by
  rw [← terrasEntropyRate_eq_neg_binRate]
  exact tendsto_log_terrasDensity_div_beatty32.congr fun o => by ring

/-- Helper: every residue class modulo `2^j` has exactly `2^(K - j)` lifts in `Fin (2^K)`. -/
private theorem card_lifts_mod_pow_two_terras {j K : ℕ} (hjK : j ≤ K) (u : Fin (2 ^ j)) :
    ((Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => r.1 % 2 ^ j = u.1)).card = 2 ^ (K - j) := by
  have hpow : 2 ^ j * 2 ^ (K - j) = 2 ^ K := by rw [← pow_add, Nat.add_sub_of_le hjK]
  let f : Fin (2 ^ (K - j)) → Fin (2 ^ K) := fun q =>
    ⟨u.1 + 2 ^ j * q.1, by
      have h1 : 2 ^ j * (q.1 + 1) ≤ 2 ^ j * 2 ^ (K - j) := Nat.mul_le_mul_left _ q.isLt
      rw [Nat.mul_succ, hpow] at h1
      have := u.isLt; omega⟩
  have hbij :
      (Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => r.1 % 2 ^ j = u.1) =
      Finset.univ.image f := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hmod
      have hq_lt : r.1 / 2 ^ j < 2 ^ (K - j) := by
        apply Nat.div_lt_of_lt_mul
        rw [hpow]; exact r.isLt
      refine ⟨⟨r.1 / 2 ^ j, hq_lt⟩, Fin.ext ?_⟩
      dsimp only [f]
      have hdm := Nat.mod_add_div r.1 (2 ^ j)
      rw [hmod] at hdm; exact hdm
    · rintro ⟨q, rfl⟩
      dsimp only [f]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt u.isLt]
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro q₁ q₂ h
    have hval : u.1 + 2 ^ j * q₁.1 = u.1 + 2 ^ j * q₂.1 := congrArg Fin.val h
    have hmul : 2 ^ j * q₁.1 = 2 ^ j * q₂.1 := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) hmul)

/-- Helper: exact binomial upper bound `C(K, j) / 2^K ≤ exp(-K * binRate (j / K))` for all `K ≥ 1` and `j ≤ K`. -/
private theorem choose_div_pow_two_le_exp_neg_binRate {K j : ℕ} (hK : 1 ≤ K) (hjK : j ≤ K) :
    (Nat.choose K j : ℝ) / (2 : ℝ) ^ K ≤ Real.exp (-(K : ℝ) * binRate ((j : ℝ) / (K : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h2K : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · rw [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_div, binRate_zero, h2K,
        one_div, ← Real.exp_neg, neg_mul]
  · rcases eq_or_lt_of_le hjK with rfl | hj_lt
    · rw [Nat.choose_self, Nat.cast_one, div_self hK_pos.ne', binRate_one, h2K,
          one_div, ← Real.exp_neg, neg_mul]
    · have hp0 : 0 < (j : ℝ) / (K : ℝ) := div_pos (Nat.cast_pos.mpr hj_pos) hK_pos
      have hp1 : (j : ℝ) / (K : ℝ) < 1 := (div_lt_one hK_pos).mpr (Nat.cast_lt.mpr hj_lt)
      have hsand := (choose_binEntropy_sandwich hj_pos hj_lt).2
      calc (Nat.choose K j : ℝ) / (2 : ℝ) ^ K
          ≤ Real.exp ((K : ℝ) * binEntropy ((j : ℝ) / (K : ℝ))) / Real.exp ((K : ℝ) * Real.log 2) := by
            rw [← h2K]; exact div_le_div_of_nonneg_right hsand (by positivity)
        _ = Real.exp ((K : ℝ) * binEntropy ((j : ℝ) / (K : ℝ)) - (K : ℝ) * Real.log 2) := (Real.exp_sub _ _).symm
        _ = Real.exp (-(K : ℝ) * binRate ((j : ℝ) / (K : ℝ))) := by
            rw [binRate_eq_log_two_sub_binEntropy hp0 hp1]; congr 1; ring

/-- Helper: exact `2^K`-residue upper bound on the survival tail `terrasTailDensity K`. -/
private theorem terrasTailDensity_le_surv_card_div {K : ℕ} (hK1 : 1 ≤ K) :
    terrasTailDensity K ≤
      (((Finset.univ : Finset (Fin (2 ^ K))).filter
        (fun r => 2 ^ K ≤ 3 ^ compOddCount K r.1)).card : ℝ) / (2 : ℝ) ^ K := by
  let surv : Finset (Fin (2 ^ K)) :=
    Finset.univ.filter fun r => ∀ j, 1 ≤ j → j ≤ K → 2 ^ j ≤ 3 ^ compOddCount j r.1
  let stopJ : ℕ → Finset (Fin (2 ^ K)) := fun j =>
    Finset.univ.filter fun r => HasFiniteCoeffStoppingTime r.1 ∧ coeffStoppingTime r.1 = j
  have hpart_univ :
      (Finset.univ : Finset (Fin (2 ^ K))) = surv ∪ (Finset.Icc 1 K).biUnion stopJ := by
    ext r
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc,
      surv, stopJ, Finset.mem_filter, true_and, true_iff]
    by_cases hall : ∀ j, 1 ≤ j → j ≤ K → 2 ^ j ≤ 3 ^ compOddCount j r.1
    · left; exact hall
    · right
      push Not at hall
      rcases hall with ⟨j₀, hj₀1, hj₀K, hlt⟩
      have hc : HasFiniteCoeffStoppingTime r.1 := ⟨j₀, hj₀1, hlt⟩
      exact ⟨coeffStoppingTime r.1, ⟨coeffStoppingTime_pos hc, le_trans (coeffStoppingTime_le hj₀1 hlt) hj₀K⟩,
        hc, rfl⟩
  have hdisj_surv : Disjoint surv ((Finset.Icc 1 K).biUnion stopJ) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [surv, Finset.mem_filter, Finset.mem_univ, true_and] at hr1
    simp only [Finset.mem_biUnion, Finset.mem_Icc, stopJ, Finset.mem_filter, Finset.mem_univ, true_and] at hr2
    rcases hr2 with ⟨j, ⟨hj1, hjK⟩, hc, hcj⟩
    have hpow := pow_three_lt_pow_two_coeffStoppingTime hc
    rw [hcj] at hpow
    have hge := hr1 j hj1 hjK
    omega
  have hdisj_J : Set.PairwiseDisjoint (↑(Finset.Icc 1 K) : Set ℕ) stopJ := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [stopJ, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hstopJ_card : ∀ j ∈ Finset.Icc 1 K, (stopJ j).card = 2 ^ (K - j) * (terrasStopClasses j).card := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
    have hbi : stopJ j = (terrasStopClasses j).biUnion
        (fun u => (Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => r.1 % 2 ^ j = u.1)) := by
      ext r
      simp only [stopJ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h
        exact ⟨⟨r.1 % 2 ^ j, Nat.mod_lt r.1 (Nat.two_pow_pos j)⟩,
          (coeffStoppingTime_eq_iff_mem_terrasStopClasses hj1 r.1).mp h, rfl⟩
      · rintro ⟨u, hu, hmod⟩
        refine (coeffStoppingTime_eq_iff_mem_terrasStopClasses hj1 r.1).mpr ?_
        have hfin : (⟨r.1 % 2 ^ j, Nat.mod_lt r.1 (Nat.two_pow_pos j)⟩ : Fin (2 ^ j)) = u := Fin.ext hmod
        rwa [hfin]
    rw [hbi, Finset.card_biUnion]
    · calc ∑ u ∈ terrasStopClasses j,
            ((Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => r.1 % 2 ^ j = u.1)).card
          = ∑ _u ∈ terrasStopClasses j, 2 ^ (K - j) :=
            Finset.sum_congr rfl fun u _ => card_lifts_mod_pow_two_terras hjK u
        _ = (terrasStopClasses j).card * 2 ^ (K - j) := by simp
        _ = 2 ^ (K - j) * (terrasStopClasses j).card := mul_comm _ _
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r h1 h2
      have hm1 := (Finset.mem_filter.mp h1).2
      have hm2 := (Finset.mem_filter.mp h2).2
      exact hne (Fin.ext (hm1.symm.trans hm2))
  have htot : 2 ^ K = surv.card + ∑ j ∈ Finset.Icc 1 K, 2 ^ (K - j) * (terrasStopClasses j).card := by
    have h1 := congrArg Finset.card hpart_univ
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj_surv,
        Finset.card_biUnion hdisj_J] at h1
    exact h1.trans (by congr 1; exact Finset.sum_congr rfl hstopJ_card)
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hsum_eq : (surv.card : ℝ) / (2 : ℝ) ^ K + terrasCumDensity K = 1 := by
    have hR : (2 : ℝ) ^ K = (surv.card : ℝ) +
        ∑ j ∈ Finset.Icc 1 K, (2 : ℝ) ^ (K - j) * ((terrasStopClasses j).card : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) htot
      push_cast at this; exact this
    have hdiv : (surv.card : ℝ) / (2 : ℝ) ^ K +
        (∑ j ∈ Finset.Icc 1 K, (2 : ℝ) ^ (K - j) * ((terrasStopClasses j).card : ℝ)) / (2 : ℝ) ^ K = 1 := by
      rw [← add_div, ← hR, div_self h2K_pos.ne']
    have hcum_eq : (∑ j ∈ Finset.Icc 1 K, (2 : ℝ) ^ (K - j) * ((terrasStopClasses j).card : ℝ)) / (2 : ℝ) ^ K =
        terrasCumDensity K := by
      unfold terrasCumDensity terrasDensity
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
      have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - j) * (2 : ℝ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjK]
      rw [hpow, mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ (K - j) ≠ 0)]
    linarith only [hdiv, hcum_eq]
  have hdiff_eq : terrasTailDensity K = (surv.card : ℝ) / (2 : ℝ) ^ K := by
    unfold terrasTailDensity; linarith only [hsum_eq]
  rw [hdiff_eq]
  have hsub : surv ⊆
      (Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => 2 ^ K ≤ 3 ^ compOddCount K r.1) := by
    intro r hr
    simp only [surv, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr K hK1 le_rfl
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) (by positivity)

/-- Helper: `terrasTailDensity K ≤ (K + 1) * exp(-K * binRate (log 2 / log 3))` for every `K ≥ 1`. -/
private theorem terrasTailDensity_le_poly_exp {K : ℕ} (hK1 : 1 ≤ K) :
    terrasTailDensity K ≤ ((K + 1 : ℕ) : ℝ) * Real.exp (-(K : ℝ) * binRate (Real.log 2 / Real.log 3)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hθ_half : (1 / 2 : ℝ) < Real.log 2 / Real.log 3 := by
    rw [div_lt_div_iff₀ (by norm_num) hlog3_pos, one_mul,
        show Real.log 2 * 2 = Real.log (2 ^ (2 : ℕ) : ℝ) by rw [Real.log_pow]; norm_num; ring]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hθ_lt1 : Real.log 2 / Real.log 3 < 1 :=
    (div_lt_one hlog3_pos).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  set o₀ : ℕ := ⌈(K : ℝ) * (Real.log 2 / Real.log 3)⌉₊
  set S : Finset (Fin (2 ^ K)) :=
    Finset.univ.filter (fun r => 2 ^ K ≤ 3 ^ compOddCount K r.1)
  have hsub : S ⊆ (Finset.Icc o₀ K).biUnion
      (fun j => (Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => compOddCount K r.1 = j)) := by
    intro r hr
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc] at hr ⊢
    refine ⟨compOddCount K r.1, ⟨?_, compOddCount_le K r.1⟩, rfl⟩
    have hR : ((2 : ℝ) ^ K) ≤ (3 : ℝ) ^ (compOddCount K r.1) := by exact_mod_cast hr
    have hlog := Real.log_le_log (by positivity) hR
    rw [Real.log_pow, Real.log_pow] at hlog
    have hdiv : (K : ℝ) * (Real.log 2 / Real.log 3) ≤ (compOddCount K r.1 : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ hlog3_pos]; exact hlog
    exact Nat.ceil_le.mpr hdiv
  have hcard_le : (S.card : ℝ) / (2 : ℝ) ^ K ≤
      ∑ j ∈ Finset.Icc o₀ K, (Nat.choose K j : ℝ) / (2 : ℝ) ^ K := by
    have hnat : S.card ≤ ∑ j ∈ Finset.Icc o₀ K, Nat.choose K j := by
      calc S.card
          ≤ ((Finset.Icc o₀ K).biUnion
              (fun j => (Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => compOddCount K r.1 = j))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ j ∈ Finset.Icc o₀ K,
              ((Finset.univ : Finset (Fin (2 ^ K))).filter (fun r => compOddCount K r.1 = j)).card :=
            Finset.card_biUnion_le
        _ = ∑ j ∈ Finset.Icc o₀ K, Nat.choose K j :=
            Finset.sum_congr rfl fun j _ => card_compOddCount_eq K j
    have hR : (S.card : ℝ) ≤ ∑ j ∈ Finset.Icc o₀ K, (Nat.choose K j : ℝ) := by
      exact_mod_cast hnat
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hR (by positivity)
  have hterm_le : ∀ j ∈ Finset.Icc o₀ K,
      (Nat.choose K j : ℝ) / (2 : ℝ) ^ K ≤ Real.exp (-(K : ℝ) * binRate (Real.log 2 / Real.log 3)) := by
    intro j hj
    have hjo : o₀ ≤ j := (Finset.mem_Icc.mp hj).1
    have hjK : j ≤ K := (Finset.mem_Icc.mp hj).2
    have hθ_le : Real.log 2 / Real.log 3 ≤ (j : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hK_pos, mul_comm]
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hjo)
    have hrate_le : binRate (Real.log 2 / Real.log 3) ≤ binRate ((j : ℝ) / (K : ℝ)) :=
      binRate_strictMonoOn.monotoneOn ⟨hθ_half.le, hθ_lt1.le⟩
        ⟨le_trans hθ_half.le hθ_le, (div_le_one hK_pos).mpr (Nat.cast_le.mpr hjK)⟩ hθ_le
    calc (Nat.choose K j : ℝ) / (2 : ℝ) ^ K
        ≤ Real.exp (-(K : ℝ) * binRate ((j : ℝ) / (K : ℝ))) := choose_div_pow_two_le_exp_neg_binRate hK1 hjK
      _ ≤ Real.exp (-(K : ℝ) * binRate (Real.log 2 / Real.log 3)) :=
          Real.exp_le_exp.mpr (by nlinarith only [hrate_le, hK_pos])
  have hcard_Icc : ((Finset.Icc o₀ K).card : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
    have hsubI : Finset.Icc o₀ K ⊆ Finset.Icc 0 K := Finset.Icc_subset_Icc_left (Nat.zero_le o₀)
    have hnat : (Finset.Icc o₀ K).card ≤ K + 1 := by
      calc (Finset.Icc o₀ K).card ≤ (Finset.Icc 0 K).card := Finset.card_le_card hsubI
        _ = K + 1 := by simp
    exact_mod_cast hnat
  calc terrasTailDensity K
      ≤ (S.card : ℝ) / (2 : ℝ) ^ K := terrasTailDensity_le_surv_card_div hK1
    _ ≤ ∑ j ∈ Finset.Icc o₀ K, (Nat.choose K j : ℝ) / (2 : ℝ) ^ K := hcard_le
    _ ≤ ∑ _j ∈ Finset.Icc o₀ K, Real.exp (-(K : ℝ) * binRate (Real.log 2 / Real.log 3)) :=
        Finset.sum_le_sum hterm_le
    _ = ((Finset.Icc o₀ K).card : ℝ) * Real.exp (-(K : ℝ) * binRate (Real.log 2 / Real.log 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((K + 1 : ℕ) : ℝ) * Real.exp (-(K : ℝ) * binRate (Real.log 2 / Real.log 3)) :=
        mul_le_mul_of_nonneg_right hcard_Icc (Real.exp_pos _).le

/-- **Theorem 4.2 (`terras_stoppingTime_tail_ldp`) — Exact Terras Stopping-Time Survival-Tail LDP**:
the Terras survival tail `terrasTailDensity K = 1 - terrasCumDensity K` decays at the EXACT
exponential rate `-binRate (log 2 / log 3)`:
`(1 / K) * log (terrasTailDensity K) → -binRate (log 2 / log 3)` as `K → ∞`! -/
theorem terras_stoppingTime_tail_ldp :
    Filter.Tendsto
      (fun K : ℕ => (1 / (K : ℝ)) * Real.log (terrasTailDensity K))
      Filter.atTop (nhds (-binRate (Real.log 2 / Real.log 3))) := by
  let o : ℕ → ℕ := fun K => Nat.log 3 (2 ^ K) + 1
  have ho_bounds : ∀ K : ℕ, 1 ≤ K → K < beatty32 (o K) ∧ beatty32 (o K) ≤ K + 2 := by
    intro K hK1
    have hlt3 : 2 ^ K < 3 ^ (o K) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) (2 ^ K)
    have hle3 : 3 ^ (o K - 1) ≤ 2 ^ K := by
      dsimp only [o]; simp only [Nat.add_sub_cancel]; exact Nat.pow_log_le_self 3 (by positivity)
    have hK_lt : K < beatty32 (o K) := by
      have hpow : 2 ^ K < 2 ^ beatty32 (o K) := lt_trans hlt3 (three_pow_lt_two_pow_beatty32 (o K))
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    have hle_K2 : beatty32 (o K) ≤ K + 2 := by
      have h3o : 3 ^ (o K) = 3 * 3 ^ (o K - 1) := by
        have : o K = (o K - 1) + 1 := by dsimp only [o]; omega
        conv_lhs => rw [this, pow_succ']
      have hpow : 2 ^ (beatty32 (o K) - 1) < 2 ^ (K + 2) := by
        calc 2 ^ (beatty32 (o K) - 1) ≤ 3 ^ (o K) := two_pow_pred_le_three_pow (o K)
          _ = 3 * 3 ^ (o K - 1) := h3o
          _ ≤ 3 * 2 ^ K := Nat.mul_le_mul_left 3 hle3
          _ < 4 * 2 ^ K := by have := Nat.two_pow_pos K; omega
          _ = 2 ^ (K + 2) := by rw [pow_add]; ring
      have hlt_sub : beatty32 (o K) - 1 < K + 2 :=
        (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
      omega
    exact ⟨hK_lt, hle_K2⟩
  have ho_top : Filter.Tendsto o Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨2 * M, fun K hK => ?_⟩
    have hpow : 3 ^ M ≤ 2 ^ K := by
      calc 3 ^ M ≤ 4 ^ M := Nat.pow_le_pow_left (by norm_num) M
        _ = (2 ^ 2) ^ M := by norm_num
        _ = 2 ^ (2 * M) := (pow_mul 2 2 M).symm
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
    have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 3) hpow
    dsimp only [o]; omega
  have hratio_one : Filter.Tendsto (fun K : ℕ => (beatty32 (o K) : ℝ) / (K : ℝ)) Filter.atTop (nhds 1) := by
    have hhi : Filter.Tendsto (fun K : ℕ => (1 : ℝ) + 2 / (K : ℝ)) Filter.atTop (nhds 1) := by
      have h2div : Filter.Tendsto (fun K : ℕ => (2 : ℝ) / (K : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [add_zero] using tendsto_const_nhds.add h2div
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with K hK1
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
      rw [one_le_div hK_pos]
      exact Nat.cast_le.mpr (ho_bounds K hK1).1.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with K hK1
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
      have hle : (beatty32 (o K) : ℝ) ≤ (K : ℝ) + 2 := by exact_mod_cast (ho_bounds K hK1).2
      rw [show (1 : ℝ) + 2 / (K : ℝ) = ((K : ℝ) + 2) / (K : ℝ) by field_simp [hK_pos.ne']]
      exact div_le_div_of_nonneg_right hle hK_pos.le
  have hlo_lim : Filter.Tendsto (fun K : ℕ =>
      ((beatty32 (o K) : ℝ) / (K : ℝ)) *
        ((1 / (beatty32 (o K) : ℝ)) * Real.log (terrasDensity (beatty32 (o K)))))
      Filter.atTop (nhds (-binRate (Real.log 2 / Real.log 3))) := by
    simpa only [one_mul, Function.comp_apply] using hratio_one.mul (terras_fiber_ldp_rate.comp ho_top)
  have hhi_lim : Filter.Tendsto (fun K : ℕ =>
      Real.log ((K + 1 : ℕ) : ℝ) / (K : ℝ) - binRate (Real.log 2 / Real.log 3))
      Filter.atTop (nhds (-binRate (Real.log 2 / Real.log 3))) := by
    simpa only [zero_sub] using tendsto_log_add_one_div_ldp.sub tendsto_const_nhds
  -- Lower bound: `terrasDensity (beatty32 (o K)) ≤ terrasTailDensity K` for all `K ≥ 1`:
  have hdens_le_tail : ∀ K : ℕ, 1 ≤ K → terrasDensity (beatty32 (o K)) ≤ terrasTailDensity K := by
    intro K hK1
    set k := beatty32 (o K)
    have hK_lt : K < k := (ho_bounds K hK1).1
    have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hsub : Finset.Icc 1 K ⊆ (Finset.Icc 1 k).erase k := by
      intro j hj
      simp only [Finset.mem_Icc, Finset.mem_erase] at hj ⊢
      exact ⟨by omega, hj.1, by omega⟩
    have hsum_le : terrasCumDensity K ≤ terrasCumDensity k - terrasDensity k := by
      unfold terrasCumDensity
      calc ∑ j ∈ Finset.Icc 1 K, terrasDensity j
          ≤ ∑ j ∈ (Finset.Icc 1 k).erase k, terrasDensity j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by unfold terrasDensity; positivity
        _ = (∑ j ∈ Finset.Icc 1 k, terrasDensity j) - terrasDensity k := Finset.sum_erase_eq_sub hk_mem
    have hcum_le1 : terrasCumDensity k ≤ 1 := by
      have := (one_sub_terrasCumDensity_le k).1; linarith only [this]
    unfold terrasTailDensity
    linarith only [hsum_le, hcum_le1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with K hK1
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have hk_pos : (0 : ℝ) < (beatty32 (o K) : ℝ) := Nat.cast_pos.mpr (beatty32_pos (o K))
    have htd_pos : 0 < terrasDensity (beatty32 (o K)) := terrasDensity_pos_of_isBeatty32 (o K)
    have hlog := Real.log_le_log htd_pos (hdens_le_tail K hK1)
    have hrew : ((beatty32 (o K) : ℝ) / (K : ℝ)) *
        ((1 / (beatty32 (o K) : ℝ)) * Real.log (terrasDensity (beatty32 (o K)))) =
        (1 / (K : ℝ)) * Real.log (terrasDensity (beatty32 (o K))) := by
      field_simp [hk_pos.ne', hK_pos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 1] with K hK1
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
    have htail_pos : 0 < terrasTailDensity K :=
      lt_of_lt_of_le (terrasDensity_pos_of_isBeatty32 (o K)) (hdens_le_tail K hK1)
    have hlog := Real.log_le_log htail_pos (terrasTailDensity_le_poly_exp hK1)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ))
    have hrew : (1 / (K : ℝ)) * (Real.log ((K + 1 : ℕ) : ℝ) + -(K : ℝ) * binRate (Real.log 2 / Real.log 3)) =
        Real.log ((K + 1 : ℕ) : ℝ) / (K : ℝ) - binRate (Real.log 2 / Real.log 3) := by
      field_simp [hK_pos.ne']; ring
    linarith only [hmul, hrew]

end TerrasStoppingTimeLDP

end
