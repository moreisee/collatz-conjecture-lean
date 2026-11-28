module

public import Collatz.Core
public import Collatz.Terras
public import Collatz.StoppingTimeEquality
public import Collatz.StoppingTimePowerSaving
public import Collatz.CollatzArcsineLaw
public import Collatz.CollatzCLT
public import Collatz.CollatzDonskerReflection
public import Collatz.CollatzDonskerTightness
public import Collatz.CollatzLocalTimeAndSignChanges
public import Collatz.CollatzMultiBlockTV
public import Collatz.CollatzRenewalAndInspectionParadox
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The Sharp Terras–Cramér–Ballot `Θ(k^{-3/2} ρ_*^k)` Stopping-Time Survival Law

This module proves the **exact two-sided `Θ(k^{-3/2} ρ_*^k)` asymptotic law** for the Collatz
coefficient stopping-time survival probability `ℙ(σ_coeff(n) > k)` (Terras 1976), lifting it
both to `ℕ` on `[1, X]` up to the sharp `1 / log(2 / ρ_*)` Terras horizon and into the
full `4.82×`-past-Terras (`0 < c < 2 / log(4/3)`) shifted-window regime via `CollatzMultiBlockTV`.
-/

@[expose] public section

namespace TerrasCramerBallotSurvivalLaw

open scoped BigOperators

/-! ## Part 1: Exact `Bern(1/2) → Bern(θ)` Exponential Tilting Identity & Cramér Survival Base `ρ_*` -/

section CramerTiltingAndModTwoPow

/-- The Cramér critical odd-step density `θ_* := log 2 / log 3 ≈ 0.6309297536`. -/
noncomputable def thetaCramer : ℝ := Real.log 2 / Real.log 3

/-- Binary Shannon entropy (in bits) `H_2(p) := -(p log p + (1 - p) log(1 - p)) / log 2`. -/
noncomputable def binEntropy2 (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2

/-- The Cramér exponential survival base `ρ_* := (1/2) θ_*^{-θ_*} (1 - θ_*)^{ -(1 - θ_*)} ≈ 0.9659065532`. -/
noncomputable def rhoCramer : ℝ :=
  (1 / 2 : ℝ) * thetaCramer ^ (-thetaCramer) * (1 - thetaCramer) ^ (-(1 - thetaCramer))

/-- Tight rational bounds on `thetaCramer = log 2 / log 3`. -/
theorem thetaCramer_tight_bounds :
    (6309 / 10000 : ℝ) < thetaCramer ∧ thetaCramer < (631 / 1000 : ℝ) := by
  have hl2_lo := Real.log_two_gt_d9
  have hl2_hi := Real.log_two_lt_d9
  have hl3_lo := Real.log_three_gt_d9
  have hl3_hi := Real.log_three_lt_d9
  have hl3_pos : 0 < Real.log 3 := by linarith only [hl3_lo]
  unfold thetaCramer
  constructor
  · rw [lt_div_iff₀ hl3_pos]; nlinarith only [hl2_lo, hl3_hi]
  · rw [div_lt_iff₀ hl3_pos]; nlinarith only [hl2_hi, hl3_lo]

/-- Standard bounds `1 / 2 < thetaCramer < 2 / 3`. -/
theorem thetaCramer_bounds : (1 / 2 : ℝ) < thetaCramer ∧ thetaCramer < (2 / 3 : ℝ) := by
  have h := thetaCramer_tight_bounds
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- Strict positivity of `thetaCramer` and `1 - thetaCramer`. -/
theorem thetaCramer_pos_and_lt_one : 0 < thetaCramer ∧ thetaCramer < 1 := by
  have h := thetaCramer_bounds
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- The Cramér tilt decay ratio `(1 - θ_*) / θ_*` lies strictly in `(0, 2/3)`. -/
theorem one_sub_thetaCramer_div_bounds :
    0 < (1 - thetaCramer) / thetaCramer ∧ (1 - thetaCramer) / thetaCramer < (2 / 3 : ℝ) := by
  have h := thetaCramer_tight_bounds
  have hpos : 0 < thetaCramer := by linarith only [h.1]
  constructor
  · exact div_pos (by linarith only [h.2]) hpos
  · rw [div_lt_iff₀ hpos]; linarith only [h.1]

theorem rhoCramer_pos : 0 < rhoCramer := by
  have h01 := thetaCramer_pos_and_lt_one
  have h1m : 0 < 1 - thetaCramer := by linarith only [h01.2]
  unfold rhoCramer
  exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos h01.1 _)) (Real.rpow_pos_of_pos h1m _)

/-- Exact formula for `Real.log rhoCramer`. -/
theorem log_rhoCramer_eq :
    Real.log rhoCramer =
      -Real.log 2 - thetaCramer * Real.log thetaCramer - (1 - thetaCramer) * Real.log (1 - thetaCramer) := by
  have h01 := thetaCramer_pos_and_lt_one
  have h1m : 0 < 1 - thetaCramer := by linarith only [h01.2]
  have hp1 : 0 < thetaCramer ^ (-thetaCramer) := Real.rpow_pos_of_pos h01.1 _
  have hp2 : 0 < (1 - thetaCramer) ^ (-(1 - thetaCramer)) := Real.rpow_pos_of_pos h1m _
  unfold rhoCramer
  rw [Real.log_mul (mul_pos (by norm_num) hp1).ne' hp2.ne', Real.log_mul (by norm_num) hp1.ne',
    Real.log_rpow h01.1, Real.log_rpow h1m, one_div, Real.log_inv]
  ring

/-- Exact entropy identity `rhoCramer = 2 ^ (binEntropy2 thetaCramer - 1)`. -/
theorem rhoCramer_eq_two_rpow_entropy :
    rhoCramer = (2 : ℝ) ^ (binEntropy2 thetaCramer - 1) := by
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log rhoCramer_pos]
  congr 1
  rw [log_rhoCramer_eq]
  unfold binEntropy2
  field_simp [hl2_pos.ne']
  ring

private theorem log_rhoCramer_symm_form :
    let t : ℝ := 2 * thetaCramer - 1
    Real.log rhoCramer = -((1 + t) / 2) * Real.log (1 + t) - ((1 - t) / 2) * Real.log (1 - t) := by
  intro t
  have h01 := thetaCramer_pos_and_lt_one
  have h1m : 0 < 1 - thetaCramer := by linarith only [h01.2]
  have ht1 : 1 + t = 2 * thetaCramer := by dsimp only [t]; ring
  have ht2 : 1 - t = 2 * (1 - thetaCramer) := by dsimp only [t]; ring
  rw [log_rhoCramer_eq, ht1, ht2,
    Real.log_mul (by norm_num) h01.1.ne', Real.log_mul (by norm_num) h1m.ne']
  ring

/-- Sharp numeric bounds `965 / 1000 < rhoCramer < 967 / 1000`. -/
theorem rhoCramer_bounds : (965 / 1000 : ℝ) < rhoCramer ∧ rhoCramer < (967 / 1000 : ℝ) := by
  have hth := thetaCramer_tight_bounds
  set t : ℝ := 2 * thetaCramer - 1
  have ht_lo : (2618 / 10000 : ℝ) < t := by dsimp only [t]; linarith only [hth.1]
  have ht_hi : t < (262 / 1000 : ℝ) := by dsimp only [t]; linarith only [hth.2]
  have ht_pos : 0 < t := by linarith only [ht_lo]
  have ht_lt1 : t < 1 := by linarith only [ht_hi]
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith only [ht_pos, ht_lt1]
  have hd_log1p : ∀ x : ℝ, 0 < 1 + x → HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := fun x hx => by
    have h := ((hasDerivAt_id' x).const_add 1).log hx.ne'
    convert h using 1
  have hd_log1m : ∀ x : ℝ, 0 < 1 - x → HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 / (1 - x))) x := fun x hx => by
    have h := ((hasDerivAt_id' x).const_sub 1).log hx.ne'
    convert h using 1; ring
  let h : ℝ → ℝ := fun u => -((1 + u) / 2) * Real.log (1 + u) - ((1 - u) / 2) * Real.log (1 - u)
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt h (-(1 / 2 : ℝ) * (Real.log (1 + u) - Real.log (1 - u))) u := by
    intro u hu
    have hu1 : 0 < 1 + u := by linarith only [hu.1]
    have hu2 : 0 < 1 - u := by linarith only [hu.2, ht_lt1]
    have d1 : HasDerivAt (fun x : ℝ => -((1 + x) / 2)) (-(1 / 2 : ℝ)) u := by
      have := (((hasDerivAt_id' u).const_add 1).div_const 2).fun_neg
      convert this using 1
    have d3 : HasDerivAt (fun x : ℝ => (1 - x) / 2) (-(1 / 2 : ℝ)) u := by
      have := ((hasDerivAt_id' u).const_sub 1).div_const 2
      convert this using 1; ring
    have dcomb := (d1.mul (hd_log1p u hu1)).sub (d3.mul (hd_log1m u hu2))
    convert dcomb using 1
    field_simp [hu1.ne', hu2.ne']
    ring
  have hlog_diff_lo : ∀ u ∈ Set.Icc (0 : ℝ) t,
      2 * u + 2 * u ^ 3 / 3 ≤ Real.log (1 + u) - Real.log (1 - u) := by
    intro u hu
    let φ : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - (2 * x + 2 * x ^ 3 / 3)
    have hφ_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt φ (1 / (1 + x) + 1 / (1 - x) - (2 + 2 * x ^ 2)) x := by
      intro x hx
      have hx1 : 0 < 1 + x := by linarith only [hx.1]
      have hx2 : 0 < 1 - x := by linarith only [hx.2, ht_lt1]
      have dc : HasDerivAt (fun y : ℝ => 2 * y + 2 * y ^ 3 / 3) (2 + 2 * x ^ 2) x := by
        have := ((hasDerivAt_id' x).const_mul 2).add (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)
        convert this using 1; ring
      have dsub := ((hd_log1p x hx1).sub (hd_log1m x hx2)).sub dc
      convert dsub using 1; ring
    have hmono : MonotoneOn φ (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun x hx => (hφ_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hφ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc (0 : ℝ) t := interior_subset hx
        have hx1 : 0 < 1 + x := by linarith only [hx'.1]
        have hx2 : 0 < 1 - x := by linarith only [hx'.2, ht_lt1]
        rw [(hφ_deriv x hx').deriv]
        have h1x2 : 0 < 1 - x ^ 2 := by nlinarith only [hx'.1, hx'.2, ht_lt1]
        have heq : 1 / (1 + x) + 1 / (1 - x) - (2 + 2 * x ^ 2) = 2 * x ^ 4 / (1 - x ^ 2) := by
          field_simp [hx1.ne', hx2.ne', h1x2.ne']; ring
        rw [heq]; positivity
    have h0 := hmono ⟨le_rfl, ht_pos.le⟩ hu hu.1
    dsimp only [φ] at h0; norm_num at h0
    linarith only [h0]
  have hlog_diff_hi : ∀ u ∈ Set.Icc (0 : ℝ) t,
      Real.log (1 + u) - Real.log (1 - u) ≤ 2 * u + 2 * u ^ 3 / (3 * (1 - t ^ 2)) := by
    intro u hu
    let φ : ℝ → ℝ := fun x => 2 * x + 2 * x ^ 3 / (3 * (1 - t ^ 2)) - (Real.log (1 + x) - Real.log (1 - x))
    have hφ_deriv : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt φ (2 + 2 * x ^ 2 / (1 - t ^ 2) - (1 / (1 + x) + 1 / (1 - x))) x := by
      intro x hx
      have hx1 : 0 < 1 + x := by linarith only [hx.1]
      have hx2 : 0 < 1 - x := by linarith only [hx.2, ht_lt1]
      have dc : HasDerivAt (fun y : ℝ => 2 * y + 2 * y ^ 3 / (3 * (1 - t ^ 2)))
          (2 + 2 * x ^ 2 / (1 - t ^ 2)) x := by
        have := ((hasDerivAt_id' x).const_mul 2).add (((hasDerivAt_pow 3 x).const_mul 2).div_const (3 * (1 - t ^ 2)))
        convert this using 1; field_simp [h1t2.ne']; ring
      have dsub := dc.sub ((hd_log1p x hx1).sub (hd_log1m x hx2))
      convert dsub using 1; ring
    have hmono : MonotoneOn φ (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun x hx => (hφ_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hφ_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc (0 : ℝ) t := interior_subset hx
        have hx1 : 0 < 1 + x := by linarith only [hx'.1]
        have hx2 : 0 < 1 - x := by linarith only [hx'.2, ht_lt1]
        rw [(hφ_deriv x hx').deriv]
        have h1x2 : 0 < 1 - x ^ 2 := by nlinarith only [hx'.1, hx'.2, ht_lt1]
        have hle_den : 1 - t ^ 2 ≤ 1 - x ^ 2 := by nlinarith only [hx'.1, hx'.2]
        have heq : 1 / (1 + x) + 1 / (1 - x) = 2 + 2 * x ^ 2 / (1 - x ^ 2) := by
          field_simp [hx1.ne', hx2.ne', h1x2.ne']; ring
        rw [heq]
        have hdiv : 2 * x ^ 2 / (1 - x ^ 2) ≤ 2 * x ^ 2 / (1 - t ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) h1t2 hle_den
        linarith only [hdiv]
    have h0 := hmono ⟨le_rfl, ht_pos.le⟩ hu hu.1
    dsimp only [φ] at h0; norm_num at h0
    linarith only [h0]
  have hh_hi : h t ≤ -(t ^ 2 / 2 + t ^ 4 / 12) := by
    let ψ : ℝ → ℝ := fun u => h u + (u ^ 2 / 2 + u ^ 4 / 12)
    have hψ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt ψ (-(1 / 2 : ℝ) * (Real.log (1 + u) - Real.log (1 - u)) + (u + u ^ 3 / 3)) u := by
      intro u hu
      have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 + x ^ 4 / 12) (u + u ^ 3 / 3) u := by
        have := ((hasDerivAt_pow 2 u).div_const 2).add ((hasDerivAt_pow 4 u).div_const 12)
        convert this using 1; ring
      exact (hderiv u hu).add hd2
    have hanti : AntitoneOn ψ (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      · exact fun u hu => (hψ_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hψ_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Set.Icc (0 : ℝ) t := interior_subset hu
        rw [(hψ_deriv u hu').deriv]
        have hlo := hlog_diff_lo u hu'
        linarith only [hlo]
    have h0 := hanti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    dsimp only [ψ] at h0
    have hh0 : h 0 = 0 := by dsimp only [h]; norm_num
    rw [hh0] at h0; norm_num at h0
    linarith only [h0]
  have hh_lo : -(t ^ 2 / 2 + t ^ 4 / (12 * (1 - t ^ 2))) ≤ h t := by
    let ψ : ℝ → ℝ := fun u => h u + (u ^ 2 / 2 + u ^ 4 / (12 * (1 - t ^ 2)))
    have hψ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt ψ (-(1 / 2 : ℝ) * (Real.log (1 + u) - Real.log (1 - u)) +
          (u + u ^ 3 / (3 * (1 - t ^ 2)))) u := by
      intro u hu
      have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 + x ^ 4 / (12 * (1 - t ^ 2)))
          (u + u ^ 3 / (3 * (1 - t ^ 2))) u := by
        have := ((hasDerivAt_pow 2 u).div_const 2).add ((hasDerivAt_pow 4 u).div_const (12 * (1 - t ^ 2)))
        convert this using 1; field_simp [h1t2.ne']; ring
      exact (hderiv u hu).add hd2
    have hmono : MonotoneOn ψ (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun u hu => (hψ_deriv u hu).continuousAt.continuousWithinAt
      · exact fun u hu => (hψ_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' : u ∈ Set.Icc (0 : ℝ) t := interior_subset hu
        rw [(hψ_deriv u hu').deriv]
        have hhi := hlog_diff_hi u hu'
        have h2u : 2 * u ^ 3 / (3 * (1 - t ^ 2)) = 2 * (u ^ 3 / (3 * (1 - t ^ 2))) := by ring
        linarith only [hhi, h2u]
    have h0 := hmono ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    dsimp only [ψ] at h0
    have hh0 : h 0 = 0 := by dsimp only [h]; norm_num
    rw [hh0] at h0; norm_num at h0
    linarith only [h0]
  have hlog_eq : Real.log rhoCramer = h t := log_rhoCramer_symm_form
  have hlog_hi : Real.log rhoCramer < -(346 / 10000 : ℝ) := by
    rw [hlog_eq]
    have ht2 : (2618 / 10000 : ℝ) ^ 2 < t ^ 2 := by nlinarith only [ht_lo, ht_pos]
    have ht4 : (2618 / 10000 : ℝ) ^ 4 < t ^ 4 := by nlinarith only [ht2, ht_pos]
    linarith only [hh_hi, ht2, ht4]
  have hlog_lo : -(348 / 10000 : ℝ) < Real.log rhoCramer := by
    rw [hlog_eq]
    have ht2 : t ^ 2 < (262 / 1000 : ℝ) ^ 2 := by nlinarith only [ht_hi, ht_pos]
    have ht4 : t ^ 4 < (262 / 1000 : ℝ) ^ 4 := by nlinarith only [ht2, ht_pos]
    have hden : (9 / 10 : ℝ) < 1 - t ^ 2 := by nlinarith only [ht2]
    have hdiv : t ^ 4 / (12 * (1 - t ^ 2)) < (262 / 1000 : ℝ) ^ 4 / (12 * (9 / 10 : ℝ)) := by
      have h1 : t ^ 4 / (12 * (1 - t ^ 2)) < (262 / 1000 : ℝ) ^ 4 / (12 * (1 - t ^ 2)) :=
        div_lt_div_of_pos_right ht4 (by positivity)
      have h2 : (262 / 1000 : ℝ) ^ 4 / (12 * (1 - t ^ 2)) < (262 / 1000 : ℝ) ^ 4 / (12 * (9 / 10 : ℝ)) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith only [hden])
      linarith only [h1, h2]
    linarith only [hh_lo, ht2, hdiv]
  constructor
  · rw [← Real.exp_log rhoCramer_pos]
    calc (965 / 1000 : ℝ) < 1 + (-(348 / 10000 : ℝ)) := by norm_num
      _ ≤ Real.exp (-(348 / 10000 : ℝ)) := by linarith [Real.add_one_le_exp (-(348 / 10000 : ℝ))]
      _ < Real.exp (Real.log rhoCramer) := Real.exp_lt_exp.mpr hlog_lo
  · rw [← Real.exp_log rhoCramer_pos]
    have hrec : Real.exp (-(346 / 10000 : ℝ)) ≤ 1 / (1 + (346 / 10000 : ℝ)) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (346 / 10000 : ℝ)])
    calc Real.exp (Real.log rhoCramer)
        < Real.exp (-(346 / 10000 : ℝ)) := Real.exp_lt_exp.mpr hlog_hi
      _ ≤ 1 / (1 + (346 / 10000 : ℝ)) := hrec
      _ < 967 / 1000 := by norm_num

theorem rhoCramer_pos_and_lt_one : 0 < rhoCramer ∧ rhoCramer < 1 := by
  have h := rhoCramer_bounds
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- Prefix odd count: number of `true` bits in `w : Fin k → Bool` at positions `< j`. -/
def prefixOddCount {k : ℕ} (j : ℕ) (w : Fin k → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < j ∧ w i = true)).card

/-- Total odd count of a `k`-bit parity word `w : Fin k → Bool`. -/
def wordOddCount {k : ℕ} (w : Fin k → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin k)).filter (fun i => w i = true)).card

theorem prefixOddCount_zero {k : ℕ} (w : Fin k → Bool) : prefixOddCount 0 w = 0 := by
  unfold prefixOddCount; simp

theorem prefixOddCount_self {k : ℕ} (w : Fin k → Bool) : prefixOddCount k w = wordOddCount w := by
  unfold prefixOddCount wordOddCount
  congr 1; ext i; simp

theorem prefixOddCount_le {k : ℕ} (j : ℕ) (w : Fin k → Bool) : prefixOddCount j w ≤ j := by
  unfold prefixOddCount
  have hsub : (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j ∧ w i = true) ⊆
      (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j) := by
    intro i hi; simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩
  have hcard : ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < j)).card ≤ j := by
    have hinj : (((Finset.univ : Finset (Fin k)).filter (fun i => i.val < j)).image Fin.val).card ≤
        (Finset.range j).card := by
      apply Finset.card_le_card
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at hinj
    exact hinj
  exact le_trans (Finset.card_le_card hsub) hcard

theorem wordOddCount_le {k : ℕ} (w : Fin k → Bool) : wordOddCount w ≤ k := by
  rw [← prefixOddCount_self]; exact prefixOddCount_le k w

/-- Exact bridge between `prefixOddCount j (compParityVec k n)` and `compOddCount j n` for `j ≤ k`. -/
theorem prefixOddCount_compParityVec {k j : ℕ} (hjk : j ≤ k) (n : ℕ) :
    prefixOddCount j (compParityVec k n) = compOddCount j n := by
  rw [compOddCount_eq_card_true]
  unfold prefixOddCount
  refine Finset.card_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2.1⟩ : Fin j)) ?_ ?_ ?_
  · intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨_, htrue⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
  · intro i₁ _ i₂ _ hEq
    exact Fin.ext (congrArg (Fin.val (n := j)) hEq)
  · intro m hm
    refine ⟨⟨m.val, lt_of_lt_of_le m.isLt hjk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt, (Finset.mem_filter.mp hm).2⟩, Fin.ext rfl⟩

/-- The `k`-step coefficient survival set `D(k) := {w : Fin k → Bool | ∀ j ∈ [1, k], 2^j ≤ 3^(o_j(w))}`. -/
def survSet (k : ℕ) : Finset (Fin k → Bool) :=
  (Finset.univ : Finset (Fin k → Bool)).filter
    (fun w => ∀ j ∈ Finset.Icc 1 k, 2 ^ j ≤ 3 ^ prefixOddCount j w)

/-- Exact survival probability under uniform `Bern(1/2)^k`: `survProb k := |D(k)| / 2^k`. -/
noncomputable def survProb (k : ℕ) : ℝ :=
  ((survSet k).card : ℝ) / (2 : ℝ) ^ k

theorem survProb_nonneg (k : ℕ) : 0 ≤ survProb k := by unfold survProb; positivity

/-- Product `Bern(p)^k` probability weight of a parity word `w : Fin k → Bool`. -/
noncomputable def bernWeight (p : ℝ) {k : ℕ} (w : Fin k → Bool) : ℝ :=
  p ^ wordOddCount w * (1 - p) ^ (k - wordOddCount w)

/-- Product `Bern(p)^k` probability of an event `E : (Fin k → Bool) → Prop`. -/
noncomputable def bernProb (p : ℝ) (k : ℕ) (E : (Fin k → Bool) → Prop) : ℝ :=
  open Classical in
  ∑ w : Fin k → Bool, if E w then bernWeight p w else 0

/-- Binomial PMF `C(k, r) p^r (1 - p)^{k - r}`. -/
noncomputable def bernBinomProb (p : ℝ) (k r : ℕ) : ℝ :=
  (Nat.choose k r : ℝ) * p ^ r * (1 - p) ^ (k - r)

theorem bernWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ} (w : Fin k → Bool) :
    0 ≤ bernWeight p w := by
  unfold bernWeight
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

theorem bernProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) (E : (Fin k → Bool) → Prop) :
    0 ≤ bernProb p k E := by
  unfold bernProb
  refine Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · exact bernWeight_nonneg hp0 hp1 w
  · exact le_rfl

theorem bernProb_congr {p : ℝ} {k : ℕ} {E F : (Fin k → Bool) → Prop} (h : ∀ w, E w ↔ F w) :
    bernProb p k E = bernProb p k F := by
  unfold bernProb
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hE : E w
  · have hF : F w := (h w).mp hE
    simp only [hE, hF, ↓reduceIte]
  · have hF : ¬ F w := fun hf => hE ((h w).mpr hf)
    simp only [hE, hF, ↓reduceIte]

theorem bernProb_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ} {E F : (Fin k → Bool) → Prop}
    (h : ∀ w, E w → F w) : bernProb p k E ≤ bernProb p k F := by
  unfold bernProb
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hE : E w
  · have hF : F w := h w hE
    simp only [hE, hF, ↓reduceIte, le_rfl]
  · simp only [hE, ↓reduceIte]
    split_ifs
    · exact bernWeight_nonneg hp0 hp1 w
    · exact le_rfl

theorem bernProb_eq_sum_filter {p : ℝ} {k : ℕ} (E : (Fin k → Bool) → Prop) [DecidablePred E] :
    bernProb p k E = ∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter E, bernWeight p w := by
  unfold bernProb
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hE : E w
  · simp only [hE, ↓reduceIte]
  · simp only [hE, ↓reduceIte]

/-- Exact cardinality of words of length `k` with `r` odd steps equals `Nat.choose k r`. -/
theorem card_wordOddCount_eq (k r : ℕ) :
    ((Finset.univ : Finset (Fin k → Bool)).filter (fun w => wordOddCount w = r)).card =
      Nat.choose k r := by
  have h1 : ((Finset.univ : Finset (Fin k → Bool)).filter (fun w => wordOddCount w = r)).card =
      ((Finset.univ : Finset (Fin k)).powerset.filter (fun s => s.card = r)).card := by
    refine Finset.card_bij (fun w _ => (Finset.univ : Finset (Fin k)).filter (fun i => w i = true)) ?_ ?_ ?_
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (Finset.mem_filter.mp hw).2⟩
    · intro w₁ _ w₂ _ hEq
      funext i
      have hi : (w₁ i = true) ↔ (w₂ i = true) := by
        have := Finset.ext_iff.mp hEq i
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using this
      cases hw1 : w₁ i <;> cases hw2 : w₂ i <;> simp_all
    · intro s hs
      refine ⟨fun i => decide (i ∈ s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · unfold wordOddCount
        have heq : (Finset.univ : Finset (Fin k)).filter (fun i => decide (i ∈ s) = true) = s := by
          ext i; simp
        rw [heq]; exact (Finset.mem_filter.mp hs).2
      · ext i; simp
  rw [h1, ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact binomial law for `wordOddCount` under `Bern(p)^k`. -/
theorem bernProb_wordOddCount_eq_bernBinomProb (p : ℝ) (k r : ℕ) :
    bernProb p k (fun w => wordOddCount w = r) = bernBinomProb p k r := by
  rw [bernProb_eq_sum_filter]
  unfold bernBinomProb
  calc ∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun w => wordOddCount w = r), bernWeight p w
      = ∑ _w ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun w => wordOddCount w = r),
          (p ^ r * (1 - p) ^ (k - r)) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        unfold bernWeight; rw [(Finset.mem_filter.mp hw).2]
    _ = (((Finset.univ : Finset (Fin k → Bool)).filter (fun w => wordOddCount w = r)).card : ℝ) *
          (p ^ r * (1 - p) ^ (k - r)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Nat.choose k r : ℝ) * p ^ r * (1 - p) ^ (k - r) := by
        rw [card_wordOddCount_eq]; ring

/-- Total `Bern(p)^k` probability over all words equals `1`. -/
theorem bernProb_univ_eq_one (p : ℝ) (k : ℕ) : bernProb p k (fun _ => True) = 1 := by
  rw [bernProb_eq_sum_filter]
  have hpart : (Finset.univ : Finset (Fin k → Bool)).filter (fun _ => True) =
      (Finset.range (k + 1)).biUnion
        (fun r => (Finset.univ : Finset (Fin k → Bool)).filter (fun w => wordOddCount w = r)) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range, true_iff]
    exact ⟨wordOddCount w, Nat.lt_succ_of_le (wordOddCount_le w), rfl⟩
  rw [hpart, Finset.sum_biUnion]
  · calc ∑ r ∈ Finset.range (k + 1),
            ∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun w => wordOddCount w = r), bernWeight p w
        = ∑ r ∈ Finset.range (k + 1), bernBinomProb p k r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← bernProb_eq_sum_filter, bernProb_wordOddCount_eq_bernBinomProb]
      _ = ∑ r ∈ Finset.range (k + 1), p ^ r * (1 - p) ^ (k - r) * (Nat.choose k r : ℝ) := by
          refine Finset.sum_congr rfl fun r _ => by unfold bernBinomProb; ring
      _ = (p + (1 - p)) ^ k := (add_pow p (1 - p) k).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  · intro r₁ _ r₂ _ hne
    exact Finset.disjoint_left.mpr fun w h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

theorem bernProb_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) (E : (Fin k → Bool) → Prop) :
    bernProb p k E ≤ 1 := by
  calc bernProb p k E ≤ bernProb p k (fun _ => True) := bernProb_mono hp0 hp1 fun _ _ => trivial
    _ = 1 := bernProb_univ_eq_one p k

/-- Exact equivalence `2^k ≤ 3^r ↔ ⌈k * thetaCramer⌉₊ ≤ r`. -/
theorem pow_two_le_pow_three_iff_ceil_theta {k r : ℕ} :
    2 ^ k ≤ 3 ^ r ↔ ⌈(k : ℝ) * thetaCramer⌉₊ ≤ r := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hiff1 : 2 ^ k ≤ 3 ^ r ↔ (k : ℝ) * thetaCramer ≤ (r : ℝ) := by
    unfold thetaCramer
    rw [← mul_div_assoc, div_le_iff₀ hl3]
    constructor
    · intro h
      have hR : ((2 : ℝ) ^ k) ≤ (3 : ℝ) ^ r := by exact_mod_cast h
      have hlog := Real.log_le_log (by positivity) hR
      rwa [Real.log_pow, Real.log_pow] at hlog
    · intro h
      have hexp := Real.exp_le_exp.mpr h
      rw [mul_comm (k : ℝ), Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast,
        mul_comm (r : ℝ), Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast] at hexp
      exact_mod_cast hexp
  rw [hiff1, Nat.ceil_le]

/-- **Theorem 1.1 (`survProb_eq_cramer_tilt`) — Exact `Bern(1/2) → Bern(θ_*)` Exponential Tilting Identity**:
for ALL `k ≥ 1`:
`survProb k = rhoCramer ^ k * ∑ r ∈ Icc ⌈k θ_*⌉ k, ((1 - θ_*)/θ_*)^(r - k θ_*) * bernProb θ_* k (w ∈ D(k) ∧ o_k(w) = r)`! -/
theorem survProb_eq_cramer_tilt {k : ℕ} (hk : 1 ≤ k) :
    survProb k =
      rhoCramer ^ k *
        ∑ r ∈ Finset.Icc ⌈(k : ℝ) * thetaCramer⌉₊ k,
          ((1 - thetaCramer) / thetaCramer) ^ ((r : ℝ) - (k : ℝ) * thetaCramer) *
            bernProb thetaCramer k (fun w => w ∈ survSet k ∧ wordOddCount w = r) := by
  have h01 := thetaCramer_pos_and_lt_one
  have h1m : 0 < 1 - thetaCramer := by linarith only [h01.2]
  have hrat_pos : 0 < (1 - thetaCramer) / thetaCramer := div_pos h1m h01.1
  have hwt : ∀ r : ℕ, r ≤ k →
      rhoCramer ^ k * ((1 - thetaCramer) / thetaCramer) ^ ((r : ℝ) - (k : ℝ) * thetaCramer) *
        (thetaCramer ^ r * (1 - thetaCramer) ^ (k - r)) = 1 / (2 : ℝ) ^ k := by
    intro r hrk
    have hpow_rho : 0 < rhoCramer ^ k := pow_pos rhoCramer_pos k
    have hpow_rat : 0 < ((1 - thetaCramer) / thetaCramer) ^ ((r : ℝ) - (k : ℝ) * thetaCramer) :=
      Real.rpow_pos_of_pos hrat_pos _
    have hpow_th : 0 < thetaCramer ^ r * (1 - thetaCramer) ^ (k - r) :=
      mul_pos (pow_pos h01.1 r) (pow_pos h1m (k - r))
    have hpos_lhs : 0 < rhoCramer ^ k *
        ((1 - thetaCramer) / thetaCramer) ^ ((r : ℝ) - (k : ℝ) * thetaCramer) *
        (thetaCramer ^ r * (1 - thetaCramer) ^ (k - r)) :=
      mul_pos (mul_pos hpow_rho hpow_rat) hpow_th
    rw [← Real.exp_log hpos_lhs, ← Real.exp_log (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ k)]
    congr 1
    rw [Real.log_mul (mul_pos hpow_rho hpow_rat).ne' hpow_th.ne',
      Real.log_mul hpow_rho.ne' hpow_rat.ne',
      Real.log_mul (pow_pos h01.1 r).ne' (pow_pos h1m (k - r)).ne',
      Real.log_pow, Real.log_rpow hrat_pos, Real.log_div h1m.ne' h01.1.ne',
      Real.log_pow, Real.log_pow, log_rhoCramer_eq,
      one_div, Real.log_inv, Real.log_pow, Nat.cast_sub hrk]
    ring
  have hpart : survSet k =
      (Finset.Icc ⌈(k : ℝ) * thetaCramer⌉₊ k).biUnion
        (fun r => (Finset.univ : Finset (Fin k → Bool)).filter
          (fun w => w ∈ survSet k ∧ wordOddCount w = r)) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw
      refine ⟨wordOddCount w, ⟨?_, wordOddCount_le w⟩, hw, rfl⟩
      have hmem := (Finset.mem_filter.mp hw).2 k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
      rw [prefixOddCount_self] at hmem
      exact pow_two_le_pow_three_iff_ceil_theta.mp hmem
    · rintro ⟨_, _, hw, _⟩; exact hw
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc ⌈(k : ℝ) * thetaCramer⌉₊ k) : Set ℕ)
      (fun r => (Finset.univ : Finset (Fin k → Bool)).filter
        (fun w => w ∈ survSet k ∧ wordOddCount w = r)) := by
    intro r₁ _ r₂ _ hne
    exact Finset.disjoint_left.mpr fun w h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  rw [Finset.mul_sum]
  calc survProb k
      = ((survSet k).card : ℝ) / (2 : ℝ) ^ k := rfl
    _ = ∑ r ∈ Finset.Icc ⌈(k : ℝ) * thetaCramer⌉₊ k,
          ((((Finset.univ : Finset (Fin k → Bool)).filter
            (fun w => w ∈ survSet k ∧ wordOddCount w = r)).card : ℝ) * (1 / (2 : ℝ) ^ k)) := by
        conv_lhs => rw [hpart]
        rw [Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => div_eq_mul_one_div _ _
    _ = ∑ r ∈ Finset.Icc ⌈(k : ℝ) * thetaCramer⌉₊ k,
          rhoCramer ^ k * (((1 - thetaCramer) / thetaCramer) ^ ((r : ℝ) - (k : ℝ) * thetaCramer) *
            bernProb thetaCramer k (fun w => w ∈ survSet k ∧ wordOddCount w = r)) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
        rw [bernProb_eq_sum_filter]
        have hsum_const :
            ∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun w => w ∈ survSet k ∧ wordOddCount w = r),
              bernWeight thetaCramer w =
            ((((Finset.univ : Finset (Fin k → Bool)).filter
              (fun w => w ∈ survSet k ∧ wordOddCount w = r)).card : ℝ)) *
              (thetaCramer ^ r * (1 - thetaCramer) ^ (k - r)) := by
          calc ∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun w => w ∈ survSet k ∧ wordOddCount w = r),
                  bernWeight thetaCramer w
              = ∑ _w ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun w => w ∈ survSet k ∧ wordOddCount w = r),
                  (thetaCramer ^ r * (1 - thetaCramer) ^ (k - r)) := by
                refine Finset.sum_congr rfl fun w hw => ?_
                unfold bernWeight; rw [(Finset.mem_filter.mp hw).2.2]
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [hsum_const, ← hwt r hrk]; ring

/-- Concrete `k`-step Collatz coefficient-stopping survival predicate:
`∀ j ∈ [1, k], 2^j ≤ 3^(compOddCount j n)` (equivalently `σ_coeff(n) > k`). -/
def coeffSurvives (k n : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 k, 2 ^ j ≤ 3 ^ compOddCount j n

/-- Exact bridge between `coeffSurvives k n` and `survSet k` via `compParityVec k n`. -/
theorem coeffSurvives_iff_mem_survSet (k n : ℕ) :
    coeffSurvives k n ↔ compParityVec k n ∈ survSet k := by
  unfold coeffSurvives survSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h j hj
    rw [prefixOddCount_compParityVec (Finset.mem_Icc.mp hj).2]; exact h j hj
  · intro h j hj
    have h1 := h j hj
    rwa [prefixOddCount_compParityVec (Finset.mem_Icc.mp hj).2] at h1

/-- Exact bridge to committed `StoppingTimeEquality.coeffStoppingTime`:
`coeffSurvives k n ↔ ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ k)`. -/
theorem coeffSurvives_iff_not_coeffStoppingTime_le (k n : ℕ) :
    coeffSurvives k n ↔ ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ k) := by
  unfold coeffSurvives
  constructor
  · rintro h ⟨hc, hle⟩
    have hpos := coeffStoppingTime_pos hc
    have hlt := pow_three_lt_pow_two_coeffStoppingTime hc
    have hge := h (coeffStoppingTime n) (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
    omega
  · intro hnot j hj
    by_contra hlt
    push Not at hlt
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
    have hc : HasFiniteCoeffStoppingTime n := ⟨j, hj1, hlt⟩
    exact hnot ⟨hc, le_trans (coeffStoppingTime_le hj1 hlt) hjk⟩

/-- Exact `mod 2^k` residue probability on `Fin (2^k)`. -/
noncomputable def resProb (k : ℕ) (P : ℕ → Prop) : ℝ :=
  open Classical in
  (((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => P r.val)).card : ℝ) / (2 : ℝ) ^ k

/-- **Theorem 1.2 (`resProb_coeffSurvives_eq_survProb`) — Zero-Error `mod 2^k` Realization**:
for EVERY `k : ℕ`, the exact fraction of residues `r ∈ Fin (2^k)` with `coeffSurvives k r` equals `survProb k`! -/
theorem resProb_coeffSurvives_eq_survProb (k : ℕ) :
    resProb k (coeffSurvives k) = survProb k := by
  unfold resProb survProb
  congr 1; norm_cast
  have hbij := compParityVec_bijective k
  refine Finset.card_bij (fun r _ => compParityVec k r.val) ?_ ?_ ?_
  · intro r hr
    exact (coeffSurvives_iff_mem_survSet k r.val).mp (by simp only [Finset.mem_filter] at hr; exact hr.2)
  · intro r₁ _ r₂ _ hEq; exact hbij.1 hEq
  · intro w hw
    obtain ⟨r, hrEq⟩ := hbij.2 w
    refine ⟨r, ?_, hrEq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (coeffSurvives_iff_mem_survSet k r.val).mpr (by dsimp only at hrEq; rw [hrEq]; exact hw)

/-- **Theorem 1.3 (`survProb_eq_one_sub_terrasCumDensity`) — Exact Bridge to Committed `terrasCumDensity`**:
for EVERY `k : ℕ`, `survProb k = 1 - terrasCumDensity k`! -/
theorem survProb_eq_one_sub_terrasCumDensity (k : ℕ) :
    survProb k = 1 - terrasCumDensity k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · unfold survProb survSet terrasCumDensity
    simp
  · rw [← resProb_coeffSurvives_eq_survProb k]
    unfold resProb terrasCumDensity terrasDensity
    let surv : Finset (Fin (2 ^ k)) :=
      (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => coeffSurvives k r.val)
    let stopJ : ℕ → Finset (Fin (2 ^ k)) := fun j =>
      (Finset.univ : Finset (Fin (2 ^ k))).filter
        (fun r => HasFiniteCoeffStoppingTime r.val ∧ coeffStoppingTime r.val = j)
    have hpart : (Finset.univ : Finset (Fin (2 ^ k))) = surv ∪ (Finset.Icc 1 k).biUnion stopJ := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc,
        surv, stopJ, Finset.mem_filter, true_and, true_iff]
      by_cases hs : coeffSurvives k r.val
      · left; exact hs
      · right
        have h1 : HasFiniteCoeffStoppingTime r.val ∧ coeffStoppingTime r.val ≤ k := by
          by_contra hnot; exact hs ((coeffSurvives_iff_not_coeffStoppingTime_le k r.val).mpr hnot)
        exact ⟨coeffStoppingTime r.val, ⟨coeffStoppingTime_pos h1.1, h1.2⟩, h1.1, rfl⟩
    have hdisj : Disjoint surv ((Finset.Icc 1 k).biUnion stopJ) := by
      refine Finset.disjoint_left.mpr fun r hr1 hr2 => ?_
      simp only [surv, Finset.mem_filter, Finset.mem_univ, true_and] at hr1
      simp only [Finset.mem_biUnion, Finset.mem_Icc, stopJ, Finset.mem_filter, Finset.mem_univ, true_and] at hr2
      rcases hr2 with ⟨j, ⟨_, hjk⟩, hc, hcj⟩
      exact (coeffSurvives_iff_not_coeffStoppingTime_le k r.val).mp hr1 ⟨hc, hcj ▸ hjk⟩
    have hpair : Set.PairwiseDisjoint (↑(Finset.Icc 1 k) : Set ℕ) stopJ := by
      intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun r h1 h2 => by
        simp only [stopJ, Finset.mem_filter] at h1 h2; exact hne (h1.2.2.symm.trans h2.2.2)
    have hstopJ_card : ∀ j ∈ Finset.Icc 1 k, (stopJ j).card = 2 ^ (k - j) * (terrasStopClasses j).card := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      have hbi : stopJ j = (terrasStopClasses j).biUnion
          (fun u => (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => r.val % 2 ^ j = u.val)) := by
        ext r
        simp only [stopJ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro h
          exact ⟨⟨r.val % 2 ^ j, Nat.mod_lt r.val (Nat.two_pow_pos j)⟩,
            (coeffStoppingTime_eq_iff_mem_terrasStopClasses hj1 r.val).mp h, rfl⟩
        · rintro ⟨u, hu, hmod⟩
          refine (coeffStoppingTime_eq_iff_mem_terrasStopClasses hj1 r.val).mpr ?_
          have hfin : (⟨r.val % 2 ^ j, Nat.mod_lt r.val (Nat.two_pow_pos j)⟩ : Fin (2 ^ j)) = u := Fin.ext hmod
          rwa [hfin]
      rw [hbi, Finset.card_biUnion]
      · have hlift : ∀ u : Fin (2 ^ j),
            ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => r.val % 2 ^ j = u.val)).card = 2 ^ (k - j) := by
          intro u
          rw [← Fintype.card_fin (2 ^ (k - j)), ← Finset.card_univ]
          refine Finset.card_bij (fun (r : Fin (2 ^ k)) _ => (⟨r.val / 2 ^ j, ?_⟩ : Fin (2 ^ (k - j)))) ?_ ?_ ?_
          · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← pow_add, Nat.sub_add_cancel hjk]
            exact r.isLt
          · intro _ _; exact Finset.mem_univ _
          · intro r₁ hr₁ r₂ hr₂ hEq
            have hq : r₁.val / 2 ^ j = r₂.val / 2 ^ j := congrArg Fin.val hEq
            have hm₁ : r₁.val % 2 ^ j = u.val := (Finset.mem_filter.mp hr₁).2
            have hm₂ : r₂.val % 2 ^ j = u.val := (Finset.mem_filter.mp hr₂).2
            have h1 := Nat.div_add_mod r₁.val (2 ^ j)
            have h2 := Nat.div_add_mod r₂.val (2 ^ j)
            rw [hq, hm₁] at h1; rw [hm₂] at h2
            exact Fin.ext (h1.symm.trans h2)
          · intro q _
            have hlt : q.val * 2 ^ j + u.val < 2 ^ k := by
              have hq1 : q.val + 1 ≤ 2 ^ (k - j) := q.isLt
              calc q.val * 2 ^ j + u.val < q.val * 2 ^ j + 2 ^ j := Nat.add_lt_add_left u.isLt _
                _ = (q.val + 1) * 2 ^ j := by ring
                _ ≤ 2 ^ (k - j) * 2 ^ j := Nat.mul_le_mul_right _ hq1
                _ = 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hjk]
            refine ⟨⟨q.val * 2 ^ j + u.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
            · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
            · dsimp only; rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos j), Nat.div_eq_of_lt u.isLt, add_zero]
        calc ∑ u ∈ terrasStopClasses j,
                ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => r.val % 2 ^ j = u.val)).card
            = ∑ _u ∈ terrasStopClasses j, 2 ^ (k - j) := Finset.sum_congr rfl fun u _ => hlift u
          _ = 2 ^ (k - j) * (terrasStopClasses j).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · intro u₁ _ u₂ _ hne
        exact Finset.disjoint_left.mpr fun r h1 h2 =>
          hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    have htot : (2 : ℝ) ^ k = (surv.card : ℝ) +
        ∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ (k - j) * ((terrasStopClasses j).card : ℝ) := by
      have hnat : 2 ^ k = surv.card + ∑ j ∈ Finset.Icc 1 k, 2 ^ (k - j) * (terrasStopClasses j).card := by
        have h1 := congrArg Finset.card hpart
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj,
          Finset.card_biUnion hpair] at h1
        exact h1.trans (by congr 1; exact Finset.sum_congr rfl hstopJ_card)
      exact_mod_cast hnat
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hsum_div :
        (∑ j ∈ Finset.Icc 1 k, (2 : ℝ) ^ (k - j) * ((terrasStopClasses j).card : ℝ)) / (2 : ℝ) ^ k =
        ∑ j ∈ Finset.Icc 1 k, ((terrasStopClasses j).card : ℝ) / (2 : ℝ) ^ j := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - j) * (2 : ℝ) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hjk]
      rw [hpow, mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ (k - j) ≠ 0)]
    have hdiv : (surv.card : ℝ) / (2 : ℝ) ^ k +
        ∑ j ∈ Finset.Icc 1 k, ((terrasStopClasses j).card : ℝ) / (2 : ℝ) ^ j = 1 := by
      rw [← hsum_div, ← add_div, ← htot, div_self h2k_ne]
    have hcard_eq : (((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => coeffSurvives k r.val)).card : ℝ) =
        (surv.card : ℝ) := by
      congr 1
    rw [hcard_eq]; linarith only [hdiv]

end CramerTiltingAndModTwoPow

/-! ## Part 2: Exact Cyclic-Shift Lemma, Robbins–Stirling Engine, & `c₁ k^{-3/2} ρ_*^k` Lower Bound -/

section CyclicShiftAndLowerBound

/-- Cyclic left rotation of a `k`-bit parity word `w` by `s` positions (`1 ≤ k`). -/
def cycRot {k : ℕ} (hk : 1 ≤ k) (s : ℕ) (w : Fin k → Bool) : Fin k → Bool :=
  fun i => w ⟨(s + i.val) % k, Nat.mod_lt _ (by omega)⟩

theorem cycRot_comp {k : ℕ} (hk : 1 ≤ k) (s t : ℕ) (w : Fin k → Bool) :
    cycRot hk t (cycRot hk s w) = cycRot hk (s + t) w := by
  funext i; unfold cycRot; congr 1; apply Fin.ext; dsimp only
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

theorem cycRot_zero {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Bool) : cycRot hk 0 w = w := by
  funext i; unfold cycRot; congr 1; apply Fin.ext; dsimp only
  rw [zero_add, Nat.mod_eq_of_lt i.isLt]

theorem cycRot_self {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Bool) : cycRot hk k w = w := by
  funext i; unfold cycRot; congr 1; apply Fin.ext; dsimp only
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]

theorem wordOddCount_cycRot {k : ℕ} (hk : 1 ≤ k) (s : ℕ) (w : Fin k → Bool) :
    wordOddCount (cycRot hk s w) = wordOddCount w := by
  unfold wordOddCount cycRot
  refine Finset.card_bij (fun (i : Fin k) _ => (⟨(s + i.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k)) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i₁ _ i₂ _ hEq
    have hm : (s + i₁.val) % k = (s + i₂.val) % k := congrArg Fin.val hEq
    have hinv : ∀ i : Fin k, ((k - s % k) + (s + i.val) % k) % k = i.val := fun i => by
      have hmod_lt : s % k < k := Nat.mod_lt s (by omega)
      have hs : k * (s / k) + s % k = s := Nat.div_add_mod s k
      calc ((k - s % k) + (s + i.val) % k) % k
          = ((k - s % k) + (s + i.val)) % k := Nat.add_mod_mod _ _ _
        _ = (k * (s / k + 1) + i.val) % k := by congr 1; rw [Nat.mul_add, mul_one]; omega
        _ = i.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    exact Fin.ext (by rw [← hinv i₁, ← hinv i₂, hm])
  · intro j hj
    let idx : Fin k := ⟨((k - s % k) + j.val) % k, Nat.mod_lt _ (by omega)⟩
    have hback : (s + idx.val) % k = j.val := by
      dsimp only [idx]
      have hmod_lt : s % k < k := Nat.mod_lt s (by omega)
      have hs : k * (s / k) + s % k = s := Nat.div_add_mod s k
      calc (s + ((k - s % k) + j.val) % k) % k
          = (s + ((k - s % k) + j.val)) % k := Nat.add_mod_mod _ _ _
        _ = (k * (s / k + 1) + j.val) % k := by congr 1; rw [Nat.mul_add, mul_one]; omega
        _ = j.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext hback⟩
    have hfin : (⟨(s + idx.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := Fin.ext hback
    rw [hfin]; exact (Finset.mem_filter.mp hj).2

private theorem prefixOddCount_cycRot_le {k s m : ℕ} (hk : 1 ≤ k) (hsm : s + m ≤ k) (w : Fin k → Bool) :
    prefixOddCount m (cycRot hk s w) + prefixOddCount s w = prefixOddCount (s + m) w := by
  unfold prefixOddCount cycRot
  let A := (Finset.univ : Finset (Fin k)).filter (fun i => i.val < s ∧ w i = true)
  let B := (Finset.univ : Finset (Fin k)).filter (fun i => s ≤ i.val ∧ i.val < s + m ∧ w i = true)
  have hB : ((Finset.univ : Finset (Fin k)).filter
      (fun i => i.val < m ∧ w ⟨(s + i.val) % k, Nat.mod_lt _ (by omega)⟩ = true)).card = B.card := by
    refine Finset.card_bij (fun (i : Fin k) hi => (⟨s + i.val, by
      have := (Finset.mem_filter.mp hi).2.1; omega⟩ : Fin k)) ?_ ?_ ?_
    · intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨him, htrue⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, ?_⟩
      have heq : (s + i.val) % k = s + i.val := Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨(s + i.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨s + i.val, by omega⟩ := Fin.ext heq
      rwa [← hfin]
    · intro i₁ _ i₂ _ hEq
      have hval : s + i₁.val = s + i₂.val := congrArg Fin.val hEq
      exact Fin.ext (by omega)
    · intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨hsj, hjsm, htrue⟩
      refine ⟨⟨j.val - s, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩, Fin.ext (by dsimp; omega)⟩
      have hfin : (⟨(s + (j.val - s)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := by
        apply Fin.ext; dsimp only; rw [show s + (j.val - s) = j.val by omega, Nat.mod_eq_of_lt j.isLt]
      rwa [hfin]
  have hdisj : Disjoint B A := Finset.disjoint_left.mpr fun j h1 h2 => by
    simp only [A, B, Finset.mem_filter] at h1 h2; omega
  have hunion : B ∪ A = (Finset.univ : Finset (Fin k)).filter (fun i => i.val < s + m ∧ w i = true) := by
    ext j; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨_, h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; by_cases hsj : j.val < s
      · right; exact ⟨hsj, h2⟩
      · left; exact ⟨by omega, h1, h2⟩
  rw [hB, ← Finset.card_union_of_disjoint hdisj, hunion]

private theorem prefixOddCount_cycRot_gt {k s m : ℕ} (hk : 1 ≤ k) (hs : s < k) (hm : m ≤ k)
    (hgt : k < s + m) (w : Fin k → Bool) :
    prefixOddCount m (cycRot hk s w) + prefixOddCount s w =
      wordOddCount w + prefixOddCount (s + m - k) w := by
  have h1 := prefixOddCount_cycRot_le hk (show s + (k - s) ≤ k by omega) w
  have hks : s + (k - s) = k := by omega
  rw [hks, prefixOddCount_self] at h1
  -- Split `prefixOddCount m (cycRot hk s w)` into `< k - s` and `[k - s, m)`:
  have hsplit : prefixOddCount m (cycRot hk s w) =
      prefixOddCount (k - s) (cycRot hk s w) + prefixOddCount (s + m - k) w := by
    unfold prefixOddCount cycRot
    let C := (Finset.univ : Finset (Fin k)).filter
      (fun i => i.val < k - s ∧ w ⟨(s + i.val) % k, Nat.mod_lt _ (by omega)⟩ = true)
    let D := (Finset.univ : Finset (Fin k)).filter
      (fun i => k - s ≤ i.val ∧ i.val < m ∧ w ⟨(s + i.val) % k, Nat.mod_lt _ (by omega)⟩ = true)
    have hdisj : Disjoint C D := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [C, D, Finset.mem_filter] at h1 h2; omega
    have hunion : C ∪ D = (Finset.univ : Finset (Fin k)).filter
        (fun i => i.val < m ∧ w ⟨(s + i.val) % k, Nat.mod_lt _ (by omega)⟩ = true) := by
      ext i; simp only [C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨_, h1, h2⟩) <;> exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; by_cases hik : i.val < k - s
        · left; exact ⟨hik, h2⟩
        · right; exact ⟨by omega, h1, h2⟩
    have hD : D.card = ((Finset.univ : Finset (Fin k)).filter (fun j => j.val < s + m - k ∧ w j = true)).card := by
      refine Finset.card_bij (fun (i : Fin k) hi => (⟨s + i.val - k, by
        have := (Finset.mem_filter.mp hi).2.2.1; omega⟩ : Fin k)) ?_ ?_ ?_
      · intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨hge, hlt, htrue⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
        have hmod : (s + i.val) % k = s + i.val - k := by
          have hi_lt := i.isLt
          conv_lhs => rw [show s + i.val = k + (s + i.val - k) by omega]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hfin : (⟨(s + i.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨s + i.val - k, by have := (Finset.mem_filter.mp hi).2.2.1; omega⟩ := Fin.ext hmod
        rw [← hfin]; exact htrue
      · intro i₁ hi₁ i₂ hi₂ hEq
        have hge1 := (Finset.mem_filter.mp hi₁).2.1
        have hge2 := (Finset.mem_filter.mp hi₂).2.1
        have hval : s + i₁.val - k = s + i₂.val - k := congrArg Fin.val hEq
        exact Fin.ext (by omega)
      · intro j hj
        rcases (Finset.mem_filter.mp hj).2 with ⟨hjlt, htrue⟩
        refine ⟨⟨j.val + k - s, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, ?_⟩,
          Fin.ext (by dsimp; omega)⟩
        have hmod : (s + (j.val + k - s)) % k = j.val := by
          rw [show s + (j.val + k - s) = k + j.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
        have hfin : (⟨(s + (j.val + k - s)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := Fin.ext hmod
        rwa [hfin]
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hD]
  omega

/-- **Theorem 2.1 (`cyclic_shift_survival_exists`) — Exact Cyclic-Shift Survival Lemma**:
for EVERY `k ≥ 1` and EVERY `w : Fin k → Bool` with `2^k ≤ 3^(wordOddCount w)`,
there exists a cyclic shift `s : Fin k` such that `cycRot hk s.val w ∈ survSet k`! -/
theorem cyclic_shift_survival_exists {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Bool)
    (hge : 2 ^ k ≤ 3 ^ wordOddCount w) :
    ∃ s : Fin k, cycRot hk s.val w ∈ survSet k := by
  have hk_theta : (k : ℝ) * thetaCramer ≤ (wordOddCount w : ℝ) :=
    Nat.ceil_le.mp (pow_two_le_pow_three_iff_ceil_theta.mp hge)
  let f : Fin k → ℝ := fun j => (prefixOddCount j.val w : ℝ) - (j.val : ℝ) * thetaCramer
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨s, _, hs_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k)) f hne
  refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm => ?_⟩⟩
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hmk : m ≤ k := (Finset.mem_Icc.mp hm).2
  have hm_theta : (m : ℝ) * thetaCramer ≤ (prefixOddCount m (cycRot hk s.val w) : ℝ) := by
    by_cases hlt : s.val + m < k
    · have hadd := prefixOddCount_cycRot_le hk (by omega : s.val + m ≤ k) w
      have haddR : (prefixOddCount m (cycRot hk s.val w) : ℝ) + (prefixOddCount s.val w : ℝ) =
          (prefixOddCount (s.val + m) w : ℝ) := by exact_mod_cast hadd
      have hle := hs_min ⟨s.val + m, hlt⟩ (Finset.mem_univ _)
      dsimp only [f] at hle; push_cast at hle
      nlinarith only [haddR, hle]
    · by_cases heq : s.val + m = k
      · have hadd := prefixOddCount_cycRot_le hk (by omega : s.val + m ≤ k) w
        rw [heq, prefixOddCount_self] at hadd
        have haddR : (prefixOddCount m (cycRot hk s.val w) : ℝ) + (prefixOddCount s.val w : ℝ) =
            (wordOddCount w : ℝ) := by exact_mod_cast hadd
        have hle0 := hs_min ⟨0, by omega⟩ (Finset.mem_univ _)
        dsimp only [f] at hle0; rw [prefixOddCount_zero] at hle0; norm_num at hle0
        have heqR : (s.val : ℝ) + (m : ℝ) = (k : ℝ) := by exact_mod_cast heq
        have hth : (s.val : ℝ) * thetaCramer + (m : ℝ) * thetaCramer = (k : ℝ) * thetaCramer := by
          rw [← add_mul, heqR]
        linarith only [haddR, hle0, hk_theta, hth]
      · have hgt : k < s.val + m := by omega
        have hadd := prefixOddCount_cycRot_gt hk s.isLt hmk hgt w
        have haddR : (prefixOddCount m (cycRot hk s.val w) : ℝ) + (prefixOddCount s.val w : ℝ) =
            (wordOddCount w : ℝ) + (prefixOddCount (s.val + m - k) w : ℝ) := by exact_mod_cast hadd
        have hle := hs_min ⟨s.val + m - k, by omega⟩ (Finset.mem_univ _)
        dsimp only [f] at hle
        have hsubR : ((s.val + m - k : ℕ) : ℝ) = (s.val : ℝ) + (m : ℝ) - (k : ℝ) := by
          rw [Nat.cast_sub (by omega : k ≤ s.val + m), Nat.cast_add]
        rw [hsubR] at hle
        linarith only [haddR, hle, hk_theta]
  exact pow_two_le_pow_three_iff_ceil_theta.mpr (Nat.ceil_le.mpr hm_theta)

/-- **Theorem 2.2 (`card_survSet_oddCount_ge_choose_div`) — Exact Cyclic-Shift Counting Lower Bound**:
for EVERY `k ≥ 1` and EVERY `r` with `2^k ≤ 3^r`,
`#{w ∈ D(k) : wordOddCount w = r} ≥ C(k, r) / k`! -/
theorem card_survSet_oddCount_ge_choose_div {k r : ℕ} (hk : 1 ≤ k) (hge : 2 ^ k ≤ 3 ^ r) :
    (Nat.choose k r : ℝ) / (k : ℝ) ≤
      (((Finset.univ : Finset (Fin k → Bool)).filter (fun w => w ∈ survSet k ∧ wordOddCount w = r)).card : ℝ) := by
  let A : Finset (Fin k → Bool) := (Finset.univ : Finset (Fin k → Bool)).filter (fun w => wordOddCount w = r)
  let B : Finset (Fin k → Bool) :=
    (Finset.univ : Finset (Fin k → Bool)).filter (fun w => w ∈ survSet k ∧ wordOddCount w = r)
  have hsub : A ⊆ (Finset.univ : Finset (Fin k)).biUnion (fun t => B.image (cycRot hk t.val)) := by
    intro w hw
    have hwr : wordOddCount w = r := (Finset.mem_filter.mp hw).2
    obtain ⟨s, hs⟩ := cyclic_shift_survival_exists hk w (hwr ▸ hge)
    refine Finset.mem_biUnion.mpr ⟨⟨(k - s.val) % k, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
    refine Finset.mem_image.mpr ⟨cycRot hk s.val w,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, by rw [wordOddCount_cycRot, hwr]⟩, ?_⟩
    rw [cycRot_comp]
    funext i; unfold cycRot; congr 1; apply Fin.ext; dsimp only
    have hsum : (s.val + (k - s.val) % k) % k = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_cancel' (le_of_lt s.isLt), Nat.mod_self]
    calc (s.val + (k - s.val) % k + i.val) % k
        = ((s.val + (k - s.val) % k) % k + i.val % k) % k := Nat.add_mod _ _ _
      _ = i.val := by rw [hsum, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
  have hcard : Nat.choose k r ≤ k * B.card := by
    calc Nat.choose k r = A.card := (card_wordOddCount_eq k r).symm
      _ ≤ ((Finset.univ : Finset (Fin k)).biUnion (fun t => B.image (cycRot hk t.val))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ t : Fin k, (B.image (cycRot hk t.val)).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : Fin k, B.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = k * B.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [div_le_iff₀ hk_pos]
  have hcardR : (Nat.choose k r : ℝ) ≤ (k : ℝ) * (B.card : ℝ) := by exact_mod_cast hcard
  linarith only [hcardR]

/-- Tilted `Bern(p)` form of the cyclic-shift lower bound. -/
theorem bernProb_survSet_oddCount_ge_div {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k r : ℕ} (hk : 1 ≤ k) (hge : 2 ^ k ≤ 3 ^ r) :
    bernBinomProb p k r / (k : ℝ) ≤ bernProb p k (fun w => w ∈ survSet k ∧ wordOddCount w = r) := by
  rw [bernProb_eq_sum_filter]
  have hsum : ∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun w => w ∈ survSet k ∧ wordOddCount w = r),
      bernWeight p w =
      (((Finset.univ : Finset (Fin k → Bool)).filter (fun w => w ∈ survSet k ∧ wordOddCount w = r)).card : ℝ) *
        (p ^ r * (1 - p) ^ (k - r)) := by
    calc ∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun w => w ∈ survSet k ∧ wordOddCount w = r),
            bernWeight p w
        = ∑ _w ∈ (Finset.univ : Finset (Fin k → Bool)).filter (fun w => w ∈ survSet k ∧ wordOddCount w = r),
            (p ^ r * (1 - p) ^ (k - r)) := by
          refine Finset.sum_congr rfl fun w hw => by unfold bernWeight; rw [(Finset.mem_filter.mp hw).2.2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  have hwt_nn : 0 ≤ p ^ r * (1 - p) ^ (k - r) := mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have h1 := mul_le_mul_of_nonneg_right (card_survSet_oddCount_ge_choose_div hk hge) hwt_nn
  unfold bernBinomProb
  calc (Nat.choose k r : ℝ) * p ^ r * (1 - p) ^ (k - r) / (k : ℝ)
      = ((Nat.choose k r : ℝ) / (k : ℝ)) * (p ^ r * (1 - p) ^ (k - r)) := by ring
    _ ≤ _ := h1

-- Elementary Robbins–Stirling engine (zero integrals, zero `π`):

private theorem log_one_add_div_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) ∧ Real.log ((1 + u) / (1 - u)) ≤ 2 * u / (1 - u ^ 2) := by
  have hd_log : ∀ x ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun y : ℝ => Real.log ((1 + y) / (1 - y))) (2 / (1 - x ^ 2)) x := by
    intro x hx
    have hx1 : 0 < 1 + x := by linarith only [hx.1]
    have hx2 : 0 < 1 - x := by linarith only [hx.2, hu1]
    have h1x2 : 0 < 1 - x ^ 2 := by nlinarith only [hx.1, hx.2, hu1]
    have hrew : (fun y : ℝ => Real.log ((1 + y) / (1 - y))) =ᶠ[nhds x]
        fun y : ℝ => Real.log (1 + y) - Real.log (1 - y) := by
      have hopen : IsOpen {y : ℝ | 0 < 1 + y ∧ 0 < 1 - y} :=
        (isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
          (isOpen_lt continuous_const (continuous_const.sub continuous_id))
      filter_upwards [hopen.mem_nhds ⟨hx1, hx2⟩] with y hy
      exact Real.log_div hy.1.ne' hy.2.ne'
    have da := ((hasDerivAt_id' x).const_add 1).log hx1.ne'
    have db := ((hasDerivAt_id' x).const_sub 1).log hx2.ne'
    have dsub := da.sub db
    have dsub' : HasDerivAt (fun y : ℝ => Real.log (1 + y) - Real.log (1 - y)) (2 / (1 - x ^ 2)) x := by
      convert dsub using 1
      field_simp [hx1.ne', hx2.ne', h1x2.ne']; ring
    exact dsub'.congr_of_eventuallyEq hrew
  constructor
  · let φ : ℝ → ℝ := fun y => Real.log ((1 + y) / (1 - y)) - 2 * y
    have hφ_d : ∀ x ∈ Set.Icc (0 : ℝ) u, HasDerivAt φ (2 / (1 - x ^ 2) - 2) x := fun x hx => by
      have d2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul 2
      exact (hd_log x hx).sub d2
    have hmono : MonotoneOn φ (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun x hx => (hφ_d x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hφ_d x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc (0 : ℝ) u := interior_subset hx
        have h1x2 : 0 < 1 - x ^ 2 := by nlinarith only [hx'.1, hx'.2, hu1]
        rw [(hφ_d x hx').deriv]
        have heq : 2 / (1 - x ^ 2) - 2 = 2 * x ^ 2 / (1 - x ^ 2) := by field_simp [h1x2.ne']; ring
        rw [heq]; positivity
    have h0 := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    dsimp only [φ] at h0; norm_num at h0; linarith only [h0]
  · let ψ : ℝ → ℝ := fun y => 2 * y / (1 - y ^ 2) - Real.log ((1 + y) / (1 - y))
    have hψ_d : ∀ x ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt ψ (2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2 - 2 / (1 - x ^ 2)) x := by
      intro x hx
      have h1x2 : 0 < 1 - x ^ 2 := by nlinarith only [hx.1, hx.2, hu1]
      have dnum : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
      have dden : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
        have := (hasDerivAt_pow 2 x).const_sub 1
        convert this using 1; ring
      have ddiv : HasDerivAt (fun y : ℝ => 2 * y / (1 - y ^ 2)) (2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2) x := by
        have := dnum.div dden h1x2.ne'
        convert this using 1; ring
      exact ddiv.sub (hd_log x hx)
    have hmono : MonotoneOn ψ (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun x hx => (hψ_d x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hψ_d x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' : x ∈ Set.Icc (0 : ℝ) u := interior_subset hx
        have h1x2 : 0 < 1 - x ^ 2 := by nlinarith only [hx'.1, hx'.2, hu1]
        rw [(hψ_d x hx').deriv]
        have heq : 2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2 - 2 / (1 - x ^ 2) = 4 * x ^ 2 / (1 - x ^ 2) ^ 2 := by
          field_simp [h1x2.ne']; ring
        rw [heq]; positivity
    have h0 := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    dsimp only [ψ] at h0; norm_num at h0; linarith only [h0]

/-- Exact Robbins–Stirling remainder sequence `a(m) := log(m!) - (m + 1/2) log m + m` (`m ≥ 1`). -/
noncomputable def stirlingSeq (m : ℕ) : ℝ :=
  Real.log (m.factorial : ℝ) - ((m : ℝ) + 1 / 2) * Real.log (m : ℝ) + (m : ℝ)

/-- The Stirling limit constant `C₀ = (1/2) log(2π) = inf_{m ≥ 1} stirlingSeq m`. -/
noncomputable def stirlingConst : ℝ :=
  sInf (Set.range fun n : ℕ => stirlingSeq (n + 1))

private theorem stirlingSeq_step_bounds {m : ℕ} (hm : 1 ≤ m) :
    stirlingSeq (m + 1) ≤ stirlingSeq m ∧
    stirlingSeq m - 1 / (4 * (m : ℝ)) ≤ stirlingSeq (m + 1) - 1 / (4 * ((m + 1 : ℕ) : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  set u : ℝ := 1 / (2 * (m : ℝ) + 1)
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu1 : u < 1 := by dsimp only [u]; rw [div_lt_one (by positivity)]; linarith only [hm_pos]
  have hlog_eq : Real.log ((1 + u) / (1 - u)) = Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
    congr 1; dsimp only [u]; push_cast
    have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [h2m1, hm_pos.ne']; ring
  have hdiff : stirlingSeq m - stirlingSeq (m + 1) =
      ((m : ℝ) + 1 / 2) * Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) - 1 := by
    unfold stirlingSeq
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul hm1_pos.ne' hfact_pos.ne',
      Real.log_div hm1_pos.ne' hm_pos.ne']
    push_cast; ring
  have hlu := log_one_add_div_one_sub_bounds hu0 hu1
  rw [hlog_eq] at hlu
  have h2u_mul : ((m : ℝ) + 1 / 2) * (2 * u) = 1 := by
    dsimp only [u]; field_simp [(by positivity : (2 * (m : ℝ) + 1) ≠ 0)]
  have h2u_div : ((m : ℝ) + 1 / 2) * (2 * u / (1 - u ^ 2)) =
      1 + 1 / (4 * (m : ℝ)) - 1 / (4 * ((m + 1 : ℕ) : ℝ)) := by
    have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    have h1u2_eq : 1 - u ^ 2 = 4 * (m : ℝ) * ((m : ℝ) + 1) / (2 * (m : ℝ) + 1) ^ 2 := by
      dsimp only [u]; field_simp [h2m1]; ring
    rw [h1u2_eq]; dsimp only [u]; push_cast
    field_simp [h2m1, hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]
    ring
  have hlo := mul_le_mul_of_nonneg_left hlu.1 (by positivity : 0 ≤ (m : ℝ) + 1 / 2)
  have hhi := mul_le_mul_of_nonneg_left hlu.2 (by positivity : 0 ≤ (m : ℝ) + 1 / 2)
  rw [h2u_mul] at hlo; rw [h2u_div] at hhi
  constructor <;> linarith only [hdiff, hlo, hhi]

/-- **Theorem 2.3 (`stirlingSeq_bounds`) — Exact Robbins–Stirling Sandwich**:
for EVERY `m ≥ 1`, `stirlingConst ≤ stirlingSeq m ≤ stirlingConst + 1 / (4 m)`,
and `3 / 4 ≤ stirlingConst ≤ 1`! -/
theorem stirlingSeq_bounds {m : ℕ} (hm : 1 ≤ m) :
    stirlingConst ≤ stirlingSeq m ∧ stirlingSeq m ≤ stirlingConst + 1 / (4 * (m : ℝ)) := by
  have hanti_d : ∀ (a d : ℕ), 1 ≤ a → stirlingSeq (a + d) ≤ stirlingSeq a := by
    intro a d ha; induction d with
    | zero => exact le_rfl
    | succ d ih => exact le_trans (stirlingSeq_step_bounds (by omega : 1 ≤ a + d)).1 ih
  have hanti : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → stirlingSeq b ≤ stirlingSeq a := fun {a b} ha hab => by
    have := hanti_d a (b - a) ha; rwa [Nat.add_sub_of_le hab] at this
  have hmono_d : ∀ (a d : ℕ), 1 ≤ a →
      stirlingSeq a - 1 / (4 * (a : ℝ)) ≤ stirlingSeq (a + d) - 1 / (4 * ((a + d : ℕ) : ℝ)) := by
    intro a d ha; induction d with
    | zero => exact le_rfl
    | succ d ih => exact le_trans ih (stirlingSeq_step_bounds (by omega : 1 ≤ a + d)).2
  have hmono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b →
      stirlingSeq a - 1 / (4 * (a : ℝ)) ≤ stirlingSeq b - 1 / (4 * (b : ℝ)) := fun {a b} ha hab => by
    have := hmono_d a (b - a) ha; rwa [Nat.add_sub_of_le hab] at this
  have hlb_all : ∀ k : ℕ, 1 ≤ k → ∀ n : ℕ, stirlingSeq k - 1 / (4 * (k : ℝ)) ≤ stirlingSeq (n + 1) := by
    intro k hk n
    by_cases hkn : k ≤ n + 1
    · have h1 := hmono hk hkn
      have h2 : 0 ≤ 1 / (4 * ((n + 1 : ℕ) : ℝ)) := by positivity
      linarith only [h1, h2]
    · have h1 := hanti (by omega : 1 ≤ n + 1) (by omega : n + 1 ≤ k)
      have h2 : 0 ≤ 1 / (4 * (k : ℝ)) := by positivity
      linarith only [h1, h2]
  have hbdd : BddBelow (Set.range fun n : ℕ => stirlingSeq (n + 1)) :=
    ⟨stirlingSeq 1 - 1 / (4 * (1 : ℝ)), by rintro _ ⟨n, rfl⟩; simpa using hlb_all 1 le_rfl n⟩
  constructor
  · unfold stirlingConst
    exact csInf_le hbdd ⟨m - 1, by dsimp only; rw [Nat.sub_add_cancel hm]⟩
  · have hle : stirlingSeq m - 1 / (4 * (m : ℝ)) ≤ stirlingConst := by
      unfold stirlingConst
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨n, rfl⟩; exact hlb_all m hm n
    linarith only [hle]

/-- Quantitative bounds `3 / 4 ≤ stirlingConst ≤ 1`, hence `2 < exp stirlingConst ≤ e`. -/
theorem stirlingConst_bounds : (3 / 4 : ℝ) ≤ stirlingConst ∧ stirlingConst ≤ 1 := by
  have h1 := stirlingSeq_bounds (m := 1) le_rfl
  have hs1 : stirlingSeq 1 = 1 := by unfold stirlingSeq; norm_num
  rw [hs1] at h1
  norm_num at h1
  exact ⟨by linarith only [h1.2], h1.1⟩

/-- **Theorem 2.4 (`factorial_stirling_bounds`) — Explicit Two-Sided Robbins–Stirling Bounds**:
for EVERY `m ≥ 1`:
`2 * (m / e)^m * √m ≤ m! ≤ e * (m / e)^m * √m`! -/
theorem factorial_stirling_bounds {m : ℕ} (hm : 1 ≤ m) :
    2 * ((m : ℝ) / Real.exp 1) ^ m * Real.sqrt (m : ℝ) ≤ (m.factorial : ℝ) ∧
    (m.factorial : ℝ) ≤ Real.exp 1 * ((m : ℝ) / Real.exp 1) ^ m * Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hst := stirlingSeq_bounds hm
  have hC := stirlingConst_bounds
  have hexp_eq : ((m : ℝ) / Real.exp 1) ^ m * Real.sqrt (m : ℝ) =
      Real.exp (((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ)) := by
    have hpos : 0 < ((m : ℝ) / Real.exp 1) ^ m * Real.sqrt (m : ℝ) := by positivity
    rw [← Real.exp_log hpos]
    congr 1
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.mpr hm_pos).ne', Real.log_pow,
      Real.log_div hm_pos.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_sqrt hm_pos.le]
    ring
  have hfact_eq : (m.factorial : ℝ) =
      Real.exp (stirlingSeq m) * (((m : ℝ) / Real.exp 1) ^ m * Real.sqrt (m : ℝ)) := by
    rw [hexp_eq, ← Real.exp_add]
    have : stirlingSeq m + (((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ)) = Real.log (m.factorial : ℝ) := by
      unfold stirlingSeq; ring
    rw [this, Real.exp_log hfact_pos]
  have h2_le_exp34 : (2 : ℝ) ≤ Real.exp (3 / 4 : ℝ) := by
    have he27 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp (3 / 4 : ℝ)) ^ 4 := by
      rw [← Real.exp_nat_mul, show (4 : ℕ) * (3 / 4 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have h3 : (27 / 10 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ he27 (by norm_num) (by norm_num)
      linarith only [h3, (by norm_num : (2 : ℝ) ^ 4 < (27 / 10 : ℝ) ^ 3)]
    by_contra hlt; push Not at hlt
    have h4 : (Real.exp (3 / 4 : ℝ)) ^ 4 < (2 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num)
    linarith only [hpow, h4]
  have h1_ge : Real.exp (stirlingSeq m) ≥ 2 :=
    le_trans h2_le_exp34 (Real.exp_le_exp.mpr (le_trans hC.1 hst.1))
  have h1_le : Real.exp (stirlingSeq m) ≤ Real.exp 1 := by
    refine Real.exp_le_exp.mpr ?_
    have hanti_all : ∀ d : ℕ, stirlingSeq (1 + d) ≤ stirlingSeq 1 := by
      intro d; induction d with
      | zero => exact le_rfl
      | succ d ih => exact le_trans (stirlingSeq_step_bounds (Nat.le_add_right 1 d)).1 ih
    have hanti : stirlingSeq m ≤ stirlingSeq 1 := by
      have := hanti_all (m - 1); rwa [Nat.add_sub_of_le hm] at this
    have hs1 : stirlingSeq 1 = 1 := by unfold stirlingSeq; norm_num
    linarith only [hanti, hs1]
  have hbase_nn : 0 ≤ ((m : ℝ) / Real.exp 1) ^ m * Real.sqrt (m : ℝ) := by positivity
  constructor
  · rw [hfact_eq, mul_assoc]; exact mul_le_mul_of_nonneg_right h1_ge hbase_nn
  · rw [hfact_eq, mul_assoc]; exact mul_le_mul_of_nonneg_right h1_le hbase_nn

/-- Elementary two-sided Stirling formula for `bernBinomProb p k r` (`1 ≤ r ≤ k - 1`):
`bernBinomProb p k r = exp(S(k) - S(r) - S(k-r)) * √(k / (r (k - r))) * exp(-k D_KL(r/k ‖ p))`. -/
private theorem bernBinomProb_stirling_exact {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r + 1 ≤ k) :
    bernBinomProb p k r =
      Real.exp (stirlingSeq k - stirlingSeq r - stirlingSeq (k - r)) *
        Real.sqrt ((k : ℝ) / ((r : ℝ) * ((k - r : ℕ) : ℝ))) *
        Real.exp (-((r : ℝ) * Real.log ((r : ℝ) / ((k : ℝ) * p)) +
          ((k - r : ℕ) : ℝ) * Real.log (((k - r : ℕ) : ℝ) / ((k : ℝ) * (1 - p))))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hkr_pos : (0 : ℝ) < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1p : 0 < 1 - p := by linarith only [hp1]
  have hchoose_pos : (0 : ℝ) < (Nat.choose k r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hpmf_pos : 0 < bernBinomProb p k r := by unfold bernBinomProb; positivity
  have hchoose_eq : (Nat.choose k r : ℝ) =
      (k.factorial : ℝ) / ((r.factorial : ℝ) * ((k - r).factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (show r ≤ k by omega)
    have hR : (Nat.choose k r : ℝ) * (r.factorial : ℝ) * ((k - r).factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast hnat
    have hden_ne : (r.factorial : ℝ) * ((k - r).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_pos.mpr (Nat.factorial_pos r)).ne'
        (Nat.cast_pos.mpr (Nat.factorial_pos (k - r))).ne'
    rw [eq_div_iff hden_ne]; linarith only [hR]
  have hrhs_pos : 0 < Real.exp (stirlingSeq k - stirlingSeq r - stirlingSeq (k - r)) *
      Real.sqrt ((k : ℝ) / ((r : ℝ) * ((k - r : ℕ) : ℝ))) *
      Real.exp (-((r : ℝ) * Real.log ((r : ℝ) / ((k : ℝ) * p)) +
        ((k - r : ℕ) : ℝ) * Real.log (((k - r : ℕ) : ℝ) / ((k : ℝ) * (1 - p))))) := by positivity
  rw [← Real.exp_log hpmf_pos, ← Real.exp_log hrhs_pos]
  congr 1
  unfold bernBinomProb
  rw [hchoose_eq,
    Real.log_mul (mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos r)) (Nat.cast_pos.mpr (Nat.factorial_pos (k - r)))))
      (pow_pos hp0 r)).ne' (pow_pos h1p (k - r)).ne',
    Real.log_mul (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k))
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos r)) (Nat.cast_pos.mpr (Nat.factorial_pos (k - r))))).ne'
      (pow_pos hp0 r).ne',
    Real.log_div (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
      (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos r)) (Nat.cast_pos.mpr (Nat.factorial_pos (k - r)))).ne',
    Real.log_mul (Nat.cast_pos.mpr (Nat.factorial_pos r)).ne'
      (Nat.cast_pos.mpr (Nat.factorial_pos (k - r))).ne',
    Real.log_pow, Real.log_pow]
  rw [Real.log_mul (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))).ne' (Real.exp_pos _).ne',
    Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.mpr (by positivity)).ne',
    Real.log_exp, Real.log_exp, Real.log_sqrt (by positivity),
    Real.log_div hk_pos.ne' (mul_pos hr_pos hkr_pos).ne', Real.log_mul hr_pos.ne' hkr_pos.ne',
    Real.log_div hr_pos.ne' (mul_pos hk_pos hp0).ne', Real.log_mul hk_pos.ne' hp0.ne',
    Real.log_div hkr_pos.ne' (mul_pos hk_pos h1p).ne', Real.log_mul hk_pos.ne' h1p.ne']
  unfold stirlingSeq
  have hsum_k : (r : ℝ) + ((k - r : ℕ) : ℝ) = (k : ℝ) := by
    rw [← Nat.cast_add, Nat.add_sub_of_le (by omega : r ≤ k)]
  linear_combination (1 - Real.log (k : ℝ)) * hsum_k

/-- Explicit Stirling lower bound on `bernBinomProb p k r` at `r = ⌈k p⌉₊` (`p ∈ (0, 1)`). -/
theorem bernBinomProb_ceil_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ c_b : ℝ, 0 < c_b ∧ ∀ k : ℕ, 1 ≤ k → c_b / Real.sqrt (k : ℝ) ≤ bernBinomProb p k ⌈(k : ℝ) * p⌉₊ := by
  have h1p : 0 < 1 - p := by linarith only [hp1]
  -- Threshold `k₀` so that `1 ≤ r` and `r + 1 ≤ k` and `r ∈ [p k / 2, (1 + p) k / 2]`:
  set k₀ : ℕ := ⌈4 / (p * (1 - p))⌉₊ + 4
  have hsmall : ∀ k : ℕ, 1 ≤ k → k < k₀ → 0 < bernBinomProb p k ⌈(k : ℝ) * p⌉₊ := by
    intro k hk _
    have hle : ⌈(k : ℝ) * p⌉₊ ≤ k := Nat.ceil_le.mpr (by nlinarith only [hp1, Nat.cast_nonneg (α := ℝ) k])
    unfold bernBinomProb
    have hch : 0 < (Nat.choose k ⌈(k : ℝ) * p⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hle)
    positivity
  -- Asymptotic lower constant for `k ≥ k₀`:
  let c_asym : ℝ := Real.exp (-2 - 1 / (p * (1 - p)))
  have hc_asym_pos : 0 < c_asym := Real.exp_pos _
  -- Uniform positive lower bound over `k ∈ Finset.Icc 1 k₀`:
  let vals : Finset ℝ := (Finset.Icc 1 k₀).image (fun k => bernBinomProb p k ⌈(k : ℝ) * p⌉₊ * Real.sqrt (k : ℝ))
  have hvals_ne : vals.Nonempty := ⟨_, Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩⟩
  set c_sm : ℝ := vals.min' hvals_ne
  have hc_sm_pos : 0 < c_sm := by
    obtain ⟨k, hk, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals_ne)
    dsimp only [c_sm]; rw [← hEq]
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hle : ⌈(k : ℝ) * p⌉₊ ≤ k := Nat.ceil_le.mpr (by nlinarith only [hp1, Nat.cast_nonneg (α := ℝ) k])
    have hch : 0 < (Nat.choose k ⌈(k : ℝ) * p⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hle)
    have hpmf : 0 < bernBinomProb p k ⌈(k : ℝ) * p⌉₊ := by unfold bernBinomProb; positivity
    exact mul_pos hpmf (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1))
  refine ⟨min c_asym c_sm, lt_min hc_asym_pos hc_sm_pos, fun k hk => ?_⟩
  by_cases hbig : k₀ ≤ k
  · set r : ℕ := ⌈(k : ℝ) * p⌉₊
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hk_ge : 4 / (p * (1 - p)) ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈4 / (p * (1 - p))⌉₊ ≤ k by omega))
    have hkp1p : 4 ≤ (k : ℝ) * (p * (1 - p)) := by
      have := (div_le_iff₀ (mul_pos hp0 h1p)).mp hk_ge; linarith only [this]
    have hkp_ge4 : 4 ≤ (k : ℝ) * p := by nlinarith only [hkp1p, hp0, hp1]
    have hk1p_ge4 : 4 ≤ (k : ℝ) * (1 - p) := by nlinarith only [hkp1p, hp0, hp1]
    have hr_ge : (k : ℝ) * p ≤ (r : ℝ) := Nat.le_ceil _
    have hr_lt : (r : ℝ) < (k : ℝ) * p + 1 := Nat.ceil_lt_add_one (by positivity)
    have hr1 : 1 ≤ r := by
      have : (1 : ℝ) ≤ (r : ℝ) := by linarith only [hr_ge, hkp_ge4]
      exact_mod_cast this
    have hrk : r + 1 ≤ k := by
      have : (r : ℝ) + 1 ≤ (k : ℝ) := by linarith only [hr_lt, hk1p_ge4]
      exact_mod_cast this
    have hst := bernBinomProb_stirling_exact hp0 hp1 hr1 hrk
    rw [hst]
    -- 1. Stirling factor `≥ exp(-2)`:
    have hS_ge : -2 ≤ stirlingSeq k - stirlingSeq r - stirlingSeq (k - r) := by
      have hSk := stirlingSeq_bounds hk
      have hSr := stirlingSeq_bounds hr1
      have hSkr := stirlingSeq_bounds (by omega : 1 ≤ k - r)
      have hC := stirlingConst_bounds
      have h1r : 1 / (4 * (r : ℝ)) ≤ 1 / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [(by exact_mod_cast hr1 : (1 : ℝ) ≤ r)])
      have h1kr : 1 / (4 * ((k - r : ℕ) : ℝ)) ≤ 1 / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by linarith only [(by exact_mod_cast (show 1 ≤ k - r by omega) : (1 : ℝ) ≤ (k - r : ℕ))])
      linarith only [hSk.1, hSr.2, hSkr.2, hC.2, h1r, h1kr]
    -- 2. Square root factor `√(k / (r (k - r))) ≥ 1 / √k` (since `r (k - r) ≤ k^2`!):
    have hsqrt_ge : 1 / Real.sqrt (k : ℝ) ≤ Real.sqrt ((k : ℝ) / ((r : ℝ) * ((k - r : ℕ) : ℝ))) := by
      have hr_le : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show r ≤ k by omega)
      have hkr_le : ((k - r : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show k - r ≤ k by omega)
      have hprod_le : (r : ℝ) * ((k - r : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
        nlinarith only [hr_le, hkr_le, Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) (k - r)]
      have hprod_pos : 0 < (r : ℝ) * ((k - r : ℕ) : ℝ) := by
        have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
        have : (0 : ℝ) < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ hk_pos hprod_pos]
      nlinarith only [hprod_le]
    -- 3. KL divergence bound `≤ 1 / (p (1 - p))` via `log x ≤ x - 1`:
    have hkl_le : (r : ℝ) * Real.log ((r : ℝ) / ((k : ℝ) * p)) +
        ((k - r : ℕ) : ℝ) * Real.log (((k - r : ℕ) : ℝ) / ((k : ℝ) * (1 - p))) ≤ 1 / (p * (1 - p)) := by
      have hlog1 := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr hr1) (mul_pos hk_pos hp0))
      have hlog2 := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr (by omega : 0 < k - r)) (mul_pos hk_pos h1p))
      have hmul1 := mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg (α := ℝ) r)
      have hmul2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (k - r))
      set Δ : ℝ := (r : ℝ) - (k : ℝ) * p
      have hΔ0 : 0 ≤ Δ := by dsimp only [Δ]; linarith only [hr_ge]
      have hΔ1 : Δ ≤ 1 := by dsimp only [Δ]; linarith only [hr_lt]
      have hkr_eq : ((k - r : ℕ) : ℝ) = (k : ℝ) * (1 - p) - Δ := by
        rw [Nat.cast_sub (by omega : r ≤ k)]; dsimp only [Δ]; ring
      have hsum_alg : (r : ℝ) * ((r : ℝ) / ((k : ℝ) * p) - 1) +
          ((k - r : ℕ) : ℝ) * (((k - r : ℕ) : ℝ) / ((k : ℝ) * (1 - p)) - 1) =
          Δ ^ 2 / ((k : ℝ) * p * (1 - p)) := by
        rw [hkr_eq, show (r : ℝ) = (k : ℝ) * p + Δ by dsimp only [Δ]; ring]
        field_simp [hk_pos.ne', hp0.ne', h1p.ne']; ring
      have hΔ2 : Δ ^ 2 ≤ 1 := by nlinarith only [hΔ0, hΔ1]
      have hden_ge : p * (1 - p) ≤ (k : ℝ) * p * (1 - p) := by
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith only [hk1R, mul_pos hp0 h1p]
      have hfrac : Δ ^ 2 / ((k : ℝ) * p * (1 - p)) ≤ 1 / (p * (1 - p)) := by
        calc Δ ^ 2 / ((k : ℝ) * p * (1 - p))
            ≤ 1 / ((k : ℝ) * p * (1 - p)) := div_le_div_of_nonneg_right hΔ2 (by positivity)
          _ ≤ 1 / (p * (1 - p)) := div_le_div_of_nonneg_left zero_le_one (mul_pos hp0 h1p) hden_ge
      linarith only [hmul1, hmul2, hsum_alg, hfrac]
    have hprod_exp : c_asym ≤
        Real.exp (stirlingSeq k - stirlingSeq r - stirlingSeq (k - r)) *
          Real.exp (-((r : ℝ) * Real.log ((r : ℝ) / ((k : ℝ) * p)) +
            ((k - r : ℕ) : ℝ) * Real.log (((k - r : ℕ) : ℝ) / ((k : ℝ) * (1 - p))))) := by
      rw [← Real.exp_add]; dsimp only [c_asym]; exact Real.exp_le_exp.mpr (by linarith only [hS_ge, hkl_le])
    calc min c_asym c_sm / Real.sqrt (k : ℝ)
        ≤ c_asym / Real.sqrt (k : ℝ) := div_le_div_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
      _ = c_asym * (1 / Real.sqrt (k : ℝ)) := by ring
      _ ≤ (Real.exp (stirlingSeq k - stirlingSeq r - stirlingSeq (k - r)) *
            Real.exp (-((r : ℝ) * Real.log ((r : ℝ) / ((k : ℝ) * p)) +
              ((k - r : ℕ) : ℝ) * Real.log (((k - r : ℕ) : ℝ) / ((k : ℝ) * (1 - p)))))) *
            Real.sqrt ((k : ℝ) / ((r : ℝ) * ((k - r : ℕ) : ℝ))) :=
          mul_le_mul hprod_exp hsqrt_ge (by positivity) (by positivity)
      _ = _ := by ring
  · have hk_le : k ≤ k₀ := by omega
    have hmem : bernBinomProb p k ⌈(k : ℝ) * p⌉₊ * Real.sqrt (k : ℝ) ∈ vals :=
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hk_le⟩, rfl⟩
    have hmin := Finset.min'_le vals _ hmem
    have hrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
    calc min c_asym c_sm / Real.sqrt (k : ℝ)
        ≤ c_sm / Real.sqrt (k : ℝ) := div_le_div_of_nonneg_right (min_le_right _ _) hrt_pos.le
      _ ≤ bernBinomProb p k ⌈(k : ℝ) * p⌉₊ := (div_le_iff₀ hrt_pos).mpr hmin

/-- **Theorem 2.5 (`survProb_lower_bound`) — Sharp Cramér–Ballot Lower Bound**:
there exists `c₁ > 0` such that for ALL `k ≥ 1`:
`c₁ * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k ≤ survProb k`! -/
theorem survProb_lower_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k : ℕ, 1 ≤ k →
      c₁ * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k ≤ survProb k := by
  have h01 := thetaCramer_pos_and_lt_one
  have hth := thetaCramer_bounds
  have h1m : 0 < 1 - thetaCramer := by linarith only [h01.2]
  have hrat := one_sub_thetaCramer_div_bounds
  obtain ⟨c_b, hc_b_pos, hcb⟩ := bernBinomProb_ceil_lower h01.1 h01.2
  refine ⟨c_b * ((1 - thetaCramer) / thetaCramer), mul_pos hc_b_pos hrat.1, fun k hk => ?_⟩
  rw [survProb_eq_cramer_tilt hk]
  set r₀ : ℕ := ⌈(k : ℝ) * thetaCramer⌉₊
  have hr₀_le : r₀ ≤ k := Nat.ceil_le.mpr (by nlinarith only [h01.2, Nat.cast_nonneg (α := ℝ) k])
  have hr₀_mem : r₀ ∈ Finset.Icc r₀ k := Finset.mem_Icc.mpr ⟨le_rfl, hr₀_le⟩
  have hterm_nn : ∀ r ∈ Finset.Icc r₀ k,
      0 ≤ ((1 - thetaCramer) / thetaCramer) ^ ((r : ℝ) - (k : ℝ) * thetaCramer) *
        bernProb thetaCramer k (fun w => w ∈ survSet k ∧ wordOddCount w = r) := fun r _ =>
    mul_nonneg (Real.rpow_pos_of_pos hrat.1 _).le (bernProb_nonneg h01.1.le h01.2.le k _)
  have hsingle := Finset.single_le_sum hterm_nn hr₀_mem
  have hexp_ge : (1 - thetaCramer) / thetaCramer ≤
      ((1 - thetaCramer) / thetaCramer) ^ ((r₀ : ℝ) - (k : ℝ) * thetaCramer) := by
    have hlt1 : (r₀ : ℝ) - (k : ℝ) * thetaCramer ≤ 1 := by
      have := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg k) h01.1.le); linarith only [this]
    have hrat_le1 : (1 - thetaCramer) / thetaCramer ≤ 1 := by linarith only [hrat.2]
    calc (1 - thetaCramer) / thetaCramer
        = ((1 - thetaCramer) / thetaCramer) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((1 - thetaCramer) / thetaCramer) ^ ((r₀ : ℝ) - (k : ℝ) * thetaCramer) :=
          Real.rpow_le_rpow_of_exponent_ge hrat.1 hrat_le1 hlt1
  have h2k_le : 2 ^ k ≤ 3 ^ r₀ := pow_two_le_pow_three_iff_ceil_theta.mpr le_rfl
  have hcyc := bernProb_survSet_oddCount_ge_div h01.1.le h01.2.le hk h2k_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow32 : (k : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
    rw [Real.rpow_neg hk_pos.le, Real.sqrt_eq_rpow, inv_eq_one_div]
    congr 1
    rw [← Real.rpow_one_add' hk_pos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  have hcomb : c_b * ((1 - thetaCramer) / thetaCramer) * (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤
      ((1 - thetaCramer) / thetaCramer) ^ ((r₀ : ℝ) - (k : ℝ) * thetaCramer) *
        bernProb thetaCramer k (fun w => w ∈ survSet k ∧ wordOddCount w = r₀) := by
    have hcb_k := hcb k hk
    have hdiv_cb : c_b / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ bernBinomProb thetaCramer k r₀ / (k : ℝ) := by
      rw [mul_comm (k : ℝ), div_mul_eq_div_div]; exact div_le_div_of_nonneg_right hcb_k hk_pos.le
    rw [hpow32]
    calc c_b * ((1 - thetaCramer) / thetaCramer) * (1 / ((k : ℝ) * Real.sqrt (k : ℝ)))
        = ((1 - thetaCramer) / thetaCramer) * (c_b / ((k : ℝ) * Real.sqrt (k : ℝ))) := by ring
      _ ≤ ((1 - thetaCramer) / thetaCramer) ^ ((r₀ : ℝ) - (k : ℝ) * thetaCramer) *
            bernProb thetaCramer k (fun w => w ∈ survSet k ∧ wordOddCount w = r₀) :=
          mul_le_mul hexp_ge (le_trans hdiv_cb hcyc) (by positivity) (Real.rpow_pos_of_pos hrat.1 _).le
  calc c_b * ((1 - thetaCramer) / thetaCramer) * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k
      = rhoCramer ^ k * (c_b * ((1 - thetaCramer) / thetaCramer) * (k : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
    _ ≤ rhoCramer ^ k * _ := mul_le_mul_of_nonneg_left (le_trans hcomb hsingle) (pow_nonneg rhoCramer_pos.le k)

end CyclicShiftAndLowerBound

/-! ## Part 3: Sparre Andersen Bijection, Finite Spitzer Recursion, 3-Third Splitting Upper Bound, & Exact Log Rate -/

section SpitzerAndThreeThirdsUpperBound

/-- A drift parameter `p ∈ ℝ` has no zero-sum ties if `r ≠ k * p` for all `k ≥ 1, r : ℕ`. -/
def WalkNoTies (p : ℝ) : Prop :=
  ∀ k r : ℕ, 1 ≤ k → (r : ℝ) ≠ (k : ℝ) * p

/-- `thetaCramer = log 2 / log 3` has no zero-sum ties (`2^k ≠ 3^r` for all `k ≥ 1`). -/
theorem thetaCramer_walkNoTies : WalkNoTies thetaCramer := by
  intro k r hk heq
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmul : (r : ℝ) * Real.log 3 = (k : ℝ) * Real.log 2 := by
    unfold thetaCramer at heq
    have := congrArg (fun x => x * Real.log 3) heq
    rw [mul_div_assoc', div_mul_cancel₀ _ hl3.ne'] at this
    exact this
  have hexp := congrArg Real.exp hmul
  rw [mul_comm (r : ℝ), Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast,
    mul_comm (k : ℝ), Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast] at hexp
  have hnat : 3 ^ r = 2 ^ k := by exact_mod_cast hexp
  have h2dvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  rw [← hnat] at h2dvd
  have hodd : ∀ m : ℕ, ¬ (2 ∣ 3 ^ m) := by
    intro m; induction m with
    | zero => norm_num
    | succ m ih =>
      intro hd
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp (by rw [pow_succ] at hd; exact hd) with h1 | h2
      · exact ih h1
      · norm_num at h2
  exact hodd r h2dvd

/-- `1 - thetaCramer` also has no zero-sum ties. -/
theorem one_sub_thetaCramer_walkNoTies : WalkNoTies (1 - thetaCramer) := by
  intro k r hk heq
  have h01 := thetaCramer_pos_and_lt_one
  have hr_le : r ≤ k := by
    have hlt : (r : ℝ) < (k : ℝ) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      nlinarith only [heq, h01.1, hk_pos]
    exact_mod_cast hlt.le
  have hsub : ((k - r : ℕ) : ℝ) = (k : ℝ) * thetaCramer := by
    rw [Nat.cast_sub hr_le, heq]; ring
  exact thetaCramer_walkNoTies k (k - r) hk hsub

/-- Centered walk value `prefixOddCount j w - j * p` at time `j`. -/
noncomputable def walkVal (p : ℝ) {k : ℕ} (j : ℕ) (w : Fin k → Bool) : ℝ :=
  (prefixOddCount j w : ℝ) - (j : ℝ) * p

/-- Number of positive prefix sums `#{j ∈ [1, k] : walkVal p j w > 0}`. -/
noncomputable def wordPosCount (p : ℝ) {k : ℕ} (w : Fin k → Bool) : ℕ :=
  open Classical in
  ((Finset.Icc 1 k).filter (fun j => 0 < walkVal p j w)).card

/-- Survival event `stayPos p w`: every prefix sum `j ∈ [1, k]` stays strictly positive. -/
def stayPos (p : ℝ) {k : ℕ} (w : Fin k → Bool) : Prop :=
  ∀ j ∈ Finset.Icc 1 k, 0 < walkVal p j w

/-- Strictly negative survival event `stayNeg p w`: every prefix sum `j ∈ [1, k]` stays `< 0`. -/
def stayNeg (p : ℝ) {k : ℕ} (w : Fin k → Bool) : Prop :=
  ∀ j ∈ Finset.Icc 1 k, walkVal p j w < 0

/-- Survival probability `qSurv p n := ℙ_p(∀ 1 ≤ j ≤ n, S_j > 0)`. -/
noncomputable def qSurv (p : ℝ) (n : ℕ) : ℝ := bernProb p n (stayPos p)

/-- Negative survival probability `rNeg p n := ℙ_p(∀ 1 ≤ j ≤ n, S_j < 0)`. -/
noncomputable def rNeg (p : ℝ) (n : ℕ) : ℝ := bernProb p n (stayNeg p)

/-- Shifted barrier survival probability `qShift p n Δ := ℙ_p(∀ 1 ≤ j ≤ n, S_j ≥ -Δ)`. -/
noncomputable def qShift (p : ℝ) (n : ℕ) (Δ : ℝ) : ℝ :=
  bernProb p n (fun w => ∀ j ∈ Finset.Icc 1 n, -Δ ≤ walkVal p j w)

/-- Tail probability `pTail p k := ℙ_p(S_k > 0)`. -/
noncomputable def pTail (p : ℝ) (k : ℕ) : ℝ :=
  bernProb p k (fun w => (k : ℝ) * p < (wordOddCount w : ℝ))

theorem qSurv_zero (p : ℝ) : qSurv p 0 = 1 := by
  unfold qSurv stayPos
  have : bernProb p 0 (fun _ => True) = 1 := bernProb_univ_eq_one p 0
  rw [← this]; exact bernProb_congr fun _ => by simp

theorem rNeg_zero (p : ℝ) : rNeg p 0 = 1 := by
  unfold rNeg stayNeg
  have : bernProb p 0 (fun _ => True) = 1 := bernProb_univ_eq_one p 0
  rw [← this]; exact bernProb_congr fun _ => by simp

/-- Bit-flip symmetry: `rNeg p n = qSurv (1 - p) n` identically! -/
theorem rNeg_eq_qSurv_one_sub (p : ℝ) (n : ℕ) : rNeg p n = qSurv (1 - p) n := by
  unfold rNeg qSurv stayNeg stayPos bernProb
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun w i => !(w i)
  have hinv : ∀ w, flip (flip w) = w := fun w => by funext i; simp [flip]
  have hpref : ∀ (j : ℕ) (w : Fin n → Bool), j ≤ n →
      prefixOddCount j (flip w) + prefixOddCount j w = j := by
    intro j w hjn
    unfold prefixOddCount flip
    let A := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < j ∧ !(w i) = true)
    let B := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < j ∧ w i = true)
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [A, B, Finset.mem_filter] at h1 h2
      cases hw : w i <;> simp_all
    have hunion : A ∪ B = (Finset.univ : Finset (Fin n)).filter (fun i => i.val < j) := by
      ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases w i <;> simp
    change A.card + B.card = j
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hcard : ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < j)).card = (Finset.univ : Finset (Fin j)).card := by
      refine Finset.card_bij (fun (i : Fin n) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg (Fin.val (n := j)) hEq)
      · intro m _; exact ⟨⟨m.val, lt_of_lt_of_le m.isLt hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, Fin.ext rfl⟩
    exact hcard.trans (Finset.card_univ.trans (Fintype.card_fin j))
  have hodd : ∀ w, wordOddCount (flip w) = n - wordOddCount w := fun w => by
    have h := hpref n w le_rfl; rw [prefixOddCount_self, prefixOddCount_self] at h; omega
  have hwt : ∀ w, bernWeight p w = bernWeight (1 - p) (flip w) := fun w => by
    unfold bernWeight
    have hle := wordOddCount_le w
    rw [hodd w, Nat.sub_sub_self hle, sub_sub_cancel, mul_comm]
  refine Finset.sum_bij (fun w _ => flip w) (fun _ _ => Finset.mem_univ _)
    (fun w₁ _ w₂ _ hEq => by have := congrArg flip hEq; rwa [hinv, hinv] at this)
    (fun v _ => ⟨flip v, Finset.mem_univ _, hinv v⟩) ?_
  intro w _
  have hiff : (∀ j ∈ Finset.Icc 1 n, walkVal p j w < 0) ↔
      (∀ j ∈ Finset.Icc 1 n, 0 < walkVal (1 - p) j (flip w)) := by
    constructor <;> intro h j hj <;> have hjn := (Finset.mem_Icc.mp hj).2 <;> have hp := hpref j w hjn <;>
      have hpR : (prefixOddCount j (flip w) : ℝ) + (prefixOddCount j w : ℝ) = (j : ℝ) := by exact_mod_cast hp
    · have hjw := h j hj; unfold walkVal at hjw ⊢; linarith only [hjw, hpR]
    · have hjw := h j hj; unfold walkVal at hjw ⊢; linarith only [hjw, hpR]
  classical
  dsimp only
  split_ifs with h1 h2 h2
  · exact hwt w
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

-- List-based 2-line Sparre Andersen / Brandt bijection:

private noncomputable def listWalk (p : ℝ) (l : List Bool) : ℝ :=
  (l.count true : ℝ) - (l.length : ℝ) * p

private theorem listWalk_nil (p : ℝ) : listWalk p [] = 0 := by unfold listWalk; simp

private theorem listWalk_append (p : ℝ) (l₁ l₂ : List Bool) :
    listWalk p (l₁ ++ l₂) = listWalk p l₁ + listWalk p l₂ := by
  unfold listWalk
  rw [List.count_append, List.length_append, Nat.cast_add, Nat.cast_add]
  ring

private theorem listWalk_cons (p : ℝ) (b : Bool) (l : List Bool) :
    listWalk p (b :: l) = listWalk p [b] + listWalk p l := by
  simpa using listWalk_append p [b] l

private theorem listWalk_reverse (p : ℝ) (l : List Bool) :
    listWalk p l.reverse = listWalk p l := by
  unfold listWalk; rw [List.count_reverse, List.length_reverse]

private noncomputable def listPosCount (p : ℝ) (l : List Bool) : ℕ :=
  open Classical in
  ((Finset.Icc 1 l.length).filter (fun j => 0 < listWalk p (l.take j))).card

private def listIsUniqueMax (p : ℝ) (l : List Bool) (m : ℕ) : Prop :=
  m ≤ l.length ∧ ∀ j : ℕ, j ≤ l.length → j ≠ m → listWalk p (l.take j) < listWalk p (l.take m)

private noncomputable def saPhiRev (p : ℝ) : List Bool → List Bool
  | [] => []
  | b :: rest =>
      open Classical in
      let y := saPhiRev p rest
      if 0 < listWalk p (b :: rest) then b :: y else y ++ [b]

private noncomputable def saPsiRev (p : ℝ) : ℕ → List Bool → List Bool
  | 0, _ => []
  | n + 1, z =>
      open Classical in
      if 0 < listWalk p z then z.headD false :: saPsiRev p n z.tail
      else z.getLastD false :: saPsiRev p n z.dropLast

private theorem saPhiRev_length (p : ℝ) (r : List Bool) : (saPhiRev p r).length = r.length := by
  induction r with
  | nil => simp [saPhiRev]
  | cons b rest ih =>
    unfold saPhiRev; split_ifs <;> simp [ih]

private theorem saPhiRev_count (p : ℝ) (r : List Bool) : (saPhiRev p r).count true = r.count true := by
  induction r with
  | nil => simp [saPhiRev]
  | cons b rest ih =>
    unfold saPhiRev; split_ifs <;> simp [List.count_cons, List.count_append, ih]

private theorem listWalk_saPhiRev (p : ℝ) (r : List Bool) : listWalk p (saPhiRev p r) = listWalk p r := by
  unfold listWalk; rw [saPhiRev_count, saPhiRev_length]

private theorem saPsiRev_saPhiRev (p : ℝ) (r : List Bool) : saPsiRev p r.length (saPhiRev p r) = r := by
  induction r with
  | nil => simp [saPhiRev, saPsiRev]
  | cons b rest ih =>
    simp only [List.length_cons, saPhiRev, saPsiRev]
    by_cases hpos : 0 < listWalk p (b :: rest)
    · have hpos' : 0 < listWalk p (b :: saPhiRev p rest) := by
        have h1 : listWalk p (b :: saPhiRev p rest) = listWalk p [b] + listWalk p (saPhiRev p rest) :=
          listWalk_cons p b _
        rw [h1, listWalk_saPhiRev, ← listWalk_cons]; exact hpos
      simp only [hpos, hpos', ↓reduceIte, List.headD_cons, List.tail_cons, ih]
    · have hpos' : ¬ (0 < listWalk p (saPhiRev p rest ++ [b])) := by
        have h1 : listWalk p (saPhiRev p rest ++ [b]) = listWalk p (saPhiRev p rest) + listWalk p [b] :=
          listWalk_append p _ [b]
        rw [h1, listWalk_saPhiRev, add_comm, ← listWalk_cons]; exact hpos
      simp only [hpos, hpos', ↓reduceIte, List.getLastD_concat, List.dropLast_concat, ih]

private theorem listPosCount_append_singleton (p : ℝ) (l : List Bool) (b : Bool) :
    listPosCount p (l ++ [b]) =
      listPosCount p l + (open Classical in if 0 < listWalk p (l ++ [b]) then 1 else 0) := by
  classical
  unfold listPosCount
  have hlen : (l ++ [b]).length = l.length + 1 := by simp
  rw [hlen]
  have hsplit : Finset.Icc 1 (l.length + 1) = insert (l.length + 1) (Finset.Icc 1 l.length) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : l.length + 1 ∉ Finset.Icc 1 l.length := by simp
  rw [hsplit, Finset.filter_insert]
  have htake_eq : ((Finset.Icc 1 l.length).filter (fun j => 0 < listWalk p ((l ++ [b]).take j))).card =
      ((Finset.Icc 1 l.length).filter (fun j => 0 < listWalk p (l.take j))).card := by
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; rw [List.take_append_of_le_length h2] at hp; exact ⟨⟨h1, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩; refine ⟨⟨h1, h2⟩, ?_⟩; rwa [List.take_append_of_le_length h2]
  have htake_full : (l ++ [b]).take (l.length + 1) = l ++ [b] := by
    rw [List.take_of_length_le]; simp
  rw [htake_full]
  by_cases hpos : 0 < listWalk p (l ++ [b])
  · simp only [hpos, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (fun h => hnotmem (Finset.mem_filter.mp h).1), htake_eq]
  · simp only [hpos, ↓reduceIte, add_zero, htake_eq]

private theorem saPhiRev_isUniqueMax {p : ℝ} (hnt : WalkNoTies p) (r : List Bool) :
    listIsUniqueMax p (saPhiRev p r) (listPosCount p r.reverse) := by
  induction r with
  | nil =>
    refine ⟨by simp [saPhiRev, listPosCount], fun j hj hne => by simp [saPhiRev, listPosCount] at hj hne; omega⟩
  | cons b rest ih =>
    rcases ih with ⟨hm_le, hm_max⟩
    set m : ℕ := listPosCount p rest.reverse
    set y : List Bool := saPhiRev p rest
    have hy_len : y.length = rest.length := saPhiRev_length p rest
    have hrev : (b :: rest).reverse = rest.reverse ++ [b] := List.reverse_cons
    have hwalk_eq : listWalk p (rest.reverse ++ [b]) = listWalk p (b :: rest) := by
      rw [← hrev, listWalk_reverse]
    have hpc : listPosCount p (b :: rest).reverse =
        m + (open Classical in if 0 < listWalk p (b :: rest) then 1 else 0) := by
      rw [hrev, listPosCount_append_singleton, hwalk_eq]
    rw [hpc]; unfold saPhiRev
    by_cases hpos : 0 < listWalk p (b :: rest)
    · simp only [hpos, ↓reduceIte]
      refine ⟨by simp; omega, fun j hj hne => ?_⟩
      have htake_m1 : (b :: y).take (m + 1) = b :: y.take m := rfl
      rw [htake_m1, listWalk_cons]
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · rw [List.take_zero, listWalk_nil]
        have hy_le : listWalk p y ≤ listWalk p (y.take m) := by
          by_cases hmeq : m = y.length
          · rw [hmeq, List.take_length]
          · have hlt := hm_max y.length le_rfl (Ne.symm hmeq)
            rw [List.take_length] at hlt; exact le_of_lt hlt
        have htot : listWalk p [b] + listWalk p y = listWalk p (b :: rest) := by
          rw [listWalk_saPhiRev, ← listWalk_cons]
        linarith only [hy_le, htot, hpos]
      · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [List.take_succ_cons, listWalk_cons]
        have hi_le : i ≤ y.length := by simp at hj; omega
        have hi_ne : i ≠ m := by omega
        linarith only [hm_max i hi_le hi_ne]
    · simp only [hpos, ↓reduceIte, add_zero]
      have hneg : listWalk p (b :: rest) < 0 := by
        have hne : listWalk p (b :: rest) ≠ 0 := by
          unfold listWalk; intro h0
          have h1 : ((b :: rest).count true : ℝ) = ((b :: rest).length : ℝ) * p := by linarith only [h0]
          exact hnt (b :: rest).length ((b :: rest).count true) (by simp) h1
        exact lt_of_le_of_ne (not_lt.mp hpos) hne
      refine ⟨by rw [List.length_append, List.length_singleton]; exact Nat.le_succ_of_le hm_le, fun j hj hne => ?_⟩
      have htake_m : (y ++ [b]).take m = y.take m := List.take_append_of_le_length hm_le
      rw [htake_m]
      by_cases hjy : j ≤ y.length
      · rw [List.take_append_of_le_length hjy]; exact hm_max j hjy hne
      · have hjeq : j = y.length + 1 := by
          rw [List.length_append, List.length_singleton] at hj
          exact le_antisymm hj (Nat.succ_le_of_lt (not_le.mp hjy))
        rw [hjeq, show (y ++ [b]).take (y.length + 1) = y ++ [b] by rw [List.take_of_length_le]; simp]
        have htot : listWalk p (y ++ [b]) = listWalk p (b :: rest) := by
          rw [listWalk_append, listWalk_saPhiRev, add_comm, ← listWalk_cons]
        have h0_le : 0 ≤ listWalk p (y.take m) := by
          by_cases hm0 : m = 0
          · rw [hm0, List.take_zero, listWalk_nil]
          · exact le_of_lt (by simpa [listWalk_nil] using hm_max 0 (Nat.zero_le _) (Ne.symm hm0))
        linarith only [htot, hneg, h0_le]

-- Bridge between `Fin n → Bool` and `List Bool` of length `n`:

private theorem list_count_ofFn_eq_wordOddCount {n : ℕ} (w : Fin n → Bool) :
    (List.ofFn w).count true = wordOddCount w := by
  unfold wordOddCount
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih (fun i : Fin n => w i.succ)]
    have hsplit : ((Finset.univ : Finset (Fin (n + 1))).filter (fun i => w i = true)).card =
        (if w 0 = true then 1 else 0) +
          ((Finset.univ : Finset (Fin n)).filter (fun i => w i.succ = true)).card := by
      have hsum : ∀ (m : ℕ) (f : Fin m → Bool),
          ((Finset.univ : Finset (Fin m)).filter (fun i => f i = true)).card =
            ∑ i : Fin m, if f i = true then 1 else 0 := fun m f => by rw [Finset.sum_boole]; simp
      rw [hsum, hsum, Fin.sum_univ_succ]
    rw [hsplit]; cases w 0 <;> simp [add_comm]

private theorem list_count_take_ofFn_eq_prefixOddCount {n j : ℕ} (hjn : j ≤ n) (w : Fin n → Bool) :
    ((List.ofFn w).take j).count true = prefixOddCount j w := by
  have htake : (List.ofFn w).take j = List.ofFn (fun i : Fin j => w ⟨i.val, lt_of_lt_of_le i.isLt hjn⟩) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hjn]
    · intro i h1 h2; simp
  rw [htake, list_count_ofFn_eq_wordOddCount]
  unfold wordOddCount prefixOddCount
  refine Finset.card_bij (fun (i : Fin j) _ => (⟨i.val, lt_of_lt_of_le i.isLt hjn⟩ : Fin n)) ?_ ?_ ?_
  · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, (Finset.mem_filter.mp hi).2⟩
  · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg (Fin.val (n := n)) hEq)
  · intro m hm
    rcases (Finset.mem_filter.mp hm).2 with ⟨hmj, htrue⟩
    exact ⟨⟨m.val, hmj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩, Fin.ext rfl⟩

private theorem listWalk_take_ofFn_eq_walkVal (p : ℝ) {n j : ℕ} (hjn : j ≤ n) (w : Fin n → Bool) :
    listWalk p ((List.ofFn w).take j) = walkVal p j w := by
  unfold listWalk walkVal
  rw [list_count_take_ofFn_eq_prefixOddCount hjn, List.length_take, List.length_ofFn, Nat.min_eq_left hjn]

private theorem listPosCount_ofFn_eq_wordPosCount (p : ℝ) {n : ℕ} (w : Fin n → Bool) :
    listPosCount p (List.ofFn w) = wordPosCount p w := by
  classical
  unfold listPosCount wordPosCount
  rw [List.length_ofFn]
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩; rw [listWalk_take_ofFn_eq_walkVal p h2] at hp; exact ⟨⟨h1, h2⟩, hp⟩
  · rintro ⟨⟨h1, h2⟩, hp⟩; refine ⟨⟨h1, h2⟩, ?_⟩; rwa [listWalk_take_ofFn_eq_walkVal p h2]

/-- Unique maximum-time predicate for a `k`-bit walk `w : Fin k → Bool`. -/
def wordIsUniqueMax (p : ℝ) {n : ℕ} (w : Fin n → Bool) (m : ℕ) : Prop :=
  m ≤ n ∧ ∀ j : ℕ, j ≤ n → j ≠ m → walkVal p j w < walkVal p m w

/-- **Theorem 3.1 (`sparre_andersen_equivalence`) — Exact Sparre Andersen Equivalence Principle**:
for EVERY drift `p` with `WalkNoTies p`, EVERY `n : ℕ`, and EVERY `m ≤ n`:
`bernProb p n (fun w => wordPosCount p w = m) = qSurv p m * rNeg p (n - m)`! -/
theorem sparre_andersen_equivalence {p : ℝ} (hnt : WalkNoTies p) (n m : ℕ) (hmn : m ≤ n) :
    bernProb p n (fun w => wordPosCount p w = m) = qSurv p m * rNeg p (n - m) := by
  -- Step 1: Construct weight-preserving bijection `Φ : (Fin n → Bool) → (Fin n → Bool)` mapping `wordPosCount ↦ wordIsUniqueMax`:
  let Φ : (Fin n → Bool) → (Fin n → Bool) := fun w =>
    let z := saPhiRev p (List.ofFn w).reverse
    fun i => z[i.val]'(by rw [saPhiRev_length, List.length_reverse, List.length_ofFn]; exact i.isLt)
  have hofFn_Φ : ∀ w : Fin n → Bool, List.ofFn (Φ w) = saPhiRev p (List.ofFn w).reverse := by
    intro w
    apply List.ext_getElem
    · simp [saPhiRev_length]
    · intro i h1 h2; simp [Φ]
  have hΦ_inj : Function.Injective Φ := by
    intro w₁ w₂ hEq
    have hL : saPhiRev p (List.ofFn w₁).reverse = saPhiRev p (List.ofFn w₂).reverse := by
      rw [← hofFn_Φ w₁, ← hofFn_Φ w₂, hEq]
    have hrev : (List.ofFn w₁).reverse = (List.ofFn w₂).reverse := by
      have h1 := saPsiRev_saPhiRev p (List.ofFn w₁).reverse
      have h2 := saPsiRev_saPhiRev p (List.ofFn w₂).reverse
      simp only [List.length_reverse, List.length_ofFn] at h1 h2
      rw [← h1, ← h2, hL]
    have hof : List.ofFn w₁ = List.ofFn w₂ := List.reverse_injective hrev
    exact List.ofFn_injective hof
  have hΦ_bij : Function.Bijective Φ := Finite.injective_iff_bijective.mp hΦ_inj
  have hΦ_wt : ∀ w : Fin n → Bool, bernWeight p (Φ w) = bernWeight p w := by
    intro w; unfold bernWeight
    have hodd : wordOddCount (Φ w) = wordOddCount w := by
      rw [← list_count_ofFn_eq_wordOddCount (Φ w), hofFn_Φ w, saPhiRev_count,
        List.count_reverse, list_count_ofFn_eq_wordOddCount w]
    rw [hodd]
  have hΦ_max : ∀ w : Fin n → Bool, wordIsUniqueMax p (Φ w) (wordPosCount p w) := by
    intro w
    have h := saPhiRev_isUniqueMax hnt (List.ofFn w).reverse
    rw [List.reverse_reverse, listPosCount_ofFn_eq_wordPosCount, ← hofFn_Φ w] at h
    rcases h with ⟨hle, hmax⟩
    rw [List.length_ofFn] at hle
    refine ⟨hle, fun j hj hne => ?_⟩
    have hlt := hmax j (by rw [List.length_ofFn]; exact hj) hne
    rwa [listWalk_take_ofFn_eq_walkVal p hj, listWalk_take_ofFn_eq_walkVal p hle] at hlt
  have hprob_eq : bernProb p n (fun w => wordPosCount p w = m) =
      bernProb p n (fun w => wordIsUniqueMax p w m) := by
    unfold bernProb
    refine Finset.sum_bij (fun w _ => Φ w) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ hEq => hΦ_inj hEq) (fun z _ => let ⟨w, hw⟩ := hΦ_bij.2 z; ⟨w, Finset.mem_univ _, hw⟩) ?_
    intro w _
    have hiff : wordPosCount p w = m ↔ wordIsUniqueMax p (Φ w) m := by
      constructor
      · rintro rfl; exact hΦ_max w
      · intro hwm
        have hwp := hΦ_max w
        by_contra hne
        have h1 := hwp.2 m hmn (Ne.symm hne)
        have h2 := hwm.2 (wordPosCount p w) hwp.1 hne
        linarith only [h1, h2]
    by_cases hE : wordPosCount p w = m
    · have hF := hiff.mp hE; simp only [hE, hF, ↓reduceIte, hΦ_wt w]
    · have hF : ¬ wordIsUniqueMax p (Φ w) m := fun hf => hE (hiff.mpr hf)
      simp only [hE, hF, ↓reduceIte]
  rw [hprob_eq]
  -- Step 2: Factor `bernProb p n (wordIsUniqueMax p · m)` into reversed prefix `Fin m` and suffix `Fin (n - m)`:
  let splitEquiv : (Fin n → Bool) ≃ (Fin m → Bool) × (Fin (n - m) → Bool) :=
    { toFun := fun w =>
        (fun i => w ⟨m - 1 - i.val, by omega⟩, fun j => w ⟨m + j.val, by omega⟩)
      invFun := fun uv k =>
        if hk : k.val < m then uv.1 ⟨m - 1 - k.val, by omega⟩
        else uv.2 ⟨k.val - m, by omega⟩
      left_inv := fun w => by
        funext k; dsimp only
        by_cases hk : k.val < m
        · simp only [hk, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        · simp only [hk, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨u, v⟩ => by
        ext i
        · dsimp only; have h1 : m - 1 - i.val < m := by omega
          simp only [h1, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        · dsimp only; have h1 : ¬ (m + i.val < m) := by omega
          simp only [h1, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
  have hsplit_pref : ∀ (w : Fin n → Bool) (j : ℕ), j ≤ m →
      prefixOddCount (m - j) (splitEquiv w).1 + prefixOddCount j w = prefixOddCount m w := by
    intro w j hjm
    unfold prefixOddCount splitEquiv
    let A := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < j ∧ w i = true)
    let B := (Finset.univ : Finset (Fin n)).filter (fun i => j ≤ i.val ∧ i.val < m ∧ w i = true)
    have hB : ((Finset.univ : Finset (Fin m)).filter
        (fun i => i.val < m - j ∧ w ⟨m - 1 - i.val, by omega⟩ = true)).card = B.card := by
      refine Finset.card_bij (fun (i : Fin m) _ => (⟨m - 1 - i.val, by omega⟩ : Fin n)) ?_ ?_ ?_
      · intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, htrue⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, htrue⟩
      · intro i₁ _ i₂ _ hEq
        have hv : m - 1 - i₁.val = m - 1 - i₂.val := congrArg Fin.val hEq
        have h1 := i₁.isLt; have h2 := i₂.isLt; exact Fin.ext (by omega)
      · intro l hl
        rcases (Finset.mem_filter.mp hl).2 with ⟨hjl, hlm, htrue⟩
        refine ⟨⟨m - 1 - l.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩,
          Fin.ext (by dsimp; omega)⟩
        have hfin : (⟨m - 1 - (m - 1 - l.val), by omega⟩ : Fin n) = l := Fin.ext (by dsimp; omega)
        rwa [hfin]
    have hdisj : Disjoint B A := Finset.disjoint_left.mpr fun l h1 h2 => by
      simp only [A, B, Finset.mem_filter] at h1 h2; omega
    have hunion : B ∪ A = (Finset.univ : Finset (Fin n)).filter (fun l => l.val < m ∧ w l = true) := by
      ext l; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; by_cases hlj : l.val < j
        · right; exact ⟨hlj, h2⟩
        · left; exact ⟨by omega, h1, h2⟩
    change ((Finset.univ : Finset (Fin m)).filter (fun i => i.val < m - j ∧ w ⟨m - 1 - i.val, by omega⟩ = true)).card +
      A.card = ((Finset.univ : Finset (Fin n)).filter (fun l => l.val < m ∧ w l = true)).card
    rw [hB, ← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit_suff : ∀ (w : Fin n → Bool) (t : ℕ), t ≤ n - m →
      prefixOddCount m w + prefixOddCount t (splitEquiv w).2 = prefixOddCount (m + t) w := by
    intro w t htm
    unfold prefixOddCount splitEquiv
    let A := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < m ∧ w i = true)
    let B := (Finset.univ : Finset (Fin n)).filter (fun i => m ≤ i.val ∧ i.val < m + t ∧ w i = true)
    have hB : ((Finset.univ : Finset (Fin (n - m))).filter
        (fun i => i.val < t ∧ w ⟨m + i.val, by omega⟩ = true)).card = B.card := by
      refine Finset.card_bij (fun (i : Fin (n - m)) _ => (⟨m + i.val, by omega⟩ : Fin n)) ?_ ?_ ?_
      · intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, htrue⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, htrue⟩
      · intro i₁ _ i₂ _ hEq
        have hv : m + i₁.val = m + i₂.val := congrArg Fin.val hEq
        exact Fin.ext (by omega)
      · intro l hl
        rcases (Finset.mem_filter.mp hl).2 with ⟨hml, hlmt, htrue⟩
        refine ⟨⟨l.val - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩,
          Fin.ext (by dsimp; omega)⟩
        have hfin : (⟨m + (l.val - m), by omega⟩ : Fin n) = l := Fin.ext (by dsimp; omega)
        rwa [hfin]
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun l h1 h2 => by
      simp only [A, B, Finset.mem_filter] at h1 h2; omega
    have hunion : A ∪ B = (Finset.univ : Finset (Fin n)).filter (fun l => l.val < m + t ∧ w l = true) := by
      ext l; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨_, h1, h2⟩) <;> exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; by_cases hlm : l.val < m
        · left; exact ⟨hlm, h2⟩
        · right; exact ⟨by omega, h1, h2⟩
    change A.card + ((Finset.univ : Finset (Fin (n - m))).filter (fun i => i.val < t ∧ w ⟨m + i.val, by omega⟩ = true)).card =
      ((Finset.univ : Finset (Fin n)).filter (fun l => l.val < m + t ∧ w l = true)).card
    rw [hB, ← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit_wt : ∀ w : Fin n → Bool,
      bernWeight p w = bernWeight p (splitEquiv w).1 * bernWeight p (splitEquiv w).2 := by
    intro w
    have h1 := hsplit_pref w 0 (Nat.zero_le m)
    rw [Nat.sub_zero, prefixOddCount_zero, add_zero, prefixOddCount_self] at h1
    have h2 := hsplit_suff w (n - m) le_rfl
    rw [Nat.add_sub_of_le hmn, prefixOddCount_self, prefixOddCount_self, ← h1] at h2
    have hl1 := wordOddCount_le (splitEquiv w).1
    have hl2 := wordOddCount_le (splitEquiv w).2
    have hsub : n - wordOddCount w = (m - wordOddCount (splitEquiv w).1) + ((n - m) - wordOddCount (splitEquiv w).2) := by
      omega
    unfold bernWeight
    rw [hsub, ← h2, pow_add, pow_add]; ring
  have hsplit_iff : ∀ w : Fin n → Bool,
      wordIsUniqueMax p w m ↔ stayPos p (splitEquiv w).1 ∧ stayNeg p (splitEquiv w).2 := by
    intro w
    constructor
    · rintro ⟨_, hmax⟩
      refine ⟨fun r hr => ?_, fun t ht => ?_⟩
      · have hr1 := (Finset.mem_Icc.mp hr).1
        have hrm := (Finset.mem_Icc.mp hr).2
        have hlt := hmax (m - r) (by omega) (by omega)
        have hadd := hsplit_pref w (m - r) (by omega)
        rw [Nat.sub_sub_self hrm] at hadd
        have haddR : (prefixOddCount r (splitEquiv w).1 : ℝ) + (prefixOddCount (m - r) w : ℝ) =
            (prefixOddCount m w : ℝ) := by exact_mod_cast hadd
        have hsubR : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hrm
        unfold walkVal at hlt ⊢; rw [hsubR] at hlt; linarith only [hlt, haddR]
      · have ht1 := (Finset.mem_Icc.mp ht).1
        have htn := (Finset.mem_Icc.mp ht).2
        have hlt := hmax (m + t) (by omega) (by omega)
        have hadd := hsplit_suff w t htn
        have haddR : (prefixOddCount m w : ℝ) + (prefixOddCount t (splitEquiv w).2 : ℝ) =
            (prefixOddCount (m + t) w : ℝ) := by exact_mod_cast hadd
        unfold walkVal at hlt ⊢; push_cast at hlt; linarith only [hlt, haddR]
    · rintro ⟨hpos, hneg⟩
      refine ⟨hmn, fun j hj hne => ?_⟩
      by_cases hjm : j < m
      · have hr := hpos (m - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hadd := hsplit_pref w j (by omega)
        have haddR : (prefixOddCount (m - j) (splitEquiv w).1 : ℝ) + (prefixOddCount j w : ℝ) =
            (prefixOddCount m w : ℝ) := by exact_mod_cast hadd
        have hsubR : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
        unfold walkVal at hr ⊢; rw [hsubR] at hr; linarith only [hr, haddR]
      · have hgt : m < j := by omega
        have ht := hneg (j - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hadd := hsplit_suff w (j - m) (by omega)
        rw [Nat.add_sub_of_le (by omega : m ≤ j)] at hadd
        have haddR : (prefixOddCount m w : ℝ) + (prefixOddCount (j - m) (splitEquiv w).2 : ℝ) =
            (prefixOddCount j w : ℝ) := by exact_mod_cast hadd
        have hsubR : ((j - m : ℕ) : ℝ) = (j : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
        unfold walkVal at ht ⊢; rw [hsubR] at ht; linarith only [ht, haddR]
  unfold qSurv rNeg bernProb
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_bij (fun w _ => splitEquiv w) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ hEq => splitEquiv.injective hEq)
    (fun uv _ => ⟨splitEquiv.symm uv, Finset.mem_univ _, splitEquiv.apply_symm_apply uv⟩) ?_
  intro w _
  by_cases hE : wordIsUniqueMax p w m
  · have hF := (hsplit_iff w).mp hE
    simp only [hE, hF.1, hF.2, ↓reduceIte, hsplit_wt w]
  · have hnot : ¬ (stayPos p (splitEquiv w).1 ∧ stayNeg p (splitEquiv w).2) := fun h => hE ((hsplit_iff w).mpr h)
    by_cases h1 : stayPos p (splitEquiv w).1
    · have h2 : ¬ stayNeg p (splitEquiv w).2 := fun h2 => hnot ⟨h1, h2⟩
      simp only [hE, h1, h2, ↓reduceIte, mul_zero]
    · simp only [hE, h1, ↓reduceIte, zero_mul]

/-- **Theorem 3.2 (`spitzer_finite_recursion`) — Exact Finite Spitzer Recursion**:
for EVERY `p` with `WalkNoTies p` and EVERY `n : ℕ`:
`(n : ℝ) * qSurv p n = ∑ k ∈ Finset.Icc 1 n, pTail p k * qSurv p (n - k)`! -/
theorem spitzer_finite_recursion {p : ℝ} (hnt : WalkNoTies p) :
    ∀ n : ℕ, (n : ℝ) * qSurv p n = ∑ k ∈ Finset.Icc 1 n, pTail p k * qSurv p (n - k) := by
  -- 1. Exact convolution of `qSurv` and `rNeg` equals `1`:
  have hconv_one : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), qSurv p m * rNeg p (n - m) = 1 := by
    intro n
    have hsum : ∑ m ∈ Finset.range (n + 1), bernProb p n (fun w => wordPosCount p w = m) = 1 := by
      rw [← bernProb_univ_eq_one p n]
      unfold bernProb
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hmem : wordPosCount p w ∈ Finset.range (n + 1) := by
        unfold wordPosCount
        have hle : ((Finset.Icc 1 n).filter (fun j => 0 < walkVal p j w)).card ≤ (Finset.Icc 1 n).card :=
          Finset.card_filter_le _ _
        rw [Nat.card_Icc] at hle; exact Finset.mem_range.mpr (by omega)
      have hcongr : (∑ m ∈ Finset.range (n + 1),
          @ite ℝ (wordPosCount p w = m) (Classical.propDecidable _) (bernWeight p w) 0) =
          ∑ m ∈ Finset.range (n + 1), if wordPosCount p w = m then bernWeight p w else 0 :=
        Finset.sum_congr rfl fun m _ => by by_cases hm : wordPosCount p w = m <;> simp [hm]
      rw [hcongr, Finset.sum_ite_eq (Finset.range (n + 1)) (wordPosCount p w)]
      simp only [hmem, ↓reduceIte]
    rw [← hsum]
    refine Finset.sum_congr rfl fun m hm =>
      (sparre_andersen_equivalence hnt n m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).symm
  -- 2. Expected positive prefix-sum count identity `∑ m * q_m * r_{n-m} = ∑_{k=1}^n pTail k`:
  have hprefix_marg : ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      bernProb p n (fun w => 0 < walkVal p k w) = pTail p k := by
    intro n k hk1 hkn
    let splitK : (Fin n → Bool) ≃ (Fin k → Bool) × (Fin (n - k) → Bool) :=
      { toFun := fun w => (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hkn⟩, fun j => w ⟨k + j.val, by omega⟩)
        invFun := fun uv i => if hi : i.val < k then uv.1 ⟨i.val, hi⟩ else uv.2 ⟨i.val - k, by omega⟩
        left_inv := fun w => by
          funext i; dsimp only; by_cases hi : i.val < k
          · simp only [hi, ↓reduceDIte]
          · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨u, v⟩ => by
          ext i
          · dsimp only; simp only [i.isLt, ↓reduceDIte]
          · dsimp only; have h1 : ¬ (k + i.val < k) := by omega
            simp only [h1, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
    have hpref_eq : ∀ w : Fin n → Bool, prefixOddCount k w = wordOddCount (splitK w).1 := by
      intro w; unfold prefixOddCount wordOddCount splitK
      refine Finset.card_bij (fun (i : Fin n) hi => (⟨i.val, (Finset.mem_filter.mp hi).2.1⟩ : Fin k)) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
      · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg (Fin.val (n := k)) hEq)
      · intro m hm
        exact ⟨⟨m.val, lt_of_lt_of_le m.isLt hkn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt, (Finset.mem_filter.mp hm).2⟩, Fin.ext rfl⟩
    have hwt_eq : ∀ w : Fin n → Bool, bernWeight p w = bernWeight p (splitK w).1 * bernWeight p (splitK w).2 := by
      intro w
      have htot : wordOddCount w = wordOddCount (splitK w).1 + wordOddCount (splitK w).2 := by
        rw [← hpref_eq w]
        unfold wordOddCount prefixOddCount splitK
        let A := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < k ∧ w i = true)
        let B := (Finset.univ : Finset (Fin n)).filter (fun i => k ≤ i.val ∧ w i = true)
        have hB : ((Finset.univ : Finset (Fin (n - k))).filter (fun j => w ⟨k + j.val, by omega⟩ = true)).card = B.card := by
          refine Finset.card_bij (fun (j : Fin (n - k)) _ => (⟨k + j.val, by omega⟩ : Fin n)) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ hEq; have hv : k + j₁.val = k + j₂.val := congrArg Fin.val hEq; exact Fin.ext (by omega)
          · intro l hl
            rcases (Finset.mem_filter.mp hl).2 with ⟨hkl, htrue⟩
            refine ⟨⟨l.val - k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
            have hfin : (⟨k + (l.val - k), by omega⟩ : Fin n) = l := Fin.ext (by dsimp; omega)
            rwa [hfin]
        have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun l h1 h2 => by
          simp only [A, B, Finset.mem_filter] at h1 h2; omega
        have hunion : A ∪ B = (Finset.univ : Finset (Fin n)).filter (fun i => w i = true) := by
          ext l; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro h
            by_cases hlk : l.val < k
            · exact Or.inl ⟨hlk, h⟩
            · exact Or.inr ⟨by omega, h⟩
        change ((Finset.univ : Finset (Fin n)).filter (fun i => w i = true)).card =
          A.card + ((Finset.univ : Finset (Fin (n - k))).filter (fun j => w ⟨k + j.val, by omega⟩ = true)).card
        rw [hB, ← Finset.card_union_of_disjoint hdisj, hunion]
      have hl1 := wordOddCount_le (splitK w).1
      have hl2 := wordOddCount_le (splitK w).2
      have hsub : n - wordOddCount w = (k - wordOddCount (splitK w).1) + ((n - k) - wordOddCount (splitK w).2) := by omega
      unfold bernWeight; rw [hsub, htot, pow_add, pow_add]; ring
    have h1 := bernProb_univ_eq_one p (n - k)
    rw [← mul_one (pTail p k), ← h1]
    unfold pTail bernProb
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun w _ => splitK w) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ hEq => splitK.injective hEq)
      (fun uv _ => ⟨splitK.symm uv, Finset.mem_univ _, splitK.apply_symm_apply uv⟩) ?_
    intro w _
    have hiff : 0 < walkVal p k w ↔ (k : ℝ) * p < (wordOddCount (splitK w).1 : ℝ) := by
      unfold walkVal; rw [hpref_eq w]; constructor <;> intro h <;> linarith only [h]
    by_cases hE : 0 < walkVal p k w
    · have hF := hiff.mp hE; simp only [hE, hF, ↓reduceIte, hwt_eq w]
    · have hF : ¬ ((k : ℝ) * p < (wordOddCount (splitK w).1 : ℝ)) := fun hf => hE (hiff.mpr hf)
      simp only [hE, hF, ↓reduceIte, zero_mul]
  have hexp_eq : ∀ n : ℕ,
      ∑ m ∈ Finset.range (n + 1), (m : ℝ) * (qSurv p m * rNeg p (n - m)) =
        ∑ k ∈ Finset.Icc 1 n, pTail p k := by
    intro n
    have hlhs : ∑ m ∈ Finset.range (n + 1), (m : ℝ) * (qSurv p m * rNeg p (n - m)) =
        ∑ w : Fin n → Bool, (wordPosCount p w : ℝ) * bernWeight p w := by
      have hstep : ∑ m ∈ Finset.range (n + 1), (m : ℝ) * bernProb p n (fun w => wordPosCount p w = m) =
          ∑ w : Fin n → Bool, (wordPosCount p w : ℝ) * bernWeight p w := by
        unfold bernProb
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hmem : wordPosCount p w ∈ Finset.range (n + 1) := by
          unfold wordPosCount
          have hle : ((Finset.Icc 1 n).filter (fun j => 0 < walkVal p j w)).card ≤ (Finset.Icc 1 n).card :=
            Finset.card_filter_le _ _
          rw [Nat.card_Icc] at hle; exact Finset.mem_range.mpr (by omega)
        have hrew : (∑ m ∈ Finset.range (n + 1), (m : ℝ) *
            @ite ℝ (wordPosCount p w = m) (Classical.propDecidable _) (bernWeight p w) 0) =
            ∑ m ∈ Finset.range (n + 1), if wordPosCount p w = m then (m : ℝ) * bernWeight p w else 0 :=
          Finset.sum_congr rfl fun m _ => by by_cases hm : wordPosCount p w = m <;> simp [hm]
        rw [hrew, Finset.sum_ite_eq (Finset.range (n + 1)) (wordPosCount p w)]
        simp only [hmem, ↓reduceIte]
      rw [← hstep]
      refine Finset.sum_congr rfl fun m hm => by
        rw [sparre_andersen_equivalence hnt n m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    have hrhs : ∑ k ∈ Finset.Icc 1 n, pTail p k =
        ∑ w : Fin n → Bool, (wordPosCount p w : ℝ) * bernWeight p w := by
      calc ∑ k ∈ Finset.Icc 1 n, pTail p k
          = ∑ k ∈ Finset.Icc 1 n, bernProb p n (fun w => 0 < walkVal p k w) :=
            Finset.sum_congr rfl fun k hk =>
              (hprefix_marg n k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).symm
        _ = ∑ w : Fin n → Bool, ∑ k ∈ Finset.Icc 1 n, if 0 < walkVal p k w then bernWeight p w else 0 := by
            unfold bernProb; exact Finset.sum_comm
        _ = ∑ w : Fin n → Bool, (wordPosCount p w : ℝ) * bernWeight p w := by
            refine Finset.sum_congr rfl fun w _ => ?_
            unfold wordPosCount
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hlhs, hrhs]
  -- 3. Finite convolution inversion (`∑_{j=0}^n d_j r_{n-j} = 0` and `r_0 = 1` ⇒ `d_n = 0`):
  let d : ℕ → ℝ := fun n => (n : ℝ) * qSurv p n - ∑ k ∈ Finset.Icc 1 n, pTail p k * qSurv p (n - k)
  have hconv_zero : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), d j * rNeg p (n - j) = 0 := by
    intro n
    dsimp only [d]
    have hsplit : ∑ j ∈ Finset.range (n + 1),
        ((j : ℝ) * qSurv p j - ∑ k ∈ Finset.Icc 1 j, pTail p k * qSurv p (j - k)) * rNeg p (n - j) =
        (∑ j ∈ Finset.range (n + 1), (j : ℝ) * (qSurv p j * rNeg p (n - j))) -
        (∑ j ∈ Finset.range (n + 1), (∑ k ∈ Finset.Icc 1 j, pTail p k * qSurv p (j - k)) * rNeg p (n - j)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, hexp_eq n]
    have hswap : ∑ j ∈ Finset.range (n + 1), (∑ k ∈ Finset.Icc 1 j, pTail p k * qSurv p (j - k)) * rNeg p (n - j) =
        ∑ k ∈ Finset.Icc 1 n, pTail p k := by
      have h1 : ∀ j ∈ Finset.range (n + 1),
          (∑ k ∈ Finset.Icc 1 j, pTail p k * qSurv p (j - k)) * rNeg p (n - j) =
          ∑ k ∈ Finset.Icc 1 n, if k ≤ j then pTail p k * (qSurv p (j - k) * rNeg p (n - j)) else 0 := by
        intro j hj
        rw [Finset.sum_mul, ← Finset.sum_filter]
        have hflt : (Finset.Icc 1 n).filter (fun k => k ≤ j) = Finset.Icc 1 j := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
          have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); omega
        rw [hflt]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      have hbij : ∑ j ∈ (Finset.range (n + 1)).filter (fun j => k ≤ j), qSurv p (j - k) * rNeg p (n - j) =
          ∑ m ∈ Finset.range (n - k + 1), qSurv p m * rNeg p ((n - k) - m) := by
        refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ hEq
          have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2; omega
        · intro m hm; simp only [Finset.mem_range] at hm
          exact ⟨k + m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        · intro j hj; have hkj := (Finset.mem_filter.mp hj).2
          rw [show n - k - (j - k) = n - j by omega]
      rw [hbij, hconv_one (n - k), mul_one]
    rw [hswap, sub_self]
  have hd_zero : ∀ n : ℕ, d n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hsum := hconv_zero n
      rw [Finset.sum_range_succ, Nat.sub_self, rNeg_zero, mul_one] at hsum
      have hprev : ∑ j ∈ Finset.range n, d j * rNeg p (n - j) = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [ih j (Finset.mem_range.mp hj), zero_mul]
      linarith only [hsum, hprev]
  intro n
  have h := hd_zero n
  dsimp only [d] at h
  linarith only [h]

-- Elementary Binomial Peak Upper Bound AND Zero-Fourier Binomial Median Error:

/-- Elementary binomial variance identity `∑_{r=0}^k (r - k p)^2 C(k,r) p^r (1-p)^{k-r} = k p (1 - p)`. -/
private theorem bernBinomProb_variance (p : ℝ) (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), ((r : ℝ) - (k : ℝ) * p) ^ 2 * bernBinomProb p k r =
      (k : ℝ) * p * (1 - p) := by
  have h0 : ∑ r ∈ Finset.range (k + 1), bernBinomProb p k r = 1 := by
    calc ∑ r ∈ Finset.range (k + 1), bernBinomProb p k r
        = ∑ r ∈ Finset.range (k + 1), p ^ r * (1 - p) ^ (k - r) * (Nat.choose k r : ℝ) :=
          Finset.sum_congr rfl fun r _ => by unfold bernBinomProb; ring
      _ = (p + (1 - p)) ^ k := (add_pow p (1 - p) k).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have h1 : ∑ r ∈ Finset.range (k + 1), (r : ℝ) * bernBinomProb p k r = (k : ℝ) * p := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [bernBinomProb]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ r ∈ Finset.range (m + 1),
          ((r + 1 : ℕ) : ℝ) * bernBinomProb p (m + 1) (r + 1) =
            ((m + 1 : ℕ) : ℝ) * p * bernBinomProb p m r := by
        intro r hr
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hch : (r + 1) * Nat.choose (m + 1) (r + 1) = (m + 1) * Nat.choose m r := by
          have := Nat.add_one_mul_choose_eq m r; linarith
        have hchR : ((r + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (r + 1) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ) := by exact_mod_cast hch
        unfold bernBinomProb
        rw [Nat.succ_sub_succ, pow_succ]
        linear_combination p ^ r * (1 - p) ^ (m - r) * p * hchR
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have h0m : ∑ r ∈ Finset.range (m + 1), bernBinomProb p m r = 1 := by
        calc ∑ r ∈ Finset.range (m + 1), bernBinomProb p m r
            = ∑ r ∈ Finset.range (m + 1), p ^ r * (1 - p) ^ (m - r) * (Nat.choose m r : ℝ) :=
              Finset.sum_congr rfl fun r _ => by unfold bernBinomProb; ring
          _ = (p + (1 - p)) ^ m := (add_pow p (1 - p) m).symm
          _ = 1 := by rw [add_sub_cancel, one_pow]
      rw [h0m, mul_one]
  have h2 : ∑ r ∈ Finset.range (k + 1), (r : ℝ) * ((r : ℝ) - 1) * bernBinomProb p k r =
      (k : ℝ) * ((k : ℝ) - 1) * p ^ 2 := by
    by_cases hk2 : k < 2
    · interval_cases k <;> simp [bernBinomProb, Finset.sum_range_succ]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hterm0 : ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) - 1) * bernBinomProb p (m + 2) 0 = 0 := by norm_num
      have hterm1 : ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * bernBinomProb p (m + 2) (0 + 1) = 0 := by norm_num
      rw [hterm0, hterm1, add_zero, add_zero]
      have hterm : ∀ r ∈ Finset.range (m + 1),
          ((r + 1 + 1 : ℕ) : ℝ) * (((r + 1 + 1 : ℕ) : ℝ) - 1) * bernBinomProb p (m + 2) (r + 1 + 1) =
            ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * p ^ 2 * bernBinomProb p m r := by
        intro r hr
        have hch1 : (r + 2) * Nat.choose (m + 2) (r + 2) = (m + 2) * Nat.choose (m + 1) (r + 1) := by
          have := Nat.add_one_mul_choose_eq (m + 1) (r + 1); linarith
        have hch2 : (r + 1) * Nat.choose (m + 1) (r + 1) = (m + 1) * Nat.choose m r := by
          have := Nat.add_one_mul_choose_eq m r; linarith
        have hch : (r + 2) * (r + 1) * Nat.choose (m + 2) (r + 2) = (m + 2) * (m + 1) * Nat.choose m r := by
          calc (r + 2) * (r + 1) * Nat.choose (m + 2) (r + 2)
              = (r + 1) * ((r + 2) * Nat.choose (m + 2) (r + 2)) := by ring
            _ = (r + 1) * ((m + 2) * Nat.choose (m + 1) (r + 1)) := by rw [hch1]
            _ = (m + 2) * ((r + 1) * Nat.choose (m + 1) (r + 1)) := by ring
            _ = (m + 2) * ((m + 1) * Nat.choose m r) := by rw [hch2]
            _ = (m + 2) * (m + 1) * Nat.choose m r := by ring
        have hchR : ((r + 1 + 1 : ℕ) : ℝ) * (((r + 1 + 1 : ℕ) : ℝ) - 1) *
            (Nat.choose (m + 2) (r + 1 + 1) : ℝ) =
            ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) - 1) * (Nat.choose m r : ℝ) := by
          have hR : ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (Nat.choose (m + 2) (r + 2) : ℝ) =
              ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (Nat.choose m r : ℝ) := by exact_mod_cast hch
          push_cast at hR ⊢; linarith only [hR]
        unfold bernBinomProb
        rw [show m + 2 - (r + 1 + 1) = m - r by omega, show r + 1 + 1 = r + 2 by omega, pow_add]
        linear_combination p ^ r * p ^ 2 * (1 - p) ^ (m - r) * hchR
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have h0m : ∑ r ∈ Finset.range (m + 1), bernBinomProb p m r = 1 := by
        calc ∑ r ∈ Finset.range (m + 1), bernBinomProb p m r
            = ∑ r ∈ Finset.range (m + 1), p ^ r * (1 - p) ^ (m - r) * (Nat.choose m r : ℝ) :=
              Finset.sum_congr rfl fun r _ => by unfold bernBinomProb; ring
          _ = (p + (1 - p)) ^ m := (add_pow p (1 - p) m).symm
          _ = 1 := by rw [add_sub_cancel, one_pow]
      rw [h0m, mul_one]
  calc ∑ r ∈ Finset.range (k + 1), ((r : ℝ) - (k : ℝ) * p) ^ 2 * bernBinomProb p k r
      = ∑ r ∈ Finset.range (k + 1),
          ((r : ℝ) * ((r : ℝ) - 1) * bernBinomProb p k r +
            (1 - 2 * (k : ℝ) * p) * ((r : ℝ) * bernBinomProb p k r) +
            ((k : ℝ) * p) ^ 2 * bernBinomProb p k r) :=
        Finset.sum_congr rfl fun r _ => by ring
    _ = (∑ r ∈ Finset.range (k + 1), (r : ℝ) * ((r : ℝ) - 1) * bernBinomProb p k r) +
        (1 - 2 * (k : ℝ) * p) * (∑ r ∈ Finset.range (k + 1), (r : ℝ) * bernBinomProb p k r) +
        ((k : ℝ) * p) ^ 2 * (∑ r ∈ Finset.range (k + 1), bernBinomProb p k r) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (k : ℝ) * ((k : ℝ) - 1) * p ^ 2 + (1 - 2 * (k : ℝ) * p) * ((k : ℝ) * p) + ((k : ℝ) * p) ^ 2 * 1 := by
        rw [h2, h1, h0]
    _ = (k : ℝ) * p * (1 - p) := by ring

/-- **Theorem 3.3 (`bernBinomProb_le_div_sqrt`) — Uniform Binomial Peak Upper Bound**:
for EVERY `p ∈ (0, 1)`, `∃ C > 0` such that for ALL `n ≥ 1` and ALL `r : ℕ`,
`bernBinomProb p n r ≤ C / √n`! -/
theorem bernBinomProb_le_div_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, bernBinomProb p n r ≤ C / Real.sqrt (n : ℝ) := by
  have h1p : 0 < 1 - p := by linarith only [hp1]
  -- Unimodality of `bernBinomProb p n r`: maximized at `r₀ = ⌊(n + 1) p⌋₊`:
  have hmode : ∀ n r : ℕ, bernBinomProb p n r ≤ bernBinomProb p n ⌊((n : ℝ) + 1) * p⌋₊ := by
    intro n r
    set r₀ : ℕ := ⌊((n : ℝ) + 1) * p⌋₊
    have hr₀_le : r₀ ≤ n := by
      have hlt : ((n : ℝ) + 1) * p < (n : ℝ) + 1 := by nlinarith only [hp1, Nat.cast_nonneg (α := ℝ) n]
      exact Nat.lt_succ_iff.mp ((Nat.floor_lt (by positivity)).mpr (by push_cast; linarith only [hlt]))
    have hstep_up : ∀ j : ℕ, j < r₀ → bernBinomProb p n j ≤ bernBinomProb p n (j + 1) := by
      intro j hj
      have hj1_nat : j + 1 ≤ r₀ := by omega
      have hj1_R : ((j + 1 : ℕ) : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hj1_nat
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * p :=
        le_trans hj1_R (Nat.floor_le (by positivity))
      have hjn : j + 1 ≤ n := by omega
      have hch : (j + 1) * Nat.choose n (j + 1) = (n - j) * Nat.choose n j := by
        have := Nat.choose_succ_right_eq n j; linarith
      have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose n (j + 1) : ℝ) =
          ((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by exact_mod_cast hch
      have hsub : n - j = (n - (j + 1)) + 1 := by omega
      unfold bernBinomProb
      rw [hsub, pow_succ (1 - p), pow_succ p]
      have hineq : ((j + 1 : ℕ) : ℝ) * (1 - p) ≤ ((n - j : ℕ) : ℝ) * p := by
        rw [Nat.cast_sub (by omega : j ≤ n)]; push_cast at hj1 ⊢; linarith only [hj1]
      have hmul : ((j + 1 : ℕ) : ℝ) * ((Nat.choose n j : ℝ) * p ^ j * ((1 - p) ^ (n - (j + 1)) * (1 - p))) ≤
          ((j + 1 : ℕ) : ℝ) * ((Nat.choose n (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - (j + 1))) := by
        have hA : ((j + 1 : ℕ) : ℝ) * ((Nat.choose n (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - (j + 1))) =
            ((n - j : ℕ) : ℝ) * p * ((Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - (j + 1))) := by
          linear_combination p ^ j * p * (1 - p) ^ (n - (j + 1)) * hchR
        have hB : ((j + 1 : ℕ) : ℝ) * ((Nat.choose n j : ℝ) * p ^ j * ((1 - p) ^ (n - (j + 1)) * (1 - p))) =
            ((j + 1 : ℕ) : ℝ) * (1 - p) * ((Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - (j + 1))) := by ring
        rw [hA, hB]
        exact mul_le_mul_of_nonneg_right hineq (by positivity)
      exact le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr (Nat.succ_pos j))
    have hstep_dn : ∀ j : ℕ, r₀ ≤ j → j < n → bernBinomProb p n (j + 1) ≤ bernBinomProb p n j := by
      intro j hj hjn
      have hj1 : ((n : ℝ) + 1) * p < ((j + 1 : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (((n : ℝ) + 1) * p)
        have hge : (r₀ : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; exact_mod_cast (show r₀ + 1 ≤ j + 1 by omega)
        linarith only [hlt, hge]
      have hch : (j + 1) * Nat.choose n (j + 1) = (n - j) * Nat.choose n j := by
        have := Nat.choose_succ_right_eq n j; linarith
      have hchR : ((j + 1 : ℕ) : ℝ) * (Nat.choose n (j + 1) : ℝ) =
          ((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by exact_mod_cast hch
      have hsub : n - j = (n - (j + 1)) + 1 := by omega
      unfold bernBinomProb
      rw [hsub, pow_succ (1 - p), pow_succ p]
      have hineq : ((n - j : ℕ) : ℝ) * p ≤ ((j + 1 : ℕ) : ℝ) * (1 - p) := by
        rw [Nat.cast_sub (by omega : j ≤ n)]; push_cast at hj1 ⊢; linarith only [hj1]
      have hmul : ((j + 1 : ℕ) : ℝ) * ((Nat.choose n (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - (j + 1))) ≤
          ((j + 1 : ℕ) : ℝ) * ((Nat.choose n j : ℝ) * p ^ j * ((1 - p) ^ (n - (j + 1)) * (1 - p))) := by
        have hA : ((j + 1 : ℕ) : ℝ) * ((Nat.choose n (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - (j + 1))) =
            ((n - j : ℕ) : ℝ) * p * ((Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - (j + 1))) := by
          linear_combination p ^ j * p * (1 - p) ^ (n - (j + 1)) * hchR
        have hB : ((j + 1 : ℕ) : ℝ) * ((Nat.choose n j : ℝ) * p ^ j * ((1 - p) ^ (n - (j + 1)) * (1 - p))) =
            ((j + 1 : ℕ) : ℝ) * (1 - p) * ((Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - (j + 1))) := by ring
        rw [hA, hB]
        exact mul_le_mul_of_nonneg_right hineq (by positivity)
      exact le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr (Nat.succ_pos j))
    by_cases hgt : n < r
    · unfold bernBinomProb; rw [Nat.choose_eq_zero_of_lt hgt]; simp; positivity
    · by_cases hle : r ≤ r₀
      · have hup : ∀ d : ℕ, r + d ≤ r₀ → bernBinomProb p n r ≤ bernBinomProb p n (r + d) := by
          intro d; induction d with
          | zero => intro _; exact le_rfl
          | succ d ih => intro h; exact le_trans (ih (by omega)) (hstep_up (r + d) (by omega))
        have := hup (r₀ - r) (by omega); rwa [Nat.add_sub_of_le hle] at this
      · have hdn : ∀ d : ℕ, r₀ + d ≤ n → bernBinomProb p n (r₀ + d) ≤ bernBinomProb p n r₀ := by
          intro d; induction d with
          | zero => intro _; exact le_rfl
          | succ d ih => intro h; exact le_trans (hstep_dn (r₀ + d) (by omega) (by omega)) (ih (by omega))
        have := hdn (r - r₀) (by omega); rwa [Nat.add_sub_of_le (by omega : r₀ ≤ r)] at this
  set n₀ : ℕ := ⌈4 / (p * (1 - p))⌉₊ + 4
  set C : ℝ := max (Real.sqrt (n₀ : ℝ)) (2 * Real.exp 1 / Real.sqrt (p * (1 - p)))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun n hn r => ?_⟩
  refine le_trans (hmode n r) ?_
  by_cases hbig : n₀ ≤ n
  · set r₀ : ℕ := ⌊((n : ℝ) + 1) * p⌋₊
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnp1p : 4 ≤ (n : ℝ) * (p * (1 - p)) := by
      have h1 : 4 / (p * (1 - p)) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈4 / (p * (1 - p))⌉₊ ≤ n by omega))
      linarith [(div_le_iff₀ (mul_pos hp0 h1p)).mp h1]
    have hnp_ge4 : 4 ≤ (n : ℝ) * p := by nlinarith only [hnp1p, hp0, hp1]
    have hn1p_ge4 : 4 ≤ (n : ℝ) * (1 - p) := by nlinarith only [hnp1p, hp0, hp1]
    have hr₀_lo : (n : ℝ) * p / 2 ≤ (r₀ : ℝ) := by
      have h := Nat.sub_one_lt_floor (((n : ℝ) + 1) * p); linarith only [h, hnp_ge4, hp0]
    have hnr₀_lo : (n : ℝ) * (1 - p) / 2 ≤ ((n - r₀ : ℕ) : ℝ) := by
      have hfl : (r₀ : ℝ) ≤ ((n : ℝ) + 1) * p := Nat.floor_le (by positivity)
      have hr₀_le : r₀ ≤ n := by
        have : (r₀ : ℝ) ≤ (n : ℝ) := by nlinarith only [hfl, hn1p_ge4, hp1]
        exact_mod_cast this
      rw [Nat.cast_sub hr₀_le]; nlinarith only [hfl, hn1p_ge4, hp1]
    have hr1 : 1 ≤ r₀ := by
      have : (1 : ℝ) ≤ (r₀ : ℝ) := by linarith only [hr₀_lo, hnp_ge4]
      exact_mod_cast this
    have hrn : r₀ + 1 ≤ n := by
      have hfl : (r₀ : ℝ) ≤ ((n : ℝ) + 1) * p := Nat.floor_le (by positivity)
      have : (r₀ : ℝ) + 1 ≤ (n : ℝ) := by nlinarith only [hfl, hn1p_ge4, hp1]
      exact_mod_cast this
    rw [bernBinomProb_stirling_exact hp0 hp1 hr1 hrn]
    -- 1. KL divergence ≥ 0 (`-KL ≤ 0`):
    have hkl_nn : 0 ≤ (r₀ : ℝ) * Real.log ((r₀ : ℝ) / ((n : ℝ) * p)) +
        ((n - r₀ : ℕ) : ℝ) * Real.log (((n - r₀ : ℕ) : ℝ) / ((n : ℝ) * (1 - p))) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hn_pos hp0) (Nat.cast_pos.mpr hr1))
      have h2 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hn_pos h1p) (Nat.cast_pos.mpr (by omega : 0 < n - r₀)))
      rw [Real.log_div (mul_pos hn_pos hp0).ne' (Nat.cast_pos.mpr hr1).ne',
        ← neg_sub, ← Real.log_div (Nat.cast_pos.mpr hr1).ne' (mul_pos hn_pos hp0).ne'] at h1
      rw [Real.log_div (mul_pos hn_pos h1p).ne' (Nat.cast_pos.mpr (by omega : 0 < n - r₀)).ne',
        ← neg_sub, ← Real.log_div (Nat.cast_pos.mpr (by omega : 0 < n - r₀)).ne' (mul_pos hn_pos h1p).ne'] at h2
      have hm1 := mul_le_mul_of_nonneg_left (show 1 - (n : ℝ) * p / (r₀ : ℝ) ≤ Real.log ((r₀ : ℝ) / ((n : ℝ) * p)) by linarith only [h1]) (Nat.cast_nonneg (α := ℝ) r₀)
      have hm2 := mul_le_mul_of_nonneg_left (show 1 - (n : ℝ) * (1 - p) / ((n - r₀ : ℕ) : ℝ) ≤ Real.log (((n - r₀ : ℕ) : ℝ) / ((n : ℝ) * (1 - p))) by linarith only [h2]) (Nat.cast_nonneg (α := ℝ) (n - r₀))
      have hsum_eq : (r₀ : ℝ) * (1 - (n : ℝ) * p / (r₀ : ℝ)) +
          ((n - r₀ : ℕ) : ℝ) * (1 - (n : ℝ) * (1 - p) / ((n - r₀ : ℕ) : ℝ)) = 0 := by
        have hsum_n : (r₀ : ℝ) + ((n - r₀ : ℕ) : ℝ) = (n : ℝ) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le (by omega : r₀ ≤ n)]
        have hr_ne : (r₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hr1).ne'
        have hnr_ne : ((n - r₀ : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n - r₀)).ne'
        field_simp [hr_ne, hnr_ne]; linear_combination hsum_n
      linarith only [hm1, hm2, hsum_eq]
    have hexp_kl : Real.exp (-((r₀ : ℝ) * Real.log ((r₀ : ℝ) / ((n : ℝ) * p)) +
        ((n - r₀ : ℕ) : ℝ) * Real.log (((n - r₀ : ℕ) : ℝ) / ((n : ℝ) * (1 - p))))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith only [hkl_nn]
    -- 2. Stirling factor ≤ exp(1):
    have hst_le : Real.exp (stirlingSeq n - stirlingSeq r₀ - stirlingSeq (n - r₀)) ≤ Real.exp 1 := by
      apply Real.exp_le_exp.mpr
      have hSn := stirlingSeq_bounds hn
      have hSr := stirlingSeq_bounds hr1
      have hSnr := stirlingSeq_bounds (by omega : 1 ≤ n - r₀)
      have hC := stirlingConst_bounds
      have h1n : 1 / (4 * (n : ℝ)) ≤ 1 / 4 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [(by exact_mod_cast hn : (1 : ℝ) ≤ n)])
      linarith only [hSn.2, hSr.1, hSnr.1, hC.1, h1n]
    -- 3. Square-root factor ≤ 2 / √(n p (1 - p)):
    have hrt_le : Real.sqrt ((n : ℝ) / ((r₀ : ℝ) * ((n - r₀ : ℕ) : ℝ))) ≤
        2 / (Real.sqrt (p * (1 - p)) * Real.sqrt (n : ℝ)) := by
      have hprod_ge : ((n : ℝ) * p / 2) * ((n : ℝ) * (1 - p) / 2) ≤ (r₀ : ℝ) * ((n - r₀ : ℕ) : ℝ) :=
        mul_le_mul hr₀_lo hnr₀_lo (by positivity) (Nat.cast_nonneg _)
      have hfrac : (n : ℝ) / ((r₀ : ℝ) * ((n - r₀ : ℕ) : ℝ)) ≤ 4 / (p * (1 - p) * (n : ℝ)) := by
        rw [show 4 / (p * (1 - p) * (n : ℝ)) = (n : ℝ) / (((n : ℝ) * p / 2) * ((n : ℝ) * (1 - p) / 2)) by
          field_simp [hn_pos.ne', hp0.ne', h1p.ne']; ring]
        exact div_le_div_of_nonneg_left hn_pos.le (by positivity) hprod_ge
      calc Real.sqrt ((n : ℝ) / ((r₀ : ℝ) * ((n - r₀ : ℕ) : ℝ)))
          ≤ Real.sqrt (4 / (p * (1 - p) * (n : ℝ))) := Real.sqrt_le_sqrt hfrac
        _ = 2 / (Real.sqrt (p * (1 - p)) * Real.sqrt (n : ℝ)) := by
            rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              Real.sqrt_mul (by positivity)]
    have hcomb : Real.exp (stirlingSeq n - stirlingSeq r₀ - stirlingSeq (n - r₀)) *
        Real.sqrt ((n : ℝ) / ((r₀ : ℝ) * ((n - r₀ : ℕ) : ℝ))) *
        Real.exp (-((r₀ : ℝ) * Real.log ((r₀ : ℝ) / ((n : ℝ) * p)) +
          ((n - r₀ : ℕ) : ℝ) * Real.log (((n - r₀ : ℕ) : ℝ) / ((n : ℝ) * (1 - p))))) ≤
        (2 * Real.exp 1 / Real.sqrt (p * (1 - p))) / Real.sqrt (n : ℝ) := by
      have h1 := mul_le_mul hst_le hrt_le (Real.sqrt_nonneg _) (Real.exp_pos 1).le
      have h2 := mul_le_mul_of_nonneg_left hexp_kl (by positivity :
        0 ≤ Real.exp (stirlingSeq n - stirlingSeq r₀ - stirlingSeq (n - r₀)) *
          Real.sqrt ((n : ℝ) / ((r₀ : ℝ) * ((n - r₀ : ℕ) : ℝ))))
      rw [mul_one] at h2
      have hrew : Real.exp 1 * (2 / (Real.sqrt (p * (1 - p)) * Real.sqrt (n : ℝ))) =
          (2 * Real.exp 1 / Real.sqrt (p * (1 - p))) / Real.sqrt (n : ℝ) := by ring
      linarith only [h1, h2, hrew]
    exact le_trans hcomb (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  · have hle1 : bernBinomProb p n ⌊((n : ℝ) + 1) * p⌋₊ ≤ 1 := by
      rw [← bernProb_wordOddCount_eq_bernBinomProb]; exact bernProb_le_one hp0.le hp1.le n _
    have hrt_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (n₀ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (show n ≤ n₀ by omega))
    have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    calc bernBinomProb p n ⌊((n : ℝ) + 1) * p⌋₊
        ≤ 1 := hle1
      _ ≤ Real.sqrt (n₀ : ℝ) / Real.sqrt (n : ℝ) := (one_le_div hrt_pos).mpr hrt_le
      _ ≤ C / Real.sqrt (n : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) hrt_pos.le

/-- Elementary exponential-ratio bound `|exp a - exp b| ≤ max (exp a) (exp b) * |a - b|`. -/
private theorem abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ max (Real.exp a) (Real.exp b) * |a - b| := by
  have hle : ∀ x y : ℝ, x ≤ y → Real.exp y - Real.exp x ≤ Real.exp y * (y - x) := fun x y hxy => by
    have h1 := Real.add_one_le_exp (x - y)
    have h2 : Real.exp x = Real.exp y * Real.exp (x - y) := by rw [← Real.exp_add]; congr 1; ring
    rw [h2]; nlinarith [Real.exp_pos y]
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab), max_eq_right (Real.exp_le_exp.mpr hab)]
    exact hle a b hab
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba), max_eq_left (Real.exp_le_exp.mpr hba)]
    exact hle b a hba

/-- Elementary KL-divergence quadratic lower and cubic Taylor bounds around `k p`. -/
private theorem kl_taylor_bounds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 1 ≤ k) :
    let δ : ℝ := min p (1 - p) / 4
    ∀ x : ℝ, |(x : ℝ) - (k : ℝ) * p| ≤ δ * (k : ℝ) →
      (x - (k : ℝ) * p) ^ 2 / (4 * (k : ℝ) * p * (1 - p)) ≤
        x * Real.log (x / ((k : ℝ) * p)) + ((k : ℝ) - x) * Real.log (((k : ℝ) - x) / ((k : ℝ) * (1 - p))) ∧
      |x * Real.log (x / ((k : ℝ) * p)) + ((k : ℝ) - x) * Real.log (((k : ℝ) - x) / ((k : ℝ) * (1 - p))) -
        (x - (k : ℝ) * p) ^ 2 / (2 * (k : ℝ) * p * (1 - p))| ≤
        (4 / (p * (1 - p)) ^ 2) * |x - (k : ℝ) * p| ^ 3 / (k : ℝ) ^ 2 := by
  intro δ x hx
  have h1p : 0 < 1 - p := by linarith only [hp1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδp : δ ≤ p / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδ1p : δ ≤ (1 - p) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  set t : ℝ := x - (k : ℝ) * p
  set u : ℝ := t / ((k : ℝ) * p)
  set v : ℝ := -t / ((k : ℝ) * (1 - p))
  have hu_abs : |u| ≤ 1 / 4 := by
    dsimp only [u, t]; rw [abs_div, abs_of_pos (mul_pos hk_pos hp0), div_le_iff₀ (mul_pos hk_pos hp0)]
    have h1 := mul_le_mul_of_nonneg_right hδp hk_pos.le; linarith only [hx, h1]
  have hv_abs : |v| ≤ 1 / 4 := by
    dsimp only [v, t]; rw [abs_div, abs_neg, abs_of_pos (mul_pos hk_pos h1p), div_le_iff₀ (mul_pos hk_pos h1p)]
    have h1 := mul_le_mul_of_nonneg_right hδ1p hk_pos.le; linarith only [hx, h1]
  -- Elementary bound for ALL `|w| ≤ 1 / 4`: `|(1 + w) log(1 + w) - w - w^2 / 2| ≤ |w|^3 / 2`!
  have h1w : ∀ w : ℝ, |w| ≤ 1 / 4 →
      |(1 + w) * Real.log (1 + w) - w - w ^ 2 / 2| ≤ |w| ^ 3 / 2 := by
    intro w hw
    -- Note `f(s) = (1+s) log(1+s) - s - s^2 / 2` has `f(0) = 0`, `f'(s) = log(1+s) - s`, `f''(s) = -s/(1+s)`.
    -- For `|s| ≤ 1/4`, `1 + s ≥ 3/4`, so `|f''(s)| ≤ (4/3)|s|`, giving `|f'(s)| ≤ (2/3) s^2`, `|f(w)| ≤ (2/9) |w|^3 ≤ |w|^3 / 2`!
    have hlog_err : ∀ s : ℝ, |s| ≤ 1 / 4 → |Real.log (1 + s) - s| ≤ s ^ 2 := by
      intro s hs
      have h1s : 3 / 4 ≤ 1 + s := by linarith only [(abs_le.mp hs).1]
      have h1s_pos : 0 < 1 + s := by linarith only [h1s]
      have hupper : Real.log (1 + s) - s ≤ 0 := by linarith [Real.log_le_sub_one_of_pos h1s_pos]
      have hlower : -s ^ 2 ≤ Real.log (1 + s) - s := by
        -- From `log(1/(1+s)) ≤ 1/(1+s) - 1 = -s/(1+s)`, we get `log(1+s) ≥ s/(1+s) = s - s^2/(1+s) ≥ s - (4/3) s^2`...
        -- Tighter: `log(1+s) - s + s^2` has deriv `1/(1+s) - 1 + 2s = s(1 + 2s)/(1+s)`:
        -- ≥ 0 for `s ≥ 0` and ≤ 0 for `s ∈ [-1/4, 0]`! So `0` is the global MINIMUM on `[-1/4, 1/4]`!
        let g : ℝ → ℝ := fun y => Real.log (1 + y) - y + y ^ 2
        have hg_d : ∀ y ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
            HasDerivAt g (y * (1 + 2 * y) / (1 + y)) y := by
          intro y hy
          have h1y : 0 < 1 + y := by linarith only [hy.1]
          have da := ((hasDerivAt_id' y).const_add 1).log h1y.ne'
          have db := (hasDerivAt_id' y)
          have dc := hasDerivAt_pow 2 y
          have dcomb := (da.sub db).add dc
          convert dcomb using 1; field_simp [h1y.ne']; ring
        rcases le_total 0 s with hs0 | hs0
        · have hmono : MonotoneOn g (Set.Icc 0 s) := by
            apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
            · exact fun y hy => (hg_d y ⟨by linarith [hy.1], by linarith [hy.2, (abs_le.mp hs).2]⟩).continuousAt.continuousWithinAt
            · exact fun y hy => (hg_d y ⟨by linarith [(interior_subset hy).1], by linarith [(interior_subset hy).2, (abs_le.mp hs).2]⟩).differentiableAt.differentiableWithinAt
            · intro y hy
              have hy' := interior_subset hy
              rw [(hg_d y ⟨by linarith [hy'.1], by linarith [hy'.2, (abs_le.mp hs).2]⟩).deriv]
              have : 0 < 1 + y := by linarith [hy'.1]
              have : 0 ≤ y * (1 + 2 * y) := by nlinarith [hy'.1]
              positivity
          have h0 := hmono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
          dsimp only [g] at h0; norm_num at h0; linarith only [h0]
        · have hanti : AntitoneOn g (Set.Icc s 0) := by
            apply antitoneOn_of_deriv_nonpos (convex_Icc s 0)
            · exact fun y hy => (hg_d y ⟨by linarith [hy.1, (abs_le.mp hs).1], by linarith [hy.2]⟩).continuousAt.continuousWithinAt
            · exact fun y hy => (hg_d y ⟨by linarith [(interior_subset hy).1, (abs_le.mp hs).1], by linarith [(interior_subset hy).2]⟩).differentiableAt.differentiableWithinAt
            · intro y hy
              have hy' := interior_subset hy
              rw [(hg_d y ⟨by linarith [hy'.1, (abs_le.mp hs).1], by linarith [hy'.2]⟩).deriv]
              have h1y : 0 < 1 + y := by linarith [hy'.1, (abs_le.mp hs).1]
              have hnum : y * (1 + 2 * y) ≤ 0 := by nlinarith [hy'.1, hy'.2, (abs_le.mp hs).1]
              exact div_nonpos_of_nonpos_of_nonneg hnum h1y.le
          have h0 := hanti ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
          dsimp only [g] at h0; norm_num at h0; linarith only [h0]
      rw [abs_le]; exact ⟨hlower, le_trans hupper (sq_nonneg s)⟩
    let F : ℝ → ℝ := fun y => (1 + y) * Real.log (1 + y) - y - y ^ 2 / 2
    have hF_d : ∀ y ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4), HasDerivAt F (Real.log (1 + y) - y) y := by
      intro y hy
      have h1y : 0 < 1 + y := by linarith only [hy.1]
      have d1 : HasDerivAt (fun z : ℝ => 1 + z) 1 y := by simpa using (hasDerivAt_id' y).const_add 1
      have d2 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + y)) y := by
        simpa using ((hasDerivAt_id' y).const_add 1).log h1y.ne'
      have d3 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
        have := (hasDerivAt_pow 2 y).div_const 2; convert this using 1; ring
      have dcomb := ((d1.mul d2).sub (hasDerivAt_id' y)).sub d3
      convert dcomb using 1; field_simp [h1y.ne']; ring
    rcases le_total 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0]
      have hhi : F w ≤ w ^ 3 / 2 := by
        have hanti : AntitoneOn (fun y => F y - y ^ 3 / 2) (Set.Icc 0 w) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc 0 w)
          · exact fun y hy => ((hF_d y ⟨by linarith [hy.1], by linarith [hy.2, (abs_le.mp hw).2]⟩).fun_sub
              ((hasDerivAt_pow 3 y).div_const 2)).continuousAt.continuousWithinAt
          · exact fun y hy => ((hF_d y ⟨by linarith [(interior_subset hy).1], by linarith [(interior_subset hy).2, (abs_le.mp hw).2]⟩).fun_sub
              ((hasDerivAt_pow 3 y).div_const 2)).differentiableAt.differentiableWithinAt
          · intro y hy
            have hy' := interior_subset hy
            have hd := (hF_d y ⟨by linarith [hy'.1], by linarith [hy'.2, (abs_le.mp hw).2]⟩).fun_sub
              ((hasDerivAt_pow 3 y).div_const 2)
            rw [hd.deriv]
            have hle := (abs_le.mp (hlog_err y (abs_le.mpr ⟨by linarith [hy'.1], by linarith [hy'.2, (abs_le.mp hw).2]⟩))).2
            have : 3 * y ^ 2 / 2 ≥ y ^ 2 := by nlinarith [sq_nonneg y]
            linarith only [hle, this]
        have h0 := hanti ⟨le_rfl, hw0⟩ ⟨hw0, le_rfl⟩ hw0
        have hF0 : F 0 = 0 := by dsimp only [F]; norm_num
        dsimp only at h0; rw [hF0] at h0; norm_num at h0; linarith only [h0]
      have hlo : -(w ^ 3 / 2) ≤ F w := by
        have hmono : MonotoneOn (fun y => F y + y ^ 3 / 2) (Set.Icc 0 w) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 w)
          · exact fun y hy => ((hF_d y ⟨by linarith [hy.1], by linarith [hy.2, (abs_le.mp hw).2]⟩).fun_add
              ((hasDerivAt_pow 3 y).div_const 2)).continuousAt.continuousWithinAt
          · exact fun y hy => ((hF_d y ⟨by linarith [(interior_subset hy).1], by linarith [(interior_subset hy).2, (abs_le.mp hw).2]⟩).fun_add
              ((hasDerivAt_pow 3 y).div_const 2)).differentiableAt.differentiableWithinAt
          · intro y hy
            have hy' := interior_subset hy
            have hd := (hF_d y ⟨by linarith [hy'.1], by linarith [hy'.2, (abs_le.mp hw).2]⟩).fun_add
              ((hasDerivAt_pow 3 y).div_const 2)
            rw [hd.deriv]
            have hge := (abs_le.mp (hlog_err y (abs_le.mpr ⟨by linarith [hy'.1], by linarith [hy'.2, (abs_le.mp hw).2]⟩))).1
            have : 3 * y ^ 2 / 2 ≥ y ^ 2 := by nlinarith [sq_nonneg y]
            linarith only [hge, this]
        have h0 := hmono ⟨le_rfl, hw0⟩ ⟨hw0, le_rfl⟩ hw0
        have hF0 : F 0 = 0 := by dsimp only [F]; norm_num
        dsimp only at h0; rw [hF0] at h0; norm_num at h0; linarith only [h0]
      exact abs_le.mpr ⟨hlo, hhi⟩
    · rw [abs_of_nonpos hw0]
      have hhi : F w ≤ (-w) ^ 3 / 2 := by
        have hmono : MonotoneOn (fun y => F y + y ^ 3 / 2) (Set.Icc w 0) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc w 0)
          · exact fun y hy => ((hF_d y ⟨by linarith [hy.1, (abs_le.mp hw).1], by linarith [hy.2]⟩).fun_add
              ((hasDerivAt_pow 3 y).div_const 2)).continuousAt.continuousWithinAt
          · exact fun y hy => ((hF_d y ⟨by linarith [(interior_subset hy).1, (abs_le.mp hw).1], by linarith [(interior_subset hy).2]⟩).fun_add
              ((hasDerivAt_pow 3 y).div_const 2)).differentiableAt.differentiableWithinAt
          · intro y hy
            have hy' := interior_subset hy
            have hd := (hF_d y ⟨by linarith [hy'.1, (abs_le.mp hw).1], by linarith [hy'.2]⟩).fun_add
              ((hasDerivAt_pow 3 y).div_const 2)
            rw [hd.deriv]
            have hge := (abs_le.mp (hlog_err y (abs_le.mpr ⟨by linarith [hy'.1, (abs_le.mp hw).1], by linarith [hy'.2]⟩))).1
            have : 3 * y ^ 2 / 2 ≥ y ^ 2 := by nlinarith [sq_nonneg y]
            linarith only [hge, this]
        have h0 := hmono ⟨le_rfl, hw0⟩ ⟨hw0, le_rfl⟩ hw0
        have hF0 : F 0 = 0 := by dsimp only [F]; norm_num
        dsimp only at h0; rw [hF0] at h0; norm_num at h0
        have heq : (-w) ^ 3 = -(w ^ 3) := by ring
        linarith only [h0, heq]
      have hlo : -((-w) ^ 3 / 2) ≤ F w := by
        have hanti : AntitoneOn (fun y => F y - y ^ 3 / 2) (Set.Icc w 0) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc w 0)
          · exact fun y hy => ((hF_d y ⟨by linarith [hy.1, (abs_le.mp hw).1], by linarith [hy.2]⟩).fun_sub
              ((hasDerivAt_pow 3 y).div_const 2)).continuousAt.continuousWithinAt
          · exact fun y hy => ((hF_d y ⟨by linarith [(interior_subset hy).1, (abs_le.mp hw).1], by linarith [(interior_subset hy).2]⟩).fun_sub
              ((hasDerivAt_pow 3 y).div_const 2)).differentiableAt.differentiableWithinAt
          · intro y hy
            have hy' := interior_subset hy
            have hd := (hF_d y ⟨by linarith [hy'.1, (abs_le.mp hw).1], by linarith [hy'.2]⟩).fun_sub
              ((hasDerivAt_pow 3 y).div_const 2)
            rw [hd.deriv]
            have hle := (abs_le.mp (hlog_err y (abs_le.mpr ⟨by linarith [hy'.1, (abs_le.mp hw).1], by linarith [hy'.2]⟩))).2
            have : 3 * y ^ 2 / 2 ≥ y ^ 2 := by nlinarith [sq_nonneg y]
            linarith only [hle, this]
        have h0 := hanti ⟨le_rfl, hw0⟩ ⟨hw0, le_rfl⟩ hw0
        have hF0 : F 0 = 0 := by dsimp only [F]; norm_num
        dsimp only at h0; rw [hF0] at h0; norm_num at h0
        have heq : (-w) ^ 3 = -(w ^ 3) := by ring
        linarith only [h0, heq]
      exact abs_le.mpr ⟨hlo, hhi⟩
  -- Rewrite KL divergence in terms of `u` and `v`:
  have h1u : 1 + u = x / ((k : ℝ) * p) := by
    dsimp only [u, t]; field_simp [hk_pos.ne', hp0.ne']; ring
  have h1v : 1 + v = ((k : ℝ) - x) / ((k : ℝ) * (1 - p)) := by
    dsimp only [v, t]; field_simp [hk_pos.ne', h1p.ne']; ring
  have hkl_id : x * Real.log (x / ((k : ℝ) * p)) + ((k : ℝ) - x) * Real.log (((k : ℝ) - x) / ((k : ℝ) * (1 - p))) -
      t ^ 2 / (2 * (k : ℝ) * p * (1 - p)) =
      (k : ℝ) * p * ((1 + u) * Real.log (1 + u) - u - u ^ 2 / 2) +
      (k : ℝ) * (1 - p) * ((1 + v) * Real.log (1 + v) - v - v ^ 2 / 2) := by
    rw [h1u, h1v]
    have hx_eq : (k : ℝ) * p * (x / ((k : ℝ) * p)) = x := mul_div_cancel₀ x (mul_pos hk_pos hp0).ne'
    have hkx_eq : (k : ℝ) * (1 - p) * (((k : ℝ) - x) / ((k : ℝ) * (1 - p))) = (k : ℝ) - x :=
      mul_div_cancel₀ _ (mul_pos hk_pos h1p).ne'
    have hlin : (k : ℝ) * p * u + (k : ℝ) * (1 - p) * v = 0 := by
      dsimp only [u, v]; field_simp [hk_pos.ne', hp0.ne', h1p.ne']; ring
    have hquad : (k : ℝ) * p * (u ^ 2 / 2) + (k : ℝ) * (1 - p) * (v ^ 2 / 2) =
        t ^ 2 / (2 * (k : ℝ) * p * (1 - p)) := by
      dsimp only [u, v]; field_simp [hk_pos.ne', hp0.ne', h1p.ne']; ring
    linear_combination -Real.log (x / ((k : ℝ) * p)) * hx_eq -
      Real.log (((k : ℝ) - x) / ((k : ℝ) * (1 - p))) * hkx_eq + hlin + hquad
  have herr_u := h1w u hu_abs
  have herr_v := h1w v hv_abs
  have htri : |x * Real.log (x / ((k : ℝ) * p)) + ((k : ℝ) - x) * Real.log (((k : ℝ) - x) / ((k : ℝ) * (1 - p))) -
      t ^ 2 / (2 * (k : ℝ) * p * (1 - p))| ≤
      (k : ℝ) * p * (|u| ^ 3 / 2) + (k : ℝ) * (1 - p) * (|v| ^ 3 / 2) := by
    rw [hkl_id]
    calc |(k : ℝ) * p * ((1 + u) * Real.log (1 + u) - u - u ^ 2 / 2) +
            (k : ℝ) * (1 - p) * ((1 + v) * Real.log (1 + v) - v - v ^ 2 / 2)|
        ≤ |((k : ℝ) * p) * ((1 + u) * Real.log (1 + u) - u - u ^ 2 / 2)| +
          |((k : ℝ) * (1 - p)) * ((1 + v) * Real.log (1 + v) - v - v ^ 2 / 2)| := abs_add_le _ _
      _ = (k : ℝ) * p * |(1 + u) * Real.log (1 + u) - u - u ^ 2 / 2| +
          (k : ℝ) * (1 - p) * |(1 + v) * Real.log (1 + v) - v - v ^ 2 / 2| := by
          rw [abs_mul ((k : ℝ) * p), abs_mul ((k : ℝ) * (1 - p)),
            abs_of_pos (mul_pos hk_pos hp0), abs_of_pos (mul_pos hk_pos h1p)]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left herr_u (by positivity))
          (mul_le_mul_of_nonneg_left herr_v (by positivity))
  have hquad_lo : t ^ 2 / (4 * (k : ℝ) * p * (1 - p)) ≤
      x * Real.log (x / ((k : ℝ) * p)) + ((k : ℝ) - x) * Real.log (((k : ℝ) - x) / ((k : ℝ) * (1 - p))) := by
    have h1 : (k : ℝ) * p * (|u| ^ 3 / 2) ≤ (k : ℝ) * p * (u ^ 2 / 8) := by
      have h3 : |u| ^ 3 ≤ |u| ^ 2 * (1 / 4) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left hu_abs (sq_nonneg _)
      rw [sq_abs] at h3
      exact mul_le_mul_of_nonneg_left (by linarith only [h3]) (by positivity)
    have h2 : (k : ℝ) * (1 - p) * (|v| ^ 3 / 2) ≤ (k : ℝ) * (1 - p) * (v ^ 2 / 8) := by
      have h3 : |v| ^ 3 ≤ |v| ^ 2 * (1 / 4) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left hv_abs (sq_nonneg _)
      rw [sq_abs] at h3
      exact mul_le_mul_of_nonneg_left (by linarith only [h3]) (by positivity)
    have hsum8 : (k : ℝ) * p * (u ^ 2 / 8) + (k : ℝ) * (1 - p) * (v ^ 2 / 8) =
        t ^ 2 / (8 * (k : ℝ) * p * (1 - p)) := by
      dsimp only [u, v]; field_simp [hk_pos.ne', hp0.ne', h1p.ne']; ring
    have hrem := (abs_le.mp htri).1
    have hq_diff : t ^ 2 / (2 * (k : ℝ) * p * (1 - p)) - t ^ 2 / (8 * (k : ℝ) * p * (1 - p)) ≥
        t ^ 2 / (4 * (k : ℝ) * p * (1 - p)) := by
      have heq : t ^ 2 / (2 * (k : ℝ) * p * (1 - p)) - t ^ 2 / (8 * (k : ℝ) * p * (1 - p)) -
          t ^ 2 / (4 * (k : ℝ) * p * (1 - p)) = t ^ 2 / (8 * (k : ℝ) * p * (1 - p)) := by
        field_simp [hk_pos.ne', hp0.ne', h1p.ne']; ring
      have hnn : 0 ≤ t ^ 2 / (8 * (k : ℝ) * p * (1 - p)) := by positivity
      linarith only [heq, hnn]
    linarith only [hrem, h1, h2, hsum8, hq_diff]
  have hcubic : (k : ℝ) * p * (|u| ^ 3 / 2) + (k : ℝ) * (1 - p) * (|v| ^ 3 / 2) ≤
      (4 / (p * (1 - p)) ^ 2) * |t| ^ 3 / (k : ℝ) ^ 2 := by
    have hu3 : (k : ℝ) * p * (|u| ^ 3 / 2) = |t| ^ 3 / (2 * (k : ℝ) ^ 2 * p ^ 2) := by
      dsimp only [u]; rw [abs_div, abs_of_pos (mul_pos hk_pos hp0), div_pow]
      field_simp [hk_pos.ne', hp0.ne']
    have hv3 : (k : ℝ) * (1 - p) * (|v| ^ 3 / 2) = |t| ^ 3 / (2 * (k : ℝ) ^ 2 * (1 - p) ^ 2) := by
      dsimp only [v]; rw [abs_div, abs_neg, abs_of_pos (mul_pos hk_pos h1p), div_pow]
      field_simp [hk_pos.ne', h1p.ne']
    rw [hu3, hv3]
    have hsum : |t| ^ 3 / (2 * (k : ℝ) ^ 2 * p ^ 2) + |t| ^ 3 / (2 * (k : ℝ) ^ 2 * (1 - p) ^ 2) =
        ((p ^ 2 + (1 - p) ^ 2) / (2 * (p * (1 - p)) ^ 2)) * |t| ^ 3 / (k : ℝ) ^ 2 := by
      field_simp [hk_pos.ne', hp0.ne', h1p.ne']; ring
    rw [hsum]
    have hnum : p ^ 2 + (1 - p) ^ 2 ≤ 8 := by nlinarith only [hp0, hp1]
    have hcoef : (p ^ 2 + (1 - p) ^ 2) / (2 * (p * (1 - p)) ^ 2) ≤ 4 / (p * (1 - p)) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hnum, sq_pos_of_pos (mul_pos hp0 h1p)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)
  exact ⟨hquad_lo, le_trans htri hcubic⟩

/-- Elementary sum bound `∑_{m=1}^M 1 / (1 + m^2 / k) ≤ 3 √k + 1` (telescoping, zero integrals). -/
private theorem sum_inv_one_add_sq_div_le (k M : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc 1 M, 1 / (1 + (m : ℝ) ^ 2 / (k : ℝ)) ≤ 3 * Real.sqrt (k : ℝ) + 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set R : ℕ := ⌈Real.sqrt (k : ℝ)⌉₊
  have hR1 : 1 ≤ R := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle := Nat.le_ceil (Real.sqrt (k : ℝ))
    rw [show ⌈Real.sqrt (k : ℝ)⌉₊ = 0 from h0, Nat.cast_zero] at hle
    have hpos := Real.sqrt_pos.mpr hk_pos
    linarith only [hle, hpos])
  have hR_ge : Real.sqrt (k : ℝ) ≤ (R : ℝ) := Nat.le_ceil _
  have hR_lt : (R : ℝ) < Real.sqrt (k : ℝ) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  let A := (Finset.Icc 1 M).filter (fun m => m ≤ R)
  let B := (Finset.Icc 1 M).filter (fun m => R < m)
  have hpart : Finset.Icc 1 M = A ∪ B := by
    ext m; simp only [A, B, Finset.mem_union, Finset.mem_filter]; constructor
    · intro h
      by_cases hle : m ≤ R
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun m h1 h2 => by
    simp only [A, B, Finset.mem_filter] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hA : ∑ m ∈ A, 1 / (1 + (m : ℝ) ^ 2 / (k : ℝ)) ≤ Real.sqrt (k : ℝ) + 1 := by
    have hle1 : ∑ m ∈ A, 1 / (1 + (m : ℝ) ^ 2 / (k : ℝ)) ≤ (A.card : ℝ) := by
      calc ∑ m ∈ A, 1 / (1 + (m : ℝ) ^ 2 / (k : ℝ))
          ≤ ∑ _m ∈ A, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
            have hnn : 0 ≤ (m : ℝ) ^ 2 / (k : ℝ) := by positivity
            exact (div_le_one (by positivity)).mpr (by linarith only [hnn])
        _ = (A.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : A.card ≤ R := by
      have hsub : A ⊆ Finset.Icc 1 R := fun m hm =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, (Finset.mem_filter.mp hm).2⟩
      exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
    linarith only [hle1, (by exact_mod_cast hcard : (A.card : ℝ) ≤ (R : ℝ)), hR_lt]
  have hB : ∑ m ∈ B, 1 / (1 + (m : ℝ) ^ 2 / (k : ℝ)) ≤ 2 * Real.sqrt (k : ℝ) := by
    by_cases hM : M ≤ R
    · have hB0 : B = ∅ := by
        ext m; simp only [B, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hB0, Finset.sum_empty]; positivity
    · have hB_eq : B = Finset.Icc (R + 1) M := by
        ext m; simp only [B, Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hB_eq]
      have hterm : ∀ m ∈ Finset.Icc (R + 1) M,
          1 / (1 + (m : ℝ) ^ 2 / (k : ℝ)) ≤ (k : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
        intro m hm
        have hm2 : 2 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have htele : 1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ) = 1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
          have hsub1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          have hm1_ne : (m : ℝ) - 1 ≠ 0 := ne_of_gt (by linarith only [hm1_pos, hsub1])
          rw [hsub1]; field_simp [hm_pos.ne', hm1_ne]; ring
        rw [htele]
        have h1 : 1 / (1 + (m : ℝ) ^ 2 / (k : ℝ)) ≤ (k : ℝ) / (m : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hcancel : (k : ℝ) * ((m : ℝ) ^ 2 / (k : ℝ)) = (m : ℝ) ^ 2 := mul_div_cancel₀ _ hk_pos.ne'
          nlinarith only [hk_pos, sq_nonneg (m : ℝ), hcancel]
        have h2 : (k : ℝ) / (m : ℝ) ^ 2 ≤ (k : ℝ) * (1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ))) := by
          rw [mul_one_div]
          apply div_le_div_of_nonneg_left hk_pos.le (mul_pos hm1_pos hm_pos)
          have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show m - 1 ≤ m by omega)
          nlinarith only [hle, hm_pos]
        exact le_trans h1 h2
      have htele_sum : ∑ m ∈ Finset.Icc (R + 1) M, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤ 1 / (R : ℝ) := by
        have hsub : ∀ d : ℕ, ∑ m ∈ Finset.Icc (R + 1) (R + d), (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
            1 / (R : ℝ) - 1 / ((R + d : ℕ) : ℝ) := by
          intro d; induction d with
          | zero =>
            have : Finset.Icc (R + 1) (R + 0) = ∅ := by ext m; simp
            rw [this, Finset.sum_empty, add_zero, sub_self]
          | succ d ih =>
            have hstep : Finset.Icc (R + 1) (R + (d + 1)) = insert (R + d + 1) (Finset.Icc (R + 1) (R + d)) := by
              ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hstep, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
            push_cast; ring
        have heq := hsub (M - R)
        rw [Nat.add_sub_of_le (by omega : R ≤ M)] at heq
        rw [heq]
        have : 0 ≤ 1 / (M : ℝ) := by positivity
        linarith only [this]
      calc ∑ m ∈ Finset.Icc (R + 1) M, 1 / (1 + (m : ℝ) ^ 2 / (k : ℝ))
          ≤ ∑ m ∈ Finset.Icc (R + 1) M, (k : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = (k : ℝ) * ∑ m ∈ Finset.Icc (R + 1) M, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (k : ℝ) * (1 / (R : ℝ)) := mul_le_mul_of_nonneg_left htele_sum hk_pos.le
        _ ≤ (k : ℝ) * (1 / Real.sqrt (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk_pos) hR_ge) hk_pos.le
        _ = Real.sqrt (k : ℝ) := by
            rw [mul_one_div, div_eq_iff (Real.sqrt_pos.mpr hk_pos).ne', Real.mul_self_sqrt hk_pos.le]
        _ ≤ 2 * Real.sqrt (k : ℝ) := by linarith only [Real.sqrt_nonneg (k : ℝ)]
  linarith only [hA, hB]

private theorem bernBinomProb_gauss_env {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {k r m : ℕ} (hk : 1 ≤ k) (hr1 : 1 ≤ r) (hrk : r + 1 ≤ k) (hm1 : 1 ≤ m)
    (hr_cl : |(r : ℝ) - (k : ℝ) * p| ≤ (min p (1 - p) / 4) * (k : ℝ))
    (hge_m1 : (m : ℝ) - 1 ≤ |(r : ℝ) - (k : ℝ) * p|) :
    bernBinomProb p k r ≤
      ((2 * Real.exp 2 / Real.sqrt (p * (1 - p))) / Real.sqrt (k : ℝ)) *
        Real.exp (-((m : ℝ) ^ 2 / (4 * (k : ℝ)))) := by
  have h1p : 0 < 1 - p := by linarith only [hp1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hδp : min p (1 - p) / 4 ≤ p / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδ1p : min p (1 - p) / 4 ≤ (1 - p) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  rw [bernBinomProb_stirling_exact hp0 hp1 hr1 hrk]
  have hSt_le : Real.exp (stirlingSeq k - stirlingSeq r - stirlingSeq (k - r)) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    have hSk := stirlingSeq_bounds hk; have hSr := stirlingSeq_bounds hr1
    have hSkr := stirlingSeq_bounds (by omega : 1 ≤ k - r); have hC := stirlingConst_bounds
    have h1k : 1 / (4 * (k : ℝ)) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
    linarith only [hSk.2, hSr.1, hSkr.1, hC.1, h1k]
  have hr_lo : (k : ℝ) * p / 2 ≤ (r : ℝ) := by
    have h1 := (abs_le.mp hr_cl).1; nlinarith only [h1, hδp, hk_pos]
  have hkr_lo : (k : ℝ) * (1 - p) / 2 ≤ ((k - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : r ≤ k)]
    have h1 := (abs_le.mp hr_cl).2; nlinarith only [h1, hδ1p, hk_pos, h1p]
  have hrt_le : Real.sqrt ((k : ℝ) / ((r : ℝ) * ((k - r : ℕ) : ℝ))) ≤
      2 / (Real.sqrt (p * (1 - p)) * Real.sqrt (k : ℝ)) := by
    have hprod_ge : ((k : ℝ) * p / 2) * ((k : ℝ) * (1 - p) / 2) ≤ (r : ℝ) * ((k - r : ℕ) : ℝ) :=
      mul_le_mul hr_lo hkr_lo (by positivity) (Nat.cast_nonneg _)
    have hfrac : (k : ℝ) / ((r : ℝ) * ((k - r : ℕ) : ℝ)) ≤ 4 / (p * (1 - p) * (k : ℝ)) := by
      rw [show 4 / (p * (1 - p) * (k : ℝ)) = (k : ℝ) / (((k : ℝ) * p / 2) * ((k : ℝ) * (1 - p) / 2)) by
        field_simp [hk_pos.ne', hp0.ne', h1p.ne']; ring]
      exact div_le_div_of_nonneg_left hk_pos.le (by positivity) hprod_ge
    calc Real.sqrt ((k : ℝ) / ((r : ℝ) * ((k - r : ℕ) : ℝ)))
        ≤ Real.sqrt (4 / (p * (1 - p) * (k : ℝ))) := Real.sqrt_le_sqrt hfrac
      _ = 2 / (Real.sqrt (p * (1 - p)) * Real.sqrt (k : ℝ)) := by
          rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], Real.sqrt_mul (by positivity)]
  have hkl := (kl_taylor_bounds hp0 hp1 hk (r : ℝ) hr_cl).1
  rw [← Nat.cast_sub (by omega : r ≤ k)] at hkl
  have h4p1p : 4 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  have hsq_ge : (m : ℝ) ^ 2 / 4 - 1 ≤ ((r : ℝ) - (k : ℝ) * p) ^ 2 := by
    have h1 : ((m : ℝ) - 1) ^ 2 ≤ ((r : ℝ) - (k : ℝ) * p) ^ 2 := by
      have hnn : 0 ≤ (m : ℝ) - 1 := by linarith only [(by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]
      have := pow_le_pow_left₀ hnn hge_m1 2; rwa [sq_abs] at this
    nlinarith [sq_nonneg ((m : ℝ) / 2 - 2), h1]
  have hkl_m : (m : ℝ) ^ 2 / (4 * (k : ℝ)) - 1 ≤
      (r : ℝ) * Real.log ((r : ℝ) / ((k : ℝ) * p)) +
      ((k - r : ℕ) : ℝ) * Real.log (((k - r : ℕ) : ℝ) / ((k : ℝ) * (1 - p))) := by
    have hdiv1 : ((r : ℝ) - (k : ℝ) * p) ^ 2 / (k : ℝ) ≤
        ((r : ℝ) - (k : ℝ) * p) ^ 2 / (4 * (k : ℝ) * p * (1 - p)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith only [h4p1p, hk_pos])
    have hdiv2 : ((m : ℝ) ^ 2 / 4 - 1) / (k : ℝ) ≤ ((r : ℝ) - (k : ℝ) * p) ^ 2 / (k : ℝ) :=
      div_le_div_of_nonneg_right hsq_ge hk_pos.le
    have h1k : 1 / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hk)
    have hsub_eq : ((m : ℝ) ^ 2 / 4 - 1) / (k : ℝ) = (m : ℝ) ^ 2 / (4 * (k : ℝ)) - 1 / (k : ℝ) := by
      field_simp [hk_pos.ne']
    linarith only [hkl, hdiv1, hdiv2, h1k, hsub_eq]
  have hexp_kl : Real.exp (-((r : ℝ) * Real.log ((r : ℝ) / ((k : ℝ) * p)) +
      ((k - r : ℕ) : ℝ) * Real.log (((k - r : ℕ) : ℝ) / ((k : ℝ) * (1 - p))))) ≤
      Real.exp 1 * Real.exp (-((m : ℝ) ^ 2 / (4 * (k : ℝ)))) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith only [hkl_m])
  have h12 := mul_le_mul hSt_le hrt_le (Real.sqrt_nonneg _) (Real.exp_pos 1).le
  have h123 := mul_le_mul h12 hexp_kl (Real.exp_pos _).le (by positivity)
  have hrew : Real.exp 1 * (2 / (Real.sqrt (p * (1 - p)) * Real.sqrt (k : ℝ))) *
      (Real.exp 1 * Real.exp (-((m : ℝ) ^ 2 / (4 * (k : ℝ))))) =
      ((2 * Real.exp 2 / Real.sqrt (p * (1 - p))) / Real.sqrt (k : ℝ)) *
        Real.exp (-((m : ℝ) ^ 2 / (4 * (k : ℝ)))) := by
    rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]; ring
  linarith only [h123, hrew]

private theorem bernBinomProb_log_pair_diff_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {k m₀ m : ℕ} (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hm_le : m + 1 ≤ m₀) (hm_hi : m₀ + m + 1 ≤ k)
    (hmfl : (m₀ : ℝ) ≤ (k : ℝ) * p) (hmlt : (k : ℝ) * p - 1 < (m₀ : ℝ))
    (hr₁_close : |((m₀ + m : ℕ) : ℝ) - (k : ℝ) * p| ≤ (min p (1 - p) / 4) * (k : ℝ))
    (hr₂_close : |((m₀ - m : ℕ) : ℝ) - (k : ℝ) * p| ≤ (min p (1 - p) / 4) * (k : ℝ)) :
    |Real.log (bernBinomProb p k (m₀ + m)) - Real.log (bernBinomProb p k (m₀ - m))| ≤
      (64 / (p * (1 - p)) ^ 2 + 6 / (p * (1 - p))) * ((m : ℝ) ^ 3 / (k : ℝ) ^ 2 + (m : ℝ) / (k : ℝ)) := by
  have h1p : 0 < 1 - p := by linarith only [hp1]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hδp : min p (1 - p) / 4 ≤ p / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδ1p : min p (1 - p) / 4 ≤ (1 - p) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  set r₁ : ℕ := m₀ + m
  set r₂ : ℕ := m₀ - m
  have hr₁1 : 1 ≤ r₁ := by omega
  have hr₁k : r₁ + 1 ≤ k := by omega
  have hr₂1 : 1 ≤ r₂ := by omega
  have hr₂k : r₂ + 1 ≤ k := by omega
  have hlog_eq : ∀ r : ℕ, 1 ≤ r → r + 1 ≤ k →
      Real.log (bernBinomProb p k r) =
        (stirlingSeq k - stirlingSeq r - stirlingSeq (k - r)) +
        (1 / 2) * Real.log ((k : ℝ) / ((r : ℝ) * ((k - r : ℕ) : ℝ))) -
        ((r : ℝ) * Real.log ((r : ℝ) / ((k : ℝ) * p)) +
          ((k - r : ℕ) : ℝ) * Real.log (((k - r : ℕ) : ℝ) / ((k : ℝ) * (1 - p)))) := by
    intro r hr1 hrk
    rw [bernBinomProb_stirling_exact hp0 hp1 hr1 hrk]
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hkr_pos : (0 : ℝ) < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.log_mul (mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.log_exp, Real.log_exp, Real.log_sqrt (by positivity)]
    ring
  rw [hlog_eq r₁ hr₁1 hr₁k, hlog_eq r₂ hr₂1 hr₂k]
  have hr₁_lo : (k : ℝ) * p / 2 ≤ (r₁ : ℝ) := by
    have h1 := (abs_le.mp hr₁_close).1; nlinarith only [h1, hδp, hk_pos]
  have hr₂_lo : (k : ℝ) * p / 2 ≤ (r₂ : ℝ) := by
    have h1 := (abs_le.mp hr₂_close).1; nlinarith only [h1, hδp, hk_pos]
  have hkr₁_lo : (k : ℝ) * (1 - p) / 2 ≤ ((k - r₁ : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : r₁ ≤ k)]
    have h1 := (abs_le.mp hr₁_close).2; nlinarith only [h1, hδ1p, hk_pos, h1p]
  have hkr₂_lo : (k : ℝ) * (1 - p) / 2 ≤ ((k - r₂ : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : r₂ ≤ k)]
    have h1 := (abs_le.mp hr₂_close).2; nlinarith only [h1, hδ1p, hk_pos, h1p]
  have hst_diff : |(stirlingSeq r₂ - stirlingSeq r₁) + (stirlingSeq (k - r₂) - stirlingSeq (k - r₁))| ≤
      (2 / (p * (1 - p))) * ((m : ℝ) / (k : ℝ)) := by
    have h1 := stirlingSeq_bounds hr₁1; have h2 := stirlingSeq_bounds hr₂1
    have h3 := stirlingSeq_bounds (by omega : 1 ≤ k - r₁); have h4 := stirlingSeq_bounds (by omega : 1 ≤ k - r₂)
    have hi1 : 1 / (4 * (r₁ : ℝ)) ≤ 1 / (2 * (k : ℝ) * p) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hr₁_lo])
    have hi2 : 1 / (4 * (r₂ : ℝ)) ≤ 1 / (2 * (k : ℝ) * p) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hr₂_lo])
    have hi3 : 1 / (4 * ((k - r₁ : ℕ) : ℝ)) ≤ 1 / (2 * (k : ℝ) * (1 - p)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hkr₁_lo])
    have hi4 : 1 / (4 * ((k - r₂ : ℕ) : ℝ)) ≤ 1 / (2 * (k : ℝ) * (1 - p)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hkr₂_lo])
    have hsum_inv : 1 / (2 * (k : ℝ) * p) + 1 / (2 * (k : ℝ) * (1 - p)) = 1 / (2 * (k : ℝ) * p * (1 - p)) := by
      field_simp [hk_pos.ne', hp0.ne', h1p.ne']; ring
    have habs_le : |(stirlingSeq r₂ - stirlingSeq r₁) + (stirlingSeq (k - r₂) - stirlingSeq (k - r₁))| ≤
        1 / (2 * (k : ℝ) * p * (1 - p)) := by
      rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hi1, hi2, hi3, hi4, hsum_inv]
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hfin : 1 / (2 * (k : ℝ) * p * (1 - p)) ≤ (2 / (p * (1 - p))) * ((m : ℝ) / (k : ℝ)) := by
      rw [show (2 / (p * (1 - p))) * ((m : ℝ) / (k : ℝ)) = 2 * (m : ℝ) / ((k : ℝ) * p * (1 - p)) by
        field_simp [hk_pos.ne', hp0.ne', h1p.ne']]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos_d : 0 < (k : ℝ) * p * (1 - p) := by positivity
      nlinarith only [hm1R, hpos_d]
    linarith only [habs_le, hfin]
  have hsqrt_diff : |(1 / 2 : ℝ) * Real.log ((k : ℝ) / ((r₁ : ℝ) * ((k - r₁ : ℕ) : ℝ))) -
      (1 / 2 : ℝ) * Real.log ((k : ℝ) / ((r₂ : ℝ) * ((k - r₂ : ℕ) : ℝ)))| ≤
      (2 / (p * (1 - p))) * ((m : ℝ) / (k : ℝ)) := by
    have hr₁p : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr hr₁1
    have hr₂p : (0 : ℝ) < (r₂ : ℝ) := Nat.cast_pos.mpr hr₂1
    have hkr₁p : (0 : ℝ) < ((k - r₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkr₂p : (0 : ℝ) < ((k - r₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrew : (1 / 2 : ℝ) * Real.log ((k : ℝ) / ((r₁ : ℝ) * ((k - r₁ : ℕ) : ℝ))) -
        (1 / 2 : ℝ) * Real.log ((k : ℝ) / ((r₂ : ℝ) * ((k - r₂ : ℕ) : ℝ))) =
        (1 / 2 : ℝ) * Real.log (((k - r₂ : ℕ) : ℝ) / ((k - r₁ : ℕ) : ℝ)) -
        (1 / 2 : ℝ) * Real.log ((r₁ : ℝ) / (r₂ : ℝ)) := by
      rw [Real.log_div hk_pos.ne' (mul_pos hr₁p hkr₁p).ne', Real.log_mul hr₁p.ne' hkr₁p.ne',
        Real.log_div hk_pos.ne' (mul_pos hr₂p hkr₂p).ne', Real.log_mul hr₂p.ne' hkr₂p.ne',
        Real.log_div hkr₂p.ne' hkr₁p.ne', Real.log_div hr₁p.ne' hr₂p.ne']; ring
    rw [hrew]
    have hlog_r : 0 ≤ Real.log ((r₁ : ℝ) / (r₂ : ℝ)) ∧ Real.log ((r₁ : ℝ) / (r₂ : ℝ)) ≤ 4 * (m : ℝ) / ((k : ℝ) * p) := by
      have hge1 : 1 ≤ (r₁ : ℝ) / (r₂ : ℝ) := (one_le_div hr₂p).mpr (by exact_mod_cast (show r₂ ≤ r₁ by omega))
      refine ⟨Real.log_nonneg hge1, le_trans (Real.log_le_sub_one_of_pos (div_pos hr₁p hr₂p)) ?_⟩
      have hdiff : (r₁ : ℝ) - (r₂ : ℝ) = 2 * (m : ℝ) := by
        rw [show (r₁ : ℝ) = (m₀ : ℝ) + (m : ℝ) from Nat.cast_add m₀ m,
          show (r₂ : ℝ) = (m₀ : ℝ) - (m : ℝ) from Nat.cast_sub (by omega : m ≤ m₀)]; ring
      rw [div_sub_one hr₂p.ne', hdiff]
      rw [show 4 * (m : ℝ) / ((k : ℝ) * p) = 2 * (m : ℝ) / ((k : ℝ) * p / 2) by field_simp [hk_pos.ne', hp0.ne']; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hr₂_lo
    have hlog_kr : 0 ≤ Real.log (((k - r₂ : ℕ) : ℝ) / ((k - r₁ : ℕ) : ℝ)) ∧
        Real.log (((k - r₂ : ℕ) : ℝ) / ((k - r₁ : ℕ) : ℝ)) ≤ 4 * (m : ℝ) / ((k : ℝ) * (1 - p)) := by
      have hge1 : 1 ≤ ((k - r₂ : ℕ) : ℝ) / ((k - r₁ : ℕ) : ℝ) :=
        (one_le_div hkr₁p).mpr (by exact_mod_cast (show k - r₁ ≤ k - r₂ by omega))
      refine ⟨Real.log_nonneg hge1, le_trans (Real.log_le_sub_one_of_pos (div_pos hkr₂p hkr₁p)) ?_⟩
      have hdiff : ((k - r₂ : ℕ) : ℝ) - ((k - r₁ : ℕ) : ℝ) = 2 * (m : ℝ) := by
        rw [Nat.cast_sub (by omega : r₂ ≤ k), Nat.cast_sub (by omega : r₁ ≤ k),
          show (r₁ : ℝ) = (m₀ : ℝ) + (m : ℝ) from Nat.cast_add m₀ m,
          show (r₂ : ℝ) = (m₀ : ℝ) - (m : ℝ) from Nat.cast_sub (by omega : m ≤ m₀)]; ring
      rw [div_sub_one hkr₁p.ne', hdiff]
      rw [show 4 * (m : ℝ) / ((k : ℝ) * (1 - p)) = 2 * (m : ℝ) / ((k : ℝ) * (1 - p) / 2) by
        field_simp [hk_pos.ne', h1p.ne']; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hkr₁_lo
    have hsum_eq : (1 / 2 : ℝ) * (4 * (m : ℝ) / ((k : ℝ) * (1 - p))) +
        (1 / 2 : ℝ) * (4 * (m : ℝ) / ((k : ℝ) * p)) = (2 / (p * (1 - p))) * ((m : ℝ) / (k : ℝ)) := by
      field_simp [hk_pos.ne', hp0.ne', h1p.ne']; ring
    rw [abs_le]; constructor <;> linarith only [hlog_r.1, hlog_r.2, hlog_kr.1, hlog_kr.2, hsum_eq]
  have hkl1 := (kl_taylor_bounds hp0 hp1 hk (r₁ : ℝ) hr₁_close).2
  have hkl2 := (kl_taylor_bounds hp0 hp1 hk (r₂ : ℝ) hr₂_close).2
  rw [← Nat.cast_sub (by omega : r₁ ≤ k)] at hkl1
  rw [← Nat.cast_sub (by omega : r₂ ≤ k)] at hkl2
  have hquad_diff : |(((r₁ : ℝ) - (k : ℝ) * p) ^ 2 / (2 * (k : ℝ) * p * (1 - p))) -
      (((r₂ : ℝ) - (k : ℝ) * p) ^ 2 / (2 * (k : ℝ) * p * (1 - p)))| ≤
      (2 / (p * (1 - p))) * ((m : ℝ) / (k : ℝ)) := by
    set f : ℝ := (k : ℝ) * p - (m₀ : ℝ)
    have hf0 : 0 ≤ f := by dsimp only [f]; linarith only [hmfl]
    have hf1 : f ≤ 1 := by dsimp only [f]; linarith only [hmlt]
    have hnum : ((r₁ : ℝ) - (k : ℝ) * p) ^ 2 - ((r₂ : ℝ) - (k : ℝ) * p) ^ 2 = -4 * (m : ℝ) * f := by
      rw [show (r₁ : ℝ) = (m₀ : ℝ) + (m : ℝ) from Nat.cast_add m₀ m,
        show (r₂ : ℝ) = (m₀ : ℝ) - (m : ℝ) from Nat.cast_sub (by omega : m ≤ m₀)]
      dsimp only [f]; ring
    rw [← sub_div, hnum, abs_div, abs_of_pos (by positivity : 0 < 2 * (k : ℝ) * p * (1 - p)),
      show |-4 * (m : ℝ) * f| = 4 * (m : ℝ) * f by
        rw [show -4 * (m : ℝ) * f = -(4 * (m : ℝ) * f) by ring, abs_neg, abs_of_nonneg (by positivity)]]
    rw [show (2 / (p * (1 - p))) * ((m : ℝ) / (k : ℝ)) = 4 * (m : ℝ) * 1 / (2 * (k : ℝ) * p * (1 - p)) by
      field_simp [hk_pos.ne', hp0.ne', h1p.ne']; ring]
    exact div_le_div_of_nonneg_right (by nlinarith only [hf1, Nat.cast_nonneg (α := ℝ) m]) (by positivity)
  have hcub1 : |(r₁ : ℝ) - (k : ℝ) * p| ^ 3 ≤ 8 * (m : ℝ) ^ 3 := by
    have h1 : |(r₁ : ℝ) - (k : ℝ) * p| ≤ 2 * (m : ℝ) := by
      rw [show (r₁ : ℝ) = (m₀ : ℝ) + (m : ℝ) from Nat.cast_add m₀ m, abs_le]
      constructor <;> linarith only [hmfl, hmlt, (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]
    calc |(r₁ : ℝ) - (k : ℝ) * p| ^ 3 ≤ (2 * (m : ℝ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
      _ = 8 * (m : ℝ) ^ 3 := by ring
  have hcub2 : |(r₂ : ℝ) - (k : ℝ) * p| ^ 3 ≤ 8 * (m : ℝ) ^ 3 := by
    have h1 : |(r₂ : ℝ) - (k : ℝ) * p| ≤ 2 * (m : ℝ) := by
      rw [show (r₂ : ℝ) = (m₀ : ℝ) - (m : ℝ) from Nat.cast_sub (by omega : m ≤ m₀), abs_le]
      constructor <;> linarith only [hmfl, hmlt, (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]
    calc |(r₂ : ℝ) - (k : ℝ) * p| ^ 3 ≤ (2 * (m : ℝ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h1 3
      _ = 8 * (m : ℝ) ^ 3 := by ring
  set S1 := stirlingSeq k - stirlingSeq r₁ - stirlingSeq (k - r₁)
  set S2 := stirlingSeq k - stirlingSeq r₂ - stirlingSeq (k - r₂)
  set R1 := (1 / 2 : ℝ) * Real.log ((k : ℝ) / ((r₁ : ℝ) * ((k - r₁ : ℕ) : ℝ)))
  set R2 := (1 / 2 : ℝ) * Real.log ((k : ℝ) / ((r₂ : ℝ) * ((k - r₂ : ℕ) : ℝ)))
  set K1 := (r₁ : ℝ) * Real.log ((r₁ : ℝ) / ((k : ℝ) * p)) +
    ((k - r₁ : ℕ) : ℝ) * Real.log (((k - r₁ : ℕ) : ℝ) / ((k : ℝ) * (1 - p)))
  set K2 := (r₂ : ℝ) * Real.log ((r₂ : ℝ) / ((k : ℝ) * p)) +
    ((k - r₂ : ℕ) : ℝ) * Real.log (((k - r₂ : ℕ) : ℝ) / ((k : ℝ) * (1 - p)))
  set Q1 := ((r₁ : ℝ) - (k : ℝ) * p) ^ 2 / (2 * (k : ℝ) * p * (1 - p))
  set Q2 := ((r₂ : ℝ) - (k : ℝ) * p) ^ 2 / (2 * (k : ℝ) * p * (1 - p))
  have hS_eq : S1 - S2 = (stirlingSeq r₂ - stirlingSeq r₁) + (stirlingSeq (k - r₂) - stirlingSeq (k - r₁)) := by
    dsimp only [S1, S2]; ring
  have htot_eq : (S1 + R1 - K1) - (S2 + R2 - K2) =
      (S1 - S2) + (R1 - R2) - (Q1 - Q2) - (K1 - Q1) + (K2 - Q2) := by ring
  have htri_all : |(S1 + R1 - K1) - (S2 + R2 - K2)| ≤
      |S1 - S2| + |R1 - R2| + |Q1 - Q2| + |K1 - Q1| + |K2 - Q2| := by
    rw [htot_eq]
    have t1 := abs_add_le ((S1 - S2) + (R1 - R2) - (Q1 - Q2) - (K1 - Q1)) (K2 - Q2)
    have t2 := abs_sub ((S1 - S2) + (R1 - R2) - (Q1 - Q2)) (K1 - Q1)
    have t3 := abs_sub ((S1 - S2) + (R1 - R2)) (Q1 - Q2)
    have t4 := abs_add_le (S1 - S2) (R1 - R2)
    linarith only [t1, t2, t3, t4]
  have hcub_sum : (4 / (p * (1 - p)) ^ 2) * |(r₁ : ℝ) - (k : ℝ) * p| ^ 3 / (k : ℝ) ^ 2 +
      (4 / (p * (1 - p)) ^ 2) * |(r₂ : ℝ) - (k : ℝ) * p| ^ 3 / (k : ℝ) ^ 2 ≤
      (64 / (p * (1 - p)) ^ 2) * ((m : ℝ) ^ 3 / (k : ℝ) ^ 2) := by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcub1 (by positivity : 0 ≤ 4 / (p * (1 - p)) ^ 2)) (sq_nonneg (k : ℝ))
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcub2 (by positivity : 0 ≤ 4 / (p * (1 - p)) ^ 2)) (sq_nonneg (k : ℝ))
    have hrew : (4 / (p * (1 - p)) ^ 2) * (8 * (m : ℝ) ^ 3) / (k : ℝ) ^ 2 +
        (4 / (p * (1 - p)) ^ 2) * (8 * (m : ℝ) ^ 3) / (k : ℝ) ^ 2 =
        (64 / (p * (1 - p)) ^ 2) * ((m : ℝ) ^ 3 / (k : ℝ) ^ 2) := by ring
    linarith only [h1, h2, hrew]
  have hfinal : (2 / (p * (1 - p))) * ((m : ℝ) / (k : ℝ)) +
      (2 / (p * (1 - p))) * ((m : ℝ) / (k : ℝ)) +
      (2 / (p * (1 - p))) * ((m : ℝ) / (k : ℝ)) +
      (64 / (p * (1 - p)) ^ 2) * ((m : ℝ) ^ 3 / (k : ℝ) ^ 2) ≤
      (64 / (p * (1 - p)) ^ 2 + 6 / (p * (1 - p))) * ((m : ℝ) ^ 3 / (k : ℝ) ^ 2 + (m : ℝ) / (k : ℝ)) := by
    have hexp : (64 / (p * (1 - p)) ^ 2 + 6 / (p * (1 - p))) * ((m : ℝ) ^ 3 / (k : ℝ) ^ 2 + (m : ℝ) / (k : ℝ)) =
        (2 / (p * (1 - p))) * ((m : ℝ) / (k : ℝ)) +
        (2 / (p * (1 - p))) * ((m : ℝ) / (k : ℝ)) +
        (2 / (p * (1 - p))) * ((m : ℝ) / (k : ℝ)) +
        (64 / (p * (1 - p)) ^ 2) * ((m : ℝ) ^ 3 / (k : ℝ) ^ 2) +
        (64 / (p * (1 - p)) ^ 2) * ((m : ℝ) / (k : ℝ)) +
        (6 / (p * (1 - p))) * ((m : ℝ) ^ 3 / (k : ℝ) ^ 2) := by ring
    have hnn1 : 0 ≤ (64 / (p * (1 - p)) ^ 2) * ((m : ℝ) / (k : ℝ)) := by positivity
    have hnn2 : 0 ≤ (6 / (p * (1 - p))) * ((m : ℝ) ^ 3 / (k : ℝ) ^ 2) := by positivity
    linarith only [hexp, hnn1, hnn2]
  rw [hS_eq] at htri_all
  linarith only [htri_all, hst_diff, hsqrt_diff, hquad_diff, hkl1, hkl2, hcub_sum, hfinal]

/-- **Theorem 3.4 (`pTail_sub_half_le_div_sqrt`) — Elementary Zero-Fourier Binomial Median Error**:
for EVERY `p ∈ (0, 1)`, there exists `B > 0` such that for ALL `k ≥ 1`:
`|pTail p k - 1 / 2| ≤ B / √k`! -/
theorem pTail_sub_half_le_div_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ, 1 ≤ k → |pTail p k - 1 / 2| ≤ B / Real.sqrt (k : ℝ) := by
  have h1p : 0 < 1 - p := by linarith only [hp1]
  obtain ⟨C_pk, hCpk_pos, hCpk⟩ := bernBinomProb_le_div_sqrt hp0 hp1
  set δ : ℝ := min p (1 - p) / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδp : δ ≤ p / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hδ1p : δ ≤ (1 - p) / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  set k₀ : ℕ := ⌈8 / δ⌉₊ + 16
  set K_log : ℝ := 64 / (p * (1 - p)) ^ 2 + 6 / (p * (1 - p))
  have hKlog_pos : 0 < K_log := by dsimp only [K_log]; positivity
  set C_env : ℝ := 2 * Real.exp 2 / Real.sqrt (p * (1 - p))
  have hCenv_pos : 0 < C_env := by dsimp only [C_env]; positivity
  set B_asym : ℝ := 2 * (p * (1 - p)) / δ ^ 2 + C_pk + 4608 * C_env * K_log
  set B : ℝ := max (Real.sqrt (k₀ : ℝ)) B_asym
  refine ⟨B, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun k hk => ?_⟩
  by_cases hbig : k₀ ≤ k
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hk_ge_8δ : 8 ≤ δ * (k : ℝ) := by
      have h1 : 8 / δ ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈8 / δ⌉₊ ≤ k by omega))
      linarith [(div_le_iff₀ hδ_pos).mp h1]
    set m₀ : ℕ := ⌊(k : ℝ) * p⌋₊
    set M : ℕ := ⌊(δ / 2) * (k : ℝ)⌋₊
    have hM_ge2 : 2 ≤ M := by
      have : (2 : ℝ) ≤ (δ / 2) * (k : ℝ) := by linarith only [hk_ge_8δ]
      exact Nat.le_floor this
    have hm₀_ge_M : M + 2 ≤ m₀ := by
      have h1 : (M : ℝ) ≤ (δ / 2) * (k : ℝ) := Nat.floor_le (by positivity)
      have h2 : (k : ℝ) * p - 1 < (m₀ : ℝ) := Nat.sub_one_lt_floor _
      have h3 : (M : ℝ) + 2 ≤ (m₀ : ℝ) := by nlinarith only [h1, h2, hδp, hk_ge_8δ]
      exact_mod_cast h3
    have hm₀_add_M : m₀ + M + 2 ≤ k := by
      have h1 : (M : ℝ) ≤ (δ / 2) * (k : ℝ) := Nat.floor_le (by positivity)
      have h2 : (m₀ : ℝ) ≤ (k : ℝ) * p := Nat.floor_le (by positivity)
      have h3 : (m₀ : ℝ) + (M : ℝ) + 2 ≤ (k : ℝ) := by nlinarith only [h1, h2, hδ1p, hk_ge_8δ]
      exact_mod_cast h3
    have hpTail_eq : pTail p k = ∑ r ∈ Finset.Icc (m₀ + 1) k, bernBinomProb p k r := by
      unfold pTail
      have hpart : bernProb p k (fun w => (k : ℝ) * p < (wordOddCount w : ℝ)) =
          ∑ r ∈ Finset.Icc (m₀ + 1) k, bernProb p k (fun w => wordOddCount w = r) := by
        unfold bernProb
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hwle := wordOddCount_le w
        have hiff : (k : ℝ) * p < (wordOddCount w : ℝ) ↔ wordOddCount w ∈ Finset.Icc (m₀ + 1) k := by
          simp only [Finset.mem_Icc, hwle, and_true]
          constructor
          · intro hlt
            by_contra hle; push Not at hle
            have hleR : (wordOddCount w : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (show wordOddCount w ≤ m₀ by omega)
            have hmfl : (m₀ : ℝ) ≤ (k : ℝ) * p := Nat.floor_le (by positivity)
            linarith only [hlt, hleR, hmfl]
          · intro hge
            have hlt := Nat.lt_floor_add_one ((k : ℝ) * p)
            have hgeR : (m₀ : ℝ) + 1 ≤ (wordOddCount w : ℝ) := by exact_mod_cast hge
            linarith only [hlt, hgeR]
        have hcongr : (∑ r ∈ Finset.Icc (m₀ + 1) k,
            @ite ℝ (wordOddCount w = r) (Classical.propDecidable _) (bernWeight p w) 0) =
            ∑ r ∈ Finset.Icc (m₀ + 1) k, if wordOddCount w = r then bernWeight p w else 0 :=
          Finset.sum_congr rfl fun r _ => by by_cases hr : wordOddCount w = r <;> simp [hr]
        rw [hcongr, Finset.sum_ite_eq (Finset.Icc (m₀ + 1) k) (wordOddCount w)]
        by_cases hE : (k : ℝ) * p < (wordOddCount w : ℝ)
        · have hF := hiff.mp hE; simp only [hE, hF, ↓reduceIte]
        · have hF : wordOddCount w ∉ Finset.Icc (m₀ + 1) k := fun hf => hE (hiff.mpr hf)
          simp only [hE, hF, ↓reduceIte]
      rw [hpart]
      exact Finset.sum_congr rfl fun r _ => bernProb_wordOddCount_eq_bernBinomProb p k r
    have hsum_all : ∑ r ∈ Finset.range (k + 1), bernBinomProb p k r = 1 := by
      calc ∑ r ∈ Finset.range (k + 1), bernBinomProb p k r
          = ∑ r ∈ Finset.range (k + 1), p ^ r * (1 - p) ^ (k - r) * (Nat.choose k r : ℝ) :=
            Finset.sum_congr rfl fun r _ => by unfold bernBinomProb; ring
        _ = (p + (1 - p)) ^ k := (add_pow p (1 - p) k).symm
        _ = 1 := by rw [add_sub_cancel, one_pow]
    have hlo_eq : ∑ r ∈ Finset.Icc 0 m₀, bernBinomProb p k r + ∑ r ∈ Finset.Icc (m₀ + 1) k, bernBinomProb p k r = 1 := by
      rw [← hsum_all, ← Finset.sum_union]
      · congr 1; ext r; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_range]; omega
      · exact Finset.disjoint_left.mpr fun r h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    have h2p_sub1 : 2 * pTail p k - 1 =
        (∑ r ∈ Finset.Icc (m₀ + 1) k, bernBinomProb p k r) - (∑ r ∈ Finset.Icc 0 m₀, bernBinomProb p k r) := by
      rw [hpTail_eq]; linarith only [hlo_eq]
    have hR_split : ∑ r ∈ Finset.Icc (m₀ + 1) k, bernBinomProb p k r =
        (∑ m ∈ Finset.Icc 1 M, bernBinomProb p k (m₀ + m)) +
        (∑ r ∈ Finset.Icc (m₀ + M + 1) k, bernBinomProb p k r) := by
      have h1 : ∑ r ∈ Finset.Icc (m₀ + 1) (m₀ + M), bernBinomProb p k r =
          ∑ m ∈ Finset.Icc 1 M, bernBinomProb p k (m₀ + m) :=
        Finset.sum_bij (fun r _ => r - m₀) (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
          (fun r₁ hr₁ r₂ hr₂ hEq => by simp only [Finset.mem_Icc] at hr₁ hr₂; omega)
          (fun m hm => ⟨m₀ + m, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).1; omega,
            by have := (Finset.mem_Icc.mp hm).2; omega⟩, by omega⟩)
          (fun r hr => by congr 1; have := (Finset.mem_Icc.mp hr).1; omega)
      rw [← h1, ← Finset.sum_union]
      · congr 1; ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      · exact Finset.disjoint_left.mpr fun r h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    have hL_split : ∑ r ∈ Finset.Icc 0 m₀, bernBinomProb p k r =
        (∑ m ∈ Finset.Icc 1 M, bernBinomProb p k (m₀ - m)) +
        bernBinomProb p k m₀ +
        (∑ r ∈ Finset.Icc 0 (m₀ - M - 1), bernBinomProb p k r) := by
      have h1 : ∑ r ∈ Finset.Icc (m₀ - M) (m₀ - 1), bernBinomProb p k r =
          ∑ m ∈ Finset.Icc 1 M, bernBinomProb p k (m₀ - m) :=
        Finset.sum_bij (fun r _ => m₀ - r) (fun r hr => by simp only [Finset.mem_Icc] at hr ⊢; omega)
          (fun r₁ hr₁ r₂ hr₂ hEq => by simp only [Finset.mem_Icc] at hr₁ hr₂; omega)
          (fun m hm => ⟨m₀ - m, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hm).2; omega,
            by have := (Finset.mem_Icc.mp hm).1; omega⟩, by have := (Finset.mem_Icc.mp hm).2; omega⟩)
          (fun r hr => by congr 1; have := (Finset.mem_Icc.mp hr).2; omega)
      rw [← h1, add_right_comm, ← Finset.sum_union]
      · have hpart2 : Finset.Icc 0 m₀ = insert m₀ ((Finset.Icc (m₀ - M) (m₀ - 1)) ∪ Finset.Icc 0 (m₀ - M - 1)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
        rw [hpart2, Finset.sum_insert (by simp; omega), add_comm]
      · exact Finset.disjoint_left.mpr fun r h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    have htail_le : (∑ r ∈ Finset.Icc (m₀ + M + 1) k, bernBinomProb p k r) +
        (∑ r ∈ Finset.Icc 0 (m₀ - M - 1), bernBinomProb p k r) ≤
        4 * (p * (1 - p)) / (δ ^ 2 * Real.sqrt (k : ℝ)) := by
      have hdisj : Disjoint (Finset.Icc (m₀ + M + 1) k) (Finset.Icc 0 (m₀ - M - 1)) :=
        Finset.disjoint_left.mpr fun r h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
      rw [← Finset.sum_union hdisj]
      have hvar := bernBinomProb_variance p k
      have hM_ge : (δ / 2) * (k : ℝ) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
      have hstep : ∀ r ∈ Finset.Icc (m₀ + M + 1) k ∪ Finset.Icc 0 (m₀ - M - 1),
          ((δ / 4) * (k : ℝ)) ^ 2 * bernBinomProb p k r ≤ ((r : ℝ) - (k : ℝ) * p) ^ 2 * bernBinomProb p k r := by
        intro r hr
        have hpmf_nn : 0 ≤ bernBinomProb p k r := by unfold bernBinomProb; positivity
        apply mul_le_mul_of_nonneg_right _ hpmf_nn
        have hmfl : (m₀ : ℝ) ≤ (k : ℝ) * p := Nat.floor_le (by positivity)
        have hmlt : (k : ℝ) * p - 1 < (m₀ : ℝ) := Nat.sub_one_lt_floor _
        have habs : (δ / 4) * (k : ℝ) ≤ |(r : ℝ) - (k : ℝ) * p| := by
          rcases Finset.mem_union.mp hr with hhi | hlo
          · have hrge : (m₀ : ℝ) + (M : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hhi).1
            rw [abs_of_nonneg (by linarith only [hrge, hmlt, hM_ge, hk_ge_8δ])]
            linarith only [hrge, hmlt, hM_ge, hk_ge_8δ]
          · have hrle : (r : ℝ) ≤ (m₀ : ℝ) - (M : ℝ) - 1 := by
              have h1 := (Finset.mem_Icc.mp hlo).2
              have h2 : r + M + 1 ≤ m₀ := by omega
              have h2R : (r : ℝ) + (M : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast h2
              linarith only [h2R]
            rw [abs_of_nonpos (by linarith only [hrle, hmfl, hM_ge, hk_ge_8δ])]
            linarith only [hrle, hmfl, hM_ge, hk_ge_8δ]
        have hsq : ((δ / 4) * (k : ℝ)) ^ 2 ≤ |(r : ℝ) - (k : ℝ) * p| ^ 2 :=
          pow_le_pow_left₀ (by positivity) habs 2
        rwa [sq_abs] at hsq
      have hsub : Finset.Icc (m₀ + M + 1) k ∪ Finset.Icc 0 (m₀ - M - 1) ⊆ Finset.range (k + 1) := by
        intro r hr; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
      have hmul_le : ((δ / 4) * (k : ℝ)) ^ 2 *
          ∑ r ∈ Finset.Icc (m₀ + M + 1) k ∪ Finset.Icc 0 (m₀ - M - 1), bernBinomProb p k r ≤
          (k : ℝ) * p * (1 - p) := by
        rw [Finset.mul_sum]
        calc _ ≤ ∑ r ∈ Finset.Icc (m₀ + M + 1) k ∪ Finset.Icc 0 (m₀ - M - 1),
                  ((r : ℝ) - (k : ℝ) * p) ^ 2 * bernBinomProb p k r := Finset.sum_le_sum hstep
          _ ≤ ∑ r ∈ Finset.range (k + 1), ((r : ℝ) - (k : ℝ) * p) ^ 2 * bernBinomProb p k r :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by unfold bernBinomProb; positivity
          _ = (k : ℝ) * p * (1 - p) := hvar
      have h16 : ∑ r ∈ Finset.Icc (m₀ + M + 1) k ∪ Finset.Icc 0 (m₀ - M - 1), bernBinomProb p k r ≤
          (k : ℝ) * p * (1 - p) / ((δ / 4) * (k : ℝ)) ^ 2 :=
        (le_div_iff₀' (by positivity)).mpr hmul_le
      have hrt4 : 4 ≤ Real.sqrt (k : ℝ) := by
        rw [show (4 : ℝ) = Real.sqrt 16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (show 16 ≤ k by omega))
      have hrew : (k : ℝ) * p * (1 - p) / ((δ / 4) * (k : ℝ)) ^ 2 = 16 * (p * (1 - p)) / (δ ^ 2 * (k : ℝ)) := by
        field_simp [hk_pos.ne', hδ_pos.ne']; ring
      have h4_le : 16 * (p * (1 - p)) / (δ ^ 2 * (k : ℝ)) ≤ 4 * (p * (1 - p)) / (δ ^ 2 * Real.sqrt (k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
        have h1 : 16 * Real.sqrt (k : ℝ) ≤ 4 * (k : ℝ) := by nlinarith only [hrt4, hsq, hrt_pos]
        have hpos_c : 0 ≤ p * (1 - p) * δ ^ 2 := by positivity
        calc 16 * (p * (1 - p)) * (δ ^ 2 * Real.sqrt (k : ℝ))
            = (p * (1 - p) * δ ^ 2) * (16 * Real.sqrt (k : ℝ)) := by ring
          _ ≤ (p * (1 - p) * δ ^ 2) * (4 * (k : ℝ)) := mul_le_mul_of_nonneg_left h1 hpos_c
          _ = 4 * (p * (1 - p)) * (δ ^ 2 * (k : ℝ)) := by ring
      linarith only [h16, hrew, h4_le]
    have hpair_le : ∑ m ∈ Finset.Icc 1 M, |bernBinomProb p k (m₀ + m) - bernBinomProb p k (m₀ - m)| ≤
        9216 * C_env * K_log / Real.sqrt (k : ℝ) := by
      have hmfl : (m₀ : ℝ) ≤ (k : ℝ) * p := Nat.floor_le (by positivity)
      have hmlt : (k : ℝ) * p - 1 < (m₀ : ℝ) := Nat.sub_one_lt_floor _
      have hMfl : (M : ℝ) ≤ (δ / 2) * (k : ℝ) := Nat.floor_le (by positivity)
      have hterm : ∀ m ∈ Finset.Icc 1 M,
          |bernBinomProb p k (m₀ + m) - bernBinomProb p k (m₀ - m)| ≤
            (2304 * C_env * K_log / (k : ℝ)) * (1 / (1 + (m : ℝ) ^ 2 / (k : ℝ))) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
        have hr₁_close : |((m₀ + m : ℕ) : ℝ) - (k : ℝ) * p| ≤ δ * (k : ℝ) := by
          have hmR : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
          rw [Nat.cast_add, abs_le]
          constructor <;> linarith only [hmfl, hmlt, hmR, hMfl, hk_ge_8δ, (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]
        have hr₂_close : |((m₀ - m : ℕ) : ℝ) - (k : ℝ) * p| ≤ δ * (k : ℝ) := by
          have hmR : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmM
          rw [Nat.cast_sub (by omega : m ≤ m₀), abs_le]
          constructor <;> linarith only [hmfl, hmlt, hmR, hMfl, hk_ge_8δ, (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)]
        have hge_m1_r1 : (m : ℝ) - 1 ≤ |((m₀ + m : ℕ) : ℝ) - (k : ℝ) * p| := by
          rw [Nat.cast_add, abs_of_nonneg (by linarith only [hmlt, (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)])]
          linarith only [hmlt]
        have hge_m1_r2 : (m : ℝ) - 1 ≤ |((m₀ - m : ℕ) : ℝ) - (k : ℝ) * p| := by
          rw [Nat.cast_sub (by omega : m ≤ m₀), abs_of_nonpos (by linarith only [hmfl, (by exact_mod_cast hm1 : (1 : ℝ) ≤ m)])]
          linarith only [hmfl]
        have hpmf1_pos : 0 < bernBinomProb p k (m₀ + m) := by
          unfold bernBinomProb; have : 0 < (Nat.choose k (m₀ + m) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega)); positivity
        have hpmf2_pos : 0 < bernBinomProb p k (m₀ - m) := by
          unfold bernBinomProb; have : 0 < (Nat.choose k (m₀ - m) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega)); positivity
        have hmax_le : max (bernBinomProb p k (m₀ + m)) (bernBinomProb p k (m₀ - m)) ≤
            (C_env / Real.sqrt (k : ℝ)) * Real.exp (-((m : ℝ) ^ 2 / (4 * (k : ℝ)))) :=
          max_le (bernBinomProb_gauss_env hp0 hp1 hk (by omega) (by omega) hm1 hr₁_close hge_m1_r1)
            (bernBinomProb_gauss_env hp0 hp1 hk (by omega) (by omega) hm1 hr₂_close hge_m1_r2)
        have hlog_diff := bernBinomProb_log_pair_diff_le hp0 hp1 hk hm1 (by omega) (by omega) hmfl hmlt hr₁_close hr₂_close
        have hstep1 : |bernBinomProb p k (m₀ + m) - bernBinomProb p k (m₀ - m)| ≤
            max (bernBinomProb p k (m₀ + m)) (bernBinomProb p k (m₀ - m)) *
              |Real.log (bernBinomProb p k (m₀ + m)) - Real.log (bernBinomProb p k (m₀ - m))| := by
          have := abs_exp_sub_exp_le (Real.log (bernBinomProb p k (m₀ + m))) (Real.log (bernBinomProb p k (m₀ - m)))
          rwa [Real.exp_log hpmf1_pos, Real.exp_log hpmf2_pos] at this
        set u : ℝ := (m : ℝ) / Real.sqrt (k : ℝ)
        have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
        have hu2 : u ^ 2 = (m : ℝ) ^ 2 / (k : ℝ) := by
          dsimp only [u]; rw [div_pow, Real.sq_sqrt hk_pos.le]
        have hpoly_exp : (u ^ 3 + u) * Real.exp (-(u ^ 2 / 4)) ≤ 2304 / (1 + u ^ 2) := by
          have hexp_ge : 1 + (u ^ 2 / 4) ^ 3 / 6 ≤ Real.exp (u ^ 2 / 4) := by
            have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ u ^ 2 / 4) 4
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, zero_add,
              Nat.cast_one, div_one, pow_one, Nat.mul_one] at hsum
            have hnn1 : 0 ≤ u ^ 2 / 4 := by positivity
            have hnn2 : 0 ≤ (u ^ 2 / 4) ^ 2 / 2 := by positivity
            linarith only [hsum, hnn1, hnn2]
          have hpoly_le : (u ^ 3 + u) * (1 + u ^ 2) ≤ 2304 * (1 + (u ^ 2 / 4) ^ 3 / 6) := by
            have hu1 : u ≤ 1 + u ^ 6 := by
              rcases le_or_gt u 1 with hle | hgt
              · linarith only [hle, pow_nonneg hu_nn 6]
              · have : u ≤ u ^ 6 := le_self_pow₀ hgt.le (by norm_num); linarith only [this]
            have hu3 : u ^ 3 ≤ 1 + u ^ 6 := by
              rcases le_or_gt u 1 with hle | hgt
              · have : u ^ 3 ≤ 1 := pow_le_one₀ hu_nn hle; linarith only [this, pow_nonneg hu_nn 6]
              · have : u ^ 3 ≤ u ^ 6 := pow_le_pow_right₀ hgt.le (by norm_num); linarith only [this]
            have hu5 : u ^ 5 ≤ 1 + u ^ 6 := by
              rcases le_or_gt u 1 with hle | hgt
              · have : u ^ 5 ≤ 1 := pow_le_one₀ hu_nn hle; linarith only [this, pow_nonneg hu_nn 6]
              · have : u ^ 5 ≤ u ^ 6 := pow_le_pow_right₀ hgt.le (by norm_num); linarith only [this]
            have hexp_eq : 2304 * (1 + (u ^ 2 / 4) ^ 3 / 6) = 2304 + 6 * u ^ 6 := by ring
            have hlhs_eq : (u ^ 3 + u) * (1 + u ^ 2) = u ^ 5 + 2 * u ^ 3 + u := by ring
            linarith only [hu1, hu3, hu5, hexp_eq, hlhs_eq, pow_nonneg hu_nn 6]
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          exact le_trans hpoly_le (mul_le_mul_of_nonneg_left hexp_ge (by norm_num))
        have hrew_u : (m : ℝ) ^ 3 / (k : ℝ) ^ 2 + (m : ℝ) / (k : ℝ) = (u ^ 3 + u) / Real.sqrt (k : ℝ) := by
          dsimp only [u]; rw [div_pow]
          have hrt2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
          have h1 : (m : ℝ) ^ 3 / Real.sqrt (k : ℝ) ^ 3 / Real.sqrt (k : ℝ) = (m : ℝ) ^ 3 / (k : ℝ) ^ 2 := by
            rw [div_div, show Real.sqrt (k : ℝ) ^ 3 * Real.sqrt (k : ℝ) = (Real.sqrt (k : ℝ) ^ 2) ^ 2 by ring, hrt2]
          have h2 : (m : ℝ) / Real.sqrt (k : ℝ) / Real.sqrt (k : ℝ) = (m : ℝ) / (k : ℝ) := by
            rw [div_div, show Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = Real.sqrt (k : ℝ) ^ 2 by ring, hrt2]
          rw [add_div, h1, h2]
        calc |bernBinomProb p k (m₀ + m) - bernBinomProb p k (m₀ - m)|
            ≤ ((C_env / Real.sqrt (k : ℝ)) * Real.exp (-((m : ℝ) ^ 2 / (4 * (k : ℝ))))) *
                (K_log * ((m : ℝ) ^ 3 / (k : ℝ) ^ 2 + (m : ℝ) / (k : ℝ))) :=
              le_trans hstep1 (mul_le_mul hmax_le hlog_diff (abs_nonneg _) (by positivity))
          _ = (C_env * K_log / (k : ℝ)) * ((u ^ 3 + u) * Real.exp (-(u ^ 2 / 4))) := by
              rw [hrew_u, show (m : ℝ) ^ 2 / (4 * (k : ℝ)) = u ^ 2 / 4 by rw [hu2]; ring]
              have hrt2 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
              rw [show C_env / Real.sqrt (k : ℝ) * Real.exp (-(u ^ 2 / 4)) * (K_log * ((u ^ 3 + u) / Real.sqrt (k : ℝ))) =
                (C_env * K_log / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ))) * ((u ^ 3 + u) * Real.exp (-(u ^ 2 / 4))) by ring, hrt2]
          _ ≤ (C_env * K_log / (k : ℝ)) * (2304 / (1 + u ^ 2)) :=
              mul_le_mul_of_nonneg_left hpoly_exp (by positivity)
          _ = (2304 * C_env * K_log / (k : ℝ)) * (1 / (1 + (m : ℝ) ^ 2 / (k : ℝ))) := by
              rw [hu2]; ring
      have hsum_m := sum_inv_one_add_sq_div_le k M hk
      have hrt1 : 1 ≤ Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
      calc ∑ m ∈ Finset.Icc 1 M, |bernBinomProb p k (m₀ + m) - bernBinomProb p k (m₀ - m)|
          ≤ ∑ m ∈ Finset.Icc 1 M, (2304 * C_env * K_log / (k : ℝ)) * (1 / (1 + (m : ℝ) ^ 2 / (k : ℝ))) :=
            Finset.sum_le_sum hterm
        _ = (2304 * C_env * K_log / (k : ℝ)) * ∑ m ∈ Finset.Icc 1 M, 1 / (1 + (m : ℝ) ^ 2 / (k : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2304 * C_env * K_log / (k : ℝ)) * (4 * Real.sqrt (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hsum_m, hrt1]) (by positivity)
        _ = 9216 * C_env * K_log / Real.sqrt (k : ℝ) := by
            have hrt2 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
            calc (2304 * C_env * K_log / (k : ℝ)) * (4 * Real.sqrt (k : ℝ))
                = (9216 * C_env * K_log * Real.sqrt (k : ℝ)) / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by
                  rw [hrt2]; ring
              _ = 9216 * C_env * K_log / Real.sqrt (k : ℝ) := by
                  rw [mul_div_mul_right _ _ hrt_pos.ne']
    -- 3. Combine tails + center + symmetric pairs:
    have hdiff_2 : |2 * pTail p k - 1| ≤ 2 * B_asym / Real.sqrt (k : ℝ) := by
      rw [h2p_sub1, hR_split, hL_split]
      have hrew : (∑ m ∈ Finset.Icc 1 M, bernBinomProb p k (m₀ + m)) +
            (∑ r ∈ Finset.Icc (m₀ + M + 1) k, bernBinomProb p k r) -
          ((∑ m ∈ Finset.Icc 1 M, bernBinomProb p k (m₀ - m)) + bernBinomProb p k m₀ +
            (∑ r ∈ Finset.Icc 0 (m₀ - M - 1), bernBinomProb p k r)) =
          (∑ m ∈ Finset.Icc 1 M, (bernBinomProb p k (m₀ + m) - bernBinomProb p k (m₀ - m))) -
          bernBinomProb p k m₀ +
          ((∑ r ∈ Finset.Icc (m₀ + M + 1) k, bernBinomProb p k r) -
            (∑ r ∈ Finset.Icc 0 (m₀ - M - 1), bernBinomProb p k r)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hrew]
      have ht1 := abs_add_le
        ((∑ m ∈ Finset.Icc 1 M, (bernBinomProb p k (m₀ + m) - bernBinomProb p k (m₀ - m))) - bernBinomProb p k m₀)
        ((∑ r ∈ Finset.Icc (m₀ + M + 1) k, bernBinomProb p k r) - (∑ r ∈ Finset.Icc 0 (m₀ - M - 1), bernBinomProb p k r))
      have ht2 := abs_sub
        (∑ m ∈ Finset.Icc 1 M, (bernBinomProb p k (m₀ + m) - bernBinomProb p k (m₀ - m)))
        (bernBinomProb p k m₀)
      have ht3 := Finset.abs_sum_le_sum_abs (fun m => bernBinomProb p k (m₀ + m) - bernBinomProb p k (m₀ - m)) (Finset.Icc 1 M)
      have htail_abs : |(∑ r ∈ Finset.Icc (m₀ + M + 1) k, bernBinomProb p k r) -
          (∑ r ∈ Finset.Icc 0 (m₀ - M - 1), bernBinomProb p k r)| ≤
          (∑ r ∈ Finset.Icc (m₀ + M + 1) k, bernBinomProb p k r) +
          (∑ r ∈ Finset.Icc 0 (m₀ - M - 1), bernBinomProb p k r) := by
        have ha : 0 ≤ ∑ r ∈ Finset.Icc (m₀ + M + 1) k, bernBinomProb p k r :=
          Finset.sum_nonneg fun r _ => by unfold bernBinomProb; positivity
        have hb : 0 ≤ ∑ r ∈ Finset.Icc 0 (m₀ - M - 1), bernBinomProb p k r :=
          Finset.sum_nonneg fun r _ => by unfold bernBinomProb; positivity
        rw [abs_le]; constructor <;> linarith only [ha, hb]
      have hcenter_abs : |bernBinomProb p k m₀| ≤ C_pk / Real.sqrt (k : ℝ) := by
        rw [abs_of_nonneg (by unfold bernBinomProb; positivity)]; exact hCpk k hk m₀
      have hcomb_eq : 9216 * C_env * K_log / Real.sqrt (k : ℝ) + C_pk / Real.sqrt (k : ℝ) +
          4 * (p * (1 - p)) / (δ ^ 2 * Real.sqrt (k : ℝ)) ≤ 2 * B_asym / Real.sqrt (k : ℝ) := by
        dsimp only [B_asym]
        have hrew2 : 4 * (p * (1 - p)) / (δ ^ 2 * Real.sqrt (k : ℝ)) =
            (4 * (p * (1 - p)) / δ ^ 2) / Real.sqrt (k : ℝ) := by ring
        rw [hrew2, ← add_div, ← add_div]
        apply div_le_div_of_nonneg_right _ hrt_pos.le
        have h2 : 2 * (2 * (p * (1 - p)) / δ ^ 2 + C_pk + 4608 * C_env * K_log) =
            9216 * C_env * K_log + 2 * C_pk + 4 * (p * (1 - p)) / δ ^ 2 := by ring
        linarith only [h2, hCpk_pos]
      linarith only [ht1, ht2, ht3, htail_abs, hcenter_abs, hpair_le, htail_le, hcomb_eq]
    have hhalf : |pTail p k - 1 / 2| = |2 * pTail p k - 1| / 2 := by
      rw [show 2 * pTail p k - 1 = 2 * (pTail p k - 1 / 2) by ring, abs_mul,
        show |(2 : ℝ)| = 2 by norm_num, mul_div_cancel_left₀ _ (by norm_num)]
    rw [hhalf]
    calc |2 * pTail p k - 1| / 2 ≤ (2 * B_asym / Real.sqrt (k : ℝ)) / 2 :=
          div_le_div_of_nonneg_right hdiff_2 (by norm_num)
      _ = B_asym / Real.sqrt (k : ℝ) := by ring
      _ ≤ B / Real.sqrt (k : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hrt_pos.le
  · have hle1 : |pTail p k - 1 / 2| ≤ 1 := by
      have h0 : 0 ≤ pTail p k := bernProb_nonneg hp0.le hp1.le k _
      have h1 : pTail p k ≤ 1 := bernProb_le_one hp0.le hp1.le k _
      rw [abs_le]; constructor <;> linarith only [h0, h1]
    have hrt_le : Real.sqrt (k : ℝ) ≤ Real.sqrt (k₀ : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show k ≤ k₀ by omega))
    have hrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
    calc |pTail p k - 1 / 2| ≤ 1 := hle1
      _ ≤ Real.sqrt (k₀ : ℝ) / Real.sqrt (k : ℝ) := (one_le_div hrt_pos).mpr hrt_le
      _ ≤ B / Real.sqrt (k : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) hrt_pos.le

/-- **Theorem 3.5 (`qSurv_le_div_sqrt`) — Sharp `O(1 / √n)` Ballot-Survival Upper Bound (Finite-Polynomial Spitzer Method)**:
for EVERY `p ∈ (0, 1)` with `WalkNoTies p`, there exists `C > 0` such that for ALL `n ≥ 1`:
`qSurv p n ≤ C / √n`! -/
theorem qSurv_le_div_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hnt : WalkNoTies p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → qSurv p n ≤ C / Real.sqrt (n : ℝ) := by
  obtain ⟨B, hB_pos, hB⟩ := pTail_sub_half_le_div_sqrt hp0 hp1
  -- `qSurv p n` is antitone in `n`:
  have hq_anti : ∀ {a b : ℕ}, a ≤ b → qSurv p b ≤ qSurv p a := by
    intro a b hab
    let proj : (Fin b → Bool) → (Fin a → Bool) := fun w i => w ⟨i.val, lt_of_lt_of_le i.isLt hab⟩
    let splitA : (Fin b → Bool) ≃ (Fin a → Bool) × (Fin (b - a) → Bool) :=
      { toFun := fun w => (proj w, fun j => w ⟨a + j.val, by omega⟩)
        invFun := fun uv i => if hi : i.val < a then uv.1 ⟨i.val, hi⟩ else uv.2 ⟨i.val - a, by omega⟩
        left_inv := fun w => by
          funext i; dsimp only [proj]; by_cases hi : i.val < a
          · simp only [hi, ↓reduceDIte]
          · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨u, v⟩ => by
          ext i
          · dsimp only [proj]; simp only [i.isLt, ↓reduceDIte]
          · dsimp only; have h1 : ¬ (a + i.val < a) := by omega
            simp only [h1, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
    have hpref : ∀ (w : Fin b → Bool) (j : ℕ), j ≤ a → prefixOddCount j (proj w) = prefixOddCount j w := by
      intro w j hja; unfold prefixOddCount proj
      refine Finset.card_bij (fun (i : Fin a) _ => (⟨i.val, lt_of_lt_of_le i.isLt hab⟩ : Fin b)) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg (Fin.val (n := b)) hEq)
      · intro l hl
        rcases (Finset.mem_filter.mp hl).2 with ⟨hlj, htrue⟩
        exact ⟨⟨l.val, lt_of_lt_of_le hlj hja⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlj, htrue⟩, Fin.ext rfl⟩
    have hwt : ∀ w : Fin b → Bool, bernWeight p w = bernWeight p (splitA w).1 * bernWeight p (splitA w).2 := by
      intro w
      have htot : wordOddCount w = wordOddCount (splitA w).1 + wordOddCount (splitA w).2 := by
        have h1 := hpref w a le_rfl; rw [prefixOddCount_self] at h1
        change wordOddCount w = wordOddCount (proj w) + wordOddCount (splitA w).2
        rw [h1]
        unfold wordOddCount prefixOddCount splitA
        let X := (Finset.univ : Finset (Fin b)).filter (fun i => i.val < a ∧ w i = true)
        let Y := (Finset.univ : Finset (Fin b)).filter (fun i => a ≤ i.val ∧ w i = true)
        have hY : ((Finset.univ : Finset (Fin (b - a))).filter (fun j => w ⟨a + j.val, by omega⟩ = true)).card = Y.card := by
          refine Finset.card_bij (fun (j : Fin (b - a)) _ => (⟨a + j.val, by omega⟩ : Fin b)) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ hEq; have hv : a + j₁.val = a + j₂.val := congrArg Fin.val hEq; exact Fin.ext (by omega)
          · intro l hl
            rcases (Finset.mem_filter.mp hl).2 with ⟨hal, htrue⟩
            refine ⟨⟨l.val - a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
            have hfin : (⟨a + (l.val - a), by omega⟩ : Fin b) = l := Fin.ext (by dsimp; omega)
            rwa [hfin]
        have hdisj : Disjoint X Y := Finset.disjoint_left.mpr fun l h1 h2 => by
          simp only [X, Y, Finset.mem_filter] at h1 h2; omega
        have hunion : X ∪ Y = (Finset.univ : Finset (Fin b)).filter (fun i => w i = true) := by
          ext l; simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro h
            by_cases hla : l.val < a
            · exact Or.inl ⟨hla, h⟩
            · exact Or.inr ⟨by omega, h⟩
        change ((Finset.univ : Finset (Fin b)).filter (fun i => w i = true)).card =
          X.card + ((Finset.univ : Finset (Fin (b - a))).filter (fun j => w ⟨a + j.val, by omega⟩ = true)).card
        rw [hY, ← Finset.card_union_of_disjoint hdisj, hunion]
      have hl1 := wordOddCount_le (splitA w).1; have hl2 := wordOddCount_le (splitA w).2
      have hsub : b - wordOddCount w = (a - wordOddCount (splitA w).1) + ((b - a) - wordOddCount (splitA w).2) := by omega
      unfold bernWeight; rw [hsub, htot, pow_add, pow_add]; ring
    have hq_le : qSurv p b ≤ bernProb p b (fun w => stayPos p (proj w)) := by
      refine bernProb_mono hp0.le hp1.le fun w hw j hj => ?_
      have hja := (Finset.mem_Icc.mp hj).2
      have h1 := hw j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, le_trans hja hab⟩)
      unfold walkVal at h1 ⊢; rwa [hpref w j hja]
    have hmarg : bernProb p b (fun w => stayPos p (proj w)) = qSurv p a := by
      rw [← mul_one (qSurv p a), ← bernProb_univ_eq_one p (b - a)]
      unfold qSurv bernProb
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun w _ => splitA w) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ hEq => splitA.injective hEq)
        (fun uv _ => ⟨splitA.symm uv, Finset.mem_univ _, splitA.apply_symm_apply uv⟩) ?_
      intro w _
      classical
      have h1 : (splitA w).1 = proj w := rfl
      by_cases hE : stayPos p (proj w)
      · have hE' : stayPos p (splitA w).1 := by rwa [h1]
        simp only [hE, hE', ↓reduceIte, hwt w]
      · have hE' : ¬ stayPos p (splitA w).1 := by rwa [h1]
        simp only [hE, hE', ↓reduceIte, zero_mul]
    linarith only [hq_le, hmarg]
  -- Telescoping bound `∑_{k=1}^n k^(-3/2) ≤ 3`:
  have hsum_32 : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 3 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hterm : ∀ k ∈ Finset.Icc 2 n,
          (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) := by
        intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hrt_k : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
        have hrt_k1 : 0 < Real.sqrt ((k - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
        have hdiff_sq : Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 = 1 := by
          rw [Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
        have hdiff : Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ) =
            1 / (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
          rw [eq_div_iff (by positivity)]; linarith only [hdiff_sq, show (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) *
            (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ)) = Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k - 1 : ℕ) : ℝ) ^ 2 by ring]
        have hle_sum : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
          have := Real.sqrt_le_sqrt (by exact_mod_cast (show k - 1 ≤ k by omega) : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ))
          linarith only [this]
        have hrhs : 2 * (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) =
            2 / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
          have hsub : 1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ) =
              (Real.sqrt (k : ℝ) - Real.sqrt ((k - 1 : ℕ) : ℝ)) / (Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ)) := by
            field_simp [hrt_k1.ne', hrt_k.ne']
          rw [hsub, hdiff]
          field_simp [hrt_k1.ne', hrt_k.ne', (by positivity : Real.sqrt (k : ℝ) + Real.sqrt ((k - 1 : ℕ) : ℝ) ≠ 0)]
        rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
        have hrt_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (show k - 1 ≤ k by omega))
        have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
        have h1 : Real.sqrt ((k - 1 : ℕ) : ℝ) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by nlinarith only [hrt_le, hsq, hrt_k]
        nlinarith only [h1, hle_sum, hrt_k, hrt_k1]
      have htele : ∀ d : ℕ, ∑ k ∈ Finset.Icc 2 (1 + d),
          (1 / Real.sqrt ((k - 1 : ℕ) : ℝ) - 1 / Real.sqrt (k : ℝ)) = 1 - 1 / Real.sqrt ((1 + d : ℕ) : ℝ) := by
        intro d; induction d with
        | zero =>
          have : Finset.Icc 2 (1 + 0) = ∅ := by ext k; simp
          rw [this, Finset.sum_empty]; norm_num
        | succ d ih =>
          have hstep : Finset.Icc 2 (1 + (d + 1)) = insert (1 + d + 1) (Finset.Icc 2 (1 + d)) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hstep, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
          have hrew : (1 + (d + 1) : ℕ) = 1 + d + 1 := by omega
          rw [hrew]; ring
      have hsum2 : ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ 2 := by
        have h1 := Finset.sum_le_sum hterm
        rw [← Finset.mul_sum] at h1
        have h2 := htele (n - 1)
        rw [Nat.add_sub_of_le hn] at h2
        rw [h2] at h1
        have : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
        linarith only [h1, this]
      have h1_val : (1 : ℝ) / (((1 : ℕ) : ℝ) * Real.sqrt ((1 : ℕ) : ℝ)) = 1 := by norm_num
      rw [h1_val]; linarith only [hsum2]
  -- Finite-polynomial differential inequality `Q_n(s) = ∑_{j=0}^n q_j s^j`:
  refine ⟨Real.exp (3 * B + 1), Real.exp_pos _, fun n hn => ?_⟩
  let Q : ℝ → ℝ := fun s => ∑ j ∈ Finset.range (n + 1), qSurv p j * s ^ j
  have hQ_pos : ∀ s : ℝ, 0 ≤ s → 1 ≤ Q s := fun s hs => by
    dsimp only [Q]
    have h0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun j => qSurv p j * s ^ j)
      (fun j _ => mul_nonneg (bernProb_nonneg hp0.le hp1.le j _) (pow_nonneg hs j)) h0
    rw [qSurv_zero, pow_zero, mul_one] at hle; exact hle
  have hQ_deriv : ∀ s : ℝ, HasDerivAt Q (∑ j ∈ Finset.Icc 1 n, (j : ℝ) * qSurv p j * s ^ (j - 1)) s := by
    intro s
    have hd : HasDerivAt Q (∑ j ∈ Finset.range (n + 1), qSurv p j * ((j : ℝ) * s ^ (j - 1))) s := by
      apply HasDerivAt.fun_sum
      intro j _
      exact (hasDerivAt_pow j s).const_mul (qSurv p j)
    convert hd using 1
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_bij (fun j _ => j - 1) (fun j hj => by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ hEq => by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun i hi => ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
      (fun j hj => by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [Nat.sub_add_cancel hj1]; ring)
  -- Key differential inequality: `Q'(s) ≤ (∑_{k=1}^n pTail p k * s^(k-1)) * Q(s)` for all `s ≥ 0`:
  have hQ_ineq : ∀ s : ℝ, 0 ≤ s →
      ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * qSurv p j * s ^ (j - 1) ≤
        (∑ k ∈ Finset.Icc 1 n, pTail p k * s ^ (k - 1)) * Q s := by
    intro s hs
    have hstep1 : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * qSurv p j * s ^ (j - 1) =
        ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j, (pTail p k * s ^ (k - 1)) * (qSurv p (j - k) * s ^ (j - k)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [spitzer_finite_recursion hnt j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkj : k ≤ j := (Finset.mem_Icc.mp hk).2
      have hexp : k - 1 + (j - k) = j - 1 := by omega
      calc pTail p k * qSurv p (j - k) * s ^ (j - 1)
          = pTail p k * qSurv p (j - k) * (s ^ (k - 1) * s ^ (j - k)) := by rw [← pow_add, hexp]
        _ = (pTail p k * s ^ (k - 1)) * (qSurv p (j - k) * s ^ (j - k)) := by ring
    rw [hstep1]
    -- Swap sums and extend inner sum to `Finset.range (n + 1)`:
    have hswap : ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j, (pTail p k * s ^ (k - 1)) * (qSurv p (j - k) * s ^ (j - k)) =
        ∑ k ∈ Finset.Icc 1 n, (pTail p k * s ^ (k - 1)) * ∑ m ∈ Finset.range (n - k + 1), qSurv p m * s ^ m := by
      have h1 : ∀ j ∈ Finset.Icc 1 n,
          ∑ k ∈ Finset.Icc 1 j, (pTail p k * s ^ (k - 1)) * (qSurv p (j - k) * s ^ (j - k)) =
          ∑ k ∈ Finset.Icc 1 n, if k ≤ j then (pTail p k * s ^ (k - 1)) * (qSurv p (j - k) * s ^ (j - k)) else 0 := by
        intro j hj; rw [← Finset.sum_filter]
        congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
        have hjn := (Finset.mem_Icc.mp hj).2; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn := (Finset.mem_Icc.mp hk).2
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ hEq; simp only [Finset.mem_filter] at hj₁ hj₂; omega
      · intro m hm; simp only [Finset.mem_range] at hm
        exact ⟨k + m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk).1; omega, by omega⟩, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hswap, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkn := (Finset.mem_Icc.mp hk).2
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (bernProb_nonneg hp0.le hp1.le k _) (pow_nonneg hs _))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
      (fun m _ _ => mul_nonneg (bernProb_nonneg hp0.le hp1.le m _) (pow_nonneg hs m))
  -- Integrate `d/dt [log(Q t) - ∑_{k=1}^n (pTail k / k) t^k] ≤ 0` on `[0, s]` for `s = 1 - 1 / (n + 1)`:
  set s₀ : ℝ := 1 - 1 / ((n : ℝ) + 1)
  have hs₀_nn : 0 ≤ s₀ := by
    dsimp only [s₀]; have : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith); linarith only [this]
  have hs₀_lt1 : s₀ < 1 := by
    dsimp only [s₀]
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith only [hpos]
  have hlogQ_le : Real.log (Q s₀) ≤ ∑ k ∈ Finset.Icc 1 n, (pTail p k / (k : ℝ)) * s₀ ^ k := by
    let φ : ℝ → ℝ := fun t => Real.log (Q t) - ∑ k ∈ Finset.Icc 1 n, (pTail p k / (k : ℝ)) * t ^ k
    have hφ_d : ∀ t ∈ Set.Icc (0 : ℝ) s₀,
        HasDerivAt φ ((∑ j ∈ Finset.Icc 1 n, (j : ℝ) * qSurv p j * t ^ (j - 1)) / Q t -
          ∑ k ∈ Finset.Icc 1 n, pTail p k * t ^ (k - 1)) t := by
      intro t ht
      have hQt : 0 < Q t := lt_of_lt_of_le zero_lt_one (hQ_pos t ht.1)
      have d1 := (hQ_deriv t).log hQt.ne'
      have d2 : HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.Icc 1 n, (pTail p k / (k : ℝ)) * x ^ k)
          (∑ k ∈ Finset.Icc 1 n, pTail p k * t ^ (k - 1)) t := by
        have := HasDerivAt.fun_sum (u := Finset.Icc 1 n) (A := fun k x => (pTail p k / (k : ℝ)) * x ^ k)
          (fun k _ => (hasDerivAt_pow k t).const_mul (pTail p k / (k : ℝ)))
        convert this using 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_pos : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1).ne'
        field_simp [hk_pos]
      exact d1.sub d2
    have hanti : AntitoneOn φ (Set.Icc 0 s₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s₀)
      · exact fun t ht => (hφ_d t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hφ_d t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc 0 s₀ := interior_subset ht
        rw [(hφ_d t ht').deriv]
        have hQt : 0 < Q t := lt_of_lt_of_le zero_lt_one (hQ_pos t ht'.1)
        have hle := (div_le_iff₀ hQt).mpr (hQ_ineq t ht'.1)
        linarith only [hle]
    have h0 := hanti ⟨le_rfl, hs₀_nn⟩ ⟨hs₀_nn, le_rfl⟩ hs₀_nn
    have hφ0 : φ 0 = 0 := by
      dsimp only [φ, Q]
      have hQ0 : ∑ j ∈ Finset.range (n + 1), qSurv p j * (0 : ℝ) ^ j = 1 := by
        rw [Finset.sum_range_succ', pow_zero, qSurv_zero, mul_one]
        have hz : ∑ j ∈ Finset.range n, qSurv p (j + 1) * (0 : ℝ) ^ (j + 1) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp
        rw [hz, zero_add]
      have hs0 : ∑ k ∈ Finset.Icc 1 n, (pTail p k / (k : ℝ)) * (0 : ℝ) ^ k = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          rw [zero_pow (by omega), mul_zero]
      rw [hQ0, Real.log_one, hs0, sub_zero]
    rw [hφ0] at h0; dsimp only [φ] at h0; linarith only [h0]
  -- Bound `∑_{k=1}^n s₀^k / k ≤ -log(1 - s₀)`:
  have hlog_series : ∑ k ∈ Finset.Icc 1 n, s₀ ^ k / (k : ℝ) ≤ -Real.log (1 - s₀) := by
    let ψ : ℝ → ℝ := fun t => (∑ k ∈ Finset.Icc 1 n, t ^ k / (k : ℝ)) + Real.log (1 - t)
    have hψ_d : ∀ t ∈ Set.Icc (0 : ℝ) s₀,
        HasDerivAt ψ ((∑ k ∈ Finset.Icc 1 n, t ^ (k - 1)) - 1 / (1 - t)) t := by
      intro t ht
      have h1t : 0 < 1 - t := by linarith only [ht.2, hs₀_lt1]
      have d1 : HasDerivAt (fun x : ℝ => ∑ k ∈ Finset.Icc 1 n, x ^ k / (k : ℝ))
          (∑ k ∈ Finset.Icc 1 n, t ^ (k - 1)) t := by
        have := HasDerivAt.fun_sum (u := Finset.Icc 1 n) (A := fun k x => x ^ k / (k : ℝ))
          (fun k _ => (hasDerivAt_pow k t).div_const (k : ℝ))
        convert this using 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_pos : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1).ne'
        field_simp [hk_pos]
      have d2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 / (1 - t))) t := by
        have := ((hasDerivAt_id' t).const_sub 1).log h1t.ne'; convert this using 1; ring
      have dadd := d1.add d2; convert dadd using 1
    have hanti : AntitoneOn ψ (Set.Icc 0 s₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 s₀)
      · exact fun t ht => (hψ_d t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hψ_d t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Icc 0 s₀ := interior_subset ht
        rw [(hψ_d t ht').deriv]
        have h1t : 0 < 1 - t := by linarith only [ht'.2, hs₀_lt1]
        have hgeom : (∑ k ∈ Finset.Icc 1 n, t ^ (k - 1)) * (1 - t) = 1 - t ^ n := by
          have hbij : ∑ k ∈ Finset.Icc 1 n, t ^ (k - 1) = ∑ j ∈ Finset.range n, t ^ j :=
            Finset.sum_bij (fun k _ => k - 1) (fun k hk => by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
              (fun k₁ hk₁ k₂ hk₂ hEq => by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
              (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
              (fun _ _ => rfl)
          rw [hbij]; linarith [geom_sum_mul t n]
        have hle : ∑ k ∈ Finset.Icc 1 n, t ^ (k - 1) ≤ 1 / (1 - t) := by
          rw [le_div_iff₀ h1t, hgeom]; have : 0 ≤ t ^ n := pow_nonneg ht'.1 n; linarith only [this]
        linarith only [hle]
    have h0 := hanti ⟨le_rfl, hs₀_nn⟩ ⟨hs₀_nn, le_rfl⟩ hs₀_nn
    have hψ0 : ψ 0 = 0 := by
      dsimp only [ψ]
      have hs0 : ∑ k ∈ Finset.Icc 1 n, (0 : ℝ) ^ k / (k : ℝ) = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega), zero_div]
      rw [hs0, sub_zero, Real.log_one, add_zero]
    rw [hψ0] at h0; dsimp only [ψ] at h0; linarith only [h0]
  -- Plug `pTail p k ≤ 1/2 + B / √k` into `hlogQ_le`:
  have hQ_upper : Q s₀ ≤ Real.exp (3 * B) * Real.sqrt ((n : ℝ) + 1) := by
    have hsum_ub : ∑ k ∈ Finset.Icc 1 n, (pTail p k / (k : ℝ)) * s₀ ^ k ≤
        3 * B + (1 / 2) * (-Real.log (1 - s₀)) := by
      have hpt : ∀ k ∈ Finset.Icc 1 n,
          (pTail p k / (k : ℝ)) * s₀ ^ k ≤
            (1 / 2) * (s₀ ^ k / (k : ℝ)) + B * (1 / ((k : ℝ) * Real.sqrt (k : ℝ))) := by
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
        have hp_le : pTail p k ≤ 1 / 2 + B / Real.sqrt (k : ℝ) := by linarith only [(abs_le.mp (hB k hk1)).2]
        have hs_le1 : s₀ ^ k ≤ 1 := pow_le_one₀ hs₀_nn hs₀_lt1.le
        calc (pTail p k / (k : ℝ)) * s₀ ^ k
            ≤ ((1 / 2 + B / Real.sqrt (k : ℝ)) / (k : ℝ)) * s₀ ^ k :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp_le hk_pos.le) (pow_nonneg hs₀_nn k)
          _ = (1 / 2) * (s₀ ^ k / (k : ℝ)) + B * (1 / ((k : ℝ) * Real.sqrt (k : ℝ))) * s₀ ^ k := by ring
          _ ≤ (1 / 2) * (s₀ ^ k / (k : ℝ)) + B * (1 / ((k : ℝ) * Real.sqrt (k : ℝ))) * 1 := by
              have : 0 ≤ B * (1 / ((k : ℝ) * Real.sqrt (k : ℝ))) := by positivity
              nlinarith only [this, hs_le1]
          _ = _ := by ring
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      have h3 := hsum_32 n
      nlinarith only [hsum, hlog_series, h3, hB_pos]
    have h1ms : 1 - s₀ = 1 / ((n : ℝ) + 1) := by dsimp only [s₀]; ring
    have hexp_eq : Real.exp (3 * B + (1 / 2) * (-Real.log (1 - s₀))) =
        Real.exp (3 * B) * Real.sqrt ((n : ℝ) + 1) := by
      have hlog_inv : -Real.log (1 - s₀) = Real.log ((n : ℝ) + 1) := by
        rw [h1ms, Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, neg_neg]
      rw [hlog_inv, Real.exp_add, show (1 / 2 : ℝ) * Real.log ((n : ℝ) + 1) = Real.log ((n : ℝ) + 1) / 2 by ring,
        ← Real.log_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), Real.exp_log (Real.sqrt_pos.mpr (by positivity))]
    rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (hQ_pos s₀ hs₀_nn)), ← hexp_eq]
    exact Real.exp_le_exp.mpr (le_trans hlogQ_le hsum_ub)
  -- Lower bound `Q s₀ ≥ qSurv p n * ((n + 1) / e)`:
  have hQ_lower : qSurv p n * (((n : ℝ) + 1) / Real.exp 1) ≤ Q s₀ := by
    have h1 : qSurv p n * ∑ j ∈ Finset.range (n + 1), s₀ ^ j ≤ Q s₀ := by
      dsimp only [Q]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hq_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (pow_nonneg hs₀_nn j)
    -- `∑_{j=0}^n s₀^j = (1 - s₀^(n+1)) / (1 - s₀) = (n + 1) * (1 - (1 - 1/(n+1))^(n+1))`:
    -- Even simpler: `s₀^j ≥ s₀^n` for `j ≤ n`, and `s₀^n = (1 - 1/(n+1))^n ≥ exp(-1)` (since `1 + 1/n ≤ exp(1/n) ⇒ (1 + 1/n)^(-n) ≥ exp(-1)`)!
    have hs₀_pow : Real.exp (-1) ≤ s₀ ^ n := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have h1 : s₀ = 1 / (1 + 1 / (n : ℝ)) := by
        dsimp only [s₀]; field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
      have h2 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
        have hle := Real.add_one_le_exp (1 / (n : ℝ))
        have hpow := pow_le_pow_left₀ (by positivity) (by linarith only [hle] : 1 + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ))) n
        rwa [← Real.exp_nat_mul, mul_one_div_cancel hn_pos.ne'] at hpow
      rw [h1, one_div, inv_pow, Real.exp_neg]
      exact inv_anti₀ (by positivity) h2
    have hsum_ge : ((n : ℝ) + 1) / Real.exp 1 ≤ ∑ j ∈ Finset.range (n + 1), s₀ ^ j := by
      calc ((n : ℝ) + 1) / Real.exp 1
          = ((n + 1 : ℕ) : ℝ) * Real.exp (-1) := by rw [Real.exp_neg, div_eq_mul_inv]; push_cast; rfl
        _ ≤ ((n + 1 : ℕ) : ℝ) * s₀ ^ n := mul_le_mul_of_nonneg_left hs₀_pow (by positivity)
        _ = ∑ _j ∈ Finset.range (n + 1), s₀ ^ n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range (n + 1), s₀ ^ j := Finset.sum_le_sum fun j hj =>
            pow_le_pow_of_le_one hs₀_nn hs₀_lt1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    exact le_trans (mul_le_mul_of_nonneg_left hsum_ge (bernProb_nonneg hp0.le hp1.le n _)) h1
  -- Conclude `qSurv p n ≤ exp(3 B + 1) / √(n + 1) ≤ exp(3 B + 1) / √n`:
  have hcomb : qSurv p n * (((n : ℝ) + 1) / Real.exp 1) ≤ Real.exp (3 * B) * Real.sqrt ((n : ℝ) + 1) :=
    le_trans hQ_lower hQ_upper
  have hrt_n1 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hrt_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hdiv : qSurv p n ≤ Real.exp (3 * B + 1) / Real.sqrt ((n : ℝ) + 1) := by
    rw [le_div_iff₀ hrt_n1, Real.exp_add]
    have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos 1).le
    rw [mul_assoc, div_mul_cancel₀ _ (Real.exp_pos 1).ne'] at hmul
    have hrhs_eq : Real.exp (3 * B) * Real.sqrt ((n : ℝ) + 1) * Real.exp 1 =
        (Real.exp (3 * B) * Real.exp 1) * Real.sqrt ((n : ℝ) + 1) := by ring
    rw [hrhs_eq] at hmul
    have hlhs_eq : qSurv p n * ((n : ℝ) + 1) = (qSurv p n * Real.sqrt ((n : ℝ) + 1)) * Real.sqrt ((n : ℝ) + 1) := by
      rw [mul_assoc, hsq]
    rw [hlhs_eq] at hmul
    exact le_of_mul_le_mul_right hmul hrt_n1
  exact le_trans hdiv (div_le_div_of_nonneg_left (Real.exp_pos _).le hrt_n (Real.sqrt_le_sqrt (by linarith)))

/-- If `WalkNoTies p` and `0 < p`, then `WalkNoTies (1 - p)`. -/
private theorem walkNoTies_one_sub {p : ℝ} (hp0 : 0 < p) (hnt : WalkNoTies p) :
    WalkNoTies (1 - p) := by
  intro k r hk heq
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr_le : r ≤ k := by
    have hlt : (r : ℝ) < (k : ℝ) := by nlinarith only [heq, hp0, hk_pos]
    exact_mod_cast hlt.le
  have hsub : ((k - r : ℕ) : ℝ) = (k : ℝ) * p := by
    rw [Nat.cast_sub hr_le, heq]; ring
  exact hnt k (k - r) hk hsub

/-- Strict descending ladder condition for a word `u : Fin m → Bool`. -/
private def isStrictDescLadder (p : ℝ) {m : ℕ} (u : Fin m → Bool) : Prop :=
  ∀ j : ℕ, j < m → walkVal p m u < walkVal p j u

/-- Probability that `u : Fin m → Bool` is a strict descending ladder epoch landing in `[-Δ, 0]`. -/
private noncomputable def descLadderProb (p : ℝ) (m : ℕ) (Δ : ℝ) : ℝ :=
  bernProb p m (fun u => isStrictDescLadder p u ∧ -Δ ≤ walkVal p m u)

/-- Unique minimum epoch `m` of `j ↦ walkVal p j w` on `{0, …, n}`. -/
private def wordIsUniqueMin (p : ℝ) {n : ℕ} (w : Fin n → Bool) (m : ℕ) : Prop :=
  m ≤ n ∧ ∀ j : ℕ, j ≤ n → j ≠ m → walkVal p m w < walkVal p j w

/-- Exact first-minimum decomposition of the shifted barrier survival probability `qShift p n Δ`. -/
private theorem qShift_eq_sum_descLadder {p : ℝ} (hnt : WalkNoTies p) (n : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    qShift p n Δ = ∑ m ∈ Finset.range (n + 1), descLadderProb p m Δ * qSurv p (n - m) := by
  -- 1. Every `w : Fin n → Bool` has a unique minimum epoch `m ∈ Finset.range (n + 1)`:
  have hne_val : ∀ (w : Fin n → Bool) {j₁ j₂ : ℕ}, j₁ ≤ n → j₂ ≤ n → j₁ ≠ j₂ →
      walkVal p j₁ w ≠ walkVal p j₂ w := by
    intro w j₁ j₂ h1 h2 hne heq
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this h2 h1 hne.symm heq.symm (by omega)
    have hpref_le : prefixOddCount j₁ w ≤ prefixOddCount j₂ w := by
      unfold prefixOddCount
      exact Finset.card_le_card fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ⟨by omega, hi.2⟩
    have hdiff : ((prefixOddCount j₂ w - prefixOddCount j₁ w : ℕ) : ℝ) = ((j₂ - j₁ : ℕ) : ℝ) * p := by
      rw [Nat.cast_sub hpref_le, Nat.cast_sub (by omega : j₁ ≤ j₂)]
      unfold walkVal at heq; linarith only [heq]
    exact hnt (j₂ - j₁) (prefixOddCount j₂ w - prefixOddCount j₁ w) (by omega) hdiff
  have hex_uniq : ∀ w : Fin n → Bool, ∃! m : ℕ, m ∈ Finset.range (n + 1) ∧ wordIsUniqueMin p w m := by
    intro w
    obtain ⟨m, hm_mem, hm_le⟩ := Finset.exists_min_image (Finset.range (n + 1)) (fun j => walkVal p j w)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
    refine ⟨m, ⟨hm_mem, hmn, fun j hj hne =>
      lt_of_le_of_ne (hm_le j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) (hne_val w hmn hj hne.symm)⟩, ?_⟩
    rintro m' ⟨_, hm'n, hm'⟩
    by_contra hne
    have h1 := hm' m hmn (Ne.symm hne)
    have h2 := hm_le m' (Finset.mem_range.mpr (Nat.lt_succ_of_le hm'n))
    linarith only [h1, h2]
  -- 2. Partition `qShift p n Δ` by the unique minimum epoch `m`:
  have hpart : qShift p n Δ =
      ∑ m ∈ Finset.range (n + 1), bernProb p n (fun w => wordIsUniqueMin p w m ∧ -Δ ≤ walkVal p m w) := by
    unfold qShift bernProb
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    obtain ⟨m₀, ⟨hm₀_mem, hm₀_min⟩, hm₀_uniq⟩ := hex_uniq w
    have hiff_surv : (∀ j ∈ Finset.Icc 1 n, -Δ ≤ walkVal p j w) ↔ -Δ ≤ walkVal p m₀ w := by
      constructor
      · intro h
        rcases Nat.eq_zero_or_pos m₀ with rfl | hm₀_pos
        · unfold walkVal; rw [prefixOddCount_zero]; simp [hΔ]
        · exact h m₀ (Finset.mem_Icc.mpr ⟨hm₀_pos, hm₀_min.1⟩)
      · intro h j hj
        have hjn := (Finset.mem_Icc.mp hj).2
        by_cases hjm : j = m₀
        · rwa [hjm]
        · exact le_trans h (le_of_lt (hm₀_min.2 j hjn hjm))
    have hsum_m : (∑ m ∈ Finset.range (n + 1),
        @ite ℝ (wordIsUniqueMin p w m ∧ -Δ ≤ walkVal p m w) (Classical.propDecidable _) (bernWeight p w) 0) =
        @ite ℝ (-Δ ≤ walkVal p m₀ w) (Classical.propDecidable _) (bernWeight p w) 0 := by
      rw [Finset.sum_eq_single m₀]
      · by_cases hΔm : -Δ ≤ walkVal p m₀ w
        · simp only [hm₀_min, hΔm, and_self, ↓reduceIte]
        · simp only [hm₀_min, hΔm, and_false, ↓reduceIte]
      · intro m hm hne
        have hnot : ¬ (wordIsUniqueMin p w m ∧ -Δ ≤ walkVal p m w) := fun h => hne (hm₀_uniq m ⟨hm, h.1⟩)
        simp only [hnot, ↓reduceIte]
      · intro hnot; exact absurd hm₀_mem hnot
    rw [hsum_m]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff_surv.mp h1) h2
    · exact absurd (hiff_surv.mpr h2) h1
    · rfl
  rw [hpart]
  -- 3. Factor each summand `m ≤ n` via direct prefix/suffix split:
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  let splitM : (Fin n → Bool) ≃ (Fin m → Bool) × (Fin (n - m) → Bool) :=
    { toFun := fun w => (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩, fun j => w ⟨m + j.val, by omega⟩)
      invFun := fun uv k => if hk : k.val < m then uv.1 ⟨k.val, hk⟩ else uv.2 ⟨k.val - m, by omega⟩
      left_inv := fun w => by
        funext k; dsimp only; by_cases hk : k.val < m
        · simp only [hk, ↓reduceDIte]
        · simp only [hk, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨u, v⟩ => by
        ext i
        · dsimp only; simp only [i.isLt, ↓reduceDIte]
        · dsimp only; have h1 : ¬ (m + i.val < m) := by omega
          simp only [h1, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
  have hpref : ∀ (w : Fin n → Bool) (j : ℕ), j ≤ m → prefixOddCount j (splitM w).1 = prefixOddCount j w := by
    intro w j hjm
    unfold prefixOddCount splitM
    refine Finset.card_bij (fun (i : Fin m) _ => (⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ : Fin n)) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg (Fin.val (n := n)) hEq)
    · intro l hl
      rcases (Finset.mem_filter.mp hl).2 with ⟨hlj, htrue⟩
      exact ⟨⟨l.val, lt_of_lt_of_le hlj hjm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlj, htrue⟩, Fin.ext rfl⟩
  have hsuff : ∀ (w : Fin n → Bool) (t : ℕ), t ≤ n - m →
      prefixOddCount m w + prefixOddCount t (splitM w).2 = prefixOddCount (m + t) w := by
    intro w t htm
    unfold prefixOddCount splitM
    let A := (Finset.univ : Finset (Fin n)).filter (fun i => i.val < m ∧ w i = true)
    let B := (Finset.univ : Finset (Fin n)).filter (fun i => m ≤ i.val ∧ i.val < m + t ∧ w i = true)
    have hB : ((Finset.univ : Finset (Fin (n - m))).filter
        (fun i => i.val < t ∧ w ⟨m + i.val, by omega⟩ = true)).card = B.card := by
      refine Finset.card_bij (fun (i : Fin (n - m)) _ => (⟨m + i.val, by omega⟩ : Fin n)) ?_ ?_ ?_
      · intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨hlt, htrue⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, htrue⟩
      · intro i₁ _ i₂ _ hEq
        have hv : m + i₁.val = m + i₂.val := congrArg Fin.val hEq
        exact Fin.ext (by omega)
      · intro l hl
        rcases (Finset.mem_filter.mp hl).2 with ⟨hml, hlmt, htrue⟩
        refine ⟨⟨l.val - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩,
          Fin.ext (by dsimp; omega)⟩
        have hfin : (⟨m + (l.val - m), by omega⟩ : Fin n) = l := Fin.ext (by dsimp; omega)
        rwa [hfin]
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun l h1 h2 => by
      simp only [A, B, Finset.mem_filter] at h1 h2; omega
    have hunion : A ∪ B = (Finset.univ : Finset (Fin n)).filter (fun l => l.val < m + t ∧ w l = true) := by
      ext l; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨_, h1, h2⟩) <;> exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hlm : l.val < m
        · left; exact ⟨hlm, h2⟩
        · right; exact ⟨by omega, h1, h2⟩
    change A.card + ((Finset.univ : Finset (Fin (n - m))).filter
        (fun i => i.val < t ∧ w ⟨m + i.val, by omega⟩ = true)).card =
      ((Finset.univ : Finset (Fin n)).filter (fun l => l.val < m + t ∧ w l = true)).card
    rw [hB, ← Finset.card_union_of_disjoint hdisj, hunion]
  have hwt : ∀ w : Fin n → Bool, bernWeight p w = bernWeight p (splitM w).1 * bernWeight p (splitM w).2 := by
    intro w
    have h1 := hpref w m le_rfl; rw [prefixOddCount_self] at h1
    have h2 := hsuff w (n - m) le_rfl
    rw [Nat.add_sub_of_le hmn, prefixOddCount_self, prefixOddCount_self, ← h1] at h2
    have hl1 := wordOddCount_le (splitM w).1; have hl2 := wordOddCount_le (splitM w).2
    have hsub : n - wordOddCount w = (m - wordOddCount (splitM w).1) + ((n - m) - wordOddCount (splitM w).2) := by omega
    unfold bernWeight; rw [hsub, ← h2, pow_add, pow_add]; ring
  have hiff : ∀ w : Fin n → Bool,
      (wordIsUniqueMin p w m ∧ -Δ ≤ walkVal p m w) ↔
        (isStrictDescLadder p (splitM w).1 ∧ -Δ ≤ walkVal p m (splitM w).1) ∧ stayPos p (splitM w).2 := by
    intro w
    have hwalk_m : walkVal p m (splitM w).1 = walkVal p m w := by unfold walkVal; rw [hpref w m le_rfl]
    constructor
    · rintro ⟨⟨_, hmin⟩, hΔm⟩
      refine ⟨⟨fun j hjm => ?_, by rwa [hwalk_m]⟩, fun t ht => ?_⟩
      · unfold walkVal; rw [hpref w m le_rfl, hpref w j hjm.le]
        exact hmin j (by omega) (by omega)
      · have ht1 := (Finset.mem_Icc.mp ht).1; have htn := (Finset.mem_Icc.mp ht).2
        have hlt := hmin (m + t) (by omega) (by omega)
        have hadd := hsuff w t htn
        have haddR : (prefixOddCount m w : ℝ) + (prefixOddCount t (splitM w).2 : ℝ) =
            (prefixOddCount (m + t) w : ℝ) := by exact_mod_cast hadd
        unfold walkVal at hlt ⊢; push_cast at hlt; linarith only [hlt, haddR]
    · rintro ⟨⟨hlad, hΔm⟩, hpos⟩
      refine ⟨⟨hmn, fun j hj hne => ?_⟩, by rwa [← hwalk_m]⟩
      by_cases hjm : j < m
      · have h1 := hlad j hjm; unfold walkVal at h1 ⊢; rwa [hpref w m le_rfl, hpref w j hjm.le] at h1
      · have hgt : m < j := by omega
        have ht := hpos (j - m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hadd := hsuff w (j - m) (by omega)
        rw [Nat.add_sub_of_le (by omega : m ≤ j)] at hadd
        have haddR : (prefixOddCount m w : ℝ) + (prefixOddCount (j - m) (splitM w).2 : ℝ) =
            (prefixOddCount j w : ℝ) := by exact_mod_cast hadd
        have hsubR : ((j - m : ℕ) : ℝ) = (j : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
        unfold walkVal at ht ⊢; rw [hsubR] at ht; linarith only [ht, haddR]
  unfold descLadderProb qSurv bernProb
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Finset.sum_bij (fun w _ => splitM w) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ hEq => splitM.injective hEq)
    (fun uv _ => ⟨splitM.symm uv, Finset.mem_univ _, splitM.apply_symm_apply uv⟩) ?_
  intro w _
  classical
  have hiffw := hiff w
  dsimp only
  split_ifs <;> first | exact hwt w | (simp; done) | tauto

/-- Escape-step renewal bound on the total descending-ladder probability in `[-Δ, 0]`:
`∑_{m=0}^n descLadderProb p m Δ ≤ (Δ + 1) * (K / (1 - p)^K)` where `K = ⌈1/p⌉₊ + 1`. -/
private theorem sum_descLadderProb_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∑ m ∈ Finset.range (n + 1), descLadderProb p m Δ ≤
      (Δ + 1) * (((⌈1 / p⌉₊ + 1 : ℕ) : ℝ) / (1 - p) ^ (⌈1 / p⌉₊ + 1)) := by
  have h1p : 0 < 1 - p := by linarith only [hp1]
  set K : ℕ := ⌈1 / p⌉₊ + 1
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hKp_gt1 : 1 < (K : ℝ) * p := by
    have hceil : 1 / p ≤ (⌈1 / p⌉₊ : ℝ) := Nat.le_ceil _
    have hK_gt : 1 / p < (K : ℝ) := by dsimp only [K]; push_cast; linarith only [hceil]
    have := mul_lt_mul_of_pos_right hK_gt hp0
    rwa [div_mul_cancel₀ _ hp0.ne'] at this
  -- 1. For any unit band `[-(r + 1), -r]`, total descending-ladder probability is `≤ K / (1 - p)^K`:
  have hband : ∀ r : ℕ,
      ∑ m ∈ Finset.range (n + 1),
        bernProb p m (fun u => isStrictDescLadder p u ∧ -((r : ℝ) + 1) ≤ walkVal p m u ∧ walkVal p m u ≤ -(r : ℝ)) ≤
      (K : ℝ) / (1 - p) ^ K := by
    intro r
    classical
    let bandE : ∀ m : ℕ, (Fin m → Bool) → Prop :=
      fun m u => isStrictDescLadder p u ∧ -((r : ℝ) + 1) ≤ walkVal p m u ∧ walkVal p m u ≤ -(r : ℝ)
    let Esc : ℕ → (Fin (n + K) → Bool) → Prop := fun m w =>
      ∃ hmn : m ≤ n, bandE m (fun i : Fin m => w ⟨i.val, by omega⟩) ∧
      ∀ i : Fin K, w ⟨m + i.val, by omega⟩ = false
    -- Factorization `bernProb p (n + K) (Esc m) = bernProb p m (bandE m) * (1 - p)^K`:
    have hfac : ∀ m ∈ Finset.range (n + 1),
        bernProb p (n + K) (Esc m) = bernProb p m (bandE m) * (1 - p) ^ K := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      let split3 : (Fin (n + K) → Bool) ≃ (Fin m → Bool) × ((Fin K → Bool) × (Fin (n - m) → Bool)) :=
        { toFun := fun w =>
            (fun i => w ⟨i.val, by omega⟩,
              (fun j => w ⟨m + j.val, by omega⟩, fun l => w ⟨m + K + l.val, by omega⟩))
          invFun := fun uvw i =>
            if h1 : i.val < m then uvw.1 ⟨i.val, h1⟩
            else if h2 : i.val < m + K then uvw.2.1 ⟨i.val - m, by omega⟩
            else uvw.2.2 ⟨i.val - (m + K), by omega⟩
          left_inv := fun w => by
            funext i; dsimp only
            by_cases h1 : i.val < m
            · simp only [h1, ↓reduceDIte]
            · simp only [h1, ↓reduceDIte]
              by_cases h2 : i.val < m + K
              · simp only [h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
              · simp only [h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
          right_inv := fun ⟨u, v, z⟩ => by
            ext i
            · dsimp only; simp only [i.isLt, ↓reduceDIte]
            · dsimp only
              have ha : ¬ (m + i.val < m) := by omega
              have hb : m + i.val < m + K := by omega
              simp only [ha, hb, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
            · dsimp only
              have ha : ¬ (m + K + i.val < m) := by omega
              have hb : ¬ (m + K + i.val < m + K) := by omega
              simp only [ha, hb, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
      have hwt : ∀ w : Fin (n + K) → Bool,
          bernWeight p w = bernWeight p (split3 w).1 * (bernWeight p (split3 w).2.1 * bernWeight p (split3 w).2.2) := by
        intro w
        have htot : wordOddCount w =
            wordOddCount (split3 w).1 + (wordOddCount (split3 w).2.1 + wordOddCount (split3 w).2.2) := by
          unfold wordOddCount split3
          let A := (Finset.univ : Finset (Fin (n + K))).filter (fun i => i.val < m ∧ w i = true)
          let B := (Finset.univ : Finset (Fin (n + K))).filter (fun i => m ≤ i.val ∧ i.val < m + K ∧ w i = true)
          let C := (Finset.univ : Finset (Fin (n + K))).filter (fun i => m + K ≤ i.val ∧ w i = true)
          have hA : ((Finset.univ : Finset (Fin m)).filter (fun i => w ⟨i.val, by omega⟩ = true)).card = A.card := by
            refine Finset.card_bij (fun (i : Fin m) _ => (⟨i.val, by omega⟩ : Fin (n + K))) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, (Finset.mem_filter.mp hi).2⟩
            · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg (Fin.val (n := n + K)) hEq)
            · intro l hl; rcases (Finset.mem_filter.mp hl).2 with ⟨h1, h2⟩
              exact ⟨⟨l.val, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, Fin.ext rfl⟩
          have hB : ((Finset.univ : Finset (Fin K)).filter (fun j => w ⟨m + j.val, by omega⟩ = true)).card = B.card := by
            refine Finset.card_bij (fun (j : Fin K) _ => (⟨m + j.val, by omega⟩ : Fin (n + K))) ?_ ?_ ?_
            · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, (Finset.mem_filter.mp hj).2⟩
            · intro j₁ _ j₂ _ hEq; have hv : m + j₁.val = m + j₂.val := congrArg (Fin.val (n := n + K)) hEq; exact Fin.ext (by omega)
            · intro l hl; rcases (Finset.mem_filter.mp hl).2 with ⟨h1, h2, h3⟩
              refine ⟨⟨l.val - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
              have hfin : (⟨m + (l.val - m), by omega⟩ : Fin (n + K)) = l := Fin.ext (by dsimp; omega)
              rwa [hfin]
          have hC : ((Finset.univ : Finset (Fin (n - m))).filter (fun l => w ⟨m + K + l.val, by omega⟩ = true)).card = C.card := by
            refine Finset.card_bij (fun (l : Fin (n - m)) _ => (⟨m + K + l.val, by omega⟩ : Fin (n + K))) ?_ ?_ ?_
            · intro l hl; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, (Finset.mem_filter.mp hl).2⟩
            · intro l₁ _ l₂ _ hEq; have hv : m + K + l₁.val = m + K + l₂.val := congrArg (Fin.val (n := n + K)) hEq; exact Fin.ext (by omega)
            · intro l hl; rcases (Finset.mem_filter.mp hl).2 with ⟨h1, h2⟩
              refine ⟨⟨l.val - (m + K), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
              have hfin : (⟨m + K + (l.val - (m + K)), by omega⟩ : Fin (n + K)) = l := Fin.ext (by dsimp; omega)
              rwa [hfin]
          have hBC : Disjoint B C := Finset.disjoint_left.mpr fun l h1 h2 => by simp only [B, C, Finset.mem_filter] at h1 h2; omega
          have hABC : Disjoint A (B ∪ C) := Finset.disjoint_left.mpr fun l h1 h2 => by
            simp only [A, B, C, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
          have hunion : A ∪ (B ∪ C) = (Finset.univ : Finset (Fin (n + K))).filter (fun i => w i = true) := by
            ext l; simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro (⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩) <;> exact h
            · intro h
              by_cases h1 : l.val < m
              · exact Or.inl ⟨h1, h⟩
              · by_cases h2 : l.val < m + K
                · exact Or.inr (Or.inl ⟨by omega, h2, h⟩)
                · exact Or.inr (Or.inr ⟨by omega, h⟩)
          change ((Finset.univ : Finset (Fin (n + K))).filter (fun i => w i = true)).card =
            ((Finset.univ : Finset (Fin m)).filter (fun i => w ⟨i.val, by omega⟩ = true)).card +
            (((Finset.univ : Finset (Fin K)).filter (fun j => w ⟨m + j.val, by omega⟩ = true)).card +
             ((Finset.univ : Finset (Fin (n - m))).filter (fun l => w ⟨m + K + l.val, by omega⟩ = true)).card)
          rw [hA, hB, hC, ← Finset.card_union_of_disjoint hBC, ← Finset.card_union_of_disjoint hABC, hunion]
        have hl1 := wordOddCount_le (split3 w).1
        have hl2 := wordOddCount_le (split3 w).2.1
        have hl3 := wordOddCount_le (split3 w).2.2
        have hsub : n + K - wordOddCount w =
            (m - wordOddCount (split3 w).1) + ((K - wordOddCount (split3 w).2.1) + ((n - m) - wordOddCount (split3 w).2.2)) := by
          omega
        unfold bernWeight; rw [hsub, htot, pow_add, pow_add, pow_add, pow_add]; ring
      have hallF : bernProb p K (fun v => ∀ i : Fin K, v i = false) = (1 - p) ^ K := by
        unfold bernProb
        rw [Finset.sum_eq_single (fun _ : Fin K => false)]
        · have h0 : wordOddCount (fun _ : Fin K => false) = 0 := by unfold wordOddCount; simp
          split_ifs with htr
          · unfold bernWeight; rw [h0, Nat.sub_zero, pow_zero, one_mul]
          · exact absurd (fun _ => rfl) htr
        · intro v _ hne
          split_ifs with htr
          · exact absurd (funext htr) hne
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← mul_one (bernProb p m (bandE m) * (1 - p) ^ K), mul_assoc, ← hallF, ← bernProb_univ_eq_one p (n - m)]
      have hrhs_prod : bernProb p m (bandE m) *
            (bernProb p K (fun v => ∀ i : Fin K, v i = false) * bernProb p (n - m) (fun _ => True)) =
          ∑ uvw : (Fin m → Bool) × ((Fin K → Bool) × (Fin (n - m) → Bool)),
            (@ite ℝ (bandE m uvw.1) (Classical.propDecidable _) (bernWeight p uvw.1) 0) *
            ((@ite ℝ (∀ i : Fin K, uvw.2.1 i = false) (Classical.propDecidable _) (bernWeight p uvw.2.1) 0) *
              bernWeight p uvw.2.2) := by
        unfold bernProb
        simp only [↓reduceIte]
        rw [Fintype.sum_prod_type (γ := ℝ)]
        simp_rw [Fintype.sum_prod_type (γ := ℝ)]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by split_ifs <;> rfl
      rw [hrhs_prod]
      unfold bernProb
      refine Finset.sum_bij (fun w _ => split3 w) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ hEq => split3.injective hEq)
        (fun uvw _ => ⟨split3.symm uvw, Finset.mem_univ _, split3.apply_symm_apply uvw⟩) ?_
      intro w _
      have h1 : Esc m w ↔ bandE m (split3 w).1 ∧ (∀ i : Fin K, (split3 w).2.1 i = false) :=
        ⟨fun ⟨_, hA, hB⟩ => ⟨hA, hB⟩, fun ⟨hA, hB⟩ => ⟨hmn, hA, hB⟩⟩
      split_ifs <;> first
        | exact hwt w
        | (simp; done)
        | exact absurd (h1.mp ‹_›).1 ‹_›
        | exact absurd (h1.mp ‹_›).2 ‹_›
        | exact absurd (h1.mpr ⟨‹_›, ‹_›⟩) ‹_›
    -- Pointwise multiplicity bound: for every `w : Fin (n + K) → Bool`, at most `K` epochs `m ≤ n` satisfy `Esc m w`:
    have hmult : ∀ w : Fin (n + K) → Bool,
        ((Finset.range (n + 1)).filter (fun m => Esc m w)).card ≤ K := by
      intro w
      set S := (Finset.range (n + 1)).filter (fun m => Esc m w)
      by_cases hne : S.Nonempty
      · set m₀ := S.min' hne
        have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hne
        have hm₀_esc : Esc m₀ w := (Finset.mem_filter.mp hm₀_mem).2
        have hm₀_le : m₀ ≤ n := hm₀_esc.1
        have hsub : S ⊆ Finset.Ico m₀ (m₀ + K) := by
          intro m hm
          have hge : m₀ ≤ m := Finset.min'_le S m hm
          have hm_esc : Esc m w := (Finset.mem_filter.mp hm).2
          refine Finset.mem_Ico.mpr ⟨hge, ?_⟩
          by_contra hlt_not
          have hm_ge : m₀ + K ≤ m := by omega
          have hm_le_n : m ≤ n := hm_esc.1
          -- Compare `walkVal p m w` against `walkVal p (m₀ + K) w = walkVal p m₀ w - K * p < -(r + 1)`:
          have hpref_w : ∀ (a : ℕ) (ha : a ≤ m),
              prefixOddCount a (fun i : Fin m => w ⟨i.val, by omega⟩) = prefixOddCount a w := by
            intro a ha; unfold prefixOddCount
            refine Finset.card_bij (fun (i : Fin m) _ => (⟨i.val, by omega⟩ : Fin (n + K))) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
            · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg (Fin.val (n := n + K)) hEq)
            · intro l hl; rcases (Finset.mem_filter.mp hl).2 with ⟨h1, h2⟩
              exact ⟨⟨l.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, Fin.ext rfl⟩
          have hpref_m₀ : prefixOddCount m₀ (fun i : Fin m₀ => w ⟨i.val, by omega⟩) = prefixOddCount m₀ w := by
            unfold prefixOddCount
            refine Finset.card_bij (fun (i : Fin m₀) _ => (⟨i.val, by omega⟩ : Fin (n + K))) ?_ ?_ ?_
            · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
            · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg (Fin.val (n := n + K)) hEq)
            · intro l hl; rcases (Finset.mem_filter.mp hl).2 with ⟨h1, h2⟩
              exact ⟨⟨l.val, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, Fin.ext rfl⟩
          have hno_odd : prefixOddCount (m₀ + K) w = prefixOddCount m₀ w := by
            unfold prefixOddCount; congr 1; ext l
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, htrue⟩
              refine ⟨?_, htrue⟩
              by_contra hge0
              have hidx : l.val - m₀ < K := by omega
              have hfalse := hm₀_esc.2.2 ⟨l.val - m₀, hidx⟩
              have hfin : (⟨m₀ + (l.val - m₀), by omega⟩ : Fin (n + K)) = l := Fin.ext (by dsimp; omega)
              rw [hfin] at hfalse; rw [hfalse] at htrue; exact Bool.noConfusion htrue
            · rintro ⟨hlt, htrue⟩; exact ⟨by omega, htrue⟩
          have hwalk_m₀K : walkVal p (m₀ + K) w < -((r : ℝ) + 1) := by
            have hle_r := hm₀_esc.2.1.2.2
            unfold walkVal at hle_r ⊢; rw [hpref_m₀] at hle_r; rw [hno_odd]; push_cast
            linarith only [hle_r, hKp_gt1]
          have hwalk_m_ge := hm_esc.2.1.2.1
          unfold walkVal at hwalk_m_ge; rw [hpref_w m le_rfl] at hwalk_m_ge
          by_cases hmeq : m = m₀ + K
          · rw [hmeq] at hwalk_m_ge; unfold walkVal at hwalk_m₀K; linarith only [hwalk_m_ge, hwalk_m₀K]
          · have hlt_lad := hm_esc.2.1.1 (m₀ + K) (by omega)
            unfold walkVal at hlt_lad hwalk_m₀K
            rw [hpref_w m le_rfl, hpref_w (m₀ + K) hm_ge] at hlt_lad
            linarith only [hlt_lad, hwalk_m₀K, hwalk_m_ge]
        have hcard_ico : (Finset.Ico m₀ (m₀ + K)).card = K := by rw [Nat.card_Ico]; omega
        exact le_trans (Finset.card_le_card hsub) hcard_ico.le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le K
    -- Sum `hfac` over `m ∈ Finset.range (n + 1)` and divide by `(1 - p)^K`:
    have hmul_le : (∑ m ∈ Finset.range (n + 1), bernProb p m (bandE m)) * (1 - p) ^ K ≤ (K : ℝ) := by
      rw [Finset.sum_mul, ← Finset.sum_congr rfl hfac]
      unfold bernProb
      rw [Finset.sum_comm]
      calc ∑ w : Fin (n + K) → Bool,
              ∑ m ∈ Finset.range (n + 1), @ite ℝ (Esc m w) (Classical.propDecidable _) (bernWeight p w) 0
          = ∑ w : Fin (n + K) → Bool,
              (((Finset.range (n + 1)).filter (fun m => Esc m w)).card : ℝ) * bernWeight p w := by
            refine Finset.sum_congr rfl fun w _ => ?_
            have hcongr : (∑ m ∈ Finset.range (n + 1),
                @ite ℝ (Esc m w) (Classical.propDecidable _) (bernWeight p w) 0) =
                ∑ m ∈ Finset.range (n + 1), if Esc m w then bernWeight p w else 0 :=
              Finset.sum_congr rfl fun m _ => by split_ifs <;> rfl
            rw [hcongr, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ w : Fin (n + K) → Bool, (K : ℝ) * bernWeight p w := by
            refine Finset.sum_le_sum fun w _ =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast hmult w) (bernWeight_nonneg hp0.le hp1.le w)
        _ = (K : ℝ) * ∑ w : Fin (n + K) → Bool, bernWeight p w := (Finset.mul_sum _ _ _).symm
        _ = (K : ℝ) := by
            have h1 := bernProb_univ_eq_one p (n + K)
            unfold bernProb at h1; simp only [↓reduceIte] at h1; rw [h1, mul_one]
    exact (le_div_iff₀ (pow_pos h1p K)).mpr hmul_le
  -- 2. Cover `[-Δ, 0]` by `⌊Δ⌋₊ + 1` unit bands:
  have hcov : ∀ m : ℕ, descLadderProb p m Δ ≤
      ∑ r ∈ Finset.range (⌊Δ⌋₊ + 1),
        bernProb p m (fun u => isStrictDescLadder p u ∧ -((r : ℝ) + 1) ≤ walkVal p m u ∧ walkVal p m u ≤ -(r : ℝ)) := by
    intro m
    unfold descLadderProb bernProb
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ => ?_
    classical
    split_ifs with hE
    · have hle0 : walkVal p m u ≤ 0 := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · unfold walkVal; rw [prefixOddCount_zero]; simp
        · have hlt := hE.1 0 hm_pos
          unfold walkVal at hlt ⊢; rw [prefixOddCount_zero] at hlt
          simp only [Nat.cast_zero, zero_mul, sub_zero] at hlt; exact hlt.le
      set r₀ : ℕ := ⌊-walkVal p m u⌋₊
      have hr₀_mem : r₀ ∈ Finset.range (⌊Δ⌋₊ + 1) := by
        refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith only [hE.2])))
      have hr₀_in : isStrictDescLadder p u ∧ -((r₀ : ℝ) + 1) ≤ walkVal p m u ∧ walkVal p m u ≤ -(r₀ : ℝ) := by
        refine ⟨hE.1, ?_, ?_⟩
        · have := Nat.lt_floor_add_one (-walkVal p m u); linarith only [this]
        · have := Nat.floor_le (by linarith only [hle0] : 0 ≤ -walkVal p m u); linarith only [this]
      have hsingle := Finset.single_le_sum (s := Finset.range (⌊Δ⌋₊ + 1)) (f := fun r : ℕ =>
          @ite ℝ (isStrictDescLadder p u ∧ -((r : ℝ) + 1) ≤ walkVal p m u ∧ walkVal p m u ≤ -(r : ℝ))
            (Classical.propDecidable _) (bernWeight p u) 0)
        (fun r _ => by split_ifs <;> [exact bernWeight_nonneg hp0.le hp1.le u; exact le_rfl]) hr₀_mem
      have hr₀_val : (@ite ℝ (isStrictDescLadder p u ∧ -((r₀ : ℝ) + 1) ≤ walkVal p m u ∧ walkVal p m u ≤ -(r₀ : ℝ))
            (Classical.propDecidable _) (bernWeight p u) 0) = bernWeight p u := by
        convert ite_eq_left_iff.mpr fun h => absurd hr₀_in h
      rwa [hr₀_val] at hsingle
    · exact Finset.sum_nonneg fun r _ => by split_ifs <;> [exact bernWeight_nonneg hp0.le hp1.le u; exact le_rfl]
  calc ∑ m ∈ Finset.range (n + 1), descLadderProb p m Δ
      ≤ ∑ m ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (⌊Δ⌋₊ + 1),
          bernProb p m (fun u => isStrictDescLadder p u ∧ -((r : ℝ) + 1) ≤ walkVal p m u ∧ walkVal p m u ≤ -(r : ℝ)) :=
        Finset.sum_le_sum fun m _ => hcov m
    _ = ∑ r ∈ Finset.range (⌊Δ⌋₊ + 1), ∑ m ∈ Finset.range (n + 1),
          bernProb p m (fun u => isStrictDescLadder p u ∧ -((r : ℝ) + 1) ≤ walkVal p m u ∧ walkVal p m u ≤ -(r : ℝ)) :=
        Finset.sum_comm
    _ ≤ ∑ _r ∈ Finset.range (⌊Δ⌋₊ + 1), ((K : ℝ) / (1 - p) ^ K) := Finset.sum_le_sum fun r _ => hband r
    _ = ((⌊Δ⌋₊ + 1 : ℕ) : ℝ) * ((K : ℝ) / (1 - p) ^ K) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (Δ + 1) * ((K : ℝ) / (1 - p) ^ K) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        push_cast; linarith only [Nat.floor_le hΔ]

/-- **Theorem 3.6 (`qShift_le_linear_div_sqrt`) — Sharp Linear Shifted-Barrier Bound**:
for EVERY `p ∈ (0, 1)` with `WalkNoTies p`, there exists `C > 0` such that for ALL `n ≥ 1` and ALL `Δ ≥ 0`:
`qShift p n Δ ≤ C * (Δ + 1) / √n`! -/
theorem qShift_le_linear_div_sqrt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hnt : WalkNoTies p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ Δ : ℝ, 0 ≤ Δ →
      qShift p n Δ ≤ C * (Δ + 1) / Real.sqrt (n : ℝ) := by
  have h1p : 0 < 1 - p := by linarith only [hp1]
  obtain ⟨C_q, hCq_pos, hCq⟩ := qSurv_le_div_sqrt hp0 hp1 hnt
  obtain ⟨C_r, hCr_pos, hCr⟩ := qSurv_le_div_sqrt h1p (by linarith only [hp0]) (walkNoTies_one_sub hp0 hnt)
  obtain ⟨C_b, hCb_pos, hCb⟩ := bernBinomProb_le_div_sqrt hp0 hp1
  set K : ℕ := ⌈1 / p⌉₊ + 1
  set C_esc : ℝ := (K : ℝ) / (1 - p) ^ K
  have hCesc_pos : 0 < C_esc := by dsimp only [C_esc, K]; positivity
  -- 1. Half-split bound `descLadderProb p m Δ ≤ 3 * C_r * C_b * (Δ + 1) / m` for `m ≥ 2`:
  have hdesc_le : ∀ (m : ℕ), 2 ≤ m → ∀ Δ : ℝ, 0 ≤ Δ →
      descLadderProb p m Δ ≤ 3 * C_r * C_b * (Δ + 1) / (m : ℝ) := by
    intro m hm2 Δ hΔ
    -- First reverse `u` so `isStrictDescLadder p u` becomes `stayNeg p v`:
    have hrev_eq : descLadderProb p m Δ =
        bernProb p m (fun v => stayNeg p v ∧ -Δ ≤ walkVal p m v ∧ walkVal p m v ≤ 0) := by
      let rev : (Fin m → Bool) ≃ (Fin m → Bool) :=
        { toFun := fun u i => u ⟨m - 1 - i.val, by omega⟩
          invFun := fun u i => u ⟨m - 1 - i.val, by omega⟩
          left_inv := fun u => by funext i; dsimp only; congr 1; apply Fin.ext; dsimp only; omega
          right_inv := fun u => by funext i; dsimp only; congr 1; apply Fin.ext; dsimp only; omega }
      have hpref_rev : ∀ (u : Fin m → Bool) (j : ℕ), j ≤ m →
          prefixOddCount j (rev u) + prefixOddCount (m - j) u = wordOddCount u := by
        intro u j hjm
        unfold prefixOddCount wordOddCount rev
        let A := (Finset.univ : Finset (Fin m)).filter (fun i => i.val < m - j ∧ u i = true)
        let B := (Finset.univ : Finset (Fin m)).filter (fun i => m - j ≤ i.val ∧ u i = true)
        have hB : ((Finset.univ : Finset (Fin m)).filter (fun i => i.val < j ∧ u ⟨m - 1 - i.val, by omega⟩ = true)).card = B.card := by
          refine Finset.card_bij (fun (i : Fin m) _ => (⟨m - 1 - i.val, by omega⟩ : Fin m)) ?_ ?_ ?_
          · intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, h2⟩
          · intro i₁ _ i₂ _ hEq; have hv : m - 1 - i₁.val = m - 1 - i₂.val := congrArg Fin.val hEq
            have h1 := i₁.isLt; have h2 := i₂.isLt; exact Fin.ext (by omega)
          · intro l hl; rcases (Finset.mem_filter.mp hl).2 with ⟨h1, h2⟩
            refine ⟨⟨m - 1 - l.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩,
              Fin.ext (by dsimp; omega)⟩
            have hfin : (⟨m - 1 - (m - 1 - l.val), by omega⟩ : Fin m) = l := Fin.ext (by dsimp; omega)
            rwa [hfin]
        have hdisj : Disjoint B A := Finset.disjoint_left.mpr fun l h1 h2 => by simp only [A, B, Finset.mem_filter] at h1 h2; omega
        have hunion : B ∪ A = (Finset.univ : Finset (Fin m)).filter (fun i => u i = true) := by
          ext l; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro h
            by_cases hlm : l.val < m - j
            · exact Or.inr ⟨hlm, h⟩
            · exact Or.inl ⟨by omega, h⟩
        change ((Finset.univ : Finset (Fin m)).filter (fun i => i.val < j ∧ u ⟨m - 1 - i.val, by omega⟩ = true)).card +
          A.card = ((Finset.univ : Finset (Fin m)).filter (fun i => u i = true)).card
        rw [hB, ← Finset.card_union_of_disjoint hdisj, hunion]
      have hwt : ∀ u, bernWeight p u = bernWeight p (rev u) := fun u => by
        have h := hpref_rev u m le_rfl; rw [Nat.sub_self, prefixOddCount_zero, add_zero, prefixOddCount_self] at h
        unfold bernWeight; rw [h]
      unfold descLadderProb bernProb
      refine Finset.sum_bij (fun u _ => rev u) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ hEq => rev.injective hEq) (fun v _ => ⟨rev.symm v, Finset.mem_univ _, rev.apply_symm_apply v⟩) ?_
      intro u _
      have htot : wordOddCount (rev u) = wordOddCount u := by
        have h := hpref_rev u m le_rfl; rwa [Nat.sub_self, prefixOddCount_zero, add_zero, prefixOddCount_self] at h
      have hwalk_m : walkVal p m (rev u) = walkVal p m u := by unfold walkVal; rw [prefixOddCount_self, prefixOddCount_self, htot]
      have hiff : (isStrictDescLadder p u ∧ -Δ ≤ walkVal p m u) ↔
          (stayNeg p (rev u) ∧ -Δ ≤ walkVal p m (rev u) ∧ walkVal p m (rev u) ≤ 0) := by
        constructor
        · rintro ⟨hlad, hΔu⟩
          have hsn : stayNeg p (rev u) := fun j hj => by
            have hj1 := (Finset.mem_Icc.mp hj).1; have hjm := (Finset.mem_Icc.mp hj).2
            have hlt := hlad (m - j) (by omega)
            have hadd := hpref_rev u j hjm
            have haddR : (prefixOddCount j (rev u) : ℝ) + (prefixOddCount (m - j) u : ℝ) = (wordOddCount u : ℝ) := by
              exact_mod_cast hadd
            have hsubR : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hjm
            unfold walkVal at hlt ⊢; rw [prefixOddCount_self, hsubR] at hlt; linarith only [hlt, haddR]
          have hle0 : walkVal p m (rev u) ≤ 0 := le_of_lt (hsn m (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
          exact ⟨hsn, by rwa [hwalk_m], hle0⟩
        · rintro ⟨hsn, hΔv, _⟩
          refine ⟨fun j hjm => ?_, by rwa [← hwalk_m]⟩
          have hlt := hsn (m - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hadd := hpref_rev u (m - j) (by omega)
          rw [Nat.sub_sub_self hjm.le] at hadd
          have haddR : (prefixOddCount (m - j) (rev u) : ℝ) + (prefixOddCount j u : ℝ) = (wordOddCount u : ℝ) := by
            exact_mod_cast hadd
          have hsubR : ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := Nat.cast_sub hjm.le
          unfold walkVal at hlt ⊢; rw [hsubR] at hlt; rw [prefixOddCount_self]; linarith only [hlt, haddR]
      classical
      split_ifs with h1 h2 h2
      · exact hwt u
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
    rw [hrev_eq]
    -- Split `m = m₁ + m₂` with `m₁ = m / 2`, `m₂ = m - m / 2`:
    set m₁ : ℕ := m / 2
    set m₂ : ℕ := m - m₁
    have hm₁1 : 1 ≤ m₁ := by omega
    have hm₂1 : 1 ≤ m₂ := by omega
    let splitH : (Fin m → Bool) ≃ (Fin m₁ → Bool) × (Fin m₂ → Bool) :=
      { toFun := fun v => (fun i => v ⟨i.val, by omega⟩, fun j => v ⟨m₁ + j.val, by omega⟩)
        invFun := fun uv k => if hk : k.val < m₁ then uv.1 ⟨k.val, hk⟩ else uv.2 ⟨k.val - m₁, by omega⟩
        left_inv := fun v => by
          funext k; dsimp only; by_cases hk : k.val < m₁
          · simp only [hk, ↓reduceDIte]
          · simp only [hk, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨u, v⟩ => by
          ext i
          · dsimp only; simp only [i.isLt, ↓reduceDIte]
          · dsimp only; have h1 : ¬ (m₁ + i.val < m₁) := by omega
            simp only [h1, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
    have hprefH : ∀ (v : Fin m → Bool) (j : ℕ), j ≤ m₁ → prefixOddCount j (splitH v).1 = prefixOddCount j v := by
      intro v j hjm; unfold prefixOddCount splitH
      refine Finset.card_bij (fun (i : Fin m₁) _ => (⟨i.val, by omega⟩ : Fin m)) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg (Fin.val (n := m)) hEq)
      · intro l hl; rcases (Finset.mem_filter.mp hl).2 with ⟨h1, h2⟩
        exact ⟨⟨l.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, Fin.ext rfl⟩
    have hoddH : ∀ v : Fin m → Bool, wordOddCount v = wordOddCount (splitH v).1 + wordOddCount (splitH v).2 := by
      intro v
      have h1 := hprefH v m₁ le_rfl; rw [prefixOddCount_self] at h1; rw [h1]
      unfold wordOddCount prefixOddCount splitH
      let A := (Finset.univ : Finset (Fin m)).filter (fun i => i.val < m₁ ∧ v i = true)
      let B := (Finset.univ : Finset (Fin m)).filter (fun i => m₁ ≤ i.val ∧ v i = true)
      have hB : ((Finset.univ : Finset (Fin m₂)).filter (fun j => v ⟨m₁ + j.val, by omega⟩ = true)).card = B.card := by
        refine Finset.card_bij (fun (j : Fin m₂) _ => (⟨m₁ + j.val, by omega⟩ : Fin m)) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ hEq; have hv : m₁ + j₁.val = m₁ + j₂.val := congrArg Fin.val hEq; exact Fin.ext (by omega)
        · intro l hl; rcases (Finset.mem_filter.mp hl).2 with ⟨h1, h2⟩
          refine ⟨⟨l.val - m₁, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
          have hfin : (⟨m₁ + (l.val - m₁), by omega⟩ : Fin m) = l := Fin.ext (by dsimp; omega)
          rwa [hfin]
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun l h1 h2 => by simp only [A, B, Finset.mem_filter] at h1 h2; omega
      have hunion : A ∪ B = (Finset.univ : Finset (Fin m)).filter (fun i => v i = true) := by
        ext l; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h
          by_cases hlm : l.val < m₁
          · exact Or.inl ⟨hlm, h⟩
          · exact Or.inr ⟨by omega, h⟩
      change ((Finset.univ : Finset (Fin m)).filter (fun i => v i = true)).card =
        A.card + ((Finset.univ : Finset (Fin m₂)).filter (fun j => v ⟨m₁ + j.val, by omega⟩ = true)).card
      rw [hB, ← Finset.card_union_of_disjoint hdisj, hunion]
    have hwtH : ∀ v : Fin m → Bool, bernWeight p v = bernWeight p (splitH v).1 * bernWeight p (splitH v).2 := by
      intro v
      have hl1 := wordOddCount_le (splitH v).1; have hl2 := wordOddCount_le (splitH v).2
      have htot := hoddH v
      have hsub : m - wordOddCount v = (m₁ - wordOddCount (splitH v).1) + (m₂ - wordOddCount (splitH v).2) := by omega
      unfold bernWeight; rw [hsub, htot, pow_add, pow_add]; ring
    -- Bound by relaxing `stayNeg p v` to `stayNeg p (splitH v).1`:
    have hrelax : bernProb p m (fun v => stayNeg p v ∧ -Δ ≤ walkVal p m v ∧ walkVal p m v ≤ 0) ≤
        rNeg p m₁ * ((Δ + 1) * (C_b / Real.sqrt (m₂ : ℝ))) := by
      have h1 : bernProb p m (fun v => stayNeg p v ∧ -Δ ≤ walkVal p m v ∧ walkVal p m v ≤ 0) ≤
          bernProb p m (fun v => stayNeg p (splitH v).1 ∧
            (m : ℝ) * p - Δ ≤ (wordOddCount (splitH v).1 : ℝ) + (wordOddCount (splitH v).2 : ℝ) ∧
            (wordOddCount (splitH v).1 : ℝ) + (wordOddCount (splitH v).2 : ℝ) ≤ (m : ℝ) * p) := by
        refine bernProb_mono hp0.le hp1.le fun v hv => ⟨fun j hj => ?_, ?_, ?_⟩
        · have hjm := (Finset.mem_Icc.mp hj).2
          have hneg := hv.1 j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩)
          unfold walkVal at hneg ⊢; rwa [hprefH v j hjm]
        · have htotR : (wordOddCount v : ℝ) = (wordOddCount (splitH v).1 : ℝ) + (wordOddCount (splitH v).2 : ℝ) := by
            exact_mod_cast hoddH v
          have hlo := hv.2.1; unfold walkVal at hlo; rw [prefixOddCount_self, htotR] at hlo; linarith only [hlo]
        · have htotR : (wordOddCount v : ℝ) = (wordOddCount (splitH v).1 : ℝ) + (wordOddCount (splitH v).2 : ℝ) := by
            exact_mod_cast hoddH v
          have hhi := hv.2.2; unfold walkVal at hhi; rw [prefixOddCount_self, htotR] at hhi; linarith only [hhi]
      refine le_trans h1 ?_
      unfold rNeg bernProb
      rw [Finset.sum_mul]
      have hbij : ∑ v : Fin m → Bool,
            @ite ℝ (stayNeg p (splitH v).1 ∧
              (m : ℝ) * p - Δ ≤ (wordOddCount (splitH v).1 : ℝ) + (wordOddCount (splitH v).2 : ℝ) ∧
              (wordOddCount (splitH v).1 : ℝ) + (wordOddCount (splitH v).2 : ℝ) ≤ (m : ℝ) * p)
              (Classical.propDecidable _) (bernWeight p v) 0 =
          ∑ u₁ : Fin m₁ → Bool,
            (@ite ℝ (stayNeg p u₁) (Classical.propDecidable _) (bernWeight p u₁) 0) *
            bernProb p m₂ (fun u₂ => (m : ℝ) * p - Δ ≤ (wordOddCount u₁ : ℝ) + (wordOddCount u₂ : ℝ) ∧
              (wordOddCount u₁ : ℝ) + (wordOddCount u₂ : ℝ) ≤ (m : ℝ) * p) := by
        have hprod : ∑ u₁ : Fin m₁ → Bool,
              (@ite ℝ (stayNeg p u₁) (Classical.propDecidable _) (bernWeight p u₁) 0) *
              bernProb p m₂ (fun u₂ => (m : ℝ) * p - Δ ≤ (wordOddCount u₁ : ℝ) + (wordOddCount u₂ : ℝ) ∧
                (wordOddCount u₁ : ℝ) + (wordOddCount u₂ : ℝ) ≤ (m : ℝ) * p) =
            ∑ uv : (Fin m₁ → Bool) × (Fin m₂ → Bool),
              (@ite ℝ (stayNeg p uv.1) (Classical.propDecidable _) (bernWeight p uv.1) 0) *
              (@ite ℝ ((m : ℝ) * p - Δ ≤ (wordOddCount uv.1 : ℝ) + (wordOddCount uv.2 : ℝ) ∧
                (wordOddCount uv.1 : ℝ) + (wordOddCount uv.2 : ℝ) ≤ (m : ℝ) * p)
                (Classical.propDecidable _) (bernWeight p uv.2) 0) := by
          unfold bernProb
          simp_rw [Finset.mul_sum]
          exact (Fintype.sum_prod_type' _).symm
        rw [hprod]
        refine Finset.sum_bij (fun v _ => splitH v) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ hEq => splitH.injective hEq)
          (fun uv _ => ⟨splitH.symm uv, Finset.mem_univ _, splitH.apply_symm_apply uv⟩) ?_
        intro v _
        classical
        split_ifs <;> first | exact hwtH v | (simp; done) | tauto
      rw [hbij]
      refine Finset.sum_le_sum fun u₁ _ => ?_
      apply mul_le_mul_of_nonneg_left _ (by classical split_ifs <;> [exact bernWeight_nonneg hp0.le hp1.le u₁; exact le_rfl])
      -- Bound the inner `bernProb p m₂` by summing over `t ∈ T` (`T.card ≤ Δ + 1`):
      classical
      let T : Finset ℕ := (Finset.range (m₂ + 1)).filter
        (fun t => (m : ℝ) * p - Δ ≤ (wordOddCount u₁ : ℝ) + (t : ℝ) ∧
          (wordOddCount u₁ : ℝ) + (t : ℝ) ≤ (m : ℝ) * p)
      have hT_card : (T.card : ℝ) ≤ Δ + 1 := by
        by_cases hne : T.Nonempty
        · set tmin := T.min' hne
          set tmax := T.max' hne
          have hmin_in := (Finset.mem_filter.mp (Finset.min'_mem T hne)).2
          have hmax_in := (Finset.mem_filter.mp (Finset.max'_mem T hne)).2
          have hle : tmin ≤ tmax := Finset.min'_le T tmax (Finset.max'_mem T hne)
          have hsub : T ⊆ Finset.Icc tmin tmax := fun t ht =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le T t ht, Finset.le_max' T t ht⟩
          have hcard_le : T.card ≤ tmax - tmin + 1 := le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
          have hcardR : (T.card : ℝ) ≤ ((tmax - tmin + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
          rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one] at hcardR
          linarith only [hcardR, hmin_in.1, hmax_in.2]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; linarith only [hΔ]
      have hinner : bernProb p m₂ (fun u₂ => (m : ℝ) * p - Δ ≤ (wordOddCount u₁ : ℝ) + (wordOddCount u₂ : ℝ) ∧
            (wordOddCount u₁ : ℝ) + (wordOddCount u₂ : ℝ) ≤ (m : ℝ) * p) =
          ∑ t ∈ T, bernBinomProb p m₂ t := by
        have hpart : bernProb p m₂ (fun u₂ => (m : ℝ) * p - Δ ≤ (wordOddCount u₁ : ℝ) + (wordOddCount u₂ : ℝ) ∧
              (wordOddCount u₁ : ℝ) + (wordOddCount u₂ : ℝ) ≤ (m : ℝ) * p) =
            ∑ t ∈ T, bernProb p m₂ (fun u₂ => wordOddCount u₂ = t) := by
          unfold bernProb; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u₂ _ => ?_
          have hmem_iff : ((m : ℝ) * p - Δ ≤ (wordOddCount u₁ : ℝ) + (wordOddCount u₂ : ℝ) ∧
              (wordOddCount u₁ : ℝ) + (wordOddCount u₂ : ℝ) ≤ (m : ℝ) * p) ↔ wordOddCount u₂ ∈ T := by
            simp only [T, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_of_le (wordOddCount_le u₂), true_and]
          have hcongr : (∑ t ∈ T, @ite ℝ (wordOddCount u₂ = t) (Classical.propDecidable _) (bernWeight p u₂) 0) =
              ∑ t ∈ T, if wordOddCount u₂ = t then bernWeight p u₂ else 0 :=
            Finset.sum_congr rfl fun t _ => by split_ifs <;> rfl
          rw [hcongr, Finset.sum_ite_eq T (wordOddCount u₂)]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (hmem_iff.mp h1) h2
          · exact absurd (hmem_iff.mpr h2) h1
          · rfl
        rw [hpart]; exact Finset.sum_congr rfl fun t _ => bernProb_wordOddCount_eq_bernBinomProb p m₂ t
      rw [hinner]
      calc ∑ t ∈ T, bernBinomProb p m₂ t
          ≤ ∑ _t ∈ T, (C_b / Real.sqrt (m₂ : ℝ)) := Finset.sum_le_sum fun t _ => hCb m₂ hm₂1 t
        _ = (T.card : ℝ) * (C_b / Real.sqrt (m₂ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Δ + 1) * (C_b / Real.sqrt (m₂ : ℝ)) := mul_le_mul_of_nonneg_right hT_card (by positivity)
    -- Combine `rNeg p m₁ ≤ C_r / √m₁` with `√m₁ * √m₂ ≥ m / 3`:
    have hr_le : rNeg p m₁ ≤ C_r / Real.sqrt (m₁ : ℝ) := by rw [rNeg_eq_qSurv_one_sub]; exact hCr m₁ hm₁1
    have hprod_ge : (m : ℝ) / 3 ≤ Real.sqrt (m₁ : ℝ) * Real.sqrt (m₂ : ℝ) := by
      have hm_sq : (m : ℝ) ^ 2 ≤ 9 * ((m₁ : ℝ) * (m₂ : ℝ)) := by
        have hnat : m * m ≤ 9 * (m₁ * m₂) := by
          have h1 : m ≤ 3 * m₁ := by omega
          have h2 : m ≤ 2 * m₂ := by omega
          nlinarith only [h1, h2]
        have hR : ((m * m : ℕ) : ℝ) ≤ ((9 * (m₁ * m₂) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR; nlinarith only [hR]
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      have hsq : ((m : ℝ) / 3) ^ 2 ≤ (m₁ : ℝ) * (m₂ : ℝ) := by nlinarith only [hm_sq]
      calc (m : ℝ) / 3 = Real.sqrt (((m : ℝ) / 3) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt ((m₁ : ℝ) * (m₂ : ℝ)) := Real.sqrt_le_sqrt hsq
    calc bernProb p m (fun v => stayNeg p v ∧ -Δ ≤ walkVal p m v ∧ walkVal p m v ≤ 0)
        ≤ rNeg p m₁ * ((Δ + 1) * (C_b / Real.sqrt (m₂ : ℝ))) := hrelax
      _ ≤ (C_r / Real.sqrt (m₁ : ℝ)) * ((Δ + 1) * (C_b / Real.sqrt (m₂ : ℝ))) :=
          mul_le_mul_of_nonneg_right hr_le (by positivity)
      _ = (C_r * C_b * (Δ + 1)) / (Real.sqrt (m₁ : ℝ) * Real.sqrt (m₂ : ℝ)) := by ring
      _ ≤ (C_r * C_b * (Δ + 1)) / ((m : ℝ) / 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_ge
      _ = 3 * C_r * C_b * (Δ + 1) / (m : ℝ) := by ring
  -- 2. Telescoping sum bound `∑_{j=1}^n 1 / √j ≤ 2 √n`:
  have hsum_inv_sqrt : ∀ N : ℕ, ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
          2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) := by
        have hpos1 : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have hsq : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (N : ℝ) ^ 2 = 1 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
        have hle_rt : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
        rw [div_le_iff₀ hpos1]
        have hprod : (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) *
            (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) = 1 := by
          have hexp : (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) *
              (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) =
              Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (N : ℝ) ^ 2 := by ring
          linarith only [hsq, hexp]
        have hdiff_nn : 0 ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ) := by linarith only [hle_rt]
        nlinarith only [hprod, hle_rt, hdiff_nn]
      linarith only [ih, hstep]
  -- 3. Combine both halves of the first-minimum decomposition:
  set C : ℝ := max 2 (2 * C_q * C_esc + 6 * C_r * C_b * (1 + 2 * C_q))
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun n hn Δ hΔ => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  by_cases hbig : 4 ≤ n
  · rw [qShift_eq_sum_descLadder hnt n hΔ]
    set H : ℕ := n / 2
    have hsplit : Finset.range (n + 1) = Finset.Icc 0 H ∪ Finset.Icc (H + 1) n := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 0 H) (Finset.Icc (H + 1) n) :=
      Finset.disjoint_left.mpr fun m h1 h2 => by simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    -- First half `m ≤ H`: `qSurv p (n - m) ≤ 2 C_q / √n`, summed against `sum_descLadderProb_le`:
    have hhalf1 : ∑ m ∈ Finset.Icc 0 H, descLadderProb p m Δ * qSurv p (n - m) ≤
        (2 * C_q * C_esc) * (Δ + 1) / Real.sqrt (n : ℝ) := by
      have hterm : ∀ m ∈ Finset.Icc 0 H,
          descLadderProb p m Δ * qSurv p (n - m) ≤ descLadderProb p m Δ * (2 * C_q / Real.sqrt (n : ℝ)) := by
        intro m hm
        have hmH : m ≤ H := (Finset.mem_Icc.mp hm).2
        have hnm1 : 1 ≤ n - m := by omega
        have hnm_ge : (n : ℝ) / 4 ≤ ((n - m : ℕ) : ℝ) := by
          have hnat : n ≤ 4 * (n - m) := by omega
          have hR : (n : ℝ) ≤ 4 * ((n - m : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith only [hR]
        have hrt_ge : Real.sqrt (n : ℝ) / 2 ≤ Real.sqrt ((n - m : ℕ) : ℝ) := by
          calc Real.sqrt (n : ℝ) / 2 = Real.sqrt ((n : ℝ) / 4) := by
                rw [Real.sqrt_div hn_pos.le, show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            _ ≤ Real.sqrt ((n - m : ℕ) : ℝ) := Real.sqrt_le_sqrt hnm_ge
        have hq_le : qSurv p (n - m) ≤ 2 * C_q / Real.sqrt (n : ℝ) :=
          le_trans (hCq (n - m) hnm1)
            (le_trans (div_le_div_of_nonneg_left hCq_pos.le (by positivity) hrt_ge) (by ring_nf; exact le_rfl))
        exact mul_le_mul_of_nonneg_left hq_le (bernProb_nonneg hp0.le hp1.le m _)
      have hsub : Finset.Icc 0 H ⊆ Finset.range (n + 1) := fun m hm =>
        Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hm).2; omega)
      calc ∑ m ∈ Finset.Icc 0 H, descLadderProb p m Δ * qSurv p (n - m)
          ≤ ∑ m ∈ Finset.Icc 0 H, descLadderProb p m Δ * (2 * C_q / Real.sqrt (n : ℝ)) := Finset.sum_le_sum hterm
        _ = (∑ m ∈ Finset.Icc 0 H, descLadderProb p m Δ) * (2 * C_q / Real.sqrt (n : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ m ∈ Finset.range (n + 1), descLadderProb p m Δ) * (2 * C_q / Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => bernProb_nonneg hp0.le hp1.le m _)
              (by positivity)
        _ ≤ ((Δ + 1) * C_esc) * (2 * C_q / Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (sum_descLadderProb_le hp0 hp1 n hΔ) (by positivity)
        _ = (2 * C_q * C_esc) * (Δ + 1) / Real.sqrt (n : ℝ) := by ring
    -- Second half `m ≥ H + 1`: `descLadderProb p m Δ ≤ 6 C_r C_b (Δ + 1) / n`, summed against `∑ qSurv ≤ (1 + 2 C_q) √n`:
    have hhalf2 : ∑ m ∈ Finset.Icc (H + 1) n, descLadderProb p m Δ * qSurv p (n - m) ≤
        (6 * C_r * C_b * (1 + 2 * C_q)) * (Δ + 1) / Real.sqrt (n : ℝ) := by
      have hterm : ∀ m ∈ Finset.Icc (H + 1) n,
          descLadderProb p m Δ * qSurv p (n - m) ≤ (6 * C_r * C_b * (Δ + 1) / (n : ℝ)) * qSurv p (n - m) := by
        intro m hm
        have hm2 : 2 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        have hm_ge : (n : ℝ) / 2 ≤ (m : ℝ) := by
          have hnat : n ≤ 2 * m := by have := (Finset.mem_Icc.mp hm).1; omega
          have hR : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnat
          linarith only [hR]
        have hd_le : descLadderProb p m Δ ≤ 6 * C_r * C_b * (Δ + 1) / (n : ℝ) :=
          le_trans (hdesc_le m hm2 Δ hΔ)
            (le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hm_ge) (by ring_nf; exact le_rfl))
        exact mul_le_mul_of_nonneg_right hd_le (bernProb_nonneg hp0.le hp1.le (n - m) _)
      have hsum_q : ∑ m ∈ Finset.Icc (H + 1) n, qSurv p (n - m) ≤ (1 + 2 * C_q) * Real.sqrt (n : ℝ) := by
        have hbij : ∑ m ∈ Finset.Icc (H + 1) n, qSurv p (n - m) = ∑ j ∈ Finset.range (n - H), qSurv p j :=
          Finset.sum_bij (fun m _ => n - m) (fun m hm => by simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega)
            (fun m₁ hm₁ m₂ hm₂ hEq => by simp only [Finset.mem_Icc] at hm₁ hm₂; omega)
            (fun j hj => ⟨n - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩,
              by have := Finset.mem_range.mp hj; omega⟩)
            (fun _ _ => rfl)
        rw [hbij]
        have hsub : Finset.range (n - H) ⊆ insert 0 (Finset.Icc 1 n) := fun j hj => by
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hj ⊢; omega
        have hle_ins := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => qSurv p j) hsub
          fun j _ _ => bernProb_nonneg hp0.le hp1.le j (stayPos p)
        rw [Finset.sum_insert (by simp), qSurv_zero] at hle_ins
        have hsum_pos : ∑ j ∈ Finset.Icc 1 n, qSurv p j ≤ 2 * C_q * Real.sqrt (n : ℝ) := by
          calc ∑ j ∈ Finset.Icc 1 n, qSurv p j
              ≤ ∑ j ∈ Finset.Icc 1 n, C_q * (1 / Real.sqrt (j : ℝ)) :=
                Finset.sum_le_sum fun j hj => by rw [mul_one_div]; exact hCq j (Finset.mem_Icc.mp hj).1
            _ = C_q * ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / Real.sqrt (j : ℝ) := (Finset.mul_sum _ _ _).symm
            _ ≤ C_q * (2 * Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left (hsum_inv_sqrt n) hCq_pos.le
            _ = 2 * C_q * Real.sqrt (n : ℝ) := by ring
        have h1_le_rt : 1 ≤ Real.sqrt (n : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
        linarith only [hle_ins, hsum_pos, h1_le_rt]
      calc ∑ m ∈ Finset.Icc (H + 1) n, descLadderProb p m Δ * qSurv p (n - m)
          ≤ ∑ m ∈ Finset.Icc (H + 1) n, (6 * C_r * C_b * (Δ + 1) / (n : ℝ)) * qSurv p (n - m) := Finset.sum_le_sum hterm
        _ = (6 * C_r * C_b * (Δ + 1) / (n : ℝ)) * ∑ m ∈ Finset.Icc (H + 1) n, qSurv p (n - m) := (Finset.mul_sum _ _ _).symm
        _ ≤ (6 * C_r * C_b * (Δ + 1) / (n : ℝ)) * ((1 + 2 * C_q) * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_q (by positivity)
        _ = (6 * C_r * C_b * (1 + 2 * C_q)) * (Δ + 1) / Real.sqrt (n : ℝ) := by
            have hrt2 : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            calc (6 * C_r * C_b * (Δ + 1) / (n : ℝ)) * ((1 + 2 * C_q) * Real.sqrt (n : ℝ))
                = ((6 * C_r * C_b * (1 + 2 * C_q)) * (Δ + 1) * Real.sqrt (n : ℝ)) /
                    (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hrt2]; ring
              _ = (6 * C_r * C_b * (1 + 2 * C_q)) * (Δ + 1) / Real.sqrt (n : ℝ) := by
                    rw [mul_div_mul_right _ _ hrt_pos.ne']
    have hsum_le : (2 * C_q * C_esc) * (Δ + 1) / Real.sqrt (n : ℝ) +
        (6 * C_r * C_b * (1 + 2 * C_q)) * (Δ + 1) / Real.sqrt (n : ℝ) ≤
        C * (Δ + 1) / Real.sqrt (n : ℝ) := by
      rw [← add_div, ← add_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith only [hΔ])) hrt_pos.le
    linarith only [hhalf1, hhalf2, hsum_le]
  · -- Small `1 ≤ n ≤ 3`: `qShift p n Δ ≤ 1 ≤ 2 * (Δ + 1) / √n ≤ C * (Δ + 1) / √n`:
    have hle1 : qShift p n Δ ≤ 1 := bernProb_le_one hp0.le hp1.le n _
    have hrt_le2 : Real.sqrt (n : ℝ) ≤ 2 := by
      calc Real.sqrt (n : ℝ) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by exact_mod_cast (show n ≤ 4 by omega))
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1_le : 1 ≤ C * (Δ + 1) / Real.sqrt (n : ℝ) := by
      rw [le_div_iff₀ hrt_pos]
      have hC2 : (2 : ℝ) ≤ C := le_max_left _ _
      nlinarith only [hrt_le2, hC2, hΔ]
    linarith only [hle1, h1_le]

/-- **Theorem 3.7 (`bernProb_survSet_oddCount_three_thirds_le`) — 3-Third Splitting Upper Bound**:
for every `k ≥ 3` and every `r ≥ ⌈k * θ_*⌉₊`, splitting `w = u₁ · u₂ · u₃` into thirds
(with `u₃` reversed and bit-flipped) yields the exact factorized upper bound
`ℙ_{θ_*}(w ∈ D(k) ∧ o_k(w) = r) ≤ qSurv θ_* (k / 3) * (C_b / √(k / 3)) * qShift (1 - θ_*) (k - 2 * (k / 3)) (r - k * θ_*)`. -/
theorem bernProb_survSet_oddCount_three_thirds_le :
    ∃ C_3 : ℝ, 0 < C_3 ∧ ∀ k : ℕ, 3 ≤ k → ∀ r : ℕ, (k : ℝ) * thetaCramer ≤ (r : ℝ) →
      bernProb thetaCramer k (fun w => w ∈ survSet k ∧ wordOddCount w = r) ≤
        C_3 * (((r : ℝ) - (k : ℝ) * thetaCramer) + 1) * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h01 := thetaCramer_pos_and_lt_one
  have h1m : 0 < 1 - thetaCramer := by linarith only [h01.2]
  obtain ⟨C_q, hCq_pos, hCq⟩ := qSurv_le_div_sqrt h01.1 h01.2 thetaCramer_walkNoTies
  obtain ⟨C_b, hCb_pos, hCb⟩ := bernBinomProb_le_div_sqrt h01.1 h01.2
  obtain ⟨C_s, hCs_pos, hCs⟩ := qShift_le_linear_div_sqrt h1m (by linarith only [h01.1]) one_sub_thetaCramer_walkNoTies
  refine ⟨27 * C_q * C_b * C_s, by positivity, fun k hk3 r hr_ge => ?_⟩
  set n₁ : ℕ := k / 3
  set n₂ : ℕ := k / 3
  set n₃ : ℕ := k - 2 * (k / 3)
  have hn₁1 : 1 ≤ n₁ := by omega
  have hn₂1 : 1 ≤ n₂ := by omega
  have hn₃1 : 1 ≤ n₃ := by omega
  have hsum_n : n₁ + n₂ + n₃ = k := by omega
  set Δ : ℝ := (r : ℝ) - (k : ℝ) * thetaCramer
  have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; linarith only [hr_ge]
  -- 3-third bijection with `u₃` reversed and bit-flipped:
  let split3 : (Fin k → Bool) ≃ (Fin n₁ → Bool) × ((Fin n₂ → Bool) × (Fin n₃ → Bool)) :=
    { toFun := fun w =>
        (fun i => w ⟨i.val, by omega⟩,
          (fun j => w ⟨n₁ + j.val, by omega⟩, fun l => !(w ⟨k - 1 - l.val, by omega⟩)))
      invFun := fun uvw i =>
        if h1 : i.val < n₁ then uvw.1 ⟨i.val, h1⟩
        else if h2 : i.val < n₁ + n₂ then uvw.2.1 ⟨i.val - n₁, by omega⟩
        else !(uvw.2.2 ⟨k - 1 - i.val, by omega⟩)
      left_inv := fun w => by
        funext i; dsimp only
        by_cases h1 : i.val < n₁
        · simp only [h1, ↓reduceDIte]
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : i.val < n₁ + n₂
          · simp only [h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
          · simp only [h2, ↓reduceDIte, Bool.not_not]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨u₁, u₂, u₃⟩ => by
        ext i
        · dsimp only; simp only [i.isLt, ↓reduceDIte]
        · dsimp only
          have ha : ¬ (n₁ + i.val < n₁) := by omega
          have hb : n₁ + i.val < n₁ + n₂ := by omega
          simp only [ha, hb, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
        · dsimp only
          have ha : ¬ (k - 1 - i.val < n₁) := by omega
          have hb : ¬ (k - 1 - i.val < n₁ + n₂) := by omega
          simp only [ha, hb, ↓reduceDIte, Bool.not_not]; congr 1; apply Fin.ext; dsimp only; omega }
  have hpref1 : ∀ (w : Fin k → Bool) (j : ℕ), j ≤ n₁ → prefixOddCount j (split3 w).1 = prefixOddCount j w := by
    intro w j hjn; unfold prefixOddCount split3
    refine Finset.card_bij (fun (i : Fin n₁) _ => (⟨i.val, by omega⟩ : Fin k)) ?_ ?_ ?_
    · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg (Fin.val (n := k)) hEq)
    · intro l hl; rcases (Finset.mem_filter.mp hl).2 with ⟨h1, h2⟩
      exact ⟨⟨l.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, Fin.ext rfl⟩
  have hpref3 : ∀ (w : Fin k → Bool) (j : ℕ), j ≤ n₃ →
      prefixOddCount (k - j) w + (j - prefixOddCount j (split3 w).2.2) = wordOddCount w := by
    intro w j hjn
    unfold prefixOddCount wordOddCount split3
    let A := (Finset.univ : Finset (Fin k)).filter (fun i => i.val < k - j ∧ w i = true)
    let B := (Finset.univ : Finset (Fin k)).filter (fun i => k - j ≤ i.val ∧ w i = true)
    let C := (Finset.univ : Finset (Fin k)).filter (fun i => k - j ≤ i.val ∧ w i = false)
    have hC : ((Finset.univ : Finset (Fin n₃)).filter (fun l => l.val < j ∧ !(w ⟨k - 1 - l.val, by omega⟩) = true)).card = C.card := by
      refine Finset.card_bij (fun (l : Fin n₃) _ => (⟨k - 1 - l.val, by omega⟩ : Fin k)) ?_ ?_ ?_
      · intro l hl; rcases (Finset.mem_filter.mp hl).2 with ⟨h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
        cases hw : w ⟨k - 1 - l.val, by omega⟩ <;> simp_all
      · intro l₁ _ l₂ _ hEq; have hv : k - 1 - l₁.val = k - 1 - l₂.val := congrArg Fin.val hEq
        have h1 := l₁.isLt; have h2 := l₂.isLt; exact Fin.ext (by omega)
      · intro i hi; rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
        refine ⟨⟨k - 1 - i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩,
          Fin.ext (by dsimp; omega)⟩
        have hfin : (⟨k - 1 - (k - 1 - i.val), by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
        rw [hfin, h2]; rfl
    have hBC_disj : Disjoint B C := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [B, C, Finset.mem_filter] at h1 h2; rw [h1.2.2] at h2; exact Bool.noConfusion h2.2.2
    have hBC_card : B.card + C.card = j := by
      rw [← Finset.card_union_of_disjoint hBC_disj]
      have hunion : B ∪ C = (Finset.univ : Finset (Fin k)).filter (fun i => k - j ≤ i.val) := by
        ext i; simp only [B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases w i <;> simp
      rw [hunion]
      have hcard : ((Finset.univ : Finset (Fin k)).filter (fun i => k - j ≤ i.val)).card =
          (Finset.univ : Finset (Fin j)).card := by
        refine Finset.card_bij (fun (i : Fin k) hi => (⟨i.val - (k - j), by
          have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩ : Fin j)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ h1 i₂ h2 hEq
          have hv : i₁.val - (k - j) = i₂.val - (k - j) := congrArg Fin.val hEq
          have ha := (Finset.mem_filter.mp h1).2; have hb := (Finset.mem_filter.mp h2).2
          exact Fin.ext (by omega)
        · intro m _
          exact ⟨⟨k - j + m.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩
      exact hcard.trans (Finset.card_univ.trans (Fintype.card_fin j))
    have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun i h1 h2 => by
      simp only [A, B, Finset.mem_filter] at h1 h2; omega
    have hAB_union : A ∪ B = (Finset.univ : Finset (Fin k)).filter (fun i => w i = true) := by
      ext i; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro h
        by_cases hlt : i.val < k - j
        · exact Or.inl ⟨hlt, h⟩
        · exact Or.inr ⟨by omega, h⟩
    change A.card + (j - ((Finset.univ : Finset (Fin n₃)).filter
        (fun l => l.val < j ∧ !(w ⟨k - 1 - l.val, by omega⟩) = true)).card) =
      ((Finset.univ : Finset (Fin k)).filter (fun i => w i = true)).card
    rw [hC, show j - C.card = B.card by omega, ← Finset.card_union_of_disjoint hAB_disj, hAB_union]
  have hodd3 : ∀ w : Fin k → Bool,
      wordOddCount w = wordOddCount (split3 w).1 + wordOddCount (split3 w).2.1 + (n₃ - wordOddCount (split3 w).2.2) := by
    intro w
    have h3 := hpref3 w n₃ le_rfl; rw [prefixOddCount_self] at h3
    rw [← h3]
    have h1 := hpref1 w n₁ le_rfl; rw [prefixOddCount_self] at h1
    rw [h1]
    suffices h12 : prefixOddCount (k - n₃) w = prefixOddCount n₁ w + wordOddCount (split3 w).2.1 by omega
    unfold prefixOddCount wordOddCount split3
    let A := (Finset.univ : Finset (Fin k)).filter (fun i => i.val < n₁ ∧ w i = true)
    let B := (Finset.univ : Finset (Fin k)).filter (fun i => n₁ ≤ i.val ∧ i.val < k - n₃ ∧ w i = true)
    have hB : ((Finset.univ : Finset (Fin n₂)).filter (fun j => w ⟨n₁ + j.val, by omega⟩ = true)).card = B.card := by
      refine Finset.card_bij (fun (j : Fin n₂) _ => (⟨n₁ + j.val, by omega⟩ : Fin k)) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega, (Finset.mem_filter.mp hj).2⟩
      · intro j₁ _ j₂ _ hEq; have hv : n₁ + j₁.val = n₁ + j₂.val := congrArg Fin.val hEq; exact Fin.ext (by omega)
      · intro l hl; rcases (Finset.mem_filter.mp hl).2 with ⟨h1, h2, h3⟩
        refine ⟨⟨l.val - n₁, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
        have hfin : (⟨n₁ + (l.val - n₁), by omega⟩ : Fin k) = l := Fin.ext (by dsimp; omega)
        rwa [hfin]
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun l h1 h2 => by simp only [A, B, Finset.mem_filter] at h1 h2; omega
    have hunion : A ∪ B = (Finset.univ : Finset (Fin k)).filter (fun i => i.val < k - n₃ ∧ w i = true) := by
      ext l; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨_, h1, h2⟩) <;> exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hlt : l.val < n₁
        · exact Or.inl ⟨hlt, h2⟩
        · exact Or.inr ⟨by omega, h1, h2⟩
    change ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < k - n₃ ∧ w i = true)).card =
      A.card + ((Finset.univ : Finset (Fin n₂)).filter (fun j => w ⟨n₁ + j.val, by omega⟩ = true)).card
    rw [hB, ← Finset.card_union_of_disjoint hdisj, hunion]
  have hwt3 : ∀ w : Fin k → Bool,
      bernWeight thetaCramer w =
        bernWeight thetaCramer (split3 w).1 *
          (bernWeight thetaCramer (split3 w).2.1 * bernWeight (1 - thetaCramer) (split3 w).2.2) := by
    intro w
    have hl1 := wordOddCount_le (split3 w).1
    have hl2 := wordOddCount_le (split3 w).2.1
    have hl3 := wordOddCount_le (split3 w).2.2
    have htot := hodd3 w
    have hsub : k - wordOddCount w =
        (n₁ - wordOddCount (split3 w).1) + (n₂ - wordOddCount (split3 w).2.1) + wordOddCount (split3 w).2.2 := by
      omega
    unfold bernWeight
    rw [hsub, htot, sub_sub_cancel, pow_add, pow_add, pow_add, pow_add]; ring
  -- Implication: `w ∈ survSet k ∧ wordOddCount w = r` implies `u₁` survives, `u₃` stays `≥ -Δ`, and `u₂` count is forced:
  have himp : ∀ w : Fin k → Bool, w ∈ survSet k ∧ wordOddCount w = r →
      stayPos thetaCramer (split3 w).1 ∧
      (∀ j ∈ Finset.Icc 1 n₃, -Δ ≤ walkVal (1 - thetaCramer) j (split3 w).2.2) ∧
      wordOddCount (split3 w).1 + wordOddCount (split3 w).2.1 + (n₃ - wordOddCount (split3 w).2.2) = r := by
    intro w ⟨hsurv, hr⟩
    have hsurv_prop : ∀ j ∈ Finset.Icc 1 k, 2 ^ j ≤ 3 ^ prefixOddCount j w := (Finset.mem_filter.mp hsurv).2
    refine ⟨fun j hj => ?_, fun j hj => ?_, by rw [← hodd3 w, hr]⟩
    · have hj1 := (Finset.mem_Icc.mp hj).1; have hjn := (Finset.mem_Icc.mp hj).2
      have hpow := hsurv_prop j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
      have hge : (j : ℝ) * thetaCramer ≤ (prefixOddCount j w : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast pow_two_le_pow_three_iff_ceil_theta.mp hpow)
      have hne : (prefixOddCount j w : ℝ) ≠ (j : ℝ) * thetaCramer := thetaCramer_walkNoTies j _ hj1
      unfold walkVal; rw [hpref1 w j hjn]; exact lt_of_le_of_ne (by linarith only [hge]) (fun h => hne (by linarith only [h]))
    · have hj1 := (Finset.mem_Icc.mp hj).1; have hjn := (Finset.mem_Icc.mp hj).2
      have hkj1 : 1 ≤ k - j := by omega
      have hpow := hsurv_prop (k - j) (Finset.mem_Icc.mpr ⟨hkj1, by omega⟩)
      have hge : ((k - j : ℕ) : ℝ) * thetaCramer ≤ (prefixOddCount (k - j) w : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast pow_two_le_pow_three_iff_ceil_theta.mp hpow)
      have hadd := hpref3 w j hjn; rw [hr] at hadd
      have hpref3_le : prefixOddCount j (split3 w).2.2 ≤ j := by
        unfold prefixOddCount
        have hsub : (Finset.univ : Finset (Fin n₃)).filter (fun i => i.val < j ∧ (split3 w).2.2 i = true) ⊆
            (Finset.univ : Finset (Fin n₃)).filter (fun i => i.val < j) := fun i hi => by
          simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩
        refine le_trans (Finset.card_le_card hsub) ?_
        have hcard : ((Finset.univ : Finset (Fin n₃)).filter (fun i => i.val < j)).card =
            (Finset.univ : Finset (Fin j)).card := by
          refine Finset.card_bij (fun (i : Fin n₃) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j)) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg (Fin.val (n := j)) hEq)
          · intro m _; exact ⟨⟨m.val, lt_of_lt_of_le m.isLt hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, Fin.ext rfl⟩
        exact le_of_eq (hcard.trans (Finset.card_univ.trans (Fintype.card_fin j)))
      have haddR : (prefixOddCount (k - j) w : ℝ) + ((j : ℝ) - (prefixOddCount j (split3 w).2.2 : ℝ)) = (r : ℝ) := by
        have h1 : ((prefixOddCount (k - j) w + (j - prefixOddCount j (split3 w).2.2) : ℕ) : ℝ) = (r : ℝ) := by
          exact_mod_cast hadd
        rw [Nat.cast_add, Nat.cast_sub hpref3_le] at h1; exact h1
      rw [Nat.cast_sub (by omega : j ≤ k)] at hge
      unfold walkVal; dsimp only [Δ]; linarith only [hge, haddR]
  -- Factor the upper bound into `qSurv * (C_b / √n₂) * qShift`:
  have hfac_ub : bernProb thetaCramer k (fun w => w ∈ survSet k ∧ wordOddCount w = r) ≤
      qSurv thetaCramer n₁ * (C_b / Real.sqrt (n₂ : ℝ)) * qShift (1 - thetaCramer) n₃ Δ := by
    have h1 := bernProb_mono h01.1.le h01.2.le himp
    refine le_trans h1 ?_
    have hbij : bernProb thetaCramer k (fun w =>
          stayPos thetaCramer (split3 w).1 ∧
          (∀ j ∈ Finset.Icc 1 n₃, -Δ ≤ walkVal (1 - thetaCramer) j (split3 w).2.2) ∧
          wordOddCount (split3 w).1 + wordOddCount (split3 w).2.1 + (n₃ - wordOddCount (split3 w).2.2) = r) =
        ∑ u₁ : Fin n₁ → Bool, ∑ u₃ : Fin n₃ → Bool,
          (@ite ℝ (stayPos thetaCramer u₁) (Classical.propDecidable _) (bernWeight thetaCramer u₁) 0) *
          (@ite ℝ (∀ j ∈ Finset.Icc 1 n₃, -Δ ≤ walkVal (1 - thetaCramer) j u₃)
            (Classical.propDecidable _) (bernWeight (1 - thetaCramer) u₃) 0) *
          bernProb thetaCramer n₂ (fun u₂ => wordOddCount u₁ + wordOddCount u₂ + (n₃ - wordOddCount u₃) = r) := by
      have hrhs_eq : (∑ u₁ : Fin n₁ → Bool, ∑ u₃ : Fin n₃ → Bool,
            (@ite ℝ (stayPos thetaCramer u₁) (Classical.propDecidable _) (bernWeight thetaCramer u₁) 0) *
            (@ite ℝ (∀ j ∈ Finset.Icc 1 n₃, -Δ ≤ walkVal (1 - thetaCramer) j u₃)
              (Classical.propDecidable _) (bernWeight (1 - thetaCramer) u₃) 0) *
            bernProb thetaCramer n₂ (fun u₂ => wordOddCount u₁ + wordOddCount u₂ + (n₃ - wordOddCount u₃) = r)) =
          ∑ uvw : (Fin n₁ → Bool) × ((Fin n₂ → Bool) × (Fin n₃ → Bool)),
            (@ite ℝ (stayPos thetaCramer uvw.1) (Classical.propDecidable _) (bernWeight thetaCramer uvw.1) 0) *
            ((@ite ℝ (wordOddCount uvw.1 + wordOddCount uvw.2.1 + (n₃ - wordOddCount uvw.2.2) = r)
              (Classical.propDecidable _) (bernWeight thetaCramer uvw.2.1) 0) *
             (@ite ℝ (∀ j ∈ Finset.Icc 1 n₃, -Δ ≤ walkVal (1 - thetaCramer) j uvw.2.2)
              (Classical.propDecidable _) (bernWeight (1 - thetaCramer) uvw.2.2) 0)) := by
        unfold bernProb
        simp_rw [Finset.mul_sum]
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u₁ _ => ?_
        conv_rhs => rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₃ _ => Finset.sum_congr rfl fun u₂ _ => by ring
      rw [hrhs_eq]
      unfold bernProb
      refine Finset.sum_bij (fun w _ => split3 w) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ hEq => split3.injective hEq)
        (fun uvw _ => ⟨split3.symm uvw, Finset.mem_univ _, split3.apply_symm_apply uvw⟩) ?_
      intro w _
      classical
      dsimp only
      split_ifs <;> first | exact hwt3 w | (simp; done) | tauto
    rw [hbij]
    have hinner : ∀ (u₁ : Fin n₁ → Bool) (u₃ : Fin n₃ → Bool),
        bernProb thetaCramer n₂ (fun u₂ => wordOddCount u₁ + wordOddCount u₂ + (n₃ - wordOddCount u₃) = r) ≤
          C_b / Real.sqrt (n₂ : ℝ) := by
      intro u₁ u₃
      by_cases hle : wordOddCount u₁ + (n₃ - wordOddCount u₃) ≤ r
      · set t : ℕ := r - (wordOddCount u₁ + (n₃ - wordOddCount u₃))
        have heq : bernProb thetaCramer n₂ (fun u₂ => wordOddCount u₁ + wordOddCount u₂ + (n₃ - wordOddCount u₃) = r) =
            bernProb thetaCramer n₂ (fun u₂ => wordOddCount u₂ = t) :=
          bernProb_congr fun u₂ => by dsimp only [t]; omega
        rw [heq, bernProb_wordOddCount_eq_bernBinomProb]; exact hCb n₂ hn₂1 t
      · have h0 : bernProb thetaCramer n₂ (fun u₂ => wordOddCount u₁ + wordOddCount u₂ + (n₃ - wordOddCount u₃) = r) = 0 := by
          unfold bernProb; apply Finset.sum_eq_zero; intro u₂ _
          have hnot : ¬ (wordOddCount u₁ + wordOddCount u₂ + (n₃ - wordOddCount u₃) = r) := by omega
          simp only [hnot, ↓reduceIte]
        rw [h0]; positivity
    calc ∑ u₁ : Fin n₁ → Bool, ∑ u₃ : Fin n₃ → Bool,
            (@ite ℝ (stayPos thetaCramer u₁) (Classical.propDecidable _) (bernWeight thetaCramer u₁) 0) *
            (@ite ℝ (∀ j ∈ Finset.Icc 1 n₃, -Δ ≤ walkVal (1 - thetaCramer) j u₃)
              (Classical.propDecidable _) (bernWeight (1 - thetaCramer) u₃) 0) *
            bernProb thetaCramer n₂ (fun u₂ => wordOddCount u₁ + wordOddCount u₂ + (n₃ - wordOddCount u₃) = r)
        ≤ ∑ u₁ : Fin n₁ → Bool, ∑ u₃ : Fin n₃ → Bool,
            (@ite ℝ (stayPos thetaCramer u₁) (Classical.propDecidable _) (bernWeight thetaCramer u₁) 0) *
            (@ite ℝ (∀ j ∈ Finset.Icc 1 n₃, -Δ ≤ walkVal (1 - thetaCramer) j u₃)
              (Classical.propDecidable _) (bernWeight (1 - thetaCramer) u₃) 0) *
            (C_b / Real.sqrt (n₂ : ℝ)) := by
          refine Finset.sum_le_sum fun u₁ _ => Finset.sum_le_sum fun u₃ _ =>
            mul_le_mul_of_nonneg_left (hinner u₁ u₃) (mul_nonneg
              (by classical split_ifs <;> [exact bernWeight_nonneg h01.1.le h01.2.le u₁; exact le_rfl])
              (by classical split_ifs <;> [exact bernWeight_nonneg h1m.le (by linarith only [h01.1]) u₃; exact le_rfl]))
      _ = qSurv thetaCramer n₁ * (C_b / Real.sqrt (n₂ : ℝ)) * qShift (1 - thetaCramer) n₃ Δ := by
          unfold qSurv qShift bernProb
          rw [mul_right_comm, Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u₁ _ => by rw [Finset.sum_mul]
  -- Plug in `qSurv ≤ C_q / √n₁`, `qShift ≤ C_s (Δ + 1) / √n₃`, and `n_i ≥ k / 9`:
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrt_le : ∀ m : ℕ, k ≤ 9 * m → (1 : ℝ) / Real.sqrt (m : ℝ) ≤ 3 / Real.sqrt (k : ℝ) := by
    intro m hm9
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have hm1 : 1 ≤ m := by omega
      exact Nat.cast_pos.mpr hm1
    have hge : Real.sqrt (k : ℝ) / 3 ≤ Real.sqrt (m : ℝ) := by
      calc Real.sqrt (k : ℝ) / 3 = Real.sqrt ((k : ℝ) / 9) := by
            rw [Real.sqrt_div hk_pos.le, show Real.sqrt 9 = 3 by
              rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by
            have hR : (k : ℝ) ≤ 9 * (m : ℝ) := by exact_mod_cast hm9
            linarith only [hR])
    calc (1 : ℝ) / Real.sqrt (m : ℝ) ≤ 1 / (Real.sqrt (k : ℝ) / 3) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hge
      _ = 3 / Real.sqrt (k : ℝ) := by ring
  have h1 : qSurv thetaCramer n₁ ≤ 3 * C_q / Real.sqrt (k : ℝ) := by
    have h := hCq n₁ hn₁1
    have hr := hrt_le n₁ (by omega)
    calc qSurv thetaCramer n₁ ≤ C_q * (1 / Real.sqrt (n₁ : ℝ)) := by rwa [mul_one_div]
      _ ≤ C_q * (3 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hr hCq_pos.le
      _ = 3 * C_q / Real.sqrt (k : ℝ) := by ring
  have h2 : C_b / Real.sqrt (n₂ : ℝ) ≤ 3 * C_b / Real.sqrt (k : ℝ) := by
    have hr := hrt_le n₂ (by omega)
    calc C_b / Real.sqrt (n₂ : ℝ) = C_b * (1 / Real.sqrt (n₂ : ℝ)) := by ring
      _ ≤ C_b * (3 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hr hCb_pos.le
      _ = 3 * C_b / Real.sqrt (k : ℝ) := by ring
  have h3 : qShift (1 - thetaCramer) n₃ Δ ≤ 3 * C_s * (Δ + 1) / Real.sqrt (k : ℝ) := by
    have h := hCs n₃ hn₃1 Δ hΔ_nn
    have hr := hrt_le n₃ (by omega)
    calc qShift (1 - thetaCramer) n₃ Δ ≤ (C_s * (Δ + 1)) * (1 / Real.sqrt (n₃ : ℝ)) := by rwa [mul_one_div]
      _ ≤ (C_s * (Δ + 1)) * (3 / Real.sqrt (k : ℝ)) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = 3 * C_s * (Δ + 1) / Real.sqrt (k : ℝ) := by ring
  have hpow32 : (k : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by
    rw [Real.rpow_neg hk_pos.le, inv_eq_one_div]
    congr 1
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
    rw [hsq, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk_pos.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
    norm_num
  calc bernProb thetaCramer k (fun w => w ∈ survSet k ∧ wordOddCount w = r)
      ≤ qSurv thetaCramer n₁ * (C_b / Real.sqrt (n₂ : ℝ)) * qShift (1 - thetaCramer) n₃ Δ := hfac_ub
    _ ≤ (3 * C_q / Real.sqrt (k : ℝ)) * (3 * C_b / Real.sqrt (k : ℝ)) * (3 * C_s * (Δ + 1) / Real.sqrt (k : ℝ)) := by
        have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
        exact mul_le_mul h12 h3 (bernProb_nonneg h1m.le (by linarith only [h01.1]) n₃ _) (by positivity)
    _ = 27 * C_q * C_b * C_s * (Δ + 1) * (1 / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ))) := by ring
    _ = 27 * C_q * C_b * C_s * (Δ + 1) * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [← hpow32]

/-- **Theorem 3.8 (`survProb_upper_bound`) — Sharp Cramér–Ballot Upper Bound**:
there exists `c₂ > 0` such that for ALL `k ≥ 1`:
`survProb k ≤ c₂ * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k`! -/
theorem survProb_upper_bound :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ k : ℕ, 1 ≤ k →
      survProb k ≤ c₂ * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k := by
  have h01 := thetaCramer_pos_and_lt_one
  have hrat := one_sub_thetaCramer_div_bounds
  obtain ⟨C_3, hC3_pos, hC3⟩ := bernProb_survSet_oddCount_three_thirds_le
  -- Elementary closed-form geometric-linear sum `∑_{d=0}^{N-1} (d + 2) * (2/3)^d ≤ 12`:
  have hgeom : ∀ N : ℕ, ∑ d ∈ Finset.range N, ((d : ℝ) + 2) * (2 / 3 : ℝ) ^ d ≤ 12 := by
    have hexact : ∀ N : ℕ,
        ∑ d ∈ Finset.range N, ((d : ℝ) + 2) * (2 / 3 : ℝ) ^ d =
          12 - (3 * (N : ℝ) + 12) * (2 / 3 : ℝ) ^ N := by
      intro N; induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]; ring
    intro N; rw [hexact N]
    have hnn : 0 ≤ (3 * (N : ℝ) + 12) * (2 / 3 : ℝ) ^ N := by positivity
    linarith only [hnn]
  set c_sm : ℝ := 4 / rhoCramer ^ 2
  have hcsm_pos : 0 < c_sm := by dsimp only [c_sm]; exact div_pos (by norm_num) (pow_pos rhoCramer_pos 2)
  refine ⟨max (12 * C_3) c_sm, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun k hk => ?_⟩
  by_cases hk3 : 3 ≤ k
  · rw [survProb_eq_cramer_tilt hk]
    set r₀ : ℕ := ⌈(k : ℝ) * thetaCramer⌉₊
    have hr₀_ge : (k : ℝ) * thetaCramer ≤ (r₀ : ℝ) := Nat.le_ceil _
    have hr₀_lt : (r₀ : ℝ) < (k : ℝ) * thetaCramer + 1 := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg k) h01.1.le)
    have hsum_le : ∑ r ∈ Finset.Icc r₀ k,
        ((1 - thetaCramer) / thetaCramer) ^ ((r : ℝ) - (k : ℝ) * thetaCramer) *
          bernProb thetaCramer k (fun w => w ∈ survSet k ∧ wordOddCount w = r) ≤
        (12 * C_3) * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hterm : ∀ r ∈ Finset.Icc r₀ k,
          ((1 - thetaCramer) / thetaCramer) ^ ((r : ℝ) - (k : ℝ) * thetaCramer) *
            bernProb thetaCramer k (fun w => w ∈ survSet k ∧ wordOddCount w = r) ≤
          C_3 * (k : ℝ) ^ (-(3 / 2 : ℝ)) * ((((r - r₀ : ℕ) : ℝ) + 2) * (2 / 3 : ℝ) ^ (r - r₀)) := by
        intro r hr
        have hr_ge_r0 : r₀ ≤ r := (Finset.mem_Icc.mp hr).1
        have hr_ge : (k : ℝ) * thetaCramer ≤ (r : ℝ) := le_trans hr₀_ge (by exact_mod_cast hr_ge_r0)
        set d : ℕ := r - r₀
        have hd_ge : (d : ℝ) ≤ (r : ℝ) - (k : ℝ) * thetaCramer := by
          dsimp only [d]; rw [Nat.cast_sub hr_ge_r0]; linarith only [hr₀_ge]
        have hd_le : (r : ℝ) - (k : ℝ) * thetaCramer ≤ (d : ℝ) + 1 := by
          dsimp only [d]; rw [Nat.cast_sub hr_ge_r0]; linarith only [hr₀_lt]
        have hpow_le : ((1 - thetaCramer) / thetaCramer) ^ ((r : ℝ) - (k : ℝ) * thetaCramer) ≤ (2 / 3 : ℝ) ^ d := by
          have h1 : ((1 - thetaCramer) / thetaCramer) ^ ((r : ℝ) - (k : ℝ) * thetaCramer) ≤
              ((1 - thetaCramer) / thetaCramer) ^ (d : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hrat.1 (by linarith only [hrat.2]) hd_ge
          rw [Real.rpow_natCast] at h1
          exact le_trans h1 (pow_le_pow_left₀ hrat.1.le hrat.2.le d)
        have hprob_le : bernProb thetaCramer k (fun w => w ∈ survSet k ∧ wordOddCount w = r) ≤
            C_3 * ((d : ℝ) + 2) * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
          have h3 := hC3 k hk3 r hr_ge
          have hlin : ((r : ℝ) - (k : ℝ) * thetaCramer) + 1 ≤ (d : ℝ) + 2 := by linarith only [hd_le]
          have hfac : C_3 * (((r : ℝ) - (k : ℝ) * thetaCramer) + 1) * (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤
              C_3 * ((d : ℝ) + 2) * (k : ℝ) ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin hC3_pos.le)
              (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _).le
          exact le_trans h3 hfac
        calc ((1 - thetaCramer) / thetaCramer) ^ ((r : ℝ) - (k : ℝ) * thetaCramer) *
              bernProb thetaCramer k (fun w => w ∈ survSet k ∧ wordOddCount w = r)
            ≤ (2 / 3 : ℝ) ^ d * (C_3 * ((d : ℝ) + 2) * (k : ℝ) ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul hpow_le hprob_le (bernProb_nonneg h01.1.le h01.2.le k _) (by positivity)
          _ = C_3 * (k : ℝ) ^ (-(3 / 2 : ℝ)) * (((d : ℝ) + 2) * (2 / 3 : ℝ) ^ d) := by ring
      calc ∑ r ∈ Finset.Icc r₀ k,
              ((1 - thetaCramer) / thetaCramer) ^ ((r : ℝ) - (k : ℝ) * thetaCramer) *
                bernProb thetaCramer k (fun w => w ∈ survSet k ∧ wordOddCount w = r)
          ≤ ∑ r ∈ Finset.Icc r₀ k,
              C_3 * (k : ℝ) ^ (-(3 / 2 : ℝ)) * ((((r - r₀ : ℕ) : ℝ) + 2) * (2 / 3 : ℝ) ^ (r - r₀)) :=
            Finset.sum_le_sum hterm
        _ = C_3 * (k : ℝ) ^ (-(3 / 2 : ℝ)) *
              ∑ r ∈ Finset.Icc r₀ k, (((r - r₀ : ℕ) : ℝ) + 2) * (2 / 3 : ℝ) ^ (r - r₀) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C_3 * (k : ℝ) ^ (-(3 / 2 : ℝ)) * 12 := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC3_pos.le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _).le)
            have hbij : ∑ r ∈ Finset.Icc r₀ k, (((r - r₀ : ℕ) : ℝ) + 2) * (2 / 3 : ℝ) ^ (r - r₀) =
                ∑ d ∈ Finset.range (k + 1 - r₀), ((d : ℝ) + 2) * (2 / 3 : ℝ) ^ d := by
              by_cases hr₀k : r₀ ≤ k
              · refine Finset.sum_bij (fun r _ => r - r₀)
                  (fun r hr => by simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega)
                  (fun r₁ hr₁ r₂ hr₂ hEq => by simp only [Finset.mem_Icc] at hr₁ hr₂; omega)
                  (fun d hd => ⟨r₀ + d, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hd; omega⟩, by omega⟩)
                  (fun _ _ => rfl)
              · have h1 : Finset.Icc r₀ k = ∅ := Finset.Icc_eq_empty (by omega)
                have h2 : k + 1 - r₀ = 0 := by omega
                rw [h1, h2, Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
            rw [hbij]; exact hgeom (k + 1 - r₀)
        _ = (12 * C_3) * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
    calc rhoCramer ^ k * ∑ r ∈ Finset.Icc r₀ k,
            ((1 - thetaCramer) / thetaCramer) ^ ((r : ℝ) - (k : ℝ) * thetaCramer) *
              bernProb thetaCramer k (fun w => w ∈ survSet k ∧ wordOddCount w = r)
        ≤ rhoCramer ^ k * ((12 * C_3) * (k : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (pow_nonneg rhoCramer_pos.le k)
      _ ≤ rhoCramer ^ k * (max (12 * C_3) c_sm * (k : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _).le) (pow_nonneg rhoCramer_pos.le k)
      _ = max (12 * C_3) c_sm * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k := by ring
  · -- Small `k ∈ {1, 2}`: `survProb k ≤ 1 ≤ c_sm * k^(-3/2) * rhoCramer^k`:
    have hk_le2 : k ≤ 2 := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hsurv_le1 : survProb k ≤ 1 := by
      unfold survProb
      have hcard : (survSet k).card ≤ 2 ^ k := by
        calc (survSet k).card ≤ (Finset.univ : Finset (Fin k → Bool)).card := Finset.card_le_univ _
          _ = 2 ^ k := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hcard)
    have hrho_ge : rhoCramer ^ 2 ≤ rhoCramer ^ k :=
      pow_le_pow_of_le_one rhoCramer_pos.le rhoCramer_pos_and_lt_one.2.le hk_le2
    have hk_rpow_ge : (1 / 4 : ℝ) ≤ (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hk_pos.le]
      have hle4 : (k : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
        have h1 : (k : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow hk_pos.le (by exact_mod_cast hk_le2) (by norm_num)
        have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h3 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
        linarith only [h1, h2, h3]
      calc (1 / 4 : ℝ) = 4⁻¹ := by norm_num
        _ ≤ ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hk_pos _) hle4
    have h1_le : 1 ≤ c_sm * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k := by
      dsimp only [c_sm]
      calc (1 : ℝ) = (4 / rhoCramer ^ 2) * (1 / 4) * rhoCramer ^ 2 := by
            field_simp [rhoCramer_pos.ne']
        _ ≤ (4 / rhoCramer ^ 2) * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left hk_rpow_ge (by positivity)) hrho_ge
              (pow_pos rhoCramer_pos 2).le (by positivity)
    calc survProb k ≤ 1 := hsurv_le1
      _ ≤ c_sm * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k := h1_le
      _ ≤ max (12 * C_3) c_sm * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_pos_of_pos hk_pos _).le) (pow_nonneg rhoCramer_pos.le k)

/-- **Theorem 3.9 (`survProb_theta_asymptotic`) — Exact Two-Sided `Θ(k^{-3/2} ρ_*^k)` Survival Law**:
there exist explicit positive constants `0 < c₁ ≤ c₂` such that for ALL `k ≥ 1`:
`c₁ * k^{-3/2} * ρ_*^k ≤ survProb k ≤ c₂ * k^{-3/2} * ρ_*^k`! -/
theorem survProb_theta_asymptotic :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ k : ℕ, 1 ≤ k →
      c₁ * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k ≤ survProb k ∧
      survProb k ≤ c₂ * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k := by
  obtain ⟨c₁, hc₁, hlo⟩ := survProb_lower_bound
  obtain ⟨c₂, hc₂, hhi⟩ := survProb_upper_bound
  exact ⟨c₁, c₂, hc₁, hc₂, fun k hk => ⟨hlo k hk, hhi k hk⟩⟩

/-- **Theorem 3.10 (`tendsto_log_survProb_div_k`) — Exact Cramér Exponential Survival Rate**:
`(1 / k) * log(survProb k) → log(ρ_*) = (H_2(θ_*) - 1) * log 2 ≈ -0.034688` as `k → ∞`! -/
theorem tendsto_log_survProb_div_k :
    Filter.Tendsto (fun k : ℕ => Real.log (survProb k) / (k : ℝ))
      Filter.atTop (nhds (Real.log rhoCramer)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hboth⟩ := survProb_theta_asymptotic
  -- Elementary bound `0 ≤ log k / k ≤ 2 / √k` for `k ≥ 1`, hence `log k / k → 0`:
  have hlog_div : Filter.Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨⌈4 / ε ^ 2⌉₊ + 1, fun k hk => ?_⟩
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos hrt_pos
      have h2 : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by
        rw [Real.log_sqrt hk_pos.le]; ring
      linarith only [h1, h2]
    have hdiv_le : Real.log (k : ℝ) / (k : ℝ) ≤ 2 / Real.sqrt (k : ℝ) := by
      have hrt2 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      calc Real.log (k : ℝ) / (k : ℝ) ≤ (2 * Real.sqrt (k : ℝ)) / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by
            rw [hrt2]; exact div_le_div_of_nonneg_right hlog_le hk_pos.le
        _ = 2 / Real.sqrt (k : ℝ) := by rw [mul_div_mul_right _ _ hrt_pos.ne']
    have hrt_gt : 2 / ε < Real.sqrt (k : ℝ) := by
      have hk_gt : (2 / ε) ^ 2 < (k : ℝ) := by
        have h1 : 4 / ε ^ 2 ≤ (⌈4 / ε ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈4 / ε ^ 2⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
        rw [div_pow]; norm_num; linarith only [h1, h2]
      calc 2 / ε = Real.sqrt ((2 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt (k : ℝ) := Real.sqrt_lt_sqrt (by positivity) hk_gt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hk_pos.le)]
    exact lt_of_le_of_lt hdiv_le ((div_lt_iff₀ hrt_pos).mpr (by
      have := (div_lt_iff₀ hε).mp hrt_gt; linarith only [this]))
  have hconst_div : ∀ C : ℝ, Filter.Tendsto (fun k : ℕ => C / (k : ℝ)) Filter.atTop (nhds 0) := by
    intro C
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨⌈(|C| + 1) / ε⌉₊ + 1, fun k hk => ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hk_pos, div_lt_iff₀ hk_pos]
    have h1 : (|C| + 1) / ε < (k : ℝ) := by
      have ha : (|C| + 1) / ε ≤ (⌈(|C| + 1) / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hb : (⌈(|C| + 1) / ε⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      linarith only [ha, hb]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith only [h2]
  -- Sandwich `log(survProb k) / k` between lower and upper bounds converging to `log rhoCramer`:
  have hlo_lim : Filter.Tendsto (fun k : ℕ => Real.log c₁ / (k : ℝ) - (3 / 2 : ℝ) * (Real.log (k : ℝ) / (k : ℝ)) +
      Real.log rhoCramer) Filter.atTop (nhds (Real.log rhoCramer)) := by
    have h := ((hconst_div (Real.log c₁)).sub (hlog_div.const_mul (3 / 2 : ℝ))).add
      (tendsto_const_nhds (x := Real.log rhoCramer))
    simpa only [mul_zero, sub_zero, zero_add] using h
  have hhi_lim : Filter.Tendsto (fun k : ℕ => Real.log c₂ / (k : ℝ) - (3 / 2 : ℝ) * (Real.log (k : ℝ) / (k : ℝ)) +
      Real.log rhoCramer) Filter.atTop (nhds (Real.log rhoCramer)) := by
    have h := ((hconst_div (Real.log c₂)).sub (hlog_div.const_mul (3 / 2 : ℝ))).add
      (tendsto_const_nhds (x := Real.log rhoCramer))
    simpa only [mul_zero, sub_zero, zero_add] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlo := (hboth k hk).1
    have hpos_lo : 0 < c₁ * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k :=
      mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos hk_pos _)) (pow_pos rhoCramer_pos k)
    have hlog := Real.log_le_log hpos_lo hlo
    rw [Real.log_mul (mul_pos hc₁ (Real.rpow_pos_of_pos hk_pos _)).ne' (pow_pos rhoCramer_pos k).ne',
      Real.log_mul hc₁.ne' (Real.rpow_pos_of_pos hk_pos _).ne',
      Real.log_rpow hk_pos, Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hk_pos.le
    have hrew : (Real.log c₁ + -(3 / 2 : ℝ) * Real.log (k : ℝ) + (k : ℝ) * Real.log rhoCramer) / (k : ℝ) =
        Real.log c₁ / (k : ℝ) - (3 / 2 : ℝ) * (Real.log (k : ℝ) / (k : ℝ)) + Real.log rhoCramer := by
      field_simp [hk_pos.ne']; ring
    linarith only [hdiv, hrew]
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlo := (hboth k hk).1
    have hhi := (hboth k hk).2
    have hsurv_pos : 0 < survProb k :=
      lt_of_lt_of_le (mul_pos (mul_pos hc₁ (Real.rpow_pos_of_pos hk_pos _)) (pow_pos rhoCramer_pos k)) hlo
    have hlog := Real.log_le_log hsurv_pos hhi
    rw [Real.log_mul (mul_pos hc₂ (Real.rpow_pos_of_pos hk_pos _)).ne' (pow_pos rhoCramer_pos k).ne',
      Real.log_mul hc₂.ne' (Real.rpow_pos_of_pos hk_pos _).ne',
      Real.log_rpow hk_pos, Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hk_pos.le
    have hrew : (Real.log c₂ + -(3 / 2 : ℝ) * Real.log (k : ℝ) + (k : ℝ) * Real.log rhoCramer) / (k : ℝ) =
        Real.log c₂ / (k : ℝ) - (3 / 2 : ℝ) * (Real.log (k : ℝ) / (k : ℝ)) + Real.log rhoCramer := by
      field_simp [hk_pos.ne']; ring
    linarith only [hdiv, hrew]

end SpitzerAndThreeThirdsUpperBound

/-! ## Part 4: Sharp Lifting to `ℕ` on `[1, X]`, Sharp `1 / log(2 / ρ_*)` Terras Horizon, & `4.82×`-Past-Terras Shifted-Window Survival Law -/

section SharpHorizonAndPastTerrasLifting

/-- Exact periodicity error bound on `[1, X]`: for any `2^m`-periodic predicate `P : ℕ → Prop`
and any `X ≥ 1`, `|probIcc X P - resProb m P| ≤ 2^m / X`. -/
theorem probIcc_periodic_sub_resProb_le (m : ℕ) (P : ℕ → Prop)
    (hper : ∀ n q : ℕ, P (n + q * 2 ^ m) ↔ P n) {X : ℕ} (hX : 1 ≤ X) :
    |probIcc X P - resProb m P| ≤ (2 : ℝ) ^ m / (X : ℝ) := by
  classical
  have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have h2m_posR : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  set Q : ℕ := X / 2 ^ m
  set R : ℕ := X % 2 ^ m
  have hdiv_mod : Q * 2 ^ m + R = X := by
    have := Nat.div_add_mod X (2 ^ m); rw [mul_comm] at this; exact this
  have hR_lt : R < 2 ^ m := Nat.mod_lt X h2m_pos
  set c_res : ℕ := ((Finset.univ : Finset (Fin (2 ^ m))).filter (fun r => P r.val)).card
  have hres_eq : resProb m P = (c_res : ℝ) / (2 : ℝ) ^ m := by
    unfold resProb; dsimp only [c_res]
  have hcres_le : c_res ≤ 2 ^ m := by
    calc c_res ≤ (Finset.univ : Finset (Fin (2 ^ m))).card := Finset.card_filter_le _ _
      _ = 2 ^ m := by rw [Finset.card_univ, Fintype.card_fin]
  have hres0 : 0 ≤ resProb m P := by rw [hres_eq]; positivity
  have hres1 : resProb m P ≤ 1 := by rw [hres_eq, div_le_one h2m_posR]; exact_mod_cast hcres_le
  -- Partition `Finset.Icc 1 X` into `Q` complete blocks of size `2^m` plus a remainder of size `R`:
  let blk : ℕ → Finset ℕ := fun q => Finset.Icc (q * 2 ^ m + 1) ((q + 1) * 2 ^ m)
  let rem : Finset ℕ := Finset.Icc (Q * 2 ^ m + 1) X
  have hpart : Finset.Icc 1 X = (Finset.range Q).biUnion blk ∪ rem := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, blk, rem]
    constructor
    · rintro ⟨hn1, hnX⟩
      by_cases hlt : n ≤ Q * 2 ^ m
      · left
        refine ⟨(n - 1) / 2 ^ m, ?_, ?_, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul h2m_pos]; omega
        · have := Nat.div_mul_le_self (n - 1) (2 ^ m); omega
        · have := Nat.lt_div_mul_add (a := n - 1) (b := 2 ^ m) h2m_pos
          rw [Nat.add_mul, one_mul]; omega
      · right; exact ⟨by omega, hnX⟩
    · rintro (⟨q, hqQ, h1, h2⟩ | ⟨h1, h2⟩)
      · refine ⟨by omega, ?_⟩
        have hmul : (q + 1) * 2 ^ m ≤ Q * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
        omega
      · exact ⟨by omega, h2⟩
  have hdisj : Disjoint ((Finset.range Q).biUnion blk) rem := by
    rw [Finset.disjoint_left]; intro n h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨q, hqQ, hnq⟩
    have hqlt : q < Q := Finset.mem_range.mp hqQ
    have hle := (Finset.mem_Icc.mp hnq).2
    have hge := (Finset.mem_Icc.mp h2).1
    have hmul : (q + 1) * 2 ^ m ≤ Q * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
    omega
  have hpair : Set.PairwiseDisjoint (↑(Finset.range Q) : Set ℕ) blk := by
    intro q₁ _ q₂ _ hne; show Disjoint (blk q₁) (blk q₂)
    rw [Finset.disjoint_left]; intro n h1 h2
    have ha := Finset.mem_Icc.mp h1; have hb := Finset.mem_Icc.mp h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (q₁ + 1) * 2 ^ m ≤ q₂ * 2 ^ m := Nat.mul_le_mul_right _ (by omega); omega
    · have : (q₂ + 1) * 2 ^ m ≤ q₁ * 2 ^ m := Nat.mul_le_mul_right _ (by omega); omega
  have hblk_card : ∀ q : ℕ, ((blk q).filter P).card = c_res := by
    intro q
    refine Finset.card_bij (fun n _ => (⟨n % 2 ^ m, Nat.mod_lt n h2m_pos⟩ : Fin (2 ^ m))) ?_ ?_ ?_
    · intro n hn
      have hPn : P n := (Finset.mem_filter.mp hn).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq : n = n % 2 ^ m + (n / 2 ^ m) * 2 ^ m := by
        have := Nat.div_add_mod n (2 ^ m); rw [mul_comm] at this; omega
      rw [heq] at hPn; exact (hper _ _).mp hPn
    · intro n₁ h1 n₂ h2 hEq
      have hmod : n₁ % 2 ^ m = n₂ % 2 ^ m := congrArg Fin.val hEq
      have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
      have hb := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1
      have h1_div : n₁ = (n₁ / 2 ^ m) * 2 ^ m + n₁ % 2 ^ m := by
        have := Nat.div_add_mod n₁ (2 ^ m); rw [mul_comm] at this; omega
      have h2_div : n₂ = (n₂ / 2 ^ m) * 2 ^ m + n₂ % 2 ^ m := by
        have := Nat.div_add_mod n₂ (2 ^ m); rw [mul_comm] at this; omega
      have hq1 : n₁ / 2 ^ m = if n₁ % 2 ^ m = 0 then q + 1 else q := by
        split_ifs with h0
        · rw [h0, add_zero] at h1_div
          have hlo : q * 2 ^ m < (n₁ / 2 ^ m) * 2 ^ m := by omega
          have hhi : (n₁ / 2 ^ m) * 2 ^ m ≤ (q + 1) * 2 ^ m := by omega
          have h1' : q < n₁ / 2 ^ m := (Nat.mul_lt_mul_right h2m_pos).mp hlo
          have h2' : n₁ / 2 ^ m ≤ q + 1 := (Nat.mul_le_mul_right_iff h2m_pos).mp hhi
          omega
        · have hmlt : n₁ % 2 ^ m < 2 ^ m := Nat.mod_lt n₁ h2m_pos
          have hlo : q * 2 ^ m ≤ (n₁ / 2 ^ m) * 2 ^ m := by
            by_contra hlt; push Not at hlt
            have : (n₁ / 2 ^ m + 1) * 2 ^ m ≤ q * 2 ^ m :=
              Nat.mul_le_mul_right _ (by have := (Nat.mul_lt_mul_right h2m_pos).mp hlt; omega)
            rw [Nat.add_mul, one_mul] at this; omega
          have hhi : (n₁ / 2 ^ m) * 2 ^ m < (q + 1) * 2 ^ m := by omega
          have h1' : q ≤ n₁ / 2 ^ m := (Nat.mul_le_mul_right_iff h2m_pos).mp hlo
          have h2' : n₁ / 2 ^ m < q + 1 := (Nat.mul_lt_mul_right h2m_pos).mp hhi
          omega
      have hq2 : n₂ / 2 ^ m = if n₂ % 2 ^ m = 0 then q + 1 else q := by
        split_ifs with h0
        · rw [h0, add_zero] at h2_div
          have hlo : q * 2 ^ m < (n₂ / 2 ^ m) * 2 ^ m := by omega
          have hhi : (n₂ / 2 ^ m) * 2 ^ m ≤ (q + 1) * 2 ^ m := by omega
          have h1' : q < n₂ / 2 ^ m := (Nat.mul_lt_mul_right h2m_pos).mp hlo
          have h2' : n₂ / 2 ^ m ≤ q + 1 := (Nat.mul_le_mul_right_iff h2m_pos).mp hhi
          omega
        · have hmlt : n₂ % 2 ^ m < 2 ^ m := Nat.mod_lt n₂ h2m_pos
          have hlo : q * 2 ^ m ≤ (n₂ / 2 ^ m) * 2 ^ m := by
            by_contra hlt; push Not at hlt
            have : (n₂ / 2 ^ m + 1) * 2 ^ m ≤ q * 2 ^ m :=
              Nat.mul_le_mul_right _ (by have := (Nat.mul_lt_mul_right h2m_pos).mp hlt; omega)
            rw [Nat.add_mul, one_mul] at this; omega
          have hhi : (n₂ / 2 ^ m) * 2 ^ m < (q + 1) * 2 ^ m := by omega
          have h1' : q ≤ n₂ / 2 ^ m := (Nat.mul_le_mul_right_iff h2m_pos).mp hlo
          have h2' : n₂ / 2 ^ m < q + 1 := (Nat.mul_lt_mul_right h2m_pos).mp hhi
          omega
      rw [h1_div, h2_div, hq1, hq2, hmod]
    · intro r hr
      have hPr : P r.val := (Finset.mem_filter.mp hr).2
      by_cases hr0 : r.val = 0
      · refine ⟨(q + 1) * 2 ^ m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by rw [Nat.add_mul, one_mul]; omega, le_rfl⟩, ?_⟩,
          Fin.ext (by dsimp only; rw [Nat.mul_mod_left, hr0])⟩
        rw [show (q + 1) * 2 ^ m = 0 + (q + 1) * 2 ^ m by omega, hper]; rwa [hr0] at hPr
      · refine ⟨r.val + q * 2 ^ m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
            by rw [Nat.add_mul, one_mul]; have := r.isLt; omega⟩, (hper _ _).mpr hPr⟩,
          Fin.ext (by dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt])⟩
  have hcount : (((Finset.Icc 1 X).filter P).card : ℝ) =
      (Q : ℝ) * (c_res : ℝ) + ((rem.filter P).card : ℝ) := by
    have hnat : ((Finset.Icc 1 X).filter P).card = Q * c_res + (rem.filter P).card := by
      have hfilt : (Finset.Icc 1 X).filter P = (Finset.range Q).biUnion (fun q => (blk q).filter P) ∪ rem.filter P := by
        rw [hpart, Finset.filter_union, Finset.filter_biUnion]
      have hdisjP : Disjoint ((Finset.range Q).biUnion (fun q => (blk q).filter P)) (rem.filter P) := by
        rw [← Finset.filter_biUnion]; exact Finset.disjoint_filter_filter hdisj
      have hpairP : Set.PairwiseDisjoint (↑(Finset.range Q) : Set ℕ) (fun q => (blk q).filter P) :=
        fun _ h1 _ h2 hne => Finset.disjoint_filter_filter (hpair h1 h2 hne)
      rw [hfilt, Finset.card_union_of_disjoint hdisjP, Finset.card_biUnion hpairP,
        Finset.sum_congr rfl fun q _ => hblk_card q, Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact_mod_cast hnat
  have hrem_card : (rem.filter P).card ≤ R := by
    calc (rem.filter P).card ≤ rem.card := Finset.card_filter_le _ _
      _ = R := by dsimp only [rem]; rw [Nat.card_Icc]; omega
  have hprob_eq : probIcc X P = (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by
    unfold probIcc; congr 2
  have hXR : (X : ℝ) = (Q : ℝ) * (2 : ℝ) ^ m + (R : ℝ) := by exact_mod_cast hdiv_mod.symm
  have hdiff : probIcc X P - resProb m P = (((rem.filter P).card : ℝ) - resProb m P * (R : ℝ)) / (X : ℝ) := by
    have hQc : (Q : ℝ) * (c_res : ℝ) = resProb m P * ((Q : ℝ) * (2 : ℝ) ^ m) := by
      rw [hres_eq]; field_simp [h2m_posR.ne']
    calc probIcc X P - resProb m P
        = ((Q : ℝ) * (c_res : ℝ) + ((rem.filter P).card : ℝ) - resProb m P * (X : ℝ)) / (X : ℝ) := by
          rw [hprob_eq, hcount]; field_simp [hX_posR.ne']
      _ = (((rem.filter P).card : ℝ) - resProb m P * (R : ℝ)) / (X : ℝ) := by
          congr 1; rw [hQc, hXR]; ring
  rw [hdiff, abs_div, abs_of_pos hX_posR]
  apply div_le_div_of_nonneg_right _ hX_posR.le
  have hR_le : (R : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hR_lt.le
  have hrem_leR : ((rem.filter P).card : ℝ) ≤ (R : ℝ) := by exact_mod_cast hrem_card
  have hrem_nn : (0 : ℝ) ≤ ((rem.filter P).card : ℝ) := Nat.cast_nonneg _
  have hR_nn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> nlinarith only [hres0, hres1, hR_le, hrem_leR, hrem_nn, hR_nn]

/-- Exact `mod 2^(t + k)` periodicity of shifted `k`-step survival `fun n => coeffSurvives k (compIter t n)`. -/
theorem coeffSurvives_compIter_periodic (t k n q : ℕ) :
    coeffSurvives k (compIter t (n + q * 2 ^ (t + k))) ↔ coeffSurvives k (compIter t n) := by
  rw [coeffSurvives_iff_mem_survSet, coeffSurvives_iff_mem_survSet]
  have hvec : compParityVec k (compIter t (n + q * 2 ^ (t + k))) = compParityVec k (compIter t n) := by
    funext i
    unfold compParityVec
    rw [← compIter_add, ← compIter_add]
    have h1 := compParityVec_add_pow_two (t + k) n q
    have h2 := congrFun h1 ⟨t + i.val, by omega⟩
    unfold compParityVec at h2; dsimp only at h2
    rwa [add_comm i.val t, mul_comm q]
  rw [hvec]

/-- Exact shifted `mod 2^(t + k)` residue probability equals `survProb k` identically. -/
theorem resProb_coeffSurvives_compIter_eq_survProb (t k : ℕ) :
    resProb (t + k) (fun n => coeffSurvives k (compIter t n)) = survProb k := by
  classical
  have hvec : ∀ n : ℕ, compParityVec k (compIter t n) =
      fun i : Fin k => compParityVec (t + k) n ⟨t + i.val, by omega⟩ := fun n => by
    funext i; unfold compParityVec; rw [← compIter_add, add_comm i.val t]
  have hbij := compParityVec_bijective (t + k)
  let suff : (Fin (t + k) → Bool) → (Fin k → Bool) := fun w i => w ⟨t + i.val, by omega⟩
  have hcard1 : ((Finset.univ : Finset (Fin (2 ^ (t + k)))).filter (fun r => coeffSurvives k (compIter t r.val))).card =
      ((Finset.univ : Finset (Fin (t + k) → Bool)).filter (fun w => suff w ∈ survSet k)).card := by
    refine Finset.card_bij (fun r _ => compParityVec (t + k) r.val) ?_ ?_ ?_
    · intro r hr
      have h1 := (coeffSurvives_iff_mem_survSet k (compIter t r.val)).mp (Finset.mem_filter.mp hr).2
      rw [hvec] at h1; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · intro r₁ _ r₂ _ hEq; exact hbij.1 hEq
    · intro w hw
      obtain ⟨r, hrEq⟩ := hbij.2 w
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hrEq⟩
      rw [coeffSurvives_iff_mem_survSet, hvec]
      change suff (compParityVec (t + k) r.val) ∈ survSet k
      dsimp only at hrEq; rw [hrEq]; exact (Finset.mem_filter.mp hw).2
  have hcard2 : ((Finset.univ : Finset (Fin (t + k) → Bool)).filter (fun w => suff w ∈ survSet k)).card =
      2 ^ t * (survSet k).card := by
    have hsplit : ((Finset.univ : Finset (Fin (t + k) → Bool)).filter (fun w => suff w ∈ survSet k)).card =
        ((Finset.univ : Finset (Fin t → Bool)) ×ˢ survSet k).card := by
      refine Finset.card_bij (fun w _ => ssrwSplitEquiv t k w) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      · intro _ _ _ _ hEq; exact (ssrwSplitEquiv t k).injective hEq
      · intro uv huv
        refine ⟨(ssrwSplitEquiv t k).symm uv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (ssrwSplitEquiv t k).apply_symm_apply uv⟩
        have h2 : suff ((ssrwSplitEquiv t k).symm uv) = uv.2 := congrArg Prod.snd ((ssrwSplitEquiv t k).apply_symm_apply uv)
        rw [h2]; exact (Finset.mem_product.mp huv).2
    rw [hsplit, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  unfold resProb survProb
  have hflt : ((Finset.univ : Finset (Fin (2 ^ (t + k)))).filter (fun r => coeffSurvives k (compIter t r.val))).card =
      2 ^ t * (survSet k).card := hcard1.trans hcard2
  rw [hflt, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  exact mul_div_mul_left _ _ (by positivity)

/-- **Theorem 4.1 (`probIcc_coeffSurvives_compIter_sub_survProb_le`) — Exact `2^(t + k) / X` Lifting Bound**:
for ALL `t k : ℕ` and ALL `X ≥ 1`:
`|probIcc X (fun n => coeffSurvives k (compIter t n)) - survProb k| ≤ 2^(t + k) / X`! -/
theorem probIcc_coeffSurvives_compIter_sub_survProb_le (t k : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    |probIcc X (fun n => coeffSurvives k (compIter t n)) - survProb k| ≤ (2 : ℝ) ^ (t + k) / (X : ℝ) := by
  rw [← resProb_coeffSurvives_compIter_eq_survProb t k]
  exact probIcc_periodic_sub_resProb_le (t + k) (fun n => coeffSurvives k (compIter t n))
    (coeffSurvives_compIter_periodic t k) hX

/-- Unshifted `t = 0` specialization: `|probIcc X (coeffSurvives k) - survProb k| ≤ 2^k / X`. -/
theorem probIcc_coeffSurvives_sub_survProb_le (k : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    |probIcc X (coeffSurvives k) - survProb k| ≤ (2 : ℝ) ^ k / (X : ℝ) := by
  simpa only [compIter_zero, zero_add] using probIcc_coeffSurvives_compIter_sub_survProb_le 0 k hX

/-- Fixed-`k` convergence on `[1, X]`: `probIcc X (coeffSurvives k) → survProb k` as `X → ∞`. -/
theorem tendsto_probIcc_coeffSurvives_fixed_k (k : ℕ) :
    Filter.Tendsto (fun X : ℕ => probIcc X (coeffSurvives k)) Filter.atTop (nhds (survProb k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨⌈(2 : ℝ) ^ k / ε⌉₊ + 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (probIcc_coeffSurvives_sub_survProb_le k hX1) ?_
  rw [div_lt_iff₀ hX_pos]
  have h1 : (2 : ℝ) ^ k / ε < (X : ℝ) := by
    have ha := Nat.le_ceil ((2 : ℝ) ^ k / ε)
    have hb : (⌈(2 : ℝ) ^ k / ε⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast hX
    linarith only [ha, hb]
  linarith only [(div_lt_iff₀ hε).mp h1]

/-- The sharp Terras–Cramér survival horizon constant `c_hor := 1 / log(2 / ρ_*) ≈ 1.37394`
(strictly below Terras's `1 / log 2 ≈ 1.44270`). -/
noncomputable def terrasCramerHorizon : ℝ := 1 / Real.log (2 / rhoCramer)

/-- Tight numerical bounds on `terrasCramerHorizon`: `1.37 < 1 / log(2 / ρ_*) < 1.38 < 1 / log 2`. -/
theorem terrasCramerHorizon_bounds :
    (137 / 100 : ℝ) < terrasCramerHorizon ∧
    terrasCramerHorizon < (138 / 100 : ℝ) ∧
    terrasCramerHorizon < 1 / Real.log 2 := by
  have hrb := rhoCramer_bounds
  have hl2_lo := Real.log_two_gt_d9
  have hl2_hi := Real.log_two_lt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith only [hl2_lo]
  have h2div_gt2 : (2 : ℝ) < 2 / rhoCramer := by
    rw [lt_div_iff₀ rhoCramer_pos]; linarith only [hrb.2]
  have hlog_gt_log2 : Real.log 2 < Real.log (2 / rhoCramer) :=
    Real.log_lt_log (by norm_num) h2div_gt2
  have hlog_pos : 0 < Real.log (2 / rhoCramer) := lt_trans hlog2_pos hlog_gt_log2
  -- Tight bounds on `-log rhoCramer` via `1 - 1/x ≤ log x ≤ x - 1`:
  have hlog_rho_hi : Real.log rhoCramer < -(33 / 1000 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos rhoCramer_pos
    linarith only [h1, hrb.2]
  have hlog_rho_lo : -(365 / 10000 : ℝ) < Real.log rhoCramer := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr rhoCramer_pos)
    rw [Real.log_inv] at h1
    have hinv : rhoCramer⁻¹ < 1000 / 965 := by
      rw [inv_eq_one_div, div_lt_div_iff₀ rhoCramer_pos (by norm_num)]; linarith only [hrb.1]
    linarith only [h1, hinv]
  have hlog_eq : Real.log (2 / rhoCramer) = Real.log 2 - Real.log rhoCramer :=
    Real.log_div (by norm_num) rhoCramer_pos.ne'
  have hlog_lo : (726 / 1000 : ℝ) < Real.log (2 / rhoCramer) := by linarith only [hlog_eq, hl2_lo, hlog_rho_hi]
  have hlog_hi : Real.log (2 / rhoCramer) < (7297 / 10000 : ℝ) := by linarith only [hlog_eq, hl2_hi, hlog_rho_lo]
  unfold terrasCramerHorizon
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hlog_pos]; linarith only [hlog_hi]
  · rw [div_lt_iff₀ hlog_pos]; linarith only [hlog_lo]
  · exact one_div_lt_one_div_of_lt hlog2_pos hlog_gt_log2

/-- **Theorem 4.2 (`collatz_coeffSurvives_shifted_sharp_horizon`) — Sharp Horizon Lifting on `[1, X]`**:
for EVERY `c ≥ 0` and EVERY `c' > 0` satisfying `c * log 2 + c' * log(2 / ρ_*) < 1`,
setting `t(X) := ⌊c * log X⌋₊` and `k(X) := ⌊c' * log X⌋₊`, there exist positive constants `0 < c₁' < c₂'` such that:
1. For all sufficiently large `X`, the exact two-sided `Θ(k^{-3/2} ρ_*^k)` law holds on `[1, X]`,
2. `(1 / k(X)) * log(probIcc X (fun n => coeffSurvives (k(X)) (compIter (t(X)) n))) → log ρ_*` as `X → ∞`! -/
theorem collatz_coeffSurvives_shifted_sharp_horizon {c c' : ℝ}
    (hc : 0 ≤ c) (hc' : 0 < c')
    (hhor : c * Real.log 2 + c' * Real.log (2 / rhoCramer) < 1) :
    ∃ c₁' c₂' : ℝ, 0 < c₁' ∧ 0 < c₂' ∧
      (∀ᶠ X : ℕ in Filter.atTop,
        let t := ⌊c * Real.log (X : ℝ)⌋₊
        let k := ⌊c' * Real.log (X : ℝ)⌋₊
        c₁' * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k ≤
          probIcc X (fun n => coeffSurvives k (compIter t n)) ∧
        probIcc X (fun n => coeffSurvives k (compIter t n)) ≤
          c₂' * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          Real.log (probIcc X (fun n => coeffSurvives ⌊c' * Real.log (X : ℝ)⌋₊ (compIter ⌊c * Real.log (X : ℝ)⌋₊ n))) /
            (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ))
        Filter.atTop (nhds (Real.log rhoCramer)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hboth⟩ := survProb_theta_asymptotic
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_2rho_pos : 0 < Real.log (2 / rhoCramer) := by
    have h2 : (1 : ℝ) < 2 / rhoCramer := by rw [one_lt_div rhoCramer_pos]; linarith only [rhoCramer_pos_and_lt_one.2]
    exact Real.log_pos h2
  set η : ℝ := 1 - (c * Real.log 2 + c' * Real.log (2 / rhoCramer))
  have hη_pos : 0 < η := by dsimp only [η]; linarith only [hhor]
  -- Threshold `U₀` such that for `u = log X ≥ U₀`, `k ≥ 1` and `2^(t+k)/X ≤ (c₁/2) k^(-3/2) ρ_*^k`:
  set M_c : ℝ := max 1 (Real.log (2 / c₁) + (3 / 2 : ℝ) * Real.log (max 1 c'))
  set U₀ : ℝ := max (max (2 / c') 16) (max ((2 * M_c / η) + 1) ((12 / η) ^ (2 : ℕ) + 1))
  have hU₀_ge16 : 16 ≤ U₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  set X₀ : ℕ := ⌈Real.exp U₀⌉₊ + 2
  have hev_two : ∀ X : ℕ, X₀ ≤ X →
      let t := ⌊c * Real.log (X : ℝ)⌋₊
      let k := ⌊c' * Real.log (X : ℝ)⌋₊
      1 ≤ k ∧
      (c₁ / 2) * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k ≤
        probIcc X (fun n => coeffSurvives k (compIter t n)) ∧
      probIcc X (fun n => coeffSurvives k (compIter t n)) ≤
        (c₂ + c₁ / 2) * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k := by
    intro X hX
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    set u : ℝ := Real.log (X : ℝ)
    have hu_ge : U₀ ≤ u := by
      have h1 : Real.exp U₀ ≤ (X : ℝ) := by
        have ha := Nat.le_ceil (Real.exp U₀)
        have hb : (⌈Real.exp U₀⌉₊ : ℝ) + 2 ≤ (X : ℝ) := by exact_mod_cast hX
        linarith only [ha, hb]
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos U₀) h1
    have hu_16 : 16 ≤ u := le_trans hU₀_ge16 hu_ge
    have hu_pos : 0 < u := by linarith only [hu_16]
    set t : ℕ := ⌊c * u⌋₊
    set k : ℕ := ⌊c' * u⌋₊
    have hk1 : 1 ≤ k := by
      have h1 : 2 / c' ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hu_ge)
      have h2 : 2 ≤ c' * u := by have := (div_le_iff₀ hc').mp h1; linarith only [this]
      have h3 := Nat.lt_floor_add_one (c' * u)
      have h4 : (1 : ℝ) ≤ (k : ℝ) := by linarith only [h2, h3]
      exact_mod_cast h4
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have ht_le : (t : ℝ) ≤ c * u := Nat.floor_le (by positivity)
    have hk_le : (k : ℝ) ≤ c' * u := Nat.floor_le (by positivity)
    -- Show `2^(t + k) / X ≤ (c₁ / 2) * k^(-3/2) * ρ_*^k` by taking logarithms:
    have herr_le : (2 : ℝ) ^ (t + k) / (X : ℝ) ≤ (c₁ / 2) * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k := by
      have hlhs_pos : 0 < (2 : ℝ) ^ (t + k) / (X : ℝ) := by positivity
      have hrhs_pos : 0 < (c₁ / 2) * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k :=
        mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hk_pos _)) (pow_pos rhoCramer_pos k)
      rw [← Real.exp_log hlhs_pos, ← Real.exp_log hrhs_pos]
      apply Real.exp_le_exp.mpr
      rw [Real.log_div (by positivity) hX_pos.ne', Real.log_pow,
        Real.log_mul (mul_pos (by positivity) (Real.rpow_pos_of_pos hk_pos _)).ne' (pow_pos rhoCramer_pos k).ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hk_pos _).ne',
        Real.log_rpow hk_pos, Real.log_pow]
      have hlog_c1 : Real.log (c₁ / 2) = -Real.log (2 / c₁) := by
        rw [Real.log_div hc₁.ne' (by norm_num), Real.log_div (by norm_num) hc₁.ne']; ring
      have hlog_k_le : Real.log (k : ℝ) ≤ Real.log (max 1 c') + 2 * Real.sqrt u := by
        have h1 : (k : ℝ) ≤ max 1 c' * u := le_trans hk_le (mul_le_mul_of_nonneg_right (le_max_right _ _) hu_pos.le)
        have h2 := Real.log_le_log hk_pos h1
        rw [Real.log_mul (by positivity) hu_pos.ne'] at h2
        have h3 : Real.log u ≤ 2 * Real.sqrt u := by
          have ha := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
          have hb : Real.log u = 2 * Real.log (Real.sqrt u) := by rw [Real.log_sqrt hu_pos.le]; ring
          linarith only [ha, hb]
        linarith only [h2, h3]
      have h2M : M_c ≤ (η / 2) * u := by
        have h1 : 2 * M_c / η ≤ u := by
          have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hu_ge); linarith only [this]
        have h2 := (div_le_iff₀ hη_pos).mp h1
        linarith only [h2]
      have h3rt : 3 * Real.sqrt u ≤ (η / 2) * u := by
        have h1 : (12 / η) ^ (2 : ℕ) ≤ u := by
          have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu_ge); linarith only [this]
        have h2 : 12 / η ≤ Real.sqrt u := by
          calc 12 / η = Real.sqrt ((12 / η) ^ (2 : ℕ)) := (Real.sqrt_sq (by positivity)).symm
            _ ≤ Real.sqrt u := Real.sqrt_le_sqrt h1
        have h3 : 12 ≤ η * Real.sqrt u := by have := (div_le_iff₀ hη_pos).mp h2; linarith only [this]
        have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
        have hrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
        nlinarith only [h3, hsq, hrt_pos]
      have hM_ge : Real.log (2 / c₁) + (3 / 2 : ℝ) * Real.log (max 1 c') ≤ M_c := le_max_right _ _
      have hlog_2rho : Real.log (2 / rhoCramer) = Real.log 2 - Real.log rhoCramer :=
        Real.log_div (by norm_num) rhoCramer_pos.ne'
      have hcomb_tk : ((t + k : ℕ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log rhoCramer ≤
          (c * Real.log 2 + c' * Real.log (2 / rhoCramer)) * u := by
        rw [Nat.cast_add, add_mul]
        have h1 : (t : ℝ) * Real.log 2 ≤ (c * u) * Real.log 2 := mul_le_mul_of_nonneg_right ht_le hlog2_pos.le
        have h2 : (k : ℝ) * Real.log 2 - (k : ℝ) * Real.log rhoCramer = (k : ℝ) * Real.log (2 / rhoCramer) := by
          rw [hlog_2rho]; ring
        have h3 : (k : ℝ) * Real.log (2 / rhoCramer) ≤ (c' * u) * Real.log (2 / rhoCramer) :=
          mul_le_mul_of_nonneg_right hk_le hlog_2rho_pos.le
        linarith only [h1, h2, h3]
      have hη_eq : (c * Real.log 2 + c' * Real.log (2 / rhoCramer)) * u - u = -(η * u) := by
        dsimp only [η]; ring
      change ((t + k : ℕ) : ℝ) * Real.log 2 - u ≤
        Real.log (c₁ / 2) + -(3 / 2 : ℝ) * Real.log (k : ℝ) + (k : ℝ) * Real.log rhoCramer
      rw [hlog_c1]
      linarith only [hcomb_tk, hη_eq, hlog_k_le, hM_ge, h2M, h3rt]
    have htv := probIcc_coeffSurvives_compIter_sub_survProb_le t k hX1
    have hbd := hboth k hk1
    refine ⟨hk1, ?_, ?_⟩
    · have h1 := (abs_le.mp htv).1; linarith only [h1, herr_le, hbd.1]
    · have h2 := (abs_le.mp htv).2; linarith only [h2, herr_le, hbd.2]
  refine ⟨c₁ / 2, c₂ + c₁ / 2, by positivity, by positivity, ?_, ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop X₀] with X hX
    exact ⟨(hev_two X hX).2.1, (hev_two X hX).2.2⟩
  · -- Deduce `log(probIcc ...) / k(X) → log rhoCramer` from the two-sided bound + `k(X) → ∞`:
    have hk_atTop : Filter.Tendsto (fun X : ℕ => ⌊c' * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      refine ⟨⌈Real.exp (((M : ℝ) + 1) / c')⌉₊ + 2, fun X hX => ?_⟩
      have h1 : Real.exp (((M : ℝ) + 1) / c') ≤ (X : ℝ) := by
        have ha := Nat.le_ceil (Real.exp (((M : ℝ) + 1) / c'))
        have hb : (⌈Real.exp (((M : ℝ) + 1) / c')⌉₊ : ℝ) + 2 ≤ (X : ℝ) := by exact_mod_cast hX
        linarith only [ha, hb]
      have hlog := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at hlog
      have hmul := (div_le_iff₀ hc').mp hlog
      have hfl := Nat.lt_floor_add_one (c' * Real.log (X : ℝ))
      have hM_le : (M : ℝ) ≤ (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) := by linarith only [hmul, hfl]
      exact_mod_cast hM_le
    -- Elementary `log k / k → 0` and `C / k → 0` along `k(X) → ∞`:
    have hlog_div : Filter.Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      refine ⟨⌈4 / ε ^ 2⌉₊ + 1, fun k hk => ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
      have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
        have ha := Real.log_le_sub_one_of_pos hrt_pos
        have hb : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by rw [Real.log_sqrt hk_pos.le]; ring
        linarith only [ha, hb]
      have hdiv_le : Real.log (k : ℝ) / (k : ℝ) ≤ 2 / Real.sqrt (k : ℝ) := by
        have hrt2 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
        calc Real.log (k : ℝ) / (k : ℝ) ≤ (2 * Real.sqrt (k : ℝ)) / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by
              rw [hrt2]; exact div_le_div_of_nonneg_right hlog_le hk_pos.le
          _ = 2 / Real.sqrt (k : ℝ) := by rw [mul_div_mul_right _ _ hrt_pos.ne']
      have hrt_gt : 2 / ε < Real.sqrt (k : ℝ) := by
        have hk_gt : (2 / ε) ^ 2 < (k : ℝ) := by
          have ha := Nat.le_ceil (4 / ε ^ 2)
          have hb : (⌈4 / ε ^ 2⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
          rw [div_pow]; norm_num; linarith only [ha, hb]
        calc 2 / ε = Real.sqrt ((2 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ < Real.sqrt (k : ℝ) := Real.sqrt_lt_sqrt (by positivity) hk_gt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hk_pos.le)]
      exact lt_of_le_of_lt hdiv_le ((div_lt_iff₀ hrt_pos).mpr (by have := (div_lt_iff₀ hε).mp hrt_gt; linarith only [this]))
    have hconst_div : ∀ C : ℝ, Filter.Tendsto (fun k : ℕ => C / (k : ℝ)) Filter.atTop (nhds 0) := by
      intro C; rw [Metric.tendsto_atTop]; intro ε hε
      refine ⟨⌈(|C| + 1) / ε⌉₊ + 1, fun k hk => ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hk_pos, div_lt_iff₀ hk_pos]
      have h1 : (|C| + 1) / ε < (k : ℝ) := by
        have ha := Nat.le_ceil ((|C| + 1) / ε)
        have hb : (⌈(|C| + 1) / ε⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
        linarith only [ha, hb]
      linarith only [(div_lt_iff₀ hε).mp h1]
    have hlo_lim : Filter.Tendsto
        (fun X : ℕ => Real.log (c₁ / 2) / (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) -
          (3 / 2 : ℝ) * (Real.log (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) / (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) +
          Real.log rhoCramer) Filter.atTop (nhds (Real.log rhoCramer)) := by
      have h := (((hconst_div (Real.log (c₁ / 2))).comp hk_atTop).sub
        ((hlog_div.comp hk_atTop).const_mul (3 / 2 : ℝ))).add (tendsto_const_nhds (x := Real.log rhoCramer))
      simpa only [Function.comp_def, mul_zero, sub_zero, zero_add] using h
    have hhi_lim : Filter.Tendsto
        (fun X : ℕ => Real.log (c₂ + c₁ / 2) / (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) -
          (3 / 2 : ℝ) * (Real.log (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) / (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) +
          Real.log rhoCramer) Filter.atTop (nhds (Real.log rhoCramer)) := by
      have h := (((hconst_div (Real.log (c₂ + c₁ / 2))).comp hk_atTop).sub
        ((hlog_div.comp hk_atTop).const_mul (3 / 2 : ℝ))).add (tendsto_const_nhds (x := Real.log rhoCramer))
      simpa only [Function.comp_def, mul_zero, sub_zero, zero_add] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop X₀] with X hX
      obtain ⟨hk1, hlo, _⟩ := hev_two X hX
      set k := ⌊c' * Real.log (X : ℝ)⌋₊
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hpos_lo : 0 < (c₁ / 2) * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k :=
        mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hk_pos _)) (pow_pos rhoCramer_pos k)
      have hlog := Real.log_le_log hpos_lo hlo
      rw [Real.log_mul (mul_pos (by positivity) (Real.rpow_pos_of_pos hk_pos _)).ne' (pow_pos rhoCramer_pos k).ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hk_pos _).ne',
        Real.log_rpow hk_pos, Real.log_pow] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hk_pos.le
      have hrew : (Real.log (c₁ / 2) + -(3 / 2 : ℝ) * Real.log (k : ℝ) + (k : ℝ) * Real.log rhoCramer) / (k : ℝ) =
          Real.log (c₁ / 2) / (k : ℝ) - (3 / 2 : ℝ) * (Real.log (k : ℝ) / (k : ℝ)) + Real.log rhoCramer := by
        field_simp [hk_pos.ne']; ring
      linarith only [hdiv, hrew]
    · filter_upwards [Filter.eventually_ge_atTop X₀] with X hX
      obtain ⟨hk1, hlo, hhi⟩ := hev_two X hX
      set k := ⌊c' * Real.log (X : ℝ)⌋₊
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hpos : 0 < probIcc X (fun n => coeffSurvives k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n)) :=
        lt_of_lt_of_le (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hk_pos _)) (pow_pos rhoCramer_pos k)) hlo
      have hlog := Real.log_le_log hpos hhi
      rw [Real.log_mul (mul_pos (by positivity) (Real.rpow_pos_of_pos hk_pos _)).ne' (pow_pos rhoCramer_pos k).ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hk_pos _).ne',
        Real.log_rpow hk_pos, Real.log_pow] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hk_pos.le
      have hrew : (Real.log (c₂ + c₁ / 2) + -(3 / 2 : ℝ) * Real.log (k : ℝ) + (k : ℝ) * Real.log rhoCramer) / (k : ℝ) =
          Real.log (c₂ + c₁ / 2) / (k : ℝ) - (3 / 2 : ℝ) * (Real.log (k : ℝ) / (k : ℝ)) + Real.log rhoCramer := by
        field_simp [hk_pos.ne']; ring
      linarith only [hdiv, hrew]

/-- **Theorem 4.3 (`collatz_coeffSurvives_sharp_terras_horizon`) — Unshifted Sharp `1 / log(2 / ρ_*)` Terras Horizon Law**:
for EVERY `0 < c' < terrasCramerHorizon` (`= 1 / log(2 / ρ_*) ≈ 1.37394`), setting `k(X) := ⌊c' * log X⌋₊`:
both the exact two-sided `Θ(k^{-3/2} ρ_*^k)` survival law AND the exact Cramér log rate `→ log ρ_*`
hold unconditionally for `probIcc X (coeffSurvives (k(X)))` on `[1, X]`! -/
theorem collatz_coeffSurvives_sharp_terras_horizon {c' : ℝ}
    (hc' : 0 < c') (hc'_lt : c' < terrasCramerHorizon) :
    ∃ c₁' c₂' : ℝ, 0 < c₁' ∧ 0 < c₂' ∧
      (∀ᶠ X : ℕ in Filter.atTop,
        let k := ⌊c' * Real.log (X : ℝ)⌋₊
        c₁' * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k ≤ probIcc X (coeffSurvives k) ∧
        probIcc X (coeffSurvives k) ≤ c₂' * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k) ∧
      Filter.Tendsto
        (fun X : ℕ => Real.log (probIcc X (coeffSurvives ⌊c' * Real.log (X : ℝ)⌋₊)) /
          (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ))
        Filter.atTop (nhds (Real.log rhoCramer)) := by
  have hlog_2rho_pos : 0 < Real.log (2 / rhoCramer) := by
    have h2 : (1 : ℝ) < 2 / rhoCramer := by rw [one_lt_div rhoCramer_pos]; linarith only [rhoCramer_pos_and_lt_one.2]
    exact Real.log_pos h2
  have hhor : (0 : ℝ) * Real.log 2 + c' * Real.log (2 / rhoCramer) < 1 := by
    unfold terrasCramerHorizon at hc'_lt
    rw [zero_mul, zero_add]
    exact (lt_div_iff₀ hlog_2rho_pos).mp hc'_lt
  simpa only [zero_mul, Nat.floor_zero, compIter_zero] using
    collatz_coeffSurvives_shifted_sharp_horizon le_rfl hc' hhor

-- Self-contained private TV coupling machinery (using ONLY committed `CollatzMultiBlockTV` / `CollatzDonskerTightness` /
-- `CollatzLocalTimeAndSignChanges` / `CollatzRenewalAndInspectionParadox`):

private def sliceCoinsTcb (s d : ℕ) (w : Fin (s + 1 + d) → Bool) : Fin d → Bool :=
  fun i => w ⟨s + i.val, by omega⟩

private theorem syracuseVals_take_eq_tcb : ∀ {j N : ℕ}, j ≤ N → ∀ n : ℕ,
    (syracuseVals N n).take j = syracuseVals j n := by
  intro j; induction j with
  | zero => intro N _ n; simp [syracuseVals]
  | succ j ih =>
      intro N hle n
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      simp only [syracuseVals, List.take_succ_cons, ih (N := N') (by omega)]

private theorem syracuseExpSum_ge_idx_tcb {N : ℕ} (hodd : Odd N) :
    ∀ j : ℕ, j ≤ syracuseExpSum j N := by
  intro j; induction j with
  | zero => simp [syracuseExpSum]
  | succ j ih =>
      have hlt : syracuseExpSum j N < syracuseExpSum (j + 1) N :=
        syracuseExpSum_strictMono_of_odd hodd (Nat.lt_succ_self j)
      omega

private theorem compParityVec_compIter_eq_sliceCoins_tcb {N s d : ℕ} (hodd : Odd N) :
    compParityVec d (compIter (s + 1) N) =
      sliceCoinsTcb s d (tupleToCoins (s + 1 + d) (syracuseVals (s + 1 + d) N)) := by
  funext i
  unfold compParityVec sliceCoinsTcb tupleToCoins
  dsimp only
  rw [← compIter_add, add_comm i.val (s + 1), show s + 1 + i.val = s + i.val + 1 by omega]
  have hiff : (compIter (s + i.val + 1) N % 2 = 1) ↔
      ∃ j ∈ Finset.Icc 1 (s + 1 + d), ((syracuseVals (s + 1 + d) N).take j).sum = s + i.val + 1 := by
    rw [← Nat.odd_iff, ← syrHitsHeight_iff_odd_compIter hodd (by omega)]
    unfold syrHitsHeight
    constructor
    · rintro ⟨j, hj1, hjEq⟩
      have hj_le : j ≤ s + 1 + d := by
        have hge := syracuseExpSum_ge_idx_tcb hodd j
        have hi := i.isLt; omega
      refine ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj_le⟩, ?_⟩
      rw [syracuseVals_take_eq_tcb hj_le, syracuseVals_sum_eq_expSum, hjEq]
    · rintro ⟨j, hjMem, hjEq⟩
      rcases Finset.mem_Icc.mp hjMem with ⟨hj1, hj_le⟩
      rw [syracuseVals_take_eq_tcb hj_le, syracuseVals_sum_eq_expSum] at hjEq
      exact ⟨j, hj1, hjEq⟩
  exact decide_eq_decide.mpr hiff

private theorem ssrwProb_sliceCoins_tcb (s d : ℕ) (Q : (Fin d → Bool) → Prop) :
    ssrwProb (s + 1 + d) (fun w => Q (sliceCoinsTcb s d w)) = ssrwProb d Q := by
  classical
  unfold ssrwProb
  let enc : (Fin (s + 1 + d) → Bool) → (Fin d → Bool) × (Fin (s + 1) → Bool) :=
    fun w => (sliceCoinsTcb s d w, fun j : Fin (s + 1) =>
      if h : j.val < s then w ⟨j.val, by omega⟩ else w ⟨s + d, by omega⟩)
  let dec : (Fin d → Bool) × (Fin (s + 1) → Bool) → (Fin (s + 1 + d) → Bool) :=
    fun p i =>
      if h1 : i.val < s then p.2 ⟨i.val, by omega⟩
      else if h2 : i.val < s + d then p.1 ⟨i.val - s, by omega⟩
      else p.2 ⟨s, by omega⟩
  have hleft : ∀ w, dec (enc w) = w := by
    intro w; funext i; dsimp only [dec, enc, sliceCoinsTcb]
    by_cases h1 : i.val < s
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : i.val < s + d
      · simp only [h1, h2, ↓reduceDIte]; congr 1; ext; dsimp; omega
      · have hnot : ¬ (s < s) := Nat.lt_irrefl s
        simp only [h1, h2, hnot, ↓reduceDIte]; congr 1; ext; dsimp; have := i.isLt; omega
  have hright : ∀ p, enc (dec p) = p := by
    intro p; rcases p with ⟨u, v⟩
    ext i
    · dsimp only [enc, dec, sliceCoinsTcb]
      have h1 : ¬ (s + i.val < s) := by omega
      have h2 : s + i.val < s + d := by have := i.isLt; omega
      simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    · dsimp only [enc, dec]
      by_cases hj : i.val < s
      · simp only [hj, ↓reduceDIte]
      · have h1 : ¬ (s + d < s) := by omega
        have h2 : ¬ (s + d < s + d) := Nat.lt_irrefl _
        simp only [hj, h1, h2, ↓reduceDIte]; congr 1; ext; dsimp; have := i.isLt; omega
  have hcard : ((Finset.univ : Finset (Fin (s + 1 + d) → Bool)).filter (fun w => Q (sliceCoinsTcb s d w))).card =
      ((Finset.univ : Finset (Fin d → Bool)).filter Q).card * 2 ^ (s + 1) := by
    have hbij : ((Finset.univ : Finset (Fin (s + 1 + d) → Bool)).filter (fun w => Q (sliceCoinsTcb s d w))).card =
        (((Finset.univ : Finset (Fin d → Bool)).filter Q) ×ˢ
          (Finset.univ : Finset (Fin (s + 1) → Bool))).card := by
      refine Finset.card_bij (fun w _ => enc w) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _⟩
      · intro w₁ _ w₂ _ hEq; have := congrArg dec hEq; rwa [hleft, hleft] at this
      · intro p hp
        refine ⟨dec p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hright p⟩
        have heq : sliceCoinsTcb s d (dec p) = p.1 := congrArg Prod.fst (hright p)
        rw [heq]; exact (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hflt1 : (((Finset.univ : Finset (Fin (s + 1 + d) → Bool)).filter (fun w => Q (sliceCoinsTcb s d w))).card : ℝ) =
      (((Finset.univ : Finset (Fin d → Bool)).filter Q).card : ℝ) * (2 : ℝ) ^ (s + 1) := by
    exact_mod_cast hcard
  rw [hflt1, pow_add (2 : ℝ) (s + 1) d, mul_comm ((2 : ℝ) ^ (s + 1)) ((2 : ℝ) ^ d),
    mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ (s + 1) ≠ 0)]

private theorem exp_neg_le_factorial_div_pow_tcb (A : ℕ) {α u : ℝ} (hα : 0 < α) (hu : 0 < u) :
    Real.exp (-(α * u)) ≤ ((A.factorial : ℝ) / α ^ A) * u ^ (-(A : ℝ)) := by
  have hy_pos : 0 < α * u := mul_pos hα hu
  have hsum := Real.sum_le_exp_of_nonneg hy_pos.le (A + 1)
  have hterm : (α * u) ^ A / (A.factorial : ℝ) ≤ Real.exp (α * u) :=
    le_trans (Finset.single_le_sum (f := fun i => (α * u) ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hy_pos.le i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self A))) hsum
  have hfact_pos : (0 : ℝ) < (A.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos A)
  have hpow_pos : (0 : ℝ) < (α * u) ^ A := pow_pos hy_pos A
  rw [Real.exp_neg, Real.rpow_neg hu.le, Real.rpow_natCast]
  have hinv : (Real.exp (α * u))⁻¹ ≤ (A.factorial : ℝ) / (α * u) ^ A := by
    rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hpow_pos]
    have := (div_le_iff₀ hfact_pos).mp hterm; linarith
  calc (Real.exp (α * u))⁻¹ ≤ (A.factorial : ℝ) / (α * u) ^ A := hinv
    _ = ((A.factorial : ℝ) / α ^ A) * (u ^ A)⁻¹ := by
        rw [mul_pow]; field_simp [(pow_pos hα A).ne', (pow_pos hu A).ne']

private theorem log_le_four_rpow_quarter_tcb {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu (1 / 4 : ℝ))
  rw [Real.log_rpow hu] at h1; linarith

private theorem exists_log_scale_threshold_tcb (A : ℕ) {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) (L₀ : ℝ) :
    ∃ U₀ : ℝ, 1000 ≤ U₀ ∧
      ∀ u : ℝ, U₀ ≤ u →
        L₀ ≤ δ * u ∧ 1000 ≤ δ * u ∧
        (((⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * Real.log 2 ≤ δ * u) ∧
        D * Real.sqrt (u * Real.log u) ≤ δ * u ∧
        Real.log 2 ≤ δ * u := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  let B1 : ℝ := max (L₀ / δ) (1000 / δ)
  let B2 : ℝ := max ((4 * ((A : ℝ) + 2) / δ) ^ (4 : ℕ)) ((2 * D / δ) ^ (8 : ℕ))
  let U₀ : ℝ := max (max B1 B2) 1000
  refine ⟨U₀, le_max_right _ _, fun u hu => ?_⟩
  have hu_1000 : 1000 ≤ u := le_trans (le_max_right _ _) hu
  have hu_pos : 0 < u := by linarith
  have hu_ge1 : 1 ≤ u := by linarith
  have hB1 : B1 ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hu)
  have hB2 : B2 ≤ u := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hu)
  have hL0 : L₀ ≤ δ * u := by have h := (div_le_iff₀ hδ).mp (le_trans (le_max_left _ _) hB1); linarith only [h]
  have h1000 : 1000 ≤ δ * u := by have h := (div_le_iff₀ hδ).mp (le_trans (le_max_right _ _) hB1); linarith only [h]
  have hlog2_small : Real.log 2 ≤ δ * u := by linarith only [hlog2_le1, h1000]
  have hlog_u_le : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter_tcb hu_pos
  have hK_bound : (((⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ + 1 : ℕ) : ℝ) * Real.log 2) ≤ δ * u := by
    have hfl : (⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ : ℝ) ≤
        ((A : ℝ) + 1) * Real.log u / Real.log 2 := Nat.floor_le (by have := Real.log_nonneg hu_ge1; positivity)
    have h1 : (((⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ + 1 : ℕ) : ℝ)) * Real.log 2 ≤
        ((A : ℝ) + 1) * Real.log u + Real.log 2 := by
      push_cast; rw [add_mul, one_mul]
      have hmul := (mul_le_mul_iff_of_pos_right hlog2_pos).mpr hfl
      rw [div_mul_cancel₀ _ hlog2_pos.ne'] at hmul; linarith only [hmul]
    have hU2 : (4 * ((A : ℝ) + 2) / δ) ^ (4 : ℕ) ≤ u := le_trans (le_max_left _ _) hB2
    have hroot : 4 * ((A : ℝ) + 2) / δ ≤ u ^ (1 / 4 : ℝ) := by
      have hpow : (4 * ((A : ℝ) + 2) / δ) ^ (4 : ℕ) ≤ (u ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hu_pos.le]; norm_num; exact hU2
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
    have hu14_ge2 : (2 : ℝ) ≤ u ^ (1 / 4 : ℝ) := by
      have hpow : (2 : ℝ) ^ (4 : ℕ) ≤ (u ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hu_pos.le]; norm_num; linarith only [hu_1000]
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
    have h34_ge : 2 * u ^ (1 / 4 : ℝ) ≤ u ^ (3 / 4 : ℝ) := by
      have hpow : u ^ (3 / 4 : ℝ) = u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]; norm_num
      rw [hpow]; have hpos14 := Real.rpow_pos_of_pos hu_pos (1 / 4 : ℝ); nlinarith only [hu14_ge2, hpos14]
    have hu_split : u ^ (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ) = u := by rw [← Real.rpow_add hu_pos]; norm_num
    have hprod : (4 * ((A : ℝ) + 2) / δ) * (2 * u ^ (1 / 4 : ℝ)) ≤ u :=
      le_trans (mul_le_mul hroot h34_ge (by positivity) (by positivity)) hu_split.le
    have hmul_δ := mul_le_mul_of_nonneg_left hprod hδ.le
    rw [← mul_assoc, mul_div_cancel₀ _ hδ.ne'] at hmul_δ
    have h2 : ((A : ℝ) + 1) * Real.log u ≤ (δ / 2) * u := by
      have h3 := mul_le_mul_of_nonneg_left hlog_u_le (show 0 ≤ (A : ℝ) + 1 by positivity)
      have hpos14 := Real.rpow_pos_of_pos hu_pos (1 / 4 : ℝ)
      nlinarith only [h3, hmul_δ, hpos14]
    linarith only [h1, h2, hlog2_le1, h1000]
  have hDA_bound : D * Real.sqrt (u * Real.log u) ≤ δ * u := by
    have hU3 : (2 * D / δ) ^ (8 : ℕ) ≤ u := le_trans (le_max_right _ _) hB2
    have hroot : 2 * D / δ ≤ u ^ (1 / 8 : ℝ) := by
      have hpow : (2 * D / δ) ^ (8 : ℕ) ≤ (u ^ (1 / 8 : ℝ)) ^ (8 : ℕ) := by
        rw [← Real.rpow_natCast (u ^ (1 / 8 : ℝ)) 8, ← Real.rpow_mul hu_pos.le]; norm_num; exact hU3
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
    have hu_mul : u * u ^ (1 / 4 : ℝ) = u ^ (5 / 4 : ℝ) := by
      calc u * u ^ (1 / 4 : ℝ) = u ^ (1 : ℝ) * u ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
        _ = u ^ ((1 : ℝ) + 1 / 4) := (Real.rpow_add hu_pos 1 (1 / 4)).symm
        _ = u ^ (5 / 4 : ℝ) := by norm_num
    have hsq : u * Real.log u ≤ (2 * u ^ (5 / 8 : ℝ)) ^ 2 := by
      calc u * Real.log u ≤ u * (4 * u ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hlog_u_le hu_pos.le
        _ = 4 * u ^ (5 / 4 : ℝ) := by linarith only [hu_mul]
        _ = (2 * u ^ (5 / 8 : ℝ)) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast (u ^ (5 / 8 : ℝ)) 2, ← Real.rpow_mul hu_pos.le]; norm_num
    have hsqrt_le : Real.sqrt (u * Real.log u) ≤ 2 * u ^ (5 / 8 : ℝ) :=
      le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq (by positivity)])
    have h58_le : u ^ (5 / 8 : ℝ) ≤ u ^ (7 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu_ge1 (by norm_num)
    have hu_split : u ^ (1 / 8 : ℝ) * u ^ (7 / 8 : ℝ) = u := by rw [← Real.rpow_add hu_pos]; norm_num
    have hprod : (2 * D / δ) * u ^ (5 / 8 : ℝ) ≤ u :=
      le_trans (mul_le_mul hroot h58_le (by positivity) (by positivity)) hu_split.le
    have hmul_δ := mul_le_mul_of_nonneg_left hprod hδ.le
    rw [← mul_assoc, mul_div_cancel₀ _ hδ.ne'] at hmul_δ
    have hmul_D := mul_le_mul_of_nonneg_left hsqrt_le hD.le
    linarith only [hmul_δ, hmul_D]
  exact ⟨hL0, h1000, hK_bound, hDA_bound, hlog2_small⟩

private theorem three_pow_le_exp_tenth_log_tcb {Y m' : ℕ} {ρ : ℝ}
    (hlogY : 1000 ≤ Real.log (Y : ℝ))
    (hm' : m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊) :
    8 * 3 ^ m' ≤ Y ∧ m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ := by
  have hY_posR : (0 : ℝ) < (Y : ℝ) := by
    by_contra hle
    have hY0 : Y = 0 := by exact_mod_cast le_antisymm (not_lt.mp hle) (Nat.cast_nonneg Y)
    subst hY0; norm_num at hlogY
  have hm'_le_fl : m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ := by
    refine le_trans hm' (Nat.floor_mono (Real.sqrt_le_sqrt ?_))
    have : min 1 (100 * ρ) ≤ 1 := min_le_left _ _; nlinarith
  have hm'_le_sqrt : (m' : ℝ) ≤ Real.sqrt (Real.log (Y : ℝ)) :=
    le_trans (Nat.cast_le.mpr hm'_le_fl) (Nat.floor_le (Real.sqrt_nonneg _))
  have hlog3 : Real.log 3 ≤ 2 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hsqrt_le : Real.sqrt (Real.log (Y : ℝ)) ≤ Real.log (Y : ℝ) / 30 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hm'log3 : (m' : ℝ) * Real.log 3 ≤ (1 / 10 : ℝ) * Real.log (Y : ℝ) := by
    have hnn : (0 : ℝ) ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have := mul_le_mul hm'_le_sqrt hlog3 hnn (Real.sqrt_nonneg _); linarith
  have hle_exp : ((3 ^ m' : ℕ) : ℝ) ≤ Real.exp ((1 / 10 : ℝ) * Real.log (Y : ℝ)) := by
    rw [show ((3 ^ m' : ℕ) : ℝ) = Real.exp ((m' : ℝ) * Real.log 3) by
      rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]]
    exact Real.exp_le_exp.mpr hm'log3
  have h8Y : 8 * 3 ^ m' ≤ Y := by
    have hlog8 : Real.log 8 ≤ 8 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8); linarith
    have hexp := Real.exp_le_exp.mpr (show Real.log 8 + (1 / 10 : ℝ) * Real.log (Y : ℝ) ≤ Real.log (Y : ℝ) by linarith)
    rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hY_posR] at hexp
    have h8_le : 8 * ((3 ^ m' : ℕ) : ℝ) ≤ (Y : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hle_exp (by norm_num)) hexp
    exact_mod_cast h8_le
  exact ⟨h8Y, hm'_le_fl⟩

private theorem syrSumExp_indicator_const_tcb (m : ℕ) (E : ℕ → Prop) [DecidablePred E] {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    syrSumExp m (fun S => if E S then c else 0) = c * syrSumLaw m E := by
  have htrunc : ∀ L : ℕ,
      syrSumExpTrunc m (fun S => if E S then c else 0) L = c * syrSumLawTrunc m E L := by
    intro L; unfold syrSumExpTrunc syrSumLawTrunc
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hE : E S
    · simp only [hE, ↓reduceIte, mul_comm]
    · simp only [hE, ↓reduceIte, mul_zero]
  have hv1 : ∀ S : ℕ, (if E S then c else 0) ≤ 1 := fun S => by split_ifs <;> linarith
  apply le_antisymm
  · unfold syrSumExp; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩; rw [htrunc L]
    exact mul_le_mul_of_nonneg_left (le_csSup (syrSumLawTrunc_bddAbove m E) ⟨L, rfl⟩) hc0
  · by_cases hc_eq : c = 0
    · subst hc_eq; rw [zero_mul]; exact syrSumExp_nonneg m (fun S => by split_ifs <;> norm_num) hv1
    · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
      rw [← le_div_iff₀' hc_pos]; unfold syrSumLaw
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨L, rfl⟩; rw [le_div_iff₀' hc_pos, ← htrunc L]
      exact syrSumExpTrunc_le_syrSumExp m hv1 L

private theorem syrSumLaw_not_abs_le_chernoff_tcb {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 ≤ lam) :
    syrSumLaw m (fun S => ¬ (|(S : ℝ) - 2 * (m : ℝ)| ≤ lam)) ≤
      2 * (Real.exp (-(lam ^ 2 / (12 * (m : ℝ)))) + Real.exp (-(lam / 6))) := by
  set M_cut : ℕ := ⌊2 * (m : ℝ) + lam⌋₊ + 1
  have hM_gt : 2 * (m : ℝ) + lam < (M_cut : ℝ) := by dsimp only [M_cut]; push_cast; exact Nat.lt_floor_add_one _
  have hch := syrSumProb_two_sided_chernoff (M := M_cut) hm hlam hM_gt
  have hgood_ge :
      ∑ S ∈ (Finset.range M_cut).filter (fun S : ℕ => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam), syrSumProb m S ≤
        syrSumLaw m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam) := by
    have htr : syrSumLawTrunc m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam) M_cut ≤
        syrSumLaw m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam) :=
      le_csSup (syrSumLawTrunc_bddAbove m _) ⟨M_cut, rfl⟩
    have heq : ∑ S ∈ (Finset.range M_cut).filter (fun S : ℕ => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam), syrSumProb m S =
        syrSumLawTrunc m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam) M_cut := by
      unfold syrSumLawTrunc; exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ => rfl
    linarith only [htr, heq]
  have hcompl := syrSumLaw_add_compl m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam)
  linarith

private theorem probDyadicOddMod3_zero_of_forall_tcb {Y m' : ℕ} {Z' : ZMod (3 ^ m')} {P : ℕ → Prop}
    (h : ∀ N ∈ dyadicOddMod3 Y m' Z', ¬ P N) : probDyadicOddMod3 Y m' Z' P = 0 := by
  rw [probDyadicOddMod3_congr Y m' Z' (F := fun _ => False) fun N hN => by simp [h N hN]]
  unfold probDyadicOddMod3; simp

private theorem probDyadicOddMod3_symm_diff_le_tcb (X m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀))
    {E₁ E₂ Bad : ℕ → Prop}
    (hagree : ∀ N ∈ dyadicOddMod3 X m₀ Z₀, ¬ Bad N → (E₁ N ↔ E₂ N)) :
    |probDyadicOddMod3 X m₀ Z₀ E₁ - probDyadicOddMod3 X m₀ Z₀ E₂| ≤
      probDyadicOddMod3 X m₀ Z₀ Bad := by
  classical
  have hdir : ∀ F₁ F₂ : ℕ → Prop,
      (∀ N ∈ dyadicOddMod3 X m₀ Z₀, F₁ N → F₂ N ∨ Bad N) →
      probDyadicOddMod3 X m₀ Z₀ F₁ ≤ probDyadicOddMod3 X m₀ Z₀ F₂ + probDyadicOddMod3 X m₀ Z₀ Bad := by
    intro F₁ F₂ himp; unfold probDyadicOddMod3; rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hsub : (dyadicOddMod3 X m₀ Z₀).filter F₁ ⊆
        (dyadicOddMod3 X m₀ Z₀).filter F₂ ∪ (dyadicOddMod3 X m₀ Z₀).filter Bad := by
      intro N hN; simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
      rcases himp N hN.1 hN.2 with h2 | hb
      · exact Or.inl ⟨hN.1, h2⟩
      · exact Or.inr ⟨hN.1, hb⟩
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have h1 := hdir E₁ E₂ fun N hN h1 => by
    by_cases hb : Bad N
    · exact Or.inr hb
    · exact Or.inl ((hagree N hN hb).mp h1)
  have h2 := hdir E₂ E₁ fun N hN h2 => by
    by_cases hb : Bad N
    · exact Or.inr hb
    · exact Or.inl ((hagree N hN hb).mpr h2)
  rw [abs_le]; constructor <;> linarith

private theorem compIter_two_pow_mul_tcb (v N : ℕ) : compIter v (2 ^ v * N) = N := by
  induction v with
  | zero => simp [compIter_zero]
  | succ v ih =>
      rw [compIter_succ, pow_succ', mul_assoc, compStep_even (by omega),
        Nat.mul_div_right _ (by decide)]
      exact ih

private theorem twoVal_two_pow_mul_odd_tcb {M : ℕ} (hModd : Odd M) (v : ℕ) :
    twoVal (2 ^ v * M) = v := by
  induction v with
  | zero => rw [pow_zero, one_mul]; exact twoVal_odd (Nat.odd_iff.mp hModd)
  | succ v ih =>
      have hMpos : 0 < M := by rcases hModd with ⟨k, rfl⟩; omega
      have hne : 2 * (2 ^ v * M) ≠ 0 := by positivity
      rw [pow_succ', mul_assoc, twoVal_even hne (by omega), Nat.mul_div_right _ (by decide), ih]

private theorem probIcc_sub_le_of_oddIcc_pow_two_tcb {X K : ℕ} (hX1 : 1 ≤ X) (P : ℕ → Prop) {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hshells : ∀ v < K, |probOddIcc (X / 2 ^ v) (fun M => P (2 ^ v * M)) - p| ≤ ε) :
    |probIcc X P - p| ≤ ε + 1 / (2 : ℝ) ^ K := by
  classical
  let S_v : ℕ → Finset ℕ := fun v => (oddIcc (X / 2 ^ v)).image (fun M => 2 ^ v * M)
  let S_hi : Finset ℕ := (Finset.Icc 1 X).filter (fun n => K ≤ twoVal n)
  have hinj : ∀ v, Set.InjOn (fun M : ℕ => 2 ^ v * M) ↑(oddIcc (X / 2 ^ v)) := by
    intro v M₁ _ M₂ _ hEq; exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hEq
  have hS_v_mem : ∀ v n, n ∈ S_v v ↔ n ∈ Finset.Icc 1 X ∧ twoVal n = v := by
    intro v n; constructor
    · intro hn; rcases Finset.mem_image.mp hn with ⟨M, hM, rfl⟩
      rcases Finset.mem_filter.mp hM with ⟨hMIcc, hModd⟩
      rcases Finset.mem_Icc.mp hMIcc with ⟨hM1, hMle⟩
      have h2pos : 0 < 2 ^ v := Nat.two_pow_pos v
      have hprod_le : 2 ^ v * M ≤ X := le_trans (Nat.mul_le_mul_left (2 ^ v) hMle) (Nat.mul_div_le X (2 ^ v))
      exact ⟨Finset.mem_Icc.mpr ⟨by nlinarith, hprod_le⟩, twoVal_two_pow_mul_odd_tcb hModd v⟩
    · rintro ⟨hnIcc, htv⟩; rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
      refine Finset.mem_image.mpr ⟨stripTwos n, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨stripTwos_pos hn1, ?_⟩,
          Nat.odd_iff.mpr (stripTwos_mod_two hn1)⟩
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos v), mul_comm, ← htv, twoVal_mul_stripTwos]; exact hnX
      · rw [← htv, twoVal_mul_stripTwos]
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
    rw [Finset.disjoint_left]; intro n hhi hbi
    have hge : K ≤ twoVal n := (Finset.mem_filter.mp hhi).2
    rcases Finset.mem_biUnion.mp hbi with ⟨v, hv, hnv⟩
    have hlt : v < K := Finset.mem_range.mp hv
    have heq : twoVal n = v := ((hS_v_mem v n).mp hnv).2; omega
  have hpair : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S_v := by
    intro v₁ _ v₂ _ hne; show Disjoint (S_v v₁) (S_v v₂)
    rw [Finset.disjoint_left]; intro n hn₁ hn₂
    exact hne (((hS_v_mem v₁ n).mp hn₁).2.symm.trans ((hS_v_mem v₂ n).mp hn₂).2)
  have hcard_Sv : ∀ v, (S_v v).card = (oddIcc (X / 2 ^ v)).card := fun v => Finset.card_image_of_injOn (hinj v)
  have hcard_Sv_P : ∀ v, ((S_v v).filter P).card = ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card := by
    intro v
    have hfilt : (S_v v).filter P = ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).image (fun M => 2 ^ v * M) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_image, S_v]
      exact ⟨fun ⟨⟨M, hM, hEq⟩, hp⟩ => ⟨M, ⟨hM, hEq ▸ hp⟩, hEq⟩, fun ⟨M, ⟨hM, hp⟩, hEq⟩ => ⟨⟨M, hM, hEq⟩, hEq ▸ hp⟩⟩
    rw [hfilt]; exact Finset.card_image_of_injOn ((hinj v).mono fun M hM => (Finset.mem_filter.mp hM).1)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hcard_total : (X : ℝ) = (S_hi.card : ℝ) + ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
    have hnat : X = S_hi.card + ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card := by
      calc X = (Finset.Icc 1 X).card := by rw [Nat.card_Icc]; omega
        _ = S_hi.card + ∑ v ∈ Finset.range K, (S_v v).card := by
            rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
        _ = S_hi.card + ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card := by
            congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv v
    exact_mod_cast hnat
  have hcard_P : (((Finset.Icc 1 X).filter P).card : ℝ) =
      ((S_hi.filter P).card : ℝ) +
        ∑ v ∈ Finset.range K, (((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) := by
    have hpartP : (Finset.Icc 1 X).filter P =
        S_hi.filter P ∪ (Finset.range K).biUnion (fun v => (S_v v).filter P) := by
      rw [hpart, Finset.filter_union, Finset.filter_biUnion]
    have hdisjP : Disjoint (S_hi.filter P) ((Finset.range K).biUnion (fun v => (S_v v).filter P)) := by
      rw [← Finset.filter_biUnion]; exact Finset.disjoint_filter_filter hdisj
    have hpairP : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun v => (S_v v).filter P) :=
      fun _ hv₁ _ hv₂ hne => Finset.disjoint_filter_filter (hpair hv₁ hv₂ hne)
    have hnat : ((Finset.Icc 1 X).filter P).card =
        (S_hi.filter P).card + ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card := by
      calc ((Finset.Icc 1 X).filter P).card
          = (S_hi.filter P).card + ∑ v ∈ Finset.range K, ((S_v v).filter P).card := by
              rw [hpartP, Finset.card_union_of_disjoint hdisjP, Finset.card_biUnion hpairP]
        _ = (S_hi.filter P).card + ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card := by
              congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv_P v
    exact_mod_cast hnat
  have hShi_le : (S_hi.card : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K := by
    have hsub : S_hi ⊆ (Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q) := by
      intro n hn; simp only [S_hi, Finset.mem_filter, Finset.mem_Icc] at hn
      have hdvd : 2 ^ K ∣ n := ⟨2 ^ (twoVal n - K) * stripTwos n, by
        calc n = 2 ^ twoVal n * stripTwos n := (twoVal_mul_stripTwos n).symm
          _ = 2 ^ (K + (twoVal n - K)) * stripTwos n := by rw [show K + (twoVal n - K) = twoVal n by omega]
          _ = 2 ^ K * (2 ^ (twoVal n - K) * stripTwos n) := by rw [pow_add, mul_assoc]⟩
      rcases hdvd with ⟨q, rfl⟩
      simp only [Finset.mem_image, Finset.mem_Icc]
      refine ⟨q, ⟨Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hn.1.1),
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos K)).mpr (by rw [mul_comm]; exact hn.1.2)⟩, rfl⟩
    have hcard_le : S_hi.card ≤ X / 2 ^ K :=
      le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast le_trans (Nat.mul_le_mul_right _ hcard_le) (Nat.div_mul_le_self X (2 ^ K))
  have hprob_eq : probIcc X P = (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by
    unfold probIcc; congr 2
  rw [hprob_eq]
  have hnum_diff : |(((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ)| ≤ ε * (X : ℝ) + (S_hi.card : ℝ) := by
    have hshell_diff : ∀ v ∈ Finset.range K,
        |(((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
          p * ((oddIcc (X / 2 ^ v)).card : ℝ)| ≤ ε * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
      intro v hv; have hvK : v < K := Finset.mem_range.mp hv
      by_cases h0 : (oddIcc (X / 2 ^ v)).card = 0
      · have hflt0 : ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card = 0 :=
          Nat.eq_zero_of_le_zero (h0 ▸ Finset.card_filter_le _ _)
        simp [h0, hflt0]
      · have hc_pos : (0 : ℝ) < ((oddIcc (X / 2 ^ v)).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hsh := hshells v hvK; unfold probOddIcc at hsh
        have hcongr_v : (((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) /
            ((oddIcc (X / 2 ^ v)).card : ℝ) - p =
          ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
            p * ((oddIcc (X / 2 ^ v)).card : ℝ)) / ((oddIcc (X / 2 ^ v)).card : ℝ) := by
          rw [sub_div, mul_div_cancel_right₀ _ hc_pos.ne']
        have hsh' : |((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
            p * ((oddIcc (X / 2 ^ v)).card : ℝ)) / ((oddIcc (X / 2 ^ v)).card : ℝ)| ≤ ε := by
          rw [← hcongr_v]; convert hsh using 3
        rwa [abs_div, abs_of_pos hc_pos, div_le_iff₀ hc_pos] at hsh'
    have hhi_diff : |((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ)| ≤ (S_hi.card : ℝ) := by
      have h1 : ((S_hi.filter P).card : ℝ) ≤ (S_hi.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      have h2 : (0 : ℝ) ≤ ((S_hi.filter P).card : ℝ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ (S_hi.card : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> nlinarith
    have hdecomp : (((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ) =
        (((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ)) +
          ∑ v ∈ Finset.range K,
            ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
              p * ((oddIcc (X / 2 ^ v)).card : ℝ)) := by
      rw [hcard_P, hcard_total, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hdecomp]
    calc _ ≤ |((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ)| +
            ∑ v ∈ Finset.range K,
              |(((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
                p * ((oddIcc (X / 2 ^ v)).card : ℝ)| :=
          le_trans (abs_add_le _ _) (add_le_add_right (Finset.abs_sum_le_sum_abs _ (Finset.range K)) _)
      _ ≤ (S_hi.card : ℝ) + ∑ v ∈ Finset.range K, ε * ((oddIcc (X / 2 ^ v)).card : ℝ) :=
          add_le_add hhi_diff (Finset.sum_le_sum hshell_diff)
      _ = (S_hi.card : ℝ) + ε * ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ ε * (X : ℝ) + (S_hi.card : ℝ) := by
          have hsum_le : ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
            have : (0 : ℝ) ≤ (S_hi.card : ℝ) := Nat.cast_nonneg _; linarith
          nlinarith
  have hrew : (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) - p =
      ((((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ)) / (X : ℝ) := by field_simp [hX_pos.ne']
  rw [hrew, abs_div, abs_of_pos hX_pos, div_le_iff₀ hX_pos]
  have h1 : (ε + 1 / (2 : ℝ) ^ K) * (X : ℝ) = ε * (X : ℝ) + (X : ℝ) / (2 : ℝ) ^ K := by ring
  rw [h1]; linarith

private theorem compParityVec_shifted_tv_past_terras_tcb (A : ℕ) (hA : 1 ≤ A)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X d : ℕ}, 2 ≤ X →
        d ≤ ⌊((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * Real.log (X : ℝ) / Real.log 2⌋₊ →
        ∀ Q : (Fin d → Bool) → Prop,
          |probIcc X (fun n => Q (compParityVec d (compIter ⌊c * Real.log (X : ℝ)⌋₊ n))) -
            ssrwProb d Q| ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  classical
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  have hc_half_lt : (c / 2) * Real.log (4 / 3 : ℝ) < 1 := by
    have h1 := (lt_div_iff₀ hlog43_pos).mp hclt; linarith
  set δ_gap : ℝ := (1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 5
  have hδ_pos : 0 < δ_gap := by dsimp only [δ_gap]; linarith
  have hδ_le_fifth : δ_gap ≤ 1 / 5 := by dsimp only [δ_gap]; nlinarith [mul_pos hc0 hlog43_pos]
  set δ_syr : ℝ := min (c / 10) (δ_gap / (20 * Real.log 2))
  have hδsyr_pos : 0 < δ_syr := lt_min (by linarith) (by positivity)
  have hδsyr_c : δ_syr ≤ c / 10 := min_le_left _ _
  have hδsyr_gap : δ_syr * (20 * Real.log 2) ≤ δ_gap := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  set c_syr : ℝ := c / 2 - δ_syr
  have hcsyr_pos : 0 < c_syr := by dsimp only [c_syr]; linarith
  set ρ : ℝ := min (c_syr / 2) ((2 / 5 : ℝ) * tvBeta)
  have hρ0 : 0 < ρ := lt_min (by linarith) (by positivity)
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := min_le_right _ _
  have hρc : ρ ≤ c_syr / 2 := min_le_left _ _
  obtain ⟨D_A, L_0, C_dyn, hD_pos, hL0_400, hCdyn_pos, htrans⟩ :=
    dynamic_pushforward_transfer_general A hA hρ0 hρle
  set δ_small : ℝ := min δ_gap (δ_syr / 4)
  have hδsm_pos : 0 < δ_small := lt_min hδ_pos (by linarith)
  obtain ⟨U₀_base, hU₀b_1000, hthresh⟩ := exists_log_scale_threshold_tcb A hD_pos hδsm_pos L_0
  let U₀ : ℝ := max U₀_base (max (100 / δ_syr) (100 / c_syr))
  have hU₀_1000 : 1000 ≤ U₀ := le_trans hU₀b_1000 (le_max_left _ _)
  set α_ch : ℝ := min (δ_syr ^ 2 / (12 * c_syr)) (δ_syr / 6)
  have hαch_pos : 0 < α_ch := lt_min (by positivity) (by linarith)
  let C_term : ℝ := 34 * ((A.factorial : ℝ) / (1 / 100 : ℝ) ^ A) * δ_gap ^ (-(A : ℝ))
  let C_ch : ℝ := 8 * ((A.factorial : ℝ) / α_ch ^ A)
  let C_main : ℝ := 2 * C_dyn * δ_gap ^ (-(A : ℝ)) + C_term + C_ch + 16
  let K : ℝ := max C_main (U₀ ^ (A : ℝ))
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) (le_max_right _ _)
  refine ⟨K, hK_pos, fun {X d} hX2 hd_le Q => ?_⟩
  have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := Real.log (X : ℝ)
  have hu_pos : 0 < u := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set pQ : ℝ := ssrwProb d Q
  have hpQ0 : 0 ≤ pQ := ssrwProb_nonneg d Q
  have hpQ1 : pQ ≤ 1 := ssrwProb_le_one d Q
  by_cases hu_big : U₀ ≤ u
  · have hu_base : U₀_base ≤ u := le_trans (le_max_left _ _) hu_big
    obtain ⟨hL_sm_L0, hL_sm_1000, hK_sh_log2_sm, hDA_sm, hlog2_sm⟩ := hthresh u hu_base
    have hu_1000 : 1000 ≤ u := le_trans hU₀_1000 hu_big
    have hu_ge1 : 1 ≤ u := by linarith
    have hδsm_le_gap : δ_small ≤ δ_gap := min_le_left _ _
    have hδsm_le_syr : δ_small ≤ δ_syr / 4 := min_le_right _ _
    have hδsyr_u_100 : 100 ≤ δ_syr * u := by
      have h1 : 100 / δ_syr ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hu_big)
      linarith [(div_le_iff₀ hδsyr_pos).mp h1]
    have hcsyr_u_100 : 100 ≤ c_syr * u := by
      have h1 : 100 / c_syr ≤ u := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu_big)
      linarith [(div_le_iff₀ hcsyr_pos).mp h1]
    set L_cur : ℝ := δ_gap * u
    have hLcur_ge_sm : δ_small * u ≤ L_cur := mul_le_mul_of_nonneg_right hδsm_le_gap hu_pos.le
    have hLcur_L0 : L_0 ≤ L_cur := le_trans hL_sm_L0 hLcur_ge_sm
    have hLcur_1000 : 1000 ≤ L_cur := le_trans hL_sm_1000 hLcur_ge_sm
    have hd_log2 : (d : ℝ) * Real.log 2 ≤ (1 / 40 : ℝ) * L_cur := by
      have h1 : (d : ℝ) ≤ ((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * u / Real.log 2 :=
        le_trans (Nat.cast_le.mpr hd_le) (Nat.floor_le (by positivity))
      have h2 := (le_div_iff₀ hlog2_pos).mp h1
      have h3 : ((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * u = (1 / 40 : ℝ) * L_cur := by
        dsimp only [L_cur, δ_gap]; ring
      linarith only [h2, h3]
    set k_X : ℕ := ⌊c * u⌋₊
    set m_syr : ℕ := ⌊c_syr * u⌋₊
    have hm_syr_ge1 : 1 ≤ m_syr := by
      have hfl := Nat.lt_floor_add_one (c_syr * u)
      have : (1 : ℝ) ≤ (m_syr : ℝ) := by linarith
      exact_mod_cast this
    have hm_syr_le : (m_syr : ℝ) ≤ c_syr * u := Nat.floor_le (by positivity)
    have hm_syr_ge_half : (c_syr / 2) * u ≤ (m_syr : ℝ) := by
      have hfl := Nat.lt_floor_add_one (c_syr * u); linarith
    set K_sh : ℕ := ⌊((A : ℝ) + 1) * Real.log u / Real.log 2⌋₊ + 1
    have hKsh_log2_gap : (K_sh : ℝ) * Real.log 2 ≤ δ_gap * u := le_trans hK_sh_log2_sm hLcur_ge_sm
    have hKsh_le_syr : (K_sh : ℝ) ≤ (δ_syr / 2) * u := by
      have h1 : (K_sh : ℝ) * Real.log 2 ≤ (δ_syr / 4) * u :=
        le_trans hK_sh_log2_sm (mul_le_mul_of_nonneg_right hδsm_le_syr hu_pos.le)
      nlinarith
    have h2Ksh_ge_uA : u ^ (A : ℝ) ≤ (2 : ℝ) ^ K_sh := by
      have hfl_lt : ((A : ℝ) + 1) * Real.log u / Real.log 2 < (K_sh : ℝ) := by
        dsimp only [K_sh]; push_cast; exact Nat.lt_floor_add_one _
      have hexp := Real.exp_le_exp.mpr ((div_lt_iff₀ hlog2_pos).mp hfl_lt).le
      rw [mul_comm ((A : ℝ) + 1), ← Real.rpow_def_of_pos hu_pos] at hexp
      have hrhs : Real.exp ((K_sh : ℝ) * Real.log 2) = (2 : ℝ) ^ K_sh := by
        rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
      rw [hrhs] at hexp
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith)) hexp
    let W : ℕ → Prop := fun S => |(S : ℝ) - 2 * (m_syr : ℝ)| ≤ δ_syr * u
    have hW_tail : syrSumLaw m_syr (fun S => ¬ W S) ≤ 4 * Real.exp (-(α_ch * u)) := by
      have hch := syrSumLaw_not_abs_le_chernoff_tcb hm_syr_ge1 (lam := δ_syr * u) (by positivity)
      have h1 : α_ch * u ≤ (δ_syr * u) ^ 2 / (12 * (m_syr : ℝ)) := by
        have hm_posR : (0 : ℝ) < (m_syr : ℝ) := Nat.cast_pos.mpr hm_syr_ge1
        have hstep1 := mul_le_mul_of_nonneg_right (min_le_left (δ_syr ^ 2 / (12 * c_syr)) (δ_syr / 6)) hu_pos.le
        have hstep2 : (δ_syr ^ 2 / (12 * c_syr)) * u = (δ_syr * u) ^ 2 / (12 * (c_syr * u)) := by
          field_simp [hcsyr_pos.ne', hu_pos.ne']
        have hstep3 : (δ_syr * u) ^ 2 / (12 * (c_syr * u)) ≤ (δ_syr * u) ^ 2 / (12 * (m_syr : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hm_syr_le])
        linarith only [hstep1, hstep2, hstep3]
      have h2 : α_ch * u ≤ (δ_syr * u) / 6 := by
        have h := mul_le_mul_of_nonneg_right (min_le_right (δ_syr ^ 2 / (12 * c_syr)) (δ_syr / 6)) hu_pos.le
        linarith only [h]
      have he1 := Real.exp_le_exp.mpr (show -((δ_syr * u) ^ 2 / (12 * (m_syr : ℝ))) ≤ -(α_ch * u) by linarith only [h1])
      have he2 := Real.exp_le_exp.mpr (show -((δ_syr * u) / 6) ≤ -(α_ch * u) by linarith only [h2])
      linarith only [hch, he1, he2]
    set ε_term : ℝ := 34 * Real.exp (-((1 / 100 : ℝ) * L_cur))
    have hε_nn : 0 ≤ ε_term := by positivity
    set ε_dyad : ℝ := 2 * C_dyn * L_cur ^ (-(A : ℝ)) + ε_term + 2 * syrSumLaw m_syr (fun S => ¬ W S)
    have hε_dyad_nn : 0 ≤ ε_dyad := by
      dsimp only [ε_dyad]; have := syrSumLaw_nonneg m_syr (fun S => ¬ W S); positivity
    have hLcur_le_fifth : L_cur ≤ (1 / 5 : ℝ) * u := mul_le_mul_of_nonneg_right hδ_le_fifth hu_pos.le
    have hlog2_le_Lcur : Real.log 2 ≤ L_cur := le_trans hlog2_sm hLcur_ge_sm
    have hc_ge_syr : δ_syr * u ≤ (c / 10) * u := mul_le_mul_of_nonneg_right hδsyr_c hu_pos.le
    have hv_shells : ∀ v < K_sh,
        |probOddIcc (X / 2 ^ v) (fun N => Q (compParityVec d (compIter k_X (2 ^ v * N)))) - pQ| ≤
          ε_dyad + 8 * u ^ (-(A : ℝ)) := by
      intro v hv
      have hv_le_kX : v ≤ k_X := by
        have hv_le : (v : ℝ) ≤ (δ_syr / 2) * u := le_trans (Nat.cast_le.mpr hv.le) hKsh_le_syr
        have hkX_gt : c * u - 1 < (k_X : ℝ) := Nat.sub_one_lt_floor (c * u)
        have hle_R : (v : ℝ) ≤ (k_X : ℝ) := by linarith only [hv_le, hkX_gt, hc_ge_syr, hδsyr_u_100]
        exact_mod_cast hle_R
      set k' : ℕ := k_X - v
      have hrewrite_pred : ∀ N : ℕ, compIter k_X (2 ^ v * N) = compIter k' N := fun N => by
        rw [← Nat.sub_add_cancel hv_le_kX, compIter_add, compIter_two_pow_mul_tcb]
      simp only [hrewrite_pred]
      set X_v : ℕ := X / 2 ^ v
      have hv_log2 : (v : ℝ) * Real.log 2 ≤ L_cur :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv.le) hlog2_pos.le) hKsh_log2_gap
      have h2v_le_X : 2 * 2 ^ v ≤ X := by
        have h1 : Real.log (2 * (2 : ℝ) ^ v) ≤ u := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          linarith only [hv_log2, hlog2_le_Lcur, hLcur_le_fifth, hu_1000]
        have h2 := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (by positivity), Real.exp_log hX_posR] at h2; exact_mod_cast h2
      have hXv_pos : 1 ≤ X_v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr (by omega)
      have hXv_posR : (0 : ℝ) < (X_v : ℝ) := Nat.cast_pos.mpr hXv_pos
      have hcsyr_u_eq : 2 * c_syr * u = c * u - 2 * δ_syr * u := by dsimp only [c_syr]; ring
      have hW_rem_bounds : ∀ S : ℕ, W S →
          1 ≤ k' - S ∧ ((k' - S + d : ℕ) : ℝ) * Real.log 2 ≤ (1 / 5 : ℝ) * L_cur := by
        intro S hWS
        have hS_hi : (S : ℝ) ≤ 2 * (m_syr : ℝ) + δ_syr * u := by linarith only [(abs_le.mp hWS).2]
        have hS_lo : 2 * (m_syr : ℝ) - δ_syr * u ≤ (S : ℝ) := by linarith only [(abs_le.mp hWS).1]
        have hv_le : (v : ℝ) ≤ (δ_syr / 2) * u := le_trans (Nat.cast_le.mpr hv.le) hKsh_le_syr
        have hkX_lo : c * u - 1 < (k_X : ℝ) := Nat.sub_one_lt_floor (c * u)
        have hkX_hi : (k_X : ℝ) ≤ c * u := Nat.floor_le (by positivity)
        have hm_lo : c_syr * u - 1 < (m_syr : ℝ) := Nat.sub_one_lt_floor (c_syr * u)
        have hk'_eq : (k' : ℝ) = (k_X : ℝ) - (v : ℝ) := Nat.cast_sub hv_le_kX
        have hk'_lo : (c - δ_syr / 2) * u - 1 ≤ (k' : ℝ) := by linarith only [hk'_eq, hkX_lo, hv_le]
        have hS_lt_k' : S + 1 ≤ k' := by
          have h1 : (S : ℝ) + 1 ≤ (k' : ℝ) := by linarith only [hS_hi, hm_syr_le, hcsyr_u_eq, hk'_lo, hδsyr_u_100]
          exact_mod_cast h1
        have hrem_hi : ((k' - S : ℕ) : ℝ) ≤ 3 * δ_syr * u + 3 := by
          have hv_nn : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
          have h1 : (k' : ℝ) ≤ c * u := by linarith only [hk'_eq, hkX_hi, hv_nn]
          have h2 : ((k' - S : ℕ) : ℝ) + (S : ℝ) = (k' : ℝ) := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : S ≤ k')]
          linarith only [h1, h2, hS_lo, hm_lo, hcsyr_u_eq]
        refine ⟨by omega, ?_⟩
        rw [Nat.cast_add, add_mul]
        have hmul : ((k' - S : ℕ) : ℝ) * Real.log 2 ≤ (3 * δ_syr * u + 3) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hrem_hi hlog2_pos.le
        have h320 : 3 * δ_syr * Real.log 2 ≤ (3 / 20 : ℝ) * δ_gap := by linarith only [hδsyr_gap]
        have h320u : 3 * δ_syr * u * Real.log 2 ≤ (3 / 20 : ℝ) * L_cur := by
          have h := mul_le_mul_of_nonneg_right h320 hu_pos.le
          dsimp only [L_cur]; linarith only [h]
        linarith only [hmul, h320u, hd_log2, hlog2_le1, hLcur_1000]
      let G : ℕ → ℕ → Prop := fun S N' => W S ∧ Q (compParityVec d (compIter (k' - S) N'))
      let v_fn : ℕ → ℝ := fun S => if W S then pQ else 0
      have hterm_G : ∀ (Y m' : ℕ) (Z' : ZMod (3 ^ m')) (S : ℕ),
          L_cur ≤ Real.log (Y : ℝ) → Real.log (Y : ℝ) ≤ u →
          m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊ →
          |probDyadicOddMod3 Y m' Z' (G S) - v_fn S| ≤ ε_term := by
        intro Y m' Z' S hLY _ hm'
        by_cases hWS : W S
        · have hlogY_1000 : 1000 ≤ Real.log (Y : ℝ) := le_trans hLcur_1000 hLY
          have hY_posR : (0 : ℝ) < (Y : ℝ) := by
            by_contra hle
            have hY0 : Y = 0 := by exact_mod_cast le_antisymm (not_lt.mp hle) (Nat.cast_nonneg Y)
            subst hY0; norm_num at hlogY_1000
          obtain ⟨_, hm'_fl⟩ := three_pow_le_exp_tenth_log_tcb hlogY_1000 hm'
          obtain ⟨hr1, hrem_log⟩ := hW_rem_bounds S hWS
          set s := k' - S - 1
          have hrs : s + 1 = k' - S := by omega
          have hG_eq : probDyadicOddMod3 Y m' Z' (G S) =
              probDyadicOddMod3 Y m' Z' (fun N' =>
                Q (sliceCoinsTcb s d (tupleToCoins (s + 1 + d) (syracuseVals (s + 1 + d) N')))) := by
            refine probDyadicOddMod3_congr Y m' Z' fun N' hN' => ?_
            have hoddN' : Odd N' := (Finset.mem_filter.mp hN').2.1
            dsimp only [G]; simp only [hWS, true_and]
            rw [← hrs, compParityVec_compIter_eq_sliceCoins_tcb hoddN']
          rw [hG_eq]; simp only [v_fn, hWS, ↓reduceIte]
          have hm_le_Y : s + 1 + d ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ := by
            refine Nat.le_floor ?_
            rw [le_div_iff₀ hlog2_pos, hrs]; linarith only [hrem_log, hLY]
          have htv := tv_tuple_base_dyadicOddMod3 (Y := Y) (m := s + 1 + d) (m' := m')
            (by linarith only [hlogY_1000]) hm_le_Y hm'_fl Z'
            (fun u_l => Q (sliceCoinsTcb s d (tupleToCoins (s + 1 + d) u_l)))
          rw [syrTupleLaw_tupleToCoins_eq_ssrwProb (s + 1 + d) (fun w => Q (sliceCoinsTcb s d w)),
            ssrwProb_sliceCoins_tcb s d Q] at htv
          have hY_rpow : 34 * (Y : ℝ) ^ (-(1 / 100 : ℝ)) ≤ ε_term := by
            dsimp only [ε_term]
            rw [Real.rpow_def_of_pos hY_posR]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
            linarith only [hLY]
          exact le_trans htv hY_rpow
        · have hG0 : probDyadicOddMod3 Y m' Z' (G S) = 0 :=
            probDyadicOddMod3_zero_of_forall_tcb fun _ _ hG => hWS hG.1
          simp only [hG0, v_fn, hWS, ↓reduceIte, sub_self, abs_zero]; exact hε_nn
      have hj_shells : ∀ j < K_sh,
          |probDyadicOddMod3 (X_v / 2 ^ j) 0 0 (fun N => Q (compParityVec d (compIter k' N))) - pQ| ≤
            ε_dyad := by
        intro j hj
        set X_vj : ℕ := X_v / 2 ^ j
        have hXvj_eq : X_vj = X / 2 ^ (v + j) := by dsimp only [X_vj, X_v]; rw [Nat.div_div_eq_div_mul, ← pow_add]
        have hj_log2 : (j : ℝ) * Real.log 2 ≤ L_cur :=
          le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) hlog2_pos.le) hKsh_log2_gap
        have h2vj_le_X : 2 * 2 ^ (v + j) ≤ X := by
          have h1 : Real.log (2 * (2 : ℝ) ^ (v + j)) ≤ u := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast
            linarith only [hv_log2, hj_log2, hlog2_le_Lcur, hLcur_le_fifth, hu_1000]
          have h2 := Real.exp_le_exp.mpr h1
          rw [Real.exp_log (by positivity), Real.exp_log hX_posR] at h2; exact_mod_cast h2
        have hXvj_pos : 1 ≤ X_vj := by
          rw [hXvj_eq]; exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos (v + j))).mpr (by omega)
        have hXvj_posR : (0 : ℝ) < (X_vj : ℝ) := Nat.cast_pos.mpr hXvj_pos
        have hlogXvj_le : Real.log (X_vj : ℝ) ≤ u := by
          rw [hXvj_eq]; exact Real.log_le_log (by rw [← hXvj_eq]; exact hXvj_posR)
            (by exact_mod_cast Nat.div_le_self X (2 ^ (v + j)))
        have hlogXvj_lo : u - ((v : ℝ) + (j : ℝ)) * Real.log 2 - Real.log 2 ≤ Real.log (X_vj : ℝ) := by
          have hdiv_ge : (X : ℝ) / (2 * (2 : ℝ) ^ (v + j)) ≤ (X_vj : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            have hnat : X < (X_vj + 1) * 2 ^ (v + j) := by
              rw [hXvj_eq]; have hlt := Nat.lt_div_mul_add (a := X) (b := 2 ^ (v + j)) (Nat.two_pow_pos (v + j))
              linarith only [hlt]
            have hnat2 : X ≤ 2 * X_vj * 2 ^ (v + j) :=
              le_trans hnat.le (Nat.mul_le_mul_right _ (by omega))
            have hcast : (X : ℝ) ≤ 2 * (X_vj : ℝ) * (2 : ℝ) ^ (v + j) := by exact_mod_cast hnat2
            linarith only [hcast]
          have hlog_ge := Real.log_le_log (by positivity) hdiv_ge
          rw [Real.log_div hX_posR.ne' (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_ge
          push_cast at hlog_ge; linarith only [hlog_ge]
        have hlogXvj_ge_half : u / 2 ≤ Real.log (X_vj : ℝ) := by
          linarith only [hlogXvj_lo, hv_log2, hj_log2, hlog2_le1, hLcur_le_fifth, hu_1000]
        have hcond1 : L_cur + D_A * Real.sqrt (Real.log (X_vj : ℝ) * Real.log (Real.log (X_vj : ℝ))) ≤
            Real.log (X_vj : ℝ) - (m_syr : ℝ) * Real.log (4 / 3 : ℝ) := by
          have hsqrt_mono : Real.sqrt (Real.log (X_vj : ℝ) * Real.log (Real.log (X_vj : ℝ))) ≤
              Real.sqrt (u * Real.log u) := by
            apply Real.sqrt_le_sqrt
            have hpos : 0 < Real.log (X_vj : ℝ) := by linarith only [hlogXvj_ge_half, hu_1000]
            exact mul_le_mul hlogXvj_le (Real.log_le_log hpos hlogXvj_le)
              (Real.log_nonneg (by linarith only [hlogXvj_ge_half, hu_1000])) hu_pos.le
          have hDA_j : D_A * Real.sqrt (Real.log (X_vj : ℝ) * Real.log (Real.log (X_vj : ℝ))) ≤ L_cur :=
            le_trans (mul_le_mul_of_nonneg_left hsqrt_mono hD_pos.le) (le_trans hDA_sm hLcur_ge_sm)
          have hm_prod : (m_syr : ℝ) * Real.log (4 / 3 : ℝ) ≤ u - 5 * L_cur := by
            have hδeq : (c / 2) * Real.log (4 / 3 : ℝ) = 1 - 5 * δ_gap := by dsimp only [δ_gap]; ring
            have hle : (m_syr : ℝ) ≤ (c / 2) * u := by linarith only [hm_syr_le, hδsyr_u_100, hcsyr_u_eq]
            calc (m_syr : ℝ) * Real.log (4 / 3 : ℝ)
                ≤ ((c / 2) * u) * Real.log (4 / 3 : ℝ) := mul_le_mul_of_nonneg_right hle hlog43_pos.le
              _ = u - 5 * L_cur := by dsimp only [L_cur]; rw [mul_right_comm, hδeq]; ring
          linarith only [hlogXvj_lo, hv_log2, hj_log2, hlog2_le1, hLcur_1000, hDA_j, hm_prod]
        have hcond2 : m_syr = 0 ∨ ρ * Real.log (X_vj : ℝ) ≤ (m_syr : ℝ) := Or.inr (by
          have h1 := mul_le_mul hρc hlogXvj_le (by linarith only [hlogXvj_ge_half, hu_1000]) (by linarith only [hcsyr_pos])
          linarith only [h1, hm_syr_ge_half])
        have htr1 := htrans hLcur_L0 (X := X_vj) (m := m_syr) (m₀ := 0)
          hcond1 hcond2 (Nat.zero_le _) (0 : ZMod (3 ^ 0)) G v_fn ε_term
          (fun S => by dsimp only [v_fn]; split_ifs <;> exact ⟨by positivity, by linarith only [hpQ1]⟩)
          hε_nn (fun Y m' Z' S hLY hYX hm' => hterm_G Y m' Z' S hLY (le_trans hYX hlogXvj_le) hm')
        have htr2 := htrans hLcur_L0 (X := X_vj) (m := m_syr) (m₀ := 0)
          hcond1 hcond2 (Nat.zero_le _) (0 : ZMod (3 ^ 0))
          (fun S _ => ¬ W S) (fun S => if ¬ W S then (1 : ℝ) else 0) 0
          (fun S => by split_ifs <;> norm_num) le_rfl
          (fun Y m' Z' S hLY _ hm' => by
            by_cases hWS : W S
            · rw [probDyadicOddMod3_zero_of_forall_tcb fun _ _ h => h hWS]; simp [hWS]
            · have h8Y : 8 * 3 ^ m' ≤ Y := (three_pow_le_exp_tenth_log_tcb (le_trans hLcur_1000 hLY) hm').1
              have h1 : probDyadicOddMod3 Y m' Z' (fun _ => ¬ W S) = 1 := by
                rw [probDyadicOddMod3_congr Y m' Z' (F := fun _ => True) fun _ _ => by simp [hWS]]
                exact probDyadicOddMod3_true (card_dyadicOddMod3_pos h8Y Z')
              rw [h1]; simp [hWS])
        have hagree : ∀ N ∈ dyadicOddMod3 X_vj 0 0, ¬ (¬ W (syracuseVals m_syr N).sum) →
            (Q (compParityVec d (compIter k' N)) ↔ G (syracuseVals m_syr N).sum (syracuseIter m_syr N)) := by
          intro N hN hnotnot
          have hWS : W (syracuseVals m_syr N).sum := not_not.mp hnotnot
          have hoddN : N % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hN).2.1
          have hr1 : 1 ≤ k' - (syracuseVals m_syr N).sum := (hW_rem_bounds _ hWS).1
          have hsync : compIter k' N = compIter (k' - (syracuseVals m_syr N).sum) (syracuseIter m_syr N) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : (syracuseVals m_syr N).sum ≤ k')]
            rw [compIter_add, compIter_syracuseVals_eq hoddN m_syr]
          simp only [G, hWS, true_and, hsync]
        have hdiff_real := probDyadicOddMod3_symm_diff_le_tcb X_vj 0 0 hagree
        have hvfn_eq : syrSumExp m_syr v_fn = pQ * syrSumLaw m_syr W :=
          syrSumExp_indicator_const_tcb m_syr W hpQ0 hpQ1
        have hbad_eq : syrSumExp m_syr (fun S => if ¬ W S then (1 : ℝ) else 0) =
            syrSumLaw m_syr (fun S => ¬ W S) := by
          simpa using syrSumExp_indicator_const_tcb m_syr (fun S => ¬ W S) (c := 1) zero_le_one le_rfl
        rw [hvfn_eq] at htr1; rw [hbad_eq, add_zero] at htr2
        have hbad_prob_le : probDyadicOddMod3 X_vj 0 0 (fun N => ¬ W (syracuseVals m_syr N).sum) ≤
            syrSumLaw m_syr (fun S => ¬ W S) + C_dyn * L_cur ^ (-(A : ℝ)) := by linarith only [(abs_le.mp htr2).2]
        have hmean_diff : |pQ * syrSumLaw m_syr W - pQ| ≤ syrSumLaw m_syr (fun S => ¬ W S) := by
          have hcompl := syrSumLaw_add_compl m_syr W
          have hrew : pQ * syrSumLaw m_syr W - pQ = -(pQ * syrSumLaw m_syr (fun S => ¬ W S)) := by
            have hsub : syrSumLaw m_syr W - 1 = -syrSumLaw m_syr (fun S => ¬ W S) := by linarith only [hcompl]
            calc pQ * syrSumLaw m_syr W - pQ = pQ * (syrSumLaw m_syr W - 1) := by ring
              _ = -(pQ * syrSumLaw m_syr (fun S => ¬ W S)) := by rw [hsub]; ring
          rw [hrew, abs_neg, abs_of_nonneg (mul_nonneg hpQ0 (syrSumLaw_nonneg m_syr _))]
          exact mul_le_of_le_one_left (syrSumLaw_nonneg m_syr _) hpQ1
        have htri1 : |probDyadicOddMod3 X_vj 0 0 (fun N => Q (compParityVec d (compIter k' N))) - pQ| ≤
            |probDyadicOddMod3 X_vj 0 0 (fun N => Q (compParityVec d (compIter k' N))) -
              probDyadicOddMod3 X_vj 0 0 (fun N => G (syracuseVals m_syr N).sum (syracuseIter m_syr N))| +
            |probDyadicOddMod3 X_vj 0 0 (fun N => G (syracuseVals m_syr N).sum (syracuseIter m_syr N)) -
              pQ * syrSumLaw m_syr W| +
            |pQ * syrSumLaw m_syr W - pQ| := by
          have h1 := abs_sub_le (probDyadicOddMod3 X_vj 0 0 (fun N => Q (compParityVec d (compIter k' N))))
            (probDyadicOddMod3 X_vj 0 0 (fun N => G (syracuseVals m_syr N).sum (syracuseIter m_syr N))) pQ
          have h2 := abs_sub_le (probDyadicOddMod3 X_vj 0 0 (fun N => G (syracuseVals m_syr N).sum (syracuseIter m_syr N)))
            (pQ * syrSumLaw m_syr W) pQ
          linarith only [h1, h2]
        dsimp only [ε_dyad]; linarith only [htri1, hdiff_real, htr1, hmean_diff, hbad_prob_le]
      have hagg_v := probOddIcc_sub_le_of_dyadic (X := X_v) (K := K_sh) hXv_pos
        (fun N => Q (compParityVec d (compIter k' N))) (p := pQ) (ε := ε_dyad) hpQ0 hpQ1 hε_dyad_nn hj_shells
      have htail_v : ((oddIcc (X_v / 2 ^ K_sh)).card : ℝ) / ((oddIcc X_v).card : ℝ) ≤ 8 * u ^ (-(A : ℝ)) := by
        rw [oddIcc_card_eq, oddIcc_card_eq]
        have h2K_le_Xv : (2 : ℝ) ^ K_sh ≤ (X_v : ℝ) := by
          have h1 : Real.log ((2 : ℝ) ^ K_sh * (2 * (2 : ℝ) ^ v)) ≤ u := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
              Real.log_pow, Real.log_pow]
            linarith only [hKsh_log2_gap, hv_log2, hlog2_le_Lcur, hLcur_le_fifth, hu_1000]
          have h2 := Real.exp_le_exp.mpr h1
          rw [Real.exp_log (by positivity), Real.exp_log hX_posR] at h2
          have hnat : 2 ^ K_sh * (2 * 2 ^ v) ≤ X := by exact_mod_cast h2
          exact_mod_cast (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr
            (le_trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) hnat)
        have hden_ge : (X_v : ℝ) / 2 ≤ (((X_v + 1) / 2 : ℕ) : ℝ) := by
          have hcast : (X_v : ℝ) ≤ 2 * (((X_v + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show X_v ≤ 2 * ((X_v + 1) / 2) by omega)
          linarith only [hcast]
        have hnum_le : (((X_v / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ 2 * ((X_v : ℝ) / (2 : ℝ) ^ K_sh) := by
          have hdiv : ((X_v / 2 ^ K_sh : ℕ) : ℝ) ≤ (X_v : ℝ) / (2 : ℝ) ^ K_sh := by
            rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X_v (2 ^ K_sh)
          have hge1 : (1 : ℝ) ≤ (X_v : ℝ) / (2 : ℝ) ^ K_sh := by rw [one_le_div (by positivity)]; exact h2K_le_Xv
          have hcast : (((X_v / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ ((X_v / 2 ^ K_sh : ℕ) : ℝ) + 1 := by
            exact_mod_cast Nat.div_le_self (X_v / 2 ^ K_sh + 1) 2
          linarith only [hcast, hdiv, hge1]
        calc (((X_v / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) / (((X_v + 1) / 2 : ℕ) : ℝ)
            ≤ (2 * ((X_v : ℝ) / (2 : ℝ) ^ K_sh)) / ((X_v : ℝ) / 2) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
          _ = 4 / (2 : ℝ) ^ K_sh := by field_simp [hXv_posR.ne']; ring
          _ ≤ 4 / u ^ (A : ℝ) := div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hu_pos _) h2Ksh_ge_uA
          _ = 4 * u ^ (-(A : ℝ)) := by rw [Real.rpow_neg hu_pos.le, div_eq_mul_inv]
          _ ≤ 8 * u ^ (-(A : ℝ)) := by have hnn := Real.rpow_nonneg hu_pos.le (-(A : ℝ)); linarith only [hnn]
      linarith only [hagg_v, htail_v]
    have hagg_all := probIcc_sub_le_of_oddIcc_pow_two_tcb (X := X) (K := K_sh) (by omega)
      (fun n => Q (compParityVec d (compIter k_X n))) (p := pQ) (ε := ε_dyad + 8 * u ^ (-(A : ℝ)))
      hpQ0 hpQ1 (by positivity) hv_shells
    have hp1 : 2 * C_dyn * L_cur ^ (-(A : ℝ)) = (2 * C_dyn * δ_gap ^ (-(A : ℝ))) * u ^ (-(A : ℝ)) := by
      dsimp only [L_cur]; rw [Real.mul_rpow hδ_pos.le hu_pos.le]; ring
    have hp2 : ε_term ≤ C_term * u ^ (-(A : ℝ)) := by
      dsimp only [ε_term, C_term]
      have hexp := exp_neg_le_factorial_div_pow_tcb A (α := 1 / 100) (u := L_cur) (by norm_num) (by linarith only [hLcur_1000])
      calc 34 * Real.exp (-((1 / 100 : ℝ) * L_cur))
          ≤ 34 * (((A.factorial : ℝ) / (1 / 100 : ℝ) ^ A) * L_cur ^ (-(A : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp (by norm_num)
        _ = (34 * ((A.factorial : ℝ) / (1 / 100 : ℝ) ^ A) * δ_gap ^ (-(A : ℝ))) * u ^ (-(A : ℝ)) := by
            dsimp only [L_cur]; rw [Real.mul_rpow hδ_pos.le hu_pos.le]; ring
    have hp3 : 2 * syrSumLaw m_syr (fun S => ¬ W S) ≤ C_ch * u ^ (-(A : ℝ)) := by
      dsimp only [C_ch]
      have hexp := exp_neg_le_factorial_div_pow_tcb A (α := α_ch) (u := u) hαch_pos hu_pos
      calc 2 * syrSumLaw m_syr (fun S => ¬ W S) ≤ 8 * Real.exp (-(α_ch * u)) := by linarith only [hW_tail]
        _ ≤ 8 * (((A.factorial : ℝ) / α_ch ^ A) * u ^ (-(A : ℝ))) := mul_le_mul_of_nonneg_left hexp (by norm_num)
        _ = (8 * ((A.factorial : ℝ) / α_ch ^ A)) * u ^ (-(A : ℝ)) := by ring
    have hp4 : 1 / (2 : ℝ) ^ K_sh ≤ 8 * u ^ (-(A : ℝ)) := by
      calc 1 / (2 : ℝ) ^ K_sh ≤ 1 / u ^ (A : ℝ) := div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hu_pos _) h2Ksh_ge_uA
        _ = u ^ (-(A : ℝ)) := by rw [Real.rpow_neg hu_pos.le, one_div]
        _ ≤ 8 * u ^ (-(A : ℝ)) := by have hnn := Real.rpow_nonneg hu_pos.le (-(A : ℝ)); linarith only [hnn]
    have htot : |probIcc X (fun n => Q (compParityVec d (compIter k_X n))) - pQ| ≤ C_main * u ^ (-(A : ℝ)) := by
      dsimp only [C_main, ε_dyad] at hagg_all ⊢; linarith only [hagg_all, hp1, hp2, hp3, hp4]
    exact le_trans htot (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu_pos.le _))
  · push Not at hu_big
    have htriv : |probIcc X (fun n => Q (compParityVec d (compIter ⌊c * u⌋₊ n))) - pQ| ≤ 1 := by
      have h0 := probIcc_nonneg X (fun n => Q (compParityVec d (compIter ⌊c * u⌋₊ n)))
      have h1 := probIcc_le_one X (fun n => Q (compParityVec d (compIter ⌊c * u⌋₊ n)))
      rw [abs_le]; constructor <;> linarith only [h0, h1, hpQ0, hpQ1]
    have h1le : 1 ≤ U₀ ^ (A : ℝ) * u ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg hu_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hu_pos _)]
      exact Real.rpow_le_rpow hu_pos.le hu_big.le (Nat.cast_nonneg A)
    exact le_trans htriv (le_trans h1le (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu_pos.le _)))

/-- Exact identification `ssrwProb k (fun w => w ∈ survSet k) = survProb k`. -/
theorem ssrwProb_survSet_eq_survProb (k : ℕ) :
    ssrwProb k (fun w => w ∈ survSet k) = survProb k := by
  unfold ssrwProb survProb
  congr 1; norm_cast; congr 1; ext w; simp

/-- **Theorem 4.4 (`probIcc_coeffSurvives_shifted_tv_past_terras`) — Full `4.82×`-Past-Terras Superpolynomial
TV Coupling for Shifted Stopping-Time Survival**:
For EVERY `A ≥ 1` and EVERY `0 < c < 2 / log(4/3)` (`4.82×` past Terras's `1 / log 2` barrier!),
there exists `K > 0` such that for ALL `X ≥ 2` and ALL window lengths
`k ≤ ⌊((1 - (c / 2) * log(4/3)) / 200) * log X / log 2⌋₊`:
`|probIcc X (fun n => coeffSurvives k (compIter ⌊c * log X⌋₊ n)) - survProb k| ≤ K * (log X)^(-A)`! -/
theorem probIcc_coeffSurvives_shifted_tv_past_terras (A : ℕ) (hA : 1 ≤ A)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X →
        k ≤ ⌊((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * Real.log (X : ℝ) / Real.log 2⌋₊ →
        |probIcc X (fun n => coeffSurvives k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n)) - survProb k| ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  obtain ⟨K, hK_pos, htv⟩ := compParityVec_shifted_tv_past_terras_tcb A hA hc0 hclt
  refine ⟨K, hK_pos, fun {X k} hX2 hk_le => ?_⟩
  have hcongr : probIcc X (fun n => coeffSurvives k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n)) =
      probIcc X (fun n => compParityVec k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n) ∈ survSet k) :=
    probIcc_congr X fun n _ => coeffSurvives_iff_mem_survSet k _
  rw [hcongr, ← ssrwProb_survSet_eq_survProb k]
  exact htv hX2 hk_le (fun w => w ∈ survSet k)

/-- **Theorem 4.5 (`tendsto_probIcc_coeffSurvives_shifted_fixed_k_past_terras`) — Fixed-`k` Shifted Survival
`4.82×` Past Terras**: for EVERY `0 < c < 2 / log(4/3)` and EVERY fixed `k : ℕ`,
`probIcc X (fun n => coeffSurvives k (compIter ⌊c * log X⌋₊ n)) → survProb k` as `X → ∞`! -/
theorem tendsto_probIcc_coeffSurvives_shifted_fixed_k_past_terras
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) (k : ℕ) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => coeffSurvives k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n)))
      Filter.atTop (nhds (survProb k)) := by
  obtain ⟨K, hK_pos, htv⟩ := probIcc_coeffSurvives_shifted_tv_past_terras 1 le_rfl hc0 hclt
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set α : ℝ := ((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) / Real.log 2
  have hα_pos : 0 < α := by
    have h1 : (c / 2) * Real.log (4 / 3 : ℝ) < 1 := by have := (lt_div_iff₀ hlog43_pos).mp hclt; linarith
    dsimp only [α]; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  set U₀ : ℝ := max (max (((k : ℝ) + 1) / α) (K / ε + 1)) 2
  refine ⟨⌈Real.exp U₀⌉₊ + 2, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hu_ge : U₀ ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp U₀ ≤ (X : ℝ) := by
      have ha := Nat.le_ceil (Real.exp U₀)
      have hb : (⌈Real.exp U₀⌉₊ : ℝ) + 2 ≤ (X : ℝ) := by exact_mod_cast hX
      linarith only [ha, hb]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos U₀) h1
  have hu_pos : 0 < Real.log (X : ℝ) := by
    have : (2 : ℝ) ≤ U₀ := le_max_right _ _; linarith only [hu_ge, this]
  have hk_le : k ≤ ⌊((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * Real.log (X : ℝ) / Real.log 2⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : ((k : ℝ) + 1) / α ≤ Real.log (X : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hu_ge)
    have h2 := (div_le_iff₀ hα_pos).mp h1
    have hrew : ((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * Real.log (X : ℝ) / Real.log 2 =
        α * Real.log (X : ℝ) := by dsimp only [α]; ring
    rw [hrew]; linarith only [h2]
  have hbd := htv hX2 hk_le
  rw [Real.dist_eq]
  refine lt_of_le_of_lt hbd ?_
  rw [Nat.cast_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_iff₀ hu_pos]
  have h1 : K / ε + 1 ≤ Real.log (X : ℝ) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hu_ge)
  have h2 : K / ε < Real.log (X : ℝ) := by linarith only [h1]
  linarith only [(div_lt_iff₀ hε).mp h2]

/-- **Theorem 4.6 (`collatz_shifted_coeffSurvives_growing_past_terras`) — Full `4.82×`-Past-Terras
Growing-Window `Θ(k^{-3/2} ρ_*^k)` Survival Law & Exact Cramér Log Rate**:
for EVERY `0 < c < 2 / log(4/3)` (`4.82×` past Terras's `1 / log 2` barrier!) and EVERY `c' > 0`,
setting `t(X) := ⌊c * log X⌋₊` and `k(X) := ⌊c' * log(log X)⌋₊`, there exist positive constants `0 < c₁' < c₂'` such that:
1. For all sufficiently large `X`,
   `c₁' * k(X)^{-3/2} * ρ_*^{k(X)} ≤ probIcc X (fun n => coeffSurvives (k(X)) (compIter (t(X)) n)) ≤ c₂' * k(X)^{-3/2} * ρ_*^{k(X)}`,
2. `(1 / k(X)) * log(probIcc X (fun n => coeffSurvives (k(X)) (compIter (t(X)) n))) → log ρ_*` as `X → ∞`! -/
theorem collatz_shifted_coeffSurvives_growing_past_terras
    {c c' : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) (hc' : 0 < c') :
    ∃ c₁' c₂' : ℝ, 0 < c₁' ∧ 0 < c₂' ∧
      (∀ᶠ X : ℕ in Filter.atTop,
        let t := ⌊c * Real.log (X : ℝ)⌋₊
        let k := ⌊c' * Real.log (Real.log (X : ℝ))⌋₊
        c₁' * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k ≤
          probIcc X (fun n => coeffSurvives k (compIter t n)) ∧
        probIcc X (fun n => coeffSurvives k (compIter t n)) ≤
          c₂' * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          Real.log (probIcc X (fun n => coeffSurvives ⌊c' * Real.log (Real.log (X : ℝ))⌋₊ (compIter ⌊c * Real.log (X : ℝ)⌋₊ n))) /
            (⌊c' * Real.log (Real.log (X : ℝ))⌋₊ : ℝ))
        Filter.atTop (nhds (Real.log rhoCramer)) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hboth⟩ := survProb_theta_asymptotic
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_rho_neg : Real.log rhoCramer < 0 := Real.log_neg rhoCramer_pos rhoCramer_pos_and_lt_one.2
  -- Choose superpolynomial TV exponent `A := ⌈c' * (-log ρ_*)⌉₊ + 2` so `(log X)^(-A) = o(k^(-3/2) ρ_*^k)`:
  set A : ℕ := ⌈c' * (-Real.log rhoCramer)⌉₊ + 2
  have hA1 : 1 ≤ A := by dsimp only [A]; omega
  obtain ⟨K, hK_pos, htv⟩ := probIcc_coeffSurvives_shifted_tv_past_terras A hA1 hc0 hclt
  set α : ℝ := ((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) / Real.log 2
  have hα_pos : 0 < α := by
    have h1 : (c / 2) * Real.log (4 / 3 : ℝ) < 1 := by have := (lt_div_iff₀ hlog43_pos).mp hclt; linarith
    dsimp only [α]; positivity
  -- Threshold `U₀` so `log(log X) ≥ 2/c'`, `k ≤ α * log X`, and `K * u^(-A) ≤ (c₁/2) k^(-3/2) ρ_*^k`:
  set C_err : ℝ := (2 * K / c₁) * (4 * c') ^ (3 / 2 : ℝ)
  have hCerr_pos : 0 < C_err := by dsimp only [C_err]; positivity
  set U₀ : ℝ := max (max (Real.exp (2 / c')) 16) (max ((4 * c' / α) ^ (4 : ℕ) + 1) ((C_err + 1) ^ (2 : ℕ) + 1))
  have hU₀_ge16 : 16 ≤ U₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  set X₀ : ℕ := ⌈Real.exp U₀⌉₊ + 2
  have hev_two : ∀ X : ℕ, X₀ ≤ X →
      let t := ⌊c * Real.log (X : ℝ)⌋₊
      let k := ⌊c' * Real.log (Real.log (X : ℝ))⌋₊
      1 ≤ k ∧
      (c₁ / 2) * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k ≤
        probIcc X (fun n => coeffSurvives k (compIter t n)) ∧
      probIcc X (fun n => coeffSurvives k (compIter t n)) ≤
        (c₂ + c₁ / 2) * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k := by
    intro X hX
    have hX2 : 2 ≤ X := by omega
    set u : ℝ := Real.log (X : ℝ)
    have hu_ge : U₀ ≤ u := by
      have h1 : Real.exp U₀ ≤ (X : ℝ) := by
        have ha := Nat.le_ceil (Real.exp U₀)
        have hb : (⌈Real.exp U₀⌉₊ : ℝ) + 2 ≤ (X : ℝ) := by exact_mod_cast hX
        linarith only [ha, hb]
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos U₀) h1
    have hu_16 : 16 ≤ u := le_trans hU₀_ge16 hu_ge
    have hu_pos : 0 < u := by linarith only [hu_16]
    have hu_ge1 : 1 ≤ u := by linarith only [hu_16]
    have hlogu_pos : 0 < Real.log u := Real.log_pos (by linarith only [hu_16])
    set t : ℕ := ⌊c * u⌋₊
    set k : ℕ := ⌊c' * Real.log u⌋₊
    have hk1 : 1 ≤ k := by
      have h1 : Real.exp (2 / c') ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hu_ge)
      have h2 : 2 / c' ≤ Real.log u := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
      have h3 : 2 ≤ c' * Real.log u := by have := (div_le_iff₀ hc').mp h2; linarith only [this]
      have h4 := Nat.lt_floor_add_one (c' * Real.log u)
      have h5 : (1 : ℝ) ≤ (k : ℝ) := by linarith only [h3, h4]
      exact_mod_cast h5
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk_leR : (k : ℝ) ≤ c' * Real.log u := Nat.floor_le (by positivity)
    have hlogu_le : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter_tcb hu_pos
    -- 1. Check `k ≤ ⌊α * u⌋₊`:
    have hk_le_win : k ≤ ⌊((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * u / Real.log 2⌋₊ := by
      refine Nat.le_floor ?_
      have hrew : ((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * u / Real.log 2 = α * u := by
        dsimp only [α]; ring
      rw [hrew]
      have hU1 : (4 * c' / α) ^ (4 : ℕ) ≤ u := by
        have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hu_ge); linarith only [this]
      have hroot : 4 * c' / α ≤ u ^ (1 / 4 : ℝ) := by
        have hpow : (4 * c' / α) ^ (4 : ℕ) ≤ (u ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast (u ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hu_pos.le]; norm_num; exact hU1
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
      have h34_ge : u ^ (1 / 4 : ℝ) ≤ u ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu_ge1 (by norm_num)
      have hprod : (4 * c' / α) * u ^ (1 / 4 : ℝ) ≤ u := by
        calc (4 * c' / α) * u ^ (1 / 4 : ℝ) ≤ u ^ (1 / 4 : ℝ) * u ^ (3 / 4 : ℝ) :=
              mul_le_mul hroot h34_ge (by positivity) (by positivity)
          _ = u := by rw [← Real.rpow_add hu_pos]; norm_num
      have hmul := mul_le_mul_of_nonneg_left hprod hα_pos.le
      rw [← mul_assoc, mul_div_cancel₀ _ hα_pos.ne'] at hmul
      have h4 : (k : ℝ) ≤ 4 * c' * u ^ (1 / 4 : ℝ) :=
        le_trans hk_leR (by nlinarith only [hlogu_le, hc'])
      linarith only [h4, hmul]
    -- 2. Check `K * u^(-A) ≤ (c₁ / 2) * k^(-3/2) * ρ_*^k`:
    have herr_le : K * u ^ (-(A : ℝ)) ≤ (c₁ / 2) * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k := by
      have hrho_ge : u ^ (c' * Real.log rhoCramer) ≤ rhoCramer ^ k := by
        rw [Real.rpow_def_of_pos hu_pos,
          show rhoCramer ^ k = Real.exp ((k : ℝ) * Real.log rhoCramer) by
            rw [mul_comm, Real.exp_mul, Real.exp_log rhoCramer_pos, Real.rpow_natCast]]
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonpos_right hk_leR hlog_rho_neg.le
        linarith only [this]
      have hk32_le : (k : ℝ) ^ (3 / 2 : ℝ) ≤ (4 * c') ^ (3 / 2 : ℝ) * u ^ (3 / 8 : ℝ) := by
        have h1 : (k : ℝ) ≤ (4 * c') * u ^ (1 / 4 : ℝ) :=
          le_trans hk_leR (by nlinarith only [hlogu_le, hc'])
        calc (k : ℝ) ^ (3 / 2 : ℝ) ≤ ((4 * c') * u ^ (1 / 4 : ℝ)) ^ (3 / 2 : ℝ) :=
              Real.rpow_le_rpow hk_pos.le h1 (by norm_num)
          _ = (4 * c') ^ (3 / 2 : ℝ) * (u ^ (1 / 4 : ℝ)) ^ (3 / 2 : ℝ) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (4 * c') ^ (3 / 2 : ℝ) * u ^ (3 / 8 : ℝ) := by
              rw [← Real.rpow_mul hu_pos.le]; norm_num
      have hA_gap : (-(A : ℝ)) - c' * Real.log rhoCramer ≤ -1 := by
        have hceil := Nat.le_ceil (c' * (-Real.log rhoCramer))
        dsimp only [A]; push_cast; linarith only [hceil]
      have hU2 : (C_err + 1) ^ (2 : ℕ) ≤ u := by
        have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu_ge); linarith only [this]
      have hCerr_le_u12 : C_err ≤ u ^ (1 / 2 : ℝ) := by
        have hpow : C_err ^ (2 : ℕ) ≤ (u ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast (u ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hu_pos.le]; norm_num
          nlinarith only [hU2, hCerr_pos]
        exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
      have hprod_le : C_err * u ^ (3 / 8 : ℝ) ≤ u ^ (1 : ℝ) := by
        calc C_err * u ^ (3 / 8 : ℝ) ≤ u ^ (1 / 2 : ℝ) * u ^ (3 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_right hCerr_le_u12 (by positivity)
          _ = u ^ (7 / 8 : ℝ) := by rw [← Real.rpow_add hu_pos]; norm_num
          _ ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu_ge1 (by norm_num)
      have hpow_le : u ^ (-(A : ℝ)) ≤ u ^ (c' * Real.log rhoCramer) * u ^ (-1 : ℝ) := by
        rw [← Real.rpow_add hu_pos]
        exact Real.rpow_le_rpow_of_exponent_le hu_ge1 (by linarith only [hA_gap])
      have hstep : K * (k : ℝ) ^ (3 / 2 : ℝ) * u ^ (-(A : ℝ)) ≤ (c₁ / 2) * rhoCramer ^ k := by
        have hrew_C : K * (4 * c') ^ (3 / 2 : ℝ) = (c₁ / 2) * C_err := by
          dsimp only [C_err]; field_simp [hc₁.ne']
        calc K * (k : ℝ) ^ (3 / 2 : ℝ) * u ^ (-(A : ℝ))
            ≤ K * ((4 * c') ^ (3 / 2 : ℝ) * u ^ (3 / 8 : ℝ)) * (u ^ (c' * Real.log rhoCramer) * u ^ (-1 : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hk32_le hK_pos.le) hpow_le (by positivity) (by positivity)
          _ = (c₁ / 2) * (C_err * u ^ (3 / 8 : ℝ) * u ^ (-1 : ℝ)) * u ^ (c' * Real.log rhoCramer) := by
              rw [← mul_assoc K, hrew_C]; ring
          _ ≤ (c₁ / 2) * (u ^ (1 : ℝ) * u ^ (-1 : ℝ)) * u ^ (c' * Real.log rhoCramer) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_right hprod_le (by positivity)
          _ = (c₁ / 2) * u ^ (c' * Real.log rhoCramer) := by
              rw [← Real.rpow_add hu_pos]; norm_num
          _ ≤ (c₁ / 2) * rhoCramer ^ k := mul_le_mul_of_nonneg_left hrho_ge (by positivity)
      have hk32_pos : 0 < (k : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hk_pos _
      rw [Real.rpow_neg hk_pos.le]
      have hmul_comm : K * u ^ (-(A : ℝ)) * (k : ℝ) ^ (3 / 2 : ℝ) = K * (k : ℝ) ^ (3 / 2 : ℝ) * u ^ (-(A : ℝ)) := by ring
      have hdiv := (le_div_iff₀ hk32_pos).mpr (by linarith only [hstep, hmul_comm] :
        K * u ^ (-(A : ℝ)) * (k : ℝ) ^ (3 / 2 : ℝ) ≤ (c₁ / 2) * rhoCramer ^ k)
      have hrhs_eq : (c₁ / 2) * rhoCramer ^ k / (k : ℝ) ^ (3 / 2 : ℝ) =
          (c₁ / 2) * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ * rhoCramer ^ k := by ring
      linarith only [hdiv, hrhs_eq]
    have htv_k := htv hX2 hk_le_win
    have hbd := hboth k hk1
    refine ⟨hk1, ?_, ?_⟩
    · have h1 := (abs_le.mp htv_k).1; linarith only [h1, herr_le, hbd.1]
    · have h2 := (abs_le.mp htv_k).2; linarith only [h2, herr_le, hbd.2]
  refine ⟨c₁ / 2, c₂ + c₁ / 2, by positivity, by positivity, ?_, ?_⟩
  · filter_upwards [Filter.eventually_ge_atTop X₀] with X hX
    exact ⟨(hev_two X hX).2.1, (hev_two X hX).2.2⟩
  · have hk_atTop : Filter.Tendsto (fun X : ℕ => ⌊c' * Real.log (Real.log (X : ℝ))⌋₊) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      refine ⟨⌈Real.exp (Real.exp (((M : ℝ) + 1) / c'))⌉₊ + 2, fun X hX => ?_⟩
      have h1 : Real.exp (Real.exp (((M : ℝ) + 1) / c')) ≤ (X : ℝ) := by
        have ha := Nat.le_ceil (Real.exp (Real.exp (((M : ℝ) + 1) / c')))
        have hb : (⌈Real.exp (Real.exp (((M : ℝ) + 1) / c'))⌉₊ : ℝ) + 2 ≤ (X : ℝ) := by exact_mod_cast hX
        linarith only [ha, hb]
      have hlog1 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at hlog1
      have hlog2 := Real.log_le_log (Real.exp_pos _) hlog1; rw [Real.log_exp] at hlog2
      have hmul := (div_le_iff₀ hc').mp hlog2
      have hfl := Nat.lt_floor_add_one (c' * Real.log (Real.log (X : ℝ)))
      have hM_le : (M : ℝ) ≤ (⌊c' * Real.log (Real.log (X : ℝ))⌋₊ : ℝ) := by linarith only [hmul, hfl]
      exact_mod_cast hM_le
    have hlog_div : Filter.Tendsto (fun k : ℕ => Real.log (k : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      refine ⟨⌈4 / ε ^ 2⌉₊ + 1, fun k hk => ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
      have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega))
      have hlog_le : Real.log (k : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
        have ha := Real.log_le_sub_one_of_pos hrt_pos
        have hb : Real.log (k : ℝ) = 2 * Real.log (Real.sqrt (k : ℝ)) := by rw [Real.log_sqrt hk_pos.le]; ring
        linarith only [ha, hb]
      have hdiv_le : Real.log (k : ℝ) / (k : ℝ) ≤ 2 / Real.sqrt (k : ℝ) := by
        have hrt2 : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
        calc Real.log (k : ℝ) / (k : ℝ) ≤ (2 * Real.sqrt (k : ℝ)) / (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) := by
              rw [hrt2]; exact div_le_div_of_nonneg_right hlog_le hk_pos.le
          _ = 2 / Real.sqrt (k : ℝ) := by rw [mul_div_mul_right _ _ hrt_pos.ne']
      have hrt_gt : 2 / ε < Real.sqrt (k : ℝ) := by
        have hk_gt : (2 / ε) ^ 2 < (k : ℝ) := by
          have ha := Nat.le_ceil (4 / ε ^ 2)
          have hb : (⌈4 / ε ^ 2⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
          rw [div_pow]; norm_num; linarith only [ha, hb]
        calc 2 / ε = Real.sqrt ((2 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ < Real.sqrt (k : ℝ) := Real.sqrt_lt_sqrt (by positivity) hk_gt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hk_pos.le)]
      exact lt_of_le_of_lt hdiv_le ((div_lt_iff₀ hrt_pos).mpr (by have := (div_lt_iff₀ hε).mp hrt_gt; linarith only [this]))
    have hconst_div : ∀ C : ℝ, Filter.Tendsto (fun k : ℕ => C / (k : ℝ)) Filter.atTop (nhds 0) := by
      intro C; rw [Metric.tendsto_atTop]; intro ε hε
      refine ⟨⌈(|C| + 1) / ε⌉₊ + 1, fun k hk => ?_⟩
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hk_pos, div_lt_iff₀ hk_pos]
      have h1 : (|C| + 1) / ε < (k : ℝ) := by
        have ha := Nat.le_ceil ((|C| + 1) / ε)
        have hb : (⌈(|C| + 1) / ε⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
        linarith only [ha, hb]
      linarith only [(div_lt_iff₀ hε).mp h1]
    have hlo_lim : Filter.Tendsto
        (fun X : ℕ => Real.log (c₁ / 2) / (⌊c' * Real.log (Real.log (X : ℝ))⌋₊ : ℝ) -
          (3 / 2 : ℝ) * (Real.log (⌊c' * Real.log (Real.log (X : ℝ))⌋₊ : ℝ) / (⌊c' * Real.log (Real.log (X : ℝ))⌋₊ : ℝ)) +
          Real.log rhoCramer) Filter.atTop (nhds (Real.log rhoCramer)) := by
      have h := (((hconst_div (Real.log (c₁ / 2))).comp hk_atTop).sub
        ((hlog_div.comp hk_atTop).const_mul (3 / 2 : ℝ))).add (tendsto_const_nhds (x := Real.log rhoCramer))
      simpa only [Function.comp_def, mul_zero, sub_zero, zero_add] using h
    have hhi_lim : Filter.Tendsto
        (fun X : ℕ => Real.log (c₂ + c₁ / 2) / (⌊c' * Real.log (Real.log (X : ℝ))⌋₊ : ℝ) -
          (3 / 2 : ℝ) * (Real.log (⌊c' * Real.log (Real.log (X : ℝ))⌋₊ : ℝ) / (⌊c' * Real.log (Real.log (X : ℝ))⌋₊ : ℝ)) +
          Real.log rhoCramer) Filter.atTop (nhds (Real.log rhoCramer)) := by
      have h := (((hconst_div (Real.log (c₂ + c₁ / 2))).comp hk_atTop).sub
        ((hlog_div.comp hk_atTop).const_mul (3 / 2 : ℝ))).add (tendsto_const_nhds (x := Real.log rhoCramer))
      simpa only [Function.comp_def, mul_zero, sub_zero, zero_add] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop X₀] with X hX
      obtain ⟨hk1, hlo, _⟩ := hev_two X hX
      set k := ⌊c' * Real.log (Real.log (X : ℝ))⌋₊
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hpos_lo : 0 < (c₁ / 2) * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k :=
        mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hk_pos _)) (pow_pos rhoCramer_pos k)
      have hlog := Real.log_le_log hpos_lo hlo
      rw [Real.log_mul (mul_pos (by positivity) (Real.rpow_pos_of_pos hk_pos _)).ne' (pow_pos rhoCramer_pos k).ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hk_pos _).ne',
        Real.log_rpow hk_pos, Real.log_pow] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hk_pos.le
      have hrew : (Real.log (c₁ / 2) + -(3 / 2 : ℝ) * Real.log (k : ℝ) + (k : ℝ) * Real.log rhoCramer) / (k : ℝ) =
          Real.log (c₁ / 2) / (k : ℝ) - (3 / 2 : ℝ) * (Real.log (k : ℝ) / (k : ℝ)) + Real.log rhoCramer := by
        field_simp [hk_pos.ne']; ring
      linarith only [hdiv, hrew]
    · filter_upwards [Filter.eventually_ge_atTop X₀] with X hX
      obtain ⟨hk1, hlo, hhi⟩ := hev_two X hX
      set k := ⌊c' * Real.log (Real.log (X : ℝ))⌋₊
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hpos : 0 < probIcc X (fun n => coeffSurvives k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n)) :=
        lt_of_lt_of_le (mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hk_pos _)) (pow_pos rhoCramer_pos k)) hlo
      have hlog := Real.log_le_log hpos hhi
      rw [Real.log_mul (mul_pos (by positivity) (Real.rpow_pos_of_pos hk_pos _)).ne' (pow_pos rhoCramer_pos k).ne',
        Real.log_mul (by positivity) (Real.rpow_pos_of_pos hk_pos _).ne',
        Real.log_rpow hk_pos, Real.log_pow] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hk_pos.le
      have hrew : (Real.log (c₂ + c₁ / 2) + -(3 / 2 : ℝ) * Real.log (k : ℝ) + (k : ℝ) * Real.log rhoCramer) / (k : ℝ) =
          Real.log (c₂ + c₁ / 2) / (k : ℝ) - (3 / 2 : ℝ) * (Real.log (k : ℝ) / (k : ℝ)) + Real.log rhoCramer := by
        field_simp [hk_pos.ne']; ring
      linarith only [hdiv, hrew]

end SharpHorizonAndPastTerrasLifting

/-! ## Part 5: Master Capstone — The Complete Terras–Cramér–Ballot Stopping-Time Survival Law -/

section MasterCapstone

/-- **Master Capstone Theorem (`terras_cramer_ballot_survival_law_master`)**:
Unconditionally establishes the complete sharp Terras–Cramér–Ballot stopping-time survival theory:
1. **Exact Cramér Survival Base & Sharp Horizon**: `ρ_* = 2^(H_2(θ_*) - 1) ∈ (0.965, 0.967)` and
   `c_hor = 1 / log(2 / ρ_*) ∈ (1.37, 1.38) < 1 / log 2`;
2. **Exact Zero-Error `mod 2^k` & `terrasCumDensity` Realization**:
   `resProb k (coeffSurvives k) = survProb k = 1 - terrasCumDensity k` for every `k : ℕ`, with
   `coeffSurvives k n ↔ ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ k)`;
3. **Exact Two-Sided `Θ(k^{-3/2} ρ_*^k)` Ballot-Survival Asymptotic & Log Rate**:
   `∃ 0 < c₁, c₂, ∀ k ≥ 1, c₁ k^{-3/2} ρ_*^k ≤ survProb k ≤ c₂ k^{-3/2} ρ_*^k` and
   `(1 / k) * log(survProb k) → log ρ_*`;
4. **Sharp `1 / log(2 / ρ_*)` Terras Horizon on `[1, X]`**:
   for every `0 < c' < terrasCramerHorizon` (`k(X) = ⌊c' log X⌋₊`), both the two-sided
   `Θ(k^{-3/2} ρ_*^k)` survival law and exact log rate `→ log ρ_*` hold on `[1, X]`;
5. **Full `4.82×`-Past-Terras (`0 < c < 2 / log(4/3)`) Shifted-Window Survival Law**:
   for every `0 < c < 2 / log(4/3)`, superpolynomial TV coupling holds up to linear-in-`log X`
   window lengths, every fixed `k` converges to `survProb k`, and every growing window
   `k(X) = ⌊c' log(log X)⌋₊` (`c' > 0`) satisfies both the two-sided `Θ(k^{-3/2} ρ_*^k)` law
   and exact Cramér log rate `→ log ρ_*` on `[1, X]`. -/
theorem terras_cramer_ballot_survival_law_master :
    (rhoCramer = (2 : ℝ) ^ (binEntropy2 thetaCramer - 1) ∧
      ((965 / 1000 : ℝ) < rhoCramer ∧ rhoCramer < (967 / 1000 : ℝ)) ∧
      ((137 / 100 : ℝ) < terrasCramerHorizon ∧ terrasCramerHorizon < (138 / 100 : ℝ) ∧
        terrasCramerHorizon < 1 / Real.log 2)) ∧
    (∀ k : ℕ, resProb k (coeffSurvives k) = survProb k ∧ survProb k = 1 - terrasCumDensity k) ∧
    (∀ k n : ℕ, coeffSurvives k n ↔ ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ k)) ∧
    ((∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ k : ℕ, 1 ≤ k →
        c₁ * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k ≤ survProb k ∧
        survProb k ≤ c₂ * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k) ∧
      Filter.Tendsto (fun k : ℕ => Real.log (survProb k) / (k : ℝ))
        Filter.atTop (nhds (Real.log rhoCramer))) ∧
    (∀ {c' : ℝ}, 0 < c' → c' < terrasCramerHorizon →
      ∃ c₁' c₂' : ℝ, 0 < c₁' ∧ 0 < c₂' ∧
        (∀ᶠ X : ℕ in Filter.atTop,
          let k := ⌊c' * Real.log (X : ℝ)⌋₊
          c₁' * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k ≤ probIcc X (coeffSurvives k) ∧
          probIcc X (coeffSurvives k) ≤ c₂' * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k) ∧
        Filter.Tendsto
          (fun X : ℕ => Real.log (probIcc X (coeffSurvives ⌊c' * Real.log (X : ℝ)⌋₊)) /
            (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ))
          Filter.atTop (nhds (Real.log rhoCramer))) ∧
    (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      (∀ A : ℕ, 1 ≤ A → ∃ K : ℝ, 0 < K ∧
        ∀ {X k : ℕ}, 2 ≤ X →
          k ≤ ⌊((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * Real.log (X : ℝ) / Real.log 2⌋₊ →
          |probIcc X (fun n => coeffSurvives k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n)) - survProb k| ≤
            K * (Real.log (X : ℝ)) ^ (-(A : ℝ))) ∧
      (∀ {c' : ℝ}, 0 < c' →
        ∃ c₁' c₂' : ℝ, 0 < c₁' ∧ 0 < c₂' ∧
          (∀ᶠ X : ℕ in Filter.atTop,
            let t := ⌊c * Real.log (X : ℝ)⌋₊
            let k := ⌊c' * Real.log (Real.log (X : ℝ))⌋₊
            c₁' * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k ≤
              probIcc X (fun n => coeffSurvives k (compIter t n)) ∧
            probIcc X (fun n => coeffSurvives k (compIter t n)) ≤
              c₂' * (k : ℝ) ^ (-(3 / 2 : ℝ)) * rhoCramer ^ k) ∧
          Filter.Tendsto
            (fun X : ℕ =>
              Real.log (probIcc X (fun n => coeffSurvives ⌊c' * Real.log (Real.log (X : ℝ))⌋₊ (compIter ⌊c * Real.log (X : ℝ)⌋₊ n))) /
                (⌊c' * Real.log (Real.log (X : ℝ))⌋₊ : ℝ))
            Filter.atTop (nhds (Real.log rhoCramer)))) :=
  ⟨⟨rhoCramer_eq_two_rpow_entropy, rhoCramer_bounds, terrasCramerHorizon_bounds⟩,
   fun k => ⟨resProb_coeffSurvives_eq_survProb k, survProb_eq_one_sub_terrasCumDensity k⟩,
   coeffSurvives_iff_not_coeffStoppingTime_le,
   ⟨survProb_theta_asymptotic, tendsto_log_survProb_div_k⟩,
   fun hc' hc'_lt => collatz_coeffSurvives_sharp_terras_horizon hc' hc'_lt,
   fun hc0 hclt =>
     ⟨fun A hA => probIcc_coeffSurvives_shifted_tv_past_terras A hA hc0 hclt,
      fun hc' => collatz_shifted_coeffSurvives_growing_past_terras hc0 hclt hc'⟩⟩

end MasterCapstone

end TerrasCramerBallotSurvivalLaw

end
