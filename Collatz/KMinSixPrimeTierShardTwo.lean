module

public import Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Collatz.TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
public import Collatz.ZeroDataKMinFiveAndSixPrimeEngine
public import Collatz.ZeroDataSwarBitPackedPrimeEngine

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Tactic.NormNum

/-!
# `k_min = 6` Prime Tier Shard 2 (`p ∈ {281, 283, 293}`)

Certifies exact multiplicative orders `syrOrder p = L`, strict `k = 6` Frobenius trace bounds
`(gramMat (syrCenteredR p 3 L ^ 6)).trace < r_p < 1`, and exponential `χ²`, TV, and KL
contraction to uniform on `ZMod p` for `p ∈ {281, 283, 293}` using the zero-multiplication
SWAR bit-packed engine `ZeroDataSwarBitPackedPrimeEngine` (`s = 16`, `w = 34`, zero stored matrices).
-/

@[expose] public section

namespace KMinSixPrimeTierShardTwo

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open ZeroDataKMinFiveAndSixPrimeEngine
open ZeroDataSwarBitPackedPrimeEngine

private theorem syrOrder_281_chk : checkSyrOrder 281 70 = true := by decide +kernel
private theorem syrOrder_283_chk : checkSyrOrder 283 94 = true := by decide +kernel
private theorem syrOrder_293_chk : checkSyrOrder 293 292 = true := by decide +kernel

private theorem chk_k6_281 : certKSwar 6 281 9 16 34 141 44 100 = true := by decide +kernel
private theorem chk_k6_283 : certKSwar 6 283 9 16 34 142 44 100 = true := by decide +kernel
private theorem chk_k6_293 : certKSwar 6 293 9 16 34 147 47 100 = true := by decide +kernel

/-- Exact multiplicative order of `2` modulo `281`: `syrOrder 281 = 70`. -/
theorem syrOrder_281_eq : syrOrder 281 = 70 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_281_chk

/-- Exact multiplicative order of `2` modulo `283`: `syrOrder 283 = 94`. -/
theorem syrOrder_283_eq : syrOrder 283 = 94 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_283_chk

/-- Exact multiplicative order of `2` modulo `293`: `syrOrder 293 = 292`. -/
theorem syrOrder_293_eq : syrOrder 293 = 292 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_293_chk

/-- Strict `k = 6` Frobenius contraction bound for `p = 281` (`L = 70`): `< 44/100`. -/
theorem syrCent_gram_trace_lt_281 :
    (gramMat (syrCenteredR 281 3 70 ^ 6)).trace < (44 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 281) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 281 9 16 34 70 141 44 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_281

/-- Strict `k = 6` Frobenius contraction bound for `p = 283` (`L = 94`): `< 44/100`. -/
theorem syrCent_gram_trace_lt_283 :
    (gramMat (syrCenteredR 283 3 94 ^ 6)).trace < (44 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 283) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 283 9 16 34 94 142 44 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_283

/-- Strict `k = 6` Frobenius contraction bound for `p = 293` (`L = 292`): `< 47/100`. -/
theorem syrCent_gram_trace_lt_293 :
    (gramMat (syrCenteredR 293 3 292 ^ 6)).trace < (47 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 293) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 293 9 16 34 292 147 47 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_293

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 281` at stride `k = 6` (`r = 44/100`). -/
theorem syr_prime_contraction_281 :
    ∀ (μ : ZMod 281 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 281 (syrAdjIter 281 (6 * t) μ) ≤ ((44 : ℝ) / 100) ^ t * chiSqDist 281 μ ∧
        tvDist 281 (syrAdjIter 281 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((44 : ℝ) / 100) ^ t * chiSqDist 281 μ) ∧
        klUnifDist 281 (syrAdjIter 281 (6 * t) μ) ≤ ((44 : ℝ) / 100) ^ t * chiSqDist 281 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 281 (syrAdjIter 281 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 281 (syrAdjIter 281 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 281 (syrAdjIter 281 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 281) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 281 70 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_281_eq (by decide)
    ((44 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_281

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 283` at stride `k = 6` (`r = 44/100`). -/
theorem syr_prime_contraction_283 :
    ∀ (μ : ZMod 283 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 283 (syrAdjIter 283 (6 * t) μ) ≤ ((44 : ℝ) / 100) ^ t * chiSqDist 283 μ ∧
        tvDist 283 (syrAdjIter 283 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((44 : ℝ) / 100) ^ t * chiSqDist 283 μ) ∧
        klUnifDist 283 (syrAdjIter 283 (6 * t) μ) ≤ ((44 : ℝ) / 100) ^ t * chiSqDist 283 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 283 (syrAdjIter 283 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 283 (syrAdjIter 283 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 283 (syrAdjIter 283 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 283) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 283 94 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_283_eq (by decide)
    ((44 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_283

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 293` at stride `k = 6` (`r = 47/100`). -/
theorem syr_prime_contraction_293 :
    ∀ (μ : ZMod 293 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 293 (syrAdjIter 293 (6 * t) μ) ≤ ((47 : ℝ) / 100) ^ t * chiSqDist 293 μ ∧
        tvDist 293 (syrAdjIter 293 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((47 : ℝ) / 100) ^ t * chiSqDist 293 μ) ∧
        klUnifDist 293 (syrAdjIter 293 (6 * t) μ) ≤ ((47 : ℝ) / 100) ^ t * chiSqDist 293 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 293 (syrAdjIter 293 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 293 (syrAdjIter 293 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 293 (syrAdjIter 293 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 293) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 293 292 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_293_eq (by decide)
    ((47 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_293

end KMinSixPrimeTierShardTwo
end
