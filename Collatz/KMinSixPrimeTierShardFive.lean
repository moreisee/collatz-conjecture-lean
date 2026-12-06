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
# `k_min = 6` Prime Tier Shard 5 (`p ∈ {353, 359, 367, 373}`)

Certifies exact multiplicative orders `syrOrder p = L`, strict `k = 6` Frobenius trace bounds
`(gramMat (syrCenteredR p 3 L ^ 6)).trace < r_p < 1`, and exponential `χ²`, TV, and KL
contraction to uniform on `ZMod p` for `p ∈ {353, 359, 367, 373}` using the zero-multiplication
SWAR bit-packed engine `ZeroDataSwarBitPackedPrimeEngine` (`s = 17`, `w = 36`, zero stored matrices).
-/

@[expose] public section

namespace KMinSixPrimeTierShardFive

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open ZeroDataKMinFiveAndSixPrimeEngine
open ZeroDataSwarBitPackedPrimeEngine

private theorem syrOrder_353_chk : checkSyrOrder 353 88 = true := by decide +kernel
private theorem syrOrder_359_chk : checkSyrOrder 359 179 = true := by decide +kernel
private theorem syrOrder_367_chk : checkSyrOrder 367 183 = true := by decide +kernel
private theorem syrOrder_373_chk : checkSyrOrder 373 372 = true := by decide +kernel

private theorem chk_k6_353 : certKSwar 6 353 9 17 36 177 51 100 = true := by decide +kernel
private theorem chk_k6_359 : certKSwar 6 359 9 17 36 180 52 100 = true := by decide +kernel
private theorem chk_k6_367 : certKSwar 6 367 9 17 36 184 53 100 = true := by decide +kernel
private theorem chk_k6_373 : certKSwar 6 373 9 17 36 187 54 100 = true := by decide +kernel

/-- Exact multiplicative order of `2` modulo `353`: `syrOrder 353 = 88`. -/
theorem syrOrder_353_eq : syrOrder 353 = 88 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_353_chk

/-- Exact multiplicative order of `2` modulo `359`: `syrOrder 359 = 179`. -/
theorem syrOrder_359_eq : syrOrder 359 = 179 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_359_chk

/-- Exact multiplicative order of `2` modulo `367`: `syrOrder 367 = 183`. -/
theorem syrOrder_367_eq : syrOrder 367 = 183 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_367_chk

/-- Exact multiplicative order of `2` modulo `373`: `syrOrder 373 = 372`. -/
theorem syrOrder_373_eq : syrOrder 373 = 372 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_373_chk

/-- Strict `k = 6` Frobenius contraction bound for `p = 353` (`L = 88`): `< 51/100`. -/
theorem syrCent_gram_trace_lt_353 :
    (gramMat (syrCenteredR 353 3 88 ^ 6)).trace < (51 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 353) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 353 9 17 36 88 177 51 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_353

/-- Strict `k = 6` Frobenius contraction bound for `p = 359` (`L = 179`): `< 52/100`. -/
theorem syrCent_gram_trace_lt_359 :
    (gramMat (syrCenteredR 359 3 179 ^ 6)).trace < (52 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 359) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 359 9 17 36 179 180 52 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_359

/-- Strict `k = 6` Frobenius contraction bound for `p = 367` (`L = 183`): `< 53/100`. -/
theorem syrCent_gram_trace_lt_367 :
    (gramMat (syrCenteredR 367 3 183 ^ 6)).trace < (53 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 367) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 367 9 17 36 183 184 53 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_367

/-- Strict `k = 6` Frobenius contraction bound for `p = 373` (`L = 372`): `< 54/100`. -/
theorem syrCent_gram_trace_lt_373 :
    (gramMat (syrCenteredR 373 3 372 ^ 6)).trace < (54 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 373) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 373 9 17 36 372 187 54 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_373

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 353` at stride `k = 6` (`r = 51/100`). -/
theorem syr_prime_contraction_353 :
    ∀ (μ : ZMod 353 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 353 (syrAdjIter 353 (6 * t) μ) ≤ ((51 : ℝ) / 100) ^ t * chiSqDist 353 μ ∧
        tvDist 353 (syrAdjIter 353 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((51 : ℝ) / 100) ^ t * chiSqDist 353 μ) ∧
        klUnifDist 353 (syrAdjIter 353 (6 * t) μ) ≤ ((51 : ℝ) / 100) ^ t * chiSqDist 353 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 353 (syrAdjIter 353 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 353 (syrAdjIter 353 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 353 (syrAdjIter 353 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 353) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 353 88 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_353_eq (by decide)
    ((51 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_353

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 359` at stride `k = 6` (`r = 52/100`). -/
theorem syr_prime_contraction_359 :
    ∀ (μ : ZMod 359 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 359 (syrAdjIter 359 (6 * t) μ) ≤ ((52 : ℝ) / 100) ^ t * chiSqDist 359 μ ∧
        tvDist 359 (syrAdjIter 359 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((52 : ℝ) / 100) ^ t * chiSqDist 359 μ) ∧
        klUnifDist 359 (syrAdjIter 359 (6 * t) μ) ≤ ((52 : ℝ) / 100) ^ t * chiSqDist 359 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 359 (syrAdjIter 359 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 359 (syrAdjIter 359 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 359 (syrAdjIter 359 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 359) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 359 179 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_359_eq (by decide)
    ((52 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_359

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 367` at stride `k = 6` (`r = 53/100`). -/
theorem syr_prime_contraction_367 :
    ∀ (μ : ZMod 367 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 367 (syrAdjIter 367 (6 * t) μ) ≤ ((53 : ℝ) / 100) ^ t * chiSqDist 367 μ ∧
        tvDist 367 (syrAdjIter 367 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((53 : ℝ) / 100) ^ t * chiSqDist 367 μ) ∧
        klUnifDist 367 (syrAdjIter 367 (6 * t) μ) ≤ ((53 : ℝ) / 100) ^ t * chiSqDist 367 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 367 (syrAdjIter 367 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 367 (syrAdjIter 367 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 367 (syrAdjIter 367 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 367) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 367 183 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_367_eq (by decide)
    ((53 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_367

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 373` at stride `k = 6` (`r = 54/100`). -/
theorem syr_prime_contraction_373 :
    ∀ (μ : ZMod 373 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 373 (syrAdjIter 373 (6 * t) μ) ≤ ((54 : ℝ) / 100) ^ t * chiSqDist 373 μ ∧
        tvDist 373 (syrAdjIter 373 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((54 : ℝ) / 100) ^ t * chiSqDist 373 μ) ∧
        klUnifDist 373 (syrAdjIter 373 (6 * t) μ) ≤ ((54 : ℝ) / 100) ^ t * chiSqDist 373 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 373 (syrAdjIter 373 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 373 (syrAdjIter 373 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 373 (syrAdjIter 373 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 373) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 373 372 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_373_eq (by decide)
    ((54 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_373

end KMinSixPrimeTierShardFive
end
