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
# `k_min = 6` Prime Tier Shard 6 (`p ∈ {379, 383, 389, 397}`)

Certifies exact multiplicative orders `syrOrder p = L`, strict `k = 6` Frobenius trace bounds
`(gramMat (syrCenteredR p 3 L ^ 6)).trace < r_p < 1`, and exponential `χ²`, TV, and KL
contraction to uniform on `ZMod p` for `p ∈ {379, 383, 389, 397}` using the zero-multiplication
SWAR bit-packed engine `ZeroDataSwarBitPackedPrimeEngine` (`s = 17`, `w = 36`, zero stored matrices).
-/

@[expose] public section

namespace KMinSixPrimeTierShardSix

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open ZeroDataKMinFiveAndSixPrimeEngine
open ZeroDataSwarBitPackedPrimeEngine

private theorem syrOrder_379_chk : checkSyrOrder 379 378 = true := by decide +kernel
private theorem syrOrder_383_chk : checkSyrOrder 383 191 = true := by decide +kernel
private theorem syrOrder_389_chk : checkSyrOrder 389 388 = true := by decide +kernel
private theorem syrOrder_397_chk : checkSyrOrder 397 44 = true := by decide +kernel

private theorem chk_k6_379 : certKSwar 6 379 9 17 36 190 56 100 = true := by decide +kernel
private theorem chk_k6_383 : certKSwar 6 383 9 17 36 192 55 100 = true := by decide +kernel
private theorem chk_k6_389 : certKSwar 6 389 9 17 36 195 55 100 = true := by decide +kernel
private theorem chk_k6_397 : certKSwar 6 397 9 17 36 199 57 100 = true := by decide +kernel

/-- Exact multiplicative order of `2` modulo `379`: `syrOrder 379 = 378`. -/
theorem syrOrder_379_eq : syrOrder 379 = 378 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_379_chk

/-- Exact multiplicative order of `2` modulo `383`: `syrOrder 383 = 191`. -/
theorem syrOrder_383_eq : syrOrder 383 = 191 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_383_chk

/-- Exact multiplicative order of `2` modulo `389`: `syrOrder 389 = 388`. -/
theorem syrOrder_389_eq : syrOrder 389 = 388 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_389_chk

/-- Exact multiplicative order of `2` modulo `397`: `syrOrder 397 = 44`. -/
theorem syrOrder_397_eq : syrOrder 397 = 44 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_397_chk

/-- Strict `k = 6` Frobenius contraction bound for `p = 379` (`L = 378`): `< 56/100`. -/
theorem syrCent_gram_trace_lt_379 :
    (gramMat (syrCenteredR 379 3 378 ^ 6)).trace < (56 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 379) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 379 9 17 36 378 190 56 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_379

/-- Strict `k = 6` Frobenius contraction bound for `p = 383` (`L = 191`): `< 55/100`. -/
theorem syrCent_gram_trace_lt_383 :
    (gramMat (syrCenteredR 383 3 191 ^ 6)).trace < (55 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 383) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 383 9 17 36 191 192 55 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_383

/-- Strict `k = 6` Frobenius contraction bound for `p = 389` (`L = 388`): `< 55/100`. -/
theorem syrCent_gram_trace_lt_389 :
    (gramMat (syrCenteredR 389 3 388 ^ 6)).trace < (55 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 389) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 389 9 17 36 388 195 55 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_389

/-- Strict `k = 6` Frobenius contraction bound for `p = 397` (`L = 44`): `< 57/100`. -/
theorem syrCent_gram_trace_lt_397 :
    (gramMat (syrCenteredR 397 3 44 ^ 6)).trace < (57 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 397) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 397 9 17 36 44 199 57 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_397

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 379` at stride `k = 6` (`r = 56/100`). -/
theorem syr_prime_contraction_379 :
    ∀ (μ : ZMod 379 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 379 (syrAdjIter 379 (6 * t) μ) ≤ ((56 : ℝ) / 100) ^ t * chiSqDist 379 μ ∧
        tvDist 379 (syrAdjIter 379 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((56 : ℝ) / 100) ^ t * chiSqDist 379 μ) ∧
        klUnifDist 379 (syrAdjIter 379 (6 * t) μ) ≤ ((56 : ℝ) / 100) ^ t * chiSqDist 379 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 379 (syrAdjIter 379 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 379 (syrAdjIter 379 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 379 (syrAdjIter 379 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 379) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 379 378 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_379_eq (by decide)
    ((56 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_379

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 383` at stride `k = 6` (`r = 55/100`). -/
theorem syr_prime_contraction_383 :
    ∀ (μ : ZMod 383 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 383 (syrAdjIter 383 (6 * t) μ) ≤ ((55 : ℝ) / 100) ^ t * chiSqDist 383 μ ∧
        tvDist 383 (syrAdjIter 383 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((55 : ℝ) / 100) ^ t * chiSqDist 383 μ) ∧
        klUnifDist 383 (syrAdjIter 383 (6 * t) μ) ≤ ((55 : ℝ) / 100) ^ t * chiSqDist 383 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 383 (syrAdjIter 383 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 383 (syrAdjIter 383 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 383 (syrAdjIter 383 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 383) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 383 191 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_383_eq (by decide)
    ((55 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_383

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 389` at stride `k = 6` (`r = 55/100`). -/
theorem syr_prime_contraction_389 :
    ∀ (μ : ZMod 389 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 389 (syrAdjIter 389 (6 * t) μ) ≤ ((55 : ℝ) / 100) ^ t * chiSqDist 389 μ ∧
        tvDist 389 (syrAdjIter 389 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((55 : ℝ) / 100) ^ t * chiSqDist 389 μ) ∧
        klUnifDist 389 (syrAdjIter 389 (6 * t) μ) ≤ ((55 : ℝ) / 100) ^ t * chiSqDist 389 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 389 (syrAdjIter 389 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 389 (syrAdjIter 389 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 389 (syrAdjIter 389 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 389) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 389 388 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_389_eq (by decide)
    ((55 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_389

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 397` at stride `k = 6` (`r = 57/100`). -/
theorem syr_prime_contraction_397 :
    ∀ (μ : ZMod 397 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 397 (syrAdjIter 397 (6 * t) μ) ≤ ((57 : ℝ) / 100) ^ t * chiSqDist 397 μ ∧
        tvDist 397 (syrAdjIter 397 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((57 : ℝ) / 100) ^ t * chiSqDist 397 μ) ∧
        klUnifDist 397 (syrAdjIter 397 (6 * t) μ) ≤ ((57 : ℝ) / 100) ^ t * chiSqDist 397 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 397 (syrAdjIter 397 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 397 (syrAdjIter 397 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 397 (syrAdjIter 397 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 397) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 397 44 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_397_eq (by decide)
    ((57 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_397

end KMinSixPrimeTierShardSix
end
