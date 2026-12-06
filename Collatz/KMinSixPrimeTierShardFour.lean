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
# `k_min = 6` Prime Tier Shard 4 (`p ∈ {331, 337, 347, 349}`)

Certifies exact multiplicative orders `syrOrder p = L`, strict `k = 6` Frobenius trace bounds
`(gramMat (syrCenteredR p 3 L ^ 6)).trace < r_p < 1`, and exponential `χ²`, TV, and KL
contraction to uniform on `ZMod p` for `p ∈ {331, 337, 347, 349}` using the zero-multiplication
SWAR bit-packed engine `ZeroDataSwarBitPackedPrimeEngine` (`s = 17`, `w = 36`, zero stored matrices).
-/

@[expose] public section

namespace KMinSixPrimeTierShardFour

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open ZeroDataKMinFiveAndSixPrimeEngine
open ZeroDataSwarBitPackedPrimeEngine

private theorem syrOrder_331_chk : checkSyrOrder 331 30 = true := by decide +kernel
private theorem syrOrder_337_chk : checkSyrOrder 337 21 = true := by decide +kernel
private theorem syrOrder_347_chk : checkSyrOrder 347 346 = true := by decide +kernel
private theorem syrOrder_349_chk : checkSyrOrder 349 348 = true := by decide +kernel

private theorem chk_k6_331 : certKSwar 6 331 9 17 36 166 48 100 = true := by decide +kernel
private theorem chk_k6_337 : certKSwar 6 337 9 17 36 169 49 100 = true := by decide +kernel
private theorem chk_k6_347 : certKSwar 6 347 9 17 36 174 52 100 = true := by decide +kernel
private theorem chk_k6_349 : certKSwar 6 349 9 17 36 175 51 100 = true := by decide +kernel

/-- Exact multiplicative order of `2` modulo `331`: `syrOrder 331 = 30`. -/
theorem syrOrder_331_eq : syrOrder 331 = 30 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_331_chk

/-- Exact multiplicative order of `2` modulo `337`: `syrOrder 337 = 21`. -/
theorem syrOrder_337_eq : syrOrder 337 = 21 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_337_chk

/-- Exact multiplicative order of `2` modulo `347`: `syrOrder 347 = 346`. -/
theorem syrOrder_347_eq : syrOrder 347 = 346 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_347_chk

/-- Exact multiplicative order of `2` modulo `349`: `syrOrder 349 = 348`. -/
theorem syrOrder_349_eq : syrOrder 349 = 348 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_349_chk

/-- Strict `k = 6` Frobenius contraction bound for `p = 331` (`L = 30`): `< 48/100`. -/
theorem syrCent_gram_trace_lt_331 :
    (gramMat (syrCenteredR 331 3 30 ^ 6)).trace < (48 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 331) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 331 9 17 36 30 166 48 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_331

/-- Strict `k = 6` Frobenius contraction bound for `p = 337` (`L = 21`): `< 49/100`. -/
theorem syrCent_gram_trace_lt_337 :
    (gramMat (syrCenteredR 337 3 21 ^ 6)).trace < (49 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 337) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 337 9 17 36 21 169 49 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_337

/-- Strict `k = 6` Frobenius contraction bound for `p = 347` (`L = 346`): `< 52/100`. -/
theorem syrCent_gram_trace_lt_347 :
    (gramMat (syrCenteredR 347 3 346 ^ 6)).trace < (52 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 347) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 347 9 17 36 346 174 52 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_347

/-- Strict `k = 6` Frobenius contraction bound for `p = 349` (`L = 348`): `< 51/100`. -/
theorem syrCent_gram_trace_lt_349 :
    (gramMat (syrCenteredR 349 3 348 ^ 6)).trace < (51 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 349) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 349 9 17 36 348 175 51 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_349

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 331` at stride `k = 6` (`r = 48/100`). -/
theorem syr_prime_contraction_331 :
    ∀ (μ : ZMod 331 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 331 (syrAdjIter 331 (6 * t) μ) ≤ ((48 : ℝ) / 100) ^ t * chiSqDist 331 μ ∧
        tvDist 331 (syrAdjIter 331 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((48 : ℝ) / 100) ^ t * chiSqDist 331 μ) ∧
        klUnifDist 331 (syrAdjIter 331 (6 * t) μ) ≤ ((48 : ℝ) / 100) ^ t * chiSqDist 331 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 331 (syrAdjIter 331 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 331 (syrAdjIter 331 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 331 (syrAdjIter 331 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 331) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 331 30 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_331_eq (by decide)
    ((48 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_331

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 337` at stride `k = 6` (`r = 49/100`). -/
theorem syr_prime_contraction_337 :
    ∀ (μ : ZMod 337 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 337 (syrAdjIter 337 (6 * t) μ) ≤ ((49 : ℝ) / 100) ^ t * chiSqDist 337 μ ∧
        tvDist 337 (syrAdjIter 337 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((49 : ℝ) / 100) ^ t * chiSqDist 337 μ) ∧
        klUnifDist 337 (syrAdjIter 337 (6 * t) μ) ≤ ((49 : ℝ) / 100) ^ t * chiSqDist 337 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 337 (syrAdjIter 337 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 337 (syrAdjIter 337 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 337 (syrAdjIter 337 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 337) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 337 21 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_337_eq (by decide)
    ((49 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_337

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 347` at stride `k = 6` (`r = 52/100`). -/
theorem syr_prime_contraction_347 :
    ∀ (μ : ZMod 347 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 347 (syrAdjIter 347 (6 * t) μ) ≤ ((52 : ℝ) / 100) ^ t * chiSqDist 347 μ ∧
        tvDist 347 (syrAdjIter 347 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((52 : ℝ) / 100) ^ t * chiSqDist 347 μ) ∧
        klUnifDist 347 (syrAdjIter 347 (6 * t) μ) ≤ ((52 : ℝ) / 100) ^ t * chiSqDist 347 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 347 (syrAdjIter 347 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 347 (syrAdjIter 347 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 347 (syrAdjIter 347 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 347) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 347 346 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_347_eq (by decide)
    ((52 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_347

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 349` at stride `k = 6` (`r = 51/100`). -/
theorem syr_prime_contraction_349 :
    ∀ (μ : ZMod 349 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 349 (syrAdjIter 349 (6 * t) μ) ≤ ((51 : ℝ) / 100) ^ t * chiSqDist 349 μ ∧
        tvDist 349 (syrAdjIter 349 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((51 : ℝ) / 100) ^ t * chiSqDist 349 μ) ∧
        klUnifDist 349 (syrAdjIter 349 (6 * t) μ) ≤ ((51 : ℝ) / 100) ^ t * chiSqDist 349 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 349 (syrAdjIter 349 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 349 (syrAdjIter 349 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 349 (syrAdjIter 349 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 349) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 349 348 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_349_eq (by decide)
    ((51 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_349

end KMinSixPrimeTierShardFour
end
