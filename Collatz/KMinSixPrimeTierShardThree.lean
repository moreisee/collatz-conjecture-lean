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
# `k_min = 6` Prime Tier Shard 3 (`p ∈ {307, 311, 313, 317}`)

Certifies exact multiplicative orders `syrOrder p = L`, strict `k = 6` Frobenius trace bounds
`(gramMat (syrCenteredR p 3 L ^ 6)).trace < r_p < 1`, and exponential `χ²`, TV, and KL
contraction to uniform on `ZMod p` for `p ∈ {307, 311, 313, 317}` using the zero-multiplication
SWAR bit-packed engine `ZeroDataSwarBitPackedPrimeEngine` (`s = 17`, `w = 36`, zero stored matrices).
-/

@[expose] public section

namespace KMinSixPrimeTierShardThree

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open ZeroDataKMinFiveAndSixPrimeEngine
open ZeroDataSwarBitPackedPrimeEngine

private theorem syrOrder_307_chk : checkSyrOrder 307 102 = true := by decide +kernel
private theorem syrOrder_311_chk : checkSyrOrder 311 155 = true := by decide +kernel
private theorem syrOrder_313_chk : checkSyrOrder 313 156 = true := by decide +kernel
private theorem syrOrder_317_chk : checkSyrOrder 317 316 = true := by decide +kernel

private theorem chk_k6_307 : certKSwar 6 307 9 17 36 154 46 100 = true := by decide +kernel
private theorem chk_k6_311 : certKSwar 6 311 9 17 36 156 44 100 = true := by decide +kernel
private theorem chk_k6_313 : certKSwar 6 313 9 17 36 157 45 100 = true := by decide +kernel
private theorem chk_k6_317 : certKSwar 6 317 9 17 36 159 46 100 = true := by decide +kernel

/-- Exact multiplicative order of `2` modulo `307`: `syrOrder 307 = 102`. -/
theorem syrOrder_307_eq : syrOrder 307 = 102 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_307_chk

/-- Exact multiplicative order of `2` modulo `311`: `syrOrder 311 = 155`. -/
theorem syrOrder_311_eq : syrOrder 311 = 155 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_311_chk

/-- Exact multiplicative order of `2` modulo `313`: `syrOrder 313 = 156`. -/
theorem syrOrder_313_eq : syrOrder 313 = 156 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_313_chk

/-- Exact multiplicative order of `2` modulo `317`: `syrOrder 317 = 316`. -/
theorem syrOrder_317_eq : syrOrder 317 = 316 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_317_chk

/-- Strict `k = 6` Frobenius contraction bound for `p = 307` (`L = 102`): `< 46/100`. -/
theorem syrCent_gram_trace_lt_307 :
    (gramMat (syrCenteredR 307 3 102 ^ 6)).trace < (46 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 307) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 307 9 17 36 102 154 46 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_307

/-- Strict `k = 6` Frobenius contraction bound for `p = 311` (`L = 155`): `< 44/100`. -/
theorem syrCent_gram_trace_lt_311 :
    (gramMat (syrCenteredR 311 3 155 ^ 6)).trace < (44 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 311) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 311 9 17 36 155 156 44 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_311

/-- Strict `k = 6` Frobenius contraction bound for `p = 313` (`L = 156`): `< 45/100`. -/
theorem syrCent_gram_trace_lt_313 :
    (gramMat (syrCenteredR 313 3 156 ^ 6)).trace < (45 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 313) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 313 9 17 36 156 157 45 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_313

/-- Strict `k = 6` Frobenius contraction bound for `p = 317` (`L = 316`): `< 46/100`. -/
theorem syrCent_gram_trace_lt_317 :
    (gramMat (syrCenteredR 317 3 316 ^ 6)).trace < (46 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 317) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 317 9 17 36 316 159 46 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_317

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 307` at stride `k = 6` (`r = 46/100`). -/
theorem syr_prime_contraction_307 :
    ∀ (μ : ZMod 307 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 307 (syrAdjIter 307 (6 * t) μ) ≤ ((46 : ℝ) / 100) ^ t * chiSqDist 307 μ ∧
        tvDist 307 (syrAdjIter 307 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((46 : ℝ) / 100) ^ t * chiSqDist 307 μ) ∧
        klUnifDist 307 (syrAdjIter 307 (6 * t) μ) ≤ ((46 : ℝ) / 100) ^ t * chiSqDist 307 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 307 (syrAdjIter 307 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 307 (syrAdjIter 307 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 307 (syrAdjIter 307 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 307) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 307 102 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_307_eq (by decide)
    ((46 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_307

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 311` at stride `k = 6` (`r = 44/100`). -/
theorem syr_prime_contraction_311 :
    ∀ (μ : ZMod 311 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 311 (syrAdjIter 311 (6 * t) μ) ≤ ((44 : ℝ) / 100) ^ t * chiSqDist 311 μ ∧
        tvDist 311 (syrAdjIter 311 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((44 : ℝ) / 100) ^ t * chiSqDist 311 μ) ∧
        klUnifDist 311 (syrAdjIter 311 (6 * t) μ) ≤ ((44 : ℝ) / 100) ^ t * chiSqDist 311 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 311 (syrAdjIter 311 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 311 (syrAdjIter 311 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 311 (syrAdjIter 311 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 311) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 311 155 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_311_eq (by decide)
    ((44 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_311

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 313` at stride `k = 6` (`r = 45/100`). -/
theorem syr_prime_contraction_313 :
    ∀ (μ : ZMod 313 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 313 (syrAdjIter 313 (6 * t) μ) ≤ ((45 : ℝ) / 100) ^ t * chiSqDist 313 μ ∧
        tvDist 313 (syrAdjIter 313 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((45 : ℝ) / 100) ^ t * chiSqDist 313 μ) ∧
        klUnifDist 313 (syrAdjIter 313 (6 * t) μ) ≤ ((45 : ℝ) / 100) ^ t * chiSqDist 313 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 313 (syrAdjIter 313 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 313 (syrAdjIter 313 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 313 (syrAdjIter 313 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 313) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 313 156 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_313_eq (by decide)
    ((45 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_313

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 317` at stride `k = 6` (`r = 46/100`). -/
theorem syr_prime_contraction_317 :
    ∀ (μ : ZMod 317 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 317 (syrAdjIter 317 (6 * t) μ) ≤ ((46 : ℝ) / 100) ^ t * chiSqDist 317 μ ∧
        tvDist 317 (syrAdjIter 317 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((46 : ℝ) / 100) ^ t * chiSqDist 317 μ) ∧
        klUnifDist 317 (syrAdjIter 317 (6 * t) μ) ≤ ((46 : ℝ) / 100) ^ t * chiSqDist 317 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 317 (syrAdjIter 317 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 317 (syrAdjIter 317 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 317 (syrAdjIter 317 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 317) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 317 316 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_317_eq (by decide)
    ((46 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_317

end KMinSixPrimeTierShardThree
end
