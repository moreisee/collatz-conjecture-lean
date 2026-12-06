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
# `k_min = 6` Prime Tier Shard 1 (`p ∈ {263, 269, 271, 277}`)

Certifies exact multiplicative orders `syrOrder p = L`, strict `k = 6` Frobenius trace bounds
`(gramMat (syrCenteredR p 3 L ^ 6)).trace < r_p < 1`, and exponential `χ²`, TV, and KL
contraction to uniform on `ZMod p` for `p ∈ {263, 269, 271, 277}` using the zero-multiplication
SWAR bit-packed engine `ZeroDataSwarBitPackedPrimeEngine` (`s = 16`, `w = 34`, zero stored matrices).
-/

@[expose] public section

namespace KMinSixPrimeTierShardOne

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open ZeroDataKMinFiveAndSixPrimeEngine
open ZeroDataSwarBitPackedPrimeEngine

private theorem syrOrder_263_chk : checkSyrOrder 263 131 = true := by decide +kernel
private theorem syrOrder_269_chk : checkSyrOrder 269 268 = true := by decide +kernel
private theorem syrOrder_271_chk : checkSyrOrder 271 135 = true := by decide +kernel
private theorem syrOrder_277_chk : checkSyrOrder 277 92 = true := by decide +kernel

private theorem chk_k6_263 : certKSwar 6 263 9 16 34 132 41 100 = true := by decide +kernel
private theorem chk_k6_269 : certKSwar 6 269 9 16 34 135 42 100 = true := by decide +kernel
private theorem chk_k6_271 : certKSwar 6 271 9 16 34 136 42 100 = true := by decide +kernel
private theorem chk_k6_277 : certKSwar 6 277 9 16 34 139 44 100 = true := by decide +kernel

/-- Exact multiplicative order of `2` modulo `263`: `syrOrder 263 = 131`. -/
theorem syrOrder_263_eq : syrOrder 263 = 131 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_263_chk

/-- Exact multiplicative order of `2` modulo `269`: `syrOrder 269 = 268`. -/
theorem syrOrder_269_eq : syrOrder 269 = 268 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_269_chk

/-- Exact multiplicative order of `2` modulo `271`: `syrOrder 271 = 135`. -/
theorem syrOrder_271_eq : syrOrder 271 = 135 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_271_chk

/-- Exact multiplicative order of `2` modulo `277`: `syrOrder 277 = 92`. -/
theorem syrOrder_277_eq : syrOrder 277 = 92 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_277_chk

/-- Strict `k = 6` Frobenius contraction bound for `p = 263` (`L = 131`): `< 41/100`. -/
theorem syrCent_gram_trace_lt_263 :
    (gramMat (syrCenteredR 263 3 131 ^ 6)).trace < (41 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 263) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 263 9 16 34 131 132 41 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_263

/-- Strict `k = 6` Frobenius contraction bound for `p = 269` (`L = 268`): `< 42/100`. -/
theorem syrCent_gram_trace_lt_269 :
    (gramMat (syrCenteredR 269 3 268 ^ 6)).trace < (42 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 269) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 269 9 16 34 268 135 42 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_269

/-- Strict `k = 6` Frobenius contraction bound for `p = 271` (`L = 135`): `< 42/100`. -/
theorem syrCent_gram_trace_lt_271 :
    (gramMat (syrCenteredR 271 3 135 ^ 6)).trace < (42 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 271) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 271 9 16 34 135 136 42 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_271

/-- Strict `k = 6` Frobenius contraction bound for `p = 277` (`L = 92`): `< 44/100`. -/
theorem syrCent_gram_trace_lt_277 :
    (gramMat (syrCenteredR 277 3 92 ^ 6)).trace < (44 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 277) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow_lt_of_swar_cert 6 277 9 16 34 92 139 44 100 hp
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) chk_k6_277

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 263` at stride `k = 6` (`r = 41/100`). -/
theorem syr_prime_contraction_263 :
    ∀ (μ : ZMod 263 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 263 (syrAdjIter 263 (6 * t) μ) ≤ ((41 : ℝ) / 100) ^ t * chiSqDist 263 μ ∧
        tvDist 263 (syrAdjIter 263 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((41 : ℝ) / 100) ^ t * chiSqDist 263 μ) ∧
        klUnifDist 263 (syrAdjIter 263 (6 * t) μ) ≤ ((41 : ℝ) / 100) ^ t * chiSqDist 263 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 263 (syrAdjIter 263 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 263 (syrAdjIter 263 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 263 (syrAdjIter 263 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 263) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 263 131 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_263_eq (by decide)
    ((41 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_263

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 269` at stride `k = 6` (`r = 42/100`). -/
theorem syr_prime_contraction_269 :
    ∀ (μ : ZMod 269 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 269 (syrAdjIter 269 (6 * t) μ) ≤ ((42 : ℝ) / 100) ^ t * chiSqDist 269 μ ∧
        tvDist 269 (syrAdjIter 269 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((42 : ℝ) / 100) ^ t * chiSqDist 269 μ) ∧
        klUnifDist 269 (syrAdjIter 269 (6 * t) μ) ≤ ((42 : ℝ) / 100) ^ t * chiSqDist 269 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 269 (syrAdjIter 269 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 269 (syrAdjIter 269 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 269 (syrAdjIter 269 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 269) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 269 268 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_269_eq (by decide)
    ((42 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_269

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 271` at stride `k = 6` (`r = 42/100`). -/
theorem syr_prime_contraction_271 :
    ∀ (μ : ZMod 271 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 271 (syrAdjIter 271 (6 * t) μ) ≤ ((42 : ℝ) / 100) ^ t * chiSqDist 271 μ ∧
        tvDist 271 (syrAdjIter 271 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((42 : ℝ) / 100) ^ t * chiSqDist 271 μ) ∧
        klUnifDist 271 (syrAdjIter 271 (6 * t) μ) ≤ ((42 : ℝ) / 100) ^ t * chiSqDist 271 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 271 (syrAdjIter 271 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 271 (syrAdjIter 271 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 271 (syrAdjIter 271 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 271) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 271 135 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_271_eq (by decide)
    ((42 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_271

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 277` at stride `k = 6` (`r = 44/100`). -/
theorem syr_prime_contraction_277 :
    ∀ (μ : ZMod 277 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 277 (syrAdjIter 277 (6 * t) μ) ≤ ((44 : ℝ) / 100) ^ t * chiSqDist 277 μ ∧
        tvDist 277 (syrAdjIter 277 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((44 : ℝ) / 100) ^ t * chiSqDist 277 μ) ∧
        klUnifDist 277 (syrAdjIter 277 (6 * t) μ) ≤ ((44 : ℝ) / 100) ^ t * chiSqDist 277 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 277 (syrAdjIter 277 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 277 (syrAdjIter 277 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 277 (syrAdjIter 277 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 277) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 277 92 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_277_eq (by decide)
    ((44 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_277

end KMinSixPrimeTierShardOne
end
