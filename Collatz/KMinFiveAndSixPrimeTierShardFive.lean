module

public import Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Collatz.TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
public import Collatz.ZeroDataKMinFiveAndSixPrimeEngine

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Tactic.NormNum

/-!
# Final `k_min = 5` Zero-Data Prime Spectral Contraction Shard (`p ∈ {239, 241, 251}`)

Certifies exact multiplicative orders `syrOrder p = L`, strict Frobenius trace bounds
`(gramMat (syrCenteredR p 3 L ^ k)).trace < r_p < 1`, and exponential `χ²`, TV, and KL
contraction to uniform on `ZMod p` for `p ∈ {239, 241, 251}` using `ZeroDataKMinFiveAndSixPrimeEngine`
(zero stored matrices, `S = 2^19`, `B = 16^10`).
-/

@[expose] public section

namespace KMinFiveAndSixPrimeTierShardFive

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open ZeroDataKMinFiveAndSixPrimeEngine

private theorem syrOrder_239_chk : checkSyrOrder 239 119 = true := by decide +kernel
private theorem syrOrder_241_chk : checkSyrOrder 241 24 = true := by decide +kernel
private theorem syrOrder_251_chk : checkSyrOrder 251 50 = true := by decide +kernel

private theorem chk_k5_239 : certK5Fast 239 8 119 120 524288 (16 ^ 10) ((16 ^ 10) ^ 238) 95 100 = true := by decide +kernel
private theorem chk_k5_241 : certK5Fast 241 8 24 121 524288 (16 ^ 10) ((16 ^ 10) ^ 240) 94 100 = true := by decide +kernel
private theorem chk_k5_251 : certK5Fast 251 8 50 126 524288 (16 ^ 10) ((16 ^ 10) ^ 250) 99 100 = true := by decide +kernel

/-- Exact multiplicative order of `2` modulo `239`: `syrOrder 239 = 119`. -/
theorem syrOrder_239_eq : syrOrder 239 = 119 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_239_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 239` (`L = 119`): `< 95/100`. -/
theorem syrCent_gram_trace_lt_239 :
    (gramMat (syrCenteredR 239 3 119 ^ 5)).trace < (95 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 239) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 239 8 119 120 524288 (16 ^ 10) 95 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_239

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 239` at stride `k = 5` (`r = 95/100`). -/
theorem syr_prime_contraction_239 :
    ∀ (μ : ZMod 239 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 239 (syrAdjIter 239 (5 * t) μ) ≤ ((95 : ℝ) / 100) ^ t * chiSqDist 239 μ ∧
        tvDist 239 (syrAdjIter 239 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((95 : ℝ) / 100) ^ t * chiSqDist 239 μ) ∧
        klUnifDist 239 (syrAdjIter 239 (5 * t) μ) ≤ ((95 : ℝ) / 100) ^ t * chiSqDist 239 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 239 (syrAdjIter 239 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 239 (syrAdjIter 239 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 239 (syrAdjIter 239 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 239) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 239 119 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_239_eq (by decide)
    ((95 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_239

/-- Exact multiplicative order of `2` modulo `241`: `syrOrder 241 = 24`. -/
theorem syrOrder_241_eq : syrOrder 241 = 24 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_241_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 241` (`L = 24`): `< 94/100`. -/
theorem syrCent_gram_trace_lt_241 :
    (gramMat (syrCenteredR 241 3 24 ^ 5)).trace < (94 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 241) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 241 8 24 121 524288 (16 ^ 10) 94 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_241

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 241` at stride `k = 5` (`r = 94/100`). -/
theorem syr_prime_contraction_241 :
    ∀ (μ : ZMod 241 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 241 (syrAdjIter 241 (5 * t) μ) ≤ ((94 : ℝ) / 100) ^ t * chiSqDist 241 μ ∧
        tvDist 241 (syrAdjIter 241 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((94 : ℝ) / 100) ^ t * chiSqDist 241 μ) ∧
        klUnifDist 241 (syrAdjIter 241 (5 * t) μ) ≤ ((94 : ℝ) / 100) ^ t * chiSqDist 241 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 241 (syrAdjIter 241 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 241 (syrAdjIter 241 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 241 (syrAdjIter 241 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 241) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 241 24 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_241_eq (by decide)
    ((94 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_241

/-- Exact multiplicative order of `2` modulo `251`: `syrOrder 251 = 50`. -/
theorem syrOrder_251_eq : syrOrder 251 = 50 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_251_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 251` (`L = 50`): `< 99/100`. -/
theorem syrCent_gram_trace_lt_251 :
    (gramMat (syrCenteredR 251 3 50 ^ 5)).trace < (99 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 251) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 251 8 50 126 524288 (16 ^ 10) 99 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_251

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 251` at stride `k = 5` (`r = 99/100`). -/
theorem syr_prime_contraction_251 :
    ∀ (μ : ZMod 251 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 251 (syrAdjIter 251 (5 * t) μ) ≤ ((99 : ℝ) / 100) ^ t * chiSqDist 251 μ ∧
        tvDist 251 (syrAdjIter 251 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((99 : ℝ) / 100) ^ t * chiSqDist 251 μ) ∧
        klUnifDist 251 (syrAdjIter 251 (5 * t) μ) ≤ ((99 : ℝ) / 100) ^ t * chiSqDist 251 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 251 (syrAdjIter 251 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 251 (syrAdjIter 251 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 251 (syrAdjIter 251 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 251) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 251 50 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_251_eq (by decide)
    ((99 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_251

end KMinFiveAndSixPrimeTierShardFive
end
