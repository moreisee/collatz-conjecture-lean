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
# Zero-Data Prime Spectral Contraction Shard (`p ∈ {223, 227, 229, 233}`)

Certifies exact multiplicative orders `syrOrder p = L`, strict Frobenius trace bounds
`(gramMat (syrCenteredR p 3 L ^ k)).trace < r_p < 1`, and exponential `χ²`, TV, and KL
contraction to uniform on `ZMod p` for `p ∈ {223, 227, 229, 233}` using `ZeroDataKMinFiveAndSixPrimeEngine`
(zero stored matrices, `S = 2^19`, `B = 16^10`).
-/

@[expose] public section

namespace KMinFivePrimeTierShardFour

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open ZeroDataKMinFiveAndSixPrimeEngine

private theorem syrOrder_223_chk : checkSyrOrder 223 37 = true := by decide +kernel
private theorem syrOrder_227_chk : checkSyrOrder 227 226 = true := by decide +kernel
private theorem syrOrder_229_chk : checkSyrOrder 229 76 = true := by decide +kernel
private theorem syrOrder_233_chk : checkSyrOrder 233 29 = true := by decide +kernel

private theorem chk_k5_223 : certK5Fast 223 8 37 112 524288 (16 ^ 10) ((16 ^ 10) ^ 222) 86 100 = true := by decide +kernel
private theorem chk_k5_227 : certK5Fast 227 8 226 114 524288 (16 ^ 10) ((16 ^ 10) ^ 226) 89 100 = true := by decide +kernel
private theorem chk_k5_229 : certK5Fast 229 8 76 115 524288 (16 ^ 10) ((16 ^ 10) ^ 228) 89 100 = true := by decide +kernel
private theorem chk_k5_233 : certK5Fast 233 8 29 117 524288 (16 ^ 10) ((16 ^ 10) ^ 232) 92 100 = true := by decide +kernel

/-- Exact multiplicative order of `2` modulo `223`: `syrOrder 223 = 37`. -/
theorem syrOrder_223_eq : syrOrder 223 = 37 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_223_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 223` (`L = 37`): `< 86/100`. -/
theorem syrCent_gram_trace_lt_223 :
    (gramMat (syrCenteredR 223 3 37 ^ 5)).trace < (86 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 223) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 223 8 37 112 524288 (16 ^ 10) 86 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_223

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 223` at stride `k = 5` (`r = 86/100`). -/
theorem syr_prime_contraction_223 :
    ∀ (μ : ZMod 223 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 223 (syrAdjIter 223 (5 * t) μ) ≤ ((86 : ℝ) / 100) ^ t * chiSqDist 223 μ ∧
        tvDist 223 (syrAdjIter 223 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((86 : ℝ) / 100) ^ t * chiSqDist 223 μ) ∧
        klUnifDist 223 (syrAdjIter 223 (5 * t) μ) ≤ ((86 : ℝ) / 100) ^ t * chiSqDist 223 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 223 (syrAdjIter 223 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 223 (syrAdjIter 223 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 223 (syrAdjIter 223 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 223) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 223 37 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_223_eq (by decide)
    ((86 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_223

/-- Exact multiplicative order of `2` modulo `227`: `syrOrder 227 = 226`. -/
theorem syrOrder_227_eq : syrOrder 227 = 226 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_227_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 227` (`L = 226`): `< 89/100`. -/
theorem syrCent_gram_trace_lt_227 :
    (gramMat (syrCenteredR 227 3 226 ^ 5)).trace < (89 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 227) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 227 8 226 114 524288 (16 ^ 10) 89 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_227

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 227` at stride `k = 5` (`r = 89/100`). -/
theorem syr_prime_contraction_227 :
    ∀ (μ : ZMod 227 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 227 (syrAdjIter 227 (5 * t) μ) ≤ ((89 : ℝ) / 100) ^ t * chiSqDist 227 μ ∧
        tvDist 227 (syrAdjIter 227 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((89 : ℝ) / 100) ^ t * chiSqDist 227 μ) ∧
        klUnifDist 227 (syrAdjIter 227 (5 * t) μ) ≤ ((89 : ℝ) / 100) ^ t * chiSqDist 227 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 227 (syrAdjIter 227 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 227 (syrAdjIter 227 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 227 (syrAdjIter 227 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 227) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 227 226 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_227_eq (by decide)
    ((89 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_227

/-- Exact multiplicative order of `2` modulo `229`: `syrOrder 229 = 76`. -/
theorem syrOrder_229_eq : syrOrder 229 = 76 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_229_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 229` (`L = 76`): `< 89/100`. -/
theorem syrCent_gram_trace_lt_229 :
    (gramMat (syrCenteredR 229 3 76 ^ 5)).trace < (89 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 229) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 229 8 76 115 524288 (16 ^ 10) 89 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_229

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 229` at stride `k = 5` (`r = 89/100`). -/
theorem syr_prime_contraction_229 :
    ∀ (μ : ZMod 229 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 229 (syrAdjIter 229 (5 * t) μ) ≤ ((89 : ℝ) / 100) ^ t * chiSqDist 229 μ ∧
        tvDist 229 (syrAdjIter 229 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((89 : ℝ) / 100) ^ t * chiSqDist 229 μ) ∧
        klUnifDist 229 (syrAdjIter 229 (5 * t) μ) ≤ ((89 : ℝ) / 100) ^ t * chiSqDist 229 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 229 (syrAdjIter 229 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 229 (syrAdjIter 229 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 229 (syrAdjIter 229 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 229) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 229 76 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_229_eq (by decide)
    ((89 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_229

/-- Exact multiplicative order of `2` modulo `233`: `syrOrder 233 = 29`. -/
theorem syrOrder_233_eq : syrOrder 233 = 29 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_233_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 233` (`L = 29`): `< 92/100`. -/
theorem syrCent_gram_trace_lt_233 :
    (gramMat (syrCenteredR 233 3 29 ^ 5)).trace < (92 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 233) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 233 8 29 117 524288 (16 ^ 10) 92 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_233

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 233` at stride `k = 5` (`r = 92/100`). -/
theorem syr_prime_contraction_233 :
    ∀ (μ : ZMod 233 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 233 (syrAdjIter 233 (5 * t) μ) ≤ ((92 : ℝ) / 100) ^ t * chiSqDist 233 μ ∧
        tvDist 233 (syrAdjIter 233 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((92 : ℝ) / 100) ^ t * chiSqDist 233 μ) ∧
        klUnifDist 233 (syrAdjIter 233 (5 * t) μ) ≤ ((92 : ℝ) / 100) ^ t * chiSqDist 233 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 233 (syrAdjIter 233 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 233 (syrAdjIter 233 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 233 (syrAdjIter 233 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 233) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 233 29 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_233_eq (by decide)
    ((92 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_233

end KMinFivePrimeTierShardFour
end
