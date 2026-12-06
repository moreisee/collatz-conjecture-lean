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
# Zero-Data Prime Spectral Contraction Shard (`p ∈ {191, 193, 197, 199, 211}`)

Certifies exact multiplicative orders `syrOrder p = L`, strict Frobenius trace bounds
`(gramMat (syrCenteredR p 3 L ^ k)).trace < r_p < 1`, and exponential `χ²`, TV, and KL
contraction to uniform on `ZMod p` for `p ∈ {191, 193, 197, 199, 211}` using `ZeroDataKMinFiveAndSixPrimeEngine`
(zero stored matrices, `S = 2^19`, `B = 16^10`).
-/

@[expose] public section

namespace KMinFivePrimeTierShardThree

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open ZeroDataKMinFiveAndSixPrimeEngine

private theorem syrOrder_191_chk : checkSyrOrder 191 95 = true := by decide +kernel
private theorem syrOrder_193_chk : checkSyrOrder 193 96 = true := by decide +kernel
private theorem syrOrder_197_chk : checkSyrOrder 197 196 = true := by decide +kernel
private theorem syrOrder_199_chk : checkSyrOrder 199 99 = true := by decide +kernel
private theorem syrOrder_211_chk : checkSyrOrder 211 210 = true := by decide +kernel

private theorem chk_k5_191 : certK5Fast 191 8 95 96 524288 (16 ^ 10) ((16 ^ 10) ^ 190) 74 100 = true := by decide +kernel
private theorem chk_k5_193 : certK5Fast 193 8 96 97 524288 (16 ^ 10) ((16 ^ 10) ^ 192) 75 100 = true := by decide +kernel
private theorem chk_k5_197 : certK5Fast 197 8 196 99 524288 (16 ^ 10) ((16 ^ 10) ^ 196) 78 100 = true := by decide +kernel
private theorem chk_k5_199 : certK5Fast 199 8 99 100 524288 (16 ^ 10) ((16 ^ 10) ^ 198) 78 100 = true := by decide +kernel
private theorem chk_k5_211 : certK5Fast 211 8 210 106 524288 (16 ^ 10) ((16 ^ 10) ^ 210) 82 100 = true := by decide +kernel

/-- Exact multiplicative order of `2` modulo `191`: `syrOrder 191 = 95`. -/
theorem syrOrder_191_eq : syrOrder 191 = 95 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_191_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 191` (`L = 95`): `< 74/100`. -/
theorem syrCent_gram_trace_lt_191 :
    (gramMat (syrCenteredR 191 3 95 ^ 5)).trace < (74 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 191) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 191 8 95 96 524288 (16 ^ 10) 74 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_191

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 191` at stride `k = 5` (`r = 74/100`). -/
theorem syr_prime_contraction_191 :
    ∀ (μ : ZMod 191 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 191 (syrAdjIter 191 (5 * t) μ) ≤ ((74 : ℝ) / 100) ^ t * chiSqDist 191 μ ∧
        tvDist 191 (syrAdjIter 191 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((74 : ℝ) / 100) ^ t * chiSqDist 191 μ) ∧
        klUnifDist 191 (syrAdjIter 191 (5 * t) μ) ≤ ((74 : ℝ) / 100) ^ t * chiSqDist 191 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 191 (syrAdjIter 191 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 191 (syrAdjIter 191 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 191 (syrAdjIter 191 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 191) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 191 95 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_191_eq (by decide)
    ((74 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_191

/-- Exact multiplicative order of `2` modulo `193`: `syrOrder 193 = 96`. -/
theorem syrOrder_193_eq : syrOrder 193 = 96 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_193_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 193` (`L = 96`): `< 75/100`. -/
theorem syrCent_gram_trace_lt_193 :
    (gramMat (syrCenteredR 193 3 96 ^ 5)).trace < (75 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 193) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 193 8 96 97 524288 (16 ^ 10) 75 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_193

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 193` at stride `k = 5` (`r = 75/100`). -/
theorem syr_prime_contraction_193 :
    ∀ (μ : ZMod 193 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 193 (syrAdjIter 193 (5 * t) μ) ≤ ((75 : ℝ) / 100) ^ t * chiSqDist 193 μ ∧
        tvDist 193 (syrAdjIter 193 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((75 : ℝ) / 100) ^ t * chiSqDist 193 μ) ∧
        klUnifDist 193 (syrAdjIter 193 (5 * t) μ) ≤ ((75 : ℝ) / 100) ^ t * chiSqDist 193 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 193 (syrAdjIter 193 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 193 (syrAdjIter 193 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 193 (syrAdjIter 193 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 193) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 193 96 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_193_eq (by decide)
    ((75 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_193

/-- Exact multiplicative order of `2` modulo `197`: `syrOrder 197 = 196`. -/
theorem syrOrder_197_eq : syrOrder 197 = 196 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_197_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 197` (`L = 196`): `< 78/100`. -/
theorem syrCent_gram_trace_lt_197 :
    (gramMat (syrCenteredR 197 3 196 ^ 5)).trace < (78 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 197) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 197 8 196 99 524288 (16 ^ 10) 78 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_197

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 197` at stride `k = 5` (`r = 78/100`). -/
theorem syr_prime_contraction_197 :
    ∀ (μ : ZMod 197 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 197 (syrAdjIter 197 (5 * t) μ) ≤ ((78 : ℝ) / 100) ^ t * chiSqDist 197 μ ∧
        tvDist 197 (syrAdjIter 197 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((78 : ℝ) / 100) ^ t * chiSqDist 197 μ) ∧
        klUnifDist 197 (syrAdjIter 197 (5 * t) μ) ≤ ((78 : ℝ) / 100) ^ t * chiSqDist 197 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 197 (syrAdjIter 197 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 197 (syrAdjIter 197 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 197 (syrAdjIter 197 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 197) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 197 196 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_197_eq (by decide)
    ((78 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_197

/-- Exact multiplicative order of `2` modulo `199`: `syrOrder 199 = 99`. -/
theorem syrOrder_199_eq : syrOrder 199 = 99 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_199_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 199` (`L = 99`): `< 78/100`. -/
theorem syrCent_gram_trace_lt_199 :
    (gramMat (syrCenteredR 199 3 99 ^ 5)).trace < (78 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 199) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 199 8 99 100 524288 (16 ^ 10) 78 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_199

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 199` at stride `k = 5` (`r = 78/100`). -/
theorem syr_prime_contraction_199 :
    ∀ (μ : ZMod 199 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 199 (syrAdjIter 199 (5 * t) μ) ≤ ((78 : ℝ) / 100) ^ t * chiSqDist 199 μ ∧
        tvDist 199 (syrAdjIter 199 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((78 : ℝ) / 100) ^ t * chiSqDist 199 μ) ∧
        klUnifDist 199 (syrAdjIter 199 (5 * t) μ) ≤ ((78 : ℝ) / 100) ^ t * chiSqDist 199 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 199 (syrAdjIter 199 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 199 (syrAdjIter 199 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 199 (syrAdjIter 199 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 199) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 199 99 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_199_eq (by decide)
    ((78 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_199

/-- Exact multiplicative order of `2` modulo `211`: `syrOrder 211 = 210`. -/
theorem syrOrder_211_eq : syrOrder 211 = 210 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_211_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 211` (`L = 210`): `< 82/100`. -/
theorem syrCent_gram_trace_lt_211 :
    (gramMat (syrCenteredR 211 3 210 ^ 5)).trace < (82 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 211) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 211 8 210 106 524288 (16 ^ 10) 82 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_211

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 211` at stride `k = 5` (`r = 82/100`). -/
theorem syr_prime_contraction_211 :
    ∀ (μ : ZMod 211 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 211 (syrAdjIter 211 (5 * t) μ) ≤ ((82 : ℝ) / 100) ^ t * chiSqDist 211 μ ∧
        tvDist 211 (syrAdjIter 211 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((82 : ℝ) / 100) ^ t * chiSqDist 211 μ) ∧
        klUnifDist 211 (syrAdjIter 211 (5 * t) μ) ≤ ((82 : ℝ) / 100) ^ t * chiSqDist 211 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 211 (syrAdjIter 211 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 211 (syrAdjIter 211 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 211 (syrAdjIter 211 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 211) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 211 210 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_211_eq (by decide)
    ((82 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_211

end KMinFivePrimeTierShardThree
end
