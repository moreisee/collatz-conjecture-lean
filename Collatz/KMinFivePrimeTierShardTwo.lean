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
# Zero-Data Prime Spectral Contraction Shard (`p ∈ {163, 167, 173, 179, 181}`)

Certifies exact multiplicative orders `syrOrder p = L`, strict Frobenius trace bounds
`(gramMat (syrCenteredR p 3 L ^ k)).trace < r_p < 1`, and exponential `χ²`, TV, and KL
contraction to uniform on `ZMod p` for `p ∈ {163, 167, 173, 179, 181}` using `ZeroDataKMinFiveAndSixPrimeEngine`
(zero stored matrices, `S = 2^19`, `B = 16^10`).
-/

@[expose] public section

namespace KMinFivePrimeTierShardTwo

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open ZeroDataKMinFiveAndSixPrimeEngine

private theorem syrOrder_163_chk : checkSyrOrder 163 162 = true := by decide +kernel
private theorem syrOrder_167_chk : checkSyrOrder 167 83 = true := by decide +kernel
private theorem syrOrder_173_chk : checkSyrOrder 173 172 = true := by decide +kernel
private theorem syrOrder_179_chk : checkSyrOrder 179 178 = true := by decide +kernel
private theorem syrOrder_181_chk : checkSyrOrder 181 180 = true := by decide +kernel

private theorem chk_k5_163 : certK5Fast 163 8 162 82 524288 (16 ^ 10) ((16 ^ 10) ^ 162) 62 100 = true := by decide +kernel
private theorem chk_k5_167 : certK5Fast 167 8 83 84 524288 (16 ^ 10) ((16 ^ 10) ^ 166) 65 100 = true := by decide +kernel
private theorem chk_k5_173 : certK5Fast 173 8 172 87 524288 (16 ^ 10) ((16 ^ 10) ^ 172) 68 100 = true := by decide +kernel
private theorem chk_k5_179 : certK5Fast 179 8 178 90 524288 (16 ^ 10) ((16 ^ 10) ^ 178) 69 100 = true := by decide +kernel
private theorem chk_k5_181 : certK5Fast 181 8 180 91 524288 (16 ^ 10) ((16 ^ 10) ^ 180) 70 100 = true := by decide +kernel

/-- Exact multiplicative order of `2` modulo `163`: `syrOrder 163 = 162`. -/
theorem syrOrder_163_eq : syrOrder 163 = 162 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_163_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 163` (`L = 162`): `< 62/100`. -/
theorem syrCent_gram_trace_lt_163 :
    (gramMat (syrCenteredR 163 3 162 ^ 5)).trace < (62 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 163) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 163 8 162 82 524288 (16 ^ 10) 62 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_163

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 163` at stride `k = 5` (`r = 62/100`). -/
theorem syr_prime_contraction_163 :
    ∀ (μ : ZMod 163 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 163 (syrAdjIter 163 (5 * t) μ) ≤ ((62 : ℝ) / 100) ^ t * chiSqDist 163 μ ∧
        tvDist 163 (syrAdjIter 163 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((62 : ℝ) / 100) ^ t * chiSqDist 163 μ) ∧
        klUnifDist 163 (syrAdjIter 163 (5 * t) μ) ≤ ((62 : ℝ) / 100) ^ t * chiSqDist 163 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 163 (syrAdjIter 163 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 163 (syrAdjIter 163 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 163 (syrAdjIter 163 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 163) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 163 162 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_163_eq (by decide)
    ((62 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_163

/-- Exact multiplicative order of `2` modulo `167`: `syrOrder 167 = 83`. -/
theorem syrOrder_167_eq : syrOrder 167 = 83 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_167_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 167` (`L = 83`): `< 65/100`. -/
theorem syrCent_gram_trace_lt_167 :
    (gramMat (syrCenteredR 167 3 83 ^ 5)).trace < (65 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 167) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 167 8 83 84 524288 (16 ^ 10) 65 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_167

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 167` at stride `k = 5` (`r = 65/100`). -/
theorem syr_prime_contraction_167 :
    ∀ (μ : ZMod 167 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 167 (syrAdjIter 167 (5 * t) μ) ≤ ((65 : ℝ) / 100) ^ t * chiSqDist 167 μ ∧
        tvDist 167 (syrAdjIter 167 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((65 : ℝ) / 100) ^ t * chiSqDist 167 μ) ∧
        klUnifDist 167 (syrAdjIter 167 (5 * t) μ) ≤ ((65 : ℝ) / 100) ^ t * chiSqDist 167 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 167 (syrAdjIter 167 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 167 (syrAdjIter 167 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 167 (syrAdjIter 167 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 167) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 167 83 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_167_eq (by decide)
    ((65 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_167

/-- Exact multiplicative order of `2` modulo `173`: `syrOrder 173 = 172`. -/
theorem syrOrder_173_eq : syrOrder 173 = 172 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_173_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 173` (`L = 172`): `< 68/100`. -/
theorem syrCent_gram_trace_lt_173 :
    (gramMat (syrCenteredR 173 3 172 ^ 5)).trace < (68 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 173) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 173 8 172 87 524288 (16 ^ 10) 68 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_173

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 173` at stride `k = 5` (`r = 68/100`). -/
theorem syr_prime_contraction_173 :
    ∀ (μ : ZMod 173 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 173 (syrAdjIter 173 (5 * t) μ) ≤ ((68 : ℝ) / 100) ^ t * chiSqDist 173 μ ∧
        tvDist 173 (syrAdjIter 173 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((68 : ℝ) / 100) ^ t * chiSqDist 173 μ) ∧
        klUnifDist 173 (syrAdjIter 173 (5 * t) μ) ≤ ((68 : ℝ) / 100) ^ t * chiSqDist 173 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 173 (syrAdjIter 173 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 173 (syrAdjIter 173 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 173 (syrAdjIter 173 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 173) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 173 172 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_173_eq (by decide)
    ((68 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_173

/-- Exact multiplicative order of `2` modulo `179`: `syrOrder 179 = 178`. -/
theorem syrOrder_179_eq : syrOrder 179 = 178 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_179_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 179` (`L = 178`): `< 69/100`. -/
theorem syrCent_gram_trace_lt_179 :
    (gramMat (syrCenteredR 179 3 178 ^ 5)).trace < (69 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 179) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 179 8 178 90 524288 (16 ^ 10) 69 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_179

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 179` at stride `k = 5` (`r = 69/100`). -/
theorem syr_prime_contraction_179 :
    ∀ (μ : ZMod 179 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 179 (syrAdjIter 179 (5 * t) μ) ≤ ((69 : ℝ) / 100) ^ t * chiSqDist 179 μ ∧
        tvDist 179 (syrAdjIter 179 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((69 : ℝ) / 100) ^ t * chiSqDist 179 μ) ∧
        klUnifDist 179 (syrAdjIter 179 (5 * t) μ) ≤ ((69 : ℝ) / 100) ^ t * chiSqDist 179 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 179 (syrAdjIter 179 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 179 (syrAdjIter 179 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 179 (syrAdjIter 179 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 179) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 179 178 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_179_eq (by decide)
    ((69 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_179

/-- Exact multiplicative order of `2` modulo `181`: `syrOrder 181 = 180`. -/
theorem syrOrder_181_eq : syrOrder 181 = 180 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_181_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 181` (`L = 180`): `< 70/100`. -/
theorem syrCent_gram_trace_lt_181 :
    (gramMat (syrCenteredR 181 3 180 ^ 5)).trace < (70 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 181) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 181 8 180 91 524288 (16 ^ 10) 70 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_181

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 181` at stride `k = 5` (`r = 70/100`). -/
theorem syr_prime_contraction_181 :
    ∀ (μ : ZMod 181 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 181 (syrAdjIter 181 (5 * t) μ) ≤ ((70 : ℝ) / 100) ^ t * chiSqDist 181 μ ∧
        tvDist 181 (syrAdjIter 181 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((70 : ℝ) / 100) ^ t * chiSqDist 181 μ) ∧
        klUnifDist 181 (syrAdjIter 181 (5 * t) μ) ≤ ((70 : ℝ) / 100) ^ t * chiSqDist 181 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 181 (syrAdjIter 181 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 181 (syrAdjIter 181 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 181 (syrAdjIter 181 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 181) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 181 180 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_181_eq (by decide)
    ((70 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_181

end KMinFivePrimeTierShardTwo
end
