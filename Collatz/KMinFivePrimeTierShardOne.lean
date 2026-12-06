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
# Zero-Data Prime Spectral Contraction Shard (`p ∈ {131, 137, 139, 149, 151, 157}`)

Certifies exact multiplicative orders `syrOrder p = L`, strict Frobenius trace bounds
`(gramMat (syrCenteredR p 3 L ^ k)).trace < r_p < 1`, and exponential `χ²`, TV, and KL
contraction to uniform on `ZMod p` for `p ∈ {131, 137, 139, 149, 151, 157}` using `ZeroDataKMinFiveAndSixPrimeEngine`
(zero stored matrices, `S = 2^19`, `B = 16^10`).
-/

@[expose] public section

namespace KMinFivePrimeTierShardOne

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open ZeroDataKMinFiveAndSixPrimeEngine

private theorem syrOrder_131_chk : checkSyrOrder 131 130 = true := by decide +kernel
private theorem syrOrder_137_chk : checkSyrOrder 137 68 = true := by decide +kernel
private theorem syrOrder_139_chk : checkSyrOrder 139 138 = true := by decide +kernel
private theorem syrOrder_149_chk : checkSyrOrder 149 148 = true := by decide +kernel
private theorem syrOrder_151_chk : checkSyrOrder 151 15 = true := by decide +kernel
private theorem syrOrder_157_chk : checkSyrOrder 157 52 = true := by decide +kernel

private theorem chk_k5_131 : certK5Fast 131 8 130 66 524288 (16 ^ 10) ((16 ^ 10) ^ 130) 50 100 = true := by decide +kernel
private theorem chk_k5_137 : certK5Fast 137 8 68 69 524288 (16 ^ 10) ((16 ^ 10) ^ 136) 52 100 = true := by decide +kernel
private theorem chk_k5_139 : certK5Fast 139 8 138 70 524288 (16 ^ 10) ((16 ^ 10) ^ 138) 54 100 = true := by decide +kernel
private theorem chk_k5_149 : certK5Fast 149 8 148 75 524288 (16 ^ 10) ((16 ^ 10) ^ 148) 59 100 = true := by decide +kernel
private theorem chk_k5_151 : certK5Fast 151 8 15 76 524288 (16 ^ 10) ((16 ^ 10) ^ 150) 57 100 = true := by decide +kernel
private theorem chk_k5_157 : certK5Fast 157 8 52 79 524288 (16 ^ 10) ((16 ^ 10) ^ 156) 63 100 = true := by decide +kernel

/-- Exact multiplicative order of `2` modulo `131`: `syrOrder 131 = 130`. -/
theorem syrOrder_131_eq : syrOrder 131 = 130 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_131_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 131` (`L = 130`): `< 50/100`. -/
theorem syrCent_gram_trace_lt_131 :
    (gramMat (syrCenteredR 131 3 130 ^ 5)).trace < (50 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 131) := ⟨by decide⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 131 8 130 66 524288 (16 ^ 10) 50 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_131

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 131` at stride `k = 5` (`r = 50/100`). -/
theorem syr_prime_contraction_131 :
    ∀ (μ : ZMod 131 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 131 (syrAdjIter 131 (5 * t) μ) ≤ ((50 : ℝ) / 100) ^ t * chiSqDist 131 μ ∧
        tvDist 131 (syrAdjIter 131 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((50 : ℝ) / 100) ^ t * chiSqDist 131 μ) ∧
        klUnifDist 131 (syrAdjIter 131 (5 * t) μ) ≤ ((50 : ℝ) / 100) ^ t * chiSqDist 131 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 131 (syrAdjIter 131 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 131 (syrAdjIter 131 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 131 (syrAdjIter 131 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 131) := ⟨by decide⟩
  exact @syr_prime_contraction_of_trace_lt 131 130 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_131_eq (by decide)
    ((50 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_131

/-- Exact multiplicative order of `2` modulo `137`: `syrOrder 137 = 68`. -/
theorem syrOrder_137_eq : syrOrder 137 = 68 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_137_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 137` (`L = 68`): `< 52/100`. -/
theorem syrCent_gram_trace_lt_137 :
    (gramMat (syrCenteredR 137 3 68 ^ 5)).trace < (52 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 137) := ⟨by decide⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 137 8 68 69 524288 (16 ^ 10) 52 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_137

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 137` at stride `k = 5` (`r = 52/100`). -/
theorem syr_prime_contraction_137 :
    ∀ (μ : ZMod 137 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 137 (syrAdjIter 137 (5 * t) μ) ≤ ((52 : ℝ) / 100) ^ t * chiSqDist 137 μ ∧
        tvDist 137 (syrAdjIter 137 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((52 : ℝ) / 100) ^ t * chiSqDist 137 μ) ∧
        klUnifDist 137 (syrAdjIter 137 (5 * t) μ) ≤ ((52 : ℝ) / 100) ^ t * chiSqDist 137 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 137 (syrAdjIter 137 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 137 (syrAdjIter 137 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 137 (syrAdjIter 137 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 137) := ⟨by decide⟩
  exact @syr_prime_contraction_of_trace_lt 137 68 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_137_eq (by decide)
    ((52 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_137

/-- Exact multiplicative order of `2` modulo `139`: `syrOrder 139 = 138`. -/
theorem syrOrder_139_eq : syrOrder 139 = 138 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_139_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 139` (`L = 138`): `< 54/100`. -/
theorem syrCent_gram_trace_lt_139 :
    (gramMat (syrCenteredR 139 3 138 ^ 5)).trace < (54 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 139) := ⟨by decide⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 139 8 138 70 524288 (16 ^ 10) 54 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_139

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 139` at stride `k = 5` (`r = 54/100`). -/
theorem syr_prime_contraction_139 :
    ∀ (μ : ZMod 139 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 139 (syrAdjIter 139 (5 * t) μ) ≤ ((54 : ℝ) / 100) ^ t * chiSqDist 139 μ ∧
        tvDist 139 (syrAdjIter 139 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((54 : ℝ) / 100) ^ t * chiSqDist 139 μ) ∧
        klUnifDist 139 (syrAdjIter 139 (5 * t) μ) ≤ ((54 : ℝ) / 100) ^ t * chiSqDist 139 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 139 (syrAdjIter 139 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 139 (syrAdjIter 139 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 139 (syrAdjIter 139 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 139) := ⟨by decide⟩
  exact @syr_prime_contraction_of_trace_lt 139 138 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_139_eq (by decide)
    ((54 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_139

/-- Exact multiplicative order of `2` modulo `149`: `syrOrder 149 = 148`. -/
theorem syrOrder_149_eq : syrOrder 149 = 148 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_149_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 149` (`L = 148`): `< 59/100`. -/
theorem syrCent_gram_trace_lt_149 :
    (gramMat (syrCenteredR 149 3 148 ^ 5)).trace < (59 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 149) := ⟨by decide⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 149 8 148 75 524288 (16 ^ 10) 59 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_149

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 149` at stride `k = 5` (`r = 59/100`). -/
theorem syr_prime_contraction_149 :
    ∀ (μ : ZMod 149 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 149 (syrAdjIter 149 (5 * t) μ) ≤ ((59 : ℝ) / 100) ^ t * chiSqDist 149 μ ∧
        tvDist 149 (syrAdjIter 149 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((59 : ℝ) / 100) ^ t * chiSqDist 149 μ) ∧
        klUnifDist 149 (syrAdjIter 149 (5 * t) μ) ≤ ((59 : ℝ) / 100) ^ t * chiSqDist 149 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 149 (syrAdjIter 149 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 149 (syrAdjIter 149 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 149 (syrAdjIter 149 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 149) := ⟨by decide⟩
  exact @syr_prime_contraction_of_trace_lt 149 148 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_149_eq (by decide)
    ((59 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_149

/-- Exact multiplicative order of `2` modulo `151`: `syrOrder 151 = 15`. -/
theorem syrOrder_151_eq : syrOrder 151 = 15 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_151_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 151` (`L = 15`): `< 57/100`. -/
theorem syrCent_gram_trace_lt_151 :
    (gramMat (syrCenteredR 151 3 15 ^ 5)).trace < (57 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 151) := ⟨by decide⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 151 8 15 76 524288 (16 ^ 10) 57 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_151

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 151` at stride `k = 5` (`r = 57/100`). -/
theorem syr_prime_contraction_151 :
    ∀ (μ : ZMod 151 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 151 (syrAdjIter 151 (5 * t) μ) ≤ ((57 : ℝ) / 100) ^ t * chiSqDist 151 μ ∧
        tvDist 151 (syrAdjIter 151 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((57 : ℝ) / 100) ^ t * chiSqDist 151 μ) ∧
        klUnifDist 151 (syrAdjIter 151 (5 * t) μ) ≤ ((57 : ℝ) / 100) ^ t * chiSqDist 151 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 151 (syrAdjIter 151 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 151 (syrAdjIter 151 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 151 (syrAdjIter 151 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 151) := ⟨by decide⟩
  exact @syr_prime_contraction_of_trace_lt 151 15 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_151_eq (by decide)
    ((57 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_151

/-- Exact multiplicative order of `2` modulo `157`: `syrOrder 157 = 52`. -/
theorem syrOrder_157_eq : syrOrder 157 = 52 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_157_chk

/-- Strict `k = 5` Frobenius contraction bound for `p = 157` (`L = 52`): `< 63/100`. -/
theorem syrCent_gram_trace_lt_157 :
    (gramMat (syrCenteredR 157 3 52 ^ 5)).trace < (63 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 157) := ⟨by decide⟩
  exact @trace_gramMat_syrCenteredR_pow5_lt_of_cert 157 8 52 79 524288 (16 ^ 10) 63 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_157

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 157` at stride `k = 5` (`r = 63/100`). -/
theorem syr_prime_contraction_157 :
    ∀ (μ : ZMod 157 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 157 (syrAdjIter 157 (5 * t) μ) ≤ ((63 : ℝ) / 100) ^ t * chiSqDist 157 μ ∧
        tvDist 157 (syrAdjIter 157 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((63 : ℝ) / 100) ^ t * chiSqDist 157 μ) ∧
        klUnifDist 157 (syrAdjIter 157 (5 * t) μ) ≤ ((63 : ℝ) / 100) ^ t * chiSqDist 157 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 157 (syrAdjIter 157 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 157 (syrAdjIter 157 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 157 (syrAdjIter 157 (5 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 157) := ⟨by decide⟩
  exact @syr_prime_contraction_of_trace_lt 157 52 5 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_157_eq (by decide)
    ((63 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_157

end KMinFivePrimeTierShardOne
end
