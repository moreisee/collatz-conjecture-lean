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
# Opening `k_min = 6` Fermat Prime `p = 257` Zero-Data Spectral Contraction (`p ∈ {257}`)

Certifies exact multiplicative orders `syrOrder p = L`, strict Frobenius trace bounds
`(gramMat (syrCenteredR p 3 L ^ k)).trace < r_p < 1`, and exponential `χ²`, TV, and KL
contraction to uniform on `ZMod p` for `p ∈ {257}` using `ZeroDataKMinFiveAndSixPrimeEngine`
(zero stored matrices, `S = 2^19`, `B = 16^10`).
-/

@[expose] public section

namespace KMinSixOpeningFermatPrime257

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open ZeroDataKMinFiveAndSixPrimeEngine

private theorem syrOrder_257_chk : checkSyrOrder 257 16 = true := by decide +kernel

private theorem chk_k6_257 : certK6Fast 257 9 16 129 524288 (16 ^ 10) ((16 ^ 10) ^ 256) 33 100 = true := by decide +kernel

/-- Exact multiplicative order of `2` modulo `257`: `syrOrder 257 = 16`. -/
theorem syrOrder_257_eq : syrOrder 257 = 16 :=
  syrOrder_eq_of_check (by decide) (by decide) syrOrder_257_chk

/-- Strict `k = 6` Frobenius contraction bound for `p = 257` (`L = 16`): `< 33/100`. -/
theorem syrCent_gram_trace_lt_257 :
    (gramMat (syrCenteredR 257 3 16 ^ 6)).trace < (33 : ℝ) / 100 := by
  have hp : Fact (Nat.Prime 257) := ⟨by decide +kernel⟩
  exact @trace_gramMat_syrCenteredR_pow6_lt_of_cert 257 9 16 129 524288 (16 ^ 10) 33 100 hp
    (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k6_257

/-- Exponential `χ²`, TV, and KL contraction on `ZMod 257` at stride `k = 6` (`r = 33/100`). -/
theorem syr_prime_contraction_257 :
    ∀ (μ : ZMod 257 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 257 (syrAdjIter 257 (6 * t) μ) ≤ ((33 : ℝ) / 100) ^ t * chiSqDist 257 μ ∧
        tvDist 257 (syrAdjIter 257 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((33 : ℝ) / 100) ^ t * chiSqDist 257 μ) ∧
        klUnifDist 257 (syrAdjIter 257 (6 * t) μ) ≤ ((33 : ℝ) / 100) ^ t * chiSqDist 257 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 257 (syrAdjIter 257 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 257 (syrAdjIter 257 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 257 (syrAdjIter 257 (6 * t) μ)) Filter.atTop (nhds 0) := by
  have hp : Fact (Nat.Prime 257) := ⟨by decide +kernel⟩
  exact @syr_prime_contraction_of_trace_lt 257 16 6 hp
    (by decide) (by decide) (by decide) (by decide) syrOrder_257_eq (by decide)
    ((33 : ℝ) / 100) (by norm_num) (by norm_num) syrCent_gram_trace_lt_257

end KMinSixOpeningFermatPrime257
end
