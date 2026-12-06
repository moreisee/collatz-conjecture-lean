module

public import Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
public import Collatz.AllPrimesLt300ChiSqTvKlContraction
public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Collatz.KMinSixPrimeTierShardThree
public import Collatz.KMinSixPrimeTierShardFour
public import Collatz.KMinSixPrimeTierShardFive
public import Collatz.KMinSixPrimeTierShardSix
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Collatz.TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/-!
# All Primes `< 400` Unconditional Syracuse Spectral Contraction (`76/76` Primes `5 ≤ p < 400`, `1 ≤ k ≤ 6`)

Unifies `all_primes_lt_300_chiSq_tv_kl_contraction` (`60` primes `5 ≤ p < 300`) with the four
`k_min = 6` zero-multiplication SWAR prime shards (`KMinSixPrimeTierShardThree..Six` covering all
`16` primes `307..397`), establishing unconditional exponential `χ²`, total-variation, and KL
contraction to uniform on `ZMod p` for **ALL `76/76` primes `5 ≤ p < 400`**:

- `syrOrder_307_to_397`: exact multiplicative orders of `2` modulo all `16` primes `307..397`.
- `syrCent_gram_trace_lt_307_to_397`: strict `k = 6` Frobenius trace bounds (`< 57/100`) for all `16` primes `307..397`.
- **`all_primes_lt_400_chiSq_tv_kl_contraction`**: ALL `76/76` primes `5 ≤ p < 400` (`1 ≤ k ≤ 6`, `0 < r ≤ 99/100 < 1`).
- `all_primes_lt_400_master`: Master Capstone.
-/

@[expose] public section

namespace AllPrimesLt400ChiSqTvKlContraction

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open AllPrimesLt300ChiSqTvKlContraction
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder

/-- Exact multiplicative orders of `2` modulo all `16` primes `307 ≤ p ≤ 397`. -/
theorem syrOrder_307_to_397 :
    syrOrder 307 = 102 ∧
    syrOrder 311 = 155 ∧
    syrOrder 313 = 156 ∧
    syrOrder 317 = 316 ∧
    syrOrder 331 = 30 ∧
    syrOrder 337 = 21 ∧
    syrOrder 347 = 346 ∧
    syrOrder 349 = 348 ∧
    syrOrder 353 = 88 ∧
    syrOrder 359 = 179 ∧
    syrOrder 367 = 183 ∧
    syrOrder 373 = 372 ∧
    syrOrder 379 = 378 ∧
    syrOrder 383 = 191 ∧
    syrOrder 389 = 388 ∧
    syrOrder 397 = 44 :=
  ⟨KMinSixPrimeTierShardThree.syrOrder_307_eq,
    KMinSixPrimeTierShardThree.syrOrder_311_eq,
    KMinSixPrimeTierShardThree.syrOrder_313_eq,
    KMinSixPrimeTierShardThree.syrOrder_317_eq,
    KMinSixPrimeTierShardFour.syrOrder_331_eq,
    KMinSixPrimeTierShardFour.syrOrder_337_eq,
    KMinSixPrimeTierShardFour.syrOrder_347_eq,
    KMinSixPrimeTierShardFour.syrOrder_349_eq,
    KMinSixPrimeTierShardFive.syrOrder_353_eq,
    KMinSixPrimeTierShardFive.syrOrder_359_eq,
    KMinSixPrimeTierShardFive.syrOrder_367_eq,
    KMinSixPrimeTierShardFive.syrOrder_373_eq,
    KMinSixPrimeTierShardSix.syrOrder_379_eq,
    KMinSixPrimeTierShardSix.syrOrder_383_eq,
    KMinSixPrimeTierShardSix.syrOrder_389_eq,
    KMinSixPrimeTierShardSix.syrOrder_397_eq⟩

/-- Strict `k = 6` Frobenius contraction trace bounds (`≤ 57/100`) for all `16` primes `307 ≤ p ≤ 397`. -/
theorem syrCent_gram_trace_lt_307_to_397 :
    (gramMat (syrCenteredR 307 3 102 ^ 6)).trace < (46 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 311 3 155 ^ 6)).trace < (44 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 313 3 156 ^ 6)).trace < (45 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 317 3 316 ^ 6)).trace < (46 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 331 3 30 ^ 6)).trace < (48 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 337 3 21 ^ 6)).trace < (49 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 347 3 346 ^ 6)).trace < (52 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 349 3 348 ^ 6)).trace < (51 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 353 3 88 ^ 6)).trace < (51 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 359 3 179 ^ 6)).trace < (52 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 367 3 183 ^ 6)).trace < (53 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 373 3 372 ^ 6)).trace < (54 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 379 3 378 ^ 6)).trace < (56 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 383 3 191 ^ 6)).trace < (55 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 389 3 388 ^ 6)).trace < (55 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 397 3 44 ^ 6)).trace < (57 : ℝ) / 100 :=
  ⟨KMinSixPrimeTierShardThree.syrCent_gram_trace_lt_307,
    KMinSixPrimeTierShardThree.syrCent_gram_trace_lt_311,
    KMinSixPrimeTierShardThree.syrCent_gram_trace_lt_313,
    KMinSixPrimeTierShardThree.syrCent_gram_trace_lt_317,
    KMinSixPrimeTierShardFour.syrCent_gram_trace_lt_331,
    KMinSixPrimeTierShardFour.syrCent_gram_trace_lt_337,
    KMinSixPrimeTierShardFour.syrCent_gram_trace_lt_347,
    KMinSixPrimeTierShardFour.syrCent_gram_trace_lt_349,
    KMinSixPrimeTierShardFive.syrCent_gram_trace_lt_353,
    KMinSixPrimeTierShardFive.syrCent_gram_trace_lt_359,
    KMinSixPrimeTierShardFive.syrCent_gram_trace_lt_367,
    KMinSixPrimeTierShardFive.syrCent_gram_trace_lt_373,
    KMinSixPrimeTierShardSix.syrCent_gram_trace_lt_379,
    KMinSixPrimeTierShardSix.syrCent_gram_trace_lt_383,
    KMinSixPrimeTierShardSix.syrCent_gram_trace_lt_389,
    KMinSixPrimeTierShardSix.syrCent_gram_trace_lt_397⟩

private theorem prime_300_to_399_mem :
    ∀ p ∈ Finset.Ico 300 400, Nat.Prime p →
      p ∈ ({307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397} : Finset ℕ) := by
  decide +kernel

/-- **UNIFIED ALL-PRIMES `< 400` SYRACUSE SPECTRAL CONTRACTION THEOREM (`76/76` PRIMES `5 ≤ p < 400`)**:
For EVERY prime `5 ≤ p < 400`, the Syracuse adjoint Markov operator on `ZMod p` contracts `χ²`,
total-variation, and KL divergence exponentially to uniform at stride `1 ≤ k ≤ 6` with contraction
rate `0 < r ≤ 99/100 < 1`. -/
theorem all_primes_lt_400_chiSq_tv_kl_contraction :
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → 5 ≤ p → p < 400 →
      ∃ (k : ℕ) (r : ℝ), 1 ≤ k ∧ k ≤ 6 ∧ 0 < r ∧ r ≤ (99 : ℝ) / 100 ∧
        ∀ (μ : ZMod p → ℝ), (∀ x : ZMod p, 0 ≤ μ x) → (∑ x, μ x = 1) →
          (∀ t : ℕ,
            chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ ∧
            tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) ∧
            klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ) ∧
          Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
  intro p _ hp h5 h400
  by_cases h300 : p < 300
  · exact all_primes_lt_300_chiSq_tv_kl_contraction p hp h5 h300
  · have hmem := prime_300_to_399_mem p (Finset.mem_Ico.mpr ⟨by omega, h400⟩) hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨6, (46 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardThree.syr_prime_contraction_307⟩
    · exact ⟨6, (44 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardThree.syr_prime_contraction_311⟩
    · exact ⟨6, (45 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardThree.syr_prime_contraction_313⟩
    · exact ⟨6, (46 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardThree.syr_prime_contraction_317⟩
    · exact ⟨6, (48 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardFour.syr_prime_contraction_331⟩
    · exact ⟨6, (49 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardFour.syr_prime_contraction_337⟩
    · exact ⟨6, (52 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardFour.syr_prime_contraction_347⟩
    · exact ⟨6, (51 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardFour.syr_prime_contraction_349⟩
    · exact ⟨6, (51 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardFive.syr_prime_contraction_353⟩
    · exact ⟨6, (52 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardFive.syr_prime_contraction_359⟩
    · exact ⟨6, (53 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardFive.syr_prime_contraction_367⟩
    · exact ⟨6, (54 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardFive.syr_prime_contraction_373⟩
    · exact ⟨6, (56 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardSix.syr_prime_contraction_379⟩
    · exact ⟨6, (55 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardSix.syr_prime_contraction_383⟩
    · exact ⟨6, (55 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardSix.syr_prime_contraction_389⟩
    · exact ⟨6, (57 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardSix.syr_prime_contraction_397⟩

/-- **Phase 24 Wall 1 Wave 4B Master Capstone (`ALL 76/76 Primes < 400`)**:
bundles exact multiplicative orders and strict `k = 6` Frobenius trace bounds for all `16` primes
`307 ≤ p ≤ 397` together with the unified `76/76` prime exponential `χ²`, TV, and KL contraction
theorem `all_primes_lt_400_chiSq_tv_kl_contraction`. -/
theorem all_primes_lt_400_master :
    (syrOrder 307 = 102 ∧ syrOrder 311 = 155 ∧ syrOrder 313 = 156 ∧ syrOrder 317 = 316 ∧
      syrOrder 331 = 30 ∧ syrOrder 337 = 21 ∧ syrOrder 347 = 346 ∧ syrOrder 349 = 348 ∧
      syrOrder 353 = 88 ∧ syrOrder 359 = 179 ∧ syrOrder 367 = 183 ∧ syrOrder 373 = 372 ∧
      syrOrder 379 = 378 ∧ syrOrder 383 = 191 ∧ syrOrder 389 = 388 ∧ syrOrder 397 = 44) ∧
    ((gramMat (syrCenteredR 307 3 102 ^ 6)).trace < (46 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 311 3 155 ^ 6)).trace < (44 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 313 3 156 ^ 6)).trace < (45 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 317 3 316 ^ 6)).trace < (46 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 331 3 30 ^ 6)).trace < (48 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 337 3 21 ^ 6)).trace < (49 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 347 3 346 ^ 6)).trace < (52 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 349 3 348 ^ 6)).trace < (51 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 353 3 88 ^ 6)).trace < (51 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 359 3 179 ^ 6)).trace < (52 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 367 3 183 ^ 6)).trace < (53 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 373 3 372 ^ 6)).trace < (54 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 379 3 378 ^ 6)).trace < (56 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 383 3 191 ^ 6)).trace < (55 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 389 3 388 ^ 6)).trace < (55 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 397 3 44 ^ 6)).trace < (57 : ℝ) / 100) ∧
    (∀ (p : ℕ) [NeZero p], Nat.Prime p → 5 ≤ p → p < 400 →
      ∃ (k : ℕ) (r : ℝ), 1 ≤ k ∧ k ≤ 6 ∧ 0 < r ∧ r ≤ (99 : ℝ) / 100 ∧
        ∀ (μ : ZMod p → ℝ), (∀ x : ZMod p, 0 ≤ μ x) → (∑ x, μ x = 1) →
          (∀ t : ℕ,
            chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ ∧
            tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) ∧
            klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ) ∧
          Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0)) :=
  ⟨syrOrder_307_to_397, syrCent_gram_trace_lt_307_to_397, all_primes_lt_400_chiSq_tv_kl_contraction⟩

end AllPrimesLt400ChiSqTvKlContraction
end
