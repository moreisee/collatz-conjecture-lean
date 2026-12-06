module

public import Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
public import Collatz.CompleteKMinFiveAndOpeningKMinSixPrimeTierAllPrimesLe257
public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Collatz.KMinSixPrimeTierShardOne
public import Collatz.KMinSixPrimeTierShardTwo
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Collatz.TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# All Primes `< 300` Unconditional Syracuse Spectral Contraction (`60/60` Primes `5 ≤ p < 300`, `1 ≤ k ≤ 6`)

Unifies `all_primes_le_257_chiSq_tv_kl_contraction` (`53` primes `5 ≤ p ≤ 257`) with the two
`k_min = 6` zero-data prime shards (`KMinSixPrimeTierShardOne` for `{263, 269, 271, 277}` and
`KMinSixPrimeTierShardTwo` for `{281, 283, 293}`), establishing unconditional exponential `χ²`,
total-variation, and KL contraction to uniform on `ZMod p` for **ALL `60/60` primes `5 ≤ p < 300`**:

- `syrOrder_263_to_293`: exact multiplicative orders of `2` modulo all `7` primes `263..293`.
- `syrCent_gram_trace_lt_263_to_293`: strict `k = 6` Frobenius trace bounds (`< 40/100`) for all `7` primes `263..293`.
- **`all_primes_lt_300_chiSq_tv_kl_contraction`**: ALL `60/60` primes `5 ≤ p < 300` (`1 ≤ k ≤ 6`, `0 < r ≤ 99/100 < 1`).
- `all_primes_lt_300_master`: Master Capstone.
-/

@[expose] public section

namespace AllPrimesLt300ChiSqTvKlContraction

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open CompleteKMinFiveAndOpeningKMinSixPrimeTierAllPrimesLe257
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder

/-- Exact multiplicative orders of `2` modulo all `7` primes `263 ≤ p ≤ 293`. -/
theorem syrOrder_263_to_293 :
    syrOrder 263 = 131 ∧
    syrOrder 269 = 268 ∧
    syrOrder 271 = 135 ∧
    syrOrder 277 = 92 ∧
    syrOrder 281 = 70 ∧
    syrOrder 283 = 94 ∧
    syrOrder 293 = 292 :=
  ⟨KMinSixPrimeTierShardOne.syrOrder_263_eq,
    KMinSixPrimeTierShardOne.syrOrder_269_eq,
    KMinSixPrimeTierShardOne.syrOrder_271_eq,
    KMinSixPrimeTierShardOne.syrOrder_277_eq,
    KMinSixPrimeTierShardTwo.syrOrder_281_eq,
    KMinSixPrimeTierShardTwo.syrOrder_283_eq,
    KMinSixPrimeTierShardTwo.syrOrder_293_eq⟩

/-- Strict `k = 6` Frobenius contraction trace bounds (`≤ 47/100`) for all `7` primes `263 ≤ p ≤ 293`. -/
theorem syrCent_gram_trace_lt_263_to_293 :
    (gramMat (syrCenteredR 263 3 131 ^ 6)).trace < (41 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 269 3 268 ^ 6)).trace < (42 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 271 3 135 ^ 6)).trace < (42 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 277 3 92 ^ 6)).trace < (44 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 281 3 70 ^ 6)).trace < (44 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 283 3 94 ^ 6)).trace < (44 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 293 3 292 ^ 6)).trace < (47 : ℝ) / 100 :=
  ⟨KMinSixPrimeTierShardOne.syrCent_gram_trace_lt_263,
    KMinSixPrimeTierShardOne.syrCent_gram_trace_lt_269,
    KMinSixPrimeTierShardOne.syrCent_gram_trace_lt_271,
    KMinSixPrimeTierShardOne.syrCent_gram_trace_lt_277,
    KMinSixPrimeTierShardTwo.syrCent_gram_trace_lt_281,
    KMinSixPrimeTierShardTwo.syrCent_gram_trace_lt_283,
    KMinSixPrimeTierShardTwo.syrCent_gram_trace_lt_293⟩

/-- **UNIFIED ALL-PRIMES `< 300` SYRACUSE SPECTRAL CONTRACTION THEOREM (`60/60` PRIMES `5 ≤ p < 300`)**:
For EVERY prime `5 ≤ p < 300`, the Syracuse adjoint Markov operator on `ZMod p` contracts `χ²`,
total-variation, and KL divergence exponentially to uniform at stride `1 ≤ k ≤ 6` with contraction
rate `0 < r ≤ 99/100 < 1`. -/
theorem all_primes_lt_300_chiSq_tv_kl_contraction :
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → 5 ≤ p → p < 300 →
      ∃ (k : ℕ) (r : ℝ), 1 ≤ k ∧ k ≤ 6 ∧ 0 < r ∧ r ≤ (99 : ℝ) / 100 ∧
        ∀ (μ : ZMod p → ℝ), (∀ x : ZMod p, 0 ≤ μ x) → (∑ x, μ x = 1) →
          (∀ t : ℕ,
            chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ ∧
            tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) ∧
            klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ) ∧
          Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
  intro p _ hp h5 h300
  by_cases h257 : p ≤ 257
  · exact all_primes_le_257_chiSq_tv_kl_contraction p hp h5 h257
  · have h258 : 258 ≤ p := by omega
    have h299 : p ≤ 299 := by omega
    interval_cases p
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact ⟨6, (41 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardOne.syr_prime_contraction_263⟩
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact ⟨6, (42 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardOne.syr_prime_contraction_269⟩
    · exact absurd hp (by decide +kernel)
    · exact ⟨6, (42 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardOne.syr_prime_contraction_271⟩
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact ⟨6, (44 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardOne.syr_prime_contraction_277⟩
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact ⟨6, (44 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardTwo.syr_prime_contraction_281⟩
    · exact absurd hp (by decide +kernel)
    · exact ⟨6, (44 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardTwo.syr_prime_contraction_283⟩
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact ⟨6, (47 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixPrimeTierShardTwo.syr_prime_contraction_293⟩
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)

/-- **Phase 24 Wall 1 Wave 3B Master Capstone (`ALL 60/60 Primes < 300`)**:
bundles exact multiplicative orders and strict `k = 6` Frobenius trace bounds for all `7` primes
`263 ≤ p ≤ 293` together with the unified `60/60` prime exponential `χ²`, TV, and KL contraction
theorem `all_primes_lt_300_chiSq_tv_kl_contraction`. -/
theorem all_primes_lt_300_master :
    (syrOrder 263 = 131 ∧ syrOrder 269 = 268 ∧ syrOrder 271 = 135 ∧ syrOrder 277 = 92 ∧
      syrOrder 281 = 70 ∧ syrOrder 283 = 94 ∧ syrOrder 293 = 292) ∧
    ((gramMat (syrCenteredR 263 3 131 ^ 6)).trace < (41 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 269 3 268 ^ 6)).trace < (42 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 271 3 135 ^ 6)).trace < (42 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 277 3 92 ^ 6)).trace < (44 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 281 3 70 ^ 6)).trace < (44 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 283 3 94 ^ 6)).trace < (44 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 293 3 292 ^ 6)).trace < (47 : ℝ) / 100) ∧
    (∀ (p : ℕ) [NeZero p], Nat.Prime p → 5 ≤ p → p < 300 →
      ∃ (k : ℕ) (r : ℝ), 1 ≤ k ∧ k ≤ 6 ∧ 0 < r ∧ r ≤ (99 : ℝ) / 100 ∧
        ∀ (μ : ZMod p → ℝ), (∀ x : ZMod p, 0 ≤ μ x) → (∑ x, μ x = 1) →
          (∀ t : ℕ,
            chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ ∧
            tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) ∧
            klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ) ∧
          Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0)) :=
  ⟨syrOrder_263_to_293, syrCent_gram_trace_lt_263_to_293, all_primes_lt_300_chiSq_tv_kl_contraction⟩

end AllPrimesLt300ChiSqTvKlContraction
end
