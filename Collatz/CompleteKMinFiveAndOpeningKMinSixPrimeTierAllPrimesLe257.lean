module

public import Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Collatz.KMinFiveAndSixPrimeTierShardFive
public import Collatz.KMinFivePrimeTierShardFour
public import Collatz.KMinFivePrimeTierShardOne
public import Collatz.KMinFivePrimeTierShardThree
public import Collatz.KMinFivePrimeTierShardTwo
public import Collatz.KMinSixOpeningFermatPrime257
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Collatz.TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
public import Collatz.TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Complete `k_min ≤ 5` Prime Tier (`5 ≤ p ≤ 251`) & Opening `k_min = 6` Fermat Prime (`p = 257`) → ALL `53/53` Primes `5 ≤ p ≤ 257`

Unifies `all_primes_le_127_chiSq_tv_kl_contraction` (`29` primes `5 ≤ p ≤ 127`) with the five
zero-data prime shards (`KMinFivePrimeTierShardOne`..`Four` and `KMinFiveAndSixPrimeTierShardFive`),
closing ALL `23` remaining `k_min = 5` primes (`131 ≤ p ≤ 251`, including `p = 251 < 99/100`) and
opening the `k_min = 6` prime tier at Fermat prime `p = 257` (`L = 16, k = 6, < 33/100`, Report `IG2A`):

- `syrOrder_131_to_257`: exact multiplicative orders of `2` modulo all `24` primes `131..257`.
- `syrCent_gram_trace_lt_131_to_257`: strict Frobenius trace bounds `< 1` for all `24` primes.
- `all_primes_le_251_kmin5_chiSq_tv_kl_contraction`: ALL `52/52` primes `5 ≤ p ≤ 251` (`1 ≤ k ≤ 5`, `r ≤ 99/100`).
- `syr_prime_257_k6_chiSq_tv_kl_contraction`: opening `k_min = 6` Fermat prime `p = 257` (`L = 16`, `r = 33/100`).
- **`all_primes_le_257_chiSq_tv_kl_contraction`**: ALL `53/53` primes `5 ≤ p ≤ 257` (`1 ≤ k ≤ 6`, `r ≤ 99/100`).
- `complete_kmin5_and_opening_kmin6_prime_tier_all_primes_le_257_master`: Master Capstone.
-/

@[expose] public section

namespace CompleteKMinFiveAndOpeningKMinSixPrimeTierAllPrimesLe257

open scoped BigOperators
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open SyracusePrimeModulusSpectralGapAndSingularity
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier

/-- Exact multiplicative orders of `2` modulo all `24` primes `131 ≤ p ≤ 257`. -/
theorem syrOrder_131_to_257 :
    syrOrder 131 = 130 ∧
    syrOrder 137 = 68 ∧
    syrOrder 139 = 138 ∧
    syrOrder 149 = 148 ∧
    syrOrder 151 = 15 ∧
    syrOrder 157 = 52 ∧
    syrOrder 163 = 162 ∧
    syrOrder 167 = 83 ∧
    syrOrder 173 = 172 ∧
    syrOrder 179 = 178 ∧
    syrOrder 181 = 180 ∧
    syrOrder 191 = 95 ∧
    syrOrder 193 = 96 ∧
    syrOrder 197 = 196 ∧
    syrOrder 199 = 99 ∧
    syrOrder 211 = 210 ∧
    syrOrder 223 = 37 ∧
    syrOrder 227 = 226 ∧
    syrOrder 229 = 76 ∧
    syrOrder 233 = 29 ∧
    syrOrder 239 = 119 ∧
    syrOrder 241 = 24 ∧
    syrOrder 251 = 50 ∧
    syrOrder 257 = 16 :=
  ⟨KMinFivePrimeTierShardOne.syrOrder_131_eq,
    KMinFivePrimeTierShardOne.syrOrder_137_eq,
    KMinFivePrimeTierShardOne.syrOrder_139_eq,
    KMinFivePrimeTierShardOne.syrOrder_149_eq,
    KMinFivePrimeTierShardOne.syrOrder_151_eq,
    KMinFivePrimeTierShardOne.syrOrder_157_eq,
    KMinFivePrimeTierShardTwo.syrOrder_163_eq,
    KMinFivePrimeTierShardTwo.syrOrder_167_eq,
    KMinFivePrimeTierShardTwo.syrOrder_173_eq,
    KMinFivePrimeTierShardTwo.syrOrder_179_eq,
    KMinFivePrimeTierShardTwo.syrOrder_181_eq,
    KMinFivePrimeTierShardThree.syrOrder_191_eq,
    KMinFivePrimeTierShardThree.syrOrder_193_eq,
    KMinFivePrimeTierShardThree.syrOrder_197_eq,
    KMinFivePrimeTierShardThree.syrOrder_199_eq,
    KMinFivePrimeTierShardThree.syrOrder_211_eq,
    KMinFivePrimeTierShardFour.syrOrder_223_eq,
    KMinFivePrimeTierShardFour.syrOrder_227_eq,
    KMinFivePrimeTierShardFour.syrOrder_229_eq,
    KMinFivePrimeTierShardFour.syrOrder_233_eq,
    KMinFiveAndSixPrimeTierShardFive.syrOrder_239_eq,
    KMinFiveAndSixPrimeTierShardFive.syrOrder_241_eq,
    KMinFiveAndSixPrimeTierShardFive.syrOrder_251_eq,
    KMinSixOpeningFermatPrime257.syrOrder_257_eq⟩

/-- Strict Frobenius contraction trace bounds `< 1` for all `23` remaining `k_min = 5` primes
(`131 ≤ p ≤ 251`) and opening `k_min = 6` Fermat prime `p = 257` (`L = 16, k = 6, < 33/100`). -/
theorem syrCent_gram_trace_lt_131_to_257 :
    (gramMat (syrCenteredR 131 3 130 ^ 5)).trace < (50 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 137 3 68 ^ 5)).trace < (52 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 139 3 138 ^ 5)).trace < (54 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 149 3 148 ^ 5)).trace < (59 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 151 3 15 ^ 5)).trace < (57 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 157 3 52 ^ 5)).trace < (63 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 163 3 162 ^ 5)).trace < (62 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 167 3 83 ^ 5)).trace < (65 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 173 3 172 ^ 5)).trace < (68 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 179 3 178 ^ 5)).trace < (69 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 181 3 180 ^ 5)).trace < (70 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 191 3 95 ^ 5)).trace < (74 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 193 3 96 ^ 5)).trace < (75 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 197 3 196 ^ 5)).trace < (78 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 199 3 99 ^ 5)).trace < (78 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 211 3 210 ^ 5)).trace < (82 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 223 3 37 ^ 5)).trace < (86 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 227 3 226 ^ 5)).trace < (89 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 229 3 76 ^ 5)).trace < (89 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 233 3 29 ^ 5)).trace < (92 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 239 3 119 ^ 5)).trace < (95 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 241 3 24 ^ 5)).trace < (94 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 251 3 50 ^ 5)).trace < (99 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 257 3 16 ^ 6)).trace < (33 : ℝ) / 100 :=
  ⟨KMinFivePrimeTierShardOne.syrCent_gram_trace_lt_131,
    KMinFivePrimeTierShardOne.syrCent_gram_trace_lt_137,
    KMinFivePrimeTierShardOne.syrCent_gram_trace_lt_139,
    KMinFivePrimeTierShardOne.syrCent_gram_trace_lt_149,
    KMinFivePrimeTierShardOne.syrCent_gram_trace_lt_151,
    KMinFivePrimeTierShardOne.syrCent_gram_trace_lt_157,
    KMinFivePrimeTierShardTwo.syrCent_gram_trace_lt_163,
    KMinFivePrimeTierShardTwo.syrCent_gram_trace_lt_167,
    KMinFivePrimeTierShardTwo.syrCent_gram_trace_lt_173,
    KMinFivePrimeTierShardTwo.syrCent_gram_trace_lt_179,
    KMinFivePrimeTierShardTwo.syrCent_gram_trace_lt_181,
    KMinFivePrimeTierShardThree.syrCent_gram_trace_lt_191,
    KMinFivePrimeTierShardThree.syrCent_gram_trace_lt_193,
    KMinFivePrimeTierShardThree.syrCent_gram_trace_lt_197,
    KMinFivePrimeTierShardThree.syrCent_gram_trace_lt_199,
    KMinFivePrimeTierShardThree.syrCent_gram_trace_lt_211,
    KMinFivePrimeTierShardFour.syrCent_gram_trace_lt_223,
    KMinFivePrimeTierShardFour.syrCent_gram_trace_lt_227,
    KMinFivePrimeTierShardFour.syrCent_gram_trace_lt_229,
    KMinFivePrimeTierShardFour.syrCent_gram_trace_lt_233,
    KMinFiveAndSixPrimeTierShardFive.syrCent_gram_trace_lt_239,
    KMinFiveAndSixPrimeTierShardFive.syrCent_gram_trace_lt_241,
    KMinFiveAndSixPrimeTierShardFive.syrCent_gram_trace_lt_251,
    KMinSixOpeningFermatPrime257.syrCent_gram_trace_lt_257⟩

/-- **COMPLETE `k_min ≤ 5` PRIME TIER (`52/52` PRIMES `5 ≤ p ≤ 251`, `1 ≤ k ≤ 5`)**:
For EVERY prime `5 ≤ p ≤ 251`, the Syracuse adjoint Markov operator contracts `χ²`, total-variation,
and KL divergence exponentially to uniform at stride `1 ≤ k ≤ 5` with rate `r ≤ 99/100 < 1`. -/
theorem all_primes_le_251_kmin5_chiSq_tv_kl_contraction :
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → 5 ≤ p → p ≤ 251 →
      ∃ (k : ℕ) (r : ℝ), 1 ≤ k ∧ k ≤ 5 ∧ 0 < r ∧ r ≤ (99 : ℝ) / 100 ∧
        ∀ (μ : ZMod p → ℝ), (∀ x : ZMod p, 0 ≤ μ x) → (∑ x, μ x = 1) →
          (∀ t : ℕ,
            chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ ∧
            tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) ∧
            klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ) ∧
          Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
  intro p _ hp h5 h251
  by_cases h127 : p ≤ 127
  · obtain ⟨k, r, hk1, hk5, hr0, hr97, hconv⟩ := all_primes_le_127_chiSq_tv_kl_contraction p hp h5 h127
    exact ⟨k, r, hk1, hk5, hr0, by linarith, hconv⟩
  · by_cases h173 : p ≤ 173
    · have h128 : 128 ≤ p := by omega
      interval_cases p
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact ⟨5, (50 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardOne.syr_prime_contraction_131⟩
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact ⟨5, (52 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardOne.syr_prime_contraction_137⟩
      · exact absurd hp (by decide +kernel)
      · exact ⟨5, (54 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardOne.syr_prime_contraction_139⟩
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact ⟨5, (59 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardOne.syr_prime_contraction_149⟩
      · exact absurd hp (by decide +kernel)
      · exact ⟨5, (57 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardOne.syr_prime_contraction_151⟩
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact ⟨5, (63 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardOne.syr_prime_contraction_157⟩
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact ⟨5, (62 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardTwo.syr_prime_contraction_163⟩
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact ⟨5, (65 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardTwo.syr_prime_contraction_167⟩
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact absurd hp (by decide +kernel)
      · exact ⟨5, (68 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardTwo.syr_prime_contraction_173⟩
    · by_cases h211 : p ≤ 211
      · have h174 : 174 ≤ p := by omega
        interval_cases p
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact ⟨5, (69 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardTwo.syr_prime_contraction_179⟩
        · exact absurd hp (by decide +kernel)
        · exact ⟨5, (70 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardTwo.syr_prime_contraction_181⟩
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact ⟨5, (74 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardThree.syr_prime_contraction_191⟩
        · exact absurd hp (by decide +kernel)
        · exact ⟨5, (75 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardThree.syr_prime_contraction_193⟩
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact ⟨5, (78 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardThree.syr_prime_contraction_197⟩
        · exact absurd hp (by decide +kernel)
        · exact ⟨5, (78 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardThree.syr_prime_contraction_199⟩
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact ⟨5, (82 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardThree.syr_prime_contraction_211⟩
      · have h212 : 212 ≤ p := by omega
        interval_cases p
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact ⟨5, (86 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardFour.syr_prime_contraction_223⟩
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact ⟨5, (89 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardFour.syr_prime_contraction_227⟩
        · exact absurd hp (by decide +kernel)
        · exact ⟨5, (89 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardFour.syr_prime_contraction_229⟩
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact ⟨5, (92 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFivePrimeTierShardFour.syr_prime_contraction_233⟩
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact ⟨5, (95 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFiveAndSixPrimeTierShardFive.syr_prime_contraction_239⟩
        · exact absurd hp (by decide +kernel)
        · exact ⟨5, (94 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFiveAndSixPrimeTierShardFive.syr_prime_contraction_241⟩
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact absurd hp (by decide +kernel)
        · exact ⟨5, (99 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinFiveAndSixPrimeTierShardFive.syr_prime_contraction_251⟩

/-- **Opening `k_min = 6` Fermat Prime Gem (`p = 257, L = 16, k = 6, r = 33/100`)**:
certifies `syrOrder 257 = 16`, `(gramMat (syrCenteredR 257 3 16 ^ 6)).trace < 33/100`,
and unconditional exponential `χ²`, TV, and KL contraction on `ZMod 257`. -/
theorem syr_prime_257_k6_chiSq_tv_kl_contraction :
    syrOrder 257 = 16 ∧
    (gramMat (syrCenteredR 257 3 16 ^ 6)).trace < (33 : ℝ) / 100 ∧
    ∀ (μ : ZMod 257 → ℝ), (∀ x : ZMod 257, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 257 (syrAdjIter 257 (6 * t) μ) ≤ ((33 : ℝ) / 100) ^ t * chiSqDist 257 μ ∧
        tvDist 257 (syrAdjIter 257 (6 * t) μ) ≤ (1 / 2) * Real.sqrt (((33 : ℝ) / 100) ^ t * chiSqDist 257 μ) ∧
        klUnifDist 257 (syrAdjIter 257 (6 * t) μ) ≤ ((33 : ℝ) / 100) ^ t * chiSqDist 257 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 257 (syrAdjIter 257 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 257 (syrAdjIter 257 (6 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 257 (syrAdjIter 257 (6 * t) μ)) Filter.atTop (nhds 0) :=
  ⟨KMinSixOpeningFermatPrime257.syrOrder_257_eq,
   KMinSixOpeningFermatPrime257.syrCent_gram_trace_lt_257,
   KMinSixOpeningFermatPrime257.syr_prime_contraction_257⟩

/-- **UNIFIED `5 ≤ p ≤ 257` PRIME CONTRACTION THEOREM (ALL `53/53` PRIMES, `1 ≤ k ≤ 6`)**:
Completes the entire `k_min ≤ 5` prime tier (`52` primes `5 ≤ p ≤ 251`) and opens `k_min = 6`
at Fermat prime `p = 257` (`L = 16, k = 6, r = 33/100`), establishing unconditional exponential
`χ²`, total-variation, and KL convergence to uniform on `ZMod p` for EVERY prime `5 ≤ p ≤ 257`
uniformly with stride `1 ≤ k ≤ 6` and contraction rate `0 < r ≤ 99/100 < 1`. -/
theorem all_primes_le_257_chiSq_tv_kl_contraction :
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → 5 ≤ p → p ≤ 257 →
      ∃ (k : ℕ) (r : ℝ), 1 ≤ k ∧ k ≤ 6 ∧ 0 < r ∧ r ≤ (99 : ℝ) / 100 ∧
        ∀ (μ : ZMod p → ℝ), (∀ x : ZMod p, 0 ≤ μ x) → (∑ x, μ x = 1) →
          (∀ t : ℕ,
            chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ ∧
            tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) ∧
            klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ) ∧
          Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
  intro p _ hp h5 h257
  by_cases h251 : p ≤ 251
  · obtain ⟨k, r, hk1, hk5, hr0, hr99, hconv⟩ := all_primes_le_251_kmin5_chiSq_tv_kl_contraction p hp h5 h251
    exact ⟨k, r, hk1, by omega, hr0, hr99, hconv⟩
  · have h252 : 252 ≤ p := by omega
    interval_cases p
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact absurd hp (by decide +kernel)
    · exact ⟨6, (33 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, KMinSixOpeningFermatPrime257.syr_prime_contraction_257⟩

/-- **Phase 24 Wall 1 Wave 2 Master Capstone**:
synthesizes the complete `k_min ≤ 5` prime tier (`52/52` primes `5 ≤ p ≤ 251`), the opening
`k_min = 6` Fermat prime `p = 257` (`L = 16, k = 6, < 33/100`), exact orders and trace bounds
for all `24` new primes `131..257`, and the unified `53/53` prime contraction theorem
`all_primes_le_257_chiSq_tv_kl_contraction`. -/
theorem complete_kmin5_and_opening_kmin6_prime_tier_all_primes_le_257_master :
    (∀ (p : ℕ) [NeZero p], Nat.Prime p → 5 ≤ p → p ≤ 251 →
      ∃ (k : ℕ) (r : ℝ), 1 ≤ k ∧ k ≤ 5 ∧ 0 < r ∧ r ≤ (99 : ℝ) / 100 ∧
        ∀ (μ : ZMod p → ℝ), (∀ x : ZMod p, 0 ≤ μ x) → (∑ x, μ x = 1) →
          (∀ t : ℕ,
            chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ ∧
            tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) ∧
            klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ) ∧
          Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0)) ∧
    (syrOrder 257 = 16 ∧ (gramMat (syrCenteredR 257 3 16 ^ 6)).trace < (33 : ℝ) / 100) ∧
    (∀ (p : ℕ) [NeZero p], Nat.Prime p → 5 ≤ p → p ≤ 257 →
      ∃ (k : ℕ) (r : ℝ), 1 ≤ k ∧ k ≤ 6 ∧ 0 < r ∧ r ≤ (99 : ℝ) / 100 ∧
        ∀ (μ : ZMod p → ℝ), (∀ x : ZMod p, 0 ≤ μ x) → (∑ x, μ x = 1) →
          (∀ t : ℕ,
            chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ ∧
            tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) ∧
            klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ) ∧
          Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0)) :=
  ⟨all_primes_le_251_kmin5_chiSq_tv_kl_contraction,
   ⟨syr_prime_257_k6_chiSq_tv_kl_contraction.1, syr_prime_257_k6_chiSq_tv_kl_contraction.2.1⟩,
   all_primes_le_257_chiSq_tv_kl_contraction⟩

end CompleteKMinFiveAndOpeningKMinSixPrimeTierAllPrimesLe257
end
