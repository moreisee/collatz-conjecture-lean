import Collatz.Basic
import Collatz.Core
import Collatz.CycleBounds
import Collatz.BoundedCheck
import Collatz.Terras
import Collatz.FareyCycles
import Collatz.SturmianCycles
import Collatz.MinimalCounterexample
import Collatz.SieveCert
import Collatz.Density
import Collatz.Barriers
import Collatz.FastBoundedCheck
import Collatz.TwoAdic
import Collatz.Steiner
import Collatz.MCycles
import Collatz.TagSystem
import Collatz.DeepCycleBound
import Collatz.CounterexampleMaps
import Collatz.LogDensity
import Collatz.NearSturmianCycles
import Collatz.ZeroEstimate
import Collatz.Log23CF
import Collatz.RealInterpDet
import Collatz.LinearFormLog
import Collatz.MCycleFiniteness
import Collatz.TaoReduction
import Collatz.DeepMCycles
import Collatz.TaoFourier
import Collatz.TaoSection2
import Collatz.TaoProp114
import Collatz.TaoProp117
import Collatz.TaoProp108
import Collatz.TaoLemma42
import Collatz.TaoTheorem11
import Collatz.StoppingTimeEquality
import Collatz.KrasikovLagarias
import Collatz.KrasikovCert

/-!
# Independent Soundness & Axiom Verification Audit

This file is owned by the independent verifier. It checks:
1. Definitional identity of `collatzStep`, `collatzIter`, `ReachesOne`, and `CollatzConjecture`
   with the canonical mathematical statements (verified by `rfl`, zero axioms).
2. Explicit type signatures and concrete sanity checks across all modules.
3. `#print axioms` for every main definition and theorem to ensure only standard Lean axioms
   (`propext`, `Classical.choice`, `Quot.sound`) are ever used (no `sorryAx`, no `Lean.ofReduceBool`,
   no custom axioms).
-/

namespace CollatzAudit

/-! ## 1. Canonical Statement Audit (Definitional Equality) -/

theorem canonical_collatzStep :
    collatzStep = fun n : ℕ => if n % 2 = 0 then n / 2 else 3 * n + 1 :=
  rfl

theorem canonical_collatzIter :
    collatzIter = fun k n : ℕ => (collatzStep^[k]) n :=
  rfl

theorem canonical_ReachesOne :
    ReachesOne = fun n : ℕ =>
      ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1 :=
  rfl

theorem canonical_CollatzConjecture :
    CollatzConjecture =
      ∀ n : ℕ, 0 < n →
        ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1 :=
  rfl

theorem canonical_compStep :
    compStep = fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 :=
  rfl

/-! ## 2. Concrete Sanity Checks -/

example : collatzStep 1 = 4 := rfl
example : collatzStep 4 = 2 := rfl
example : collatzStep 2 = 1 := rfl
example : collatzStep 3 = 10 := rfl
example : collatzStep 6 = 3 := rfl
example : collatzIter 7 3 = 1 := rfl
example : syracuseVal 1 = 2 := rfl
example : syracuseStep 1 = 1 := rfl
example : syracuseVal 3 = 1 := rfl
example : syracuseStep 3 = 5 := rfl
example : syracuseVal 5 = 4 := rfl
example : syracuseStep 5 = 1 := rfl
example : syracuseIter 2 3 = 1 := rfl
example : compStep 3 = 5 := rfl
example : compStep 5 = 8 := rfl
example : compOddCount 2 3 = 2 := rfl
example : compConst 2 3 = 5 := rfl
example : syracuseExpSum 2 3 = 5 := rfl
example : syracuseNum 2 3 = 5 := rfl

/-! ## 3. Signature Confirmation for `Collatz.Basic` Theorems -/

example : CollatzConjecture ↔ SyracuseConjecture :=
  collatzConjecture_iff_syracuseConjecture

example : ∀ n : ℕ, 2 ^ twoVal n * stripTwos n = n :=
  twoVal_mul_stripTwos

example : ∀ n : ℕ, twoVal n = n.factorization 2 :=
  twoVal_eq_factorization

example : ∀ n : ℕ, syracuseVal n = (3 * n + 1).factorization 2 :=
  syracuseVal_eq_factorization

example : ∀ n : ℕ, 2 ^ syracuseVal n * syracuseStep n = 3 * n + 1 :=
  syracuseVal_mul_syracuseStep

example : ∀ {n : ℕ}, 0 < n → (ReachesOne n ↔ SyracuseReachesOne (stripTwos n)) :=
  fun hn => reachesOne_iff_syracuseReachesOne_stripTwos hn

example : ∀ {n : ℕ}, n % 2 = 1 → (ReachesOne n ↔ SyracuseReachesOne n) :=
  fun hodd => reachesOne_iff_syracuseReachesOne hodd

/-! ## 4. Signature Confirmation for `Collatz.Core` Theorems -/

example : (∀ n, 1 < n → ∃ k, collatzIter k n < n) → CollatzConjecture :=
  collatz_of_drop

example : (∀ n, 1 < n → Odd n → ∃ k, syracuseIter k n < n) → CollatzConjecture :=
  syracuse_of_drop

example : ¬ CollatzConjecture →
    ∃ n : ℕ, 1 < n ∧ n % 2 = 1 ∧ ¬ ReachesOne n ∧
      (∀ m, 0 < m → m < n → ReachesOne m) ∧
      (∀ k, n ≤ collatzIter k n) :=
  exists_minimal_counterexample

example : CollatzConjecture ↔
    (∀ n, 0 < n → IsBoundedOrbit n) ∧ (∀ n, 0 < n → IsPeriodic n → ReachesOne n) :=
  collatzConjecture_iff_bounded_and_periodic

example : CollatzConjecture ↔
    (∀ n, Odd n → SyracuseBoundedOrbit n) ∧ (∀ n, Odd n → SyracusePeriodic n → n = 1) :=
  collatzConjecture_iff_syracuse_bounded_and_unique_cycle

example : CollatzConjecture ↔ CompConjecture :=
  collatzConjecture_iff_compConjecture

example : ∀ k n : ℕ, 2 ^ k * (compStep^[k] n) = 3 ^ compOddCount k n * n + compConst k n :=
  comp_affine

example : ∀ k n q : ℕ,
    (compStep^[k]) (n + 2 ^ k * q) = (compStep^[k]) n + 3 ^ compOddCount k n * q :=
  compIter_add_pow_two

example : ∀ k n : ℕ,
    2 ^ syracuseExpSum k n * syracuseIter k n = 3 ^ k * n + syracuseNum k n :=
  syracuse_affine

example : ∀ {k n : ℕ}, 0 < n → Odd n → 0 < k → syracuseIter k n = n →
    3 ^ k < 2 ^ syracuseExpSum k n ∧
      n * (2 ^ syracuseExpSum k n - 3 ^ k) = syracuseNum k n :=
  fun hn hodd hk hcyc => syracuse_cycle_equation hn hodd hk hcyc

/-! ## 5. Signature Confirmation for `Collatz.CycleBounds` & `Collatz.BoundedCheck` -/

example : ∀ {k n : ℕ}, syracuseIter k n = n →
    2 ^ syracuseExpSum k n * (∏ j ∈ Finset.range k, syracuseIter j n) =
      ∏ j ∈ Finset.range k, (3 * syracuseIter j n + 1) :=
  fun hcyc => syracuse_cycle_prod hcyc

example : ∀ {k m : ℕ}, 1 < m → Odd m → 0 < k →
    syracuseIter k m = m → (∀ j, m ≤ syracuseIter j m) →
    2 ^ syracuseExpSum k m * m ^ k < (3 * m + 1) ^ k :=
  fun hm hodd hk hcyc hmin => syracuse_cycle_min_lt hm hodd hk hcyc hmin

example : ∀ {k n : ℕ}, 0 < n → Odd n → 0 < k → k ≤ 5 →
    syracuseIter k n = n → n = 1 :=
  fun hn hodd hk hk5 hcyc => no_nontrivial_syracuse_cycle_le_five hn hodd hk hk5 hcyc

example : ∀ fuel N, checkAllBelow fuel N = true → ∀ n, 0 < n → n ≤ N → ReachesOne n :=
  checkAllBelow_sound

example : ∀ n, 0 < n → n ≤ 25000 → ReachesOne n :=
  reachesOne_le_25000

example : ∀ {n : ℕ}, Odd n → n ≤ 25000 → SyracusePeriodic n → n = 1 :=
  fun hodd hle hper => syracuse_no_nontrivial_cycle_le_25000 hodd hle hper

/-! ## 6. Axiom Audit (`Collatz.Basic`) -/

#print axioms canonical_collatzStep
#print axioms canonical_collatzIter
#print axioms canonical_ReachesOne
#print axioms canonical_CollatzConjecture
#print axioms canonical_compStep
#print axioms collatzStep
#print axioms collatzIter
#print axioms ReachesOne
#print axioms CollatzConjecture
#print axioms SyracuseConjecture
#print axioms twoVal_mul_stripTwos
#print axioms stripTwos_eq_div
#print axioms twoVal_eq_factorization
#print axioms syracuseVal_eq_factorization
#print axioms syracuseVal_mul_syracuseStep
#print axioms syracuseStep_eq_div
#print axioms collatzIter_twoVal
#print axioms collatzIter_syracuseStep
#print axioms collatzIter_syracuseCollatzSteps
#print axioms reachesOne_iff_syracuseReachesOne_stripTwos
#print axioms reachesOne_iff_syracuseReachesOne
#print axioms collatzConjecture_iff_syracuseConjecture

/-! ## 7. Axiom Audit (`Collatz.Core`) -/

#print axioms collatz_of_drop
#print axioms syracuse_of_drop
#print axioms exists_minimal_counterexample
#print axioms eventually_periodic_of_bounded
#print axioms isEventuallyPeriodic_of_isBoundedOrbit
#print axioms syracuseEventuallyPeriodic_of_syracuseBoundedOrbit
#print axioms isPeriodic_reachesOne_iff
#print axioms syracusePeriodic_reachesOne_iff
#print axioms collatzConjecture_iff_bounded_and_periodic
#print axioms syracuseConjecture_iff_bounded_and_unique_cycle
#print axioms collatzConjecture_iff_syracuse_bounded_and_unique_cycle
#print axioms collatzIter_compIter
#print axioms reachesOne_iff_compReachesOne
#print axioms collatzConjecture_iff_compConjecture
#print axioms comp_affine
#print axioms compOddCount_add_pow_two
#print axioms compConst_add_pow_two
#print axioms compIter_add_pow_two
#print axioms compOddCount_mod
#print axioms compConst_mod
#print axioms syracuseExpSum_eq_sum
#print axioms syracuseNum_eq_sum
#print axioms syracuseExpSum_ge_of_odd
#print axioms syracuseExpSum_strictMono_of_odd
#print axioms syracuse_affine
#print axioms syracuse_cycle_pow_lt
#print axioms syracuse_cycle_eq
#print axioms syracuse_cycle_equation
#print axioms syracuse_cycle_dvd

/-! ## 8. Axiom Audit (`Collatz.CycleBounds`) -/

#print axioms syracuseStep_not_dvd_three
#print axioms syracuse_cycle_rot_period
#print axioms syracuseIter_mod_period
#print axioms syracuse_cycle_rot_expSum
#print axioms syracuse_cycle_not_dvd_three
#print axioms syracuse_cycle_mod_six
#print axioms syracuse_cycle_coprime_six
#print axioms syracuse_cycle_exists_min
#print axioms syracuse_cycle_prod
#print axioms syracuseStep_eq_self_iff
#print axioms syracuse_cycle_min_le
#print axioms syracuse_cycle_min_lt
#print axioms no_nontrivial_syracuse_cycle_k1
#print axioms no_nontrivial_syracuse_cycle_k2
#print axioms no_nontrivial_syracuse_cycle_k3
#print axioms no_nontrivial_syracuse_cycle_k4
#print axioms no_nontrivial_syracuse_cycle_k5
#print axioms no_nontrivial_syracuse_cycle_le_four
#print axioms no_nontrivial_syracuse_cycle_le_five

/-! ## 9. Axiom Audit (`Collatz.BoundedCheck`) -/

#print axioms compStepFast_eq
#print axioms reachesBelowFuel_sound
#print axioms reachesOneFuel_sound
#print axioms reachesOne_of_reachesOneFuel
#print axioms compIter_drop_even
#print axioms compIter_drop_mod4_eq1
#print axioms compIter_drop_mod16_eq3
#print axioms compIter_drop_mod32_eq11
#print axioms compIter_drop_mod32_eq23
#print axioms checkAllBelow_sound
#print axioms reachesOne_le_25000
#print axioms reachesOne_le_10000
#print axioms syracuse_no_nontrivial_cycle_le_25000

/-! ## 10. Signature Confirmation & Axiom Audit (`Collatz.Terras`) -/

example (k : ℕ) : Function.Bijective (fun r : Fin (2 ^ k) => compParityVec k r.1) :=
  compParityVec_bijective k

example (k m : ℕ) :
    ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => compOddCount k r.1 = m)).card =
      Nat.choose k m :=
  card_compOddCount_eq k m

example (k : ℕ) (hk : 0 < k) :
    k * ((Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun r => 2 ^ k ≤ 3 ^ compOddCount k r.1)).card ≤ 16 * 2 ^ k :=
  card_non_coeff_stopping k hk

section TerrasSignatureCheck
open scoped Classical

example :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ t > 0, collatzIter t n < n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) :=
  terras_stopping_time_density_tendsto_one

example :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.Icc 1 N).filter NoFiniteDrop).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) :=
  terras_noFiniteDrop_density_tendsto_zero

end TerrasSignatureCheck

#print axioms compParityVec_add_pow_two
#print axioms compParityVec_mod
#print axioms compParityVec_bijective
#print axioms compOddCount_eq_card_true
#print axioms card_compOddCount_eq
#print axioms sum_sq_sub_choose
#print axioms pow_three_lt_pow_two_of_eight_mul_le
#print axioms card_non_coeff_stopping
#print axioms compIter_lt_of_coeff_stopping
#print axioms hasFiniteDrop_of_coeff_stopping
#print axioms card_exceptional_le
#print axioms terras_exceptional_density_lt
#print axioms terras_exceptional_density_tendsto_zero
#print axioms terras_noFiniteDrop_density_tendsto_zero
#print axioms terras_stopping_time_density_tendsto_one

/-! ## 11. Signature Confirmation & Axiom Audit (`Collatz.FareyCycles`) -/

example : ∀ {n k : ℕ}, 1 < n → Odd n → 0 < k → syracuseIter k n = n →
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 200 + b * 53 ∧ syracuseExpSum k n = a * 317 + b * 84) ∧
      253 ≤ k ∧ 401 ≤ syracuseExpSum k n ∧ 654 ≤ syracuseCollatzSteps k n :=
  fun hn hodd hk hcyc => nontrivial_cycle_length_ge_253 hn hodd hk hcyc

example : ∀ {n k : ℕ}, 0 < n → Odd n → 0 < k → k < 253 →
    syracuseIter k n = n → n = 1 :=
  fun hn hodd hk hlt hcyc => no_nontrivial_syracuse_cycle_lt_253 hn hodd hk hlt hcyc

example : (∀ x, 0 < x → x < 99781 → ReachesOne x) →
    ∀ {n k : ℕ}, 1 < n → Odd n → 0 < k → syracuseIter k n = n →
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 306 + b * 665 ∧ syracuseExpSum k n = a * 485 + b * 1054) ∧
      971 ≤ k ∧ 1539 ≤ syracuseExpSum k n ∧ 2510 ≤ syracuseCollatzSteps k n :=
  fun hver {_ _} hn hodd hk hcyc => farey_971_of_reachesOne_le_99781 hver hn hodd hk hcyc

#print axioms nat_bernoulli_sub
#print axioms syracuse_cycle_bernoulli_bound
#print axioms syracuse_cycle_bernoulli_of_cycle
#print axioms syracuseExpSum_succ_left
#print axioms syracuseCollatzSteps_eq_expSum_add
#print axioms farey_sandwich_abstract
#print axioms farey_sandwich_syracuse_cycle
#print axioms nontrivial_cycle_length_ge_253
#print axioms no_nontrivial_syracuse_cycle_lt_253
#print axioms farey_971_of_reachesOne_le_99781

/-! ## 12. Signature Confirmation & Axiom Audit (`Collatz.SturmianCycles`) -/

example : ∀ {s r : ℕ}, 0 < r → 2 ^ s = 3 ^ r + 1 → s = 2 ∧ r = 1 :=
  fun hr h => two_pow_sub_three_pow_eq_one hr h

example : ∀ {k S : ℕ} {A : ℕ → ℕ}, 0 < k → 3 ^ k < 2 ^ S → Nat.Coprime S k →
    (∀ i < k, ∀ j < k, cycleDelta k S A i - cycleDelta k S A j ≤ (k : ℤ) - 1) →
    Nat.Coprime (cycleSum k A) (2 ^ S - 3 ^ k) :=
  fun hk hpow hcop hbal => sturmian_coprime hk hpow hcop hbal

example : ∀ {n k : ℕ}, 0 < n → Odd n → 0 < k → syracuseIter k n = n →
    (∀ i < k, ∀ j < k,
      cycleDelta k (syracuseExpSum k n) (fun j => syracuseExpSum j n) i -
      cycleDelta k (syracuseExpSum k n) (fun j => syracuseExpSum j n) j ≤ (k : ℤ) - 1) →
    n = 1 :=
  fun hn hodd hk hcyc hbal => no_nontrivial_sturmian_cycle hn hodd hk hcyc hbal

example : ∀ {n k nmin nmax : ℕ}, 0 < n → Odd n → 0 < k → syracuseIter k n = n →
    0 < nmin → nmin ≤ nmax →
    (∀ j < k, nmin ≤ syracuseIter j n ∧ syracuseIter j n ≤ nmax) →
    nmax ^ k * ((3 * nmin + 1) * nmax) ^ (k ^ 2 / 4) <
      2 ^ k * nmin ^ k * ((3 * nmax + 1) * nmin) ^ (k ^ 2 / 4) →
    n = 1 :=
  fun hn hodd hk hcyc hmp hle hb hamp => no_low_amplitude_cycle hn hodd hk hcyc hmp hle hb hamp

#print axioms two_pow_sub_three_pow_eq_one
#print axioms sturmian_coprime
#print axioms no_nontrivial_sturmian_cycle
#print axioms no_low_amplitude_cycle

/-! ## 13. Signature Confirmation & Axiom Audit (`Collatz.MinimalCounterexample`) -/

example : ¬ CollatzConjecture → ∃ n : ℕ, MinimalCounterexample n :=
  exists_minimalCounterexample

example : ∀ {n : ℕ}, MinimalCounterexample n →
    n % 36 = 3 ∨ n % 36 = 7 ∨ n % 36 = 15 ∨ n % 36 = 19 ∨ n % 36 = 27 :=
  fun h => h.mod_36_cases

example : ∀ m q : ℕ, 1 ≤ m → 1 ≤ q → 3 ^ m * q % 4 = 1 →
    compIter (m + 2) (2 ^ m * q - 1) = compIter (m + 1) (2 ^ (m - 1) * q - 1) :=
  compIter_trailing_ones_coalesce

example : ∀ {n m q : ℕ}, MinimalCounterexample n → n + 1 = 2 ^ m * q → q % 2 = 1 →
    2 ≤ m ∧ 3 ^ m * q % 4 = 3 :=
  fun h hd hq => h.trailing_ones_mod_four hd hq

example : ∀ {n j r u : ℕ}, MinimalCounterexample n → compIter j n < 2 * n + 1 →
    compIter j n + 1 = 2 ^ r * u → 1 ≤ r → u % 2 = 1 → 3 ^ r * u % 4 = 3 :=
  fun h hb hd hr hu => h.band_lock_in hb hd hr hu

example : ∀ {n j : ℕ}, MinimalCounterexample n → compIter j n % 8 = 5 → 4 * n < compIter j n :=
  fun h h5 => h.mod_eight_five_gt_four_mul h5

example : ∀ k : ℕ, ∀ w : List Bool, wordOddCount w ≤ k →
    2 ^ k ≤ 2 ^ w.length * 3 ^ (k - wordOddCount w) :=
  pure_mod_pow_two_coalesce_barrier

#print axioms exists_minimalCounterexample
#print axioms reachesOne_iff_reachesOne_collatzStep
#print axioms reachesOne_iff_reachesOne_compIter
#print axioms MinimalCounterexample.no_coalesce
#print axioms MinimalCounterexample.no_drop
#print axioms MinimalCounterexample.mod_four
#print axioms MinimalCounterexample.mod_three_ne_two
#print axioms MinimalCounterexample.mod_nine_ne_four
#print axioms MinimalCounterexample.mod_nine_cases
#print axioms MinimalCounterexample.mod_36_cases
#print axioms compIter_pow_two_sub_one
#print axioms compIter_pow_two_sub_one_gt
#print axioms compIter_trailing_ones_coalesce
#print axioms MinimalCounterexample.trailing_ones_mod_four
#print axioms MinimalCounterexample.band_lock_in
#print axioms MinimalCounterexample.mod_eight_five_gt_four_mul
#print axioms compIter_eq_of_word_eq
#print axioms coalesce_of_word_eq
#print axioms MinimalCounterexample.no_word_coalesce
#print axioms pure_mod_pow_two_coalesce_barrier

/-! ## 14. Signature Confirmation & Axiom Audit (`Collatz.SieveCert`) -/

example : ∃ S : Finset (Fin 256), S.card = 16 ∧
    ∀ n, MinimalCounterexample n → ⟨n % 256, Nat.mod_lt n (by decide)⟩ ∈ S :=
  minimalCounterexample_mod_256

example : ∃ T : Finset (Fin 2304), T.card = 80 ∧
    ∀ n, MinimalCounterexample n → ⟨n % 2304, Nat.mod_lt n (by decide)⟩ ∈ T :=
  minimalCounterexample_mod_2304

example : ∃ S : Finset (Fin 4096), S.card = 144 ∧
    ∀ n, MinimalCounterexample n → ⟨n % 4096, Nat.mod_lt n (by decide)⟩ ∈ S :=
  minimalCounterexample_mod_4096

example : ∃ T : Finset (Fin 36864), T.card = 720 ∧
    ∀ n, MinimalCounterexample n → ⟨n % 36864, Nat.mod_lt n (by decide)⟩ ∈ T :=
  minimalCounterexample_mod_36864

example : ∃ S : Finset (Fin 16384), S.card = 436 ∧
    ∀ n, MinimalCounterexample n → ⟨n % 16384, Nat.mod_lt n (by decide)⟩ ∈ S :=
  minimalCounterexample_mod_16384

example : ∃ T : Finset (Fin 147456), T.card = 2180 ∧
    ∀ n, MinimalCounterexample n → ⟨n % 147456, Nat.mod_lt n (by decide)⟩ ∈ T :=
  minimalCounterexample_mod_147456

#print axioms SieveTree.sound
#print axioms SieveTree.survivingResidues_nodup
#print axioms SieveTree.minimalCounterexample_finset
#print axioms minimalCounterexample_crt_mod_card
#print axioms sieveTreeK8_check
#print axioms minimalCounterexample_mod_256
#print axioms minimalCounterexample_mod_2304
#print axioms sieveTreeK12_check
#print axioms minimalCounterexample_mod_4096
#print axioms minimalCounterexample_mod_36864
#print axioms sieveTreeK14_check
#print axioms minimalCounterexample_mod_16384
#print axioms minimalCounterexample_mod_147456

/-! ## 15. Signature Confirmation & Axiom Audit (`Collatz.Density`) -/

example : ∀ k n L : ℕ, (∀ i < k, L ≤ compIter i n) →
    2 ^ k * L ^ compOddCount k n * compIter k n ≤ (3 * L + 1) ^ compOddCount k n * n :=
  comp_telescoping_bound

section DensitySignatureCheck
open scoped Classical

example : ∀ p q : ℕ, 0 < p → 0 < q → 3 ^ q < 4 ^ p →
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ k, (compIter k n) ^ q < n ^ p)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) :=
  korec_density_tendsto_one

example :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ k, (compIter k n) ^ 5 < n ^ 4)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) :=
  korec_four_fifths_tendsto_one

example : ∀ C : ℕ, 0 < C →
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ k, C * compIter k n < n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) :=
  terras_arbitrary_contraction_tendsto_one

end DensitySignatureCheck

#print axioms compOddCount_succ_right
#print axioms comp_telescoping_bound
#print axioms card_bad_residues_le
#print axioms card_filter_mod_le
#print axioms bernoulli_nat_aux
#print axioms three_mul_add_one_pow_le
#print axioms exists_pow_gt_mul_pow
#print axioms exists_pow_two_ge_add_one_pow
#print axioms hasNatDensityOne_iff_tendsto_one
#print axioms hasNatDensityOne_mono
#print axioms korec_density_one
#print axioms korec_density_tendsto_one
#print axioms korec_four_fifths_density_one
#print axioms korec_four_fifths_tendsto_one
#print axioms terras_arbitrary_contraction_density_one
#print axioms terras_arbitrary_contraction_tendsto_one

/-! ## 16. Signature Confirmation & Axiom Audit (`Collatz.Barriers`) -/

example : ∀ k : ℕ, compOddCount k (2 ^ k - 1) = k :=
  compOddCount_pow_two_sub_one

example : ∀ k : ℕ, compIter k (2 ^ k - 1) = 3 ^ k - 1 :=
  compIter_pow_two_sub_one_eq

example : ∀ k : ℕ, ∀ j ≤ k, 2 ^ k - 1 ≤ compIter j (2 ^ k - 1) :=
  fixed_horizon_barrier_self

example : ∀ {α : Type*} [LinearOrder α] (F : ℕ → ℕ → α) (M s N₀ : ℕ),
    0 < M → 0 < s → (∀ r x y, x < y → F x r < F y r) →
    ¬ (∀ n ≥ N₀, F (compIter s n) (compIter s n % M) < F n (n % M)) :=
  fun F M s N₀ hM hs hstrict => no_periodic_lyapunov_fn F M s N₀ hM hs hstrict

example : ∀ {k S : ℕ} (hk : 0 < k) (A : Fin k → ℕ),
    A ⟨0, hk⟩ = 0 → StrictMono A → (∀ i, A i < S) → 2 ^ S ≠ 3 ^ k →
    ratCycleOrbit hk S A 0 = (ratCycleSum k A : ℚ) / ((2 : ℚ) ^ S - (3 : ℚ) ^ k) ∧
    ratCycleOrbit hk S A k = ratCycleOrbit hk S A 0 ∧
    (∀ m : ℕ, 0 < rotStepExp hk S A m ∧
      (2 : ℚ) ^ rotStepExp hk S A m * ratCycleOrbit hk S A (m + 1) =
        3 * ratCycleOrbit hk S A m + 1) ∧
    (∀ m : ℕ, Nat.Coprime (ratCycleOrbit hk S A m).den 6 ∧
      Nat.Coprime (ratCycleOrbit hk S A m).num.natAbs 6) :=
  fun hk A hA0 hmono hS hne => local_rational_cycle_completeness hk A hA0 hmono hS hne

#print axioms compIter_pow_two_mul_sub_one
#print axioms compOddCount_pow_two_sub_one
#print axioms compIter_pow_two_sub_one_eq
#print axioms fixed_horizon_barrier_self
#print axioms fixed_horizon_barrier
#print axioms exists_mod_congruent_increasing_chain
#print axioms no_periodic_monotone_lyapunov
#print axioms no_periodic_lyapunov_fn
#print axioms ratCycleSum_rot_shift_int
#print axioms ratCycleSum_coprime_six
#print axioms local_rational_cycle_completeness

/-! ## 17. Signature Confirmation & Axiom Audit (`Collatz.FastBoundedCheck`) -/

example : ∀ n, 0 < n → n ≤ 393216 → ReachesOne n :=
  reachesOne_le_393216

example : ∀ n, 0 < n → n ≤ 100000 → ReachesOne n :=
  reachesOne_le_100000

example : ∀ {n : ℕ}, Odd n → n ≤ 393216 → SyracusePeriodic n → n = 1 :=
  fun hodd hle hper => syracuse_no_nontrivial_cycle_le_393216 hodd hle hper

example : ∀ {n k : ℕ}, 1 < n → Odd n → 0 < k → syracuseIter k n = n →
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 306 + b * 665 ∧ syracuseExpSum k n = a * 485 + b * 1054) ∧
      971 ≤ k ∧ 1539 ≤ syracuseExpSum k n ∧ 2510 ≤ syracuseCollatzSteps k n :=
  fun hn hodd hk hcyc => nontrivial_cycle_length_ge_971 hn hodd hk hcyc

example : ∀ {n k : ℕ}, 0 < n → Odd n → 0 < k → k < 971 → syracuseIter k n = n → n = 1 :=
  fun hn hodd hk hlt hcyc => no_nontrivial_syracuse_cycle_lt_971 hn hodd hk hlt hcyc

example : ∀ {n k : ℕ}, 1 < n → Odd n → 0 < k → syracuseIter k n = n →
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 971 + b * 665 ∧ syracuseExpSum k n = a * 1539 + b * 1054) ∧
      1636 ≤ k ∧ 2593 ≤ syracuseExpSum k n ∧ 4229 ≤ syracuseCollatzSteps k n :=
  fun hn hodd hk hcyc => nontrivial_cycle_length_ge_1636 hn hodd hk hcyc

example : ∀ {n k : ℕ}, 0 < n → Odd n → 0 < k → k < 1636 → syracuseIter k n = n → n = 1 :=
  fun hn hodd hk hlt hcyc => no_nontrivial_syracuse_cycle_lt_1636 hn hodd hk hlt hcyc

#print axioms advancePow2_sound
#print axioms not_minimalCounterexample_of_checkPow2Blocks
#print axioms reachesOne_lt_of_no_minimalCounterexample
#print axioms reachesOne_lt_393216
#print axioms reachesOne_le_393216
#print axioms reachesOne_le_100000
#print axioms syracuse_no_nontrivial_cycle_le_393216
#print axioms nontrivial_cycle_length_ge_971
#print axioms no_nontrivial_syracuse_cycle_lt_971
#print axioms nontrivial_cycle_length_ge_1636
#print axioms no_nontrivial_syracuse_cycle_lt_1636

/-! ## 18. Signature Confirmation & Axiom Audit (`Collatz.TwoAdic`) -/

example : ∀ k n : ℕ, (compStep2^[k]) (n : ℤ_[2]) = (compIter k n : ℤ_[2]) :=
  compStep2_iter_natCast

example : Isometry Phi :=
  isometry_Phi

example : Function.Bijective Phi :=
  Phi_bijective

example : ∀ x : ℤ_[2], Phi (compStep2 x) = shift2 (Phi x) :=
  Phi_compStep2

example : 3 * Phi 1 = -1 :=
  three_mul_Phi_one

example : CollatzConjecture ↔ ∀ n : ℕ, 0 < n → ∃ k : ℕ, (shift2^[k]) (Phi (n : ℤ_[2])) = Phi 1 :=
  collatzConjecture_iff_twoAdic

example : ∀ y : ℤ_[2], ∃ x₁ x₂ : ℤ_[2], x₁ ≠ x₂ ∧ ∀ x : ℤ_[2], compStep2 x = y ↔ x = x₁ ∨ x = x₂ :=
  compStep2_two_to_one

example : ∃ x₀ : ℤ_[2], ∀ m p : ℕ, 0 < p → (compStep2^[m + p]) x₀ ≠ (compStep2^[m]) x₀ :=
  exists_aperiodic_twoAdic_orbit

#print axioms compStep2_natCast
#print axioms compStep2_iter_natCast
#print axioms compStep2_congr_pow
#print axioms compStep2_iter_congr_pow
#print axioms Phi_dvd_iff
#print axioms norm_Phi_sub
#print axioms isometry_Phi
#print axioms Phi_Psi
#print axioms Psi_Phi
#print axioms Phi_bijective
#print axioms Phi_compStep2
#print axioms Phi_compStep2_iter
#print axioms three_mul_Phi_one
#print axioms reachesOne_iff_twoAdic
#print axioms collatzConjecture_iff_twoAdic
#print axioms isUnit_three_padic
#print axioms compStep2_two_to_one
#print axioms exists_aperiodic_twoAdic_orbit

/-! ## 19. Signature Confirmation & Axiom Audit (`Collatz.Steiner`) -/

example : ∀ {n₀ m ℓ : ℕ}, IsSteinerOneCycle n₀ m ℓ → Nat.Coprime m ℓ :=
  fun h => steiner_coprime h

example : ∀ {n₀ m ℓ c : ℕ}, IsSteinerOneCycle n₀ m ℓ → n₀ + 1 = 3 ^ c * 2 ^ m →
    n₀ = 1 ∧ m = 1 ∧ ℓ = 1 :=
  fun h hm => no_nontrivial_steiner_pow_three h hm

example : ∀ {n₀ m ℓ : ℕ}, IsSteinerOneCycle n₀ m ℓ → Nat.Prime (2 ^ ℓ - 1) → False :=
  fun h hp => no_steiner_mersenne_prime h hp

example : ∀ {n₀ m ℓ : ℕ}, IsSteinerOneCycle n₀ m ℓ → 2 ≤ m → 971 ≤ m :=
  fun h hm => steiner_m_ge_971 h hm

example : RhinLogBoundNat → ∀ {n₀ m ℓ : ℕ}, IsSteinerOneCycle n₀ m ℓ → n₀ = 1 ∧ m = 1 ∧ ℓ = 1 :=
  fun hR {_ _ _} h => steiner_theorem_of_rhin hR h

#print axioms isSteinerOneCycle_iff_comp
#print axioms steiner_equations
#print axioms steiner_coprime
#print axioms twoVal_three_pow_sub_one
#print axioms no_nontrivial_steiner_pow_three
#print axioms no_steiner_mersenne_prime
#print axioms steiner_m_ge_971
#print axioms rhinLogBoundNat_of_real
#print axioms steiner_theorem_of_rhin

/-! ## 20. Signature Confirmation & Axiom Audit (`Collatz.MCycles`) -/

example : ∀ {m : ℕ} (C : MCycle m), syracuseIter C.K (C.x ⟨0, C.hm⟩) = C.x ⟨0, C.hm⟩ :=
  fun C => C.syracuseIter_K

example : ∀ {m : ℕ} (C : MCycle m), 3 ^ C.K < 2 ^ C.S :=
  fun C => mCycle_pow_lt C

example : ∀ {m : ℕ} (C : MCycle m) (i₀ : Fin m),
    2 ^ (5 ^ (m - 1) * C.K) ≤ (C.x i₀ + 1) ^ (mCycleHeightExp m) :=
  fun C i₀ => mCycle_height_bound C i₀

example : RhinLogBoundNat → ∀ (C : MCycle 2), 1 < C.x ⟨0, C.hm⟩ → False :=
  no_nontrivial_twoCycle_of_rhin

example : RhinLogBoundNat → ∀ (C : MCycle 3), 1 < C.x ⟨0, C.hm⟩ → False :=
  no_nontrivial_threeCycle_of_rhin

example : RhinLogBoundNat → ∀ (C : MCycle 4), 1 < C.x ⟨0, C.hm⟩ → False :=
  no_nontrivial_fourCycle_of_rhin

example : RhinLogBoundNat → ∀ (C : MCycle 5), 1 < C.x ⟨0, C.hm⟩ → False :=
  no_nontrivial_fiveCycle_of_rhin

example : RhinLogBoundNat → ∀ (C : MCycle 6), 1 < C.x ⟨0, C.hm⟩ → False :=
  no_nontrivial_sixCycle_of_rhin

#print axioms MCycle.syracuseIter_block
#print axioms MCycle.syracuseIter_K
#print axioms mCycle_K_ge_253
#print axioms mCycle_K_ge_1636
#print axioms mCycle_pow_lt
#print axioms mCycle_product_bound
#print axioms mCycle_chain_step
#print axioms mCycle_height_bound
#print axioms twoCycle_height_bound
#print axioms threeCycle_height_bound
#print axioms fourCycle_height_bound
#print axioms fiveCycle_height_bound
#print axioms sixCycle_height_bound
#print axioms mCycle_farey_step
#print axioms twoCycle_K_ge_971
#print axioms threeCycle_K_ge_971
#print axioms fourCycle_K_ge_1636
#print axioms fiveCycle_K_ge_2966
#print axioms sixCycle_K_ge_4961
#print axioms mCycle_xmin_le_of_rhin
#print axioms no_nontrivial_twoCycle_of_rhin
#print axioms no_nontrivial_threeCycle_of_rhin
#print axioms no_nontrivial_fourCycle_of_rhin
#print axioms no_nontrivial_fiveCycle_of_rhin
#print axioms no_nontrivial_sixCycle_of_rhin

/-! ## 21. Signature Confirmation & Axiom Audit (`Collatz.TagSystem`) -/

example : tagStep [.a, .a, .a] = some [.a, .b, .c] := rfl
example : tagStep [.a] = none := rfl

example : ∀ n : ℕ, 0 < n → (ReachesOne n ↔ TagHalts (List.replicate n TagSym.a)) :=
  reachesOne_iff_tagHalts

example : CollatzConjecture ↔ ∀ n : ℕ, 0 < n → TagHalts (List.replicate n TagSym.a) :=
  collatzConjecture_iff_tagHalts

#print axioms tagStep_eq_none_iff
#print axioms tagRun_add
#print axioms tagRun_intermediate_length_ge_two
#print axioms tagHalts_iff_exists_short
#print axioms tagRun_even
#print axioms tagRun_odd
#print axioms tagRun_compStep
#print axioms tagRun_compIter_exact
#print axioms compReachesOne_iff_tagHalts
#print axioms reachesOne_iff_tagHalts
#print axioms collatzConjecture_iff_tagHalts
#print axioms tagRun_reaches_singleton_a_of_reachesOne

/-! ## 22. Signature Confirmation & Axiom Audit (`Collatz.DeepCycleBound`) -/

example : ∀ q : ℕ, compIter 6 (64 * q + 7) = 81 * q + 10 :=
  compIter_six_64q_add_7

example : ∀ {n : ℕ}, MinimalCounterexample n → n % 81 ≠ 10 :=
  fun h => h.mod_81_ne_ten

example : ∃ S : Finset (Fin 65536), S.card = 1363 ∧
    ∀ n, MinimalCounterexample n → ⟨n % 65536, Nat.mod_lt n (by decide)⟩ ∈ S :=
  minimalCounterexample_mod_65536

example : ∃ T : Finset (Fin 5308416), T.card = 59972 ∧
    ∀ n, MinimalCounterexample n → ⟨n % 5308416, Nat.mod_lt n (by decide)⟩ ∈ T :=
  minimalCounterexample_mod_5308416

example : ∀ n, 0 < n → n ≤ 917504 → ReachesOne n :=
  reachesOne_le_917504

example : ∀ {n : ℕ}, Odd n → n ≤ 917504 → SyracusePeriodic n → n = 1 :=
  fun hodd hle hper => syracuse_no_nontrivial_cycle_le_917504 hodd hle hper

example : ∀ {n k : ℕ}, 1 < n → Odd n → 0 < k → syracuseIter k n = n →
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 1636 + b * 665 ∧ syracuseExpSum k n = a * 2593 + b * 1054) ∧
      2301 ≤ k ∧ 3647 ≤ syracuseExpSum k n ∧ 5948 ≤ syracuseCollatzSteps k n :=
  fun hn hodd hk hcyc => nontrivial_cycle_length_ge_2301 hn hodd hk hcyc

example : ∀ {n k : ℕ}, 1 < n → Odd n → 0 < k → syracuseIter k n = n →
    (∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
        k = a * 2301 + b * 665 ∧ syracuseExpSum k n = a * 3647 + b * 1054) ∧
      2966 ≤ k ∧ 4701 ≤ syracuseExpSum k n ∧ 7667 ≤ syracuseCollatzSteps k n :=
  fun hn hodd hk hcyc => nontrivial_cycle_length_ge_2966 hn hodd hk hcyc

example : ∀ {n k : ℕ}, 0 < n → Odd n → 0 < k → k < 2966 → syracuseIter k n = n → n = 1 :=
  fun hn hodd hk hlt hcyc => no_nontrivial_syracuse_cycle_lt_2966 hn hodd hk hlt hcyc

#print axioms compIter_six_64q_add_7
#print axioms MinimalCounterexample.mod_81_ne_ten
#print axioms minimalCounterexample_crt_mod81_card
#print axioms survivingResidues_length_eq_countSurvive
#print axioms sieveTreeK16_check
#print axioms sieveTreeK16_uniform
#print axioms sieveTreeK16_maxThreshold
#print axioms sieveTreeK16_countSurvive
#print axioms sieveTreeK16_surviving_length
#print axioms minimalCounterexample_mod_65536
#print axioms minimalCounterexample_mod_5308416
#print axioms not_minimalCounterexample_of_checkPow2BlocksMod81
#print axioms reachesOne_lt_917504
#print axioms reachesOne_le_917504
#print axioms syracuse_no_nontrivial_cycle_le_917504
#print axioms nontrivial_cycle_length_ge_2301
#print axioms no_nontrivial_syracuse_cycle_lt_2301
#print axioms nontrivial_cycle_length_ge_2966
#print axioms no_nontrivial_syracuse_cycle_lt_2966

/-! ## 23. Signature Confirmation & Axiom Audit (`Collatz.CounterexampleMaps`) -/

example : ∀ n : ℕ, compStepZ (n : ℤ) = (compStep n : ℤ) :=
  compStepZ_natCast

example : ∀ n : ℕ, compStepZ (-(n : ℤ)) = -(compStepMinus n : ℤ) :=
  compStepZ_neg_natCast

example : ¬ (∀ n : ℕ, 0 < n → ∃ k : ℕ, (compStepMinus^[k]) n = 1) :=
  collatzMinus_disproved

example : ¬ (∀ n : ℕ, 0 < n → ∃ k : ℕ, (collatzMinusStep^[k]) n = 1) :=
  collatzMinusStep_disproved

example : ∀ k n : ℕ,
    2 ^ k * compIterMinus k n + compMinusConst k n = 3 ^ compMinusOddCount k n * n :=
  compMinus_affine

example : ∀ k : ℕ, Function.Bijective (fun r : Fin (2 ^ k) => compMinusParityVec k r.1) :=
  compMinusParityVec_bijective

example : ∀ k : ℕ, 0 < k →
    k * ((Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun r => 2 ^ k ≤ 3 ^ compMinusOddCount k r.1)).card ≤ 16 * 2 ^ k :=
  card_non_coeff_stopping_minus

#print axioms compStepZ_natCast
#print axioms compIterZ_natCast
#print axioms iterate_mod_period
#print axioms compIterZ_mod_period
#print axioms compIterZ_zero_period
#print axioms compIterZ_one_period
#print axioms compIterZ_neg_one_period
#print axioms compIterZ_neg_five_period
#print axioms compIterZ_neg_seventeen_period
#print axioms integer_five_cycles_pairwise_disjoint
#print axioms compIterZ_zero_ne_one
#print axioms compIterZ_neg_one_ne_one
#print axioms compIterZ_neg_five_ne_one
#print axioms compIterZ_neg_seventeen_ne_one
#print axioms neg_seventeen_cycle_denom
#print axioms compStepZ_neg_natCast
#print axioms compIterZ_neg_natCast
#print axioms compIterMinus_five_ne_one
#print axioms compIterMinus_seventeen_ne_one
#print axioms collatzMinus_five_ne_one
#print axioms collatzMinus_seventeen_ne_one
#print axioms collatzMinus_disproved
#print axioms collatzMinusStep_disproved
#print axioms compMinus_affine
#print axioms compIterMinus_mod_law
#print axioms compIterMinus_add_pow_two
#print axioms compMinusParityVec_bijective
#print axioms card_filter_compMinusOddCount_eq
#print axioms card_compMinusOddCount_eq
#print axioms card_non_coeff_stopping_minus
#print axioms compIterMinus_lt_of_coeff_stopping
#print axioms threeNMinusOne_meta_barrier

/-! ## 24. Signature Confirmation & Axiom Audit (`Collatz.LogDensity`) -/

example : HasLogDensityOne HasFiniteDrop :=
  terras_stopping_time_logDensity_one

example : ∀ p q : ℕ, 0 < p → 0 < q → 3 ^ q < 4 ^ p →
    HasLogDensityOne (fun n => ∃ k, (compIter k n) ^ q < n ^ p) :=
  korec_logDensity_one

example : ∀ (A : ℕ → Prop) {c : ℕ}, 0 < c →
    (HasLogDensityZero A ↔ HasLogDensityZero (fun m => ∃ n, A n ∧ m = c * n)) :=
  fun A {_} hc => hasLogDensityZero_image_mul_iff A hc

example : ∀ (A : ℕ → Prop) {c : ℕ}, 0 < c →
    (HasLogDensityZero (fun n => A (c * n)) ↔ HasLogDensityZero (fun m => c ∣ m ∧ A m)) :=
  fun A {_} hc => hasLogDensityZero_preimage_mul_iff A hc

example : ∀ {A : ℕ → Prop}, HasLogDensityZero A → ∀ k : ℕ,
    HasLogDensityZero (fun n => A (syracuseIter k n)) :=
  fun hA k => hasLogDensityZero_syracuseIter_preimage hA k

example : rhoHalf < 1 :=
  rhoHalf_lt_one

example : ∀ k : ℕ,
    (∑ r : Fin (2 ^ k), Real.sqrt ((3 : ℝ) ^ compOddCount k r.1 / (2 : ℝ) ^ k)) / (2 : ℝ) ^ k =
      rhoHalf ^ k :=
  compOddCount_Lhalf_moment

example : ∀ k : ℕ,
    (((Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun r => 2 ^ k ≤ 3 ^ compOddCount k r.1)).card : ℝ) / (2 : ℝ) ^ k ≤
      rhoHalf ^ k :=
  card_non_coeff_stopping_exp_bound

example : ∀ m k : ℕ, m ≤ k → ∀ p : ZMod (3 ^ m) → ℝ,
    (∑ x : ZMod (3 ^ m), p x = 1) →
    ((syrMarkov m)^[k]) p = syrMeasure m :=
  syrMarkov_iter_eq_syrMeasure

example : syrMeasure 1 0 = 0 ∧ syrMeasure 1 1 = 1 / 3 ∧ syrMeasure 1 2 = 2 / 3 :=
  syrMeasure_one_eval

#print axioms harmonicSum_zero
#print axioms harmonicSum_one
#print axioms harmonicSum_succ
#print axioms harmonicSum_mono
#print axioms harmonicSum_pos
#print axioms harmonicSum_pow_two_ge
#print axioms harmonicSum_tendsto_atTop
#print axioms harmonicSum_mul_sub_le
#print axioms harmonicSum_mul_ratio_tendsto_one
#print axioms logWeight_nonneg
#print axioms logWeight_le_harmonicSum
#print axioms logWeight_add_compl
#print axioms logWeight_mono
#print axioms hasLogDensityZero_mono
#print axioms hasLogDensityOne_iff_compl_zero
#print axioms hasLogDensityZero_of_eventually_le
#print axioms logWeight_eq_abel_sum
#print axioms hasLogDensityZero_of_hasNatDensityZero
#print axioms hasLogDensityOne_of_hasNatDensityOne
#print axioms terras_stopping_time_logDensity_one
#print axioms korec_logDensity_one
#print axioms korec_four_fifths_logDensity_one
#print axioms terras_arbitrary_contraction_logDensity_one
#print axioms hasLogDensityZero_image_mul_iff
#print axioms hasLogDensityZero_preimage_mul_iff
#print axioms hasLogDensityZero_preimage_mul
#print axioms hasLogDensityZero_affine_preimage
#print axioms hasLogDensityZero_compIter_preimage
#print axioms hasLogDensityOne_compIter_preimage
#print axioms hasLogDensityZero_collatzStep_preimage
#print axioms hasLogDensityZero_collatzIter_preimage
#print axioms hasLogDensityZero_syracuseStep_preimage
#print axioms hasLogDensityZero_syracuseIter_preimage
#print axioms hasLogDensityOne_syracuseIter_preimage
#print axioms rhoHalf_pos
#print axioms rhoHalf_lt_one
#print axioms compOddCount_Lhalf_moment
#print axioms card_non_coeff_stopping_exp_bound
#print axioms two_mul_inv2ModThreePow
#print axioms syrMod_realizes_syracuseStep
#print axioms syrWalkMod_realizes_syracuseIter
#print axioms syrWalkMod_sub
#print axioms syrWalkMod_indep_of_le_length
#print axioms geomWeight_nonneg
#print axioms sum_geomWeight
#print axioms syrKernel_nonneg
#print axioms sum_syrKernel
#print axioms syrKernel_add
#print axioms syrMarkov_iter_eq_sum_kernel
#print axioms syrKernel_eq_of_three_pow_mul_sub_eq_zero
#print axioms syrKernel_indep_of_le
#print axioms syrMarkov_sum_eq
#print axioms syrMarkov_iter_sum_eq
#print axioms syrMarkov_iter_eq_syrMeasure
#print axioms syrMeasure_nonneg
#print axioms syrMeasure_sum_eq_one
#print axioms syrMeasure_stationary
#print axioms syrMeasure_unique
#print axioms syrMeasure_zero_of_three_dvd
#print axioms syrMeasure_one_eval

/-! ## 25. Signature Confirmation & Axiom Audit (`Collatz.NearSturmianCycles`) -/

example : ∀ {n₀ m ℓ : ℕ}, IsSteinerOneCycle n₀ m ℓ → 2 ≤ m →
    IsMSpacedSturmianCycle n₀ m 1 ℓ 1 0 :=
  fun h hm => isMSpacedSturmianCycle_of_isSteinerOneCycle h hm

example : ∀ {k b m t d : ℕ}, 0 < k → 3 ^ k < 2 ^ (b * k + m * t) → Nat.Coprime t k →
    Nat.gcd (cycleSum k (mSpacedExp b m t d k)) (2 ^ (b * k + m * t) - 3 ^ k) ∣ (2 ^ m - 1) :=
  fun hk hpow hcop => mSpaced_gcd_dvd_mersenne hk hpow hcop

example : ∀ {n₀ k b m t d : ℕ}, IsMSpacedSturmianCycle n₀ k b m t d → m ≤ 8 → False :=
  fun hcyc hm8 => no_mSpaced_cycle_le_eight hcyc hm8

example : ∀ {n₀ k b m t d : ℕ}, IsMSpacedSturmianCycle n₀ k b m t d → 971 ≤ k :=
  fun hcyc => mSpaced_k_ge_971 hcyc

example : RhinLogBoundNat → ∀ {n₀ k b m t d : ℕ}, IsMSpacedSturmianCycle n₀ k b m t d → False :=
  fun hR {_ _ _ _ _ _} hcyc => no_mSpaced_cycle_of_rhin hR hcyc

example : ∀ {k₀ : ℕ}, SubexpLogBoundNat k₀ →
    ∀ {n₀ m ℓ : ℕ}, IsSteinerOneCycle n₀ m ℓ → 2 ≤ m → k₀ ≤ m → False :=
  fun {_} hSub {_ _ _} hcyc hm2 hmk₀ => no_large_steiner_of_subexp hSub hcyc hm2 hmk₀

example : ∀ {k b m t d r : ℕ}, 0 < k →
    ∀ (x : ℕ → ZMod (3 ^ r)), (∀ j, x (j + k) = x j) →
    (∀ i, (2 : ZMod (3 ^ r)) ^ (mSpacedExp b m t d k (i + 1) - mSpacedExp b m t d k i) * x (i + 1) =
      3 * x i + 1) →
    ((Finset.range k).image x).card ≤ r + 1 :=
  fun hk x hper hstep => mSpaced_sturmian_three_pow_card_le hk x hper hstep

#print axioms isMSpacedSturmianCycle_of_isSteinerOneCycle
#print axioms mSpaced_zmod_identity
#print axioms mSpaced_dvd_mersenne
#print axioms mSpaced_gcd_dvd_mersenne
#print axioms mSpaced_primitive_reduction
#print axioms two_pow_sub_three_pow_eq_seven
#print axioms two_pow_sub_three_pow_eq_five
#print axioms two_pow_sub_three_pow_ne_seventeen
#print axioms two_pow_sub_three_pow_ne_thirty_one
#print axioms two_pow_sub_three_pow_ne_eighty_five
#print axioms two_pow_sub_three_pow_ne_one_twenty_seven
#print axioms no_mSpaced_cycle_le_eight
#print axioms mSpaced_steiner_ineq
#print axioms exp_approx_ge_971
#print axioms mSpaced_k_ge_971
#print axioms no_mSpaced_cycle_of_rhin
#print axioms no_large_steiner_of_subexp
#print axioms no_large_mSpaced_cycle_of_subexp
#print axioms defect_telescoping_zmod
#print axioms interval_defect_zmod
#print axioms w1_coprimality_counterexample_8_13
#print axioms syracuse_ring_iter_eq
#print axioms syracuse_mod_three_pow_eq
#print axioms syracuse_nat_step_zmod
#print axioms bounded_halving_three_pow_card_le
#print axioms no_consec_ones_mod_nine
#print axioms sturmian_slope_mod_nine_avoid_neg_one
#print axioms sturmian_prefix_card_le
#print axioms mSpaced_sturmian_three_pow_card_le

/-! ## 26. Signature Confirmation & Axiom Audit (`Collatz.ZeroEstimate`) -/

example : ∀ (F G : Polynomial (Polynomial ℚ)),
    (bivarResultant F G).natDegree ≤ degX F * degY G + degY F * degX G :=
  natDegree_bivarResultant_le

example : ∀ {k S K L R S₀ R₁ R₂ S₁ S₂ : ℕ},
    2 ≤ k → 1 ≤ S → Nat.Coprime S k → 1 ≤ K → 1 ≤ L →
    R₁ + R₂ - 1 ≤ R → S₁ + S₂ - 1 ≤ S₀ →
    2 * K * L ≤ R₁ * S₁ → max L K ≤ R₂ * S₂ → S₁ ≤ k → S₂ ≤ k →
    ∃ sel : Fin (K * L) → Fin R × Fin S₀,
      Function.Injective sel ∧
      Matrix.det (fun i j : Fin (K * L) => schneiderMatrix k S K L R S₀ (sel i) j) ≠ 0 :=
  fun hk hS hcop hK hL hR hS₀ hg₁ hg₂ hS₁ hS₂ =>
    schneider_exists_nonzero_int_det hk hS hcop hK hL hR hS₀ hg₁ hg₂ hS₁ hS₂

example : ∀ {k S K L R S₀ R₁ R₂ S₁ S₂ : ℕ},
    2 ≤ k → 1 ≤ S → Nat.Coprime S k → 1 ≤ K → 1 ≤ L →
    R₁ + R₂ - 1 ≤ R → S₁ + S₂ - 1 ≤ S₀ →
    2 * K * L ≤ R₁ * S₁ → max L K ≤ R₂ * S₂ → S₁ ≤ k → S₂ ≤ k →
    ∃ sel : Fin (K * L) → Fin R × Fin S₀,
      Function.Injective sel ∧
      (1 : ℝ) ≤ |((Matrix.det (fun i j : Fin (K * L) =>
        schneiderMatrix k S K L R S₀ (sel i) j) : ℤ) : ℝ)| :=
  fun hk hS hcop hK hL hR hS₀ hg₁ hg₂ hS₁ hS₂ =>
    schneider_exists_real_det_ge_one hk hS hcop hK hL hR hS₀ hg₁ hg₂ hS₁ hS₂

#print axioms bivarEval_eq_eval₂
#print axioms bivarEval_zero
#print axioms bivarEval_one
#print axioms bivarEval_add
#print axioms bivarEval_mul
#print axioms bivarEval_C
#print axioms bivarEval_X
#print axioms bivarEval_pow
#print axioms coeff_natDegree_le_degX
#print axioms degX_le_iff
#print axioms degX_zero
#print axioms degX_one
#print axioms degX_C
#print axioms degX_X
#print axioms degX_add_le
#print axioms degX_sum_le
#print axioms degX_mul_le
#print axioms degX_mul
#print axioms degX_dvd_le
#print axioms degY_dvd_le
#print axioms degX_prod
#print axioms degY_prod
#print axioms isUnit_bivar_iff
#print axioms degX_or_degY_pos_of_not_isUnit
#print axioms bivarResultant_eval_eq_zero
#print axioms bivarResultant_ne_zero_of_isCoprime_fractionRing
#print axioms isPrimitive_of_irreducible_of_natDegree_pos
#print axioms bivarResultant_ne_zero_of_irreducible_not_dvd
#print axioms natDegree_bivarResultant_le
#print axioms shiftX_eq_comp
#print axioms shiftX_eval
#print axioms shiftX_comp
#print axioms shiftX_zero
#print axioms shiftX_natDegree
#print axioms shiftX_leadingCoeff
#print axioms shiftX_injective
#print axioms natDegree_eq_zero_of_shiftX_eq
#print axioms bivarShift_coeff
#print axioms bivarEval_bivarShift
#print axioms bivarShift_comp
#print axioms bivarShift_zero_one
#print axioms bivarShift_injective
#print axioms degY_bivarShift
#print axioms degX_bivarShift
#print axioms not_associated_bivarShift
#print axioms not_associated_bivarShift_inv
#print axioms gridX_nat
#print axioms gridY_pos
#print axioms gridX_injective
#print axioms gridY_injective
#print axioms schneider_zero_estimate
#print axioms exists_submatrix_det_ne_zero_of_mulVec_injective
#print axioms schneiderMatrixPair_mulVec_injective
#print axioms schneider_exists_nonzero_int_det_pair
#print axioms schneider_exists_nonzero_int_det
#print axioms schneider_exists_real_det_ge_one

/-! ## 27. Signature Confirmation & Axiom Audit (`Collatz.Log23CF`) -/

example : (log2NumLo : ℝ) / ((10 : ℝ) ^ 50) < Real.log 2 ∧
    Real.log 2 < (log2NumHi : ℝ) / ((10 : ℝ) ^ 50) :=
  ⟨log2_gt_lo, log2_lt_hi⟩

example : (log3NumLo : ℝ) / ((10 : ℝ) ^ 50) < Real.log 3 ∧
    Real.log 3 < (log3NumHi : ℝ) / ((10 : ℝ) ^ 50) :=
  ⟨log3_gt_lo, log3_lt_hi⟩

example : ∀ {n₀ m ℓ : ℕ}, IsSteinerOneCycle n₀ m ℓ → 2 ≤ m →
    3473229337418774934657366 ≤ m :=
  fun hcyc hm2 => steiner_m_ge_3e24 hcyc hm2

example : ∀ {n₀ k b m t d : ℕ}, IsMSpacedSturmianCycle n₀ k b m t d →
    3473229337418774934657366 ≤ k :=
  fun hcyc => mSpaced_k_ge_3e24 hcyc

example : ∀ (C : MCycle 2), 1 < C.x ⟨0, C.hm⟩ → 3473229337418774934657366 ≤ C.K :=
  twoCycle_K_ge_3e24

example : ∀ (C : MCycle 6), 1 < C.x ⟨0, C.hm⟩ → 3473229337418774934657366 ≤ C.K :=
  sixCycle_K_ge_3e24

#print axioms atanhPoly_lt_log_div
#print axioms log_div_lt_atanhPoly_add_tail
#print axioms log2_gt_lo
#print axioms log2_lt_hi
#print axioms log3_gt_lo
#print axioms log3_lt_hi
#print axioms mul_log2_lt_mul_log3_of_nat
#print axioms mul_log2_sub_mul_log3_gt_of_nat
#print axioms real_log_sub_pos_of_pow_lt
#print axioms real_log_sub_le_div_of_pow_lt
#print axioms real_farey_sandwich_of_ratio
#print axioms real_farey_sandwich_step
#print axioms real_farey_sandwich_step_unit
#print axioms rpow_neg_div_le_inv_two_pow
#print axioms real_farey_push_of_nat_certs
#print axioms cf_step_to_16266
#print axioms cf_step_to_3e24
#print axioms cf_push_to_3e24_of_pow_div30
#print axioms cf_push_to_10_pow_13
#print axioms cf_push_to_10_pow_14
#print axioms cf_push_to_10_pow_15
#print axioms cf_push_to_10_pow_20
#print axioms cf_push_to_10_pow_24
#print axioms cf_push_to_3e24_of_nat_div30
#print axioms cf_push_to_3e24_of_pow_div100
#print axioms cf_push_to_3e24_of_nat_div100
#print axioms subexp_nat_of_lt_3e24
#print axioms nat_subexp_of_real_rpow_le
#print axioms cf_gap_gt_inv_two_pow_30_of_lt_16266
#print axioms real_rpow_div30_of_coprime_tail
#print axioms real_rpow_div30_of_tail
#print axioms real_rpow_div100_of_tail
#print axioms subexp_nat_div29_of_tail
#print axioms subexp_nat_div2_of_tail
#print axioms steiner_m_ge_3e24
#print axioms mSpaced_k_ge_3e24
#print axioms steiner_theorem_of_real_tail
#print axioms no_mSpaced_cycle_of_real_tail
#print axioms mCycle_nat_div29_lt
#print axioms twoCycle_K_ge_3e24
#print axioms threeCycle_K_ge_3e24
#print axioms fourCycle_K_ge_3e24
#print axioms fiveCycle_K_ge_3e24
#print axioms sixCycle_K_ge_3e24
#print axioms no_nontrivial_twoCycle_of_real_tail
#print axioms no_nontrivial_threeCycle_of_real_tail
#print axioms no_nontrivial_fourCycle_of_real_tail
#print axioms no_nontrivial_fiveCycle_of_real_tail
#print axioms no_nontrivial_sixCycle_of_real_tail

/-! ## 28. Signature Confirmation & Axiom Audit (`Collatz.RealInterpDet`) -/

example : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
    |A.det| ≤ ∏ j : Fin n, Real.sqrt (∑ i : Fin n, (A i j) ^ 2) :=
  fun A => abs_det_le_prod_col_norm A

example : ∀ {M : ℕ}, 1 ≤ M → ∀ {X : ℝ}, 0 < X →
    ∀ (t : Fin M → ℝ), (∀ i, |t i| ≤ X / 2) →
    |(Matrix.vandermonde t).det| ≤
      (X / 4) ^ (M * (M - 1) / 2) * (2 : ℝ) ^ (M - 1) * Real.sqrt (M : ℝ) ^ M :=
  fun {_} hM {_} hX t ht => abs_det_vandermonde_chebyshev_bound hM hX t ht

example : ∀ {M : ℕ} (t : Fin M → ℝ), Function.Injective t → ∀ (f : Fin M → ℝ → ℝ),
    (Matrix.of fun i j : Fin M => f j (t i)).det =
      (Matrix.vandermonde t).det *
        (Matrix.of fun i j : Fin M =>
          divDiff (fun k => if hk : k < M then t ⟨k, hk⟩ else 0) (f j) i.1).det :=
  fun t ht f => det_eval_eq_vandermonde_mul_divDiff t ht f

#print axioms abs_det_le_prod_col_norm
#print axioms abs_det_le_prod_row_norm
#print axioms abs_det_le_of_entry_bound
#print axioms abs_det_le_of_col_entry_bound
#print axioms abs_det_vandermonde_chebyshev_bound
#print axioms newton_interp_eq
#print axioms newton_eval_at_node
#print axioms det_eval_eq_vandermonde_mul_divDiff
#print axioms exists_iteratedDeriv_eq_zero_of_strictMono_zeros
#print axioms exists_divDiff_eq_iteratedDeriv_div_factorial
#print axioms rowMax_nonneg
#print axioms abs_iteratedDeriv_pow_mul_exp_div_factorial
#print axioms schneiderRealMatrix_det_eq
#print axioms schneider_centered_det_bound
#print axioms abs_det_sub_le_of_col_perturbation
#print axioms schneider_det_abs_le
#print axioms abs_det_schneiderRealMatrix_reindex

/-! ## 29. Signature Confirmation & Axiom Audit (`Collatz.LinearFormLog` — 100% Unconditional!) -/

example : ∀ {k S : ℕ}, 1 ≤ k → 3 ^ k < 2 ^ S →
    Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
      (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 :=
  fun hk hpow => linear_form_log2_log3_baker_unconditional hk hpow

example : ∀ {k S : ℕ}, 971 ≤ k → 3 ^ k < 2 ^ S →
    (2 : ℝ) ^ (-(k : ℝ) / 30) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 :=
  fun hk hpow => linear_form_log2_log3_unconditional hk hpow

example : SubexpLogBoundNat 971 :=
  subexpLogBoundNat_proved

example : ∀ {n₀ m ℓ : ℕ}, IsSteinerOneCycle n₀ m ℓ → n₀ = 1 ∧ m = 1 ∧ ℓ = 1 :=
  fun hcyc => steiner_theorem_unconditional hcyc

example : ∀ {n₀ k b m t d : ℕ}, IsMSpacedSturmianCycle n₀ k b m t d → False :=
  fun hcyc => no_mSpaced_sturmian_cycle_unconditional hcyc

example : ∀ {m : ℕ}, 2 ≤ m → m ≤ 6 → ∀ (C : MCycle m), 1 < C.x ⟨0, C.hm⟩ → False :=
  fun hm2 hm6 C hnt => no_nontrivial_mCycle_le_six_unconditional hm2 hm6 C hnt

#print axioms linear_form_log2_log3_effective
#print axioms linear_form_log2_log3_coprime_tail
#print axioms linear_form_log2_log3_unconditional
#print axioms linear_form_log2_log3_baker_unconditional
#print axioms subexpLogBoundNat_proved
#print axioms subexp_nat_div29_unconditional
#print axioms steiner_theorem_unconditional
#print axioms no_mSpaced_sturmian_cycle_unconditional
#print axioms no_nontrivial_twoCycle_unconditional
#print axioms no_nontrivial_threeCycle_unconditional
#print axioms no_nontrivial_fourCycle_unconditional
#print axioms no_nontrivial_fiveCycle_unconditional
#print axioms no_nontrivial_sixCycle_unconditional
#print axioms no_nontrivial_mCycle_le_six_unconditional

/-! ## 30. Signature Confirmation & Axiom Audit (`Collatz.MCycleFiniteness` — Brox / Simons–de Weger ∀ m ≥ 1) -/

example : ∀ {m : ℕ} (C : MCycle m), 1 < C.x ⟨0, C.hm⟩ →
    C.K ≤ mCycleMaxK m ∧ C.S ≤ 2 * mCycleMaxK m ∧ ∀ i : Fin m, C.x i ≤ mCycleMaxX m :=
  fun C hnt => mCycle_K_effective_bound C hnt

example : ∀ m : ℕ, Set.Finite {n : ℕ | ∃ C : MCycle m, 1 < C.x ⟨0, C.hm⟩ ∧ C.x ⟨0, C.hm⟩ = n} :=
  nontrivial_mCycle_set_finite

example : ∀ m : ℕ, Set.Finite {t : (Fin m → ℕ) × (Fin m → ℕ) × (Fin m → ℕ) × (Fin m → ℕ) |
    ∃ C : MCycle m, 1 < C.x ⟨0, C.hm⟩ ∧ t = (C.k, C.ℓ, C.h, C.x)} :=
  nontrivial_mCycle_tuples_finite

#print axioms mCycleMaxK
#print axioms mCycleMaxX
#print axioms mCycle_K_le_maxK
#print axioms mCycle_S_lt_two_mul_K
#print axioms mCycle_x_le_maxX
#print axioms mCycle_K_effective_bound
#print axioms nontrivial_mCycle_set_finite
#print axioms mCycle_set_finite
#print axioms nontrivial_mCycle_tuples_finite

/-! ## 31. Signature Confirmation & Axiom Audit (`Collatz.TaoReduction` — Tao Cutoff, Syracuse & 3-Adic Pushforward) -/

example : ∀ (A : ℕ → Prop), upperLogDensity A = 0 ↔ HasLogDensityZero A :=
  upperLogDensity_eq_zero_iff

example : (∀ ε > 0, ∃ M : ℕ, upperLogDensity (fun n => ∀ k : ℕ, M ≤ collatzIter k n) < ε) →
    ∀ {f : ℕ → ℝ}, Filter.Tendsto f Filter.atTop Filter.atTop →
      HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) :=
  fun hcut {_} hf => tao_reduction_to_constant_cutoff hcut hf

example : ∀ M : ℕ,
    upperLogDensity (fun n => ∀ k : ℕ, M ≤ collatzIter k n) =
      2 * upperLogDensity (fun n => Odd n ∧ ∀ k : ℕ, M ≤ syracuseIter k n) :=
  upperLogDensity_collatz_eq_two_mul_syracuse

example : (∀ ε > 0, ∃ M : ℕ,
      upperLogDensity (fun n => Odd n ∧ ∀ k : ℕ, M ≤ syracuseIter k n) < ε) →
    ∀ {f : ℕ → ℝ}, Filter.Tendsto f Filter.atTop Filter.atTop →
      HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) :=
  fun hcut {_} hf => tao_reduction_to_syracuse_cutoff hcut hf

example : ∀ {q r : ℕ}, 0 < q → r < q →
    Filter.Tendsto (fun N : ℕ => logWeight (fun n => n % q = r) N / harmonicSum N)
      Filter.atTop (nhds (1 / (q : ℝ))) :=
  fun hq hr => logDensity_mod_eq hq hr

example : ∀ {m k : ℕ}, 1 ≤ m → m ≤ k → ∀ r : ZMod (3 ^ m),
    Filter.Tendsto
      (fun N : ℕ =>
        logWeight (fun n => Odd n ∧ (syracuseIter k n : ZMod (3 ^ m)) = r) N / harmonicSum N)
      Filter.atTop (nhds ((1 / 2 : ℝ) * syrMeasure m r)) :=
  fun hm hk r => syracuseIter_mod_three_pow_logDensity hm hk r

example : ∀ {m k : ℕ}, 1 ≤ m → m ≤ k → ∀ r : ZMod (3 ^ m),
    Filter.Tendsto
      (fun N : ℕ =>
        logWeight (fun n => Odd n ∧ (syracuseIter k n : ZMod (3 ^ m)) = r) N / logWeight Odd N)
      Filter.atTop (nhds (syrMeasure m r)) :=
  fun hm hk r => syracuseIter_mod_three_pow_cond_logDensity hm hk r

#print axioms logRatio
#print axioms upperLogDensity
#print axioms collatzMin
#print axioms logRatio_nonneg
#print axioms logRatio_le_one
#print axioms logRatio_isBoundedUnder_le
#print axioms logRatio_isCoboundedUnder_le
#print axioms upperLogDensity_nonneg
#print axioms upperLogDensity_le_one
#print axioms upperLogDensity_le_of_eventually
#print axioms eventually_logRatio_lt_of_upperLogDensity_lt
#print axioms upperLogDensity_mono
#print axioms logWeight_or_le
#print axioms logRatio_or_le
#print axioms upperLogDensity_or_le
#print axioms upperLogDensity_union_le
#print axioms upperLogDensity_eq_zero_iff
#print axioms upperLogDensity_eq_of_tendsto
#print axioms hasLogDensityZero_of_bddAbove
#print axioms hasLogDensityZero_finite
#print axioms upperLogDensity_finite
#print axioms upperLogDensity_mono_eventually
#print axioms le_collatzMin_iff
#print axioms collatzMin_lt_iff
#print axioms tao_reduction_to_constant_cutoff
#print axioms tao_reduction_to_collatzMin_cutoff
#print axioms forall_collatzIter_ge_iff_syracuseIter
#print axioms logWeight_eq_sum_pow_two_odd
#print axioms logWeight_collatz_ge_le_two_mul_syracuse
#print axioms upperLogDensity_collatz_le_syracuse
#print axioms upperLogDensity_collatz_eq_two_mul_syracuse
#print axioms tao_reduction_to_syracuse_cutoff
#print axioms logDensity_mod_eq
#print axioms logDensity_odd
#print axioms syracuseVal_pos_of_odd
#print axioms syracuseVals_pos_of_odd
#print axioms syracuseVals_length
#print axioms exists_unique_mod_of_syracuseVals
#print axioms logDensity_syracuseVals
#print axioms inv2ModThreePow_pow_syrPeriod
#print axioms syrMod_add_mul_syrPeriod
#print axioms sum_bounded_tuples_eq_syrKernel
#print axioms syracuseIter_mod_three_pow_logDensity
#print axioms syracuseIter_mod_three_pow_cond_logDensity

/-! ## 32. Signature Confirmation & Axiom Audit (`Collatz.DeepMCycles` — Two-Sided Baker & Unconditional `m ≤ 15` Cycles) -/

example : ∀ {k S : ℕ}, 1 ≤ k → 1 ≤ S →
    Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
  fun hk hS => linear_form_log2_log3_two_sided hk hS

example : ∀ {k S : ℕ}, 1 ≤ k → 1 ≤ S →
    Real.exp (-(60000 : ℝ) * ((Nat.log2 (max k S) + 1 : ℕ) : ℝ) ^ 4) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
  fun hk hS => linear_form_log2_log3_two_sided_max hk hS

example : ∀ {k S : ℕ}, 1 ≤ k → 1 ≤ S →
    min ((2 : ℝ) ^ S) ((3 : ℝ) ^ k) * Real.exp (-(60000 : ℝ) * ((Nat.log2 k + 1 : ℕ) : ℝ) ^ 4) ≤
      |(2 : ℝ) ^ S - (3 : ℝ) ^ k| :=
  fun hk hS => abs_two_pow_sub_three_pow_lower_bound hk hS

example : ∀ {m : ℕ} (C : MCycle m) (i₀ : Fin m),
    (C.K : ℝ) * (Real.log 3 - Real.log 2) ≤
      ((Real.log 3 / Real.log 2) ^ m - 1) * Real.log ((C.x i₀ + 1 : ℕ) : ℝ) :=
  fun C i₀ => mCycle_sharp_real_log_height C i₀

example : ∀ {m : ℕ}, m ≤ 15 → ∀ (C : MCycle m), 1 < C.x ⟨0, C.hm⟩ → False :=
  fun hm15 C hnt => no_nontrivial_mCycle_le_15_unconditional hm15 C hnt

example : ∀ (C : MCycle 16), 1 < C.x ⟨0, C.hm⟩ → 47468 ≤ C.K :=
  sixteenCycle_K_ge_47468

example : ∀ {m : ℕ} (C : MCycle m),
    (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 < ∑ i : Fin m, (1 : ℝ) / (C.x i : ℝ) :=
  fun C => mCycle_log_gap_lt_sum_inv C

example : ∀ {m : ℕ}, m ≤ 18 → ∀ (C : MCycle m), 1 < C.x ⟨0, C.hm⟩ → False :=
  fun hm18 C hnt => no_nontrivial_mCycle_le_18_unconditional hm18 C hnt

#print axioms schneider_det_abs_le_rev
#print axioms linear_form_log2_log3_rev_effective
#print axioms linear_form_log2_log3_rev_coprime_tail
#print axioms cf_rev_gap_gt_inv_two_pow_25_of_lt_16266
#print axioms cf_rev_push_to_3e24_of_pow_div30
#print axioms linear_form_log2_log3_rev_unconditional
#print axioms linear_form_log2_log3_rev_baker_unconditional
#print axioms linear_form_log2_log3_two_sided
#print axioms linear_form_log2_log3_two_sided_max
#print axioms linear_form_log2_log3_two_sided_div30
#print axioms abs_two_pow_sub_three_pow_lower_bound
#print axioms mCycle_sharp_real_log_height
#print axioms mCycle_K_ge_2966
#print axioms mCycle_min_ge_917505
#print axioms mCycle_log_gap_lt_m_div_min
#print axioms no_nontrivial_mCycle_le_15_unconditional
#print axioms no_nontrivial_sevenCycle_unconditional
#print axioms no_nontrivial_eightCycle_unconditional
#print axioms no_nontrivial_nineCycle_unconditional
#print axioms no_nontrivial_tenCycle_unconditional
#print axioms no_nontrivial_elevenCycle_unconditional
#print axioms no_nontrivial_twelveCycle_unconditional
#print axioms no_nontrivial_thirteenCycle_unconditional
#print axioms no_nontrivial_fourteenCycle_unconditional
#print axioms no_nontrivial_fifteenCycle_unconditional
#print axioms sixteenCycle_K_ge_47468
#print axioms mCycle_log_gap_lt_sum_inv
#print axioms mCycle_arc_partition_height
#print axioms no_nontrivial_mCycle_le_18_unconditional
#print axioms no_nontrivial_sixteenCycle_unconditional
#print axioms no_nontrivial_seventeenCycle_unconditional
#print axioms no_nontrivial_eighteenCycle_unconditional

/-! ## 33. Signature Confirmation & Axiom Audit (`Collatz.TaoFourier` — 3-Adic DFT, Exact 2-Term Functional Eq & Unconditional Polynomial Fourier Decay) -/

example : ∀ (m : ℕ) (f : ZMod (3 ^ m) → ℂ) (x : ZMod (3 ^ m)),
    f x = (((3 ^ m : ℕ) : ℂ)⁻¹) * ∑ ξ : ZMod (3 ^ m), dft3 m f ξ * e3 m (-(ξ * x)) :=
  dft3_inversion

example : ∀ (m : ℕ) (f : ZMod (3 ^ m) → ℂ),
    ∑ ξ : ZMod (3 ^ m), ‖dft3 m f ξ‖ ^ 2 =
      ((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), ‖f x‖ ^ 2 :=
  dft3_plancherel

example : ∀ (m : ℕ) (ξ : ZMod (3 ^ m)),
    syrCharFun m (2 * ξ) =
      (1 / 2 : ℂ) * syrCharFun m ξ + (1 / 2 : ℂ) * e3 m ξ * syrCharFun m (3 * ξ) :=
  syrCharFun_two_mul

example : ∀ (ξ : ZMod 3), ξ ≠ 0 → ‖syrCharFun 1 ξ‖ = 1 / Real.sqrt 3 :=
  norm_syrCharFun_one

example : ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ξ ≠ 0 → ‖syrCharFun m ξ‖ ≤ 1 / Real.sqrt 3 :=
  fun hm ξ hξ => norm_syrCharFun_le_inv_sqrt_three hm ξ hξ

example : ∀ {m : ℕ}, 1 ≤ m →
    syrMaxPrim (10 * m) ≤ gamma20 * syrMaxPrim m + (11 / 10 : ℝ) * (93 / 100 : ℝ) ^ m :=
  fun hm => syrMaxPrim_block_contraction hm

example : Filter.Tendsto syrMaxPrim Filter.atTop (nhds 0) :=
  syrMaxPrim_tendsto_zero

example : ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
    ∀ {m : ℕ}, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
      ‖syrCharFun m ξ‖ ≤ C * (m : ℝ) ^ (-c) :=
  syrMaxPrim_poly_decay

#print axioms e3
#print axioms dft3
#print axioms syrCharFun
#print axioms projThree
#print axioms e3_eq_exp_ofReal
#print axioms e3_zero
#print axioms e3_norm
#print axioms e3_natCast
#print axioms e3_add
#print axioms e3_neg
#print axioms e3_conj
#print axioms e3_sub
#print axioms e3_three_mul
#print axioms e3_ne_one_of_ne_zero
#print axioms sum_e3_eq
#print axioms dft3_inversion
#print axioms dft3_plancherel
#print axioms two_pow_syrPeriod
#print axioms inv2ModThreePow_pow_syrPeriod_eq_one
#print axioms projThree_inv2
#print axioms projThree_syrMod
#print axioms syrMeasure_proj_eq
#print axioms syrCharFun_zero
#print axioms norm_syrCharFun_le_one
#print axioms syrCharFun_three_mul
#print axioms syrCharFun_functional_eq
#print axioms syrCharFun_two_mul
#print axioms syrCharFun_four_mul
#print axioms norm_add_e3_two_mul
#print axioms norm_syrCharFun_four_mul_le
#print axioms syrMaxPrim
#print axioms not_three_dvd_iff
#print axioms not_three_dvd_mul_inv2
#print axioms not_three_dvd_projThree
#print axioms norm_syrCharFun_le_syrMaxPrim
#print axioms syrMaxPrim_le_iff
#print axioms syrMaxPrim_nonneg
#print axioms syrMaxPrim_le_one
#print axioms norm_syrCharFun_one
#print axioms syrMaxPrim_one
#print axioms syrMaxPrim_succ_le
#print axioms syrMaxPrim_antitone
#print axioms norm_syrCharFun_le_inv_sqrt_three
#print axioms norm_syrCharFun_lt_one
#print axioms gamma20
#print axioms isSmallAngle
#print axioms badProb
#print axioms gamma20_pos
#print axioms gamma20_lt_one
#print axioms badProb_le
#print axioms abs_cos_le_of_not_isSmallAngle
#print axioms norm_syrCharFun_good_angle
#print axioms smallAngle_rigidity_step
#print axioms syrCharFun_tree_bound
#print axioms syrMaxPrim_block_contraction
#print axioms rhoDecay
#print axioms rhoDecay_pos
#print axioms rhoDecay_lt_one
#print axioms gamma20_lt_rhoDecay
#print axioms ninetyThree_lt_rhoDecay
#print axioms syrMaxPrim_pow_ten_decay
#print axioms syrMaxPrim_tendsto_zero
#print axioms syrMaxPrim_poly_decay

/-! ## 34. Signature Confirmation & Axiom Audit (`Collatz.TaoSection2` — Pure-ℕ Affine Form, AP Bounds & `Prop110 → Tao Theorem 1.1`) -/

example : ∀ (k n : ℕ),
    2 ^ (syracuseVals k n).sum * syracuseIter k n =
      3 ^ k * n + syrAffineConst (syracuseVals k n) :=
  syracuseIter_affine_eq

example : ∀ {n m : ℕ}, Odd n → Odd m → ∀ (as : List ℕ), (∀ a ∈ as, 1 ≤ a) →
    ((syracuseVals as.length n = as ∧ syracuseIter as.length n = m) ↔
      2 ^ as.sum * m = 3 ^ as.length * n + syrAffineConst as) :=
  fun hn hm as hpos => syracuseVals_eq_iff_affine hn hm as hpos

example : ∀ {a b : ℝ} {n' : ℕ}, 4 ≤ a → 2 * a ≤ b → 1 ≤ n' → ((2 ^ n' : ℕ) : ℝ) ≤ a / 4 →
    ∑ r ∈ (Finset.range (2 ^ n')).filter Odd,
      |logOddProb a b (fun n => n % 2 ^ n' = r) - (2 : ℝ) ^ (-((n' : ℤ) - 1))| ≤
      6 * ((2 ^ n' : ℕ) : ℝ) / (a * Real.log (b / a)) :=
  fun ha hab hn' hq => logOddProb_mod_two_pow_tv ha hab hn' hq

example : Prop110Bound →
    ∀ (f : ℕ → ℝ), Filter.Tendsto f Filter.atTop Filter.atTop →
      HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) :=
  tao_2019_of_prop110

#print axioms syrAffineConst
#print axioms syracuseIter_affine_eq
#print axioms syrAffineConst_lt
#print axioms syrAffineConst_le
#print axioms syrAffineConst_odd
#print axioms syrAffineConst_mod_three_pow
#print axioms syracuseVals_eq_iff_affine
#print axioms logOddSet
#print axioms logOddSum
#print axioms logOddProb
#print axioms logOddSum_nonneg
#print axioms logOddProb_nonneg
#print axioms logOddProb_le_one
#print axioms logOddProb_mono
#print axioms logOddProb_add_compl
#print axioms logOddProb_or_le
#print axioms sum_inv_ap_Icc_le
#print axioms sum_inv_ap_Icc_ge_sharp
#print axioms sum_inv_ap_Icc_ge
#print axioms logOddSum_approx_sharp
#print axioms logOddSum_approx
#print axioms logOddSum_pos_of_ge_four
#print axioms logOddProb_mod_two_pow_tv
#print axioms taoAlpha
#print axioms reachesLe
#print axioms firstPassageTime
#print axioms firstPassageLoc
#print axioms Prop110Bound
#print axioms taoGoodBlockProb
#print axioms taoAlpha_gt_one
#print axioms taoAlpha_pos
#print axioms firstPassageLoc_eq_syracuseIter
#print axioms firstPassageLoc_le
#print axioms firstPassageTime_anti
#print axioms reachesLe_and_eventually_le_mono
#print axioms B_step
#print axioms tao_block_tail_of_prop110
#print axioms tao_theorem_1_7_of_prop110
#print axioms tao_2019_of_prop110

/-! ## 35. Signature Confirmation & Axiom Audit (`Collatz.TaoProp114` — Tao Section 5 `Prop 1.17 → Prop 1.14`) -/

section TaoProp114Audit
open scoped Classical

example : ∀ {m n : ℕ} (h : m ≤ n) (f : ZMod (3 ^ n) → ℝ),
    (osc3 m n h f) ^ 2 ≤
      ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ n) => ¬ ((3 : ZMod (3 ^ n)) ^ (n - m) ∣ ξ)),
        ‖dft3 n (fun Y => (f Y : ℂ)) ξ‖ ^ 2 :=
  fun h f => osc3_sq_le_high_freq_dft3 h f

example : ∀ {d : ℕ}, 1 ≤ d → ∀ (P : ℕ) {lam : ℝ}, 0 ≤ lam →
    ∑ x ∈ Finset.univ.filter
        (fun x : Fin d → Fin P =>
          lam ≤ |((∑ i : Fin d, ((x i).val + 1) : ℕ) : ℝ) - 2 * (d : ℝ)|),
      geomTupleWeight x ≤
    2 * (Real.exp (-(lam ^ 2 / (12 * (d : ℝ)))) + Real.exp (-(lam / 6))) :=
  fun {_} hd P {_} hlam => geomTrunc_two_sided_chernoff hd P hlam

example : Prop117Decay → Prop114Decay :=
  tao_prop_114_of_prop117

end TaoProp114Audit

#print axioms Prop117Decay
#print axioms projThreePow
#print axioms avg3
#print axioms osc3
#print axioms Prop114Decay
#print axioms projThreePow_refl
#print axioms projThreePow_succ
#print axioms projThreePow_trans
#print axioms projThreePow_val
#print axioms projThreePow_inv2
#print axioms projThreePow_syrMod
#print axioms e3_three_pow_mul
#print axioms syrCharFun_three_pow_mul
#print axioms three_pow_dvd_iff_projThreePow_eq_zero
#print axioms sum_projThreePow_fiber
#print axioms card_projThreePow_fiber
#print axioms syrMeasure_projThreePow_eq
#print axioms avg3_syrMeasure
#print axioms osc3_nonneg
#print axioms osc3_add_le
#print axioms osc3_sub_le
#print axioms osc3_smul
#print axioms osc3_sum_le
#print axioms osc3_le_two_mul_l1
#print axioms osc3_syrMeasure_le_two
#print axioms osc3_syrMeasure_telescope
#print axioms dft3_avg3
#print axioms osc3_sq_le_high_freq_dft3
#print axioms geomTupleWeight
#print axioms tupleSliceSum
#print axioms geomTupleWeight_nonneg
#print axioms sum_geom_fin_eq
#print axioms sum_geom_fin_le
#print axioms sum_geomTupleWeight
#print axioms geomTrunc_mgf_le
#print axioms geomTrunc_upper_three_halves
#print axioms geomTrunc_upper_three_mul
#print axioms geomTrunc_two_sided_chernoff
#print axioms geomTrunc_slice_chernoff
#print axioms syrPrefixMod
#print axioms tupleSliceSum_zero_self
#print axioms tupleSliceSum_zero_zero
#print axioms tupleSliceSum_succ_right
#print axioms tupleSliceSum_add
#print axioms tupleSliceSum_castSucc
#print axioms syrPrefixMod_eq_syrWalkMod_rev
#print axioms projThreePow_syrPrefixMod
#print axioms sum_geomTupleWeight_eq_syrMeasure
#print axioms sum_geomTupleWeight_e3_eq_syrCharFun
#print axioms syrIntOffset
#print axioms syrIntOffset_succ
#print axioms syrIntOffset_odd
#print axioms syrIntOffset_injective
#print axioms syrIntOffset_cast_eq
#print axioms log_two_gt_069
#print axioms log_two_lt_070
#print axioms log_three_div_log_two_lt
#print axioms log_three_div_log_two_gt
#print axioms log_four_thirds_gt_quarter
#print axioms log_nat_ge_four
#print axioms syrIntOffset_lt_three_pow
#print axioms syrPrefixMod_inj_of_good
#print axioms tao_prop_114_close_regime
#print axioms tao_prop_114_of_prop117

/-! ## 36. Signature Confirmation & Axiom Audit (`Collatz.TaoProp117` — Unconditional Tao Proposition 1.17 & Discharged Proposition 1.14) -/

example : Prop117Decay :=
  tao_prop_117

example : Prop114Decay :=
  tao_prop_114_of_prop117 tao_prop_117

example : ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
      ‖syrCharFun m ξ‖ ≤ C * (m : ℝ) ^ (-(A : ℝ)) :=
  tao_prop_117

#print axioms binomProb
#print axioms binomProb_nonneg
#print axioms binomProb_eq_zero_of_gt
#print axioms binomProb_symm
#print axioms sum_binomProb_eq_one
#print axioms binomProb_half_ge
#print axioms binomProb_succ_le_of_ge
#print axioms binomProb_antitone_right
#print axioms binomProb_le_central
#print axioms binomProb_central_step
#print axioms binomProb_central_sq_le
#print axioms binomProb_central_le_inv_sqrt
#print axioms sum_binomProb_right_spaced
#print axioms sum_binomProb_spaced_le
#print axioms binomProb_succ
#print axioms sum_binomProb_succ
#print axioms sum_binomProb_add
#print axioms sum_binomProb_tail_eq_badProb
#print axioms badProb_pow_nine_le
#print axioms exists_pow_mul_const_pow_le
#print axioms freqDrop
#print axioms valDrop
#print axioms isWhiteDrop
#print axioms stepWeight
#print axioms pathWeight
#print axioms prefixDrop
#print axioms pathCost
#print axioms martingaleWeight
#print axioms whiteCount
#print axioms freqDrop_zero_zero
#print axioms freqDrop_four_mul
#print axioms projThree_freqDrop
#print axioms freqDrop_castHom
#print axioms not_three_dvd_freqDrop
#print axioms valDrop_nonneg
#print axioms valDrop_le_one
#print axioms valDrop_step_le
#print axioms valDrop_step_le_plain
#print axioms valDrop_le_binom_sum
#print axioms stepWeight_pos
#print axioms pathWeight_nonneg
#print axioms sum_walk_succ
#print axioms pathWeight_cons
#print axioms prefixDrop_cons_zero
#print axioms prefixDrop_cons_succ
#print axioms prefixDrop_zero
#print axioms prefixDrop_mono
#print axioms prefixDrop_succ_eq
#print axioms prefixDrop_le_two_mul
#print axioms sum_pathWeight_eq_one
#print axioms pathCost_nonneg
#print axioms pathCost_le_one
#print axioms martingaleWeight_nonneg
#print axioms pathCost_cons
#print axioms martingaleWeight_cons
#print axioms pathCost_eq_gamma_pow_mul_martingaleWeight
#print axioms valDrop_le_walk_sum
#print axioms sum_pathWeight_mul_martingaleWeight
#print axioms sum_pathCost_le_gamma_pow_add
#print axioms sum_pathWeight_prefixDrop
#print axioms sum_binom_pathWeight_totalDrop
#print axioms isDeepBlack
#print axioms exists_pow_four_mul_not_dvd
#print axioms black_witness_ne_zero
#print axioms black_width_bound
#print axioms freqDrop_pow_four_mul
#print axioms root_witness_at_exit
#print axioms exit_white_of_drop_le
#print axioms black_run_rigidity
#print axioms deepBlack_same_witness_gap
#print axioms deepBlack_diff_witness_sep
#print axioms deepBlack_interval_card_le
#print axioms syrWeightedMax
#print axioms case3Start
#print axioms case3Width
#print axioms syrWeightedMax_ge_one
#print axioms syrWeightedMax_pos
#print axioms syrWeightedMax_mono
#print axioms pow_mul_syrMaxPrim_le_syrWeightedMax
#print axioms syrWeightedMax_succ_eq_of_lt
#print axioms syrWeightedMax_le_of_step_lt
#print axioms valDrop_le_weightedMax
#print axioms case1_white_contraction
#print axioms case2_small_black_contraction
#print axioms exists_case3_large_black_threshold
#print axioms tao_prop_117

/-! ## 37. Signature Confirmation & Axiom Audit (`Collatz.TaoProp108` — Tao Section 3 Prop 1.8, Good-Tube & Section 4 First-Passage Bounds) -/

example : ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, x ^ taoAlpha ≤ y → y ≤ x ^ (taoAlpha ^ 2) →
        logOddProb y (y ^ taoAlpha) (fun N => ¬ reachesLe x N) ≤
          C * (Real.log x) ^ (-(1 / 5 : ℝ)) :=
  tao_prop_110_fail

example : ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, X₀ ≤ x →
      ∀ y : ℝ, x ^ taoAlpha ≤ y → y ≤ x ^ (taoAlpha ^ 2) →
        let Iy := Finset.Icc
          ⌈Real.log (y / x) / Real.log (4 / 3 : ℝ) + (Real.log x) ^ ((4 : ℝ) / 5)⌉₊
          ⌊Real.log (y ^ taoAlpha / x) / Real.log (4 / 3 : ℝ) - (Real.log x) ^ ((4 : ℝ) / 5)⌋₊
        logOddProb y (y ^ taoAlpha) (fun N => ¬ (reachesLe x N ∧ firstPassageTime x N ∈ Iy)) ≤
          C * (Real.log x) ^ (-(1 / 5 : ℝ)) :=
  logOddProb_firstPassageTime_not_mem_Iy

#print axioms geomTruncProb
#print axioms geomTruncProb_nonneg
#print axioms geomTruncProb_mono
#print axioms syracuseVals_tv_le_of_mod_two_pow_tv
#print axioms logOddProb_syracuseVals_tv
#print axioms goodTube
#print axioms syracuseVals_take
#print axioms syracuseVals_drop
#print axioms syracuseVals_add
#print axioms tupleSliceSum_zero_eq_take_sum
#print axioms goodTube_prefix
#print axioms logOddProb_not_goodTube
#print axioms syracuseIter_n0_le_of_goodTube
#print axioms tao_prop_110_fail
#print axioms logOddProb_firstPassageTime_not_mem_Iy
#print axioms mem_Iy_bounds
#print axioms goodTube_firstPassage_implies_mid_window
#print axioms mid_window_goodTube_implies_firstPassage

/-! ## 38. Signature Confirmation & Axiom Audit (`Collatz.TaoLemma42` — Tao Section 4 Affine Inversion, Corrected Lemma 4.2 & Triple-Sum Approximation) -/

example {x y : ℝ} {E : ℕ → Prop} (hx : taoS4Threshold ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    {n : ℕ} (hn : n ∈ taoIy x y) (X : ZMod (3 ^ (n - taoM0 x))) :
    taoCn x E n X ≤ 3 :=
  tao_lemma_4_2_loam hx hy_lo hy_hi hn X

example :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℝ), taoS4Threshold ≤ x → x ^ taoAlpha ≤ y → y ≤ x ^ (taoAlpha ^ 2) →
        ∀ E : ℕ → Prop,
          |∑ n ∈ taoIy x y,
              ∑ t ∈ taoGoodTuples x (n - taoM0 x),
                ∑ M ∈ taoEPrime x E,
                  logOddProb y (y ^ taoAlpha)
                    (fun N =>
                      2 ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * M =
                        3 ^ (n - taoM0 x) * N +
                          syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1))) -
            (2 / Real.log (4 / 3 : ℝ)) * taoZ x E| ≤
            C * (Real.log x) ^ (-(1 / 5 : ℝ)) :=
  tao_triple_sum_approx_of_prop114 (tao_prop_114_of_prop117 tao_prop_117)

#print axioms taoN0
#print axioms taoM0
#print axioms taoIy
#print axioms taoEPrime
#print axioms taoCn
#print axioms taoZ
#print axioms taoS4Threshold
#print axioms taoGoodTuples
#print axioms log_four_thirds_le_third
#print axioms log_three_lt_six_fifths
#print axioms log_three_halves_gt_third
#print axioms taoS4Threshold_ge_two_pow
#print axioms s4_log_ge
#print axioms s4_x_gt_one
#print axioms s4_x_pos
#print axioms s4_log_rpow_tenth_ge
#print axioms s4_log_hierarchy
#print axioms taoM0_bounds
#print axioms taoN0_bounds
#print axioms s4_y_log_bounds
#print axioms taoIy_mem_bounds
#print axioms taoIy_card_approx
#print axioms taoEPrime_mem_bounds
#print axioms tao_affine_inversion_iff
#print axioms tao_inversion_weight_approx
#print axioms tao_lemma_4_2_loam
#print axioms taoCn_nonneg
#print axioms tupleSliceSum_eq_take_ofFn
#print axioms goodTube_entry_lt_syrPeriod
#print axioms exists_unique_taoGoodTuples
#print axioms sum_taoCn_mul_avg3_eq_taoZ
#print axioms taoZ_nonneg
#print axioms taoZ_le_three
#print axioms tao_zeno_of_prop114
#print axioms tao_triple_sum_approx_of_prop114

/-! ## 39. Canonical Statement Confirmation & Axiom Audit (`Collatz.TaoTheorem11` — 100% Unconditional Terence Tao 2019 / 2022 Theorem 1.1) -/

section TaoTheorem11Audit

open scoped Classical

/-- Fully unfolded raw Lean/Mathlib statement of Terence Tao (2019 / *Forum of Mathematics, Pi* 2022)
Theorem 1.1, proved definitionally equal to `tao_2019_almost_all_orbits_almost_bounded` with zero
custom wrappers, zero hidden hypotheses, and strictly standard Lean axioms. -/
theorem canonical_tao_2019_theorem_1_1
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ (Finset.Icc 1 N).filter
          (fun n => ∃ k : ℕ, (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℝ) < f n),
          (1 : ℝ) / (n : ℝ)) /
        (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 1) :=
  tao_2019_almost_all_orbits_almost_bounded f hf

end TaoTheorem11Audit

example : Prop110Bound := tao_prop_110_unconditional

example :
    ∃ C : ℝ, 0 < C ∧ ∃ N₁ : ℕ,
      ∀ N₀ : ℕ, N₁ ≤ N₀ →
        upperLogDensity (fun n => ∀ k : ℕ, N₀ < collatzIter k n) ≤
          C * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) :=
  tao_theorem_1_7_collatz_unconditional

example (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < f n) :=
  tao_2019_almost_all_orbits_almost_bounded f hf

#print axioms canonical_tao_2019_theorem_1_1
#print axioms tao_prop_110_of_prop114
#print axioms tao_2019_of_prop114
#print axioms tao_2019_of_prop117
#print axioms tao_prop_110_unconditional
#print axioms tao_theorem_1_7_unconditional
#print axioms tao_theorem_1_7_collatz_unconditional
#print axioms tao_2019_almost_all_orbits_almost_bounded
#print axioms tao_2019_collatzMin_almost_bounded
#print axioms tao_2019_syracuse_almost_bounded

/-! ## 40. Signature Confirmation & Axiom Audit (`Collatz.StoppingTimeEquality` — Baker–Schneider Stopping-Time Equality & Tao 2019 Corollaries) -/

example {n : ℕ} (hn : 2 ≤ n) (hc : HasFiniteCoeffStoppingTime n)
    (hlog : (coeffStoppingTime n : ℝ) * Real.log 2 +
      60000 * ((Nat.log2 (coeffStoppingTime n) + 1 : ℕ) : ℝ) ^ 4 ≤ Real.log (n : ℝ)) :
    HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n :=
  stoppingTime_eq_of_log_ge_baker hn hc hlog

example : ∀ n : ℕ, 2 ≤ n → n ≤ 100000 →
    HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
      stoppingTime n = coeffStoppingTime n :=
  stoppingTime_eq_coeffStoppingTime_le_100000

example {q r : ℕ} (hq : 0 < q) (hr : r < q)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun N : ℕ =>
        logWeight (fun n => n % q = r ∧ ∃ k : ℕ, (collatzIter k n : ℝ) < f n) N /
          logWeight (fun n => n % q = r) N)
      Filter.atTop (nhds 1) :=
  tao_2019_ap_relLogDensityOne hq hr f hf

example {ε : ℝ} (hε : 0 < ε) :
    HasLogDensityOne (fun n => ∃ k : ℕ, (collatzIter k n : ℝ) < (n : ℝ) ^ ε) :=
  tao_2019_any_power_descent hε

#print axioms HasFiniteStoppingTime
#print axioms HasFiniteCoeffStoppingTime
#print axioms stoppingTime
#print axioms coeffStoppingTime
#print axioms stoppingTime_pos
#print axioms compIter_stoppingTime_lt
#print axioms le_compIter_of_lt_stoppingTime
#print axioms stoppingTime_le
#print axioms stoppingTime_eq_iff
#print axioms coeffStoppingTime_pos
#print axioms pow_three_lt_pow_two_coeffStoppingTime
#print axioms pow_two_le_pow_three_of_lt_coeffStoppingTime
#print axioms coeffStoppingTime_le
#print axioms coeffStoppingTime_eq_iff
#print axioms le_compIter_of_pow_two_le_pow_three
#print axioms compIter_lt_iff_compConst_lt
#print axioms coeffStoppingTime_le_stoppingTime
#print axioms stoppingTime_eq_coeffStoppingTime_iff
#print axioms stoppingTime_eq_one_of_even
#print axioms compOddCount_pos_of_odd
#print axioms compConst_lt_three_pow_mul_two_pow
#print axioms two_pow_sub_three_pow_ge_baker
#print axioms two_pow_sub_three_pow_ge_div30
#print axioms stoppingTime_eq_of_compConst_lt_baker
#print axioms stoppingTime_eq_of_two_pow_le_mul_baker
#print axioms stoppingTime_eq_of_log_ge_baker
#print axioms stoppingTime_eq_of_compConst_lt_div30
#print axioms stoppingTime_eq_of_log_ge_div30
#print axioms stoppingTime_eq_of_coeffStoppingTime_le_16
#print axioms stoppingTime_eq_coeffStoppingTime_le_100000
#print axioms tendsto_logWeight_and_of_hasLogDensityOne
#print axioms tao_2019_ap_logDensity
#print axioms tao_2019_ap_relLogDensityOne
#print axioms tao_2019_iterated_log_descent
#print axioms tao_2019_log_descent
#print axioms tao_2019_log_log_descent
#print axioms tao_2019_any_power_descent

/-! ## 41. Signature Confirmation & Axiom Audit (`Collatz.KrasikovLagarias` — Dual Krasikov–Lagarias Engines A & B, `TriTree`/`wTree` Verifier & `γ < 1` Barrier) -/

example : ∃ c : ℝ, 0 < c ∧
    ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((43 : ℝ) / 100) ≤ (reachesOneCount X : ℝ) :=
  reachesOneCount_lower_bound_krasikov_1989

example : ∃ c : ℝ, 0 < c ∧
    ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ ((61 : ℝ) / 100) ≤ (reachesOneCount X : ℝ) :=
  reachesOneCount_lower_bound_tri_k3

example :
    ∀ (k : ℕ) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ),
      (∀ i, 0 ≤ c i) → (∀ i, c i ≤ klOpTwo hk c i) → ∀ i, c i = 0 :=
  krasikov_lagarias_no_lambda_two

#print axioms reachesOneCount
#print axioms reachesOneModCount
#print axioms reachesOneEvenModCount
#print axioms reachesOneOddModCount
#print axioms reachesOne_two
#print axioms reachesOne_two_mul_iff
#print axioms reachesOne_compStep_odd_iff
#print axioms reachesOneCount_mono
#print axioms reachesOneCount_pos
#print axioms reachesOneModCount_mono
#print axioms reachesOneModCount_eq_zero_of_lt_one
#print axioms reachesOneModCount_eq_zero_of_lt_residue
#print axioms reachesOneModCount_pos_of_witness
#print axioms reachesOneModCount_le_reachesOneCount
#print axioms sum_reachesOneModCount_le
#print axioms reachesOneModCount_split_parity
#print axioms mul2Mod3Pow
#print axioms inv2Mod3Pow
#print axioms oddTargetMod3Pow
#print axioms invWordApply
#print axioms invWordAffine
#print axioms mul2Mod3Pow_lt
#print axioms inv2Mod3Pow_lt
#print axioms mul2_inv2Mod3Pow
#print axioms inv2_mul2Mod3Pow
#print axioms inv2Mod3Pow_mod_three_ne_zero
#print axioms mul2Mod3Pow_mod_three_ne_zero
#print axioms oddTargetMod3Pow_lt
#print axioms oddTargetMod3Pow_mod_three
#print axioms oddTargetMod3Pow_ge_two
#print axioms oddTargetMod3Pow_mod_nine
#print axioms oddTargetMod3Pow_inv
#print axioms oddTargetMod3Pow_of_mod_nine
#print axioms reachesOneEvenModCount_eq_mod3Pow
#print axioms reachesOneModCount_ge_inv2_mod3Pow
#print axioms sum_reachesOneOddModCount_fiber_eq_mod3Pow
#print axioms reachesOneModCount_fiber_exact_mod3Pow
#print axioms invWordAffine_fst_snd
#print axioms invWordApply_pos
#print axioms compIter_invWordApply
#print axioms invWordApply_reachesOne
#print axioms invWordApply_affine
#print axioms invWordApply_injective
#print axioms invWordApply_le_of_mul_le
#print axioms invWordApply_disjoint_of_prefixFree
#print axioms reachesOneModCount_ge_sum_prefixFree
#print axioms krasikov_positive_branch_growth
#print axioms krasikov_discrete_mellin_growth
#print axioms krasikov_mod3pow_diff_ineq
#print axioms KrasikovMod3Cert
#print axioms KrasikovMod3Cert.check
#print axioms krasikov_mod3_cert_sound
#print axioms krasikovCertMod9
#print axioms krasikovCertMod27
#print axioms reachesOneCount_lower_bound_krasikov_1989
#print axioms reachesOneCount_lower_bound_mod27
#print axioms TriTree
#print axioms natMin
#print axioms natMin_eq_min
#print axioms TriTree.getAux
#print axioms TriTree.get
#print axioms TriTree.min3
#print axioms next4
#print axioms r1
#print axioms r3
#print axioms KrasikovCert
#print axioms KrasikovCert.checkParams
#print axioms checkIdx
#print axioms checkRange
#print axioms TriTree.get_succ_node
#print axioms three_mul_pow_sub_one
#print axioms three_mul_pow_sub_two
#print axioms TriTree.min3_eq_min_get
#print axioms TriTree.get_succ_leaf
#print axioms checkRange_sound
#print axioms checkRange_append
#print axioms checkRange_append3
#print axioms next4_lt
#print axioms r1_lt
#print axioms r3_lt
#print axioms three_mul_next4_add_two
#print axioms three_mul_next4_add_two_eq_mul2_mul2
#print axioms inv2_inv2_three_mul_next4_add_two
#print axioms next4_mod_three_of_mod_three_eq_one
#print axioms next4_bijective
#print axioms r1_three_mul_bijective
#print axioms r3_three_mul_add_two_bijective
#print axioms oddTargetMod3Pow_inv2_r1
#print axioms oddTargetMod3Pow_r3
#print axioms liftMin3
#print axioms liftMin3_le
#print axioms liftMin3_nonneg
#print axioms liftMin3_le_bound
#print axioms krasikov_two_step_weighted_ineq
#print axioms krasikov_two_step_mellin_growth
#print axioms reachesOneCount_explicit_lower_bound_of_cert_forall
#print axioms reachesOneCount_explicit_lower_bound_of_cert
#print axioms reachesOneCount_lower_bound_of_cert_forall
#print axioms reachesOneCount_lower_bound_of_cert
#print axioms TriTree.checkZipMin3
#print axioms TriTree.checkZipMin3_node
#print axioms TriTree.checkZipMin3_sound
#print axioms checkRowW
#print axioms checkSubW
#print axioms checkSubW_node
#print axioms checkSubW_sound
#print axioms checkIdx_forall_of_checkSubW
#print axioms reachesOneCount_explicit_lower_bound_of_cert_wtree
#print axioms reachesOneCount_lower_bound_of_cert_wtree
#print axioms krasikovTriCert_k2
#print axioms krasikovTriCert_k3
#print axioms reachesOneCount_lower_bound_tri_k2
#print axioms reachesOneCount_lower_bound_tri_k3
#print axioms piStarSet
#print axioms piStar
#print axioms convergentClass
#print axioms phiK
#print axioms reachesOne_pow_two
#print axioms compIter_pos_of_pos
#print axioms reachesOne_of_compIter
#print axioms piStar_pos_of_le
#print axioms piStar_le_reachesOneCount
#print axioms two_pow_two_mul_three_pow_hensel
#print axioms two_primitive_root_three_pow
#print axioms convergentClass_nonempty
#print axioms compIter_ne_self_of_reachesOne
#print axioms phiK_attained
#print axioms phiK_le_piStar
#print axioms phiK_pos
#print axioms phiK_diff_ineq_D2
#print axioms phiK_diff_ineq_D1
#print axioms phiK_diff_ineq_D3
#print axioms krasikov_lagarias_thm21
#print axioms piStar_lower_bound_of_cert_forall
#print axioms piStar_lower_bound_of_cert
#print axioms piStar_lower_bound_of_cert_wtree
#print axioms reachesOneCount_crisp_lower_bound_of_cert_forall
#print axioms reachesOneCount_crisp_lower_bound_of_cert_wtree
#print axioms piStar_lower_bound_tri_k3
#print axioms klOpTwo
#print axioms krasikov_lagarias_averaging_ineq
#print axioms krasikov_lagarias_no_lambda_two

/-! ## 42. Canonical Statement Confirmation & Axiom Audit (`Collatz.KrasikovCert` — Pure-Kernel New World Record `γ = 213/250 = 0.852`) -/

section KrasikovWorldRecordAudit

open scoped Classical

/-- Fully unfolded raw Lean/Mathlib statement of the new world-record `ReachesOne` lower bound
(`γ = 213/250 = 0.852`, beating Krasikov–Lagarias 2003's `0.84` by `+0.012`), proved definitionally
equal to `reachesOneCount_lower_bound_0852` with zero custom wrappers, zero hidden hypotheses,
zero `native_decide`, zero `Lean.ofReduceBool`, and strictly standard Lean axioms. -/
theorem canonical_reachesOne_world_record_0852 :
    ∃ c : ℝ, 0 < c ∧
      ∀ X : ℕ, 1 ≤ X →
        c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤
          (((Finset.Icc 1 X).filter
            (fun n => ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1)).card : ℝ) :=
  reachesOneCount_lower_bound_0852

end KrasikovWorldRecordAudit

example : ∀ X : ℕ, 1 ≤ X →
    (4000 : ℝ) / (32 * 582404) * (X : ℝ) ^ ((213 : ℝ) / 250) ≤ (reachesOneCount X : ℝ) :=
  reachesOneCount_crisp_lower_bound_0852

example : ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
    c * (X : ℝ) ^ ((17 : ℝ) / 20) ≤ (reachesOneCount X : ℝ) :=
  reachesOneCount_lower_bound_085

example : ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X →
    c * (X : ℝ) ^ ((21 : ℝ) / 25) ≤ (reachesOneCount X : ℝ) :=
  reachesOneCount_lower_bound_krasikov_lagarias_2003

#print axioms canonical_reachesOne_world_record_0852
#print axioms cert12
#print axioms cert12_checkParams
#print axioms cert12_checkZip
#print axioms slice12_0_ok
#print axioms slice12_1_ok
#print axioms slice12_2_ok
#print axioms slice12_3_ok
#print axioms slice12_4_ok
#print axioms slice12_5_ok
#print axioms slice12_6_ok
#print axioms slice12_7_ok
#print axioms slice12_8_ok
#print axioms cert12_checkSubW
#print axioms piStar_lower_bound_0852
#print axioms piStar_lower_bound_085
#print axioms reachesOneCount_crisp_lower_bound_0852
#print axioms reachesOneCount_lower_bound_0852
#print axioms reachesOneCount_crisp_lower_bound_085
#print axioms reachesOneCount_lower_bound_085
#print axioms reachesOneCount_lower_bound_krasikov_lagarias_2003

end CollatzAudit
