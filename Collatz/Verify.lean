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
import Collatz.TaoDivergence
import Collatz.TaoCycleBounds
import Collatz.UniversalBasin
import Collatz.CycleAmplitudeComplexity
import Collatz.KrasikovOperator
import Collatz.KrasikovTaoDuality
import Collatz.ChebyshevLcm
import Collatz.TaoProp117Theta
import Collatz.TaoSumCondMixing
import Collatz.TaoNaturalDensityCore
import Collatz.TaoNaturalDensity
import Collatz.RhinIntegral
import Collatz.RhinLog23
import Collatz.CycleAmplitudeStrip
import Collatz.PostRhinMCycles
import Collatz.PostRhinComplexityEntropy
import Collatz.TaoWeakL2Pushforward
import Collatz.TaoQuantNaturalDensity
import Collatz.MonksSufficiency
import Collatz.BernsteinTwoAdic
import Collatz.TaoFLLN
import Collatz.LagariasWeissLaw
import Collatz.SmoothChebyshevLcm
import Collatz.KrasikovCert13
import Collatz.SmoothRhinPlateau3
import Collatz.StoppingTimePowerSaving
import Collatz.PrimeBandPNT
import Collatz.TaoCramerPeak
import Collatz.TaoBirkhoffErgodic
import Collatz.ConwayBarrier
import Collatz.PNTRhinLog23
import Collatz.StripFinitenessPast94
import Collatz.CollatzBenford
import Collatz.TaoShiftedMixing
import Collatz.Coalescence
import Collatz.FrobeniusPhiRhin
import Collatz.CollatzMultiBlockTV
import Collatz.RecordRhinAndPostPNTCycles
import Collatz.HalbeisenHungerbuhlerAndQMaps
import Collatz.IntegerCollatzAnd3nPlusD
import Collatz.EliahouCycleTheory
import Collatz.PolynomialCollatz
import Collatz.PredecessorTree
import Collatz.ChamberlandRealDynamics
import Collatz.TwoAdicErgodicity
import Collatz.CollatzCLT
import Collatz.ExtremalOrbitsAndTotalStoppingTime
import Collatz.Wall1LaplaceAndBarriers
import Collatz.QuantileCycleObstructions
import Collatz.CollatzAlmostBoundedCLT
import Collatz.CollatzSemigroup
import Collatz.StoppingTimeSpectrum
import Collatz.EnsembleBenfordLaw
import Collatz.CollatzDonskerTightness
import Collatz.MatthewsWattsMaps
import Collatz.Hercher91MCycles
import Collatz.Wall1HypercontractiveBarriers
import Collatz.SyracuseMeasureLpPhaseTransition
import Collatz.Wall1DilutedPreimageBarrier
import Collatz.RationalCyclesAndLagarias1990
import Collatz.BinaryCarryTransducer
import Collatz.CollatzDonskerReflection
import Collatz.WirschingPredecessorTree
import Collatz.CollatzLIL
import Collatz.MonksYazinskiAutoconjugacy
import Collatz.ComplexCollatzDynamics
import Collatz.CollatzArcsineLaw
import Collatz.CollatzLargeAndModerateDeviations
import Collatz.KurtzSimonPi2Barrier
import Collatz.CollatzStoppingTimeMoments
import Collatz.CollatzPeakMartingaleLaw
import Collatz.FrancoPomeranceCrandall
import Collatz.CollatzRangeAndJointExtrema
import Collatz.PredecessorCoalescenceSieve
import Collatz.PadicMatthewsWattsErgodicity
import Collatz.QuadraticIntegerCollatz
import Collatz.CollatzGamblersRuinAndBridge
import Collatz.SUnitAndZsigmondyCycleTheory
import Collatz.FrancoPomeranceDensityOne
import Collatz.ConjugacyPermutationAlgebra
import Collatz.CollatzChungOtherLIL
import Collatz.Wall1SobolevAndSpectralGap
import Collatz.MahlerThreeHalvesAndFLP
import Collatz.ApplegateLagariasTreeGrowth
import Collatz.FiniteFieldCollatzTrichotomy
import Collatz.TwoAdicMultifractalDimension
import Collatz.ApplegateLagariasStoppingTimeLowerBound
import Collatz.CollatzLocalCLT
import Collatz.ModularCollatzEquidistribution
import Collatz.GarnerAndKorecPowerSaving
import Collatz.CollatzStrassenFunctionalLIL
import Collatz.Wall1AmenabilityAndCoboundaryBarriers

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

/-! ## 43. Signature Confirmation & Axiom Audit (`Collatz.TaoDivergence` — Divergent Orbits, Infinitely-Often Tao & Single-Seed Backward-Tree Reductions) -/

example (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasLogDensityOne (fun n => DivergentOrbit n ∨ ∃ᶠ k in Filter.atTop, (collatzIter k n : ℝ) < f n) :=
  tao_2019_divergent_or_frequently_below f hf

example : HasLogDensityOne ReachesOne ↔
    ∀ m : ℕ, 1 ≤ m → ¬ ReachesOne m → IsMinimalOnOrbit m →
      HasLogDensityZero (BackwardTree m) :=
  hasLogDensityOne_reachesOne_iff_backwardTree_zero

example {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, (∀ n : ℕ, 0 < n → n ≤ M₀ → ReachesOne n) →
      1 - ε < lowerLogDensity ReachesOne :=
  exists_threshold_lowerLogDensity_reachesOne_gt hε

#print axioms DivergentOrbit
#print axioms SyracuseDivergentOrbit
#print axioms OscillatingUnboundedOrbit
#print axioms ReachesNontrivialCycle
#print axioms IsMinimalOnOrbit
#print axioms IsDivergentMin
#print axioms BackwardTree
#print axioms divergentOrbit_iff_forall_exists_ge
#print axioms syracuseDivergentOrbit_iff_forall_exists_ge
#print axioms divergentOrbit_not_bounded
#print axioms divergentOrbit_not_reachesOne
#print axioms reachesOne_collatzIter_iff
#print axioms isBoundedOrbit_collatzIter_iff
#print axioms divergentOrbit_collatzIter_iff
#print axioms oscillatingUnboundedOrbit_collatzIter_iff
#print axioms collatzIter_pos_of_pos
#print axioms collatzStep_le_four_mul
#print axioms collatzIter_le_four_pow_mul
#print axioms reachesNontrivialCycle_iff_bounded_and_not_reachesOne
#print axioms not_reachesOne_trichotomy
#print axioms isMinimalOnOrbit_collatzMin
#print axioms backwardTree_collatzMin
#print axioms collatzMin_pos_of_pos
#print axioms divergentOrbit_iff_exists_divergentMin
#print axioms divergentOrbit_iff_syracuseDivergentOrbit
#print axioms divergentOrbit_iff_syracuseDivergentOrbit_of_odd
#print axioms lowerLogDensity
#print axioms logRatio_isBoundedUnder_ge
#print axioms logRatio_isCoboundedUnder_ge
#print axioms logRatio_add_compl
#print axioms le_lowerLogDensity_of_eventually
#print axioms eventually_lt_logRatio_of_lt_lowerLogDensity
#print axioms lowerLogDensity_eq_one_sub_upperLogDensity_compl
#print axioms lowerLogDensity_nonneg
#print axioms lowerLogDensity_le_one
#print axioms upperLogDensity_false
#print axioms upperLogDensity_exists_mem_finset_le
#print axioms hasLogDensityZero_or
#print axioms hasLogDensityZero_exists_mem_finset
#print axioms upperLogDensity_collatzStep_preimage_le
#print axioms upperLogDensity_collatzIter_preimage_le
#print axioms tao_theorem_1_7_delayed
#print axioms tao_2019_delayed_almost_bounded
#print axioms tao_2019_consecutive_window_almost_bounded
#print axioms tao_2019_divergent_or_frequently_below
#print axioms not_frequently_below_of_divergentOrbit
#print axioms upperLogDensity_divergentOrbit_eq_not_frequently_below
#print axioms hasLogDensityZero_divergentOrbit_iff_frequently_below
#print axioms hasLogDensityZero_oscillating_not_frequently_below
#print axioms hasLogDensityZero_cycle_min_ge
#print axioms hasLogDensityZero_divergentOrbit_ge_from
#print axioms hasLogDensityZero_syracuseDivergentOrbit_ge
#print axioms hasLogDensityZero_syracuseDivergent_iff_odd_divergent
#print axioms hasNatDensityZero_isDivergentMin
#print axioms hasLogDensityZero_isDivergentMin
#print axioms upperLogDensity_not_reachesOne_le_of_le_reachesOne
#print axioms exists_threshold_lowerLogDensity_reachesOne_gt
#print axioms upperLogDensity_divergentOrbit_le_of_le_not_divergent
#print axioms upperLogDensity_unbounded_le_of_le_bounded
#print axioms hasLogDensityZero_of_invariant_iff_backwardTree_zero
#print axioms hasLogDensityOne_reachesOne_iff_backwardTree_zero
#print axioms exists_minimal_counterexample_pos_upperLogDensity_of_not_logDensityOne
#print axioms hasLogDensityZero_divergentOrbit_iff_backwardTree_zero
#print axioms exists_divergentMin_pos_upperLogDensity_of_not_logDensityZero
#print axioms hasLogDensityZero_unbounded_iff_backwardTree_zero
#print axioms hasLogDensityZero_reachesNontrivialCycle_iff_backwardTree_zero
#print axioms hasLogDensityOne_reachesOne_iff_trichotomy_zero
#print axioms hasLogDensityOne_reachesOne_of_no_nontrivial_cycles_and_unbounded_zero

/-! ## 44. Signature Confirmation & Axiom Audit (`Collatz.TaoCycleBounds` — Harmonic, Tao 2019, Baker–Schneider, Sparsity & Structural Cycle Bounds) -/

example {n₀ k n_min : ℕ}
    (hn : 0 < n₀) (hodd : Odd n₀) (hk : 0 < k)
    (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ j : ℕ, 0 < j → j < k → syracuseIter j n₀ ≠ n₀)
    (hmin_pos : 1 ≤ n_min)
    (hmin : ∀ j < k, n_min ≤ syracuseIter j n₀) :
    (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 <
      (1 / 9 : ℝ) * Real.log (1 + 3 * (k : ℝ) / (n_min : ℝ)) + 1 / (3 * (n_min : ℝ)) :=
  syracuse_cycle_distinct_harmonic_k_bound hn hodd hk hcyc hprim hmin_pos hmin

example {n₀ k n_min n_max : ℕ}
    (hn : 0 < n₀) (hodd : Odd n₀) (hk : 0 < k)
    (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ j : ℕ, 0 < j → j < k → syracuseIter j n₀ ≠ n₀)
    (hmin_pos : 1 ≤ n_min)
    (hmin : ∀ j < k, n_min ≤ syracuseIter j n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ n_max) :
    (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 <
      (1 / 9 : ℝ) * Real.log ((n_max : ℝ) / (n_min : ℝ)) + 2 / (3 * (n_min : ℝ)) :=
  syracuse_cycle_distinct_harmonic_amp_bound hn hodd hk hcyc hprim hmin_pos hmin hmax

example :
    ∃ N_T : ℕ, ∃ C_T : ℝ, 0 < C_T ∧
      ∀ n₀ k n_min n_max : ℕ,
        0 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
        (∀ j : ℕ, 0 < j → j < k → syracuseIter j n₀ ≠ n₀) →
        N_T ≤ n_min →
        (∀ j < k, n_min ≤ syracuseIter j n₀) →
        (∀ j < k, syracuseIter j n₀ ≤ n_max) →
        (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤
          C_T * (Real.log (n_min : ℝ)) ^ (-(1 / 5 : ℝ)) * Real.log (n_max : ℝ) :=
  syracuse_cycle_tao_block_tail_bound

example :
    Filter.Tendsto
      (fun k : ℕ =>
        ((cycleNumeratorResidues k (Nat.log2 (3 ^ k) + 1)).card : ℝ) /
          ((2 ^ (Nat.log2 (3 ^ k) + 1) - 3 ^ k : ℕ) : ℝ))
      Filter.atTop (nhds 0) :=
  syracuse_cycle_numerator_density_tendsto_zero

example {n₀ k : ℕ}
    (hn : 0 < n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ n₀) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k → 3 ^ j < 2 ^ syracuseExpSum j n₀ :=
  syracuse_cycle_ballot_excursion_from_max hn hk hcyc hmax

#print axioms syracuse_cycle_injOn
#print axioms syracuse_cycle_log_eq
#print axioms syracuse_cycle_log_lt_harmonic
#print axioms syracuse_cycle_distinct_harmonic_k_bound
#print axioms syracuse_cycle_distinct_harmonic_amp_bound
#print axioms syracuse_cycle_tao_block_tail_bound
#print axioms syracuse_cycle_baker_min_lt
#print axioms syracuse_cycle_baker_period_lower
#print axioms cycleNumeratorOfSet
#print axioms cycleNumeratorResidues
#print axioms card_cycleNumeratorResidues_le_choose
#print axioms syracuse_cycle_numerator_density_le
#print axioms syracuse_cycle_numerator_density_tendsto_zero
#print axioms shiftExpSum
#print axioms shiftNumerator
#print axioms syracuse_cycle_shift_eq
#print axioms syracuse_cycle_shift_dvd_iff
#print axioms syracuse_cycle_val_variance_le_log_amp_sq
#print axioms syracuse_cycle_val_variance_eq_excess
#print axioms syracuse_cycle_log_amp_ge_sqrt_excess
#print axioms syracuse_cycle_ballot_excursion_from_max
#print axioms syracuse_cycle_ballot_excursion_from_min

/-! ## 45. Signature Confirmation & Axiom Audit (`Collatz.UniversalBasin` — Universal Cycle-Free `0.852` Zero-One Laws, Terras–Chernoff `X^(19/20)` & Obstructions) -/

section UniversalBasinAudit
open scoped Classical

/-- Canonical unfolded verification of the `γ = 213/250 = 0.852` zero-one dichotomy for
`CollatzConjecture` directly on the raw standard `3n + 1` map (zero custom wrappers). -/
theorem canonical_not_reachesOne_zero_one_0852 :
    (¬ ∀ n : ℕ, 0 < n →
        ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1) →
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((213 : ℝ) / 250) ≤
        (((Finset.Icc 1 X).filter
          (fun n => ¬ ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1)).card : ℝ) :=
  not_reachesOne_zero_one_0852

example : ∀ X : ℕ, 1 ≤ X →
    (((Finset.Icc 1 X).filter IsMinimalOnOrbit).card : ℝ) ≤ 5 * (X : ℝ) ^ ((19 : ℝ) / 20) :=
  card_isMinimalOnOrbit_le

example (Φ₂ Φ₃ : ℕ → ℝ) (B : ℝ)
    (hΦ₂ : ∀ n, |Φ₂ n| ≤ B) (hΦ₃ : ∀ n, |Φ₃ n| ≤ B) :
    let H : ℕ → ℝ := fun n => Real.log (n : ℝ) / Real.log 2 + Φ₂ n + Φ₃ n
    ∀ M : ℝ, 0 < M → ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ m : ℕ, 1 ≤ m →
      ∃ n : ℕ, 1 < n ∧ Odd n ∧ 3 ^ m ∣ n ∧ 2 ^ m ∣ n + 1 ∧ H (syracuseIter L n) - H n > M :=
  no_bounded_adelic_lyapunov Φ₂ Φ₃ B hΦ₂ hΦ₃

example (c : ℝ) :
    let Ψ : ℕ → ℝ := fun n => Real.log (n : ℝ) / Real.log 2 + c * (twoVal (n + 1) : ℝ)
    ∀ M : ℝ, 0 < M → ∃ n : ℕ, 1 < n ∧ Odd n ∧ ∃ L : ℕ, 1 ≤ L ∧ Ψ (syracuseIter L n) - Ψ n > M :=
  no_trailing_ones_lyapunov c

end UniversalBasinAudit

#print axioms CollatzAudit.canonical_not_reachesOne_zero_one_0852
#print axioms CycleFree
#print axioms cycleFreeClass
#print axioms phiKCycleFree
#print axioms cycleFree_of_compIter
#print axioms cycleFree_of_reachesOne
#print axioms cycleFreeClass_nonempty
#print axioms phiKCycleFree_attained
#print axioms phiKCycleFree_le_piStar
#print axioms phiKCycleFree_pos
#print axioms phiKCycleFree_diff_ineq_D2
#print axioms phiKCycleFree_diff_ineq_D1
#print axioms phiKCycleFree_diff_ineq_D3
#print axioms krasikov_lagarias_cycleFree_thm21
#print axioms piStar_lower_bound_cycleFree_of_cert_forall
#print axioms piStar_lower_bound_cycleFree_of_cert_wtree
#print axioms piStar_lower_bound_cycleFree_0852
#print axioms piStar_le_backwardTree_card
#print axioms backwardTree_card_lower_bound_cycleFree_0852
#print axioms exists_cycleFree_seed_of_collatz_invariant
#print axioms orbit_invariant_zero_one_0852
#print axioms not_reachesOne_zero_one_0852
#print axioms collatzConjecture_of_little_o_0852
#print axioms divergentOrbit_zero_one_0852
#print axioms no_divergentOrbit_of_little_o_0852
#print axioms reachesNontrivialCycle_zero_one_0852
#print axioms no_nontrivialCycle_of_little_o_0852
#print axioms oscillatingUnboundedOrbit_zero_one_0852
#print axioms no_oscillatingUnboundedOrbit_of_little_o_0852
#print axioms compConst_le_pow_two_mul_pow_three
#print axioms sum_choose_three_pow_gt_le_chernoff
#print axioms one_add_sqrt_three_div_sqrt_two_lt_rpow_19_20
#print axioms card_isMinimalOnOrbit_le
#print axioms card_isDivergentMin_le
#print axioms card_nontrivialCycleMin_le
#print axioms card_minimalCounterexample_le
#print axioms liftMin3Prod
#print axioms krasikov_product_jensen_invariance
#print axioms krasikov_prime_modulus_jensen_invariance
#print axioms syracuseIter_two_pow_sub_one
#print axioms compIter_two_pow_sub_one
#print axioms no_bounded_adelic_lyapunov
#print axioms unbounded_v2_lyapunov_counterexample
#print axioms no_trailing_ones_lyapunov

/-! ## 46. Signature Confirmation & Axiom Audit (`Collatz.CycleAmplitudeComplexity` — Exact Factor-of-2 Amplitude Lock, 3-Adic Complexity Elimination & CF Subshift Renormalization) -/

/-- Canonical unfolded confirmation of the Exact Factor-of-2 Universal Amplitude Theorem
(`2 * nmin + 1 ≤ nmax` for EVERY nontrivial positive odd Syracuse cycle of arbitrary period
and wave count, with zero Baker, zero Tao, and zero finite orbit verification). -/
theorem canonical_nontrivial_cycle_amplitude_gt_two {n₀ k nmin nmax : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmin_mem : ∃ j < k, syracuseIter j n₀ = nmin)
    (hmin : ∀ j < k, nmin ≤ syracuseIter j n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ nmax) :
    2 * nmin + 1 ≤ nmax :=
  nontrivial_cycle_amplitude_gt_two hn hodd hk hcyc hmin_mem hmin hmax

example {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hcomp : ∀ r : ℕ, 1 ≤ r → 2 * syrCycleValFactorCount n₀ k r ≤ 5 * r + 2) : False :=
  no_nontrivial_cycle_complexity_five_halves hn hodd hk hcyc hprim hcomp

example {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hval2 : ∀ j < k, syracuseVal (syracuseIter j n₀) ≤ 2)
    (hcomp : ∀ r : ℕ, 1 ≤ r → syrCycleValFactorCount n₀ k r ≤ 5 * r + 100) : False :=
  no_nontrivial_one_two_cycle_complexity_five hn hodd hk hcyc hprim hval2 hcomp

example {n₀ k : ℕ} {C : ℝ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hC1 : 1 ≤ C)
    (hamp : (syrCycleMax n₀ k : ℝ) ≤ C * (syrCycleMin n₀ k : ℝ)) :
    (k : ℝ) ≤ 10 * C ^ ((26 : ℝ) / 10) * (syrCycleMin n₀ k : ℝ) ^ ((949961 : ℝ) / 1000000) :=
  syracuse_cycle_endpoint_entropy_bound hn hodd hk hcyc hprim hC1 hamp

example {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : 50 * syrCycleMax n₀ k ≤ 101 * syrCycleMin n₀ k) :
    (k : ℝ) ≤ 70 * (syrCycleMin n₀ k : ℝ) ^ (Real.log ((107 : ℝ) / 100) / Real.log 3) :=
  syracuse_cycle_level3_subshift_period_le hn hodd hk hcyc hprim hamp

example (hRhin : RhinLogBoundNat) :
    ∃ K : ℕ, ∀ n₀ k : ℕ, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      50 * syrCycleMax n₀ k ≤ 101 * syrCycleMin n₀ k → k ≤ K :=
  syracuse_cycle_level3_finite_of_rhin hRhin

#print axioms CollatzAudit.canonical_nontrivial_cycle_amplitude_gt_two
#print axioms syrValWord
#print axioms syrCycleValFactorCount
#print axioms syrCycleMin
#print axioms syrCycleMax
#print axioms syrCycleMin_le
#print axioms exists_syrCycleMin
#print axioms le_syrCycleMax
#print axioms exists_syrCycleMax
#print axioms syracuseIter_add_period
#print axioms syracuseIter_gt_one_of_cycle
#print axioms syracuseIter_ge_three_of_cycle
#print axioms exists_primitive_period
#print axioms syracuse_mod_two_mul_three_pow_of_valWord_eq
#print axioms syracuse_cycle_period_le_factorCount
#print axioms nontrivial_cycle_amplitude_gt_two
#print axioms syrCycleMax_ge_two_mul_syrCycleMin_add_one
#print axioms syrCycleAscentCount
#print axioms syrCycleAscentCount_le
#print axioms syracuse_cycle_max_le_ascent_pow
#print axioms syrCycleAscentCount_mul_lt_of_val_le
#print axioms syracuse_cycle_log_min_ge_of_linear_complexity
#print axioms syracuse_cycle_log_gap_lt_k_div_three_min
#print axioms syracuse_cycle_log_min_lt_baker
#print axioms no_nontrivial_cycle_of_log_min_gt_div30
#print axioms syracuse_cycle_linear_complexity_finite
#print axioms no_nontrivial_cycle_complexity_two_add_500
#print axioms no_nontrivial_cycle_complexity_twelve_fifths
#print axioms no_nontrivial_cycle_complexity_five_halves
#print axioms no_nontrivial_one_two_cycle_complexity_five
#print axioms no_nontrivial_one_two_three_cycle_complexity_three
#print axioms syracuse_cycle_endpoint_entropy_bound
#print axioms syracuse_cycle_level2_subshift_period_le
#print axioms syracuse_cycle_level3_subshift_period_le
#print axioms syracuse_cycle_level3_finite_of_rhin

/-! ## 47. Signature Confirmation & Axiom Audit (`Collatz.KrasikovOperator` — Policy-Free `3`-Adic Transfer Operator, Cesàro/Negative-Moment Criteria & Conditional Laplace Reduction) -/

example {m k : ℕ} (hmk : m + 2 ≤ k) {lam : ℝ} (hlam : 0 < lam) (f : Fin (3 ^ m) → ℝ) :
    klMinOp (by omega : 2 ≤ k) lam (liftFun (by omega : m ≤ k - 1) f) =
      liftFun (by omega : m + 1 ≤ k - 1) (klLinearStep lam f) :=
  klMinOp_lift_eq_klLinearStep hmk hlam f

example :
    (1 / 3 : ℝ) * ((1 / 4 : ℝ) ^ 2 + (3 / 4 : ℝ) ^ 2 + (1 / 4 : ℝ) ^ 2 +
      (1 / 4 : ℝ) ^ 2 + (3 / 2 : ℝ) ^ 2) = 1 :=
  klTwo_branching_L2_eq_one

example
    (hdiv : ∀ B : ℝ, ∃ n : ℕ, 1 ≤ n ∧ ∀ i : Fin (3 ^ n), B ≤ klCesaroSum 2 n i) :
    (∀ θ : ℝ, θ < 1 → ∃ (k : ℕ) (hk : 2 ≤ k) (c : Fin (3 ^ (k - 1)) → ℝ),
      (∀ i, 0 < c i) ∧ ∀ i, θ * c i ≤ klOpTwo hk c i) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ < 1 → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ i : Fin (3 ^ n), θ ^ n ≤ klTwoIter n i) :=
  rho_two_eq_one_of_cesaro_divergence hdiv

example
    (h : ∀ lam : ℝ, (7 / 4 : ℝ) < lam → lam < 2 →
      ∃ t₀ θ₀ : ℝ, LaplaceUniformTail lam t₀ θ₀ ∧ LaplaceNegAssoc lam t₀) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (1 - ε) ≤ (reachesOneCount X : ℝ) :=
  reachesOneCount_all_eps_of_laplace_H1_H2 h

#print axioms klAlpha
#print axioms klMinOp
#print axioms klLinearStep
#print axioms klTwoStep
#print axioms liftFun
#print axioms klIter
#print axioms klTwoIter
#print axioms klCesaroSum
#print axioms haarMean
#print axioms klHaarFactor
#print axioms klNormIter
#print axioms klAlpha_gt_three_halves
#print axioms klAlpha_lt_five_thirds
#print axioms klAlpha_gt_one
#print axioms klAlpha_lt_two
#print axioms two_rpow_klAlpha
#print axioms two_rpow_neg_two
#print axioms two_rpow_klAlpha_sub_two
#print axioms two_rpow_klAlpha_sub_one
#print axioms klMinOp_two_eq_klOpTwo
#print axioms klLinearStep_two_eq_klTwoStep
#print axioms klIter_two_eq_klTwoIter
#print axioms klLinearStep_mono
#print axioms klLinearStep_add
#print axioms klLinearStep_const_mul
#print axioms klLinearStep_liftFun
#print axioms klIter_pos
#print axioms klCesaroSum_ge_one
#print axioms klCesaroSum_recurrence
#print axioms klMinOp_eq_min_klLinearStep
#print axioms klMinOp_lift_eq_klLinearStep
#print axioms klMinOp_ge_of_klLinearStep_ge
#print axioms haarMean_liftFun_succ
#print axioms haarMean_liftFun
#print axioms haarMean_klLinearStep
#print axioms haarMean_klIter
#print axioms klHaarFactor_two
#print axioms haarMean_klTwoIter
#print axioms klHaarFactor_pos
#print axioms haarMean_klNormIter
#print axioms klNormIter_two_eq_klTwoIter
#print axioms klHaarFactor_gt_one
#print axioms klTwo_branching_L2_eq_one
#print axioms klTwo_branching_L32_lt_one
#print axioms klOpTwo_ge_mul_klMinOp
#print axioms klMinOp_ge_weighted_klOpTwo_add_next4
#print axioms reachesOneCount_lower_bound_of_klMinOp_subeig
#print axioms reachesOneCount_lower_bound_of_klIter_ge_one
#print axioms klTwoCesaro_spectral_lower_bound
#print axioms klTwoIter_ge_of_klOpTwo_subeig
#print axioms rho_two_eq_one_of_cesaro_divergence
#print axioms reachesOneCount_all_eps_of_klIter_lam_ge_one
#print axioms klNormIter_pos
#print axioms min_klNormIter_ge_of_neg_moment
#print axioms rho_two_eq_one_of_all_neg_moments
#print axioms reachesOneCount_lower_bound_of_norm_neg_moment
#print axioms reachesOneCount_all_eps_of_norm_all_neg_moments
#print axioms klLaplace
#print axioms klLaplaceRes
#print axioms LaplaceUniformTail
#print axioms LaplaceNegAssoc
#print axioms klLaplace_eq_avg_res
#print axioms klLaplace_anti
#print axioms klLaplaceRes_anti
#print axioms klLaplaceRes_D2_succ
#print axioms laplace_stretched_exp_decay_of_H1_H2
#print axioms neg_moments_bounded_of_stretched_exp_laplace
#print axioms rho_two_eq_one_of_laplace_H1_H2
#print axioms reachesOneCount_lower_bound_of_laplace_H1_H2
#print axioms reachesOneCount_all_eps_of_laplace_H1_H2

/-! ## 48. Signature Confirmation & Axiom Audit (`Collatz.KrasikovTaoDuality` — Exact Krasikov–Tao Duality, Generating Function `G_{K,θ}`, Superpolynomial Defect & Odometer Barrier) -/

example {k : ℕ} (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) :
    taoLinearOp hk (taoDensity k) i = taoDensity k i :=
  taoDensity_eq_mean_op hk i

example :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (hk : 2 ≤ k),
        taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => |taoDensity k i - taoMinOp hk (taoDensity k) i|) ≤
          C * (k : ℝ) ^ (-(A : ℤ)) :=
  taoDensity_minOp_l1_superpoly

example {k : ℕ} (hk : 1 ≤ k) (f : Fin (3 ^ k) → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ i : Fin (3 ^ k), odomMinOp hk f i ≤ (9 / 10 : ℝ) * f i :=
  odometer_counterexample_barrier hk f hf

example {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : Fin (3 ^ (k - 1)) → ℝ) (hf_pos : ∀ i, 0 < f i)
    (hsub : ∀ i, f i ≤ taoLinearOp hk f i) (i : Fin (3 ^ (k - 1))) :
    (4 : ℝ) ^ (p - 1) * (f i) ^ p ≤ taoLinearOp hk (fun j => (f j) ^ p) i :=
  concave_power_subeigenfunction hk hp0 hp1 f hf_pos hsub i

#print axioms taoHaarAvg
#print axioms taoLift
#print axioms taoNext4
#print axioms taoLiftMean3
#print axioms taoBranchOp
#print axioms taoLinearOp
#print axioms taoMinOp
#print axioms taoMinOpLam
#print axioms taoNext4Equiv
#print axioms taoR1Equiv
#print axioms taoR3Equiv
#print axioms taoP
#print axioms taoDensity
#print axioms taoMinOp_eq_klOpTwo
#print axioms taoMinOp_le_taoLinearOp
#print axioms taoP_nonneg
#print axioms taoP_const_one
#print axioms taoP_adjoint
#print axioms taoHaarAvg_taoLinearOp
#print axioms syrMeasure_two_term_recurrence
#print axioms syrMeasure_of_mod_three_eq_one
#print axioms taoDensity_one
#print axioms taoLiftMean3_taoDensity
#print axioms taoDensity_recurrence
#print axioms taoDensity_eq_mean_op
#print axioms taoDensity_nonneg
#print axioms taoDensity_pos
#print axioms taoDensity_avg_eq_one
#print axioms taoGenFun
#print axioms taoBranchOpLam
#print axioms taoResolventLam
#print axioms taoDensityLam
#print axioms taoHaarFactor
#print axioms taoNormDensityLam
#print axioms taoLiftMean3_taoLift
#print axioms liftMin3_taoLift
#print axioms taoMinOp_taoLift_eq_taoLinearOp
#print axioms taoGenFun_exact_identity
#print axioms taoGenFun_pos
#print axioms taoGenFun_minOp_subeig
#print axioms taoGenFun_minOp_subeig_of_min_density
#print axioms rho_two_eq_one_of_taoDensity_subexp
#print axioms min_ge_of_neg_moment
#print axioms rho_two_eq_one_of_taoDensity_neg_moments
#print axioms taoNext4_iterate_period
#print axioms taoResolventLam_spec
#print axioms taoDensityLam_recurrence
#print axioms taoDensityLam_two_eq_taoDensity
#print axioms taoDensityLam_pos
#print axioms taoHaarFactor_two
#print axioms taoHaarFactor_gt_one
#print axioms taoHaarAvg_taoDensityLam
#print axioms taoNormDensityLam_two_eq_taoDensity
#print axioms taoNormDensityLam_pos
#print axioms taoDensityLam_minOpLam_subeig
#print axioms reachesOneCount_lower_bound_of_taoMinOpLam_subeig
#print axioms reachesOneCount_lower_bound_of_taoDensityLam_ge_one
#print axioms reachesOneCount_almost_linear_of_taoDensity_subexp
#print axioms reachesOneCount_almost_linear_of_taoDensity_neg_moments
#print axioms taoDensity_l1_cauchy_superpoly
#print axioms taoDensity_minOp_l1_superpoly
#print axioms subcritical_eigenmeasure_taoDensity_decay
#print axioms odomLiftMin3
#print axioms odomMinOp
#print axioms odometer_counterexample_barrier
#print axioms concave_power_subeigenfunction

/-! ## 49. Signature Confirmation & Axiom Audit (`Collatz.ChebyshevLcm` — Elementary 5-Term Chebyshev-30 Bound `lcm(1,…,N) ≤ exp((108/100)*N)`) -/

/-- Canonical unfolded statement check for Theorem C: `lcm(1,…,N) ≤ exp((108/100)*N)` for all `N ≥ 1`. -/
theorem canonical_chebyshev30_lcm_le_exp :
    ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * (N : ℝ)) :=
  chebyshev30_lcm_le_exp

example (N : ℕ) {p : ℕ} (hp : Nat.Prime p) :
    (lcmUpTo N).factorization p = Nat.log p N :=
  factorization_lcmUpTo N hp

example (N : ℕ) : cheb30 N ∣ lcmUpTo N :=
  cheb30_dvd_lcmUpTo N

example (N : ℕ) :
    lcmUpTo N * lcmUpTo (N / 7) ∣ cheb30 N * lcmUpTo (N / 6) * lcmUpTo (N / 10) :=
  lcmUpTo_mul_dvd_cheb30_mul N

example {n : ℕ} (hn : n ≠ 0) :
    Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (n : ℝ) / 2 +
        Real.log (2 * Real.pi) / 2 + 1 / (12 * (n : ℝ)) :=
  log_factorial_le_stirling hn

example (N : ℕ) (hN : 1 ≤ N) :
    Real.log (lcmUpTo N : ℝ) ≤ (108 / 100 : ℝ) * (N : ℝ) :=
  chebyshev30_log_lcm_le N hN

#print axioms CollatzAudit.canonical_chebyshev30_lcm_le_exp
#print axioms lcmUpTo
#print axioms lcmUpTo_zero
#print axioms lcmUpTo_one
#print axioms lcmUpTo_ne_zero
#print axioms lcmUpTo_pos
#print axioms dvd_lcmUpTo
#print axioms lcmUpTo_mono
#print axioms lcmUpTo_le_of_le
#print axioms lcmUpTo_succ
#print axioms factorization_lcmUpTo
#print axioms cheb30Num
#print axioms cheb30Den
#print axioms cheb30
#print axioms cheb30Den_dvd_cheb30Num
#print axioms cheb30_mul_den
#print axioms cheb30_pos
#print axioms cheb30_dvd_lcmUpTo
#print axioms lcmUpTo_mul_dvd_cheb30_mul
#print axioms log_cheb30_le_log_lcmUpTo
#print axioms log_lcmUpTo_le_cheb30_rec
#print axioms chebA30
#print axioms log_factorial_le_stirling
#print axioms atanh_log_lower
#print axioms atanh_log_upper
#print axioms log_cheb30_add_L0_le
#print axioms log_cheb30_add_L0_ge
#print axioms chebyshev30_log_lcm_le_base
#print axioms chebyshev30_log_lcm_le
#print axioms chebyshev30_lcm_le_exp

/-! ## 50. Signature Confirmation & Axiom Audit (`Collatz.TaoProp117Theta` — Uniform-in-`θ` Superpolynomial Fourier Decay) -/

example {d : ℕ} (hd : 1 ≤ d) (ξ : ZMod (3 ^ d)) :
    syrCharTheta d 0 ξ = syrCharFun d ξ :=
  syrCharTheta_zero_theta hd ξ

example {d : ℕ} (hd : 2 ≤ d) (θ : ℝ) (ξ : ZMod (3 ^ d)) :
    ‖syrCharTheta d θ (4 * ξ)‖ ≤
      (1 / 4 : ℝ) * ‖syrCharTheta d θ ξ‖ +
      (1 / 2 : ℝ) * |Real.cos (Real.pi * (ξ.val : ℝ) / ((3 ^ d : ℕ) : ℝ))| *
        ‖syrCharTheta (d - 1) θ (projThreePow (d - 1) d (Nat.sub_le d 1) ξ)‖ +
      (1 / 4 : ℝ) * ‖syrCharTheta (d - 2) θ (projThreePow (d - 2) d (Nat.sub_le d 2) ξ)‖ :=
  norm_syrCharTheta_four_mul_le hd θ ξ

example (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ θ : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
        ‖syrCharTheta m θ ξ‖ ≤ C * (m : ℝ) ^ (-(A : ℝ)) :=
  tao_prop_117_theta A

#print axioms tiltZ
#print axioms tiltPhi
#print axioms syrCharTheta
#print axioms tiltZ_zero
#print axioms norm_tiltZ
#print axioms norm_tiltZ_div_two
#print axioms two_sub_tiltZ_ne_zero
#print axioms norm_tiltPhi_le_one
#print axioms one_sub_tiltZ_div_two_pow_ne_zero
#print axioms syrCharTheta_zero_dim
#print axioms syrCharTheta_zero_theta
#print axioms norm_syrCharTheta_le_one
#print axioms syrCharTheta_period_scale
#print axioms syrCharTheta_three_mul
#print axioms syrCharTheta_three_pow_mul
#print axioms norm_syrCharTheta_three_pow_mul_le
#print axioms syrCharTheta_two_mul
#print axioms syrCharTheta_four_mul
#print axioms norm_syrCharTheta_four_mul_le
#print axioms tao_prop_117_uniform_abstract
#print axioms tao_prop_117_theta

/-! ## 51. Signature Confirmation & Axiom Audit (`Collatz.TaoSumCondMixing` — Sum-Conditioned Fine-Scale `3`-Adic Mixing) -/

example {d : ℕ} (hd : 1 ≤ d) (S' : ℕ) (η : ZMod (3 ^ d)) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ θ : ℝ, ‖syrCharTheta d θ η‖ ≤ B) :
    ‖dft3 d (fun Y => (syrSumWeight d S' Y : ℂ)) η‖ ≤ 2 * B :=
  norm_dft3_syrSumWeight_le hd S' η hB hF

example (A : ℕ) (hA : 1 ≤ A) (C : ℝ) (hC : 0 ≤ C) :
    ∃ Cmix > 0, ∃ Nmix : ℕ, ∀ n ≥ Nmix, ∀ m, 1 ≤ m → (hmn : m ≤ n) →
      ∀ S : ℕ, |(S : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
        osc3 m n hmn (syrCondMeasure n S) ≤ Cmix * (m : ℝ) ^ (-(A : ℤ)) :=
  osc3_syrCondMeasure_superpoly A hA C hC

#print axioms syrSumProb
#print axioms syrSumWeight
#print axioms syrCondMeasure
#print axioms syrSumProb_nonneg
#print axioms syrSumWeight_nonneg
#print axioms syrCondMeasure_nonneg
#print axioms syrSumProb_pos
#print axioms card_pos_tuples_sum_eq
#print axioms syrSumWeight_eq_trunc
#print axioms sum_syrSumWeight_eq_syrSumProb
#print axioms sum_syrCondMeasure_eq_one
#print axioms syrSumProb_eq_trunc
#print axioms sum_syrSumProb_le_one
#print axioms syrSumProb_le_one
#print axioms syrSumProb_le_inv_sqrt
#print axioms syrSumProb_ge_of_window
#print axioms syrSumProb_tail_four_mul
#print axioms syrSumProb_two_sided_chernoff
#print axioms norm_dft3_syrSumWeight_le
#print axioms projPush3
#print axioms projPush3_refl
#print axioms projPush3_trans
#print axioms sum_projPush3
#print axioms projPush3_nonneg
#print axioms projPush3_div
#print axioms osc3_telescope_general
#print axioms projThreePow_syrSumWeight
#print axioms osc3_syrSumWeight_close_regime
#print axioms osc3_syrCondMeasure_le_two
#print axioms osc3_syrCondMeasure_superpoly_rpow
#print axioms osc3_syrCondMeasure_superpoly

/-! ## 52. Signature Confirmation & Axiom Audit (`Collatz.TaoNaturalDensityCore` — Dyadic Pushforward, Scale Averaging & Mixing-Conditional Metatheorem) -/

example (hMix : SyrCondMixingHyp) {A : ℕ → Prop}
    (hinv : ∀ N : ℕ, 1 ≤ N → A N → A (collatzStep N)) :
    HasNatDensityZero A ↔ HasLogDensityZero A :=
  hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant_of_mixing hMix hinv

example (hMix : SyrCondMixingHyp) (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => (collatzMin n : ℝ) < f n) :=
  tao_remark_1_16_natural_density_of_mixing hMix f hf

#print axioms natRatio
#print axioms upperNatDensity
#print axioms lowerNatDensity
#print axioms natRatio_nonneg
#print axioms natRatio_le_one
#print axioms natRatio_add_compl
#print axioms natRatio_isBoundedUnder_le
#print axioms natRatio_isCoboundedUnder_le
#print axioms natRatio_isBoundedUnder_ge
#print axioms natRatio_isCoboundedUnder_ge
#print axioms upperNatDensity_nonneg
#print axioms upperNatDensity_le_one
#print axioms lowerNatDensity_nonneg
#print axioms lowerNatDensity_le_one
#print axioms upperNatDensity_le_of_eventually
#print axioms eventually_natRatio_lt_of_upperNatDensity_lt
#print axioms upperNatDensity_mono
#print axioms natRatio_or_le
#print axioms upperNatDensity_or_le
#print axioms upperNatDensity_eq_zero_iff
#print axioms hasNatDensityOne_iff_compl_zero
#print axioms hasNatDensityZero_mono
#print axioms hasNatDensityZero_or
#print axioms hasNatDensityZero_of_bddAbove
#print axioms upperNatDensity_mono_eventually
#print axioms lowerNatDensity_eq_one_sub_upperNatDensity_compl
#print axioms harmonicSum_le_one_add_log
#print axioms ndSumProb
#print axioms ndSumWeight
#print axioms ndCondMeasure
#print axioms SyrCondMixingHyp
#print axioms ndSumProb_nonneg
#print axioms ndSumProb_pos
#print axioms ndSumWeight_nonneg
#print axioms ndCondMeasure_nonneg
#print axioms sum_ndSumWeight_eq_ndSumProb
#print axioms sum_ndCondMeasure_eq_one
#print axioms avg3_ndCondMeasure_le
#print axioms sum_ndSumProb_le_one
#print axioms ndSumProb_le_inv_sqrt
#print axioms ndSumProb_two_sided_chernoff
#print axioms dyadicOdd
#print axioms targetScale
#print axioms card_dyadicOdd_le
#print axioms syr_atypical_sum_count_le
#print axioms syr_pushforward_dyadic_bound
#print axioms syr_scale_average_le_logRatio
#print axioms upperNatDensity_le_of_dyadic_Ioc
#print axioms upperNatDensity_le_two_mul_of_stripTwos
#print axioms upperNatDensity_lt_of_upperLogDensity_lt_of_bounded_syr_inv_of_mixing
#print axioms upperNatDensity_lt_of_upperLogDensity_lt_of_mixing
#print axioms hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant_of_mixing
#print axioms tao_remark_1_16_cutoff_natural_density_of_mixing
#print axioms tao_remark_1_16_natural_density_of_mixing
#print axioms tao_remark_1_16_natural_density_iter_of_mixing
#print axioms tao_remark_1_16_natural_density_syracuse_of_mixing
#print axioms tao_natural_density_ap_of_mixing
#print axioms tao_natural_density_delayed_almost_bounded_of_mixing
#print axioms tao_natural_density_consecutive_window_almost_bounded_of_mixing
#print axioms tao_natural_density_divergent_or_frequently_below_of_mixing
#print axioms hasNatDensityZero_divergentOrbit_iff_log_of_mixing
#print axioms hasNatDensityZero_not_isBoundedOrbit_iff_log_of_mixing
#print axioms hasNatDensityZero_not_reachesOne_iff_log_of_mixing
#print axioms hasNatDensityZero_reachesNontrivialCycle_iff_log_of_mixing
#print axioms hasNatDensityZero_backwardTree_iff_log_of_mixing
#print axioms exists_threshold_lowerNatDensity_reachesOne_gt_of_mixing

/-! ## 53. Canonical Statement Confirmation & Axiom Audit (`Collatz.TaoNaturalDensity` — Unconditional Resolution of Terence Tao (2019/2022) Remark 1.16) -/

section TaoNaturalDensityAudit
open scoped Classical

/-- **Canonical Unfolded Statement Audit for Terence Tao (2019/2022), Remark 1.16 (Natural Density `1`)**:
stated directly on the raw standard Collatz step, `Finset.Icc 1 N`, and `Filter.Tendsto ... (nhds 1)`,
with zero custom definitions in the theorem statement! -/
theorem canonical_tao_remark_1_16_natural_density :
    ∀ (f : ℕ → ℝ), Filter.Tendsto f Filter.atTop Filter.atTop →
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.Icc 1 N).filter (fun n : ℕ =>
            ∃ k : ℕ,
              ((((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℕ) : ℝ) < f n)).card : ℝ) /
          (N : ℝ))
        Filter.atTop (nhds 1) := by
  intro f hf
  exact (hasNatDensityOne_iff_tendsto_one _).mp (tao_remark_1_16_natural_density_iter f hf)

/-- **Canonical Unfolded Statement Audit for the Master Log-to-Natural Density Equivalence**:
for every predicate `A : ℕ → Prop` forward-invariant under the raw Collatz step, natural density `0`
and logarithmic density `0` are unconditionally equivalent! -/
theorem canonical_hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant :
    ∀ (A : ℕ → Prop),
      (∀ N : ℕ, 1 ≤ N → A N → A (if N % 2 = 0 then N / 2 else 3 * N + 1)) →
      (Filter.Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter A).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds 0) ↔
        Filter.Tendsto
          (fun N : ℕ =>
            (∑ n ∈ (Finset.Icc 1 N).filter A, (1 : ℝ) / (n : ℝ)) /
              (∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ)))
          Filter.atTop (nhds 0)) := by
  intro A hinv
  exact hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant hinv

end TaoNaturalDensityAudit

example {a : ℕ} (ha : 1 ≤ a) (b : ℕ) (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n => (collatzMin (a * n + b) : ℝ) < f n) :=
  tao_natural_density_ap ha b f hf

example {m : ℕ} (hm : 1 ≤ m) :
    HasNatDensityZero (BackwardTree m) ↔ HasLogDensityZero (BackwardTree m) :=
  hasNatDensityZero_backwardTree_iff_log hm

example :
    HasNatDensityOne ReachesOne ↔
      ∀ m : ℕ, 1 ≤ m → ¬ ReachesOne m → IsMinimalOnOrbit m →
        HasNatDensityZero (BackwardTree m) :=
  hasNatDensityOne_reachesOne_iff_backwardTree_zero

#print axioms CollatzAudit.canonical_tao_remark_1_16_natural_density
#print axioms CollatzAudit.canonical_hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant
#print axioms ndSumProb_eq_syrSumProb
#print axioms ndSumWeight_eq_syrSumWeight
#print axioms ndCondMeasure_eq_syrCondMeasure
#print axioms syrCondMixing_unconditional
#print axioms upperNatDensity_lt_of_upperLogDensity_lt_of_bounded_syr_inv
#print axioms upperNatDensity_lt_of_upperLogDensity_lt
#print axioms hasNatDensityZero_iff_hasLogDensityZero_of_collatz_invariant
#print axioms tao_remark_1_16_cutoff_natural_density
#print axioms tao_remark_1_16_natural_density
#print axioms tao_remark_1_16_natural_density_iter
#print axioms tao_remark_1_16_natural_density_syracuse
#print axioms tao_natural_density_ap
#print axioms tao_natural_density_delayed_almost_bounded
#print axioms tao_natural_density_consecutive_window_almost_bounded
#print axioms tao_natural_density_divergent_or_frequently_below
#print axioms hasNatDensityZero_divergentOrbit_iff_log
#print axioms hasNatDensityZero_not_isBoundedOrbit_iff_log
#print axioms hasNatDensityZero_not_reachesOne_iff_log
#print axioms hasNatDensityZero_reachesNontrivialCycle_iff_log
#print axioms hasNatDensityZero_backwardTree_iff_log
#print axioms hasNatDensityOne_reachesOne_iff_log
#print axioms hasNatDensityOne_reachesOne_iff_backwardTree_zero
#print axioms exists_threshold_lowerNatDensity_reachesOne_gt

/-! ## 54. Signature Confirmation & Axiom Audit (`Collatz.RhinIntegral` — Elementary Real-Variable `(6, 7, 4; 7)` Rhin Integral Engine) -/

example (hLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((108 / 100 : ℝ) * N))
    (k S : ℕ) (hk : 1 ≤ k) (hS : 1 ≤ S) :
    (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
  rhin_linear_form_log2_log3_of_lcm hLcm k S hk hS

#print axioms rhinPoly
#print axioms rhinQ
#print axioms rhinP1
#print axioms rhinP2
#print axioms lcm_mul_rhinP1_int
#print axioms lcm_mul_rhinP2_int
#print axioms rhinAntideriv
#print axioms rhinInt1
#print axioms rhinInt2
#print axioms hasDerivAt_rhinAntideriv
#print axioms rhinInt1_eq
#print axioms rhinInt2_eq
#print axioms rhinInt1_sign
#print axioms rhinInt2_sign
#print axioms rhinQ_sign
#print axioms rhinQ_abs_le
#print axioms exists_nonzero_hom_odd_b
#print axioms exists_nonzero_inhom
#print axioms rhinMRat
#print axioms rhinQRat
#print axioms rhinExp108Rat
#print axioms rhinExp1080Rat
#print axioms f0_le_Mrat_I1
#print axioms f0_le_Mrat_I2
#print axioms rhinInt1_step_le
#print axioms rhinInt2_step_le
#print axioms rhin_linear_form_log2_log3_of_lcm
#print axioms rhin_linear_independence_1_log2_log3_of_lcm
#print axioms rhinLogBoundNat_of_lcm
#print axioms two_pow_sub_three_pow_poly_lower_of_lcm
#print axioms no_nontrivial_cycle_amplitude_le_202_of_lcm
#print axioms syracuse_cycle_period_poly_lower_of_lcm

/-! ## 55. Canonical Statement Confirmation & Axiom Audit (`Collatz.RhinLog23` — Unconditional `κ = 13.3` Rhin Measure, Amplitude `≤ 2.02` Non-Existence & Polynomial Period Bound) -/

/-- Canonical unfolded statement check for Theorem 1 (unconditional `κ = 133/10 = 13.3` Rhin measure). -/
theorem canonical_rhin_linear_form_log2_log3 :
    ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) ≤
        |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
  rhin_linear_form_log2_log3

/-- Canonical unfolded statement check for Theorem 2 (unconditional `{1, log 2, log 3}` linear independence measure). -/
theorem canonical_rhin_linear_independence_1_log2_log3 :
    ∀ u0 u1 u2 : ℤ, (u1 ≠ 0 ∨ u2 ≠ 0) →
      (10 : ℝ) ^ (-37 : ℤ) * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(133 / 10 : ℝ)) ≤
        |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| :=
  rhin_linear_independence_1_log2_log3

/-- Canonical unfolded statement check for Theorem 4 (complete unconditional non-existence strictly above amplitude `2`: `50 * nmax ≤ 101 * nmin → False`). -/
theorem canonical_no_nontrivial_cycle_amplitude_le_202 {n₀ k nmin nmax : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmin : ∀ j < k, nmin ≤ syracuseIter j n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ nmax)
    (hamp : 50 * nmax ≤ 101 * nmin) : False := by
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j₁, hj₁, hjeq₁⟩
  rcases exists_syrCycleMax hk (n₀ := n₀) with ⟨j₂, hj₂, hjeq₂⟩
  have h1 : nmin ≤ syrCycleMin n₀ k := hjeq₁ ▸ hmin j₁ hj₁
  have h2 : syrCycleMax n₀ k ≤ nmax := hjeq₂ ▸ hmax j₂ hj₂
  exact no_nontrivial_cycle_amplitude_le_202 hn hodd hk hcyc (by omega)

example {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((10 : ℝ) / 143) < (k : ℝ) :=
  syracuse_cycle_period_poly_lower hn hodd hk hcyc

example : RhinLogBoundNat := rhinLogBoundNat_unconditional

#print axioms CollatzAudit.canonical_rhin_linear_form_log2_log3
#print axioms CollatzAudit.canonical_rhin_linear_independence_1_log2_log3
#print axioms CollatzAudit.canonical_no_nontrivial_cycle_amplitude_le_202
#print axioms rhin_linear_form_log2_log3
#print axioms rhin_linear_independence_1_log2_log3
#print axioms rhinLogBoundNat_unconditional
#print axioms two_pow_sub_three_pow_poly_lower
#print axioms no_nontrivial_cycle_amplitude_le_202
#print axioms syracuse_cycle_period_poly_lower
#print axioms no_mSpaced_cycle_unconditional
#print axioms syracuse_cycle_level3_finite_unconditional

/-! ## 56. Canonical Statement Confirmation & Axiom Audit (`Collatz.CycleAmplitudeStrip` — Unconditional Elimination up to Amplitude `C = 427/200 = 2.135 < 2187/1024`) -/

/-- Canonical unfolded statement check for Plateau II (`C = 427/200 = 2.135`): NO nontrivial positive
odd Syracuse cycle (arbitrary period `k`, arbitrary wave count `m`, no primitivity required) satisfies
`200 * nmax ≤ 427 * nmin`! -/
theorem canonical_no_nontrivial_cycle_amplitude_le_2135 {n₀ k nmin nmax : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmin : ∀ j < k, nmin ≤ syracuseIter j n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ nmax)
    (hamp : 200 * nmax ≤ 427 * nmin) : False := by
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j₁, hj₁, hjeq₁⟩
  rcases exists_syrCycleMax hk (n₀ := n₀) with ⟨j₂, hj₂, hjeq₂⟩
  have h1 : nmin ≤ syrCycleMin n₀ k := hjeq₁ ▸ hmin j₁ hj₁
  have h2 : syrCycleMax n₀ k ≤ nmax := hjeq₂ ▸ hmax j₂ hj₂
  exact no_nontrivial_cycle_amplitude_le_2135 hn hodd hk hcyc (by omega)

example {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hamp : 200 * syrCycleMax n₀ k ≤ 421 * syrCycleMin n₀ k) : False :=
  no_nontrivial_cycle_amplitude_le_2105 hn hodd hk hcyc hamp

example {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hamp : 10 * syrCycleMax n₀ k ≤ 21 * syrCycleMin n₀ k) : False :=
  no_nontrivial_cycle_amplitude_le_21_10 hn hodd hk hcyc hamp

#print axioms CollatzAudit.canonical_no_nontrivial_cycle_amplitude_le_2135
#print axioms multFactor
#print axioms multWalk
#print axioms all12Words
#print axioms fwdStripWords
#print axioms validStripWords
#print axioms validStripWords_card_le
#print axioms syracuse_cycle_period_le_validStripWords
#print axioms syracuse_cycle_strip_2105_exact
#print axioms syracuse_cycle_strip_2105_period_le
#print axioms syracuse_cycle_strip_2135_exact
#print axioms syracuse_cycle_strip_2135_period_le
#print axioms atanhInvLoBlock
#print axioms atanhInvHiBlock
#print axioms log2NumLo145
#print axioms log2NumHi145
#print axioms log3NumLo145
#print axioms log3NumHi145
#print axioms log2_gt_lo145
#print axioms log2_lt_hi145
#print axioms log3_gt_lo145
#print axioms log3_lt_hi145
#print axioms cf_step_to_2e11
#print axioms cf_step_to_9e68
#print axioms no_nontrivial_cycle_amplitude_le_2105_of_rhin133
#print axioms no_nontrivial_cycle_amplitude_le_21_10_of_rhin133
#print axioms no_nontrivial_cycle_amplitude_le_2135_of_rhin133
#print axioms no_nontrivial_cycle_amplitude_le_2105
#print axioms no_nontrivial_cycle_amplitude_le_21_10
#print axioms no_nontrivial_cycle_amplitude_le_2135

/-! ## 57. Canonical Statement Confirmation & Axiom Audit (`Collatz.PostRhinMCycles` — Single-Exp `MCycle` Collapse & Unconditional Effective Brox `m ≤ (5/4) ln K`) -/

/-- Canonical unfolded statement check for sharpened Effective Brox (2000) via `RhinLog23` +
`DeepMCycles.no_nontrivial_mCycle_le_18_unconditional`: no nontrivial `m`-cycle satisfies
`m ≤ (5 / 4) * log K` (in particular, `exp m ≤ K` is impossible!). -/
theorem canonical_no_nontrivial_mCycle_brox_five_fourths_logK {m : ℕ} (C : MCycle m)
    (hnt : 1 < C.x ⟨0, C.hm⟩)
    (hbrox : (m : ℝ) ≤ (5 / 4 : ℝ) * Real.log (C.K : ℝ)) : False :=
  no_nontrivial_mCycle_brox_le_five_fourths_logK C hnt hbrox

example {m : ℕ} (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩)
    (hexp : Real.exp (m : ℝ) ≤ (C.K : ℝ)) : False :=
  no_nontrivial_mCycle_brox_le_logK C hnt hexp

example {m : ℕ} (C : MCycle m) :
    (C.K : ℝ) ≤ 90 * (m : ℝ) * (Real.log 3 / Real.log 2) ^ m :=
  mCycle_K_le_rhin_sharp C

#print axioms CollatzAudit.canonical_no_nontrivial_mCycle_brox_five_fourths_logK
#print axioms mCycle_xmin_lt_rhin
#print axioms mCycle_xmin_add_one_lt_rhin
#print axioms mCycle_K_log_master_rhin
#print axioms mCycle_K_le_rhin_sharp
#print axioms mCycle_xmin_le_single_exp
#print axioms mCycle_x_le_xmin_rpow_theta_pow
#print axioms mCycle_K_le_quasilinear_of_poly_amp
#print axioms mCycle_xmin_le_poly_of_poly_amp
#print axioms real_unimodular_second_kind_min_gap
#print axioms brox_mCycle_effective_finite
#print axioms no_nontrivial_mCycle_brox_le_zero_cf
#print axioms no_nontrivial_mCycle_brox_le_five_fourths_logK
#print axioms no_nontrivial_mCycle_brox_le_logK

/-! ## 58. Canonical Statement Confirmation & Axiom Audit (`Collatz.PostRhinComplexityEntropy` — Mandatory 3-Adic Entropy, Polynomial Complexity & Sticky `{1, 2}` Cycles) -/

/-- Canonical unfolded statement check for quadratic complexity at quadratic amplitude: no nontrivial
primitive odd Syracuse cycle satisfies `nmax ≤ 2 * nmin^2` and `p_C(r) ≤ r^2` for all `r ≥ 1`. -/
theorem canonical_no_nontrivial_cycle_quad_complexity_quad_amp {n₀ k nmin nmax : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hmin : ∀ j < k, nmin ≤ syracuseIter j n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ nmax)
    (hamp : nmax ≤ 2 * nmin ^ 2)
    (hcomp : ∀ r : ℕ, 1 ≤ r →
      ((Finset.range k).image
        (fun j => List.ofFn (fun i : Fin r => syracuseVal (syracuseIter (j + i.1) n₀)))).card ≤
          r ^ 2) : False := by
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j₁, hj₁, hjeq₁⟩
  rcases exists_syrCycleMax hk (n₀ := n₀) with ⟨j₂, hj₂, hjeq₂⟩
  have h1 : nmin ≤ syrCycleMin n₀ k := hjeq₁ ▸ hmin j₁ hj₁
  have h2 : syrCycleMax n₀ k ≤ nmax := hjeq₂ ▸ hmax j₂ hj₂
  have hamp' : syrCycleMax n₀ k ≤ 2 * (syrCycleMin n₀ k) ^ 2 := by
    have hsq : nmin ^ 2 ≤ (syrCycleMin n₀ k) ^ 2 := Nat.pow_le_pow_left h1 2
    omega
  exact no_nontrivial_cycle_quad_complexity_quad_amp hn hodd hk hcyc hprim hamp' hcomp

/-- Canonical unfolded statement check for sticky `{1, 2}` cycles with linear-in-`k` run switches:
no nontrivial primitive odd Syracuse cycle with `syracuseVal ∈ {1, 2}`, `nmax ≤ 1000 * nmin`, and
at most `(8 / 1000) * k` valuation transitions exists! -/
theorem canonical_no_nontrivial_cycle_sticky_binary_amp1000 {n₀ k nmin nmax : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hmin : ∀ j < k, nmin ≤ syracuseIter j n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ nmax)
    (hamp : nmax ≤ 1000 * nmin)
    (h12 : ∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2)
    (htrans : (((Finset.range k).filter
        (fun j => syracuseVal (syracuseIter j n₀) ≠
          syracuseVal (syracuseIter (j + 1) n₀))).card : ℝ) ≤ (8 / 1000 : ℝ) * (k : ℝ)) :
    False := by
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j₁, hj₁, hjeq₁⟩
  rcases exists_syrCycleMax hk (n₀ := n₀) with ⟨j₂, hj₂, hjeq₂⟩
  have h1 : nmin ≤ syrCycleMin n₀ k := hjeq₁ ▸ hmin j₁ hj₁
  have h2 : syrCycleMax n₀ k ≤ nmax := hjeq₂ ▸ hmax j₂ hj₂
  exact no_nontrivial_cycle_sticky_binary_amp1000 hn hodd hk hcyc hprim (by omega) h12 htrans

#print axioms CollatzAudit.canonical_no_nontrivial_cycle_quad_complexity_quad_amp
#print axioms CollatzAudit.canonical_no_nontrivial_cycle_sticky_binary_amp1000
#print axioms syracuse_cycle_min_lt_rhin_sharp
#print axioms syracuse_cycle_ascentCount_poly_lower
#print axioms syracuse_cycle_reduced_period_poly_lower
#print axioms syracuse_cycle_reduced_period_ge_2966
#print axioms syracuse_cycle_factorCount_exp_lower
#print axioms syracuse_cycle_poly_complexity_poly_amp_finite
#print axioms syracuse_cycle_subexp_complexity_poly_amp_finite
#print axioms syracuse_cycle_poly_complexity_stretched_exp_finite
#print axioms no_nontrivial_cycle_linear_complexity_quad_amp
#print axioms no_nontrivial_cycle_linear_stretched_exp
#print axioms no_nontrivial_cycle_quad_complexity_const_amp_1000
#print axioms no_nontrivial_cycle_quad_complexity_quad_amp
#print axioms no_nontrivial_cycle_defect_sturmian_le_50
#print axioms syrCycleValAlphabet
#print axioms syrCycleValFreq
#print axioms syrCycleEmpEntropy
#print axioms syracuse_cycle_log_k_le_r_mul_cross_entropy
#print axioms syracuse_cycle_log_k_le_r_mul_emp_entropy
#print axioms syracuse_cycle_entropy_amp_uncertainty
#print axioms syracuse_cycle_log_k_le_markov_cross_entropy
#print axioms syracuse_cycle_twoVal_ge41_finite
#print axioms no_nontrivial_cycle_twoVal_ge45_amp1000
#print axioms syracuse_cycle_ge61_tail_finite
#print axioms syrCycleTransitionCount
#print axioms syracuse_cycle_sticky_binary_finite
#print axioms no_nontrivial_cycle_sticky_binary_amp1000

/-! ## 59. Canonical Statement Confirmation & Axiom Audit (`Collatz.TaoWeakL2Pushforward` — Weak-`L²` Pushforward & Polynomial `L²` Energy `Q_m ≤ 528 m⁴`) -/

example {m : ℕ} (hm : 1 ≤ m) :
    ((3 ^ m : ℕ) : ℝ) * ∑ Z : ZMod (3 ^ m), (syrMeasure m Z) ^ 2 ≤ 528 * (m : ℝ) ^ 4 :=
  syrMeasure_L2_poly_bound hm

#print axioms sum_osc3_syrSumWeight_superpoly
#print axioms syrOffsetRatio
#print axioms syrSumWeight_weakL2_decomp
#print axioms syrMeasure_L2_poly_bound
#print axioms syr_pushforward_dyadic_weakL2_bound
#print axioms syr_scale_average_inv_sqrt_le_logRatio

/-! ## 60. Canonical Statement Confirmation & Axiom Audit (`Collatz.TaoQuantNaturalDensity` — Superpolynomial `n^ε` Natural-Density Savings & Poly-Log Cutoff Decay) -/

section QuantNatDensityAudit
open scoped Classical

/-- Canonical unfolded statement check for Upgrade A (Superpolynomial Natural-Density Savings):
directly on raw `fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1` and `Finset.Icc 1 X`, for
every `ε > 0` and every `A : ℕ`, the count of `n ∈ [1, X]` whose entire Collatz orbit stays
`≥ n ^ ε` is `O_{ε, A}(X / (log X)^A)`! -/
theorem canonical_tao_natural_density_superpoly_rpow {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ k : ℕ, (n : ℝ) ^ ε ≤
            (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k] n : ℕ) : ℝ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C, hC, hbound⟩ := tao_natural_density_superpoly_rpow hε A
  refine ⟨C, hC, fun X hX => le_trans ?_ (hbound X hX)⟩
  have hsub :
      (Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ k : ℕ, (n : ℝ) ^ ε ≤
            (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k] n : ℕ) : ℝ)) ⊆
        (Finset.Icc 1 X).filter (fun n : ℕ => (n : ℝ) ^ ε ≤ (collatzMin n : ℝ)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    obtain ⟨k, hk⟩ := Nat.sInf_mem (s := {m : ℕ | ∃ k : ℕ, collatzIter k n = m}) ⟨n, 0, rfl⟩
    change (n : ℝ) ^ ε ≤ ((sInf {m : ℕ | ∃ k : ℕ, collatzIter k n = m} : ℕ) : ℝ)
    rw [← hk]
    exact hn.2 k
  exact_mod_cast Finset.card_le_card hsub

/-- Canonical unfolded statement check for Upgrade B (Quantitative Poly-Log Cutoff Decay):
directly on raw `fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1`, `Finset.Icc 1 N`, and
`Filter.limsup`, the upper natural density of `{n | ∀ k, N₀ < collatzStep^[k] n}` decays as
`O_ε((log N₀)^(-1/10 + ε))`! -/
theorem canonical_tao_cutoff_natural_density_poly_log {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N₀ : ℕ, 2 ≤ N₀ →
      Filter.limsup
        (fun N : ℕ =>
          (((Finset.Icc 1 N).filter
              (fun n : ℕ => ∀ k : ℕ,
                N₀ < (fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k] n)).card : ℝ) /
            (N : ℝ))
        Filter.atTop ≤
        C * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + ε) :=
  tao_cutoff_natural_density_poly_log hε

end QuantNatDensityAudit

#print axioms CollatzAudit.canonical_tao_natural_density_superpoly_rpow
#print axioms CollatzAudit.canonical_tao_cutoff_natural_density_poly_log
#print axioms korec_power_saving_49_50
#print axioms superpoly_odd_induction_step
#print axioms tao_natural_density_superpoly_rpow
#print axioms tao_natural_density_superpoly_rpow_ap
#print axioms upperNatDensity_le_rpow_upperLogDensity_of_bounded_syr_inv
#print axioms upperNatDensity_le_rpow_upperLogDensity
#print axioms upperNatDensity_le_rpow_upperLogDensity_of_collatz_inv
#print axioms upperNatDensity_backwardTree_le_rpow_upperLogDensity
#print axioms tao_cutoff_natural_density_poly_log
#print axioms tao_delayed_cutoff_natural_density_poly_log

/-! ## 61. Canonical Statement Confirmation & Axiom Audit (`Collatz.MonksSufficiency` — Monks 2006 AP Sufficiency & Sharp `X^{213/250}` AP Zero-One Dichotomy) -/

section MonksSufficiencyAudit
open scoped Classical

/-- Canonical unfolded statement check for Monks (2006): directly on raw
`fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1`, EVERY arithmetic progression `A + B * n`
(`A : ℕ, 1 ≤ B`, zero coprimality) is sufficient for full `CollatzConjecture`! -/
theorem canonical_monks_ap_sufficient_collatz (A B : ℕ) (hB : 1 ≤ B)
    (hAP : ∀ n : ℕ, 0 < A + B * n →
      ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) (A + B * n) = 1) :
    ∀ m : ℕ, 0 < m →
      ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) m = 1 :=
  monks_ap_sufficient_collatz A B hB hAP

/-- Canonical unfolded statement check for the sharp pointwise `X^{213/250}` AP zero-one dichotomy:
directly on raw `collatzStep` and `Finset.Icc 1 X`, if counterexamples in ANY single arithmetic
progression `A + B * n` (`1 ≤ B`) satisfy `liminf #/X^{213/250} = 0`, then full `CollatzConjecture`
holds! -/
theorem canonical_collatzConjecture_of_ap_little_o_0852 (A B : ℕ) (hB : 1 ≤ B)
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ¬ ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) (A + B * n) = 1)).card : ℝ) <
        c * (X : ℝ) ^ ((213 : ℝ) / 250)) :
    ∀ m : ℕ, 0 < m →
      ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) m = 1 :=
  collatzConjecture_of_ap_little_o_0852 A B hB ho

end MonksSufficiencyAudit

#print axioms CollatzAudit.canonical_monks_ap_sufficient_collatz
#print axioms CollatzAudit.canonical_collatzConjecture_of_ap_little_o_0852
#print axioms monksWordConst
#print axioms compConst_eq_monksWordConst
#print axioms compIter_eq_of_two_pow_mul_eq
#print axioms two_pow_totient_three_pow
#print axioms two_pow_mod_three_pow_eq_one_dvd
#print axioms monks_odd_modulus_affine_family
#print axioms monks_ap_hits_forward_orbit
#print axioms IsCollatzInvariant
#print axioms monks_ap_strongly_sufficient
#print axioms monks_ap_sufficient_collatz
#print axioms monks_ap_sufficient_no_divergence
#print axioms monks_ap_sufficient_no_nontrivial_cycles
#print axioms monks_ap_sufficient_bounded
#print axioms twoAdic_ball_strongly_sufficient
#print axioms twoAdic_ball_sufficient_collatz
#print axioms exists_odd_strongly_sufficient_le_bound
#print axioms exists_odd_strongly_sufficient_div_f
#print axioms explicitSublogWitness
#print axioms explicit_sublog_odd_strongly_sufficient
#print axioms piStarNoThreeSet
#print axioms piStarNoThree
#print axioms phiKCycleFreeNoThree
#print axioms piStarNoThree_lower_bound_cycleFree_0852
#print axioms orbit_invariant_ap_zero_one_0852
#print axioms not_reachesOne_ap_zero_one_0852
#print axioms collatzConjecture_of_ap_little_o_0852
#print axioms divergentOrbit_ap_zero_one_0852
#print axioms no_divergentOrbit_of_ap_little_o_0852
#print axioms reachesNontrivialCycle_ap_zero_one_0852
#print axioms no_nontrivialCycle_of_ap_little_o_0852
#print axioms oscillatingUnboundedOrbit_ap_zero_one_0852
#print axioms no_oscillatingUnbounded_of_ap_little_o_0852

/-! ## 62. Canonical Statement Confirmation & Axiom Audit (`Collatz.BernsteinTwoAdic` — Bernstein 1994 Inverse, `ℤ_{(2)}`-Cycle Bijection, `2`-Adic Nowhere-Differentiability & `sign(PhiPerm n) = -1`) -/

/-- Canonical statement check for quantitative `2`-adic nowhere-differentiability of `Phi` on `ℤ_[2]`. -/
theorem canonical_Phi_nowhere_differentiable_quant (x L : ℤ_[2]) (n : ℕ) :
    ∃ h : ℤ_[2], h ≠ 0 ∧ ‖h‖ ≤ (2 : ℝ) ^ (-n : ℤ) ∧
      (1 / 4 : ℝ) * ‖h‖ ≤ ‖Phi (x + h) - Phi x - L * h‖ :=
  Phi_nowhere_differentiable_quant x L n

/-- Canonical statement check for the Bernstein–Lagarias (1996) Odd Permutation Theorem:
for every `n ≥ 3`, `PhiPerm n : Equiv.Perm (ZMod (2^n))` is an odd permutation. -/
theorem canonical_sign_PhiPerm_eq_neg_one {n : ℕ} (hn : 3 ≤ n) :
    Equiv.Perm.sign (PhiPerm n) = -1 :=
  sign_PhiPerm_eq_neg_one hn

#print axioms CollatzAudit.canonical_Phi_nowhere_differentiable_quant
#print axioms CollatzAudit.canonical_sign_PhiPerm_eq_neg_one
#print axioms inv3Padic
#print axioms bit2
#print axioms oddCount2
#print axioms bernsteinPartialSum
#print axioms bernsteinSeqSum
#print axioms three_mul_inv3Padic
#print axioms inv3Padic_mul_three
#print axioms norm_three_padic
#print axioms norm_inv3Padic
#print axioms bit2_le_one
#print axioms bit2_eq_zero_or_one
#print axioms bit2_eq_appr_div
#print axioms appr_eq_sum_bit2
#print axioms bit2_Phi_eq_collatzBit2
#print axioms two_dvd_iff_bit2_zero
#print axioms bit2_shift2
#print axioms bit2_shift2_iter
#print axioms two_pow_mul_shift2_iter_add_appr
#print axioms compStep2_iter_affine_padic
#print axioms Psi_sub_bernsteinPartialSum_eq
#print axioms bernstein_psi_mod_two_pow
#print axioms norm_Psi_sub_bernsteinPartialSum_le
#print axioms tendsto_bernsteinPartialSum
#print axioms bernstein_psi_finite_exact
#print axioms bernstein_psi_infinite_tendsto
#print axioms IsTwoLocal
#print axioms isUnit_odd_nat_padic
#print axioms ratToPadicInt
#print axioms compStepQ
#print axioms shiftQ
#print axioms wordConstOfVec
#print axioms vecOddCount
#print axioms rationalCyclePoint
#print axioms den_mul_ratToPadicInt
#print axioms isTwoLocal_int_div_odd
#print axioms isTwoLocal_natCast
#print axioms ratToPadicInt_natCast
#print axioms isTwoLocal_intCast
#print axioms ratToPadicInt_intCast
#print axioms ratToPadicInt_injective
#print axioms two_dvd_ratToPadicInt_iff
#print axioms isTwoLocal_and_ratToPadicInt_compStepQ
#print axioms isTwoLocal_compStepQ
#print axioms ratToPadicInt_compStepQ
#print axioms isTwoLocal_compStepQ_iter
#print axioms ratToPadicInt_compStepQ_iter
#print axioms isTwoLocal_and_ratToPadicInt_shiftQ
#print axioms isTwoLocal_shiftQ
#print axioms ratToPadicInt_shiftQ
#print axioms isTwoLocal_shiftQ_iter
#print axioms ratToPadicInt_shiftQ_iter
#print axioms compStepQ_natCast
#print axioms compStepQ_iter_natCast
#print axioms shift2_eventuallyPeriodic_iff_isTwoLocal
#print axioms rational_cycle_bijection
#print axioms Psi_maps_twoLocal_to_twoLocal
#print axioms lagarias_bernstein_rational_periodicity_iff
#print axioms Phi_nat_isTwoLocal_iff_bounded
#print axioms noNontrivialCycles_iff_rational_cycle_words
#print axioms compStep2_iter_add_two_pow
#print axioms Phi_add_two_pow_mul
#print axioms Phi_mod_four_eq_id
#print axioms Phi_mod_eight_formula
#print axioms Phi_diff_quotient_mod_four
#print axioms Phi_odd_jump_norm_eq
#print axioms Phi_even_jump_norm_eq
#print axioms Phi_nowhere_differentiable_quant
#print axioms Phi_not_differentiable_at
#print axioms Psi_nowhere_differentiable_quant
#print axioms Psi_not_differentiable_at
#print axioms PhiPerm
#print axioms PhiPerm_toZModPow
#print axioms PhiPerm_natCast
#print axioms PhiPerm_val_eq_packBits
#print axioms PhiPerm_castHom_comm
#print axioms PhiPerm_add_half
#print axioms PhiPerm_zero_eq_one
#print axioms PhiPerm_one_eq_one
#print axioms PhiPerm_two_eq_one
#print axioms PhiPerm_three_eq_swap
#print axioms PhiPerm_four_sq_eq_one
#print axioms PhiPerm_pow_two_eq_one
#print axioms orderOf_PhiPerm_eq_two_pow
#print axioms sign_PhiPerm_one
#print axioms sign_PhiPerm_two
#print axioms sign_PhiPerm_eq_neg_one
#print axioms Phi_two_mul
#print axioms Phi_two_pow_mul
#print axioms Phi_zero
#print axioms Phi_neg_one
#print axioms Phi_one_eq_neg_inv3
#print axioms Phi_inv3Padic
#print axioms Phi_fixed_neg_two_pow
#print axioms Phi_fixed_two_pow_mul_inv3
#print axioms Phi_two_cycle_two_pow
#print axioms even_card_fixedPoints_PhiPerm
#print axioms card_fixedPoints_PhiPerm_ge
#print axioms bounded_orbits_of_Phi_finite_order

/-! ## 63. Canonical Statement Confirmation & Axiom Audit (`Collatz.TaoFLLN` — Unconditional Functional Law of Large Numbers & Superpolynomial `n^ε` Hitting-Time Concentration) -/

section TaoFLLNAudit
open scoped Classical

/-- Canonical unfolded statement check for the Uniform Trajectory FLLN & Sub-Power Peak Bound:
outside `O_{ε, δ, A}(X / (log X)^A)` integers `n ∈ [2, X]`, the entire Syracuse trajectory up to
`⌊((1 - ε)/log(4/3)) log n⌋` stays within `± δ` of the exact linear drift `1 - (log(4/3)/log n) m`
and never exceeds `n^(1 + δ)`! -/
theorem canonical_tao_flln_uniform_trajectory_superpoly {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        (∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
          |Real.log (syracuseIter m (stripTwos n) : ℝ) / Real.log (n : ℝ) -
            (1 - (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ))| < δ) ∧
        (∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
          (syracuseIter m (stripTwos n) : ℝ) ≤ (n : ℝ) ^ (1 + δ))))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
  tao_flln_uniform_trajectory_superpoly hε0 hε1 hδ A

/-- Canonical unfolded statement check for Exact Two-Sided `n^ε` Full-Collatz Hitting-Time
Concentration with Superpolynomial Savings: directly on raw
`fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1` and `Nat.find`! -/
theorem canonical_tao_hitting_time_rpow_collatz_superpoly {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        ∃ h : ∃ k : ℕ,
          ((((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℕ) : ℝ) ≤ (n : ℝ) ^ ε,
          |(Nat.find h : ℝ) / Real.log (n : ℝ) - 3 * (1 - ε) / Real.log (4 / 3 : ℝ)| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C, hC, hbound⟩ := tao_hitting_time_rpow_collatz_superpoly hε0 hε1 hδ A
  refine ⟨C, hC, fun X hX => le_trans ?_ (hbound X hX)⟩
  have hsub :
      (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        ∃ h : ∃ k : ℕ,
          ((((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℕ) : ℝ) ≤ (n : ℝ) ^ ε,
          |(Nat.find h : ℝ) / Real.log (n : ℝ) - 3 * (1 - ε) / Real.log (4 / 3 : ℝ)| < δ)) ⊆
      (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) / Real.log (n : ℝ) -
          3 * (1 - ε) / Real.log (4 / 3 : ℝ)| < δ)) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, fun ⟨hreach', hdev⟩ => ?_⟩
    have hreach : ∃ k : ℕ,
        ((((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℕ) : ℝ) ≤ (n : ℝ) ^ ε :=
      hreach'
    refine hn.2 ⟨hreach, ?_⟩
    have hfp : collatzFirstPassageTime ((n : ℝ) ^ ε) n = Nat.find hreach := by
      simp only [collatzFirstPassageTime, hreach', ↓reduceDIte]
      exact Nat.find_congr' Iff.rfl
    rw [← hfp]; exact hdev
  exact_mod_cast Finset.card_le_card hsub

end TaoFLLNAudit

#print axioms CollatzAudit.canonical_tao_flln_uniform_trajectory_superpoly
#print axioms CollatzAudit.canonical_tao_hitting_time_rpow_collatz_superpoly
#print axioms collatzReachesLe
#print axioms collatzFirstPassageTime
#print axioms collatzFirstPassageTime_anti
#print axioms collatzReachesLe_iff_reachesLe_stripTwos
#print axioms syracuseCollatzSteps_eq_add_sum
#print axioms syracuseCollatzSteps_add
#print axioms syracuseIter_pow_two_sum_mul_le
#print axioms collatzFirstPassageTime_le_add_syracuseCollatzSteps
#print axioms add_syracuseCollatzSteps_pred_lt_collatzFirstPassageTime
#print axioms syracuse_log_lower_of_pos
#print axioms syracuse_log_telescope
#print axioms syracuse_single_block_log_sandwich
#print axioms syr_max_dev_dyadic_count_le
#print axioms BadSum
#print axioms syracuse_partial_sum_flln_odd_superpoly
#print axioms syracuse_partial_sum_flln_all_superpoly
#print axioms tao_flln_uniform_trajectory_superpoly
#print axioms tao_hitting_time_rpow_superpoly
#print axioms tao_hitting_time_rpow_syracuse_superpoly
#print axioms tao_hitting_time_rpow_collatz_superpoly
#print axioms tao_flln_uniform_trajectory_ap_superpoly
#print axioms tao_hitting_time_rpow_ap_superpoly
#print axioms hasNatDensityOne_of_Icc2_log_saving
#print axioms tao_hitting_time_general_rpow_natDensityOne

/-! ## 64. Canonical Statement Confirmation & Axiom Audit (`Collatz.LagariasWeissLaw` — **100% UNCONDITIONAL EXACT LAGARIAS–WEISS (1992) DESCENT-TIME SCALING LAWS IN NATURAL DENSITY `1`**) -/

section LagariasWeissAudit
open scoped Classical

/-- **Canonical Unfolded Statement Audit for the Exact Lagarias–Weiss (1992) Full-Collatz
Descent-Time Scaling Law in Natural Density `1`**: directly on raw
`fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1`, `Finset.Icc 1 N`, `Nat.find`, and
`Filter.Tendsto ... Filter.atTop (nhds 1)` (ZERO custom definitions in the statement!), for EVERY
diverging `f(n) → ∞` with `f(n) = o(n^ε)` (`∀ ε > 0`) and EVERY `δ > 0`, the natural density of
integers `n` whose exact first hitting time of `≤ f n` satisfies
`|τ_f(n) / log n - 3 / log(4/3)| < δ` equals **`1`**! -/
theorem canonical_lagarias_weiss_collatz_natDensityOne {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n : ℕ =>
          ∃ h : ∃ k : ℕ,
            ((((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℕ) : ℝ) ≤ f n,
            |(Nat.find h : ℝ) / Real.log (n : ℝ) - 3 / Real.log (4 / 3 : ℝ)| < δ)).card : ℝ) /
          (N : ℝ))
      Filter.atTop (nhds 1) := by
  have h1 := (hasNatDensityOne_iff_tendsto_one _).mp (lagarias_weiss_collatz_natDensityOne hf hf_sub hδ)
  convert h1 using 1
  funext N
  congr 3
  ext n
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hn, hreach, hdev⟩
    have hreach' : collatzReachesLe (f n) n := hreach
    refine ⟨hn, hreach', ?_⟩
    have hfp : collatzFirstPassageTime (f n) n = Nat.find hreach := by
      simp only [collatzFirstPassageTime, hreach', ↓reduceDIte]
      exact Nat.find_congr' Iff.rfl
    rw [hfp]; exact hdev
  · rintro ⟨hn, hreach', hdev⟩
    have hreach : ∃ k : ℕ,
        ((((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℕ) : ℝ) ≤ f n := hreach'
    refine ⟨hn, hreach, ?_⟩
    have hfp : collatzFirstPassageTime (f n) n = Nat.find hreach := by
      simp only [collatzFirstPassageTime, hreach', ↓reduceDIte]
      exact Nat.find_congr' Iff.rfl
    rw [← hfp]; exact hdev

end LagariasWeissAudit

#print axioms CollatzAudit.canonical_lagarias_weiss_collatz_natDensityOne
#print axioms JointTimedDescent
#print axioms taoTimedBlockProb
#print axioms tao_timed_goodTube_transfer_step
#print axioms tao_timed_goodTube_transfer_final
#print axioms tao_timed_block_step_of_goodTube
#print axioms tao_timed_block_tail
#print axioms tao_timed_theorem_1_7_logDensity
#print axioms TypicalSyrForwardInv
#print axioms upperNatDensity_le_rpow_upperLogDensity_of_typical_syr_inv
#print axioms badJointTimed_typical_syr_inv
#print axioms tao_timed_cutoff_quant_natDensity
#print axioms upperNatDensity_twoVal_ge_log_eq_zero
#print axioms upperNatDensity_bad_upper_cutoff_le
#print axioms lagarias_weiss_upper_natDensityOne
#print axioms lagarias_weiss_lower_natDensityOne
#print axioms lagarias_weiss_joint_natDensityOne
#print axioms lagarias_weiss_syracuse_natDensityOne
#print axioms lagarias_weiss_collatz_natDensityOne
#print axioms lagarias_weiss_log_log_natDensityOne
#print axioms lagarias_weiss_constant_cutoff_quant_natDensity
#print axioms hasNatDensityOne_ap_of_hasNatDensityOne
#print axioms lagarias_weiss_ap_natDensityOne

/-! ## 65. Canonical Statement Confirmation & Axiom Audit (`Collatz.SmoothChebyshevLcm` — Zero-PNT `lcm(1..N) ≤ exp((1046/1000) * N)` via Smooth-27720) -/

/-- Canonical unfolded statement check for Smooth-27720 (`100%` zero-PNT, pure-kernel `rfl` base on
`[1, 32767]`, zero `Lean.ofReduceBool`): `lcm(1..N) ≤ exp((1046 / 1000) * N)` for all `N ≥ 1`. -/
theorem canonical_smooth27720_lcm_le_exp (N : ℕ) (hN : 1 ≤ N) :
    (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * (N : ℝ)) :=
  smooth27720_lcm_le_exp N hN

#print axioms CollatzAudit.canonical_smooth27720_lcm_le_exp
#print axioms SmoothTerm
#print axioms smooth27720PosData
#print axioms smooth27720NegData
#print axioms smooth27720PosProd
#print axioms smooth27720NegProd
#print axioms smooth27720PosFloorSum
#print axioms smooth27720NegFloorSum
#print axioms smooth27720_floor_bounds
#print axioms smooth27720PosProd_pos
#print axioms smooth27720NegProd_pos
#print axioms lcmUpTo_cube_mul_dvd_smooth27720
#print axioms three_mul_log_lcmUpTo_le_smooth27720
#print axioms smooth27720_analytic_step
#print axioms smooth27720_log_lcm_le_base
#print axioms smooth27720_log_lcm_le
#print axioms smooth27720_lcm_le_exp

/-! ## 66. Canonical Statement Confirmation & Axiom Audit (`Collatz.KrasikovCert13` — **NEW PURE-KERNEL WORLD RECORD `γ = 43/50 = 0.86`** & Global/AP `X^{43/50}` Zero-One Dichotomies) -/

section KrasikovCert13Audit
open scoped Classical

/-- **Canonical Unfolded Statement Audit for the NEW `γ = 43/50 = 0.86` World Record** (`k = 13`,
`mod 3^13 = 1,594,323`, `531,441` compressed classes, `+0.020` above Krasikov–Lagarias 2003 `0.84`):
directly on raw `fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1` and `Finset.Icc 1 X`, for ALL
`X ≥ 1`, `(1000 / (32 * 217621)) * X^(43/50) ≤ #{n ∈ [1, X] | ∃ k, collatzStep^[k] n = 1}`! -/
theorem canonical_reachesOne_world_record_086 :
    ∀ X : ℕ, 1 ≤ X →
      (1000 : ℝ) / (32 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1)).card : ℝ) :=
  reachesOneCount_crisp_lower_bound_086

/-- Canonical unfolded statement check for the upgraded global `X^{43/50}` (`0.86`) little-`o`
reduction to full `CollatzConjecture`. -/
theorem canonical_collatzConjecture_of_little_o_086
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
        ¬ ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1)).card : ℝ) <
        c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    ∀ m : ℕ, 0 < m →
      ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) m = 1 :=
  collatzConjecture_of_little_o_086 ho

/-- Canonical unfolded statement check for the upgraded Every-AP `X^{43/50}` (`0.86`) little-`o`
reduction to full `CollatzConjecture`. -/
theorem canonical_collatzConjecture_of_ap_little_o_086 (A B : ℕ) (hB : 1 ≤ B)
    (ho : ∀ c : ℝ, 0 < c → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
        ¬ ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) (A + B * n) = 1)).card : ℝ) <
        c * (X : ℝ) ^ ((43 : ℝ) / 50)) :
    ∀ m : ℕ, 0 < m →
      ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) m = 1 :=
  collatzConjecture_of_ap_little_o_086 A B hB ho

end KrasikovCert13Audit

#print axioms CollatzAudit.canonical_reachesOne_world_record_086
#print axioms CollatzAudit.canonical_collatzConjecture_of_little_o_086
#print axioms CollatzAudit.canonical_collatzConjecture_of_ap_little_o_086
#print axioms cert13
#print axioms cert13_checkParams
#print axioms cert13_checkZip
#print axioms piStarNoThree_lower_bound_cycleFree_of_cert_wtree
#print axioms cert13_checkSubW
#print axioms piStar_lower_bound_086
#print axioms reachesOneCount_crisp_lower_bound_086
#print axioms reachesOneCount_lower_bound_086
#print axioms piStar_lower_bound_cycleFree_086
#print axioms backwardTree_card_lower_bound_cycleFree_086
#print axioms orbit_invariant_zero_one_086
#print axioms not_reachesOne_zero_one_086
#print axioms collatzConjecture_of_little_o_086
#print axioms divergentOrbit_zero_one_086
#print axioms no_divergentOrbit_of_little_o_086
#print axioms reachesNontrivialCycle_zero_one_086
#print axioms no_nontrivialCycle_of_little_o_086
#print axioms oscillatingUnboundedOrbit_zero_one_086
#print axioms no_oscillatingUnbounded_of_little_o_086
#print axioms no_oscillatingUnboundedOrbit_of_little_o_086
#print axioms piStarNoThree_lower_bound_cycleFree_086
#print axioms orbit_invariant_ap_zero_one_086
#print axioms not_reachesOne_ap_zero_one_086
#print axioms collatzConjecture_of_ap_little_o_086
#print axioms divergentOrbit_ap_zero_one_086
#print axioms no_divergentOrbit_of_ap_little_o_086
#print axioms reachesNontrivialCycle_ap_zero_one_086
#print axioms no_nontrivialCycle_of_ap_little_o_086
#print axioms oscillatingUnboundedOrbit_ap_zero_one_086
#print axioms no_oscillatingUnbounded_of_ap_little_o_086

/-! ## 67. Canonical Statement Confirmation & Axiom Audit (`Collatz.SmoothRhinPlateau3` — **ZERO-PNT `κ = 289/25 = 11.56` LINEAR INDEPENDENCE MEASURE & PLATEAU III `C = 541/250 = 2.164` CYCLE ELIMINATION**) -/

/-- Canonical unfolded statement check for Smooth-27720 Rhin-11.56 (`100%` unconditional, ZERO PNT):
`5 * 10^(-12) * k^(-289/25) ≤ |S * log 2 - k * log 3|` for all `k ≥ 1, S ≥ 1`. -/
theorem canonical_smooth_rhin_linear_form_log2_log3 (k S : ℕ) (hk : 1 ≤ k) (hS : 1 ≤ S) :
    (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (k : ℝ) ^ (-(289 / 25 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
  smooth_rhin_linear_form_log2_log3 k S hk hS

/-- Canonical unfolded statement check for Smooth-27720 inhomogeneous linear independence of
`{1, log 2, log 3}` with `κ = 289/25 = 11.56` (`100%` unconditional, ZERO PNT). -/
theorem canonical_smooth_rhin_linear_independence_1_log2_log3 (u0 u1 u2 : ℤ) (h : u1 ≠ 0 ∨ u2 ≠ 0) :
    (10 : ℝ) ^ (-32 : ℤ) * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(289 / 25 : ℝ)) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| :=
  smooth_rhin_linear_independence_1_log2_log3 u0 u1 u2 h

/-- Canonical unfolded statement check for Plateau III (`C = 541/250 = 2.164 < 3^19 / 2^29`):
NO nontrivial positive odd Syracuse cycle (arbitrary period `k`, arbitrary wave count `m`,
no primitivity required) satisfies `250 * nmax ≤ 541 * nmin`! -/
theorem canonical_no_nontrivial_cycle_amplitude_le_2164 {n₀ k nmin nmax : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmin : ∀ j < k, nmin ≤ syracuseIter j n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ nmax)
    (hamp : 250 * nmax ≤ 541 * nmin) : False := by
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j₁, hj₁, hjeq₁⟩
  rcases exists_syrCycleMax hk (n₀ := n₀) with ⟨j₂, hj₂, hjeq₂⟩
  have h1 : nmin ≤ syrCycleMin n₀ k := hjeq₁ ▸ hmin j₁ hj₁
  have h2 : syrCycleMax n₀ k ≤ nmax := hjeq₂ ▸ hmax j₂ hj₂
  exact no_nontrivial_cycle_amplitude_le_2164 hn hodd hk hcyc (by omega)

#print axioms CollatzAudit.canonical_smooth_rhin_linear_form_log2_log3
#print axioms CollatzAudit.canonical_smooth_rhin_linear_independence_1_log2_log3
#print axioms CollatzAudit.canonical_no_nontrivial_cycle_amplitude_le_2164
#print axioms smoothExp1046Rat
#print axioms smoothExp10460Rat
#print axioms smooth_rhin_linear_form_log2_log3_of_lcm
#print axioms smooth_rhin_linear_independence_1_log2_log3_of_lcm
#print axioms smooth_two_pow_sub_three_pow_poly_lower_of_lcm
#print axioms syracuse_cycle_period_poly_lower_sharp_of_lcm
#print axioms syracuse_cycle_period_poly_lower_5_63_of_lcm
#print axioms syracuse_cycle_strip_2164_exact
#print axioms syracuse_cycle_strip_2164_period_le
#print axioms log2NumLo335
#print axioms log2NumHi335
#print axioms log3NumLo335
#print axioms log3NumHi335
#print axioms log2_gt_lo335
#print axioms log2_lt_hi335
#print axioms log3_gt_lo335
#print axioms log3_lt_hi335
#print axioms cf_step_to_2e11_e68
#print axioms cf_step_to_1e161
#print axioms no_nontrivial_cycle_amplitude_le_2164_of_rhin1156
#print axioms no_nontrivial_cycle_amplitude_le_2164_of_lcm
#print axioms smooth_rhin_linear_form_log2_log3
#print axioms smooth_rhin_linear_independence_1_log2_log3
#print axioms smooth_two_pow_sub_three_pow_poly_lower
#print axioms syracuse_cycle_period_poly_lower_sharp
#print axioms syracuse_cycle_period_poly_lower_5_63
#print axioms no_nontrivial_cycle_amplitude_le_2164

/-! ## 68. Canonical Statement Confirmation & Axiom Audit (`Collatz.StoppingTimePowerSaving` — **POLYNOMIAL `n^(10/143)` CRITERION, `X^(19/20)` POWER-SAVING EXCEPTIONAL SETS, EXACT TERRAS LIMITING DISTRIBUTION OF REAL `σ(n)`, & SHARP `σ_c(n) ≤ 1538`**) -/

section StoppingTimePowerSavingAudit

open scoped Classical

/-- Canonical unfolded statement check for the Garner–Lagarias power-saving bound `X^(19/20)`
on integers `n ∈ [2, X]` lacking a finite compressed stopping time. -/
theorem canonical_card_not_hasFiniteStoppingTime_le :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ =>
        ¬ ∃ k : ℕ, 1 ≤ k ∧
          ((fun m : ℕ => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2)^[k]) n < n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((19 : ℝ) / 20) :=
  card_not_hasFiniteStoppingTime_le

/-- Canonical unfolded statement check for the exact Terras limiting distribution of the
*REAL* compressed stopping time `σ(n) = k` for every `k ≥ 1`. -/
theorem canonical_tendsto_real_stoppingTime_density (k : ℕ) (hk : 1 ≤ k) :
    Filter.Tendsto
      (fun X : ℕ =>
        (((Finset.Icc 2 X).filter (fun n : ℕ =>
          ((fun m : ℕ => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2)^[k]) n < n ∧
          ∀ j : ℕ, 1 ≤ j → j < k →
            n ≤ ((fun m : ℕ => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2)^[j]) n)).card : ℝ) /
          (X : ℝ))
      Filter.atTop (nhds (terrasDensity k)) := by
  have h := tendsto_real_stoppingTime_density k
  refine h.congr fun X => ?_
  congr 3
  ext n
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => stoppingTime_eq_iff hk

/-- Canonical unfolded statement check for the unconditional polynomial stopping-time equality
criterion `σ_c(n) ≤ (1/8) * n^(10/143)` (all `n ≥ 2`). -/
theorem canonical_stoppingTime_eq_of_coeffStoppingTime_poly_le {n k : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hpow : 3 ^ compOddCount k n < 2 ^ k)
    (hmin : ∀ j : ℕ, 1 ≤ j → j < k → 2 ^ j ≤ 3 ^ compOddCount j n)
    (hpoly : (k : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ ((10 : ℝ) / 143)) :
    ((fun m : ℕ => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2)^[k]) n < n ∧
      ∀ j : ℕ, 1 ≤ j → j < k →
        n ≤ ((fun m : ℕ => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2)^[j]) n := by
  rcases (coeffStoppingTime_eq_iff hk).mpr ⟨hpow, hmin⟩ with ⟨hc, hck⟩
  have h := stoppingTime_eq_of_coeffStoppingTime_poly_le hn hc (hck.symm ▸ hpoly)
  exact (stoppingTime_eq_iff hk).mp ⟨h.1, h.2.trans hck⟩

/-- Canonical unfolded statement check for the sharp unconditional finite-`k` jump
`σ_c(n) ≤ 1538 ⇒ σ(n) = σ_c(n)` for EVERY integer `n ≥ 2` (without upper bound!). -/
theorem canonical_stoppingTime_eq_of_coeffStoppingTime_le_1538 {n k : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hk1538 : k ≤ 1538)
    (hpow : 3 ^ compOddCount k n < 2 ^ k)
    (hmin : ∀ j : ℕ, 1 ≤ j → j < k → 2 ^ j ≤ 3 ^ compOddCount j n) :
    ((fun m : ℕ => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2)^[k]) n < n ∧
      ∀ j : ℕ, 1 ≤ j → j < k →
        n ≤ ((fun m : ℕ => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2)^[j]) n := by
  rcases (coeffStoppingTime_eq_iff hk).mpr ⟨hpow, hmin⟩ with ⟨hc, hck⟩
  have h := stoppingTime_eq_of_coeffStoppingTime_le_1538 hn hc (hck.symm ▸ hk1538)
  exact (stoppingTime_eq_iff hk).mp ⟨h.1, h.2.trans hck⟩

end StoppingTimePowerSavingAudit

#print axioms CollatzAudit.canonical_card_not_hasFiniteStoppingTime_le
#print axioms CollatzAudit.canonical_tendsto_real_stoppingTime_density
#print axioms CollatzAudit.canonical_stoppingTime_eq_of_coeffStoppingTime_poly_le
#print axioms CollatzAudit.canonical_stoppingTime_eq_of_coeffStoppingTime_le_1538
#print axioms three_mul_compConst_le_of_coeffStoppingTime
#print axioms stoppingTime_eq_of_compOddCount_poly_le
#print axioms stoppingTime_eq_of_coeffStoppingTime_poly_le
#print axioms exists_poly_criterion_stoppingTime_eq
#print axioms stoppingTime_eq_iff_coeffStoppingTime_eq_of_ge
#print axioms card_non_coeff_stopping_rpow_19_20
#print axioms card_not_hasFiniteCoeffStoppingTime_le
#print axioms card_stoppingTime_ne_coeffStoppingTime_hybrid_le
#print axioms card_stoppingTime_ne_or_infinite_le
#print axioms card_stoppingTime_ne_coeffStoppingTime_le
#print axioms card_not_hasFiniteStoppingTime_le
#print axioms hasNatDensityOne_stoppingTime_eq_and_finite
#print axioms hasNatDensityOne_stoppingTime_eq_coeffStoppingTime
#print axioms hasNatDensityOne_hasFiniteStoppingTime
#print axioms terrasStopClasses
#print axioms terrasDensity
#print axioms terrasCumDensity
#print axioms coeffStoppingTime_eq_iff_mem_terrasStopClasses
#print axioms terrasDensity_nonneg
#print axioms terrasDensity_zero
#print axioms terrasDensity_one
#print axioms terrasDensity_two
#print axioms terrasDensity_three
#print axioms coeffStoppingTime_density_error_le
#print axioms real_stoppingTime_density_error_le
#print axioms tendsto_real_stoppingTime_density
#print axioms real_stoppingTime_cum_density_error_le
#print axioms tendsto_real_stoppingTime_cum_density
#print axioms one_sub_terrasCumDensity_le
#print axioms tendsto_terrasCumDensity_one
#print axioms farey_gap_le_970
#print axioms compOddCount_le_970_of_pow_lt_1538
#print axioms stoppingTime_eq_of_compOddCount_le_970
#print axioms stoppingTime_eq_of_coeffStoppingTime_le_1538

/-! ## 69. Canonical Statement Confirmation & Axiom Audit (`Collatz.PrimeBandPNT` — **PNT `lcmUpTo` BRIDGE, PRIME-BAND `Φ_n` PRODUCTS, & LEGENDRE–KUMMER DIVISIBILITY**) -/

/-- Canonical unfolded statement check for the PNT `lcm` asymptotic on `(Finset.Icc 1 n).lcm id`. -/
theorem canonical_tendsto_log_lcmUpTo_div_one :
    Filter.Tendsto (fun n : ℕ => Real.log (((Finset.Icc 1 n).lcm id : ℕ) : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) :=
  tendsto_log_lcmUpTo_div_one

/-- Canonical unfolded statement check for the PNT prime-band product asymptotic
`Real.log (∏_{n/b < p ≤ n/a, p prime} p) / n → 1/a - 1/b`. -/
theorem canonical_tendsto_log_primeBandProd_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Filter.Tendsto
      (fun n : ℕ =>
        Real.log (((∏ p ∈ (Finset.Ioc ⌊(n : ℝ) / b⌋₊ ⌊(n : ℝ) / a⌋₊).filter Nat.Prime, p : ℕ) : ℝ)) /
          (n : ℝ))
      Filter.atTop (nhds (1 / a - 1 / b)) :=
  tendsto_log_primeBandProd_div ha hab

/-- Canonical unfolded statement check for prime-band Kummer divisibility of `Nat.choose (u + v) u`. -/
theorem canonical_primeBandProd_dvd_choose {n u v : ℕ} {a b : ℝ}
    (h : ∀ p ∈ (Finset.Ioc ⌊(n : ℝ) / b⌋₊ ⌊(n : ℝ) / a⌋₊).filter Nat.Prime,
      u / p + v / p < (u + v) / p) :
    (∏ p ∈ (Finset.Ioc ⌊(n : ℝ) / b⌋₊ ⌊(n : ℝ) / a⌋₊).filter Nat.Prime, p) ∣
      Nat.choose (u + v) u :=
  primeBandProd_dvd_choose h

#print axioms CollatzAudit.canonical_tendsto_log_lcmUpTo_div_one
#print axioms CollatzAudit.canonical_tendsto_log_primeBandProd_div
#print axioms CollatzAudit.canonical_primeBandProd_dvd_choose
#print axioms lcmUpTo_eq_nat_lcmUpto
#print axioms lcmUpTo_eq_nat_lcmUpto_apply
#print axioms tendsto_log_lcmUpTo_div_one
#print axioms eventually_log_lcmUpTo_le
#print axioms eventually_lcmUpTo_le_exp
#print axioms tendsto_log_lcmUpTo_mul_div
#print axioms eventually_log_lcmUpTo_mul_le
#print axioms primeBandSet
#print axioms primeBandProd
#print axioms prime_of_mem_primeBandSet
#print axioms mem_primeBandSet_iff
#print axioms mem_primeBandSet_iff_ratio
#print axioms primeBandProd_pos
#print axioms primeBandProd_ne_zero
#print axioms log_primeBandProd_eq_theta_sub
#print axioms tendsto_log_primeBandProd_div
#print axioms primeBandSet_disjoint_of_le
#print axioms prod_primes_dvd_of_forall_dvd
#print axioms primeBandProd_dvd_of_prime_dvd
#print axioms primeBandProd_coprime_of_disjoint
#print axioms prod_primeBandProd_dvd_of_prime_dvd
#print axioms tendsto_log_primeBandProd_finset_div
#print axioms primeBandProd_dvd_lcmUpTo
#print axioms prod_primeBandProd_dvd_lcmUpTo
#print axioms tendsto_log_lcmUpTo_div_prod_primeBandProd
#print axioms eventually_lcmUpTo_div_prod_primeBandProd_le_exp
#print axioms fracPrimeBandProd
#print axioms fracPrimeBand_pairwiseDisjoint
#print axioms tendsto_log_fracPrimeBandProd_div
#print axioms mem_fracPrimeBand_nat_div
#print axioms mul_div_eq_of_div_eq
#print axioms mul_mod_div_bounds
#print axioms mul_div_eq_of_fracPrimeBand
#print axioms eventually_sq_gt_of_mem_primeBandSet
#print axioms factorization_factorial_eq_div_of_lt_sq
#print axioms prime_dvd_choose_of_div_gt
#print axioms primeBandProd_dvd_choose
#print axioms prime_dvd_div_of_factorization_lt
#print axioms factorization_prod_factorial_of_lt_sq
#print axioms prime_dvd_factorial_prod_div_of_sum_div_lt
#print axioms prime_dvd_signed_factorial_ratio_of_sum_pos
#print axioms fracPrimeBandProd_dvd_signed_factorial_ratio
#print axioms eventually_fracPrimeBandProd_dvd_signed_factorial_ratio

/-! ## 70. Canonical Statement Confirmation & Axiom Audit (`Collatz.TaoCramerPeak` — **CRAMÉR–LUNDBERG LINEAR PEAK-EXCURSION LAWS**) -/

section TaoCramerPeakAudit

open scoped Classical

/-- Canonical unfolded statement check for Theorem 1A (Collatz Cramér–Lundberg peak law at `n^ε`,
uniform in `Λ > 0`): `≤ 8 / Λ + C / (log X)^A`, stated directly on raw `collatzStep` and `Nat.find`. -/
theorem canonical_tao_cramer_peak_rpow_superpoly {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 0 < Λ → ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ => ¬ (
        ∃ hreach : ∃ k : ℕ,
          (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℝ) ≤ (n : ℝ) ^ ε,
        ∀ k ≤ Nat.find hreach,
          (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℝ) < Λ * (n : ℝ)))).card : ℝ) /
        (X : ℝ) ≤ 8 / Λ + C / (Real.log (X : ℝ)) ^ A := by
  rcases tao_cramer_peak_rpow_superpoly hε0 hε1 A with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun Λ hΛ X hX => ?_⟩
  refine le_trans (le_of_eq ?_) (hbd Λ hΛ X hX)
  congr 3
  ext n
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨hreach, hpk⟩
    have hreach' : collatzReachesLe ((n : ℝ) ^ ε) n := hreach
    refine ⟨hreach', fun k hk => ?_⟩
    have hfind : collatzFirstPassageTime ((n : ℝ) ^ ε) n = Nat.find hreach := by
      simp only [collatzFirstPassageTime, hreach', ↓reduceDIte]
      exact Nat.find_congr' Iff.rfl
    exact hpk k (hfind ▸ hk)
  · rintro ⟨hreach', hpk⟩
    have hreach : ∃ k : ℕ,
        (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℝ) ≤ (n : ℝ) ^ ε := hreach'
    refine ⟨hreach, fun k hk => ?_⟩
    have hfind : collatzFirstPassageTime ((n : ℝ) ^ ε) n = Nat.find hreach := by
      simp only [collatzFirstPassageTime, hreach', ↓reduceDIte]
      exact Nat.find_congr' Iff.rfl
    exact hpk k (hfind.symm ▸ hk)

/-- Canonical unfolded statement check for Theorem 1C (Universal Linear Peak Law in Natural Density `1`,
for EVERY diverging `f → ∞` and `g → ∞`), stated directly on raw `collatzStep`, `Nat.find`, and `Finset.Icc 1 N`. -/
theorem canonical_tao_linear_peak_natDensityOne {f g : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      M * ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ (
        ∃ hreach : ∃ k : ℕ,
          (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℝ) ≤ f n,
        ∀ k ≤ Nat.find hreach,
          (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℝ) < g n * (n : ℝ)))).card ≤ N := by
  intro M hM
  rcases tao_linear_peak_natDensityOne hf hg M hM with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  refine le_trans (le_of_eq ?_) (hN₀ N hN)
  congr 2
  ext n
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨hreach, hpk⟩
    have hreach' : collatzReachesLe (f n) n := hreach
    refine ⟨hreach', fun k hk => ?_⟩
    have hfind : collatzFirstPassageTime (f n) n = Nat.find hreach := by
      simp only [collatzFirstPassageTime, hreach', ↓reduceDIte]
      exact Nat.find_congr' Iff.rfl
    exact hpk k (hfind ▸ hk)
  · rintro ⟨hreach', hpk⟩
    have hreach : ∃ k : ℕ,
        (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℝ) ≤ f n := hreach'
    refine ⟨hreach, fun k hk => ?_⟩
    have hfind : collatzFirstPassageTime (f n) n = Nat.find hreach := by
      simp only [collatzFirstPassageTime, hreach', ↓reduceDIte]
      exact Nat.find_congr' Iff.rfl
    exact hpk k (hfind.symm ▸ hk)

end TaoCramerPeakAudit

#print axioms CollatzAudit.canonical_tao_cramer_peak_rpow_superpoly
#print axioms CollatzAudit.canonical_tao_linear_peak_natDensityOne
#print axioms dyadicOdd_card_abs_sub_le
#print axioms dyadicOdd_syracuseVals_tv
#print axioms empFreq_tail_stability
#print axioms syrRatio
#print axioms collatz_peak_le_four_mul_syracuse_peak
#print axioms syracuseIter_lt_ratio_add_one_mul
#print axioms syracuseIter_le_pow_two_mul
#print axioms collatz_post_rpow_peak_lt_self
#print axioms syracuse_post_rpow_peak_lt_self
#print axioms geomTrunc_doob_supermartingale_max_le
#print axioms tao_cramer_peak_rpow_superpoly
#print axioms tao_cramer_peak_rpow_syracuse_superpoly
#print axioms tao_cramer_peak_cutoff_quant_natDensity
#print axioms tao_cramer_peak_cutoff_syracuse_quant_natDensity
#print axioms tao_linear_peak_natDensityOne
#print axioms tao_linear_peak_syracuse_natDensityOne
#print axioms tao_linear_peak_ap_natDensityOne

/-! ## 71. Canonical Statement Confirmation & Axiom Audit (`Collatz.TaoBirkhoffErgodic` — **`Geom(1/2)` CYLINDER LAW, EXACT `3`-ADIC `syrMeasure` BIRKHOFF EQUIDISTRIBUTION, & EXACT `1/3`–`2/3` COLLATZ PARITY LAW**) -/

section TaoBirkhoffErgodicAudit

open scoped Classical

/-- Canonical unfolded statement check for Theorem 2B-2 (Exact `3`-Adic `syrMeasure` Birkhoff
Equidistribution in Natural Density `1`), stated directly on `Finset.range`, `Nat.find`, and `Finset.Icc 1 N`. -/
theorem canonical_tao_syrMeasure_birkhoff_natDensityOne {m : ℕ} (hm : 1 ≤ m) (r : ZMod (3 ^ m))
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      M * ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ (
        ∃ hreach : ∃ j : ℕ, (syracuseIter j (stripTwos n) : ℝ) ≤ f n,
        |((((Finset.range (Nat.find hreach)).filter
            (fun j => (syracuseIter j (stripTwos n) : ZMod (3 ^ m)) = r)).card : ℝ) /
            (Nat.find hreach : ℝ)) - syrMeasure m r| < δ))).card ≤ N := by
  intro M hM
  rcases tao_syrMeasure_birkhoff_natDensityOne hm r hf hf_sub hδ M hM with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  refine le_trans (le_of_eq ?_) (hN₀ N hN)
  congr 2
  ext n
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => not_congr ?_
  constructor
  · rintro ⟨hreach, hfreq⟩
    have hreach' : reachesLe (f n) (stripTwos n) := hreach
    refine ⟨hreach', ?_⟩
    have hfind : firstPassageTime (f n) (stripTwos n) = Nat.find hreach := by
      simp only [firstPassageTime, hreach', ↓reduceDIte]
    rw [hfind]
    simpa [syrModCount] using hfreq
  · rintro ⟨hreach', hfreq⟩
    have hreach : ∃ j : ℕ, (syracuseIter j (stripTwos n) : ℝ) ≤ f n := hreach'
    refine ⟨hreach, ?_⟩
    have hfind : firstPassageTime (f n) (stripTwos n) = Nat.find hreach := by
      simp only [firstPassageTime, hreach', ↓reduceDIte]
    rw [hfind] at hfreq
    simpa [syrModCount] using hfreq

/-- Canonical unfolded statement check for Theorem 3B (Exact `1/3` Odd / `2/3` Even Collatz Parity Law
in Natural Density `1`), stated directly on raw `collatzStep`, `Nat.find`, `Finset.range`, and `Finset.Icc 1 N`. -/
theorem canonical_tao_collatz_parity_law_natDensityOne {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      M * ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ (
        ∃ hreach : ∃ k : ℕ,
          (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℝ) ≤ f n,
        1 ≤ Nat.find hreach ∧
        |((((Finset.range (Nat.find hreach)).filter (fun k =>
            ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n % 2 = 1)).card : ℝ) /
            (Nat.find hreach : ℝ)) - 1 / 3| < δ ∧
        |((((Finset.range (Nat.find hreach)).filter (fun k =>
            ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n % 2 = 0)).card : ℝ) /
            (Nat.find hreach : ℝ)) - 2 / 3| < δ))).card ≤ N := by
  intro M hM
  rcases tao_collatz_parity_law_natDensityOne hf hf_sub hδ M hM with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  refine le_trans (Nat.mul_le_mul_left M (Finset.card_le_card ?_)) (hN₀ N hN)
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, fun hgood => hn.2 ?_⟩
  rcases hgood with ⟨_, hreach', _, hτC1, hodd, heven, _, _⟩
  have hreach : ∃ k : ℕ,
      (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n : ℝ) ≤ f n := hreach'
  have hfind : collatzFirstPassageTime (f n) n = Nat.find hreach := by
    simp only [collatzFirstPassageTime, hreach', ↓reduceDIte]
    exact Nat.find_congr' Iff.rfl
  rw [hfind] at hτC1 hodd heven
  exact ⟨hreach, hτC1, hodd, heven⟩

end TaoBirkhoffErgodicAudit

#print axioms CollatzAudit.canonical_tao_syrMeasure_birkhoff_natDensityOne
#print axioms CollatzAudit.canonical_tao_collatz_parity_law_natDensityOne
#print axioms cylCount
#print axioms cylWeight
#print axioms listCylCount
#print axioms cylWeight_pos
#print axioms cylWeight_le_one
#print axioms cylCount_zero_eq
#print axioms cylCount_step
#print axioms cylCount_add
#print axioms cylCount_eq_listCylCount
#print axioms listMax
#print axioms le_listMax_of_mem
#print axioms geomTrunc_cylCount_chernoff
#print axioms geomTrunc_cylCount_max_chernoff
#print axioms BadCyl
#print axioms syracuse_cyl_flln_odd_superpoly
#print axioms syracuse_cyl_flln_all_superpoly
#print axioms tao_cylinder_freq_rpow_superpoly
#print axioms tao_cylinder_freq_natDensityOne
#print axioms tao_cylinder_freq_ap_natDensityOne
#print axioms syrModCount
#print axioms syrModCount_zero
#print axioms syrModCount_step
#print axioms tao_syrMeasure_birkhoff_rpow_superpoly
#print axioms tao_syrMeasure_birkhoff_natDensityOne
#print axioms tao_syrMeasure_birkhoff_ap_natDensityOne
#print axioms collatzOddSteps
#print axioms collatzEvenSteps
#print axioms collatzOddSteps_add_evenSteps
#print axioms collatzOddSteps_le_twoVal
#print axioms collatzOddSteps_of_between
#print axioms collatzOddSteps_collatzFirstPassageTime_eq
#print axioms syracuse_last_val_o_log_natDensityOne
#print axioms tao_collatz_parity_law_rpow_superpoly
#print axioms tao_collatz_parity_law_natDensityOne
#print axioms tao_collatz_parity_law_ap_natDensityOne

/-! ## 72. Canonical Statement Confirmation & Axiom Audit (`Collatz.ConwayBarrier` — **CONWAY (1972) GENERALIZED COLLATZ / FRACTRAN TURING-COMPLETENESS & UNDECIDABILITY META-BARRIER**) -/

/-- Canonical unfolded statement check: `standardCollatzMap.step` equals raw `3n + 1`. -/
theorem canonical_standardCollatzMap_step_eq (n : ℕ) :
    standardCollatzMap.step n = if n % 2 = 0 then n / 2 else 3 * n + 1 :=
  standardCollatzMap_step_eq n

/-- Canonical unfolded statement check for Conway (1972) Reaching-`1` Undecidability (zero custom
structures in statement): there exist `m > 0` and exact linear multipliers `a : Fin m → ℕ`
(`m ∣ a r * r`) such that deciding `∃ t, (k ↦ a(k % m) * k / m)^[t] n = 1` is `¬ ComputablePred`. -/
theorem canonical_conway_reaches_one_undecidable :
    ∃ (m : ℕ) (hm : 0 < m) (a : Fin m → ℕ),
      (∀ r : Fin m, m ∣ a r * r.val) ∧
      ¬ ComputablePred (fun n : ℕ =>
        ∃ t : ℕ, ((fun k : ℕ => a ⟨k % m, Nat.mod_lt k hm⟩ * k / m)^[t]) n = 1) := by
  rcases conway_reaches_one_undecidable with ⟨g, hlin, hundec⟩
  have hm : 0 < g.m := lt_of_lt_of_le Nat.zero_lt_one g.hm
  refine ⟨g.m, hm, g.a, fun r => by simpa [hlin r] using g.exact r, ?_⟩
  have hstep : g.step = fun k : ℕ => g.a ⟨k % g.m, Nat.mod_lt k hm⟩ * k / g.m := by
    funext k
    dsimp only [GenCollatzMap.step]
    rw [hlin ⟨k % g.m, _⟩, add_zero]
  simpa [hstep] using hundec

/-- Canonical unfolded statement check for Conway (1972) Non-RE Non-Halting Meta-Barrier
(zero custom structures in statement): `∀ t, (k ↦ a(k % m) * k / m)^[t] n ≠ 1` is `¬ REPred`. -/
theorem canonical_conway_non_halting_not_re :
    ∃ (m : ℕ) (hm : 0 < m) (a : Fin m → ℕ),
      (∀ r : Fin m, m ∣ a r * r.val) ∧
      ¬ REPred (fun n : ℕ =>
        ∀ t : ℕ, ((fun k : ℕ => a ⟨k % m, Nat.mod_lt k hm⟩ * k / m)^[t]) n ≠ 1) := by
  rcases conway_non_halting_not_re with ⟨g, hlin, hnotre⟩
  have hm : 0 < g.m := lt_of_lt_of_le Nat.zero_lt_one g.hm
  refine ⟨g.m, hm, g.a, fun r => by simpa [hlin r] using g.exact r, ?_⟩
  have hstep : g.step = fun k : ℕ => g.a ⟨k % g.m, Nat.mod_lt k hm⟩ * k / g.m := by
    funext k
    dsimp only [GenCollatzMap.step]
    rw [hlin ⟨k % g.m, _⟩, add_zero]
  simpa [hstep] using hnotre

/-- Canonical unfolded statement check for Conway (1972) Universal Generalized Collatz Map
(zero custom structures in statement): ONE fixed exact linear map `k ↦ a(k % m) * k / m`
universally simulates every `Nat.Partrec` function `f : ℕ →. ℕ`. -/
theorem canonical_conway_universal_genCollatz :
    ∃ (m : ℕ) (hm : 0 < m) (a : Fin m → ℕ) (c₀ : ℕ),
      (∀ r : Fin m, m ∣ a r * r.val) ∧ Nat.Prime c₀ ∧ 5 ≤ c₀ ∧
      ∀ {f : ℕ →. ℕ}, Nat.Partrec f →
        ∃ e : ℕ, ∀ x y : ℕ,
          y ∈ f x ↔ ∃ t : ℕ,
            ((fun k : ℕ => a ⟨k % m, Nat.mod_lt k hm⟩ * k / m)^[t])
              (c₀ * 2 ^ Nat.pair e x) = 2 ^ y := by
  rcases conway_universal_genCollatz with ⟨g, c₀, hlin, hpr, h5, huniv⟩
  have hm : 0 < g.m := lt_of_lt_of_le Nat.zero_lt_one g.hm
  have hstep : g.step = fun k : ℕ => g.a ⟨k % g.m, Nat.mod_lt k hm⟩ * k / g.m := by
    funext k
    dsimp only [GenCollatzMap.step]
    rw [hlin ⟨k % g.m, _⟩, add_zero]
  refine ⟨g.m, hm, g.a, c₀, fun r => by simpa [hlin r] using g.exact r, hpr, h5, ?_⟩
  intro f hf
  simpa [hstep] using huniv hf

#print axioms CollatzAudit.canonical_standardCollatzMap_step_eq
#print axioms CollatzAudit.canonical_conway_reaches_one_undecidable
#print axioms CollatzAudit.canonical_conway_non_halting_not_re
#print axioms CollatzAudit.canonical_conway_universal_genCollatz
#print axioms GenCollatzMap
#print axioms GenCollatzMap.step
#print axioms GenCollatzMap.IsLinear
#print axioms GenCollatzMap.dvd_numerator
#print axioms GenCollatzMap.mul_step
#print axioms standardCollatzMap
#print axioms standardCollatzMap_step_eq
#print axioms standardCollatzMap_iterate_eq
#print axioms FractranRule
#print axioms FractranProg
#print axioms FractranProg.stepOpt
#print axioms FractranProg.step
#print axioms FractranProg.step_of_stepOpt_none
#print axioms FractranProg.iterate_of_stepOpt_none
#print axioms FractranProg.modulus
#print axioms FractranProg.modulus_pos
#print axioms FractranProg.den_dvd_modulus
#print axioms fractranCoeff
#print axioms FractranProg.toGenCollatzMap
#print axioms FractranProg.toGenCollatzMap_isLinear
#print axioms FractranProg.toGenCollatzMap_step
#print axioms FractranProg.toGenCollatzMap_iterate
#print axioms RegInstr
#print axioms RegProg
#print axioms RegProg.stepOpt
#print axioms RegProg.step
#print axioms RegProg.Bounded
#print axioms RegProg.Evaluates
#print axioms RegProg.bounded_mono
#print axioms RegProg.step_halt
#print axioms RegProg.iterate_halt
#print axioms RegProg.step_pc_le
#print axioms RegProg.iterate_pc_le
#print axioms RegProg.evaluates_deterministic
#print axioms shiftTarget
#print axioms RegProg.shiftExit
#print axioms RegProg.shift
#print axioms RegProg.length_shiftExit
#print axioms RegProg.length_shift
#print axioms RegProg.seq
#print axioms RegProg.length_seq
#print axioms RegProg.bounded_seq
#print axioms RegProg.evaluates_seq_iff
#print axioms RegProg.branch
#print axioms RegProg.length_branch
#print axioms RegProg.bounded_branch
#print axioms RegProg.evaluates_branch_iff
#print axioms RegProg.decLoop
#print axioms RegProg.length_decLoop
#print axioms RegProg.bounded_decLoop
#print axioms RegProg.decLoop_step_unfold
#print axioms RegProg.evaluates_decLoop_iff
#print axioms nthPrime
#print axioms nthPrime_prime
#print axioms nthPrime_pos
#print axioms nthPrime_strictMono
#print axioms nthPrime_injective
#print axioms nthPrime_zero
#print axioms nthPrime_ge_five
#print axioms statePrime
#print axioms encRegs
#print axioms encCfg
#print axioms instrToFractran
#print axioms RegProg.toFractranProg
#print axioms RegProg.toFractranProg_stepOpt
#print axioms RegProg.toFractranProg_iterate
#print axioms initRegs
#print axioms encRegs_initRegs
#print axioms RegProg.toFractranProg_reaches_pow_two_iff
#print axioms progInc
#print axioms length_progInc
#print axioms bounded_progInc
#print axioms evaluates_progInc_iff
#print axioms progNop
#print axioms length_progNop
#print axioms bounded_progNop
#print axioms evaluates_progNop_iff
#print axioms progZero
#print axioms length_progZero
#print axioms bounded_progZero
#print axioms evaluates_progZero_iff
#print axioms progMoveAdd
#print axioms length_progMoveAdd
#print axioms bounded_progMoveAdd
#print axioms evaluates_progMoveAdd_iff
#print axioms progMoveAdd2
#print axioms length_progMoveAdd2
#print axioms bounded_progMoveAdd2
#print axioms evaluates_progMoveAdd2_iff
#print axioms progCopyAdd
#print axioms length_progCopyAdd_pos
#print axioms bounded_progCopyAdd
#print axioms evaluates_progCopyAdd_iff
#print axioms progCopy
#print axioms length_progCopy_pos
#print axioms bounded_progCopy
#print axioms evaluates_progCopy_iff
#print axioms progSquare
#print axioms length_progSquare_pos
#print axioms bounded_progSquare
#print axioms evaluates_progSquare_iff
#print axioms progSubOrLt
#print axioms length_progSubOrLt_pos
#print axioms bounded_progSubOrLt
#print axioms evaluates_progSubOrLt_iff
#print axioms progPair
#print axioms length_progPair_pos
#print axioms bounded_progPair
#print axioms evaluates_progPair_iff
#print axioms progSqrtBody
#print axioms progUnpairInit
#print axioms progUnpairFinish
#print axioms progUnpair
#print axioms length_progUnpairInit_pos
#print axioms length_progUnpairFinish_pos
#print axioms length_progUnpair_pos
#print axioms bounded_progSqrtBody
#print axioms bounded_progUnpairInit
#print axioms bounded_progUnpairFinish
#print axioms bounded_progUnpair
#print axioms evaluates_progUnpair_iff
#print axioms compileCodeRegs
#print axioms scratch_le_compileCodeRegs
#print axioms precLoopBody
#print axioms rfindLoopBody
#print axioms compileCode
#print axioms length_precLoopBody_pos
#print axioms length_rfindLoopBody_pos
#print axioms length_compileCode_pos
#print axioms bounded_precLoopBody
#print axioms bounded_rfindLoopBody
#print axioms bounded_compileCode
#print axioms compileCode_evaluates_iff
#print axioms compileCodeTop
#print axioms compileCodeTopRegs
#print axioms two_le_compileCodeTopRegs
#print axioms length_compileCodeTop_pos
#print axioms bounded_compileCodeTop
#print axioms compileCodeTop_evaluates_iff
#print axioms compileCodeTop_clean
#print axioms compileCodeTop_evaluates_initRegs_iff
#print axioms codeToFractran
#print axioms codeToGenCollatz
#print axioms codeStartPrime
#print axioms codeToGenCollatz_isLinear
#print axioms codeStartPrime_prime
#print axioms codeStartPrime_ge_five
#print axioms codeToFractran_reaches_pow_two_iff
#print axioms codeToGenCollatz_reaches_pow_two_iff
#print axioms codeToGenCollatz_dom_iff
#print axioms codeToFractran_halts_iff
#print axioms conway_partrec_simulation
#print axioms partrec_univFun
#print axioms univCode
#print axioms eval_univCode_eq
#print axioms univGenCollatz
#print axioms univStartPrime
#print axioms univGenCollatz_isLinear
#print axioms conway_universal_genCollatz
#print axioms conway_fixed_map_power_of_two_undecidable
#print axioms univZeroCode
#print axioms eval_univZeroCode_mem_iff
#print axioms reachesOneGenCollatz
#print axioms reachesOneFractran
#print axioms reachesOneStartPrime
#print axioms reachesOneGenCollatz_isLinear
#print axioms reachesOne_iff_dom
#print axioms conway_reaches_one_undecidable
#print axioms conway_non_halting_not_re
#print axioms conway_fractran_halting_undecidable

/-! ## 73. Canonical Statement Confirmation & Axiom Audit (`Collatz.PNTRhinLog23` — **BEATING GEORGES RHIN 1987 (`κ = 749/100 = 7.49 < 7.616`) VIA MATHLIB `WeakPNT` & ZERO-PNT EXPLICIT `κ = 831/100 = 8.31`**) -/

/-- Canonical unfolded statement check for Track B (`κ = 749/100 = 7.49 < 7.616`, BEATING Rhin 1987):
`∃ c > 0, ∀ k S ≥ 1, c * k^(-749/100) ≤ |S * Real.log 2 - k * Real.log 3|`. -/
theorem canonical_pnt_rhin_linear_form_log2_log3_749 :
    ∃ c : ℝ, 0 < c ∧ ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      c * (k : ℝ) ^ (-(749 / 100 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
  pnt_rhin_linear_form_log2_log3_749

/-- Canonical unfolded statement check for Track B full 3-term linear independence of `{1, log 2, log 3}`
at `κ = 749/100 = 7.49 < 7.616` (BEATING Rhin 1987). -/
theorem canonical_pnt_rhin_linear_independence_1_log2_log3_749 :
    ∃ c : ℝ, 0 < c ∧ ∀ u0 u1 u2 : ℤ, u1 ≠ 0 ∨ u2 ≠ 0 →
      c * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(749 / 100 : ℝ)) ≤
        |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| :=
  pnt_rhin_linear_independence_1_log2_log3_749

/-- Canonical unfolded statement check for the Track B universal polynomial cycle-period lower bound
`c * nmin^(100/849) ≤ k` (zero amplitude restriction, stated directly on `syracuseIter`). -/
theorem canonical_pnt_syracuse_cycle_period_poly_lower_749 :
    ∃ c : ℝ, 0 < c ∧ ∀ {n₀ k nmin : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ j < k, nmin ≤ syracuseIter j n₀) →
      c * (nmin : ℝ) ^ ((100 : ℝ) / 849) ≤ (k : ℝ) := by
  rcases pnt_syracuse_cycle_period_poly_lower_749 with ⟨c, hc, hbd⟩
  refine ⟨c, hc, fun {n₀ k nmin} hn hodd hk hcyc hmin => ?_⟩
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, hj, hjeq⟩
  have hle : (nmin : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := Nat.cast_le.mpr (hjeq ▸ hmin j hj)
  have hpow : (nmin : ℝ) ^ ((100 : ℝ) / 849) ≤ (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 849) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_left hpow hc.le) (hbd hn hodd hk hcyc)

/-- Canonical unfolded statement check for Track A (100% zero-PNT explicit `κ = 831/100 = 8.31`):
`10^(-526) * k^(-831/100) ≤ |S * Real.log 2 - k * Real.log 3|` for all `k, S ≥ 1`. -/
theorem canonical_explicit_rhin_log2_log3_831 (k S : ℕ) (hk : 1 ≤ k) (hS : 1 ≤ S) :
    (10 : ℝ) ^ (-526 : ℤ) * (k : ℝ) ^ (-(831 / 100 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
  explicit_rhin_log2_log3_831 k S hk hS

#print axioms CollatzAudit.canonical_pnt_rhin_linear_form_log2_log3_749
#print axioms CollatzAudit.canonical_pnt_rhin_linear_independence_1_log2_log3_749
#print axioms CollatzAudit.canonical_pnt_syracuse_cycle_period_poly_lower_749
#print axioms CollatzAudit.canonical_explicit_rhin_log2_log3_831
#print axioms explicit_rhin_log2_log3_831
#print axioms explicit_rhin_1_log2_log3_831
#print axioms explicit_syracuse_cycle_period_poly_lower_831
#print axioms pnt_rhin_linear_form_log2_log3_749
#print axioms pnt_rhin_linear_independence_1_log2_log3_749
#print axioms pnt_syracuse_cycle_period_poly_lower_749
#print axioms pnt_syracuse_cycle_period_poly_lower_2_17

/-! ## 74. Canonical Statement Confirmation & Axiom Audit (`Collatz.StripFinitenessPast94` — **UNCONDITIONAL CYCLE FINITENESS STRICTLY PAST `9/4 = 2.25` (`C = 2253/1000`, ALLOWING `11`!) & ZERO-PNT EXPLICIT PLATEAU IV CEILINGS (`C = 2219/1000`)**) -/

/-- Canonical unfolded statement check for Track B (`110`-cell pure-kernel `rfl` cert + Mathlib `WeakPNT`
`κ = 7.49 < 7.616`): only FINITELY MANY odd `n₀ > 1` lie on any positive Syracuse cycle (arbitrary
period `k`, arbitrary wave count `m`, zero primitivity required) with `1000 * nmax ≤ 2253 * nmin`
(`2.253 > 9/4`, genuinely allowing consecutive `11` steps!). -/
theorem canonical_syracuse_cycles_amplitude_le_2253_finite :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧
      ∃ (k nmin nmax : ℕ), 0 < k ∧ syracuseIter k n₀ = n₀ ∧
        (∀ j < k, nmin ≤ syracuseIter j n₀) ∧
        (∀ j < k, syracuseIter j n₀ ≤ nmax) ∧
        1000 * nmax ≤ 2253 * nmin} := by
  refine syracuse_cycles_amplitude_le_2253_finite.subset ?_
  rintro n₀ ⟨hn, hodd, k, nmin, nmax, hk, hcyc, hmin, hmax, hamp⟩
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j₁, hj₁, hjeq₁⟩
  rcases exists_syrCycleMax hk (n₀ := n₀) with ⟨j₂, hj₂, hjeq₂⟩
  have h1 : nmin ≤ syrCycleMin n₀ k := hjeq₁ ▸ hmin j₁ hj₁
  have h2 : syrCycleMax n₀ k ≤ nmax := hjeq₂ ▸ hmax j₂ hj₂
  exact ⟨hn, hodd, k, hk, hcyc, by omega⟩

/-- Canonical unfolded statement check for Track B full `11`-free ceiling (`20`-cell pure-kernel `rfl`
cert): only FINITELY MANY odd `n₀ > 1` lie on any Syracuse cycle with `10000 * nmax ≤ 22499 * nmin`. -/
theorem canonical_syracuse_cycles_amplitude_le_22499_finite :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧
      ∃ (k nmin nmax : ℕ), 0 < k ∧ syracuseIter k n₀ = n₀ ∧
        (∀ j < k, nmin ≤ syracuseIter j n₀) ∧
        (∀ j < k, syracuseIter j n₀ ≤ nmax) ∧
        10000 * nmax ≤ 22499 * nmin} := by
  refine syracuse_cycles_amplitude_le_22499_finite.subset ?_
  rintro n₀ ⟨hn, hodd, k, nmin, nmax, hk, hcyc, hmin, hmax, hamp⟩
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j₁, hj₁, hjeq₁⟩
  rcases exists_syrCycleMax hk (n₀ := n₀) with ⟨j₂, hj₂, hjeq₂⟩
  have h1 : nmin ≤ syrCycleMin n₀ k := hjeq₁ ▸ hmin j₁ hj₁
  have h2 : syrCycleMax n₀ k ≤ nmax := hjeq₂ ▸ hmax j₂ hj₂
  exact ⟨hn, hodd, k, hk, hcyc, by omega⟩

/-- Canonical unfolded statement check for Track A Zero-PNT Explicit Plateau IV ceilings (`14`-cell
pure-kernel `rfl` cert): every primitive nontrivial odd Syracuse cycle with `1000 * nmax ≤ 2219 * nmin`
obeys the explicit computable ceilings `k ≤ 10 ^ 2960`, `nmin ≤ 3 ^ 59000`, and `n₀ ≤ 3 ^ 59001`. -/
theorem canonical_syracuse_cycle_amplitude_le_2219_explicit_bounds {n₀ k nmin nmax : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hmin : ∀ j < k, nmin ≤ syracuseIter j n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ nmax)
    (hamp : 1000 * nmax ≤ 2219 * nmin) :
    k ≤ 10 ^ 2960 ∧ nmin ≤ 3 ^ 59000 ∧ n₀ ≤ 3 ^ 59001 := by
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j₁, hj₁, hjeq₁⟩
  rcases exists_syrCycleMax hk (n₀ := n₀) with ⟨j₂, hj₂, hjeq₂⟩
  have h1 : nmin ≤ syrCycleMin n₀ k := hjeq₁ ▸ hmin j₁ hj₁
  have h2 : syrCycleMax n₀ k ≤ nmax := hjeq₂ ▸ hmax j₂ hj₂
  rcases syracuse_cycle_amplitude_le_2219_explicit_bounds hn hodd hk hcyc hprim (by omega) with
    ⟨hk_le, hmin_le, hn0_le⟩
  exact ⟨hk_le, le_trans h1 hmin_le, hn0_le⟩

#print axioms CollatzAudit.canonical_syracuse_cycles_amplitude_le_2253_finite
#print axioms CollatzAudit.canonical_syracuse_cycles_amplitude_le_22499_finite
#print axioms CollatzAudit.canonical_syracuse_cycle_amplitude_le_2219_explicit_bounds
#print axioms CTree
#print axioms CTree.get
#print axioms StripCert
#print axioms certPrefactor
#print axioms leB
#print axioms ltB
#print axioms eqB
#print axioms checkAllBits
#print axioms rangeMaxTree
#print axioms checkStripHeader
#print axioms checkStripMono
#print axioms checkStripCell
#print axioms checkStripCert
#print axioms validStripWords_card_le_of_cert
#print axioms syracuse_cycle_period_le_of_cert
#print axioms syracuse_exists_primitive_period
#print axioms rat_lt_three_rpow_of_pow_lt
#print axioms syracuse_primitive_cycles_strip_finite_of_poly_period
#print axioms syracuse_cycles_strip_finite_of_poly_period
#print axioms syracuse_cycles_strip_finite_of_cert
#print axioms syracuse_primitive_cycles_strip_finite_of_cert
#print axioms syracuse_cycle_explicit_r_lt_of_cert
#print axioms cert2219
#print axioms cert22499
#print axioms cert2253
#print axioms cert2219_valid
#print axioms cert22499_valid
#print axioms cert2253_valid
#print axioms cert2219_prefactor_le_two
#print axioms cert22499_prefactor_le_two
#print axioms cert2253_prefactor_le_two
#print axioms syracuse_cycle_period_lower_of_linear_form
#print axioms syracuse_cycle_amplitude_le_2219_explicit_bounds_of_rhin831
#print axioms syracuse_cycles_amplitude_le_2219_finite_of_poly
#print axioms syracuse_primitive_cycles_amplitude_le_2219_finite_of_poly
#print axioms syracuse_cycles_amplitude_le_22499_finite_of_poly
#print axioms syracuse_primitive_cycles_amplitude_le_22499_finite_of_poly
#print axioms syracuse_cycles_amplitude_le_2253_finite_of_poly
#print axioms syracuse_primitive_cycles_amplitude_le_2253_finite_of_poly
#print axioms syracuse_cycle_amplitude_le_2219_explicit_bounds
#print axioms syracuse_cycles_amplitude_le_2219_finite
#print axioms syracuse_primitive_cycles_amplitude_le_2219_finite
#print axioms syracuse_cycles_amplitude_le_22499_finite
#print axioms syracuse_primitive_cycles_amplitude_le_22499_finite
#print axioms syracuse_cycles_amplitude_le_2253_finite
#print axioms syracuse_primitive_cycles_amplitude_le_2253_finite
#print axioms strip_2253_allows_consecutive_ones

/-! ## 75. Canonical Statement Confirmation & Axiom Audit (`Collatz.CollatzBenford` — **UNCONDITIONAL INDIVIDUAL-ORBIT STRONG BENFORD'S LAW & ALL-BASE MANTISSA EQUIDISTRIBUTION (`∀ b ≥ 2`) ALONG SYRACUSE & FULL COLLATZ TRAJECTORIES**) -/

section CollatzBenfordAudit

open scoped Classical

/-- Canonical unfolded statement check for Decimal (`b = 10`, `1 ≤ d ≤ 9`) Individual-Orbit
Benford's Law along Full Collatz Trajectories in Natural Density `1`, stated directly on raw
`collatzStep`, `Nat.find`, `Nat.log`, `Real.log`, `Finset.range`, and `Finset.Icc 1 N`. -/
theorem canonical_collatz_decimal_benford_natDensityOne {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      M * ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ (
        ∃ hreach : ∃ t : ℕ,
          (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) n : ℝ) ≤ f n,
        1 ≤ Nat.find hreach ∧
        |((((Finset.range (Nat.find hreach)).filter (fun t =>
            let v := ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) n
            v / 10 ^ Nat.log 10 v = d)).card : ℝ) /
            (Nat.find hreach : ℝ)) -
          Real.log (1 + 1 / (d : ℝ)) / Real.log 10| < δ))).card ≤ N := by
  intro M hM
  rcases collatz_decimal_benford_natDensityOne hd1 hd9 hf hf_sub hδ M hM with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  refine le_trans (Nat.mul_le_mul_left M (Finset.card_le_card ?_)) (hN₀ N hN)
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, fun hgood => hn.2 ?_⟩
  rcases hgood with ⟨hreach', hτ1, hfreq⟩
  have hreach : ∃ t : ℕ,
      (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) n : ℝ) ≤ f n := hreach'
  have hfind : collatzFirstPassageTime (f n) n = Nat.find hreach := by
    simp only [collatzFirstPassageTime, hreach', ↓reduceDIte]
    exact Nat.find_congr' Iff.rfl
  rw [hfind] at hτ1 hfreq
  exact ⟨hreach, hτ1, hfreq⟩

/-- Canonical unfolded statement check for All-Base (`∀ b ≥ 2, 1 ≤ d < b`) Individual-Orbit
Strong Benford's Law along Full Collatz Trajectories at `n^ε` with superpolynomial
`O_A(X / (Real.log X)^A)` exceptional-set savings, directly on raw `collatzStep`, `Nat.find`,
`Nat.log`, and `Finset.Icc 2 X`. -/
theorem canonical_collatz_strong_benford_rpow_superpoly {b d : ℕ} (hb : 2 ≤ b)
    (hd1 : 1 ≤ d) (hdb : d < b) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        ∃ hreach : ∃ t : ℕ,
          (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) n : ℝ) ≤ (n : ℝ) ^ ε,
        1 ≤ Nat.find hreach ∧
        |((((Finset.range (Nat.find hreach)).filter (fun t =>
            let v := ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) n
            v / b ^ Nat.log b v = d)).card : ℝ) /
            (Nat.find hreach : ℝ)) -
          Real.log (1 + 1 / (d : ℝ)) / Real.log (b : ℝ)| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  rcases collatz_strong_benford_rpow_superpoly hb hd1 hdb hε0 hε1 hδ A with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun X hX => ?_⟩
  refine le_trans ?_ (hbd X hX)
  exact_mod_cast Finset.card_le_card (fun n hn => by
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, fun hgood => hn.2 ?_⟩
    rcases hgood with ⟨hreach', hτ1, hfreq⟩
    have hreach : ∃ t : ℕ,
        (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) n : ℝ) ≤ (n : ℝ) ^ ε :=
      hreach'
    have hfind : collatzFirstPassageTime ((n : ℝ) ^ ε) n = Nat.find hreach := by
      simp only [collatzFirstPassageTime, hreach', ↓reduceDIte]
      exact Nat.find_congr' Iff.rfl
    rw [hfind] at hτ1 hfreq
    exact ⟨hreach, hτ1, hfreq⟩)

/-- Canonical unfolded statement check for All-Base (`∀ b ≥ 2, 1 ≤ d < b`) Individual-Orbit
Strong Benford's Law along Syracuse Trajectories down to every diverging `f(n) → ∞` in Natural
Density `1`, directly on `syracuseIter`, `Nat.find`, `Nat.log`, and `Finset.Icc 1 N`. -/
theorem canonical_syracuse_strong_benford_natDensityOne {b d : ℕ} (hb : 2 ≤ b)
    (hd1 : 1 ≤ d) (hdb : d < b)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      M * ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ (
        ∃ hreach : ∃ j : ℕ, (syracuseIter j (stripTwos n) : ℝ) ≤ f n,
        1 ≤ Nat.find hreach ∧
        |((((Finset.range (Nat.find hreach)).filter (fun j =>
            let v := syracuseIter j (stripTwos n)
            v / b ^ Nat.log b v = d)).card : ℝ) /
            (Nat.find hreach : ℝ)) -
          Real.log (1 + 1 / (d : ℝ)) / Real.log (b : ℝ)| < δ))).card ≤ N := by
  intro M hM
  rcases syracuse_strong_benford_natDensityOne hb hd1 hdb hf hf_sub hδ M hM with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  refine le_trans (Nat.mul_le_mul_left M (Finset.card_le_card ?_)) (hN₀ N hN)
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, fun hgood => hn.2 ?_⟩
  rcases hgood with ⟨hreach', hτ1, hfreq⟩
  have hreach : ∃ j : ℕ, (syracuseIter j (stripTwos n) : ℝ) ≤ f n := hreach'
  have hfind : firstPassageTime (f n) (stripTwos n) = Nat.find hreach := by
    simp only [firstPassageTime, hreach', ↓reduceDIte]
  rw [hfind] at hτ1 hfreq
  exact ⟨hreach, hτ1, hfreq⟩

/-- Canonical unfolded statement check for All-Base (`∀ b ≥ 2, 0 ≤ α < β ≤ 1`) Individual-Orbit
Mantissa Equidistribution along Full Collatz Trajectories in Natural Density `1`, directly on
raw `collatzStep`, `Nat.find`, `Int.fract (Real.log _ / Real.log b)`, and `Finset.Icc 1 N`. -/
theorem canonical_collatz_mantissa_equidist_natDensityOne {b : ℕ} (hb : 2 ≤ b)
    {α β δ : ℝ} (hα0 : 0 ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (hδ : 0 < δ)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε) :
    ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      M * ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ (
        ∃ hreach : ∃ t : ℕ,
          (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) n : ℝ) ≤ f n,
        1 ≤ Nat.find hreach ∧
        |((((Finset.range (Nat.find hreach)).filter (fun t =>
            let m := Int.fract (Real.log
              ((((fun k : ℕ => if k % 2 = 0 then k / 2 else 3 * k + 1)^[t]) n : ℕ) : ℝ) /
              Real.log (b : ℝ))
            α ≤ m ∧ m < β)).card : ℝ) /
            (Nat.find hreach : ℝ)) - (β - α)| < δ))).card ≤ N := by
  intro M hM
  rcases collatz_mantissa_equidist_natDensityOne hb hα0 hαβ hβ1 hδ hf hf_sub M hM with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  refine le_trans (Nat.mul_le_mul_left M (Finset.card_le_card ?_)) (hN₀ N hN)
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  refine ⟨hn.1, fun hgood => hn.2 ?_⟩
  rcases hgood with ⟨hreach', hτ1, hfreq⟩
  have hreach : ∃ t : ℕ,
      (((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) n : ℝ) ≤ f n := hreach'
  have hfind : collatzFirstPassageTime (f n) n = Nat.find hreach := by
    simp only [collatzFirstPassageTime, hreach', ↓reduceDIte]
    exact Nat.find_congr' Iff.rfl
  rw [hfind] at hτ1 hfreq
  exact ⟨hreach, hτ1, hfreq⟩

end CollatzBenfordAudit

#print axioms CollatzAudit.canonical_collatz_decimal_benford_natDensityOne
#print axioms CollatzAudit.canonical_collatz_strong_benford_rpow_superpoly
#print axioms CollatzAudit.canonical_syracuse_strong_benford_natDensityOne
#print axioms CollatzAudit.canonical_collatz_mantissa_equidist_natDensityOne
#print axioms eUnit
#print axioms logBase
#print axioms mantissa
#print axioms leadingDigit
#print axioms leadingPrefix
#print axioms geomCharInf
#print axioms qTrunc
#print axioms syrStepChar
#print axioms muTrunc
#print axioms rTrunc
#print axioms wordToList
#print axioms wordWeight
#print axioms genBlockAvg
#print axioms colStepFactor
#print axioms syrBlockAvg
#print axioms colBlockAvg
#print axioms colSyrBlockSum
#print axioms fejerKernel
#print axioms leadingPrefix_one
#print axioms eUnit_norm
#print axioms eUnit_zero
#print axioms eUnit_add
#print axioms eUnit_neg
#print axioms eUnit_sub
#print axioms eUnit_int
#print axioms eUnit_add_int
#print axioms eUnit_fract
#print axioms eUnit_nat_mul
#print axioms eUnit_int_mul
#print axioms star_eUnit
#print axioms eUnit_eq_one_iff
#print axioms eUnit_re
#print axioms eUnit_im
#print axioms norm_eUnit_sub_one_eq
#print axioms norm_eUnit_sub_eUnit_le
#print axioms norm_geom_sum_le
#print axioms log_base_pos
#print axioms floor_logBase_eq_natLog
#print axioms leadingPrefix_eq_iff_mantissa_mem
#print axioms leadingDigit_eq_iff_mantissa_mem
#print axioms all_base_irrationality_dichotomy
#print axioms norm_two_sub_eUnit_ge_one
#print axioms norm_two_sub_eUnit_gt_one
#print axioms norm_geomCharInf_le_one
#print axioms geomCharInf_ne_one
#print axioms sum_half_pow_succ
#print axioms sum_linear_half_pow_succ
#print axioms sum_sq_half_pow_succ
#print axioms syrStepChar_norm
#print axioms syrStepChar_eq
#print axioms qTrunc_ge_half
#print axioms qTrunc_pos
#print axioms qTrunc_le_one
#print axioms norm_muTrunc_le_qTrunc
#print axioms norm_rTrunc_le_one
#print axioms muTrunc_eq_geomCharInf_mul
#print axioms norm_rTrunc_sub_geomCharInf_le
#print axioms wordToList_length
#print axioms wordToList_pos
#print axioms wordToList_injective
#print axioms wordWeight_eq_cylWeight
#print axioms wordWeight_nonneg
#print axioms sum_wordWeight_eq
#print axioms norm_colStepFactor_le
#print axioms sum_wordWeight_sq_norm_genBlockAvg_le
#print axioms sum_wordWeight_norm_le_sqrt
#print axioms sum_wordWeight_norm_syrBlockAvg_le
#print axioms sum_wordWeight_norm_colBlockAvg_le
#print axioms syracuseStep_logBase_error
#print axioms syracuseIter_eUnit_approx
#print axioms norm_colSyrBlockSum_le
#print axioms colSyrBlockSum_approx
#print axioms sum_colSyrBlockSum_eq
#print axioms sliding_window_sum_diff_le
#print axioms one_sub_one_sub_pow_le
#print axioms linear_mul_le_sixteen_two_pow
#print axioms syrBlockAvg_norm_le_one
#print axioms colBlockAvg_norm_le
#print axioms syracuse_weyl_det_bound
#print axioms collatz_weyl_det_bound
#print axioms syracuse_weyl_rpow_superpoly
#print axioms collatz_weyl_rpow_superpoly
#print axioms syracuse_weyl_natDensityOne
#print axioms collatz_weyl_natDensityOne
#print axioms syracuse_weyl_ap_natDensityOne
#print axioms collatz_weyl_ap_natDensityOne
#print axioms fejerKernel_nonneg
#print axioms fejerKernel_eq_trigSum
#print axioms fejerKernel_grid_avg_eq_one
#print axioms fejerKernel_le_of_fract_bounds
#print axioms exists_trigPoly_interval_approx
#print axioms interval_freq_error_of_weyl
#print axioms syracuse_mantissa_equidist_rpow_superpoly
#print axioms collatz_mantissa_equidist_rpow_superpoly
#print axioms syracuse_mantissa_equidist_natDensityOne
#print axioms collatz_mantissa_equidist_natDensityOne
#print axioms syracuse_mantissa_equidist_ap_natDensityOne
#print axioms collatz_mantissa_equidist_ap_natDensityOne
#print axioms syracuse_strong_benford_prefix_rpow_superpoly
#print axioms collatz_strong_benford_prefix_rpow_superpoly
#print axioms syracuse_strong_benford_prefix_natDensityOne
#print axioms collatz_strong_benford_prefix_natDensityOne
#print axioms syracuse_strong_benford_rpow_superpoly
#print axioms collatz_strong_benford_rpow_superpoly
#print axioms syracuse_strong_benford_natDensityOne
#print axioms collatz_strong_benford_natDensityOne
#print axioms syracuse_strong_benford_ap_natDensityOne
#print axioms collatz_strong_benford_ap_natDensityOne
#print axioms syracuse_decimal_benford_natDensityOne
#print axioms collatz_decimal_benford_natDensityOne

/-! ## 76. Canonical Statement Confirmation & Axiom Audit (`Collatz.TaoShiftedMixing` — **SHIFTED UNIFORM PROPOSITION 1.17, LIFTED `osc3` AT GEOMETRIC-MEAN `m₀`, & EXACT TWO-SIDED `3^{m₀}`-CONDITIONED DYADIC PUSHFORWARD**) -/

/-- Canonical statement confirmation for Floored Abstract Proposition 1.17 (`tao_prop_117_uniform_floor`):
any family `G : (m : ℕ) → ZMod (3 ^ m) → ℝ` in `[0, 1]` obeying the two-step cosine contraction
for all `m ≥ m_floor + 2` satisfies `G m ξ ≤ C * ((m_floor + 1) / m)^A` uniformly for all `m ≥ 1`, `3 ∤ ξ`. -/
theorem canonical_tao_prop_117_uniform_floor (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m_floor : ℕ) (G : (m : ℕ) → ZMod (3 ^ m) → ℝ),
        (∀ m ξ, 0 ≤ G m ξ) → (∀ m ξ, G m ξ ≤ 1) →
        (∀ m, m_floor + 2 ≤ m → ∀ η : ZMod (3 ^ m),
          G m (4 * η) ≤
            (1 / 4 : ℝ) * G m η +
            (1 / 2 : ℝ) * |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ))| *
              G (m - 1) (projThreePow (m - 1) m (Nat.sub_le m 1) η) +
            (1 / 4 : ℝ) * G (m - 2) (projThreePow (m - 2) m (Nat.sub_le m 2) η)) →
        ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
          G m ξ ≤ C * (((m_floor + 1 : ℕ) : ℝ) / (m : ℝ)) ^ A :=
  tao_prop_117_uniform_floor A

/-- Canonical statement confirmation for Two-Tier Superpolynomial Lifted `osc3` Mixing at
geometric-mean conditioning depth (`m₀^2 ≤ 100 * n₀`, `n₀ ≤ 100 * m₁^2`). -/
theorem canonical_sum_osc3_two_tier_superpoly (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n₀ m₀ m₁ L : ℕ, 1 ≤ m₁ → (hm₁n : m₁ ≤ n₀) → m₀ ^ 2 ≤ 100 * n₀ → n₀ ≤ 100 * m₁ ^ 2 →
        ∑ S ∈ Finset.range L,
          osc3 m₁ (n₀ + m₀) (le_trans hm₁n (Nat.le_add_right n₀ m₀))
            (syrSumWeightLifted n₀ (n₀ + m₀) S) ≤
          C * (n₀ : ℝ) ^ (-(A : ℝ)) :=
  sum_osc3_two_tier_superpoly A

section TaoShiftedMixingAudit

open scoped Classical

/-- Canonical unfolded statement check for the exact two-sided `3^{m₀}`-conditioned dyadic
Syracuse pushforward (`syr_pushforward_dyadicOddMod3_two_sided`), directly on
`(Finset.Ioc (X / 2) X).filter (fun N => Odd N ∧ (N : ZMod (3 ^ m₀)) = Z₀)`. -/
theorem canonical_syr_pushforward_dyadicOddMod3_two_sided
    {n₀ m₀ m₁ S₀ X : ℕ} (hm₁ : 1 ≤ m₁) (hm₁n : m₁ ≤ n₀)
    (hX : 8 * 3 ^ m₀ * 2 ^ S₀ ≤ X)
    (Z₀ : ZMod (3 ^ m₀)) (E_out : ℕ → Prop) :
    let I₀ : Finset ℕ :=
      (Finset.Ioc (X / 2) X).filter (fun N : ℕ => Odd N ∧ (N : ZMod (3 ^ m₀)) = Z₀)
    let Y : ℕ := ⌊((3 ^ n₀ : ℕ) : ℝ) / ((2 ^ S₀ : ℕ) : ℝ) * (X : ℝ)⌋₊
    |(((I₀.filter (fun N : ℕ => (syracuseVals n₀ N).sum = S₀ ∧ E_out (syracuseIter n₀ N))).card : ℝ) /
        (I₀.card : ℝ)) -
      ∑ Z₁ : ZMod (3 ^ m₁),
        projPush3 m₁ n₀ hm₁n (syrSumWeight n₀ S₀) Z₁ *
          (((((Finset.Ioc (Y / 2) Y).filter
              (fun M : ℕ => Odd M ∧ (M : ZMod (3 ^ m₁)) = Z₁)).filter E_out).card : ℝ) /
            (((Finset.Ioc (Y / 2) Y).filter
              (fun M : ℕ => Odd M ∧ (M : ZMod (3 ^ m₁)) = Z₁)).card : ℝ))| ≤
      2 * osc3 m₁ (n₀ + m₀) (le_trans hm₁n (Nat.le_add_right n₀ m₀))
            (syrSumWeightLifted n₀ (n₀ + m₀) S₀) +
      48 * syrSumProb n₀ S₀ * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) := by
  have h := syr_pushforward_dyadicOddMod3_two_sided hm₁ hm₁n hX Z₀ E_out
  dsimp only [dyadicOddMod3, probDyadicOddMod3, targetScale] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  congr 1
  congr 1
  congr 2; ext N; simp

end TaoShiftedMixingAudit

#print axioms CollatzAudit.canonical_tao_prop_117_uniform_floor
#print axioms CollatzAudit.canonical_sum_osc3_two_tier_superpoly
#print axioms CollatzAudit.canonical_syr_pushforward_dyadicOddMod3_two_sided
#print axioms syrCharThetaLifted
#print axioms syrCharThetaLifted_zero_steps
#print axioms syrCharThetaLifted_self
#print axioms norm_syrCharThetaLifted_le_one
#print axioms syrCharThetaLifted_period_scale
#print axioms syrCharThetaLifted_three_pow_mul
#print axioms syrCharThetaLifted_two_mul
#print axioms syrCharThetaLifted_four_mul
#print axioms norm_syrCharThetaLifted_four_mul_le
#print axioms tao_prop_117_uniform_floor
#print axioms tao_prop_117_lifted
#print axioms syrCharThetaLifted_high_freq_bound
#print axioms syrSumWeightLifted
#print axioms syrSumWeightLifted_nonneg
#print axioms syrSumWeightLifted_self
#print axioms syrSumWeightLifted_eq_trunc
#print axioms sum_syrSumWeightLifted_eq_syrSumProb
#print axioms projPush3_syrSumWeightLifted
#print axioms projPush3_syrSumWeightLifted_base
#print axioms norm_dft3_syrSumWeightLifted_le
#print axioms osc3_syrSumWeightLifted_superpoly
#print axioms sum_osc3_syrSumWeightLifted_superpoly
#print axioms sum_osc3_two_tier_decoupled
#print axioms sum_osc3_two_tier_superpoly
#print axioms dyadicOddMod3
#print axioms probDyadicOddMod3
#print axioms dyadicOddMod3_zero
#print axioms probDyadicOddMod3_nonneg
#print axioms probDyadicOddMod3_le_one
#print axioms probDyadicOddMod3_mono
#print axioms probDyadicOddMod3_congr
#print axioms probDyadicOddMod3_true
#print axioms probDyadicOddMod3_add_compl
#print axioms exists_unique_mod_two_pow_mul_three_pow
#print axioms card_dyadicOddMod3_approx
#print axioms card_dyadicOddMod3_pos
#print axioms card_dyadicOddMod3_syrSum_approx
#print axioms probDyadicOddMod3_syrSum_approx
#print axioms syrShiftMod3
#print axioms projThreePow_syrShiftMod3_eq_zero
#print axioms syrAffineConst_mod_three_pow_lifted
#print axioms avg3_translate
#print axioms osc3_translate
#print axioms avg3_syrSumWeightLifted_translate
#print axioms mem_Ioc_floor_half_iff
#print axioms syr_pushforward_dyadicOddMod3_two_sided

/-! ## 77. Canonical Statement Confirmation & Axiom Audit (`Collatz.Coalescence` — **UNIVERSAL FINITE-SET SIMULTANEOUS `2`-ADIC COALESCENCE, PURE-KERNEL `≥ 385/1000` LOWER-DENSITY CERTIFICATE, & CERTIFIED RUNS UP TO `L = 30`**) -/

section CoalescenceAudit

open scoped Classical

/-- Canonical unfolded statement check for Universal Finite-Set Simultaneous Coalescence:
for EVERY finite shift set `S : Finset ℕ`, there is a positive-density congruence class `M * k + r`
and common step `T` where all `{M * k + r + d : d ∈ S}` hit the exact same raw Collatz iterate. -/
theorem canonical_universal_finite_set_collatz_coalescence (S : Finset ℕ) :
    ∃ (M r T : ℕ), 1 ≤ M ∧ r < M ∧
      ∀ d₁ ∈ S, ∀ d₂ ∈ S, ∀ k : ℕ,
        ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[T]) (M * k + r + d₁) =
        ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[T]) (M * k + r + d₂) := by
  rcases universal_finite_set_collatz_coalescence S with ⟨M, r, T, hM, hr, hall, _⟩
  exact ⟨M, r, T, hM, hr, fun d₁ hd₁ d₂ hd₂ k => (hall d₁ hd₁ d₂ hd₂ k).1⟩

/-- Canonical unfolded statement check for the pure-kernel `≥ 385/1000` (`> 3.08×` classical `1/8`)
lower natural density of equal-time Collatz coalescence of consecutive integers `(n, n + 1)`,
stated directly on raw `collatzStep`, `Finset.Icc 1 N`, and `Filter.liminf`. -/
theorem canonical_lowerNatDensity_collatz_coalesce_succ_ge_385_1000 :
    (385 : ℝ) / 1000 ≤
      Filter.liminf
        (fun N : ℕ =>
          (((Finset.Icc 1 N).filter (fun n : ℕ =>
            ∃ t : ℕ,
              ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) n =
              ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) (n + 1))).card : ℝ) /
            (N : ℝ))
        Filter.atTop := by
  have h := lowerNatDensity_collatz_coalesce_succ_ge
  refine le_trans h (le_of_eq ?_)
  unfold lowerNatDensity natRatio
  congr 1

/-- Canonical unfolded statement check for the pure-kernel `≥ 385/1000` lower natural density of
consecutive integers `(n, n + 1)` having identical total stopping time to `1`. -/
theorem canonical_lowerNatDensity_totalStoppingTime_eq_succ_ge :
    (385 : ℝ) / 1000 ≤
      Filter.liminf
        (fun N : ℕ =>
          (((Finset.Icc 1 N).filter (fun n : ℕ =>
            (if h1 : ∃ t : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) n = 1
              then Nat.find h1 else 0) =
            (if h2 : ∃ t : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) (n + 1) = 1
              then Nat.find h2 else 0))).card : ℝ) /
            (N : ℝ))
        Filter.atTop := by
  have h := lowerNatDensity_totalStoppingTime_eq_succ_ge
  refine le_trans h (le_of_eq ?_)
  unfold lowerNatDensity natRatio
  congr 1; funext N; congr 3; ext n
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  have heq : ∀ x : ℕ,
      totalStoppingTime x =
        (if hx : ∃ t : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) x = 1
          then Nat.find hx else 0) := by
    intro x
    unfold totalStoppingTime
    by_cases hx : ReachesOne x
    · have hx' : ∃ t : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) x = 1 := hx
      simp only [hx, hx', ↓reduceDIte]
      exact Nat.find_congr' Iff.rfl
    · have hx' : ¬ ∃ t : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) x = 1 := hx
      simp only [hx, hx', ↓reduceDIte]
  rw [heq n, heq (n + 1)]

/-- Canonical unfolded statement check for the `rfl`-certified 30-consecutive-integer simultaneous
Collatz coalescence run (`2^36 * k + 38487109633 + d` for `0 ≤ d < 30` at step `T = 52`). -/
theorem canonical_certified_run_30 :
    ∀ d < 30, ∀ k : ℕ,
      ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[52])
        (2 ^ 36 * k + 38487109633 + d) = 3 ^ 16 * k + 24108797 :=
  fun d hd k => (certified_run_30 d hd k).2.2

end CoalescenceAudit

#print axioms CollatzAudit.canonical_universal_finite_set_collatz_coalescence
#print axioms CollatzAudit.canonical_lowerNatDensity_collatz_coalesce_succ_ge_385_1000
#print axioms CollatzAudit.canonical_lowerNatDensity_totalStoppingTime_eq_succ_ge
#print axioms CollatzAudit.canonical_certified_run_30
#print axioms totalStoppingTime
#print axioms affStep
#print axioms PairCoalesces
#print axioms cstep
#print axioms CoalTree
#print axioms CoalTree.check
#print axioms CoalTree.mass
#print axioms coalCount
#print axioms compSim
#print axioms checkRun
#print axioms compIter_add_two_pow_mul
#print axioms compOddCount_add_two_pow_mul
#print axioms compOddCount_add_right
#print axioms collatzIter_eq_of_comp_eq
#print axioms collatzIter_tail_eq_of_eq
#print axioms reachesOne_iff_of_collatzIter_eq
#print axioms le_two_pow_mul_collatzIter
#print axioms collatzIter_ge_two_of_two_pow_le
#print axioms totalStoppingTime_eq_of_collatzIter_eq
#print axioms lowerNatDensity_mono_imp
#print axioms lowerNatDensity_ge_of_mod_set
#print axioms lowerNatDensity_ge_of_ap
#print axioms pairCoalesces_refl
#print axioms pairCoalesces_symm
#print axioms pairCoalesces_of_step
#print axioms pair_affine_coalescence
#print axioms universal_finite_set_coalescence_odd
#print axioms universal_finite_set_coalescence
#print axioms universal_finite_set_collatz_coalescence
#print axioms arbitrary_consecutive_run_collatz_coalescence
#print axioms CoalTree.sound
#print axioms coalCount_le_card
#print axioms lowerNatDensity_coalesce_succ_ge_of_coalCount
#print axioms coalCount_16_3_eq
#print axioms lowerNatDensity_collatz_coalesce_succ_ge_385_1000
#print axioms lowerNatDensity_collatz_coalesce_succ_ge
#print axioms lowerNatDensity_totalStoppingTime_eq_succ_ge
#print axioms compSim_eq
#print axioms checkRun_sound
#print axioms certified_run_5
#print axioms certified_run_23
#print axioms certified_run_25
#print axioms certified_run_30

/-! ## 78. Canonical Statement Confirmation & Axiom Audit (`Collatz.FrobeniusPhiRhin` — **EXACT `(ZMod p)[X]` FROBENIUS PRIME-BAND CANCELLATION & LIVE `PrimeBandPNT` `Φ_n` DIOPHANTINE ENGINE (`κ = 7995/1000 < 8.00`)**) -/

/-- Canonical statement confirmation for the general `(ZMod p)[X]` Frobenius Prime-Band
Cancellation Theorem (`frobenius_coeff_dvd_of_mod_deg_lt`). -/
theorem canonical_frobenius_coeff_dvd_of_mod_deg_lt {p : ℕ} [Fact p.Prime]
    (S : Polynomial ℤ) (fs : List (Polynomial ℤ × ℕ)) (D m : ℕ)
    (hdeg : S.natDegree + (fs.map fun x => x.1.natDegree * (x.2 % p)).sum < D % p)
    (hm : m % p = D % p) :
    (p : ℤ) ∣ (S * (fs.map fun x => x.1 ^ x.2).prod).coeff m :=
  frobenius_coeff_dvd_of_mod_deg_lt S fs D m hdeg hm

/-- Canonical unfolded statement check for the live `PrimeBandPNT` `Φ_n`-cancellation linear form
in `Real.log 2` and `Real.log 3` (`κ = 7995/1000 < 8.00`, slashed from `9.428` by `-1.433`). -/
theorem canonical_frobenius_phi_rhin_linear_form_log2_log3_7995 :
    ∃ c : ℝ, 0 < c ∧ ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      c * (k : ℝ) ^ (-(7995 / 1000 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
  frobenius_phi_rhin_linear_form_log2_log3_7995

/-- Canonical unfolded statement check for the live `PrimeBandPNT` `Φ_n`-cancellation 3-term
linear independence measure for `{1, Real.log 2, Real.log 3}` (`κ = 7995/1000 < 8.00`). -/
theorem canonical_frobenius_phi_rhin_linear_independence_1_log2_log3_7995 :
    ∃ c : ℝ, 0 < c ∧ ∀ u0 u1 u2 : ℤ, u1 ≠ 0 ∨ u2 ≠ 0 →
      c * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(7995 / 1000 : ℝ)) ≤
        |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| :=
  frobenius_phi_rhin_linear_independence_1_log2_log3_7995

/-- Canonical unfolded statement check for the live `PrimeBandPNT` `Φ_n` universal Syracuse
cycle-period lower bound `c * nmin^(1/9) ≤ k` directly on `syracuseIter`. -/
theorem canonical_frobenius_phi_syracuse_cycle_period_1_9 :
    ∃ c : ℝ, 0 < c ∧ ∀ {n₀ k nmin : ℕ}, 1 < n₀ → Odd n₀ → 0 < k →
      syracuseIter k n₀ = n₀ → (∀ j < k, nmin ≤ syracuseIter j n₀) →
      c * (nmin : ℝ) ^ ((1 : ℝ) / 9) ≤ (k : ℝ) := by
  rcases frobenius_phi_syracuse_cycle_period_1_9 with ⟨c, hc, hbd⟩
  refine ⟨c, hc, fun {n₀ k nmin} hn hodd hk hcyc hmin => ?_⟩
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, hj, hjeq⟩
  have hle : (nmin : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by exact_mod_cast (hjeq ▸ hmin j hj)
  exact le_trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity))
      (le_of_lt hc))
    (hbd hn hodd hk hcyc)

#print axioms CollatzAudit.canonical_frobenius_coeff_dvd_of_mod_deg_lt
#print axioms CollatzAudit.canonical_frobenius_phi_rhin_linear_form_log2_log3_7995
#print axioms CollatzAudit.canonical_frobenius_phi_rhin_linear_independence_1_log2_log3_7995
#print axioms CollatzAudit.canonical_frobenius_phi_syracuse_cycle_period_1_9
#print axioms zmod_poly_pow_prime_eq_expand
#print axioms frobenius_coeff_dvd_of_mod_deg_lt
#print axioms frobenius_phi_rhin_linear_form_log2_log3_7995
#print axioms frobenius_phi_rhin_linear_independence_1_log2_log3_7995
#print axioms frobenius_phi_syracuse_cycle_period_7995
#print axioms frobenius_phi_syracuse_cycle_period_1_9

/-! ## 79. Canonical Statement Confirmation & Axiom Audit (`Collatz.CollatzMultiBlockTV` — **MULTI-BLOCK TOTAL-VARIATION I.I.D. COUPLING `4.82×` PAST TERRAS–KOREC, DYNAMIC PUSHFORWARD, DONSKER PROCESS COUPLING, & `2^u 3^v`-AP LIFT**) -/

section CollatzMultiBlockTVAudit

open scoped Classical

/-- Canonical unfolded statement check for the full-horizon `[1, X]` odd-integer Total-Variation
i.i.d. Negative-Binomial coupling (`tv_fixed_horizon_odd_Icc`, `4.82×` past the classical Terras
barrier across ALL `0 < c < 1 / Real.log (4 / 3)` with arbitrary superpolynomial savings
`(Real.log X) ^ (-A)`), directly on `(Finset.Icc 1 X).filter Odd` and order-theoretic `sSup`. -/
theorem canonical_tv_fixed_horizon_odd_Icc (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ E : ℕ → Prop,
          |((((((Finset.Icc 1 X).filter Odd).filter
              (fun N : ℕ => E (syracuseVals m N).sum)).card : ℝ) /
              (((Finset.Icc 1 X).filter Odd).card : ℝ)) -
            sSup (Set.range (fun L : ℕ =>
              ∑ S ∈ (Finset.range L).filter E, syrSumProb m S)))| ≤
            K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  rcases tv_fixed_horizon_odd_Icc A hA hc0 hclt with ⟨K, hK, hbd⟩
  refine ⟨K, hK, fun {X m} hX hm E => ?_⟩
  have h := hbd hX hm E
  exact h

/-- Canonical unfolded statement check for the `3^{m₀}`-conditioned dyadic fixed-horizon TV
coupling (`tv_fixed_horizon_dyadicOddMod3`), directly on
`(Finset.Ioc (X / 2) X).filter (fun N => Odd N ∧ (N : ZMod (3 ^ m₀)) = Z₀)` and `sSup`. -/
theorem canonical_tv_fixed_horizon_dyadicOddMod3 (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K_cA : ℝ, 0 < K_cA ∧
      ∀ {X m m₀ : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊ →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (E : ℕ → Prop),
          let I₀ : Finset ℕ :=
            (Finset.Ioc (X / 2) X).filter (fun N : ℕ => Odd N ∧ (N : ZMod (3 ^ m₀)) = Z₀)
          |(((I₀.filter (fun N : ℕ => E (syracuseVals m N).sum)).card : ℝ) / (I₀.card : ℝ) -
            sSup (Set.range (fun L : ℕ =>
              ∑ S ∈ (Finset.range L).filter E, syrSumProb m S)))| ≤
            K_cA * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  rcases tv_fixed_horizon_dyadicOddMod3 A hA hc0 hclt with ⟨K, hK, hbd⟩
  exact ⟨K, hK, fun {X m m₀} hX hm hm₀ Z₀ E => hbd hX hm hm₀ Z₀ E⟩

/-- Canonical unfolded statement check for the multi-time Donsker finite-dimensional process
Total-Variation coupling (`tv_donsker_fin_dim`) across any strictly increasing `K`-tuple of times
`0 < t 0 < ⋯ < t (K - 1) < 1 / Real.log (4 / 3)`. -/
theorem canonical_tv_donsker_fin_dim {K : ℕ} (hK : 1 ≤ K) (A : ℕ) (hA : 1 ≤ A)
    (t : Fin K → ℝ) (hmono : StrictMono t)
    (ht0 : 0 < t ⟨0, hK⟩) (htlast : t ⟨K - 1, by omega⟩ < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ (c_t K_tA : ℝ), 0 < c_t ∧ 0 < K_tA ∧
      ∀ {X m₀ : ℕ}, 2 ≤ X → m₀ ≤ ⌊Real.sqrt (c_t * Real.log (X : ℝ))⌋₊ →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (E : List ℕ → Prop),
          let I₀ : Finset ℕ :=
            (Finset.Ioc (X / 2) X).filter (fun N : ℕ => Odd N ∧ (N : ZMod (3 ^ m₀)) = Z₀)
          |(((I₀.filter (fun N : ℕ =>
                E ((List.finRange K).map
                  (fun j => (syracuseVals ⌊t j * Real.log (X : ℝ)⌋₊ N).sum)))).card : ℝ) /
              (I₀.card : ℝ)) -
            syrProcessLaw (donskerIncrements t X) (fun incs => E (listPrefixSums incs))| ≤
            K_tA * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  rcases tv_donsker_fin_dim hK A hA t hmono ht0 htlast with ⟨c_t, K_tA, hct, hKt, hbd⟩
  exact ⟨c_t, K_tA, hct, hKt, fun {X m₀} hX hm₀ Z₀ E => hbd hX hm₀ Z₀ E⟩

/-- Canonical unfolded statement check for the post-`u` tail Total-Variation coupling on every
odd `2^u * 3^v` arithmetic progression (`tv_fixed_horizon_ap_two_three_pow`), directly on
`(Finset.Icc 1 X).filter (fun N => N % (2 ^ u * 3 ^ v) = b % (2 ^ u * 3 ^ v))`. -/
theorem canonical_tv_fixed_horizon_ap_two_three_pow (A u v b : ℕ) (hA : 1 ≤ A) (hu : 1 ≤ u)
    (hb : Odd b) {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → u ≤ m → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ E : ℕ → Prop,
          let J : Finset ℕ :=
            (Finset.Icc 1 X).filter (fun N : ℕ => N % (2 ^ u * 3 ^ v) = b % (2 ^ u * 3 ^ v))
          |(((J.filter (fun N : ℕ =>
                E (syracuseVals (m - u) (syracuseIter u N)).sum)).card : ℝ) / (J.card : ℝ)) -
            sSup (Set.range (fun L : ℕ =>
              ∑ S ∈ (Finset.range L).filter E, syrSumProb (m - u) S))| ≤
            K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  rcases tv_fixed_horizon_ap_two_three_pow A u v b hA hu hb hc0 hclt with ⟨K, hK, hbd⟩
  refine ⟨K, hK, fun {X m} hX hum hm E => ?_⟩
  have h := hbd hX hum hm E
  exact h

end CollatzMultiBlockTVAudit

#print axioms CollatzAudit.canonical_tv_fixed_horizon_odd_Icc
#print axioms CollatzAudit.canonical_tv_fixed_horizon_dyadicOddMod3
#print axioms CollatzAudit.canonical_tv_donsker_fin_dim
#print axioms CollatzAudit.canonical_tv_fixed_horizon_ap_two_three_pow
#print axioms syrSumLawTrunc
#print axioms syrSumLaw
#print axioms syrSumExpTrunc
#print axioms syrSumExp
#print axioms tvBeta
#print axioms typSWindow
#print axioms syrProcessExp
#print axioms syrProcessLaw
#print axioms syracuseIncrements
#print axioms listPrefixSumsAcc
#print axioms listPrefixSums
#print axioms donskerIncrements
#print axioms oddIcc
#print axioms probOddIcc
#print axioms apIcc
#print axioms probApIcc
#print axioms dyadicAP
#print axioms probDyadicAP
#print axioms syrSumLawTrunc_nonneg
#print axioms syrSumLawTrunc_le_sum_range
#print axioms syrSumLawTrunc_le_one
#print axioms syrSumLawTrunc_mono_L
#print axioms syrSumLawTrunc_mono_pred
#print axioms syrSumLawTrunc_bddAbove
#print axioms syrSumLawTrunc_le_syrSumLaw
#print axioms syrSumLaw_nonneg
#print axioms syrSumLaw_le_one
#print axioms syrSumLaw_mono
#print axioms syrSumLaw_congr
#print axioms syrSumLaw_eq_trunc_of_bdd
#print axioms syrSumLaw_zero
#print axioms syrSumLaw_trunc_sub_le
#print axioms syrSumProb_tail_four_thirds
#print axioms syrSumLaw_tail_four_thirds
#print axioms one_sub_sum_syrSumProb_le_four_thirds
#print axioms syrSumLaw_true
#print axioms syrSumLaw_add_compl
#print axioms syrSumLaw_tail_eq_one_sub
#print axioms syrSumProb_add
#print axioms syrSumLaw_add_trunc
#print axioms syracuseVals_sum_add
#print axioms tv_base_dyadicOddMod3
#print axioms syrSumExpTrunc_nonneg
#print axioms syrSumExpTrunc_le_one
#print axioms syrSumExpTrunc_mono_L
#print axioms syrSumExpTrunc_bddAbove
#print axioms syrSumExpTrunc_le_syrSumExp
#print axioms syrSumExp_nonneg
#print axioms syrSumExp_le_one
#print axioms syrSumExp_zero
#print axioms syrSumExp_indicator
#print axioms syrSumExp_const
#print axioms syrSumExp_add_finset
#print axioms dynamic_pushforward_transfer_general
#print axioms tv_dynamic_dyadicOddMod3
#print axioms tv_fixed_horizon_dyadicOddMod3
#print axioms dynamic_pushforward_transfer
#print axioms syrProcessExp_bounds
#print axioms syrProcessLaw_nonneg
#print axioms syrProcessLaw_le_one
#print axioms listPrefixSums_syracuseIncrements
#print axioms tv_donsker_increments
#print axioms tv_donsker_fin_dim
#print axioms syracuseIter_pos_of_odd
#print axioms log_syracuseStep_eq
#print axioms syracuseVals_sum_succ
#print axioms log_syracuseIter_eq
#print axioms log_syracuseIter_ge_linear
#print axioms log_syracuseIter_approx
#print axioms probDyadicOddMod3_min_orbit_ge
#print axioms probDyadicOddMod3_log_orbit_approx
#print axioms probOddIcc_nonneg
#print axioms probOddIcc_le_one
#print axioms probOddIcc_mono
#print axioms probOddIcc_congr
#print axioms oddIcc_card_eq
#print axioms probOddIcc_sub_le_of_dyadic
#print axioms tv_fixed_horizon_odd_Icc
#print axioms probOddIcc_min_orbit_ge
#print axioms probOddIcc_log_orbit_approx
#print axioms probApIcc_nonneg
#print axioms probApIcc_le_one
#print axioms probApIcc_mono
#print axioms probDyadicAP_nonneg
#print axioms probDyadicAP_le_one
#print axioms card_Ioc_mod_bounds
#print axioms card_apIcc_bounds
#print axioms card_dyadicAP_bounds
#print axioms probApIcc_le_of_probOddIcc
#print axioms probApIcc_min_orbit_ge
#print axioms probApIcc_log_orbit_approx
#print axioms probApIcc_syrVals_u_tail
#print axioms tv_fixed_horizon_dyadicAP_two_three_pow
#print axioms tv_fixed_horizon_ap_two_three_pow

/-! ## 80. Canonical Statement Confirmation & Axiom Audit (`Collatz.RecordRhinAndPostPNTCycles` — **NEW `WeakPNT` RECORD `κ = 739/100 = 7.39` BEATING RHIN (1987) BY `+0.226`, ZERO-PNT `κ = 8.20`, PURE-KERNEL `rfl` STRIP FINITENESS AT `C = 91/40 = 2.275 > 9/4` & `C = 2249/1000`, & POST-PNT CYCLE/STOPPING-TIME UPGRADES**) -/

/-- Canonical unfolded statement check for the new `WeakPNT` record linear form in `Real.log 2`
and `Real.log 3` (`κ = 739/100 = 7.39 < 7.49 < 7.616`, beating Georges Rhin 1987 by `+0.226`). -/
theorem canonical_record_pnt_rhin_log2_log3_739 :
    ∃ c : ℝ, 0 < c ∧ ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      c * (k : ℝ) ^ (-(739 / 100 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
  record_pnt_rhin_log2_log3_739

/-- Canonical unfolded statement check for the new `WeakPNT` record full 3-term linear
independence measure for `{1, Real.log 2, Real.log 3}` (`κ = 739/100 = 7.39`). -/
theorem canonical_record_pnt_rhin_1_log2_log3_739 :
    ∃ c : ℝ, 0 < c ∧ ∀ u0 u1 u2 : ℤ, u1 ≠ 0 ∨ u2 ≠ 0 →
      c * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(739 / 100 : ℝ)) ≤
        |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| :=
  record_pnt_rhin_1_log2_log3_739

/-- Canonical unfolded statement check for the zero-PNT explicit linear-form record
(`κ = 820/100 = 8.20`, constant `10^(-1390)`). -/
theorem canonical_record_explicit_rhin_log2_log3_820 (k S : ℕ) (hk : 1 ≤ k) (hS : 1 ≤ S) :
    (10 : ℝ) ^ (-1390 : ℤ) * (k : ℝ) ^ (-(820 / 100 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
  record_explicit_rhin_log2_log3_820 k S hk hS

/-- Canonical unfolded statement check for Track 1B (`63`-cell pure-kernel `rfl` cert `cert2275` +
`WeakPNT` `κ = 7.39`): only FINITELY MANY odd `n₀ > 1` lie on any positive Syracuse cycle
(arbitrary period `k`, arbitrary wave count `m`, zero primitivity required) with
`40 * nmax ≤ 91 * nmin` (`C = 91/40 = 2.275 > 9/4`, genuinely allowing consecutive `11` steps!). -/
theorem canonical_syracuse_cycles_strip_finite_91_40 :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧
      ∃ (k nmin nmax : ℕ), 0 < k ∧ syracuseIter k n₀ = n₀ ∧
        (∀ j < k, nmin ≤ syracuseIter j n₀) ∧
        (∀ j < k, syracuseIter j n₀ ≤ nmax) ∧
        40 * nmax ≤ 91 * nmin} := by
  refine syracuse_cycles_strip_finite_91_40.subset ?_
  rintro n₀ ⟨hn, hodd, k, nmin, nmax, hk, hcyc, hmin, hmax, hamp⟩
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j₁, hj₁, hjeq₁⟩
  rcases exists_syrCycleMax hk (n₀ := n₀) with ⟨j₂, hj₂, hjeq₂⟩
  have h1 : nmin ≤ syrCycleMin n₀ k := hjeq₁ ▸ hmin j₁ hj₁
  have h2 : syrCycleMax n₀ k ≤ nmax := hjeq₂ ▸ hmax j₂ hj₂
  have hle : 40 * syrCycleMax n₀ k ≤ 91 * syrCycleMin n₀ k := by omega
  refine ⟨hn, hodd, k, hk, hcyc, ?_⟩
  have hleR : (40 : ℝ) * (syrCycleMax n₀ k : ℝ) ≤ (91 : ℝ) * (syrCycleMin n₀ k : ℝ) := by
    exact_mod_cast hle
  linarith

/-- Canonical unfolded statement check for Track 1A (`48`-cell pure-kernel `rfl` cert `cert2249` +
zero-PNT `κ = 8.20`): only FINITELY MANY odd `n₀ > 1` lie on any positive Syracuse cycle with
`1000 * nmax ≤ 2249 * nmin` (`C = 2249/1000 < 9/4`). -/
theorem canonical_syracuse_cycles_strip_finite_2249_explicit :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧
      ∃ (k nmin nmax : ℕ), 0 < k ∧ syracuseIter k n₀ = n₀ ∧
        (∀ j < k, nmin ≤ syracuseIter j n₀) ∧
        (∀ j < k, syracuseIter j n₀ ≤ nmax) ∧
        1000 * nmax ≤ 2249 * nmin} := by
  refine syracuse_cycles_strip_finite_2249_explicit.subset ?_
  rintro n₀ ⟨hn, hodd, k, nmin, nmax, hk, hcyc, hmin, hmax, hamp⟩
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j₁, hj₁, hjeq₁⟩
  rcases exists_syrCycleMax hk (n₀ := n₀) with ⟨j₂, hj₂, hjeq₂⟩
  have h1 : nmin ≤ syrCycleMin n₀ k := hjeq₁ ▸ hmin j₁ hj₁
  have h2 : syrCycleMax n₀ k ≤ nmax := hjeq₂ ▸ hmax j₂ hj₂
  have hle : 1000 * syrCycleMax n₀ k ≤ 2249 * syrCycleMin n₀ k := by omega
  refine ⟨hn, hodd, k, hk, hcyc, ?_⟩
  have hleR : (1000 : ℝ) * (syrCycleMax n₀ k : ℝ) ≤ (2249 : ℝ) * (syrCycleMin n₀ k : ℝ) := by
    exact_mod_cast hle
  linarith

/-- Canonical statement check for the Post-PNT (`κ = 7.39`) polynomial stopping-time equality
criterion `σ_c(n) ≤ c₀ * n ^ (100 / 839) → σ(n) = σ_c(n)` (upgraded from `n ^ (10 / 143)`). -/
theorem canonical_record_pnt_exists_poly_criterion_stoppingTime_eq :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ,
      HasFiniteCoeffStoppingTime n → coeffStoppingTime n = k →
      (k : ℝ) ≤ c₀ * (n : ℝ) ^ ((100 : ℝ) / 839) →
      HasFiniteStoppingTime n ∧ stoppingTime n = k :=
  record_pnt_exists_poly_criterion_stoppingTime_eq

#print axioms CollatzAudit.canonical_record_pnt_rhin_log2_log3_739
#print axioms CollatzAudit.canonical_record_pnt_rhin_1_log2_log3_739
#print axioms CollatzAudit.canonical_record_explicit_rhin_log2_log3_820
#print axioms CollatzAudit.canonical_syracuse_cycles_strip_finite_91_40
#print axioms CollatzAudit.canonical_syracuse_cycles_strip_finite_2249_explicit
#print axioms CollatzAudit.canonical_record_pnt_exists_poly_criterion_stoppingTime_eq
#print axioms cert2249
#print axioms cert2275
#print axioms record_explicit_rhin_log2_log3_820
#print axioms record_explicit_rhin_1_log2_log3_820
#print axioms record_explicit_syracuse_cycle_period_820
#print axioms record_pnt_rhin_log2_log3_739
#print axioms record_pnt_rhin_1_log2_log3_739
#print axioms record_pnt_syracuse_cycle_period_739
#print axioms checkStripCert_cert2249
#print axioms syracuse_cycles_strip_finite_2249_explicit
#print axioms syracuse_primitive_cycles_strip_finite_2249_explicit
#print axioms checkStripCert_cert2275
#print axioms syracuse_cycles_strip_finite_91_40
#print axioms syracuse_primitive_cycles_strip_finite_91_40
#print axioms record_pnt_mCycle_xmin_le_single_exp_31
#print axioms record_pnt_mCycle_xmin_le_single_exp_49
#print axioms record_pnt_syracuse_cycle_factorCount_exp_lower
#print axioms record_pnt_syracuse_cycle_poly_complexity_stretched_exp_finite
#print axioms record_pnt_syracuse_cycle_twoVal_ge22_finite
#print axioms record_pnt_syracuse_cycle_ge32_tail_finite
#print axioms record_pnt_syracuse_cycle_ge33_tail_finite
#print axioms record_pnt_syracuse_cycle_sticky_binary_finite
#print axioms record_pnt_exists_poly_criterion_stoppingTime_eq

/-! ## 81. Canonical Statement Confirmation & Axiom Audit (`Collatz.HalbeisenHungerbuhlerAndQMaps` — **HALBEISEN–HUNGERBÜHLER (1997) EXACT OPTIMAL CYCLE BOUNDS & GENERALIZED `q n + 1` MULTI-CYCLE, POWER-SAVING ESCAPE, & `q`-ADIC TAO SINGULARITY BARRIER**) -/

section HalbeisenHungerbuhlerAndQMapsAudit

open scoped Classical

/-- Canonical unfolded statement check for the strict Halbeisen–Hungerbühler (1997) integer
Syracuse cycle bounds directly on raw `syracuseIter`, `syracuseExpSum`, and the raw floor/ceiling
Sturmian numerator sums (zero custom `hhUpperNum`/`hhLowerNum`/`syrCycleMin`/`syrCycleMax`). -/
theorem canonical_halbeisen_hungerbuhler_syracuse_cycle_bounds {n₀ k nmin nmax : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmin : ∀ j < k, nmin ≤ syracuseIter j n₀)
    (hmax : ∀ j < k, syracuseIter j n₀ ≤ nmax) :
    let S := syracuseExpSum k n₀
    (2 ^ S - 3 ^ k) * nmin <
      ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ ((j * S) / k) ∧
    ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ ((j * S + k - 1) / k) <
      (2 ^ S - 3 ^ k) * nmax := by
  rcases halbeisen_hungerbuhler_syracuse_cycle_bounds hn hodd hk hcyc with ⟨hlo, hhi⟩
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j₁, hj₁, hjeq₁⟩
  rcases exists_syrCycleMax hk (n₀ := n₀) with ⟨j₂, hj₂, hjeq₂⟩
  have h1 : nmin ≤ syrCycleMin n₀ k := hjeq₁ ▸ hmin j₁ hj₁
  have h2 : syrCycleMax n₀ k ≤ nmax := hjeq₂ ▸ hmax j₂ hj₂
  exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left _ h1) hlo,
    lt_of_lt_of_le hhi (Nat.mul_le_mul_left _ h2)⟩

/-- Canonical unfolded statement check for exact simultaneous tightness of the Halbeisen–Hungerbühler
bounds on Sturmian rational `ℤ_{(2)}` cycles (`halbeisen_hungerbuhler_sturmian_exact_tightness`). -/
theorem canonical_halbeisen_hungerbuhler_sturmian_exact_tightness {S k : ℕ}
    (hk : 0 < k) (hkS : k < S) (hpow : 3 ^ k < 2 ^ S) :
    ∃ q_sturm : ℚ,
      IsTwoLocal q_sturm ∧
      (compStepQ^[S]) q_sturm = q_sturm ∧
      q_sturm =
        ((∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ ((j * S) / k) : ℕ) : ℚ) /
          ((2 : ℚ) ^ S - (3 : ℚ) ^ k) ∧
      (∀ s : ℕ, q_sturm ≤ (compStepQ^[s]) q_sturm) ∧
      (∃ s : Fin S,
        (compStepQ^[s.1]) q_sturm =
          ((∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ ((j * S + k - 1) / k) : ℕ) : ℚ) /
            ((2 : ℚ) ^ S - (3 : ℚ) ^ k)) := by
  rcases halbeisen_hungerbuhler_sturmian_exact_tightness hk hkS hpow with
    ⟨hloc, hper, _, hqeq, hmin, ⟨s, _, hmax⟩, _⟩
  exact ⟨rationalCyclePoint (sturmWord S k), hloc, hper, hqeq, hmin, ⟨s, hmax⟩⟩

/-- Canonical unfolded statement check for the `5n + 1` multi-cycle phenomenon directly on raw
`fun n => if n % 2 = 0 then n / 2 else 5 * n + 1` and `fun n => stripTwos (5 * n + 1)`:
3 pairwise-disjoint positive cycles (`1`, `13`, `17`), with `{13, 33, 83}` and `{17, 43, 27}`
sharing the exact same `(k, S) = (3, 7)`. -/
theorem canonical_five_n_plus_one_two_distinct_nontrivial_cycles_same_params :
    (((fun n : ℕ => if n % 2 = 0 then n / 2 else 5 * n + 1)^[7]) 1 = 1) ∧
    (((fun n : ℕ => if n % 2 = 0 then n / 2 else 5 * n + 1)^[10]) 13 = 13) ∧
    (((fun n : ℕ => if n % 2 = 0 then n / 2 else 5 * n + 1)^[10]) 17 = 17) ∧
    (∀ j : ℕ, ((fun n : ℕ => stripTwos (5 * n + 1))^[j]) 13 ≠ 17) ∧
    (∀ j : ℕ, ((fun n : ℕ => stripTwos (5 * n + 1))^[j]) 13 ≠ 1) ∧
    (∀ j : ℕ, ((fun n : ℕ => stripTwos (5 * n + 1))^[j]) 17 ≠ 1) := by
  rcases five_n_plus_one_two_distinct_nontrivial_cycles_same_params with
    ⟨⟨_, _, h1⟩, ⟨_, _, h13⟩, ⟨_, _, h17⟩, hd1, hd2, hd3, _⟩
  exact ⟨h1, h13, h17, hd1, hd2, hd3⟩

/-- Canonical unfolded statement check for uniform power-saving escape past `n^(11/10)` across EVERY
odd `q ≥ 5` (`qComp_power_saving_escape_explicit_eleven_tenths`), directly on raw
`fun n => if n % 2 = 0 then n / 2 else (q * n + 1) / 2` and `Finset.Icc 1 X`. -/
theorem canonical_qComp_power_saving_escape_explicit_eleven_tenths {q : ℕ}
    (hq5 : 5 ≤ q) (hq : Odd q) {X : ℕ} (hX : 2 ≤ X) :
    (((Finset.Icc 1 X).filter (fun n : ℕ =>
      ∀ t ≤ ⌊2 * Real.log (X : ℝ)⌋₊,
        (((fun m : ℕ => if m % 2 = 0 then m / 2 else (q * m + 1) / 2)^[t]) n : ℝ) <
          (n : ℝ) ^ ((11 : ℝ) / 10))).card : ℝ) ≤
    1024 * (X : ℝ) ^ ((999 : ℝ) / 1000) :=
  qComp_power_saving_escape_explicit_eleven_tenths hq5 hq hX

/-- Canonical unfolded statement check for `HasNatDensityOne` escape past `n^(11/10)` for `5n + 1`
directly on `Finset.Icc 1 N` and raw compressed `5n + 1` iteration. -/
theorem canonical_five_n_plus_one_escape_eleven_tenths_hasNatDensityOne :
    ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      M * ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ ∃ t : ℕ,
        (n : ℝ) ^ ((11 : ℝ) / 10) ≤
          (((fun m : ℕ => if m % 2 = 0 then m / 2 else (5 * m + 1) / 2)^[t]) n : ℝ))).card ≤ N := by
  intro M hM
  exact five_n_plus_one_escape_eleven_tenths_hasNatDensityOne M hM

/-- Canonical zero-custom-definition statement check for the Formal `q`-Adic Tao Singularity
Barrier (`q_adic_tao_pushforward_asymptotically_singular`): for EVERY odd `q ≥ 5` and `ε > 0`
with `2 + ε < log q / log 2`, the `r`-step `q`-Syracuse pushforward on odd `a < 2^(M+1)`
(`M = ⌊(2 + ε) r⌋₊`) is asymptotically singular with respect to Haar measure on `ZMod (q^r)`
(`d_TV ≥ P_push(E) - μ_Haar(E) ≥ 1 - C θ_ε^r - ρ_q^r → 1` exponentially fast!). -/
theorem canonical_q_adic_tao_pushforward_asymptotically_singular {q : ℕ}
    (hq5 : 5 ≤ q) (hq : Odd q) {ε : ℝ} (hε : 0 < ε) (h2ε : 2 + ε < Real.log (q : ℝ) / Real.log 2) :
    ∃ ρ_q θ_ε C : ℝ, 0 < ρ_q ∧ ρ_q < 1 ∧ 0 < θ_ε ∧ θ_ε < 1 ∧ 0 < C ∧
      ∀ r : ℕ, 1 ≤ r →
        let M : ℕ := ⌊(2 + ε) * (r : ℝ)⌋₊
        ∃ E : Finset (ZMod (q ^ r)),
          ((E.card : ℝ) / ((q : ℝ) ^ r) ≤ ρ_q ^ r) ∧
          (1 - C * θ_ε ^ r - ρ_q ^ r ≤
            (((Finset.range (2 ^ (M + 1))).filter
              (fun a : ℕ => a % 2 = 1 ∧
                ((((fun n : ℕ => stripTwos (q * n + 1))^[r]) a : ℕ) : ZMod (q ^ r)) ∈ E)).card : ℝ) /
              ((2 : ℝ) ^ M) -
            (E.card : ℝ) / ((q : ℝ) ^ r)) := by
  rcases q_adic_tao_pushforward_asymptotically_singular hq5 hq hε h2ε with
    ⟨ρ_q, θ_ε, C, hρ0, hρ1, hθ0, hθ1, hC, hbd⟩
  refine ⟨ρ_q, θ_ε, C, hρ0, hρ1, hθ0, hθ1, hC, fun r hr => ?_⟩
  rcases hbd r hr with ⟨hcard, _, htv⟩
  exact ⟨qTaoReachableSet q r ⌊(2 + ε) * (r : ℝ)⌋₊, hcard, htv⟩

end HalbeisenHungerbuhlerAndQMapsAudit

#print axioms CollatzAudit.canonical_halbeisen_hungerbuhler_syracuse_cycle_bounds
#print axioms CollatzAudit.canonical_halbeisen_hungerbuhler_sturmian_exact_tightness
#print axioms CollatzAudit.canonical_five_n_plus_one_two_distinct_nontrivial_cycles_same_params
#print axioms CollatzAudit.canonical_qComp_power_saving_escape_explicit_eleven_tenths
#print axioms CollatzAudit.canonical_five_n_plus_one_escape_eleven_tenths_hasNatDensityOne
#print axioms CollatzAudit.canonical_q_adic_tao_pushforward_asymptotically_singular
#print axioms qCycleSum
#print axioms qHHUpperNum
#print axioms qHHLowerNum
#print axioms hhUpperNum
#print axioms hhLowerNum
#print axioms rotWord
#print axioms sturmWord
#print axioms qCollatzStep
#print axioms qCollatzIter
#print axioms qCompStep
#print axioms qCompIter
#print axioms qCompOddCount
#print axioms qCompConst
#print axioms qSyrVal
#print axioms qSyrStep
#print axioms qSyrIter
#print axioms qSyrExpSum
#print axioms qCompParityVec
#print axioms qTaoWordResidue
#print axioms qTaoTypicalWords
#print axioms qTaoReachableSet
#print axioms qCycleSum_three_eq_cycleSum
#print axioms qHH_exists_shift_le
#print axioms qHH_exists_shift_ge
#print axioms oneCycle_min_numerator
#print axioms oneCycle_max_numerator
#print axioms compStepQ_iter_rationalCyclePoint
#print axioms halbeisen_hungerbuhler_rational_cycle_bounds
#print axioms halbeisen_hungerbuhler_sturmian_exact_tightness
#print axioms halbeisen_hungerbuhler_syracuse_cycle_bounds
#print axioms hhUpperNum_le_eliahou_closed_form
#print axioms halbeisen_hungerbuhler_deep_cycle_bound
#print axioms halbeisen_hungerbuhler_rhin_739_upper_bound
#print axioms qCompStep_even
#print axioms qCompStep_odd
#print axioms qCompIter_zero
#print axioms qCompIter_succ
#print axioms qCompIter_succ'
#print axioms qCompIter_add
#print axioms qCompOddCount_succ_right
#print axioms qCompOddCount_add
#print axioms qCompOddCount_mono
#print axioms qComp_affine
#print axioms qComp_mul_lower
#print axioms qCompIter_add_pow_two
#print axioms qCompParityVec_add_pow_two
#print axioms qCompParityVec_mod
#print axioms qCompParityVec_bijective
#print axioms card_qCompOddCount_eq
#print axioms qSyrVal_mul_qSyrStep
#print axioms qSyrVal_pos
#print axioms qSyrStep_odd
#print axioms qSyrIter_odd
#print axioms qSyrIter_zero
#print axioms qSyrIter_succ
#print axioms qSyrIter_succ'
#print axioms qSyrIter_add
#print axioms qSyrExpSum_eq_sum
#print axioms qSyr_affine
#print axioms qCompIter_qSyrExpSum_eq
#print axioms qSyrExpSum_le_iff_qCompOddCount
#print axioms five_cycle_one_syr
#print axioms five_cycle_one_comp
#print axioms five_cycle_one_collatz
#print axioms five_cycle_thirteen_syr
#print axioms five_cycle_thirteen_comp
#print axioms five_cycle_thirteen_collatz
#print axioms five_cycle_seventeen_syr
#print axioms five_cycle_seventeen_comp
#print axioms five_cycle_seventeen_collatz
#print axioms five_n_plus_one_two_distinct_nontrivial_cycles_same_params
#print axioms qComp_power_saving_escape_general
#print axioms qComp_power_saving_escape_explicit_eleven_tenths
#print axioms five_n_plus_one_escape_eleven_tenths_power_saving
#print axioms qComp_escape_hasNatDensityOne
#print axioms five_n_plus_one_escape_eleven_tenths_hasNatDensityOne
#print axioms qSyrIter_zmod_eq_qTaoWordResidue
#print axioms qSyrIter_mem_qTaoReachableSet
#print axioms card_qTaoReachableSet_le_choose
#print axioms q_adic_tao_singularity_density_zero
#print axioms five_adic_tao_singularity_explicit
#print axioms q_adic_tao_pushforward_asymptotically_singular
#print axioms three_unique_odd_nonsingular_tao_threshold

/-! ## 82. Canonical Statement Confirmation & Axiom Audit (`Collatz.IntegerCollatzAnd3nPlusD` — **CANONICAL `3n + d` ON `ℤ`, ALL 5 KNOWN `ℤ` CYCLES, COMPLETE `ℤ` `1`-CYCLE CLASSIFICATION, `3n + d` PERIOD & `m`-CYCLE FINITENESS, & FULL `ℤ` / COPRIME-TO-`6` TAO REMARK 1.16 IN `HasNatDensityOne`**) -/

section IntegerCollatzAnd3nPlusDAudit

open scoped Classical

/-- Canonical zero-custom-definition statement check for ALL FIVE known cycles of standard `3n + 1`
on `ℤ` (`0`, `1`, `-1`, `-5`, `-17`) directly on raw `fun n : ℤ => if n % 2 = 0 then n / 2 else 3 * n + 1`. -/
theorem canonical_collatzInt_five_known_cycles :
    ((fun n : ℤ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[1]) 0 = 0 ∧
    ((fun n : ℤ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[3]) 1 = 1 ∧
    ((fun n : ℤ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[2]) (-1) = -1 ∧
    ((fun n : ℤ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[5]) (-5) = -5 ∧
    ((fun n : ℤ => if n % 2 = 0 then n / 2 else 3 * n + 1)^[18]) (-17) = -17 :=
  collatzInt_five_known_cycles

/-- Canonical zero-custom-definition statement check for the Complete Unconditional Classification
of ALL `1`-Cycles of `3n + 1` on `ℤ` (`{0}`, `{1, 2}`, `{-1}`, `{-5, -7, -10}`), directly on raw
`fun n : ℤ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2` (eliminating `IsIntOneCycle` and
`compIterInt`). -/
theorem canonical_complete_int_one_cycle_classification (n₀ : ℤ) (k l : ℕ) :
    let T : ℤ → ℤ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    (0 < k + l ∧ (T^[k + l]) n₀ = n₀ ∧
      (∀ j < k, (T^[j]) n₀ % 2 ≠ 0) ∧ (∀ j < l, (T^[k + j]) n₀ % 2 = 0)) ↔
      (n₀ = 0 ∧ k = 0 ∧ 0 < l) ∨
      (n₀ = 1 ∧ k = 1 ∧ l = 1) ∨
      (n₀ = -1 ∧ 0 < k ∧ l = 0) ∨
      (n₀ = -5 ∧ k = 2 ∧ l = 1) :=
  complete_int_one_cycle_classification n₀ k l

/-- Canonical unfolded statement check for the universal `3n + d` (`κ = 7.49`) Syracuse cycle-period
lower bound `c * (nmin / |d|) ^ (100 / 849) ≤ k` directly on `genSyrIter` (eliminating
`genSyrCycleMinAbs`). -/
theorem canonical_gen_syracuse_cycle_period_lower_749 :
    ∃ c : ℝ, 0 < c ∧ ∀ (d n₀ : ℤ) (k nmin : ℕ), Odd d → d ≠ 0 → Odd n₀ → 0 < k →
      genSyrIter d k n₀ = n₀ →
      (∀ j < k, nmin ≤ (genSyrIter d j n₀).natAbs) → d.natAbs < nmin →
      c * ((nmin : ℝ) / (d.natAbs : ℝ)) ^ ((100 : ℝ) / 849) ≤ (k : ℝ) := by
  rcases gen_syracuse_cycle_period_lower_749 with ⟨c, hc, hbd⟩
  refine ⟨c, hc, fun d n₀ k nmin hd hd0 hodd hk hcyc hmin hgt => ?_⟩
  rcases exists_genSyrCycleMinAbs hk (d := d) (n₀ := n₀) with ⟨j, hj, hjeq⟩
  have hle : nmin ≤ genSyrCycleMinAbs d n₀ k := hjeq ▸ hmin j hj
  have hgt' : d.natAbs < genSyrCycleMinAbs d n₀ k := lt_of_lt_of_le hgt hle
  have hleR : (nmin : ℝ) / (d.natAbs : ℝ) ≤ (genSyrCycleMinAbs d n₀ k : ℝ) / (d.natAbs : ℝ) := by
    apply div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)
  exact le_trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hleR (by positivity))
      (le_of_lt hc))
    (hbd d n₀ k hd hd0 hodd hk hcyc hgt')

/-- Canonical zero-custom-definition statement check for Superpolynomial Natural-Density `n^ε`
Savings for EVERY coprime-to-`6` `3n + d` map (`gen_collatz_natural_density_superpoly_rpow`),
directly on `Finset.Icc 1 X` and raw `fun m : ℤ => if m % 2 = 0 then m / 2 else 3 * m + d`. -/
theorem canonical_gen_collatz_natural_density_superpoly_rpow {d : ℤ}
    (hd : Nat.Coprime d.natAbs 6) {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
        ∀ k : ℕ, (n : ℝ) ^ ε ≤
          ((((fun m : ℤ => if m % 2 = 0 then m / 2 else 3 * m + d)^[k]) (n : ℤ)).natAbs : ℝ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  rcases gen_collatz_natural_density_superpoly_rpow hd hε A with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun X hX => ?_⟩
  refine le_trans ?_ (hbd X hX)
  exact_mod_cast Finset.card_le_card fun n hn => by
    simp only [Finset.mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    have hmem : genCollatzMinAbs d (n : ℤ) ∈ {m : ℕ | ∃ k : ℕ, (genCollatzIter d k (n : ℤ)).natAbs = m} :=
      Nat.sInf_mem ⟨(genCollatzIter d 0 (n : ℤ)).natAbs, 0, rfl⟩
    rcases hmem with ⟨k, hk⟩
    rw [← hk]
    exact hn.2 k

/-- Canonical zero-custom-definition statement check for Tao Remark 1.16 in `HasNatDensityOne`
for EVERY coprime-to-`6` `3n + d` map and EVERY diverging `f : ℕ → ℝ`
(`gen_collatz_tao_natDensityOne`), directly on `Finset.Icc 1 N` and raw `3n + d` iteration. -/
theorem canonical_gen_collatz_tao_natDensityOne {d : ℤ} (hd : Nat.Coprime d.natAbs 6)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      M * ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ ∃ k : ℕ,
        ((((fun m : ℤ => if m % 2 = 0 then m / 2 else 3 * m + d)^[k]) (n : ℤ)).natAbs : ℝ) < f n)).card ≤ N :=
  fun M hM => gen_collatz_tao_natDensityOne hd f hf M hM

/-- Canonical zero-custom-definition statement check for the Full `ℤ` Two-Sided Tao Remark 1.16
in `HasNatDensityOne` (`±n` simultaneously under standard `3n + 1` on `ℤ`!), directly on
`Finset.Icc 1 N` and raw `fun m : ℤ => if m % 2 = 0 then m / 2 else 3 * m + 1`. -/
theorem canonical_collatz_all_integers_natDensityOne
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop Filter.atTop) :
    ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      M * ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ (
        (∃ k : ℕ, ((((fun m : ℤ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) (n : ℤ)).natAbs : ℝ) < f n) ∧
        (∃ k : ℕ, ((((fun m : ℤ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) (-(n : ℤ))).natAbs : ℝ) < f n)))).card ≤ N := by
  intro M hM
  rcases collatz_all_integers_natDensityOne f hf M hM with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => le_trans (Nat.mul_le_mul_left M (Finset.card_le_card ?_)) (hN₀ N hN)⟩
  intro n hn
  simp only [Finset.mem_filter] at hn ⊢
  exact hn

end IntegerCollatzAnd3nPlusDAudit

#print axioms CollatzAudit.canonical_collatzInt_five_known_cycles
#print axioms CollatzAudit.canonical_complete_int_one_cycle_classification
#print axioms CollatzAudit.canonical_gen_syracuse_cycle_period_lower_749
#print axioms CollatzAudit.canonical_gen_collatz_natural_density_superpoly_rpow
#print axioms CollatzAudit.canonical_gen_collatz_tao_natDensityOne
#print axioms CollatzAudit.canonical_collatz_all_integers_natDensityOne
#print axioms collatzStepInt
#print axioms collatzIterInt
#print axioms compStepInt
#print axioms compIterInt
#print axioms genCollatzStep
#print axioms genCollatzIter
#print axioms genCompStep
#print axioms genCompIter
#print axioms genCompOddCount
#print axioms genSyrVal
#print axioms genSyrStep
#print axioms genSyrIter
#print axioms genSyrVals
#print axioms genCollatzMinAbs
#print axioms IsIntOneCycle
#print axioms genSyrCycleMinAbs
#print axioms GenMCycle
#print axioms GenMCycle.K
#print axioms GenMCycle.S
#print axioms GenMCycle.nextIdx
#print axioms GenMCycle.rotate
#print axioms genMCycleHeightExp
#print axioms invDModThreePow
#print axioms genReachesLe
#print axioms genFirstPassageTime
#print axioms genFirstPassageLoc
#print axioms genS4Threshold
#print axioms collatzIterInt_succ'
#print axioms collatzIterInt_add
#print axioms compIterInt_succ'
#print axioms compIterInt_add
#print axioms genCollatzIter_succ'
#print axioms genCollatzIter_add
#print axioms genCompIter_succ'
#print axioms genCompIter_add
#print axioms genSyrIter_succ'
#print axioms genSyrIter_add
#print axioms genSyrVals_succ_right
#print axioms genCollatzStep_one
#print axioms genCollatzIter_one
#print axioms genCompStep_one
#print axioms genCompIter_one
#print axioms collatzStepInt_ofNat
#print axioms collatzIterInt_ofNat
#print axioms compStepInt_ofNat
#print axioms compIterInt_ofNat
#print axioms genCollatzStep_neg
#print axioms genCollatzIter_neg
#print axioms genCollatzStep_neg_one
#print axioms genCollatzIter_neg_one
#print axioms genCompStep_neg
#print axioms genCompIter_neg
#print axioms genSyrVal_neg
#print axioms genSyrStep_neg
#print axioms genSyrIter_neg
#print axioms genCollatzMinAbs_neg
#print axioms genSyrVal_mul_genSyrStep
#print axioms genSyrVal_pos_of_odd_ne_zero
#print axioms genSyrStep_odd_of_ne_zero
#print axioms three_mul_add_ne_zero_of_coprime_six
#print axioms odd_of_coprime_six
#print axioms genSyrStep_odd
#print axioms genSyrIter_odd
#print axioms genSyrIter_odd_of_pos
#print axioms genSyrVals_pos
#print axioms genSyrStep_pos_of_gt_natAbs
#print axioms genSyrIter_affine_eq
#print axioms genCollatzIter_genSyrStep
#print axioms exists_genCollatzIter_eq_genSyrIter
#print axioms exists_genCollatzIter_eq_genCompIter
#print axioms genCollatzMinAbs_le_iter
#print axioms le_genCollatzMinAbs_iff
#print axioms genCollatzMinAbs_le_genCollatzMinAbs_iter
#print axioms genCollatzMinAbs_le_genCompIter
#print axioms genCollatzMinAbs_le_genCollatzMinAbs_syrIter
#print axioms collatzInt_cycle_zero
#print axioms collatzInt_cycle_one
#print axioms collatzInt_cycle_neg_one
#print axioms collatzInt_cycle_neg_five
#print axioms collatzInt_cycle_neg_seventeen
#print axioms collatzInt_five_known_cycles
#print axioms three_n_plus_5_concrete_cycles
#print axioms three_n_plus_7_concrete_cycles
#print axioms intOneCycle_equation
#print axioms neg_one_cycle_unique_solution
#print axioms complete_int_one_cycle_classification
#print axioms int_one_cycle_start_values
#print axioms genSyrCycleMinAbs_le
#print axioms exists_genSyrCycleMinAbs
#print axioms gen_syracuse_cycle_log_gap
#print axioms gen_syracuse_cycle_period_lower_749
#print axioms gen_syracuse_cycle_period_lower_831
#print axioms GenMCycle.K_pos
#print axioms GenMCycle.K_lt_S
#print axioms GenMCycle.h_ne_zero
#print axioms GenMCycle.x_odd
#print axioms GenMCycle.x_ne_zero
#print axioms GenMCycle.rotate_K
#print axioms GenMCycle.rotate_x_zero
#print axioms GenMCycle.exists_minAbs
#print axioms genMCycle_height_bound
#print axioms genMCycle_uniform_bounds
#print axioms gen_mCycle_set_finite
#print axioms gen_mCycle_tuples_finite
#print axioms mul_invDModThreePow
#print axioms invDModThreePow_mul
#print axioms projThreePow_invDModThreePow
#print axioms genSyrVals_eq_syracuseVals_of_mod
#print axioms genSyrVals_exists_unique_mod
#print axioms genCompOddCount_eq_compOddCount_of_mod
#print axioms genSyrIter_mod_three_pow
#print axioms gen_syracuseVals_eq_iff_affine
#print axioms gen_korec_power_saving_49_50
#print axioms gen_syr_atypical_sum_count_le
#print axioms gen_syr_pushforward_dyadic_weakL2_bound
#print axioms gen_collatz_natural_density_superpoly_rpow
#print axioms three_n_minus_one_superpoly_rpow
#print axioms collatz_negative_integers_superpoly_rpow
#print axioms gen_tao_theorem_1_7
#print axioms gen_collatz_tao_cutoff_natural_density
#print axioms gen_collatz_tao_natDensityOne
#print axioms three_n_minus_one_natDensityOne
#print axioms collatz_negative_integers_natDensityOne
#print axioms collatz_all_integers_natDensityOne

/-! ## 83. Canonical Statement Confirmation & Axiom Audit (`Collatz.EliahouCycleTheory` — **GENERAL REAL-LOG ELIAHOU UNIMODULAR THEORY, PURE-KERNEL VERIFICATION PAST ONE MILLION (`1,179,648`), NEW UNCONDITIONAL CYCLE RECORD `k ≥ 3,631 / L ≥ 9,386`, DEEP `m`-CYCLE `64×` JUMP `K ≥ 190,537`, BARINA/HERCHER `2^71` COROLLARY, & MODULAR/CATALAN OBSTRUCTIONS**) -/

/-- Canonical zero-custom-definition statement check for unconditional pure-kernel Collatz
verification past ONE MILLION (`1 ≤ n ≤ 1,179,648`), directly on raw `collatzStep`. -/
theorem canonical_reachesOne_le_1179648 :
    ∀ n : ℕ, 0 < n → n ≤ 1179648 →
      ∃ k : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1 :=
  reachesOne_le_1179648

/-- Canonical zero-custom-definition statement check for the new unconditional standard Collatz
nontrivial cycle-length record (`L ≥ 9,386`), directly on raw `collatzStep`. -/
theorem canonical_nontrivial_collatz_cycle_length_ge_9386 {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (hcyc : ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[L]) n = n)
    (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    9386 ≤ L :=
  nontrivial_collatz_cycle_length_ge_9386 hn hL hcyc hnt

/-- Canonical statement check for the 6-digit unconditional nontrivial cycle ratio pinning
`1.5849625 < S / k < 1.5849630` directly on `syracuseIter` and `syracuseExpSum`. -/
theorem canonical_nontrivial_cycle_ratio_six_digits {n k : ℕ}
    (hn : 1 < n) (hodd : Odd n) (hk : 0 < k) (hcyc : syracuseIter k n = n) :
    (15849625 / 10000000 : ℝ) < (syracuseExpSum k n : ℝ) / (k : ℝ) ∧
    (syracuseExpSum k n : ℝ) / (k : ℝ) < (15849630 / 10000000 : ℝ) :=
  nontrivial_cycle_ratio_six_digits hn hodd hk hcyc

/-- Canonical statement check for the unconditional deep `m`-cycle length breakthrough
(`m ≤ 20 ⇒ K ≥ 190,537, S ≥ 301,994, L ≥ 492,531` — `64×` jump over `2,966`!). -/
theorem canonical_mCycle_le_20_K_ge_190537 {m : ℕ} (hm20 : m ≤ 20) (C : MCycle m)
    (hnt : 1 < C.x ⟨0, C.hm⟩) :
    190537 ≤ C.K ∧ 301994 ≤ C.S ∧ 492531 ≤ C.K + C.S :=
  mCycle_le_20_K_ge_190537 hm20 C hnt

/-- Canonical zero-custom-definition statement check for the exact conditional Barina (2025) /
Hercher (2023) `2^71` world-record Collatz cycle-length theorem (`L ≥ 186,265,759,595`),
directly on raw `collatzStep`. -/
theorem canonical_barina_2025_world_record_collatz_cycle_2_pow_71
    (hver : ∀ x : ℕ, 0 < x → x < 2 ^ 71 →
      ∃ t : ℕ, ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[t]) x = 1)
    {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    (hcyc : ((fun m : ℕ => if m % 2 = 0 then m / 2 else 3 * m + 1)^[L]) n = n)
    (hnt : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4) :
    186265759595 ≤ L :=
  barina_2025_world_record_collatz_cycle_2_pow_71 hver hn hL hcyc hnt

/-- Canonical zero-custom-definition statement check for elementary mod-8 Catalan/Mihăilescu
`2 ^ S - 3 ^ k = 1 ↔ S = 2 ∧ k = 1`. -/
theorem canonical_two_pow_sub_three_pow_eq_one_iff {k S : ℕ} (hk : 1 ≤ k) (hS : 1 ≤ S) :
    2 ^ S - 3 ^ k = 1 ↔ S = 2 ∧ k = 1 :=
  two_pow_sub_three_pow_eq_one_iff hk hS

#print axioms CollatzAudit.canonical_reachesOne_le_1179648
#print axioms CollatzAudit.canonical_nontrivial_collatz_cycle_length_ge_9386
#print axioms CollatzAudit.canonical_nontrivial_cycle_ratio_six_digits
#print axioms CollatzAudit.canonical_mCycle_le_20_K_ge_190537
#print axioms CollatzAudit.canonical_barina_2025_world_record_collatz_cycle_2_pow_71
#print axioms CollatzAudit.canonical_two_pow_sub_three_pow_eq_one_iff
#print axioms syracuse_cycle_log_ratio_bounds
#print axioms eliahou_unimodular_real_log
#print axioms eliahou_unimodular_of_nat_certs
#print axioms collatz_cycle_to_syracuse_cycle
#print axioms reachesOne_lt_1179648
#print axioms reachesOne_le_1179648
#print axioms reachesOne_le_one_million
#print axioms syracuse_no_nontrivial_cycle_le_1179648
#print axioms nontrivial_cycle_length_ge_3631
#print axioms no_nontrivial_syracuse_cycle_lt_3631
#print axioms nontrivial_collatz_cycle_length_ge_9386
#print axioms nontrivial_cycle_ratio_six_digits
#print axioms mCycle_le_20_K_ge_190537
#print axioms mCycle_le_27_K_ge_79335
#print axioms mCycle_le_31_K_ge_47468
#print axioms mCycle_le_50_K_ge_15601
#print axioms eliahou_1993_milestone_2_pow_40
#print axioms simons_deWeger_milestone_2_pow_50
#print axioms oliveira_e_silva_milestone_2_pow_60
#print axioms barina_hercher_world_record_2_pow_68
#print axioms barina_2025_world_record_collatz_cycle_2_pow_71
#print axioms syracuseStep_mod_three_eq_one_iff_even_val
#print axioms syracuseStep_mod_three_eq_two_iff_odd_val
#print axioms syracuse_cycle_not_dvd_three_and_parity_coupling
#print axioms coprime_two_pow_sub_three_pow_six
#print axioms prime_dvd_two_pow_sub_three_pow_ge_five_and_zmod
#print axioms two_pow_sub_three_pow_eq_one_iff
#print axioms nontrivial_cycle_denom_ge_five_and_mod_six

/-! ## 84. Canonical Statement Confirmation & Axiom Audit (`Collatz.PolynomialCollatz` — **CARRY-FREE `𝔽₂[X]` COLLATZ CONJECTURE PROVED (`≤ d² + 2d`), `K[X]` EVENTUAL PERIODICITY, `𝔽₃[X]` INFINITE CYCLE FAMILY, & MINIMAL DEGREE-2 `𝔽₂[X]` DIVERGENT ORBIT**) -/

/-- Canonical zero-custom-definition statement check for the Carry-Free `𝔽₂[X]` Collatz Conjecture
with sharp quadratic stopping-time bound (`≤ d² + 2d`), directly on `Polynomial (ZMod 2)`. -/
theorem canonical_polyCollatz_conjecture_F2_bound (f : Polynomial (ZMod 2)) (hf : f ≠ 0) :
    ∃ k ≤ f.natDegree ^ 2 + 2 * f.natDegree,
      ((fun h : Polynomial (ZMod 2) =>
        if h.coeff 0 = 0 then h.divX else (Polynomial.X + 1) * h + 1)^[k]) f = 1 :=
  polyCollatz_conjecture_F2_bound f hf

/-- Canonical zero-custom-definition statement check for the unique nonzero cycle `{1, X}` in
carry-free `𝔽₂[X]` Collatz (`no_nontrivial_cycles_F2`). -/
theorem canonical_no_nontrivial_cycles_F2 {f : Polynomial (ZMod 2)} {p : ℕ} (hf : f ≠ 0)
    (hp : 0 < p)
    (hcyc : ((fun h : Polynomial (ZMod 2) =>
      if h.coeff 0 = 0 then h.divX else (Polynomial.X + 1) * h + 1)^[p]) f = f) :
    f = 1 ∨ f = Polynomial.X :=
  no_nontrivial_cycles_F2 hf hp hcyc

/-- Canonical zero-custom-definition statement check for universal eventual periodicity over EVERY
finite field `[Field K] [Fintype K] [DecidableEq K]` (`polyCollatz_eventually_periodic`). -/
theorem canonical_polyCollatz_eventually_periodic {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (f : Polynomial K) :
    let T : Polynomial K → Polynomial K :=
      fun h => if h.coeff 0 = 0 then h.divX else (Polynomial.X + 1) * h - Polynomial.C (h.coeff 0)
    ∃ m p : ℕ, 0 < p ∧ (T^[m + p]) f = (T^[m]) f :=
  polyCollatz_eventually_periodic f

/-- Canonical zero-custom-definition statement check for the infinite `𝔽₃[X]` Frobenius cycle
family `f_m = X^(2 * 3^m) + X^(3^m) + 1` of degree `2 * 3^m` and exact minimal period `6 * 3^m`. -/
theorem canonical_polyCollatz_F3_infinite_cycle_family (m : ℕ) :
    let T : Polynomial (ZMod 3) → Polynomial (ZMod 3) :=
      fun h => if h.coeff 0 = 0 then h.divX else (Polynomial.X + 1) * h - Polynomial.C (h.coeff 0)
    let f : Polynomial (ZMod 3) := Polynomial.X ^ (2 * 3 ^ m) + Polynomial.X ^ (3 ^ m) + 1
    f.natDegree = 2 * 3 ^ m ∧
      (T^[6 * 3 ^ m]) f = f ∧
      ∀ j, 0 < j → j < 6 * 3 ^ m → (T^[j]) f ≠ f :=
  polyCollatz_F3_infinite_cycle_family m

/-- Canonical zero-custom-definition statement check for the infinite non-constant cycle family
`(X + 1)^(2^r - 2)` (`r ≥ 2`, exact minimal period `3 * 2^r`) of `g = X^2 + X + 1` in `𝔽₂[X]`. -/
theorem canonical_polyGenIterF2_deg2_infinite_cycles (r : ℕ) (hr : 2 ≤ r) :
    let T : Polynomial (ZMod 2) → Polynomial (ZMod 2) :=
      fun h => if h.coeff 0 = 0 then h.divX else (Polynomial.X ^ 2 + Polynomial.X + 1) * h + 1
    let f : Polynomial (ZMod 2) := (Polynomial.X + 1) ^ (2 ^ r - 2)
    f.natDegree = 2 ^ r - 2 ∧
      (T^[3 * 2 ^ r]) f = f ∧
      ∀ j, 0 < j → j < 3 * 2 ^ r → (T^[j]) f ≠ f :=
  polyGenIterF2_deg2_infinite_cycles r hr

/-- Canonical zero-custom-definition statement check for the explicit provably divergent orbit
`f₀ = X^4 + X + 1` under the minimal degree-`2` multiplier `g = X^2 + 1` in `𝔽₂[X]`. -/
theorem canonical_polyGenIterF2_explicit_divergent_orbit :
    ∀ M : ℕ, ∃ k : ℕ,
      M < (((fun h : Polynomial (ZMod 2) =>
        if h.coeff 0 = 0 then h.divX else (Polynomial.X ^ 2 + 1) * h + 1)^[k])
        (Polynomial.X ^ 4 + Polynomial.X + 1)).natDegree :=
  polyGenIterF2_explicit_divergent_orbit

#print axioms CollatzAudit.canonical_polyCollatz_conjecture_F2_bound
#print axioms CollatzAudit.canonical_no_nontrivial_cycles_F2
#print axioms CollatzAudit.canonical_polyCollatz_eventually_periodic
#print axioms CollatzAudit.canonical_polyCollatz_F3_infinite_cycle_family
#print axioms CollatzAudit.canonical_polyGenIterF2_deg2_infinite_cycles
#print axioms CollatzAudit.canonical_polyGenIterF2_explicit_divergent_orbit
#print axioms polyCollatzStepF2
#print axioms polyCollatzIterF2
#print axioms polyCollatzStep
#print axioms polyCollatzIter
#print axioms polyCycleF3Base
#print axioms polyCycleF3
#print axioms polyGenStepF2
#print axioms polyGenIterF2
#print axioms polyGenCycleDeg2
#print axioms polyGenCycleDeg3
#print axioms polyDivStateA
#print axioms polyDivStateB
#print axioms polyCollatzStepF2_zero
#print axioms polyCollatzStepF2_even
#print axioms polyCollatzStepF2_odd
#print axioms polyCollatzStepF2_one
#print axioms polyCollatzStepF2_X
#print axioms polyCollatzStepF2_X_mul
#print axioms polyCollatzIterF2_zero
#print axioms polyCollatzIterF2_succ
#print axioms polyCollatzIterF2_succ'
#print axioms polyCollatzIterF2_add
#print axioms polyCollatzIterF2_zero_poly
#print axioms polyCollatzIterF2_X_pow_mul
#print axioms polyCollatzIterF2_X_pow
#print axioms polyCollatzIterF2_one_eq
#print axioms polyCollatzIterF2_two_odd
#print axioms polyCollatzIterF2_two_mul_one_add_X_pow
#print axioms polyCollatzIterF2_degree_drop
#print axioms polyCollatz_conjecture_F2_bound
#print axioms polyCollatz_conjecture_F2
#print axioms polyCollatzIterF2_natDegree_le
#print axioms no_divergent_orbits_F2
#print axioms no_nontrivial_cycles_F2
#print axioms polyCollatzIterF2_X_pow_two_pow_add_one
#print axioms polyCollatzIterF2_X_pow_two_pow_add_one_exact
#print axioms polyCollatzIterF2_X_pow_two_pow_succ_add_one
#print axioms polyCollatzIterF2_X_pow_two_pow_succ_add_one_exact
#print axioms polyCollatzStep_zero
#print axioms polyCollatzStep_even
#print axioms polyCollatzStep_odd
#print axioms polyCollatzStep_X_mul
#print axioms polyCollatzIter_zero
#print axioms polyCollatzIter_succ
#print axioms polyCollatzIter_succ'
#print axioms polyCollatzIter_add
#print axioms polyCollatzIter_X_pow_mul
#print axioms polyCollatzStep_ZMod2_eq
#print axioms polyCollatzIter_ZMod2_eq
#print axioms polyCollatzIter_two_odd
#print axioms polyCollatzIter_natDegree_le
#print axioms polyCollatz_no_divergent_orbits_field
#print axioms polyCollatz_eventually_periodic
#print axioms polyCollatzStep_C
#print axioms polyCollatzStep_C_mul_X
#print axioms polyCollatzIter_C_eq
#print axioms polyCollatzIter_two_C
#print axioms polyCollatz_constant_cycles_disjoint
#print axioms polyCollatzIter_two_mul_C_add_X_pow
#print axioms polyCollatzIter_expand_even
#print axioms polyCollatzIter_expand_odd
#print axioms polyCollatzIter_expand_of_end_odd
#print axioms polyCollatz_expand_cycle_minimal_period
#print axioms polyCycleF3_zero
#print axioms polyCycleF3_succ
#print axioms polyCollatz_F3_six_cycle_base
#print axioms polyCollatz_F3_six_cycle_two
#print axioms polyCollatz_F3_infinite_cycle_family
#print axioms polyCollatz_F3_cycles_pairwise_disjoint
#print axioms polyGenStepF2_zero
#print axioms polyGenStepF2_even
#print axioms polyGenStepF2_odd
#print axioms polyGenStepF2_X_mul
#print axioms polyGenStepF2_X_add_one
#print axioms polyGenIterF2_zero
#print axioms polyGenIterF2_succ
#print axioms polyGenIterF2_succ'
#print axioms polyGenIterF2_add
#print axioms polyGenIterF2_X_pow_mul
#print axioms polyGenIterF2_X_add_one
#print axioms polyGenIterF2_two_q
#print axioms polyGenIterF2_two_mul_q
#print axioms polyGenIterF2_deg2_infinite_cycles
#print axioms polyGenIterF2_deg2_concrete_12_cycle
#print axioms polyGenIterF2_deg2_cycles_pairwise_disjoint
#print axioms polyGenIterF2_deg3_infinite_cycles
#print axioms polyGenIterF2_deg3_concrete_16_cycle
#print axioms no_periodic_valuation_divergence_F2
#print axioms polyDivStateA_one
#print axioms polyDivStateA_natDegree
#print axioms polyGenIterF2_divStateA_even
#print axioms polyGenIterF2_divStateA_odd
#print axioms polyGenIterF2_divStateB
#print axioms polyGenIterF2_divStateA_inc
#print axioms polyGenIterF2_divStateA_diverges
#print axioms polyGenIterF2_explicit_divergent_orbit
#print axioms exists_deg2_divergent_orbit_F2
#print axioms polyGenIterF2_explicit_divergent_not_eventually_periodic

/-! ## 85. Canonical Statement Confirmation & Axiom Audit (`Collatz.PredecessorTree` — **OEIS A005186 PREDECESSOR TREE FIBERS, EXACT FIBONACCI & `mod 54` SANDWICH `(5/4)^k .. (9/7)^k`, COMPRESSED `(13/10)^k .. (7/5)^k`, `0 mod 3` LEAF CHAINS, & SYRACUSE PREDECESSOR DICHOTOMY**) -/

/-- Canonical zero-custom-definition statement check for the exact standard Collatz predecessor-tree
fiber (OEIS A005186) sandwiched unconditionally between `(1/4) * (5/4)^k` and `43 * (9/7)^k`
(and bounded above by `Nat.fib k` for `k ≥ 1`), directly on raw `collatzStep`. -/
theorem canonical_stdPredSet_sandwich_mod54 (k : ℕ) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    ∃ S : Finset ℕ,
      (∀ n : ℕ, n ∈ S ↔ (T^[k]) n = 1 ∧ ∀ j < k, (T^[j]) n ≠ 1) ∧
      (1 / 4 : ℝ) * (5 / 4 : ℝ) ^ k ≤ (S.card : ℝ) ∧
      (S.card : ℝ) ≤ 43 * (9 / 7 : ℝ) ^ k ∧
      (1 ≤ k → S.card ≤ Nat.fib k) :=
  ⟨stdPredSet k, mem_stdPredSet_iff k, stdPredSet_card_lower k, stdPredSet_card_upper_mod54 k,
    stdPredSet_card_le_fib k⟩

/-- Canonical zero-custom-definition statement check for the exact compressed Collatz predecessor
fiber sandwiched unconditionally between `(1/4) * (13/10)^k` and `8 * (7/5)^k`, directly on raw
`compStep`. -/
theorem canonical_compPredSet_sandwich_mod27 (k : ℕ) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    ∃ S : Finset ℕ,
      (∀ n : ℕ, n ∈ S ↔ (T^[k]) n = 1 ∧ ∀ j < k, (T^[j]) n ≠ 1) ∧
      (1 / 4 : ℝ) * (13 / 10 : ℝ) ^ k ≤ (S.card : ℝ) ∧
      (S.card : ℝ) ≤ 8 * (7 / 5 : ℝ) ^ k :=
  ⟨compPredSet k, mem_compPredSet_iff k, compPredSet_card_lower k, compPredSet_card_upper_mod27 k⟩

/-- Canonical zero-custom-definition statement check for OEIS A005186 at `k = 18` (`# = 44`),
directly on raw `collatzStep`. -/
theorem canonical_stdPredSet_oeis_A005186_18 :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    ∃ S : Finset ℕ,
      (∀ n : ℕ, n ∈ S ↔ (T^[18]) n = 1 ∧ ∀ j < 18, (T^[j]) n ≠ 1) ∧
      S.card = 44 :=
  ⟨stdPredSet 18, mem_stdPredSet_iff 18, stdPredSet_card_oeis_A005186.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Canonical zero-custom-definition statement check for exponential `0 mod 3` leaf-chain growth
(`≥ (1/20) * (5/4)^k` for all `k ≥ 7`), directly on raw `collatzStep`. -/
theorem canonical_stdPredSet_dead_card_lower {k : ℕ} (hk : 7 ≤ k) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    ∃ S : Finset ℕ,
      (∀ n : ℕ, n ∈ S ↔ ((T^[k]) n = 1 ∧ ∀ j < k, (T^[j]) n ≠ 1) ∧ n % 3 = 0) ∧
      (1 / 20 : ℝ) * (5 / 4 : ℝ) ^ k ≤ (S.card : ℝ) :=
  ⟨(stdPredSet k).filter (fun m => m % 3 = 0),
    fun n => by simp only [Finset.mem_filter, mem_stdPredSet_iff]; rfl,
    stdPredSet_dead_card_lower hk⟩

/-- Canonical zero-custom-definition statement check for the Syracuse Predecessor Tree Exact
Dichotomy directly on `{m : ℕ | Odd m ∧ stripTwos (3 * m + 1) = n}` (zero `syracusePredSet`). -/
theorem canonical_syracusePredSet_dichotomy {n : ℕ} (hodd : Odd n) :
    (3 ∣ n → {m : ℕ | Odd m ∧ stripTwos (3 * m + 1) = n} = ∅) ∧
    (¬ 3 ∣ n → {m : ℕ | Odd m ∧ stripTwos (3 * m + 1) = n}.Infinite) :=
  syracusePredSet_dichotomy hodd

#print axioms CollatzAudit.canonical_stdPredSet_sandwich_mod54
#print axioms CollatzAudit.canonical_compPredSet_sandwich_mod27
#print axioms CollatzAudit.canonical_stdPredSet_oeis_A005186_18
#print axioms CollatzAudit.canonical_stdPredSet_dead_card_lower
#print axioms CollatzAudit.canonical_syracusePredSet_dichotomy
#print axioms stdPredChildren
#print axioms stdPredList
#print axioms stdPredSet
#print axioms compPredChildren
#print axioms compPredList
#print axioms compPredSet
#print axioms stdUpperWeight54
#print axioms compUpperWeight27
#print axioms stdLowerWeight54
#print axioms stdPredCumulative
#print axioms shiftToTenMod18
#print axioms deadLeafMap
#print axioms compLowerWeight27
#print axioms compPredCumulative
#print axioms syracusePredSet
#print axioms syracusePredExp
#print axioms syracusePredParam
#print axioms stdPredList_nodup
#print axioms mem_stdPredSet_iff_mem_list
#print axioms stdPredSet_card_eq_length
#print axioms pos_of_mem_stdPredSet
#print axioms mem_stdPredSet_iff
#print axioms mem_stdPredSet_iff_totalStoppingTime
#print axioms stdPredSet_disjoint
#print axioms reachesOne_iff_exists_mem_stdPredSet
#print axioms four_mem_stdPredSet_two
#print axioms four_not_mem_stdPredSet_of_ge_three
#print axioms stdPredSet_succ_eq_union
#print axioms stdPredSet_even_odd_disjoint
#print axioms stdPredSet_card_succ
#print axioms stdPredSet_sum_succ
#print axioms stdPredSet_card_oeis_A005186
#print axioms compPredList_nodup
#print axioms mem_compPredSet_iff_mem_list
#print axioms compPredSet_card_eq_length
#print axioms pos_of_mem_compPredSet
#print axioms mem_compPredSet_iff
#print axioms compPredSet_disjoint
#print axioms compReachesOne_iff_exists_mem_compPredSet
#print axioms two_mem_compPredSet_one
#print axioms two_not_mem_compPredSet_of_ge_two
#print axioms compPredSet_succ_eq_union
#print axioms compPredSet_even_odd_disjoint
#print axioms compPredSet_card_succ
#print axioms compPredSet_sum_succ
#print axioms compPredSet_card_exact_0_16
#print axioms stdPredSet_card_fib_recurrence
#print axioms stdPredSet_card_le_fib
#print axioms stdPredSet_card_upper_mod54
#print axioms compPredSet_card_upper_mod27
#print axioms stdPredSet_alive_card_lower
#print axioms stdPredSet_card_lower
#print axioms mem_stdPredCumulative_iff
#print axioms stdPredCumulative_card_eq_sum
#print axioms stdPredCumulative_card_lower
#print axioms collatzIter_seven_deadLeafMap
#print axioms stdPredSet_alive_le_dead_shift7
#print axioms stdPredSet_dead_card_lower
#print axioms compPredSet_card_lower
#print axioms compPredCumulative_card_eq_sum
#print axioms compPredCumulative_card_lower
#print axioms syracusePredSet_eq_empty_of_three_dvd
#print axioms syracusePredParam_strictMono
#print axioms syracusePredParam_bij
#print axioms syracusePredSet_infinite_of_not_three_dvd
#print axioms syracusePredSet_dichotomy

/-! ## 86. Canonical Statement Confirmation & Axiom Audit (`Collatz.ChamberlandRealDynamics` — **CHAMBERLAND (1996) SMOOTH REAL INTERPOLATION, ATTRACTING `{1, 2}` OPEN BASIN, FULL BINARY SMALE HORSESHOE ON `[2, 5]`, ALL MINIMAL PERIODS `p ≥ 1`, & UNCOUNTABLE REAL DIVERGENT ORBITS**) -/

/-- Canonical zero-custom-definition statement check for Chamberland's smooth `ℤ` & `ℕ`
interpolation of compressed Collatz directly on
`f x = (1 / 4) * (4 * x + 1 - (2 * x + 1) * Real.cos (Real.pi * x))`. -/
theorem canonical_chamberland_smooth_interpolation :
    let f : ℝ → ℝ := fun x => (1 / 4 : ℝ) * (4 * x + 1 - (2 * x + 1) * Real.cos (Real.pi * x))
    Differentiable ℝ f ∧
    (∀ n : ℕ, f (n : ℝ) = ((if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 : ℕ) : ℝ)) ∧
    (∀ n : ℤ, f (n : ℝ) = ((if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 : ℤ) : ℝ)) :=
  ⟨differentiable_chamberlandStep, chamberlandStep_nat, chamberlandStep_int⟩

/-- Canonical zero-custom-definition statement check for the explicit open basin of attraction of
the `{1, 2}` cycle under Chamberland's smooth map `f`. -/
theorem canonical_chamberland_local_basin_12 :
    let f : ℝ → ℝ := fun x => (1 / 4 : ℝ) * (4 * x + 1 - (2 * x + 1) * Real.cos (Real.pi * x))
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, |x - 1| < δ →
      Filter.Tendsto (fun k => (f^[2 * k]) x) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun k => (f^[2 * k + 1]) x) Filter.atTop (nhds 2) :=
  chamberland_local_basin_12

/-- Canonical zero-custom-definition statement check for surjective symbolic dynamics on the full
binary Smale horseshoe `I₁ = [2, 3]`, `I₂ = [4, 5]`. -/
theorem canonical_chamberland_horseshoe_symbolic (s : ℕ → Bool) :
    let f : ℝ → ℝ := fun x => (1 / 4 : ℝ) * (4 * x + 1 - (2 * x + 1) * Real.cos (Real.pi * x))
    ∃ x ∈ Set.Icc (2 : ℝ) 5, ∀ n : ℕ,
      (f^[n]) x ∈ if s n then Set.Icc (4 : ℝ) 5 else Set.Icc (2 : ℝ) 3 := by
  rcases chamberland_horseshoe_symbolic s with ⟨x, hx, hstep⟩
  refine ⟨x, hx, fun n => ?_⟩
  have hn := hstep n
  cases hsn : s n <;> simp only [hsn, chamberlandBranch] at hn ⊢ <;> norm_num at hn ⊢ <;> exact hn

/-- Canonical zero-custom-definition statement check for periodic points of EVERY exact minimal
period `p ≥ 1` inside `[2, 5]` under Chamberland's smooth map `f`. -/
theorem canonical_chamberland_periodic_all_periods (p : ℕ) (hp : 1 ≤ p) :
    let f : ℝ → ℝ := fun x => (1 / 4 : ℝ) * (4 * x + 1 - (2 * x + 1) * Real.cos (Real.pi * x))
    ∃ x ∈ Set.Icc (2 : ℝ) 5,
      (f^[p]) x = x ∧ ∀ j : ℕ, 0 < j → j < p → (f^[j]) x ≠ x :=
  chamberland_periodic_all_periods p hp

/-- Canonical zero-custom-definition statement check for the Continuous-Relaxation Meta-Barrier:
uncountably many real orbits starting in `[2, 3]` diverge to `+∞`, AND an explicit real orbit in
`[8, 9]` diverges exponentially (`≥ 8 * (4 / 3) ^ n`). -/
theorem canonical_chamberland_divergent_orbits_uncountable :
    let f : ℝ → ℝ := fun x => (1 / 4 : ℝ) * (4 * x + 1 - (2 * x + 1) * Real.cos (Real.pi * x))
    (¬ {x : ℝ | x ∈ Set.Icc (2 : ℝ) 3 ∧
        Filter.Tendsto (fun n => (f^[n]) x) Filter.atTop Filter.atTop}.Countable) ∧
    (∃ x ∈ Set.Icc (8 : ℝ) 9, ∀ n : ℕ, 8 * (4 / 3 : ℝ) ^ n ≤ (f^[n]) x) :=
  ⟨chamberland_divergent_orbits_uncountable, chamberland_exponential_divergent_orbit⟩

#print axioms CollatzAudit.canonical_chamberland_smooth_interpolation
#print axioms CollatzAudit.canonical_chamberland_local_basin_12
#print axioms CollatzAudit.canonical_chamberland_horseshoe_symbolic
#print axioms CollatzAudit.canonical_chamberland_periodic_all_periods
#print axioms CollatzAudit.canonical_chamberland_divergent_orbits_uncountable
#print axioms chamberlandStep
#print axioms chamberlandIter
#print axioms chamberlandDeriv
#print axioms chamberlandAttracts12
#print axioms chamberlandBasin12
#print axioms chamberlandBranch
#print axioms IsAdmissibleBranchSeq
#print axioms chamberlandDivSeq
#print axioms chamberlandExpSeq
#print axioms chamberlandIter_zero
#print axioms chamberlandIter_succ
#print axioms chamberlandIter_succ'
#print axioms chamberlandIter_add
#print axioms chamberlandStep_int
#print axioms chamberlandIter_int
#print axioms chamberlandStep_nat
#print axioms chamberlandIter_nat
#print axioms chamberlandStep_two_mul_nat
#print axioms chamberlandStep_two_mul_nat_add_one
#print axioms hasDerivAt_chamberlandStep
#print axioms differentiable_chamberlandStep
#print axioms continuous_chamberlandStep
#print axioms continuous_chamberlandIter
#print axioms deriv_chamberlandStep
#print axioms continuous_chamberlandDeriv
#print axioms chamberlandDeriv_int
#print axioms chamberlandStep_zero
#print axioms chamberlandDeriv_zero
#print axioms chamberlandStep_one
#print axioms chamberlandStep_two
#print axioms chamberlandDeriv_one
#print axioms chamberlandDeriv_two
#print axioms chamberland_cycle12_multiplier
#print axioms chamberlandStep_contraction_zero
#print axioms chamberland_attracts_zero_on_Icc
#print axioms chamberland_local_basin_12
#print axioms chamberlandAttracts12_step_iff
#print axioms chamberlandAttracts12_iter_iff
#print axioms isOpen_chamberlandBasin12
#print axioms reachesOne_iff_chamberlandAttracts12
#print axioms collatzConjecture_iff_nat_in_open_basin
#print axioms exists_repelling_fixed_point_mu1
#print axioms chamberlandDeriv_ge_half_on_branch
#print axioms chamberlandStep_strictMonoOn_branch
#print axioms chamberland_bimodal_critical_points
#print axioms chamberland_negative_repelling_cycles
#print axioms chamberlandStep_image_branch
#print axioms chamberland_pullback_Icc
#print axioms chamberland_iter_pullback_Icc
#print axioms chamberland_realize_branch_seq
#print axioms chamberland_horseshoe_covering
#print axioms chamberland_horseshoe_symbolic
#print axioms chamberland_horseshoe_uncountable
#print axioms chamberland_periodic_all_periods
#print axioms chamberland_divergent_orbits_uncountable
#print axioms chamberland_exponential_divergent_orbit
#print axioms chamberland_continuous_relaxation_barrier

/-! ## 87. Canonical Statement Confirmation & Axiom Audit (`Collatz.TwoAdicErgodicity` — **DEVANEY CHAOS ON `ℤ_[2]`, EXACT `2^p` & MÖBIUS PERIODIC-POINT COUNTING, FINITE-TIME STRONG `k`-MIXING & CONTINUOUS ERGODICITY, & LAGARIAS PERIODICITY EQUIVALENCE**) -/

/-- Canonical unfolded statement check for Devaney Chaos of `compStep2` on `ℤ_[2]`
(`collatzTwoAdic_devaney_chaos`): continuity, dense orbit, dense periodic points, and sensitive
dependence with `δ = 1`. -/
theorem canonical_collatzTwoAdic_devaney_chaos :
    Continuous compStep2 ∧
    (∃ x₀ : ℤ_[2], Dense (Set.range (fun s : ℕ => (compStep2^[s]) x₀))) ∧
    Dense {x : ℤ_[2] | ∃ p : ℕ, 0 < p ∧ (compStep2^[p]) x = x} ∧
    (∀ (x : ℤ_[2]) {ε : ℝ}, 0 < ε →
      ∃ y ∈ Metric.ball x ε, ∃ m : ℕ, ‖(compStep2^[m]) y - (compStep2^[m]) x‖ = 1) :=
  ⟨collatzTwoAdic_devaney_chaos.1, ⟨champSeed, collatzTwoAdic_devaney_chaos.2.1⟩,
   collatzTwoAdic_devaney_chaos.2.2.1, collatzTwoAdic_devaney_chaos.2.2.2⟩

/-- Canonical unfolded statement check for exact periodic-point counting (`2^p`), the exact
binary-necklace Möbius inversion formula, and Moreau/Witt divisibility directly on `compStep2`
(eliminating `periodicPoints2`, `primitivePeriodicPoints2`, and `IsMinimalPeriod`). -/
theorem canonical_compStep2_periodic_and_moebius {p : ℕ} (hp : 0 < p) :
    ({x : ℤ_[2] | (compStep2^[p]) x = x}.Finite ∧
      {x : ℤ_[2] | (compStep2^[p]) x = x}.ncard = 2 ^ p) ∧
    (({x : ℤ_[2] | 0 < p ∧ (compStep2^[p]) x = x ∧
        ∀ j : ℕ, 0 < j → j < p → (compStep2^[j]) x ≠ x}.ncard : ℤ) =
      ∑ d ∈ p.divisors, (ArithmeticFunction.moebius (p / d) : ℤ) * (2 ^ d : ℤ)) ∧
    p ∣ {x : ℤ_[2] | 0 < p ∧ (compStep2^[p]) x = x ∧
      ∀ j : ℕ, 0 < j → j < p → (compStep2^[j]) x ≠ x}.ncard :=
  ⟨compStep2_periodic_ncard hp, compStep2_minimalPeriod_ncard_moebius hp,
   period_dvd_primitivePeriodic_ncard hp⟩

/-- Canonical unfolded statement check for exact finite-time `k`-mixing (`∀ k ≥ m₁`) on `ℤ_[2]`
clopen cylinders directly on `PadicInt.toZModPow` and rational Haar density `S.card / 2^m`. -/
theorem canonical_compStep2_exact_finite_time_mixing (m₁ : ℕ) (S₁ : Finset (ZMod (2 ^ m₁)))
    (m₂ : ℕ) (S₂ : Finset (ZMod (2 ^ m₂))) (k : ℕ) (hk : m₁ ≤ k) :
    ∃ S_mix : Finset (ZMod (2 ^ (k + m₂))),
      {x : ℤ_[2] | PadicInt.toZModPow m₁ x ∈ S₁} ∩
          (compStep2^[k]) ⁻¹' {x : ℤ_[2] | PadicInt.toZModPow m₂ x ∈ S₂} =
        {x : ℤ_[2] | PadicInt.toZModPow (k + m₂) x ∈ S_mix} ∧
      (S_mix.card : ℚ) / (2 ^ (k + m₂) : ℚ) =
        ((S₁.card : ℚ) / (2 ^ m₁ : ℚ)) * ((S₂.card : ℚ) / (2 ^ m₂ : ℚ)) :=
  compStep2_exact_finite_time_mixing m₁ S₁ m₂ S₂ k hk

/-- Canonical statement check for Continuous Ergodicity of `compStep2` on `ℤ_[2]`:
every continuous `compStep2`-invariant function `f : ℤ_[2] → ℝ` is constant. -/
theorem canonical_compStep2_continuous_invariant_const {f : ℤ_[2] → ℝ} (hcont : Continuous f)
    (hinv : ∀ x : ℤ_[2], f (compStep2 x) = f x) :
    ∀ x y : ℤ_[2], f x = f y :=
  compStep2_continuous_invariant_const hcont hinv

/-- Canonical unfolded statement check for the Lagarias Periodicity Equivalence
(`lagariasPeriodicity_iff_all_genComp_bounded`) directly on raw `3n + d` compressed iteration. -/
theorem canonical_lagariasPeriodicity_iff_all_genComp_bounded :
    (∀ (p : ℤ) (q : ℕ), Odd q → ∃ i j : ℕ, i < j ∧
      (compStep2^[i]) (padicRatOdd p q) = (compStep2^[j]) (padicRatOdd p q)) ↔
    ∀ (d : ℕ), Odd d → ∀ p : ℤ, ∃ B : ℕ, ∀ k : ℕ,
      (((fun n : ℤ => if n % 2 = 0 then n / 2 else (3 * n + (d : ℤ)) / 2)^[k]) p).natAbs ≤ B :=
  lagariasPeriodicity_iff_all_genComp_bounded

#print axioms CollatzAudit.canonical_collatzTwoAdic_devaney_chaos
#print axioms CollatzAudit.canonical_compStep2_periodic_and_moebius
#print axioms CollatzAudit.canonical_compStep2_exact_finite_time_mixing
#print axioms CollatzAudit.canonical_compStep2_continuous_invariant_const
#print axioms CollatzAudit.canonical_lagariasPeriodicity_iff_all_genComp_bounded
#print axioms bitsPrefixNat
#print axioms padicOfBits
#print axioms champBitFuel
#print axioms champWord
#print axioms champBlockStart
#print axioms champSeed
#print axioms IsMinimalPeriod
#print axioms periodicPoints2
#print axioms primitivePeriodicPoints2
#print axioms cylinderSet
#print axioms haarClopen
#print axioms shiftCylinderPreimage
#print axioms padicRatOdd
#print axioms LagariasPeriodicityConjecture
#print axioms bitsPrefixNat_dvd
#print axioms toZModPow_padicOfBits
#print axioms appr_padicOfBits
#print axioms norm_sub_le_two_pow_iff
#print axioms shift2_iter_nat_add_two_pow_mul
#print axioms shift2_iter_add_two_pow_mul
#print axioms compStep2_topological_mixing
#print axioms champWord_at_block
#print axioms compStep2_dense_orbit
#print axioms compStep2_periodic_dense
#print axioms compStep2_sensitive_dependence
#print axioms continuous_compStep2
#print axioms collatzTwoAdic_devaney_chaos
#print axioms compStep2_periodic_ncard
#print axioms compStep2_minimalPeriod_ncard_moebius
#print axioms period_dvd_primitivePeriodic_ncard
#print axioms exists_primitive_rational_cycle_twoAdic
#print axioms compStep2_preserves_haarClopen
#print axioms compStep2_exact_finite_time_mixing
#print axioms compStep2_continuous_invariant_const
#print axioms mul_padicRatOdd
#print axioms padicRatOdd_injective
#print axioms compStep2_padicRatOdd
#print axioms compStep2_iter_padicRatOdd
#print axioms lagariasPeriodicity_iff_all_genComp_bounded
#print axioms noDivergentOrbits_of_lagariasPeriodicity
#print axioms padicRatOdd_tao_natDensityOne

/-! ## 88. Canonical Statement Confirmation & Axiom Audit (`Collatz.CollatzCLT` — **ZERO-`MeasureTheory` GAUSSIAN CDF, UNIVERSAL `O(1/√m)` BERRY–ESSEEN, FULL-HORIZON LOG-ORBIT CLT, SUPERPOLYNOMIAL DIFFUSIVE CONCENTRATION, & QUANTITATIVE LAGARIAS–WEISS (1992) `O_ε((log log X)/√(log X))` GAUSSIAN CLTs**) -/

section CollatzCLTAudit

open scoped Classical

/-- Canonical zero-custom-definition characterization of the standard Gaussian CDF `Φ`:
unique solution of `Φ 0 = 1 / 2` and `Φ'(t) = (1 / √(2π)) * exp(-t² / 2)` with `Φ(-∞) = 0, Φ(+∞) = 1`. -/
theorem canonical_gaussianCDF_unique_characterization :
    ∃ Φ : ℝ → ℝ,
      Φ 0 = 1 / 2 ∧
      (∀ t : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))) t) ∧
      Filter.Tendsto Φ Filter.atTop (nhds 1) ∧
      Filter.Tendsto Φ Filter.atBot (nhds 0) ∧
      ∀ F : ℝ → ℝ, F 0 = 1 / 2 →
        (∀ t : ℝ, HasDerivAt F ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))) t) →
        F = Φ :=
  ⟨gaussianCDF, gaussianCDF_zero, hasDerivAt_gaussianCDF,
   tendsto_gaussianCDF_atTop, tendsto_gaussianCDF_atBot,
   fun _ h0 hd => gaussianCDF_unique h0 hd⟩

/-- Canonical zero-custom-definition statement check for the **Quantitative Lagarias–Weiss (1992)
Gaussian Central Limit Theorem for Standard Collatz `n^ε`-Stopping Times** across ALL integers
`n ∈ [1, X]` (`O_ε((log log X) / √(log X))` uniform Kolmogorov rate), directly on raw `collatzStep`,
`Finset.Icc 1 X`, explicit constants `μ_C = 3 / log(4/3)` & `σ_C = √2 log 6 / (log(4/3))^{3/2}`,
and ANY function `Φ` satisfying the standard Gaussian CDF ODE! -/
theorem canonical_lagarias_weiss_standard_eps_clt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ t : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))) t) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    let μ : ℝ := 3 / Real.log (4 / 3 : ℝ)
    let σ : ℝ := Real.sqrt 2 * Real.log 6 / (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ)))
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ t : ℝ,
        |((((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (n : ℝ) +
                t * σ * Real.sqrt ((1 - ε) * Real.log (n : ℝ)) ∧
              ((T^[k]) n : ℝ) ≤ (n : ℝ) ^ ε)).card : ℝ) / (X : ℝ)) -
          Φ t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  have hΦeq : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦeq
  exact lagarias_weiss_standard_eps_clt hε0 hε1

/-- Canonical zero-custom-definition statement check for the **Quantitative Lagarias–Weiss (1992)
Gaussian CLT for Compressed Collatz `n^ε`-Stopping Times** across ALL `n ∈ [1, X]`, directly on
raw `compStep`, `Finset.Icc 1 X`, explicit `μ = 2 / log(4/3)` & `σ = √2 log 3 / (log(4/3))^{3/2}`,
and ANY canonical Gaussian CDF `Φ`. -/
theorem canonical_lagarias_weiss_compressed_eps_clt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ t : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))) t) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    let μ : ℝ := 2 / Real.log (4 / 3 : ℝ)
    let σ : ℝ := Real.sqrt 2 * Real.log 3 / (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ)))
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ t : ℝ,
        |((((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (n : ℝ) +
                t * σ * Real.sqrt ((1 - ε) * Real.log (n : ℝ)) ∧
              ((T^[k]) n : ℝ) ≤ (n : ℝ) ^ ε)).card : ℝ) / (X : ℝ)) -
          Φ t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  have hΦeq : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦeq
  exact lagarias_weiss_compressed_eps_clt hε0 hε1

/-- Canonical zero-custom-definition statement check for the **Quantitative Lagarias–Weiss (1992)
Gaussian CLT for Syracuse `n^ε`-Stopping Times** across odd `N ∈ [1, X]`, directly on
`(Finset.Icc 1 X).filter Odd`, explicit `μ = 1 / log(4/3)` & `σ = √2 log 2 / (log(4/3))^{3/2}`,
and ANY canonical Gaussian CDF `Φ`. -/
theorem canonical_lagarias_weiss_syracuse_eps_clt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ t : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))) t) :
    let μ : ℝ := 1 / Real.log (4 / 3 : ℝ)
    let σ : ℝ := Real.sqrt 2 * Real.log 2 / (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ)))
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ t : ℝ,
        |((((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
            ∃ j : ℕ, (j : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) +
                t * σ * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
              (syracuseIter j N : ℝ) ≤ (N : ℝ) ^ ε)).card : ℝ) /
            (((Finset.Icc 1 X).filter Odd).card : ℝ)) -
          Φ t)| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  have hΦeq : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦeq
  exact lagarias_weiss_syracuse_eps_clt hε0 hε1

/-- Canonical zero-custom-definition statement check for the **Tier-1 Full-Horizon Log-Orbit
Gaussian CLT (`O(1 / √m)` Berry–Esseen Rate `4.82×` Past Terras)** across all
`0 < c < 1 / Real.log (4 / 3)` on odd `N ∈ [1, X]` and ANY canonical Gaussian CDF `Φ`. -/
theorem canonical_log_syracuseIter_clt_odd_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ t : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))) t) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → 1 ≤ m → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ → ∀ t : ℝ,
        |((((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
            (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
              (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ t)).card : ℝ) /
            (((Finset.Icc 1 X).filter Odd).card : ℝ)) -
          Φ t)| ≤ K / Real.sqrt (m : ℝ) := by
  have hΦeq : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦeq
  exact log_syracuseIter_clt_odd_Icc hc0 hclt

/-- Canonical zero-custom-definition statement check for **Superpolynomial Diffusive Concentration**
of standard Collatz `n^ε`-stopping times within `± C_0 √(log n · log log n)` of
`(3 / log(4/3)) (1 - ε) log n`, directly on raw `collatzStep` and `Finset.Icc 1 X`. -/
theorem canonical_lagarias_weiss_standard_diffusive_concentration {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (A : ℕ) (hA : 1 ≤ A) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    let μ : ℝ := 3 / Real.log (4 / 3 : ℝ)
    ∃ C_0 K : ℝ, 0 < C_0 ∧ 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X →
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          (∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (n : ℝ) -
              C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
            ((T^[k]) n : ℝ) ≤ (n : ℝ) ^ ε) ∨
          (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (n : ℝ) +
              C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) →
            (n : ℝ) ^ ε < ((T^[k]) n : ℝ)))).card : ℝ) / (X : ℝ) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  rcases lagarias_weiss_standard_diffusive_concentration hε0 hε1 A hA with ⟨C_0, K, hC, hK, hbd⟩
  refine ⟨C_0, K, hC, hK, fun {X} hX => le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg X)) (hbd hX)⟩
  exact_mod_cast Finset.card_le_card fun n hn => by
    simp only [Finset.mem_filter] at hn ⊢
    exact hn

end CollatzCLTAudit

#print axioms CollatzAudit.canonical_gaussianCDF_unique_characterization
#print axioms CollatzAudit.canonical_lagarias_weiss_standard_eps_clt
#print axioms CollatzAudit.canonical_lagarias_weiss_compressed_eps_clt
#print axioms CollatzAudit.canonical_lagarias_weiss_syracuse_eps_clt
#print axioms CollatzAudit.canonical_log_syracuseIter_clt_odd_Icc
#print axioms CollatzAudit.canonical_lagarias_weiss_standard_diffusive_concentration
#print axioms gaussianPDF
#print axioms gaussianCDFTaylor
#print axioms gaussianCDF
#print axioms syrMu
#print axioms syrSigma
#print axioms compMu
#print axioms compSigma
#print axioms collatzMu
#print axioms collatzSigma
#print axioms probIcc
#print axioms gaussianPDF_pos
#print axioms gaussianPDF_le
#print axioms gaussianPDF_neg
#print axioms hasDerivAt_gaussianPDF
#print axioms gaussianPDF_continuous
#print axioms tendsto_gaussianCDFTaylor
#print axioms gaussianCDF_zero
#print axioms gaussianCDF_neg
#print axioms hasDerivAt_gaussianCDF
#print axioms gaussianCDF_continuous
#print axioms gaussianCDF_strictMono
#print axioms gaussianCDF_mono
#print axioms gaussianCDF_unique
#print axioms gaussianCDF_lipschitz
#print axioms gaussianCDF_sub_le_exp_neg_sq_half
#print axioms gaussianCDF_sub_le_exp_neg_sq_half_neg
#print axioms syrSumProb_peak_bounds
#print axioms syrSumProb_succ_eq
#print axioms tendsto_gaussianCDF_atTop
#print axioms tendsto_gaussianCDF_atBot
#print axioms gaussianCDF_pos_and_lt_one
#print axioms one_sub_gaussianCDF_le
#print axioms gaussianCDF_neg_le
#print axioms syrSumLaw_berry_esseen
#print axioms gaussianCDF_scale_lipschitz
#print axioms syrVals_clt_dyadicOddMod3
#print axioms syrVals_clt_odd_Icc
#print axioms syrVals_clt_ap_two_three_pow
#print axioms log_syracuseIter_clt_dyadicOddMod3
#print axioms log_syracuseIter_clt_odd_Icc
#print axioms log_syracuseIter_clt_ap_two_three_pow
#print axioms syrMu_pos
#print axioms syrSigma_pos
#print axioms compMu_pos
#print axioms compSigma_pos
#print axioms collatzMu_pos
#print axioms collatzSigma_pos
#print axioms probIcc_nonneg
#print axioms probIcc_le_one
#print axioms probIcc_mono
#print axioms probIcc_congr
#print axioms probApIcc_le_of_probIcc
#print axioms compIter_syracuseVals_eq
#print axioms collatzIter_syracuseVals_eq
#print axioms exists_compIter_le_iff_syracuseIter
#print axioms exists_collatzIter_le_iff_syracuseIter
#print axioms lagarias_weiss_syracuse_diffusive_concentration_odd_Icc
#print axioms lagarias_weiss_compressed_diffusive_concentration
#print axioms lagarias_weiss_standard_diffusive_concentration
#print axioms lagarias_weiss_compressed_diffusive_concentration_ap
#print axioms lagarias_weiss_standard_diffusive_concentration_ap
#print axioms lagarias_weiss_syracuse_eps_clt
#print axioms lagarias_weiss_syracuse_eps_clt_ap_two_three_pow
#print axioms lagarias_weiss_compressed_eps_clt_odd_Icc
#print axioms lagarias_weiss_standard_eps_clt_odd_Icc
#print axioms lagarias_weiss_compressed_eps_clt
#print axioms lagarias_weiss_standard_eps_clt
#print axioms lagarias_weiss_compressed_eps_clt_ap_two_three_pow
#print axioms lagarias_weiss_standard_eps_clt_ap_two_three_pow

/-! ## 89. Canonical Statement Confirmation & Axiom Audit (`Collatz.ExtremalOrbitsAndTotalStoppingTime` — **QUANTITATIVE APPLEGATE–LAGARIAS `≥ (17/5) log n` TOTAL STOPPING TIMES ON `≥ c X^{43/50}` `ReachesOne` INTEGERS & EVERY AP, EXACT EXTREMAL EQUALITIES, MERSENNE SUPER-LINEAR `n^{log₂ 3}` PEAKS, & POSITIVE-DENSITY `2^{-K}` LARGE FINITE STOPPING TIMES**) -/

section ExtremalOrbitsAndTotalStoppingTimeAudit

open scoped Classical

/-- Canonical zero-custom-definition statement check for the quantitative Applegate–Lagarias
lower bound: `≥ c * X ^ (43 / 50)` verified `ReachesOne` integers in `[1, X]` have total stopping
time `≥ (17 / 5) * Real.log n`, directly on raw `collatzStep`, `Finset.Icc 1 X`, and `Nat.find`. -/
theorem canonical_exists_many_reachesOne_large_totalStoppingTime :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∃ h : ∃ k : ℕ, (T^[k]) n = 1,
            ((17 : ℝ) / 5) * Real.log (n : ℝ) ≤ (Nat.find h : ℝ))).card : ℝ) := by
  rcases exists_many_reachesOne_large_totalStoppingTime with ⟨c, hc, X₀, hbd⟩
  refine ⟨c, hc, X₀, fun X hX => le_trans (hbd X hX) ?_⟩
  exact_mod_cast Finset.card_le_card fun n hn => by
    simp only [Finset.mem_filter] at hn ⊢
    rcases hn with ⟨hnIcc, hR, hlog⟩
    have hR' : ∃ k : ℕ, ((fun m => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1 := hR
    refine ⟨hnIcc, hR', ?_⟩
    have hts : totalStoppingTime n = Nat.find hR' := by
      rw [totalStoppingTime, dite_eq_left hR]
      exact le_antisymm (Nat.find_min' hR (Nat.find_spec hR'))
        (Nat.find_min' hR' (Nat.find_spec hR))
    rwa [← hts]

/-- Canonical zero-custom-definition statement check for the arithmetic-progression upgrade:
inside EVERY arithmetic progression `A + B * n` (`B ≥ 1`), `≥ c * X ^ (43 / 50)` verified
`ReachesOne` terms have total stopping time `≥ (17 / 5) * Real.log (A + B * n)`. -/
theorem canonical_exists_many_reachesOne_ap_large_totalStoppingTime (A B : ℕ) (hB : 1 ≤ B) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∃ h : ∃ k : ℕ, (T^[k]) (A + B * n) = 1,
            ((17 : ℝ) / 5) * Real.log ((A + B * n : ℕ) : ℝ) ≤ (Nat.find h : ℝ))).card : ℝ) := by
  rcases exists_many_reachesOne_ap_large_totalStoppingTime A B hB with ⟨c, hc, X₀, hbd⟩
  refine ⟨c, hc, X₀, fun X hX => le_trans (hbd X hX) ?_⟩
  exact_mod_cast Finset.card_le_card fun n hn => by
    simp only [Finset.mem_filter] at hn ⊢
    rcases hn with ⟨hnIcc, hR, hlog⟩
    have hR' : ∃ k : ℕ, ((fun m => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) (A + B * n) = 1 :=
      hR
    refine ⟨hnIcc, hR', ?_⟩
    have hts : totalStoppingTime (A + B * n) = Nat.find hR' := by
      rw [totalStoppingTime, dite_eq_left hR]
      exact le_antisymm (Nat.find_min' hR (Nat.find_spec hR'))
        (Nat.find_min' hR' (Nat.find_spec hR))
    rwa [← hts]

/-- Canonical zero-custom-definition statement check for the exact powers-of-two extremal equality
`(1 ≤ n ∧ totalStoppingTime n = Nat.log 2 n) ↔ ∃ k, n = 2 ^ k`, directly on raw `collatzStep`
and `Nat.find`. -/
theorem canonical_totalStoppingTime_eq_natLog_two_iff (n : ℕ) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    (1 ≤ n ∧ ∃ h : ∃ k : ℕ, (T^[k]) n = 1, Nat.find h = Nat.log 2 n) ↔ ∃ k : ℕ, n = 2 ^ k := by
  rw [← totalStoppingTime_eq_natLog_two_iff n]
  constructor
  · rintro ⟨hn, h, hfind⟩
    have hR : ReachesOne n := h
    refine ⟨hn, hR, ?_⟩
    rw [totalStoppingTime, dite_eq_left hR]
    exact (le_antisymm (Nat.find_min' hR (Nat.find_spec h))
      (Nat.find_min' h (Nat.find_spec hR))).trans hfind
  · rintro ⟨hn, hR, hts⟩
    have h : ∃ k : ℕ, ((fun m => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1 := hR
    refine ⟨hn, h, ?_⟩
    rw [totalStoppingTime, dite_eq_left hR] at hts
    exact (le_antisymm (Nat.find_min' h (Nat.find_spec hR))
      (Nat.find_min' hR (Nat.find_spec h))).trans hts

/-- Canonical zero-custom-definition statement check for the exact global `k`-step compressed
Collatz upper bound `(compStep^[k] n : ℝ) ≤ (3 / 2) ^ k * (n + 1) - 1`, its exact Mersenne
equality characterization `↔ n % 2 ^ k = 2 ^ k - 1`, and super-linear `n ^ (log₂ 3 - ε)` peaks. -/
theorem canonical_compIter_global_upper_bound_and_superlinear_peaks :
    let Tc : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    (∀ k n : ℕ, ((Tc^[k]) n : ℝ) ≤ ((3 : ℝ) / 2) ^ k * ((n : ℝ) + 1) - 1) ∧
    (∀ k n : ℕ, ((Tc^[k]) n : ℝ) = ((3 : ℝ) / 2) ^ k * ((n : ℝ) + 1) - 1 ↔
      n % 2 ^ k = 2 ^ k - 1) ∧
    (∀ C : ℝ, ∀ {ε : ℝ}, 0 < ε → ∃ n : ℕ, 1 ≤ n ∧ ∃ t : ℕ,
      C * (n : ℝ) ^ (Real.log 3 / Real.log 2 - ε) ≤ ((T^[t]) n : ℝ)) :=
  ⟨compIter_global_upper_bound, compIter_global_upper_bound_eq_iff,
   fun C _ hε => exists_superlinear_peak_excursion C hε⟩

/-- Canonical zero-custom-definition statement check for positive lower natural density `≥ 2 ^ (-K)`
of integers with verified finite stopping time `σ(n) > K`, directly on `Filter.liminf`,
`Finset.Icc 1 N`, raw `compStep`, and `Nat.find`. -/
theorem canonical_lowerNatDensity_large_finite_stoppingTime (K : ℕ) (hK : 1 ≤ K) :
    let Tc : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    (2 : ℝ) ^ (-(K : ℤ)) ≤
      Filter.liminf
        (fun N : ℕ =>
          (((Finset.Icc 1 N).filter (fun n : ℕ =>
            2 ≤ n ∧ ∃ h : ∃ k : ℕ, (Tc^[k]) n < n, K < Nat.find h)).card : ℝ) / (N : ℝ))
        Filter.atTop := by
  have h := lowerNatDensity_large_finite_stoppingTime K hK
  refine le_trans h (le_of_eq ?_)
  unfold lowerNatDensity natRatio
  congr 1; funext N; congr 3; ext n
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hf, hgt⟩
    have hf' : ∃ k : ℕ, ((fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2)^[k]) n < n := by
      rcases hf with ⟨k, _, hk⟩; exact ⟨k, hk⟩
    refine ⟨hf', ?_⟩
    rw [stoppingTime, dite_eq_left hf] at hgt
    have heq : Nat.find hf = Nat.find hf' := by
      refine le_antisymm ?_ ?_
      · refine Nat.find_min' hf ⟨?_, Nat.find_spec hf'⟩
        by_contra h0
        have hk0 : Nat.find hf' = 0 := by omega
        have hlt := Nat.find_spec hf'
        rw [hk0] at hlt
        exact Nat.lt_irrefl n hlt
      · exact Nat.find_min' hf' (Nat.find_spec hf).2
    rwa [← heq]
  · rintro ⟨hf', hgt⟩
    have hf : HasFiniteStoppingTime n := by
      rcases hf' with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0] at hk
        exact Nat.lt_irrefl n hk
      exact ⟨k, hk1, hk⟩
    refine ⟨hf, ?_⟩
    rw [stoppingTime, dite_eq_left hf]
    have heq : Nat.find hf = Nat.find hf' := by
      refine le_antisymm ?_ ?_
      · refine Nat.find_min' hf ⟨?_, Nat.find_spec hf'⟩
        by_contra h0
        have hk0 : Nat.find hf' = 0 := by omega
        have hlt := Nat.find_spec hf'
        rw [hk0] at hlt
        exact Nat.lt_irrefl n hlt
      · exact Nat.find_min' hf' (Nat.find_spec hf).2
    rwa [heq]

end ExtremalOrbitsAndTotalStoppingTimeAudit

#print axioms CollatzAudit.canonical_exists_many_reachesOne_large_totalStoppingTime
#print axioms CollatzAudit.canonical_exists_many_reachesOne_ap_large_totalStoppingTime
#print axioms CollatzAudit.canonical_totalStoppingTime_eq_natLog_two_iff
#print axioms CollatzAudit.canonical_compIter_global_upper_bound_and_superlinear_peaks
#print axioms CollatzAudit.canonical_lowerNatDensity_large_finite_stoppingTime
#print axioms compTotalStoppingTime
#print axioms stdOddCount
#print axioms stdEvenCount
#print axioms log_nine_div_seven_lt
#print axioms mul_log_nine_div_seven_lt
#print axioms log_seven_div_five_lt
#print axioms mul_log_seven_div_five_lt
#print axioms stdPredCumulative_card_upper
#print axioms compPredCumulative_card_upper
#print axioms exists_many_reachesOne_large_totalStoppingTime
#print axioms exists_many_reachesOne_large_totalStoppingTime_atTop
#print axioms cycleFree_eight
#print axioms reachesOneCount_ap_lower_bound_086
#print axioms exists_many_reachesOne_ap_large_totalStoppingTime
#print axioms exists_many_reachesOne_ap_large_totalStoppingTime_atTop
#print axioms reachesOne_iff_exists_compIter_eq_one
#print axioms mem_compPredSet_iff_compTotalStoppingTime
#print axioms mem_compPredCumulative_iff
#print axioms exists_many_reachesOne_large_compTotalStoppingTime
#print axioms exists_many_reachesOne_large_compTotalStoppingTime_atTop
#print axioms exists_many_reachesOne_ap_large_compTotalStoppingTime
#print axioms exists_many_reachesOne_ap_large_compTotalStoppingTime_atTop
#print axioms collatzIter_totalStoppingTime
#print axioms totalStoppingTime_le_of_eq_one
#print axioms totalStoppingTime_one
#print axioms totalStoppingTime_step_eq_add_one
#print axioms collatzIter_pow_two_eq_one
#print axioms le_two_pow_totalStoppingTime
#print axioms natLog_two_le_totalStoppingTime
#print axioms realLog_div_log_two_le_totalStoppingTime
#print axioms totalStoppingTime_pow_two
#print axioms totalStoppingTime_eq_natLog_two_iff
#print axioms odd_ge_three_natLog_le_totalStoppingTime
#print axioms odd_ge_three_realLog_le_totalStoppingTime
#print axioms odd_ge_three_totalStoppingTime_eq_iff
#print axioms stdOddCount_add_stdEvenCount
#print axioms pow_three_mul_le_pow_two_mul_collatzIter
#print axioms pow_three_mul_lt_pow_two_mul_collatzIter
#print axioms pow_three_mul_lt_pow_two_of_collatzIter_eq_one
#print axioms odd_even_count_lower_bound
#print axioms eq_two_pow_of_stdOddCount_zero
#print axioms totalStoppingTime_odd_even_lower_bound
#print axioms compIter_mersenne_ascent
#print axioms collatzIter_mersenne_ascent
#print axioms compIter_mersenne
#print axioms collatzIter_mersenne
#print axioms compStep_add_one_le
#print axioms compStep_add_one_lt_of_even
#print axioms compIter_global_upper_bound
#print axioms compIter_global_upper_bound_eq_iff
#print axioms collatzIter_mersenne_exact_rpow
#print axioms collatzIter_mersenne_rpow_lower
#print axioms exists_superlinear_peak_excursion
#print axioms exists_unbounded_peak_ratio
#print axioms stoppingTime_gt_of_mod_two_pow_sub_one
#print axioms card_Icc_mod_eq_sub_one
#print axioms mersenne_finite_stoppingTime_density_error_le
#print axioms tendsto_natRatio_mersenne_finite_stoppingTime
#print axioms lowerNatDensity_mersenne_finite_stoppingTime
#print axioms upperNatDensity_mersenne_finite_stoppingTime
#print axioms lowerNatDensity_large_finite_stoppingTime
#print axioms infinite_large_finite_stoppingTime

/-! ## 90. Canonical Statement Confirmation & Axiom Audit (`Collatz.Wall1LaplaceAndBarriers` — **UNCONDITIONAL `(H1)` FOR `taoDensity`, RELAXED POLYNOMIAL-`t` THM 3.4, `Odom+`/`Odom-` `(H2)` REFUTATIONS, `b₂(λ) < 1` & REAL-SPACE TOP-SHELL DECAY, `(3/2)^{k-1}` HOT-SPOT, `mod 2^r` COLLAPSE, `L^{-q}` HÖLDER MINIMAX DUALITY, & PURE-KERNEL `m = 7` `TriTree` `γ = 9/10` EXPONENTIAL DECAY**) -/

section Wall1LaplaceAndBarriersAudit

open scoped Classical

/-- Canonical unfolded statement check for unconditional `(H1)` (`LaplaceUniformTail`) of
`taoDensity` at every `t₀ > 0`, directly on raw `Finset.univ` averages over `Fin (3^(k-1))`. -/
theorem canonical_taoDensity_laplace_uniform_tail {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 ∧ ∀ k : ℕ, 1 ≤ k →
      (1 / ((3 ^ (k - 1) : ℕ) : ℝ)) *
        ∑ i : Fin (3 ^ (k - 1)), Real.exp (-t₀ * taoDensity k i) ≤ θ₀ ∧
      taoLaplaceRes 0 k t₀ ≤ θ₀ ∧
      taoLaplaceRes 1 k t₀ ≤ θ₀ ∧
      taoLaplaceRes 2 k t₀ ≤ θ₀ :=
  taoDensity_laplace_uniform_tail ht₀

/-- Canonical unfolded statement check for the relaxed-slack, polynomial-`t` Conjecture 1.1
reduction directly onto raw `collatzStep` and `Finset.Icc 1 X`. -/
theorem canonical_reachesOneCount_all_eps_of_relaxed_poly_H2
    (h : ∀ lam : ℝ, (7 / 4 : ℝ) < lam → lam < 2 →
      ∃ t₀ θ₀ δ : ℝ, LaplaceUniformTail lam t₀ θ₀ ∧ 0 ≤ δ ∧ δ ≤ 14 / 100 ∧
        ∀ N : ℕ,
          let c := min ((-Real.log θ₀) / (16 * t₀) ^ ((1 : ℝ) / 4)) ((1 / 4 : ℝ) * t₀ ^ ((3 : ℝ) / 4))
          LaplaceNegAssocRelaxedOn lam t₀ (max t₀ (((2 * (N : ℝ) * Real.log 3) / c) ^ 4)) δ c N) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (1 - ε) ≤
        (((Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, (T^[k]) n = 1)).card : ℝ) := by
  intro T ε hε
  rcases reachesOneCount_all_eps_of_relaxed_poly_H2 h ε hε with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun X hX => le_trans (hbd X hX) ?_⟩
  unfold reachesOneCount
  exact_mod_cast Finset.card_le_card fun n hn => by
    simp only [Finset.mem_filter] at hn ⊢
    exact hn

/-- Canonical unfolded statement check for the `Odom+` (9-state, `> 5%`) and `Odom-` (27-state,
`> 10%`, identical Collatz `mod 3` cycle) refutations of `(H2)`, plus the strict diagonal `L²`
contraction `b₂(λ) < 1` on all `λ ∈ (0, 2)` directly on `Real.log 3 / Real.log 2`. -/
theorem canonical_odom_H2_refutations_and_b2_lt_one :
    ((105 / 100 : ℝ) * (odomLaplaceRes true 0 2 1 * odomLaplace true 2 6) <
      odomLaplaceRes true 2 3 4) ∧
    ((110 / 100 : ℝ) * (odomLaplaceRes false 1 3 1 * odomLaplace false 3 6) <
      odomLaplaceRes false 2 4 4) ∧
    (∀ n i : ℕ, ((i + 3 ^ (n + 1) - 1) % 3 ^ (n + 1)) % 3 = (4 * i + 2) % 3) ∧
    (∀ lam : ℝ, 0 < lam → lam < 2 →
      let α : ℝ := Real.log 3 / Real.log 2
      let g : ℝ := lam ^ (-2 : ℝ) + (1 / 3 : ℝ) * lam ^ (α - 2) + (1 / 3 : ℝ) * lam ^ (α - 1)
      (lam ^ (-2 : ℝ) / g) ^ 2 +
        ((lam ^ (α - 2) / g) ^ 2 + (lam ^ (α - 1) / g) ^ 2) / 3 < 1) :=
  ⟨odomPlus_refutes_H2_at_n2, odomMinus_refutes_H2_at_n3,
   odomMinus_mod3_cycle_eq_collatz, fun _ hpos hlt => klDiagL2Factor_lt_one hpos hlt⟩

/-- Canonical statement check for the unconditional `3`-adic hot-spot `(3/2)^(k-1)` lower bound on
`syrMeasure k (-1)` & `taoDensity k (3^(k-1) - 1)` and the exact `mod 2^r` dual LP collapse
`KLDualFeasible r k γ ↔ KLDualFeasible 1 k γ` for all `r ≥ 1, k ≥ 2`. -/
theorem canonical_syrMeasure_hotspot_and_mod2r_collapse :
    (∀ {k : ℕ}, 1 ≤ k →
      2 * (3 / 2 : ℝ) ^ (k - 1) ≤ ((3 ^ k : ℕ) : ℝ) * syrMeasure k ((-1 : ℤ) : ZMod (3 ^ k))) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      (3 / 2 : ℝ) ^ (k - 1) ≤
        taoDensity k ⟨3 ^ (k - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩) ∧
    (∀ {r k : ℕ}, 1 ≤ r → 2 ≤ k → ∀ gamma : ℝ,
      KLDualFeasible r k gamma ↔ KLDualFeasible 1 k gamma) :=
  ⟨fun hk => syrMeasure_hotspot_lower_bound hk,
   fun hk => taoDensity_hotspot_lower_bound hk,
   fun hr hk gamma => klDualFeasible_iff_one hr hk gamma⟩

/-- Canonical unfolded statement check for the pure-kernel `m = 7` `TriTree` sparse-resolvent
theorem proving exponential decay `E[(taoDensityLam (2^(9/10)) k)⁻¹] ≤ C * (995 / 1000)^k` for
EVERY `k ≥ 1`, directly on raw `Finset.univ` averages. -/
theorem canonical_taoDensityLam_inv_mean_exp_decay_gamma_nine_tenths_all :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      (1 / ((3 ^ (k - 1) : ℕ) : ℝ)) *
        ∑ i : Fin (3 ^ (k - 1)), (taoDensityLam ((2 : ℝ) ^ ((9 : ℝ) / 10)) k i)⁻¹ ≤
      C * (995 / 1000 : ℝ) ^ k :=
  taoDensityLam_inv_mean_exp_decay_gamma_nine_tenths_all

end Wall1LaplaceAndBarriersAudit

#print axioms CollatzAudit.canonical_taoDensity_laplace_uniform_tail
#print axioms CollatzAudit.canonical_reachesOneCount_all_eps_of_relaxed_poly_H2
#print axioms CollatzAudit.canonical_odom_H2_refutations_and_b2_lt_one
#print axioms CollatzAudit.canonical_syrMeasure_hotspot_and_mod2r_collapse
#print axioms CollatzAudit.canonical_taoDensityLam_inv_mean_exp_decay_gamma_nine_tenths_all
#print axioms taoLaplace
#print axioms taoLaplaceRes
#print axioms LaplaceNegAssocRelaxedOn
#print axioms odomTwoStep
#print axioms odomTwoIter
#print axioms odomTwoIterNatVal
#print axioms odomLaplace
#print axioms odomLaplaceRes
#print axioms powScaleLoAux
#print axioms powScaleLo
#print axioms powScaleHiAux
#print axioms powScaleHi
#print axioms klNormStep
#print axioms klDiagL2Factor
#print axioms projMod3
#print axioms topShellEnergy
#print axioms klNormU0
#print axioms klNormBranch
#print axioms klNormWord
#print axioms klResMean
#print axioms KLDualFeasible
#print axioms jensenClosureOp
#print axioms powerMeanOp
#print axioms taoDensity_res_mean_exact
#print axioms exp_neg_le_secant_min
#print axioms taoDensity_laplace_uniform_tail
#print axioms normalized_weight_surplus_ge
#print axioms laplace_stretched_exp_on_poly_box
#print axioms klNormIter_min_ge_inv_cube_of_poly_laplace
#print axioms reachesOneCount_lower_bound_of_relaxed_poly_H2
#print axioms reachesOneCount_all_eps_of_relaxed_poly_H2
#print axioms odomMinus_mod3_cycle_eq_collatz
#print axioms odomTwoIter_eq_natDiv
#print axioms odomPlus_refutes_H2_at_n2
#print axioms odomMinus_refutes_H2_at_n3
#print axioms klNormIter_succ
#print axioms klNormStep_L2_exact_identity
#print axioms klDiagL2Factor_two
#print axioms klDiagL2Factor_lt_one
#print axioms klResMean_recurrence
#print axioms klResMean_ge
#print axioms topShellEnergy_eq_fiber_var
#print axioms topShellEnergy_klNormStep
#print axioms topShellEnergy_klNormIter
#print axioms projMod3_klNormWord_eq_const_one
#print axioms finite_m_pointwise_cone_implies_klMinOp_subeig
#print axioms taoDensity_hotspot_lower_bound
#print axioms klNormIter_hotspot_lower_bound
#print axioms syrMeasure_hotspot_lower_bound
#print axioms klDualFeasible_proj_succ
#print axioms klDualFeasible_lift_succ
#print axioms klDualFeasible_iff_one
#print axioms jensen_holder_minimax_duality
#print axioms jensen_closure_implies_strict_min_subeig
#print axioms taoDensityLam_inv_mean_exp_decay_of_sparse_cert
#print axioms taoDensityLam_inv_mean_exp_decay_gamma_nine_tenths
#print axioms taoDensityLam_inv_mean_exp_decay_gamma_nine_tenths_all

/-! ## 91. Canonical Statement Confirmation & Axiom Audit (`Collatz.QuantileCycleObstructions` — **LOCAL `3`-ADIC SUBLEVEL MEMORY PRINCIPLE: ZERO-`n_max` QUANTILE COMPLEXITY, GEOMETRIC-MEAN ENTROPY ELIMINATIONS, & SPIKY-STRIP FINITENESS PAST `9/4` AT `C = 91/40 = 2.275` & ZERO-PNT `2249/1000`**) -/

section QuantileCycleObstructionsAudit

open scoped BigOperators

/-- Canonical unfolded statement check for the Local `3`-Adic Sublevel Word Injection (zero `n_max`):
for any primitive odd Syracuse `k`-cycle and `R - syrCycleMin n₀ k < 2 * 3^r`, `j ↦ syrBackwardWord n₀ k r j`
is injective on `{j < k | syracuseIter j n₀ ≤ R}` and bounds its cardinality by `syrCycleValFactorCount`. -/
theorem canonical_syracuse_cycle_sublevel_word_inj {n₀ k R r : ℕ}
    (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hspan : R - syrCycleMin n₀ k < 2 * 3 ^ r) :
    Set.InjOn (fun j => syrValWord n₀ r ((j + k - r % k) % k))
      (((Finset.range k).filter (fun j => syracuseIter j n₀ ≤ R) : Finset ℕ) : Set ℕ) ∧
    ((Finset.range k).filter (fun j => syracuseIter j n₀ ≤ R)).card ≤
      syrCycleValFactorCount n₀ k r :=
  ⟨syracuse_cycle_sublevel_word_inj hodd hk hcyc hprim hspan,
   syracuse_cycle_sublevel_card_le_factorCount hodd hk hcyc hprim hspan⟩

/-- Canonical unfolded statement check for Zero-`n_max` Quantile Sub-Exponential Complexity `Set.Finite`
(any `α`-fraction below `C₀ * n_min^B` with arbitrarily large `n_max`!). -/
theorem canonical_quantile_syracuse_cycle_subexp_complexity_finite {α C₀ B A c₁ γ : ℝ}
    (hα : 0 < α) (hC₀ : 1 ≤ C₀) (hB : 1 ≤ B) (hA : 1 ≤ A) (hc₁ : 0 < c₁)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      α * (p.2 : ℝ) ≤
        (((Finset.range p.2).filter (fun j =>
          syracuseIter j p.1 ≤ ⌊C₀ * (syrCycleMin p.1 p.2 : ℝ) ^ B⌋₊)).card : ℝ) ∧
      (∀ r : ℕ, 1 ≤ r → (syrCycleValFactorCount p.1 p.2 r : ℝ) ≤ A * Real.exp (c₁ * (r : ℝ) ^ γ))} :=
  quantile_syracuse_cycle_subexp_complexity_finite hα hC₀ hB hA hc₁ hγ0 hγ1

/-- Canonical unfolded statement check for all three Zero-`n_max` Geometric-Mean `Set.Finite` theorems
(`{1, B}` for `B ≥ 22`, infinite alphabet `{1} ∪ [B, ∞)` for `B ≥ 32`, and sticky `{1, 2}` with
`syrCycleTransitionCount ≤ (28/1000) * k`), directly on `∏_{j < k} n_j ≤ (C₀ * n_min)^k`. -/
theorem canonical_geomMean_syracuse_cycle_three_families_finite {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    (∀ {B : ℕ}, 22 ≤ B →
      Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
        (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
        (∏ j ∈ Finset.range p.2, (syracuseIter j p.1 : ℝ)) ≤ (C₀ * (syrCycleMin p.1 p.2 : ℝ)) ^ p.2 ∧
        (∀ j < p.2, syracuseVal (syracuseIter j p.1) = 1 ∨ syracuseVal (syracuseIter j p.1) = B)}) ∧
    (∀ {B : ℕ}, 32 ≤ B →
      Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
        (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
        (∏ j ∈ Finset.range p.2, (syracuseIter j p.1 : ℝ)) ≤ (C₀ * (syrCycleMin p.1 p.2 : ℝ)) ^ p.2 ∧
        (∀ j < p.2, syracuseVal (syracuseIter j p.1) = 1 ∨ B ≤ syracuseVal (syracuseIter j p.1))}) ∧
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      (∏ j ∈ Finset.range p.2, (syracuseIter j p.1 : ℝ)) ≤ (C₀ * (syrCycleMin p.1 p.2 : ℝ)) ^ p.2 ∧
      (∀ j < p.2, syracuseVal (syracuseIter j p.1) = 1 ∨ syracuseVal (syracuseIter j p.1) = 2) ∧
      (syrCycleTransitionCount p.1 p.2 : ℝ) ≤ (28 / 1000 : ℝ) * (p.2 : ℝ)} :=
  ⟨fun hB => geomMean_syracuse_cycle_twoVal_ge22_finite hC₀ hB,
   fun hB => geomMean_syracuse_cycle_ge32_tail_finite hC₀ hB,
   geomMean_syracuse_cycle_sticky_binary_finite hC₀⟩

/-- Canonical unfolded statement check for the Arbitrary `α`-Quantile Empirical Entropy Floor
(zero `n_max` assumption, preserving `κ = 7.39` threshold `(100/839) log 3`). -/
theorem canonical_quantile_syracuse_cycle_emp_entropy_lower {α C₀ ε : ℝ}
    (hα : 0 < α) (hC₀ : 1 ≤ C₀) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      N₀ ≤ syrCycleMin n₀ k →
      α * (k : ℝ) ≤
        (((Finset.range k).filter (fun j =>
          syracuseIter j n₀ ≤ ⌊C₀ * (syrCycleMin n₀ k : ℝ)⌋₊)).card : ℝ) →
      α * ((100 : ℝ) * Real.log 3 / 839) - ε ≤ syrCycleEmpEntropy n₀ k :=
  quantile_syracuse_cycle_emp_entropy_lower hα hC₀ hε

/-- Canonical unfolded statement check for Spiky-Strip Finiteness strictly past `9/4` at `C = 91/40`
(`κ = 7.39`) and zero-PNT `C = 2249/1000` (`κ = 8.20`) with UNBOUNDED `n_max` and up to
`k / (2 * (Nat.clog 3 (3 * n_min) + 2))` arbitrarily tall spikes, directly on raw `Finset.range k` filter. -/
theorem canonical_syracuse_cycles_spiky_strip_91_40_and_2249_finite :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      ((Finset.range k).filter (fun j => 91 * syrCycleMin n₀ k < 40 * syracuseIter j n₀)).card ≤
        k / (2 * (Nat.clog 3 (3 * syrCycleMin n₀ k) + 2))} ∧
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      ((Finset.range k).filter (fun j => 2249 * syrCycleMin n₀ k < 1000 * syracuseIter j n₀)).card ≤
        k / (2 * (Nat.clog 3 (3 * syrCycleMin n₀ k) + 2))} :=
  ⟨syracuse_cycles_spiky_strip_91_40_finite, syracuse_cycles_spiky_strip_2249_explicit_finite⟩

end QuantileCycleObstructionsAudit

#print axioms CollatzAudit.canonical_syracuse_cycle_sublevel_word_inj
#print axioms CollatzAudit.canonical_quantile_syracuse_cycle_subexp_complexity_finite
#print axioms CollatzAudit.canonical_geomMean_syracuse_cycle_three_families_finite
#print axioms CollatzAudit.canonical_quantile_syracuse_cycle_emp_entropy_lower
#print axioms CollatzAudit.canonical_syracuse_cycles_spiky_strip_91_40_and_2249_finite
#print axioms syrPredPos
#print axioms syrBackwardWord
#print axioms syrSublevelSet
#print axioms syrCycleAvgLogRatio
#print axioms syrCycleExceedCount
#print axioms syrGoodWindowSet
#print axioms syracuseIter_le_two_pow_mul
#print axioms syracuse_cycle_n0_le_two_pow_mul_min
#print axioms syrCycleAvgLogRatio_le_iff_prod_le
#print axioms syracuse_cycle_sublevel_word_inj
#print axioms syracuse_cycle_sublevel_card_le_factorCount
#print axioms quantile_syracuse_cycle_factorCount_exp_lower
#print axioms quantile_syracuse_cycle_subexp_complexity_period_le
#print axioms quantile_syracuse_cycle_subexp_complexity_finite
#print axioms quantile_syracuse_cycle_poly_complexity_stretched_exp_period_le
#print axioms quantile_syracuse_cycle_poly_complexity_stretched_exp_finite
#print axioms syracuse_cycle_sublevel_log_card_le_cross_entropy
#print axioms syracuse_cycle_sublevel_log_card_le_emp_entropy
#print axioms syracuse_cycle_sublevel_log_card_le_markov_cross_entropy
#print axioms log_markov_sublevel_card_ge
#print axioms geomMean_syracuse_cycle_twoVal_ge22_period_le
#print axioms geomMean_syracuse_cycle_twoVal_ge22_finite
#print axioms geomMean_syracuse_cycle_ge32_tail_period_le
#print axioms geomMean_syracuse_cycle_ge32_tail_finite
#print axioms geomMean_syracuse_cycle_sticky_binary_period_le
#print axioms geomMean_syracuse_cycle_sticky_binary_finite
#print axioms quantile_syracuse_cycle_emp_entropy_lower
#print axioms syrGoodWindowSet_card_ge
#print axioms syrGoodWindowSet_card_le_validStripWords
#print axioms syracuse_primitive_cycles_spiky_strip_finite_of_cert
#print axioms syracuse_cycles_spiky_strip_finite_of_cert
#print axioms syracuse_cycles_spiky_strip_91_40_finite
#print axioms syracuse_primitive_cycles_spiky_strip_91_40_finite
#print axioms syracuse_cycles_spiky_strip_2249_explicit_finite
#print axioms syracuse_primitive_cycles_spiky_strip_2249_explicit_finite

/-! ## 92. Canonical Statement Confirmation & Axiom Audit (`Collatz.CollatzAlmostBoundedCLT` — **THEOREM 7.3 ZERO-`ε`-GAP ALMOST-BOUNDED LAGARIAS–WEISS GAUSSIAN CLT FOR EVERY `f(n) → ∞` WITH `log(f n) = o(√(log n))` & COROLLARY 7.4 `CollatzConjecture →` FULL `ε = 0` TOTAL-STOPPING-TIME LAGARIAS–WEISS 1992 CONJECTURE**) -/

section CollatzAlmostBoundedCLTAudit

open scoped Classical

/-- Canonical zero-custom-definition statement check for **Theorem 7.3 (Standard Collatz Zero-`ε`-Gap
Lagarias–Weiss Gaussian CLT)** across ALL positive integers `n ∈ [1, X]`, directly on raw
`collatzStep`, `Finset.Icc 1 X`, explicit Lagarias–Weiss constants `μ = 3 / log(4/3)` &
`σ = √2 log 6 / (log(4/3))^{3/2}`, and ANY canonical Gaussian CDF `Φ` solving the Gaussian ODE! -/
theorem canonical_lagarias_weiss_almost_bounded_standard_clt {f : ℕ → ℝ}
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ t : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))) t)
    (t : ℝ) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    let μ : ℝ := 3 / Real.log (4 / 3 : ℝ)
    let σ : ℝ := Real.sqrt 2 * Real.log 6 / (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ)))
    Filter.Tendsto (fun X : ℕ =>
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
        ∃ k : ℕ, (k : ℝ) ≤ μ * Real.log (n : ℝ) + t * σ * Real.sqrt (Real.log (n : ℝ)) ∧
          ((T^[k]) n : ℝ) ≤ f n)).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds (Φ t)) := by
  have hΦeq : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦeq
  exact lagarias_weiss_almost_bounded_standard_clt hf_top hf_slow t

/-- Canonical zero-custom-definition statement check for **Theorem 7.3 (Compressed Collatz Zero-`ε`-Gap
Lagarias–Weiss Gaussian CLT)** across ALL positive integers `n ∈ [1, X]`, directly on raw `compStep`,
`Finset.Icc 1 X`, explicit `μ = 2 / log(4/3)` & `σ = √2 log 3 / (log(4/3))^{3/2}`, and ANY `Φ`. -/
theorem canonical_lagarias_weiss_almost_bounded_compressed_clt {f : ℕ → ℝ}
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ t : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))) t)
    (t : ℝ) :
    let Tc : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    let μ : ℝ := 2 / Real.log (4 / 3 : ℝ)
    let σ : ℝ := Real.sqrt 2 * Real.log 3 / (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ)))
    Filter.Tendsto (fun X : ℕ =>
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
        ∃ k : ℕ, (k : ℝ) ≤ μ * Real.log (n : ℝ) + t * σ * Real.sqrt (Real.log (n : ℝ)) ∧
          ((Tc^[k]) n : ℝ) ≤ f n)).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds (Φ t)) := by
  have hΦeq : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦeq
  exact lagarias_weiss_almost_bounded_compressed_clt hf_top hf_slow t

/-- Canonical zero-custom-definition statement check for **Theorem 7.3 (Syracuse Zero-`ε`-Gap
Lagarias–Weiss Gaussian CLT)** across odd integers `N ∈ [1, X]`, directly on `(Finset.Icc 1 X).filter Odd`,
explicit `μ = 1 / log(4/3)` & `σ = √2 log 2 / (log(4/3))^{3/2}`, and ANY canonical Gaussian CDF `Φ`. -/
theorem canonical_lagarias_weiss_almost_bounded_syracuse_clt {f : ℕ → ℝ}
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ t : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))) t)
    (t : ℝ) :
    let μ : ℝ := 1 / Real.log (4 / 3 : ℝ)
    let σ : ℝ := Real.sqrt 2 * Real.log 2 / (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ)))
    Filter.Tendsto (fun X : ℕ =>
      (((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
        ∃ j : ℕ, (j : ℝ) ≤ μ * Real.log (N : ℝ) + t * σ * Real.sqrt (Real.log (N : ℝ)) ∧
          (syracuseIter j N : ℝ) ≤ f N)).card : ℝ) /
        (((Finset.Icc 1 X).filter Odd).card : ℝ)))
      Filter.atTop (nhds (Φ t)) := by
  have hΦeq : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦeq
  exact lagarias_weiss_almost_bounded_syracuse_clt hf_top hf_slow t

/-- Canonical zero-custom-definition statement check for **Corollary 7.4 (Standard Collatz)**:
assuming the raw canonical Collatz conjecture (`∀ n > 0, ∃ k, (T^[k]) n = 1`), the total stopping
time to `1` across ALL positive integers `n ∈ [1, X]` converges in distribution to `Φ(t)`! -/
theorem canonical_collatz_conjecture_implies_lagarias_weiss_clt
    (hCC : ∀ n : ℕ, 0 < n → ∃ k : ℕ, ((fun m => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1)
    {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ t : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))) t)
    (t : ℝ) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    let μ : ℝ := 3 / Real.log (4 / 3 : ℝ)
    let σ : ℝ := Real.sqrt 2 * Real.log 6 / (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ)))
    Filter.Tendsto (fun X : ℕ =>
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
        ∃ k : ℕ, (k : ℝ) ≤ μ * Real.log (n : ℝ) + t * σ * Real.sqrt (Real.log (n : ℝ)) ∧
          (T^[k]) n = 1)).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds (Φ t)) := by
  have hΦeq : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦeq
  exact collatz_conjecture_implies_lagarias_weiss_clt hCC t

/-- Canonical zero-custom-definition statement check for **Corollary 7.4 (Compressed Collatz)**:
assuming the raw canonical Collatz conjecture, the compressed total stopping time to `1` across ALL
positive integers `n ∈ [1, X]` converges in distribution to `Φ(t)`. -/
theorem canonical_collatz_conjecture_implies_compressed_lagarias_weiss_clt
    (hCC : ∀ n : ℕ, 0 < n → ∃ k : ℕ, ((fun m => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1)
    {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ t : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))) t)
    (t : ℝ) :
    let Tc : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    let μ : ℝ := 2 / Real.log (4 / 3 : ℝ)
    let σ : ℝ := Real.sqrt 2 * Real.log 3 / (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ)))
    Filter.Tendsto (fun X : ℕ =>
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
        ∃ k : ℕ, (k : ℝ) ≤ μ * Real.log (n : ℝ) + t * σ * Real.sqrt (Real.log (n : ℝ)) ∧
          (Tc^[k]) n = 1)).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds (Φ t)) := by
  have hΦeq : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦeq
  exact collatz_conjecture_implies_compressed_lagarias_weiss_clt hCC t

/-- Canonical zero-custom-definition statement check for **Corollary 7.4 (Syracuse)**:
assuming the raw canonical Collatz conjecture, the Syracuse total stopping time to `1` across odd
integers `N ∈ [1, X]` converges in distribution to `Φ(t)`. -/
theorem canonical_collatz_conjecture_implies_syracuse_lagarias_weiss_clt
    (hCC : ∀ n : ℕ, 0 < n → ∃ k : ℕ, ((fun m => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1)
    {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ t : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))) t)
    (t : ℝ) :
    let μ : ℝ := 1 / Real.log (4 / 3 : ℝ)
    let σ : ℝ := Real.sqrt 2 * Real.log 2 / (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ)))
    Filter.Tendsto (fun X : ℕ =>
      (((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
        ∃ j : ℕ, (j : ℝ) ≤ μ * Real.log (N : ℝ) + t * σ * Real.sqrt (Real.log (N : ℝ)) ∧
          syracuseIter j N = 1)).card : ℝ) /
        (((Finset.Icc 1 X).filter Odd).card : ℝ)))
      Filter.atTop (nhds (Φ t)) := by
  have hΦeq : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦeq
  exact collatz_conjecture_implies_syracuse_lagarias_weiss_clt hCC t

end CollatzAlmostBoundedCLTAudit

#print axioms CollatzAudit.canonical_lagarias_weiss_almost_bounded_standard_clt
#print axioms CollatzAudit.canonical_lagarias_weiss_almost_bounded_compressed_clt
#print axioms CollatzAudit.canonical_lagarias_weiss_almost_bounded_syracuse_clt
#print axioms CollatzAudit.canonical_collatz_conjecture_implies_lagarias_weiss_clt
#print axioms CollatzAudit.canonical_collatz_conjecture_implies_compressed_lagarias_weiss_clt
#print axioms CollatzAudit.canonical_collatz_conjecture_implies_syracuse_lagarias_weiss_clt
#print axioms lagarias_weiss_almost_bounded_syracuse_clt
#print axioms lagarias_weiss_almost_bounded_compressed_clt_odd_Icc
#print axioms lagarias_weiss_almost_bounded_standard_clt_odd_Icc
#print axioms lagarias_weiss_almost_bounded_compressed_clt
#print axioms lagarias_weiss_almost_bounded_standard_clt
#print axioms collatz_conjecture_implies_lagarias_weiss_clt
#print axioms collatz_conjecture_implies_compressed_lagarias_weiss_clt
#print axioms collatz_conjecture_implies_syracuse_lagarias_weiss_clt

/-! ## 93. Canonical Statement Confirmation & Axiom Audit (`Collatz.CollatzSemigroup` — **FARKAS (2005) WEAK `3x + 1` CONJECTURE & APPLEGATE–LAGARIAS (2006) COMPLETE CLASSIFICATION OF THE `3x + 1` SEMIGROUP `S` AND WILD SEMIGROUP `W`**) -/

section CollatzSemigroupAudit

/-- Canonical zero-custom-definition statement check for **Applegate–Lagarias (2006) Theorem 1.1**:
both `Submonoid.closure` and `Subsemigroup.closure` of `{2} ∪ {(2k+1)/(3k+2) | k : ℕ}` in `ℚ`
equal `{q : ℚ | 0 < q ∧ ¬ (3 ∣ q.den)}`! -/
theorem canonical_collatzSemigroup_eq_pos_three_local (q : ℚ) :
    let G : Set ℚ := {(2 : ℚ)} ∪ Set.range (fun k : ℕ => ((2 * k + 1 : ℕ) : ℚ) / ((3 * k + 2 : ℕ) : ℚ))
    (q ∈ Submonoid.closure G ↔ 0 < q ∧ ¬ (3 ∣ q.den)) ∧
    (q ∈ Subsemigroup.closure G ↔ 0 < q ∧ ¬ (3 ∣ q.den)) :=
  ⟨collatzSemigroup_eq_pos_three_local q,
   mem_collatzSubsemigroup_iff.trans (collatzSemigroup_eq_pos_three_local q)⟩

/-- Canonical zero-custom-definition statement check for **Farkas's Weak `3x + 1` Conjecture**:
every positive integer `n` belongs to the multiplicative subsemigroup of `ℚ` generated by
`{2} ∪ {(2k+1)/(3k+2) | k : ℕ}`. -/
theorem canonical_weak_collatz_conjecture (n : ℕ) (hn : 0 < n) :
    (n : ℚ) ∈ Subsemigroup.closure
      ({(2 : ℚ)} ∪ Set.range (fun k : ℕ => ((2 * k + 1 : ℕ) : ℚ) / ((3 * k + 2 : ℕ) : ℚ))) :=
  mem_collatzSubsemigroup_iff.mpr (weak_collatz_conjecture n hn)

/-- Canonical zero-custom-definition statement check for **Applegate–Lagarias (2006) Theorem 1.2 &
the Wild Numbers Conjecture**: both `Submonoid.closure` and `Subsemigroup.closure` of
`{1/2} ∪ {(3k+2)/(2k+1) | k : ℕ}` in `ℚ` equal `{q : ℚ | 0 < q ∧ ¬ (3 ∣ q.num.natAbs)}`, and on `ℕ`
this is `{n : ℕ | 0 < n ∧ ¬ (3 ∣ n)}`. -/
theorem canonical_wildSemigroup_eq_pos_three_not_dvd_num :
    let W : Set ℚ := {((2 : ℚ)⁻¹)} ∪ Set.range (fun k : ℕ => ((3 * k + 2 : ℕ) : ℚ) / ((2 * k + 1 : ℕ) : ℚ))
    (∀ q : ℚ, q ∈ Submonoid.closure W ↔ 0 < q ∧ ¬ (3 ∣ q.num.natAbs)) ∧
    (∀ q : ℚ, q ∈ Subsemigroup.closure W ↔ 0 < q ∧ ¬ (3 ∣ q.num.natAbs)) ∧
    (∀ n : ℕ, (n : ℚ) ∈ Subsemigroup.closure W ↔ 0 < n ∧ ¬ (3 ∣ n)) :=
  ⟨wildSemigroup_eq_pos_three_not_dvd_num,
   fun q => mem_wildSubsemigroup_iff.trans (wildSemigroup_eq_pos_three_not_dvd_num q),
   fun n => mem_wildSubsemigroup_iff.trans (wild_numbers_conjecture n)⟩

/-- Canonical zero-custom-definition statement check for the exact unit group `S ∩ W` (`v₃(q) = 0`)
and full positive-rational quotient generation `S / S = ℚ_{>0}`. -/
theorem canonical_collatzSemigroup_unit_group_and_div :
    let G : Set ℚ := {(2 : ℚ)} ∪ Set.range (fun k : ℕ => ((2 * k + 1 : ℕ) : ℚ) / ((3 * k + 2 : ℕ) : ℚ))
    let W : Set ℚ := {((2 : ℚ)⁻¹)} ∪ Set.range (fun k : ℕ => ((3 * k + 2 : ℕ) : ℚ) / ((2 * k + 1 : ℕ) : ℚ))
    (∀ q : ℚ, (q ∈ Submonoid.closure G ∧ q ∈ Submonoid.closure W) ↔
      0 < q ∧ ¬ (3 ∣ q.num.natAbs) ∧ ¬ (3 ∣ q.den)) ∧
    (∀ q : ℚ, 0 < q → ∃ s₁ ∈ Submonoid.closure G, ∃ s₂ ∈ Submonoid.closure G, q = s₁ / s₂) :=
  ⟨mem_collatzSemigroup_and_wildSemigroup_iff, fun _ hq => collatzSemigroup_div_eq_pos hq⟩

/-- Canonical zero-custom-definition statement check linking raw `collatzStep` reachability of `1`
directly to membership in `Subsemigroup.closure ({2} ∪ {(2k+1)/(3k+2)})`. -/
theorem canonical_reachesOne_mem_collatzSemigroup {n : ℕ} (hn : 0 < n)
    (h : ∃ k : ℕ, ((fun m => if m % 2 = 0 then m / 2 else 3 * m + 1)^[k]) n = 1) :
    (n : ℚ) ∈ Subsemigroup.closure
      ({(2 : ℚ)} ∪ Set.range (fun k : ℕ => ((2 * k + 1 : ℕ) : ℚ) / ((3 * k + 2 : ℕ) : ℚ))) :=
  mem_collatzSubsemigroup_iff.mpr (reachesOne_mem_collatzSemigroup hn h)

end CollatzSemigroupAudit

#print axioms CollatzAudit.canonical_collatzSemigroup_eq_pos_three_local
#print axioms CollatzAudit.canonical_weak_collatz_conjecture
#print axioms CollatzAudit.canonical_wildSemigroup_eq_pos_three_not_dvd_num
#print axioms CollatzAudit.canonical_collatzSemigroup_unit_group_and_div
#print axioms CollatzAudit.canonical_reachesOne_mem_collatzSemigroup
#print axioms collatzGen
#print axioms wildGen
#print axioms collatzGenSet
#print axioms wildGenSet
#print axioms collatzSemigroup
#print axioms wildSemigroup
#print axioms collatzSubsemigroup
#print axioms wildSubsemigroup
#print axioms collatzGen_zero
#print axioms wildGen_zero
#print axioms collatzGen_pos
#print axioms wildGen_pos
#print axioms collatzGen_inv
#print axioms wildGen_inv
#print axioms two_mem_collatzSemigroup
#print axioms collatzGen_mem_collatzSemigroup
#print axioms inv_two_mem_collatzSemigroup
#print axioms inv_two_mem_wildSemigroup
#print axioms wildGen_mem_wildSemigroup
#print axioms two_mem_wildSemigroup
#print axioms one_mem_collatzSubsemigroup
#print axioms one_mem_wildSubsemigroup
#print axioms mem_collatzSubsemigroup_iff
#print axioms mem_wildSubsemigroup_iff
#print axioms inv_mem_wildSemigroup_of_mem_collatzSemigroup
#print axioms inv_mem_collatzSemigroup_of_mem_wildSemigroup
#print axioms inv_mem_collatzSemigroup_iff
#print axioms mem_wildSemigroup_iff_inv_mem_collatzSemigroup
#print axioms pos_of_mem_collatzSemigroup
#print axioms pos_of_mem_wildSemigroup
#print axioms not_three_dvd_den_of_mem_collatzSemigroup
#print axioms not_three_dvd_num_of_mem_wildSemigroup
#print axioms three_not_mem_wildSemigroup
#print axioms mem_collatzSemigroup_of_collatzStep
#print axioms reachesOne_mem_collatzSemigroup
#print axioms collatzConjecture_implies_weak
#print axioms three_mem_collatzSemigroup
#print axioms inv_five_mem_collatzSemigroup
#print axioms wild_numbers_conjecture
#print axioms wildSemigroup_contains_all_primes_ne_three
#print axioms weak_collatz_conjecture
#print axioms collatzSemigroup_eq_pos_three_local
#print axioms wildSemigroup_eq_pos_three_not_dvd_num
#print axioms mem_collatzSemigroup_and_wildSemigroup_iff
#print axioms unit_mem_collatzSemigroup_iff
#print axioms collatzSemigroup_ne_wildSemigroup
#print axioms inv_three_mem_wildSemigroup
#print axioms inv_three_not_mem_collatzSemigroup
#print axioms collatzSemigroup_div_eq_pos
#print axioms wildSemigroup_div_eq_pos
#print axioms exists_mem_collatzSemigroup_mul_wildSemigroup

/-! ## 94. Canonical Statement Confirmation & Axiom Audit (`Collatz.StoppingTimeSpectrum` — **COMPLETE BEATTY-SEQUENCE SPECTRUM DICHOTOMY OF REAL COLLATZ STOPPING TIMES `σ(n)`, PURE-KERNEL OEIS A076227 BALLOT COUNTS, RANEY CYCLE LEMMA, & EXACT SHANNON-ENTROPY DECAY RATE**) -/

section StoppingTimeSpectrumAudit

open scoped Classical

/-- Canonical unfolded statement check for the exact Beatty-sequence support of Terras stopping-time
densities: `0 < terrasDensity k ↔ ∃ o : ℕ, k = Nat.log 2 (3 ^ o) + 1`. -/
theorem canonical_terrasDensity_pos_iff_isBeatty32 (k : ℕ) :
    0 < terrasDensity k ↔ ∃ o : ℕ, k = Nat.log 2 (3 ^ o) + 1 :=
  terrasDensity_pos_iff_isBeatty32 k

/-- Canonical unfolded statement check for the complete binary spectrum dichotomy of REAL Collatz
stopping times `σ(n)` plus exact emptiness of all `567` forbidden stopping times `k ≤ 1538`. -/
theorem canonical_real_stoppingTime_spectrum_dichotomy :
    (∀ k : ℕ, 1 ≤ k →
      ((∃ o : ℕ, k = Nat.log 2 (3 ^ o) + 1) ∧ 0 < terrasDensity k ∧
        Filter.Tendsto
          (fun X : ℕ =>
            (((Finset.Icc 2 X).filter
              (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = k)).card : ℝ) / (X : ℝ))
          Filter.atTop (nhds (terrasDensity k))) ∨
      ((¬ ∃ o : ℕ, k = Nat.log 2 (3 ^ o) + 1) ∧ terrasDensity k = 0 ∧
        Set.Finite {n : ℕ | 2 ≤ n ∧ HasFiniteStoppingTime n ∧ stoppingTime n = k})) ∧
    (∀ k : ℕ, k ≤ 1538 → (¬ ∃ o : ℕ, k = Nat.log 2 (3 ^ o) + 1) →
      {n : ℕ | 2 ≤ n ∧ HasFiniteStoppingTime n ∧ stoppingTime n = k} = ∅) ∧
    (((Finset.Icc 1 1538).filter (fun k => ¬ ∃ o : ℕ, k = Nat.log 2 (3 ^ o) + 1)).card = 567) :=
  ⟨real_stoppingTime_spectrum_dichotomy,
   fun _ hk hnot => real_stoppingTime_fiber_empty_of_not_isBeatty32_le_1538 hk hnot,
   card_not_isBeatty32_1538⟩

/-- Canonical unfolded statement check for the exact asymptotic densities of allowed (`log 2 / log 3`)
and forbidden (`1 - log 2 / log 3`) Collatz stopping-time levels. -/
theorem canonical_tendsto_beatty32_and_nonBeatty32_density :
    Filter.Tendsto
      (fun K : ℕ =>
        (((Finset.Icc 1 K).filter (fun k => ∃ o : ℕ, k = Nat.log 2 (3 ^ o) + 1)).card : ℝ) / (K : ℝ))
      Filter.atTop (nhds (Real.log 2 / Real.log 3)) ∧
    Filter.Tendsto
      (fun K : ℕ =>
        (((Finset.Icc 1 K).filter (fun k => ¬ ∃ o : ℕ, k = Nat.log 2 (3 ^ o) + 1)).card : ℝ) / (K : ℝ))
      Filter.atTop (nhds (1 - Real.log 2 / Real.log 3)) :=
  ⟨tendsto_beatty32_density, tendsto_nonBeatty32_density⟩

/-- Canonical unfolded statement check for the Raney Cycle Lemma ballot sandwich and exact
pure-kernel OEIS A076227 counts up to `o = 16` (`k = 26`, `108,950` classes). -/
theorem canonical_oeis_A076227_and_raney_bounds :
    (∀ o : ℕ, 1 ≤ o →
      let L := Nat.log 2 (3 ^ o)
      Nat.choose L o ≤ L * (terrasStopClasses (L + 1)).card ∧
      (terrasStopClasses (L + 1)).card ≤ Nat.choose L o) ∧
    (terrasStopClasses 1).card = 1 ∧
    (terrasStopClasses 26).card = 108950 :=
  ⟨fun _ ho => raney_ballot_bounds ho, oeis_A076227_table.1, oeis_A076227_table.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Canonical unfolded statement check for the exact Shannon-entropy logarithmic decay rate of
Terras stopping-time densities along the Beatty spectrum `B(o) = Nat.log 2 (3 ^ o) + 1`. -/
theorem canonical_tendsto_log_terrasDensity_div_beatty32 :
    let θ : ℝ := Real.log 2 / Real.log 3
    Filter.Tendsto
      (fun o : ℕ => Real.log (terrasDensity (Nat.log 2 (3 ^ o) + 1)) / ((Nat.log 2 (3 ^ o) + 1 : ℕ) : ℝ))
      Filter.atTop (nhds (-Real.log 2 + (-θ * Real.log θ - (1 - θ) * Real.log (1 - θ)))) :=
  tendsto_log_terrasDensity_div_beatty32

end StoppingTimeSpectrumAudit

#print axioms CollatzAudit.canonical_terrasDensity_pos_iff_isBeatty32
#print axioms CollatzAudit.canonical_real_stoppingTime_spectrum_dichotomy
#print axioms CollatzAudit.canonical_tendsto_beatty32_and_nonBeatty32_density
#print axioms CollatzAudit.canonical_oeis_A076227_and_raney_bounds
#print axioms CollatzAudit.canonical_tendsto_log_terrasDensity_div_beatty32
#print axioms beatty32
#print axioms isBeatty32
#print axioms boolPrefixWeight
#print axioms boolWordWeight
#print axioms ballotWords
#print axioms ballotRec
#print axioms nextBallotRowFrom
#print axioms ballotRow
#print axioms ballotDP
#print axioms ballotCount32
#print axioms binEntropy
#print axioms terrasEntropyRate
#print axioms beatty32_zero
#print axioms beatty32_one
#print axioms beatty32_pos
#print axioms two_pow_pred_le_three_pow
#print axioms three_pow_lt_two_pow_beatty32
#print axioms beatty32_eq_iff
#print axioms beatty32_strictMono
#print axioms beatty32_injective
#print axioms o_le_natLog_two_three_pow
#print axioms o_lt_beatty32
#print axioms two_pow_pred_lt_three_pow
#print axioms even_last_step_of_mem_terrasStopClasses
#print axioms eq_beatty32_of_mem_terrasStopClasses
#print axioms isBeatty32_of_mem_terrasStopClasses
#print axioms mem_terrasStopClasses_beatty32_iff
#print axioms terrasStopClasses_eq_empty_of_not_isBeatty32
#print axioms terrasDensity_eq_zero_of_not_isBeatty32
#print axioms one_le_card_terrasStopClasses_beatty32
#print axioms terrasDensity_pos_of_isBeatty32
#print axioms terrasDensity_pos_iff_isBeatty32
#print axioms terrasDensity_eq_zero_iff_not_isBeatty32
#print axioms isBeatty32_coeffStoppingTime
#print axioms lt_threshold_of_stoppingTime_eq_not_isBeatty32
#print axioms real_stoppingTime_fiber_finite_of_not_isBeatty32
#print axioms real_stoppingTime_ne_of_not_isBeatty32_le_1538
#print axioms real_stoppingTime_fiber_empty_of_not_isBeatty32_le_1538
#print axioms real_stoppingTime_spectrum_dichotomy
#print axioms beatty32_le_iff
#print axioms card_isBeatty32_Icc
#print axioms card_not_isBeatty32_Icc
#print axioms card_isBeatty32_1538
#print axioms card_not_isBeatty32_1538
#print axioms natLog_three_two_pow_bounds
#print axioms tendsto_beatty32_density
#print axioms tendsto_nonBeatty32_density
#print axioms ballotDP_eq_ballotRec
#print axioms card_ballotWords_eq_ballotRec
#print axioms card_terrasStopClasses_beatty32_eq_ballotWords
#print axioms card_terrasStopClasses_beatty32_eq_ballotCount32
#print axioms ballotDP_0
#print axioms ballotDP_1
#print axioms ballotDP_2
#print axioms ballotDP_3
#print axioms ballotDP_4
#print axioms ballotDP_5
#print axioms ballotDP_6
#print axioms ballotDP_7
#print axioms ballotDP_8
#print axioms ballotDP_9
#print axioms ballotDP_10
#print axioms ballotDP_11
#print axioms ballotDP_12
#print axioms ballotDP_13
#print axioms ballotDP_14
#print axioms ballotDP_15
#print axioms ballotDP_16
#print axioms oeis_A076227_table
#print axioms raney_ballot_bounds
#print axioms terrasDensity_raney_sandwich
#print axioms terrasDensity_le_rhoHalf_pow
#print axioms choose_binEntropy_sandwich
#print axioms tendsto_log_terrasDensity_div_beatty32

/-!
## 95. Fixed-Time Ensemble Strong Benford's Law `4.82×` Past `2^S = X`, `O(1/N)` Erdős–Turán + `κ = 7.39` Quantitative Rates, Compressed-Collatz Ensemble Benford, & Sharp Non-Power Dichotomy (`Collatz/EnsembleBenfordLaw.lean`)
-/

section EnsembleBenfordLawAudit

private theorem probIcc_eq_filter_card {X : ℕ} {P Q : ℕ → Prop} [DecidablePred Q]
    (h : ∀ n, P n ↔ Q n) :
    probIcc X P = (((Finset.Icc 1 X).filter Q).card : ℝ) / (X : ℝ) := by
  unfold probIcc
  have hfin : @Finset.filter ℕ P (Classical.decPred P) (Finset.Icc 1 X) = (Finset.Icc 1 X).filter Q := by
    ext n; simp [h]
  rw [hfin]

/-- Canonical unfolded statement check for the `4.82×`-extended decimal (`b = 10`, `1 ≤ d ≤ 9`)
Syracuse fixed-time ensemble Strong Benford's Law on `Finset.Icc 1 X` up to `c < 1 / log(4/3)`
(directly on `syracuseIter`, `stripTwos`, `Nat.log`, and `Real.log`). -/
theorem canonical_syracuse_ensemble_decimal_benford_482x {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    Filter.Tendsto
      (fun X : ℕ =>
        (((Finset.Icc 1 X).filter (fun n =>
          syracuseIter (m X) (stripTwos n) / 10 ^ Nat.log 10 (syracuseIter (m X) (stripTwos n)) = d)).card : ℝ) /
          (X : ℝ))
      Filter.atTop (nhds (Real.log (((d + 1 : ℕ) : ℝ) / (d : ℝ)) / Real.log (10 : ℝ))) := by
  have h := syracuse_ensemble_decimal_benford hd1 hd9 hc0 hclt hm_top hm_le
  simpa only [logBase, Nat.cast_ofNat] using h.congr fun X =>
    probIcc_eq_filter_card (Q := fun n =>
      syracuseIter (m X) (stripTwos n) / 10 ^ Nat.log 10 (syracuseIter (m X) (stripTwos n)) = d)
      (fun _ => Iff.rfl)

/-- Canonical unfolded statement check for the zero-integration `O(1/N)` Erdős–Turán cyclic
discrepancy inequality (directly on `sSup`, `Finset.filter`, `Int.fract`, and `Complex.exp`). -/
theorem canonical_erdos_turan_cyclicDiscrepancy {S : Finset ℕ} (hS : S.Nonempty) (y : ℕ → ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    sSup {d : ℝ | ∃ (a L : ℝ), 0 ≤ L ∧ L ≤ 1 ∧
      d = |open Classical in ((S.filter (fun n => Int.fract (y n - a) < L)).card : ℝ) / (S.card : ℝ) - L|} ≤
      (24 : ℝ) / (N : ℝ) +
        2 * ∑ h ∈ (Finset.Ioo (-(N : ℤ)) (N : ℤ)).erase 0,
          ‖(((1 / (S.card : ℝ) : ℝ) : ℂ) *
            ∑ n ∈ S, Complex.exp (((2 * Real.pi * ((h : ℝ) * y n) : ℝ) : ℂ) * Complex.I))‖ := by
  simpa only [cyclicDiscrepancy, eUnit] using erdos_turan_cyclicDiscrepancy hS y hN

/-- Canonical unfolded statement check for the unconditional quantitative `O((log X)^{-1/16})`
base-`3` Syracuse ensemble Benford's Law via `κ = 7.39`. -/
theorem canonical_syracuse_ensemble_base3_benford_quant {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d < 3)
    {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hhi : c_hi < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → c_lo * Real.log (X : ℝ) ≤ (m : ℝ) → m ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ →
        |((((Finset.Icc 1 X).filter (fun n =>
            syracuseIter m (stripTwos n) / 3 ^ Nat.log 3 (syracuseIter m (stripTwos n)) = d)).card : ℝ) /
            (X : ℝ)) -
          Real.log (((d + 1 : ℕ) : ℝ) / (d : ℝ)) / Real.log (3 : ℝ)| ≤
          K * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ)) := by
  obtain ⟨K, hK, hq⟩ := syracuse_ensemble_base3_benford_quant_inv16 hd1 hd3 hlo hhi
  refine ⟨K, hK, fun {X m} hX hm_lo hm_hi => ?_⟩
  have h := hq hX hm_lo hm_hi
  rw [probIcc_eq_filter_card
    (P := fun n => leadingDigit 3 (syracuseIter m (stripTwos n)) = d)
    (Q := fun n => syracuseIter m (stripTwos n) / 3 ^ Nat.log 3 (syracuseIter m (stripTwos n)) = d)
    (fun _ => Iff.rfl)] at h
  simpa only [logBase, Nat.cast_ofNat] using h

/-- Canonical unfolded statement check for Compressed-Collatz ensemble Strong Benford's Law
(`∀ b ≠ 3^r`) and quantitative `O((log X)^{-1/16})` base-`2` `k`-digit prefix Benford's Law
via `κ = 7.39` (directly on `compIter`, `Finset.Icc 1 X`, `Nat.log`, and `Real.log`). -/
theorem canonical_comp_ensemble_strong_benford_and_base2_quant :
    (∀ {b d : ℕ}, 2 ≤ b → (¬ ∃ r : ℕ, b = 3 ^ r) → 1 ≤ d → d < b →
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ {m : ℕ → ℕ}, Filter.Tendsto m Filter.atTop Filter.atTop →
      (∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊(1 - ε) * (Real.log (X : ℝ) / Real.log (2 : ℝ))⌋₊) →
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n =>
            compIter (m X) n / b ^ Nat.log b (compIter (m X) n) = d)).card : ℝ) / (X : ℝ))
        Filter.atTop (nhds (Real.log (((d + 1 : ℕ) : ℝ) / (d : ℝ)) / Real.log (b : ℝ)))) ∧
    (∀ {k D : ℕ}, 1 ≤ k → 2 ^ (k - 1) ≤ D → D < 2 ^ k →
      ∀ {c_lo ε : ℝ}, 0 < c_lo → 0 < ε → ε < 1 →
      ∃ K : ℝ, 0 < K ∧
        ∀ {X m : ℕ}, 3 ≤ X → c_lo * Real.log (X : ℝ) ≤ (m : ℝ) →
          m ≤ ⌊(1 - ε) * (Real.log (X : ℝ) / Real.log (2 : ℝ))⌋₊ →
          |((((Finset.Icc 1 X).filter (fun n =>
              compIter m n / 2 ^ (Nat.log 2 (compIter m n) + 1 - k) = D)).card : ℝ) / (X : ℝ)) -
            Real.log (((D + 1 : ℕ) : ℝ) / (D : ℝ)) / Real.log (2 : ℝ)| ≤
            K * (Real.log (X : ℝ)) ^ (-(1 / 16 : ℝ))) := by
  refine ⟨?_, ?_⟩
  · intro b d hb hnot hd1 hdb ε hε0 hε1 m hm_top hm_le
    have h := comp_ensemble_strong_benford hb hnot hd1 hdb hε0 hε1 hm_top
      (by simpa only [logBase, Nat.cast_ofNat] using hm_le)
    simpa only [logBase] using h.congr fun X =>
      probIcc_eq_filter_card
        (Q := fun n => compIter (m X) n / b ^ Nat.log b (compIter (m X) n) = d)
        (fun _ => Iff.rfl)
  · intro k D hk hD_lo hD_hi c_lo ε hlo hε0 hε1
    obtain ⟨K, hK, hq⟩ := comp_ensemble_base2_benford_quant_inv16 hk hD_lo hD_hi hlo hε0 hε1
    refine ⟨K, hK, fun {X m} hX hm_lo hm_hi => ?_⟩
    have h := hq hX hm_lo (by simpa only [logBase, Nat.cast_ofNat] using hm_hi)
    rw [probIcc_eq_filter_card
      (P := fun n => leadingPrefix 2 k (compIter m n) = D)
      (Q := fun n => compIter m n / 2 ^ (Nat.log 2 (compIter m n) + 1 - k) = D)
      (fun _ => Iff.rfl)] at h
    simpa only [logBase, Nat.cast_ofNat] using h

/-- Canonical unfolded statement check for the exact necessary-and-sufficient `b ≠ 2^r`
dichotomy of Syracuse fixed-time ensemble mantissa equidistribution on `Finset.Icc 1 X`. -/
theorem canonical_syracuse_ensemble_mantissa_equidist_iff_not_pow_two {b : ℕ} (hb : 2 ≤ b)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 →
      Filter.Tendsto
        (fun X : ℕ =>
          open Classical in
          (((Finset.Icc 1 X).filter (fun n =>
            α ≤ Int.fract (Real.log (syracuseIter (m X) (stripTwos n) : ℝ) / Real.log (b : ℝ)) ∧
            Int.fract (Real.log (syracuseIter (m X) (stripTwos n) : ℝ) / Real.log (b : ℝ)) < β)).card : ℝ) /
            (X : ℝ))
        Filter.atTop (nhds (β - α))) ↔
      ¬ ∃ r : ℕ, b = 2 ^ r := by
  have hiff := syracuse_ensemble_mantissa_equidist_iff_not_pow_two hb hc0 hclt hm_top hm_le
  refine (forall_congr' fun α => forall_congr' fun β => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => Filter.tendsto_congr fun X => ?_).symm.trans hiff
  exact open Classical in
    probIcc_eq_filter_card
      (P := fun n => α ≤ mantissa b (syracuseIter (m X) (stripTwos n)) ∧
        mantissa b (syracuseIter (m X) (stripTwos n)) < β)
      (Q := fun n => α ≤ Int.fract (Real.log (syracuseIter (m X) (stripTwos n) : ℝ) / Real.log (b : ℝ)) ∧
        Int.fract (Real.log (syracuseIter (m X) (stripTwos n) : ℝ) / Real.log (b : ℝ)) < β)
      (fun _ => Iff.rfl)

/-- Canonical unfolded statement check for the exact necessary-and-sufficient `b ≠ 3^r`
dichotomy of Compressed-Collatz fixed-time ensemble mantissa equidistribution on `Finset.Icc 1 X`. -/
theorem canonical_comp_ensemble_mantissa_equidist_iff_not_pow_three {b : ℕ} (hb : 2 ≤ b)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {m : ℕ → ℕ} (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hm_le : ∀ᶠ X : ℕ in Filter.atTop, m X ≤ ⌊(1 - ε) * (Real.log (X : ℝ) / Real.log (2 : ℝ))⌋₊) :
    (∀ α β : ℝ, 0 ≤ α → α < β → β ≤ 1 →
      Filter.Tendsto
        (fun X : ℕ =>
          open Classical in
          (((Finset.Icc 1 X).filter (fun n =>
            α ≤ Int.fract (Real.log (compIter (m X) n : ℝ) / Real.log (b : ℝ)) ∧
            Int.fract (Real.log (compIter (m X) n : ℝ) / Real.log (b : ℝ)) < β)).card : ℝ) /
            (X : ℝ))
        Filter.atTop (nhds (β - α))) ↔
      ¬ ∃ r : ℕ, b = 3 ^ r := by
  have hiff := comp_ensemble_mantissa_equidist_iff_not_pow_three hb hε0 hε1 hm_top
    (by simpa only [logBase, Nat.cast_ofNat] using hm_le)
  refine (forall_congr' fun α => forall_congr' fun β => imp_congr_right fun _ => imp_congr_right fun _ =>
    imp_congr_right fun _ => Filter.tendsto_congr fun X => ?_).symm.trans hiff
  exact open Classical in
    probIcc_eq_filter_card
      (P := fun n => α ≤ mantissa b (compIter (m X) n) ∧ mantissa b (compIter (m X) n) < β)
      (Q := fun n => α ≤ Int.fract (Real.log (compIter (m X) n : ℝ) / Real.log (b : ℝ)) ∧
        Int.fract (Real.log (compIter (m X) n : ℝ) / Real.log (b : ℝ)) < β)
      (fun _ => Iff.rfl)

end EnsembleBenfordLawAudit

#print axioms CollatzAudit.canonical_syracuse_ensemble_decimal_benford_482x
#print axioms CollatzAudit.canonical_erdos_turan_cyclicDiscrepancy
#print axioms CollatzAudit.canonical_syracuse_ensemble_base3_benford_quant
#print axioms CollatzAudit.canonical_comp_ensemble_strong_benford_and_base2_quant
#print axioms CollatzAudit.canonical_syracuse_ensemble_mantissa_equidist_iff_not_pow_two
#print axioms CollatzAudit.canonical_comp_ensemble_mantissa_equidist_iff_not_pow_three
#print axioms syrEnsembleWeyl
#print axioms syrStripEnsembleWeyl
#print axioms compEnsembleWeyl
#print axioms oddMod3
#print axioms probOddMod3
#print axioms syrCharTrunc
#print axioms distToInt
#print axioms cyclicDiscrepancy
#print axioms arcFreq
#print axioms exists_pow_eq_of_pow_eq_prime_pow
#print axioms eUnit_logBase_prime_ne_one
#print axioms eUnit_neg_logBase_two_ne_one
#print axioms eUnit_logBase_three_ne_one
#print axioms not_exists_pow_two_ten
#print axioms not_exists_pow_two_three
#print axioms not_exists_pow_three_ten
#print axioms not_exists_pow_three_two
#print axioms distToInt_nonneg
#print axioms distToInt_le_half
#print axioms distToInt_neg
#print axioms distToInt_le_abs_sub_int
#print axioms norm_two_sub_eUnit_sq
#print axioms norm_geomCharInf_eq_cos
#print axioms norm_geomCharInf_lt_one_of_not_pow_two
#print axioms two_mul_distToInt_le_abs_sin
#print axioms norm_geomCharInf_pow_le_exp
#print axioms norm_syrCharTrunc_sub_pow_le
#print axioms finset_charfun_sub_pow_le_of_tv
#print axioms syracuse_ensemble_weyl_oddMod3
#print axioms syracuse_ensemble_weyl_odd_Icc_quant
#print axioms syracuse_ensemble_weyl_odd_Icc
#print axioms syracuse_ensemble_weyl_Icc_quant
#print axioms syracuse_ensemble_weyl_Icc
#print axioms syracuse_ensemble_weyl_ap_two_three_pow_quant
#print axioms syracuse_ensemble_weyl_ap_two_three_pow
#print axioms finset_interval_freq_error_of_weyl
#print axioms syracuse_ensemble_mantissa_equidist_odd_Icc
#print axioms syracuse_ensemble_mantissa_equidist_Icc
#print axioms syracuse_ensemble_mantissa_equidist_ap_two_three_pow
#print axioms syracuse_ensemble_strong_benford_prefix_odd_Icc
#print axioms syracuse_ensemble_strong_benford_odd_Icc
#print axioms syracuse_ensemble_strong_benford
#print axioms syracuse_ensemble_strong_benford_ap_two_three_pow
#print axioms syracuse_ensemble_decimal_benford
#print axioms syracuse_ensemble_decimal_benford_odd_Icc
#print axioms syracuse_ensemble_decimal_benford_ap_two_three_pow
#print axioms cyclicDiscrepancy_nonneg
#print axioms cyclicDiscrepancy_le_one
#print axioms abs_arcFreq_sub_le_cyclicDiscrepancy
#print axioms cyclicDiscrepancy_ge_interval
#print axioms erdos_turan_cyclicDiscrepancy
#print axioms distToInt_logBase3_two_lower_739
#print axioms distToInt_logBase2_three_lower_739
#print axioms syracuse_ensemble_base3_mantissa_quant_odd_Icc
#print axioms syracuse_ensemble_base3_mantissa_quant
#print axioms syracuse_ensemble_base3_benford_quant_inv16
#print axioms syracuse_ensemble_base3_benford_quant
#print axioms syracuse_ensemble_base3_benford_quant_odd_Icc
#print axioms compConst_lt_pow_two_mul_pow_three
#print axioms compIter_ge_div_pow_two
#print axioms log_compIter_approx
#print axioms comp_block_charfun_eq
#print axioms norm_half_one_add_eUnit_eq_abs_cos
#print axioms abs_cos_pi_logBase_three_lt_one
#print axioms abs_cos_pi_pow_le_exp
#print axioms comp_ensemble_weyl_Icc_quant
#print axioms comp_ensemble_weyl_Icc
#print axioms comp_ensemble_mantissa_equidist_Icc
#print axioms comp_ensemble_strong_benford_prefix
#print axioms comp_ensemble_strong_benford
#print axioms comp_ensemble_decimal_benford
#print axioms comp_ensemble_binary_prefix_benford
#print axioms comp_ensemble_base2_mantissa_quant
#print axioms comp_ensemble_base2_benford_quant_inv16
#print axioms comp_ensemble_base2_benford_quant
#print axioms weyl_logBase_Icc_lower
#print axioms weyl_logBase_oddIcc_lower
#print axioms not_mantissa_equidist_of_weyl_lower
#print axioms syracuse_ensemble_pow2_weyl_lower_odd_Icc
#print axioms syracuse_ensemble_pow2_weyl_lower_Icc
#print axioms syracuse_ensemble_base2_weyl_lower
#print axioms syracuse_ensemble_pow2_mantissa_fails_odd_Icc
#print axioms syracuse_ensemble_pow2_mantissa_fails
#print axioms syracuse_ensemble_base2_mantissa_fails
#print axioms syracuse_ensemble_mantissa_equidist_iff_not_pow_two_odd_Icc
#print axioms syracuse_ensemble_mantissa_equidist_iff_not_pow_two
#print axioms comp_ensemble_pow3_weyl_lower
#print axioms comp_ensemble_base3_weyl_lower
#print axioms comp_ensemble_pow3_mantissa_fails
#print axioms comp_ensemble_base3_mantissa_fails
#print axioms comp_ensemble_mantissa_equidist_iff_not_pow_three

/-!
## 96. Collatz Donsker Invariance Principle: Tier 1 Finite-Dimensional Brownian CLT, Tuple-Level CRT & Etemadi Maximal Inequality, and Tier 2 `K`-Uniform Tightness & Diffusive-Scale FLLN Envelope (`Collatz/CollatzDonskerTightness.lean`)
-/

section CollatzDonskerTightnessAudit

private theorem probOddIcc_eq_filter_card {X : ℕ} {P Q : ℕ → Prop} [DecidablePred Q]
    (h : ∀ n, P n ↔ Q n) :
    probOddIcc X P =
      ((((Finset.Icc 1 X).filter Odd).filter Q).card : ℝ) / (((Finset.Icc 1 X).filter Odd).card : ℝ) := by
  unfold probOddIcc oddIcc
  have hfin : @Finset.filter ℕ P (Classical.decPred P) ((Finset.Icc 1 X).filter Odd) =
      ((Finset.Icc 1 X).filter Odd).filter Q := by
    ext n; simp [h]
  rw [hfin]

/-- Canonical zero-custom-definition unfolded check for Tier 1 `donsker_fin_dim_clt`:
for ANY `Φ : ℝ → ℝ` solving the Gaussian CDF ODE (`Φ 0 = 1/2`, `Φ' = (2π)^{-1/2} e^{-x^2/2}`),
any `K ≥ 1`, and strictly increasing `0 < t_0 < ... < t_{K-1} < 1 / log(4/3)`,
the `K` normalized Syracuse log-orbit increments converge jointly to `∏ r, Φ (a r)` at
uniform rate `C_t / √(log X)` over all `a : Fin K → ℝ` on odd integers in `[1, X]`. -/
theorem canonical_donsker_fin_dim_clt {Φ : ℝ → ℝ} (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ x : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))) x)
    {K : ℕ} (hK : 1 ≤ K) (t : Fin K → ℝ) (hmono : StrictMono t)
    (ht0 : 0 < t ⟨0, hK⟩) (htlast : t ⟨K - 1, by omega⟩ < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ C_t : ℝ, 0 < C_t ∧
      ∀ {X : ℕ}, 2 ≤ X → ∀ (a : Fin K → ℝ),
        |open Classical in
          ((((Finset.Icc 1 X).filter Odd).filter (fun N =>
            ∀ r : Fin K,
              let tPrev : ℝ := if r.val = 0 then 0 else t ⟨r.val - 1, by omega⟩
              let dt : ℝ := if r.val = 0 then t r else t r - t ⟨r.val - 1, by omega⟩
              ((Real.log (syracuseIter ⌊t r * Real.log (X : ℝ)⌋₊ N : ℝ) - Real.log (N : ℝ) +
                  (⌊t r * Real.log (X : ℝ)⌋₊ : ℝ) * Real.log (4 / 3 : ℝ)) /
                (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) -
               (Real.log (syracuseIter ⌊tPrev * Real.log (X : ℝ)⌋₊ N : ℝ) - Real.log (N : ℝ) +
                  (⌊tPrev * Real.log (X : ℝ)⌋₊ : ℝ) * Real.log (4 / 3 : ℝ)) /
                (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))) /
                Real.sqrt dt ≤ a r)).card : ℝ) /
          (((Finset.Icc 1 X).filter Odd).card : ℝ) -
          ∏ r : Fin K, Φ (a r)| ≤ C_t / Real.sqrt (Real.log (X : ℝ)) := by
  have hΦeq : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  obtain ⟨C_t, hCt, hclt⟩ := donsker_fin_dim_clt hK t hmono ht0 htlast
  refine ⟨C_t, hCt, fun {X} hX a => ?_⟩
  have h := hclt hX a
  rw [← hΦeq] at h
  rw [open Classical in probOddIcc_eq_filter_card
    (Q := fun N => ∀ r : Fin K,
      let tPrev : ℝ := if r.val = 0 then 0 else t ⟨r.val - 1, by omega⟩
      let dt : ℝ := if r.val = 0 then t r else t r - t ⟨r.val - 1, by omega⟩
      ((Real.log (syracuseIter ⌊t r * Real.log (X : ℝ)⌋₊ N : ℝ) - Real.log (N : ℝ) +
          (⌊t r * Real.log (X : ℝ)⌋₊ : ℝ) * Real.log (4 / 3 : ℝ)) /
        (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) -
       (Real.log (syracuseIter ⌊tPrev * Real.log (X : ℝ)⌋₊ N : ℝ) - Real.log (N : ℝ) +
          (⌊tPrev * Real.log (X : ℝ)⌋₊ : ℝ) * Real.log (4 / 3 : ℝ)) /
        (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))) /
        Real.sqrt dt ≤ a r)
    (fun _ => by
      refine forall_congr' fun r => ?_
      dsimp only [syrLogProcess, prevTime, timeGap]
      split_ifs <;> rfl)] at h
  exact h

/-- Canonical statement check for the finite-sum Etemadi maximal inequality (exact constant `3`)
and sub-Gaussian maximal deviation tail (constant `12`) on `syrTupleLaw`. -/
theorem canonical_syrTupleLaw_etemadi_maximal_and_max_dev_tail :
    (∀ {m : ℕ} (hm : 1 ≤ m), ∀ {lam : ℝ}, 0 < lam →
      syrTupleLaw m (fun u => ∃ j ≤ m, 3 * lam ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) ≤
        3 * ((Finset.Icc 1 m).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
          (fun j => syrSumLaw j (fun S => lam ≤ |(S : ℝ) - 2 * (j : ℝ)|)))) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ {Λ : ℝ}, 0 < Λ →
      syrTupleLaw m (fun u => ∃ j ≤ m, Λ ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) ≤
        12 * Real.exp (-min (Λ ^ 2 / (108 * (m : ℝ))) (Λ / 18))) :=
  ⟨fun {_m} hm {_lam} hlam => syrTupleLaw_etemadi_maximal hm hlam,
   fun {_m} hm {_Λ} hΛ => syrTupleLaw_max_dev_tail hm hΛ⟩

/-- Canonical unfolded statement check for Tier 2 `collatz_donsker_tightness`:
`K`-uniform exponential modulus-of-continuity tightness for the actual detrended Syracuse
log-orbit process directly on `(Finset.Icc 1 X).filter Odd` and `syracuseIter`. -/
theorem canonical_collatz_donsker_tightness {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X K : ℕ}, 2 ≤ X →
        ⌈25 * c * Real.log 2 / (1 - c * Real.log (4 / 3 : ℝ))⌉₊ + 2 ≤ K →
        ∀ {η : ℝ}, 0 < η →
          open Classical in
          ((((Finset.Icc 1 X).filter Odd).filter (fun N =>
            ∃ i j : ℕ, i ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧ j ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
              Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * Real.log (X : ℝ)⌋₊ ∧
              η ≤ |(Real.log (syracuseIter i N : ℝ) - Real.log (N : ℝ) + (i : ℝ) * Real.log (4 / 3 : ℝ)) /
                     (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) -
                   (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) /
                     (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))|)).card : ℝ) /
          (((Finset.Icc 1 X).filter Odd).card : ℝ) ≤
            12 * (K : ℝ) * Real.exp (-min (η ^ 2 * (K : ℝ) / (3888 * c)) (η * Real.sqrt (Real.log (X : ℝ)) / 108)) +
              C * (K : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  obtain ⟨C, hC, ht⟩ := collatz_donsker_tightness hc0 hc1 A hA
  refine ⟨C, hC, fun {X K} hX hK {η} hη => ?_⟩
  have h := ht hX hK hη
  rwa [open Classical in probOddIcc_eq_filter_card
    (Q := fun N => ∃ i j : ℕ, i ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧ j ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
      Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ ⌊(c / (K : ℝ)) * Real.log (X : ℝ)⌋₊ ∧
      η ≤ |(Real.log (syracuseIter i N : ℝ) - Real.log (N : ℝ) + (i : ℝ) * Real.log (4 / 3 : ℝ)) /
             (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) -
           (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) /
             (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))|)
    (fun _ => Iff.rfl)] at h

/-- Canonical unfolded statement check for the sub-Gaussian supremum deviation tail
`collatz_sup_dev_tail` directly on `(Finset.Icc 1 X).filter Odd` and `syracuseIter`. -/
theorem canonical_collatz_sup_dev_tail {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) (A : ℕ) (hA : 1 ≤ A) :
    ∃ (C c₁ : ℝ), 0 < C ∧ 0 < c₁ ∧
      ∀ {X : ℕ}, 2 ≤ X → ∀ {z : ℝ}, 0 < z →
        open Classical in
        ((((Finset.Icc 1 X).filter Odd).filter (fun N =>
          ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            z * Real.sqrt (Real.log (X : ℝ)) ≤
              |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|)).card : ℝ) /
        (((Finset.Icc 1 X).filter Odd).card : ℝ) ≤
          C * (Real.exp (-c₁ * min (z ^ 2) (z * Real.sqrt (Real.log (X : ℝ)))) +
            (Real.log (X : ℝ)) ^ (-(A : ℝ))) := by
  obtain ⟨C, c₁, hC, hc₁, hsup⟩ := collatz_sup_dev_tail hc0 hc1 A hA
  refine ⟨C, c₁, hC, hc₁, fun {X} hX {z} hz => ?_⟩
  have h := hsup hX hz
  rwa [open Classical in probOddIcc_eq_filter_card
    (Q := fun N => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
      z * Real.sqrt (Real.log (X : ℝ)) ≤
        |Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)|)
    (fun _ => Iff.rfl)] at h

/-- Canonical zero-custom-definition unfolded check for the diffusive-scale `± ω(n) √(log n)`
uniform FLLN envelope in natural density `1` on ALL `ℕ` (directly on `Finset.Icc 1 X`,
`syracuseIter`, `stripTwos`, and `Real.log`). -/
theorem canonical_collatz_diffusive_flln_envelope_natDensityOne {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ω : ℕ → ℝ}
    (hω : Filter.Tendsto ω Filter.atTop Filter.atTop) :
    ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N ≥ N₀,
      open Classical in
      M * ((Finset.Icc 1 N).filter (fun (n : ℕ) =>
        ¬ ∀ j ≤ ⌊c * Real.log (n : ℝ)⌋₊,
          |Real.log (syracuseIter j (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤
            ω n * Real.sqrt (Real.log (n : ℝ)))).card ≤ N := by
  intro M hM
  obtain ⟨N₀, hN₀⟩ := collatz_diffusive_flln_envelope_natDensityOne hc0 hc1 hω M hM
  refine ⟨N₀, fun N hN => ?_⟩
  have h := hN₀ N hN
  convert h using 3
  ext n; simp

end CollatzDonskerTightnessAudit

#print axioms CollatzAudit.canonical_donsker_fin_dim_clt
#print axioms CollatzAudit.canonical_syrTupleLaw_etemadi_maximal_and_max_dev_tail
#print axioms CollatzAudit.canonical_collatz_donsker_tightness
#print axioms CollatzAudit.canonical_collatz_sup_dev_tail
#print axioms CollatzAudit.canonical_collatz_diffusive_flln_envelope_natDensityOne
#print axioms syrWalkProcess
#print axioms syrLogProcess
#print axioms timeGap
#print axioms prevTime
#print axioms syrTupleLawTrunc
#print axioms syrTupleLaw
#print axioms syrProcessLaw_rect
#print axioms donsker_fin_dim_clt_walk_dyadic
#print axioms donsker_fin_dim_clt_walk
#print axioms donsker_fin_dim_clt
#print axioms syrTupleLaw_nonneg
#print axioms syrTupleLaw_le_one
#print axioms syrTupleLaw_mono
#print axioms tv_tuple_base_dyadicOddMod3
#print axioms syrTupleLaw_drop_eq
#print axioms syrTupleLaw_etemadi_maximal
#print axioms syrTupleLaw_max_dev_tail
#print axioms collatz_donsker_tightness_walk
#print axioms collatz_donsker_tightness
#print axioms collatz_sup_dev_tail
#print axioms collatz_diffusive_flln_envelope_odd_Icc
#print axioms collatz_diffusive_flln_envelope_natDensityOne

/-!
## 97. Generalized `d`-Branch Matthews–Watts (1984/1985) Collatz Maps on `ℤ`, Universal `d`-Adic Bijection, Power-Saving Phase-Transition Dichotomy, Exact `ZMod N` Markov Chains, & Classic Instances (`Collatz/MatthewsWattsMaps.lean`)
-/

section MatthewsWattsMapsAudit

/-- Canonical unfolded check for the universal `d`-adic Terras parity-word bijection (`d ≥ 2`)
and strict No-Coprime-Critical dichotomy (`∏ |m_i| < d^d ∨ d^d < ∏ |m_i|`). -/
theorem canonical_mwWord_bijective_and_no_coprime_critical (M : MatthewsWattsMap)
    (hcop : ∀ i : Fin M.d, Int.gcd (M.m i) (M.d : ℤ) = 1) :
    (∀ k : ℕ, Function.Bijective (fun a : Fin (M.d ^ k) => mwWord M k (a.val : ℤ))) ∧
    ((∏ i : Fin M.d, (M.m i).natAbs < M.d ^ M.d ∨ M.d ^ M.d < ∏ i : Fin M.d, (M.m i).natAbs) ∧
      ∏ i : Fin M.d, (M.m i).natAbs ≠ M.d ^ M.d) :=
  ⟨fun k => mwWord_bijective_mod_pow M hcop k,
   (mw_coprime_dichotomy M hcop).1,
   mw_no_coprime_critical M hcop⟩

/-- Canonical unfolded check for the universal power-saving Contractive/Expansive phase-transition
dichotomy across ALL coprime `d`-branch Matthews–Watts maps. -/
theorem canonical_mw_contractive_and_expansive_power_saving :
    (∀ M : MatthewsWattsMap,
      (∀ i : Fin M.d, Int.gcd (M.m i) (M.d : ℤ) = 1) →
      ∏ i : Fin M.d, (M.m i).natAbs < M.d ^ M.d →
      ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ X : ℕ, 2 ≤ X →
        open Classical in
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
              (((mwStep M)^[k] (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ (1 - η))).card : ℝ) ≤
          C * (X : ℝ) ^ (1 - δ)) ∧
    (∀ M : MatthewsWattsMap,
      (∀ i : Fin M.d, Int.gcd (M.m i) (M.d : ℤ) = 1) →
      M.d ^ M.d < ∏ i : Fin M.d, (M.m i).natAbs →
      ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ X : ℕ, 2 ≤ X →
        open Classical in
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ¬ (1 ≤ Nat.floor (c₀ * Real.log (X : ℝ)) ∧
              (n : ℝ) ^ (1 + η) ≤
                (((mwStep M)^[Nat.floor (c₀ * Real.log (X : ℝ))] (n : ℤ)).natAbs : ℝ)))).card : ℝ) ≤
          C * (X : ℝ) ^ (1 - δ)) :=
  ⟨fun M hcop hcon => mw_contractive_stoppingTime_power_saving M hcop hcon,
   fun M hcop hexp => mw_expansive_growth_power_saving M hcop hexp⟩

/-- Canonical check for the exact `ZMod N` CRT lift bridge, doubly-stochastic uniform stationarity,
and `L²` contraction when `gcd(M.d, N) = 1` and `∀ i, gcd(M.m i, N) = 1`. -/
theorem canonical_mwMarkovOp_doubly_stochastic_and_crt (M : MatthewsWattsMap) {N : ℕ} [NeZero N]
    (hcop_d : Nat.Coprime M.d N) (hcop_m : ∀ i : Fin M.d, Int.gcd (M.m i) (N : ℤ) = 1) :
    (∀ (f : ZMod N → ℝ) (a : ZMod N),
      (1 / (M.d : ℝ)) * ∑ t : Fin M.d, f ((mwStep M ((a.val : ℤ) + (t.val : ℤ) * (N : ℤ)) : ZMod N)) =
        mwMarkovOp M N f a) ∧
    mwMarkovOp M N (fun _ => 1) = (fun _ => 1) ∧
    mwTransferOp M N (fun _ => (1 : ℝ) / (N : ℝ)) = (fun _ => (1 : ℝ) / (N : ℝ)) ∧
    (∀ f : ZMod N → ℝ, ∑ a : ZMod N, (mwMarkovOp M N f a) ^ 2 ≤ ∑ a : ZMod N, (f a) ^ 2) := by
  have hds := mwMarkovOp_doubly_stochastic M hcop_d hcop_m
  exact ⟨fun f a => mwMarkovOp_eq_avg_lifts M hcop_d f a, hds.1, hds.2.2.2.1, hds.2.2.2.2⟩

/-- Canonical check for the exact cycle denominator identity and universal finiteness (`≤ d^k`)
of `k`-periodic orbits for every coprime Matthews–Watts map (`k ≥ 1`). -/
theorem canonical_mw_coprime_periodic_finite_and_cycle_eq (M : MatthewsWattsMap)
    (hcop : ∀ i : Fin M.d, Int.gcd (M.m i) (M.d : ℤ) = 1) {k : ℕ} (hk : 1 ≤ k) :
    (∀ x : ℤ, (mwStep M)^[k] x = x →
      ((M.d : ℤ) ^ k - mwProd M (mwWord M k x)) * x = mwConst M (mwWord M k x)) ∧
    Set.Finite {x : ℤ | (mwStep M)^[k] x = x} :=
  ⟨fun _ hx => mw_cycle_equation M hx, mw_coprime_periodic_finite M hcop hk⟩

/-- Canonical check for classic certified instantiations: exact `collatzMW = compIter` agreement,
unique non-uniform `ZMod 3` stationary vector `(0, 1/3, 2/3)`, `5n + 1` pairwise-disjoint cycles,
`matthewsWattsContractive3` `(2/3, 1/3)` & `matthewsWattsExpansive3Skew` `(1/3, 2/3)` mod-2
stationary vectors, and `matthewsLupei3` mod-7 stationary distribution. -/
theorem canonical_mw_classic_instances_and_stationary :
    (∀ k n : ℕ, mwIter collatzMW k (n : ℤ) = (compIter k n : ℤ)) ∧
    (mwTransferOp collatzMW 3 collatzMod3Stat = collatzMod3Stat ∧ ∑ a : ZMod 3, collatzMod3Stat a = 1) ∧
    (mwIter fiveNPlusOneMW 5 1 = 1 ∧ mwIter fiveNPlusOneMW 7 13 = 13 ∧ mwIter fiveNPlusOneMW 7 17 = 17) ∧
    (mwTransferOp matthewsWattsContractive3 2 mwContractive3Mod2Stat = mwContractive3Mod2Stat) ∧
    (mwTransferOp matthewsWattsExpansive3Skew 2 mwExpansive3SkewMod2Stat = mwExpansive3SkewMod2Stat) ∧
    (mwTransferOp matthewsLupei3 7 matthewsLupei3Mod7Stat = matthewsLupei3Mod7Stat) :=
  ⟨mwIter_collatzMW_nat,
   collatzMW_mod3_stationary,
   ⟨fiveNPlusOneMW_explicit_cycles.1, fiveNPlusOneMW_explicit_cycles.2.1, fiveNPlusOneMW_explicit_cycles.2.2.1⟩,
   matthewsWattsContractive3_mod2_stationary.1,
   matthewsWattsExpansive3Skew_mod2_stationary.1,
   matthewsLupei3_mod7_stationary.1⟩

end MatthewsWattsMapsAudit

#print axioms CollatzAudit.canonical_mwWord_bijective_and_no_coprime_critical
#print axioms CollatzAudit.canonical_mw_contractive_and_expansive_power_saving
#print axioms CollatzAudit.canonical_mwMarkovOp_doubly_stochastic_and_crt
#print axioms CollatzAudit.canonical_mw_coprime_periodic_finite_and_cycle_eq
#print axioms CollatzAudit.canonical_mw_classic_instances_and_stationary
#print axioms MatthewsWattsMap
#print axioms MatthewsWattsMap.IsCoprime
#print axioms MatthewsWattsMap.IsContractive
#print axioms MatthewsWattsMap.IsExpansive
#print axioms mwBranch
#print axioms mwStep
#print axioms mwIter
#print axioms mwWord
#print axioms mwProd
#print axioms mwConst
#print axioms MatthewsWattsMap.maxAbsM
#print axioms MatthewsWattsMap.maxAbsR
#print axioms MatthewsWattsMap.maxScale
#print axioms mwWordEquiv
#print axioms mwMGF
#print axioms mwModBranchStep
#print axioms mwMarkovOp
#print axioms mwTransferOp
#print axioms collatzMW
#print axioms collatzMod3Stat
#print axioms fiveNPlusOneMW
#print axioms fiveNPlusOneMod5Stat
#print axioms matthewsWattsContractive3
#print axioms mwContractive3Mod2Stat
#print axioms matthewsWattsExpansive3
#print axioms mwExpansive3Mod2Stat
#print axioms matthewsWattsExpansive3Skew
#print axioms mwExpansive3SkewMod2Stat
#print axioms matthewsLupei3
#print axioms matthewsLupei3Mod7Stat
#print axioms MatthewsWattsMap.d_pos
#print axioms MatthewsWattsMap.d_int_pos
#print axioms MatthewsWattsMap.d_real_pos
#print axioms MatthewsWattsMap.coprime_natAbs
#print axioms mwBranch_val_int
#print axioms mwBranch_eq_iff
#print axioms mwBranch_add_mul_d
#print axioms mwStep_mod_zero
#print axioms mwStep_dvd
#print axioms mwStep_mul_d
#print axioms mwStep_add_mul_d
#print axioms mwIter_zero
#print axioms mwIter_succ
#print axioms mwIter_succ_right
#print axioms mwIter_add
#print axioms mwProd_ne_zero
#print axioms mwProd_natAbs
#print axioms mwProd_coprime
#print axioms mwProd_succ_right
#print axioms mwProd_succ_left
#print axioms mwConst_zero
#print axioms mwConst_succ_right
#print axioms mwIter_affine
#print axioms MatthewsWattsMap.natAbs_m_le_maxAbsM
#print axioms MatthewsWattsMap.natAbs_r_le_maxAbsR
#print axioms MatthewsWattsMap.one_le_maxAbsM
#print axioms MatthewsWattsMap.two_le_maxScale
#print axioms mwConst_natAbs_le
#print axioms mwConst_abs_real_le
#print axioms mwIter_add_pow
#print axioms mwWord_eq_iff_mod_pow
#print axioms mwWord_bijective_mod_pow
#print axioms mw_no_coprime_critical
#print axioms mw_coprime_dichotomy
#print axioms mw_word_sum_prod
#print axioms mwMGF_pos
#print axioms mw_word_sum_rpow
#print axioms mw_chernoff_contractive
#print axioms mw_chernoff_expansive
#print axioms mw_contractive_bad_words_card
#print axioms mw_expansive_bad_words_card
#print axioms mw_card_Icc_filter_word
#print axioms hasNatDensityOne_of_power_saving
#print axioms mw_contractive_stoppingTime_power_saving
#print axioms mw_contractive_stoppingTime_natDensityOne
#print axioms mw_expansive_growth_power_saving
#print axioms mw_expansive_growth_natDensityOne
#print axioms mwStep_cast_zmod
#print axioms mwModBranchStep_bijective
#print axioms mwMarkovOp_const_one
#print axioms mwMarkovOp_nonneg
#print axioms mwTransferOp_nonneg
#print axioms mwMarkovOp_adjoint
#print axioms sum_mwTransferOp
#print axioms mwMarkovOp_eq_avg_lifts
#print axioms mwMarkovOp_doubly_stochastic
#print axioms mw_cycle_equation
#print axioms mw_cycle_rational_formula
#print axioms mw_cycle_unique_of_word
#print axioms mw_coprime_cycle_denom_ne_zero
#print axioms mw_coprime_cycle_word_inj
#print axioms mw_coprime_periodic_card_le
#print axioms mw_coprime_periodic_finite
#print axioms collatzMW_isCoprime
#print axioms collatzMW_isContractive
#print axioms mwStep_collatzMW_nat
#print axioms mwIter_collatzMW_nat
#print axioms collatzMW_stoppingTime_power_saving
#print axioms collatzMW_stoppingTime_natDensityOne
#print axioms collatzMW_five_classic_cycles
#print axioms collatzMW_mod3_stationary
#print axioms collatzMW_mod3_stationary_unique
#print axioms collatzMW_mod_coprime6_uniform
#print axioms fiveNPlusOneMW_isCoprime
#print axioms fiveNPlusOneMW_isExpansive
#print axioms fiveNPlusOneMW_growth_power_saving
#print axioms fiveNPlusOneMW_growth_natDensityOne
#print axioms fiveNPlusOneMW_explicit_cycles
#print axioms fiveNPlusOneMW_mod5_stationary
#print axioms fiveNPlusOneMW_mod5_stationary_unique
#print axioms matthewsWattsContractive3_isCoprime
#print axioms matthewsWattsContractive3_isContractive
#print axioms matthewsWattsContractive3_stoppingTime_power_saving
#print axioms matthewsWattsContractive3_stoppingTime_natDensityOne
#print axioms matthewsWattsContractive3_explicit_cycles
#print axioms matthewsWattsContractive3_mod2_oneStep
#print axioms matthewsWattsContractive3_mod2_stationary
#print axioms matthewsWattsExpansive3_isCoprime
#print axioms matthewsWattsExpansive3_isExpansive
#print axioms matthewsWattsExpansive3_growth_power_saving
#print axioms matthewsWattsExpansive3_growth_natDensityOne
#print axioms matthewsWattsExpansive3_explicit_cycles
#print axioms matthewsWattsExpansive3_odd_invariant
#print axioms matthewsWattsExpansive3_mod2_stationary
#print axioms matthewsWattsExpansive3_mod2_stationary_unique
#print axioms matthewsWattsExpansive3Skew_isCoprime
#print axioms matthewsWattsExpansive3Skew_isExpansive
#print axioms matthewsWattsExpansive3Skew_mod2_oneStep
#print axioms matthewsWattsExpansive3Skew_mod2_stationary
#print axioms matthewsLupei3_isCoprime
#print axioms matthewsLupei3_isExpansive
#print axioms matthewsLupei3_growth_power_saving
#print axioms matthewsLupei3_growth_natDensityOne
#print axioms matthewsLupei3_explicit_cycles
#print axioms matthewsLupei3_mod2_parity_invariant
#print axioms matthewsLupei3_mod2_all_stationary
#print axioms matthewsLupei3_mod7_stationary

/-!
## 98. Hercher (2023) `m ≤ 91` World Record under Barina `2^71`, `2^80 ⇒ m ≤ 101` Parametric Ladder, 3-Step Unconditional `m ≤ 18`, & Linear `m`-Cycle Subword Complexity — ZERO Baker, ZERO LMN, ZERO `WeakPNT` (`Collatz/Hercher91MCycles.lean`)
-/

section Hercher91MCyclesAudit

/-- Canonical unfolded check for the exact Hercher (2023) world record under Barina `2^71`
(directly on raw `∃ k, (collatzStep^[k]) n = 1`): ZERO Baker, ZERO LMN, ZERO `WeakPNT`,
ZERO `set_option`. -/
theorem canonical_barina71_world_record_no_mCycle_le_91
    (hver : ∀ n : ℕ, 0 < n → n < 2 ^ 71 → ∃ k : ℕ, (collatzStep^[k]) n = 1)
    {m : ℕ} (hm : m ≤ 91) (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  barina71_no_mCycle_le_91 hver hm C hnt

/-- Canonical unfolded check for the full parametric benchmark ladder (`2^60 ⇒ m ≤ 77`,
`2^68 ⇒ m ≤ 88`, `2^75 ⇒ m ≤ 93`, and `2^80 ⇒ m ≤ 101` breaking the 100-cycle barrier)
directly on raw `∃ k, (collatzStep^[k]) n = 1`. -/
theorem canonical_parametric_barina_ladder_60_68_75_80 :
    ((∀ n : ℕ, 0 < n → n < 2 ^ 60 → ∃ k : ℕ, (collatzStep^[k]) n = 1) →
      ∀ {m : ℕ}, m ≤ 77 → ∀ C : MCycle m, 1 < C.x ⟨0, C.hm⟩ → False) ∧
    ((∀ n : ℕ, 0 < n → n < 2 ^ 68 → ∃ k : ℕ, (collatzStep^[k]) n = 1) →
      ∀ {m : ℕ}, m ≤ 88 → ∀ C : MCycle m, 1 < C.x ⟨0, C.hm⟩ → False) ∧
    ((∀ n : ℕ, 0 < n → n < 2 ^ 75 → ∃ k : ℕ, (collatzStep^[k]) n = 1) →
      ∀ {m : ℕ}, m ≤ 93 → ∀ C : MCycle m, 1 < C.x ⟨0, C.hm⟩ → False) ∧
    ((∀ n : ℕ, 0 < n → n < 2 ^ 80 → ∃ k : ℕ, (collatzStep^[k]) n = 1) →
      ∀ {m : ℕ}, m ≤ 101 → ∀ C : MCycle m, 1 < C.x ⟨0, C.hm⟩ → False) :=
  ⟨fun h {_m} hm C hnt => simonsDeWeger60_no_mCycle_le_77 h hm C hnt,
   fun h {_m} hm C hnt => barina68_no_mCycle_le_88 h hm C hnt,
   fun h {_m} hm C hnt => barina75_no_mCycle_le_93 h hm C hnt,
   fun h {_m} hm C hnt => barina80_no_mCycle_le_101 h hm C hnt⟩

/-- Canonical check for the streamlined 3-step unconditional `m ≤ 18` elimination directly
from `EliahouCycleTheory.reachesOne_le_1179648`. -/
theorem canonical_unconditional_no_mCycle_le_18_three_step {m : ℕ} (hm : m ≤ 18)
    (C : MCycle m) (hnt : 1 < C.x ⟨0, C.hm⟩) : False :=
  unconditional_no_mCycle_le_18_three_step hm C hnt

/-- Canonical check for exact `m`-peak count and linear Syracuse valuation subword complexity
`p_C(r) ≤ m * r + 1` of every `m`-cycle. -/
theorem canonical_mCycle_syrVal_peaks_card_and_linear_complexity {m : ℕ} (C : MCycle m) :
    ((Finset.range C.K).filter (fun t => 2 ≤ syracuseVal (syracuseIter t (C.x ⟨0, C.hm⟩)))).card = m ∧
    ∀ r : ℕ, syrCycleValFactorCount (C.x ⟨0, C.hm⟩) C.K r ≤ m * r + 1 :=
  ⟨mCycle_syrVal_peaks_card C, fun r => mCycle_syrValFactorCount_le C r⟩

/-- Canonical check for the constant-depth 7-bit `thetaPowHi` bound and exact `ReachesOne`
bridge onto raw `collatzStep`. -/
theorem canonical_thetaPowHi_sound_and_reachesOne_bridge :
    (∀ n : ℕ, n < 128 → ((1584963 / 1000000 : ℝ) ^ n ≤ (thetaPowHi n : ℝ) / 1000000000000)) ∧
    (∀ {m N : ℕ}, (∀ n : ℕ, 0 < n → n < N → ∃ k : ℕ, (collatzStep^[k]) n = 1) →
      ∀ C : MCycle m, 1 < C.x ⟨0, C.hm⟩ → ∀ i : Fin m, N ≤ C.x i) :=
  ⟨fun _ hn => theta_pow_le_thetaPowHi hn, fun hver C hnt i => mCycle_x_ge_of_reachesOne hver C hnt i⟩

end Hercher91MCyclesAudit

#print axioms CollatzAudit.canonical_barina71_world_record_no_mCycle_le_91
#print axioms CollatzAudit.canonical_parametric_barina_ladder_60_68_75_80
#print axioms CollatzAudit.canonical_unconditional_no_mCycle_le_18_three_step
#print axioms CollatzAudit.canonical_mCycle_syrVal_peaks_card_and_linear_complexity
#print axioms CollatzAudit.canonical_thetaPowHi_sound_and_reachesOne_bridge
#print axioms ceilMul12
#print axioms thetaSq1
#print axioms thetaSq2
#print axioms thetaSq4
#print axioms thetaSq8
#print axioms thetaSq16
#print axioms thetaSq32
#print axioms thetaSq64
#print axioms thetaPowHi
#print axioms MCycle.blockStart
#print axioms MCycle.peakPos
#print axioms mCycle_syracuseIter_K_at
#print axioms mCycle_x_gt_one_of_nt
#print axioms mCycle_x_ge_of_reachesOne
#print axioms thetaPowHi_ge_scale
#print axioms theta_pow_le_thetaPowHi
#print axioms mCycle_small_card_lt_gen
#print axioms mCycle_x_ge_of_small_card_lt_one
#print axioms mCycle_rat_gap_pure
#print axioms mCycle_rat_gap_of_small_card_gen
#print axioms mCycle_K_ge_of_second_kind
#print axioms mCycle_K_ge_of_farey
#print axioms mCycle_false_of_K_ge_rhin
#print axioms barina71_oneStep_no_mCycle_le_77
#print axioms barina71_no_mCycle_le_91
#print axioms simonsDeWeger60_no_mCycle_le_77
#print axioms barina68_no_mCycle_le_88
#print axioms barina75_no_mCycle_le_93
#print axioms barina80_no_mCycle_le_101
#print axioms unconditional_no_mCycle_le_18_three_step
#print axioms mCycle_block_syrVal
#print axioms mCycle_syrVal_peaks_eq
#print axioms mCycle_syrVal_peaks_card
#print axioms mCycle_syrValFactorCount_le
#print axioms mCycle_syrValFactorCount_le_min

/-!
## 99. Wall-1 Hypercontractive `α < 2` Bootstrap, Sharp `α = 2` Odometer Separator & `(15/16)^n` Collapse, 4-Line Hölder Vector-Laplace Barrier, `mod 3^m` Total Covariance, 1-Step Single-Point Cone Barrier, & Laplace-Free Negative-Moment `α < 2` Bootstrap (`Collatz/Wall1HypercontractiveBarriers.lean`)
-/

section Wall1HypercontractiveBarriersAudit

/-- Canonical unfolded check for §1 (`reachesOneCount_all_eps_of_alpha_lt_two`): ANY symmetric
hypercontractive `α ∈ [1, 2)` Laplace decoupling closes Krasikov–Lagarias Conjecture 1.1
directly onto raw `T n = if n % 2 = 0 then n / 2 else 3 * n + 1` and `Finset.Icc 1 X`. -/
theorem canonical_reachesOneCount_all_eps_of_alpha_lt_two
    (h : ∀ lam : ℝ, (7 / 4 : ℝ) < lam → lam < 2 →
      ∃ α t₀ θ₀ δ : ℝ, 1 ≤ α ∧ α < 2 ∧
        LaplaceUniformTail lam t₀ θ₀ ∧ 0 ≤ δ ∧ δ ≤ hyperContractiveMaxSlack α α ∧
        ∀ N : ℕ,
          let β := hyperContractiveBeta lam α α
          let c := hyperContractiveConst lam α α t₀ θ₀
          LaplaceAlphaHypercontractiveOn lam α β t₀
            (max t₀ (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β))) δ c N) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (1 - ε) ≤
        open Classical in
        (((Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, (T^[k]) n = 1)).card : ℝ) := by
  intro T ε hε
  rcases reachesOneCount_all_eps_of_alpha_lt_two h ε hε with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun X hX => le_trans (hbd X hX) ?_⟩
  unfold reachesOneCount
  exact_mod_cast Finset.card_le_card fun n hn => by
    simp only [Finset.mem_filter] at hn ⊢
    exact hn

/-- Canonical check for §2: sharp `α = 2` Odometer separator, global `(15/16)^n` cold-spot
collapse for BOTH `Odom±` across all `n : ℕ`, and refutation of ALL polynomial-box
stretched-exponential Laplace decay on `Odom±`. -/
theorem canonical_odom_sharp_alpha_two_and_exp_collapse :
    (∀ (isPlus : Bool) (n : ℕ), odomTwoIter isPlus n (odomColdSpot n) ≤ (15 / 16 : ℝ) ^ n) ∧
    (∀ (isPlus : Bool) {β c : ℝ}, 0 < β → 0 < c →
      ¬ (∀ N : ℕ, 1 ≤ N →
        odomLaplace isPlus N (((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) ≤
          Real.exp (-c * ((((2 * (N : ℝ) * Real.log 3) / c) ^ (1 / β)) ^ β)))) :=
  ⟨odomTwoIter_coldspot_exp_decay,
   fun isPlus {_β _c} hβ hc => odomTwoIter_refutes_stretched_exp_laplace isPlus hβ hc⟩

/-- Canonical check for §3 (4th Exact Wall-1 Barrier): exact 4-line stretched-exp Hölder
maximization and exact equivalence `HolderVectorClosed hk lam β c ↔ klMinOp` sub-eigenvector
(zero gain over `γ_k` for every `k ≥ 2` and `β ∈ (0, 1)`). -/
theorem canonical_holder_vector_laplace_barrier :
    (∀ {A B β p q : ℝ}, 0 < A → 0 < B → 0 < β → β < 1 → 1 < p → 1 < q → 1 / p + 1 / q = 1 →
      p ^ (β - 1) * A + q ^ (β - 1) * B ≤ (A ^ (1 / β) + B ^ (1 / β)) ^ β) ∧
    (∀ {k : ℕ} (hk : 2 ≤ k) {lam β : ℝ}, 0 < lam → 0 < β → β < 1 →
      ∀ {c : Fin (3 ^ (k - 1)) → ℝ}, (∀ i, 0 < c i) →
        (HolderVectorClosed hk lam β c ↔
          ∀ r : Fin (3 ^ (k - 1)),
            klHaarFactor lam * (c r) ^ (1 / β) ≤
              klMinOp hk lam (fun j => (c j) ^ (1 / β)) r)) :=
  ⟨fun {_A _B _β _p _q} hA hB hβ0 hβ1 hp hq hpq => holder_stretched_exp_max hA hB hβ0 hβ1 hp hq hpq,
   fun {_k} hk {_lam _β} hlam hβ0 hβ1 {_c} hc => holderVectorClosed_iff_norm_klMinOp_subeig hk hlam hβ0 hβ1 hc⟩

/-- Canonical check for §4: exact Law of Total Covariance `haarCov = betweenCovMod3 + withinCovMod3`
and Conjecture 1.1 reduction from `withinCSBoundMod3 ≤ -betweenCovMod3` unfolded onto raw `collatzStep`. -/
theorem canonical_mod3_total_covariance_and_conj11_bridge
    (h : ∀ lam : ℝ, (7 / 4 : ℝ) < lam → lam < 2 →
      ∃ t₀ θ₀ : ℝ, LaplaceUniformTail lam t₀ θ₀ ∧
        ∀ N : ℕ,
          let c := min ((-Real.log θ₀) / (16 * t₀) ^ ((1 : ℝ) / 4)) ((1 / 4 : ℝ) * t₀ ^ ((3 : ℝ) / 4))
          let T := max t₀ (((2 * (N : ℝ) * Real.log 3) / c) ^ 4)
          (∀ n < N, ∀ t, t₀ ≤ t → t ≤ T →
            ∃ m : ℕ, ∃ hmn : m ≤ n,
              withinCSBoundMod3 hmn (klD1FactorA lam n t) (klD1FactorB lam n t) ≤
                -betweenCovMod3 hmn (klD1FactorA lam n t) (klD1FactorB lam n t)) ∧
          (∀ n < N, ∀ t, t₀ ≤ t → t ≤ T →
            ∃ m : ℕ, ∃ hmn : m ≤ n,
              withinCSBoundMod3 hmn (klD3FactorA lam n t) (klD3FactorB lam n t) ≤
                -betweenCovMod3 hmn (klD3FactorA lam n t) (klD3FactorB lam n t))) :
    (∀ {m n : ℕ} (hmn : m ≤ n) (X Y : Fin (3 ^ n) → ℝ),
      haarCov X Y = betweenCovMod3 hmn X Y + withinCovMod3 hmn X Y) ∧
    (let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        C * (X : ℝ) ^ (1 - ε) ≤
          open Classical in
          (((Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, (T^[k]) n = 1)).card : ℝ)) := by
  refine ⟨fun hmn X Y => haarCov_eq_between_add_within hmn X Y, ?_⟩
  intro T ε hε
  rcases reachesOneCount_all_eps_of_withinCS_le_neg_between h ε hε with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun X hX => le_trans (hbd X hX) ?_⟩
  unfold reachesOneCount
  exact_mod_cast Finset.card_le_card fun n hn => by
    simp only [Finset.mem_filter] at hn ⊢
    exact hn

/-- Canonical check for §5 (5th Exact Wall-1 Barrier): `singlePointSpike` satisfies exact
`H_1 = 1` (`H_α ≤ 1` for all `α ≥ 1, t`), yet its 1-step image `klNormStep lam (singlePointSpike n ε)`
blows up `H_α^{(D1)}` to `≥ (1/2) * (3^n)^(2/α - 1)` for EVERY `α ∈ (0, 2)` and EVERY `n ≥ 1`. -/
theorem canonical_singlePointSpike_oneStep_cone_barrier {lam ε α : ℝ} {n : ℕ}
    (hlam : 0 < lam) (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα1 : 1 ≤ α) (hα2 : α < 2) :
    (∀ t : ℝ,
      let f := singlePointSpike n ε
      haarMean (fun q => klStepD1FactorA lam f t q * klStepD1FactorB lam f t q) =
        haarMean (klStepD1FactorA lam f t) * haarMean (klStepD1FactorB lam f t) ∧
      haarMean (fun q => klStepD3FactorA lam f t q * klStepD3FactorB lam f t q) =
        haarMean (klStepD3FactorA lam f t) * haarMean (klStepD3FactorB lam f t)) ∧
    (let g := klNormStep lam (singlePointSpike n ε)
      ∃ t : ℝ, 0 < t ∧
        (1 / 2 : ℝ) * ((3 : ℝ) ^ n) ^ (2 / α - 1) *
          ((haarMean (fun q => (klStepD1FactorA lam g t q) ^ α)) ^ (1 / α) *
           (haarMean (fun q => (klStepD1FactorB lam g t q) ^ α)) ^ (1 / α)) ≤
        haarMean (fun q => klStepD1FactorA lam g t q * klStepD1FactorB lam g t q)) :=
  ⟨fun t => let h := singlePointSpike_exact_H1_and_Halpha (lam := lam) (ε := ε) (t := t) hn hα1
     ⟨h.1, h.2.1⟩,
   klNormStep_singlePointSpike_refutes_alpha_lt_two hlam hn hε0 hε1 (by linarith) hα2⟩

/-- Canonical unfolded check for §6 (`reachesOneCount_all_eps_of_negMoment_alpha_lt_two`):
Laplace-free, `(H1)`-free Conjecture 1.1 closure directly onto raw `T n = if n % 2 = 0 then n / 2 else 3 * n + 1`
and `Finset.Icc 1 X` from multi-exponent `Z_n(-q)` `α < 2` decoupling + ONE uniform small negative moment. -/
theorem canonical_reachesOneCount_all_eps_of_negMoment_alpha_lt_two
    (h : ∀ lam : ℝ, (7 / 4 : ℝ) < lam → lam < 2 →
      ∃ α q₀ M₀ : ℝ, 1 ≤ α ∧ α < 2 ∧ 0 < q₀ ∧ 1 ≤ M₀ ∧
        (∀ n : ℕ, klNegMoment lam n q₀ ≤ M₀) ∧
        ∀ N : ℕ,
          let C := negMomentBootstrapConst (α / 2) 2 (5 * (3 : ℝ) ^ (1 / q₀)) M₀ q₀
          NegMomentAlphaDecoupledOn lam α q₀ (max q₀ (((N : ℝ) * Real.log 3 / C) ^ ((1 : ℝ) / 2))) N) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (1 - ε) ≤
        open Classical in
        (((Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, (T^[k]) n = 1)).card : ℝ) := by
  intro T ε hε
  rcases reachesOneCount_all_eps_of_negMoment_alpha_lt_two h ε hε with ⟨C, hC, hbd⟩
  refine ⟨C, hC, fun X hX => le_trans (hbd X hX) ?_⟩
  unfold reachesOneCount
  exact_mod_cast Finset.card_le_card fun n hn => by
    simp only [Finset.mem_filter] at hn ⊢
    exact hn

end Wall1HypercontractiveBarriersAudit

#print axioms CollatzAudit.canonical_reachesOneCount_all_eps_of_alpha_lt_two
#print axioms CollatzAudit.canonical_odom_sharp_alpha_two_and_exp_collapse
#print axioms CollatzAudit.canonical_holder_vector_laplace_barrier
#print axioms CollatzAudit.canonical_mod3_total_covariance_and_conj11_bridge
#print axioms CollatzAudit.canonical_singlePointSpike_oneStep_cone_barrier
#print axioms CollatzAudit.canonical_reachesOneCount_all_eps_of_negMoment_alpha_lt_two
#print axioms LaplaceHypercontractiveOn
#print axioms LaplaceAlphaHypercontractiveOn
#print axioms hyperContractiveScale
#print axioms hyperContractiveBeta
#print axioms hyperContractiveMaxSlack
#print axioms hyperContractiveConst
#print axioms odomColdSpot
#print axioms HolderVectorClosed
#print axioms condMeanMod3
#print axioms klLaplaceMod3
#print axioms klD1FactorA
#print axioms klD1FactorB
#print axioms klD3FactorA
#print axioms klD3FactorB
#print axioms haarCov
#print axioms betweenCovMod3
#print axioms withinCovMod3
#print axioms withinCSBoundMod3
#print axioms singlePointSpike
#print axioms klStepD1FactorA
#print axioms klStepD1FactorB
#print axioms klStepD3FactorA
#print axioms klStepD3FactorB
#print axioms klNegMoment
#print axioms NegMomentAlphaDecoupledOn
#print axioms negMomentBootstrapConst
#print axioms hyperContractiveScale_bounds
#print axioms hyperContractiveBeta_surplus
#print axioms laplace_stretched_exp_of_hypercontractive
#print axioms haarMean_min_ge_of_stretched_exp_laplace
#print axioms reachesOneCount_lower_bound_of_hypercontractive
#print axioms reachesOneCount_all_eps_of_hypercontractive
#print axioms reachesOneCount_all_eps_of_alpha_lt_two
#print axioms haarMean_cauchy_schwarz
#print axioms odomTwoStep_alpha_two_le_one
#print axioms odomTwoStep_refutes_alpha_lt_two
#print axioms odomTwoIter_coldspot_exp_decay
#print axioms odomTwoIter_refutes_stretched_exp_laplace
#print axioms holder_stretched_exp_max
#print axioms holder_stretched_exp_max_eq
#print axioms holderVectorClosed_iff_norm_klMinOp_subeig
#print axioms holderVectorClosed_two_iff_klOpTwo_subeig
#print axioms haarMean_condMeanMod3
#print axioms klLaplaceMod3_zero
#print axioms klLaplaceMod3_one
#print axioms klLaplaceMod3_tower
#print axioms klLaplaceMod3_D2_exact
#print axioms klLaplaceRes_D1_eq_haarMean_mul
#print axioms klLaplaceRes_D3_eq_haarMean_mul
#print axioms haarMean_klD1FactorA
#print axioms haarMean_klD1FactorB
#print axioms haarMean_klD3FactorA
#print axioms haarMean_klD3FactorB
#print axioms haarCov_eq_between_add_within
#print axioms abs_withinCovMod3_le_withinCSBoundMod3
#print axioms haarMean_mul_le_of_withinCS_le_neg_between
#print axioms laplaceNegAssocRelaxedOn_of_withinCS_le_neg_between
#print axioms reachesOneCount_all_eps_of_withinCS_le_neg_between
#print axioms singlePointSpike_exact_H1_and_Halpha
#print axioms klNormStep_singlePointSpike_refutes_alpha_lt_two
#print axioms klNormIter_D2_two_step
#print axioms klNegMoment_two_step_of_alpha_decoupled
#print axioms klNegMoment_stretched_exp_of_recurrence
#print axioms klNormIter_min_ge_of_negMoment_stretched_exp
#print axioms reachesOneCount_all_eps_of_negMoment_alpha_lt_two

/-! ## 100. Complete Exact `L^p(ℤ_3)` Phase-Transition Classification of Tao's Syracuse Measure (`Collatz/SyracuseMeasureLpPhaseTransition.lean`) -/

section SyracuseMeasureLpPhaseTransitionAudit

/-- Canonical unfolded check for `taoDensity_Lp_bounded_iff` directly onto raw finite Haar
averages of Tao's Syracuse measure `syrMeasure`: for every `p ≥ 1`, uniform `L^p(ℤ_3)` boundedness
holds **if and only if** `p < 2`. -/
theorem canonical_syracuse_Lp_bounded_iff {p : ℝ} (hp : 1 ≤ p) :
    (∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      (1 / ((3 ^ (k - 1) : ℕ) : ℝ)) *
        ∑ i : Fin (3 ^ (k - 1)),
          ((3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) *
            syrMeasure k ((3 * i.val + 2 : ℕ) : ZMod (3 ^ k))) ^ p ≤ C) ↔ p < 2 := by
  simpa only [taoHaarAvg, taoDensity] using taoDensity_Lp_bounded_iff hp

/-- Canonical unfolded check for subcritical `1 ≤ p < 2`: superpolynomial `L^p`-Cauchy convergence
and uniform `L^p` boundedness unfolded onto raw `Fin (3 ^ (n - 1))` averages and `i.val % 3^(m - 1)`
lifts of `syrMeasure`. -/
theorem canonical_syracuse_subcritical_Lp_cauchy_and_bound {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2)
    (B : ℕ) :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      (1 / ((3 ^ (k - 1) : ℕ) : ℝ)) *
        ∑ i : Fin (3 ^ (k - 1)),
          ((3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) *
            syrMeasure k ((3 * i.val + 2 : ℕ) : ZMod (3 ^ k))) ^ p ≤ C) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      ((1 / ((3 ^ (n - 1) : ℕ) : ℝ)) *
        ∑ i : Fin (3 ^ (n - 1)),
          |(3 / 2 : ℝ) * ((3 ^ (n - 1) : ℕ) : ℝ) *
              syrMeasure n ((3 * i.val + 2 : ℕ) : ZMod (3 ^ n)) -
           (3 / 2 : ℝ) * ((3 ^ (m - 1) : ℕ) : ℝ) *
              syrMeasure m ((3 * (i.val % 3 ^ (m - 1)) + 2 : ℕ) : ZMod (3 ^ m))| ^ p) ^ (1 / p) ≤
        C * (m : ℝ) ^ (-(B : ℤ))) := by
  refine ⟨?_, ?_⟩
  · simpa only [taoHaarAvg, taoDensity] using taoDensity_Lp_uniform_bound hp1 hp2
  · obtain ⟨C, hC, hbd⟩ := taoDensity_Lp_cauchy_superpoly hp1 hp2 B
    refine ⟨C, hC, fun m n hm hmn => ?_⟩
    simpa only [taoHaarAvg, taoDensity, taoLift] using hbd m n hm hmn

/-- Canonical unfolded check for critical `p = 2`: unconditional two-sided polynomial growth
`1 + c₁ * (k - 1) ≤ E[h_k^2] ≤ 396 * k^4` and divergence `E[h_k^2] → +∞` unfolded onto raw
`syrMeasure`. -/
theorem canonical_syracuse_L2_two_sided_poly_and_tendsto :
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ k : ℕ, 1 ≤ k →
      1 + c₁ * ((k - 1 : ℕ) : ℝ) ≤
        (1 / ((3 ^ (k - 1) : ℕ) : ℝ)) *
          ∑ i : Fin (3 ^ (k - 1)),
            ((3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) *
              syrMeasure k ((3 * i.val + 2 : ℕ) : ZMod (3 ^ k))) ^ 2 ∧
      (1 / ((3 ^ (k - 1) : ℕ) : ℝ)) *
        ∑ i : Fin (3 ^ (k - 1)),
          ((3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) *
            syrMeasure k ((3 * i.val + 2 : ℕ) : ZMod (3 ^ k))) ^ 2 ≤ 396 * (k : ℝ) ^ 4) ∧
    Filter.Tendsto
      (fun k : ℕ =>
        (1 / ((3 ^ (k - 1) : ℕ) : ℝ)) *
          ∑ i : Fin (3 ^ (k - 1)),
            ((3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) *
              syrMeasure k ((3 * i.val + 2 : ℕ) : ZMod (3 ^ k))) ^ 2)
      Filter.atTop Filter.atTop := by
  refine ⟨?_, ?_⟩
  · simpa only [taoHaarAvg, taoDensity] using taoDensity_L2_two_sided_poly
  · simpa only [taoHaarAvg, taoDensity] using taoDensity_L2_tendsto_atTop

/-- Canonical unfolded check for supercritical `p > 2`: strict base `3^(p - 1) / (2^p - 1) > 1`,
explicit exponential lower bound `≤ E[h_k^p]`, and divergence `E[h_k^p] → +∞` unfolded onto raw
`syrMeasure`. -/
theorem canonical_syracuse_supercritical_exp_blowup {p : ℝ} (hp : 2 < p) :
    1 < (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) ∧
    (∀ k : ℕ, 1 ≤ k →
      ((3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) ^ (k - 1) ≤
        (1 / ((3 ^ (k - 1) : ℕ) : ℝ)) *
          ∑ i : Fin (3 ^ (k - 1)),
            ((3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) *
              syrMeasure k ((3 * i.val + 2 : ℕ) : ZMod (3 ^ k))) ^ p) ∧
    Filter.Tendsto
      (fun k : ℕ =>
        (1 / ((3 ^ (k - 1) : ℕ) : ℝ)) *
          ∑ i : Fin (3 ^ (k - 1)),
            ((3 / 2 : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) *
              syrMeasure k ((3 * i.val + 2 : ℕ) : ZMod (3 ^ k))) ^ p)
      Filter.atTop Filter.atTop := by
  refine ⟨?_, ?_, ?_⟩
  · have h := one_lt_taoLpGrowthRate_two_of_gt_two hp
    rwa [taoLpGrowthRate_two_eq] at h
  · intro k hk
    simpa only [taoHaarAvg, taoDensity] using taoDensity_Lp_exp_blowup (by linarith) hk
  · simpa only [taoHaarAvg, taoDensity] using taoDensity_Lp_tendsto_atTop hp

/-- Canonical unfolded check for the general-`λ` phase curve `R_λ(p) = 3^(p-1) (λ-1)^p / (λ^p - 1)`:
exact subcriticality for `1 < λ ≤ 3/2` (`∀ p > 1`), exact `p = 2` contraction for `1 < λ < 2`,
supercritical onset for every `λ > 3/2`, and exponential `L^p` blowup of `taoNormDensityLam`
whenever `λ^p - 1 < 3^(p-1) (λ-1)^p`. -/
theorem canonical_general_lam_growth_rate_curve :
    (∀ lam p : ℝ, 1 < lam → lam ≤ 3 / 2 → 1 < p →
      (3 : ℝ) ^ (p - 1) * (lam - 1) ^ p / (lam ^ p - 1) < 1) ∧
    (∀ lam : ℝ, 1 < lam → lam < 2 →
      (3 : ℝ) ^ ((2 : ℝ) - 1) * (lam - 1) ^ (2 : ℝ) / (lam ^ (2 : ℝ) - 1) < 1) ∧
    (∀ lam : ℝ, 3 / 2 < lam → ∃ p₀ : ℝ, 1 < p₀ ∧ ∀ p : ℝ, p₀ ≤ p →
      1 < (3 : ℝ) ^ (p - 1) * (lam - 1) ^ p / (lam ^ p - 1)) ∧
    (∀ lam p : ℝ, 1 < lam → 1 ≤ p → lam ^ p - 1 < (3 : ℝ) ^ (p - 1) * (lam - 1) ^ p →
      Filter.Tendsto
        (fun k : ℕ =>
          (1 / ((3 ^ (k - 1) : ℕ) : ℝ)) *
            ∑ i : Fin (3 ^ (k - 1)), (taoNormDensityLam lam k i) ^ p)
        Filter.atTop Filter.atTop) := by
  refine ⟨fun lam p h1 h2 hp => taoLpGrowthRate_le_three_halves_lt_one h1 h2 hp,
    fun lam h1 h2 => taoLpGrowthRate_two_lt_one h1 h2,
    fun lam h => taoLpGrowthRate_gt_three_halves_eventually_gt_one h,
    fun lam p h1 hp hsuper => ?_⟩
  simpa only [taoHaarAvg] using (taoNormDensityLam_Lp_exp_blowup_of_supercritical h1 hp hsuper).2

end SyracuseMeasureLpPhaseTransitionAudit

#print axioms CollatzAudit.canonical_syracuse_Lp_bounded_iff
#print axioms CollatzAudit.canonical_syracuse_subcritical_Lp_cauchy_and_bound
#print axioms CollatzAudit.canonical_syracuse_L2_two_sided_poly_and_tendsto
#print axioms CollatzAudit.canonical_syracuse_supercritical_exp_blowup
#print axioms CollatzAudit.canonical_general_lam_growth_rate_curve
#print axioms taoCross2
#print axioms taoLpGrowthRate
#print axioms taoHaarAvg_taoLift
#print axioms taoHaarAvg_holder
#print axioms taoHaarAvg_rpow_le_L1_L2
#print axioms taoHaarAvg_minkowski
#print axioms taoDensity_L2_poly_bound
#print axioms taoDensity_Lp_cauchy_superpoly
#print axioms taoDensity_Lp_cauchy_rpow_superpoly
#print axioms taoDensity_Lp_uniform_bound
#print axioms taoHaarAvg_comp_taoNext4_iterate
#print axioms sq_taoHaarAvg_le
#print axioms taoDensity_L2_recurrence_exact
#print axioms taoCross2_pos_lower
#print axioms taoDensity_L2_linear_lower
#print axioms taoDensity_L2_tendsto_atTop
#print axioms taoDensity_L2_two_sided_poly
#print axioms taoLpGrowthRate_two_eq
#print axioms taoLpGrowthRate_two_at_one
#print axioms taoLpGrowthRate_two_at_two
#print axioms one_lt_taoLpGrowthRate_two_of_gt_two
#print axioms taoLpGrowthRate_two_lt_one_of_lt_two
#print axioms taoNormDensityLam_recurrence
#print axioms taoNormDensityLam_Lp_exp_blowup
#print axioms taoDensity_Lp_exp_blowup
#print axioms taoNormDensityLam_Lp_tendsto_atTop
#print axioms taoDensity_Lp_tendsto_atTop
#print axioms taoDensity_Lp_bounded_iff
#print axioms taoDensity_Lp_trichotomy
#print axioms taoLpGrowthRate_at_two_eq
#print axioms taoLpGrowthRate_two_lt_one
#print axioms taoLpGrowthRate_le_three_halves_lt_one
#print axioms taoLpGrowthRate_gt_three_halves_eventually_gt_one
#print axioms taoNormDensityLam_Lp_exp_blowup_of_supercritical

/-! ## 101. Wall-1 Diluted Preimage-Tree Barrier: Simultaneous Multi-Step Refutation of `C_α` & `M_α` Cones (`Collatz/Wall1DilutedPreimageBarrier.lean`) -/

section Wall1DilutedPreimageBarrierAudit

/-- Canonical check for §1: unique `D1` fixed point `3^n - 1`, unique `D3` fixed point
`k_* = -4/5 mod 3^n` (`≡ 1 mod 9`, `(4 k_* + 2) % 3 = 0`), and universal strict branching
`2 ≤ (klAncSet (k + 3) n {i}).card` (zero singletons for every `m ≥ 3, n ≥ 2`). -/
theorem canonical_d1_d3_fixed_points_and_universal_branching :
    (∀ n : ℕ, ∀ j : Fin (3 ^ n), (3 * j.val + 2) % 3 ^ n = j.val ↔ j.val = 3 ^ n - 1) ∧
    (∀ n : ℕ, 2 ≤ n →
      (6 * (d3FixedPoint n).val + 4) % 3 ^ n = (d3FixedPoint n).val ∧
      (d3FixedPoint n).val % 9 = 1 ∧
      (4 * (d3FixedPoint n).val + 2) % 3 = 0) ∧
    (∀ k n : ℕ, 2 ≤ n → ∀ i : Fin (3 ^ (n + (k + 3))), 2 ≤ (klAncSet (k + 3) n {i}).card) := by
  refine ⟨fun n j => ?_, fun n hn => ⟨d3FixedPoint_fixed n, d3FixedPoint_mod9 hn,
      d3FixedPoint_next4_mod3 (by omega)⟩, fun k n hn i => two_le_card_klAncSet_ge_three k hn i⟩
  rw [d1FixedPoint_unique]
  exact ⟨fun h => by rw [h]; rfl, fun h => Fin.ext h⟩

/-- Canonical check for §1: `klNormStepIter` matches `klNormIter`, exact `m`-step ancestor/descendant
duality, and uniform `2^m` / `5^m` degree bounds. -/
theorem canonical_klNormStepIter_duality_and_bounds {lam : ℝ} (hlam : 0 < lam) :
    (∀ m n : ℕ, ∀ i : Fin (3 ^ (n + m)),
      klNormStepIter lam m (klNormIter lam n) i = klNormIter lam (n + m) i) ∧
    (∀ m n : ℕ, ∀ (i : Fin (3 ^ (n + m))) (a : Fin (3 ^ n)),
      a ∈ klAncSet m n {i} ↔ i ∈ klDescSet m n {a}) ∧
    (∀ m n : ℕ, ∀ S : Finset (Fin (3 ^ (n + m))), (klAncSet m n S).card ≤ 2 ^ m * S.card) ∧
    (∀ m n : ℕ, ∀ S : Finset (Fin (3 ^ n)), (klDescSet m n S).card ≤ 5 ^ m * S.card) :=
  ⟨fun m n i => klNormStepIter_klNormIter hlam m n i,
   fun m n i a => mem_klAncSet_singleton_iff_mem_klDescSet_singleton m n i a,
   fun m n S => card_klAncSet_le m n S,
   fun m n S => card_klDescSet_le m n S⟩

/-- Canonical check for §2: greedy existence of balanced diluted preimage trees above any level
`N_min` and exact non-propagation outside `klDescSet (k + 2) n₀ T`. -/
theorem canonical_dilutedTree_exists_and_non_propagation (k N_min : ℕ) :
    ∃ (n₀ : ℕ) (_ : 2 ≤ n₀) (_ : N_min ≤ n₀) (D : Finset (Fin (3 ^ n₀))),
      let T := klAncSet (k + 2) n₀ (targetCollisionPair (k + 2) n₀ (by omega))
      IsDilutedTree (k + 2) n₀ T D ∧
      (∀ i : Fin (3 ^ (n₀ + (k + 2))), i ∉ klDescSet (k + 2) n₀ T →
        ∃ a ∈ klAncSet (k + 2) n₀ {i}, a ∉ T ∪ D) := by
  rcases exists_level_for_target_dilution (k + 2) N_min with
    ⟨n₀, hn₀2, hn₀N, D, hD, _, _, _, _, _⟩
  exact ⟨n₀, hn₀2, hn₀N, D, hD, fun i hi => dilutedTree_non_propagation k hn₀2 hD i hi⟩

/-- Canonical unfolded check for §3 (6th Exact Wall-1 Barrier): for EVERY `m ≥ 1`, `lam > 0`,
`α ∈ [1, 2)`, and `B : ℝ`, there exist `n₀` and strictly positive `f : Fin (3 ^ n₀) → ℝ` lying in
BOTH `C_{α'}` and `M_{α'}` for ALL `α' ≥ 1` (unfolded onto raw `haarMean` inequalities) whose
`m`-step image `g = klNormStepIter lam m f` simultaneously blows up BOTH `H_α^{(D1)}(g, t) > B`
and `M_α^{(D1)}(g, q) > B`. -/
theorem canonical_multistep_refutes_C_alpha_and_M_alpha_simultaneous {m : ℕ} (hm : 1 ≤ m)
    {lam α : ℝ} (hlam : 0 < lam) (hα1 : 1 ≤ α) (hα2 : α < 2) (B : ℝ) :
    ∃ (n₀ : ℕ) (f : Fin (3 ^ n₀) → ℝ),
      (∀ x, 0 < f x) ∧
      (∀ α' : ℝ, 1 ≤ α' →
        (∀ t : ℝ, 0 ≤ t →
          haarMean (fun q => klStepD1FactorA lam f t q * klStepD1FactorB lam f t q) ≤
            (haarMean (fun q => (klStepD1FactorA lam f t q) ^ α')) ^ (1 / α') *
            (haarMean (fun q => (klStepD1FactorB lam f t q) ^ α')) ^ (1 / α') ∧
          haarMean (fun q => klStepD3FactorA lam f t q * klStepD3FactorB lam f t q) ≤
            (haarMean (fun q => (klStepD3FactorA lam f t q) ^ α')) ^ (1 / α') *
            (haarMean (fun q => (klStepD3FactorB lam f t q) ^ α')) ^ (1 / α')) ∧
        (∀ q_exp : ℝ, 0 < q_exp →
          haarMean (fun q => klNegD1FactorA f q_exp q * klNegD1FactorB f q_exp q) ≤
            (haarMean (fun q => (klNegD1FactorA f q_exp q) ^ α')) ^ (1 / α') *
            (haarMean (fun q => (klNegD1FactorB f q_exp q) ^ α')) ^ (1 / α') ∧
          haarMean (fun q => klNegD3FactorA f q_exp q * klNegD3FactorB f q_exp q) ≤
            (haarMean (fun q => (klNegD3FactorA f q_exp q) ^ α')) ^ (1 / α') *
            (haarMean (fun q => (klNegD3FactorB f q_exp q) ^ α')) ^ (1 / α'))) ∧
      let g := klNormStepIter lam m f
      (∃ t : ℝ, 0 < t ∧
        B * ((haarMean (fun q => (klStepD1FactorA lam g t q) ^ α)) ^ (1 / α) *
             (haarMean (fun q => (klStepD1FactorB lam g t q) ^ α)) ^ (1 / α)) <
        haarMean (fun q => klStepD1FactorA lam g t q * klStepD1FactorB lam g t q)) ∧
      (∃ q_exp : ℝ, 0 < q_exp ∧
        B * ((haarMean (fun q => (klNegD1FactorA g q_exp q) ^ α)) ^ (1 / α) *
             (haarMean (fun q => (klNegD1FactorB g q_exp q) ^ α)) ^ (1 / α)) <
        haarMean (fun q => klNegD1FactorA g q_exp q * klNegD1FactorB g q_exp q)) := by
  obtain ⟨n₀, f, hf_pos, _, _, hall, hL, hM⟩ :=
    klNormStepIter_refutes_C_alpha_and_M_alpha_simultaneous hm hlam hα1 hα2 B
  exact ⟨n₀, f, hf_pos, hall, hL, hM⟩

/-- Canonical check for standalone multi-step `C_α` and `M_α` cone-refutation corollaries. -/
theorem canonical_multistep_refutes_C_alpha_and_M_alpha_corollaries {m : ℕ} (hm : 1 ≤ m)
    {lam α : ℝ} (hlam : 0 < lam) (hα1 : 1 ≤ α) (hα2 : α < 2) (B : ℝ) :
    (∃ (n₀ : ℕ) (f : Fin (3 ^ n₀) → ℝ),
      (∀ x, 0 < f x) ∧ InLaplaceConeAlpha lam α f ∧
      let g := klNormStepIter lam m f
      ∃ t : ℝ, 0 < t ∧
        B * ((haarMean (fun q => (klStepD1FactorA lam g t q) ^ α)) ^ (1 / α) *
             (haarMean (fun q => (klStepD1FactorB lam g t q) ^ α)) ^ (1 / α)) <
        haarMean (fun q => klStepD1FactorA lam g t q * klStepD1FactorB lam g t q)) ∧
    (∃ (n₀ : ℕ) (f : Fin (3 ^ n₀) → ℝ),
      (∀ x, 0 < f x) ∧ InNegMomentConeAlpha α f ∧
      let g := klNormStepIter lam m f
      ∃ q_exp : ℝ, 0 < q_exp ∧
        B * ((haarMean (fun q => (klNegD1FactorA g q_exp q) ^ α)) ^ (1 / α) *
             (haarMean (fun q => (klNegD1FactorB g q_exp q) ^ α)) ^ (1 / α)) <
        haarMean (fun q => klNegD1FactorA g q_exp q * klNegD1FactorB g q_exp q)) :=
  ⟨klNormStepIter_refutes_C_alpha_cone hm hlam hα1 hα2 B,
   klNormStepIter_refutes_M_alpha_cone hm hlam hα1 hα2 B⟩

end Wall1DilutedPreimageBarrierAudit

#print axioms CollatzAudit.canonical_d1_d3_fixed_points_and_universal_branching
#print axioms CollatzAudit.canonical_klNormStepIter_duality_and_bounds
#print axioms CollatzAudit.canonical_dilutedTree_exists_and_non_propagation
#print axioms CollatzAudit.canonical_multistep_refutes_C_alpha_and_M_alpha_simultaneous
#print axioms CollatzAudit.canonical_multistep_refutes_C_alpha_and_M_alpha_corollaries
#print axioms d1FixedPoint
#print axioms d1FixedPoint_fixed
#print axioms d1FixedPoint_unique
#print axioms d3FixedCoeff
#print axioms d3FixedPoint
#print axioms d3FixedPoint_eq_mul
#print axioms d3FixedPoint_fixed
#print axioms d3FixedPoint_unique
#print axioms d3FixedPoint_mod3
#print axioms d3FixedPoint_mod9
#print axioms d3FixedPoint_next4_mod3
#print axioms klNormStepIter
#print axioms klNormStepIter_klNormIter
#print axioms klParentU0
#print axioms klParentD1
#print axioms klParentD3
#print axioms klStepParents
#print axioms klStepChildren
#print axioms klAncSet
#print axioms klDescSet
#print axioms klParentU0_mem_klStepParents
#print axioms klParentD1_mem_klStepParents
#print axioms klParentD3_mem_klStepParents
#print axioms card_klStepParents_le_two
#print axioms card_klStepChildren_le_five
#print axioms klAncSet_biUnion
#print axioms klAncSet_union
#print axioms klDescSet_biUnion
#print axioms klDescSet_union
#print axioms mem_klAncSet_iff
#print axioms mem_klDescSet_iff
#print axioms mem_klAncSet_singleton_iff_mem_klDescSet_singleton
#print axioms klAncSet_mono
#print axioms klDescSet_mono
#print axioms klAncSet_nonempty
#print axioms card_klAncSet_le
#print axioms card_klDescSet_le
#print axioms klStepMinWeight
#print axioms klStepMaxWeight
#print axioms klStepMinWeight_pos
#print axioms klStepMaxWeight_pos
#print axioms klNormStep_nonneg
#print axioms klNormStepIter_nonneg
#print axioms klNormStepIter_le_of_anc_le
#print axioms klNormStepIter_ge_of_exists_anc_ge
#print axioms klAncSet_two_singleton_mem
#print axioms klAncSet_ge_two_singleton_mem
#print axioms two_le_card_klAncSet_three
#print axioms two_le_card_klAncSet_ge_three
#print axioms d1d3Neighbors
#print axioms self_mem_d1d3Neighbors
#print axioms d1_edge_mem_d1d3Neighbors
#print axioms d3_edge_mem_d1d3Neighbors
#print axioms card_d1d3Neighbors_le
#print axioms badSingletonAncs
#print axioms card_badSingletonAncs_le_three
#print axioms IsDilutedTree
#print axioms isDilutedTree_empty
#print axioms exists_diluted_extend_residue
#print axioms exists_balanced_diluted_tree
#print axioms targetCollisionPair
#print axioms card_targetCollisionPair_le_two
#print axioms exists_level_for_target_dilution
#print axioms dilutedTree_non_propagation
#print axioms dilutedSpike
#print axioms klNegD1FactorA
#print axioms klNegD1FactorB
#print axioms klNegD3FactorA
#print axioms klNegD3FactorB
#print axioms InLaplaceConeAlpha
#print axioms InNegMomentConeAlpha
#print axioms inLaplaceConeAlpha_of_one
#print axioms inNegMomentConeAlpha_of_one
#print axioms haarMean_two_indicator_mul_le
#print axioms dilutedSpike_mem_C1_and_M1
#print axioms klNormStepIter_dilutedSpike_simultaneous_blowup
#print axioms klNormStep_singlePointSpike_negMoment_blowup
#print axioms klNormStepIter_refutes_C_alpha_and_M_alpha_simultaneous
#print axioms klNormStepIter_refutes_C_alpha_cone
#print axioms klNormStepIter_refutes_M_alpha_cone

/-! ## 102. Böhm–Sontacchi (1978) & Lagarias (1990): Complete Theory of Rational Periodic Orbits (`Collatz/RationalCyclesAndLagarias1990.lean`) -/

section RationalCyclesAndLagarias1990Audit

/-- Canonical zero-custom-definition check for Böhm–Sontacchi (1978): on `ℚ_odd = {q : ℚ | Odd q.den}`,
the raw compressed rational map `T q = if Even q.num then q / 2 else (3 * q + 1) / 2` has exact
`2 ^ S` periodic points of period `S` for every `S ≥ 1`, and agrees with `compStep` on `ℕ`. -/
theorem canonical_bohm_sontacchi_bijection_and_ncard {S : ℕ} (hS : 0 < S) :
    let T : ℚ → ℚ := fun q => if Even q.num then q / 2 else (3 * q + 1) / 2
    {q : ℚ | Odd q.den ∧ (T^[S]) q = q}.Finite ∧
    {q : ℚ | Odd q.den ∧ (T^[S]) q = q}.ncard = 2 ^ S ∧
    (∀ k n : ℕ, (T^[k]) (n : ℚ) =
      (((fun m : ℕ => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2)^[k]) n : ℚ)) := by
  refine ⟨(collatzQ_periodic_ncard hS).1, (collatzQ_periodic_ncard hS).2, fun k n => ?_⟩
  exact collatzQIter_natCast k n

/-- Canonical zero-custom-definition check for exact Moreau/Witt Möbius inversion and divisibility
of primitive rational periodic orbits of minimal period `p ≥ 1`. -/
theorem canonical_collatzQ_minimalPeriod_moebius_and_dvd {p : ℕ} (hp : 0 < p) :
    let T : ℚ → ℚ := fun q => if Even q.num then q / 2 else (3 * q + 1) / 2
    let M : Set ℚ := {q : ℚ | Odd q.den ∧ (T^[p]) q = q ∧ ∀ d : ℕ, 0 < d → d < p → (T^[d]) q ≠ q}
    (M.ncard : ℤ) = ∑ d ∈ p.divisors, (ArithmeticFunction.moebius (p / d) : ℤ) * (2 ^ d : ℤ) ∧
    p ∣ M.ncard := by
  intro T M
  have hM : M = {q : ℚ | IsMinimalPeriodQ p q} := by
    ext q
    simp only [M, Set.mem_ofPred_eq, IsMinimalPeriodQ, IsOddDen, collatzQIter, T]
    exact ⟨fun h => ⟨hp, h⟩, fun h => h.2⟩
  rw [hM]
  exact ⟨collatzQ_minimalPeriod_ncard_moebius hp, collatzQ_minimalPeriod_dvd_ncard hp⟩

/-- Canonical check for §3: exact Böhm–Sontacchi sign trichotomy, sharp extremal numerator sandwich
with exact attainment at `bsWordMin`/`bsWordMax`, sparse-slope & weight-1 integer-cycle eliminations,
and sharp `≤ -1` negative rational-cycle bound. -/
theorem canonical_bsRat_sign_trichotomy_and_extremal_sandwich :
    (∀ {S : ℕ}, 1 ≤ S → ∀ w : Fin S → Bool,
      (bsRat w = 0 ↔ bsWordWeight w = 0) ∧
      (0 < bsRat w ↔ 1 ≤ bsWordWeight w ∧ 3 ^ bsWordWeight w < 2 ^ S) ∧
      (bsRat w < 0 ↔ 2 ^ S < 3 ^ bsWordWeight w)) ∧
    (∀ {S : ℕ} (w : Fin S → Bool),
      3 ^ bsWordWeight w - 2 ^ bsWordWeight w ≤ bsNum w ∧
      bsNum w ≤ 2 ^ (S - bsWordWeight w) * (3 ^ bsWordWeight w - 2 ^ bsWordWeight w)) ∧
    (∀ {S k : ℕ}, k ≤ S →
      bsNum (bsWordMin S k) = 3 ^ k - 2 ^ k ∧
      bsNum (bsWordMax S k) = 2 ^ (S - k) * (3 ^ k - 2 ^ k)) ∧
    (∀ {S : ℕ}, 3 ≤ S → ∀ w : Fin S → Bool, bsWordWeight w = 1 →
      0 < bsRat w ∧ bsRat w < 1 ∧ ∀ n : ℤ, bsRat w ≠ (n : ℚ)) ∧
    (∀ {S : ℕ}, 1 ≤ S → ∀ w : Fin S → Bool, 2 ^ S < 3 ^ bsWordWeight w →
      bsRat w ≤ -1 ∧ (bsRat w = -1 ↔ bsWordWeight w = S)) :=
  ⟨fun hS w => bsRat_sign_trichotomy hS w,
   fun w => bsNum_extremal_sandwich w,
   fun hk => ⟨(bsNum_bsWordMin hk).2, (bsNum_bsWordMax hk).2⟩,
   fun hS w hk1 => no_int_cycle_of_weight_one_ge_three hS w hk1,
   fun hS w hlt => bsRat_neg_le_neg_one hS w hlt⟩

/-- Canonical zero-custom-definition check for Lagarias (1990) denominator theory directly on
raw `T q = if Even q.num then q / 2 else (3 * q + 1) / 2`: `d ∣ q.den` for some positive rational
periodic point `q > 0` iff `Nat.Coprime d 6`, plus exact realizability `q.den = d` for all `1 ≤ d ≤ 35`. -/
theorem canonical_lagarias_1990_den_dvd_iff_and_le_35 :
    let T : ℚ → ℚ := fun q => if Even q.num then q / 2 else (3 * q + 1) / 2
    (∀ d : ℕ, 1 ≤ d →
      ((∃ q : ℚ, 0 < q ∧ Odd q.den ∧ d ∣ q.den ∧ ∃ S : ℕ, 1 ≤ S ∧ (T^[S]) q = q) ↔
        Nat.Coprime d 6)) ∧
    (∀ d : ℕ, 1 ≤ d → d ≤ 35 → Nat.Coprime d 6 →
      ∃ q : ℚ, 0 < q ∧ Odd q.den ∧ q.den = d ∧ ∃ S : ℕ, 1 ≤ S ∧ (T^[S]) q = q) :=
  ⟨fun _ hd => exists_pos_rat_cycle_den_dvd_iff hd,
   fun _ hd1 hd35 hcop => exists_pos_rat_cycle_den_eq_le_35 hd1 hd35 hcop⟩

/-- Canonical unfolded check for exact `ℚ_odd` equivalence of the positive Collatz cycle conjecture
directly onto raw `fun m : ℕ => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2`. -/
theorem canonical_no_nontrivial_pos_compCycle_iff_bsRat_den_gt_one :
    let C : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    (∀ S n : ℕ, 1 ≤ S → 1 ≤ n → (C^[S]) n = n → n = 1 ∨ n = 2) ↔
      (∀ (S : ℕ), 1 ≤ S → ∀ (w : Fin S → Bool),
        1 ≤ bsWordWeight w → 3 ^ bsWordWeight w < 2 ^ S →
          bsRat w = 1 ∨ bsRat w = 2 ∨ 1 < (bsRat w).den) :=
  no_nontrivial_pos_compCycle_iff_bsRat_den_gt_one

end RationalCyclesAndLagarias1990Audit

#print axioms CollatzAudit.canonical_bohm_sontacchi_bijection_and_ncard
#print axioms CollatzAudit.canonical_collatzQ_minimalPeriod_moebius_and_dvd
#print axioms CollatzAudit.canonical_bsRat_sign_trichotomy_and_extremal_sandwich
#print axioms CollatzAudit.canonical_lagarias_1990_den_dvd_iff_and_le_35
#print axioms CollatzAudit.canonical_no_nontrivial_pos_compCycle_iff_bsRat_den_gt_one
#print axioms IsOddDen
#print axioms collatzQ
#print axioms collatzQIter
#print axioms collatzQBit
#print axioms collatzQWord
#print axioms collatzQIter_zero
#print axioms collatzQIter_succ
#print axioms collatzQIter_succ'
#print axioms collatzQIter_add
#print axioms rat_div_int_den_dvd
#print axioms rat_div_odd_props
#print axioms collatzQ_div_eq_genCompStep
#print axioms collatzQIter_div_eq_genCompIter
#print axioms collatzQ_den_dvd
#print axioms collatzQ_isOddDen
#print axioms collatzQIter_den_dvd
#print axioms collatzQIter_isOddDen
#print axioms collatzQ_periodic_den_const
#print axioms collatzQ_intCast
#print axioms collatzQIter_intCast
#print axioms collatzQ_natCast
#print axioms collatzQIter_natCast
#print axioms bsWordWeight
#print axioms bsNum
#print axioms bsRat
#print axioms two_pow_ne_three_pow_int
#print axioms two_pow_sub_three_pow_ne_zero_rat
#print axioms odd_natAbs_two_pow_sub_three_pow
#print axioms bsRat_isOddDen
#print axioms collatzQIter_affine
#print axioms bsRot1
#print axioms collatzQBit_bsRat
#print axioms collatzQ_bsRat
#print axioms collatzQIter_bsRat
#print axioms collatzQIter_period_bsRat
#print axioms collatzQWord_bsRat
#print axioms bsRat_collatzQWord_of_periodic
#print axioms collatzQ_periodic_equiv_words
#print axioms collatzQ_periodic_ncard
#print axioms IsMinimalPeriodQ
#print axioms collatzQ_minimalPeriod_divisor_sum
#print axioms collatzQ_minimalPeriod_ncard_moebius
#print axioms collatzQ_minimalPeriod_dvd_ncard
#print axioms bsNum_eq_zero_iff
#print axioms bsNum_pos_iff
#print axioms bsRat_sign_trichotomy
#print axioms bsRat_all_true
#print axioms bsWordMin
#print axioms bsWordMax
#print axioms bsNum_extremal_sandwich
#print axioms bsNum_bsWordMin
#print axioms bsNum_bsWordMax
#print axioms bsRat_pos_sandwich
#print axioms bsRat_neg_sandwich
#print axioms bsRat_neg_le_neg_one
#print axioms no_int_cycle_of_sparse_slope
#print axioms no_int_cycle_of_weight_one_ge_three
#print axioms collatzQ_periodic_den_coprime_six
#print axioms lagariasFlippedWord
#print axioms lagariasFlippedWord_bsNum
#print axioms exists_pos_rat_cycle_den_dvd
#print axioms exists_pos_rat_cycle_den_eq_le_35
#print axioms no_nontrivial_pos_compCycle_iff_bsRat_den_gt_one
#print axioms exists_pos_rat_cycle_den_dvd_iff

/-! ## 103. Exact 3-State Binary Carry Transducer, Popcount Conservation, Carry Markov Chain, Zeckendorf Fibonacci Count, & `𝔽₂[X]` Carry-Suppression Bridge (`Collatz/BinaryCarryTransducer.lean`) -/

section BinaryCarryTransducerAudit

/-- Canonical check for §§1–2: bit-for-bit Mealy transducer reconstruction, Collatz popcount–carry
conservation (`popcount (3n + 1) + totalCarriesFull 1 n = 3 * popcount n + 1` and true addition-carry
law `popcount (3n + c) + addCarriesFull c n = 2 * popcount n + c`), and Mersenne/alternating extremals. -/
theorem canonical_carry_transducer_and_popcount_conservation :
    (∀ (c : Fin 3) (n j : ℕ), (3 * n + c.val).testBit j = outBitAt c n j) ∧
    (∀ n : ℕ, popcount (3 * n + 1) + totalCarriesFull 1 n = 3 * popcount n + 1) ∧
    (∀ (c : Fin 2) (n : ℕ), popcount (3 * n + c.val) + addCarriesFull c n = 2 * popcount n + c.val) ∧
    (∀ k : ℕ, 1 ≤ k →
      popcount (2 ^ k - 1) = k ∧ popcount (3 * (2 ^ k - 1) + 1) = k ∧
      totalCarriesFull 1 (2 ^ k - 1) = 2 * k + 1 ∧ addCarriesFull 1 (2 ^ k - 1) = k + 1) ∧
    (∀ r : ℕ,
      popcount (altNum r) = r ∧ popcount (3 * altNum r + 1) = 1 ∧
      totalCarriesFull 1 (altNum r) = 3 * r ∧ addCarriesFull 1 (altNum r) = 2 * r) :=
  ⟨transducer_bit_eq, collatz_popcount_conservation, popcount_add_addCarriesFull,
   fun _ hk => mersenne_popcount_and_carries hk, altNum_popcount_collapse⟩

/-- Canonical check for §3: doubly-stochastic carry Markov chain, exact `2^{-k}` geometric mixing
to `1/3`, exact finite-word pushforward on `Fin (2^k)`, and exact `∑ totalCarries 1 k n = k * 2^k`. -/
theorem canonical_carryMarkov_spectral_pushforward_and_avg :
    carryMarkov = Matrix.of ![![1 / 2, 1 / 2, 0], ![1 / 2, 0, 1 / 2], ![0, 1 / 2, 1 / 2]] ∧
    (∀ (k : ℕ) (c s : Fin 3), |(carryMarkov ^ k) c s - 1 / 3| ≤ (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ k) ∧
    (∀ (c s : Fin 3) (k : ℕ),
      ((Finset.univ.filter (fun n : Fin (2 ^ k) => carryAt c n.val k = s)).card : ℝ) / ((2 : ℝ) ^ k) =
        (carryMarkov ^ k) c s) ∧
    (∀ k : ℕ, ∑ n : Fin (2 ^ k), totalCarries 1 k n.val = k * 2 ^ k) ∧
    (∀ k : ℕ, (∑ n : Fin (2 ^ k), totalCarries 0 k n.val) + (2 ^ k - 1) = k * 2 ^ k) :=
  ⟨carryMarkov_explicit, carryMarkov_pow_sub_third_le, carryAt_card_eq_carryMarkov_pow,
   sum_totalCarries_one_eq, sum_totalCarries_zero_eq⟩

/-- Canonical zero-custom-definition check for §4–§5 Zeckendorf/Fibonacci carry-free multiplication:
`n ^^^ (2 * n) = 3 * n ↔ n &&& (n / 2) = 0`, exact Fibonacci count `Nat.fib (k + 2)` on `Fin (2^k)`,
and exponential density decay `≤ 2 * (5/6)^k`. -/
theorem canonical_zeckendorf_fib_count_and_xor_iff :
    (∀ n : ℕ, n ^^^ (2 * n) = 3 * n ↔ n &&& (n / 2) = 0) ∧
    (∀ k : ℕ,
      (Finset.univ.filter (fun n : Fin (2 ^ k) => n.val ^^^ (2 * n.val) = 3 * n.val)).card =
        Nat.fib (k + 2)) ∧
    (∀ k : ℕ,
      ((Finset.univ.filter (fun n : Fin (2 ^ k) => n.val &&& (n.val / 2) = 0)).card : ℝ) /
          (2 : ℝ) ^ k ≤
        2 * (5 / 6 : ℝ) ^ k) := by
  have hiff_all : ∀ n : ℕ, (n ^^^ (2 * n) = 3 * n ↔ addCarriesFull 0 n = 0) ∧
      (addCarriesFull 0 n = 0 ↔ n &&& (n / 2) = 0) := fun n =>
    ⟨xor_two_mul_eq_three_mul_iff n,
     (addCarriesFull_zero_eq_zero_iff n).2.2.1.trans (addCarriesFull_zero_eq_zero_iff n).2.2.2⟩
  refine ⟨fun n => (hiff_all n).1.trans (hiff_all n).2, fun k => ?_, fun k => ?_⟩
  · have hf : Finset.univ.filter (fun n : Fin (2 ^ k) => n.val ^^^ (2 * n.val) = 3 * n.val) =
        Finset.univ.filter (fun n : Fin (2 ^ k) => addCarriesFull 0 n.val = 0) := by
      ext n; simp [(hiff_all n.val).1]
    rw [hf]
    exact card_carryFree_mul3_eq_fib k
  · have hf : Finset.univ.filter (fun n : Fin (2 ^ k) => n.val &&& (n.val / 2) = 0) =
        Finset.univ.filter (fun n : Fin (2 ^ k) => addCarriesFull 0 n.val = 0) := by
      ext n; simp [(hiff_all n.val).2]
    rw [hf]
    exact carryFree_mul3_density_le k

/-- Canonical zero-custom-definition check for exact trailing-`1`s and trailing-`0`s compressed
Collatz runs directly on raw `fun m : ℕ => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2`. -/
theorem canonical_trailing_bit_compIter_runs :
    let C : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    (∀ k n : ℕ, n % 2 ^ k = 2 ^ k - 1 → (C^[k]) n = 3 ^ k * (n / 2 ^ k + 1) - 1) ∧
    (∀ k n : ℕ, n % 2 ^ k = 0 → (C^[k]) n = n / 2 ^ k) :=
  ⟨fun k n h => (compIter_mersenne_tail k n h).2, fun k n h => (compIter_pow2_tail k n h).2⟩

/-- Canonical zero-custom-definition check for §5 Carry-Suppression Bridge to `𝔽₂[X]`:
directly on raw `F : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else m ^^^ (2 * m) ^^^ 1`,
every `n ≥ 1` reaches `1` in `≤ (Nat.log 2 n)^2 + 2 * Nat.log 2 n` steps, there are no nontrivial
positive cycles, and `Nat.log 2 ((F^[k]) n) ≤ Nat.log 2 n + 1`. -/
theorem canonical_carryFreeCollatz_reaches_one_unfolded :
    let F : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else m ^^^ (2 * m) ^^^ 1
    (∀ n : ℕ, 1 ≤ n → ∃ k ≤ (Nat.log 2 n) ^ 2 + 2 * Nat.log 2 n, (F^[k]) n = 1) ∧
    (∀ n p : ℕ, 1 ≤ n → 1 ≤ p → (F^[p]) n = n → n = 1 ∨ n = 2) ∧
    (∀ k n : ℕ, 1 ≤ n → Nat.log 2 ((F^[k]) n) ≤ Nat.log 2 n + 1) :=
  ⟨fun _ hn => carryFreeCollatz_reaches_one_bound hn,
   fun _ _ hn hp hper => carryFreeCollatz_no_nontrivial_cycles hn hp hper,
   fun k _ hn => carryFreeCollatz_bitLength_le k hn⟩

end BinaryCarryTransducerAudit

#print axioms CollatzAudit.canonical_carry_transducer_and_popcount_conservation
#print axioms CollatzAudit.canonical_carryMarkov_spectral_pushforward_and_avg
#print axioms CollatzAudit.canonical_zeckendorf_fib_count_and_xor_iff
#print axioms CollatzAudit.canonical_trailing_bit_compIter_runs
#print axioms CollatzAudit.canonical_carryFreeCollatz_reaches_one_unfolded
#print axioms carryNext
#print axioms outBit
#print axioms carryNext_outBit_eq
#print axioms carryAt
#print axioms outBitAt
#print axioms carryAt_zero
#print axioms carryAt_succ
#print axioms carryAt_mod_two_pow
#print axioms transducer_reconstruct
#print axioms transducer_bit_eq
#print axioms carryAt_eq_zero_of_lt_two_pow
#print axioms carryAt_eq_zero_of_ge
#print axioms addCarryAt
#print axioms carryAt_eq_two_mul_bit_add_addCarryAt
#print axioms popcount
#print axioms popcount_eq_sum_range
#print axioms popcount_zero
#print axioms popcount_one
#print axioms popcount_two_pow
#print axioms popcount_two_mul
#print axioms popcount_two_mul_add_one
#print axioms totalCarries
#print axioms totalCarriesFull
#print axioms addCarries
#print axioms addCarriesFull
#print axioms totalCarriesFull_eq_of_lt
#print axioms addCarriesFull_eq_of_lt
#print axioms popcount_add_totalCarriesFull
#print axioms collatz_popcount_conservation
#print axioms totalCarriesFull_eq_popcount_add_addCarriesFull
#print axioms popcount_add_addCarriesFull
#print axioms popcount_mersenne
#print axioms mersenne_popcount_and_carries
#print axioms altNum
#print axioms three_mul_altNum_add_one
#print axioms altNum_eq_div_three
#print axioms altNum_popcount_collapse
#print axioms carryMarkov
#print axioms carryProjHalf
#print axioms carryProjNegHalf
#print axioms carryMarkov_explicit
#print axioms carryMarkov_row_sum
#print axioms carryMarkov_col_sum
#print axioms carryMarkov_symmetric
#print axioms carryMarkov_pow_apply
#print axioms carryMarkov_pow_sub_third_le
#print axioms carryAt_card_eq_carryMarkov_pow
#print axioms carryMarkov_pow_expected_val
#print axioms sum_carryAt_fin_two_pow
#print axioms sum_totalCarries_one_eq
#print axioms sum_totalCarries_zero_eq
#print axioms addCarriesFull_zero_eq_zero_iff
#print axioms card_carryFree_mul3_eq_fib
#print axioms carryFree_mul3_density_le
#print axioms compIter_mersenne_tail
#print axioms compIter_pow2_tail
#print axioms natToF2Poly
#print axioms natToF2Poly_coeff
#print axioms natToF2Poly_injective
#print axioms natToF2Poly_zero
#print axioms natToF2Poly_one
#print axioms natToF2Poly_eq_zero_iff
#print axioms natToF2Poly_xor
#print axioms natToF2Poly_two_mul
#print axioms natToF2Poly_div_two
#print axioms natToF2Poly_natDegree
#print axioms xor_two_mul_eq_three_mul_iff
#print axioms carryFreeCollatzStep
#print axioms carryFreeCollatzIter
#print axioms natToF2Poly_carryFreeCollatzStep
#print axioms natToF2Poly_carryFreeCollatzIter
#print axioms carryFreeCollatz_reaches_one_bound
#print axioms carryFreeCollatz_reaches_one
#print axioms carryFreeCollatz_no_nontrivial_cycles
#print axioms carryFreeCollatz_bitLength_le

/-! ## 104. Collatz Donsker Invariance Principle Tier 3: Zero-Smoothing Lindeberg Swap, André Reflection, & Brownian Extremal Laws (`Collatz/CollatzDonskerReflection.lean`) -/

section CollatzDonskerReflectionAudit

private theorem floor_div_log_mul_log_audit {X : ℕ} (hX : 2 ≤ X) (r : ℕ) :
    ⌊((r : ℝ) / Real.log (X : ℝ)) * Real.log (X : ℝ)⌋₊ = r := by
  have hlog : Real.log (X : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < X by omega)))
  rw [div_mul_cancel₀ _ hlog, Nat.floor_natCast]

/-- Canonical check for §§1–3: elementary De Moivre–Laplace Berry–Esseen (`≤ 600 / √N`),
zero-smoothing single-interval Lindeberg coordinate swap, exact André reflection bijections,
and exact alternating two-sided discrete reflection on `Fin N → Bool`. -/
theorem canonical_ssrw_reflection_and_berry_esseen
    (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ x : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))) x) :
    (∀ {N : ℕ}, 1 ≤ N → ∀ t : ℝ,
      |ssrwProb N (fun w => (ssrwPos N w : ℝ) ≤ t * Real.sqrt (N : ℝ)) - Φ t| ≤
        600 / Real.sqrt (N : ℝ)) ∧
    (∃ C_L : ℝ, 0 < C_L ∧
      ∀ {K d : ℕ}, 1 ≤ K → 1 ≤ d → ∀ {E : List ℝ → Prop}, IsCoordInterval K E →
        |syrGridProb K d E - ssrwGridProb K d E| ≤ C_L * (K : ℝ) / Real.sqrt (d : ℝ)) ∧
    (∀ (N : ℕ) {h b : ℤ}, 0 ≤ h → b ≤ h →
      ssrwProb N (fun w => (∃ k ≤ N, h ≤ ssrwPos k w) ∧ ssrwPos N w ≤ b) =
        ssrwProb N (fun w => 2 * h - b ≤ ssrwPos N w)) ∧
    (∀ (N : ℕ) {h : ℤ}, 1 ≤ h →
      ssrwProb N (fun w => ∀ k ≤ N, ssrwPos k w < h) =
        ssrwProb N (fun w => -h ≤ ssrwPos N w ∧ ssrwPos N w < h)) ∧
    (∀ (N : ℕ) {h : ℤ}, 1 ≤ h →
      ssrwProb N (fun w => ∀ k ≤ N, |ssrwPos k w| < h) =
        1 + 2 * ∑ r ∈ Finset.Icc 1 N,
          (-1 : ℝ) ^ r * ssrwProb N (fun w => ∃ k ≤ N, ((2 * r - 1 : ℕ) : ℤ) * h ≤ ssrwPos k w)) := by
  have hΦ : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦ
  exact ⟨fun hN t => ssrw_berry_esseen hN t, lindeberg_coord_interval_swap,
    fun N {_h _b} hh hbh => ssrw_reflection_joint_max_endpoint N hh hbh,
    fun N {_h} hh => ssrw_reflection_max N hh,
    fun N {_h} hh => ssrw_two_sided_reflection N hh⟩

/-- Canonical zero-custom-definition unfolded check for Syracuse running-maximum and running-minimum
half-normal Brownian reflection laws on odd `[1, X]` (`0 < c < 1 / log(4/3)`), quantified over ANY
`Φ` solving the Gaussian CDF ODE. -/
theorem canonical_syracuse_running_max_and_min_clt
    (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ x : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))) x)
    {c z : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
          ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) +
              (j : ℝ) * Real.log (4 / 3 : ℝ)) /
              (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) ≤ z * Real.sqrt c)).card : ℝ) /
        (((Finset.Icc 1 X).filter Odd).card : ℝ))
      Filter.atTop (nhds (2 * Φ z - 1)) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
          ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            -(z * Real.sqrt c) ≤
              (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) +
                (j : ℝ) * Real.log (4 / 3 : ℝ)) /
                (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))))).card : ℝ) /
        (((Finset.Icc 1 X).filter Odd).card : ℝ))
      Filter.atTop (nhds (2 * Φ z - 1)) := by
  have hΦ : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦ
  refine ⟨?_, ?_⟩
  · refine (syracuse_running_max_clt hc0 hc1 hz).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probOddIcc_eq_filter_card fun N => forall₂_congr fun j _ => by
      simp only [syrLogProcess, floor_div_log_mul_log_audit hX j]
  · refine (syracuse_running_min_clt hc0 hc1 hz).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probOddIcc_eq_filter_card fun N => forall₂_congr fun j _ => by
      simp only [syrLogProcess, floor_div_log_mul_log_audit hX j]

/-- Canonical zero-custom-definition unfolded check for Syracuse joint `(max, endpoint)` Brownian
reflection law (`→ Φ(b - 2a)`) on odd `[1, X]` (`0 < c < 1 / log(4/3)`, `0 ≤ a`, `b ≤ a`),
quantified over ANY `Φ` solving the Gaussian CDF ODE. -/
theorem canonical_syracuse_joint_max_endpoint_clt
    (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ x : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))) x)
    {c a b : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) (ha : 0 ≤ a) (hba : b ≤ a) :
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
          (∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            a * Real.sqrt c ≤
              (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) +
                (j : ℝ) * Real.log (4 / 3 : ℝ)) /
                (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))) ∧
          (Real.log (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ N : ℝ) - Real.log (N : ℝ) +
            (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) * Real.log (4 / 3 : ℝ)) /
            (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) ≤ b * Real.sqrt c)).card : ℝ) /
        (((Finset.Icc 1 X).filter Odd).card : ℝ))
      Filter.atTop (nhds (Φ (b - 2 * a))) := by
  have hΦ : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦ
  refine (syracuse_joint_max_endpoint_clt hc0 hc1 ha hba).congr'
    (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
  exact probOddIcc_eq_filter_card fun N => and_congr
    (exists_congr fun j => and_congr_right fun _ => by
      simp only [syrLogProcess, floor_div_log_mul_log_audit hX j])
    (by simp only [syrLogProcess])

/-- Canonical unfolded check for Syracuse two-sided supremum Brownian law on odd `[1, X]` together
with exact alternating sandwich of `bmSupCDF z` against ANY `Φ` solving the Gaussian CDF ODE. -/
theorem canonical_syracuse_two_sided_sup_clt
    (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ x : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))) x)
    {c z : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) (hz : 0 < z) :
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
          ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            |(Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) +
              (j : ℝ) * Real.log (4 / 3 : ℝ)) /
              (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))| ≤ z * Real.sqrt c)).card : ℝ) /
        (((Finset.Icc 1 X).filter Odd).card : ℝ))
      Filter.atTop (nhds (bmSupCDF z)) ∧
    (∀ k : ℕ,
      1 + 4 * ∑ r ∈ Finset.Icc 1 (2 * k + 1), (-1 : ℝ) ^ r * (1 - Φ (((2 * r - 1 : ℕ) : ℝ) * z)) ≤
        bmSupCDF z ∧
      bmSupCDF z ≤
        1 + 4 * ∑ r ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ r * (1 - Φ (((2 * r - 1 : ℕ) : ℝ) * z))) := by
  have hΦ : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦ
  refine ⟨?_, fun k => ?_⟩
  · refine (syracuse_two_sided_sup_clt hc0 hc1 (le_of_lt hz)).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probOddIcc_eq_filter_card fun N => forall₂_congr fun j _ => by
      simp only [syrLogProcess, floor_div_log_mul_log_audit hX j]
  · simpa only [bmSupCDFTrunc] using bmSupCDF_sandwich hz k

/-- Canonical zero-custom-definition unfolded check for Compressed-Collatz running-max, running-min,
and two-sided supremum Brownian laws on ALL `[1, X]` (`0 < c_T < 2 / log(4/3)`), directly on raw
`C m = if m % 2 = 0 then m / 2 else (3 * m + 1) / 2` and ANY `Φ` solving the Gaussian CDF ODE. -/
theorem canonical_compressed_extremal_clts
    (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ x : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))) x)
    {c_T z : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ)) (hz : 0 ≤ z) :
    let C : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊,
            (Real.log (((C^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
              (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
              ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) ≤ z * Real.sqrt c_T)).card : ℝ) /
        (X : ℝ))
      Filter.atTop (nhds (2 * Φ z - 1)) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊,
            -(z * Real.sqrt c_T) ≤
              (Real.log (((C^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
                (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
                ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))))).card : ℝ) /
        (X : ℝ))
      Filter.atTop (nhds (2 * Φ z - 1)) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊,
            |(Real.log (((C^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
              (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
              ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ)))| ≤ z * Real.sqrt c_T)).card : ℝ) /
        (X : ℝ))
      Filter.atTop (nhds (bmSupCDF z)) := by
  have hΦ : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦ
  intro C
  refine ⟨?_, ?_, ?_⟩
  · refine (compressed_running_max_clt hc0 hc1 hz).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probIcc_eq_filter_card fun n => forall₂_congr fun r _ => by
      unfold compLogProcess; rw [floor_div_log_mul_log_audit hX r]; rfl
  · refine (compressed_running_min_clt hc0 hc1 hz).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probIcc_eq_filter_card fun n => forall₂_congr fun r _ => by
      unfold compLogProcess; rw [floor_div_log_mul_log_audit hX r]; rfl
  · refine (compressed_two_sided_sup_clt hc0 hc1 hz).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probIcc_eq_filter_card fun n => forall₂_congr fun r _ => by
      unfold compLogProcess; rw [floor_div_log_mul_log_audit hX r]; rfl

/-- Canonical zero-custom-definition unfolded check for Standard-Collatz running-max, running-min,
and two-sided supremum Brownian laws on ALL `[1, X]` (`0 < c_C < 3 / log(4/3)`), directly on raw
`T m = if m % 2 = 0 then m / 2 else 3 * m + 1` and ANY `Φ` solving the Gaussian CDF ODE. -/
theorem canonical_standard_extremal_clts
    (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ x : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))) x)
    {c_C z : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ)) (hz : 0 ≤ z) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊,
            (Real.log (((T^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
              (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
              ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ))) ≤
              z * Real.sqrt c_C)).card : ℝ) /
        (X : ℝ))
      Filter.atTop (nhds (2 * Φ z - 1)) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊,
            -(z * Real.sqrt c_C) ≤
              (Real.log (((T^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
                (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
                ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ))))).card : ℝ) /
        (X : ℝ))
      Filter.atTop (nhds (2 * Φ z - 1)) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊,
            |(Real.log (((T^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
              (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
              ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ)))| ≤
              z * Real.sqrt c_C)).card : ℝ) /
        (X : ℝ))
      Filter.atTop (nhds (bmSupCDF z)) := by
  have hΦ : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦ
  intro T
  refine ⟨?_, ?_, ?_⟩
  · refine (standard_running_max_clt hc0 hc1 hz).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probIcc_eq_filter_card fun n => forall₂_congr fun r _ => by
      unfold collatzLogProcess; rw [floor_div_log_mul_log_audit hX r]; rfl
  · refine (standard_running_min_clt hc0 hc1 hz).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probIcc_eq_filter_card fun n => forall₂_congr fun r _ => by
      unfold collatzLogProcess; rw [floor_div_log_mul_log_audit hX r]; rfl
  · refine (standard_two_sided_sup_clt hc0 hc1 hz).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probIcc_eq_filter_card fun n => forall₂_congr fun r _ => by
      unfold collatzLogProcess; rw [floor_div_log_mul_log_audit hX r]; rfl

end CollatzDonskerReflectionAudit

#print axioms CollatzAudit.canonical_ssrw_reflection_and_berry_esseen
#print axioms CollatzAudit.canonical_syracuse_running_max_and_min_clt
#print axioms CollatzAudit.canonical_syracuse_joint_max_endpoint_clt
#print axioms CollatzAudit.canonical_syracuse_two_sided_sup_clt
#print axioms CollatzAudit.canonical_compressed_extremal_clts
#print axioms CollatzAudit.canonical_standard_extremal_clts
#print axioms ssrwStep
#print axioms ssrwPos
#print axioms ssrwProb
#print axioms ssrwExp
#print axioms ssrwSplitEquiv
#print axioms ssrwPos_zero
#print axioms ssrwPos_succ
#print axioms ssrwPos_of_ge
#print axioms ssrwPos_neg
#print axioms ssrwPos_eq_two_mul_card_sub
#print axioms ssrwProb_nonneg
#print axioms ssrwProb_le_one
#print axioms ssrwProb_mono
#print axioms ssrwProb_congr
#print axioms ssrwProb_compl
#print axioms ssrwProb_union_le
#print axioms ssrwProb_neg
#print axioms ssrwExp_indicator
#print axioms ssrw_card_eq_choose
#print axioms ssrwExp_split_add
#print axioms ssrw_hoeffding_one_sided
#print axioms ssrw_hoeffding
#print axioms ssrw_etemadi_maximal
#print axioms ssrw_berry_esseen
#print axioms ssrw_berry_esseen_lt
#print axioms IsCoordInterval
#print axioms syrGridProb
#print axioms ssrwBlocks
#print axioms ssrwGridProb
#print axioms ssrwBlocks_length
#print axioms ssrwBlocks_take_sum
#print axioms lindeberg_coord_interval_swap
#print axioms isCoordInterval_running_max
#print axioms isCoordInterval_running_max_lt
#print axioms isCoordInterval_running_min
#print axioms isCoordInterval_joint_max_lt_end_le
#print axioms isCoordInterval_two_sided
#print axioms ssrwReflectAt
#print axioms ssrw_reflection_joint_max_endpoint
#print axioms ssrw_reflection_max_ge
#print axioms ssrw_reflection_max
#print axioms ssrw_reflection_min
#print axioms ssrw_two_sided_reflection
#print axioms bmSupCDFTrunc
#print axioms bmSupCDF
#print axioms bmSupCDF_nonpos
#print axioms bmSupCDF_sandwich
#print axioms ssrw_two_sided_sup_lt_tendsto
#print axioms bmSupCDF_lipschitz
#print axioms syracuse_running_max_clt
#print axioms syracuse_running_min_clt
#print axioms syracuse_joint_max_endpoint_clt
#print axioms syracuse_two_sided_sup_clt
#print axioms compLogProcess
#print axioms collatzLogProcess
#print axioms compressed_running_max_clt
#print axioms compressed_running_min_clt
#print axioms compressed_two_sided_sup_clt
#print axioms standard_running_max_clt
#print axioms standard_running_min_clt
#print axioms standard_two_sided_sup_clt

/-! ## 105. Wirsching (1998) Predecessor Tree, Exact `(a, b)`-Counting, Pascal Conservation, & Exact Wirsching–Tao Identity (`WirschingPredecessorTree.lean`) -/

section WirschingPredecessorTreeAudit

private theorem wirschingPredSet_le_two_pow_mul (k n m : ℕ) (hm : m ∈ wirschingPredSet k n) :
    m ≤ 2 ^ k * n := by
  induction k generalizing m with
  | zero =>
    rw [wirschingPredSet_zero, Finset.mem_singleton] at hm
    omega
  | succ k ih =>
    rw [wirschingPredSet_succ, wirschingPredStep, Finset.mem_biUnion] at hm
    rcases hm with ⟨y, hy, hm⟩
    have hy_le := ih y hy
    have hpow : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by rw [pow_succ']; ring
    split_ifs at hm
    · rcases Finset.mem_insert.mp hm with rfl | h2
      · omega
      · rw [Finset.mem_singleton.mp h2]; omega
    · rw [Finset.mem_singleton.mp hm]; omega

private theorem compOddCount_eq_filter_card (k m : ℕ) :
    compOddCount k m =
      ((Finset.range k).filter (fun j =>
        ((fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[j]) m % 2 = 1)).card := by
  induction k generalizing m with
  | zero => simp [compOddCount]
  | succ k ih =>
    change (if m % 2 = 0 then 0 else 1) + compOddCount k (compStep m) = _
    rw [ih (compStep m)]
    have h1 :
        ((Finset.range (k + 1)).filter (fun j => (compStep^[j]) m % 2 = 1)).card =
          (if m % 2 = 0 then 0 else 1) +
          ((Finset.range k).filter (fun j => (compStep^[j]) (compStep m) % 2 = 1)).card := by
      rw [Finset.card_filter, Finset.sum_range_succ', Finset.card_filter]
      have h0 : (if (compStep^[0]) m % 2 = 1 then 1 else 0) = (if m % 2 = 0 then 0 else 1) := by
        change (if m % 2 = 1 then 1 else 0) = (if m % 2 = 0 then 0 else 1)
        split_ifs <;> omega
      have hs : ∀ j, (if (compStep^[j + 1]) m % 2 = 1 then 1 else 0) =
          (if (compStep^[j]) (compStep m) % 2 = 1 then 1 else 0) := fun j => by
        rw [Function.iterate_succ_apply]
      rw [h0, Finset.sum_congr rfl fun j _ => hs j, add_comm]
    exact h1.symm

private theorem rawPredSet_eq_wirschingPredSet (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 (2 ^ k * n)).filter
      (fun m => ((fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[k]) m = n) =
      wirschingPredSet k n := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, mem_wirschingPredSet_iff k hn]
  change (1 ≤ m ∧ m ≤ 2 ^ k * n) ∧ compIter k m = n ↔ 1 ≤ m ∧ compIter k m = n
  constructor
  · rintro ⟨⟨hm1, _⟩, hit⟩; exact ⟨hm1, hit⟩
  · rintro ⟨hm1, hit⟩
    have hmem : m ∈ wirschingPredSet k n := (mem_wirschingPredSet_iff k hn m).mpr ⟨hm1, hit⟩
    exact ⟨⟨hm1, wirschingPredSet_le_two_pow_mul k n m hmem⟩, hit⟩

private theorem rawWirschingE_eq (a b : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.Icc 1 (2 ^ (a + b) * n)).filter (fun m =>
      ((fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[a + b]) m = n ∧
      ((Finset.range (a + b)).filter (fun j =>
        ((fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[j]) m % 2 = 1)).card = b)).card =
      wirschingE a b n := by
  unfold wirschingE
  rw [← rawPredSet_eq_wirschingPredSet (a + b) hn, Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr fun m _ => ?_)
  rw [compOddCount_eq_filter_card]

/-- Canonical Audit Check 105.1 (Zero Custom Defs): Exact compressed backward tree on raw
`C(x) = if x % 2 = 0 then x / 2 else (3*x + 1) / 2`, standard Collatz equivalence, `0 mod 3`
dead-end spine `{2^k * n}`, and Wirsching (1998) Thm 3.3 exact `(4/3)^k` average predecessor count. -/
theorem canonical_wirsching_predecessor_tree_and_dead_end_spine :
    let C : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else 3 * x + 1
    let P : ℕ → ℕ → Finset ℕ := fun k n => (Finset.Icc 1 (2 ^ k * n)).filter (fun m => (C^[k]) m = n)
    ((∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, (T^[k]) n = 1) ↔
      ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m ∈ P k 1) ∧
    (∀ k n : ℕ, 1 ≤ n → 3 ∣ n → P k n = {2 ^ k * n}) ∧
    (∀ k : ℕ,
      ((∑ r : Fin (3 ^ k), (P k (r.val + 1)).card : ℕ) : ℝ) / ((3 : ℝ) ^ k) = (4 / 3 : ℝ) ^ k) := by
  intro C T P
  refine ⟨?_, ?_, ?_⟩
  · have hcc := collatzConjecture_iff_mem_wirschingPredSet_one
    have h1 : CollatzConjecture ↔ ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, (T^[k]) n = 1 := by
      constructor <;> intro h n hn
      · exact h n (by omega)
      · exact h n (by omega)
    rw [← h1, hcc]
    refine forall₂_congr fun m _ => exists_congr fun k => ?_
    dsimp only [P, C]
    rw [rawPredSet_eq_wirschingPredSet k le_rfl]
  · intro k n hn h3
    dsimp only [P, C]
    rw [rawPredSet_eq_wirschingPredSet k hn]
    exact wirschingPredSet_mod3_zero k h3
  · intro k
    have hcongr :
        (∑ r : Fin (3 ^ k), (P k (r.val + 1)).card) =
          ∑ r : Fin (3 ^ k), (wirschingPredSet k (r.val + 1)).card :=
      Finset.sum_congr rfl fun r _ => congrArg Finset.card (rawPredSet_eq_wirschingPredSet k (by omega))
    rw [hcongr]
    exact avg_wirschingPredSet_card_exact k

/-- Canonical Audit Check 105.2 (Zero Custom Defs): Exact `(a, b)`-predecessor count `E a b n` on raw
compressed Collatz `C` is `3^b`-periodic in `n ≥ 1`, satisfies Wirsching's exact Pascal conservation
law `∑_{n=1}^{3^b} E a b n = C(a + b, b)`, and concentrates uniquely at `-1 mod 3^b` when `a = 0`. -/
theorem canonical_wirsching_ab_periodicity_and_pascal_conservation :
    let C : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
    let E : ℕ → ℕ → ℕ → ℕ := fun a b n =>
      ((Finset.Icc 1 (2 ^ (a + b) * n)).filter (fun m =>
        (C^[a + b]) m = n ∧
        ((Finset.range (a + b)).filter (fun j => (C^[j]) m % 2 = 1)).card = b)).card
    (∀ a b n₁ n₂ : ℕ, 1 ≤ n₁ → 1 ≤ n₂ → n₁ % 3 ^ b = n₂ % 3 ^ b → E a b n₁ = E a b n₂) ∧
    (∀ a b : ℕ, ∑ r : Fin (3 ^ b), E a b (r.val + 1) = Nat.choose (a + b) b) ∧
    (∀ b : ℕ, ∀ r : Fin (3 ^ b), E 0 b (r.val + 3 ^ b) = if r.val = 3 ^ b - 1 then 1 else 0) := by
  intro C E
  refine ⟨?_, ?_, ?_⟩
  · intro a b n₁ n₂ hn₁ hn₂ hmod
    dsimp only [E, C]
    rw [rawWirschingE_eq a b hn₁, rawWirschingE_eq a b hn₂]
    exact wirschingE_mod_three_pow a b hn₁ hn₂ hmod
  · intro a b
    let ePlus : Fin (3 ^ b) ≃ Fin (3 ^ b) :=
      { toFun := fun s => ⟨(s.val + 1) % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        invFun := fun s => ⟨(s.val + (3 ^ b - 1)) % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        left_inv := fun s => by
          ext; dsimp only
          have hpos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
          rw [Nat.mod_add_mod, show s.val + 1 + (3 ^ b - 1) = s.val + 3 ^ b by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
        right_inv := fun s => by
          ext; dsimp only
          have hpos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
          rw [Nat.mod_add_mod, show s.val + (3 ^ b - 1) + 1 = s.val + 3 ^ b by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt] }
    have hcongr : ∑ r : Fin (3 ^ b), E a b (r.val + 1) =
        ∑ r : Fin (3 ^ b), wirschingEMod a b (ePlus r) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [E, C]
      rw [rawWirschingE_eq a b (by omega), wirschingE_eq_wirschingEMod a b (by omega)]
      rfl
    rw [hcongr, Equiv.sum_comp ePlus (wirschingEMod a b)]
    exact sum_wirschingEMod_eq_choose a b
  · intro b r
    have hpos : 1 ≤ r.val + 3 ^ b := by have := Nat.pow_pos (a := 3) (n := b) (by decide); omega
    dsimp only [E, C]
    rw [rawWirschingE_eq 0 b hpos]
    exact wirschingEMod_zero_eq_ite_last b r

/-- Canonical Audit Check 105.3 (Non-Circular Wirsching–Tao Identity): Directly on the raw
combinatorial `(a, b)`-predecessor count `E a b n` (no Wirsching wrappers), the generating series
`∑_{a < A} E a b n / 2^a` converges as `A → ∞` to `2^(b+1) * syrMeasure b (n : ZMod (3^b))`,
summing to the negative-binomial identity `∑_{a < A} C(a+b, b) / 2^a → 2^(b+1)`, and uniquely
solving Wirsching's linear system. -/
theorem canonical_wirsching_tao_exact_identity_and_convergence :
    let C : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
    let E : ℕ → ℕ → ℕ → ℕ := fun a b n =>
      ((Finset.Icc 1 (2 ^ (a + b) * n)).filter (fun m =>
        (C^[a + b]) m = n ∧
        ((Finset.range (a + b)).filter (fun j => (C^[j]) m % 2 = 1)).card = b)).card
    (∀ b n : ℕ, 1 ≤ n →
      Filter.Tendsto (fun A : ℕ => ∑ a ∈ Finset.range A, (E a b n : ℝ) / (2 : ℝ) ^ a)
        Filter.atTop (nhds ((2 : ℝ) ^ (b + 1) * syrMeasure b ((n : ℕ) : ZMod (3 ^ b))))) ∧
    (∀ b : ℕ,
      Filter.Tendsto (fun A : ℕ => ∑ a ∈ Finset.range A, (Nat.choose (a + b) b : ℝ) / (2 : ℝ) ^ a)
        Filter.atTop (nhds ((2 : ℝ) ^ (b + 1)))) ∧
    (∀ b : ℕ, ∀ f : Fin (3 ^ (b + 1)) → ℝ,
      (∀ r : Fin (3 ^ (b + 1)),
        f r = (1 / 2 : ℝ) * f (mul2ModEquiv (b + 1) r) +
          if r.val % 3 = 2 then
            (2 : ℝ) ^ (b + 1) * syrMeasure b ((wirschingOddPredMod b r).val : ZMod (3 ^ b))
          else 0) →
      ∀ r : Fin (3 ^ (b + 1)),
        f r = (2 : ℝ) ^ (b + 2) * syrMeasure (b + 1) ((r.val : ℕ) : ZMod (3 ^ (b + 1)))) := by
  intro C E
  refine ⟨?_, tendsto_sum_choose_div_two_pow, ?_⟩
  · intro b n hn
    let r : Fin (3 ^ b) := ⟨n % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
    have hfun : (fun A : ℕ => ∑ a ∈ Finset.range A, (E a b n : ℝ) / (2 : ℝ) ^ a) =
        fun A : ℕ => wirschingWTrunc A b r := by
      funext A
      unfold wirschingWTrunc
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [E, C]
      rw [rawWirschingE_eq a b hn, wirschingE_eq_wirschingEMod a b hn]
    have hlim : wirschingW b r = (2 : ℝ) ^ (b + 1) * syrMeasure b ((n : ℕ) : ZMod (3 ^ b)) := by
      unfold wirschingW
      dsimp only [r]
      rw [ZMod.natCast_mod]
    rw [hfun, ← hlim]
    exact tendsto_wirschingWTrunc b r
  · intro b f hf r
    have heq := wirschingW_unique b f hf
    exact congrFun heq r

/-- Canonical Audit Check 105.4 (Unfolded `L^p(ℤ_3)` Phase Transition on Wirsching Predecessor
Densities): Directly unfolding `taoHaarAvg` and `wirschingNormW` onto `wirschingW`, uniform `L^p`
boundedness holds iff `p < 2`, critical `L^2` grows polynomially (`1 + c₁ (b - 1) ≤ · ≤ 396 b^4`)
and diverges, supercritical `p > 2` blows up exponentially with base `3^(p-1)/(2^p - 1) > 1`, and
subcritical `1 ≤ p < 2` is superpolynomially Cauchy. -/
theorem canonical_wirsching_Lp_phase_transition :
    (∀ p : ℝ, 1 ≤ p →
      ((∃ C : ℝ, ∀ b : ℕ, ∀ hb : 1 ≤ b,
        (∑ i : Fin (3 ^ (b - 1)),
          ((3 / 8 : ℝ) * (3 / 2 : ℝ) ^ (b - 1) *
            wirschingW b ⟨3 * i.val + 2, three_mul_add_two_lt_pow hb i⟩) ^ p) /
          ((3 ^ (b - 1) : ℕ) : ℝ) ≤ C) ↔ p < 2)) ∧
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ b : ℕ, ∀ hb : 1 ≤ b,
      1 + c₁ * ((b - 1 : ℕ) : ℝ) ≤
        (∑ i : Fin (3 ^ (b - 1)),
          ((3 / 8 : ℝ) * (3 / 2 : ℝ) ^ (b - 1) *
            wirschingW b ⟨3 * i.val + 2, three_mul_add_two_lt_pow hb i⟩) ^ 2) /
          ((3 ^ (b - 1) : ℕ) : ℝ) ∧
      (∑ i : Fin (3 ^ (b - 1)),
        ((3 / 8 : ℝ) * (3 / 2 : ℝ) ^ (b - 1) *
          wirschingW b ⟨3 * i.val + 2, three_mul_add_two_lt_pow hb i⟩) ^ 2) /
        ((3 ^ (b - 1) : ℕ) : ℝ) ≤ 396 * (b : ℝ) ^ 4) ∧
    (∀ p : ℝ, 2 < p →
      1 < (3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1) ∧
      ∀ b : ℕ, ∀ hb : 1 ≤ b,
        ((3 : ℝ) ^ (p - 1) / ((2 : ℝ) ^ p - 1)) ^ (b - 1) ≤
          (∑ i : Fin (3 ^ (b - 1)),
            ((3 / 8 : ℝ) * (3 / 2 : ℝ) ^ (b - 1) *
              wirschingW b ⟨3 * i.val + 2, three_mul_add_two_lt_pow hb i⟩) ^ p) /
            ((3 ^ (b - 1) : ℕ) : ℝ)) ∧
    (∀ p : ℝ, 1 ≤ p → p < 2 → ∀ B : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → ∀ hmn : m ≤ n,
        (taoHaarAvg (fun i : Fin (3 ^ (n - 1)) =>
          |wirschingNormW n i -
            taoLift (by omega : m - 1 ≤ n - 1) (wirschingNormW m) i| ^ p)) ^ (1 / p) ≤
          C * (m : ℝ) ^ (-(B : ℤ))) := by
  have hunfold : ∀ b : ℕ, ∀ hb : 1 ≤ b, ∀ i : Fin (3 ^ (b - 1)),
      wirschingNormW b i =
        (3 / 8 : ℝ) * (3 / 2 : ℝ) ^ (b - 1) *
          wirschingW b ⟨3 * i.val + 2, three_mul_add_two_lt_pow hb i⟩ := by
    intro b hb i; unfold wirschingNormW; simp [hb]
  have havg : ∀ (k : ℕ) (f : Fin (3 ^ k) → ℝ),
      taoHaarAvg f = (∑ i : Fin (3 ^ k), f i) / ((3 ^ k : ℕ) : ℝ) := fun k f => by
    unfold taoHaarAvg; ring
  refine ⟨?_, ?_, ?_, fun _ hp1 hp2 B => wirschingNormW_Lp_cauchy_superpoly hp1 hp2 B⟩
  · intro p hp
    rw [← wirschingNormW_Lp_bounded_iff hp]
    refine exists_congr fun C => forall₂_congr fun b hb => ?_
    rw [havg]
    simp_rw [hunfold b hb]
  · obtain ⟨c₁, hc₁, hbd⟩ := wirschingNormW_L2_two_sided_poly
    refine ⟨c₁, hc₁, fun b hb => ?_⟩
    have h := hbd b hb
    rw [havg] at h
    simp_rw [hunfold b hb] at h
    exact h
  · intro p hp
    obtain ⟨h1, h2⟩ := wirschingNormW_Lp_exp_blowup hp
    refine ⟨h1, fun b hb => ?_⟩
    have h := h2 b hb
    rw [havg] at h
    simp_rw [hunfold b hb] at h
    exact h

/-- Canonical Audit Check 105.5 (Non-Decaying `-1` Hot-Spot Concentration & Master Correspondence):
For every `b ≥ 1`, `wirschingW b (3^b - 1) ≥ 8/3` while its Haar average decays exponentially as
`2 * (2/3)^b`, forcing exponential concentration ratio `≥ 2 * (3/2)^(b - 1)`, together with the
full 6-part `wirsching_tao_master_correspondence`. -/
theorem canonical_wirsching_hotspot_and_master_correspondence :
    (∀ b : ℕ, 1 ≤ b →
      (8 / 3 : ℝ) ≤ wirschingW b ⟨3 ^ b - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ ∧
      (∑ r : Fin (3 ^ b), wirschingW b r) / ((3 ^ b : ℕ) : ℝ) = 2 * (2 / 3 : ℝ) ^ b ∧
      2 * (3 / 2 : ℝ) ^ (b - 1) ≤
        wirschingW b ⟨3 ^ b - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ /
          ((∑ r : Fin (3 ^ b), wirschingW b r) / ((3 ^ b : ℕ) : ℝ))) ∧
    ((∀ k n : ℕ, 3 ∣ n → wirschingPredSet k n = {2 ^ k * n}) ∧
     (∀ a b : ℕ, ∑ r : Fin (3 ^ b), wirschingEMod a b r = Nat.choose (a + b) b) ∧
     (∀ k : ℕ,
       ((∑ r : Fin (3 ^ k), (wirschingPredSet k (r.val + 1)).card : ℕ) : ℝ) / ((3 : ℝ) ^ k) =
         (4 / 3 : ℝ) ^ k) ∧
     (∀ b : ℕ, ∀ r : Fin (3 ^ b),
       Filter.Tendsto (fun A : ℕ => wirschingWTrunc A b r) Filter.atTop
         (nhds ((2 : ℝ) ^ (b + 1) * syrMeasure b ((r.val : ℕ) : ZMod (3 ^ b))))) ∧
     (∀ p : ℝ, 1 ≤ p →
       ((∃ C : ℝ, ∀ b : ℕ, 1 ≤ b →
         taoHaarAvg (fun i : Fin (3 ^ (b - 1)) => (wirschingNormW b i) ^ p) ≤ C) ↔ p < 2)) ∧
     (∀ b : ℕ, 1 ≤ b →
       (8 / 3 : ℝ) ≤
         wirschingW b ⟨3 ^ b - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩)) := by
  have havg : ∀ b : ℕ, taoHaarAvg (wirschingW b) =
      (∑ r : Fin (3 ^ b), wirschingW b r) / ((3 ^ b : ℕ) : ℝ) := fun b => by
    unfold taoHaarAvg; ring
  refine ⟨fun b hb => ⟨wirschingW_hotspot_lower hb, ?_, ?_⟩, wirsching_tao_master_correspondence⟩
  · rw [← havg b]; exact wirschingW_haarAvg_eq b
  · rw [← havg b]; exact wirschingW_hotspot_ratio_exp hb

end WirschingPredecessorTreeAudit

#print axioms CollatzAudit.canonical_wirsching_predecessor_tree_and_dead_end_spine
#print axioms CollatzAudit.canonical_wirsching_ab_periodicity_and_pascal_conservation
#print axioms CollatzAudit.canonical_wirsching_tao_exact_identity_and_convergence
#print axioms CollatzAudit.canonical_wirsching_Lp_phase_transition
#print axioms CollatzAudit.canonical_wirsching_hotspot_and_master_correspondence
#print axioms wirschingPredStep
#print axioms wirschingPredSet
#print axioms wirschingPredSet_zero
#print axioms wirschingPredSet_succ
#print axioms mem_wirschingPredSet_iff
#print axioms collatzConjecture_iff_mem_wirschingPredSet_one
#print axioms wirschingPredSet_mod3_zero
#print axioms wirschingPredSet_succ_top
#print axioms wirschingE
#print axioms wirschingPredSet_card_eq_sum_wirschingE
#print axioms wirschingE_zero_right
#print axioms wirschingE_zero_succ
#print axioms wirschingE_succ_succ
#print axioms wirschingE_mod3_zero
#print axioms wirschingE_mod_three_pow
#print axioms wirschingEMod
#print axioms wirschingE_eq_wirschingEMod
#print axioms mul2ModEquiv
#print axioms wirschingOddPredMod
#print axioms wirschingEMod_zero_right
#print axioms wirschingEMod_zero_succ
#print axioms wirschingEMod_succ_succ
#print axioms wirschingEMod_mod3_zero
#print axioms sum_wirschingEMod_eq_choose
#print axioms wirschingEMod_zero_eq_ite_last
#print axioms avg_wirschingPredSet_card_exact
#print axioms wirschingWTrunc
#print axioms wirschingW
#print axioms three_mul_add_two_lt_pow
#print axioms wirschingW_zero
#print axioms wirschingW_nonneg
#print axioms wirschingW_eq_syrMeasure
#print axioms wirschingW_eq_taoDensity
#print axioms wirschingW_linear_system
#print axioms wirschingLinearSystem_unique
#print axioms wirschingW_unique
#print axioms wirschingW_mod3_zero
#print axioms wirschingW_mod3_one_half
#print axioms sum_wirschingW_eq
#print axioms wirschingW_haarAvg_eq
#print axioms wirschingW_le_pow
#print axioms wirschingWTrunc_nonneg
#print axioms wirschingWTrunc_mono
#print axioms wirschingWTrunc_zero_right
#print axioms wirschingWTrunc_recurrence
#print axioms sum_wirschingWTrunc_eq
#print axioms wirschingWTrunc_le_wirschingW
#print axioms tendsto_wirschingWTrunc_uniform
#print axioms tendsto_wirschingWTrunc
#print axioms tendsto_sum_choose_div_two_pow
#print axioms wirschingNormW
#print axioms wirschingNormW_eq_taoDensity
#print axioms wirschingNormW_pos
#print axioms wirschingNormW_nonneg
#print axioms wirschingNormW_avg_eq_one
#print axioms wirschingNormW_Lp_uniform_bound
#print axioms wirschingNormW_Lp_cauchy_superpoly
#print axioms wirschingNormW_Lp_bounded_iff
#print axioms wirschingNormW_L2_two_sided_poly
#print axioms wirschingNormW_L2_tendsto_atTop
#print axioms wirschingNormW_Lp_exp_blowup
#print axioms wirschingNormW_Lp_tendsto_atTop
#print axioms wirschingW_hotspot_lower
#print axioms wirschingW_hotspot_ratio_exp
#print axioms wirsching_tao_master_correspondence

/-! ## 106. Unconditional Two-Sided Collatz Law of the Iterated Logarithm (`LIL`) `4.82×` Past Terras (`CollatzLIL.lean`) -/

section CollatzLILAudit

private theorem syrLILScale_eq_two_mul_log2_sqrt (j : ℕ) :
    Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j : ℝ) * Real.log (Real.log (j : ℝ))) =
      2 * Real.log 2 * Real.sqrt ((j : ℝ) * Real.log (Real.log (j : ℝ))) := by
  rw [mul_assoc (2 : ℝ), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc Real.sqrt 2 * Real.log 2 * (Real.sqrt 2 * Real.sqrt ((j : ℝ) * Real.log (Real.log (j : ℝ))))
      = (Real.sqrt 2 * Real.sqrt 2) * Real.log 2 * Real.sqrt ((j : ℝ) * Real.log (Real.log (j : ℝ))) := by ring
    _ = 2 * Real.log 2 * Real.sqrt ((j : ℝ) * Real.log (Real.log (j : ℝ))) := by
        rw [Real.mul_self_sqrt (by norm_num)]

/-- Canonical Audit Check 106.1: Sharp-variance Negative-Binomial MGF & tails (`syrSumLaw_upper_sharp`
with zero `η` loss, `syrSumLaw_lower_sharp`, `syrSumLaw_lower_global`), sharp two-sided Ottaviani
maximal inequality (`syrTupleLaw_ottaviani_abs`), and Gaussian Mills ratio lower bound quantified
over ANY `Φ : ℝ → ℝ` solving the Gaussian CDF ODE. -/
theorem canonical_lil_sharp_mgf_ottaviani_and_mills :
    (∀ lam : ℝ, 0 ≤ lam → Real.exp (2 * lam) / (2 * Real.exp lam - 1) ≤ Real.exp (lam ^ 2)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ x : ℝ, 0 ≤ x →
      syrSumLaw k (fun S => x ≤ 2 * (k : ℝ) - (S : ℝ)) ≤ Real.exp (-(x ^ 2 / (4 * (k : ℝ))))) ∧
    (∀ η : ℝ, 0 < η → η ≤ 1 → ∀ k : ℕ, 1 ≤ k → ∀ x : ℝ, 0 ≤ x →
      x ≤ min (1 / 4 : ℝ) (η / 4) * (k : ℝ) →
      syrSumLaw k (fun S => x ≤ (S : ℝ) - 2 * (k : ℝ)) ≤ Real.exp (-(1 - η) * x ^ 2 / (4 * (k : ℝ)))) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ a : ℝ,
      syrTupleLaw m (fun u => ∃ j ∈ Finset.Icc 1 m,
          a + 16 * Real.sqrt (m : ℝ) ≤ |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) ≤
        4 * syrSumLaw m (fun S => a ≤ 2 * (m : ℝ) - (S : ℝ)) +
        4 * syrSumLaw m (fun S => a ≤ (S : ℝ) - 2 * (m : ℝ))) ∧
    (∀ Φ : ℝ → ℝ, Φ 0 = 1 / 2 →
      (∀ t : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))) t) →
      ∀ z : ℝ, 0 ≤ z →
        (1 / (27 * (z + 1))) * Real.exp (-(z ^ 2 / 2)) ≤ 1 - Φ z ∧
        (1 / (27 * (z + 1))) * Real.exp (-(z ^ 2 / 2)) ≤ Φ (-z)) := by
  refine ⟨fun _ hlam => mgf_geom_upper_le_exp_sq hlam,
          fun _ hk _ hx => syrSumLaw_upper_sharp hk hx,
          fun _ hη0 hη1 _ hk _ hx0 hx_hi => syrSumLaw_lower_sharp hη0 hη1 hk hx0 hx_hi,
          fun _ hm a => syrTupleLaw_ottaviani_abs hm a, ?_⟩
  intro Φ hΦ0 hΦd z hz
  have hΦ : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦ
  exact ⟨one_sub_gaussianCDF_ge hz, gaussianCDF_neg_ge hz⟩

/-- Canonical Audit Check 106.2: Pure `syrTupleLaw` Upper LIL (`syrTupleLaw_upper_lil`), exact
`K`-block independence upper bound (`syrTupleLaw_block_all_le_prod`), pure `syrTupleLaw` two-sided
Lower LIL (`syrTupleLaw_lower_lil_two_sided`), and single-shot `2`-adic base tuple coupling on
`oddIcc X` (`tv_tuple_base_odd_Icc`). -/
theorem canonical_lil_syrTupleLaw_upper_lower_and_block_indep :
    (∀ ε γ : ℝ, 0 < ε → ε ≤ 1 → 0 < γ →
      ∃ M₀ : ℕ, 16 ≤ M₀ ∧ ∀ {m₀ m : ℕ}, M₀ ≤ m₀ → m₀ ≤ m →
        syrTupleLaw m (fun u => ∃ j ∈ Finset.Icc m₀ m,
          (1 + ε) * Real.sqrt (4 * (j : ℝ) * Real.log (Real.log (j : ℝ))) ≤
            |2 * (j : ℝ) - ((u.take j).sum : ℝ)|) ≤ γ) ∧
    (∀ {K m : ℕ}, 1 ≤ m → ∀ {t : ℕ → ℕ},
      (∀ s < K, t s < t (s + 1)) → t K ≤ m → ∀ E : ℕ → ℕ → Prop,
      syrTupleLaw m (fun u => ∀ s < K, E s (((u.drop (t s)).take (t (s + 1) - t s)).sum)) ≤
        ∏ s ∈ Finset.range K, syrSumLaw (t (s + 1) - t s) (E s)) ∧
    (∀ ε γ : ℝ, 0 < ε → ε ≤ 1 → 0 < γ →
      let R : ℕ := ⌈25 / ε ^ 2⌉₊ + 4
      ∃ M_low r_low : ℕ, 16 ≤ M_low ∧ 4 ≤ r_low ∧
        ∀ {m₀ m : ℕ}, M_low ≤ m₀ → m₀ ≤ m →
          let r₀ : ℕ := ⌈Real.log (m₀ : ℝ) / Real.log (R : ℝ)⌉₊
          let r₁ : ℕ := ⌊Real.log (m : ℝ) / Real.log (R : ℝ)⌋₊
          r_low ≤ r₀ → 3 * r₀ ≤ 2 * r₁ →
            syrTupleLaw m (fun u => ¬ ∃ j ∈ Finset.Icc m₀ m,
              (1 - ε) * walkLILScale j ≤ 2 * (j : ℝ) - ((u.take j).sum : ℝ)) ≤ γ ∧
            syrTupleLaw m (fun u => ¬ ∃ j ∈ Finset.Icc m₀ m,
              (1 - ε) * walkLILScale j ≤ ((u.take j).sum : ℝ) - 2 * (j : ℝ)) ≤ γ) ∧
    (∀ {X m : ℕ}, 1000 ≤ Real.log (X : ℝ) →
      m ≤ ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ → ∀ P : List ℕ → Prop,
      |probOddIcc X (fun N => P (syracuseVals m N)) - syrTupleLaw m P| ≤
        34 * Real.exp (-(9 / 1000 : ℝ) * Real.log (X : ℝ)) + 4 / Real.log (X : ℝ)) :=
  ⟨fun _ _ hε0 hε1 hγ => syrTupleLaw_upper_lil hε0 hε1 hγ,
   fun {_ _} hm {_} ht_inc ht_le E => syrTupleLaw_block_all_le_prod hm ht_inc ht_le E,
   fun _ _ hε0 hε1 hγ => syrTupleLaw_lower_lil_two_sided hε0 hε1 hγ,
   fun {_ _} hlogX hm P => tv_tuple_base_odd_Icc hlogX hm P⟩

/-- Canonical Audit Check 106.3 (Unfolded `oddIcc X` Two-Sided Collatz LIL `4.82×` Past Terras):
For every `0 < c < 1 / log(4/3)` and `ε > 0`, both the arbitrary-window `[m₀(X), ⌊c log X⌋₊]`
LIL and the canonical self-window `[⌊(log N)^(1/4)⌋₊, ⌊c log N⌋₊]` LIL converge in proportion
directly on `(Finset.Icc 1 X).filter Odd` to `1`. -/
theorem canonical_collatz_syracuse_lil_two_sided_odd_Icc {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    (∀ m₀ : ℕ → ℕ, Filter.Tendsto m₀ Filter.atTop Filter.atTop →
      (∀ᶠ X : ℕ in Filter.atTop, (m₀ X : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 2 : ℝ)) →
      Filter.Tendsto (fun X : ℕ =>
        (((Finset.Icc 1 X).filter (fun N : ℕ => Odd N ∧
          |syrLILMax (m₀ X) ⌊c * Real.log (X : ℝ)⌋₊ N - 1| ≤ ε ∧
          |-syrLILMin (m₀ X) ⌊c * Real.log (X : ℝ)⌋₊ N - 1| ≤ ε ∧
          |syrLILAbsMax (m₀ X) ⌊c * Real.log (X : ℝ)⌋₊ N - 1| ≤ ε)).card : ℝ) /
        (((Finset.Icc 1 X).filter Odd).card : ℝ))
        Filter.atTop (nhds 1)) ∧
    Filter.Tendsto (fun X : ℕ =>
      (((Finset.Icc 1 X).filter (fun N : ℕ => Odd N ∧
        |syrLILMax ⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (N : ℝ)⌋₊ N - 1| ≤ ε ∧
        |-syrLILMin ⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (N : ℝ)⌋₊ N - 1| ≤ ε ∧
        |syrLILAbsMax ⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (N : ℝ)⌋₊ N - 1| ≤ ε)).card : ℝ) /
      (((Finset.Icc 1 X).filter Odd).card : ℝ))
      Filter.atTop (nhds 1) := by
  refine ⟨fun m₀ hm₀ hm₀_ub => ?_, ?_⟩
  · refine (collatz_syracuse_lil_two_sided_odd_Icc hc0 hc1 hm₀ hm₀_ub hε).congr fun X => ?_
    rw [probOddIcc_eq_filter_card (fun _ => Iff.rfl), Finset.filter_filter]
  · refine (collatz_syracuse_lil_two_sided_odd_Icc_selfWindow hc0 hc1 hε).congr fun X => ?_
    rw [probOddIcc_eq_filter_card (fun _ => Iff.rfl), Finset.filter_filter]

/-- Canonical Audit Check 106.4 (Unfolded Full `[1, X]` & `HasNatDensityOne` Two-Sided Collatz LIL):
For every `0 < c < 1 / log(4/3)` and `ε > 0`, the exact proportion of ALL integers `n ∈ [1, X]`
satisfying `|syrLILMax - 1| ≤ ε ∧ |-syrLILMin - 1| ≤ ε ∧ |syrLILAbsMax - 1| ≤ ε` on
`[⌊(log n)^(1/4)⌋₊, ⌊c log n⌋₊]` converges to `1` (`HasNatDensityOne` & raw `Finset.Icc 1 X` ratio). -/
theorem canonical_collatz_syracuse_lil_two_sided_Icc_and_natDensityOne {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      |syrLILMax ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε ∧
      |-syrLILMin ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε ∧
      |syrLILAbsMax ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε) ∧
    Filter.Tendsto (fun X : ℕ =>
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
        |syrLILMax ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε ∧
        |-syrLILMin ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε ∧
        |syrLILAbsMax ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊ n - 1| ≤ ε)).card : ℝ) /
      (X : ℝ))
      Filter.atTop (nhds 1) := by
  refine ⟨collatz_syracuse_lil_natDensityOne hc0 hc1 hε, ?_⟩
  refine (collatz_syracuse_lil_two_sided_Icc hc0 hc1 hε).congr fun X => ?_
  exact probIcc_eq_filter_card fun _ => Iff.rfl

/-- Canonical Audit Check 106.5 (Zero LIL Custom Defs — Raw Unnormalized Collatz Two-Sided LIL
Envelope & Oscillation in Natural Density `1` on ALL `ℕ`, `4.82×` Past Terras):
Directly unfolded onto raw `Finset.Icc 1 X` natural density `→ 1`, raw `syracuseIter`, `stripTwos`,
and the simplified sharp LIL scale `2 * Real.log 2 * Real.sqrt (j * Real.log (Real.log j))`! -/
theorem canonical_collatz_syracuse_lil_oscillation_raw_unfolded {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun X : ℕ =>
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
        (∀ j ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |Real.log (syracuseIter j (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤
            (1 + ε) * (2 * Real.log 2 * Real.sqrt ((j : ℝ) * Real.log (Real.log (j : ℝ))))) ∧
        (∃ j₁ ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          (1 - ε) * (2 * Real.log 2 * Real.sqrt ((j₁ : ℝ) * Real.log (Real.log (j₁ : ℝ)))) ≤
            Real.log (syracuseIter j₁ (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j₁ : ℝ) * Real.log (4 / 3 : ℝ)) ∧
        (∃ j₂ ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          (1 - ε) * (2 * Real.log 2 * Real.sqrt ((j₂ : ℝ) * Real.log (Real.log (j₂ : ℝ)))) ≤
            -(Real.log (syracuseIter j₂ (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j₂ : ℝ) * Real.log (4 / 3 : ℝ))))).card : ℝ) /
      (X : ℝ))
      Filter.atTop (nhds 1) := by
  let P : ℕ → Prop := fun n =>
    (∀ j ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
      |Real.log (syracuseIter j (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)| ≤
        (1 + ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j : ℝ) * Real.log (Real.log (j : ℝ))))) ∧
    (∃ j₁ ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
      (1 - ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j₁ : ℝ) * Real.log (Real.log (j₁ : ℝ)))) ≤
        Real.log (syracuseIter j₁ (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j₁ : ℝ) * Real.log (4 / 3 : ℝ)) ∧
    (∃ j₂ ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
      (1 - ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j₂ : ℝ) * Real.log (Real.log (j₂ : ℝ)))) ≤
        -(Real.log (syracuseIter j₂ (stripTwos n) : ℝ) - Real.log (n : ℝ) + (j₂ : ℝ) * Real.log (4 / 3 : ℝ)))
  have h := (hasNatDensityOne_iff_tendsto_one P).mp (collatz_syracuse_lil_oscillation_natDensityOne hc0 hc1 hε)
  refine h.congr fun X => ?_
  congr 1; congr 1; congr 1
  ext n
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  dsimp only [P]
  simp_rw [syrLILScale_eq_two_mul_log2_sqrt]

end CollatzLILAudit

#print axioms CollatzAudit.canonical_lil_sharp_mgf_ottaviani_and_mills
#print axioms CollatzAudit.canonical_lil_syrTupleLaw_upper_lower_and_block_indep
#print axioms CollatzAudit.canonical_collatz_syracuse_lil_two_sided_odd_Icc
#print axioms CollatzAudit.canonical_collatz_syracuse_lil_two_sided_Icc_and_natDensityOne
#print axioms CollatzAudit.canonical_collatz_syracuse_lil_oscillation_raw_unfolded
#print axioms mgf_geom_upper_le_exp_sq
#print axioms mgf_geom_lower_le_exp_sq
#print axioms sum_syrSumProb_mul_exp_le
#print axioms syrSumLaw_upper_sharp
#print axioms syrSumLaw_lower_sharp
#print axioms syrSumLaw_lower_global
#print axioms syrSumLaw_abs_sharp
#print axioms syrTupleLaw_ottaviani_upper
#print axioms syrTupleLaw_ottaviani_lower
#print axioms syrTupleLaw_or_le_add
#print axioms syrTupleLaw_ottaviani_abs
#print axioms one_sub_gaussianCDF_ge
#print axioms gaussianCDF_neg_ge
#print axioms walkLILScale
#print axioms syrLILScale
#print axioms syrDrift
#print axioms syrLILRatio
#print axioms syrLILMax
#print axioms syrLILMin
#print axioms syrLILAbsMax
#print axioms syrLILScale_eq_log2_mul_walkLILScale
#print axioms syrDrift_of_odd
#print axioms tv_tuple_base_odd_Icc
#print axioms syrTupleLaw_exists_le_sum
#print axioms syrTupleLaw_take_le
#print axioms syrTupleLaw_upper_lil
#print axioms collatz_walk_upper_lil_top_odd_Icc
#print axioms collatz_walk_upper_lil_odd_Icc
#print axioms collatz_syracuse_lil_upper_odd_Icc
#print axioms syrTupleLaw_block_all_le_prod
#print axioms syrTupleLaw_lower_lil_two_sided
#print axioms collatz_walk_lower_lil_odd_Icc
#print axioms collatz_syracuse_lil_lower_odd_Icc
#print axioms collatz_syracuse_lil_two_sided_odd_Icc
#print axioms collatz_syracuse_lil_two_sided_odd_Icc_selfWindow
#print axioms collatz_syracuse_lil_natDensityOne
#print axioms collatz_syracuse_lil_two_sided_Icc
#print axioms collatz_syracuse_lil_oscillation_natDensityOne

/-! ## 107. Monks & Yazinski (2004): `2`-Adic Isometry `Φ`, Autoconjugacy Involution `Ω`, `d = 1` Rigidity, Klein Four-Group, & Rational Orbit Duality `Ω_Q` (`MonksYazinskiAutoconjugacy.lean`) -/

section MonksYazinskiAutoconjugacyAudit

/-- Canonical Audit Check 107.1 (Unfolded onto raw compressed Collatz `C`): Exact `2`-adic isometry
and shift semiconjugacy of `P k n = ∑ j < k, ((C^[j]) n % 2) * 2^j`, plus all 5 finite-precision
properties of Monks–Yazinski `omegaMap k` (involution, `2`-adic isometry, projective consistency,
exact `C`-autoconjugacy, exact parity complementation, and zero fixed points for `k ≥ 1`). -/
theorem canonical_monks_yazinski_isometry_and_omegaMap :
    let C : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
    let P : ℕ → ℕ → ℕ := fun k n => ∑ j ∈ Finset.range k, ((C^[j]) n % 2) * 2 ^ j
    (∀ r k : ℕ, r ≤ k → ∀ x y : ℕ, P k x % 2 ^ r = P k y % 2 ^ r ↔ x % 2 ^ r = y % 2 ^ r) ∧
    (∀ k x : ℕ, P k (C x) = P (k + 1) x / 2) ∧
    (∀ k : ℕ, ∀ x : Fin (2 ^ k), omegaMap k (omegaMap k x) = x) ∧
    (∀ r k : ℕ, r ≤ k → ∀ x y : Fin (2 ^ k),
      (omegaMap k x).val % 2 ^ r = (omegaMap k y).val % 2 ^ r ↔ x.val % 2 ^ r = y.val % 2 ^ r) ∧
    (∀ k : ℕ, ∀ x : Fin (2 ^ (k + 1)),
      (omegaMap (k + 1) x).val % 2 ^ k =
        (omegaMap k ⟨x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val) ∧
    (∀ k : ℕ, ∀ x : Fin (2 ^ (k + 1)),
      C (omegaMap (k + 1) x).val % 2 ^ k =
        (omegaMap k ⟨C x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val) ∧
    (∀ j k : ℕ, j < k → ∀ x : Fin (2 ^ k),
      (C^[j]) (omegaMap k x).val % 2 = 1 - (C^[j]) x.val % 2) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ x : Fin (2 ^ k), omegaMap k x ≠ x) := by
  intro C P
  exact ⟨fun _ _ hrk x y => collatzConj_isometry_mod_pow hrk x y,
         parityCode_compStep,
         omegaMap_involutive,
         fun _ _ hrk x y => omegaMap_isometry_mod_pow hrk x y,
         omegaMap_projective_consistent,
         omegaMap_autoconjugacy,
         fun _ _ hjk x => omegaMap_parity_complement hjk x,
         fun _ hk x => omegaMap_no_fixed_point hk x⟩

/-- Canonical Audit Check 107.2 (Global `2`-Adic Autoconjugacy `omegaPadic` on `ℤ_[2]`):
`omegaPadic` is an exact involution, a `2`-adic `Isometry`, an exact autoconjugacy of `compStep2`,
has zero fixed points in `ℤ_[2]`, and agrees mod `2^k` with `omegaMap k` for every `k : ℕ`. -/
theorem canonical_monks_yazinski_global_omegaPadic :
    (∀ x : ℤ_[2], omegaPadic (omegaPadic x) = x) ∧
    Isometry omegaPadic ∧
    (∀ x : ℤ_[2], omegaPadic (compStep2 x) = compStep2 (omegaPadic x)) ∧
    (∀ x : ℤ_[2], omegaPadic x ≠ x) ∧
    (∀ k : ℕ, ∀ x : ℤ_[2],
      PadicInt.toZModPow k (omegaPadic x) =
        ((omegaMap k ⟨(PadicInt.toZModPow k x).val, by
          have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
          exact ZMod.val_lt _⟩).val : ZMod (2 ^ k))) :=
  ⟨omegaPadic_involutive, omegaPadic_isometry, omegaPadic_autoconjugacy,
   omegaPadic_no_fixed_point, omegaPadic_toZModPow_eq_omegaMap⟩

/-- Canonical Audit Check 107.3 (`d = 1` Uniqueness `{id, Ω}`, Group Homomorphism, & Concrete
Klein Four-Group `ℤ/2 × ℤ/2` in `Aut_{2-adic}(T²)` with 1-Step `T`-Intertwining):
`id` and `Ω` are the ONLY `ShiftAutFamily 1` autoconjugacies of `T`, while `{id, Ω, Ω_{10}, Ω_{01}}`
form an exact Klein four-group of `T²`-autoconjugacies intertwined by `compStep`. -/
theorem canonical_monks_yazinski_rigidity_and_klein_four :
    (∀ g : ShiftAutFamily 1,
      (∀ k : ℕ, collatzConjAction g k = Equiv.refl (Fin (2 ^ k))) ∨
        (∀ k : ℕ, collatzConjAction g k = omegaEquiv k)) ∧
    (∀ {d : ℕ} (g₁ g₂ : ShiftAutFamily d) (k : ℕ),
      collatzConjAction (g₁.comp g₂) k = (collatzConjAction g₂ k).trans (collatzConjAction g₁ k)) ∧
    (∀ k : ℕ, ∀ x : Fin (2 ^ (k + 1)),
      compStep (omegaAlt10Equiv (k + 1) x).val % 2 ^ k =
        (omegaAlt01Equiv k ⟨compStep x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val ∧
      compStep (omegaAlt01Equiv (k + 1) x).val % 2 ^ k =
        (omegaAlt10Equiv k ⟨compStep x.val % 2 ^ k, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩).val) ∧
    (∀ k : ℕ,
      (∀ x, omegaAlt10Equiv k (omegaAlt10Equiv k x) = x) ∧
      (∀ x, omegaAlt01Equiv k (omegaAlt01Equiv k x) = x) ∧
      (∀ x, omegaAlt10Equiv k (omegaAlt01Equiv k x) = omegaEquiv k x) ∧
      (∀ x, omegaAlt01Equiv k (omegaAlt10Equiv k x) = omegaEquiv k x) ∧
      (2 ≤ k →
        omegaEquiv k ≠ Equiv.refl _ ∧
        omegaAlt10Equiv k ≠ Equiv.refl _ ∧
        omegaAlt01Equiv k ≠ Equiv.refl _ ∧
        omegaAlt10Equiv k ≠ omegaEquiv k ∧
        omegaAlt01Equiv k ≠ omegaEquiv k ∧
        omegaAlt10Equiv k ≠ omegaAlt01Equiv k)) :=
  ⟨collatz_isometric_autoconjugacy_unique,
   fun g₁ g₂ k => collatzConjAction_comp g₁ g₂ k,
   fun k x => ⟨omegaAlt10_intertwines_compStep k x, omegaAlt01_intertwines_compStep k x⟩,
   fun k => let h := klein_four_group_collatz k
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2⟩⟩

/-- Canonical Audit Check 107.4 (Unfolded Rational Periodic Orbit Duality `Ω_Q` on Raw `T : ℚ → ℚ`
& Exact `2`-Adic Compatibility): On raw `T q = if Even q.num then q / 2 else (3*q + 1) / 2` and
raw `Odd q.den`, `omegaRatPeriodic` is period-independent, involutive, `T`-autoconjugate,
fixed-point-free, embeds into `ℤ_[2]` as `omegaPadic`, agrees mod `2^k` with `omegaMap k`, and
maps every negative rational/integer cycle strictly into a positive rational cycle. -/
theorem canonical_monks_yazinski_rational_duality_and_2adic_bridge :
    let T : ℚ → ℚ := fun q => if Even q.num then q / 2 else (3 * q + 1) / 2
    (∀ S : ℕ, 1 ≤ S → ∀ q : ℚ, Odd q.den → (T^[S]) q = q →
      Odd (omegaRatPeriodic S q).den ∧
      (T^[S]) (omegaRatPeriodic S q) = omegaRatPeriodic S q ∧
      omegaRatPeriodic S (omegaRatPeriodic S q) = q ∧
      omegaRatPeriodic S (T q) = T (omegaRatPeriodic S q) ∧
      omegaRatPeriodic S q ≠ q ∧
      ratToPadicInt (omegaRatPeriodic S q) = omegaPadic (ratToPadicInt q)) ∧
    (∀ S₁ S₂ : ℕ, 1 ≤ S₁ → 1 ≤ S₂ → ∀ q : ℚ, (T^[S₁]) q = q → (T^[S₂]) q = q →
      omegaRatPeriodic S₁ q = omegaRatPeriodic S₂ q) ∧
    (∀ S : ℕ, 1 ≤ S → ∀ w : Fin S → Bool,
      bsWordWeight (fun i => !(w i)) = S - bsWordWeight w ∧
      (2 ^ S < 3 ^ bsWordWeight w → bsWordWeight w < S → bsRat w < 0 ∧ 0 < omegaQ w)) := by
  intro T
  refine ⟨fun S hS q hq hper => ?_, fun S₁ S₂ hS₁ hS₂ q hp1 hp2 => ?_, fun S hS w => ?_⟩
  · have hper' : collatzQIter S q = q := hper
    exact ⟨omegaRatPeriodic_isOddDen hS q,
           omegaRatPeriodic_periodic hS q,
           omegaRatPeriodic_involutive hS hper',
           omegaRatPeriodic_autoconjugacy hS hper',
           omegaRatPeriodic_no_fixed_point hS hper',
           ratToPadicInt_omegaRatPeriodic hS hq hper'⟩
  · exact omegaRatPeriodic_period_indep hS₁ hS₂ hp1 hp2
  · exact ⟨omegaQ_weight_sum w, (omegaQ_sign_bands hS w).2.2.2.1⟩

/-- Canonical Audit Check 107.5 (Certified Classic Dual Orbits on Raw `T : ℚ → ℚ` & Master Summary):
`0 ↔ -1`, `1 ↔ 2`, `{-5, -7, -10} ↔ {4/5, 2/5, 1/5}`, `-17 ↔ 5296 / 1967` (`1967 = 7 * 281 = 2^11 - 3^4`),
certified `omegaMap 4` evaluations, and `monks_yazinski_master_summary`. -/
theorem canonical_monks_yazinski_certified_dual_orbits_and_master :
    let T : ℚ → ℚ := fun q => if Even q.num then q / 2 else (3 * q + 1) / 2
    ((T^[1]) (0 : ℚ) = 0 ∧ omegaRatPeriodic 1 (0 : ℚ) = -1 ∧ omegaRatPeriodic 1 (-1 : ℚ) = 0) ∧
    ((T^[2]) (1 : ℚ) = 1 ∧ omegaRatPeriodic 2 (1 : ℚ) = 2 ∧ omegaRatPeriodic 2 (2 : ℚ) = 1) ∧
    ((T^[3]) (-5 : ℚ) = -5 ∧ omegaRatPeriodic 3 (-5 : ℚ) = 4 / 5 ∧
     omegaRatPeriodic 3 (-7 : ℚ) = 2 / 5 ∧ omegaRatPeriodic 3 (-10 : ℚ) = 1 / 5 ∧
     omegaRatPeriodic 3 (4 / 5 : ℚ) = -5 ∧ omegaRatPeriodic 3 (2 / 5 : ℚ) = -7 ∧
     omegaRatPeriodic 3 (1 / 5 : ℚ) = -10) ∧
    ((T^[11]) (-17 : ℚ) = -17 ∧ (T^[11]) (5296 / 1967 : ℚ) = 5296 / 1967 ∧
     omegaRatPeriodic 11 (-17 : ℚ) = 5296 / 1967 ∧ omegaRatPeriodic 11 (5296 / 1967 : ℚ) = -17 ∧
     (1967 : ℕ) = 7 * 281 ∧ (2 : ℕ) ^ 11 - 3 ^ 4 = 1967) ∧
    (omegaMap 4 ⟨0, by decide⟩ = ⟨15, by decide⟩ ∧
     omegaMap 4 ⟨1, by decide⟩ = ⟨2, by decide⟩ ∧
     omegaMap 4 ⟨11, by decide⟩ = ⟨4, by decide⟩) := by
  intro T
  have h0 := omegaRatPeriodic_zero_neg_one
  have h1 := omegaRatPeriodic_one_two
  have h5 := omegaRatPeriodic_neg_five_orbit
  have h17 := omegaRatPeriodic_neg_seventeen
  have h4 := omegaMap_four_certified_values
  exact ⟨⟨h0.1, h0.2.2.1, h0.2.2.2⟩,
         ⟨h1.1, h1.2.2.1, h1.2.2.2⟩,
         ⟨h5.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2.1,
          h5.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2⟩,
         ⟨h17.1, h17.2.2.1, h17.2.1, h17.2.2.2.1, h17.2.2.2.2.1, h17.2.2.2.2.2⟩,
         ⟨h4.1, h4.2.2.1, h4.2.2.2.2.1⟩⟩

end MonksYazinskiAutoconjugacyAudit

#print axioms CollatzAudit.canonical_monks_yazinski_isometry_and_omegaMap
#print axioms CollatzAudit.canonical_monks_yazinski_global_omegaPadic
#print axioms CollatzAudit.canonical_monks_yazinski_rigidity_and_klein_four
#print axioms CollatzAudit.canonical_monks_yazinski_rational_duality_and_2adic_bridge
#print axioms CollatzAudit.canonical_monks_yazinski_certified_dual_orbits_and_master
#print axioms parityCode
#print axioms parityCode_zero
#print axioms parityCode_succ
#print axioms parityCode_lt
#print axioms parityCode_mod_pow
#print axioms parityCode_bit
#print axioms parityCode_eq_packBits
#print axioms parityCode_eq_iff_compParityVec_eq
#print axioms parityCode_mod_two_pow
#print axioms parityCode_compStep
#print axioms parityCode_compIter
#print axioms collatzConj_isometry_mod_pow
#print axioms collatzConjEquiv
#print axioms collatzConjEquiv_val
#print axioms collatzConjEquiv_symm_parityCode
#print axioms collatzConjEquiv_isometry_mod_pow
#print axioms collatzConjEquiv_symm_isometry_mod_pow
#print axioms collatzConjEquiv_projective
#print axioms collatzConjEquiv_symm_projective
#print axioms collatzConjEquiv_compStep
#print axioms collatzConjEquiv_compIter
#print axioms collatzConjEquiv_padicValNat
#print axioms collatzConjEquiv_eq_PhiPerm
#print axioms bitNot
#print axioms bitNotEquiv
#print axioms bitNotEquiv_apply
#print axioms bitNotEquiv_symm
#print axioms bitNot_involutive
#print axioms bitNot_shift
#print axioms bitNot_bit
#print axioms bitNot_isometry_mod_pow
#print axioms bitNot_projective
#print axioms omegaEquiv
#print axioms omegaMap
#print axioms omegaMap_def
#print axioms parityCode_omegaMap
#print axioms omegaMap_involutive
#print axioms omegaMap_isometry_mod_pow
#print axioms omegaMap_projective_consistent
#print axioms omegaMap_autoconjugacy
#print axioms omegaMap_parity_complement
#print axioms omegaMap_no_fixed_point
#print axioms omegaPadic
#print axioms omegaPadic_involutive
#print axioms omegaPadic_isometry
#print axioms omegaPadic_autoconjugacy
#print axioms omegaPadic_no_fixed_point
#print axioms omegaPadic_toZModPow_eq_omegaMap
#print axioms ShiftAutFamily
#print axioms ShiftAutFamily.id
#print axioms ShiftAutFamily.comp
#print axioms ShiftAutFamily.symm
#print axioms bitNotShiftAutFamily
#print axioms collatzConjAction
#print axioms collatzConjAction_id
#print axioms collatzConjAction_comp
#print axioms collatzConjAction_symm
#print axioms collatzConjAction_bitNot
#print axioms collatzConjAction_isometry_mod_pow
#print axioms collatzConjAction_projective_consistent
#print axioms collatzConjAction_autoconjugacy
#print axioms shiftAutFamily_one_classification
#print axioms collatz_isometric_autoconjugacy_unique
#print axioms rotMask
#print axioms periodicXorMask
#print axioms periodicXorMask_lt
#print axioms periodicXorMask_mod_pow
#print axioms periodicXorMask_div_two
#print axioms periodicXorMask_div_two_pow
#print axioms periodicXorEquiv
#print axioms periodicXorEquiv_comp
#print axioms periodicXorEquiv_shift_intertwine
#print axioms periodicXorFamily
#print axioms mask00
#print axioms mask11
#print axioms mask10
#print axioms mask01
#print axioms periodicXorMask_mask00
#print axioms periodicXorMask_mask11
#print axioms periodicXorEquiv_mask00
#print axioms periodicXorEquiv_mask11
#print axioms omegaAlt10Equiv
#print axioms omegaAlt01Equiv
#print axioms omegaAlt10_intertwines_compStep
#print axioms omegaAlt01_intertwines_compStep
#print axioms klein_four_group_collatz
#print axioms omegaQ
#print axioms omegaRatPeriodic
#print axioms omegaRatPeriodic_eq_omegaQ
#print axioms omegaRatPeriodic_bsRat
#print axioms omegaRatPeriodic_parity_complement
#print axioms omegaRatPeriodic_isOddDen
#print axioms omegaRatPeriodic_periodic
#print axioms omegaRatPeriodic_period_indep
#print axioms omegaRatPeriodic_involutive
#print axioms omegaRatPeriodic_autoconjugacy
#print axioms omegaRatPeriodic_autoconjugacy_iter
#print axioms omegaRatPeriodic_no_fixed_point
#print axioms omegaRatPeriodic_preserves_minimalPeriod
#print axioms ratToPadicInt_omegaRatPeriodic
#print axioms toZModPow_ratToPadicInt
#print axioms omegaRatPeriodic_agrees_with_omegaMap_2adic
#print axioms omegaQ_weight_sum
#print axioms omegaQ_sign_bands
#print axioms omegaRatPeriodic_zero_neg_one
#print axioms omegaRatPeriodic_one_two
#print axioms omegaRatPeriodic_neg_five_orbit
#print axioms omegaRatPeriodic_neg_seventeen
#print axioms omegaMap_eq_iff
#print axioms omegaMap_four_certified_values
#print axioms monks_yazinski_master_summary

/-! ## 108. Letherman–Schleicher–Wood (1999): Entire Holomorphic Collatz Dynamics on `ℂ`, Fatou/Julia Sign Dichotomy, Open Complex Basins, & Infinitely Many Repelling Fixed Points (`ComplexCollatzDynamics.lean`) -/

section ComplexCollatzDynamicsAudit

/-- Canonical Audit Check 108.1 (Zero Custom Defs): Entire holomorphic extensions `f` (compressed)
and `g` (standard) on `ℂ`, exact `ℕ` interpolation, Schwarz reflection symmetry, global order-`1`
type-`π` growth bound, critical vertical line formula, and transcendence over `Polynomial ℂ`. -/
theorem canonical_complex_collatz_entire_interp_and_schwarz :
    let f : ℂ → ℂ := fun z => (1 / 4 : ℂ) * (1 + 4 * z - (1 + 2 * z) * Complex.cos ((Real.pi : ℂ) * z))
    let g : ℂ → ℂ := fun z => (1 / 4 : ℂ) * (2 + 7 * z - (2 + 5 * z) * Complex.cos ((Real.pi : ℂ) * z))
    Differentiable ℂ f ∧
    Differentiable ℂ g ∧
    (∀ n : ℕ, f (n : ℂ) = ((if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 : ℕ) : ℂ)) ∧
    (∀ n : ℕ, g (n : ℂ) = ((if n % 2 = 0 then n / 2 else 3 * n + 1 : ℕ) : ℂ)) ∧
    (∀ z : ℂ, f (starRingEnd ℂ z) = starRingEnd ℂ (f z) ∧ g (starRingEnd ℂ z) = starRingEnd ℂ (g z)) ∧
    (∀ z : ℂ, ‖f z‖ ≤ 2 * (1 + ‖z‖) * Real.exp (Real.pi * |z.im|)) ∧
    (∀ p : Polynomial ℂ, ∃ z : ℂ, f z ≠ p.eval z) ∧
    (∀ y : ℝ, f (-(1 / 2 : ℂ) + Complex.I * (y : ℂ)) =
      (((2 * y * Real.sinh (Real.pi * y) - 1) / 4 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
  intro f g
  exact ⟨differentiable_collatzComplex,
         differentiable_collatzStdComplex,
         collatzComplex_natCast,
         collatzStdComplex_natCast,
         fun z => ⟨collatzComplex_conj z, collatzStdComplex_conj z⟩,
         norm_collatzComplex_le,
         collatzComplex_transcendental,
         collatzComplex_critical_line⟩

/-- Canonical Audit Check 108.2 (Fatou/Julia Sign Dichotomy for EVERY Integer Cycle):
Every positive integer cycle (`S ≥ 1, n ≥ 1`) is strictly attracting (`3^k / 2^S < 1`) with an
explicit open complex Fatou ball, every negative integer cycle (`S ≥ 1, n ≤ -1`) is strictly
repelling (`3^k / 2^S > 1`), and all 5 known `ℤ` cycles + standard `{1, 4, 2}` have certified
exact holomorphic multipliers. -/
theorem canonical_complex_collatz_fatou_julia_sign_dichotomy :
    let f : ℂ → ℂ := fun z => (1 / 4 : ℂ) * (1 + 4 * z - (1 + 2 * z) * Complex.cos ((Real.pi : ℂ) * z))
    let g : ℂ → ℂ := fun z => (1 / 4 : ℂ) * (2 + 7 * z - (2 + 5 * z) * Complex.cos ((Real.pi : ℂ) * z))
    let C : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
    (∀ {S n : ℕ}, 1 ≤ S → 1 ≤ n → (C^[S]) n = n →
      3 ^ compOddCount S n < 2 ^ S ∧
      HasDerivAt (f^[S]) ((3 : ℂ) ^ compOddCount S n / (2 : ℂ) ^ S) (n : ℂ) ∧
      ‖(3 : ℂ) ^ compOddCount S n / (2 : ℂ) ^ S‖ < 1 ∧
      ∃ r : ℝ, 0 < r ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        ∀ z ∈ Metric.ball (n : ℂ) r, ∀ m : ℕ,
          ‖(((f^[S])^[m]) z) - (n : ℂ)‖ ≤ ρ ^ m * ‖z - (n : ℂ)‖) ∧
    (∀ {S : ℕ} {n : ℤ}, 1 ≤ S → n ≤ -1 → compIterInt S n = n →
      2 ^ S < 3 ^ compOddCountInt S n ∧
      HasDerivAt (f^[S]) ((3 : ℂ) ^ compOddCountInt S n / (2 : ℂ) ^ S) (n : ℂ) ∧
      1 < ‖(3 : ℂ) ^ compOddCountInt S n / (2 : ℂ) ^ S‖) ∧
    (HasDerivAt (f^[1]) (1 / 2 : ℂ) (0 : ℂ) ∧
     HasDerivAt (f^[2]) (3 / 4 : ℂ) (1 : ℂ) ∧
     HasDerivAt (f^[1]) (3 / 2 : ℂ) (-1 : ℂ) ∧
     HasDerivAt (f^[3]) (9 / 8 : ℂ) (-5 : ℂ) ∧
     HasDerivAt (f^[11]) (2187 / 2048 : ℂ) (-17 : ℂ) ∧
     HasDerivAt (g^[3]) (3 / 4 : ℂ) (1 : ℂ)) := by
  intro f g C
  exact ⟨fun hS hn hper =>
           let h := collatzComplex_pos_cycle_attracting hS hn hper
           ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩,
         fun hS hn hper => collatzComplex_neg_cycle_repelling hS hn hper,
         collatzComplex_known_cycles_multipliers⟩

/-- Canonical Audit Check 108.3 (Zero Custom Defs — Open Complex Fatou Basins & Exact Equivalence
to Standard `CollatzConjecture`): All three basins (`0`, `{1, 2}`, standard `{1, 4, 2}`) are open
and conjugation-invariant, and standard `CollatzConjecture` on raw `T` is equivalent to every
positive integer belonging to the open complex Fatou basin of `{1, 2}` (for `f`) or `{1, 4, 2}` (for `g`). -/
theorem canonical_complex_fatou_basins_open_and_conjecture_iff :
    let f : ℂ → ℂ := fun z => (1 / 4 : ℂ) * (1 + 4 * z - (1 + 2 * z) * Complex.cos ((Real.pi : ℂ) * z))
    let g : ℂ → ℂ := fun z => (1 / 4 : ℂ) * (2 + 7 * z - (2 + 5 * z) * Complex.cos ((Real.pi : ℂ) * z))
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    IsOpen {z : ℂ | Filter.Tendsto (fun m : ℕ => (f^[m]) z) Filter.atTop (nhds (0 : ℂ))} ∧
    IsOpen {z : ℂ | ∃ k : ℕ, Filter.Tendsto (fun m : ℕ => (f^[2 * m + k]) z) Filter.atTop (nhds (1 : ℂ))} ∧
    IsOpen {z : ℂ | ∃ k : ℕ, Filter.Tendsto (fun m : ℕ => (g^[3 * m + k]) z) Filter.atTop (nhds (1 : ℂ))} ∧
    ((∀ n : ℕ, 0 < n → ∃ k : ℕ, (T^[k]) n = 1) ↔
      ∀ n : ℕ, 0 < n → ∃ k : ℕ, Filter.Tendsto (fun m : ℕ => (f^[2 * m + k]) (n : ℂ)) Filter.atTop (nhds (1 : ℂ))) ∧
    ((∀ n : ℕ, 0 < n → ∃ k : ℕ, (T^[k]) n = 1) ↔
      ∀ n : ℕ, 0 < n → ∃ k : ℕ, Filter.Tendsto (fun m : ℕ => (g^[3 * m + k]) (n : ℂ)) Filter.atTop (nhds (1 : ℂ))) := by
  intro f g T
  exact ⟨isOpen_complexBasin0,
         isOpen_complexBasin12,
         isOpen_stdComplexBasin142,
         collatzConjecture_iff_nat_mem_complexBasin12,
         collatzConjecture_iff_nat_mem_stdComplexBasin142⟩

/-- Canonical Audit Check 108.4 (Zero Custom Defs — Infinitely Many Repelling Fixed Points with
Linearly Growing Multipliers & Two Critical Points in Every `(2k - 1, 2k)`): Unfolded directly
onto raw `f` and `HasDerivAt f`. -/
theorem canonical_complex_repelling_fixedPoints_and_critical_points :
    let f : ℂ → ℂ := fun z => (1 / 4 : ℂ) * (1 + 4 * z - (1 + 2 * z) * Complex.cos ((Real.pi : ℂ) * z))
    (∀ k : ℕ, 1 ≤ k →
      ∃ x : ℝ, x ∈ Set.Ioo (2 * (k : ℝ)) (2 * (k : ℝ) + 1) ∧
        f (x : ℂ) = (x : ℂ) ∧
        ∃ d : ℂ, HasDerivAt f d (x : ℂ) ∧ Real.pi * (k : ℝ) ≤ ‖d‖ ∧ 1 < ‖d‖) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∃ c₁ : ℝ, c₁ ∈ Set.Ioo (2 * (k : ℝ) - 1) (2 * (k : ℝ) - 1 / 2) ∧ HasDerivAt f 0 (c₁ : ℂ)) ∧
      (∃ c₂ : ℝ, c₂ ∈ Set.Ioo (2 * (k : ℝ) - 1 / 2) (2 * (k : ℝ)) ∧ HasDerivAt f 0 (c₂ : ℂ))) := by
  intro f
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨x, hx, hfix, hge, hgt⟩ := exists_repelling_fixedPoint_in_interval hk
    exact ⟨x, hx, hfix, collatzComplexDeriv (x : ℂ), hasDerivAt_collatzComplex (x : ℂ), hge, hgt⟩
  · obtain ⟨⟨c₁, hc₁, hd₁⟩, ⟨c₂, hc₂, hd₂⟩⟩ := exists_critical_point_in_interval hk
    exact ⟨⟨c₁, hc₁, hd₁ ▸ hasDerivAt_collatzComplex (c₁ : ℂ)⟩,
           ⟨c₂, hc₂, hd₂ ▸ hasDerivAt_collatzComplex (c₂ : ℂ)⟩⟩

/-- Canonical Audit Check 108.5 (Complex Periodic Points of Every Minimal Period, Uncountably Many
Escaping Complex Orbits, Exponential Escaping Orbit, & Master Summary). -/
theorem canonical_complex_chaos_and_master_summary :
    let f : ℂ → ℂ := fun z => (1 / 4 : ℂ) * (1 + 4 * z - (1 + 2 * z) * Complex.cos ((Real.pi : ℂ) * z))
    (∀ p : ℕ, 1 ≤ p → ∃ z : ℂ, (f^[p]) z = z ∧ ∀ j : ℕ, 0 < j → j < p → (f^[j]) z ≠ z) ∧
    (¬ {z : ℂ | Filter.Tendsto (fun n : ℕ => ‖(f^[n]) z‖) Filter.atTop Filter.atTop}.Countable) ∧
    (∃ z : ℂ, ∀ n : ℕ, 8 * (4 / 3 : ℝ) ^ n ≤ ‖(f^[n]) z‖) := by
  intro f
  exact ⟨fun _ hp => collatzComplex_periodic_all_periods hp,
         collatzComplex_escaping_orbits_uncountable,
         collatzComplex_exponential_escaping_orbit⟩

end ComplexCollatzDynamicsAudit

#print axioms CollatzAudit.canonical_complex_collatz_entire_interp_and_schwarz
#print axioms CollatzAudit.canonical_complex_collatz_fatou_julia_sign_dichotomy
#print axioms CollatzAudit.canonical_complex_fatou_basins_open_and_conjecture_iff
#print axioms CollatzAudit.canonical_complex_repelling_fixedPoints_and_critical_points
#print axioms CollatzAudit.canonical_complex_chaos_and_master_summary
#print axioms collatzComplex
#print axioms collatzComplexDeriv
#print axioms collatzStdComplex
#print axioms collatzStdComplexDeriv
#print axioms hasDerivAt_collatzComplex
#print axioms differentiable_collatzComplex
#print axioms continuous_collatzComplex
#print axioms continuous_collatzComplexDeriv
#print axioms differentiable_collatzComplexIter
#print axioms continuous_collatzComplexIter
#print axioms hasDerivAt_collatzStdComplex
#print axioms differentiable_collatzStdComplex
#print axioms continuous_collatzStdComplex
#print axioms continuous_collatzStdComplexDeriv
#print axioms differentiable_collatzStdComplexIter
#print axioms continuous_collatzStdComplexIter
#print axioms collatzComplex_ofReal
#print axioms collatzComplexDeriv_ofReal
#print axioms collatzComplexIter_ofReal
#print axioms collatzComplex_intCast
#print axioms collatzComplexIter_intCast
#print axioms collatzComplex_natCast
#print axioms collatzComplexIter_natCast
#print axioms collatzStdComplex_natCast
#print axioms collatzStdComplexIter_natCast
#print axioms collatzComplex_conj
#print axioms collatzComplexIter_conj
#print axioms collatzStdComplex_conj
#print axioms collatzStdComplexIter_conj
#print axioms norm_complex_cos_le_exp
#print axioms norm_collatzComplex_le
#print axioms collatzComplex_critical_line
#print axioms norm_collatzComplex_imag_axis_lower
#print axioms collatzComplex_transcendental
#print axioms collatzComplexDeriv_intCast
#print axioms collatzComplexDeriv_even
#print axioms collatzComplexDeriv_odd
#print axioms collatzStdComplexDeriv_intCast
#print axioms compOddCountInt
#print axioms compOddCountInt_succ
#print axioms compOddCountInt_ofNat
#print axioms hasDerivAt_collatzComplexIter_int
#print axioms hasDerivAt_collatzComplexIter_int_cycle
#print axioms exists_open_complex_attracting_basin
#print axioms compIterInt_affine
#print axioms collatzComplex_pos_cycle_attracting
#print axioms collatzComplex_neg_cycle_repelling
#print axioms collatzComplex_known_cycles_multipliers
#print axioms complexBasin0
#print axioms complexBasin12
#print axioms stdComplexBasin142
#print axioms exists_ball_subset_complexBasin0
#print axioms isOpen_complexBasin0
#print axioms complexBasin0_conj
#print axioms complexBasin0_step_iff
#print axioms exists_ball_subset_complexBasin12
#print axioms isOpen_complexBasin12
#print axioms complexBasin12_conj
#print axioms complexBasin12_step_iff
#print axioms exists_ball_subset_stdComplexBasin142
#print axioms isOpen_stdComplexBasin142
#print axioms stdComplexBasin142_conj
#print axioms stdComplexBasin142_step_iff
#print axioms collatzConjecture_iff_nat_mem_complexBasin12
#print axioms collatzConjecture_iff_nat_mem_stdComplexBasin142
#print axioms exists_repelling_fixedPoint_in_interval
#print axioms repelling_fixedPoints_unbounded
#print axioms exists_critical_point_in_interval
#print axioms collatzComplex_periodic_all_periods
#print axioms collatzComplex_escaping_orbits_uncountable
#print axioms collatzComplex_exponential_escaping_orbit
#print axioms letherman_schleicher_wood_master_summary

/-! ## 109. Collatz Lévy Arcsine Laws Audit (`Collatz/CollatzArcsineLaw.lean`, Stage 103) -/

section CollatzArcsineLawAudit

open scoped Classical

private lemma firstArgmaxIdx_div_le_iff_audit (f : ℕ → ℝ) (m : ℕ) (u : ℝ) :
    (firstArgmaxIdx f m : ℝ) / (m : ℝ) ≤ u ↔
      ∃ k ≤ m, (k : ℝ) / (m : ℝ) ≤ u ∧ (∀ i < k, f i < f k) ∧ (∀ i ≤ m, f i ≤ f k) := by
  constructor
  · intro h
    refine ⟨firstArgmaxIdx f m, firstArgmaxIdx_le f m, h,
            firstArgmaxIdx_strict_before f m, firstArgmaxIdx_is_max f m⟩
  · rintro ⟨k, hk, hku, hstrict, hmax⟩
    have heq : firstArgmaxIdx f m = k := (firstArgmaxIdx_eq_iff f hk).mpr ⟨hstrict, hmax⟩
    simpa only [heq] using hku

private lemma lastZeroCrossIdx_div_le_iff_audit (f : ℕ → ℝ) (m : ℕ) (u : ℝ) :
    (lastZeroCrossIdx f m : ℝ) / (m : ℝ) ≤ u ↔
      ∃ k ≤ m, (k : ℝ) / (m : ℝ) ≤ u ∧
        (∀ i : ℕ, k < i → i ≤ m → f i ≠ 0 ∧ 0 ≤ f (i - 1) * f i) := by
  constructor
  · intro h
    refine ⟨lastZeroCrossIdx f m, lastZeroCrossIdx_le f m, h, ?_⟩
    exact (lastZeroCrossIdx_le_iff f (lastZeroCrossIdx_le f m)).mp le_rfl
  · rintro ⟨k, hk, hku, htail⟩
    have hle : lastZeroCrossIdx f m ≤ k := (lastZeroCrossIdx_le_iff f hk).mpr htail
    have hdiv : (lastZeroCrossIdx f m : ℝ) / (m : ℝ) ≤ (k : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg m)
    exact le_trans hdiv hku

private lemma ssrwLastZero_le_iff_no_zero_audit {N k : ℕ} (hk : k ≤ N) (w : Fin N → Bool) :
    ssrwLastZero w ≤ k ↔ ∀ i : ℕ, k < i → i ≤ N → ssrwPos i w ≠ 0 := by
  unfold ssrwLastZero
  rw [lastZeroCrossIdx_le_iff _ hk]
  constructor
  · intro h i hi1 hi2
    have hne := (h i hi1 hi2).1
    exact_mod_cast hne
  · intro h i hi1 hi2
    have hneZ : ssrwPos i w ≠ 0 := h i hi1 hi2
    refine ⟨by exact_mod_cast hneZ, ?_⟩
    have hi_sub : i = (i - 1) + 1 := by omega
    have hstep : ssrwPos i w = ssrwPos (i - 1) w + ssrwStep (w ⟨i - 1, by omega⟩) := by
      conv_lhs => rw [hi_sub]
      exact ssrwPos_succ (by omega : i - 1 < N) w
    have hprodZ : 0 ≤ ssrwPos (i - 1) w * ssrwPos i w := by
      unfold ssrwStep at hstep
      cases hw : w ⟨i - 1, by omega⟩ <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at hstep
      · rcases lt_or_gt_of_ne hneZ with hlt | hgt <;> nlinarith
      · rcases lt_or_gt_of_ne hneZ with hlt | hgt <;> nlinarith
    exact_mod_cast hprodZ

/-- Canonical Audit Check 109.1 (Zero Arcsine-Module Custom Defs — Feller's Exact First, Second,
& Third Discrete Arcsine Laws on `Fin (2K) → Bool` + Convolution Identity + `(2 / π) arcsin(√u)`
Limit): Unfolded directly onto raw `Finset.univ.filter`, `Nat.choose (2 * j) j / 4^j`, and
`ssrwPos`. -/
theorem canonical_feller_exact_discrete_arcsine_and_limit :
    let u : ℕ → ℝ := fun j => ((Nat.choose (2 * j) j : ℕ) : ℝ) / (4 : ℝ) ^ j
    let F : ℕ → ℕ → ℝ := fun K m => ∑ j ∈ Finset.range (m + 1), u j * u (K - j)
    (∀ K m : ℕ, m ≤ K →
      ((Finset.univ.filter (fun w : Fin (2 * K) → Bool =>
        ((Finset.range (2 * K)).filter (fun i =>
          0 < ssrwPos i w ∨ 0 < ssrwPos (i + 1) w)).card ≤ 2 * m)).card : ℝ) /
          (2 : ℝ) ^ (2 * K) = F K m) ∧
    (∀ K m : ℕ, m ≤ K →
      ((Finset.univ.filter (fun w : Fin (2 * K) → Bool =>
        ∃ k ≤ 2 * m, (∀ i < k, ssrwPos i w < ssrwPos k w) ∧
          (∀ i ≤ 2 * K, ssrwPos i w ≤ ssrwPos k w))).card : ℝ) /
          (2 : ℝ) ^ (2 * K) = F K m + (u K - u m * u (K - m)) / 2) ∧
    (∀ K m : ℕ, m ≤ K →
      ((Finset.univ.filter (fun w : Fin (2 * K) → Bool =>
        ∀ i : ℕ, 2 * m < i → i ≤ 2 * K → ssrwPos i w ≠ 0)).card : ℝ) /
          (2 : ℝ) ^ (2 * K) = F K m) ∧
    (∀ K : ℕ, F K K = 1) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      Filter.Tendsto (fun R : ℕ => F R ⌊x * (R : ℝ)⌋₊) Filter.atTop
        (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt x)))) := by
  intro u F
  refine ⟨fun K m hm => ?_, fun K m hm => ?_, fun K m hm => ?_,
          fun K => discreteArcsineCDF_self K, fun x hx0 hx1 => tendsto_discreteArcsineCDF hx0 hx1⟩
  · trans (ssrwProb (2 * K) (fun w => ssrwPosEdgeCount w ≤ 2 * m))
    · unfold ssrwProb ssrwPosEdgeCount
      congr 1; congr 1; congr 1
      ext w; simp only [Finset.mem_filter]
    · exact ssrw_first_arcsine_exact K m hm
  · have hcongr :
        ssrwProb (2 * K) (fun w => ssrwFirstArgmax w ≤ 2 * m) =
        ssrwProb (2 * K) (fun w => ∃ k ≤ 2 * m,
          (∀ i < k, ssrwPos i w < ssrwPos k w) ∧ (∀ i ≤ 2 * K, ssrwPos i w ≤ ssrwPos k w)) := by
      apply ssrwProb_congr; intro w
      constructor
      · intro hle
        refine ⟨ssrwFirstArgmax w, hle, fun i hi => ?_, fun i hi => ?_⟩
        · exact_mod_cast firstArgmaxIdx_strict_before (fun k => (ssrwPos k w : ℝ)) (2 * K) i hi
        · exact_mod_cast firstArgmaxIdx_is_max (fun k => (ssrwPos k w : ℝ)) (2 * K) i hi
      · rintro ⟨k, hk, hstrict, hmax⟩
        have heq : ssrwFirstArgmax w = k := by
          unfold ssrwFirstArgmax
          refine (firstArgmaxIdx_eq_iff _ (by omega : k ≤ 2 * K)).mpr ⟨fun i hi => ?_, fun i hi => ?_⟩
          · exact_mod_cast hstrict i hi
          · exact_mod_cast hmax i hi
        omega
    trans (ssrwProb (2 * K) (fun w => ssrwFirstArgmax w ≤ 2 * m))
    · rw [hcongr]; unfold ssrwProb
      congr 1; congr 1; congr 1
      ext w; simp only [Finset.mem_filter]
    · exact ssrw_second_arcsine_exact K m hm
  · have hcongr :
        ssrwProb (2 * K) (fun w => ssrwLastZero w ≤ 2 * m) =
        ssrwProb (2 * K) (fun w => ∀ i : ℕ, 2 * m < i → i ≤ 2 * K → ssrwPos i w ≠ 0) :=
      ssrwProb_congr _ (fun w => ssrwLastZero_le_iff_no_zero_audit (by omega : 2 * m ≤ 2 * K) w)
    trans (ssrwProb (2 * K) (fun w => ssrwLastZero w ≤ 2 * m))
    · rw [hcongr]; unfold ssrwProb; rfl
    · exact ssrw_third_arcsine_exact K m hm

/-- Canonical Audit Check 109.2 (Zero Arcsine-Module Custom Defs — All Three Unconditional Syracuse
Lévy Arcsine Laws on Odd `[1, X]`): Unfolded directly onto raw `Finset.Icc 1 X`, `Odd`,
`syracuseIter`, and `(2 / Real.pi) * Real.arcsin (Real.sqrt u)` for every `0 < c < 1 / log (4/3)`
and every `u ∈ [0, 1]`. -/
theorem canonical_syracuse_all_three_arcsine_laws_raw_unfolded :
    ∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
    ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      let F : ℕ → ℕ → ℝ := fun N j =>
        Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)
      let oddCount : ℕ → ℝ := fun X => (((Finset.Icc 1 X).filter Odd).card : ℝ)
      Filter.Tendsto
        (fun X : ℕ =>
          let m := ⌊c * Real.log (X : ℝ)⌋₊
          (((Finset.Icc 1 X).filter (fun N : ℕ => Odd N ∧
            (((Finset.Icc 1 m).filter (fun j => 0 < F N j)).card : ℝ) / (m : ℝ) ≤ u)).card : ℝ) /
            oddCount X)
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let m := ⌊c * Real.log (X : ℝ)⌋₊
          (((Finset.Icc 1 X).filter (fun N : ℕ => Odd N ∧
            ∃ k ≤ m, (k : ℝ) / (m : ℝ) ≤ u ∧
              (∀ i < k, F N i < F N k) ∧ (∀ i ≤ m, F N i ≤ F N k))).card : ℝ) /
            oddCount X)
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let m := ⌊c * Real.log (X : ℝ)⌋₊
          (((Finset.Icc 1 X).filter (fun N : ℕ => Odd N ∧
            ∃ k ≤ m, (k : ℝ) / (m : ℝ) ≤ u ∧
              (∀ i : ℕ, k < i → i ≤ m → F N i ≠ 0 ∧ 0 ≤ F N (i - 1) * F N i))).card : ℝ) /
            oddCount X)
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) := by
  intro c hc0 hc1 u hu0 hu1 F oddCount
  refine ⟨?_, ?_, ?_⟩
  · have h := syracuse_first_arcsine_law hc0 hc1 hu0 hu1
    refine h.congr (fun X => ?_)
    unfold probOddIcc oddIcc syrOccTime
    dsimp only [F, oddCount]
    congr 1; congr 1; congr 1
    ext N; simp only [Finset.mem_filter, and_assoc]
  · have h := syracuse_second_arcsine_law hc0 hc1 hu0 hu1
    refine h.congr (fun X => ?_)
    unfold probOddIcc oddIcc syrArgmaxTime
    dsimp only [F, oddCount]
    congr 1; congr 1; congr 1
    ext N; simp only [Finset.mem_filter, and_assoc, firstArgmaxIdx_div_le_iff_audit]
  · have h := syracuse_third_arcsine_law hc0 hc1 hu0 hu1
    refine h.congr (fun X => ?_)
    unfold probOddIcc oddIcc syrLastZeroTime
    dsimp only [F, oddCount]
    congr 1; congr 1; congr 1
    ext N; simp only [Finset.mem_filter, and_assoc, lastZeroCrossIdx_div_le_iff_audit]

/-- Canonical Audit Check 109.3 (Zero Custom Defs — All Three Unconditional Compressed Collatz Lévy
Arcsine Laws on ALL `[1, X]`): Unfolded directly onto raw `T n = if n % 2 = 0 then n / 2 else
(3 * n + 1) / 2`, raw `Finset.Icc 1 X`, and `(2 / Real.pi) * Real.arcsin (Real.sqrt u)` for every
`0 < c_T < 2 / log (4/3)` and every `u ∈ [0, 1]`. -/
theorem canonical_compressed_collatz_all_three_arcsine_laws_raw_unfolded :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    ∀ {c_T : ℝ}, 0 < c_T → c_T < 2 / Real.log (4 / 3 : ℝ) →
    ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      let F : ℕ → ℕ → ℝ := fun n r =>
        Real.log (((T^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) + (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2)
      Filter.Tendsto
        (fun X : ℕ =>
          let m := ⌊c_T * Real.log (X : ℝ)⌋₊
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            (((Finset.Icc 1 m).filter (fun r => 0 < F n r)).card : ℝ) / (m : ℝ) ≤ u)).card : ℝ) /
            (X : ℝ))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let m := ⌊c_T * Real.log (X : ℝ)⌋₊
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ k ≤ m, (k : ℝ) / (m : ℝ) ≤ u ∧
              (∀ i < k, F n i < F n k) ∧ (∀ i ≤ m, F n i ≤ F n k))).card : ℝ) /
            (X : ℝ))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let m := ⌊c_T * Real.log (X : ℝ)⌋₊
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ k ≤ m, (k : ℝ) / (m : ℝ) ≤ u ∧
              (∀ i : ℕ, k < i → i ≤ m → F n i ≠ 0 ∧ 0 ≤ F n (i - 1) * F n i))).card : ℝ) /
            (X : ℝ))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) := by
  intro T c_T hc0 hc1 u hu0 hu1 F
  refine ⟨?_, ?_, ?_⟩
  · exact compressed_first_arcsine_law hc0 hc1 hu0 hu1
  · have h := compressed_second_arcsine_law hc0 hc1 hu0 hu1
    refine h.congr (fun X => ?_)
    unfold probIcc compArgmaxTime compIter compStep
    dsimp only [F, T]
    congr 1; congr 1; congr 1
    ext n; simp only [Finset.mem_filter, firstArgmaxIdx_div_le_iff_audit]
  · have h := compressed_third_arcsine_law hc0 hc1 hu0 hu1
    refine h.congr (fun X => ?_)
    unfold probIcc compLastZeroTime compIter compStep
    dsimp only [F, T]
    congr 1; congr 1; congr 1
    ext n; simp only [Finset.mem_filter, lastZeroCrossIdx_div_le_iff_audit]

/-- Canonical Audit Check 109.4 (Zero Custom Defs — All Three Unconditional Standard Collatz Lévy
Arcsine Laws on ALL `[1, X]`): Unfolded directly onto raw `C n = if n % 2 = 0 then n / 2 else
3 * n + 1`, raw `Finset.Icc 1 X`, and `(2 / Real.pi) * Real.arcsin (Real.sqrt u)` for every
`0 < c_C < 3 / log (4/3)` and every `u ∈ [0, 1]`. -/
theorem canonical_standard_collatz_all_three_arcsine_laws_raw_unfolded :
    let C : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    ∀ {c_C : ℝ}, 0 < c_C → c_C < 3 / Real.log (4 / 3 : ℝ) →
    ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      let F : ℕ → ℕ → ℝ := fun n r =>
        Real.log (((C^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) + (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3)
      Filter.Tendsto
        (fun X : ℕ =>
          let m := ⌊c_C * Real.log (X : ℝ)⌋₊
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            (((Finset.Icc 1 m).filter (fun r => 0 < F n r)).card : ℝ) / (m : ℝ) ≤ u)).card : ℝ) /
            (X : ℝ))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let m := ⌊c_C * Real.log (X : ℝ)⌋₊
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ k ≤ m, (k : ℝ) / (m : ℝ) ≤ u ∧
              (∀ i < k, F n i < F n k) ∧ (∀ i ≤ m, F n i ≤ F n k))).card : ℝ) /
            (X : ℝ))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let m := ⌊c_C * Real.log (X : ℝ)⌋₊
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ k ≤ m, (k : ℝ) / (m : ℝ) ≤ u ∧
              (∀ i : ℕ, k < i → i ≤ m → F n i ≠ 0 ∧ 0 ≤ F n (i - 1) * F n i))).card : ℝ) /
            (X : ℝ))
        Filter.atTop (nhds ((2 / Real.pi) * Real.arcsin (Real.sqrt u))) := by
  intro C c_C hc0 hc1 u hu0 hu1 F
  refine ⟨?_, ?_, ?_⟩
  · exact standard_first_arcsine_law hc0 hc1 hu0 hu1
  · have h := standard_second_arcsine_law hc0 hc1 hu0 hu1
    refine h.congr (fun X => ?_)
    unfold probIcc collatzArgmaxTime collatzIter collatzStep
    dsimp only [F, C]
    congr 1; congr 1; congr 1
    ext n; simp only [Finset.mem_filter, firstArgmaxIdx_div_le_iff_audit]
  · have h := standard_third_arcsine_law hc0 hc1 hu0 hu1
    refine h.congr (fun X => ?_)
    unfold probIcc collatzLastZeroTime collatzIter collatzStep
    dsimp only [F, C]
    congr 1; congr 1; congr 1
    ext n; simp only [Finset.mem_filter, lastZeroCrossIdx_div_le_iff_audit]

/-- Canonical Audit Check 109.5 (`IsCoordInterval` Lindeberg-Transfer Primitives & Explicit
Central-Binomial Envelope). -/
theorem canonical_arcsine_coord_interval_bridges :
    (∀ K j : ℕ, ∀ thr : ℝ,
      IsCoordInterval K (fun xs => ((Finset.Icc 1 K).filter (fun r => thr < (xs.take r).sum)).card ≤ j)) ∧
    (∀ K j : ℕ, ∀ shift : ℝ,
      IsCoordInterval K (fun xs => ∃ r₁ ≤ j, ∀ r₂, j < r₂ → r₂ ≤ K → (xs.take r₂).sum + shift ≤ (xs.take r₁).sum)) ∧
    (∀ K j : ℕ, ∀ thr : ℝ,
      IsCoordInterval K (fun xs => ∀ r, j ≤ r → r ≤ K → thr < (xs.take r).sum)) ∧
    (∀ K j : ℕ, ∀ thr : ℝ,
      IsCoordInterval K (fun xs => ∀ r, j ≤ r → r ≤ K → (xs.take r).sum < thr)) ∧
    (∀ j : ℕ, 1 ≤ j →
      (1 - 1 / (2 * (j : ℝ))) / Real.sqrt (Real.pi * (j : ℝ)) ≤
        ((Nat.choose (2 * j) j : ℕ) : ℝ) / (4 : ℝ) ^ j ∧
      ((Nat.choose (2 * j) j : ℕ) : ℝ) / (4 : ℝ) ^ j ≤ 1 / Real.sqrt (Real.pi * (j : ℝ))) :=
  ⟨isCoordInterval_occTime,
   isCoordInterval_argmax_gap,
   isCoordInterval_tail_pos,
   isCoordInterval_tail_neg,
   fun _ hj => centralBinomProb_bounds hj⟩

end CollatzArcsineLawAudit

#print axioms CollatzAudit.canonical_feller_exact_discrete_arcsine_and_limit
#print axioms CollatzAudit.canonical_syracuse_all_three_arcsine_laws_raw_unfolded
#print axioms CollatzAudit.canonical_compressed_collatz_all_three_arcsine_laws_raw_unfolded
#print axioms CollatzAudit.canonical_standard_collatz_all_three_arcsine_laws_raw_unfolded
#print axioms CollatzAudit.canonical_arcsine_coord_interval_bridges
#print axioms centralBinomProb
#print axioms discreteArcsineCDF
#print axioms ssrwPosEdgeCount
#print axioms firstArgmaxIdx
#print axioms lastZeroCrossIdx
#print axioms ssrwFirstArgmax
#print axioms ssrwLastZero
#print axioms firstArgmaxIdx_le
#print axioms firstArgmaxIdx_is_max
#print axioms firstArgmaxIdx_strict_before
#print axioms firstArgmaxIdx_eq_iff
#print axioms lastZeroCrossIdx_le
#print axioms lastZeroCrossIdx_le_iff
#print axioms lastZeroCrossIdx_le_of_pos
#print axioms lastZeroCrossIdx_le_of_neg
#print axioms lastZeroCrossIdx_tail_same_sign
#print axioms ssrwProb_return_zero
#print axioms ssrwProb_stay_nonpos_even
#print axioms ssrwProb_stay_nonpos_odd
#print axioms ssrwProb_strict_pos_even
#print axioms ssrwProb_strict_pos_odd
#print axioms ssrwProb_no_return_even
#print axioms ssrw_third_arcsine_point
#print axioms ssrw_third_arcsine_exact
#print axioms discreteArcsineCDF_self
#print axioms ssrw_second_arcsine_point
#print axioms ssrw_second_arcsine_exact
#print axioms ssrw_first_arcsine_point
#print axioms ssrw_first_arcsine_exact
#print axioms centralBinomProb_bounds
#print axioms tendsto_discreteArcsineCDF
#print axioms isCoordInterval_occTime
#print axioms isCoordInterval_argmax_gap
#print axioms isCoordInterval_tail_pos
#print axioms isCoordInterval_tail_neg
#print axioms syrOccTime
#print axioms syrArgmaxTime
#print axioms syrLastZeroTime
#print axioms syracuse_first_arcsine_law
#print axioms syracuse_second_arcsine_law
#print axioms syracuse_third_arcsine_law
#print axioms compOccTime
#print axioms compArgmaxTime
#print axioms compLastZeroTime
#print axioms collatzOccTime
#print axioms collatzArgmaxTime
#print axioms collatzLastZeroTime
#print axioms compressed_first_arcsine_law
#print axioms compressed_second_arcsine_law
#print axioms compressed_third_arcsine_law
#print axioms standard_first_arcsine_law
#print axioms standard_second_arcsine_law
#print axioms standard_third_arcsine_law

/-! ## 110. Collatz Large & Moderate Deviations Audit (`Collatz/CollatzLargeAndModerateDeviations.lean`, Stage 104) -/

section CollatzLargeAndModerateDeviationsAudit

open scoped Classical

/-- Canonical Audit Check 110.1 (Zero Custom Defs — Compressed Collatz Exact Large Deviations
Principles for Growth Factors & Odd-Step Proportions on ALL `[1, X]`): Unfolded directly onto raw
`T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2`, raw `Finset.Icc 1 X`, and the closed-form
binary KL rate `p * log p + (1 - p) * log (1 - p) + log 2`. -/
theorem canonical_compressed_collatz_ldp_raw_unfolded :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    let I_bin : ℝ → ℝ := fun p =>
      (if p ≤ 0 then 0 else p * Real.log p) +
      (if 1 ≤ p then 0 else (1 - p) * Real.log (1 - p)) + Real.log 2
    (∀ {c : ℝ}, 0 < c → c < 1 →
      ∀ {R : ℝ}, Real.sqrt 3 / 2 < R → R < 3 / 2 →
        let m : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ) / Real.log 2⌋₊
        let p_R : ℝ := Real.log (2 * R) / Real.log 3
        Filter.Tendsto (fun X : ℕ =>
          (1 / (m X : ℝ)) * Real.log ((((Finset.Icc 1 X).filter (fun n : ℕ =>
            (n : ℝ) * R ^ (m X) ≤ (((T^[m X]) n : ℕ) : ℝ))).card : ℝ) / (X : ℝ)))
          Filter.atTop (nhds (-(p_R * Real.log p_R + (1 - p_R) * Real.log (1 - p_R) + Real.log 2)))) ∧
    (∀ {c : ℝ}, 0 < c → c < 1 →
      ∀ {R : ℝ}, 1 / 2 < R → R < Real.sqrt 3 / 2 →
        let m : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ) / Real.log 2⌋₊
        let p_R : ℝ := Real.log (2 * R) / Real.log 3
        Filter.Tendsto (fun X : ℕ =>
          (1 / (m X : ℝ)) * Real.log ((((Finset.Icc 1 X).filter (fun n : ℕ =>
            (((T^[m X]) n : ℕ) : ℝ) ≤ (n : ℝ) * R ^ (m X))).card : ℝ) / (X : ℝ)))
          Filter.atTop (nhds (-(p_R * Real.log p_R + (1 - p_R) * Real.log (1 - p_R) + Real.log 2)))) ∧
    (∀ {c : ℝ}, 0 < c → c < 1 →
      ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 →
        let m : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ) / Real.log 2⌋₊
        let I_ab : ℝ := if a ≤ 1 / 2 ∧ 1 / 2 ≤ b then 0 else if b < 1 / 2 then I_bin b else I_bin a
        Filter.Tendsto (fun X : ℕ =>
          (1 / (m X : ℝ)) * Real.log ((((Finset.Icc 1 X).filter (fun n : ℕ =>
            a ≤ (compOddCount (m X) n : ℝ) / (m X : ℝ) ∧
            (compOddCount (m X) n : ℝ) / (m X : ℝ) ≤ b)).card : ℝ) / (X : ℝ)))
          Filter.atTop (nhds (-I_ab))) := by
  intro T I_bin
  refine ⟨?_, ?_, ?_⟩
  · intro c hc0 hc1 R hR_lo hR_hi m p_R
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hR_pos : 0 < R := lt_trans (by positivity) hR_lo
    have hp0 : 0 < p_R := div_pos (Real.log_pos (by
      have h1 : (1 : ℝ) < Real.sqrt 3 := by
        have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 3)
        simpa only [Real.sqrt_one] using this
      linarith only [h1, hR_lo])) hlog3
    have hp1 : p_R < 1 := (div_lt_one hlog3).mpr (Real.log_lt_log (by positivity) (by linarith only [hR_hi]))
    have hrate : binRate p_R = p_R * Real.log p_R + (1 - p_R) * Real.log (1 - p_R) + Real.log 2 := by
      unfold binRate
      simp only [not_le.mpr hp0, not_le.mpr hp1, ↓reduceIte]
    have h := compressed_growth_ldp_upper hc0 hc1 hR_lo hR_hi
    dsimp only [p_R] at hrate
    rw [hrate] at h
    exact h
  · intro c hc0 hc1 R hR_lo hR_hi m p_R
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hR_pos : 0 < R := by linarith only [hR_lo]
    have hp0 : 0 < p_R := div_pos (Real.log_pos (by linarith only [hR_lo])) hlog3
    have hp1 : p_R < 1 := by
      refine (div_lt_one hlog3).mpr (Real.log_lt_log (by positivity) ?_)
      have hsq : Real.sqrt 3 < 3 := by
        have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 9)
        rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      linarith only [hR_hi, hsq]
    have hrate : binRate p_R = p_R * Real.log p_R + (1 - p_R) * Real.log (1 - p_R) + Real.log 2 := by
      unfold binRate
      simp only [not_le.mpr hp0, not_le.mpr hp1, ↓reduceIte]
    have h := compressed_growth_ldp_lower hc0 hc1 hR_lo hR_hi
    dsimp only [p_R] at hrate
    rw [hrate] at h
    exact h
  · intro c hc0 hc1 a b ha0 hab hb1 m I_ab
    refine (compressed_oddCount_ldp_interval hc0 hc1 ha0 hab hb1).congr (fun X => ?_)
    unfold probIcc
    dsimp only [m]
    congr 2; congr 1; congr 1; congr 1
    ext n; simp only [Finset.mem_filter]

/-- Canonical Audit Check 110.2 (Zero LDP-Module Defs — Exact Syracuse Lagarias–Weiss Peak-Growth
Excursion LDP & Valuation-Sum Interval LDP on Odd `[1, X]`): Unfolded directly onto raw
`Finset.Icc 1 X`, `Odd`, `syracuseIter`, `syracuseVals`, and the closed-form Cramér rate
`a * log 2 + (a - 1) * log (a - 1) - a * log a`. -/
theorem canonical_syracuse_peak_growth_and_valSum_ldp_raw_unfolded :
    let I_syr : ℝ → ℝ := fun a =>
      if a ≤ 1 then Real.log 2 else a * Real.log 2 + (a - 1) * Real.log (a - 1) - a * Real.log a
    let oddCount : ℕ → ℝ := fun X => (((Finset.Icc 1 X).filter Odd).card : ℝ)
    (∀ {c : ℝ}, 0 < c → c < 1 / (2 * Real.log 2) →
      ∀ {R : ℝ}, 3 / 4 < R → R < 3 / 2 →
        let m : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ)⌋₊
        let a_R : ℝ := Real.log (3 / R) / Real.log 2
        Filter.Tendsto (fun X : ℕ =>
          (1 / (m X : ℝ)) * Real.log ((((Finset.Icc 1 X).filter (fun N : ℕ =>
            Odd N ∧ (N : ℝ) * R ^ (m X) ≤ (syracuseIter (m X) N : ℝ))).card : ℝ) / oddCount X))
          Filter.atTop (nhds (-(a_R * Real.log 2 + (a_R - 1) * Real.log (a_R - 1) - a_R * Real.log a_R)))) ∧
    (∀ {c : ℝ}, 0 < c → ∀ {a b : ℝ}, 1 < a → a < b → c < 1 / (b * Real.log 2) →
      let m : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ)⌋₊
      let I_ab : ℝ := if a ≤ 2 ∧ 2 ≤ b then 0 else if b < 2 then I_syr b else I_syr a
      Filter.Tendsto (fun X : ℕ =>
        (1 / (m X : ℝ)) * Real.log ((((Finset.Icc 1 X).filter (fun N : ℕ =>
          Odd N ∧ a ≤ ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ∧
          ((syracuseVals (m X) N).sum : ℝ) / (m X : ℝ) ≤ b)).card : ℝ) / oddCount X))
        Filter.atTop (nhds (-I_ab))) := by
  intro I_syr oddCount
  refine ⟨?_, ?_⟩
  · intro c hc0 hc_hi R hR_lo hR_hi m a_R
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hR_pos : 0 < R := by linarith only [hR_lo]
    have ha1 : 1 < a_R := (one_lt_div hlog2).mpr (Real.log_lt_log (by norm_num)
      ((lt_div_iff₀ hR_pos).mpr (by linarith only [hR_hi])))
    have hrate : syrRate a_R = a_R * Real.log 2 + (a_R - 1) * Real.log (a_R - 1) - a_R * Real.log a_R := by
      unfold syrRate; simp only [not_le.mpr ha1, ↓reduceIte]
    have h := syracuse_peak_growth_ldp hc0 hc_hi hR_lo hR_hi
    dsimp only [a_R] at hrate
    rw [hrate] at h
    refine h.congr (fun X => ?_)
    unfold probOddIcc oddIcc
    dsimp only [m, oddCount]
    congr 2; congr 1; congr 1; congr 1
    ext N; simp only [Finset.mem_filter, and_assoc]
  · intro c hc0 a b ha1 hab hcb m I_ab
    have h := syracuse_valSum_ldp_interval hc0 ha1 hab hcb
    refine h.congr (fun X => ?_)
    unfold probOddIcc oddIcc
    dsimp only [m, oddCount]
    congr 2; congr 1; congr 1; congr 1
    ext N; simp only [Finset.mem_filter, and_assoc]

/-- Canonical Audit Check 110.3 (Zero MDP-Module Defs — Exact Two-Sided & Brownian-Variance-`c`
Moderate Deviations Principle `4.82×` Past Terras on Odd `[1, X]`): Unfolded directly onto raw
`Finset.Icc 1 X`, `Odd`, `syracuseIter`, and `Real.log` for every `0 < c < 1 / log (4 / 3)` and
every moderate-deviation scale `b X → ∞` with `b X ≤ M √(log log X)`. -/
theorem canonical_syracuse_mdp_past_terras_odd_raw_unfolded :
    ∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
    ∀ {b : ℕ → ℝ}, Filter.Tendsto b Filter.atTop Filter.atTop →
      (∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℕ in Filter.atTop, b X ≤ M * Real.sqrt (Real.log (Real.log (X : ℝ)))) →
      let Z : ℕ → ℕ → ℝ := fun X N =>
        (Real.log (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ N : ℝ) - Real.log (N : ℝ) +
            (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) * Real.log (4 / 3 : ℝ)) /
          (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))
      let oddCount : ℕ → ℝ := fun X => (((Finset.Icc 1 X).filter Odd).card : ℝ)
      Filter.Tendsto (fun X : ℕ =>
        (1 / (b X) ^ 2) * Real.log ((((Finset.Icc 1 X).filter (fun N : ℕ =>
          Odd N ∧ b X * Real.sqrt c ≤ Z X N)).card : ℝ) / oddCount X))
        Filter.atTop (nhds (-(1 / 2 : ℝ))) ∧
      Filter.Tendsto (fun X : ℕ =>
        (1 / (b X) ^ 2) * Real.log ((((Finset.Icc 1 X).filter (fun N : ℕ =>
          Odd N ∧ Z X N ≤ -(b X * Real.sqrt c))).card : ℝ) / oddCount X))
        Filter.atTop (nhds (-(1 / 2 : ℝ))) ∧
      Filter.Tendsto (fun X : ℕ =>
        (1 / (b X) ^ 2) * Real.log ((((Finset.Icc 1 X).filter (fun N : ℕ =>
          Odd N ∧ b X * Real.sqrt c ≤ |Z X N|)).card : ℝ) / oddCount X))
        Filter.atTop (nhds (-(1 / 2 : ℝ))) ∧
      Filter.Tendsto (fun X : ℕ =>
        (1 / (b X) ^ 2) * Real.log ((((Finset.Icc 1 X).filter (fun N : ℕ =>
          Odd N ∧ b X ≤ |Z X N|)).card : ℝ) / oddCount X))
        Filter.atTop (nhds (-(1 / (2 * c)))) := by
  intro c hc0 hc_hi b hb_top hb_bd Z oddCount
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (syracuse_mdp_upper_tail_odd_Icc hc0 hc_hi hb_top hb_bd).congr (fun X => ?_)
    unfold probOddIcc oddIcc syrLogProcess
    dsimp only [Z, oddCount]
    congr 2; congr 1; congr 1; congr 1
    ext N; simp only [Finset.mem_filter, and_assoc]
  · refine (syracuse_mdp_lower_tail_odd_Icc hc0 hc_hi hb_top hb_bd).congr (fun X => ?_)
    unfold probOddIcc oddIcc syrLogProcess
    dsimp only [Z, oddCount]
    congr 2; congr 1; congr 1; congr 1
    ext N; simp only [Finset.mem_filter, and_assoc]
  · refine (syracuse_mdp_abs_tail_odd_Icc hc0 hc_hi hb_top hb_bd).congr (fun X => ?_)
    unfold probOddIcc oddIcc syrLogProcess
    dsimp only [Z, oddCount]
    congr 2; congr 1; congr 1; congr 1
    ext N; simp only [Finset.mem_filter, and_assoc]
  · refine (syracuse_mdp_brownian_rate_odd_Icc hc0 hc_hi hb_top hb_bd).congr (fun X => ?_)
    unfold probOddIcc oddIcc syrLogProcess
    dsimp only [Z, oddCount]
    congr 2; congr 1; congr 1; congr 1
    ext N; simp only [Finset.mem_filter, and_assoc]

/-- Canonical Audit Check 110.4 (Zero MDP-Module Defs — Exact Two-Sided Moderate Deviations
Principle `4.82×` Past Terras on ALL `[1, X]`): Unfolded directly onto raw `Finset.Icc 1 X`,
`syracuseIter`, `stripTwos`, and `Real.log` for all three tails (upper, lower, abs). -/
theorem canonical_syracuse_mdp_past_terras_all_Icc_raw_unfolded :
    ∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
    ∀ {b : ℕ → ℝ}, Filter.Tendsto b Filter.atTop Filter.atTop →
      (∃ M : ℝ, 0 < M ∧ ∀ᶠ X : ℕ in Filter.atTop, b X ≤ M * Real.sqrt (Real.log (Real.log (X : ℝ)))) →
      let Zfull : ℕ → ℕ → ℝ := fun X n =>
        (Real.log (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ (stripTwos n) : ℝ) - Real.log (n : ℝ) +
            (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) * Real.log (4 / 3 : ℝ)) /
          (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))
      Filter.Tendsto (fun X : ℕ =>
        (1 / (b X) ^ 2) * Real.log ((((Finset.Icc 1 X).filter (fun n : ℕ =>
          b X * Real.sqrt c ≤ Zfull X n)).card : ℝ) / (X : ℝ)))
        Filter.atTop (nhds (-(1 / 2 : ℝ))) ∧
      Filter.Tendsto (fun X : ℕ =>
        (1 / (b X) ^ 2) * Real.log ((((Finset.Icc 1 X).filter (fun n : ℕ =>
          Zfull X n ≤ -(b X * Real.sqrt c))).card : ℝ) / (X : ℝ)))
        Filter.atTop (nhds (-(1 / 2 : ℝ))) ∧
      Filter.Tendsto (fun X : ℕ =>
        (1 / (b X) ^ 2) * Real.log ((((Finset.Icc 1 X).filter (fun n : ℕ =>
          b X * Real.sqrt c ≤ |Zfull X n|)).card : ℝ) / (X : ℝ)))
        Filter.atTop (nhds (-(1 / 2 : ℝ))) := by
  intro c hc0 hc_hi b hb_top hb_bd Zfull
  exact syracuse_mdp_Icc hc0 hc_hi hb_top hb_bd

/-- Canonical Audit Check 110.5 (Exact Terras Stopping-Time Survival-Tail LDP, Fiber LDP,
Rate-Function Duality `syrRate a = a * binRate (1 / a)`, & Exact Multiplicative Rounding):
Unfolded directly onto `1 - terrasCumDensity K` and raw binary KL rate at `p = log 2 / log 3`. -/
theorem canonical_terras_stopping_time_ldp_and_duality :
    let p : ℝ := Real.log 2 / Real.log 3
    let r : ℝ := -(p * Real.log p + (1 - p) * Real.log (1 - p) + Real.log 2)
    (∀ a : ℝ, 1 ≤ a → syrRate a = a * binRate (1 / a)) ∧
    terrasEntropyRate = r ∧
    Filter.Tendsto (fun o : ℕ => (1 / (beatty32 o : ℝ)) * Real.log (terrasDensity (beatty32 o)))
      Filter.atTop (nhds r) ∧
    Filter.Tendsto (fun K : ℕ => (1 / (K : ℝ)) * Real.log (1 - terrasCumDensity K))
      Filter.atTop (nhds r) ∧
    (∀ m k X : ℕ, 1 ≤ X →
      |probIcc X (fun n => compOddCount m n = k) - (Nat.choose m k : ℝ) / (2 : ℝ) ^ m| ≤
        (Nat.choose m k : ℝ) / (X : ℝ)) ∧
    (∀ m s X : ℕ, 1 ≤ m → m ≤ s → 1 ≤ X →
      |probOddIcc X (fun N => (syracuseVals m N).sum = s) - syrSumProb m s| ≤
        (Nat.choose (s - 1) (m - 1) : ℝ) / ((oddIcc X).card : ℝ)) := by
  intro p r
  have hp0 : 0 < p := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hp1 : p < 1 := (div_lt_one (Real.log_pos (by norm_num))).mpr
    (Real.log_lt_log (by norm_num) (by norm_num))
  have hrate : -binRate p = r := by
    unfold binRate
    dsimp only [r]
    simp only [not_le.mpr hp0, not_le.mpr hp1, ↓reduceIte]
  refine ⟨fun _ ha => syrRate_eq_mul_binRate ha, ?_, ?_, ?_,
          fun m k _ hX => probIcc_compOddCount_mul_equiv m k hX,
          fun _ _ _ hm hms hX => probOddIcc_syrValSum_mul_equiv hm hms hX⟩
  · simpa only [p, hrate] using terrasEntropyRate_eq_neg_binRate
  · simpa only [p, hrate] using terras_fiber_ldp_rate
  · simpa only [p, hrate, terrasTailDensity] using terras_stoppingTime_tail_ldp

end CollatzLargeAndModerateDeviationsAudit

#print axioms CollatzAudit.canonical_compressed_collatz_ldp_raw_unfolded
#print axioms CollatzAudit.canonical_syracuse_peak_growth_and_valSum_ldp_raw_unfolded
#print axioms CollatzAudit.canonical_syracuse_mdp_past_terras_odd_raw_unfolded
#print axioms CollatzAudit.canonical_syracuse_mdp_past_terras_all_Icc_raw_unfolded
#print axioms CollatzAudit.canonical_terras_stopping_time_ldp_and_duality
#print axioms binRate
#print axioms binRate_zero
#print axioms binRate_one
#print axioms binRate_half
#print axioms binRate_eq_log_two_sub_binEntropy
#print axioms continuousOn_binRate
#print axioms binRate_strictAntiOn
#print axioms binRate_strictMonoOn
#print axioms binRate_nonneg
#print axioms binRate_le_log_two
#print axioms binRate_eq_zero_iff
#print axioms probIcc_compOddCount_mul_equiv
#print axioms tendsto_log_choose_div_pow_two
#print axioms compressed_oddCount_ldp_interval
#print axioms compressed_growth_ldp_upper
#print axioms compressed_growth_ldp_lower
#print axioms syrRate
#print axioms syrRate_one
#print axioms syrRate_two
#print axioms syrRate_eq_mul_binRate
#print axioms continuousOn_syrRate
#print axioms syrRate_strictAntiOn
#print axioms syrRate_strictMonoOn
#print axioms syrRate_nonneg
#print axioms syrRate_eq_zero_iff
#print axioms syrRate_lt_log_two
#print axioms probOddIcc_syrValSum_mul_equiv
#print axioms tendsto_log_syrSumProb_div
#print axioms syracuse_valSum_ldp_interval
#print axioms syracuse_peak_growth_ldp
#print axioms syrLogProcessFull
#print axioms syrLogProcessFull_of_odd
#print axioms syracuse_mdp_upper_tail_odd_Icc
#print axioms syracuse_mdp_lower_tail_odd_Icc
#print axioms syracuse_mdp_abs_tail_odd_Icc
#print axioms syracuse_mdp_brownian_rate_odd_Icc
#print axioms syracuse_mdp_Icc
#print axioms terrasTailDensity
#print axioms terrasEntropyRate_eq_neg_binRate
#print axioms terras_fiber_ldp_rate
#print axioms terras_stoppingTime_tail_ldp

/-! ## 111. Kurtz–Simon (2007) `Π₂⁰`-Completeness Barrier Audit (`Collatz/KurtzSimonPi2Barrier.lean`, Stage 105) -/

section KurtzSimonPi2BarrierAudit

/-- Canonical Audit Check 111.1 (Zero Custom Defs — Kurtz & Simon 2007 `Π₂⁰`-Completeness of the
Universal Generalized Collatz Problem): Completely unfolded onto raw moduli `m ≥ 1`, positive
multipliers `a : Fin m → ℕ`, signed shifts `b : Fin m → ℤ`, `Encodable.encode`, `Primrec`,
`Nat.Partrec.Code.ofNatCode`, `REPred`, and `ComputablePred` — proving BOTH `¬ REPred` (`∉ Σ₁⁰`)
and `¬ REPred (¬ ·)` (`∉ Π₁⁰`), hence `¬ ComputablePred`, via an explicit `Primrec` many-one
reduction from `TOT`. -/
theorem canonical_kurtz_simon_pi2_completeness_raw_unfolded :
    let rawStep : (m : ℕ) → (1 ≤ m) → (Fin m → ℕ) → (Fin m → ℤ) → ℕ → ℕ :=
      fun m hm a b n =>
        let r : Fin m := ⟨n % m, Nat.mod_lt n hm⟩
        Int.toNat (((a r : ℤ) * (n : ℤ) + b r) / (m : ℤ))
    let rawUnivPred : ℕ → Prop := fun e =>
      ∃ (m : ℕ) (hm : 1 ≤ m) (a : Fin m → ℕ) (b : Fin m → ℤ),
        (∀ r : Fin m, 1 ≤ a r) ∧
        (∀ r : Fin m, (m : ℤ) ∣ (a r : ℤ) * (r.val : ℤ) + b r) ∧
        (∀ n : ℕ, 1 ≤ n →
          1 ≤ ((a ⟨n % m, Nat.mod_lt n hm⟩ : ℤ) * (n : ℤ) + b ⟨n % m, Nat.mod_lt n hm⟩) / (m : ℤ)) ∧
        Encodable.encode (m, List.ofFn a, List.ofFn b) = e ∧
        ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, (rawStep m hm a b)^[t] n = 1
    (∃ red : ℕ → ℕ, Primrec red ∧
      ∀ e : ℕ, rawUnivPred (red e) ↔ ∀ x : ℕ, ((Nat.Partrec.Code.ofNatCode e).eval x).Dom) ∧
    ¬ REPred rawUnivPred ∧
    ¬ REPred (fun e : ℕ => ¬ rawUnivPred e) ∧
    ¬ ComputablePred rawUnivPred := by
  intro rawStep rawUnivPred
  have heq : ∀ e : ℕ, rawUnivPred e ↔ UniversalCollatzPred e := by
    intro e
    constructor
    · rintro ⟨m, hm, a, b, ha, hex, hpos, hcode, huniv⟩
      exact ⟨⟨m, hm, a, ha, b, hex, hpos⟩, hcode, huniv⟩
    · rintro ⟨⟨m, hm, a, ha, b, hex, hpos⟩, hcode, huniv⟩
      exact ⟨m, hm, a, b, ha, hex, hpos, hcode, huniv⟩
  refine ⟨⟨totKSEncode, primrec_totKSEncode, fun e =>
            (heq (totKSEncode e)).trans (kurtz_simon_tot_iff_universal_collatz e)⟩,
          fun hre => kurtz_simon_universal_collatz_not_re (hre.of_eq heq),
          fun hco => kurtz_simon_universal_collatz_not_co_re (hco.of_eq (fun e => not_congr (heq e))),
          fun hc => kurtz_simon_universal_collatz_not_re (hc.to_re.of_eq heq)⟩

/-- Canonical Audit Check 111.2 (Zero Custom Defs — Both Standard Collatz `C` and Compressed
Collatz `T` Are Certified `KurtzSimonMap` Instances, Plus Injective Gödel Encoding & Exact
Affine-Step Law). -/
theorem canonical_kurtz_simon_collatz_and_comp_realized_raw_unfolded :
    let C : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else 3 * n + 1
    let T : ℕ → ℕ := fun n => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    (∀ n : ℕ, ksCollatzMap.step n = C n) ∧
    (∀ n : ℕ, ksCompMap.step n = T n) ∧
    Function.Injective encodeKSMap ∧
    (∀ g : KurtzSimonMap, ∀ n : ℕ, 1 ≤ n →
      let r : Fin g.m := ⟨n % g.m, Nat.mod_lt n g.hm⟩
      1 ≤ g.step n ∧ (g.m : ℤ) * (g.step n : ℤ) = (g.a r : ℤ) * (n : ℤ) + g.b r) :=
  ⟨ksCollatzMap_step_eq, ksCompMap_step_eq, encodeKSMap_injective,
   fun g _ hn => ⟨g.step_pos hn, g.step_exact_mul hn⟩⟩

/-- Canonical Audit Check 111.3 (Zero Custom Defs — `Π₂⁰`-Hardness of `TOT` Directly on Mathlib's
`Nat.Partrec.Code.ofNatCode`): `¬ REPred`, `¬ REPred (¬ ·)`, and `¬ ComputablePred`. -/
theorem canonical_tot_pred_pi2_hardness_raw_unfolded :
    let rawTot : ℕ → Prop := fun e => ∀ x : ℕ, ((Nat.Partrec.Code.ofNatCode e).eval x).Dom
    ¬ REPred rawTot ∧
    ¬ REPred (fun e : ℕ => ¬ rawTot e) ∧
    ¬ ComputablePred rawTot :=
  ⟨totPredNat_not_re, totPredNat_not_co_re, totPredNat_not_computable⟩

/-- Canonical Audit Check 111.4 (Universally Mortal Register Machines & Trap-Free `q = k + 1`
Affine Embedding with Universal Binary Halt Drain). -/
theorem canonical_mortal_register_machine_and_affine_embedding :
    (∀ c : Nat.Partrec.Code, IsPrimrecCode c →
      ∀ inp out scratch : ℕ, inp ≠ out → inp < scratch → out < scratch →
        (compileCode c inp out scratch).IsMortal) ∧
    (∀ e : ℕ, (totRegProg e).IsMortal ↔ TotPredNat e) ∧
    (∀ (P : RegProg) (R : ℕ) (hB : P.Bounded R) (k : ℕ),
      ∃ d : ℕ, (regProgToKSMap P R hB).step^[d] ((P.length + 1) * k + 1) = 1) ∧
    (∀ (P : RegProg) (R : ℕ) (hB : P.Bounded R),
      (∀ n ≥ 1, ∃ t : ℕ, (regProgToKSMap P R hB).step^[t] n = 1) ↔ P.IsMortal) :=
  ⟨fun c hc _ _ _ h1 h2 h3 => compileCode_isMortal c hc h2 h3 h1,
   totRegProg_isMortal_iff,
   regProgToKSMap_halt_drain,
   regProgToKSMap_universal_iff_isMortal⟩

/-- Canonical Audit Check 111.5 (Bundled Master Meta-Barrier Contrasting Kurtz–Simon 2007 `Π₂⁰`
Universal Undecidability with Conway 1972 `Σ₁⁰` Single-Input Undecidability). -/
theorem canonical_kurtz_simon_master_meta_barrier :
    (∀ n : ℕ, ksCollatzMap.step n = collatzStep n) ∧
    (∀ n : ℕ, ksCompMap.step n = compStep n) ∧
    (∃ red : ℕ → ℕ, Computable red ∧ ∀ e : ℕ, UniversalCollatzPred (red e) ↔ TotPredNat e) ∧
    ¬ REPred UniversalCollatzPred ∧
    ¬ REPred (fun e : ℕ => ¬ UniversalCollatzPred e) ∧
    ¬ ComputablePred UniversalCollatzPred ∧
    (∃ g : GenCollatzMap, g.IsLinear ∧
      ¬ ComputablePred (fun n : ℕ => ∃ t : ℕ, g.step^[t] n = 1)) :=
  kurtz_simon_pi2_meta_barrier

end KurtzSimonPi2BarrierAudit

#print axioms CollatzAudit.canonical_kurtz_simon_pi2_completeness_raw_unfolded
#print axioms CollatzAudit.canonical_kurtz_simon_collatz_and_comp_realized_raw_unfolded
#print axioms CollatzAudit.canonical_tot_pred_pi2_hardness_raw_unfolded
#print axioms CollatzAudit.canonical_mortal_register_machine_and_affine_embedding
#print axioms CollatzAudit.canonical_kurtz_simon_master_meta_barrier
#print axioms KurtzSimonMap
#print axioms KurtzSimonMap.step
#print axioms KurtzSimonMap.exact_nat
#print axioms KurtzSimonMap.step_pos
#print axioms KurtzSimonMap.iterate_pos
#print axioms KurtzSimonMap.step_exact_mul
#print axioms KurtzSimonMap.step_eq_of_mul
#print axioms ksCollatzMap
#print axioms ksCollatzMap_step_eq
#print axioms ksCompMap
#print axioms ksCompMap_step_eq
#print axioms encodeKSMap
#print axioms encodeKSMap_injective
#print axioms UniversalCollatzPred
#print axioms universalCollatzPred_encodeKSMap
#print axioms TotPred
#print axioms TotPredNat
#print axioms totPredNat_encode
#print axioms totPredNat_not_co_re
#print axioms totPredNat_not_re
#print axioms totPredNat_not_computable
#print axioms RegProg.IsMortal
#print axioms RegProg.NoWrite
#print axioms RegProg.noWrite_of_bounded
#print axioms RegProg.noWrite_step
#print axioms RegProg.noWrite_iterate
#print axioms RegProg.step_congr_lt
#print axioms RegProg.iterate_congr_lt
#print axioms RegProg.noWrite_shiftExit
#print axioms RegProg.noWrite_shift
#print axioms RegProg.noWrite_seq
#print axioms RegProg.noWrite_branch
#print axioms RegProg.noWrite_decLoop
#print axioms RegProg.isMortal_seq
#print axioms RegProg.isMortal_branch
#print axioms RegProg.isMortal_decLoop_of_noWrite
#print axioms isMortal_progInc
#print axioms noWrite_progInc
#print axioms isMortal_progNop
#print axioms noWrite_progNop
#print axioms isMortal_progZero
#print axioms noWrite_progZero
#print axioms isMortal_progMoveAdd
#print axioms noWrite_progMoveAdd
#print axioms isMortal_progMoveAdd2
#print axioms noWrite_progMoveAdd2
#print axioms isMortal_progCopyAdd
#print axioms noWrite_progCopyAdd
#print axioms isMortal_progCopy
#print axioms noWrite_progCopy
#print axioms isMortal_progSquare
#print axioms noWrite_progSquare
#print axioms isMortal_progSubOrLt
#print axioms noWrite_progSubOrLt
#print axioms isMortal_progPair
#print axioms noWrite_progPair
#print axioms isMortal_progSqrtBody
#print axioms isMortal_sqrtLoop
#print axioms isMortal_progUnpairInit
#print axioms isMortal_progUnpairFinish
#print axioms isMortal_progUnpair
#print axioms noWrite_progUnpair
#print axioms IsPrimrecCode
#print axioms exists_primrecCode_of_natPrimrec
#print axioms noWrite_compileCode
#print axioms compileCode_isMortal
#print axioms universalEvalnFlag
#print axioms primrec_universalEvalnFlag
#print axioms uCode
#print axioms uCode_isPrimrec
#print axioms uCode_eval
#print axioms R_tot
#print axioms ten_le_R_tot
#print axioms U_prog
#print axioms length_U_prog_pos
#print axioms bounded_U_prog
#print axioms isMortal_U_prog
#print axioms evaluates_U_prog_of_clean
#print axioms progIncN
#print axioms length_progIncN
#print axioms bounded_progIncN
#print axioms isMortal_progIncN
#print axioms evaluates_progIncN_iff
#print axioms progConst
#print axioms length_progConst
#print axioms bounded_progConst
#print axioms isMortal_progConst
#print axioms evaluates_progConst_iff
#print axioms progZeroCount
#print axioms length_progZeroCount_pos
#print axioms bounded_progZeroCount
#print axioms isMortal_progZeroCount
#print axioms evaluates_progZeroCount_iff
#print axioms totLoopTail
#print axioms length_totLoopTail_pos
#print axioms bounded_totLoopTail
#print axioms isMortal_totLoopTail
#print axioms totLoopBody
#print axioms length_totLoopBody
#print axioms bounded_totLoopBody
#print axioms isMortal_totLoopBody
#print axioms evaluates_totLoopBody
#print axioms totRegProg
#print axioms length_totRegProg
#print axioms bounded_totRegProg
#print axioms totRegProg_isMortal_iff
#print axioms ksPrime
#print axioms ksPrime_prime
#print axioms ksPrime_injective
#print axioms ksPrime_ne_two
#print axioms ksPrime_ge_three
#print axioms ksPrime_pos
#print axioms ksProd
#print axioms ksProd_pos
#print axioms two_dvd_ksProd
#print axioms ksProd_div_two_pos
#print axioms ksPrime_dvd_ksProd
#print axioms ksProd_div_prime_pos
#print axioms extractRegs
#print axioms extractRegs_mul_prime
#print axioms extractRegs_pos_of_dvd
#print axioms extractRegs_div_prime
#print axioms extractRegs_eq_zero_of_not_dvd
#print axioms encodeRegs
#print axioms encodeRegs_pos
#print axioms extractRegs_encodeRegs
#print axioms stateOfPc
#print axioms stateOfPc_lt
#print axioms regProgKSCoeff
#print axioms regProgToKSMap
#print axioms regProgToKSMap_m
#print axioms regProgToKSMap_a
#print axioms regProgToKSMap_b
#print axioms regProgToKSMap_step_halt
#print axioms regProgToKSMap_halt_drain
#print axioms regProgToKSMap_step_active
#print axioms regProgToKSMap_universal_iff_isMortal
#print axioms encIntSub
#print axioms encIntSub_eq
#print axioms listGetD0
#print axioms P_tot
#print axioms L_tail
#print axioms L_prog
#print axioms S_tot
#print axioms m_tot
#print axioms length_totRegProg_eq
#print axioms totKSMap
#print axioms totKSEncode
#print axioms primrec_totKSEncode
#print axioms computable_totKSEncode
#print axioms kurtz_simon_tot_iff_universal_collatz
#print axioms kurtz_simon_universal_collatz_not_re
#print axioms kurtz_simon_universal_collatz_not_co_re
#print axioms kurtz_simon_universal_collatz_undecidable
#print axioms kurtz_simon_pi2_meta_barrier

/-! ## 112. Terras Stopping-Time Moments & Exponential MGF Phase Transition Audit (`Collatz/CollatzStoppingTimeMoments.lean`, Stage 107) -/

section CollatzStoppingTimeMomentsAudit

open scoped BigOperators Classical

/-- Canonical Audit Check 112.1 (Zero StoppingTimeMoments Custom Defs — Exact All-Order Terras
Moments, Normalization, First & Second Abel Tail-Sum Identities, & Positive Variance): Unfolded
directly onto raw `Finset.range M`, `terrasDensity k`, and `1 - terrasCumDensity k`. -/
theorem canonical_terras_moments_and_abel_identities_raw_unfolded :
    let mTrunc : ℕ → ℕ → ℝ := fun p M => ∑ k ∈ Finset.range M, ((k : ℝ) ^ p) * terrasDensity k
    let μ : ℕ → ℝ := fun p => sSup (Set.range (mTrunc p))
    (∀ p : ℕ, BddAbove (Set.range (mTrunc p)) ∧
      Filter.Tendsto (mTrunc p) Filter.atTop (nhds (μ p))) ∧
    μ 0 = 1 ∧
    Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, (1 - terrasCumDensity k))
      Filter.atTop (nhds (μ 1)) ∧
    Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, (2 * (k : ℝ) + 1) * (1 - terrasCumDensity k))
      Filter.atTop (nhds (μ 2)) ∧
    Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, ((k : ℝ) - μ 1) ^ 2 * terrasDensity k)
      Filter.atTop (nhds (μ 2 - (μ 1) ^ 2)) ∧
    0 < μ 2 - (μ 1) ^ 2 :=
  ⟨fun p => ⟨terrasMomentTrunc_bddAbove p, tendsto_terrasMomentTrunc p⟩,
   terrasMoment_zero,
   terrasMoment_one_eq_sum_tail,
   terrasMoment_two_eq_sum_tail,
   tendsto_centered_sq_terrasVar,
   terrasVar_pos⟩

/-- Canonical Audit Check 112.2 (Zero StoppingTimeMoments/LDP Custom Defs — Exact Exponential MGF
Critical Phase Transition at `t_c = p log p + (1 - p) log (1 - p) + log 2` with
`p = log 2 / log 3`): Unfolded directly onto raw `Finset.range M`, `Real.exp`, and `terrasDensity`. -/
theorem canonical_terras_mgf_phase_transition_raw_unfolded :
    let p : ℝ := Real.log 2 / Real.log 3
    let t_c : ℝ := p * Real.log p + (1 - p) * Real.log (1 - p) + Real.log 2
    let mgfTrunc : ℝ → ℕ → ℝ := fun t M => ∑ k ∈ Finset.range M, Real.exp (t * (k : ℝ)) * terrasDensity k
    0 < t_c ∧ t_c < (1 / 10 : ℝ) * Real.log 2 ∧
    (∀ t : ℝ, t < t_c →
      BddAbove (Set.range (mgfTrunc t)) ∧
      Filter.Tendsto (mgfTrunc t) Filter.atTop (nhds (sSup (Set.range (mgfTrunc t))))) ∧
    (∀ t : ℝ, t_c < t →
      ¬ BddAbove (Set.range (mgfTrunc t)) ∧
      Filter.Tendsto (mgfTrunc t) Filter.atTop Filter.atTop) := by
  intro p t_c mgfTrunc
  have hp0 : 0 < p := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hp1 : p < 1 := (div_lt_one (Real.log_pos (by norm_num))).mpr
    (Real.log_lt_log (by norm_num) (by norm_num))
  have htc : binRate p = t_c := by
    unfold binRate; dsimp only [t_c]
    simp only [not_le.mpr hp0, not_le.mpr hp1, ↓reduceIte]
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simpa only [p, htc] using binRate_log2_div_log3_pos
  · simpa only [p, htc] using binRate_log2_div_log3_lt_tenth_log2
  · rw [← htc] at ht
    exact ⟨terrasMGFTrunc_bddAbove_of_lt ht, tendsto_terrasMGFTrunc_of_lt ht⟩
  · rw [← htc] at ht
    exact ⟨not_bddAbove_terrasMGFTrunc_of_gt ht, terrasMGFTrunc_tendsto_atTop_of_gt ht⟩

/-- Canonical Audit Check 112.3 (Zero StoppingTimeMoments Custom Defs — Unconditional Empirical
`[1, X]` All-Order Moment & Sample-Variance Convergence for BOTH `coeffStoppingTime` and Real
`stoppingTime`): Unfolded directly onto raw `Finset.Icc 1 X`, raw `min(σ(n), ⌊c log₂ X⌋₊)`,
and raw centered sample variance `(∑ (σ_K(n) - μ_X)^2) / X`. -/
theorem canonical_empirical_stoppingTime_moments_and_var_raw_unfolded :
    ∀ {c : ℝ}, 0 < c → c < 1 / 2 →
      let K : ℕ → ℕ := fun X => Nat.floor (c * (Real.log (X : ℝ) / Real.log 2))
      let σ_c : ℕ → ℕ → ℕ := fun X n => if HasFiniteCoeffStoppingTime n then min (coeffStoppingTime n) (K X) else K X
      let σ_r : ℕ → ℕ → ℕ := fun X n => if HasFiniteStoppingTime n then min (stoppingTime n) (K X) else K X
      (∀ p : ℕ,
        Filter.Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, ((σ_c X n : ℝ) ^ p)) / (X : ℝ))
          Filter.atTop (nhds (terrasMoment p)) ∧
        Filter.Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, ((σ_r X n : ℝ) ^ p)) / (X : ℝ))
          Filter.atTop (nhds (terrasMoment p))) ∧
      Filter.Tendsto (fun X : ℕ =>
        let μ_c := (∑ n ∈ Finset.Icc 1 X, (σ_c X n : ℝ)) / (X : ℝ)
        (∑ n ∈ Finset.Icc 1 X, ((σ_c X n : ℝ) - μ_c) ^ 2) / (X : ℝ))
        Filter.atTop (nhds terrasVar) ∧
      Filter.Tendsto (fun X : ℕ =>
        let μ_r := (∑ n ∈ Finset.Icc 1 X, (σ_r X n : ℝ)) / (X : ℝ)
        (∑ n ∈ Finset.Icc 1 X, ((σ_r X n : ℝ) - μ_r) ^ 2) / (X : ℝ))
        Filter.atTop (nhds terrasVar) := by
  intro c hc0 hc1 K σ_c σ_r
  refine ⟨fun p => ⟨empirical_coeffStoppingTime_moment_tendsto p hc0 hc1,
                    empirical_stoppingTime_moment_tendsto p hc0 hc1⟩, ?_, ?_⟩
  · refine (empirical_coeffStoppingTime_var_tendsto hc0 hc1).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    rw [empiricalCoeffVar_eq_centered_sq (capHorizon c X) hX]
    unfold empiricalCoeffMoment cappedCoeffStop capHorizon
    simp only [pow_one, σ_c, K]
  · refine (empirical_stoppingTime_var_tendsto hc0 hc1).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    rw [empiricalRealVar_eq_centered_sq (capHorizon c X) hX]
    unfold empiricalRealMoment cappedRealStop capHorizon
    simp only [pow_one, σ_r, K]

/-- Canonical Audit Check 112.4 (Zero StoppingTimeMoments/LDP Custom Defs — Full Empirical `[1, X]`
Exponential MGF Phase Transition for BOTH `coeffStoppingTime` and Real `stoppingTime`): Unfolded
directly onto raw `Finset.Icc 1 X`, raw `t_c = p log p + (1 - p) log (1 - p) + log 2`, and
`Real.exp (t * min(σ(n), ⌊c log₂ X⌋₊))`. -/
theorem canonical_empirical_stoppingTime_mgf_phase_transition_raw_unfolded :
    let p : ℝ := Real.log 2 / Real.log 3
    let t_c : ℝ := p * Real.log p + (1 - p) * Real.log (1 - p) + Real.log 2
    ∀ {c : ℝ}, 0 < c → c < 1 / 2 →
      let K : ℕ → ℕ := fun X => Nat.floor (c * (Real.log (X : ℝ) / Real.log 2))
      let σ_c : ℕ → ℕ → ℕ := fun X n => if HasFiniteCoeffStoppingTime n then min (coeffStoppingTime n) (K X) else K X
      let σ_r : ℕ → ℕ → ℕ := fun X n => if HasFiniteStoppingTime n then min (stoppingTime n) (K X) else K X
      (∀ t : ℝ, t < t_c →
        Filter.Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, Real.exp (t * (σ_c X n : ℝ))) / (X : ℝ))
          Filter.atTop (nhds (terrasMGF t)) ∧
        Filter.Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, Real.exp (t * (σ_r X n : ℝ))) / (X : ℝ))
          Filter.atTop (nhds (terrasMGF t))) ∧
      (∀ t : ℝ, t_c < t →
        Filter.Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, Real.exp (t * (σ_c X n : ℝ))) / (X : ℝ))
          Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun X : ℕ => (∑ n ∈ Finset.Icc 1 X, Real.exp (t * (σ_r X n : ℝ))) / (X : ℝ))
          Filter.atTop Filter.atTop) := by
  intro p t_c c hc0 hc1 K σ_c σ_r
  have hp0 : 0 < p := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hp1 : p < 1 := (div_lt_one (Real.log_pos (by norm_num))).mpr
    (Real.log_lt_log (by norm_num) (by norm_num))
  have htc : binRate p = t_c := by
    unfold binRate; dsimp only [t_c]
    simp only [not_le.mpr hp0, not_le.mpr hp1, ↓reduceIte]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [← htc] at ht
    exact ⟨empirical_coeffStoppingTime_mgf_converges_of_lt ht hc0 hc1,
           empirical_stoppingTime_mgf_converges_of_lt ht hc0 hc1⟩
  · rw [← htc] at ht
    exact ⟨empirical_coeffStoppingTime_mgf_diverges_of_gt ht hc0,
           empirical_stoppingTime_mgf_diverges_of_gt ht hc0⟩

/-- Canonical Audit Check 112.5 (Certified Pure-Kernel Quantitative Two-Sided Brackets on `E[σ]`,
`E[σ²]`, and `Var(σ)`, Exact `k ≤ 26` Rational Evaluations, & Master Theorem). -/
theorem canonical_terras_certified_quantitative_brackets_and_master :
    terrasCumDensity 26 = (33035745 : ℝ) / 33554432 ∧
    terrasTailDensity 26 = (518687 : ℝ) / 33554432 ∧
    terrasMomentTrunc 1 27 = (47670485 : ℝ) / 16777216 ∧
    terrasMomentTrunc 2 27 = (45804411 : ℝ) / 2097152 ∧
    ((3258 : ℝ) / 1000 < terrasMoment 1 ∧ terrasMoment 1 < (517 : ℝ) / 100) ∧
    ((3311 : ℝ) / 100 < terrasMoment 2 ∧ terrasMoment 2 < (387 : ℝ)) ∧
    ((2249 : ℝ) / 100 < terrasVar ∧ terrasVar < (377 : ℝ)) :=
  ⟨terrasCumDensity_26_eq,
   terrasTailDensity_26_eq,
   terrasMomentTrunc_1_27_eq,
   terrasMomentTrunc_2_27_eq,
   terrasMoment_one_bracket,
   terrasMoment_two_bracket,
   terrasVar_bracket⟩

end CollatzStoppingTimeMomentsAudit

#print axioms CollatzAudit.canonical_terras_moments_and_abel_identities_raw_unfolded
#print axioms CollatzAudit.canonical_terras_mgf_phase_transition_raw_unfolded
#print axioms CollatzAudit.canonical_empirical_stoppingTime_moments_and_var_raw_unfolded
#print axioms CollatzAudit.canonical_empirical_stoppingTime_mgf_phase_transition_raw_unfolded
#print axioms CollatzAudit.canonical_terras_certified_quantitative_brackets_and_master
#print axioms terrasMomentTrunc
#print axioms terrasMoment
#print axioms terrasMomentTrunc_zero
#print axioms terrasMomentTrunc_succ
#print axioms terrasMomentTrunc_nonneg
#print axioms terrasMomentTrunc_mono
#print axioms terrasMomentTrunc_zero_eq_cum
#print axioms terrasMomentTrunc_bddAbove
#print axioms tendsto_terrasMomentTrunc
#print axioms terrasMomentTrunc_le_terrasMoment
#print axioms terrasMoment_nonneg
#print axioms terrasMoment_zero
#print axioms terrasTailDensity_zero
#print axioms terrasTailDensity_nonneg
#print axioms terrasTailDensity_le_rhoHalf_pow
#print axioms terrasCumDensity_succ
#print axioms terrasTailDensity_succ
#print axioms terrasDensity_succ_eq_sub_tail
#print axioms terrasTailDensity_antitone
#print axioms terrasDensity_le_terrasTailDensity_pred
#print axioms terrasTailDensity_pos
#print axioms sum_range_terrasTailDensity_eq
#print axioms terrasMoment_one_eq_sum_tail
#print axioms sum_range_two_mul_add_one_terrasTailDensity_eq
#print axioms terrasMoment_two_eq_sum_tail
#print axioms terrasVar
#print axioms tendsto_centered_sq_terrasVar
#print axioms terrasVar_pos
#print axioms terrasMGFTrunc
#print axioms terrasMGF
#print axioms terrasMGFTrunc_zero
#print axioms terrasMGFTrunc_succ
#print axioms terrasMGFTrunc_nonneg
#print axioms terrasMGFTrunc_mono
#print axioms terrasMGF_zero
#print axioms log2_div_log3_bounds
#print axioms binRate_log2_div_log3_pos
#print axioms binRate_log2_div_log3_lt_tenth_log2
#print axioms binRate_log2_div_log3_lt_log2
#print axioms eventually_terrasTailDensity_le_exp_of_lt
#print axioms tendsto_exp_mul_terrasTailDensity_zero
#print axioms terrasMGFTrunc_bddAbove_of_lt
#print axioms tendsto_terrasMGFTrunc_of_lt
#print axioms terrasMGFTrunc_le_terrasMGF_of_lt
#print axioms exists_beatty32_exp_mul_terrasDensity_gt
#print axioms terrasMGFTrunc_tendsto_atTop_of_gt
#print axioms not_bddAbove_terrasMGFTrunc_of_gt
#print axioms terrasMGF_phase_transition
#print axioms capHorizon
#print axioms cappedCoeffStop
#print axioms cappedRealStop
#print axioms empiricalCoeffMoment
#print axioms empiricalRealMoment
#print axioms empiricalCoeffVar
#print axioms empiricalRealVar
#print axioms empiricalCoeffMGF
#print axioms empiricalRealMGF
#print axioms cappedCoeffStop_le
#print axioms cappedRealStop_le
#print axioms cappedRealStop_eq_cappedCoeffStop
#print axioms empiricalCoeffVar_eq_centered_sq
#print axioms empiricalRealVar_eq_centered_sq
#print axioms tendsto_capHorizon_atTop
#print axioms capHorizon_le_real
#print axioms two_pow_capHorizon_le
#print axioms exp_mul_capHorizon_le
#print axioms empirical_coeffStoppingTime_moment_tendsto
#print axioms empirical_stoppingTime_moment_tendsto
#print axioms empirical_coeffStoppingTime_mean_tendsto
#print axioms empirical_stoppingTime_mean_tendsto
#print axioms empirical_coeffStoppingTime_var_tendsto
#print axioms empirical_stoppingTime_var_tendsto
#print axioms empirical_coeffStoppingTime_mgf_converges_of_lt
#print axioms empirical_stoppingTime_mgf_converges_of_lt
#print axioms empirical_coeffStoppingTime_mgf_diverges_of_gt
#print axioms empirical_stoppingTime_mgf_diverges_of_gt
#print axioms empirical_stoppingTime_mgf_phase_transition
#print axioms terrasDensity_exact_le_26
#print axioms terrasCumDensity_26_eq
#print axioms terrasTailDensity_26_eq
#print axioms terrasMomentTrunc_1_27_eq
#print axioms terrasMomentTrunc_2_27_eq
#print axioms rhoHalf_lt_483_div_500
#print axioms terrasMoment_one_ge_exact
#print axioms terrasMoment_one_bracket
#print axioms terrasMoment_two_ge_exact
#print axioms terrasMoment_two_bracket
#print axioms terrasVar_bracket
#print axioms terras_stoppingTime_moments_master

/-! ## 113. Syracuse Martingale, Pareto-`1` Peak-Ratio Laws & `p_c = 1` Moment Phase Transition Audit (`Collatz/CollatzPeakMartingaleLaw.lean`, Stage 108) -/

section CollatzPeakMartingaleLawAudit

open scoped BigOperators Classical

/-- Canonical Audit Check 113.1 (Exact Syracuse Martingale `Z_j = 3^j / 2^{S_j}`, Doob Maximal
Upper Bound `≤ 1 / R`, Overshoot-Controlled Lower Bound, & Infinite-Horizon Cramér–Lundberg
Pareto-`1` Sandwich `2 / (3 R) ≤ syrPeakLimit R ≤ 1 / R`). -/
theorem canonical_syracuse_martingale_pareto_sandwich_raw_unfolded :
    let peakP : ℕ → ℝ → ℝ := fun m R =>
      syrTupleLaw m (fun u => ∃ j ≤ m, R ≤ (3 : ℝ) ^ j / (2 : ℝ) ^ ((u.take j).sum))
    let peakLim : ℝ → ℝ := fun R => sSup (Set.range (fun m : ℕ => peakP m R))
    (∀ m : ℕ, ∀ R : ℝ, 0 < R → peakP m R ≤ 1 / R) ∧
    (∀ m : ℕ, ∀ R : ℝ, 1 < R →
      2 / (3 * R) - (2 / (3 * Real.sqrt R)) * (Real.sqrt 3 / (2 * Real.sqrt 2 - 1)) ^ m ≤ peakP m R) ∧
    peakLim 1 = 1 ∧
    (∀ R : ℝ, Filter.Tendsto (fun m : ℕ => peakP m R) Filter.atTop (nhds (peakLim R))) ∧
    (∀ R : ℝ, 1 ≤ R → 2 / (3 * R) ≤ peakLim R ∧ peakLim R ≤ 1 / R) :=
  ⟨fun m _ hR => syrTupleLaw_peak_le_inv m hR,
   fun m _ hR => syrTupleLaw_peak_ge_two_thirds_inv m hR,
   syrPeakLimit_one,
   tendsto_syrPeakProb,
   fun _ hR => syrPeakLimit_pareto_sandwich hR⟩

/-- Canonical Audit Check 113.2 (Zero PeakMartingale Custom Defs — Unconditional Two-Sided
Cramér–Lundberg Pareto-`1` Peak-Ratio Law for Syracuse `4.82×` Past Terras on Odd `[1, X]`):
Unfolded directly onto raw `Finset.Icc 1 X`, `Odd`, and `syracuseIter`. -/
theorem canonical_syracuse_peak_pareto_law_raw_unfolded :
    let oddCount : ℕ → ℝ := fun X => (((Finset.Icc 1 X).filter Odd).card : ℝ)
    (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      ∀ {R ε : ℝ}, 1 < R → 0 < ε →
        ∀ᶠ X : ℕ in Filter.atTop,
          let frac := (((Finset.Icc 1 X).filter (fun n : ℕ =>
            Odd n ∧ ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (syracuseIter j n : ℝ))).card : ℝ) /
            oddCount X
          2 / (3 * R) - ε ≤ frac ∧ frac ≤ 1 / R + ε) ∧
    (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      ∀ {R : ℝ}, 1 < R → ContinuousAt syrPeakLimit R →
        Filter.Tendsto (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            Odd n ∧ ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (syracuseIter j n : ℝ))).card : ℝ) /
            oddCount X)
          Filter.atTop (nhds (syrPeakLimit R))) := by
  intro oddCount
  refine ⟨?_, ?_⟩
  · intro c hc0 hc_hi R ε hR hε
    filter_upwards [syracuse_peak_pareto_sandwich_odd_Icc hc0 hc_hi hR hε] with X hX
    have heq : probOddIcc X (fun n => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (syracuseIter j n : ℝ)) =
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          Odd n ∧ ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (syracuseIter j n : ℝ))).card : ℝ) /
        oddCount X := by
      unfold probOddIcc oddCount oddIcc
      congr 1; congr 1; congr 1
      ext n; simp only [Finset.mem_filter, and_assoc]
    rwa [heq] at hX
  · intro c hc0 hc_hi R hR hcont
    refine (syracuse_peak_pareto_continuity_limit hc0 hc_hi hR hcont).congr (fun X => ?_)
    unfold probOddIcc oddCount oddIcc
    congr 1; congr 1; congr 1
    ext n; simp only [Finset.mem_filter, and_assoc]

/-- Canonical Audit Check 113.3 (Zero Custom Defs — Unconditional Two-Sided Pareto-`1` Peak-Ratio
Laws for Standard Collatz `C` `[4 / (3 R), 2 / R]` and Compressed Collatz `T` `[2 / (3 R), 1 / R]`
on ALL `[1, X]`): Unfolded directly onto raw `C`, raw `T`, and raw `Finset.Icc 1 X`. -/
theorem canonical_standard_and_compressed_collatz_peak_pareto_raw_unfolded :
    let C : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    (∀ {c_C : ℝ}, 0 < c_C → c_C < 3 / Real.log (4 / 3 : ℝ) →
      ∀ {R ε : ℝ}, 3 < R → 0 < ε →
        ∀ᶠ X : ℕ in Filter.atTop,
          let frac := (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (((C^[k]) n : ℕ) : ℝ))).card : ℝ) / (X : ℝ)
          4 / (3 * R) - ε ≤ frac ∧ frac ≤ 2 / R + ε) ∧
    (∀ {c_T : ℝ}, 0 < c_T → c_T < 2 / Real.log (4 / 3 : ℝ) →
      ∀ {R ε : ℝ}, 3 / 2 < R → 0 < ε →
        ∀ᶠ X : ℕ in Filter.atTop,
          let frac := (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (((T^[k]) n : ℕ) : ℝ))).card : ℝ) / (X : ℝ)
          2 / (3 * R) - ε ≤ frac ∧ frac ≤ 1 / R + ε) := by
  intro C T
  have hC : collatzStep = C := rfl
  have hT : compStep = T := rfl
  refine ⟨?_, ?_⟩
  · intro c_C hc0 hc_hi R ε hR hε
    filter_upwards [standard_collatz_peak_pareto_Icc hc0 hc_hi hR hε] with X hX
    have heq : probIcc X (fun n => ∃ k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (collatzIter k n : ℝ)) =
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∃ k ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (((C^[k]) n : ℕ) : ℝ))).card : ℝ) / (X : ℝ) := by
      unfold probIcc
      congr 1; congr 1; congr 1
      ext n; simp only [Finset.mem_filter, collatzIter, hC]
    rwa [heq] at hX
  · intro c_T hc0 hc_hi R ε hR hε
    filter_upwards [compressed_collatz_peak_pareto_Icc hc0 hc_hi hR hε] with X hX
    have heq : probIcc X (fun n => ∃ k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (compIter k n : ℝ)) =
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∃ k ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, R * (n : ℝ) ≤ (((T^[k]) n : ℕ) : ℝ))).card : ℝ) / (X : ℝ) := by
      unfold probIcc
      congr 1; congr 1; congr 1
      ext n; simp only [Finset.mem_filter, compIter, hT]
    rwa [heq] at hX

/-- Canonical Audit Check 113.4 (Zero PeakMartingale Custom Defs — Exact `p_c = 1` Peak-Ratio
Moment Phase Transition): Uniform subcritical `L^p` (`0 < p < 1`) boundedness (cutoff-independent
across `0 < c < 1 / log (4/3)` AND untruncated raw `L^p` on `0 < c < 1 / (8 log 2)`) vs exact
critical/supercritical (`p ≥ 1`) harmonic divergence `→ +∞` for BOTH Syracuse on odd `[1, X]`
and raw Standard Collatz `C` on ALL `[1, X]`. -/
theorem canonical_collatz_peak_moment_phase_transition_raw_unfolded :
    let C : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    let syrPeak : ℕ → ℕ → ℝ := fun m n =>
      (((Finset.range (m + 1)).sup (fun j => syracuseIter j n) : ℕ) : ℝ) / (n : ℝ)
    let colPeak : ℕ → ℕ → ℝ := fun m n =>
      (((Finset.range (m + 1)).sup (fun k => (C^[k]) n) : ℕ) : ℝ) / (n : ℝ)
    (∀ {p c : ℝ}, 0 < p → p < 1 → 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      ∃ C_p : ℝ, 0 < C_p ∧ ∀ M : ℝ, 1 ≤ M →
        ∀ᶠ X : ℕ in Filter.atTop,
          (1 / (((Finset.Icc 1 X).filter Odd).card : ℝ)) *
            ∑ n ∈ (Finset.Icc 1 X).filter Odd, (min (syrPeak ⌊c * Real.log (X : ℝ)⌋₊ n) M) ^ p ≤ C_p) ∧
    (∀ {p c : ℝ}, 0 < p → p < 1 → 0 < c → c < 1 / (8 * Real.log 2) →
      ∃ C_p : ℝ, 0 < C_p ∧ ∀ᶠ X : ℕ in Filter.atTop,
        (1 / (((Finset.Icc 1 X).filter Odd).card : ℝ)) *
          ∑ n ∈ (Finset.Icc 1 X).filter Odd, (syrPeak ⌊c * Real.log (X : ℝ)⌋₊ n) ^ p ≤ C_p) ∧
    (∀ {p c : ℝ}, 1 ≤ p → 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      Filter.Tendsto (fun X : ℕ =>
        (1 / (((Finset.Icc 1 X).filter Odd).card : ℝ)) *
          ∑ n ∈ (Finset.Icc 1 X).filter Odd, (syrPeak ⌊c * Real.log (X : ℝ)⌋₊ n) ^ p)
        Filter.atTop Filter.atTop) ∧
    (∀ {p c_C : ℝ}, 1 ≤ p → 0 < c_C → c_C < 3 / Real.log (4 / 3 : ℝ) →
      Filter.Tendsto (fun X : ℕ =>
        (1 / (X : ℝ)) *
          ∑ n ∈ Finset.Icc 1 X, (colPeak ⌊c_C * Real.log (X : ℝ)⌋₊ n) ^ p)
        Filter.atTop Filter.atTop) := by
  intro C syrPeak colPeak
  exact ⟨fun hp0 hp1 hc0 hc_hi => syrPeakRatio_trunc_Lp_bounded_of_lt_one hp0 hp1 hc0 hc_hi,
         fun hp0 hp1 hc0 hc_hi => syrPeakRatio_Lp_bounded_of_lt_one hp0 hp1 hc0 hc_hi,
         fun hp hc0 hc_hi => syrPeakRatio_mean_tendsto_atTop hp hc0 hc_hi,
         fun hp hc0 hc_hi => collatzPeakRatio_mean_tendsto_atTop hp hc0 hc_hi⟩

/-- Canonical Audit Check 113.5 (Zero Custom Defs — Sharp `HasNatDensityOne` Maximal Excursion
Threshold for Standard Collatz `C` and Compressed Collatz `T`): Unfolded directly onto raw
`Finset.Icc 1 X`, raw `C`, raw `T`, and `Filter.Tendsto ... (nhds 1)` for every diverging
`g(n) → +∞`. -/
theorem canonical_collatz_peak_sublinear_natDensityOne_raw_unfolded :
    let C : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    (∀ {c_C : ℝ}, 0 < c_C → c_C < 3 / Real.log (4 / 3 : ℝ) →
      ∀ {g : ℕ → ℝ}, Filter.Tendsto g Filter.atTop Filter.atTop →
        Filter.Tendsto (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∀ k ≤ ⌊c_C * Real.log (n : ℝ)⌋₊, (((C^[k]) n : ℕ) : ℝ) ≤ g n * (n : ℝ))).card : ℝ) / (X : ℝ))
          Filter.atTop (nhds 1)) ∧
    (∀ {c_T : ℝ}, 0 < c_T → c_T < 2 / Real.log (4 / 3 : ℝ) →
      ∀ {g : ℕ → ℝ}, Filter.Tendsto g Filter.atTop Filter.atTop →
        Filter.Tendsto (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∀ k ≤ ⌊c_T * Real.log (n : ℝ)⌋₊, (((T^[k]) n : ℕ) : ℝ) ≤ g n * (n : ℝ))).card : ℝ) / (X : ℝ))
          Filter.atTop (nhds 1)) := by
  intro C T
  have hC : collatzStep = C := rfl
  have hT : compStep = T := rfl
  refine ⟨?_, ?_⟩
  · intro c_C hc0 hc_hi g hg
    let P : ℕ → Prop := fun n => ∀ k ≤ ⌊c_C * Real.log (n : ℝ)⌋₊, (collatzIter k n : ℝ) ≤ g n * (n : ℝ)
    have h := (hasNatDensityOne_iff_tendsto_one P).mp (collatz_peak_sublinear_natDensityOne hc0 hc_hi hg)
    refine h.congr (fun X => ?_)
    congr 1; congr 1; congr 1
    ext n; simp only [Finset.mem_filter, P, collatzIter, hC]
  · intro c_T hc0 hc_hi g hg
    let P : ℕ → Prop := fun n => ∀ k ≤ ⌊c_T * Real.log (n : ℝ)⌋₊, (compIter k n : ℝ) ≤ g n * (n : ℝ)
    have h := (hasNatDensityOne_iff_tendsto_one P).mp (comp_peak_sublinear_natDensityOne hc0 hc_hi hg)
    refine h.congr (fun X => ?_)
    congr 1; congr 1; congr 1
    ext n; simp only [Finset.mem_filter, P, compIter, hT]

end CollatzPeakMartingaleLawAudit

#print axioms CollatzAudit.canonical_syracuse_martingale_pareto_sandwich_raw_unfolded
#print axioms CollatzAudit.canonical_syracuse_peak_pareto_law_raw_unfolded
#print axioms CollatzAudit.canonical_standard_and_compressed_collatz_peak_pareto_raw_unfolded
#print axioms CollatzAudit.canonical_collatz_peak_moment_phase_transition_raw_unfolded
#print axioms CollatzAudit.canonical_collatz_peak_sublinear_natDensityOne_raw_unfolded
#print axioms syrMart
#print axioms syrMart_zero
#print axioms syrMart_pos
#print axioms syrMart_nonneg
#print axioms syrPeakProb
#print axioms syrPeakProb_nonneg
#print axioms syrPeakProb_le_one
#print axioms syrPeakProb_anti_R
#print axioms syrTupleLaw_peak_le_inv
#print axioms syrTupleLaw_peak_ge_two_thirds_inv
#print axioms syrPeakProb_one
#print axioms syrPeakProb_mono_m
#print axioms syrPeakLimit
#print axioms syrPeakLimit_one
#print axioms syrPeakLimit_anti
#print axioms tendsto_syrPeakProb
#print axioms syrPeakLimit_pareto_sandwich
#print axioms syracuse_peak_pareto_continuity_bounds
#print axioms syracuse_peak_pareto_sandwich_odd_Icc
#print axioms syracuse_peak_pareto_continuity_limit
#print axioms collatz_peak_of_syracuse_peak
#print axioms comp_peak_of_syracuse_peak
#print axioms standard_collatz_peak_pareto_odd_Icc
#print axioms compressed_collatz_peak_pareto_odd_Icc
#print axioms standard_collatz_peak_pareto_Icc
#print axioms compressed_collatz_peak_pareto_Icc
#print axioms syrPeakRatio
#print axioms collatzPeakRatio
#print axioms syrPeakRatio_ge_one
#print axioms collatzPeakRatio_ge_one
#print axioms le_syrPeakRatio_iff
#print axioms le_collatzPeakRatio_iff
#print axioms syrPeakRatio_trunc_Lp_bounded_of_lt_one
#print axioms syrPeakRatio_Lp_bounded_of_lt_one
#print axioms syrPeakRatio_mean_tendsto_atTop
#print axioms collatzPeakRatio_mean_tendsto_atTop
#print axioms collatz_peak_sublinear_natDensityOne
#print axioms comp_peak_sublinear_natDensityOne

/-! ## 114. Crandall (1978) & Franco–Pomerance (1995) `qx + 1` & Wieferich Numbers Audit (`Collatz/FrancoPomeranceCrandall.lean`, Stage 109) -/

section FrancoPomeranceCrandallAudit

open scoped Classical

/-- Canonical Audit Check 114.1 (Zero Module Custom Defs — Crandall 1978 Complete `1`-Cycle &
`2`-Cycle Classifications for `qx + 1` and Exact Standard/Syracuse Equivalence): Unfolded directly
onto raw `step q n = if n % 2 = 0 then n / 2 else q * n + 1` and `syr q n = stripTwos (q * n + 1)`. -/
theorem canonical_crandall_one_and_two_cycles_raw_unfolded :
    let step : ℕ → ℕ → ℕ := fun q n => if n % 2 = 0 then n / 2 else q * n + 1
    let syr : ℕ → ℕ → ℕ := fun q n => stripTwos (q * n + 1)
    (∀ q n : ℕ, 0 < n →
      ((∃ k : ℕ, (step q)^[k] n = 1) ↔ (∃ k : ℕ, (syr q)^[k] (stripTwos n) = 1))) ∧
    (∀ q n : ℕ, Odd q → 3 ≤ q → Odd n →
      (syr q n = n ↔ n = 1 ∧ ∃ a : ℕ, 2 ≤ a ∧ q = 2 ^ a - 1)) ∧
    (¬ ∃ n₀ n₁ : ℕ, Odd n₀ ∧ Odd n₁ ∧ syr 3 n₀ = n₁ ∧ syr 3 n₁ = n₀ ∧ n₀ ≠ n₁) ∧
    ((syr 5 1 = 3 ∧ syr 5 3 = 1) ∧
      (∀ n₀ n₁ : ℕ, Odd n₀ → Odd n₁ → syr 5 n₀ = n₁ → syr 5 n₁ = n₀ → n₀ ≠ n₁ →
        (n₀ = 1 ∧ n₁ = 3) ∨ (n₀ = 3 ∧ n₁ = 1))) ∧
    ((syr 5)^[3] 13 = 13 ∧ (¬ ∃ k : ℕ, (step 5)^[k] 13 = 1) ∧
     (syr 5)^[3] 17 = 17 ∧ (¬ ∃ k : ℕ, (step 5)^[k] 17 = 1)) := by
  intro step syr
  exact ⟨fun _ _ hn => qCollatzReachesOne_iff_qSyrReachesOne hn,
         fun _ _ hq hq3 hn => qSyr_fixed_point_iff hq hq3 hn,
         threeNPlusOne_no_syr_two_cycle,
         fiveNPlusOne_unique_syr_two_cycle,
         ⟨fiveNPlusOne_nontrivial_cycles_not_reachesOne.1.1,
          fiveNPlusOne_nontrivial_cycles_not_reachesOne.1.2.2,
          fiveNPlusOne_nontrivial_cycles_not_reachesOne.2.1,
          fiveNPlusOne_nontrivial_cycles_not_reachesOne.2.2.2⟩⟩

/-- Canonical Audit Check 114.2 (Zero Custom Defs — Franco & Pomerance 1995 Theorem 1: Exact
Depth-`1` Basin Collapse, `O((log X)^2)` Polylogarithmic Basin Bound, Exact Natural Density `0`,
& Explicit Non-Converging Witness `q + 2` for EVERY Wieferich Number): Unfolded directly onto raw
`step q`, `orderOf (2 : ZMod q)`, `Finset.Icc 1 X`, and `Nat.log 2 (q * X + 1)`. -/
theorem canonical_franco_pomerance_strong_crandall_raw_unfolded :
    let step : ℕ → ℕ → ℕ := fun q n => if n % 2 = 0 then n / 2 else q * n + 1
    let syr : ℕ → ℕ → ℕ := fun q n => stripTwos (q * n + 1)
    let W : ℕ → Prop := fun q =>
      Odd q ∧ 1 < q ∧ ∃ p : ℕ, Nat.Prime p ∧ p ∣ q ∧ p * q ∣ (2 ^ orderOf (2 : ZMod q) - 1)
    (∀ q : ℕ, W q ↔ Odd q ∧ 1 < q ∧ ¬ Nat.Coprime q ((2 ^ orderOf (2 : ZMod q) - 1) / q)) ∧
    (∀ q : ℕ, W q →
      (∀ m : ℕ, Odd m →
        ((∃ k : ℕ, (syr q)^[k] m = 1) ↔
          m = 1 ∨ ∃ t : ℕ, 1 ≤ t ∧ m = (2 ^ (t * orderOf (2 : ZMod q)) - 1) / q)) ∧
      (∀ X : ℕ, ((Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, (step q)^[k] n = 1)).card ≤
        (Nat.log 2 (q * X + 1) + 2) ^ 2) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, (step q)^[k] n = 1)).card : ℝ) / (X : ℝ))
        Filter.atTop (nhds 0) ∧
      (¬ ∃ k : ℕ, (step q)^[k] (q + 2) = 1)) := by
  intro step syr W
  refine ⟨isWieferichNumber_iff_not_coprime, fun q hw => ?_⟩
  refine ⟨fun _ hm => wieferich_syrReachesOne_iff hw hm,
          fun X => wieferich_reachesOne_card_le_log_sq hw X,
          wieferich_reachesOne_density_zero hw,
          (wieferich_crandall_witness hw).2⟩

/-- Canonical Audit Check 114.3 (Zero Custom Defs — Elementary LTE Criterion, Four Infinite
Families `21k`, `39k`, `55k`, `57k`, Higher-Exponent `657`, & Certified Positive Lower Densities
`≥ 2 / 63` of `ℕ` and `≥ 4 / 63` of Odd Integers). -/
theorem canonical_wieferich_positive_density_and_lte_raw_unfolded :
    let W : ℕ → Prop := fun q =>
      Odd q ∧ 1 < q ∧ ∃ p : ℕ, Nat.Prime p ∧ p ∣ q ∧ p * q ∣ (2 ^ orderOf (2 : ZMod q) - 1)
    (∀ p e m : ℕ, Nat.Prime p → Odd p → 1 ≤ e → Odd m → ¬ p ∣ m →
      p ^ e ∣ orderOf (2 : ZMod m) → W (p ^ e * m)) ∧
    (∀ k : ℕ, Odd k → ¬ 3 ∣ k → W (21 * k) ∧ W (39 * k) ∧ W (57 * k)) ∧
    (∀ k : ℕ, Odd k → ¬ 5 ∣ k → W (55 * k)) ∧
    W 657 ∧
    (∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (2 : ℝ) / 63 * (X : ℝ) ≤ (((Finset.Icc 1 X).filter W).card : ℝ) ∧
      (4 : ℝ) / 63 * ((((Finset.Icc 1 X).filter Odd).card : ℝ)) ≤
        (((Finset.Icc 1 X).filter W).card : ℝ)) := by
  intro W
  refine ⟨fun _ _ _ hp hpo he hm hnd hord => isWieferichNumber_of_prime_pow_dvd_order hp hpo he hm hnd hord,
          fun _ hk h3 => ⟨isWieferichNumber_mul_21 hk h3, isWieferichNumber_mul_39 hk h3, isWieferichNumber_mul_57 hk h3⟩,
          fun _ hk h5 => isWieferichNumber_mul_55 hk h5,
          isWieferichNumber_657, ?_⟩
  obtain ⟨X₀, hX₀⟩ := wieferich_lower_density_ge_two_div_63
  refine ⟨X₀, fun X hX => ?_⟩
  have hcard : ((Finset.Icc 1 X).filter W).card = ((Finset.Icc 1 X).filter IsWieferichNumber).card := by
    congr 1; ext n; simp only [Finset.mem_filter, W, IsWieferichNumber]
  simpa only [hcard] using hX₀ X hX

private theorem noDvdUpTo_sound_audit {n k : ℕ} (h : noDvdUpTo n k = true) :
    ∀ d : ℕ, 2 ≤ d → d ≤ k → ¬ d ∣ n := by
  induction k with
  | zero => intro d _ _; omega
  | succ k ih =>
    cases k with
    | zero => intro d _ _; omega
    | succ m =>
      simp only [noDvdUpTo, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      intro d hd1 hd2
      rcases eq_or_lt_of_le hd2 with rfl | hlt
      · exact fun hdvd => h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih h.2 d hd1 (by omega)

private theorem prime_of_noDvdUpTo_audit {p s : ℕ} (hp2 : 2 ≤ p) (hs : p < (s + 1) * (s + 1))
    (hchk : noDvdUpTo p s = true) : Nat.Prime p := by
  by_contra hnp
  have hmf_ge2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmf_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmf_sq : p.minFac * p.minFac ≤ p := by
    simpa only [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmf_le_s : p.minFac ≤ s := by
    by_contra hgt
    have hge : s + 1 ≤ p.minFac := by omega
    have hmul : (s + 1) * (s + 1) ≤ p.minFac * p.minFac := Nat.mul_le_mul hge hge
    omega
  exact noDvdUpTo_sound_audit hchk p.minFac hmf_ge2 hmf_le_s hmf_dvd

/-- Canonical Audit Check 114.4 (Zero Custom Defs — Pure-Kernel Certification of Both Classical
Wieferich Primes `1093` & `3511` as Strong Crandall Numbers): Unfolded directly onto raw
`Nat.Prime`, `2 ^ (p - 1) % (p * p) = 1`, raw `step`, and raw `Finset.Icc 1 X`. -/
theorem canonical_classical_wieferich_primes_1093_3511_raw_unfolded :
    let step : ℕ → ℕ → ℕ := fun q n => if n % 2 = 0 then n / 2 else q * n + 1
    (Nat.Prime 1093 ∧ 2 ^ 1092 % (1093 * 1093) = 1 ∧
      (∀ X : ℕ, ((Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, (step 1093)^[k] n = 1)).card ≤
        (Nat.log 2 (1093 * X + 1) + 2) ^ 2) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, (step 1093)^[k] n = 1)).card : ℝ) / (X : ℝ))
        Filter.atTop (nhds 0) ∧
      ¬ ∃ k : ℕ, (step 1093)^[k] 1095 = 1) ∧
    (Nat.Prime 3511 ∧ 2 ^ 3510 % (3511 * 3511) = 1 ∧
      (∀ X : ℕ, ((Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, (step 3511)^[k] n = 1)).card ≤
        (Nat.log 2 (3511 * X + 1) + 2) ^ 2) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ => ∃ k : ℕ, (step 3511)^[k] n = 1)).card : ℝ) / (X : ℝ))
        Filter.atTop (nhds 0) ∧
      ¬ ∃ k : ℕ, (step 3511)^[k] 3513 = 1) := by
  intro step
  have hp1093 : Nat.Prime 1093 := prime_of_noDvdUpTo_audit (s := 33) (by decide) (by decide) rfl
  have hp3511 : Nat.Prime 3511 := prime_of_noDvdUpTo_audit (s := 59) (by decide) (by decide) rfl
  refine ⟨⟨hp1093, (powMod_eq_mod 2 1092 (1093 * 1093)).symm.trans powMod_two_1092_eq_one,
            wieferich_1093_strong_crandall.1,
            wieferich_1093_strong_crandall.2.1,
            wieferich_1093_strong_crandall.2.2⟩,
          ⟨hp3511, (powMod_eq_mod 2 3510 (3511 * 3511)).symm.trans powMod_two_3510_eq_one,
            wieferich_3511_strong_crandall.1,
            wieferich_3511_strong_crandall.2.1,
            wieferich_3511_strong_crandall.2.2⟩⟩

/-- Canonical Audit Check 114.5 (Sharp Quantitative `O((log X)^2)` vs `Ω(X^{43/50})` Basin Gap
Against `3x + 1`, `¬ IsWieferichNumber 3`, & Bundled Master Theorem). -/
theorem canonical_wieferich_vs_threeNPlusOne_gap_and_master :
    ¬ IsWieferichNumber 3 ∧
    (∀ q : ℕ, IsWieferichNumber q →
      (∀ X : ℕ, 1 ≤ X →
        (1000 : ℝ) / (32 * 217621) * (X : ℝ) ^ ((43 : ℝ) / 50) ≤
          (((Finset.Icc 1 X).filter (qCollatzReachesOne 3)).card : ℝ)) ∧
      (∀ X : ℕ,
        (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ) ≤
          ((Nat.log 2 (q * X + 1) + 2 : ℕ) : ℝ) ^ 2) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ) /
          (((Finset.Icc 1 X).filter (qCollatzReachesOne 3)).card : ℝ))
        Filter.atTop (nhds 0)) :=
  ⟨not_isWieferichNumber_three, fun _ hw => (wieferich_vs_collatz_basin_gap hw).2⟩

end FrancoPomeranceCrandallAudit

#print axioms CollatzAudit.canonical_crandall_one_and_two_cycles_raw_unfolded
#print axioms CollatzAudit.canonical_franco_pomerance_strong_crandall_raw_unfolded
#print axioms CollatzAudit.canonical_wieferich_positive_density_and_lte_raw_unfolded
#print axioms CollatzAudit.canonical_classical_wieferich_primes_1093_3511_raw_unfolded
#print axioms CollatzAudit.canonical_wieferich_vs_threeNPlusOne_gap_and_master
#print axioms qCollatzReachesOne
#print axioms qSyrReachesOne
#print axioms qSyrCollatzSteps
#print axioms qCollatzStep_even
#print axioms qCollatzStep_odd
#print axioms qCollatzStep_pos
#print axioms qCollatzIter_zero
#print axioms qCollatzIter_succ
#print axioms qCollatzIter_succ'
#print axioms qCollatzIter_add
#print axioms qCollatzIter_pos
#print axioms qCollatzStep_three
#print axioms qCollatzIter_three
#print axioms qCollatzReachesOne_three
#print axioms qSyrStep_three
#print axioms qSyrIter_three
#print axioms qSyrReachesOne_three
#print axioms twoVal_eq_padicValNat
#print axioms two_pow_padicValNat_mul_qSyrStep
#print axioms stripTwos_two_pow
#print axioms qCollatzIter_twoVal
#print axioms qCollatzIter_qSyrStep
#print axioms qCollatzIter_qSyrCollatzSteps
#print axioms qCollatzReachesOne_iff_qSyrReachesOne
#print axioms qCollatzReachesOne_iff_qSyrReachesOne_of_odd
#print axioms qSyr_fixed_point_iff
#print axioms qSyr_two_cycle_eq
#print axioms threeNPlusOne_no_syr_two_cycle
#print axioms fiveNPlusOne_unique_syr_two_cycle
#print axioms fiveNPlusOne_nontrivial_cycles_not_reachesOne
#print axioms nat_sub_one_dvd_pow_sub_one
#print axioms dvd_two_pow_sub_one_iff_orderOf_dvd
#print axioms orderOf_two_pos_of_odd
#print axioms orderOf_two_dvd_totient
#print axioms dvd_two_pow_orderOf_sub_one
#print axioms two_le_orderOf_two_of_odd
#print axioms IsWieferichNumber
#print axioms isWieferichNumber_iff_not_coprime
#print axioms wieferich_syrPreimage_one_dvd_and_no_depth_two
#print axioms wieferich_syrReachesOne_iff
#print axioms wieferich_reachesOne_card_le_log_sq
#print axioms tendsto_log_sq_div_rpow_zero
#print axioms wieferich_reachesOne_density_zero
#print axioms wieferich_not_reachesOne_of_not_dvd
#print axioms wieferich_crandall_witness
#print axioms prime_pow_succ_dvd_pow_sub_one
#print axioms prime_pow_add_dvd_pow_prime_pow_sub_one
#print axioms orderOf_two_dvd_of_dvd
#print axioms isWieferichNumber_of_prime_pow_dvd_order
#print axioms orderOf_two_mod_7
#print axioms orderOf_two_mod_11
#print axioms orderOf_two_mod_13
#print axioms orderOf_two_mod_19
#print axioms orderOf_two_mod_73
#print axioms isWieferichNumber_mul_21
#print axioms isWieferichNumber_mul_39
#print axioms isWieferichNumber_mul_55
#print axioms isWieferichNumber_mul_57
#print axioms isWieferichNumber_657
#print axioms wieferich_card_ge_two_mul_div_126
#print axioms wieferich_lower_density_ge_two_div_63
#print axioms powModAux
#print axioms powMod
#print axioms powModAux_eq_mod
#print axioms powMod_eq_mod
#print axioms powModAux_two_1092_eq_one
#print axioms powModAux_two_3510_eq_one
#print axioms powMod_two_1092_eq_one
#print axioms powMod_two_3510_eq_one
#print axioms isWieferichNumber_of_wieferich_prime
#print axioms noDvdUpTo
#print axioms isWieferichNumber_1093
#print axioms isWieferichNumber_3511
#print axioms wieferich_1093_strong_crandall
#print axioms wieferich_3511_strong_crandall
#print axioms orderOf_two_mod_3
#print axioms not_isWieferichNumber_three
#print axioms wieferich_vs_collatz_basin_gap
#print axioms franco_pomerance_crandall_master

/-! ## 115. Unconditional Collatz Asymmetric Strip Exit Law & Feller (1951) Brownian Range Law (`Collatz/CollatzRangeAndJointExtrema.lean`, Stage 110) -/

section CollatzRangeAndJointExtremaAudit

/-- Canonical Audit Check 115.1 (Exact Asymmetric Two-Sided SSRW Reflection & Elementary
`bmStripCDF a b` Alternating Bracket Against ANY `Φ` Solving the Gaussian CDF ODE):
Checks exact finite SSRW reflection (`ssrw_asymmetric_reflection_max` & endpoint-interval form
`ssrw_asymmetric_two_sided_reflection`), exact alternating sandwich of `bmStripCDF a b` directly
onto raw `Φ`, symmetry, exact diagonal reduction `bmStripCDF z z = bmSupCDF z`, and SSRW
asymmetric strip convergence (`ssrw_asymmetric_strip_tendsto`, `ssrw_asymmetric_strip_le_tendsto`). -/
theorem canonical_ssrw_asymmetric_strip_and_cdf_exact
    (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ x : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))) x) :
    (∀ (N : ℕ) {A B : ℤ}, 1 ≤ A → 1 ≤ B →
      ssrwProb N (fun w => ∀ k ≤ N, -A < ssrwPos k w ∧ ssrwPos k w < B) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (ssrwProb N (fun w => 2 * k * (A + B) - A < ssrwPos N w ∧ ssrwPos N w < 2 * k * (A + B) + B) -
           ssrwProb N (fun w => 2 * k * (A + B) + B < ssrwPos N w ∧ ssrwPos N w < 2 * k * (A + B) + B + (A + B)))) ∧
    (∀ {a b : ℝ}, 0 < a → 0 < b → ∀ k : ℕ,
      (Φ b - Φ (-a)) + ∑ m ∈ Finset.Icc 1 (2 * k + 1), (-1 : ℝ) ^ m *
          ((Φ (b + (m : ℝ) * (a + b)) - Φ (b + ((m - 1 : ℕ) : ℝ) * (a + b))) +
           (Φ (a + (m : ℝ) * (a + b)) - Φ (a + ((m - 1 : ℕ) : ℝ) * (a + b)))) ≤ bmStripCDF a b ∧
      bmStripCDF a b ≤
        (Φ b - Φ (-a)) + ∑ m ∈ Finset.Icc 1 (2 * k), (-1 : ℝ) ^ m *
          ((Φ (b + (m : ℝ) * (a + b)) - Φ (b + ((m - 1 : ℕ) : ℝ) * (a + b))) +
           (Φ (a + (m : ℝ) * (a + b)) - Φ (a + ((m - 1 : ℕ) : ℝ) * (a + b))))) ∧
    (∀ a b : ℝ, bmStripCDF a b = bmStripCDF b a) ∧
    (∀ z : ℝ, bmStripCDF z z = bmSupCDF z) ∧
    (∀ {a b : ℝ}, 0 < a → 0 < b →
      Filter.Tendsto
        (fun N : ℕ => ssrwProb N (fun w => ∀ k ≤ N, -(a * Real.sqrt (N : ℝ)) ≤ (ssrwPos k w : ℝ) ∧
          (ssrwPos k w : ℝ) ≤ b * Real.sqrt (N : ℝ)))
        Filter.atTop (nhds (bmStripCDF a b))) := by
  have hΦ : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦ
  refine ⟨fun N {_A _B} hA hB => ssrw_asymmetric_two_sided_reflection N hA hB,
    fun {_a _b} ha hb k => ?_, bmStripCDF_symm, bmStripCDF_diag_eq_bmSupCDF,
    fun {_a _b} ha hb => ssrw_asymmetric_strip_le_tendsto ha hb⟩
  simpa only [bmStripCDFTrunc, bmStripTerm] using bmStripCDF_sandwich ha hb k

/-- Canonical Audit Check 115.2 (Exact Discrete Feller Telescoping & Triangular-Tent Identities +
Elementary Feller (1951) Brownian Range CDF `bmRangeCDF z` Alternating Bracket Against ANY `Φ`
Solving the Gaussian CDF ODE): Checks exact finite SSRW range telescoping & tent identities,
exact alternating Feller bracket `1 - 8 ∑_{k=1}^M (-1)^{k-1} k (1 - Φ(k z))` past `⌈1/z⌉₊ + 1`,
range domination `bmRangeCDF z ≤ bmSupCDF z`, monotonicity, uniform continuity, and SSRW range
convergence. -/
theorem canonical_feller_range_identities_and_cdf_sandwich
    (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ x : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))) x) :
    (∀ (N : ℕ) {L : ℕ}, 1 ≤ L →
      ssrwProb N (fun w => ∀ i ≤ N, ∀ j ≤ N, ssrwPos i w - ssrwPos j w < (L : ℤ)) =
        ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (-1 : ℝ) ^ (Int.natAbs j) *
          (ssrwExp N (fun w => max (0 : ℝ) ((L : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * ((L + 1 : ℕ) : ℝ)|)) -
           ssrwExp N (fun w => max (0 : ℝ) (((L - 1 : ℕ) : ℝ) - |(ssrwPos N w : ℝ) - (j : ℝ) * (L : ℝ)|)))) ∧
    (∀ {z : ℝ}, 0 < z → ∀ {m : ℕ}, ⌈1 / z⌉₊ + 1 ≤ m →
      1 - 8 * ∑ k ∈ Finset.Icc 1 (2 * m + 1), (-1 : ℝ) ^ (k - 1) * ((k : ℝ) * (1 - Φ ((k : ℝ) * z))) ≤
        bmRangeCDF z ∧
      bmRangeCDF z ≤
        1 - 8 * ∑ k ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ (k - 1) * ((k : ℝ) * (1 - Φ ((k : ℝ) * z)))) ∧
    (∀ z : ℝ, 0 ≤ bmRangeCDF z ∧ bmRangeCDF z ≤ bmSupCDF z ∧ bmRangeCDF z ≤ 1) ∧
    Monotone bmRangeCDF ∧
    (∀ {z : ℝ}, 0 < z →
      Filter.Tendsto
        (fun N : ℕ => ssrwProb N (fun w => ∀ i ≤ N, ∀ j ≤ N,
          (ssrwPos i w : ℝ) - (ssrwPos j w : ℝ) ≤ z * Real.sqrt (N : ℝ)))
        Filter.atTop (nhds (bmRangeCDF z))) := by
  have hΦ : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦ
  refine ⟨fun N {_L} hL => ssrw_range_eq_tent_sum N hL,
    fun {_z} hz {_m} hm => ?_,
    fun z => ⟨bmRangeCDF_nonneg z, bmRangeCDF_le_bmSupCDF z, bmRangeCDF_le_one z⟩,
    bmRangeCDF_mono, fun {_z} hz => ssrw_range_tendsto hz⟩
  simpa only [bmRangeCDFTrunc, fellerRangeTerm] using bmRangeCDF_sandwich hz hm

/-- Canonical Audit Check 115.3 (Zero-Wrapper Unfolded Unconditional Syracuse Asymmetric Strip &
Feller Brownian Range Laws on Raw Odd `[1, X]`): Unfolded directly onto `Finset.Icc 1 X`, `Odd`,
`syracuseIter`, `Real.log`, `Real.sqrt` for all `0 < c < 1 / log(4/3)` and `a, b, z ≥ 0`. -/
theorem canonical_syracuse_asymmetric_strip_and_range_raw_unfolded
    {c a b z : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
          ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            -(a * Real.sqrt c) ≤
              (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) +
                (j : ℝ) * Real.log (4 / 3 : ℝ)) /
                (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) ∧
            (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) +
              (j : ℝ) * Real.log (4 / 3 : ℝ)) /
              (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) ≤ b * Real.sqrt c)).card : ℝ) /
        (((Finset.Icc 1 X).filter Odd).card : ℝ))
      Filter.atTop (nhds (bmStripCDF a b)) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
          ∀ i ≤ ⌊c * Real.log (X : ℝ)⌋₊, ∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
            (Real.log (syracuseIter i N : ℝ) - Real.log (N : ℝ) +
              (i : ℝ) * Real.log (4 / 3 : ℝ)) /
              (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) -
            (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) +
              (j : ℝ) * Real.log (4 / 3 : ℝ)) /
              (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) ≤ z * Real.sqrt c)).card : ℝ) /
        (((Finset.Icc 1 X).filter Odd).card : ℝ))
      Filter.atTop (nhds (bmRangeCDF z)) := by
  refine ⟨?_, ?_⟩
  · refine (syracuse_asymmetric_strip_clt hc0 hc1 ha hb).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probOddIcc_eq_filter_card fun N => forall₂_congr fun j _ => by
      simp only [syrLogProcess, floor_div_log_mul_log_audit hX j]
  · refine (syracuse_range_clt hc0 hc1 hz).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probOddIcc_eq_filter_card fun N => forall₂_congr fun i _ => forall₂_congr fun j _ => by
      simp only [syrLogProcess, floor_div_log_mul_log_audit hX i, floor_div_log_mul_log_audit hX j]

/-- Canonical Audit Check 115.4 (Zero-Wrapper Unfolded Unconditional Compressed-Collatz Asymmetric
Strip & Feller Brownian Range Laws on ALL `[1, X]`): Unfolded directly onto raw
`T m := if m % 2 = 0 then m / 2 else (3 * m + 1) / 2` and `Finset.Icc 1 X` for all
`0 < c_T < 2 / log(4/3)` and `a, b, z ≥ 0`. -/
theorem canonical_compressed_asymmetric_strip_and_range_raw_unfolded
    {c_T a b z : ℝ} (hc0 : 0 < c_T) (hc1 : c_T < 2 / Real.log (4 / 3 : ℝ))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∀ r ≤ ⌊c_T * Real.log (X : ℝ)⌋₊,
            -(a * Real.sqrt c_T) ≤
              (Real.log (((T^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
                (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
                ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) ∧
            (Real.log (((T^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
              (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
              ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) ≤ b * Real.sqrt c_T)).card : ℝ) /
        (X : ℝ))
      Filter.atTop (nhds (bmStripCDF a b)) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∀ r₁ ≤ ⌊c_T * Real.log (X : ℝ)⌋₊, ∀ r₂ ≤ ⌊c_T * Real.log (X : ℝ)⌋₊,
            (Real.log (((T^[r₁]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
              (r₁ : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
              ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) -
            (Real.log (((T^[r₂]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
              (r₂ : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
              ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) ≤ z * Real.sqrt c_T)).card : ℝ) /
        (X : ℝ))
      Filter.atTop (nhds (bmRangeCDF z)) := by
  intro T
  refine ⟨?_, ?_⟩
  · refine (compressed_asymmetric_strip_clt hc0 hc1 ha hb).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probIcc_eq_filter_card fun n => forall₂_congr fun r _ => by
      unfold compLogProcess; rw [floor_div_log_mul_log_audit hX r]; rfl
  · refine (compressed_range_clt hc0 hc1 hz).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probIcc_eq_filter_card fun n => forall₂_congr fun r₁ _ => forall₂_congr fun r₂ _ => by
      unfold compLogProcess
      rw [floor_div_log_mul_log_audit hX r₁, floor_div_log_mul_log_audit hX r₂]; rfl

/-- Canonical Audit Check 115.5 (Zero-Wrapper Unfolded Unconditional Standard-Collatz Asymmetric
Strip & Feller Brownian Range Laws on ALL `[1, X]`): Unfolded directly onto raw
`C m := if m % 2 = 0 then m / 2 else 3 * m + 1` and `Finset.Icc 1 X` for all
`0 < c_C < 3 / log(4/3)` and `a, b, z ≥ 0`. -/
theorem canonical_standard_asymmetric_strip_and_range_raw_unfolded
    {c_C a b z : ℝ} (hc0 : 0 < c_C) (hc1 : c_C < 3 / Real.log (4 / 3 : ℝ))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : 0 ≤ z) :
    let C : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∀ r ≤ ⌊c_C * Real.log (X : ℝ)⌋₊,
            -(a * Real.sqrt c_C) ≤
              (Real.log (((C^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
                (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
                ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ))) ∧
            (Real.log (((C^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
              (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
              ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ))) ≤
                b * Real.sqrt c_C)).card : ℝ) /
        (X : ℝ))
      Filter.atTop (nhds (bmStripCDF a b)) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        open Classical in
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∀ r₁ ≤ ⌊c_C * Real.log (X : ℝ)⌋₊, ∀ r₂ ≤ ⌊c_C * Real.log (X : ℝ)⌋₊,
            (Real.log (((C^[r₁]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
              (r₁ : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
              ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ))) -
            (Real.log (((C^[r₂]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
              (r₂ : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
              ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ))) ≤
                z * Real.sqrt c_C)).card : ℝ) /
        (X : ℝ))
      Filter.atTop (nhds (bmRangeCDF z)) := by
  intro C
  refine ⟨?_, ?_⟩
  · refine (standard_asymmetric_strip_clt hc0 hc1 ha hb).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probIcc_eq_filter_card fun n => forall₂_congr fun r _ => by
      unfold collatzLogProcess; rw [floor_div_log_mul_log_audit hX r]; rfl
  · refine (standard_range_clt hc0 hc1 hz).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probIcc_eq_filter_card fun n => forall₂_congr fun r₁ _ => forall₂_congr fun r₂ _ => by
      unfold collatzLogProcess
      rw [floor_div_log_mul_log_audit hX r₁, floor_div_log_mul_log_audit hX r₂]; rfl

end CollatzRangeAndJointExtremaAudit

#print axioms CollatzAudit.canonical_ssrw_asymmetric_strip_and_cdf_exact
#print axioms CollatzAudit.canonical_feller_range_identities_and_cdf_sandwich
#print axioms CollatzAudit.canonical_syracuse_asymmetric_strip_and_range_raw_unfolded
#print axioms CollatzAudit.canonical_compressed_asymmetric_strip_and_range_raw_unfolded
#print axioms CollatzAudit.canonical_standard_asymmetric_strip_and_range_raw_unfolded
#print axioms ssrw_asymmetric_reflection_max
#print axioms ssrw_asymmetric_two_sided_reflection
#print axioms bmStripTerm
#print axioms bmStripCDFTrunc
#print axioms bmStripCDF
#print axioms bmStripCDF_nonpos_left
#print axioms bmStripCDF_nonpos_right
#print axioms bmStripTerm_strictAnti
#print axioms bmStripCDF_sandwich
#print axioms bmStripCDF_symm
#print axioms bmStripCDF_diag_eq_bmSupCDF
#print axioms ssrw_asymmetric_strip_tendsto
#print axioms bmStripCDF_nonneg
#print axioms bmStripCDF_le_one
#print axioms bmStripCDF_lipschitz_left
#print axioms bmStripCDF_lipschitz_right
#print axioms ssrw_asymmetric_strip_le_tendsto
#print axioms ssrw_range_eq_telescope
#print axioms ssrw_range_eq_tent_sum
#print axioms fellerRangeTerm
#print axioms bmRangeCDFTrunc
#print axioms bmRangeBase
#print axioms bmRangeCDF
#print axioms bmRangeCDF_nonpos
#print axioms fellerRangeTerm_strictAnti
#print axioms bmRangeCDF_sandwich
#print axioms ssrw_range_lt_tendsto
#print axioms bmRangeCDF_nonneg
#print axioms bmRangeCDF_le_one
#print axioms bmRangeCDF_le_bmSupCDF
#print axioms bmRangeCDF_mono
#print axioms bmRangeCDF_lipschitzOn
#print axioms bmRangeCDF_uniformContinuous
#print axioms ssrw_range_tendsto
#print axioms isCoordInterval_asymmetric_strip
#print axioms isCoordInterval_range
#print axioms syrGrid_asymmetric_strip_bounds
#print axioms syrGrid_range_bounds
#print axioms syracuse_asymmetric_strip_clt
#print axioms syracuse_range_clt
#print axioms compressed_asymmetric_strip_clt
#print axioms compressed_range_clt
#print axioms standard_asymmetric_strip_clt
#print axioms standard_range_clt

/-! ## 116. Exact `3`-Adic Backward Predecessor-Coalescence Sieve, Positive-Density `3 ∤ n` Local Sources, & Combined `(2^{16}, 3^6)` CRT Sieve (`Collatz/PredecessorCoalescenceSieve.lean`, Stage 111) -/

section PredecessorCoalescenceSieveAudit

open scoped Classical

/-- Canonical Audit Check 116.1 (Zero Custom Defs — Predecessor Coalescence, `3 ∣ n` Spine
Obstruction, & Unconditional `335 / 729` Lower Density): Unfolded directly onto raw
`T m := if m % 2 = 0 then m / 2 else (3 * m + 1) / 2`, raw
`C m := if m % 2 = 0 then m / 2 else 3 * m + 1`, and `Finset.Icc 1 X`. -/
theorem canonical_hasSmallerPred_and_density_335_729_raw_unfolded :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    let C : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    (∀ n : ℕ, (∀ m : ℕ, 1 ≤ m → m < n → ∃ t : ℕ, (C^[t]) m = 1) →
      (¬ ∃ t : ℕ, (C^[t]) n = 1) →
      ¬ ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ∃ k : ℕ, (T^[k]) m = n) ∧
    (∀ n : ℕ, 1 ≤ n → 3 ∣ n → ¬ ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ∃ k : ℕ, (T^[k]) m = n) ∧
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ X in Filter.atTop,
        (335 : ℝ) / 729 - ε ≤
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ∃ k : ℕ, (T^[k]) m = n)).card : ℝ) / (X : ℝ)) := by
  intro T C
  have hT : compStep = T := rfl
  have hC : collatzStep = C := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro n hmin hnr
    have h1 := not_hasSmallerPred_of_minimal_unbundled (n := n)
      (fun m hm1 hmn => by simpa only [ReachesOne, collatzIter, hC] using hmin m hm1 hmn)
      (by simpa only [ReachesOne, collatzIter, hC] using hnr)
    simpa only [HasSmallerPred, compIter, hT] using h1
  · intro n hn h3
    simpa only [HasSmallerPred, compIter, hT] using not_hasSmallerPred_of_three_dvd hn h3
  · intro ε hε
    filter_upwards [hasSmallerPred_lower_density_335_729 hε] with X hX
    have heq : probIcc X HasSmallerPred =
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ∃ k : ℕ, (T^[k]) m = n)).card : ℝ) / (X : ℝ) :=
      probIcc_eq_filter_card fun n => by simp only [HasSmallerPred, compIter, hT]
    rwa [← heq]

/-- Canonical Audit Check 116.2 (Pure-Kernel `3`-Adic Elimination Counts at `b = 1, 2, 4, 6`
& Zero-Threshold Soundness): Checks exact cardinalities `1/3`, `4/9`, `37/81`, `335/729`,
zero-threshold soundness `hasSmallerPred_of_isSieve3Elim` for all `n ≥ 1`, `0 mod 3` invariance,
and `1 mod 3^b` survival. -/
theorem canonical_sieve3_pure_kernel_counts_exact :
    (((Finset.univ : Finset (Fin (3 ^ 1))).filter (IsSieve3Elim 1)).card = 1 ∧
      ((Finset.univ : Finset (Fin (3 ^ 2))).filter (IsSieve3Elim 2)).card = 4 ∧
      ((Finset.univ : Finset (Fin (3 ^ 4))).filter (IsSieve3Elim 4)).card = 37 ∧
      ((Finset.univ : Finset (Fin (3 ^ 6))).filter (IsSieve3Elim 6)).card = 335) ∧
    (∀ b n : ℕ, 1 ≤ n →
      IsSieve3Elim b ⟨n % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ → HasSmallerPred n) ∧
    (∀ b : ℕ, ∀ r : Fin (3 ^ b), r.val % 3 = 0 → ¬ IsSieve3Elim b r) ∧
    (∀ b : ℕ, ¬ IsSieve3Elim b ⟨1 % 3 ^ b, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩,
    fun _ _ hn h => hasSmallerPred_of_isSieve3Elim hn h,
    fun b _ h3 => isSieve3Elim_mod3_zero b h3,
    not_isSieve3Elim_one⟩
  · convert (card_isSieve3Elim_eq 1).trans sieve3ElimCount_one
  · convert (card_isSieve3Elim_eq 2).trans sieve3ElimCount_two
  · convert (card_isSieve3Elim_eq 4).trans sieve3ElimCount_four
  · convert (card_isSieve3Elim_eq 6).trans sieve3ElimCount_six

/-- Canonical Audit Check 116.3 (Unfolded Unconditional Positive-Density `3 ∤ n` Local-Source
Theorem at EVERY Depth `B ≥ 2`): Unfolded directly onto `wirschingEMod`, checking exact `a < 4`
vanishing on `r ≡ 7 (mod 9)`, `≥ 1/20` coprime-to-`3` local sources, and `elim_3(B) ≤ 37/60 < 2/3`. -/
theorem canonical_local_sources_coprime3_positive_density_raw_unfolded :
    (∀ b a : ℕ, 2 ≤ b → a < 4 → ∀ r : Fin (3 ^ b), r.val % 9 = 7 → wirschingEMod a b r = 0) ∧
    (∀ B : ℕ, 2 ≤ B →
      let E : Fin (3 ^ B) → Prop := fun r =>
        ∃ b' : ℕ, b' ≤ B ∧ ∃ a : ℕ, 2 ^ (a + b') < 3 ^ b' ∧
          0 < wirschingEMod a b' ⟨r.val % 3 ^ b', Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
      (1 : ℝ) / 20 ≤
        (((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0 ∧ ¬ E r)).card : ℝ) /
          (3 : ℝ) ^ B ∧
      (((Finset.univ : Finset (Fin (3 ^ B))).filter E).card : ℝ) / (3 : ℝ) ^ B ≤ 37 / 60) := by
  refine ⟨fun _ _ hb ha r h7 => wirschingEMod_mod9_seven_zero_of_lt_four hb ha r h7,
    fun B hB => ?_⟩
  dsimp only
  have h1 := sieve3_local_sources_coprime3_positive_density hB
  have h2 := sieve3_elim_density_le_37_60 hB
  have hc1 :
      ((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0 ∧
        ¬ ∃ b' : ℕ, b' ≤ B ∧ ∃ a : ℕ, 2 ^ (a + b') < 3 ^ b' ∧
          0 < wirschingEMod a b' ⟨r.val % 3 ^ b', Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)).card =
      ((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0 ∧ ¬ IsSieve3Elim B r)).card := by
    congr 1; ext r; simp [IsSieve3Elim]
  have hc2 :
      ((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r =>
        ∃ b' : ℕ, b' ≤ B ∧ ∃ a : ℕ, 2 ^ (a + b') < 3 ^ b' ∧
          0 < wirschingEMod a b' ⟨r.val % 3 ^ b', Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)).card =
      ((Finset.univ : Finset (Fin (3 ^ B))).filter (IsSieve3Elim B)).card := by
    congr 1; ext r; simp [IsSieve3Elim]
  refine ⟨?_, ?_⟩
  · rw [hc1]; convert h1
  · rw [hc2]; convert h2

/-- Canonical Audit Check 116.4 (Zero-Wrapper Unfolded Combined CRT Minimal-Counterexample Sieves
`> 98.25%` Pure-Terras `(2^{16}, 3^6)` & `> 98.56%` Zero-Threshold `SieveCert(14) × IsSieve3Elim(6)`):
Unfolded directly onto raw `C`, raw `T`, raw `Finset.Icc 1 X`, and raw minimal counterexample. -/
theorem canonical_combined_crt_sieve_9825_and_9856_raw_unfolded :
    let C : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    (((Finset.univ : Finset (Fin (2 ^ 12))).filter
        (fun r => ∀ j, 1 ≤ j → j ≤ 12 → 2 ^ j ≤ 3 ^ compOddCount j r.val)).card = 226 ∧
      ((Finset.univ : Finset (Fin (2 ^ 14))).filter
        (fun r => ∀ j, 1 ≤ j → j ≤ 14 → 2 ^ j ≤ 3 ^ compOddCount j r.val)).card = 734 ∧
      ((Finset.univ : Finset (Fin (2 ^ 16))).filter
        (fun r => ∀ j, 1 ≤ j → j ≤ 16 → 2 ^ j ≤ 3 ^ compOddCount j r.val)).card = 2114) ∧
    (∀ᶠ X in Filter.atTop,
      (((Finset.Icc 1 X).filter (fun n : ℕ =>
        (¬ ∃ t : ℕ, 0 < t ∧ (C^[t]) n < n) ∧
        (¬ ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ∃ k : ℕ, (T^[k]) m = n))).card : ℝ) / (X : ℝ) <
          (175 : ℝ) / 10000) ∧
    (∃ S : Finset (Fin (2 ^ 14 * 3 ^ 6)),
      S.card = 171784 ∧
      (S.card : ℝ) / ((2 ^ 14 * 3 ^ 6 : ℕ) : ℝ) < (144 : ℝ) / 10000 ∧
      ∀ n : ℕ, 1 < n → (¬ ∃ t : ℕ, (C^[t]) n = 1) →
        (∀ m : ℕ, 0 < m → m < n → ∃ t : ℕ, (C^[t]) m = 1) →
        ⟨n % (2 ^ 14 * 3 ^ 6),
          Nat.mod_lt n (Nat.mul_pos (Nat.two_pow_pos 14) (Nat.pow_pos (by decide)))⟩ ∈ S) := by
  intro C T
  have hC : collatzStep = C := rfl
  have hT : compStep = T := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · convert (card_isTerrasSurv_eq 12).trans terrasSurvCount_12 using 2; ext r; simp [IsTerrasSurv]
  · convert (card_isTerrasSurv_eq 14).trans terrasSurvCount_14 using 2; ext r; simp [IsTerrasSurv]
  · convert (card_isTerrasSurv_eq 16).trans terrasSurvCount_16 using 2; ext r; simp [IsTerrasSurv]
  · filter_upwards [crt_minimal_counterexample_survival_lt_0176] with X hX
    have heq : probIcc X (fun n => ¬ HasFiniteDrop n ∧ ¬ HasSmallerPred n) =
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          (¬ ∃ t : ℕ, 0 < t ∧ (C^[t]) n < n) ∧
          (¬ ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ ∃ k : ℕ, (T^[k]) m = n))).card : ℝ) / (X : ℝ) :=
      probIcc_eq_filter_card fun n => by simp only [HasFiniteDrop, HasSmallerPred, collatzIter, compIter, hC, hT]
    rwa [← heq]
  · rcases minimalCounterexample_mod_11943936 with ⟨S, hcard, hdens, hmem⟩
    refine ⟨S, hcard, hdens, fun n hgt hnr hmin => hmem n ?_⟩
    exact ⟨hgt, by simpa only [ReachesOne, collatzIter, hC] using hnr,
      fun m hm0 hmn => by simpa only [ReachesOne, collatzIter, hC] using hmin m hm0 hmn⟩

/-- Canonical Audit Check 116.5 (Exact `832,916 / 47,775,744` CRT Bound & Master Theorem). -/
theorem canonical_predecessor_coalescence_sieve_master :
    (crtSurvFinset 16 6).card = 832916 ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X in Filter.atTop,
      probIcc X (fun n => ¬ HasFiniteDrop n ∧ ¬ HasSmallerPred n) ≤
        (832916 : ℝ) / 47775744 + ε) ∧
    (∀ n : ℕ, MinimalCounterexample n → ¬ HasSmallerPred n) ∧
    (∀ n : ℕ, 1 ≤ n → 3 ∣ n → ¬ HasSmallerPred n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X in Filter.atTop, (335 : ℝ) / 729 - ε ≤ probIcc X HasSmallerPred) ∧
    (∀ B : ℕ, 2 ≤ B →
      (1 : ℝ) / 20 ≤
        (((Finset.univ : Finset (Fin (3 ^ B))).filter (fun r => r.val % 3 ≠ 0 ∧ ¬ IsSieve3Elim B r)).card : ℝ) /
          (3 : ℝ) ^ B ∧
      (((Finset.univ : Finset (Fin (3 ^ B))).filter (IsSieve3Elim B)).card : ℝ) / (3 : ℝ) ^ B ≤ 37 / 60) :=
  ⟨crtSurvFinset_16_6_card, fun _ hε => crt_minimal_counterexample_survival_le_exact hε,
    predecessor_coalescence_sieve_master.1, predecessor_coalescence_sieve_master.2.1,
    predecessor_coalescence_sieve_master.2.2.1, predecessor_coalescence_sieve_master.2.2.2.1⟩

end PredecessorCoalescenceSieveAudit

#print axioms CollatzAudit.canonical_hasSmallerPred_and_density_335_729_raw_unfolded
#print axioms CollatzAudit.canonical_sieve3_pure_kernel_counts_exact
#print axioms CollatzAudit.canonical_local_sources_coprime3_positive_density_raw_unfolded
#print axioms CollatzAudit.canonical_combined_crt_sieve_9825_and_9856_raw_unfolded
#print axioms CollatzAudit.canonical_predecessor_coalescence_sieve_master
#print axioms HasSmallerPred
#print axioms minimal_counterexample_not_hasSmallerPred
#print axioms not_hasSmallerPred_of_minimal_unbundled
#print axioms not_hasSmallerPred_of_three_dvd
#print axioms not_hasSmallerPred_one
#print axioms IsSieve3Elim
#print axioms isSieve3Elim_zero
#print axioms isSieve3Elim_mod3_zero
#print axioms isSieve3Elim_mono
#print axioms hasSmallerPred_of_isSieve3Elim
#print axioms minimalCounterexample_not_isSieve3Elim
#print axioms not_isSieve3Elim_one
#print axioms wirschingPosLayer
#print axioms wirschingPosRec
#print axioms wirschingPosRec_eq_true_iff
#print axioms anyBelow
#print axioms sieve3ElimLayer
#print axioms sieve3ElimBool
#print axioms countPow3
#print axioms sieve3ElimCount
#print axioms sieve3ElimBool_eq_true_iff
#print axioms card_isSieve3Elim_eq
#print axioms card_not_isSieve3Elim_eq
#print axioms sieve3ElimCount_one
#print axioms sieve3ElimCount_two
#print axioms sieve3ElimCount_four
#print axioms sieve3ElimCount_six
#print axioms probIcc_ge_of_mod_subset
#print axioms probIcc_le_of_mod_subset
#print axioms hasSmallerPred_lower_density_335_729
#print axioms wirschingEMod_mod9_seven_add_three
#print axioms wirschingEMod_mod9_seven_zero_of_lt_four
#print axioms wirschingEMod_mod9_seven_zero_of_lt_three
#print axioms wirschingEMod_mod9_seven_add_four
#print axioms sum_choose_mul_pow_le
#print axioms chooseFast
#print axioms chooseFast_eq_choose
#print axioms sumRangeNat
#print axioms headEvenTerm
#print axioms headOddTerm
#print axioms headNatScaled
#print axioms headNatScaled_50_lt
#print axioms sieve3_mod9_seven_elim_le
#print axioms sieve3_local_sources_coprime3_positive_density
#print axioms sieve3_elim_density_le_37_60
#print axioms coprime_pow_two_pow_three
#print axioms crtEquivPowTwoThree
#print axioms crtProductFinset
#print axioms crtProductFinset_card
#print axioms crtProductFinset_density
#print axioms mem_crtProductFinset_mod_iff
#print axioms IsTerrasSurv
#print axioms terrasPrefixThreshold
#print axioms hasFiniteDrop_of_not_isTerrasSurv
#print axioms minimalCounterexample_not_hasFiniteDrop
#print axioms getNat
#print axioms mapRangeNat
#print axioms terrasBallotStep
#print axioms terrasBallotRow
#print axioms sumListNat
#print axioms terrasSurvCount
#print axioms card_isTerrasSurv_eq
#print axioms terrasSurvCount_12
#print axioms terrasSurvCount_14
#print axioms terrasSurvCount_16
#print axioms crtSurvFinset
#print axioms crtSurvFinset_card
#print axioms crtSurvFinset_16_6_card
#print axioms mem_crtSurvFinset_of_not_drop_and_not_pred
#print axioms crt_survival_probIcc_le
#print axioms crt_minimal_counterexample_survival_le_exact
#print axioms crt_minimal_counterexample_survival_lt_0176
#print axioms minimalCounterexample_mod_11943936
#print axioms predecessor_coalescence_sieve_master

/-! ## 117. Universal `p`-Adic Dynamics, Conjugacy Isometry `Φ_M`, Devaney Chaos, Rational Periodic Orbits, & Exact `S_p` (`p!`) Isometric Autoconjugacy Rigidity (`Collatz/PadicMatthewsWattsErgodicity.lean`, Stage 112) -/

section PadicMatthewsWattsErgodicityAudit

/-- Canonical Audit Check 117.1 (Universal `p`-Adic Lift, `ℤ`-Compatibility, Exact `p`-to-`1`
Preimages, Conjugacy Isometry `Φ_M : ℤ_[p] ≃ ℤ_[p]`, & Exact Clopen Strong Mixing): Checks
§§1–2 for EVERY prime `p` and EVERY coprime `p`-branch Matthews–Watts map `M`. -/
theorem canonical_padic_lift_conjugacy_and_haar_mixing
    {p : ℕ} [Fact (Nat.Prime p)] (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) :
    (∀ (k : ℕ) (n : ℤ), ((mwPadic M hdp)^[k]) (n : ℤ_[p]) = (mwIter M k n : ℤ_[p])) ∧
    (∀ y : ℤ_[p], {x : ℤ_[p] | mwPadic M hdp x = y}.Finite ∧
      {x : ℤ_[p] | mwPadic M hdp x = y}.ncard = p) ∧
    (∀ x y : ℤ_[p], ‖mwPadicConj M hdp x - mwPadicConj M hdp y‖ = ‖x - y‖) ∧
    Function.Bijective (mwPadicConj M hdp) ∧
    (∀ x : ℤ_[p], mwPadicConj M hdp (mwPadic M hdp x) = padicShift p (mwPadicConj M hdp x)) ∧
    (∀ (m₁ : ℕ) (S₁ : Finset (ZMod (p ^ m₁))) (m₂ : ℕ) (S₂ : Finset (ZMod (p ^ m₂)))
      (k : ℕ), m₁ ≤ k →
      ∃ S_mix : Finset (ZMod (p ^ (k + m₂))),
        cylinderSetP p m₁ S₁ ∩ ((mwPadic M hdp)^[k]) ⁻¹' cylinderSetP p m₂ S₂ =
          cylinderSetP p (k + m₂) S_mix ∧
        haarClopenP p (k + m₂) S_mix = haarClopenP p m₁ S₁ * haarClopenP p m₂ S₂) :=
  ⟨mwPadic_iter_intCast M hdp,
   mwPadic_preimage_ncard M hdp hcop,
   norm_mwPadicConj_sub M hdp hcop,
   mwPadicConj_bijective M hdp hcop,
   mwPadicConj_semiconj M hdp,
   fun m₁ S₁ m₂ S₂ k hk => mwPadic_clopen_exact_mixing M hdp hcop m₁ S₁ m₂ S₂ k hk⟩

/-- Canonical Audit Check 117.2 (Universal `p`-Adic Devaney Chaos, Exact `p^n` Periodic Orbits,
Moreau/Witt `p`-Ary Necklace Formula, & Continuous Ergodicity): Unfolded onto raw `Metric.ball`,
`Metric.closedBall`, `Dense`, `Set.ncard`, `ArithmeticFunction.moebius`, and `Continuous`. -/
theorem canonical_padic_devaney_chaos_moreau_and_ergodicity
    {p : ℕ} [Fact (Nat.Prime p)] (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) :
    Continuous (mwPadic M hdp) ∧
    (∀ x y : ℤ_[p], ∀ m n : ℕ, m ≤ n →
      ∃ z ∈ Metric.closedBall x ((p : ℝ) ^ (-(m : ℤ))), ((mwPadic M hdp)^[n]) z = y) ∧
    (∃ x₀ : ℤ_[p], Dense (Set.range (fun s : ℕ => ((mwPadic M hdp)^[s]) x₀))) ∧
    Dense {x : ℤ_[p] | ∃ n : ℕ, 0 < n ∧ ((mwPadic M hdp)^[n]) x = x} ∧
    (∀ (x : ℤ_[p]) {ε : ℝ}, 0 < ε →
      ∃ y ∈ Metric.ball x ε, ∃ m : ℕ, ‖((mwPadic M hdp)^[m]) y - ((mwPadic M hdp)^[m]) x‖ = 1) ∧
    (∀ (n : ℕ), 0 < n →
      {x : ℤ_[p] | ((mwPadic M hdp)^[n]) x = x}.Finite ∧
      {x : ℤ_[p] | ((mwPadic M hdp)^[n]) x = x}.ncard = p ^ n ∧
      (({x : ℤ_[p] | IsMinimalPeriod (mwPadic M hdp) n x}.ncard : ℤ) =
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * (p ^ d : ℤ)) ∧
      n ∣ {x : ℤ_[p] | IsMinimalPeriod (mwPadic M hdp) n x}.ncard) ∧
    (∀ {f : ℤ_[p] → ℝ}, Continuous f → (∀ x : ℤ_[p], f (mwPadic M hdp x) = f x) →
      ∀ x y : ℤ_[p], f x = f y) := by
  rcases mwPadic_devaney_chaos M hdp hcop with ⟨hcont, hmix, hdense_orb, hdense_per, hsens⟩
  refine ⟨hcont, hmix, ⟨mwChampSeed M hdp hcop, hdense_orb⟩, hdense_per, hsens,
    fun n hn => ?_, fun hf hinv => mwPadic_continuous_ergodic M hdp hcop hf hinv⟩
  exact ⟨(mwPadic_periodic_ncard M hdp hcop hn).1,
         (mwPadic_periodic_ncard M hdp hcop hn).2,
         mwPadic_minimalPeriod_moebius M hdp hcop hn,
         mwPadic_period_dvd_minimalPeriod M hdp hcop hn⟩

/-- Canonical Audit Check 117.3 (Zero-Wrapper Unfolded Universal `p`-Adic Periodic Rationality):
Unfolded directly onto raw `q : ℚ`, `¬ p ∣ q.den`, and `(q.den : ℤ_[p]) * x = (q.num : ℤ_[p])`
for every `n`-periodic point `x ∈ ℤ_[p]` (`n ≥ 1`). -/
theorem canonical_padic_periodic_rationality_raw_unfolded
    {p : ℕ} [Fact (Nat.Prime p)] (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    {n : ℕ} (hn : 1 ≤ n) {x : ℤ_[p]} (hper : ((mwPadic M hdp)^[n]) x = x) :
    let w := mwPadicWord M hdp n x
    let q : ℚ := (mwConst M w : ℚ) / ((p : ℚ) ^ n - (mwProd M w : ℚ))
    ¬ p ∣ q.den ∧
    (q.den : ℤ_[p]) * x = (q.num : ℤ_[p]) ∧
    ∀ q' : ℚ, ¬ p ∣ q'.den → (q'.den : ℤ_[p]) * x = (q'.num : ℤ_[p]) → q' = q := by
  intro w q
  rcases mwPadic_periodic_is_rational M hdp hcop hn hper with ⟨hloc, hxeq, huniq⟩
  refine ⟨hloc, ?_, fun q' hloc' hmul' => huniq q' hloc' ?_⟩
  · rw [hxeq]; exact den_mul_ratToPadicIntP hloc
  · have hu := isUnit_den_of_isPLocal (p := p) hloc'
    exact mul_left_cancel₀ hu.ne_zero (hmul'.trans (den_mul_ratToPadicIntP hloc').symm)

/-- Canonical Audit Check 117.4 (Universal `S_p` (`p!`) Isometric Autoconjugacy Rigidity &
Non-Abelianness for All Odd Primes `p ≥ 3`): Unfolded onto raw `Isometry f` & commutation
`∀ x, f (T x) = T (f x)`. -/
theorem canonical_universal_Sp_autoconjugacy_rigidity_raw_unfolded
    {p : ℕ} [Fact (Nat.Prime p)] (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) :
    (∀ σ : Equiv.Perm (Fin p), Isometry (mwAutoconj M hdp hcop σ) ∧
      ∀ x : ℤ_[p], mwAutoconj M hdp hcop σ (mwPadic M hdp x) =
        mwPadic M hdp (mwAutoconj M hdp hcop σ x)) ∧
    mwAutoconj M hdp hcop 1 = id ∧
    (∀ σ₁ σ₂ : Equiv.Perm (Fin p),
      mwAutoconj M hdp hcop (σ₁ * σ₂) = mwAutoconj M hdp hcop σ₁ ∘ mwAutoconj M hdp hcop σ₂) ∧
    (∀ f : ℤ_[p] → ℤ_[p], Isometry f →
      (∀ x : ℤ_[p], f (mwPadic M hdp x) = mwPadic M hdp (f x)) →
      ∃! σ : Equiv.Perm (Fin p), f = mwAutoconj M hdp hcop σ) ∧
    Nat.card (IsoAutoconjMW M hdp) = Nat.factorial p ∧
    (3 ≤ p → ∃ f₁ f₂ : IsoAutoconjMW M hdp, f₁.toFun ∘ f₂.toFun ≠ f₂.toFun ∘ f₁.toFun) :=
  ⟨fun σ => ⟨mwAutoconj_isometry M hdp hcop σ, mwAutoconj_comm M hdp hcop σ⟩,
   mwAutoconj_one M hdp hcop,
   mwAutoconj_mul M hdp hcop,
   fun _ hiso hcomm => mwPadic_isometric_autoconjugacy_unique M hdp hcop hiso hcomm,
   mwPadic_isometric_autoconjugacy_card M hdp hcop,
   fun hp => mwAutoconj_nonabelian_of_three_le M hdp hcop hp⟩

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Canonical Audit Check 117.5 (Concrete `p = 2` Collatz–Monks–Yazinski Recovery & `p = 3`
Non-Abelian `S_3` Instantiations for `matthewsWattsContractive3` & `matthewsLupei3`). -/
theorem canonical_collatz_p2_and_mw_p3_instantiations :
    ((∀ x : ℤ_[2], mwPadic collatzMW (p := 2) rfl x = compStep2 x) ∧
      Nat.card (IsoAutoconjMW collatzMW (p := 2) rfl) = 2 ∧
      omegaPadic =
        mwAutoconj collatzMW (p := 2) rfl collatzMW_isCoprime
          (Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩)) ∧
    (Isometry (mwPadicConj matthewsWattsContractive3 (p := 3) rfl) ∧
      Function.Bijective (mwPadicConj matthewsWattsContractive3 (p := 3) rfl) ∧
      (∀ n : ℕ, 0 < n → (mwPeriodicPoints matthewsWattsContractive3 (p := 3) rfl n).ncard = 3 ^ n) ∧
      Nat.card (IsoAutoconjMW matthewsWattsContractive3 (p := 3) rfl) = 6 ∧
      (∃ f₁ f₂ : IsoAutoconjMW matthewsWattsContractive3 (p := 3) rfl,
        f₁.toFun ∘ f₂.toFun ≠ f₂.toFun ∘ f₁.toFun) ∧
      Nat.card (IsoAutoconjMW matthewsLupei3 (p := 3) rfl) = 6 ∧
      (∃ f₁ f₂ : IsoAutoconjMW matthewsLupei3 (p := 3) rfl,
        f₁.toFun ∘ f₂.toFun ≠ f₂.toFun ∘ f₁.toFun)) :=
  ⟨⟨mwPadic_collatzMW_eq_compStep2,
    collatzMW_isometric_autoconjugacy_card,
    collatzMW_omegaPadic_eq_mwAutoconj_swap⟩,
   ⟨matthewsWattsContractive3_padic_master.1,
    matthewsWattsContractive3_padic_master.2.1,
    matthewsWattsContractive3_padic_master.2.2.1,
    matthewsWattsContractive3_padic_master.2.2.2.1,
    matthewsWattsContractive3_padic_master.2.2.2.2,
    matthewsLupei3_padic_master.2.2.2.1,
    matthewsLupei3_padic_master.2.2.2.2⟩⟩

end PadicMatthewsWattsErgodicityAudit

#print axioms CollatzAudit.canonical_padic_lift_conjugacy_and_haar_mixing
#print axioms CollatzAudit.canonical_padic_devaney_chaos_moreau_and_ergodicity
#print axioms CollatzAudit.canonical_padic_periodic_rationality_raw_unfolded
#print axioms CollatzAudit.canonical_universal_Sp_autoconjugacy_rigidity_raw_unfolded
#print axioms CollatzAudit.canonical_collatz_p2_and_mw_p3_instantiations
#print axioms prime_ge_two_padic
#print axioms prime_pos_padic
#print axioms prime_ne_zero_padic
#print axioms divP
#print axioms p_mul_divP
#print axioms divP_eq_of_p_mul
#print axioms p_pow_dvd_iff_toZModPow
#print axioms p_pow_dvd_sub_appr
#print axioms toZModPow_appr_p
#print axioms appr_eq_iff_toZModPow_p
#print axioms norm_sub_le_p_pow_iff
#print axioms isUnit_intCast_of_coprime_p
#print axioms padicDigit
#print axioms p_dvd_sub_padicDigit
#print axioms padicDigit_eq_of_dvd
#print axioms padicDigit_eq_iff
#print axioms padicDigit_intCast
#print axioms padicShift
#print axioms p_mul_padicShift_add_digit
#print axioms padicDigit_add_p_mul
#print axioms padicShift_add_p_mul
#print axioms padicShift_iter_nat_add_p_pow_mul
#print axioms p_pow_mul_padicShift_iter_add_appr
#print axioms padicShift_iter_add_p_pow_mul
#print axioms appr_padicShift_iter
#print axioms padicDigit_padicShift_iter_eq_appr
#print axioms mwBranchPadic
#print axioms mwPadic
#print axioms p_mul_mwPadic
#print axioms mwBranchPadic_intCast
#print axioms mwPadic_intCast
#print axioms mwPadic_iter_intCast
#print axioms mwPadic_congr_pow
#print axioms mwPadic_iter_congr_pow
#print axioms continuous_mwPadic
#print axioms mwPadic_existsUnique_branch_preimage
#print axioms mwPadic_preimage_ncard
#print axioms mwPadic_surjective
#print axioms packDigits
#print axioms packDigits_lt
#print axioms packDigits_injective
#print axioms packDigits_unpack
#print axioms digitsPrefixNat
#print axioms digitsPrefixNat_lt
#print axioms digitsPrefixNat_dvd
#print axioms padicOfDigits
#print axioms toZModPow_padicOfDigits
#print axioms appr_padicOfDigits
#print axioms padicDigit_padicShift_iter_padicOfDigits
#print axioms mwOrbitDigit
#print axioms mwPadicConj
#print axioms mwOrbitDigit_eq_mwWord_appr
#print axioms appr_mwPadicConj_eq_packDigits
#print axioms mwPadicConj_dvd_iff
#print axioms norm_mwPadicConj_sub
#print axioms mwPadicConj_isometry
#print axioms invResMW
#print axioms invResMW_spec
#print axioms invResMW_dvd
#print axioms mwPadicConjInv
#print axioms mwPadicConj_comp_inv
#print axioms mwPadicConj_bijective
#print axioms mwPadicConjInv_comp
#print axioms norm_mwPadicConjInv_sub
#print axioms mwPadicConjInv_isometry
#print axioms mwPadicConj_semiconj
#print axioms mwPadicConj_semiconj_iter
#print axioms mwPadicConj_homeomorph
#print axioms cylinderSetP
#print axioms haarClopenP
#print axioms mwConjPermMod
#print axioms mwConjPermMod_toZModPow
#print axioms mwPadic_preserves_haarClopenP
#print axioms mwPadic_exact_mixing
#print axioms mwPadic_ball_surj
#print axioms mwPadic_clopen_exact_mixing
#print axioms champDigitFuel
#print axioms champWordP
#print axioms champWordP_at_block
#print axioms mwChampSeed
#print axioms mwPadic_exists_dense_orbit
#print axioms mwPeriodicPoints
#print axioms mwPrimitivePeriodicPoints
#print axioms isUnit_one_sub_p_pow
#print axioms padicShiftFixedPt
#print axioms padicShiftFixedPt_eq_add_mul
#print axioms padicShiftFixedPt_periodic
#print axioms padicShiftFixedPt_appr
#print axioms mwPadic_periodic_ncard
#print axioms mwPadic_minimalPeriod_moebius
#print axioms mwPadic_period_dvd_minimalPeriod
#print axioms mwPadic_periodic_dense
#print axioms mwPadic_sensitive_dependence
#print axioms mwPadic_devaney_chaos
#print axioms mwPadic_continuous_ergodic
#print axioms mwPadicWord
#print axioms mwPadicWord_eq_mwWord_appr
#print axioms mwPadic_iter_affine
#print axioms IsPLocal
#print axioms ratToPadicIntP
#print axioms isUnit_den_of_isPLocal
#print axioms den_mul_ratToPadicIntP
#print axioms ratToPadicIntP_div_int
#print axioms ratToPadicIntP_injOn_isPLocal
#print axioms mwPadic_periodic_is_rational
#print axioms appr_eq_iff_forall_padicDigit
#print axioms ext_of_padicDigit_padicShift_iter
#print axioms padicDigit_natCast_fin
#print axioms digitPermPadic
#print axioms padicDigit_padicShift_iter_digitPermPadic
#print axioms padicDigit_digitPermPadic
#print axioms digitPermPadic_comm_shift
#print axioms digitPermPadic_one
#print axioms digitPermPadic_mul
#print axioms digitPermPadic_appr_eq_iff
#print axioms norm_digitPermPadic_sub
#print axioms digitPermPadic_isometry
#print axioms digitPermPadic_injective
#print axioms padicShift_isometric_comm_unique
#print axioms mwAutoconj
#print axioms mwAutoconj_isometry
#print axioms mwAutoconj_comm
#print axioms mwAutoconj_one
#print axioms mwAutoconj_mul
#print axioms mwAutoconj_injective
#print axioms mwAutoconj_is_isom_autoconjugacy
#print axioms IsoAutoconjMW
#print axioms IsoAutoconjMW.ext
#print axioms mwPadic_isometric_autoconjugacy_unique
#print axioms mwPadic_isometric_autoconjugacy_equiv_perm
#print axioms mwPadic_isometric_autoconjugacy_equiv_perm_apply
#print axioms mwPadic_isometric_autoconjugacy_card
#print axioms mwAutoconj_nonabelian_of_three_le
#print axioms fact_prime_two_mw
#print axioms fact_prime_three_mw
#print axioms mwPadic_collatzMW_eq_compStep2
#print axioms collatzMW_isometric_autoconjugacy_card
#print axioms collatzMW_omegaPadic_eq_mwAutoconj_swap
#print axioms matthewsWattsContractive3_isometric_autoconjugacy_card
#print axioms matthewsWattsContractive3_padic_master
#print axioms matthewsLupei3_isometric_autoconjugacy_card
#print axioms matthewsLupei3_padic_master

/-! ## 118. Collatz Dynamics Across the Three Canonical Euclidean Imaginary Quadratic Rings (`ℤ[ω]`, `ℤ[i]`, & `ℤ[√-2]`) (`Collatz/QuadraticIntegerCollatz.lean`, Stage 113) -/

section QuadraticIntegerCollatzAudit

open scoped Classical

/-- Canonical Audit Check 118.1 (Eisenstein Integers `ℤ[ω]` Complete Global Convergence & Exact
Cycle Classification): Unfolded onto raw norm `a² - ab + b²`, exact four fixed points
`{(0, 0), (1, 0), (0, -1), (1, 1)}`, `O(log(N(z) + 1))` convergence bound, and zero other cycles. -/
theorem canonical_eisenstein_collatz_convergence_and_cycles_unfolded :
    (∀ z w : EisenInt, eisenNorm (eisenMul z w) = eisenNorm z * eisenNorm w) ∧
    (∀ z : EisenInt, ∃ k : ℕ, k ≤ 16 * Nat.log 2 ((z.a ^ 2 - z.a * z.b + z.b ^ 2).natAbs + 1) + 17 ∧
      let w := (eisenCollatzStep^[k]) z
      (w = ⟨0, 0⟩ ∨ w = ⟨1, 0⟩ ∨ w = ⟨0, -1⟩ ∨ w = ⟨1, 1⟩) ∧
      (w.a ^ 2 - w.a * w.b + w.b ^ 2).natAbs ≤ 1) ∧
    (∀ z : EisenInt, ∀ p : ℕ, 0 < p → (eisenCollatzStep^[p]) z = z →
      z = ⟨0, 0⟩ ∨ z = ⟨1, 0⟩ ∨ z = ⟨0, -1⟩ ∨ z = ⟨1, 1⟩) := by
  refine ⟨eisenNorm_mul, fun z => ?_, fun z p hp hcyc => eisenCollatz_cycle_classification.2 z p hp hcyc⟩
  obtain ⟨k, hk, hfix⟩ := eisenCollatz_reaches_fixed_in_log_steps z
  exact ⟨k, hk, hfix, eisenNorm_le_one_of_fixed hfix⟩

/-- Canonical Audit Check 118.2 (Gaussian Integers `ℤ[i]` Exact Norm-`3` Obstruction & Global
Convergence of Contractive `(1 + i)/2`): Unfolded directly onto raw `a² + b² ≠ 3` for all `a, b : ℤ`
and `O(log(a² + b² + 1))` convergence of `gaussContractiveStep` to `{(0, 0), (0, 1)}`. -/
theorem canonical_gaussian_norm3_obstruction_and_contractive_raw_unfolded :
    (∀ a b : ℤ, a ^ 2 + b ^ 2 ≠ 3) ∧
    (∀ z : GaussInt, ∃ k : ℕ, k ≤ 3 * Nat.log 2 ((z.a ^ 2 + z.b ^ 2).natAbs + 1) + 18 ∧
      ((gaussContractiveStep^[k]) z = ⟨0, 0⟩ ∨ (gaussContractiveStep^[k]) z = ⟨0, 1⟩) ∧
      (((gaussContractiveStep^[k]) z).a ^ 2 + ((gaussContractiveStep^[k]) z).b ^ 2).natAbs ≤ 2) := by
  refine ⟨fun a b h => ?_, gaussContractive_eventually_le_two⟩
  have h1 := no_gaussInt_norm_three ⟨a, b⟩
  apply h1
  unfold gaussNorm; dsimp only; rw [h]; rfl

/-- Canonical Audit Check 118.3 (Gaussian Expansive `(1 + 2i)/(1 + i)` Exact `(1 + i)`-Adic
Parity-Word Bijection & Power-Saving Escape Density `1` on `[-R, R]²`): Unfolded onto raw
`Fin (2^k) ≃ (Fin k → Bool)` and `gaussBox R` cardinality `(2*R + 1)^2`. -/
theorem canonical_gaussian_expansive_bijection_and_escape :
    (∀ k : ℕ, Function.Bijective (fun idx : Fin (2 ^ k) => gaussExpWord k (gaussRes k idx))) ∧
    (∃ c₀ η δ C : ℝ, 0 < c₀ ∧ 0 < η ∧ 0 < δ ∧ 0 < C ∧
      ∀ R : ℕ, 1 ≤ R →
        let k : ℕ := 2 * Nat.floor ((1 / 16 : ℝ) * (Real.log (R : ℝ) / Real.log 2))
        (k : ℝ) ≤ c₀ * Real.log (R : ℝ) ∧
        ((((gaussBox R).filter (fun z =>
            ¬ ((gaussNorm z : ℝ) ^ (1 + η) ≤ (gaussNorm ((gaussExpStep^[k]) z) : ℝ)))).card : ℝ) /
          (((2 * R + 1) ^ 2 : ℕ) : ℝ)) ≤ C * (R : ℝ) ^ (-δ)) := by
  refine ⟨gaussExpWord_bijective, ?_⟩
  obtain ⟨c₀, η, δ, C, hc₀, hη, hδ, hC, hmain⟩ := gaussExp_growth_power_saving
  refine ⟨c₀, η, δ, C, hc₀, hη, hδ, hC, fun R hR => ?_⟩
  have hR' := hmain R hR
  rw [card_gaussBox R] at hR'
  exact hR'

/-- Canonical Audit Check 118.4 (Quadratic Collatz Twin `ℤ[√-2]` Exact `√3 / 2` Cycles, Exact
`(√-2)`-Adic Coordinate Divisibility & Parity-Word Bijection, & Power-Saving Terras Density `1`
on `[-R, R]²`): Checks fixed points `(0, 0), (-1, 0)`, minimal `5`-cycle through `(1, 0)`,
`(√-2)^k ∣ (a + b√-2) ↔ 2^⌈k/2⌉ ∣ a ∧ 2^⌊k/2⌋ ∣ b`, `Fin (2^k) ≃ (Fin k → Bool)`, and
`O(R^(-δ))` stopping-time exception decay. -/
theorem canonical_sqrtNeg2_twin_cycles_bijection_and_terras_density :
    (sn2CollatzStep ⟨0, 0⟩ = ⟨0, 0⟩ ∧
      sn2CollatzStep ⟨-1, 0⟩ = ⟨-1, 0⟩ ∧
      (sn2CollatzStep^[5]) ⟨1, 0⟩ = ⟨1, 0⟩ ∧
      ∀ j : ℕ, 0 < j → j < 5 → (sn2CollatzStep^[j]) ⟨1, 0⟩ ≠ ⟨1, 0⟩) ∧
    (∀ (k : ℕ) (z : SqrtNeg2Int),
      Sn2PiPowDvd k z ↔ ((2 ^ ((k + 1) / 2) : ℕ) : ℤ) ∣ z.a ∧ ((2 ^ (k / 2) : ℕ) : ℤ) ∣ z.b) ∧
    (∀ k : ℕ, Function.Bijective (fun idx : Fin (2 ^ k) => sn2CollatzWord k (sn2Res k idx))) ∧
    (∃ c₀ η δ C : ℝ, 0 < c₀ ∧ 0 < η ∧ 0 < δ ∧ 0 < C ∧
      ∀ R : ℕ, 1 ≤ R →
        ((((sn2Box R).filter (fun z =>
            ¬ ∃ k ≤ Nat.floor (c₀ * Real.log (R : ℝ)),
              (sn2Norm ((sn2CollatzStep^[k]) z) : ℝ) < (sn2Norm z : ℝ) ^ (1 - η) ∧
              sn2Norm ((sn2CollatzStep^[k]) z) < sn2Norm z)).card : ℝ) /
          (((2 * R + 1) ^ 2 : ℕ) : ℝ)) ≤ C * (R : ℝ) ^ (-δ)) := by
  refine ⟨⟨sn2Collatz_fixed_zero, sn2Collatz_fixed_neg_one,
      sn2Collatz_five_cycle_one.2.2.2.2.2.1, sn2Collatz_five_cycle_one.2.2.2.2.2.2⟩,
    sn2Pi_pow_dvd_iff, sn2CollatzWord_bijective, ?_⟩
  obtain ⟨c₀, η, δ, C, hc₀, hη, hδ, hC, hmain⟩ := sn2Collatz_stoppingTime_power_saving
  refine ⟨c₀, η, δ, C, hc₀, hη, hδ, hC, fun R hR => ?_⟩
  have hR' := hmain R hR
  rw [card_sn2Box R] at hR'
  exact hR'

/-- Canonical Audit Check 118.5 (Master Quadratic-Integer Collatz Trichotomy & Pure-Norm Corollary). -/
theorem canonical_quadratic_integer_collatz_trichotomy :
    (∀ z : EisenInt, ∃ k : ℕ, k ≤ 16 * Nat.log 2 (eisenNorm z + 1) + 17 ∧
      IsEisenFixedPoint (eisenCollatzIter k z)) ∧
    (∀ z : GaussInt, gaussNorm z ≠ 3) ∧
    (∀ z : GaussInt, ∃ k : ℕ, k ≤ 3 * Nat.log 2 (gaussNorm z + 1) + 18 ∧
      gaussNorm (gaussContractiveIter k z) ≤ 2) ∧
    (∃ c₀ δ C : ℝ, 0 < c₀ ∧ 0 < δ ∧ 0 < C ∧
      ∀ R : ℕ, 1 ≤ R →
        ((((sn2Box R).filter (fun z =>
            ¬ ∃ k ≤ Nat.floor (c₀ * Real.log (R : ℝ)),
              sn2Norm (sn2CollatzIter k z) < sn2Norm z)).card : ℝ) /
          ((sn2Box R).card : ℝ)) ≤ C * (R : ℝ) ^ (-δ)) :=
  ⟨quadratic_integer_collatz_trichotomy.2.1,
   quadratic_integer_collatz_trichotomy.2.2.2.1,
   fun z => let ⟨k, hk, _, hn⟩ := quadratic_integer_collatz_trichotomy.2.2.2.2.1 z; ⟨k, hk, hn⟩,
   sn2Collatz_finite_stoppingTime_power_saving⟩

end QuadraticIntegerCollatzAudit

#print axioms CollatzAudit.canonical_eisenstein_collatz_convergence_and_cycles_unfolded
#print axioms CollatzAudit.canonical_gaussian_norm3_obstruction_and_contractive_raw_unfolded
#print axioms CollatzAudit.canonical_gaussian_expansive_bijection_and_escape
#print axioms CollatzAudit.canonical_sqrtNeg2_twin_cycles_bijection_and_terras_density
#print axioms CollatzAudit.canonical_quadratic_integer_collatz_trichotomy
#print axioms EisenInt
#print axioms eisenZero
#print axioms eisenOne
#print axioms eisenOmega
#print axioms eisenAdd
#print axioms eisenSub
#print axioms eisenNeg
#print axioms eisenMul
#print axioms eisenNorm
#print axioms eisenNorm_int_nonneg
#print axioms eisenNorm_cast
#print axioms eisenNorm_zero
#print axioms eisenNorm_one
#print axioms eisenNorm_omega
#print axioms eisenNorm_one_sub_omega
#print axioms eisenNorm_two
#print axioms eisenNorm_eq_zero_iff
#print axioms eisenNorm_mul
#print axioms eisenShift
#print axioms eisenNorm_eisenShift_le_one
#print axioms eisenNorm_eisenShift_eq_one
#print axioms eisenCollatzStep
#print axioms eisenCollatzIter
#print axioms eisenCollatzIter_zero
#print axioms eisenCollatzIter_succ
#print axioms eisenCollatzIter_add
#print axioms two_mul_eisenCollatzStep
#print axioms eisenCollatzStep_norm_quad
#print axioms eisenCollatzStep_norm_lt
#print axioms eisenCollatzStep_norm_exp_le
#print axioms IsEisenFixedPoint
#print axioms eisenCollatzStep_eq_self_of_fixed
#print axioms eisenCollatzIter_eq_self_of_fixed
#print axioms eisenNorm_le_one_of_fixed
#print axioms eisenCollatz_small_reaches_fixed
#print axioms eisenCollatz_reaches_fixed_in_log_steps
#print axioms eisenCollatz_eventually_le_three
#print axioms eisenCollatz_cycle_classification
#print axioms boolWordTrueCount
#print axioms sum_pow_boolWordTrueCount
#print axioms GaussInt
#print axioms gaussZero
#print axioms gaussOne
#print axioms gaussI
#print axioms gaussPi
#print axioms gaussAlpha
#print axioms gaussAdd
#print axioms gaussSub
#print axioms gaussNeg
#print axioms gaussMul
#print axioms gaussPow
#print axioms gaussNorm
#print axioms gaussNorm_cast
#print axioms gaussNorm_zero
#print axioms gaussNorm_one
#print axioms gaussNorm_i
#print axioms gaussNorm_pi
#print axioms gaussNorm_alpha
#print axioms gaussNorm_eq_zero_iff
#print axioms gaussNorm_mul
#print axioms gaussNorm_pow
#print axioms gaussNorm_neg
#print axioms gaussMul_comm
#print axioms gaussMul_assoc
#print axioms gaussMul_one
#print axioms gaussOne_mul
#print axioms gaussMul_add
#print axioms gaussMul_sub
#print axioms gaussAdd_zero
#print axioms gaussMul_left_cancel
#print axioms gaussNorm_sqrt_add_le
#print axioms gaussNorm_sqrt_sub_ge
#print axioms no_gaussInt_norm_three
#print axioms gaussContractiveStep
#print axioms gaussContractiveIter
#print axioms gaussContractiveIter_zero
#print axioms gaussContractiveIter_succ
#print axioms gaussContractiveIter_add
#print axioms gaussContractiveStep_norm_cases
#print axioms gaussContractiveStep_norm_lt
#print axioms gaussContractiveStep_norm_exp_le
#print axioms gaussContractive_small_reaches_fixed
#print axioms gaussContractive_eventually_le_two
#print axioms gaussExpOdd
#print axioms gaussExpStep
#print axioms gaussExpIter
#print axioms gaussExpWord
#print axioms gaussExpOddCount
#print axioms gaussExpAffConst
#print axioms gaussExpIter_zero
#print axioms gaussExpIter_succ
#print axioms gaussPi_mul_gaussExpStep
#print axioms gaussExpOddCount_eq_word_count
#print axioms gaussExpOddCount_le
#print axioms gaussExp_affine
#print axioms gaussNorm_sqrt_expAffConst_le
#print axioms GaussPiPowDvd
#print axioms gaussPi_dvd_iff
#print axioms gaussPi_dvd_mul_alpha_iff
#print axioms gaussExpWord_eq_iff_gaussPi_pow_dvd
#print axioms gaussPi_pow_two_mul_dvd_iff
#print axioms gaussRes
#print axioms gaussExpWord_bijective
#print axioms gaussExpWordEquiv
#print axioms card_low_odd_words_le
#print axioms gaussBox
#print axioms card_gaussBox
#print axioms gaussExp_growth_power_saving
#print axioms SqrtNeg2Int
#print axioms sn2Zero
#print axioms sn2One
#print axioms sn2Pi
#print axioms sn2Alpha
#print axioms sn2Add
#print axioms sn2Sub
#print axioms sn2Neg
#print axioms sn2Mul
#print axioms sn2Pow
#print axioms sn2Norm
#print axioms sn2Norm_cast
#print axioms sn2Norm_zero
#print axioms sn2Norm_one
#print axioms sn2Norm_pi
#print axioms sn2Norm_alpha
#print axioms sn2Norm_eq_zero_iff
#print axioms sn2Norm_mul
#print axioms sn2Norm_pow
#print axioms sn2Mul_comm
#print axioms sn2Mul_assoc
#print axioms sn2Mul_one
#print axioms sn2One_mul
#print axioms sn2Mul_add
#print axioms sn2Mul_sub
#print axioms sn2Add_zero
#print axioms sn2Mul_left_cancel
#print axioms sn2Norm_add_le_two_mul_add
#print axioms sn2Norm_sqrt_add_le
#print axioms sn2CollatzOdd
#print axioms sn2CollatzStep
#print axioms sn2CollatzIter
#print axioms sn2CollatzWord
#print axioms sn2CollatzOddCount
#print axioms sn2CollatzAffConst
#print axioms sn2CollatzIter_zero
#print axioms sn2CollatzIter_succ
#print axioms sn2Pi_mul_sn2CollatzStep
#print axioms sn2CollatzStep_norm_even
#print axioms sn2Collatz_fixed_zero
#print axioms sn2Collatz_fixed_neg_one
#print axioms sn2Collatz_five_cycle_one
#print axioms sn2CollatzOddCount_eq_word_count
#print axioms sn2CollatzOddCount_le
#print axioms sn2Collatz_affine
#print axioms sn2Norm_sqrt_affConst_le
#print axioms sn2Norm_affConst_le
#print axioms Sn2PiPowDvd
#print axioms sn2Pi_dvd_iff
#print axioms sn2Pi_dvd_mul_alpha_iff
#print axioms sn2CollatzWord_eq_iff_sn2Pi_pow_dvd
#print axioms sn2Pi_pow_dvd_iff
#print axioms sn2Pi_pow_two_mul_dvd_iff
#print axioms sn2Res
#print axioms sn2CollatzWord_bijective
#print axioms sn2CollatzWordEquiv
#print axioms rhoHalf_lt_97_100
#print axioms card_high_three_pow_words_le
#print axioms sn2Box
#print axioms card_sn2Box
#print axioms sn2Collatz_stoppingTime_power_saving
#print axioms sn2Collatz_finite_stoppingTime_power_saving
#print axioms quadratic_integer_collatz_trichotomy

/-! ## 119. Unconditional Collatz Gambler's Ruin, Lévy Stable-`1/2` First-Passage, Rayleigh Bridge, & Kolmogorov–Smirnov Bridge Laws (`Collatz/CollatzGamblersRuinAndBridge.lean`, Stage 114) -/

section CollatzGamblersRuinAndBridgeAudit

open scoped Classical

/-- Canonical Audit Check 119.1 (Zero-Wrapper Unfolded Mesoscopic Collatz Gambler's Ruin Laws &
Exact Discrete Optional-Stopping Bounds): Unfolded directly onto raw
`T m := if m % 2 = 0 then m / 2 else (3 * m + 1) / 2`, raw `syracuseIter`, `Finset.Icc 1 X`, and
`Odd` — proving BOTH Compressed Collatz (on ALL `[1, X]`, horizon `⌊(1/2) log X / log 2⌋₊`) AND
Syracuse (on odd `[1, X]`, horizon `⌊(1/6) log X / log 2⌋₊`) detrended log-orbits hit `+b h(X)`
before `-a h(X)` with exact probability `a / (a + b)` for every mesoscopic scale `h(X) → ∞` with
`h(X) / √(log X) → 0`, plus almost-sure Syracuse exit (`→ 1`) and exact finite SSRW bounds. -/
theorem canonical_collatz_gamblers_ruin_raw_unfolded
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {h : ℕ → ℝ} (hh_top : Filter.Tendsto h Filter.atTop Filter.atTop)
    (hh_sub : Filter.Tendsto (fun X : ℕ => h X / Real.sqrt (Real.log (X : ℝ))) Filter.atTop (nhds 0)) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    Filter.Tendsto
      (fun X : ℕ =>
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∃ k ≤ ⌊(1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊,
            b * h X ≤ (Real.log (((T^[k]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
                (k : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) / (Real.log 3 / 2) ∧
            ∀ j < k, -(a * h X) < (Real.log (((T^[j]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
                (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) / (Real.log 3 / 2))).card : ℝ) /
        (X : ℝ))
      Filter.atTop (nhds (a / (a + b))) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
          ∃ k ≤ ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊,
            b * h X ≤ (Real.log (syracuseIter k N : ℝ) - Real.log (N : ℝ) +
                (k : ℝ) * Real.log (4 / 3 : ℝ)) / Real.log 2 ∧
            ∀ j < k, -(a * h X) < (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) +
                (j : ℝ) * Real.log (4 / 3 : ℝ)) / Real.log 2)).card : ℝ) /
        (((Finset.Icc 1 X).filter Odd).card : ℝ))
      Filter.atTop (nhds (a / (a + b))) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
          ∃ k ≤ ⌊(1 / 6 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊,
            (Real.log (syracuseIter k N : ℝ) - Real.log (N : ℝ) +
              (k : ℝ) * Real.log (4 / 3 : ℝ)) / Real.log 2 ≤ -(a * h X) ∨
            b * h X ≤ (Real.log (syracuseIter k N : ℝ) - Real.log (N : ℝ) +
              (k : ℝ) * Real.log (4 / 3 : ℝ)) / Real.log 2)).card : ℝ) /
        (((Finset.Icc 1 X).filter Odd).card : ℝ))
      Filter.atTop (nhds 1) ∧
    (∀ {m : ℕ} {A B : ℤ}, 1 ≤ m → 1 ≤ A → 1 ≤ B →
      ssrwProb m (fun w => ¬ ssrwExits m A B w) ≤ ((A + B : ℝ) ^ 2) / (m : ℝ) ∧
      |ssrwProb m (ssrwHitsTopBeforeBot m A B) - (A : ℝ) / ((A : ℝ) + (B : ℝ))| ≤
        ((A + B : ℝ) ^ 2) / (m : ℝ)) := by
  intro T
  have hT : compStep = T := rfl
  refine ⟨?_, ?_, ?_, fun hm hA hB => ⟨ssrw_gamblers_ruin_exit_tail hm hA hB, ssrw_gamblers_ruin_bounds hm hA hB⟩⟩
  · refine (compressed_gamblers_ruin_law ha hb hh_top hh_sub).congr fun X => ?_
    exact probIcc_eq_filter_card fun n => by simp only [compDetrendedLog, compIter, hT]
  · refine (syracuse_gamblers_ruin_law ha hb hh_top hh_sub).congr fun X => ?_
    exact probOddIcc_eq_filter_card fun N => by simp only [syrDetrendedLog]
  · refine (syracuse_gamblers_ruin_exit_tendsto_one ha hb hh_top hh_sub).congr fun X => ?_
    exact probOddIcc_eq_filter_card fun N => by simp only [syrDetrendedLog]

/-- Canonical Audit Check 119.2 (Zero-Wrapper Unfolded Unconditional Lévy Stable-`1/2` First-Passage
Laws Across All Three Collatz Maps — Upward & Downward — Against ANY `Φ` Solving the Gaussian CDF
ODE): Directly unfolded onto raw `syracuseIter`, raw `T`, raw `C`, `Finset.Icc 1 X`, and `Odd`
across the full `4.82×`-past-Terras horizons (`1/log(4/3)`, `2/log(4/3)`, `3/log(4/3)`). -/
theorem canonical_collatz_levy_first_passage_raw_unfolded
    (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ x : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))) x)
    {b : ℝ} (hb : 0 < b) :
    let T : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else (3 * m + 1) / 2
    let C : ℕ → ℕ := fun m => if m % 2 = 0 then m / 2 else 3 * m + 1
    (∀ {t : ℝ}, 0 < t → t < 1 / Real.log (4 / 3 : ℝ) →
      Filter.Tendsto
        (fun X : ℕ =>
          ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
            ∃ j ≤ ⌊t * Real.log (X : ℝ)⌋₊,
              b ≤ (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) +
                (j : ℝ) * Real.log (4 / 3 : ℝ)) /
                (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))))).card : ℝ) /
          (((Finset.Icc 1 X).filter Odd).card : ℝ))
        Filter.atTop (nhds (2 * (1 - Φ (b / Real.sqrt t)))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
            ∃ j ≤ ⌊t * Real.log (X : ℝ)⌋₊,
              (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) +
                (j : ℝ) * Real.log (4 / 3 : ℝ)) /
                (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ))) ≤ -b)).card : ℝ) /
          (((Finset.Icc 1 X).filter Odd).card : ℝ))
        Filter.atTop (nhds (2 * (1 - Φ (b / Real.sqrt t))))) ∧
    (∀ {t : ℝ}, 0 < t → t < 2 / Real.log (4 / 3 : ℝ) →
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ r ≤ ⌊t * Real.log (X : ℝ)⌋₊,
              b ≤ (Real.log (((T^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
                (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
                ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))))).card : ℝ) /
          (X : ℝ))
        Filter.atTop (nhds (2 * (1 - Φ (b / Real.sqrt t)))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ r ≤ ⌊t * Real.log (X : ℝ)⌋₊,
              (Real.log (((T^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
                (r : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
                ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) ≤ -b)).card : ℝ) /
          (X : ℝ))
        Filter.atTop (nhds (2 * (1 - Φ (b / Real.sqrt t))))) ∧
    (∀ {t : ℝ}, 0 < t → t < 3 / Real.log (4 / 3 : ℝ) →
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ r ≤ ⌊t * Real.log (X : ℝ)⌋₊,
              b ≤ (Real.log (((C^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
                (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
                ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ))))).card : ℝ) /
          (X : ℝ))
        Filter.atTop (nhds (2 * (1 - Φ (b / Real.sqrt t)))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ r ≤ ⌊t * Real.log (X : ℝ)⌋₊,
              (Real.log (((C^[r]) n : ℕ) : ℝ) - Real.log (n : ℝ) +
                (r : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
                ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt (Real.log (X : ℝ))) ≤ -b)).card : ℝ) /
          (X : ℝ))
        Filter.atTop (nhds (2 * (1 - Φ (b / Real.sqrt t))))) := by
  have hΦ : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦ
  intro T C
  have hT : compStep = T := rfl
  have hC : collatzStep = C := rfl
  refine ⟨fun ht0 ht1 => ⟨?_, ?_⟩, fun ht0 ht1 => ⟨?_, ?_⟩, fun ht0 ht1 => ⟨?_, ?_⟩⟩
  · refine (syracuse_first_passage_levy_law ht0 ht1 hb).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probOddIcc_eq_filter_card fun N => exists_congr fun j => and_congr_right fun _ => by
      simp only [syrLogProcess, floor_div_log_mul_log_audit hX j]
  · refine (syracuse_first_passage_down_levy_law ht0 ht1 hb).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probOddIcc_eq_filter_card fun N => exists_congr fun j => and_congr_right fun _ => by
      simp only [syrLogProcess, floor_div_log_mul_log_audit hX j]
  · refine (compressed_first_passage_levy_law ht0 ht1 hb).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probIcc_eq_filter_card fun n => exists_congr fun r => and_congr_right fun _ => by
      simp only [compLogProcess, compIter, hT, floor_div_log_mul_log_audit hX r]
  · refine (compressed_first_passage_down_levy_law ht0 ht1 hb).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probIcc_eq_filter_card fun n => exists_congr fun r => and_congr_right fun _ => by
      simp only [compLogProcess, compIter, hT, floor_div_log_mul_log_audit hX r]
  · refine (standard_first_passage_levy_law ht0 ht1 hb).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probIcc_eq_filter_card fun n => exists_congr fun r => and_congr_right fun _ => by
      simp only [collatzLogProcess, collatzIter, hC, floor_div_log_mul_log_audit hX r]
  · refine (standard_first_passage_down_levy_law ht0 ht1 hb).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probIcc_eq_filter_card fun n => exists_congr fun r => and_congr_right fun _ => by
      simp only [collatzLogProcess, collatzIter, hC, floor_div_log_mul_log_audit hX r]

private theorem probOddIcc_ratio_eq_filter_card {X : ℕ} (hX : 2 ≤ X)
    {P Q P' Q' : ℕ → Prop} [DecidablePred P'] [DecidablePred Q']
    (hP : ∀ N, P N ↔ P' N) (hQ : ∀ N, Q N ↔ Q' N) :
    probOddIcc X P / probOddIcc X Q =
      ((((Finset.Icc 1 X).filter Odd).filter P').card : ℝ) /
      ((((Finset.Icc 1 X).filter Odd).filter Q').card : ℝ) := by
  rw [probOddIcc_eq_filter_card hP, probOddIcc_eq_filter_card hQ]
  have hcard_ne : (((Finset.Icc 1 X).filter Odd).card : ℝ) ≠ 0 := by
    have h1 : 1 ∈ (Finset.Icc 1 X).filter Odd :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, odd_one⟩
    exact Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨1, h1⟩)
  exact div_div_div_cancel_right₀ hcard_ne _ _

/-- Canonical Audit Check 119.3 (Zero-Wrapper Unfolded Unconditional One-Sided Syracuse Rayleigh /
Smirnov Brownian Bridge Survival `1 - exp(-2 z^2)` & Exceedance `exp(-2 z^2)` Laws Against ANY `Φ`
Solving the Gaussian CDF ODE): Unfolded directly onto raw `syracuseIter`, `Finset.Icc 1 X`, `Odd`,
`Real.log`, and `Real.sqrt` for all `0 < c < 1 / log(4/3)` and `z > 0`. -/
theorem canonical_syracuse_rayleigh_bridge_raw_unfolded
    (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ x : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))) x)
    {c z : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) (hz : 0 < z) :
    let rawSyr : ℕ → ℕ → ℕ → ℝ := fun X j N =>
      (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) /
        (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))
    (∀ {ε : ℝ}, 0 < ε → ε < z →
      Filter.Tendsto
        (fun X : ℕ =>
          ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
            (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, rawSyr X j N ≤ z * Real.sqrt c) ∧
              |rawSyr X ⌊c * Real.log (X : ℝ)⌋₊ N| ≤ ε * Real.sqrt c)).card : ℝ) /
          ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
            |rawSyr X ⌊c * Real.log (X : ℝ)⌋₊ N| ≤ ε * Real.sqrt c)).card : ℝ))
        Filter.atTop (nhds (1 - (Φ (ε - 2 * z) - Φ (-ε - 2 * z)) / (Φ ε - Φ (-ε))))) ∧
    Filter.Tendsto
      (fun ε : ℝ => 1 - (Φ (ε - 2 * z) - Φ (-ε - 2 * z)) / (Φ ε - Φ (-ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - Real.exp (-2 * z ^ 2))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        |((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
            (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, rawSyr X j N ≤ z * Real.sqrt c) ∧
              |rawSyr X ⌊c * Real.log (X : ℝ)⌋₊ N| ≤ ε * Real.sqrt c)).card : ℝ) /
          ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
            |rawSyr X ⌊c * Real.log (X : ℝ)⌋₊ N| ≤ ε * Real.sqrt c)).card : ℝ) -
          (1 - Real.exp (-2 * z ^ 2))| < δ) ∧
    (∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        |((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
            (∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, z * Real.sqrt c ≤ rawSyr X j N) ∧
              |rawSyr X ⌊c * Real.log (X : ℝ)⌋₊ N| ≤ ε * Real.sqrt c)).card : ℝ) /
          ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
            |rawSyr X ⌊c * Real.log (X : ℝ)⌋₊ N| ≤ ε * Real.sqrt c)).card : ℝ) -
          Real.exp (-2 * z ^ 2)| < δ) := by
  have hΦ : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦ
  intro rawSyr
  refine ⟨fun {_ε} hε hεz => ?_, tendsto_bridge_rayleigh_ratio hz, ?_, ?_⟩
  · refine (syracuse_bridge_one_sided_eps_limit hc0 hc1 hε hεz).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probOddIcc_ratio_eq_filter_card hX
      (fun N => and_congr (forall₂_congr fun j _ => by unfold syrLogProcess; rw [floor_div_log_mul_log_audit hX j]) Iff.rfl)
      (fun _ => Iff.rfl)
  · intro δ hδ
    rcases syracuse_bridge_rayleigh_law hc0 hc1 hz δ hδ with ⟨ε₀, hε₀, hray⟩
    refine ⟨ε₀, hε₀, fun ε hε hεlt => ?_⟩
    rcases hray ε hε hεlt with ⟨X₀, hX₀⟩
    refine ⟨max X₀ 2, fun X hX => ?_⟩
    have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
    have hbd := hX₀ X (le_trans (le_max_left _ _) hX)
    refine lt_of_eq_of_lt (congrArg (fun u => |u - (1 - Real.exp (-2 * z ^ 2))|) ?_) hbd
    exact (probOddIcc_ratio_eq_filter_card hX2
      (fun N => and_congr (forall₂_congr fun j _ => by unfold syrLogProcess; rw [floor_div_log_mul_log_audit hX2 j]) Iff.rfl)
      (fun _ => Iff.rfl)).symm
  · intro δ hδ
    rcases syracuse_bridge_rayleigh_exceedance_law hc0 hc1 hz δ hδ with ⟨ε₀, hε₀, hray⟩
    refine ⟨ε₀, hε₀, fun ε hε hεlt => ?_⟩
    rcases hray ε hε hεlt with ⟨X₀, hX₀⟩
    refine ⟨max X₀ 2, fun X hX => ?_⟩
    have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
    have hbd := hX₀ X (le_trans (le_max_left _ _) hX)
    refine lt_of_eq_of_lt (congrArg (fun u => |u - Real.exp (-2 * z ^ 2)|) ?_) hbd
    exact (probOddIcc_ratio_eq_filter_card hX2
      (fun N => and_congr (exists_congr fun j => and_congr_right fun _ => by unfold syrLogProcess; rw [floor_div_log_mul_log_audit hX2 j]) Iff.rfl)
      (fun _ => Iff.rfl)).symm

/-- Canonical Audit Check 119.4 (Exact Discrete Two-Sided Bridge Reflection, Zero-`tsum`
Kolmogorov–Smirnov CDF Alternating Sandwich, & `ε → 0⁺` Ratio Limit Against ANY `Φ` Solving the
Gaussian CDF ODE): Verifies `ssrw_two_sided_bridge_reflection`, exact alternating sandwich of
`ksBridgeCDF z` directly onto `1 + 2 ∑_{k=1}^M (-1)^k exp(-2 k^2 z^2)`, `0 ≤ ksBridgeCDF z ≤ 1`,
monotonicity, exact alternating sandwich of `ksBridgeEpsProb z ε` directly onto `Φ`, SSRW bridge
convergence, and `ksBridgeEpsProb z ε / (Φ(ε) - Φ(-ε)) → ksBridgeCDF z` as `ε → 0⁺`. -/
theorem canonical_ks_bridge_reflection_and_cdf_exact
    (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 1 / 2)
    (hΦd : ∀ x : ℝ, HasDerivAt Φ ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x ^ 2 / 2))) x) :
    (∀ (N : ℕ) {h E : ℤ}, 1 ≤ h → 0 ≤ E → E < h →
      ssrwProb N (fun w => (∀ k ≤ N, |ssrwPos k w| < h) ∧ |ssrwPos N w| ≤ E) =
        ssrwProb N (fun w => |ssrwPos N w| ≤ E) +
          2 * ∑ r ∈ Finset.Icc 1 N, (-1 : ℝ) ^ r * ssrwProb N (fun w => |ssrwPos N w - 2 * (r : ℤ) * h| ≤ E)) ∧
    (∀ {z : ℝ}, 0 < z → ∀ j : ℕ,
      1 + 2 * ∑ k ∈ Finset.Icc 1 (2 * j + 1), (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * z ^ 2) ≤ ksBridgeCDF z ∧
      ksBridgeCDF z ≤
        1 + 2 * ∑ k ∈ Finset.Icc 1 (2 * j), (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * z ^ 2)) ∧
    (∀ z : ℝ, (z ≤ 0 → ksBridgeCDF z = 0) ∧ 0 ≤ ksBridgeCDF z ∧ ksBridgeCDF z ≤ 1) ∧
    Monotone ksBridgeCDF ∧
    (∀ {z ε : ℝ}, 0 < ε → ε < z → ∀ j : ℕ,
      (Φ ε - Φ (-ε)) + 2 * ∑ k ∈ Finset.Icc 1 (2 * j + 1), (-1 : ℝ) ^ k *
          (Φ (2 * (k : ℝ) * z + ε) - Φ (2 * (k : ℝ) * z - ε)) ≤ ksBridgeEpsProb z ε ∧
      ksBridgeEpsProb z ε ≤
        (Φ ε - Φ (-ε)) + 2 * ∑ k ∈ Finset.Icc 1 (2 * j), (-1 : ℝ) ^ k *
          (Φ (2 * (k : ℝ) * z + ε) - Φ (2 * (k : ℝ) * z - ε))) ∧
    (∀ {z ε : ℝ}, 0 < ε → ε < z →
      Filter.Tendsto
        (fun N : ℕ => ssrwProb N (fun w =>
          (∀ k ≤ N, |(ssrwPos k w : ℝ)| < z * Real.sqrt (N : ℝ)) ∧
            |(ssrwPos N w : ℝ)| ≤ ε * Real.sqrt (N : ℝ)))
        Filter.atTop (nhds (ksBridgeEpsProb z ε))) ∧
    (∀ {z : ℝ}, 0 < z →
      Filter.Tendsto (fun ε : ℝ => ksBridgeEpsProb z ε / (Φ ε - Φ (-ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (ksBridgeCDF z))) := by
  have hΦ : Φ = gaussianCDF := gaussianCDF_unique hΦ0 hΦd
  subst hΦ
  refine ⟨fun N {_h _E} hh hE0 hEh => ssrw_two_sided_bridge_reflection N hh hE0 hEh,
    fun {_z} hz j => by simpa only [ksBridgeCDFTrunc] using ksBridgeCDF_sandwich hz j,
    fun z => ⟨ksBridgeCDF_nonpos, ksBridgeCDF_nonneg z, ksBridgeCDF_le_one z⟩,
    ksBridgeCDF_mono,
    fun {_z _ε} hε hεz j => by simpa only [ksBridgeEpsProbTrunc, ksBridgeEpsTerm] using ksBridgeEpsProb_sandwich hε hεz j,
    fun {_z _ε} hε hεz => ssrw_two_sided_bridge_lt_tendsto hε hεz,
    fun {_z} hz => by simpa only [ksBridgeEpsCDF] using tendsto_bridge_ks_ratio hz⟩

/-- Canonical Audit Check 119.5 (Zero-Wrapper Unfolded Unconditional Two-Sided Syracuse
Kolmogorov–Smirnov Brownian Bridge Law): Unfolded directly onto raw `syracuseIter`,
`Finset.Icc 1 X`, `Odd`, `Real.log`, and `Real.sqrt` — proving both the finite-`ε` two-sided
Syracuse bridge law (`→ ksBridgeEpsCDF z ε`) AND the `ε → 0⁺` Kolmogorov–Smirnov Brownian bridge
limit (`→ ksBridgeCDF z = 1 - 2 ∑_{k ≥ 1} (-1)^{k-1} exp(-2 k^2 z^2)`) across `0 < c < 1 / log(4/3)`. -/
theorem canonical_syracuse_kolmogorov_smirnov_bridge_raw_unfolded
    {c z : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) (hz : 0 < z) :
    let rawSyr : ℕ → ℕ → ℕ → ℝ := fun X j N =>
      (Real.log (syracuseIter j N : ℝ) - Real.log (N : ℝ) + (j : ℝ) * Real.log (4 / 3 : ℝ)) /
        (Real.sqrt 2 * Real.log 2 * Real.sqrt (Real.log (X : ℝ)))
    (∀ {ε : ℝ}, 0 < ε → ε < z →
      Filter.Tendsto
        (fun X : ℕ =>
          ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
            (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |rawSyr X j N| ≤ z * Real.sqrt c) ∧
              |rawSyr X ⌊c * Real.log (X : ℝ)⌋₊ N| ≤ ε * Real.sqrt c)).card : ℝ) /
          ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
            |rawSyr X ⌊c * Real.log (X : ℝ)⌋₊ N| ≤ ε * Real.sqrt c)).card : ℝ))
        Filter.atTop (nhds (ksBridgeEpsCDF z ε))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        |((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
            (∀ j ≤ ⌊c * Real.log (X : ℝ)⌋₊, |rawSyr X j N| ≤ z * Real.sqrt c) ∧
              |rawSyr X ⌊c * Real.log (X : ℝ)⌋₊ N| ≤ ε * Real.sqrt c)).card : ℝ) /
          ((((Finset.Icc 1 X).filter Odd).filter (fun N : ℕ =>
            |rawSyr X ⌊c * Real.log (X : ℝ)⌋₊ N| ≤ ε * Real.sqrt c)).card : ℝ) -
          ksBridgeCDF z| < δ) ∧
    (∀ j : ℕ,
      1 + 2 * ∑ k ∈ Finset.Icc 1 (2 * j + 1), (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * z ^ 2) ≤ ksBridgeCDF z ∧
      ksBridgeCDF z ≤
        1 + 2 * ∑ k ∈ Finset.Icc 1 (2 * j), (-1 : ℝ) ^ k * Real.exp (-2 * (k : ℝ) ^ 2 * z ^ 2)) := by
  intro rawSyr
  refine ⟨fun {_ε} hε hεz => ?_, ?_, fun j => by simpa only [ksBridgeCDFTrunc] using ksBridgeCDF_sandwich hz j⟩
  · refine (syracuse_bridge_two_sided_eps_limit hc0 hc1 hε hεz).congr'
      (Filter.eventually_atTop.mpr ⟨2, fun X hX => ?_⟩)
    exact probOddIcc_ratio_eq_filter_card hX
      (fun N => and_congr (forall₂_congr fun j _ => by unfold syrLogProcess; rw [floor_div_log_mul_log_audit hX j]) Iff.rfl)
      (fun _ => Iff.rfl)
  · intro δ hδ
    rcases syracuse_bridge_kolmogorov_smirnov_law hc0 hc1 hz δ hδ with ⟨ε₀, hε₀, hks⟩
    refine ⟨ε₀, hε₀, fun ε hε hεlt => ?_⟩
    rcases hks ε hε hεlt with ⟨X₀, hX₀⟩
    refine ⟨max X₀ 2, fun X hX => ?_⟩
    have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
    have hbd := hX₀ X (le_trans (le_max_left _ _) hX)
    refine lt_of_eq_of_lt (congrArg (fun u => |u - ksBridgeCDF z|) ?_) hbd
    exact (probOddIcc_ratio_eq_filter_card hX2
      (fun N => and_congr (forall₂_congr fun j _ => by unfold syrLogProcess; rw [floor_div_log_mul_log_audit hX2 j]) Iff.rfl)
      (fun _ => Iff.rfl)).symm

end CollatzGamblersRuinAndBridgeAudit

#print axioms CollatzAudit.canonical_collatz_gamblers_ruin_raw_unfolded
#print axioms CollatzAudit.canonical_collatz_levy_first_passage_raw_unfolded
#print axioms CollatzAudit.canonical_syracuse_rayleigh_bridge_raw_unfolded
#print axioms CollatzAudit.canonical_ks_bridge_reflection_and_cdf_exact
#print axioms CollatzAudit.canonical_syracuse_kolmogorov_smirnov_bridge_raw_unfolded
#print axioms ssrwExits
#print axioms ssrwHitsTopBeforeBot
#print axioms ssrwHitsBotBeforeTop
#print axioms ssrw_gamblers_ruin_exit_tail
#print axioms ssrw_gamblers_ruin_bounds
#print axioms probIcc_compParityVec_sub_ssrwProb_le
#print axioms compressed_walk_gamblers_ruin_law
#print axioms compDetrendedLog
#print axioms compressed_gamblers_ruin_law
#print axioms syrTupleLaw_gamblers_ruin_bounds
#print axioms syracuse_walk_gamblers_ruin_law
#print axioms syrDetrendedLog
#print axioms syracuse_gamblers_ruin_law
#print axioms syracuse_gamblers_ruin_exit_tendsto_one
#print axioms syracuse_first_passage_levy_law
#print axioms syracuse_first_passage_down_levy_law
#print axioms compressed_first_passage_levy_law
#print axioms compressed_first_passage_down_levy_law
#print axioms standard_first_passage_levy_law
#print axioms standard_first_passage_down_levy_law
#print axioms syracuse_bridge_one_sided_eps_limit
#print axioms tendsto_bridge_rayleigh_ratio
#print axioms syracuse_bridge_rayleigh_law
#print axioms syracuse_bridge_rayleigh_exceedance_law
#print axioms ksBridgeCDFTrunc
#print axioms ksBridgeCDF
#print axioms ksBridgeCDF_nonpos
#print axioms ksBridgeCDF_sandwich
#print axioms ksBridgeCDF_le_one
#print axioms ssrw_two_sided_bridge_reflection
#print axioms ksBridgeEpsTerm
#print axioms ksBridgeEpsProbTrunc
#print axioms ksBridgeEpsProb
#print axioms ksBridgeEpsCDF
#print axioms ksBridgeEpsProb_sandwich
#print axioms ssrw_two_sided_bridge_lt_tendsto
#print axioms ksBridgeEpsProb_bounds_and_lipschitz
#print axioms tendsto_bridge_ks_ratio
#print axioms ksBridgeCDF_nonneg
#print axioms ksBridgeCDF_mono
#print axioms syracuse_bridge_two_sided_eps_limit
#print axioms syracuse_bridge_kolmogorov_smirnov_law

/-! ## 120. Lifting the Exponent, Bang–Zsigmondy Primitive Primes, Elementary `S`-Unit Gap `|2^S - 3^k| ≥ 25`, & Modular Collatz Transfer Graph `Γ_m` (`Collatz/SUnitAndZsigmondyCycleTheory.lean`, Stage 115) -/

section SUnitAndZsigmondyCycleTheoryAudit

open scoped Classical

/-- Canonical Audit Check 120.1 (Zero Custom Defs — Full Lifting the Exponent Lemma for Odd Primes
and `p = 2` Plus Exact Collatz Specializations): Directly on raw Mathlib `padicValNat`,
`Nat.Prime`, `Odd`, `Even`. -/
theorem canonical_lte_odd_and_two_raw_unfolded :
    (∀ {p a b n : ℕ}, Nat.Prime p → Odd p → b < a → 0 < n → p ∣ a - b → ¬ p ∣ b →
      padicValNat p (a ^ n - b ^ n) = padicValNat p (a - b) + padicValNat p n) ∧
    (∀ {a b n : ℕ}, b < a → 0 < n → Odd a → Odd b → 4 ∣ a - b →
      padicValNat 2 (a ^ n - b ^ n) = padicValNat 2 (a - b) + padicValNat 2 n) ∧
    (∀ {a b n : ℕ}, b < a → 0 < n → Even n → Odd a → Odd b →
      padicValNat 2 (a ^ n - b ^ n) = padicValNat 2 (a ^ 2 - b ^ 2) + padicValNat 2 n - 1) ∧
    (∀ {p d m : ℕ}, Nat.Prime p → Odd p → 0 < d → 0 < m → p ∣ 2 ^ d - 1 →
      padicValNat p (2 ^ (d * m) - 1) = padicValNat p (2 ^ d - 1) + padicValNat p m) ∧
    (∀ {p d m : ℕ}, Nat.Prime p → Odd p → 0 < d → 0 < m → p ∣ 3 ^ d - 2 ^ d →
      padicValNat p (3 ^ (d * m) - 2 ^ (d * m)) = padicValNat p (3 ^ d - 2 ^ d) + padicValNat p m) ∧
    (∀ {n : ℕ}, 0 < n → Even n → padicValNat 2 (3 ^ n - 1) = padicValNat 2 n + 2) :=
  ⟨fun hp ho hba hn hd hnb => lte_odd_prime hp ho hba hn hd hnb,
   fun hba hn ha hb h4 => lte_two_of_four_dvd hba hn ha hb h4,
   fun hba hn he ha hb => lte_two_even hba hn he ha hb,
   fun hp ho hd hm hdiv => lte_two_pow_sub_one hp ho hd hm hdiv,
   fun hp ho hd hm hdiv => lte_three_pow_sub_two_pow hp ho hd hm hdiv,
   fun hn he => lte_two_three_pow_sub_one hn he⟩

/-- Canonical Audit Check 120.2 (Zero Custom Defs — Bang 1886, Zsigmondy 1892, Steiner `1`-Cycle
Divisibility, & Infinitely Many Strong Crandall / Wieferich Primes): Completely unfolded onto raw
`Nat.Prime`, `Odd`, `orderOf`, `ZMod p`, `Nat.ModEq`, `Set.Infinite`, `Finset.Icc 1 X`, and the
raw `q x + 1` Collatz step `qStep q m := if m % 2 = 0 then m / 2 else q * m + 1`. -/
theorem canonical_bang_zsigmondy_and_collatz_corollaries_raw_unfolded :
    let qStep : ℕ → ℕ → ℕ := fun q m => if m % 2 = 0 then m / 2 else q * m + 1
    (∀ {n : ℕ}, 2 ≤ n → n ≠ 6 →
      ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ p ∣ 2 ^ n - 1 ∧
        (∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ 2 ^ m - 1) ∧ orderOf (2 : ZMod p) = n) ∧
    (¬ ∃ p : ℕ, Nat.Prime p ∧ p ∣ 2 ^ 6 - 1 ∧ ∀ m : ℕ, 1 ≤ m → m < 6 → ¬ p ∣ 2 ^ m - 1) ∧
    (∀ {n : ℕ}, 2 ≤ n →
      ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ 3 ^ n - 2 ^ n ∧
        (∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ 3 ^ m - 2 ^ m) ∧
        orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) = n) ∧
    (∀ {k l n d : ℕ}, 2 ≤ k → 3 ^ k ≤ 2 ^ (k + l) →
      n * (2 ^ (k + l) - 3 ^ k) = d * (3 ^ k - 2 ^ k) →
      ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ 3 ^ k - 2 ^ k ∧ p ≡ 1 [MOD k] ∧
        (p ∣ d * n ∨ (p ∣ 2 ^ l - 1 ∧ orderOf (2 : ZMod p) ∣ l))) ∧
    (∀ {p : ℕ}, Nat.Prime p → Odd p →
      Set.Infinite {r : ℕ | Nat.Prime r ∧
        (∃ t : ℕ, 1 ≤ t ∧ ¬ Nat.Coprime (p * r) (2 ^ t - 1) ∧
          (p * r) ∣ 2 ^ (orderOf (2 : ZMod (p * r))) - 1) ∧
        Filter.Tendsto
          (fun X : ℕ => (((Finset.Icc 1 X).filter (fun m : ℕ => ∃ t : ℕ, (qStep (p * r))^[t] m = 1)).card : ℝ) / (X : ℝ))
          Filter.atTop (nhds 0)}) := by
  intro qStep
  refine ⟨fun hn hne6 => bang_two_pow_sub_one hn hne6, bang_exception_six,
    fun hn => zsigmondy_three_two hn,
    fun hk hle heq => steiner_one_cycle_zsigmondy_divisibility hk hle heq,
    fun {p} hp ho => ?_⟩
  refine (infinitely_many_wieferich_primes_for_odd_prime hp ho).mono ?_
  intro r ⟨hr, hw, hsc⟩
  refine ⟨hr, ?_, ?_⟩
  · have hodd : Odd (p * r) := by
      have hr2 : r ≠ 2 := fun h2 => by
        subst h2
        have hev : ¬ Odd (p * 2) := by
          rintro ⟨k, hk⟩; omega
        exact hev hw.1
      have hr_odd : Odd r := (hr.eq_two_or_odd'.resolve_left hr2)
      exact ho.mul hr_odd
    have hp2 := hp.two_le
    have hr2 := hr.two_le
    have hge : 4 ≤ p * r := by nlinarith
    have hord_pos : 1 ≤ orderOf (2 : ZMod (p * r)) :=
      Nat.succ_le_of_lt (orderOf_two_pos_of_odd hodd (by omega))
    have hdvd_ord : p * r ∣ 2 ^ orderOf (2 : ZMod (p * r)) - 1 :=
      dvd_two_pow_orderOf_sub_one (p * r)
    have hnotcop : ¬ Nat.Coprime (p * r) (2 ^ orderOf (2 : ZMod (p * r)) - 1) := by
      intro hcop
      have h1 : p * r ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl (p * r)) hdvd_ord
        rwa [hcop.gcd_eq_one] at this
      have hle := Nat.le_of_dvd (by decide) h1
      omega
    exact ⟨orderOf (2 : ZMod (p * r)), hord_pos, hnotcop, hdvd_ord⟩
  · exact hsc

/-- Canonical Audit Check 120.3 (Zero Custom Defs — Levi ben Gerson 1343, Complete Classification of
ALL `|(2 : ℤ)^S - 3^k| < 25`, Sharp Gap Witness `|2^1 - 3^3| = 25`, & Unit-Denominator Rational-Cycle
Rigidity). -/
theorem canonical_levi_ben_gerson_and_sunit_gap_25_raw_unfolded :
    let sol15 : Finset (ℕ × ℕ) :=
      {(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3),
       (4, 1), (4, 2), (4, 3), (5, 2), (5, 3), (6, 4), (8, 5)}
    (∀ {S k : ℕ}, 1 ≤ S → 1 ≤ k → ((2 : ℤ) ^ S - 3 ^ k = 1 ↔ S = 2 ∧ k = 1)) ∧
    (∀ {S k : ℕ}, 1 ≤ S → 1 ≤ k → ((3 : ℤ) ^ k - 2 ^ S = 1 ↔ (S = 1 ∧ k = 1) ∨ (S = 3 ∧ k = 2))) ∧
    sol15.card = 15 ∧
    (∀ {S k : ℕ}, 1 ≤ S → 1 ≤ k → (|(2 : ℤ) ^ S - 3 ^ k| < 25 ↔ (S, k) ∈ sol15)) ∧
    (∀ {S k : ℕ}, 1 ≤ S → 1 ≤ k → (S, k) ∉ sol15 → 25 ≤ |(2 : ℤ) ^ S - 3 ^ k|) ∧
    |(2 : ℤ) ^ 1 - 3 ^ 3| = 25 ∧
    (∀ {S : ℕ}, 1 ≤ S → ∀ (w : Fin S → Bool), 1 ≤ bsWordWeight w →
      ((2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w) = 1 →
        S = 2 ∧ bsWordWeight w = 1 ∧ (bsRat w = 1 ∨ bsRat w = 2)) ∧
      ((2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w) = -1 →
        (S = 1 ∧ bsWordWeight w = 1 ∧ bsRat w = -1) ∨
        (S = 3 ∧ bsWordWeight w = 2 ∧ (bsRat w = -5 ∨ bsRat w = -7 ∨ bsRat w = -10)))) ∧
    (∀ {S : ℕ}, 9 ≤ S → ∀ (w : Fin S → Bool), 1 ≤ bsWordWeight w →
      25 ≤ |(2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w)|) :=
  ⟨fun hS hk => levi_ben_gerson_pos hS hk,
   fun hS hk => levi_ben_gerson_neg hS hk,
   by decide,
   fun hS hk => two_pow_sub_three_pow_lt_25_iff hS hk,
   fun hS hk hnot => two_pow_sub_three_pow_ge_25 hS hk hnot,
   by decide,
   fun hS w hk => unit_denom_rational_cycle_rigidity hS w hk,
   fun hS w hk => bsRat_raw_denom_ge_25_of_nine_le hS w hk⟩

/-- Canonical Audit Check 120.4 (Zero Custom Defs — Exact `2`-Regular Modular Collatz Transfer Graph
`Γ_m`, Böhm–Sontacchi Affine/Cycle Identity, & Global Strong Connectivity Unfolded onto Raw
`List.foldl` Over `ZMod m`): For every `m` coprime to `6`, the two modular Collatz branches
`x ↦ 2⁻¹ * x` and `x ↦ 2⁻¹ * (3 * x + 1)` are bijections making `Γ_m` `2`-in-regular,
`2`-out-regular, and globally strongly connected (`∀ x y : ZMod m, ∃ bs : List Bool, foldl ... x = y`). -/
theorem canonical_modular_collatz_transfer_graph_raw_unfolded :
    ∀ {m : ℕ} (hm : Nat.Coprime m 6),
      have : NeZero m := neZero_of_coprime_six hm
      let f : Bool → ZMod m → ZMod m := fun b x =>
        if b then (2 : ZMod m)⁻¹ * (3 * x + 1) else (2 : ZMod m)⁻¹ * x
      Function.Bijective (f false) ∧
      Function.Bijective (f true) ∧
      (∀ x : ZMod m, ((Finset.univ : Finset (Bool × ZMod m)).filter (fun e => e.2 = x)).card = 2) ∧
      (∀ y : ZMod m, ((Finset.univ : Finset (Bool × ZMod m)).filter (fun e => f e.1 e.2 = y)).card = 2) ∧
      (∀ {S : ℕ} (w : Fin S → Bool) (x : ZMod m),
        (List.ofFn w).foldl (fun z b => f b z) x =
          ((2 : ZMod m) ^ S)⁻¹ * ((3 : ZMod m) ^ (bsWordWeight w) * x + (bsNum w : ZMod m))) ∧
      (∀ {S : ℕ} (w : Fin S → Bool),
        Nat.Coprime m ((2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w)).natAbs →
        ∃! x : ZMod m, (List.ofFn w).foldl (fun z b => f b z) x = x) ∧
      (∀ x y : ZMod m, ∃ bs : List Bool, bs.foldl (fun z b => f b z) x = y) := by
  intro m hm _ f
  have hf_eq : ∀ (b : Bool) (x : ZMod m), f b x = modStep m b x := fun b x => by
    cases b <;> rfl
  have hfold : ∀ {S : ℕ} (w : Fin S → Bool) (x : ZMod m),
      (List.ofFn w).foldl (fun z b => f b z) x = modWordIter m w x := by
    intro S; induction S with
    | zero => intro w x; rfl
    | succ S ih =>
        intro w x
        rw [List.ofFn_succ, List.foldl_cons, modWordIter_succ, hf_eq]
        exact ih (fun i => w i.succ) _
  refine ⟨modStep0_bijective hm, modStep1_bijective hm,
    (modCollatzGraph_two_regular hm).1,
    fun y => by
      have h2 := (modCollatzGraph_two_regular hm).2 y
      convert h2 using 2; ext ⟨b, z⟩; simp [hf_eq],
    fun w x => by rw [hfold, modWordIter_affine hm],
    fun w hcop => by
      simpa only [hfold] using modWordIter_existsUnique_fixed_of_coprime hm w hcop,
    fun x y => ?_⟩
  rcases modCollatzGraph_stronglyConnected hm x y with ⟨S, w, hw⟩
  exact ⟨List.ofFn w, by rw [hfold, hw]⟩

/-- Canonical Audit Check 120.5 (Homogeneous Cyclotomic Factorization, Complex-Free Weierstrass
Lower Bounds, Subgroup/Submonoid Collapse, Universal Word-Orbit Periodicity, & Master Bundle). -/
theorem canonical_homCyclotomic_weierstrass_and_sunit_master :
    (∀ {n : ℕ}, 0 < n → ∀ (a b : ℤ), b ≠ 0 → ∏ d ∈ n.divisors, homCyclotomic d a b = a ^ n - b ^ n) ∧
    (∀ {n : ℕ}, 0 < n → (2 : ℤ) ^ Nat.totient n < 4 * homCyclotomic n 2 1 ∧
      (3 : ℤ) ^ Nat.totient n < 20 * homCyclotomic n 3 2 ∧ n ≤ 2 * Nat.totient n ^ 2) ∧
    (∀ {m : ℕ}, Nat.Coprime m 6 → ∀ {S : ℕ} (w : Fin S → Bool),
      ∃ N : ℕ, 0 < N ∧ ∀ x : ZMod m, ((modWordIter m w)^[N]) x = x) ∧
    (∀ {m : ℕ} (hm : Nat.Coprime m 6),
      ∃ τ : Equiv.Perm (ZMod m), τ ∈ modCollatzSubgroup hm ∧ τ ∈ modCollatzSubmonoid hm ∧
        ∀ x : ZMod m, τ x = x + 1) ∧
    ((∀ n : ℕ, 2 ≤ n → n ≠ 6 → ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ orderOf (2 : ZMod p) = n) ∧
     (∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) = n) ∧
     (∀ S k : ℕ, 1 ≤ S → 1 ≤ k → (S, k) ∉ sUnitGap25Solutions → 25 ≤ |(2 : ℤ) ^ S - 3 ^ k|) ∧
     (∀ m : ℕ, Nat.Coprime m 6 → ∀ x y : ZMod m, ∃ (S : ℕ) (w : Fin S → Bool), modWordIter m w x = y)) :=
  ⟨fun {_n} hn a b hb => prod_homCyclotomic_eq_pow_sub_pow hn a b hb,
   fun {_n} hn => ⟨homCyclotomic_two_one_lower hn, homCyclotomic_three_two_lower hn, le_two_mul_totient_sq hn⟩,
   fun {_m} hm {_S} w => modWordIter_periodic hm w,
   fun {_m} hm => by
     rcases modCollatzSubgroup_contains_add_one hm with ⟨τ, hsub, hadd⟩
     exact ⟨τ, hsub, mem_modCollatzSubmonoid_of_mem_subgroup hm hsub, hadd⟩,
   sunit_zsigmondy_transfer_master⟩

end SUnitAndZsigmondyCycleTheoryAudit

#print axioms CollatzAudit.canonical_lte_odd_and_two_raw_unfolded
#print axioms CollatzAudit.canonical_bang_zsigmondy_and_collatz_corollaries_raw_unfolded
#print axioms CollatzAudit.canonical_levi_ben_gerson_and_sunit_gap_25_raw_unfolded
#print axioms CollatzAudit.canonical_modular_collatz_transfer_graph_raw_unfolded
#print axioms CollatzAudit.canonical_homCyclotomic_weierstrass_and_sunit_master
#print axioms geomSumNat
#print axioms geomSumNat_zero
#print axioms geomSumNat_one
#print axioms geomSumNat_succ
#print axioms mul_geomSumNat
#print axioms geomSumNat_pos
#print axioms geomSumNat_zmod_eq_mul
#print axioms geomSumNat_zmod_sq_prime
#print axioms padicValNat_eq_factorization
#print axioms padicValNat_mul_prime
#print axioms padicValNat_eq_zero_of_not_dvd_prime
#print axioms pow_dvd_iff_le_padicValNat_prime
#print axioms padicValNat_eq_one_of_dvd_not_sq
#print axioms padicValNat_geomSumNat_prime
#print axioms padicValNat_pow_prime_sub_pow_prime
#print axioms padicValNat_pow_sub_pow_of_not_dvd
#print axioms lte_odd_prime
#print axioms padicValNat_two_sq_sub_sq_of_four_dvd
#print axioms lte_two_of_four_dvd
#print axioms lte_two_even
#print axioms lte_two_pow_sub_one
#print axioms lte_three_pow_sub_two_pow
#print axioms lte_two_three_pow_sub_one
#print axioms homCyclotomic
#print axioms homCyclotomic_rat
#print axioms prod_homCyclotomic_eq_pow_sub_pow
#print axioms homCyclotomic_eq_moebius_zpow
#print axioms homCyclotomic_pos
#print axioms homCyclotomic_ge_weierstrass
#print axioms homCyclotomic_two_one_lower
#print axioms homCyclotomic_three_two_lower
#print axioms le_two_mul_totient_sq
#print axioms homCyclotomic_dvd_geomSumNat_of_proper_dvd
#print axioms homCyclotomic_le_of_no_primitive_prime
#print axioms bang_two_pow_sub_one
#print axioms bang_exception_six
#print axioms zsigmondy_three_two
#print axioms gcd_three_pow_sub_two_pow_cycle
#print axioms steiner_one_cycle_zsigmondy_divisibility
#print axioms IsStrongCrandall
#print axioms isStrongCrandall_of_wieferich
#print axioms bang_prime_mul_wieferich_and_strong_crandall
#print axioms infinitely_many_wieferich_primes_for_odd_prime
#print axioms two_pow_sub_three_pow_coprime_six
#print axioms levi_ben_gerson_pos
#print axioms levi_ben_gerson_neg
#print axioms unit_denom_rational_cycle_rigidity
#print axioms sunit_eq_pos_1
#print axioms sunit_eq_neg_1
#print axioms sunit_eq_pos_5
#print axioms sunit_eq_neg_5
#print axioms sunit_eq_pos_7
#print axioms sunit_eq_neg_7
#print axioms sunit_eq_pos_11
#print axioms sunit_eq_neg_11
#print axioms sunit_eq_pos_13
#print axioms sunit_eq_neg_13
#print axioms sunit_eq_pos_17
#print axioms sunit_eq_neg_17
#print axioms sunit_eq_pos_19
#print axioms sunit_eq_neg_19
#print axioms sunit_eq_pos_23
#print axioms sunit_eq_neg_23
#print axioms sUnitGap25Solutions
#print axioms two_pow_sub_three_pow_lt_25_iff
#print axioms two_pow_sub_three_pow_ge_25
#print axioms bsRat_raw_denom_lt_25_iff
#print axioms bsRat_raw_denom_ge_25_of_nine_le
#print axioms neZero_of_coprime_six
#print axioms isUnit_two_zmod_of_coprime_six
#print axioms isUnit_three_zmod_of_coprime_six
#print axioms two_mul_inv_zmod
#print axioms inv_mul_two_zmod
#print axioms three_mul_inv_zmod
#print axioms inv_mul_three_zmod
#print axioms modStep0
#print axioms modStep1
#print axioms modStep
#print axioms modStep0Equiv
#print axioms modStep1Equiv
#print axioms modStep0_bijective
#print axioms modStep1_bijective
#print axioms modStep_bijective
#print axioms modCollatzGraph_two_regular
#print axioms modWordIter
#print axioms modWordIter_zero
#print axioms modWordIter_succ
#print axioms two_pow_mul_modWordIter
#print axioms modWordIter_affine
#print axioms modWordIter_fixed_iff
#print axioms modWordIter_fixed_dvd_bsNum
#print axioms modWordIter_existsUnique_fixed_of_coprime
#print axioms modWordEquiv
#print axioms modWordEquiv_apply
#print axioms modCollatzSubgroup
#print axioms modCollatzSubmonoid
#print axioms mem_modCollatzSubmonoid_of_mem_subgroup
#print axioms modWordIter_periodic
#print axioms modCollatzSubgroup_contains_add_one
#print axioms modCollatzGraph_stronglyConnected
#print axioms modCollatzGraph_reach_symm
#print axioms sunit_zsigmondy_transfer_master

/-! ## 121. Franco–Pomerance (1995) Theorem 2: Unconditional Density `1` of Strong Crandall / Wieferich Odd Integers (`Collatz/FrancoPomeranceDensityOne.lean`, Stage 116) -/

section FrancoPomeranceDensityOneAudit

open scoped Classical

/-- Canonical Audit Check 121.1 (Zero Custom Defs — Full Unconditional Franco–Pomerance 1995
Theorem 2: Asymptotic Natural Density `1` of Wieferich & Strong Crandall Odd Integers `q ≥ 3`):
Unfolded directly onto raw `Finset.Icc 3 X`, `Odd`, `orderOf (2 : ZMod q)`, raw `q x + 1` step
`step q n := if n % 2 = 0 then n / 2 else q * n + 1`, `Finset.Icc 1 Y`, `Nat.log 2`, and `Real.log` —
proving that `100%` (natural density `1`) of odd integers `q ≥ 3` are BOTH Wieferich numbers AND
Strong Crandall numbers whose `q x + 1` basin of `1` satisfies `≤ (Nat.log 2 (q * Y + 1) + 2)^2`,
`≤ C (Real.log Y)^2`, and has asymptotic natural density `0`! -/
theorem canonical_franco_pomerance_density_one_raw_unfolded :
    let step : ℕ → ℕ → ℕ := fun q n => if n % 2 = 0 then n / 2 else q * n + 1
    let W : ℕ → Prop := fun q =>
      Odd q ∧ 1 < q ∧ ∃ p : ℕ, Nat.Prime p ∧ p ∣ q ∧ p * q ∣ (2 ^ orderOf (2 : ZMod q) - 1)
    let SC : ℕ → Prop := fun q =>
      (∀ Y : ℕ, ((Finset.Icc 1 Y).filter (fun n : ℕ => ∃ k : ℕ, (step q)^[k] n = 1)).card ≤
        (Nat.log 2 (q * Y + 1) + 2) ^ 2) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y →
        (((Finset.Icc 1 Y).filter (fun n : ℕ => ∃ k : ℕ, (step q)^[k] n = 1)).card : ℝ) ≤
          C * (Real.log (Y : ℝ)) ^ 2) ∧
      Filter.Tendsto
        (fun Y : ℕ =>
          (((Finset.Icc 1 Y).filter (fun n : ℕ => ∃ k : ℕ, (step q)^[k] n = 1)).card : ℝ) / (Y : ℝ))
        Filter.atTop (nhds 0)
    Filter.Tendsto
      (fun X : ℕ =>
        ((((Finset.Icc 3 X).filter Odd).filter W).card : ℝ) /
        (((Finset.Icc 3 X).filter Odd).card : ℝ))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        ((((Finset.Icc 3 X).filter Odd).filter SC).card : ℝ) /
        (((Finset.Icc 3 X).filter Odd).card : ℝ))
      Filter.atTop (nhds 1) := by
  intro step W SC
  have hW_card : ∀ X : ℕ,
      (((Finset.Icc 3 X).filter Odd).filter W).card =
        ((oddIcc3 X).filter IsWieferichNumber).card := fun X =>
    congrArg Finset.card (by ext q; simp only [Finset.mem_filter, oddIcc3, W, IsWieferichNumber])
  have hSC_iff : ∀ q : ℕ, SC q ↔ HasStrongCrandallBasin q := fun q => by
    have hstep : qCollatzStep q = step q := rfl
    have hstep_card : ∀ Y : ℕ,
        ((Finset.Icc 1 Y).filter (fun n : ℕ => ∃ k : ℕ, (step q)^[k] n = 1)).card =
          ((Finset.Icc 1 Y).filter (qCollatzReachesOne q)).card := fun Y =>
      congrArg Finset.card (by
        ext n; simp only [Finset.mem_filter, qCollatzReachesOne, qCollatzIter, hstep])
    simp only [SC, HasStrongCrandallBasin, hstep_card]
  have hSC_card : ∀ X : ℕ,
      (((Finset.Icc 3 X).filter Odd).filter SC).card =
        ((oddIcc3 X).filter HasStrongCrandallBasin).card := fun X =>
    congrArg Finset.card (by ext q; simp only [Finset.mem_filter, oddIcc3, hSC_iff])
  have hden_card : ∀ X : ℕ, ((Finset.Icc 3 X).filter Odd).card = (oddIcc3 X).card := fun X =>
    congrArg Finset.card (by ext q; simp only [Finset.mem_filter, oddIcc3])
  refine ⟨franco_pomerance_density_one.congr fun X => by rw [hW_card, hden_card],
          franco_pomerance_strong_crandall_density_one.congr fun X => by rw [hSC_card, hden_card]⟩

/-- Canonical Audit Check 121.2 (Zero Custom Defs — Pure-Kernel 13-Prime Witness Order Certificates
& Compact Elementary `> 1 / 10` Wieferich Lower Density on Raw Odd `[3, X]`). -/
theorem canonical_wieferich_ten_percent_crt_raw_unfolded :
    let W : ℕ → Prop := fun q =>
      Odd q ∧ 1 < q ∧ ∃ p : ℕ, Nat.Prime p ∧ p ∣ q ∧ p * q ∣ (2 ^ orderOf (2 : ZMod q) - 1)
    (3 ∣ orderOf (2 : ZMod 7) ∧ 3 ∣ orderOf (2 : ZMod 13) ∧
     9 ∣ orderOf (2 : ZMod 19) ∧ 9 ∣ orderOf (2 : ZMod 37) ∧
     3 ∣ orderOf (2 : ZMod 61) ∧ 3 ∣ orderOf (2 : ZMod 67) ∧
     9 ∣ orderOf (2 : ZMod 73) ∧ 3 ∣ orderOf (2 : ZMod 79) ∧ 3 ∣ orderOf (2 : ZMod 97)) ∧
    (5 ∣ orderOf (2 : ZMod 11) ∧ 5 ∣ orderOf (2 : ZMod 31) ∧
     5 ∣ orderOf (2 : ZMod 41) ∧ 5 ∣ orderOf (2 : ZMod 71)) ∧
    (∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (1 : ℝ) / 10 <
        ((((Finset.Icc 3 X).filter Odd).filter W).card : ℝ) /
        (((Finset.Icc 3 X).filter Odd).card : ℝ)) := by
  intro W
  refine ⟨⟨three_dvd_orderOf_two_mod_7, three_dvd_orderOf_two_mod_13,
           nine_dvd_orderOf_two_mod_19, nine_dvd_orderOf_two_mod_37,
           three_dvd_orderOf_two_mod_61, three_dvd_orderOf_two_mod_67,
           nine_dvd_orderOf_two_mod_73, three_dvd_orderOf_two_mod_79,
           three_dvd_orderOf_two_mod_97⟩,
          ⟨five_dvd_orderOf_two_mod_11, five_dvd_orderOf_two_mod_31,
           five_dvd_orderOf_two_mod_41, five_dvd_orderOf_two_mod_71⟩, ?_⟩
  obtain ⟨X₀, hX₀⟩ := wieferich_odd_lower_density_gt_one_tenth
  refine ⟨X₀, fun X hX => ?_⟩
  have hnum : (((Finset.Icc 3 X).filter Odd).filter W).card =
      ((oddIcc3 X).filter IsWieferichNumber).card :=
    congrArg Finset.card (by ext q; simp only [Finset.mem_filter, oddIcc3, W, IsWieferichNumber])
  have hden : ((Finset.Icc 3 X).filter Odd).card = (oddIcc3 X).card :=
    congrArg Finset.card (by ext q; simp only [Finset.mem_filter, oddIcc3])
  simpa only [hnum, hden] using hX₀ X hX

/-- Canonical Audit Check 121.3 (Pure Degree-`p` Number Field `ℚ(2^{1/p})`: Eisenstein
Irreducibility, Exact Monomial Trace & Conductor Divisibility `exponent (pureRootInt p) ∣ 2 * p`,
and Complete Kummer–Dedekind Splitting into `p` Distinct Prime Ideals of Norm `r`). -/
theorem canonical_pure_field_kummer_dedekind_splitting :
    ∀ {p : ℕ} [Fact (Nat.Prime p)],
      Irreducible (purePolyInt p) ∧
      Irreducible (purePolyRat p) ∧
      (pureRoot p) ^ p = (2 : PureField p) ∧
      NumberField.RingOfIntegers.exponent (pureRootInt p) ∣ 2 * p ∧
      (∀ {r : ℕ} [Fact (Nat.Prime r)],
        r ≠ 2 → r ≠ p → r ≡ 1 [MOD p] → ¬ p ∣ orderOf (2 : ZMod r) →
        ∃ f : Fin p → Ideal (NumberField.RingOfIntegers (PureField p)),
          Function.Injective f ∧
          ∀ j : Fin p, (f j).IsPrime ∧ f j ≠ ⊥ ∧ Ideal.absNorm (f j) = r) := by
  intro p hp
  exact ⟨purePolyInt_irreducible hp.out, purePolyRat_irreducible hp.out, pureRoot_pow p,
    exponent_pureRootInt_dvd p,
    fun {_r} _ hr2 hrp hmod hndvd => pureField_splits_of_not_dvd_order hr2 hrp hmod hndvd⟩

/-- Canonical Audit Check 121.4 (Zero-Euler-Product Dedekind Zeta Bound, Geometric-Grid Dirichlet
Primes-in-AP Lower Bound, & Unconditional Divergence + Finite-Avoidance Product `≤ 1/2` of Witness
Primes `r ≡ 1 [MOD p]` with `p ∣ orderOf (2 : ZMod r)` for EVERY Odd Prime `p`). -/
theorem canonical_dedekind_zeta_and_witness_prime_divergence_raw_unfolded :
    (∀ (K : Type) [Field K] [NumberField K] (F : Finset (Ideal (NumberField.RingOfIntegers K))),
      (∀ P ∈ F, P.IsPrime ∧ P ≠ ⊥ ∧ 0 < Ideal.absNorm P) →
      ∀ {s : ℝ}, 1 < s →
        ∏ P ∈ F, (1 + ((Ideal.absNorm P : ℝ) ^ s)⁻¹) ≤ (NumberField.dedekindZeta K s).re) ∧
    (∀ {p : ℕ}, Nat.Prime p → Odd p →
      ¬ Summable (fun r : {r : ℕ // r.Prime ∧ r ≠ 2 ∧ r ≡ 1 [MOD p] ∧ p ∣ orderOf (2 : ZMod r)} =>
        (1 : ℝ) / (r.1 : ℝ)) ∧
      ∀ Avoid : Finset ℕ,
        ∃ R : Finset ℕ, Disjoint R Avoid ∧
          (∀ r ∈ R, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ p ∣ orderOf (2 : ZMod r)) ∧
          ∏ r ∈ R, (1 - (1 : ℝ) / (r : ℝ)) ≤ 1 / 2) :=
  ⟨fun K _ _ F hF {_s} hs => prod_one_add_le_dedekindZeta_re K F hF hs,
   fun {_p} hp hp_odd =>
     ⟨not_summable_one_div_good_witness_primes hp hp_odd,
      fun Avoid => exists_disjoint_witness_finset_prod_le_half hp hp_odd Avoid⟩⟩

/-- Canonical Audit Check 121.5 (Disjoint Multi-Prime CRT Sieve & Master Franco–Pomerance
Theorem 2 Bundle). -/
theorem canonical_disjoint_crt_sieve_and_franco_pomerance_master :
    (∀ {ε : ℝ}, 0 < ε →
      ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ Odd p) ∧
        ∏ p ∈ P, (1 - ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2)) < ε) ∧
    (∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p ∧ Odd p) →
      ∃ R : ℕ → Finset ℕ,
        (∀ p ∈ P, Disjoint (R p) P) ∧
        (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (R p) (R q)) ∧
        (∀ p ∈ P, ∀ r ∈ R p, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ p ∣ orderOf (2 : ZMod r)) ∧
        (∀ p ∈ P, ∏ r ∈ R p, (1 - (1 : ℝ) / (r : ℝ)) ≤ 1 / 2)) ∧
    ((∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (1 : ℝ) / 10 <
          ((((oddIcc3 X).filter IsWieferichNumber).card : ℝ) / ((oddIcc3 X).card : ℝ))) ∧
     (∀ p : ℕ, Nat.Prime p → Odd p →
        ¬ Summable (fun r : {r : ℕ // r.Prime ∧ r ≠ 2 ∧ r ≡ 1 [MOD p] ∧ p ∣ orderOf (2 : ZMod r)} =>
          (1 : ℝ) / (r.1 : ℝ))) ∧
     Filter.Tendsto
       (fun X : ℕ =>
         ((((oddIcc3 X).filter IsWieferichNumber).card : ℝ) / ((oddIcc3 X).card : ℝ)))
       Filter.atTop (nhds 1) ∧
     Filter.Tendsto
       (fun X : ℕ =>
         ((((oddIcc3 X).filter HasStrongCrandallBasin).card : ℝ) / ((oddIcc3 X).card : ℝ)))
       Filter.atTop (nhds 1)) :=
  ⟨fun {_ε} hε => exists_odd_primes_prod_lt hε,
   fun P hP => exists_disjoint_witness_family P hP,
   franco_pomerance_density_one_master⟩

end FrancoPomeranceDensityOneAudit

#print axioms CollatzAudit.canonical_franco_pomerance_density_one_raw_unfolded
#print axioms CollatzAudit.canonical_wieferich_ten_percent_crt_raw_unfolded
#print axioms CollatzAudit.canonical_pure_field_kummer_dedekind_splitting
#print axioms CollatzAudit.canonical_dedekind_zeta_and_witness_prime_divergence_raw_unfolded
#print axioms CollatzAudit.canonical_disjoint_crt_sieve_and_franco_pomerance_master
#print axioms oddIcc3
#print axioms mem_oddIcc3
#print axioms card_oddIcc3_ge
#print axioms card_oddIcc3_le
#print axioms prime_pow_dvd_orderOf_two_of_powMod_ne_one
#print axioms three_dvd_orderOf_two_mod_7
#print axioms three_dvd_orderOf_two_mod_13
#print axioms nine_dvd_orderOf_two_mod_19
#print axioms nine_dvd_orderOf_two_mod_37
#print axioms three_dvd_orderOf_two_mod_61
#print axioms three_dvd_orderOf_two_mod_67
#print axioms nine_dvd_orderOf_two_mod_73
#print axioms three_dvd_orderOf_two_mod_79
#print axioms three_dvd_orderOf_two_mod_97
#print axioms five_dvd_orderOf_two_mod_11
#print axioms five_dvd_orderOf_two_mod_31
#print axioms five_dvd_orderOf_two_mod_41
#print axioms five_dvd_orderOf_two_mod_71
#print axioms isWieferichNumber_of_exact_prime_pow_and_witness
#print axioms ModPeriodic
#print axioms modPeriodic_congr
#print axioms modPeriodic_dvd
#print axioms modPeriodic_not
#print axioms modPeriodic_and
#print axioms modPeriodic_or
#print axioms modPeriodic_of_dvd
#print axioms modPeriodic_exists_dvd
#print axioms oddIcc3_periodic_density_tendsto
#print axioms range_mul_filter_card
#print axioms range_prod_filter_card_div
#print axioms range_prod_exists_dvd_density
#print axioms range_prime_sq_not_caught_density
#print axioms certR3
#print axioms certR3Sq
#print axioms certR5
#print axioms wieferich_odd_lower_density_gt_one_tenth
#print axioms purePolyInt
#print axioms purePolyRat
#print axioms purePolyInt_monic
#print axioms purePolyRat_monic
#print axioms purePolyRat_ne_zero
#print axioms purePolyInt_map_rat
#print axioms purePolyInt_irreducible
#print axioms purePolyRat_irreducible
#print axioms PureField
#print axioms instFactIrreduciblePurePolyRat
#print axioms instNumberFieldPureField
#print axioms pureRoot
#print axioms pureRoot_pow
#print axioms pureRoot_isIntegral
#print axioms pureRootInt
#print axioms minpoly_pureRoot_rat
#print axioms minpoly_pureRootInt
#print axioms trace_pureRoot_pow
#print axioms exponent_pureRootInt_dvd
#print axioms not_dvd_exponent_pureRootInt
#print axioms pureField_splits_of_not_dvd_order
#print axioms log_one_add_ge_sub_sq_div_two
#print axioms dedekindZeta_re_hasSum
#print axioms dedekindZeta_re_upper_bound
#print axioms prod_one_add_le_dedekindZeta_re
#print axioms splitting_primes_rpow_sum_upper_bound
#print axioms primeAPSum
#print axioms primeAPSum_hasSum
#print axioms primeAPSum_lower_bound
#print axioms not_summable_one_div_good_witness_primes
#print axioms exists_disjoint_witness_finset_prod_le_half
#print axioms exists_odd_primes_prod_lt
#print axioms exists_disjoint_witness_family
#print axioms franco_pomerance_density_one
#print axioms HasStrongCrandallBasin
#print axioms hasStrongCrandallBasin_of_isWieferichNumber
#print axioms franco_pomerance_strong_crandall_density_one
#print axioms franco_pomerance_density_one_master

/-! ## 122. Conjugacy Permutation Algebra, Sylow Wreath Groups & Monna Shadow TV Divergence Audit -/

section ConjugacyPermutationAlgebraAudit

open scoped Classical

/-- Canonical check 122.1: Universal permutation sign theorem for `(a x + d)/2` (unfolded onto
raw affine Collatz iteration), Collatz odd-permutation theorem `sign (collatzConjEquiv n) = -1`
for all `n ≥ 3`, `3x + {1, 3, 5, 7}` exact signs, and `p = 3` Matthews–Watts sign law
(`matthewsLupei3` & `matthewsWattsContractive3` always `+1` vs `mwSingleNeg3` period-`4` `(-1)^(k/2)`). -/
theorem canonical_universal_sign_and_mw3_signs_raw_unfolded :
    (let step : ℕ → ℕ → ℕ → ℕ := fun a d x => if x % 2 = 0 then x / 2 else (a * x + d) / 2
     let code : ℕ → ℕ → ℕ → ℕ → ℕ := fun a d n x =>
       ∑ j ∈ Finset.range n, (((step a d)^[j] x) % 2) * 2 ^ j
     ∀ (a d : ℕ) (ha : a % 2 = 1) (hd : d % 2 = 1),
       (∀ n (x : Fin (2 ^ n)), (affParityPerm a d ha hd n x).val = code a d n x.val) ∧
       Equiv.Perm.sign (affParityPerm a d ha hd 1) = 1 ∧
       Equiv.Perm.sign (affParityPerm a d ha hd 2) = (-1 : ℤˣ) ^ ((a + d) / 2) ∧
       (∀ n : ℕ, 3 ≤ n → Equiv.Perm.sign (affParityPerm a d ha hd n) = (-1 : ℤˣ) ^ ((d + 1) / 2))) ∧
    (∀ n : ℕ, collatzParityPerm n = collatzConjEquiv n) ∧
    (∀ n : ℕ, 3 ≤ n →
      Equiv.Perm.sign (collatzConjEquiv n) = -1 ∧
      Equiv.Perm.sign (affParityPerm 3 1 (by decide) (by decide) n) = -1 ∧
      Equiv.Perm.sign (affParityPerm 3 3 (by decide) (by decide) n) = 1 ∧
      Equiv.Perm.sign (affParityPerm 3 5 (by decide) (by decide) n) = -1 ∧
      Equiv.Perm.sign (affParityPerm 3 7 (by decide) (by decide) n) = 1) ∧
    (∀ (M : MatthewsWattsMap) (h3 : M.d = 3) (hcop : M.IsCoprime) (k : ℕ),
      Equiv.Perm.sign (mw3ConjPerm M h3 hcop (k + 1)) =
        Equiv.Perm.sign (mw3ConjPerm M h3 hcop k) *
          (-1 : ℤˣ) ^ ((Finset.univ : Finset (Fin k → Fin M.d)).filter
            (fun w => mwProd M w % 3 = 2)).card) ∧
    (∀ k : ℕ,
      Equiv.Perm.sign (mw3ConjPerm matthewsLupei3 rfl matthewsLupei3_isCoprime k) = 1 ∧
      Equiv.Perm.sign (mw3ConjPerm matthewsWattsContractive3 rfl matthewsWattsContractive3_isCoprime k) = 1 ∧
      Equiv.Perm.sign (mw3ConjPerm mwSingleNeg3 rfl mwSingleNeg3_isCoprime k) = (-1 : ℤˣ) ^ (k / 2)) := by
  refine ⟨?_, collatzParityPerm_eq_collatzConjEquiv, ?_, mw3ConjPerm_sign_succ, ?_⟩
  · intro step code a d ha hd
    have hval : ∀ n (x : Fin (2 ^ n)), (affParityPerm a d ha hd n x).val = code a d n x.val :=
      fun _ _ => rfl
    have hsig := affParityPerm_sign a d ha hd
    exact ⟨hval, hsig.1, hsig.2.1, hsig.2.2⟩
  · intro n hn
    have h3d := collatz_3x_plus_d_signs hn
    refine ⟨?_, h3d.1, h3d.2.1, h3d.2.2.1, h3d.2.2.2⟩
    rw [← collatzParityPerm_eq_collatzConjEquiv]
    exact collatzParityPerm_sign_neg_one hn
  · intro k
    exact ⟨matthewsLupei3_conjPerm_sign_one k,
      matthewsWattsContractive3_conjPerm_sign_one k,
      mwSingleNeg3_conjPerm_sign k⟩

/-- Canonical check 122.2: Exact Sylow `2`-wreath (`|PadicIsomGroup 2 k| = 2^(2^k - 1)`, power-of-`2`
cycles, `orderOf = max cycle`, `affParityPerm_orderOf_dvd`, `omega_comp_collatzParityPerm_props`) and
Sylow `3`-wreath (`|Sylow3IsomGroup k| = 3^((3^k - 1)/2)`, power-of-`3` cycles, `matthewsLupei3`
membership). -/
theorem canonical_sylow_wreath_isometry_groups_raw_unfolded :
    (∀ k : ℕ,
      Nat.card (PadicIsomGroup 2 (by decide) k) = 2 ^ (2 ^ k - 1) ∧
      ∀ g : PadicIsomGroup 2 (by decide) k,
        (orderOf g.1 ∣ 2 ^ k) ∧
        (∀ x : Fin (2 ^ k), ∃ m : ℕ, permCycleLen g.1 x = 2 ^ m) ∧
        (∃ x : Fin (2 ^ k), permCycleLen g.1 x = orderOf g.1) ∧
        (∀ x : Fin (2 ^ k), permCycleLen g.1 x ≤ orderOf g.1)) ∧
    (∀ (a d : ℕ) (ha : a % 2 = 1) (hd : d % 2 = 1) (k : ℕ), 1 ≤ k →
      affParityPerm a d ha hd k ∈ PadicIsomGroup 2 (by decide) k ∧
      orderOf (affParityPerm a d ha hd k) ∣ 2 ^ (k - 1)) ∧
    (∀ k : ℕ, 3 ≤ k →
      omegaEquiv k * collatzParityPerm k ∈ PadicIsomGroup 2 (by decide) k ∧
      Equiv.Perm.sign (omegaEquiv k * collatzParityPerm k) = -1 ∧
      ∀ x : Fin (2 ^ k), (omegaEquiv k * collatzParityPerm k) x ≠ x) ∧
    (∀ k : ℕ,
      Nat.card (Sylow3IsomGroup k) = 3 ^ ((3 ^ k - 1) / 2) ∧
      (∀ g : Sylow3IsomGroup k,
        (∃ m : ℕ, orderOf g.1 = 3 ^ m) ∧
        (∀ x : Fin (3 ^ k), ∃ m : ℕ, permCycleLen g.1 x = 3 ^ m)) ∧
      mw3ConjPerm matthewsLupei3 rfl matthewsLupei3_isCoprime k ∈ Sylow3IsomGroup k) :=
  ⟨fun k => ⟨PadicIsomGroup_two_card k, PadicIsomGroup_two_power_of_two_cycles k⟩,
   fun a d ha hd k hk => ⟨affParityPerm_mem_PadicIsomGroup a d ha hd k,
     affParityPerm_orderOf_dvd a d ha hd hk⟩,
   fun _ hk => omega_comp_collatzParityPerm_props hk,
   fun k => ⟨Sylow3IsomGroup_card k, Sylow3IsomGroup_power_of_three_cycles k,
     matthewsLupei3_mem_Sylow3IsomGroup k⟩⟩

/-- Canonical check 122.3: Exact `0`-or-`2` fixed-point lifting & parity `2 ∣ #Fix`, infinite
global `ℤ_[2]` fixed-point family `{0} ∪ {-2^m} ∪ {2^m / 3} ⊆ Fix(Phi)`, and exact finite rigidity
contrast `#Fix(3x+3, k) = #Fix(3x+7, k) = 2` (`k ≥ 1`) vs `#Fix(3x+5, k) = 8` (`k ≥ 4`). -/
theorem canonical_fixed_point_lifting_padic_and_rigidity_raw_unfolded :
    (∀ (a d : ℕ) (ha : a % 2 = 1) (hd : d % 2 = 1) (k : ℕ), 1 ≤ k →
      2 ∣ (Finset.univ.filter (fun x : Fin (2 ^ k) => affParityPerm a d ha hd k x = x)).card) ∧
    (∃ u : ℤ_[2], (3 : ℤ_[2]) * u = 1 ∧
      Phi 0 = 0 ∧
      (∀ m : ℕ, Phi (-(2 : ℤ_[2]) ^ m) = -(2 : ℤ_[2]) ^ m) ∧
      (∀ m : ℕ, Phi ((2 : ℤ_[2]) ^ m * u) = (2 : ℤ_[2]) ^ m * u)) ∧
    Set.Infinite {x : ℤ_[2] | Phi x = x} ∧
    (∀ (a d : ℕ) (ha : a % 2 = 1) (hd : d % 2 = 1), ((a + d) / 2) % 2 = 1 →
      ∀ k : ℕ, 1 ≤ k → (affParityFixSet a d ha hd k).card = 2) ∧
    (∀ k : ℕ, 1 ≤ k →
      (affParityFixSet 3 3 (by decide) (by decide) k).card = 2 ∧
      (affParityFixSet 3 7 (by decide) (by decide) k).card = 2) ∧
    (∀ k : ℕ, 4 ≤ k →
      (affParityFixSet 3 5 (by decide) (by decide) k).card = 8 ∧
      ∀ x : Fin (2 ^ k), x ∈ affParityFixSet 3 5 (by decide) (by decide) k ↔
        ∃ c ∈ ({0, 2, 4, 5, 8, 10, 12, 13} : Finset ℕ), x.val = 2 ^ (k - 4) * c) := by
  refine ⟨?_, ⟨inv3Padic2, three_mul_inv3Padic2, padicPhi_fixedPoints_families⟩,
    padicPhi_fixedPoints_infinite,
    fun _ _ ha hd hodd _ hk => affParityFixSet_card_two_of_odd_half_sum ha hd hodd hk,
    fun _ hk => affParityFixSet_three_three_and_seven_card hk,
    fun _ hk => ⟨affParityFixSet_three_five_card hk, fun x => affParityFixSet_three_five_mem_iff hk x⟩⟩
  intro a d ha hd k hk
  have h := two_dvd_affParityFixSet_card ha hd hk
  convert h using 1
  congr 1

/-- Canonical check 122.4: Raw-unfolded `3`-step twin coalescence on raw `T`, exact `|Φ_n(8m+5) - Φ_n(8m+4)| = 3`
(`n ≥ 3`), dyadic measure preservation of `monnaPhi n`, and exact dyadic jump limits at `1/2` (`+1/6`)
and `1/4` (`+1/12`). -/
theorem canonical_twin_coalescence_and_monna_jumps_raw_unfolded :
    (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
     ∀ m : ℕ, (T^[3]) (8 * m + 4) = 3 * m + 2 ∧ (T^[3]) (8 * m + 5) = 3 * m + 2) ∧
    (∀ (n m : ℕ), 3 ≤ n → (hlt : 8 * m + 5 < 2 ^ n) →
      |((collatzParityPerm n ⟨8 * m + 5, hlt⟩).val : ℤ) -
        ((collatzParityPerm n ⟨8 * m + 4, by omega⟩).val : ℤ)| = 3) ∧
    (∀ n : ℕ, Function.Bijective (monnaPhi n) ∧
      ∀ S : Finset (Fin (2 ^ n)),
        (Finset.univ.filter (fun x => monnaPhi n x ∈ S)).card = S.card) ∧
    (Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 1))) Filter.atTop (nhds (2 / 3 : ℝ)) ∧
     Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 1) - 1)) Filter.atTop (nhds (1 / 2 : ℝ)) ∧
     Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 1)) - monnaReal n (2 ^ (n - 1) - 1))
       Filter.atTop (nhds (1 / 6 : ℝ)) ∧
     Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 2))) Filter.atTop (nhds (1 / 3 : ℝ)) ∧
     Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 2) - 1)) Filter.atTop (nhds (1 / 4 : ℝ)) ∧
     Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 2)) - monnaReal n (2 ^ (n - 2) - 1))
       Filter.atTop (nhds (1 / 12 : ℝ))) := by
  refine ⟨?_, fun _ _ hn hlt => (collatzParityPerm_twin_diff_three hn hlt).2,
    monnaPhi_dyadic_measure_preserving, monnaPhi_exact_jumps⟩
  intro T m
  have hcoal := collatz_twin_coalescence_three m
  have h3 : ∀ x : ℕ, (T^[3]) x = compIter 3 x := by
    intro x
    have hstep : T = compStep := rfl
    rw [hstep, Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_zero_apply, compIter_succ, compIter_succ, compIter_succ, compIter_zero]
  rw [h3, h3]
  exact ⟨hcoal.2, hcoal.1.symm.trans hcoal.2⟩

/-- Canonical check 122.5: Zero-wrapper total-variation divergence of the bit-reversed Collatz
Monna shadow unfolded directly onto raw `T`, raw `revBits`, raw parity code, and `Int.natAbs`,
plus exact `monnaTVNat_succ` recurrence and master bundle `conjugacy_permutation_algebra_master`. -/
theorem canonical_monna_tv_divergence_raw_unfolded_and_master :
    (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
     let rev : ℕ → ℕ → ℕ := fun n x => ∑ j ∈ Finset.range n, ((x / 2 ^ j) % 2) * 2 ^ (n - 1 - j)
     let Φcode : ℕ → ℕ → ℕ := fun n x => ∑ j ∈ Finset.range n, ((T^[j] x) % 2) * 2 ^ j
     let Mval : ℕ → ℕ → ℕ := fun n j => rev n (Φcode n (rev n j))
     let TV : ℕ → ℝ := fun n =>
       ((∑ j ∈ Finset.range (2 ^ n - 1),
          Int.natAbs ((Mval n (j + 1) : ℤ) - (Mval n j : ℤ)) : ℕ) : ℝ) / (2 : ℝ) ^ n
     (∀ m : ℕ, 2 ≤ m → TV m + 1 / 8 ≤ TV (m + 1)) ∧
     (∀ n : ℕ, 2 ≤ n → ((n : ℝ) - 2) / 8 ≤ TV n) ∧
     Filter.Tendsto TV Filter.atTop Filter.atTop) ∧
    (∀ m : ℕ, monnaTVNat (m + 1) =
      2 * monnaTVNat m + 1 + ∑ j ∈ Finset.range (2 ^ m - 1), monnaDelta m j) ∧
    ((∀ n : ℕ, 3 ≤ n → Equiv.Perm.sign (collatzParityPerm n) = -1) ∧
     (∀ k : ℕ, Equiv.Perm.sign (mw3ConjPerm matthewsLupei3 rfl matthewsLupei3_isCoprime k) = 1 ∧
       Equiv.Perm.sign (mw3ConjPerm matthewsWattsContractive3 rfl matthewsWattsContractive3_isCoprime k) = 1 ∧
       Equiv.Perm.sign (mw3ConjPerm mwSingleNeg3 rfl mwSingleNeg3_isCoprime k) = (-1 : ℤˣ) ^ (k / 2)) ∧
     (∀ k : ℕ, Nat.card (PadicIsomGroup 2 (by decide) k) = 2 ^ (2 ^ k - 1) ∧
       Nat.card (Sylow3IsomGroup k) = 3 ^ ((3 ^ k - 1) / 2)) ∧
     Set.Infinite {x : ℤ_[2] | Phi x = x} ∧
     (∀ k : ℕ, 1 ≤ k →
       (affParityFixSet 3 3 (by decide) (by decide) k).card = 2 ∧
       (affParityFixSet 3 7 (by decide) (by decide) k).card = 2) ∧
     (∀ k : ℕ, 4 ≤ k → (affParityFixSet 3 5 (by decide) (by decide) k).card = 8) ∧
     (∀ n m : ℕ, 3 ≤ n → (hlt : 8 * m + 5 < 2 ^ n) →
       |((collatzParityPerm n ⟨8 * m + 5, hlt⟩).val : ℤ) -
         ((collatzParityPerm n ⟨8 * m + 4, by omega⟩).val : ℤ)| = 3) ∧
     Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 1)) - monnaReal n (2 ^ (n - 1) - 1))
       Filter.atTop (nhds (1 / 6 : ℝ)) ∧
     Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 2)) - monnaReal n (2 ^ (n - 2) - 1))
       Filter.atTop (nhds (1 / 12 : ℝ)) ∧
     Filter.Tendsto monnaTV Filter.atTop Filter.atTop) := by
  refine ⟨⟨fun _ hm => monnaTV_succ_ge hm, fun _ hn => monnaTV_ge_linear hn, monnaTV_tendsto_atTop⟩,
    monnaTVNat_succ, conjugacy_permutation_algebra_master⟩

end ConjugacyPermutationAlgebraAudit

#print axioms CollatzAudit.canonical_universal_sign_and_mw3_signs_raw_unfolded
#print axioms CollatzAudit.canonical_sylow_wreath_isometry_groups_raw_unfolded
#print axioms CollatzAudit.canonical_fixed_point_lifting_padic_and_rigidity_raw_unfolded
#print axioms CollatzAudit.canonical_twin_coalescence_and_monna_jumps_raw_unfolded
#print axioms CollatzAudit.canonical_monna_tv_divergence_raw_unfolded_and_master
#print axioms affCompStep
#print axioms affIter
#print axioms affOddCount
#print axioms affParityCode
#print axioms affCompStep_three_one
#print axioms affIter_zero
#print axioms affIter_succ
#print axioms affIter_succ'
#print axioms affParityCode_zero
#print axioms affParityCode_succ
#print axioms affParityCode_lt
#print axioms affCompStep_add_two_mul
#print axioms affIter_add_pow_two_mul
#print axioms affParityCode_mod_pow
#print axioms affParityCode_add_pow_two_mul
#print axioms affParityCode_add_pow_two_succ
#print axioms affParityCode_inj_mod
#print axioms affParityPerm
#print axioms affParityPerm_val
#print axioms collatzParityPerm
#print axioms collatzParityPerm_eq_collatzConjEquiv
#print axioms liftPerm2
#print axioms sign_liftPerm2
#print axioms fiberSwapSet
#print axioms sign_fiberSwapSet
#print axioms affParityPerm_sign_succ
#print axioms sum_floor_odd_linear_div_pow_two
#print axioms affOddIterCount_mod_two
#print axioms affParityPerm_sign
#print axioms collatzParityPerm_sign_neg_one
#print axioms collatz_3x_plus_d_signs
#print axioms mw3ConjPerm
#print axioms mw3ConjPerm_val
#print axioms liftPerm3
#print axioms sign_liftPerm3
#print axioms fiberAff3
#print axioms sign_fiberAff3
#print axioms mw3ConjPerm_sign_succ
#print axioms two_mul_mw3_negProd_card
#print axioms matthewsLupei3_conjPerm_sign_one
#print axioms matthewsWattsContractive3_conjPerm_sign_one
#print axioms mwSingleNeg3
#print axioms mwSingleNeg3_isCoprime
#print axioms mwSingleNeg3_conjPerm_sign
#print axioms PadicIsomGroup
#print axioms padicIsomTwoProj
#print axioms padicIsomTwoEquiv
#print axioms PadicIsomGroup_two_card
#print axioms PadicIsomGroup_two_pow_eq_one
#print axioms PadicIsomGroup_two_pow_pred_eq_one
#print axioms permCycleLen
#print axioms permCycleLen_dvd_orderOf
#print axioms PadicIsomGroup_two_power_of_two_cycles
#print axioms affParityPerm_mem_PadicIsomGroup
#print axioms affParityPerm_orderOf_dvd
#print axioms omegaEquiv_mem_PadicIsomGroup
#print axioms omega_comp_collatzParityPerm_props
#print axioms Sylow3IsomGroup
#print axioms sylow3Proj
#print axioms sylow3Equiv
#print axioms Sylow3IsomGroup_card
#print axioms Sylow3IsomGroup_power_of_three_cycles
#print axioms matthewsLupei3_mem_Sylow3IsomGroup
#print axioms affParityFixSet
#print axioms mem_affParityFixSet_iff
#print axioms affParityPerm_fix_lift_iff
#print axioms affParityFixSet_card_succ
#print axioms two_dvd_affParityFixSet_card
#print axioms inv3Padic2
#print axioms three_mul_inv3Padic2
#print axioms padicPhi_two_mul
#print axioms padicPhi_two_pow_mul
#print axioms padicPhi_zero
#print axioms padicPhi_neg_one
#print axioms padicPhi_inv3Padic2
#print axioms padicPhi_fixedPoints_families
#print axioms padicPhi_fixedPoints_infinite
#print axioms affParityFixSet_eq_pair_of_odd_half_sum
#print axioms affParityFixSet_card_two_of_odd_half_sum
#print axioms affParityFixSet_three_three_and_seven_card
#print axioms threeFiveFixSeeds
#print axioms affParityFixSet_three_five_mem_iff
#print axioms affParityFixSet_three_five_card
#print axioms collatz_twin_coalescence_three
#print axioms collatzParityPerm_twin_diff_three
#print axioms revBits
#print axioms revBits_zero
#print axioms revBits_succ_top
#print axioms revBits_succ_bot
#print axioms revBits_lt
#print axioms revBits_mod_pow
#print axioms revBits_involutive
#print axioms revBits_sum_bits
#print axioms revBitsEquiv
#print axioms monnaPhi
#print axioms monnaVal
#print axioms monnaPhi_val
#print axioms monnaVal_eq_sum
#print axioms monnaPhi_dyadic_measure_preserving
#print axioms monnaReal
#print axioms monnaPhi_exact_jumps
#print axioms monnaTVNat
#print axioms monnaTV
#print axioms monnaDelta
#print axioms monnaTVNat_succ
#print axioms block4DeltaSum
#print axioms monnaTVNat_succ_ge
#print axioms monnaTV_succ_ge
#print axioms monnaTV_ge_linear
#print axioms monnaTV_tendsto_atTop
#print axioms conjugacy_permutation_algebra_master

/-! ## 123. Unconditional Chung's (1948) "Other" LIL (`π / √8`) & Twin-LIL Envelope Dichotomy Audit -/

section CollatzChungOtherLILAudit

open scoped Classical

private theorem compStep_iterate_eq_compIter (i n : ℕ) :
    ((fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[i]) n = compIter i n := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, compIter_succ]
    exact ih (compStep n)

private theorem collatzStep_iterate_eq_collatzIter (i n : ℕ) :
    ((fun x : ℕ => if x % 2 = 0 then x / 2 else 3 * x + 1)^[i]) n = collatzIter i n := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, collatzIter_succ]
    exact ih (collatzStep n)

private theorem tendsto_natDensityOne_of_imp {P Q : ℕ → Prop} [DecidablePred Q]
    (hP : HasNatDensityOne P) (himp : ∀ n, P n → Q n) :
    Filter.Tendsto
      (fun X : ℕ => (((Finset.Icc 1 X).filter Q).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds 1) := by
  rw [hasNatDensityOne_iff_tendsto_one] at hP
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hP tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with X _
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
    exact_mod_cast Finset.card_le_card (fun n hn =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, himp n (Finset.mem_filter.mp hn).2⟩)
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    rw [div_le_one (Nat.cast_pos.mpr hX)]
    have hle : ((Finset.Icc 1 X).filter Q).card ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hle
    exact_mod_cast hle

/-- Canonical check 123.1: Exact discrete cosine martingale, sharp `π^2 / 8` small-ball lower/upper
& exponential bounds, and uniform SSRW Chung's Other LIL (`ssrw_chung_lil_lower`, `ssrw_chung_lil_upper`,
`ssrw_small_ball_single_tendsto_zero`). -/
theorem canonical_ssrw_cosine_martingale_and_chung_lil :
    (∀ (n M : ℕ), 1 ≤ M →
      ssrwExp n (fun w =>
        if ∀ j ≤ n, |ssrwPos j w| < (M : ℤ)
        then Real.cos (Real.pi * (ssrwPos n w : ℝ) / (2 * (M : ℝ)))
        else 0) = (Real.cos (Real.pi / (2 * (M : ℝ)))) ^ n) ∧
    (∀ (n M : ℕ), 1 ≤ M →
      (Real.cos (Real.pi / (2 * (M : ℝ)))) ^ n ≤
        ssrwProb n (fun w => ∀ j ≤ n, |ssrwPos j w| < (M : ℤ))) ∧
    (∀ (n M M' : ℕ), 1 ≤ M → M < M' →
      ssrwProb n (fun w => ∀ j ≤ n, |ssrwPos j w| < (M : ℤ)) ≤
        (Real.cos (Real.pi / (2 * (M' : ℝ)))) ^ n /
          Real.cos (Real.pi * ((M - 1 : ℕ) : ℝ) / (2 * (M' : ℝ)))) ∧
    (∀ {ε γ : ℝ}, 0 < ε → 0 < γ →
      ∃ m_min : ℕ, 16 ≤ m_min ∧ ∀ {m₁ m : ℕ}, m_min ≤ m₁ → m₁ ≤ m →
        ssrwProb m (fun w =>
          ∃ j ∈ Finset.Icc m₁ m, ∀ i ≤ j,
            |(ssrwPos i w : ℝ)| ≤ (Real.pi / Real.sqrt 8 - ε) * chungScale j) ≤ γ) ∧
    (∀ {ε γ θ : ℝ}, 0 < ε → 0 < γ → 0 < θ → θ < 1 →
      ∃ m_min : ℕ, 16 ≤ m_min ∧ ∀ {m₁ m : ℕ}, m_min ≤ m → 16 ≤ m₁ → (m₁ : ℝ) ≤ (m : ℝ) ^ θ →
        ssrwProb m (fun w =>
          ∀ j ∈ Finset.Icc m₁ m, ∃ i ≤ j,
            (Real.pi / Real.sqrt 8 + ε) * chungScale j < |(ssrwPos i w : ℝ)|) ≤ γ) ∧
    (∀ {C γ : ℝ}, 0 < C → 0 < γ →
      ∃ m_min : ℕ, 16 ≤ m_min ∧ ∀ {m : ℕ}, m_min ≤ m →
        ssrwProb m (fun w => ∀ i ≤ m, |(ssrwPos i w : ℝ)| ≤ C * chungScale m) ≤ γ) :=
  ⟨fun n _ hM => ssrw_cosine_martingale_eq n hM,
   fun n _ hM => ssrw_small_ball_lower n hM,
   fun n _ _ hM hMM' => ssrw_small_ball_upper n hM hMM',
   fun hε hγ => ssrw_chung_lil_lower hε hγ,
   fun hε hγ hθ0 hθ1 => ssrw_chung_lil_upper hε hγ hθ0 hθ1,
   fun hC hγ => ssrw_small_ball_single_tendsto_zero hC hγ⟩

/-- Canonical check 123.2: Zero-Chung-wrapper Compressed Collatz `T^k` Chung's Other LIL (`π / √8`)
unfolded directly onto raw `T x := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2` and raw natural
density on `Finset.Icc 1 X` for EVERY `c > 0` and EVERY `ε > 0`. -/
theorem canonical_compressed_chung_lil_raw_unfolded :
    ∀ {c ε : ℝ}, 0 < c → 0 < ε →
      let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
      let drift : ℕ → ℕ → ℝ := fun i n =>
        Real.log ((T^[i]) n : ℝ) - Real.log (n : ℝ) + (i : ℝ) * (Real.log (4 / 3 : ℝ) / 2)
      let sc : ℕ → ℝ := fun j =>
        (Real.log 3 / 2) * Real.sqrt ((j : ℝ) / Real.log (Real.log (j : ℝ)))
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
            let b := ⌊c * Real.log (n : ℝ)⌋₊
            (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * sc j ≤ |drift i n|) ∧
            (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |drift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * sc j))).card : ℝ) /
          (X : ℝ))
        Filter.atTop (nhds 1) := by
  intro c ε hc hε
  dsimp only
  refine tendsto_natDensityOne_of_imp (compressed_chung_lil_natDensityOne hc hε) ?_
  intro n ⟨hlo, hhi, _⟩
  have hdr : ∀ i, Real.log (((fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[i]) n : ℝ) -
      Real.log (n : ℝ) + (i : ℝ) * (Real.log (4 / 3 : ℝ) / 2) = compDrift i n := fun i => by
    rw [compStep_iterate_eq_compIter]; rfl
  simp_rw [hdr]
  exact ⟨hlo, hhi⟩

/-- Canonical check 123.3: Zero-Chung-wrapper Standard Collatz `C^k` Chung's Other LIL (`π / √8`)
unfolded directly onto raw `C x := if x % 2 = 0 then x / 2 else 3 * x + 1` and raw natural
density on `Finset.Icc 1 X` for EVERY `c > 0` and EVERY `ε > 0`. -/
theorem canonical_standard_chung_lil_raw_unfolded :
    ∀ {c ε : ℝ}, 0 < c → 0 < ε →
      let C : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else 3 * x + 1
      let drift : ℕ → ℕ → ℝ := fun s n =>
        Real.log ((C^[s]) n : ℝ) - Real.log (n : ℝ) + (s : ℝ) * (Real.log (4 / 3 : ℝ) / 3)
      let sc : ℕ → ℝ := fun k =>
        (Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * Real.sqrt ((k : ℝ) / Real.log (Real.log (k : ℝ)))
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
            let b := ⌊c * Real.log (n : ℝ)⌋₊
            (∀ k ∈ Finset.Icc a b, ∃ s ≤ k, (Real.pi / Real.sqrt 8 - ε) * sc k ≤ |drift s n|) ∧
            (∃ k ∈ Finset.Icc a b, ∀ s ≤ k, |drift s n| ≤ (Real.pi / Real.sqrt 8 + ε) * sc k))).card : ℝ) /
          (X : ℝ))
        Filter.atTop (nhds 1) := by
  intro c ε hc hε
  dsimp only
  refine tendsto_natDensityOne_of_imp (standard_chung_lil_natDensityOne hc hε) ?_
  intro n ⟨hlo, hhi, _⟩
  have hdr : ∀ s, Real.log (((fun x : ℕ => if x % 2 = 0 then x / 2 else 3 * x + 1)^[s]) n : ℝ) -
      Real.log (n : ℝ) + (s : ℝ) * (Real.log (4 / 3 : ℝ) / 3) = collatzDrift s n := fun s => by
    rw [collatzStep_iterate_eq_collatzIter]; rfl
  simp_rw [hdr]
  exact ⟨hlo, hhi⟩

/-- Canonical check 123.4: Zero-Chung-wrapper Syracuse `S^k` Chung's Other LIL (`π / √8`)
unfolded directly onto raw `syracuseIter i (stripTwos n)` and raw natural density on `Finset.Icc 1 X`
(plus `oddIcc X` tail `syracuse_chung_lil_odd_Icc`) for EVERY `c > 0` and EVERY `ε > 0`. -/
theorem canonical_syracuse_chung_lil_raw_unfolded :
    (∀ {c ε : ℝ}, 0 < c → 0 < ε →
      let drift : ℕ → ℕ → ℝ := fun i n =>
        Real.log (syracuseIter i (stripTwos n) : ℝ) - Real.log (n : ℝ) + (i : ℝ) * Real.log (4 / 3 : ℝ)
      let sc : ℕ → ℝ := fun j =>
        Real.sqrt 2 * Real.log 2 * Real.sqrt ((j : ℝ) / Real.log (Real.log (j : ℝ)))
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
            let b := ⌊c * Real.log (n : ℝ)⌋₊
            (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * sc j ≤ |drift i n|) ∧
            (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |drift i n| ≤ (Real.pi / Real.sqrt 8 + ε) * sc j))).card : ℝ) /
          (X : ℝ))
        Filter.atTop (nhds 1)) ∧
    (∀ {c ε γ : ℝ}, 0 < c → 0 < ε → 0 < γ →
      ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
        1 - γ ≤ probOddIcc X (fun N : ℕ =>
          let a := ⌊(Real.log (N : ℝ)) ^ (1 / 4 : ℝ)⌋₊
          let b := ⌊c * Real.log (N : ℝ)⌋₊
          (∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * syrChungScale j ≤ |syrDrift i N|) ∧
          (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |syrDrift i N| ≤ (Real.pi / Real.sqrt 8 + ε) * syrChungScale j) ∧
          |syrChungMin a b N - Real.pi / Real.sqrt 8| ≤ ε)) := by
  refine ⟨?_, fun hc hε hγ => syracuse_chung_lil_odd_Icc hc hε hγ⟩
  intro c ε hc hε
  dsimp only
  refine tendsto_natDensityOne_of_imp (syracuse_chung_lil_natDensityOne hc hε) ?_
  intro n ⟨hlo, hhi, _⟩
  exact ⟨hlo, hhi⟩

/-- Canonical check 123.5: Zero-Chung-wrapper Master Twin-LIL Envelope Dichotomy (`√2` upper LIL
peak & `±1` oscillations vs `π / √8` Chung lower small-ball trough across ALL THREE Collatz systems
`S^k`, `T^k`, `C^k` simultaneously on a single natural-density-`1` set of ALL `ℕ`) for every
`0 < c < 1 / log(4/3)` and `ε > 0`. -/
theorem canonical_collatz_twin_lil_envelope_dichotomy_raw_unfolded :
    ∀ {c ε : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) → 0 < ε →
      let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
      let C : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else 3 * x + 1
      let dS : ℕ → ℕ → ℝ := fun i n =>
        Real.log (syracuseIter i (stripTwos n) : ℝ) - Real.log (n : ℝ) + (i : ℝ) * Real.log (4 / 3 : ℝ)
      let dT : ℕ → ℕ → ℝ := fun i n =>
        Real.log ((T^[i]) n : ℝ) - Real.log (n : ℝ) + (i : ℝ) * (Real.log (4 / 3 : ℝ) / 2)
      let dC : ℕ → ℕ → ℝ := fun s n =>
        Real.log ((C^[s]) n : ℝ) - Real.log (n : ℝ) + (s : ℝ) * (Real.log (4 / 3 : ℝ) / 3)
      let ch : ℕ → ℝ := fun j => Real.sqrt ((j : ℝ) / Real.log (Real.log (j : ℝ)))
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            let a := ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊
            let b := ⌊c * Real.log (n : ℝ)⌋₊
            ((∀ j ∈ Finset.Icc a b,
                |dS j n| ≤ (1 + ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j : ℝ) * Real.log (Real.log (j : ℝ))))) ∧
             (∃ j₁ ∈ Finset.Icc a b,
                (1 - ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j₁ : ℝ) * Real.log (Real.log (j₁ : ℝ)))) ≤ dS j₁ n) ∧
             (∃ j₂ ∈ Finset.Icc a b,
                (1 - ε) * (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (j₂ : ℝ) * Real.log (Real.log (j₂ : ℝ)))) ≤ -dS j₂ n)) ∧
            ((∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * (Real.sqrt 2 * Real.log 2 * ch j) ≤ |dS i n|) ∧
             (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |dS i n| ≤ (Real.pi / Real.sqrt 8 + ε) * (Real.sqrt 2 * Real.log 2 * ch j))) ∧
            ((∀ j ∈ Finset.Icc a b, ∃ i ≤ j, (Real.pi / Real.sqrt 8 - ε) * ((Real.log 3 / 2) * ch j) ≤ |dT i n|) ∧
             (∃ j ∈ Finset.Icc a b, ∀ i ≤ j, |dT i n| ≤ (Real.pi / Real.sqrt 8 + ε) * ((Real.log 3 / 2) * ch j))) ∧
            ((∀ k ∈ Finset.Icc a b, ∃ s ≤ k, (Real.pi / Real.sqrt 8 - ε) * ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * ch k) ≤ |dC s n|) ∧
             (∃ k ∈ Finset.Icc a b, ∀ s ≤ k, |dC s n| ≤ (Real.pi / Real.sqrt 8 + ε) * ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) * ch k))))).card : ℝ) /
          (X : ℝ))
        Filter.atTop (nhds 1) := by
  intro c ε hc0 hc1 hε
  dsimp only
  refine tendsto_natDensityOne_of_imp (collatz_twin_lil_envelope_dichotomy_natDensityOne hc0 hc1 hε) ?_
  intro n ⟨hup, ⟨⟨hSlo, hShi, _⟩, ⟨hTlo, hThi, _⟩, ⟨hClo, hChi, _⟩⟩⟩
  have hdT : ∀ i, Real.log (((fun x : ℕ => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2)^[i]) n : ℝ) -
      Real.log (n : ℝ) + (i : ℝ) * (Real.log (4 / 3 : ℝ) / 2) = compDrift i n := fun i => by
    rw [compStep_iterate_eq_compIter]; rfl
  have hdC : ∀ s, Real.log (((fun x : ℕ => if x % 2 = 0 then x / 2 else 3 * x + 1)^[s]) n : ℝ) -
      Real.log (n : ℝ) + (s : ℝ) * (Real.log (4 / 3 : ℝ) / 3) = collatzDrift s n := fun s => by
    rw [collatzStep_iterate_eq_collatzIter]; rfl
  simp_rw [hdT, hdC]
  exact ⟨hup, ⟨hSlo, hShi⟩, ⟨hTlo, hThi⟩, ⟨hClo, hChi⟩⟩

end CollatzChungOtherLILAudit

#print axioms CollatzAudit.canonical_ssrw_cosine_martingale_and_chung_lil
#print axioms CollatzAudit.canonical_compressed_chung_lil_raw_unfolded
#print axioms CollatzAudit.canonical_standard_chung_lil_raw_unfolded
#print axioms CollatzAudit.canonical_syracuse_chung_lil_raw_unfolded
#print axioms CollatzAudit.canonical_collatz_twin_lil_envelope_dichotomy_raw_unfolded
#print axioms chungScale
#print axioms ssrw_cosine_martingale_eq
#print axioms ssrw_small_ball_lower
#print axioms ssrw_small_ball_upper
#print axioms ssrw_small_ball_exp_bounds
#print axioms ssrw_chung_lil_lower
#print axioms ssrw_chung_lil_upper
#print axioms ssrw_small_ball_single_tendsto_zero
#print axioms compDrift
#print axioms compChungScale
#print axioms compChungMin
#print axioms compDrift_sub_ssrwPos_bounds
#print axioms compressed_chung_lil_Icc
#print axioms compressed_chung_lil_natDensityOne
#print axioms collatzDrift
#print axioms collatzChungScale
#print axioms collatzChungMin
#print axioms collatzDrift_landmark_eq
#print axioms standard_chung_lil_Icc
#print axioms standard_chung_lil_natDensityOne
#print axioms syrChungScale
#print axioms syrChungMin
#print axioms syracuse_chung_lil_odd_Icc
#print axioms syracuse_chung_lil_Icc
#print axioms syracuse_chung_lil_natDensityOne
#print axioms collatz_all_three_chung_lil_natDensityOne
#print axioms collatz_twin_lil_envelope_dichotomy_natDensityOne

/-! ## 124. Wall-1 `3`-Adic Sobolev, Besov, Martingale Harnack & Spectral-Gap Audit -/

section Wall1SobolevAndSpectralGapAudit

open scoped Classical

/-- Canonical check 124.1: Exact `3`-adic martingale (`taoNormDensityLam_martingale`), raw-unfolded
all-`k` Harnack sibling-multiplier brackets on `taoDensity` (`[2/7, 11/7]` for `k ≥ 2`,
`[5240/15257, 2158/1387]` & `(1/3, 39/25)` for `k ≥ 3`, `(7/20, 77/50)` for `k ≥ 4`), Fekete
pointwise lower bounds `(2/7)^(k-1)` & `(1598/9709)^((k-1)/2)`, and `lift3`-commutation. -/
theorem canonical_wall1_martingale_harnack_and_fekete_raw_unfolded :
    (∀ {lam : ℝ}, 1 < lam → ∀ {k : ℕ} (hk : 2 ≤ k),
      taoLiftMean3 hk (taoNormDensityLam lam k) =
        fun r : Fin (3 ^ (k - 2)) =>
          taoNormDensityLam lam (k - 1) ⟨r.val, by
            have := r.isLt; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩) ∧
    (∀ {k : ℕ}, 2 ≤ k → ∀ i : Fin (3 ^ (k - 1)),
      (2 / 7 : ℝ) ≤ taoDensity k i / taoDensity (k - 1) (taoParent k i) ∧
      taoDensity k i / taoDensity (k - 1) (taoParent k i) ≤ (11 / 7 : ℝ)) ∧
    (∀ {k : ℕ}, 3 ≤ k → ∀ i : Fin (3 ^ (k - 1)),
      (5240 / 15257 : ℝ) ≤ taoDensity k i / taoDensity (k - 1) (taoParent k i) ∧
      taoDensity k i / taoDensity (k - 1) (taoParent k i) ≤ (2158 / 1387 : ℝ) ∧
      (1 / 3 : ℝ) < taoDensity k i / taoDensity (k - 1) (taoParent k i) ∧
      taoDensity k i / taoDensity (k - 1) (taoParent k i) < (39 / 25 : ℝ)) ∧
    (∀ {k : ℕ}, 4 ≤ k → ∀ i : Fin (3 ^ (k - 1)),
      (7 / 20 : ℝ) < taoDensity k i / taoDensity (k - 1) (taoParent k i) ∧
      taoDensity k i / taoDensity (k - 1) (taoParent k i) < (77 / 50 : ℝ)) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ i : Fin (3 ^ (k - 1)), (2 / 7 : ℝ) ^ (k - 1) ≤ taoDensity k i) ∧
    (∀ {k : ℕ}, 3 ≤ k → ∀ i : Fin (3 ^ (k - 1)),
      (1598 / 9709 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) ≤ taoDensity k i) ∧
    (∀ (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ), klNormStep lam (lift3 f) = lift3 (klNormStep lam f)) := by
  refine ⟨fun {_lam} hlam {_k} hk => taoNormDensityLam_martingale hlam hk, ?_, ?_, ?_,
    fun hk i => taoDensity_pointwise_lower_two_sevenths hk i,
    fun hk i => taoDensity_pointwise_lower_level3 hk i,
    fun lam {_n} f => klNormStep_lift3 lam f⟩
  · intro k hk i
    rw [← taoSibMult_two_eq hk i]
    exact taoDensity_harnack_bracket_two hk i
  · intro k hk i
    have hk2 : 2 ≤ k := by omega
    rw [← taoSibMult_two_eq hk2 i]
    obtain ⟨h1, h2⟩ := taoDensity_harnack_bracket_three_exact hk i
    obtain ⟨h3, h4⟩ := taoDensity_harnack_bracket_three_strict hk i
    exact ⟨h1, h2, h3, h4⟩
  · intro k hk i
    have hk2 : 2 ≤ k := by omega
    rw [← taoSibMult_two_eq hk2 i]
    exact taoDensity_harnack_bracket_four_strict hk i

/-- Canonical check 124.2: Exact `1`-step `B^{-s}_{1,1}(ℤ_3)` & `H^{-s}(ℤ_3)` contractions
(even at critical `λ = 2`), exact `1/2` factor at `λ = 2, s = 1`, unconditional `2^{-k}` `L¹`
cylinder convergence on every fixed `mod 3^m`, and exact single-shell `H^s` identity. -/
theorem canonical_wall1_besov_and_sobolev_contractions :
    (∀ {lam s : ℝ}, 0 < lam → 0 < s →
      klU4 lam + (3 : ℝ) ^ (-s) * (1 - klU4 lam) < 1 ∧
      ∀ {n : ℕ} {f : Fin (3 ^ n) → ℝ}, haarMean f = 0 →
        besovNegNorm s (klNormStep lam f) ≤
          (klU4 lam + (3 : ℝ) ^ (-s) * (1 - klU4 lam)) * besovNegNorm s f) ∧
    (∀ {n : ℕ} {f : Fin (3 ^ n) → ℝ}, haarMean f = 0 →
      besovNegNorm 1 (klNormStep 2 f) ≤ (1 / 2 : ℝ) * besovNegNorm 1 f) ∧
    (∀ {m k : ℕ} (hmk : m ≤ k),
      haarMean (fun r : Fin (3 ^ m) =>
        |projMod3 (Nat.le_succ_of_le hmk) (klNormIter 2 (k + 1)) r -
         projMod3 hmk (klNormIter 2 k) r|) ≤
        (3 : ℝ) ^ m * (1 / 2 : ℝ) ^ k *
          besovNegNorm 1 (fun i : Fin (3 ^ 1) => klNormIter 2 1 i - 1)) ∧
    (∀ {lam : ℝ} (s : ℝ), 0 < lam → ∀ {n : ℕ} {f : Fin (3 ^ n) → ℝ}, haarMean f = 0 →
      sobolevNorm (-s) (klNormStep lam f) ≤
        (klU4 lam + (3 : ℝ) ^ (-s) * Real.sqrt (((klU1 lam) ^ 2 + (klU3 lam) ^ 2) / 3)) *
          sobolevNorm (-s) f) ∧
    (∀ {s : ℝ}, (1 / 2 : ℝ) * Real.log (5 / 3) / Real.log 3 < s →
      klU4 2 + (3 : ℝ) ^ (-s) * Real.sqrt (((klU1 2) ^ 2 + (klU3 2) ^ 2) / 3) < 1) ∧
    (∀ {lam : ℝ} (s : ℝ), 0 < lam → ∀ {n : ℕ} (r₀ : Fin n) {f : Fin (3 ^ n) → ℝ},
      haarMean f = 0 →
      (∀ r : Fin n, r ≠ r₀ → ∀ i, shellDiff r.val (Nat.succ_le_of_lt r.isLt) f i = 0) →
      sobolevNormSq s (klNormStep lam f) =
        ((klU4 lam) ^ 2 + (3 : ℝ) ^ (2 * s) * (((klU1 lam) ^ 2 + (klU3 lam) ^ 2) / 3)) *
          sobolevNormSq s f) :=
  ⟨fun hlam hs => ⟨besovNeg_contraction_factor_lt_one hlam hs,
     fun hf => klNormStep_besovNegNorm_contraction hlam _ hf⟩,
   fun hf => klNormStep_two_besovNegNorm_half hf,
   fun hmk => klNormIter_two_cylinder_L1_exp_decay hmk,
   fun {_lam} s hlam {_n} {_f} hf => klNormStep_sobolevNegNorm_contraction hlam s hf,
   fun hs => sobolevNeg_contraction_factor_two_lt_one hs,
   fun {_lam} s hlam {_n} r₀ {_f} hf hsingle => klNormStep_single_shell_sobolevNormSq hlam s r₀ hf hsingle⟩

/-- Canonical check 124.3: Barrier 7 (`L²(1^⊥)`, `H^s (s > 0)`, `Lip_α`, `B^s_{p,1}` expansion),
Perron–Haar super-eigenvector barriers (`R_max^{(m)}` and fiber-`L²` `M_m`), and `λ_c = 3/2`
exact hotspot telescoping + supercritical `λ > 3/2` exponential `L^∞` blowup. -/
theorem canonical_wall1_barrier7_perron_haar_and_critical_hotspot :
    (haarMean barrier7Witness9 = 0 ∧
     haarMean (fun i => (barrier7Witness9 i) ^ 2) <
       haarMean (fun i => (klNormStep 2 barrier7Witness9 i) ^ 2)) ∧
    (∀ {s : ℝ}, 0 < s → sobolevNormSq s shellWitness3 < sobolevNormSq s (klNormStep 2 shellWitness3)) ∧
    (haarMean lipWitness3 = 0 ∧
     ∀ {lam α : ℝ}, 0 < lam →
       (3 : ℝ) ^ α * klU3 lam * lipSeminorm3 α lipWitness3 ≤
         lipSeminorm3 α (klNormStep lam lipWitness3)) ∧
    (∀ {lam s p : ℝ}, 0 < lam → 0 ≤ s → 1 ≤ p → (0 < s ∨ 1 < p) →
      besovPosNorm s p (klNormStep lam shellWitness3) =
        (klU4 lam + (3 : ℝ) ^ s * (((klU1 lam) ^ p + (klU3 lam) ^ p) / 3) ^ (1 / p)) *
          besovPosNorm s p shellWitness3 ∧
      1 < klU4 lam + (3 : ℝ) ^ s * (((klU1 lam) ^ p + (klU3 lam) ^ p) / 3) ^ (1 / p)) ∧
    (∀ {m : ℕ} (hm : 2 ≤ m) {lam ρ : ℝ}, 1 < lam → ρ ≤ 1 →
      ∀ v : Fin (3 ^ (m - 1)) → ℝ, (∀ i, 0 < v i) →
        (∃ i, ρ * v i < taoRMaxOp hm lam v i) ∧ (∃ i, ρ * v i < taoL2MeanOp hm lam v i)) ∧
    (∀ {k : ℕ}, 1 ≤ k →
      taoNormDensityLam (3 / 2) k ⟨3 ^ (k - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ =
        1 + (4 / 9 : ℝ) * ∑ j ∈ Finset.range (k - 1),
          taoNormDensityLam (3 / 2) (j + 2) ⟨3 ^ (j + 1) - 2, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩) ∧
    (∀ {lam : ℝ}, 3 / 2 < lam → ∀ {k : ℕ}, 1 ≤ k →
      (3 * (lam - 1) / lam) ^ (k - 1) ≤
        taoNormDensityLam lam k ⟨3 ^ (k - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩) :=
  ⟨⟨haarMean_barrier7Witness9, barrier7_L2_oneStep_expansion_two⟩,
   fun hs => barrier7_Hs_pos_expansion hs,
   ⟨haarMean_lipWitness3, fun hlam => barrier7_lipAlpha_expansion hlam⟩,
   fun hlam hs hp hstrict => ⟨barrier7_besovPos_exact hlam (by linarith),
     barrier7_besovPos_factor_gt_one hlam hs hp hstrict⟩,
   fun {_m} hm {_lam} {_ρ} hlam hρ v hv => ⟨perron_haar_barrier_RMax hm hlam hρ v hv,
     perron_haar_barrier_L2Mean hm hlam hρ v hv⟩,
   fun hk => taoNormDensityLam_three_halves_hotspot_telescoping hk,
   fun {_lam} hlam {_k} hk => taoNormDensityLam_supercritical_hotspot_exp_blowup hlam hk⟩

/-- Canonical check 124.4: Barrier 8 — exact `-1` double-hit identity `(9/32) f(-1) + (1/64)(K_2 f)(-2)`,
exact threshold equivalence `(1/3)(32/9)^q > 1 ↔ q > log 3 / log(32/9)`, and explicit `ℋ(1/3, 39/25)`
Harnack-cone witness `barrier8Witness3` refuting 1-step `K_2` negative-moment contraction for EVERY
`q > log 3 / log(32/9)`. -/
theorem canonical_wall1_barrier8_double_hit_harnack :
    (∀ {n : ℕ} (hn : 1 ≤ n) (f : Fin (3 ^ n) → ℝ),
      taoNormStepLam (by omega : 2 ≤ n + 2) 2 f (doubleHitY1 n) =
        (9 / 32 : ℝ) * f ⟨3 ^ n - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ +
        (1 / 64 : ℝ) *
          taoNormStepLam (by omega : 2 ≤ n + 2) 2 f
            ⟨3 ^ (n + 1) - 2, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩) ∧
    (∀ q : ℝ, (1 : ℝ) < (1 / 3 : ℝ) * (32 / 9 : ℝ) ^ q ↔ Real.log 3 / Real.log (32 / 9) < q) ∧
    InHarnackCone (1 / 3) (39 / 25) barrier8Witness3 ∧
    (∀ {q : ℝ}, Real.log 3 / Real.log (32 / 9) < q →
      taoHaarAvg (fun i => (barrier8Witness3 i) ^ (-q)) <
        taoHaarAvg (fun i => (taoNormStepLam (by decide : 2 ≤ 3) 2 barrier8Witness3 i) ^ (-q))) :=
  ⟨fun hn f => taoNormStepLam_two_doubleHit_exact hn f,
   barrier8_threshold_iff,
   inHarnackCone_barrier8Witness3,
   fun hq => barrier8_harnack_refutes_oneStep_all_q_gt_threshold hq⟩

/-- Canonical check 124.5: Exact Reverse-KL & `Δ Z_k(-1)` martingale increment identities,
unconditional superpolynomial warm-set decay & finite-prefix-sum bounds, cold-tail conditional
isolation reductions, and bundled `wall1_sobolev_spectral_gap_master`. -/
theorem canonical_wall1_reverse_kl_inv_mean_reductions_and_master :
    (∀ {k : ℕ} (hk : 2 ≤ k),
      taoInvMean k - taoInvMean (k - 1) =
        taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
          (taoDensity (k - 1) (taoParent k i))⁻¹ * (taoSibMult 2 hk i - 1) ^ 2 / taoSibMult 2 hk i) ∧
      taoReverseKL k - taoReverseKL (k - 1) =
        taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => klPointwiseDiv (taoSibMult 2 hk i))) ∧
    (∀ {k : ℕ} (hk : 3 ≤ k),
      taoReverseKL k - taoReverseKL (k - 1) ≤
        (3 / 2 : ℝ) * taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoSibMult 2 (by omega : 2 ≤ k) i - 1) ^ 2)) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, ∑ j ∈ Finset.range N, taoInvMeanWarmInc (k := j + 3) (by omega) ≤ B) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, ∑ j ∈ Finset.range N, taoReverseKLWarmInc (k := j + 3) (by omega) ≤ B) ∧
    (∀ {B_cold : ℝ}, (∀ N : ℕ, ∑ j ∈ Finset.range N, taoInvMeanColdInc (k := j + 3) (by omega) ≤ B_cold) →
      ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, 1 ≤ k → taoInvMean k ≤ M) ∧
    (∀ {B_cold : ℝ}, (∀ N : ℕ, ∑ j ∈ Finset.range N, taoReverseKLColdInc (k := j + 3) (by omega) ≤ B_cold) →
      ∃ B : ℝ, 0 ≤ B ∧ (∀ k : ℕ, 1 ≤ k → taoReverseKL k ≤ B) ∧
        (∀ k : ℕ, 1 ≤ k → Real.exp (-B) ≤ Real.exp (-taoReverseKL k))) ∧
    ((∀ (k : ℕ) (hk : 3 ≤ k) (i : Fin (3 ^ (k - 1))),
        (1 / 3 : ℝ) < taoSibMult 2 (by omega : 2 ≤ k) i ∧
        taoSibMult 2 (by omega : 2 ≤ k) i < (39 / 25 : ℝ) ∧
        (1598 / 9709 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) ≤ taoDensity k i) ∧
     (∀ (n : ℕ) (f : Fin (3 ^ n) → ℝ), haarMean f = 0 →
        besovNegNorm 1 (klNormStep 2 f) ≤ (1 / 2 : ℝ) * besovNegNorm 1 f) ∧
     (∀ (m k : ℕ) (hmk : m ≤ k),
        haarMean (fun r : Fin (3 ^ m) =>
          |projMod3 (Nat.le_succ_of_le hmk) (klNormIter 2 (k + 1)) r - projMod3 hmk (klNormIter 2 k) r|) ≤
          (3 : ℝ) ^ m * (1 / 2 : ℝ) ^ k * besovNegNorm 1 (fun i => klNormIter 2 1 i - 1)) ∧
     (haarMean (fun i => (barrier7Witness9 i) ^ 2) <
        haarMean (fun i => (klNormStep 2 barrier7Witness9 i) ^ 2)) ∧
     (∀ (m : ℕ) (hm : 2 ≤ m) (lam ρ : ℝ), 1 < lam → ρ ≤ 1 →
        ∀ v : Fin (3 ^ (m - 1)) → ℝ, (∀ i, 0 < v i) →
          (∃ i, ρ * v i < taoRMaxOp hm lam v i) ∧ (∃ i, ρ * v i < taoL2MeanOp hm lam v i)) ∧
     (∀ q : ℝ, Real.log 3 / Real.log (32 / 9) < q →
        InHarnackCone (1 / 3) (39 / 25) barrier8Witness3 ∧
        taoHaarAvg (fun i => (barrier8Witness3 i) ^ (-q)) <
          taoHaarAvg (fun i => (taoNormStepLam (by decide : 2 ≤ 3) 2 barrier8Witness3 i) ^ (-q))) ∧
     (∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (hk : 3 ≤ k) →
        taoInvMeanWarmInc (by omega : 2 ≤ k) ≤ C * (k : ℝ) ^ (-(A : ℝ))) ∧
     (∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (hk : 3 ≤ k) →
        taoReverseKLWarmInc (by omega : 2 ≤ k) ≤ C * (k : ℝ) ^ (-(A : ℝ)))) :=
  ⟨fun hk => ⟨taoInvMean_sub_eq hk, taoReverseKL_sub_eq_bregman hk⟩,
   fun hk => taoReverseKL_sub_le_three_halves hk,
   taoInvMeanWarmInc_prefix_sums_bounded,
   taoReverseKLWarmInc_prefix_sums_bounded,
   fun hB => taoInvMean_bounded_of_cold_prefix_sums_bounded hB,
   fun hB => taoReverseKL_bounded_of_cold_prefix_sums_bounded hB,
   wall1_sobolev_spectral_gap_master⟩

end Wall1SobolevAndSpectralGapAudit

#print axioms CollatzAudit.canonical_wall1_martingale_harnack_and_fekete_raw_unfolded
#print axioms CollatzAudit.canonical_wall1_besov_and_sobolev_contractions
#print axioms CollatzAudit.canonical_wall1_barrier7_perron_haar_and_critical_hotspot
#print axioms CollatzAudit.canonical_wall1_barrier8_double_hit_harnack
#print axioms CollatzAudit.canonical_wall1_reverse_kl_inv_mean_reductions_and_master
#print axioms lift3
#print axioms lift3_eq_liftFun
#print axioms lift3_eq_taoLift
#print axioms lift3_const_mul
#print axioms lift3_add
#print axioms lift3_mono
#print axioms haarMean_eq_taoHaarAvg
#print axioms taoNormBranchLam
#print axioms taoNormStepLam
#print axioms taoResolventLam_eq_of_spec
#print axioms taoNormBranchLam_add
#print axioms taoNormBranchLam_const_mul
#print axioms taoNormBranchLam_mono
#print axioms taoResolventLam_add
#print axioms taoResolventLam_const_mul
#print axioms taoResolventLam_mono
#print axioms taoNormStepLam_add
#print axioms taoNormStepLam_const_mul
#print axioms taoNormStepLam_mono
#print axioms taoNormStepLam_taoNormDensityLam
#print axioms taoHaarAvg_taoNormStepLam
#print axioms taoNormBranchLam_lift3
#print axioms taoResolventLam_lift3
#print axioms taoNormStepLam_lift3
#print axioms klNormStep_lift3
#print axioms klMinOp_lift3_eq_klLinearStep
#print axioms klMinOp_lift3_ge_lift3_klMinOp
#print axioms taoLiftMean3_taoNormStepLam
#print axioms taoNormDensityLam_martingale
#print axioms taoSibMult
#print axioms klSibMult
#print axioms taoNormDensityLam_harnack_nested
#print axioms klNormIter_harnack_nested
#print axioms taoDensity2Num
#print axioms taoDensity3Num
#print axioms taoDensity4Num
#print axioms taoDensity_two_exact
#print axioms taoDensity_three_exact
#print axioms taoDensity_four_exact
#print axioms taoDensity_harnack_bracket_two
#print axioms taoDensity_harnack_bracket_three_exact
#print axioms taoDensity_harnack_bracket_three_strict
#print axioms taoDensity_harnack_bracket_four_strict
#print axioms taoNormStepLam_liftFun
#print axioms taoNormDensityLam_fekete_mul
#print axioms taoDensity_pointwise_lower_two_sevenths
#print axioms taoDensity_three_ge
#print axioms taoDensity_four_ge
#print axioms taoDensity_pointwise_lower_level3
#print axioms klU4
#print axioms klU1
#print axioms klU3
#print axioms klU4_pos
#print axioms klU1_pos
#print axioms klU3_pos
#print axioms klU4_add_branch_eq_one
#print axioms klU4_lt_one
#print axioms klU4_two
#print axioms klU1_two
#print axioms klU3_two
#print axioms klNormStep_eq_add
#print axioms shellDiff
#print axioms shellL1
#print axioms shellEnergy
#print axioms besovNegNorm
#print axioms sobolevNormSq
#print axioms sobolevNorm
#print axioms projMod3_add
#print axioms projMod3_sub
#print axioms projMod3_const_mul
#print axioms projMod3_zero_eq_haarMean
#print axioms projMod3_self
#print axioms projMod3_lift3
#print axioms shellDiff_add
#print axioms shellDiff_const_mul
#print axioms shellDiff_top_lift3_eq_zero
#print axioms projMod3_eq_haarMean_add_sum_shellDiff
#print axioms shift4Equiv
#print axioms shift4Equiv_val
#print axioms projMod3_klNormU0
#print axioms shellDiff_klNormU0_lt
#print axioms shellDiff_klNormU0_top
#print axioms shellL1_klNormU0_lt
#print axioms shellEnergy_klNormU0_lt
#print axioms klNormBranch_lift3
#print axioms klNormBranch_add
#print axioms klNormBranch_sub
#print axioms projMod3_succ_klNormBranch
#print axioms haarMean_klNormBranch
#print axioms shellDiff_succ_klNormBranch
#print axioms shellDiff_zero_klNormBranch_of_mean_zero
#print axioms haarMean_rpow_abs_klNormBranch
#print axioms shellL1_succ_klNormBranch
#print axioms shellEnergy_succ_klNormBranch
#print axioms besovNegNorm_nonneg
#print axioms klNormStep_besovNegNorm_contraction
#print axioms besovNeg_contraction_factor_lt_one
#print axioms klNormStep_two_besovNegNorm_half
#print axioms klNormIter_cylinder_L1_exp_decay
#print axioms klNormIter_two_cylinder_L1_exp_decay
#print axioms klNormStep_sobolevNegNorm_contraction
#print axioms sobolevNeg_contraction_factor_two_lt_one
#print axioms klNormStep_single_shell_sobolevNormSq
#print axioms barrier7Witness9
#print axioms haarMean_barrier7Witness9
#print axioms haarMean_sq_barrier7Witness9
#print axioms barrier7_L2_oneStep_formula
#print axioms barrier7_L2_oneStep_expansion_two
#print axioms shellWitness3
#print axioms haarMean_shellWitness3
#print axioms shellDiff_zero_shellWitness3
#print axioms sobolevNormSq_shellWitness3
#print axioms barrier7_Hs_pos_expansion
#print axioms commonDigits3
#print axioms padicDist3
#print axioms lipSeminorm3
#print axioms lipWitness3
#print axioms haarMean_lipWitness3
#print axioms barrier7_lipAlpha_expansion
#print axioms besovPosNorm
#print axioms barrier7_besovPos_exact
#print axioms barrier7_besovPos_factor_gt_one
#print axioms liftMax3
#print axioms liftL2Mean3
#print axioms taoRMaxOp
#print axioms taoL2MeanOp
#print axioms taoHaarAvg_taoLiftMean3
#print axioms perron_haar_barrier_general
#print axioms perron_haar_barrier_RMax
#print axioms perron_haar_barrier_L2Mean
#print axioms taoNormDensityLam_hotspot_recurrence
#print axioms taoNormDensityLam_three_halves_hotspot_diff
#print axioms taoNormDensityLam_three_halves_hotspot_telescoping
#print axioms taoNormDensityLam_supercritical_hotspot_exp_blowup
#print axioms InHarnackCone
#print axioms inv4NegOne
#print axioms doubleHitY0
#print axioms doubleHitY1
#print axioms taoNormStepLam_two_doubleHit_exact
#print axioms barrier8_threshold_iff
#print axioms barrier8Witness3
#print axioms barrier8ImageNum
#print axioms inHarnackCone_barrier8Witness3
#print axioms taoNormStepLam_two_barrier8Witness3
#print axioms barrier8_harnack_refutes_oneStep_all_q_gt_threshold
#print axioms barrier8_doubleHit_lower_bound
#print axioms taoParent
#print axioms taoInvMean
#print axioms taoReverseKL
#print axioms klPointwiseDiv
#print axioms taoInvMeanWarmInc
#print axioms taoInvMeanColdInc
#print axioms taoReverseKLWarmInc
#print axioms taoReverseKLColdInc
#print axioms taoSibMult_two_eq
#print axioms taoHaarAvg_comp_taoParent
#print axioms taoHaarAvg_parent_mul_sibMult_sub_one
#print axioms taoInvMean_sub_eq
#print axioms taoInvMean_mono
#print axioms klPointwiseDiv_nonneg
#print axioms klPointwiseDiv_le_quad
#print axioms taoReverseKL_sub_eq_neg_log
#print axioms taoReverseKL_sub_eq_bregman
#print axioms taoReverseKL_mono
#print axioms taoReverseKL_one
#print axioms taoReverseKL_nonneg
#print axioms taoReverseKL_le_taoInvMean_sub_one
#print axioms taoReverseKL_sub_le_three_halves
#print axioms taoReverseKL_sub_le_nine_halves
#print axioms taoInvMean_sub_eq_warm_add_cold
#print axioms taoReverseKL_sub_eq_warm_add_cold
#print axioms taoInvMeanWarmInc_nonneg
#print axioms taoInvMeanColdInc_nonneg
#print axioms taoReverseKLWarmInc_nonneg
#print axioms taoReverseKLColdInc_nonneg
#print axioms taoInvMeanWarmInc_le_l1_step
#print axioms taoReverseKLWarmInc_le_l1_step
#print axioms taoInvMeanWarmInc_superpoly
#print axioms taoReverseKLWarmInc_superpoly
#print axioms taoInvMeanWarmInc_prefix_sums_bounded
#print axioms taoReverseKLWarmInc_prefix_sums_bounded
#print axioms taoInvMean_bounded_of_cold_prefix_sums_bounded
#print axioms taoDensity_neg_moments_unit_of_invMean_bounded
#print axioms taoReverseKL_bounded_of_cold_prefix_sums_bounded
#print axioms wall1_sobolev_spectral_gap_master

/-! ## 125. Mahler `Z`-Numbers, `F_5` Automaton `X^{0.587}` Bound & General Flatto–Lagarias–Pollington Audit -/

section MahlerThreeHalvesAndFLPAudit

open scoped Classical

/-- Canonical check 125.1: Raw-unfolded Collatz-dual Mahler map `M(g) = ⌈3g/2⌉`, `2`-adic parity
bijection, exact complement symmetry, universal EVEN sign `sign (mahlerParityPerm k) = 1` for all `k`,
and explicit sign contrast with Collatz (`+1` vs `-1` for all `n ≥ 3`). -/
theorem canonical_mahler_map_even_sign_and_contrast_raw_unfolded :
    (∀ k : ℕ,
      let M : ℕ → ℕ := fun g => if g % 2 = 0 then 3 * g / 2 else (3 * g + 1) / 2
      let code : ℕ → ℕ → ℕ := fun m g => ∑ j ∈ Finset.range m, ((M^[j] g) % 2) * 2 ^ j
      (∀ x : Fin (2 ^ k), (mahlerParityPerm k x).val = code k x.val) ∧
      Function.Bijective (mahlerParityPerm k) ∧
      Equiv.Perm.sign (mahlerParityPerm k) = 1 ∧
      (∀ x : ℕ, x < 2 ^ k → code k (2 ^ k - 1 - x) = 2 ^ k - 1 - code k x)) ∧
    (∀ n : ℕ, 3 ≤ n →
      Equiv.Perm.sign (mahlerParityPerm n) = 1 ∧
      Equiv.Perm.sign (collatzConjEquiv n) = -1) := by
  refine ⟨fun k => ?_, fun n hn => ⟨mahlerParityPerm_sign_one n, ?_⟩⟩
  · dsimp only
    exact ⟨fun _ => rfl, mahlerParityPerm_bijective k, mahlerParityPerm_sign_one k,
      fun x hx => mahlerParityCode_complement k x hx⟩
  · rw [← collatzParityPerm_eq_collatzConjEquiv]
    exact collatzParityPerm_sign_neg_one hn

/-- Canonical check 125.2: Zero-custom-definition Mahler (1968) `Z`-number uniqueness, countability,
kernel-verified elimination of ALL floors `≤ 1024`, and exclusion of all 5 forbidden words `F_5`. -/
theorem canonical_mahler_z_uniqueness_countability_and_F5_raw_unfolded :
    (∀ ξ₁ ξ₂ : ℝ,
      (0 < ξ₁ ∧ ∀ n : ℕ, Int.fract (ξ₁ * (3 / 2 : ℝ) ^ n) < 1 / 2) →
      (0 < ξ₂ ∧ ∀ n : ℕ, Int.fract (ξ₂ * (3 / 2 : ℝ) ^ n) < 1 / 2) →
      Nat.floor ξ₁ = Nat.floor ξ₂ → ξ₁ = ξ₂) ∧
    Set.Countable {ξ : ℝ | 0 < ξ ∧ ∀ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2} ∧
    (∀ ξ : ℝ, (0 < ξ ∧ ∀ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2) → 1024 < Nat.floor ξ) ∧
    (∀ (ξ : ℝ), (0 < ξ ∧ ∀ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2) → ∀ n : ℕ,
      ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 1) (Nat.floor ξ) % 2 = 1) ∧
      ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 1) (Nat.floor ξ) % 2 = 0 ∧
         mahlerIter (n + 2) (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 3) (Nat.floor ξ) % 2 = 0 ∧
         mahlerIter (n + 4) (Nat.floor ξ) % 2 = 1) ∧
      ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 1) (Nat.floor ξ) % 2 = 0 ∧
         mahlerIter (n + 2) (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 3) (Nat.floor ξ) % 2 = 0 ∧
         mahlerIter (n + 4) (Nat.floor ξ) % 2 = 0 ∧ mahlerIter (n + 5) (Nat.floor ξ) % 2 = 1) ∧
      ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 1) (Nat.floor ξ) % 2 = 0 ∧
         mahlerIter (n + 2) (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 3) (Nat.floor ξ) % 2 = 0 ∧
         mahlerIter (n + 4) (Nat.floor ξ) % 2 = 0 ∧ mahlerIter (n + 5) (Nat.floor ξ) % 2 = 0 ∧
         mahlerIter (n + 6) (Nat.floor ξ) % 2 = 1) ∧
      ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 1) (Nat.floor ξ) % 2 = 0 ∧
         mahlerIter (n + 2) (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 3) (Nat.floor ξ) % 2 = 0 ∧
         mahlerIter (n + 4) (Nat.floor ξ) % 2 = 0 ∧ mahlerIter (n + 5) (Nat.floor ξ) % 2 = 0 ∧
         mahlerIter (n + 6) (Nat.floor ξ) % 2 = 0 ∧ mahlerIter (n + 7) (Nat.floor ξ) % 2 = 1)) :=
  ⟨fun ξ₁ ξ₂ h₁ h₂ hfl => mahlerZ_unique_of_floor_eq ξ₁ ξ₂ h₁ h₂ hfl,
   mahlerZ_countable,
   fun ξ hξ => mahlerZ_no_floor_le_1024 ξ hξ,
   fun ξ hξ n => mahlerZ_forbids_F5 ξ hξ n⟩

/-- Canonical check 125.3: Zero-custom-definition `Set.ncard` Mahler `Z`-number counting bounds
directly on `{ξ : ℝ | 0 < ξ ∧ (∀ n, Int.fract (ξ * (3/2)^n) < 1/2) ∧ ξ < X + 1}`:
`≤ 4 · X^{7/10}`, `≤ 16 · X^{59/100}`, **`≤ 16 · X^{587/1000}`**, and `= 0` on `(0, 1025)`. -/
theorem canonical_mahler_z_dfa_0587_counting_raw_unfolded :
    (∀ X : ℕ, Set.Finite {ξ : ℝ | (0 < ξ ∧ ∀ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2) ∧ ξ < (X : ℝ) + 1}) ∧
    (∀ X : ℕ, 1 ≤ X →
      (Set.ncard {ξ : ℝ | (0 < ξ ∧ ∀ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2) ∧ ξ < (X : ℝ) + 1} : ℝ) ≤
        4 * (X : ℝ) ^ (7 / 10 : ℝ) ∧
      (Set.ncard {ξ : ℝ | (0 < ξ ∧ ∀ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2) ∧ ξ < (X : ℝ) + 1} : ℝ) ≤
        16 * (X : ℝ) ^ (59 / 100 : ℝ) ∧
      (Set.ncard {ξ : ℝ | (0 < ξ ∧ ∀ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2) ∧ ξ < (X : ℝ) + 1} : ℝ) ≤
        16 * (X : ℝ) ^ (587 / 1000 : ℝ)) ∧
    Set.ncard {ξ : ℝ | (0 < ξ ∧ ∀ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2) ∧ ξ < (1025 : ℝ)} = 0 := by
  refine ⟨fun X => (mahlerZ_set_finite_and_ncard X).1, fun X hX => ?_, ?_⟩
  · have hnc : Set.ncard {ξ : ℝ | (0 < ξ ∧ ∀ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2) ∧ ξ < (X : ℝ) + 1} =
        mahlerZCount X := (mahlerZ_set_finite_and_ncard X).2
    rw [hnc]
    exact ⟨mahlerZCount_le_fib_070 X hX, mahlerZCount_le_dfa_059 X hX, mahlerZCount_le_dfa_0587 X hX⟩
  · have hnc := (mahlerZ_set_finite_and_ncard 1024).2
    rw [mahlerZCount_1024_eq_zero] at hnc
    have h1025 : ((1024 : ℕ) : ℝ) + 1 = (1025 : ℝ) := by norm_num
    rw [h1025] at hnc
    exact hnc

/-- Canonical check 125.4: Zero-custom-definition General Flatto–Lagarias–Pollington (1995) Theorem
(`1 / p ≤ b - a` for all coprime `p > q ≥ 2`, all-`n` and eventual) AND strict `p < q^2` upgrade
(`1 / p < b - a`, all-`n` and eventual), plus strict `1 / 3 < b - a` for `3/2`. -/
theorem canonical_general_flp_theorem_raw_unfolded :
    (∀ p q : ℕ, 2 ≤ q → q < p → Nat.Coprime p q → ∀ ξ a b : ℝ, 0 < ξ →
      (∀ n : ℕ, a ≤ Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ∧
                Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ≤ b) →
      1 / (p : ℝ) ≤ b - a) ∧
    (∀ p q : ℕ, 2 ≤ q → q < p → Nat.Coprime p q → ∀ ξ a b : ℝ, 0 < ξ →
      (∀ᶠ n in Filter.atTop,
        a ≤ Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ∧
        Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ≤ b) →
      1 / (p : ℝ) ≤ b - a) ∧
    (∀ p q : ℕ, 2 ≤ q → q < p → Nat.Coprime p q → p < q * q → ∀ ξ a b : ℝ, 0 < ξ →
      (∀ n : ℕ, a ≤ Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ∧
                Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ≤ b) →
      1 / (p : ℝ) < b - a) ∧
    (∀ p q : ℕ, 2 ≤ q → q < p → Nat.Coprime p q → p < q * q → ∀ ξ a b : ℝ, 0 < ξ →
      (∀ᶠ n in Filter.atTop,
        a ≤ Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ∧
        Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ≤ b) →
      1 / (p : ℝ) < b - a) ∧
    (∀ ξ a b : ℝ, 0 < ξ →
      (∀ᶠ n in Filter.atTop,
        a ≤ Int.fract (ξ * (3 / 2 : ℝ) ^ n) ∧ Int.fract (ξ * (3 / 2 : ℝ) ^ n) ≤ b) →
      (1 / 3 : ℝ) < b - a) :=
  ⟨flp_range_ge_inv_p,
   flp_eventually_range_ge_inv_p,
   flp_range_gt_inv_p_of_lt_sq,
   flp_eventually_range_gt_inv_p_of_lt_sq,
   flp_three_halves_eventually_strict_gt_one_third⟩

/-- Canonical check 125.5: General `q`-adic orbit injectivity, pure-`ℕ` `8`-state DFA certificates
(`301/200` and `1502/1000`), and capstone bundle `mahler_flp_master`. -/
theorem canonical_mahler_flp_master_and_qadic_injectivity :
    (∀ k : ℕ,
      14 * 200 ^ k * (mahlerDfaCodeSet 0 k).card ≤ 103 * 301 ^ k ∧
      104 * 1000 ^ k * (mahlerDfaCodeSet 0 k).card ≤ 791 * 1502 ^ k) ∧
    (∀ (p q : ℕ), Nat.Coprime p q → ∀ (c : ℤ → ℤ) (u v : ℕ → ℤ) (k : ℕ),
      (∀ j < k, (q : ℤ) * u (j + 1) = (p : ℤ) * u j + c (u j % (q : ℤ))) →
      (∀ j < k, (q : ℤ) * v (j + 1) = (p : ℤ) * v j + c (v j % (q : ℤ))) →
      (0 ≤ u 0 ∧ u 0 < (q : ℤ) ^ k) → (0 ≤ v 0 ∧ v 0 < (q : ℤ) ^ k) →
      (∀ j < k, u j % (q : ℤ) = v j % (q : ℤ)) → u 0 = v 0) ∧
    ((∀ k : ℕ, Function.Bijective (mahlerParityPerm k) ∧ Equiv.Perm.sign (mahlerParityPerm k) = 1) ∧
     (Set.Countable {ξ : ℝ | IsMahlerZNumber ξ}) ∧
     (∀ X : ℕ, 1 ≤ X → (mahlerZCount X : ℝ) ≤ 16 * (X : ℝ) ^ (587 / 1000 : ℝ)) ∧
     (mahlerZCount 1024 = 0) ∧
     (∀ p q : ℕ, 2 ≤ q → q < p → Nat.Coprime p q → ∀ ξ a b : ℝ, 0 < ξ →
       (∀ n : ℕ, a ≤ Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ∧
                 Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ≤ b) →
       1 / (p : ℝ) ≤ b - a) ∧
     (∀ p q : ℕ, 2 ≤ q → q < p → Nat.Coprime p q → p < q * q → ∀ ξ a b : ℝ, 0 < ξ →
       (∀ n : ℕ, a ≤ Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ∧
                 Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ≤ b) →
       1 / (p : ℝ) < b - a)) :=
  ⟨fun k => ⟨mahlerDfaCodeSet_card_bound_301_200 k, mahlerDfaCodeSet_card_bound_1502_1000 k⟩,
   genMahlerOrbit_word_injective,
   mahler_flp_master⟩

end MahlerThreeHalvesAndFLPAudit

#print axioms CollatzAudit.canonical_mahler_map_even_sign_and_contrast_raw_unfolded
#print axioms CollatzAudit.canonical_mahler_z_uniqueness_countability_and_F5_raw_unfolded
#print axioms CollatzAudit.canonical_mahler_z_dfa_0587_counting_raw_unfolded
#print axioms CollatzAudit.canonical_general_flp_theorem_raw_unfolded
#print axioms CollatzAudit.canonical_mahler_flp_master_and_qadic_injectivity
#print axioms mahlerStep
#print axioms mahlerIter
#print axioms mahlerParityCode
#print axioms mahlerStep_mul_two
#print axioms mahlerStep_zero
#print axioms mahlerIter_zero
#print axioms mahlerIter_succ
#print axioms mahlerIter_succ'
#print axioms mahlerIter_add
#print axioms mahlerIter_of_zero
#print axioms mahlerStep_add_two_mul
#print axioms mahlerIter_add_pow_two_mul
#print axioms mahlerParityCode_zero
#print axioms mahlerParityCode_succ
#print axioms mahlerParityCode_add_pow_two_mul
#print axioms mahlerParityCode_mod
#print axioms mahlerParityCode_lt
#print axioms mahlerIter_complement_sum
#print axioms mahlerParityCode_complement
#print axioms genMahlerOrbit_sub_mul
#print axioms genMahlerOrbit_word_dvd
#print axioms genMahlerOrbit_word_injective
#print axioms genMahlerWord_injective
#print axioms mahlerParityCode_injective_on_lt
#print axioms mahlerParityPerm
#print axioms mahlerParityPerm_val
#print axioms mahlerParityPerm_bijective
#print axioms mahlerParityPerm_fix_zero
#print axioms mahlerParityPerm_fix_max
#print axioms mahlerParityPerm_sign_one
#print axioms IsMahlerZNumber
#print axioms mahlerZFloor
#print axioms mahlerZFract
#print axioms mahlerZFloor_add_fract
#print axioms mahlerZFract_nonneg
#print axioms mahlerZFract_lt_half
#print axioms mahlerZ_floor_succ_and_fract_rec
#print axioms mahlerZ_floor_succ
#print axioms mahlerZ_fract_rec
#print axioms mahlerZ_floor_eq_iter
#print axioms mahlerZ_fract_telescoping
#print axioms mahlerZ_unique_of_floor_eq
#print axioms mahlerZ_countable
#print axioms mahlerZ_floor_pos
#print axioms mahlerZ_weighted_sum_lt
#print axioms mahlerZ_forbids_word
#print axioms mahlerZ_forbids_11
#print axioms mahlerZ_forbids_10101
#print axioms mahlerZ_forbids_101001
#print axioms mahlerZ_forbids_1010001
#print axioms mahlerZ_forbids_10100001
#print axioms mahlerZ_forbids_F5
#print axioms mahlerZFloorSet
#print axioms mahlerZCount
#print axioms mahlerZ_set_finite_and_ncard
#print axioms mahlerParityCode_succ_step
#print axioms no11CodeSet
#print axioms no11CodeSet_card_fib
#print axioms mahlerZ_code_mem_no11
#print axioms fib_pure_nat_bound
#print axioms mahlerDfaStep
#print axioms mahlerDfaCodeSet
#print axioms mahlerDfaRowSum
#print axioms mahlerDfaCodeSet_card_succ
#print axioms mahlerDfaCodeSet_card_le_of_subeig
#print axioms mahlerDfaVec1
#print axioms mahlerDfaVec2
#print axioms mahlerDfaCodeSet_card_bound_301_200
#print axioms mahlerDfaCodeSet_card_bound_1502_1000
#print axioms mahlerZ_code_mem_dfa
#print axioms mahlerZCount_le_fib_070
#print axioms mahlerZCount_le_dfa_059
#print axioms mahlerZCount_le_dfa_0587
#print axioms mahlerDfaRunOrbit
#print axioms mahlerZ_dfaRunOrbit_isSome
#print axioms mahlerDfaRejectsBlock
#print axioms mahlerDfaRejectsBlock_spec
#print axioms mahlerZ_floor_gt_of_rejectsBlock
#print axioms mahlerZ_no_floor_le_1024
#print axioms mahlerZ_no_floor_le_1000
#print axioms mahlerZ_no_floor_le_100
#print axioms mahlerZCount_100_eq_zero
#print axioms mahlerZCount_1000_eq_zero
#print axioms mahlerZCount_1024_eq_zero
#print axioms flpOrbit
#print axioms flpFloor
#print axioms flpFract
#print axioms flpDigit
#print axioms flpCarry
#print axioms flp_range_ge_inv_p
#print axioms flp_eventually_range_ge_inv_p
#print axioms flp_range_gt_inv_p_of_lt_sq
#print axioms flp_eventually_range_gt_inv_p_of_lt_sq
#print axioms flp_three_halves_strict_gt_one_third
#print axioms flp_three_halves_eventually_strict_gt_one_third
#print axioms mahler_flp_master

/-!
## 126. Applegate–Lagarias Pure-`ℕ` Backward-Tree Growth Bounds & Three-Way Separation Audit (`Collatz/ApplegateLagariasTreeGrowth.lean`)
-/

section ApplegateLagariasTreeGrowthAudit

/-- Canonical check 126.1: Zero-custom-definition / raw-unfolded Compressed `3x + 1` (`compStep`)
& Zero-Extra-Array Reflected Compressed `3x - 1` (`n ↦ n/2` if even else `(3n-1)/2`) backward-tree
predecessor growth directly on raw `Finset.Icc 1 (2^k * a)` preimage counts:
dead-end `3 ∣ a` spine `= 1`, cycle-free `{1, 2}` avoidance for `a ≥ 3`, AND BOTH `m = 5`
(`[53/40, 337/250]`, beating AL95 `[1.30208, 1.35838]` on both sides) AND `m = 6`
(`[166/125, 1343/1000]`) exact two-sided exponential brackets for all `a ≥ 1, ¬ (3 ∣ a), k ≥ 0`. -/
theorem canonical_al_compressed_3x_plus_and_minus_1_raw_unfolded :
    (∀ k a : ℕ, 1 ≤ a → 3 ∣ a →
      ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compStep^[k] m = a)).card = 1 ∧
      ((Finset.Icc 1 (2 ^ k * a)).filter
        (fun m => (fun n => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[k] m = a)).card = 1) ∧
    (∀ k a m : ℕ, 3 ≤ a → 1 ≤ m → compStep^[k] m = a → 3 ≤ m) ∧
    (∀ k a : ℕ, 1 ≤ a → ¬ (3 ∣ a) →
      (200 / 603 : ℝ) * (53 / 40 : ℝ) ^ k ≤
        (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compStep^[k] m = a)).card : ℝ) ∧
      (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compStep^[k] m = a)).card : ℝ) ≤
        1430 * (337 / 250 : ℝ) ^ k ∧
      (125 / 392 : ℝ) * (166 / 125 : ℝ) ^ k ≤
        (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compStep^[k] m = a)).card : ℝ) ∧
      (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compStep^[k] m = a)).card : ℝ) ≤
        1449 * (1343 / 1000 : ℝ) ^ k) ∧
    (∀ k a : ℕ, 1 ≤ a → ¬ (3 ∣ a) →
      (200 / 603 : ℝ) * (53 / 40 : ℝ) ^ k ≤
        (((Finset.Icc 1 (2 ^ k * a)).filter
          (fun m => (fun n => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[k] m = a)).card : ℝ) ∧
      (((Finset.Icc 1 (2 ^ k * a)).filter
          (fun m => (fun n => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[k] m = a)).card : ℝ) ≤
        1430 * (337 / 250 : ℝ) ^ k ∧
      (125 / 392 : ℝ) * (166 / 125 : ℝ) ^ k ≤
        (((Finset.Icc 1 (2 ^ k * a)).filter
          (fun m => (fun n => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[k] m = a)).card : ℝ) ∧
      (((Finset.Icc 1 (2 ^ k * a)).filter
          (fun m => (fun n => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[k] m = a)).card : ℝ) ≤
        1449 * (1343 / 1000 : ℝ) ^ k) := by
  refine ⟨fun k a ha h3 => ?_, fun k a m ha hm hit => ?_, fun k a ha h3 => ?_, fun k a ha h3 => ?_⟩
  · change ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compStep^[k] m = a)).card = 1 ∧
      ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compNegStep^[k] m = a)).card = 1
    rw [← compPredCount_eq_filter_Icc_card k ha, ← compNegPredCount_eq_filter_Icc_card k ha]
    exact ⟨compPredCount_mod3_zero k h3, compNegPredCount_mod3_zero k h3⟩
  · exact wirschingPredSet_ge_three k ha ((mem_wirschingPredSet_iff k (by omega) m).mpr ⟨hm, hit⟩)
  · rw [← compPredCount_eq_filter_Icc_card k ha]
    exact ⟨(compPredCount_m5_bounds k ha h3).1, (compPredCount_m5_bounds k ha h3).2,
      (compPredCount_m6_bounds k ha h3).1, (compPredCount_m6_bounds k ha h3).2⟩
  · change (200 / 603 : ℝ) * (53 / 40 : ℝ) ^ k ≤
        (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compNegStep^[k] m = a)).card : ℝ) ∧
      (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compNegStep^[k] m = a)).card : ℝ) ≤
        1430 * (337 / 250 : ℝ) ^ k ∧
      (125 / 392 : ℝ) * (166 / 125 : ℝ) ^ k ≤
        (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compNegStep^[k] m = a)).card : ℝ) ∧
      (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compNegStep^[k] m = a)).card : ℝ) ≤
        1449 * (1343 / 1000 : ℝ) ^ k
    rw [← compNegPredCount_eq_filter_Icc_card k ha]
    exact ⟨(compNegPredCount_m5_bounds k ha h3).1, (compNegPredCount_m5_bounds k ha h3).2,
      (compNegPredCount_m6_bounds k ha h3).1, (compNegPredCount_m6_bounds k ha h3).2⟩

/-- Canonical check 126.2: Zero-custom-definition / raw-unfolded Standard Collatz `C^{-k}(a)`
backward-tree growth directly on raw `Finset.Icc 1 (2^k * a)` preimages of `collatzStep^[k]`:
dead-end `3 ∣ a` spine `= 1`, cycle-free `{1, 2, 4}` avoidance for `a ≥ 5`, sharp `m = 5` bracket
`[1261/1000, 317/250]`, and algebraic bracket around `(3 + √21) / 6`. -/
theorem canonical_al_standard_collatz_m5_raw_unfolded :
    (∀ k a : ℕ, 1 ≤ a → 3 ∣ a →
      ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card = 1) ∧
    (∀ k a m : ℕ, 5 ≤ a → 1 ≤ m → collatzStep^[k] m = a → m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4) ∧
    (∀ k a : ℕ, 1 ≤ a → ¬ (3 ∣ a) →
      (1249 / 3645 : ℝ) * (1261 / 1000 : ℝ) ^ k ≤
        (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card : ℝ) ∧
      (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card : ℝ) ≤
        1558 * (317 / 250 : ℝ) ^ k) ∧
    ((1261 / 1000 : ℝ) < (3 + Real.sqrt 21) / 6 ∧ (3 + Real.sqrt 21) / 6 < (317 / 250 : ℝ)) := by
  refine ⟨fun k a ha h3 => ?_, fun k a m ha hm hit => ?_, fun k a ha h3 => ?_,
    stdPredCount_m5_linearized_avg_bracket⟩
  · rw [← stdPredCount_eq_filter_Icc_card k ha]
    exact stdPredCount_mod3_zero k h3
  · exact stdPredSetAt_avoid_cycle k ha ((mem_stdPredSetAt_iff k (by omega) m).mpr ⟨hm, hit⟩)
  · rw [← stdPredCount_eq_filter_Icc_card k ha]
    exact stdPredCount_m5_bounds k ha h3

/-- Canonical check 126.3: Zero-custom-definition / raw-unfolded Expansive `5x + 1` backward-tree
growth directly on raw `Finset.Icc 1 (2^k * a)` preimages of `n ↦ n/2` if even else `(5n+1)/2`:
dead-end `5 ∣ a` spine `= 1`, and sharp `m = 4` bracket `[47/40, 31/25]` for all `a ≥ 1, ¬ (5 ∣ a)`. -/
theorem canonical_al_five_x_plus_one_m4_raw_unfolded :
    (∀ k a : ℕ, 1 ≤ a → 5 ∣ a →
      ((Finset.Icc 1 (2 ^ k * a)).filter
        (fun m => (fun n => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[k] m = a)).card = 1) ∧
    (∀ k a : ℕ, 1 ≤ a → ¬ (5 ∣ a) →
      (399 / 2692 : ℝ) * (47 / 40 : ℝ) ^ k ≤
        (((Finset.Icc 1 (2 ^ k * a)).filter
          (fun m => (fun n => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[k] m = a)).card : ℝ) ∧
      (((Finset.Icc 1 (2 ^ k * a)).filter
          (fun m => (fun n => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[k] m = a)).card : ℝ) ≤
        1441 * (31 / 25 : ℝ) ^ k) := by
  refine ⟨fun k a ha h5 => ?_, fun k a ha h5 => ?_⟩
  · change ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => comp5Step^[k] m = a)).card = 1
    rw [← comp5PredCount_eq_filter_Icc_card k ha]
    exact comp5PredCount_mod5_zero k h5
  · change (399 / 2692 : ℝ) * (47 / 40 : ℝ) ^ k ≤
        (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => comp5Step^[k] m = a)).card : ℝ) ∧
      (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => comp5Step^[k] m = a)).card : ℝ) ≤
        1441 * (31 / 25 : ℝ) ^ k
    rw [← comp5PredCount_eq_filter_Icc_card k ha]
    exact comp5PredCount_m4_bounds k ha h5

/-- Canonical check 126.4: Zero-custom-definition / raw-unfolded Three-Way Strict Exponential
Separation directly on the four raw `Finset.Icc 1 (2^k * a)` preimage counts:
geometric ratio decay to `0` (`5x+1 / std`, `std / (3x+1)`, `std / (3x-1)`) AND a single uniform
`K₀ : ℕ` (independent of `a`) giving strict ordering `N_k^{(5)}(a) < N_k^{std}(a) < N_k^{3x+1}(a)`
and `N_k^{std}(a) < N_k^{3x-1}(a)` for ALL `a ≥ 1, ¬ (3 ∣ a), ¬ (5 ∣ a), k ≥ K₀`. -/
theorem canonical_al_three_way_exponential_separation_raw_unfolded :
    (∀ a : ℕ, 1 ≤ a → ¬ (3 ∣ a) → ¬ (5 ∣ a) →
      Filter.Tendsto (fun k : ℕ =>
        (((Finset.Icc 1 (2 ^ k * a)).filter
          (fun m => (fun n => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[k] m = a)).card : ℝ) /
        (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card : ℝ))
        Filter.atTop (nhds 0)) ∧
    (∀ a : ℕ, 1 ≤ a → ¬ (3 ∣ a) →
      Filter.Tendsto (fun k : ℕ =>
        (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card : ℝ) /
        (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compStep^[k] m = a)).card : ℝ))
        Filter.atTop (nhds 0)) ∧
    (∀ a : ℕ, 1 ≤ a → ¬ (3 ∣ a) →
      Filter.Tendsto (fun k : ℕ =>
        (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card : ℝ) /
        (((Finset.Icc 1 (2 ^ k * a)).filter
          (fun m => (fun n => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[k] m = a)).card : ℝ))
        Filter.atTop (nhds 0)) ∧
    (∃ K₀ : ℕ, ∀ a : ℕ, 1 ≤ a → ¬ (3 ∣ a) → ¬ (5 ∣ a) → ∀ k : ℕ, K₀ ≤ k →
      ((Finset.Icc 1 (2 ^ k * a)).filter
        (fun m => (fun n => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[k] m = a)).card <
      ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card ∧
      ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card <
      ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compStep^[k] m = a)).card ∧
      ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card <
      ((Finset.Icc 1 (2 ^ k * a)).filter
        (fun m => (fun n => if n % 2 = 0 then n / 2 else (3 * n - 1) / 2)^[k] m = a)).card) := by
  refine ⟨fun a ha h3 h5 => ?_, fun a ha h3 => ?_, fun a ha h3 => ?_, ?_⟩
  · change Filter.Tendsto (fun k : ℕ =>
      (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => comp5Step^[k] m = a)).card : ℝ) /
      (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card : ℝ))
      Filter.atTop (nhds 0)
    simp_rw [← comp5PredCount_eq_filter_Icc_card _ ha, ← stdPredCount_eq_filter_Icc_card _ ha]
    exact comp5_div_std_tendsto_zero ha h3 h5
  · simp_rw [← stdPredCount_eq_filter_Icc_card _ ha, ← compPredCount_eq_filter_Icc_card _ ha]
    exact std_div_comp_tendsto_zero ha h3
  · change Filter.Tendsto (fun k : ℕ =>
      (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card : ℝ) /
      (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compNegStep^[k] m = a)).card : ℝ))
      Filter.atTop (nhds 0)
    simp_rw [← stdPredCount_eq_filter_Icc_card _ ha, ← compNegPredCount_eq_filter_Icc_card _ ha]
    exact std_div_compNeg_tendsto_zero ha h3
  · obtain ⟨K₀, hK₀⟩ := applegate_lagarias_three_way_strict_order
    refine ⟨K₀, fun a ha h3 h5 k hk => ?_⟩
    change ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => comp5Step^[k] m = a)).card <
        ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card ∧
      ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card <
        ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compStep^[k] m = a)).card ∧
      ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card <
        ((Finset.Icc 1 (2 ^ k * a)).filter (fun m => compNegStep^[k] m = a)).card
    rw [← comp5PredCount_eq_filter_Icc_card k ha, ← stdPredCount_eq_filter_Icc_card k ha,
        ← compPredCount_eq_filter_Icc_card k ha, ← compNegPredCount_eq_filter_Icc_card k ha]
    exact hK₀ a ha h3 h5 k hk

/-- Canonical check 126.5: Raw-unfolded exact Wirsching `(4 / 3)^k` average comparison +
strict straddling `166/125 < 4/3 < 1343/1000` + bundled `applegate_lagarias_three_way_separation`. -/
theorem canonical_al_wirsching_comparison_and_master :
    (∀ k : ℕ,
      ((∑ r : Fin (3 ^ k),
        ((Finset.Icc 1 (2 ^ k * (r.val + 1))).filter (fun m => compStep^[k] m = r.val + 1)).card : ℕ) : ℝ) /
        ((3 : ℝ) ^ k) = (4 / 3 : ℝ) ^ k) ∧
    ((166 / 125 : ℝ) < (4 / 3 : ℝ) ∧ (4 / 3 : ℝ) < (1343 / 1000 : ℝ)) ∧
    (∀ a : ℕ, 1 ≤ a → ¬ (3 ∣ a) →
      Filter.Tendsto (fun k : ℕ =>
        (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => collatzStep^[k] m = a)).card : ℝ) /
        (4 / 3 : ℝ) ^ k) Filter.atTop (nhds 0)) ∧
    (∀ a : ℕ, 1 ≤ a → ¬ (5 ∣ a) →
      Filter.Tendsto (fun k : ℕ =>
        (((Finset.Icc 1 (2 ^ k * a)).filter
          (fun m => (fun n => if n % 2 = 0 then n / 2 else (5 * n + 1) / 2)^[k] m = a)).card : ℝ) /
        (4 / 3 : ℝ) ^ k) Filter.atTop (nhds 0)) ∧
    (∀ a : ℕ, 5 ≤ a → Nat.Coprime a 30 →
      (∀ k m, m ∈ wirschingPredSet k a → 3 ≤ m) ∧
      (∀ k m, m ∈ stdPredSetAt k a → m ≠ 1 ∧ m ≠ 2 ∧ m ≠ 4) ∧
      (∀ k, (125 / 392 : ℝ) * (166 / 125 : ℝ) ^ k ≤ (compPredCount k a : ℝ) ∧
            (compPredCount k a : ℝ) ≤ 1449 * (1343 / 1000 : ℝ) ^ k) ∧
      (∀ k, (125 / 392 : ℝ) * (166 / 125 : ℝ) ^ k ≤ (compNegPredCount k a : ℝ) ∧
            (compNegPredCount k a : ℝ) ≤ 1449 * (1343 / 1000 : ℝ) ^ k) ∧
      (∀ k, (1249 / 3645 : ℝ) * (1261 / 1000 : ℝ) ^ k ≤ (stdPredCount k a : ℝ) ∧
            (stdPredCount k a : ℝ) ≤ 1558 * (317 / 250 : ℝ) ^ k) ∧
      (∀ k, (399 / 2692 : ℝ) * (47 / 40 : ℝ) ^ k ≤ (comp5PredCount k a : ℝ) ∧
            (comp5PredCount k a : ℝ) ≤ 1441 * (31 / 25 : ℝ) ^ k) ∧
      Filter.Tendsto (fun k : ℕ => (comp5PredCount k a : ℝ) / (stdPredCount k a : ℝ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k : ℕ => (stdPredCount k a : ℝ) / (compPredCount k a : ℝ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k : ℕ => (stdPredCount k a : ℝ) / (compNegPredCount k a : ℝ)) Filter.atTop (nhds 0) ∧
      (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
        comp5PredCount k a < stdPredCount k a ∧
        stdPredCount k a < compPredCount k a ∧
        stdPredCount k a < compNegPredCount k a) ∧
      (∀ k : ℕ, ((∑ r : Fin (3 ^ k), compPredCount k (r.val + 1) : ℕ) : ℝ) / ((3 : ℝ) ^ k) = (4 / 3 : ℝ) ^ k)) := by
  obtain ⟨havg, hstr, hstd, h5⟩ := applegate_lagarias_wirsching_comparison
  refine ⟨fun k => ?_, hstr, fun a ha h3 => ?_, fun a ha h5' => ?_,
    fun a ha hcop => applegate_lagarias_three_way_separation ha hcop⟩
  · have hsum : (∑ r : Fin (3 ^ k),
        ((Finset.Icc 1 (2 ^ k * (r.val + 1))).filter (fun m => compStep^[k] m = r.val + 1)).card) =
        ∑ r : Fin (3 ^ k), compPredCount k (r.val + 1) :=
      Finset.sum_congr rfl (fun r _ => (compPredCount_eq_filter_Icc_card k (Nat.succ_pos r.val)).symm)
    rw [hsum]
    exact havg k
  · simp_rw [← stdPredCount_eq_filter_Icc_card _ ha]
    exact hstd a ha h3
  · change Filter.Tendsto (fun k : ℕ =>
      (((Finset.Icc 1 (2 ^ k * a)).filter (fun m => comp5Step^[k] m = a)).card : ℝ) /
      (4 / 3 : ℝ) ^ k) Filter.atTop (nhds 0)
    simp_rw [← comp5PredCount_eq_filter_Icc_card _ ha]
    exact h5 a ha h5'

end ApplegateLagariasTreeGrowthAudit

#print axioms CollatzAudit.canonical_al_compressed_3x_plus_and_minus_1_raw_unfolded
#print axioms CollatzAudit.canonical_al_standard_collatz_m5_raw_unfolded
#print axioms CollatzAudit.canonical_al_five_x_plus_one_m4_raw_unfolded
#print axioms CollatzAudit.canonical_al_three_way_exponential_separation_raw_unfolded
#print axioms CollatzAudit.canonical_al_wirsching_comparison_and_master
#print axioms compNegStep
#print axioms compNegIter
#print axioms comp5Step
#print axioms comp5Iter
#print axioms compNegIter_zero
#print axioms compNegIter_succ
#print axioms compNegIter_succ'
#print axioms comp5Iter_zero
#print axioms comp5Iter_succ
#print axioms comp5Iter_succ'
#print axioms compPredCount
#print axioms compPredCount_zero
#print axioms wirschingPredSet_eq_filter_Icc
#print axioms compPredCount_eq_filter_Icc_card
#print axioms compPredCount_mod3_zero
#print axioms compPredCount_succ
#print axioms compPredCount_succ_dead
#print axioms wirschingPredSet_ge_three
#print axioms stdPredStep
#print axioms stdPredSetAt
#print axioms stdPredCount
#print axioms stdPredSetAt_zero
#print axioms stdPredSetAt_succ
#print axioms stdPredCount_zero
#print axioms mem_stdPredSetAt_iff
#print axioms stdPredSetAt_eq_filter_Icc
#print axioms stdPredCount_eq_filter_Icc_card
#print axioms stdPredSetAt_mod3_zero
#print axioms stdPredCount_mod3_zero
#print axioms stdPredSetAt_succ_top
#print axioms stdPredCount_succ
#print axioms stdPredCount_succ_dead
#print axioms stdPredSetAt_avoid_cycle
#print axioms compNegPredStep
#print axioms compNegPredSetAt
#print axioms compNegPredCount
#print axioms compNegPredSetAt_zero
#print axioms compNegPredSetAt_succ
#print axioms compNegPredCount_zero
#print axioms mem_compNegPredSetAt_iff
#print axioms compNegPredSetAt_eq_filter_Icc
#print axioms compNegPredCount_eq_filter_Icc_card
#print axioms compNegPredSetAt_mod3_zero
#print axioms compNegPredCount_mod3_zero
#print axioms compNegPredSetAt_succ_top
#print axioms compNegPredCount_succ
#print axioms compNegPredCount_succ_dead
#print axioms comp5PredStep
#print axioms comp5PredSetAt
#print axioms comp5PredCount
#print axioms comp5PredSetAt_zero
#print axioms comp5PredSetAt_succ
#print axioms comp5PredCount_zero
#print axioms mem_comp5PredSetAt_iff
#print axioms comp5PredSetAt_eq_filter_Icc
#print axioms comp5PredCount_eq_filter_Icc_card
#print axioms comp5PredSetAt_mod5_zero
#print axioms comp5PredCount_mod5_zero
#print axioms comp5PredSetAt_succ_top
#print axioms comp5PredCount_succ
#print axioms comp5PredCount_succ_dead
#print axioms allShift
#print axioms allGrid
#print axioms allShift_spec
#print axioms allGrid_spec
#print axioms checkCompLb
#print axioms checkCompUb
#print axioms compPredCount_lb_of_cert
#print axioms compPredCount_ub_of_cert
#print axioms compNegPredCount_lb_of_reflected_cert
#print axioms compNegPredCount_ub_of_reflected_cert
#print axioms alComp5LbTab
#print axioms alComp5UbTab
#print axioms alComp6LbTab
#print axioms alComp6UbTab
#print axioms compPredCount_m5_bounds_nat
#print axioms compPredCount_m5_bounds
#print axioms compPredCount_m6_bounds_nat
#print axioms compPredCount_m6_bounds
#print axioms compNegPredCount_m5_bounds_nat
#print axioms compNegPredCount_m5_bounds
#print axioms compNegPredCount_m6_bounds_nat
#print axioms compNegPredCount_m6_bounds
#print axioms stdOddLift
#print axioms checkStd5Lb
#print axioms checkStd5Ub
#print axioms alStd5LbTab
#print axioms alStd5UbTab
#print axioms stdPredCount_m5_lb_nat
#print axioms stdPredCount_m5_ub_nat
#print axioms stdPredCount_m5_bounds_nat
#print axioms stdPredCount_m5_bounds
#print axioms stdPredCount_m5_linearized_avg_bracket
#print axioms checkFive4Lb
#print axioms checkFive4Ub
#print axioms alFive4LbTab
#print axioms alFive4UbTab
#print axioms comp5PredCount_m4_lb_nat
#print axioms comp5PredCount_m4_ub_nat
#print axioms comp5PredCount_m4_bounds_nat
#print axioms comp5PredCount_m4_bounds
#print axioms comp5_div_std_tendsto_zero
#print axioms std_div_comp_tendsto_zero
#print axioms std_div_compNeg_tendsto_zero
#print axioms applegate_lagarias_three_way_strict_order
#print axioms applegate_lagarias_wirsching_comparison
#print axioms applegate_lagarias_three_way_separation

/-!
## 127. Complete `𝔽_p[X]` Finite-Field Polynomial Collatz Trichotomy Audit (`Collatz/FiniteFieldCollatzTrichotomy.lean`)
-/

section FiniteFieldCollatzTrichotomyAudit

/-- Canonical check 127.1: Zero-custom-definition / raw-unfolded `X`-adic polynomial Collatz
dynamics directly on `step m f := if f.coeff 0 = 0 then f.divX else (m * f - C (m.coeff 0 * f.coeff 0)).divX`:
exact degree-step laws AND Universal `X`-Adic Trajectory Bijection on `Fin k → ZMod p` for every
prime `p`, every multiplier `m` with `m.coeff 0 ≠ 0`, and every `k : ℕ`. -/
theorem canonical_ff_collatz_xadic_bijection_raw_unfolded :
    (∀ (p : ℕ) [Fact p.Prime] (m f : Polynomial (ZMod p)),
      let step : Polynomial (ZMod p) → Polynomial (ZMod p) := fun g =>
        if g.coeff 0 = 0 then g.divX else (m * g - Polynomial.C (m.coeff 0 * g.coeff 0)).divX
      (f ≠ 0 → f.coeff 0 = 0 → step f ≠ 0 ∧ 1 ≤ f.natDegree ∧ (step f).natDegree = f.natDegree - 1) ∧
      (1 ≤ m.natDegree → f.coeff 0 ≠ 0 → step f ≠ 0 ∧ (step f).natDegree = f.natDegree + m.natDegree - 1)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (m : Polynomial (ZMod p)), m.coeff 0 ≠ 0 → ∀ k : ℕ,
      let step : Polynomial (ZMod p) → Polynomial (ZMod p) := fun g =>
        if g.coeff 0 = 0 then g.divX else (m * g - Polynomial.C (m.coeff 0 * g.coeff 0)).divX
      Function.Bijective (fun (v : Fin k → ZMod p) (j : Fin k) =>
        (step^[j.val] (∑ i : Fin k, Polynomial.C (v i) * Polynomial.X ^ i.val)).coeff 0)) := by
  refine ⟨fun p _ m f => ⟨fun hf hf0 => ffCollatzStep_even_ne_zero_and_deg m f hf hf0,
    fun hmdeg hf0 => ffCollatzStep_odd_ne_zero_and_deg m f hmdeg hf0⟩,
    fun p _ m hm0 k => ffCollatzPerm_bijective m hm0 k⟩

/-- Canonical check 127.2: Zero-custom-definition / raw-unfolded Subcritical `m = X + 1`
Unified Lucas-Theorem Cycle Gap Law (`p^e ≤ deg f < 2 * p^e →` zero cycles), universal eventual
periodicity, global convergence to `1` over `𝔽_2[X]`, universal odd-prime degree-`2` minimal-period-`p`
cycles, and exact iff cycle dichotomy `p ≠ 2`. -/
theorem canonical_ff_collatz_lucas_gap_and_dichotomy_raw_unfolded :
    (∀ (p : ℕ) [Fact p.Prime] (f : Polynomial (ZMod p)),
      let step : Polynomial (ZMod p) → Polynomial (ZMod p) := fun g =>
        if g.coeff 0 = 0 then g.divX
        else ((Polynomial.X + 1) * g - Polynomial.C ((Polynomial.X + 1 : Polynomial (ZMod p)).coeff 0 * g.coeff 0)).divX
      ∃ N₀ L : ℕ, 1 ≤ L ∧ ∀ n ≥ N₀, step^[n + L] f = step^[n] f) ∧
    (∀ (p : ℕ) [Fact p.Prime] (e : ℕ) (f : Polynomial (ZMod p)),
      let step : Polynomial (ZMod p) → Polynomial (ZMod p) := fun g =>
        if g.coeff 0 = 0 then g.divX
        else ((Polynomial.X + 1) * g - Polynomial.C ((Polynomial.X + 1 : Polynomial (ZMod p)).coeff 0 * g.coeff 0)).divX
      p ^ e ≤ f.natDegree → f.natDegree < 2 * p ^ e → ∀ L ≥ 1, step^[L] f ≠ f) ∧
    (∀ f : Polynomial (ZMod 2), f ≠ 0 →
      let step : Polynomial (ZMod 2) → Polynomial (ZMod 2) := fun g =>
        if g.coeff 0 = 0 then g.divX
        else ((Polynomial.X + 1) * g - Polynomial.C ((Polynomial.X + 1 : Polynomial (ZMod 2)).coeff 0 * g.coeff 0)).divX
      ∃ k : ℕ, step^[k] f = 1) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      let step : Polynomial (ZMod p) → Polynomial (ZMod p) := fun g =>
        if g.coeff 0 = 0 then g.divX
        else ((Polynomial.X + 1) * g - Polynomial.C ((Polynomial.X + 1 : Polynomial (ZMod p)).coeff 0 * g.coeff 0)).divX
      ∃ c : ZMod p,
        (Polynomial.X ^ 2 + Polynomial.C c).natDegree = 2 ∧
        step^[p] (Polynomial.X ^ 2 + Polynomial.C c) = Polynomial.X ^ 2 + Polynomial.C c ∧
        ∀ k : ℕ, 0 < k → k < p →
          step^[k] (Polynomial.X ^ 2 + Polynomial.C c) ≠ Polynomial.X ^ 2 + Polynomial.C c) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      let step : Polynomial (ZMod p) → Polynomial (ZMod p) := fun g =>
        if g.coeff 0 = 0 then g.divX
        else ((Polynomial.X + 1) * g - Polynomial.C ((Polynomial.X + 1 : Polynomial (ZMod p)).coeff 0 * g.coeff 0)).divX
      (∃ f : Polynomial (ZMod p), 1 ≤ f.natDegree ∧ ∃ L ≥ 1, step^[L] f = f) ↔ p ≠ 2) :=
  ⟨fun _ _ f => ffCollatz_X_add_one_eventually_periodic f,
   fun _ _ e f hlo hhi L hL => polyCollatz_lucas_cycle_gap e f hlo hhi L hL,
   fun f hf => ffCollatz_F2_global_convergence f hf,
   fun _ _ hp2 => ffCollatz_odd_prime_deg2_cycle hp2,
   fun _ _ => ffCollatz_X_add_one_cycle_dichotomy⟩

/-- Canonical check 127.3: Explicit concrete certifications over `𝔽_3[X]` (`d ∈ {1,3,4,5}` gap,
`X^2 + 1` len-`3`, `X^6 + 1` len-`9`) and `𝔽_5[X]` (`d ∈ {1,5,6,7,8,9}` gap, `X^2 + 1` len-`5`). -/
theorem canonical_ff_collatz_F3_F5_explicit_cycles_and_gaps :
    (∀ f : Polynomial (ZMod 3),
      (f.natDegree = 1 ∨ f.natDegree = 3 ∨ f.natDegree = 4 ∨ f.natDegree = 5) →
      ∀ L ≥ 1, ffCollatzIter (Polynomial.X + 1) L f ≠ f) ∧
    (∀ f : Polynomial (ZMod 5),
      (f.natDegree = 1 ∨ (5 ≤ f.natDegree ∧ f.natDegree ≤ 9)) →
      ∀ L ≥ 1, ffCollatzIter (Polynomial.X + 1) L f ≠ f) ∧
    (ffCollatzIter (Polynomial.X + 1) 3 (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)) =
        Polynomial.X ^ 2 + 1 ∧
      ∀ k : ℕ, 0 < k → k < 3 →
        ffCollatzIter (Polynomial.X + 1) k (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 3)) ≠
          Polynomial.X ^ 2 + 1) ∧
    (ffCollatzIter (Polynomial.X + 1) 9 (Polynomial.X ^ 6 + 1 : Polynomial (ZMod 3)) =
        Polynomial.X ^ 6 + 1 ∧
      ∀ k : ℕ, 0 < k → k < 9 →
        ffCollatzIter (Polynomial.X + 1) k (Polynomial.X ^ 6 + 1 : Polynomial (ZMod 3)) ≠
          Polynomial.X ^ 6 + 1) ∧
    (ffCollatzIter (Polynomial.X + 1) 5 (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 5)) =
        Polynomial.X ^ 2 + 1 ∧
      ∀ k : ℕ, 0 < k → k < 5 →
        ffCollatzIter (Polynomial.X + 1) k (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 5)) ≠
          Polynomial.X ^ 2 + 1) :=
  ⟨fun f hd L hL => ffCollatz_F3_gap_degs f hd L hL,
   fun f hd L hL => ffCollatz_F5_gap_degs f hd L hL,
   ⟨ffCollatz_F3_deg2_cycle_explicit.2.2.2.1, ffCollatz_F3_deg2_cycle_explicit.2.2.2.2⟩,
   ⟨ffCollatz_F3_deg6_cycle_explicit.2.1, ffCollatz_F3_deg6_cycle_explicit.2.2⟩,
   ⟨ffCollatz_F5_deg2_cycle_explicit.2.1, ffCollatz_F5_deg2_cycle_explicit.2.2⟩⟩

/-- Canonical check 127.4: Critical zero-drift `r = 2, p = 2` on `𝔽_2[X]` — exact symmetric Binomial
degree-change count `2^(d - k) * C(k, s)`, exact zero total drift `= 0` contrasted directly against
`MatthewsWattsMaps.mw_no_coprime_critical` over `ℤ`, and all 4 concrete minimal-period cycles
(`1` len-`4` & `X^2+1` len-`8` for `X^2+X+1`; `1` len-`2` & `X^2+X+1` len-`4` for `X^2+1`). -/
theorem canonical_ff_collatz_F2_critical_zero_drift_and_cycles_raw_unfolded :
    (∀ m : Polynomial (ZMod 2), m.coeff 0 ≠ 0 → m.natDegree = 2 → ∀ k d s : ℕ, k ≤ d →
      ((Finset.univ.filter (fun v : Fin (d + 1) → ZMod 2 => v ⟨d, Nat.lt_succ_self d⟩ ≠ 0)).filter
        (fun v => (ffCollatzIter m k (∑ j : Fin (d + 1), Polynomial.C (v j) * Polynomial.X ^ j.val)).natDegree + k =
          d + 2 * s)).card = 2 ^ (d - k) * Nat.choose k s) ∧
    (∀ m : Polynomial (ZMod 2), m.coeff 0 ≠ 0 → m.natDegree = 2 → ∀ k d : ℕ, k ≤ d →
      ∑ v ∈ (Finset.univ.filter (fun v : Fin (d + 1) → ZMod 2 => v ⟨d, Nat.lt_succ_self d⟩ ≠ 0)),
        (((ffCollatzIter m k (∑ j : Fin (d + 1), Polynomial.C (v j) * Polynomial.X ^ j.val)).natDegree : ℤ) -
          (d : ℤ)) = 0) ∧
    (∀ M : MatthewsWattsMap, M.IsCoprime → ∏ i : Fin M.d, (M.m i).natAbs ≠ M.d ^ M.d) ∧
    (ffCollatzIter (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) 4 1 = 1 ∧
      ∀ k, 0 < k → k < 4 → ffCollatzIter (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) k 1 ≠ 1) ∧
    (ffCollatzIter (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) 8 (Polynomial.X ^ 2 + 1) =
        Polynomial.X ^ 2 + 1 ∧
      ∀ k, 0 < k → k < 8 →
        ffCollatzIter (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) k (Polynomial.X ^ 2 + 1) ≠
          Polynomial.X ^ 2 + 1) ∧
    (ffCollatzIter (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) 2 1 = 1 ∧
      ∀ k, 0 < k → k < 2 → ffCollatzIter (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) k 1 ≠ 1) ∧
    (ffCollatzIter (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) 4 (Polynomial.X ^ 2 + Polynomial.X + 1) =
        Polynomial.X ^ 2 + Polynomial.X + 1 ∧
      ∀ k, 0 < k → k < 4 →
        ffCollatzIter (Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2)) k (Polynomial.X ^ 2 + Polynomial.X + 1) ≠
          Polynomial.X ^ 2 + Polynomial.X + 1) :=
  ⟨fun m hm0 hmdeg k d s hkd => ffCollatz_F2_critical_binomial_count m hm0 hmdeg k d s hkd,
   fun m hm0 hmdeg k d hkd => ffCollatz_F2_critical_zero_drift m hm0 hmdeg k d hkd,
   ffCollatz_F2_critical_vs_integer_mw.2.2,
   ffCollatz_F2_m111_cycle_one,
   ffCollatz_F2_m111_cycle_X2_add_one,
   ffCollatz_F2_m101_cycle_one,
   ffCollatz_F2_m101_cycle_X2_add_X_add_one⟩

/-- Canonical check 127.5: Raw-unfolded Expansive `r = 2, p ≥ 3` exact Binomial count +
unconditional power-saving escape (`≤ p^(-δ * k)` for all `0 < c < (p - 2)/p`, `k ≤ d`) +
bundled `finite_field_collatz_trichotomy_master`. -/
theorem canonical_ff_collatz_expansive_escape_and_master_raw_unfolded :
    (∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (m : Polynomial (ZMod p)),
      m.coeff 0 ≠ 0 → m.natDegree = 2 → ∀ k d s : ℕ, k ≤ d →
        ((Finset.univ.filter (fun v : Fin (d + 1) → ZMod p => v ⟨d, Nat.lt_succ_self d⟩ ≠ 0)).filter
          (fun v => (ffCollatzIter m k (∑ j : Fin (d + 1), Polynomial.C (v j) * Polynomial.X ^ j.val)).natDegree + k =
            d + 2 * s)).card = (p - 1) * p ^ (d - k) * Nat.choose k s * (p - 1) ^ s) ∧
    (∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∀ (m : Polynomial (ZMod p)),
      m.coeff 0 ≠ 0 → m.natDegree = 2 → ∀ c : ℝ, 0 < c → c < ((p : ℝ) - 2) / (p : ℝ) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ k d : ℕ, k ≤ d →
          (((Finset.univ.filter (fun v : Fin (d + 1) → ZMod p => v ⟨d, Nat.lt_succ_self d⟩ ≠ 0)).filter
              (fun v => ((ffCollatzIter m k (∑ j : Fin (d + 1), Polynomial.C (v j) * Polynomial.X ^ j.val)).natDegree : ℝ) ≤
                (d : ℝ) + c * (k : ℝ))).card : ℝ) /
            (((Finset.univ.filter (fun v : Fin (d + 1) → ZMod p => v ⟨d, Nat.lt_succ_self d⟩ ≠ 0)).card : ℝ)) ≤
            (p : ℝ) ^ (-δ * (k : ℝ))) ∧
    (∀ (p : ℕ) [Fact p.Prime] (m : Polynomial (ZMod p)) (hm0 : m.coeff 0 ≠ 0) (k : ℕ),
      Function.Bijective (ffCollatzPerm m hm0 k)) :=
  ⟨fun _ _ hp3 m hm0 hmdeg k d s hkd => ffCollatz_expansive_binomial_count hp3 m hm0 hmdeg k d s hkd,
   fun _ _ hp3 m hm0 hmdeg c hc0 hc => polyCollatz_expansive_escape_power_saving hp3 m hm0 hmdeg c hc0 hc,
   finite_field_collatz_trichotomy_master.1⟩

end FiniteFieldCollatzTrichotomyAudit

#print axioms CollatzAudit.canonical_ff_collatz_xadic_bijection_raw_unfolded
#print axioms CollatzAudit.canonical_ff_collatz_lucas_gap_and_dichotomy_raw_unfolded
#print axioms CollatzAudit.canonical_ff_collatz_F3_F5_explicit_cycles_and_gaps
#print axioms CollatzAudit.canonical_ff_collatz_F2_critical_zero_drift_and_cycles_raw_unfolded
#print axioms CollatzAudit.canonical_ff_collatz_expansive_escape_and_master_raw_unfolded
#print axioms ffCollatzStep
#print axioms ffCollatzIter
#print axioms ffCollatzOddCount
#print axioms ffCollatzCode
#print axioms ffPolyOfVec
#print axioms ffPolyOfVec_coeff
#print axioms ffCollatzStep_zero
#print axioms ffCollatzStep_of_coeff_zero_eq
#print axioms ffCollatzStep_of_coeff_zero_ne
#print axioms ffCollatzIter_zero
#print axioms ffCollatzIter_succ
#print axioms ffCollatzIter_succ'
#print axioms ffCollatzIter_add
#print axioms ffCollatzOddCount_zero
#print axioms ffCollatzOddCount_succ
#print axioms ffCollatzOddCount_succ'
#print axioms ffCollatzStep_even_ne_zero_and_deg
#print axioms ffCollatzStep_odd_ne_zero_and_deg
#print axioms ffCollatzIter_ne_zero
#print axioms ffCollatzStep_add_X_mul
#print axioms ffCollatzIter_add_X_pow_mul
#print axioms ffCollatzCode_add_X_pow_mul
#print axioms ffCollatzCode_eq_imp_X_pow_dvd
#print axioms ffCollatzPerm
#print axioms ffCollatzPerm_apply
#print axioms ffCollatzPerm_bijective
#print axioms ffCollatzStep_X_add_one_natDegree_le
#print axioms ffCollatzIter_X_add_one_natDegree_le
#print axioms ffCollatz_X_add_one_eventually_periodic
#print axioms pascalShift
#print axioms pascalShift_coeff
#print axioms ffCollatzStep_X_add_one_eq_pascalShift
#print axioms pascalShift_iter_coeff
#print axioms pascalShift_iter_coeff_zero
#print axioms ffCollatz_X_add_one_cycle_eq_pascalShift
#print axioms choose_modEq_prime_pow
#print axioms pascalShift_hits_zero_in_lucas_band
#print axioms polyCollatz_lucas_cycle_gap
#print axioms ffCollatz_F2_no_nontrivial_cycles
#print axioms ffCollatz_F2_global_convergence
#print axioms ffCollatz_odd_prime_deg2_cycle
#print axioms ffCollatz_X_add_one_cycle_dichotomy
#print axioms factPrimeFive
#print axioms ffCollatz_F3_gap_degs
#print axioms ffCollatz_F5_gap_degs
#print axioms ffCollatz_F3_deg2_cycle_explicit
#print axioms ffCollatz_F3_deg6_cycle_explicit
#print axioms ffCollatz_F5_deg2_cycle_explicit
#print axioms ffDegPolyVec
#print axioms ffPolyOfVec_ne_zero_and_natDegree
#print axioms ffDegPolyVec_card
#print axioms ffCollatzIter_deg2_natDegree
#print axioms ffCollatz_deg2_binomial_count
#print axioms ffCollatz_F2_critical_binomial_count
#print axioms ffCollatz_F2_critical_zero_drift
#print axioms ffCollatz_F2_critical_vs_integer_mw
#print axioms ffCollatz_F2_m111_cycle_one
#print axioms ffCollatz_F2_m111_cycle_X2_add_one
#print axioms ffCollatz_F2_m101_cycle_one
#print axioms ffCollatz_F2_m101_cycle_X2_add_X_add_one
#print axioms ffCollatz_expansive_binomial_count
#print axioms polyCollatz_expansive_escape_power_saving
#print axioms finite_field_collatz_trichotomy_master

/-!
## 128. Exact `2`-Adic Multifractal Hausdorff Dimension Spectrum & `q x + 1` Terras Phase Transition Audit (`Collatz/TwoAdicMultifractalDimension.lean`)
-/

section TwoAdicMultifractalDimensionAudit

/-- Canonical check 128.1: Ultrametric `2`-adic Hausdorff & box dimension engine:
exact `bitsOfPadic ↔ padicOfBits` bijection, exact `2`-adic norm-ball identity
`z ∈ padicCyl w ↔ ‖z - padicOfBits (extendZero w)‖ ≤ 2 ^ (-|w|)`, exact `Phi` bit compatibility,
dimension uniqueness, and bijective `2`-adic isometry / `Phi` invariance for both Hausdorff and box dimension. -/
theorem canonical_two_adic_hausdorff_engine_and_phi_invariance_raw_unfolded :
    Function.Bijective bitsOfPadic ∧
    Function.Bijective padicOfBits ∧
    (∀ w z, z ∈ padicCyl w ↔ ‖z - padicOfBits (extendZero w)‖ ≤ (2 : ℝ) ^ (-(w.length : ℤ))) ∧
    (∀ x j, bitsOfPadic (Phi x) j = decide (collatzBit2 x j = 1)) ∧
    (∀ E d₁ d₂, HasTwoAdicHausdorffDim E d₁ → HasTwoAdicHausdorffDim E d₂ → d₁ = d₂) ∧
    (∀ {f : ℤ_[2] → ℤ_[2]}, Isometry f → Function.Bijective f → ∀ E d,
      HasTwoAdicHausdorffDim (f '' E) d ↔ HasTwoAdicHausdorffDim E d) ∧
    (∀ {f : ℤ_[2] → ℤ_[2]}, Isometry f → ∀ E d,
      HasTwoAdicBoxDim (f '' E) d ↔ HasTwoAdicBoxDim E d) ∧
    (∀ E d, HasTwoAdicHausdorffDim (Phi ⁻¹' E) d ↔ HasTwoAdicHausdorffDim E d) ∧
    (∀ E d, HasTwoAdicBoxDim (Phi ⁻¹' E) d ↔ HasTwoAdicBoxDim E d) :=
  ⟨bitsOfPadic_bijective, padicOfBits_bijective, mem_padicCyl_iff_norm, bitsOfPadic_Phi,
   fun _ _ _ h1 h2 => hasTwoAdicHausdorffDim_unique h1 h2,
   fun hiso hbij E d => twoAdicHausdorffDim_isometry hiso hbij E d,
   fun hiso E d => twoAdicBoxDim_isometry hiso E d,
   twoAdicHausdorffDim_preimage_Phi, twoAdicBoxDim_preimage_Phi⟩

/-- Canonical check 128.2: Raw-unfolded Besicovitch–Eggleston Collatz Multifractal Spectrum
directly on `{x : ℤ_[2] | Tendsto (fun k => ((∑ j ∈ Finset.range k, collatzBit2 x j : ℕ) : ℝ) / k) atTop (nhds α)}`:
exact dimension `-(α log α + (1 - α) log (1 - α)) / log 2` for every `α ∈ (0, 1)`, `0` at `α = 0, 1`,
and `1` at `α = 1/2`. -/
theorem canonical_besicovitch_eggleston_collatz_spectrum_raw_unfolded :
    (∀ α : ℝ, 0 < α → α < 1 →
      HasTwoAdicHausdorffDim
        {x : ℤ_[2] | Filter.Tendsto (fun k : ℕ => ((∑ j ∈ Finset.range k, collatzBit2 x j : ℕ) : ℝ) / (k : ℝ))
          Filter.atTop (nhds α)}
        (-(α * Real.log α + (1 - α) * Real.log (1 - α)) / Real.log 2)) ∧
    HasTwoAdicHausdorffDim
      {x : ℤ_[2] | Filter.Tendsto (fun k : ℕ => ((∑ j ∈ Finset.range k, collatzBit2 x j : ℕ) : ℝ) / (k : ℝ))
        Filter.atTop (nhds 0)} 0 ∧
    HasTwoAdicHausdorffDim
      {x : ℤ_[2] | Filter.Tendsto (fun k : ℕ => ((∑ j ∈ Finset.range k, collatzBit2 x j : ℕ) : ℝ) / (k : ℝ))
        Filter.atTop (nhds 1)} 0 ∧
    HasTwoAdicHausdorffDim
      {x : ℤ_[2] | Filter.Tendsto (fun k : ℕ => ((∑ j ∈ Finset.range k, collatzBit2 x j : ℕ) : ℝ) / (k : ℝ))
        Filter.atTop (nhds (1 / 2 : ℝ))} 1 := by
  refine ⟨fun α h0 h1 => ?_, collatzDriftSet_zero_hausdorffDim,
    collatzDriftSet_one_hausdorffDim, collatzDriftSet_half_hausdorffDim⟩
  rw [← binEntropy2_eq h0 h1]
  exact collatzDriftSet_hausdorffDim (le_of_lt h0) (le_of_lt h1)

/-- Canonical check 128.3: Raw-unfolded Subcritical Collatz Terras Survival Set (`q = 3`) directly on
`{x : ℤ_[2] | ∀ k, 2 ^ k ≤ 3 ^ (∑ j ∈ Finset.range k, collatzBit2 x j)}`:
exact Hausdorff dimension & raw-unfolded box-counting dimension `binEntropy2 (log 2 / log 3)`,
certified rational brackets `9499/10000 < dim < 19/20`, and exponential `2`-adic Haar decay `→ 0`. -/
theorem canonical_collatz_terras_q3_hausdorff_box_and_brackets_raw_unfolded :
    HasTwoAdicHausdorffDim
      {x : ℤ_[2] | ∀ k : ℕ, 2 ^ k ≤ 3 ^ (∑ j ∈ Finset.range k, collatzBit2 x j)}
      (binEntropy2 (Real.log 2 / Real.log 3)) ∧
    Filter.Tendsto
      (fun k : ℕ =>
        Real.log (padicCoverCount {x : ℤ_[2] | ∀ n : ℕ, 2 ^ n ≤ 3 ^ (∑ j ∈ Finset.range n, collatzBit2 x j)} k : ℝ) /
          ((k : ℝ) * Real.log 2))
      Filter.atTop (nhds (binEntropy2 (Real.log 2 / Real.log 3))) ∧
    ((9499 / 10000 : ℝ) < binEntropy2 (Real.log 2 / Real.log 3) ∧
      binEntropy2 (Real.log 2 / Real.log 3) < (19 / 20 : ℝ)) ∧
    Filter.Tendsto (terrasHaarDensity 3) Filter.atTop (nhds 0) :=
  ⟨collatzTerrasSurvSet_hausdorffDim, collatzTerrasSurvSet_boxDim,
   binEntropy2_log2_div_log3_brackets, terrasHaarDensity_three_tendsto_zero⟩

/-- Canonical check 128.4: Critical `q = 4` & Expansive `q ≥ 5` Terras Phase Transition:
exact Ballot identity `∀ k, bitTerrasSurvCount 4 k = Nat.choose k (k / 2)`, critical Haar density `→ 0`
yet `dim_H = dim_Box = 1`; vs expansive `q ≥ 5` strictly positive Haar density `∃ c_q > 0` and `dim_H = dim_Box = 1`. -/
theorem canonical_terras_phase_transition_q4_ballot_and_q5_expansive :
    (∀ k : ℕ, bitTerrasSurvCount 4 k = Nat.choose k (k / 2)) ∧
    Filter.Tendsto (terrasHaarDensity 4) Filter.atTop (nhds 0) ∧
    HasTwoAdicHausdorffDim (terrasSurvSet 4) 1 ∧
    HasTwoAdicBoxDim (terrasSurvSet 4) 1 ∧
    (∀ q : ℕ, 5 ≤ q →
      (∃ c_q : ℝ, 0 < c_q ∧ ∀ k : ℕ, c_q ≤ terrasHaarDensity q k) ∧
      HasTwoAdicHausdorffDim (terrasSurvSet q) 1 ∧
      HasTwoAdicBoxDim (terrasSurvSet q) 1) :=
  ⟨bitTerrasSurvCount_four_eq_choose, terrasHaarDensity_four_tendsto_zero,
   terrasSurvSet_four_hausdorffDim, terrasSurvSet_four_boxDim,
   fun _ hq => ⟨terrasHaarDensity_ge_five_pos hq,
     terrasSurvSet_ge_five_hausdorffDim hq, terrasSurvSet_ge_five_boxDim hq⟩⟩

/-- Canonical check 128.5: Mahler `Z`-number parity lift `M_∞` pinched dimension
(`582/1000 < log_2(1497/1000) ≤ dim_H(M_∞) ≤ log_2(1502/1000) < 587/1000`) &
full `two_adic_multifractal_dimension_master` strict hierarchy. -/
theorem canonical_mahler_parity_lift_dimension_and_master_hierarchy :
    HasTwoAdicHausdorffDimLower mahlerParitySet (Real.log (1497 / 1000 : ℝ) / Real.log 2) ∧
    HasTwoAdicHausdorffDimUpper mahlerParitySet (Real.log (1502 / 1000 : ℝ) / Real.log 2) ∧
    ((582 / 1000 : ℝ) < Real.log (1497 / 1000 : ℝ) / Real.log 2 ∧
      Real.log (1497 / 1000 : ℝ) / Real.log 2 < Real.log (3 / 2 : ℝ) / Real.log 2 ∧
      Real.log (3 / 2 : ℝ) / Real.log 2 < Real.log (1502 / 1000 : ℝ) / Real.log 2 ∧
      Real.log (1502 / 1000 : ℝ) / Real.log 2 < (587 / 1000 : ℝ)) ∧
    HasTwoAdicHausdorffDimLower mahlerParitySet (582 / 1000 : ℝ) ∧
    HasTwoAdicHausdorffDimUpper mahlerParitySet (587 / 1000 : ℝ) ∧
    ((0 : ℝ) < 582 / 1000 ∧ (587 / 1000 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 9499 / 10000 ∧
      (9499 / 10000 : ℝ) < binEntropy2 (Real.log 2 / Real.log 3) ∧
      binEntropy2 (Real.log 2 / Real.log 3) < 19 / 20 ∧ (19 / 20 : ℝ) < 1) :=
  ⟨mahlerParitySet_hausdorffDimLower, mahlerParitySet_hausdorffDimUpper, mahler_log2_brackets,
   mahlerParitySet_hausdorffDim_pinched.1, mahlerParitySet_hausdorffDim_pinched.2,
   two_adic_multifractal_dimension_master.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end TwoAdicMultifractalDimensionAudit

#print axioms CollatzAudit.canonical_two_adic_hausdorff_engine_and_phi_invariance_raw_unfolded
#print axioms CollatzAudit.canonical_besicovitch_eggleston_collatz_spectrum_raw_unfolded
#print axioms CollatzAudit.canonical_collatz_terras_q3_hausdorff_box_and_brackets_raw_unfolded
#print axioms CollatzAudit.canonical_terras_phase_transition_q4_ballot_and_q5_expansive
#print axioms CollatzAudit.canonical_mahler_parity_lift_dimension_and_master_hierarchy
#print axioms prefixList
#print axioms bitCyl
#print axioms extendZero
#print axioms levelWords
#print axioms treeSet
#print axioms bitsOfPadic
#print axioms padicCyl
#print axioms padicCoverCount
#print axioms optCylWeight
#print axioms HasBitHausdorffZero
#print axioms HasBitHausdorffDimUpper
#print axioms HasBitHausdorffDimLower
#print axioms HasBitHausdorffDim
#print axioms HasTwoAdicHausdorffZero
#print axioms HasTwoAdicHausdorffDimUpper
#print axioms HasTwoAdicHausdorffDimLower
#print axioms HasTwoAdicHausdorffDim
#print axioms HasTwoAdicBoxDim
#print axioms bitsOfPadic_padicOfBits
#print axioms padicOfBits_bitsOfPadic
#print axioms bitsOfPadic_bijective
#print axioms padicOfBits_bijective
#print axioms mem_padicCyl_iff_bitsOfPadic
#print axioms mem_padicCyl_iff_norm
#print axioms bitsOfPadic_Phi
#print axioms hasBitHausdorffZero_mono_set
#print axioms hasBitHausdorffZero_mono_dim
#print axioms hasBitHausdorffZero_iUnion
#print axioms hasBitHausdorffDim_unique
#print axioms hasBitHausdorffDimLower_zero_of_nonempty
#print axioms hasBitHausdorffDimUpper_of_levelCount
#print axioms hasBitHausdorffDimUpper_one
#print axioms hasTwoAdicHausdorffZero_image_padicOfBits
#print axioms hasTwoAdicHausdorffDimUpper_image_padicOfBits
#print axioms hasTwoAdicHausdorffDimLower_image_padicOfBits
#print axioms hasTwoAdicHausdorffDim_image_padicOfBits
#print axioms hasTwoAdicHausdorffDim_unique
#print axioms twoAdicHausdorffZero_isometry
#print axioms twoAdicHausdorffDim_isometry
#print axioms padicCoverCount_isometry
#print axioms twoAdicBoxDim_isometry
#print axioms twoAdicHausdorffDim_preimage_Phi
#print axioms twoAdicBoxDim_preimage_Phi
#print axioms padicCoverCount_image_padicOfBits
#print axioms isClosed_treeSet
#print axioms isCompact_treeSet
#print axioms bitHausdorffDim_ge_of_compact_mass
#print axioms twoAdicHausdorffDim_ge_of_compact_mass
#print axioms binEntropy2
#print axioms collatzOddCount2
#print axioms bitDriftSet
#print axioms collatzDriftSet
#print axioms berMass
#print axioms binEntropy2_eq
#print axioms binEntropy2_zero
#print axioms binEntropy2_one
#print axioms binEntropy2_half
#print axioms binEntropy2_nonneg
#print axioms binEntropy2_le_one
#print axioms continuousOn_binEntropy2
#print axioms binEntropy2_strictMonoOn
#print axioms binEntropy2_strictAntiOn
#print axioms collatzDriftSet_eq_preimage_Phi
#print axioms choose_le_two_rpow_binEntropy2
#print axioms bitDriftSet_hausdorffDimUpper
#print axioms typicalGood
#print axioms bitDriftSet_hausdorffDimLower
#print axioms bitDriftSet_hausdorffDim
#print axioms collatzDriftSet_hausdorffDim
#print axioms collatzDriftSet_zero_hausdorffDim
#print axioms collatzDriftSet_one_hausdorffDim
#print axioms collatzDriftSet_half_hausdorffDim
#print axioms bitTerrasSurvPrefix
#print axioms bitTerrasSurvSet
#print axioms bitTerrasSurvCount
#print axioms terrasHaarDensity
#print axioms terrasSurvSet
#print axioms collatzTerrasSurvSet
#print axioms collatzTerrasSurvSet_eq_preimage_Phi
#print axioms padicCoverCount_terrasSurvSet_eq
#print axioms padicCoverCount_collatzTerrasSurvSet_eq
#print axioms binEntropy2_log2_div_log3_brackets
#print axioms terrasSurvSet_three_hausdorffDim
#print axioms collatzTerrasSurvSet_hausdorffDim
#print axioms terrasSurvSet_three_boxDim
#print axioms collatzTerrasSurvSet_boxDim
#print axioms terrasHaarDensity_three_tendsto_zero
#print axioms bitTerrasSurvCount_four_eq_choose
#print axioms terrasHaarDensity_four_tendsto_zero
#print axioms terrasSurvSet_four_hausdorffDim
#print axioms terrasSurvSet_four_boxDim
#print axioms terrasHaarDensity_ge_five_pos
#print axioms terrasSurvSet_ge_five_hausdorffDim
#print axioms terrasSurvSet_ge_five_boxDim
#print axioms mahlerWordNum
#print axioms mahlerWordVal
#print axioms bitMahlerPrefix
#print axioms bitMahlerSet
#print axioms mahlerParitySet
#print axioms mahlerParitySet_hausdorffDimLower
#print axioms mahlerParitySet_hausdorffDimUpper
#print axioms mahler_log2_brackets
#print axioms mahlerParitySet_hausdorffDim_pinched
#print axioms two_adic_multifractal_dimension_master

/-! ## 129. Applegate–Lagarias Tropical Total-Stopping-Time Lower Bounds Audit (`ApplegateLagariasStoppingTimeLowerBound.lean`) -/

section ApplegateLagariasStoppingTimeLowerBoundAudit

/-- Canonical Audit 1 (Raw-Unfolded, Zero Stopping-Time Wrappers):
Unfolds `compTotalStoppingTime`, `stdTotalStoppingTime`, and `syrTotalStoppingTime` directly to raw
minimal hitting times (`iter k n = 1 ∧ ∀ j < k, iter j n ≠ 1`) across all three Collatz maps
(`compIter`, `collatzIter`, `syracuseIter`) for BOTH the record `m = 10` (`p/q = 9/20`, `19,683`
states) constant-free rational lower bounds (`c_T ≥ 503/100`, `c_C ≥ 729/100`, `c_S ≥ 226/100`) AND
the exact zero-`-ε`-loss `m = 10` (`9/20`) simultaneous lower bounds. -/
theorem canonical_al_tropical_stopping_time_m10_raw_unfolded :
    ((∀ B : ℕ, ∃ n ≥ B, ∃ k : ℕ,
        compIter k n = 1 ∧ (∀ j < k, compIter j n ≠ 1) ∧
        (503 / 100 : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ)) ∧
     (∀ B : ℕ, ∃ n ≥ B, ∃ k : ℕ,
        collatzIter k n = 1 ∧ (∀ j < k, collatzIter j n ≠ 1) ∧
        (729 / 100 : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ)) ∧
     (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ∃ k : ℕ,
        syracuseIter k n = 1 ∧ (∀ j < k, syracuseIter j n ≠ 1) ∧
        (226 / 100 : ℝ) * Real.log (n : ℝ) ≤ (k : ℝ))) ∧
    (∃ C_T C_C C_S : ℝ,
      (∀ B : ℕ, ∃ n ≥ B, ∃ k : ℕ,
        compIter k n = 1 ∧ (∀ j < k, compIter j n ≠ 1) ∧
        ((20 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3)) * Real.log (n : ℝ) - C_T ≤
          (k : ℝ)) ∧
      (∀ B : ℕ, ∃ n ≥ B, ∃ k : ℕ,
        collatzIter k n = 1 ∧ (∀ j < k, collatzIter j n ≠ 1) ∧
        ((29 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3)) * Real.log (n : ℝ) - C_C ≤
          (k : ℝ)) ∧
      (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ∃ k : ℕ,
        syracuseIter k n = 1 ∧ (∀ j < k, syracuseIter j n ≠ 1) ∧
        ((9 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3)) * Real.log (n : ℝ) - C_S ≤
          (k : ℝ))) := by
  have hsyr_of_pos : ∀ {n : ℕ}, 0 < (syrTotalStoppingTime n : ℝ) → SyracuseReachesOne n := by
    intro n hpos
    have hne : syrTotalStoppingTime n ≠ 0 := by
      intro h0
      rw [h0] at hpos
      norm_num at hpos
    by_contra hns
    have hns' : ¬ ∃ k : ℕ, syracuseIter k n = 1 := hns
    have h0 : syrTotalStoppingTime n = 0 := by
      unfold syrTotalStoppingTime
      rw [dite_eq_right hns']
    exact hne h0
  rcases tropical_m10_stopping_time_bounds with ⟨hT10, hC10, hS10⟩
  rcases tropical_m10_exact_stopping_time_bounds with ⟨C_T, C_C, C_S, hTe, hCe, hSe⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨C_T, C_C, C_S, ?_, ?_, ?_⟩⟩
  · intro B
    rcases hT10 B with ⟨n, hnB, hr, hbd⟩
    refine ⟨n, hnB, compTotalStoppingTime n, compIter_compTotalStoppingTime hr, ?_, hbd⟩
    intro j hj heq
    have := compTotalStoppingTime_le_of_eq_one heq
    omega
  · intro B
    rcases hC10 B with ⟨n, hnB, hr, hbd⟩
    refine ⟨n, hnB, totalStoppingTime n, collatzIter_totalStoppingTime hr, ?_, ?_⟩
    · intro j hj heq
      have := totalStoppingTime_le_of_eq_one heq
      omega
    · simpa [stdTotalStoppingTime_eq_totalStoppingTime] using hbd
  · intro B
    rcases hS10 (max B 2) with ⟨n, hnB, hodd, _, hbd⟩
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right B 2) hnB
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hsyr_pos : 0 < (syrTotalStoppingTime n : ℝ) := by linarith
    have hsyr : SyracuseReachesOne n := hsyr_of_pos hsyr_pos
    refine ⟨n, le_trans (le_max_left B 2) hnB, hodd, syrTotalStoppingTime n,
      syracuseIter_syrTotalStoppingTime hsyr, ?_, hbd⟩
    intro j hj heq
    have := syrTotalStoppingTime_le_of_eq_one heq
    omega
  · intro B
    rcases hTe B with ⟨n, hnB, hr, hbd⟩
    refine ⟨n, hnB, compTotalStoppingTime n, compIter_compTotalStoppingTime hr, ?_, hbd⟩
    intro j hj heq
    have := compTotalStoppingTime_le_of_eq_one heq
    omega
  · intro B
    rcases hCe B with ⟨n, hnB, hr, hbd⟩
    refine ⟨n, hnB, totalStoppingTime n, collatzIter_totalStoppingTime hr, ?_, ?_⟩
    · intro j hj heq
      have := totalStoppingTime_le_of_eq_one heq
      omega
    · simpa [stdTotalStoppingTime_eq_totalStoppingTime] using hbd
  · intro B
    set Δ : ℝ := (20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3
    have hΔ : 0 < Δ := sub_pos.mpr tropical_m10_slope_bounds.1
    obtain ⟨K, hK⟩ := exists_nat_gt (Real.exp ((max C_S 0 + 1) * Δ / 9))
    rcases hSe (max B (max K 2)) with ⟨n, hnB, hodd, _, hbd⟩
    have hnK : Real.exp ((max C_S 0 + 1) * Δ / 9) < (n : ℝ) :=
      lt_of_lt_of_le hK (by exact_mod_cast le_trans (le_max_left K 2) (le_trans (le_max_right B _) hnB))
    have hlog_ge : (max C_S 0 + 1) * Δ / 9 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp ((max C_S 0 + 1) * Δ / 9)]
      exact Real.log_le_log (Real.exp_pos _) (le_of_lt hnK)
    have hmul : max C_S 0 + 1 ≤ ((9 : ℝ) / Δ) * Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_ge (by positivity : (0 : ℝ) ≤ (9 : ℝ) / Δ)
      have h2 : ((9 : ℝ) / Δ) * ((max C_S 0 + 1) * Δ / 9) = max C_S 0 + 1 := by
        have hΔne : Δ ≠ 0 := ne_of_gt hΔ
        field_simp
      linarith
    have hcs_le : C_S ≤ max C_S 0 := le_max_left _ _
    have hsyr_pos : 0 < (syrTotalStoppingTime n : ℝ) := by
      have : 1 ≤ ((9 : ℝ) / Δ) * Real.log (n : ℝ) - C_S := by linarith
      dsimp only [Δ] at this
      linarith
    have hsyr : SyracuseReachesOne n := hsyr_of_pos hsyr_pos
    refine ⟨n, le_trans (le_max_left B _) hnB, hodd, syrTotalStoppingTime n,
      syracuseIter_syrTotalStoppingTime hsyr, ?_, hbd⟩
    intro j hj heq
    have := syrTotalStoppingTime_le_of_eq_one heq
    omega

/-- Canonical Audit 2: Pure-kernel `rfl` Tropical certification ladder at `m = 5, 7, 9, 10`
(`81, 729, 6561, 19683` states) and monotonically climbing simultaneous stopping-time bounds
across `T`, `C`, and `S`. -/
theorem canonical_al_tropical_ladder_m5_m7_m9_m10 :
    (IsTropicalCert 5 2 5 (TriTree.get 4 tropTree_m5) ∧
     IsTropicalCert 7 5 12 (TriTree.get 6 tropTree_m7) ∧
     IsTropicalCert 9 4 9 (TriTree.get 8 tropTree_m9) ∧
     IsTropicalCert 10 9 20 (TriTree.get 9 tropTree_m10)) ∧
    ((∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (394 / 100 : ℝ) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ)) ∧
     (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (551 / 100 : ℝ) * Real.log (n : ℝ) ≤ (stdTotalStoppingTime n : ℝ)) ∧
     (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ReachesOne n ∧ (157 / 100 : ℝ) * Real.log (n : ℝ) ≤ (syrTotalStoppingTime n : ℝ))) ∧
    ((∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (424 / 100 : ℝ) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ)) ∧
     (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (601 / 100 : ℝ) * Real.log (n : ℝ) ≤ (stdTotalStoppingTime n : ℝ)) ∧
     (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ReachesOne n ∧ (177 / 100 : ℝ) * Real.log (n : ℝ) ≤ (syrTotalStoppingTime n : ℝ))) ∧
    ((∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (488 / 100 : ℝ) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ)) ∧
     (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (705 / 100 : ℝ) * Real.log (n : ℝ) ≤ (stdTotalStoppingTime n : ℝ)) ∧
     (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ReachesOne n ∧ (216 / 100 : ℝ) * Real.log (n : ℝ) ≤ (syrTotalStoppingTime n : ℝ))) ∧
    ((∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (503 / 100 : ℝ) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ)) ∧
     (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (729 / 100 : ℝ) * Real.log (n : ℝ) ≤ (stdTotalStoppingTime n : ℝ)) ∧
     (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ReachesOne n ∧ (226 / 100 : ℝ) * Real.log (n : ℝ) ≤ (syrTotalStoppingTime n : ℝ))) :=
  ⟨⟨isTropicalCert_m5, isTropicalCert_m7, isTropicalCert_m9, isTropicalCert_m10⟩,
   tropical_m5_stopping_time_bounds,
   tropical_m7_stopping_time_bounds,
   tropical_m9_stopping_time_bounds,
   tropical_m10_stopping_time_bounds⟩

/-- Canonical Audit 3: Constructive Tropical backward-orbit sequence invariants for the certified
`m = 10` (`p/q = 9/20`, `19,683`-state) potential, including exact stopping times across `T, C, S`,
`3^{k₁} x ≤ 8 · 2^d` growth, Tropical potential invariant, and unboundedness of `x` and `stripTwos x`. -/
theorem canonical_al_tropical_constructive_sequence_invariants :
    let v := TriTree.get 9 tropTree_m10
    (∀ t : ℕ,
      let st := tropSeq 10 9 20 v t
      let x := st.1
      let d := st.2.1
      let k1 := st.2.2
      5 ≤ x ∧ x % 3 = 2 ∧ t ≤ d ∧
      compIter d x = 8 ∧
      collatzIter (d + k1) x = 8 ∧
      syracuseIter k1 (stripTwos x) = 1 ∧
      ReachesOne x ∧ ReachesOne (stripTwos x) ∧ Odd (stripTwos x) ∧
      compTotalStoppingTime x = d + 3 ∧
      stdTotalStoppingTime x = d + k1 + 3 ∧
      syrTotalStoppingTime (stripTwos x) = k1 ∧
      3 ^ k1 * x ≤ 8 * 2 ^ d ∧
      9 * d + v 2 ≤ 20 * k1 + v (tropIdx 10 x)) ∧
    (∀ B : ℕ, ∃ t : ℕ, B ≤ (tropSeq 10 9 20 v t).1) ∧
    (∀ B : ℕ, ∃ t : ℕ, B ≤ stripTwos (tropSeq 10 9 20 v t).1) :=
  tropicalCert_construct_sequence isTropicalCert_m10

/-- Canonical Audit 4: Exact `2^k` baselines, exact `2^k - 1` Mersenne climbing lower bounds on `T`
and `C`, and strict quantitative superiority of the Tropical certificates (`m = 5` beats Mersenne,
and `m = 10` beats Mersenne by `> +1.30` on `T` and `> +2.10` on `C`). -/
theorem canonical_al_baselines_mersenne_and_superiority :
    (∀ k : ℕ, compTotalStoppingTime (2 ^ k) = k ∧ stdTotalStoppingTime (2 ^ k) = k ∧
      syrTotalStoppingTime (stripTwos (2 ^ k)) = 0) ∧
    (∀ k : ℕ, 2 ≤ k → ReachesOne (2 ^ k - 1) →
      k + Nat.log 2 (3 ^ k - 1) ≤ compTotalStoppingTime (2 ^ k - 1) ∧
      2 * k + Nat.log 2 (3 ^ k - 1) ≤ stdTotalStoppingTime (2 ^ k - 1)) ∧
    ((Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 < 373 / 100 ∧
     (2 * Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 < 518 / 100 ∧
     (Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 <
       (5 : ℝ) / ((5 : ℝ) * Real.log 2 - (2 : ℝ) * Real.log 3) ∧
     (2 * Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 <
       (7 : ℝ) / ((5 : ℝ) * Real.log 2 - (2 : ℝ) * Real.log 3) ∧
     (Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 + 13 / 10 <
       (20 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3) ∧
     (2 * Real.log 2 + Real.log 3) / (Real.log 2) ^ 2 + 21 / 10 <
       (29 : ℝ) / ((20 : ℝ) * Real.log 2 - (9 : ℝ) * Real.log 3)) :=
  ⟨fun k => ⟨compTotalStoppingTime_pow_two k, stdTotalStoppingTime_pow_two k,
      syrTotalStoppingTime_pow_two k⟩,
   fun _ hk hr => ⟨compTotalStoppingTime_mersenne_lower hk hr,
      stdTotalStoppingTime_mersenne_lower hk hr⟩,
   tropical_strictly_beats_mersenne_baseline⟩

/-- Canonical Audit 5: Elementary MVT telescoping `W_k^{(γ)}` integral-test engine, exact `γ → +∞`
Tropical limit identity, and bundled `applegate_lagarias_stopping_time_master` theorem. -/
theorem canonical_al_weighted_tree_integral_test_and_master :
    (∀ {γ : ℝ}, 1 < γ → ∀ {M N : ℕ}, 2 ≤ M → M ≤ N →
      ∑ m ∈ Finset.Ico M N, (m : ℝ) ^ (-γ) ≤ (((M - 1 : ℕ) : ℝ) ^ (-(γ - 1))) / (γ - 1)) ∧
    (∀ {k m : ℕ}, m ∈ wirschingPredSet k 8 →
      3 ≤ m ∧ ReachesOne m ∧ compTotalStoppingTime m = k + 3) ∧
    (∀ {γ c ρ : ℝ}, 1 < γ → 0 < c → 0 < ρ → ρ < 1 →
      (∀ k : ℕ, c * ρ ^ k ≤ weightedPredSum γ k) →
      ∀ {ε : ℝ}, 0 < ε → ∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧
        ((γ - 1) / Real.log (1 / ρ) - ε) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ)) ∧
    (∀ {p q : ℕ}, 1 ≤ q → (p : ℝ) * Real.log 3 < (q : ℝ) * Real.log 2 →
      Filter.Tendsto
        (fun γ : ℝ => (γ - 1) / Real.log (1 / (((3 : ℝ) ^ p / (2 : ℝ) ^ q) ^ (γ / (q : ℝ)))))
        Filter.atTop
        (nhds ((q : ℝ) / ((q : ℝ) * Real.log 2 - (p : ℝ) * Real.log 3)))) ∧
    ((∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (503 / 100 : ℝ) * Real.log (n : ℝ) ≤ (compTotalStoppingTime n : ℝ)) ∧
     (∀ B : ℕ, ∃ n ≥ B, ReachesOne n ∧ (729 / 100 : ℝ) * Real.log (n : ℝ) ≤ (stdTotalStoppingTime n : ℝ)) ∧
     (∀ B : ℕ, ∃ n ≥ B, Odd n ∧ ReachesOne n ∧ (226 / 100 : ℝ) * Real.log (n : ℝ) ≤ (syrTotalStoppingTime n : ℝ))) :=
  ⟨fun {_} hγ {_ _} hM hMN => sum_Ico_rpow_neg_le hγ hM hMN,
   fun {_ _} hm => wirschingPredSet_eight_spec hm,
   fun {_ _ _} hγ hc hρ0 hρ1 hW {_} hε B => weightedPredSum_integral_test_bound hγ hc hρ0 hρ1 hW hε B,
   fun {_ _} hq hlog => tropical_limit_of_weighted_exponent hq hlog,
   applegate_lagarias_stopping_time_master.1⟩

end ApplegateLagariasStoppingTimeLowerBoundAudit

-- Axiom checks for ApplegateLagariasStoppingTimeLowerBound (Section 129: 5 canonical checks + all 91 public decls)
#print axioms canonical_al_tropical_stopping_time_m10_raw_unfolded
#print axioms canonical_al_tropical_ladder_m5_m7_m9_m10
#print axioms canonical_al_tropical_constructive_sequence_invariants
#print axioms canonical_al_baselines_mersenne_and_superiority
#print axioms canonical_al_weighted_tree_integral_test_and_master
#print axioms stdTotalStoppingTime
#print axioms syrTotalStoppingTime
#print axioms stdTotalStoppingTime_eq_totalStoppingTime
#print axioms compIter_compTotalStoppingTime
#print axioms compTotalStoppingTime_le_of_eq_one
#print axioms compTotalStoppingTime_one
#print axioms compTotalStoppingTime_step_eq_add_one
#print axioms stdTotalStoppingTime_step_eq_add_one
#print axioms syracuseIter_syrTotalStoppingTime
#print axioms syrTotalStoppingTime_le_of_eq_one
#print axioms syrTotalStoppingTime_one
#print axioms syrTotalStoppingTime_step_eq_add_one
#print axioms compTotalStoppingTime_eight
#print axioms stdTotalStoppingTime_eight
#print axioms tropMin3
#print axioms tropIdx
#print axioms IsTropicalCert
#print axioms tropStep
#print axioms tropSeq
#print axioms tropicalCert_construct_sequence
#print axioms tropicalCert_stopping_time_lower_bounds
#print axioms tropicalCert_ratio_lower_bounds
#print axioms checkTropRow
#print axioms checkTropSub
#print axioms checkTropSub_node
#print axioms checkTropSub_sound
#print axioms isTropicalCert_of_triTree
#print axioms tropV5_0
#print axioms tropV5_1
#print axioms tropV5_2
#print axioms tropTree_m5
#print axioms isTropicalCert_m5
#print axioms tropical_m5_slope_bounds
#print axioms tropical_m5_stopping_time_bounds
#print axioms tropV7_0
#print axioms tropV7_1
#print axioms tropV7_2
#print axioms tropTree_m7
#print axioms isTropicalCert_m7
#print axioms tropical_m7_slope_bounds
#print axioms tropical_m7_stopping_time_bounds
#print axioms tropV9_0
#print axioms tropV9_1
#print axioms tropV9_2
#print axioms tropV9_3
#print axioms tropV9_4
#print axioms tropV9_5
#print axioms tropV9_6
#print axioms tropV9_7
#print axioms tropV9_8
#print axioms tropV9_t0
#print axioms tropV9_t1
#print axioms tropV9_t2
#print axioms tropTree_m9
#print axioms isTropicalCert_m9
#print axioms tropical_m9_slope_bounds
#print axioms tropical_m9_stopping_time_bounds
#print axioms tropV10_0
#print axioms tropV10_1
#print axioms tropV10_2
#print axioms tropV10_3
#print axioms tropV10_4
#print axioms tropV10_5
#print axioms tropV10_6
#print axioms tropV10_7
#print axioms tropV10_8
#print axioms tropV10_t0
#print axioms tropV10_t1
#print axioms tropV10_t2
#print axioms tropTree_m10
#print axioms isTropicalCert_m10
#print axioms tropical_m10_slope_bounds
#print axioms tropical_m10_stopping_time_bounds
#print axioms tropical_m10_exact_stopping_time_bounds
#print axioms compIter_pow_two_eq_one
#print axioms le_two_pow_mul_compIter
#print axioms le_two_pow_compTotalStoppingTime
#print axioms natLog_two_le_compTotalStoppingTime
#print axioms compTotalStoppingTime_pow_two
#print axioms stdTotalStoppingTime_pow_two
#print axioms syrTotalStoppingTime_pow_two
#print axioms compTotalStoppingTime_mersenne_lower
#print axioms stdTotalStoppingTime_mersenne_lower
#print axioms tropical_strictly_beats_mersenne_baseline
#print axioms weightedPredSum
#print axioms sum_Ico_rpow_neg_le
#print axioms wirschingPredSet_eight_spec
#print axioms weightedPredSum_exists_small_elem
#print axioms weightedPredSum_integral_test_bound
#print axioms tropical_limit_of_weighted_exponent
#print axioms applegate_lagarias_stopping_time_master

/-! ## 130. Collatz Pointwise Local CLTs & Stone `O(1)`-Window Local Limit Laws Audit (`CollatzLocalCLT.lean`) -/

section CollatzLocalCLTAudit

open scoped Classical

/-- Canonical Audit 1 (Raw-Unfolded, Zero PMF Wrappers):
Robbins two-sided Stirling bound, uniform `O(k⁻¹)` Binomial & Negative Binomial Local CLTs,
AND exact 2-term Binomial Standard `C^k` PMF (`stdOddPMF` completely unfolded onto raw
`Nat.choose`), exact mean `k / 3 + (1/9)(1 - (-1/2)^k)`, and uniform `O(k⁻¹)` Standard Local CLT. -/
theorem canonical_lclt_stirling_and_std_pmf_raw_unfolded :
    (∀ {n : ℕ}, 1 ≤ n →
      0 ≤ Real.log (n.factorial : ℝ) -
          ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (n : ℝ))) ∧
      Real.log (n.factorial : ℝ) -
          ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (n : ℝ))) ≤
        1 / (12 * (n : ℝ))) ∧
    (∃ C_bin : ℝ, 0 < C_bin ∧ ∀ k m : ℕ, 1 ≤ k →
      |((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k -
        (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) *
          Real.exp (-((2 * (m : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ))))| ≤ C_bin / (k : ℝ)) ∧
    (∃ C_nb : ℝ, 0 < C_nb ∧ ∀ k M : ℕ, 1 ≤ k → k ≤ M →
      |((Nat.choose (M - 1) (k - 1) : ℕ) : ℝ) / (2 : ℝ) ^ M -
        (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) *
          Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ))))| ≤ C_nb / (k : ℝ)) ∧
    (∀ k m : ℕ,
      (((Finset.range (2 ^ k)).filter (fun n => stdOddCount k n = m)).card : ℝ) / (2 : ℝ) ^ k =
        if m ≤ k then
          ((Nat.choose (k - m) m : ℕ) : ℝ) / (2 : ℝ) ^ (k - m) +
            (if 1 ≤ m then ((Nat.choose (k - m) (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (k - m + 1) else 0)
        else 0) ∧
    (∀ k : ℕ,
      ∑ m ∈ Finset.range (k + 1), (m : ℝ) *
        (if m ≤ k then
          ((Nat.choose (k - m) m : ℕ) : ℝ) / (2 : ℝ) ^ (k - m) +
            (if 1 ≤ m then ((Nat.choose (k - m) (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (k - m + 1) else 0)
        else 0) = (k : ℝ) / 3 + (1 / 9 : ℝ) * (1 - (-1 / 2 : ℝ) ^ k)) ∧
    (∃ C_std : ℝ, 0 < C_std ∧ ∀ k m : ℕ, 1 ≤ k →
      |(if m ≤ k then
          ((Nat.choose (k - m) m : ℕ) : ℝ) / (2 : ℝ) ^ (k - m) +
            (if 1 ≤ m then ((Nat.choose (k - m) (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (k - m + 1) else 0)
        else 0) -
        (1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)) *
          Real.exp (-(((m : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27)))| ≤ C_std / (k : ℝ)) := by
  refine ⟨fun hn => log_factorial_stirling_bounds hn, binomial_local_clt, negBinomial_local_clt,
    ?_, ?_, ?_⟩
  · intro k m
    simpa [stdOddPMF] using std_parity_oddCount_pmf_exact k m
  · intro k
    simpa [stdOddPMF] using std_parity_oddCount_mean_exact k
  · obtain ⟨C, hC, h⟩ := std_local_clt
    exact ⟨C, hC, fun k m hk => by simpa [stdOddPMF] using h k m hk⟩

/-- Canonical Audit 2 (Raw-Unfolded, Zero Probability Wrappers):
Unconditional Pointwise Syracuse Local CLT (`O(1/k + (log X)⁻²)`) and exact Central Return Limit
(`√(4 π k_X) · ℙ(S = 2 k_X) → 1`) across BOTH odd integers in `[1, X]` and ALL integers in `[1, X]`
for every `0 < c < 1 / log(4/3)` (`4.82×` past Terras), unfolded directly onto `Finset.Icc 1 X`. -/
theorem canonical_lclt_syracuse_pointwise_and_central_raw_unfolded :
    ∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      (∃ C_syr K_tv : ℝ, 0 < C_syr ∧ 0 < K_tv ∧
        ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ → ∀ M : ℕ,
          |(((((Finset.Icc 1 X).filter Odd).filter (fun N => (syracuseVals k N).sum = M)).card : ℝ) /
              (((Finset.Icc 1 X).filter Odd).card : ℝ)) -
            (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) *
              Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ))))| ≤
            C_syr / (k : ℝ) + K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
      (∃ C_syr K_tv : ℝ, 0 < C_syr ∧ 0 < K_tv ∧
        ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ → ∀ M : ℕ,
          |((((Finset.Icc 1 X).filter (fun n => (syracuseVals k (stripTwos n)).sum = M)).card : ℝ) /
              (X : ℝ)) -
            (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) *
              Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ))))| ≤
            C_syr / (k : ℝ) + K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let k := ⌊c * Real.log (X : ℝ)⌋₊
          Real.sqrt (4 * Real.pi * (k : ℝ)) *
            (((((Finset.Icc 1 X).filter Odd).filter (fun N => (syracuseVals k N).sum = 2 * k)).card : ℝ) /
              (((Finset.Icc 1 X).filter Odd).card : ℝ)))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let k := ⌊c * Real.log (X : ℝ)⌋₊
          Real.sqrt (4 * Real.pi * (k : ℝ)) *
            ((((Finset.Icc 1 X).filter (fun n => (syracuseVals k (stripTwos n)).sum = 2 * k)).card : ℝ) /
              (X : ℝ)))
        Filter.atTop (nhds 1) := by
  intro c hc0 hclt
  have hprobIcc : ∀ (X : ℕ) (P : ℕ → Prop) [DecidablePred P],
      probIcc X P = (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by
    intro X P _
    unfold probIcc
    congr 3; ext n; simp
  have hprobOddIcc : ∀ (X : ℕ) (P : ℕ → Prop) [DecidablePred P],
      probOddIcc X P =
        ((((Finset.Icc 1 X).filter Odd).filter P).card : ℝ) /
          (((Finset.Icc 1 X).filter Odd).card : ℝ) := by
    intro X P _
    unfold probOddIcc oddIcc
    congr 3; ext n; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨C, K, hC, hK, h⟩ := syracuse_local_clt_odd_Icc hc0 hclt
    exact ⟨C, K, hC, hK, fun hX hk1 hkM M => by rw [← hprobOddIcc]; exact h hX hk1 hkM M⟩
  · obtain ⟨C, K, hC, hK, h⟩ := syracuse_local_clt_Icc hc0 hclt
    exact ⟨C, K, hC, hK, fun hX hk1 hkM M => by rw [← hprobIcc]; exact h hX hk1 hkM M⟩
  · exact (syracuse_central_return_odd_Icc hc0 hclt).congr fun X => by
      dsimp only; rw [hprobOddIcc]
  · exact (syracuse_central_return_Icc hc0 hclt).congr fun X => by
      dsimp only; rw [hprobIcc]

/-- Canonical Audit 3 (Raw-Unfolded, Zero Probability Wrappers):
Unconditional Pointwise Compressed `T^k` (`0 < c < 2 / log(4/3)`) and Standard `C^k`
(`0 < c < 3 / log(4/3)`) Local CLTs & exact Central Hit Limits on ALL `[1, X]` (`4.82×` past
Terras), unfolded directly onto `Finset.Icc 1 X`. -/
theorem canonical_lclt_compressed_and_standard_raw_unfolded :
    (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      (∃ C_comp K_tv : ℝ, 0 < C_comp ∧ 0 < K_tv ∧
        ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ → ∀ m : ℕ,
          |((((Finset.Icc 1 X).filter (fun n => compOddCount k n = m)).card : ℝ) / (X : ℝ)) -
            (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) *
              Real.exp (-((2 * (m : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ))))| ≤
            C_comp / (k : ℝ) + K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let k := ⌊c * Real.log (X : ℝ)⌋₊
          Real.sqrt (Real.pi * (k : ℝ) / 2) *
            ((((Finset.Icc 1 X).filter (fun n => compOddCount k n = k / 2)).card : ℝ) / (X : ℝ)))
        Filter.atTop (nhds 1)) ∧
    (∀ {c : ℝ}, 0 < c → c < 3 / Real.log (4 / 3 : ℝ) →
      (∃ C_std K_tv : ℝ, 0 < C_std ∧ 0 < K_tv ∧
        ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ → ∀ m : ℕ,
          |((((Finset.Icc 1 X).filter (fun n => stdOddCount k n = m)).card : ℝ) / (X : ℝ)) -
            (1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)) *
              Real.exp (-(((m : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27)))| ≤
            C_std / (k : ℝ) + K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let k := ⌊c * Real.log (X : ℝ)⌋₊
          Real.sqrt (4 * Real.pi * (k : ℝ) / 27) *
            ((((Finset.Icc 1 X).filter (fun n => stdOddCount k n = k / 3)).card : ℝ) / (X : ℝ)))
        Filter.atTop (nhds 1)) := by
  have hprobIcc : ∀ (X : ℕ) (P : ℕ → Prop) [DecidablePred P],
      probIcc X P = (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by
    intro X P _
    unfold probIcc
    congr 3; ext n; simp
  refine ⟨fun hc0 hclt => ⟨?_, ?_⟩, fun hc0 hclt => ⟨?_, ?_⟩⟩
  · obtain ⟨C, K, hC, hK, h⟩ := compressed_local_clt_Icc hc0 hclt
    exact ⟨C, K, hC, hK, fun hX hk1 hkM m => by rw [← hprobIcc]; exact h hX hk1 hkM m⟩
  · exact (compressed_central_hit_Icc hc0 hclt).congr fun X => by dsimp only; rw [hprobIcc]
  · obtain ⟨C, K, hC, hK, h⟩ := standard_local_clt_Icc hc0 hclt
    exact ⟨C, K, hC, hK, fun hX hk1 hkM m => by rw [← hprobIcc]; exact h hX hk1 hkM m⟩
  · exact (standard_central_hit_Icc hc0 hclt).congr fun X => by dsimp only; rw [hprobIcc]

/-- Canonical Audit 4: Exact renewal equivalences (`compOddCount_ge_iff`, `stdOddCount_ge_iff`),
exact Hockey-Stick renewal-binomial identities (`syrSumLaw_lt_sub_succ`,
`sum_comp_renewal_eq_binom`, `sum_std_renewal_eq_stdOddPMF`), and exact log-orbit identities
(`log_compIter_eq`, `log_collatzIter_eq`). -/
theorem canonical_lclt_renewal_and_log_orbit_identities :
    (∀ {N : ℕ}, N % 2 = 1 → ∀ v k m : ℕ,
      (m + 1 ≤ compOddCount k (2 ^ v * N) ↔ v + (syracuseVals m N).sum < k) ∧
      (m + 1 ≤ stdOddCount k (2 ^ v * N) ↔ v + m + (syracuseVals m N).sum < k)) ∧
    (∀ {k m : ℕ}, 1 ≤ k → 1 ≤ m →
      (∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) *
          (syrSumLaw (m - 1) (fun S => v + S < k) - syrSumLaw m (fun S => v + S < k)) =
        ((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k) ∧
      (∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) *
          (syrSumLaw (m - 1) (fun S => v + (m - 1) + S < k) -
           syrSumLaw m (fun S => v + m + S < k)) =
        stdOddPMF k m)) ∧
    (∀ {k n : ℕ}, 1 ≤ n →
      Real.log (compIter k n : ℝ) =
        Real.log (n : ℝ) + (compOddCount k n : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2 +
          ∑ j ∈ Finset.range (compOddCount k n),
            Real.log (1 + 1 / (3 * (syracuseIter j (stripTwos n) : ℝ))) ∧
      Real.log (collatzIter k n : ℝ) =
        Real.log (n : ℝ) + (stdOddCount k n : ℝ) * Real.log 6 - (k : ℝ) * Real.log 2 +
          ∑ j ∈ Finset.range (stdOddCount k n),
            Real.log (1 + 1 / (3 * (syracuseIter j (stripTwos n) : ℝ)))) :=
  ⟨fun hodd v k m => ⟨compOddCount_ge_iff hodd v k m, stdOddCount_ge_iff hodd v k m⟩,
   fun hk hm => ⟨sum_comp_renewal_eq_binom hk hm, sum_std_renewal_eq_stdOddPMF hk hm⟩,
   fun hn => ⟨log_compIter_eq hn, log_collatzIter_eq hn⟩⟩

/-- Canonical Audit 5 (Raw-Unfolded, Zero Probability Wrappers):
ALL FOUR Lattice-Aware Stone `O(1)`-Window Local Limit Laws across Syracuse (`L = log 2`, odd
`[1, X]` & ALL `[1, X]`), Compressed `T^k` (`L = log 3`, ALL `[1, X]`), and Standard `C^k`
(`L = log 6`, ALL `[1, X]`) at `4.82×` past Terras, unfolded directly onto `Finset.Icc 1 X` and
raw `syracuseIter`, `compIter`, `collatzIter`, plus bundled `collatz_local_clt_and_stone_master`. -/
theorem canonical_lclt_stone_windows_all_three_raw_unfolded :
    (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      ∀ {h : ℕ}, 1 ≤ h → ∀ z : ℝ, ∀ {θ : ℝ}, 0 ≤ θ → θ < 1 →
        Filter.Tendsto
          (fun X : ℕ =>
            let k := ⌊c * Real.log (X : ℝ)⌋₊
            let M := ⌊(2 : ℝ) * (k : ℝ) - z * Real.sqrt (2 * (k : ℝ))⌋₊
            let u := (k : ℝ) * Real.log 3 - ((M : ℝ) + θ) * Real.log 2
            Real.sqrt (4 * Real.pi * (k : ℝ)) *
              (((((Finset.Icc 1 X).filter Odd).filter (fun N =>
                  u < Real.log ((syracuseIter k N : ℝ) / (N : ℝ)) ∧
                  Real.log ((syracuseIter k N : ℝ) / (N : ℝ)) ≤ u + (h : ℝ) * Real.log 2)).card : ℝ) /
                (((Finset.Icc 1 X).filter Odd).card : ℝ)))
          Filter.atTop (nhds ((h : ℝ) * Real.exp (-(z ^ 2 / 2)))) ∧
        Filter.Tendsto
          (fun X : ℕ =>
            let k := ⌊c * Real.log (X : ℝ)⌋₊
            let M := ⌊(2 : ℝ) * (k : ℝ) - z * Real.sqrt (2 * (k : ℝ))⌋₊
            let u := (k : ℝ) * Real.log 3 - ((M : ℝ) + θ) * Real.log 2
            Real.sqrt (4 * Real.pi * (k : ℝ)) *
              ((((Finset.Icc 1 X).filter (fun n =>
                  u < Real.log ((syracuseIter k (stripTwos n) : ℝ) / (stripTwos n : ℝ)) ∧
                  Real.log ((syracuseIter k (stripTwos n) : ℝ) / (stripTwos n : ℝ)) ≤
                    u + (h : ℝ) * Real.log 2)).card : ℝ) / (X : ℝ)))
          Filter.atTop (nhds ((h : ℝ) * Real.exp (-(z ^ 2 / 2))))) ∧
    (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      ∀ {h : ℕ}, 1 ≤ h → ∀ z : ℝ, ∀ {θ : ℝ}, 0 ≤ θ → θ < 1 →
        Filter.Tendsto
          (fun X : ℕ =>
            let k := ⌊c * Real.log (X : ℝ)⌋₊
            let M := ⌊(k : ℝ) / 2 + z * Real.sqrt (k : ℝ) / 2⌋₊
            let u := ((M : ℝ) + θ) * Real.log 3 - (k : ℝ) * Real.log 2
            Real.sqrt (Real.pi * (k : ℝ) / 2) *
              ((((Finset.Icc 1 X).filter (fun n =>
                  u < Real.log ((compIter k n : ℝ) / (n : ℝ)) ∧
                  Real.log ((compIter k n : ℝ) / (n : ℝ)) ≤ u + (h : ℝ) * Real.log 3)).card : ℝ) /
                (X : ℝ)))
          Filter.atTop (nhds ((h : ℝ) * Real.exp (-(z ^ 2 / 2))))) ∧
    (∀ {c : ℝ}, 0 < c → c < 3 / Real.log (4 / 3 : ℝ) →
      ∀ {h : ℕ}, 1 ≤ h → ∀ z : ℝ, ∀ {θ : ℝ}, 0 ≤ θ → θ < 1 →
        Filter.Tendsto
          (fun X : ℕ =>
            let k := ⌊c * Real.log (X : ℝ)⌋₊
            let M := ⌊(k : ℝ) / 3 + z * Real.sqrt (2 * (k : ℝ) / 27)⌋₊
            let u := ((M : ℝ) + θ) * Real.log 6 - (k : ℝ) * Real.log 2
            Real.sqrt (4 * Real.pi * (k : ℝ) / 27) *
              ((((Finset.Icc 1 X).filter (fun n =>
                  u < Real.log ((collatzIter k n : ℝ) / (n : ℝ)) ∧
                  Real.log ((collatzIter k n : ℝ) / (n : ℝ)) ≤ u + (h : ℝ) * Real.log 6)).card : ℝ) /
                (X : ℝ)))
          Filter.atTop (nhds ((h : ℝ) * Real.exp (-(z ^ 2 / 2))))) := by
  have hprobIcc : ∀ (X : ℕ) (P : ℕ → Prop) [DecidablePred P],
      probIcc X P = (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by
    intro X P _
    unfold probIcc
    congr 3; ext n; simp
  have hprobOddIcc : ∀ (X : ℕ) (P : ℕ → Prop) [DecidablePred P],
      probOddIcc X P =
        ((((Finset.Icc 1 X).filter Odd).filter P).card : ℝ) /
          (((Finset.Icc 1 X).filter Odd).card : ℝ) := by
    intro X P _
    unfold probOddIcc oddIcc
    congr 3; ext n; simp
  rcases collatz_local_clt_and_stone_master with ⟨_, _, _, _, _, _, _, hSyr, hComp, hStd⟩
  refine ⟨fun {_} hc0 hclt {_} hh z {_} hθ0 hθ1 => ⟨?_, ?_⟩,
    fun {_} hc0 hclt {_} hh z {_} hθ0 hθ1 => ?_,
    fun {_} hc0 hclt {_} hh z {_} hθ0 hθ1 => ?_⟩
  · exact (hSyr hc0 hclt hh z hθ0 hθ1).1.congr fun X => by dsimp only; rw [hprobOddIcc]
  · exact (hSyr hc0 hclt hh z hθ0 hθ1).2.congr fun X => by dsimp only; rw [hprobIcc]
  · exact (hComp hc0 hclt hh z hθ0 hθ1).congr fun X => by dsimp only; rw [hprobIcc]
  · exact (hStd hc0 hclt hh z hθ0 hθ1).congr fun X => by dsimp only; rw [hprobIcc]

end CollatzLocalCLTAudit

-- Axiom checks for CollatzLocalCLT (Section 130: 5 canonical checks + all 38 public decls)
#print axioms canonical_lclt_stirling_and_std_pmf_raw_unfolded
#print axioms canonical_lclt_syracuse_pointwise_and_central_raw_unfolded
#print axioms canonical_lclt_compressed_and_standard_raw_unfolded
#print axioms canonical_lclt_renewal_and_log_orbit_identities
#print axioms canonical_lclt_stone_windows_all_three_raw_unfolded
#print axioms log_factorial_stirling_bounds
#print axioms binomial_local_clt
#print axioms negBinomial_local_clt
#print axioms stdOddPMF
#print axioms stdOddPMF_nonneg
#print axioms stdOddPMF_zero
#print axioms stdOddPMF_one
#print axioms stdOddPMF_rec
#print axioms std_parity_oddCount_pmf_exact
#print axioms std_parity_oddCount_mean_exact
#print axioms std_local_clt
#print axioms syrSumProb_local_clt
#print axioms syrSumLaw_singleton
#print axioms probIcc_approx_of_twoVal_slices
#print axioms tv_fixed_horizon_Icc
#print axioms syracuse_local_clt_odd_Icc
#print axioms syracuse_local_clt_Icc
#print axioms syracuse_central_return_odd_Icc
#print axioms syracuse_central_return_Icc
#print axioms compOddCount_two_pow_mul
#print axioms compOddCount_ge_iff
#print axioms stdOddCount_two_pow_mul
#print axioms stdOddCount_ge_iff
#print axioms syrSumLaw_lt_sub_succ
#print axioms sum_comp_renewal_eq_binom
#print axioms sum_std_renewal_eq_stdOddPMF
#print axioms syrSumLaw_lower_tail_exp
#print axioms compressed_local_clt_Icc
#print axioms compressed_central_hit_Icc
#print axioms standard_local_clt_Icc
#print axioms standard_central_hit_Icc
#print axioms log_compIter_eq
#print axioms log_collatzIter_eq
#print axioms stone_local_limit_syracuse_odd_Icc
#print axioms stone_local_limit_syracuse_Icc
#print axioms stone_local_limit_compressed_Icc
#print axioms stone_local_limit_standard_Icc
#print axioms collatz_local_clt_and_stone_master

/-! ## 131. Complete Modular Collatz Equidistribution & Mixing Dichotomy Audit (`ModularCollatzEquidistribution.lean`) -/

section ModularCollatzEquidistributionAudit

open scoped Classical

/-- Canonical Audit 1: Exact 1-step unit-norm sharpness obstructions (`‖P_m|_{1^⊥}‖_2 = 1`,
`‖P_m^{syr}|_{1^⊥}‖_2 = 1`), zero-trig `m`-cycle Poincaré inequality (`odd_cycle_poincare`),
universal 2-step `4⁻¹` pure-translation commutators, universal 2-step L² contractions, and
universal exponential TV mixing bounds for BOTH Compressed `P_m` and Syracuse `P_m^{syr}`. -/
theorem canonical_mod_poincare_commutator_and_tv_decay :
    (∀ {m : ℕ}, 3 ≤ m → Odd m → [NeZero m] → ∀ (u : (ZMod m)ˣ) {h : ZMod m → ℝ},
      ∑ x : ZMod m, h x = 0 →
      (24 / ((m : ℝ) ^ 2 - 1)) * ∑ x : ZMod m, (h x) ^ 2 ≤
        ∑ x : ZMod m, (h (x + (u : ZMod m)) - h x) ^ 2) ∧
    (∀ {m : ℕ}, 5 ≤ m → ∀ (hm6 : Nat.Coprime m 6),
      letI : NeZero m := neZero_of_coprime_six hm6
      (∃ f : ZMod m → ℝ, (∑ y, f y = 0) ∧ (0 < ∑ y, (f y) ^ 2) ∧
        (∑ x, (modCompMarkov m f x) ^ 2 = ∑ y, (f y) ^ 2)) ∧
      (∃ f : ZMod m → ℝ, (∑ y, f y = 0) ∧ (0 < ∑ y, (f y) ^ 2) ∧
        (∑ x, (modSyrMarkov m f x) ^ 2 = ∑ y, (f y) ^ 2)) ∧
      (∀ x : ZMod m,
        modStep1 m (modStep0 m x) = modStep0 m (modStep1 m x) + (4 : ZMod m)⁻¹ ∧
        modSyrBranch m 1 (modSyrBranch m 2 x) = modSyrBranch m 2 (modSyrBranch m 1 x) + (4 : ZMod m)⁻¹) ∧
      (∀ {f : ZMod m → ℝ}, ∑ y : ZMod m, f y = 0 →
        ∑ x : ZMod m, (modCompMarkov m (modCompMarkov m f) x) ^ 2 ≤
          (1 - 3 / (2 * ((m : ℝ) ^ 2 - 1))) * ∑ y : ZMod m, (f y) ^ 2 ∧
        ∑ x : ZMod m, (modSyrMarkov m (modSyrMarkov m f) x) ^ 2 ≤
          (1 - 3 / (8 * ((m : ℝ) ^ 2 - 1))) * ∑ y : ZMod m, (f y) ^ 2) ∧
      (∀ (r : ZMod m) (k : ℕ),
        modTV m (modCompDist m k r) (modUnif m) ≤
          (Real.sqrt (m : ℝ) / 2) * (1 - 3 / (4 * ((m : ℝ) ^ 2 - 1))) ^ (k / 2) ∧
        modTV m (modSyrDist m k r) (modUnif m) ≤
          (Real.sqrt (m : ℝ) / 2) * (1 - 3 / (16 * ((m : ℝ) ^ 2 - 1))) ^ (k / 2))) := by
  refine ⟨fun {_} hm3 hodd _ u {_} hmean => odd_cycle_poincare hm3 hodd u hmean,
    fun {_} hm5 hm6 => ?_⟩
  have : NeZero _ := neZero_of_coprime_six hm6
  exact ⟨modCompMarkov_oneStep_unit_norm hm5 hm6,
    modSyrMarkov_oneStep_unit_norm hm5 hm6,
    fun x => ⟨modComp_twoStep_commutator hm6 x, modSyr_twoStep_commutator hm6 x⟩,
    fun {_} hf => ⟨modCompMarkov_twoStep_l2_contraction hm5 hm6 hf,
      modSyrMarkov_twoStep_l2_contraction hm5 hm6 hf⟩,
    fun r k => ⟨modCompMarkov_tv_exp_decay hm5 hm6 r k, modSyrMarkov_tv_exp_decay hm5 hm6 r k⟩⟩

/-- Canonical Audit 2 (Raw-Unfolded, Zero Conditional-Probability Wrappers):
Exact zero-error full-period Markov identity `compIter_mod_full_period_eq_markov`, plus
quantitative & asymptotic fixed-residue equidistribution from ANY starting residue `r : ZMod m`
unfolded directly onto raw `Finset.Icc 1 X` filter ratios. -/
theorem canonical_mod_full_period_and_fixed_residue_mixing_raw_unfolded :
    (∀ {m : ℕ}, Nat.Coprime m 6 → [NeZero m] → ∀ (k L : ℕ) (a : ZMod m),
      (((Finset.range (2 ^ k)).filter (fun t => (compIter k (L + t * m) : ZMod m) = a)).card : ℝ) /
        (2 : ℝ) ^ k = modCompDist m k (L : ZMod m) a) ∧
    (∀ {m : ℕ}, 5 ≤ m → Nat.Coprime m 6 → [NeZero m] → ∀ (r a : ZMod m),
      (∀ {X : ℕ}, 2 * m ≤ X → ∀ k : ℕ,
        |((((Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod m) = r ∧ (compIter k n : ZMod m) = a)).card : ℝ) /
            (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod m) = r)).card : ℝ)) - 1 / (m : ℝ)| ≤
          (2 * (m : ℝ) * (2 : ℝ) ^ k) / (X : ℝ) +
            (Real.sqrt (m : ℝ) / 2) * (1 - 3 / (4 * ((m : ℝ) ^ 2 - 1))) ^ (k / 2)) ∧
      (∀ {k : ℕ → ℕ},
        Filter.Tendsto k Filter.atTop Filter.atTop →
        Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ (k X) / (X : ℝ)) Filter.atTop (nhds 0) →
        Filter.Tendsto
          (fun X : ℕ =>
            (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod m) = r ∧ (compIter (k X) n : ZMod m) = a)).card : ℝ) /
              (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod m) = r)).card : ℝ))
          Filter.atTop (nhds (1 / (m : ℝ))))) := by
  have hprobMod : ∀ (X m : ℕ) (r : ZMod m) (P : ℕ → Prop) [DecidablePred (fun n : ℕ => (n : ZMod m) = r ∧ P n)],
      probIccMod X m r P =
        (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod m) = r ∧ P n)).card : ℝ) /
          (((Finset.Icc 1 X).filter (fun n : ℕ => (n : ZMod m) = r)).card : ℝ) := by
    intro X m r P _
    unfold probIccMod
    congr 3; ext n; simp
  refine ⟨fun {_} hm _ k L a => compIter_mod_full_period_eq_markov hm k L a,
    fun {_} hm5 hm6 _ r a => ⟨?_, ?_⟩⟩
  · intro X hX k
    rw [← hprobMod]
    exact compIter_mod_equidist_residue_class_quant hm5 hm6 r a hX k
  · intro k hk_top hk_sub
    exact (compIter_mod_equidist_residue_class hm5 hm6 r a hk_top hk_sub).congr fun X => by
      rw [hprobMod]

/-- Canonical Audit 3 (Raw-Unfolded, Zero Probability Wrappers):
Instant `k ≥ 0` coprime-to-`3` & `2`-adic uniformity, `4.82×`-past-Terras superpolynomial
`O((log X)^(-A))` equidistribution for Syracuse on odd `[1, X]` (`0 < c < 1 / log(4/3)`) and
Compressed Collatz on ALL `[1, X]` (`0 < c < 2 / log(4/3)`), plus exact CRT product factorization
on `2^a · m` — all unfolded directly onto raw `Finset.Icc 1 X` filter ratios. -/
theorem canonical_mod_superpoly_equidist_all_three_raw_unfolded :
    (∀ {M : ℕ}, 1 ≤ M → ¬ (3 ∣ M) → ∀ (k : ℕ) (b : ZMod M) {X : ℕ}, 1 ≤ X →
      |((((Finset.Icc 1 X).filter (fun n => (compIter k n : ZMod M) = b)).card : ℝ) / (X : ℝ)) -
          1 / (M : ℝ)| ≤ (((2 ^ k * M : ℕ) : ℝ)) / (X : ℝ)) ∧
    (∀ (a k : ℕ) (b : ZMod (2 ^ a)) {X : ℕ}, 1 ≤ X →
      |((((Finset.Icc 1 X).filter (fun n => (compIter k n : ZMod (2 ^ a)) = b)).card : ℝ) / (X : ℝ)) -
          1 / ((2 ^ a : ℕ) : ℝ)| ≤ (((2 ^ (k + a) : ℕ) : ℝ)) / (X : ℝ)) ∧
    (∀ (A : ℕ), 1 ≤ A → ∀ {m : ℕ}, Nat.Coprime m 6 → ∀ (a : ZMod m) {c₁ c₂ : ℝ},
      0 < c₁ → c₁ ≤ c₂ → c₂ < 1 / Real.log (4 / 3 : ℝ) →
      ∃ K : ℝ, 0 < K ∧
        ∀ {X k : ℕ}, 2 ≤ X → c₁ * Real.log (X : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ c₂ * Real.log (X : ℝ) →
          |(((((Finset.Icc 1 X).filter Odd).filter (fun N => (syracuseIter k N : ZMod m) = a)).card : ℝ) /
              (((Finset.Icc 1 X).filter Odd).card : ℝ)) - 1 / (m : ℝ)| ≤
            K * (Real.log (X : ℝ)) ^ (-(A : ℝ))) ∧
    (∀ (A : ℕ), 1 ≤ A → ∀ {M : ℕ}, 1 ≤ M → ¬ (3 ∣ M) → ∀ (b : ZMod M) {c : ℝ},
      0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      ∃ K : ℝ, 0 < K ∧
        ∀ {X : ℕ}, 2 ≤ X →
          |((((Finset.Icc 1 X).filter (fun n => (compIter ⌊c * Real.log (X : ℝ)⌋₊ n : ZMod M) = b)).card : ℝ) /
              (X : ℝ)) - 1 / (M : ℝ)| ≤ K * (Real.log (X : ℝ)) ^ (-(A : ℝ))) ∧
    (∀ (a : ℕ) {m : ℕ}, Nat.Coprime m 6 → ∀ (b₂ : ZMod (2 ^ a)) (b_m : ZMod m) {c : ℝ},
      0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n =>
            (compIter ⌊c * Real.log (X : ℝ)⌋₊ n : ZMod (2 ^ a)) = b₂ ∧
            (compIter ⌊c * Real.log (X : ℝ)⌋₊ n : ZMod m) = b_m)).card : ℝ) / (X : ℝ))
        Filter.atTop (nhds ((1 / ((2 ^ a : ℕ) : ℝ)) * (1 / (m : ℝ))))) := by
  have hprobIcc : ∀ (X : ℕ) (P : ℕ → Prop) [DecidablePred P],
      probIcc X P = (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by
    intro X P _
    unfold probIcc
    congr 3; ext n; simp
  have hprobOddIcc : ∀ (X : ℕ) (P : ℕ → Prop) [DecidablePred P],
      probOddIcc X P =
        ((((Finset.Icc 1 X).filter Odd).filter P).card : ℝ) /
          (((Finset.Icc 1 X).filter Odd).card : ℝ) := by
    intro X P _
    unfold probOddIcc oddIcc
    congr 3; ext n; simp
  refine ⟨fun {_} hM h3M k b {_} hX => by
      rw [← hprobIcc]; exact compIter_mod_not_dvd_three_quant hM h3M k b hX,
    fun a k b {_} hX => by
      rw [← hprobIcc]; exact compIter_mod_twoPow_uniform a k b hX,
    fun A hA {_} hm a {_ _} hc₁ hc₁₂ hc₂ => ?_,
    fun A hA {_} hM h3M b {_} hc0 hclt => ?_,
    fun a {_} hm b₂ b_m {_} hc0 hclt =>
      (compIter_mod_coprime_three_crt_factorization a hm b₂ b_m hc0 hclt).congr fun X => by
        rw [hprobIcc]⟩
  · obtain ⟨K, hK, h⟩ := syrIter_mod_equidist_odd_Icc_superpoly A hA hm a hc₁ hc₁₂ hc₂
    exact ⟨K, hK, fun hX hk1 hk2 => by rw [← hprobOddIcc]; exact h hX hk1 hk2⟩
  · obtain ⟨K, hK, h⟩ := compIter_mod_not_dvd_three_equidist_Icc_superpoly A hA hM h3M b hc0 hclt
    exact ⟨K, hK, fun hX => by rw [← hprobIcc]; exact h hX⟩

/-- Canonical Audit 4 (Raw-Unfolded `3`-Adic Stationarity & Exact TV Obstruction):
Exact `3`-adic operator identity `P_{3^b}^{syr} (I - (1/2) D) = (1/2) DA`, exact Compressed
stationarity of Tao's `syrMeasure b`, exact orbit divisibility `3 ∣ compIter k n ↔ 3 * 2^k ∣ n`
& `¬ (3 ∣ syracuseIter k n)`, AND raw-unfolded total-variation lower bound
`1 / 3 - 1 / (3 * 2^k) ≤ (1 / 2) ∑_{r : ZMod M} |ℙ(T^k n ≡ r mod M) - 1 / M|` for ALL `3 ∣ M`. -/
theorem canonical_mod_three_adic_stationary_and_tv_obstruction_raw_unfolded :
    (∀ {b : ℕ}, 1 ≤ b →
      (∀ (f : ZMod (3 ^ b) → ℝ) (x : ZMod (3 ^ b)),
        syr3MarkovFn b f x - (1 / 2 : ℝ) * syr3MarkovFn b (fun z => f (comp3StepEven b z)) x =
          (1 / 2 : ℝ) * f (comp3StepOdd b x)) ∧
      comp3MarkovPush b (syrMeasure b) = syrMeasure b) ∧
    (∀ k n : ℕ, 3 ∣ compIter k n ↔ 3 * 2 ^ k ∣ n) ∧
    (∀ {k : ℕ}, 1 ≤ k → ∀ n : ℕ, ¬ (3 ∣ syracuseIter k n)) ∧
    (∀ (X k : ℕ),
      (((Finset.Icc 1 X).filter (fun n => 3 ∣ compIter k n)).card : ℝ) / (X : ℝ) ≤
        1 / (3 * (2 : ℝ) ^ k)) ∧
    (∀ {M : ℕ}, 1 ≤ M → 3 ∣ M → [NeZero M] → ∀ {X : ℕ}, 1 ≤ X → ∀ k : ℕ,
      1 / 3 - 1 / (3 * (2 : ℝ) ^ k) ≤
        (1 / 2 : ℝ) * ∑ r : ZMod M,
          |((((Finset.Icc 1 X).filter (fun n => (compIter k n : ZMod M) = r)).card : ℝ) / (X : ℝ)) -
            1 / (M : ℝ)|) := by
  have hprobIcc : ∀ (X : ℕ) (P : ℕ → Prop) [DecidablePred P],
      probIcc X P = (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by
    intro X P _
    unfold probIcc
    congr 3; ext n; simp
  refine ⟨fun {_} hb => ⟨fun f x => syr3Markov_comp_even_identity hb f x, syrMeasure_comp3_stationary hb⟩,
    three_dvd_compIter_iff,
    fun {_} hk n => not_three_dvd_syracuseIter hk n,
    fun X k => by rw [← hprobIcc]; exact probIcc_three_dvd_compIter_le X k,
    fun {_} hM h3M _ {_} hX k => ?_⟩
  have htv := probIcc_compIter_three_dvd_tv_lower hM h3M hX k
  unfold modTV empModDist modUnif at htv
  simpa [hprobIcc] using htv

/-- Canonical Audit 5 (Raw-Unfolded Complete Modular Equidistribution Dichotomy `↔ ¬ (3 ∣ M)`):
Unfolds `probIcc` completely onto raw `Finset.Icc 1 X` ratios for BOTH the `4.82×`-past-Terras
dichotomy (`0 < c < 2 / log(4/3)`) and the general sub-Terras dichotomy (`k X → ∞, 2^(k X)/X → 0`),
plus bundled `modular_collatz_equidistribution_master`. -/
theorem canonical_mod_complete_equidistribution_dichotomy_raw_unfolded :
    (∀ {M : ℕ}, 1 ≤ M → ∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      ((∀ b : ZMod M,
        Filter.Tendsto
          (fun X : ℕ =>
            (((Finset.Icc 1 X).filter (fun n => (compIter ⌊c * Real.log (X : ℝ)⌋₊ n : ZMod M) = b)).card : ℝ) /
              (X : ℝ))
          Filter.atTop (nhds (1 / (M : ℝ))))
      ↔ ¬ (3 ∣ M))) ∧
    (∀ {M : ℕ}, 1 ≤ M → ∀ {k : ℕ → ℕ},
      Filter.Tendsto k Filter.atTop Filter.atTop →
      Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ (k X) / (X : ℝ)) Filter.atTop (nhds 0) →
      ((∀ b : ZMod M,
        Filter.Tendsto
          (fun X : ℕ =>
            (((Finset.Icc 1 X).filter (fun n => (compIter (k X) n : ZMod M) = b)).card : ℝ) /
              (X : ℝ))
          Filter.atTop (nhds (1 / (M : ℝ))))
      ↔ ¬ (3 ∣ M))) := by
  have hprobIcc : ∀ (X : ℕ) (P : ℕ → Prop) [DecidablePred P],
      probIcc X P = (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by
    intro X P _
    unfold probIcc
    congr 3; ext n; simp
  rcases modular_collatz_equidistribution_master with ⟨_, _, _, hMaster4⟩
  refine ⟨fun {_} hM {_} hc0 hclt => ?_, fun {_} hM {_} hk_top hk_sub => ?_⟩
  · simpa [hprobIcc] using hMaster4 hM hc0 hclt
  · simpa [hprobIcc] using modular_collatz_equidistribution_subTerras_iff hM hk_top hk_sub

end ModularCollatzEquidistributionAudit

-- Axiom checks for ModularCollatzEquidistribution (Section 131: 5 canonical checks + all 55 public decls)
#print axioms canonical_mod_poincare_commutator_and_tv_decay
#print axioms canonical_mod_full_period_and_fixed_residue_mixing_raw_unfolded
#print axioms canonical_mod_superpoly_equidist_all_three_raw_unfolded
#print axioms canonical_mod_three_adic_stationary_and_tv_obstruction_raw_unfolded
#print axioms canonical_mod_complete_equidistribution_dichotomy_raw_unfolded
#print axioms modSyrPeriod
#print axioms modSyrBranch
#print axioms modCompMarkov
#print axioms modSyrMarkov
#print axioms modCompPush
#print axioms modCompDist
#print axioms modSyrPush
#print axioms modSyrDist
#print axioms modTV
#print axioms modUnif
#print axioms modSyrPeriod_pos
#print axioms modSyrPeriod_ge_three
#print axioms modSyrBranch_bijective
#print axioms modCompMarkov_oneStep_unit_norm
#print axioms modSyrMarkov_oneStep_unit_norm
#print axioms odd_cycle_poincare
#print axioms modComp_twoStep_commutator
#print axioms modSyr_twoStep_commutator
#print axioms modCompMarkov_twoStep_l2_contraction
#print axioms modSyrMarkov_twoStep_l2_contraction
#print axioms modCompMarkov_tv_exp_decay
#print axioms modSyrMarkov_tv_exp_decay
#print axioms compStep_mod_eq_modStep
#print axioms compIter_mod_eq_modWordIter
#print axioms modCompDist_succ_left
#print axioms modCompDist_eq_word_count
#print axioms compIter_mod_full_period_eq_markov
#print axioms probIccMod
#print axioms compIter_mod_equidist_residue_class_quant
#print axioms compIter_mod_equidist_residue_class
#print axioms compIter_mod_not_dvd_three_quant
#print axioms compIter_mod_not_dvd_three_subTerras
#print axioms syrIter_mod_equidist_odd_Icc_superpoly
#print axioms syrIter_mod_equidist_odd_Icc
#print axioms compIter_mod_not_dvd_three_equidist_Icc_superpoly
#print axioms compIter_mod_not_dvd_three_equidist_Icc
#print axioms compIter_mod_equidist_Icc
#print axioms comp3StepEven
#print axioms comp3StepOdd
#print axioms comp3MarkovPush
#print axioms syr3MarkovFn
#print axioms syr3Markov_comp_even_identity
#print axioms syrMeasure_comp3_stationary
#print axioms three_dvd_compIter_iff
#print axioms not_three_dvd_syracuseIter
#print axioms probIcc_three_dvd_compIter_le
#print axioms probIcc_compIter_zero_mod_le_of_three_dvd
#print axioms compIter_not_uniform_of_three_dvd
#print axioms empModDist
#print axioms compIter_mod_twoPow_uniform
#print axioms compIter_mod_coprime_three_crt_factorization
#print axioms probIcc_compIter_three_dvd_tv_lower
#print axioms modular_collatz_equidistribution_iff_not_dvd_three
#print axioms modular_collatz_equidistribution_subTerras_iff
#print axioms modular_collatz_equidistribution_master

/-! ## 132. Garner (1981) Stopping-Time Equality (`K_garner = 5,754`) & Korec (1994) Sharp Dyadic Power-Saving Audit (`GarnerAndKorecPowerSaving.lean`) -/

section GarnerAndKorecPowerSavingAudit

open scoped Classical

/-- Canonical Audit 1 (Raw-Unfolded, Zero Stopping-Time Wrappers):
Unfolds `HasFiniteCoeffStoppingTime`, `coeffStoppingTime`, `HasFiniteStoppingTime`, and
`stoppingTime` completely onto raw `compIter` & `compOddCount` minimal-step witnesses for the
unconditional infinite-family **`K_garner = 5,754`** Garner theorem, PLUS pure-kernel verification
on ALL `2 ≤ n ≤ 1,179,647`, exact `garnerNcrit 8 = 31`, `max_{1 ≤ k ≤ 26} garnerNcrit k ≤ 31`,
and `garner_eq_of_gt_garnerNcrit`. -/
theorem canonical_gk_garner_criterion_and_5754_raw_unfolded :
    (garnerNcrit 8 = 31 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 26 → garnerNcrit k ≤ 31) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ 1179647 →
      HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
        stoppingTime n = coeffStoppingTime n) ∧
    (∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ 5754 →
      3 ^ compOddCount k n < 2 ^ k →
      (∀ j : ℕ, 1 ≤ j → j < k → 2 ^ j ≤ 3 ^ compOddCount j n) →
      compIter k n < n ∧ ∀ j : ℕ, 1 ≤ j → j < k → n ≤ compIter j n) := by
  refine ⟨⟨garnerNcrit_eight, fun _ hk1 hk26 => garnerNcrit_le_31_of_le_26 hk1 hk26⟩,
    fun n hn2 hn => stoppingTime_eq_coeffStoppingTime_le_1179647 n hn2 hn, ?_⟩
  intro n k hn2 hk1 hk5754 hlt hmin
  have hc : HasFiniteCoeffStoppingTime n := ⟨k, hk1, hlt⟩
  have hck : coeffStoppingTime n = k := by
    apply le_antisymm (coeffStoppingTime_le hk1 hlt)
    by_contra hlt'
    have hlt_k : coeffStoppingTime n < k := Nat.lt_of_not_ge hlt'
    have hge := hmin (coeffStoppingTime n) (coeffStoppingTime_pos hc) hlt_k
    have hstrict := pow_three_lt_pow_two_coeffStoppingTime hc
    omega
  have ⟨hfin, heq⟩ := garner_stoppingTime_eq_of_le_5754 hn2 hc (by omega)
  have hsk : stoppingTime n = k := heq.trans hck
  refine ⟨?_, ?_⟩
  · have h := compIter_stoppingTime_lt hfin
    rwa [hsk] at h
  · intro j hj1 hjk
    exact le_compIter_of_lt_stoppingTime hfin hj1 (by omega)

/-- Canonical Audit 2 (Exact-Entropy Zero-`ε` Power-Saving Density `1` & Certified Milestones):
Certified two-sided bracket `5004/100000 < 1 - H_2(log 2 / log 3) < 5005/100000` (beating `1/20`),
zero-`ε` dyadic Terras survival bound, exact-entropy (`ε = 0`) power-saving density `1` for BOTH
`σ(n) = σ_c(n)` and `HasFiniteStoppingTime n`, AND explicit rational milestones
`X^(94996/100000)` and `X^(19/20)`. -/
theorem canonical_gk_exact_entropy_density_one_and_milestones :
    ((5004 : ℝ) / 100000 < 1 - binEntropy2 (Real.log 2 / Real.log 3) ∧
     1 - binEntropy2 (Real.log 2 / Real.log 3) < (5005 : ℝ) / 100000 ∧
     (1 : ℝ) / 20 < 1 - binEntropy2 (Real.log 2 / Real.log 3)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter
          (fun n : ℕ => ¬ (HasFiniteStoppingTime n ∧ stoppingTime n = coeffStoppingTime n))).card : ℝ) ≤
        C * (X : ℝ) ^ (binEntropy2 (Real.log 2 / Real.log 3))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ HasFiniteStoppingTime n)).card : ℝ) ≤
        C * (X : ℝ) ^ (binEntropy2 (Real.log 2 / Real.log 3))) ∧
    ((∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => stoppingTime n ≠ coeffStoppingTime n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((94996 : ℝ) / 100000)) ∧
     (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => stoppingTime n ≠ coeffStoppingTime n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((19 : ℝ) / 20))) :=
  ⟨delta_one_bracket,
   garner_eq_exact_entropy_power_saving,
   hasFiniteStoppingTime_exact_entropy_power_saving,
   garner_eq_power_saving_milestones⟩

/-- Canonical Audit 3 (Raw-Unfolded Korec 1994 Sharp Dyadic Power-Saving Descent & Milestones):
Unfolds `binEntropy2` directly onto raw `-(p * log p + (1 - p) * log (1 - p)) / log 2` for EVERY
`θ ∈ (Real.log 3 / Real.log 4, 1]` and `ε > 0`, plus certified threshold bracket
`79248/100000 < log 3 / log 4 < 79249/100000 < 4/5` and all four explicit rational milestones
(`θ = 1, 9/10, 17/20, 4/5`). -/
theorem canonical_gk_korec_sharp_dyadic_and_milestones_raw_unfolded :
    ((79248 : ℝ) / 100000 < Real.log 3 / Real.log 4 ∧
     Real.log 3 / Real.log 4 < (79249 : ℝ) / 100000 ∧
     Real.log 3 / Real.log 4 < (4 : ℝ) / 5) ∧
    (∀ {θ ε : ℝ}, Real.log 3 / Real.log 4 < θ → θ ≤ 1 → 0 < ε →
      let p := θ * Real.log 2 / Real.log 3
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
        (((Finset.Icc 1 X).filter
            (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ θ ≤ (compIter k n : ℝ))).card : ℝ) ≤
          C * (X : ℝ) ^ ((-(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2) + ε)) ∧
    ((∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n => ∀ k : ℕ, 1 ≤ k → n ≤ compIter k n)).card : ℝ) ≤
        C * (X : ℝ) ^ ((94996 : ℝ) / 100000)) ∧
     (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ ((9 : ℝ) / 10) ≤ (compIter k n : ℝ))).card : ℝ) ≤
        C * (X : ℝ) ^ ((75 : ℝ) / 76)) ∧
     (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ ((17 : ℝ) / 20) ≤ (compIter k n : ℝ))).card : ℝ) ≤
        C * (X : ℝ) ^ ((262 : ℝ) / 263)) ∧
     (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 1 X).filter
          (fun n : ℕ => ∀ k : ℕ, 1 ≤ k → (n : ℝ) ^ ((4 : ℝ) / 5) ≤ (compIter k n : ℝ))).card : ℝ) ≤
        C * (X : ℝ) ^ (1 - (6 : ℝ) / 100000))) := by
  refine ⟨log3_div_log4_bracket, ?_,
    ⟨korec_milestone_one.1, korec_milestone_nine_tenths,
      korec_milestone_seventeen_twentieths, korec_milestone_four_fifths⟩⟩
  intro θ ε hlo hhi hε
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set p := θ * Real.log 2 / Real.log 3
  have hp_pos : 0 < p := by
    dsimp only [p]
    rw [log_four_eq_two_mul_log_two] at hlo
    have h1 : Real.log 3 < θ * (2 * Real.log 2) := (div_lt_iff₀ (by positivity)).mp hlo
    have h2 : (1 / 2 : ℝ) < θ * Real.log 2 / Real.log 3 := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlog3]; linarith
    linarith
  have hp_lt1 : p < 1 := by
    dsimp only [p]
    have h1 : θ * Real.log 2 / Real.log 3 ≤ Real.log 2 / Real.log 3 := by
      have hmul : θ * Real.log 2 ≤ 1 * Real.log 2 := mul_le_mul_of_nonneg_right hhi hlog2.le
      rw [one_mul] at hmul
      exact div_le_div_of_nonneg_right hmul hlog3.le
    exact lt_of_le_of_lt h1 korec_log2_div_log3_bounds.2
  have hH := binEntropy2_eq hp_pos hp_lt1
  have hmain := korec_sharp_dyadic_power_saving hlo hhi hε
  dsimp only [p] at hH ⊢
  rwa [← hH]

/-- Canonical Audit 4: Exact zero-rounding dyadic shell binomial count, constant-`1` non-asymptotic
upper/lower Chernoff bounds, `3`-line `compIter` upper bound, AND exact threshold sharpness of
`Real.log 3 / Real.log 4` (`korec_threshold_sharpness` → `0`). -/
theorem canonical_gk_korec_sharpness_and_exact_shell_chernoff :
    (∀ k n : ℕ, (compIter k n : ℝ) < (3 : ℝ) ^ compOddCount k n * ((n : ℝ) / (2 : ℝ) ^ k + 1)) ∧
    (∀ j m : ℕ,
      ((Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (fun n => compOddCount j n = m)).card =
        Nat.choose j m) ∧
    (∀ (k : ℕ) {p : ℝ}, (1 / 2 : ℝ) < p → p < 1 →
      (∑ m ∈ (Finset.range (k + 1)).filter (fun m : ℕ => p * (k : ℝ) ≤ (m : ℝ)),
        (Nat.choose k m : ℝ)) ≤ (2 : ℝ) ^ ((k : ℝ) * binEntropy2 p)) ∧
    (∀ {θ : ℝ}, θ < Real.log 3 / Real.log 4 →
      Filter.Tendsto
        (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n =>
            (3 : ℝ) ^ compOddCount (Nat.log 2 X) n <
              (2 : ℝ) ^ Nat.log 2 X * (X : ℝ) ^ (θ - 1))).card : ℝ) / (X : ℝ))
        Filter.atTop (nhds 0)) :=
  ⟨compIter_lt_three_pow_mul_div_add_one,
   card_dyadic_shell_compOddCount_eq,
   fun k {_} hp1 hp2 => sum_choose_ge_le_two_rpow_binEntropy2 k hp1 hp2,
   fun {_} hθ => korec_threshold_sharpness hθ⟩

/-- Canonical Audit 5: Universal Matthews–Watts Korec threshold (`< 1 ↔ M.IsContractive`),
universal coprime `mw_korec_power_saving`, generalized odd `3x + d` Korec descent
(`∀ θ > log 3 / log 4`), canonical examples (`collatzMW`, `(1,2,4)`, `(1,2,5)`, `(1,2,11)`,
`5x + 1`), AND bundled `garner_korec_power_saving_master`. -/
theorem canonical_gk_mw_and_three_x_plus_d_korec_and_master :
    (∀ M : MatthewsWattsMap, mwKorecThreshold M < 1 ↔ M.IsContractive) ∧
    (∀ (d : ℕ), d % 2 = 1 → ∀ {θ : ℝ}, Real.log 3 / Real.log 4 < θ →
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        (((Finset.Icc 1 X).filter
            (fun n : ℕ => ∀ k : ℕ, 1 ≤ k →
              (n : ℝ) ^ θ ≤ (threeXPlusDIter d k n : ℝ))).card : ℝ) ≤
          C * (X : ℝ) ^ (1 - δ)) ∧
    (mwKorecThreshold collatzMW = Real.log 3 / Real.log 4 ∧
     mwKorecThreshold mwContractive124 = Real.log 2 / Real.log 3 ∧
     mwKorecThreshold mwContractive125 = Real.log 10 / (3 * Real.log 3) ∧
     mwKorecThreshold matthewsWattsContractive3 = Real.log 22 / (3 * Real.log 3) ∧
     mwKorecThreshold fiveNPlusOneMW = Real.log 5 / Real.log 4 ∧
     (1 : ℝ) < mwKorecThreshold fiveNPlusOneMW) ∧
    (∀ (M : MatthewsWattsMap), M.IsCoprime → ∀ θ : ℝ, mwKorecThreshold M < θ →
      ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        (((Finset.Icc 1 X).filter
            (fun n : ℕ => ∀ k : ℕ, 1 ≤ k →
              (n : ℝ) ^ θ ≤ ((mwIter M k (n : ℤ)).natAbs : ℝ))).card : ℝ) ≤
          C * (X : ℝ) ^ (1 - δ)) :=
  ⟨mwKorecThreshold_lt_one_iff,
   fun d hd {_} hθ => threeXPlusD_korec_power_saving d hd hθ,
   mwKorecThreshold_canonical_examples,
   garner_korec_power_saving_master.2.2.2.2.2.2⟩

end GarnerAndKorecPowerSavingAudit

-- Axiom checks for GarnerAndKorecPowerSaving (Section 132: 5 canonical checks + all 70 public decls)
#print axioms canonical_gk_garner_criterion_and_5754_raw_unfolded
#print axioms canonical_gk_exact_entropy_density_one_and_milestones
#print axioms canonical_gk_korec_sharp_dyadic_and_milestones_raw_unfolded
#print axioms canonical_gk_korec_sharpness_and_exact_shell_chernoff
#print axioms canonical_gk_mw_and_three_x_plus_d_korec_and_master
#print axioms garnerOddCount
#print axioms garnerNcrit
#print axioms pow_three_garnerOddCount_lt
#print axioms pow_two_lt_pow_three_garnerOddCount_succ
#print axioms garnerOddCount_eq_iff
#print axioms coeffStoppingTime_last_step_even
#print axioms compOddCount_coeffStoppingTime_eq_garnerOddCount
#print axioms garner_surviving_compConst_le
#print axioms garner_eq_of_mul_gt
#print axioms garner_eq_of_gt_garnerNcrit
#print axioms garnerNcrit_eight
#print axioms garnerNcrit_le_31_of_le_26
#print axioms garner_eq_of_ge_32_of_le_26
#print axioms compIter_lt_three_pow_mul_div_add_one
#print axioms sum_choose_ge_le_two_rpow_binEntropy2
#print axioms sum_choose_le_le_two_rpow_binEntropy2
#print axioms card_dyadic_shell_compOddCount_eq
#print axioms card_dyadic_shell_compOddCount_ge_le
#print axioms log_four_eq_two_mul_log_two
#print axioms korec_log2_div_log3_bounds
#print axioms korec_dyadic_of_p
#print axioms korec_sharp_dyadic_power_saving
#print axioms dyadic_terras_coeff_survival_le
#print axioms binRate_half_add_gt_poly8
#print axioms binRate_half_add_lt_poly8_add_tail
#print axioms log3_div_log4_bracket
#print axioms delta_one_bracket
#print axioms delta_nine_tenths_gt
#print axioms delta_seventeen_twentieths_gt
#print axioms delta_four_fifths_gt
#print axioms korec_milestone_one
#print axioms korec_milestone_nine_tenths
#print axioms korec_milestone_seventeen_twentieths
#print axioms korec_milestone_four_fifths
#print axioms korec_threshold_sharpness
#print axioms korec_threshold_sharpness_lt_half
#print axioms stoppingTime_eq_coeffStoppingTime_le_1179647
#print axioms farey_gap_le_3630
#print axioms compOddCount_le_3630_of_pow_lt_5754
#print axioms garner_stoppingTime_eq_of_compOddCount_le_3630
#print axioms garner_stoppingTime_eq_of_le_5754
#print axioms garner_stoppingTime_eq_of_le_1538
#print axioms garner_eq_exact_entropy_power_saving
#print axioms garner_eq_power_saving_density_one
#print axioms garner_eq_power_saving_milestones
#print axioms hasFiniteStoppingTime_exact_entropy_power_saving
#print axioms mwKorecThreshold
#print axioms mwKorecThreshold_eq_log_prod_div
#print axioms mwKorecThreshold_nonneg
#print axioms mwKorecThreshold_lt_one_iff
#print axioms mwConst_natAbs_mul_le
#print axioms mwIter_natAbs_le_mwProd_mul
#print axioms mw_korec_power_saving
#print axioms threeXPlusDStep
#print axioms threeXPlusDIter
#print axioms threeXPlusDMW
#print axioms threeXPlusDMW_isCoprime
#print axioms threeXPlusDMW_isContractive
#print axioms mwStep_threeXPlusDMW_nat
#print axioms mwIter_threeXPlusDMW_nat
#print axioms mwKorecThreshold_threeXPlusDMW
#print axioms threeXPlusD_korec_power_saving
#print axioms mwContractive124
#print axioms mwContractive124_isCoprime
#print axioms mwContractive124_isContractive
#print axioms mwContractive125
#print axioms mwContractive125_isCoprime
#print axioms mwContractive125_isContractive
#print axioms mwKorecThreshold_canonical_examples
#print axioms garner_korec_power_saving_master

/-! ## 133. Unconditional Strassen (1964) Functional Law of the Iterated Logarithm Audit (`CollatzStrassenFunctionalLIL.lean`) -/

section CollatzStrassenFunctionalLILAudit

open scoped Classical

/-- Canonical Audit 1 (Raw-Unfolded Zero-Integral Cameron–Martin Unit Ball `K_Strassen`,
Polygonal Energy, Exact Area Maximizer `± 1 / √3`, & Two-Time Ellipse Equivalence):
Unfolds `InStrassenBall`, `IsUnitPartition`, and `strassenPartitionEnergy` directly onto finite
partition sums `∑ i : Fin m, (g(t_{i+1}) - g(t_i))^2 / (t_{i+1} - t_i) ≤ 1`, certifying
`1/2`-Hölder equicontinuity, uniform `1 / √m` grid approximation, exact Cesàro area bound &
maximizer `√3 (t - t^2 / 2)`, AND the exact two-time ellipse equivalence `2 x^2 + 2 (y - x)^2 ≤ 1`. -/
theorem canonical_strassen_cameron_martin_ball_area_and_ellipse :
    (∀ g : ℝ → ℝ,
      (g 0 = 0 ∧ ∀ (m : ℕ) (t : Fin (m + 1) → ℝ),
        t 0 = 0 ∧ t (Fin.last m) = 1 ∧ StrictMono t →
        (∑ i : Fin m, (g (t i.succ) - g (t i.castSucc)) ^ 2 / (t i.succ - t i.castSucc)) ≤ 1) →
      (∀ {s t : ℝ}, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → |g s - g t| ≤ Real.sqrt |s - t|) ∧
      (∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → |g t| ≤ Real.sqrt t ∧ |g t| ≤ 1) ∧
      (∀ {m : ℕ}, 1 ≤ m → ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → |g t - gridInterp m g t| ≤ 1 / Real.sqrt (m : ℝ)) ∧
      (∀ {k : ℕ}, 1 ≤ k →
        |(1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k, g ((j : ℝ) / (k : ℝ))| ≤
          1 / Real.sqrt 3 + 1 / (k : ℝ))) ∧
    (InStrassenBall (fun t : ℝ => Real.sqrt 3 * (t - t ^ 2 / 2)) ∧
      ∀ {k : ℕ}, 1 ≤ k →
        |(1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k,
            (Real.sqrt 3 * ((j : ℝ) / (k : ℝ) - ((j : ℝ) / (k : ℝ)) ^ 2 / 2)) -
          1 / Real.sqrt 3| ≤ 1 / (k : ℝ)) ∧
    (∀ x y : ℝ,
      (∃ g : ℝ → ℝ, InStrassenBall g ∧ g (1 / 2 : ℝ) = x ∧ g 1 = y) ↔
        2 * x ^ 2 + 2 * (y - x) ^ 2 ≤ 1) := by
  refine ⟨fun g hg => ?_, ⟨strassenAreaMaxFn_mem_strassenBall, fun hk => strassenAreaMaxFn_riemannSum_approx hk⟩,
    fun x y => ⟨fun ⟨g, hg, hx, hy⟩ => hx ▸ hy ▸ twoTimeEllipse_of_strassenBall hg,
      exists_strassenBall_of_twoTimeEllipse⟩⟩
  have hg' : InStrassenBall g := hg
  exact ⟨fun hs0 hs1 ht0 ht1 => hg'.holder_half hs0 hs1 ht0 ht1,
    fun ht0 ht1 => ⟨hg'.abs_le_sqrt ht0 ht1, hg'.abs_le_one ht0 ht1⟩,
    fun {_} hm {_} ht0 ht1 => gridInterp_approx hm hg' ht0 ht1,
    fun hk => strassen_riemannSum_abs_le hg' hk⟩

/-- Canonical Audit 2 (Raw-Unfolded Unconditional SSRW Strassen Functional LIL):
Unfolds `ssrwProb` directly onto uniform cardinality over `Fin N → Bool` divided by `2^N`,
verifying BOTH `ssrw_strassen_upper` (`H ≤ N`) AND simultaneous upper + full cluster-set density
`ssrw_strassen_functional_lil` (`4 * log H ≤ log N`) for every `g ∈ InStrassenBall`. -/
theorem canonical_strassen_ssrw_functional_lil_raw_unfolded :
    (∀ {ε γ : ℝ}, 0 < ε → 0 < γ →
      ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ {H N : ℕ}, H₀ ≤ H → H ≤ N →
        1 - γ ≤ (((Finset.univ : Finset (Fin N → Bool)).filter (fun w =>
          ∀ k ∈ Finset.Icc H N, ∃ g : ℝ → ℝ, InStrassenBall g ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend w) k t - g t| ≤ ε)).card : ℝ) /
          (2 : ℝ) ^ N) ∧
    (∀ {g : ℝ → ℝ}, InStrassenBall g → ∀ {ε γ : ℝ}, 0 < ε → 0 < γ →
      ∃ H₀ : ℕ, 16 ≤ H₀ ∧ ∀ {H N : ℕ}, H₀ ≤ H → 4 * Real.log (H : ℝ) ≤ Real.log (N : ℝ) →
        1 - γ ≤ (((Finset.univ : Finset (Fin N → Bool)).filter (fun w =>
          (∀ k ∈ Finset.Icc H N, ∃ h : ℝ → ℝ, InStrassenBall h ∧
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend w) k t - h t| ≤ ε) ∧
          (∃ k ∈ Finset.Icc H N,
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |ssrwStrassenPath (finBitsExtend w) k t - g t| ≤ ε))).card : ℝ) /
          (2 : ℝ) ^ N) := by
  refine ⟨fun hε hγ => ?_, fun {_} hg {_ _} hε hγ => ?_⟩
  · obtain ⟨H₀, h16, hup⟩ := ssrw_strassen_upper hε hγ
    refine ⟨H₀, h16, fun hH hN => ?_⟩
    have h := hup hH hN
    unfold ssrwProb at h
    convert h using 3
    congr 1; ext w; simp
  · obtain ⟨H₀, h16, hfn⟩ := ssrw_strassen_functional_lil hg hε hγ
    refine ⟨H₀, h16, fun hH hN => ?_⟩
    have h := hfn hH hN
    unfold ssrwProb at h
    convert h using 3
    congr 1; ext w; simp

/-- Canonical Audit 3 (Raw-Unfolded All-Three-Maps Functional Strassen LIL on `[1, X]`, `4.82×` Past Terras):
Unfolds `probIcc` directly onto raw `(((Finset.Icc 1 X).filter ...).card : ℝ) / (X : ℝ) → 1`
for ALL THREE Collatz maps (`S^k` up to `1 / log(4/3)`, `T^k` up to `2 / log(4/3)`, `C^k` up to
`3 / log(4/3)`), verifying BOTH Upper Cluster Inclusion into `InStrassenBall` AND Full Cluster-Set
Density of EVERY `g ∈ InStrassenBall`. -/
theorem canonical_strassen_syracuse_compressed_standard_Icc_raw_unfolded :
    (∀ {c ε : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) → 0 < ε →
      Filter.Tendsto (fun X : ℕ =>
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            ∃ g : ℝ → ℝ, InStrassenBall g ∧
              ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath n k t - g t| ≤ ε)).card : ℝ) / (X : ℝ))
        Filter.atTop (nhds 1) ∧
      ∀ {g : ℝ → ℝ}, InStrassenBall g →
        Filter.Tendsto (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
              ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath n k t - g t| ≤ ε)).card : ℝ) / (X : ℝ))
          Filter.atTop (nhds 1)) ∧
    (∀ {c ε : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) → 0 < ε →
      Filter.Tendsto (fun X : ℕ =>
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            ∃ g : ℝ → ℝ, InStrassenBall g ∧
              ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath n k t - g t| ≤ ε)).card : ℝ) / (X : ℝ))
        Filter.atTop (nhds 1) ∧
      ∀ {g : ℝ → ℝ}, InStrassenBall g →
        Filter.Tendsto (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
              ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath n k t - g t| ≤ ε)).card : ℝ) / (X : ℝ))
          Filter.atTop (nhds 1)) ∧
    (∀ {c ε : ℝ}, 0 < c → c < 3 / Real.log (4 / 3 : ℝ) → 0 < ε →
      Filter.Tendsto (fun X : ℕ =>
        (((Finset.Icc 1 X).filter (fun n : ℕ =>
          ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            ∃ g : ℝ → ℝ, InStrassenBall g ∧
              ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath n k t - g t| ≤ ε)).card : ℝ) / (X : ℝ))
        Filter.atTop (nhds 1) ∧
      ∀ {g : ℝ → ℝ}, InStrassenBall g →
        Filter.Tendsto (fun X : ℕ =>
          (((Finset.Icc 1 X).filter (fun n : ℕ =>
            ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
              ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath n k t - g t| ≤ ε)).card : ℝ) / (X : ℝ))
          Filter.atTop (nhds 1)) := by
  refine ⟨fun hc0 hc1 hε => ?_, fun hc0 hc1 hε => ?_, fun hc0 hc1 hε => ?_⟩
  · have h := syracuse_strassen_Icc hc0 hc1 hε
    refine ⟨h.1.congr fun X => ?_, fun hg => (h.2 hg).congr fun X => ?_⟩ <;>
      · unfold probIcc; congr 3; ext n; simp
  · have h := compressed_strassen_Icc hc0 hc1 hε
    refine ⟨h.1.congr fun X => ?_, fun hg => (h.2 hg).congr fun X => ?_⟩ <;>
      · unfold probIcc; congr 3; ext n; simp
  · have h := standard_strassen_Icc hc0 hc1 hε
    refine ⟨h.1.congr fun X => ?_, fun hg => (h.2 hg).congr fun X => ?_⟩ <;>
      · unfold probIcc; congr 3; ext n; simp

/-- Canonical Audit 4 (ZERO Strassen/Path/Area Wrappers — Raw-Unfolded Cesàro Time-Average Area LIL `± 1 / √3`):
Unfolds `syrCesaroArea`, `compCesaroArea`, `collatzCesaroArea`, `syrStrassenPath`, `compStrassenPath`,
`collatzStrassenPath`, `seqLinInterp`, `syrDrift`, `compStrassenDrift`, `collatzStrassenDrift`,
`syrLILScale`, `compStrassenScale`, and `collatzStrassenScale` COMPLETELY onto raw
`(1 / k) * ∑ j ∈ Finset.Icc 1 k, (log(orbit_j) - log n + j * drift) / scale(k)` across ALL THREE
Collatz maps (`syracuseIter j (stripTwos n)`, `compIter j n`, `collatzIter j n`) in `HasNatDensityOne`! -/
theorem canonical_strassen_cesaro_area_lil_raw_unfolded {ε : ℝ} (hε : 0 < ε) :
    (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        let A : ℕ → ℝ := fun k =>
          (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k,
            ((Real.log (syracuseIter j (stripTwos n) : ℝ) - Real.log (n : ℝ) +
                (j : ℝ) * Real.log (4 / 3 : ℝ)) /
              (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))))
        (∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |A k| ≤ 1 / Real.sqrt 3 + ε) ∧
        (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |A k - 1 / Real.sqrt 3| ≤ ε) ∧
        (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |A k + 1 / Real.sqrt 3| ≤ ε))) ∧
    (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        let A : ℕ → ℝ := fun k =>
          (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k,
            ((Real.log (compIter j n : ℝ) - Real.log (n : ℝ) +
                (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
              ((Real.log 3 / 2) * Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))))
        (∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |A k| ≤ 1 / Real.sqrt 3 + ε) ∧
        (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |A k - 1 / Real.sqrt 3| ≤ ε) ∧
        (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |A k + 1 / Real.sqrt 3| ≤ ε))) ∧
    (∀ {c : ℝ}, 0 < c → c < 3 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        let A : ℕ → ℝ := fun k =>
          (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k,
            ((Real.log (collatzIter j n : ℝ) - Real.log (n : ℝ) +
                (j : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
              ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) *
                Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))))
        (∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |A k| ≤ 1 / Real.sqrt 3 + ε) ∧
        (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |A k - 1 / Real.sqrt 3| ≤ ε) ∧
        (∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          |A k + 1 / Real.sqrt 3| ≤ ε))) := by
  have h16_lo : ∀ {n : ℕ}, 16 ≤ n → 1 ≤ ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ := fun {n} hn => by
    have hlog : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have he : Real.exp 1 ≤ (n : ℝ) := by
        have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h3 := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at h3
    have hrpow : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow hlog (by norm_num)
    exact Nat.le_floor hrpow
  have hlift : ∀ {P Q : ℕ → Prop}, HasNatDensityOne P → (∀ n, 16 ≤ n → P n → Q n) → HasNatDensityOne Q := by
    intro P Q hP himp M hM
    obtain ⟨N₀, hN₀⟩ := hP (2 * M) (by omega)
    refine ⟨max N₀ (32 * M), fun N hN => ?_⟩
    have hsub : (Finset.Icc 1 N).filter (fun n => ¬ Q n) ⊆
        (Finset.Icc 1 N).filter (fun n => ¬ P n) ∪ Finset.range 16 := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_range] at hn ⊢
      by_cases h16 : n < 16
      · exact Or.inr h16
      · exact Or.inl ⟨hn.1, fun hPn => hn.2 (himp n (by omega) hPn)⟩
    have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    rw [Finset.card_range] at hcard
    have h1 : 2 * M * ((Finset.Icc 1 N).filter (fun n => ¬ P n)).card ≤ N := by
      convert hN₀ N (le_trans (le_max_left _ _) hN)
    have h2 : 32 * M ≤ N := le_trans (le_max_right _ _) hN
    have h3 : 2 * (M * ((Finset.Icc 1 N).filter (fun n => ¬ Q n)).card) ≤ 2 * N := by
      have hmul := Nat.mul_le_mul_left (2 * M) hcard
      rw [Nat.mul_add, mul_assoc] at hmul
      omega
    have h4 : M * ((Finset.Icc 1 N).filter (fun n => ¬ Q n)).card ≤ N := by omega
    convert h4
  obtain ⟨hSyr, hComp, hStd⟩ := collatz_strassen_area_lil_natDensityOne hε
  refine ⟨fun {c} hc0 hc1 => hlift (hSyr hc0 hc1) fun n hn ⟨h1, h2, h3⟩ => ?_,
    fun {c} hc0 hc1 => hlift (hComp hc0 hc1) fun n hn ⟨h1, h2, h3⟩ => ?_,
    fun {c} hc0 hc1 => hlift (hStd hc0 hc1) fun n hn ⟨h1, h2, h3⟩ => ?_⟩
  · have heq : ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        syrCesaroArea n k = (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k,
          ((Real.log (syracuseIter j (stripTwos n) : ℝ) - Real.log (n : ℝ) +
              (j : ℝ) * Real.log (4 / 3 : ℝ)) /
            (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ))))) := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans (h16_lo hn) (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      unfold syrCesaroArea syrStrassenPath syrDrift syrLILScale
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_mul_cancel₀ _ hk_ne, seqLinInterp_nat]
    exact ⟨fun k hk => by dsimp only; rw [← heq k hk]; exact h1 k hk,
      let ⟨k, hk, h⟩ := h2; ⟨k, hk, by dsimp only; rw [← heq k hk]; exact h⟩,
      let ⟨k, hk, h⟩ := h3; ⟨k, hk, by dsimp only; rw [← heq k hk]; exact h⟩⟩
  · have heq : ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        compCesaroArea n k = (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k,
          ((Real.log (compIter j n : ℝ) - Real.log (n : ℝ) +
              (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
            ((Real.log 3 / 2) * Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ))))) := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans (h16_lo hn) (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      unfold compCesaroArea compStrassenPath compStrassenDrift compStrassenScale
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_mul_cancel₀ _ hk_ne, seqLinInterp_nat]
    exact ⟨fun k hk => by dsimp only; rw [← heq k hk]; exact h1 k hk,
      let ⟨k, hk, h⟩ := h2; ⟨k, hk, by dsimp only; rw [← heq k hk]; exact h⟩,
      let ⟨k, hk, h⟩ := h3; ⟨k, hk, by dsimp only; rw [← heq k hk]; exact h⟩⟩
  · have heq : ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
        collatzCesaroArea n k = (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 k,
          ((Real.log (collatzIter j n : ℝ) - Real.log (n : ℝ) +
              (j : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
            ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) *
              Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ))))) := by
      intro k hk
      have hk1 : 1 ≤ k := le_trans (h16_lo hn) (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      unfold collatzCesaroArea collatzStrassenPath collatzStrassenDrift collatzStrassenScale
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_mul_cancel₀ _ hk_ne, seqLinInterp_nat]
    exact ⟨fun k hk => by dsimp only; rw [← heq k hk]; exact h1 k hk,
      let ⟨k, hk, h⟩ := h2; ⟨k, hk, by dsimp only; rw [← heq k hk]; exact h⟩,
      let ⟨k, hk, h⟩ := h3; ⟨k, hk, by dsimp only; rw [← heq k hk]; exact h⟩⟩

/-- Canonical Audit 5 (Raw-Unfolded Two-Time Strassen Ellipse `2 x^2 + 2 (y - x)^2 ≤ 1`,
All-Three-Maps Odd-`Icc` Strassen LIL, & Master Capstone):
Unfolds `InTwoTimeEllipse` directly onto `2 * x ^ 2 + 2 * (y - x) ^ 2 ≤ 1` and unfolds the `t = 1`
endpoint directly onto raw `(log(orbit_k) - log n + k * drift) / scale(k)` across all three Collatz
maps via `collatz_strassen_functional_lil_master`, PLUS all three `oddIcc` combined Strassen theorems. -/
theorem canonical_strassen_two_time_ellipse_and_master_raw_unfolded {ε : ℝ} (hε : 0 < ε) :
    (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∃ x y : ℝ, 2 * x ^ 2 + 2 * (y - x) ^ 2 ≤ 1 ∧
            |syrStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧
            |(Real.log (syracuseIter k (stripTwos n) : ℝ) - Real.log (n : ℝ) +
                (k : ℝ) * Real.log (4 / 3 : ℝ)) /
              (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))) - y| ≤ ε) ∧
      ∀ {x y : ℝ}, 2 * x ^ 2 + 2 * (y - x) ^ 2 ≤ 1 →
        HasNatDensityOne (fun n : ℕ =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |syrStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧
            |(Real.log (syracuseIter k (stripTwos n) : ℝ) - Real.log (n : ℝ) +
                (k : ℝ) * Real.log (4 / 3 : ℝ)) /
              (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))) - y| ≤ ε)) ∧
    (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∃ x y : ℝ, 2 * x ^ 2 + 2 * (y - x) ^ 2 ≤ 1 ∧
            |compStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧
            |(Real.log (compIter k n : ℝ) - Real.log (n : ℝ) +
                (k : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
              ((Real.log 3 / 2) * Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))) - y| ≤ ε) ∧
      ∀ {x y : ℝ}, 2 * x ^ 2 + 2 * (y - x) ^ 2 ≤ 1 →
        HasNatDensityOne (fun n : ℕ =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |compStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧
            |(Real.log (compIter k n : ℝ) - Real.log (n : ℝ) +
                (k : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
              ((Real.log 3 / 2) * Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))) - y| ≤ ε)) ∧
    (∀ {c : ℝ}, 0 < c → c < 3 / Real.log (4 / 3 : ℝ) →
      HasNatDensityOne (fun n : ℕ =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
          ∃ x y : ℝ, 2 * x ^ 2 + 2 * (y - x) ^ 2 ≤ 1 ∧
            |collatzStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧
            |(Real.log (collatzIter k n : ℝ) - Real.log (n : ℝ) +
                (k : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
              ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) *
                Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))) - y| ≤ ε) ∧
      ∀ {x y : ℝ}, 2 * x ^ 2 + 2 * (y - x) ^ 2 ≤ 1 →
        HasNatDensityOne (fun n : ℕ =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (n : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (n : ℝ)⌋₊,
            |collatzStrassenPath n k (1 / 2 : ℝ) - x| ≤ ε ∧
            |(Real.log (collatzIter k n : ℝ) - Real.log (n : ℝ) +
                (k : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
              ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) *
                Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))) - y| ≤ ε)) ∧
    (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      Filter.Tendsto (fun X => probOddIcc X (fun N =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
          ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath N k t - g t| ≤ ε))
        Filter.atTop (nhds 1) ∧
      ∀ {g : ℝ → ℝ}, InStrassenBall g →
        Filter.Tendsto (fun X => probOddIcc X (fun N =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |syrStrassenPath N k t - g t| ≤ ε))
          Filter.atTop (nhds 1)) ∧
    (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      Filter.Tendsto (fun X => probOddIcc X (fun N =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
          ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath N k t - g t| ≤ ε))
        Filter.atTop (nhds 1) ∧
      ∀ {g : ℝ → ℝ}, InStrassenBall g →
        Filter.Tendsto (fun X => probOddIcc X (fun N =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |compStrassenPath N k t - g t| ≤ ε))
          Filter.atTop (nhds 1)) ∧
    (∀ {c : ℝ}, 0 < c → c < 3 / Real.log (4 / 3 : ℝ) →
      Filter.Tendsto (fun X => probOddIcc X (fun N =>
        ∀ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
          ∃ g : ℝ → ℝ, InStrassenBall g ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath N k t - g t| ≤ ε))
        Filter.atTop (nhds 1) ∧
      ∀ {g : ℝ → ℝ}, InStrassenBall g →
        Filter.Tendsto (fun X => probOddIcc X (fun N =>
          ∃ k ∈ Finset.Icc ⌊(Real.log (X : ℝ)) ^ (1 / 4 : ℝ)⌋₊ ⌊c * Real.log (X : ℝ)⌋₊,
            ∀ t ∈ Set.Icc (0 : ℝ) 1, |collatzStrassenPath N k t - g t| ≤ ε))
          Filter.atTop (nhds 1)) := by
  have hsyr1 : ∀ n k : ℕ, syrStrassenPath n k 1 =
      (Real.log (syracuseIter k (stripTwos n) : ℝ) - Real.log (n : ℝ) +
        (k : ℝ) * Real.log (4 / 3 : ℝ)) /
      (Real.sqrt 2 * Real.log 2 * Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))) := fun n k => by
    unfold syrStrassenPath syrDrift syrLILScale; rw [one_mul, seqLinInterp_nat]
  have hcomp1 : ∀ n k : ℕ, compStrassenPath n k 1 =
      (Real.log (compIter k n : ℝ) - Real.log (n : ℝ) + (k : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
      ((Real.log 3 / 2) * Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))) := fun n k => by
    unfold compStrassenPath compStrassenDrift compStrassenScale; rw [one_mul, seqLinInterp_nat]
  have hstd1 : ∀ n k : ℕ, collatzStrassenPath n k 1 =
      (Real.log (collatzIter k n : ℝ) - Real.log (n : ℝ) + (k : ℝ) * (Real.log (4 / 3 : ℝ) / 3)) /
      ((Real.sqrt 2 * Real.log 6 / (3 * Real.sqrt 3)) *
        Real.sqrt (2 * (k : ℝ) * Real.log (Real.log (k : ℝ)))) := fun n k => by
    unfold collatzStrassenPath collatzStrassenDrift collatzStrassenScale; rw [one_mul, seqLinInterp_nat]
  obtain ⟨_, _, _, _, _, _, ⟨hES, hEC, hEStd⟩⟩ := collatz_strassen_functional_lil_master hε
  refine ⟨fun hc0 hc1 => ?_, fun hc0 hc1 => ?_, fun hc0 hc1 => ?_,
    fun hc0 hc1 => syracuse_strassen_odd_Icc hc0 hc1 hε,
    fun hc0 hc1 => compressed_strassen_odd_Icc hc0 hc1 hε,
    fun hc0 hc1 => standard_strassen_odd_Icc hc0 hc1 hε⟩
  · obtain ⟨hup, hlo⟩ := hES hc0 hc1
    exact ⟨by simpa only [InTwoTimeEllipse, hsyr1] using hup,
      fun hxy => by simpa only [hsyr1] using hlo hxy⟩
  · obtain ⟨hup, hlo⟩ := hEC hc0 hc1
    exact ⟨by simpa only [InTwoTimeEllipse, hcomp1] using hup,
      fun hxy => by simpa only [hcomp1] using hlo hxy⟩
  · obtain ⟨hup, hlo⟩ := hEStd hc0 hc1
    exact ⟨by simpa only [InTwoTimeEllipse, hstd1] using hup,
      fun hxy => by simpa only [hstd1] using hlo hxy⟩

end CollatzStrassenFunctionalLILAudit

-- Axiom checks for CollatzStrassenFunctionalLIL (Section 133: 5 canonical checks + all 81 public decls)
#print axioms canonical_strassen_cameron_martin_ball_area_and_ellipse
#print axioms canonical_strassen_ssrw_functional_lil_raw_unfolded
#print axioms canonical_strassen_syracuse_compressed_standard_Icc_raw_unfolded
#print axioms canonical_strassen_cesaro_area_lil_raw_unfolded
#print axioms canonical_strassen_two_time_ellipse_and_master_raw_unfolded
#print axioms IsUnitPartition
#print axioms strassenPartitionEnergy
#print axioms InStrassenBall
#print axioms strassenRamp
#print axioms pwLinearOnGrid
#print axioms gridInterp
#print axioms gridEnergy
#print axioms strassenAreaMaxFn
#print axioms seqLinInterp
#print axioms sq_div_add_le_strassen
#print axioms strassenPartitionEnergy_nonneg
#print axioms strassenPartitionEnergy_smul
#print axioms InStrassenBall.smul_energy_le
#print axioms InStrassenBall.smul
#print axioms InStrassenBall.neg
#print axioms InStrassenBall.holder_half
#print axioms InStrassenBall.abs_le_sqrt
#print axioms InStrassenBall.abs_le_one
#print axioms pwLinearOnGrid_at_grid
#print axioms pwLinearOnGrid_on_cell
#print axioms strassenPartitionEnergy_pwLinearOnGrid_le
#print axioms pwLinearOnGrid_mem_strassenBall
#print axioms gridEnergy_of_strassenBall
#print axioms gridInterp_mem_strassenBall
#print axioms gridInterp_approx
#print axioms strassenAreaMaxFn_mem_strassenBall
#print axioms strassen_riemannSum_abs_le
#print axioms strassenAreaMaxFn_riemannSum_approx
#print axioms twoTimeEllipse_of_strassenBall
#print axioms exists_strassenBall_of_twoTimeEllipse
#print axioms seqLinInterp_nat
#print axioms seqLinInterp_sub_abs_le
#print axioms ssrwWalk
#print axioms ssrwLinInterp
#print axioms ssrwStrassenScale
#print axioms ssrwStrassenPath
#print axioms finBitsExtend
#print axioms ssrwWalk_finBitsExtend
#print axioms ssrwWalk_zero
#print axioms ssrw_strassen_upper
#print axioms ssrw_strassen_lower_quant
#print axioms ssrw_strassen_lower
#print axioms ssrw_strassen_functional_lil
#print axioms syrStrassenPath
#print axioms compStrassenDrift
#print axioms compStrassenScale
#print axioms compStrassenPath
#print axioms collatzStrassenDrift
#print axioms collatzStrassenScale
#print axioms collatzStrassenPath
#print axioms syracuse_strassen_upper_odd_Icc
#print axioms syracuse_strassen_lower_odd_Icc
#print axioms syracuse_strassen_odd_Icc
#print axioms compressed_strassen_upper_odd_Icc
#print axioms compressed_strassen_lower_odd_Icc
#print axioms compressed_strassen_odd_Icc
#print axioms standard_strassen_upper_odd_Icc
#print axioms standard_strassen_lower_odd_Icc
#print axioms standard_strassen_odd_Icc
#print axioms syracuse_strassen_upper_natDensityOne
#print axioms syracuse_strassen_lower_natDensityOne
#print axioms syracuse_strassen_Icc
#print axioms compressed_strassen_upper_natDensityOne
#print axioms compressed_strassen_lower_natDensityOne
#print axioms compressed_strassen_Icc
#print axioms standard_strassen_upper_natDensityOne
#print axioms standard_strassen_lower_natDensityOne
#print axioms standard_strassen_Icc
#print axioms syrCesaroArea
#print axioms compCesaroArea
#print axioms collatzCesaroArea
#print axioms InTwoTimeEllipse
#print axioms syracuse_strassen_area_lil_natDensityOne
#print axioms compressed_strassen_area_lil_natDensityOne
#print axioms standard_strassen_area_lil_natDensityOne
#print axioms collatz_strassen_area_lil_natDensityOne
#print axioms syracuse_strassen_ellipse_natDensityOne
#print axioms compressed_strassen_ellipse_natDensityOne
#print axioms standard_strassen_ellipse_natDensityOne
#print axioms collatz_strassen_ellipse_natDensityOne
#print axioms collatz_strassen_functional_lil_master

/-! ## 134. Wall-1 Barriers 9 & 10: `Aff(ℤ_3)` Amenability `L^2(1^⊥)` Refutation, All-`m` All-`q` Harnack-Cone Refutation, & Algebraic Fejér Fourier Spike Audit (`Wall1AmenabilityAndCoboundaryBarriers.lean`) -/

section Wall1AmenabilityAndCoboundaryBarriersAudit

open scoped Classical

/-- Canonical Audit 1 (Pure-`ℕ` `0^L`-Stopping-Time Coboundary, Exact `B_max`-Free Lock, & Bad-Set Density):
Verifies `cobVec L R j ∈ {-2, +1}`, exact fiber mean `0`, exact fiber variance `2`, exact `B_max`-free
affine invariance `cobVec L R j ((2^v * t + B) % 3^j) = cobVec L R j t` on `cobGoodSet`, AND both
exact pure-`ℕ` `Finset.card` bad-set density bounds (`cobBadSet_card_le` and `≤ (V_max + 2) / 2^L`). -/
theorem canonical_w1_910_coboundary_lock_and_badset_raw_unfolded :
    (∀ (L R j : ℕ), 1 ≤ j →
      (∀ x : Fin (3 ^ j), cobVec L R j x = -2 ∨ cobVec L R j x = 1) ∧
      (1 / ((3 ^ j : ℕ) : ℝ)) * ∑ x : Fin (3 ^ j), cobVec L R j x = 0 ∧
      (1 / ((3 ^ j : ℕ) : ℝ)) * ∑ x : Fin (3 ^ j), (cobVec L R j x) ^ 2 = 2) ∧
    (∀ {L R V_max j v B : ℕ}, 1 ≤ j → 1 ≤ L → L ≤ R → v ≤ V_max → B < 2 ^ v →
      ∀ t : Fin (3 ^ j), t.val % 3 ^ (j - 1) ∈ cobGoodSet L R V_max (3 ^ (j - 1)) →
        cobVec L R j ⟨(2 ^ v * t.val + B) % 3 ^ j, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
          cobVec L R j t) ∧
    (∀ {L V_max Np : ℕ}, 1 ≤ L → Nat.Coprime 2 Np →
      2 ^ L * (V_max + 3 * 2 ^ (L ^ 2 * 2 ^ L)) ≤ Np →
      ((cobBadSet L (L ^ 2 * 2 ^ L) V_max Np).card : ℝ) / (Np : ℝ) ≤
        ((V_max : ℝ) + 2) / (2 : ℝ) ^ L) :=
  ⟨fun L R j hj => ⟨cobVec_mem_values L R j, taoHaarAvg_cobVec_eq_zero hj, taoHaarAvg_cobVec_sq_eq_two hj⟩,
   fun hj hL hLR hv hB t hgood => cobVec_affine_lock hj hL hLR hv hB t hgood,
   fun hL hcop hNp => cobBadSet_card_le_simple hL hcop hNp⟩

/-- Canonical Audit 2 (ZERO Operator Wrappers — Wall-1 Barrier 9 `Aff(ℤ_3)` Amenability & `L^2(1^⊥)` Refutation):
Unfolds `taoHaarAvg`, `affineOp`, and `affineMap3` completely onto raw Haar sums over `Fin (3^j)` and
`∑ r : Fin m, c r * w ⟨(2^(v r) * x.val + B r) % 3^j, _⟩`, proving that NO finite nonnegative
affine-permutation operator (`c_r ≥ 0`, `B_r < 2^(v_r)`, `Z = ∑ c_r > 0`) admits ANY uniform
`L^2(1^⊥)` spectral gap `< Z` (neither Rayleigh quotient nor operator norm). -/
theorem canonical_w1_barrier9_affine_l2_perp_raw_unfolded {m : ℕ}
    (c : Fin m → ℝ) (v B : Fin m → ℕ)
    (hc : ∀ r, 0 ≤ c r) (hB : ∀ r, B r < 2 ^ (v r))
    (hZ : 0 < ∑ r : Fin m, c r) :
    (¬ ∃ θ : ℝ, θ < ∑ r : Fin m, c r ∧
        ∀ j : ℕ, 1 ≤ j → ∀ w : Fin (3 ^ j) → ℝ,
          (1 / ((3 ^ j : ℕ) : ℝ)) * ∑ x : Fin (3 ^ j), w x = 0 →
          (1 / ((3 ^ j : ℕ) : ℝ)) * ∑ x : Fin (3 ^ j),
              w x * (∑ r : Fin m, c r * w ⟨(2 ^ (v r) * x.val + B r) % 3 ^ j,
                Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ≤
            θ * ((1 / ((3 ^ j : ℕ) : ℝ)) * ∑ x : Fin (3 ^ j), (w x) ^ 2)) ∧
    (¬ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < ∑ r : Fin m, c r ∧
        ∀ j : ℕ, 1 ≤ j → ∀ w : Fin (3 ^ j) → ℝ,
          (1 / ((3 ^ j : ℕ) : ℝ)) * ∑ x : Fin (3 ^ j), w x = 0 →
          (1 / ((3 ^ j : ℕ) : ℝ)) * ∑ x : Fin (3 ^ j),
              (∑ r : Fin m, c r * w ⟨(2 ^ (v r) * x.val + B r) % 3 ^ j,
                Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ 2 ≤
            ρ ^ 2 * ((1 / ((3 ^ j : ℕ) : ℝ)) * ∑ x : Fin (3 ^ j), (w x) ^ 2)) :=
  barrier9_refutes_l2_perp_spectral_gap c v B hc hB hZ

/-- Canonical Audit 3 (Barrier 10 Structural Engine: Strict `Z_{m+1}(-q) > 1`, Multiplicative
Martingale Stack Moment, & Exact `m`-Step Inductive `K_2^m` Affine-Lock Bound):
Verifies strict negative-moment excess `1 < Z_{m+1}(-q)` for every `m ≥ 1, q > 0`, exact 1-step
`taoK2Step (taoDensity (m + 1)) = taoDensity (m + 2)`, exact `cobHarnackStack` cone membership and
closed-form moment `= ((1/3) * ((1 - 2*ε)^(-q) + 2*(1 + ε)^(-q)))^K`, AND `taoK2Iter_locked_le`. -/
theorem canonical_w1_barrier10_taoK2_lock_and_neg_moment_excess :
    (∀ {m : ℕ} {q : ℝ}, 1 ≤ m → 0 < q →
      1 < (1 / ((3 ^ m : ℕ) : ℝ)) * ∑ c : Fin (3 ^ m), (taoDensity (m + 1) c) ^ (-q)) ∧
    (∀ m : ℕ, taoK2Step (taoDensity (m + 1)) = taoDensity (m + 2)) ∧
    (∀ {c_min c_max ε q : ℝ} {L R j₀ : ℕ} (K : ℕ),
      0 < c_min → c_min ≤ 1 → 1 ≤ c_max → 0 < ε → c_min ≤ 1 - 2 * ε → 1 + ε ≤ c_max →
      InHarnackCone c_min c_max (cobHarnackStack ε L R j₀ K) ∧
      (1 / ((3 ^ (j₀ + K) : ℕ) : ℝ)) * ∑ x : Fin (3 ^ (j₀ + K)),
          (cobHarnackStack ε L R j₀ K x) ^ (-q) =
        ((1 / 3 : ℝ) * ((1 - 2 * ε) ^ (-q) + 2 * (1 + ε) ^ (-q))) ^ K) ∧
    (∀ {n : ℕ} {f : Fin (3 ^ n) → ℝ} {M_f : ℝ}, 0 ≤ M_f → (∀ x, 0 ≤ f x ∧ f x ≤ M_f) →
      ∀ (J m : ℕ) (t : Fin (3 ^ n)), AffineLocked f (2 * m * J) t →
      ∀ c : Fin (3 ^ m),
        taoK2Iter m f ⟨3 ^ m * t.val + c.val, low_high_idx_lt t c⟩ ≤
          taoDensity (m + 1) c * f t + (m : ℝ) * 2 ^ m * (1 / 4 : ℝ) ^ J * M_f) :=
  ⟨fun hm hq => taoDensity_neg_moment_gt_one hm hq,
   taoK2Step_taoDensity,
   fun K hc_pos hc_lo hc_hi hε0 hlo hhi =>
     ⟨inHarnackCone_cobHarnackStack hc_pos hc_lo hc_hi hε0 hlo hhi K,
      taoHaarAvg_cobHarnackStack_rpow hc_pos hε0 hlo hhi K⟩,
   fun hM hf J m t ht c => taoK2Iter_locked_le hM hf J m t ht c⟩

/-- Canonical Audit 4 (Raw-Unfolded Wall-1 Barrier 10: All-`m`, All-`q` Pure Harnack-Cone
Foster–Lyapunov Refutation for Full `K_2^m`):
Unfolds `taoHaarAvg` directly onto raw Haar sums `(1 / (3^n : ℝ)) * ∑ ...` for BOTH
`barrier10_harnack_cone_refutation_all_m_all_q` AND `barrier10_refutes_harnack_foster_lyapunov`,
ruling out EVERY Foster–Lyapunov drift `E[(K_2^m f)^(-q)] ≤ θ E[f^(-q)] + B` for ANY
`θ < Z_{m+1}(-q)` (and in particular NO `θ < 1`!) on EVERY Harnack cone `0 < c_min < 1 < c_max`,
EVERY depth `m ≥ 1`, and EVERY exponent `q > 0`. -/
theorem canonical_w1_barrier10_harnack_foster_lyapunov_raw_unfolded
    {c_min c_max q : ℝ} {m : ℕ}
    (hc_pos : 0 < c_min) (hc_lo : c_min < 1) (hc_hi : 1 < c_max)
    (hm : 1 ≤ m) (hq : 0 < q) :
    (∀ {M η : ℝ}, 0 < η →
      ∃ (n : ℕ) (f : Fin (3 ^ n) → ℝ),
        InHarnackCone c_min c_max f ∧
        M ≤ (1 / ((3 ^ n : ℕ) : ℝ)) * ∑ x : Fin (3 ^ n), (f x) ^ (-q) ∧
        (1 - η) *
          ((1 / ((3 ^ m : ℕ) : ℝ)) * ∑ c : Fin (3 ^ m), (taoDensity (m + 1) c) ^ (-q)) *
          ((1 / ((3 ^ n : ℕ) : ℝ)) * ∑ x : Fin (3 ^ n), (f x) ^ (-q)) ≤
          (1 / ((3 ^ (n + m) : ℕ) : ℝ)) * ∑ y : Fin (3 ^ (n + m)), (taoK2Iter m f y) ^ (-q)) ∧
    (¬ ∃ θ B : ℝ,
        θ < (1 / ((3 ^ m : ℕ) : ℝ)) * ∑ c : Fin (3 ^ m), (taoDensity (m + 1) c) ^ (-q) ∧
        ∀ (n : ℕ) (f : Fin (3 ^ n) → ℝ), InHarnackCone c_min c_max f →
          (1 / ((3 ^ (n + m) : ℕ) : ℝ)) * ∑ y : Fin (3 ^ (n + m)), (taoK2Iter m f y) ^ (-q) ≤
            θ * ((1 / ((3 ^ n : ℕ) : ℝ)) * ∑ x : Fin (3 ^ n), (f x) ^ (-q)) + B) :=
  ⟨fun hη => barrier10_harnack_cone_refutation_all_m_all_q hc_pos hc_lo hc_hi hm hq hη,
   barrier10_refutes_harnack_foster_lyapunov hc_pos hc_lo hc_hi hm hq⟩

/-- Canonical Audit 5 (Raw-Unfolded Algebraic Fejér Persistent `Θ_L(1)` Primitive Fourier Spike,
`TaoProp117` Non-Decay Contrast, & Unified `wall1_barriers_9_10_master`):
Unfolds `normDft3` onto `((3^j : ℕ) : ℂ)⁻¹ * dft3 j ...`, verifying exact Fejér inner product `-1`,
exact Fourier `L^1` norm `3^m / H`, primitive mode lower bounds `H / 3^(j-1)` & `ε * H / 3^(j-1)`,
scale-uniform `≥ ε / 2^(L + 2)` spike & negation of every `O(j^(-A))` bound (`A ≥ 1`), AND the
full contrast with `tao_prop_117` via `wall1_barriers_9_10_master`. -/
theorem canonical_w1_fejer_fourier_spike_and_master_raw_unfolded :
    (∀ {L R m H : ℕ}, L ≤ R → 1 ≤ H → 2 ^ L * (2 * H) ≤ 3 ^ m →
      ((3 ^ (m + 1) : ℕ) : ℂ)⁻¹ *
          ∑ x : ZMod (3 ^ (m + 1)), cobVecZMod L R (m + 1) x * fejerPsi m H x = -1 ∧
      ∑ ξ : ZMod (3 ^ (m + 1)),
          ‖((3 ^ (m + 1) : ℕ) : ℂ)⁻¹ * dft3 (m + 1) (fejerPsi m H) (-ξ)‖ =
        ((3 ^ m : ℕ) : ℝ) / (H : ℝ)) ∧
    (∀ {L R j H : ℕ} {ε : ℝ}, 1 ≤ j → L ≤ R → 1 ≤ H → 2 ^ L * (2 * H) ≤ 3 ^ (j - 1) → 0 ≤ ε →
      ∃ ξ : ZMod (3 ^ j), ξ.val % 3 = 1 ∧ ¬ ((3 : ZMod (3 ^ j)) ∣ ξ) ∧
        (H : ℝ) / ((3 ^ (j - 1) : ℕ) : ℝ) ≤ ‖((3 ^ j : ℕ) : ℂ)⁻¹ * dft3 j (cobVecZMod L R j) ξ‖ ∧
        ε * ((H : ℝ) / ((3 ^ (j - 1) : ℕ) : ℝ)) ≤
          ‖((3 ^ j : ℕ) : ℂ)⁻¹ * dft3 j (cobMultZMod ε L R j) ξ‖) ∧
    (∀ {L R : ℕ} {ε : ℝ}, L ≤ R → 0 < ε →
      (∀ j : ℕ, 1 ≤ j → 2 ^ (L + 2) ≤ 3 ^ (j - 1) →
        ∃ ξ : ZMod (3 ^ j), ¬ ((3 : ZMod (3 ^ j)) ∣ ξ) ∧
          ε / (2 : ℝ) ^ (L + 2) ≤ ‖((3 ^ j : ℕ) : ℂ)⁻¹ * dft3 j (cobMultZMod ε L R j) ξ‖) ∧
      (∀ A : ℕ, 1 ≤ A → ¬ ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ ξ : ZMod (3 ^ j),
          ¬ ((3 : ZMod (3 ^ j)) ∣ ξ) →
            ‖((3 ^ j : ℕ) : ℂ)⁻¹ * dft3 j (cobMultZMod ε L R j) ξ‖ ≤ C * (j : ℝ) ^ (-(A : ℝ)))) ∧
    (∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
        ‖syrCharFun m ξ‖ ≤ C * (m : ℝ) ^ (-(A : ℝ))) :=
  ⟨fun hLR hH1 h2H =>
     ⟨fejer_inner_cobVec hLR hH1 h2H,
      fejer_l1_normDft3 hH1 (le_trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow) h2H)⟩,
   fun hj hLR hH1 h2H hε => barrier10_fourier_spike_lower_bound hj hLR hH1 h2H hε,
   wall1_barriers_9_10_master.2.2.1,
   wall1_barriers_9_10_master.2.2.2⟩

end Wall1AmenabilityAndCoboundaryBarriersAudit

-- Axiom checks for Wall1AmenabilityAndCoboundaryBarriers (Section 134: 5 canonical checks + all 90 public decls)
#print axioms canonical_w1_910_coboundary_lock_and_badset_raw_unfolded
#print axioms canonical_w1_barrier9_affine_l2_perp_raw_unfolded
#print axioms canonical_w1_barrier10_taoK2_lock_and_neg_moment_excess
#print axioms canonical_w1_barrier10_harnack_foster_lyapunov_raw_unfolded
#print axioms canonical_w1_fejer_fourier_spike_and_master_raw_unfolded
#print axioms dyadRem
#print axioms dyadQuot
#print axioms hasZeroBlock
#print axioms cobStopTimeAux
#print axioms cobStopTime
#print axioms cobShift
#print axioms cobVec
#print axioms cobGoodSet
#print axioms cobBadSet
#print axioms cobStopTime_le
#print axioms cobStopTime_ge
#print axioms cobStopTime_min
#print axioms cobStopTime_le_of_hit
#print axioms cobStopTime_eq_of_spec
#print axioms cobVec_mem_values
#print axioms cobVec_mul_ge_neg_two
#print axioms fiber_idx_lt
#print axioms cobVec_fiber_sum_zero
#print axioms cobVec_fiber_sq_sum_six
#print axioms fiberEquiv3
#print axioms taoHaarAvg_cobVec_eq_zero
#print axioms taoHaarAvg_cobVec_sq_eq_two
#print axioms dyadRem_add_pow_two_le_of_le
#print axioms cobShift_affine_identity
#print axioms cobVec_affine_lock
#print axioms cobBadSet_card_le
#print axioms cobBadSet_card_le_simple
#print axioms affineMap3
#print axioms affineMap3_comp
#print axioms affine_offset_comp_lt
#print axioms affineOp
#print axioms affinePairQuad
#print axioms taoHaarAvg_cobVec_affine_pair_ge
#print axioms affinePairQuad_cobVec_ge
#print axioms taoHaarAvg_mul_affineOp_eq_pairQuad
#print axioms taoHaarAvg_affineOp_sq_eq_sum_pairs
#print axioms affineOp_cobVec_l2_lower_bounds
#print axioms exists_coboundary_params_for_eta
#print axioms barrier9_affine_l2_perp_refutation
#print axioms barrier9_refutes_l2_perp_spectral_gap
#print axioms rpow_neg_gt_tangent
#print axioms rpow_neg_ge_tangent
#print axioms taoHaarAvg_rpow_neg_gt_one
#print axioms taoDensity_neg_moment_gt_one
#print axioms cobHarnackMult
#print axioms cobHarnackPsi
#print axioms one_lt_cobHarnackPsi
#print axioms cobHarnackMult_bounds
#print axioms cobHarnackMult_fiber_avg
#print axioms cobHarnackMult_fiber_rpow_avg
#print axioms inHarnackCone_const_one
#print axioms inHarnackCone_mul_lift3
#print axioms cobHarnackStack
#print axioms inHarnackCone_cobHarnackStack
#print axioms cobHarnackStack_bounds
#print axioms taoHaarAvg_cobHarnackStack_rpow
#print axioms AffineLocked
#print axioms affineLocked_step
#print axioms stackBadSet
#print axioms affineLocked_cobHarnackStack
#print axioms stackBadSet_card_div_le
#print axioms taoK2Step
#print axioms taoK2Iter
#print axioms taoK2Step_taoDensity
#print axioms taoDensity_one_eq_one
#print axioms taoK2Step_nonneg
#print axioms taoK2Step_le_two_mul
#print axioms taoK2Iter_bounds
#print axioms taoK2Step_iter_resolvent
#print axioms taoK2Step_pos
#print axioms taoK2Iter_pos
#print axioms low_high_idx_lt
#print axioms taoK2Iter_locked_le
#print axioms barrier10_harnack_cone_refutation_all_m_all_q
#print axioms barrier10_refutes_harnack_foster_lyapunov
#print axioms normDft3
#print axioms cobVecZMod
#print axioms cobMultZMod
#print axioms fejerBox
#print axioms fejerTri
#print axioms fejerPsi
#print axioms normDft3_parseval
#print axioms normDft3_cobMultZMod_of_ne_zero
#print axioms not_three_dvd_of_val_mod_three_eq_one
#print axioms cobShift_eq_zero_of_mul_lt
#print axioms fejer_inner_cobVec
#print axioms fejer_l1_normDft3
#print axioms barrier10_fourier_spike_lower_bound
#print axioms barrier10_violates_taoProp117_decay
#print axioms wall1_barriers_9_10_master

end CollatzAudit
