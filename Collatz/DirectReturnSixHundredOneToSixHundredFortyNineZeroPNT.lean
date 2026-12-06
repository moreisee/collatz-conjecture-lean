module

public import Collatz.DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT
public import Collatz.DirectReturnSixHundredTwentySevenToSixHundredFortyNinePartTwoZeroPNT
public import Collatz.SixHundredThirtyNinePlusShardOneZeroPNT
public import Collatz.SixHundredThirtyNinePlusShardTwoZeroPNT
public import Collatz.SixHundredThirtyNinePlusShardThreeZeroPNT
public import Collatz.SixHundredThirtyNinePlusShardFourZeroPNT

/-!
# Complete `[601..649]x ± 1` (`1 ≤ C.K ≤ 250`) Direct-Return Closure (`50/50` Sign-Cases, ZERO PNT)

Closes ALL `25` odd multipliers (`50` sign-cases) across `[601..649]x ± 1` for `1 ≤ C.K ≤ 250`,
including the `B = 221,336` `639x + 1` valley (`k ∈ {122, 244}`), with ZERO cycles (not even `{1}`)!
-/

@[expose] public section

namespace DirectReturnSixHundredOneToSixHundredFortyNineZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT
open UnboundedSixtySixToSeventyAndParametricFamiliesZeroPNT
open DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT
open DirectReturnSixHundredTwentySevenToSixHundredFortyNinePartTwoZeroPNT
open SixHundredThirtyNinePlusShardOneZeroPNT
open SixHundredThirtyNinePlusShardTwoZeroPNT
open SixHundredThirtyNinePlusShardThreeZeroPNT
open SixHundredThirtyNinePlusShardFourZeroPNT

private lemma chkCand639_all_110668 : ∀ i : ℕ, i < 110668 → chkCand639 i = true := by
  intro i hi
  by_cases h1 : i < 28672
  · exact shard1_all_ok i (Nat.zero_le i) h1
  by_cases h2 : i < 57344
  · exact shard2_all_ok i (by omega) h2
  by_cases h3 : i < 86016
  · exact shard3_all_ok i (by omega) h3
  exact shard4_all_ok i (by omega) (by omega)

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `639x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredThirtyNine_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 639 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 639 b m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  rcases hb with rfl | rfl
  · have hsyr : ∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 639 1 k → False := by
      intro k hk1 hk250 c
      by_cases hk1_eq : k = 1
      · subst hk1_eq
        exact param_k1_dyadic_empty (r := 9) (by decide) (Or.inl rfl) (by decide) (by decide) c
      · by_cases h122 : k = 122
        · exact sixHundredThirtyNine_plus_k122_244_empty chkCand639_all_110668 k (Or.inl h122) c
        · by_cases h244 : k = 244
          · exact sixHundredThirtyNine_plus_k122_244_empty chkCand639_all_110668 k (Or.inr h244) c
          · exact sixHundredThirtyNine_plus_ne_122_244_le_250_empty k (by omega) hk250 h122 h244 c
    refine ⟨hsyr, ?_⟩
    intro m C hK1 hK250
    obtain ⟨K_min, _, hKm1, _, _, hdvd, _, c, _⟩ :=
      axbMCycle_to_syrOddCycleAny_minOrbit (by decide) (by decide) (Or.inl rfl) C
    exact hsyr K_min hKm1 (le_trans (Nat.le_of_dvd (by omega) hdvd) hK250) c
  · exact sixHundredThirtyNine_x_minus_one_le_250_empty

/-- **Complete `[601..649]x ± 1` (`1 ≤ C.K ≤ 250`) Master Exclusion Theorem (`50/50` Sign-Cases, ZERO PNT)**:
Every odd multiplier `a ∈ [601..649]` and sign `b ∈ {±1}` has ZERO `SyrOddCycleAny` and ZERO `AxbMCycle`
for ALL `1 ≤ C.K ≤ 250` (not even `{1}`)! -/
theorem sixHundredOne_to_sixHundredFortyNine_le_250_empty :
    ∀ a : ℕ, 601 ≤ a → a ≤ 649 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny a b k → False) ∧
      (∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  intro a ha_lo ha_hi ha_odd b hb
  by_cases h601 : a = 601
  · subst h601; exact sixHundredOne_x_pm_one_le_250_empty b hb
  by_cases h603 : a = 603
  · subst h603; exact sixHundredThree_x_pm_one_le_250_empty b hb
  by_cases h605 : a = 605
  · subst h605; exact sixHundredFive_x_pm_one_le_250_empty b hb
  by_cases h607 : a = 607
  · subst h607; exact sixHundredSeven_x_pm_one_le_250_empty b hb
  by_cases h609 : a = 609
  · subst h609; exact sixHundredNine_x_pm_one_le_250_empty b hb
  by_cases h611 : a = 611
  · subst h611; exact sixHundredEleven_x_pm_one_le_250_empty b hb
  by_cases h613 : a = 613
  · subst h613; exact sixHundredThirteen_x_pm_one_le_250_empty b hb
  by_cases h615 : a = 615
  · subst h615; exact sixHundredFifteen_x_pm_one_le_250_empty b hb
  by_cases h617 : a = 617
  · subst h617; exact sixHundredSeventeen_x_pm_one_le_250_empty b hb
  by_cases h619 : a = 619
  · subst h619; exact sixHundredNineteen_x_pm_one_le_250_empty b hb
  by_cases h621 : a = 621
  · subst h621; exact sixHundredTwentyOne_x_pm_one_le_250_empty b hb
  by_cases h623 : a = 623
  · subst h623; exact sixHundredTwentyThree_x_pm_one_le_250_empty b hb
  by_cases h625 : a = 625
  · subst h625; exact sixHundredTwentyFive_x_pm_one_le_250_empty b hb
  by_cases h627 : a = 627
  · subst h627; exact sixHundredTwentySeven_x_pm_one_le_250_empty b hb
  by_cases h629 : a = 629
  · subst h629; exact sixHundredTwentyNine_x_pm_one_le_250_empty b hb
  by_cases h631 : a = 631
  · subst h631; exact sixHundredThirtyOne_x_pm_one_le_250_empty b hb
  by_cases h633 : a = 633
  · subst h633; exact sixHundredThirtyThree_x_pm_one_le_250_empty b hb
  by_cases h635 : a = 635
  · subst h635; exact sixHundredThirtyFive_x_pm_one_le_250_empty b hb
  by_cases h637 : a = 637
  · subst h637; exact sixHundredThirtySeven_x_pm_one_le_250_empty b hb
  by_cases h639 : a = 639
  · subst h639; exact sixHundredThirtyNine_x_pm_one_le_250_empty b hb
  by_cases h641 : a = 641
  · subst h641; exact sixHundredFortyOne_x_pm_one_le_250_empty b hb
  by_cases h643 : a = 643
  · subst h643; exact sixHundredFortyThree_x_pm_one_le_250_empty b hb
  by_cases h645 : a = 645
  · subst h645; exact sixHundredFortyFive_x_pm_one_le_250_empty b hb
  by_cases h647 : a = 647
  · subst h647; exact sixHundredFortySeven_x_pm_one_le_250_empty b hb
  by_cases h649 : a = 649
  · subst h649; exact sixHundredFortyNine_x_pm_one_le_250_empty b hb
  omega

end DirectReturnSixHundredOneToSixHundredFortyNineZeroPNT

end
