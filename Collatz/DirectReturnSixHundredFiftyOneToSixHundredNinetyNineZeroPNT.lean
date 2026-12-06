module

public import Collatz.DirectReturnSixHundredFiftyOneToSixHundredSeventyFiveZeroPNT

/-!
# Complete `[651..699]x ± 1` (`1 ≤ C.K ≤ 250`) Direct-Return Closure (`50/50` Sign-Cases -> Closing `[21..699]`, `ZERO` PNT)

Closes ALL remaining `24/24` sign-cases across `[677..699]x ± 1` (`B_max = 777` at `693x - 1`, ZERO valleys!)
and unifies all `50/50` sign-cases across `[651..699]x ± 1 (1 ≤ C.K ≤ 250)` in `sixHundredFiftyOne_to_sixHundredNinetyNine_le_250_empty`!
-/

@[expose] public section

namespace DirectReturnSixHundredFiftyOneToSixHundredNinetyNineZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT (SyrOddCycleAny)
open DirectReturnSixHundredFiftyOneToSixHundredSeventyFiveZeroPNT

/-! ### §1. Complete `[677..699]x ± 1` (`24/24` Sign-Cases, `1 ≤ C.K ≤ 250`) -/

private lemma bmin_677p_ok : bminScan 677 true 44 false = true := by decide
private def chk_677p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 44 then checkTrunc1 677 true x₀ else true
private lemma chk_677p_all_ok : allTree chk_677p 5 0 = true := by decide
private lemma empty_677p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 677 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 677) (b := 1) (B := 44) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_677p_ok chk_677p_all_ok c

private lemma bmin_677m_ok : bminScan 677 false 80 false = true := by decide
private def chk_677m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 80 then checkTrunc1 677 false x₀ else true
private lemma chk_677m_s0 : allTree chk_677m 5 0 = true := by decide
private lemma chk_677m_s1 : allTree chk_677m 5 32 = true := by decide
private lemma chk_677m_all_ok : allTree chk_677m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_677m_s0 chk_677m_s1
  exact q_5_0
private lemma empty_677m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 677 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 677) (b := (-1)) (B := 80) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_677m_ok chk_677m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `677x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredSeventySeven_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 677 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 677 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 677) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_677p_k2_to_250; exact empty_677m_k2_to_250)

private lemma bmin_679p_ok : bminScan 679 true 16 false = true := by decide
private def chk_679p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 16 then checkTrunc1 679 true x₀ else true
private lemma chk_679p_all_ok : allTree chk_679p 3 0 = true := by decide
private lemma empty_679p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 679 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 679) (b := 1) (B := 16) (dOdd := 3) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_679p_ok chk_679p_all_ok c

private lemma bmin_679m_ok : bminScan 679 false 220 false = true := by decide
private def chk_679m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 220 then checkTrunc1 679 false x₀ else true
private lemma chk_679m_s0 : allTree chk_679m 5 0 = true := by decide
private lemma chk_679m_s1 : allTree chk_679m 5 32 = true := by decide
private lemma chk_679m_s2 : allTree chk_679m 5 64 = true := by decide
private lemma chk_679m_s3 : allTree chk_679m 5 96 = true := by decide
private lemma chk_679m_all_ok : allTree chk_679m 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_679m_s0 chk_679m_s1
  have q_5_2 := allTree_succ_intro chk_679m_s2 chk_679m_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_679m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 679 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 679) (b := (-1)) (B := 220) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_679m_ok chk_679m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `679x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredSeventyNine_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 679 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 679 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 679) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_679p_k2_to_250; exact empty_679m_k2_to_250)

private lemma bmin_681p_ok : bminScan 681 true 182 false = true := by decide
private def chk_681p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 182 then checkTrunc1 681 true x₀ else true
private lemma chk_681p_s0 : allTree chk_681p 5 0 = true := by decide
private lemma chk_681p_s1 : allTree chk_681p 5 32 = true := by decide
private lemma chk_681p_s2 : allTree chk_681p 5 64 = true := by decide
private lemma chk_681p_s3 : allTree chk_681p 5 96 = true := by decide
private lemma chk_681p_all_ok : allTree chk_681p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_681p_s0 chk_681p_s1
  have q_5_2 := allTree_succ_intro chk_681p_s2 chk_681p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_681p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 681 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 681) (b := 1) (B := 182) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_681p_ok chk_681p_all_ok c

private lemma bmin_681m_ok : bminScan 681 false 323 false = true := by decide
private def chk_681m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 323 then checkTrunc1 681 false x₀ else true
private lemma chk_681m_s0 : allTree chk_681m 5 0 = true := by decide
private lemma chk_681m_s1 : allTree chk_681m 5 32 = true := by decide
private lemma chk_681m_s2 : allTree chk_681m 5 64 = true := by decide
private lemma chk_681m_s3 : allTree chk_681m 5 96 = true := by decide
private lemma chk_681m_s4 : allTree chk_681m 5 128 = true := by decide
private lemma chk_681m_s5 : allTree chk_681m 5 160 = true := by decide
private lemma chk_681m_s6 : allTree chk_681m 5 192 = true := by decide
private lemma chk_681m_s7 : allTree chk_681m 5 224 = true := by decide
private lemma chk_681m_all_ok : allTree chk_681m 8 0 = true := by
  have q_5_0 := allTree_succ_intro chk_681m_s0 chk_681m_s1
  have q_5_2 := allTree_succ_intro chk_681m_s2 chk_681m_s3
  have q_5_4 := allTree_succ_intro chk_681m_s4 chk_681m_s5
  have q_5_6 := allTree_succ_intro chk_681m_s6 chk_681m_s7
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  exact q_7_0
private lemma empty_681m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 681 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 681) (b := (-1)) (B := 323) (dOdd := 8) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_681m_ok chk_681m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `681x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredEightyOne_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 681 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 681 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 681) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_681p_k2_to_250; exact empty_681m_k2_to_250)

private lemma bmin_683p_ok : bminScan 683 true 45 false = true := by decide
private def chk_683p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 45 then checkTrunc1 683 true x₀ else true
private lemma chk_683p_all_ok : allTree chk_683p 5 0 = true := by decide
private lemma empty_683p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 683 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 683) (b := 1) (B := 45) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_683p_ok chk_683p_all_ok c

private lemma bmin_683m_ok : bminScan 683 false 185 false = true := by decide
private def chk_683m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 185 then checkTrunc1 683 false x₀ else true
private lemma chk_683m_s0 : allTree chk_683m 5 0 = true := by decide
private lemma chk_683m_s1 : allTree chk_683m 5 32 = true := by decide
private lemma chk_683m_s2 : allTree chk_683m 5 64 = true := by decide
private lemma chk_683m_s3 : allTree chk_683m 5 96 = true := by decide
private lemma chk_683m_all_ok : allTree chk_683m 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_683m_s0 chk_683m_s1
  have q_5_2 := allTree_succ_intro chk_683m_s2 chk_683m_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_683m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 683 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 683) (b := (-1)) (B := 185) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_683m_ok chk_683m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `683x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredEightyThree_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 683 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 683 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 683) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_683p_k2_to_250; exact empty_683m_k2_to_250)

private lemma bmin_685p_ok : bminScan 685 true 53 false = true := by decide
private def chk_685p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 53 then checkTrunc1 685 true x₀ else true
private lemma chk_685p_all_ok : allTree chk_685p 5 0 = true := by decide
private lemma empty_685p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 685 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 685) (b := 1) (B := 53) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_685p_ok chk_685p_all_ok c

private lemma bmin_685m_ok : bminScan 685 false 46 false = true := by decide
private def chk_685m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 46 then checkTrunc1 685 false x₀ else true
private lemma chk_685m_all_ok : allTree chk_685m 5 0 = true := by decide
private lemma empty_685m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 685 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 685) (b := (-1)) (B := 46) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_685m_ok chk_685m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `685x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredEightyFive_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 685 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 685 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 685) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_685p_k2_to_250; exact empty_685m_k2_to_250)

private lemma bmin_687p_ok : bminScan 687 true 28 false = true := by decide
private def chk_687p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 28 then checkTrunc1 687 true x₀ else true
private lemma chk_687p_all_ok : allTree chk_687p 4 0 = true := by decide
private lemma empty_687p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 687 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 687) (b := 1) (B := 28) (dOdd := 4) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_687p_ok chk_687p_all_ok c

private lemma bmin_687m_ok : bminScan 687 false 36 false = true := by decide
private def chk_687m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 36 then checkTrunc1 687 false x₀ else true
private lemma chk_687m_all_ok : allTree chk_687m 5 0 = true := by decide
private lemma empty_687m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 687 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 687) (b := (-1)) (B := 36) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_687m_ok chk_687m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `687x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredEightySeven_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 687 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 687 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 687) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_687p_k2_to_250; exact empty_687m_k2_to_250)

private lemma bmin_689p_ok : bminScan 689 true 10 false = true := by decide
private def chk_689p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 10 then checkTrunc1 689 true x₀ else true
private lemma chk_689p_all_ok : allTree chk_689p 3 0 = true := by decide
private lemma empty_689p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 689 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 689) (b := 1) (B := 10) (dOdd := 3) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_689p_ok chk_689p_all_ok c

private lemma bmin_689m_ok : bminScan 689 false 6 false = true := by decide
private def chk_689m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 6 then checkTrunc1 689 false x₀ else true
private lemma chk_689m_all_ok : allTree chk_689m 2 0 = true := by decide
private lemma empty_689m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 689 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 689) (b := (-1)) (B := 6) (dOdd := 2) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_689m_ok chk_689m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `689x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredEightyNine_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 689 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 689 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 689) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_689p_k2_to_250; exact empty_689m_k2_to_250)

private lemma bmin_691p_ok : bminScan 691 true 129 false = true := by decide
private def chk_691p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 129 then checkTrunc1 691 true x₀ else true
private lemma chk_691p_s0 : allTree chk_691p 5 0 = true := by decide
private lemma chk_691p_s1 : allTree chk_691p 5 32 = true := by decide
private lemma chk_691p_s2 : allTree chk_691p 5 64 = true := by decide
private lemma chk_691p_s3 : allTree chk_691p 5 96 = true := by decide
private lemma chk_691p_all_ok : allTree chk_691p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_691p_s0 chk_691p_s1
  have q_5_2 := allTree_succ_intro chk_691p_s2 chk_691p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_691p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 691 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 691) (b := 1) (B := 129) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_691p_ok chk_691p_all_ok c

private lemma bmin_691m_ok : bminScan 691 false 20 false = true := by decide
private def chk_691m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 20 then checkTrunc1 691 false x₀ else true
private lemma chk_691m_all_ok : allTree chk_691m 4 0 = true := by decide
private lemma empty_691m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 691 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 691) (b := (-1)) (B := 20) (dOdd := 4) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_691m_ok chk_691m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `691x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredNinetyOne_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 691 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 691 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 691) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_691p_k2_to_250; exact empty_691m_k2_to_250)

private lemma bmin_693p_ok : bminScan 693 true 90 false = true := by decide
private def chk_693p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 90 then checkTrunc1 693 true x₀ else true
private lemma chk_693p_s0 : allTree chk_693p 5 0 = true := by decide
private lemma chk_693p_s1 : allTree chk_693p 5 32 = true := by decide
private lemma chk_693p_all_ok : allTree chk_693p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_693p_s0 chk_693p_s1
  exact q_5_0
private lemma empty_693p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 693 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 693) (b := 1) (B := 90) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_693p_ok chk_693p_all_ok c

private lemma bmin_693m_ok : bminScan 693 false 777 false = true := by decide
private def chk_693m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 777 then checkTrunc1 693 false x₀ else true
private lemma chk_693m_s0 : allTree chk_693m 5 0 = true := by decide
private lemma chk_693m_s1 : allTree chk_693m 5 32 = true := by decide
private lemma chk_693m_s2 : allTree chk_693m 5 64 = true := by decide
private lemma chk_693m_s3 : allTree chk_693m 5 96 = true := by decide
private lemma chk_693m_s4 : allTree chk_693m 5 128 = true := by decide
private lemma chk_693m_s5 : allTree chk_693m 5 160 = true := by decide
private lemma chk_693m_s6 : allTree chk_693m 5 192 = true := by decide
private lemma chk_693m_s7 : allTree chk_693m 5 224 = true := by decide
private lemma chk_693m_s8 : allTree chk_693m 5 256 = true := by decide
private lemma chk_693m_s9 : allTree chk_693m 5 288 = true := by decide
private lemma chk_693m_s10 : allTree chk_693m 5 320 = true := by decide
private lemma chk_693m_s11 : allTree chk_693m 5 352 = true := by decide
private lemma chk_693m_s12 : allTree chk_693m 5 384 = true := by decide
private lemma chk_693m_s13 : allTree chk_693m 5 416 = true := by decide
private lemma chk_693m_s14 : allTree chk_693m 5 448 = true := by decide
private lemma chk_693m_s15 : allTree chk_693m 5 480 = true := by decide
private lemma chk_693m_all_ok : allTree chk_693m 9 0 = true := by
  have q_5_0 := allTree_succ_intro chk_693m_s0 chk_693m_s1
  have q_5_2 := allTree_succ_intro chk_693m_s2 chk_693m_s3
  have q_5_4 := allTree_succ_intro chk_693m_s4 chk_693m_s5
  have q_5_6 := allTree_succ_intro chk_693m_s6 chk_693m_s7
  have q_5_8 := allTree_succ_intro chk_693m_s8 chk_693m_s9
  have q_5_10 := allTree_succ_intro chk_693m_s10 chk_693m_s11
  have q_5_12 := allTree_succ_intro chk_693m_s12 chk_693m_s13
  have q_5_14 := allTree_succ_intro chk_693m_s14 chk_693m_s15
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_6_4 := allTree_succ_intro q_5_8 q_5_10
  have q_6_6 := allTree_succ_intro q_5_12 q_5_14
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  exact q_8_0
private lemma empty_693m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 693 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 693) (b := (-1)) (B := 777) (dOdd := 9) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_693m_ok chk_693m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `693x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredNinetyThree_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 693 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 693 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 693) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_693p_k2_to_250; exact empty_693m_k2_to_250)

private lemma bmin_695p_ok : bminScan 695 true 52 false = true := by decide
private def chk_695p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 52 then checkTrunc1 695 true x₀ else true
private lemma chk_695p_all_ok : allTree chk_695p 5 0 = true := by decide
private lemma empty_695p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 695 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 695) (b := 1) (B := 52) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_695p_ok chk_695p_all_ok c

private lemma bmin_695m_ok : bminScan 695 false 232 false = true := by decide
private def chk_695m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 232 then checkTrunc1 695 false x₀ else true
private lemma chk_695m_s0 : allTree chk_695m 5 0 = true := by decide
private lemma chk_695m_s1 : allTree chk_695m 5 32 = true := by decide
private lemma chk_695m_s2 : allTree chk_695m 5 64 = true := by decide
private lemma chk_695m_s3 : allTree chk_695m 5 96 = true := by decide
private lemma chk_695m_all_ok : allTree chk_695m 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_695m_s0 chk_695m_s1
  have q_5_2 := allTree_succ_intro chk_695m_s2 chk_695m_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_695m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 695 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 695) (b := (-1)) (B := 232) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_695m_ok chk_695m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `695x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredNinetyFive_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 695 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 695 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 695) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_695p_k2_to_250; exact empty_695m_k2_to_250)

private lemma bmin_697p_ok : bminScan 697 true 183 false = true := by decide
private def chk_697p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 183 then checkTrunc1 697 true x₀ else true
private lemma chk_697p_s0 : allTree chk_697p 5 0 = true := by decide
private lemma chk_697p_s1 : allTree chk_697p 5 32 = true := by decide
private lemma chk_697p_s2 : allTree chk_697p 5 64 = true := by decide
private lemma chk_697p_s3 : allTree chk_697p 5 96 = true := by decide
private lemma chk_697p_all_ok : allTree chk_697p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_697p_s0 chk_697p_s1
  have q_5_2 := allTree_succ_intro chk_697p_s2 chk_697p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_697p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 697 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 697) (b := 1) (B := 183) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_697p_ok chk_697p_all_ok c

private lemma bmin_697m_ok : bminScan 697 false 140 false = true := by decide
private def chk_697m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 140 then checkTrunc1 697 false x₀ else true
private lemma chk_697m_s0 : allTree chk_697m 5 0 = true := by decide
private lemma chk_697m_s1 : allTree chk_697m 5 32 = true := by decide
private lemma chk_697m_s2 : allTree chk_697m 5 64 = true := by decide
private lemma chk_697m_s3 : allTree chk_697m 5 96 = true := by decide
private lemma chk_697m_all_ok : allTree chk_697m 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_697m_s0 chk_697m_s1
  have q_5_2 := allTree_succ_intro chk_697m_s2 chk_697m_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_697m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 697 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 697) (b := (-1)) (B := 140) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_697m_ok chk_697m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `697x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredNinetySeven_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 697 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 697 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 697) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_697p_k2_to_250; exact empty_697m_k2_to_250)

private lemma bmin_699p_ok : bminScan 699 true 530 false = true := by decide
private def chk_699p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 530 then checkTrunc1 699 true x₀ else true
private lemma chk_699p_s0 : allTree chk_699p 5 0 = true := by decide
private lemma chk_699p_s1 : allTree chk_699p 5 32 = true := by decide
private lemma chk_699p_s2 : allTree chk_699p 5 64 = true := by decide
private lemma chk_699p_s3 : allTree chk_699p 5 96 = true := by decide
private lemma chk_699p_s4 : allTree chk_699p 5 128 = true := by decide
private lemma chk_699p_s5 : allTree chk_699p 5 160 = true := by decide
private lemma chk_699p_s6 : allTree chk_699p 5 192 = true := by decide
private lemma chk_699p_s7 : allTree chk_699p 5 224 = true := by decide
private lemma chk_699p_s8 : allTree chk_699p 5 256 = true := by decide
private lemma chk_699p_s9 : allTree chk_699p 5 288 = true := by decide
private lemma chk_699p_s10 : allTree chk_699p 5 320 = true := by decide
private lemma chk_699p_s11 : allTree chk_699p 5 352 = true := by decide
private lemma chk_699p_s12 : allTree chk_699p 5 384 = true := by decide
private lemma chk_699p_s13 : allTree chk_699p 5 416 = true := by decide
private lemma chk_699p_s14 : allTree chk_699p 5 448 = true := by decide
private lemma chk_699p_s15 : allTree chk_699p 5 480 = true := by decide
private lemma chk_699p_all_ok : allTree chk_699p 9 0 = true := by
  have q_5_0 := allTree_succ_intro chk_699p_s0 chk_699p_s1
  have q_5_2 := allTree_succ_intro chk_699p_s2 chk_699p_s3
  have q_5_4 := allTree_succ_intro chk_699p_s4 chk_699p_s5
  have q_5_6 := allTree_succ_intro chk_699p_s6 chk_699p_s7
  have q_5_8 := allTree_succ_intro chk_699p_s8 chk_699p_s9
  have q_5_10 := allTree_succ_intro chk_699p_s10 chk_699p_s11
  have q_5_12 := allTree_succ_intro chk_699p_s12 chk_699p_s13
  have q_5_14 := allTree_succ_intro chk_699p_s14 chk_699p_s15
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_6_4 := allTree_succ_intro q_5_8 q_5_10
  have q_6_6 := allTree_succ_intro q_5_12 q_5_14
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  exact q_8_0
private lemma empty_699p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 699 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 699) (b := 1) (B := 530) (dOdd := 9) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_699p_ok chk_699p_all_ok c

private lemma bmin_699m_ok : bminScan 699 false 45 false = true := by decide
private def chk_699m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 45 then checkTrunc1 699 false x₀ else true
private lemma chk_699m_all_ok : allTree chk_699m 5 0 = true := by decide
private lemma empty_699m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 699 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 699) (b := (-1)) (B := 45) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_699m_ok chk_699m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `699x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredNinetyNine_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 699 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 699 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 699) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_699p_k2_to_250; exact empty_699m_k2_to_250)

/-! ### §2. Unified `[651..699]x ± 1` (`1 ≤ C.K ≤ 250`) Master Theorem (`50/50` Sign-Cases) -/

/-- **Complete `[651..699]x ± 1` (`1 ≤ C.K ≤ 250`) Master Exclusion Theorem (`50/50` Sign-Cases, ZERO PNT)**:
Every odd multiplier `a ∈ [651..699]` and sign `b ∈ {±1}` has ZERO `SyrOddCycleAny` and ZERO `AxbMCycle`
for ALL `1 ≤ C.K ≤ 250` (not even `{1}`)! -/
theorem sixHundredFiftyOne_to_sixHundredNinetyNine_le_250_empty :
    ∀ a : ℕ, 651 ≤ a → a ≤ 699 → a % 2 = 1 → ∀ b : ℤ, b = 1 ∨ b = -1 →
      (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny a b k → False) ∧
      (∀ m : ℕ, ∀ C : AxbMCycle a b m, 1 ≤ C.K → C.K ≤ 250 → False) := by
  intro a ha_lo ha_hi ha_odd b hb
  by_cases h651 : a = 651
  · subst h651; exact sixHundredFiftyOne_x_pm_one_le_250_empty b hb
  by_cases h653 : a = 653
  · subst h653; exact sixHundredFiftyThree_x_pm_one_le_250_empty b hb
  by_cases h655 : a = 655
  · subst h655; exact sixHundredFiftyFive_x_pm_one_le_250_empty b hb
  by_cases h657 : a = 657
  · subst h657; exact sixHundredFiftySeven_x_pm_one_le_250_empty b hb
  by_cases h659 : a = 659
  · subst h659; exact sixHundredFiftyNine_x_pm_one_le_250_empty b hb
  by_cases h661 : a = 661
  · subst h661; exact sixHundredSixtyOne_x_pm_one_le_250_empty b hb
  by_cases h663 : a = 663
  · subst h663; exact sixHundredSixtyThree_x_pm_one_le_250_empty b hb
  by_cases h665 : a = 665
  · subst h665; exact sixHundredSixtyFive_x_pm_one_le_250_empty b hb
  by_cases h667 : a = 667
  · subst h667; exact sixHundredSixtySeven_x_pm_one_le_250_empty b hb
  by_cases h669 : a = 669
  · subst h669; exact sixHundredSixtyNine_x_pm_one_le_250_empty b hb
  by_cases h671 : a = 671
  · subst h671; exact sixHundredSeventyOne_x_pm_one_le_250_empty b hb
  by_cases h673 : a = 673
  · subst h673; exact sixHundredSeventyThree_x_pm_one_le_250_empty b hb
  by_cases h675 : a = 675
  · subst h675; exact sixHundredSeventyFive_x_pm_one_le_250_empty b hb
  by_cases h677 : a = 677
  · subst h677; exact sixHundredSeventySeven_x_pm_one_le_250_empty b hb
  by_cases h679 : a = 679
  · subst h679; exact sixHundredSeventyNine_x_pm_one_le_250_empty b hb
  by_cases h681 : a = 681
  · subst h681; exact sixHundredEightyOne_x_pm_one_le_250_empty b hb
  by_cases h683 : a = 683
  · subst h683; exact sixHundredEightyThree_x_pm_one_le_250_empty b hb
  by_cases h685 : a = 685
  · subst h685; exact sixHundredEightyFive_x_pm_one_le_250_empty b hb
  by_cases h687 : a = 687
  · subst h687; exact sixHundredEightySeven_x_pm_one_le_250_empty b hb
  by_cases h689 : a = 689
  · subst h689; exact sixHundredEightyNine_x_pm_one_le_250_empty b hb
  by_cases h691 : a = 691
  · subst h691; exact sixHundredNinetyOne_x_pm_one_le_250_empty b hb
  by_cases h693 : a = 693
  · subst h693; exact sixHundredNinetyThree_x_pm_one_le_250_empty b hb
  by_cases h695 : a = 695
  · subst h695; exact sixHundredNinetyFive_x_pm_one_le_250_empty b hb
  by_cases h697 : a = 697
  · subst h697; exact sixHundredNinetySeven_x_pm_one_le_250_empty b hb
  by_cases h699 : a = 699
  · subst h699; exact sixHundredNinetyNine_x_pm_one_le_250_empty b hb
  omega

end DirectReturnSixHundredFiftyOneToSixHundredNinetyNineZeroPNT

end
