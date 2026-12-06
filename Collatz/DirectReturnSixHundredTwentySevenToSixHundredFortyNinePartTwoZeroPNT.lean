module

public import Collatz.DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT

/-!
# `[627..649]x ± 1` (`1 ≤ C.K ≤ 250`) Direct-Return Closure (`23/24` Sign-Cases + `639x + 1 (k ∉ {122, 244})`, ZERO PNT)
-/

@[expose] public section

namespace DirectReturnSixHundredTwentySevenToSixHundredFortyNinePartTwoZeroPNT

open FiveAndSevenXOneTwoAndThreeCycles
open UnboundedNineToTwelveAndTwoHundredOddStepDirectZeroPNT (SyrOddCycleAny)
open DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT

private lemma bmin_627p_ok : bminScan 627 true 45 false = true := by decide
private def chk_627p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 45 then checkTrunc1 627 true x₀ else true
private lemma chk_627p_all_ok : allTree chk_627p 5 0 = true := by decide
private lemma empty_627p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 627 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 627) (b := 1) (B := 45) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_627p_ok chk_627p_all_ok c

private lemma bmin_627m_ok : bminScan 627 false 166 false = true := by decide
private def chk_627m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 166 then checkTrunc1 627 false x₀ else true
private lemma chk_627m_s0 : allTree chk_627m 5 0 = true := by decide
private lemma chk_627m_s1 : allTree chk_627m 5 32 = true := by decide
private lemma chk_627m_s2 : allTree chk_627m 5 64 = true := by decide
private lemma chk_627m_s3 : allTree chk_627m 5 96 = true := by decide
private lemma chk_627m_all_ok : allTree chk_627m 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_627m_s0 chk_627m_s1
  have q_5_2 := allTree_succ_intro chk_627m_s2 chk_627m_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_627m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 627 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 627) (b := (-1)) (B := 166) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_627m_ok chk_627m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `627x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredTwentySeven_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 627 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 627 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 627) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_627p_k2_to_250; exact empty_627m_k2_to_250)

private lemma bmin_629p_ok : bminScan 629 true 85 false = true := by decide
private def chk_629p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 85 then checkTrunc1 629 true x₀ else true
private lemma chk_629p_s0 : allTree chk_629p 5 0 = true := by decide
private lemma chk_629p_s1 : allTree chk_629p 5 32 = true := by decide
private lemma chk_629p_all_ok : allTree chk_629p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_629p_s0 chk_629p_s1
  exact q_5_0
private lemma empty_629p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 629 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 629) (b := 1) (B := 85) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_629p_ok chk_629p_all_ok c

private lemma bmin_629m_ok : bminScan 629 false 56 false = true := by decide
private def chk_629m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 56 then checkTrunc1 629 false x₀ else true
private lemma chk_629m_all_ok : allTree chk_629m 5 0 = true := by decide
private lemma empty_629m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 629 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 629) (b := (-1)) (B := 56) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_629m_ok chk_629m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `629x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredTwentyNine_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 629 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 629 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 629) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_629p_k2_to_250; exact empty_629m_k2_to_250)

private lemma bmin_631p_ok : bminScan 631 true 202 false = true := by decide
private def chk_631p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 202 then checkTrunc1 631 true x₀ else true
private lemma chk_631p_s0 : allTree chk_631p 5 0 = true := by decide
private lemma chk_631p_s1 : allTree chk_631p 5 32 = true := by decide
private lemma chk_631p_s2 : allTree chk_631p 5 64 = true := by decide
private lemma chk_631p_s3 : allTree chk_631p 5 96 = true := by decide
private lemma chk_631p_all_ok : allTree chk_631p 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_631p_s0 chk_631p_s1
  have q_5_2 := allTree_succ_intro chk_631p_s2 chk_631p_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_631p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 631 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 631) (b := 1) (B := 202) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_631p_ok chk_631p_all_ok c

private lemma bmin_631m_ok : bminScan 631 false 90 false = true := by decide
private def chk_631m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 90 then checkTrunc1 631 false x₀ else true
private lemma chk_631m_s0 : allTree chk_631m 5 0 = true := by decide
private lemma chk_631m_s1 : allTree chk_631m 5 32 = true := by decide
private lemma chk_631m_all_ok : allTree chk_631m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_631m_s0 chk_631m_s1
  exact q_5_0
private lemma empty_631m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 631 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 631) (b := (-1)) (B := 90) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_631m_ok chk_631m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `631x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredThirtyOne_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 631 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 631 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 631) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_631p_k2_to_250; exact empty_631m_k2_to_250)

private lemma bmin_633p_ok : bminScan 633 true 38 false = true := by decide
private def chk_633p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 38 then checkTrunc1 633 true x₀ else true
private lemma chk_633p_all_ok : allTree chk_633p 5 0 = true := by decide
private lemma empty_633p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 633 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 633) (b := 1) (B := 38) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_633p_ok chk_633p_all_ok c

private lemma bmin_633m_ok : bminScan 633 false 84 false = true := by decide
private def chk_633m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 84 then checkTrunc1 633 false x₀ else true
private lemma chk_633m_s0 : allTree chk_633m 5 0 = true := by decide
private lemma chk_633m_s1 : allTree chk_633m 5 32 = true := by decide
private lemma chk_633m_all_ok : allTree chk_633m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_633m_s0 chk_633m_s1
  exact q_5_0
private lemma empty_633m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 633 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 633) (b := (-1)) (B := 84) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_633m_ok chk_633m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `633x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredThirtyThree_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 633 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 633 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 633) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_633p_k2_to_250; exact empty_633m_k2_to_250)

private lemma bmin_635p_ok : bminScan 635 true 90 false = true := by decide
private def chk_635p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 90 then checkTrunc1 635 true x₀ else true
private lemma chk_635p_s0 : allTree chk_635p 5 0 = true := by decide
private lemma chk_635p_s1 : allTree chk_635p 5 32 = true := by decide
private lemma chk_635p_all_ok : allTree chk_635p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_635p_s0 chk_635p_s1
  exact q_5_0
private lemma empty_635p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 635 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 635) (b := 1) (B := 90) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_635p_ok chk_635p_all_ok c

private lemma bmin_635m_ok : bminScan 635 false 339 false = true := by decide
private def chk_635m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 339 then checkTrunc1 635 false x₀ else true
private lemma chk_635m_s0 : allTree chk_635m 5 0 = true := by decide
private lemma chk_635m_s1 : allTree chk_635m 5 32 = true := by decide
private lemma chk_635m_s2 : allTree chk_635m 5 64 = true := by decide
private lemma chk_635m_s3 : allTree chk_635m 5 96 = true := by decide
private lemma chk_635m_s4 : allTree chk_635m 5 128 = true := by decide
private lemma chk_635m_s5 : allTree chk_635m 5 160 = true := by decide
private lemma chk_635m_s6 : allTree chk_635m 5 192 = true := by decide
private lemma chk_635m_s7 : allTree chk_635m 5 224 = true := by decide
private lemma chk_635m_all_ok : allTree chk_635m 8 0 = true := by
  have q_5_0 := allTree_succ_intro chk_635m_s0 chk_635m_s1
  have q_5_2 := allTree_succ_intro chk_635m_s2 chk_635m_s3
  have q_5_4 := allTree_succ_intro chk_635m_s4 chk_635m_s5
  have q_5_6 := allTree_succ_intro chk_635m_s6 chk_635m_s7
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  exact q_7_0
private lemma empty_635m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 635 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 635) (b := (-1)) (B := 339) (dOdd := 8) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_635m_ok chk_635m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `635x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredThirtyFive_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 635 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 635 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 635) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_635p_k2_to_250; exact empty_635m_k2_to_250)

private lemma bmin_637p_ok : bminScan 637 true 1160 false = true := by decide
private def chk_637p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 1160 then checkTrunc1 637 true x₀ else true
private lemma chk_637p_s0 : allTree chk_637p 5 0 = true := by decide
private lemma chk_637p_s1 : allTree chk_637p 5 32 = true := by decide
private lemma chk_637p_s2 : allTree chk_637p 5 64 = true := by decide
private lemma chk_637p_s3 : allTree chk_637p 5 96 = true := by decide
private lemma chk_637p_s4 : allTree chk_637p 5 128 = true := by decide
private lemma chk_637p_s5 : allTree chk_637p 5 160 = true := by decide
private lemma chk_637p_s6 : allTree chk_637p 5 192 = true := by decide
private lemma chk_637p_s7 : allTree chk_637p 5 224 = true := by decide
private lemma chk_637p_s8 : allTree chk_637p 5 256 = true := by decide
private lemma chk_637p_s9 : allTree chk_637p 5 288 = true := by decide
private lemma chk_637p_s10 : allTree chk_637p 5 320 = true := by decide
private lemma chk_637p_s11 : allTree chk_637p 5 352 = true := by decide
private lemma chk_637p_s12 : allTree chk_637p 5 384 = true := by decide
private lemma chk_637p_s13 : allTree chk_637p 5 416 = true := by decide
private lemma chk_637p_s14 : allTree chk_637p 5 448 = true := by decide
private lemma chk_637p_s15 : allTree chk_637p 5 480 = true := by decide
private lemma chk_637p_s16 : allTree chk_637p 5 512 = true := by decide
private lemma chk_637p_s17 : allTree chk_637p 5 544 = true := by decide
private lemma chk_637p_s18 : allTree chk_637p 5 576 = true := by decide
private lemma chk_637p_s19 : allTree chk_637p 5 608 = true := by decide
private lemma chk_637p_s20 : allTree chk_637p 5 640 = true := by decide
private lemma chk_637p_s21 : allTree chk_637p 5 672 = true := by decide
private lemma chk_637p_s22 : allTree chk_637p 5 704 = true := by decide
private lemma chk_637p_s23 : allTree chk_637p 5 736 = true := by decide
private lemma chk_637p_s24 : allTree chk_637p 5 768 = true := by decide
private lemma chk_637p_s25 : allTree chk_637p 5 800 = true := by decide
private lemma chk_637p_s26 : allTree chk_637p 5 832 = true := by decide
private lemma chk_637p_s27 : allTree chk_637p 5 864 = true := by decide
private lemma chk_637p_s28 : allTree chk_637p 5 896 = true := by decide
private lemma chk_637p_s29 : allTree chk_637p 5 928 = true := by decide
private lemma chk_637p_s30 : allTree chk_637p 5 960 = true := by decide
private lemma chk_637p_s31 : allTree chk_637p 5 992 = true := by decide
private lemma chk_637p_all_ok : allTree chk_637p 10 0 = true := by
  have q_5_0 := allTree_succ_intro chk_637p_s0 chk_637p_s1
  have q_5_2 := allTree_succ_intro chk_637p_s2 chk_637p_s3
  have q_5_4 := allTree_succ_intro chk_637p_s4 chk_637p_s5
  have q_5_6 := allTree_succ_intro chk_637p_s6 chk_637p_s7
  have q_5_8 := allTree_succ_intro chk_637p_s8 chk_637p_s9
  have q_5_10 := allTree_succ_intro chk_637p_s10 chk_637p_s11
  have q_5_12 := allTree_succ_intro chk_637p_s12 chk_637p_s13
  have q_5_14 := allTree_succ_intro chk_637p_s14 chk_637p_s15
  have q_5_16 := allTree_succ_intro chk_637p_s16 chk_637p_s17
  have q_5_18 := allTree_succ_intro chk_637p_s18 chk_637p_s19
  have q_5_20 := allTree_succ_intro chk_637p_s20 chk_637p_s21
  have q_5_22 := allTree_succ_intro chk_637p_s22 chk_637p_s23
  have q_5_24 := allTree_succ_intro chk_637p_s24 chk_637p_s25
  have q_5_26 := allTree_succ_intro chk_637p_s26 chk_637p_s27
  have q_5_28 := allTree_succ_intro chk_637p_s28 chk_637p_s29
  have q_5_30 := allTree_succ_intro chk_637p_s30 chk_637p_s31
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_6_4 := allTree_succ_intro q_5_8 q_5_10
  have q_6_6 := allTree_succ_intro q_5_12 q_5_14
  have q_6_8 := allTree_succ_intro q_5_16 q_5_18
  have q_6_10 := allTree_succ_intro q_5_20 q_5_22
  have q_6_12 := allTree_succ_intro q_5_24 q_5_26
  have q_6_14 := allTree_succ_intro q_5_28 q_5_30
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_7_4 := allTree_succ_intro q_6_8 q_6_10
  have q_7_6 := allTree_succ_intro q_6_12 q_6_14
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  have q_8_2 := allTree_succ_intro q_7_4 q_7_6
  have q_9_0 := allTree_succ_intro q_8_0 q_8_2
  exact q_9_0
private lemma empty_637p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 637 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 637) (b := 1) (B := 1160) (dOdd := 10) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_637p_ok chk_637p_all_ok c

private lemma bmin_637m_ok : bminScan 637 false 97 false = true := by decide
private def chk_637m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 97 then checkTrunc1 637 false x₀ else true
private lemma chk_637m_s0 : allTree chk_637m 5 0 = true := by decide
private lemma chk_637m_s1 : allTree chk_637m 5 32 = true := by decide
private lemma chk_637m_all_ok : allTree chk_637m 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_637m_s0 chk_637m_s1
  exact q_5_0
private lemma empty_637m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 637 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 637) (b := (-1)) (B := 97) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_637m_ok chk_637m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `637x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredThirtySeven_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 637 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 637 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 637) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_637p_k2_to_250; exact empty_637m_k2_to_250)

private lemma bmin_639p_ok : bminScan 639 true 41 true = true := by decide
private def chk_639p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 41 then checkTrunc1 639 true x₀ else true
private lemma chk_639p_all_ok : allTree chk_639p 5 0 = true := by decide
theorem sixHundredThirtyNine_plus_ne_122_244_le_250_empty :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → k ≠ 122 → k ≠ 244 → SyrOddCycleAny 639 1 k → False :=
  fun k hk2 hk250 h122 h244 c =>
    directReturn_trunc1_empty (a := 639) (b := 1) (B := 41) (dOdd := 5) (k := k)
      (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
      (Or.inr ⟨h122, h244⟩) bmin_639p_ok chk_639p_all_ok c

private lemma bmin_639m_ok : bminScan 639 false 61 false = true := by decide
private def chk_639m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 61 then checkTrunc1 639 false x₀ else true
private lemma chk_639m_all_ok : allTree chk_639m 5 0 = true := by decide
private lemma empty_639m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 639 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 639) (b := (-1)) (B := 61) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_639m_ok chk_639m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `639x - 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredThirtyNine_x_minus_one_le_250_empty :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 639 (-1) k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 639 (-1) m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 639) (by decide) (by decide) (by decide) (Or.inr rfl)
    empty_639m_k2_to_250

private lemma bmin_641p_ok : bminScan 641 true 111 false = true := by decide
private def chk_641p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 111 then checkTrunc1 641 true x₀ else true
private lemma chk_641p_s0 : allTree chk_641p 5 0 = true := by decide
private lemma chk_641p_s1 : allTree chk_641p 5 32 = true := by decide
private lemma chk_641p_all_ok : allTree chk_641p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_641p_s0 chk_641p_s1
  exact q_5_0
private lemma empty_641p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 641 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 641) (b := 1) (B := 111) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_641p_ok chk_641p_all_ok c

private lemma bmin_641m_ok : bminScan 641 false 477 false = true := by decide
private def chk_641m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 477 then checkTrunc1 641 false x₀ else true
private lemma chk_641m_s0 : allTree chk_641m 5 0 = true := by decide
private lemma chk_641m_s1 : allTree chk_641m 5 32 = true := by decide
private lemma chk_641m_s2 : allTree chk_641m 5 64 = true := by decide
private lemma chk_641m_s3 : allTree chk_641m 5 96 = true := by decide
private lemma chk_641m_s4 : allTree chk_641m 5 128 = true := by decide
private lemma chk_641m_s5 : allTree chk_641m 5 160 = true := by decide
private lemma chk_641m_s6 : allTree chk_641m 5 192 = true := by decide
private lemma chk_641m_s7 : allTree chk_641m 5 224 = true := by decide
private lemma chk_641m_all_ok : allTree chk_641m 8 0 = true := by
  have q_5_0 := allTree_succ_intro chk_641m_s0 chk_641m_s1
  have q_5_2 := allTree_succ_intro chk_641m_s2 chk_641m_s3
  have q_5_4 := allTree_succ_intro chk_641m_s4 chk_641m_s5
  have q_5_6 := allTree_succ_intro chk_641m_s6 chk_641m_s7
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  exact q_7_0
private lemma empty_641m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 641 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 641) (b := (-1)) (B := 477) (dOdd := 8) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_641m_ok chk_641m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `641x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredFortyOne_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 641 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 641 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 641) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_641p_k2_to_250; exact empty_641m_k2_to_250)

private lemma bmin_643p_ok : bminScan 643 true 78 false = true := by decide
private def chk_643p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 78 then checkTrunc1 643 true x₀ else true
private lemma chk_643p_s0 : allTree chk_643p 5 0 = true := by decide
private lemma chk_643p_s1 : allTree chk_643p 5 32 = true := by decide
private lemma chk_643p_all_ok : allTree chk_643p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_643p_s0 chk_643p_s1
  exact q_5_0
private lemma empty_643p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 643 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 643) (b := 1) (B := 78) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_643p_ok chk_643p_all_ok c

private lemma bmin_643m_ok : bminScan 643 false 624 false = true := by decide
private def chk_643m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 624 then checkTrunc1 643 false x₀ else true
private lemma chk_643m_s0 : allTree chk_643m 5 0 = true := by decide
private lemma chk_643m_s1 : allTree chk_643m 5 32 = true := by decide
private lemma chk_643m_s2 : allTree chk_643m 5 64 = true := by decide
private lemma chk_643m_s3 : allTree chk_643m 5 96 = true := by decide
private lemma chk_643m_s4 : allTree chk_643m 5 128 = true := by decide
private lemma chk_643m_s5 : allTree chk_643m 5 160 = true := by decide
private lemma chk_643m_s6 : allTree chk_643m 5 192 = true := by decide
private lemma chk_643m_s7 : allTree chk_643m 5 224 = true := by decide
private lemma chk_643m_s8 : allTree chk_643m 5 256 = true := by decide
private lemma chk_643m_s9 : allTree chk_643m 5 288 = true := by decide
private lemma chk_643m_s10 : allTree chk_643m 5 320 = true := by decide
private lemma chk_643m_s11 : allTree chk_643m 5 352 = true := by decide
private lemma chk_643m_s12 : allTree chk_643m 5 384 = true := by decide
private lemma chk_643m_s13 : allTree chk_643m 5 416 = true := by decide
private lemma chk_643m_s14 : allTree chk_643m 5 448 = true := by decide
private lemma chk_643m_s15 : allTree chk_643m 5 480 = true := by decide
private lemma chk_643m_all_ok : allTree chk_643m 9 0 = true := by
  have q_5_0 := allTree_succ_intro chk_643m_s0 chk_643m_s1
  have q_5_2 := allTree_succ_intro chk_643m_s2 chk_643m_s3
  have q_5_4 := allTree_succ_intro chk_643m_s4 chk_643m_s5
  have q_5_6 := allTree_succ_intro chk_643m_s6 chk_643m_s7
  have q_5_8 := allTree_succ_intro chk_643m_s8 chk_643m_s9
  have q_5_10 := allTree_succ_intro chk_643m_s10 chk_643m_s11
  have q_5_12 := allTree_succ_intro chk_643m_s12 chk_643m_s13
  have q_5_14 := allTree_succ_intro chk_643m_s14 chk_643m_s15
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  have q_6_2 := allTree_succ_intro q_5_4 q_5_6
  have q_6_4 := allTree_succ_intro q_5_8 q_5_10
  have q_6_6 := allTree_succ_intro q_5_12 q_5_14
  have q_7_0 := allTree_succ_intro q_6_0 q_6_2
  have q_7_2 := allTree_succ_intro q_6_4 q_6_6
  have q_8_0 := allTree_succ_intro q_7_0 q_7_2
  exact q_8_0
private lemma empty_643m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 643 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 643) (b := (-1)) (B := 624) (dOdd := 9) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_643m_ok chk_643m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `643x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredFortyThree_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 643 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 643 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 643) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_643p_k2_to_250; exact empty_643m_k2_to_250)

private lemma bmin_645p_ok : bminScan 645 true 13 false = true := by decide
private def chk_645p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 13 then checkTrunc1 645 true x₀ else true
private lemma chk_645p_all_ok : allTree chk_645p 3 0 = true := by decide
private lemma empty_645p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 645 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 645) (b := 1) (B := 13) (dOdd := 3) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_645p_ok chk_645p_all_ok c

private lemma bmin_645m_ok : bminScan 645 false 2 false = true := by decide
private def chk_645m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 2 then checkTrunc1 645 false x₀ else true
private lemma chk_645m_all_ok : allTree chk_645m 0 0 = true := by decide
private lemma empty_645m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 645 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 645) (b := (-1)) (B := 2) (dOdd := 0) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_645m_ok chk_645m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `645x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredFortyFive_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 645 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 645 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 645) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_645p_k2_to_250; exact empty_645m_k2_to_250)

private lemma bmin_647p_ok : bminScan 647 true 56 false = true := by decide
private def chk_647p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 56 then checkTrunc1 647 true x₀ else true
private lemma chk_647p_all_ok : allTree chk_647p 5 0 = true := by decide
private lemma empty_647p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 647 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 647) (b := 1) (B := 56) (dOdd := 5) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_647p_ok chk_647p_all_ok c

private lemma bmin_647m_ok : bminScan 647 false 149 false = true := by decide
private def chk_647m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 149 then checkTrunc1 647 false x₀ else true
private lemma chk_647m_s0 : allTree chk_647m 5 0 = true := by decide
private lemma chk_647m_s1 : allTree chk_647m 5 32 = true := by decide
private lemma chk_647m_s2 : allTree chk_647m 5 64 = true := by decide
private lemma chk_647m_s3 : allTree chk_647m 5 96 = true := by decide
private lemma chk_647m_all_ok : allTree chk_647m 7 0 = true := by
  have q_5_0 := allTree_succ_intro chk_647m_s0 chk_647m_s1
  have q_5_2 := allTree_succ_intro chk_647m_s2 chk_647m_s3
  have q_6_0 := allTree_succ_intro q_5_0 q_5_2
  exact q_6_0
private lemma empty_647m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 647 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 647) (b := (-1)) (B := 149) (dOdd := 7) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_647m_ok chk_647m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `647x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredFortySeven_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 647 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 647 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 647) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_647p_k2_to_250; exact empty_647m_k2_to_250)

private lemma bmin_649p_ok : bminScan 649 true 73 false = true := by decide
private def chk_649p (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 73 then checkTrunc1 649 true x₀ else true
private lemma chk_649p_s0 : allTree chk_649p 5 0 = true := by decide
private lemma chk_649p_s1 : allTree chk_649p 5 32 = true := by decide
private lemma chk_649p_all_ok : allTree chk_649p 6 0 = true := by
  have q_5_0 := allTree_succ_intro chk_649p_s0 chk_649p_s1
  exact q_5_0
private lemma empty_649p_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 649 1 k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 649) (b := 1) (B := 73) (dOdd := 6) (k := k)
    (by decide) (by decide) (Or.inl rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_649p_ok chk_649p_all_ok c

private lemma bmin_649m_ok : bminScan 649 false 27 false = true := by decide
private def chk_649m (i : ℕ) : Bool :=
  let x₀ := 2 * i + 1
  if x₀ < 27 then checkTrunc1 649 false x₀ else true
private lemma chk_649m_all_ok : allTree chk_649m 4 0 = true := by decide
private lemma empty_649m_k2_to_250 :
    ∀ k : ℕ, 2 ≤ k → k ≤ 250 → SyrOddCycleAny 649 (-1) k → False := fun k hk2 hk250 c =>
  directReturn_trunc1_empty (a := 649) (b := (-1)) (B := 27) (dOdd := 4) (k := k)
    (by decide) (by decide) (Or.inr rfl) (by decide) (by decide) hk2 hk250
    (Or.inl rfl) bmin_649m_ok chk_649m_all_ok c

/-- Complete `1 ≤ C.K ≤ 250` exclusion for `649x ± 1` (ZERO cycles, including `{1}`). -/
theorem sixHundredFortyNine_x_pm_one_le_250_empty (b : ℤ) (hb : b = 1 ∨ b = -1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 250 → SyrOddCycleAny 649 b k → False) ∧
    (∀ m : ℕ, ∀ C : AxbMCycle 649 b m, 1 ≤ C.K → C.K ≤ 250 → False) :=
  assemble_le_250_empty (a := 649) (by decide) (by decide) (by decide) hb
    (by rcases hb with rfl | rfl; exact empty_649p_k2_to_250; exact empty_649m_k2_to_250)

end DirectReturnSixHundredTwentySevenToSixHundredFortyNinePartTwoZeroPNT

end
