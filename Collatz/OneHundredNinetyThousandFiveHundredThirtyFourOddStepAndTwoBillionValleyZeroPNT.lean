module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT
public import Collatz.SeventyNineThousandThreeHundredThirtyFourOddStepAndOneBillionValleyZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartOneZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartTwoZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartThreeZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartFourZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartFiveZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartSixZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartSevenZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartEightZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartNineZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartTenZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartElevenZeroPNT
public import Collatz.ValleyTwoPowThirtyOnePartTwelveZeroPNT
public import Collatz.BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT
public import Collatz.SixCyclesAndSevenXFiveCyclesZeroPNT
public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.MCycles

/-!
# Unconditional ZERO-PNT `190,534 / 190,536` Odd-Step Elimination & Two-Billion (`2^31 = 2,147,483,648`) Valley Floor

This module completes the `W = 30` GMP-packed `T10` Dynamic Terras Bit-Tree across
`[2^30 = 1,073,741,824 .. 2^31 = 2,147,483,648)` (`+1,073,741,824` integers) and composes it with
the ZERO-PNT `N = 306` Birkhoff–Sturmian Cycle-Reciprocal Theorem (`0.7239` / `0.723796`) from
`Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT`, proving
**100% unconditionally** — with **ZERO PNT**, **ZERO Baker / Rhin bounds**, **ZERO measure theory**,
and **ZERO option overrides**:

1. **Two-Billion Valley Floor (`2^31 = 2,147,483,648`)**:
   - `three_x_plus_one_valley_ge_2147483648` & `mCycle_valley_ge_2147483648`: every nontrivial
     `3x + 1` cycle minimal valley satisfies `2,147,483,648 ≤ C.t i₀`.
2. **`190,534 / 190,536` Odd-Step Elimination (`1 ≤ C.K ≤ 190,536, C.K ≠ 79,335, C.K ≠ 158,670`)**:
   - `three_x_plus_one_le_190536_ne_79335_158670_only_one`,
     `three_x_plus_one_le_190536_ne_79335_158670_all_iterates_one`, and
     `mCycle_le_190536_ne_79335_158670_all_one_zero_pnt` — killing `K = 126,803`, `K = 174,271`,
     and EVERY odd-step length up to `190,536` except `{79,335, 158,670}`!
3. **Sharpened Two-Billion Multi-Million Odd-Step `m`-Wave ZERO-PNT Hierarchy**:
   - `m ≤ 7,869 → C.K ≤ 190,536` (`three_x_plus_one_m_le_7869_le_190536_only_one`),
   - `m ≤ 138 → C.K ≤ 10,781,273` (`three_x_plus_one_m_le_138_le_10781273_only_one`),
   - `m ≤ 26 → C.K ≤ 64,497,106` (`three_x_plus_one_m_le_26_le_64497106_only_one`),
   - `m ≤ 18 → C.K ≤ 118,212,939` (`three_x_plus_one_m_le_18_le_118212939_only_one`),
   - `m ≤ 11 → C.K ≤ 171,928,772` (`171.9` MILLION ODD STEPS ZERO-PNT for ALL `m ≤ 11`!!
     `three_x_plus_one_m_le_11_le_171928772_only_one`, `mCycle_m_le_11_le_171928772_all_one_zero_pnt`).
4. **Master Capstone**: `one_hundred_ninety_thousand_five_hundred_thirty_four_and_two_billion_master`.
-/

@[expose] public section

open FiveAndSevenXOneTwoAndThreeCycles
open SixCyclesAndSevenXFiveCyclesZeroPNT
open BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT
open SeventyNineThousandThreeHundredThirtyFourOddStepAndOneBillionValleyZeroPNT
open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT
open ValleyTwoPowThirtyOnePartOneZeroPNT
open ValleyTwoPowThirtyOnePartTwoZeroPNT
open ValleyTwoPowThirtyOnePartThreeZeroPNT
open ValleyTwoPowThirtyOnePartFourZeroPNT
open ValleyTwoPowThirtyOnePartFiveZeroPNT
open ValleyTwoPowThirtyOnePartSixZeroPNT
open ValleyTwoPowThirtyOnePartSevenZeroPNT
open ValleyTwoPowThirtyOnePartEightZeroPNT
open ValleyTwoPowThirtyOnePartNineZeroPNT
open ValleyTwoPowThirtyOnePartTenZeroPNT
open ValleyTwoPowThirtyOnePartElevenZeroPNT
open ValleyTwoPowThirtyOnePartTwelveZeroPNT

namespace OneHundredNinetyThousandFiveHundredThirtyFourOddStepAndTwoBillionValleyZeroPNT

/-! ## §1. Complete `W = 30` Root Assembly (`[2^30 .. 2^31)`) -/

section TwoPowThirtyOneRoot

private theorem w30_root_ok : checkTerras10BitTree 25 26 2 1073741825 3 1610612738 = true :=
  (checkTerras10BitTree_step_even_prune 25 25 2 1073741825 3 1610612738 rfl rfl rfl
    (checkTerras10BitTree_step_even 25 24 4 1073741827 9 2415919112 rfl
    (checkTerras10BitTree_step_even_prune 25 23 8 1073741827 9 1207959556 rfl rfl rfl
    (checkTerras10BitTree_step_even_prune 25 22 16 1073741835 27 1811939348 rfl rfl rfl
    (checkTerras10BitTree_step_odd 25 21 32 1073741851 81 2717909063 rfl
    (checkTerras10BitTree_step_odd 25 20 64 1073741851 243 4076863595 rfl
    (checkTerras10BitTree_step_odd 25 19 128 1073741851 729 6115295393 rfl
    (checkTerras10BitTree_step_even 25 18 256 1073741851 2187 9172943090 rfl
    w30_br_8
    w30_br_149)
    w30_br_421)
    w30_br_606)
    w30_br_792)))
    (checkTerras10BitTree_step_even 25 23 8 1073741831 27 3623878682 rfl
    (checkTerras10BitTree_step_odd_prune 25 22 16 1073741831 27 1811939341 rfl rfl rfl
    (checkTerras10BitTree_step_even 25 21 32 1073741831 81 2717909012 rfl
    w30_br_982
    (checkTerras10BitTree_step_even 25 20 64 1073741863 243 4076863640 rfl
    w30_br_1170
    (checkTerras10BitTree_step_odd 25 19 128 1073741927 729 6115295825 rfl
    (checkTerras10BitTree_step_even 25 18 256 1073741927 2187 9172943738 rfl
    w30_br_1358
    w30_br_1499)
    w30_br_1771))))
    (checkTerras10BitTree_step_even 25 22 16 1073741839 81 5435818064 rfl
    (checkTerras10BitTree_step_even 25 21 32 1073741839 81 2717909032 rfl
    w30_br_1958
    (checkTerras10BitTree_step_even 25 20 64 1073741871 243 4076863670 rfl
    w30_br_2146
    (checkTerras10BitTree_step_even 25 19 128 1073741935 729 6115295870 rfl
    w30_br_2333
    (checkTerras10BitTree_step_odd 25 18 256 1073742063 2187 9172944899 rfl
    w30_br_2519
    w30_br_2791))))
    (checkTerras10BitTree_step_even 25 21 32 1073741855 243 8153727218 rfl
    (checkTerras10BitTree_step_odd 25 20 64 1073741855 243 4076863609 rfl
    (checkTerras10BitTree_step_even 25 19 128 1073741855 729 6115295414 rfl
    w30_br_2935
    (checkTerras10BitTree_step_odd 25 18 256 1073741983 2187 9172944215 rfl
    w30_br_3121
    w30_br_3393))
    w30_br_3534)
    (checkTerras10BitTree_step_even 25 20 64 1073741887 729 12230591192 rfl
    (checkTerras10BitTree_step_even 25 19 128 1073741887 729 6115295596 rfl
    w30_br_3722
    (checkTerras10BitTree_step_even 25 18 256 1073742015 2187 9172944488 rfl
    w30_br_3908
    w30_br_4049))
    (checkTerras10BitTree_step_even 25 19 128 1073741951 2187 18345887882 rfl
    (checkTerras10BitTree_step_odd 25 18 256 1073741951 2187 9172943941 rfl
    w30_br_4323
    w30_br_4595)
    (checkTerras10BitTree_step_even 25 18 256 1073742079 6561 27518835104 rfl
    w30_br_4737
    (checkTerras10BitTree_step_even 25 17 512 1073742335 19683 41278262498 rfl
    w30_br_5010
    w30_br_5183)))))))))

/-- **TWO-BILLION VALLEY FLOOR (`2^31 = 2,147,483,648`)**:
    Every nontrivial `3x + 1` cycle `C : AxbMCycle 3 1 m` has minimal valley `≥ 2,147,483,648`. -/
theorem three_x_plus_one_valley_ge_2147483648 {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m)
    (hmin : ∀ i, C.t i₀ ≤ C.t i) (hne : C.t i₀ ≠ 1) : 2147483648 ≤ C.t i₀ := by
  have hge30 := three_x_plus_one_valley_ge_1073741824 C i₀ hmin hne
  by_contra hlt
  exact valley_block_clear_of_terras10Tree C i₀ hmin 25 30 1073741824
    (by decide) (by decide) hge30 (by omega) w30_root_ok

/-- Direct `MCycle` lift of the Two-Billion (`2^31 = 2,147,483,648`) valley floor. -/
theorem mCycle_valley_ge_2147483648 {m : ℕ} (C : MCycle m) (i₀ : Fin m)
    (hmin : ∀ i, C.x i₀ ≤ C.x i) (hne : C.x i₀ ≠ 1) : 2147483648 ≤ C.x i₀ :=
  three_x_plus_one_valley_ge_2147483648 (mCycle_to_axbMCycle C) i₀ hmin hne

end TwoPowThirtyOneRoot

/-! ## §2. `190,534 / 190,536` Odd-Step Elimination & `171.9M` `m`-Wave Hierarchy -/

section OneHundredNinetyThousandAndMWave

/-- **UNCONDITIONAL ZERO-PNT `190,534 / 190,536` ODD-STEP ELIMINATION**:
    Every `3x + 1` cycle `C : AxbMCycle 3 1 m` with `C.K ≤ 190,536`, `C.K ≠ 79,335`, and `C.K ≠ 158,670`
    (killing `K = 126,803`, `K = 174,271`, and `190,534 / 190,536` odd-step lengths!) satisfies `∀ i, C.t i = 1`. -/
theorem three_x_plus_one_le_190536_ne_79335_158670_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hK : C.K ≤ 190536) (hne1 : C.K ≠ 79335) (hne2 : C.K ≠ 158670) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge := three_x_plus_one_valley_ge_2147483648 C i₀ hmin hne
    exact birkhoff306_no_cycle_le_190536_ne_79335_158670_of_valley_ge_2pow31 C
      (fun i => le_trans hge (hmin i)) hK hne1 hne2
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- Every odd iterate along every `3x + 1` cycle with `C.K ≤ 190,536, C.K ∉ {79335, 158670}` equals `1`. -/
theorem three_x_plus_one_le_190536_ne_79335_158670_all_iterates_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hK : C.K ≤ 190536) (hne1 : C.K ≠ 79335) (hne2 : C.K ≠ 158670) :
    ∀ i, C.t i = 1 ∧ C.k i = 1 ∧ C.l i = 1 := by
  have hall := three_x_plus_one_le_190536_ne_79335_158670_only_one C hK hne1 hne2
  intro i
  have hstep := step_3p1_1 C i (hall i)
  exact ⟨hall i, hstep.1, hstep.2.1⟩

/-- Direct `MCycle` lift of the unconditional ZERO-PNT `190,534 / 190,536` odd-step elimination theorem. -/
theorem mCycle_le_190536_ne_79335_158670_all_one_zero_pnt {m : ℕ} (C : MCycle m)
    (hK : C.K ≤ 190536) (hne1 : C.K ≠ 79335) (hne2 : C.K ≠ 158670) : ∀ i, C.x i = 1 :=
  three_x_plus_one_le_190536_ne_79335_158670_only_one (mCycle_to_axbMCycle C) hK hne1 hne2

/-- **Unconditional ZERO-PNT `m ≤ 7,869`, `1 ≤ C.K ≤ 190,536`**. -/
theorem three_x_plus_one_m_le_7869_le_190536_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 7869) (hK : C.K ≤ 190536) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge := three_x_plus_one_valley_ge_2147483648 C i₀ hmin hne
    exact m_wave_no_cycle_m_le_7869_le_190536_of_valley_ge_2pow31 C (fun i => le_trans hge (hmin i)) hm hK
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Unconditional ZERO-PNT `m ≤ 138`, `1 ≤ C.K ≤ 10,781,273` (`10.78M`)**. -/
theorem three_x_plus_one_m_le_138_le_10781273_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 138) (hK : C.K ≤ 10781273) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge := three_x_plus_one_valley_ge_2147483648 C i₀ hmin hne
    exact m_wave_no_cycle_m_le_138_le_10781273_of_valley_ge_2pow31 C (fun i => le_trans hge (hmin i)) hm hK
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Unconditional ZERO-PNT `m ≤ 26`, `1 ≤ C.K ≤ 64,497,106` (`64.5M`)**. -/
theorem three_x_plus_one_m_le_26_le_64497106_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 26) (hK : C.K ≤ 64497106) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge := three_x_plus_one_valley_ge_2147483648 C i₀ hmin hne
    exact m_wave_no_cycle_m_le_26_le_64497106_of_valley_ge_2pow31 C (fun i => le_trans hge (hmin i)) hm hK
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Unconditional ZERO-PNT `m ≤ 18`, `1 ≤ C.K ≤ 118,212,939` (`118.2M`)**. -/
theorem three_x_plus_one_m_le_18_le_118212939_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 18) (hK : C.K ≤ 118212939) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge := three_x_plus_one_valley_ge_2147483648 C i₀ hmin hne
    exact m_wave_no_cycle_m_le_18_le_118212939_of_valley_ge_2pow31 C (fun i => le_trans hge (hmin i)) hm hK
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Unconditional ZERO-PNT `m ≤ 11`, `1 ≤ C.K ≤ 171,928,772` (`171.9` MILLION ODD STEPS FOR ALL `m ≤ 11`!!)**. -/
theorem three_x_plus_one_m_le_11_le_171928772_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 11) (hK : C.K ≤ 171928772) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge := three_x_plus_one_valley_ge_2147483648 C i₀ hmin hne
    exact m_wave_no_cycle_m_le_11_le_171928772_of_valley_ge_2pow31 C (fun i => le_trans hge (hmin i)) hm hK
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- Direct `MCycle` lift of the `171.9` million odd-step `m ≤ 11` ZERO-PNT elimination theorem. -/
theorem mCycle_m_le_11_le_171928772_all_one_zero_pnt {m : ℕ} (C : MCycle m)
    (hm : m ≤ 11) (hK : C.K ≤ 171928772) : ∀ i, C.x i = 1 :=
  three_x_plus_one_m_le_11_le_171928772_only_one (mCycle_to_axbMCycle C) hm hK

end OneHundredNinetyThousandAndMWave

/-! ## §3. Master Capstone -/

/-- Master capstone unifying the Two-Billion (`2^31 = 2,147,483,648`) valley floor, the unconditional
    ZERO-PNT `190,534 / 190,536` odd-step cycle elimination (`C.K ≠ 79,335, 158,670`), and the
    `m ≤ 11` `171.9` million odd-step elimination hierarchy. -/
theorem one_hundred_ninety_thousand_five_hundred_thirty_four_and_two_billion_master :
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m), (∀ i, C.t i₀ ≤ C.t i) → C.t i₀ ≠ 1 → 2147483648 ≤ C.t i₀) ∧
    (∀ {m : ℕ} (C : MCycle m) (i₀ : Fin m), (∀ i, C.x i₀ ≤ C.x i) → C.x i₀ ≠ 1 → 2147483648 ≤ C.x i₀) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), C.K ≤ 190536 → C.K ≠ 79335 → C.K ≠ 158670 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : MCycle m), C.K ≤ 190536 → C.K ≠ 79335 → C.K ≠ 158670 → ∀ i, C.x i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 7869 → C.K ≤ 190536 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 138 → C.K ≤ 10781273 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 26 → C.K ≤ 64497106 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 18 → C.K ≤ 118212939 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 11 → C.K ≤ 171928772 → ∀ i, C.t i = 1) :=
  ⟨fun C i₀ hmin hne => three_x_plus_one_valley_ge_2147483648 C i₀ hmin hne,
   fun C i₀ hmin hne => mCycle_valley_ge_2147483648 C i₀ hmin hne,
   fun C hK h1 h2 => three_x_plus_one_le_190536_ne_79335_158670_only_one C hK h1 h2,
   fun C hK h1 h2 => mCycle_le_190536_ne_79335_158670_all_one_zero_pnt C hK h1 h2,
   fun C hm hK => three_x_plus_one_m_le_7869_le_190536_only_one C hm hK,
   fun C hm hK => three_x_plus_one_m_le_138_le_10781273_only_one C hm hK,
   fun C hm hK => three_x_plus_one_m_le_26_le_64497106_only_one C hm hK,
   fun C hm hK => three_x_plus_one_m_le_18_le_118212939_only_one C hm hK,
   fun C hm hK => three_x_plus_one_m_le_11_le_171928772_only_one C hm hK⟩

end OneHundredNinetyThousandFiveHundredThirtyFourOddStepAndTwoBillionValleyZeroPNT

end
