module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT
public import Collatz.OneHundredNinetyThousandFiveHundredThirtyFourOddStepAndTwoBillionValleyZeroPNT
public import Collatz.ValleyThreeBillionPartOneZeroPNT
public import Collatz.ValleyThreeBillionPartTwoZeroPNT
public import Collatz.ValleyThreeBillionPartThreeZeroPNT
public import Collatz.ValleyThreeBillionPartFourZeroPNT
public import Collatz.ValleyThreeBillionPartFiveZeroPNT
public import Collatz.ValleyThreeBillionPartSixZeroPNT
public import Collatz.ValleyThreeBillionPartSevenZeroPNT
public import Collatz.ValleyThreeBillionPartEightZeroPNT
public import Collatz.ValleyThreeBillionPartNineZeroPNT
public import Collatz.ValleyThreeBillionPartTenZeroPNT
public import Collatz.ValleyThreeBillionPartElevenZeroPNT
public import Collatz.ValleyThreeBillionPartTwelveZeroPNT
public import Collatz.BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT
public import Collatz.EightThousandTwoHundredEightyFiveOddStepMod32768AndOneTwoFiveOneZeroPNT
public import Collatz.SixCyclesAndSevenXFiveCyclesZeroPNT
public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.MCycles
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Three-Billion (`3 · 2^30 = 3,221,225,472`) Valley Floor & Sharpened `m`-Wave ZERO-PNT Bounds

Completes the `W = 30` GMP-packed `T10` Dynamic Terras Bit-Tree across
`[2^31 = 2,147,483,648 .. 3 · 2^30 = 3,221,225,472)` (`+1,073,741,824` integers), proving
unconditionally with ZERO PNT, ZERO Baker/Rhin bounds, ZERO measure theory, and ZERO option overrides:
1. **Three-Billion Valley Floor (`3,221,225,472`)**: `three_x_plus_one_valley_ge_3221225472`
   and `mCycle_valley_ge_3221225472`.
2. **Sharpened Three-Billion `m`-Wave Multi-Million Bounds**:
   - `m ≤ 11,804 → C.K ≤ 190,536`,
   - `m ≤ 207 → C.K ≤ 10,781,273`,
   - `m ≤ 39 → C.K ≤ 64,497,106`,
   - `m ≤ 28 → C.K ≤ 118,212,939`,
   - `m ≤ 16 → C.K ≤ 171,928,772` (`171.9M` odd steps for ALL `m ≤ 16`!).
3. **Master Capstone**: `three_billion_valley_and_m_wave_master`.
-/

@[expose] public section

open FiveAndSevenXOneTwoAndThreeCycles
open SixCyclesAndSevenXFiveCyclesZeroPNT
open EightThousandTwoHundredEightyFiveOddStepMod32768AndOneTwoFiveOneZeroPNT
open BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT
open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT
open OneHundredNinetyThousandFiveHundredThirtyFourOddStepAndTwoBillionValleyZeroPNT
open ValleyThreeBillionPartOneZeroPNT
open ValleyThreeBillionPartTwoZeroPNT
open ValleyThreeBillionPartThreeZeroPNT
open ValleyThreeBillionPartFourZeroPNT
open ValleyThreeBillionPartFiveZeroPNT
open ValleyThreeBillionPartSixZeroPNT
open ValleyThreeBillionPartSevenZeroPNT
open ValleyThreeBillionPartEightZeroPNT
open ValleyThreeBillionPartNineZeroPNT
open ValleyThreeBillionPartTenZeroPNT
open ValleyThreeBillionPartElevenZeroPNT
open ValleyThreeBillionPartTwelveZeroPNT

namespace ThreeBillionValleyZeroPNT

section ThreeBillionRoot

private theorem w30_3b_root_ok : checkTerras10BitTree 25 26 2 2147483649 3 3221225474 = true :=
  (checkTerras10BitTree_step_even_prune 25 25 2 2147483649 3 3221225474 rfl rfl rfl
    (checkTerras10BitTree_step_even 25 24 4 2147483651 9 4831838216 rfl
    (checkTerras10BitTree_step_even_prune 25 23 8 2147483651 9 2415919108 rfl rfl rfl
    (checkTerras10BitTree_step_even_prune 25 22 16 2147483659 27 3623878676 rfl rfl rfl
    (checkTerras10BitTree_step_odd 25 21 32 2147483675 81 5435818055 rfl
    (checkTerras10BitTree_step_odd 25 20 64 2147483675 243 8153727083 rfl
    (checkTerras10BitTree_step_odd 25 19 128 2147483675 729 12230590625 rfl
    (checkTerras10BitTree_step_even 25 18 256 2147483675 2187 18345885938 rfl
    w30_3b_br_8
    (checkTerras10BitTree_step_even 25 17 512 2147483931 6561 27518832188 rfl
    w30_3b_br_150
    w30_3b_br_248))
    w30_3b_br_421)
    w30_3b_br_606)
    w30_3b_br_792)))
    (checkTerras10BitTree_step_even 25 23 8 2147483655 27 7247757338 rfl
    (checkTerras10BitTree_step_odd_prune 25 22 16 2147483655 27 3623878669 rfl rfl rfl
    (checkTerras10BitTree_step_even 25 21 32 2147483655 81 5435818004 rfl
    w30_3b_br_982
    (checkTerras10BitTree_step_even 25 20 64 2147483687 243 8153727128 rfl
    w30_3b_br_1170
    (checkTerras10BitTree_step_odd 25 19 128 2147483751 729 12230591057 rfl
    (checkTerras10BitTree_step_even 25 18 256 2147483751 2187 18345886586 rfl
    w30_3b_br_1358
    (checkTerras10BitTree_step_even 25 17 512 2147484007 6561 27518833160 rfl
    w30_3b_br_1500
    w30_3b_br_1598))
    w30_3b_br_1771))))
    (checkTerras10BitTree_step_even 25 22 16 2147483663 81 10871636048 rfl
    (checkTerras10BitTree_step_even 25 21 32 2147483663 81 5435818024 rfl
    w30_3b_br_1958
    (checkTerras10BitTree_step_even 25 20 64 2147483695 243 8153727158 rfl
    w30_3b_br_2146
    (checkTerras10BitTree_step_even 25 19 128 2147483759 729 12230591102 rfl
    w30_3b_br_2333
    (checkTerras10BitTree_step_odd 25 18 256 2147483887 2187 18345887747 rfl
    (checkTerras10BitTree_step_odd 25 17 512 2147483887 6561 27518831621 rfl
    w30_3b_br_2520
    w30_3b_br_2693)
    w30_3b_br_2791))))
    (checkTerras10BitTree_step_even 25 21 32 2147483679 243 16307454194 rfl
    (checkTerras10BitTree_step_odd 25 20 64 2147483679 243 8153727097 rfl
    (checkTerras10BitTree_step_even 25 19 128 2147483679 729 12230590646 rfl
    w30_3b_br_2935
    (checkTerras10BitTree_step_odd 25 18 256 2147483807 2187 18345887063 rfl
    (checkTerras10BitTree_step_odd 25 17 512 2147483807 6561 27518830595 rfl
    w30_3b_br_3122
    w30_3b_br_3295)
    w30_3b_br_3393))
    w30_3b_br_3534)
    (checkTerras10BitTree_step_even 25 20 64 2147483711 729 24461181656 rfl
    (checkTerras10BitTree_step_even 25 19 128 2147483711 729 12230590828 rfl
    w30_3b_br_3722
    (checkTerras10BitTree_step_even 25 18 256 2147483839 2187 18345887336 rfl
    w30_3b_br_3908
    (checkTerras10BitTree_step_odd 25 17 512 2147484095 6561 27518834285 rfl
    w30_3b_br_4050
    w30_3b_br_4223)))
    (checkTerras10BitTree_step_even 25 19 128 2147483775 2187 36691773578 rfl
    (checkTerras10BitTree_step_odd 25 18 256 2147483775 2187 18345886789 rfl
    (checkTerras10BitTree_step_even 25 17 512 2147483775 6561 27518830184 rfl
    w30_3b_br_4324
    w30_3b_br_4422)
    w30_3b_br_4595)
    (checkTerras10BitTree_step_even 25 18 256 2147483903 6561 55037663648 rfl
    (checkTerras10BitTree_step_even 25 17 512 2147483903 6561 27518831824 rfl
    w30_3b_br_4738
    w30_3b_br_4836)
    (checkTerras10BitTree_step_even 25 17 512 2147484159 19683 82556505314 rfl
    w30_3b_br_5010
    (checkTerras10BitTree_step_even 25 16 1024 2147484671 59049 123834787496 rfl
    w30_3b_br_5184
    w30_3b_br_5291))))))))))

/-- **THREE-BILLION VALLEY FLOOR (`3 · 2^30 = 3,221,225,472`)**:
    Every nontrivial `3x + 1` cycle `C : AxbMCycle 3 1 m` has minimal valley `≥ 3,221,225,472`. -/
theorem three_x_plus_one_valley_ge_3221225472 {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m)
    (hmin : ∀ i, C.t i₀ ≤ C.t i) (hne : C.t i₀ ≠ 1) : 3221225472 ≤ C.t i₀ := by
  have hge31 := three_x_plus_one_valley_ge_2147483648 C i₀ hmin hne
  by_contra hlt
  exact valley_block_clear_of_terras10Tree C i₀ hmin 25 30 2147483648
    (by decide) (by decide) hge31 (by omega) w30_3b_root_ok

/-- Direct `MCycle` lift of the Three-Billion (`3,221,225,472`) valley floor. -/
theorem mCycle_valley_ge_3221225472 {m : ℕ} (C : MCycle m) (i₀ : Fin m)
    (hmin : ∀ i, C.x i₀ ≤ C.x i) (hne : C.x i₀ ≠ 1) : 3221225472 ≤ C.x i₀ :=
  three_x_plus_one_valley_ge_3221225472 (mCycle_to_axbMCycle C) i₀ hmin hne

end ThreeBillionRoot

section ThreeBillionMWave

/-- **Unconditional ZERO-PNT `m ≤ 11,804`, `1 ≤ C.K ≤ 190,536`**. -/
theorem three_x_plus_one_m_le_11804_le_190536_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 11804) (hK : C.K ≤ 190536) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge := three_x_plus_one_valley_ge_3221225472 C i₀ hmin hne
    by_cases h79 : C.K ≤ 79334
    · exact birkhoff53_no_cycle_le_79334_of_valley_ge_2pow30 C (fun i => le_trans (by omega) (hmin i)) h79
    · have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
      have hmR : (m : ℝ) ≤ 11804 := by exact_mod_cast hm
      exact m_wave_farey_step C (by decide) (fun i => le_trans hge (hmin i))
        176251 111202 125743 79335 (by decide) (by norm_num)
        (by push_cast; linarith [h2.2, h3.1]) (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Unconditional ZERO-PNT `m ≤ 207`, `1 ≤ C.K ≤ 10,781,273` (`10.78M`)**. -/
theorem three_x_plus_one_m_le_207_le_10781273_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 207) (hK : C.K ≤ 10781273) : ∀ i, C.t i = 1 := by
  by_cases h190 : C.K ≤ 190536
  · exact three_x_plus_one_m_le_11804_le_190536_only_one C (by omega) h190
  · obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have h1 : C.t i₀ = 1 := by
      by_contra hne
      have hge := three_x_plus_one_valley_ge_3221225472 C i₀ hmin hne
      have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
      have hmR : (m : ℝ) ≤ 207 := by exact_mod_cast hm
      exact m_wave_farey_step C (by decide) (fun i => le_trans hge (hmin i))
        16785921 10590737 301994 190537 (by decide) (by norm_num)
        (by push_cast; linarith [h2.2, h3.1]) (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)
    exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Unconditional ZERO-PNT `m ≤ 39`, `1 ≤ C.K ≤ 64,497,106` (`64.5M`)**. -/
theorem three_x_plus_one_m_le_39_le_64497106_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 39) (hK : C.K ≤ 64497106) : ∀ i, C.t i = 1 := by
  by_cases h10m : C.K ≤ 10781273
  · exact three_x_plus_one_m_le_207_le_10781273_only_one C (by omega) h10m
  · obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have h1 : C.t i₀ = 1 := by
      by_contra hne
      have hge := three_x_plus_one_valley_ge_3221225472 C i₀ hmin hne
      have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
      have hmR : (m : ℝ) ≤ 39 := by exact_mod_cast hm
      exact m_wave_farey_step C (by decide) (fun i => le_trans hge (hmin i))
        85137581 53715833 17087915 10781274 (by decide) (by norm_num)
        (by push_cast; linarith [h2.2, h3.1]) (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)
    exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Unconditional ZERO-PNT `m ≤ 28`, `1 ≤ C.K ≤ 118,212,939` (`118.2M`)**. -/
theorem three_x_plus_one_m_le_28_le_118212939_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 28) (hK : C.K ≤ 118212939) : ∀ i, C.t i = 1 := by
  by_cases h64m : C.K ≤ 64497106
  · exact three_x_plus_one_m_le_39_le_64497106_only_one C (by omega) h64m
  · obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have h1 : C.t i₀ = 1 := by
      by_contra hne
      have hge := three_x_plus_one_valley_ge_3221225472 C i₀ hmin hne
      have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
      have hmR : (m : ℝ) ≤ 28 := by exact_mod_cast hm
      exact m_wave_farey_step C (by decide) (fun i => le_trans hge (hmin i))
        85137581 53715833 102225496 64497107 (by decide) (by norm_num)
        (by push_cast; linarith [h2.2, h3.1]) (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)
    exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- **Unconditional ZERO-PNT `m ≤ 16`, `1 ≤ C.K ≤ 171,928,772` (`171.9M` odd steps for ALL `m ≤ 16`!!)**. -/
theorem three_x_plus_one_m_le_16_le_171928772_only_one {m : ℕ} (C : AxbMCycle 3 1 m)
    (hm : m ≤ 16) (hK : C.K ≤ 171928772) : ∀ i, C.t i = 1 := by
  by_cases h118m : C.K ≤ 118212939
  · exact three_x_plus_one_m_le_28_le_118212939_only_one C (by omega) h118m
  · obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have h1 : C.t i₀ = 1 := by
      by_contra hne
      have hge := three_x_plus_one_valley_ge_3221225472 C i₀ hmin hne
      have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
      have hmR : (m : ℝ) ≤ 16 := by exact_mod_cast hm
      exact m_wave_farey_step C (by decide) (fun i => le_trans hge (hmin i))
        85137581 53715833 187363077 118212940 (by decide) (by norm_num)
        (by push_cast; linarith [h2.2, h3.1]) (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)
    exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- Direct `MCycle` lift of the `171.9M` odd-step `m ≤ 16` ZERO-PNT elimination theorem. -/
theorem mCycle_m_le_16_le_171928772_all_one_zero_pnt {m : ℕ} (C : MCycle m)
    (hm : m ≤ 16) (hK : C.K ≤ 171928772) : ∀ i, C.x i = 1 :=
  three_x_plus_one_m_le_16_le_171928772_only_one (mCycle_to_axbMCycle C) hm hK

/-- Master capstone for the Three-Billion (`3,221,225,472`) valley floor & `m`-wave hierarchy. -/
theorem three_billion_valley_and_m_wave_master :
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m), (∀ i, C.t i₀ ≤ C.t i) → C.t i₀ ≠ 1 → 3221225472 ≤ C.t i₀) ∧
    (∀ {m : ℕ} (C : MCycle m) (i₀ : Fin m), (∀ i, C.x i₀ ≤ C.x i) → C.x i₀ ≠ 1 → 3221225472 ≤ C.x i₀) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 11804 → C.K ≤ 190536 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 207 → C.K ≤ 10781273 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 39 → C.K ≤ 64497106 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 28 → C.K ≤ 118212939 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), m ≤ 16 → C.K ≤ 171928772 → ∀ i, C.t i = 1) :=
  ⟨fun C i₀ hmin hne => three_x_plus_one_valley_ge_3221225472 C i₀ hmin hne,
   fun C i₀ hmin hne => mCycle_valley_ge_3221225472 C i₀ hmin hne,
   fun C hm hK => three_x_plus_one_m_le_11804_le_190536_only_one C hm hK,
   fun C hm hK => three_x_plus_one_m_le_207_le_10781273_only_one C hm hK,
   fun C hm hK => three_x_plus_one_m_le_39_le_64497106_only_one C hm hK,
   fun C hm hK => three_x_plus_one_m_le_28_le_118212939_only_one C hm hK,
   fun C hm hK => three_x_plus_one_m_le_16_le_171928772_only_one C hm hK⟩

end ThreeBillionMWave

end ThreeBillionValleyZeroPNT

end
