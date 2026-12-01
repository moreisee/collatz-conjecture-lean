module

public import Collatz.ParameterizedOddACycleEliminationZeroPNT
public import Collatz.NineAndSevenXMinusHigherCyclesZeroPNT
public import Collatz.SixCyclesAndSevenXFiveCyclesZeroPNT
public import Collatz.SubsteppedSixFactorRhinLog23
public import Collatz.EffectiveLog2357AndSevenXOneCycles
public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.Log23CF
public import Collatz.MCycles
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Next-Wave ZERO-PNT `3x+1 m=11,12`, `9± m=7`, `11+ m=7`, `15± m=6`, `43..49 m=4` & `61..101 m=1..3`

This module proves **100% unconditionally** — with **ZERO PNT**, **ZERO Baker**,
**ZERO `N₀` bounded `ReachesOne` sieve**, **ZERO compiler option overrides**, and
**ONLY committed `87f5373` dependencies**:

1. **§1. `3x + 1`, `m = 11` & `m = 12` (ZERO-`N₀`-sieve via `SubsteppedSixFactorRhinLog23` Family A)**:
   - `m = 11`: `K_max ≤ 45,124 → K ≤ 4,175` (`2` Farey brackets) `→ T_max+ < 13,683` (`39` steps, `3 ∤ x`):
     ONLY `11×{1}` on `AxbMCycle 3 1 11` and `MCycle 11`, ZERO primitive `11`-cycles;
   - `m = 12`: `K_max ≤ 74,423 → K ≤ 6,418` (`3` Farey brackets) `→ T_max+ < 19,068` (`41` steps, `3 ∤ x`):
     ONLY `12×{1}` on `AxbMCycle 3 1 12` and `MCycle 12`, ZERO primitive `12`-cycles.
2. **§2. Multi-Modulus Jumps & Higher Route-C**:
   - `9x ± 1, m = 7` (`SubsteppedSixFactorRhinLog23` FamA on `2K`, `K_max ≤ 295,658 → K' ≤ 28,522`, `3 ∤ x`):
     `9x + 1` **EMPTY (`False`)**, `9x - 1` ONLY `7×{1}` + ZERO primitive `7`-cycles;
   - `11x + 1, m = 7` (Route-C `B = 4, E = 54`, `T+ < 20,355`): **EMPTY (`False`)**;
   - `15x ± 1, m = 6` (`15x + 1`: ONLY `6×{1}` + ZERO primitive `6`-cycles; `15x - 1`: **EMPTY**);
   - `a ∈ {43, 45, 47, 49}, m = 4` (`8` sign-cases): ALL `8` **100% EMPTY (`False`)**.
3. **§3. Complete Odd-Moduli Route-C Census `a ∈ [61..101]`, `m = 1, 2, 3` (`21` Moduli, `126` Sign-Cases)**:
   - `63x + 1` (`m = 1..3`) ONLY `m×{1}`; `65x - 1` (`m = 1..3`) ONLY `m×{1}`;
   - ALL OTHER `120` sign-cases **100% EMPTY (`False`)**.
4. **§4. Master Capstone**: `eleven_twelve_cycles_and_sixty_one_to_hundred_one_zero_pnt_master`.
-/

@[expose] public section

open scoped BigOperators
open FiveAndSevenXOneTwoAndThreeCycles
open ParameterizedOddACycleEliminationZeroPNT

namespace ElevenTwelveCyclesAndSixtyOneToHundredOneZeroPNT

/-! ## §0. Shared Fuel-Indexed Fast Verifier, Divisibility & 45-Digit Log Engine -/

section SharedHelpers

/-- Universal `3 ∤ t_i` divisibility barrier whenever `3 ∣ a` (`a` odd, `b = ±1`). -/
theorem cycle_not_dvd_three {a m : ℕ} {b : ℤ} (ha_odd : a % 2 = 1) (ha3 : 3 ∣ a) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i : Fin m) : ¬ (3 ∣ C.t i) := by
  obtain ⟨i₀, hi₀⟩ := (nextIdx_bijective C.hm).surjective i
  have hpeak := C.peak_eq_pow_mul_next i₀
  rw [hi₀] at hpeak
  have hk1 : 1 ≤ C.k i₀ := C.hk_pos i₀
  set k' := C.k i₀ - 1
  have hk_eq : C.k i₀ = k' + 1 := by omega
  have hodd : compIterPM a b k' (C.t i₀) % 2 = 1 := C.hodd i₀ k' (by omega)
  have hstep := compStepPM_odd_int ha_odd hodd hb
  have hpeak' : compStepPM a b (compIterPM a b k' (C.t i₀)) = 2 ^ C.l i₀ * C.t i := by
    rw [← compIterPM_succ, ← hk_eq]; exact hpeak
  rw [hpeak'] at hstep
  rintro ⟨q, hq⟩
  rcases ha3 with ⟨a', rfl⟩
  rw [hq] at hstep
  push_cast at hstep
  have hL : 2 * ((2 : ℤ) ^ C.l i₀ * (3 * (q : ℤ))) = 3 * (2 * (2 : ℤ) ^ C.l i₀ * (q : ℤ)) := by ring
  have hR : 3 * (a' : ℤ) * (compIterPM (3 * a') b k' (C.t i₀) : ℤ) =
      3 * ((a' : ℤ) * (compIterPM (3 * a') b k' (C.t i₀) : ℤ)) := by ring
  rw [hL, hR] at hstep
  rcases hb with rfl | rfl <;> omega

private theorem log_le_of_smooth_frac {M : ℝ} (hM : 0 < M)
    (a2 a3 a5 a7 b2 b3 b5 b7 : ℕ)
    (hcmp : M * ((2 : ℝ) ^ b2 * (3 : ℝ) ^ b3 * (5 : ℝ) ^ b5 * (7 : ℝ) ^ b7) ≤
      (2 : ℝ) ^ a2 * (3 : ℝ) ^ a3 * (5 : ℝ) ^ a5 * (7 : ℝ) ^ a7) :
    Real.log M ≤ ((a2 : ℝ) - (b2 : ℝ)) * Real.log 2 + ((a3 : ℝ) - (b3 : ℝ)) * Real.log 3 +
      ((a5 : ℝ) - (b5 : ℝ)) * Real.log 5 + ((a7 : ℝ) - (b7 : ℝ)) * Real.log 7 := by
  have hden_pos : 0 < (2 : ℝ) ^ b2 * (3 : ℝ) ^ b3 * (5 : ℝ) ^ b5 * (7 : ℝ) ^ b7 := by positivity
  have hdiv : M ≤ ((2 : ℝ) ^ a2 * (3 : ℝ) ^ a3 * (5 : ℝ) ^ a5 * (7 : ℝ) ^ a7) /
      ((2 : ℝ) ^ b2 * (3 : ℝ) ^ b3 * (5 : ℝ) ^ b5 * (7 : ℝ) ^ b7) :=
    (le_div_iff₀ hden_pos).mpr hcmp
  have hlog := Real.log_le_log hM hdiv
  rw [Real.log_div (by positivity) (ne_of_gt hden_pos),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  linarith

private theorem Kprime_pos_of_cycle {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) :
    1 ≤ C.K / Nat.gcd C.S C.K := by
  have hK_pos : 1 ≤ C.K := C.K_pos
  have hmul : C.K = Nat.gcd C.S C.K * (C.K / Nat.gcd C.S C.K) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right C.S C.K)).symm
  exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)

/-- Certified 45-digit bracket for `Real.log 9` (`2 * log 3`). -/
theorem log9_45 :
    ((2197224577336219382790490473845051409294981114 : ℝ) / (SCALE45 : ℝ)) < Real.log 9 ∧ Real.log 9 < ((2197224577336219382790490473845051409294981116 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have h3 := log3_45
  unfold SCALE45 at h3 ⊢
  constructor <;> linarith [h3.1, h3.2]

/-- Certified 45-digit bracket for `Real.log 43` (via `atanh(1/3697)` on `1849/1848`). -/
theorem log43_45 :
    ((3761200115693562423472842513345847035559136178 : ℝ) / (SCALE45 : ℝ)) < Real.log 43 ∧ Real.log 43 < ((3761200115693562423472842513345847035559136190 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 3697) (by norm_num) (by norm_num) 7
    (lo := (540979185495378131447103986329632785489825 : ℚ) / (SCALE45 : ℚ))
    (hi := (540979185495378131447103986329632785489826 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 3697 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 3697 : ℚ) : ℝ)) = (1849 : ℝ) / 1848 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (1849 : ℝ) = 2 * Real.log 43 := by
    rw [show (1849 : ℝ) = (43 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (1848 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 7 + Real.log 11 := by
    rw [show (1848 : ℝ) = ((2 : ℝ) ^ 3) * (3 : ℝ) * (7 : ℝ) * (11 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h7 := log7_45; have h11 := log11_45;
  unfold SCALE45 at hr h2 h3 h7 h11 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h7.1, h7.2, h11.1, h11.2]

/-- Certified 45-digit bracket for `Real.log 47` (via `atanh(1/4417)` on `2209/2208`). -/
theorem log47_45 :
    ((3850147601710058586820950669772173708896050498 : ℝ) / (SCALE45 : ℝ)) < Real.log 47 ∧ Real.log 47 < ((3850147601710058586820950669772173708896050506 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 4417) (by norm_num) (by norm_num) 6
    (lo := (452796023131244353742663520742754324729459 : ℚ) / (SCALE45 : ℚ))
    (hi := (452796023131244353742663520742754324729460 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 4417 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 4417 : ℚ) : ℝ)) = (2209 : ℝ) / 2208 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (2209 : ℝ) = 2 * Real.log 47 := by
    rw [show (2209 : ℝ) = (47 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (2208 : ℝ) = 5 * Real.log 2 + Real.log 3 + Real.log 23 := by
    rw [show (2208 : ℝ) = ((2 : ℝ) ^ 5) * (3 : ℝ) * (23 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h23 := log23_45;
  unfold SCALE45 at hr h2 h3 h23 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h23.1, h23.2]

/-- Certified 45-digit bracket for `Real.log 31` (via `atanh(1/1921)` on `961/960`). -/
theorem log31_45 :
    ((3433987204485146245929164324542357210449938925 : ℝ) / (SCALE45 : ℝ)) < Real.log 31 ∧ Real.log 31 < ((3433987204485146245929164324542357210449938935 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 1921) (by norm_num) (by norm_num) 7
    (lo := (1041124508410569358931350186941668273785142 : ℚ) / (SCALE45 : ℚ))
    (hi := (1041124508410569358931350186941668273785143 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 1921 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 1921 : ℚ) : ℝ)) = (961 : ℝ) / 960 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (961 : ℝ) = 2 * Real.log 31 := by
    rw [show (961 : ℝ) = (31 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (960 : ℝ) = 6 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (960 : ℝ) = ((2 : ℝ) ^ 6) * (3 : ℝ) * (5 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45;
  unfold SCALE45 at hr h2 h3 h5 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]

/-- Certified 45-digit bracket for `Real.log 61` (via `atanh(1/7441)` on `3721/3720`). -/
theorem log61_45 :
    ((4110873864173311248751389103425614746315681735 : ℝ) / (SCALE45 : ℝ)) < Real.log 61 ∧ Real.log 61 < ((4110873864173311248751389103425614746315681749 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 7441) (by norm_num) (by norm_num) 6
    (lo := (268781079430257325912947785629233781832240 : ℚ) / (SCALE45 : ℚ))
    (hi := (268781079430257325912947785629233781832241 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 7441 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 7441 : ℚ) : ℝ)) = (3721 : ℝ) / 3720 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (3721 : ℝ) = 2 * Real.log 61 := by
    rw [show (3721 : ℝ) = (61 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (3720 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 31 := by
    rw [show (3720 : ℝ) = ((2 : ℝ) ^ 3) * (3 : ℝ) * (5 : ℝ) * (31 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h31 := log31_45;
  unfold SCALE45 at hr h2 h3 h5 h31 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h31.1, h31.2]

/-- Certified 45-digit bracket for `Real.log 67` (via `atanh(1/8977)` on `4489/4488`). -/
theorem log67_45 :
    ((4204692619390966059670071996363722750566932898 : ℝ) / (SCALE45 : ℝ)) < Real.log 67 ∧ Real.log 67 < ((4204692619390966059670071996363722750566932908 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 8977) (by norm_num) (by norm_num) 6
    (lo := (222791579399875381724195592134256849964979 : ℚ) / (SCALE45 : ℚ))
    (hi := (222791579399875381724195592134256849964980 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 8977 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 8977 : ℚ) : ℝ)) = (4489 : ℝ) / 4488 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (4489 : ℝ) = 2 * Real.log 67 := by
    rw [show (4489 : ℝ) = (67 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (4488 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 11 + Real.log 17 := by
    rw [show (4488 : ℝ) = ((2 : ℝ) ^ 3) * (3 : ℝ) * (11 : ℝ) * (17 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h11 := log11_45; have h17 := log17_45;
  unfold SCALE45 at hr h2 h3 h11 h17 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h11.1, h11.2, h17.1, h17.2]

/-- Certified 45-digit bracket for `Real.log 71` (via `atanh(1/10081)` on `5041/5040`). -/
theorem log71_45 :
    ((4262679877041315421329454532513034096759576519 : ℝ) / (SCALE45 : ℝ)) < Real.log 71 ∧ Real.log 71 < ((4262679877041315421329454532513034096759576532 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 10081) (by norm_num) (by norm_num) 6
    (lo := (198393017216542493378028678943142759485316 : ℚ) / (SCALE45 : ℚ))
    (hi := (198393017216542493378028678943142759485317 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 10081 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 10081 : ℚ) : ℝ)) = (5041 : ℝ) / 5040 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (5041 : ℝ) = 2 * Real.log 71 := by
    rw [show (5041 : ℝ) = (71 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (5040 : ℝ) = 4 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (5040 : ℝ) = ((2 : ℝ) ^ 4) * ((3 : ℝ) ^ 2) * (5 : ℝ) * (7 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h7 := log7_45;
  unfold SCALE45 at hr h2 h3 h5 h7 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2]

/-- Certified 45-digit bracket for `Real.log 37` (via `atanh(1/2737)` on `1369/1368`). -/
theorem log37_45 :
    ((3610917912644224444368095671031447163900077582 : ℝ) / (SCALE45 : ℝ)) < Real.log 37 ∧ Real.log 37 < ((3610917912644224444368095671031447163900077591 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 2737) (by norm_num) (by norm_num) 7
    (lo := (730727105953117684977071955459677041294394 : ℚ) / (SCALE45 : ℚ))
    (hi := (730727105953117684977071955459677041294395 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 2737 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 2737 : ℚ) : ℝ)) = (1369 : ℝ) / 1368 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (1369 : ℝ) = 2 * Real.log 37 := by
    rw [show (1369 : ℝ) = (37 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (1368 : ℝ) = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 19 := by
    rw [show (1368 : ℝ) = ((2 : ℝ) ^ 3) * ((3 : ℝ) ^ 2) * (19 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h19 := log19_45;
  unfold SCALE45 at hr h2 h3 h19 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h19.1, h19.2]

/-- Certified 45-digit bracket for `Real.log 73` (via `atanh(1/10657)` on `5329/5328`). -/
theorem log73_45 :
    ((4290459441148391129092108857438542570904752840 : ℝ) / (SCALE45 : ℝ)) < Real.log 73 ∧ Real.log 73 < ((4290459441148391129092108857438542570904752849 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 10657) (by norm_num) (by norm_num) 6
    (lo := (187670076557193356703084167880296312446449 : ℚ) / (SCALE45 : ℚ))
    (hi := (187670076557193356703084167880296312446450 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 10657 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 10657 : ℚ) : ℝ)) = (5329 : ℝ) / 5328 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (5329 : ℝ) = 2 * Real.log 73 := by
    rw [show (5329 : ℝ) = (73 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (5328 : ℝ) = 4 * Real.log 2 + 2 * Real.log 3 + Real.log 37 := by
    rw [show (5328 : ℝ) = ((2 : ℝ) ^ 4) * ((3 : ℝ) ^ 2) * (37 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h37 := log37_45;
  unfold SCALE45 at hr h2 h3 h37 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h37.1, h37.2]

/-- Certified 45-digit bracket for `Real.log 79` (via `atanh(1/12481)` on `6241/6240`). -/
theorem log79_45 :
    ((4369447852467021494172945541481410922173541217 : ℝ) / (SCALE45 : ℝ)) < Real.log 79 ∧ Real.log 79 < ((4369447852467021494172945541481410922173541230 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 12481) (by norm_num) (by norm_num) 6
    (lo := (160243570569639210238463957907054991221920 : ℚ) / (SCALE45 : ℚ))
    (hi := (160243570569639210238463957907054991221921 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 12481 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 12481 : ℚ) : ℝ)) = (6241 : ℝ) / 6240 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (6241 : ℝ) = 2 * Real.log 79 := by
    rw [show (6241 : ℝ) = (79 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (6240 : ℝ) = 5 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 13 := by
    rw [show (6240 : ℝ) = ((2 : ℝ) ^ 5) * (3 : ℝ) * (5 : ℝ) * (13 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h13 := log13_45;
  unfold SCALE45 at hr h2 h3 h5 h13 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h13.1, h13.2]

/-- Certified 45-digit bracket for `Real.log 41` (via `atanh(1/3361)` on `1681/1680`). -/
theorem log41_45 :
    ((3713572066704307803866763373037407588376410462 : ℝ) / (SCALE45 : ℝ)) < Real.log 41 ∧ Real.log 41 < ((3713572066704307803866763373037407588376410474 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 3361) (by norm_num) (by norm_num) 7
    (lo := (595061011310998963240946650215830640643759 : ℚ) / (SCALE45 : ℚ))
    (hi := (595061011310998963240946650215830640643760 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 3361 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 3361 : ℚ) : ℝ)) = (1681 : ℝ) / 1680 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (1681 : ℝ) = 2 * Real.log 41 := by
    rw [show (1681 : ℝ) = (41 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (1680 : ℝ) = 4 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (1680 : ℝ) = ((2 : ℝ) ^ 4) * (3 : ℝ) * (5 : ℝ) * (7 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h7 := log7_45;
  unfold SCALE45 at hr h2 h3 h5 h7 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2]

/-- Certified 45-digit bracket for `Real.log 83` (via `atanh(1/13777)` on `6889/6888`). -/
theorem log83_45 :
    ((4418840607796597923475472223291370453029313049 : ℝ) / (SCALE45 : ℝ)) < Real.log 83 ∧ Real.log 83 < ((4418840607796597923475472223291370453029313062 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 13777) (by norm_num) (by norm_num) 6
    (lo := (145169485629118331886728805098179171139953 : ℚ) / (SCALE45 : ℚ))
    (hi := (145169485629118331886728805098179171139954 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 13777 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 13777 : ℚ) : ℝ)) = (6889 : ℝ) / 6888 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (6889 : ℝ) = 2 * Real.log 83 := by
    rw [show (6889 : ℝ) = (83 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (6888 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 7 + Real.log 41 := by
    rw [show (6888 : ℝ) = ((2 : ℝ) ^ 3) * (3 : ℝ) * (7 : ℝ) * (41 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h7 := log7_45; have h41 := log41_45;
  unfold SCALE45 at hr h2 h3 h7 h41 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h7.1, h7.2, h41.1, h41.2]

/-- Certified 45-digit bracket for `Real.log 89` (via `atanh(1/15841)` on `7921/7920`). -/
theorem log89_45 :
    ((4488636369732139838317815540669849219404660379 : ℝ) / (SCALE45 : ℝ)) < Real.log 89 ∧ Real.log 89 < ((4488636369732139838317815540669849219404660392 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 15841) (by norm_num) (by norm_num) 6
    (lo := (126254655808137513509210470623817865030912 : ℚ) / (SCALE45 : ℚ))
    (hi := (126254655808137513509210470623817865030913 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 15841 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 15841 : ℚ) : ℝ)) = (7921 : ℝ) / 7920 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (7921 : ℝ) = 2 * Real.log 89 := by
    rw [show (7921 : ℝ) = (89 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (7920 : ℝ) = 4 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + Real.log 11 := by
    rw [show (7920 : ℝ) = ((2 : ℝ) ^ 4) * ((3 : ℝ) ^ 2) * (5 : ℝ) * (11 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h11 := log11_45;
  unfold SCALE45 at hr h2 h3 h5 h11 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h11.1, h11.2]

/-- Certified 45-digit bracket for `Real.log 97` (via `atanh(1/18817)` on `9409/9408`). -/
theorem log97_45 :
    ((4574710978503382822116721621703961713808914896 : ℝ) / (SCALE45 : ℝ)) < Real.log 97 ∧ Real.log 97 < ((4574710978503382822116721621703961713808914908 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 18817) (by norm_num) (by norm_num) 6
    (lo := (106286868357486124099790849978855243168982 : ℚ) / (SCALE45 : ℚ))
    (hi := (106286868357486124099790849978855243168983 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 18817 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 18817 : ℚ) : ℝ)) = (9409 : ℝ) / 9408 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (9409 : ℝ) = 2 * Real.log 97 := by
    rw [show (9409 : ℝ) = (97 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (9408 : ℝ) = 6 * Real.log 2 + Real.log 3 + 2 * Real.log 7 := by
    rw [show (9408 : ℝ) = ((2 : ℝ) ^ 6) * (3 : ℝ) * ((7 : ℝ) ^ 2) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h7 := log7_45;
  unfold SCALE45 at hr h2 h3 h7 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h7.1, h7.2]

/-- Certified 45-digit bracket for `Real.log 101` (via `atanh(1/20401)` on `10201/10200`). -/
theorem log101_45 :
    ((4615120516841259450884198266912989156890882578 : ℝ) / (SCALE45 : ℝ)) < Real.log 101 ∧ Real.log 101 < ((4615120516841259450884198266912989156890882593 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 20401) (by norm_num) (by norm_num) 5
    (lo := (98034410156452670401648203421090268368492 : ℚ) / (SCALE45 : ℚ))
    (hi := (98034410156452670401648203421090268368493 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 20401 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 20401 : ℚ) : ℝ)) = (10201 : ℝ) / 10200 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (10201 : ℝ) = 2 * Real.log 101 := by
    rw [show (10201 : ℝ) = (101 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (10200 : ℝ) = 3 * Real.log 2 + Real.log 3 + 2 * Real.log 5 + Real.log 17 := by
    rw [show (10200 : ℝ) = ((2 : ℝ) ^ 3) * (3 : ℝ) * ((5 : ℝ) ^ 2) * (17 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h17 := log17_45;
  unfold SCALE45 at hr h2 h3 h5 h17 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h17.1, h17.2]

/-- Certified 45-digit bracket for `Real.log 45` (composite decomposition). -/
theorem log45_45 :
    ((3806662489770319757391249807071239048820582462 : ℝ) / (SCALE45 : ℝ)) < Real.log 45 ∧ Real.log 45 < ((3806662489770319757391249807071239048820582473 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (45 : ℝ) = 2 * Real.log 3 + Real.log 5 := by
    rw [show (45 : ℝ) = ((3 : ℝ) ^ 2) * (5 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h3 := log3_45; have h5 := log5_45;
  unfold SCALE45 at h3 h5 ⊢
  constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]

/-- Certified 45-digit bracket for `Real.log 49` (composite decomposition). -/
theorem log49_45 :
    ((3891820298110626610210705486886359459274169450 : ℝ) / (SCALE45 : ℝ)) < Real.log 49 ∧ Real.log 49 < ((3891820298110626610210705486886359459274169464 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (49 : ℝ) = 2 * Real.log 7 := by
    rw [show (49 : ℝ) = ((7 : ℝ) ^ 2) by norm_num, Real.log_pow]; norm_num
  have h7 := log7_45;
  unfold SCALE45 at h7 ⊢
  constructor <;> linarith [h7.1, h7.2]

/-- Certified 45-digit bracket for `Real.log 63` (composite decomposition). -/
theorem log63_45 :
    ((4143134726391532687895843217288231138932065839 : ℝ) / (SCALE45 : ℝ)) < Real.log 63 ∧ Real.log 63 < ((4143134726391532687895843217288231138932065848 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (63 : ℝ) = 2 * Real.log 3 + Real.log 7 := by
    rw [show (63 : ℝ) = ((3 : ℝ) ^ 2) * (7 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h3 := log3_45; have h7 := log7_45;
  unfold SCALE45 at h3 h7 ⊢
  constructor <;> linarith [h3.1, h3.2, h7.1, h7.2]

/-- Certified 45-digit bracket for `Real.log 65` (composite decomposition). -/
theorem log65_45 :
    ((4174387269895637110654246774791506244330869289 : ℝ) / (SCALE45 : ℝ)) < Real.log 65 ∧ Real.log 65 < ((4174387269895637110654246774791506244330869305 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (65 : ℝ) = Real.log 5 + Real.log 13 := by
    rw [show (65 : ℝ) = (5 : ℝ) * (13 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h5 := log5_45; have h13 := log13_45;
  unfold SCALE45 at h5 h13 ⊢
  constructor <;> linarith [h5.1, h5.2, h13.1, h13.2]

/-- Certified 45-digit bracket for `Real.log 69` (composite decomposition). -/
theorem log69_45 :
    ((4234106504597259382201998068732721823089870868 : ℝ) / (SCALE45 : ℝ)) < Real.log 69 ∧ Real.log 69 < ((4234106504597259382201998068732721823089870876 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (69 : ℝ) = Real.log 3 + Real.log 23 := by
    rw [show (69 : ℝ) = (3 : ℝ) * (23 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h3 := log3_45; have h23 := log23_45;
  unfold SCALE45 at h3 h23 ⊢
  constructor <;> linarith [h3.1, h3.2, h23.1, h23.2]

/-- Certified 45-digit bracket for `Real.log 75` (composite decomposition). -/
theorem log75_45 :
    ((4317488113536310440596763903374900983698693253 : ℝ) / (SCALE45 : ℝ)) < Real.log 75 ∧ Real.log 75 < ((4317488113536310440596763903374900983698693272 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (75 : ℝ) = Real.log 3 + 2 * Real.log 5 := by
    rw [show (75 : ℝ) = (3 : ℝ) * ((5 : ℝ) ^ 2) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h3 := log3_45; have h5 := log5_45;
  unfold SCALE45 at h3 h5 ⊢
  constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]

/-- Certified 45-digit bracket for `Real.log 77` (composite decomposition). -/
theorem log77_45 :
    ((4343805421853683849167296321408309029458791574 : ℝ) / (SCALE45 : ℝ)) < Real.log 77 ∧ Real.log 77 < ((4343805421853683849167296321408309029458791589 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (77 : ℝ) = Real.log 7 + Real.log 11 := by
    rw [show (77 : ℝ) = (7 : ℝ) * (11 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h7 := log7_45; have h11 := log11_45;
  unfold SCALE45 at h7 h11 ⊢
  constructor <;> linarith [h7.1, h7.2, h11.1, h11.2]

/-- Certified 45-digit bracket for `Real.log 81` (composite decomposition). -/
theorem log81_45 :
    ((4394449154672438765580980947690102818589962228 : ℝ) / (SCALE45 : ℝ)) < Real.log 81 ∧ Real.log 81 < ((4394449154672438765580980947690102818589962232 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (81 : ℝ) = 4 * Real.log 3 := by
    rw [show (81 : ℝ) = ((3 : ℝ) ^ 4) by norm_num, Real.log_pow]; norm_num
  have h3 := log3_45;
  unfold SCALE45 at h3 ⊢
  constructor <;> linarith [h3.1, h3.2]

/-- Certified 45-digit bracket for `Real.log 85` (composite decomposition). -/
theorem log85_45 :
    ((4442651256490316454850293951099314175113804358 : ℝ) / (SCALE45 : ℝ)) < Real.log 85 ∧ Real.log 85 < ((4442651256490316454850293951099314175113804372 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (85 : ℝ) = Real.log 5 + Real.log 17 := by
    rw [show (85 : ℝ) = (5 : ℝ) * (17 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h5 := log5_45; have h17 := log17_45;
  unfold SCALE45 at h5 h17 ⊢
  constructor <;> linarith [h5.1, h5.2, h17.1, h17.2]

/-- Certified 45-digit bracket for `Real.log 87` (composite decomposition). -/
theorem log87_45 :
    ((4465908118654583718578517269284437310142003464 : ℝ) / (SCALE45 : ℝ)) < Real.log 87 ∧ Real.log 87 < ((4465908118654583718578517269284437310142003476 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (87 : ℝ) = Real.log 3 + Real.log 29 := by
    rw [show (87 : ℝ) = (3 : ℝ) * (29 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h3 := log3_45; have h29 := log29_45;
  unfold SCALE45 at h3 h29 ⊢
  constructor <;> linarith [h3.1, h3.2, h29.1, h29.2]

/-- Certified 45-digit bracket for `Real.log 91` (composite decomposition). -/
theorem log91_45 :
    ((4510859506516850041158840185008498334442352666 : ℝ) / (SCALE45 : ℝ)) < Real.log 91 ∧ Real.log 91 < ((4510859506516850041158840185008498334442352680 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (91 : ℝ) = Real.log 7 + Real.log 13 := by
    rw [show (91 : ℝ) = (7 : ℝ) * (13 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h7 := log7_45; have h13 := log13_45;
  unfold SCALE45 at h7 h13 ⊢
  constructor <;> linarith [h7.1, h7.2, h13.1, h13.2]

/-- Certified 45-digit bracket for `Real.log 93` (composite decomposition). -/
theorem log93_45 :
    ((4532599493153255937324409561464882915097429482 : ℝ) / (SCALE45 : ℝ)) < Real.log 93 ∧ Real.log 93 < ((4532599493153255937324409561464882915097429493 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (93 : ℝ) = Real.log 3 + Real.log 31 := by
    rw [show (93 : ℝ) = (3 : ℝ) * (31 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h3 := log3_45; have h31 := log31_45;
  unfold SCALE45 at h3 h31 ⊢
  constructor <;> linarith [h3.1, h3.2, h31.1, h31.2]

/-- Certified 45-digit bracket for `Real.log 95` (composite decomposition). -/
theorem log95_45 :
    ((4553876891600540834609786765114041176762980604 : ℝ) / (SCALE45 : ℝ)) < Real.log 95 ∧ Real.log 95 < ((4553876891600540834609786765114041176762980621 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (95 : ℝ) = Real.log 5 + Real.log 19 := by
    rw [show (95 : ℝ) = (5 : ℝ) * (19 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h5 := log5_45; have h19 := log19_45;
  unfold SCALE45 at h5 h19 ⊢
  constructor <;> linarith [h5.1, h5.2, h19.1, h19.2]

/-- Certified 45-digit bracket for `Real.log 99` (composite decomposition). -/
theorem log99_45 :
    ((4595119850134589926852434051810180709116687963 : ℝ) / (SCALE45 : ℝ)) < Real.log 99 ∧ Real.log 99 < ((4595119850134589926852434051810180709116687973 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (99 : ℝ) = 2 * Real.log 3 + Real.log 11 := by
    rw [show (99 : ℝ) = ((3 : ℝ) ^ 2) * (11 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h3 := log3_45; have h11 := log11_45;
  unfold SCALE45 at h3 h11 ⊢
  constructor <;> linarith [h3.1, h3.2, h11.1, h11.2]

private theorem fp_ratio_of_45_loc {a La Ua L U : ℕ}
    (hloga : ((La : ℝ) / (SCALE45 : ℝ)) < Real.log (a : ℝ) ∧
      Real.log (a : ℝ) < ((Ua : ℝ) / (SCALE45 : ℝ)))
    (hL : L * 693147180559945309417232121458176568075500135 < FP_SCALE * La)
    (hU : FP_SCALE * Ua < U * 693147180559945309417232121458176568075500134) :
    ((L : ℝ) / (FP_SCALE : ℝ)) < Real.log (a : ℝ) / Real.log 2 ∧
      Real.log (a : ℝ) / Real.log 2 < ((U : ℝ) / (FP_SCALE : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hFP_pos : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; norm_num
  have hS45_pos : (0 : ℝ) < (SCALE45 : ℝ) := by unfold SCALE45; norm_num
  have hL2 := log2_45.1; have hU2 := log2_45.2
  constructor
  · rw [div_lt_div_iff₀ hFP_pos hlog2_pos]
    have h1 : (L : ℝ) * Real.log 2 ≤ (L : ℝ) * ((693147180559945309417232121458176568075500135 : ℝ) / (SCALE45 : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hU2) (Nat.cast_nonneg _)
    have h2 : (FP_SCALE : ℝ) * ((La : ℝ) / (SCALE45 : ℝ)) < (FP_SCALE : ℝ) * Real.log (a : ℝ) :=
      mul_lt_mul_of_pos_left hloga.1 hFP_pos
    have h3 : ((L * 693147180559945309417232121458176568075500135 : ℕ) : ℝ) < ((FP_SCALE * La : ℕ) : ℝ) := by exact_mod_cast hL
    push_cast at h3
    have h4 : (L : ℝ) * ((693147180559945309417232121458176568075500135 : ℝ) / (SCALE45 : ℝ)) < (FP_SCALE : ℝ) * ((La : ℝ) / (SCALE45 : ℝ)) := by
      rw [← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right h3 hS45_pos
    linarith
  · rw [div_lt_div_iff₀ hlog2_pos hFP_pos]
    have h1 : Real.log (a : ℝ) * (FP_SCALE : ℝ) < ((Ua : ℝ) / (SCALE45 : ℝ)) * (FP_SCALE : ℝ) :=
      mul_lt_mul_of_pos_right hloga.2 hFP_pos
    have h2 : (U : ℝ) * ((693147180559945309417232121458176568075500134 : ℝ) / (SCALE45 : ℝ)) ≤ (U : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hL2) (Nat.cast_nonneg _)
    have h3 : ((FP_SCALE * Ua : ℕ) : ℝ) < ((U * 693147180559945309417232121458176568075500134 : ℕ) : ℝ) := by exact_mod_cast hU
    push_cast at h3
    have h4 : ((Ua : ℝ) / (SCALE45 : ℝ)) * (FP_SCALE : ℝ) < (U : ℝ) * ((693147180559945309417232121458176568075500134 : ℝ) / (SCALE45 : ℝ)) := by
      rw [mul_comm, ← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right h3 hS45_pos
    linarith

/-- Predicate expressing the `gcd`-weighted FP gap bound for `b = +1`. -/
def fpGapOkPlus (m L U cgap k : ℕ) : Prop :=
  k * U ≤ FP_SCALE * ((k * L) / FP_SCALE + 1) ∧
  cgap ≤ ((m + k - 1) / k) * (FP_SCALE * ((k * L) / FP_SCALE + 1) - k * U)

/-- Predicate expressing the `gcd`-weighted FP gap bound for `b = -1`. -/
def fpGapOkMinus (m L U cgap k : ℕ) : Prop :=
  FP_SCALE * ((k * U) / FP_SCALE) ≤ k * L ∧
  cgap ≤ ((m + k - 1) / k) * (k * L - FP_SCALE * ((k * U) / FP_SCALE))

private theorem checkFPPlusTree_mem_local {m L U cgap : ℕ} :
    ∀ (d start count k : ℕ),
      count ≤ 2 ^ d →
      checkFPPlusTree m L U cgap d start count = true →
      start ≤ k → k < start + count →
      fpGapOkPlus m L U cgap k := by
  intro d
  induction d with
  | zero =>
    intro start count k hcnt hchk hlo hhi
    have hc1 : count = 1 := by omega
    have hk : k = start := by omega
    subst hc1; subst hk
    simp only [checkFPPlusTree, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      checkFPPlusOne, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk
  | succ d ih =>
    intro start count k hcnt hchk hlo hhi
    simp only [checkFPPlusTree] at hchk
    by_cases hc1 : count ≤ 1
    · have hceq : count = 1 := by omega
      have hk : k = start := by omega
      subst hceq; subst hk
      simp only [le_refl, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
        checkFPPlusOne, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact hchk
    · simp only [hc1, ↓reduceIte, Bool.and_eq_true] at hchk
      set half := count / 2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      by_cases hlt : k < start + half
      · exact ih start half k (by omega) hchk.1 hlo hlt
      · exact ih (start + half) (count - half) k (by omega) hchk.2 (by omega) (by omega)

private theorem checkFPMinusTree_mem_local {m L U cgap : ℕ} :
    ∀ (d start count k : ℕ),
      count ≤ 2 ^ d →
      checkFPMinusTree m L U cgap d start count = true →
      start ≤ k → k < start + count →
      fpGapOkMinus m L U cgap k := by
  intro d
  induction d with
  | zero =>
    intro start count k hcnt hchk hlo hhi
    have hc1 : count = 1 := by omega
    have hk : k = start := by omega
    subst hc1; subst hk
    simp only [checkFPMinusTree, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
      checkFPMinusOne, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk
  | succ d ih =>
    intro start count k hcnt hchk hlo hhi
    simp only [checkFPMinusTree] at hchk
    by_cases hc1 : count ≤ 1
    · have hceq : count = 1 := by omega
      have hk : k = start := by omega
      subst hceq; subst hk
      simp only [le_refl, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
        checkFPMinusOne, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact hchk
    · simp only [hc1, ↓reduceIte, Bool.and_eq_true] at hchk
      set half := count / 2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      by_cases hlt : k < start + half
      · exact ih start half k (by omega) hchk.1 hlo hlt
      · exact ih (start + half) (count - half) k (by omega) hchk.2 (by omega) (by omega)

private theorem fpPlus_step {m L U cgap d lo cnt hi : ℕ}
    (hcnt : cnt ≤ 2 ^ d)
    (hchk : checkFPPlusTree m L U cgap d lo cnt = true)
    (hrest : ∀ k, lo + cnt ≤ k → k ≤ hi → fpGapOkPlus m L U cgap k)
    (k : ℕ) (hlo : lo ≤ k) (hhi : k ≤ hi) : fpGapOkPlus m L U cgap k := by
  by_cases hk : k < lo + cnt
  · exact checkFPPlusTree_mem_local d lo cnt k hcnt hchk hlo hk
  · exact hrest k (by omega) hhi

private theorem fpMinus_step {m L U cgap d lo cnt hi : ℕ}
    (hcnt : cnt ≤ 2 ^ d)
    (hchk : checkFPMinusTree m L U cgap d lo cnt = true)
    (hrest : ∀ k, lo + cnt ≤ k → k ≤ hi → fpGapOkMinus m L U cgap k)
    (k : ℕ) (hlo : lo ≤ k) (hhi : k ≤ hi) : fpGapOkMinus m L U cgap k := by
  by_cases hk : k < lo + cnt
  · exact checkFPMinusTree_mem_local d lo cnt k hcnt hchk hlo hk
  · exact hrest k (by omega) hhi

/-- Fast structural 7-bit-per-step 2-adic stripper using direct `Nat.beq` (early exit when odd). -/
def strip2FastDrop : ℕ → ℕ → ℕ
  | 0, n => n
  | d + 1, n =>
      match Nat.beq (n % 2) 0 with
      | true =>
          let n1 := match Nat.beq (n % 16) 0 with | true => n / 16 | false => n
          let n2 := match Nat.beq (n1 % 4) 0 with | true => n1 / 4 | false => n1
          let n3 := match Nat.beq (n2 % 2) 0 with | true => n2 / 2 | false => n2
          strip2FastDrop d n3
      | false => n

private theorem strip2FastDrop_spec (d : ℕ) :
    ∀ n : ℕ, ∃ v : ℕ, n = 2 ^ v * strip2FastDrop d n := by
  induction d with
  | zero => intro n; exact ⟨0, by simp [strip2FastDrop]⟩
  | succ d ih =>
    intro n
    have hdef : strip2FastDrop (d + 1) n =
        match Nat.beq (n % 2) 0 with
        | true =>
            let n1 := match Nat.beq (n % 16) 0 with | true => n / 16 | false => n
            let n2 := match Nat.beq (n1 % 4) 0 with | true => n1 / 4 | false => n1
            let n3 := match Nat.beq (n2 % 2) 0 with | true => n2 / 2 | false => n2
            strip2FastDrop d n3
        | false => n := rfl
    rw [hdef]
    cases hne : Nat.beq (n % 2) 0
    · exact ⟨0, by simp⟩
    · dsimp only
      set n1 := match Nat.beq (n % 16) 0 with | true => n / 16 | false => n
      set n2 := match Nat.beq (n1 % 4) 0 with | true => n1 / 4 | false => n1
      set n3 := match Nat.beq (n2 % 2) 0 with | true => n2 / 2 | false => n2
      have h1 : ∃ v1, n = 2 ^ v1 * n1 := by
        cases h16 : Nat.beq (n % 16) 0
        · refine ⟨0, ?_⟩; dsimp only [n1]; rw [h16]; simp
        · have hm := Nat.eq_of_beq_eq_true h16
          refine ⟨4, ?_⟩; dsimp only [n1]; rw [h16]
          rw [show (2 : ℕ) ^ 4 = 16 by decide]
          exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)).symm
      have h2 : ∃ v2, n1 = 2 ^ v2 * n2 := by
        cases h4 : Nat.beq (n1 % 4) 0
        · refine ⟨0, ?_⟩; dsimp only [n2]; rw [h4]; simp
        · have hm := Nat.eq_of_beq_eq_true h4
          refine ⟨2, ?_⟩; dsimp only [n2]; rw [h4]
          rw [show (2 : ℕ) ^ 2 = 4 by decide]
          exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)).symm
      have h3 : ∃ v3, n2 = 2 ^ v3 * n3 := by
        cases h2c : Nat.beq (n2 % 2) 0
        · refine ⟨0, ?_⟩; dsimp only [n3]; rw [h2c]; simp
        · have hm := Nat.eq_of_beq_eq_true h2c
          refine ⟨1, ?_⟩; dsimp only [n3]; rw [h2c]
          rw [show (2 : ℕ) ^ 1 = 2 by decide]
          exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)).symm
      obtain ⟨v1, hv1⟩ := h1; obtain ⟨v2, hv2⟩ := h2; obtain ⟨v3, hv3⟩ := h3
      set r := strip2FastDrop d n3
      obtain ⟨vd, hvd⟩ := ih n3
      change n3 = 2 ^ vd * r at hvd
      refine ⟨v1 + v2 + v3 + vd, ?_⟩
      calc n = 2 ^ v1 * n1 := hv1
        _ = 2 ^ v1 * (2 ^ v2 * n2) := by rw [hv2]
        _ = 2 ^ v1 * (2 ^ v2 * (2 ^ v3 * n3)) := by rw [hv3]
        _ = 2 ^ v1 * (2 ^ v2 * (2 ^ v3 * (2 ^ vd * r))) := by rw [hvd]
        _ = 2 ^ (v1 + v2 + v3 + vd) * r := by rw [pow_add, pow_add, pow_add]; ring

/-- Ultra-fast fuel-indexed Syracuse drop verifier (`v₂ = 1` algebraic skip, `v₂ ∈ {2, 3}` inlined). -/
def syrFuelUnif (a : ℕ) (bPos : Bool) (x₀ : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, cur, dl =>
      let y := match bPos with | true => a * cur + 1 | false => a * cur - 1
      let q := y / 2
      match Nat.beq (q % 2) 1 with
      | true => syrFuelUnif a bPos x₀ f q dl
      | false =>
          let q2 := q / 2
          match Nat.beq (q2 % 2) 1 with
          | true =>
              match Nat.ble q2 x₀ with
              | true => Nat.blt q2 x₀
              | false => match dl with | 0 => true | dl' + 1 => syrFuelUnif a bPos x₀ f q2 dl'
          | false =>
              let q3 := q2 / 2
              match Nat.beq (q3 % 2) 1 with
              | true =>
                  match Nat.ble q3 x₀ with
                  | true => Nat.blt q3 x₀
                  | false => match dl with | 0 => true | dl' + 1 => syrFuelUnif a bPos x₀ f q3 dl'
              | false =>
                  let nxt := strip2FastDrop 5 (q3 / 2)
                  match Nat.beq (nxt % 2) 0 with
                  | true => false
                  | false =>
                      match Nat.ble nxt x₀ with
                      | true => Nat.blt nxt x₀
                      | false => match dl with | 0 => true | dl' + 1 => syrFuelUnif a bPos x₀ f nxt dl'

/-- Balanced-binary `O(d)` odd-range verifier built atop `syrFuelUnif`. -/
def checkOddTreeFuel (a : ℕ) (bPos skip3 : Bool) (m fuel : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, start, count =>
      if count = 0 then true
      else if skip3 && (start % 3 = 0) then true
      else syrFuelUnif a bPos start fuel start (m - 1)
  | d + 1, start, count =>
      if count ≤ 1 then
        if count = 0 then true
        else if skip3 && (start % 3 = 0) then true
        else syrFuelUnif a bPos start fuel start (m - 1)
      else
        let half := count / 2
        checkOddTreeFuel a bPos skip3 m fuel d start half &&
        checkOddTreeFuel a bPos skip3 m fuel d (start + 2 * half) (count - half)

private theorem odd_eq_of_pow2_mul_eq_loc {x y a b : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (h : 2 ^ a * x = 2 ^ b * y) : x = y := by
  by_cases hab : a ≤ b
  · have hpow : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab]
    rw [hpow, mul_assoc] at h
    have hx' : x = 2 ^ (b - a) * y := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) h
    rcases Nat.eq_zero_or_pos (b - a) with h0 | hpos
    · rw [h0, pow_zero, one_mul] at hx'; exact hx'
    · have h2dvd : 2 ∣ 2 ^ (b - a) := dvd_pow_self 2 (by omega)
      rcases h2dvd with ⟨q, hq⟩
      rw [hq, mul_assoc] at hx'; omega
  · have hba : b ≤ a := by omega
    have hpow : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add, Nat.add_sub_cancel' hba]
    rw [hpow, mul_assoc] at h
    have hy' : 2 ^ (a - b) * x = y := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b) h
    have hpos : 0 < a - b := by omega
    have h2dvd : 2 ∣ 2 ^ (a - b) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨q, hq⟩
    rw [hq, mul_assoc] at hy'; omega

private theorem syrDropBranch_contra {a m f : ℕ} {b : ℤ}
    (C : AxbMCycle a b m) (i₀ i : Fin m) (hmin : ∀ k, C.t i₀ ≤ C.t k)
    (j dl v nxt : ℕ) (hj : j < C.k i) (hodd_nx : nxt % 2 = 1) (hv2 : 2 ≤ v)
    (hfac : 2 * compStepPM a b (compIterPM a b j (C.t i)) = 2 ^ v * nxt)
    (hbranch : (match Nat.ble nxt (C.t i₀) with
        | true => Nat.blt nxt (C.t i₀)
        | false => match dl with | 0 => true | dl' + 1 => syrFuelUnif a (decide (b = 1)) (C.t i₀) f nxt dl') = true)
    (hsh : shiftIdx C.hm i (dl + 1) = i₀)
    (ih : ∀ {i' : Fin m} {j' dl' : ℕ}, j' < C.k i' → shiftIdx C.hm i' (dl' + 1) = i₀ →
        syrFuelUnif a (decide (b = 1)) (C.t i₀) f (compIterPM a b j' (C.t i')) dl' = false) :
    False := by
  have hv1 : v - 1 + 1 = v := by omega
  have hpow : 2 ^ v = 2 * 2 ^ (v - 1) := by conv_lhs => rw [← hv1, pow_succ']
  rw [hpow, mul_assoc] at hfac
  have hstep_eq : compStepPM a b (compIterPM a b j (C.t i)) = 2 ^ (v - 1) * nxt := by omega
  have hstep_ev : compStepPM a b (compIterPM a b j (C.t i)) % 2 = 0 := by
    have h2 : 2 ∣ 2 ^ (v - 1) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨w, hw⟩; rw [hstep_eq, hw, mul_assoc]; omega
  have hj1 : j + 1 = C.k i := by
    by_contra hne
    have hj_lt : j + 1 < C.k i := by omega
    have hodd' := C.hodd i (j + 1) hj_lt
    rw [compIterPM_succ] at hodd'
    omega
  have hpeak := C.peak_eq_pow_mul_next i
  rw [← hj1, compIterPM_succ, hstep_eq] at hpeak
  have hnxt_eq : nxt = C.t (nextIdx C.hm i) :=
    odd_eq_of_pow2_mul_eq_loc hodd_nx (C.ht_odd _) hpeak
  have hnxt_ge : C.t i₀ ≤ nxt := by rw [hnxt_eq]; exact hmin _
  cases hble : Nat.ble nxt (C.t i₀)
  · rw [hble] at hbranch
    have hlt : C.t i₀ < nxt := by
      have hn : ¬ (nxt ≤ C.t i₀) := by rw [← Nat.ble_eq]; simp [hble]
      omega
    cases dl with
    | zero =>
      rw [show (0 : ℕ) + 1 = 1 by rfl, shiftIdx_succ, shiftIdx_zero] at hsh
      rw [hsh] at hnxt_eq
      omega
    | succ dl' =>
      dsimp only at hbranch
      have hsh' : shiftIdx C.hm (nextIdx C.hm i) (dl' + 1) = i₀ := by
        have hrew : shiftIdx C.hm (nextIdx C.hm i) (dl' + 1) = shiftIdx C.hm i (dl' + 1 + 1) := by
          ext; simp only [shiftIdx, nextIdx]
          rw [Nat.mod_add_mod]; congr 1; omega
        rw [hrew]; exact hsh
      have hih := ih (i' := nextIdx C.hm i) (j' := 0) (dl' := dl') (C.hk_pos _) hsh'
      rw [compIterPM_zero, ← hnxt_eq] at hih
      rw [hih] at hbranch
      cases hbranch
  · rw [hble] at hbranch
    have hle : nxt ≤ C.t i₀ := Nat.le_of_ble_eq_true hble
    have hblt : Nat.ble (nxt + 1) (C.t i₀) = true := hbranch
    have hlt : nxt + 1 ≤ C.t i₀ := Nat.le_of_ble_eq_true hblt
    omega

private theorem syrFuelUnif_sound_gen {a m : ℕ} {b : ℤ} {bPos : Bool}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1)
    (hb : (bPos = true ∧ b = 1) ∨ (bPos = false ∧ b = -1 ∧ 5 ≤ a))
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ k, C.t i₀ ≤ C.t k) :
    ∀ (fuel : ℕ) {i : Fin m} {j dl : ℕ}, j < C.k i → shiftIdx C.hm i (dl + 1) = i₀ →
      syrFuelUnif a bPos (C.t i₀) fuel (compIterPM a b j (C.t i)) dl = false := by
  have hb_sym : b = 1 ∨ b = -1 := by rcases hb with ⟨_, rfl⟩ | ⟨_, rfl, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hb_dec : bPos = decide (b = 1) := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩ <;> rfl
  subst hb_dec
  intro fuel
  induction fuel with
  | zero =>
    intro i j dl _ _; rfl
  | succ f ih =>
    intro i j dl hj hsh
    set cur := compIterPM a b j (C.t i)
    have hodd_cur : cur % 2 = 1 := C.hodd i j hj
    have hstep := compStepPM_odd_int ha_odd hodd_cur hb_sym
    have hcur_ge_ti : C.t i ≤ cur := by
      have hinc : ∀ r ≤ C.k i, C.t i ≤ compIterPM a b r (C.t i) := by
        intro r hr
        induction r with
        | zero => simp [compIterPM_zero]
        | succ r ihr =>
          have hrodd := C.hodd i r (by omega)
          have hprev := ihr (by omega)
          have hrpos : 1 ≤ compIterPM a b r (C.t i) := le_trans (C.ht_pos i) hprev
          rw [compIterPM_succ]
          rcases hb with ⟨_, h1⟩ | ⟨_, hm1, ha5⟩
          · subst h1
            have hst := compStepPM_odd_int ha_odd hrodd (Or.inl rfl)
            have h3r : 3 * compIterPM a 1 r (C.t i) ≤ a * compIterPM a 1 r (C.t i) :=
              Nat.mul_le_mul_right _ ha
            omega
          · subst hm1
            have hst := compStepPM_odd_int ha_odd hrodd (Or.inr rfl)
            have h5r : 5 * compIterPM a (-1) r (C.t i) ≤ a * compIterPM a (-1) r (C.t i) :=
              Nat.mul_le_mul_right _ ha5
            omega
      exact hinc j (le_of_lt hj)
    have hcur_ge_t0 : C.t i₀ ≤ cur := le_trans (hmin i) hcur_ge_ti
    have h1c : 1 ≤ a * cur := Nat.mul_pos (by omega) (le_trans (C.ht_pos i) hcur_ge_ti)
    have hy_val : 2 * compStepPM a b cur = (match decide (b = 1) with | true => a * cur + 1 | false => a * cur - 1) := by
      rcases hb with ⟨_, h1⟩ | ⟨_, hm1, _⟩
      · subst h1; simp only [decide_true]; zify at *; linarith
      · subst hm1; simp only [show ¬ ((-1 : ℤ) = 1) by decide, decide_false]
        zify [h1c] at *; linarith
    by_contra htrue
    have htru : syrFuelUnif a (decide (b = 1)) (C.t i₀) (f + 1) cur dl = true := by
      cases h : syrFuelUnif a (decide (b = 1)) (C.t i₀) (f + 1) cur dl
      · contradiction
      · rfl
    dsimp only [syrFuelUnif] at htru
    rw [← hy_val] at htru
    set q := (2 * compStepPM a b cur) / 2
    have hq_eq : q = compStepPM a b cur := Nat.mul_div_right _ (by decide)
    cases hq1 : Nat.beq (q % 2) 1
    · rw [hq1] at htru; dsimp only at htru
      have hq_ev : q % 2 = 0 := by
        have := Nat.ne_of_beq_eq_false hq1; omega
      set q2 := q / 2
      have hq_mul : q = 2 * q2 := by omega
      cases hq2 : Nat.beq (q2 % 2) 1
      · rw [hq2] at htru; dsimp only at htru
        have hq2_ev : q2 % 2 = 0 := by
          have := Nat.ne_of_beq_eq_false hq2; omega
        set q3 := q2 / 2
        have hq2_mul : q2 = 2 * q3 := by omega
        cases hq3 : Nat.beq (q3 % 2) 1
        · rw [hq3] at htru; dsimp only at htru
          have hq3_ev : q3 % 2 = 0 := by
            have := Nat.ne_of_beq_eq_false hq3; omega
          set q4 := q3 / 2
          have hq3_mul : q3 = 2 * q4 := by omega
          set nxt := strip2FastDrop 5 q4
          obtain ⟨vs, hvs⟩ := strip2FastDrop_spec 5 q4
          cases hnx0 : Nat.beq (nxt % 2) 0
          · rw [hnx0] at htru; dsimp only at htru
            have hnx_odd : nxt % 2 = 1 := by
              have := Nat.ne_of_beq_eq_false hnx0; omega
            have hfac : 2 * compStepPM a b cur = 2 ^ (4 + vs) * nxt := by
              calc 2 * compStepPM a b cur = 2 * q := by rw [hq_eq]
                _ = 4 * q2 := by rw [hq_mul]; ring
                _ = 8 * q3 := by rw [hq2_mul]; ring
                _ = 8 * (2 * (2 ^ vs * nxt)) := by rw [hq3_mul, hvs]
                _ = 2 ^ (4 + vs) * nxt := by rw [pow_add]; ring
            exact syrDropBranch_contra C i₀ i hmin j dl (4 + vs) nxt hj
              hnx_odd (by omega) hfac htru hsh (fun {i' j' dl'} h1 h2 => ih h1 h2)
          · rw [hnx0] at htru; cases htru
        · rw [hq3] at htru; dsimp only at htru
          have hq3_odd : q3 % 2 = 1 := by
            have := Nat.eq_of_beq_eq_true hq3; exact this
          have hfac : 2 * compStepPM a b cur = 2 ^ 3 * q3 := by
            calc 2 * compStepPM a b cur = 2 * q := by rw [hq_eq]
              _ = 4 * q2 := by rw [hq_mul]; ring
              _ = 2 ^ 3 * q3 := by rw [hq2_mul]; ring
          exact syrDropBranch_contra C i₀ i hmin j dl 3 q3 hj
            hq3_odd (by omega) hfac htru hsh (fun {i' j' dl'} h1 h2 => ih h1 h2)
      · rw [hq2] at htru; dsimp only at htru
        have hq2_odd : q2 % 2 = 1 := Nat.eq_of_beq_eq_true hq2
        have hfac : 2 * compStepPM a b cur = 2 ^ 2 * q2 := by
          rw [← hq_eq, hq_mul]; ring
        exact syrDropBranch_contra C i₀ i hmin j dl 2 q2 hj
          hq2_odd (by omega) hfac htru hsh (fun {i' j' dl'} h1 h2 => ih h1 h2)
    · rw [hq1] at htru; dsimp only at htru
      have hq_odd : compStepPM a b cur % 2 = 1 := by
        rw [← hq_eq]; exact Nat.eq_of_beq_eq_true hq1
      have hj1 : j + 1 < C.k i := by
        by_contra hne
        have heq : j + 1 = C.k i := by omega
        have hev := C.heven i (C.k i) (le_refl _) (by have := C.hl_pos i; omega)
        rw [← heq, compIterPM_succ] at hev
        change compStepPM a b cur % 2 = 0 at hev
        omega
      have hih := ih (i := i) (j := j + 1) (dl := dl) hj1 hsh
      rw [compIterPM_succ, ← hq_eq] at hih
      rw [hih] at htru
      cases htru

/-- Soundness of fast fuel-indexed `syrFuelUnif`: proves `False` whenever the verifier accepts `C.t i₀`. -/
theorem syrDropFuel_sound {a m fuel : ℕ} {b : ℤ} {bPos : Bool}
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1)
    (hb : (bPos = true ∧ b = 1) ∨ (bPos = false ∧ b = -1 ∧ 5 ≤ a))
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hchk : syrFuelUnif a bPos (C.t i₀) fuel (C.t i₀) (m - 1) = true) : False := by
  have hm1 : shiftIdx C.hm i₀ ((m - 1) + 1) = i₀ := by
    rw [Nat.sub_add_cancel C.hm, shiftIdx_m]
  have hfalse := syrFuelUnif_sound_gen ha ha_odd hb C i₀ hmin fuel (i := i₀) (j := 0) (dl := m - 1) (C.hk_pos i₀) hm1
  rw [compIterPM_zero] at hfalse
  rw [hfalse] at hchk
  cases hchk

private theorem checkOddTreeFuel_mem {a m fuel : ℕ} {bPos skip3 : Bool} :
    ∀ (d start count x : ℕ),
      count ≤ 2 ^ d →
      checkOddTreeFuel a bPos skip3 m fuel d start count = true →
      start % 2 = 1 → x % 2 = 1 → (skip3 = false ∨ ¬ (3 ∣ x)) →
      start ≤ x → x < start + 2 * count →
      syrFuelUnif a bPos x fuel x (m - 1) = true := by
  intro d
  induction d with
  | zero =>
    intro start count x hcnt hchk hs_odd hx_odd hsk hlo hhi
    have hc1 : count = 1 := by omega
    have hx : x = start := by omega
    subst hc1; subst hx
    simp only [checkOddTreeFuel, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hchk
    rcases hsk with rfl | hndvd
    · simpa using hchk
    · have hf : decide (x % 3 = 0) = false :=
        decide_eq_false (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
      simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hchk
      exact hchk
  | succ d ih =>
    intro start count x hcnt hchk hs_odd hx_odd hsk hlo hhi
    simp only [checkOddTreeFuel] at hchk
    by_cases hc1 : count ≤ 1
    · have hceq : count = 1 := by omega
      have hx : x = start := by omega
      subst hceq; subst hx
      simp only [le_refl, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hchk
      rcases hsk with rfl | hndvd
      · simpa using hchk
      · have hf : decide (x % 3 = 0) = false :=
          decide_eq_false (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
        simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hchk
        exact hchk
    · simp only [hc1, ↓reduceIte, Bool.and_eq_true] at hchk
      set half := count / 2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      by_cases hx_lt : x < start + 2 * half
      · exact ih start half x (by omega) hchk.1 hs_odd hx_odd hsk hlo hx_lt
      · exact ih (start + 2 * half) (count - half) x (by omega) hchk.2
          (by omega) hx_odd hsk (by omega) (by omega)

private theorem oddDropFuel_step {a m fuel d lo cnt hi : ℕ} {bPos skip3 : Bool}
    (hcnt : cnt ≤ 2 ^ d) (hlo_odd : lo % 2 = 1)
    (hchk : checkOddTreeFuel a bPos skip3 m fuel d lo cnt = true)
    (hrest : ∀ x, x % 2 = 1 → (skip3 = false ∨ ¬ (3 ∣ x)) → lo + 2 * cnt ≤ x → x < hi →
      syrFuelUnif a bPos x fuel x (m - 1) = true)
    (x : ℕ) (hx_odd : x % 2 = 1) (hsk : skip3 = false ∨ ¬ (3 ∣ x)) (hlo : lo ≤ x) (hhi : x < hi) :
    syrFuelUnif a bPos x fuel x (m - 1) = true := by
  by_cases hx : x < lo + 2 * cnt
  · exact checkOddTreeFuel_mem d lo cnt x hcnt hchk hlo_odd hx_odd hsk hlo hx
  · exact hrest x hx_odd hsk (by omega) hhi

private theorem fp_ratio_9 :
    ((3169925001442 : ℝ) / (FP_SCALE : ℝ)) < Real.log 9 / Real.log 2 ∧
      Real.log 9 / Real.log 2 < ((3169925001443 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log9_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_11 :
    ((3459431618637 : ℝ) / (FP_SCALE : ℝ)) < Real.log 11 / Real.log 2 ∧
      Real.log 11 / Real.log 2 < ((3459431618638 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log11_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_15 :
    ((3906890595608 : ℝ) / (FP_SCALE : ℝ)) < Real.log 15 / Real.log 2 ∧
      Real.log 15 / Real.log 2 < ((3906890595609 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log15_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_43 :
    ((5426264754702 : ℝ) / (FP_SCALE : ℝ)) < Real.log 43 / Real.log 2 ∧
      Real.log 43 / Real.log 2 < ((5426264754703 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log43_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_45 :
    ((5491853096329 : ℝ) / (FP_SCALE : ℝ)) < Real.log 45 / Real.log 2 ∧
      Real.log 45 / Real.log 2 < ((5491853096330 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log45_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_47 :
    ((5554588851677 : ℝ) / (FP_SCALE : ℝ)) < Real.log 47 / Real.log 2 ∧
      Real.log 47 / Real.log 2 < ((5554588851678 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log47_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_49 :
    ((5614709844115 : ℝ) / (FP_SCALE : ℝ)) < Real.log 49 / Real.log 2 ∧
      Real.log 49 / Real.log 2 < ((5614709844116 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log49_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_61 :
    ((5930737337562 : ℝ) / (FP_SCALE : ℝ)) < Real.log 61 / Real.log 2 ∧
      Real.log 61 / Real.log 2 < ((5930737337563 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log61_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_63 :
    ((5977279923499 : ℝ) / (FP_SCALE : ℝ)) < Real.log 63 / Real.log 2 ∧
      Real.log 63 / Real.log 2 < ((5977279923500 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log63_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_65 :
    ((6022367813028 : ℝ) / (FP_SCALE : ℝ)) < Real.log 65 / Real.log 2 ∧
      Real.log 65 / Real.log 2 < ((6022367813029 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log65_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_67 :
    ((6066089190457 : ℝ) / (FP_SCALE : ℝ)) < Real.log 67 / Real.log 2 ∧
      Real.log 67 / Real.log 2 < ((6066089190458 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log67_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_69 :
    ((6108524456778 : ℝ) / (FP_SCALE : ℝ)) < Real.log 69 / Real.log 2 ∧
      Real.log 69 / Real.log 2 < ((6108524456779 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log69_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_71 :
    ((6149747119504 : ℝ) / (FP_SCALE : ℝ)) < Real.log 71 / Real.log 2 ∧
      Real.log 71 / Real.log 2 < ((6149747119505 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log71_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_73 :
    ((6189824558880 : ℝ) / (FP_SCALE : ℝ)) < Real.log 73 / Real.log 2 ∧
      Real.log 73 / Real.log 2 < ((6189824558881 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log73_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_75 :
    ((6228818690495 : ℝ) / (FP_SCALE : ℝ)) < Real.log 75 / Real.log 2 ∧
      Real.log 75 / Real.log 2 < ((6228818690496 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log75_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_77 :
    ((6266786540694 : ℝ) / (FP_SCALE : ℝ)) < Real.log 77 / Real.log 2 ∧
      Real.log 77 / Real.log 2 < ((6266786540695 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log77_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_79 :
    ((6303780748177 : ℝ) / (FP_SCALE : ℝ)) < Real.log 79 / Real.log 2 ∧
      Real.log 79 / Real.log 2 < ((6303780748178 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log79_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_81 :
    ((6339850002884 : ℝ) / (FP_SCALE : ℝ)) < Real.log 81 / Real.log 2 ∧
      Real.log 81 / Real.log 2 < ((6339850002885 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log81_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_83 :
    ((6375039431346 : ℝ) / (FP_SCALE : ℝ)) < Real.log 83 / Real.log 2 ∧
      Real.log 83 / Real.log 2 < ((6375039431347 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log83_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_85 :
    ((6409390936137 : ℝ) / (FP_SCALE : ℝ)) < Real.log 85 / Real.log 2 ∧
      Real.log 85 / Real.log 2 < ((6409390936138 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log85_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_87 :
    ((6442943495848 : ℝ) / (FP_SCALE : ℝ)) < Real.log 87 / Real.log 2 ∧
      Real.log 87 / Real.log 2 < ((6442943495849 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log87_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_89 :
    ((6475733430966 : ℝ) / (FP_SCALE : ℝ)) < Real.log 89 / Real.log 2 ∧
      Real.log 89 / Real.log 2 < ((6475733430967 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log89_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_91 :
    ((6507794640198 : ℝ) / (FP_SCALE : ℝ)) < Real.log 91 / Real.log 2 ∧
      Real.log 91 / Real.log 2 < ((6507794640199 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log91_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_93 :
    ((6539158811108 : ℝ) / (FP_SCALE : ℝ)) < Real.log 93 / Real.log 2 ∧
      Real.log 93 / Real.log 2 < ((6539158811109 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log93_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_95 :
    ((6569855608330 : ℝ) / (FP_SCALE : ℝ)) < Real.log 95 / Real.log 2 ∧
      Real.log 95 / Real.log 2 < ((6569855608331 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log95_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_97 :
    ((6599912842187 : ℝ) / (FP_SCALE : ℝ)) < Real.log 97 / Real.log 2 ∧
      Real.log 97 / Real.log 2 < ((6599912842188 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log97_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_99 :
    ((6629356620079 : ℝ) / (FP_SCALE : ℝ)) < Real.log 99 / Real.log 2 ∧
      Real.log 99 / Real.log 2 < ((6629356620080 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log99_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_101 :
    ((6658211482751 : ℝ) / (FP_SCALE : ℝ)) < Real.log 101 / Real.log 2 ∧
      Real.log 101 / Real.log 2 < ((6658211482752 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log101_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

end SharedHelpers

/-! ## §1. `3x + 1`, `m = 11` & `m = 12` ZERO-`N₀`-Sieve Complete Classification -/

section ThreeXPlusOneElevenTwelveCycles

private theorem three_eleven_D_lt :
    (∑ j ∈ Finset.range 11, (Real.log 3 / Real.log 2) ^ j) < (26937 : ℝ) / 100 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hth_pos : 0 < Real.log 3 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth_lt : Real.log 3 / Real.log 2 <
      ((1098612288668110 : ℝ) / 693147180559945 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]
    have h2lo := (log257_bounds_15).1
    have h3hi := (NineAndSevenXMinusHigherCyclesZeroPNT.log3_bounds_15).2
    push_cast at h2lo h3hi
    nlinarith
  have hsum_lt : (∑ j ∈ Finset.range 11, (Real.log 3 / Real.log 2) ^ j) ≤
      ∑ j ∈ Finset.range 11, ((1098612288668110 : ℝ) / 693147180559945 : ℝ) ^ j := by
    apply Finset.sum_le_sum
    intro j _
    exact pow_le_pow_left₀ (le_of_lt hth_pos) (le_of_lt hth_lt) j
  have hnum : (∑ j ∈ Finset.range 11, ((1098612288668110 : ℝ) / 693147180559945 : ℝ) ^ j) <
      (26937 : ℝ) / 100 := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem three_plus_eleven_K_le_45124 (C : AxbMCycle 3 1 11) : C.K ≤ 45124 := by
  by_contra hgt
  have hK : 45125 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hu2 := SixCyclesAndSevenXFiveCyclesZeroPNT.three_u_ge_two (Or.inl rfl) C i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < C.u i₀))
  have hKlog := lt_trans
    (SixCyclesAndSevenXFiveCyclesZeroPNT.three_K_mul_log2_lt_sum_geom_mul_log_u (Or.inl rfl) (by omega) C i₀)
    (mul_lt_mul_of_pos_right three_eleven_D_lt hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (45125 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) hu2 (by omega) hKlog (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat C.K C.S C.K_pos
  have hgap := SixCyclesAndSevenXFiveCyclesZeroPNT.three_plus_product_and_linear_form C i₀ hmin
  have hbound : Real.exp (-(8 * Real.log 10)) / (C.K : ℝ) ^ ((886 : ℝ) / 100) ≤
      (11 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    have h10_exp : (10 : ℝ) ^ (-8 : ℤ) = Real.exp (-(8 * Real.log 10)) := by
      rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
        show (8 : ℝ) * Real.log 10 = ((8 : ℕ) : ℝ) * Real.log 10 by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity), inv_eq_one_div, one_div]
    rw [h10_exp, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, abs_of_pos hgap.2.2.1] at hlf
    exact le_trans hlf (le_of_lt hgap.2.2.2)
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h7 := log7_45
  unfold SCALE45 at h2 h3 h5 h7
  have hlogK := log_le_of_smooth_frac (M := (45125 : ℝ)) (by norm_num) 15 10 0 0 0 0 3 3 (by norm_num)
  have hlogCm := log_le_of_smooth_frac (M := (10 : ℝ) / 9 * (11 : ℕ)) (by norm_num) 20 7 0 0 0 0 7 4 (by norm_num)
  norm_num at hlogK hlogCm
  have hlog10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 11) (u := C.u i₀)
    (A := 8 * Real.log 10) (B := 886 / 100) (D := (26937 : ℝ) / 100) (K₀ := 45125)
    (logCm := ((20 : ℝ) - (0 : ℝ)) * Real.log 2 + ((7 : ℝ) - (0 : ℝ)) * Real.log 3 +
      ((0 : ℝ) - (7 : ℝ)) * Real.log 5 + ((0 : ℝ) - (4 : ℝ)) * Real.log 7)
    (by norm_num) (by decide) (by norm_num) hu10 (by norm_num) hKlog hbound
    (by push_cast at hlogCm ⊢; linarith)
    (by linarith [h2.1])
    (by rw [hlog10]; linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2, hlogK])
  have hKR : (45125 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

private theorem three_plus_eleven_K_le_4175 (C : AxbMCycle 3 1 11) : C.K ≤ 4175 := by
  have hKmax := three_plus_eleven_K_le_45124 C
  have hD := three_eleven_D_lt
  obtain ⟨h2lo, h2hi, h3lo, h3hi, _, _⟩ := NineAndSevenXMinusHigherCyclesZeroPNT.log237_bounds_25
  obtain ⟨_, _, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨_, h3hi15⟩ := NineAndSevenXMinusHigherCyclesZeroPNT.log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5hi h7hi h3hi15
  have hK_6195 : C.K ≤ 6195 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_frac
      (M := (11 : ℝ) * (31867 : ℕ) / ((6196 : ℕ) * ((72649 : ℝ) / 10000000000))) (by norm_num)
      30 4 0 1 0 0 7 0 (by norm_num)
    have hlogR := log_le_of_smooth_frac
      (M := 1 + (11 : ℝ) * (15601 : ℕ) / ((6196 : ℕ) * ((181945 : ℝ) / 10000000000))) (by norm_num)
      22 0 0 2 0 3 1 0 (by norm_num)
    norm_num at hlogL hlogR
    exact SixCyclesAndSevenXFiveCyclesZeroPNT.three_farey_unimod_elim (Or.inl rfl) (by omega) C
      (D := (26937 : ℝ) / 100)
      (gL := (72649 : ℝ) / 10000000000) (gR := (181945 : ℝ) / 10000000000)
      (by norm_num) hD (lo := 6196) (pL := 50508) (qL := 31867) (pR := 24727) (qR := 15601)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  by_contra hgt
  have hlogL := log_le_of_smooth_frac
    (M := (11 : ℝ) * (665 : ℕ) / ((4176 : ℕ) * ((436541 : ℝ) / 10000000000))) (by norm_num)
    13 7 0 1 0 0 5 0 (by norm_num)
  have hlogR := log_le_of_smooth_frac
    (M := 1 + (11 : ℝ) * (7621 : ℕ) / ((4176 : ℕ) * ((5420439 : ℝ) / 10000000000))) (by norm_num)
    6 0 6 0 0 3 0 0 (by norm_num)
  norm_num at hlogL hlogR
  exact SixCyclesAndSevenXFiveCyclesZeroPNT.three_farey_unimod_elim (Or.inl rfl) (by omega) C
    (D := (26937 : ℝ) / 100)
    (gL := (436541 : ℝ) / 10000000000) (gR := (5420439 : ℝ) / 10000000000)
    (by norm_num) hD (lo := 4176) (pL := 1054) (qL := 665) (pR := 12079) (qR := 7621)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
    (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
    (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)

private theorem fpChk_3p_m11 :
    NineAndSevenXMinusHigherCyclesZeroPNT.checkFPGapPlusRange
      1584962500721 1584962500722 (10 ^ 12) 1159878418 11 4175 13 = true := rfl

private theorem oddChk_3p_m11_0 : checkOddTreeFuel 3 true true 11 40 9 3 512 = true := rfl
private theorem oddChk_3p_m11_1 : checkOddTreeFuel 3 true true 11 40 9 1027 512 = true := rfl
private theorem oddChk_3p_m11_2 : checkOddTreeFuel 3 true true 11 40 9 2051 512 = true := rfl
private theorem oddChk_3p_m11_3 : checkOddTreeFuel 3 true true 11 40 9 3075 512 = true := rfl
private theorem oddChk_3p_m11_4 : checkOddTreeFuel 3 true true 11 40 9 4099 512 = true := rfl
private theorem oddChk_3p_m11_5 : checkOddTreeFuel 3 true true 11 40 9 5123 512 = true := rfl
private theorem oddChk_3p_m11_6 : checkOddTreeFuel 3 true true 11 40 9 6147 512 = true := rfl
private theorem oddChk_3p_m11_7 : checkOddTreeFuel 3 true true 11 40 9 7171 512 = true := rfl
private theorem oddChk_3p_m11_8 : checkOddTreeFuel 3 true true 11 40 9 8195 512 = true := rfl
private theorem oddChk_3p_m11_9 : checkOddTreeFuel 3 true true 11 40 9 9219 512 = true := rfl
private theorem oddChk_3p_m11_10 : checkOddTreeFuel 3 true true 11 40 9 10243 512 = true := rfl
private theorem oddChk_3p_m11_11 : checkOddTreeFuel 3 true true 11 40 9 11267 512 = true := rfl
private theorem oddChk_3p_m11_12 : checkOddTreeFuel 3 true true 11 40 9 12291 512 = true := rfl
private theorem oddChk_3p_m11_13 : checkOddTreeFuel 3 true true 11 40 8 13315 184 = true := rfl
private theorem oddChk_3p_m11_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 3 ≤ x) (hhi : x < 13683) :
    syrFuelUnif 3 true x 40 x (11 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m11_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m11_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m11_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m11_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m11_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m11_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m11_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m11_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m11_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m11_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m11_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m11_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m11_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  exact checkOddTreeFuel_mem 8 13315 184 x13 (by decide) oddChk_3p_m11_13 (by decide) hx13 hs13 hlo13 (lt_of_lt_of_le hhi13 (by decide))

/-- **Record (`three_x_plus_one_eleven_cycles_complete_zero_sieve`)**:
Unconditional ZERO-`N₀`-sieve complete classification of positive `11`-cycles of `3x + 1`:
ONLY `11×{1}` (`∀ i, C.t i = 1`), hence ZERO primitive `11`-cycles! -/
theorem three_x_plus_one_eleven_cycles_complete_zero_sieve (C : AxbMCycle 3 1 11) :
    (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  have hK := three_plus_eleven_K_le_4175 C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨_, _, hpos, hub⟩ := SixCyclesAndSevenXFiveCyclesZeroPNT.three_plus_product_and_linear_form C i₀ hmin
  have hu_eq : (C.u i₀ : ℝ) - 1 = (1 : ℝ) * (C.t i₀ : ℝ) := by
    have h := SixCyclesAndSevenXFiveCyclesZeroPNT.three_u_cast (Or.inl rfl) C i₀
    have hR : (C.u i₀ : ℝ) = (C.t i₀ : ℝ) + 1 := by exact_mod_cast h
    linarith
  rw [hu_eq] at hub
  obtain ⟨hL3, hU3, _, _, _, _⟩ := NineAndSevenXMinusHigherCyclesZeroPNT.fp_log2_brackets_12
  obtain ⟨h2lo, _, _, _, _, _⟩ := log257_bounds_15
  push_cast at h2lo
  have hgap := NineAndSevenXMinusHigherCyclesZeroPNT.checkFPGapPlusRange_sound
    1584962500721 1584962500722 (10 ^ 12) 1159878418 13 11 4175 fpChk_3p_m11 C.K C.m_le_K hK
  have ht := NineAndSevenXMinusHigherCyclesZeroPNT.t_min_lt_of_fpGap_plus
    (a := 3) (d := 1) (m := 11) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 13683)
    (L := 1584962500721) (U := 1584962500722) (M := 10 ^ 12) (C := 1159878418)
    (by omega) C.K_pos (by norm_num) (by omega) (C.ht_pos i₀)
    (by push_cast; exact hL3) (by push_cast; exact hU3) (by simpa using hpos) (by simpa using hub)
    hgap (by norm_num; linarith)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
    exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
      (oddChk_3p_m11_range (C.t i₀) (C.ht_odd i₀) hndvd hge3 ht)
  have hall := all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (SixCyclesAndSevenXFiveCyclesZeroPNT.step_3p1_1 C i hi).2.2)
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

/-- Unconditional ZERO-`N₀`-sieve non-existence of primitive `11`-cycles of `3x + 1`. -/
theorem three_x_plus_one_no_primitive_eleven_cycle_zero_sieve (C : AxbMCycle 3 1 11) :
    ¬ C.IsPrimitive :=
  (three_x_plus_one_eleven_cycles_complete_zero_sieve C).2

/-- Direct lift to committed `MCycle 11`: EVERY `C : MCycle 11` satisfies `∀ i, C.x i = 1`,
`¬ Function.Injective C.x`, and `¬ (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C).IsPrimitive`. -/
theorem mCycle_eleven_all_one_zero_sieve (C : MCycle 11) :
    (∀ i, C.x i = 1) ∧ ¬ Function.Injective C.x ∧
      ¬ (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C).IsPrimitive := by
  have h := three_x_plus_one_eleven_cycles_complete_zero_sieve
    (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C)
  have hx : ∀ i, C.x i = 1 := h.1
  refine ⟨hx, ?_, h.2⟩
  intro hinj
  have h01 : C.x ⟨0, by decide⟩ = C.x ⟨1, by decide⟩ := by rw [hx, hx]
  have heq := hinj h01
  have : (0 : ℕ) = 1 := congrArg Fin.val heq
  omega

private theorem three_twelve_D_lt :
    (∑ j ∈ Finset.range 12, (Real.log 3 / Real.log 2) ^ j) < (42793 : ℝ) / 100 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hth_pos : 0 < Real.log 3 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth_lt : Real.log 3 / Real.log 2 <
      ((1098612288668110 : ℝ) / 693147180559945 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]
    have h2lo := (log257_bounds_15).1
    have h3hi := (NineAndSevenXMinusHigherCyclesZeroPNT.log3_bounds_15).2
    push_cast at h2lo h3hi
    nlinarith
  have hsum_lt : (∑ j ∈ Finset.range 12, (Real.log 3 / Real.log 2) ^ j) ≤
      ∑ j ∈ Finset.range 12, ((1098612288668110 : ℝ) / 693147180559945 : ℝ) ^ j := by
    apply Finset.sum_le_sum
    intro j _
    exact pow_le_pow_left₀ (le_of_lt hth_pos) (le_of_lt hth_lt) j
  have hnum : (∑ j ∈ Finset.range 12, ((1098612288668110 : ℝ) / 693147180559945 : ℝ) ^ j) <
      (42793 : ℝ) / 100 := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem three_plus_twelve_K_le_74423 (C : AxbMCycle 3 1 12) : C.K ≤ 74423 := by
  by_contra hgt
  have hK : 74424 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hu2 := SixCyclesAndSevenXFiveCyclesZeroPNT.three_u_ge_two (Or.inl rfl) C i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < C.u i₀))
  have hKlog := lt_trans
    (SixCyclesAndSevenXFiveCyclesZeroPNT.three_K_mul_log2_lt_sum_geom_mul_log_u (Or.inl rfl) (by omega) C i₀)
    (mul_lt_mul_of_pos_right three_twelve_D_lt hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (74424 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) hu2 (by omega) hKlog (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat C.K C.S C.K_pos
  have hgap := SixCyclesAndSevenXFiveCyclesZeroPNT.three_plus_product_and_linear_form C i₀ hmin
  have hbound : Real.exp (-(8 * Real.log 10)) / (C.K : ℝ) ^ ((886 : ℝ) / 100) ≤
      (12 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    have h10_exp : (10 : ℝ) ^ (-8 : ℤ) = Real.exp (-(8 * Real.log 10)) := by
      rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
        show (8 : ℝ) * Real.log 10 = ((8 : ℕ) : ℝ) * Real.log 10 by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity), inv_eq_one_div, one_div]
    rw [h10_exp, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, abs_of_pos hgap.2.2.1] at hlf
    exact le_trans hlf (le_of_lt hgap.2.2.2)
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h7 := log7_45
  unfold SCALE45 at h2 h3 h5 h7
  have hlogK := log_le_of_smooth_frac (M := (74424 : ℝ)) (by norm_num) 0 0 6 3 3 2 0 0 (by norm_num)
  have hlogCm := log_le_of_smooth_frac (M := (10 : ℝ) / 9 * (12 : ℕ)) (by norm_num) 0 5 0 3 1 0 5 0 (by norm_num)
  norm_num at hlogK hlogCm
  have hlog10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 12) (u := C.u i₀)
    (A := 8 * Real.log 10) (B := 886 / 100) (D := (42793 : ℝ) / 100) (K₀ := 74424)
    (logCm := ((0 : ℝ) - (1 : ℝ)) * Real.log 2 + ((5 : ℝ) - (0 : ℝ)) * Real.log 3 +
      ((0 : ℝ) - (5 : ℝ)) * Real.log 5 + ((3 : ℝ) - (0 : ℝ)) * Real.log 7)
    (by norm_num) (by decide) (by norm_num) hu10 (by norm_num) hKlog hbound
    (by push_cast at hlogCm ⊢; linarith)
    (by linarith [h2.1])
    (by rw [hlog10]; linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2, hlogK])
  have hKR : (74424 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

private theorem three_plus_twelve_K_le_6418 (C : AxbMCycle 3 1 12) : C.K ≤ 6418 := by
  have hKmax := three_plus_twelve_K_le_74423 C
  have hD := three_twelve_D_lt
  obtain ⟨h2lo, h2hi, h3lo, h3hi, _, _⟩ := NineAndSevenXMinusHigherCyclesZeroPNT.log237_bounds_25
  obtain ⟨_, _, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨_, h3hi15⟩ := NineAndSevenXMinusHigherCyclesZeroPNT.log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5hi h7hi h3hi15
  have hK_9628 : C.K ≤ 9628 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_frac
      (M := (12 : ℝ) * (31867 : ℕ) / ((9629 : ℕ) * ((72649 : ℝ) / 10000000000))) (by norm_num)
      2 7 4 0 0 0 0 0 (by norm_num)
    have hlogR := log_le_of_smooth_frac
      (M := 1 + (12 : ℝ) * (47468 : ℕ) / ((9629 : ℕ) * ((109296 : ℝ) / 10000000000))) (by norm_num)
      27 0 0 2 0 5 1 0 (by norm_num)
    norm_num at hlogL hlogR
    exact SixCyclesAndSevenXFiveCyclesZeroPNT.three_farey_unimod_elim (Or.inl rfl) (by omega) C
      (D := (42793 : ℝ) / 100)
      (gL := (72649 : ℝ) / 10000000000) (gR := (109296 : ℝ) / 10000000000)
      (by norm_num) hD (lo := 9629) (pL := 50508) (qL := 31867) (pR := 75235) (qR := 47468)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  have hK_7595 : C.K ≤ 7595 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_frac
      (M := (12 : ℝ) * (665 : ℕ) / ((7596 : ℕ) * ((436541 : ℝ) / 10000000000))) (by norm_num)
      18 9 0 0 0 0 4 3 (by norm_num)
    have hlogR := log_le_of_smooth_frac
      (M := 1 + (12 : ℝ) * (14271 : ℕ) / ((7596 : ℕ) * ((1055028 : ℝ) / 10000000000))) (by norm_num)
      31 0 0 2 0 9 2 0 (by norm_num)
    norm_num at hlogL hlogR
    exact SixCyclesAndSevenXFiveCyclesZeroPNT.three_farey_unimod_elim (Or.inl rfl) (by omega) C
      (D := (42793 : ℝ) / 100)
      (gL := (436541 : ℝ) / 10000000000) (gR := (1055028 : ℝ) / 10000000000)
      (by norm_num) hD (lo := 7596) (pL := 1054) (qL := 665) (pR := 22619) (qR := 14271)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  by_contra hgt
  have hlogL := log_le_of_smooth_frac
    (M := (12 : ℝ) * (665 : ℕ) / ((6419 : ℕ) * ((436541 : ℝ) / 10000000000))) (by norm_num)
    0 5 2 4 9 0 0 0 (by norm_num)
  have hlogR := log_le_of_smooth_frac
    (M := 1 + (12 : ℝ) * (7621 : ℕ) / ((6419 : ℕ) * ((5420439 : ℝ) / 10000000000))) (by norm_num)
    29 8 0 0 0 0 8 3 (by norm_num)
  norm_num at hlogL hlogR
  exact SixCyclesAndSevenXFiveCyclesZeroPNT.three_farey_unimod_elim (Or.inl rfl) (by omega) C
    (D := (42793 : ℝ) / 100)
    (gL := (436541 : ℝ) / 10000000000) (gR := (5420439 : ℝ) / 10000000000)
    (by norm_num) hD (lo := 6419) (pL := 1054) (qL := 665) (pR := 12079) (qR := 7621)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
    (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
    (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)

private theorem fpChk_3p_m12 :
    NineAndSevenXMinusHigherCyclesZeroPNT.checkFPGapPlusRange
      1584962500721 1584962500722 (10 ^ 12) 907957898 12 6418 13 = true := rfl

private theorem oddChk_3p_m12_0 : checkOddTreeFuel 3 true true 12 42 9 3 512 = true := rfl
private theorem oddChk_3p_m12_1 : checkOddTreeFuel 3 true true 12 42 9 1027 512 = true := rfl
private theorem oddChk_3p_m12_2 : checkOddTreeFuel 3 true true 12 42 9 2051 512 = true := rfl
private theorem oddChk_3p_m12_3 : checkOddTreeFuel 3 true true 12 42 9 3075 512 = true := rfl
private theorem oddChk_3p_m12_4 : checkOddTreeFuel 3 true true 12 42 9 4099 512 = true := rfl
private theorem oddChk_3p_m12_5 : checkOddTreeFuel 3 true true 12 42 9 5123 512 = true := rfl
private theorem oddChk_3p_m12_6 : checkOddTreeFuel 3 true true 12 42 9 6147 512 = true := rfl
private theorem oddChk_3p_m12_7 : checkOddTreeFuel 3 true true 12 42 9 7171 512 = true := rfl
private theorem oddChk_3p_m12_8 : checkOddTreeFuel 3 true true 12 42 9 8195 512 = true := rfl
private theorem oddChk_3p_m12_9 : checkOddTreeFuel 3 true true 12 42 9 9219 512 = true := rfl
private theorem oddChk_3p_m12_10 : checkOddTreeFuel 3 true true 12 42 9 10243 512 = true := rfl
private theorem oddChk_3p_m12_11 : checkOddTreeFuel 3 true true 12 42 9 11267 512 = true := rfl
private theorem oddChk_3p_m12_12 : checkOddTreeFuel 3 true true 12 42 9 12291 512 = true := rfl
private theorem oddChk_3p_m12_13 : checkOddTreeFuel 3 true true 12 42 9 13315 512 = true := rfl
private theorem oddChk_3p_m12_14 : checkOddTreeFuel 3 true true 12 42 9 14339 512 = true := rfl
private theorem oddChk_3p_m12_15 : checkOddTreeFuel 3 true true 12 42 9 15363 512 = true := rfl
private theorem oddChk_3p_m12_16 : checkOddTreeFuel 3 true true 12 42 9 16387 512 = true := rfl
private theorem oddChk_3p_m12_17 : checkOddTreeFuel 3 true true 12 42 9 17411 512 = true := rfl
private theorem oddChk_3p_m12_18 : checkOddTreeFuel 3 true true 12 42 9 18435 317 = true := rfl
private theorem oddChk_3p_m12_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 3 ≤ x) (hhi : x < 19068) :
    syrFuelUnif 3 true x 42 x (12 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m12_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  exact checkOddTreeFuel_mem 9 18435 317 x18 (by decide) oddChk_3p_m12_18 (by decide) hx18 hs18 hlo18 (lt_of_lt_of_le hhi18 (by decide))

/-- **Record (`three_x_plus_one_twelve_cycles_complete_zero_sieve`)**:
Unconditional ZERO-`N₀`-sieve complete classification of positive `12`-cycles of `3x + 1`:
ONLY `12×{1}` (`∀ i, C.t i = 1`), hence ZERO primitive `12`-cycles! -/
theorem three_x_plus_one_twelve_cycles_complete_zero_sieve (C : AxbMCycle 3 1 12) :
    (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  have hK := three_plus_twelve_K_le_6418 C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨_, _, hpos, hub⟩ := SixCyclesAndSevenXFiveCyclesZeroPNT.three_plus_product_and_linear_form C i₀ hmin
  have hu_eq : (C.u i₀ : ℝ) - 1 = (1 : ℝ) * (C.t i₀ : ℝ) := by
    have h := SixCyclesAndSevenXFiveCyclesZeroPNT.three_u_cast (Or.inl rfl) C i₀
    have hR : (C.u i₀ : ℝ) = (C.t i₀ : ℝ) + 1 := by exact_mod_cast h
    linarith
  rw [hu_eq] at hub
  obtain ⟨hL3, hU3, _, _, _, _⟩ := NineAndSevenXMinusHigherCyclesZeroPNT.fp_log2_brackets_12
  obtain ⟨h2lo, _, _, _, _, _⟩ := log257_bounds_15
  push_cast at h2lo
  have hgap := NineAndSevenXMinusHigherCyclesZeroPNT.checkFPGapPlusRange_sound
    1584962500721 1584962500722 (10 ^ 12) 907957898 13 12 6418 fpChk_3p_m12 C.K C.m_le_K hK
  have ht := NineAndSevenXMinusHigherCyclesZeroPNT.t_min_lt_of_fpGap_plus
    (a := 3) (d := 1) (m := 12) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 19068)
    (L := 1584962500721) (U := 1584962500722) (M := 10 ^ 12) (C := 907957898)
    (by omega) C.K_pos (by norm_num) (by omega) (C.ht_pos i₀)
    (by push_cast; exact hL3) (by push_cast; exact hU3) (by simpa using hpos) (by simpa using hub)
    hgap (by norm_num; linarith)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
    exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
      (oddChk_3p_m12_range (C.t i₀) (C.ht_odd i₀) hndvd hge3 ht)
  have hall := all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (SixCyclesAndSevenXFiveCyclesZeroPNT.step_3p1_1 C i hi).2.2)
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

/-- Unconditional ZERO-`N₀`-sieve non-existence of primitive `12`-cycles of `3x + 1`. -/
theorem three_x_plus_one_no_primitive_twelve_cycle_zero_sieve (C : AxbMCycle 3 1 12) :
    ¬ C.IsPrimitive :=
  (three_x_plus_one_twelve_cycles_complete_zero_sieve C).2

/-- Direct lift to committed `MCycle 12`: EVERY `C : MCycle 12` satisfies `∀ i, C.x i = 1`,
`¬ Function.Injective C.x`, and `¬ (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C).IsPrimitive`. -/
theorem mCycle_twelve_all_one_zero_sieve (C : MCycle 12) :
    (∀ i, C.x i = 1) ∧ ¬ Function.Injective C.x ∧
      ¬ (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C).IsPrimitive := by
  have h := three_x_plus_one_twelve_cycles_complete_zero_sieve
    (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C)
  have hx : ∀ i, C.x i = 1 := h.1
  refine ⟨hx, ?_, h.2⟩
  intro hinj
  have h01 : C.x ⟨0, by decide⟩ = C.x ⟨1, by decide⟩ := by rw [hx, hx]
  have heq := hinj h01
  have : (0 : ℕ) = 1 := congrArg Fin.val heq
  omega

end ThreeXPlusOneElevenTwelveCycles

/-! ## §2A. `9x ± 1`, `m = 7` ZERO-PNT Complete Classification -/

section NineXOneSevenCycles

private theorem nine_seven_D :
    ∑ j ∈ Finset.range 7, (((2197224577336219382790490473845051409294981116 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((148171 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem nine_seven_K_le_295658 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 9 b 7) : C.K ≤ 295658 := by
  by_contra hgt
  have hK : 295659 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD_bound := axb_K_log2_lt_D_log_u (by omega) (by decide) hb C i₀ log9_45
    (by simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact nine_seven_D)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (295659 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hD_bound
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have h2K_pos : 1 ≤ 2 * C.K := by have := C.K_pos; omega
  have hlf := SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat (2 * C.K) C.S h2K_pos
  have hgap := C.abs_linear_form_lt (by omega) (by decide) hb i₀ hmin
  have hlog9 : (C.K : ℝ) * Real.log (9 : ℕ) = ((2 * C.K : ℕ) : ℝ) * Real.log 3 := by
    push_cast; rw [NineAndSevenXMinusHigherCyclesZeroPNT.log_nine_eq_two_mul_log_three]; ring
  rw [hlog9] at hgap
  have hK_pos : (0 : ℝ) < (C.K : ℝ) := Nat.cast_pos.mpr C.K_pos
  have h10_exp : (10 : ℝ) ^ (-8 : ℤ) = Real.exp (-(8 * Real.log 10)) := by
    rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
      show (8 : ℝ) * Real.log 10 = ((8 : ℕ) : ℝ) * Real.log 10 by norm_num,
      ← Real.log_pow, Real.exp_log (by positivity), inv_eq_one_div, one_div]
  have h2_exp : (2 : ℝ) ^ (-(886 / 100 : ℝ)) = Real.exp (-(((886 : ℝ) / 100) * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
  have hmul_rpow : ((2 * C.K : ℕ) : ℝ) ^ (-(886 / 100 : ℝ)) =
      (2 : ℝ) ^ (-(886 / 100 : ℝ)) * (C.K : ℝ) ^ (-(886 / 100 : ℝ)) := by
    push_cast; exact Real.mul_rpow (by positivity) (le_of_lt hK_pos)
  rw [hmul_rpow, h10_exp, h2_exp, Real.rpow_neg (le_of_lt hK_pos), ← mul_assoc,
    ← Real.exp_add, ← div_eq_mul_inv] at hlf
  have hrew : -(8 * Real.log 10) + -((886 : ℝ) / 100 * Real.log 2) =
      -(8 * Real.log 10 + (886 : ℝ) / 100 * Real.log 2) := by ring
  rw [hrew] at hlf
  have hbound := le_trans hlf (le_of_lt hgap)
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h7 := log7_45
  unfold SCALE45 at h2 h3 h5 h7
  have hlogK := log_le_of_smooth_frac (M := (295659 : ℝ)) (by norm_num) 27 10 0 0 0 0 7 3 (by norm_num)
  have hlogCm := log_le_of_smooth_frac (M := (10 : ℝ) / 9 * (7 : ℕ)) (by norm_num) 1 0 1 1 0 2 0 0 (by norm_num)
  norm_num at hlogK hlogCm
  have hlog10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 7) (u := C.u i₀)
    (A := 8 * Real.log 10 + (886 / 100 : ℝ) * Real.log 2) (B := 886 / 100)
    (D := (148171 : ℝ) / 100) (K₀ := 295659)
    (logCm := ((1 : ℝ) - (0 : ℝ)) * Real.log 2 + ((0 : ℝ) - (2 : ℝ)) * Real.log 3 +
      ((1 : ℝ) - (0 : ℝ)) * Real.log 5 + ((1 : ℝ) - (0 : ℝ)) * Real.log 7)
    (by norm_num) (by decide) (by norm_num) hu10 (by norm_num) hD_bound hbound
    (by push_cast at hlogCm ⊢; linarith)
    (by linarith [h2.1])
    (by rw [hlog10]; linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2, hlogK])
  have hKR : (295659 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

private theorem fareyChk_9_m7 :
    checkFareyChain 7 148171 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2197224577336219382790490473845051409294981114 2197224577336219382790490473845051409294981116 295658 28522
      [(41488, 780239, 246138, 603988, 190537, 95, 112),
       (28523, 101016, 31867, 75235, 23734, 77, 77)] = true := rfl

private theorem nine_seven_Kprime_le_28522 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 9 b 7) (i₀ : Fin 7) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 28522 := by
  have hKmax := nine_seven_K_le_295658 hb C
  have hD_bound := axb_K_log2_lt_D_log_u (by omega) (by decide) hb C i₀ log9_45
    (by simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact nine_seven_D)
  exact Kprime_le_of_checkFareyChain (by omega) (by decide) hb C i₀ hmin log9_45 hD_bound
    [(41488, 780239, 246138, 603988, 190537, 95, 112),
       (28523, 101016, 31867, 75235, 23734, 77, 77)]
    295658 28522 fareyChk_9_m7 (Nat.div_le_of_le_mul (calc C.K ≤ 295658 := hKmax
      _ ≤ Nat.gcd C.S C.K * 295658 := Nat.le_mul_of_pos_left 295658
          (Nat.gcd_pos_of_pos_right C.S C.K_pos)))

private theorem fpChkP_9_m7_0 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 1 1024 = true := rfl
private theorem fpChkP_9_m7_1 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 1025 1024 = true := rfl
private theorem fpChkP_9_m7_2 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 2049 1024 = true := rfl
private theorem fpChkP_9_m7_3 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 3073 1024 = true := rfl
private theorem fpChkP_9_m7_4 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 4097 1024 = true := rfl
private theorem fpChkP_9_m7_5 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 5121 1024 = true := rfl
private theorem fpChkP_9_m7_6 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 6145 1024 = true := rfl
private theorem fpChkP_9_m7_7 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 7169 1024 = true := rfl
private theorem fpChkP_9_m7_8 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 8193 1024 = true := rfl
private theorem fpChkP_9_m7_9 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 9217 1024 = true := rfl
private theorem fpChkP_9_m7_10 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 10241 1024 = true := rfl
private theorem fpChkP_9_m7_11 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 11265 1024 = true := rfl
private theorem fpChkP_9_m7_12 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 12289 1024 = true := rfl
private theorem fpChkP_9_m7_13 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 13313 1024 = true := rfl
private theorem fpChkP_9_m7_14 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 14337 1024 = true := rfl
private theorem fpChkP_9_m7_15 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 15361 1024 = true := rfl
private theorem fpChkP_9_m7_16 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 16385 1024 = true := rfl
private theorem fpChkP_9_m7_17 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 17409 1024 = true := rfl
private theorem fpChkP_9_m7_18 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 18433 1024 = true := rfl
private theorem fpChkP_9_m7_19 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 19457 1024 = true := rfl
private theorem fpChkP_9_m7_20 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 20481 1024 = true := rfl
private theorem fpChkP_9_m7_21 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 21505 1024 = true := rfl
private theorem fpChkP_9_m7_22 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 22529 1024 = true := rfl
private theorem fpChkP_9_m7_23 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 23553 1024 = true := rfl
private theorem fpChkP_9_m7_24 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 24577 1024 = true := rfl
private theorem fpChkP_9_m7_25 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 25601 1024 = true := rfl
private theorem fpChkP_9_m7_26 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 26625 1024 = true := rfl
private theorem fpChkP_9_m7_27 : checkFPPlusTree 7 3169925001442 3169925001443 15751838 10 27649 874 = true := rfl
private theorem fpChkP_9_m7_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 28522) :
    fpGapOkPlus 7 3169925001442 3169925001443 15751838 k := by
  refine fpPlus_step (by decide) fpChkP_9_m7_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_9_m7_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_9_m7_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_9_m7_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_9_m7_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_9_m7_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_9_m7_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_9_m7_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpPlus_step (by decide) fpChkP_9_m7_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpPlus_step (by decide) fpChkP_9_m7_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpPlus_step (by decide) fpChkP_9_m7_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  refine fpPlus_step (by decide) fpChkP_9_m7_11 (fun k12 hlo12 hhi12 => ?_) k11 hlo11 hhi11
  refine fpPlus_step (by decide) fpChkP_9_m7_12 (fun k13 hlo13 hhi13 => ?_) k12 hlo12 hhi12
  refine fpPlus_step (by decide) fpChkP_9_m7_13 (fun k14 hlo14 hhi14 => ?_) k13 hlo13 hhi13
  refine fpPlus_step (by decide) fpChkP_9_m7_14 (fun k15 hlo15 hhi15 => ?_) k14 hlo14 hhi14
  refine fpPlus_step (by decide) fpChkP_9_m7_15 (fun k16 hlo16 hhi16 => ?_) k15 hlo15 hhi15
  refine fpPlus_step (by decide) fpChkP_9_m7_16 (fun k17 hlo17 hhi17 => ?_) k16 hlo16 hhi16
  refine fpPlus_step (by decide) fpChkP_9_m7_17 (fun k18 hlo18 hhi18 => ?_) k17 hlo17 hhi17
  refine fpPlus_step (by decide) fpChkP_9_m7_18 (fun k19 hlo19 hhi19 => ?_) k18 hlo18 hhi18
  refine fpPlus_step (by decide) fpChkP_9_m7_19 (fun k20 hlo20 hhi20 => ?_) k19 hlo19 hhi19
  refine fpPlus_step (by decide) fpChkP_9_m7_20 (fun k21 hlo21 hhi21 => ?_) k20 hlo20 hhi20
  refine fpPlus_step (by decide) fpChkP_9_m7_21 (fun k22 hlo22 hhi22 => ?_) k21 hlo21 hhi21
  refine fpPlus_step (by decide) fpChkP_9_m7_22 (fun k23 hlo23 hhi23 => ?_) k22 hlo22 hhi22
  refine fpPlus_step (by decide) fpChkP_9_m7_23 (fun k24 hlo24 hhi24 => ?_) k23 hlo23 hhi23
  refine fpPlus_step (by decide) fpChkP_9_m7_24 (fun k25 hlo25 hhi25 => ?_) k24 hlo24 hhi24
  refine fpPlus_step (by decide) fpChkP_9_m7_25 (fun k26 hlo26 hhi26 => ?_) k25 hlo25 hhi25
  refine fpPlus_step (by decide) fpChkP_9_m7_26 (fun k27 hlo27 hhi27 => ?_) k26 hlo26 hhi26
  exact checkFPPlusTree_mem_local 10 27649 874 k27 (by decide) fpChkP_9_m7_27 hlo27 (Nat.lt_of_le_of_lt hhi27 (by decide))

private theorem oddChkP_9_m7_0 : checkOddTreeFuel 9 true true 7 41 9 1 512 = true := rfl
private theorem oddChkP_9_m7_1 : checkOddTreeFuel 9 true true 7 41 9 1025 512 = true := rfl
private theorem oddChkP_9_m7_2 : checkOddTreeFuel 9 true true 7 41 9 2049 512 = true := rfl
private theorem oddChkP_9_m7_3 : checkOddTreeFuel 9 true true 7 41 9 3073 512 = true := rfl
private theorem oddChkP_9_m7_4 : checkOddTreeFuel 9 true true 7 41 9 4097 512 = true := rfl
private theorem oddChkP_9_m7_5 : checkOddTreeFuel 9 true true 7 41 9 5121 512 = true := rfl
private theorem oddChkP_9_m7_6 : checkOddTreeFuel 9 true true 7 41 9 6145 512 = true := rfl
private theorem oddChkP_9_m7_7 : checkOddTreeFuel 9 true true 7 41 9 7169 512 = true := rfl
private theorem oddChkP_9_m7_8 : checkOddTreeFuel 9 true true 7 41 9 8193 512 = true := rfl
private theorem oddChkP_9_m7_9 : checkOddTreeFuel 9 true true 7 41 9 9217 512 = true := rfl
private theorem oddChkP_9_m7_10 : checkOddTreeFuel 9 true true 7 41 9 10241 512 = true := rfl
private theorem oddChkP_9_m7_11 : checkOddTreeFuel 9 true true 7 41 9 11265 512 = true := rfl
private theorem oddChkP_9_m7_12 : checkOddTreeFuel 9 true true 7 41 9 12289 512 = true := rfl
private theorem oddChkP_9_m7_13 : checkOddTreeFuel 9 true true 7 41 9 13313 512 = true := rfl
private theorem oddChkP_9_m7_14 : checkOddTreeFuel 9 true true 7 41 9 14337 512 = true := rfl
private theorem oddChkP_9_m7_15 : checkOddTreeFuel 9 true true 7 41 9 15361 512 = true := rfl
private theorem oddChkP_9_m7_16 : checkOddTreeFuel 9 true true 7 41 9 16385 512 = true := rfl
private theorem oddChkP_9_m7_17 : checkOddTreeFuel 9 true true 7 41 9 17409 512 = true := rfl
private theorem oddChkP_9_m7_18 : checkOddTreeFuel 9 true true 7 41 9 18433 512 = true := rfl
private theorem oddChkP_9_m7_19 : checkOddTreeFuel 9 true true 7 41 9 19457 512 = true := rfl
private theorem oddChkP_9_m7_20 : checkOddTreeFuel 9 true true 7 41 9 20481 512 = true := rfl
private theorem oddChkP_9_m7_21 : checkOddTreeFuel 9 true true 7 41 9 21505 512 = true := rfl
private theorem oddChkP_9_m7_22 : checkOddTreeFuel 9 true true 7 41 9 22529 512 = true := rfl
private theorem oddChkP_9_m7_23 : checkOddTreeFuel 9 true true 7 41 9 23553 512 = true := rfl
private theorem oddChkP_9_m7_24 : checkOddTreeFuel 9 true true 7 41 9 24577 512 = true := rfl
private theorem oddChkP_9_m7_25 : checkOddTreeFuel 9 true true 7 41 9 25601 512 = true := rfl
private theorem oddChkP_9_m7_26 : checkOddTreeFuel 9 true true 7 41 9 26625 512 = true := rfl
private theorem oddChkP_9_m7_27 : checkOddTreeFuel 9 true true 7 41 9 27649 512 = true := rfl
private theorem oddChkP_9_m7_28 : checkOddTreeFuel 9 true true 7 41 9 28673 512 = true := rfl
private theorem oddChkP_9_m7_29 : checkOddTreeFuel 9 true true 7 41 9 29697 512 = true := rfl
private theorem oddChkP_9_m7_30 : checkOddTreeFuel 9 true true 7 41 9 30721 512 = true := rfl
private theorem oddChkP_9_m7_31 : checkOddTreeFuel 9 true true 7 41 9 31745 512 = true := rfl
private theorem oddChkP_9_m7_32 : checkOddTreeFuel 9 true true 7 41 9 32769 512 = true := rfl
private theorem oddChkP_9_m7_33 : checkOddTreeFuel 9 true true 7 41 9 33793 512 = true := rfl
private theorem oddChkP_9_m7_34 : checkOddTreeFuel 9 true true 7 41 9 34817 512 = true := rfl
private theorem oddChkP_9_m7_35 : checkOddTreeFuel 9 true true 7 41 9 35841 512 = true := rfl
private theorem oddChkP_9_m7_36 : checkOddTreeFuel 9 true true 7 41 9 36865 512 = true := rfl
private theorem oddChkP_9_m7_37 : checkOddTreeFuel 9 true true 7 41 9 37889 512 = true := rfl
private theorem oddChkP_9_m7_38 : checkOddTreeFuel 9 true true 7 41 9 38913 512 = true := rfl
private theorem oddChkP_9_m7_39 : checkOddTreeFuel 9 true true 7 41 9 39937 512 = true := rfl
private theorem oddChkP_9_m7_40 : checkOddTreeFuel 9 true true 7 41 9 40961 512 = true := rfl
private theorem oddChkP_9_m7_41 : checkOddTreeFuel 9 true true 7 41 9 41985 512 = true := rfl
private theorem oddChkP_9_m7_42 : checkOddTreeFuel 9 true true 7 41 9 43009 512 = true := rfl
private theorem oddChkP_9_m7_43 : checkOddTreeFuel 9 true true 7 41 9 44033 512 = true := rfl
private theorem oddChkP_9_m7_44 : checkOddTreeFuel 9 true true 7 41 9 45057 512 = true := rfl
private theorem oddChkP_9_m7_45 : checkOddTreeFuel 9 true true 7 41 9 46081 512 = true := rfl
private theorem oddChkP_9_m7_46 : checkOddTreeFuel 9 true true 7 41 9 47105 512 = true := rfl
private theorem oddChkP_9_m7_47 : checkOddTreeFuel 9 true true 7 41 9 48129 512 = true := rfl
private theorem oddChkP_9_m7_48 : checkOddTreeFuel 9 true true 7 41 9 49153 512 = true := rfl
private theorem oddChkP_9_m7_49 : checkOddTreeFuel 9 true true 7 41 9 50177 512 = true := rfl
private theorem oddChkP_9_m7_50 : checkOddTreeFuel 9 true true 7 41 9 51201 512 = true := rfl
private theorem oddChkP_9_m7_51 : checkOddTreeFuel 9 true true 7 41 9 52225 512 = true := rfl
private theorem oddChkP_9_m7_52 : checkOddTreeFuel 9 true true 7 41 9 53249 512 = true := rfl
private theorem oddChkP_9_m7_53 : checkOddTreeFuel 9 true true 7 41 9 54273 512 = true := rfl
private theorem oddChkP_9_m7_54 : checkOddTreeFuel 9 true true 7 41 9 55297 512 = true := rfl
private theorem oddChkP_9_m7_55 : checkOddTreeFuel 9 true true 7 41 9 56321 512 = true := rfl
private theorem oddChkP_9_m7_56 : checkOddTreeFuel 9 true true 7 41 9 57345 512 = true := rfl
private theorem oddChkP_9_m7_57 : checkOddTreeFuel 9 true true 7 41 9 58369 512 = true := rfl
private theorem oddChkP_9_m7_58 : checkOddTreeFuel 9 true true 7 41 9 59393 512 = true := rfl
private theorem oddChkP_9_m7_59 : checkOddTreeFuel 9 true true 7 41 9 60417 512 = true := rfl
private theorem oddChkP_9_m7_60 : checkOddTreeFuel 9 true true 7 41 9 61441 512 = true := rfl
private theorem oddChkP_9_m7_61 : checkOddTreeFuel 9 true true 7 41 9 62465 512 = true := rfl
private theorem oddChkP_9_m7_62 : checkOddTreeFuel 9 true true 7 41 9 63489 512 = true := rfl
private theorem oddChkP_9_m7_63 : checkOddTreeFuel 9 true true 7 41 9 64513 512 = true := rfl
private theorem oddChkP_9_m7_64 : checkOddTreeFuel 9 true true 7 41 9 65537 512 = true := rfl
private theorem oddChkP_9_m7_65 : checkOddTreeFuel 9 true true 7 41 9 66561 512 = true := rfl
private theorem oddChkP_9_m7_66 : checkOddTreeFuel 9 true true 7 41 9 67585 512 = true := rfl
private theorem oddChkP_9_m7_67 : checkOddTreeFuel 9 true true 7 41 9 68609 512 = true := rfl
private theorem oddChkP_9_m7_68 : checkOddTreeFuel 9 true true 7 41 9 69633 512 = true := rfl
private theorem oddChkP_9_m7_69 : checkOddTreeFuel 9 true true 7 41 9 70657 512 = true := rfl
private theorem oddChkP_9_m7_70 : checkOddTreeFuel 9 true true 7 41 9 71681 512 = true := rfl
private theorem oddChkP_9_m7_71 : checkOddTreeFuel 9 true true 7 41 9 72705 512 = true := rfl
private theorem oddChkP_9_m7_72 : checkOddTreeFuel 9 true true 7 41 9 73729 512 = true := rfl
private theorem oddChkP_9_m7_73 : checkOddTreeFuel 9 true true 7 41 9 74753 512 = true := rfl
private theorem oddChkP_9_m7_74 : checkOddTreeFuel 9 true true 7 41 9 75777 512 = true := rfl
private theorem oddChkP_9_m7_75 : checkOddTreeFuel 9 true true 7 41 9 76801 512 = true := rfl
private theorem oddChkP_9_m7_76 : checkOddTreeFuel 9 true true 7 41 9 77825 512 = true := rfl
private theorem oddChkP_9_m7_77 : checkOddTreeFuel 9 true true 7 41 9 78849 512 = true := rfl
private theorem oddChkP_9_m7_78 : checkOddTreeFuel 9 true true 7 41 9 79873 512 = true := rfl
private theorem oddChkP_9_m7_79 : checkOddTreeFuel 9 true true 7 41 9 80897 512 = true := rfl
private theorem oddChkP_9_m7_80 : checkOddTreeFuel 9 true true 7 41 9 81921 512 = true := rfl
private theorem oddChkP_9_m7_81 : checkOddTreeFuel 9 true true 7 41 9 82945 512 = true := rfl
private theorem oddChkP_9_m7_82 : checkOddTreeFuel 9 true true 7 41 9 83969 512 = true := rfl
private theorem oddChkP_9_m7_83 : checkOddTreeFuel 9 true true 7 41 9 84993 512 = true := rfl
private theorem oddChkP_9_m7_84 : checkOddTreeFuel 9 true true 7 41 9 86017 512 = true := rfl
private theorem oddChkP_9_m7_85 : checkOddTreeFuel 9 true true 7 41 9 87041 512 = true := rfl
private theorem oddChkP_9_m7_86 : checkOddTreeFuel 9 true true 7 41 9 88065 512 = true := rfl
private theorem oddChkP_9_m7_87 : checkOddTreeFuel 9 true true 7 41 9 89089 512 = true := rfl
private theorem oddChkP_9_m7_88 : checkOddTreeFuel 9 true true 7 41 9 90113 512 = true := rfl
private theorem oddChkP_9_m7_89 : checkOddTreeFuel 9 true true 7 41 8 91137 227 = true := rfl
private theorem oddChkP_9_m7_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 91590) :
    syrFuelUnif 9 true x 41 x (7 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_18 (fun x19 hx19 hs19 hlo19 hhi19 => ?_) x18 hx18 hs18 hlo18 hhi18
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_19 (fun x20 hx20 hs20 hlo20 hhi20 => ?_) x19 hx19 hs19 hlo19 hhi19
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_20 (fun x21 hx21 hs21 hlo21 hhi21 => ?_) x20 hx20 hs20 hlo20 hhi20
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_21 (fun x22 hx22 hs22 hlo22 hhi22 => ?_) x21 hx21 hs21 hlo21 hhi21
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_22 (fun x23 hx23 hs23 hlo23 hhi23 => ?_) x22 hx22 hs22 hlo22 hhi22
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_23 (fun x24 hx24 hs24 hlo24 hhi24 => ?_) x23 hx23 hs23 hlo23 hhi23
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_24 (fun x25 hx25 hs25 hlo25 hhi25 => ?_) x24 hx24 hs24 hlo24 hhi24
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_25 (fun x26 hx26 hs26 hlo26 hhi26 => ?_) x25 hx25 hs25 hlo25 hhi25
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_26 (fun x27 hx27 hs27 hlo27 hhi27 => ?_) x26 hx26 hs26 hlo26 hhi26
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_27 (fun x28 hx28 hs28 hlo28 hhi28 => ?_) x27 hx27 hs27 hlo27 hhi27
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_28 (fun x29 hx29 hs29 hlo29 hhi29 => ?_) x28 hx28 hs28 hlo28 hhi28
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_29 (fun x30 hx30 hs30 hlo30 hhi30 => ?_) x29 hx29 hs29 hlo29 hhi29
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_30 (fun x31 hx31 hs31 hlo31 hhi31 => ?_) x30 hx30 hs30 hlo30 hhi30
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_31 (fun x32 hx32 hs32 hlo32 hhi32 => ?_) x31 hx31 hs31 hlo31 hhi31
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_32 (fun x33 hx33 hs33 hlo33 hhi33 => ?_) x32 hx32 hs32 hlo32 hhi32
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_33 (fun x34 hx34 hs34 hlo34 hhi34 => ?_) x33 hx33 hs33 hlo33 hhi33
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_34 (fun x35 hx35 hs35 hlo35 hhi35 => ?_) x34 hx34 hs34 hlo34 hhi34
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_35 (fun x36 hx36 hs36 hlo36 hhi36 => ?_) x35 hx35 hs35 hlo35 hhi35
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_36 (fun x37 hx37 hs37 hlo37 hhi37 => ?_) x36 hx36 hs36 hlo36 hhi36
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_37 (fun x38 hx38 hs38 hlo38 hhi38 => ?_) x37 hx37 hs37 hlo37 hhi37
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_38 (fun x39 hx39 hs39 hlo39 hhi39 => ?_) x38 hx38 hs38 hlo38 hhi38
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_39 (fun x40 hx40 hs40 hlo40 hhi40 => ?_) x39 hx39 hs39 hlo39 hhi39
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_40 (fun x41 hx41 hs41 hlo41 hhi41 => ?_) x40 hx40 hs40 hlo40 hhi40
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_41 (fun x42 hx42 hs42 hlo42 hhi42 => ?_) x41 hx41 hs41 hlo41 hhi41
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_42 (fun x43 hx43 hs43 hlo43 hhi43 => ?_) x42 hx42 hs42 hlo42 hhi42
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_43 (fun x44 hx44 hs44 hlo44 hhi44 => ?_) x43 hx43 hs43 hlo43 hhi43
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_44 (fun x45 hx45 hs45 hlo45 hhi45 => ?_) x44 hx44 hs44 hlo44 hhi44
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_45 (fun x46 hx46 hs46 hlo46 hhi46 => ?_) x45 hx45 hs45 hlo45 hhi45
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_46 (fun x47 hx47 hs47 hlo47 hhi47 => ?_) x46 hx46 hs46 hlo46 hhi46
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_47 (fun x48 hx48 hs48 hlo48 hhi48 => ?_) x47 hx47 hs47 hlo47 hhi47
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_48 (fun x49 hx49 hs49 hlo49 hhi49 => ?_) x48 hx48 hs48 hlo48 hhi48
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_49 (fun x50 hx50 hs50 hlo50 hhi50 => ?_) x49 hx49 hs49 hlo49 hhi49
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_50 (fun x51 hx51 hs51 hlo51 hhi51 => ?_) x50 hx50 hs50 hlo50 hhi50
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_51 (fun x52 hx52 hs52 hlo52 hhi52 => ?_) x51 hx51 hs51 hlo51 hhi51
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_52 (fun x53 hx53 hs53 hlo53 hhi53 => ?_) x52 hx52 hs52 hlo52 hhi52
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_53 (fun x54 hx54 hs54 hlo54 hhi54 => ?_) x53 hx53 hs53 hlo53 hhi53
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_54 (fun x55 hx55 hs55 hlo55 hhi55 => ?_) x54 hx54 hs54 hlo54 hhi54
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_55 (fun x56 hx56 hs56 hlo56 hhi56 => ?_) x55 hx55 hs55 hlo55 hhi55
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_56 (fun x57 hx57 hs57 hlo57 hhi57 => ?_) x56 hx56 hs56 hlo56 hhi56
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_57 (fun x58 hx58 hs58 hlo58 hhi58 => ?_) x57 hx57 hs57 hlo57 hhi57
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_58 (fun x59 hx59 hs59 hlo59 hhi59 => ?_) x58 hx58 hs58 hlo58 hhi58
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_59 (fun x60 hx60 hs60 hlo60 hhi60 => ?_) x59 hx59 hs59 hlo59 hhi59
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_60 (fun x61 hx61 hs61 hlo61 hhi61 => ?_) x60 hx60 hs60 hlo60 hhi60
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_61 (fun x62 hx62 hs62 hlo62 hhi62 => ?_) x61 hx61 hs61 hlo61 hhi61
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_62 (fun x63 hx63 hs63 hlo63 hhi63 => ?_) x62 hx62 hs62 hlo62 hhi62
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_63 (fun x64 hx64 hs64 hlo64 hhi64 => ?_) x63 hx63 hs63 hlo63 hhi63
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_64 (fun x65 hx65 hs65 hlo65 hhi65 => ?_) x64 hx64 hs64 hlo64 hhi64
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_65 (fun x66 hx66 hs66 hlo66 hhi66 => ?_) x65 hx65 hs65 hlo65 hhi65
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_66 (fun x67 hx67 hs67 hlo67 hhi67 => ?_) x66 hx66 hs66 hlo66 hhi66
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_67 (fun x68 hx68 hs68 hlo68 hhi68 => ?_) x67 hx67 hs67 hlo67 hhi67
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_68 (fun x69 hx69 hs69 hlo69 hhi69 => ?_) x68 hx68 hs68 hlo68 hhi68
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_69 (fun x70 hx70 hs70 hlo70 hhi70 => ?_) x69 hx69 hs69 hlo69 hhi69
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_70 (fun x71 hx71 hs71 hlo71 hhi71 => ?_) x70 hx70 hs70 hlo70 hhi70
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_71 (fun x72 hx72 hs72 hlo72 hhi72 => ?_) x71 hx71 hs71 hlo71 hhi71
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_72 (fun x73 hx73 hs73 hlo73 hhi73 => ?_) x72 hx72 hs72 hlo72 hhi72
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_73 (fun x74 hx74 hs74 hlo74 hhi74 => ?_) x73 hx73 hs73 hlo73 hhi73
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_74 (fun x75 hx75 hs75 hlo75 hhi75 => ?_) x74 hx74 hs74 hlo74 hhi74
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_75 (fun x76 hx76 hs76 hlo76 hhi76 => ?_) x75 hx75 hs75 hlo75 hhi75
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_76 (fun x77 hx77 hs77 hlo77 hhi77 => ?_) x76 hx76 hs76 hlo76 hhi76
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_77 (fun x78 hx78 hs78 hlo78 hhi78 => ?_) x77 hx77 hs77 hlo77 hhi77
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_78 (fun x79 hx79 hs79 hlo79 hhi79 => ?_) x78 hx78 hs78 hlo78 hhi78
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_79 (fun x80 hx80 hs80 hlo80 hhi80 => ?_) x79 hx79 hs79 hlo79 hhi79
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_80 (fun x81 hx81 hs81 hlo81 hhi81 => ?_) x80 hx80 hs80 hlo80 hhi80
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_81 (fun x82 hx82 hs82 hlo82 hhi82 => ?_) x81 hx81 hs81 hlo81 hhi81
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_82 (fun x83 hx83 hs83 hlo83 hhi83 => ?_) x82 hx82 hs82 hlo82 hhi82
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_83 (fun x84 hx84 hs84 hlo84 hhi84 => ?_) x83 hx83 hs83 hlo83 hhi83
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_84 (fun x85 hx85 hs85 hlo85 hhi85 => ?_) x84 hx84 hs84 hlo84 hhi84
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_85 (fun x86 hx86 hs86 hlo86 hhi86 => ?_) x85 hx85 hs85 hlo85 hhi85
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_86 (fun x87 hx87 hs87 hlo87 hhi87 => ?_) x86 hx86 hs86 hlo86 hhi86
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_87 (fun x88 hx88 hs88 hlo88 hhi88 => ?_) x87 hx87 hs87 hlo87 hhi87
  refine oddDropFuel_step (by decide) (by decide) oddChkP_9_m7_88 (fun x89 hx89 hs89 hlo89 hhi89 => ?_) x88 hx88 hs88 hlo88 hhi88
  exact checkOddTreeFuel_mem 8 91137 227 x89 (by decide) oddChkP_9_m7_89 (by decide) hx89 hs89 hlo89 (lt_of_lt_of_le hhi89 (by decide))

private theorem fpChkM_9_m7_0 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 1 1024 = true := rfl
private theorem fpChkM_9_m7_1 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 1025 1024 = true := rfl
private theorem fpChkM_9_m7_2 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 2049 1024 = true := rfl
private theorem fpChkM_9_m7_3 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 3073 1024 = true := rfl
private theorem fpChkM_9_m7_4 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 4097 1024 = true := rfl
private theorem fpChkM_9_m7_5 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 5121 1024 = true := rfl
private theorem fpChkM_9_m7_6 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 6145 1024 = true := rfl
private theorem fpChkM_9_m7_7 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 7169 1024 = true := rfl
private theorem fpChkM_9_m7_8 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 8193 1024 = true := rfl
private theorem fpChkM_9_m7_9 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 9217 1024 = true := rfl
private theorem fpChkM_9_m7_10 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 10241 1024 = true := rfl
private theorem fpChkM_9_m7_11 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 11265 1024 = true := rfl
private theorem fpChkM_9_m7_12 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 12289 1024 = true := rfl
private theorem fpChkM_9_m7_13 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 13313 1024 = true := rfl
private theorem fpChkM_9_m7_14 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 14337 1024 = true := rfl
private theorem fpChkM_9_m7_15 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 15361 1024 = true := rfl
private theorem fpChkM_9_m7_16 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 16385 1024 = true := rfl
private theorem fpChkM_9_m7_17 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 17409 1024 = true := rfl
private theorem fpChkM_9_m7_18 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 18433 1024 = true := rfl
private theorem fpChkM_9_m7_19 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 19457 1024 = true := rfl
private theorem fpChkM_9_m7_20 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 20481 1024 = true := rfl
private theorem fpChkM_9_m7_21 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 21505 1024 = true := rfl
private theorem fpChkM_9_m7_22 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 22529 1024 = true := rfl
private theorem fpChkM_9_m7_23 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 23553 1024 = true := rfl
private theorem fpChkM_9_m7_24 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 24577 1024 = true := rfl
private theorem fpChkM_9_m7_25 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 25601 1024 = true := rfl
private theorem fpChkM_9_m7_26 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 26625 1024 = true := rfl
private theorem fpChkM_9_m7_27 : checkFPMinusTree 7 3169925001442 3169925001443 36727786 10 27649 874 = true := rfl
private theorem fpChkM_9_m7_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 28522) :
    fpGapOkMinus 7 3169925001442 3169925001443 36727786 k := by
  refine fpMinus_step (by decide) fpChkM_9_m7_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_9_m7_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_9_m7_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_9_m7_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpMinus_step (by decide) fpChkM_9_m7_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpMinus_step (by decide) fpChkM_9_m7_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpMinus_step (by decide) fpChkM_9_m7_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpMinus_step (by decide) fpChkM_9_m7_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpMinus_step (by decide) fpChkM_9_m7_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpMinus_step (by decide) fpChkM_9_m7_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpMinus_step (by decide) fpChkM_9_m7_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  refine fpMinus_step (by decide) fpChkM_9_m7_11 (fun k12 hlo12 hhi12 => ?_) k11 hlo11 hhi11
  refine fpMinus_step (by decide) fpChkM_9_m7_12 (fun k13 hlo13 hhi13 => ?_) k12 hlo12 hhi12
  refine fpMinus_step (by decide) fpChkM_9_m7_13 (fun k14 hlo14 hhi14 => ?_) k13 hlo13 hhi13
  refine fpMinus_step (by decide) fpChkM_9_m7_14 (fun k15 hlo15 hhi15 => ?_) k14 hlo14 hhi14
  refine fpMinus_step (by decide) fpChkM_9_m7_15 (fun k16 hlo16 hhi16 => ?_) k15 hlo15 hhi15
  refine fpMinus_step (by decide) fpChkM_9_m7_16 (fun k17 hlo17 hhi17 => ?_) k16 hlo16 hhi16
  refine fpMinus_step (by decide) fpChkM_9_m7_17 (fun k18 hlo18 hhi18 => ?_) k17 hlo17 hhi17
  refine fpMinus_step (by decide) fpChkM_9_m7_18 (fun k19 hlo19 hhi19 => ?_) k18 hlo18 hhi18
  refine fpMinus_step (by decide) fpChkM_9_m7_19 (fun k20 hlo20 hhi20 => ?_) k19 hlo19 hhi19
  refine fpMinus_step (by decide) fpChkM_9_m7_20 (fun k21 hlo21 hhi21 => ?_) k20 hlo20 hhi20
  refine fpMinus_step (by decide) fpChkM_9_m7_21 (fun k22 hlo22 hhi22 => ?_) k21 hlo21 hhi21
  refine fpMinus_step (by decide) fpChkM_9_m7_22 (fun k23 hlo23 hhi23 => ?_) k22 hlo22 hhi22
  refine fpMinus_step (by decide) fpChkM_9_m7_23 (fun k24 hlo24 hhi24 => ?_) k23 hlo23 hhi23
  refine fpMinus_step (by decide) fpChkM_9_m7_24 (fun k25 hlo25 hhi25 => ?_) k24 hlo24 hhi24
  refine fpMinus_step (by decide) fpChkM_9_m7_25 (fun k26 hlo26 hhi26 => ?_) k25 hlo25 hhi25
  refine fpMinus_step (by decide) fpChkM_9_m7_26 (fun k27 hlo27 hhi27 => ?_) k26 hlo26 hhi26
  exact checkFPMinusTree_mem_local 10 27649 874 k27 (by decide) fpChkM_9_m7_27 hlo27 (Nat.lt_of_le_of_lt hhi27 (by decide))

private theorem oddChkM_9_m7_0 : checkOddTreeFuel 9 false true 7 35 9 3 512 = true := rfl
private theorem oddChkM_9_m7_1 : checkOddTreeFuel 9 false true 7 35 9 1027 512 = true := rfl
private theorem oddChkM_9_m7_2 : checkOddTreeFuel 9 false true 7 35 9 2051 512 = true := rfl
private theorem oddChkM_9_m7_3 : checkOddTreeFuel 9 false true 7 35 9 3075 512 = true := rfl
private theorem oddChkM_9_m7_4 : checkOddTreeFuel 9 false true 7 35 9 4099 512 = true := rfl
private theorem oddChkM_9_m7_5 : checkOddTreeFuel 9 false true 7 35 9 5123 512 = true := rfl
private theorem oddChkM_9_m7_6 : checkOddTreeFuel 9 false true 7 35 9 6147 512 = true := rfl
private theorem oddChkM_9_m7_7 : checkOddTreeFuel 9 false true 7 35 9 7171 512 = true := rfl
private theorem oddChkM_9_m7_8 : checkOddTreeFuel 9 false true 7 35 9 8195 512 = true := rfl
private theorem oddChkM_9_m7_9 : checkOddTreeFuel 9 false true 7 35 9 9219 512 = true := rfl
private theorem oddChkM_9_m7_10 : checkOddTreeFuel 9 false true 7 35 9 10243 512 = true := rfl
private theorem oddChkM_9_m7_11 : checkOddTreeFuel 9 false true 7 35 9 11267 512 = true := rfl
private theorem oddChkM_9_m7_12 : checkOddTreeFuel 9 false true 7 35 9 12291 512 = true := rfl
private theorem oddChkM_9_m7_13 : checkOddTreeFuel 9 false true 7 35 9 13315 512 = true := rfl
private theorem oddChkM_9_m7_14 : checkOddTreeFuel 9 false true 7 35 9 14339 512 = true := rfl
private theorem oddChkM_9_m7_15 : checkOddTreeFuel 9 false true 7 35 9 15363 512 = true := rfl
private theorem oddChkM_9_m7_16 : checkOddTreeFuel 9 false true 7 35 9 16387 512 = true := rfl
private theorem oddChkM_9_m7_17 : checkOddTreeFuel 9 false true 7 35 9 17411 512 = true := rfl
private theorem oddChkM_9_m7_18 : checkOddTreeFuel 9 false true 7 35 9 18435 512 = true := rfl
private theorem oddChkM_9_m7_19 : checkOddTreeFuel 9 false true 7 35 9 19459 512 = true := rfl
private theorem oddChkM_9_m7_20 : checkOddTreeFuel 9 false true 7 35 9 20483 512 = true := rfl
private theorem oddChkM_9_m7_21 : checkOddTreeFuel 9 false true 7 35 9 21507 512 = true := rfl
private theorem oddChkM_9_m7_22 : checkOddTreeFuel 9 false true 7 35 9 22531 512 = true := rfl
private theorem oddChkM_9_m7_23 : checkOddTreeFuel 9 false true 7 35 9 23555 512 = true := rfl
private theorem oddChkM_9_m7_24 : checkOddTreeFuel 9 false true 7 35 9 24579 512 = true := rfl
private theorem oddChkM_9_m7_25 : checkOddTreeFuel 9 false true 7 35 9 25603 512 = true := rfl
private theorem oddChkM_9_m7_26 : checkOddTreeFuel 9 false true 7 35 9 26627 512 = true := rfl
private theorem oddChkM_9_m7_27 : checkOddTreeFuel 9 false true 7 35 9 27651 512 = true := rfl
private theorem oddChkM_9_m7_28 : checkOddTreeFuel 9 false true 7 35 9 28675 512 = true := rfl
private theorem oddChkM_9_m7_29 : checkOddTreeFuel 9 false true 7 35 9 29699 512 = true := rfl
private theorem oddChkM_9_m7_30 : checkOddTreeFuel 9 false true 7 35 9 30723 512 = true := rfl
private theorem oddChkM_9_m7_31 : checkOddTreeFuel 9 false true 7 35 9 31747 512 = true := rfl
private theorem oddChkM_9_m7_32 : checkOddTreeFuel 9 false true 7 35 9 32771 512 = true := rfl
private theorem oddChkM_9_m7_33 : checkOddTreeFuel 9 false true 7 35 9 33795 512 = true := rfl
private theorem oddChkM_9_m7_34 : checkOddTreeFuel 9 false true 7 35 9 34819 512 = true := rfl
private theorem oddChkM_9_m7_35 : checkOddTreeFuel 9 false true 7 35 9 35843 512 = true := rfl
private theorem oddChkM_9_m7_36 : checkOddTreeFuel 9 false true 7 35 9 36867 512 = true := rfl
private theorem oddChkM_9_m7_37 : checkOddTreeFuel 9 false true 7 35 9 37891 512 = true := rfl
private theorem oddChkM_9_m7_38 : checkOddTreeFuel 9 false true 7 35 8 38915 183 = true := rfl
private theorem oddChkM_9_m7_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 3 ≤ x) (hhi : x < 39281) :
    syrFuelUnif 9 false x 35 x (7 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_18 (fun x19 hx19 hs19 hlo19 hhi19 => ?_) x18 hx18 hs18 hlo18 hhi18
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_19 (fun x20 hx20 hs20 hlo20 hhi20 => ?_) x19 hx19 hs19 hlo19 hhi19
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_20 (fun x21 hx21 hs21 hlo21 hhi21 => ?_) x20 hx20 hs20 hlo20 hhi20
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_21 (fun x22 hx22 hs22 hlo22 hhi22 => ?_) x21 hx21 hs21 hlo21 hhi21
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_22 (fun x23 hx23 hs23 hlo23 hhi23 => ?_) x22 hx22 hs22 hlo22 hhi22
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_23 (fun x24 hx24 hs24 hlo24 hhi24 => ?_) x23 hx23 hs23 hlo23 hhi23
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_24 (fun x25 hx25 hs25 hlo25 hhi25 => ?_) x24 hx24 hs24 hlo24 hhi24
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_25 (fun x26 hx26 hs26 hlo26 hhi26 => ?_) x25 hx25 hs25 hlo25 hhi25
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_26 (fun x27 hx27 hs27 hlo27 hhi27 => ?_) x26 hx26 hs26 hlo26 hhi26
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_27 (fun x28 hx28 hs28 hlo28 hhi28 => ?_) x27 hx27 hs27 hlo27 hhi27
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_28 (fun x29 hx29 hs29 hlo29 hhi29 => ?_) x28 hx28 hs28 hlo28 hhi28
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_29 (fun x30 hx30 hs30 hlo30 hhi30 => ?_) x29 hx29 hs29 hlo29 hhi29
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_30 (fun x31 hx31 hs31 hlo31 hhi31 => ?_) x30 hx30 hs30 hlo30 hhi30
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_31 (fun x32 hx32 hs32 hlo32 hhi32 => ?_) x31 hx31 hs31 hlo31 hhi31
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_32 (fun x33 hx33 hs33 hlo33 hhi33 => ?_) x32 hx32 hs32 hlo32 hhi32
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_33 (fun x34 hx34 hs34 hlo34 hhi34 => ?_) x33 hx33 hs33 hlo33 hhi33
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_34 (fun x35 hx35 hs35 hlo35 hhi35 => ?_) x34 hx34 hs34 hlo34 hhi34
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_35 (fun x36 hx36 hs36 hlo36 hhi36 => ?_) x35 hx35 hs35 hlo35 hhi35
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_36 (fun x37 hx37 hs37 hlo37 hhi37 => ?_) x36 hx36 hs36 hlo36 hhi36
  refine oddDropFuel_step (by decide) (by decide) oddChkM_9_m7_37 (fun x38 hx38 hs38 hlo38 hhi38 => ?_) x37 hx37 hs37 hlo37 hhi37
  exact checkOddTreeFuel_mem 8 38915 183 x38 (by decide) oddChkM_9_m7_38 (by decide) hx38 hs38 hlo38 (lt_of_lt_of_le hhi38 (by decide))

/-- **Record (`nine_x_plus_one_no_seven_cycle`)**:
There are **ZERO (`∅`)** positive `7`-cycles of `9x + 1` in all of `ℕ⁺`! -/
theorem nine_x_plus_one_no_seven_cycle (C : AxbMCycle 9 1 7) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := nine_seven_Kprime_le_28522 (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_9_m7_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 15751838) (Tcert := 91590) (by decide) (by decide) C i₀ hmin
    fp_ratio_9 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_9_m7_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

/-- **Record (`nine_x_minus_one_seven_cycles_complete`)**:
Every positive `7`-cycle of `9x - 1` satisfies `∀ i, C.t i = 1` (`7×{1}` only), hence ZERO primitive `7`-cycles! -/
theorem nine_x_minus_one_seven_cycles_complete (C : AxbMCycle 9 (-1) 7) :
    (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := nine_seven_Kprime_le_28522 (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_9_m7_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 36727786) (Tcert := 39281) (by decide) (by decide) C i₀ hmin
    fp_ratio_9 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
    exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
      (oddChkM_9_m7_range (C.t i₀) (C.ht_odd i₀) hndvd hge3 ht_lt)
  have hall := one_valley_propagates_all_one_minus (s := 3) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

/-- Unconditional ZERO-PNT non-existence of primitive `7`-cycles of `9x - 1`. -/
theorem nine_x_minus_one_no_primitive_seven_cycle (C : AxbMCycle 9 (-1) 7) :
    ¬ C.IsPrimitive :=
  (nine_x_minus_one_seven_cycles_complete C).2

end NineXOneSevenCycles

/-! ## §2B & §3. Route-C Multi-Modulus Jumps (`11+ m=7`, `15± m=6`, `43..49 m=4`) & `61..101 m=1..3` Census -/

section RouteCHigherCensus

private theorem eleven_m7_D :
    ∑ j ∈ Finset.range 7, (((2397895272798370544061943577965129299821706857 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((241061 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_eleven_m7 :
    checkFareyChain 7 241061 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2397895272798370544061943577965129299821706849 2397895272798370544061943577965129299821706857 (2 ^ 53 - 1) 49417
      [(224187, 201184781212347121, 58155443838949389, 6232792196884418, 1801680993867881, 372, 372),
       (57252, 57091, 16503, 1329892, 384425, 81, 95),
       (49418, 57091, 16503, 188072, 54365, 82, 71)] = true := rfl

private theorem eleven_m7_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 11 b 7) (i₀ : Fin 7) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 49417 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log11_45
    (by simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact eleven_m7_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 11) (m := 7) (Dnum := 241061) (E := 53)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log11_45 hD_bound
    [(224187, 201184781212347121, 58155443838949389, 6232792196884418, 1801680993867881, 372, 372),
       (57252, 57091, 16503, 1329892, 384425, 81, 95),
       (49418, 57091, 16503, 188072, 54365, 82, 71)] (2 ^ 53 - 1) 49417 fareyChk_eleven_m7 (by omega)

private theorem fpChkP_eleven_m7_0 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 1 1024 = true := rfl
private theorem fpChkP_eleven_m7_1 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 1025 1024 = true := rfl
private theorem fpChkP_eleven_m7_2 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 2049 1024 = true := rfl
private theorem fpChkP_eleven_m7_3 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 3073 1024 = true := rfl
private theorem fpChkP_eleven_m7_4 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 4097 1024 = true := rfl
private theorem fpChkP_eleven_m7_5 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 5121 1024 = true := rfl
private theorem fpChkP_eleven_m7_6 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 6145 1024 = true := rfl
private theorem fpChkP_eleven_m7_7 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 7169 1024 = true := rfl
private theorem fpChkP_eleven_m7_8 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 8193 1024 = true := rfl
private theorem fpChkP_eleven_m7_9 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 9217 1024 = true := rfl
private theorem fpChkP_eleven_m7_10 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 10241 1024 = true := rfl
private theorem fpChkP_eleven_m7_11 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 11265 1024 = true := rfl
private theorem fpChkP_eleven_m7_12 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 12289 1024 = true := rfl
private theorem fpChkP_eleven_m7_13 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 13313 1024 = true := rfl
private theorem fpChkP_eleven_m7_14 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 14337 1024 = true := rfl
private theorem fpChkP_eleven_m7_15 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 15361 1024 = true := rfl
private theorem fpChkP_eleven_m7_16 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 16385 1024 = true := rfl
private theorem fpChkP_eleven_m7_17 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 17409 1024 = true := rfl
private theorem fpChkP_eleven_m7_18 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 18433 1024 = true := rfl
private theorem fpChkP_eleven_m7_19 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 19457 1024 = true := rfl
private theorem fpChkP_eleven_m7_20 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 20481 1024 = true := rfl
private theorem fpChkP_eleven_m7_21 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 21505 1024 = true := rfl
private theorem fpChkP_eleven_m7_22 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 22529 1024 = true := rfl
private theorem fpChkP_eleven_m7_23 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 23553 1024 = true := rfl
private theorem fpChkP_eleven_m7_24 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 24577 1024 = true := rfl
private theorem fpChkP_eleven_m7_25 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 25601 1024 = true := rfl
private theorem fpChkP_eleven_m7_26 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 26625 1024 = true := rfl
private theorem fpChkP_eleven_m7_27 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 27649 1024 = true := rfl
private theorem fpChkP_eleven_m7_28 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 28673 1024 = true := rfl
private theorem fpChkP_eleven_m7_29 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 29697 1024 = true := rfl
private theorem fpChkP_eleven_m7_30 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 30721 1024 = true := rfl
private theorem fpChkP_eleven_m7_31 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 31745 1024 = true := rfl
private theorem fpChkP_eleven_m7_32 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 32769 1024 = true := rfl
private theorem fpChkP_eleven_m7_33 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 33793 1024 = true := rfl
private theorem fpChkP_eleven_m7_34 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 34817 1024 = true := rfl
private theorem fpChkP_eleven_m7_35 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 35841 1024 = true := rfl
private theorem fpChkP_eleven_m7_36 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 36865 1024 = true := rfl
private theorem fpChkP_eleven_m7_37 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 37889 1024 = true := rfl
private theorem fpChkP_eleven_m7_38 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 38913 1024 = true := rfl
private theorem fpChkP_eleven_m7_39 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 39937 1024 = true := rfl
private theorem fpChkP_eleven_m7_40 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 40961 1024 = true := rfl
private theorem fpChkP_eleven_m7_41 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 41985 1024 = true := rfl
private theorem fpChkP_eleven_m7_42 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 43009 1024 = true := rfl
private theorem fpChkP_eleven_m7_43 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 44033 1024 = true := rfl
private theorem fpChkP_eleven_m7_44 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 45057 1024 = true := rfl
private theorem fpChkP_eleven_m7_45 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 46081 1024 = true := rfl
private theorem fpChkP_eleven_m7_46 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 47105 1024 = true := rfl
private theorem fpChkP_eleven_m7_47 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 10 48129 1024 = true := rfl
private theorem fpChkP_eleven_m7_48 : checkFPPlusTree 7 3459431618637 3459431618638 55128044 9 49153 265 = true := rfl
private theorem fpChkP_eleven_m7_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 49417) :
    fpGapOkPlus 7 3459431618637 3459431618638 55128044 k := by
  refine fpPlus_step (by decide) fpChkP_eleven_m7_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_eleven_m7_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_eleven_m7_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_eleven_m7_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_eleven_m7_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_eleven_m7_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_eleven_m7_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_eleven_m7_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpPlus_step (by decide) fpChkP_eleven_m7_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpPlus_step (by decide) fpChkP_eleven_m7_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpPlus_step (by decide) fpChkP_eleven_m7_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  refine fpPlus_step (by decide) fpChkP_eleven_m7_11 (fun k12 hlo12 hhi12 => ?_) k11 hlo11 hhi11
  refine fpPlus_step (by decide) fpChkP_eleven_m7_12 (fun k13 hlo13 hhi13 => ?_) k12 hlo12 hhi12
  refine fpPlus_step (by decide) fpChkP_eleven_m7_13 (fun k14 hlo14 hhi14 => ?_) k13 hlo13 hhi13
  refine fpPlus_step (by decide) fpChkP_eleven_m7_14 (fun k15 hlo15 hhi15 => ?_) k14 hlo14 hhi14
  refine fpPlus_step (by decide) fpChkP_eleven_m7_15 (fun k16 hlo16 hhi16 => ?_) k15 hlo15 hhi15
  refine fpPlus_step (by decide) fpChkP_eleven_m7_16 (fun k17 hlo17 hhi17 => ?_) k16 hlo16 hhi16
  refine fpPlus_step (by decide) fpChkP_eleven_m7_17 (fun k18 hlo18 hhi18 => ?_) k17 hlo17 hhi17
  refine fpPlus_step (by decide) fpChkP_eleven_m7_18 (fun k19 hlo19 hhi19 => ?_) k18 hlo18 hhi18
  refine fpPlus_step (by decide) fpChkP_eleven_m7_19 (fun k20 hlo20 hhi20 => ?_) k19 hlo19 hhi19
  refine fpPlus_step (by decide) fpChkP_eleven_m7_20 (fun k21 hlo21 hhi21 => ?_) k20 hlo20 hhi20
  refine fpPlus_step (by decide) fpChkP_eleven_m7_21 (fun k22 hlo22 hhi22 => ?_) k21 hlo21 hhi21
  refine fpPlus_step (by decide) fpChkP_eleven_m7_22 (fun k23 hlo23 hhi23 => ?_) k22 hlo22 hhi22
  refine fpPlus_step (by decide) fpChkP_eleven_m7_23 (fun k24 hlo24 hhi24 => ?_) k23 hlo23 hhi23
  refine fpPlus_step (by decide) fpChkP_eleven_m7_24 (fun k25 hlo25 hhi25 => ?_) k24 hlo24 hhi24
  refine fpPlus_step (by decide) fpChkP_eleven_m7_25 (fun k26 hlo26 hhi26 => ?_) k25 hlo25 hhi25
  refine fpPlus_step (by decide) fpChkP_eleven_m7_26 (fun k27 hlo27 hhi27 => ?_) k26 hlo26 hhi26
  refine fpPlus_step (by decide) fpChkP_eleven_m7_27 (fun k28 hlo28 hhi28 => ?_) k27 hlo27 hhi27
  refine fpPlus_step (by decide) fpChkP_eleven_m7_28 (fun k29 hlo29 hhi29 => ?_) k28 hlo28 hhi28
  refine fpPlus_step (by decide) fpChkP_eleven_m7_29 (fun k30 hlo30 hhi30 => ?_) k29 hlo29 hhi29
  refine fpPlus_step (by decide) fpChkP_eleven_m7_30 (fun k31 hlo31 hhi31 => ?_) k30 hlo30 hhi30
  refine fpPlus_step (by decide) fpChkP_eleven_m7_31 (fun k32 hlo32 hhi32 => ?_) k31 hlo31 hhi31
  refine fpPlus_step (by decide) fpChkP_eleven_m7_32 (fun k33 hlo33 hhi33 => ?_) k32 hlo32 hhi32
  refine fpPlus_step (by decide) fpChkP_eleven_m7_33 (fun k34 hlo34 hhi34 => ?_) k33 hlo33 hhi33
  refine fpPlus_step (by decide) fpChkP_eleven_m7_34 (fun k35 hlo35 hhi35 => ?_) k34 hlo34 hhi34
  refine fpPlus_step (by decide) fpChkP_eleven_m7_35 (fun k36 hlo36 hhi36 => ?_) k35 hlo35 hhi35
  refine fpPlus_step (by decide) fpChkP_eleven_m7_36 (fun k37 hlo37 hhi37 => ?_) k36 hlo36 hhi36
  refine fpPlus_step (by decide) fpChkP_eleven_m7_37 (fun k38 hlo38 hhi38 => ?_) k37 hlo37 hhi37
  refine fpPlus_step (by decide) fpChkP_eleven_m7_38 (fun k39 hlo39 hhi39 => ?_) k38 hlo38 hhi38
  refine fpPlus_step (by decide) fpChkP_eleven_m7_39 (fun k40 hlo40 hhi40 => ?_) k39 hlo39 hhi39
  refine fpPlus_step (by decide) fpChkP_eleven_m7_40 (fun k41 hlo41 hhi41 => ?_) k40 hlo40 hhi40
  refine fpPlus_step (by decide) fpChkP_eleven_m7_41 (fun k42 hlo42 hhi42 => ?_) k41 hlo41 hhi41
  refine fpPlus_step (by decide) fpChkP_eleven_m7_42 (fun k43 hlo43 hhi43 => ?_) k42 hlo42 hhi42
  refine fpPlus_step (by decide) fpChkP_eleven_m7_43 (fun k44 hlo44 hhi44 => ?_) k43 hlo43 hhi43
  refine fpPlus_step (by decide) fpChkP_eleven_m7_44 (fun k45 hlo45 hhi45 => ?_) k44 hlo44 hhi44
  refine fpPlus_step (by decide) fpChkP_eleven_m7_45 (fun k46 hlo46 hhi46 => ?_) k45 hlo45 hhi45
  refine fpPlus_step (by decide) fpChkP_eleven_m7_46 (fun k47 hlo47 hhi47 => ?_) k46 hlo46 hhi46
  refine fpPlus_step (by decide) fpChkP_eleven_m7_47 (fun k48 hlo48 hhi48 => ?_) k47 hlo47 hhi47
  exact checkFPPlusTree_mem_local 9 49153 265 k48 (by decide) fpChkP_eleven_m7_48 hlo48 (Nat.lt_of_le_of_lt hhi48 (by decide))

private theorem oddChkP_eleven_m7_0 : checkOddTreeFuel 11 true false 7 34 9 1 512 = true := rfl
private theorem oddChkP_eleven_m7_1 : checkOddTreeFuel 11 true false 7 34 9 1025 512 = true := rfl
private theorem oddChkP_eleven_m7_2 : checkOddTreeFuel 11 true false 7 34 9 2049 512 = true := rfl
private theorem oddChkP_eleven_m7_3 : checkOddTreeFuel 11 true false 7 34 9 3073 512 = true := rfl
private theorem oddChkP_eleven_m7_4 : checkOddTreeFuel 11 true false 7 34 9 4097 512 = true := rfl
private theorem oddChkP_eleven_m7_5 : checkOddTreeFuel 11 true false 7 34 9 5121 512 = true := rfl
private theorem oddChkP_eleven_m7_6 : checkOddTreeFuel 11 true false 7 34 9 6145 512 = true := rfl
private theorem oddChkP_eleven_m7_7 : checkOddTreeFuel 11 true false 7 34 9 7169 512 = true := rfl
private theorem oddChkP_eleven_m7_8 : checkOddTreeFuel 11 true false 7 34 9 8193 512 = true := rfl
private theorem oddChkP_eleven_m7_9 : checkOddTreeFuel 11 true false 7 34 9 9217 512 = true := rfl
private theorem oddChkP_eleven_m7_10 : checkOddTreeFuel 11 true false 7 34 9 10241 512 = true := rfl
private theorem oddChkP_eleven_m7_11 : checkOddTreeFuel 11 true false 7 34 9 11265 512 = true := rfl
private theorem oddChkP_eleven_m7_12 : checkOddTreeFuel 11 true false 7 34 9 12289 512 = true := rfl
private theorem oddChkP_eleven_m7_13 : checkOddTreeFuel 11 true false 7 34 9 13313 512 = true := rfl
private theorem oddChkP_eleven_m7_14 : checkOddTreeFuel 11 true false 7 34 9 14337 512 = true := rfl
private theorem oddChkP_eleven_m7_15 : checkOddTreeFuel 11 true false 7 34 9 15361 512 = true := rfl
private theorem oddChkP_eleven_m7_16 : checkOddTreeFuel 11 true false 7 34 9 16385 512 = true := rfl
private theorem oddChkP_eleven_m7_17 : checkOddTreeFuel 11 true false 7 34 9 17409 512 = true := rfl
private theorem oddChkP_eleven_m7_18 : checkOddTreeFuel 11 true false 7 34 9 18433 512 = true := rfl
private theorem oddChkP_eleven_m7_19 : checkOddTreeFuel 11 true false 7 34 9 19457 449 = true := rfl
private theorem oddChkP_eleven_m7_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 20355) :
    syrFuelUnif 11 true x 34 x (7 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  refine oddDropFuel_step (by decide) (by decide) oddChkP_eleven_m7_18 (fun x19 hx19 hs19 hlo19 hhi19 => ?_) x18 hx18 hs18 hlo18 hhi18
  exact checkOddTreeFuel_mem 9 19457 449 x19 (by decide) oddChkP_eleven_m7_19 (by decide) hx19 hs19 hlo19 (lt_of_lt_of_le hhi19 (by decide))

/-- **`11x + 1, m = 7`: EMPTY (`False`)** -/
theorem eleven_plus_m7_empty (C : AxbMCycle 11 1 7) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eleven_m7_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eleven_m7_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 55128044) (Tcert := 20355) (by decide) (by decide) C i₀ hmin
    fp_ratio_11 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_eleven_m7_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fifteen_m6_D :
    ∑ j ∈ Finset.range 6, (((2708050201102210065996004570148713344173091915 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((122303 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_fifteen_m6 :
    checkFareyChain 6 122303 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2708050201102210065996004570148713344173091905 2708050201102210065996004570148713344173091915 (2 ^ 52 - 1) 20179
      [(109767, 14489045142902591, 3708587376157598, 3831796227755513, 980778993930003, 354, 359),
       (28742, 187730, 48051, 359641, 92053, 83, 94),
       (22015, 15819, 4049, 140273, 35904, 65, 72),
       (20180, 15819, 4049, 92816, 23757, 66, 66)] = true := rfl

private theorem fifteen_m6_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 15 b 6) (i₀ : Fin 6) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 20179 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log15_45
    (by simp only [show (6 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact fifteen_m6_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 15) (m := 6) (Dnum := 122303) (E := 52)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log15_45 hD_bound
    [(109767, 14489045142902591, 3708587376157598, 3831796227755513, 980778993930003, 354, 359),
       (28742, 187730, 48051, 359641, 92053, 83, 94),
       (22015, 15819, 4049, 140273, 35904, 65, 72),
       (20180, 15819, 4049, 92816, 23757, 66, 66)] (2 ^ 52 - 1) 20179 fareyChk_fifteen_m6 (by omega)

private theorem fpChkP_fifteen_m6_0 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 1 1024 = true := rfl
private theorem fpChkP_fifteen_m6_1 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 1025 1024 = true := rfl
private theorem fpChkP_fifteen_m6_2 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 2049 1024 = true := rfl
private theorem fpChkP_fifteen_m6_3 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 3073 1024 = true := rfl
private theorem fpChkP_fifteen_m6_4 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 4097 1024 = true := rfl
private theorem fpChkP_fifteen_m6_5 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 5121 1024 = true := rfl
private theorem fpChkP_fifteen_m6_6 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 6145 1024 = true := rfl
private theorem fpChkP_fifteen_m6_7 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 7169 1024 = true := rfl
private theorem fpChkP_fifteen_m6_8 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 8193 1024 = true := rfl
private theorem fpChkP_fifteen_m6_9 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 9217 1024 = true := rfl
private theorem fpChkP_fifteen_m6_10 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 10241 1024 = true := rfl
private theorem fpChkP_fifteen_m6_11 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 11265 1024 = true := rfl
private theorem fpChkP_fifteen_m6_12 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 12289 1024 = true := rfl
private theorem fpChkP_fifteen_m6_13 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 13313 1024 = true := rfl
private theorem fpChkP_fifteen_m6_14 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 14337 1024 = true := rfl
private theorem fpChkP_fifteen_m6_15 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 15361 1024 = true := rfl
private theorem fpChkP_fifteen_m6_16 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 16385 1024 = true := rfl
private theorem fpChkP_fifteen_m6_17 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 17409 1024 = true := rfl
private theorem fpChkP_fifteen_m6_18 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 18433 1024 = true := rfl
private theorem fpChkP_fifteen_m6_19 : checkFPPlusTree 6 3906890595608 3906890595609 141737828 10 19457 723 = true := rfl
private theorem fpChkP_fifteen_m6_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 20179) :
    fpGapOkPlus 6 3906890595608 3906890595609 141737828 k := by
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_11 (fun k12 hlo12 hhi12 => ?_) k11 hlo11 hhi11
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_12 (fun k13 hlo13 hhi13 => ?_) k12 hlo12 hhi12
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_13 (fun k14 hlo14 hhi14 => ?_) k13 hlo13 hhi13
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_14 (fun k15 hlo15 hhi15 => ?_) k14 hlo14 hhi14
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_15 (fun k16 hlo16 hhi16 => ?_) k15 hlo15 hhi15
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_16 (fun k17 hlo17 hhi17 => ?_) k16 hlo16 hhi16
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_17 (fun k18 hlo18 hhi18 => ?_) k17 hlo17 hhi17
  refine fpPlus_step (by decide) fpChkP_fifteen_m6_18 (fun k19 hlo19 hhi19 => ?_) k18 hlo18 hhi18
  exact checkFPPlusTree_mem_local 10 19457 723 k19 (by decide) fpChkP_fifteen_m6_19 hlo19 (Nat.lt_of_le_of_lt hhi19 (by decide))

private theorem oddChkP_fifteen_m6_0 : checkOddTreeFuel 15 true true 6 30 9 3 512 = true := rfl
private theorem oddChkP_fifteen_m6_1 : checkOddTreeFuel 15 true true 6 30 9 1027 512 = true := rfl
private theorem oddChkP_fifteen_m6_2 : checkOddTreeFuel 15 true true 6 30 9 2051 512 = true := rfl
private theorem oddChkP_fifteen_m6_3 : checkOddTreeFuel 15 true true 6 30 9 3075 512 = true := rfl
private theorem oddChkP_fifteen_m6_4 : checkOddTreeFuel 15 true true 6 30 9 4099 300 = true := rfl
private theorem oddChkP_fifteen_m6_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 3 ≤ x) (hhi : x < 4698) :
    syrFuelUnif 15 true x 30 x (6 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_fifteen_m6_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkP_fifteen_m6_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkP_fifteen_m6_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkP_fifteen_m6_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  exact checkOddTreeFuel_mem 9 4099 300 x4 (by decide) oddChkP_fifteen_m6_4 (by decide) hx4 hs4 hlo4 (lt_of_lt_of_le hhi4 (by decide))

/-- **`15x + 1, m = 6`: ONLY `6×{1}`** -/
theorem fifteen_plus_m6_only_one (C : AxbMCycle 15 1 6) : (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifteen_m6_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifteen_m6_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 141737828) (Tcert := 4698) (by decide) (by decide) C i₀ hmin
    fp_ratio_15 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
    exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
      (oddChkP_fifteen_m6_range (C.t i₀) (C.ht_odd i₀) hndvd hge3 ht_lt)
  have hall := one_valley_propagates_all_one_plus (s := 4) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

private theorem fpChkM_fifteen_m6_0 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 1 1024 = true := rfl
private theorem fpChkM_fifteen_m6_1 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 1025 1024 = true := rfl
private theorem fpChkM_fifteen_m6_2 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 2049 1024 = true := rfl
private theorem fpChkM_fifteen_m6_3 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 3073 1024 = true := rfl
private theorem fpChkM_fifteen_m6_4 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 4097 1024 = true := rfl
private theorem fpChkM_fifteen_m6_5 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 5121 1024 = true := rfl
private theorem fpChkM_fifteen_m6_6 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 6145 1024 = true := rfl
private theorem fpChkM_fifteen_m6_7 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 7169 1024 = true := rfl
private theorem fpChkM_fifteen_m6_8 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 8193 1024 = true := rfl
private theorem fpChkM_fifteen_m6_9 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 9217 1024 = true := rfl
private theorem fpChkM_fifteen_m6_10 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 10241 1024 = true := rfl
private theorem fpChkM_fifteen_m6_11 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 11265 1024 = true := rfl
private theorem fpChkM_fifteen_m6_12 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 12289 1024 = true := rfl
private theorem fpChkM_fifteen_m6_13 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 13313 1024 = true := rfl
private theorem fpChkM_fifteen_m6_14 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 14337 1024 = true := rfl
private theorem fpChkM_fifteen_m6_15 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 15361 1024 = true := rfl
private theorem fpChkM_fifteen_m6_16 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 16385 1024 = true := rfl
private theorem fpChkM_fifteen_m6_17 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 17409 1024 = true := rfl
private theorem fpChkM_fifteen_m6_18 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 18433 1024 = true := rfl
private theorem fpChkM_fifteen_m6_19 : checkFPMinusTree 6 3906890595608 3906890595609 21616792 10 19457 723 = true := rfl
private theorem fpChkM_fifteen_m6_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 20179) :
    fpGapOkMinus 6 3906890595608 3906890595609 21616792 k := by
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_11 (fun k12 hlo12 hhi12 => ?_) k11 hlo11 hhi11
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_12 (fun k13 hlo13 hhi13 => ?_) k12 hlo12 hhi12
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_13 (fun k14 hlo14 hhi14 => ?_) k13 hlo13 hhi13
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_14 (fun k15 hlo15 hhi15 => ?_) k14 hlo14 hhi14
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_15 (fun k16 hlo16 hhi16 => ?_) k15 hlo15 hhi15
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_16 (fun k17 hlo17 hhi17 => ?_) k16 hlo16 hhi16
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_17 (fun k18 hlo18 hhi18 => ?_) k17 hlo17 hhi17
  refine fpMinus_step (by decide) fpChkM_fifteen_m6_18 (fun k19 hlo19 hhi19 => ?_) k18 hlo18 hhi18
  exact checkFPMinusTree_mem_local 10 19457 723 k19 (by decide) fpChkM_fifteen_m6_19 hlo19 (Nat.lt_of_le_of_lt hhi19 (by decide))

private theorem oddChkM_fifteen_m6_0 : checkOddTreeFuel 15 false true 6 29 9 1 512 = true := rfl
private theorem oddChkM_fifteen_m6_1 : checkOddTreeFuel 15 false true 6 29 9 1025 512 = true := rfl
private theorem oddChkM_fifteen_m6_2 : checkOddTreeFuel 15 false true 6 29 9 2049 512 = true := rfl
private theorem oddChkM_fifteen_m6_3 : checkOddTreeFuel 15 false true 6 29 9 3073 512 = true := rfl
private theorem oddChkM_fifteen_m6_4 : checkOddTreeFuel 15 false true 6 29 9 4097 512 = true := rfl
private theorem oddChkM_fifteen_m6_5 : checkOddTreeFuel 15 false true 6 29 9 5121 512 = true := rfl
private theorem oddChkM_fifteen_m6_6 : checkOddTreeFuel 15 false true 6 29 9 6145 512 = true := rfl
private theorem oddChkM_fifteen_m6_7 : checkOddTreeFuel 15 false true 6 29 9 7169 512 = true := rfl
private theorem oddChkM_fifteen_m6_8 : checkOddTreeFuel 15 false true 6 29 9 8193 512 = true := rfl
private theorem oddChkM_fifteen_m6_9 : checkOddTreeFuel 15 false true 6 29 9 9217 512 = true := rfl
private theorem oddChkM_fifteen_m6_10 : checkOddTreeFuel 15 false true 6 29 9 10241 512 = true := rfl
private theorem oddChkM_fifteen_m6_11 : checkOddTreeFuel 15 false true 6 29 9 11265 512 = true := rfl
private theorem oddChkM_fifteen_m6_12 : checkOddTreeFuel 15 false true 6 29 9 12289 512 = true := rfl
private theorem oddChkM_fifteen_m6_13 : checkOddTreeFuel 15 false true 6 29 9 13313 512 = true := rfl
private theorem oddChkM_fifteen_m6_14 : checkOddTreeFuel 15 false true 6 29 9 14337 512 = true := rfl
private theorem oddChkM_fifteen_m6_15 : checkOddTreeFuel 15 false true 6 29 9 15361 512 = true := rfl
private theorem oddChkM_fifteen_m6_16 : checkOddTreeFuel 15 false true 6 29 9 16385 512 = true := rfl
private theorem oddChkM_fifteen_m6_17 : checkOddTreeFuel 15 false true 6 29 9 17409 512 = true := rfl
private theorem oddChkM_fifteen_m6_18 : checkOddTreeFuel 15 false true 6 29 9 18433 512 = true := rfl
private theorem oddChkM_fifteen_m6_19 : checkOddTreeFuel 15 false true 6 29 9 19457 512 = true := rfl
private theorem oddChkM_fifteen_m6_20 : checkOddTreeFuel 15 false true 6 29 9 20481 512 = true := rfl
private theorem oddChkM_fifteen_m6_21 : checkOddTreeFuel 15 false true 6 29 9 21505 512 = true := rfl
private theorem oddChkM_fifteen_m6_22 : checkOddTreeFuel 15 false true 6 29 9 22529 512 = true := rfl
private theorem oddChkM_fifteen_m6_23 : checkOddTreeFuel 15 false true 6 29 9 23553 512 = true := rfl
private theorem oddChkM_fifteen_m6_24 : checkOddTreeFuel 15 false true 6 29 9 24577 512 = true := rfl
private theorem oddChkM_fifteen_m6_25 : checkOddTreeFuel 15 false true 6 29 9 25601 512 = true := rfl
private theorem oddChkM_fifteen_m6_26 : checkOddTreeFuel 15 false true 6 29 9 26625 512 = true := rfl
private theorem oddChkM_fifteen_m6_27 : checkOddTreeFuel 15 false true 6 29 9 27649 512 = true := rfl
private theorem oddChkM_fifteen_m6_28 : checkOddTreeFuel 15 false true 6 29 9 28673 512 = true := rfl
private theorem oddChkM_fifteen_m6_29 : checkOddTreeFuel 15 false true 6 29 9 29697 512 = true := rfl
private theorem oddChkM_fifteen_m6_30 : checkOddTreeFuel 15 false true 6 29 6 30721 41 = true := rfl
private theorem oddChkM_fifteen_m6_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 30803) :
    syrFuelUnif 15 false x 29 x (6 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_18 (fun x19 hx19 hs19 hlo19 hhi19 => ?_) x18 hx18 hs18 hlo18 hhi18
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_19 (fun x20 hx20 hs20 hlo20 hhi20 => ?_) x19 hx19 hs19 hlo19 hhi19
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_20 (fun x21 hx21 hs21 hlo21 hhi21 => ?_) x20 hx20 hs20 hlo20 hhi20
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_21 (fun x22 hx22 hs22 hlo22 hhi22 => ?_) x21 hx21 hs21 hlo21 hhi21
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_22 (fun x23 hx23 hs23 hlo23 hhi23 => ?_) x22 hx22 hs22 hlo22 hhi22
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_23 (fun x24 hx24 hs24 hlo24 hhi24 => ?_) x23 hx23 hs23 hlo23 hhi23
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_24 (fun x25 hx25 hs25 hlo25 hhi25 => ?_) x24 hx24 hs24 hlo24 hhi24
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_25 (fun x26 hx26 hs26 hlo26 hhi26 => ?_) x25 hx25 hs25 hlo25 hhi25
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_26 (fun x27 hx27 hs27 hlo27 hhi27 => ?_) x26 hx26 hs26 hlo26 hhi26
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_27 (fun x28 hx28 hs28 hlo28 hhi28 => ?_) x27 hx27 hs27 hlo27 hhi27
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_28 (fun x29 hx29 hs29 hlo29 hhi29 => ?_) x28 hx28 hs28 hlo28 hhi28
  refine oddDropFuel_step (by decide) (by decide) oddChkM_fifteen_m6_29 (fun x30 hx30 hs30 hlo30 hhi30 => ?_) x29 hx29 hs29 hlo29 hhi29
  exact checkOddTreeFuel_mem 6 30721 41 x30 (by decide) oddChkM_fifteen_m6_30 (by decide) hx30 hs30 hlo30 (lt_of_lt_of_le hhi30 (by decide))

/-- **`15x - 1, m = 6`: EMPTY (`False`)** -/
theorem fifteen_minus_m6_empty (C : AxbMCycle 15 (-1) 6) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifteen_m6_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifteen_m6_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 21616792) (Tcert := 30803) (by decide) (by decide) C i₀ hmin
    fp_ratio_15 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_fifteen_m6_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem forty_three_m4_D :
    ∑ j ∈ Finset.range 4, (((3761200115693562423472842513345847035559136190 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((19565 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_forty_three_m4 :
    checkFareyChain 4 19565 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3761200115693562423472842513345847035559136178 3761200115693562423472842513345847035559136190 (2 ^ 58 - 1) 3032
      [(20642, 975959603539101567, 179858456536494923, 1488497139737880803, 274313401027480704, 422, 416),
       (3571, 113588, 20933, 5041, 929, 73, 61),
       (3033, 17809, 3282, 5041, 929, 51, 62)] = true := rfl

private theorem forty_three_m4_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 43 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3032 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log43_45
    (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact forty_three_m4_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 43) (m := 4) (Dnum := 19565) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log43_45 hD_bound
    [(20642, 975959603539101567, 179858456536494923, 1488497139737880803, 274313401027480704, 422, 416),
       (3571, 113588, 20933, 5041, 929, 73, 61),
       (3033, 17809, 3282, 5041, 929, 51, 62)] (2 ^ 58 - 1) 3032 fareyChk_forty_three_m4 (by omega)

private theorem fpChkP_forty_three_m4_0 : checkFPPlusTree 4 5426264754702 5426264754703 42880913 10 1 1024 = true := rfl
private theorem fpChkP_forty_three_m4_1 : checkFPPlusTree 4 5426264754702 5426264754703 42880913 10 1025 1024 = true := rfl
private theorem fpChkP_forty_three_m4_2 : checkFPPlusTree 4 5426264754702 5426264754703 42880913 10 2049 984 = true := rfl
private theorem fpChkP_forty_three_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3032) :
    fpGapOkPlus 4 5426264754702 5426264754703 42880913 k := by
  refine fpPlus_step (by decide) fpChkP_forty_three_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_forty_three_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  exact checkFPPlusTree_mem_local 10 2049 984 k2 (by decide) fpChkP_forty_three_m4_2 hlo2 (Nat.lt_of_le_of_lt hhi2 (by decide))

private theorem oddChkP_forty_three_m4_0 : checkOddTreeFuel 43 true false 4 23 9 1 512 = true := rfl
private theorem oddChkP_forty_three_m4_1 : checkOddTreeFuel 43 true false 4 23 9 1025 512 = true := rfl
private theorem oddChkP_forty_three_m4_2 : checkOddTreeFuel 43 true false 4 23 9 2049 512 = true := rfl
private theorem oddChkP_forty_three_m4_3 : checkOddTreeFuel 43 true false 4 23 7 3073 105 = true := rfl
private theorem oddChkP_forty_three_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3283) :
    syrFuelUnif 43 true x 23 x (4 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_three_m4_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_three_m4_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_three_m4_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  exact checkOddTreeFuel_mem 7 3073 105 x3 (by decide) oddChkP_forty_three_m4_3 (by decide) hx3 hs3 hlo3 (lt_of_lt_of_le hhi3 (by decide))

/-- **`43x + 1, m = 4`: EMPTY (`False`)** -/
theorem forty_three_plus_m4_empty (C : AxbMCycle 43 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := forty_three_m4_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_forty_three_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 42880913) (Tcert := 3283) (by decide) (by decide) C i₀ hmin
    fp_ratio_43 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_forty_three_m4_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_forty_three_m4_0 : checkFPMinusTree 4 5426264754702 5426264754703 967813806 10 1 1024 = true := rfl
private theorem fpChkM_forty_three_m4_1 : checkFPMinusTree 4 5426264754702 5426264754703 967813806 10 1025 1024 = true := rfl
private theorem fpChkM_forty_three_m4_2 : checkFPMinusTree 4 5426264754702 5426264754703 967813806 10 2049 984 = true := rfl
private theorem fpChkM_forty_three_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3032) :
    fpGapOkMinus 4 5426264754702 5426264754703 967813806 k := by
  refine fpMinus_step (by decide) fpChkM_forty_three_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_forty_three_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  exact checkFPMinusTree_mem_local 10 2049 984 k2 (by decide) fpChkM_forty_three_m4_2 hlo2 (Nat.lt_of_le_of_lt hhi2 (by decide))

private theorem oddChkM_forty_three_m4_0 : checkOddTreeFuel 43 false false 4 25 7 1 73 = true := rfl
private theorem oddChkM_forty_three_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 146) :
    syrFuelUnif 43 false x 25 x (4 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 73 x (by decide) oddChkM_forty_three_m4_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`43x - 1, m = 4`: EMPTY (`False`)** -/
theorem forty_three_minus_m4_empty (C : AxbMCycle 43 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := forty_three_m4_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_forty_three_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 967813806) (Tcert := 146) (by decide) (by decide) C i₀ hmin
    fp_ratio_43 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_forty_three_m4_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem forty_five_m4_D :
    ∑ j ∈ Finset.range 4, (((3806662489770319757391249807071239048820582473 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((20229 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_forty_five_m4 :
    checkFareyChain 4 20229 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3806662489770319757391249807071239048820582462 3806662489770319757391249807071239048820582473 (2 ^ 58 - 1) 2882
      [(21342, 778785937556395025, 141807496285156401, 1490097995872091951, 271328815562811934, 422, 414),
       (4198, 104823, 19087, 84937, 15466, 77, 83),
       (3389, 19886, 3621, 5393, 982, 67, 51),
       (2883, 14493, 2639, 5393, 982, 57, 52)] = true := rfl

private theorem forty_five_m4_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 45 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2882 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log45_45
    (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact forty_five_m4_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 45) (m := 4) (Dnum := 20229) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log45_45 hD_bound
    [(21342, 778785937556395025, 141807496285156401, 1490097995872091951, 271328815562811934, 422, 414),
       (4198, 104823, 19087, 84937, 15466, 77, 83),
       (3389, 19886, 3621, 5393, 982, 67, 51),
       (2883, 14493, 2639, 5393, 982, 57, 52)] (2 ^ 58 - 1) 2882 fareyChk_forty_five_m4 (by omega)

private theorem fpChkP_forty_five_m4_0 : checkFPPlusTree 4 5491853096329 5491853096330 259403940 10 1 1024 = true := rfl
private theorem fpChkP_forty_five_m4_1 : checkFPPlusTree 4 5491853096329 5491853096330 259403940 10 1025 1024 = true := rfl
private theorem fpChkP_forty_five_m4_2 : checkFPPlusTree 4 5491853096329 5491853096330 259403940 10 2049 834 = true := rfl
private theorem fpChkP_forty_five_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2882) :
    fpGapOkPlus 4 5491853096329 5491853096330 259403940 k := by
  refine fpPlus_step (by decide) fpChkP_forty_five_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_forty_five_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  exact checkFPPlusTree_mem_local 10 2049 834 k2 (by decide) fpChkP_forty_five_m4_2 hlo2 (Nat.lt_of_le_of_lt hhi2 (by decide))

private theorem oddChkP_forty_five_m4_0 : checkOddTreeFuel 45 true true 4 17 9 1 259 = true := rfl
private theorem oddChkP_forty_five_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 518) :
    syrFuelUnif 45 true x 17 x (4 - 1) = true := by
  exact checkOddTreeFuel_mem 9 1 259 x (by decide) oddChkP_forty_five_m4_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`45x + 1, m = 4`: EMPTY (`False`)** -/
theorem forty_five_plus_m4_empty (C : AxbMCycle 45 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := forty_five_m4_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_forty_five_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 259403940) (Tcert := 518) (by decide) (by decide) C i₀ hmin
    fp_ratio_45 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_forty_five_m4_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_forty_five_m4_0 : checkFPMinusTree 4 5491853096329 5491853096330 321212231 10 1 1024 = true := rfl
private theorem fpChkM_forty_five_m4_1 : checkFPMinusTree 4 5491853096329 5491853096330 321212231 10 1025 1024 = true := rfl
private theorem fpChkM_forty_five_m4_2 : checkFPMinusTree 4 5491853096329 5491853096330 321212231 10 2049 834 = true := rfl
private theorem fpChkM_forty_five_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2882) :
    fpGapOkMinus 4 5491853096329 5491853096330 321212231 k := by
  refine fpMinus_step (by decide) fpChkM_forty_five_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_forty_five_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  exact checkFPMinusTree_mem_local 10 2049 834 k2 (by decide) fpChkM_forty_five_m4_2 hlo2 (Nat.lt_of_le_of_lt hhi2 (by decide))

private theorem oddChkM_forty_five_m4_0 : checkOddTreeFuel 45 false true 4 17 8 1 209 = true := rfl
private theorem oddChkM_forty_five_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 418) :
    syrFuelUnif 45 false x 17 x (4 - 1) = true := by
  exact checkOddTreeFuel_mem 8 1 209 x (by decide) oddChkM_forty_five_m4_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`45x - 1, m = 4`: EMPTY (`False`)** -/
theorem forty_five_minus_m4_empty (C : AxbMCycle 45 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := forty_five_m4_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_forty_five_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 321212231) (Tcert := 418) (by decide) (by decide) C i₀ hmin
    fp_ratio_45 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_forty_five_m4_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem forty_seven_m4_D :
    ∑ j ∈ Finset.range 4, (((3850147601710058586820950669772173708896050506 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((20879 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_forty_seven_m4 :
    checkFareyChain 4 20879 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3850147601710058586820950669772173708896050498 3850147601710058586820950669772173708896050506 (2 ^ 58 - 1) 2975
      [(21767, 1099807810185824467, 197999859135145980, 765978811923627272, 137900181701527877, 417, 413),
       (4522, 72143, 12988, 52352, 9425, 86, 70),
       (3393, 19791, 3563, 12770, 2299, 65, 57),
       (2976, 7021, 1264, 12770, 2299, 52, 57)] = true := rfl

private theorem forty_seven_m4_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 47 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2975 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log47_45
    (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact forty_seven_m4_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 47) (m := 4) (Dnum := 20879) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log47_45 hD_bound
    [(21767, 1099807810185824467, 197999859135145980, 765978811923627272, 137900181701527877, 417, 413),
       (4522, 72143, 12988, 52352, 9425, 86, 70),
       (3393, 19791, 3563, 12770, 2299, 65, 57),
       (2976, 7021, 1264, 12770, 2299, 52, 57)] (2 ^ 58 - 1) 2975 fareyChk_forty_seven_m4 (by omega)

private theorem fpChkP_forty_seven_m4_0 : checkFPPlusTree 4 5554588851677 5554588851678 229992278 10 1 1024 = true := rfl
private theorem fpChkP_forty_seven_m4_1 : checkFPPlusTree 4 5554588851677 5554588851678 229992278 10 1025 1024 = true := rfl
private theorem fpChkP_forty_seven_m4_2 : checkFPPlusTree 4 5554588851677 5554588851678 229992278 10 2049 927 = true := rfl
private theorem fpChkP_forty_seven_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2975) :
    fpGapOkPlus 4 5554588851677 5554588851678 229992278 k := by
  refine fpPlus_step (by decide) fpChkP_forty_seven_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_forty_seven_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  exact checkFPPlusTree_mem_local 10 2049 927 k2 (by decide) fpChkP_forty_seven_m4_2 hlo2 (Nat.lt_of_le_of_lt hhi2 (by decide))

private theorem oddChkP_forty_seven_m4_0 : checkOddTreeFuel 47 true false 4 22 9 1 279 = true := rfl
private theorem oddChkP_forty_seven_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 558) :
    syrFuelUnif 47 true x 22 x (4 - 1) = true := by
  exact checkOddTreeFuel_mem 9 1 279 x (by decide) oddChkP_forty_seven_m4_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`47x + 1, m = 4`: EMPTY (`False`)** -/
theorem forty_seven_plus_m4_empty (C : AxbMCycle 47 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := forty_seven_m4_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_forty_seven_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 229992278) (Tcert := 558) (by decide) (by decide) C i₀ hmin
    fp_ratio_47 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_forty_seven_m4_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_forty_seven_m4_0 : checkFPMinusTree 4 5554588851677 5554588851678 308519728 10 1 1024 = true := rfl
private theorem fpChkM_forty_seven_m4_1 : checkFPMinusTree 4 5554588851677 5554588851678 308519728 10 1025 1024 = true := rfl
private theorem fpChkM_forty_seven_m4_2 : checkFPMinusTree 4 5554588851677 5554588851678 308519728 10 2049 927 = true := rfl
private theorem fpChkM_forty_seven_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2975) :
    fpGapOkMinus 4 5554588851677 5554588851678 308519728 k := by
  refine fpMinus_step (by decide) fpChkM_forty_seven_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_forty_seven_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  exact checkFPMinusTree_mem_local 10 2049 927 k2 (by decide) fpChkM_forty_seven_m4_2 hlo2 (Nat.lt_of_le_of_lt hhi2 (by decide))

private theorem oddChkM_forty_seven_m4_0 : checkOddTreeFuel 47 false false 4 24 8 1 208 = true := rfl
private theorem oddChkM_forty_seven_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 416) :
    syrFuelUnif 47 false x 24 x (4 - 1) = true := by
  exact checkOddTreeFuel_mem 8 1 208 x (by decide) oddChkM_forty_seven_m4_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`47x - 1, m = 4`: EMPTY (`False`)** -/
theorem forty_seven_minus_m4_empty (C : AxbMCycle 47 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := forty_seven_m4_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_forty_seven_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 308519728) (Tcert := 416) (by decide) (by decide) C i₀ hmin
    fp_ratio_47 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_forty_seven_m4_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem forty_nine_m4_D :
    ∑ j ∈ Finset.range 4, (((3891820298110626610210705486886359459274169464 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((21515 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_forty_nine_m4 :
    checkFareyChain 4 21515 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3891820298110626610210705486886359459274169450 3891820298110626610210705486886359459274169464 (2 ^ 58 - 1) 3818
      [(22484, 15786780813491649893, 2811682393532377340, 105678769858468227, 18821768674160503, 418, 418),
       (3819, 254745, 45371, 8321, 1482, 71, 71)] = true := rfl

private theorem forty_nine_m4_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 49 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3818 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log49_45
    (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact forty_nine_m4_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 49) (m := 4) (Dnum := 21515) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log49_45 hD_bound
    [(22484, 15786780813491649893, 2811682393532377340, 105678769858468227, 18821768674160503, 418, 418),
       (3819, 254745, 45371, 8321, 1482, 71, 71)] (2 ^ 58 - 1) 3818 fareyChk_forty_nine_m4 (by omega)

private theorem fpChkP_forty_nine_m4_0 : checkFPPlusTree 4 5614709844115 5614709844116 11020088 10 1 1024 = true := rfl
private theorem fpChkP_forty_nine_m4_1 : checkFPPlusTree 4 5614709844115 5614709844116 11020088 10 1025 1024 = true := rfl
private theorem fpChkP_forty_nine_m4_2 : checkFPPlusTree 4 5614709844115 5614709844116 11020088 10 2049 1024 = true := rfl
private theorem fpChkP_forty_nine_m4_3 : checkFPPlusTree 4 5614709844115 5614709844116 11020088 10 3073 746 = true := rfl
private theorem fpChkP_forty_nine_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3818) :
    fpGapOkPlus 4 5614709844115 5614709844116 11020088 k := by
  refine fpPlus_step (by decide) fpChkP_forty_nine_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_forty_nine_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_forty_nine_m4_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  exact checkFPPlusTree_mem_local 10 3073 746 k3 (by decide) fpChkP_forty_nine_m4_3 hlo3 (Nat.lt_of_le_of_lt hhi3 (by decide))

private theorem oddChkP_forty_nine_m4_0 : checkOddTreeFuel 49 true false 4 28 9 1 512 = true := rfl
private theorem oddChkP_forty_nine_m4_1 : checkOddTreeFuel 49 true false 4 28 9 1025 512 = true := rfl
private theorem oddChkP_forty_nine_m4_2 : checkOddTreeFuel 49 true false 4 28 9 2049 512 = true := rfl
private theorem oddChkP_forty_nine_m4_3 : checkOddTreeFuel 49 true false 4 28 9 3073 512 = true := rfl
private theorem oddChkP_forty_nine_m4_4 : checkOddTreeFuel 49 true false 4 28 9 4097 512 = true := rfl
private theorem oddChkP_forty_nine_m4_5 : checkOddTreeFuel 49 true false 4 28 9 5121 512 = true := rfl
private theorem oddChkP_forty_nine_m4_6 : checkOddTreeFuel 49 true false 4 28 9 6145 512 = true := rfl
private theorem oddChkP_forty_nine_m4_7 : checkOddTreeFuel 49 true false 4 28 9 7169 512 = true := rfl
private theorem oddChkP_forty_nine_m4_8 : checkOddTreeFuel 49 true false 4 28 9 8193 512 = true := rfl
private theorem oddChkP_forty_nine_m4_9 : checkOddTreeFuel 49 true false 4 28 9 9217 512 = true := rfl
private theorem oddChkP_forty_nine_m4_10 : checkOddTreeFuel 49 true false 4 28 9 10241 451 = true := rfl
private theorem oddChkP_forty_nine_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 11142) :
    syrFuelUnif 49 true x 28 x (4 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_nine_m4_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_nine_m4_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_nine_m4_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_nine_m4_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_nine_m4_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_nine_m4_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_nine_m4_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_nine_m4_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_nine_m4_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_nine_m4_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  exact checkOddTreeFuel_mem 9 10241 451 x10 (by decide) oddChkP_forty_nine_m4_10 (by decide) hx10 hs10 hlo10 (lt_of_lt_of_le hhi10 (by decide))

/-- **`49x + 1, m = 4`: EMPTY (`False`)** -/
theorem forty_nine_plus_m4_empty (C : AxbMCycle 49 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := forty_nine_m4_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_forty_nine_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 11020088) (Tcert := 11142) (by decide) (by decide) C i₀ hmin
    fp_ratio_49 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_forty_nine_m4_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_forty_nine_m4_0 : checkFPMinusTree 4 5614709844115 5614709844116 656967195 10 1 1024 = true := rfl
private theorem fpChkM_forty_nine_m4_1 : checkFPMinusTree 4 5614709844115 5614709844116 656967195 10 1025 1024 = true := rfl
private theorem fpChkM_forty_nine_m4_2 : checkFPMinusTree 4 5614709844115 5614709844116 656967195 10 2049 1024 = true := rfl
private theorem fpChkM_forty_nine_m4_3 : checkFPMinusTree 4 5614709844115 5614709844116 656967195 10 3073 746 = true := rfl
private theorem fpChkM_forty_nine_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3818) :
    fpGapOkMinus 4 5614709844115 5614709844116 656967195 k := by
  refine fpMinus_step (by decide) fpChkM_forty_nine_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_forty_nine_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_forty_nine_m4_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  exact checkFPMinusTree_mem_local 10 3073 746 k3 (by decide) fpChkM_forty_nine_m4_3 hlo3 (Nat.lt_of_le_of_lt hhi3 (by decide))

private theorem oddChkM_forty_nine_m4_0 : checkOddTreeFuel 49 false false 4 16 7 1 93 = true := rfl
private theorem oddChkM_forty_nine_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 187) :
    syrFuelUnif 49 false x 16 x (4 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 93 x (by decide) oddChkM_forty_nine_m4_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`49x - 1, m = 4`: EMPTY (`False`)** -/
theorem forty_nine_minus_m4_empty (C : AxbMCycle 49 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := forty_nine_m4_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_forty_nine_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 656967195) (Tcert := 187) (by decide) (by decide) C i₀ hmin
    fp_ratio_49 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_forty_nine_m4_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem sixty_one_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 61 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log61_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 61) (m := 1) (Dnum := 101) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4110873864173311248751389103425614746315681735 4110873864173311248751389103425614746315681749 (2 ^ 58 - 1) 3
      [(112, 1465569212091420662, 247114166194665095, 842761291215948399, 142100592767486092, 436, 443),
       (12, 599, 101, 172, 29, 46, 35),
       (5, 71, 12, 6, 1, 18, 10),
       (4, 23, 4, 6, 1, 4, 11)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log61_45 hD_bound
    [(112, 1465569212091420662, 247114166194665095, 842761291215948399, 142100592767486092, 436, 443),
       (12, 599, 101, 172, 29, 46, 35),
       (5, 71, 12, 6, 1, 18, 10),
       (4, 23, 4, 6, 1, 4, 11)] (2 ^ 58 - 1) 3 hchk (by omega)

private theorem fpChkP_sixty_one_m1_0 : checkFPPlusTree 1 5930737337562 5930737337563 69262662437 2 1 3 = true := rfl
private theorem fpChkP_sixty_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkPlus 1 5930737337562 5930737337563 69262662437 k := by
  exact checkFPPlusTree_mem_local 2 1 3 k (by decide) fpChkP_sixty_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`61x + 1, m = 1`: EMPTY (`False`)** -/
theorem sixty_one_plus_m1_empty (C : AxbMCycle 61 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_one_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 69262662437) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_61 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_sixty_one_m1_0 : checkFPMinusTree 1 5930737337562 5930737337563 792212012686 2 1 3 = true := rfl
private theorem fpChkM_sixty_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkMinus 1 5930737337562 5930737337563 792212012686 k := by
  exact checkFPMinusTree_mem_local 2 1 3 k (by decide) fpChkM_sixty_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`61x - 1, m = 1`: EMPTY (`False`)** -/
theorem sixty_one_minus_m1_empty (C : AxbMCycle 61 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_one_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 792212012686) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_61 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem sixty_one_m2_D :
    ∑ j ∈ Finset.range 2, (((4110873864173311248751389103425614746315681749 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((694 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_sixty_one_m2 :
    checkFareyChain 2 694 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4110873864173311248751389103425614746315681735 4110873864173311248751389103425614746315681749 (2 ^ 58 - 1) 53
      [(757, 1465569212091420662, 247114166194665095, 842761291215948399, 142100592767486092, 429, 436),
       (101, 1370, 231, 3511, 592, 58, 49),
       (58, 427, 72, 172, 29, 33, 30),
       (54, 255, 43, 172, 29, 27, 30)] = true := rfl

private theorem sixty_one_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 61 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 53 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log61_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact sixty_one_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 61) (m := 2) (Dnum := 694) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log61_45 hD_bound
    [(757, 1465569212091420662, 247114166194665095, 842761291215948399, 142100592767486092, 429, 436),
       (101, 1370, 231, 3511, 592, 58, 49),
       (58, 427, 72, 172, 29, 33, 30),
       (54, 255, 43, 172, 29, 27, 30)] (2 ^ 58 - 1) 53 fareyChk_sixty_one_m2 (by omega)

private theorem fpChkP_sixty_one_m2_0 : checkFPPlusTree 2 5930737337562 5930737337563 8617210673 6 1 53 = true := rfl
private theorem fpChkP_sixty_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 53) :
    fpGapOkPlus 2 5930737337562 5930737337563 8617210673 k := by
  exact checkFPPlusTree_mem_local 6 1 53 k (by decide) fpChkP_sixty_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_sixty_one_m2_0 : checkOddTreeFuel 61 true false 2 6 2 1 3 = true := rfl
private theorem oddChkP_sixty_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 6) :
    syrFuelUnif 61 true x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 2 1 3 x (by decide) oddChkP_sixty_one_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`61x + 1, m = 2`: EMPTY (`False`)** -/
theorem sixty_one_plus_m2_empty (C : AxbMCycle 61 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_one_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 8617210673) (Tcert := 6) (by decide) (by decide) C i₀ hmin
    fp_ratio_61 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_sixty_one_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_sixty_one_m2_0 : checkFPMinusTree 2 5930737337562 5930737337563 21705515166 6 1 53 = true := rfl
private theorem fpChkM_sixty_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 53) :
    fpGapOkMinus 2 5930737337562 5930737337563 21705515166 k := by
  exact checkFPMinusTree_mem_local 6 1 53 k (by decide) fpChkM_sixty_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_sixty_one_m2_0 : checkOddTreeFuel 61 false false 2 4 0 1 1 = true := rfl
private theorem oddChkM_sixty_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 61 false x 4 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_sixty_one_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`61x - 1, m = 2`: EMPTY (`False`)** -/
theorem sixty_one_minus_m2_empty (C : AxbMCycle 61 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_one_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 21705515166) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_61 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_sixty_one_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem sixty_one_m3_D :
    ∑ j ∈ Finset.range 3, (((4110873864173311248751389103425614746315681749 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4211 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_sixty_one_m3 :
    checkFareyChain 3 4211 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4110873864173311248751389103425614746315681735 4110873864173311248751389103425614746315681749 (2 ^ 58 - 1) 531
      [(4506, 1465569212091420662, 247114166194665095, 842761291215948399, 142100592767486092, 421, 428),
       (758, 18581, 3133, 17211, 2902, 72, 65),
       (532, 1370, 231, 3511, 592, 50, 42)] = true := rfl

private theorem sixty_one_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 61 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 531 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log61_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact sixty_one_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 61) (m := 3) (Dnum := 4211) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log61_45 hD_bound
    [(4506, 1465569212091420662, 247114166194665095, 842761291215948399, 142100592767486092, 421, 428),
       (758, 18581, 3133, 17211, 2902, 72, 65),
       (532, 1370, 231, 3511, 592, 50, 42)] (2 ^ 58 - 1) 531 fareyChk_sixty_one_m3 (by omega)

private theorem fpChkP_sixty_one_m3_0 : checkFPPlusTree 3 5930737337562 5930737337563 3821139757 10 1 531 = true := rfl
private theorem fpChkP_sixty_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 531) :
    fpGapOkPlus 3 5930737337562 5930737337563 3821139757 k := by
  exact checkFPPlusTree_mem_local 10 1 531 k (by decide) fpChkP_sixty_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_sixty_one_m3_0 : checkOddTreeFuel 61 true false 3 11 4 1 10 = true := rfl
private theorem oddChkP_sixty_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 20) :
    syrFuelUnif 61 true x 11 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 10 x (by decide) oddChkP_sixty_one_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`61x + 1, m = 3`: EMPTY (`False`)** -/
theorem sixty_one_plus_m3_empty (C : AxbMCycle 61 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_one_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 3821139757) (Tcert := 20) (by decide) (by decide) C i₀ hmin
    fp_ratio_61 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_sixty_one_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_sixty_one_m3_0 : checkFPMinusTree 3 5930737337562 5930737337563 324976822 10 1 531 = true := rfl
private theorem fpChkM_sixty_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 531) :
    fpGapOkMinus 3 5930737337562 5930737337563 324976822 k := by
  exact checkFPMinusTree_mem_local 10 1 531 k (by decide) fpChkM_sixty_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_sixty_one_m3_0 : checkOddTreeFuel 61 false false 3 15 7 1 113 = true := rfl
private theorem oddChkM_sixty_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 226) :
    syrFuelUnif 61 false x 15 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 113 x (by decide) oddChkM_sixty_one_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`61x - 1, m = 3`: EMPTY (`False`)** -/
theorem sixty_one_minus_m3_empty (C : AxbMCycle 61 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_one_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 324976822) (Tcert := 226) (by decide) (by decide) C i₀ hmin
    fp_ratio_61 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_sixty_one_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem sixty_three_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 63 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 4 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log63_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 63) (m := 1) (Dnum := 101) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4143134726391532687895843217288231138932065839 4143134726391532687895843217288231138932065848 (2 ^ 58 - 1) 4
      [(115, 974891361016695666, 163099499018587211, 1690720449362611697, 282857833496382901, 455, 436),
       (15, 263, 44, 532, 89, 55, 35),
       (5, 131, 22, 6, 1, 15, 16)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log63_45 hD_bound
    [(115, 974891361016695666, 163099499018587211, 1690720449362611697, 282857833496382901, 455, 436),
       (15, 263, 44, 532, 89, 55, 35),
       (5, 131, 22, 6, 1, 15, 16)] (2 ^ 58 - 1) 4 hchk (by omega)

private theorem fpChkP_sixty_three_m1_0 : checkFPPlusTree 1 5977279923499 5977279923500 22720076500 2 1 4 = true := rfl
private theorem fpChkP_sixty_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkPlus 1 5977279923499 5977279923500 22720076500 k := by
  exact checkFPPlusTree_mem_local 2 1 4 k (by decide) fpChkP_sixty_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`63x + 1, m = 1`: ONLY `1×{1}`** -/
theorem sixty_three_plus_m1_only_one (C : AxbMCycle 63 1 1) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_three_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 22720076500) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_63 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
  intro i
  have hi : i = i₀ := Subsingleton.elim i i₀
  rw [hi, h1]

private theorem fpChkM_sixty_three_m1_0 : checkFPMinusTree 1 5977279923499 5977279923500 909119693996 2 1 4 = true := rfl
private theorem fpChkM_sixty_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkMinus 1 5977279923499 5977279923500 909119693996 k := by
  exact checkFPMinusTree_mem_local 2 1 4 k (by decide) fpChkM_sixty_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`63x - 1, m = 1`: EMPTY (`False`)** -/
theorem sixty_three_minus_m1_empty (C : AxbMCycle 63 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_three_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 909119693996) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_63 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem sixty_three_m2_D :
    ∑ j ∈ Finset.range 2, (((4143134726391532687895843217288231138932065848 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((698 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_sixty_three_m2 :
    checkFareyChain 2 698 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4143134726391532687895843217288231138932065839 4143134726391532687895843217288231138932065848 (2 ^ 58 - 1) 85
      [(782, 974891361016695666, 163099499018587211, 1690720449362611697, 282857833496382901, 448, 429),
       (86, 263, 44, 9211, 1541, 49, 49)] = true := rfl

private theorem sixty_three_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 63 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 85 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log63_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact sixty_three_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 63) (m := 2) (Dnum := 698) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log63_45 hD_bound
    [(782, 974891361016695666, 163099499018587211, 1690720449362611697, 282857833496382901, 448, 429),
       (86, 263, 44, 9211, 1541, 49, 49)] (2 ^ 58 - 1) 85 fareyChk_sixty_three_m2 (by omega)

private theorem fpChkP_sixty_three_m2_0 : checkFPPlusTree 2 5977279923499 5977279923500 22403442500 7 1 85 = true := rfl
private theorem fpChkP_sixty_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 85) :
    fpGapOkPlus 2 5977279923499 5977279923500 22403442500 k := by
  exact checkFPPlusTree_mem_local 7 1 85 k (by decide) fpChkP_sixty_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`63x + 1, m = 2`: ONLY `2×{1}`** -/
theorem sixty_three_plus_m2_only_one (C : AxbMCycle 63 1 2) : (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_three_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 22403442500) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_63 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
  have hall := one_valley_propagates_all_one_plus (s := 6) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

private theorem fpChkM_sixty_three_m2_0 : checkFPMinusTree 2 5977279923499 5977279923500 316633956 7 1 85 = true := rfl
private theorem fpChkM_sixty_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 85) :
    fpGapOkMinus 2 5977279923499 5977279923500 316633956 k := by
  exact checkFPMinusTree_mem_local 7 1 85 k (by decide) fpChkM_sixty_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_sixty_three_m2_0 : checkOddTreeFuel 63 false true 2 13 7 1 75 = true := rfl
private theorem oddChkM_sixty_three_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 150) :
    syrFuelUnif 63 false x 13 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 75 x (by decide) oddChkM_sixty_three_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`63x - 1, m = 2`: EMPTY (`False`)** -/
theorem sixty_three_minus_m2_empty (C : AxbMCycle 63 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_three_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 316633956) (Tcert := 150) (by decide) (by decide) C i₀ hmin
    fp_ratio_63 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_sixty_three_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem sixty_three_m3_D :
    ∑ j ∈ Finset.range 3, (((4143134726391532687895843217288231138932065848 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4271 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_sixty_three_m3 :
    checkFareyChain 3 4271 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4143134726391532687895843217288231138932065839 4143134726391532687895843217288231138932065848 (2 ^ 58 - 1) 448
      [(4699, 974891361016695666, 163099499018587211, 1690720449362611697, 282857833496382901, 440, 421),
       (769, 18942, 3169, 18679, 3125, 72, 65),
       (449, 263, 44, 9211, 1541, 42, 42)] = true := rfl

private theorem sixty_three_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 63 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 448 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log63_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact sixty_three_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 63) (m := 3) (Dnum := 4271) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log63_45 hD_bound
    [(4699, 974891361016695666, 163099499018587211, 1690720449362611697, 282857833496382901, 440, 421),
       (769, 18942, 3169, 18679, 3125, 72, 65),
       (449, 263, 44, 9211, 1541, 42, 42)] (2 ^ 58 - 1) 448 fareyChk_sixty_three_m3 (by omega)

private theorem fpChkP_sixty_three_m3_0 : checkFPPlusTree 3 5977279923499 5977279923500 19553736500 9 1 448 = true := rfl
private theorem fpChkP_sixty_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 448) :
    fpGapOkPlus 3 5977279923499 5977279923500 19553736500 k := by
  exact checkFPPlusTree_mem_local 9 1 448 k (by decide) fpChkP_sixty_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_sixty_three_m3_0 : checkOddTreeFuel 63 true true 3 1 0 3 1 = true := rfl
private theorem oddChkP_sixty_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 3 ≤ x) (hhi : x < 4) :
    syrFuelUnif 63 true x 1 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 0 3 1 x (by decide) oddChkP_sixty_three_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`63x + 1, m = 3`: ONLY `3×{1}`** -/
theorem sixty_three_plus_m3_only_one (C : AxbMCycle 63 1 3) : (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_three_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 19553736500) (Tcert := 4) (by decide) (by decide) C i₀ hmin
    fp_ratio_63 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
    exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
      (oddChkP_sixty_three_m3_range (C.t i₀) (C.ht_odd i₀) hndvd hge3 ht_lt)
  have hall := one_valley_propagates_all_one_plus (s := 6) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

private theorem fpChkM_sixty_three_m3_0 : checkFPMinusTree 3 5977279923499 5977279923500 316633956 9 1 448 = true := rfl
private theorem fpChkM_sixty_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 448) :
    fpGapOkMinus 3 5977279923499 5977279923500 316633956 k := by
  exact checkFPMinusTree_mem_local 9 1 448 k (by decide) fpChkM_sixty_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_sixty_three_m3_0 : checkOddTreeFuel 63 false true 3 16 7 1 112 = true := rfl
private theorem oddChkM_sixty_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 225) :
    syrFuelUnif 63 false x 16 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 112 x (by decide) oddChkM_sixty_three_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`63x - 1, m = 3`: EMPTY (`False`)** -/
theorem sixty_three_minus_m3_empty (C : AxbMCycle 63 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_three_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 316633956) (Tcert := 225) (by decide) (by decide) C i₀ hmin
    fp_ratio_63 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_sixty_three_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem sixty_five_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 65 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 4 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log65_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 65) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4174387269895637110654246774791506244330869289 4174387269895637110654246774791506244330869305 (2 ^ 61 - 1) 4
      [(119, 11725313251397010287, 1946960666539018393, 6967575509609539923, 1156949513202477574, 459, 471),
       (11, 271, 45, 536, 89, 40, 42),
       (5, 6, 1, 133, 22, 15, 16)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log65_45 hD_bound
    [(119, 11725313251397010287, 1946960666539018393, 6967575509609539923, 1156949513202477574, 459, 471),
       (11, 271, 45, 536, 89, 40, 42),
       (5, 6, 1, 133, 22, 15, 16)] (2 ^ 61 - 1) 4 hchk (by omega)

private theorem fpChkP_sixty_five_m1_0 : checkFPPlusTree 1 6022367813028 6022367813029 910528747884 2 1 4 = true := rfl
private theorem fpChkP_sixty_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkPlus 1 6022367813028 6022367813029 910528747884 k := by
  exact checkFPPlusTree_mem_local 2 1 4 k (by decide) fpChkP_sixty_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`65x + 1, m = 1`: EMPTY (`False`)** -/
theorem sixty_five_plus_m1_empty (C : AxbMCycle 65 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_five_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 910528747884) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_65 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_sixty_five_m1_0 : checkFPMinusTree 1 6022367813028 6022367813029 22367813028 2 1 4 = true := rfl
private theorem fpChkM_sixty_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkMinus 1 6022367813028 6022367813029 22367813028 k := by
  exact checkFPMinusTree_mem_local 2 1 4 k (by decide) fpChkM_sixty_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`65x - 1, m = 1`: ONLY `1×{1}`** -/
theorem sixty_five_minus_m1_only_one (C : AxbMCycle 65 (-1) 1) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_five_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 22367813028) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_65 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
  intro i
  have hi : i = i₀ := Subsingleton.elim i i₀
  rw [hi, h1]

private theorem sixty_five_m2_D :
    ∑ j ∈ Finset.range 2, (((4174387269895637110654246774791506244330869305 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((703 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_sixty_five_m2 :
    checkFareyChain 2 703 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4174387269895637110654246774791506244330869289 4174387269895637110654246774791506244330869305 (2 ^ 61 - 1) 59
      [(816, 11725313251397010287, 1946960666539018393, 6967575509609539923, 1156949513202477574, 452, 464),
       (109, 1885, 313, 4577, 760, 52, 62),
       (64, 271, 45, 536, 89, 34, 36),
       (60, 271, 45, 265, 44, 34, 29)] = true := rfl

private theorem sixty_five_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 65 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 59 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log65_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact sixty_five_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 65) (m := 2) (Dnum := 703) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log65_45 hD_bound
    [(816, 11725313251397010287, 1946960666539018393, 6967575509609539923, 1156949513202477574, 452, 464),
       (109, 1885, 313, 4577, 760, 52, 62),
       (64, 271, 45, 536, 89, 34, 36),
       (60, 271, 45, 265, 44, 34, 29)] (2 ^ 61 - 1) 59 fareyChk_sixty_five_m2 (by omega)

private theorem fpChkP_sixty_five_m2_0 : checkFPPlusTree 2 6022367813028 6022367813029 15816226724 6 1 59 = true := rfl
private theorem fpChkP_sixty_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 59) :
    fpGapOkPlus 2 6022367813028 6022367813029 15816226724 k := by
  exact checkFPPlusTree_mem_local 6 1 59 k (by decide) fpChkP_sixty_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_sixty_five_m2_0 : checkOddTreeFuel 65 true false 2 9 0 1 1 = true := rfl
private theorem oddChkP_sixty_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 65 true x 9 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_sixty_five_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`65x + 1, m = 2`: EMPTY (`False`)** -/
theorem sixty_five_plus_m2_empty (C : AxbMCycle 65 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_five_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 15816226724) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_65 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_sixty_five_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_sixty_five_m2_0 : checkFPMinusTree 2 6022367813028 6022367813029 6551586260 6 1 59 = true := rfl
private theorem fpChkM_sixty_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 59) :
    fpGapOkMinus 2 6022367813028 6022367813029 6551586260 k := by
  exact checkFPMinusTree_mem_local 6 1 59 k (by decide) fpChkM_sixty_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_sixty_five_m2_0 : checkOddTreeFuel 65 false false 2 5 2 3 3 = true := rfl
private theorem oddChkM_sixty_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 3 ≤ x) (hhi : x < 8) :
    syrFuelUnif 65 false x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 2 3 3 x (by decide) oddChkM_sixty_five_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`65x - 1, m = 2`: ONLY `2×{1}`** -/
theorem sixty_five_minus_m2_only_one (C : AxbMCycle 65 (-1) 2) : (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_five_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 6551586260) (Tcert := 8) (by decide) (by decide) C i₀ hmin
    fp_ratio_65 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
      (oddChkM_sixty_five_m2_range (C.t i₀) (C.ht_odd i₀) hge3 ht_lt)
  have hall := one_valley_propagates_all_one_minus (s := 6) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

private theorem sixty_five_m3_D :
    ∑ j ∈ Finset.range 3, (((4174387269895637110654246774791506244330869305 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4330 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_sixty_five_m3 :
    checkFareyChain 3 4330 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4174387269895637110654246774791506244330869289 4174387269895637110654246774791506244330869305 (2 ^ 61 - 1) 497
      [(4937, 11725313251397010287, 1946960666539018393, 6967575509609539923, 1156949513202477574, 444, 456),
       (812, 11039, 1833, 26655, 4426, 63, 75),
       (596, 1885, 313, 4577, 760, 44, 55),
       (498, 1885, 313, 2692, 447, 45, 46)] = true := rfl

private theorem sixty_five_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 65 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 497 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log65_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact sixty_five_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 65) (m := 3) (Dnum := 4330) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log65_45 hD_bound
    [(4937, 11725313251397010287, 1946960666539018393, 6967575509609539923, 1156949513202477574, 444, 456),
       (812, 11039, 1833, 26655, 4426, 63, 75),
       (596, 1885, 313, 4577, 760, 44, 55),
       (498, 1885, 313, 2692, 447, 45, 46)] (2 ^ 61 - 1) 497 fareyChk_sixty_five_m3 (by omega)

private theorem fpChkP_sixty_five_m3_0 : checkFPPlusTree 3 6022367813028 6022367813029 1587576037 9 1 497 = true := rfl
private theorem fpChkP_sixty_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 497) :
    fpGapOkPlus 3 6022367813028 6022367813029 1587576037 k := by
  exact checkFPPlusTree_mem_local 9 1 497 k (by decide) fpChkP_sixty_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_sixty_five_m3_0 : checkOddTreeFuel 65 true false 3 14 5 1 22 = true := rfl
private theorem oddChkP_sixty_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 44) :
    syrFuelUnif 65 true x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 22 x (by decide) oddChkP_sixty_five_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`65x + 1, m = 3`: EMPTY (`False`)** -/
theorem sixty_five_plus_m3_empty (C : AxbMCycle 65 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_five_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1587576037) (Tcert := 44) (by decide) (by decide) C i₀ hmin
    fp_ratio_65 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_sixty_five_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_sixty_five_m3_0 : checkFPMinusTree 3 6022367813028 6022367813029 1125477764 9 1 497 = true := rfl
private theorem fpChkM_sixty_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 497) :
    fpGapOkMinus 3 6022367813028 6022367813029 1125477764 k := by
  exact checkFPMinusTree_mem_local 9 1 497 k (by decide) fpChkM_sixty_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_sixty_five_m3_0 : checkOddTreeFuel 65 false false 3 11 5 3 30 = true := rfl
private theorem oddChkM_sixty_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 3 ≤ x) (hhi : x < 62) :
    syrFuelUnif 65 false x 11 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 3 30 x (by decide) oddChkM_sixty_five_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`65x - 1, m = 3`: ONLY `3×{1}`** -/
theorem sixty_five_minus_m3_only_one (C : AxbMCycle 65 (-1) 3) : (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_five_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 1125477764) (Tcert := 62) (by decide) (by decide) C i₀ hmin
    fp_ratio_65 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
      (oddChkM_sixty_five_m3_range (C.t i₀) (C.ht_odd i₀) hge3 ht_lt)
  have hall := one_valley_propagates_all_one_minus (s := 6) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

private theorem sixty_seven_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 67 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log67_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 67) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4204692619390966059670071996363722750566932898 4204692619390966059670071996363722750566932908 (2 ^ 61 - 1) 3
      [(117, 14081252947377172157, 2321306612096572550, 2591091179282711494, 427143600749987807, 460, 456),
       (12, 643, 106, 91, 15, 45, 31),
       (6, 6, 1, 79, 13, 8, 19),
       (4, 6, 1, 49, 8, 10, 12)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log67_45 hD_bound
    [(117, 14081252947377172157, 2321306612096572550, 2591091179282711494, 427143600749987807, 460, 456),
       (12, 643, 106, 91, 15, 45, 31),
       (6, 6, 1, 79, 13, 8, 19),
       (4, 6, 1, 49, 8, 10, 12)] (2 ^ 61 - 1) 3 hchk (by omega)

private theorem fpChkP_sixty_seven_m1_0 : checkFPPlusTree 1 6066089190457 6066089190458 801732428626 2 1 3 = true := rfl
private theorem fpChkP_sixty_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkPlus 1 6066089190457 6066089190458 801732428626 k := by
  exact checkFPPlusTree_mem_local 2 1 3 k (by decide) fpChkP_sixty_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`67x + 1, m = 1`: EMPTY (`False`)** -/
theorem sixty_seven_plus_m1_empty (C : AxbMCycle 67 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_seven_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 801732428626) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_67 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_sixty_seven_m1_0 : checkFPMinusTree 1 6066089190457 6066089190458 66089190457 2 1 3 = true := rfl
private theorem fpChkM_sixty_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkMinus 1 6066089190457 6066089190458 66089190457 k := by
  exact checkFPMinusTree_mem_local 2 1 3 k (by decide) fpChkM_sixty_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`67x - 1, m = 1`: EMPTY (`False`)** -/
theorem sixty_seven_minus_m1_empty (C : AxbMCycle 67 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_seven_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 66089190457) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_67 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem sixty_seven_m2_D :
    ∑ j ∈ Finset.range 2, (((4204692619390966059670071996363722750566932908 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((707 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_sixty_seven_m2 :
    checkFareyChain 2 707 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4204692619390966059670071996363722750566932898 4204692619390966059670071996363722750566932908 (2 ^ 61 - 1) 47
      [(801, 14081252947377172157, 2321306612096572550, 2591091179282711494, 427143600749987807, 453, 449),
       (98, 3488, 575, 2111, 348, 55, 54),
       (61, 552, 91, 91, 15, 34, 26),
       (48, 279, 46, 91, 15, 25, 27)] = true := rfl

private theorem sixty_seven_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 67 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 47 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log67_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact sixty_seven_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 67) (m := 2) (Dnum := 707) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log67_45 hD_bound
    [(801, 14081252947377172157, 2321306612096572550, 2591091179282711494, 427143600749987807, 453, 449),
       (98, 3488, 575, 2111, 348, 55, 54),
       (61, 552, 91, 91, 15, 34, 26),
       (48, 279, 46, 91, 15, 25, 27)] (2 ^ 61 - 1) 47 fareyChk_sixty_seven_m2 (by omega)

private theorem fpChkP_sixty_seven_m2_0 : checkFPPlusTree 2 6066089190457 6066089190458 8662143130 6 1 47 = true := rfl
private theorem fpChkP_sixty_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 47) :
    fpGapOkPlus 2 6066089190457 6066089190458 8662143130 k := by
  exact checkFPPlusTree_mem_local 6 1 47 k (by decide) fpChkP_sixty_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_sixty_seven_m2_0 : checkOddTreeFuel 67 true false 2 6 2 1 3 = true := rfl
private theorem oddChkP_sixty_seven_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 6) :
    syrFuelUnif 67 true x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 2 1 3 x (by decide) oddChkP_sixty_seven_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`67x + 1, m = 2`: EMPTY (`False`)** -/
theorem sixty_seven_plus_m2_empty (C : AxbMCycle 67 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_seven_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 8662143130) (Tcert := 6) (by decide) (by decide) C i₀ hmin
    fp_ratio_67 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_sixty_seven_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_sixty_seven_m2_0 : checkFPMinusTree 2 6066089190457 6066089190458 40102761022 6 1 47 = true := rfl
private theorem fpChkM_sixty_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 47) :
    fpGapOkMinus 2 6066089190457 6066089190458 40102761022 k := by
  exact checkFPMinusTree_mem_local 6 1 47 k (by decide) fpChkM_sixty_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_sixty_seven_m2_0 : checkOddTreeFuel 67 false false 2 9 0 1 1 = true := rfl
private theorem oddChkM_sixty_seven_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 67 false x 9 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_sixty_seven_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`67x - 1, m = 2`: EMPTY (`False`)** -/
theorem sixty_seven_minus_m2_empty (C : AxbMCycle 67 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_seven_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 40102761022) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_67 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_sixty_seven_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem sixty_seven_m3_D :
    ∑ j ∈ Finset.range 3, (((4204692619390966059670071996363722750566932908 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4387 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_sixty_seven_m3 :
    checkFareyChain 3 4387 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4204692619390966059670071996363722750566932898 4204692619390966059670071996363722750566932908 (2 ^ 61 - 1) 515
      [(4881, 14081252947377172157, 2321306612096572550, 2591091179282711494, 427143600749987807, 445, 440),
       (933, 18908, 3117, 13309, 2194, 85, 60),
       (636, 5599, 923, 2111, 348, 57, 46),
       (527, 3488, 575, 2111, 348, 48, 47),
       (516, 1377, 227, 2111, 348, 39, 47)] = true := rfl

private theorem sixty_seven_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 67 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 515 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log67_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact sixty_seven_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 67) (m := 3) (Dnum := 4387) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log67_45 hD_bound
    [(4881, 14081252947377172157, 2321306612096572550, 2591091179282711494, 427143600749987807, 445, 440),
       (933, 18908, 3117, 13309, 2194, 85, 60),
       (636, 5599, 923, 2111, 348, 57, 46),
       (527, 3488, 575, 2111, 348, 48, 47),
       (516, 1377, 227, 2111, 348, 39, 47)] (2 ^ 61 - 1) 515 fareyChk_sixty_seven_m3 (by omega)

private theorem fpChkP_sixty_seven_m3_0 : checkFPPlusTree 3 6066089190457 6066089190458 961720616 10 1 515 = true := rfl
private theorem fpChkP_sixty_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 515) :
    fpGapOkPlus 3 6066089190457 6066089190458 961720616 k := by
  exact checkFPPlusTree_mem_local 10 1 515 k (by decide) fpChkP_sixty_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_sixty_seven_m3_0 : checkOddTreeFuel 67 true false 3 21 6 1 35 = true := rfl
private theorem oddChkP_sixty_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 70) :
    syrFuelUnif 67 true x 21 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 35 x (by decide) oddChkP_sixty_seven_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`67x + 1, m = 3`: EMPTY (`False`)** -/
theorem sixty_seven_plus_m3_empty (C : AxbMCycle 67 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_seven_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 961720616) (Tcert := 70) (by decide) (by decide) C i₀ hmin
    fp_ratio_67 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_sixty_seven_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_sixty_seven_m3_0 : checkFPMinusTree 3 6066089190457 6066089190458 2246233739 10 1 515 = true := rfl
private theorem fpChkM_sixty_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 515) :
    fpGapOkMinus 3 6066089190457 6066089190458 2246233739 k := by
  exact checkFPMinusTree_mem_local 10 1 515 k (by decide) fpChkM_sixty_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_sixty_seven_m3_0 : checkOddTreeFuel 67 false false 3 13 4 1 15 = true := rfl
private theorem oddChkM_sixty_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 30) :
    syrFuelUnif 67 false x 13 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 15 x (by decide) oddChkM_sixty_seven_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`67x - 1, m = 3`: EMPTY (`False`)** -/
theorem sixty_seven_minus_m3_empty (C : AxbMCycle 67 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_seven_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 2246233739) (Tcert := 30) (by decide) (by decide) C i₀ hmin
    fp_ratio_67 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_sixty_seven_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem sixty_nine_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 69 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log69_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 69) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4234106504597259382201998068732721823089870868 4234106504597259382201998068732721823089870876 (2 ^ 61 - 1) 2
      [(120, 11816319954390243780, 1934398403083835473, 12843053430226901317, 2102480479713219973, 473, 462),
       (11, 507, 83, 281, 46, 42, 39),
       (7, 61, 10, 55, 9, 19, 26),
       (4, 6, 1, 43, 7, 7, 15),
       (3, 6, 1, 19, 3, 9, 7)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log69_45 hD_bound
    [(120, 11816319954390243780, 1934398403083835473, 12843053430226901317, 2102480479713219973, 473, 462),
       (11, 507, 83, 281, 46, 42, 39),
       (7, 61, 10, 55, 9, 19, 26),
       (4, 6, 1, 43, 7, 7, 15),
       (3, 6, 1, 19, 3, 9, 7)] (2 ^ 61 - 1) 2 hchk (by omega)

private theorem fpChkP_sixty_nine_m1_0 : checkFPPlusTree 1 6108524456778 6108524456779 782951086442 1 1 2 = true := rfl
private theorem fpChkP_sixty_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 6108524456778 6108524456779 782951086442 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_sixty_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`69x + 1, m = 1`: EMPTY (`False`)** -/
theorem sixty_nine_plus_m1_empty (C : AxbMCycle 69 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_nine_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 782951086442) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_69 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_sixty_nine_m1_0 : checkFPMinusTree 1 6108524456778 6108524456779 108524456778 1 1 2 = true := rfl
private theorem fpChkM_sixty_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 6108524456778 6108524456779 108524456778 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_sixty_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`69x - 1, m = 1`: EMPTY (`False`)** -/
theorem sixty_nine_minus_m1_empty (C : AxbMCycle 69 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_nine_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 108524456778) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_69 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem sixty_nine_m2_D :
    ∑ j ∈ Finset.range 2, (((4234106504597259382201998068732721823089870876 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((711 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_sixty_nine_m2 :
    checkFareyChain 2 711 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4234106504597259382201998068732721823089870868 4234106504597259382201998068732721823089870876 (2 ^ 61 - 1) 58
      [(829, 11816319954390243780, 1934398403083835473, 12843053430226901317, 2102480479713219973, 466, 455),
       (96, 8387, 1373, 788, 129, 54, 54),
       (64, 507, 83, 281, 46, 36, 33),
       (59, 226, 37, 281, 46, 28, 33)] = true := rfl

private theorem sixty_nine_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 69 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 58 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log69_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact sixty_nine_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 69) (m := 2) (Dnum := 711) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log69_45 hD_bound
    [(829, 11816319954390243780, 1934398403083835473, 12843053430226901317, 2102480479713219973, 466, 455),
       (96, 8387, 1373, 788, 129, 54, 54),
       (64, 507, 83, 281, 46, 36, 33),
       (59, 226, 37, 281, 46, 28, 33)] (2 ^ 61 - 1) 58 fareyChk_sixty_nine_m2 (by omega)

private theorem fpChkP_sixty_nine_m2_0 : checkFPPlusTree 2 6108524456778 6108524456779 7874988166 6 1 58 = true := rfl
private theorem fpChkP_sixty_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 58) :
    fpGapOkPlus 2 6108524456778 6108524456779 7874988166 k := by
  exact checkFPPlusTree_mem_local 6 1 58 k (by decide) fpChkP_sixty_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_sixty_nine_m2_0 : checkOddTreeFuel 69 true true 2 6 2 1 3 = true := rfl
private theorem oddChkP_sixty_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 6) :
    syrFuelUnif 69 true x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 2 1 3 x (by decide) oddChkP_sixty_nine_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`69x + 1, m = 2`: EMPTY (`False`)** -/
theorem sixty_nine_plus_m2_empty (C : AxbMCycle 69 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_nine_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 7874988166) (Tcert := 6) (by decide) (by decide) C i₀ hmin
    fp_ratio_69 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_sixty_nine_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_sixty_nine_m2_0 : checkFPMinusTree 2 6108524456778 6108524456779 15404900786 6 1 58 = true := rfl
private theorem fpChkM_sixty_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 58) :
    fpGapOkMinus 2 6108524456778 6108524456779 15404900786 k := by
  exact checkFPMinusTree_mem_local 6 1 58 k (by decide) fpChkM_sixty_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_sixty_nine_m2_0 : checkOddTreeFuel 69 false true 2 3 0 1 1 = true := rfl
private theorem oddChkM_sixty_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 69 false x 3 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_sixty_nine_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`69x - 1, m = 2`: EMPTY (`False`)** -/
theorem sixty_nine_minus_m2_empty (C : AxbMCycle 69 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_nine_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 15404900786) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_69 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_sixty_nine_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem sixty_nine_m3_D :
    ∑ j ∈ Finset.range 3, (((4234106504597259382201998068732721823089870876 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4443 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_sixty_nine_m3 :
    checkFareyChain 3 4443 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4234106504597259382201998068732721823089870868 4234106504597259382201998068732721823089870876 (2 ^ 61 - 1) 522
      [(5088, 11816319954390243780, 1934398403083835473, 12843053430226901317, 2102480479713219973, 458, 447),
       (800, 17055, 2792, 17843, 2921, 63, 72),
       (523, 8387, 1373, 788, 129, 46, 47)] = true := rfl

private theorem sixty_nine_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 69 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 522 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log69_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact sixty_nine_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 69) (m := 3) (Dnum := 4443) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log69_45 hD_bound
    [(5088, 11816319954390243780, 1934398403083835473, 12843053430226901317, 2102480479713219973, 458, 447),
       (800, 17055, 2792, 17843, 2921, 63, 72),
       (523, 8387, 1373, 788, 129, 46, 47)] (2 ^ 61 - 1) 522 fareyChk_sixty_nine_m3 (by omega)

private theorem fpChkP_sixty_nine_m3_0 : checkFPPlusTree 3 6108524456778 6108524456779 345075509 10 1 522 = true := rfl
private theorem fpChkP_sixty_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 522) :
    fpGapOkPlus 3 6108524456778 6108524456779 345075509 k := by
  exact checkFPPlusTree_mem_local 10 1 522 k (by decide) fpChkP_sixty_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_sixty_nine_m3_0 : checkOddTreeFuel 69 true true 3 14 7 1 94 = true := rfl
private theorem oddChkP_sixty_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 188) :
    syrFuelUnif 69 true x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 94 x (by decide) oddChkP_sixty_nine_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`69x + 1, m = 3`: EMPTY (`False`)** -/
theorem sixty_nine_plus_m3_empty (C : AxbMCycle 69 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_nine_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_sixty_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 345075509) (Tcert := 188) (by decide) (by decide) C i₀ hmin
    fp_ratio_69 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_sixty_nine_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_sixty_nine_m3_0 : checkFPMinusTree 3 6108524456778 6108524456779 6494685660 10 1 522 = true := rfl
private theorem fpChkM_sixty_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 522) :
    fpGapOkMinus 3 6108524456778 6108524456779 6494685660 k := by
  exact checkFPMinusTree_mem_local 10 1 522 k (by decide) fpChkM_sixty_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_sixty_nine_m3_0 : checkOddTreeFuel 69 false true 3 9 3 1 5 = true := rfl
private theorem oddChkM_sixty_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 10) :
    syrFuelUnif 69 false x 9 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 5 x (by decide) oddChkM_sixty_nine_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`69x - 1, m = 3`: EMPTY (`False`)** -/
theorem sixty_nine_minus_m3_empty (C : AxbMCycle 69 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := sixty_nine_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_sixty_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 6494685660) (Tcert := 10) (by decide) (by decide) C i₀ hmin
    fp_ratio_69 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_sixty_nine_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem seventy_one_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 71 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log71_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 71) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4262679877041315421329454532513034096759576519 4262679877041315421329454532513034096759576532 (2 ^ 61 - 1) 2
      [(120, 12270861779332599094, 1995344124055775619, 4121785999672062029, 670236664951524425, 473, 455),
       (11, 904, 147, 123, 20, 43, 37),
       (6, 43, 7, 37, 6, 21, 16),
       (4, 6, 1, 31, 5, 6, 13),
       (3, 6, 1, 19, 3, 7, 8)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log71_45 hD_bound
    [(120, 12270861779332599094, 1995344124055775619, 4121785999672062029, 670236664951524425, 473, 455),
       (11, 904, 147, 123, 20, 43, 37),
       (6, 43, 7, 37, 6, 21, 16),
       (4, 6, 1, 31, 5, 6, 13),
       (3, 6, 1, 19, 3, 7, 8)] (2 ^ 61 - 1) 2 hchk (by omega)

private theorem fpChkP_seventy_one_m1_0 : checkFPPlusTree 1 6149747119504 6149747119505 700505760990 1 1 2 = true := rfl
private theorem fpChkP_seventy_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 6149747119504 6149747119505 700505760990 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_seventy_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`71x + 1, m = 1`: EMPTY (`False`)** -/
theorem seventy_one_plus_m1_empty (C : AxbMCycle 71 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_one_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 700505760990) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_71 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_seventy_one_m1_0 : checkFPMinusTree 1 6149747119504 6149747119505 149747119504 1 1 2 = true := rfl
private theorem fpChkM_seventy_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 6149747119504 6149747119505 149747119504 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_seventy_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`71x - 1, m = 1`: EMPTY (`False`)** -/
theorem seventy_one_minus_m1_empty (C : AxbMCycle 71 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_one_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 149747119504) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_71 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem seventy_one_m2_D :
    ∑ j ∈ Finset.range 2, (((4262679877041315421329454532513034096759576532 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((715 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_seventy_one_m2 :
    checkFareyChain 2 715 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4262679877041315421329454532513034096759576519 4262679877041315421329454532513034096759576532 (2 ^ 61 - 1) 55
      [(833, 12270861779332599094, 1995344124055775619, 4121785999672062029, 670236664951524425, 466, 448),
       (108, 2423, 394, 3696, 601, 60, 52),
       (65, 904, 147, 123, 20, 36, 30),
       (56, 289, 47, 123, 20, 24, 31)] = true := rfl

private theorem seventy_one_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 71 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 55 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log71_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact seventy_one_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 71) (m := 2) (Dnum := 715) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log71_45 hD_bound
    [(833, 12270861779332599094, 1995344124055775619, 4121785999672062029, 670236664951524425, 466, 448),
       (108, 2423, 394, 3696, 601, 60, 52),
       (65, 904, 147, 123, 20, 36, 30),
       (56, 289, 47, 123, 20, 24, 31)] (2 ^ 61 - 1) 55 fareyChk_seventy_one_m2 (by omega)

private theorem fpChkP_seventy_one_m2_0 : checkFPPlusTree 2 6149747119504 6149747119505 5057609900 6 1 55 = true := rfl
private theorem fpChkP_seventy_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 55) :
    fpGapOkPlus 2 6149747119504 6149747119505 5057609900 k := by
  exact checkFPPlusTree_mem_local 6 1 55 k (by decide) fpChkP_seventy_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_seventy_one_m2_0 : checkOddTreeFuel 71 true false 2 7 2 1 4 = true := rfl
private theorem oddChkP_seventy_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 9) :
    syrFuelUnif 71 true x 7 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 2 1 4 x (by decide) oddChkP_seventy_one_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`71x + 1, m = 2`: EMPTY (`False`)** -/
theorem seventy_one_plus_m2_empty (C : AxbMCycle 71 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_one_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 5057609900) (Tcert := 9) (by decide) (by decide) C i₀ hmin
    fp_ratio_71 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_seventy_one_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_seventy_one_m2_0 : checkFPMinusTree 2 6149747119504 6149747119505 38114616688 6 1 55 = true := rfl
private theorem fpChkM_seventy_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 55) :
    fpGapOkMinus 2 6149747119504 6149747119505 38114616688 k := by
  exact checkFPMinusTree_mem_local 6 1 55 k (by decide) fpChkM_seventy_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_seventy_one_m2_0 : checkOddTreeFuel 71 false false 2 8 0 1 1 = true := rfl
private theorem oddChkM_seventy_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 71 false x 8 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_seventy_one_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`71x - 1, m = 2`: EMPTY (`False`)** -/
theorem seventy_one_minus_m2_empty (C : AxbMCycle 71 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_one_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 38114616688) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_71 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_seventy_one_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem seventy_one_m3_D :
    ∑ j ∈ Finset.range 3, (((4262679877041315421329454532513034096759576532 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4497 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_seventy_one_m3 :
    checkFareyChain 3 4497 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4262679877041315421329454532513034096759576519 4262679877041315421329454532513034096759576532 (2 ^ 61 - 1) 584
      [(5138, 12270861779332599094, 1995344124055775619, 4121785999672062029, 670236664951524425, 457, 440),
       (754, 18234, 2965, 15811, 2571, 66, 67),
       (585, 2423, 394, 3696, 601, 52, 45)] = true := rfl

private theorem seventy_one_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 71 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 584 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log71_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact seventy_one_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 71) (m := 3) (Dnum := 4497) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log71_45 hD_bound
    [(5138, 12270861779332599094, 1995344124055775619, 4121785999672062029, 670236664951524425, 457, 440),
       (754, 18234, 2965, 15811, 2571, 66, 67),
       (585, 2423, 394, 3696, 601, 52, 45)] (2 ^ 61 - 1) 584 fareyChk_seventy_one_m3 (by omega)

private theorem fpChkP_seventy_one_m3_0 : checkFPPlusTree 3 6149747119504 6149747119505 2346262465 10 1 584 = true := rfl
private theorem fpChkP_seventy_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 584) :
    fpGapOkPlus 3 6149747119504 6149747119505 2346262465 k := by
  exact checkFPPlusTree_mem_local 10 1 584 k (by decide) fpChkP_seventy_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_seventy_one_m3_0 : checkOddTreeFuel 71 true false 3 16 4 1 13 = true := rfl
private theorem oddChkP_seventy_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 27) :
    syrFuelUnif 71 true x 16 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 13 x (by decide) oddChkP_seventy_one_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`71x + 1, m = 3`: EMPTY (`False`)** -/
theorem seventy_one_plus_m3_empty (C : AxbMCycle 71 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_one_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 2346262465) (Tcert := 27) (by decide) (by decide) C i₀ hmin
    fp_ratio_71 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_seventy_one_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_seventy_one_m3_0 : checkFPMinusTree 3 6149747119504 6149747119505 365084576 10 1 584 = true := rfl
private theorem fpChkM_seventy_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 584) :
    fpGapOkMinus 3 6149747119504 6149747119505 365084576 k := by
  exact checkFPMinusTree_mem_local 10 1 584 k (by decide) fpChkM_seventy_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_seventy_one_m3_0 : checkOddTreeFuel 71 false false 3 18 7 1 86 = true := rfl
private theorem oddChkM_seventy_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 172) :
    syrFuelUnif 71 false x 18 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 86 x (by decide) oddChkM_seventy_one_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`71x - 1, m = 3`: EMPTY (`False`)** -/
theorem seventy_one_minus_m3_empty (C : AxbMCycle 71 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_one_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 365084576) (Tcert := 172) (by decide) (by decide) C i₀ hmin
    fp_ratio_71 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_seventy_one_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem seventy_three_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 73 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 5 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log73_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 73) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4290459441148391129092108857438542570904752840 4290459441148391129092108857438542570904752849 (2 ^ 61 - 1) 5
      [(120, 8690697851813201879, 1404029753855526240, 13396772220430404118, 2164321798298982361, 461, 472),
       (12, 359, 58, 489, 79, 38, 46),
       (6, 68, 11, 31, 5, 20, 19)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log73_45 hD_bound
    [(120, 8690697851813201879, 1404029753855526240, 13396772220430404118, 2164321798298982361, 461, 472),
       (12, 359, 58, 489, 79, 38, 46),
       (6, 68, 11, 31, 5, 20, 19)] (2 ^ 61 - 1) 5 hchk (by omega)

private theorem fpChkP_seventy_three_m1_0 : checkFPPlusTree 1 6189824558880 6189824558881 50877205595 3 1 5 = true := rfl
private theorem fpChkP_seventy_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkPlus 1 6189824558880 6189824558881 50877205595 k := by
  exact checkFPPlusTree_mem_local 3 1 5 k (by decide) fpChkP_seventy_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`73x + 1, m = 1`: EMPTY (`False`)** -/
theorem seventy_three_plus_m1_empty (C : AxbMCycle 73 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_three_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 50877205595) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_73 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_seventy_three_m1_0 : checkFPMinusTree 1 6189824558880 6189824558881 189824558880 3 1 5 = true := rfl
private theorem fpChkM_seventy_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkMinus 1 6189824558880 6189824558881 189824558880 k := by
  exact checkFPMinusTree_mem_local 3 1 5 k (by decide) fpChkM_seventy_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`73x - 1, m = 1`: EMPTY (`False`)** -/
theorem seventy_three_minus_m1_empty (C : AxbMCycle 73 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_three_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 189824558880) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_73 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem seventy_three_m2_D :
    ∑ j ∈ Finset.range 2, (((4290459441148391129092108857438542570904752849 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((719 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_seventy_three_m2 :
    checkFareyChain 2 719 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4290459441148391129092108857438542570904752840 4290459441148391129092108857438542570904752849 (2 ^ 61 - 1) 59
      [(836, 8690697851813201879, 1404029753855526240, 13396772220430404118, 2164321798298982361, 453, 465),
       (110, 3163, 511, 4989, 806, 61, 56),
       (71, 359, 58, 489, 79, 32, 39),
       (60, 359, 58, 130, 21, 33, 25)] = true := rfl

private theorem seventy_three_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 73 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 59 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log73_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact seventy_three_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 73) (m := 2) (Dnum := 719) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log73_45 hD_bound
    [(836, 8690697851813201879, 1404029753855526240, 13396772220430404118, 2164321798298982361, 453, 465),
       (110, 3163, 511, 4989, 806, 61, 56),
       (71, 359, 58, 489, 79, 32, 39),
       (60, 359, 58, 130, 21, 33, 25)] (2 ^ 61 - 1) 59 fareyChk_seventy_three_m2 (by omega)

private theorem fpChkP_seventy_three_m2_0 : checkFPPlusTree 2 6189824558880 6189824558881 13684263499 6 1 59 = true := rfl
private theorem fpChkP_seventy_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 59) :
    fpGapOkPlus 2 6189824558880 6189824558881 13684263499 k := by
  exact checkFPPlusTree_mem_local 6 1 59 k (by decide) fpChkP_seventy_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_seventy_three_m2_0 : checkOddTreeFuel 73 true false 2 6 0 1 1 = true := rfl
private theorem oddChkP_seventy_three_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 73 true x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_seventy_three_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`73x + 1, m = 2`: EMPTY (`False`)** -/
theorem seventy_three_plus_m2_empty (C : AxbMCycle 73 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_three_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 13684263499) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_73 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_seventy_three_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_seventy_three_m2_0 : checkFPMinusTree 2 6189824558880 6189824558881 9824415040 6 1 59 = true := rfl
private theorem fpChkM_seventy_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 59) :
    fpGapOkMinus 2 6189824558880 6189824558881 9824415040 k := by
  exact checkFPMinusTree_mem_local 6 1 59 k (by decide) fpChkM_seventy_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_seventy_three_m2_0 : checkOddTreeFuel 73 false false 2 4 1 1 2 = true := rfl
private theorem oddChkM_seventy_three_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 5) :
    syrFuelUnif 73 false x 4 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkM_seventy_three_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`73x - 1, m = 2`: EMPTY (`False`)** -/
theorem seventy_three_minus_m2_empty (C : AxbMCycle 73 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_three_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 9824415040) (Tcert := 5) (by decide) (by decide) C i₀ hmin
    fp_ratio_73 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_seventy_three_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem seventy_three_m3_D :
    ∑ j ∈ Finset.range 3, (((4290459441148391129092108857438542570904752849 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4551 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_seventy_three_m3 :
    checkFareyChain 3 4551 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4290459441148391129092108857438542570904752840 4290459441148391129092108857438542570904752849 (2 ^ 61 - 1) 614
      [(5196, 8690697851813201879, 1404029753855526240, 13396772220430404118, 2164321798298982361, 445, 456),
       (956, 20804, 3361, 17641, 2850, 62, 84),
       (615, 3163, 511, 4989, 806, 54, 48)] = true := rfl

private theorem seventy_three_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 73 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 614 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log73_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact seventy_three_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 73) (m := 3) (Dnum := 4551) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log73_45 hD_bound
    [(5196, 8690697851813201879, 1404029753855526240, 13396772220430404118, 2164321798298982361, 445, 456),
       (956, 20804, 3361, 17641, 2850, 62, 84),
       (615, 3163, 511, 4989, 806, 54, 48)] (2 ^ 61 - 1) 614 fareyChk_seventy_three_m3 (by omega)

private theorem fpChkP_seventy_three_m3_0 : checkFPPlusTree 3 6189824558880 6189824558881 1755130105 10 1 614 = true := rfl
private theorem fpChkP_seventy_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 614) :
    fpGapOkPlus 3 6189824558880 6189824558881 1755130105 k := by
  exact checkFPPlusTree_mem_local 10 1 614 k (by decide) fpChkP_seventy_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_seventy_three_m3_0 : checkOddTreeFuel 73 true false 3 12 5 1 17 = true := rfl
private theorem oddChkP_seventy_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 35) :
    syrFuelUnif 73 true x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 17 x (by decide) oddChkP_seventy_three_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`73x + 1, m = 3`: EMPTY (`False`)** -/
theorem seventy_three_plus_m3_empty (C : AxbMCycle 73 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_three_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1755130105) (Tcert := 35) (by decide) (by decide) C i₀ hmin
    fp_ratio_73 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_seventy_three_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_seventy_three_m3_0 : checkFPMinusTree 3 6189824558880 6189824558881 349587680 10 1 614 = true := rfl
private theorem fpChkM_seventy_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 614) :
    fpGapOkMinus 3 6189824558880 6189824558881 349587680 k := by
  exact checkFPMinusTree_mem_local 10 1 614 k (by decide) fpChkM_seventy_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_seventy_three_m3_0 : checkOddTreeFuel 73 false false 3 14 7 1 87 = true := rfl
private theorem oddChkM_seventy_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 175) :
    syrFuelUnif 73 false x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 87 x (by decide) oddChkM_seventy_three_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`73x - 1, m = 3`: EMPTY (`False`)** -/
theorem seventy_three_minus_m3_empty (C : AxbMCycle 73 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_three_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 349587680) (Tcert := 175) (by decide) (by decide) C i₀ hmin
    fp_ratio_73 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_seventy_three_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem seventy_five_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 75 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 4 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log75_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 75) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4317488113536310440596763903374900983698693253 4317488113536310440596763903374900983698693272 (2 ^ 61 - 1) 4
      [(116, 15222289574773494251, 2443848557993849149, 2163334343199201906, 347310533616925243, 457, 457),
       (11, 218, 35, 517, 83, 37, 42),
       (6, 56, 9, 25, 4, 21, 15),
       (5, 31, 5, 25, 4, 14, 16)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log75_45 hD_bound
    [(116, 15222289574773494251, 2443848557993849149, 2163334343199201906, 347310533616925243, 457, 457),
       (11, 218, 35, 517, 83, 37, 42),
       (6, 56, 9, 25, 4, 21, 15),
       (5, 31, 5, 25, 4, 14, 16)] (2 ^ 61 - 1) 4 hchk (by omega)

private theorem fpChkP_seventy_five_m1_0 : checkFPPlusTree 1 6228818690495 6228818690496 84725238016 2 1 4 = true := rfl
private theorem fpChkP_seventy_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkPlus 1 6228818690495 6228818690496 84725238016 k := by
  exact checkFPPlusTree_mem_local 2 1 4 k (by decide) fpChkP_seventy_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`75x + 1, m = 1`: EMPTY (`False`)** -/
theorem seventy_five_plus_m1_empty (C : AxbMCycle 75 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_five_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 84725238016) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_75 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_seventy_five_m1_0 : checkFPMinusTree 1 6228818690495 6228818690496 228818690495 2 1 4 = true := rfl
private theorem fpChkM_seventy_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkMinus 1 6228818690495 6228818690496 228818690495 k := by
  exact checkFPMinusTree_mem_local 2 1 4 k (by decide) fpChkM_seventy_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`75x - 1, m = 1`: EMPTY (`False`)** -/
theorem seventy_five_minus_m1_empty (C : AxbMCycle 75 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_five_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 228818690495) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_75 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem seventy_five_m2_D :
    ∑ j ∈ Finset.range 2, (((4317488113536310440596763903374900983698693272 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((723 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_seventy_five_m2 :
    checkFareyChain 2 723 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4317488113536310440596763903374900983698693253 4317488113536310440596763903374900983698693272 (2 ^ 61 - 1) 56
      [(812, 15222289574773494251, 2443848557993849149, 2163334343199201906, 347310533616925243, 449, 449),
       (93, 735, 118, 4927, 791, 51, 50),
       (66, 218, 35, 517, 83, 30, 36),
       (57, 218, 35, 299, 48, 31, 29)] = true := rfl

private theorem seventy_five_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 75 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 56 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log75_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact seventy_five_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 75) (m := 2) (Dnum := 723) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log75_45 hD_bound
    [(812, 15222289574773494251, 2443848557993849149, 2163334343199201906, 347310533616925243, 449, 449),
       (93, 735, 118, 4927, 791, 51, 50),
       (66, 218, 35, 517, 83, 30, 36),
       (57, 218, 35, 299, 48, 31, 29)] (2 ^ 61 - 1) 56 fareyChk_seventy_five_m2 (by omega)

private theorem fpChkP_seventy_five_m2_0 : checkFPPlusTree 2 6228818690495 6228818690496 16702856192 6 1 56 = true := rfl
private theorem fpChkP_seventy_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 56) :
    fpGapOkPlus 2 6228818690495 6228818690496 16702856192 k := by
  exact checkFPPlusTree_mem_local 6 1 56 k (by decide) fpChkP_seventy_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_seventy_five_m2_0 : checkOddTreeFuel 75 true true 2 4 0 1 1 = true := rfl
private theorem oddChkP_seventy_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 75 true x 4 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_seventy_five_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`75x + 1, m = 2`: EMPTY (`False`)** -/
theorem seventy_five_plus_m2_empty (C : AxbMCycle 75 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_five_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 16702856192) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_75 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_seventy_five_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_seventy_five_m2_0 : checkFPMinusTree 2 6228818690495 6228818690496 8654167325 6 1 56 = true := rfl
private theorem fpChkM_seventy_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 56) :
    fpGapOkMinus 2 6228818690495 6228818690496 8654167325 k := by
  exact checkFPMinusTree_mem_local 6 1 56 k (by decide) fpChkM_seventy_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_seventy_five_m2_0 : checkOddTreeFuel 75 false true 2 5 1 1 2 = true := rfl
private theorem oddChkM_seventy_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 5) :
    syrFuelUnif 75 false x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkM_seventy_five_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`75x - 1, m = 2`: EMPTY (`False`)** -/
theorem seventy_five_minus_m2_empty (C : AxbMCycle 75 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_five_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 8654167325) (Tcert := 5) (by decide) (by decide) C i₀ hmin
    fp_ratio_75 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_seventy_five_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem seventy_five_m3_D :
    ∑ j ∈ Finset.range 3, (((4317488113536310440596763903374900983698693272 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4603 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_seventy_five_m3 :
    checkFareyChain 3 4603 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4317488113536310440596763903374900983698693253 4317488113536310440596763903374900983698693272 (2 ^ 61 - 1) 494
      [(5075, 15222289574773494251, 2443848557993849149, 2163334343199201906, 347310533616925243, 441, 441),
       (852, 30951, 4969, 10072, 1617, 74, 62),
       (495, 735, 118, 4927, 791, 43, 43)] = true := rfl

private theorem seventy_five_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 75 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 494 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log75_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact seventy_five_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 75) (m := 3) (Dnum := 4603) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log75_45 hD_bound
    [(5075, 15222289574773494251, 2443848557993849149, 2163334343199201906, 347310533616925243, 441, 441),
       (852, 30951, 4969, 10072, 1617, 74, 62),
       (495, 735, 118, 4927, 791, 43, 43)] (2 ^ 61 - 1) 494 fareyChk_seventy_five_m3 (by omega)

private theorem fpChkP_seventy_five_m3_0 : checkFPPlusTree 3 6228818690495 6228818690496 6232253248 9 1 494 = true := rfl
private theorem fpChkP_seventy_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 494) :
    fpGapOkPlus 3 6228818690495 6228818690496 6232253248 k := by
  exact checkFPPlusTree_mem_local 9 1 494 k (by decide) fpChkP_seventy_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_seventy_five_m3_0 : checkOddTreeFuel 75 true true 3 12 3 1 5 = true := rfl
private theorem oddChkP_seventy_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 10) :
    syrFuelUnif 75 true x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 5 x (by decide) oddChkP_seventy_five_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`75x + 1, m = 3`: EMPTY (`False`)** -/
theorem seventy_five_plus_m3_empty (C : AxbMCycle 75 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_five_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 6232253248) (Tcert := 10) (by decide) (by decide) C i₀ hmin
    fp_ratio_75 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_seventy_five_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_seventy_five_m3_0 : checkFPMinusTree 3 6228818690495 6228818690496 605478410 9 1 494 = true := rfl
private theorem fpChkM_seventy_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 494) :
    fpGapOkMinus 3 6228818690495 6228818690496 605478410 k := by
  exact checkFPMinusTree_mem_local 9 1 494 k (by decide) fpChkM_seventy_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_seventy_five_m3_0 : checkOddTreeFuel 75 false true 3 12 6 1 49 = true := rfl
private theorem oddChkM_seventy_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 98) :
    syrFuelUnif 75 false x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 49 x (by decide) oddChkM_seventy_five_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`75x - 1, m = 3`: EMPTY (`False`)** -/
theorem seventy_five_minus_m3_empty (C : AxbMCycle 75 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_five_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 605478410) (Tcert := 98) (by decide) (by decide) C i₀ hmin
    fp_ratio_75 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_seventy_five_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem seventy_seven_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 77 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 4 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log77_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 77) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4343805421853683849167296321408309029458791574 4343805421853683849167296321408309029458791589 (2 ^ 61 - 1) 4
      [(120, 8091246447794563097, 1291131650208936900, 7455781462434363191, 1189729602886333267, 456, 474),
       (11, 94, 15, 1761, 281, 41, 41),
       (5, 25, 4, 44, 7, 17, 17)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log77_45 hD_bound
    [(120, 8091246447794563097, 1291131650208936900, 7455781462434363191, 1189729602886333267, 456, 474),
       (11, 94, 15, 1761, 281, 41, 41),
       (5, 25, 4, 44, 7, 17, 17)] (2 ^ 61 - 1) 4 hchk (by omega)

private theorem fpChkP_seventy_seven_m1_0 : checkFPPlusTree 1 6266786540694 6266786540695 199640377915 2 1 4 = true := rfl
private theorem fpChkP_seventy_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkPlus 1 6266786540694 6266786540695 199640377915 k := by
  exact checkFPPlusTree_mem_local 2 1 4 k (by decide) fpChkP_seventy_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`77x + 1, m = 1`: EMPTY (`False`)** -/
theorem seventy_seven_plus_m1_empty (C : AxbMCycle 77 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_seven_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 199640377915) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_77 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_seventy_seven_m1_0 : checkFPMinusTree 1 6266786540694 6266786540695 67146162776 2 1 4 = true := rfl
private theorem fpChkM_seventy_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkMinus 1 6266786540694 6266786540695 67146162776 k := by
  exact checkFPMinusTree_mem_local 2 1 4 k (by decide) fpChkM_seventy_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`77x - 1, m = 1`: EMPTY (`False`)** -/
theorem seventy_seven_minus_m1_empty (C : AxbMCycle 77 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_seven_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 67146162776) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_77 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem seventy_seven_m2_D :
    ∑ j ∈ Finset.range 2, (((4343805421853683849167296321408309029458791589 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((727 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_seventy_seven_m2 :
    checkFareyChain 2 727 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4343805421853683849167296321408309029458791574 4343805421853683849167296321408309029458791589 (2 ^ 61 - 1) 63
      [(849, 8091246447794563097, 1291131650208936900, 7455781462434363191, 1189729602886333267, 449, 467),
       (108, 3547, 566, 3453, 551, 55, 59),
       (64, 94, 15, 1761, 281, 35, 35)] = true := rfl

private theorem seventy_seven_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 77 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 63 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log77_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact seventy_seven_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 77) (m := 2) (Dnum := 727) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log77_45 hD_bound
    [(849, 8091246447794563097, 1291131650208936900, 7455781462434363191, 1189729602886333267, 449, 467),
       (108, 3547, 566, 3453, 551, 55, 59),
       (64, 94, 15, 1761, 281, 35, 35)] (2 ^ 61 - 1) 63 fareyChk_seventy_seven_m2 (by omega)

private theorem fpChkP_seventy_seven_m2_0 : checkFPPlusTree 2 6266786540694 6266786540695 59953721080 6 1 63 = true := rfl
private theorem fpChkP_seventy_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 63) :
    fpGapOkPlus 2 6266786540694 6266786540695 59953721080 k := by
  exact checkFPPlusTree_mem_local 6 1 63 k (by decide) fpChkP_seventy_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`77x + 1, m = 2`: EMPTY (`False`)** -/
theorem seventy_seven_plus_m2_empty (C : AxbMCycle 77 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_seven_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 59953721080) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_77 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_seventy_seven_m2_0 : checkFPMinusTree 2 6266786540694 6266786540695 1798110410 6 1 63 = true := rfl
private theorem fpChkM_seventy_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 63) :
    fpGapOkMinus 2 6266786540694 6266786540695 1798110410 k := by
  exact checkFPMinusTree_mem_local 6 1 63 k (by decide) fpChkM_seventy_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_seventy_seven_m2_0 : checkOddTreeFuel 77 false false 2 12 4 1 11 = true := rfl
private theorem oddChkM_seventy_seven_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 22) :
    syrFuelUnif 77 false x 12 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 11 x (by decide) oddChkM_seventy_seven_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`77x - 1, m = 2`: EMPTY (`False`)** -/
theorem seventy_seven_minus_m2_empty (C : AxbMCycle 77 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_seven_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 1798110410) (Tcert := 22) (by decide) (by decide) C i₀ hmin
    fp_ratio_77 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_seventy_seven_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem seventy_seven_m3_D :
    ∑ j ∈ Finset.range 3, (((4343805421853683849167296321408309029458791589 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4654 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_seventy_seven_m3 :
    checkFareyChain 3 4654 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4343805421853683849167296321408309029458791574 4343805421853683849167296321408309029458791589 (2 ^ 61 - 1) 593
      [(5341, 8091246447794563097, 1291131650208936900, 7455781462434363191, 1189729602886333267, 441, 459),
       (815, 27906, 4453, 10453, 1668, 63, 70),
       (594, 3547, 566, 3453, 551, 48, 51)] = true := rfl

private theorem seventy_seven_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 77 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 593 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log77_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact seventy_seven_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 77) (m := 3) (Dnum := 4654) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log77_45 hD_bound
    [(5341, 8091246447794563097, 1291131650208936900, 7455781462434363191, 1189729602886333267, 441, 459),
       (815, 27906, 4453, 10453, 1668, 63, 70),
       (594, 3547, 566, 3453, 551, 48, 51)] (2 ^ 61 - 1) 593 fareyChk_seventy_seven_m3 (by omega)

private theorem fpChkP_seventy_seven_m3_0 : checkFPPlusTree 3 6266786540694 6266786540695 616077055 10 1 593 = true := rfl
private theorem fpChkP_seventy_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 593) :
    fpGapOkPlus 3 6266786540694 6266786540695 616077055 k := by
  exact checkFPPlusTree_mem_local 10 1 593 k (by decide) fpChkP_seventy_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_seventy_seven_m3_0 : checkOddTreeFuel 77 true false 3 11 6 1 47 = true := rfl
private theorem oddChkP_seventy_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 94) :
    syrFuelUnif 77 true x 11 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 47 x (by decide) oddChkP_seventy_seven_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`77x + 1, m = 3`: EMPTY (`False`)** -/
theorem seventy_seven_plus_m3_empty (C : AxbMCycle 77 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_seven_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 616077055) (Tcert := 94) (by decide) (by decide) C i₀ hmin
    fp_ratio_77 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_seventy_seven_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_seventy_seven_m3_0 : checkFPMinusTree 3 6266786540694 6266786540695 1182032804 10 1 593 = true := rfl
private theorem fpChkM_seventy_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 593) :
    fpGapOkMinus 3 6266786540694 6266786540695 1182032804 k := by
  exact checkFPMinusTree_mem_local 10 1 593 k (by decide) fpChkM_seventy_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_seventy_seven_m3_0 : checkOddTreeFuel 77 false false 3 14 5 1 24 = true := rfl
private theorem oddChkM_seventy_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 49) :
    syrFuelUnif 77 false x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 24 x (by decide) oddChkM_seventy_seven_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`77x - 1, m = 3`: EMPTY (`False`)** -/
theorem seventy_seven_minus_m3_empty (C : AxbMCycle 77 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_seven_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 1182032804) (Tcert := 49) (by decide) (by decide) C i₀ hmin
    fp_ratio_77 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_seventy_seven_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem seventy_nine_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 79 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log79_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 79) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4369447852467021494172945541481410922173541217 4369447852467021494172945541481410922173541230 (2 ^ 61 - 1) 3
      [(122, 8383142310271896352, 1329859435973577163, 7875913952262106403, 1249395286239868894, 456, 481),
       (13, 353, 56, 498, 79, 37, 51),
       (7, 63, 10, 19, 3, 24, 12),
       (4, 25, 4, 19, 3, 11, 15)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log79_45 hD_bound
    [(122, 8383142310271896352, 1329859435973577163, 7875913952262106403, 1249395286239868894, 456, 481),
       (13, 353, 56, 498, 79, 37, 51),
       (7, 63, 10, 19, 3, 24, 12),
       (4, 25, 4, 19, 3, 11, 15)] (2 ^ 61 - 1) 3 hchk (by omega)

private theorem fpChkP_seventy_nine_m1_0 : checkFPPlusTree 1 6303780748177 6303780748178 88657755466 2 1 3 = true := rfl
private theorem fpChkP_seventy_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkPlus 1 6303780748177 6303780748178 88657755466 k := by
  exact checkFPPlusTree_mem_local 2 1 3 k (by decide) fpChkP_seventy_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`79x + 1, m = 1`: EMPTY (`False`)** -/
theorem seventy_nine_plus_m1_empty (C : AxbMCycle 79 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_nine_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 88657755466) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_79 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_seventy_nine_m1_0 : checkFPMinusTree 1 6303780748177 6303780748178 303780748177 2 1 3 = true := rfl
private theorem fpChkM_seventy_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkMinus 1 6303780748177 6303780748178 303780748177 k := by
  exact checkFPMinusTree_mem_local 2 1 3 k (by decide) fpChkM_seventy_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`79x - 1, m = 1`: EMPTY (`False`)** -/
theorem seventy_nine_minus_m1_empty (C : AxbMCycle 79 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_nine_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 303780748177) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_79 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem seventy_nine_m2_D :
    ∑ j ∈ Finset.range 2, (((4369447852467021494172945541481410922173541230 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((731 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_seventy_nine_m2 :
    checkFareyChain 2 731 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4369447852467021494172945541481410922173541217 4369447852467021494172945541481410922173541230 (2 ^ 61 - 1) 82
      [(867, 8383142310271896352, 1329859435973577163, 7875913952262106403, 1249395286239868894, 449, 474),
       (123, 4337, 688, 4835, 767, 56, 67),
       (83, 353, 56, 498, 79, 30, 45)] = true := rfl

private theorem seventy_nine_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 79 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 82 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log79_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact seventy_nine_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 79) (m := 2) (Dnum := 731) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log79_45 hD_bound
    [(867, 8383142310271896352, 1329859435973577163, 7875913952262106403, 1249395286239868894, 449, 474),
       (123, 4337, 688, 4835, 767, 56, 67),
       (83, 353, 56, 498, 79, 30, 45)] (2 ^ 61 - 1) 82 fareyChk_seventy_nine_m2 (by omega)

private theorem fpChkP_seventy_nine_m2_0 : checkFPPlusTree 2 6303780748177 6303780748178 1320893938 7 1 82 = true := rfl
private theorem fpChkP_seventy_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 82) :
    fpGapOkPlus 2 6303780748177 6303780748178 1320893938 k := by
  exact checkFPPlusTree_mem_local 7 1 82 k (by decide) fpChkP_seventy_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_seventy_nine_m2_0 : checkOddTreeFuel 79 true false 2 9 4 1 14 = true := rfl
private theorem oddChkP_seventy_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 29) :
    syrFuelUnif 79 true x 9 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 14 x (by decide) oddChkP_seventy_nine_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`79x + 1, m = 2`: EMPTY (`False`)** -/
theorem seventy_nine_plus_m2_empty (C : AxbMCycle 79 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_nine_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1320893938) (Tcert := 29) (by decide) (by decide) C i₀ hmin
    fp_ratio_79 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_seventy_nine_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_seventy_nine_m2_0 : checkFPMinusTree 2 6303780748177 6303780748178 11721897912 7 1 82 = true := rfl
private theorem fpChkM_seventy_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 82) :
    fpGapOkMinus 2 6303780748177 6303780748178 11721897912 k := by
  exact checkFPMinusTree_mem_local 7 1 82 k (by decide) fpChkM_seventy_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_seventy_nine_m2_0 : checkOddTreeFuel 79 false false 2 5 1 1 2 = true := rfl
private theorem oddChkM_seventy_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 4) :
    syrFuelUnif 79 false x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkM_seventy_nine_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`79x - 1, m = 2`: EMPTY (`False`)** -/
theorem seventy_nine_minus_m2_empty (C : AxbMCycle 79 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_nine_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 11721897912) (Tcert := 4) (by decide) (by decide) C i₀ hmin
    fp_ratio_79 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_seventy_nine_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem seventy_nine_m3_D :
    ∑ j ∈ Finset.range 3, (((4369447852467021494172945541481410922173541230 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4705 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_seventy_nine_m3 :
    checkFareyChain 3 4705 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4369447852467021494172945541481410922173541217 4369447852467021494172945541481410922173541230 (2 ^ 61 - 1) 494
      [(5482, 8383142310271896352, 1329859435973577163, 7875913952262106403, 1249395286239868894, 441, 466),
       (824, 33347, 5290, 4835, 767, 70, 59),
       (706, 4337, 688, 4835, 767, 48, 60),
       (577, 4337, 688, 498, 79, 49, 36),
       (495, 3341, 530, 498, 79, 42, 37)] = true := rfl

private theorem seventy_nine_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 79 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 494 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log79_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact seventy_nine_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 79) (m := 3) (Dnum := 4705) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log79_45 hD_bound
    [(5482, 8383142310271896352, 1329859435973577163, 7875913952262106403, 1249395286239868894, 441, 466),
       (824, 33347, 5290, 4835, 767, 70, 59),
       (706, 4337, 688, 4835, 767, 48, 60),
       (577, 4337, 688, 498, 79, 49, 36),
       (495, 3341, 530, 498, 79, 42, 37)] (2 ^ 61 - 1) 494 fareyChk_seventy_nine_m3 (by omega)

private theorem fpChkP_seventy_nine_m3_0 : checkFPPlusTree 3 6303780748177 6303780748178 1320893938 9 1 494 = true := rfl
private theorem fpChkP_seventy_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 494) :
    fpGapOkPlus 3 6303780748177 6303780748178 1320893938 k := by
  exact checkFPPlusTree_mem_local 9 1 494 k (by decide) fpChkP_seventy_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_seventy_nine_m3_0 : checkOddTreeFuel 79 true false 3 12 5 1 21 = true := rfl
private theorem oddChkP_seventy_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 43) :
    syrFuelUnif 79 true x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 21 x (by decide) oddChkP_seventy_nine_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`79x + 1, m = 3`: EMPTY (`False`)** -/
theorem seventy_nine_plus_m3_empty (C : AxbMCycle 79 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_nine_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventy_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1320893938) (Tcert := 43) (by decide) (by decide) C i₀ hmin
    fp_ratio_79 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_seventy_nine_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_seventy_nine_m3_0 : checkFPMinusTree 3 6303780748177 6303780748178 5117427827 9 1 494 = true := rfl
private theorem fpChkM_seventy_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 494) :
    fpGapOkMinus 3 6303780748177 6303780748178 5117427827 k := by
  exact checkFPMinusTree_mem_local 9 1 494 k (by decide) fpChkM_seventy_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_seventy_nine_m3_0 : checkOddTreeFuel 79 false false 3 10 3 1 5 = true := rfl
private theorem oddChkM_seventy_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 11) :
    syrFuelUnif 79 false x 10 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 5 x (by decide) oddChkM_seventy_nine_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`79x - 1, m = 3`: EMPTY (`False`)** -/
theorem seventy_nine_minus_m3_empty (C : AxbMCycle 79 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventy_nine_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_seventy_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 5117427827) (Tcert := 11) (by decide) (by decide) C i₀ hmin
    fp_ratio_79 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_seventy_nine_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem eighty_one_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 81 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 5 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log81_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 81) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4394449154672438765580980947690102818589962228 4394449154672438765580980947690102818589962232 (2 ^ 61 - 1) 5
      [(120, 12188873765391887006, 1922580780278076445, 7354673373747273033, 1160070564824231614, 458, 473),
       (12, 653, 103, 317, 50, 46, 39),
       (6, 19, 3, 70, 11, 21, 14)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log81_45 hD_bound
    [(120, 12188873765391887006, 1922580780278076445, 7354673373747273033, 1160070564824231614, 458, 473),
       (12, 653, 103, 317, 50, 46, 39),
       (6, 19, 3, 70, 11, 21, 14)] (2 ^ 61 - 1) 5 hchk (by omega)

private theorem fpChkP_eighty_one_m1_0 : checkFPPlusTree 1 6339850002884 6339850002885 300749985575 3 1 5 = true := rfl
private theorem fpChkP_eighty_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkPlus 1 6339850002884 6339850002885 300749985575 k := by
  exact checkFPPlusTree_mem_local 3 1 5 k (by decide) fpChkP_eighty_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`81x + 1, m = 1`: EMPTY (`False`)** -/
theorem eighty_one_plus_m1_empty (C : AxbMCycle 81 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_one_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 300749985575) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_81 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_eighty_one_m1_0 : checkFPMinusTree 1 6339850002884 6339850002885 19550008652 3 1 5 = true := rfl
private theorem fpChkM_eighty_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkMinus 1 6339850002884 6339850002885 19550008652 k := by
  exact checkFPMinusTree_mem_local 3 1 5 k (by decide) fpChkM_eighty_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`81x - 1, m = 1`: EMPTY (`False`)** -/
theorem eighty_one_minus_m1_empty (C : AxbMCycle 81 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_one_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 19550008652) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_81 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem eighty_one_m2_D :
    ∑ j ∈ Finset.range 2, (((4394449154672438765580980947690102818589962232 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((734 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_eighty_one_m2 :
    checkFareyChain 2 734 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4394449154672438765580980947690102818589962228 4394449154672438765580980947690102818589962232 (2 ^ 61 - 1) 62
      [(856, 12188873765391887006, 1922580780278076445, 7354673373747273033, 1160070564824231614, 451, 466),
       (118, 4216, 665, 2593, 409, 64, 52),
       (74, 653, 103, 317, 50, 40, 33),
       (63, 336, 53, 317, 50, 31, 34)] = true := rfl

private theorem eighty_one_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 81 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 62 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log81_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact eighty_one_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 81) (m := 2) (Dnum := 734) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log81_45 hD_bound
    [(856, 12188873765391887006, 1922580780278076445, 7354673373747273033, 1160070564824231614, 451, 466),
       (118, 4216, 665, 2593, 409, 64, 52),
       (74, 653, 103, 317, 50, 40, 33),
       (63, 336, 53, 317, 50, 31, 34)] (2 ^ 61 - 1) 62 fareyChk_eighty_one_m2 (by omega)

private theorem fpChkP_eighty_one_m2_0 : checkFPPlusTree 2 6339850002884 6339850002885 7499855750 6 1 62 = true := rfl
private theorem fpChkP_eighty_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 62) :
    fpGapOkPlus 2 6339850002884 6339850002885 7499855750 k := by
  exact checkFPPlusTree_mem_local 6 1 62 k (by decide) fpChkP_eighty_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_eighty_one_m2_0 : checkOddTreeFuel 81 true true 2 6 1 1 2 = true := rfl
private theorem oddChkP_eighty_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 5) :
    syrFuelUnif 81 true x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkP_eighty_one_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`81x + 1, m = 2`: EMPTY (`False`)** -/
theorem eighty_one_plus_m2_empty (C : AxbMCycle 81 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_one_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 7499855750) (Tcert := 5) (by decide) (by decide) C i₀ hmin
    fp_ratio_81 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_eighty_one_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_eighty_one_m2_0 : checkFPMinusTree 2 6339850002884 6339850002885 12050152852 6 1 62 = true := rfl
private theorem fpChkM_eighty_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 62) :
    fpGapOkMinus 2 6339850002884 6339850002885 12050152852 k := by
  exact checkFPMinusTree_mem_local 6 1 62 k (by decide) fpChkM_eighty_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_eighty_one_m2_0 : checkOddTreeFuel 81 false true 2 3 1 1 2 = true := rfl
private theorem oddChkM_eighty_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 4) :
    syrFuelUnif 81 false x 3 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkM_eighty_one_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`81x - 1, m = 2`: EMPTY (`False`)** -/
theorem eighty_one_minus_m2_empty (C : AxbMCycle 81 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_one_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 12050152852) (Tcert := 4) (by decide) (by decide) C i₀ hmin
    fp_ratio_81 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_eighty_one_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem eighty_one_m3_D :
    ∑ j ∈ Finset.range 3, (((4394449154672438765580980947690102818589962232 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4754 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_eighty_one_m3 :
    checkFareyChain 3 4754 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4394449154672438765580980947690102818589962228 4394449154672438765580980947690102818589962232 (2 ^ 61 - 1) 677
      [(5432, 12188873765391887006, 1922580780278076445, 7354673373747273033, 1160070564824231614, 443, 457),
       (844, 27889, 4399, 23673, 3734, 69, 71),
       (678, 4216, 665, 2593, 409, 57, 44)] = true := rfl

private theorem eighty_one_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 81 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 677 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log81_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact eighty_one_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 81) (m := 3) (Dnum := 4754) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log81_45 hD_bound
    [(5432, 12188873765391887006, 1922580780278076445, 7354673373747273033, 1160070564824231614, 443, 457),
       (844, 27889, 4399, 23673, 3734, 69, 71),
       (678, 4216, 665, 2593, 409, 57, 44)] (2 ^ 61 - 1) 677 fareyChk_eighty_one_m3 (by omega)

private theorem fpChkP_eighty_one_m3_0 : checkFPPlusTree 3 6339850002884 6339850002885 1348820035 10 1 677 = true := rfl
private theorem fpChkP_eighty_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 677) :
    fpGapOkPlus 3 6339850002884 6339850002885 1348820035 k := by
  exact checkFPPlusTree_mem_local 10 1 677 k (by decide) fpChkP_eighty_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_eighty_one_m3_0 : checkOddTreeFuel 81 true true 3 16 5 1 20 = true := rfl
private theorem oddChkP_eighty_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 41) :
    syrFuelUnif 81 true x 16 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 20 x (by decide) oddChkP_eighty_one_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`81x + 1, m = 3`: EMPTY (`False`)** -/
theorem eighty_one_plus_m3_empty (C : AxbMCycle 81 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_one_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1348820035) (Tcert := 41) (by decide) (by decide) C i₀ hmin
    fp_ratio_81 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_eighty_one_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_eighty_one_m3_0 : checkFPMinusTree 3 6339850002884 6339850002885 251917860 10 1 677 = true := rfl
private theorem fpChkM_eighty_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 677) :
    fpGapOkMinus 3 6339850002884 6339850002885 251917860 k := by
  exact checkFPMinusTree_mem_local 10 1 677 k (by decide) fpChkM_eighty_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_eighty_one_m3_0 : checkOddTreeFuel 81 false true 3 18 7 1 109 = true := rfl
private theorem oddChkM_eighty_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 218) :
    syrFuelUnif 81 false x 18 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 109 x (by decide) oddChkM_eighty_one_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`81x - 1, m = 3`: EMPTY (`False`)** -/
theorem eighty_one_minus_m3_empty (C : AxbMCycle 81 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_one_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 251917860) (Tcert := 218) (by decide) (by decide) C i₀ hmin
    fp_ratio_81 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_eighty_one_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem eighty_three_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 83 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 11 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log83_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 83) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4418840607796597923475472223291370453029313049 4418840607796597923475472223291370453029313062 (2 ^ 61 - 1) 11
      [(117, 11360104964771508854, 1781966227363606193, 4787308225005614847, 750945664973580805, 458, 461),
       (12, 51, 8, 10079, 1581, 47, 47)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log83_45 hD_bound
    [(117, 11360104964771508854, 1781966227363606193, 4787308225005614847, 750945664973580805, 458, 461),
       (12, 51, 8, 10079, 1581, 47, 47)] (2 ^ 61 - 1) 11 hchk (by omega)

private theorem fpChkP_eighty_three_m1_0 : checkFPPlusTree 1 6375039431346 6375039431347 124802843265 4 1 11 = true := rfl
private theorem fpChkP_eighty_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 11) :
    fpGapOkPlus 1 6375039431346 6375039431347 124802843265 k := by
  exact checkFPPlusTree_mem_local 4 1 11 k (by decide) fpChkP_eighty_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`83x + 1, m = 1`: EMPTY (`False`)** -/
theorem eighty_three_plus_m1_empty (C : AxbMCycle 83 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_three_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 124802843265) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_83 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_eighty_three_m1_0 : checkFPMinusTree 1 6375039431346 6375039431347 315450768 4 1 11 = true := rfl
private theorem fpChkM_eighty_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 11) :
    fpGapOkMinus 1 6375039431346 6375039431347 315450768 k := by
  exact checkFPMinusTree_mem_local 4 1 11 k (by decide) fpChkM_eighty_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_eighty_three_m1_0 : checkOddTreeFuel 83 false false 1 8 5 1 28 = true := rfl
private theorem oddChkM_eighty_three_m1_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 57) :
    syrFuelUnif 83 false x 8 x (1 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 28 x (by decide) oddChkM_eighty_three_m1_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`83x - 1, m = 1`: EMPTY (`False`)** -/
theorem eighty_three_minus_m1_empty (C : AxbMCycle 83 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_three_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 315450768) (Tcert := 57) (by decide) (by decide) C i₀ hmin
    fp_ratio_83 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_eighty_three_m1_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem eighty_three_m2_D :
    ∑ j ∈ Finset.range 2, (((4418840607796597923475472223291370453029313062 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((738 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_eighty_three_m2 :
    checkFareyChain 2 738 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4418840607796597923475472223291370453029313049 4418840607796597923475472223291370453029313062 (2 ^ 61 - 1) 73
      [(836, 11360104964771508854, 1781966227363606193, 4787308225005614847, 750945664973580805, 451, 453),
       (74, 51, 8, 10079, 1581, 40, 40)] = true := rfl

private theorem eighty_three_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 83 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 73 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log83_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact eighty_three_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 83) (m := 2) (Dnum := 738) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log83_45 hD_bound
    [(836, 11360104964771508854, 1781966227363606193, 4787308225005614847, 750945664973580805, 451, 453),
       (74, 51, 8, 10079, 1581, 40, 40)] (2 ^ 61 - 1) 73 fareyChk_eighty_three_m2 (by omega)

private theorem fpChkP_eighty_three_m2_0 : checkFPPlusTree 2 6375039431346 6375039431347 122279237057 7 1 73 = true := rfl
private theorem fpChkP_eighty_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 73) :
    fpGapOkPlus 2 6375039431346 6375039431347 122279237057 k := by
  exact checkFPPlusTree_mem_local 7 1 73 k (by decide) fpChkP_eighty_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`83x + 1, m = 2`: EMPTY (`False`)** -/
theorem eighty_three_plus_m2_empty (C : AxbMCycle 83 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_three_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 122279237057) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_83 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_eighty_three_m2_0 : checkFPMinusTree 2 6375039431346 6375039431347 315450768 7 1 73 = true := rfl
private theorem fpChkM_eighty_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 73) :
    fpGapOkMinus 2 6375039431346 6375039431347 315450768 k := by
  exact checkFPMinusTree_mem_local 7 1 73 k (by decide) fpChkM_eighty_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_eighty_three_m2_0 : checkOddTreeFuel 83 false false 2 13 6 1 56 = true := rfl
private theorem oddChkM_eighty_three_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 113) :
    syrFuelUnif 83 false x 13 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 56 x (by decide) oddChkM_eighty_three_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`83x - 1, m = 2`: EMPTY (`False`)** -/
theorem eighty_three_minus_m2_empty (C : AxbMCycle 83 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_three_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 315450768) (Tcert := 113) (by decide) (by decide) C i₀ hmin
    fp_ratio_83 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_eighty_three_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem eighty_three_m3_D :
    ∑ j ∈ Finset.range 3, (((4418840607796597923475472223291370453029313062 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4802 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_eighty_three_m3 :
    checkFareyChain 3 4802 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4418840607796597923475472223291370453029313049 4418840607796597923475472223291370453029313062 (2 ^ 61 - 1) 396
      [(5343, 11360104964771508854, 1781966227363606193, 4787308225005614847, 750945664973580805, 442, 445),
       (829, 20228, 3173, 20177, 3165, 69, 66),
       (397, 51, 8, 10079, 1581, 33, 33)] = true := rfl

private theorem eighty_three_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 83 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 396 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log83_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact eighty_three_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 83) (m := 3) (Dnum := 4802) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log83_45 hD_bound
    [(5343, 11360104964771508854, 1781966227363606193, 4787308225005614847, 750945664973580805, 442, 445),
       (829, 20228, 3173, 20177, 3165, 69, 66),
       (397, 51, 8, 10079, 1581, 33, 33)] (2 ^ 61 - 1) 396 fareyChk_eighty_three_m3 (by omega)

private theorem fpChkP_eighty_three_m3_0 : checkFPPlusTree 3 6375039431346 6375039431347 109661206017 9 1 396 = true := rfl
private theorem fpChkP_eighty_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 396) :
    fpGapOkPlus 3 6375039431346 6375039431347 109661206017 k := by
  exact checkFPPlusTree_mem_local 9 1 396 k (by decide) fpChkP_eighty_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`83x + 1, m = 3`: EMPTY (`False`)** -/
theorem eighty_three_plus_m3_empty (C : AxbMCycle 83 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_three_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 109661206017) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_83 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_eighty_three_m3_0 : checkFPMinusTree 3 6375039431346 6375039431347 315450768 9 1 396 = true := rfl
private theorem fpChkM_eighty_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 396) :
    fpGapOkMinus 3 6375039431346 6375039431347 315450768 k := by
  exact checkFPMinusTree_mem_local 9 1 396 k (by decide) fpChkM_eighty_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_eighty_three_m3_0 : checkOddTreeFuel 83 false false 3 14 7 1 85 = true := rfl
private theorem oddChkM_eighty_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 170) :
    syrFuelUnif 83 false x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 85 x (by decide) oddChkM_eighty_three_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`83x - 1, m = 3`: EMPTY (`False`)** -/
theorem eighty_three_minus_m3_empty (C : AxbMCycle 83 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_three_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 315450768) (Tcert := 170) (by decide) (by decide) C i₀ hmin
    fp_ratio_83 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_eighty_three_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem eighty_five_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 85 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 5 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log85_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 85) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4442651256490316454850293951099314175113804358 4442651256490316454850293951099314175113804372 (2 ^ 61 - 1) 5
      [(117, 134088519717553057, 20920633653586246, 19802416599842517882, 3089594127921217403, 438, 461),
       (11, 141, 22, 673, 105, 36, 40),
       (6, 32, 5, 45, 7, 19, 16)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log85_45 hD_bound
    [(117, 134088519717553057, 20920633653586246, 19802416599842517882, 3089594127921217403, 438, 461),
       (11, 141, 22, 673, 105, 36, 40),
       (6, 32, 5, 45, 7, 19, 16)] (2 ^ 61 - 1) 5 hchk (by omega)

private theorem fpChkP_eighty_five_m1_0 : checkFPPlusTree 1 6409390936137 6409390936138 181218127724 3 1 5 = true := rfl
private theorem fpChkP_eighty_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkPlus 1 6409390936137 6409390936138 181218127724 k := by
  exact checkFPPlusTree_mem_local 3 1 5 k (by decide) fpChkP_eighty_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`85x + 1, m = 1`: EMPTY (`False`)** -/
theorem eighty_five_plus_m1_empty (C : AxbMCycle 85 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_five_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 181218127724) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_85 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_eighty_five_m1_0 : checkFPMinusTree 1 6409390936137 6409390936138 46954680685 3 1 5 = true := rfl
private theorem fpChkM_eighty_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkMinus 1 6409390936137 6409390936138 46954680685 k := by
  exact checkFPMinusTree_mem_local 3 1 5 k (by decide) fpChkM_eighty_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`85x - 1, m = 1`: EMPTY (`False`)** -/
theorem eighty_five_minus_m1_empty (C : AxbMCycle 85 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_five_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 46954680685) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_85 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem eighty_five_m2_D :
    ∑ j ∈ Finset.range 2, (((4442651256490316454850293951099314175113804372 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((741 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_eighty_five_m2 :
    checkFareyChain 2 741 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4442651256490316454850293951099314175113804358 4442651256490316454850293951099314175113804372 (2 ^ 61 - 1) 55
      [(840, 134088519717553057, 20920633653586246, 19802416599842517882, 3089594127921217403, 430, 453),
       (102, 5871, 916, 955, 149, 55, 50),
       (58, 141, 22, 532, 83, 30, 31),
       (56, 141, 22, 250, 39, 30, 24)] = true := rfl

private theorem eighty_five_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 85 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 55 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log85_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact eighty_five_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 85) (m := 2) (Dnum := 741) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log85_45 hD_bound
    [(840, 134088519717553057, 20920633653586246, 19802416599842517882, 3089594127921217403, 430, 453),
       (102, 5871, 916, 955, 149, 55, 50),
       (58, 141, 22, 532, 83, 30, 31),
       (56, 141, 22, 250, 39, 30, 24)] (2 ^ 61 - 1) 55 fareyChk_eighty_five_m2 (by omega)

private theorem fpChkP_eighty_five_m2_0 : checkFPPlusTree 2 6409390936137 6409390936138 33753490618 6 1 55 = true := rfl
private theorem fpChkP_eighty_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 55) :
    fpGapOkPlus 2 6409390936137 6409390936138 33753490618 k := by
  exact checkFPPlusTree_mem_local 6 1 55 k (by decide) fpChkP_eighty_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_eighty_five_m2_0 : checkOddTreeFuel 85 true false 2 5 0 1 1 = true := rfl
private theorem oddChkP_eighty_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 85 true x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_eighty_five_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`85x + 1, m = 2`: EMPTY (`False`)** -/
theorem eighty_five_plus_m2_empty (C : AxbMCycle 85 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_five_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 33753490618) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_85 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_eighty_five_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_eighty_five_m2_0 : checkFPMinusTree 2 6409390936137 6409390936138 6600595014 6 1 55 = true := rfl
private theorem fpChkM_eighty_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 55) :
    fpGapOkMinus 2 6409390936137 6409390936138 6600595014 k := by
  exact checkFPMinusTree_mem_local 6 1 55 k (by decide) fpChkM_eighty_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_eighty_five_m2_0 : checkOddTreeFuel 85 false false 2 6 2 1 3 = true := rfl
private theorem oddChkM_eighty_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 6) :
    syrFuelUnif 85 false x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 2 1 3 x (by decide) oddChkM_eighty_five_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`85x - 1, m = 2`: EMPTY (`False`)** -/
theorem eighty_five_minus_m2_empty (C : AxbMCycle 85 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_five_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 6600595014) (Tcert := 6) (by decide) (by decide) C i₀ hmin
    fp_ratio_85 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_eighty_five_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem eighty_five_m3_D :
    ∑ j ∈ Finset.range 3, (((4442651256490316454850293951099314175113804372 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4849 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_eighty_five_m3 :
    checkFareyChain 3 4849 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4442651256490316454850293951099314175113804358 4442651256490316454850293951099314175113804372 (2 ^ 61 - 1) 521
      [(5395, 134088519717553057, 20920633653586246, 19802416599842517882, 3089594127921217403, 422, 445),
       (861, 33989, 5303, 8736, 1363, 71, 62),
       (570, 5871, 916, 955, 149, 47, 43),
       (522, 3006, 469, 955, 149, 40, 43)] = true := rfl

private theorem eighty_five_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 85 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 521 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log85_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact eighty_five_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 85) (m := 3) (Dnum := 4849) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log85_45 hD_bound
    [(5395, 134088519717553057, 20920633653586246, 19802416599842517882, 3089594127921217403, 422, 445),
       (861, 33989, 5303, 8736, 1363, 71, 62),
       (570, 5871, 916, 955, 149, 47, 43),
       (522, 3006, 469, 955, 149, 40, 43)] (2 ^ 61 - 1) 521 fareyChk_eighty_five_m3 (by omega)

private theorem fpChkP_eighty_five_m3_0 : checkFPPlusTree 3 6409390936137 6409390936138 750515438 10 1 521 = true := rfl
private theorem fpChkP_eighty_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 521) :
    fpGapOkPlus 3 6409390936137 6409390936138 750515438 k := by
  exact checkFPPlusTree_mem_local 10 1 521 k (by decide) fpChkP_eighty_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_eighty_five_m3_0 : checkOddTreeFuel 85 true false 3 15 6 1 35 = true := rfl
private theorem oddChkP_eighty_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 70) :
    syrFuelUnif 85 true x 15 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 35 x (by decide) oddChkP_eighty_five_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`85x + 1, m = 3`: EMPTY (`False`)** -/
theorem eighty_five_plus_m3_empty (C : AxbMCycle 85 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_five_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 750515438) (Tcert := 70) (by decide) (by decide) C i₀ hmin
    fp_ratio_85 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_eighty_five_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_eighty_five_m3_0 : checkFPMinusTree 3 6409390936137 6409390936138 4349048253 10 1 521 = true := rfl
private theorem fpChkM_eighty_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 521) :
    fpGapOkMinus 3 6409390936137 6409390936138 4349048253 k := by
  exact checkFPMinusTree_mem_local 10 1 521 k (by decide) fpChkM_eighty_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_eighty_five_m3_0 : checkOddTreeFuel 85 false false 3 11 3 1 6 = true := rfl
private theorem oddChkM_eighty_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 13) :
    syrFuelUnif 85 false x 11 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 6 x (by decide) oddChkM_eighty_five_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`85x - 1, m = 3`: EMPTY (`False`)** -/
theorem eighty_five_minus_m3_empty (C : AxbMCycle 85 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_five_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 4349048253) (Tcert := 13) (by decide) (by decide) C i₀ hmin
    fp_ratio_85 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_eighty_five_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem eighty_seven_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 87 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log87_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 87) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4465908118654583718578517269284437310142003464 4465908118654583718578517269284437310142003476 (2 ^ 61 - 1) 3
      [(117, 13990289466370362023, 2171412720813784289, 5258134144900306281, 816107443482655096, 460, 461),
       (11, 451, 70, 509, 79, 43, 42),
       (8, 45, 7, 58, 9, 15, 28),
       (5, 45, 7, 13, 2, 18, 11),
       (4, 19, 3, 13, 2, 7, 12)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log87_45 hD_bound
    [(117, 13990289466370362023, 2171412720813784289, 5258134144900306281, 816107443482655096, 460, 461),
       (11, 451, 70, 509, 79, 43, 42),
       (8, 45, 7, 58, 9, 15, 28),
       (5, 45, 7, 13, 2, 18, 11),
       (4, 19, 3, 13, 2, 7, 12)] (2 ^ 61 - 1) 3 hchk (by omega)

private theorem fpChkP_eighty_seven_m1_0 : checkFPPlusTree 1 6442943495848 6442943495849 114113008302 2 1 3 = true := rfl
private theorem fpChkP_eighty_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkPlus 1 6442943495848 6442943495849 114113008302 k := by
  exact checkFPPlusTree_mem_local 2 1 3 k (by decide) fpChkP_eighty_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`87x + 1, m = 1`: EMPTY (`False`)** -/
theorem eighty_seven_plus_m1_empty (C : AxbMCycle 87 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_seven_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 114113008302) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_87 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_eighty_seven_m1_0 : checkFPMinusTree 1 6442943495848 6442943495849 328830487544 2 1 3 = true := rfl
private theorem fpChkM_eighty_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkMinus 1 6442943495848 6442943495849 328830487544 k := by
  exact checkFPMinusTree_mem_local 2 1 3 k (by decide) fpChkM_eighty_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`87x - 1, m = 1`: EMPTY (`False`)** -/
theorem eighty_seven_minus_m1_empty (C : AxbMCycle 87 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_seven_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 328830487544) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_87 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem eighty_seven_m2_D :
    ∑ j ∈ Finset.range 2, (((4465908118654583718578517269284437310142003476 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((745 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_eighty_seven_m2 :
    checkFareyChain 2 745 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4465908118654583718578517269284437310142003464 4465908118654583718578517269284437310142003476 (2 ^ 61 - 1) 50
      [(846, 13990289466370362023, 2171412720813784289, 5258134144900306281, 816107443482655096, 453, 454),
       (116, 4291, 666, 5251, 815, 62, 57),
       (68, 451, 70, 509, 79, 36, 36),
       (56, 393, 61, 58, 9, 30, 21),
       (51, 335, 52, 58, 9, 26, 22)] = true := rfl

private theorem eighty_seven_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 87 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 50 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log87_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact eighty_seven_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 87) (m := 2) (Dnum := 745) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log87_45 hD_bound
    [(846, 13990289466370362023, 2171412720813784289, 5258134144900306281, 816107443482655096, 453, 454),
       (116, 4291, 666, 5251, 815, 62, 57),
       (68, 451, 70, 509, 79, 36, 36),
       (56, 393, 61, 58, 9, 30, 21),
       (51, 335, 52, 58, 9, 26, 22)] (2 ^ 61 - 1) 50 fareyChk_eighty_seven_m2 (by omega)

private theorem fpChkP_eighty_seven_m2_0 : checkFPPlusTree 2 6442943495848 6442943495849 13508537359 6 1 50 = true := rfl
private theorem fpChkP_eighty_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 50) :
    fpGapOkPlus 2 6442943495848 6442943495849 13508537359 k := by
  exact checkFPPlusTree_mem_local 6 1 50 k (by decide) fpChkP_eighty_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_eighty_seven_m2_0 : checkOddTreeFuel 87 true true 2 5 0 1 1 = true := rfl
private theorem oddChkP_eighty_seven_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 87 true x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_eighty_seven_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`87x + 1, m = 2`: EMPTY (`False`)** -/
theorem eighty_seven_plus_m2_empty (C : AxbMCycle 87 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_seven_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 13508537359) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_87 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_eighty_seven_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_eighty_seven_m2_0 : checkFPMinusTree 2 6442943495848 6442943495849 46570321464 6 1 50 = true := rfl
private theorem fpChkM_eighty_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 50) :
    fpGapOkMinus 2 6442943495848 6442943495849 46570321464 k := by
  exact checkFPMinusTree_mem_local 6 1 50 k (by decide) fpChkM_eighty_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`87x - 1, m = 2`: EMPTY (`False`)** -/
theorem eighty_seven_minus_m2_empty (C : AxbMCycle 87 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_seven_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 46570321464) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_87 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem eighty_seven_m3_D :
    ∑ j ∈ Finset.range 3, (((4465908118654583718578517269284437310142003476 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4896 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_eighty_seven_m3 :
    checkFareyChain 3 4896 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4465908118654583718578517269284437310142003464 4465908118654583718578517269284437310142003476 (2 ^ 61 - 1) 673
      [(5460, 13990289466370362023, 2171412720813784289, 5258134144900306281, 816107443482655096, 444, 446),
       (882, 18124, 2813, 31957, 4960, 72, 67),
       (674, 4291, 666, 5251, 815, 55, 50)] = true := rfl

private theorem eighty_seven_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 87 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 673 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log87_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact eighty_seven_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 87) (m := 3) (Dnum := 4896) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log87_45 hD_bound
    [(5460, 13990289466370362023, 2171412720813784289, 5258134144900306281, 816107443482655096, 444, 446),
       (882, 18124, 2813, 31957, 4960, 72, 67),
       (674, 4291, 666, 5251, 815, 55, 50)] (2 ^ 61 - 1) 673 fareyChk_eighty_seven_m3 (by omega)

private theorem fpChkP_eighty_seven_m3_0 : checkFPPlusTree 3 6442943495848 6442943495849 1419118499 10 1 673 = true := rfl
private theorem fpChkP_eighty_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 673) :
    fpGapOkPlus 3 6442943495848 6442943495849 1419118499 k := by
  exact checkFPPlusTree_mem_local 10 1 673 k (by decide) fpChkP_eighty_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_eighty_seven_m3_0 : checkOddTreeFuel 87 true true 3 11 5 1 18 = true := rfl
private theorem oddChkP_eighty_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 36) :
    syrFuelUnif 87 true x 11 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 18 x (by decide) oddChkP_eighty_seven_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`87x + 1, m = 3`: EMPTY (`False`)** -/
theorem eighty_seven_plus_m3_empty (C : AxbMCycle 87 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_seven_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1419118499) (Tcert := 36) (by decide) (by decide) C i₀ hmin
    fp_ratio_87 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_eighty_seven_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_eighty_seven_m3_0 : checkFPMinusTree 3 6442943495848 6442943495849 368234768 10 1 673 = true := rfl
private theorem fpChkM_eighty_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 673) :
    fpGapOkMinus 3 6442943495848 6442943495849 368234768 k := by
  exact checkFPMinusTree_mem_local 10 1 673 k (by decide) fpChkM_eighty_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_eighty_seven_m3_0 : checkOddTreeFuel 87 false true 3 15 7 1 69 = true := rfl
private theorem oddChkM_eighty_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 139) :
    syrFuelUnif 87 false x 15 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 69 x (by decide) oddChkM_eighty_seven_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`87x - 1, m = 3`: EMPTY (`False`)** -/
theorem eighty_seven_minus_m3_empty (C : AxbMCycle 87 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_seven_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 368234768) (Tcert := 139) (by decide) (by decide) C i₀ hmin
    fp_ratio_87 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_eighty_seven_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem eighty_nine_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 89 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 4 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log89_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 89) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4488636369732139838317815540669849219404660379 4488636369732139838317815540669849219404660392 (2 ^ 61 - 1) 4
      [(117, 14304369603704662406, 2208918843895334369, 4255920782183611529, 657210619855376700, 460, 460),
       (15, 667, 103, 136, 21, 57, 31),
       (6, 97, 15, 13, 2, 19, 14),
       (5, 32, 5, 13, 2, 8, 15)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log89_45 hD_bound
    [(117, 14304369603704662406, 2208918843895334369, 4255920782183611529, 657210619855376700, 460, 460),
       (15, 667, 103, 136, 21, 57, 31),
       (6, 97, 15, 13, 2, 19, 14),
       (5, 32, 5, 13, 2, 8, 15)] (2 ^ 61 - 1) 4 hchk (by omega)

private theorem fpChkP_eighty_nine_m1_0 : checkFPPlusTree 1 6475733430966 6475733430967 48533138066 2 1 4 = true := rfl
private theorem fpChkP_eighty_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkPlus 1 6475733430966 6475733430967 48533138066 k := by
  exact checkFPPlusTree_mem_local 2 1 4 k (by decide) fpChkP_eighty_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`89x + 1, m = 1`: EMPTY (`False`)** -/
theorem eighty_nine_plus_m1_empty (C : AxbMCycle 89 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_nine_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 48533138066) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_89 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_eighty_nine_m1_0 : checkFPMinusTree 1 6475733430966 6475733430967 427200292898 2 1 4 = true := rfl
private theorem fpChkM_eighty_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkMinus 1 6475733430966 6475733430967 427200292898 k := by
  exact checkFPMinusTree_mem_local 2 1 4 k (by decide) fpChkM_eighty_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`89x - 1, m = 1`: EMPTY (`False`)** -/
theorem eighty_nine_minus_m1_empty (C : AxbMCycle 89 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_nine_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 427200292898) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_89 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem eighty_nine_m2_D :
    ∑ j ∈ Finset.range 2, (((4488636369732139838317815540669849219404660392 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((748 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_eighty_nine_m2 :
    checkFareyChain 2 748 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4488636369732139838317815540669849219404660379 4488636369732139838317815540669849219404660392 (2 ^ 61 - 1) 52
      [(846, 14304369603704662406, 2208918843895334369, 4255920782183611529, 657210619855376700, 452, 452),
       (95, 667, 103, 5472, 845, 50, 50),
       (65, 531, 82, 136, 21, 34, 27),
       (57, 395, 61, 136, 21, 30, 28),
       (53, 259, 40, 136, 21, 25, 28)] = true := rfl

private theorem eighty_nine_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 89 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 52 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log89_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact eighty_nine_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 89) (m := 2) (Dnum := 748) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log89_45 hD_bound
    [(846, 14304369603704662406, 2208918843895334369, 4255920782183611529, 657210619855376700, 452, 452),
       (95, 667, 103, 5472, 845, 50, 50),
       (65, 531, 82, 136, 21, 34, 27),
       (57, 395, 61, 136, 21, 30, 28),
       (53, 259, 40, 136, 21, 25, 28)] (2 ^ 61 - 1) 52 fareyChk_eighty_nine_m2 (by omega)

private theorem fpChkP_eighty_nine_m2_0 : checkFPPlusTree 2 6475733430966 6475733430967 9597949693 6 1 52 = true := rfl
private theorem fpChkP_eighty_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 52) :
    fpGapOkPlus 2 6475733430966 6475733430967 9597949693 k := by
  exact checkFPPlusTree_mem_local 6 1 52 k (by decide) fpChkP_eighty_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_eighty_nine_m2_0 : checkOddTreeFuel 89 true false 2 5 1 1 2 = true := rfl
private theorem oddChkP_eighty_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 4) :
    syrFuelUnif 89 true x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkP_eighty_nine_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`89x + 1, m = 2`: EMPTY (`False`)** -/
theorem eighty_nine_plus_m2_empty (C : AxbMCycle 89 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_nine_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 9597949693) (Tcert := 4) (by decide) (by decide) C i₀ hmin
    fp_ratio_89 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_eighty_nine_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_eighty_nine_m2_0 : checkFPMinusTree 2 6475733430966 6475733430967 29337238640 6 1 52 = true := rfl
private theorem fpChkM_eighty_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 52) :
    fpGapOkMinus 2 6475733430966 6475733430967 29337238640 k := by
  exact checkFPMinusTree_mem_local 6 1 52 k (by decide) fpChkM_eighty_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_eighty_nine_m2_0 : checkOddTreeFuel 89 false false 2 4 0 1 1 = true := rfl
private theorem oddChkM_eighty_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 89 false x 4 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_eighty_nine_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`89x - 1, m = 2`: EMPTY (`False`)** -/
theorem eighty_nine_minus_m2_empty (C : AxbMCycle 89 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_nine_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 29337238640) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_89 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_eighty_nine_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem eighty_nine_m3_D :
    ∑ j ∈ Finset.range 3, (((4488636369732139838317815540669849219404660392 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4942 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_eighty_nine_m3 :
    checkFareyChain 3 4942 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4488636369732139838317815540669849219404660379 4488636369732139838317815540669849219404660392 (2 ^ 61 - 1) 531
      [(5486, 14304369603704662406, 2208918843895334369, 4255920782183611529, 657210619855376700, 444, 444),
       (828, 12142, 1875, 23617, 3647, 63, 67),
       (532, 667, 103, 5472, 845, 43, 42)] = true := rfl

private theorem eighty_nine_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 89 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 531 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log89_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact eighty_nine_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 89) (m := 3) (Dnum := 4942) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log89_45 hD_bound
    [(5486, 14304369603704662406, 2208918843895334369, 4255920782183611529, 657210619855376700, 444, 444),
       (828, 12142, 1875, 23617, 3647, 63, 67),
       (532, 667, 103, 5472, 845, 43, 42)] (2 ^ 61 - 1) 531 fareyChk_eighty_nine_m3 (by omega)

private theorem fpChkP_eighty_nine_m3_0 : checkFPPlusTree 3 6475733430966 6475733430967 7424391289 10 1 531 = true := rfl
private theorem fpChkP_eighty_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 531) :
    fpGapOkPlus 3 6475733430966 6475733430967 7424391289 k := by
  exact checkFPPlusTree_mem_local 10 1 531 k (by decide) fpChkP_eighty_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_eighty_nine_m3_0 : checkOddTreeFuel 89 true false 3 8 2 1 3 = true := rfl
private theorem oddChkP_eighty_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 7) :
    syrFuelUnif 89 true x 8 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 2 1 3 x (by decide) oddChkP_eighty_nine_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`89x + 1, m = 3`: EMPTY (`False`)** -/
theorem eighty_nine_plus_m3_empty (C : AxbMCycle 89 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_nine_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_eighty_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 7424391289) (Tcert := 7) (by decide) (by decide) C i₀ hmin
    fp_ratio_89 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_eighty_nine_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_eighty_nine_m3_0 : checkFPMinusTree 3 6475733430966 6475733430967 543389498 10 1 531 = true := rfl
private theorem fpChkM_eighty_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 531) :
    fpGapOkMinus 3 6475733430966 6475733430967 543389498 k := by
  exact checkFPMinusTree_mem_local 10 1 531 k (by decide) fpChkM_eighty_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_eighty_nine_m3_0 : checkOddTreeFuel 89 false false 3 12 6 1 46 = true := rfl
private theorem oddChkM_eighty_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 92) :
    syrFuelUnif 89 false x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 46 x (by decide) oddChkM_eighty_nine_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`89x - 1, m = 3`: EMPTY (`False`)** -/
theorem eighty_nine_minus_m3_empty (C : AxbMCycle 89 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := eighty_nine_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_eighty_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 543389498) (Tcert := 92) (by decide) (by decide) C i₀ hmin
    fp_ratio_89 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_eighty_nine_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem ninety_one_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 91 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 5 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log91_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 91) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4510859506516850041158840185008498334442352666 4510859506516850041158840185008498334442352680 (2 ^ 61 - 1) 5
      [(119, 14177837360892048061, 2178593232385582732, 12816067930463420949, 1969341173014045847, 468, 464),
       (11, 423, 65, 410, 63, 42, 40),
       (6, 13, 2, 202, 31, 20, 20)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log91_45 hD_bound
    [(119, 14177837360892048061, 2178593232385582732, 12816067930463420949, 1969341173014045847, 468, 464),
       (11, 423, 65, 410, 63, 42, 40),
       (6, 13, 2, 202, 31, 20, 20)] (2 ^ 61 - 1) 5 hchk (by omega)

private theorem fpChkP_ninety_one_m1_0 : checkFPPlusTree 1 6507794640198 6507794640199 461026799005 3 1 5 = true := rfl
private theorem fpChkP_ninety_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkPlus 1 6507794640198 6507794640199 461026799005 k := by
  exact checkFPPlusTree_mem_local 3 1 5 k (by decide) fpChkP_ninety_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`91x + 1, m = 1`: EMPTY (`False`)** -/
theorem ninety_one_plus_m1_empty (C : AxbMCycle 91 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_one_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 461026799005) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_91 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_ninety_one_m1_0 : checkFPMinusTree 1 6507794640198 6507794640199 15589280396 3 1 5 = true := rfl
private theorem fpChkM_ninety_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkMinus 1 6507794640198 6507794640199 15589280396 k := by
  exact checkFPMinusTree_mem_local 3 1 5 k (by decide) fpChkM_ninety_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_ninety_one_m1_0 : checkOddTreeFuel 91 false false 1 4 0 1 1 = true := rfl
private theorem oddChkM_ninety_one_m1_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 91 false x 4 x (1 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_ninety_one_m1_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`91x - 1, m = 1`: EMPTY (`False`)** -/
theorem ninety_one_minus_m1_empty (C : AxbMCycle 91 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_one_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 15589280396) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_91 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_ninety_one_m1_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem ninety_one_m2_D :
    ∑ j ∈ Finset.range 2, (((4510859506516850041158840185008498334442352680 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((751 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_ninety_one_m2 :
    checkFareyChain 2 751 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4510859506516850041158840185008498334442352666 4510859506516850041158840185008498334442352680 (2 ^ 61 - 1) 65
      [(866, 14177837360892048061, 2178593232385582732, 12816067930463420949, 1969341173014045847, 461, 457),
       (119, 5011, 770, 2922, 449, 54, 63),
       (66, 423, 65, 410, 63, 35, 34)] = true := rfl

private theorem ninety_one_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 91 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 65 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log91_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ninety_one_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 91) (m := 2) (Dnum := 751) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log91_45 hD_bound
    [(866, 14177837360892048061, 2178593232385582732, 12816067930463420949, 1969341173014045847, 461, 457),
       (119, 5011, 770, 2922, 449, 54, 63),
       (66, 423, 65, 410, 63, 35, 34)] (2 ^ 61 - 1) 65 fareyChk_ninety_one_m2 (by omega)

private theorem fpChkP_ninety_one_m2_0 : checkFPPlusTree 2 6507794640198 6507794640199 8937667463 7 1 65 = true := rfl
private theorem fpChkP_ninety_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 65) :
    fpGapOkPlus 2 6507794640198 6507794640199 8937667463 k := by
  exact checkFPPlusTree_mem_local 7 1 65 k (by decide) fpChkP_ninety_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_ninety_one_m2_0 : checkOddTreeFuel 91 true false 2 13 1 1 2 = true := rfl
private theorem oddChkP_ninety_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 4) :
    syrFuelUnif 91 true x 13 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkP_ninety_one_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`91x + 1, m = 2`: EMPTY (`False`)** -/
theorem ninety_one_plus_m2_empty (C : AxbMCycle 91 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_one_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 8937667463) (Tcert := 4) (by decide) (by decide) C i₀ hmin
    fp_ratio_91 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_ninety_one_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_ninety_one_m2_0 : checkFPMinusTree 2 6507794640198 6507794640199 6651612870 7 1 65 = true := rfl
private theorem fpChkM_ninety_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 65) :
    fpGapOkMinus 2 6507794640198 6507794640199 6651612870 k := by
  exact checkFPMinusTree_mem_local 7 1 65 k (by decide) fpChkM_ninety_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_ninety_one_m2_0 : checkOddTreeFuel 91 false false 2 13 1 1 2 = true := rfl
private theorem oddChkM_ninety_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 5) :
    syrFuelUnif 91 false x 13 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkM_ninety_one_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`91x - 1, m = 2`: EMPTY (`False`)** -/
theorem ninety_one_minus_m2_empty (C : AxbMCycle 91 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_one_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 6651612870) (Tcert := 5) (by decide) (by decide) C i₀ hmin
    fp_ratio_91 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_ninety_one_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem ninety_one_m3_D :
    ∑ j ∈ Finset.range 3, (((4510859506516850041158840185008498334442352680 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4986 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_ninety_one_m3 :
    checkFareyChain 3 4986 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4510859506516850041158840185008498334442352666 4510859506516850041158840185008498334442352680 (2 ^ 61 - 1) 685
      [(5635, 14177837360892048061, 2178593232385582732, 12816067930463420949, 1969341173014045847, 452, 448),
       (1023, 31309, 4811, 34231, 5260, 82, 68),
       (686, 5011, 770, 2922, 449, 46, 55)] = true := rfl

private theorem ninety_one_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 91 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 685 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log91_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ninety_one_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 91) (m := 3) (Dnum := 4986) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log91_45 hD_bound
    [(5635, 14177837360892048061, 2178593232385582732, 12816067930463420949, 1969341173014045847, 452, 448),
       (1023, 31309, 4811, 34231, 5260, 82, 68),
       (686, 5011, 770, 2922, 449, 46, 55)] (2 ^ 61 - 1) 685 fareyChk_ninety_one_m3 (by omega)

private theorem fpChkP_ninety_one_m3_0 : checkFPPlusTree 3 6507794640198 6507794640199 206550649 10 1 685 = true := rfl
private theorem fpChkP_ninety_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 685) :
    fpGapOkPlus 3 6507794640198 6507794640199 206550649 k := by
  exact checkFPPlusTree_mem_local 10 1 685 k (by decide) fpChkP_ninety_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_ninety_one_m3_0 : checkOddTreeFuel 91 true false 3 18 7 1 118 = true := rfl
private theorem oddChkP_ninety_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 236) :
    syrFuelUnif 91 true x 18 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 118 x (by decide) oddChkP_ninety_one_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`91x + 1, m = 3`: EMPTY (`False`)** -/
theorem ninety_one_plus_m3_empty (C : AxbMCycle 91 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_one_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 206550649) (Tcert := 236) (by decide) (by decide) C i₀ hmin
    fp_ratio_91 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_ninety_one_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_ninety_one_m3_0 : checkFPMinusTree 3 6507794640198 6507794640199 2079503558 10 1 685 = true := rfl
private theorem fpChkM_ninety_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 685) :
    fpGapOkMinus 3 6507794640198 6507794640199 2079503558 k := by
  exact checkFPMinusTree_mem_local 10 1 685 k (by decide) fpChkM_ninety_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_ninety_one_m3_0 : checkOddTreeFuel 91 false false 3 14 4 1 12 = true := rfl
private theorem oddChkM_ninety_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 24) :
    syrFuelUnif 91 false x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 12 x (by decide) oddChkM_ninety_one_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`91x - 1, m = 3`: EMPTY (`False`)** -/
theorem ninety_one_minus_m3_empty (C : AxbMCycle 91 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_one_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 2079503558) (Tcert := 24) (by decide) (by decide) C i₀ hmin
    fp_ratio_91 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_ninety_one_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem ninety_three_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 93 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log93_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 93) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4532599493153255937324409561464882915097429482 4532599493153255937324409561464882915097429493 (2 ^ 61 - 1) 3
      [(118, 9072984124159547179, 1387484902300785436, 13668102428771333530, 2090192763869476101, 463, 464),
       (13, 752, 115, 667, 102, 48, 44),
       (6, 13, 2, 72, 11, 11, 22),
       (4, 13, 2, 33, 5, 13, 12)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log93_45 hD_bound
    [(118, 9072984124159547179, 1387484902300785436, 13668102428771333530, 2090192763869476101, 463, 464),
       (13, 752, 115, 667, 102, 48, 44),
       (6, 13, 2, 72, 11, 11, 22),
       (4, 13, 2, 33, 5, 13, 12)] (2 ^ 61 - 1) 3 hchk (by omega)

private theorem fpChkP_ninety_three_m1_0 : checkFPPlusTree 1 6539158811108 6539158811109 382523566673 2 1 3 = true := rfl
private theorem fpChkP_ninety_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkPlus 1 6539158811108 6539158811109 382523566673 k := by
  exact checkFPPlusTree_mem_local 2 1 3 k (by decide) fpChkP_ninety_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`93x + 1, m = 1`: EMPTY (`False`)** -/
theorem ninety_three_plus_m1_empty (C : AxbMCycle 93 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_three_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 382523566673) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_93 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_ninety_three_m1_0 : checkFPMinusTree 1 6539158811108 6539158811109 78317622216 2 1 3 = true := rfl
private theorem fpChkM_ninety_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkMinus 1 6539158811108 6539158811109 78317622216 k := by
  exact checkFPMinusTree_mem_local 2 1 3 k (by decide) fpChkM_ninety_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`93x - 1, m = 1`: EMPTY (`False`)** -/
theorem ninety_three_minus_m1_empty (C : AxbMCycle 93 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_three_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 78317622216) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_93 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem ninety_three_m2_D :
    ∑ j ∈ Finset.range 2, (((4532599493153255937324409561464882915097429493 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((754 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_ninety_three_m2 :
    checkFareyChain 2 754 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4532599493153255937324409561464882915097429482 4532599493153255937324409561464882915097429493 (2 ^ 61 - 1) 49
      [(862, 9072984124159547179, 1387484902300785436, 13668102428771333530, 2090192763869476101, 456, 457),
       (104, 2171, 332, 3590, 549, 55, 53),
       (72, 85, 13, 667, 102, 24, 38),
       (57, 85, 13, 497, 76, 25, 30),
       (50, 85, 13, 327, 50, 26, 25)] = true := rfl

private theorem ninety_three_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 93 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 49 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log93_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ninety_three_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 93) (m := 2) (Dnum := 754) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log93_45 hD_bound
    [(862, 9072984124159547179, 1387484902300785436, 13668102428771333530, 2090192763869476101, 456, 457),
       (104, 2171, 332, 3590, 549, 55, 53),
       (72, 85, 13, 667, 102, 24, 38),
       (57, 85, 13, 497, 76, 25, 30),
       (50, 85, 13, 327, 50, 26, 25)] (2 ^ 61 - 1) 49 fareyChk_ninety_three_m2 (by omega)

private theorem fpChkP_ninety_three_m2_0 : checkFPPlusTree 2 6539158811108 6539158811109 51123988967 6 1 49 = true := rfl
private theorem fpChkP_ninety_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 49) :
    fpGapOkPlus 2 6539158811108 6539158811109 51123988967 k := by
  exact checkFPPlusTree_mem_local 6 1 49 k (by decide) fpChkP_ninety_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`93x + 1, m = 2`: EMPTY (`False`)** -/
theorem ninety_three_plus_m2_empty (C : AxbMCycle 93 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_three_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 51123988967) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_93 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_ninety_three_m2_0 : checkFPMinusTree 2 6539158811108 6539158811109 9064544404 6 1 49 = true := rfl
private theorem fpChkM_ninety_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 49) :
    fpGapOkMinus 2 6539158811108 6539158811109 9064544404 k := by
  exact checkFPMinusTree_mem_local 6 1 49 k (by decide) fpChkM_ninety_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_ninety_three_m2_0 : checkOddTreeFuel 93 false true 2 4 1 1 2 = true := rfl
private theorem oddChkM_ninety_three_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 4) :
    syrFuelUnif 93 false x 4 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkM_ninety_three_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`93x - 1, m = 2`: EMPTY (`False`)** -/
theorem ninety_three_minus_m2_empty (C : AxbMCycle 93 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_three_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 9064544404) (Tcert := 4) (by decide) (by decide) C i₀ hmin
    fp_ratio_93 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_ninety_three_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem ninety_three_m3_D :
    ∑ j ∈ Finset.range 3, (((4532599493153255937324409561464882915097429493 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5030 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_ninety_three_m3 :
    checkFareyChain 3 5030 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4532599493153255937324409561464882915097429482 4532599493153255937324409561464882915097429493 (2 ^ 61 - 1) 591
      [(5634, 9072984124159547179, 1387484902300785436, 13668102428771333530, 2090192763869476101, 447, 448),
       (1170, 18035, 2758, 25967, 3971, 93, 62),
       (629, 2171, 332, 5761, 881, 47, 50),
       (592, 2171, 332, 3590, 549, 47, 45)] = true := rfl

private theorem ninety_three_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 93 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 591 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log93_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ninety_three_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 93) (m := 3) (Dnum := 5030) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log93_45 hD_bound
    [(5634, 9072984124159547179, 1387484902300785436, 13668102428771333530, 2090192763869476101, 447, 448),
       (1170, 18035, 2758, 25967, 3971, 93, 62),
       (629, 2171, 332, 5761, 881, 47, 50),
       (592, 2171, 332, 3590, 549, 47, 45)] (2 ^ 61 - 1) 591 fareyChk_ninety_three_m3 (by omega)

private theorem fpChkP_ninety_three_m3_0 : checkFPPlusTree 3 6539158811108 6539158811109 1812701159 10 1 591 = true := rfl
private theorem fpChkP_ninety_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 591) :
    fpGapOkPlus 3 6539158811108 6539158811109 1812701159 k := by
  exact checkFPPlusTree_mem_local 10 1 591 k (by decide) fpChkP_ninety_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_ninety_three_m3_0 : checkOddTreeFuel 93 true true 3 10 4 1 13 = true := rfl
private theorem oddChkP_ninety_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 27) :
    syrFuelUnif 93 true x 10 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 13 x (by decide) oddChkP_ninety_three_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`93x + 1, m = 3`: EMPTY (`False`)** -/
theorem ninety_three_plus_m3_empty (C : AxbMCycle 93 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_three_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1812701159) (Tcert := 27) (by decide) (by decide) C i₀ hmin
    fp_ratio_93 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_ninety_three_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_ninety_three_m3_0 : checkFPMinusTree 3 6539158811108 6539158811109 725287856 10 1 591 = true := rfl
private theorem fpChkM_ninety_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 591) :
    fpGapOkMinus 3 6539158811108 6539158811109 725287856 k := by
  exact checkFPMinusTree_mem_local 10 1 591 k (by decide) fpChkM_ninety_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_ninety_three_m3_0 : checkOddTreeFuel 93 false true 3 12 6 1 33 = true := rfl
private theorem oddChkM_ninety_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 66) :
    syrFuelUnif 93 false x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 33 x (by decide) oddChkM_ninety_three_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`93x - 1, m = 3`: EMPTY (`False`)** -/
theorem ninety_three_minus_m3_empty (C : AxbMCycle 93 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_three_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 725287856) (Tcert := 66) (by decide) (by decide) C i₀ hmin
    fp_ratio_93 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_ninety_three_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem ninety_five_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 95 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 7 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log95_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 95) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4553876891600540834609786765114041176762980604 4553876891600540834609786765114041176762980621 (2 ^ 61 - 1) 7
      [(118, 7278877427360726371, 1107920456901777085, 8249583692012099233, 1255671994001079924, 466, 456),
       (12, 565, 86, 611, 93, 42, 47),
       (8, 59, 9, 46, 7, 15, 28)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log95_45 hD_bound
    [(118, 7278877427360726371, 1107920456901777085, 8249583692012099233, 1255671994001079924, 466, 456),
       (12, 565, 86, 611, 93, 42, 47),
       (8, 59, 9, 46, 7, 15, 28)] (2 ^ 61 - 1) 7 hchk (by omega)

private theorem fpChkP_ninety_five_m1_0 : checkFPPlusTree 1 6569855608330 6569855608331 11010741683 3 1 7 = true := rfl
private theorem fpChkP_ninety_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 7) :
    fpGapOkPlus 1 6569855608330 6569855608331 11010741683 k := by
  exact checkFPPlusTree_mem_local 3 1 7 k (by decide) fpChkP_ninety_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_ninety_five_m1_0 : checkOddTreeFuel 95 true false 1 2 0 1 1 = true := rfl
private theorem oddChkP_ninety_five_m1_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 95 true x 2 x (1 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_ninety_five_m1_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`95x + 1, m = 1`: EMPTY (`False`)** -/
theorem ninety_five_plus_m1_empty (C : AxbMCycle 95 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_five_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 11010741683) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_95 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_ninety_five_m1_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_ninety_five_m1_0 : checkFPMinusTree 1 6569855608330 6569855608331 139711216660 3 1 7 = true := rfl
private theorem fpChkM_ninety_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 7) :
    fpGapOkMinus 1 6569855608330 6569855608331 139711216660 k := by
  exact checkFPMinusTree_mem_local 3 1 7 k (by decide) fpChkM_ninety_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`95x - 1, m = 1`: EMPTY (`False`)** -/
theorem ninety_five_minus_m1_empty (C : AxbMCycle 95 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_five_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 139711216660) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_95 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem ninety_five_m2_D :
    ∑ j ∈ Finset.range 2, (((4553876891600540834609786765114041176762980621 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((757 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_ninety_five_m2 :
    checkFareyChain 2 757 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4553876891600540834609786765114041176762980604 4553876891600540834609786765114041176762980621 (2 ^ 61 - 1) 54
      [(867, 7278877427360726371, 1107920456901777085, 8249583692012099233, 1255671994001079924, 458, 449),
       (103, 1787, 272, 4185, 637, 54, 53),
       (77, 565, 86, 611, 93, 35, 40),
       (55, 473, 72, 46, 7, 28, 21)] = true := rfl

private theorem ninety_five_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 95 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 54 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log95_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ninety_five_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 95) (m := 2) (Dnum := 757) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log95_45 hD_bound
    [(867, 7278877427360726371, 1107920456901777085, 8249583692012099233, 1255671994001079924, 458, 449),
       (103, 1787, 272, 4185, 637, 54, 53),
       (77, 565, 86, 611, 93, 35, 40),
       (55, 473, 72, 46, 7, 28, 21)] (2 ^ 61 - 1) 54 fareyChk_ninety_five_m2 (by omega)

private theorem fpChkP_ninety_five_m2_0 : checkFPPlusTree 2 6569855608330 6569855608331 11010741683 6 1 54 = true := rfl
private theorem fpChkP_ninety_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 54) :
    fpGapOkPlus 2 6569855608330 6569855608331 11010741683 k := by
  exact checkFPPlusTree_mem_local 6 1 54 k (by decide) fpChkP_ninety_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_ninety_five_m2_0 : checkOddTreeFuel 95 true false 2 5 0 1 1 = true := rfl
private theorem oddChkP_ninety_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 95 true x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_ninety_five_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`95x + 1, m = 2`: EMPTY (`False`)** -/
theorem ninety_five_plus_m2_empty (C : AxbMCycle 95 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_five_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 11010741683) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_95 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_ninety_five_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_ninety_five_m2_0 : checkFPMinusTree 2 6569855608330 6569855608331 62636024830 6 1 54 = true := rfl
private theorem fpChkM_ninety_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 54) :
    fpGapOkMinus 2 6569855608330 6569855608331 62636024830 k := by
  exact checkFPMinusTree_mem_local 6 1 54 k (by decide) fpChkM_ninety_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`95x - 1, m = 2`: EMPTY (`False`)** -/
theorem ninety_five_minus_m2_empty (C : AxbMCycle 95 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_five_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 62636024830) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_95 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem ninety_five_m3_D :
    ∑ j ∈ Finset.range 3, (((4553876891600540834609786765114041176762980621 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5074 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_ninety_five_m3 :
    checkFareyChain 3 5074 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4553876891600540834609786765114041176762980604 4553876891600540834609786765114041176762980621 (2 ^ 61 - 1) 583
      [(5696, 7278877427360726371, 1107920456901777085, 8249583692012099233, 1255671994001079924, 449, 440),
       (939, 36397, 5540, 26851, 4087, 74, 69),
       (635, 1787, 272, 5972, 909, 46, 50),
       (584, 1787, 272, 2398, 365, 46, 40)] = true := rfl

private theorem ninety_five_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 95 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 583 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log95_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ninety_five_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 95) (m := 3) (Dnum := 5074) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log95_45 hD_bound
    [(5696, 7278877427360726371, 1107920456901777085, 8249583692012099233, 1255671994001079924, 449, 440),
       (939, 36397, 5540, 26851, 4087, 74, 69),
       (635, 1787, 272, 5972, 909, 46, 50),
       (584, 1787, 272, 2398, 365, 46, 40)] (2 ^ 61 - 1) 583 fareyChk_ninety_five_m3 (by omega)

private theorem fpChkP_ninety_five_m3_0 : checkFPPlusTree 3 6569855608330 6569855608331 2702959185 10 1 583 = true := rfl
private theorem fpChkP_ninety_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 583) :
    fpGapOkPlus 3 6569855608330 6569855608331 2702959185 k := by
  exact checkFPPlusTree_mem_local 10 1 583 k (by decide) fpChkP_ninety_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_ninety_five_m3_0 : checkOddTreeFuel 95 true false 3 17 4 1 9 = true := rfl
private theorem oddChkP_ninety_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 18) :
    syrFuelUnif 95 true x 17 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 9 x (by decide) oddChkP_ninety_five_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`95x + 1, m = 3`: EMPTY (`False`)** -/
theorem ninety_five_plus_m3_empty (C : AxbMCycle 95 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_five_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 2702959185) (Tcert := 18) (by decide) (by decide) C i₀ hmin
    fp_ratio_95 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_ninety_five_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_ninety_five_m3_0 : checkFPMinusTree 3 6569855608330 6569855608331 725465760 10 1 583 = true := rfl
private theorem fpChkM_ninety_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 583) :
    fpGapOkMinus 3 6569855608330 6569855608331 725465760 k := by
  exact checkFPMinusTree_mem_local 10 1 583 k (by decide) fpChkM_ninety_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_ninety_five_m3_0 : checkOddTreeFuel 95 false false 3 11 5 1 32 = true := rfl
private theorem oddChkM_ninety_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 65) :
    syrFuelUnif 95 false x 11 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 32 x (by decide) oddChkM_ninety_five_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`95x - 1, m = 3`: EMPTY (`False`)** -/
theorem ninety_five_minus_m3_empty (C : AxbMCycle 95 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_five_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 725465760) (Tcert := 65) (by decide) (by decide) C i₀ hmin
    fp_ratio_95 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_ninety_five_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem ninety_seven_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 97 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 10 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log97_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 97) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4574710978503382822116721621703961713808914896 4574710978503382822116721621703961713808914908 (2 ^ 61 - 1) 10
      [(120, 9817749754499494077, 1487557485872194628, 9382740635056271354, 1421646142821933043, 473, 458),
       (11, 7570, 1147, 33, 5, 43, 43)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log97_45 hD_bound
    [(120, 9817749754499494077, 1487557485872194628, 9382740635056271354, 1421646142821933043, 473, 458),
       (11, 7570, 1147, 33, 5, 43, 43)] (2 ^ 61 - 1) 10 hchk (by omega)

private theorem fpChkP_ninety_seven_m1_0 : checkFPPlusTree 1 6599912842187 6599912842188 435789060 4 1 10 = true := rfl
private theorem fpChkP_ninety_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 10) :
    fpGapOkPlus 1 6599912842187 6599912842188 435789060 k := by
  exact checkFPPlusTree_mem_local 4 1 10 k (by decide) fpChkP_ninety_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_ninety_seven_m1_0 : checkOddTreeFuel 97 true false 1 7 5 1 17 = true := rfl
private theorem oddChkP_ninety_seven_m1_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 35) :
    syrFuelUnif 97 true x 7 x (1 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 17 x (by decide) oddChkP_ninety_seven_m1_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`97x + 1, m = 1`: EMPTY (`False`)** -/
theorem ninety_seven_plus_m1_empty (C : AxbMCycle 97 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_seven_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 435789060) (Tcert := 35) (by decide) (by decide) C i₀ hmin
    fp_ratio_97 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_ninety_seven_m1_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_ninety_seven_m1_0 : checkFPMinusTree 1 6599912842187 6599912842188 199389895309 4 1 10 = true := rfl
private theorem fpChkM_ninety_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 10) :
    fpGapOkMinus 1 6599912842187 6599912842188 199389895309 k := by
  exact checkFPMinusTree_mem_local 4 1 10 k (by decide) fpChkM_ninety_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`97x - 1, m = 1`: EMPTY (`False`)** -/
theorem ninety_seven_minus_m1_empty (C : AxbMCycle 97 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_seven_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 199389895309) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_97 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem ninety_seven_m2_D :
    ∑ j ∈ Finset.range 2, (((4574710978503382822116721621703961713808914908 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((760 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_ninety_seven_m2 :
    checkFareyChain 2 760 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4574710978503382822116721621703961713808914896 4574710978503382822116721621703961713808914908 (2 ^ 61 - 1) 68
      [(884, 9817749754499494077, 1487557485872194628, 9382740635056271354, 1421646142821933043, 465, 451),
       (69, 7570, 1147, 33, 5, 36, 36)] = true := rfl

private theorem ninety_seven_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 97 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 68 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log97_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ninety_seven_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 97) (m := 2) (Dnum := 760) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log97_45 hD_bound
    [(884, 9817749754499494077, 1487557485872194628, 9382740635056271354, 1421646142821933043, 465, 451),
       (69, 7570, 1147, 33, 5, 36, 36)] (2 ^ 61 - 1) 68 fareyChk_ninety_seven_m2 (by omega)

private theorem fpChkP_ninety_seven_m2_0 : checkFPPlusTree 2 6599912842187 6599912842188 435789060 7 1 68 = true := rfl
private theorem fpChkP_ninety_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 68) :
    fpGapOkPlus 2 6599912842187 6599912842188 435789060 k := by
  exact checkFPPlusTree_mem_local 7 1 68 k (by decide) fpChkP_ninety_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_ninety_seven_m2_0 : checkOddTreeFuel 97 true false 2 10 6 1 35 = true := rfl
private theorem oddChkP_ninety_seven_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 70) :
    syrFuelUnif 97 true x 10 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 35 x (by decide) oddChkP_ninety_seven_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`97x + 1, m = 2`: EMPTY (`False`)** -/
theorem ninety_seven_plus_m2_empty (C : AxbMCycle 97 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_seven_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 435789060) (Tcert := 70) (by decide) (by decide) C i₀ hmin
    fp_ratio_97 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_ninety_seven_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_ninety_seven_m2_0 : checkFPMinusTree 2 6599912842187 6599912842188 194160426529 7 1 68 = true := rfl
private theorem fpChkM_ninety_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 68) :
    fpGapOkMinus 2 6599912842187 6599912842188 194160426529 k := by
  exact checkFPMinusTree_mem_local 7 1 68 k (by decide) fpChkM_ninety_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`97x - 1, m = 2`: EMPTY (`False`)** -/
theorem ninety_seven_minus_m2_empty (C : AxbMCycle 97 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_seven_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 194160426529) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_97 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem ninety_seven_m3_D :
    ∑ j ∈ Finset.range 3, (((4574710978503382822116721621703961713808914908 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5116 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_ninety_seven_m3 :
    checkFareyChain 3 5116 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4574710978503382822116721621703961713808914896 4574710978503382822116721621703961713808914908 (2 ^ 61 - 1) 370
      [(5833, 9817749754499494077, 1487557485872194628, 9382740635056271354, 1421646142821933043, 456, 442),
       (985, 30287, 4589, 15160, 2297, 77, 63),
       (371, 7570, 1147, 33, 5, 29, 29)] = true := rfl

private theorem ninety_seven_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 97 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 370 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log97_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ninety_seven_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 97) (m := 3) (Dnum := 5116) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log97_45 hD_bound
    [(5833, 9817749754499494077, 1487557485872194628, 9382740635056271354, 1421646142821933043, 456, 442),
       (985, 30287, 4589, 15160, 2297, 77, 63),
       (371, 7570, 1147, 33, 5, 29, 29)] (2 ^ 61 - 1) 370 fareyChk_ninety_seven_m3 (by omega)

private theorem fpChkP_ninety_seven_m3_0 : checkFPPlusTree 3 6599912842187 6599912842188 435789060 9 1 370 = true := rfl
private theorem fpChkP_ninety_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 370) :
    fpGapOkPlus 3 6599912842187 6599912842188 435789060 k := by
  exact checkFPPlusTree_mem_local 9 1 370 k (by decide) fpChkP_ninety_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_ninety_seven_m3_0 : checkOddTreeFuel 97 true false 3 16 6 1 52 = true := rfl
private theorem oddChkP_ninety_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 105) :
    syrFuelUnif 97 true x 16 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 52 x (by decide) oddChkP_ninety_seven_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`97x + 1, m = 3`: EMPTY (`False`)** -/
theorem ninety_seven_plus_m3_empty (C : AxbMCycle 97 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_seven_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 435789060) (Tcert := 105) (by decide) (by decide) C i₀ hmin
    fp_ratio_97 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_ninety_seven_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_ninety_seven_m3_0 : checkFPMinusTree 3 6599912842187 6599912842188 168013082629 9 1 370 = true := rfl
private theorem fpChkM_ninety_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 370) :
    fpGapOkMinus 3 6599912842187 6599912842188 168013082629 k := by
  exact checkFPMinusTree_mem_local 9 1 370 k (by decide) fpChkM_ninety_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`97x - 1, m = 3`: EMPTY (`False`)** -/
theorem ninety_seven_minus_m3_empty (C : AxbMCycle 97 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_seven_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 168013082629) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_97 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem ninety_nine_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 99 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log99_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 99) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4595119850134589926852434051810180709116687963 4595119850134589926852434051810180709116687973 (2 ^ 61 - 1) 3
      [(119, 3555014491288067663, 536253319141153209, 89706622232538151685, 13531723721247160228, 469, 469),
       (12, 769, 116, 179, 27, 46, 36),
       (7, 53, 8, 73, 11, 23, 20),
       (4, 33, 5, 20, 3, 15, 14)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log99_45 hD_bound
    [(119, 3555014491288067663, 536253319141153209, 89706622232538151685, 13531723721247160228, 469, 469),
       (12, 769, 116, 179, 27, 46, 36),
       (7, 53, 8, 73, 11, 23, 20),
       (4, 33, 5, 20, 3, 15, 14)] (2 ^ 61 - 1) 3 hchk (by omega)

private theorem fpChkP_ninety_nine_m1_0 : checkFPPlusTree 1 6629356620079 6629356620080 111930139760 2 1 3 = true := rfl
private theorem fpChkP_ninety_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkPlus 1 6629356620079 6629356620080 111930139760 k := by
  exact checkFPPlusTree_mem_local 2 1 3 k (by decide) fpChkP_ninety_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`99x + 1, m = 1`: EMPTY (`False`)** -/
theorem ninety_nine_plus_m1_empty (C : AxbMCycle 99 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_nine_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 111930139760) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_99 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_ninety_nine_m1_0 : checkFPMinusTree 1 6629356620079 6629356620080 258713240158 2 1 3 = true := rfl
private theorem fpChkM_ninety_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkMinus 1 6629356620079 6629356620080 258713240158 k := by
  exact checkFPMinusTree_mem_local 2 1 3 k (by decide) fpChkM_ninety_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`99x - 1, m = 1`: EMPTY (`False`)** -/
theorem ninety_nine_minus_m1_empty (C : AxbMCycle 99 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_nine_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 258713240158) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_99 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem ninety_nine_m2_D :
    ∑ j ∈ Finset.range 2, (((4595119850134589926852434051810180709116687973 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((763 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_ninety_nine_m2 :
    checkFareyChain 2 763 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4595119850134589926852434051810180709116687963 4595119850134589926852434051810180709116687973 (2 ^ 61 - 1) 58
      [(880, 3555014491288067663, 536253319141153209, 89706622232538151685, 13531723721247160228, 461, 461),
       (111, 2665, 402, 3613, 545, 52, 58),
       (65, 590, 89, 179, 27, 34, 30),
       (59, 411, 62, 179, 27, 29, 30)] = true := rfl

private theorem ninety_nine_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 99 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 58 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log99_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ninety_nine_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 99) (m := 2) (Dnum := 763) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log99_45 hD_bound
    [(880, 3555014491288067663, 536253319141153209, 89706622232538151685, 13531723721247160228, 461, 461),
       (111, 2665, 402, 3613, 545, 52, 58),
       (65, 590, 89, 179, 27, 34, 30),
       (59, 411, 62, 179, 27, 29, 30)] (2 ^ 61 - 1) 58 fareyChk_ninety_nine_m2 (by omega)

private theorem fpChkP_ninety_nine_m2_0 : checkFPPlusTree 2 6629356620079 6629356620080 7371257840 6 1 58 = true := rfl
private theorem fpChkP_ninety_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 58) :
    fpGapOkPlus 2 6629356620079 6629356620080 7371257840 k := by
  exact checkFPPlusTree_mem_local 6 1 58 k (by decide) fpChkP_ninety_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_ninety_nine_m2_0 : checkOddTreeFuel 99 true true 2 3 1 1 2 = true := rfl
private theorem oddChkP_ninety_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 5) :
    syrFuelUnif 99 true x 3 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkP_ninety_nine_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`99x + 1, m = 2`: EMPTY (`False`)** -/
theorem ninety_nine_plus_m2_empty (C : AxbMCycle 99 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_nine_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 7371257840) (Tcert := 5) (by decide) (by decide) C i₀ hmin
    fp_ratio_99 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_ninety_nine_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_ninety_nine_m2_0 : checkFPMinusTree 2 6629356620079 6629356620080 27481702765 6 1 58 = true := rfl
private theorem fpChkM_ninety_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 58) :
    fpGapOkMinus 2 6629356620079 6629356620080 27481702765 k := by
  exact checkFPMinusTree_mem_local 6 1 58 k (by decide) fpChkM_ninety_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_ninety_nine_m2_0 : checkOddTreeFuel 99 false true 2 8 0 1 1 = true := rfl
private theorem oddChkM_ninety_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 99 false x 8 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_ninety_nine_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`99x - 1, m = 2`: EMPTY (`False`)** -/
theorem ninety_nine_minus_m2_empty (C : AxbMCycle 99 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_nine_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 27481702765) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_99 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_ninety_nine_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem ninety_nine_m3_D :
    ∑ j ∈ Finset.range 3, (((4595119850134589926852434051810180709116687973 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5158 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_ninety_nine_m3 :
    checkFareyChain 3 5158 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4595119850134589926852434051810180709116687963 4595119850134589926852434051810180709116687973 (2 ^ 61 - 1) 644
      [(5842, 3555014491288067663, 536253319141153209, 89706622232538151685, 13531723721247160228, 453, 453),
       (864, 9891, 1492, 33286, 5021, 67, 64),
       (645, 2665, 402, 3613, 545, 44, 50)] = true := rfl

private theorem ninety_nine_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 99 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 644 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log99_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact ninety_nine_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 99) (m := 3) (Dnum := 5158) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log99_45 hD_bound
    [(5842, 3555014491288067663, 536253319141153209, 89706622232538151685, 13531723721247160228, 453, 453),
       (864, 9891, 1492, 33286, 5021, 67, 64),
       (645, 2665, 402, 3613, 545, 44, 50)] (2 ^ 61 - 1) 644 fareyChk_ninety_nine_m3 (by omega)

private theorem fpChkP_ninety_nine_m3_0 : checkFPPlusTree 3 6629356620079 6629356620080 642056400 10 1 644 = true := rfl
private theorem fpChkP_ninety_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 644) :
    fpGapOkPlus 3 6629356620079 6629356620080 642056400 k := by
  exact checkFPPlusTree_mem_local 10 1 644 k (by decide) fpChkP_ninety_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_ninety_nine_m3_0 : checkOddTreeFuel 99 true true 3 10 6 1 35 = true := rfl
private theorem oddChkP_ninety_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 70) :
    syrFuelUnif 99 true x 10 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 35 x (by decide) oddChkP_ninety_nine_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`99x + 1, m = 3`: EMPTY (`False`)** -/
theorem ninety_nine_plus_m3_empty (C : AxbMCycle 99 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_nine_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_ninety_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 642056400) (Tcert := 70) (by decide) (by decide) C i₀ hmin
    fp_ratio_99 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_ninety_nine_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_ninety_nine_m3_0 : checkFPMinusTree 3 6629356620079 6629356620080 1361271758 10 1 644 = true := rfl
private theorem fpChkM_ninety_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 644) :
    fpGapOkMinus 3 6629356620079 6629356620080 1361271758 k := by
  exact checkFPMinusTree_mem_local 10 1 644 k (by decide) fpChkM_ninety_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_ninety_nine_m3_0 : checkOddTreeFuel 99 false true 3 18 4 1 16 = true := rfl
private theorem oddChkM_ninety_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 33) :
    syrFuelUnif 99 false x 18 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 16 x (by decide) oddChkM_ninety_nine_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`99x - 1, m = 3`: EMPTY (`False`)** -/
theorem ninety_nine_minus_m3_empty (C : AxbMCycle 99 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := ninety_nine_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_ninety_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 1361271758) (Tcert := 33) (by decide) (by decide) C i₀ hmin
    fp_ratio_99 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_ninety_nine_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem one_hundred_one_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 101 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 5 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log101_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 101) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4615120516841259450884198266912989156890882578 4615120516841259450884198266912989156890882593 (2 ^ 61 - 1) 5
      [(120, 14149580244934796020, 2125132294399106133, 12840259035299803897, 1928484709229003015, 475, 462),
       (13, 779, 117, 526, 79, 41, 51),
       (6, 73, 11, 20, 3, 14, 20)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log101_45 hD_bound
    [(120, 14149580244934796020, 2125132294399106133, 12840259035299803897, 1928484709229003015, 475, 462),
       (13, 779, 117, 526, 79, 41, 51),
       (6, 73, 11, 20, 3, 14, 20)] (2 ^ 61 - 1) 5 hchk (by omega)

private theorem fpChkP_one_hundred_one_m1_0 : checkFPPlusTree 1 6658211482751 6658211482752 25365551744 3 1 5 = true := rfl
private theorem fpChkP_one_hundred_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkPlus 1 6658211482751 6658211482752 25365551744 k := by
  exact checkFPPlusTree_mem_local 3 1 5 k (by decide) fpChkP_one_hundred_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`101x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_one_plus_m1_empty (C : AxbMCycle 101 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_one_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 25365551744) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_101 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_one_m1_0 : checkFPMinusTree 1 6658211482751 6658211482752 291057413755 3 1 5 = true := rfl
private theorem fpChkM_one_hundred_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkMinus 1 6658211482751 6658211482752 291057413755 k := by
  exact checkFPMinusTree_mem_local 3 1 5 k (by decide) fpChkM_one_hundred_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`101x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_one_minus_m1_empty (C : AxbMCycle 101 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_one_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 291057413755) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_101 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_one_m2_D :
    ∑ j ∈ Finset.range 2, (((4615120516841259450884198266912989156890882593 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((766 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_one_m2 :
    checkFareyChain 2 766 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4615120516841259450884198266912989156890882578 4615120516841259450884198266912989156890882593 (2 ^ 61 - 1) 86
      [(897, 14149580244934796020, 2125132294399106133, 12840259035299803897, 1928484709229003015, 468, 454),
       (119, 4987, 749, 5513, 828, 62, 58),
       (87, 779, 117, 526, 79, 34, 44)] = true := rfl

private theorem one_hundred_one_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 101 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 86 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log101_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_one_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 101) (m := 2) (Dnum := 766) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log101_45 hD_bound
    [(897, 14149580244934796020, 2125132294399106133, 12840259035299803897, 1928484709229003015, 468, 454),
       (119, 4987, 749, 5513, 828, 62, 58),
       (87, 779, 117, 526, 79, 34, 44)] (2 ^ 61 - 1) 86 fareyChk_one_hundred_one_m2 (by omega)

private theorem fpChkP_one_hundred_one_m2_0 : checkFPPlusTree 2 6658211482751 6658211482752 1292862592 7 1 86 = true := rfl
private theorem fpChkP_one_hundred_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 86) :
    fpGapOkPlus 2 6658211482751 6658211482752 1292862592 k := by
  exact checkFPPlusTree_mem_local 7 1 86 k (by decide) fpChkP_one_hundred_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_one_m2_0 : checkOddTreeFuel 101 true false 2 8 4 1 11 = true := rfl
private theorem oddChkP_one_hundred_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 23) :
    syrFuelUnif 101 true x 8 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 11 x (by decide) oddChkP_one_hundred_one_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`101x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_one_plus_m2_empty (C : AxbMCycle 101 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_one_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1292862592) (Tcert := 23) (by decide) (by decide) C i₀ hmin
    fp_ratio_101 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_one_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_one_m2_0 : checkFPMinusTree 2 6658211482751 6658211482752 12036344538 7 1 86 = true := rfl
private theorem fpChkM_one_hundred_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 86) :
    fpGapOkMinus 2 6658211482751 6658211482752 12036344538 k := by
  exact checkFPMinusTree_mem_local 7 1 86 k (by decide) fpChkM_one_hundred_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_one_m2_0 : checkOddTreeFuel 101 false false 2 3 0 1 1 = true := rfl
private theorem oddChkM_one_hundred_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 101 false x 3 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_one_hundred_one_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`101x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_one_minus_m2_empty (C : AxbMCycle 101 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_one_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 12036344538) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_101 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_one_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_one_m3_D :
    ∑ j ∈ Finset.range 3, (((4615120516841259450884198266912989156890882593 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5199 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_one_m3 :
    checkFareyChain 3 5199 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4615120516841259450884198266912989156890882578 4615120516841259450884198266912989156890882593 (2 ^ 61 - 1) 558
      [(5966, 14149580244934796020, 2125132294399106133, 12840259035299803897, 1928484709229003015, 459, 446),
       (884, 35961, 5401, 15487, 2326, 68, 68),
       (702, 4987, 749, 5513, 828, 54, 50),
       (598, 4461, 670, 526, 79, 46, 36),
       (559, 3935, 591, 526, 79, 43, 36)] = true := rfl

private theorem one_hundred_one_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 101 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 558 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log101_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_one_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 101) (m := 3) (Dnum := 5199) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log101_45 hD_bound
    [(5966, 14149580244934796020, 2125132294399106133, 12840259035299803897, 1928484709229003015, 459, 446),
       (884, 35961, 5401, 15487, 2326, 68, 68),
       (702, 4987, 749, 5513, 828, 54, 50),
       (598, 4461, 670, 526, 79, 46, 36),
       (559, 3935, 591, 526, 79, 43, 36)] (2 ^ 61 - 1) 558 fareyChk_one_hundred_one_m3 (by omega)

private theorem fpChkP_one_hundred_one_m3_0 : checkFPPlusTree 3 6658211482751 6658211482752 1292862592 10 1 558 = true := rfl
private theorem fpChkP_one_hundred_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 558) :
    fpGapOkPlus 3 6658211482751 6658211482752 1292862592 k := by
  exact checkFPPlusTree_mem_local 10 1 558 k (by decide) fpChkP_one_hundred_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_one_m3_0 : checkOddTreeFuel 101 true false 3 10 5 1 17 = true := rfl
private theorem oddChkP_one_hundred_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 34) :
    syrFuelUnif 101 true x 10 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 17 x (by decide) oddChkP_one_hundred_one_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`101x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_one_plus_m3_empty (C : AxbMCycle 101 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_one_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1292862592) (Tcert := 34) (by decide) (by decide) C i₀ hmin
    fp_ratio_101 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_one_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_one_m3_0 : checkFPMinusTree 3 6658211482751 6658211482752 4279168512 10 1 558 = true := rfl
private theorem fpChkM_one_hundred_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 558) :
    fpGapOkMinus 3 6658211482751 6658211482752 4279168512 k := by
  exact checkFPMinusTree_mem_local 10 1 558 k (by decide) fpChkM_one_hundred_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_one_m3_0 : checkOddTreeFuel 101 false false 3 11 3 1 5 = true := rfl
private theorem oddChkM_one_hundred_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 11) :
    syrFuelUnif 101 false x 11 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 5 x (by decide) oddChkM_one_hundred_one_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`101x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_one_minus_m3_empty (C : AxbMCycle 101 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_one_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 4279168512) (Tcert := 11) (by decide) (by decide) C i₀ hmin
    fp_ratio_101 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_one_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

end RouteCHigherCensus

/-! ## §4. Master Capstone -/

/-- **Master Capstone (`eleven_twelve_cycles_and_sixty_one_to_hundred_one_zero_pnt_master`)**:
Unifies ALL **143** unconditional ZERO-PNT / ZERO-`N₀`-sieve cycle theorems across
`3x + 1 m = 11, 12` (`AxbMCycle` & `MCycle`), `9x ± 1 m = 7`, `11x + 1 m = 7`, `15x ± 1 m = 6`,
`a ∈ {43..49} m = 4`, and the complete `a ∈ [61..101]` (`m = 1..3`, `126` sign-cases) Route-C census. -/
theorem eleven_twelve_cycles_and_sixty_one_to_hundred_one_zero_pnt_master :
    (∀ C : AxbMCycle 3 1 11, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (∀ C : MCycle 11, (∀ i, C.x i = 1) ∧ ¬ Function.Injective C.x ∧ ¬ (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C).IsPrimitive) ∧
    (∀ C : AxbMCycle 3 1 12, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (∀ C : MCycle 12, (∀ i, C.x i = 1) ∧ ¬ Function.Injective C.x ∧ ¬ (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C).IsPrimitive) ∧
    (AxbMCycle 9 1 7 → False) ∧
    (∀ C : AxbMCycle 9 (-1) 7, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 11 1 7 → False) ∧
    (∀ C : AxbMCycle 15 1 6, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 15 (-1) 6 → False) ∧
    (AxbMCycle 43 1 4 → False) ∧
    (AxbMCycle 43 (-1) 4 → False) ∧
    (AxbMCycle 45 1 4 → False) ∧
    (AxbMCycle 45 (-1) 4 → False) ∧
    (AxbMCycle 47 1 4 → False) ∧
    (AxbMCycle 47 (-1) 4 → False) ∧
    (AxbMCycle 49 1 4 → False) ∧
    (AxbMCycle 49 (-1) 4 → False) ∧
    (AxbMCycle 61 1 1 → False) ∧
    (AxbMCycle 61 (-1) 1 → False) ∧
    (AxbMCycle 61 1 2 → False) ∧
    (AxbMCycle 61 (-1) 2 → False) ∧
    (AxbMCycle 61 1 3 → False) ∧
    (AxbMCycle 61 (-1) 3 → False) ∧
    (∀ C : AxbMCycle 63 1 1, ∀ i, C.t i = 1) ∧
    (AxbMCycle 63 (-1) 1 → False) ∧
    (∀ C : AxbMCycle 63 1 2, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 63 (-1) 2 → False) ∧
    (∀ C : AxbMCycle 63 1 3, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 63 (-1) 3 → False) ∧
    (AxbMCycle 65 1 1 → False) ∧
    (∀ C : AxbMCycle 65 (-1) 1, ∀ i, C.t i = 1) ∧
    (AxbMCycle 65 1 2 → False) ∧
    (∀ C : AxbMCycle 65 (-1) 2, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 65 1 3 → False) ∧
    (∀ C : AxbMCycle 65 (-1) 3, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 67 1 1 → False) ∧
    (AxbMCycle 67 (-1) 1 → False) ∧
    (AxbMCycle 67 1 2 → False) ∧
    (AxbMCycle 67 (-1) 2 → False) ∧
    (AxbMCycle 67 1 3 → False) ∧
    (AxbMCycle 67 (-1) 3 → False) ∧
    (AxbMCycle 69 1 1 → False) ∧
    (AxbMCycle 69 (-1) 1 → False) ∧
    (AxbMCycle 69 1 2 → False) ∧
    (AxbMCycle 69 (-1) 2 → False) ∧
    (AxbMCycle 69 1 3 → False) ∧
    (AxbMCycle 69 (-1) 3 → False) ∧
    (AxbMCycle 71 1 1 → False) ∧
    (AxbMCycle 71 (-1) 1 → False) ∧
    (AxbMCycle 71 1 2 → False) ∧
    (AxbMCycle 71 (-1) 2 → False) ∧
    (AxbMCycle 71 1 3 → False) ∧
    (AxbMCycle 71 (-1) 3 → False) ∧
    (AxbMCycle 73 1 1 → False) ∧
    (AxbMCycle 73 (-1) 1 → False) ∧
    (AxbMCycle 73 1 2 → False) ∧
    (AxbMCycle 73 (-1) 2 → False) ∧
    (AxbMCycle 73 1 3 → False) ∧
    (AxbMCycle 73 (-1) 3 → False) ∧
    (AxbMCycle 75 1 1 → False) ∧
    (AxbMCycle 75 (-1) 1 → False) ∧
    (AxbMCycle 75 1 2 → False) ∧
    (AxbMCycle 75 (-1) 2 → False) ∧
    (AxbMCycle 75 1 3 → False) ∧
    (AxbMCycle 75 (-1) 3 → False) ∧
    (AxbMCycle 77 1 1 → False) ∧
    (AxbMCycle 77 (-1) 1 → False) ∧
    (AxbMCycle 77 1 2 → False) ∧
    (AxbMCycle 77 (-1) 2 → False) ∧
    (AxbMCycle 77 1 3 → False) ∧
    (AxbMCycle 77 (-1) 3 → False) ∧
    (AxbMCycle 79 1 1 → False) ∧
    (AxbMCycle 79 (-1) 1 → False) ∧
    (AxbMCycle 79 1 2 → False) ∧
    (AxbMCycle 79 (-1) 2 → False) ∧
    (AxbMCycle 79 1 3 → False) ∧
    (AxbMCycle 79 (-1) 3 → False) ∧
    (AxbMCycle 81 1 1 → False) ∧
    (AxbMCycle 81 (-1) 1 → False) ∧
    (AxbMCycle 81 1 2 → False) ∧
    (AxbMCycle 81 (-1) 2 → False) ∧
    (AxbMCycle 81 1 3 → False) ∧
    (AxbMCycle 81 (-1) 3 → False) ∧
    (AxbMCycle 83 1 1 → False) ∧
    (AxbMCycle 83 (-1) 1 → False) ∧
    (AxbMCycle 83 1 2 → False) ∧
    (AxbMCycle 83 (-1) 2 → False) ∧
    (AxbMCycle 83 1 3 → False) ∧
    (AxbMCycle 83 (-1) 3 → False) ∧
    (AxbMCycle 85 1 1 → False) ∧
    (AxbMCycle 85 (-1) 1 → False) ∧
    (AxbMCycle 85 1 2 → False) ∧
    (AxbMCycle 85 (-1) 2 → False) ∧
    (AxbMCycle 85 1 3 → False) ∧
    (AxbMCycle 85 (-1) 3 → False) ∧
    (AxbMCycle 87 1 1 → False) ∧
    (AxbMCycle 87 (-1) 1 → False) ∧
    (AxbMCycle 87 1 2 → False) ∧
    (AxbMCycle 87 (-1) 2 → False) ∧
    (AxbMCycle 87 1 3 → False) ∧
    (AxbMCycle 87 (-1) 3 → False) ∧
    (AxbMCycle 89 1 1 → False) ∧
    (AxbMCycle 89 (-1) 1 → False) ∧
    (AxbMCycle 89 1 2 → False) ∧
    (AxbMCycle 89 (-1) 2 → False) ∧
    (AxbMCycle 89 1 3 → False) ∧
    (AxbMCycle 89 (-1) 3 → False) ∧
    (AxbMCycle 91 1 1 → False) ∧
    (AxbMCycle 91 (-1) 1 → False) ∧
    (AxbMCycle 91 1 2 → False) ∧
    (AxbMCycle 91 (-1) 2 → False) ∧
    (AxbMCycle 91 1 3 → False) ∧
    (AxbMCycle 91 (-1) 3 → False) ∧
    (AxbMCycle 93 1 1 → False) ∧
    (AxbMCycle 93 (-1) 1 → False) ∧
    (AxbMCycle 93 1 2 → False) ∧
    (AxbMCycle 93 (-1) 2 → False) ∧
    (AxbMCycle 93 1 3 → False) ∧
    (AxbMCycle 93 (-1) 3 → False) ∧
    (AxbMCycle 95 1 1 → False) ∧
    (AxbMCycle 95 (-1) 1 → False) ∧
    (AxbMCycle 95 1 2 → False) ∧
    (AxbMCycle 95 (-1) 2 → False) ∧
    (AxbMCycle 95 1 3 → False) ∧
    (AxbMCycle 95 (-1) 3 → False) ∧
    (AxbMCycle 97 1 1 → False) ∧
    (AxbMCycle 97 (-1) 1 → False) ∧
    (AxbMCycle 97 1 2 → False) ∧
    (AxbMCycle 97 (-1) 2 → False) ∧
    (AxbMCycle 97 1 3 → False) ∧
    (AxbMCycle 97 (-1) 3 → False) ∧
    (AxbMCycle 99 1 1 → False) ∧
    (AxbMCycle 99 (-1) 1 → False) ∧
    (AxbMCycle 99 1 2 → False) ∧
    (AxbMCycle 99 (-1) 2 → False) ∧
    (AxbMCycle 99 1 3 → False) ∧
    (AxbMCycle 99 (-1) 3 → False) ∧
    (AxbMCycle 101 1 1 → False) ∧
    (AxbMCycle 101 (-1) 1 → False) ∧
    (AxbMCycle 101 1 2 → False) ∧
    (AxbMCycle 101 (-1) 2 → False) ∧
    (AxbMCycle 101 1 3 → False) ∧
    (AxbMCycle 101 (-1) 3 → False) :=
  ⟨three_x_plus_one_eleven_cycles_complete_zero_sieve,
   mCycle_eleven_all_one_zero_sieve,
   three_x_plus_one_twelve_cycles_complete_zero_sieve,
   mCycle_twelve_all_one_zero_sieve,
   nine_x_plus_one_no_seven_cycle,
   nine_x_minus_one_seven_cycles_complete,
   eleven_plus_m7_empty,
   fifteen_plus_m6_only_one,
   fifteen_minus_m6_empty,
   forty_three_plus_m4_empty,
   forty_three_minus_m4_empty,
   forty_five_plus_m4_empty,
   forty_five_minus_m4_empty,
   forty_seven_plus_m4_empty,
   forty_seven_minus_m4_empty,
   forty_nine_plus_m4_empty,
   forty_nine_minus_m4_empty,
   sixty_one_plus_m1_empty,
   sixty_one_minus_m1_empty,
   sixty_one_plus_m2_empty,
   sixty_one_minus_m2_empty,
   sixty_one_plus_m3_empty,
   sixty_one_minus_m3_empty,
   sixty_three_plus_m1_only_one,
   sixty_three_minus_m1_empty,
   sixty_three_plus_m2_only_one,
   sixty_three_minus_m2_empty,
   sixty_three_plus_m3_only_one,
   sixty_three_minus_m3_empty,
   sixty_five_plus_m1_empty,
   sixty_five_minus_m1_only_one,
   sixty_five_plus_m2_empty,
   sixty_five_minus_m2_only_one,
   sixty_five_plus_m3_empty,
   sixty_five_minus_m3_only_one,
   sixty_seven_plus_m1_empty,
   sixty_seven_minus_m1_empty,
   sixty_seven_plus_m2_empty,
   sixty_seven_minus_m2_empty,
   sixty_seven_plus_m3_empty,
   sixty_seven_minus_m3_empty,
   sixty_nine_plus_m1_empty,
   sixty_nine_minus_m1_empty,
   sixty_nine_plus_m2_empty,
   sixty_nine_minus_m2_empty,
   sixty_nine_plus_m3_empty,
   sixty_nine_minus_m3_empty,
   seventy_one_plus_m1_empty,
   seventy_one_minus_m1_empty,
   seventy_one_plus_m2_empty,
   seventy_one_minus_m2_empty,
   seventy_one_plus_m3_empty,
   seventy_one_minus_m3_empty,
   seventy_three_plus_m1_empty,
   seventy_three_minus_m1_empty,
   seventy_three_plus_m2_empty,
   seventy_three_minus_m2_empty,
   seventy_three_plus_m3_empty,
   seventy_three_minus_m3_empty,
   seventy_five_plus_m1_empty,
   seventy_five_minus_m1_empty,
   seventy_five_plus_m2_empty,
   seventy_five_minus_m2_empty,
   seventy_five_plus_m3_empty,
   seventy_five_minus_m3_empty,
   seventy_seven_plus_m1_empty,
   seventy_seven_minus_m1_empty,
   seventy_seven_plus_m2_empty,
   seventy_seven_minus_m2_empty,
   seventy_seven_plus_m3_empty,
   seventy_seven_minus_m3_empty,
   seventy_nine_plus_m1_empty,
   seventy_nine_minus_m1_empty,
   seventy_nine_plus_m2_empty,
   seventy_nine_minus_m2_empty,
   seventy_nine_plus_m3_empty,
   seventy_nine_minus_m3_empty,
   eighty_one_plus_m1_empty,
   eighty_one_minus_m1_empty,
   eighty_one_plus_m2_empty,
   eighty_one_minus_m2_empty,
   eighty_one_plus_m3_empty,
   eighty_one_minus_m3_empty,
   eighty_three_plus_m1_empty,
   eighty_three_minus_m1_empty,
   eighty_three_plus_m2_empty,
   eighty_three_minus_m2_empty,
   eighty_three_plus_m3_empty,
   eighty_three_minus_m3_empty,
   eighty_five_plus_m1_empty,
   eighty_five_minus_m1_empty,
   eighty_five_plus_m2_empty,
   eighty_five_minus_m2_empty,
   eighty_five_plus_m3_empty,
   eighty_five_minus_m3_empty,
   eighty_seven_plus_m1_empty,
   eighty_seven_minus_m1_empty,
   eighty_seven_plus_m2_empty,
   eighty_seven_minus_m2_empty,
   eighty_seven_plus_m3_empty,
   eighty_seven_minus_m3_empty,
   eighty_nine_plus_m1_empty,
   eighty_nine_minus_m1_empty,
   eighty_nine_plus_m2_empty,
   eighty_nine_minus_m2_empty,
   eighty_nine_plus_m3_empty,
   eighty_nine_minus_m3_empty,
   ninety_one_plus_m1_empty,
   ninety_one_minus_m1_empty,
   ninety_one_plus_m2_empty,
   ninety_one_minus_m2_empty,
   ninety_one_plus_m3_empty,
   ninety_one_minus_m3_empty,
   ninety_three_plus_m1_empty,
   ninety_three_minus_m1_empty,
   ninety_three_plus_m2_empty,
   ninety_three_minus_m2_empty,
   ninety_three_plus_m3_empty,
   ninety_three_minus_m3_empty,
   ninety_five_plus_m1_empty,
   ninety_five_minus_m1_empty,
   ninety_five_plus_m2_empty,
   ninety_five_minus_m2_empty,
   ninety_five_plus_m3_empty,
   ninety_five_minus_m3_empty,
   ninety_seven_plus_m1_empty,
   ninety_seven_minus_m1_empty,
   ninety_seven_plus_m2_empty,
   ninety_seven_minus_m2_empty,
   ninety_seven_plus_m3_empty,
   ninety_seven_minus_m3_empty,
   ninety_nine_plus_m1_empty,
   ninety_nine_minus_m1_empty,
   ninety_nine_plus_m2_empty,
   ninety_nine_minus_m2_empty,
   ninety_nine_plus_m3_empty,
   ninety_nine_minus_m3_empty,
   one_hundred_one_plus_m1_empty,
   one_hundred_one_minus_m1_empty,
   one_hundred_one_plus_m2_empty,
   one_hundred_one_minus_m2_empty,
   one_hundred_one_plus_m3_empty,
   one_hundred_one_minus_m3_empty⟩

end ElevenTwelveCyclesAndSixtyOneToHundredOneZeroPNT

end
