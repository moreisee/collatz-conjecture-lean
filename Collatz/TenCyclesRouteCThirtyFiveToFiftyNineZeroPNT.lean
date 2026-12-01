module

public import Collatz.ParameterizedOddACycleEliminationZeroPNT
public import Collatz.NineAndSevenXMinusHigherCyclesZeroPNT
public import Collatz.SixCyclesAndSevenXFiveCyclesZeroPNT
public import Collatz.EffectiveLog235AndFiveXOneCycles
public import Collatz.SubsteppedSixFactorRhinLog23
public import Collatz.EffectiveLog2357AndSevenXOneCycles
public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.Log23CF
public import Collatz.MCycles
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Next-Wave ZERO-PNT `3x+1 m=10`, `5x±1 m=8` & Route-C `19..59` Atlas (`55` Sign-Cases)

This module proves **100% unconditionally** — with **ZERO PNT**, **ZERO Baker**,
**ZERO `N₀` bounded `ReachesOne` sieve**, **ZERO compiler option overrides**, and
**ONLY committed `87f5373` dependencies** — all **55** sign-cases (`AxbMCycle` + `MCycle 10`):

1. **§1. `3x + 1`, `m = 10` (ZERO-`N₀`-sieve via `SubsteppedSixFactorRhinLog23` Family A)**:
   `K_max ≤ 27,341 → K ≤ 2,709` (`2` Farey brackets) `→ T_max+ < 11,220` (`37` steps, `3 ∤ x`):
   ONLY `10×{1}` on both `AxbMCycle 3 1 10` and committed `MCycle 10`, ZERO primitive `10`-cycles.
2. **§2. `5x ± 1`, `m = 8` (ZERO-PNT via `EffectiveLog235AndFiveXOneCycles`)**:
   `K_max ≤ 446,380 → K' ≤ 11,171` (`3` Farey brackets) `→ T_max+ < 75,253` (`39` st), `T_max- < 41,851` (`46` st):
   - `5x + 1`: complete 3-family classification (`8×{1}`, `8×{13}`, or `4×{17, 27}` with `K = 12, S = 28`), ZERO primitive `8`-cycles;
   - `5x - 1`: ONLY `8×{1}`, ZERO primitive `8`-cycles.
3. **§3. Higher Route-C Atlas (`a ∈ {19..59}`, `52` Sign-Cases)**:
   - `m = 5` (`a ∈ {19, 23, 25, 27, 29, 31, 33}`, `14` signs): `31x + 1` & `33x - 1` ONLY `5×{1}`, ALL OTHER `12` signs **EMPTY (`False`)**;
   - `m = 4` (`a ∈ {35, 37, 39, 41}`, `8` signs, `41x + 1` `T+ < 217,994`): ALL `8` signs **100% EMPTY (`False`)**;
   - `m = 1, 2, 3` (`a ∈ {51, 53, 55, 57, 59}`, `30` signs): ALL `30` signs **100% EMPTY (`False`)**.
4. **§4. Master Capstone**: `ten_cycles_routeC_thirty_five_to_fifty_nine_zero_pnt_master`.
-/

@[expose] public section

open scoped BigOperators
open FiveAndSevenXOneTwoAndThreeCycles
open ParameterizedOddACycleEliminationZeroPNT

namespace TenCyclesRouteCThirtyFiveToFiftyNineZeroPNT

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

/-- Certified 45-digit bracket for `Real.log 53` (via `atanh(1/5617)` on `2809/2808`). -/
theorem log53_45 :
    ((3970291913552121834144469139029057770359977748 : ℝ) / (SCALE45 : ℝ)) < Real.log 53 ∧ Real.log 53 < ((3970291913552121834144469139029057770359977757 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 5617) (by norm_num) (by norm_num) 6
    (lo := (356061958541929798018761350690117745715484 : ℚ) / (SCALE45 : ℚ))
    (hi := (356061958541929798018761350690117745715485 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 5617 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 5617 : ℚ) : ℝ)) = (2809 : ℝ) / 2808 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (2809 : ℝ) = 2 * Real.log 53 := by
    rw [show (2809 : ℝ) = (53 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (2808 : ℝ) = 3 * Real.log 2 + 3 * Real.log 3 + Real.log 13 := by
    rw [show (2808 : ℝ) = ((2 : ℝ) ^ 3) * ((3 : ℝ) ^ 3) * (13 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h13 := log13_45;
  unfold SCALE45 at hr h2 h3 h13 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h13.1, h13.2]

/-- Certified 45-digit bracket for `Real.log 59` (via `atanh(1/6961)` on `3481/3480`). -/
theorem log59_45 :
    ((4077537443905719450616050373719697624063346781 : ℝ) / (SCALE45 : ℝ)) < Real.log 59 ∧ Real.log 59 < ((4077537443905719450616050373719697624063346795 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 6961) (by norm_num) (by norm_num) 6
    (lo := (287315042918879801127780554240594232588349 : ℚ) / (SCALE45 : ℚ))
    (hi := (287315042918879801127780554240594232588350 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 6961 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 6961 : ℚ) : ℝ)) = (3481 : ℝ) / 3480 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (3481 : ℝ) = 2 * Real.log 59 := by
    rw [show (3481 : ℝ) = (59 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (3480 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 29 := by
    rw [show (3480 : ℝ) = ((2 : ℝ) ^ 3) * (3 : ℝ) * (5 : ℝ) * (29 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h29 := log29_45;
  unfold SCALE45 at hr h2 h3 h5 h29 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h29.1, h29.2]

/-- Certified 45-digit bracket for `Real.log 33` (`log 3 + log 11`). -/
theorem log33_45 :
    ((3496507561466480235457188814887655004469197406 : ℝ) / (SCALE45 : ℝ)) < Real.log 33 ∧ Real.log 33 < ((3496507561466480235457188814887655004469197415 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (33 : ℝ) = Real.log 3 + Real.log 11 := by
    rw [show (33 : ℝ) = 3 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h1 := log3_45; have h2 := log11_45
  unfold SCALE45 at h1 h2 ⊢; constructor <;> linarith

/-- Certified 45-digit bracket for `Real.log 35` (`log 5 + log 7`). -/
theorem log35_45 :
    ((3555348061489413679706112076669367369162686073 : ℝ) / (SCALE45 : ℝ)) < Real.log 35 ∧ Real.log 35 < ((3555348061489413679706112076669367369162686089 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (35 : ℝ) = Real.log 5 + Real.log 7 := by
    rw [show (35 : ℝ) = 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h1 := log5_45; have h2 := log7_45
  unfold SCALE45 at h1 h2 ⊢; constructor <;> linarith

/-- Certified 45-digit bracket for `Real.log 39` (`log 3 + log 13`). -/
theorem log39_45 :
    ((3663561646129646427448732678487844309452758498 : ℝ) / (SCALE45 : ℝ)) < Real.log 39 ∧ Real.log 39 < ((3663561646129646427448732678487844309452758506 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (39 : ℝ) = Real.log 3 + Real.log 13 := by
    rw [show (39 : ℝ) = 3 * 13 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h1 := log3_45; have h2 := log13_45
  unfold SCALE45 at h1 h2 ⊢; constructor <;> linarith

/-- Certified 45-digit bracket for `Real.log 51` (`log 3 + log 17`). -/
theorem log51_45 :
    ((3931825632724325771644779854795652240235693567 : ℝ) / (SCALE45 : ℝ)) < Real.log 51 ∧ Real.log 51 < ((3931825632724325771644779854795652240235693573 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (51 : ℝ) = Real.log 3 + Real.log 17 := by
    rw [show (51 : ℝ) = 3 * 17 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h1 := log3_45; have h2 := log17_45
  unfold SCALE45 at h1 h2 ⊢; constructor <;> linarith

/-- Certified 45-digit bracket for `Real.log 55` (`log 5 + log 11`). -/
theorem log55_45 :
    ((4007333185232470918662702911191316939347308197 : ℝ) / (SCALE45 : ℝ)) < Real.log 55 ∧ Real.log 55 < ((4007333185232470918662702911191316939347308214 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (55 : ℝ) = Real.log 5 + Real.log 11 := by
    rw [show (55 : ℝ) = 5 * 11 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h1 := log5_45; have h2 := log11_45
  unfold SCALE45 at h1 h2 ⊢; constructor <;> linarith

/-- Certified 45-digit bracket for `Real.log 57` (`log 3 + log 19`). -/
theorem log57_45 :
    ((4043051267834550151404272668810379241884869813 : ℝ) / (SCALE45 : ℝ)) < Real.log 57 ∧ Real.log 57 < ((4043051267834550151404272668810379241884869822 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (57 : ℝ) = Real.log 3 + Real.log 19 := by
    rw [show (57 : ℝ) = 3 * 19 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h1 := log3_45; have h2 := log19_45
  unfold SCALE45 at h1 h2 ⊢; constructor <;> linarith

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

private theorem fp_ratio_5 :
    ((2321928094887 : ℝ) / (FP_SCALE : ℝ)) < Real.log 5 / Real.log 2 ∧
      Real.log 5 / Real.log 2 < ((2321928094888 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log5_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_19 :
    ((4247927513443 : ℝ) / (FP_SCALE : ℝ)) < Real.log 19 / Real.log 2 ∧
      Real.log 19 / Real.log 2 < ((4247927513444 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log19_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_23 :
    ((4523561956057 : ℝ) / (FP_SCALE : ℝ)) < Real.log 23 / Real.log 2 ∧
      Real.log 23 / Real.log 2 < ((4523561956058 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log23_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_25 :
    ((4643856189774 : ℝ) / (FP_SCALE : ℝ)) < Real.log 25 / Real.log 2 ∧
      Real.log 25 / Real.log 2 < ((4643856189775 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log25_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_27 :
    ((4754887502163 : ℝ) / (FP_SCALE : ℝ)) < Real.log 27 / Real.log 2 ∧
      Real.log 27 / Real.log 2 < ((4754887502164 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log27_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_29 :
    ((4857980995127 : ℝ) / (FP_SCALE : ℝ)) < Real.log 29 / Real.log 2 ∧
      Real.log 29 / Real.log 2 < ((4857980995128 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log29_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_31 :
    ((4954196310386 : ℝ) / (FP_SCALE : ℝ)) < Real.log 31 / Real.log 2 ∧
      Real.log 31 / Real.log 2 < ((4954196310387 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log31_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_33 :
    ((5044394119358 : ℝ) / (FP_SCALE : ℝ)) < Real.log 33 / Real.log 2 ∧
      Real.log 33 / Real.log 2 < ((5044394119359 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log33_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_35 :
    ((5129283016944 : ℝ) / (FP_SCALE : ℝ)) < Real.log 35 / Real.log 2 ∧
      Real.log 35 / Real.log 2 < ((5129283016945 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log35_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_37 :
    ((5209453365628 : ℝ) / (FP_SCALE : ℝ)) < Real.log 37 / Real.log 2 ∧
      Real.log 37 / Real.log 2 < ((5209453365629 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log37_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_39 :
    ((5285402218862 : ℝ) / (FP_SCALE : ℝ)) < Real.log 39 / Real.log 2 ∧
      Real.log 39 / Real.log 2 < ((5285402218863 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log39_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_41 :
    ((5357552004618 : ℝ) / (FP_SCALE : ℝ)) < Real.log 41 / Real.log 2 ∧
      Real.log 41 / Real.log 2 < ((5357552004619 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log41_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_51 :
    ((5672425341971 : ℝ) / (FP_SCALE : ℝ)) < Real.log 51 / Real.log 2 ∧
      Real.log 51 / Real.log 2 < ((5672425341972 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log51_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_53 :
    ((5727920454563 : ℝ) / (FP_SCALE : ℝ)) < Real.log 53 / Real.log 2 ∧
      Real.log 53 / Real.log 2 < ((5727920454564 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log53_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_55 :
    ((5781359713524 : ℝ) / (FP_SCALE : ℝ)) < Real.log 55 / Real.log 2 ∧
      Real.log 55 / Real.log 2 < ((5781359713525 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log55_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_57 :
    ((5832890014164 : ℝ) / (FP_SCALE : ℝ)) < Real.log 57 / Real.log 2 ∧
      Real.log 57 / Real.log 2 < ((5832890014165 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log57_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_59 :
    ((5882643049361 : ℝ) / (FP_SCALE : ℝ)) < Real.log 59 / Real.log 2 ∧
      Real.log 59 / Real.log 2 < ((5882643049362 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log59_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

end SharedHelpers

/-! ## §1. `3x + 1`, `m = 10` ZERO-`N₀`-Sieve Complete Classification -/

section ThreeXPlusOneTenCycles

private theorem three_ten_D_lt :
    (∑ j ∈ Finset.range 10, (Real.log 3 / Real.log 2) ^ j) < (16932 : ℝ) / 100 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hth_pos : 0 < Real.log 3 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth_lt : Real.log 3 / Real.log 2 <
      ((1098612288668110 : ℝ) / 693147180559945 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]
    have h2lo := (log257_bounds_15).1
    have h3hi := (NineAndSevenXMinusHigherCyclesZeroPNT.log3_bounds_15).2
    push_cast at h2lo h3hi
    nlinarith
  have hsum_lt : (∑ j ∈ Finset.range 10, (Real.log 3 / Real.log 2) ^ j) ≤
      ∑ j ∈ Finset.range 10, ((1098612288668110 : ℝ) / 693147180559945 : ℝ) ^ j := by
    apply Finset.sum_le_sum
    intro j _
    exact pow_le_pow_left₀ (le_of_lt hth_pos) (le_of_lt hth_lt) j
  have hnum : (∑ j ∈ Finset.range 10, ((1098612288668110 : ℝ) / 693147180559945 : ℝ) ^ j) <
      (16932 : ℝ) / 100 := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem three_plus_ten_K_le_27341 (C : AxbMCycle 3 1 10) : C.K ≤ 27341 := by
  by_contra hgt
  have hK : 27342 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hu2 := SixCyclesAndSevenXFiveCyclesZeroPNT.three_u_ge_two (Or.inl rfl) C i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < C.u i₀))
  have hKlog := lt_trans
    (SixCyclesAndSevenXFiveCyclesZeroPNT.three_K_mul_log2_lt_sum_geom_mul_log_u (Or.inl rfl) (by omega) C i₀)
    (mul_lt_mul_of_pos_right three_ten_D_lt hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (27342 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) hu2 (by omega) hKlog (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat C.K C.S C.K_pos
  have hgap := SixCyclesAndSevenXFiveCyclesZeroPNT.three_plus_product_and_linear_form C i₀ hmin
  have hbound : Real.exp (-(8 * Real.log 10)) / (C.K : ℝ) ^ ((886 : ℝ) / 100) ≤
      (10 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    have h10_exp : (10 : ℝ) ^ (-8 : ℤ) = Real.exp (-(8 * Real.log 10)) := by
      rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
        show (8 : ℝ) * Real.log 10 = ((8 : ℕ) : ℝ) * Real.log 10 by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity), inv_eq_one_div, one_div]
    rw [h10_exp, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, abs_of_pos hgap.2.2.1] at hlf
    exact le_trans hlf (le_of_lt hgap.2.2.2)
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h7 := log7_45
  unfold SCALE45 at h2 h3 h5 h7
  have hlogK := log_le_of_smooth_frac (M := (27342 : ℝ)) (by norm_num) 0 0 6 1 2 0 0 0 (by norm_num)
  have hlogCm := log_le_of_smooth_frac (M := (10 : ℝ) / 9 * (10 : ℕ)) (by norm_num) 2 0 2 0 0 2 0 0 (by norm_num)
  norm_num at hlogK hlogCm
  have hlog10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 10) (u := C.u i₀)
    (A := 8 * Real.log 10) (B := 886 / 100) (D := (16932 : ℝ) / 100) (K₀ := 27342)
    (logCm := 2 * Real.log 2 + 2 * Real.log 5 - 2 * Real.log 3)
    (by norm_num) (by decide) (by norm_num) hu10 (by norm_num) hKlog hbound
    (by push_cast at hlogCm ⊢; linarith)
    (by linarith [h2.1])
    (by rw [hlog10]; linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2, hlogK])
  have hKR : (27342 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

private theorem three_plus_ten_K_le_2709 (C : AxbMCycle 3 1 10) : C.K ≤ 2709 := by
  have hKmax := three_plus_ten_K_le_27341 C
  have hD := three_ten_D_lt
  obtain ⟨h2lo, h2hi, h3lo, h3hi, _, _⟩ := NineAndSevenXMinusHigherCyclesZeroPNT.log237_bounds_25
  obtain ⟨_, _, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨_, h3hi15⟩ := NineAndSevenXMinusHigherCyclesZeroPNT.log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5hi h7hi h3hi15
  have hK_3598 : C.K ≤ 3598 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_frac
      (M := (10 : ℝ) * (16266 : ℕ) / ((3599 : ℕ) * ((254595 : ℝ) / 10000000000))) (by norm_num)
      26 0 1 0 0 3 0 1 (by norm_num)
    have hlogR := log_le_of_smooth_frac
      (M := 1 + (10 : ℝ) * (15601 : ℕ) / ((3599 : ℕ) * ((181945 : ℝ) / 10000000000))) (by norm_num)
      30 5 0 0 0 0 6 1 (by norm_num)
    norm_num at hlogL hlogR
    exact SixCyclesAndSevenXFiveCyclesZeroPNT.three_farey_unimod_elim (Or.inl rfl) (by omega) C
      (D := (16932 : ℝ) / 100)
      (gL := (254595 : ℝ) / 10000000000) (gR := (181945 : ℝ) / 10000000000)
      (by norm_num) hD (lo := 3599) (pL := 25781) (qL := 16266) (pR := 24727) (qR := 15601)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  by_contra hgt
  have hlogL := log_le_of_smooth_frac
    (M := (10 : ℝ) * (665 : ℕ) / ((2710 : ℕ) * ((436541 : ℝ) / 10000000000))) (by norm_num)
    2 9 1 0 0 0 0 1 (by norm_num)
  have hlogR := log_le_of_smooth_frac
    (M := 1 + (10 : ℝ) * (7621 : ℕ) / ((2710 : ℕ) * ((5420439 : ℝ) / 10000000000))) (by norm_num)
    0 5 6 1 9 0 0 0 (by norm_num)
  norm_num at hlogL hlogR
  exact SixCyclesAndSevenXFiveCyclesZeroPNT.three_farey_unimod_elim (Or.inl rfl) (by omega) C
    (D := (16932 : ℝ) / 100)
    (gL := (436541 : ℝ) / 10000000000) (gR := (5420439 : ℝ) / 10000000000)
    (by norm_num) hD (lo := 2710) (pL := 1054) (qL := 665) (pR := 12079) (qR := 7621)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
    (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
    (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)

private theorem fpChk_3p_m10 :
    NineAndSevenXMinusHigherCyclesZeroPNT.checkFPGapPlusRange
      1584962500721 1584962500722 (10 ^ 12) 1285838678 10 2709 12 = true := rfl


private theorem oddChk_3p_m10_0 : checkOddTreeFuel 3 true true 10 38 9 3 512 = true := rfl
private theorem oddChk_3p_m10_1 : checkOddTreeFuel 3 true true 10 38 9 1027 512 = true := rfl
private theorem oddChk_3p_m10_2 : checkOddTreeFuel 3 true true 10 38 9 2051 512 = true := rfl
private theorem oddChk_3p_m10_3 : checkOddTreeFuel 3 true true 10 38 9 3075 512 = true := rfl
private theorem oddChk_3p_m10_4 : checkOddTreeFuel 3 true true 10 38 9 4099 512 = true := rfl
private theorem oddChk_3p_m10_5 : checkOddTreeFuel 3 true true 10 38 9 5123 512 = true := rfl
private theorem oddChk_3p_m10_6 : checkOddTreeFuel 3 true true 10 38 9 6147 512 = true := rfl
private theorem oddChk_3p_m10_7 : checkOddTreeFuel 3 true true 10 38 9 7171 512 = true := rfl
private theorem oddChk_3p_m10_8 : checkOddTreeFuel 3 true true 10 38 9 8195 512 = true := rfl
private theorem oddChk_3p_m10_9 : checkOddTreeFuel 3 true true 10 38 9 9219 512 = true := rfl
private theorem oddChk_3p_m10_10 : checkOddTreeFuel 3 true true 10 38 9 10243 489 = true := rfl
private theorem oddChk_3p_m10_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 3 ≤ x) (hhi : x < 11220) :
    syrFuelUnif 3 true x 38 x (10 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m10_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m10_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m10_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m10_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m10_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m10_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m10_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m10_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m10_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m10_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  exact checkOddTreeFuel_mem 9 10243 489 x10 (by decide) oddChk_3p_m10_10 (by decide) hx10 hs10 hlo10 (lt_of_lt_of_le hhi10 (by decide))

/-- **Record 1 (`three_x_plus_one_ten_cycles_complete_zero_sieve`)**:
Unconditional ZERO-`N₀`-sieve complete classification of positive `10`-cycles of `3x + 1`:
ONLY `10×{1}` (`∀ i, C.t i = 1`), hence ZERO primitive `10`-cycles! -/
theorem three_x_plus_one_ten_cycles_complete_zero_sieve (C : AxbMCycle 3 1 10) :
    (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  have hK := three_plus_ten_K_le_2709 C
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
    1584962500721 1584962500722 (10 ^ 12) 1285838678 12 10 2709 fpChk_3p_m10 C.K C.m_le_K hK
  have ht := NineAndSevenXMinusHigherCyclesZeroPNT.t_min_lt_of_fpGap_plus
    (a := 3) (d := 1) (m := 10) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 11220)
    (L := 1584962500721) (U := 1584962500722) (M := 10 ^ 12) (C := 1285838678)
    (by omega) C.K_pos (by norm_num) (by omega) (C.ht_pos i₀)
    (by push_cast; exact hL3) (by push_cast; exact hU3) (by simpa using hpos) (by simpa using hub)
    hgap (by norm_num; linarith)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
    exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
      (oddChk_3p_m10_range (C.t i₀) (C.ht_odd i₀) hndvd hge3 ht)
  have hall := all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (SixCyclesAndSevenXFiveCyclesZeroPNT.step_3p1_1 C i hi).2.2)
  exact ⟨hall, not_primitive_of_all_eq (by decide) C hall⟩

/-- Unconditional ZERO-`N₀`-sieve non-existence of primitive `10`-cycles of `3x + 1`. -/
theorem three_x_plus_one_no_primitive_ten_cycle_zero_sieve (C : AxbMCycle 3 1 10) :
    ¬ C.IsPrimitive :=
  (three_x_plus_one_ten_cycles_complete_zero_sieve C).2

/-- Direct lift to committed `MCycle 10`: EVERY `C : MCycle 10` satisfies `∀ i, C.x i = 1`,
`¬ Function.Injective C.x`, and `¬ (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C).IsPrimitive`. -/
theorem mCycle_ten_all_one_zero_sieve (C : MCycle 10) :
    (∀ i, C.x i = 1) ∧ ¬ Function.Injective C.x ∧
      ¬ (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C).IsPrimitive := by
  have h := three_x_plus_one_ten_cycles_complete_zero_sieve
    (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C)
  have hx : ∀ i, C.x i = 1 := h.1
  refine ⟨hx, ?_, h.2⟩
  intro hinj
  have h01 : C.x ⟨0, by decide⟩ = C.x ⟨1, by decide⟩ := by rw [hx, hx]
  have heq := hinj h01
  have : (0 : ℕ) = 1 := congrArg Fin.val heq
  omega

end ThreeXPlusOneTenCycles

/-! ## §2. `5x ± 1`, `m = 8` ZERO-PNT Complete Classification -/

section FiveXOneEightCycles

private theorem five_eight_D :
    ∑ j ∈ Finset.range 8, (((1609437912434100374600759333226187639525601357 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((63837 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem five_eight_K_le_446380 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 5 b 8) : C.K ≤ 446380 := by
  by_contra hgt
  have hK : 446381 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hD_bound := axb_K_log2_lt_D_log_u (by omega) (by decide) hb C i₀ log5_45
    (by simp only [show (8 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact five_eight_D)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (446381 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) (C.u_ge_two (by omega) hb i₀) (by omega) hD_bound
        (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := effective_linear_form_log2_log5_ge10 (k := C.K) (by omega) C.S
  have hgap := C.abs_linear_form_lt (by omega) (by decide) hb i₀ hmin
  have h10_exp : (10 : ℝ) ^ (-85 : ℤ) = Real.exp (-(85 * Real.log 10)) := by
    rw [zpow_neg, show (85 : ℤ) = ((85 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
      show (85 : ℝ) * Real.log 10 = ((85 : ℕ) : ℝ) * Real.log 10 by norm_num,
      ← Real.log_pow, Real.exp_log (by positivity), inv_eq_one_div, one_div]
  have hbound : Real.exp (-(85 * Real.log 10)) / (C.K : ℝ) ^ (22 : ℝ) ≤
      (8 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    rw [← h10_exp, show (22 : ℝ) = ((22 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hle := le_trans hlf (le_of_lt hgap)
    simpa only [Nat.cast_ofNat] using hle
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h7 := log7_45
  unfold SCALE45 at h2 h3 h5 h7
  have hlogK := log_le_of_smooth_frac (M := (446381 : ℝ)) (by norm_num) 0 6 2 2 1 0 0 0 (by norm_num)
  have hlogCm := log_le_of_smooth_frac (M := (10 : ℝ) / 9 * (8 : ℕ)) (by norm_num) 4 0 1 0 0 2 0 0 (by norm_num)
  norm_num at hlogK hlogCm
  have hlog10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 8) (u := C.u i₀)
    (A := 85 * Real.log 10) (B := 22) (D := (63837 : ℝ) / 100) (K₀ := 446381)
    (logCm := 4 * Real.log 2 + Real.log 5 - 2 * Real.log 3)
    (by norm_num) (by decide) (by norm_num) hu10 (by norm_num) hD_bound hbound
    (by push_cast at hlogCm ⊢; linarith)
    (by linarith [h2.1])
    (by rw [hlog10]; linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2, hlogK])
  have hKR : (446381 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

private theorem fareyChk_5_m8 :
    checkFareyChain 8 63837 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 1609437912434100374600759333226187639525601348 1609437912434100374600759333226187639525601357 446380 11171
      [(17236, 859601, 370210, 227268, 97879, 100, 108),
       (11651, 29384, 12655, 20087, 8651, 73, 70),
       (11172, 9297, 4004, 20087, 8651, 62, 70)] = true := rfl

private theorem five_eight_Kprime_le_11171 {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 5 b 8) (i₀ : Fin 8) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 11171 := by
  have hKmax := five_eight_K_le_446380 hb C
  have hD_bound := axb_K_log2_lt_D_log_u (by omega) (by decide) hb C i₀ log5_45
    (by simp only [show (8 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact five_eight_D)
  exact Kprime_le_of_checkFareyChain (by omega) (by decide) hb C i₀ hmin log5_45 hD_bound
    [(17236, 859601, 370210, 227268, 97879, 100, 108),
       (11651, 29384, 12655, 20087, 8651, 73, 70),
       (11172, 9297, 4004, 20087, 8651, 62, 70)]
    446380 11171 fareyChk_5_m8 (Nat.div_le_of_le_mul (calc C.K ≤ 446380 := hKmax
      _ ≤ Nat.gcd C.S C.K * 446380 := Nat.le_mul_of_pos_left 446380
          (Nat.gcd_pos_of_pos_right C.S C.K_pos)))


private theorem fpChkP_5_m8_0 : checkFPPlusTree 8 2321928094887 2321928094888 51123912 10 1 1024 = true := rfl
private theorem fpChkP_5_m8_1 : checkFPPlusTree 8 2321928094887 2321928094888 51123912 10 1025 1024 = true := rfl
private theorem fpChkP_5_m8_2 : checkFPPlusTree 8 2321928094887 2321928094888 51123912 10 2049 1024 = true := rfl
private theorem fpChkP_5_m8_3 : checkFPPlusTree 8 2321928094887 2321928094888 51123912 10 3073 1024 = true := rfl
private theorem fpChkP_5_m8_4 : checkFPPlusTree 8 2321928094887 2321928094888 51123912 10 4097 1024 = true := rfl
private theorem fpChkP_5_m8_5 : checkFPPlusTree 8 2321928094887 2321928094888 51123912 10 5121 1024 = true := rfl
private theorem fpChkP_5_m8_6 : checkFPPlusTree 8 2321928094887 2321928094888 51123912 10 6145 1024 = true := rfl
private theorem fpChkP_5_m8_7 : checkFPPlusTree 8 2321928094887 2321928094888 51123912 10 7169 1024 = true := rfl
private theorem fpChkP_5_m8_8 : checkFPPlusTree 8 2321928094887 2321928094888 51123912 10 8193 1024 = true := rfl
private theorem fpChkP_5_m8_9 : checkFPPlusTree 8 2321928094887 2321928094888 51123912 10 9217 1024 = true := rfl
private theorem fpChkP_5_m8_10 : checkFPPlusTree 8 2321928094887 2321928094888 51123912 10 10241 931 = true := rfl
private theorem fpChkP_5_m8_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 11171) :
    fpGapOkPlus 8 2321928094887 2321928094888 51123912 k := by
  refine fpPlus_step (by decide) fpChkP_5_m8_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_5_m8_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_5_m8_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_5_m8_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_5_m8_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_5_m8_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_5_m8_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_5_m8_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpPlus_step (by decide) fpChkP_5_m8_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpPlus_step (by decide) fpChkP_5_m8_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  exact checkFPPlusTree_mem_local 10 10241 931 k10 (by decide) fpChkP_5_m8_10 hlo10 (Nat.lt_of_le_of_lt hhi10 (by decide))

private theorem oddChkP_5_m8_lo_0 : checkOddTreeFuel 5 true false 8 40 3 3 5 = true := rfl
private theorem oddChkP_5_m8_lo_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 3 ≤ x) (hhi : x < 12) :
    syrFuelUnif 5 true x 40 x (8 - 1) = true := by
  exact checkOddTreeFuel_mem 3 3 5 x (by decide) oddChkP_5_m8_lo_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

private theorem oddChkP_5_m8_mid_0 : checkOddTreeFuel 5 true false 8 40 0 15 1 = true := rfl
private theorem oddChkP_5_m8_mid_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 15 ≤ x) (hhi : x < 16) :
    syrFuelUnif 5 true x 40 x (8 - 1) = true := by
  exact checkOddTreeFuel_mem 0 15 1 x (by decide) oddChkP_5_m8_mid_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

private theorem oddChkP_5_m8_hi_0 : checkOddTreeFuel 5 true false 8 40 9 19 512 = true := rfl
private theorem oddChkP_5_m8_hi_1 : checkOddTreeFuel 5 true false 8 40 9 1043 512 = true := rfl
private theorem oddChkP_5_m8_hi_2 : checkOddTreeFuel 5 true false 8 40 9 2067 512 = true := rfl
private theorem oddChkP_5_m8_hi_3 : checkOddTreeFuel 5 true false 8 40 9 3091 512 = true := rfl
private theorem oddChkP_5_m8_hi_4 : checkOddTreeFuel 5 true false 8 40 9 4115 512 = true := rfl
private theorem oddChkP_5_m8_hi_5 : checkOddTreeFuel 5 true false 8 40 9 5139 512 = true := rfl
private theorem oddChkP_5_m8_hi_6 : checkOddTreeFuel 5 true false 8 40 9 6163 512 = true := rfl
private theorem oddChkP_5_m8_hi_7 : checkOddTreeFuel 5 true false 8 40 9 7187 512 = true := rfl
private theorem oddChkP_5_m8_hi_8 : checkOddTreeFuel 5 true false 8 40 9 8211 512 = true := rfl
private theorem oddChkP_5_m8_hi_9 : checkOddTreeFuel 5 true false 8 40 9 9235 512 = true := rfl
private theorem oddChkP_5_m8_hi_10 : checkOddTreeFuel 5 true false 8 40 9 10259 512 = true := rfl
private theorem oddChkP_5_m8_hi_11 : checkOddTreeFuel 5 true false 8 40 9 11283 512 = true := rfl
private theorem oddChkP_5_m8_hi_12 : checkOddTreeFuel 5 true false 8 40 9 12307 512 = true := rfl
private theorem oddChkP_5_m8_hi_13 : checkOddTreeFuel 5 true false 8 40 9 13331 512 = true := rfl
private theorem oddChkP_5_m8_hi_14 : checkOddTreeFuel 5 true false 8 40 9 14355 512 = true := rfl
private theorem oddChkP_5_m8_hi_15 : checkOddTreeFuel 5 true false 8 40 9 15379 512 = true := rfl
private theorem oddChkP_5_m8_hi_16 : checkOddTreeFuel 5 true false 8 40 9 16403 512 = true := rfl
private theorem oddChkP_5_m8_hi_17 : checkOddTreeFuel 5 true false 8 40 9 17427 512 = true := rfl
private theorem oddChkP_5_m8_hi_18 : checkOddTreeFuel 5 true false 8 40 9 18451 512 = true := rfl
private theorem oddChkP_5_m8_hi_19 : checkOddTreeFuel 5 true false 8 40 9 19475 512 = true := rfl
private theorem oddChkP_5_m8_hi_20 : checkOddTreeFuel 5 true false 8 40 9 20499 512 = true := rfl
private theorem oddChkP_5_m8_hi_21 : checkOddTreeFuel 5 true false 8 40 9 21523 512 = true := rfl
private theorem oddChkP_5_m8_hi_22 : checkOddTreeFuel 5 true false 8 40 9 22547 512 = true := rfl
private theorem oddChkP_5_m8_hi_23 : checkOddTreeFuel 5 true false 8 40 9 23571 512 = true := rfl
private theorem oddChkP_5_m8_hi_24 : checkOddTreeFuel 5 true false 8 40 9 24595 512 = true := rfl
private theorem oddChkP_5_m8_hi_25 : checkOddTreeFuel 5 true false 8 40 9 25619 512 = true := rfl
private theorem oddChkP_5_m8_hi_26 : checkOddTreeFuel 5 true false 8 40 9 26643 512 = true := rfl
private theorem oddChkP_5_m8_hi_27 : checkOddTreeFuel 5 true false 8 40 9 27667 512 = true := rfl
private theorem oddChkP_5_m8_hi_28 : checkOddTreeFuel 5 true false 8 40 9 28691 512 = true := rfl
private theorem oddChkP_5_m8_hi_29 : checkOddTreeFuel 5 true false 8 40 9 29715 512 = true := rfl
private theorem oddChkP_5_m8_hi_30 : checkOddTreeFuel 5 true false 8 40 9 30739 512 = true := rfl
private theorem oddChkP_5_m8_hi_31 : checkOddTreeFuel 5 true false 8 40 9 31763 512 = true := rfl
private theorem oddChkP_5_m8_hi_32 : checkOddTreeFuel 5 true false 8 40 9 32787 512 = true := rfl
private theorem oddChkP_5_m8_hi_33 : checkOddTreeFuel 5 true false 8 40 9 33811 512 = true := rfl
private theorem oddChkP_5_m8_hi_34 : checkOddTreeFuel 5 true false 8 40 9 34835 512 = true := rfl
private theorem oddChkP_5_m8_hi_35 : checkOddTreeFuel 5 true false 8 40 9 35859 512 = true := rfl
private theorem oddChkP_5_m8_hi_36 : checkOddTreeFuel 5 true false 8 40 9 36883 512 = true := rfl
private theorem oddChkP_5_m8_hi_37 : checkOddTreeFuel 5 true false 8 40 9 37907 512 = true := rfl
private theorem oddChkP_5_m8_hi_38 : checkOddTreeFuel 5 true false 8 40 9 38931 512 = true := rfl
private theorem oddChkP_5_m8_hi_39 : checkOddTreeFuel 5 true false 8 40 9 39955 512 = true := rfl
private theorem oddChkP_5_m8_hi_40 : checkOddTreeFuel 5 true false 8 40 9 40979 512 = true := rfl
private theorem oddChkP_5_m8_hi_41 : checkOddTreeFuel 5 true false 8 40 9 42003 512 = true := rfl
private theorem oddChkP_5_m8_hi_42 : checkOddTreeFuel 5 true false 8 40 9 43027 512 = true := rfl
private theorem oddChkP_5_m8_hi_43 : checkOddTreeFuel 5 true false 8 40 9 44051 512 = true := rfl
private theorem oddChkP_5_m8_hi_44 : checkOddTreeFuel 5 true false 8 40 9 45075 512 = true := rfl
private theorem oddChkP_5_m8_hi_45 : checkOddTreeFuel 5 true false 8 40 9 46099 512 = true := rfl
private theorem oddChkP_5_m8_hi_46 : checkOddTreeFuel 5 true false 8 40 9 47123 512 = true := rfl
private theorem oddChkP_5_m8_hi_47 : checkOddTreeFuel 5 true false 8 40 9 48147 512 = true := rfl
private theorem oddChkP_5_m8_hi_48 : checkOddTreeFuel 5 true false 8 40 9 49171 512 = true := rfl
private theorem oddChkP_5_m8_hi_49 : checkOddTreeFuel 5 true false 8 40 9 50195 512 = true := rfl
private theorem oddChkP_5_m8_hi_50 : checkOddTreeFuel 5 true false 8 40 9 51219 512 = true := rfl
private theorem oddChkP_5_m8_hi_51 : checkOddTreeFuel 5 true false 8 40 9 52243 512 = true := rfl
private theorem oddChkP_5_m8_hi_52 : checkOddTreeFuel 5 true false 8 40 9 53267 512 = true := rfl
private theorem oddChkP_5_m8_hi_53 : checkOddTreeFuel 5 true false 8 40 9 54291 512 = true := rfl
private theorem oddChkP_5_m8_hi_54 : checkOddTreeFuel 5 true false 8 40 9 55315 512 = true := rfl
private theorem oddChkP_5_m8_hi_55 : checkOddTreeFuel 5 true false 8 40 9 56339 512 = true := rfl
private theorem oddChkP_5_m8_hi_56 : checkOddTreeFuel 5 true false 8 40 9 57363 512 = true := rfl
private theorem oddChkP_5_m8_hi_57 : checkOddTreeFuel 5 true false 8 40 9 58387 512 = true := rfl
private theorem oddChkP_5_m8_hi_58 : checkOddTreeFuel 5 true false 8 40 9 59411 512 = true := rfl
private theorem oddChkP_5_m8_hi_59 : checkOddTreeFuel 5 true false 8 40 9 60435 512 = true := rfl
private theorem oddChkP_5_m8_hi_60 : checkOddTreeFuel 5 true false 8 40 9 61459 512 = true := rfl
private theorem oddChkP_5_m8_hi_61 : checkOddTreeFuel 5 true false 8 40 9 62483 512 = true := rfl
private theorem oddChkP_5_m8_hi_62 : checkOddTreeFuel 5 true false 8 40 9 63507 512 = true := rfl
private theorem oddChkP_5_m8_hi_63 : checkOddTreeFuel 5 true false 8 40 9 64531 512 = true := rfl
private theorem oddChkP_5_m8_hi_64 : checkOddTreeFuel 5 true false 8 40 9 65555 512 = true := rfl
private theorem oddChkP_5_m8_hi_65 : checkOddTreeFuel 5 true false 8 40 9 66579 512 = true := rfl
private theorem oddChkP_5_m8_hi_66 : checkOddTreeFuel 5 true false 8 40 9 67603 512 = true := rfl
private theorem oddChkP_5_m8_hi_67 : checkOddTreeFuel 5 true false 8 40 9 68627 512 = true := rfl
private theorem oddChkP_5_m8_hi_68 : checkOddTreeFuel 5 true false 8 40 9 69651 512 = true := rfl
private theorem oddChkP_5_m8_hi_69 : checkOddTreeFuel 5 true false 8 40 9 70675 512 = true := rfl
private theorem oddChkP_5_m8_hi_70 : checkOddTreeFuel 5 true false 8 40 9 71699 512 = true := rfl
private theorem oddChkP_5_m8_hi_71 : checkOddTreeFuel 5 true false 8 40 9 72723 512 = true := rfl
private theorem oddChkP_5_m8_hi_72 : checkOddTreeFuel 5 true false 8 40 9 73747 512 = true := rfl
private theorem oddChkP_5_m8_hi_73 : checkOddTreeFuel 5 true false 8 40 8 74771 241 = true := rfl
private theorem oddChkP_5_m8_hi_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 19 ≤ x) (hhi : x < 75253) :
    syrFuelUnif 5 true x 40 x (8 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_18 (fun x19 hx19 hs19 hlo19 hhi19 => ?_) x18 hx18 hs18 hlo18 hhi18
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_19 (fun x20 hx20 hs20 hlo20 hhi20 => ?_) x19 hx19 hs19 hlo19 hhi19
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_20 (fun x21 hx21 hs21 hlo21 hhi21 => ?_) x20 hx20 hs20 hlo20 hhi20
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_21 (fun x22 hx22 hs22 hlo22 hhi22 => ?_) x21 hx21 hs21 hlo21 hhi21
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_22 (fun x23 hx23 hs23 hlo23 hhi23 => ?_) x22 hx22 hs22 hlo22 hhi22
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_23 (fun x24 hx24 hs24 hlo24 hhi24 => ?_) x23 hx23 hs23 hlo23 hhi23
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_24 (fun x25 hx25 hs25 hlo25 hhi25 => ?_) x24 hx24 hs24 hlo24 hhi24
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_25 (fun x26 hx26 hs26 hlo26 hhi26 => ?_) x25 hx25 hs25 hlo25 hhi25
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_26 (fun x27 hx27 hs27 hlo27 hhi27 => ?_) x26 hx26 hs26 hlo26 hhi26
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_27 (fun x28 hx28 hs28 hlo28 hhi28 => ?_) x27 hx27 hs27 hlo27 hhi27
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_28 (fun x29 hx29 hs29 hlo29 hhi29 => ?_) x28 hx28 hs28 hlo28 hhi28
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_29 (fun x30 hx30 hs30 hlo30 hhi30 => ?_) x29 hx29 hs29 hlo29 hhi29
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_30 (fun x31 hx31 hs31 hlo31 hhi31 => ?_) x30 hx30 hs30 hlo30 hhi30
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_31 (fun x32 hx32 hs32 hlo32 hhi32 => ?_) x31 hx31 hs31 hlo31 hhi31
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_32 (fun x33 hx33 hs33 hlo33 hhi33 => ?_) x32 hx32 hs32 hlo32 hhi32
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_33 (fun x34 hx34 hs34 hlo34 hhi34 => ?_) x33 hx33 hs33 hlo33 hhi33
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_34 (fun x35 hx35 hs35 hlo35 hhi35 => ?_) x34 hx34 hs34 hlo34 hhi34
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_35 (fun x36 hx36 hs36 hlo36 hhi36 => ?_) x35 hx35 hs35 hlo35 hhi35
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_36 (fun x37 hx37 hs37 hlo37 hhi37 => ?_) x36 hx36 hs36 hlo36 hhi36
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_37 (fun x38 hx38 hs38 hlo38 hhi38 => ?_) x37 hx37 hs37 hlo37 hhi37
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_38 (fun x39 hx39 hs39 hlo39 hhi39 => ?_) x38 hx38 hs38 hlo38 hhi38
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_39 (fun x40 hx40 hs40 hlo40 hhi40 => ?_) x39 hx39 hs39 hlo39 hhi39
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_40 (fun x41 hx41 hs41 hlo41 hhi41 => ?_) x40 hx40 hs40 hlo40 hhi40
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_41 (fun x42 hx42 hs42 hlo42 hhi42 => ?_) x41 hx41 hs41 hlo41 hhi41
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_42 (fun x43 hx43 hs43 hlo43 hhi43 => ?_) x42 hx42 hs42 hlo42 hhi42
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_43 (fun x44 hx44 hs44 hlo44 hhi44 => ?_) x43 hx43 hs43 hlo43 hhi43
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_44 (fun x45 hx45 hs45 hlo45 hhi45 => ?_) x44 hx44 hs44 hlo44 hhi44
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_45 (fun x46 hx46 hs46 hlo46 hhi46 => ?_) x45 hx45 hs45 hlo45 hhi45
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_46 (fun x47 hx47 hs47 hlo47 hhi47 => ?_) x46 hx46 hs46 hlo46 hhi46
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_47 (fun x48 hx48 hs48 hlo48 hhi48 => ?_) x47 hx47 hs47 hlo47 hhi47
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_48 (fun x49 hx49 hs49 hlo49 hhi49 => ?_) x48 hx48 hs48 hlo48 hhi48
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_49 (fun x50 hx50 hs50 hlo50 hhi50 => ?_) x49 hx49 hs49 hlo49 hhi49
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_50 (fun x51 hx51 hs51 hlo51 hhi51 => ?_) x50 hx50 hs50 hlo50 hhi50
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_51 (fun x52 hx52 hs52 hlo52 hhi52 => ?_) x51 hx51 hs51 hlo51 hhi51
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_52 (fun x53 hx53 hs53 hlo53 hhi53 => ?_) x52 hx52 hs52 hlo52 hhi52
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_53 (fun x54 hx54 hs54 hlo54 hhi54 => ?_) x53 hx53 hs53 hlo53 hhi53
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_54 (fun x55 hx55 hs55 hlo55 hhi55 => ?_) x54 hx54 hs54 hlo54 hhi54
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_55 (fun x56 hx56 hs56 hlo56 hhi56 => ?_) x55 hx55 hs55 hlo55 hhi55
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_56 (fun x57 hx57 hs57 hlo57 hhi57 => ?_) x56 hx56 hs56 hlo56 hhi56
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_57 (fun x58 hx58 hs58 hlo58 hhi58 => ?_) x57 hx57 hs57 hlo57 hhi57
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_58 (fun x59 hx59 hs59 hlo59 hhi59 => ?_) x58 hx58 hs58 hlo58 hhi58
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_59 (fun x60 hx60 hs60 hlo60 hhi60 => ?_) x59 hx59 hs59 hlo59 hhi59
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_60 (fun x61 hx61 hs61 hlo61 hhi61 => ?_) x60 hx60 hs60 hlo60 hhi60
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_61 (fun x62 hx62 hs62 hlo62 hhi62 => ?_) x61 hx61 hs61 hlo61 hhi61
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_62 (fun x63 hx63 hs63 hlo63 hhi63 => ?_) x62 hx62 hs62 hlo62 hhi62
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_63 (fun x64 hx64 hs64 hlo64 hhi64 => ?_) x63 hx63 hs63 hlo63 hhi63
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_64 (fun x65 hx65 hs65 hlo65 hhi65 => ?_) x64 hx64 hs64 hlo64 hhi64
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_65 (fun x66 hx66 hs66 hlo66 hhi66 => ?_) x65 hx65 hs65 hlo65 hhi65
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_66 (fun x67 hx67 hs67 hlo67 hhi67 => ?_) x66 hx66 hs66 hlo66 hhi66
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_67 (fun x68 hx68 hs68 hlo68 hhi68 => ?_) x67 hx67 hs67 hlo67 hhi67
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_68 (fun x69 hx69 hs69 hlo69 hhi69 => ?_) x68 hx68 hs68 hlo68 hhi68
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_69 (fun x70 hx70 hs70 hlo70 hhi70 => ?_) x69 hx69 hs69 hlo69 hhi69
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_70 (fun x71 hx71 hs71 hlo71 hhi71 => ?_) x70 hx70 hs70 hlo70 hhi70
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_71 (fun x72 hx72 hs72 hlo72 hhi72 => ?_) x71 hx71 hs71 hlo71 hhi71
  refine oddDropFuel_step (by decide) (by decide) oddChkP_5_m8_hi_72 (fun x73 hx73 hs73 hlo73 hhi73 => ?_) x72 hx72 hs72 hlo72 hhi72
  exact checkOddTreeFuel_mem 8 74771 241 x73 (by decide) oddChkP_5_m8_hi_73 (by decide) hx73 hs73 hlo73 (lt_of_lt_of_le hhi73 (by decide))

private theorem fpChkM_5_m8_0 : checkFPMinusTree 8 2321928094887 2321928094888 91927548 10 1 1024 = true := rfl
private theorem fpChkM_5_m8_1 : checkFPMinusTree 8 2321928094887 2321928094888 91927548 10 1025 1024 = true := rfl
private theorem fpChkM_5_m8_2 : checkFPMinusTree 8 2321928094887 2321928094888 91927548 10 2049 1024 = true := rfl
private theorem fpChkM_5_m8_3 : checkFPMinusTree 8 2321928094887 2321928094888 91927548 10 3073 1024 = true := rfl
private theorem fpChkM_5_m8_4 : checkFPMinusTree 8 2321928094887 2321928094888 91927548 10 4097 1024 = true := rfl
private theorem fpChkM_5_m8_5 : checkFPMinusTree 8 2321928094887 2321928094888 91927548 10 5121 1024 = true := rfl
private theorem fpChkM_5_m8_6 : checkFPMinusTree 8 2321928094887 2321928094888 91927548 10 6145 1024 = true := rfl
private theorem fpChkM_5_m8_7 : checkFPMinusTree 8 2321928094887 2321928094888 91927548 10 7169 1024 = true := rfl
private theorem fpChkM_5_m8_8 : checkFPMinusTree 8 2321928094887 2321928094888 91927548 10 8193 1024 = true := rfl
private theorem fpChkM_5_m8_9 : checkFPMinusTree 8 2321928094887 2321928094888 91927548 10 9217 1024 = true := rfl
private theorem fpChkM_5_m8_10 : checkFPMinusTree 8 2321928094887 2321928094888 91927548 10 10241 931 = true := rfl
private theorem fpChkM_5_m8_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 11171) :
    fpGapOkMinus 8 2321928094887 2321928094888 91927548 k := by
  refine fpMinus_step (by decide) fpChkM_5_m8_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_5_m8_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_5_m8_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_5_m8_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpMinus_step (by decide) fpChkM_5_m8_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpMinus_step (by decide) fpChkM_5_m8_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpMinus_step (by decide) fpChkM_5_m8_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpMinus_step (by decide) fpChkM_5_m8_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpMinus_step (by decide) fpChkM_5_m8_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpMinus_step (by decide) fpChkM_5_m8_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  exact checkFPMinusTree_mem_local 10 10241 931 k10 (by decide) fpChkM_5_m8_10 hlo10 (Nat.lt_of_le_of_lt hhi10 (by decide))

private theorem oddChkM_5_m8_0 : checkOddTreeFuel 5 false false 8 47 9 3 512 = true := rfl
private theorem oddChkM_5_m8_1 : checkOddTreeFuel 5 false false 8 47 9 1027 512 = true := rfl
private theorem oddChkM_5_m8_2 : checkOddTreeFuel 5 false false 8 47 9 2051 512 = true := rfl
private theorem oddChkM_5_m8_3 : checkOddTreeFuel 5 false false 8 47 9 3075 512 = true := rfl
private theorem oddChkM_5_m8_4 : checkOddTreeFuel 5 false false 8 47 9 4099 512 = true := rfl
private theorem oddChkM_5_m8_5 : checkOddTreeFuel 5 false false 8 47 9 5123 512 = true := rfl
private theorem oddChkM_5_m8_6 : checkOddTreeFuel 5 false false 8 47 9 6147 512 = true := rfl
private theorem oddChkM_5_m8_7 : checkOddTreeFuel 5 false false 8 47 9 7171 512 = true := rfl
private theorem oddChkM_5_m8_8 : checkOddTreeFuel 5 false false 8 47 9 8195 512 = true := rfl
private theorem oddChkM_5_m8_9 : checkOddTreeFuel 5 false false 8 47 9 9219 512 = true := rfl
private theorem oddChkM_5_m8_10 : checkOddTreeFuel 5 false false 8 47 9 10243 512 = true := rfl
private theorem oddChkM_5_m8_11 : checkOddTreeFuel 5 false false 8 47 9 11267 512 = true := rfl
private theorem oddChkM_5_m8_12 : checkOddTreeFuel 5 false false 8 47 9 12291 512 = true := rfl
private theorem oddChkM_5_m8_13 : checkOddTreeFuel 5 false false 8 47 9 13315 512 = true := rfl
private theorem oddChkM_5_m8_14 : checkOddTreeFuel 5 false false 8 47 9 14339 512 = true := rfl
private theorem oddChkM_5_m8_15 : checkOddTreeFuel 5 false false 8 47 9 15363 512 = true := rfl
private theorem oddChkM_5_m8_16 : checkOddTreeFuel 5 false false 8 47 9 16387 512 = true := rfl
private theorem oddChkM_5_m8_17 : checkOddTreeFuel 5 false false 8 47 9 17411 512 = true := rfl
private theorem oddChkM_5_m8_18 : checkOddTreeFuel 5 false false 8 47 9 18435 512 = true := rfl
private theorem oddChkM_5_m8_19 : checkOddTreeFuel 5 false false 8 47 9 19459 512 = true := rfl
private theorem oddChkM_5_m8_20 : checkOddTreeFuel 5 false false 8 47 9 20483 512 = true := rfl
private theorem oddChkM_5_m8_21 : checkOddTreeFuel 5 false false 8 47 9 21507 512 = true := rfl
private theorem oddChkM_5_m8_22 : checkOddTreeFuel 5 false false 8 47 9 22531 512 = true := rfl
private theorem oddChkM_5_m8_23 : checkOddTreeFuel 5 false false 8 47 9 23555 512 = true := rfl
private theorem oddChkM_5_m8_24 : checkOddTreeFuel 5 false false 8 47 9 24579 512 = true := rfl
private theorem oddChkM_5_m8_25 : checkOddTreeFuel 5 false false 8 47 9 25603 512 = true := rfl
private theorem oddChkM_5_m8_26 : checkOddTreeFuel 5 false false 8 47 9 26627 512 = true := rfl
private theorem oddChkM_5_m8_27 : checkOddTreeFuel 5 false false 8 47 9 27651 512 = true := rfl
private theorem oddChkM_5_m8_28 : checkOddTreeFuel 5 false false 8 47 9 28675 512 = true := rfl
private theorem oddChkM_5_m8_29 : checkOddTreeFuel 5 false false 8 47 9 29699 512 = true := rfl
private theorem oddChkM_5_m8_30 : checkOddTreeFuel 5 false false 8 47 9 30723 512 = true := rfl
private theorem oddChkM_5_m8_31 : checkOddTreeFuel 5 false false 8 47 9 31747 512 = true := rfl
private theorem oddChkM_5_m8_32 : checkOddTreeFuel 5 false false 8 47 9 32771 512 = true := rfl
private theorem oddChkM_5_m8_33 : checkOddTreeFuel 5 false false 8 47 9 33795 512 = true := rfl
private theorem oddChkM_5_m8_34 : checkOddTreeFuel 5 false false 8 47 9 34819 512 = true := rfl
private theorem oddChkM_5_m8_35 : checkOddTreeFuel 5 false false 8 47 9 35843 512 = true := rfl
private theorem oddChkM_5_m8_36 : checkOddTreeFuel 5 false false 8 47 9 36867 512 = true := rfl
private theorem oddChkM_5_m8_37 : checkOddTreeFuel 5 false false 8 47 9 37891 512 = true := rfl
private theorem oddChkM_5_m8_38 : checkOddTreeFuel 5 false false 8 47 9 38915 512 = true := rfl
private theorem oddChkM_5_m8_39 : checkOddTreeFuel 5 false false 8 47 9 39939 512 = true := rfl
private theorem oddChkM_5_m8_40 : checkOddTreeFuel 5 false false 8 47 9 40963 444 = true := rfl
private theorem oddChkM_5_m8_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 3 ≤ x) (hhi : x < 41851) :
    syrFuelUnif 5 false x 47 x (8 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_18 (fun x19 hx19 hs19 hlo19 hhi19 => ?_) x18 hx18 hs18 hlo18 hhi18
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_19 (fun x20 hx20 hs20 hlo20 hhi20 => ?_) x19 hx19 hs19 hlo19 hhi19
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_20 (fun x21 hx21 hs21 hlo21 hhi21 => ?_) x20 hx20 hs20 hlo20 hhi20
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_21 (fun x22 hx22 hs22 hlo22 hhi22 => ?_) x21 hx21 hs21 hlo21 hhi21
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_22 (fun x23 hx23 hs23 hlo23 hhi23 => ?_) x22 hx22 hs22 hlo22 hhi22
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_23 (fun x24 hx24 hs24 hlo24 hhi24 => ?_) x23 hx23 hs23 hlo23 hhi23
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_24 (fun x25 hx25 hs25 hlo25 hhi25 => ?_) x24 hx24 hs24 hlo24 hhi24
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_25 (fun x26 hx26 hs26 hlo26 hhi26 => ?_) x25 hx25 hs25 hlo25 hhi25
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_26 (fun x27 hx27 hs27 hlo27 hhi27 => ?_) x26 hx26 hs26 hlo26 hhi26
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_27 (fun x28 hx28 hs28 hlo28 hhi28 => ?_) x27 hx27 hs27 hlo27 hhi27
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_28 (fun x29 hx29 hs29 hlo29 hhi29 => ?_) x28 hx28 hs28 hlo28 hhi28
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_29 (fun x30 hx30 hs30 hlo30 hhi30 => ?_) x29 hx29 hs29 hlo29 hhi29
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_30 (fun x31 hx31 hs31 hlo31 hhi31 => ?_) x30 hx30 hs30 hlo30 hhi30
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_31 (fun x32 hx32 hs32 hlo32 hhi32 => ?_) x31 hx31 hs31 hlo31 hhi31
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_32 (fun x33 hx33 hs33 hlo33 hhi33 => ?_) x32 hx32 hs32 hlo32 hhi32
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_33 (fun x34 hx34 hs34 hlo34 hhi34 => ?_) x33 hx33 hs33 hlo33 hhi33
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_34 (fun x35 hx35 hs35 hlo35 hhi35 => ?_) x34 hx34 hs34 hlo34 hhi34
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_35 (fun x36 hx36 hs36 hlo36 hhi36 => ?_) x35 hx35 hs35 hlo35 hhi35
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_36 (fun x37 hx37 hs37 hlo37 hhi37 => ?_) x36 hx36 hs36 hlo36 hhi36
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_37 (fun x38 hx38 hs38 hlo38 hhi38 => ?_) x37 hx37 hs37 hlo37 hhi37
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_38 (fun x39 hx39 hs39 hlo39 hhi39 => ?_) x38 hx38 hs38 hlo38 hhi38
  refine oddDropFuel_step (by decide) (by decide) oddChkM_5_m8_39 (fun x40 hx40 hs40 hlo40 hhi40 => ?_) x39 hx39 hs39 hlo39 hhi39
  exact checkOddTreeFuel_mem 9 40963 444 x40 (by decide) oddChkM_5_m8_40 (by decide) hx40 hs40 hlo40 (lt_of_lt_of_le hhi40 (by decide))

/-- Explicit `8`-cycle `8×{13}` of `5x + 1` (`13 → 33 → 83 → 13`, repeated `8` times),
witnessing why `(∀ i, C.t i = 13)` genuinely appears alongside `8×{1}` and `4×{17, 27}`! -/
def fiveXPlusOneEightCycle13 : AxbMCycle 5 1 8 where
  hm := by decide
  t := fun _ => 13
  k := fun _ => 3
  l := fun _ => 4
  ht_pos := fun _ => by decide
  ht_odd := fun _ => by decide
  hk_pos := fun _ => by decide
  hl_pos := fun _ => by decide
  hodd := fun _ j hj => by interval_cases j <;> decide
  heven := fun _ j hj1 hj2 => by interval_cases j <;> decide
  hclose := fun _ => by decide

/-- **Record 2A (`five_x_plus_one_eight_cycles_complete`)**:
Complete ZERO-PNT unconditional classification of EVERY `AxbMCycle 5 1 8` in `ℕ⁺`:
either `8×{1}`, or `8×{13}`, or the `4`-fold winding of `{17, 43, 27}` (`K = 12, S = 28`). -/
theorem five_x_plus_one_eight_cycles_complete (C : AxbMCycle 5 1 8) :
    (∀ i, C.t i = 1) ∨
    (∀ i, C.t i = 13) ∨
    (((C.t 0 = 17 ∧ C.t 1 = 27 ∧ C.t 2 = 17 ∧ C.t 3 = 27 ∧
       C.t 4 = 17 ∧ C.t 5 = 27 ∧ C.t 6 = 17 ∧ C.t 7 = 27) ∨
      (C.t 0 = 27 ∧ C.t 1 = 17 ∧ C.t 2 = 27 ∧ C.t 3 = 17 ∧
       C.t 4 = 27 ∧ C.t 5 = 17 ∧ C.t 6 = 27 ∧ C.t 7 = 17)) ∧
      C.K = 12 ∧ C.S = 28) := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := five_eight_Kprime_le_11171 (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_5_m8_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 51123912) (Tcert := 75253) (by omega) (by decide) C i₀ hmin
    fp_ratio_5 hgap_k (by unfold FP_SCALE; decide)
  have hsurv : C.t i₀ = 1 ∨ C.t i₀ = 13 ∨ C.t i₀ = 17 := by
    by_contra hnot
    have ht_pos := C.ht_pos i₀
    have ht_odd := C.ht_odd i₀
    by_cases h12 : C.t i₀ < 12
    · exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
        (oddChkP_5_m8_lo_range (C.t i₀) ht_odd (by omega) h12)
    · by_cases h16 : C.t i₀ < 16
      · exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
          (oddChkP_5_m8_mid_range (C.t i₀) ht_odd (by omega) h16)
      · exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
          (oddChkP_5_m8_hi_range (C.t i₀) ht_odd (by omega) ht_lt)
  rcases hsurv with h1 | h13 | h17
  · exact Or.inl (all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_5p1_1 C i hi).2.2))
  · exact Or.inr (Or.inl (all_valleys_eq_of_fixed C i₀ h13 (fun i hi => (step_5p1_13 C i hi).2.2)))
  · right; right
    have hshift : ∀ r : ℕ,
        (r % 2 = 0 → C.t (shiftIdx C.hm i₀ r) = 17) ∧
        (r % 2 = 1 → C.t (shiftIdx C.hm i₀ r) = 27) := by
      intro r
      induction r with
      | zero =>
        rw [shiftIdx_zero]
        exact ⟨fun _ => h17, fun h => by omega⟩
      | succ r ih =>
        rw [shiftIdx_succ]
        constructor
        · intro hev
          have hprev := ih.2 (by omega)
          exact (step_5p1_27 C _ hprev).2.2
        · intro hodd
          have hprev := ih.1 (by omega)
          exact (step_5p1_17 C _ hprev).2.2
    have h07 : (C.t 0 = 17 ∧ C.t 1 = 27 ∧ C.t 2 = 17 ∧ C.t 3 = 27 ∧
                C.t 4 = 17 ∧ C.t 5 = 27 ∧ C.t 6 = 17 ∧ C.t 7 = 27) ∨
               (C.t 0 = 27 ∧ C.t 1 = 17 ∧ C.t 2 = 27 ∧ C.t 3 = 17 ∧
                C.t 4 = 27 ∧ C.t 5 = 17 ∧ C.t 6 = 27 ∧ C.t 7 = 17) := by
      have ha : ∀ r : ℕ, r % 2 = 0 → C.t (shiftIdx C.hm i₀ r) = 17 := fun r hr => (hshift r).1 hr
      have hb' : ∀ r : ℕ, r % 2 = 1 → C.t (shiftIdx C.hm i₀ r) = 27 := fun r hr => (hshift r).2 hr
      have hidx : ∀ r : Fin 8, shiftIdx C.hm i₀ r.1 = ⟨(i₀.1 + r.1) % 8, Nat.mod_lt _ (by decide)⟩ := by
        intro r; ext; rfl
      fin_cases i₀
      · left; exact ⟨ha 0 rfl, hb' 1 rfl, ha 2 rfl, hb' 3 rfl, ha 4 rfl, hb' 5 rfl, ha 6 rfl, hb' 7 rfl⟩
      · right; exact ⟨hb' 7 rfl, ha 0 rfl, hb' 1 rfl, ha 2 rfl, hb' 3 rfl, ha 4 rfl, hb' 5 rfl, ha 6 rfl⟩
      · left; exact ⟨ha 6 rfl, hb' 7 rfl, ha 0 rfl, hb' 1 rfl, ha 2 rfl, hb' 3 rfl, ha 4 rfl, hb' 5 rfl⟩
      · right; exact ⟨hb' 5 rfl, ha 6 rfl, hb' 7 rfl, ha 0 rfl, hb' 1 rfl, ha 2 rfl, hb' 3 rfl, ha 4 rfl⟩
      · left; exact ⟨ha 4 rfl, hb' 5 rfl, ha 6 rfl, hb' 7 rfl, ha 0 rfl, hb' 1 rfl, ha 2 rfl, hb' 3 rfl⟩
      · right; exact ⟨hb' 3 rfl, ha 4 rfl, hb' 5 rfl, ha 6 rfl, hb' 7 rfl, ha 0 rfl, hb' 1 rfl, ha 2 rfl⟩
      · left; exact ⟨ha 2 rfl, hb' 3 rfl, ha 4 rfl, hb' 5 rfl, ha 6 rfl, hb' 7 rfl, ha 0 rfl, hb' 1 rfl⟩
      · right; exact ⟨hb' 1 rfl, ha 2 rfl, hb' 3 rfl, ha 4 rfl, hb' 5 rfl, ha 6 rfl, hb' 7 rfl, ha 0 rfl⟩
    refine ⟨h07, ?_, ?_⟩
    · rcases h07 with ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ | ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩
      · have s0 := step_5p1_17 C 0 t0; have s1 := step_5p1_27 C 1 t1
        have s2 := step_5p1_17 C 2 t2; have s3 := step_5p1_27 C 3 t3
        have s4 := step_5p1_17 C 4 t4; have s5 := step_5p1_27 C 5 t5
        have s6 := step_5p1_17 C 6 t6; have s7 := step_5p1_27 C 7 t7
        unfold AxbMCycle.K; simp [Fin.sum_univ_eight, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1]
      · have s0 := step_5p1_27 C 0 t0; have s1 := step_5p1_17 C 1 t1
        have s2 := step_5p1_27 C 2 t2; have s3 := step_5p1_17 C 3 t3
        have s4 := step_5p1_27 C 4 t4; have s5 := step_5p1_17 C 5 t5
        have s6 := step_5p1_27 C 6 t6; have s7 := step_5p1_17 C 7 t7
        unfold AxbMCycle.K; simp [Fin.sum_univ_eight, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1]
    · rcases h07 with ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ | ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩
      · have s0 := step_5p1_17 C 0 t0; have s1 := step_5p1_27 C 1 t1
        have s2 := step_5p1_17 C 2 t2; have s3 := step_5p1_27 C 3 t3
        have s4 := step_5p1_17 C 4 t4; have s5 := step_5p1_27 C 5 t5
        have s6 := step_5p1_17 C 6 t6; have s7 := step_5p1_27 C 7 t7
        unfold AxbMCycle.S AxbMCycle.K AxbMCycle.L
        simp [Fin.sum_univ_eight, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1,
              s0.2.1, s1.2.1, s2.2.1, s3.2.1, s4.2.1, s5.2.1, s6.2.1, s7.2.1]
      · have s0 := step_5p1_27 C 0 t0; have s1 := step_5p1_17 C 1 t1
        have s2 := step_5p1_27 C 2 t2; have s3 := step_5p1_17 C 3 t3
        have s4 := step_5p1_27 C 4 t4; have s5 := step_5p1_17 C 5 t5
        have s6 := step_5p1_27 C 6 t6; have s7 := step_5p1_17 C 7 t7
        unfold AxbMCycle.S AxbMCycle.K AxbMCycle.L
        simp [Fin.sum_univ_eight, s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1,
              s0.2.1, s1.2.1, s2.2.1, s3.2.1, s4.2.1, s5.2.1, s6.2.1, s7.2.1]

/-- Unconditional ZERO-PNT non-existence of primitive `8`-cycles of `5x + 1`. -/
theorem five_x_plus_one_no_primitive_eight_cycle (C : AxbMCycle 5 1 8) :
    ¬ C.IsPrimitive := by
  rcases five_x_plus_one_eight_cycles_complete C with h1 | h13 | ⟨h17, _, _⟩
  · exact not_primitive_of_all_eq (by omega) C h1
  · exact not_primitive_of_all_eq (by omega) C h13
  · intro hinj
    have h02 : C.t (0 : Fin 8) = C.t (2 : Fin 8) := by
      rcases h17 with ⟨t0, _, t2, _, _, _, _, _⟩ | ⟨t0, _, t2, _, _, _, _, _⟩ <;> omega
    have heq := hinj h02
    have : (0 : ℕ) = 2 := congrArg Fin.val heq
    omega

/-- **Record 2B (`five_x_minus_one_eight_cycles_complete`)**:
Every positive `8`-cycle of `5x - 1` satisfies `∀ i, C.t i = 1` (`8×{1}` only), hence ZERO primitive `8`-cycles! -/
theorem five_x_minus_one_eight_cycles_complete (C : AxbMCycle 5 (-1) 8) :
    (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := five_eight_Kprime_le_11171 (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_5_m8_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 91927548) (Tcert := 41851) (by omega) (by decide) C i₀ hmin
    fp_ratio_5 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
      (oddChkM_5_m8_range (C.t i₀) (C.ht_odd i₀) hge3 ht_lt)
  have hall := all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_5m1_1 C i hi).2.2)
  exact ⟨hall, not_primitive_of_all_eq (by decide) C hall⟩

/-- Unconditional ZERO-PNT non-existence of primitive `8`-cycles of `5x - 1`. -/
theorem five_x_minus_one_no_primitive_eight_cycle (C : AxbMCycle 5 (-1) 8) :
    ¬ C.IsPrimitive :=
  (five_x_minus_one_eight_cycles_complete C).2

end FiveXOneEightCycles

/-! ## §3. Higher Route-C Atlas (`a ∈ {19..33} m = 5`, `a ∈ {35..41} m = 4`, `a ∈ {51..59} m = 1..3`) -/

section RouteCHigherMAtlas

private theorem nineteen_m5_D :
    ∑ j ∈ Finset.range 5, (((2944438979166440460009027431887853537237379264 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((42557 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_nineteen_m5 :
    checkFareyChain 5 42557 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2944438979166440460009027431887853537237379256 2944438979166440460009027431887853537237379264 (2 ^ 55 - 1) 7979
      [(40962, 7573815398335732, 1782943652961727, 545205170473880387, 128346156743128939, 385, 385),
       (7980, 22034, 5187, 159875, 37636, 75, 74)] = true := rfl

private theorem nineteen_m5_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 19 b 5) (i₀ : Fin 5) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 7979 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log19_45
    (by simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact nineteen_m5_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 19) (m := 5) (Dnum := 42557) (E := 55)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log19_45 hD_bound
    [(40962, 7573815398335732, 1782943652961727, 545205170473880387, 128346156743128939, 385, 385),
       (7980, 22034, 5187, 159875, 37636, 75, 74)] (2 ^ 55 - 1) 7979 fareyChk_nineteen_m5 (by omega)

private theorem fpChkP_nineteen_m5_0 : checkFPPlusTree 5 4247927513443 4247927513444 177425784 10 1 1024 = true := rfl
private theorem fpChkP_nineteen_m5_1 : checkFPPlusTree 5 4247927513443 4247927513444 177425784 10 1025 1024 = true := rfl
private theorem fpChkP_nineteen_m5_2 : checkFPPlusTree 5 4247927513443 4247927513444 177425784 10 2049 1024 = true := rfl
private theorem fpChkP_nineteen_m5_3 : checkFPPlusTree 5 4247927513443 4247927513444 177425784 10 3073 1024 = true := rfl
private theorem fpChkP_nineteen_m5_4 : checkFPPlusTree 5 4247927513443 4247927513444 177425784 10 4097 1024 = true := rfl
private theorem fpChkP_nineteen_m5_5 : checkFPPlusTree 5 4247927513443 4247927513444 177425784 10 5121 1024 = true := rfl
private theorem fpChkP_nineteen_m5_6 : checkFPPlusTree 5 4247927513443 4247927513444 177425784 10 6145 1024 = true := rfl
private theorem fpChkP_nineteen_m5_7 : checkFPPlusTree 5 4247927513443 4247927513444 177425784 10 7169 811 = true := rfl
private theorem fpChkP_nineteen_m5_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 7979) :
    fpGapOkPlus 5 4247927513443 4247927513444 177425784 k := by
  refine fpPlus_step (by decide) fpChkP_nineteen_m5_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_nineteen_m5_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_nineteen_m5_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_nineteen_m5_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_nineteen_m5_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_nineteen_m5_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_nineteen_m5_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  exact checkFPPlusTree_mem_local 10 7169 811 k7 (by decide) fpChkP_nineteen_m5_7 hlo7 (Nat.lt_of_le_of_lt hhi7 (by decide))

private theorem oddChkP_nineteen_m5_0 : checkOddTreeFuel 19 true false 5 24 9 1 512 = true := rfl
private theorem oddChkP_nineteen_m5_1 : checkOddTreeFuel 19 true false 5 24 9 1025 512 = true := rfl
private theorem oddChkP_nineteen_m5_2 : checkOddTreeFuel 19 true false 5 24 8 2049 172 = true := rfl
private theorem oddChkP_nineteen_m5_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2392) :
    syrFuelUnif 19 true x 24 x (5 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_nineteen_m5_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkP_nineteen_m5_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  exact checkOddTreeFuel_mem 8 2049 172 x2 (by decide) oddChkP_nineteen_m5_2 (by decide) hx2 hs2 hlo2 (lt_of_lt_of_le hhi2 (by decide))

/-- **`19x + 1, m = 5`: EMPTY (`False`)** -/
theorem nineteen_plus_m5_empty (C : AxbMCycle 19 1 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := nineteen_m5_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_nineteen_m5_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 177425784) (Tcert := 2392) (by decide) (by decide) C i₀ hmin
    fp_ratio_19 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_nineteen_m5_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_nineteen_m5_0 : checkFPMinusTree 5 4247927513443 4247927513444 12228841 10 1 1024 = true := rfl
private theorem fpChkM_nineteen_m5_1 : checkFPMinusTree 5 4247927513443 4247927513444 12228841 10 1025 1024 = true := rfl
private theorem fpChkM_nineteen_m5_2 : checkFPMinusTree 5 4247927513443 4247927513444 12228841 10 2049 1024 = true := rfl
private theorem fpChkM_nineteen_m5_3 : checkFPMinusTree 5 4247927513443 4247927513444 12228841 10 3073 1024 = true := rfl
private theorem fpChkM_nineteen_m5_4 : checkFPMinusTree 5 4247927513443 4247927513444 12228841 10 4097 1024 = true := rfl
private theorem fpChkM_nineteen_m5_5 : checkFPMinusTree 5 4247927513443 4247927513444 12228841 10 5121 1024 = true := rfl
private theorem fpChkM_nineteen_m5_6 : checkFPMinusTree 5 4247927513443 4247927513444 12228841 10 6145 1024 = true := rfl
private theorem fpChkM_nineteen_m5_7 : checkFPMinusTree 5 4247927513443 4247927513444 12228841 10 7169 811 = true := rfl
private theorem fpChkM_nineteen_m5_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 7979) :
    fpGapOkMinus 5 4247927513443 4247927513444 12228841 k := by
  refine fpMinus_step (by decide) fpChkM_nineteen_m5_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_nineteen_m5_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_nineteen_m5_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_nineteen_m5_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpMinus_step (by decide) fpChkM_nineteen_m5_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpMinus_step (by decide) fpChkM_nineteen_m5_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpMinus_step (by decide) fpChkM_nineteen_m5_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  exact checkFPMinusTree_mem_local 10 7169 811 k7 (by decide) fpChkM_nineteen_m5_7 hlo7 (Nat.lt_of_le_of_lt hhi7 (by decide))

private theorem oddChkM_nineteen_m5_0 : checkOddTreeFuel 19 false false 5 32 9 1 512 = true := rfl
private theorem oddChkM_nineteen_m5_1 : checkOddTreeFuel 19 false false 5 32 9 1025 512 = true := rfl
private theorem oddChkM_nineteen_m5_2 : checkOddTreeFuel 19 false false 5 32 9 2049 512 = true := rfl
private theorem oddChkM_nineteen_m5_3 : checkOddTreeFuel 19 false false 5 32 9 3073 512 = true := rfl
private theorem oddChkM_nineteen_m5_4 : checkOddTreeFuel 19 false false 5 32 9 4097 512 = true := rfl
private theorem oddChkM_nineteen_m5_5 : checkOddTreeFuel 19 false false 5 32 9 5121 512 = true := rfl
private theorem oddChkM_nineteen_m5_6 : checkOddTreeFuel 19 false false 5 32 9 6145 512 = true := rfl
private theorem oddChkM_nineteen_m5_7 : checkOddTreeFuel 19 false false 5 32 9 7169 512 = true := rfl
private theorem oddChkM_nineteen_m5_8 : checkOddTreeFuel 19 false false 5 32 9 8193 512 = true := rfl
private theorem oddChkM_nineteen_m5_9 : checkOddTreeFuel 19 false false 5 32 9 9217 512 = true := rfl
private theorem oddChkM_nineteen_m5_10 : checkOddTreeFuel 19 false false 5 32 9 10241 512 = true := rfl
private theorem oddChkM_nineteen_m5_11 : checkOddTreeFuel 19 false false 5 32 9 11265 512 = true := rfl
private theorem oddChkM_nineteen_m5_12 : checkOddTreeFuel 19 false false 5 32 9 12289 512 = true := rfl
private theorem oddChkM_nineteen_m5_13 : checkOddTreeFuel 19 false false 5 32 9 13313 512 = true := rfl
private theorem oddChkM_nineteen_m5_14 : checkOddTreeFuel 19 false false 5 32 9 14337 512 = true := rfl
private theorem oddChkM_nineteen_m5_15 : checkOddTreeFuel 19 false false 5 32 9 15361 512 = true := rfl
private theorem oddChkM_nineteen_m5_16 : checkOddTreeFuel 19 false false 5 32 9 16385 512 = true := rfl
private theorem oddChkM_nineteen_m5_17 : checkOddTreeFuel 19 false false 5 32 9 17409 512 = true := rfl
private theorem oddChkM_nineteen_m5_18 : checkOddTreeFuel 19 false false 5 32 9 18433 512 = true := rfl
private theorem oddChkM_nineteen_m5_19 : checkOddTreeFuel 19 false false 5 32 9 19457 512 = true := rfl
private theorem oddChkM_nineteen_m5_20 : checkOddTreeFuel 19 false false 5 32 9 20481 512 = true := rfl
private theorem oddChkM_nineteen_m5_21 : checkOddTreeFuel 19 false false 5 32 9 21505 512 = true := rfl
private theorem oddChkM_nineteen_m5_22 : checkOddTreeFuel 19 false false 5 32 9 22529 512 = true := rfl
private theorem oddChkM_nineteen_m5_23 : checkOddTreeFuel 19 false false 5 32 9 23553 512 = true := rfl
private theorem oddChkM_nineteen_m5_24 : checkOddTreeFuel 19 false false 5 32 9 24577 512 = true := rfl
private theorem oddChkM_nineteen_m5_25 : checkOddTreeFuel 19 false false 5 32 9 25601 512 = true := rfl
private theorem oddChkM_nineteen_m5_26 : checkOddTreeFuel 19 false false 5 32 9 26625 512 = true := rfl
private theorem oddChkM_nineteen_m5_27 : checkOddTreeFuel 19 false false 5 32 9 27649 512 = true := rfl
private theorem oddChkM_nineteen_m5_28 : checkOddTreeFuel 19 false false 5 32 9 28673 512 = true := rfl
private theorem oddChkM_nineteen_m5_29 : checkOddTreeFuel 19 false false 5 32 9 29697 512 = true := rfl
private theorem oddChkM_nineteen_m5_30 : checkOddTreeFuel 19 false false 5 32 9 30721 512 = true := rfl
private theorem oddChkM_nineteen_m5_31 : checkOddTreeFuel 19 false false 5 32 9 31745 512 = true := rfl
private theorem oddChkM_nineteen_m5_32 : checkOddTreeFuel 19 false false 5 32 9 32769 512 = true := rfl
private theorem oddChkM_nineteen_m5_33 : checkOddTreeFuel 19 false false 5 32 9 33793 453 = true := rfl
private theorem oddChkM_nineteen_m5_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 34699) :
    syrFuelUnif 19 false x 32 x (5 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_18 (fun x19 hx19 hs19 hlo19 hhi19 => ?_) x18 hx18 hs18 hlo18 hhi18
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_19 (fun x20 hx20 hs20 hlo20 hhi20 => ?_) x19 hx19 hs19 hlo19 hhi19
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_20 (fun x21 hx21 hs21 hlo21 hhi21 => ?_) x20 hx20 hs20 hlo20 hhi20
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_21 (fun x22 hx22 hs22 hlo22 hhi22 => ?_) x21 hx21 hs21 hlo21 hhi21
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_22 (fun x23 hx23 hs23 hlo23 hhi23 => ?_) x22 hx22 hs22 hlo22 hhi22
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_23 (fun x24 hx24 hs24 hlo24 hhi24 => ?_) x23 hx23 hs23 hlo23 hhi23
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_24 (fun x25 hx25 hs25 hlo25 hhi25 => ?_) x24 hx24 hs24 hlo24 hhi24
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_25 (fun x26 hx26 hs26 hlo26 hhi26 => ?_) x25 hx25 hs25 hlo25 hhi25
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_26 (fun x27 hx27 hs27 hlo27 hhi27 => ?_) x26 hx26 hs26 hlo26 hhi26
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_27 (fun x28 hx28 hs28 hlo28 hhi28 => ?_) x27 hx27 hs27 hlo27 hhi27
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_28 (fun x29 hx29 hs29 hlo29 hhi29 => ?_) x28 hx28 hs28 hlo28 hhi28
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_29 (fun x30 hx30 hs30 hlo30 hhi30 => ?_) x29 hx29 hs29 hlo29 hhi29
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_30 (fun x31 hx31 hs31 hlo31 hhi31 => ?_) x30 hx30 hs30 hlo30 hhi30
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_31 (fun x32 hx32 hs32 hlo32 hhi32 => ?_) x31 hx31 hs31 hlo31 hhi31
  refine oddDropFuel_step (by decide) (by decide) oddChkM_nineteen_m5_32 (fun x33 hx33 hs33 hlo33 hhi33 => ?_) x32 hx32 hs32 hlo32 hhi32
  exact checkOddTreeFuel_mem 9 33793 453 x33 (by decide) oddChkM_nineteen_m5_33 (by decide) hx33 hs33 hlo33 (lt_of_lt_of_le hhi33 (by decide))

/-- **`19x - 1, m = 5`: EMPTY (`False`)** -/
theorem nineteen_minus_m5_empty (C : AxbMCycle 19 (-1) 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := nineteen_m5_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_nineteen_m5_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 12228841) (Tcert := 34699) (by decide) (by decide) C i₀ hmin
    fp_ratio_19 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_nineteen_m5_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem twenty_three_m5_D :
    ∑ j ∈ Finset.range 5, (((3135494215929149690806752831810196118442380318 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((53727 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_twenty_three_m5 :
    checkFareyChain 5 53727 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3135494215929149690806752831810196118442380311 3135494215929149690806752831810196118442380318 (2 ^ 55 - 1) 8864
      [(52653, 51102864249552841, 11297040859830939, 119900569483483737, 26505786954666962, 392, 382),
       (12358, 230575, 50972, 162708, 35969, 81, 92),
       (8865, 40893, 9040, 26974, 5963, 66, 66)] = true := rfl

private theorem twenty_three_m5_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 23 b 5) (i₀ : Fin 5) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 8864 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log23_45
    (by simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact twenty_three_m5_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 23) (m := 5) (Dnum := 53727) (E := 55)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log23_45 hD_bound
    [(52653, 51102864249552841, 11297040859830939, 119900569483483737, 26505786954666962, 392, 382),
       (12358, 230575, 50972, 162708, 35969, 81, 92),
       (8865, 40893, 9040, 26974, 5963, 66, 66)] (2 ^ 55 - 1) 8864 fareyChk_twenty_three_m5 (by omega)

private theorem fpChkP_twenty_three_m5_0 : checkFPPlusTree 5 4523561956057 4523561956058 56026146 10 1 1024 = true := rfl
private theorem fpChkP_twenty_three_m5_1 : checkFPPlusTree 5 4523561956057 4523561956058 56026146 10 1025 1024 = true := rfl
private theorem fpChkP_twenty_three_m5_2 : checkFPPlusTree 5 4523561956057 4523561956058 56026146 10 2049 1024 = true := rfl
private theorem fpChkP_twenty_three_m5_3 : checkFPPlusTree 5 4523561956057 4523561956058 56026146 10 3073 1024 = true := rfl
private theorem fpChkP_twenty_three_m5_4 : checkFPPlusTree 5 4523561956057 4523561956058 56026146 10 4097 1024 = true := rfl
private theorem fpChkP_twenty_three_m5_5 : checkFPPlusTree 5 4523561956057 4523561956058 56026146 10 5121 1024 = true := rfl
private theorem fpChkP_twenty_three_m5_6 : checkFPPlusTree 5 4523561956057 4523561956058 56026146 10 6145 1024 = true := rfl
private theorem fpChkP_twenty_three_m5_7 : checkFPPlusTree 5 4523561956057 4523561956058 56026146 10 7169 1024 = true := rfl
private theorem fpChkP_twenty_three_m5_8 : checkFPPlusTree 5 4523561956057 4523561956058 56026146 10 8193 672 = true := rfl
private theorem fpChkP_twenty_three_m5_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 8864) :
    fpGapOkPlus 5 4523561956057 4523561956058 56026146 k := by
  refine fpPlus_step (by decide) fpChkP_twenty_three_m5_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_twenty_three_m5_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_twenty_three_m5_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_twenty_three_m5_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_twenty_three_m5_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_twenty_three_m5_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_twenty_three_m5_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_twenty_three_m5_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  exact checkFPPlusTree_mem_local 10 8193 672 k8 (by decide) fpChkP_twenty_three_m5_8 hlo8 (Nat.lt_of_le_of_lt hhi8 (by decide))

private theorem oddChkP_twenty_three_m5_0 : checkOddTreeFuel 23 true false 5 30 9 1 512 = true := rfl
private theorem oddChkP_twenty_three_m5_1 : checkOddTreeFuel 23 true false 5 30 9 1025 512 = true := rfl
private theorem oddChkP_twenty_three_m5_2 : checkOddTreeFuel 23 true false 5 30 9 2049 512 = true := rfl
private theorem oddChkP_twenty_three_m5_3 : checkOddTreeFuel 23 true false 5 30 9 3073 512 = true := rfl
private theorem oddChkP_twenty_three_m5_4 : checkOddTreeFuel 23 true false 5 30 9 4097 512 = true := rfl
private theorem oddChkP_twenty_three_m5_5 : checkOddTreeFuel 23 true false 5 30 9 5121 506 = true := rfl
private theorem oddChkP_twenty_three_m5_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 6132) :
    syrFuelUnif 23 true x 30 x (5 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_three_m5_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_three_m5_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_three_m5_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_three_m5_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_three_m5_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  exact checkOddTreeFuel_mem 9 5121 506 x5 (by decide) oddChkP_twenty_three_m5_5 (by decide) hx5 hs5 hlo5 (lt_of_lt_of_le hhi5 (by decide))

/-- **`23x + 1, m = 5`: EMPTY (`False`)** -/
theorem twenty_three_plus_m5_empty (C : AxbMCycle 23 1 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := twenty_three_m5_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_twenty_three_m5_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 56026146) (Tcert := 6132) (by decide) (by decide) C i₀ hmin
    fp_ratio_23 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_twenty_three_m5_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_twenty_three_m5_0 : checkFPMinusTree 5 4523561956057 4523561956058 138787389 10 1 1024 = true := rfl
private theorem fpChkM_twenty_three_m5_1 : checkFPMinusTree 5 4523561956057 4523561956058 138787389 10 1025 1024 = true := rfl
private theorem fpChkM_twenty_three_m5_2 : checkFPMinusTree 5 4523561956057 4523561956058 138787389 10 2049 1024 = true := rfl
private theorem fpChkM_twenty_three_m5_3 : checkFPMinusTree 5 4523561956057 4523561956058 138787389 10 3073 1024 = true := rfl
private theorem fpChkM_twenty_three_m5_4 : checkFPMinusTree 5 4523561956057 4523561956058 138787389 10 4097 1024 = true := rfl
private theorem fpChkM_twenty_three_m5_5 : checkFPMinusTree 5 4523561956057 4523561956058 138787389 10 5121 1024 = true := rfl
private theorem fpChkM_twenty_three_m5_6 : checkFPMinusTree 5 4523561956057 4523561956058 138787389 10 6145 1024 = true := rfl
private theorem fpChkM_twenty_three_m5_7 : checkFPMinusTree 5 4523561956057 4523561956058 138787389 10 7169 1024 = true := rfl
private theorem fpChkM_twenty_three_m5_8 : checkFPMinusTree 5 4523561956057 4523561956058 138787389 10 8193 672 = true := rfl
private theorem fpChkM_twenty_three_m5_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 8864) :
    fpGapOkMinus 5 4523561956057 4523561956058 138787389 k := by
  refine fpMinus_step (by decide) fpChkM_twenty_three_m5_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_twenty_three_m5_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_twenty_three_m5_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_twenty_three_m5_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpMinus_step (by decide) fpChkM_twenty_three_m5_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpMinus_step (by decide) fpChkM_twenty_three_m5_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpMinus_step (by decide) fpChkM_twenty_three_m5_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpMinus_step (by decide) fpChkM_twenty_three_m5_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  exact checkFPMinusTree_mem_local 10 8193 672 k8 (by decide) fpChkM_twenty_three_m5_8 hlo8 (Nat.lt_of_le_of_lt hhi8 (by decide))

private theorem oddChkM_twenty_three_m5_0 : checkOddTreeFuel 23 false false 5 28 9 1 512 = true := rfl
private theorem oddChkM_twenty_three_m5_1 : checkOddTreeFuel 23 false false 5 28 9 1025 512 = true := rfl
private theorem oddChkM_twenty_three_m5_2 : checkOddTreeFuel 23 false false 5 28 8 2049 214 = true := rfl
private theorem oddChkM_twenty_three_m5_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2476) :
    syrFuelUnif 23 false x 28 x (5 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_three_m5_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_three_m5_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  exact checkOddTreeFuel_mem 8 2049 214 x2 (by decide) oddChkM_twenty_three_m5_2 (by decide) hx2 hs2 hlo2 (lt_of_lt_of_le hhi2 (by decide))

/-- **`23x - 1, m = 5`: EMPTY (`False`)** -/
theorem twenty_three_minus_m5_empty (C : AxbMCycle 23 (-1) 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := twenty_three_m5_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_twenty_three_m5_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 138787389) (Tcert := 2476) (by decide) (by decide) C i₀ hmin
    fp_ratio_23 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_twenty_three_m5_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem twenty_five_m5_D :
    ∑ j ∈ Finset.range 5, (((3218875824868200749201518666452375279051202714 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((59243 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_twenty_five_m5 :
    checkFareyChain 5 59243 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3218875824868200749201518666452375279051202696 3218875824868200749201518666452375279051202714 (2 ^ 55 - 1) 11552
      [(58355, 141116600637221848, 30387805924728145, 78567331444767769, 16918553941822023, 384, 394),
       (12145, 306123, 65920, 49471, 10653, 82, 77),
       (11553, 9297, 2002, 49471, 10653, 55, 78)] = true := rfl

private theorem twenty_five_m5_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 25 b 5) (i₀ : Fin 5) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 11552 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log25_45
    (by simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact twenty_five_m5_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 25) (m := 5) (Dnum := 59243) (E := 55)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log25_45 hD_bound
    [(58355, 141116600637221848, 30387805924728145, 78567331444767769, 16918553941822023, 384, 394),
       (12145, 306123, 65920, 49471, 10653, 82, 77),
       (11553, 9297, 2002, 49471, 10653, 55, 78)] (2 ^ 55 - 1) 11552 fareyChk_twenty_five_m5 (by omega)

private theorem fpChkP_twenty_five_m5_0 : checkFPPlusTree 5 4643856189774 4643856189775 10326925 10 1 1024 = true := rfl
private theorem fpChkP_twenty_five_m5_1 : checkFPPlusTree 5 4643856189774 4643856189775 10326925 10 1025 1024 = true := rfl
private theorem fpChkP_twenty_five_m5_2 : checkFPPlusTree 5 4643856189774 4643856189775 10326925 10 2049 1024 = true := rfl
private theorem fpChkP_twenty_five_m5_3 : checkFPPlusTree 5 4643856189774 4643856189775 10326925 10 3073 1024 = true := rfl
private theorem fpChkP_twenty_five_m5_4 : checkFPPlusTree 5 4643856189774 4643856189775 10326925 10 4097 1024 = true := rfl
private theorem fpChkP_twenty_five_m5_5 : checkFPPlusTree 5 4643856189774 4643856189775 10326925 10 5121 1024 = true := rfl
private theorem fpChkP_twenty_five_m5_6 : checkFPPlusTree 5 4643856189774 4643856189775 10326925 10 6145 1024 = true := rfl
private theorem fpChkP_twenty_five_m5_7 : checkFPPlusTree 5 4643856189774 4643856189775 10326925 10 7169 1024 = true := rfl
private theorem fpChkP_twenty_five_m5_8 : checkFPPlusTree 5 4643856189774 4643856189775 10326925 10 8193 1024 = true := rfl
private theorem fpChkP_twenty_five_m5_9 : checkFPPlusTree 5 4643856189774 4643856189775 10326925 10 9217 1024 = true := rfl
private theorem fpChkP_twenty_five_m5_10 : checkFPPlusTree 5 4643856189774 4643856189775 10326925 10 10241 1024 = true := rfl
private theorem fpChkP_twenty_five_m5_11 : checkFPPlusTree 5 4643856189774 4643856189775 10326925 9 11265 288 = true := rfl
private theorem fpChkP_twenty_five_m5_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 11552) :
    fpGapOkPlus 5 4643856189774 4643856189775 10326925 k := by
  refine fpPlus_step (by decide) fpChkP_twenty_five_m5_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_twenty_five_m5_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_twenty_five_m5_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_twenty_five_m5_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_twenty_five_m5_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_twenty_five_m5_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_twenty_five_m5_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_twenty_five_m5_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpPlus_step (by decide) fpChkP_twenty_five_m5_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpPlus_step (by decide) fpChkP_twenty_five_m5_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpPlus_step (by decide) fpChkP_twenty_five_m5_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  exact checkFPPlusTree_mem_local 9 11265 288 k11 (by decide) fpChkP_twenty_five_m5_11 hlo11 (Nat.lt_of_le_of_lt hhi11 (by decide))

private theorem oddChkP_twenty_five_m5_0 : checkOddTreeFuel 25 true false 5 34 9 1 512 = true := rfl
private theorem oddChkP_twenty_five_m5_1 : checkOddTreeFuel 25 true false 5 34 9 1025 512 = true := rfl
private theorem oddChkP_twenty_five_m5_2 : checkOddTreeFuel 25 true false 5 34 9 2049 512 = true := rfl
private theorem oddChkP_twenty_five_m5_3 : checkOddTreeFuel 25 true false 5 34 9 3073 512 = true := rfl
private theorem oddChkP_twenty_five_m5_4 : checkOddTreeFuel 25 true false 5 34 9 4097 512 = true := rfl
private theorem oddChkP_twenty_five_m5_5 : checkOddTreeFuel 25 true false 5 34 9 5121 512 = true := rfl
private theorem oddChkP_twenty_five_m5_6 : checkOddTreeFuel 25 true false 5 34 9 6145 512 = true := rfl
private theorem oddChkP_twenty_five_m5_7 : checkOddTreeFuel 25 true false 5 34 9 7169 512 = true := rfl
private theorem oddChkP_twenty_five_m5_8 : checkOddTreeFuel 25 true false 5 34 9 8193 512 = true := rfl
private theorem oddChkP_twenty_five_m5_9 : checkOddTreeFuel 25 true false 5 34 9 9217 512 = true := rfl
private theorem oddChkP_twenty_five_m5_10 : checkOddTreeFuel 25 true false 5 34 9 10241 512 = true := rfl
private theorem oddChkP_twenty_five_m5_11 : checkOddTreeFuel 25 true false 5 34 9 11265 512 = true := rfl
private theorem oddChkP_twenty_five_m5_12 : checkOddTreeFuel 25 true false 5 34 9 12289 512 = true := rfl
private theorem oddChkP_twenty_five_m5_13 : checkOddTreeFuel 25 true false 5 34 9 13313 512 = true := rfl
private theorem oddChkP_twenty_five_m5_14 : checkOddTreeFuel 25 true false 5 34 9 14337 512 = true := rfl
private theorem oddChkP_twenty_five_m5_15 : checkOddTreeFuel 25 true false 5 34 9 15361 512 = true := rfl
private theorem oddChkP_twenty_five_m5_16 : checkOddTreeFuel 25 true false 5 34 9 16385 512 = true := rfl
private theorem oddChkP_twenty_five_m5_17 : checkOddTreeFuel 25 true false 5 34 9 17409 512 = true := rfl
private theorem oddChkP_twenty_five_m5_18 : checkOddTreeFuel 25 true false 5 34 9 18433 512 = true := rfl
private theorem oddChkP_twenty_five_m5_19 : checkOddTreeFuel 25 true false 5 34 9 19457 512 = true := rfl
private theorem oddChkP_twenty_five_m5_20 : checkOddTreeFuel 25 true false 5 34 9 20481 512 = true := rfl
private theorem oddChkP_twenty_five_m5_21 : checkOddTreeFuel 25 true false 5 34 9 21505 512 = true := rfl
private theorem oddChkP_twenty_five_m5_22 : checkOddTreeFuel 25 true false 5 34 9 22529 512 = true := rfl
private theorem oddChkP_twenty_five_m5_23 : checkOddTreeFuel 25 true false 5 34 9 23553 512 = true := rfl
private theorem oddChkP_twenty_five_m5_24 : checkOddTreeFuel 25 true false 5 34 9 24577 512 = true := rfl
private theorem oddChkP_twenty_five_m5_25 : checkOddTreeFuel 25 true false 5 34 9 25601 512 = true := rfl
private theorem oddChkP_twenty_five_m5_26 : checkOddTreeFuel 25 true false 5 34 9 26625 512 = true := rfl
private theorem oddChkP_twenty_five_m5_27 : checkOddTreeFuel 25 true false 5 34 9 27649 512 = true := rfl
private theorem oddChkP_twenty_five_m5_28 : checkOddTreeFuel 25 true false 5 34 9 28673 512 = true := rfl
private theorem oddChkP_twenty_five_m5_29 : checkOddTreeFuel 25 true false 5 34 9 29697 337 = true := rfl
private theorem oddChkP_twenty_five_m5_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 30371) :
    syrFuelUnif 25 true x 34 x (5 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_18 (fun x19 hx19 hs19 hlo19 hhi19 => ?_) x18 hx18 hs18 hlo18 hhi18
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_19 (fun x20 hx20 hs20 hlo20 hhi20 => ?_) x19 hx19 hs19 hlo19 hhi19
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_20 (fun x21 hx21 hs21 hlo21 hhi21 => ?_) x20 hx20 hs20 hlo20 hhi20
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_21 (fun x22 hx22 hs22 hlo22 hhi22 => ?_) x21 hx21 hs21 hlo21 hhi21
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_22 (fun x23 hx23 hs23 hlo23 hhi23 => ?_) x22 hx22 hs22 hlo22 hhi22
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_23 (fun x24 hx24 hs24 hlo24 hhi24 => ?_) x23 hx23 hs23 hlo23 hhi23
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_24 (fun x25 hx25 hs25 hlo25 hhi25 => ?_) x24 hx24 hs24 hlo24 hhi24
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_25 (fun x26 hx26 hs26 hlo26 hhi26 => ?_) x25 hx25 hs25 hlo25 hhi25
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_26 (fun x27 hx27 hs27 hlo27 hhi27 => ?_) x26 hx26 hs26 hlo26 hhi26
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_27 (fun x28 hx28 hs28 hlo28 hhi28 => ?_) x27 hx27 hs27 hlo27 hhi27
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_five_m5_28 (fun x29 hx29 hs29 hlo29 hhi29 => ?_) x28 hx28 hs28 hlo28 hhi28
  exact checkOddTreeFuel_mem 9 29697 337 x29 (by decide) oddChkP_twenty_five_m5_29 (by decide) hx29 hs29 hlo29 (lt_of_lt_of_le hhi29 (by decide))

/-- **`25x + 1, m = 5`: EMPTY (`False`)** -/
theorem twenty_five_plus_m5_empty (C : AxbMCycle 25 1 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := twenty_five_m5_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_twenty_five_m5_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 10326925) (Tcert := 30371) (by decide) (by decide) C i₀ hmin
    fp_ratio_25 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_twenty_five_m5_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_twenty_five_m5_0 : checkFPMinusTree 5 4643856189774 4643856189775 91927548 10 1 1024 = true := rfl
private theorem fpChkM_twenty_five_m5_1 : checkFPMinusTree 5 4643856189774 4643856189775 91927548 10 1025 1024 = true := rfl
private theorem fpChkM_twenty_five_m5_2 : checkFPMinusTree 5 4643856189774 4643856189775 91927548 10 2049 1024 = true := rfl
private theorem fpChkM_twenty_five_m5_3 : checkFPMinusTree 5 4643856189774 4643856189775 91927548 10 3073 1024 = true := rfl
private theorem fpChkM_twenty_five_m5_4 : checkFPMinusTree 5 4643856189774 4643856189775 91927548 10 4097 1024 = true := rfl
private theorem fpChkM_twenty_five_m5_5 : checkFPMinusTree 5 4643856189774 4643856189775 91927548 10 5121 1024 = true := rfl
private theorem fpChkM_twenty_five_m5_6 : checkFPMinusTree 5 4643856189774 4643856189775 91927548 10 6145 1024 = true := rfl
private theorem fpChkM_twenty_five_m5_7 : checkFPMinusTree 5 4643856189774 4643856189775 91927548 10 7169 1024 = true := rfl
private theorem fpChkM_twenty_five_m5_8 : checkFPMinusTree 5 4643856189774 4643856189775 91927548 10 8193 1024 = true := rfl
private theorem fpChkM_twenty_five_m5_9 : checkFPMinusTree 5 4643856189774 4643856189775 91927548 10 9217 1024 = true := rfl
private theorem fpChkM_twenty_five_m5_10 : checkFPMinusTree 5 4643856189774 4643856189775 91927548 10 10241 1024 = true := rfl
private theorem fpChkM_twenty_five_m5_11 : checkFPMinusTree 5 4643856189774 4643856189775 91927548 9 11265 288 = true := rfl
private theorem fpChkM_twenty_five_m5_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 11552) :
    fpGapOkMinus 5 4643856189774 4643856189775 91927548 k := by
  refine fpMinus_step (by decide) fpChkM_twenty_five_m5_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_twenty_five_m5_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_twenty_five_m5_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_twenty_five_m5_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpMinus_step (by decide) fpChkM_twenty_five_m5_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpMinus_step (by decide) fpChkM_twenty_five_m5_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpMinus_step (by decide) fpChkM_twenty_five_m5_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpMinus_step (by decide) fpChkM_twenty_five_m5_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpMinus_step (by decide) fpChkM_twenty_five_m5_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpMinus_step (by decide) fpChkM_twenty_five_m5_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpMinus_step (by decide) fpChkM_twenty_five_m5_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  exact checkFPMinusTree_mem_local 9 11265 288 k11 (by decide) fpChkM_twenty_five_m5_11 hlo11 (Nat.lt_of_le_of_lt hhi11 (by decide))

private theorem oddChkM_twenty_five_m5_0 : checkOddTreeFuel 25 false false 5 24 9 1 512 = true := rfl
private theorem oddChkM_twenty_five_m5_1 : checkOddTreeFuel 25 false false 5 24 9 1025 512 = true := rfl
private theorem oddChkM_twenty_five_m5_2 : checkOddTreeFuel 25 false false 5 24 9 2049 512 = true := rfl
private theorem oddChkM_twenty_five_m5_3 : checkOddTreeFuel 25 false false 5 24 8 3073 170 = true := rfl
private theorem oddChkM_twenty_five_m5_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3412) :
    syrFuelUnif 25 false x 24 x (5 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_five_m5_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_five_m5_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_five_m5_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  exact checkOddTreeFuel_mem 8 3073 170 x3 (by decide) oddChkM_twenty_five_m5_3 (by decide) hx3 hs3 hlo3 (lt_of_lt_of_le hhi3 (by decide))

/-- **`25x - 1, m = 5`: EMPTY (`False`)** -/
theorem twenty_five_minus_m5_empty (C : AxbMCycle 25 (-1) 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := twenty_five_m5_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_twenty_five_m5_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 91927548) (Tcert := 3412) (by decide) (by decide) C i₀ hmin
    fp_ratio_25 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_twenty_five_m5_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem twenty_seven_m5_D :
    ∑ j ∈ Finset.range 5, (((3295836866004329074185735710767577113942471674 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((64704 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_twenty_seven_m5 :
    checkFareyChain 5 64704 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3295836866004329074185735710767577113942471671 3295836866004329074185735710767577113942471674 (2 ^ 55 - 1) 10837
      [(62440, 29644583530656972, 6234549927241963, 157337933342942527, 33089727837168375, 379, 386),
       (13912, 277267, 58312, 125743, 26445, 81, 86),
       (10838, 25781, 5422, 48400, 10179, 67, 64)] = true := rfl

private theorem twenty_seven_m5_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 27 b 5) (i₀ : Fin 5) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 10837 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log27_45
    (by simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact twenty_seven_m5_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 27) (m := 5) (Dnum := 64704) (E := 55)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log27_45 hD_bound
    [(62440, 29644583530656972, 6234549927241963, 157337933342942527, 33089727837168375, 379, 386),
       (13912, 277267, 58312, 125743, 26445, 81, 86),
       (10838, 25781, 5422, 48400, 10179, 67, 64)] (2 ^ 55 - 1) 10837 fareyChk_twenty_seven_m5 (by omega)

private theorem fpChkP_twenty_seven_m5_0 : checkFPPlusTree 5 4754887502163 4754887502164 115472644 10 1 1024 = true := rfl
private theorem fpChkP_twenty_seven_m5_1 : checkFPPlusTree 5 4754887502163 4754887502164 115472644 10 1025 1024 = true := rfl
private theorem fpChkP_twenty_seven_m5_2 : checkFPPlusTree 5 4754887502163 4754887502164 115472644 10 2049 1024 = true := rfl
private theorem fpChkP_twenty_seven_m5_3 : checkFPPlusTree 5 4754887502163 4754887502164 115472644 10 3073 1024 = true := rfl
private theorem fpChkP_twenty_seven_m5_4 : checkFPPlusTree 5 4754887502163 4754887502164 115472644 10 4097 1024 = true := rfl
private theorem fpChkP_twenty_seven_m5_5 : checkFPPlusTree 5 4754887502163 4754887502164 115472644 10 5121 1024 = true := rfl
private theorem fpChkP_twenty_seven_m5_6 : checkFPPlusTree 5 4754887502163 4754887502164 115472644 10 6145 1024 = true := rfl
private theorem fpChkP_twenty_seven_m5_7 : checkFPPlusTree 5 4754887502163 4754887502164 115472644 10 7169 1024 = true := rfl
private theorem fpChkP_twenty_seven_m5_8 : checkFPPlusTree 5 4754887502163 4754887502164 115472644 10 8193 1024 = true := rfl
private theorem fpChkP_twenty_seven_m5_9 : checkFPPlusTree 5 4754887502163 4754887502164 115472644 10 9217 1024 = true := rfl
private theorem fpChkP_twenty_seven_m5_10 : checkFPPlusTree 5 4754887502163 4754887502164 115472644 10 10241 597 = true := rfl
private theorem fpChkP_twenty_seven_m5_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 10837) :
    fpGapOkPlus 5 4754887502163 4754887502164 115472644 k := by
  refine fpPlus_step (by decide) fpChkP_twenty_seven_m5_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_twenty_seven_m5_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_twenty_seven_m5_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_twenty_seven_m5_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_twenty_seven_m5_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_twenty_seven_m5_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_twenty_seven_m5_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_twenty_seven_m5_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpPlus_step (by decide) fpChkP_twenty_seven_m5_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpPlus_step (by decide) fpChkP_twenty_seven_m5_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  exact checkFPPlusTree_mem_local 10 10241 597 k10 (by decide) fpChkP_twenty_seven_m5_10 hlo10 (Nat.lt_of_le_of_lt hhi10 (by decide))

private theorem oddChkP_twenty_seven_m5_0 : checkOddTreeFuel 27 true true 5 25 9 1 512 = true := rfl
private theorem oddChkP_twenty_seven_m5_1 : checkOddTreeFuel 27 true true 5 25 9 1025 512 = true := rfl
private theorem oddChkP_twenty_seven_m5_2 : checkOddTreeFuel 27 true true 5 25 8 2049 225 = true := rfl
private theorem oddChkP_twenty_seven_m5_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 2499) :
    syrFuelUnif 27 true x 25 x (5 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_seven_m5_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_seven_m5_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  exact checkOddTreeFuel_mem 8 2049 225 x2 (by decide) oddChkP_twenty_seven_m5_2 (by decide) hx2 hs2 hlo2 (lt_of_lt_of_le hhi2 (by decide))

/-- **`27x + 1, m = 5`: EMPTY (`False`)** -/
theorem twenty_seven_plus_m5_empty (C : AxbMCycle 27 1 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := twenty_seven_m5_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_twenty_seven_m5_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 115472644) (Tcert := 2499) (by decide) (by decide) C i₀ hmin
    fp_ratio_27 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_twenty_seven_m5_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_twenty_seven_m5_0 : checkFPMinusTree 5 4754887502163 4754887502164 36727786 10 1 1024 = true := rfl
private theorem fpChkM_twenty_seven_m5_1 : checkFPMinusTree 5 4754887502163 4754887502164 36727786 10 1025 1024 = true := rfl
private theorem fpChkM_twenty_seven_m5_2 : checkFPMinusTree 5 4754887502163 4754887502164 36727786 10 2049 1024 = true := rfl
private theorem fpChkM_twenty_seven_m5_3 : checkFPMinusTree 5 4754887502163 4754887502164 36727786 10 3073 1024 = true := rfl
private theorem fpChkM_twenty_seven_m5_4 : checkFPMinusTree 5 4754887502163 4754887502164 36727786 10 4097 1024 = true := rfl
private theorem fpChkM_twenty_seven_m5_5 : checkFPMinusTree 5 4754887502163 4754887502164 36727786 10 5121 1024 = true := rfl
private theorem fpChkM_twenty_seven_m5_6 : checkFPMinusTree 5 4754887502163 4754887502164 36727786 10 6145 1024 = true := rfl
private theorem fpChkM_twenty_seven_m5_7 : checkFPMinusTree 5 4754887502163 4754887502164 36727786 10 7169 1024 = true := rfl
private theorem fpChkM_twenty_seven_m5_8 : checkFPMinusTree 5 4754887502163 4754887502164 36727786 10 8193 1024 = true := rfl
private theorem fpChkM_twenty_seven_m5_9 : checkFPMinusTree 5 4754887502163 4754887502164 36727786 10 9217 1024 = true := rfl
private theorem fpChkM_twenty_seven_m5_10 : checkFPMinusTree 5 4754887502163 4754887502164 36727786 10 10241 597 = true := rfl
private theorem fpChkM_twenty_seven_m5_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 10837) :
    fpGapOkMinus 5 4754887502163 4754887502164 36727786 k := by
  refine fpMinus_step (by decide) fpChkM_twenty_seven_m5_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_twenty_seven_m5_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_twenty_seven_m5_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_twenty_seven_m5_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpMinus_step (by decide) fpChkM_twenty_seven_m5_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpMinus_step (by decide) fpChkM_twenty_seven_m5_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpMinus_step (by decide) fpChkM_twenty_seven_m5_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpMinus_step (by decide) fpChkM_twenty_seven_m5_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpMinus_step (by decide) fpChkM_twenty_seven_m5_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpMinus_step (by decide) fpChkM_twenty_seven_m5_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  exact checkFPMinusTree_mem_local 10 10241 597 k10 (by decide) fpChkM_twenty_seven_m5_10 hlo10 (Nat.lt_of_le_of_lt hhi10 (by decide))

private theorem oddChkM_twenty_seven_m5_0 : checkOddTreeFuel 27 false true 5 26 9 1 512 = true := rfl
private theorem oddChkM_twenty_seven_m5_1 : checkOddTreeFuel 27 false true 5 26 9 1025 512 = true := rfl
private theorem oddChkM_twenty_seven_m5_2 : checkOddTreeFuel 27 false true 5 26 9 2049 512 = true := rfl
private theorem oddChkM_twenty_seven_m5_3 : checkOddTreeFuel 27 false true 5 26 9 3073 512 = true := rfl
private theorem oddChkM_twenty_seven_m5_4 : checkOddTreeFuel 27 false true 5 26 9 4097 512 = true := rfl
private theorem oddChkM_twenty_seven_m5_5 : checkOddTreeFuel 27 false true 5 26 9 5121 512 = true := rfl
private theorem oddChkM_twenty_seven_m5_6 : checkOddTreeFuel 27 false true 5 26 9 6145 512 = true := rfl
private theorem oddChkM_twenty_seven_m5_7 : checkOddTreeFuel 27 false true 5 26 9 7169 344 = true := rfl
private theorem oddChkM_twenty_seven_m5_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 7857) :
    syrFuelUnif 27 false x 26 x (5 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_seven_m5_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_seven_m5_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_seven_m5_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_seven_m5_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_seven_m5_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_seven_m5_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_seven_m5_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  exact checkOddTreeFuel_mem 9 7169 344 x7 (by decide) oddChkM_twenty_seven_m5_7 (by decide) hx7 hs7 hlo7 (lt_of_lt_of_le hhi7 (by decide))

/-- **`27x - 1, m = 5`: EMPTY (`False`)** -/
theorem twenty_seven_minus_m5_empty (C : AxbMCycle 27 (-1) 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := twenty_seven_m5_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_twenty_seven_m5_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 36727786) (Tcert := 7857) (by decide) (by decide) C i₀ hmin
    fp_ratio_27 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_twenty_seven_m5_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem twenty_nine_m5_D :
    ∑ j ∈ Finset.range 5, (((3367295829986474027183272032361911605494512918 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((70107 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_twenty_nine_m5 :
    checkFareyChain 5 70107 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3367295829986474027183272032361911605494512907 3367295829986474027183272032361911605494512918 (2 ^ 55 - 1) 11567
      [(68705, 67355276167783369, 13864870248635997, 135330435805831266, 27857341546120529, 392, 382),
       (16476, 252547, 51986, 328725, 67667, 84, 94),
       (13496, 24013, 4943, 76178, 15681, 62, 77),
       (11568, 24013, 4943, 52165, 10738, 63, 66)] = true := rfl

private theorem twenty_nine_m5_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 29 b 5) (i₀ : Fin 5) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 11567 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log29_45
    (by simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact twenty_nine_m5_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 29) (m := 5) (Dnum := 70107) (E := 55)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log29_45 hD_bound
    [(68705, 67355276167783369, 13864870248635997, 135330435805831266, 27857341546120529, 392, 382),
       (16476, 252547, 51986, 328725, 67667, 84, 94),
       (13496, 24013, 4943, 76178, 15681, 62, 77),
       (11568, 24013, 4943, 52165, 10738, 63, 66)] (2 ^ 55 - 1) 11567 fareyChk_twenty_nine_m5 (by omega)

private theorem fpChkP_twenty_nine_m5_0 : checkFPPlusTree 5 4857980995127 4857980995128 74315536 10 1 1024 = true := rfl
private theorem fpChkP_twenty_nine_m5_1 : checkFPPlusTree 5 4857980995127 4857980995128 74315536 10 1025 1024 = true := rfl
private theorem fpChkP_twenty_nine_m5_2 : checkFPPlusTree 5 4857980995127 4857980995128 74315536 10 2049 1024 = true := rfl
private theorem fpChkP_twenty_nine_m5_3 : checkFPPlusTree 5 4857980995127 4857980995128 74315536 10 3073 1024 = true := rfl
private theorem fpChkP_twenty_nine_m5_4 : checkFPPlusTree 5 4857980995127 4857980995128 74315536 10 4097 1024 = true := rfl
private theorem fpChkP_twenty_nine_m5_5 : checkFPPlusTree 5 4857980995127 4857980995128 74315536 10 5121 1024 = true := rfl
private theorem fpChkP_twenty_nine_m5_6 : checkFPPlusTree 5 4857980995127 4857980995128 74315536 10 6145 1024 = true := rfl
private theorem fpChkP_twenty_nine_m5_7 : checkFPPlusTree 5 4857980995127 4857980995128 74315536 10 7169 1024 = true := rfl
private theorem fpChkP_twenty_nine_m5_8 : checkFPPlusTree 5 4857980995127 4857980995128 74315536 10 8193 1024 = true := rfl
private theorem fpChkP_twenty_nine_m5_9 : checkFPPlusTree 5 4857980995127 4857980995128 74315536 10 9217 1024 = true := rfl
private theorem fpChkP_twenty_nine_m5_10 : checkFPPlusTree 5 4857980995127 4857980995128 74315536 10 10241 1024 = true := rfl
private theorem fpChkP_twenty_nine_m5_11 : checkFPPlusTree 5 4857980995127 4857980995128 74315536 9 11265 303 = true := rfl
private theorem fpChkP_twenty_nine_m5_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 11567) :
    fpGapOkPlus 5 4857980995127 4857980995128 74315536 k := by
  refine fpPlus_step (by decide) fpChkP_twenty_nine_m5_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_twenty_nine_m5_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_twenty_nine_m5_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_twenty_nine_m5_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_twenty_nine_m5_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_twenty_nine_m5_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_twenty_nine_m5_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_twenty_nine_m5_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpPlus_step (by decide) fpChkP_twenty_nine_m5_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpPlus_step (by decide) fpChkP_twenty_nine_m5_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpPlus_step (by decide) fpChkP_twenty_nine_m5_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  exact checkFPPlusTree_mem_local 9 11265 303 k11 (by decide) fpChkP_twenty_nine_m5_11 hlo11 (Nat.lt_of_le_of_lt hhi11 (by decide))

private theorem oddChkP_twenty_nine_m5_0 : checkOddTreeFuel 29 true false 5 29 9 1 512 = true := rfl
private theorem oddChkP_twenty_nine_m5_1 : checkOddTreeFuel 29 true false 5 29 9 1025 512 = true := rfl
private theorem oddChkP_twenty_nine_m5_2 : checkOddTreeFuel 29 true false 5 29 9 2049 512 = true := rfl
private theorem oddChkP_twenty_nine_m5_3 : checkOddTreeFuel 29 true false 5 29 9 3073 262 = true := rfl
private theorem oddChkP_twenty_nine_m5_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3596) :
    syrFuelUnif 29 true x 29 x (5 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_nine_m5_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_nine_m5_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkP_twenty_nine_m5_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  exact checkOddTreeFuel_mem 9 3073 262 x3 (by decide) oddChkP_twenty_nine_m5_3 (by decide) hx3 hs3 hlo3 (lt_of_lt_of_le hhi3 (by decide))

/-- **`29x + 1, m = 5`: EMPTY (`False`)** -/
theorem twenty_nine_plus_m5_empty (C : AxbMCycle 29 1 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := twenty_nine_m5_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_twenty_nine_m5_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 74315536) (Tcert := 3596) (by decide) (by decide) C i₀ hmin
    fp_ratio_29 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_twenty_nine_m5_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_twenty_nine_m5_0 : checkFPMinusTree 5 4857980995127 4857980995128 58912761 10 1 1024 = true := rfl
private theorem fpChkM_twenty_nine_m5_1 : checkFPMinusTree 5 4857980995127 4857980995128 58912761 10 1025 1024 = true := rfl
private theorem fpChkM_twenty_nine_m5_2 : checkFPMinusTree 5 4857980995127 4857980995128 58912761 10 2049 1024 = true := rfl
private theorem fpChkM_twenty_nine_m5_3 : checkFPMinusTree 5 4857980995127 4857980995128 58912761 10 3073 1024 = true := rfl
private theorem fpChkM_twenty_nine_m5_4 : checkFPMinusTree 5 4857980995127 4857980995128 58912761 10 4097 1024 = true := rfl
private theorem fpChkM_twenty_nine_m5_5 : checkFPMinusTree 5 4857980995127 4857980995128 58912761 10 5121 1024 = true := rfl
private theorem fpChkM_twenty_nine_m5_6 : checkFPMinusTree 5 4857980995127 4857980995128 58912761 10 6145 1024 = true := rfl
private theorem fpChkM_twenty_nine_m5_7 : checkFPMinusTree 5 4857980995127 4857980995128 58912761 10 7169 1024 = true := rfl
private theorem fpChkM_twenty_nine_m5_8 : checkFPMinusTree 5 4857980995127 4857980995128 58912761 10 8193 1024 = true := rfl
private theorem fpChkM_twenty_nine_m5_9 : checkFPMinusTree 5 4857980995127 4857980995128 58912761 10 9217 1024 = true := rfl
private theorem fpChkM_twenty_nine_m5_10 : checkFPMinusTree 5 4857980995127 4857980995128 58912761 10 10241 1024 = true := rfl
private theorem fpChkM_twenty_nine_m5_11 : checkFPMinusTree 5 4857980995127 4857980995128 58912761 9 11265 303 = true := rfl
private theorem fpChkM_twenty_nine_m5_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 11567) :
    fpGapOkMinus 5 4857980995127 4857980995128 58912761 k := by
  refine fpMinus_step (by decide) fpChkM_twenty_nine_m5_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_twenty_nine_m5_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_twenty_nine_m5_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_twenty_nine_m5_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpMinus_step (by decide) fpChkM_twenty_nine_m5_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpMinus_step (by decide) fpChkM_twenty_nine_m5_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpMinus_step (by decide) fpChkM_twenty_nine_m5_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpMinus_step (by decide) fpChkM_twenty_nine_m5_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpMinus_step (by decide) fpChkM_twenty_nine_m5_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpMinus_step (by decide) fpChkM_twenty_nine_m5_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpMinus_step (by decide) fpChkM_twenty_nine_m5_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  exact checkFPMinusTree_mem_local 9 11265 303 k11 (by decide) fpChkM_twenty_nine_m5_11 hlo11 (Nat.lt_of_le_of_lt hhi11 (by decide))

private theorem oddChkM_twenty_nine_m5_0 : checkOddTreeFuel 29 false false 5 27 9 1 512 = true := rfl
private theorem oddChkM_twenty_nine_m5_1 : checkOddTreeFuel 29 false false 5 27 9 1025 512 = true := rfl
private theorem oddChkM_twenty_nine_m5_2 : checkOddTreeFuel 29 false false 5 27 9 2049 512 = true := rfl
private theorem oddChkM_twenty_nine_m5_3 : checkOddTreeFuel 29 false false 5 27 9 3073 512 = true := rfl
private theorem oddChkM_twenty_nine_m5_4 : checkOddTreeFuel 29 false false 5 27 8 4097 219 = true := rfl
private theorem oddChkM_twenty_nine_m5_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 4535) :
    syrFuelUnif 29 false x 27 x (5 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_nine_m5_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_nine_m5_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_nine_m5_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkM_twenty_nine_m5_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  exact checkOddTreeFuel_mem 8 4097 219 x4 (by decide) oddChkM_twenty_nine_m5_4 (by decide) hx4 hs4 hlo4 (lt_of_lt_of_le hhi4 (by decide))

/-- **`29x - 1, m = 5`: EMPTY (`False`)** -/
theorem twenty_nine_minus_m5_empty (C : AxbMCycle 29 (-1) 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := twenty_nine_m5_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_twenty_nine_m5_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 58912761) (Tcert := 4535) (by decide) (by decide) C i₀ hmin
    fp_ratio_29 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_twenty_nine_m5_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem thirty_one_m5_D :
    ∑ j ∈ Finset.range 5, (((3433987204485146245929164324542357210449938935 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((75451 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_thirty_one_m5 :
    checkFareyChain 5 75451 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3433987204485146245929164324542357210449938925 3433987204485146245929164324542357210449938935 (2 ^ 55 - 1) 12260
      [(72999, 139286981775639587, 28114950044190439, 103597412019374182, 20911042988380131, 387, 386),
       (16411, 332164, 67047, 157375, 31766, 82, 87),
       (12261, 17414, 3515, 70305, 14191, 65, 63)] = true := rfl

private theorem thirty_one_m5_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 31 b 5) (i₀ : Fin 5) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 12260 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log31_45
    (by simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact thirty_one_m5_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 31) (m := 5) (Dnum := 75451) (E := 55)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log31_45 hD_bound
    [(72999, 139286981775639587, 28114950044190439, 103597412019374182, 20911042988380131, 387, 386),
       (16411, 332164, 67047, 157375, 31766, 82, 87),
       (12261, 17414, 3515, 70305, 14191, 65, 63)] (2 ^ 55 - 1) 12260 fareyChk_thirty_one_m5 (by omega)

private theorem fpChkP_thirty_one_m5_0 : checkFPPlusTree 5 4954196310386 4954196310387 190308388 10 1 1024 = true := rfl
private theorem fpChkP_thirty_one_m5_1 : checkFPPlusTree 5 4954196310386 4954196310387 190308388 10 1025 1024 = true := rfl
private theorem fpChkP_thirty_one_m5_2 : checkFPPlusTree 5 4954196310386 4954196310387 190308388 10 2049 1024 = true := rfl
private theorem fpChkP_thirty_one_m5_3 : checkFPPlusTree 5 4954196310386 4954196310387 190308388 10 3073 1024 = true := rfl
private theorem fpChkP_thirty_one_m5_4 : checkFPPlusTree 5 4954196310386 4954196310387 190308388 10 4097 1024 = true := rfl
private theorem fpChkP_thirty_one_m5_5 : checkFPPlusTree 5 4954196310386 4954196310387 190308388 10 5121 1024 = true := rfl
private theorem fpChkP_thirty_one_m5_6 : checkFPPlusTree 5 4954196310386 4954196310387 190308388 10 6145 1024 = true := rfl
private theorem fpChkP_thirty_one_m5_7 : checkFPPlusTree 5 4954196310386 4954196310387 190308388 10 7169 1024 = true := rfl
private theorem fpChkP_thirty_one_m5_8 : checkFPPlusTree 5 4954196310386 4954196310387 190308388 10 8193 1024 = true := rfl
private theorem fpChkP_thirty_one_m5_9 : checkFPPlusTree 5 4954196310386 4954196310387 190308388 10 9217 1024 = true := rfl
private theorem fpChkP_thirty_one_m5_10 : checkFPPlusTree 5 4954196310386 4954196310387 190308388 10 10241 1024 = true := rfl
private theorem fpChkP_thirty_one_m5_11 : checkFPPlusTree 5 4954196310386 4954196310387 190308388 10 11265 996 = true := rfl
private theorem fpChkP_thirty_one_m5_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 12260) :
    fpGapOkPlus 5 4954196310386 4954196310387 190308388 k := by
  refine fpPlus_step (by decide) fpChkP_thirty_one_m5_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_thirty_one_m5_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_thirty_one_m5_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_thirty_one_m5_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_thirty_one_m5_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_thirty_one_m5_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_thirty_one_m5_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_thirty_one_m5_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpPlus_step (by decide) fpChkP_thirty_one_m5_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpPlus_step (by decide) fpChkP_thirty_one_m5_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpPlus_step (by decide) fpChkP_thirty_one_m5_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  exact checkFPPlusTree_mem_local 10 11265 996 k11 (by decide) fpChkP_thirty_one_m5_11 hlo11 (Nat.lt_of_le_of_lt hhi11 (by decide))

private theorem oddChkP_thirty_one_m5_0 : checkOddTreeFuel 31 true false 5 25 9 3 512 = true := rfl
private theorem oddChkP_thirty_one_m5_1 : checkOddTreeFuel 31 true false 5 25 8 1027 141 = true := rfl
private theorem oddChkP_thirty_one_m5_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 3 ≤ x) (hhi : x < 1308) :
    syrFuelUnif 31 true x 25 x (5 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirty_one_m5_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  exact checkOddTreeFuel_mem 8 1027 141 x1 (by decide) oddChkP_thirty_one_m5_1 (by decide) hx1 hs1 hlo1 (lt_of_lt_of_le hhi1 (by decide))

/-- **`31x + 1, m = 5`: ONLY `5×{1}`** -/
theorem thirty_one_plus_m5_only_one (C : AxbMCycle 31 1 5) : (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirty_one_m5_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_thirty_one_m5_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 190308388) (Tcert := 1308) (by decide) (by decide) C i₀ hmin
    fp_ratio_31 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
      (oddChkP_thirty_one_m5_range (C.t i₀) (C.ht_odd i₀) hge3 ht_lt)
  have hall := one_valley_propagates_all_one_plus (s := 5) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

private theorem fpChkM_thirty_one_m5_0 : checkFPMinusTree 5 4954196310386 4954196310387 31006790 10 1 1024 = true := rfl
private theorem fpChkM_thirty_one_m5_1 : checkFPMinusTree 5 4954196310386 4954196310387 31006790 10 1025 1024 = true := rfl
private theorem fpChkM_thirty_one_m5_2 : checkFPMinusTree 5 4954196310386 4954196310387 31006790 10 2049 1024 = true := rfl
private theorem fpChkM_thirty_one_m5_3 : checkFPMinusTree 5 4954196310386 4954196310387 31006790 10 3073 1024 = true := rfl
private theorem fpChkM_thirty_one_m5_4 : checkFPMinusTree 5 4954196310386 4954196310387 31006790 10 4097 1024 = true := rfl
private theorem fpChkM_thirty_one_m5_5 : checkFPMinusTree 5 4954196310386 4954196310387 31006790 10 5121 1024 = true := rfl
private theorem fpChkM_thirty_one_m5_6 : checkFPMinusTree 5 4954196310386 4954196310387 31006790 10 6145 1024 = true := rfl
private theorem fpChkM_thirty_one_m5_7 : checkFPMinusTree 5 4954196310386 4954196310387 31006790 10 7169 1024 = true := rfl
private theorem fpChkM_thirty_one_m5_8 : checkFPMinusTree 5 4954196310386 4954196310387 31006790 10 8193 1024 = true := rfl
private theorem fpChkM_thirty_one_m5_9 : checkFPMinusTree 5 4954196310386 4954196310387 31006790 10 9217 1024 = true := rfl
private theorem fpChkM_thirty_one_m5_10 : checkFPMinusTree 5 4954196310386 4954196310387 31006790 10 10241 1024 = true := rfl
private theorem fpChkM_thirty_one_m5_11 : checkFPMinusTree 5 4954196310386 4954196310387 31006790 10 11265 996 = true := rfl
private theorem fpChkM_thirty_one_m5_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 12260) :
    fpGapOkMinus 5 4954196310386 4954196310387 31006790 k := by
  refine fpMinus_step (by decide) fpChkM_thirty_one_m5_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_thirty_one_m5_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_thirty_one_m5_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_thirty_one_m5_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpMinus_step (by decide) fpChkM_thirty_one_m5_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpMinus_step (by decide) fpChkM_thirty_one_m5_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpMinus_step (by decide) fpChkM_thirty_one_m5_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpMinus_step (by decide) fpChkM_thirty_one_m5_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpMinus_step (by decide) fpChkM_thirty_one_m5_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpMinus_step (by decide) fpChkM_thirty_one_m5_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpMinus_step (by decide) fpChkM_thirty_one_m5_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  exact checkFPMinusTree_mem_local 10 11265 996 k11 (by decide) fpChkM_thirty_one_m5_11 hlo11 (Nat.lt_of_le_of_lt hhi11 (by decide))

private theorem oddChkM_thirty_one_m5_0 : checkOddTreeFuel 31 false false 5 26 9 1 512 = true := rfl
private theorem oddChkM_thirty_one_m5_1 : checkOddTreeFuel 31 false false 5 26 9 1025 512 = true := rfl
private theorem oddChkM_thirty_one_m5_2 : checkOddTreeFuel 31 false false 5 26 9 2049 512 = true := rfl
private theorem oddChkM_thirty_one_m5_3 : checkOddTreeFuel 31 false false 5 26 9 3073 512 = true := rfl
private theorem oddChkM_thirty_one_m5_4 : checkOddTreeFuel 31 false false 5 26 9 4097 512 = true := rfl
private theorem oddChkM_thirty_one_m5_5 : checkOddTreeFuel 31 false false 5 26 9 5121 512 = true := rfl
private theorem oddChkM_thirty_one_m5_6 : checkOddTreeFuel 31 false false 5 26 9 6145 512 = true := rfl
private theorem oddChkM_thirty_one_m5_7 : checkOddTreeFuel 31 false false 5 26 9 7169 427 = true := rfl
private theorem oddChkM_thirty_one_m5_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 8023) :
    syrFuelUnif 31 false x 26 x (5 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkM_thirty_one_m5_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkM_thirty_one_m5_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkM_thirty_one_m5_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkM_thirty_one_m5_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkM_thirty_one_m5_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkM_thirty_one_m5_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChkM_thirty_one_m5_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  exact checkOddTreeFuel_mem 9 7169 427 x7 (by decide) oddChkM_thirty_one_m5_7 (by decide) hx7 hs7 hlo7 (lt_of_lt_of_le hhi7 (by decide))

/-- **`31x - 1, m = 5`: EMPTY (`False`)** -/
theorem thirty_one_minus_m5_empty (C : AxbMCycle 31 (-1) 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirty_one_m5_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_thirty_one_m5_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 31006790) (Tcert := 8023) (by decide) (by decide) C i₀ hmin
    fp_ratio_31 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_thirty_one_m5_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem thirty_three_m5_D :
    ∑ j ∈ Finset.range 5, (((3496507561466480235457188814887655004469197415 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((80735 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_thirty_three_m5 :
    checkFareyChain 5 80735 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3496507561466480235457188814887655004469197406 3496507561466480235457188814887655004469197415 (2 ^ 58 - 1) 13119
      [(80332, 2370534228347653039, 469934381068769033, 49348595588993185, 9782858837221336, 398, 398),
       (16955, 140330, 27819, 398719, 79042, 84, 84),
       (13120, 22271, 4415, 73517, 14574, 65, 65)] = true := rfl

private theorem thirty_three_m5_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 33 b 5) (i₀ : Fin 5) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 13119 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log33_45
    (by simp only [show (5 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact thirty_three_m5_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 33) (m := 5) (Dnum := 80735) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log33_45 hD_bound
    [(80332, 2370534228347653039, 469934381068769033, 49348595588993185, 9782858837221336, 398, 398),
       (16955, 140330, 27819, 398719, 79042, 84, 84),
       (13120, 22271, 4415, 73517, 14574, 65, 65)] (2 ^ 58 - 1) 13119 fareyChk_thirty_three_m5 (by omega)

private theorem fpChkP_thirty_three_m5_0 : checkFPPlusTree 5 5044394119358 5044394119359 141431919 10 1 1024 = true := rfl
private theorem fpChkP_thirty_three_m5_1 : checkFPPlusTree 5 5044394119358 5044394119359 141431919 10 1025 1024 = true := rfl
private theorem fpChkP_thirty_three_m5_2 : checkFPPlusTree 5 5044394119358 5044394119359 141431919 10 2049 1024 = true := rfl
private theorem fpChkP_thirty_three_m5_3 : checkFPPlusTree 5 5044394119358 5044394119359 141431919 10 3073 1024 = true := rfl
private theorem fpChkP_thirty_three_m5_4 : checkFPPlusTree 5 5044394119358 5044394119359 141431919 10 4097 1024 = true := rfl
private theorem fpChkP_thirty_three_m5_5 : checkFPPlusTree 5 5044394119358 5044394119359 141431919 10 5121 1024 = true := rfl
private theorem fpChkP_thirty_three_m5_6 : checkFPPlusTree 5 5044394119358 5044394119359 141431919 10 6145 1024 = true := rfl
private theorem fpChkP_thirty_three_m5_7 : checkFPPlusTree 5 5044394119358 5044394119359 141431919 10 7169 1024 = true := rfl
private theorem fpChkP_thirty_three_m5_8 : checkFPPlusTree 5 5044394119358 5044394119359 141431919 10 8193 1024 = true := rfl
private theorem fpChkP_thirty_three_m5_9 : checkFPPlusTree 5 5044394119358 5044394119359 141431919 10 9217 1024 = true := rfl
private theorem fpChkP_thirty_three_m5_10 : checkFPPlusTree 5 5044394119358 5044394119359 141431919 10 10241 1024 = true := rfl
private theorem fpChkP_thirty_three_m5_11 : checkFPPlusTree 5 5044394119358 5044394119359 141431919 10 11265 1024 = true := rfl
private theorem fpChkP_thirty_three_m5_12 : checkFPPlusTree 5 5044394119358 5044394119359 141431919 10 12289 831 = true := rfl
private theorem fpChkP_thirty_three_m5_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 13119) :
    fpGapOkPlus 5 5044394119358 5044394119359 141431919 k := by
  refine fpPlus_step (by decide) fpChkP_thirty_three_m5_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_thirty_three_m5_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_thirty_three_m5_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_thirty_three_m5_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_thirty_three_m5_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_thirty_three_m5_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_thirty_three_m5_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_thirty_three_m5_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpPlus_step (by decide) fpChkP_thirty_three_m5_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpPlus_step (by decide) fpChkP_thirty_three_m5_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpPlus_step (by decide) fpChkP_thirty_three_m5_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  refine fpPlus_step (by decide) fpChkP_thirty_three_m5_11 (fun k12 hlo12 hhi12 => ?_) k11 hlo11 hhi11
  exact checkFPPlusTree_mem_local 10 12289 831 k12 (by decide) fpChkP_thirty_three_m5_12 hlo12 (Nat.lt_of_le_of_lt hhi12 (by decide))

private theorem oddChkP_thirty_three_m5_0 : checkOddTreeFuel 33 true true 5 26 9 1 512 = true := rfl
private theorem oddChkP_thirty_three_m5_1 : checkOddTreeFuel 33 true true 5 26 9 1025 311 = true := rfl
private theorem oddChkP_thirty_three_m5_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 1646) :
    syrFuelUnif 33 true x 26 x (5 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirty_three_m5_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  exact checkOddTreeFuel_mem 9 1025 311 x1 (by decide) oddChkP_thirty_three_m5_1 (by decide) hx1 hs1 hlo1 (lt_of_lt_of_le hhi1 (by decide))

/-- **`33x + 1, m = 5`: EMPTY (`False`)** -/
theorem thirty_three_plus_m5_empty (C : AxbMCycle 33 1 5) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirty_three_m5_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_thirty_three_m5_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 141431919) (Tcert := 1646) (by decide) (by decide) C i₀ hmin
    fp_ratio_33 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_thirty_three_m5_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_thirty_three_m5_0 : checkFPMinusTree 5 5044394119358 5044394119359 36965570 10 1 1024 = true := rfl
private theorem fpChkM_thirty_three_m5_1 : checkFPMinusTree 5 5044394119358 5044394119359 36965570 10 1025 1024 = true := rfl
private theorem fpChkM_thirty_three_m5_2 : checkFPMinusTree 5 5044394119358 5044394119359 36965570 10 2049 1024 = true := rfl
private theorem fpChkM_thirty_three_m5_3 : checkFPMinusTree 5 5044394119358 5044394119359 36965570 10 3073 1024 = true := rfl
private theorem fpChkM_thirty_three_m5_4 : checkFPMinusTree 5 5044394119358 5044394119359 36965570 10 4097 1024 = true := rfl
private theorem fpChkM_thirty_three_m5_5 : checkFPMinusTree 5 5044394119358 5044394119359 36965570 10 5121 1024 = true := rfl
private theorem fpChkM_thirty_three_m5_6 : checkFPMinusTree 5 5044394119358 5044394119359 36965570 10 6145 1024 = true := rfl
private theorem fpChkM_thirty_three_m5_7 : checkFPMinusTree 5 5044394119358 5044394119359 36965570 10 7169 1024 = true := rfl
private theorem fpChkM_thirty_three_m5_8 : checkFPMinusTree 5 5044394119358 5044394119359 36965570 10 8193 1024 = true := rfl
private theorem fpChkM_thirty_three_m5_9 : checkFPMinusTree 5 5044394119358 5044394119359 36965570 10 9217 1024 = true := rfl
private theorem fpChkM_thirty_three_m5_10 : checkFPMinusTree 5 5044394119358 5044394119359 36965570 10 10241 1024 = true := rfl
private theorem fpChkM_thirty_three_m5_11 : checkFPMinusTree 5 5044394119358 5044394119359 36965570 10 11265 1024 = true := rfl
private theorem fpChkM_thirty_three_m5_12 : checkFPMinusTree 5 5044394119358 5044394119359 36965570 10 12289 831 = true := rfl
private theorem fpChkM_thirty_three_m5_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 13119) :
    fpGapOkMinus 5 5044394119358 5044394119359 36965570 k := by
  refine fpMinus_step (by decide) fpChkM_thirty_three_m5_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_thirty_three_m5_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_thirty_three_m5_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_thirty_three_m5_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpMinus_step (by decide) fpChkM_thirty_three_m5_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpMinus_step (by decide) fpChkM_thirty_three_m5_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpMinus_step (by decide) fpChkM_thirty_three_m5_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpMinus_step (by decide) fpChkM_thirty_three_m5_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpMinus_step (by decide) fpChkM_thirty_three_m5_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpMinus_step (by decide) fpChkM_thirty_three_m5_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpMinus_step (by decide) fpChkM_thirty_three_m5_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  refine fpMinus_step (by decide) fpChkM_thirty_three_m5_11 (fun k12 hlo12 hhi12 => ?_) k11 hlo11 hhi11
  exact checkFPMinusTree_mem_local 10 12289 831 k12 (by decide) fpChkM_thirty_three_m5_12 hlo12 (Nat.lt_of_le_of_lt hhi12 (by decide))

private theorem oddChkM_thirty_three_m5_0 : checkOddTreeFuel 33 false true 5 24 9 3 512 = true := rfl
private theorem oddChkM_thirty_three_m5_1 : checkOddTreeFuel 33 false true 5 24 9 1027 512 = true := rfl
private theorem oddChkM_thirty_three_m5_2 : checkOddTreeFuel 33 false true 5 24 9 2051 512 = true := rfl
private theorem oddChkM_thirty_three_m5_3 : checkOddTreeFuel 33 false true 5 24 9 3075 512 = true := rfl
private theorem oddChkM_thirty_three_m5_4 : checkOddTreeFuel 33 false true 5 24 9 4099 512 = true := rfl
private theorem oddChkM_thirty_three_m5_5 : checkOddTreeFuel 33 false true 5 24 9 5123 512 = true := rfl
private theorem oddChkM_thirty_three_m5_6 : checkOddTreeFuel 33 false true 5 24 7 6147 74 = true := rfl
private theorem oddChkM_thirty_three_m5_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 3 ≤ x) (hhi : x < 6295) :
    syrFuelUnif 33 false x 24 x (5 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkM_thirty_three_m5_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkM_thirty_three_m5_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkM_thirty_three_m5_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkM_thirty_three_m5_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkM_thirty_three_m5_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkM_thirty_three_m5_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  exact checkOddTreeFuel_mem 7 6147 74 x6 (by decide) oddChkM_thirty_three_m5_6 (by decide) hx6 hs6 hlo6 (lt_of_lt_of_le hhi6 (by decide))

/-- **`33x - 1, m = 5`: ONLY `5×{1}`** -/
theorem thirty_three_minus_m5_only_one (C : AxbMCycle 33 (-1) 5) : (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirty_three_m5_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_thirty_three_m5_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 36965570) (Tcert := 6295) (by decide) (by decide) C i₀ hmin
    fp_ratio_33 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
    exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
      (oddChkM_thirty_three_m5_range (C.t i₀) (C.ht_odd i₀) hndvd hge3 ht_lt)
  have hall := one_valley_propagates_all_one_minus (s := 5) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

private theorem thirty_five_m4_D :
    ∑ j ∈ Finset.range 4, (((3555348061489413679706112076669367369162686089 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((16739 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_thirty_five_m4 :
    checkFareyChain 4 16739 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3555348061489413679706112076669367369162686073 3555348061489413679706112076669367369162686089 (2 ^ 58 - 1) 2259
      [(16070, 1624401043172489876, 316691638540154771, 1540809167722051, 300394648264070, 384, 384),
       (3348, 50149, 9777, 67963, 13250, 73, 80),
       (2511, 14521, 2831, 3293, 642, 60, 49),
       (2260, 11228, 2189, 3293, 642, 54, 50)] = true := rfl

private theorem thirty_five_m4_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 35 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2259 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log35_45
    (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact thirty_five_m4_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 35) (m := 4) (Dnum := 16739) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log35_45 hD_bound
    [(16070, 1624401043172489876, 316691638540154771, 1540809167722051, 300394648264070, 384, 384),
       (3348, 50149, 9777, 67963, 13250, 73, 80),
       (2511, 14521, 2831, 3293, 642, 60, 49),
       (2260, 11228, 2189, 3293, 642, 54, 50)] (2 ^ 58 - 1) 2259 fareyChk_thirty_five_m4 (by omega)

private theorem fpChkP_thirty_five_m4_0 : checkFPPlusTree 4 5129283016944 5129283016945 303121310 10 1 1024 = true := rfl
private theorem fpChkP_thirty_five_m4_1 : checkFPPlusTree 4 5129283016944 5129283016945 303121310 10 1025 1024 = true := rfl
private theorem fpChkP_thirty_five_m4_2 : checkFPPlusTree 4 5129283016944 5129283016945 303121310 8 2049 211 = true := rfl
private theorem fpChkP_thirty_five_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2259) :
    fpGapOkPlus 4 5129283016944 5129283016945 303121310 k := by
  refine fpPlus_step (by decide) fpChkP_thirty_five_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_thirty_five_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  exact checkFPPlusTree_mem_local 8 2049 211 k2 (by decide) fpChkP_thirty_five_m4_2 hlo2 (Nat.lt_of_le_of_lt hhi2 (by decide))

private theorem oddChkP_thirty_five_m4_0 : checkOddTreeFuel 35 true false 4 18 9 1 288 = true := rfl
private theorem oddChkP_thirty_five_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 577) :
    syrFuelUnif 35 true x 18 x (4 - 1) = true := by
  exact checkOddTreeFuel_mem 9 1 288 x (by decide) oddChkP_thirty_five_m4_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`35x + 1, m = 4`: EMPTY (`False`)** -/
theorem thirty_five_plus_m4_empty (C : AxbMCycle 35 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirty_five_m4_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_thirty_five_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 303121310) (Tcert := 577) (by decide) (by decide) C i₀ hmin
    fp_ratio_35 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_thirty_five_m4_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_thirty_five_m4_0 : checkFPMinusTree 4 5129283016944 5129283016945 524090416 10 1 1024 = true := rfl
private theorem fpChkM_thirty_five_m4_1 : checkFPMinusTree 4 5129283016944 5129283016945 524090416 10 1025 1024 = true := rfl
private theorem fpChkM_thirty_five_m4_2 : checkFPMinusTree 4 5129283016944 5129283016945 524090416 8 2049 211 = true := rfl
private theorem fpChkM_thirty_five_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2259) :
    fpGapOkMinus 4 5129283016944 5129283016945 524090416 k := by
  refine fpMinus_step (by decide) fpChkM_thirty_five_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_thirty_five_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  exact checkFPMinusTree_mem_local 8 2049 211 k2 (by decide) fpChkM_thirty_five_m4_2 hlo2 (Nat.lt_of_le_of_lt hhi2 (by decide))

private theorem oddChkM_thirty_five_m4_0 : checkOddTreeFuel 35 false false 4 22 8 1 167 = true := rfl
private theorem oddChkM_thirty_five_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 334) :
    syrFuelUnif 35 false x 22 x (4 - 1) = true := by
  exact checkOddTreeFuel_mem 8 1 167 x (by decide) oddChkM_thirty_five_m4_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`35x - 1, m = 4`: EMPTY (`False`)** -/
theorem thirty_five_minus_m4_empty (C : AxbMCycle 35 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirty_five_m4_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_thirty_five_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 524090416) (Tcert := 334) (by decide) (by decide) C i₀ hmin
    fp_ratio_35 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_thirty_five_m4_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem thirty_seven_m4_D :
    ∑ j ∈ Finset.range 4, (((3610917912644224444368095671031447163900077591 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((17473 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_thirty_seven_m4 :
    checkFareyChain 4 17473 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3610917912644224444368095671031447163900077582 3610917912644224444368095671031447163900077591 (2 ^ 58 - 1) 2446
      [(17998, 156786811892276937, 30096595724750804, 2322143410365848708, 445755676725496663, 412, 411),
       (3626, 28876, 5543, 81007, 15550, 83, 69),
       (2534, 5621, 1079, 17634, 3385, 55, 58),
       (2447, 5621, 1079, 12013, 2306, 56, 54)] = true := rfl

private theorem thirty_seven_m4_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 37 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2446 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log37_45
    (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact thirty_seven_m4_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 37) (m := 4) (Dnum := 17473) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log37_45 hD_bound
    [(17998, 156786811892276937, 30096595724750804, 2322143410365848708, 445755676725496663, 412, 411),
       (3626, 28876, 5543, 81007, 15550, 83, 69),
       (2534, 5621, 1079, 17634, 3385, 55, 58),
       (2447, 5621, 1079, 12013, 2306, 56, 54)] (2 ^ 58 - 1) 2446 fareyChk_thirty_seven_m4 (by omega)

private theorem fpChkP_thirty_seven_m4_0 : checkFPPlusTree 4 5209453365628 5209453365629 538859526 10 1 1024 = true := rfl
private theorem fpChkP_thirty_seven_m4_1 : checkFPPlusTree 4 5209453365628 5209453365629 538859526 10 1025 1024 = true := rfl
private theorem fpChkP_thirty_seven_m4_2 : checkFPPlusTree 4 5209453365628 5209453365629 538859526 9 2049 398 = true := rfl
private theorem fpChkP_thirty_seven_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2446) :
    fpGapOkPlus 4 5209453365628 5209453365629 538859526 k := by
  refine fpPlus_step (by decide) fpChkP_thirty_seven_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_thirty_seven_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  exact checkFPPlusTree_mem_local 9 2049 398 k2 (by decide) fpChkP_thirty_seven_m4_2 hlo2 (Nat.lt_of_le_of_lt hhi2 (by decide))

private theorem oddChkP_thirty_seven_m4_0 : checkOddTreeFuel 37 true false 4 20 8 1 153 = true := rfl
private theorem oddChkP_thirty_seven_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 306) :
    syrFuelUnif 37 true x 20 x (4 - 1) = true := by
  exact checkOddTreeFuel_mem 8 1 153 x (by decide) oddChkP_thirty_seven_m4_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`37x + 1, m = 4`: EMPTY (`False`)** -/
theorem thirty_seven_plus_m4_empty (C : AxbMCycle 37 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirty_seven_m4_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_thirty_seven_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 538859526) (Tcert := 306) (by decide) (by decide) C i₀ hmin
    fp_ratio_37 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_thirty_seven_m4_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_thirty_seven_m4_0 : checkFPMinusTree 4 5209453365628 5209453365629 181512612 10 1 1024 = true := rfl
private theorem fpChkM_thirty_seven_m4_1 : checkFPMinusTree 4 5209453365628 5209453365629 181512612 10 1025 1024 = true := rfl
private theorem fpChkM_thirty_seven_m4_2 : checkFPMinusTree 4 5209453365628 5209453365629 181512612 9 2049 398 = true := rfl
private theorem fpChkM_thirty_seven_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2446) :
    fpGapOkMinus 4 5209453365628 5209453365629 181512612 k := by
  refine fpMinus_step (by decide) fpChkM_thirty_seven_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_thirty_seven_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  exact checkFPMinusTree_mem_local 9 2049 398 k2 (by decide) fpChkM_thirty_seven_m4_2 hlo2 (Nat.lt_of_le_of_lt hhi2 (by decide))

private theorem oddChkM_thirty_seven_m4_0 : checkOddTreeFuel 37 false false 4 22 9 1 454 = true := rfl
private theorem oddChkM_thirty_seven_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 909) :
    syrFuelUnif 37 false x 22 x (4 - 1) = true := by
  exact checkOddTreeFuel_mem 9 1 454 x (by decide) oddChkM_thirty_seven_m4_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`37x - 1, m = 4`: EMPTY (`False`)** -/
theorem thirty_seven_minus_m4_empty (C : AxbMCycle 37 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirty_seven_m4_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_thirty_seven_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 181512612) (Tcert := 909) (by decide) (by decide) C i₀ hmin
    fp_ratio_37 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_thirty_seven_m4_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem thirty_nine_m4_D :
    ∑ j ∈ Finset.range 4, (((3663561646129646427448732678487844309452758506 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((18188 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_thirty_nine_m4 :
    checkFareyChain 4 18188 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3663561646129646427448732678487844309452758498 3663561646129646427448732678487844309452758506 (2 ^ 58 - 1) 2864
      [(19007, 971242214472588677, 183759376156174773, 578406083583303613, 109434638960705824, 418, 411),
       (3638, 96781, 18311, 55650, 10529, 80, 76),
       (2865, 12093, 2288, 14519, 2747, 57, 63)] = true := rfl

private theorem thirty_nine_m4_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 39 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2864 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log39_45
    (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact thirty_nine_m4_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 39) (m := 4) (Dnum := 18188) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log39_45 hD_bound
    [(19007, 971242214472588677, 183759376156174773, 578406083583303613, 109434638960705824, 418, 411),
       (3638, 96781, 18311, 55650, 10529, 80, 76),
       (2865, 12093, 2288, 14519, 2747, 57, 63)] (2 ^ 58 - 1) 2864 fareyChk_thirty_nine_m4 (by omega)

private theorem fpChkP_thirty_nine_m4_0 : checkFPPlusTree 4 5285402218862 5285402218863 104783339 10 1 1024 = true := rfl
private theorem fpChkP_thirty_nine_m4_1 : checkFPPlusTree 4 5285402218862 5285402218863 104783339 10 1025 1024 = true := rfl
private theorem fpChkP_thirty_nine_m4_2 : checkFPPlusTree 4 5285402218862 5285402218863 104783339 10 2049 816 = true := rfl
private theorem fpChkP_thirty_nine_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2864) :
    fpGapOkPlus 4 5285402218862 5285402218863 104783339 k := by
  refine fpPlus_step (by decide) fpChkP_thirty_nine_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_thirty_nine_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  exact checkFPPlusTree_mem_local 10 2049 816 k2 (by decide) fpChkP_thirty_nine_m4_2 hlo2 (Nat.lt_of_le_of_lt hhi2 (by decide))

private theorem oddChkP_thirty_nine_m4_0 : checkOddTreeFuel 39 true true 4 19 9 1 512 = true := rfl
private theorem oddChkP_thirty_nine_m4_1 : checkOddTreeFuel 39 true true 4 19 8 1025 232 = true := rfl
private theorem oddChkP_thirty_nine_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 1489) :
    syrFuelUnif 39 true x 19 x (4 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirty_nine_m4_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  exact checkOddTreeFuel_mem 8 1025 232 x1 (by decide) oddChkP_thirty_nine_m4_1 (by decide) hx1 hs1 hlo1 (lt_of_lt_of_le hhi1 (by decide))

/-- **`39x + 1, m = 4`: EMPTY (`False`)** -/
theorem thirty_nine_plus_m4_empty (C : AxbMCycle 39 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirty_nine_m4_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_thirty_nine_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 104783339) (Tcert := 1489) (by decide) (by decide) C i₀ hmin
    fp_ratio_39 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_thirty_nine_m4_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_thirty_nine_m4_0 : checkFPMinusTree 4 5285402218862 5285402218863 276756256 10 1 1024 = true := rfl
private theorem fpChkM_thirty_nine_m4_1 : checkFPMinusTree 4 5285402218862 5285402218863 276756256 10 1025 1024 = true := rfl
private theorem fpChkM_thirty_nine_m4_2 : checkFPMinusTree 4 5285402218862 5285402218863 276756256 10 2049 816 = true := rfl
private theorem fpChkM_thirty_nine_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2864) :
    fpGapOkMinus 4 5285402218862 5285402218863 276756256 k := by
  refine fpMinus_step (by decide) fpChkM_thirty_nine_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_thirty_nine_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  exact checkFPMinusTree_mem_local 10 2049 816 k2 (by decide) fpChkM_thirty_nine_m4_2 hlo2 (Nat.lt_of_le_of_lt hhi2 (by decide))

private theorem oddChkM_thirty_nine_m4_0 : checkOddTreeFuel 39 false true 4 23 9 1 282 = true := rfl
private theorem oddChkM_thirty_nine_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 564) :
    syrFuelUnif 39 false x 23 x (4 - 1) = true := by
  exact checkOddTreeFuel_mem 9 1 282 x (by decide) oddChkM_thirty_nine_m4_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`39x - 1, m = 4`: EMPTY (`False`)** -/
theorem thirty_nine_minus_m4_empty (C : AxbMCycle 39 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirty_nine_m4_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_thirty_nine_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 276756256) (Tcert := 564) (by decide) (by decide) C i₀ hmin
    fp_ratio_39 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_thirty_nine_m4_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem forty_one_m4_D :
    ∑ j ∈ Finset.range 4, (((3713572066704307803866763373037407588376410474 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((18885 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_forty_one_m4 :
    checkFareyChain 4 18885 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3713572066704307803866763373037407588376410462 3713572066704307803866763373037407588376410474 (2 ^ 58 - 1) 4296
      [(19594, 467770582999633647, 87310507223527913, 1523335756024856207, 284334291988538170, 415, 415),
       (4297, 3924589, 732534, 17771, 3317, 91, 91)] = true := rfl

private theorem forty_one_m4_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 41 b 4) (i₀ : Fin 4) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 4296 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log41_45
    (by simp only [show (4 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact forty_one_m4_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 41) (m := 4) (Dnum := 18885) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log41_45 hD_bound
    [(19594, 467770582999633647, 87310507223527913, 1523335756024856207, 284334291988538170, 415, 415),
       (4297, 3924589, 732534, 17771, 3317, 91, 91)] (2 ^ 58 - 1) 4296 fareyChk_forty_one_m4 (by omega)

private theorem fpChkP_forty_one_m4_0 : checkFPPlusTree 4 5357552004618 5357552004619 678777 10 1 1024 = true := rfl
private theorem fpChkP_forty_one_m4_1 : checkFPPlusTree 4 5357552004618 5357552004619 678777 10 1025 1024 = true := rfl
private theorem fpChkP_forty_one_m4_2 : checkFPPlusTree 4 5357552004618 5357552004619 678777 10 2049 1024 = true := rfl
private theorem fpChkP_forty_one_m4_3 : checkFPPlusTree 4 5357552004618 5357552004619 678777 10 3073 1024 = true := rfl
private theorem fpChkP_forty_one_m4_4 : checkFPPlusTree 4 5357552004618 5357552004619 678777 8 4097 200 = true := rfl
private theorem fpChkP_forty_one_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4296) :
    fpGapOkPlus 4 5357552004618 5357552004619 678777 k := by
  refine fpPlus_step (by decide) fpChkP_forty_one_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_forty_one_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_forty_one_m4_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_forty_one_m4_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  exact checkFPPlusTree_mem_local 8 4097 200 k4 (by decide) fpChkP_forty_one_m4_4 hlo4 (Nat.lt_of_le_of_lt hhi4 (by decide))

private theorem oddChkP_forty_one_m4_0 : checkOddTreeFuel 41 true false 4 31 9 1 512 = true := rfl
private theorem oddChkP_forty_one_m4_1 : checkOddTreeFuel 41 true false 4 31 9 1025 512 = true := rfl
private theorem oddChkP_forty_one_m4_2 : checkOddTreeFuel 41 true false 4 31 9 2049 512 = true := rfl
private theorem oddChkP_forty_one_m4_3 : checkOddTreeFuel 41 true false 4 31 9 3073 512 = true := rfl
private theorem oddChkP_forty_one_m4_4 : checkOddTreeFuel 41 true false 4 31 9 4097 512 = true := rfl
private theorem oddChkP_forty_one_m4_5 : checkOddTreeFuel 41 true false 4 31 9 5121 512 = true := rfl
private theorem oddChkP_forty_one_m4_6 : checkOddTreeFuel 41 true false 4 31 9 6145 512 = true := rfl
private theorem oddChkP_forty_one_m4_7 : checkOddTreeFuel 41 true false 4 31 9 7169 512 = true := rfl
private theorem oddChkP_forty_one_m4_8 : checkOddTreeFuel 41 true false 4 31 9 8193 512 = true := rfl
private theorem oddChkP_forty_one_m4_9 : checkOddTreeFuel 41 true false 4 31 9 9217 512 = true := rfl
private theorem oddChkP_forty_one_m4_10 : checkOddTreeFuel 41 true false 4 31 9 10241 512 = true := rfl
private theorem oddChkP_forty_one_m4_11 : checkOddTreeFuel 41 true false 4 31 9 11265 512 = true := rfl
private theorem oddChkP_forty_one_m4_12 : checkOddTreeFuel 41 true false 4 31 9 12289 512 = true := rfl
private theorem oddChkP_forty_one_m4_13 : checkOddTreeFuel 41 true false 4 31 9 13313 512 = true := rfl
private theorem oddChkP_forty_one_m4_14 : checkOddTreeFuel 41 true false 4 31 9 14337 512 = true := rfl
private theorem oddChkP_forty_one_m4_15 : checkOddTreeFuel 41 true false 4 31 9 15361 512 = true := rfl
private theorem oddChkP_forty_one_m4_16 : checkOddTreeFuel 41 true false 4 31 9 16385 512 = true := rfl
private theorem oddChkP_forty_one_m4_17 : checkOddTreeFuel 41 true false 4 31 9 17409 512 = true := rfl
private theorem oddChkP_forty_one_m4_18 : checkOddTreeFuel 41 true false 4 31 9 18433 512 = true := rfl
private theorem oddChkP_forty_one_m4_19 : checkOddTreeFuel 41 true false 4 31 9 19457 512 = true := rfl
private theorem oddChkP_forty_one_m4_20 : checkOddTreeFuel 41 true false 4 31 9 20481 512 = true := rfl
private theorem oddChkP_forty_one_m4_21 : checkOddTreeFuel 41 true false 4 31 9 21505 512 = true := rfl
private theorem oddChkP_forty_one_m4_22 : checkOddTreeFuel 41 true false 4 31 9 22529 512 = true := rfl
private theorem oddChkP_forty_one_m4_23 : checkOddTreeFuel 41 true false 4 31 9 23553 512 = true := rfl
private theorem oddChkP_forty_one_m4_24 : checkOddTreeFuel 41 true false 4 31 9 24577 512 = true := rfl
private theorem oddChkP_forty_one_m4_25 : checkOddTreeFuel 41 true false 4 31 9 25601 512 = true := rfl
private theorem oddChkP_forty_one_m4_26 : checkOddTreeFuel 41 true false 4 31 9 26625 512 = true := rfl
private theorem oddChkP_forty_one_m4_27 : checkOddTreeFuel 41 true false 4 31 9 27649 512 = true := rfl
private theorem oddChkP_forty_one_m4_28 : checkOddTreeFuel 41 true false 4 31 9 28673 512 = true := rfl
private theorem oddChkP_forty_one_m4_29 : checkOddTreeFuel 41 true false 4 31 9 29697 512 = true := rfl
private theorem oddChkP_forty_one_m4_30 : checkOddTreeFuel 41 true false 4 31 9 30721 512 = true := rfl
private theorem oddChkP_forty_one_m4_31 : checkOddTreeFuel 41 true false 4 31 9 31745 512 = true := rfl
private theorem oddChkP_forty_one_m4_32 : checkOddTreeFuel 41 true false 4 31 9 32769 512 = true := rfl
private theorem oddChkP_forty_one_m4_33 : checkOddTreeFuel 41 true false 4 31 9 33793 512 = true := rfl
private theorem oddChkP_forty_one_m4_34 : checkOddTreeFuel 41 true false 4 31 9 34817 512 = true := rfl
private theorem oddChkP_forty_one_m4_35 : checkOddTreeFuel 41 true false 4 31 9 35841 512 = true := rfl
private theorem oddChkP_forty_one_m4_36 : checkOddTreeFuel 41 true false 4 31 9 36865 512 = true := rfl
private theorem oddChkP_forty_one_m4_37 : checkOddTreeFuel 41 true false 4 31 9 37889 512 = true := rfl
private theorem oddChkP_forty_one_m4_38 : checkOddTreeFuel 41 true false 4 31 9 38913 512 = true := rfl
private theorem oddChkP_forty_one_m4_39 : checkOddTreeFuel 41 true false 4 31 9 39937 512 = true := rfl
private theorem oddChkP_forty_one_m4_40 : checkOddTreeFuel 41 true false 4 31 9 40961 512 = true := rfl
private theorem oddChkP_forty_one_m4_41 : checkOddTreeFuel 41 true false 4 31 9 41985 512 = true := rfl
private theorem oddChkP_forty_one_m4_42 : checkOddTreeFuel 41 true false 4 31 9 43009 512 = true := rfl
private theorem oddChkP_forty_one_m4_43 : checkOddTreeFuel 41 true false 4 31 9 44033 512 = true := rfl
private theorem oddChkP_forty_one_m4_44 : checkOddTreeFuel 41 true false 4 31 9 45057 512 = true := rfl
private theorem oddChkP_forty_one_m4_45 : checkOddTreeFuel 41 true false 4 31 9 46081 512 = true := rfl
private theorem oddChkP_forty_one_m4_46 : checkOddTreeFuel 41 true false 4 31 9 47105 512 = true := rfl
private theorem oddChkP_forty_one_m4_47 : checkOddTreeFuel 41 true false 4 31 9 48129 512 = true := rfl
private theorem oddChkP_forty_one_m4_48 : checkOddTreeFuel 41 true false 4 31 9 49153 512 = true := rfl
private theorem oddChkP_forty_one_m4_49 : checkOddTreeFuel 41 true false 4 31 9 50177 512 = true := rfl
private theorem oddChkP_forty_one_m4_50 : checkOddTreeFuel 41 true false 4 31 9 51201 512 = true := rfl
private theorem oddChkP_forty_one_m4_51 : checkOddTreeFuel 41 true false 4 31 9 52225 512 = true := rfl
private theorem oddChkP_forty_one_m4_52 : checkOddTreeFuel 41 true false 4 31 9 53249 512 = true := rfl
private theorem oddChkP_forty_one_m4_53 : checkOddTreeFuel 41 true false 4 31 9 54273 512 = true := rfl
private theorem oddChkP_forty_one_m4_54 : checkOddTreeFuel 41 true false 4 31 9 55297 512 = true := rfl
private theorem oddChkP_forty_one_m4_55 : checkOddTreeFuel 41 true false 4 31 9 56321 512 = true := rfl
private theorem oddChkP_forty_one_m4_56 : checkOddTreeFuel 41 true false 4 31 9 57345 512 = true := rfl
private theorem oddChkP_forty_one_m4_57 : checkOddTreeFuel 41 true false 4 31 9 58369 512 = true := rfl
private theorem oddChkP_forty_one_m4_58 : checkOddTreeFuel 41 true false 4 31 9 59393 512 = true := rfl
private theorem oddChkP_forty_one_m4_59 : checkOddTreeFuel 41 true false 4 31 9 60417 512 = true := rfl
private theorem oddChkP_forty_one_m4_60 : checkOddTreeFuel 41 true false 4 31 9 61441 512 = true := rfl
private theorem oddChkP_forty_one_m4_61 : checkOddTreeFuel 41 true false 4 31 9 62465 512 = true := rfl
private theorem oddChkP_forty_one_m4_62 : checkOddTreeFuel 41 true false 4 31 9 63489 512 = true := rfl
private theorem oddChkP_forty_one_m4_63 : checkOddTreeFuel 41 true false 4 31 9 64513 512 = true := rfl
private theorem oddChkP_forty_one_m4_64 : checkOddTreeFuel 41 true false 4 31 9 65537 512 = true := rfl
private theorem oddChkP_forty_one_m4_65 : checkOddTreeFuel 41 true false 4 31 9 66561 512 = true := rfl
private theorem oddChkP_forty_one_m4_66 : checkOddTreeFuel 41 true false 4 31 9 67585 512 = true := rfl
private theorem oddChkP_forty_one_m4_67 : checkOddTreeFuel 41 true false 4 31 9 68609 512 = true := rfl
private theorem oddChkP_forty_one_m4_68 : checkOddTreeFuel 41 true false 4 31 9 69633 512 = true := rfl
private theorem oddChkP_forty_one_m4_69 : checkOddTreeFuel 41 true false 4 31 9 70657 512 = true := rfl
private theorem oddChkP_forty_one_m4_70 : checkOddTreeFuel 41 true false 4 31 9 71681 512 = true := rfl
private theorem oddChkP_forty_one_m4_71 : checkOddTreeFuel 41 true false 4 31 9 72705 512 = true := rfl
private theorem oddChkP_forty_one_m4_72 : checkOddTreeFuel 41 true false 4 31 9 73729 512 = true := rfl
private theorem oddChkP_forty_one_m4_73 : checkOddTreeFuel 41 true false 4 31 9 74753 512 = true := rfl
private theorem oddChkP_forty_one_m4_74 : checkOddTreeFuel 41 true false 4 31 9 75777 512 = true := rfl
private theorem oddChkP_forty_one_m4_75 : checkOddTreeFuel 41 true false 4 31 9 76801 512 = true := rfl
private theorem oddChkP_forty_one_m4_76 : checkOddTreeFuel 41 true false 4 31 9 77825 512 = true := rfl
private theorem oddChkP_forty_one_m4_77 : checkOddTreeFuel 41 true false 4 31 9 78849 512 = true := rfl
private theorem oddChkP_forty_one_m4_78 : checkOddTreeFuel 41 true false 4 31 9 79873 512 = true := rfl
private theorem oddChkP_forty_one_m4_79 : checkOddTreeFuel 41 true false 4 31 9 80897 512 = true := rfl
private theorem oddChkP_forty_one_m4_80 : checkOddTreeFuel 41 true false 4 31 9 81921 512 = true := rfl
private theorem oddChkP_forty_one_m4_81 : checkOddTreeFuel 41 true false 4 31 9 82945 512 = true := rfl
private theorem oddChkP_forty_one_m4_82 : checkOddTreeFuel 41 true false 4 31 9 83969 512 = true := rfl
private theorem oddChkP_forty_one_m4_83 : checkOddTreeFuel 41 true false 4 31 9 84993 512 = true := rfl
private theorem oddChkP_forty_one_m4_84 : checkOddTreeFuel 41 true false 4 31 9 86017 512 = true := rfl
private theorem oddChkP_forty_one_m4_85 : checkOddTreeFuel 41 true false 4 31 9 87041 512 = true := rfl
private theorem oddChkP_forty_one_m4_86 : checkOddTreeFuel 41 true false 4 31 9 88065 512 = true := rfl
private theorem oddChkP_forty_one_m4_87 : checkOddTreeFuel 41 true false 4 31 9 89089 512 = true := rfl
private theorem oddChkP_forty_one_m4_88 : checkOddTreeFuel 41 true false 4 31 9 90113 512 = true := rfl
private theorem oddChkP_forty_one_m4_89 : checkOddTreeFuel 41 true false 4 31 9 91137 512 = true := rfl
private theorem oddChkP_forty_one_m4_90 : checkOddTreeFuel 41 true false 4 31 9 92161 512 = true := rfl
private theorem oddChkP_forty_one_m4_91 : checkOddTreeFuel 41 true false 4 31 9 93185 512 = true := rfl
private theorem oddChkP_forty_one_m4_92 : checkOddTreeFuel 41 true false 4 31 9 94209 512 = true := rfl
private theorem oddChkP_forty_one_m4_93 : checkOddTreeFuel 41 true false 4 31 9 95233 512 = true := rfl
private theorem oddChkP_forty_one_m4_94 : checkOddTreeFuel 41 true false 4 31 9 96257 512 = true := rfl
private theorem oddChkP_forty_one_m4_95 : checkOddTreeFuel 41 true false 4 31 9 97281 512 = true := rfl
private theorem oddChkP_forty_one_m4_96 : checkOddTreeFuel 41 true false 4 31 9 98305 512 = true := rfl
private theorem oddChkP_forty_one_m4_97 : checkOddTreeFuel 41 true false 4 31 9 99329 512 = true := rfl
private theorem oddChkP_forty_one_m4_98 : checkOddTreeFuel 41 true false 4 31 9 100353 512 = true := rfl
private theorem oddChkP_forty_one_m4_99 : checkOddTreeFuel 41 true false 4 31 9 101377 512 = true := rfl
private theorem oddChkP_forty_one_m4_100 : checkOddTreeFuel 41 true false 4 31 9 102401 512 = true := rfl
private theorem oddChkP_forty_one_m4_101 : checkOddTreeFuel 41 true false 4 31 9 103425 512 = true := rfl
private theorem oddChkP_forty_one_m4_102 : checkOddTreeFuel 41 true false 4 31 9 104449 512 = true := rfl
private theorem oddChkP_forty_one_m4_103 : checkOddTreeFuel 41 true false 4 31 9 105473 512 = true := rfl
private theorem oddChkP_forty_one_m4_104 : checkOddTreeFuel 41 true false 4 31 9 106497 512 = true := rfl
private theorem oddChkP_forty_one_m4_105 : checkOddTreeFuel 41 true false 4 31 9 107521 512 = true := rfl
private theorem oddChkP_forty_one_m4_106 : checkOddTreeFuel 41 true false 4 31 9 108545 512 = true := rfl
private theorem oddChkP_forty_one_m4_107 : checkOddTreeFuel 41 true false 4 31 9 109569 512 = true := rfl
private theorem oddChkP_forty_one_m4_108 : checkOddTreeFuel 41 true false 4 31 9 110593 512 = true := rfl
private theorem oddChkP_forty_one_m4_109 : checkOddTreeFuel 41 true false 4 31 9 111617 512 = true := rfl
private theorem oddChkP_forty_one_m4_110 : checkOddTreeFuel 41 true false 4 31 9 112641 512 = true := rfl
private theorem oddChkP_forty_one_m4_111 : checkOddTreeFuel 41 true false 4 31 9 113665 512 = true := rfl
private theorem oddChkP_forty_one_m4_112 : checkOddTreeFuel 41 true false 4 31 9 114689 512 = true := rfl
private theorem oddChkP_forty_one_m4_113 : checkOddTreeFuel 41 true false 4 31 9 115713 512 = true := rfl
private theorem oddChkP_forty_one_m4_114 : checkOddTreeFuel 41 true false 4 31 9 116737 512 = true := rfl
private theorem oddChkP_forty_one_m4_115 : checkOddTreeFuel 41 true false 4 31 9 117761 512 = true := rfl
private theorem oddChkP_forty_one_m4_116 : checkOddTreeFuel 41 true false 4 31 9 118785 512 = true := rfl
private theorem oddChkP_forty_one_m4_117 : checkOddTreeFuel 41 true false 4 31 9 119809 512 = true := rfl
private theorem oddChkP_forty_one_m4_118 : checkOddTreeFuel 41 true false 4 31 9 120833 512 = true := rfl
private theorem oddChkP_forty_one_m4_119 : checkOddTreeFuel 41 true false 4 31 9 121857 512 = true := rfl
private theorem oddChkP_forty_one_m4_120 : checkOddTreeFuel 41 true false 4 31 9 122881 512 = true := rfl
private theorem oddChkP_forty_one_m4_121 : checkOddTreeFuel 41 true false 4 31 9 123905 512 = true := rfl
private theorem oddChkP_forty_one_m4_122 : checkOddTreeFuel 41 true false 4 31 9 124929 512 = true := rfl
private theorem oddChkP_forty_one_m4_123 : checkOddTreeFuel 41 true false 4 31 9 125953 512 = true := rfl
private theorem oddChkP_forty_one_m4_124 : checkOddTreeFuel 41 true false 4 31 9 126977 512 = true := rfl
private theorem oddChkP_forty_one_m4_125 : checkOddTreeFuel 41 true false 4 31 9 128001 512 = true := rfl
private theorem oddChkP_forty_one_m4_126 : checkOddTreeFuel 41 true false 4 31 9 129025 512 = true := rfl
private theorem oddChkP_forty_one_m4_127 : checkOddTreeFuel 41 true false 4 31 9 130049 512 = true := rfl
private theorem oddChkP_forty_one_m4_128 : checkOddTreeFuel 41 true false 4 31 9 131073 512 = true := rfl
private theorem oddChkP_forty_one_m4_129 : checkOddTreeFuel 41 true false 4 31 9 132097 512 = true := rfl
private theorem oddChkP_forty_one_m4_130 : checkOddTreeFuel 41 true false 4 31 9 133121 512 = true := rfl
private theorem oddChkP_forty_one_m4_131 : checkOddTreeFuel 41 true false 4 31 9 134145 512 = true := rfl
private theorem oddChkP_forty_one_m4_132 : checkOddTreeFuel 41 true false 4 31 9 135169 512 = true := rfl
private theorem oddChkP_forty_one_m4_133 : checkOddTreeFuel 41 true false 4 31 9 136193 512 = true := rfl
private theorem oddChkP_forty_one_m4_134 : checkOddTreeFuel 41 true false 4 31 9 137217 512 = true := rfl
private theorem oddChkP_forty_one_m4_135 : checkOddTreeFuel 41 true false 4 31 9 138241 512 = true := rfl
private theorem oddChkP_forty_one_m4_136 : checkOddTreeFuel 41 true false 4 31 9 139265 512 = true := rfl
private theorem oddChkP_forty_one_m4_137 : checkOddTreeFuel 41 true false 4 31 9 140289 512 = true := rfl
private theorem oddChkP_forty_one_m4_138 : checkOddTreeFuel 41 true false 4 31 9 141313 512 = true := rfl
private theorem oddChkP_forty_one_m4_139 : checkOddTreeFuel 41 true false 4 31 9 142337 512 = true := rfl
private theorem oddChkP_forty_one_m4_140 : checkOddTreeFuel 41 true false 4 31 9 143361 512 = true := rfl
private theorem oddChkP_forty_one_m4_141 : checkOddTreeFuel 41 true false 4 31 9 144385 512 = true := rfl
private theorem oddChkP_forty_one_m4_142 : checkOddTreeFuel 41 true false 4 31 9 145409 512 = true := rfl
private theorem oddChkP_forty_one_m4_143 : checkOddTreeFuel 41 true false 4 31 9 146433 512 = true := rfl
private theorem oddChkP_forty_one_m4_144 : checkOddTreeFuel 41 true false 4 31 9 147457 512 = true := rfl
private theorem oddChkP_forty_one_m4_145 : checkOddTreeFuel 41 true false 4 31 9 148481 512 = true := rfl
private theorem oddChkP_forty_one_m4_146 : checkOddTreeFuel 41 true false 4 31 9 149505 512 = true := rfl
private theorem oddChkP_forty_one_m4_147 : checkOddTreeFuel 41 true false 4 31 9 150529 512 = true := rfl
private theorem oddChkP_forty_one_m4_148 : checkOddTreeFuel 41 true false 4 31 9 151553 512 = true := rfl
private theorem oddChkP_forty_one_m4_149 : checkOddTreeFuel 41 true false 4 31 9 152577 512 = true := rfl
private theorem oddChkP_forty_one_m4_150 : checkOddTreeFuel 41 true false 4 31 9 153601 512 = true := rfl
private theorem oddChkP_forty_one_m4_151 : checkOddTreeFuel 41 true false 4 31 9 154625 512 = true := rfl
private theorem oddChkP_forty_one_m4_152 : checkOddTreeFuel 41 true false 4 31 9 155649 512 = true := rfl
private theorem oddChkP_forty_one_m4_153 : checkOddTreeFuel 41 true false 4 31 9 156673 512 = true := rfl
private theorem oddChkP_forty_one_m4_154 : checkOddTreeFuel 41 true false 4 31 9 157697 512 = true := rfl
private theorem oddChkP_forty_one_m4_155 : checkOddTreeFuel 41 true false 4 31 9 158721 512 = true := rfl
private theorem oddChkP_forty_one_m4_156 : checkOddTreeFuel 41 true false 4 31 9 159745 512 = true := rfl
private theorem oddChkP_forty_one_m4_157 : checkOddTreeFuel 41 true false 4 31 9 160769 512 = true := rfl
private theorem oddChkP_forty_one_m4_158 : checkOddTreeFuel 41 true false 4 31 9 161793 512 = true := rfl
private theorem oddChkP_forty_one_m4_159 : checkOddTreeFuel 41 true false 4 31 9 162817 512 = true := rfl
private theorem oddChkP_forty_one_m4_160 : checkOddTreeFuel 41 true false 4 31 9 163841 512 = true := rfl
private theorem oddChkP_forty_one_m4_161 : checkOddTreeFuel 41 true false 4 31 9 164865 512 = true := rfl
private theorem oddChkP_forty_one_m4_162 : checkOddTreeFuel 41 true false 4 31 9 165889 512 = true := rfl
private theorem oddChkP_forty_one_m4_163 : checkOddTreeFuel 41 true false 4 31 9 166913 512 = true := rfl
private theorem oddChkP_forty_one_m4_164 : checkOddTreeFuel 41 true false 4 31 9 167937 512 = true := rfl
private theorem oddChkP_forty_one_m4_165 : checkOddTreeFuel 41 true false 4 31 9 168961 512 = true := rfl
private theorem oddChkP_forty_one_m4_166 : checkOddTreeFuel 41 true false 4 31 9 169985 512 = true := rfl
private theorem oddChkP_forty_one_m4_167 : checkOddTreeFuel 41 true false 4 31 9 171009 512 = true := rfl
private theorem oddChkP_forty_one_m4_168 : checkOddTreeFuel 41 true false 4 31 9 172033 512 = true := rfl
private theorem oddChkP_forty_one_m4_169 : checkOddTreeFuel 41 true false 4 31 9 173057 512 = true := rfl
private theorem oddChkP_forty_one_m4_170 : checkOddTreeFuel 41 true false 4 31 9 174081 512 = true := rfl
private theorem oddChkP_forty_one_m4_171 : checkOddTreeFuel 41 true false 4 31 9 175105 512 = true := rfl
private theorem oddChkP_forty_one_m4_172 : checkOddTreeFuel 41 true false 4 31 9 176129 512 = true := rfl
private theorem oddChkP_forty_one_m4_173 : checkOddTreeFuel 41 true false 4 31 9 177153 512 = true := rfl
private theorem oddChkP_forty_one_m4_174 : checkOddTreeFuel 41 true false 4 31 9 178177 512 = true := rfl
private theorem oddChkP_forty_one_m4_175 : checkOddTreeFuel 41 true false 4 31 9 179201 512 = true := rfl
private theorem oddChkP_forty_one_m4_176 : checkOddTreeFuel 41 true false 4 31 9 180225 512 = true := rfl
private theorem oddChkP_forty_one_m4_177 : checkOddTreeFuel 41 true false 4 31 9 181249 512 = true := rfl
private theorem oddChkP_forty_one_m4_178 : checkOddTreeFuel 41 true false 4 31 9 182273 512 = true := rfl
private theorem oddChkP_forty_one_m4_179 : checkOddTreeFuel 41 true false 4 31 9 183297 512 = true := rfl
private theorem oddChkP_forty_one_m4_180 : checkOddTreeFuel 41 true false 4 31 9 184321 512 = true := rfl
private theorem oddChkP_forty_one_m4_181 : checkOddTreeFuel 41 true false 4 31 9 185345 512 = true := rfl
private theorem oddChkP_forty_one_m4_182 : checkOddTreeFuel 41 true false 4 31 9 186369 512 = true := rfl
private theorem oddChkP_forty_one_m4_183 : checkOddTreeFuel 41 true false 4 31 9 187393 512 = true := rfl
private theorem oddChkP_forty_one_m4_184 : checkOddTreeFuel 41 true false 4 31 9 188417 512 = true := rfl
private theorem oddChkP_forty_one_m4_185 : checkOddTreeFuel 41 true false 4 31 9 189441 512 = true := rfl
private theorem oddChkP_forty_one_m4_186 : checkOddTreeFuel 41 true false 4 31 9 190465 512 = true := rfl
private theorem oddChkP_forty_one_m4_187 : checkOddTreeFuel 41 true false 4 31 9 191489 512 = true := rfl
private theorem oddChkP_forty_one_m4_188 : checkOddTreeFuel 41 true false 4 31 9 192513 512 = true := rfl
private theorem oddChkP_forty_one_m4_189 : checkOddTreeFuel 41 true false 4 31 9 193537 512 = true := rfl
private theorem oddChkP_forty_one_m4_190 : checkOddTreeFuel 41 true false 4 31 9 194561 512 = true := rfl
private theorem oddChkP_forty_one_m4_191 : checkOddTreeFuel 41 true false 4 31 9 195585 512 = true := rfl
private theorem oddChkP_forty_one_m4_192 : checkOddTreeFuel 41 true false 4 31 9 196609 512 = true := rfl
private theorem oddChkP_forty_one_m4_193 : checkOddTreeFuel 41 true false 4 31 9 197633 512 = true := rfl
private theorem oddChkP_forty_one_m4_194 : checkOddTreeFuel 41 true false 4 31 9 198657 512 = true := rfl
private theorem oddChkP_forty_one_m4_195 : checkOddTreeFuel 41 true false 4 31 9 199681 512 = true := rfl
private theorem oddChkP_forty_one_m4_196 : checkOddTreeFuel 41 true false 4 31 9 200705 512 = true := rfl
private theorem oddChkP_forty_one_m4_197 : checkOddTreeFuel 41 true false 4 31 9 201729 512 = true := rfl
private theorem oddChkP_forty_one_m4_198 : checkOddTreeFuel 41 true false 4 31 9 202753 512 = true := rfl
private theorem oddChkP_forty_one_m4_199 : checkOddTreeFuel 41 true false 4 31 9 203777 512 = true := rfl
private theorem oddChkP_forty_one_m4_200 : checkOddTreeFuel 41 true false 4 31 9 204801 512 = true := rfl
private theorem oddChkP_forty_one_m4_201 : checkOddTreeFuel 41 true false 4 31 9 205825 512 = true := rfl
private theorem oddChkP_forty_one_m4_202 : checkOddTreeFuel 41 true false 4 31 9 206849 512 = true := rfl
private theorem oddChkP_forty_one_m4_203 : checkOddTreeFuel 41 true false 4 31 9 207873 512 = true := rfl
private theorem oddChkP_forty_one_m4_204 : checkOddTreeFuel 41 true false 4 31 9 208897 512 = true := rfl
private theorem oddChkP_forty_one_m4_205 : checkOddTreeFuel 41 true false 4 31 9 209921 512 = true := rfl
private theorem oddChkP_forty_one_m4_206 : checkOddTreeFuel 41 true false 4 31 9 210945 512 = true := rfl
private theorem oddChkP_forty_one_m4_207 : checkOddTreeFuel 41 true false 4 31 9 211969 512 = true := rfl
private theorem oddChkP_forty_one_m4_208 : checkOddTreeFuel 41 true false 4 31 9 212993 512 = true := rfl
private theorem oddChkP_forty_one_m4_209 : checkOddTreeFuel 41 true false 4 31 9 214017 512 = true := rfl
private theorem oddChkP_forty_one_m4_210 : checkOddTreeFuel 41 true false 4 31 9 215041 512 = true := rfl
private theorem oddChkP_forty_one_m4_211 : checkOddTreeFuel 41 true false 4 31 9 216065 512 = true := rfl
private theorem oddChkP_forty_one_m4_212 : checkOddTreeFuel 41 true false 4 31 9 217089 453 = true := rfl
private theorem oddChkP_forty_one_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 217994) :
    syrFuelUnif 41 true x 31 x (4 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_18 (fun x19 hx19 hs19 hlo19 hhi19 => ?_) x18 hx18 hs18 hlo18 hhi18
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_19 (fun x20 hx20 hs20 hlo20 hhi20 => ?_) x19 hx19 hs19 hlo19 hhi19
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_20 (fun x21 hx21 hs21 hlo21 hhi21 => ?_) x20 hx20 hs20 hlo20 hhi20
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_21 (fun x22 hx22 hs22 hlo22 hhi22 => ?_) x21 hx21 hs21 hlo21 hhi21
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_22 (fun x23 hx23 hs23 hlo23 hhi23 => ?_) x22 hx22 hs22 hlo22 hhi22
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_23 (fun x24 hx24 hs24 hlo24 hhi24 => ?_) x23 hx23 hs23 hlo23 hhi23
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_24 (fun x25 hx25 hs25 hlo25 hhi25 => ?_) x24 hx24 hs24 hlo24 hhi24
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_25 (fun x26 hx26 hs26 hlo26 hhi26 => ?_) x25 hx25 hs25 hlo25 hhi25
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_26 (fun x27 hx27 hs27 hlo27 hhi27 => ?_) x26 hx26 hs26 hlo26 hhi26
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_27 (fun x28 hx28 hs28 hlo28 hhi28 => ?_) x27 hx27 hs27 hlo27 hhi27
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_28 (fun x29 hx29 hs29 hlo29 hhi29 => ?_) x28 hx28 hs28 hlo28 hhi28
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_29 (fun x30 hx30 hs30 hlo30 hhi30 => ?_) x29 hx29 hs29 hlo29 hhi29
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_30 (fun x31 hx31 hs31 hlo31 hhi31 => ?_) x30 hx30 hs30 hlo30 hhi30
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_31 (fun x32 hx32 hs32 hlo32 hhi32 => ?_) x31 hx31 hs31 hlo31 hhi31
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_32 (fun x33 hx33 hs33 hlo33 hhi33 => ?_) x32 hx32 hs32 hlo32 hhi32
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_33 (fun x34 hx34 hs34 hlo34 hhi34 => ?_) x33 hx33 hs33 hlo33 hhi33
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_34 (fun x35 hx35 hs35 hlo35 hhi35 => ?_) x34 hx34 hs34 hlo34 hhi34
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_35 (fun x36 hx36 hs36 hlo36 hhi36 => ?_) x35 hx35 hs35 hlo35 hhi35
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_36 (fun x37 hx37 hs37 hlo37 hhi37 => ?_) x36 hx36 hs36 hlo36 hhi36
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_37 (fun x38 hx38 hs38 hlo38 hhi38 => ?_) x37 hx37 hs37 hlo37 hhi37
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_38 (fun x39 hx39 hs39 hlo39 hhi39 => ?_) x38 hx38 hs38 hlo38 hhi38
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_39 (fun x40 hx40 hs40 hlo40 hhi40 => ?_) x39 hx39 hs39 hlo39 hhi39
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_40 (fun x41 hx41 hs41 hlo41 hhi41 => ?_) x40 hx40 hs40 hlo40 hhi40
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_41 (fun x42 hx42 hs42 hlo42 hhi42 => ?_) x41 hx41 hs41 hlo41 hhi41
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_42 (fun x43 hx43 hs43 hlo43 hhi43 => ?_) x42 hx42 hs42 hlo42 hhi42
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_43 (fun x44 hx44 hs44 hlo44 hhi44 => ?_) x43 hx43 hs43 hlo43 hhi43
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_44 (fun x45 hx45 hs45 hlo45 hhi45 => ?_) x44 hx44 hs44 hlo44 hhi44
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_45 (fun x46 hx46 hs46 hlo46 hhi46 => ?_) x45 hx45 hs45 hlo45 hhi45
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_46 (fun x47 hx47 hs47 hlo47 hhi47 => ?_) x46 hx46 hs46 hlo46 hhi46
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_47 (fun x48 hx48 hs48 hlo48 hhi48 => ?_) x47 hx47 hs47 hlo47 hhi47
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_48 (fun x49 hx49 hs49 hlo49 hhi49 => ?_) x48 hx48 hs48 hlo48 hhi48
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_49 (fun x50 hx50 hs50 hlo50 hhi50 => ?_) x49 hx49 hs49 hlo49 hhi49
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_50 (fun x51 hx51 hs51 hlo51 hhi51 => ?_) x50 hx50 hs50 hlo50 hhi50
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_51 (fun x52 hx52 hs52 hlo52 hhi52 => ?_) x51 hx51 hs51 hlo51 hhi51
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_52 (fun x53 hx53 hs53 hlo53 hhi53 => ?_) x52 hx52 hs52 hlo52 hhi52
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_53 (fun x54 hx54 hs54 hlo54 hhi54 => ?_) x53 hx53 hs53 hlo53 hhi53
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_54 (fun x55 hx55 hs55 hlo55 hhi55 => ?_) x54 hx54 hs54 hlo54 hhi54
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_55 (fun x56 hx56 hs56 hlo56 hhi56 => ?_) x55 hx55 hs55 hlo55 hhi55
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_56 (fun x57 hx57 hs57 hlo57 hhi57 => ?_) x56 hx56 hs56 hlo56 hhi56
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_57 (fun x58 hx58 hs58 hlo58 hhi58 => ?_) x57 hx57 hs57 hlo57 hhi57
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_58 (fun x59 hx59 hs59 hlo59 hhi59 => ?_) x58 hx58 hs58 hlo58 hhi58
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_59 (fun x60 hx60 hs60 hlo60 hhi60 => ?_) x59 hx59 hs59 hlo59 hhi59
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_60 (fun x61 hx61 hs61 hlo61 hhi61 => ?_) x60 hx60 hs60 hlo60 hhi60
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_61 (fun x62 hx62 hs62 hlo62 hhi62 => ?_) x61 hx61 hs61 hlo61 hhi61
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_62 (fun x63 hx63 hs63 hlo63 hhi63 => ?_) x62 hx62 hs62 hlo62 hhi62
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_63 (fun x64 hx64 hs64 hlo64 hhi64 => ?_) x63 hx63 hs63 hlo63 hhi63
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_64 (fun x65 hx65 hs65 hlo65 hhi65 => ?_) x64 hx64 hs64 hlo64 hhi64
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_65 (fun x66 hx66 hs66 hlo66 hhi66 => ?_) x65 hx65 hs65 hlo65 hhi65
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_66 (fun x67 hx67 hs67 hlo67 hhi67 => ?_) x66 hx66 hs66 hlo66 hhi66
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_67 (fun x68 hx68 hs68 hlo68 hhi68 => ?_) x67 hx67 hs67 hlo67 hhi67
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_68 (fun x69 hx69 hs69 hlo69 hhi69 => ?_) x68 hx68 hs68 hlo68 hhi68
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_69 (fun x70 hx70 hs70 hlo70 hhi70 => ?_) x69 hx69 hs69 hlo69 hhi69
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_70 (fun x71 hx71 hs71 hlo71 hhi71 => ?_) x70 hx70 hs70 hlo70 hhi70
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_71 (fun x72 hx72 hs72 hlo72 hhi72 => ?_) x71 hx71 hs71 hlo71 hhi71
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_72 (fun x73 hx73 hs73 hlo73 hhi73 => ?_) x72 hx72 hs72 hlo72 hhi72
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_73 (fun x74 hx74 hs74 hlo74 hhi74 => ?_) x73 hx73 hs73 hlo73 hhi73
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_74 (fun x75 hx75 hs75 hlo75 hhi75 => ?_) x74 hx74 hs74 hlo74 hhi74
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_75 (fun x76 hx76 hs76 hlo76 hhi76 => ?_) x75 hx75 hs75 hlo75 hhi75
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_76 (fun x77 hx77 hs77 hlo77 hhi77 => ?_) x76 hx76 hs76 hlo76 hhi76
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_77 (fun x78 hx78 hs78 hlo78 hhi78 => ?_) x77 hx77 hs77 hlo77 hhi77
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_78 (fun x79 hx79 hs79 hlo79 hhi79 => ?_) x78 hx78 hs78 hlo78 hhi78
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_79 (fun x80 hx80 hs80 hlo80 hhi80 => ?_) x79 hx79 hs79 hlo79 hhi79
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_80 (fun x81 hx81 hs81 hlo81 hhi81 => ?_) x80 hx80 hs80 hlo80 hhi80
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_81 (fun x82 hx82 hs82 hlo82 hhi82 => ?_) x81 hx81 hs81 hlo81 hhi81
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_82 (fun x83 hx83 hs83 hlo83 hhi83 => ?_) x82 hx82 hs82 hlo82 hhi82
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_83 (fun x84 hx84 hs84 hlo84 hhi84 => ?_) x83 hx83 hs83 hlo83 hhi83
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_84 (fun x85 hx85 hs85 hlo85 hhi85 => ?_) x84 hx84 hs84 hlo84 hhi84
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_85 (fun x86 hx86 hs86 hlo86 hhi86 => ?_) x85 hx85 hs85 hlo85 hhi85
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_86 (fun x87 hx87 hs87 hlo87 hhi87 => ?_) x86 hx86 hs86 hlo86 hhi86
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_87 (fun x88 hx88 hs88 hlo88 hhi88 => ?_) x87 hx87 hs87 hlo87 hhi87
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_88 (fun x89 hx89 hs89 hlo89 hhi89 => ?_) x88 hx88 hs88 hlo88 hhi88
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_89 (fun x90 hx90 hs90 hlo90 hhi90 => ?_) x89 hx89 hs89 hlo89 hhi89
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_90 (fun x91 hx91 hs91 hlo91 hhi91 => ?_) x90 hx90 hs90 hlo90 hhi90
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_91 (fun x92 hx92 hs92 hlo92 hhi92 => ?_) x91 hx91 hs91 hlo91 hhi91
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_92 (fun x93 hx93 hs93 hlo93 hhi93 => ?_) x92 hx92 hs92 hlo92 hhi92
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_93 (fun x94 hx94 hs94 hlo94 hhi94 => ?_) x93 hx93 hs93 hlo93 hhi93
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_94 (fun x95 hx95 hs95 hlo95 hhi95 => ?_) x94 hx94 hs94 hlo94 hhi94
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_95 (fun x96 hx96 hs96 hlo96 hhi96 => ?_) x95 hx95 hs95 hlo95 hhi95
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_96 (fun x97 hx97 hs97 hlo97 hhi97 => ?_) x96 hx96 hs96 hlo96 hhi96
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_97 (fun x98 hx98 hs98 hlo98 hhi98 => ?_) x97 hx97 hs97 hlo97 hhi97
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_98 (fun x99 hx99 hs99 hlo99 hhi99 => ?_) x98 hx98 hs98 hlo98 hhi98
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_99 (fun x100 hx100 hs100 hlo100 hhi100 => ?_) x99 hx99 hs99 hlo99 hhi99
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_100 (fun x101 hx101 hs101 hlo101 hhi101 => ?_) x100 hx100 hs100 hlo100 hhi100
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_101 (fun x102 hx102 hs102 hlo102 hhi102 => ?_) x101 hx101 hs101 hlo101 hhi101
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_102 (fun x103 hx103 hs103 hlo103 hhi103 => ?_) x102 hx102 hs102 hlo102 hhi102
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_103 (fun x104 hx104 hs104 hlo104 hhi104 => ?_) x103 hx103 hs103 hlo103 hhi103
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_104 (fun x105 hx105 hs105 hlo105 hhi105 => ?_) x104 hx104 hs104 hlo104 hhi104
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_105 (fun x106 hx106 hs106 hlo106 hhi106 => ?_) x105 hx105 hs105 hlo105 hhi105
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_106 (fun x107 hx107 hs107 hlo107 hhi107 => ?_) x106 hx106 hs106 hlo106 hhi106
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_107 (fun x108 hx108 hs108 hlo108 hhi108 => ?_) x107 hx107 hs107 hlo107 hhi107
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_108 (fun x109 hx109 hs109 hlo109 hhi109 => ?_) x108 hx108 hs108 hlo108 hhi108
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_109 (fun x110 hx110 hs110 hlo110 hhi110 => ?_) x109 hx109 hs109 hlo109 hhi109
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_110 (fun x111 hx111 hs111 hlo111 hhi111 => ?_) x110 hx110 hs110 hlo110 hhi110
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_111 (fun x112 hx112 hs112 hlo112 hhi112 => ?_) x111 hx111 hs111 hlo111 hhi111
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_112 (fun x113 hx113 hs113 hlo113 hhi113 => ?_) x112 hx112 hs112 hlo112 hhi112
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_113 (fun x114 hx114 hs114 hlo114 hhi114 => ?_) x113 hx113 hs113 hlo113 hhi113
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_114 (fun x115 hx115 hs115 hlo115 hhi115 => ?_) x114 hx114 hs114 hlo114 hhi114
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_115 (fun x116 hx116 hs116 hlo116 hhi116 => ?_) x115 hx115 hs115 hlo115 hhi115
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_116 (fun x117 hx117 hs117 hlo117 hhi117 => ?_) x116 hx116 hs116 hlo116 hhi116
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_117 (fun x118 hx118 hs118 hlo118 hhi118 => ?_) x117 hx117 hs117 hlo117 hhi117
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_118 (fun x119 hx119 hs119 hlo119 hhi119 => ?_) x118 hx118 hs118 hlo118 hhi118
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_119 (fun x120 hx120 hs120 hlo120 hhi120 => ?_) x119 hx119 hs119 hlo119 hhi119
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_120 (fun x121 hx121 hs121 hlo121 hhi121 => ?_) x120 hx120 hs120 hlo120 hhi120
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_121 (fun x122 hx122 hs122 hlo122 hhi122 => ?_) x121 hx121 hs121 hlo121 hhi121
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_122 (fun x123 hx123 hs123 hlo123 hhi123 => ?_) x122 hx122 hs122 hlo122 hhi122
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_123 (fun x124 hx124 hs124 hlo124 hhi124 => ?_) x123 hx123 hs123 hlo123 hhi123
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_124 (fun x125 hx125 hs125 hlo125 hhi125 => ?_) x124 hx124 hs124 hlo124 hhi124
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_125 (fun x126 hx126 hs126 hlo126 hhi126 => ?_) x125 hx125 hs125 hlo125 hhi125
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_126 (fun x127 hx127 hs127 hlo127 hhi127 => ?_) x126 hx126 hs126 hlo126 hhi126
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_127 (fun x128 hx128 hs128 hlo128 hhi128 => ?_) x127 hx127 hs127 hlo127 hhi127
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_128 (fun x129 hx129 hs129 hlo129 hhi129 => ?_) x128 hx128 hs128 hlo128 hhi128
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_129 (fun x130 hx130 hs130 hlo130 hhi130 => ?_) x129 hx129 hs129 hlo129 hhi129
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_130 (fun x131 hx131 hs131 hlo131 hhi131 => ?_) x130 hx130 hs130 hlo130 hhi130
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_131 (fun x132 hx132 hs132 hlo132 hhi132 => ?_) x131 hx131 hs131 hlo131 hhi131
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_132 (fun x133 hx133 hs133 hlo133 hhi133 => ?_) x132 hx132 hs132 hlo132 hhi132
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_133 (fun x134 hx134 hs134 hlo134 hhi134 => ?_) x133 hx133 hs133 hlo133 hhi133
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_134 (fun x135 hx135 hs135 hlo135 hhi135 => ?_) x134 hx134 hs134 hlo134 hhi134
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_135 (fun x136 hx136 hs136 hlo136 hhi136 => ?_) x135 hx135 hs135 hlo135 hhi135
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_136 (fun x137 hx137 hs137 hlo137 hhi137 => ?_) x136 hx136 hs136 hlo136 hhi136
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_137 (fun x138 hx138 hs138 hlo138 hhi138 => ?_) x137 hx137 hs137 hlo137 hhi137
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_138 (fun x139 hx139 hs139 hlo139 hhi139 => ?_) x138 hx138 hs138 hlo138 hhi138
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_139 (fun x140 hx140 hs140 hlo140 hhi140 => ?_) x139 hx139 hs139 hlo139 hhi139
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_140 (fun x141 hx141 hs141 hlo141 hhi141 => ?_) x140 hx140 hs140 hlo140 hhi140
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_141 (fun x142 hx142 hs142 hlo142 hhi142 => ?_) x141 hx141 hs141 hlo141 hhi141
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_142 (fun x143 hx143 hs143 hlo143 hhi143 => ?_) x142 hx142 hs142 hlo142 hhi142
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_143 (fun x144 hx144 hs144 hlo144 hhi144 => ?_) x143 hx143 hs143 hlo143 hhi143
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_144 (fun x145 hx145 hs145 hlo145 hhi145 => ?_) x144 hx144 hs144 hlo144 hhi144
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_145 (fun x146 hx146 hs146 hlo146 hhi146 => ?_) x145 hx145 hs145 hlo145 hhi145
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_146 (fun x147 hx147 hs147 hlo147 hhi147 => ?_) x146 hx146 hs146 hlo146 hhi146
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_147 (fun x148 hx148 hs148 hlo148 hhi148 => ?_) x147 hx147 hs147 hlo147 hhi147
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_148 (fun x149 hx149 hs149 hlo149 hhi149 => ?_) x148 hx148 hs148 hlo148 hhi148
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_149 (fun x150 hx150 hs150 hlo150 hhi150 => ?_) x149 hx149 hs149 hlo149 hhi149
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_150 (fun x151 hx151 hs151 hlo151 hhi151 => ?_) x150 hx150 hs150 hlo150 hhi150
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_151 (fun x152 hx152 hs152 hlo152 hhi152 => ?_) x151 hx151 hs151 hlo151 hhi151
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_152 (fun x153 hx153 hs153 hlo153 hhi153 => ?_) x152 hx152 hs152 hlo152 hhi152
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_153 (fun x154 hx154 hs154 hlo154 hhi154 => ?_) x153 hx153 hs153 hlo153 hhi153
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_154 (fun x155 hx155 hs155 hlo155 hhi155 => ?_) x154 hx154 hs154 hlo154 hhi154
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_155 (fun x156 hx156 hs156 hlo156 hhi156 => ?_) x155 hx155 hs155 hlo155 hhi155
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_156 (fun x157 hx157 hs157 hlo157 hhi157 => ?_) x156 hx156 hs156 hlo156 hhi156
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_157 (fun x158 hx158 hs158 hlo158 hhi158 => ?_) x157 hx157 hs157 hlo157 hhi157
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_158 (fun x159 hx159 hs159 hlo159 hhi159 => ?_) x158 hx158 hs158 hlo158 hhi158
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_159 (fun x160 hx160 hs160 hlo160 hhi160 => ?_) x159 hx159 hs159 hlo159 hhi159
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_160 (fun x161 hx161 hs161 hlo161 hhi161 => ?_) x160 hx160 hs160 hlo160 hhi160
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_161 (fun x162 hx162 hs162 hlo162 hhi162 => ?_) x161 hx161 hs161 hlo161 hhi161
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_162 (fun x163 hx163 hs163 hlo163 hhi163 => ?_) x162 hx162 hs162 hlo162 hhi162
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_163 (fun x164 hx164 hs164 hlo164 hhi164 => ?_) x163 hx163 hs163 hlo163 hhi163
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_164 (fun x165 hx165 hs165 hlo165 hhi165 => ?_) x164 hx164 hs164 hlo164 hhi164
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_165 (fun x166 hx166 hs166 hlo166 hhi166 => ?_) x165 hx165 hs165 hlo165 hhi165
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_166 (fun x167 hx167 hs167 hlo167 hhi167 => ?_) x166 hx166 hs166 hlo166 hhi166
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_167 (fun x168 hx168 hs168 hlo168 hhi168 => ?_) x167 hx167 hs167 hlo167 hhi167
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_168 (fun x169 hx169 hs169 hlo169 hhi169 => ?_) x168 hx168 hs168 hlo168 hhi168
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_169 (fun x170 hx170 hs170 hlo170 hhi170 => ?_) x169 hx169 hs169 hlo169 hhi169
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_170 (fun x171 hx171 hs171 hlo171 hhi171 => ?_) x170 hx170 hs170 hlo170 hhi170
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_171 (fun x172 hx172 hs172 hlo172 hhi172 => ?_) x171 hx171 hs171 hlo171 hhi171
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_172 (fun x173 hx173 hs173 hlo173 hhi173 => ?_) x172 hx172 hs172 hlo172 hhi172
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_173 (fun x174 hx174 hs174 hlo174 hhi174 => ?_) x173 hx173 hs173 hlo173 hhi173
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_174 (fun x175 hx175 hs175 hlo175 hhi175 => ?_) x174 hx174 hs174 hlo174 hhi174
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_175 (fun x176 hx176 hs176 hlo176 hhi176 => ?_) x175 hx175 hs175 hlo175 hhi175
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_176 (fun x177 hx177 hs177 hlo177 hhi177 => ?_) x176 hx176 hs176 hlo176 hhi176
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_177 (fun x178 hx178 hs178 hlo178 hhi178 => ?_) x177 hx177 hs177 hlo177 hhi177
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_178 (fun x179 hx179 hs179 hlo179 hhi179 => ?_) x178 hx178 hs178 hlo178 hhi178
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_179 (fun x180 hx180 hs180 hlo180 hhi180 => ?_) x179 hx179 hs179 hlo179 hhi179
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_180 (fun x181 hx181 hs181 hlo181 hhi181 => ?_) x180 hx180 hs180 hlo180 hhi180
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_181 (fun x182 hx182 hs182 hlo182 hhi182 => ?_) x181 hx181 hs181 hlo181 hhi181
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_182 (fun x183 hx183 hs183 hlo183 hhi183 => ?_) x182 hx182 hs182 hlo182 hhi182
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_183 (fun x184 hx184 hs184 hlo184 hhi184 => ?_) x183 hx183 hs183 hlo183 hhi183
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_184 (fun x185 hx185 hs185 hlo185 hhi185 => ?_) x184 hx184 hs184 hlo184 hhi184
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_185 (fun x186 hx186 hs186 hlo186 hhi186 => ?_) x185 hx185 hs185 hlo185 hhi185
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_186 (fun x187 hx187 hs187 hlo187 hhi187 => ?_) x186 hx186 hs186 hlo186 hhi186
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_187 (fun x188 hx188 hs188 hlo188 hhi188 => ?_) x187 hx187 hs187 hlo187 hhi187
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_188 (fun x189 hx189 hs189 hlo189 hhi189 => ?_) x188 hx188 hs188 hlo188 hhi188
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_189 (fun x190 hx190 hs190 hlo190 hhi190 => ?_) x189 hx189 hs189 hlo189 hhi189
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_190 (fun x191 hx191 hs191 hlo191 hhi191 => ?_) x190 hx190 hs190 hlo190 hhi190
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_191 (fun x192 hx192 hs192 hlo192 hhi192 => ?_) x191 hx191 hs191 hlo191 hhi191
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_192 (fun x193 hx193 hs193 hlo193 hhi193 => ?_) x192 hx192 hs192 hlo192 hhi192
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_193 (fun x194 hx194 hs194 hlo194 hhi194 => ?_) x193 hx193 hs193 hlo193 hhi193
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_194 (fun x195 hx195 hs195 hlo195 hhi195 => ?_) x194 hx194 hs194 hlo194 hhi194
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_195 (fun x196 hx196 hs196 hlo196 hhi196 => ?_) x195 hx195 hs195 hlo195 hhi195
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_196 (fun x197 hx197 hs197 hlo197 hhi197 => ?_) x196 hx196 hs196 hlo196 hhi196
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_197 (fun x198 hx198 hs198 hlo198 hhi198 => ?_) x197 hx197 hs197 hlo197 hhi197
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_198 (fun x199 hx199 hs199 hlo199 hhi199 => ?_) x198 hx198 hs198 hlo198 hhi198
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_199 (fun x200 hx200 hs200 hlo200 hhi200 => ?_) x199 hx199 hs199 hlo199 hhi199
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_200 (fun x201 hx201 hs201 hlo201 hhi201 => ?_) x200 hx200 hs200 hlo200 hhi200
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_201 (fun x202 hx202 hs202 hlo202 hhi202 => ?_) x201 hx201 hs201 hlo201 hhi201
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_202 (fun x203 hx203 hs203 hlo203 hhi203 => ?_) x202 hx202 hs202 hlo202 hhi202
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_203 (fun x204 hx204 hs204 hlo204 hhi204 => ?_) x203 hx203 hs203 hlo203 hhi203
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_204 (fun x205 hx205 hs205 hlo205 hhi205 => ?_) x204 hx204 hs204 hlo204 hhi204
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_205 (fun x206 hx206 hs206 hlo206 hhi206 => ?_) x205 hx205 hs205 hlo205 hhi205
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_206 (fun x207 hx207 hs207 hlo207 hhi207 => ?_) x206 hx206 hs206 hlo206 hhi206
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_207 (fun x208 hx208 hs208 hlo208 hhi208 => ?_) x207 hx207 hs207 hlo207 hhi207
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_208 (fun x209 hx209 hs209 hlo209 hhi209 => ?_) x208 hx208 hs208 hlo208 hhi208
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_209 (fun x210 hx210 hs210 hlo210 hhi210 => ?_) x209 hx209 hs209 hlo209 hhi209
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_210 (fun x211 hx211 hs211 hlo211 hhi211 => ?_) x210 hx210 hs210 hlo210 hhi210
  refine oddDropFuel_step (by decide) (by decide) oddChkP_forty_one_m4_211 (fun x212 hx212 hs212 hlo212 hhi212 => ?_) x211 hx211 hs211 hlo211 hhi211
  exact checkOddTreeFuel_mem 9 217089 453 x212 (by decide) oddChkP_forty_one_m4_212 (by decide) hx212 hs212 hlo212 (lt_of_lt_of_le hhi212 (by decide))

/-- **`41x + 1, m = 4`: EMPTY (`False`)** -/
theorem forty_one_plus_m4_empty (C : AxbMCycle 41 1 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := forty_one_m4_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_forty_one_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 678777) (Tcert := 217994) (by decide) (by decide) C i₀ hmin
    fp_ratio_41 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_forty_one_m4_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_forty_one_m4_0 : checkFPMinusTree 4 5357552004618 5357552004619 300902692 10 1 1024 = true := rfl
private theorem fpChkM_forty_one_m4_1 : checkFPMinusTree 4 5357552004618 5357552004619 300902692 10 1025 1024 = true := rfl
private theorem fpChkM_forty_one_m4_2 : checkFPMinusTree 4 5357552004618 5357552004619 300902692 10 2049 1024 = true := rfl
private theorem fpChkM_forty_one_m4_3 : checkFPMinusTree 4 5357552004618 5357552004619 300902692 10 3073 1024 = true := rfl
private theorem fpChkM_forty_one_m4_4 : checkFPMinusTree 4 5357552004618 5357552004619 300902692 8 4097 200 = true := rfl
private theorem fpChkM_forty_one_m4_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4296) :
    fpGapOkMinus 4 5357552004618 5357552004619 300902692 k := by
  refine fpMinus_step (by decide) fpChkM_forty_one_m4_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpMinus_step (by decide) fpChkM_forty_one_m4_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpMinus_step (by decide) fpChkM_forty_one_m4_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpMinus_step (by decide) fpChkM_forty_one_m4_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  exact checkFPMinusTree_mem_local 8 4097 200 k4 (by decide) fpChkM_forty_one_m4_4 hlo4 (Nat.lt_of_le_of_lt hhi4 (by decide))

private theorem oddChkM_forty_one_m4_0 : checkOddTreeFuel 41 false false 4 23 8 1 246 = true := rfl
private theorem oddChkM_forty_one_m4_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 492) :
    syrFuelUnif 41 false x 23 x (4 - 1) = true := by
  exact checkOddTreeFuel_mem 8 1 246 x (by decide) oddChkM_forty_one_m4_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`41x - 1, m = 4`: EMPTY (`False`)** -/
theorem forty_one_minus_m4_empty (C : AxbMCycle 41 (-1) 4) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := forty_one_m4_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_forty_one_m4_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 300902692) (Tcert := 492) (by decide) (by decide) C i₀ hmin
    fp_ratio_41 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_forty_one_m4_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fifty_one_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 51 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 5 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log51_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 51) (m := 1) (Dnum := 101) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3931825632724325771644779854795652240235693567 3931825632724325771644779854795652240235693573 (2 ^ 58 - 1) 5
      [(112, 2422096888291248994, 426994934665712209, 180414328686331837, 31805500788420678, 441, 430),
       (14, 329, 58, 312, 55, 53, 34),
       (6, 17, 3, 159, 28, 22, 22)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log51_45 hD_bound
    [(112, 2422096888291248994, 426994934665712209, 180414328686331837, 31805500788420678, 441, 430),
       (14, 329, 58, 312, 55, 53, 34),
       (6, 17, 3, 159, 28, 22, 22)] (2 ^ 58 - 1) 5 hchk (by omega)

private theorem fpChkP_fifty_one_m1_0 : checkFPPlusTree 1 5672425341971 5672425341972 310298632112 3 1 5 = true := rfl
private theorem fpChkP_fifty_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkPlus 1 5672425341971 5672425341972 310298632112 k := by
  exact checkFPPlusTree_mem_local 3 1 5 k (by decide) fpChkP_fifty_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`51x + 1, m = 1`: EMPTY (`False`)** -/
theorem fifty_one_plus_m1_empty (C : AxbMCycle 51 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_one_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 310298632112) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_51 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_fifty_one_m1_0 : checkFPMinusTree 1 5672425341971 5672425341972 17276025913 3 1 5 = true := rfl
private theorem fpChkM_fifty_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkMinus 1 5672425341971 5672425341972 17276025913 k := by
  exact checkFPMinusTree_mem_local 3 1 5 k (by decide) fpChkM_fifty_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_fifty_one_m1_0 : checkOddTreeFuel 51 false true 1 5 0 1 1 = true := rfl
private theorem oddChkM_fifty_one_m1_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 51 false x 5 x (1 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_fifty_one_m1_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`51x - 1, m = 1`: EMPTY (`False`)** -/
theorem fifty_one_minus_m1_empty (C : AxbMCycle 51 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_one_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 17276025913) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_51 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_fifty_one_m1_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fifty_one_m2_D :
    ∑ j ∈ Finset.range 2, (((3931825632724325771644779854795652240235693573 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((668 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_fifty_one_m2 :
    checkFareyChain 2 668 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3931825632724325771644779854795652240235693567 3931825632724325771644779854795652240235693573 (2 ^ 58 - 1) 78
      [(725, 2422096888291248994, 426994934665712209, 180414328686331837, 31805500788420678, 434, 423),
       (79, 329, 58, 4260, 751, 47, 47)] = true := rfl

private theorem fifty_one_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 51 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 78 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log51_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact fifty_one_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 51) (m := 2) (Dnum := 668) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log51_45 hD_bound
    [(725, 2422096888291248994, 426994934665712209, 180414328686331837, 31805500788420678, 434, 423),
       (79, 329, 58, 4260, 751, 47, 47)] (2 ^ 58 - 1) 78 fareyChk_fifty_one_m2 (by omega)

private theorem fpChkP_fifty_one_m2_0 : checkFPPlusTree 2 5672425341971 5672425341972 16606191540 7 1 78 = true := rfl
private theorem fpChkP_fifty_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 78) :
    fpGapOkPlus 2 5672425341971 5672425341972 16606191540 k := by
  exact checkFPPlusTree_mem_local 7 1 78 k (by decide) fpChkP_fifty_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_fifty_one_m2_0 : checkOddTreeFuel 51 true true 2 3 1 1 2 = true := rfl
private theorem oddChkP_fifty_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 4) :
    syrFuelUnif 51 true x 3 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkP_fifty_one_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`51x + 1, m = 2`: EMPTY (`False`)** -/
theorem fifty_one_plus_m2_empty (C : AxbMCycle 51 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_one_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 16606191540) (Tcert := 4) (by decide) (by decide) C i₀ hmin
    fp_ratio_51 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_fifty_one_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_fifty_one_m2_0 : checkFPMinusTree 2 5672425341971 5672425341972 669834318 7 1 78 = true := rfl
private theorem fpChkM_fifty_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 78) :
    fpGapOkMinus 2 5672425341971 5672425341972 669834318 k := by
  exact checkFPMinusTree_mem_local 7 1 78 k (by decide) fpChkM_fifty_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_fifty_one_m2_0 : checkOddTreeFuel 51 false true 2 12 6 1 44 = true := rfl
private theorem oddChkM_fifty_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 88) :
    syrFuelUnif 51 false x 12 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 44 x (by decide) oddChkM_fifty_one_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`51x - 1, m = 2`: EMPTY (`False`)** -/
theorem fifty_one_minus_m2_empty (C : AxbMCycle 51 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_one_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 669834318) (Tcert := 88) (by decide) (by decide) C i₀ hmin
    fp_ratio_51 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_fifty_one_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fifty_one_m3_D :
    ∑ j ∈ Finset.range 3, (((3931825632724325771644779854795652240235693573 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((3885 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_fifty_one_m3 :
    checkFareyChain 3 3885 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3931825632724325771644779854795652240235693567 3931825632724325771644779854795652240235693573 (2 ^ 58 - 1) 388
      [(4138, 2422096888291248994, 426994934665712209, 180414328686331837, 31805500788420678, 426, 415),
       (632, 8537, 1505, 16745, 2952, 65, 63),
       (389, 329, 58, 4260, 751, 40, 40)] = true := rfl

private theorem fifty_one_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 51 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 388 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log51_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact fifty_one_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 51) (m := 3) (Dnum := 3885) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log51_45 hD_bound
    [(4138, 2422096888291248994, 426994934665712209, 180414328686331837, 31805500788420678, 426, 415),
       (632, 8537, 1505, 16745, 2952, 65, 63),
       (389, 329, 58, 4260, 751, 40, 40)] (2 ^ 58 - 1) 388 fareyChk_fifty_one_m3 (by omega)

private theorem fpChkP_fifty_one_m3_0 : checkFPPlusTree 3 5672425341971 5672425341972 13257019660 9 1 388 = true := rfl
private theorem fpChkP_fifty_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 388) :
    fpGapOkPlus 3 5672425341971 5672425341972 13257019660 k := by
  exact checkFPPlusTree_mem_local 9 1 388 k (by decide) fpChkP_fifty_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_fifty_one_m3_0 : checkOddTreeFuel 51 true true 3 5 2 1 3 = true := rfl
private theorem oddChkP_fifty_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 7) :
    syrFuelUnif 51 true x 5 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 2 1 3 x (by decide) oddChkP_fifty_one_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`51x + 1, m = 3`: EMPTY (`False`)** -/
theorem fifty_one_plus_m3_empty (C : AxbMCycle 51 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_one_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 13257019660) (Tcert := 7) (by decide) (by decide) C i₀ hmin
    fp_ratio_51 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_fifty_one_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_fifty_one_m3_0 : checkFPMinusTree 3 5672425341971 5672425341972 669834318 9 1 388 = true := rfl
private theorem fpChkM_fifty_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 388) :
    fpGapOkMinus 3 5672425341971 5672425341972 669834318 k := by
  exact checkFPMinusTree_mem_local 9 1 388 k (by decide) fpChkM_fifty_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_fifty_one_m3_0 : checkOddTreeFuel 51 false true 3 14 7 1 66 = true := rfl
private theorem oddChkM_fifty_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 132) :
    syrFuelUnif 51 false x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 66 x (by decide) oddChkM_fifty_one_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`51x - 1, m = 3`: EMPTY (`False`)** -/
theorem fifty_one_minus_m3_empty (C : AxbMCycle 51 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_one_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 669834318) (Tcert := 132) (by decide) (by decide) C i₀ hmin
    fp_ratio_51 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_fifty_one_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fifty_three_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 53 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 4 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log53_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 53) (m := 1) (Dnum := 101) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3970291913552121834144469139029057770359977748 3970291913552121834144469139029057770359977757 (2 ^ 58 - 1) 4
      [(115, 923703205212083320, 161263273912298639, 1253107295711293999, 218771769903507448, 452, 435),
       (11, 63, 11, 653, 114, 31, 40),
       (5, 40, 7, 23, 4, 18, 16)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log53_45 hD_bound
    [(115, 923703205212083320, 161263273912298639, 1253107295711293999, 218771769903507448, 452, 435),
       (11, 63, 11, 653, 114, 31, 40),
       (5, 40, 7, 23, 4, 18, 16)] (2 ^ 58 - 1) 4 hchk (by omega)

private theorem fpChkP_fifty_three_m1_0 : checkFPPlusTree 1 5727920454563 5727920454564 88318181744 2 1 4 = true := rfl
private theorem fpChkP_fifty_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkPlus 1 5727920454563 5727920454564 88318181744 k := by
  exact checkFPPlusTree_mem_local 2 1 4 k (by decide) fpChkP_fifty_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`53x + 1, m = 1`: EMPTY (`False`)** -/
theorem fifty_three_plus_m1_empty (C : AxbMCycle 53 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_three_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 88318181744) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_53 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_fifty_three_m1_0 : checkFPMinusTree 1 5727920454563 5727920454564 183761363689 2 1 4 = true := rfl
private theorem fpChkM_fifty_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkMinus 1 5727920454563 5727920454564 183761363689 k := by
  exact checkFPMinusTree_mem_local 2 1 4 k (by decide) fpChkM_fifty_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`53x - 1, m = 1`: EMPTY (`False`)** -/
theorem fifty_three_minus_m1_empty (C : AxbMCycle 53 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_three_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 183761363689) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_53 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fifty_three_m2_D :
    ∑ j ∈ Finset.range 2, (((3970291913552121834144469139029057770359977757 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((673 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_fifty_three_m2 :
    checkFareyChain 2 673 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3970291913552121834144469139029057770359977748 3970291913552121834144469139029057770359977757 (2 ^ 58 - 1) 45
      [(749, 923703205212083320, 161263273912298639, 1253107295711293999, 218771769903507448, 445, 428),
       (115, 4021, 702, 2400, 419, 68, 52),
       (58, 63, 11, 653, 114, 26, 34),
       (46, 63, 11, 401, 70, 27, 27)] = true := rfl

private theorem fifty_three_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 53 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 45 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log53_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact fifty_three_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 53) (m := 2) (Dnum := 673) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log53_45 hD_bound
    [(749, 923703205212083320, 161263273912298639, 1253107295711293999, 218771769903507448, 445, 428),
       (115, 4021, 702, 2400, 419, 68, 52),
       (58, 63, 11, 653, 114, 26, 34),
       (46, 63, 11, 401, 70, 27, 27)] (2 ^ 58 - 1) 45 fareyChk_fifty_three_m2 (by omega)

private theorem fpChkP_fifty_three_m2_0 : checkFPPlusTree 2 5727920454563 5727920454564 66943181132 6 1 45 = true := rfl
private theorem fpChkP_fifty_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 45) :
    fpGapOkPlus 2 5727920454563 5727920454564 66943181132 k := by
  exact checkFPPlusTree_mem_local 6 1 45 k (by decide) fpChkP_fifty_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`53x + 1, m = 2`: EMPTY (`False`)** -/
theorem fifty_three_plus_m2_empty (C : AxbMCycle 53 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_three_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 66943181132) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_53 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_fifty_three_m2_0 : checkFPMinusTree 2 5727920454563 5727920454564 7125000193 6 1 45 = true := rfl
private theorem fpChkM_fifty_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 45) :
    fpGapOkMinus 2 5727920454563 5727920454564 7125000193 k := by
  exact checkFPMinusTree_mem_local 6 1 45 k (by decide) fpChkM_fifty_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_fifty_three_m2_0 : checkOddTreeFuel 53 false false 2 6 2 1 4 = true := rfl
private theorem oddChkM_fifty_three_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 8) :
    syrFuelUnif 53 false x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 2 1 4 x (by decide) oddChkM_fifty_three_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`53x - 1, m = 2`: EMPTY (`False`)** -/
theorem fifty_three_minus_m2_empty (C : AxbMCycle 53 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_three_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 7125000193) (Tcert := 8) (by decide) (by decide) C i₀ hmin
    fp_ratio_53 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_fifty_three_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fifty_three_m3_D :
    ∑ j ∈ Finset.range 3, (((3970291913552121834144469139029057770359977757 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((3954 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_fifty_three_m3 :
    checkFareyChain 3 3954 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 3970291913552121834144469139029057770359977748 3970291913552121834144469139029057770359977757 (2 ^ 58 - 1) 464
      [(4320, 923703205212083320, 161263273912298639, 1253107295711293999, 218771769903507448, 437, 420),
       (653, 4021, 702, 26526, 4631, 60, 66),
       (465, 1621, 283, 2400, 419, 44, 47)] = true := rfl

private theorem fifty_three_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 53 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 464 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log53_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact fifty_three_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 53) (m := 3) (Dnum := 3954) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log53_45 hD_bound
    [(4320, 923703205212083320, 161263273912298639, 1253107295711293999, 218771769903507448, 437, 420),
       (653, 4021, 702, 26526, 4631, 60, 66),
       (465, 1621, 283, 2400, 419, 44, 47)] (2 ^ 58 - 1) 464 fareyChk_fifty_three_m3 (by omega)

private theorem fpChkP_fifty_three_m3_0 : checkFPPlusTree 3 5727920454563 5727920454564 1329537684 9 1 464 = true := rfl
private theorem fpChkP_fifty_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 464) :
    fpGapOkPlus 3 5727920454563 5727920454564 1329537684 k := by
  exact checkFPPlusTree_mem_local 9 1 464 k (by decide) fpChkP_fifty_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_fifty_three_m3_0 : checkOddTreeFuel 53 true false 3 12 5 1 32 = true := rfl
private theorem oddChkP_fifty_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 64) :
    syrFuelUnif 53 true x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 32 x (by decide) oddChkP_fifty_three_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`53x + 1, m = 3`: EMPTY (`False`)** -/
theorem fifty_three_plus_m3_empty (C : AxbMCycle 53 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_three_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1329537684) (Tcert := 64) (by decide) (by decide) C i₀ hmin
    fp_ratio_53 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_fifty_three_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_fifty_three_m3_0 : checkFPMinusTree 3 5727920454563 5727920454564 1488641329 9 1 464 = true := rfl
private theorem fpChkM_fifty_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 464) :
    fpGapOkMinus 3 5727920454563 5727920454564 1488641329 k := by
  exact checkFPMinusTree_mem_local 9 1 464 k (by decide) fpChkM_fifty_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_fifty_three_m3_0 : checkOddTreeFuel 53 false false 3 17 5 1 29 = true := rfl
private theorem oddChkM_fifty_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 58) :
    syrFuelUnif 53 false x 17 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 29 x (by decide) oddChkM_fifty_three_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`53x - 1, m = 3`: EMPTY (`False`)** -/
theorem fifty_three_minus_m3_empty (C : AxbMCycle 53 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_three_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 1488641329) (Tcert := 58) (by decide) (by decide) C i₀ hmin
    fp_ratio_53 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_fifty_three_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fifty_five_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 55 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log55_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 55) (m := 1) (Dnum := 101) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4007333185232470918662702911191316939347308197 4007333185232470918662702911191316939347308214 (2 ^ 58 - 1) 2
      [(111, 3484918689043889168, 602785306870185413, 217624408197331725, 37642426519185568, 436, 436),
       (11, 185, 32, 503, 87, 41, 37),
       (7, 52, 9, 29, 5, 24, 15),
       (5, 23, 4, 29, 5, 13, 17),
       (4, 23, 4, 6, 1, 15, 6),
       (3, 17, 3, 6, 1, 9, 7)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log55_45 hD_bound
    [(111, 3484918689043889168, 602785306870185413, 217624408197331725, 37642426519185568, 436, 436),
       (11, 185, 32, 503, 87, 41, 37),
       (7, 52, 9, 29, 5, 24, 15),
       (5, 23, 4, 29, 5, 13, 17),
       (4, 23, 4, 6, 1, 15, 6),
       (3, 17, 3, 6, 1, 9, 7)] (2 ^ 58 - 1) 2 hchk (by omega)

private theorem fpChkP_fifty_five_m1_0 : checkFPPlusTree 1 5781359713524 5781359713525 218640286475 1 1 2 = true := rfl
private theorem fpChkP_fifty_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 5781359713524 5781359713525 218640286475 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_fifty_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`55x + 1, m = 1`: EMPTY (`False`)** -/
theorem fifty_five_plus_m1_empty (C : AxbMCycle 55 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_five_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 218640286475) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_55 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_fifty_five_m1_0 : checkFPMinusTree 1 5781359713524 5781359713525 562719427048 1 1 2 = true := rfl
private theorem fpChkM_fifty_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 5781359713524 5781359713525 562719427048 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_fifty_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`55x - 1, m = 1`: EMPTY (`False`)** -/
theorem fifty_five_minus_m1_empty (C : AxbMCycle 55 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_five_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 562719427048) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_55 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fifty_five_m2_D :
    ∑ j ∈ Finset.range 2, (((4007333185232470918662702911191316939347308214 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((679 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_fifty_five_m2 :
    checkFareyChain 2 679 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4007333185232470918662702911191316939347308197 4007333185232470918662702911191316939347308214 (2 ^ 58 - 1) 61
      [(729, 3484918689043889168, 602785306870185413, 217624408197331725, 37642426519185568, 429, 429),
       (94, 3411, 590, 1613, 279, 52, 55),
       (62, 185, 32, 503, 87, 35, 31)] = true := rfl

private theorem fifty_five_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 55 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 61 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log55_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact fifty_five_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 55) (m := 2) (Dnum := 679) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log55_45 hD_bound
    [(729, 3484918689043889168, 602785306870185413, 217624408197331725, 37642426519185568, 429, 429),
       (94, 3411, 590, 1613, 279, 52, 55),
       (62, 185, 32, 503, 87, 35, 31)] (2 ^ 58 - 1) 61 fareyChk_fifty_five_m2 (by omega)

private theorem fpChkP_fifty_five_m2_0 : checkFPPlusTree 2 5781359713524 5781359713525 25215756125 6 1 61 = true := rfl
private theorem fpChkP_fifty_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 61) :
    fpGapOkPlus 2 5781359713524 5781359713525 25215756125 k := by
  exact checkFPPlusTree_mem_local 6 1 61 k (by decide) fpChkP_fifty_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_fifty_five_m2_0 : checkOddTreeFuel 55 true false 2 4 0 1 1 = true := rfl
private theorem oddChkP_fifty_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 55 true x 4 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_fifty_five_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`55x + 1, m = 2`: EMPTY (`False`)** -/
theorem fifty_five_plus_m2_empty (C : AxbMCycle 55 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_five_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 25215756125) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_55 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_fifty_five_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_fifty_five_m2_0 : checkFPMinusTree 2 5781359713524 5781359713525 3510832768 6 1 61 = true := rfl
private theorem fpChkM_fifty_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 61) :
    fpGapOkMinus 2 5781359713524 5781359713525 3510832768 k := by
  exact checkFPMinusTree_mem_local 6 1 61 k (by decide) fpChkM_fifty_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_fifty_five_m2_0 : checkOddTreeFuel 55 false false 2 7 3 1 8 = true := rfl
private theorem oddChkM_fifty_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 16) :
    syrFuelUnif 55 false x 7 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 8 x (by decide) oddChkM_fifty_five_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`55x - 1, m = 2`: EMPTY (`False`)** -/
theorem fifty_five_minus_m2_empty (C : AxbMCycle 55 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_five_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 3510832768) (Tcert := 16) (by decide) (by decide) C i₀ hmin
    fp_ratio_55 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_fifty_five_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fifty_five_m3_D :
    ∑ j ∈ Finset.range 3, (((4007333185232470918662702911191316939347308214 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4021 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_fifty_five_m3 :
    checkFareyChain 3 4021 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4007333185232470918662702911191316939347308197 4007333185232470918662702911191316939347308214 (2 ^ 58 - 1) 482
      [(4243, 3484918689043889168, 602785306870185413, 217624408197331725, 37642426519185568, 421, 422),
       (805, 8250, 1427, 18113, 3133, 59, 80),
       (483, 3411, 590, 1613, 279, 45, 48)] = true := rfl

private theorem fifty_five_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 55 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 482 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log55_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact fifty_five_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 55) (m := 3) (Dnum := 4021) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log55_45 hD_bound
    [(4243, 3484918689043889168, 602785306870185413, 217624408197331725, 37642426519185568, 421, 422),
       (805, 8250, 1427, 18113, 3133, 59, 80),
       (483, 3411, 590, 1613, 279, 45, 48)] (2 ^ 58 - 1) 482 fareyChk_fifty_five_m3 (by omega)

private theorem fpChkP_fifty_five_m3_0 : checkFPPlusTree 3 5781359713524 5781359713525 639926525 9 1 482 = true := rfl
private theorem fpChkP_fifty_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 482) :
    fpGapOkPlus 3 5781359713524 5781359713525 639926525 k := by
  exact checkFPPlusTree_mem_local 9 1 482 k (by decide) fpChkP_fifty_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_fifty_five_m3_0 : checkOddTreeFuel 55 true false 3 14 6 1 64 = true := rfl
private theorem oddChkP_fifty_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 128) :
    syrFuelUnif 55 true x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 64 x (by decide) oddChkP_fifty_five_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`55x + 1, m = 3`: EMPTY (`False`)** -/
theorem fifty_five_plus_m3_empty (C : AxbMCycle 55 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_five_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 639926525) (Tcert := 128) (by decide) (by decide) C i₀ hmin
    fp_ratio_55 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_fifty_five_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_fifty_five_m3_0 : checkFPMinusTree 3 5781359713524 5781359713525 2870905964 9 1 482 = true := rfl
private theorem fpChkM_fifty_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 482) :
    fpGapOkMinus 3 5781359713524 5781359713525 2870905964 k := by
  exact checkFPMinusTree_mem_local 9 1 482 k (by decide) fpChkM_fifty_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_fifty_five_m3_0 : checkOddTreeFuel 55 false false 3 10 4 1 14 = true := rfl
private theorem oddChkM_fifty_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 29) :
    syrFuelUnif 55 false x 10 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 14 x (by decide) oddChkM_fifty_five_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`55x - 1, m = 3`: EMPTY (`False`)** -/
theorem fifty_five_minus_m3_empty (C : AxbMCycle 55 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_five_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 2870905964) (Tcert := 29) (by decide) (by decide) C i₀ hmin
    fp_ratio_55 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_fifty_five_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fifty_seven_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 57 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 8 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log57_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 57) (m := 1) (Dnum := 101) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4043051267834550151404272668810379241884869813 4043051267834550151404272668810379241884869822 (2 ^ 58 - 1) 8
      [(112, 1182269416660429609, 202690161101851027, 1019472207563588823, 174779947005322580, 436, 443),
       (9, 1079, 185, 35, 6, 34, 35)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log57_45 hD_bound
    [(112, 1182269416660429609, 202690161101851027, 1019472207563588823, 174779947005322580, 436, 443),
       (9, 1079, 185, 35, 6, 34, 35)] (2 ^ 58 - 1) 8 hchk (by omega)

private theorem fpChkP_fifty_seven_m1_0 : checkFPPlusTree 1 5832890014164 5832890014165 2659915010 3 1 8 = true := rfl
private theorem fpChkP_fifty_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 8) :
    fpGapOkPlus 1 5832890014164 5832890014165 2659915010 k := by
  exact checkFPPlusTree_mem_local 3 1 8 k (by decide) fpChkP_fifty_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_fifty_seven_m1_0 : checkOddTreeFuel 57 true true 1 4 3 1 5 = true := rfl
private theorem oddChkP_fifty_seven_m1_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 10) :
    syrFuelUnif 57 true x 4 x (1 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 5 x (by decide) oddChkP_fifty_seven_m1_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`57x + 1, m = 1`: EMPTY (`False`)** -/
theorem fifty_seven_plus_m1_empty (C : AxbMCycle 57 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_seven_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 2659915010) (Tcert := 10) (by decide) (by decide) C i₀ hmin
    fp_ratio_57 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_fifty_seven_m1_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_fifty_seven_m1_0 : checkFPMinusTree 1 5832890014164 5832890014165 164450070820 3 1 8 = true := rfl
private theorem fpChkM_fifty_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 8) :
    fpGapOkMinus 1 5832890014164 5832890014165 164450070820 k := by
  exact checkFPMinusTree_mem_local 3 1 8 k (by decide) fpChkM_fifty_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`57x - 1, m = 1`: EMPTY (`False`)** -/
theorem fifty_seven_minus_m1_empty (C : AxbMCycle 57 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_seven_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 164450070820) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_57 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fifty_seven_m2_D :
    ∑ j ∈ Finset.range 2, (((4043051267834550151404272668810379241884869822 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((684 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_fifty_seven_m2 :
    checkFareyChain 2 684 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4043051267834550151404272668810379241884869813 4043051267834550151404272668810379241884869822 (2 ^ 58 - 1) 49
      [(746, 1182269416660429609, 202690161101851027, 1019472207563588823, 174779947005322580, 429, 436),
       (101, 2164, 371, 2199, 377, 49, 59),
       (50, 1079, 185, 35, 6, 28, 29)] = true := rfl

private theorem fifty_seven_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 57 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 49 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log57_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact fifty_seven_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 57) (m := 2) (Dnum := 684) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log57_45 hD_bound
    [(746, 1182269416660429609, 202690161101851027, 1019472207563588823, 174779947005322580, 429, 436),
       (101, 2164, 371, 2199, 377, 49, 59),
       (50, 1079, 185, 35, 6, 28, 29)] (2 ^ 58 - 1) 49 fareyChk_fifty_seven_m2 (by omega)

private theorem fpChkP_fifty_seven_m2_0 : checkFPPlusTree 2 5832890014164 5832890014165 2659915010 6 1 49 = true := rfl
private theorem fpChkP_fifty_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 49) :
    fpGapOkPlus 2 5832890014164 5832890014165 2659915010 k := by
  exact checkFPPlusTree_mem_local 6 1 49 k (by decide) fpChkP_fifty_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_fifty_seven_m2_0 : checkOddTreeFuel 57 true true 2 10 4 1 10 = true := rfl
private theorem oddChkP_fifty_seven_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 20) :
    syrFuelUnif 57 true x 10 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 10 x (by decide) oddChkP_fifty_seven_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`57x + 1, m = 2`: EMPTY (`False`)** -/
theorem fifty_seven_plus_m2_empty (C : AxbMCycle 57 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_seven_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 2659915010) (Tcert := 20) (by decide) (by decide) C i₀ hmin
    fp_ratio_57 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_fifty_seven_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_fifty_seven_m2_0 : checkFPMinusTree 2 5832890014164 5832890014165 145830665708 6 1 49 = true := rfl
private theorem fpChkM_fifty_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 49) :
    fpGapOkMinus 2 5832890014164 5832890014165 145830665708 k := by
  exact checkFPMinusTree_mem_local 6 1 49 k (by decide) fpChkM_fifty_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`57x - 1, m = 2`: EMPTY (`False`)** -/
theorem fifty_seven_minus_m2_empty (C : AxbMCycle 57 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_seven_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 145830665708) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_57 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fifty_seven_m3_D :
    ∑ j ∈ Finset.range 3, (((4043051267834550151404272668810379241884869822 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4086 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_fifty_seven_m3 :
    checkFareyChain 3 4086 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4043051267834550151404272668810379241884869813 4043051267834550151404272668810379241884869822 (2 ^ 58 - 1) 520
      [(4383, 1182269416660429609, 202690161101851027, 1019472207563588823, 174779947005322580, 421, 429),
       (695, 24119, 4135, 13159, 2256, 68, 67),
       (521, 2164, 371, 2199, 377, 42, 51)] = true := rfl

private theorem fifty_seven_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 57 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 520 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log57_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact fifty_seven_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 57) (m := 3) (Dnum := 4086) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log57_45 hD_bound
    [(4383, 1182269416660429609, 202690161101851027, 1019472207563588823, 174779947005322580, 421, 429),
       (695, 24119, 4135, 13159, 2256, 68, 67),
       (521, 2164, 371, 2199, 377, 42, 51)] (2 ^ 58 - 1) 520 fareyChk_fifty_seven_m3 (by omega)

private theorem fpChkP_fifty_seven_m3_0 : checkFPPlusTree 3 5832890014164 5832890014165 464659795 10 1 520 = true := rfl
private theorem fpChkP_fifty_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 520) :
    fpGapOkPlus 3 5832890014164 5832890014165 464659795 k := by
  exact checkFPPlusTree_mem_local 10 1 520 k (by decide) fpChkP_fifty_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_fifty_seven_m3_0 : checkOddTreeFuel 57 true true 3 13 7 1 85 = true := rfl
private theorem oddChkP_fifty_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 170) :
    syrFuelUnif 57 true x 13 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 85 x (by decide) oddChkP_fifty_seven_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`57x + 1, m = 3`: EMPTY (`False`)** -/
theorem fifty_seven_plus_m3_empty (C : AxbMCycle 57 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_seven_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 464659795) (Tcert := 170) (by decide) (by decide) C i₀ hmin
    fp_ratio_57 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_fifty_seven_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_fifty_seven_m3_0 : checkFPMinusTree 3 5832890014164 5832890014165 2195254844 10 1 520 = true := rfl
private theorem fpChkM_fifty_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 520) :
    fpGapOkMinus 3 5832890014164 5832890014165 2195254844 k := by
  exact checkFPMinusTree_mem_local 10 1 520 k (by decide) fpChkM_fifty_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_fifty_seven_m3_0 : checkOddTreeFuel 57 false true 3 11 5 1 18 = true := rfl
private theorem oddChkM_fifty_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 36) :
    syrFuelUnif 57 false x 11 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 18 x (by decide) oddChkM_fifty_seven_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`57x - 1, m = 3`: EMPTY (`False`)** -/
theorem fifty_seven_minus_m3_empty (C : AxbMCycle 57 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_seven_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 2195254844) (Tcert := 36) (by decide) (by decide) C i₀ hmin
    fp_ratio_57 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_fifty_seven_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fifty_nine_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 59 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log59_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 59) (m := 1) (Dnum := 101) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4077537443905719450616050373719697624063346781 4077537443905719450616050373719697624063346795 (2 ^ 58 - 1) 2
      [(112, 1438985279553789409, 244615433484425489, 882516079323957450, 150020334723469961, 440, 438),
       (12, 100, 17, 953, 162, 35, 43),
       (6, 47, 8, 53, 9, 20, 22),
       (4, 35, 6, 6, 1, 12, 9),
       (3, 17, 3, 6, 1, 5, 10)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log59_45 hD_bound
    [(112, 1438985279553789409, 244615433484425489, 882516079323957450, 150020334723469961, 440, 438),
       (12, 100, 17, 953, 162, 35, 43),
       (6, 47, 8, 53, 9, 20, 22),
       (4, 35, 6, 6, 1, 12, 9),
       (3, 17, 3, 6, 1, 5, 10)] (2 ^ 58 - 1) 2 hchk (by omega)

private theorem fpChkP_fifty_nine_m1_0 : checkFPPlusTree 1 5882643049361 5882643049362 117356950638 1 1 2 = true := rfl
private theorem fpChkP_fifty_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 5882643049361 5882643049362 117356950638 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_fifty_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`59x + 1, m = 1`: EMPTY (`False`)** -/
theorem fifty_nine_plus_m1_empty (C : AxbMCycle 59 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_nine_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 117356950638) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_59 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_fifty_nine_m1_0 : checkFPMinusTree 1 5882643049361 5882643049362 765286098722 1 1 2 = true := rfl
private theorem fpChkM_fifty_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 5882643049361 5882643049362 765286098722 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_fifty_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`59x - 1, m = 1`: EMPTY (`False`)** -/
theorem fifty_nine_minus_m1_empty (C : AxbMCycle 59 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_nine_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 765286098722) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_59 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fifty_nine_m2_D :
    ∑ j ∈ Finset.range 2, (((4077537443905719450616050373719697624063346795 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((689 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_fifty_nine_m2 :
    checkFareyChain 2 689 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4077537443905719450616050373719697624063346781 4077537443905719450616050373719697624063346795 (2 ^ 58 - 1) 53
      [(746, 1438985279553789409, 244615433484425489, 882516079323957450, 150020334723469961, 433, 431),
       (99, 2406, 409, 3559, 605, 55, 57),
       (54, 100, 17, 553, 94, 31, 30)] = true := rfl

private theorem fifty_nine_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 59 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 53 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log59_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact fifty_nine_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 59) (m := 2) (Dnum := 689) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log59_45 hD_bound
    [(746, 1438985279553789409, 244615433484425489, 882516079323957450, 150020334723469961, 433, 431),
       (99, 2406, 409, 3559, 605, 55, 57),
       (54, 100, 17, 553, 94, 31, 30)] (2 ^ 58 - 1) 53 fareyChk_fifty_nine_m2 (by omega)

private theorem fpChkP_fifty_nine_m2_0 : checkFPPlusTree 2 5882643049361 5882643049362 46348877434 6 1 53 = true := rfl
private theorem fpChkP_fifty_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 53) :
    fpGapOkPlus 2 5882643049361 5882643049362 46348877434 k := by
  exact checkFPPlusTree_mem_local 6 1 53 k (by decide) fpChkP_fifty_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_fifty_nine_m2_0 : checkOddTreeFuel 59 true false 2 5 0 1 1 = true := rfl
private theorem oddChkP_fifty_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 59 true x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_fifty_nine_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`59x + 1, m = 2`: EMPTY (`False`)** -/
theorem fifty_nine_plus_m2_empty (C : AxbMCycle 59 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_nine_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 46348877434) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_59 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_fifty_nine_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_fifty_nine_m2_0 : checkFPMinusTree 2 5882643049361 5882643049362 4931839137 6 1 53 = true := rfl
private theorem fpChkM_fifty_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 53) :
    fpGapOkMinus 2 5882643049361 5882643049362 4931839137 k := by
  exact checkFPMinusTree_mem_local 6 1 53 k (by decide) fpChkM_fifty_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_fifty_nine_m2_0 : checkOddTreeFuel 59 false false 2 11 3 1 5 = true := rfl
private theorem oddChkM_fifty_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 11) :
    syrFuelUnif 59 false x 11 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 5 x (by decide) oddChkM_fifty_nine_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`59x - 1, m = 2`: EMPTY (`False`)** -/
theorem fifty_nine_minus_m2_empty (C : AxbMCycle 59 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_nine_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 4931839137) (Tcert := 11) (by decide) (by decide) C i₀ hmin
    fp_ratio_59 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_fifty_nine_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fifty_nine_m3_D :
    ∑ j ∈ Finset.range 3, (((4077537443905719450616050373719697624063346795 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((4149 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_fifty_nine_m3 :
    checkFareyChain 3 4149 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4077537443905719450616050373719697624063346781 4077537443905719450616050373719697624063346795 (2 ^ 58 - 1) 497
      [(4409, 1438985279553789409, 244615433484425489, 882516079323957450, 150020334723469961, 425, 423),
       (706, 5965, 1014, 21454, 3647, 68, 60),
       (519, 2406, 409, 3559, 605, 47, 50),
       (498, 2406, 409, 1153, 196, 48, 40)] = true := rfl

private theorem fifty_nine_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 59 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 497 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log59_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact fifty_nine_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 59) (m := 3) (Dnum := 4149) (E := 58)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log59_45 hD_bound
    [(4409, 1438985279553789409, 244615433484425489, 882516079323957450, 150020334723469961, 425, 423),
       (706, 5965, 1014, 21454, 3647, 68, 60),
       (519, 2406, 409, 3559, 605, 47, 50),
       (498, 2406, 409, 1153, 196, 48, 40)] (2 ^ 58 - 1) 497 fareyChk_fifty_nine_m3 (by omega)

private theorem fpChkP_fifty_nine_m3_0 : checkFPPlusTree 3 5882643049361 5882643049362 1962325048 9 1 497 = true := rfl
private theorem fpChkP_fifty_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 497) :
    fpGapOkPlus 3 5882643049361 5882643049362 1962325048 k := by
  exact checkFPPlusTree_mem_local 9 1 497 k (by decide) fpChkP_fifty_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_fifty_nine_m3_0 : checkOddTreeFuel 59 true false 3 8 5 1 19 = true := rfl
private theorem oddChkP_fifty_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 39) :
    syrFuelUnif 59 true x 8 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 19 x (by decide) oddChkP_fifty_nine_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`59x + 1, m = 3`: EMPTY (`False`)** -/
theorem fifty_nine_plus_m3_empty (C : AxbMCycle 59 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_nine_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_fifty_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1962325048) (Tcert := 39) (by decide) (by decide) C i₀ hmin
    fp_ratio_59 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_fifty_nine_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_fifty_nine_m3_0 : checkFPMinusTree 3 5882643049361 5882643049362 1007188649 9 1 497 = true := rfl
private theorem fpChkM_fifty_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 497) :
    fpGapOkMinus 3 5882643049361 5882643049362 1007188649 k := by
  exact checkFPMinusTree_mem_local 9 1 497 k (by decide) fpChkM_fifty_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_fifty_nine_m3_0 : checkOddTreeFuel 59 false false 3 13 6 1 38 = true := rfl
private theorem oddChkM_fifty_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 76) :
    syrFuelUnif 59 false x 13 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 38 x (by decide) oddChkM_fifty_nine_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`59x - 1, m = 3`: EMPTY (`False`)** -/
theorem fifty_nine_minus_m3_empty (C : AxbMCycle 59 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := fifty_nine_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_fifty_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 1007188649) (Tcert := 76) (by decide) (by decide) C i₀ hmin
    fp_ratio_59 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_fifty_nine_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

end RouteCHigherMAtlas

/-! ## §4. Master Capstone -/

/-- **Master Capstone (`ten_cycles_routeC_thirty_five_to_fifty_nine_zero_pnt_master`)**:
Unifies ALL **55** sign-cases across `3x+1 m=10` (ZERO-`N₀`-sieve `AxbMCycle` & `MCycle 10`),
`5x±1 m=8` (`8×{1}`, `8×{13}`, `4×{17, 27}` + ZERO primitive `8`-cycles / `5x-1` ONLY `8×{1}`),
Route-C `m = 5` (`19..33`), `m = 4` (`35..41`), and `m = 1..3` (`51..59`). -/
theorem ten_cycles_routeC_thirty_five_to_fifty_nine_zero_pnt_master :
    (∀ C : AxbMCycle 3 1 10, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (∀ C : MCycle 10, (∀ i, C.x i = 1) ∧ ¬ Function.Injective C.x ∧ ¬ (SixCyclesAndSevenXFiveCyclesZeroPNT.mCycle_to_axbMCycle C).IsPrimitive) ∧
    (∀ C : AxbMCycle 5 1 8, (∀ i, C.t i = 1) ∨ (∀ i, C.t i = 13) ∨
      (((C.t 0 = 17 ∧ C.t 1 = 27 ∧ C.t 2 = 17 ∧ C.t 3 = 27 ∧
         C.t 4 = 17 ∧ C.t 5 = 27 ∧ C.t 6 = 17 ∧ C.t 7 = 27) ∨
        (C.t 0 = 27 ∧ C.t 1 = 17 ∧ C.t 2 = 27 ∧ C.t 3 = 17 ∧
         C.t 4 = 27 ∧ C.t 5 = 17 ∧ C.t 6 = 27 ∧ C.t 7 = 17)) ∧
        C.K = 12 ∧ C.S = 28)) ∧
    (∀ C : AxbMCycle 5 1 8, ¬ C.IsPrimitive) ∧
    (∀ C : AxbMCycle 5 (-1) 8, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 19 1 5 → False) ∧
    (AxbMCycle 19 (-1) 5 → False) ∧
    (AxbMCycle 23 1 5 → False) ∧
    (AxbMCycle 23 (-1) 5 → False) ∧
    (AxbMCycle 25 1 5 → False) ∧
    (AxbMCycle 25 (-1) 5 → False) ∧
    (AxbMCycle 27 1 5 → False) ∧
    (AxbMCycle 27 (-1) 5 → False) ∧
    (AxbMCycle 29 1 5 → False) ∧
    (AxbMCycle 29 (-1) 5 → False) ∧
    (∀ C : AxbMCycle 31 1 5, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 31 (-1) 5 → False) ∧
    (AxbMCycle 33 1 5 → False) ∧
    (∀ C : AxbMCycle 33 (-1) 5, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 35 1 4 → False) ∧
    (AxbMCycle 35 (-1) 4 → False) ∧
    (AxbMCycle 37 1 4 → False) ∧
    (AxbMCycle 37 (-1) 4 → False) ∧
    (AxbMCycle 39 1 4 → False) ∧
    (AxbMCycle 39 (-1) 4 → False) ∧
    (AxbMCycle 41 1 4 → False) ∧
    (AxbMCycle 41 (-1) 4 → False) ∧
    (AxbMCycle 51 1 1 → False) ∧
    (AxbMCycle 51 (-1) 1 → False) ∧
    (AxbMCycle 51 1 2 → False) ∧
    (AxbMCycle 51 (-1) 2 → False) ∧
    (AxbMCycle 51 1 3 → False) ∧
    (AxbMCycle 51 (-1) 3 → False) ∧
    (AxbMCycle 53 1 1 → False) ∧
    (AxbMCycle 53 (-1) 1 → False) ∧
    (AxbMCycle 53 1 2 → False) ∧
    (AxbMCycle 53 (-1) 2 → False) ∧
    (AxbMCycle 53 1 3 → False) ∧
    (AxbMCycle 53 (-1) 3 → False) ∧
    (AxbMCycle 55 1 1 → False) ∧
    (AxbMCycle 55 (-1) 1 → False) ∧
    (AxbMCycle 55 1 2 → False) ∧
    (AxbMCycle 55 (-1) 2 → False) ∧
    (AxbMCycle 55 1 3 → False) ∧
    (AxbMCycle 55 (-1) 3 → False) ∧
    (AxbMCycle 57 1 1 → False) ∧
    (AxbMCycle 57 (-1) 1 → False) ∧
    (AxbMCycle 57 1 2 → False) ∧
    (AxbMCycle 57 (-1) 2 → False) ∧
    (AxbMCycle 57 1 3 → False) ∧
    (AxbMCycle 57 (-1) 3 → False) ∧
    (AxbMCycle 59 1 1 → False) ∧
    (AxbMCycle 59 (-1) 1 → False) ∧
    (AxbMCycle 59 1 2 → False) ∧
    (AxbMCycle 59 (-1) 2 → False) ∧
    (AxbMCycle 59 1 3 → False) ∧
    (AxbMCycle 59 (-1) 3 → False) :=
  ⟨three_x_plus_one_ten_cycles_complete_zero_sieve,
   mCycle_ten_all_one_zero_sieve,
   five_x_plus_one_eight_cycles_complete,
   five_x_plus_one_no_primitive_eight_cycle,
   five_x_minus_one_eight_cycles_complete,
   nineteen_plus_m5_empty,
   nineteen_minus_m5_empty,
   twenty_three_plus_m5_empty,
   twenty_three_minus_m5_empty,
   twenty_five_plus_m5_empty,
   twenty_five_minus_m5_empty,
   twenty_seven_plus_m5_empty,
   twenty_seven_minus_m5_empty,
   twenty_nine_plus_m5_empty,
   twenty_nine_minus_m5_empty,
   thirty_one_plus_m5_only_one,
   thirty_one_minus_m5_empty,
   thirty_three_plus_m5_empty,
   thirty_three_minus_m5_only_one,
   thirty_five_plus_m4_empty,
   thirty_five_minus_m4_empty,
   thirty_seven_plus_m4_empty,
   thirty_seven_minus_m4_empty,
   thirty_nine_plus_m4_empty,
   thirty_nine_minus_m4_empty,
   forty_one_plus_m4_empty,
   forty_one_minus_m4_empty,
   fifty_one_plus_m1_empty,
   fifty_one_minus_m1_empty,
   fifty_one_plus_m2_empty,
   fifty_one_minus_m2_empty,
   fifty_one_plus_m3_empty,
   fifty_one_minus_m3_empty,
   fifty_three_plus_m1_empty,
   fifty_three_minus_m1_empty,
   fifty_three_plus_m2_empty,
   fifty_three_minus_m2_empty,
   fifty_three_plus_m3_empty,
   fifty_three_minus_m3_empty,
   fifty_five_plus_m1_empty,
   fifty_five_minus_m1_empty,
   fifty_five_plus_m2_empty,
   fifty_five_minus_m2_empty,
   fifty_five_plus_m3_empty,
   fifty_five_minus_m3_empty,
   fifty_seven_plus_m1_empty,
   fifty_seven_minus_m1_empty,
   fifty_seven_plus_m2_empty,
   fifty_seven_minus_m2_empty,
   fifty_seven_plus_m3_empty,
   fifty_seven_minus_m3_empty,
   fifty_nine_plus_m1_empty,
   fifty_nine_minus_m1_empty,
   fifty_nine_plus_m2_empty,
   fifty_nine_minus_m2_empty,
   fifty_nine_plus_m3_empty,
   fifty_nine_minus_m3_empty⟩

end TenCyclesRouteCThirtyFiveToFiftyNineZeroPNT

end
