module

public import Collatz.ParameterizedOddACycleEliminationZeroPNT
public import Collatz.NineAndSevenXMinusHigherCyclesZeroPNT
public import Collatz.SixCyclesAndSevenXFiveCyclesZeroPNT
public import Collatz.SubsteppedSixFactorRhinLog23
public import Collatz.EffectiveLog2357AndSevenXOneCycles
public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.Log23CF
public import Collatz.MCycles
public import Collatz.NegativeCollatzMCycles
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Next-Wave Elementary `C.K ≤ 305` Odd-Step `3x ± 1` (`B = 27,114 / 8,461`), ZERO-`N₀` `3x+1 m = 13`, `13+ m=7`, `17+ m=6`, and `[103..151]` Complete Route-C Census

This module proves **100% unconditionally** — with **ZERO PNT**, **ZERO Baker**,
**ZERO `N₀` bounded `ReachesOne` sieve**, **ZERO compiler option overrides**, and
**ONLY committed `87f5373` dependencies**:

1. **§1a. Elementary `1 ≤ C.K ≤ 305` Odd-Step Elimination for BOTH `3x + 1` and `3x - 1` (`[DQ1]`, ZERO Rhin, ZERO Baker, ZERO PNT)**:
   - Exact pure-`ℕ` odd-iterate product identities `cycle_odd_product_eq_plus` / `cycle_odd_product_eq_minus`
     and elementary barriers `elementary_3x_plus_1_odd_step_barrier` (`B = 27,114`) &
     `elementary_3x_minus_1_odd_step_barrier` (`B = 8,461`), certified across ALL `1 ≤ C.K ≤ 305`:
   - `3x + 1`: EVERY `C : AxbMCycle 3 1 m` (and `C : MCycle m`) with `C.K ≤ 305` odd steps satisfies `∀ i, C.t i = 1`
     and ALL odd iterates equal `1` (**ZERO non-`1` cycles up to `305` odd steps!**);
   - `3x - 1`: EVERY `C : AxbMCycle 3 (-1) m` (and `C : NegMCycle m`) with `C.K ≤ 305` odd steps has valleys
     strictly inside `{5}` (`m ≥ 1`) or `{17, 41}` (`2 ∣ m`), with every odd iterate in `{5, 7} ∪ {17, 25, 37, 41, 55, 61, 91}`.
2. **§1b. `3x + 1`, `m = 13` Unbounded-`C.K` Valley Record (ZERO-`N₀`-sieve via `SubsteppedSixFactorRhinLog23` Family A)**:
   `K_max ≤ 122,481 → K ≤ 11,717` (`3` Farey brackets) `→ T_max+ < 46,411` (`43` steps, `3 ∤ x`):
   ONLY `13×{1}` on `AxbMCycle 3 1 13` and `MCycle 13`, ZERO primitive `13`-cycles!
3. **§2. Higher Route-C Multi-Modulus Jumps**:
   `13x + 1, m = 7` (`E = 54, T+ < 50,420`) and `17x + 1, m = 6` (`E = 55, T+ < 21,265`): BOTH **EMPTY (`False`)**!
4. **§3. Complete Odd-Moduli Route-C `B = 7 → B = 8` (`2^63`) Census `a ∈ [103..151]`, `m = 1..3` (`25` Moduli, `150` Sign-Cases)**:
   - `127x + 1` (`m = 1..3`) ONLY `m×{1}`; `129x - 1` (`m = 1..3`) ONLY `m×{1}`;
   - ALL OTHER `144` sign-cases **100% EMPTY (`False`)**.
5. **§4. Master Capstone**: `three_hundred_five_odd_step_thirteen_valley_cycles_zero_pnt_master`.
-/

@[expose] public section

open scoped BigOperators
open FiveAndSevenXOneTwoAndThreeCycles
open ParameterizedOddACycleEliminationZeroPNT
open SixCyclesAndSevenXFiveCyclesZeroPNT

namespace ThreeHundredFiveOddStepThirteenValleyCyclesZeroPNT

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

/-- Certified 45-digit bracket for `Real.log 103` (via `atanh(1/21217)` on `10609/10608`). -/
theorem log103_45 :
    ((4634728988229635770768602315053440820628261103 : ℝ) / (SCALE45 : ℝ)) < Real.log 103 ∧ Real.log 103 < ((4634728988229635770768602315053440820628261114 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 21217) (by norm_num) (by norm_num) 5
    (lo := (94264033627796170008847913204523913560164 : ℚ) / (SCALE45 : ℚ))
    (hi := (94264033627796170008847913204523913560165 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 21217 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 21217 : ℚ) : ℝ)) = (10609 : ℝ) / 10608 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (10609 : ℝ) = 2 * Real.log 103 := by
    rw [show (10609 : ℝ) = (103 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (10608 : ℝ) = 4 * Real.log 2 + Real.log 3 + Real.log 13 + Real.log 17 := by
    rw [show (10608 : ℝ) = ((2 : ℝ) ^ 4) * (3 : ℝ) * (13 : ℝ) * (17 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h13 := log13_45; have h17 := log17_45;
  unfold SCALE45 at hr h2 h3 h13 h17 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h13.1, h13.2, h17.1, h17.2]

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

/-- Certified 45-digit bracket for `Real.log 107` (via `atanh(1/22897)` on `11449/11448`). -/
theorem log107_45 :
    ((4672828834461906173304398817023277001563146271 : ℝ) / (SCALE45 : ℝ)) < Real.log 107 ∧ Real.log 107 < ((4672828834461906173304398817023277001563146280 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 22897) (by norm_num) (by norm_num) 5
    (lo := (87347687525510026896419875389414597342722 : ℚ) / (SCALE45 : ℚ))
    (hi := (87347687525510026896419875389414597342723 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 22897 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 22897 : ℚ) : ℝ)) = (11449 : ℝ) / 11448 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (11449 : ℝ) = 2 * Real.log 107 := by
    rw [show (11449 : ℝ) = (107 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (11448 : ℝ) = 3 * Real.log 2 + 3 * Real.log 3 + Real.log 53 := by
    rw [show (11448 : ℝ) = ((2 : ℝ) ^ 3) * ((3 : ℝ) ^ 3) * (53 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h53 := log53_45;
  unfold SCALE45 at hr h2 h3 h53 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h53.1, h53.2]

/-- Certified 45-digit bracket for `Real.log 109` (via `atanh(1/23761)` on `11881/11880`). -/
theorem log109_45 :
    ((4691347882229143700377316452209201651060348875 : ℝ) / (SCALE45 : ℝ)) < Real.log 109 ∧ Real.log 109 < ((4691347882229143700377316452209201651060348889 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 23761) (by norm_num) (by norm_num) 5
    (lo := (84171541651479654497918084979544604417482 : ℚ) / (SCALE45 : ℚ))
    (hi := (84171541651479654497918084979544604417483 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 23761 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 23761 : ℚ) : ℝ)) = (11881 : ℝ) / 11880 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (11881 : ℝ) = 2 * Real.log 109 := by
    rw [show (11881 : ℝ) = (109 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (11880 : ℝ) = 3 * Real.log 2 + 3 * Real.log 3 + Real.log 5 + Real.log 11 := by
    rw [show (11880 : ℝ) = ((2 : ℝ) ^ 3) * ((3 : ℝ) ^ 3) * (5 : ℝ) * (11 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h11 := log11_45;
  unfold SCALE45 at hr h2 h3 h5 h11 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h11.1, h11.2]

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

/-- Certified 45-digit bracket for `Real.log 113` (via `atanh(1/25537)` on `12769/12768`). -/
theorem log113_45 :
    ((4727387818712340568582131493616021672029330381 : ℝ) / (SCALE45 : ℝ)) < Real.log 113 ∧ Real.log 113 < ((4727387818712340568582131493616021672029330394 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 25537) (by norm_num) (by norm_num) 5
    (lo := (78317735091133568476967687601532159205556 : ℚ) / (SCALE45 : ℚ))
    (hi := (78317735091133568476967687601532159205557 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 25537 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 25537 : ℚ) : ℝ)) = (12769 : ℝ) / 12768 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (12769 : ℝ) = 2 * Real.log 113 := by
    rw [show (12769 : ℝ) = (113 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (12768 : ℝ) = 5 * Real.log 2 + Real.log 3 + Real.log 7 + Real.log 19 := by
    rw [show (12768 : ℝ) = ((2 : ℝ) ^ 5) * (3 : ℝ) * (7 : ℝ) * (19 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h7 := log7_45; have h19 := log19_45;
  unfold SCALE45 at hr h2 h3 h7 h19 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h7.1, h7.2, h19.1, h19.2]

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

/-- Certified 45-digit bracket for `Real.log 127` (via `atanh(1/32257)` on `16129/16128`). -/
theorem log127_45 :
    ((4844187086458591273047440807716292394873909118 : ℝ) / (SCALE45 : ℝ)) < Real.log 127 ∧ Real.log 127 < ((4844187086458591273047440807716292394873909129 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 32257) (by norm_num) (by norm_num) 5
    (lo := (62002046087382861181426478941106211751327 : ℚ) / (SCALE45 : ℚ))
    (hi := (62002046087382861181426478941106211751328 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 32257 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 32257 : ℚ) : ℝ)) = (16129 : ℝ) / 16128 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (16129 : ℝ) = 2 * Real.log 127 := by
    rw [show (16129 : ℝ) = (127 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (16128 : ℝ) = 8 * Real.log 2 + 2 * Real.log 3 + Real.log 7 := by
    rw [show (16128 : ℝ) = ((2 : ℝ) ^ 8) * ((3 : ℝ) ^ 2) * (7 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h7 := log7_45;
  unfold SCALE45 at hr h2 h3 h7 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h7.1, h7.2]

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

/-- Certified 45-digit bracket for `Real.log 131` (via `atanh(1/34321)` on `17161/17160`). -/
theorem log131_45 :
    ((4875197323201151544149424011169525893107909995 : ℝ) / (SCALE45 : ℝ)) < Real.log 131 ∧ Real.log 131 < ((4875197323201151544149424011169525893107910011 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 34321) (by norm_num) (by norm_num) 5
    (lo := (58273360349813935716068285360833189252895 : ℚ) / (SCALE45 : ℚ))
    (hi := (58273360349813935716068285360833189252896 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 34321 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 34321 : ℚ) : ℝ)) = (17161 : ℝ) / 17160 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (17161 : ℝ) = 2 * Real.log 131 := by
    rw [show (17161 : ℝ) = (131 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (17160 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 11 + Real.log 13 := by
    rw [show (17160 : ℝ) = ((2 : ℝ) ^ 3) * (3 : ℝ) * (5 : ℝ) * (11 : ℝ) * (13 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h11 := log11_45; have h13 := log13_45;
  unfold SCALE45 at hr h2 h3 h5 h11 h13 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h11.1, h11.2, h13.1, h13.2]

/-- Certified 45-digit bracket for `Real.log 137` (via `atanh(1/37537)` on `18769/18768`). -/
theorem log137_45 :
    ((4919980925828124915315190127979865390563135169 : ℝ) / (SCALE45 : ℝ)) < Real.log 137 ∧ Real.log 137 < ((4919980925828124915315190127979865390563135179 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 37537) (by norm_num) (by norm_num) 5
    (lo := (53280762993130509919083521176150146195925 : ℚ) / (SCALE45 : ℚ))
    (hi := (53280762993130509919083521176150146195926 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 37537 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 37537 : ℚ) : ℝ)) = (18769 : ℝ) / 18768 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (18769 : ℝ) = 2 * Real.log 137 := by
    rw [show (18769 : ℝ) = (137 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (18768 : ℝ) = 4 * Real.log 2 + Real.log 3 + Real.log 17 + Real.log 23 := by
    rw [show (18768 : ℝ) = ((2 : ℝ) ^ 4) * (3 : ℝ) * (17 : ℝ) * (23 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h17 := log17_45; have h23 := log23_45;
  unfold SCALE45 at hr h2 h3 h17 h23 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h17.1, h17.2, h23.1, h23.2]

/-- Certified 45-digit bracket for `Real.log 139` (via `atanh(1/38641)` on `19321/19320`). -/
theorem log139_45 :
    ((4934473933130691757188784918875543782442596651 : ℝ) / (SCALE45 : ℝ)) < Real.log 139 ∧ Real.log 139 < ((4934473933130691757188784918875543782442596667 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 38641) (by norm_num) (by norm_num) 5
    (lo := (51758494874524217763327974468668406135961 : ℚ) / (SCALE45 : ℚ))
    (hi := (51758494874524217763327974468668406135962 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 38641 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 38641 : ℚ) : ℝ)) = (19321 : ℝ) / 19320 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (19321 : ℝ) = 2 * Real.log 139 := by
    rw [show (19321 : ℝ) = (139 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (19320 : ℝ) = 3 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 + Real.log 23 := by
    rw [show (19320 : ℝ) = ((2 : ℝ) ^ 3) * (3 : ℝ) * (5 : ℝ) * (7 : ℝ) * (23 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h7 := log7_45; have h23 := log23_45;
  unfold SCALE45 at hr h2 h3 h5 h7 h23 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2, h23.1, h23.2]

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

/-- Certified 45-digit bracket for `Real.log 149` (via `atanh(1/44401)` on `22201/22200`). -/
theorem log149_45 :
    ((5003946305945459140992428275104120487856084760 : ℝ) / (SCALE45 : ℝ)) < Real.log 149 ∧ Real.log 149 < ((5003946305945459140992428275104120487856084778 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 44401) (by norm_num) (by norm_num) 5
    (lo := (45044030547468768300611427363123886898285 : ℚ) / (SCALE45 : ℚ))
    (hi := (45044030547468768300611427363123886898286 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 44401 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 44401 : ℚ) : ℝ)) = (22201 : ℝ) / 22200 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (22201 : ℝ) = 2 * Real.log 149 := by
    rw [show (22201 : ℝ) = (149 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (22200 : ℝ) = 3 * Real.log 2 + Real.log 3 + 2 * Real.log 5 + Real.log 37 := by
    rw [show (22200 : ℝ) = ((2 : ℝ) ^ 3) * (3 : ℝ) * ((5 : ℝ) ^ 2) * (37 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h37 := log37_45;
  unfold SCALE45 at hr h2 h3 h5 h37 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h37.1, h37.2]

/-- Certified 45-digit bracket for `Real.log 151` (via `atanh(1/45601)` on `22801/22800`). -/
theorem log151_45 :
    ((5017279836814924328796236299484476290257736382 : ℝ) / (SCALE45 : ℝ)) < Real.log 151 ∧ Real.log 151 < ((5017279836814924328796236299484476290257736399 : ℝ) / (SCALE45 : ℝ)) := by
  have hr := log2357_atanh_rat_bounds (x := (1 : ℚ) / 45601) (by norm_num) (by norm_num) 5
    (lo := (43858687316519317752777873491787277399720 : ℚ) / (SCALE45 : ℚ))
    (hi := (43858687316519317752777873491787277399721 : ℚ) / (SCALE45 : ℚ))
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
    (by unfold SCALE45; norm_num [log2357AtanhSumRec])
  have hrat : (1 + (((1 : ℚ) / 45601 : ℚ) : ℝ)) / (1 - (((1 : ℚ) / 45601 : ℚ) : ℝ)) = (22801 : ℝ) / 22800 := by
    push_cast; norm_num
  rw [hrat, Real.log_div (by norm_num) (by norm_num)] at hr
  have hnum : Real.log (22801 : ℝ) = 2 * Real.log 151 := by
    rw [show (22801 : ℝ) = (151 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hden : Real.log (22800 : ℝ) = 4 * Real.log 2 + Real.log 3 + 2 * Real.log 5 + Real.log 19 := by
    rw [show (22800 : ℝ) = ((2 : ℝ) ^ 4) * (3 : ℝ) * ((5 : ℝ) ^ 2) * (19 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]; norm_num
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h19 := log19_45;
  unfold SCALE45 at hr h2 h3 h5 h19 ⊢
  constructor <;> linarith [hr.1, hr.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h19.1, h19.2]

/-- Certified 45-digit bracket for `Real.log 105` (composite decomposition). -/
theorem log105_45 :
    ((4653960350157523371101357313591893073810176630 : ℝ) / (SCALE45 : ℝ)) < Real.log 105 ∧ Real.log 105 < ((4653960350157523371101357313591893073810176647 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (105 : ℝ) = Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (105 : ℝ) = (3 : ℝ) * (5 : ℝ) * (7 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have h3 := log3_45; have h5 := log5_45; have h7 := log7_45;
  unfold SCALE45 at h3 h5 h7 ⊢
  constructor <;> linarith [h3.1, h3.2, h5.1, h5.2, h7.1, h7.2]

/-- Certified 45-digit bracket for `Real.log 111` (composite decomposition). -/
theorem log111_45 :
    ((4709530201312334135763340907953972868547568139 : ℝ) / (SCALE45 : ℝ)) < Real.log 111 ∧ Real.log 111 < ((4709530201312334135763340907953972868547568149 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (111 : ℝ) = Real.log 3 + Real.log 37 := by
    rw [show (111 : ℝ) = (3 : ℝ) * (37 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h3 := log3_45; have h37 := log37_45;
  unfold SCALE45 at h3 h37 ⊢
  constructor <;> linarith [h3.1, h3.2, h37.1, h37.2]

/-- Certified 45-digit bracket for `Real.log 115` (composite decomposition). -/
theorem log115_45 :
    ((4744932128363250065407512165036383757967981659 : ℝ) / (SCALE45 : ℝ)) < Real.log 115 ∧ Real.log 115 < ((4744932128363250065407512165036383757967981675 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (115 : ℝ) = Real.log 5 + Real.log 23 := by
    rw [show (115 : ℝ) = (5 : ℝ) * (23 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h5 := log5_45; have h23 := log23_45;
  unfold SCALE45 at h5 h23 ⊢
  constructor <;> linarith [h5.1, h5.2, h23.1, h23.2]

/-- Certified 45-digit bracket for `Real.log 117` (composite decomposition). -/
theorem log117_45 :
    ((4762173934797756118843977915410370014100249055 : ℝ) / (SCALE45 : ℝ)) < Real.log 117 ∧ Real.log 117 < ((4762173934797756118843977915410370014100249064 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (117 : ℝ) = 2 * Real.log 3 + Real.log 13 := by
    rw [show (117 : ℝ) = ((3 : ℝ) ^ 2) * (13 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h3 := log3_45; have h13 := log13_45;
  unfold SCALE45 at h3 h13 ⊢
  constructor <;> linarith [h3.1, h3.2, h13.1, h13.2]

/-- Certified 45-digit bracket for `Real.log 119` (composite decomposition). -/
theorem log119_45 :
    ((4779123493111529385354887361316306265225287735 : ℝ) / (SCALE45 : ℝ)) < Real.log 119 ∧ Real.log 119 < ((4779123493111529385354887361316306265225287747 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (119 : ℝ) = Real.log 7 + Real.log 17 := by
    rw [show (119 : ℝ) = (7 : ℝ) * (17 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h7 := log7_45; have h17 := log17_45;
  unfold SCALE45 at h7 h17 ⊢
  constructor <;> linarith [h7.1, h7.2, h17.1, h17.2]

/-- Certified 45-digit bracket for `Real.log 121` (composite decomposition). -/
theorem log121_45 :
    ((4795790545596741088123887155930258599643413698 : ℝ) / (SCALE45 : ℝ)) < Real.log 121 ∧ Real.log 121 < ((4795790545596741088123887155930258599643413714 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (121 : ℝ) = 2 * Real.log 11 := by
    rw [show (121 : ℝ) = ((11 : ℝ) ^ 2) by norm_num, Real.log_pow]; norm_num
  have h11 := log11_45;
  unfold SCALE45 at h11 ⊢
  constructor <;> linarith [h11.1, h11.2]

/-- Certified 45-digit bracket for `Real.log 123` (composite decomposition). -/
theorem log123_45 :
    ((4812184355372417495262008609959933293023901019 : ℝ) / (SCALE45 : ℝ)) < Real.log 123 ∧ Real.log 123 < ((4812184355372417495262008609959933293023901032 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (123 : ℝ) = Real.log 3 + Real.log 41 := by
    rw [show (123 : ℝ) = (3 : ℝ) * (41 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h3 := log3_45; have h41 := log41_45;
  unfold SCALE45 at h3 h41 ⊢
  constructor <;> linarith [h3.1, h3.2, h41.1, h41.2]

/-- Certified 45-digit bracket for `Real.log 125` (composite decomposition). -/
theorem log125_45 :
    ((4828313737302301123802277999678562918576804044 : ℝ) / (SCALE45 : ℝ)) < Real.log 125 ∧ Real.log 125 < ((4828313737302301123802277999678562918576804071 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (125 : ℝ) = 3 * Real.log 5 := by
    rw [show (125 : ℝ) = ((5 : ℝ) ^ 3) by norm_num, Real.log_pow]; norm_num
  have h5 := log5_45;
  unfold SCALE45 at h5 ⊢
  constructor <;> linarith [h5.1, h5.2]

/-- Certified 45-digit bracket for `Real.log 129` (composite decomposition). -/
theorem log129_45 :
    ((4859812404361672114868087750268372740206626735 : ℝ) / (SCALE45 : ℝ)) < Real.log 129 ∧ Real.log 129 < ((4859812404361672114868087750268372740206626748 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (129 : ℝ) = Real.log 3 + Real.log 43 := by
    rw [show (129 : ℝ) = (3 : ℝ) * (43 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h3 := log3_45; have h43 := log43_45;
  unfold SCALE45 at h3 h43 ⊢
  constructor <;> linarith [h3.1, h3.2, h43.1, h43.2]

/-- Certified 45-digit bracket for `Real.log 133` (composite decomposition). -/
theorem log133_45 :
    ((4890349128221753765114380175331033266874463981 : ℝ) / (SCALE45 : ℝ)) < Real.log 133 ∧ Real.log 133 < ((4890349128221753765114380175331033266874463996 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (133 : ℝ) = Real.log 7 + Real.log 19 := by
    rw [show (133 : ℝ) = (7 : ℝ) * (19 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h7 := log7_45; have h19 := log19_45;
  unfold SCALE45 at h7 h19 ⊢
  constructor <;> linarith [h7.1, h7.2, h19.1, h19.2]

/-- Certified 45-digit bracket for `Real.log 135` (composite decomposition). -/
theorem log135_45 :
    ((4905274778438429448786495043993764753468073019 : ℝ) / (SCALE45 : ℝ)) < Real.log 135 ∧ Real.log 135 < ((4905274778438429448786495043993764753468073031 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (135 : ℝ) = 3 * Real.log 3 + Real.log 5 := by
    rw [show (135 : ℝ) = ((3 : ℝ) ^ 3) * (5 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h3 := log3_45; have h5 := log5_45;
  unfold SCALE45 at h3 h5 ⊢
  constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]

/-- Certified 45-digit bracket for `Real.log 141` (composite decomposition). -/
theorem log141_45 :
    ((4948759890378168278216195906694699413543541055 : ℝ) / (SCALE45 : ℝ)) < Real.log 141 ∧ Real.log 141 < ((4948759890378168278216195906694699413543541064 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (141 : ℝ) = Real.log 3 + Real.log 47 := by
    rw [show (141 : ℝ) = (3 : ℝ) * (47 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h3 := log3_45; have h47 := log47_45;
  unfold SCALE45 at h3 h47 ⊢
  constructor <;> linarith [h3.1, h3.2, h47.1, h47.2]

/-- Certified 45-digit bracket for `Real.log 143` (composite decomposition). -/
theorem log143_45 :
    ((4962844630259907280115431019530447904626974790 : ℝ) / (SCALE45 : ℝ)) < Real.log 143 ∧ Real.log 143 < ((4962844630259907280115431019530447904626974805 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (143 : ℝ) = Real.log 11 + Real.log 13 := by
    rw [show (143 : ℝ) = (11 : ℝ) * (13 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h11 := log11_45; have h13 := log13_45;
  unfold SCALE45 at h11 h13 ⊢
  constructor <;> linarith [h11.1, h11.2, h13.1, h13.2]

/-- Certified 45-digit bracket for `Real.log 145` (composite decomposition). -/
theorem log145_45 :
    ((4976733742420574401784031365588099245020114255 : ℝ) / (SCALE45 : ℝ)) < Real.log 145 ∧ Real.log 145 < ((4976733742420574401784031365588099245020114275 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (145 : ℝ) = Real.log 5 + Real.log 29 := by
    rw [show (145 : ℝ) = (5 : ℝ) * (29 : ℝ) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h5 := log5_45; have h29 := log29_45;
  unfold SCALE45 at h5 h29 ⊢
  constructor <;> linarith [h5.1, h5.2, h29.1, h29.2]

/-- Certified 45-digit bracket for `Real.log 147` (composite decomposition). -/
theorem log147_45 :
    ((4990432586778736301605950723808885163921660007 : ℝ) / (SCALE45 : ℝ)) < Real.log 147 ∧ Real.log 147 < ((4990432586778736301605950723808885163921660022 : ℝ) / (SCALE45 : ℝ)) := by
  have hc : Real.log (147 : ℝ) = Real.log 3 + 2 * Real.log 7 := by
    rw [show (147 : ℝ) = (3 : ℝ) * ((7 : ℝ) ^ 2) by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have h3 := log3_45; have h7 := log7_45;
  unfold SCALE45 at h3 h7 ⊢
  constructor <;> linarith [h3.1, h3.2, h7.1, h7.2]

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

private theorem fp_ratio_13 :
    ((3700439718141 : ℝ) / (FP_SCALE : ℝ)) < Real.log 13 / Real.log 2 ∧
      Real.log 13 / Real.log 2 < ((3700439718142 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log13_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_17 :
    ((4087462841250 : ℝ) / (FP_SCALE : ℝ)) < Real.log 17 / Real.log 2 ∧
      Real.log 17 / Real.log 2 < ((4087462841251 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log17_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_103 :
    ((6686500527183 : ℝ) / (FP_SCALE : ℝ)) < Real.log 103 / Real.log 2 ∧
      Real.log 103 / Real.log 2 < ((6686500527184 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log103_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_105 :
    ((6714245517666 : ℝ) / (FP_SCALE : ℝ)) < Real.log 105 / Real.log 2 ∧
      Real.log 105 / Real.log 2 < ((6714245517667 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log105_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_107 :
    ((6741466986401 : ℝ) / (FP_SCALE : ℝ)) < Real.log 107 / Real.log 2 ∧
      Real.log 107 / Real.log 2 < ((6741466986402 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log107_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_109 :
    ((6768184324776 : ℝ) / (FP_SCALE : ℝ)) < Real.log 109 / Real.log 2 ∧
      Real.log 109 / Real.log 2 < ((6768184324777 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log109_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_111 :
    ((6794415866350 : ℝ) / (FP_SCALE : ℝ)) < Real.log 111 / Real.log 2 ∧
      Real.log 111 / Real.log 2 < ((6794415866351 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log111_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_113 :
    ((6820178962415 : ℝ) / (FP_SCALE : ℝ)) < Real.log 113 / Real.log 2 ∧
      Real.log 113 / Real.log 2 < ((6820178962416 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log113_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_115 :
    ((6845490050944 : ℝ) / (FP_SCALE : ℝ)) < Real.log 115 / Real.log 2 ∧
      Real.log 115 / Real.log 2 < ((6845490050945 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log115_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_117 :
    ((6870364719583 : ℝ) / (FP_SCALE : ℝ)) < Real.log 117 / Real.log 2 ∧
      Real.log 117 / Real.log 2 < ((6870364719584 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log117_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_119 :
    ((6894817763307 : ℝ) / (FP_SCALE : ℝ)) < Real.log 119 / Real.log 2 ∧
      Real.log 119 / Real.log 2 < ((6894817763308 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log119_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_121 :
    ((6918863237274 : ℝ) / (FP_SCALE : ℝ)) < Real.log 121 / Real.log 2 ∧
      Real.log 121 / Real.log 2 < ((6918863237275 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log121_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_123 :
    ((6942514505339 : ℝ) / (FP_SCALE : ℝ)) < Real.log 123 / Real.log 2 ∧
      Real.log 123 / Real.log 2 < ((6942514505340 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log123_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_125 :
    ((6965784284662 : ℝ) / (FP_SCALE : ℝ)) < Real.log 125 / Real.log 2 ∧
      Real.log 125 / Real.log 2 < ((6965784284663 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log125_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_127 :
    ((6988684686772 : ℝ) / (FP_SCALE : ℝ)) < Real.log 127 / Real.log 2 ∧
      Real.log 127 / Real.log 2 < ((6988684686773 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log127_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_129 :
    ((7011227255423 : ℝ) / (FP_SCALE : ℝ)) < Real.log 129 / Real.log 2 ∧
      Real.log 129 / Real.log 2 < ((7011227255424 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log129_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_131 :
    ((7033423001537 : ℝ) / (FP_SCALE : ℝ)) < Real.log 131 / Real.log 2 ∧
      Real.log 131 / Real.log 2 < ((7033423001538 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log131_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_133 :
    ((7055282435501 : ℝ) / (FP_SCALE : ℝ)) < Real.log 133 / Real.log 2 ∧
      Real.log 133 / Real.log 2 < ((7055282435502 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log133_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_135 :
    ((7076815597050 : ℝ) / (FP_SCALE : ℝ)) < Real.log 135 / Real.log 2 ∧
      Real.log 135 / Real.log 2 < ((7076815597051 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log135_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_137 :
    ((7098032082960 : ℝ) / (FP_SCALE : ℝ)) < Real.log 137 / Real.log 2 ∧
      Real.log 137 / Real.log 2 < ((7098032082961 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log137_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_139 :
    ((7118941072723 : ℝ) / (FP_SCALE : ℝ)) < Real.log 139 / Real.log 2 ∧
      Real.log 139 / Real.log 2 < ((7118941072724 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log139_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_141 :
    ((7139551352398 : ℝ) / (FP_SCALE : ℝ)) < Real.log 141 / Real.log 2 ∧
      Real.log 141 / Real.log 2 < ((7139551352399 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log141_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_143 :
    ((7159871336778 : ℝ) / (FP_SCALE : ℝ)) < Real.log 143 / Real.log 2 ∧
      Real.log 143 / Real.log 2 < ((7159871336779 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log143_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_145 :
    ((7179909090014 : ℝ) / (FP_SCALE : ℝ)) < Real.log 145 / Real.log 2 ∧
      Real.log 145 / Real.log 2 < ((7179909090015 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log145_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_147 :
    ((7199672344836 : ℝ) / (FP_SCALE : ℝ)) < Real.log 147 / Real.log 2 ∧
      Real.log 147 / Real.log 2 < ((7199672344837 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log147_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_149 :
    ((7219168520462 : ℝ) / (FP_SCALE : ℝ)) < Real.log 149 / Real.log 2 ∧
      Real.log 149 / Real.log 2 < ((7219168520463 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log149_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

private theorem fp_ratio_151 :
    ((7238404739325 : ℝ) / (FP_SCALE : ℝ)) < Real.log 151 / Real.log 2 ∧
      Real.log 151 / Real.log 2 < ((7238404739326 : ℝ) / (FP_SCALE : ℝ)) :=
  fp_ratio_of_45_loc log151_45 (by unfold FP_SCALE; decide) (by unfold FP_SCALE; decide)

end SharedHelpers

/-! ## §1a. Elementary `1 ≤ C.K ≤ 305` Odd-Step Elimination (`3x ± 1`, ZERO Rhin / ZERO Baker / ZERO PNT) -/

section ElementaryOddStepThreeXOne

/-- Valley-count-independent fast fuel-indexed Syracuse minimum-drop verifier for `3x ± 1`. -/
def syrMinDropFuel (bPos : Bool) (x₀ : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, cur =>
      let y := match bPos with | true => 3 * cur + 1 | false => 3 * cur - 1
      let q := y / 2
      match Nat.beq (q % 2) 1 with
      | true => syrMinDropFuel bPos x₀ f q
      | false =>
          let q2 := q / 2
          match Nat.beq (q2 % 2) 1 with
          | true =>
              match Nat.ble q2 x₀ with
              | true => Nat.blt q2 x₀
              | false => syrMinDropFuel bPos x₀ f q2
          | false =>
              let q3 := q2 / 2
              match Nat.beq (q3 % 2) 1 with
              | true =>
                  match Nat.ble q3 x₀ with
                  | true => Nat.blt q3 x₀
                  | false => syrMinDropFuel bPos x₀ f q3
              | false =>
                  let nxt := strip2FastDrop 5 (q3 / 2)
                  match Nat.beq (nxt % 2) 0 with
                  | true => false
                  | false =>
                      match Nat.ble nxt x₀ with
                      | true => Nat.blt nxt x₀
                      | false => syrMinDropFuel bPos x₀ f nxt

/-- Balanced-binary `O(d)` minimum-valley verifier built atop `syrMinDropFuel`. -/
def checkOddMinTreeFuel (bPos skip3 exclNeg : Bool) (fuel : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, start, count =>
      if count = 0 then true
      else if skip3 && (start % 3 = 0) then true
      else if exclNeg && (Nat.beq start 5 || Nat.beq start 17) then true
      else syrMinDropFuel bPos start fuel start
  | d + 1, start, count =>
      if count ≤ 1 then
        if count = 0 then true
        else if skip3 && (start % 3 = 0) then true
        else if exclNeg && (Nat.beq start 5 || Nat.beq start 17) then true
        else syrMinDropFuel bPos start fuel start
      else
        let half := count / 2
        checkOddMinTreeFuel bPos skip3 exclNeg fuel d start half &&
        checkOddMinTreeFuel bPos skip3 exclNeg fuel d (start + 2 * half) (count - half)

private theorem syrMinDropBranch_contra {m f : ℕ} {b : ℤ}
    (C : AxbMCycle 3 b m) (i₀ i : Fin m) (hmin : ∀ k, C.t i₀ ≤ C.t k)
    (j v nxt : ℕ) (hj : j < C.k i) (hodd_nx : nxt % 2 = 1) (hv2 : 2 ≤ v)
    (hfac : 2 * compStepPM 3 b (compIterPM 3 b j (C.t i)) = 2 ^ v * nxt)
    (hbranch : (match Nat.ble nxt (C.t i₀) with
        | true => Nat.blt nxt (C.t i₀)
        | false => syrMinDropFuel (decide (b = 1)) (C.t i₀) f nxt) = true)
    (ih : ∀ {i' : Fin m} {j' : ℕ}, j' < C.k i' →
        syrMinDropFuel (decide (b = 1)) (C.t i₀) f (compIterPM 3 b j' (C.t i')) = false) :
    False := by
  have hv1 : v - 1 + 1 = v := by omega
  have hpow : 2 ^ v = 2 * 2 ^ (v - 1) := by conv_lhs => rw [← hv1, pow_succ']
  rw [hpow, mul_assoc] at hfac
  have hstep_eq : compStepPM 3 b (compIterPM 3 b j (C.t i)) = 2 ^ (v - 1) * nxt := by omega
  have hstep_ev : compStepPM 3 b (compIterPM 3 b j (C.t i)) % 2 = 0 := by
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
    dsimp only at hbranch
    have hih := ih (i' := nextIdx C.hm i) (j' := 0) (C.hk_pos _)
    rw [compIterPM_zero, ← hnxt_eq] at hih
    rw [hih] at hbranch
    cases hbranch
  · rw [hble] at hbranch
    have hle : nxt ≤ C.t i₀ := Nat.le_of_ble_eq_true hble
    have hlt : nxt + 1 ≤ C.t i₀ := Nat.le_of_ble_eq_true hbranch
    omega

private theorem syrMinDropFuel_sound_gen {m : ℕ} {b : ℤ} {bPos : Bool}
    (hb : (bPos = true ∧ b = 1) ∨ (bPos = false ∧ b = -1))
    (C : AxbMCycle 3 b m) (i₀ : Fin m) (hmin : ∀ k, C.t i₀ ≤ C.t k) :
    ∀ (fuel : ℕ) {i : Fin m} {j : ℕ}, j < C.k i →
      syrMinDropFuel bPos (C.t i₀) fuel (compIterPM 3 b j (C.t i)) = false := by
  have hb_sym : b = 1 ∨ b = -1 := by rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hb_dec : bPos = decide (b = 1) := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  subst hb_dec
  intro fuel
  induction fuel with
  | zero => intro i j _; rfl
  | succ f ih =>
    intro i j hj
    set cur := compIterPM 3 b j (C.t i)
    have hodd_cur : cur % 2 = 1 := C.hodd i j hj
    have hstep := compStepPM_odd_int (q := 3) (by decide) hodd_cur hb_sym
    have hcur_ge_ti : C.t i ≤ cur := by
      have hinc : ∀ r ≤ C.k i, C.t i ≤ compIterPM 3 b r (C.t i) := by
        intro r hr
        induction r with
        | zero => simp [compIterPM_zero]
        | succ r ihr =>
          have hrodd := C.hodd i r (by omega)
          have hprev := ihr (by omega)
          have hrpos : 1 ≤ compIterPM 3 b r (C.t i) := le_trans (C.ht_pos i) hprev
          rw [compIterPM_succ]
          rcases hb with ⟨_, h1⟩ | ⟨_, hm1⟩
          · subst h1; have hst := compStepPM_odd_int (q := 3) (by decide) hrodd (Or.inl rfl); omega
          · subst hm1; have hst := compStepPM_odd_int (q := 3) (by decide) hrodd (Or.inr rfl); omega
      exact hinc j (le_of_lt hj)
    have h1c : 1 ≤ 3 * cur := Nat.mul_pos (by decide) (le_trans (C.ht_pos i) hcur_ge_ti)
    have hy_val : 2 * compStepPM 3 b cur = (match decide (b = 1) with | true => 3 * cur + 1 | false => 3 * cur - 1) := by
      rcases hb with ⟨_, h1⟩ | ⟨_, hm1⟩
      · subst h1; simp only [decide_true]; zify at *; linarith
      · subst hm1; simp only [show ¬ ((-1 : ℤ) = 1) by decide, decide_false]
        zify [h1c] at *; linarith
    by_contra htrue
    have htru : syrMinDropFuel (decide (b = 1)) (C.t i₀) (f + 1) cur = true := by
      cases h : syrMinDropFuel (decide (b = 1)) (C.t i₀) (f + 1) cur
      · contradiction
      · rfl
    dsimp only [syrMinDropFuel] at htru
    rw [← hy_val] at htru
    set q := (2 * compStepPM 3 b cur) / 2
    have hq_eq : q = compStepPM 3 b cur := Nat.mul_div_right _ (by decide)
    cases hq1 : Nat.beq (q % 2) 1
    · rw [hq1] at htru; dsimp only at htru
      have hq_ev : q % 2 = 0 := by have := Nat.ne_of_beq_eq_false hq1; omega
      set q2 := q / 2
      have hq_mul : q = 2 * q2 := by omega
      cases hq2 : Nat.beq (q2 % 2) 1
      · rw [hq2] at htru; dsimp only at htru
        have hq2_ev : q2 % 2 = 0 := by have := Nat.ne_of_beq_eq_false hq2; omega
        set q3 := q2 / 2
        have hq2_mul : q2 = 2 * q3 := by omega
        cases hq3 : Nat.beq (q3 % 2) 1
        · rw [hq3] at htru; dsimp only at htru
          have hq3_ev : q3 % 2 = 0 := by have := Nat.ne_of_beq_eq_false hq3; omega
          set q4 := q3 / 2
          have hq3_mul : q3 = 2 * q4 := by omega
          set nxt := strip2FastDrop 5 q4
          obtain ⟨vs, hvs⟩ := strip2FastDrop_spec 5 q4
          cases hnx0 : Nat.beq (nxt % 2) 0
          · rw [hnx0] at htru; dsimp only at htru
            have hnx_odd : nxt % 2 = 1 := by have := Nat.ne_of_beq_eq_false hnx0; omega
            have hfac : 2 * compStepPM 3 b cur = 2 ^ (4 + vs) * nxt := by
              calc 2 * compStepPM 3 b cur = 2 * q := by rw [hq_eq]
                _ = 4 * q2 := by rw [hq_mul]; ring
                _ = 8 * q3 := by rw [hq2_mul]; ring
                _ = 8 * (2 * (2 ^ vs * nxt)) := by rw [hq3_mul, hvs]
                _ = 2 ^ (4 + vs) * nxt := by rw [pow_add]; ring
            exact syrMinDropBranch_contra C i₀ i hmin j (4 + vs) nxt hj
              hnx_odd (by omega) hfac htru (fun {i' j'} h1 => ih h1)
          · rw [hnx0] at htru; cases htru
        · rw [hq3] at htru; dsimp only at htru
          have hq3_odd : q3 % 2 = 1 := Nat.eq_of_beq_eq_true hq3
          have hfac : 2 * compStepPM 3 b cur = 2 ^ 3 * q3 := by
            calc 2 * compStepPM 3 b cur = 2 * q := by rw [hq_eq]
              _ = 4 * q2 := by rw [hq_mul]; ring
              _ = 2 ^ 3 * q3 := by rw [hq2_mul]; ring
          exact syrMinDropBranch_contra C i₀ i hmin j 3 q3 hj
            hq3_odd (by omega) hfac htru (fun {i' j'} h1 => ih h1)
      · rw [hq2] at htru; dsimp only at htru
        have hq2_odd : q2 % 2 = 1 := Nat.eq_of_beq_eq_true hq2
        have hfac : 2 * compStepPM 3 b cur = 2 ^ 2 * q2 := by rw [← hq_eq, hq_mul]; ring
        exact syrMinDropBranch_contra C i₀ i hmin j 2 q2 hj
          hq2_odd (by omega) hfac htru (fun {i' j'} h1 => ih h1)
    · rw [hq1] at htru; dsimp only at htru
      have hq_odd : compStepPM 3 b cur % 2 = 1 := by rw [← hq_eq]; exact Nat.eq_of_beq_eq_true hq1
      have hj1 : j + 1 < C.k i := by
        by_contra hne
        have heq : j + 1 = C.k i := by omega
        have hev := C.heven i (C.k i) (le_refl _) (by have := C.hl_pos i; omega)
        rw [← heq, compIterPM_succ] at hev
        change compStepPM 3 b cur % 2 = 0 at hev
        omega
      have hih := ih (i := i) (j := j + 1) hj1
      rw [compIterPM_succ, ← hq_eq] at hih
      rw [hih] at htru
      cases htru

/-- Valley-count-independent soundness of `syrMinDropFuel` for `3x ± 1`. -/
theorem syrMinDropFuel_sound {m fuel : ℕ} {b : ℤ} {bPos : Bool}
    (hb : (bPos = true ∧ b = 1) ∨ (bPos = false ∧ b = -1))
    (C : AxbMCycle 3 b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hchk : syrMinDropFuel bPos (C.t i₀) fuel (C.t i₀) = true) : False := by
  have hfalse := syrMinDropFuel_sound_gen hb C i₀ hmin fuel (i := i₀) (j := 0) (C.hk_pos i₀)
  rw [compIterPM_zero] at hfalse
  rw [hfalse] at hchk
  cases hchk

private theorem checkOddMinTreeFuel_mem {bPos skip3 exclNeg : Bool} {fuel : ℕ} :
    ∀ (d start count x : ℕ),
      count ≤ 2 ^ d →
      checkOddMinTreeFuel bPos skip3 exclNeg fuel d start count = true →
      start % 2 = 1 → x % 2 = 1 →
      (skip3 = false ∨ ¬ (3 ∣ x)) →
      (exclNeg = false ∨ (x ≠ 5 ∧ x ≠ 17)) →
      start ≤ x → x < start + 2 * count →
      syrMinDropFuel bPos x fuel x = true := by
  intro d
  induction d with
  | zero =>
    intro start count x hcnt hchk hs_odd hx_odd hsk hex hlo hhi
    have hc1 : count = 1 := by omega
    have hx : x = start := by omega
    subst hc1; subst hx
    simp only [checkOddMinTreeFuel, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hchk
    rcases hsk with rfl | hndvd
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hchk
      rcases hex with rfl | ⟨h5, h17⟩
      · simpa using hchk
      · have h5f : Nat.beq x 5 = false := by cases h : Nat.beq x 5; rfl; exact absurd (Nat.eq_of_beq_eq_true h) h5
        have h17f : Nat.beq x 17 = false := by cases h : Nat.beq x 17; rfl; exact absurd (Nat.eq_of_beq_eq_true h) h17
        simp only [h5f, h17f, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hchk
        exact hchk
    · have hf : decide (x % 3 = 0) = false :=
        decide_eq_false (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
      simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hchk
      rcases hex with rfl | ⟨h5, h17⟩
      · simpa using hchk
      · have h5f : Nat.beq x 5 = false := by cases h : Nat.beq x 5; rfl; exact absurd (Nat.eq_of_beq_eq_true h) h5
        have h17f : Nat.beq x 17 = false := by cases h : Nat.beq x 17; rfl; exact absurd (Nat.eq_of_beq_eq_true h) h17
        simp only [h5f, h17f, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hchk
        exact hchk
  | succ d ih =>
    intro start count x hcnt hchk hs_odd hx_odd hsk hex hlo hhi
    simp only [checkOddMinTreeFuel] at hchk
    by_cases hc1 : count ≤ 1
    · have hceq : count = 1 := by omega
      have hx : x = start := by omega
      subst hceq; subst hx
      simp only [hc1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] at hchk
      rcases hsk with rfl | hndvd
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hchk
        rcases hex with rfl | ⟨h5, h17⟩
        · simpa using hchk
        · have h5f : Nat.beq x 5 = false := by cases h : Nat.beq x 5; rfl; exact absurd (Nat.eq_of_beq_eq_true h) h5
          have h17f : Nat.beq x 17 = false := by cases h : Nat.beq x 17; rfl; exact absurd (Nat.eq_of_beq_eq_true h) h17
          simp only [h5f, h17f, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hchk
          exact hchk
      · have hf : decide (x % 3 = 0) = false :=
          decide_eq_false (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
        simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hchk
        rcases hex with rfl | ⟨h5, h17⟩
        · simpa using hchk
        · have h5f : Nat.beq x 5 = false := by cases h : Nat.beq x 5; rfl; exact absurd (Nat.eq_of_beq_eq_true h) h5
          have h17f : Nat.beq x 17 = false := by cases h : Nat.beq x 17; rfl; exact absurd (Nat.eq_of_beq_eq_true h) h17
          simp only [h5f, h17f, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hchk
          exact hchk
    · simp only [hc1, ↓reduceIte, Bool.and_eq_true] at hchk
      set half := count / 2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      by_cases hx_lt : x < start + 2 * half
      · exact ih start half x (by omega) hchk.1 hs_odd hx_odd hsk hex hlo hx_lt
      · exact ih (start + 2 * half) (count - half) x (by omega) hchk.2
          (by omega) hx_odd hsk hex (by omega) (by omega)

private theorem oddMinDropFuel_step {bPos skip3 exclNeg : Bool} {fuel d lo cnt hi : ℕ}
    (hcnt : cnt ≤ 2 ^ d) (hlo_odd : lo % 2 = 1)
    (hchk : checkOddMinTreeFuel bPos skip3 exclNeg fuel d lo cnt = true)
    (hrest : ∀ x, x % 2 = 1 → (skip3 = false ∨ ¬ (3 ∣ x)) → (exclNeg = false ∨ (x ≠ 5 ∧ x ≠ 17)) →
      lo + 2 * cnt ≤ x → x < hi → syrMinDropFuel bPos x fuel x = true)
    (x : ℕ) (hx_odd : x % 2 = 1) (hsk : skip3 = false ∨ ¬ (3 ∣ x))
    (hex : exclNeg = false ∨ (x ≠ 5 ∧ x ≠ 17)) (hlo : lo ≤ x) (hhi : x < hi) :
    syrMinDropFuel bPos x fuel x = true := by
  by_cases hx : x < lo + 2 * cnt
  · exact checkOddMinTreeFuel_mem d lo cnt x hcnt hchk hlo_odd hx_odd hsk hex hlo hx
  · exact hrest x hx_odd hsk hex (by omega) hhi

/-- **Exact Pure-`ℕ` Odd-Step Product Identity (`3x + 1`)** across all `C.K` odd iterates. -/
theorem cycle_odd_product_eq_plus {m : ℕ} (C : AxbMCycle 3 1 m) :
    (∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), (3 * compIterPM 3 1 j (C.t i) + 1)) =
      2 ^ C.S * (∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 1 j (C.t i)) := by
  have hblk : ∀ i : Fin m,
      C.t i * (∏ j ∈ Finset.range (C.k i), (3 * compIterPM 3 1 j (C.t i) + 1)) =
        2 ^ (C.k i + C.l i) * C.t (nextIdx C.hm i) *
          (∏ j ∈ Finset.range (C.k i), compIterPM 3 1 j (C.t i)) := by
    intro i
    have hind : ∀ r ≤ C.k i,
        C.t i * (∏ j ∈ Finset.range r, (3 * compIterPM 3 1 j (C.t i) + 1)) =
          2 ^ r * compIterPM 3 1 r (C.t i) *
            (∏ j ∈ Finset.range r, compIterPM 3 1 j (C.t i)) := by
      intro r hr
      induction r with
      | zero => simp [compIterPM_zero]
      | succ r ih =>
        have hprev := ih (by omega)
        have hstep := compStepPM_odd_int (q := 3) (by decide) (C.hodd i r (by omega)) (Or.inl rfl)
        have hstepN : 2 * compIterPM 3 1 (r + 1) (C.t i) = 3 * compIterPM 3 1 r (C.t i) + 1 := by
          rw [compIterPM_succ]; zify at *; linarith
        rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, hprev, ← hstepN, pow_succ']
        ring
    have heq := hind (C.k i) (le_refl _)
    rw [C.peak_eq_pow_mul_next i] at heq
    rw [pow_add]
    calc C.t i * ∏ j ∈ Finset.range (C.k i), (3 * compIterPM 3 1 j (C.t i) + 1)
        = 2 ^ C.k i * (2 ^ C.l i * C.t (nextIdx C.hm i)) *
            ∏ j ∈ Finset.range (C.k i), compIterPM 3 1 j (C.t i) := heq
      _ = 2 ^ C.k i * 2 ^ C.l i * C.t (nextIdx C.hm i) *
            ∏ j ∈ Finset.range (C.k i), compIterPM 3 1 j (C.t i) := by ring
  have hprod : ∏ i : Fin m, (C.t i * ∏ j ∈ Finset.range (C.k i), (3 * compIterPM 3 1 j (C.t i) + 1)) =
      ∏ i : Fin m, (2 ^ (C.k i + C.l i) * C.t (nextIdx C.hm i) *
        ∏ j ∈ Finset.range (C.k i), compIterPM 3 1 j (C.t i)) :=
    Finset.prod_congr rfl (fun i _ => hblk i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  have hpow2S : ∏ i : Fin m, 2 ^ (C.k i + C.l i) = 2 ^ C.S := by
    rw [Finset.prod_pow_eq_pow_sum, ← C.S_eq_sum]
  have hprod_t : ∏ i : Fin m, C.t (nextIdx C.hm i) = ∏ i : Fin m, C.t i :=
    Fintype.prod_bijective _ (nextIdx_bijective C.hm) _ _ (fun _ => rfl)
  rw [hpow2S, hprod_t] at hprod
  have hpos_t : 0 < ∏ i : Fin m, C.t i := Finset.prod_pos (fun i _ => C.ht_pos i)
  have hmul : (∏ i : Fin m, C.t i) *
      (∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), (3 * compIterPM 3 1 j (C.t i) + 1)) =
      (∏ i : Fin m, C.t i) *
      (2 ^ C.S * ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 1 j (C.t i)) := by
    calc (∏ i : Fin m, C.t i) * _ = _ := hprod
      _ = (∏ i : Fin m, C.t i) *
            (2 ^ C.S * ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 1 j (C.t i)) := by ring
  exact Nat.eq_of_mul_eq_mul_left hpos_t hmul

private theorem compIterPM_three_ge_self {m : ℕ} {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 3 b m) (i : Fin m) :
    ∀ j ≤ C.k i, C.t i ≤ compIterPM 3 b j (C.t i) := by
  intro j hj
  induction j with
  | zero => simp [compIterPM_zero]
  | succ j ih =>
    have hprev := ih (by omega)
    have hpos := le_trans (C.ht_pos i) hprev
    have hstep := compStepPM_odd_int (q := 3) (by decide) (C.hodd i j (by omega)) hb
    rw [compIterPM_succ]
    rcases hb with rfl | rfl <;> omega

/-- **Exact Pure-`ℕ` Odd-Step Product Identity (`3x - 1`)** across all `C.K` odd iterates. -/
theorem cycle_odd_product_eq_minus {m : ℕ} (C : AxbMCycle 3 (-1) m) :
    (∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), (3 * compIterPM 3 (-1) j (C.t i) - 1)) =
      2 ^ C.S * (∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 (-1) j (C.t i)) := by
  have hblk : ∀ i : Fin m,
      C.t i * (∏ j ∈ Finset.range (C.k i), (3 * compIterPM 3 (-1) j (C.t i) - 1)) =
        2 ^ (C.k i + C.l i) * C.t (nextIdx C.hm i) *
          (∏ j ∈ Finset.range (C.k i), compIterPM 3 (-1) j (C.t i)) := by
    intro i
    have hind : ∀ r ≤ C.k i,
        C.t i * (∏ j ∈ Finset.range r, (3 * compIterPM 3 (-1) j (C.t i) - 1)) =
          2 ^ r * compIterPM 3 (-1) r (C.t i) *
            (∏ j ∈ Finset.range r, compIterPM 3 (-1) j (C.t i)) := by
      intro r hr
      induction r with
      | zero => simp [compIterPM_zero]
      | succ r ih =>
        have hprev := ih (by omega)
        have h1 : 1 ≤ 3 * compIterPM 3 (-1) r (C.t i) := by
          have := le_trans (C.ht_pos i) (compIterPM_three_ge_self (Or.inr rfl) C i r (by omega)); omega
        have hstep := compStepPM_odd_int (q := 3) (by decide) (C.hodd i r (by omega)) (Or.inr rfl)
        have hstepN : 2 * compIterPM 3 (-1) (r + 1) (C.t i) = 3 * compIterPM 3 (-1) r (C.t i) - 1 := by
          rw [compIterPM_succ]; zify [h1] at *; linarith
        rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, hprev, ← hstepN, pow_succ']
        ring
    have heq := hind (C.k i) (le_refl _)
    rw [C.peak_eq_pow_mul_next i] at heq
    rw [pow_add]
    calc C.t i * ∏ j ∈ Finset.range (C.k i), (3 * compIterPM 3 (-1) j (C.t i) - 1)
        = 2 ^ C.k i * (2 ^ C.l i * C.t (nextIdx C.hm i)) *
            ∏ j ∈ Finset.range (C.k i), compIterPM 3 (-1) j (C.t i) := heq
      _ = 2 ^ C.k i * 2 ^ C.l i * C.t (nextIdx C.hm i) *
            ∏ j ∈ Finset.range (C.k i), compIterPM 3 (-1) j (C.t i) := by ring
  have hprod : ∏ i : Fin m, (C.t i * ∏ j ∈ Finset.range (C.k i), (3 * compIterPM 3 (-1) j (C.t i) - 1)) =
      ∏ i : Fin m, (2 ^ (C.k i + C.l i) * C.t (nextIdx C.hm i) *
        ∏ j ∈ Finset.range (C.k i), compIterPM 3 (-1) j (C.t i)) :=
    Finset.prod_congr rfl (fun i _ => hblk i)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  have hpow2S : ∏ i : Fin m, 2 ^ (C.k i + C.l i) = 2 ^ C.S := by
    rw [Finset.prod_pow_eq_pow_sum, ← C.S_eq_sum]
  have hprod_t : ∏ i : Fin m, C.t (nextIdx C.hm i) = ∏ i : Fin m, C.t i :=
    Fintype.prod_bijective _ (nextIdx_bijective C.hm) _ _ (fun _ => rfl)
  rw [hpow2S, hprod_t] at hprod
  have hpos_t : 0 < ∏ i : Fin m, C.t i := Finset.prod_pos (fun i _ => C.ht_pos i)
  have hmul : (∏ i : Fin m, C.t i) *
      (∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), (3 * compIterPM 3 (-1) j (C.t i) - 1)) =
      (∏ i : Fin m, C.t i) *
      (2 ^ C.S * ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 (-1) j (C.t i)) := by
    calc (∏ i : Fin m, C.t i) * _ = _ := hprod
      _ = (∏ i : Fin m, C.t i) *
            (2 ^ C.S * ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 (-1) j (C.t i)) := by ring
  exact Nat.eq_of_mul_eq_mul_left hpos_t hmul

/-- **Elementary `3x + 1` Odd-Step Power-Product Barrier**:
If `B ≤ C.t i` for all `i`, `2^{K₀} ≤ 2 * 3^{C.K}`, and `(3*B + 1)^{C.K} < 2^{K₀} * B^{C.K}`, then `False`. -/
theorem elementary_3x_plus_1_odd_step_barrier {m B K₀ : ℕ} (C : AxbMCycle 3 1 m)
    (hB : ∀ i, B ≤ C.t i) (hle3 : 2 ^ K₀ ≤ 2 * 3 ^ C.K)
    (hcut : (3 * B + 1) ^ C.K < 2 ^ K₀ * B ^ C.K) : False := by
  have hge : ∀ i : Fin m, ∀ j ∈ Finset.range (C.k i), B ≤ compIterPM 3 1 j (C.t i) :=
    fun i j hj => le_trans (hB i) (compIterPM_three_ge_self (Or.inl rfl) C i j (le_of_lt (Finset.mem_range.mp hj)))
  have hP_pos : 0 < ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 1 j (C.t i) :=
    Finset.prod_pos (fun i _ => Finset.prod_pos (fun j hj =>
      lt_of_lt_of_le (C.ht_pos i) (compIterPM_three_ge_self (Or.inl rfl) C i j (le_of_lt (Finset.mem_range.mp hj)))))
  have hmul_le : ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), (B * (3 * compIterPM 3 1 j (C.t i) + 1)) ≤
      ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), ((3 * B + 1) * compIterPM 3 1 j (C.t i)) := by
    refine Finset.prod_le_prod (fun i _ => Finset.prod_le_prod (fun j hj => ?_))
    have hx := hge i j hj
    nlinarith
  have hBpow : ∏ i : Fin m, ∏ _j ∈ Finset.range (C.k i), B = B ^ C.K := by
    simp only [Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum]; rfl
  have haBpow : ∏ i : Fin m, ∏ _j ∈ Finset.range (C.k i), (3 * B + 1) = (3 * B + 1) ^ C.K := by
    simp only [Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum]; rfl
  simp only [Finset.prod_mul_distrib] at hmul_le
  rw [hBpow, haBpow, cycle_odd_product_eq_plus] at hmul_le
  have hpow_le : B ^ C.K * 2 ^ C.S ≤ (3 * B + 1) ^ C.K := by
    have h1 : (B ^ C.K * 2 ^ C.S) *
        (∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 1 j (C.t i)) ≤
        (3 * B + 1) ^ C.K *
        (∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 1 j (C.t i)) := by
      calc (B ^ C.K * 2 ^ C.S) * _ = B ^ C.K * (2 ^ C.S * _) := by ring
        _ ≤ _ := hmul_le
    exact Nat.le_of_mul_le_mul_right h1 hP_pos
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h3lt2S := (three_plus_product_and_linear_form C i₀ hmin).1
  have h2pow_lt : 2 ^ K₀ < 2 ^ (C.S + 1) := by
    calc 2 ^ K₀ ≤ 2 * 3 ^ C.K := hle3
      _ < 2 * 2 ^ C.S := Nat.mul_lt_mul_of_pos_left h3lt2S (by decide)
      _ = 2 ^ (C.S + 1) := by rw [pow_succ']
  have hK0_le_S : K₀ ≤ C.S := by
    have : K₀ < C.S + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2pow_lt
    omega
  have h2_le_2 : 2 ^ K₀ ≤ 2 ^ C.S := Nat.pow_le_pow_right (by decide) hK0_le_S
  have hcontra : 2 ^ K₀ * B ^ C.K ≤ (3 * B + 1) ^ C.K := by
    calc 2 ^ K₀ * B ^ C.K ≤ 2 ^ C.S * B ^ C.K := Nat.mul_le_mul_right _ h2_le_2
      _ = B ^ C.K * 2 ^ C.S := by ring
      _ ≤ (3 * B + 1) ^ C.K := hpow_le
  omega

/-- **Elementary `3x - 1` Odd-Step Power-Product Barrier**:
If `1 ≤ B ≤ C.t i` for all `i`, `3^{C.K} < 2 * 2^{K₁}`, and `2^{K₁} * B^{C.K} < (3*B - 1)^{C.K}`, then `False`. -/
theorem elementary_3x_minus_1_odd_step_barrier {m B K₁ : ℕ} (C : AxbMCycle 3 (-1) m)
    (hBpos : 1 ≤ B) (hB : ∀ i, B ≤ C.t i) (h3lt : 3 ^ C.K < 2 * 2 ^ K₁)
    (hcut : 2 ^ K₁ * B ^ C.K < (3 * B - 1) ^ C.K) : False := by
  have hge : ∀ i : Fin m, ∀ j ∈ Finset.range (C.k i), B ≤ compIterPM 3 (-1) j (C.t i) :=
    fun i j hj => le_trans (hB i) (compIterPM_three_ge_self (Or.inr rfl) C i j (le_of_lt (Finset.mem_range.mp hj)))
  have hP_pos : 0 < ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 (-1) j (C.t i) :=
    Finset.prod_pos (fun i _ => Finset.prod_pos (fun j hj =>
      lt_of_lt_of_le (C.ht_pos i) (compIterPM_three_ge_self (Or.inr rfl) C i j (le_of_lt (Finset.mem_range.mp hj)))))
  have hmul_le : ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), ((3 * B - 1) * compIterPM 3 (-1) j (C.t i)) ≤
      ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), (B * (3 * compIterPM 3 (-1) j (C.t i) - 1)) := by
    refine Finset.prod_le_prod (fun i _ => Finset.prod_le_prod (fun j hj => ?_))
    have hx := hge i j hj
    have h3B : 1 ≤ 3 * B := by omega
    have h3x : 1 ≤ 3 * compIterPM 3 (-1) j (C.t i) := by omega
    zify [h3B, h3x]
    nlinarith
  have hBpow : ∏ i : Fin m, ∏ _j ∈ Finset.range (C.k i), B = B ^ C.K := by
    simp only [Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum]; rfl
  have haBpow : ∏ i : Fin m, ∏ _j ∈ Finset.range (C.k i), (3 * B - 1) = (3 * B - 1) ^ C.K := by
    simp only [Finset.prod_const, Finset.card_range, Finset.prod_pow_eq_pow_sum]; rfl
  simp only [Finset.prod_mul_distrib] at hmul_le
  rw [haBpow, hBpow, cycle_odd_product_eq_minus] at hmul_le
  have hpow_le : (3 * B - 1) ^ C.K ≤ 2 ^ C.S * B ^ C.K := by
    have h1 : (3 * B - 1) ^ C.K *
        (∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 (-1) j (C.t i)) ≤
        (2 ^ C.S * B ^ C.K) *
        (∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 (-1) j (C.t i)) := by
      calc (3 * B - 1) ^ C.K * _ ≤ B ^ C.K * (2 ^ C.S * _) := hmul_le
        _ = (2 ^ C.S * B ^ C.K) * _ := by ring
    exact Nat.le_of_mul_le_mul_right h1 hP_pos
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h2Slt3 := (three_minus_product_and_linear_form C i₀ hmin).1
  have h2pow_lt : 2 ^ C.S < 2 ^ (K₁ + 1) := by
    calc 2 ^ C.S < 3 ^ C.K := h2Slt3
      _ < 2 * 2 ^ K₁ := h3lt
      _ = 2 ^ (K₁ + 1) := by rw [pow_succ']
  have hS_le_K1 : C.S ≤ K₁ := by
    have : C.S < K₁ + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2pow_lt
    omega
  have h2_le_2 : 2 ^ C.S ≤ 2 ^ K₁ := Nat.pow_le_pow_right (by decide) hS_le_K1
  have hcontra : (3 * B - 1) ^ C.K ≤ 2 ^ K₁ * B ^ C.K :=
    le_trans hpow_le (Nat.mul_le_mul_right _ h2_le_2)
  omega

/-- Fast binary squaring without hitting `Nat.pow` threshold `256`. -/
def binPow : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, b, e =>
      if e = 0 then 1
      else
        let h := binPow f b (e / 2)
        if e % 2 = 0 then h * h else b * (h * h)

private theorem binPow_eq (b : ℕ) :
    ∀ (f e : ℕ), e < 2 ^ f → binPow f b e = b ^ e := by
  intro f
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by omega
    subst this; rfl
  | succ f ih =>
    intro e he
    dsimp only [binPow]
    by_cases h0 : e = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ f := by rw [pow_succ'] at he; omega
      rw [ih (e / 2) hdiv]
      by_cases hev : e % 2 = 0
      · simp only [hev, ↓reduceIte]
        have he_eq : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he_eq, pow_add]
      · simp only [hev, ↓reduceIte]
        have he_eq : e = (e / 2 + e / 2) + 1 := by omega
        conv_rhs => rw [he_eq, pow_succ', pow_add]

def checkBarrierPlusAux (aB B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | rem + 1, powA, powB, pow3, pow2 =>
      Nat.blt powA (pow2 * powB) &&
      let pow3' := 3 * pow3
      let pow2' := match Nat.blt pow3' (2 * pow2) with | true => 2 * pow2 | false => 4 * pow2
      checkBarrierPlusAux aB B rem (aB * powA) (B * powB) pow3' pow2'

private theorem checkBarrierPlusAux_sound (aB B : ℕ) :
    ∀ (rem cur powA powB pow3 pow2 k0 : ℕ),
      powA = aB ^ cur → powB = B ^ cur → pow3 = 3 ^ cur → pow2 = 2 ^ k0 →
      pow3 < pow2 → pow2 ≤ 2 * pow3 →
      checkBarrierPlusAux aB B rem powA powB pow3 pow2 = true →
      ∀ k, cur ≤ k → k < cur + rem →
        ∃ K₀, 2 ^ K₀ ≤ 2 * 3 ^ k ∧ aB ^ k < 2 ^ K₀ * B ^ k := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ k hk1 hk2; omega
  | succ rem ih =>
    intro cur powA powB pow3 pow2 k0 hA hB h3 h2 hlt hle hchk k hk1 hk2
    dsimp only [checkBarrierPlusAux] at hchk
    rw [Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hk1 with rfl | hgt
    · have hblt : powA < pow2 * powB := Nat.le_of_ble_eq_true hchk.1
      rw [hA, hB] at hblt; rw [h3] at hle; rw [h2] at hle hblt
      exact ⟨k0, hle, hblt⟩
    · set pow3' := 3 * pow3
      have h3' : pow3' = 3 ^ (cur + 1) := by dsimp [pow3']; rw [h3, pow_succ']
      have hA' : aB * powA = aB ^ (cur + 1) := by rw [hA, pow_succ']
      have hB' : B * powB = B ^ (cur + 1) := by rw [hB, pow_succ']
      cases hcmp : Nat.blt pow3' (2 * pow2)
      · have hchk' := hchk.2; rw [hcmp] at hchk'; dsimp only at hchk'
        have hnot : 2 * pow2 ≤ pow3' := by
          have : ¬ (pow3' < 2 * pow2) := fun h => by
            have hb : Nat.blt pow3' (2 * pow2) = true := Nat.blt_eq.mpr h
            rw [hb] at hcmp; cases hcmp
          omega
        have h2' : 4 * pow2 = 2 ^ (k0 + 2) := by rw [h2, pow_add]; ring
        have hlt' : pow3' < 4 * pow2 := by dsimp [pow3']; omega
        have hle' : 4 * pow2 ≤ 2 * pow3' := by omega
        exact ih (cur + 1) (aB * powA) (B * powB) pow3' (4 * pow2) (k0 + 2)
          hA' hB' h3' h2' hlt' hle' hchk' k (by omega) (by omega)
      · have hchk' := hchk.2; rw [hcmp] at hchk'; dsimp only at hchk'
        have hlt' : pow3' < 2 * pow2 := Nat.le_of_ble_eq_true hcmp
        have hle' : 2 * pow2 ≤ 2 * pow3' := by dsimp [pow3']; omega
        have h2' : 2 * pow2 = 2 ^ (k0 + 1) := by rw [h2, pow_succ']
        exact ih (cur + 1) (aB * powA) (B * powB) pow3' (2 * pow2) (k0 + 1)
          hA' hB' h3' h2' hlt' hle' hchk' k (by omega) (by omega)

def checkBarrierMinusAux (bm B : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | rem + 1, powA, powB, pow3, pow2 =>
      Nat.blt (pow2 * powB) powA &&
      let pow3' := 3 * pow3
      let pow2' := match Nat.blt pow3' (4 * pow2) with | true => 2 * pow2 | false => 4 * pow2
      checkBarrierMinusAux bm B rem (bm * powA) (B * powB) pow3' pow2'

private theorem checkBarrierMinusAux_sound (bm B : ℕ) :
    ∀ (rem cur powA powB pow3 pow2 k1 : ℕ),
      powA = bm ^ cur → powB = B ^ cur → pow3 = 3 ^ cur → pow2 = 2 ^ k1 →
      pow3 % 2 = 1 → pow2 ≤ pow3 → pow3 < 2 * pow2 →
      checkBarrierMinusAux bm B rem powA powB pow3 pow2 = true →
      ∀ k, cur ≤ k → k < cur + rem →
        ∃ K₁, 3 ^ k < 2 * 2 ^ K₁ ∧ 2 ^ K₁ * B ^ k < bm ^ k := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ k hk1 hk2; omega
  | succ rem ih =>
    intro cur powA powB pow3 pow2 k1 hA hB h3 h2 hodd hle hlt hchk k hk1 hk2
    dsimp only [checkBarrierMinusAux] at hchk
    rw [Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hk1 with rfl | hgt
    · have hblt : pow2 * powB < powA := Nat.le_of_ble_eq_true hchk.1
      rw [hA, hB] at hblt; rw [h3] at hlt; rw [h2] at hlt hblt
      exact ⟨k1, hlt, hblt⟩
    · set pow3' := 3 * pow3
      have h3' : pow3' = 3 ^ (cur + 1) := by dsimp [pow3']; rw [h3, pow_succ']
      have hA' : bm * powA = bm ^ (cur + 1) := by rw [hA, pow_succ']
      have hB' : B * powB = B ^ (cur + 1) := by rw [hB, pow_succ']
      have hodd' : pow3' % 2 = 1 := by dsimp [pow3']; omega
      cases hcmp : Nat.blt pow3' (4 * pow2)
      · have hchk' := hchk.2; rw [hcmp] at hchk'; dsimp only at hchk'
        have hle' : 4 * pow2 ≤ pow3' := by
          have : ¬ (pow3' < 4 * pow2) := fun h => by
            have hb : Nat.blt pow3' (4 * pow2) = true := Nat.blt_eq.mpr h
            rw [hb] at hcmp; cases hcmp
          omega
        have h2' : 4 * pow2 = 2 ^ (k1 + 2) := by rw [h2, pow_add]; ring
        have hlt' : pow3' < 2 * (4 * pow2) := by dsimp [pow3']; omega
        exact ih (cur + 1) (bm * powA) (B * powB) pow3' (4 * pow2) (k1 + 2)
          hA' hB' h3' h2' hodd' hle' hlt' hchk' k (by omega) (by omega)
      · have hchk' := hchk.2; rw [hcmp] at hchk'; dsimp only at hchk'
        have hlt' : pow3' < 2 * (2 * pow2) := by
          have := Nat.le_of_ble_eq_true hcmp; omega
        have hle' : 2 * pow2 ≤ pow3' := by dsimp [pow3']; omega
        have h2' : 2 * pow2 = 2 ^ (k1 + 1) := by rw [h2, pow_succ']
        exact ih (cur + 1) (bm * powA) (B * powB) pow3' (2 * pow2) (k1 + 1)
          hA' hB' h3' h2' hodd' hle' hlt' hchk' k (by omega) (by omega)

private theorem barrierPlusChunk_step {aB B rem cur k0 hi : ℕ}
    (hchk : checkBarrierPlusAux aB B rem (binPow 10 aB cur) (binPow 10 B cur) (binPow 10 3 cur) (binPow 10 2 k0) = true)
    (hcur : cur < 1024) (hk0 : k0 < 1024)
    (hlt : binPow 10 3 cur < binPow 10 2 k0)
    (hle : binPow 10 2 k0 ≤ 2 * binPow 10 3 cur)
    (hrest : ∀ k, cur + rem ≤ k → k ≤ hi → ∃ K₀, 2 ^ K₀ ≤ 2 * 3 ^ k ∧ aB ^ k < 2 ^ K₀ * B ^ k)
    (k : ℕ) (hlo : cur ≤ k) (hhi : k ≤ hi) :
    ∃ K₀, 2 ^ K₀ ≤ 2 * 3 ^ k ∧ aB ^ k < 2 ^ K₀ * B ^ k := by
  by_cases hk : k < cur + rem
  · exact checkBarrierPlusAux_sound aB B rem cur (binPow 10 aB cur) (binPow 10 B cur) (binPow 10 3 cur) (binPow 10 2 k0) k0
      (binPow_eq aB 10 cur hcur) (binPow_eq B 10 cur hcur) (binPow_eq 3 10 cur hcur) (binPow_eq 2 10 k0 hk0)
      hlt hle hchk k hlo hk
  · exact hrest k (by omega) hhi

private theorem barrierMinusChunk_step {bm B rem cur k1 hi : ℕ}
    (hchk : checkBarrierMinusAux bm B rem (binPow 10 bm cur) (binPow 10 B cur) (binPow 10 3 cur) (binPow 10 2 k1) = true)
    (hcur : cur < 1024) (hk1 : k1 < 1024)
    (hodd : binPow 10 3 cur % 2 = 1)
    (hle : binPow 10 2 k1 ≤ binPow 10 3 cur)
    (hlt : binPow 10 3 cur < 2 * binPow 10 2 k1)
    (hrest : ∀ k, cur + rem ≤ k → k ≤ hi → ∃ K₁, 3 ^ k < 2 * 2 ^ K₁ ∧ 2 ^ K₁ * B ^ k < bm ^ k)
    (k : ℕ) (hlo : cur ≤ k) (hhi : k ≤ hi) :
    ∃ K₁, 3 ^ k < 2 * 2 ^ K₁ ∧ 2 ^ K₁ * B ^ k < bm ^ k := by
  by_cases hk : k < cur + rem
  · exact checkBarrierMinusAux_sound bm B rem cur (binPow 10 bm cur) (binPow 10 B cur) (binPow 10 3 cur) (binPow 10 2 k1) k1
      (binPow_eq bm 10 cur hcur) (binPow_eq B 10 cur hcur) (binPow_eq 3 10 cur hcur) (binPow_eq 2 10 k1 hk1)
      hodd hle hlt hchk k hlo hk
  · exact hrest k (by omega) hhi

private theorem three_m1_17_alternating {m : ℕ} (C : AxbMCycle 3 (-1) m) (i₀ : Fin m)
    (h17 : C.t i₀ = 17) :
    (∀ i, C.t i = 17 ∨ C.t i = 41) ∧ 2 ∣ m := by
  have hP : ∀ r : ℕ, if r % 2 = 0 then C.t (shiftIdx C.hm i₀ r) = 17 else C.t (shiftIdx C.hm i₀ r) = 41 := by
    intro r
    induction r with
    | zero => simp [shiftIdx_zero, h17]
    | succ r ih =>
      rw [shiftIdx_succ]
      by_cases hev : r % 2 = 0
      · have h17r : C.t (shiftIdx C.hm i₀ r) = 17 := by simpa [hev] using ih
        have hn : (r + 1) % 2 ≠ 0 := by omega
        simp only [hn, ↓reduceIte]
        exact (step_3m1_17 C (shiftIdx C.hm i₀ r) h17r).2.2
      · have h41r : C.t (shiftIdx C.hm i₀ r) = 41 := by simpa [hev] using ih
        have hn : (r + 1) % 2 = 0 := by omega
        simp only [hn, ↓reduceIte]
        exact (step_3m1_41 C (shiftIdx C.hm i₀ r) h41r).2.2
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := (shiftIdx_bijective C.hm i₀).surjective i
    subst hr
    have hrp := hP r.1
    by_cases hev : r.1 % 2 = 0
    · left; simpa [hev] using hrp
    · right; simpa [hev] using hrp
  · have hmP := hP m
    rw [shiftIdx_m, h17] at hmP
    by_cases hev : m % 2 = 0
    · exact Nat.dvd_of_mod_eq_zero hev
    · simp only [hev, ↓reduceIte] at hmP; omega

private theorem barrierChkP_0 : checkBarrierPlusAux 81343 27114 45 (binPow 10 81343 1) (binPow 10 27114 1) (binPow 10 3 1) (binPow 10 2 2) = true := rfl
private theorem barrierChkP_1 : checkBarrierPlusAux 81343 27114 45 (binPow 10 81343 46) (binPow 10 27114 46) (binPow 10 3 46) (binPow 10 2 73) = true := rfl
private theorem barrierChkP_2 : checkBarrierPlusAux 81343 27114 45 (binPow 10 81343 91) (binPow 10 27114 91) (binPow 10 3 91) (binPow 10 2 145) = true := rfl
private theorem barrierChkP_3 : checkBarrierPlusAux 81343 27114 45 (binPow 10 81343 136) (binPow 10 27114 136) (binPow 10 3 136) (binPow 10 2 216) = true := rfl
private theorem barrierChkP_4 : checkBarrierPlusAux 81343 27114 45 (binPow 10 81343 181) (binPow 10 27114 181) (binPow 10 3 181) (binPow 10 2 287) = true := rfl
private theorem barrierChkP_5 : checkBarrierPlusAux 81343 27114 45 (binPow 10 81343 226) (binPow 10 27114 226) (binPow 10 3 226) (binPow 10 2 359) = true := rfl
private theorem barrierChkP_6 : checkBarrierPlusAux 81343 27114 35 (binPow 10 81343 271) (binPow 10 27114 271) (binPow 10 3 271) (binPow 10 2 430) = true := rfl

private theorem barrierPlus_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 305) :
    ∃ K₀, 2 ^ K₀ ≤ 2 * 3 ^ k ∧ 81343 ^ k < 2 ^ K₀ * 27114 ^ k := by
  refine barrierPlusChunk_step barrierChkP_0 (by decide) (by decide) (by decide) (by decide) (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine barrierPlusChunk_step barrierChkP_1 (by decide) (by decide) (by decide) (by decide) (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine barrierPlusChunk_step barrierChkP_2 (by decide) (by decide) (by decide) (by decide) (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine barrierPlusChunk_step barrierChkP_3 (by decide) (by decide) (by decide) (by decide) (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine barrierPlusChunk_step barrierChkP_4 (by decide) (by decide) (by decide) (by decide) (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine barrierPlusChunk_step barrierChkP_5 (by decide) (by decide) (by decide) (by decide) (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  exact checkBarrierPlusAux_sound 81343 27114 35 271 (binPow 10 81343 271) (binPow 10 27114 271) (binPow 10 3 271) (binPow 10 2 430) 430
    (binPow_eq _ 10 271 (by decide)) (binPow_eq _ 10 271 (by decide)) (binPow_eq _ 10 271 (by decide)) (binPow_eq _ 10 430 (by decide))
    (by decide) (by decide) barrierChkP_6 k6 hlo6 (Nat.lt_of_le_of_lt hhi6 (by decide))

private theorem barrierChkM_0 : checkBarrierMinusAux 25382 8461 45 (binPow 10 25382 1) (binPow 10 8461 1) (binPow 10 3 1) (binPow 10 2 1) = true := rfl
private theorem barrierChkM_1 : checkBarrierMinusAux 25382 8461 45 (binPow 10 25382 46) (binPow 10 8461 46) (binPow 10 3 46) (binPow 10 2 72) = true := rfl
private theorem barrierChkM_2 : checkBarrierMinusAux 25382 8461 45 (binPow 10 25382 91) (binPow 10 8461 91) (binPow 10 3 91) (binPow 10 2 144) = true := rfl
private theorem barrierChkM_3 : checkBarrierMinusAux 25382 8461 45 (binPow 10 25382 136) (binPow 10 8461 136) (binPow 10 3 136) (binPow 10 2 215) = true := rfl
private theorem barrierChkM_4 : checkBarrierMinusAux 25382 8461 45 (binPow 10 25382 181) (binPow 10 8461 181) (binPow 10 3 181) (binPow 10 2 286) = true := rfl
private theorem barrierChkM_5 : checkBarrierMinusAux 25382 8461 45 (binPow 10 25382 226) (binPow 10 8461 226) (binPow 10 3 226) (binPow 10 2 358) = true := rfl
private theorem barrierChkM_6 : checkBarrierMinusAux 25382 8461 35 (binPow 10 25382 271) (binPow 10 8461 271) (binPow 10 3 271) (binPow 10 2 429) = true := rfl

private theorem barrierMinus_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 305) :
    ∃ K₁, 3 ^ k < 2 * 2 ^ K₁ ∧ 2 ^ K₁ * 8461 ^ k < 25382 ^ k := by
  refine barrierMinusChunk_step barrierChkM_0 (by decide) (by decide) (by decide) (by decide) (by decide) (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine barrierMinusChunk_step barrierChkM_1 (by decide) (by decide) (by decide) (by decide) (by decide) (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine barrierMinusChunk_step barrierChkM_2 (by decide) (by decide) (by decide) (by decide) (by decide) (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine barrierMinusChunk_step barrierChkM_3 (by decide) (by decide) (by decide) (by decide) (by decide) (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine barrierMinusChunk_step barrierChkM_4 (by decide) (by decide) (by decide) (by decide) (by decide) (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine barrierMinusChunk_step barrierChkM_5 (by decide) (by decide) (by decide) (by decide) (by decide) (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  exact checkBarrierMinusAux_sound 25382 8461 35 271 (binPow 10 25382 271) (binPow 10 8461 271) (binPow 10 3 271) (binPow 10 2 429) 429
    (binPow_eq _ 10 271 (by decide)) (binPow_eq _ 10 271 (by decide)) (binPow_eq _ 10 271 (by decide)) (binPow_eq _ 10 429 (by decide))
    (by decide) (by decide) (by decide) barrierChkM_6 k6 hlo6 (Nat.lt_of_le_of_lt hhi6 (by decide))

private theorem oddMinChkP_305_0 : checkOddMinTreeFuel true true false 67 9 3 512 = true := rfl
private theorem oddMinChkP_305_1 : checkOddMinTreeFuel true true false 67 9 1027 512 = true := rfl
private theorem oddMinChkP_305_2 : checkOddMinTreeFuel true true false 67 9 2051 512 = true := rfl
private theorem oddMinChkP_305_3 : checkOddMinTreeFuel true true false 67 9 3075 512 = true := rfl
private theorem oddMinChkP_305_4 : checkOddMinTreeFuel true true false 67 9 4099 512 = true := rfl
private theorem oddMinChkP_305_5 : checkOddMinTreeFuel true true false 67 9 5123 512 = true := rfl
private theorem oddMinChkP_305_6 : checkOddMinTreeFuel true true false 67 9 6147 512 = true := rfl
private theorem oddMinChkP_305_7 : checkOddMinTreeFuel true true false 67 9 7171 512 = true := rfl
private theorem oddMinChkP_305_8 : checkOddMinTreeFuel true true false 67 9 8195 512 = true := rfl
private theorem oddMinChkP_305_9 : checkOddMinTreeFuel true true false 67 9 9219 512 = true := rfl
private theorem oddMinChkP_305_10 : checkOddMinTreeFuel true true false 67 9 10243 512 = true := rfl
private theorem oddMinChkP_305_11 : checkOddMinTreeFuel true true false 67 9 11267 512 = true := rfl
private theorem oddMinChkP_305_12 : checkOddMinTreeFuel true true false 67 9 12291 512 = true := rfl
private theorem oddMinChkP_305_13 : checkOddMinTreeFuel true true false 67 9 13315 512 = true := rfl
private theorem oddMinChkP_305_14 : checkOddMinTreeFuel true true false 67 9 14339 512 = true := rfl
private theorem oddMinChkP_305_15 : checkOddMinTreeFuel true true false 67 9 15363 512 = true := rfl
private theorem oddMinChkP_305_16 : checkOddMinTreeFuel true true false 67 9 16387 512 = true := rfl
private theorem oddMinChkP_305_17 : checkOddMinTreeFuel true true false 67 9 17411 512 = true := rfl
private theorem oddMinChkP_305_18 : checkOddMinTreeFuel true true false 67 9 18435 512 = true := rfl
private theorem oddMinChkP_305_19 : checkOddMinTreeFuel true true false 67 9 19459 512 = true := rfl
private theorem oddMinChkP_305_20 : checkOddMinTreeFuel true true false 67 9 20483 512 = true := rfl
private theorem oddMinChkP_305_21 : checkOddMinTreeFuel true true false 67 9 21507 512 = true := rfl
private theorem oddMinChkP_305_22 : checkOddMinTreeFuel true true false 67 9 22531 512 = true := rfl
private theorem oddMinChkP_305_23 : checkOddMinTreeFuel true true false 67 9 23555 512 = true := rfl
private theorem oddMinChkP_305_24 : checkOddMinTreeFuel true true false 67 9 24579 512 = true := rfl
private theorem oddMinChkP_305_25 : checkOddMinTreeFuel true true false 67 9 25603 512 = true := rfl
private theorem oddMinChkP_305_26 : checkOddMinTreeFuel true true false 67 8 26627 245 = true := rfl
private theorem oddMinChkP_305_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 3 ≤ x) (hhi : x < 27116) :
    syrMinDropFuel true x 67 x = true := by
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_0 (fun x1 hx1 hs1 he1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) (Or.inl rfl) hlo hhi
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_1 (fun x2 hx2 hs2 he2 hlo2 hhi2 => ?_) x1 hx1 hs1 he1 hlo1 hhi1
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_2 (fun x3 hx3 hs3 he3 hlo3 hhi3 => ?_) x2 hx2 hs2 he2 hlo2 hhi2
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_3 (fun x4 hx4 hs4 he4 hlo4 hhi4 => ?_) x3 hx3 hs3 he3 hlo3 hhi3
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_4 (fun x5 hx5 hs5 he5 hlo5 hhi5 => ?_) x4 hx4 hs4 he4 hlo4 hhi4
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_5 (fun x6 hx6 hs6 he6 hlo6 hhi6 => ?_) x5 hx5 hs5 he5 hlo5 hhi5
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_6 (fun x7 hx7 hs7 he7 hlo7 hhi7 => ?_) x6 hx6 hs6 he6 hlo6 hhi6
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_7 (fun x8 hx8 hs8 he8 hlo8 hhi8 => ?_) x7 hx7 hs7 he7 hlo7 hhi7
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_8 (fun x9 hx9 hs9 he9 hlo9 hhi9 => ?_) x8 hx8 hs8 he8 hlo8 hhi8
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_9 (fun x10 hx10 hs10 he10 hlo10 hhi10 => ?_) x9 hx9 hs9 he9 hlo9 hhi9
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_10 (fun x11 hx11 hs11 he11 hlo11 hhi11 => ?_) x10 hx10 hs10 he10 hlo10 hhi10
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_11 (fun x12 hx12 hs12 he12 hlo12 hhi12 => ?_) x11 hx11 hs11 he11 hlo11 hhi11
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_12 (fun x13 hx13 hs13 he13 hlo13 hhi13 => ?_) x12 hx12 hs12 he12 hlo12 hhi12
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_13 (fun x14 hx14 hs14 he14 hlo14 hhi14 => ?_) x13 hx13 hs13 he13 hlo13 hhi13
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_14 (fun x15 hx15 hs15 he15 hlo15 hhi15 => ?_) x14 hx14 hs14 he14 hlo14 hhi14
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_15 (fun x16 hx16 hs16 he16 hlo16 hhi16 => ?_) x15 hx15 hs15 he15 hlo15 hhi15
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_16 (fun x17 hx17 hs17 he17 hlo17 hhi17 => ?_) x16 hx16 hs16 he16 hlo16 hhi16
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_17 (fun x18 hx18 hs18 he18 hlo18 hhi18 => ?_) x17 hx17 hs17 he17 hlo17 hhi17
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_18 (fun x19 hx19 hs19 he19 hlo19 hhi19 => ?_) x18 hx18 hs18 he18 hlo18 hhi18
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_19 (fun x20 hx20 hs20 he20 hlo20 hhi20 => ?_) x19 hx19 hs19 he19 hlo19 hhi19
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_20 (fun x21 hx21 hs21 he21 hlo21 hhi21 => ?_) x20 hx20 hs20 he20 hlo20 hhi20
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_21 (fun x22 hx22 hs22 he22 hlo22 hhi22 => ?_) x21 hx21 hs21 he21 hlo21 hhi21
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_22 (fun x23 hx23 hs23 he23 hlo23 hhi23 => ?_) x22 hx22 hs22 he22 hlo22 hhi22
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_23 (fun x24 hx24 hs24 he24 hlo24 hhi24 => ?_) x23 hx23 hs23 he23 hlo23 hhi23
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_24 (fun x25 hx25 hs25 he25 hlo25 hhi25 => ?_) x24 hx24 hs24 he24 hlo24 hhi24
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkP_305_25 (fun x26 hx26 hs26 he26 hlo26 hhi26 => ?_) x25 hx25 hs25 he25 hlo25 hhi25
  exact checkOddMinTreeFuel_mem 8 26627 245 x26 (by decide) oddMinChkP_305_26 (by decide) hx26 hs26 he26 hlo26 (lt_of_lt_of_le hhi26 (by decide))

private theorem oddMinChkM_305_0 : checkOddMinTreeFuel false false true 50 9 3 512 = true := rfl
private theorem oddMinChkM_305_1 : checkOddMinTreeFuel false false true 50 9 1027 512 = true := rfl
private theorem oddMinChkM_305_2 : checkOddMinTreeFuel false false true 50 9 2051 512 = true := rfl
private theorem oddMinChkM_305_3 : checkOddMinTreeFuel false false true 50 9 3075 512 = true := rfl
private theorem oddMinChkM_305_4 : checkOddMinTreeFuel false false true 50 9 4099 512 = true := rfl
private theorem oddMinChkM_305_5 : checkOddMinTreeFuel false false true 50 9 5123 512 = true := rfl
private theorem oddMinChkM_305_6 : checkOddMinTreeFuel false false true 50 9 6147 512 = true := rfl
private theorem oddMinChkM_305_7 : checkOddMinTreeFuel false false true 50 9 7171 512 = true := rfl
private theorem oddMinChkM_305_8 : checkOddMinTreeFuel false false true 50 8 8195 134 = true := rfl
private theorem oddMinChkM_305_range (x : ℕ) (hx_odd : x % 2 = 1) (h5 : x ≠ 5) (h17 : x ≠ 17) (hlo : 3 ≤ x) (hhi : x < 8463) :
    syrMinDropFuel false x 50 x = true := by
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkM_305_0 (fun x1 hx1 hs1 he1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) (Or.inr ⟨h5, h17⟩) hlo hhi
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkM_305_1 (fun x2 hx2 hs2 he2 hlo2 hhi2 => ?_) x1 hx1 hs1 he1 hlo1 hhi1
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkM_305_2 (fun x3 hx3 hs3 he3 hlo3 hhi3 => ?_) x2 hx2 hs2 he2 hlo2 hhi2
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkM_305_3 (fun x4 hx4 hs4 he4 hlo4 hhi4 => ?_) x3 hx3 hs3 he3 hlo3 hhi3
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkM_305_4 (fun x5 hx5 hs5 he5 hlo5 hhi5 => ?_) x4 hx4 hs4 he4 hlo4 hhi4
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkM_305_5 (fun x6 hx6 hs6 he6 hlo6 hhi6 => ?_) x5 hx5 hs5 he5 hlo5 hhi5
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkM_305_6 (fun x7 hx7 hs7 he7 hlo7 hhi7 => ?_) x6 hx6 hs6 he6 hlo6 hhi6
  refine oddMinDropFuel_step (by decide) (by decide) oddMinChkM_305_7 (fun x8 hx8 hs8 he8 hlo8 hhi8 => ?_) x7 hx7 hs7 he7 hlo7 hhi7
  exact checkOddMinTreeFuel_mem 8 8195 134 x8 (by decide) oddMinChkM_305_8 (by decide) hx8 hs8 he8 hlo8 (lt_of_lt_of_le hhi8 (by decide))

/-- **Elementary `3x + 1` Complete `C.K ≤ 305` Odd-Step Elimination (`[DQ1]`)**:
For **ANY** `m ≥ 1`, EVERY `C : AxbMCycle 3 1 m` with total odd-step count `C.K ≤ 305`
satisfies `∀ i, C.t i = 1` (ZERO non-`{1}` cycles up to `305` odd steps, with ZERO Rhin / Baker / PNT!). -/
theorem three_x_plus_one_le_305_odd_steps_only_one {m : ℕ} (C : AxbMCycle 3 1 m) (hK : C.K ≤ 305) :
    ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hgeB : 27114 ≤ C.t i₀ := by
      by_contra hlt
      have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
      exact syrMinDropFuel_sound (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
        (oddMinChkP_305_range (C.t i₀) (C.ht_odd i₀) hndvd hge3 (by omega))
    obtain ⟨K₀, hle3, hcut⟩ := barrierPlus_all C.K C.K_pos hK
    exact elementary_3x_plus_1_odd_step_barrier C (fun i => le_trans hgeB (hmin i)) hle3 hcut
  exact all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)

/-- Every odd iterate in any `3x + 1` cycle with `C.K ≤ 305` odd steps equals `1`. -/
theorem three_x_plus_one_le_305_odd_steps_all_iterates_one {m : ℕ} (C : AxbMCycle 3 1 m) (hK : C.K ≤ 305)
    (i : Fin m) (j : ℕ) (hj : j < C.k i) : compIterPM 3 1 j (C.t i) = 1 := by
  have hall := three_x_plus_one_le_305_odd_steps_only_one C hK
  have hs := step_3p1_1 C i (hall i)
  have hj0 : j = 0 := by omega
  subst hj0; simp [compIterPM_zero, hall i]

/-- Direct lift to committed `MCycle m`: EVERY `C : MCycle m` with `C.K ≤ 305` satisfies `∀ i, C.x i = 1`. -/
theorem mCycle_le_305_odd_steps_all_one_zero_pnt {m : ℕ} (C : MCycle m) (hK : C.K ≤ 305) :
    ∀ i, C.x i = 1 :=
  three_x_plus_one_le_305_odd_steps_only_one (mCycle_to_axbMCycle C) hK

/-- **Elementary `3x - 1` Complete `C.K ≤ 305` Odd-Step Classification (`[DQ1]`)**:
For **ANY** `m ≥ 1`, EVERY `C : AxbMCycle 3 (-1) m` with total odd-step count `C.K ≤ 305`
has valleys strictly inside `{5}` (`m ≥ 1`) or `{17, 41}` (`2 ∣ m`), ZERO other cycles up to `305` odd steps! -/
theorem three_x_minus_one_le_305_odd_steps_classified {m : ℕ} (C : AxbMCycle 3 (-1) m) (hK : C.K ≤ 305) :
    (∀ i, C.t i = 5) ∨ ((∀ i, C.t i = 17 ∨ C.t i = 41) ∧ 2 ∣ m) := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h5_or_17 : C.t i₀ = 5 ∨ C.t i₀ = 17 := by
    by_contra hne
    have h5 : C.t i₀ ≠ 5 := fun h => hne (Or.inl h)
    have h17 : C.t i₀ ≠ 17 := fun h => hne (Or.inr h)
    have hge3 : 3 ≤ C.t i₀ := three_minus_t_ge_three C i₀
    have hgeB : 8461 ≤ C.t i₀ := by
      by_contra hlt
      exact syrMinDropFuel_sound (Or.inr ⟨rfl, rfl⟩) C i₀ hmin
        (oddMinChkM_305_range (C.t i₀) (C.ht_odd i₀) h5 h17 hge3 (by omega))
    obtain ⟨K₁, h3lt, hcut⟩ := barrierMinus_all C.K C.K_pos hK
    exact elementary_3x_minus_1_odd_step_barrier C (by decide) (fun i => le_trans hgeB (hmin i)) h3lt hcut
  rcases h5_or_17 with h5 | h17
  · exact Or.inl (all_valleys_eq_of_fixed C i₀ h5 (fun i hi => (step_3m1_5 C i hi).2.2))
  · exact Or.inr (three_m1_17_alternating C i₀ h17)

/-- For odd `m` and `C.K ≤ 305`, EVERY `C : AxbMCycle 3 (-1) m` collapses to `m×{5}` ONLY. -/
theorem three_x_minus_one_le_305_odd_steps_odd_m_only_five {m : ℕ} (hm_odd : m % 2 = 1)
    (C : AxbMCycle 3 (-1) m) (hK : C.K ≤ 305) : ∀ i, C.t i = 5 := by
  rcases three_x_minus_one_le_305_odd_steps_classified C hK with h5 | ⟨_, h2m⟩
  · exact h5
  · exfalso; rcases h2m with ⟨q, rfl⟩; omega

/-- Every odd iterate in any `3x - 1` cycle with `C.K ≤ 305` odd steps lies strictly in `{5, 7}` or `{17, 25, 37, 41, 55, 61, 91}`. -/
theorem three_x_minus_one_le_305_odd_steps_iterates_classified {m : ℕ} (C : AxbMCycle 3 (-1) m) (hK : C.K ≤ 305)
    (i : Fin m) (j : ℕ) (hj : j < C.k i) :
    compIterPM 3 (-1) j (C.t i) ∈ ({5, 7} : Finset ℕ) ∨
      compIterPM 3 (-1) j (C.t i) ∈ ({17, 25, 37, 41, 55, 61, 91} : Finset ℕ) := by
  rcases three_x_minus_one_le_305_odd_steps_classified C hK with h5 | ⟨h1741, _⟩
  · left
    have hki := (step_3m1_5 C i (h5 i)).1
    have hlt : j < 2 := by omega
    interval_cases j
    · rw [compIterPM_zero, h5 i]; decide
    · rw [h5 i]; decide
  · right
    rcases h1741 i with h17 | h41
    · have hki := (step_3m1_17 C i h17).1
      have hlt : j < 4 := by omega
      interval_cases j
      · rw [compIterPM_zero, h17]; decide
      · rw [h17]; decide
      · rw [h17]; decide
      · rw [h17]; decide
    · have hki := (step_3m1_41 C i h41).1
      have hlt : j < 3 := by omega
      interval_cases j
      · rw [compIterPM_zero, h41]; decide
      · rw [h41]; decide
      · rw [h41]; decide

/-- Direct lift to committed `NegMCycle m`: EVERY `C : NegMCycle m` with `C.K ≤ 305` satisfies `{5}` or `{17, 41}`. -/
theorem negMCycle_le_305_odd_steps_classified {m : ℕ} (C : NegMCycle m) (hK : C.K ≤ 305) :
    (∀ i, C.x i = 5) ∨ ((∀ i, C.x i = 17 ∨ C.x i = 41) ∧ 2 ∣ m) :=
  three_x_minus_one_le_305_odd_steps_classified (negMCycle_to_axbMCycle C) hK

end ElementaryOddStepThreeXOne

/-! ## §1b. `3x + 1`, `m = 13` Unbounded-`C.K` ZERO-`N₀`-Sieve Complete Classification -/

section ThreeXPlusOneThirteenCycles

private theorem three_thirteen_D_lt :
    (∑ j ∈ Finset.range 13, (Real.log 3 / Real.log 2) ^ j) < (67925 : ℝ) / 100 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hth_pos : 0 < Real.log 3 / Real.log 2 := div_pos (Real.log_pos (by norm_num)) hlog2_pos
  have hth_lt : Real.log 3 / Real.log 2 <
      ((1098612288668110 : ℝ) / 693147180559945 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]
    have h2lo := (log257_bounds_15).1
    have h3hi := (NineAndSevenXMinusHigherCyclesZeroPNT.log3_bounds_15).2
    push_cast at h2lo h3hi
    nlinarith
  have hsum_lt : (∑ j ∈ Finset.range 13, (Real.log 3 / Real.log 2) ^ j) ≤
      ∑ j ∈ Finset.range 13, ((1098612288668110 : ℝ) / 693147180559945 : ℝ) ^ j := by
    apply Finset.sum_le_sum
    intro j _
    exact pow_le_pow_left₀ (le_of_lt hth_pos) (le_of_lt hth_lt) j
  have hnum : (∑ j ∈ Finset.range 13, ((1098612288668110 : ℝ) / 693147180559945 : ℝ) ^ j) <
      (67925 : ℝ) / 100 := by
    norm_num [Finset.sum_range_succ]
  linarith

private theorem three_plus_thirteen_K_le_122481 (C : AxbMCycle 3 1 13) : C.K ≤ 122481 := by
  by_contra hgt
  have hK : 122482 ≤ C.K := by omega
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hu2 := three_u_ge_two (Or.inl rfl) C i₀
  have hu_pos : (0 : ℝ) < Real.log (C.u i₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < C.u i₀))
  have hKlog := lt_trans
    (three_K_mul_log2_lt_sum_geom_mul_log_u (Or.inl rfl) (by omega) C i₀)
    (mul_lt_mul_of_pos_right three_thirteen_D_lt hu_pos)
  have hu10 : (10 : ℝ) ≤ (C.u i₀ : ℝ) := by
    have hKR : (122482 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
    have h2_4 : ((2 : ℝ) ^ 4) < (C.u i₀ : ℝ) ^ 1 :=
      pow_two_lt_u_pow_of_K_log (by norm_num) hu2 (by omega) hKlog (by norm_num; linarith)
    norm_num at h2_4; exact_mod_cast (show 10 ≤ C.u i₀ by omega)
  have hlf := SubsteppedSixFactorRhinLog23.substepped_rhin_log2_log3_familyA_nat C.K C.S C.K_pos
  have hgap := three_plus_product_and_linear_form C i₀ hmin
  have hbound : Real.exp (-(8 * Real.log 10)) / (C.K : ℝ) ^ ((886 : ℝ) / 100) ≤
      (13 : ℝ) / ((C.u i₀ : ℝ) - 1) := by
    have h10_exp : (10 : ℝ) ^ (-8 : ℤ) = Real.exp (-(8 * Real.log 10)) := by
      rw [zpow_neg, show (8 : ℤ) = ((8 : ℕ) : ℤ) by rfl, zpow_natCast, Real.exp_neg,
        show (8 : ℝ) * Real.log 10 = ((8 : ℕ) : ℝ) * Real.log 10 by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity), inv_eq_one_div, one_div]
    rw [h10_exp, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, abs_of_pos hgap.2.2.1] at hlf
    exact le_trans hlf (le_of_lt hgap.2.2.2)
  have h2 := log2_45; have h3 := log3_45; have h5 := log5_45; have h7 := log7_45
  unfold SCALE45 at h2 h3 h5 h7
  have hlogK := log_le_of_smooth_frac (M := (122482 : ℝ)) (by norm_num) 2 0 4 2 0 0 0 0 (by norm_num)
  have hlogCm := log_le_of_smooth_frac (M := (10 : ℝ) / 9 * (13 : ℕ)) (by norm_num) 14 3 0 0 0 0 4 2 (by norm_num)
  norm_num at hlogK hlogCm
  have hlog10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hlt := K_lt_of_exp_cutoff (K := C.K) (m := 13) (u := C.u i₀)
    (A := 8 * Real.log 10) (B := 886 / 100) (D := (67925 : ℝ) / 100) (K₀ := 122482)
    (logCm := ((14 : ℝ) - (0 : ℝ)) * Real.log 2 + ((3 : ℝ) - (0 : ℝ)) * Real.log 3 +
      ((0 : ℝ) - (4 : ℝ)) * Real.log 5 + ((0 : ℝ) - (2 : ℝ)) * Real.log 7)
    (by norm_num) (by decide) (by norm_num) hu10 (by norm_num) hKlog hbound
    (by push_cast at hlogCm ⊢; linarith)
    (by linarith [h2.1])
    (by rw [hlog10]; linarith [h2.1, h2.2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2, hlogK])
  have hKR : (122482 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK
  linarith

private theorem three_plus_thirteen_K_le_11717 (C : AxbMCycle 3 1 13) : C.K ≤ 11717 := by
  have hKmax := three_plus_thirteen_K_le_122481 C
  have hD := three_thirteen_D_lt
  obtain ⟨h2lo, h2hi, h3lo, h3hi, _, _⟩ := NineAndSevenXMinusHigherCyclesZeroPNT.log237_bounds_25
  obtain ⟨_, _, _, h5hi, _, h7hi⟩ := log257_bounds_15
  obtain ⟨_, h3hi15⟩ := NineAndSevenXMinusHigherCyclesZeroPNT.log3_bounds_15
  push_cast at h2lo h2hi h3lo h3hi h5hi h7hi h3hi15
  have hK_16811 : C.K ≤ 16811 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_frac
      (M := (13 : ℝ) * (111202 : ℕ) / ((16812 : ℕ) * ((36002 : ℝ) / 10000000000))) (by norm_num)
      15 6 0 0 0 0 0 0 (by norm_num)
    have hlogR := log_le_of_smooth_frac
      (M := 1 + (13 : ℝ) * (79335 : ℕ) / ((16812 : ℕ) * ((36647 : ℝ) / 10000000000))) (by norm_num)
      0 7 4 2 2 0 0 0 (by norm_num)
    norm_num at hlogL hlogR
    exact three_farey_unimod_elim (Or.inl rfl) (by omega) C
      (D := (67925 : ℝ) / 100)
      (gL := (36002 : ℝ) / 10000000000) (gR := (36647 : ℝ) / 10000000000)
      (by norm_num) hD (lo := 16812) (pL := 176251) (qL := 111202) (pR := 125743) (qR := 79335)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  have hK_13415 : C.K ≤ 13415 := by
    by_contra hgt
    have hlogL := log_le_of_smooth_frac
      (M := (13 : ℝ) * (16266 : ℕ) / ((13416 : ℕ) * ((254595 : ℝ) / 10000000000))) (by norm_num)
      15 10 0 0 0 0 5 0 (by norm_num)
    have hlogR := log_le_of_smooth_frac
      (M := 1 + (13 : ℝ) * (15601 : ℕ) / ((13416 : ℕ) * ((181945 : ℝ) / 10000000000))) (by norm_num)
      31 0 0 3 0 11 1 0 (by norm_num)
    norm_num at hlogL hlogR
    exact three_farey_unimod_elim (Or.inl rfl) (by omega) C
      (D := (67925 : ℝ) / 100)
      (gL := (254595 : ℝ) / 10000000000) (gR := (181945 : ℝ) / 10000000000)
      (by norm_num) hD (lo := 13416) (pL := 25781) (qL := 16266) (pR := 24727) (qR := 15601)
      (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
      (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
      (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)
  by_contra hgt
  have hlogL := log_le_of_smooth_frac
    (M := (13 : ℝ) * (665 : ℕ) / ((11718 : ℕ) * ((436541 : ℝ) / 10000000000))) (by norm_num)
    28 10 0 0 0 0 8 4 (by norm_num)
  have hlogR := log_le_of_smooth_frac
    (M := 1 + (13 : ℝ) * (14271 : ℕ) / ((11718 : ℕ) * ((1055028 : ℝ) / 10000000000))) (by norm_num)
    0 9 6 0 11 0 0 0 (by norm_num)
  norm_num at hlogL hlogR
  exact three_farey_unimod_elim (Or.inl rfl) (by omega) C
    (D := (67925 : ℝ) / 100)
    (gL := (436541 : ℝ) / 10000000000) (gR := (1055028 : ℝ) / 10000000000)
    (by norm_num) hD (lo := 11718) (pL := 1054) (qL := 665) (pR := 22619) (qR := 14271)
    (by omega) (by omega) (by omega) (by decide) (by omega) (by omega)
    (by push_cast; linarith) (by norm_num) (by push_cast; linarith) (by norm_num)
    (by norm_num at hlogL ⊢; linarith) (by norm_num at hlogR ⊢; linarith)

private theorem fpChk_3p_m13 :
    NineAndSevenXMinusHigherCyclesZeroPNT.checkFPGapPlusRange
      1584962500721 1584962500722 (10 ^ 12) 404116858 13 11717 14 = true := rfl

private theorem oddChk_3p_m13_0 : checkOddTreeFuel 3 true true 13 44 9 3 512 = true := rfl
private theorem oddChk_3p_m13_1 : checkOddTreeFuel 3 true true 13 44 9 1027 512 = true := rfl
private theorem oddChk_3p_m13_2 : checkOddTreeFuel 3 true true 13 44 9 2051 512 = true := rfl
private theorem oddChk_3p_m13_3 : checkOddTreeFuel 3 true true 13 44 9 3075 512 = true := rfl
private theorem oddChk_3p_m13_4 : checkOddTreeFuel 3 true true 13 44 9 4099 512 = true := rfl
private theorem oddChk_3p_m13_5 : checkOddTreeFuel 3 true true 13 44 9 5123 512 = true := rfl
private theorem oddChk_3p_m13_6 : checkOddTreeFuel 3 true true 13 44 9 6147 512 = true := rfl
private theorem oddChk_3p_m13_7 : checkOddTreeFuel 3 true true 13 44 9 7171 512 = true := rfl
private theorem oddChk_3p_m13_8 : checkOddTreeFuel 3 true true 13 44 9 8195 512 = true := rfl
private theorem oddChk_3p_m13_9 : checkOddTreeFuel 3 true true 13 44 9 9219 512 = true := rfl
private theorem oddChk_3p_m13_10 : checkOddTreeFuel 3 true true 13 44 9 10243 512 = true := rfl
private theorem oddChk_3p_m13_11 : checkOddTreeFuel 3 true true 13 44 9 11267 512 = true := rfl
private theorem oddChk_3p_m13_12 : checkOddTreeFuel 3 true true 13 44 9 12291 512 = true := rfl
private theorem oddChk_3p_m13_13 : checkOddTreeFuel 3 true true 13 44 9 13315 512 = true := rfl
private theorem oddChk_3p_m13_14 : checkOddTreeFuel 3 true true 13 44 9 14339 512 = true := rfl
private theorem oddChk_3p_m13_15 : checkOddTreeFuel 3 true true 13 44 9 15363 512 = true := rfl
private theorem oddChk_3p_m13_16 : checkOddTreeFuel 3 true true 13 44 9 16387 512 = true := rfl
private theorem oddChk_3p_m13_17 : checkOddTreeFuel 3 true true 13 44 9 17411 512 = true := rfl
private theorem oddChk_3p_m13_18 : checkOddTreeFuel 3 true true 13 44 9 18435 512 = true := rfl
private theorem oddChk_3p_m13_19 : checkOddTreeFuel 3 true true 13 44 9 19459 512 = true := rfl
private theorem oddChk_3p_m13_20 : checkOddTreeFuel 3 true true 13 44 9 20483 512 = true := rfl
private theorem oddChk_3p_m13_21 : checkOddTreeFuel 3 true true 13 44 9 21507 512 = true := rfl
private theorem oddChk_3p_m13_22 : checkOddTreeFuel 3 true true 13 44 9 22531 512 = true := rfl
private theorem oddChk_3p_m13_23 : checkOddTreeFuel 3 true true 13 44 9 23555 512 = true := rfl
private theorem oddChk_3p_m13_24 : checkOddTreeFuel 3 true true 13 44 9 24579 512 = true := rfl
private theorem oddChk_3p_m13_25 : checkOddTreeFuel 3 true true 13 44 9 25603 512 = true := rfl
private theorem oddChk_3p_m13_26 : checkOddTreeFuel 3 true true 13 44 9 26627 512 = true := rfl
private theorem oddChk_3p_m13_27 : checkOddTreeFuel 3 true true 13 44 9 27651 512 = true := rfl
private theorem oddChk_3p_m13_28 : checkOddTreeFuel 3 true true 13 44 9 28675 512 = true := rfl
private theorem oddChk_3p_m13_29 : checkOddTreeFuel 3 true true 13 44 9 29699 512 = true := rfl
private theorem oddChk_3p_m13_30 : checkOddTreeFuel 3 true true 13 44 9 30723 512 = true := rfl
private theorem oddChk_3p_m13_31 : checkOddTreeFuel 3 true true 13 44 9 31747 512 = true := rfl
private theorem oddChk_3p_m13_32 : checkOddTreeFuel 3 true true 13 44 9 32771 512 = true := rfl
private theorem oddChk_3p_m13_33 : checkOddTreeFuel 3 true true 13 44 9 33795 512 = true := rfl
private theorem oddChk_3p_m13_34 : checkOddTreeFuel 3 true true 13 44 9 34819 512 = true := rfl
private theorem oddChk_3p_m13_35 : checkOddTreeFuel 3 true true 13 44 9 35843 512 = true := rfl
private theorem oddChk_3p_m13_36 : checkOddTreeFuel 3 true true 13 44 9 36867 512 = true := rfl
private theorem oddChk_3p_m13_37 : checkOddTreeFuel 3 true true 13 44 9 37891 512 = true := rfl
private theorem oddChk_3p_m13_38 : checkOddTreeFuel 3 true true 13 44 9 38915 512 = true := rfl
private theorem oddChk_3p_m13_39 : checkOddTreeFuel 3 true true 13 44 9 39939 512 = true := rfl
private theorem oddChk_3p_m13_40 : checkOddTreeFuel 3 true true 13 44 9 40963 512 = true := rfl
private theorem oddChk_3p_m13_41 : checkOddTreeFuel 3 true true 13 44 9 41987 512 = true := rfl
private theorem oddChk_3p_m13_42 : checkOddTreeFuel 3 true true 13 44 9 43011 512 = true := rfl
private theorem oddChk_3p_m13_43 : checkOddTreeFuel 3 true true 13 44 9 44035 512 = true := rfl
private theorem oddChk_3p_m13_44 : checkOddTreeFuel 3 true true 13 44 9 45059 512 = true := rfl
private theorem oddChk_3p_m13_45 : checkOddTreeFuel 3 true true 13 44 8 46083 164 = true := rfl
private theorem oddChk_3p_m13_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 3 ≤ x) (hhi : x < 46411) :
    syrFuelUnif 3 true x 44 x (13 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inr hs3) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_18 (fun x19 hx19 hs19 hlo19 hhi19 => ?_) x18 hx18 hs18 hlo18 hhi18
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_19 (fun x20 hx20 hs20 hlo20 hhi20 => ?_) x19 hx19 hs19 hlo19 hhi19
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_20 (fun x21 hx21 hs21 hlo21 hhi21 => ?_) x20 hx20 hs20 hlo20 hhi20
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_21 (fun x22 hx22 hs22 hlo22 hhi22 => ?_) x21 hx21 hs21 hlo21 hhi21
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_22 (fun x23 hx23 hs23 hlo23 hhi23 => ?_) x22 hx22 hs22 hlo22 hhi22
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_23 (fun x24 hx24 hs24 hlo24 hhi24 => ?_) x23 hx23 hs23 hlo23 hhi23
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_24 (fun x25 hx25 hs25 hlo25 hhi25 => ?_) x24 hx24 hs24 hlo24 hhi24
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_25 (fun x26 hx26 hs26 hlo26 hhi26 => ?_) x25 hx25 hs25 hlo25 hhi25
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_26 (fun x27 hx27 hs27 hlo27 hhi27 => ?_) x26 hx26 hs26 hlo26 hhi26
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_27 (fun x28 hx28 hs28 hlo28 hhi28 => ?_) x27 hx27 hs27 hlo27 hhi27
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_28 (fun x29 hx29 hs29 hlo29 hhi29 => ?_) x28 hx28 hs28 hlo28 hhi28
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_29 (fun x30 hx30 hs30 hlo30 hhi30 => ?_) x29 hx29 hs29 hlo29 hhi29
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_30 (fun x31 hx31 hs31 hlo31 hhi31 => ?_) x30 hx30 hs30 hlo30 hhi30
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_31 (fun x32 hx32 hs32 hlo32 hhi32 => ?_) x31 hx31 hs31 hlo31 hhi31
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_32 (fun x33 hx33 hs33 hlo33 hhi33 => ?_) x32 hx32 hs32 hlo32 hhi32
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_33 (fun x34 hx34 hs34 hlo34 hhi34 => ?_) x33 hx33 hs33 hlo33 hhi33
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_34 (fun x35 hx35 hs35 hlo35 hhi35 => ?_) x34 hx34 hs34 hlo34 hhi34
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_35 (fun x36 hx36 hs36 hlo36 hhi36 => ?_) x35 hx35 hs35 hlo35 hhi35
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_36 (fun x37 hx37 hs37 hlo37 hhi37 => ?_) x36 hx36 hs36 hlo36 hhi36
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_37 (fun x38 hx38 hs38 hlo38 hhi38 => ?_) x37 hx37 hs37 hlo37 hhi37
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_38 (fun x39 hx39 hs39 hlo39 hhi39 => ?_) x38 hx38 hs38 hlo38 hhi38
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_39 (fun x40 hx40 hs40 hlo40 hhi40 => ?_) x39 hx39 hs39 hlo39 hhi39
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_40 (fun x41 hx41 hs41 hlo41 hhi41 => ?_) x40 hx40 hs40 hlo40 hhi40
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_41 (fun x42 hx42 hs42 hlo42 hhi42 => ?_) x41 hx41 hs41 hlo41 hhi41
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_42 (fun x43 hx43 hs43 hlo43 hhi43 => ?_) x42 hx42 hs42 hlo42 hhi42
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_43 (fun x44 hx44 hs44 hlo44 hhi44 => ?_) x43 hx43 hs43 hlo43 hhi43
  refine oddDropFuel_step (by decide) (by decide) oddChk_3p_m13_44 (fun x45 hx45 hs45 hlo45 hhi45 => ?_) x44 hx44 hs44 hlo44 hhi44
  exact checkOddTreeFuel_mem 8 46083 164 x45 (by decide) oddChk_3p_m13_45 (by decide) hx45 hs45 hlo45 (lt_of_lt_of_le hhi45 (by decide))

/-- **Record (`three_x_plus_one_thirteen_cycles_complete_zero_sieve`)**:
Unconditional ZERO-`N₀`-sieve complete classification of positive `13`-cycles of `3x + 1`:
ONLY `13×{1}` (`∀ i, C.t i = 1`), hence ZERO primitive `13`-cycles! -/
theorem three_x_plus_one_thirteen_cycles_complete_zero_sieve (C : AxbMCycle 3 1 13) :
    (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  have hK := three_plus_thirteen_K_le_11717 C
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  obtain ⟨_, _, hpos, hub⟩ := three_plus_product_and_linear_form C i₀ hmin
  have hu_eq : (C.u i₀ : ℝ) - 1 = (1 : ℝ) * (C.t i₀ : ℝ) := by
    have h := three_u_cast (Or.inl rfl) C i₀
    have hR : (C.u i₀ : ℝ) = (C.t i₀ : ℝ) + 1 := by exact_mod_cast h
    linarith
  rw [hu_eq] at hub
  obtain ⟨hL3, hU3, _, _, _, _⟩ := NineAndSevenXMinusHigherCyclesZeroPNT.fp_log2_brackets_12
  obtain ⟨h2lo, _, _, _, _, _⟩ := log257_bounds_15
  push_cast at h2lo
  have hgap := NineAndSevenXMinusHigherCyclesZeroPNT.checkFPGapPlusRange_sound
    1584962500721 1584962500722 (10 ^ 12) 404116858 14 13 11717 fpChk_3p_m13 C.K C.m_le_K hK
  have ht := NineAndSevenXMinusHigherCyclesZeroPNT.t_min_lt_of_fpGap_plus
    (a := 3) (d := 1) (m := 13) (K := C.K) (S := C.S) (t₀ := C.t i₀) (Tcert := 46411)
    (L := 1584962500721) (U := 1584962500722) (M := 10 ^ 12) (C := 404116858)
    (by omega) C.K_pos (by norm_num) (by omega) (C.ht_pos i₀)
    (by push_cast; exact hL3) (by push_cast; exact hU3) (by simpa using hpos) (by simpa using hub)
    hgap (by norm_num; linarith)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
    exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
      (oddChk_3p_m13_range (C.t i₀) (C.ht_odd i₀) hndvd hge3 ht)
  have hall := all_valleys_eq_of_fixed C i₀ h1 (fun i hi => (step_3p1_1 C i hi).2.2)
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

/-- Unconditional ZERO-`N₀`-sieve non-existence of primitive `13`-cycles of `3x + 1`. -/
theorem three_x_plus_one_no_primitive_thirteen_cycle_zero_sieve (C : AxbMCycle 3 1 13) :
    ¬ C.IsPrimitive :=
  (three_x_plus_one_thirteen_cycles_complete_zero_sieve C).2

/-- Direct lift to committed `MCycle 13`: EVERY `C : MCycle 13` satisfies `∀ i, C.x i = 1`,
`¬ Function.Injective C.x`, and `¬ (mCycle_to_axbMCycle C).IsPrimitive`. -/
theorem mCycle_thirteen_all_one_zero_sieve (C : MCycle 13) :
    (∀ i, C.x i = 1) ∧ ¬ Function.Injective C.x ∧
      ¬ (mCycle_to_axbMCycle C).IsPrimitive := by
  have h := three_x_plus_one_thirteen_cycles_complete_zero_sieve (mCycle_to_axbMCycle C)
  have hx : ∀ i, C.x i = 1 := h.1
  refine ⟨hx, ?_, h.2⟩
  intro hinj
  have h01 : C.x ⟨0, by decide⟩ = C.x ⟨1, by decide⟩ := by rw [hx, hx]
  have heq := hinj h01
  have : (0 : ℕ) = 1 := congrArg Fin.val heq
  omega

end ThreeXPlusOneThirteenCycles

/-! ## §2 & §3. Higher Route-C (`13+ m=7`, `17+ m=6`) & Complete `a ∈ [103..151]` (`B = 8 / 2^{63}`) Census -/

section RouteCOneHundredThreeToOneHundredFiftyOne

private theorem thirteen_m7_D :
    ∑ j ∈ Finset.range 7, (((2564949357461536736053487441565318604805267948 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((351798 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_thirteen_m7 :
    checkFareyChain 7 351798 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2564949357461536736053487441565318604805267941 2564949357461536736053487441565318604805267948 (2 ^ 54 - 1) 90587
      [(329811, 54050582435340859, 14606529643048219, 30194214536563046, 8159628810743347, 368, 375),
       (90588, 201130, 54353, 14903817, 4027580, 103, 103)] = true := rfl

private theorem thirteen_m7_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 13 b 7) (i₀ : Fin 7) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 90587 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log13_45
    (by simp only [show (7 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact thirteen_m7_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 13) (m := 7) (Dnum := 351798) (E := 54)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log13_45 hD_bound
    [(329811, 54050582435340859, 14606529643048219, 30194214536563046, 8159628810743347, 368, 375),
       (90588, 201130, 54353, 14903817, 4027580, 103, 103)] (2 ^ 54 - 1) 90587 fareyChk_thirteen_m7 (by omega)

private theorem fpChkP_thirteen_m7_0 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 1 1024 = true := rfl
private theorem fpChkP_thirteen_m7_1 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 1025 1024 = true := rfl
private theorem fpChkP_thirteen_m7_2 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 2049 1024 = true := rfl
private theorem fpChkP_thirteen_m7_3 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 3073 1024 = true := rfl
private theorem fpChkP_thirteen_m7_4 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 4097 1024 = true := rfl
private theorem fpChkP_thirteen_m7_5 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 5121 1024 = true := rfl
private theorem fpChkP_thirteen_m7_6 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 6145 1024 = true := rfl
private theorem fpChkP_thirteen_m7_7 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 7169 1024 = true := rfl
private theorem fpChkP_thirteen_m7_8 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 8193 1024 = true := rfl
private theorem fpChkP_thirteen_m7_9 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 9217 1024 = true := rfl
private theorem fpChkP_thirteen_m7_10 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 10241 1024 = true := rfl
private theorem fpChkP_thirteen_m7_11 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 11265 1024 = true := rfl
private theorem fpChkP_thirteen_m7_12 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 12289 1024 = true := rfl
private theorem fpChkP_thirteen_m7_13 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 13313 1024 = true := rfl
private theorem fpChkP_thirteen_m7_14 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 14337 1024 = true := rfl
private theorem fpChkP_thirteen_m7_15 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 15361 1024 = true := rfl
private theorem fpChkP_thirteen_m7_16 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 16385 1024 = true := rfl
private theorem fpChkP_thirteen_m7_17 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 17409 1024 = true := rfl
private theorem fpChkP_thirteen_m7_18 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 18433 1024 = true := rfl
private theorem fpChkP_thirteen_m7_19 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 19457 1024 = true := rfl
private theorem fpChkP_thirteen_m7_20 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 20481 1024 = true := rfl
private theorem fpChkP_thirteen_m7_21 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 21505 1024 = true := rfl
private theorem fpChkP_thirteen_m7_22 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 22529 1024 = true := rfl
private theorem fpChkP_thirteen_m7_23 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 23553 1024 = true := rfl
private theorem fpChkP_thirteen_m7_24 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 24577 1024 = true := rfl
private theorem fpChkP_thirteen_m7_25 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 25601 1024 = true := rfl
private theorem fpChkP_thirteen_m7_26 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 26625 1024 = true := rfl
private theorem fpChkP_thirteen_m7_27 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 27649 1024 = true := rfl
private theorem fpChkP_thirteen_m7_28 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 28673 1024 = true := rfl
private theorem fpChkP_thirteen_m7_29 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 29697 1024 = true := rfl
private theorem fpChkP_thirteen_m7_30 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 30721 1024 = true := rfl
private theorem fpChkP_thirteen_m7_31 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 31745 1024 = true := rfl
private theorem fpChkP_thirteen_m7_32 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 32769 1024 = true := rfl
private theorem fpChkP_thirteen_m7_33 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 33793 1024 = true := rfl
private theorem fpChkP_thirteen_m7_34 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 34817 1024 = true := rfl
private theorem fpChkP_thirteen_m7_35 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 35841 1024 = true := rfl
private theorem fpChkP_thirteen_m7_36 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 36865 1024 = true := rfl
private theorem fpChkP_thirteen_m7_37 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 37889 1024 = true := rfl
private theorem fpChkP_thirteen_m7_38 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 38913 1024 = true := rfl
private theorem fpChkP_thirteen_m7_39 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 39937 1024 = true := rfl
private theorem fpChkP_thirteen_m7_40 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 40961 1024 = true := rfl
private theorem fpChkP_thirteen_m7_41 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 41985 1024 = true := rfl
private theorem fpChkP_thirteen_m7_42 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 43009 1024 = true := rfl
private theorem fpChkP_thirteen_m7_43 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 44033 1024 = true := rfl
private theorem fpChkP_thirteen_m7_44 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 45057 1024 = true := rfl
private theorem fpChkP_thirteen_m7_45 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 46081 1024 = true := rfl
private theorem fpChkP_thirteen_m7_46 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 47105 1024 = true := rfl
private theorem fpChkP_thirteen_m7_47 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 48129 1024 = true := rfl
private theorem fpChkP_thirteen_m7_48 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 49153 1024 = true := rfl
private theorem fpChkP_thirteen_m7_49 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 50177 1024 = true := rfl
private theorem fpChkP_thirteen_m7_50 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 51201 1024 = true := rfl
private theorem fpChkP_thirteen_m7_51 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 52225 1024 = true := rfl
private theorem fpChkP_thirteen_m7_52 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 53249 1024 = true := rfl
private theorem fpChkP_thirteen_m7_53 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 54273 1024 = true := rfl
private theorem fpChkP_thirteen_m7_54 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 55297 1024 = true := rfl
private theorem fpChkP_thirteen_m7_55 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 56321 1024 = true := rfl
private theorem fpChkP_thirteen_m7_56 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 57345 1024 = true := rfl
private theorem fpChkP_thirteen_m7_57 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 58369 1024 = true := rfl
private theorem fpChkP_thirteen_m7_58 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 59393 1024 = true := rfl
private theorem fpChkP_thirteen_m7_59 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 60417 1024 = true := rfl
private theorem fpChkP_thirteen_m7_60 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 61441 1024 = true := rfl
private theorem fpChkP_thirteen_m7_61 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 62465 1024 = true := rfl
private theorem fpChkP_thirteen_m7_62 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 63489 1024 = true := rfl
private theorem fpChkP_thirteen_m7_63 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 64513 1024 = true := rfl
private theorem fpChkP_thirteen_m7_64 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 65537 1024 = true := rfl
private theorem fpChkP_thirteen_m7_65 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 66561 1024 = true := rfl
private theorem fpChkP_thirteen_m7_66 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 67585 1024 = true := rfl
private theorem fpChkP_thirteen_m7_67 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 68609 1024 = true := rfl
private theorem fpChkP_thirteen_m7_68 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 69633 1024 = true := rfl
private theorem fpChkP_thirteen_m7_69 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 70657 1024 = true := rfl
private theorem fpChkP_thirteen_m7_70 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 71681 1024 = true := rfl
private theorem fpChkP_thirteen_m7_71 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 72705 1024 = true := rfl
private theorem fpChkP_thirteen_m7_72 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 73729 1024 = true := rfl
private theorem fpChkP_thirteen_m7_73 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 74753 1024 = true := rfl
private theorem fpChkP_thirteen_m7_74 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 75777 1024 = true := rfl
private theorem fpChkP_thirteen_m7_75 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 76801 1024 = true := rfl
private theorem fpChkP_thirteen_m7_76 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 77825 1024 = true := rfl
private theorem fpChkP_thirteen_m7_77 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 78849 1024 = true := rfl
private theorem fpChkP_thirteen_m7_78 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 79873 1024 = true := rfl
private theorem fpChkP_thirteen_m7_79 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 80897 1024 = true := rfl
private theorem fpChkP_thirteen_m7_80 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 81921 1024 = true := rfl
private theorem fpChkP_thirteen_m7_81 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 82945 1024 = true := rfl
private theorem fpChkP_thirteen_m7_82 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 83969 1024 = true := rfl
private theorem fpChkP_thirteen_m7_83 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 84993 1024 = true := rfl
private theorem fpChkP_thirteen_m7_84 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 86017 1024 = true := rfl
private theorem fpChkP_thirteen_m7_85 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 87041 1024 = true := rfl
private theorem fpChkP_thirteen_m7_86 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 88065 1024 = true := rfl
private theorem fpChkP_thirteen_m7_87 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 10 89089 1024 = true := rfl
private theorem fpChkP_thirteen_m7_88 : checkFPPlusTree 7 3700439718141 3700439718142 18208838 9 90113 475 = true := rfl
private theorem fpChkP_thirteen_m7_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 90587) :
    fpGapOkPlus 7 3700439718141 3700439718142 18208838 k := by
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_11 (fun k12 hlo12 hhi12 => ?_) k11 hlo11 hhi11
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_12 (fun k13 hlo13 hhi13 => ?_) k12 hlo12 hhi12
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_13 (fun k14 hlo14 hhi14 => ?_) k13 hlo13 hhi13
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_14 (fun k15 hlo15 hhi15 => ?_) k14 hlo14 hhi14
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_15 (fun k16 hlo16 hhi16 => ?_) k15 hlo15 hhi15
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_16 (fun k17 hlo17 hhi17 => ?_) k16 hlo16 hhi16
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_17 (fun k18 hlo18 hhi18 => ?_) k17 hlo17 hhi17
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_18 (fun k19 hlo19 hhi19 => ?_) k18 hlo18 hhi18
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_19 (fun k20 hlo20 hhi20 => ?_) k19 hlo19 hhi19
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_20 (fun k21 hlo21 hhi21 => ?_) k20 hlo20 hhi20
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_21 (fun k22 hlo22 hhi22 => ?_) k21 hlo21 hhi21
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_22 (fun k23 hlo23 hhi23 => ?_) k22 hlo22 hhi22
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_23 (fun k24 hlo24 hhi24 => ?_) k23 hlo23 hhi23
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_24 (fun k25 hlo25 hhi25 => ?_) k24 hlo24 hhi24
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_25 (fun k26 hlo26 hhi26 => ?_) k25 hlo25 hhi25
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_26 (fun k27 hlo27 hhi27 => ?_) k26 hlo26 hhi26
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_27 (fun k28 hlo28 hhi28 => ?_) k27 hlo27 hhi27
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_28 (fun k29 hlo29 hhi29 => ?_) k28 hlo28 hhi28
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_29 (fun k30 hlo30 hhi30 => ?_) k29 hlo29 hhi29
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_30 (fun k31 hlo31 hhi31 => ?_) k30 hlo30 hhi30
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_31 (fun k32 hlo32 hhi32 => ?_) k31 hlo31 hhi31
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_32 (fun k33 hlo33 hhi33 => ?_) k32 hlo32 hhi32
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_33 (fun k34 hlo34 hhi34 => ?_) k33 hlo33 hhi33
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_34 (fun k35 hlo35 hhi35 => ?_) k34 hlo34 hhi34
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_35 (fun k36 hlo36 hhi36 => ?_) k35 hlo35 hhi35
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_36 (fun k37 hlo37 hhi37 => ?_) k36 hlo36 hhi36
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_37 (fun k38 hlo38 hhi38 => ?_) k37 hlo37 hhi37
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_38 (fun k39 hlo39 hhi39 => ?_) k38 hlo38 hhi38
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_39 (fun k40 hlo40 hhi40 => ?_) k39 hlo39 hhi39
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_40 (fun k41 hlo41 hhi41 => ?_) k40 hlo40 hhi40
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_41 (fun k42 hlo42 hhi42 => ?_) k41 hlo41 hhi41
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_42 (fun k43 hlo43 hhi43 => ?_) k42 hlo42 hhi42
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_43 (fun k44 hlo44 hhi44 => ?_) k43 hlo43 hhi43
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_44 (fun k45 hlo45 hhi45 => ?_) k44 hlo44 hhi44
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_45 (fun k46 hlo46 hhi46 => ?_) k45 hlo45 hhi45
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_46 (fun k47 hlo47 hhi47 => ?_) k46 hlo46 hhi46
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_47 (fun k48 hlo48 hhi48 => ?_) k47 hlo47 hhi47
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_48 (fun k49 hlo49 hhi49 => ?_) k48 hlo48 hhi48
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_49 (fun k50 hlo50 hhi50 => ?_) k49 hlo49 hhi49
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_50 (fun k51 hlo51 hhi51 => ?_) k50 hlo50 hhi50
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_51 (fun k52 hlo52 hhi52 => ?_) k51 hlo51 hhi51
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_52 (fun k53 hlo53 hhi53 => ?_) k52 hlo52 hhi52
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_53 (fun k54 hlo54 hhi54 => ?_) k53 hlo53 hhi53
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_54 (fun k55 hlo55 hhi55 => ?_) k54 hlo54 hhi54
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_55 (fun k56 hlo56 hhi56 => ?_) k55 hlo55 hhi55
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_56 (fun k57 hlo57 hhi57 => ?_) k56 hlo56 hhi56
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_57 (fun k58 hlo58 hhi58 => ?_) k57 hlo57 hhi57
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_58 (fun k59 hlo59 hhi59 => ?_) k58 hlo58 hhi58
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_59 (fun k60 hlo60 hhi60 => ?_) k59 hlo59 hhi59
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_60 (fun k61 hlo61 hhi61 => ?_) k60 hlo60 hhi60
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_61 (fun k62 hlo62 hhi62 => ?_) k61 hlo61 hhi61
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_62 (fun k63 hlo63 hhi63 => ?_) k62 hlo62 hhi62
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_63 (fun k64 hlo64 hhi64 => ?_) k63 hlo63 hhi63
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_64 (fun k65 hlo65 hhi65 => ?_) k64 hlo64 hhi64
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_65 (fun k66 hlo66 hhi66 => ?_) k65 hlo65 hhi65
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_66 (fun k67 hlo67 hhi67 => ?_) k66 hlo66 hhi66
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_67 (fun k68 hlo68 hhi68 => ?_) k67 hlo67 hhi67
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_68 (fun k69 hlo69 hhi69 => ?_) k68 hlo68 hhi68
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_69 (fun k70 hlo70 hhi70 => ?_) k69 hlo69 hhi69
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_70 (fun k71 hlo71 hhi71 => ?_) k70 hlo70 hhi70
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_71 (fun k72 hlo72 hhi72 => ?_) k71 hlo71 hhi71
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_72 (fun k73 hlo73 hhi73 => ?_) k72 hlo72 hhi72
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_73 (fun k74 hlo74 hhi74 => ?_) k73 hlo73 hhi73
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_74 (fun k75 hlo75 hhi75 => ?_) k74 hlo74 hhi74
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_75 (fun k76 hlo76 hhi76 => ?_) k75 hlo75 hhi75
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_76 (fun k77 hlo77 hhi77 => ?_) k76 hlo76 hhi76
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_77 (fun k78 hlo78 hhi78 => ?_) k77 hlo77 hhi77
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_78 (fun k79 hlo79 hhi79 => ?_) k78 hlo78 hhi78
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_79 (fun k80 hlo80 hhi80 => ?_) k79 hlo79 hhi79
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_80 (fun k81 hlo81 hhi81 => ?_) k80 hlo80 hhi80
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_81 (fun k82 hlo82 hhi82 => ?_) k81 hlo81 hhi81
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_82 (fun k83 hlo83 hhi83 => ?_) k82 hlo82 hhi82
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_83 (fun k84 hlo84 hhi84 => ?_) k83 hlo83 hhi83
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_84 (fun k85 hlo85 hhi85 => ?_) k84 hlo84 hhi84
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_85 (fun k86 hlo86 hhi86 => ?_) k85 hlo85 hhi85
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_86 (fun k87 hlo87 hhi87 => ?_) k86 hlo86 hhi86
  refine fpPlus_step (by decide) fpChkP_thirteen_m7_87 (fun k88 hlo88 hhi88 => ?_) k87 hlo87 hhi87
  exact checkFPPlusTree_mem_local 9 90113 475 k88 (by decide) fpChkP_thirteen_m7_88 hlo88 (Nat.lt_of_le_of_lt hhi88 (by decide))

private theorem oddChkP_thirteen_m7_0 : checkOddTreeFuel 13 true false 7 39 9 1 512 = true := rfl
private theorem oddChkP_thirteen_m7_1 : checkOddTreeFuel 13 true false 7 39 9 1025 512 = true := rfl
private theorem oddChkP_thirteen_m7_2 : checkOddTreeFuel 13 true false 7 39 9 2049 512 = true := rfl
private theorem oddChkP_thirteen_m7_3 : checkOddTreeFuel 13 true false 7 39 9 3073 512 = true := rfl
private theorem oddChkP_thirteen_m7_4 : checkOddTreeFuel 13 true false 7 39 9 4097 512 = true := rfl
private theorem oddChkP_thirteen_m7_5 : checkOddTreeFuel 13 true false 7 39 9 5121 512 = true := rfl
private theorem oddChkP_thirteen_m7_6 : checkOddTreeFuel 13 true false 7 39 9 6145 512 = true := rfl
private theorem oddChkP_thirteen_m7_7 : checkOddTreeFuel 13 true false 7 39 9 7169 512 = true := rfl
private theorem oddChkP_thirteen_m7_8 : checkOddTreeFuel 13 true false 7 39 9 8193 512 = true := rfl
private theorem oddChkP_thirteen_m7_9 : checkOddTreeFuel 13 true false 7 39 9 9217 512 = true := rfl
private theorem oddChkP_thirteen_m7_10 : checkOddTreeFuel 13 true false 7 39 9 10241 512 = true := rfl
private theorem oddChkP_thirteen_m7_11 : checkOddTreeFuel 13 true false 7 39 9 11265 512 = true := rfl
private theorem oddChkP_thirteen_m7_12 : checkOddTreeFuel 13 true false 7 39 9 12289 512 = true := rfl
private theorem oddChkP_thirteen_m7_13 : checkOddTreeFuel 13 true false 7 39 9 13313 512 = true := rfl
private theorem oddChkP_thirteen_m7_14 : checkOddTreeFuel 13 true false 7 39 9 14337 512 = true := rfl
private theorem oddChkP_thirteen_m7_15 : checkOddTreeFuel 13 true false 7 39 9 15361 512 = true := rfl
private theorem oddChkP_thirteen_m7_16 : checkOddTreeFuel 13 true false 7 39 9 16385 512 = true := rfl
private theorem oddChkP_thirteen_m7_17 : checkOddTreeFuel 13 true false 7 39 9 17409 512 = true := rfl
private theorem oddChkP_thirteen_m7_18 : checkOddTreeFuel 13 true false 7 39 9 18433 512 = true := rfl
private theorem oddChkP_thirteen_m7_19 : checkOddTreeFuel 13 true false 7 39 9 19457 512 = true := rfl
private theorem oddChkP_thirteen_m7_20 : checkOddTreeFuel 13 true false 7 39 9 20481 512 = true := rfl
private theorem oddChkP_thirteen_m7_21 : checkOddTreeFuel 13 true false 7 39 9 21505 512 = true := rfl
private theorem oddChkP_thirteen_m7_22 : checkOddTreeFuel 13 true false 7 39 9 22529 512 = true := rfl
private theorem oddChkP_thirteen_m7_23 : checkOddTreeFuel 13 true false 7 39 9 23553 512 = true := rfl
private theorem oddChkP_thirteen_m7_24 : checkOddTreeFuel 13 true false 7 39 9 24577 512 = true := rfl
private theorem oddChkP_thirteen_m7_25 : checkOddTreeFuel 13 true false 7 39 9 25601 512 = true := rfl
private theorem oddChkP_thirteen_m7_26 : checkOddTreeFuel 13 true false 7 39 9 26625 512 = true := rfl
private theorem oddChkP_thirteen_m7_27 : checkOddTreeFuel 13 true false 7 39 9 27649 512 = true := rfl
private theorem oddChkP_thirteen_m7_28 : checkOddTreeFuel 13 true false 7 39 9 28673 512 = true := rfl
private theorem oddChkP_thirteen_m7_29 : checkOddTreeFuel 13 true false 7 39 9 29697 512 = true := rfl
private theorem oddChkP_thirteen_m7_30 : checkOddTreeFuel 13 true false 7 39 9 30721 512 = true := rfl
private theorem oddChkP_thirteen_m7_31 : checkOddTreeFuel 13 true false 7 39 9 31745 512 = true := rfl
private theorem oddChkP_thirteen_m7_32 : checkOddTreeFuel 13 true false 7 39 9 32769 512 = true := rfl
private theorem oddChkP_thirteen_m7_33 : checkOddTreeFuel 13 true false 7 39 9 33793 512 = true := rfl
private theorem oddChkP_thirteen_m7_34 : checkOddTreeFuel 13 true false 7 39 9 34817 512 = true := rfl
private theorem oddChkP_thirteen_m7_35 : checkOddTreeFuel 13 true false 7 39 9 35841 512 = true := rfl
private theorem oddChkP_thirteen_m7_36 : checkOddTreeFuel 13 true false 7 39 9 36865 512 = true := rfl
private theorem oddChkP_thirteen_m7_37 : checkOddTreeFuel 13 true false 7 39 9 37889 512 = true := rfl
private theorem oddChkP_thirteen_m7_38 : checkOddTreeFuel 13 true false 7 39 9 38913 512 = true := rfl
private theorem oddChkP_thirteen_m7_39 : checkOddTreeFuel 13 true false 7 39 9 39937 512 = true := rfl
private theorem oddChkP_thirteen_m7_40 : checkOddTreeFuel 13 true false 7 39 9 40961 512 = true := rfl
private theorem oddChkP_thirteen_m7_41 : checkOddTreeFuel 13 true false 7 39 9 41985 512 = true := rfl
private theorem oddChkP_thirteen_m7_42 : checkOddTreeFuel 13 true false 7 39 9 43009 512 = true := rfl
private theorem oddChkP_thirteen_m7_43 : checkOddTreeFuel 13 true false 7 39 9 44033 512 = true := rfl
private theorem oddChkP_thirteen_m7_44 : checkOddTreeFuel 13 true false 7 39 9 45057 512 = true := rfl
private theorem oddChkP_thirteen_m7_45 : checkOddTreeFuel 13 true false 7 39 9 46081 512 = true := rfl
private theorem oddChkP_thirteen_m7_46 : checkOddTreeFuel 13 true false 7 39 9 47105 512 = true := rfl
private theorem oddChkP_thirteen_m7_47 : checkOddTreeFuel 13 true false 7 39 9 48129 512 = true := rfl
private theorem oddChkP_thirteen_m7_48 : checkOddTreeFuel 13 true false 7 39 9 49153 512 = true := rfl
private theorem oddChkP_thirteen_m7_49 : checkOddTreeFuel 13 true false 7 39 7 50177 122 = true := rfl
private theorem oddChkP_thirteen_m7_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 50420) :
    syrFuelUnif 13 true x 39 x (7 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_18 (fun x19 hx19 hs19 hlo19 hhi19 => ?_) x18 hx18 hs18 hlo18 hhi18
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_19 (fun x20 hx20 hs20 hlo20 hhi20 => ?_) x19 hx19 hs19 hlo19 hhi19
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_20 (fun x21 hx21 hs21 hlo21 hhi21 => ?_) x20 hx20 hs20 hlo20 hhi20
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_21 (fun x22 hx22 hs22 hlo22 hhi22 => ?_) x21 hx21 hs21 hlo21 hhi21
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_22 (fun x23 hx23 hs23 hlo23 hhi23 => ?_) x22 hx22 hs22 hlo22 hhi22
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_23 (fun x24 hx24 hs24 hlo24 hhi24 => ?_) x23 hx23 hs23 hlo23 hhi23
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_24 (fun x25 hx25 hs25 hlo25 hhi25 => ?_) x24 hx24 hs24 hlo24 hhi24
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_25 (fun x26 hx26 hs26 hlo26 hhi26 => ?_) x25 hx25 hs25 hlo25 hhi25
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_26 (fun x27 hx27 hs27 hlo27 hhi27 => ?_) x26 hx26 hs26 hlo26 hhi26
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_27 (fun x28 hx28 hs28 hlo28 hhi28 => ?_) x27 hx27 hs27 hlo27 hhi27
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_28 (fun x29 hx29 hs29 hlo29 hhi29 => ?_) x28 hx28 hs28 hlo28 hhi28
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_29 (fun x30 hx30 hs30 hlo30 hhi30 => ?_) x29 hx29 hs29 hlo29 hhi29
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_30 (fun x31 hx31 hs31 hlo31 hhi31 => ?_) x30 hx30 hs30 hlo30 hhi30
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_31 (fun x32 hx32 hs32 hlo32 hhi32 => ?_) x31 hx31 hs31 hlo31 hhi31
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_32 (fun x33 hx33 hs33 hlo33 hhi33 => ?_) x32 hx32 hs32 hlo32 hhi32
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_33 (fun x34 hx34 hs34 hlo34 hhi34 => ?_) x33 hx33 hs33 hlo33 hhi33
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_34 (fun x35 hx35 hs35 hlo35 hhi35 => ?_) x34 hx34 hs34 hlo34 hhi34
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_35 (fun x36 hx36 hs36 hlo36 hhi36 => ?_) x35 hx35 hs35 hlo35 hhi35
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_36 (fun x37 hx37 hs37 hlo37 hhi37 => ?_) x36 hx36 hs36 hlo36 hhi36
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_37 (fun x38 hx38 hs38 hlo38 hhi38 => ?_) x37 hx37 hs37 hlo37 hhi37
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_38 (fun x39 hx39 hs39 hlo39 hhi39 => ?_) x38 hx38 hs38 hlo38 hhi38
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_39 (fun x40 hx40 hs40 hlo40 hhi40 => ?_) x39 hx39 hs39 hlo39 hhi39
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_40 (fun x41 hx41 hs41 hlo41 hhi41 => ?_) x40 hx40 hs40 hlo40 hhi40
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_41 (fun x42 hx42 hs42 hlo42 hhi42 => ?_) x41 hx41 hs41 hlo41 hhi41
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_42 (fun x43 hx43 hs43 hlo43 hhi43 => ?_) x42 hx42 hs42 hlo42 hhi42
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_43 (fun x44 hx44 hs44 hlo44 hhi44 => ?_) x43 hx43 hs43 hlo43 hhi43
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_44 (fun x45 hx45 hs45 hlo45 hhi45 => ?_) x44 hx44 hs44 hlo44 hhi44
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_45 (fun x46 hx46 hs46 hlo46 hhi46 => ?_) x45 hx45 hs45 hlo45 hhi45
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_46 (fun x47 hx47 hs47 hlo47 hhi47 => ?_) x46 hx46 hs46 hlo46 hhi46
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_47 (fun x48 hx48 hs48 hlo48 hhi48 => ?_) x47 hx47 hs47 hlo47 hhi47
  refine oddDropFuel_step (by decide) (by decide) oddChkP_thirteen_m7_48 (fun x49 hx49 hs49 hlo49 hhi49 => ?_) x48 hx48 hs48 hlo48 hhi48
  exact checkOddTreeFuel_mem 7 50177 122 x49 (by decide) oddChkP_thirteen_m7_49 (by decide) hx49 hs49 hlo49 (lt_of_lt_of_le hhi49 (by decide))

/-- **`13x + 1, m = 7`: EMPTY (`False`)** -/
theorem thirteen_plus_m7_empty (C : AxbMCycle 13 1 7) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := thirteen_m7_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_thirteen_m7_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 18208838) (Tcert := 50420) (by decide) (by decide) C i₀ hmin
    fp_ratio_13 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_thirteen_m7_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem seventeen_m6_D :
    ∑ j ∈ Finset.range 6, (((2833213344056216080249534617873126535588203015 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((151018 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_seventeen_m6 :
    checkFareyChain 6 151018 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 2833213344056216080249534617873126535588203010 2833213344056216080249534617873126535588203015 (2 ^ 55 - 1) 39264
      [(147998, 91179317878888068, 22307069549040025, 82349246549674897, 20146787811405418, 379, 392),
       (39265, 149875, 36667, 583003, 142632, 104, 81)] = true := rfl

private theorem seventeen_m6_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 17 b 6) (i₀ : Fin 6) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 39264 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log17_45
    (by simp only [show (6 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact seventeen_m6_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 17) (m := 6) (Dnum := 151018) (E := 55)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log17_45 hD_bound
    [(147998, 91179317878888068, 22307069549040025, 82349246549674897, 20146787811405418, 379, 392),
       (39265, 149875, 36667, 583003, 142632, 104, 81)] (2 ^ 55 - 1) 39264 fareyChk_seventeen_m6 (by omega)

private theorem fpChkP_seventeen_m6_0 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 1 1024 = true := rfl
private theorem fpChkP_seventeen_m6_1 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 1025 1024 = true := rfl
private theorem fpChkP_seventeen_m6_2 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 2049 1024 = true := rfl
private theorem fpChkP_seventeen_m6_3 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 3073 1024 = true := rfl
private theorem fpChkP_seventeen_m6_4 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 4097 1024 = true := rfl
private theorem fpChkP_seventeen_m6_5 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 5121 1024 = true := rfl
private theorem fpChkP_seventeen_m6_6 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 6145 1024 = true := rfl
private theorem fpChkP_seventeen_m6_7 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 7169 1024 = true := rfl
private theorem fpChkP_seventeen_m6_8 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 8193 1024 = true := rfl
private theorem fpChkP_seventeen_m6_9 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 9217 1024 = true := rfl
private theorem fpChkP_seventeen_m6_10 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 10241 1024 = true := rfl
private theorem fpChkP_seventeen_m6_11 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 11265 1024 = true := rfl
private theorem fpChkP_seventeen_m6_12 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 12289 1024 = true := rfl
private theorem fpChkP_seventeen_m6_13 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 13313 1024 = true := rfl
private theorem fpChkP_seventeen_m6_14 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 14337 1024 = true := rfl
private theorem fpChkP_seventeen_m6_15 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 15361 1024 = true := rfl
private theorem fpChkP_seventeen_m6_16 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 16385 1024 = true := rfl
private theorem fpChkP_seventeen_m6_17 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 17409 1024 = true := rfl
private theorem fpChkP_seventeen_m6_18 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 18433 1024 = true := rfl
private theorem fpChkP_seventeen_m6_19 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 19457 1024 = true := rfl
private theorem fpChkP_seventeen_m6_20 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 20481 1024 = true := rfl
private theorem fpChkP_seventeen_m6_21 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 21505 1024 = true := rfl
private theorem fpChkP_seventeen_m6_22 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 22529 1024 = true := rfl
private theorem fpChkP_seventeen_m6_23 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 23553 1024 = true := rfl
private theorem fpChkP_seventeen_m6_24 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 24577 1024 = true := rfl
private theorem fpChkP_seventeen_m6_25 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 25601 1024 = true := rfl
private theorem fpChkP_seventeen_m6_26 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 26625 1024 = true := rfl
private theorem fpChkP_seventeen_m6_27 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 27649 1024 = true := rfl
private theorem fpChkP_seventeen_m6_28 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 28673 1024 = true := rfl
private theorem fpChkP_seventeen_m6_29 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 29697 1024 = true := rfl
private theorem fpChkP_seventeen_m6_30 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 30721 1024 = true := rfl
private theorem fpChkP_seventeen_m6_31 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 31745 1024 = true := rfl
private theorem fpChkP_seventeen_m6_32 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 32769 1024 = true := rfl
private theorem fpChkP_seventeen_m6_33 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 33793 1024 = true := rfl
private theorem fpChkP_seventeen_m6_34 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 34817 1024 = true := rfl
private theorem fpChkP_seventeen_m6_35 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 35841 1024 = true := rfl
private theorem fpChkP_seventeen_m6_36 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 36865 1024 = true := rfl
private theorem fpChkP_seventeen_m6_37 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 10 37889 1024 = true := rfl
private theorem fpChkP_seventeen_m6_38 : checkFPPlusTree 6 4087462841250 4087462841251 27138619 9 38913 352 = true := rfl
private theorem fpChkP_seventeen_m6_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 39264) :
    fpGapOkPlus 6 4087462841250 4087462841251 27138619 k := by
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_0 (fun k1 hlo1 hhi1 => ?_) k hk1 hkhi
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_1 (fun k2 hlo2 hhi2 => ?_) k1 hlo1 hhi1
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_2 (fun k3 hlo3 hhi3 => ?_) k2 hlo2 hhi2
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_3 (fun k4 hlo4 hhi4 => ?_) k3 hlo3 hhi3
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_4 (fun k5 hlo5 hhi5 => ?_) k4 hlo4 hhi4
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_5 (fun k6 hlo6 hhi6 => ?_) k5 hlo5 hhi5
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_6 (fun k7 hlo7 hhi7 => ?_) k6 hlo6 hhi6
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_7 (fun k8 hlo8 hhi8 => ?_) k7 hlo7 hhi7
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_8 (fun k9 hlo9 hhi9 => ?_) k8 hlo8 hhi8
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_9 (fun k10 hlo10 hhi10 => ?_) k9 hlo9 hhi9
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_10 (fun k11 hlo11 hhi11 => ?_) k10 hlo10 hhi10
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_11 (fun k12 hlo12 hhi12 => ?_) k11 hlo11 hhi11
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_12 (fun k13 hlo13 hhi13 => ?_) k12 hlo12 hhi12
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_13 (fun k14 hlo14 hhi14 => ?_) k13 hlo13 hhi13
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_14 (fun k15 hlo15 hhi15 => ?_) k14 hlo14 hhi14
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_15 (fun k16 hlo16 hhi16 => ?_) k15 hlo15 hhi15
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_16 (fun k17 hlo17 hhi17 => ?_) k16 hlo16 hhi16
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_17 (fun k18 hlo18 hhi18 => ?_) k17 hlo17 hhi17
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_18 (fun k19 hlo19 hhi19 => ?_) k18 hlo18 hhi18
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_19 (fun k20 hlo20 hhi20 => ?_) k19 hlo19 hhi19
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_20 (fun k21 hlo21 hhi21 => ?_) k20 hlo20 hhi20
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_21 (fun k22 hlo22 hhi22 => ?_) k21 hlo21 hhi21
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_22 (fun k23 hlo23 hhi23 => ?_) k22 hlo22 hhi22
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_23 (fun k24 hlo24 hhi24 => ?_) k23 hlo23 hhi23
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_24 (fun k25 hlo25 hhi25 => ?_) k24 hlo24 hhi24
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_25 (fun k26 hlo26 hhi26 => ?_) k25 hlo25 hhi25
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_26 (fun k27 hlo27 hhi27 => ?_) k26 hlo26 hhi26
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_27 (fun k28 hlo28 hhi28 => ?_) k27 hlo27 hhi27
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_28 (fun k29 hlo29 hhi29 => ?_) k28 hlo28 hhi28
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_29 (fun k30 hlo30 hhi30 => ?_) k29 hlo29 hhi29
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_30 (fun k31 hlo31 hhi31 => ?_) k30 hlo30 hhi30
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_31 (fun k32 hlo32 hhi32 => ?_) k31 hlo31 hhi31
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_32 (fun k33 hlo33 hhi33 => ?_) k32 hlo32 hhi32
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_33 (fun k34 hlo34 hhi34 => ?_) k33 hlo33 hhi33
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_34 (fun k35 hlo35 hhi35 => ?_) k34 hlo34 hhi34
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_35 (fun k36 hlo36 hhi36 => ?_) k35 hlo35 hhi35
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_36 (fun k37 hlo37 hhi37 => ?_) k36 hlo36 hhi36
  refine fpPlus_step (by decide) fpChkP_seventeen_m6_37 (fun k38 hlo38 hhi38 => ?_) k37 hlo37 hhi37
  exact checkFPPlusTree_mem_local 9 38913 352 k38 (by decide) fpChkP_seventeen_m6_38 hlo38 (Nat.lt_of_le_of_lt hhi38 (by decide))

private theorem oddChkP_seventeen_m6_0 : checkOddTreeFuel 17 true false 6 35 9 1 512 = true := rfl
private theorem oddChkP_seventeen_m6_1 : checkOddTreeFuel 17 true false 6 35 9 1025 512 = true := rfl
private theorem oddChkP_seventeen_m6_2 : checkOddTreeFuel 17 true false 6 35 9 2049 512 = true := rfl
private theorem oddChkP_seventeen_m6_3 : checkOddTreeFuel 17 true false 6 35 9 3073 512 = true := rfl
private theorem oddChkP_seventeen_m6_4 : checkOddTreeFuel 17 true false 6 35 9 4097 512 = true := rfl
private theorem oddChkP_seventeen_m6_5 : checkOddTreeFuel 17 true false 6 35 9 5121 512 = true := rfl
private theorem oddChkP_seventeen_m6_6 : checkOddTreeFuel 17 true false 6 35 9 6145 512 = true := rfl
private theorem oddChkP_seventeen_m6_7 : checkOddTreeFuel 17 true false 6 35 9 7169 512 = true := rfl
private theorem oddChkP_seventeen_m6_8 : checkOddTreeFuel 17 true false 6 35 9 8193 512 = true := rfl
private theorem oddChkP_seventeen_m6_9 : checkOddTreeFuel 17 true false 6 35 9 9217 512 = true := rfl
private theorem oddChkP_seventeen_m6_10 : checkOddTreeFuel 17 true false 6 35 9 10241 512 = true := rfl
private theorem oddChkP_seventeen_m6_11 : checkOddTreeFuel 17 true false 6 35 9 11265 512 = true := rfl
private theorem oddChkP_seventeen_m6_12 : checkOddTreeFuel 17 true false 6 35 9 12289 512 = true := rfl
private theorem oddChkP_seventeen_m6_13 : checkOddTreeFuel 17 true false 6 35 9 13313 512 = true := rfl
private theorem oddChkP_seventeen_m6_14 : checkOddTreeFuel 17 true false 6 35 9 14337 512 = true := rfl
private theorem oddChkP_seventeen_m6_15 : checkOddTreeFuel 17 true false 6 35 9 15361 512 = true := rfl
private theorem oddChkP_seventeen_m6_16 : checkOddTreeFuel 17 true false 6 35 9 16385 512 = true := rfl
private theorem oddChkP_seventeen_m6_17 : checkOddTreeFuel 17 true false 6 35 9 17409 512 = true := rfl
private theorem oddChkP_seventeen_m6_18 : checkOddTreeFuel 17 true false 6 35 9 18433 512 = true := rfl
private theorem oddChkP_seventeen_m6_19 : checkOddTreeFuel 17 true false 6 35 9 19457 512 = true := rfl
private theorem oddChkP_seventeen_m6_20 : checkOddTreeFuel 17 true false 6 35 9 20481 392 = true := rfl
private theorem oddChkP_seventeen_m6_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 21265) :
    syrFuelUnif 17 true x 35 x (6 - 1) = true := by
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_0 (fun x1 hx1 hs1 hlo1 hhi1 => ?_) x hx_odd (Or.inl rfl) hlo hhi
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_1 (fun x2 hx2 hs2 hlo2 hhi2 => ?_) x1 hx1 hs1 hlo1 hhi1
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_2 (fun x3 hx3 hs3 hlo3 hhi3 => ?_) x2 hx2 hs2 hlo2 hhi2
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_3 (fun x4 hx4 hs4 hlo4 hhi4 => ?_) x3 hx3 hs3 hlo3 hhi3
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_4 (fun x5 hx5 hs5 hlo5 hhi5 => ?_) x4 hx4 hs4 hlo4 hhi4
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_5 (fun x6 hx6 hs6 hlo6 hhi6 => ?_) x5 hx5 hs5 hlo5 hhi5
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_6 (fun x7 hx7 hs7 hlo7 hhi7 => ?_) x6 hx6 hs6 hlo6 hhi6
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_7 (fun x8 hx8 hs8 hlo8 hhi8 => ?_) x7 hx7 hs7 hlo7 hhi7
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_8 (fun x9 hx9 hs9 hlo9 hhi9 => ?_) x8 hx8 hs8 hlo8 hhi8
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_9 (fun x10 hx10 hs10 hlo10 hhi10 => ?_) x9 hx9 hs9 hlo9 hhi9
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_10 (fun x11 hx11 hs11 hlo11 hhi11 => ?_) x10 hx10 hs10 hlo10 hhi10
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_11 (fun x12 hx12 hs12 hlo12 hhi12 => ?_) x11 hx11 hs11 hlo11 hhi11
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_12 (fun x13 hx13 hs13 hlo13 hhi13 => ?_) x12 hx12 hs12 hlo12 hhi12
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_13 (fun x14 hx14 hs14 hlo14 hhi14 => ?_) x13 hx13 hs13 hlo13 hhi13
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_14 (fun x15 hx15 hs15 hlo15 hhi15 => ?_) x14 hx14 hs14 hlo14 hhi14
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_15 (fun x16 hx16 hs16 hlo16 hhi16 => ?_) x15 hx15 hs15 hlo15 hhi15
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_16 (fun x17 hx17 hs17 hlo17 hhi17 => ?_) x16 hx16 hs16 hlo16 hhi16
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_17 (fun x18 hx18 hs18 hlo18 hhi18 => ?_) x17 hx17 hs17 hlo17 hhi17
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_18 (fun x19 hx19 hs19 hlo19 hhi19 => ?_) x18 hx18 hs18 hlo18 hhi18
  refine oddDropFuel_step (by decide) (by decide) oddChkP_seventeen_m6_19 (fun x20 hx20 hs20 hlo20 hhi20 => ?_) x19 hx19 hs19 hlo19 hhi19
  exact checkOddTreeFuel_mem 9 20481 392 x20 (by decide) oddChkP_seventeen_m6_20 (by decide) hx20 hs20 hlo20 (lt_of_lt_of_le hhi20 (by decide))

/-- **`17x + 1, m = 6`: EMPTY (`False`)** -/
theorem seventeen_plus_m6_empty (C : AxbMCycle 17 1 6) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := seventeen_m6_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_seventeen_m6_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 27138619) (Tcert := 21265) (by decide) (by decide) C i₀ hmin
    fp_ratio_17 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_seventeen_m6_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_three_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 103 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 4 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log103_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 103) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4634728988229635770768602315053440820628261103 4634728988229635770768602315053440820628261114 (2 ^ 61 - 1) 4
      [(121, 760495454538368459052, 113735944751168333137, 2212345113140715289, 330867410261417646, 478, 478),
       (12, 789, 118, 448, 67, 44, 44),
       (5, 20, 3, 67, 10, 16, 18)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log103_45 hD_bound
    [(121, 760495454538368459052, 113735944751168333137, 2212345113140715289, 330867410261417646, 478, 478),
       (12, 789, 118, 448, 67, 44, 44),
       (5, 20, 3, 67, 10, 16, 18)] (2 ^ 61 - 1) 4 hchk (by omega)

private theorem fpChkP_one_hundred_three_m1_0 : checkFPPlusTree 1 6686500527183 6686500527184 253997891264 2 1 4 = true := rfl
private theorem fpChkP_one_hundred_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkPlus 1 6686500527183 6686500527184 253997891264 k := by
  exact checkFPPlusTree_mem_local 2 1 4 k (by decide) fpChkP_one_hundred_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`103x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_three_plus_m1_empty (C : AxbMCycle 103 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_three_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 253997891264) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_103 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_three_m1_0 : checkFPMinusTree 1 6686500527183 6686500527184 59501581549 2 1 4 = true := rfl
private theorem fpChkM_one_hundred_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkMinus 1 6686500527183 6686500527184 59501581549 k := by
  exact checkFPMinusTree_mem_local 2 1 4 k (by decide) fpChkM_one_hundred_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`103x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_three_minus_m1_empty (C : AxbMCycle 103 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_three_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 59501581549) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_103 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_three_m2_D :
    ∑ j ∈ Finset.range 2, (((4634728988229635770768602315053440820628261114 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((769 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_three_m2 :
    checkFareyChain 2 769 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4634728988229635770768602315053440820628261103 4634728988229635770768602315053440820628261114 (2 ^ 61 - 1) 71
      [(906, 760495454538368459052, 113735944751168333137, 2212345113140715289, 330867410261417646, 471, 471),
       (108, 2922, 437, 4607, 689, 56, 56),
       (72, 341, 51, 448, 67, 30, 37)] = true := rfl

private theorem one_hundred_three_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 103 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 71 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log103_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_three_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 103) (m := 2) (Dnum := 769) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log103_45 hD_bound
    [(906, 760495454538368459052, 113735944751168333137, 2212345113140715289, 330867410261417646, 471, 471),
       (108, 2922, 437, 4607, 689, 56, 56),
       (72, 341, 51, 448, 67, 30, 37)] (2 ^ 61 - 1) 71 fareyChk_one_hundred_three_m2 (by omega)

private theorem fpChkP_one_hundred_three_m2_0 : checkFPPlusTree 2 6686500527183 6686500527184 4464678672 7 1 71 = true := rfl
private theorem fpChkP_one_hundred_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 71) :
    fpGapOkPlus 2 6686500527183 6686500527184 4464678672 k := by
  exact checkFPPlusTree_mem_local 7 1 71 k (by decide) fpChkP_one_hundred_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_three_m2_0 : checkOddTreeFuel 103 true false 2 6 2 1 3 = true := rfl
private theorem oddChkP_one_hundred_three_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 7) :
    syrFuelUnif 103 true x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 2 1 3 x (by decide) oddChkP_one_hundred_three_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`103x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_three_plus_m2_empty (C : AxbMCycle 103 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_three_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 4464678672) (Tcert := 7) (by decide) (by decide) C i₀ hmin
    fp_ratio_103 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_three_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_three_m2_0 : checkFPMinusTree 2 6686500527183 6686500527184 11526886333 7 1 71 = true := rfl
private theorem fpChkM_one_hundred_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 71) :
    fpGapOkMinus 2 6686500527183 6686500527184 11526886333 k := by
  exact checkFPMinusTree_mem_local 7 1 71 k (by decide) fpChkM_one_hundred_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_three_m2_0 : checkOddTreeFuel 103 false false 2 5 0 1 1 = true := rfl
private theorem oddChkM_one_hundred_three_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 103 false x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_one_hundred_three_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`103x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_three_minus_m2_empty (C : AxbMCycle 103 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_three_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 11526886333) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_103 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_three_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_three_m3_D :
    ∑ j ∈ Finset.range 3, (((4634728988229635770768602315053440820628261114 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5240 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_three_m3 :
    checkFareyChain 3 5240 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4634728988229635770768602315053440820628261103 4634728988229635770768602315053440820628261114 (2 ^ 61 - 1) 632
      [(6053, 760495454538368459052, 113735944751168333137, 2212345113140715289, 330867410261417646, 462, 462),
       (907, 28431, 4252, 17980, 2689, 66, 69),
       (641, 2922, 437, 4607, 689, 48, 48),
       (633, 2922, 437, 1685, 252, 48, 40)] = true := rfl

private theorem one_hundred_three_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 103 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 632 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log103_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_three_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 103) (m := 3) (Dnum := 5240) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log103_45 hD_bound
    [(6053, 760495454538368459052, 113735944751168333137, 2212345113140715289, 330867410261417646, 462, 462),
       (907, 28431, 4252, 17980, 2689, 66, 69),
       (641, 2922, 437, 4607, 689, 48, 48),
       (633, 2922, 437, 1685, 252, 48, 40)] (2 ^ 61 - 1) 632 fareyChk_one_hundred_three_m3 (by omega)

private theorem fpChkP_one_hundred_three_m3_0 : checkFPPlusTree 3 6686500527183 6686500527184 1867149632 10 1 632 = true := rfl
private theorem fpChkP_one_hundred_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 632) :
    fpGapOkPlus 3 6686500527183 6686500527184 1867149632 k := by
  exact checkFPPlusTree_mem_local 10 1 632 k (by decide) fpChkP_one_hundred_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_three_m3_0 : checkOddTreeFuel 103 true false 3 13 4 1 11 = true := rfl
private theorem oddChkP_one_hundred_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 23) :
    syrFuelUnif 103 true x 13 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 11 x (by decide) oddChkP_one_hundred_three_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`103x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_three_plus_m3_empty (C : AxbMCycle 103 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_three_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1867149632) (Tcert := 23) (by decide) (by decide) C i₀ hmin
    fp_ratio_103 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_three_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_three_m3_0 : checkFPMinusTree 3 6686500527183 6686500527184 730378971 10 1 632 = true := rfl
private theorem fpChkM_one_hundred_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 632) :
    fpGapOkMinus 3 6686500527183 6686500527184 730378971 k := by
  exact checkFPMinusTree_mem_local 10 1 632 k (by decide) fpChkM_one_hundred_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_three_m3_0 : checkOddTreeFuel 103 false false 3 12 5 1 29 = true := rfl
private theorem oddChkM_one_hundred_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 59) :
    syrFuelUnif 103 false x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 29 x (by decide) oddChkM_one_hundred_three_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`103x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_three_minus_m3_empty (C : AxbMCycle 103 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_three_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 730378971) (Tcert := 59) (by decide) (by decide) C i₀ hmin
    fp_ratio_103 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_three_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_five_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 105 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 11 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log105_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 105) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4653960350157523371101357313591893073810176630 4653960350157523371101357313591893073810176647 (2 ^ 61 - 1) 11
      [(120, 781650386930665850672, 116416712030269661569, 896866956331368273, 133576729354264063, 473, 473),
       (12, 11911, 1774, 47, 7, 47, 47)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log105_45 hD_bound
    [(120, 781650386930665850672, 116416712030269661569, 896866956331368273, 133576729354264063, 473, 473),
       (12, 11911, 1774, 47, 7, 47, 47)] (2 ^ 61 - 1) 11 hchk (by omega)

private theorem fpChkP_one_hundred_five_m1_0 : checkFPPlusTree 1 6714245517666 6714245517667 281376331 4 1 11 = true := rfl
private theorem fpChkP_one_hundred_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 11) :
    fpGapOkPlus 1 6714245517666 6714245517667 281376331 k := by
  exact checkFPPlusTree_mem_local 4 1 11 k (by decide) fpChkP_one_hundred_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_five_m1_0 : checkOddTreeFuel 105 true true 1 8 5 1 25 = true := rfl
private theorem oddChkP_one_hundred_five_m1_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 50) :
    syrFuelUnif 105 true x 8 x (1 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 25 x (by decide) oddChkP_one_hundred_five_m1_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`105x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_five_plus_m1_empty (C : AxbMCycle 105 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_five_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 281376331) (Tcert := 50) (by decide) (by decide) C i₀ hmin
    fp_ratio_105 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_five_m1_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_five_m1_0 : checkFPMinusTree 1 6714245517666 6714245517667 142455176660 4 1 11 = true := rfl
private theorem fpChkM_one_hundred_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 11) :
    fpGapOkMinus 1 6714245517666 6714245517667 142455176660 k := by
  exact checkFPMinusTree_mem_local 4 1 11 k (by decide) fpChkM_one_hundred_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`105x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_five_minus_m1_empty (C : AxbMCycle 105 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_five_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 142455176660) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_105 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_five_m2_D :
    ∑ j ∈ Finset.range 2, (((4653960350157523371101357313591893073810176647 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((772 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_five_m2 :
    checkFareyChain 2 772 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4653960350157523371101357313591893073810176630 4653960350157523371101357313591893073810176647 (2 ^ 61 - 1) 77
      [(900, 781650386930665850672, 116416712030269661569, 896866956331368273, 133576729354264063, 466, 466),
       (78, 11911, 1774, 47, 7, 40, 40)] = true := rfl

private theorem one_hundred_five_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 105 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 77 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log105_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_five_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 105) (m := 2) (Dnum := 772) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log105_45 hD_bound
    [(900, 781650386930665850672, 116416712030269661569, 896866956331368273, 133576729354264063, 466, 466),
       (78, 11911, 1774, 47, 7, 40, 40)] (2 ^ 61 - 1) 77 fareyChk_one_hundred_five_m2 (by omega)

private theorem fpChkP_one_hundred_five_m2_0 : checkFPPlusTree 2 6714245517666 6714245517667 281376331 7 1 77 = true := rfl
private theorem fpChkP_one_hundred_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 77) :
    fpGapOkPlus 2 6714245517666 6714245517667 281376331 k := by
  exact checkFPPlusTree_mem_local 7 1 77 k (by decide) fpChkP_one_hundred_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_five_m2_0 : checkOddTreeFuel 105 true true 2 11 6 1 50 = true := rfl
private theorem oddChkP_one_hundred_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 100) :
    syrFuelUnif 105 true x 11 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 50 x (by decide) oddChkP_one_hundred_five_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`105x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_five_plus_m2_empty (C : AxbMCycle 105 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_five_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 281376331) (Tcert := 100) (by decide) (by decide) C i₀ hmin
    fp_ratio_105 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_five_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_five_m2_0 : checkFPMinusTree 2 6714245517666 6714245517667 139922789618 7 1 77 = true := rfl
private theorem fpChkM_one_hundred_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 77) :
    fpGapOkMinus 2 6714245517666 6714245517667 139922789618 k := by
  exact checkFPMinusTree_mem_local 7 1 77 k (by decide) fpChkM_one_hundred_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`105x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_five_minus_m2_empty (C : AxbMCycle 105 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_five_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 139922789618) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_105 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_five_m3_D :
    ∑ j ∈ Finset.range 3, (((4653960350157523371101357313591893073810176647 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5280 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_five_m3 :
    checkFareyChain 3 5280 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4653960350157523371101357313591893073810176630 4653960350157523371101357313591893073810176647 (2 ^ 61 - 1) 422
      [(6033, 781650386930665850672, 116416712030269661569, 896866956331368273, 133576729354264063, 457, 457),
       (938, 23849, 3552, 23896, 3559, 71, 66),
       (423, 11911, 1774, 47, 7, 32, 32)] = true := rfl

private theorem one_hundred_five_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 105 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 422 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log105_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_five_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 105) (m := 3) (Dnum := 5280) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log105_45 hD_bound
    [(6033, 781650386930665850672, 116416712030269661569, 896866956331368273, 133576729354264063, 457, 457),
       (938, 23849, 3552, 23896, 3559, 71, 66),
       (423, 11911, 1774, 47, 7, 32, 32)] (2 ^ 61 - 1) 422 fareyChk_one_hundred_five_m3 (by omega)

private theorem fpChkP_one_hundred_five_m3_0 : checkFPPlusTree 3 6714245517666 6714245517667 281376331 9 1 422 = true := rfl
private theorem fpChkP_one_hundred_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 422) :
    fpGapOkPlus 3 6714245517666 6714245517667 281376331 k := by
  exact checkFPPlusTree_mem_local 9 1 422 k (by decide) fpChkP_one_hundred_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_five_m3_0 : checkOddTreeFuel 105 true true 3 14 7 1 75 = true := rfl
private theorem oddChkP_one_hundred_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 150) :
    syrFuelUnif 105 true x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 75 x (by decide) oddChkP_one_hundred_five_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`105x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_five_plus_m3_empty (C : AxbMCycle 105 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_five_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 281376331) (Tcert := 150) (by decide) (by decide) C i₀ hmin
    fp_ratio_105 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_five_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_five_m3_0 : checkFPMinusTree 3 6714245517666 6714245517667 126135349056 9 1 422 = true := rfl
private theorem fpChkM_one_hundred_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 422) :
    fpGapOkMinus 3 6714245517666 6714245517667 126135349056 k := by
  exact checkFPMinusTree_mem_local 9 1 422 k (by decide) fpChkM_one_hundred_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`105x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_five_minus_m3_empty (C : AxbMCycle 105 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_five_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 126135349056) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_105 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_seven_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 107 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 5 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log107_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 107) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4672828834461906173304398817023277001563146271 4672828834461906173304398817023277001563146280 (2 ^ 61 - 1) 5
      [(117, 8506702780850340737, 1261847428461790066, 7429300098951309845, 1102030183332152537, 459, 459),
       (11, 391, 58, 600, 89, 43, 42),
       (6, 47, 7, 27, 4, 13, 20)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log107_45 hD_bound
    [(117, 8506702780850340737, 1261847428461790066, 7429300098951309845, 1102030183332152537, 459, 459),
       (11, 391, 58, 600, 89, 43, 42),
       (6, 47, 7, 27, 4, 13, 20)] (2 ^ 61 - 1) 5 hchk (by omega)

private theorem fpChkP_one_hundred_seven_m1_0 : checkFPPlusTree 1 6741466986401 6741466986402 34132054392 3 1 5 = true := rfl
private theorem fpChkP_one_hundred_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkPlus 1 6741466986401 6741466986402 34132054392 k := by
  exact checkFPPlusTree_mem_local 3 1 5 k (by decide) fpChkP_one_hundred_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`107x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_seven_plus_m1_empty (C : AxbMCycle 107 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_seven_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 34132054392) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_107 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_seven_m1_0 : checkFPMinusTree 1 6741466986401 6741466986402 224400959203 3 1 5 = true := rfl
private theorem fpChkM_one_hundred_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkMinus 1 6741466986401 6741466986402 224400959203 k := by
  exact checkFPMinusTree_mem_local 3 1 5 k (by decide) fpChkM_one_hundred_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`107x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_seven_minus_m1_empty (C : AxbMCycle 107 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_seven_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 224400959203) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_107 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_seven_m2_D :
    ∑ j ∈ Finset.range 2, (((4672828834461906173304398817023277001563146280 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((775 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_seven_m2 :
    checkFareyChain 2 775 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4672828834461906173304398817023277001563146271 4672828834461906173304398817023277001563146280 (2 ^ 61 - 1) 69
      [(876, 8506702780850340737, 1261847428461790066, 7429300098951309845, 1102030183332152537, 452, 452),
       (105, 1382, 205, 5137, 762, 52, 53),
       (70, 391, 58, 600, 89, 36, 35)] = true := rfl

private theorem one_hundred_seven_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 107 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 69 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log107_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_seven_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 107) (m := 2) (Dnum := 775) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log107_45 hD_bound
    [(876, 8506702780850340737, 1261847428461790066, 7429300098951309845, 1102030183332152537, 452, 452),
       (105, 1382, 205, 5137, 762, 52, 53),
       (70, 391, 58, 600, 89, 36, 35)] (2 ^ 61 - 1) 69 fareyChk_one_hundred_seven_m2 (by omega)

private theorem fpChkP_one_hundred_seven_m2_0 : checkFPPlusTree 2 6741466986401 6741466986402 14523421538 7 1 69 = true := rfl
private theorem fpChkP_one_hundred_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 69) :
    fpGapOkPlus 2 6741466986401 6741466986402 14523421538 k := by
  exact checkFPPlusTree_mem_local 7 1 69 k (by decide) fpChkP_one_hundred_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_seven_m2_0 : checkOddTreeFuel 107 true false 2 4 0 1 1 = true := rfl
private theorem oddChkP_one_hundred_seven_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 107 true x 4 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_one_hundred_seven_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`107x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_seven_plus_m2_empty (C : AxbMCycle 107 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_seven_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 14523421538) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_107 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_seven_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_seven_m2_0 : checkFPMinusTree 2 6741466986401 6741466986402 5085211258 7 1 69 = true := rfl
private theorem fpChkM_one_hundred_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 69) :
    fpGapOkMinus 2 6741466986401 6741466986402 5085211258 k := by
  exact checkFPMinusTree_mem_local 7 1 69 k (by decide) fpChkM_one_hundred_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_seven_m2_0 : checkOddTreeFuel 107 false false 2 5 2 1 3 = true := rfl
private theorem oddChkM_one_hundred_seven_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 6) :
    syrFuelUnif 107 false x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 2 1 3 x (by decide) oddChkM_one_hundred_seven_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`107x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_seven_minus_m2_empty (C : AxbMCycle 107 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_seven_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 5085211258) (Tcert := 6) (by decide) (by decide) C i₀ hmin
    fp_ratio_107 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_seven_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_seven_m3_D :
    ∑ j ∈ Finset.range 3, (((4672828834461906173304398817023277001563146280 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5319 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_seven_m3 :
    checkFareyChain 3 5319 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4672828834461906173304398817023277001563146271 4672828834461906173304398817023277001563146280 (2 ^ 61 - 1) 591
      [(5891, 8506702780850340737, 1261847428461790066, 7429300098951309845, 1102030183332152537, 443, 443),
       (931, 9283, 1377, 35750, 5303, 70, 62),
       (612, 1382, 205, 5137, 762, 44, 46),
       (592, 1382, 205, 3755, 557, 44, 42)] = true := rfl

private theorem one_hundred_seven_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 107 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 591 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log107_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_seven_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 107) (m := 3) (Dnum := 5319) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log107_45 hD_bound
    [(5891, 8506702780850340737, 1261847428461790066, 7429300098951309845, 1102030183332152537, 443, 443),
       (931, 9283, 1377, 35750, 5303, 70, 62),
       (612, 1382, 205, 5137, 762, 44, 46),
       (592, 1382, 205, 3755, 557, 44, 42)] (2 ^ 61 - 1) 591 fareyChk_one_hundred_seven_m3 (by omega)

private theorem fpChkP_one_hundred_seven_m3_0 : checkFPPlusTree 3 6741466986401 6741466986402 2888574086 10 1 591 = true := rfl
private theorem fpChkP_one_hundred_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 591) :
    fpGapOkPlus 3 6741466986401 6741466986402 2888574086 k := by
  exact checkFPPlusTree_mem_local 10 1 591 k (by decide) fpChkP_one_hundred_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_seven_m3_0 : checkOddTreeFuel 107 true false 3 10 3 1 7 = true := rfl
private theorem oddChkP_one_hundred_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 15) :
    syrFuelUnif 107 true x 10 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 7 x (by decide) oddChkP_one_hundred_seven_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`107x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_seven_plus_m3_empty (C : AxbMCycle 107 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_seven_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 2888574086) (Tcert := 15) (by decide) (by decide) C i₀ hmin
    fp_ratio_107 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_seven_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_seven_m3_0 : checkFPMinusTree 3 6741466986401 6741466986402 732212205 10 1 591 = true := rfl
private theorem fpChkM_one_hundred_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 591) :
    fpGapOkMinus 3 6741466986401 6741466986402 732212205 k := by
  exact checkFPMinusTree_mem_local 10 1 591 k (by decide) fpChkM_one_hundred_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_seven_m3_0 : checkOddTreeFuel 107 false false 3 13 5 1 28 = true := rfl
private theorem oddChkM_one_hundred_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 57) :
    syrFuelUnif 107 false x 13 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 28 x (by decide) oddChkM_one_hundred_seven_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`107x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_seven_minus_m3_empty (C : AxbMCycle 107 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_seven_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 732212205) (Tcert := 57) (by decide) (by decide) C i₀ hmin
    fp_ratio_107 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_seven_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_nine_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 109 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 4 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log109_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 109) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4691347882229143700377316452209201651060348875 4691347882229143700377316452209201651060348889 (2 ^ 61 - 1) 4
      [(122, 14076452085565315311, 2079797388796627268, 10123858753437249884, 1495801276625385601, 460, 480),
       (12, 467, 69, 555, 82, 44, 41),
       (6, 27, 4, 61, 9, 15, 19),
       (5, 27, 4, 34, 5, 16, 14)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log109_45 hD_bound
    [(122, 14076452085565315311, 2079797388796627268, 10123858753437249884, 1495801276625385601, 460, 480),
       (12, 467, 69, 555, 82, 44, 41),
       (6, 27, 4, 61, 9, 15, 19),
       (5, 27, 4, 34, 5, 16, 14)] (2 ^ 61 - 1) 4 hchk (by omega)

private theorem fpChkP_one_hundred_nine_m1_0 : checkFPPlusTree 1 6768184324776 6768184324777 231815675223 2 1 4 = true := rfl
private theorem fpChkP_one_hundred_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkPlus 1 6768184324776 6768184324777 231815675223 k := by
  exact checkFPPlusTree_mem_local 2 1 4 k (by decide) fpChkP_one_hundred_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`109x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_nine_plus_m1_empty (C : AxbMCycle 109 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_nine_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 231815675223) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_109 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_nine_m1_0 : checkFPMinusTree 1 6768184324776 6768184324777 72737299104 2 1 4 = true := rfl
private theorem fpChkM_one_hundred_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkMinus 1 6768184324776 6768184324777 72737299104 k := by
  exact checkFPMinusTree_mem_local 2 1 4 k (by decide) fpChkM_one_hundred_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`109x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_nine_minus_m1_empty (C : AxbMCycle 109 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_nine_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 72737299104) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_109 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_nine_m2_D :
    ∑ j ∈ Finset.range 2, (((4691347882229143700377316452209201651060348889 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((777 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_nine_m2 :
    checkFareyChain 2 777 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4691347882229143700377316452209201651060348875 4691347882229143700377316452209201651060348889 (2 ^ 61 - 1) 71
      [(917, 14076452085565315311, 2079797388796627268, 10123858753437249884, 1495801276625385601, 452, 472),
       (105, 1489, 220, 5489, 811, 54, 53),
       (72, 467, 69, 555, 82, 37, 35)] = true := rfl

private theorem one_hundred_nine_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 109 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 71 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log109_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_nine_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 109) (m := 2) (Dnum := 777) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log109_45 hD_bound
    [(917, 14076452085565315311, 2079797388796627268, 10123858753437249884, 1495801276625385601, 452, 472),
       (105, 1489, 220, 5489, 811, 54, 53),
       (72, 467, 69, 555, 82, 37, 35)] (2 ^ 61 - 1) 71 fareyChk_one_hundred_nine_m2 (by omega)

private theorem fpChkP_one_hundred_nine_m2_0 : checkFPPlusTree 2 6768184324776 6768184324777 13603777899 7 1 71 = true := rfl
private theorem fpChkP_one_hundred_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 71) :
    fpGapOkPlus 2 6768184324776 6768184324777 13603777899 k := by
  exact checkFPPlusTree_mem_local 7 1 71 k (by decide) fpChkP_one_hundred_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_nine_m2_0 : checkOddTreeFuel 109 true false 2 4 0 1 1 = true := rfl
private theorem oddChkP_one_hundred_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 109 true x 4 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_one_hundred_nine_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`109x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_nine_plus_m2_empty (C : AxbMCycle 109 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_nine_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 13603777899) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_109 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_nine_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_nine_m2_0 : checkFPMinusTree 2 6768184324776 6768184324777 4718409544 7 1 71 = true := rfl
private theorem fpChkM_one_hundred_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 71) :
    fpGapOkMinus 2 6768184324776 6768184324777 4718409544 k := by
  exact checkFPMinusTree_mem_local 7 1 71 k (by decide) fpChkM_one_hundred_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_nine_m2_0 : checkOddTreeFuel 109 false false 2 8 2 1 3 = true := rfl
private theorem oddChkM_one_hundred_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 6) :
    syrFuelUnif 109 false x 8 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 2 1 3 x (by decide) oddChkM_one_hundred_nine_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`109x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_nine_minus_m2_empty (C : AxbMCycle 109 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_nine_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 4718409544) (Tcert := 6) (by decide) (by decide) C i₀ hmin
    fp_ratio_109 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_nine_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_nine_m3_D :
    ∑ j ∈ Finset.range 3, (((4691347882229143700377316452209201651060348889 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5358 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_nine_m3 :
    checkFareyChain 3 5358 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4691347882229143700377316452209201651060348875 4691347882229143700377316452209201651060348889 (2 ^ 61 - 1) 616
      [(6216, 14076452085565315311, 2079797388796627268, 10123858753437249884, 1495801276625385601, 444, 464),
       (965, 37313, 5513, 24379, 3602, 69, 72),
       (617, 1489, 220, 5489, 811, 46, 45)] = true := rfl

private theorem one_hundred_nine_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 109 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 616 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log109_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_nine_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 109) (m := 3) (Dnum := 5358) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log109_45 hD_bound
    [(6216, 14076452085565315311, 2079797388796627268, 10123858753437249884, 1495801276625385601, 444, 464),
       (965, 37313, 5513, 24379, 3602, 69, 72),
       (617, 1489, 220, 5489, 811, 46, 45)] (2 ^ 61 - 1) 616 fareyChk_one_hundred_nine_m3 (by omega)

private theorem fpChkP_one_hundred_nine_m3_0 : checkFPPlusTree 3 6768184324776 6768184324777 3064056793 10 1 616 = true := rfl
private theorem fpChkP_one_hundred_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 616) :
    fpGapOkPlus 3 6768184324776 6768184324777 3064056793 k := by
  exact checkFPPlusTree_mem_local 10 1 616 k (by decide) fpChkP_one_hundred_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_nine_m3_0 : checkOddTreeFuel 109 true false 3 13 3 1 7 = true := rfl
private theorem oddChkP_one_hundred_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 14) :
    syrFuelUnif 109 true x 13 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 7 x (by decide) oddChkP_one_hundred_nine_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`109x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_nine_plus_m3_empty (C : AxbMCycle 109 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_nine_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 3064056793) (Tcert := 14) (by decide) (by decide) C i₀ hmin
    fp_ratio_109 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_nine_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_nine_m3_0 : checkFPMinusTree 3 6768184324776 6768184324777 551450720 10 1 616 = true := rfl
private theorem fpChkM_one_hundred_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 616) :
    fpGapOkMinus 3 6768184324776 6768184324777 551450720 k := by
  exact checkFPMinusTree_mem_local 10 1 616 k (by decide) fpChkM_one_hundred_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_nine_m3_0 : checkOddTreeFuel 109 false false 3 14 6 1 37 = true := rfl
private theorem oddChkM_one_hundred_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 74) :
    syrFuelUnif 109 false x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 37 x (by decide) oddChkM_one_hundred_nine_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`109x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_nine_minus_m3_empty (C : AxbMCycle 109 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_nine_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 551450720) (Tcert := 74) (by decide) (by decide) C i₀ hmin
    fp_ratio_109 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_nine_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_eleven_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 111 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 5 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log111_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 111) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4709530201312334135763340907953972868547568139 4709530201312334135763340907953972868547568149 (2 ^ 61 - 1) 5
      [(117, 15981172036595428890, 2352103896928575683, 2294788793551979297, 337746296177881365, 460, 454),
       (13, 727, 107, 496, 73, 49, 41),
       (6, 61, 9, 34, 5, 16, 22)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log111_45 hD_bound
    [(117, 15981172036595428890, 2352103896928575683, 2294788793551979297, 337746296177881365, 460, 454),
       (13, 727, 107, 496, 73, 49, 41),
       (6, 61, 9, 34, 5, 16, 22)] (2 ^ 61 - 1) 5 hchk (by omega)

private theorem fpChkP_one_hundred_eleven_m1_0 : checkFPPlusTree 1 6794415866350 6794415866351 27920668245 3 1 5 = true := rfl
private theorem fpChkP_one_hundred_eleven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkPlus 1 6794415866350 6794415866351 27920668245 k := by
  exact checkFPPlusTree_mem_local 3 1 5 k (by decide) fpChkP_one_hundred_eleven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`111x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_eleven_plus_m1_empty (C : AxbMCycle 111 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_eleven_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_eleven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 27920668245) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_111 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_eleven_m1_0 : checkFPMinusTree 1 6794415866350 6794415866351 177663465400 3 1 5 = true := rfl
private theorem fpChkM_one_hundred_eleven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkMinus 1 6794415866350 6794415866351 177663465400 k := by
  exact checkFPMinusTree_mem_local 3 1 5 k (by decide) fpChkM_one_hundred_eleven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`111x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_eleven_minus_m1_empty (C : AxbMCycle 111 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_eleven_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_eleven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 177663465400) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_111 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_eleven_m2_D :
    ∑ j ∈ Finset.range 2, (((4709530201312334135763340907953972868547568149 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((780 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_eleven_m2 :
    checkFareyChain 2 780 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4709530201312334135763340907953972868547568139 4709530201312334135763340907953972868547568149 (2 ^ 61 - 1) 58
      [(882, 15981172036595428890, 2352103896928575683, 2294788793551979297, 337746296177881365, 452, 446),
       (125, 3404, 501, 2677, 394, 50, 64),
       (84, 727, 107, 496, 73, 43, 34),
       (69, 231, 34, 496, 73, 29, 35),
       (59, 231, 34, 265, 39, 30, 28)] = true := rfl

private theorem one_hundred_eleven_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 111 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 58 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log111_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_eleven_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 111) (m := 2) (Dnum := 780) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log111_45 hD_bound
    [(882, 15981172036595428890, 2352103896928575683, 2294788793551979297, 337746296177881365, 452, 446),
       (125, 3404, 501, 2677, 394, 50, 64),
       (84, 727, 107, 496, 73, 43, 34),
       (69, 231, 34, 496, 73, 29, 35),
       (59, 231, 34, 265, 39, 30, 28)] (2 ^ 61 - 1) 58 fareyChk_one_hundred_eleven_m2 (by omega)

private theorem fpChkP_one_hundred_eleven_m2_0 : checkFPPlusTree 2 6794415866350 6794415866351 17781212311 6 1 58 = true := rfl
private theorem fpChkP_one_hundred_eleven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 58) :
    fpGapOkPlus 2 6794415866350 6794415866351 17781212311 k := by
  exact checkFPPlusTree_mem_local 6 1 58 k (by decide) fpChkP_one_hundred_eleven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_eleven_m2_0 : checkOddTreeFuel 111 true true 2 4 0 1 1 = true := rfl
private theorem oddChkP_one_hundred_eleven_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 111 true x 4 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_one_hundred_eleven_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`111x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_eleven_plus_m2_empty (C : AxbMCycle 111 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_eleven_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_eleven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 17781212311) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_111 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_eleven_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_eleven_m2_0 : checkFPMinusTree 2 6794415866350 6794415866351 10139455900 6 1 58 = true := rfl
private theorem fpChkM_one_hundred_eleven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 58) :
    fpGapOkMinus 2 6794415866350 6794415866351 10139455900 k := by
  exact checkFPMinusTree_mem_local 6 1 58 k (by decide) fpChkM_one_hundred_eleven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_eleven_m2_0 : checkOddTreeFuel 111 false true 2 4 0 1 1 = true := rfl
private theorem oddChkM_one_hundred_eleven_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 111 false x 4 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_one_hundred_eleven_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`111x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_eleven_minus_m2_empty (C : AxbMCycle 111 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_eleven_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_eleven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 10139455900) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_111 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_eleven_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem one_hundred_eleven_m3_D :
    ∑ j ∈ Finset.range 3, (((4709530201312334135763340907953972868547568149 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5396 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_eleven_m3 :
    checkFareyChain 3 5396 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4709530201312334135763340907953972868547568139 4709530201312334135763340907953972868547568149 (2 ^ 61 - 1) 755
      [(5990, 15981172036595428890, 2352103896928575683, 2294788793551979297, 337746296177881365, 444, 437),
       (877, 38205, 5623, 2677, 394, 65, 55),
       (756, 3404, 501, 2677, 394, 42, 56)] = true := rfl

private theorem one_hundred_eleven_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 111 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 755 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log111_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_eleven_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 111) (m := 3) (Dnum := 5396) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log111_45 hD_bound
    [(5990, 15981172036595428890, 2352103896928575683, 2294788793551979297, 337746296177881365, 444, 437),
       (877, 38205, 5623, 2677, 394, 65, 55),
       (756, 3404, 501, 2677, 394, 42, 56)] (2 ^ 61 - 1) 755 fareyChk_one_hundred_eleven_m3 (by omega)

private theorem fpChkP_one_hundred_eleven_m3_0 : checkFPPlusTree 3 6794415866350 6794415866351 148657706 10 1 755 = true := rfl
private theorem fpChkP_one_hundred_eleven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 755) :
    fpGapOkPlus 3 6794415866350 6794415866351 148657706 k := by
  exact checkFPPlusTree_mem_local 10 1 755 k (by decide) fpChkP_one_hundred_eleven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_eleven_m3_0 : checkOddTreeFuel 111 true true 3 17 8 1 134 = true := rfl
private theorem oddChkP_one_hundred_eleven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 268) :
    syrFuelUnif 111 true x 17 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 8 1 134 x (by decide) oddChkP_one_hundred_eleven_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`111x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_eleven_plus_m3_empty (C : AxbMCycle 111 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_eleven_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_eleven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 148657706) (Tcert := 268) (by decide) (by decide) C i₀ hmin
    fp_ratio_111 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_eleven_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_eleven_m3_0 : checkFPMinusTree 3 6794415866350 6794415866351 2349041350 10 1 755 = true := rfl
private theorem fpChkM_one_hundred_eleven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 755) :
    fpGapOkMinus 3 6794415866350 6794415866351 2349041350 k := by
  exact checkFPMinusTree_mem_local 10 1 755 k (by decide) fpChkM_one_hundred_eleven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_eleven_m3_0 : checkOddTreeFuel 111 false true 3 10 3 1 8 = true := rfl
private theorem oddChkM_one_hundred_eleven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 17) :
    syrFuelUnif 111 false x 10 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 8 x (by decide) oddChkM_one_hundred_eleven_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`111x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_eleven_minus_m3_empty (C : AxbMCycle 111 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_eleven_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_eleven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 2349041350) (Tcert := 17) (by decide) (by decide) C i₀ hmin
    fp_ratio_111 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_eleven_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem one_hundred_thirteen_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 113 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log113_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 113) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4727387818712340568582131493616021672029330381 4727387818712340568582131493616021672029330394 (2 ^ 61 - 1) 2
      [(123, 10500455247510223809, 1539615793863532676, 14448003387515007671, 2118419980932380955, 485, 460),
       (12, 341, 50, 607, 89, 38, 46),
       (7, 75, 11, 41, 6, 27, 17),
       (5, 34, 5, 41, 6, 16, 19),
       (4, 27, 4, 7, 1, 10, 7),
       (3, 20, 3, 7, 1, 7, 8)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log113_45 hD_bound
    [(123, 10500455247510223809, 1539615793863532676, 14448003387515007671, 2118419980932380955, 485, 460),
       (12, 341, 50, 607, 89, 38, 46),
       (7, 75, 11, 41, 6, 27, 17),
       (5, 34, 5, 41, 6, 16, 19),
       (4, 27, 4, 7, 1, 10, 7),
       (3, 20, 3, 7, 1, 7, 8)] (2 ^ 61 - 1) 2 hchk (by omega)

private theorem fpChkP_one_hundred_thirteen_m1_0 : checkFPPlusTree 1 6820178962415 6820178962416 179821037584 1 1 2 = true := rfl
private theorem fpChkP_one_hundred_thirteen_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 6820178962415 6820178962416 179821037584 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_one_hundred_thirteen_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`113x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_thirteen_plus_m1_empty (C : AxbMCycle 113 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirteen_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirteen_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 179821037584) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_113 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_thirteen_m1_0 : checkFPMinusTree 1 6820178962415 6820178962416 640357924830 1 1 2 = true := rfl
private theorem fpChkM_one_hundred_thirteen_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 6820178962415 6820178962416 640357924830 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_one_hundred_thirteen_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`113x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_thirteen_minus_m1_empty (C : AxbMCycle 113 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirteen_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirteen_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 640357924830) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_113 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_thirteen_m2_D :
    ∑ j ∈ Finset.range 2, (((4727387818712340568582131493616021672029330394 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((783 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_thirteen_m2 :
    checkFareyChain 2 783 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4727387818712340568582131493616021672029330381 4727387818712340568582131493616021672029330394 (2 ^ 61 - 1) 62
      [(934, 10500455247510223809, 1539615793863532676, 14448003387515007671, 2118419980932380955, 477, 452),
       (108, 1555, 228, 5272, 773, 52, 55),
       (77, 341, 50, 607, 89, 31, 39),
       (63, 341, 50, 266, 39, 32, 29)] = true := rfl

private theorem one_hundred_thirteen_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 113 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 62 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log113_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_thirteen_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 113) (m := 2) (Dnum := 783) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log113_45 hD_bound
    [(934, 10500455247510223809, 1539615793863532676, 14448003387515007671, 2118419980932380955, 477, 452),
       (108, 1555, 228, 5272, 773, 52, 55),
       (77, 341, 50, 607, 89, 31, 39),
       (63, 341, 50, 266, 39, 32, 29)] (2 ^ 61 - 1) 62 fareyChk_one_hundred_thirteen_m2 (by omega)

private theorem fpChkP_one_hundred_thirteen_m2_0 : checkFPPlusTree 2 6820178962415 6820178962416 13020465776 6 1 62 = true := rfl
private theorem fpChkP_one_hundred_thirteen_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 62) :
    fpGapOkPlus 2 6820178962415 6820178962416 13020465776 k := by
  exact checkFPPlusTree_mem_local 6 1 62 k (by decide) fpChkP_one_hundred_thirteen_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_thirteen_m2_0 : checkOddTreeFuel 113 true false 2 7 0 1 1 = true := rfl
private theorem oddChkP_one_hundred_thirteen_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 113 true x 7 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_one_hundred_thirteen_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`113x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_thirteen_plus_m2_empty (C : AxbMCycle 113 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirteen_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirteen_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 13020465776) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_113 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_thirteen_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_thirteen_m2_0 : checkFPMinusTree 2 6820178962415 6820178962416 8948120750 6 1 62 = true := rfl
private theorem fpChkM_one_hundred_thirteen_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 62) :
    fpGapOkMinus 2 6820178962415 6820178962416 8948120750 k := by
  exact checkFPMinusTree_mem_local 6 1 62 k (by decide) fpChkM_one_hundred_thirteen_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_thirteen_m2_0 : checkOddTreeFuel 113 false false 2 5 0 1 1 = true := rfl
private theorem oddChkM_one_hundred_thirteen_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 113 false x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_one_hundred_thirteen_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`113x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_thirteen_minus_m2_empty (C : AxbMCycle 113 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirteen_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirteen_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 8948120750) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_113 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_thirteen_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_thirteen_m3_D :
    ∑ j ∈ Finset.range 3, (((4727387818712340568582131493616021672029330394 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5434 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_thirteen_m3 :
    checkFareyChain 3 5434 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4727387818712340568582131493616021672029330381 4727387818712340568582131493616021672029330394 (2 ^ 61 - 1) 599
      [(6371, 10500455247510223809, 1539615793863532676, 14448003387515007671, 2118419980932380955, 468, 444),
       (911, 60229, 8831, 8382, 1229, 67, 67),
       (639, 1555, 228, 5272, 773, 44, 47),
       (600, 1555, 228, 3717, 545, 44, 43)] = true := rfl

private theorem one_hundred_thirteen_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 113 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 599 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log113_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_thirteen_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 113) (m := 3) (Dnum := 5434) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log113_45 hD_bound
    [(6371, 10500455247510223809, 1539615793863532676, 14448003387515007671, 2118419980932380955, 468, 444),
       (911, 60229, 8831, 8382, 1229, 67, 67),
       (639, 1555, 228, 5272, 773, 44, 47),
       (600, 1555, 228, 3717, 545, 44, 43)] (2 ^ 61 - 1) 599 fareyChk_one_hundred_thirteen_m3 (by omega)

private theorem fpChkP_one_hundred_thirteen_m3_0 : checkFPPlusTree 3 6820178962415 6820178962416 2465483280 10 1 599 = true := rfl
private theorem fpChkP_one_hundred_thirteen_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 599) :
    fpGapOkPlus 3 6820178962415 6820178962416 2465483280 k := by
  exact checkFPPlusTree_mem_local 10 1 599 k (by decide) fpChkP_one_hundred_thirteen_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_thirteen_m3_0 : checkOddTreeFuel 113 true false 3 8 3 1 8 = true := rfl
private theorem oddChkP_one_hundred_thirteen_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 16) :
    syrFuelUnif 113 true x 8 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 8 x (by decide) oddChkP_one_hundred_thirteen_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`113x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_thirteen_plus_m3_empty (C : AxbMCycle 113 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirteen_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirteen_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 2465483280) (Tcert := 16) (by decide) (by decide) C i₀ hmin
    fp_ratio_113 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_thirteen_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_thirteen_m3_0 : checkFPMinusTree 3 6820178962415 6820178962416 803430620 10 1 599 = true := rfl
private theorem fpChkM_one_hundred_thirteen_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 599) :
    fpGapOkMinus 3 6820178962415 6820178962416 803430620 k := by
  exact checkFPMinusTree_mem_local 10 1 599 k (by decide) fpChkM_one_hundred_thirteen_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_thirteen_m3_0 : checkOddTreeFuel 113 false false 3 12 5 1 24 = true := rfl
private theorem oddChkM_one_hundred_thirteen_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 49) :
    syrFuelUnif 113 false x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 24 x (by decide) oddChkM_one_hundred_thirteen_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`113x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_thirteen_minus_m3_empty (C : AxbMCycle 113 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirteen_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirteen_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 803430620) (Tcert := 49) (by decide) (by decide) C i₀ hmin
    fp_ratio_113 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_thirteen_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_fifteen_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 115 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log115_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 115) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4744932128363250065407512165036383757967981659 4744932128363250065407512165036383757967981675 (2 ^ 61 - 1) 2
      [(117, 5935396606578818909, 867052112033965542, 11251312215368812818, 1643609461358669095, 458, 463),
       (12, 753, 110, 89, 13, 47, 31),
       (5, 41, 6, 48, 7, 19, 19),
       (3, 27, 4, 7, 1, 10, 9)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log115_45 hD_bound
    [(117, 5935396606578818909, 867052112033965542, 11251312215368812818, 1643609461358669095, 458, 463),
       (12, 753, 110, 89, 13, 47, 31),
       (5, 41, 6, 48, 7, 19, 19),
       (3, 27, 4, 7, 1, 10, 9)] (2 ^ 61 - 1) 2 hchk (by omega)

private theorem fpChkP_one_hundred_fifteen_m1_0 : checkFPPlusTree 1 6845490050944 6845490050945 154509949055 1 1 2 = true := rfl
private theorem fpChkP_one_hundred_fifteen_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 6845490050944 6845490050945 154509949055 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_one_hundred_fifteen_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`115x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_fifteen_plus_m1_empty (C : AxbMCycle 115 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_fifteen_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_fifteen_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 154509949055) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_115 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_fifteen_m1_0 : checkFPMinusTree 1 6845490050944 6845490050945 690980101888 1 1 2 = true := rfl
private theorem fpChkM_one_hundred_fifteen_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 6845490050944 6845490050945 690980101888 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_one_hundred_fifteen_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`115x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_fifteen_minus_m1_empty (C : AxbMCycle 115 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_fifteen_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_fifteen_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 690980101888) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_115 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_fifteen_m2_D :
    ∑ j ∈ Finset.range 2, (((4744932128363250065407512165036383757967981675 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((785 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_fifteen_m2 :
    checkFareyChain 2 785 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4744932128363250065407512165036383757967981659 4744932128363250065407512165036383757967981675 (2 ^ 61 - 1) 51
      [(893, 5935396606578818909, 867052112033965542, 11251312215368812818, 1643609461358669095, 450, 455),
       (110, 5538, 809, 1595, 233, 56, 52),
       (67, 664, 97, 89, 13, 34, 25),
       (52, 397, 58, 89, 13, 26, 26)] = true := rfl

private theorem one_hundred_fifteen_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 115 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 51 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log115_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_fifteen_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 115) (m := 2) (Dnum := 785) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log115_45 hD_bound
    [(893, 5935396606578818909, 867052112033965542, 11251312215368812818, 1643609461358669095, 450, 455),
       (110, 5538, 809, 1595, 233, 56, 52),
       (67, 664, 97, 89, 13, 34, 25),
       (52, 397, 58, 89, 13, 26, 26)] (2 ^ 61 - 1) 51 fareyChk_one_hundred_fifteen_m2 (by omega)

private theorem fpChkP_one_hundred_fifteen_m2_0 : checkFPPlusTree 2 6845490050944 6845490050945 8629337715 6 1 51 = true := rfl
private theorem fpChkP_one_hundred_fifteen_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 51) :
    fpGapOkPlus 2 6845490050944 6845490050945 8629337715 k := by
  exact checkFPPlusTree_mem_local 6 1 51 k (by decide) fpChkP_one_hundred_fifteen_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_fifteen_m2_0 : checkOddTreeFuel 115 true false 2 3 0 1 1 = true := rfl
private theorem oddChkP_one_hundred_fifteen_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 115 true x 3 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_one_hundred_fifteen_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`115x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_fifteen_plus_m2_empty (C : AxbMCycle 115 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_fifteen_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_fifteen_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 8629337715) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_115 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_fifteen_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_fifteen_m2_0 : checkFPMinusTree 2 6845490050944 6845490050945 47052292480 6 1 51 = true := rfl
private theorem fpChkM_one_hundred_fifteen_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 51) :
    fpGapOkMinus 2 6845490050944 6845490050945 47052292480 k := by
  exact checkFPMinusTree_mem_local 6 1 51 k (by decide) fpChkM_one_hundred_fifteen_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`115x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_fifteen_minus_m2_empty (C : AxbMCycle 115 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_fifteen_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_fifteen_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 47052292480) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_115 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_fifteen_m3_D :
    ∑ j ∈ Finset.range 3, (((4744932128363250065407512165036383757967981675 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5471 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_fifteen_m3 :
    checkFareyChain 3 5471 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4744932128363250065407512165036383757967981659 4744932128363250065407512165036383757967981675 (2 ^ 61 - 1) 602
      [(6101, 5935396606578818909, 867052112033965542, 11251312215368812818, 1643609461358669095, 441, 446),
       (999, 33317, 4867, 8728, 1275, 73, 60),
       (657, 5538, 809, 1595, 233, 48, 44),
       (603, 3943, 576, 1595, 233, 44, 44)] = true := rfl

private theorem one_hundred_fifteen_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 115 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 602 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log115_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_fifteen_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 115) (m := 3) (Dnum := 5471) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log115_45 hD_bound
    [(6101, 5935396606578818909, 867052112033965542, 11251312215368812818, 1643609461358669095, 441, 446),
       (999, 33317, 4867, 8728, 1275, 73, 60),
       (657, 5538, 809, 1595, 233, 48, 44),
       (603, 3943, 576, 1595, 233, 44, 44)] (2 ^ 61 - 1) 602 fareyChk_one_hundred_fifteen_m3 (by omega)

private theorem fpChkP_one_hundred_fifteen_m3_0 : checkFPPlusTree 3 6845490050944 6845490050945 818129815 10 1 602 = true := rfl
private theorem fpChkP_one_hundred_fifteen_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 602) :
    fpGapOkPlus 3 6845490050944 6845490050945 818129815 k := by
  exact checkFPPlusTree_mem_local 10 1 602 k (by decide) fpChkP_one_hundred_fifteen_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_fifteen_m3_0 : checkOddTreeFuel 115 true false 3 13 5 1 23 = true := rfl
private theorem oddChkP_one_hundred_fifteen_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 47) :
    syrFuelUnif 115 true x 13 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 23 x (by decide) oddChkP_one_hundred_fifteen_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`115x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_fifteen_plus_m3_empty (C : AxbMCycle 115 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_fifteen_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_fifteen_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 818129815) (Tcert := 47) (by decide) (by decide) C i₀ hmin
    fp_ratio_115 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_fifteen_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_fifteen_m3_0 : checkFPMinusTree 3 6845490050944 6845490050945 2269343744 10 1 602 = true := rfl
private theorem fpChkM_one_hundred_fifteen_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 602) :
    fpGapOkMinus 3 6845490050944 6845490050945 2269343744 k := by
  exact checkFPMinusTree_mem_local 10 1 602 k (by decide) fpChkM_one_hundred_fifteen_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_fifteen_m3_0 : checkOddTreeFuel 115 false false 3 8 3 1 8 = true := rfl
private theorem oddChkM_one_hundred_fifteen_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 17) :
    syrFuelUnif 115 false x 8 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 8 x (by decide) oddChkM_one_hundred_fifteen_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`115x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_fifteen_minus_m3_empty (C : AxbMCycle 115 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_fifteen_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_fifteen_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 2269343744) (Tcert := 17) (by decide) (by decide) C i₀ hmin
    fp_ratio_115 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_fifteen_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_seventeen_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 117 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log117_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 117) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4762173934797756118843977915410370014100249055 4762173934797756118843977915410370014100249064 (2 ^ 61 - 1) 2
      [(117, 14317529415991094027, 2083954782659523811, 5630666567490506210, 819558611123039567, 462, 459),
       (15, 529, 77, 371, 54, 35, 57),
       (6, 48, 7, 55, 8, 17, 23),
       (4, 34, 5, 7, 1, 10, 8),
       (3, 20, 3, 7, 1, 5, 9)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log117_45 hD_bound
    [(117, 14317529415991094027, 2083954782659523811, 5630666567490506210, 819558611123039567, 462, 459),
       (15, 529, 77, 371, 54, 35, 57),
       (6, 48, 7, 55, 8, 17, 23),
       (4, 34, 5, 7, 1, 10, 8),
       (3, 20, 3, 7, 1, 5, 9)] (2 ^ 61 - 1) 2 hchk (by omega)

private theorem fpChkP_one_hundred_seventeen_m1_0 : checkFPPlusTree 1 6870364719583 6870364719584 129635280416 1 1 2 = true := rfl
private theorem fpChkP_one_hundred_seventeen_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 6870364719583 6870364719584 129635280416 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_one_hundred_seventeen_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`117x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_seventeen_plus_m1_empty (C : AxbMCycle 117 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_seventeen_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_seventeen_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 129635280416) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_117 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_seventeen_m1_0 : checkFPMinusTree 1 6870364719583 6870364719584 740729439166 1 1 2 = true := rfl
private theorem fpChkM_one_hundred_seventeen_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 6870364719583 6870364719584 740729439166 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_one_hundred_seventeen_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`117x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_seventeen_minus_m1_empty (C : AxbMCycle 117 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_seventeen_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_seventeen_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 740729439166) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_117 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_seventeen_m2_D :
    ∑ j ∈ Finset.range 2, (((4762173934797756118843977915410370014100249064 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((788 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_seventeen_m2 :
    checkFareyChain 2 788 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4762173934797756118843977915410370014100249055 4762173934797756118843977915410370014100249064 (2 ^ 61 - 1) 98
      [(897, 14317529415991094027, 2083954782659523811, 5630666567490506210, 819558611123039567, 455, 451),
       (99, 11288, 1643, 371, 54, 50, 50)] = true := rfl

private theorem one_hundred_seventeen_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 117 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 98 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log117_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_seventeen_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 117) (m := 2) (Dnum := 788) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log117_45 hD_bound
    [(897, 14317529415991094027, 2083954782659523811, 5630666567490506210, 819558611123039567, 455, 451),
       (99, 11288, 1643, 371, 54, 50, 50)] (2 ^ 61 - 1) 98 fareyChk_one_hundred_seventeen_m2 (by omega)

private theorem fpChkP_one_hundred_seventeen_m2_0 : checkFPPlusTree 2 6870364719583 6870364719584 305142464 7 1 98 = true := rfl
private theorem fpChkP_one_hundred_seventeen_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 98) :
    fpGapOkPlus 2 6870364719583 6870364719584 305142464 k := by
  exact checkFPPlusTree_mem_local 7 1 98 k (by decide) fpChkP_one_hundred_seventeen_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_seventeen_m2_0 : checkOddTreeFuel 117 true true 2 10 6 1 41 = true := rfl
private theorem oddChkP_one_hundred_seventeen_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 83) :
    syrFuelUnif 117 true x 10 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 41 x (by decide) oddChkP_one_hundred_seventeen_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`117x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_seventeen_plus_m2_empty (C : AxbMCycle 117 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_seventeen_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_seventeen_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 305142464) (Tcert := 83) (by decide) (by decide) C i₀ hmin
    fp_ratio_117 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_seventeen_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_seventeen_m2_0 : checkFPMinusTree 2 6870364719583 6870364719584 18083407891 7 1 98 = true := rfl
private theorem fpChkM_one_hundred_seventeen_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 98) :
    fpGapOkMinus 2 6870364719583 6870364719584 18083407891 k := by
  exact checkFPMinusTree_mem_local 7 1 98 k (by decide) fpChkM_one_hundred_seventeen_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_seventeen_m2_0 : checkOddTreeFuel 117 false true 2 3 0 1 1 = true := rfl
private theorem oddChkM_one_hundred_seventeen_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 117 false x 3 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_one_hundred_seventeen_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`117x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_seventeen_minus_m2_empty (C : AxbMCycle 117 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_seventeen_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_seventeen_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 18083407891) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_117 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_seventeen_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem one_hundred_seventeen_m3_D :
    ∑ j ∈ Finset.range 3, (((4762173934797756118843977915410370014100249064 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5508 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_seventeen_m3 :
    checkFareyChain 3 5508 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4762173934797756118843977915410370014100249055 4762173934797756118843977915410370014100249064 (2 ^ 61 - 1) 578
      [(6142, 14317529415991094027, 2083954782659523811, 5630666567490506210, 819558611123039567, 446, 443),
       (964, 22418, 3263, 22789, 3317, 70, 65),
       (579, 11288, 1643, 371, 54, 42, 42)] = true := rfl

private theorem one_hundred_seventeen_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 117 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 578 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log117_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_seventeen_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 117) (m := 3) (Dnum := 5508) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log117_45 hD_bound
    [(6142, 14317529415991094027, 2083954782659523811, 5630666567490506210, 819558611123039567, 446, 443),
       (964, 22418, 3263, 22789, 3317, 70, 65),
       (579, 11288, 1643, 371, 54, 42, 42)] (2 ^ 61 - 1) 578 fareyChk_one_hundred_seventeen_m3 (by omega)

private theorem fpChkP_one_hundred_seventeen_m3_0 : checkFPPlusTree 3 6870364719583 6870364719584 305142464 10 1 578 = true := rfl
private theorem fpChkP_one_hundred_seventeen_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 578) :
    fpGapOkPlus 3 6870364719583 6870364719584 305142464 k := by
  exact checkFPPlusTree_mem_local 10 1 578 k (by decide) fpChkP_one_hundred_seventeen_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_seventeen_m3_0 : checkOddTreeFuel 117 true true 3 12 6 1 62 = true := rfl
private theorem oddChkP_one_hundred_seventeen_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 124) :
    syrFuelUnif 117 true x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 62 x (by decide) oddChkP_one_hundred_seventeen_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`117x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_seventeen_plus_m3_empty (C : AxbMCycle 117 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_seventeen_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_seventeen_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 305142464) (Tcert := 124) (by decide) (by decide) C i₀ hmin
    fp_ratio_117 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_seventeen_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_seventeen_m3_0 : checkFPMinusTree 3 6870364719583 6870364719584 15337125229 10 1 578 = true := rfl
private theorem fpChkM_one_hundred_seventeen_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 578) :
    fpGapOkMinus 3 6870364719583 6870364719584 15337125229 k := by
  exact checkFPMinusTree_mem_local 10 1 578 k (by decide) fpChkM_one_hundred_seventeen_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_seventeen_m3_0 : checkOddTreeFuel 117 false true 3 4 0 1 1 = true := rfl
private theorem oddChkM_one_hundred_seventeen_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 117 false x 4 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_one_hundred_seventeen_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`117x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_seventeen_minus_m3_empty (C : AxbMCycle 117 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_seventeen_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_seventeen_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 15337125229) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_117 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_seventeen_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem one_hundred_nineteen_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 119 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log119_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 119) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4779123493111529385354887361316306265225287735 4779123493111529385354887361316306265225287747 (2 ^ 61 - 1) 2
      [(119, 14248279740533763489, 2066520135798024574, 11018410253892646123, 1598071280800076809, 468, 462),
       (11, 131, 19, 2165, 314, 43, 43),
       (6, 62, 9, 69, 10, 22, 23),
       (3, 34, 5, 7, 1, 10, 10)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log119_45 hD_bound
    [(119, 14248279740533763489, 2066520135798024574, 11018410253892646123, 1598071280800076809, 468, 462),
       (11, 131, 19, 2165, 314, 43, 43),
       (6, 62, 9, 69, 10, 22, 23),
       (3, 34, 5, 7, 1, 10, 10)] (2 ^ 61 - 1) 2 hchk (by omega)

private theorem fpChkP_one_hundred_nineteen_m1_0 : checkFPPlusTree 1 6894817763307 6894817763308 105182236692 1 1 2 = true := rfl
private theorem fpChkP_one_hundred_nineteen_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 6894817763307 6894817763308 105182236692 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_one_hundred_nineteen_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`119x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_nineteen_plus_m1_empty (C : AxbMCycle 119 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_nineteen_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_nineteen_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 105182236692) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_119 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_nineteen_m1_0 : checkFPMinusTree 1 6894817763307 6894817763308 789635526614 1 1 2 = true := rfl
private theorem fpChkM_one_hundred_nineteen_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 6894817763307 6894817763308 789635526614 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_one_hundred_nineteen_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`119x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_nineteen_minus_m1_empty (C : AxbMCycle 119 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_nineteen_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_nineteen_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 789635526614) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_119 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_nineteen_m2_D :
    ∑ j ∈ Finset.range 2, (((4779123493111529385354887361316306265225287747 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((790 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_nineteen_m2 :
    checkFareyChain 2 790 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4779123493111529385354887361316306265225287735 4779123493111529385354887361316306265225287747 (2 ^ 61 - 1) 71
      [(909, 14248279740533763489, 2066520135798024574, 11018410253892646123, 1598071280800076809, 460, 454),
       (121, 4523, 656, 4392, 637, 61, 56),
       (72, 131, 19, 2165, 314, 36, 36)] = true := rfl

private theorem one_hundred_nineteen_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 119 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 71 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log119_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_nineteen_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 119) (m := 2) (Dnum := 790) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log119_45 hD_bound
    [(909, 14248279740533763489, 2066520135798024574, 11018410253892646123, 1598071280800076809, 460, 454),
       (121, 4523, 656, 4392, 637, 61, 56),
       (72, 131, 19, 2165, 314, 36, 36)] (2 ^ 61 - 1) 71 fareyChk_one_hundred_nineteen_m2 (by omega)

private theorem fpChkP_one_hundred_nineteen_m2_0 : checkFPPlusTree 2 6894817763307 6894817763308 47209858364 7 1 71 = true := rfl
private theorem fpChkP_one_hundred_nineteen_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 71) :
    fpGapOkPlus 2 6894817763307 6894817763308 47209858364 k := by
  exact checkFPPlusTree_mem_local 7 1 71 k (by decide) fpChkP_one_hundred_nineteen_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`119x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_nineteen_plus_m2_empty (C : AxbMCycle 119 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_nineteen_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_nineteen_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 47209858364) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_119 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_nineteen_m2_0 : checkFPMinusTree 2 6894817763307 6894817763308 1537502833 7 1 71 = true := rfl
private theorem fpChkM_one_hundred_nineteen_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 71) :
    fpGapOkMinus 2 6894817763307 6894817763308 1537502833 k := by
  exact checkFPMinusTree_mem_local 7 1 71 k (by decide) fpChkM_one_hundred_nineteen_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_nineteen_m2_0 : checkOddTreeFuel 119 false false 2 6 3 1 8 = true := rfl
private theorem oddChkM_one_hundred_nineteen_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 17) :
    syrFuelUnif 119 false x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 8 x (by decide) oddChkM_one_hundred_nineteen_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`119x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_nineteen_minus_m2_empty (C : AxbMCycle 119 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_nineteen_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_nineteen_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 1537502833) (Tcert := 17) (by decide) (by decide) C i₀ hmin
    fp_ratio_119 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_nineteen_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_nineteen_m3_D :
    ∑ j ∈ Finset.range 3, (((4779123493111529385354887361316306265225287747 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5544 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_nineteen_m3 :
    checkFareyChain 3 5544 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4779123493111529385354887361316306265225287735 4779123493111529385354887361316306265225287747 (2 ^ 61 - 1) 734
      [(6251, 14248279740533763489, 2066520135798024574, 11018410253892646123, 1598071280800076809, 451, 446),
       (985, 31399, 4554, 13438, 1949, 71, 63),
       (735, 4523, 656, 4392, 637, 53, 48)] = true := rfl

private theorem one_hundred_nineteen_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 119 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 734 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log119_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_nineteen_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 119) (m := 3) (Dnum := 5544) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log119_45 hD_bound
    [(6251, 14248279740533763489, 2066520135798024574, 11018410253892646123, 1598071280800076809, 451, 446),
       (985, 31399, 4554, 13438, 1949, 71, 63),
       (735, 4523, 656, 4392, 637, 53, 48)] (2 ^ 61 - 1) 734 fareyChk_one_hundred_nineteen_m3 (by omega)

private theorem fpChkP_one_hundred_nineteen_m3_0 : checkFPPlusTree 3 6894817763307 6894817763308 1084772804 10 1 734 = true := rfl
private theorem fpChkP_one_hundred_nineteen_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 734) :
    fpGapOkPlus 3 6894817763307 6894817763308 1084772804 k := by
  exact checkFPPlusTree_mem_local 10 1 734 k (by decide) fpChkP_one_hundred_nineteen_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_nineteen_m3_0 : checkOddTreeFuel 119 true false 3 12 5 1 17 = true := rfl
private theorem oddChkP_one_hundred_nineteen_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 35) :
    syrFuelUnif 119 true x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 17 x (by decide) oddChkP_one_hundred_nineteen_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`119x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_nineteen_plus_m3_empty (C : AxbMCycle 119 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_nineteen_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_nineteen_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1084772804) (Tcert := 35) (by decide) (by decide) C i₀ hmin
    fp_ratio_119 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_nineteen_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_nineteen_m3_0 : checkFPMinusTree 3 6894817763307 6894817763308 452729392 10 1 734 = true := rfl
private theorem fpChkM_one_hundred_nineteen_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 734) :
    fpGapOkMinus 3 6894817763307 6894817763308 452729392 k := by
  exact checkFPMinusTree_mem_local 10 1 734 k (by decide) fpChkM_one_hundred_nineteen_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_nineteen_m3_0 : checkOddTreeFuel 119 false false 3 12 6 1 41 = true := rfl
private theorem oddChkM_one_hundred_nineteen_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 82) :
    syrFuelUnif 119 false x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 41 x (by decide) oddChkM_one_hundred_nineteen_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`119x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_nineteen_minus_m3_empty (C : AxbMCycle 119 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_nineteen_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_nineteen_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 452729392) (Tcert := 82) (by decide) (by decide) C i₀ hmin
    fp_ratio_119 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_nineteen_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_twenty_one_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 121 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log121_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 121) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4795790545596741088123887155930258599643413698 4795790545596741088123887155930258599643413714 (2 ^ 61 - 1) 3
      [(117, 12957413636736209100, 1872766261216091987, 5264338839436390223, 760867596150095741, 458, 462),
       (12, 595, 86, 256, 37, 36, 45),
       (6, 76, 11, 7, 1, 19, 8),
       (4, 41, 6, 7, 1, 9, 10)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log121_45 hD_bound
    [(117, 12957413636736209100, 1872766261216091987, 5264338839436390223, 760867596150095741, 458, 462),
       (12, 595, 86, 256, 37, 36, 45),
       (6, 76, 11, 7, 1, 19, 8),
       (4, 41, 6, 7, 1, 9, 10)] (2 ^ 61 - 1) 3 hchk (by omega)

private theorem fpChkP_one_hundred_twenty_one_m1_0 : checkFPPlusTree 1 6918863237274 6918863237275 81136762725 2 1 3 = true := rfl
private theorem fpChkP_one_hundred_twenty_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkPlus 1 6918863237274 6918863237275 81136762725 k := by
  exact checkFPPlusTree_mem_local 2 1 3 k (by decide) fpChkP_one_hundred_twenty_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`121x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_twenty_one_plus_m1_empty (C : AxbMCycle 121 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_one_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 81136762725) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_121 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_twenty_one_m1_0 : checkFPMinusTree 1 6918863237274 6918863237275 756589711822 2 1 3 = true := rfl
private theorem fpChkM_one_hundred_twenty_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkMinus 1 6918863237274 6918863237275 756589711822 k := by
  exact checkFPMinusTree_mem_local 2 1 3 k (by decide) fpChkM_one_hundred_twenty_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`121x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_twenty_one_minus_m1_empty (C : AxbMCycle 121 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_one_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 756589711822) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_121 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_twenty_one_m2_D :
    ∑ j ∈ Finset.range 2, (((4795790545596741088123887155930258599643413714 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((792 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_twenty_one_m2 :
    checkFareyChain 2 792 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4795790545596741088123887155930258599643413698 4795790545596741088123887155930258599643413714 (2 ^ 61 - 1) 75
      [(899, 12957413636736209100, 1872766261216091987, 5264338839436390223, 760867596150095741, 450, 454),
       (119, 3155, 456, 3411, 493, 51, 60),
       (76, 595, 86, 256, 37, 29, 38)] = true := rfl

private theorem one_hundred_twenty_one_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 121 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 75 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log121_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_twenty_one_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 121) (m := 2) (Dnum := 792) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log121_45 hD_bound
    [(899, 12957413636736209100, 1872766261216091987, 5264338839436390223, 760867596150095741, 450, 454),
       (119, 3155, 456, 3411, 493, 51, 60),
       (76, 595, 86, 256, 37, 29, 38)] (2 ^ 61 - 1) 75 fareyChk_one_hundred_twenty_one_m2 (by omega)

private theorem fpChkP_one_hundred_twenty_one_m2_0 : checkFPPlusTree 2 6918863237274 6918863237275 2060220825 7 1 75 = true := rfl
private theorem fpChkP_one_hundred_twenty_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 75) :
    fpGapOkPlus 2 6918863237274 6918863237275 2060220825 k := by
  exact checkFPPlusTree_mem_local 7 1 75 k (by decide) fpChkP_one_hundred_twenty_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_twenty_one_m2_0 : checkOddTreeFuel 121 true false 2 6 3 1 6 = true := rfl
private theorem oddChkP_one_hundred_twenty_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 12) :
    syrFuelUnif 121 true x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 6 x (by decide) oddChkP_one_hundred_twenty_one_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`121x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_twenty_one_plus_m2_empty (C : AxbMCycle 121 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_one_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 2060220825) (Tcert := 12) (by decide) (by decide) C i₀ hmin
    fp_ratio_121 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_twenty_one_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_twenty_one_m2_0 : checkFPMinusTree 2 6918863237274 6918863237275 24298626426 7 1 75 = true := rfl
private theorem fpChkM_one_hundred_twenty_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 75) :
    fpGapOkMinus 2 6918863237274 6918863237275 24298626426 k := by
  exact checkFPMinusTree_mem_local 7 1 75 k (by decide) fpChkM_one_hundred_twenty_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_twenty_one_m2_0 : checkOddTreeFuel 121 false false 2 5 0 1 1 = true := rfl
private theorem oddChkM_one_hundred_twenty_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 121 false x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_one_hundred_twenty_one_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`121x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_twenty_one_minus_m2_empty (C : AxbMCycle 121 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_one_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 24298626426) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_121 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_twenty_one_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_twenty_one_m3_D :
    ∑ j ∈ Finset.range 3, (((4795790545596741088123887155930258599643413714 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5579 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_twenty_one_m3 :
    checkFareyChain 3 5579 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4795790545596741088123887155930258599643413698 4795790545596741088123887155930258599643413714 (2 ^ 61 - 1) 725
      [(6207, 12957413636736209100, 1872766261216091987, 5264338839436390223, 760867596150095741, 441, 445),
       (977, 30187, 4363, 16799, 2428, 64, 70),
       (726, 6566, 949, 3411, 493, 49, 52)] = true := rfl

private theorem one_hundred_twenty_one_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 121 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 725 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log121_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_twenty_one_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 121) (m := 3) (Dnum := 5579) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log121_45 hD_bound
    [(6207, 12957413636736209100, 1872766261216091987, 5264338839436390223, 760867596150095741, 441, 445),
       (977, 30187, 4363, 16799, 2428, 64, 70),
       (726, 6566, 949, 3411, 493, 49, 52)] (2 ^ 61 - 1) 725 fareyChk_one_hundred_twenty_one_m3 (by omega)

private theorem fpChkP_one_hundred_twenty_one_m3_0 : checkFPPlusTree 3 6918863237274 6918863237275 424023425 10 1 725 = true := rfl
private theorem fpChkP_one_hundred_twenty_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 725) :
    fpGapOkPlus 3 6918863237274 6918863237275 424023425 k := by
  exact checkFPPlusTree_mem_local 10 1 725 k (by decide) fpChkP_one_hundred_twenty_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_twenty_one_m3_0 : checkOddTreeFuel 121 true false 3 14 6 1 43 = true := rfl
private theorem oddChkP_one_hundred_twenty_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 86) :
    syrFuelUnif 121 true x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 43 x (by decide) oddChkP_one_hundred_twenty_one_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`121x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_twenty_one_plus_m3_empty (C : AxbMCycle 121 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_one_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 424023425) (Tcert := 86) (by decide) (by decide) C i₀ hmin
    fp_ratio_121 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_twenty_one_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_twenty_one_m3_0 : checkFPMinusTree 3 6918863237274 6918863237275 1636196944 10 1 725 = true := rfl
private theorem fpChkM_one_hundred_twenty_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 725) :
    fpGapOkMinus 3 6918863237274 6918863237275 1636196944 k := by
  exact checkFPMinusTree_mem_local 10 1 725 k (by decide) fpChkM_one_hundred_twenty_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_twenty_one_m3_0 : checkOddTreeFuel 121 false false 3 12 4 1 11 = true := rfl
private theorem oddChkM_one_hundred_twenty_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 23) :
    syrFuelUnif 121 false x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 11 x (by decide) oddChkM_one_hundred_twenty_one_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`121x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_twenty_one_minus_m3_empty (C : AxbMCycle 121 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_one_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 1636196944) (Tcert := 23) (by decide) (by decide) C i₀ hmin
    fp_ratio_121 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_twenty_one_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_twenty_three_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 123 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log123_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 123) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4812184355372417495262008609959933293023901019 4812184355372417495262008609959933293023901032 (2 ^ 61 - 1) 3
      [(118, 14201244249838099259, 2045547652643207251, 12884810720574730338, 1855928527144665343, 467, 464),
       (14, 361, 52, 604, 87, 36, 52),
       (6, 104, 15, 7, 1, 19, 10),
       (4, 62, 9, 7, 1, 11, 12)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log123_45 hD_bound
    [(118, 14201244249838099259, 2045547652643207251, 12884810720574730338, 1855928527144665343, 467, 464),
       (14, 361, 52, 604, 87, 36, 52),
       (6, 104, 15, 7, 1, 19, 10),
       (4, 62, 9, 7, 1, 11, 12)] (2 ^ 61 - 1) 3 hchk (by omega)

private theorem fpChkP_one_hundred_twenty_three_m1_0 : checkFPPlusTree 1 6942514505339 6942514505340 57485494660 2 1 3 = true := rfl
private theorem fpChkP_one_hundred_twenty_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkPlus 1 6942514505339 6942514505340 57485494660 k := by
  exact checkFPPlusTree_mem_local 2 1 3 k (by decide) fpChkP_one_hundred_twenty_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`123x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_twenty_three_plus_m1_empty (C : AxbMCycle 123 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_three_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 57485494660) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_123 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_twenty_three_m1_0 : checkFPMinusTree 1 6942514505339 6942514505340 827543516017 2 1 3 = true := rfl
private theorem fpChkM_one_hundred_twenty_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkMinus 1 6942514505339 6942514505340 827543516017 k := by
  exact checkFPMinusTree_mem_local 2 1 3 k (by decide) fpChkM_one_hundred_twenty_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`123x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_twenty_three_minus_m1_empty (C : AxbMCycle 123 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_three_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 827543516017) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_123 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_twenty_three_m2_D :
    ∑ j ∈ Finset.range 2, (((4812184355372417495262008609959933293023901032 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((795 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_twenty_three_m2 :
    checkFareyChain 2 795 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4812184355372417495262008609959933293023901019 4812184355372417495262008609959933293023901032 (2 ^ 61 - 1) 89
      [(913, 14201244249838099259, 2045547652643207251, 12884810720574730338, 1855928527144665343, 459, 456),
       (126, 5193, 748, 5797, 835, 58, 63),
       (90, 361, 52, 604, 87, 30, 45)] = true := rfl

private theorem one_hundred_twenty_three_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 123 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 89 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log123_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_twenty_three_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 123) (m := 2) (Dnum := 795) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log123_45 hD_bound
    [(913, 14201244249838099259, 2045547652643207251, 12884810720574730338, 1855928527144665343, 459, 456),
       (126, 5193, 748, 5797, 835, 58, 63),
       (90, 361, 52, 604, 87, 30, 45)] (2 ^ 61 - 1) 89 fareyChk_one_hundred_twenty_three_m2 (by omega)

private theorem fpChkP_one_hundred_twenty_three_m2_0 : checkFPPlusTree 2 6942514505339 6942514505340 1238035420 7 1 89 = true := rfl
private theorem fpChkP_one_hundred_twenty_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 89) :
    fpGapOkPlus 2 6942514505339 6942514505340 1238035420 k := by
  exact checkFPPlusTree_mem_local 7 1 89 k (by decide) fpChkP_one_hundred_twenty_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_twenty_three_m2_0 : checkOddTreeFuel 123 true true 2 6 4 1 10 = true := rfl
private theorem oddChkP_one_hundred_twenty_three_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 20) :
    syrFuelUnif 123 true x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 10 x (by decide) oddChkP_one_hundred_twenty_three_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`123x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_twenty_three_plus_m2_empty (C : AxbMCycle 123 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_three_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1238035420) (Tcert := 20) (by decide) (by decide) C i₀ hmin
    fp_ratio_123 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_twenty_three_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_twenty_three_m2_0 : checkFPMinusTree 2 6942514505339 6942514505340 10754277628 7 1 89 = true := rfl
private theorem fpChkM_one_hundred_twenty_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 89) :
    fpGapOkMinus 2 6942514505339 6942514505340 10754277628 k := by
  exact checkFPMinusTree_mem_local 7 1 89 k (by decide) fpChkM_one_hundred_twenty_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_twenty_three_m2_0 : checkOddTreeFuel 123 false true 2 5 0 1 1 = true := rfl
private theorem oddChkM_one_hundred_twenty_three_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 123 false x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_one_hundred_twenty_three_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`123x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_twenty_three_minus_m2_empty (C : AxbMCycle 123 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_three_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 10754277628) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_123 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_twenty_three_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem one_hundred_twenty_three_m3_D :
    ∑ j ∈ Finset.range 3, (((4812184355372417495262008609959933293023901032 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5615 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_twenty_three_m3 :
    checkFareyChain 3 5615 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4812184355372417495262008609959933293023901019 4812184355372417495262008609959933293023901032 (2 ^ 61 - 1) 589
      [(6317, 14201244249838099259, 2045547652643207251, 12884810720574730338, 1855928527144665343, 450, 447),
       (969, 16787, 2418, 39371, 5671, 69, 67),
       (773, 5193, 748, 5797, 835, 50, 55),
       (702, 5193, 748, 604, 87, 50, 36),
       (632, 4589, 661, 604, 87, 45, 36),
       (590, 3985, 574, 604, 87, 42, 37)] = true := rfl

private theorem one_hundred_twenty_three_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 123 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 589 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log123_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_twenty_three_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 123) (m := 3) (Dnum := 5615) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log123_45 hD_bound
    [(6317, 14201244249838099259, 2045547652643207251, 12884810720574730338, 1855928527144665343, 450, 447),
       (969, 16787, 2418, 39371, 5671, 69, 67),
       (773, 5193, 748, 5797, 835, 50, 55),
       (702, 5193, 748, 604, 87, 50, 36),
       (632, 4589, 661, 604, 87, 45, 36),
       (590, 3985, 574, 604, 87, 42, 37)] (2 ^ 61 - 1) 589 fareyChk_one_hundred_twenty_three_m3 (by omega)

private theorem fpChkP_one_hundred_twenty_three_m3_0 : checkFPPlusTree 3 6942514505339 6942514505340 1238035420 10 1 589 = true := rfl
private theorem fpChkP_one_hundred_twenty_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 589) :
    fpGapOkPlus 3 6942514505339 6942514505340 1238035420 k := by
  exact checkFPPlusTree_mem_local 10 1 589 k (by decide) fpChkP_one_hundred_twenty_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_twenty_three_m3_0 : checkOddTreeFuel 123 true true 3 14 4 1 14 = true := rfl
private theorem oddChkP_one_hundred_twenty_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 29) :
    syrFuelUnif 123 true x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 14 x (by decide) oddChkP_one_hundred_twenty_three_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`123x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_twenty_three_plus_m3_empty (C : AxbMCycle 123 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_three_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1238035420) (Tcert := 29) (by decide) (by decide) C i₀ hmin
    fp_ratio_123 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_twenty_three_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_twenty_three_m3_0 : checkFPMinusTree 3 6942514505339 6942514505340 3326064586 10 1 589 = true := rfl
private theorem fpChkM_one_hundred_twenty_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 589) :
    fpGapOkMinus 3 6942514505339 6942514505340 3326064586 k := by
  exact checkFPMinusTree_mem_local 10 1 589 k (by decide) fpChkM_one_hundred_twenty_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_twenty_three_m3_0 : checkOddTreeFuel 123 false true 3 7 3 1 5 = true := rfl
private theorem oddChkM_one_hundred_twenty_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 11) :
    syrFuelUnif 123 false x 7 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 5 x (by decide) oddChkM_one_hundred_twenty_three_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`123x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_twenty_three_minus_m3_empty (C : AxbMCycle 123 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_three_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 3326064586) (Tcert := 11) (by decide) (by decide) C i₀ hmin
    fp_ratio_123 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_twenty_three_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem one_hundred_twenty_five_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 125 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log125_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 125) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4828313737302301123802277999678562918576804044 4828313737302301123802277999678562918576804071 (2 ^ 61 - 1) 3
      [(117, 10571507660905420073, 1517633511015084226, 9259890119722838535, 1329339201633350533, 461, 463),
       (11, 202, 29, 613, 88, 36, 41),
       (4, 104, 15, 7, 1, 14, 15)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log125_45 hD_bound
    [(117, 10571507660905420073, 1517633511015084226, 9259890119722838535, 1329339201633350533, 461, 463),
       (11, 202, 29, 613, 88, 36, 41),
       (4, 104, 15, 7, 1, 14, 15)] (2 ^ 61 - 1) 3 hchk (by omega)

private theorem fpChkP_one_hundred_twenty_five_m1_0 : checkFPPlusTree 1 6965784284662 6965784284663 34215715337 2 1 3 = true := rfl
private theorem fpChkP_one_hundred_twenty_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkPlus 1 6965784284662 6965784284663 34215715337 k := by
  exact checkFPPlusTree_mem_local 2 1 3 k (by decide) fpChkP_one_hundred_twenty_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`125x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_twenty_five_plus_m1_empty (C : AxbMCycle 125 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_five_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 34215715337) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_125 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_twenty_five_m1_0 : checkFPMinusTree 1 6965784284662 6965784284663 897352853986 2 1 3 = true := rfl
private theorem fpChkM_one_hundred_twenty_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkMinus 1 6965784284662 6965784284663 897352853986 k := by
  exact checkFPMinusTree_mem_local 2 1 3 k (by decide) fpChkM_one_hundred_twenty_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`125x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_twenty_five_minus_m1_empty (C : AxbMCycle 125 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_five_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 897352853986) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_125 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_twenty_five_m2_D :
    ∑ j ∈ Finset.range 2, (((4828313737302301123802277999678562918576804071 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((797 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_twenty_five_m2 :
    checkFareyChain 2 797 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4828313737302301123802277999678562918576804044 4828313737302301123802277999678562918576804071 (2 ^ 61 - 1) 59
      [(907, 10571507660905420073, 1517633511015084226, 9259890119722838535, 1329339201633350533, 453, 455),
       (122, 6311, 906, 4479, 643, 61, 58),
       (84, 202, 29, 815, 117, 29, 42),
       (60, 202, 29, 411, 59, 30, 30)] = true := rfl

private theorem one_hundred_twenty_five_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 125 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 59 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log125_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_twenty_five_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 125) (m := 2) (Dnum := 797) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log125_45 hD_bound
    [(907, 10571507660905420073, 1517633511015084226, 9259890119722838535, 1329339201633350533, 453, 455),
       (122, 6311, 906, 4479, 643, 61, 58),
       (84, 202, 29, 815, 117, 29, 42),
       (60, 202, 29, 411, 59, 30, 30)] (2 ^ 61 - 1) 59 fareyChk_one_hundred_twenty_five_m2 (by omega)

private theorem fpChkP_one_hundred_twenty_five_m2_0 : checkFPPlusTree 2 6965784284662 6965784284663 18727204883 6 1 59 = true := rfl
private theorem fpChkP_one_hundred_twenty_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 59) :
    fpGapOkPlus 2 6965784284662 6965784284663 18727204883 k := by
  exact checkFPPlusTree_mem_local 6 1 59 k (by decide) fpChkP_one_hundred_twenty_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_twenty_five_m2_0 : checkOddTreeFuel 125 true false 2 5 0 1 1 = true := rfl
private theorem oddChkP_one_hundred_twenty_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 125 true x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_one_hundred_twenty_five_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`125x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_twenty_five_plus_m2_empty (C : AxbMCycle 125 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_five_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 18727204883) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_125 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_twenty_five_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_twenty_five_m2_0 : checkFPMinusTree 2 6965784284662 6965784284663 7744255198 6 1 59 = true := rfl
private theorem fpChkM_one_hundred_twenty_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 59) :
    fpGapOkMinus 2 6965784284662 6965784284663 7744255198 k := by
  exact checkFPMinusTree_mem_local 6 1 59 k (by decide) fpChkM_one_hundred_twenty_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_twenty_five_m2_0 : checkOddTreeFuel 125 false false 2 8 1 1 2 = true := rfl
private theorem oddChkM_one_hundred_twenty_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 4) :
    syrFuelUnif 125 false x 8 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkM_one_hundred_twenty_five_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`125x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_twenty_five_minus_m2_empty (C : AxbMCycle 125 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_five_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 7744255198) (Tcert := 4) (by decide) (by decide) C i₀ hmin
    fp_ratio_125 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_twenty_five_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_twenty_five_m3_D :
    ∑ j ∈ Finset.range 3, (((4828313737302301123802277999678562918576804071 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5649 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_twenty_five_m3 :
    checkFareyChain 3 5649 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4828313737302301123802277999678562918576804044 4828313737302301123802277999678562918576804071 (2 ^ 61 - 1) 706
      [(6299, 10571507660905420073, 1517633511015084226, 9259890119722838535, 1329339201633350533, 444, 446),
       (989, 38681, 5553, 10790, 1549, 70, 63),
       (749, 6311, 906, 4479, 643, 53, 50),
       (707, 1832, 263, 4479, 643, 42, 50)] = true := rfl

private theorem one_hundred_twenty_five_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 125 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 706 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log125_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_twenty_five_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 125) (m := 3) (Dnum := 5649) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log125_45 hD_bound
    [(6299, 10571507660905420073, 1517633511015084226, 9259890119722838535, 1329339201633350533, 444, 446),
       (989, 38681, 5553, 10790, 1549, 70, 63),
       (749, 6311, 906, 4479, 643, 53, 50),
       (707, 1832, 263, 4479, 643, 42, 50)] (2 ^ 61 - 1) 706 fareyChk_one_hundred_twenty_five_m3 (by omega)

private theorem fpChkP_one_hundred_twenty_five_m3_0 : checkFPPlusTree 3 6965784284662 6965784284663 704961691 10 1 706 = true := rfl
private theorem fpChkP_one_hundred_twenty_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 706) :
    fpGapOkPlus 3 6965784284662 6965784284663 704961691 k := by
  exact checkFPPlusTree_mem_local 10 1 706 k (by decide) fpChkP_one_hundred_twenty_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_twenty_five_m3_0 : checkOddTreeFuel 125 true false 3 15 5 1 25 = true := rfl
private theorem oddChkP_one_hundred_twenty_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 50) :
    syrFuelUnif 125 true x 15 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 25 x (by decide) oddChkP_one_hundred_twenty_five_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`125x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_twenty_five_plus_m3_empty (C : AxbMCycle 125 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_five_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 704961691) (Tcert := 50) (by decide) (by decide) C i₀ hmin
    fp_ratio_125 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_twenty_five_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_twenty_five_m3_0 : checkFPMinusTree 3 6965784284662 6965784284663 1266866106 10 1 706 = true := rfl
private theorem fpChkM_one_hundred_twenty_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 706) :
    fpGapOkMinus 3 6965784284662 6965784284663 1266866106 k := by
  exact checkFPMinusTree_mem_local 10 1 706 k (by decide) fpChkM_one_hundred_twenty_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_twenty_five_m3_0 : checkOddTreeFuel 125 false false 3 10 4 1 14 = true := rfl
private theorem oddChkM_one_hundred_twenty_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 28) :
    syrFuelUnif 125 false x 10 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 14 x (by decide) oddChkM_one_hundred_twenty_five_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`125x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_twenty_five_minus_m3_empty (C : AxbMCycle 125 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_five_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 1266866106) (Tcert := 28) (by decide) (by decide) C i₀ hmin
    fp_ratio_125 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_twenty_five_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_twenty_seven_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 127 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 4 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log127_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 127) (m := 1) (Dnum := 101) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4844187086458591273047440807716292394873909118 4844187086458591273047440807716292394873909129 (2 ^ 61 - 1) 4
      [(117, 3526906536596873789, 504659559655399355, 29244269157020674567, 4184516896630458956, 462, 461),
       (12, 615, 88, 622, 89, 46, 43),
       (5, 307, 44, 7, 1, 19, 19)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log127_45 hD_bound
    [(117, 3526906536596873789, 504659559655399355, 29244269157020674567, 4184516896630458956, 462, 461),
       (12, 615, 88, 622, 89, 46, 43),
       (5, 307, 44, 7, 1, 19, 19)] (2 ^ 61 - 1) 4 hchk (by omega)

private theorem fpChkP_one_hundred_twenty_seven_m1_0 : checkFPPlusTree 1 6988684686772 6988684686773 11315313227 2 1 4 = true := rfl
private theorem fpChkP_one_hundred_twenty_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkPlus 1 6988684686772 6988684686773 11315313227 k := by
  exact checkFPPlusTree_mem_local 2 1 4 k (by decide) fpChkP_one_hundred_twenty_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`127x + 1, m = 1`: ONLY `1×{1}`** -/
theorem one_hundred_twenty_seven_plus_m1_only_one (C : AxbMCycle 127 1 1) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_seven_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 11315313227) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_127 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
  intro i
  have hi : i = i₀ := Subsingleton.elim i i₀
  rw [hi, h1]

private theorem fpChkM_one_hundred_twenty_seven_m1_0 : checkFPMinusTree 1 6988684686772 6988684686773 954738747088 2 1 4 = true := rfl
private theorem fpChkM_one_hundred_twenty_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkMinus 1 6988684686772 6988684686773 954738747088 k := by
  exact checkFPMinusTree_mem_local 2 1 4 k (by decide) fpChkM_one_hundred_twenty_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`127x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_twenty_seven_minus_m1_empty (C : AxbMCycle 127 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_seven_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 954738747088) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_127 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_twenty_seven_m2_D :
    ∑ j ∈ Finset.range 2, (((4844187086458591273047440807716292394873909129 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((799 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_twenty_seven_m2 :
    checkFareyChain 2 799 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4844187086458591273047440807716292394873909118 4844187086458591273047440807716292394873909129 (2 ^ 61 - 1) 59
      [(909, 3526906536596873789, 504659559655399355, 29244269157020674567, 4184516896630458956, 455, 453),
       (142, 4941, 707, 3089, 442, 71, 51),
       (78, 615, 88, 622, 89, 39, 36),
       (60, 601, 86, 7, 1, 30, 10)] = true := rfl

private theorem one_hundred_twenty_seven_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 127 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 59 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log127_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_twenty_seven_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 127) (m := 2) (Dnum := 799) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log127_45 hD_bound
    [(909, 3526906536596873789, 504659559655399355, 29244269157020674567, 4184516896630458956, 455, 453),
       (142, 4941, 707, 3089, 442, 71, 51),
       (78, 615, 88, 622, 89, 39, 36),
       (60, 601, 86, 7, 1, 30, 10)] (2 ^ 61 - 1) 59 fareyChk_one_hundred_twenty_seven_m2 (by omega)

private theorem fpChkP_one_hundred_twenty_seven_m2_0 : checkFPPlusTree 2 6988684686772 6988684686773 22630626454 6 1 59 = true := rfl
private theorem fpChkP_one_hundred_twenty_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 59) :
    fpGapOkPlus 2 6988684686772 6988684686773 22630626454 k := by
  exact checkFPPlusTree_mem_local 6 1 59 k (by decide) fpChkP_one_hundred_twenty_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`127x + 1, m = 2`: ONLY `2×{1}`** -/
theorem one_hundred_twenty_seven_plus_m2_only_one (C : AxbMCycle 127 1 2) : (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_seven_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 22630626454) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_127 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
  have hall := one_valley_propagates_all_one_plus (s := 7) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

private theorem fpChkM_one_hundred_twenty_seven_m2_0 : checkFPMinusTree 2 6988684686772 6988684686773 332396519548 6 1 59 = true := rfl
private theorem fpChkM_one_hundred_twenty_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 59) :
    fpGapOkMinus 2 6988684686772 6988684686773 332396519548 k := by
  exact checkFPMinusTree_mem_local 6 1 59 k (by decide) fpChkM_one_hundred_twenty_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`127x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_twenty_seven_minus_m2_empty (C : AxbMCycle 127 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_seven_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 332396519548) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_127 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_twenty_seven_m3_D :
    ∑ j ∈ Finset.range 3, (((4844187086458591273047440807716292394873909129 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5684 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_twenty_seven_m3 :
    checkFareyChain 3 5684 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4844187086458591273047440807716292394873909118 4844187086458591273047440807716292394873909129 (2 ^ 61 - 1) 895
      [(6338, 3526906536596873789, 504659559655399355, 29244269157020674567, 4184516896630458956, 446, 445),
       (896, 4941, 707, 47558, 6805, 63, 63)] = true := rfl

private theorem one_hundred_twenty_seven_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 127 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 895 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log127_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_twenty_seven_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 127) (m := 3) (Dnum := 5684) (E := 61)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log127_45 hD_bound
    [(6338, 3526906536596873789, 504659559655399355, 29244269157020674567, 4184516896630458956, 446, 445),
       (896, 4941, 707, 47558, 6805, 63, 63)] (2 ^ 61 - 1) 895 fareyChk_one_hundred_twenty_seven_m3 (by omega)

private theorem fpChkP_one_hundred_twenty_seven_m3_0 : checkFPPlusTree 3 6988684686772 6988684686773 1368446334 10 1 895 = true := rfl
private theorem fpChkP_one_hundred_twenty_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 895) :
    fpGapOkPlus 3 6988684686772 6988684686773 1368446334 k := by
  exact checkFPPlusTree_mem_local 10 1 895 k (by decide) fpChkP_one_hundred_twenty_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_twenty_seven_m3_0 : checkOddTreeFuel 127 true false 3 8 4 3 12 = true := rfl
private theorem oddChkP_one_hundred_twenty_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 3 ≤ x) (hhi : x < 26) :
    syrFuelUnif 127 true x 8 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 3 12 x (by decide) oddChkP_one_hundred_twenty_seven_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`127x + 1, m = 3`: ONLY `3×{1}`** -/
theorem one_hundred_twenty_seven_plus_m3_only_one (C : AxbMCycle 127 1 3) : (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_seven_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1368446334) (Tcert := 26) (by decide) (by decide) C i₀ hmin
    fp_ratio_127 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
      (oddChkP_one_hundred_twenty_seven_m3_range (C.t i₀) (C.ht_odd i₀) hge3 ht_lt)
  have hall := one_valley_propagates_all_one_plus (s := 7) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

private theorem fpChkM_one_hundred_twenty_seven_m3_0 : checkFPMinusTree 3 6988684686772 6988684686773 73547804 10 1 895 = true := rfl
private theorem fpChkM_one_hundred_twenty_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 895) :
    fpGapOkMinus 3 6988684686772 6988684686773 73547804 k := by
  exact checkFPMinusTree_mem_local 10 1 895 k (by decide) fpChkM_one_hundred_twenty_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_twenty_seven_m3_0 : checkOddTreeFuel 127 false false 3 21 8 1 235 = true := rfl
private theorem oddChkM_one_hundred_twenty_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 471) :
    syrFuelUnif 127 false x 21 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 8 1 235 x (by decide) oddChkM_one_hundred_twenty_seven_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`127x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_twenty_seven_minus_m3_empty (C : AxbMCycle 127 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_seven_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 73547804) (Tcert := 471) (by decide) (by decide) C i₀ hmin
    fp_ratio_127 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_twenty_seven_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_twenty_nine_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 129 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 5 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log129_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 129) (m := 1) (Dnum := 101) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4859812404361672114868087750268372740206626735 4859812404361672114868087750268372740206626748 (2 ^ 64 - 1) 5
      [(124, 102891577606405105333, 14675259246063867800, 74446122214500917845, 10618129965323275003, 491, 484),
       (14, 631, 90, 624, 89, 40, 55),
       (6, 7, 1, 316, 45, 18, 19)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log129_45 hD_bound
    [(124, 102891577606405105333, 14675259246063867800, 74446122214500917845, 10618129965323275003, 491, 484),
       (14, 631, 90, 624, 89, 40, 55),
       (6, 7, 1, 316, 45, 18, 19)] (2 ^ 64 - 1) 5 hchk (by omega)

private theorem fpChkP_one_hundred_twenty_nine_m1_0 : checkFPPlusTree 1 7011227255423 7011227255424 943863722880 3 1 5 = true := rfl
private theorem fpChkP_one_hundred_twenty_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkPlus 1 7011227255423 7011227255424 943863722880 k := by
  exact checkFPPlusTree_mem_local 3 1 5 k (by decide) fpChkP_one_hundred_twenty_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`129x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_twenty_nine_plus_m1_empty (C : AxbMCycle 129 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_nine_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 943863722880) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_129 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_twenty_nine_m1_0 : checkFPMinusTree 1 7011227255423 7011227255424 11227255423 3 1 5 = true := rfl
private theorem fpChkM_one_hundred_twenty_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 5) :
    fpGapOkMinus 1 7011227255423 7011227255424 11227255423 k := by
  exact checkFPMinusTree_mem_local 3 1 5 k (by decide) fpChkM_one_hundred_twenty_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`129x - 1, m = 1`: ONLY `1×{1}`** -/
theorem one_hundred_twenty_nine_minus_m1_only_one (C : AxbMCycle 129 (-1) 1) : ∀ i, C.t i = 1 := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_nine_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 11227255423) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_129 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
  intro i
  have hi : i = i₀ := Subsingleton.elim i i₀
  rw [hi, h1]

private theorem one_hundred_twenty_nine_m2_D :
    ∑ j ∈ Finset.range 2, (((4859812404361672114868087750268372740206626748 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((802 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_twenty_nine_m2 :
    checkFareyChain 2 802 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4859812404361672114868087750268372740206626735 4859812404361672114868087750268372740206626748 (2 ^ 64 - 1) 96
      [(969, 102891577606405105333, 14675259246063867800, 74446122214500917845, 10618129965323275003, 483, 476),
       (113, 7495, 1069, 624, 89, 56, 47),
       (97, 631, 90, 624, 89, 33, 47)] = true := rfl

private theorem one_hundred_twenty_nine_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 129 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 96 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log129_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_twenty_nine_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 129) (m := 2) (Dnum := 802) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log129_45 hD_bound
    [(969, 102891577606405105333, 14675259246063867800, 74446122214500917845, 10618129965323275003, 483, 476),
       (113, 7495, 1069, 624, 89, 56, 47),
       (97, 631, 90, 624, 89, 33, 47)] (2 ^ 64 - 1) 96 fareyChk_one_hundred_twenty_nine_m2 (by omega)

private theorem fpChkP_one_hundred_twenty_nine_m2_0 : checkFPPlusTree 2 7011227255423 7011227255424 774267264 7 1 96 = true := rfl
private theorem fpChkP_one_hundred_twenty_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 96) :
    fpGapOkPlus 2 7011227255423 7011227255424 774267264 k := by
  exact checkFPPlusTree_mem_local 7 1 96 k (by decide) fpChkP_one_hundred_twenty_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_twenty_nine_m2_0 : checkOddTreeFuel 129 true true 2 11 4 1 15 = true := rfl
private theorem oddChkP_one_hundred_twenty_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 30) :
    syrFuelUnif 129 true x 11 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 15 x (by decide) oddChkP_one_hundred_twenty_nine_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`129x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_twenty_nine_plus_m2_empty (C : AxbMCycle 129 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_nine_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 774267264) (Tcert := 30) (by decide) (by decide) C i₀ hmin
    fp_ratio_129 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_twenty_nine_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_twenty_nine_m2_0 : checkFPMinusTree 2 7011227255423 7011227255424 10452988070 7 1 96 = true := rfl
private theorem fpChkM_one_hundred_twenty_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 96) :
    fpGapOkMinus 2 7011227255423 7011227255424 10452988070 k := by
  exact checkFPMinusTree_mem_local 7 1 96 k (by decide) fpChkM_one_hundred_twenty_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`129x - 1, m = 2`: ONLY `2×{1}`** -/
theorem one_hundred_twenty_nine_minus_m2_only_one (C : AxbMCycle 129 (-1) 2) : (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_nine_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 10452988070) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_129 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
  have hall := one_valley_propagates_all_one_minus (s := 7) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

private theorem one_hundred_twenty_nine_m3_D :
    ∑ j ∈ Finset.range 3, (((4859812404361672114868087750268372740206626748 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5717 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_twenty_nine_m3 :
    checkFareyChain 3 5717 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4859812404361672114868087750268372740206626735 4859812404361672114868087750268372740206626748 (2 ^ 64 - 1) 571
      [(6775, 102891577606405105333, 14675259246063867800, 74446122214500917845, 10618129965323275003, 474, 467),
       (1344, 18110, 2583, 45587, 6502, 94, 63),
       (815, 8743, 1247, 9367, 1336, 57, 57),
       (687, 7495, 1069, 624, 89, 48, 39),
       (572, 4375, 624, 624, 89, 39, 40)] = true := rfl

private theorem one_hundred_twenty_nine_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 129 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 571 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log129_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_twenty_nine_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 129) (m := 3) (Dnum := 5717) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log129_45 hD_bound
    [(6775, 102891577606405105333, 14675259246063867800, 74446122214500917845, 10618129965323275003, 474, 467),
       (1344, 18110, 2583, 45587, 6502, 94, 63),
       (815, 8743, 1247, 9367, 1336, 57, 57),
       (687, 7495, 1069, 624, 89, 48, 39),
       (572, 4375, 624, 624, 89, 39, 40)] (2 ^ 64 - 1) 571 fareyChk_one_hundred_twenty_nine_m3 (by omega)

private theorem fpChkP_one_hundred_twenty_nine_m3_0 : checkFPPlusTree 3 7011227255423 7011227255424 774267264 10 1 571 = true := rfl
private theorem fpChkP_one_hundred_twenty_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 571) :
    fpGapOkPlus 3 7011227255423 7011227255424 774267264 k := by
  exact checkFPPlusTree_mem_local 10 1 571 k (by decide) fpChkP_one_hundred_twenty_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_twenty_nine_m3_0 : checkOddTreeFuel 129 true true 3 13 5 1 22 = true := rfl
private theorem oddChkP_one_hundred_twenty_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 45) :
    syrFuelUnif 129 true x 13 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 22 x (by decide) oddChkP_one_hundred_twenty_nine_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`129x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_twenty_nine_plus_m3_empty (C : AxbMCycle 129 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_nine_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_twenty_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 774267264) (Tcert := 45) (by decide) (by decide) C i₀ hmin
    fp_ratio_129 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_twenty_nine_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_twenty_nine_m3_0 : checkFPMinusTree 3 7011227255423 7011227255424 6581651305 10 1 571 = true := rfl
private theorem fpChkM_one_hundred_twenty_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 571) :
    fpGapOkMinus 3 7011227255423 7011227255424 6581651305 k := by
  exact checkFPMinusTree_mem_local 10 1 571 k (by decide) fpChkM_one_hundred_twenty_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_twenty_nine_m3_0 : checkOddTreeFuel 129 false true 3 4 1 3 2 = true := rfl
private theorem oddChkM_one_hundred_twenty_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 3 ≤ x) (hhi : x < 6) :
    syrFuelUnif 129 false x 4 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 1 3 2 x (by decide) oddChkM_one_hundred_twenty_nine_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`129x - 1, m = 3`: ONLY `3×{1}`** -/
theorem one_hundred_twenty_nine_minus_m3_only_one (C : AxbMCycle 129 (-1) 3) : (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_twenty_nine_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_twenty_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 6581651305) (Tcert := 6) (by decide) (by decide) C i₀ hmin
    fp_ratio_129 hgap_k (by unfold FP_SCALE; decide)
  have h1 : C.t i₀ = 1 := by
    by_contra hne
    have hge3 : 3 ≤ C.t i₀ := by have := C.ht_pos i₀; have := C.ht_odd i₀; omega
    have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
    exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
      (oddChkM_one_hundred_twenty_nine_m3_range (C.t i₀) (C.ht_odd i₀) hndvd hge3 ht_lt)
  have hall := one_valley_propagates_all_one_minus (s := 7) (by decide) C h1
  exact ⟨hall, not_isPrimitive_of_all_one (by decide) C hall⟩

private theorem one_hundred_thirty_one_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 131 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log131_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 131) (m := 1) (Dnum := 101) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4875197323201151544149424011169525893107909995 4875197323201151544149424011169525893107910011 (2 ^ 64 - 1) 3
      [(126, 111756132068989682061, 15889294877410427500, 120635436969910658341, 17151739194918421959, 486, 496),
       (11, 211, 30, 837, 119, 43, 38),
       (4, 7, 1, 106, 15, 14, 15)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log131_45 hD_bound
    [(126, 111756132068989682061, 15889294877410427500, 120635436969910658341, 17151739194918421959, 486, 496),
       (11, 211, 30, 837, 119, 43, 38),
       (4, 7, 1, 106, 15, 14, 15)] (2 ^ 64 - 1) 3 hchk (by omega)

private theorem fpChkP_one_hundred_thirty_one_m1_0 : checkFPPlusTree 1 7033423001537 7033423001538 899730995386 2 1 3 = true := rfl
private theorem fpChkP_one_hundred_thirty_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkPlus 1 7033423001537 7033423001538 899730995386 k := by
  exact checkFPPlusTree_mem_local 2 1 3 k (by decide) fpChkP_one_hundred_thirty_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`131x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_thirty_one_plus_m1_empty (C : AxbMCycle 131 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_one_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 899730995386) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_131 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_thirty_one_m1_0 : checkFPMinusTree 1 7033423001537 7033423001538 33423001537 2 1 3 = true := rfl
private theorem fpChkM_one_hundred_thirty_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkMinus 1 7033423001537 7033423001538 33423001537 k := by
  exact checkFPMinusTree_mem_local 2 1 3 k (by decide) fpChkM_one_hundred_thirty_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`131x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_thirty_one_minus_m1_empty (C : AxbMCycle 131 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_one_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 33423001537) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_131 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_thirty_one_m2_D :
    ∑ j ∈ Finset.range 2, (((4875197323201151544149424011169525893107910011 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((804 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_thirty_one_m2 :
    checkFareyChain 2 804 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4875197323201151544149424011169525893107909995 4875197323201151544149424011169525893107910011 (2 ^ 64 - 1) 72
      [(981, 111756132068989682061, 15889294877410427500, 120635436969910658341, 17151739194918421959, 479, 488),
       (125, 5261, 748, 2525, 359, 62, 52),
       (73, 211, 30, 837, 119, 36, 31)] = true := rfl

private theorem one_hundred_thirty_one_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 131 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 72 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log131_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_thirty_one_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 131) (m := 2) (Dnum := 804) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log131_45 hD_bound
    [(981, 111756132068989682061, 15889294877410427500, 120635436969910658341, 17151739194918421959, 479, 488),
       (125, 5261, 748, 2525, 359, 62, 52),
       (73, 211, 30, 837, 119, 36, 31)] (2 ^ 64 - 1) 72 fareyChk_one_hundred_thirty_one_m2 (by omega)

private theorem fpChkP_one_hundred_thirty_one_m2_0 : checkFPPlusTree 2 7033423001537 7033423001538 28042909258 7 1 72 = true := rfl
private theorem fpChkP_one_hundred_thirty_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 72) :
    fpGapOkPlus 2 7033423001537 7033423001538 28042909258 k := by
  exact checkFPPlusTree_mem_local 7 1 72 k (by decide) fpChkP_one_hundred_thirty_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`131x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_thirty_one_plus_m2_empty (C : AxbMCycle 131 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_one_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 28042909258) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_131 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_thirty_one_m2_0 : checkFPMinusTree 2 7033423001537 7033423001538 2690046110 7 1 72 = true := rfl
private theorem fpChkM_one_hundred_thirty_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 72) :
    fpGapOkMinus 2 7033423001537 7033423001538 2690046110 k := by
  exact checkFPMinusTree_mem_local 7 1 72 k (by decide) fpChkM_one_hundred_thirty_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_thirty_one_m2_0 : checkOddTreeFuel 131 false false 2 9 2 1 4 = true := rfl
private theorem oddChkM_one_hundred_thirty_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 9) :
    syrFuelUnif 131 false x 9 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 2 1 4 x (by decide) oddChkM_one_hundred_thirty_one_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`131x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_thirty_one_minus_m2_empty (C : AxbMCycle 131 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_one_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 2690046110) (Tcert := 9) (by decide) (by decide) C i₀ hmin
    fp_ratio_131 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_thirty_one_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_thirty_one_m3_D :
    ∑ j ∈ Finset.range 3, (((4875197323201151544149424011169525893107910011 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5751 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_thirty_one_m3 :
    checkFareyChain 3 5751 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4875197323201151544149424011169525893107909995 4875197323201151544149424011169525893107910011 (2 ^ 64 - 1) 776
      [(6887, 111756132068989682061, 15889294877410427500, 120635436969910658341, 17151739194918421959, 470, 479),
       (993, 18308, 2603, 31355, 4458, 69, 65),
       (777, 5261, 748, 2525, 359, 54, 44)] = true := rfl

private theorem one_hundred_thirty_one_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 131 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 776 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log131_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_thirty_one_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 131) (m := 3) (Dnum := 5751) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log131_45 hD_bound
    [(6887, 111756132068989682061, 15889294877410427500, 120635436969910658341, 17151739194918421959, 470, 479),
       (993, 18308, 2603, 31355, 4458, 69, 65),
       (777, 5261, 748, 2525, 359, 54, 44)] (2 ^ 64 - 1) 776 fareyChk_one_hundred_thirty_one_m3 (by omega)

private theorem fpChkP_one_hundred_thirty_one_m3_0 : checkFPPlusTree 3 7033423001537 7033423001538 1142447858 10 1 776 = true := rfl
private theorem fpChkP_one_hundred_thirty_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 776) :
    fpGapOkPlus 3 7033423001537 7033423001538 1142447858 k := by
  exact checkFPPlusTree_mem_local 10 1 776 k (by decide) fpChkP_one_hundred_thirty_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_thirty_one_m3_0 : checkOddTreeFuel 131 true false 3 9 4 1 15 = true := rfl
private theorem oddChkP_one_hundred_thirty_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 30) :
    syrFuelUnif 131 true x 9 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 15 x (by decide) oddChkP_one_hundred_thirty_one_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`131x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_thirty_one_plus_m3_empty (C : AxbMCycle 131 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_one_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1142447858) (Tcert := 30) (by decide) (by decide) C i₀ hmin
    fp_ratio_131 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_thirty_one_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_thirty_one_m3_0 : checkFPMinusTree 3 7033423001537 7033423001538 405149676 10 1 776 = true := rfl
private theorem fpChkM_one_hundred_thirty_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 776) :
    fpGapOkMinus 3 7033423001537 7033423001538 405149676 k := by
  exact checkFPMinusTree_mem_local 10 1 776 k (by decide) fpChkM_one_hundred_thirty_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_thirty_one_m3_0 : checkOddTreeFuel 131 false false 3 14 6 1 41 = true := rfl
private theorem oddChkM_one_hundred_thirty_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 83) :
    syrFuelUnif 131 false x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 41 x (by decide) oddChkM_one_hundred_thirty_one_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`131x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_thirty_one_minus_m3_empty (C : AxbMCycle 131 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_one_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 405149676) (Tcert := 83) (by decide) (by decide) C i₀ hmin
    fp_ratio_131 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_thirty_one_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_thirty_three_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 133 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 3 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log133_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 133) (m := 1) (Dnum := 101) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4890349128221753765114380175331033266874463981 4890349128221753765114380175331033266874463996 (2 ^ 64 - 1) 3
      [(123, 64974540746008097946, 9209346520142884859, 72001169944709687441, 10205285274252086633, 482, 486),
       (12, 1150, 163, 127, 18, 44, 36),
       (6, 7, 1, 113, 16, 9, 21),
       (4, 7, 1, 64, 9, 11, 12)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log133_45 hD_bound
    [(123, 64974540746008097946, 9209346520142884859, 72001169944709687441, 10205285274252086633, 482, 486),
       (12, 1150, 163, 127, 18, 44, 36),
       (6, 7, 1, 113, 16, 9, 21),
       (4, 7, 1, 64, 9, 11, 12)] (2 ^ 64 - 1) 3 hchk (by omega)

private theorem fpChkP_one_hundred_thirty_three_m1_0 : checkFPPlusTree 1 7055282435501 7055282435502 834152693494 2 1 3 = true := rfl
private theorem fpChkP_one_hundred_thirty_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkPlus 1 7055282435501 7055282435502 834152693494 k := by
  exact checkFPPlusTree_mem_local 2 1 3 k (by decide) fpChkP_one_hundred_thirty_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`133x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_thirty_three_plus_m1_empty (C : AxbMCycle 133 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_three_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 834152693494) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_133 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_thirty_three_m1_0 : checkFPMinusTree 1 7055282435501 7055282435502 55282435501 2 1 3 = true := rfl
private theorem fpChkM_one_hundred_thirty_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 3) :
    fpGapOkMinus 1 7055282435501 7055282435502 55282435501 k := by
  exact checkFPMinusTree_mem_local 2 1 3 k (by decide) fpChkM_one_hundred_thirty_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`133x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_thirty_three_minus_m1_empty (C : AxbMCycle 133 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_three_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 55282435501) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_133 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_thirty_three_m2_D :
    ∑ j ∈ Finset.range 2, (((4890349128221753765114380175331033266874463996 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((806 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_thirty_three_m2 :
    checkFareyChain 2 806 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4890349128221753765114380175331033266874463981 4890349128221753765114380175331033266874463996 (2 ^ 64 - 1) 60
      [(964, 64974540746008097946, 9209346520142884859, 72001169944709687441, 10205285274252086633, 474, 478),
       (142, 1404, 199, 5743, 814, 47, 70),
       (75, 1150, 163, 127, 18, 37, 29),
       (61, 642, 91, 127, 18, 29, 30)] = true := rfl

private theorem one_hundred_thirty_three_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 133 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 60 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log133_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_thirty_three_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 133) (m := 2) (Dnum := 806) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log133_45 hD_bound
    [(964, 64974540746008097946, 9209346520142884859, 72001169944709687441, 10205285274252086633, 474, 478),
       (142, 1404, 199, 5743, 814, 47, 70),
       (75, 1150, 163, 127, 18, 37, 29),
       (61, 642, 91, 127, 18, 29, 30)] (2 ^ 64 - 1) 60 fareyChk_one_hundred_thirty_three_m2 (by omega)

private theorem fpChkP_one_hundred_thirty_three_m2_0 : checkFPPlusTree 2 7055282435501 7055282435502 4916160964 6 1 60 = true := rfl
private theorem fpChkP_one_hundred_thirty_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 60) :
    fpGapOkPlus 2 7055282435501 7055282435502 4916160964 k := by
  exact checkFPPlusTree_mem_local 6 1 60 k (by decide) fpChkP_one_hundred_thirty_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_thirty_three_m2_0 : checkOddTreeFuel 133 true false 2 6 1 1 2 = true := rfl
private theorem oddChkP_one_hundred_thirty_three_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 5) :
    syrFuelUnif 133 true x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkP_one_hundred_thirty_three_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`133x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_thirty_three_plus_m2_empty (C : AxbMCycle 133 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_three_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 4916160964) (Tcert := 5) (by decide) (by decide) C i₀ hmin
    fp_ratio_133 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_thirty_three_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_thirty_three_m2_0 : checkFPMinusTree 2 7055282435501 7055282435502 40533952555 6 1 60 = true := rfl
private theorem fpChkM_one_hundred_thirty_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 60) :
    fpGapOkMinus 2 7055282435501 7055282435502 40533952555 k := by
  exact checkFPMinusTree_mem_local 6 1 60 k (by decide) fpChkM_one_hundred_thirty_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`133x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_thirty_three_minus_m2_empty (C : AxbMCycle 133 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_three_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 40533952555) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_133 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_thirty_three_m3_D :
    ∑ j ∈ Finset.range 3, (((4890349128221753765114380175331033266874463996 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5784 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_thirty_three_m3 :
    checkFareyChain 3 5784 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4890349128221753765114380175331033266874463981 4890349128221753765114380175331033266874463996 (2 ^ 64 - 1) 896
      [(6782, 64974540746008097946, 9209346520142884859, 72001169944709687441, 10205285274252086633, 465, 469),
       (1009, 58834, 8339, 5743, 814, 69, 61),
       (897, 1404, 199, 5743, 814, 39, 62)] = true := rfl

private theorem one_hundred_thirty_three_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 133 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 896 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log133_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_thirty_three_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 133) (m := 3) (Dnum := 5784) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log133_45 hD_bound
    [(6782, 64974540746008097946, 9209346520142884859, 72001169944709687441, 10205285274252086633, 465, 469),
       (1009, 58834, 8339, 5743, 814, 69, 61),
       (897, 1404, 199, 5743, 814, 39, 62)] (2 ^ 64 - 1) 896 fareyChk_one_hundred_thirty_three_m3 (by omega)

private theorem fpChkP_one_hundred_thirty_three_m3_0 : checkFPPlusTree 3 7055282435501 7055282435502 97501372 10 1 896 = true := rfl
private theorem fpChkP_one_hundred_thirty_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 896) :
    fpGapOkPlus 3 7055282435501 7055282435502 97501372 k := by
  exact checkFPPlusTree_mem_local 10 1 896 k (by decide) fpChkP_one_hundred_thirty_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_thirty_three_m3_0 : checkOddTreeFuel 133 true false 3 16 8 1 169 = true := rfl
private theorem oddChkP_one_hundred_thirty_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 339) :
    syrFuelUnif 133 true x 16 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 8 1 169 x (by decide) oddChkP_one_hundred_thirty_three_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`133x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_thirty_three_plus_m3_empty (C : AxbMCycle 133 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_three_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 97501372) (Tcert := 339) (by decide) (by decide) C i₀ hmin
    fp_ratio_133 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_thirty_three_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_thirty_three_m3_0 : checkFPMinusTree 3 7055282435501 7055282435502 1204664699 10 1 896 = true := rfl
private theorem fpChkM_one_hundred_thirty_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 896) :
    fpGapOkMinus 3 7055282435501 7055282435502 1204664699 k := by
  exact checkFPMinusTree_mem_local 10 1 896 k (by decide) fpChkM_one_hundred_thirty_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_thirty_three_m3_0 : checkOddTreeFuel 133 false false 3 12 4 1 14 = true := rfl
private theorem oddChkM_one_hundred_thirty_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 28) :
    syrFuelUnif 133 false x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 14 x (by decide) oddChkM_one_hundred_thirty_three_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`133x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_thirty_three_minus_m3_empty (C : AxbMCycle 133 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_three_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 1204664699) (Tcert := 28) (by decide) (by decide) C i₀ hmin
    fp_ratio_133 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_thirty_three_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_thirty_five_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 135 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log135_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 135) (m := 1) (Dnum := 101) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4905274778438429448786495043993764753468073019 4905274778438429448786495043993764753468073031 (2 ^ 64 - 1) 2
      [(124, 127121240314090283821, 17963056769073702574, 68751510705040462874, 9715034928095589175, 490, 485),
       (11, 2491, 352, 92, 13, 41, 42),
       (5, 7, 1, 78, 11, 8, 18),
       (3, 7, 1, 29, 4, 11, 8)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log135_45 hD_bound
    [(124, 127121240314090283821, 17963056769073702574, 68751510705040462874, 9715034928095589175, 490, 485),
       (11, 2491, 352, 92, 13, 41, 42),
       (5, 7, 1, 78, 11, 8, 18),
       (3, 7, 1, 29, 4, 11, 8)] (2 ^ 64 - 1) 2 hchk (by omega)

private theorem fpChkP_one_hundred_thirty_five_m1_0 : checkFPPlusTree 1 7076815597050 7076815597051 846368805898 1 1 2 = true := rfl
private theorem fpChkP_one_hundred_thirty_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 7076815597050 7076815597051 846368805898 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_one_hundred_thirty_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`135x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_thirty_five_plus_m1_empty (C : AxbMCycle 135 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_five_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 846368805898) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_135 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_thirty_five_m1_0 : checkFPMinusTree 1 7076815597050 7076815597051 76815597050 1 1 2 = true := rfl
private theorem fpChkM_one_hundred_thirty_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 7076815597050 7076815597051 76815597050 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_one_hundred_thirty_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`135x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_thirty_five_minus_m1_empty (C : AxbMCycle 135 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_five_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 76815597050) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_135 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_thirty_five_m2_D :
    ∑ j ∈ Finset.range 2, (((4905274778438429448786495043993764753468073031 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((808 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_thirty_five_m2 :
    checkFareyChain 2 808 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4905274778438429448786495043993764753468073019 4905274778438429448786495043993764753468073031 (2 ^ 64 - 1) 70
      [(974, 127121240314090283821, 17963056769073702574, 68751510705040462874, 9715034928095589175, 482, 477),
       (152, 4975, 703, 5067, 716, 54, 75),
       (71, 2491, 352, 92, 13, 35, 35)] = true := rfl

private theorem one_hundred_thirty_five_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 135 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 70 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log135_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_thirty_five_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 135) (m := 2) (Dnum := 808) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log135_45 hD_bound
    [(974, 127121240314090283821, 17963056769073702574, 68751510705040462874, 9715034928095589175, 482, 477),
       (152, 4975, 703, 5067, 716, 54, 75),
       (71, 2491, 352, 92, 13, 35, 35)] (2 ^ 64 - 1) 70 fareyChk_one_hundred_thirty_five_m2 (by omega)

private theorem fpChkP_one_hundred_thirty_five_m2_0 : checkFPPlusTree 2 7076815597050 7076815597051 1397238337 7 1 70 = true := rfl
private theorem fpChkP_one_hundred_thirty_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 70) :
    fpGapOkPlus 2 7076815597050 7076815597051 1397238337 k := by
  exact checkFPPlusTree_mem_local 7 1 70 k (by decide) fpChkP_one_hundred_thirty_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_thirty_five_m2_0 : checkOddTreeFuel 135 true true 2 6 3 1 8 = true := rfl
private theorem oddChkP_one_hundred_thirty_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 16) :
    syrFuelUnif 135 true x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 8 x (by decide) oddChkP_one_hundred_thirty_five_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`135x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_thirty_five_plus_m2_empty (C : AxbMCycle 135 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_five_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1397238337) (Tcert := 16) (by decide) (by decide) C i₀ hmin
    fp_ratio_135 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_thirty_five_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_thirty_five_m2_0 : checkFPMinusTree 2 7076815597050 7076815597051 69829405300 7 1 70 = true := rfl
private theorem fpChkM_one_hundred_thirty_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 70) :
    fpGapOkMinus 2 7076815597050 7076815597051 69829405300 k := by
  exact checkFPMinusTree_mem_local 7 1 70 k (by decide) fpChkM_one_hundred_thirty_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`135x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_thirty_five_minus_m2_empty (C : AxbMCycle 135 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_five_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 69829405300) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_135 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_thirty_five_m3_D :
    ∑ j ∈ Finset.range 3, (((4905274778438429448786495043993764753468073031 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5816 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_thirty_five_m3 :
    checkFareyChain 3 5816 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4905274778438429448786495043993764753468073019 4905274778438429448786495043993764753468073031 (2 ^ 64 - 1) 974
      [(6878, 127121240314090283821, 17963056769073702574, 68751510705040462874, 9715034928095589175, 473, 468),
       (975, 106315, 15023, 5067, 716, 67, 67)] = true := rfl

private theorem one_hundred_thirty_five_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 135 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 974 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log135_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_thirty_five_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 135) (m := 3) (Dnum := 5816) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log135_45 hD_bound
    [(6878, 127121240314090283821, 17963056769073702574, 68751510705040462874, 9715034928095589175, 473, 468),
       (975, 106315, 15023, 5067, 716, 67, 67)] (2 ^ 64 - 1) 974 fareyChk_one_hundred_thirty_five_m3 (by omega)

private theorem fpChkP_one_hundred_thirty_five_m3_0 : checkFPPlusTree 3 7076815597050 7076815597051 32511484 10 1 974 = true := rfl
private theorem fpChkP_one_hundred_thirty_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 974) :
    fpGapOkPlus 3 7076815597050 7076815597051 32511484 k := by
  exact checkFPPlusTree_mem_local 10 1 974 k (by decide) fpChkP_one_hundred_thirty_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_thirty_five_m3_0 : checkOddTreeFuel 135 true true 3 15 9 1 500 = true := rfl
private theorem oddChkP_one_hundred_thirty_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 1001) :
    syrFuelUnif 135 true x 15 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 9 1 500 x (by decide) oddChkP_one_hundred_thirty_five_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`135x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_thirty_five_plus_m3_empty (C : AxbMCycle 135 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_five_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 32511484) (Tcert := 1001) (by decide) (by decide) C i₀ hmin
    fp_ratio_135 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_thirty_five_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_thirty_five_m3_0 : checkFPMinusTree 3 7076815597050 7076815597051 1364726150 10 1 974 = true := rfl
private theorem fpChkM_one_hundred_thirty_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 974) :
    fpGapOkMinus 3 7076815597050 7076815597051 1364726150 k := by
  exact checkFPMinusTree_mem_local 10 1 974 k (by decide) fpChkM_one_hundred_thirty_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_thirty_five_m3_0 : checkOddTreeFuel 135 false true 3 9 4 1 12 = true := rfl
private theorem oddChkM_one_hundred_thirty_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 24) :
    syrFuelUnif 135 false x 9 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 12 x (by decide) oddChkM_one_hundred_thirty_five_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`135x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_thirty_five_minus_m3_empty (C : AxbMCycle 135 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_five_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 1364726150) (Tcert := 24) (by decide) (by decide) C i₀ hmin
    fp_ratio_135 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_thirty_five_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem one_hundred_thirty_seven_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 137 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log137_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 137) (m := 1) (Dnum := 101) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4919980925828124915315190127979865390563135169 4919980925828124915315190127979865390563135179 (2 ^ 64 - 1) 2
      [(123, 171657811033723521443, 24183859558172997033, 14954405937560201302, 2106838312757083255, 486, 477),
       (15, 653, 92, 362, 51, 36, 55),
       (7, 78, 11, 71, 10, 20, 27),
       (5, 7, 1, 57, 8, 7, 15),
       (3, 7, 1, 29, 4, 10, 9)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log137_45 hD_bound
    [(123, 171657811033723521443, 24183859558172997033, 14954405937560201302, 2106838312757083255, 486, 477),
       (15, 653, 92, 362, 51, 36, 55),
       (7, 78, 11, 71, 10, 20, 27),
       (5, 7, 1, 57, 8, 7, 15),
       (3, 7, 1, 29, 4, 10, 9)] (2 ^ 64 - 1) 2 hchk (by omega)

private theorem fpChkP_one_hundred_thirty_seven_m1_0 : checkFPPlusTree 1 7098032082960 7098032082961 803935834078 1 1 2 = true := rfl
private theorem fpChkP_one_hundred_thirty_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 7098032082960 7098032082961 803935834078 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_one_hundred_thirty_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`137x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_thirty_seven_plus_m1_empty (C : AxbMCycle 137 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_seven_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 803935834078) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_137 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_thirty_seven_m1_0 : checkFPMinusTree 1 7098032082960 7098032082961 98032082960 1 1 2 = true := rfl
private theorem fpChkM_one_hundred_thirty_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 7098032082960 7098032082961 98032082960 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_one_hundred_thirty_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`137x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_thirty_seven_minus_m1_empty (C : AxbMCycle 137 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_seven_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 98032082960) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_137 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_thirty_seven_m2_D :
    ∑ j ∈ Finset.range 2, (((4919980925828124915315190127979865390563135179 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((810 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_thirty_seven_m2 :
    checkFareyChain 2 810 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4919980925828124915315190127979865390563135169 4919980925828124915315190127979865390563135179 (2 ^ 64 - 1) 98
      [(968, 171657811033723521443, 24183859558172997033, 14954405937560201302, 2106838312757083255, 478, 469),
       (99, 9703, 1367, 362, 51, 48, 48)] = true := rfl

private theorem one_hundred_thirty_seven_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 137 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 98 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log137_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_thirty_seven_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 137) (m := 2) (Dnum := 810) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log137_45 hD_bound
    [(968, 171657811033723521443, 24183859558172997033, 14954405937560201302, 2106838312757083255, 478, 469),
       (99, 9703, 1367, 362, 51, 48, 48)] (2 ^ 64 - 1) 98 fareyChk_one_hundred_thirty_seven_m2 (by omega)

private theorem fpChkP_one_hundred_thirty_seven_m2_0 : checkFPPlusTree 2 7098032082960 7098032082961 363768989 7 1 98 = true := rfl
private theorem fpChkP_one_hundred_thirty_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 98) :
    fpGapOkPlus 2 7098032082960 7098032082961 363768989 k := by
  exact checkFPPlusTree_mem_local 7 1 98 k (by decide) fpChkP_one_hundred_thirty_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_thirty_seven_m2_0 : checkOddTreeFuel 137 true false 2 8 5 1 29 = true := rfl
private theorem oddChkP_one_hundred_thirty_seven_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 59) :
    syrFuelUnif 137 true x 8 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 29 x (by decide) oddChkP_one_hundred_thirty_seven_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`137x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_thirty_seven_plus_m2_empty (C : AxbMCycle 137 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_seven_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 363768989) (Tcert := 59) (by decide) (by decide) C i₀ hmin
    fp_ratio_137 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_thirty_seven_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_thirty_seven_m2_0 : checkFPMinusTree 2 7098032082960 7098032082961 18951632320 7 1 98 = true := rfl
private theorem fpChkM_one_hundred_thirty_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 98) :
    fpGapOkMinus 2 7098032082960 7098032082961 18951632320 k := by
  exact checkFPMinusTree_mem_local 7 1 98 k (by decide) fpChkM_one_hundred_thirty_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_thirty_seven_m2_0 : checkOddTreeFuel 137 false false 2 3 0 1 1 = true := rfl
private theorem oddChkM_one_hundred_thirty_seven_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 137 false x 3 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_one_hundred_thirty_seven_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`137x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_thirty_seven_minus_m2_empty (C : AxbMCycle 137 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_seven_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 18951632320) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_137 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_thirty_seven_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_thirty_seven_m3_D :
    ∑ j ∈ Finset.range 3, (((4919980925828124915315190127979865390563135179 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5849 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_thirty_seven_m3 :
    checkFareyChain 3 5849 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4919980925828124915315190127979865390563135169 4919980925828124915315190127979865390563135179 (2 ^ 64 - 1) 593
      [(6858, 171657811033723521443, 24183859558172997033, 14954405937560201302, 2106838312757083255, 469, 460),
       (1069, 19477, 2744, 39316, 5539, 73, 65),
       (594, 9703, 1367, 362, 51, 40, 40)] = true := rfl

private theorem one_hundred_thirty_seven_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 137 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 593 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log137_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_thirty_seven_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 137) (m := 3) (Dnum := 5849) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log137_45 hD_bound
    [(6858, 171657811033723521443, 24183859558172997033, 14954405937560201302, 2106838312757083255, 469, 460),
       (1069, 19477, 2744, 39316, 5539, 73, 65),
       (594, 9703, 1367, 362, 51, 40, 40)] (2 ^ 64 - 1) 593 fareyChk_one_hundred_thirty_seven_m3 (by omega)

private theorem fpChkP_one_hundred_thirty_seven_m3_0 : checkFPPlusTree 3 7098032082960 7098032082961 363768989 10 1 593 = true := rfl
private theorem fpChkP_one_hundred_thirty_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 593) :
    fpGapOkPlus 3 7098032082960 7098032082961 363768989 k := by
  exact checkFPPlusTree_mem_local 10 1 593 k (by decide) fpChkP_one_hundred_thirty_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_thirty_seven_m3_0 : checkOddTreeFuel 137 true false 3 11 6 1 44 = true := rfl
private theorem oddChkP_one_hundred_thirty_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 89) :
    syrFuelUnif 137 true x 11 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 44 x (by decide) oddChkP_one_hundred_thirty_seven_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`137x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_thirty_seven_plus_m3_empty (C : AxbMCycle 137 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_seven_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 363768989) (Tcert := 89) (by decide) (by decide) C i₀ hmin
    fp_ratio_137 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_thirty_seven_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_thirty_seven_m3_0 : checkFPMinusTree 3 7098032082960 7098032082961 15677710960 10 1 593 = true := rfl
private theorem fpChkM_one_hundred_thirty_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 593) :
    fpGapOkMinus 3 7098032082960 7098032082961 15677710960 k := by
  exact checkFPMinusTree_mem_local 10 1 593 k (by decide) fpChkM_one_hundred_thirty_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_thirty_seven_m3_0 : checkOddTreeFuel 137 false false 3 5 0 1 1 = true := rfl
private theorem oddChkM_one_hundred_thirty_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 137 false x 5 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_one_hundred_thirty_seven_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`137x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_thirty_seven_minus_m3_empty (C : AxbMCycle 137 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_seven_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 15677710960) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_137 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_thirty_seven_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_thirty_nine_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 139 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log139_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 139) (m := 1) (Dnum := 101) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4934473933130691757188784918875543782442596651 4934473933130691757188784918875543782442596667 (2 ^ 64 - 1) 2
      [(123, 317072660090306566, 44539301119541849, 178922699613288332641, 25133330615537391988, 454, 484),
       (11, 719, 101, 299, 42, 40, 42),
       (6, 64, 9, 57, 8, 20, 22),
       (4, 7, 1, 43, 6, 7, 13),
       (3, 7, 1, 22, 3, 9, 7)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log139_45 hD_bound
    [(123, 317072660090306566, 44539301119541849, 178922699613288332641, 25133330615537391988, 454, 484),
       (11, 719, 101, 299, 42, 40, 42),
       (6, 64, 9, 57, 8, 20, 22),
       (4, 7, 1, 43, 6, 7, 13),
       (3, 7, 1, 22, 3, 9, 7)] (2 ^ 64 - 1) 2 hchk (by omega)

private theorem fpChkP_one_hundred_thirty_nine_m1_0 : checkFPPlusTree 1 7118941072723 7118941072724 762117854552 1 1 2 = true := rfl
private theorem fpChkP_one_hundred_thirty_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 7118941072723 7118941072724 762117854552 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_one_hundred_thirty_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`139x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_thirty_nine_plus_m1_empty (C : AxbMCycle 139 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_nine_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 762117854552) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_139 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_thirty_nine_m1_0 : checkFPMinusTree 1 7118941072723 7118941072724 118941072723 1 1 2 = true := rfl
private theorem fpChkM_one_hundred_thirty_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 7118941072723 7118941072724 118941072723 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_one_hundred_thirty_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`139x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_thirty_nine_minus_m1_empty (C : AxbMCycle 139 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_nine_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 118941072723) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_139 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_thirty_nine_m2_D :
    ∑ j ∈ Finset.range 2, (((4934473933130691757188784918875543782442596667 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((812 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_thirty_nine_m2 :
    checkFareyChain 2 812 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4934473933130691757188784918875543782442596651 4934473933130691757188784918875543782442596667 (2 ^ 64 - 1) 71
      [(967, 317072660090306566, 44539301119541849, 178922699613288332641, 25133330615537391988, 446, 476),
       (114, 6165, 866, 1616, 227, 52, 56),
       (72, 719, 101, 299, 42, 34, 35)] = true := rfl

private theorem one_hundred_thirty_nine_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 139 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 71 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log139_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_thirty_nine_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 139) (m := 2) (Dnum := 812) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log139_45 hD_bound
    [(967, 317072660090306566, 44539301119541849, 178922699613288332641, 25133330615537391988, 446, 476),
       (114, 6165, 866, 1616, 227, 52, 56),
       (72, 719, 101, 299, 42, 34, 35)] (2 ^ 64 - 1) 71 fareyChk_one_hundred_thirty_nine_m2 (by omega)

private theorem fpChkP_one_hundred_thirty_nine_m2_0 : checkFPPlusTree 2 7118941072723 7118941072724 4474945592 7 1 71 = true := rfl
private theorem fpChkP_one_hundred_thirty_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 71) :
    fpGapOkPlus 2 7118941072723 7118941072724 4474945592 k := by
  exact checkFPPlusTree_mem_local 7 1 71 k (by decide) fpChkP_one_hundred_thirty_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_thirty_nine_m2_0 : checkOddTreeFuel 139 true false 2 6 1 1 2 = true := rfl
private theorem oddChkP_one_hundred_thirty_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 5) :
    syrFuelUnif 139 true x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkP_one_hundred_thirty_nine_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`139x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_thirty_nine_plus_m2_empty (C : AxbMCycle 139 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_nine_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 4474945592) (Tcert := 5) (by decide) (by decide) C i₀ hmin
    fp_ratio_139 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_thirty_nine_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_thirty_nine_m2_0 : checkFPMinusTree 2 7118941072723 7118941072724 17523290657 7 1 71 = true := rfl
private theorem fpChkM_one_hundred_thirty_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 71) :
    fpGapOkMinus 2 7118941072723 7118941072724 17523290657 k := by
  exact checkFPMinusTree_mem_local 7 1 71 k (by decide) fpChkM_one_hundred_thirty_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_thirty_nine_m2_0 : checkOddTreeFuel 139 false false 2 7 0 1 1 = true := rfl
private theorem oddChkM_one_hundred_thirty_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 139 false x 7 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_one_hundred_thirty_nine_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`139x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_thirty_nine_minus_m2_empty (C : AxbMCycle 139 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_nine_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 17523290657) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_139 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_thirty_nine_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_thirty_nine_m3_D :
    ∑ j ∈ Finset.range 3, (((4934473933130691757188784918875543782442596667 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5880 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_thirty_nine_m3 :
    checkFareyChain 3 5880 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4934473933130691757188784918875543782442596651 4934473933130691757188784918875543782442596667 (2 ^ 64 - 1) 705
      [(6865, 317072660090306566, 44539301119541849, 178922699613288332641, 25133330615537391988, 437, 467),
       (1059, 36570, 5137, 19093, 2682, 65, 72),
       (706, 6165, 866, 1616, 227, 44, 48)] = true := rfl

private theorem one_hundred_thirty_nine_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 139 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 705 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log139_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_thirty_nine_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 139) (m := 3) (Dnum := 5880) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log139_45 hD_bound
    [(6865, 317072660090306566, 44539301119541849, 178922699613288332641, 25133330615537391988, 437, 467),
       (1059, 36570, 5137, 19093, 2682, 65, 72),
       (706, 6165, 866, 1616, 227, 44, 48)] (2 ^ 64 - 1) 705 fareyChk_one_hundred_thirty_nine_m3 (by omega)

private theorem fpChkP_one_hundred_thirty_nine_m3_0 : checkFPPlusTree 3 7118941072723 7118941072724 376491652 10 1 705 = true := rfl
private theorem fpChkP_one_hundred_thirty_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 705) :
    fpGapOkPlus 3 7118941072723 7118941072724 376491652 k := by
  exact checkFPPlusTree_mem_local 10 1 705 k (by decide) fpChkP_one_hundred_thirty_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_thirty_nine_m3_0 : checkOddTreeFuel 139 true false 3 14 6 1 42 = true := rfl
private theorem oddChkP_one_hundred_thirty_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 84) :
    syrFuelUnif 139 true x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 6 1 42 x (by decide) oddChkP_one_hundred_thirty_nine_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`139x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_thirty_nine_plus_m3_empty (C : AxbMCycle 139 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_nine_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_thirty_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 376491652) (Tcert := 84) (by decide) (by decide) C i₀ hmin
    fp_ratio_139 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_thirty_nine_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_thirty_nine_m3_0 : checkFPMinusTree 3 7118941072723 7118941072724 3345469997 10 1 705 = true := rfl
private theorem fpChkM_one_hundred_thirty_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 705) :
    fpGapOkMinus 3 7118941072723 7118941072724 3345469997 k := by
  exact checkFPMinusTree_mem_local 10 1 705 k (by decide) fpChkM_one_hundred_thirty_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_thirty_nine_m3_0 : checkOddTreeFuel 139 false false 3 8 3 1 5 = true := rfl
private theorem oddChkM_one_hundred_thirty_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 10) :
    syrFuelUnif 139 false x 8 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 5 x (by decide) oddChkM_one_hundred_thirty_nine_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`139x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_thirty_nine_minus_m3_empty (C : AxbMCycle 139 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_thirty_nine_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_thirty_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 3345469997) (Tcert := 10) (by decide) (by decide) C i₀ hmin
    fp_ratio_139 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_thirty_nine_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_forty_one_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 141 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log141_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 141) (m := 1) (Dnum := 101) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4948759890378168278216195906694699413543541055 4948759890378168278216195906694699413543541064 (2 ^ 64 - 1) 2
      [(125, 70528520909131273559, 9878564832429510563, 63387499968512343768, 8878358994814848337, 494, 479),
       (13, 307, 43, 664, 93, 51, 36),
       (7, 57, 8, 50, 7, 16, 24),
       (5, 7, 1, 43, 6, 5, 15),
       (3, 7, 1, 29, 4, 8, 10)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log141_45 hD_bound
    [(125, 70528520909131273559, 9878564832429510563, 63387499968512343768, 8878358994814848337, 494, 479),
       (13, 307, 43, 664, 93, 51, 36),
       (7, 57, 8, 50, 7, 16, 24),
       (5, 7, 1, 43, 6, 5, 15),
       (3, 7, 1, 29, 4, 8, 10)] (2 ^ 64 - 1) 2 hchk (by omega)

private theorem fpChkP_one_hundred_forty_one_m1_0 : checkFPPlusTree 1 7139551352398 7139551352399 720897295202 1 1 2 = true := rfl
private theorem fpChkP_one_hundred_forty_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 7139551352398 7139551352399 720897295202 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_one_hundred_forty_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`141x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_forty_one_plus_m1_empty (C : AxbMCycle 141 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_one_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 720897295202) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_141 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_forty_one_m1_0 : checkFPMinusTree 1 7139551352398 7139551352399 139551352398 1 1 2 = true := rfl
private theorem fpChkM_one_hundred_forty_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 7139551352398 7139551352399 139551352398 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_one_hundred_forty_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`141x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_forty_one_minus_m1_empty (C : AxbMCycle 141 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_one_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 139551352398) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_141 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_forty_one_m2_D :
    ∑ j ∈ Finset.range 2, (((4948759890378168278216195906694699413543541064 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((814 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_forty_one_m2 :
    checkFareyChain 2 814 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4948759890378168278216195906694699413543541055 4948759890378168278216195906694699413543541064 (2 ^ 64 - 1) 89
      [(992, 70528520909131273559, 9878564832429510563, 63387499968512343768, 8878358994814848337, 487, 471),
       (116, 307, 43, 9260, 1297, 43, 57),
       (90, 307, 43, 664, 93, 44, 29)] = true := rfl

private theorem one_hundred_forty_one_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 141 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 89 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log141_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_forty_one_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 141) (m := 2) (Dnum := 814) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log141_45 hD_bound
    [(992, 70528520909131273559, 9878564832429510563, 63387499968512343768, 8878358994814848337, 487, 471),
       (116, 307, 43, 9260, 1297, 43, 57),
       (90, 307, 43, 664, 93, 44, 29)] (2 ^ 64 - 1) 89 fareyChk_one_hundred_forty_one_m2 (by omega)

private theorem fpChkP_one_hundred_forty_one_m2_0 : checkFPPlusTree 2 7139551352398 7139551352399 22432380050 7 1 89 = true := rfl
private theorem fpChkP_one_hundred_forty_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 89) :
    fpGapOkPlus 2 7139551352398 7139551352399 22432380050 k := by
  exact checkFPPlusTree_mem_local 7 1 89 k (by decide) fpChkP_one_hundred_forty_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`141x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_forty_one_plus_m2_empty (C : AxbMCycle 141 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_one_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 22432380050) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_141 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_forty_one_m2_0 : checkFPMinusTree 2 7139551352398 7139551352399 708153114 7 1 89 = true := rfl
private theorem fpChkM_one_hundred_forty_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 89) :
    fpGapOkMinus 2 7139551352398 7139551352399 708153114 k := by
  exact checkFPMinusTree_mem_local 7 1 89 k (by decide) fpChkM_one_hundred_forty_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_forty_one_m2_0 : checkOddTreeFuel 141 false true 2 10 4 1 15 = true := rfl
private theorem oddChkM_one_hundred_forty_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 30) :
    syrFuelUnif 141 false x 10 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 15 x (by decide) oddChkM_one_hundred_forty_one_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`141x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_forty_one_minus_m2_empty (C : AxbMCycle 141 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_one_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 708153114) (Tcert := 30) (by decide) (by decide) C i₀ hmin
    fp_ratio_141 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_forty_one_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem one_hundred_forty_one_m3_D :
    ∑ j ∈ Finset.range 3, (((4948759890378168278216195906694699413543541064 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5912 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_forty_one_m3 :
    checkFareyChain 3 5912 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4948759890378168278216195906694699413543541055 4948759890378168278216195906694699413543541064 (2 ^ 64 - 1) 532
      [(7065, 70528520909131273559, 9878564832429510563, 63387499968512343768, 8878358994814848337, 478, 462),
       (1153, 40417, 5661, 30236, 4235, 67, 78),
       (724, 307, 43, 9260, 1297, 35, 48),
       (533, 307, 43, 4962, 695, 36, 36)] = true := rfl

private theorem one_hundred_forty_one_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 141 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 532 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log141_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_forty_one_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 141) (m := 3) (Dnum := 5912) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log141_45 hD_bound
    [(7065, 70528520909131273559, 9878564832429510563, 63387499968512343768, 8878358994814848337, 478, 462),
       (1153, 40417, 5661, 30236, 4235, 67, 78),
       (724, 307, 43, 9260, 1297, 35, 48),
       (533, 307, 43, 4962, 695, 36, 36)] (2 ^ 64 - 1) 532 fareyChk_one_hundred_forty_one_m3 (by omega)

private theorem fpChkP_one_hundred_forty_one_m3_0 : checkFPPlusTree 3 7139551352398 7139551352399 14642695323 10 1 532 = true := rfl
private theorem fpChkP_one_hundred_forty_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 532) :
    fpGapOkPlus 3 7139551352398 7139551352399 14642695323 k := by
  exact checkFPPlusTree_mem_local 10 1 532 k (by decide) fpChkP_one_hundred_forty_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_forty_one_m3_0 : checkOddTreeFuel 141 true true 3 5 0 1 1 = true := rfl
private theorem oddChkP_one_hundred_forty_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 141 true x 5 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkP_one_hundred_forty_one_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`141x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_forty_one_plus_m3_empty (C : AxbMCycle 141 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_one_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 14642695323) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_141 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_forty_one_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_forty_one_m3_0 : checkFPMinusTree 3 7139551352398 7139551352399 708153114 10 1 532 = true := rfl
private theorem fpChkM_one_hundred_forty_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 532) :
    fpGapOkMinus 3 7139551352398 7139551352399 708153114 k := by
  exact checkFPMinusTree_mem_local 10 1 532 k (by decide) fpChkM_one_hundred_forty_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_forty_one_m3_0 : checkOddTreeFuel 141 false true 3 12 5 1 22 = true := rfl
private theorem oddChkM_one_hundred_forty_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 44) :
    syrFuelUnif 141 false x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 22 x (by decide) oddChkM_one_hundred_forty_one_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`141x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_forty_one_minus_m3_empty (C : AxbMCycle 141 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_one_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 708153114) (Tcert := 44) (by decide) (by decide) C i₀ hmin
    fp_ratio_141 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_forty_one_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem one_hundred_forty_three_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 143 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log143_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 143) (m := 1) (Dnum := 101) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4962844630259907280115431019530447904626974790 4962844630259907280115431019530447904626974805 (2 ^ 64 - 1) 2
      [(124, 92169041989669915379, 12873002551906430855, 70318897177378176767, 9821251509949398696, 482, 491),
       (11, 1031, 144, 179, 25, 40, 40),
       (6, 50, 7, 43, 6, 16, 21),
       (4, 7, 1, 36, 5, 5, 14),
       (3, 7, 1, 22, 3, 7, 8)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log143_45 hD_bound
    [(124, 92169041989669915379, 12873002551906430855, 70318897177378176767, 9821251509949398696, 482, 491),
       (11, 1031, 144, 179, 25, 40, 40),
       (6, 50, 7, 43, 6, 16, 21),
       (4, 7, 1, 36, 5, 5, 14),
       (3, 7, 1, 22, 3, 7, 8)] (2 ^ 64 - 1) 2 hchk (by omega)

private theorem fpChkP_one_hundred_forty_three_m1_0 : checkFPPlusTree 1 7159871336778 7159871336779 680257326442 1 1 2 = true := rfl
private theorem fpChkP_one_hundred_forty_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 7159871336778 7159871336779 680257326442 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_one_hundred_forty_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`143x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_forty_three_plus_m1_empty (C : AxbMCycle 143 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_three_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 680257326442) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_143 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_forty_three_m1_0 : checkFPMinusTree 1 7159871336778 7159871336779 159871336778 1 1 2 = true := rfl
private theorem fpChkM_one_hundred_forty_three_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 7159871336778 7159871336779 159871336778 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_one_hundred_forty_three_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`143x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_forty_three_minus_m1_empty (C : AxbMCycle 143 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_three_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_three_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 159871336778) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_143 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_forty_three_m2_D :
    ∑ j ∈ Finset.range 2, (((4962844630259907280115431019530447904626974805 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((816 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_forty_three_m2 :
    checkFareyChain 2 816 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4962844630259907280115431019530447904626974790 4962844630259907280115431019530447904626974805 (2 ^ 64 - 1) 69
      [(986, 92169041989669915379, 12873002551906430855, 70318897177378176767, 9821251509949398696, 474, 483),
       (145, 6673, 932, 2284, 319, 71, 51),
       (70, 1031, 144, 179, 25, 33, 34)] = true := rfl

private theorem one_hundred_forty_three_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 143 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 69 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log143_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_forty_three_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 143) (m := 2) (Dnum := 816) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log143_45 hD_bound
    [(986, 92169041989669915379, 12873002551906430855, 70318897177378176767, 9821251509949398696, 474, 483),
       (145, 6673, 932, 2284, 319, 71, 51),
       (70, 1031, 144, 179, 25, 33, 34)] (2 ^ 64 - 1) 69 fareyChk_one_hundred_forty_three_m2 (by omega)

private theorem fpChkP_one_hundred_forty_three_m2_0 : checkFPPlusTree 2 7159871336778 7159871336779 3216580525 7 1 69 = true := rfl
private theorem fpChkP_one_hundred_forty_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 69) :
    fpGapOkPlus 2 7159871336778 7159871336779 3216580525 k := by
  exact checkFPPlusTree_mem_local 7 1 69 k (by decide) fpChkP_one_hundred_forty_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_forty_three_m2_0 : checkOddTreeFuel 143 true false 2 5 2 1 3 = true := rfl
private theorem oddChkP_one_hundred_forty_three_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 7) :
    syrFuelUnif 143 true x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 2 1 3 x (by decide) oddChkP_one_hundred_forty_three_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`143x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_forty_three_plus_m2_empty (C : AxbMCycle 143 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_three_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 3216580525) (Tcert := 7) (by decide) (by decide) C i₀ hmin
    fp_ratio_143 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_forty_three_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_forty_three_m2_0 : checkFPMinusTree 2 7159871336778 7159871336779 31122237682 7 1 69 = true := rfl
private theorem fpChkM_one_hundred_forty_three_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 69) :
    fpGapOkMinus 2 7159871336778 7159871336779 31122237682 k := by
  exact checkFPMinusTree_mem_local 7 1 69 k (by decide) fpChkM_one_hundred_forty_three_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`143x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_forty_three_minus_m2_empty (C : AxbMCycle 143 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_three_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_three_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 31122237682) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_143 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_forty_three_m3_D :
    ∑ j ∈ Finset.range 3, (((4962844630259907280115431019530447904626974805 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5943 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_forty_three_m3 :
    checkFareyChain 3 5943 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4962844630259907280115431019530447904626974790 4962844630259907280115431019530447904626974805 (2 ^ 64 - 1) 936
      [(7043, 92169041989669915379, 12873002551906430855, 70318897177378176767, 9821251509949398696, 465, 474),
       (1055, 6673, 932, 69014, 9639, 62, 71),
       (937, 6673, 932, 2284, 319, 63, 42)] = true := rfl

private theorem one_hundred_forty_three_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 143 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 936 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log143_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_forty_three_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 143) (m := 3) (Dnum := 5943) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log143_45 hD_bound
    [(7043, 92169041989669915379, 12873002551906430855, 70318897177378176767, 9821251509949398696, 465, 474),
       (1055, 6673, 932, 69014, 9639, 62, 71),
       (937, 6673, 932, 2284, 319, 63, 42)] (2 ^ 64 - 1) 936 fareyChk_one_hundred_forty_three_m3 (by omega)

private theorem fpChkP_one_hundred_forty_three_m3_0 : checkFPPlusTree 3 7159871336778 7159871336779 1043567499 10 1 936 = true := rfl
private theorem fpChkP_one_hundred_forty_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 936) :
    fpGapOkPlus 3 7159871336778 7159871336779 1043567499 k := by
  exact checkFPPlusTree_mem_local 10 1 936 k (by decide) fpChkP_one_hundred_forty_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_forty_three_m3_0 : checkOddTreeFuel 143 true false 3 12 4 1 15 = true := rfl
private theorem oddChkP_one_hundred_forty_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 30) :
    syrFuelUnif 143 true x 12 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 15 x (by decide) oddChkP_one_hundred_forty_three_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`143x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_forty_three_plus_m3_empty (C : AxbMCycle 143 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_three_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1043567499) (Tcert := 30) (by decide) (by decide) C i₀ hmin
    fp_ratio_143 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_forty_three_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_forty_three_m3_0 : checkFPMinusTree 3 7159871336778 7159871336779 85877096 10 1 936 = true := rfl
private theorem fpChkM_one_hundred_forty_three_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 936) :
    fpGapOkMinus 3 7159871336778 7159871336779 85877096 k := by
  exact checkFPMinusTree_mem_local 10 1 936 k (by decide) fpChkM_one_hundred_forty_three_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_forty_three_m3_0 : checkOddTreeFuel 143 false false 3 18 8 1 179 = true := rfl
private theorem oddChkM_one_hundred_forty_three_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 358) :
    syrFuelUnif 143 false x 18 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 8 1 179 x (by decide) oddChkM_one_hundred_forty_three_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`143x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_forty_three_minus_m3_empty (C : AxbMCycle 143 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_three_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_three_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 85877096) (Tcert := 358) (by decide) (by decide) C i₀ hmin
    fp_ratio_143 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_forty_three_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_forty_five_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 145 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log145_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 145) (m := 1) (Dnum := 101) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4976733742420574401784031365588099245020114255 4976733742420574401784031365588099245020114275 (2 ^ 64 - 1) 2
      [(122, 33776438058873741920, 4704298847717511381, 119791135250821219901, 16684213372201910434, 482, 483),
       (11, 639, 89, 359, 50, 40, 42),
       (5, 43, 6, 36, 5, 18, 16),
       (4, 7, 1, 29, 4, 5, 11),
       (3, 7, 1, 22, 3, 6, 9)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log145_45 hD_bound
    [(122, 33776438058873741920, 4704298847717511381, 119791135250821219901, 16684213372201910434, 482, 483),
       (11, 639, 89, 359, 50, 40, 42),
       (5, 43, 6, 36, 5, 18, 16),
       (4, 7, 1, 29, 4, 5, 11),
       (3, 7, 1, 22, 3, 6, 9)] (2 ^ 64 - 1) 2 hchk (by omega)

private theorem fpChkP_one_hundred_forty_five_m1_0 : checkFPPlusTree 1 7179909090014 7179909090015 640181819970 1 1 2 = true := rfl
private theorem fpChkP_one_hundred_forty_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 7179909090014 7179909090015 640181819970 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_one_hundred_forty_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`145x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_forty_five_plus_m1_empty (C : AxbMCycle 145 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_five_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 640181819970) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_145 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_forty_five_m1_0 : checkFPMinusTree 1 7179909090014 7179909090015 179909090014 1 1 2 = true := rfl
private theorem fpChkM_one_hundred_forty_five_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 7179909090014 7179909090015 179909090014 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_one_hundred_forty_five_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`145x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_forty_five_minus_m1_empty (C : AxbMCycle 145 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_five_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_five_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 179909090014) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_145 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_forty_five_m2_D :
    ∑ j ∈ Finset.range 2, (((4976733742420574401784031365588099245020114275 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((818 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_forty_five_m2 :
    checkFareyChain 2 818 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4976733742420574401784031365588099245020114255 4976733742420574401784031365588099245020114275 (2 ^ 64 - 1) 73
      [(972, 33776438058873741920, 4704298847717511381, 119791135250821219901, 16684213372201910434, 474, 475),
       (121, 3073, 428, 4789, 667, 53, 59),
       (74, 639, 89, 359, 50, 33, 35)] = true := rfl

private theorem one_hundred_forty_five_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 145 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 73 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log145_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_forty_five_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 145) (m := 2) (Dnum := 818) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log145_45 hD_bound
    [(972, 33776438058873741920, 4704298847717511381, 119791135250821219901, 16684213372201910434, 474, 475),
       (121, 3073, 428, 4789, 667, 53, 59),
       (74, 639, 89, 359, 50, 33, 35)] (2 ^ 64 - 1) 73 fareyChk_one_hundred_forty_five_m2 (by omega)

private theorem fpChkP_one_hundred_forty_five_m2_0 : checkFPPlusTree 2 7179909090014 7179909090015 4545499250 7 1 73 = true := rfl
private theorem fpChkP_one_hundred_forty_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 73) :
    fpGapOkPlus 2 7179909090014 7179909090015 4545499250 k := by
  exact checkFPPlusTree_mem_local 7 1 73 k (by decide) fpChkP_one_hundred_forty_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_forty_five_m2_0 : checkOddTreeFuel 145 true false 2 6 1 1 2 = true := rfl
private theorem oddChkP_one_hundred_forty_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 5) :
    syrFuelUnif 145 true x 6 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkP_one_hundred_forty_five_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`145x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_forty_five_plus_m2_empty (C : AxbMCycle 145 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_five_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 4545499250) (Tcert := 5) (by decide) (by decide) C i₀ hmin
    fp_ratio_145 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_forty_five_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_forty_five_m2_0 : checkFPMinusTree 2 7179909090014 7179909090015 16454510546 7 1 73 = true := rfl
private theorem fpChkM_one_hundred_forty_five_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 73) :
    fpGapOkMinus 2 7179909090014 7179909090015 16454510546 k := by
  exact checkFPMinusTree_mem_local 7 1 73 k (by decide) fpChkM_one_hundred_forty_five_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_forty_five_m2_0 : checkOddTreeFuel 145 false false 2 3 0 1 1 = true := rfl
private theorem oddChkM_one_hundred_forty_five_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 145 false x 3 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_one_hundred_forty_five_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`145x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_forty_five_minus_m2_empty (C : AxbMCycle 145 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_five_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_five_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 16454510546) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_145 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_forty_five_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_forty_five_m3_D :
    ∑ j ∈ Finset.range 3, (((4976733742420574401784031365588099245020114275 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((5974 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_forty_five_m3 :
    checkFareyChain 3 5974 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4976733742420574401784031365588099245020114255 4976733742420574401784031365588099245020114275 (2 ^ 64 - 1) 761
      [(6960, 33776438058873741920, 4704298847717511381, 119791135250821219901, 16684213372201910434, 465, 466),
       (1091, 33164, 4619, 45815, 6381, 71, 72),
       (762, 3073, 428, 4789, 667, 45, 51)] = true := rfl

private theorem one_hundred_forty_five_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 145 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 761 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log145_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_forty_five_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 145) (m := 3) (Dnum := 5974) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log145_45 hD_bound
    [(6960, 33776438058873741920, 4704298847717511381, 119791135250821219901, 16684213372201910434, 465, 466),
       (1091, 33164, 4619, 45815, 6381, 71, 72),
       (762, 3073, 428, 4789, 667, 45, 51)] (2 ^ 64 - 1) 761 fareyChk_one_hundred_forty_five_m3 (by omega)

private theorem fpChkP_one_hundred_forty_five_m3_0 : checkFPPlusTree 3 7179909090014 7179909090015 636959995 10 1 761 = true := rfl
private theorem fpChkP_one_hundred_forty_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 761) :
    fpGapOkPlus 3 7179909090014 7179909090015 636959995 k := by
  exact checkFPPlusTree_mem_local 10 1 761 k (by decide) fpChkP_one_hundred_forty_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_forty_five_m3_0 : checkOddTreeFuel 145 true false 3 14 5 1 24 = true := rfl
private theorem oddChkP_one_hundred_forty_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 48) :
    syrFuelUnif 145 true x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 24 x (by decide) oddChkP_one_hundred_forty_five_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`145x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_forty_five_plus_m3_empty (C : AxbMCycle 145 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_five_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 636959995) (Tcert := 48) (by decide) (by decide) C i₀ hmin
    fp_ratio_145 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_forty_five_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_forty_five_m3_0 : checkFPMinusTree 3 7179909090014 7179909090015 1090525992 10 1 761 = true := rfl
private theorem fpChkM_one_hundred_forty_five_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 761) :
    fpGapOkMinus 3 7179909090014 7179909090015 1090525992 k := by
  exact checkFPMinusTree_mem_local 10 1 761 k (by decide) fpChkM_one_hundred_forty_five_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_forty_five_m3_0 : checkOddTreeFuel 145 false false 3 9 4 1 14 = true := rfl
private theorem oddChkM_one_hundred_forty_five_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 28) :
    syrFuelUnif 145 false x 9 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 14 x (by decide) oddChkM_one_hundred_forty_five_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`145x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_forty_five_minus_m3_empty (C : AxbMCycle 145 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_five_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_five_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 1090525992) (Tcert := 28) (by decide) (by decide) C i₀ hmin
    fp_ratio_145 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_forty_five_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_forty_seven_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 147 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 9 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log147_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 147) (m := 1) (Dnum := 101) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4990432586778736301605950723808885163921660007 4990432586778736301605950723808885163921660022 (2 ^ 64 - 1) 9
      [(124, 676238854079803441, 93926337434620177, 217715546475164864359, 30239646479372270262, 459, 489),
       (10, 2167, 301, 36, 5, 35, 36)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log147_45 hD_bound
    [(124, 676238854079803441, 93926337434620177, 217715546475164864359, 30239646479372270262, 459, 489),
       (10, 2167, 301, 36, 5, 35, 36)] (2 ^ 64 - 1) 9 hchk (by omega)

private theorem fpChkP_one_hundred_forty_seven_m1_0 : checkFPPlusTree 1 7199672344836 7199672344837 1638275815 4 1 9 = true := rfl
private theorem fpChkP_one_hundred_forty_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 9) :
    fpGapOkPlus 1 7199672344836 7199672344837 1638275815 k := by
  exact checkFPPlusTree_mem_local 4 1 9 k (by decide) fpChkP_one_hundred_forty_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_forty_seven_m1_0 : checkOddTreeFuel 147 true true 1 2 2 1 3 = true := rfl
private theorem oddChkP_one_hundred_forty_seven_m1_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 7) :
    syrFuelUnif 147 true x 2 x (1 - 1) = true := by
  exact checkOddTreeFuel_mem 2 1 3 x (by decide) oddChkP_one_hundred_forty_seven_m1_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`147x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_forty_seven_plus_m1_empty (C : AxbMCycle 147 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_seven_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1638275815) (Tcert := 7) (by decide) (by decide) C i₀ hmin
    fp_ratio_147 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_forty_seven_m1_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_forty_seven_m1_0 : checkFPMinusTree 1 7199672344836 7199672344837 198034069016 4 1 9 = true := rfl
private theorem fpChkM_one_hundred_forty_seven_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 9) :
    fpGapOkMinus 1 7199672344836 7199672344837 198034069016 k := by
  exact checkFPMinusTree_mem_local 4 1 9 k (by decide) fpChkM_one_hundred_forty_seven_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`147x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_forty_seven_minus_m1_empty (C : AxbMCycle 147 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_seven_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_seven_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 198034069016) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_147 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_forty_seven_m2_D :
    ∑ j ∈ Finset.range 2, (((4990432586778736301605950723808885163921660022 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((820 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_forty_seven_m2 :
    checkFareyChain 2 820 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4990432586778736301605950723808885163921660007 4990432586778736301605950723808885163921660022 (2 ^ 64 - 1) 59
      [(987, 676238854079803441, 93926337434620177, 217715546475164864359, 30239646479372270262, 451, 481),
       (134, 4363, 606, 4399, 611, 53, 65),
       (60, 2167, 301, 36, 5, 29, 29)] = true := rfl

private theorem one_hundred_forty_seven_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 147 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 59 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log147_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_forty_seven_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 147) (m := 2) (Dnum := 820) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log147_45 hD_bound
    [(987, 676238854079803441, 93926337434620177, 217715546475164864359, 30239646479372270262, 451, 481),
       (134, 4363, 606, 4399, 611, 53, 65),
       (60, 2167, 301, 36, 5, 29, 29)] (2 ^ 64 - 1) 59 fareyChk_one_hundred_forty_seven_m2 (by omega)

private theorem fpChkP_one_hundred_forty_seven_m2_0 : checkFPPlusTree 2 7199672344836 7199672344837 1638275815 6 1 59 = true := rfl
private theorem fpChkP_one_hundred_forty_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 59) :
    fpGapOkPlus 2 7199672344836 7199672344837 1638275815 k := by
  exact checkFPPlusTree_mem_local 6 1 59 k (by decide) fpChkP_one_hundred_forty_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_forty_seven_m2_0 : checkOddTreeFuel 147 true true 2 5 3 1 6 = true := rfl
private theorem oddChkP_one_hundred_forty_seven_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 13) :
    syrFuelUnif 147 true x 5 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 6 x (by decide) oddChkP_one_hundred_forty_seven_m2_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`147x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_forty_seven_plus_m2_empty (C : AxbMCycle 147 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_seven_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 1638275815) (Tcert := 13) (by decide) (by decide) C i₀ hmin
    fp_ratio_147 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_forty_seven_m2_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_forty_seven_m2_0 : checkFPMinusTree 2 7199672344836 7199672344837 181651310816 6 1 59 = true := rfl
private theorem fpChkM_one_hundred_forty_seven_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 59) :
    fpGapOkMinus 2 7199672344836 7199672344837 181651310816 k := by
  exact checkFPMinusTree_mem_local 6 1 59 k (by decide) fpChkM_one_hundred_forty_seven_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`147x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_forty_seven_minus_m2_empty (C : AxbMCycle 147 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_seven_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_seven_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 181651310816) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_147 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_forty_seven_m3_D :
    ∑ j ∈ Finset.range 3, (((4990432586778736301605950723808885163921660022 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((6004 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_forty_seven_m3 :
    checkFareyChain 3 6004 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 4990432586778736301605950723808885163921660007 4990432586778736301605950723808885163921660022 (2 ^ 64 - 1) 840
      [(7085, 676238854079803441, 93926337434620177, 217715546475164864359, 30239646479372270262, 442, 472),
       (1111, 35156, 4883, 39555, 5494, 74, 69),
       (841, 4363, 606, 4399, 611, 45, 56)] = true := rfl

private theorem one_hundred_forty_seven_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 147 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 840 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log147_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_forty_seven_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 147) (m := 3) (Dnum := 6004) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log147_45 hD_bound
    [(7085, 676238854079803441, 93926337434620177, 217715546475164864359, 30239646479372270262, 442, 472),
       (1111, 35156, 4883, 39555, 5494, 74, 69),
       (841, 4363, 606, 4399, 611, 45, 56)] (2 ^ 64 - 1) 840 fareyChk_one_hundred_forty_seven_m3 (by omega)

private theorem fpChkP_one_hundred_forty_seven_m3_0 : checkFPPlusTree 3 7199672344836 7199672344837 197304593 10 1 840 = true := rfl
private theorem fpChkP_one_hundred_forty_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 840) :
    fpGapOkPlus 3 7199672344836 7199672344837 197304593 k := by
  exact checkFPPlusTree_mem_local 10 1 840 k (by decide) fpChkP_one_hundred_forty_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_forty_seven_m3_0 : checkOddTreeFuel 147 true true 3 14 7 1 76 = true := rfl
private theorem oddChkP_one_hundred_forty_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 152) :
    syrFuelUnif 147 true x 14 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 7 1 76 x (by decide) oddChkP_one_hundred_forty_seven_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`147x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_forty_seven_plus_m3_empty (C : AxbMCycle 147 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_seven_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 197304593) (Tcert := 152) (by decide) (by decide) C i₀ hmin
    fp_ratio_147 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_forty_seven_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_forty_seven_m3_0 : checkFPMinusTree 3 7199672344836 7199672344837 1440970616 10 1 840 = true := rfl
private theorem fpChkM_one_hundred_forty_seven_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 840) :
    fpGapOkMinus 3 7199672344836 7199672344837 1440970616 k := by
  exact checkFPMinusTree_mem_local 10 1 840 k (by decide) fpChkM_one_hundred_forty_seven_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_forty_seven_m3_0 : checkOddTreeFuel 147 false true 3 9 4 1 10 = true := rfl
private theorem oddChkM_one_hundred_forty_seven_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hs3 : ¬ (3 ∣ x)) (hlo : 1 ≤ x) (hhi : x < 21) :
    syrFuelUnif 147 false x 9 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 10 x (by decide) oddChkM_one_hundred_forty_seven_m3_0 (by decide) hx_odd (Or.inr hs3) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`147x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_forty_seven_minus_m3_empty (C : AxbMCycle 147 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_seven_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_seven_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 1440970616) (Tcert := 21) (by decide) (by decide) C i₀ hmin
    fp_ratio_147 hgap_k (by unfold FP_SCALE; decide)
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inr rfl) C i₀
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_forty_seven_m3_range (C.t i₀) (C.ht_odd i₀) hndvd (C.ht_pos i₀) ht_lt)

private theorem one_hundred_forty_nine_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 149 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 2 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log149_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 149) (m := 1) (Dnum := 101) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 5003946305945459140992428275104120487856084760 5003946305945459140992428275104120487856084778 (2 ^ 64 - 1) 2
      [(124, 86083043976921914536, 11924232511393291661, 61195261408398932541, 8476774192892963975, 488, 481),
       (14, 758, 105, 527, 73, 39, 54),
       (7, 36, 5, 65, 9, 14, 25),
       (5, 36, 5, 29, 4, 16, 14),
       (4, 7, 1, 29, 4, 3, 15),
       (3, 7, 1, 22, 3, 5, 10)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log149_45 hD_bound
    [(124, 86083043976921914536, 11924232511393291661, 61195261408398932541, 8476774192892963975, 488, 481),
       (14, 758, 105, 527, 73, 39, 54),
       (7, 36, 5, 65, 9, 14, 25),
       (5, 36, 5, 29, 4, 16, 14),
       (4, 7, 1, 29, 4, 3, 15),
       (3, 7, 1, 22, 3, 5, 10)] (2 ^ 64 - 1) 2 hchk (by omega)

private theorem fpChkP_one_hundred_forty_nine_m1_0 : checkFPPlusTree 1 7219168520462 7219168520463 561662959074 1 1 2 = true := rfl
private theorem fpChkP_one_hundred_forty_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkPlus 1 7219168520462 7219168520463 561662959074 k := by
  exact checkFPPlusTree_mem_local 1 1 2 k (by decide) fpChkP_one_hundred_forty_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`149x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_forty_nine_plus_m1_empty (C : AxbMCycle 149 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_nine_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 561662959074) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_149 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_forty_nine_m1_0 : checkFPMinusTree 1 7219168520462 7219168520463 219168520462 1 1 2 = true := rfl
private theorem fpChkM_one_hundred_forty_nine_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 2) :
    fpGapOkMinus 1 7219168520462 7219168520463 219168520462 k := by
  exact checkFPMinusTree_mem_local 1 1 2 k (by decide) fpChkM_one_hundred_forty_nine_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`149x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_forty_nine_minus_m1_empty (C : AxbMCycle 149 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_nine_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_nine_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 219168520462) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_149 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_forty_nine_m2_D :
    ∑ j ∈ Finset.range 2, (((5003946305945459140992428275104120487856084778 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((822 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_forty_nine_m2 :
    checkFareyChain 2 822 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 5003946305945459140992428275104120487856084760 5003946305945459140992428275104120487856084778 (2 ^ 64 - 1) 96
      [(987, 86083043976921914536, 11924232511393291661, 61195261408398932541, 8476774192892963975, 480, 473),
       (120, 9190, 1273, 527, 73, 58, 46),
       (97, 758, 105, 527, 73, 32, 47)] = true := rfl

private theorem one_hundred_forty_nine_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 149 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 96 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log149_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_forty_nine_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 149) (m := 2) (Dnum := 822) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log149_45 hD_bound
    [(987, 86083043976921914536, 11924232511393291661, 61195261408398932541, 8476774192892963975, 480, 473),
       (120, 9190, 1273, 527, 73, 58, 46),
       (97, 758, 105, 527, 73, 32, 47)] (2 ^ 64 - 1) 96 fareyChk_one_hundred_forty_nine_m2 (by omega)

private theorem fpChkP_one_hundred_forty_nine_m2_0 : checkFPPlusTree 2 7219168520462 7219168520463 698006201 7 1 96 = true := rfl
private theorem fpChkP_one_hundred_forty_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 96) :
    fpGapOkPlus 2 7219168520462 7219168520463 698006201 k := by
  exact checkFPPlusTree_mem_local 7 1 96 k (by decide) fpChkP_one_hundred_forty_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_forty_nine_m2_0 : checkOddTreeFuel 149 true false 2 8 4 1 14 = true := rfl
private theorem oddChkP_one_hundred_forty_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 29) :
    syrFuelUnif 149 true x 8 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 14 x (by decide) oddChkP_one_hundred_forty_nine_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`149x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_forty_nine_plus_m2_empty (C : AxbMCycle 149 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_nine_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 698006201) (Tcert := 29) (by decide) (by decide) C i₀ hmin
    fp_ratio_149 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_forty_nine_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_forty_nine_m2_0 : checkFPMinusTree 2 7219168520462 7219168520463 13392654784 7 1 96 = true := rfl
private theorem fpChkM_one_hundred_forty_nine_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 96) :
    fpGapOkMinus 2 7219168520462 7219168520463 13392654784 k := by
  exact checkFPMinusTree_mem_local 7 1 96 k (by decide) fpChkM_one_hundred_forty_nine_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_forty_nine_m2_0 : checkOddTreeFuel 149 false false 2 3 0 1 1 = true := rfl
private theorem oddChkM_one_hundred_forty_nine_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 2) :
    syrFuelUnif 149 false x 3 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_one_hundred_forty_nine_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`149x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_forty_nine_minus_m2_empty (C : AxbMCycle 149 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_nine_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_nine_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 13392654784) (Tcert := 2) (by decide) (by decide) C i₀ hmin
    fp_ratio_149 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_forty_nine_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_forty_nine_m3_D :
    ∑ j ∈ Finset.range 3, (((5003946305945459140992428275104120487856084778 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((6034 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_forty_nine_m3 :
    checkFareyChain 3 6034 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 5003946305945459140992428275104120487856084760 5003946305945459140992428275104120487856084778 (2 ^ 64 - 1) 588
      [(7106, 86083043976921914536, 11924232511393291661, 61195261408398932541, 8476774192892963975, 471, 464),
       (1041, 10244, 1419, 41503, 5749, 62, 69),
       (741, 9190, 1273, 527, 73, 49, 38),
       (589, 4974, 689, 527, 73, 38, 39)] = true := rfl

private theorem one_hundred_forty_nine_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 149 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 588 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log149_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_forty_nine_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 149) (m := 3) (Dnum := 6034) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log149_45 hD_bound
    [(7106, 86083043976921914536, 11924232511393291661, 61195261408398932541, 8476774192892963975, 471, 464),
       (1041, 10244, 1419, 41503, 5749, 62, 69),
       (741, 9190, 1273, 527, 73, 49, 38),
       (589, 4974, 689, 527, 73, 38, 39)] (2 ^ 64 - 1) 588 fareyChk_one_hundred_forty_nine_m3 (by omega)

private theorem fpChkP_one_hundred_forty_nine_m3_0 : checkFPPlusTree 3 7219168520462 7219168520463 698006201 10 1 588 = true := rfl
private theorem fpChkP_one_hundred_forty_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 588) :
    fpGapOkPlus 3 7219168520462 7219168520463 698006201 k := by
  exact checkFPPlusTree_mem_local 10 1 588 k (by decide) fpChkP_one_hundred_forty_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_forty_nine_m3_0 : checkOddTreeFuel 149 true false 3 15 5 1 21 = true := rfl
private theorem oddChkP_one_hundred_forty_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 43) :
    syrFuelUnif 149 true x 15 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 5 1 21 x (by decide) oddChkP_one_hundred_forty_nine_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`149x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_forty_nine_plus_m3_empty (C : AxbMCycle 149 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_nine_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_forty_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 698006201) (Tcert := 43) (by decide) (by decide) C i₀ hmin
    fp_ratio_149 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_forty_nine_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_forty_nine_m3_0 : checkFPMinusTree 3 7219168520462 7219168520463 8506610866 10 1 588 = true := rfl
private theorem fpChkM_one_hundred_forty_nine_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 588) :
    fpGapOkMinus 3 7219168520462 7219168520463 8506610866 k := by
  exact checkFPMinusTree_mem_local 10 1 588 k (by decide) fpChkM_one_hundred_forty_nine_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_forty_nine_m3_0 : checkOddTreeFuel 149 false false 3 7 1 1 2 = true := rfl
private theorem oddChkM_one_hundred_forty_nine_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 4) :
    syrFuelUnif 149 false x 7 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 1 1 2 x (by decide) oddChkM_one_hundred_forty_nine_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`149x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_forty_nine_minus_m3_empty (C : AxbMCycle 149 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_forty_nine_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_forty_nine_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 8506610866) (Tcert := 4) (by decide) (by decide) C i₀ hmin
    fp_ratio_149 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_forty_nine_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_fifty_one_m1_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 151 b 1) (i₀ : Fin 1) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 4 := by
  have hD_bound := axb_K_log2_lt_D_log_u (Dnum := 101) (by decide) (by decide) hb C i₀ log151_45 (by simp)
  have hlt := routeC_Kprime_lt_two_pow (a := 151) (m := 1) (Dnum := 101) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  have hchk : checkFareyChain 1 101 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 5017279836814924328796236299484476290257736382 5017279836814924328796236299484476290257736399 (2 ^ 64 - 1) 4
      [(122, 148393722245974279922, 20500887638926192655, 16476305024354796045, 2276234283341701417, 479, 480),
       (11, 152, 21, 789, 109, 35, 41),
       (5, 65, 9, 29, 4, 17, 19)] = true := rfl
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log151_45 hD_bound
    [(122, 148393722245974279922, 20500887638926192655, 16476305024354796045, 2276234283341701417, 479, 480),
       (11, 152, 21, 789, 109, 35, 41),
       (5, 65, 9, 29, 4, 17, 19)] (2 ^ 64 - 1) 4 hchk (by omega)

private theorem fpChkP_one_hundred_fifty_one_m1_0 : checkFPPlusTree 1 7238404739325 7238404739326 46381042696 2 1 4 = true := rfl
private theorem fpChkP_one_hundred_fifty_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkPlus 1 7238404739325 7238404739326 46381042696 k := by
  exact checkFPPlusTree_mem_local 2 1 4 k (by decide) fpChkP_one_hundred_fifty_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`151x + 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_fifty_one_plus_m1_empty (C : AxbMCycle 151 1 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_fifty_one_m1_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_fifty_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 46381042696) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_151 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_fifty_one_m1_0 : checkFPMinusTree 1 7238404739325 7238404739326 238404739325 2 1 4 = true := rfl
private theorem fpChkM_one_hundred_fifty_one_m1_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 4) :
    fpGapOkMinus 1 7238404739325 7238404739326 238404739325 k := by
  exact checkFPMinusTree_mem_local 2 1 4 k (by decide) fpChkM_one_hundred_fifty_one_m1_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`151x - 1, m = 1`: EMPTY (`False`)** -/
theorem one_hundred_fifty_one_minus_m1_empty (C : AxbMCycle 151 (-1) 1) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_fifty_one_m1_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_fifty_one_m1_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 238404739325) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_151 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem one_hundred_fifty_one_m2_D :
    ∑ j ∈ Finset.range 2, (((5017279836814924328796236299484476290257736399 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((824 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_fifty_one_m2 :
    checkFareyChain 2 824 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 5017279836814924328796236299484476290257736382 5017279836814924328796236299484476290257736399 (2 ^ 64 - 1) 61
      [(973, 148393722245974279922, 20500887638926192655, 16476305024354796045, 2276234283341701417, 471, 472),
       (118, 6710, 927, 1093, 151, 57, 49),
       (71, 152, 21, 789, 109, 29, 34),
       (62, 152, 21, 485, 67, 29, 28)] = true := rfl

private theorem one_hundred_fifty_one_m2_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 151 b 2) (i₀ : Fin 2) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 61 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log151_45
    (by simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_fifty_one_m2_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 151) (m := 2) (Dnum := 824) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log151_45 hD_bound
    [(973, 148393722245974279922, 20500887638926192655, 16476305024354796045, 2276234283341701417, 471, 472),
       (118, 6710, 927, 1093, 151, 57, 49),
       (71, 152, 21, 789, 109, 29, 34),
       (62, 152, 21, 485, 67, 29, 28)] (2 ^ 64 - 1) 61 fareyChk_one_hundred_fifty_one_m2 (by omega)

private theorem fpChkP_one_hundred_fifty_one_m2_0 : checkFPPlusTree 2 7238404739325 7238404739326 33381991004 6 1 61 = true := rfl
private theorem fpChkP_one_hundred_fifty_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 61) :
    fpGapOkPlus 2 7238404739325 7238404739326 33381991004 k := by
  exact checkFPPlusTree_mem_local 6 1 61 k (by decide) fpChkP_one_hundred_fifty_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

/-- **`151x + 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_fifty_one_plus_m2_empty (C : AxbMCycle 151 1 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_fifty_one_m2_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_fifty_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 33381991004) (Tcert := 1) (by decide) (by decide) C i₀ hmin
    fp_ratio_151 hgap_k (by unfold FP_SCALE; decide)
  have := C.ht_pos i₀; omega

private theorem fpChkM_one_hundred_fifty_one_m2_0 : checkFPMinusTree 2 7238404739325 7238404739326 6499525825 6 1 61 = true := rfl
private theorem fpChkM_one_hundred_fifty_one_m2_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 61) :
    fpGapOkMinus 2 7238404739325 7238404739326 6499525825 k := by
  exact checkFPMinusTree_mem_local 6 1 61 k (by decide) fpChkM_one_hundred_fifty_one_m2_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_fifty_one_m2_0 : checkOddTreeFuel 151 false false 2 4 0 1 1 = true := rfl
private theorem oddChkM_one_hundred_fifty_one_m2_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 3) :
    syrFuelUnif 151 false x 4 x (2 - 1) = true := by
  exact checkOddTreeFuel_mem 0 1 1 x (by decide) oddChkM_one_hundred_fifty_one_m2_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`151x - 1, m = 2`: EMPTY (`False`)** -/
theorem one_hundred_fifty_one_minus_m2_empty (C : AxbMCycle 151 (-1) 2) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_fifty_one_m2_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_fifty_one_m2_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 6499525825) (Tcert := 3) (by decide) (by decide) C i₀ hmin
    fp_ratio_151 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_fifty_one_m2_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem one_hundred_fifty_one_m3_D :
    ∑ j ∈ Finset.range 3, (((5017279836814924328796236299484476290257736399 : ℕ) : ℝ) / (693147180559945309417232121458176568075500134 : ℝ)) ^ j ≤ ((6064 : ℕ) : ℝ) / 100 := by
  push_cast; norm_num [Finset.sum_range_succ]

private theorem fareyChk_one_hundred_fifty_one_m3 :
    checkFareyChain 3 6064 693147180559945309417232121458176568075500134 693147180559945309417232121458176568075500135 5017279836814924328796236299484476290257736382 5017279836814924328796236299484476290257736399 (2 ^ 64 - 1) 682
      [(7020, 148393722245974279922, 20500887638926192655, 16476305024354796045, 2276234283341701417, 462, 463),
       (1107, 24502, 3385, 41201, 5692, 73, 67),
       (865, 7803, 1078, 1093, 151, 57, 39),
       (683, 5617, 776, 1093, 151, 45, 41)] = true := rfl

private theorem one_hundred_fifty_one_m3_Kprime_le_sm {b : ℤ} (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle 151 b 3) (i₀ : Fin 3) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    C.K / Nat.gcd C.S C.K ≤ 682 := by
  have hD_bound := axb_K_log2_lt_D_log_u (by decide) (by decide) hb C i₀ log151_45
    (by simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]; exact one_hundred_fifty_one_m3_D)
  have hlt := routeC_Kprime_lt_two_pow (a := 151) (m := 3) (Dnum := 6064) (E := 64)
    (by decide) (by decide) hb (by decide) C i₀ hmin hD_bound (by decide) (by decide)
  exact Kprime_le_of_checkFareyChain (by decide) (by decide) hb C i₀ hmin log151_45 hD_bound
    [(7020, 148393722245974279922, 20500887638926192655, 16476305024354796045, 2276234283341701417, 462, 463),
       (1107, 24502, 3385, 41201, 5692, 73, 67),
       (865, 7803, 1078, 1093, 151, 57, 39),
       (683, 5617, 776, 1093, 151, 45, 41)] (2 ^ 64 - 1) 682 fareyChk_one_hundred_fifty_one_m3 (by omega)

private theorem fpChkP_one_hundred_fifty_one_m3_0 : checkFPPlusTree 3 7238404739325 7238404739326 884361774 10 1 682 = true := rfl
private theorem fpChkP_one_hundred_fifty_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 682) :
    fpGapOkPlus 3 7238404739325 7238404739326 884361774 k := by
  exact checkFPPlusTree_mem_local 10 1 682 k (by decide) fpChkP_one_hundred_fifty_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkP_one_hundred_fifty_one_m3_0 : checkOddTreeFuel 151 true false 3 10 4 1 16 = true := rfl
private theorem oddChkP_one_hundred_fifty_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 33) :
    syrFuelUnif 151 true x 10 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 4 1 16 x (by decide) oddChkP_one_hundred_fifty_one_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`151x + 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_fifty_one_plus_m3_empty (C : AxbMCycle 151 1 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_fifty_one_m3_Kprime_le_sm (Or.inl rfl) C i₀ hmin
  have hgap_k := fpChkP_one_hundred_fifty_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_plus (cgap := 884361774) (Tcert := 33) (by decide) (by decide) C i₀ hmin
    fp_ratio_151 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
    (oddChkP_one_hundred_fifty_one_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

private theorem fpChkM_one_hundred_fifty_one_m3_0 : checkFPMinusTree 3 7238404739325 7238404739326 2962078125 10 1 682 = true := rfl
private theorem fpChkM_one_hundred_fifty_one_m3_all (k : ℕ) (hk1 : 1 ≤ k) (hkhi : k ≤ 682) :
    fpGapOkMinus 3 7238404739325 7238404739326 2962078125 k := by
  exact checkFPMinusTree_mem_local 10 1 682 k (by decide) fpChkM_one_hundred_fifty_one_m3_0 hk1 (Nat.lt_of_le_of_lt hkhi (by decide))

private theorem oddChkM_one_hundred_fifty_one_m3_0 : checkOddTreeFuel 151 false false 3 10 3 1 5 = true := rfl
private theorem oddChkM_one_hundred_fifty_one_m3_range (x : ℕ) (hx_odd : x % 2 = 1) (hlo : 1 ≤ x) (hhi : x < 10) :
    syrFuelUnif 151 false x 10 x (3 - 1) = true := by
  exact checkOddTreeFuel_mem 3 1 5 x (by decide) oddChkM_one_hundred_fifty_one_m3_0 (by decide) hx_odd (Or.inl rfl) hlo (lt_of_lt_of_le hhi (by decide))

/-- **`151x - 1, m = 3`: EMPTY (`False`)** -/
theorem one_hundred_fifty_one_minus_m3_empty (C : AxbMCycle 151 (-1) 3) : False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have hK_sm := one_hundred_fifty_one_m3_Kprime_le_sm (Or.inr rfl) C i₀ hmin
  have hgap_k := fpChkM_one_hundred_fifty_one_m3_all (C.K / Nat.gcd C.S C.K) (Kprime_pos_of_cycle C) hK_sm
  have ht_lt := t_min_lt_of_fpGapGcd_minus (cgap := 2962078125) (Tcert := 10) (by decide) (by decide) C i₀ hmin
    fp_ratio_151 hgap_k (by unfold FP_SCALE; decide)
  exact syrDropFuel_sound (by omega) (by decide) (Or.inr ⟨rfl, rfl, by omega⟩) C i₀ hmin
    (oddChkM_one_hundred_fifty_one_m3_range (C.t i₀) (C.ht_odd i₀) (C.ht_pos i₀) ht_lt)

end RouteCOneHundredThreeToOneHundredFiftyOne

/-! ## §4. Master Capstone -/

/-- **Master Capstone (`three_hundred_five_odd_step_thirteen_valley_cycles_zero_pnt_master`)**:
Unifies ALL **160** unconditional ZERO-PNT / ZERO-`N₀`-sieve cycle theorems across:
- **§1a**: Elementary `1 ≤ C.K ≤ 305` odd-step elimination (`3x + 1` & `3x - 1`, `B = 27,114 / 8,461`, `AxbMCycle`, `MCycle`, `NegMCycle`);
- **§1b**: `3x + 1, m = 13` unbounded-`C.K` (`AxbMCycle 3 1 13` & `MCycle 13`, FamA);
- **§2**: `13x + 1, m = 7` & `17x + 1, m = 6` (`False`);
- **§3**: Complete `a ∈ [103..151]` (`B = 8 / 2^{63}`, `m = 1..3`, `150` sign-cases) Route-C census. -/
theorem three_hundred_five_odd_step_thirteen_valley_cycles_zero_pnt_master :
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), C.K ≤ 305 → ∀ i, C.t i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), C.K ≤ 305 → ∀ i j, j < C.k i → compIterPM 3 1 j (C.t i) = 1) ∧
    (∀ {m : ℕ} (C : MCycle m), C.K ≤ 305 → ∀ i, C.x i = 1) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 (-1) m), C.K ≤ 305 → (∀ i, C.t i = 5) ∨ ((∀ i, C.t i = 17 ∨ C.t i = 41) ∧ 2 ∣ m)) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 (-1) m), C.K ≤ 305 → ∀ i j, j < C.k i → compIterPM 3 (-1) j (C.t i) ∈ ({5, 7} : Finset ℕ) ∨ compIterPM 3 (-1) j (C.t i) ∈ ({17, 25, 37, 41, 55, 61, 91} : Finset ℕ)) ∧
    (∀ {m : ℕ} (C : NegMCycle m), C.K ≤ 305 → (∀ i, C.x i = 5) ∨ ((∀ i, C.x i = 17 ∨ C.x i = 41) ∧ 2 ∣ m)) ∧
    (∀ C : AxbMCycle 3 1 13, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (∀ C : MCycle 13, (∀ i, C.x i = 1) ∧ ¬ Function.Injective C.x ∧ ¬ (mCycle_to_axbMCycle C).IsPrimitive) ∧
    (AxbMCycle 13 1 7 → False) ∧
    (AxbMCycle 17 1 6 → False) ∧
    (AxbMCycle 103 1 1 → False) ∧
    (AxbMCycle 103 (-1) 1 → False) ∧
    (AxbMCycle 103 1 2 → False) ∧
    (AxbMCycle 103 (-1) 2 → False) ∧
    (AxbMCycle 103 1 3 → False) ∧
    (AxbMCycle 103 (-1) 3 → False) ∧
    (AxbMCycle 105 1 1 → False) ∧
    (AxbMCycle 105 (-1) 1 → False) ∧
    (AxbMCycle 105 1 2 → False) ∧
    (AxbMCycle 105 (-1) 2 → False) ∧
    (AxbMCycle 105 1 3 → False) ∧
    (AxbMCycle 105 (-1) 3 → False) ∧
    (AxbMCycle 107 1 1 → False) ∧
    (AxbMCycle 107 (-1) 1 → False) ∧
    (AxbMCycle 107 1 2 → False) ∧
    (AxbMCycle 107 (-1) 2 → False) ∧
    (AxbMCycle 107 1 3 → False) ∧
    (AxbMCycle 107 (-1) 3 → False) ∧
    (AxbMCycle 109 1 1 → False) ∧
    (AxbMCycle 109 (-1) 1 → False) ∧
    (AxbMCycle 109 1 2 → False) ∧
    (AxbMCycle 109 (-1) 2 → False) ∧
    (AxbMCycle 109 1 3 → False) ∧
    (AxbMCycle 109 (-1) 3 → False) ∧
    (AxbMCycle 111 1 1 → False) ∧
    (AxbMCycle 111 (-1) 1 → False) ∧
    (AxbMCycle 111 1 2 → False) ∧
    (AxbMCycle 111 (-1) 2 → False) ∧
    (AxbMCycle 111 1 3 → False) ∧
    (AxbMCycle 111 (-1) 3 → False) ∧
    (AxbMCycle 113 1 1 → False) ∧
    (AxbMCycle 113 (-1) 1 → False) ∧
    (AxbMCycle 113 1 2 → False) ∧
    (AxbMCycle 113 (-1) 2 → False) ∧
    (AxbMCycle 113 1 3 → False) ∧
    (AxbMCycle 113 (-1) 3 → False) ∧
    (AxbMCycle 115 1 1 → False) ∧
    (AxbMCycle 115 (-1) 1 → False) ∧
    (AxbMCycle 115 1 2 → False) ∧
    (AxbMCycle 115 (-1) 2 → False) ∧
    (AxbMCycle 115 1 3 → False) ∧
    (AxbMCycle 115 (-1) 3 → False) ∧
    (AxbMCycle 117 1 1 → False) ∧
    (AxbMCycle 117 (-1) 1 → False) ∧
    (AxbMCycle 117 1 2 → False) ∧
    (AxbMCycle 117 (-1) 2 → False) ∧
    (AxbMCycle 117 1 3 → False) ∧
    (AxbMCycle 117 (-1) 3 → False) ∧
    (AxbMCycle 119 1 1 → False) ∧
    (AxbMCycle 119 (-1) 1 → False) ∧
    (AxbMCycle 119 1 2 → False) ∧
    (AxbMCycle 119 (-1) 2 → False) ∧
    (AxbMCycle 119 1 3 → False) ∧
    (AxbMCycle 119 (-1) 3 → False) ∧
    (AxbMCycle 121 1 1 → False) ∧
    (AxbMCycle 121 (-1) 1 → False) ∧
    (AxbMCycle 121 1 2 → False) ∧
    (AxbMCycle 121 (-1) 2 → False) ∧
    (AxbMCycle 121 1 3 → False) ∧
    (AxbMCycle 121 (-1) 3 → False) ∧
    (AxbMCycle 123 1 1 → False) ∧
    (AxbMCycle 123 (-1) 1 → False) ∧
    (AxbMCycle 123 1 2 → False) ∧
    (AxbMCycle 123 (-1) 2 → False) ∧
    (AxbMCycle 123 1 3 → False) ∧
    (AxbMCycle 123 (-1) 3 → False) ∧
    (AxbMCycle 125 1 1 → False) ∧
    (AxbMCycle 125 (-1) 1 → False) ∧
    (AxbMCycle 125 1 2 → False) ∧
    (AxbMCycle 125 (-1) 2 → False) ∧
    (AxbMCycle 125 1 3 → False) ∧
    (AxbMCycle 125 (-1) 3 → False) ∧
    (∀ C : AxbMCycle 127 1 1, ∀ i, C.t i = 1) ∧
    (AxbMCycle 127 (-1) 1 → False) ∧
    (∀ C : AxbMCycle 127 1 2, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 127 (-1) 2 → False) ∧
    (∀ C : AxbMCycle 127 1 3, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 127 (-1) 3 → False) ∧
    (AxbMCycle 129 1 1 → False) ∧
    (∀ C : AxbMCycle 129 (-1) 1, ∀ i, C.t i = 1) ∧
    (AxbMCycle 129 1 2 → False) ∧
    (∀ C : AxbMCycle 129 (-1) 2, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 129 1 3 → False) ∧
    (∀ C : AxbMCycle 129 (-1) 3, (∀ i, C.t i = 1) ∧ ¬ C.IsPrimitive) ∧
    (AxbMCycle 131 1 1 → False) ∧
    (AxbMCycle 131 (-1) 1 → False) ∧
    (AxbMCycle 131 1 2 → False) ∧
    (AxbMCycle 131 (-1) 2 → False) ∧
    (AxbMCycle 131 1 3 → False) ∧
    (AxbMCycle 131 (-1) 3 → False) ∧
    (AxbMCycle 133 1 1 → False) ∧
    (AxbMCycle 133 (-1) 1 → False) ∧
    (AxbMCycle 133 1 2 → False) ∧
    (AxbMCycle 133 (-1) 2 → False) ∧
    (AxbMCycle 133 1 3 → False) ∧
    (AxbMCycle 133 (-1) 3 → False) ∧
    (AxbMCycle 135 1 1 → False) ∧
    (AxbMCycle 135 (-1) 1 → False) ∧
    (AxbMCycle 135 1 2 → False) ∧
    (AxbMCycle 135 (-1) 2 → False) ∧
    (AxbMCycle 135 1 3 → False) ∧
    (AxbMCycle 135 (-1) 3 → False) ∧
    (AxbMCycle 137 1 1 → False) ∧
    (AxbMCycle 137 (-1) 1 → False) ∧
    (AxbMCycle 137 1 2 → False) ∧
    (AxbMCycle 137 (-1) 2 → False) ∧
    (AxbMCycle 137 1 3 → False) ∧
    (AxbMCycle 137 (-1) 3 → False) ∧
    (AxbMCycle 139 1 1 → False) ∧
    (AxbMCycle 139 (-1) 1 → False) ∧
    (AxbMCycle 139 1 2 → False) ∧
    (AxbMCycle 139 (-1) 2 → False) ∧
    (AxbMCycle 139 1 3 → False) ∧
    (AxbMCycle 139 (-1) 3 → False) ∧
    (AxbMCycle 141 1 1 → False) ∧
    (AxbMCycle 141 (-1) 1 → False) ∧
    (AxbMCycle 141 1 2 → False) ∧
    (AxbMCycle 141 (-1) 2 → False) ∧
    (AxbMCycle 141 1 3 → False) ∧
    (AxbMCycle 141 (-1) 3 → False) ∧
    (AxbMCycle 143 1 1 → False) ∧
    (AxbMCycle 143 (-1) 1 → False) ∧
    (AxbMCycle 143 1 2 → False) ∧
    (AxbMCycle 143 (-1) 2 → False) ∧
    (AxbMCycle 143 1 3 → False) ∧
    (AxbMCycle 143 (-1) 3 → False) ∧
    (AxbMCycle 145 1 1 → False) ∧
    (AxbMCycle 145 (-1) 1 → False) ∧
    (AxbMCycle 145 1 2 → False) ∧
    (AxbMCycle 145 (-1) 2 → False) ∧
    (AxbMCycle 145 1 3 → False) ∧
    (AxbMCycle 145 (-1) 3 → False) ∧
    (AxbMCycle 147 1 1 → False) ∧
    (AxbMCycle 147 (-1) 1 → False) ∧
    (AxbMCycle 147 1 2 → False) ∧
    (AxbMCycle 147 (-1) 2 → False) ∧
    (AxbMCycle 147 1 3 → False) ∧
    (AxbMCycle 147 (-1) 3 → False) ∧
    (AxbMCycle 149 1 1 → False) ∧
    (AxbMCycle 149 (-1) 1 → False) ∧
    (AxbMCycle 149 1 2 → False) ∧
    (AxbMCycle 149 (-1) 2 → False) ∧
    (AxbMCycle 149 1 3 → False) ∧
    (AxbMCycle 149 (-1) 3 → False) ∧
    (AxbMCycle 151 1 1 → False) ∧
    (AxbMCycle 151 (-1) 1 → False) ∧
    (AxbMCycle 151 1 2 → False) ∧
    (AxbMCycle 151 (-1) 2 → False) ∧
    (AxbMCycle 151 1 3 → False) ∧
    (AxbMCycle 151 (-1) 3 → False) :=
  ⟨three_x_plus_one_le_305_odd_steps_only_one,
   three_x_plus_one_le_305_odd_steps_all_iterates_one,
   mCycle_le_305_odd_steps_all_one_zero_pnt,
   three_x_minus_one_le_305_odd_steps_classified,
   three_x_minus_one_le_305_odd_steps_iterates_classified,
   negMCycle_le_305_odd_steps_classified,
   three_x_plus_one_thirteen_cycles_complete_zero_sieve,
   mCycle_thirteen_all_one_zero_sieve,
   thirteen_plus_m7_empty,
   seventeen_plus_m6_empty,
   one_hundred_three_plus_m1_empty,
   one_hundred_three_minus_m1_empty,
   one_hundred_three_plus_m2_empty,
   one_hundred_three_minus_m2_empty,
   one_hundred_three_plus_m3_empty,
   one_hundred_three_minus_m3_empty,
   one_hundred_five_plus_m1_empty,
   one_hundred_five_minus_m1_empty,
   one_hundred_five_plus_m2_empty,
   one_hundred_five_minus_m2_empty,
   one_hundred_five_plus_m3_empty,
   one_hundred_five_minus_m3_empty,
   one_hundred_seven_plus_m1_empty,
   one_hundred_seven_minus_m1_empty,
   one_hundred_seven_plus_m2_empty,
   one_hundred_seven_minus_m2_empty,
   one_hundred_seven_plus_m3_empty,
   one_hundred_seven_minus_m3_empty,
   one_hundred_nine_plus_m1_empty,
   one_hundred_nine_minus_m1_empty,
   one_hundred_nine_plus_m2_empty,
   one_hundred_nine_minus_m2_empty,
   one_hundred_nine_plus_m3_empty,
   one_hundred_nine_minus_m3_empty,
   one_hundred_eleven_plus_m1_empty,
   one_hundred_eleven_minus_m1_empty,
   one_hundred_eleven_plus_m2_empty,
   one_hundred_eleven_minus_m2_empty,
   one_hundred_eleven_plus_m3_empty,
   one_hundred_eleven_minus_m3_empty,
   one_hundred_thirteen_plus_m1_empty,
   one_hundred_thirteen_minus_m1_empty,
   one_hundred_thirteen_plus_m2_empty,
   one_hundred_thirteen_minus_m2_empty,
   one_hundred_thirteen_plus_m3_empty,
   one_hundred_thirteen_minus_m3_empty,
   one_hundred_fifteen_plus_m1_empty,
   one_hundred_fifteen_minus_m1_empty,
   one_hundred_fifteen_plus_m2_empty,
   one_hundred_fifteen_minus_m2_empty,
   one_hundred_fifteen_plus_m3_empty,
   one_hundred_fifteen_minus_m3_empty,
   one_hundred_seventeen_plus_m1_empty,
   one_hundred_seventeen_minus_m1_empty,
   one_hundred_seventeen_plus_m2_empty,
   one_hundred_seventeen_minus_m2_empty,
   one_hundred_seventeen_plus_m3_empty,
   one_hundred_seventeen_minus_m3_empty,
   one_hundred_nineteen_plus_m1_empty,
   one_hundred_nineteen_minus_m1_empty,
   one_hundred_nineteen_plus_m2_empty,
   one_hundred_nineteen_minus_m2_empty,
   one_hundred_nineteen_plus_m3_empty,
   one_hundred_nineteen_minus_m3_empty,
   one_hundred_twenty_one_plus_m1_empty,
   one_hundred_twenty_one_minus_m1_empty,
   one_hundred_twenty_one_plus_m2_empty,
   one_hundred_twenty_one_minus_m2_empty,
   one_hundred_twenty_one_plus_m3_empty,
   one_hundred_twenty_one_minus_m3_empty,
   one_hundred_twenty_three_plus_m1_empty,
   one_hundred_twenty_three_minus_m1_empty,
   one_hundred_twenty_three_plus_m2_empty,
   one_hundred_twenty_three_minus_m2_empty,
   one_hundred_twenty_three_plus_m3_empty,
   one_hundred_twenty_three_minus_m3_empty,
   one_hundred_twenty_five_plus_m1_empty,
   one_hundred_twenty_five_minus_m1_empty,
   one_hundred_twenty_five_plus_m2_empty,
   one_hundred_twenty_five_minus_m2_empty,
   one_hundred_twenty_five_plus_m3_empty,
   one_hundred_twenty_five_minus_m3_empty,
   one_hundred_twenty_seven_plus_m1_only_one,
   one_hundred_twenty_seven_minus_m1_empty,
   one_hundred_twenty_seven_plus_m2_only_one,
   one_hundred_twenty_seven_minus_m2_empty,
   one_hundred_twenty_seven_plus_m3_only_one,
   one_hundred_twenty_seven_minus_m3_empty,
   one_hundred_twenty_nine_plus_m1_empty,
   one_hundred_twenty_nine_minus_m1_only_one,
   one_hundred_twenty_nine_plus_m2_empty,
   one_hundred_twenty_nine_minus_m2_only_one,
   one_hundred_twenty_nine_plus_m3_empty,
   one_hundred_twenty_nine_minus_m3_only_one,
   one_hundred_thirty_one_plus_m1_empty,
   one_hundred_thirty_one_minus_m1_empty,
   one_hundred_thirty_one_plus_m2_empty,
   one_hundred_thirty_one_minus_m2_empty,
   one_hundred_thirty_one_plus_m3_empty,
   one_hundred_thirty_one_minus_m3_empty,
   one_hundred_thirty_three_plus_m1_empty,
   one_hundred_thirty_three_minus_m1_empty,
   one_hundred_thirty_three_plus_m2_empty,
   one_hundred_thirty_three_minus_m2_empty,
   one_hundred_thirty_three_plus_m3_empty,
   one_hundred_thirty_three_minus_m3_empty,
   one_hundred_thirty_five_plus_m1_empty,
   one_hundred_thirty_five_minus_m1_empty,
   one_hundred_thirty_five_plus_m2_empty,
   one_hundred_thirty_five_minus_m2_empty,
   one_hundred_thirty_five_plus_m3_empty,
   one_hundred_thirty_five_minus_m3_empty,
   one_hundred_thirty_seven_plus_m1_empty,
   one_hundred_thirty_seven_minus_m1_empty,
   one_hundred_thirty_seven_plus_m2_empty,
   one_hundred_thirty_seven_minus_m2_empty,
   one_hundred_thirty_seven_plus_m3_empty,
   one_hundred_thirty_seven_minus_m3_empty,
   one_hundred_thirty_nine_plus_m1_empty,
   one_hundred_thirty_nine_minus_m1_empty,
   one_hundred_thirty_nine_plus_m2_empty,
   one_hundred_thirty_nine_minus_m2_empty,
   one_hundred_thirty_nine_plus_m3_empty,
   one_hundred_thirty_nine_minus_m3_empty,
   one_hundred_forty_one_plus_m1_empty,
   one_hundred_forty_one_minus_m1_empty,
   one_hundred_forty_one_plus_m2_empty,
   one_hundred_forty_one_minus_m2_empty,
   one_hundred_forty_one_plus_m3_empty,
   one_hundred_forty_one_minus_m3_empty,
   one_hundred_forty_three_plus_m1_empty,
   one_hundred_forty_three_minus_m1_empty,
   one_hundred_forty_three_plus_m2_empty,
   one_hundred_forty_three_minus_m2_empty,
   one_hundred_forty_three_plus_m3_empty,
   one_hundred_forty_three_minus_m3_empty,
   one_hundred_forty_five_plus_m1_empty,
   one_hundred_forty_five_minus_m1_empty,
   one_hundred_forty_five_plus_m2_empty,
   one_hundred_forty_five_minus_m2_empty,
   one_hundred_forty_five_plus_m3_empty,
   one_hundred_forty_five_minus_m3_empty,
   one_hundred_forty_seven_plus_m1_empty,
   one_hundred_forty_seven_minus_m1_empty,
   one_hundred_forty_seven_plus_m2_empty,
   one_hundred_forty_seven_minus_m2_empty,
   one_hundred_forty_seven_plus_m3_empty,
   one_hundred_forty_seven_minus_m3_empty,
   one_hundred_forty_nine_plus_m1_empty,
   one_hundred_forty_nine_minus_m1_empty,
   one_hundred_forty_nine_plus_m2_empty,
   one_hundred_forty_nine_minus_m2_empty,
   one_hundred_forty_nine_plus_m3_empty,
   one_hundred_forty_nine_minus_m3_empty,
   one_hundred_fifty_one_plus_m1_empty,
   one_hundred_fifty_one_minus_m1_empty,
   one_hundred_fifty_one_plus_m2_empty,
   one_hundred_fifty_one_minus_m2_empty,
   one_hundred_fifty_one_plus_m3_empty,
   one_hundred_fifty_one_minus_m3_empty⟩

end ThreeHundredFiveOddStepThirteenValleyCyclesZeroPNT

end
