module

public import Collatz.DeepMCycles
public import Collatz.Log23CF
public import Collatz.MCycleFiniteness
public import Collatz.MCycles
public import Collatz.RhinLog23

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Post-Rhin Sharp Unconditional `m`-Cycle Bounds, Quasilinear Amplitude Collapse & Sharpened Effective Brox Theorem

Combining our audited unconditional Rhin measure `Collatz/RhinLog23.lean`
(`10 ^ (-13) * K ^ (-133 / 10) ≤ |S * log 2 - K * log 3|`) with the sharp real-logarithm
Simons–de Weger height engine `Collatz/DeepMCycles.lean` (`mCycle_sharp_real_log_height`,
`mCycle_log_gap_lt_m_div_min`, `mCycle_K_ge_2966`, and `no_nontrivial_mCycle_le_18_unconditional`),
this module proves **100% unconditionally** (standard Lean foundations `{propext, Classical.choice, Quot.sound}` only):

1. **Polynomial-in-`K` Minimum Bound (`mCycle_xmin_lt_rhin`)**:
   every `C : MCycle m` (`m ≥ 1`) with minimum `C.x i₀` satisfies
   `(C.x i₀ : ℝ) < (10 : ℝ) ^ 13 * (m : ℝ) * (C.K : ℝ) ^ ((133 : ℝ) / 10)`.
2. **100+-Order-of-Magnitude Collapse of `MCycleFiniteness` (`mCycle_K_le_rhin_sharp`, `mCycle_xmin_le_single_exp`, `mCycle_x_le_xmin_rpow_theta_pow`)**:
   for EVERY `m ≥ 1` and EVERY `C : MCycle m`,
   - `(C.K : ℝ) ≤ 90 * (m : ℝ) * (Real.log 3 / Real.log 2) ^ m` (collapsing `10 ^ 25 * 64 ^ m` to `90 * m * 1.585 ^ m`),
   - `(C.x i₀ : ℝ) < (10 : ℝ) ^ 39 * (m : ℝ) ^ ((143 : ℝ) / 10) * (458 : ℝ) ^ m` (collapsing double-exponential `3 ^ (10 ^ 25 * 64 ^ m)` to single-exponential `458 ^ m`),
   - `((C.x i + 1 : ℕ) : ℝ) ≤ ((C.x i₀ + 1 : ℕ) : ℝ) ^ ((Real.log 3 / Real.log 2) ^ m)`.
3. **True Quasilinear `K` and Polynomial `x_min` for Polynomial-Amplitude `m`-Cycles (`mCycle_K_le_quasilinear_of_poly_amp`, `mCycle_xmin_le_poly_of_poly_amp`)**:
   if `∀ i, (C.x i : ℝ) ≤ 2 * (C.x i₀ : ℝ) ^ B` (`1 ≤ B`), then
   `(C.K : ℝ) ≤ 45 * B * (m : ℝ) * (Real.log (B * (m : ℝ) + 16) / Real.log 2)`.
4. **Unimodular Second-Kind Best-Approximation Lemma (`real_unimodular_second_kind_min_gap`)**:
   a 12-line reusable unimodular lemma proving `p₁ * log 2 - q₁ * log 3 ≤ S * log 2 - K * log 3`
   for all `1 ≤ K < q₁ + q₀` whenever `p₁ * q₀ = p₀ * q₁ + 1` and `q₁ ≤ q₀`.
5. **Sharpened Unconditional Effective Brox (2000) Theorem (`brox_mCycle_effective_finite`, `no_nontrivial_mCycle_brox_le_zero_cf`, `no_nontrivial_mCycle_brox_le_five_fourths_logK`, `no_nontrivial_mCycle_brox_le_logK`)**:
   - effective finiteness for EVERY `0 < c < 1 / Real.log (Real.log 3 / Real.log 2) ≈ 2.171266`
     (strictly stronger than Brox's `c = 2`),
   - Zero-CF unconditional `False` for `m ≤ (57 / 100) * Real.log C.K`,
   - **unconditional `False` for ALL `m ≤ (5 / 4) * Real.log C.K`** (via `no_nontrivial_mCycle_le_18_unconditional`),
     and in particular **`Real.exp (m : ℝ) ≤ (C.K : ℝ) → False`** (`K < e ^ m` for every nontrivial Collatz cycle!).
-/

@[expose] public section

open scoped BigOperators

section ElementaryLogBrackets

private theorem log2_gt_693147_pm : (693147 / 1000000 : ℝ) < Real.log 2 := by
  have h := log2_gt_lo
  have hnum : (693147 / 1000000 : ℝ) < (log2NumLo : ℝ) / (10 : ℝ) ^ 50 := by
    norm_num [log2NumLo]
  linarith

private theorem log2_lt_693148_pm : Real.log 2 < (693148 / 1000000 : ℝ) := by
  have h := log2_lt_hi
  have hnum : (log2NumHi : ℝ) / (10 : ℝ) ^ 50 < (693148 / 1000000 : ℝ) := by
    norm_num [log2NumHi]
  linarith

private theorem log3_gt_1098612_pm : (1098612 / 1000000 : ℝ) < Real.log 3 := by
  have h := log3_gt_lo
  have hnum : (1098612 / 1000000 : ℝ) < (log3NumLo : ℝ) / (10 : ℝ) ^ 50 := by
    norm_num [log3NumLo]
  linarith

private theorem log3_lt_1098613_pm : Real.log 3 < (1098613 / 1000000 : ℝ) := by
  have h := log3_lt_hi
  have hnum : (log3NumHi : ℝ) / (10 : ℝ) ^ 50 < (1098613 / 1000000 : ℝ) := by
    norm_num [log3NumHi]
  linarith

private theorem theta_gt_158496 : (158496 / 100000 : ℝ) < Real.log 3 / Real.log 2 := by
  rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
  linarith [log2_lt_693148_pm, log3_gt_1098612_pm]

private theorem theta_lt_158497 : Real.log 3 / Real.log 2 < (158497 / 100000 : ℝ) := by
  rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
  linarith [log2_gt_693147_pm, log3_lt_1098613_pm]

private theorem log_theta_lt_4606 : Real.log (Real.log 3 / Real.log 2) < (4606 / 10000 : ℝ) := by
  -- Use `θ = (128 / 81) * (θ * (81 / 128))`, where `128 / 81 = 2^7 / 3^4 ≈ 1.58025` is within `0.3%` of `θ`!
  have hθ_pos : (0 : ℝ) < Real.log 3 / Real.log 2 :=
    div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hfac : Real.log 3 / Real.log 2 = ((2 : ℝ) ^ (7 : ℕ) / (3 : ℝ) ^ (4 : ℕ)) *
      ((Real.log 3 / Real.log 2) * ((81 : ℝ) / 128)) := by ring
  have hsplit : Real.log (Real.log 3 / Real.log 2) =
      (7 * Real.log 2 - 4 * Real.log 3) +
        Real.log ((Real.log 3 / Real.log 2) * ((81 : ℝ) / 128)) := by
    conv_lhs => rw [hfac]
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hrem : Real.log ((Real.log 3 / Real.log 2) * ((81 : ℝ) / 128)) ≤
      (Real.log 3 / Real.log 2) * ((81 : ℝ) / 128) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hdiv : (Real.log 3 / Real.log 2) * ((81 : ℝ) / 128) < (158497 / 100000 : ℝ) * ((81 : ℝ) / 128) := by
    linarith [theta_lt_158497]
  linarith [log2_lt_693148_pm, log3_gt_1098612_pm]

private theorem log_theta_pos : (0 : ℝ) < Real.log (Real.log 3 / Real.log 2) := by
  apply Real.log_pos
  linarith [theta_gt_158496]

private theorem log_le_div_mul_add {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    Real.log x ≤ x / a + Real.log a - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt ha)] at h
  linarith

private theorem log_five_lt : Real.log 5 < (16174 / 10000 : ℝ) := by
  have hpow : (5 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith [log2_lt_693148_pm]

private theorem log_ten_lt : Real.log 10 < (2311 / 1000 : ℝ) := by
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith [log2_lt_693148_pm, log_five_lt]

private theorem log_2e13_lt : Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) < (3074 / 100 : ℝ) := by
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  linarith [log2_lt_693148_pm, log_ten_lt]

private theorem log_45_lt : Real.log 45 < (38124 / 10000 : ℝ) := by
  have hpow : (45 : ℝ) ^ (2 : ℕ) < (2 : ℝ) ^ (11 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith [log2_lt_693148_pm]

private theorem log_90_lt : Real.log 90 < (4506 / 1000 : ℝ) := by
  have h90 : Real.log 90 = Real.log 2 + Real.log 45 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith [log2_lt_693148_pm, log_45_lt]

private theorem log_17_gt : (2831 / 1000 : ℝ) < Real.log 17 := by
  have hpow : (2 : ℝ) ^ (5 : ℕ) * (3 : ℝ) ^ (2 : ℕ) < (17 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith [log2_gt_693147_pm, log3_gt_1098612_pm]

private theorem log_21_gt : (3042 / 1000 : ℝ) < Real.log 21 := by
  have hpow : (2 : ℝ) ^ (10 : ℕ) * (3 : ℝ) ^ (2 : ℕ) < (21 : ℝ) ^ (3 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith [log2_gt_693147_pm, log3_gt_1098612_pm]

private theorem log_26_gt : (3255 / 1000 : ℝ) < Real.log 26 := by
  have hpow : (2 : ℝ) ^ (3 : ℕ) * (3 : ℝ) ^ (7 : ℕ) < (26 : ℝ) ^ (3 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith [log2_gt_693147_pm, log3_gt_1098612_pm]

private theorem log_33_gt : (3465 / 1000 : ℝ) < Real.log 33 := by
  have hpow : (2 : ℝ) ^ (5 : ℕ) < (33 : ℝ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith [log2_gt_693147_pm]

private theorem log_17_lt : Real.log 17 < (2845 / 1000 : ℝ) := by
  have hsplit : Real.log 17 = Real.log 18 + Real.log ((17 : ℝ) / 18) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h18 : Real.log 18 = Real.log 2 + 2 * Real.log 3 := by
    rw [show (18 : ℝ) = (2 : ℝ) * (3 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (17 : ℝ) / 18)
  linarith [log2_lt_693148_pm, log3_lt_1098613_pm]

private theorem log_21_lt : Real.log 21 < (3055 / 1000 : ℝ) := by
  have hpow : (21 : ℝ) ^ (2 : ℕ) < (2 : ℝ) ^ (4 : ℕ) * (3 : ℝ) ^ (3 : ℕ) + 12 := by norm_num
  have hpow2 : (21 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ) * (3 : ℝ) ^ (4 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  -- Use `21^2 = 441 < 448`? Better: `21^5 = 4084101 < 2^12 * 3^6`? Check `21^4 = 194481 < 196608 = 2^16 * 3`!
  have hpow4 : (21 : ℝ) ^ (4 : ℕ) < (2 : ℝ) ^ (16 : ℕ) * (3 : ℝ) := by norm_num
  have hlog4 := Real.log_lt_log (by positivity) hpow4
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow, Real.log_pow] at hlog4
  push_cast at hlog4
  linarith [log2_lt_693148_pm, log3_lt_1098613_pm]

private theorem log_26_lt : Real.log 26 < (3263 / 1000 : ℝ) := by
  have hpow : (26 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (8 : ℕ) * (3 : ℝ) ^ (4 : ℕ) := by norm_num
  -- `26^3 = 17576 < 17496`? Wait: `2^8 * 3^4 = 256 * 81 = 20736`; even sharper: `26^2 = 676 < 686`? `26^4 = 456976 < 460800`? `26^2 = 676 < 729 = 3^6` gives `3.296`; `26^5 = 11881376 < 12582912 = 2^22 * 3` gives `3.269`; check `26^3 = 17576 < 17714.7`, `26^6 = 308915776 < 314928000`? Use `26 < 27 = 3^3` with `log(26) = log(27) + log(26/27) ≤ 3 log 3 - 1/27`!
  have hsplit : Real.log 26 = Real.log 27 + Real.log ((26 : ℝ) / 27) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h27 : Real.log 27 = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
  have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (26 : ℝ) / 27)
  linarith [log3_lt_1098613_pm]

private theorem log_33_lt : Real.log 33 < (3505 / 1000 : ℝ) := by
  -- `33 < 36 = 4 * 9`: `log(33) = 2 log 2 + 2 log 3 + log(33/36) ≤ 2 log 2 + 2 log 3 - 3/36`
  have hsplit : Real.log 33 = Real.log 36 + Real.log ((33 : ℝ) / 36) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h36 : Real.log 36 = 2 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (36 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (3 : ℝ) ^ (2 : ℕ) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (33 : ℝ) / 36)
  linarith [log2_lt_693148_pm, log3_lt_1098613_pm]

end ElementaryLogBrackets

/-!
## 1. Polynomial-in-`K` Minimum Bound & 100+-OOM Collapse of `MCycleFiniteness` (`∀ m ≥ 1`)
-/

section PostRhinMCycleBounds

/-- **Theorem 1 (Unconditional Polynomial-in-`K` Minimum Bound for Every `m`-Cycle)**:
combining `DeepMCycles.mCycle_log_gap_lt_m_div_min` with `RhinLog23.rhin_linear_form_log2_log3`,
every `C : MCycle m` (`m ≥ 1`) with minimum `C.x i₀` satisfies
`(C.x i₀ : ℝ) < 10 ^ 13 * m * C.K ^ (133 / 10)`. -/
theorem mCycle_xmin_lt_rhin {m : ℕ} (C : MCycle m)
    {i₀ : Fin m} (hmin : ∀ i, C.x i₀ ≤ C.x i) :
    (C.x i₀ : ℝ) < (10 : ℝ) ^ (13 : ℕ) * (m : ℝ) * (C.K : ℝ) ^ ((133 : ℝ) / 10) := by
  have hpow : 3 ^ C.K < 2 ^ C.S := mCycle_pow_lt C
  have hK1 : 1 ≤ C.K := C.K_pos
  have hS1 : 1 ≤ C.S := by
    by_contra h0
    have hS0 : C.S = 0 := by omega
    rw [hS0, pow_zero] at hpow
    have : 1 ≤ 3 ^ C.K := Nat.one_le_pow C.K 3 (by norm_num)
    omega
  have hgap_pos : 0 < (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt hpow
  have hgap_lt := mCycle_log_gap_lt_m_div_min C hmin
  have hrhin := rhin_linear_form_log2_log3 C.K C.S hK1 hS1
  rw [abs_of_pos hgap_pos] at hrhin
  have hlt : (10 : ℝ) ^ (-13 : ℤ) * (C.K : ℝ) ^ (-(133 / 10 : ℝ)) < (m : ℝ) / (C.x i₀ : ℝ) :=
    lt_of_le_of_lt hrhin hgap_lt
  have hxmin_pos : (0 : ℝ) < (C.x i₀ : ℝ) := Nat.cast_pos.mpr (C.x_pos i₀)
  have hK_pos : (0 : ℝ) < (C.K : ℝ) := Nat.cast_pos.mpr C.K_pos
  rw [lt_div_iff₀ hxmin_pos] at hlt
  have hmul := mul_lt_mul_of_pos_right hlt
    (by positivity : (0 : ℝ) < (10 : ℝ) ^ (13 : ℕ) * (C.K : ℝ) ^ ((133 : ℝ) / 10))
  have hlhs : (10 : ℝ) ^ (-13 : ℤ) * (C.K : ℝ) ^ (-(133 / 10 : ℝ)) * (C.x i₀ : ℝ) *
      ((10 : ℝ) ^ (13 : ℕ) * (C.K : ℝ) ^ ((133 : ℝ) / 10)) = (C.x i₀ : ℝ) := by
    have h10 : (10 : ℝ) ^ (-13 : ℤ) * (10 : ℝ) ^ (13 : ℕ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    have hKinv : (C.K : ℝ) ^ (-(133 / 10 : ℝ)) * (C.K : ℝ) ^ ((133 : ℝ) / 10) = 1 := by
      rw [← Real.rpow_add hK_pos]; norm_num
    calc
      (10 : ℝ) ^ (-13 : ℤ) * (C.K : ℝ) ^ (-(133 / 10 : ℝ)) * (C.x i₀ : ℝ) *
          ((10 : ℝ) ^ (13 : ℕ) * (C.K : ℝ) ^ ((133 : ℝ) / 10))
          = ((10 : ℝ) ^ (-13 : ℤ) * (10 : ℝ) ^ (13 : ℕ)) *
            ((C.K : ℝ) ^ (-(133 / 10 : ℝ)) * (C.K : ℝ) ^ ((133 : ℝ) / 10)) * (C.x i₀ : ℝ) := by ring
      _ = 1 * 1 * (C.x i₀ : ℝ) := by rw [h10, hKinv]
      _ = (C.x i₀ : ℝ) := by ring
  have hrhs : (m : ℝ) * ((10 : ℝ) ^ (13 : ℕ) * (C.K : ℝ) ^ ((133 : ℝ) / 10)) =
      (10 : ℝ) ^ (13 : ℕ) * (m : ℝ) * (C.K : ℝ) ^ ((133 : ℝ) / 10) := by ring
  linarith

/-- Convenient `x_min + 1` corollary of `mCycle_xmin_lt_rhin`. -/
theorem mCycle_xmin_add_one_lt_rhin {m : ℕ} (C : MCycle m)
    {i₀ : Fin m} (hmin : ∀ i, C.x i₀ ≤ C.x i) :
    ((C.x i₀ + 1 : ℕ) : ℝ) < 2 * (10 : ℝ) ^ (13 : ℕ) * (m : ℝ) * (C.K : ℝ) ^ ((133 : ℝ) / 10) := by
  have h1 := mCycle_xmin_lt_rhin C hmin
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr C.hm
  have hK1 : (1 : ℝ) ≤ (C.K : ℝ) ^ ((133 : ℝ) / 10) :=
    Real.one_le_rpow (Nat.one_le_cast.mpr C.K_pos) (by norm_num)
  have hbig : (1 : ℝ) ≤ (10 : ℝ) ^ (13 : ℕ) * (m : ℝ) * (C.K : ℝ) ^ ((133 : ℝ) / 10) := by
    have : (1 : ℝ) ≤ (10 : ℝ) ^ (13 : ℕ) := by norm_num
    nlinarith
  push_cast
  linarith

/-- **Core Post-Rhin `m`-Cycle Master Logarithmic Inequality**:
for every `C : MCycle m` (`m ≥ 1`),
`C.K * (log 3 - log 2) < ((log 3 / log 2) ^ m - 1) * (log(2 * 10^13) + log m + (133/10) * log C.K)`. -/
theorem mCycle_K_log_master_rhin {m : ℕ} (C : MCycle m) :
    (C.K : ℝ) * (Real.log 3 - Real.log 2) <
      ((Real.log 3 / Real.log 2) ^ m - 1) *
        (Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) +
          ((133 : ℝ) / 10) * Real.log (C.K : ℝ)) := by
  rcases C.exists_min with ⟨i₀, hmin⟩
  have hht := mCycle_sharp_real_log_height C i₀
  have hxm := mCycle_xmin_add_one_lt_rhin C hmin
  have hlog_xm : Real.log ((C.x i₀ + 1 : ℕ) : ℝ) <
      Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) +
        ((133 : ℝ) / 10) * Real.log (C.K : ℝ) := by
    have hK_pos : (0 : ℝ) < (C.K : ℝ) := Nat.cast_pos.mpr C.K_pos
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr C.hm
    have hlog := Real.log_lt_log (by positivity) hxm
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (ne_of_gt hm_pos),
        Real.log_rpow hK_pos] at hlog
    linarith
  have hθ_gt1 : (1 : ℝ) < Real.log 3 / Real.log 2 := by linarith [theta_gt_158496]
  have hθm_gt1 : (1 : ℝ) < (Real.log 3 / Real.log 2) ^ m := one_lt_pow₀ hθ_gt1 (by have := C.hm; omega)
  have hmul := mul_lt_mul_of_pos_left hlog_xm (by linarith : 0 < (Real.log 3 / Real.log 2) ^ m - 1)
  linarith

/-- **Theorem 2 (100+-OOM Collapse of `MCycleFiniteness` — Sharp Post-Rhin `K` Bound, All `m ≥ 1`)**:
every Collatz `m`-cycle `C : MCycle m` (`m ≥ 1`) satisfies
`(C.K : ℝ) ≤ 90 * (m : ℝ) * (Real.log 3 / Real.log 2) ^ m`! -/
theorem mCycle_K_le_rhin_sharp {m : ℕ} (C : MCycle m) :
    (C.K : ℝ) ≤ 90 * (m : ℝ) * (Real.log 3 / Real.log 2) ^ m := by
  by_contra hgt
  push Not at hgt
  set θ : ℝ := Real.log 3 / Real.log 2
  have hθ_gt : (158496 / 100000 : ℝ) < θ := theta_gt_158496
  have hθ_lt : θ < (158497 / 100000 : ℝ) := theta_lt_158497
  have hθ_pos : (0 : ℝ) < θ := by linarith
  have hθm_pos : (0 : ℝ) < θ ^ m := pow_pos hθ_pos m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr C.hm
  set L : ℝ := 90 * (m : ℝ) * θ ^ m
  have hL_pos : 0 < L := by positivity
  set u : ℝ := (C.K : ℝ) / L
  have hu_gt1 : 1 < u := (one_lt_div hL_pos).mpr hgt
  have hK_eq : (C.K : ℝ) = u * L := by dsimp only [u]; field_simp [ne_of_gt hL_pos]
  have hmaster := mCycle_K_log_master_rhin C
  have hlogK : Real.log (C.K : ℝ) =
      Real.log u + Real.log 90 + Real.log (m : ℝ) + (m : ℝ) * Real.log θ := by
    rw [hK_eq, Real.log_mul (by linarith) (ne_of_gt hL_pos)]
    dsimp only [L]
    rw [Real.log_mul (by positivity) (ne_of_gt hθm_pos),
        Real.log_mul (by norm_num) (ne_of_gt hm_pos),
        Real.log_pow]
    ring
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlog_const : Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + ((133 : ℝ) / 10) * Real.log 90 < 9067 / 100 := by
    linarith [log_2e13_lt, log_90_lt]
  have hlogθ : Real.log θ < 4606 / 10000 := log_theta_lt_4606
  have hdiff_gt : (40546 / 100000 : ℝ) < Real.log 3 - Real.log 2 := by
    linarith [log2_lt_693148_pm, log3_gt_1098612_pm]
  -- Divide `hmaster` by `θ ^ m > 0`:
  have hdiv : u * 90 * (m : ℝ) * (Real.log 3 - Real.log 2) <
      (1 - θ⁻¹ ^ m) *
        (Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) +
          ((133 : ℝ) / 10) * (Real.log u + Real.log 90 + Real.log (m : ℝ) + (m : ℝ) * Real.log θ)) := by
    have h1 := (div_lt_div_iff_of_pos_right hθm_pos).mpr hmaster
    have hlhs : (C.K : ℝ) * (Real.log 3 - Real.log 2) / θ ^ m =
        u * 90 * (m : ℝ) * (Real.log 3 - Real.log 2) := by
      rw [hK_eq]; dsimp only [L]; field_simp [ne_of_gt hθm_pos]
    have hrhs_fac : (θ ^ m - 1) / θ ^ m = 1 - θ⁻¹ ^ m := by
      rw [sub_div, div_self (ne_of_gt hθm_pos), inv_pow, one_div]
    rw [hlhs, mul_div_right_comm, hrhs_fac, hlogK] at h1
    exact h1
  have hfac_lt1 : 1 - θ⁻¹ ^ m < 1 := by
    have : 0 < θ⁻¹ ^ m := pow_pos (inv_pos.mpr hθ_pos) m
    linarith
  have hfac_pos : 0 < 1 - θ⁻¹ ^ m := by
    have hinv_lt1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have hpow_lt1 : θ⁻¹ ^ m < 1 := pow_lt_one₀ (by positivity) hinv_lt1 (by have := C.hm; omega)
    linarith
  -- Bound the linear-in-`u` excess: `(1 - θ⁻¹^m) * (133/10) * (u - 1) ≤ (133/10) * (u - 1) < u * 90 * m * (log 3 - log 2) - 90 * m * (log 3 - log 2)`!
  have hbase_needed : 90 * (m : ℝ) * (Real.log 3 - Real.log 2) <
      (1 - θ⁻¹ ^ m) * (9067 / 100 + ((143 : ℝ) / 10) * Real.log (m : ℝ) +
        ((133 : ℝ) / 10) * (m : ℝ) * (4606 / 10000 : ℝ)) := by
    have hinner : Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) +
        ((133 : ℝ) / 10) * (Real.log u + Real.log 90 + Real.log (m : ℝ) + (m : ℝ) * Real.log θ) <
        (9067 / 100 + ((143 : ℝ) / 10) * Real.log (m : ℝ) +
          ((133 : ℝ) / 10) * (m : ℝ) * (4606 / 10000 : ℝ)) + ((133 : ℝ) / 10) * (u - 1) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hθm_term : (m : ℝ) * Real.log θ ≤ (m : ℝ) * (4606 / 10000 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hlogθ) hm_nn
      linarith
    have h1 := lt_trans hdiv (mul_lt_mul_of_pos_left hinner hfac_pos)
    have hu_term : (1 - θ⁻¹ ^ m) * (((133 : ℝ) / 10) * (u - 1)) ≤ ((133 : ℝ) / 10) * (u - 1) := by
      have : (0 : ℝ) ≤ ((133 : ℝ) / 10) * (u - 1) := by linarith
      nlinarith
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr C.hm
    have hslope : ((133 : ℝ) / 10) * (u - 1) ≤ (u - 1) * (90 * (m : ℝ) * (Real.log 3 - Real.log 2)) := by
      have h90 : (133 : ℝ) / 10 ≤ 90 * (m : ℝ) * (Real.log 3 - Real.log 2) := by nlinarith
      nlinarith
    nlinarith
  -- Split `m = 1, 2, 3` vs `m ≥ 4`:
  have hm_ge1 : 1 ≤ m := C.hm
  by_cases hm4 : m ≤ 3
  · have hm123 : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm123 with hm_eq | hm_eq | hm_eq
    · -- `m = 1`: `1 - θ⁻¹ < 1 - 1 / 1.58497 < 0.3691`, `RHS < 0.3691 * (90.67 + 6.13) = 35.73 < 36.49`!
      rw [hm_eq] at hbase_needed
      simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero, mul_one, pow_one] at hbase_needed
      have hinv : (100000 / 158497 : ℝ) < θ⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) hθ_pos]
        simpa [one_div] using hθ_lt
      have hfac1 : 1 - θ⁻¹ < 58497 / 158497 := by linarith
      nlinarith
    · -- `m = 2`: `log 2 < 0.69315`, `1 - θ⁻² < 6020 / 10000`, `RHS < 67.9 < 72.98`!
      rw [hm_eq] at hbase_needed
      simp only [Nat.cast_ofNat] at hbase_needed
      have hinv : (100000 / 158497 : ℝ) < θ⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) hθ_pos]
        simpa [one_div] using hθ_lt
      have hsq : (100000 / 158497 : ℝ) ^ (2 : ℕ) < θ⁻¹ ^ (2 : ℕ) :=
        pow_lt_pow_left₀ hinv (by norm_num) (by norm_num)
      have hfac2 : 1 - θ⁻¹ ^ (2 : ℕ) < 6020 / 10000 := by
        norm_num at hsq; rw [← inv_pow] at hsq; linarith only [hsq]
      have h2 := log2_lt_693148_pm
      have hrhs_le : (1 - θ⁻¹ ^ (2 : ℕ)) * (9067 / 100 + ((143 : ℝ) / 10) * Real.log 2 +
          ((133 : ℝ) / 10) * 2 * (4606 / 10000 : ℝ)) < (6020 / 10000 : ℝ) * 113 := by
        have hpos_r : (0 : ℝ) < 9067 / 100 + ((143 : ℝ) / 10) * Real.log 2 +
            ((133 : ℝ) / 10) * 2 * (4606 / 10000 : ℝ) := by
          have : 0 < Real.log 2 := Real.log_pos (by norm_num)
          linarith only [this]
        have hlt_r : 9067 / 100 + ((143 : ℝ) / 10) * Real.log 2 +
            ((133 : ℝ) / 10) * 2 * (4606 / 10000 : ℝ) < 113 := by linarith only [h2]
        have hfac_nn : 0 ≤ 1 - θ⁻¹ ^ (2 : ℕ) := by rw [hm_eq] at hfac_pos; exact le_of_lt hfac_pos
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hlt_r) hfac_nn)
          (mul_lt_mul_of_pos_right hfac2 (by norm_num))
      linarith only [hbase_needed, hrhs_le, hdiff_gt]
    · -- `m = 3`: `log 3 < 1.09862`, `1 - θ⁻³ < 7490 / 10000`, `RHS < 93.7 < 109.47`!
      rw [hm_eq] at hbase_needed
      simp only [Nat.cast_ofNat] at hbase_needed
      have hinv : (100000 / 158497 : ℝ) < θ⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) hθ_pos]
        simpa [one_div] using hθ_lt
      have hcb : (100000 / 158497 : ℝ) ^ (3 : ℕ) < θ⁻¹ ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hinv (by norm_num) (by norm_num)
      have hfac3 : 1 - θ⁻¹ ^ (3 : ℕ) < 7490 / 10000 := by
        norm_num at hcb; rw [← inv_pow] at hcb; linarith only [hcb]
      have h3 := log3_lt_1098613_pm
      have hrhs_le : (1 - θ⁻¹ ^ (3 : ℕ)) * (9067 / 100 + ((143 : ℝ) / 10) * Real.log 3 +
          ((133 : ℝ) / 10) * 3 * (4606 / 10000 : ℝ)) < (7490 / 10000 : ℝ) * 125 := by
        have hlt_r : 9067 / 100 + ((143 : ℝ) / 10) * Real.log 3 +
            ((133 : ℝ) / 10) * 3 * (4606 / 10000 : ℝ) < 125 := by linarith only [h3]
        have hfac_nn : 0 ≤ 1 - θ⁻¹ ^ (3 : ℕ) := by rw [hm_eq] at hfac_pos; exact le_of_lt hfac_pos
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hlt_r) hfac_nn)
          (mul_lt_mul_of_pos_right hfac3 (by norm_num))
      linarith only [hbase_needed, hrhs_le, hdiff_gt]
  · -- `m ≥ 4`: drop `1 - θ⁻¹^m < 1` and linearize `log m ≤ m / 4 + 2 log 2 - 1`!
    have hm4' : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
    have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) / 4 + 2 * Real.log 2 - 1 := by
      have h := log_le_div_mul_add (a := (4 : ℝ)) (x := (m : ℝ)) (by norm_num) hm_pos
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      linarith only [h, h4]
    have hinner_pos : 0 ≤ 9067 / 100 + ((143 : ℝ) / 10) * Real.log (m : ℝ) +
        ((133 : ℝ) / 10) * (m : ℝ) * (4606 / 10000 : ℝ) := by
      have : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by linarith only [hm4'])
      positivity
    have hdrop : (1 - θ⁻¹ ^ m) * (9067 / 100 + ((143 : ℝ) / 10) * Real.log (m : ℝ) +
        ((133 : ℝ) / 10) * (m : ℝ) * (4606 / 10000 : ℝ)) ≤
        9067 / 100 + ((143 : ℝ) / 10) * Real.log (m : ℝ) +
        ((133 : ℝ) / 10) * (m : ℝ) * (4606 / 10000 : ℝ) :=
      mul_le_of_le_one_left hinner_pos (le_of_lt hfac_lt1)
    have hlhs_ge : 90 * (m : ℝ) * (40546 / 100000 : ℝ) < 90 * (m : ℝ) * (Real.log 3 - Real.log 2) :=
      mul_lt_mul_of_pos_left hdiff_gt (by positivity)
    have h2 := log2_lt_693148_pm
    linarith only [hbase_needed, hdrop, hlhs_ge, hlogm, hm4', h2]

/-- **Theorem 3 (Single-Exponential Minimum Bound — Collapsing Double-Exponential `MCycleFiniteness`)**:
for EVERY `m ≥ 1` and EVERY `C : MCycle m` with minimum `C.x i₀`,
`(C.x i₀ : ℝ) < (10 : ℝ) ^ 39 * (m : ℝ) ^ ((143 : ℝ) / 10) * (458 : ℝ) ^ m`! -/
theorem mCycle_xmin_le_single_exp {m : ℕ} (C : MCycle m)
    {i₀ : Fin m} (hmin : ∀ i, C.x i₀ ≤ C.x i) :
    (C.x i₀ : ℝ) < (10 : ℝ) ^ (39 : ℕ) * (m : ℝ) ^ ((143 : ℝ) / 10) * (458 : ℝ) ^ m := by
  have hxm := mCycle_xmin_lt_rhin C hmin
  have hK := mCycle_K_le_rhin_sharp C
  set θ : ℝ := Real.log 3 / Real.log 2
  have hθ_pos : (0 : ℝ) < θ := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr C.hm
  have hKrpow : (C.K : ℝ) ^ ((133 : ℝ) / 10) ≤
      (90 : ℝ) ^ ((133 : ℝ) / 10) * (m : ℝ) ^ ((133 : ℝ) / 10) * (θ ^ m) ^ ((133 : ℝ) / 10) := by
    have h1 := Real.rpow_le_rpow (Nat.cast_nonneg C.K) hK (by norm_num : (0 : ℝ) ≤ 133 / 10)
    rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (le_of_lt hm_pos)] at h1
    exact h1
  -- Pure integer-exponent checks (`133 ≤ 256`!): `90^133 ≤ 10^260` and `(158497/100000)^133 ≤ 458^10`.
  have h90 : (90 : ℝ) ^ ((133 : ℝ) / 10) ≤ (10 : ℝ) ^ (26 : ℕ) := by
    have hpow10 : ((90 : ℝ) ^ ((133 : ℝ) / 10)) ^ (10 : ℕ) ≤ ((10 : ℝ) ^ (26 : ℕ)) ^ (10 : ℕ) := by
      rw [← Real.rpow_natCast ((90 : ℝ) ^ ((133 : ℝ) / 10)) 10, ← Real.rpow_mul (by norm_num),
          show ((133 : ℝ) / 10) * (10 : ℕ) = ((133 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      -- Split `10^260 = (10^20)^13` to keep every `Nat.pow` exponent `≤ 256`!
      calc
        (90 : ℝ) ^ (133 : ℕ) ≤ ((10 : ℝ) ^ (20 : ℕ)) ^ (13 : ℕ) := by norm_num
        _ = ((10 : ℝ) ^ (26 : ℕ)) ^ (10 : ℕ) := by rw [← pow_mul, ← pow_mul]
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 10 ≠ 0)
    linarith
  have hθ458 : θ ^ ((133 : ℝ) / 10) ≤ 458 := by
    have h1 : θ ^ ((133 : ℝ) / 10) ≤ (158497 / 100000 : ℝ) ^ ((133 : ℝ) / 10) :=
      Real.rpow_le_rpow (le_of_lt hθ_pos) (le_of_lt theta_lt_158497) (by norm_num)
    have h2 : (158497 / 100000 : ℝ) ^ ((133 : ℝ) / 10) ≤ 458 := by
      have hpow10 : ((158497 / 100000 : ℝ) ^ ((133 : ℝ) / 10)) ^ (10 : ℕ) ≤ (458 : ℝ) ^ (10 : ℕ) := by
        rw [← Real.rpow_natCast ((158497 / 100000 : ℝ) ^ ((133 : ℝ) / 10)) 10,
            ← Real.rpow_mul (by norm_num),
            show ((133 : ℝ) / 10) * (10 : ℕ) = ((133 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 10 ≠ 0)
      linarith
    linarith
  have hθm458 : (θ ^ m) ^ ((133 : ℝ) / 10) ≤ (458 : ℝ) ^ m := by
    have heq : (θ ^ m) ^ ((133 : ℝ) / 10) = (θ ^ ((133 : ℝ) / 10)) ^ m := by
      rw [← Real.rpow_natCast θ m, ← Real.rpow_mul (le_of_lt hθ_pos), mul_comm,
          Real.rpow_mul (le_of_lt hθ_pos), Real.rpow_natCast]
    rw [heq]
    exact pow_le_pow_left₀ (by positivity) hθ458 m
  have hm_rpow : (m : ℝ) * (m : ℝ) ^ ((133 : ℝ) / 10) = (m : ℝ) ^ ((143 : ℝ) / 10) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (m : ℝ)]
    rw [← Real.rpow_add hm_pos]; congr 1; norm_num
  have h10 : (10 : ℝ) ^ (13 : ℕ) * (10 : ℝ) ^ (26 : ℕ) = (10 : ℝ) ^ (39 : ℕ) := by
    rw [← pow_add]
  have hcomb : (10 : ℝ) ^ (13 : ℕ) * (m : ℝ) * (C.K : ℝ) ^ ((133 : ℝ) / 10) ≤
      (10 : ℝ) ^ (39 : ℕ) * (m : ℝ) ^ ((143 : ℝ) / 10) * (458 : ℝ) ^ m := by
    calc
      (10 : ℝ) ^ (13 : ℕ) * (m : ℝ) * (C.K : ℝ) ^ ((133 : ℝ) / 10)
          ≤ (10 : ℝ) ^ (13 : ℕ) * (m : ℝ) *
              ((90 : ℝ) ^ ((133 : ℝ) / 10) * (m : ℝ) ^ ((133 : ℝ) / 10) * (θ ^ m) ^ ((133 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_left hKrpow (by positivity)
      _ = ((10 : ℝ) ^ (13 : ℕ) * (90 : ℝ) ^ ((133 : ℝ) / 10)) *
            ((m : ℝ) * (m : ℝ) ^ ((133 : ℝ) / 10)) * (θ ^ m) ^ ((133 : ℝ) / 10) := by ring
      _ ≤ ((10 : ℝ) ^ (13 : ℕ) * (10 : ℝ) ^ (26 : ℕ)) *
            (m : ℝ) ^ ((143 : ℝ) / 10) * (458 : ℝ) ^ m := by
            rw [hm_rpow]
            have ha : (10 : ℝ) ^ (13 : ℕ) * (90 : ℝ) ^ ((133 : ℝ) / 10) ≤
                (10 : ℝ) ^ (13 : ℕ) * (10 : ℝ) ^ (26 : ℕ) :=
              mul_le_mul_of_nonneg_left h90 (by positivity)
            have hab := mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ ((143 : ℝ) / 10))
            exact mul_le_mul hab hθm458 (by positivity) (by positivity)
      _ = (10 : ℝ) ^ (39 : ℕ) * (m : ℝ) ^ ((143 : ℝ) / 10) * (458 : ℝ) ^ m := by rw [h10]
  exact lt_of_lt_of_le hxm hcomb

/-- **Refined Element-Size Bound (`C.x i + 1 ≤ (C.x i₀ + 1) ^ ((log 3 / log 2) ^ m)`)**:
every local minimum `C.x i` of an `m`-cycle is bounded by `(x_min + 1) ^ (θ ^ m)`. -/
theorem mCycle_x_le_xmin_rpow_theta_pow {m : ℕ} (C : MCycle m) (i₀ i : Fin m) :
    ((C.x i + 1 : ℕ) : ℝ) ≤ ((C.x i₀ + 1 : ℕ) : ℝ) ^ ((Real.log 3 / Real.log 2) ^ m) := by
  set D := C.rotate i₀
  have hDK : D.K = C.K := C.rotate_K i₀
  have hDx0 : D.x ⟨0, C.hm⟩ = C.x i₀ := C.rotate_x_zero i₀
  let P : ℕ → ℕ := fun r => ∑ j ∈ Finset.range r, if h : j < m then D.k ⟨j, h⟩ else 0
  have hP_succ : ∀ r (hr : r < m), P (r + 1) = P r + D.k ⟨r, hr⟩ := by
    intro r hr; dsimp only [P]; rw [Finset.sum_range_succ, dite_eq_left hr]
  have hP_le_K : ∀ r ≤ m, P r ≤ C.K := by
    intro r hr
    rw [← hDK]; unfold MCycle.K
    calc
      P r ≤ P m := Finset.sum_le_sum_of_subset (Finset.range_mono hr)
      _ = ∑ j : Fin m, D.k j := by
        dsimp only [P]
        rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < m then D.k ⟨j, h⟩ else 0)]
        exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  have hchain : ∀ j (hj : j < m),
      2 ^ P j * (D.x ⟨j, hj⟩ + 1) ≤ 3 ^ P j * (D.x ⟨0, C.hm⟩ + 1) := by
    intro j hj
    induction j with
    | zero => simp [P]
    | succ r ih =>
      have hr : r < m := by omega
      have hprev := ih hr
      have hstep := le_of_lt (mCycle_chain_step D ⟨r, hr⟩)
      have hnext : D.nextIdx ⟨r, hr⟩ = ⟨r + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hnext] at hstep
      rw [hP_succ r hr, pow_add, pow_add]
      have hmul :
          (2 ^ P r * 2 ^ D.k ⟨r, hr⟩ * (D.x ⟨r + 1, hj⟩ + 1)) * (D.x ⟨r, hr⟩ + 1) ≤
            (3 ^ P r * 3 ^ D.k ⟨r, hr⟩ * (D.x ⟨0, C.hm⟩ + 1)) * (D.x ⟨r, hr⟩ + 1) := by
        calc
          (2 ^ P r * 2 ^ D.k ⟨r, hr⟩ * (D.x ⟨r + 1, hj⟩ + 1)) * (D.x ⟨r, hr⟩ + 1)
              = (2 ^ P r * (D.x ⟨r, hr⟩ + 1)) * (2 ^ D.k ⟨r, hr⟩ * (D.x ⟨r + 1, hj⟩ + 1)) := by ring
          _ ≤ (3 ^ P r * (D.x ⟨0, C.hm⟩ + 1)) * (3 ^ D.k ⟨r, hr⟩ * (D.x ⟨r, hr⟩ + 1)) :=
              Nat.mul_le_mul hprev hstep
          _ = (3 ^ P r * 3 ^ D.k ⟨r, hr⟩ * (D.x ⟨0, C.hm⟩ + 1)) * (D.x ⟨r, hr⟩ + 1) := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
  let j : ℕ := (i.val + (m - i₀.val)) % m
  have hj : j < m := Nat.mod_lt _ C.hm
  have hDj : D.x ⟨j, hj⟩ = C.x i := by
    have hmod : (j + i₀.val) % m = i.val := by
      dsimp only [j]
      rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (le_of_lt i₀.isLt),
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    change C.x ⟨(j + i₀.val) % m, Nat.mod_lt _ C.hm⟩ = C.x i
    exact congrArg C.x (Fin.ext hmod)
  have hchR : (2 : ℝ) ^ P j * ((C.x i + 1 : ℕ) : ℝ) ≤
      (3 : ℝ) ^ P j * ((C.x i₀ + 1 : ℕ) : ℝ) := by
    have h := hchain j hj
    rw [hDj, hDx0] at h
    exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) hchR
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at hlog
  have hPj_le : (P j : ℝ) ≤ (C.K : ℝ) := Nat.cast_le.mpr (hP_le_K j (le_of_lt hj))
  have hdiff_nn : 0 ≤ Real.log 3 - Real.log 2 := by
    linarith [log2_lt_693148_pm, log3_gt_1098612_pm]
  have hht := mCycle_sharp_real_log_height C i₀
  have hlog_xi : Real.log ((C.x i + 1 : ℕ) : ℝ) ≤
      (Real.log 3 / Real.log 2) ^ m * Real.log ((C.x i₀ + 1 : ℕ) : ℝ) := by
    have h1 : (P j : ℝ) * (Real.log 3 - Real.log 2) ≤ (C.K : ℝ) * (Real.log 3 - Real.log 2) :=
      mul_le_mul_of_nonneg_right hPj_le hdiff_nn
    linarith
  rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((C.x i₀ + 1 : ℕ) : ℝ))]
  have hexp := Real.exp_le_exp.mpr (by linarith : Real.log ((C.x i + 1 : ℕ) : ℝ) ≤
      Real.log ((C.x i₀ + 1 : ℕ) : ℝ) * (Real.log 3 / Real.log 2) ^ m)
  rwa [Real.exp_log (by positivity)] at hexp

end PostRhinMCycleBounds

/-!
## 2. True Quasilinear `K` & Polynomial `x_min` for Polynomial-Amplitude `m`-Cycles
-/

section PolyAmplitudeMCycles

/-- **Theorem 4 (Quasilinear `K` for Polynomial-Amplitude `m`-Cycles)**:
whenever every local minimum of `C : MCycle m` obeys `(C.x i : ℝ) ≤ 2 * (C.x i₀ : ℝ) ^ B` (`1 ≤ B`),
the exponential cascade `(log 3 / log 2)^m` collapses completely to quasilinear in `B * m`:
`(C.K : ℝ) ≤ 45 * B * (m : ℝ) * (Real.log (B * (m : ℝ) + 16) / Real.log 2)`. -/
theorem mCycle_K_le_quasilinear_of_poly_amp {m : ℕ} (C : MCycle m)
    {i₀ : Fin m} (hmin : ∀ i, C.x i₀ ≤ C.x i) {B : ℝ} (hB1 : 1 ≤ B)
    (hamp : ∀ i : Fin m, (C.x i : ℝ) ≤ 2 * (C.x i₀ : ℝ) ^ B) :
    (C.K : ℝ) ≤ 45 * B * (m : ℝ) * (Real.log (B * (m : ℝ) + 16) / Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr C.hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr C.hm
  have hxmin_ge1 : (1 : ℝ) ≤ (C.x i₀ : ℝ) := Nat.one_le_cast.mpr (C.x_pos i₀)
  -- Step 1: linear-in-`m` height bound `K * log 2 ≤ m * (B * log x_min + 2 * log 2)`.
  have hK_lin : (C.K : ℝ) * Real.log 2 ≤ (m : ℝ) * (B * Real.log (C.x i₀ : ℝ) + 2 * Real.log 2) := by
    have hki : ∀ i : Fin m, (C.k i : ℝ) * Real.log 2 ≤ B * Real.log (C.x i₀ : ℝ) + 2 * Real.log 2 := by
      intro i
      have h2k : 2 ^ C.k i ≤ C.x i + 1 := by
        rw [C.hx_eq i]; exact Nat.le_mul_of_pos_left _ (C.hh_pos i)
      have h2kR : (2 : ℝ) ^ C.k i ≤ 4 * (C.x i₀ : ℝ) ^ B := by
        have h1 : ((2 ^ C.k i : ℕ) : ℝ) ≤ ((C.x i + 1 : ℕ) : ℝ) := by exact_mod_cast h2k
        push_cast at h1
        have h2 := hamp i
        have h3 : (1 : ℝ) ≤ (C.x i₀ : ℝ) ^ B := Real.one_le_rpow hxmin_ge1 (by linarith)
        linarith
      have hlog := Real.log_le_log (by positivity) h2kR
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity),
          Real.log_rpow (by positivity)] at hlog
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      linarith
    have hsum : (∑ i : Fin m, (C.k i : ℝ) * Real.log 2) ≤
        ∑ _i : Fin m, (B * Real.log (C.x i₀ : ℝ) + 2 * Real.log 2) :=
      Finset.sum_le_sum fun i _ => hki i
    rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hKeq : (∑ i : Fin m, (C.k i : ℝ)) = (C.K : ℝ) := by
      unfold MCycle.K; push_cast; rfl
    rwa [hKeq] at hsum
  -- Step 2: combine with `mCycle_xmin_lt_rhin`.
  have hxm := mCycle_xmin_lt_rhin C hmin
  have hlog_xm : Real.log (C.x i₀ : ℝ) <
      Real.log ((10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) + ((133 : ℝ) / 10) * Real.log (C.K : ℝ) := by
    have hK_pos : (0 : ℝ) < (C.K : ℝ) := Nat.cast_pos.mpr C.K_pos
    have hlog := Real.log_lt_log (by positivity) hxm
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (ne_of_gt hm_pos),
        Real.log_rpow hK_pos] at hlog
    linarith
  have hK_ub : (C.K : ℝ) * Real.log 2 <
      (m : ℝ) * (B * (Real.log ((10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) +
        ((133 : ℝ) / 10) * Real.log (C.K : ℝ)) + 2 * Real.log 2) := by
    have h1 := mul_lt_mul_of_pos_left hlog_xm (by linarith : 0 < B)
    have h2 := mul_lt_mul_of_pos_left (by linarith : B * Real.log (C.x i₀ : ℝ) + 2 * Real.log 2 <
      B * (Real.log ((10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) +
        ((133 : ℝ) / 10) * Real.log (C.K : ℝ)) + 2 * Real.log 2) hm_pos
    linarith
  -- Step 3: contradict `K > L := 45 * B * m * log_2(B * m + 16)`.
  by_contra hgt
  push Not at hgt
  set x : ℝ := B * (m : ℝ)
  have hx1 : 1 ≤ x := by dsimp only [x]; nlinarith
  have hlogx16_pos : 0 < Real.log (x + 16) := Real.log_pos (by linarith)
  set t : ℝ := Real.log (x + 16) / Real.log 2
  have ht_pos : 0 < t := div_pos hlogx16_pos hlog2_pos
  set L : ℝ := 45 * x * t
  have hL_pos : 0 < L := by positivity
  set u : ℝ := (C.K : ℝ) / L
  have hu_gt1 : 1 < u := (one_lt_div hL_pos).mpr (by simpa [L, x, t, mul_assoc] using hgt)
  have hK_eq : (C.K : ℝ) = u * L := by dsimp only [u]; field_simp [ne_of_gt hL_pos]
  have hlogK : Real.log (C.K : ℝ) = Real.log u + Real.log 45 + Real.log x + Real.log t := by
    rw [hK_eq, Real.log_mul (by linarith) (ne_of_gt hL_pos)]
    dsimp only [L]
    rw [Real.log_mul (by positivity) (ne_of_gt ht_pos),
        Real.log_mul (by norm_num) (by linarith)]
    ring
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogm_le_x : Real.log (m : ℝ) ≤ Real.log x :=
    Real.log_le_log hm_pos (by dsimp only [x]; nlinarith)
  -- Divide `hK_ub` by `x = B * m > 0`:
  have hdiv : u * 45 * Real.log (x + 16) <
      Real.log ((10 : ℝ) ^ (13 : ℕ)) + Real.log x +
        ((133 : ℝ) / 10) * (Real.log u + Real.log 45 + Real.log x + Real.log t) + 2 * Real.log 2 := by
    have hK_lhs : (C.K : ℝ) * Real.log 2 = x * (u * 45 * Real.log (x + 16)) := by
      rw [hK_eq]; dsimp only [L, t]; field_simp [ne_of_gt hlog2_pos]
    have hB_ge : 2 * Real.log 2 ≤ B * (2 * Real.log 2) := by nlinarith
    have hrhs_le : (m : ℝ) * (B * (Real.log ((10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) +
          ((133 : ℝ) / 10) * Real.log (C.K : ℝ)) + 2 * Real.log 2) ≤
        x * (Real.log ((10 : ℝ) ^ (13 : ℕ)) + Real.log x +
          ((133 : ℝ) / 10) * Real.log (C.K : ℝ) + 2 * Real.log 2) := by
      dsimp only [x]
      have hinner : B * (Real.log ((10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) +
          ((133 : ℝ) / 10) * Real.log (C.K : ℝ)) + 2 * Real.log 2 ≤
          B * (Real.log ((10 : ℝ) ^ (13 : ℕ)) + Real.log x +
            ((133 : ℝ) / 10) * Real.log (C.K : ℝ) + 2 * Real.log 2) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hinner (le_of_lt hm_pos)
      linarith
    have hlt2 := lt_of_lt_of_le hK_ub hrhs_le
    rw [hK_lhs] at hlt2
    have hcancel := lt_of_mul_lt_mul_left hlt2 (by linarith : (0 : ℝ) ≤ x)
    rwa [hlogK] at hcancel
  -- Eliminate `u > 1` using `45 * log(x + 16) > 45 * log 17 > 127 > 13.3`!
  have hlog17_le : Real.log 17 ≤ Real.log (x + 16) := Real.log_le_log (by norm_num) (by linarith)
  have h45_gt : (133 : ℝ) / 10 ≤ 45 * Real.log (x + 16) := by linarith [log_17_gt]
  have hlog10_13 : Real.log ((10 : ℝ) ^ (13 : ℕ)) < 3005 / 100 := by
    rw [Real.log_pow]; push_cast; linarith [log_ten_lt]
  have hcore : 45 * Real.log (x + 16) <
      8215 / 100 + ((143 : ℝ) / 10) * Real.log x + ((133 : ℝ) / 10) * Real.log t := by
    have hc : Real.log ((10 : ℝ) ^ (13 : ℕ)) + ((133 : ℝ) / 10) * Real.log 45 + 2 * Real.log 2 <
        8215 / 100 := by
      linarith [log_45_lt, log2_lt_693148_pm]
    nlinarith
  -- 4-piece split on `x ≥ 1`: `[1, 5]`, `[5, 10]`, `[10, 17]`, `[17, ∞)`.
  by_cases hx5 : x ≤ 5
  · have hlogx : Real.log x ≤ Real.log 5 := Real.log_le_log (by linarith) hx5
    have ht_ub : t < 441 / 100 := by
      dsimp only [t]
      rw [div_lt_iff₀ hlog2_pos]
      have : Real.log (x + 16) ≤ Real.log 21 := Real.log_le_log (by linarith) (by linarith)
      linarith [log_21_lt, log2_gt_693147_pm]
    have hlogt : Real.log t ≤ Real.log 5 := Real.log_le_log ht_pos (by linarith)
    linarith [log_five_lt, log_17_gt]
  · push Not at hx5
    by_cases hx10 : x ≤ 10
    · have hlogx : Real.log x ≤ Real.log 10 := Real.log_le_log (by linarith) hx10
      have hlogx16 : Real.log 21 ≤ Real.log (x + 16) := Real.log_le_log (by norm_num) (by linarith)
      have ht_ub : t < 471 / 100 := by
        dsimp only [t]
        rw [div_lt_iff₀ hlog2_pos]
        have : Real.log (x + 16) ≤ Real.log 26 := Real.log_le_log (by linarith) (by linarith)
        linarith [log_26_lt, log2_gt_693147_pm]
      have hlogt : Real.log t ≤ Real.log 5 := Real.log_le_log ht_pos (by linarith)
      linarith [log_ten_lt, log_five_lt, log_21_gt]
    · push Not at hx10
      by_cases hx17 : x ≤ 17
      · have hlogx : Real.log x ≤ Real.log 17 := Real.log_le_log (by linarith) hx17
        have hlogx16 : Real.log 26 ≤ Real.log (x + 16) := Real.log_le_log (by norm_num) (by linarith)
        have ht_ub : t < 506 / 100 := by
          dsimp only [t]
          rw [div_lt_iff₀ hlog2_pos]
          have : Real.log (x + 16) ≤ Real.log 33 := Real.log_le_log (by linarith) (by linarith)
          linarith [log_33_lt, log2_gt_693147_pm]
        have hlogt : Real.log t ≤ t / 5 + Real.log 5 - 1 :=
          log_le_div_mul_add (a := (5 : ℝ)) (x := t) (by norm_num) ht_pos
        have h17 := log_17_lt
        have h5 := log_five_lt
        have h26 := log_26_gt
        linarith only [hcore, hlogx, hlogx16, ht_ub, hlogt, h17, h5, h26]
      · push Not at hx17
        -- `x > 17`: `log x ≤ log (x + 16)`, `log t ≤ t / 5 + log 5 - 1`, `log (x + 16) ≥ log 33 > 3.465`.
        have hlogx : Real.log x ≤ Real.log (x + 16) := Real.log_le_log (by linarith) (by linarith)
        have hlogx16 : Real.log 33 ≤ Real.log (x + 16) := Real.log_le_log (by norm_num) (by linarith)
        have hlogt : Real.log t ≤ t / 5 + Real.log 5 - 1 :=
          log_le_div_mul_add (a := (5 : ℝ)) (x := t) (by norm_num) ht_pos
        have ht_le : t / 5 ≤ (289 / 1000 : ℝ) * Real.log (x + 16) := by
          dsimp only [t]
          rw [div_div, div_le_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left (le_of_lt log2_gt_693147_pm)
            (le_of_lt hlogx16_pos)
          linarith only [hmul, hlogx16_pos]
        have h5 := log_five_lt
        have h33 := log_33_gt
        linarith only [hcore, hlogx, hlogx16, hlogt, ht_le, h5, h33]

/-- **Polynomial-in-`m` Minimum Bound for Polynomial-Amplitude `m`-Cycles**:
direct corollary plugging `mCycle_K_le_quasilinear_of_poly_amp` into `mCycle_xmin_lt_rhin`. -/
theorem mCycle_xmin_le_poly_of_poly_amp {m : ℕ} (C : MCycle m)
    {i₀ : Fin m} (hmin : ∀ i, C.x i₀ ≤ C.x i) {B : ℝ} (hB1 : 1 ≤ B)
    (hamp : ∀ i : Fin m, (C.x i : ℝ) ≤ 2 * (C.x i₀ : ℝ) ^ B) :
    (C.x i₀ : ℝ) <
      (10 : ℝ) ^ (13 : ℕ) * (m : ℝ) *
        (45 * B * (m : ℝ) * (Real.log (B * (m : ℝ) + 16) / Real.log 2)) ^ ((133 : ℝ) / 10) := by
  have hxm := mCycle_xmin_lt_rhin C hmin
  have hK := mCycle_K_le_quasilinear_of_poly_amp C hmin hB1 hamp
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg C.K) hK (by norm_num : (0 : ℝ) ≤ 133 / 10)
  have hmul := mul_le_mul_of_nonneg_left hrpow (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ (13 : ℕ) * (m : ℝ))
  exact lt_of_lt_of_le hxm hmul

end PolyAmplitudeMCycles

/-!
## 3. Unimodular Second-Kind Best-Approximation Lemma (Zero CF Library)
-/

section UnimodularBestApprox

/-- **Lemma 4.5 (Unimodular Second-Kind Best-Approximation Lemma)**:
given ANY unimodular bracket `p₁ * q₀ = p₀ * q₁ + 1` with `p₀ * log 2 < q₀ * log 3`,
`q₁ * log 3 < p₁ * log 2`, and `q₁ ≤ q₀`, EVERY pair `(K, S)` with `1 ≤ K < q₁ + q₀` and
`0 < S * log 2 - K * log 3` satisfies `p₁ * log 2 - q₁ * log 3 ≤ S * log 2 - K * log 3`! -/
theorem real_unimodular_second_kind_min_gap {p₀ q₀ p₁ q₁ K S : ℕ}
    (hunimod : p₁ * q₀ = p₀ * q₁ + 1)
    (hq1_pos : 0 < q₁) (hq1_le : q₁ ≤ q₀)
    (hlow : (p₀ : ℝ) * Real.log 2 < (q₀ : ℝ) * Real.log 3)
    (hhigh : (q₁ : ℝ) * Real.log 3 < (p₁ : ℝ) * Real.log 2)
    (hK1 : 1 ≤ K) (hK_lt : K < q₁ + q₀)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) :
    (p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3 ≤
      (S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq1_R : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq1_pos
  have hg1_pos : 0 < (p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3 := by linarith
  rcases lt_trichotomy (S * q₁) (K * p₁) with hlt | heq | hgt
  · -- Case 1: `S * q₁ < K * p₁` forces `q₁ + q₀ ≤ K` by unimodularity!
    have hKp0_lt : K * p₀ < S * q₀ := by
      have hdiff : ((S : ℝ) * (q₀ : ℝ) - (K : ℝ) * (p₀ : ℝ)) * Real.log 2 =
          (q₀ : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) +
            (K : ℝ) * ((q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2) := by ring
      have hq0_R : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hq1_pos hq1_le)
      have hK_R : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
      have hpos_mul : 0 < ((S : ℝ) * (q₀ : ℝ) - (K : ℝ) * (p₀ : ℝ)) * Real.log 2 := by nlinarith
      have hltR : (K : ℝ) * (p₀ : ℝ) < (S : ℝ) * (q₀ : ℝ) := by nlinarith
      have hcast : ((K * p₀ : ℕ) : ℝ) < ((S * q₀ : ℕ) : ℝ) := by push_cast; exact hltR
      exact Nat.cast_lt.mp hcast
    set a : ℕ := S * q₀ - K * p₀
    set b : ℕ := K * p₁ - S * q₁
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have hK_eq : K = a * q₁ + b * q₀ := by
      have hZ : (K : ℤ) = (a : ℤ) * (q₁ : ℤ) + (b : ℤ) * (q₀ : ℤ) := by
        have haZ : (a : ℤ) = (S : ℤ) * (q₀ : ℤ) - (K : ℤ) * (p₀ : ℤ) := by
          dsimp only [a]; omega
        have hbZ : (b : ℤ) = (K : ℤ) * (p₁ : ℤ) - (S : ℤ) * (q₁ : ℤ) := by
          dsimp only [b]; omega
        have huZ : (p₁ : ℤ) * (q₀ : ℤ) = (p₀ : ℤ) * (q₁ : ℤ) + 1 := by exact_mod_cast hunimod
        rw [haZ, hbZ]
        nlinarith
      omega
    have : q₁ + q₀ ≤ a * q₁ + b * q₀ := by nlinarith
    omega
  · -- Case 2: `S * q₁ = K * p₁` ⇒ `q₁ ∣ K` (`gcd(p₁, q₁) = 1`), so `q₁ ≤ K` and `Λ = (K / q₁) * g₁ ≥ g₁`.
    have hcop : Nat.Coprime p₁ q₁ := by
      refine Nat.coprime_iff_gcd_eq_one.mpr ?_
      have hd1 : Nat.gcd p₁ q₁ ∣ p₁ * q₀ := dvd_mul_of_dvd_left (Nat.gcd_dvd_left p₁ q₁) q₀
      have hd2 : Nat.gcd p₁ q₁ ∣ p₀ * q₁ := dvd_mul_of_dvd_right (Nat.gcd_dvd_right p₁ q₁) p₀
      have hsub : Nat.gcd p₁ q₁ ∣ 1 := by
        have : p₁ * q₀ - p₀ * q₁ = 1 := by omega
        rw [← this]
        exact Nat.dvd_sub hd1 hd2
      exact Nat.dvd_one.mp hsub
    have hdvd : q₁ ∣ K := by
      have hmul : q₁ ∣ K * p₁ := ⟨S, by linarith⟩
      exact (hcop.symm).dvd_of_dvd_mul_right hmul
    have hq1_le_K : q₁ ≤ K := Nat.le_of_dvd hK1 hdvd
    have heqR : (S : ℝ) * (q₁ : ℝ) = (K : ℝ) * (p₁ : ℝ) := by exact_mod_cast heq
    have hrel : (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) =
        (K : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) := by
      calc
        (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3)
            = ((S : ℝ) * (q₁ : ℝ)) * Real.log 2 - (K : ℝ) * (q₁ : ℝ) * Real.log 3 := by ring
        _ = ((K : ℝ) * (p₁ : ℝ)) * Real.log 2 - (K : ℝ) * (q₁ : ℝ) * Real.log 3 := by rw [heqR]
        _ = (K : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) := by ring
    have hq1K_R : (q₁ : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hq1_le_K
    have hmul : (q₁ : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) ≤
        (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by
      rw [hrel]; exact mul_le_mul_of_nonneg_right hq1K_R (le_of_lt hg1_pos)
    exact le_of_mul_le_mul_left hmul hq1_R
  · -- Case 3: `K * p₁ + 1 ≤ S * q₁` ⇒ `q₁ * Λ ≥ log 2 > q₀ * g₁ ≥ q₁ * g₁`!
    have hge1 : (1 : ℝ) ≤ (S : ℝ) * (q₁ : ℝ) - (K : ℝ) * (p₁ : ℝ) := by
      have : K * p₁ + 1 ≤ S * q₁ := hgt
      have hcast : ((K * p₁ + 1 : ℕ) : ℝ) ≤ ((S * q₁ : ℕ) : ℝ) := Nat.cast_le.mpr this
      push_cast at hcast; linarith
    have hlhs_ge : Real.log 2 ≤ (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by
      have hid : (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) =
          ((S : ℝ) * (q₁ : ℝ) - (K : ℝ) * (p₁ : ℝ)) * Real.log 2 +
            (K : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) := by ring
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      nlinarith
    have hq0g1_lt : (q₀ : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) < Real.log 2 := by
      have huR : (p₁ : ℝ) * (q₀ : ℝ) - (p₀ : ℝ) * (q₁ : ℝ) = 1 := by
        have h : ((p₁ * q₀ : ℕ) : ℝ) = ((p₀ * q₁ + 1 : ℕ) : ℝ) := congrArg Nat.cast hunimod
        push_cast at h; linarith
      have hid : (q₀ : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) =
          ((p₁ : ℝ) * (q₀ : ℝ) - (p₀ : ℝ) * (q₁ : ℝ)) * Real.log 2 -
            (q₁ : ℝ) * ((q₀ : ℝ) * Real.log 3 - (p₀ : ℝ) * Real.log 2) := by ring
      rw [hid, huR, one_mul]
      nlinarith
    have hq1_le_R : (q₁ : ℝ) ≤ (q₀ : ℝ) := Nat.cast_le.mpr hq1_le
    have hq1g1_lt : (q₁ : ℝ) * ((p₁ : ℝ) * Real.log 2 - (q₁ : ℝ) * Real.log 3) <
        (q₁ : ℝ) * ((S : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) := by nlinarith
    exact le_of_lt (lt_of_mul_lt_mul_left hq1g1_lt (le_of_lt hq1_R))

end UnimodularBestApprox

/-!
## 4. Sharpened Unconditional Effective Brox (2000) Theorem (`c < 1 / log(log 3 / log 2)`) & Unconditional `m ≤ (5/4) * log K → False`
-/

section EffectiveBrox

/-- Helper: for any `α > 0` and `x > 0`, `Real.log x ≤ x ^ α / α` (since `log(x^α) ≤ x^α - 1 < x^α`). -/
private theorem log_le_rpow_div {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

/-- **Theorem 5a (Sharpened Unconditional Effective Brox Theorem — All `0 < c < 1 / log(log 3 / log 2) ≈ 2.171266`)**:
for EVERY `0 < c < 1 / Real.log (Real.log 3 / Real.log 2)` (strictly stronger than Brox 2000's `c = 2`!),
there exists an explicit effective upper bound `K_max` such that EVERY Collatz `m`-cycle `C : MCycle m`
with `(m : ℝ) ≤ c * Real.log (C.K : ℝ)` satisfies `C.K ≤ K_max`! -/
theorem brox_mCycle_effective_finite (c : ℝ) (hc0 : 0 < c)
    (hc : c < 1 / Real.log (Real.log 3 / Real.log 2)) :
    ∃ K_max : ℕ, ∀ {m : ℕ} (C : MCycle m),
      (m : ℝ) ≤ c * Real.log (C.K : ℝ) → C.K ≤ K_max := by
  set θ : ℝ := Real.log 3 / Real.log 2
  have hθ_pos : 0 < θ := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hlogθ_pos : 0 < Real.log θ := log_theta_pos
  set α : ℝ := c * Real.log θ
  have hα_lt1 : α < 1 := by
    dsimp only [α]
    have h := (lt_div_iff₀ hlogθ_pos).mp hc
    linarith
  set δ : ℝ := 1 - α
  have hδ_pos : 0 < δ := by linarith
  have hdiff_pos : 0 < Real.log 3 - Real.log 2 := by
    linarith [log2_lt_693148_pm, log3_gt_1098612_pm]
  set M_const : ℝ := (Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + (c + 143 / 10 : ℝ) * (2 / δ)) /
      (Real.log 3 - Real.log 2)
  have hM_pos : 0 < M_const := by
    have hlog_pos : 0 < Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) := Real.log_pos (by norm_num)
    positivity
  set K_cap : ℕ := ⌈M_const ^ (2 / δ)⌉₊ + 1
  refine ⟨K_cap, fun {m} C hbrox => ?_⟩
  have hK_pos : (0 : ℝ) < (C.K : ℝ) := Nat.cast_pos.mpr C.K_pos
  have hK_ge1 : (1 : ℝ) ≤ (C.K : ℝ) := Nat.one_le_cast.mpr C.K_pos
  have hlogK_nn : 0 ≤ Real.log (C.K : ℝ) := Real.log_nonneg hK_ge1
  -- Bound `θ ^ m ≤ (C.K : ℝ) ^ α` from `m ≤ c * log K`.
  have hθm_le : θ ^ m ≤ (C.K : ℝ) ^ α := by
    rw [← Real.rpow_natCast θ m, Real.rpow_def_of_pos hθ_pos, Real.rpow_def_of_pos hK_pos]
    apply Real.exp_le_exp.mpr
    dsimp only [α]
    have hmul := mul_le_mul_of_nonneg_right hbrox (le_of_lt hlogθ_pos)
    linarith
  have hmaster := mCycle_K_log_master_rhin C
  have hlogm_le : Real.log (m : ℝ) ≤ (m : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr C.hm)]
  have hinner_nn : 0 ≤ Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) +
      ((133 : ℝ) / 10) * Real.log (C.K : ℝ) := by
    have h1 : 0 ≤ Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr C.hm)
    positivity
  have hθm_sub : θ ^ m - 1 ≤ (C.K : ℝ) ^ α := by linarith
  have hstep1 : (C.K : ℝ) * (Real.log 3 - Real.log 2) <
      (C.K : ℝ) ^ α * (Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + (c + 143 / 10 : ℝ) * Real.log (C.K : ℝ)) := by
    have h1 : Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) +
        ((133 : ℝ) / 10) * Real.log (C.K : ℝ) ≤
        Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + (c + 143 / 10 : ℝ) * Real.log (C.K : ℝ) := by linarith
    have h2 : (θ ^ m - 1) * (Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) +
          ((133 : ℝ) / 10) * Real.log (C.K : ℝ)) ≤
        (C.K : ℝ) ^ α * (Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + (c + 143 / 10 : ℝ) * Real.log (C.K : ℝ)) :=
      mul_le_mul hθm_sub h1 hinner_nn (by positivity)
    exact lt_of_lt_of_le hmaster h2
  -- Divide by `(C.K : ℝ) ^ α > 0`: `K ^ δ * (log 3 - log 2) < ...`, then bound `log K ≤ K^(δ/2) / (δ/2)`.
  have hKδ : (C.K : ℝ) ^ δ * (Real.log 3 - Real.log 2) <
      Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + (c + 143 / 10 : ℝ) * Real.log (C.K : ℝ) := by
    have hsplit : (C.K : ℝ) = (C.K : ℝ) ^ α * (C.K : ℝ) ^ δ := by
      rw [← Real.rpow_add hK_pos]; dsimp only [δ]; norm_num
    conv_lhs at hstep1 => rw [hsplit, mul_assoc]
    exact lt_of_mul_lt_mul_left hstep1 (by positivity)
  have hlogK_pow : Real.log (C.K : ℝ) ≤ (2 / δ) * (C.K : ℝ) ^ (δ / 2) := by
    have h := log_le_rpow_div (α := δ / 2) (x := (C.K : ℝ)) (by positivity) hK_pos
    have hrew : (C.K : ℝ) ^ (δ / 2) / (δ / 2) = (2 / δ) * (C.K : ℝ) ^ (δ / 2) := by
      field_simp [ne_of_gt hδ_pos]
    linarith
  have hK_half_ge1 : (1 : ℝ) ≤ (C.K : ℝ) ^ (δ / 2) := Real.one_le_rpow hK_ge1 (by positivity)
  have hKδ_split : (C.K : ℝ) ^ δ = (C.K : ℝ) ^ (δ / 2) * (C.K : ℝ) ^ (δ / 2) := by
    rw [← Real.rpow_add hK_pos]; congr 1; ring
  have hK_half_lt : (C.K : ℝ) ^ (δ / 2) < M_const := by
    have hlog_const_nn : 0 ≤ Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) := Real.log_nonneg (by norm_num)
    have hrhs_le : Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + (c + 143 / 10 : ℝ) * Real.log (C.K : ℝ) ≤
        (C.K : ℝ) ^ (δ / 2) * (Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + (c + 143 / 10 : ℝ) * (2 / δ)) := by
      have h1 : Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) ≤ (C.K : ℝ) ^ (δ / 2) * Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) :=
        le_mul_of_one_le_left hlog_const_nn hK_half_ge1
      have h2 : (c + 143 / 10 : ℝ) * Real.log (C.K : ℝ) ≤
          (c + 143 / 10 : ℝ) * ((2 / δ) * (C.K : ℝ) ^ (δ / 2)) :=
        mul_le_mul_of_nonneg_left hlogK_pow (by linarith)
      linarith
    have hlt := lt_of_lt_of_le hKδ hrhs_le
    rw [hKδ_split, mul_assoc] at hlt
    have hcancel := lt_of_mul_lt_mul_left hlt (by positivity : (0 : ℝ) ≤ (C.K : ℝ) ^ (δ / 2))
    dsimp only [M_const]
    exact (lt_div_iff₀ hdiff_pos).mpr hcancel
  -- Raise `(C.K : ℝ) ^ (δ / 2) < M_const` to the `2 / δ` power:
  have hK_lt_M : (C.K : ℝ) < M_const ^ (2 / δ) := by
    have hpow := Real.rpow_lt_rpow (by positivity) hK_half_lt (by positivity : 0 < 2 / δ)
    rw [← Real.rpow_mul (le_of_lt hK_pos),
        show (δ / 2) * (2 / δ) = 1 by field_simp [ne_of_gt hδ_pos], Real.rpow_one] at hpow
    exact hpow
  have hK_lt_cap : (C.K : ℝ) < (K_cap : ℝ) := by
    have hceil : M_const ^ (2 / δ) ≤ (⌈M_const ^ (2 / δ)⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [K_cap]; push_cast; linarith
  exact le_of_lt (Nat.cast_lt.mp hK_lt_cap)

/-- Elementary lower bound `799 / 100 < Real.log 2966` via `2966 = 2916 * (2966 / 2916) = 2^2 * 3^6 * (2966 / 2916)`. -/
private theorem log_2966_gt : (799 / 100 : ℝ) < Real.log 2966 := by
  have hsplit : Real.log (2966 : ℝ) = Real.log 2916 - Real.log ((2916 : ℝ) / 2966) := by
    rw [Real.log_div (by norm_num) (by norm_num)]; ring
  have h2916 : Real.log (2916 : ℝ) = 2 * Real.log 2 + 6 * Real.log 3 := by
    rw [show (2916 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (3 : ℝ) ^ (6 : ℕ) by norm_num,
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2916 : ℝ) / 2966)
  linarith [log2_gt_693147_pm, log3_gt_1098612_pm]

/-- Helper: for any `c, β, x₀, M_lin > 0` with `c * log(log 3 / log 2) ≤ 1 - β`,
if `exp(β * x₀) ≥ M_lin + A_lin * x₀` and `β * exp(β * x₀) ≥ A_lin`, then
`exp(β * x) ≥ M_lin + A_lin * x` for ALL `x ≥ x₀` (proved in 5 lines from `exp(β*(x-x₀)) ≥ 1 + β*(x-x₀)`!). -/
private theorem exp_beta_ge_linear_of_base {β x₀ M_lin A_lin x : ℝ}
    (hx : x₀ ≤ x)
    (hbase : M_lin + A_lin * x₀ ≤ Real.exp (β * x₀))
    (hslope : A_lin ≤ β * Real.exp (β * x₀)) :
    M_lin + A_lin * x ≤ Real.exp (β * x) := by
  have hstep : 1 + β * (x - x₀) ≤ Real.exp (β * (x - x₀)) := by
    linarith [Real.add_one_le_exp (β * (x - x₀))]
  have hexp : Real.exp (β * x) = Real.exp (β * x₀) * Real.exp (β * (x - x₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmul : Real.exp (β * x₀) * (1 + β * (x - x₀)) ≤ Real.exp (β * x) := by
    rw [hexp]
    exact mul_le_mul_of_nonneg_left hstep (le_of_lt (Real.exp_pos _))
  have hdx : 0 ≤ x - x₀ := by linarith
  nlinarith

/-- **Theorem 5b (Zero-CF Unconditional Brox Refutation: `m ≤ (57 / 100) * Real.log C.K → False`)**:
using ONLY `RhinLog23` + `DeepMCycles.mCycle_K_ge_2966` (zero continued fractions!). -/
theorem no_nontrivial_mCycle_brox_le_zero_cf {m : ℕ} (C : MCycle m)
    (hnt : 1 < C.x ⟨0, C.hm⟩)
    (hbrox : (m : ℝ) ≤ (57 / 100 : ℝ) * Real.log (C.K : ℝ)) : False := by
  have hK2966 : 2966 ≤ C.K := mCycle_K_ge_2966 C hnt
  have hK_pos : (0 : ℝ) < (C.K : ℝ) := Nat.cast_pos.mpr C.K_pos
  have hK_ge : (2966 : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast hK2966
  set x : ℝ := Real.log (C.K : ℝ)
  have hx_ge : (799 / 100 : ℝ) ≤ x := le_of_lt (lt_of_lt_of_le log_2966_gt (Real.log_le_log (by norm_num) hK_ge))
  set θ : ℝ := Real.log 3 / Real.log 2
  have hθ_pos : 0 < θ := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  -- `θ ^ m ≤ exp((57/100) * 0.4606 * x) ≤ exp((263/1000) * x)`.
  have hθm_le : θ ^ m ≤ Real.exp ((263 / 1000 : ℝ) * x) := by
    rw [← Real.rpow_natCast θ m, Real.rpow_def_of_pos hθ_pos]
    apply Real.exp_le_exp.mpr
    have h1 : (m : ℝ) * Real.log θ ≤ ((57 / 100 : ℝ) * x) * (4606 / 10000 : ℝ) :=
      mul_le_mul hbrox (le_of_lt log_theta_lt_4606) (le_of_lt log_theta_pos) (by linarith)
    nlinarith
  have hmaster := mCycle_K_log_master_rhin C
  have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) / 5 + Real.log 5 - 1 :=
    log_le_div_mul_add (a := (5 : ℝ)) (x := (m : ℝ)) (by norm_num) (Nat.cast_pos.mpr C.hm)
  have hinner : Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) + ((133 : ℝ) / 10) * x <
      3136 / 100 + (1342 / 100 : ℝ) * x := by
    linarith [log_2e13_lt, log_five_lt]
  have hinner_nn : 0 ≤ Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) + ((133 : ℝ) / 10) * x := by
    have h1 : 0 ≤ Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr C.hm)
    positivity
  have hdiff_gt : (40546 / 100000 : ℝ) < Real.log 3 - Real.log 2 := by
    linarith [log2_lt_693148_pm, log3_gt_1098612_pm]
  have hK_eq : (C.K : ℝ) = Real.exp x := (Real.exp_log hK_pos).symm
  have hlt_exp : Real.exp ((737 / 1000 : ℝ) * x) * (40546 / 100000 : ℝ) <
      3136 / 100 + (1342 / 100 : ℝ) * x := by
    have h1 : Real.exp x * (40546 / 100000 : ℝ) < (C.K : ℝ) * (Real.log 3 - Real.log 2) := by
      rw [hK_eq]; exact mul_lt_mul_of_pos_left hdiff_gt (Real.exp_pos x)
    have h2 : (θ ^ m - 1) * (Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) + ((133 : ℝ) / 10) * x) <
        Real.exp ((263 / 1000 : ℝ) * x) * (3136 / 100 + (1342 / 100 : ℝ) * x) := by
      have ha : θ ^ m - 1 < Real.exp ((263 / 1000 : ℝ) * x) := by linarith
      have hb : 0 < 3136 / 100 + (1342 / 100 : ℝ) * x := by linarith
      calc
        (θ ^ m - 1) * (Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) + ((133 : ℝ) / 10) * x)
            ≤ Real.exp ((263 / 1000 : ℝ) * x) *
              (Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) + ((133 : ℝ) / 10) * x) :=
              mul_le_mul_of_nonneg_right (le_of_lt ha) hinner_nn
        _ < Real.exp ((263 / 1000 : ℝ) * x) * (3136 / 100 + (1342 / 100 : ℝ) * x) :=
              mul_lt_mul_of_pos_left hinner (Real.exp_pos _)
    have hcomb := lt_trans (lt_trans h1 hmaster) h2
    have hsplit : Real.exp x = Real.exp ((263 / 1000 : ℝ) * x) * Real.exp ((737 / 1000 : ℝ) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, mul_assoc] at hcomb
    exact lt_of_mul_lt_mul_left hcomb (le_of_lt (Real.exp_pos _))
  -- Lower bound `exp((737/1000) * (799/100)) = 2^8 * exp(5.88863 - 8*log 2) ≥ 256 * (1 + 5.88863 - 8*log 2) > 343`!
  have hexp_base : (343 : ℝ) ≤ Real.exp ((737 / 1000 : ℝ) * (799 / 100 : ℝ)) := by
    have h2pow : (2 : ℝ) ^ (8 : ℕ) = Real.exp (8 * Real.log 2) := by
      rw [show (8 : ℝ) * Real.log 2 = ((8 : ℕ) : ℝ) * Real.log 2 by norm_num,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hsplit : Real.exp ((737 / 1000 : ℝ) * (799 / 100 : ℝ)) =
        (2 : ℝ) ^ (8 : ℕ) * Real.exp ((737 / 1000 : ℝ) * (799 / 100 : ℝ) - 8 * Real.log 2) := by
      rw [h2pow, ← Real.exp_add]; congr 1; ring
    have hlin := Real.add_one_le_exp ((737 / 1000 : ℝ) * (799 / 100 : ℝ) - 8 * Real.log 2)
    rw [hsplit]
    have h2 := log2_lt_693148_pm
    nlinarith only [hlin, h2]
  have hge := exp_beta_ge_linear_of_base
    (β := 737 / 1000) (x₀ := 799 / 100)
    (M_lin := (3136 / 100 : ℝ) / (40546 / 100000 : ℝ))
    (A_lin := (1342 / 100 : ℝ) / (40546 / 100000 : ℝ))
    (x := x) hx_ge
    (by linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hge (by norm_num : (0 : ℝ) ≤ 40546 / 100000)
  have hrew : ((3136 / 100 : ℝ) / (40546 / 100000 : ℝ) + (1342 / 100 : ℝ) / (40546 / 100000 : ℝ) * x) *
      (40546 / 100000 : ℝ) = 3136 / 100 + (1342 / 100 : ℝ) * x := by ring
  linarith

/-- **Theorem 5c (Sharpened Unconditional Brox Refutation: `m ≤ (5 / 4) * Real.log C.K → False`)**:
combining `DeepMCycles.no_nontrivial_mCycle_le_18_unconditional` (`1 ≤ m ≤ 18`) with `RhinLog23`,
NO nontrivial Collatz `m`-cycle (of ANY amplitude and ANY wave count `m`) satisfies
`(m : ℝ) ≤ (5 / 4) * Real.log (C.K : ℝ)`! -/
theorem no_nontrivial_mCycle_brox_le_five_fourths_logK {m : ℕ} (C : MCycle m)
    (hnt : 1 < C.x ⟨0, C.hm⟩)
    (hbrox : (m : ℝ) ≤ (5 / 4 : ℝ) * Real.log (C.K : ℝ)) : False := by
  by_cases hm18 : m ≤ 18
  · exact no_nontrivial_mCycle_le_18_unconditional hm18 C hnt
  · push Not at hm18
    have hm19 : (19 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 19 ≤ m by omega)
    have hK_pos : (0 : ℝ) < (C.K : ℝ) := Nat.cast_pos.mpr C.K_pos
    set x : ℝ := Real.log (C.K : ℝ)
    have hx_ge : (76 / 5 : ℝ) ≤ x := by linarith
    set θ : ℝ := Real.log 3 / Real.log 2
    have hθ_pos : 0 < θ := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
    -- `θ ^ m ≤ exp((5/4) * 0.4606 * x) ≤ exp((576/1000) * x)`.
    have hθm_le : θ ^ m ≤ Real.exp ((576 / 1000 : ℝ) * x) := by
      rw [← Real.rpow_natCast θ m, Real.rpow_def_of_pos hθ_pos]
      apply Real.exp_le_exp.mpr
      have h1 : (m : ℝ) * Real.log θ ≤ ((5 / 4 : ℝ) * x) * (4606 / 10000 : ℝ) :=
        mul_le_mul hbrox (le_of_lt log_theta_lt_4606) (le_of_lt log_theta_pos) (by linarith)
      nlinarith
    have hmaster := mCycle_K_log_master_rhin C
    -- Linearize `log m ≤ m / 21 + log 21 - 1` (`m ≥ 19`).
    have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) / 21 + Real.log 21 - 1 :=
      log_le_div_mul_add (a := (21 : ℝ)) (x := (m : ℝ)) (by norm_num) (Nat.cast_pos.mpr C.hm)
    have hinner : Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) + ((133 : ℝ) / 10) * x <
        3280 / 100 + (1336 / 100 : ℝ) * x := by
      linarith [log_2e13_lt, log_21_lt]
    have hinner_nn : 0 ≤ Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) + ((133 : ℝ) / 10) * x := by
      have h1 : 0 ≤ Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) := Real.log_nonneg (by norm_num)
      have h2 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr C.hm)
      positivity
    have hdiff_gt : (40546 / 100000 : ℝ) < Real.log 3 - Real.log 2 := by
      linarith [log2_lt_693148_pm, log3_gt_1098612_pm]
    have hK_eq : (C.K : ℝ) = Real.exp x := (Real.exp_log hK_pos).symm
    have hlt_exp : Real.exp ((424 / 1000 : ℝ) * x) * (40546 / 100000 : ℝ) <
        3280 / 100 + (1336 / 100 : ℝ) * x := by
      have h1 : Real.exp x * (40546 / 100000 : ℝ) < (C.K : ℝ) * (Real.log 3 - Real.log 2) := by
        rw [hK_eq]; exact mul_lt_mul_of_pos_left hdiff_gt (Real.exp_pos x)
      have h2 : (θ ^ m - 1) * (Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) + ((133 : ℝ) / 10) * x) <
          Real.exp ((576 / 1000 : ℝ) * x) * (3280 / 100 + (1336 / 100 : ℝ) * x) := by
        have ha : θ ^ m - 1 < Real.exp ((576 / 1000 : ℝ) * x) := by linarith
        calc
          (θ ^ m - 1) * (Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) + ((133 : ℝ) / 10) * x)
              ≤ Real.exp ((576 / 1000 : ℝ) * x) *
                (Real.log (2 * (10 : ℝ) ^ (13 : ℕ)) + Real.log (m : ℝ) + ((133 : ℝ) / 10) * x) :=
                mul_le_mul_of_nonneg_right (le_of_lt ha) hinner_nn
          _ < Real.exp ((576 / 1000 : ℝ) * x) * (3280 / 100 + (1336 / 100 : ℝ) * x) :=
                mul_lt_mul_of_pos_left hinner (Real.exp_pos _)
      have hcomb := lt_trans (lt_trans h1 hmaster) h2
      have hsplit : Real.exp x = Real.exp ((576 / 1000 : ℝ) * x) * Real.exp ((424 / 1000 : ℝ) * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit, mul_assoc] at hcomb
      exact lt_of_mul_lt_mul_left hcomb (le_of_lt (Real.exp_pos _))
    -- Lower bound `exp((424/1000) * (76/5)) = 2^9 * exp(6.4448 - 9*log 2) ≥ 512 * (1 + 6.4448 - 9*log 2) > 617 > 585`!
    have hexp_base : (585 : ℝ) ≤ Real.exp ((424 / 1000 : ℝ) * (76 / 5 : ℝ)) := by
      have h2pow : (2 : ℝ) ^ (9 : ℕ) = Real.exp (9 * Real.log 2) := by
        rw [show (9 : ℝ) * Real.log 2 = ((9 : ℕ) : ℝ) * Real.log 2 by norm_num,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hsplit : Real.exp ((424 / 1000 : ℝ) * (76 / 5 : ℝ)) =
          (2 : ℝ) ^ (9 : ℕ) * Real.exp ((424 / 1000 : ℝ) * (76 / 5 : ℝ) - 9 * Real.log 2) := by
        rw [h2pow, ← Real.exp_add]; congr 1; ring
      have hlin := Real.add_one_le_exp ((424 / 1000 : ℝ) * (76 / 5 : ℝ) - 9 * Real.log 2)
      rw [hsplit]
      have h2 := log2_lt_693148_pm
      nlinarith only [hlin, h2]
    have hge := exp_beta_ge_linear_of_base
      (β := 424 / 1000) (x₀ := 76 / 5)
      (M_lin := (3280 / 100 : ℝ) / (40546 / 100000 : ℝ))
      (A_lin := (1336 / 100 : ℝ) / (40546 / 100000 : ℝ))
      (x := x) hx_ge
      (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hge (by norm_num : (0 : ℝ) ≤ 40546 / 100000)
    have hrew : ((3280 / 100 : ℝ) / (40546 / 100000 : ℝ) + (1336 / 100 : ℝ) / (40546 / 100000 : ℝ) * x) *
        (40546 / 100000 : ℝ) = 3280 / 100 + (1336 / 100 : ℝ) * x := by ring
    linarith

/-- **Headline Corollary (`K < e ^ m` Unconditionally for EVERY Nontrivial Collatz Cycle!)**:
NO nontrivial Collatz `m`-cycle (of ANY amplitude and ANY wave count `m`) satisfies
`Real.exp (m : ℝ) ≤ (C.K : ℝ)` (equivalently `(m : ℝ) ≤ Real.log (C.K : ℝ)`). -/
theorem no_nontrivial_mCycle_brox_le_logK {m : ℕ} (C : MCycle m)
    (hnt : 1 < C.x ⟨0, C.hm⟩)
    (hexp : Real.exp (m : ℝ) ≤ (C.K : ℝ)) : False := by
  have hlog : (m : ℝ) ≤ Real.log (C.K : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at h
  have hlog_nn : 0 ≤ Real.log (C.K : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr C.K_pos)
  exact no_nontrivial_mCycle_brox_le_five_fourths_logK C hnt (by linarith)

end EffectiveBrox

end
