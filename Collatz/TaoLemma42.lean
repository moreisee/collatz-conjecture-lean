module

public import Collatz.TaoProp114
public import Collatz.TaoSection2

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tao (2019), Section 4 Core: Affine Inversion, Corrected Lemma 4.2 (`loam`), and `Prop 1.14` Replacement

Building on `Collatz.TaoProp114` and `Collatz.TaoSection2`, this module formalizes the
number-theoretic and fine-scale mixing core of Tao (2019), Section 4:

1. **Canonical Section 4 Parameters & Sets**:
   - `taoN0`, `taoM0`, `taoIy`, `taoEPrime`, `taoCn`, `taoZ`, `taoS4Threshold`.
   - Quantitative bounds on `taoM0 x`, `taoN0 x`, `n ∈ taoIy x y`, `M ∈ taoEPrime x E`, and
     the cardinality of `taoIy x y`.
2. **Exact Affine Inversion (`\eqref{this}`)**:
   - `tao_affine_inversion_iff`: for `n ∈ taoIy x y`, `M ∈ taoEPrime x E`, and any good-tube
     valuation list `as` of length `k = n - taoM0 x`, there exists a unique `N ∈ logOddSet y (y^α)`
     solving `2^as.sum * M = 3^k * N + syrAffineConst as` if and only if
     `(M : ZMod (3^k)) = syrWalkMod k as 0`.
   - `tao_inversion_weight_approx`: relative `O(x^{-1/2})` comparison of
     `logOddProb y (y^α) (fun N => 2^as.sum * M = 3^k * N + syrAffineConst as)`
     to `(1/2)^as.sum * 3^k / (M * ((α - 1)/2) * log y)`.
3. **Corrected Tao Lemma 4.2 (`tao_lemma_4_2_loam`)**:
   - Uniform bound `taoCn x E n X ≤ 3` for all `x ≥ taoS4Threshold`, `y ∈ [x^α, x^(α^2)]`,
     `n ∈ taoIy x y`, `E : ℕ → Prop`, and `X : ZMod (3^(n - taoM0 x))`, using CRT modulo
     `2^(1 + |a|) * 3^(n - m₀)`, the exact finite sum `∑_{a < P} (a + 1) / 2^(a + 1) ≤ 2`,
     and the rational `r = 3/2` tilt `geomTrunc_upper_three_halves` for `2^|a| > x^(1/2)`.
4. **`Prop 1.14` Oscillation Replacement (`tao_zeno_of_prop114` & `tao_triple_sum_approx_of_prop114`)**:
   - Replacing `syrMeasure (n - m₀)` by its scale-`m₀` average via `Prop114Decay` (`A = 1`) and
     `tao_lemma_4_2_loam`, yielding the `y`-independent quantity `taoZ x E` with `O((log x)^(-1/5))` error.
-/

@[expose] public section

/-!
## 1. Canonical Section 4 Definitions and Quantitative Parameter Bounds
-/

/-- Horizon `n₀(x) = ⌊log x / (10 log 2)⌋₊`. -/
noncomputable def taoN0 (x : ℝ) : ℕ :=
  ⌊Real.log x / (10 * Real.log 2)⌋₊

/-- Step-back horizon `m₀(x) = ⌊((taoAlpha - 1) / 100) * log x⌋₊`. -/
noncomputable def taoM0 (x : ℝ) : ℕ :=
  ⌊((taoAlpha - 1) / 100) * Real.log x⌋₊

/-- Typical first-passage time interval `I_y(x, y)`. -/
noncomputable def taoIy (x y : ℝ) : Finset ℕ :=
  Finset.Icc
    ⌈Real.log (y / x) / Real.log (4 / 3) + (Real.log x) ^ ((4 : ℝ) / 5)⌉₊
    ⌊Real.log (y ^ taoAlpha / x) / Real.log (4 / 3) - (Real.log x) ^ ((4 : ℝ) / 5)⌋₊

/-- Stepped-back target set `E'(x, E)` of odd `M` at step distance `m₀(x)` before hitting `E`. -/
noncomputable def taoEPrime (x : ℝ) (E : ℕ → Prop) : Finset ℕ :=
  letI := Classical.decPred E
  letI := Classical.decPred (reachesLe x)
  (Finset.Icc
    ⌈Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ taoM0 x) * x⌉₊
    ⌊Real.exp ((Real.log x) ^ ((7 : ℝ) / 10)) * ((4 / 3 : ℝ) ^ taoM0 x) * x⌋₊).filter
      (fun M => Odd M ∧ reachesLe x M ∧ firstPassageTime x M = taoM0 x ∧ E (firstPassageLoc x M))

/-- Scaled harmonic weight `c_n(X) = 3^(n - m₀) * ∑_{M ∈ E', M ≡ X mod 3^(n - m₀)} 1 / M`. -/
noncomputable def taoCn (x : ℝ) (E : ℕ → Prop) (n : ℕ) (X : ZMod (3 ^ (n - taoM0 x))) : ℝ :=
  ((3 ^ (n - taoM0 x) : ℕ) : ℝ) *
    ∑ M ∈ (taoEPrime x E).filter (fun (M : ℕ) => (M : ZMod (3 ^ (n - taoM0 x))) = X),
      (1 : ℝ) / (M : ℝ)

/-- Tao's `y`-independent main-term quantity `Z(x, E) = ∑_{M ∈ E'} 3^{m₀} * syrMeasure m₀ M / M`. -/
noncomputable def taoZ (x : ℝ) (E : ℕ → Prop) : ℝ :=
  ∑ M ∈ taoEPrime x E,
    ((3 ^ taoM0 x : ℕ) : ℝ) * syrMeasure (taoM0 x) (M : ZMod (3 ^ taoM0 x)) / (M : ℝ)

/-- Uniform explicit threshold `X₀ = exp (10^30)` for Section 4 asymptotic hierarchies
(`(log x)^(1/10) ≥ 1000`, giving `L^(3/5) ≪ L^(7/10) ≪ L^(4/5) ≪ L`). -/
noncomputable def taoS4Threshold : ℝ := Real.exp ((10 : ℝ) ^ (30 : ℕ))

section ParameterBounds

open scoped Classical

theorem log_four_thirds_le_third : Real.log (4 / 3) ≤ (1 / 3 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  linarith

theorem log_three_lt_six_fifths : Real.log 3 < (6 / 5 : ℝ) := by
  have h2 := log_two_lt_070
  have h43 := log_four_thirds_gt_quarter
  have heq : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    push_cast; ring
  linarith

theorem log_three_halves_gt_third : (1 / 3 : ℝ) < Real.log (3 / 2) := by
  have he : Real.exp 1 < (3 / 2 : ℝ) ^ (3 : ℕ) := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos 1) he
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

theorem taoS4Threshold_ge_two_pow : (2 : ℝ) ^ (1001 : ℕ) ≤ taoS4Threshold := by
  unfold taoS4Threshold
  have h1 : (2 : ℝ) ^ (1001 : ℕ) = Real.exp (((1001 : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h1]
  apply Real.exp_le_exp.mpr
  have := log_two_lt_070
  push_cast
  norm_num
  linarith

theorem s4_log_ge {x : ℝ} (hx : taoS4Threshold ≤ x) :
    (10 : ℝ) ^ (30 : ℕ) ≤ Real.log x := by
  unfold taoS4Threshold at hx
  have h := Real.log_le_log (Real.exp_pos _) hx
  rwa [Real.log_exp] at h

theorem s4_x_gt_one {x : ℝ} (hx : taoS4Threshold ≤ x) : 1 < x := by
  have h1 := taoS4Threshold_ge_two_pow
  have h2 : (1 : ℝ) < (2 : ℝ) ^ (1001 : ℕ) := by
    calc (1 : ℝ) < 2 := by norm_num
    _ = (2 : ℝ) ^ (1 : ℕ) := by norm_num
    _ ≤ (2 : ℝ) ^ (1001 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
  exact lt_of_lt_of_le h2 (le_trans h1 hx)

theorem s4_x_pos {x : ℝ} (hx : taoS4Threshold ≤ x) : 0 < x :=
  lt_trans zero_lt_one (s4_x_gt_one hx)

theorem s4_log_rpow_tenth_ge {x : ℝ} (hx : taoS4Threshold ≤ x) :
    (1000 : ℝ) ≤ (Real.log x) ^ ((1 : ℝ) / 10) := by
  have hL := s4_log_ge hx
  have hpow : (1000 : ℝ) ^ (10 : ℕ) ≤ Real.log x := by
    have : (1000 : ℝ) ^ (10 : ℕ) = (10 : ℝ) ^ (30 : ℕ) := by norm_num
    linarith
  have h1 := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have h2 : ((1000 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) = 1000 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rwa [h2] at h1

theorem s4_log_hierarchy {x : ℝ} (hx : taoS4Threshold ≤ x) :
    (Real.log x) ^ ((3 : ℝ) / 5) ≤ (Real.log x) ^ ((7 : ℝ) / 10) / 1000 ∧
    (Real.log x) ^ ((7 : ℝ) / 10) ≤ (Real.log x) ^ ((4 : ℝ) / 5) / 1000 ∧
    (Real.log x) ^ ((4 : ℝ) / 5) ≤ Real.log x / (10 : ℝ) ^ (6 : ℕ) ∧
    (Real.log x) ^ ((7 : ℝ) / 10) ≤ Real.log x / (10 : ℝ) ^ (9 : ℕ) := by
  set L := Real.log x
  have hL : (10 : ℝ) ^ (30 : ℕ) ≤ L := s4_log_ge hx
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have h10 : (1000 : ℝ) ≤ L ^ ((1 : ℝ) / 10) := s4_log_rpow_tenth_ge hx
  have h67 : L ^ ((7 : ℝ) / 10) = L ^ ((3 : ℝ) / 5) * L ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_add hL_pos]; congr 1; norm_num
  have h78 : L ^ ((4 : ℝ) / 5) = L ^ ((7 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_add hL_pos]; congr 1; norm_num
  have h81 : L = L ^ ((4 : ℝ) / 5) * (L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10)) := by
    rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; norm_num
  have h71 : L = L ^ ((7 : ℝ) / 10) * (L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10)) := by
    rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; norm_num
  have hp35 : 0 < L ^ ((3 : ℝ) / 5) := Real.rpow_pos_of_pos hL_pos _
  have hp710 : 0 < L ^ ((7 : ℝ) / 10) := Real.rpow_pos_of_pos hL_pos _
  have hp45 : 0 < L ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos hL_pos _
  have h10_sq : (10 : ℝ) ^ (6 : ℕ) ≤ L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) := by nlinarith
  have h10_cu : (10 : ℝ) ^ (9 : ℕ) ≤ L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) := by
    have : (10 : ℝ) ^ (9 : ℕ) = (10 : ℝ) ^ (6 : ℕ) * 1000 := by norm_num
    rw [this]
    exact mul_le_mul h10_sq h10 (by norm_num) (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num), h67]
    exact mul_le_mul_of_nonneg_left h10 (le_of_lt hp35)
  · rw [le_div_iff₀ (by norm_num), h78]
    exact mul_le_mul_of_nonneg_left h10 (le_of_lt hp710)
  · rw [le_div_iff₀ (by positivity)]
    calc L ^ ((4 : ℝ) / 5) * (10 : ℝ) ^ (6 : ℕ)
        ≤ L ^ ((4 : ℝ) / 5) * (L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10)) :=
          mul_le_mul_of_nonneg_left h10_sq (le_of_lt hp45)
      _ = L := h81.symm
  · rw [le_div_iff₀ (by positivity)]
    calc L ^ ((7 : ℝ) / 10) * (10 : ℝ) ^ (9 : ℕ)
        ≤ L ^ ((7 : ℝ) / 10) * (L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10)) :=
          mul_le_mul_of_nonneg_left h10_cu (le_of_lt hp710)
      _ = L := h71.symm

theorem taoM0_bounds {x : ℝ} (hx : taoS4Threshold ≤ x) :
    1 ≤ taoM0 x ∧
    Real.log x / (2 * (10 : ℝ) ^ (5 : ℕ)) ≤ (taoM0 x : ℝ) ∧
    (taoM0 x : ℝ) ≤ Real.log x / (10 : ℝ) ^ (5 : ℕ) := by
  have hL := s4_log_ge hx
  have hcoeff : ((taoAlpha - 1) / 100) * Real.log x = Real.log x / (10 : ℝ) ^ (5 : ℕ) := by
    unfold taoAlpha; ring
  have hle : (taoM0 x : ℝ) ≤ Real.log x / (10 : ℝ) ^ (5 : ℕ) := by
    unfold taoM0; rw [hcoeff]; exact Nat.floor_le (by positivity)
  have hgt : Real.log x / (10 : ℝ) ^ (5 : ℕ) - 1 < (taoM0 x : ℝ) := by
    unfold taoM0; rw [hcoeff]; exact Nat.sub_one_lt_floor _
  have hlo : Real.log x / (2 * (10 : ℝ) ^ (5 : ℕ)) ≤ (taoM0 x : ℝ) := by
    norm_num at hL ⊢; linarith
  have h1_le_half : (1 : ℝ) ≤ Real.log x / (2 * (10 : ℝ) ^ (5 : ℕ)) := by
    norm_num at hL ⊢; linarith
  have h1R : (1 : ℝ) ≤ (taoM0 x : ℝ) := le_trans h1_le_half hlo
  exact ⟨by exact_mod_cast h1R, hlo, hle⟩

theorem taoN0_bounds {x : ℝ} (hx : taoS4Threshold ≤ x) :
    Real.log x / 8 ≤ (taoN0 x : ℝ) ∧ (taoN0 x : ℝ) ≤ Real.log x / 6 := by
  have hL := s4_log_ge hx
  have hL_nn : 0 ≤ Real.log x := by norm_num at hL; linarith
  have h2lo := log_two_gt_069
  have h2hi := log_two_lt_070
  have hpos : 0 < 10 * Real.log 2 := by linarith
  have hle : (taoN0 x : ℝ) ≤ Real.log x / 6 := by
    unfold taoN0
    refine le_trans (Nat.floor_le (by positivity)) ?_
    rw [div_le_div_iff₀ hpos (by norm_num)]
    nlinarith only [hL_nn, h2lo]
  have hgt : Real.log x / (10 * Real.log 2) - 1 < (taoN0 x : ℝ) := by
    unfold taoN0; exact Nat.sub_one_lt_floor _
  have hdiv : Real.log x / 7 ≤ Real.log x / (10 * Real.log 2) := by
    rw [div_le_div_iff₀ (by norm_num) hpos]
    nlinarith only [hL_nn, h2hi]
  have hlo : Real.log x / 8 ≤ (taoN0 x : ℝ) := by
    norm_num at hL ⊢; linarith
  exact ⟨hlo, hle⟩

theorem s4_y_log_bounds {x y : ℝ} (hx : taoS4Threshold ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2)) :
    0 < y ∧
    taoAlpha * Real.log x ≤ Real.log y ∧
    Real.log y ≤ taoAlpha ^ 2 * Real.log x ∧
    Real.log x / 1000 ≤ Real.log (y / x) ∧
    Real.log (y ^ taoAlpha / x) ≤ (4 / 1000 : ℝ) * Real.log x := by
  have hx_pos := s4_x_pos hx
  have hL := s4_log_ge hx
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hy_lo
  have hlo : taoAlpha * Real.log x ≤ Real.log y := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hy_lo
    rwa [Real.log_rpow hx_pos] at h
  have hhi : Real.log y ≤ taoAlpha ^ 2 * Real.log x := by
    have h := Real.log_le_log hy_pos hy_hi
    rwa [Real.log_rpow hx_pos] at h
  have hyx : Real.log (y / x) = Real.log y - Real.log x :=
    Real.log_div (ne_of_gt hy_pos) (ne_of_gt hx_pos)
  have hyax : Real.log (y ^ taoAlpha / x) = taoAlpha * Real.log y - Real.log x := by
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt hx_pos),
      Real.log_rpow hy_pos]
  have halpha : taoAlpha = 1001 / 1000 := rfl
  refine ⟨hy_pos, hlo, hhi, ?_, ?_⟩
  · rw [hyx]; rw [halpha] at hlo; linarith
  · rw [hyax]; rw [halpha] at hhi ⊢; linarith

theorem taoIy_mem_bounds {x y : ℝ} (hx : taoS4Threshold ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    {n : ℕ} (hn : n ∈ taoIy x y) :
    Real.log (y / x) / Real.log (4 / 3) + (Real.log x) ^ ((4 : ℝ) / 5) ≤ (n : ℝ) ∧
    (n : ℝ) ≤ Real.log (y ^ taoAlpha / x) / Real.log (4 / 3) - (Real.log x) ^ ((4 : ℝ) / 5) ∧
    2 * taoM0 x ≤ n ∧
    taoM0 x ≤ n - taoM0 x ∧
    n ≤ taoN0 x ∧
    ((3 ^ n : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 50) ∧
    ((3 ^ (n + taoM0 x) : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 40) := by
  have hx_pos := s4_x_pos hx
  have hL := s4_log_ge hx
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  have h43_lo := log_four_thirds_gt_quarter
  have h43_hi := log_four_thirds_le_third
  have h43_pos : 0 < Real.log (4 / 3) := by linarith
  have ⟨_, _, _, hyx_lo, hyax_hi⟩ := s4_y_log_bounds hx hy_lo hy_hi
  have hm0 := taoM0_bounds hx
  have hn0 := taoN0_bounds hx
  have hIy := Finset.mem_Icc.mp hn
  have hn_lo : Real.log (y / x) / Real.log (4 / 3) + (Real.log x) ^ ((4 : ℝ) / 5) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hIy.1)
  have hhi_nn : 0 ≤ Real.log (y ^ taoAlpha / x) / Real.log (4 / 3) - (Real.log x) ^ ((4 : ℝ) / 5) := by
    have hL45 := (s4_log_hierarchy hx).2.2.1
    have h1 : Real.log (y / x) ≤ Real.log (y ^ taoAlpha / x) := by
      have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hy_lo
      have hy_gt1 : 1 < y := lt_of_lt_of_le (s4_x_gt_one hx)
        (le_trans (by
          calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
          _ ≤ x ^ taoAlpha := Real.rpow_le_rpow_of_exponent_le (le_of_lt (s4_x_gt_one hx)) (le_of_lt taoAlpha_gt_one))
          hy_lo)
      apply Real.log_le_log (div_pos hy_pos hx_pos)
      apply div_le_div_of_nonneg_right _ (le_of_lt hx_pos)
      calc y = y ^ (1 : ℝ) := (Real.rpow_one y).symm
      _ ≤ y ^ taoAlpha := Real.rpow_le_rpow_of_exponent_le (le_of_lt hy_gt1) (le_of_lt taoAlpha_gt_one)
    have h2 : (3 / 1000 : ℝ) * Real.log x ≤ Real.log (y / x) / Real.log (4 / 3) := by
      rw [le_div_iff₀ h43_pos]; nlinarith
    have h3 : Real.log (y / x) / Real.log (4 / 3) ≤ Real.log (y ^ taoAlpha / x) / Real.log (4 / 3) :=
      div_le_div_of_nonneg_right h1 (le_of_lt h43_pos)
    norm_num at hL45 ⊢; linarith
  have hn_hi : (n : ℝ) ≤ Real.log (y ^ taoAlpha / x) / Real.log (4 / 3) - (Real.log x) ^ ((4 : ℝ) / 5) :=
    le_trans (Nat.cast_le.mpr hIy.2) (Nat.floor_le hhi_nn)
  have hn_ge_3L : (3 / 1000 : ℝ) * Real.log x ≤ (n : ℝ) := by
    have h1 : (3 / 1000 : ℝ) * Real.log x ≤ Real.log (y / x) / Real.log (4 / 3) := by
      rw [le_div_iff₀ h43_pos]; nlinarith
    have hp : 0 ≤ (Real.log x) ^ ((4 : ℝ) / 5) := Real.rpow_nonneg (le_of_lt hL_pos) _
    linarith
  have hn_le_16L : (n : ℝ) ≤ (16 / 1000 : ℝ) * Real.log x := by
    have h1 : Real.log (y ^ taoAlpha / x) / Real.log (4 / 3) ≤ (16 / 1000 : ℝ) * Real.log x := by
      rw [div_le_iff₀ h43_pos]; nlinarith
    have hp : 0 ≤ (Real.log x) ^ ((4 : ℝ) / 5) := Real.rpow_nonneg (le_of_lt hL_pos) _
    linarith
  have h2m0_le_n : 2 * taoM0 x ≤ n := by
    have hR : ((2 * taoM0 x : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; norm_num at hm0 ⊢; linarith [hm0.2.2]
    exact_mod_cast hR
  have hn_le_n0 : n ≤ taoN0 x := by
    have hR : (n : ℝ) ≤ (taoN0 x : ℝ) := by linarith [hn0.1]
    exact_mod_cast hR
  have h3n : ((3 ^ n : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 50) := by
    have h1 : ((3 ^ n : ℕ) : ℝ) = Real.exp ((n : ℝ) * Real.log 3) := by
      push_cast; rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have h2 : x ^ ((1 : ℝ) / 50) = Real.exp (Real.log x / 50) := by
      rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    have h3lt := log_three_lt_six_fifths
    nlinarith
  have h3nm0 : ((3 ^ (n + taoM0 x) : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 40) := by
    have h1 : ((3 ^ (n + taoM0 x) : ℕ) : ℝ) = Real.exp (((n + taoM0 x : ℕ) : ℝ) * Real.log 3) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; norm_cast
    have h2 : x ^ ((1 : ℝ) / 40) = Real.exp (Real.log x / 40) := by
      rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    have h3lt := log_three_lt_six_fifths
    have hsum_le : ((n + taoM0 x : ℕ) : ℝ) ≤ (17 / 1000 : ℝ) * Real.log x := by
      push_cast; norm_num at hm0 ⊢; linarith [hm0.2.2]
    nlinarith only [h3lt, hsum_le, hL_pos, show (0 : ℝ) ≤ ((n + taoM0 x : ℕ) : ℝ) from Nat.cast_nonneg _]
  exact ⟨hn_lo, hn_hi, h2m0_le_n, by omega, hn_le_n0, h3n, h3nm0⟩

theorem taoIy_card_approx {x y : ℝ} (hx : taoS4Threshold ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2)) :
    |((taoIy x y).card : ℝ) - ((taoAlpha - 1) / Real.log (4 / 3)) * Real.log y| ≤
      2 * (Real.log x) ^ ((4 : ℝ) / 5) + 2 := by
  have hx_pos := s4_x_pos hx
  have hL := s4_log_ge hx
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  have h43_lo := log_four_thirds_gt_quarter
  have h43_hi := log_four_thirds_le_third
  have h43_pos : 0 < Real.log (4 / 3) := by linarith
  have ⟨hy_pos, hy_log_lo, _, _, _⟩ := s4_y_log_bounds hx hy_lo hy_hi
  have hL45 := (s4_log_hierarchy hx).2.2.1
  set a : ℝ := Real.log (y / x) / Real.log (4 / 3) + (Real.log x) ^ ((4 : ℝ) / 5)
  set b : ℝ := Real.log (y ^ taoAlpha / x) / Real.log (4 / 3) - (Real.log x) ^ ((4 : ℝ) / 5)
  have hba : b - a = ((taoAlpha - 1) / Real.log (4 / 3)) * Real.log y - 2 * (Real.log x) ^ ((4 : ℝ) / 5) := by
    dsimp only [a, b]
    rw [Real.log_div (ne_of_gt hy_pos) (ne_of_gt hx_pos),
      Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt hx_pos),
      Real.log_rpow hy_pos]
    field_simp [ne_of_gt h43_pos]
    ring
  have ha_nn : 0 ≤ a := by
    dsimp only [a]
    have h1 : 0 ≤ Real.log (y / x) := by linarith [(s4_y_log_bounds hx hy_lo hy_hi).2.2.2.1]
    have h2 : 0 ≤ (Real.log x) ^ ((4 : ℝ) / 5) := Real.rpow_nonneg (le_of_lt hL_pos) _
    positivity
  have hdiff_ge2 : 2 ≤ b - a := by
    rw [hba]
    have hmain : (3 / 1000 : ℝ) * Real.log x ≤ ((taoAlpha - 1) / Real.log (4 / 3)) * Real.log y := by
      have h1 : Real.log x ≤ Real.log y := by
        have := taoAlpha_gt_one; nlinarith only [this, hy_log_lo, hL_pos]
      have h2 : taoAlpha - 1 = 1 / 1000 := by unfold taoAlpha; norm_num
      rw [h2, show (1 / 1000 : ℝ) / Real.log (4 / 3) * Real.log y = (Real.log y / 1000) / Real.log (4 / 3) by ring,
        le_div_iff₀ h43_pos]
      nlinarith only [h1, h43_hi, hL_pos]
    norm_num at hL hL45 ⊢
    linarith
  have hb_nn : 0 ≤ b := by linarith
  have hceil_le_fl : ⌈a⌉₊ ≤ ⌊b⌋₊ := by
    have h1 : (⌈a⌉₊ : ℝ) < a + 1 := Nat.ceil_lt_add_one ha_nn
    have h2 : b - 1 < (⌊b⌋₊ : ℝ) := Nat.sub_one_lt_floor b
    have h3 : (⌈a⌉₊ : ℝ) ≤ (⌊b⌋₊ : ℝ) := by linarith
    exact_mod_cast h3
  have hcard : (taoIy x y).card = ⌊b⌋₊ + 1 - ⌈a⌉₊ := Nat.card_Icc ⌈a⌉₊ ⌊b⌋₊
  have hcard_R : ((taoIy x y).card : ℝ) = (⌊b⌋₊ : ℝ) + 1 - (⌈a⌉₊ : ℝ) := by
    rw [hcard, Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcard_R]
  have hc1 : a ≤ (⌈a⌉₊ : ℝ) := Nat.le_ceil a
  have hc2 : (⌈a⌉₊ : ℝ) < a + 1 := Nat.ceil_lt_add_one ha_nn
  have hf1 : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb_nn
  have hf2 : b - 1 < (⌊b⌋₊ : ℝ) := Nat.sub_one_lt_floor b
  have hp45 : 0 ≤ (Real.log x) ^ ((4 : ℝ) / 5) := Real.rpow_nonneg (le_of_lt hL_pos) _
  rw [abs_le]
  constructor <;> linarith

theorem taoEPrime_mem_bounds {x : ℝ} {E : ℕ → Prop} (hx : taoS4Threshold ≤ x)
    {M : ℕ} (hM : M ∈ taoEPrime x E) :
    Odd M ∧ reachesLe x M ∧ firstPassageTime x M = taoM0 x ∧ E (firstPassageLoc x M) ∧
    Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ taoM0 x) * x ≤ (M : ℝ) ∧
    (M : ℝ) ≤ Real.exp ((Real.log x) ^ ((7 : ℝ) / 10)) * ((4 / 3 : ℝ) ^ taoM0 x) * x ∧
    x ≤ (M : ℝ) ∧
    (M : ℝ) ≤ x ^ ((101 : ℝ) / 100) := by
  have hx_pos := s4_x_pos hx
  have hL := s4_log_ge hx
  have hm0 := taoM0_bounds hx
  have hL710 := (s4_log_hierarchy hx).2.2.2
  have h43_lo := log_four_thirds_gt_quarter
  have h43_hi := log_four_thirds_le_third
  unfold taoEPrime at hM
  have hflt := Finset.mem_filter.mp hM
  have hIcc := Finset.mem_Icc.mp hflt.1
  have hM_lo : Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ taoM0 x) * x ≤ (M : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hIcc.1)
  have hM_hi : (M : ℝ) ≤ Real.exp ((Real.log x) ^ ((7 : ℝ) / 10)) * ((4 / 3 : ℝ) ^ taoM0 x) * x :=
    le_trans (Nat.cast_le.mpr hIcc.2) (Nat.floor_le (by positivity))
  have h43_pow : ((4 / 3 : ℝ) ^ taoM0 x) = Real.exp ((taoM0 x : ℝ) * Real.log (4 / 3)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hx_le_M : x ≤ (M : ℝ) := by
    have h1 : 1 ≤ Real.exp (-((Real.log x) ^ ((7 : ℝ) / 10))) * ((4 / 3 : ℝ) ^ taoM0 x) := by
      rw [h43_pow, ← Real.exp_add]
      apply Real.one_le_exp
      have hprod : Real.log x / (8 * (10 : ℝ) ^ (5 : ℕ)) ≤ (taoM0 x : ℝ) * Real.log (4 / 3) := by
        have h1' := hm0.2.1
        nlinarith
      norm_num at hL710 hprod ⊢
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hx_pos)
    linarith
  have hM_le_x101 : (M : ℝ) ≤ x ^ ((101 : ℝ) / 100) := by
    have h1 : Real.exp ((Real.log x) ^ ((7 : ℝ) / 10)) * ((4 / 3 : ℝ) ^ taoM0 x) ≤ x ^ ((1 : ℝ) / 100) := by
      rw [h43_pow, ← Real.exp_add, Real.rpow_def_of_pos hx_pos]
      apply Real.exp_le_exp.mpr
      have hprod : (taoM0 x : ℝ) * Real.log (4 / 3) ≤ Real.log x / (3 * (10 : ℝ) ^ (5 : ℕ)) := by
        have h1' := hm0.2.2
        nlinarith
      norm_num at hL710 hprod ⊢
      linarith
    have hsplit : x ^ ((101 : ℝ) / 100) = x ^ ((1 : ℝ) / 100) * x := by
      have : ((101 : ℝ) / 100) = (1 : ℝ) / 100 + 1 := by norm_num
      rw [this, Real.rpow_add hx_pos, Real.rpow_one]
    rw [hsplit]
    exact le_trans hM_hi (mul_le_mul_of_nonneg_right h1 (le_of_lt hx_pos))
  exact ⟨hflt.2.1, hflt.2.2.1, hflt.2.2.2.1, hflt.2.2.2.2, hM_lo, hM_hi, hx_le_M, hM_le_x101⟩

end ParameterBounds

/-!
## 2. Exact Affine Inversion (`\eqref{this}`) and Weight Approximation
-/

section AffineInversion

open scoped Classical

private theorem three_pow_odd_l42 (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

/-- **Exact Affine Inversion Theorem (`\eqref{this}`)**:
for `x ≥ taoS4Threshold`, `y ∈ [x^α, x^(α^2)]`, `n ∈ taoIy x y`, `k = n - taoM0 x`,
`M ∈ taoEPrime x E`, and any positive valuation list `as` of length `k` with
`|as.sum - 2k| < (log x)^(3/5)`, the equation `2^as.sum * M = 3^k * N + syrAffineConst as`
has a (unique) solution `N ∈ logOddSet y (y^α)` if and only if
`(M : ZMod (3^k)) = syrWalkMod k as 0`. -/
theorem tao_affine_inversion_iff {x y : ℝ} {E : ℕ → Prop} (hx : taoS4Threshold ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    {n : ℕ} (hn : n ∈ taoIy x y) {M : ℕ} (hM : M ∈ taoEPrime x E)
    (as : List ℕ) (hlen : as.length = n - taoM0 x) (hpos : ∀ a ∈ as, 1 ≤ a)
    (hsum_tube : |(as.sum : ℝ) - 2 * ((n - taoM0 x : ℕ) : ℝ)| < (Real.log x) ^ ((3 : ℝ) / 5)) :
    (∃ N ∈ logOddSet y (y ^ taoAlpha),
      2 ^ as.sum * M = 3 ^ (n - taoM0 x) * N + syrAffineConst as) ↔
    (M : ZMod (3 ^ (n - taoM0 x))) = syrWalkMod (n - taoM0 x) as 0 := by
  set k := n - taoM0 x
  have hx_pos := s4_x_pos hx
  have hL := s4_log_ge hx
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  have hm0 := taoM0_bounds hx
  have hIy := taoIy_mem_bounds hx hy_lo hy_hi hn
  have hEp := taoEPrime_mem_bounds hx hM
  have ⟨hy_pos, _, _, _, _⟩ := s4_y_log_bounds hx hy_lo hy_hi
  have hk_pos : 1 ≤ k := by omega
  have h3k_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  constructor
  · rintro ⟨N, _, heq⟩
    have hcast :
        ((2 ^ as.sum * M : ℕ) : ZMod (3 ^ k)) =
          ((3 ^ k * N + syrAffineConst as : ℕ) : ZMod (3 ^ k)) :=
      congrArg Nat.cast heq
    push_cast at hcast
    have h3k0 : ((3 ^ k : ℕ) : ZMod (3 ^ k)) = 0 := ZMod.natCast_self (3 ^ k)
    push_cast at h3k0
    rw [h3k0, zero_mul, zero_add, syrAffineConst_mod_three_pow k as] at hcast
    have hmul := congrArg (fun z => inv2ModThreePow k ^ as.sum * z) hcast
    have hcancel : inv2ModThreePow k ^ as.sum * (2 : ZMod (3 ^ k)) ^ as.sum = 1 := by
      rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
    simpa [← mul_assoc, hcancel] using hmul
  · intro hcong
    -- 1. Show `syrAffineConst as < 2^as.sum * M`
    have h3k_le_x150 : ((3 ^ k : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 50) := by
      have h1 : 3 ^ k ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n (taoM0 x))
      exact le_trans (by exact_mod_cast h1) hIy.2.2.2.2.2.1
    have h3k_lt_M : 3 ^ k < M := by
      have h1 : x ^ ((1 : ℝ) / 50) < x := by
        calc x ^ ((1 : ℝ) / 50) < x ^ (1 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt (s4_x_gt_one hx) (by norm_num)
          _ = x := Real.rpow_one x
      have hR : ((3 ^ k : ℕ) : ℝ) < (M : ℝ) := lt_of_le_of_lt h3k_le_x150 (lt_of_lt_of_le h1 hEp.2.2.2.2.2.2.1)
      exact_mod_cast hR
    have haff_lt : syrAffineConst as < 2 ^ as.sum * M := by
      have hlt1 := syrAffineConst_lt as
      rw [hlen] at hlt1
      have hlt2 : 3 ^ k * 2 ^ as.sum < M * 2 ^ as.sum :=
        Nat.mul_lt_mul_of_pos_right h3k_lt_M (Nat.two_pow_pos _)
      linarith
    -- 2. Divisibility by `3^k`
    have hdvd : 3 ^ k ∣ 2 ^ as.sum * M - syrAffineConst as := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (le_of_lt haff_lt)]
      push_cast
      rw [syrAffineConst_mod_three_pow k as, hcong, sub_self]
    let N : ℕ := (2 ^ as.sum * M - syrAffineConst as) / 3 ^ k
    have hNeq : 2 ^ as.sum * M = 3 ^ k * N + syrAffineConst as := by
      change 2 ^ as.sum * M = 3 ^ k * ((2 ^ as.sum * M - syrAffineConst as) / 3 ^ k) + syrAffineConst as
      rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel (le_of_lt haff_lt)]
    -- 3. `Odd N`
    have has_ne : as ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen; omega
    have hsum_pos : 1 ≤ as.sum := by
      cases as with
      | nil => exact absurd rfl has_ne
      | cons a rest =>
        simp only [List.sum_cons]
        have := hpos a (by simp)
        omega
    have hN_odd : Odd N := by
      have h2ev : (2 ^ as.sum * M) % 2 = 0 := by
        rcases dvd_pow_self 2 (by omega : as.sum ≠ 0) with ⟨q, hq⟩
        rw [hq, mul_assoc]; exact Nat.mul_mod_right 2 _
      have haff_odd := syrAffineConst_odd has_ne hpos
      have h3odd := three_pow_odd_l42 k
      have hmod : (3 ^ k * N + syrAffineConst as) % 2 = 0 := by rw [← hNeq]; exact h2ev
      rw [Nat.add_mod, Nat.mul_mod, h3odd, haff_odd] at hmod
      exact Nat.odd_iff.mpr (by omega)
    -- 4. Range `y ≤ N ≤ y^taoAlpha`
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hx_pos hEp.2.2.2.2.2.2.1
    have hNR : (N : ℝ) = (((2 : ℝ) ^ as.sum * (M : ℝ) - (syrAffineConst as : ℝ)) / ((3 ^ k : ℕ) : ℝ)) := by
      have h1 : ((3 ^ k : ℕ) : ℝ) * (N : ℝ) = (2 : ℝ) ^ as.sum * (M : ℝ) - (syrAffineConst as : ℝ) := by
        have hcast : ((2 ^ as.sum * M : ℕ) : ℝ) = ((3 ^ k * N + syrAffineConst as : ℕ) : ℝ) :=
          congrArg Nat.cast hNeq
        push_cast at hcast ⊢; linarith
      have hne : ((3 ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h3k_pos)
      field_simp [hne]; linarith
    have haff_ratio : (syrAffineConst as : ℝ) / ((2 : ℝ) ^ as.sum * (M : ℝ)) ≤ 1 / 2 := by
      have h1 : (syrAffineConst as : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ as.sum := by
        have hlt := syrAffineConst_le as
        rw [hlen] at hlt
        exact_mod_cast hlt
      have h2 : ((3 ^ k : ℕ) : ℝ) / (M : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hM_pos]
        have h1' : x ^ ((1 : ℝ) / 50) ≤ x / 2 := by
          have hx1 := s4_x_gt_one hx
          have hlog2 := log_two_lt_070
          have hpow : x ^ ((1 : ℝ) / 50) = Real.exp (Real.log x / 50) := by
            rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
          have hx2 : x / 2 = Real.exp (Real.log x - Real.log 2) := by
            rw [Real.exp_sub, Real.exp_log hx_pos, Real.exp_log (by norm_num)]
          rw [hpow, hx2]
          apply Real.exp_le_exp.mpr
          norm_num at hL ⊢; linarith
        linarith [hEp.2.2.2.2.2.2.1]
      rw [div_le_iff₀ (by positivity)]
      have h3 := (div_le_iff₀ hM_pos).mp h2
      have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ as.sum)
      linarith
    have hN_sand_lo : (1 / 2 : ℝ) * ((2 : ℝ) ^ as.sum / ((3 ^ k : ℕ) : ℝ)) * (M : ℝ) ≤ (N : ℝ) := by
      rw [hNR]
      have h1 : (syrAffineConst as : ℝ) ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ as.sum * (M : ℝ)) :=
        (div_le_iff₀ (by positivity)).mp haff_ratio
      have h3p : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr h3k_pos
      rw [le_div_iff₀ h3p]
      have : (1 / 2 : ℝ) * ((2 : ℝ) ^ as.sum / ((3 ^ k : ℕ) : ℝ)) * (M : ℝ) * ((3 ^ k : ℕ) : ℝ) =
          (1 / 2 : ℝ) * ((2 : ℝ) ^ as.sum * (M : ℝ)) := by field_simp [ne_of_gt h3p]
      linarith
    have hN_sand_hi : (N : ℝ) ≤ ((2 : ℝ) ^ as.sum / ((3 ^ k : ℕ) : ℝ)) * (M : ℝ) := by
      rw [hNR]
      have h3p : (0 : ℝ) < ((3 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr h3k_pos
      rw [div_le_iff₀ h3p]
      have : ((2 : ℝ) ^ as.sum / ((3 ^ k : ℕ) : ℝ)) * (M : ℝ) * ((3 ^ k : ℕ) : ℝ) =
          (2 : ℝ) ^ as.sum * (M : ℝ) := by field_simp [ne_of_gt h3p]
      linarith [Nat.cast_nonneg (α := ℝ) (syrAffineConst as)]
    -- Compute `log ((2^as.sum / 3^k) * M)` and compare to `log y` and `taoAlpha * log y`
    have hlog_main :
        Real.log (((2 : ℝ) ^ as.sum / ((3 ^ k : ℕ) : ℝ)) * (M : ℝ)) =
          ((as.sum : ℝ) - 2 * (k : ℝ)) * Real.log 2 + (k : ℝ) * Real.log (4 / 3) + Real.log (M : ℝ) := by
      have h2p : (2 : ℝ) ^ as.sum ≠ 0 := by positivity
      have h3p : ((3 ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h3k_pos)
      rw [Real.log_mul (div_ne_zero h2p h3p) (ne_of_gt hM_pos),
        Real.log_div h2p h3p, Real.log_pow, Nat.cast_pow, Real.log_pow,
        Real.log_div (by norm_num) (by norm_num)]
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; push_cast; ring
      rw [h4]; push_cast; ring
    have hlogM_lo :
        -((Real.log x) ^ ((7 : ℝ) / 10)) + (taoM0 x : ℝ) * Real.log (4 / 3) + Real.log x ≤ Real.log (M : ℝ) := by
      have h := Real.log_le_log (by positivity) hEp.2.2.2.2.1
      rw [Real.log_mul (by positivity) (ne_of_gt hx_pos),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow] at h
      exact h
    have hlogM_hi :
        Real.log (M : ℝ) ≤ (Real.log x) ^ ((7 : ℝ) / 10) + (taoM0 x : ℝ) * Real.log (4 / 3) + Real.log x := by
      have h := Real.log_le_log hM_pos hEp.2.2.2.2.2.1
      rw [Real.log_mul (by positivity) (ne_of_gt hx_pos),
        Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow] at h
      exact h
    have hkm0 : (k : ℝ) + (taoM0 x : ℝ) = (n : ℝ) := by
      have : k + taoM0 x = n := Nat.sub_add_cancel (by omega)
      exact_mod_cast this
    have h43_lo := log_four_thirds_gt_quarter
    have h43_pos : 0 < Real.log (4 / 3) := by linarith
    have hhier := s4_log_hierarchy hx
    have hL710_gt1 : (1 : ℝ) ≤ (Real.log x) ^ ((7 : ℝ) / 10) := by
      have hL1 : 1 ≤ Real.log x := by norm_num at hL; linarith
      exact Real.one_le_rpow hL1 (by norm_num)
    have hgap : (Real.log x) ^ ((7 : ℝ) / 10) + (Real.log x) ^ ((3 : ℝ) / 5) + 1 ≤
        (Real.log x) ^ ((4 : ℝ) / 5) * Real.log (4 / 3) := by
      have h1 : (Real.log x) ^ ((7 : ℝ) / 10) + (Real.log x) ^ ((3 : ℝ) / 5) + 1 ≤
          3 * (Real.log x) ^ ((7 : ℝ) / 10) := by linarith [hhier.1, hL710_gt1]
      have h2 : 3 * (Real.log x) ^ ((7 : ℝ) / 10) ≤ (1 / 4 : ℝ) * (Real.log x) ^ ((4 : ℝ) / 5) := by
        linarith [hhier.2.1]
      have h3 : (1 / 4 : ℝ) * (Real.log x) ^ ((4 : ℝ) / 5) ≤ (Real.log x) ^ ((4 : ℝ) / 5) * Real.log (4 / 3) := by
        have hp : 0 ≤ (Real.log x) ^ ((4 : ℝ) / 5) := Real.rpow_nonneg (le_of_lt hL_pos) _
        nlinarith
      linarith
    have hlog2_lt1 : Real.log 2 < 1 := lt_trans log_two_lt_070 (by norm_num)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL35_nn : 0 ≤ (Real.log x) ^ ((3 : ℝ) / 5) := Real.rpow_nonneg (le_of_lt hL_pos) _
    have htube_lo : -((Real.log x) ^ ((3 : ℝ) / 5)) ≤ ((as.sum : ℝ) - 2 * (k : ℝ)) * Real.log 2 := by
      have h1 := (abs_lt.mp hsum_tube).1
      nlinarith only [h1, hlog2_lt1, hlog2_pos, hL35_nn]
    have htube_hi : ((as.sum : ℝ) - 2 * (k : ℝ)) * Real.log 2 ≤ (Real.log x) ^ ((3 : ℝ) / 5) := by
      have h1 := (abs_lt.mp hsum_tube).2
      nlinarith only [h1, hlog2_lt1, hlog2_pos, hL35_nn]
    have hN_ge_y : y ≤ (N : ℝ) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_sand_lo
      rw [← Real.log_le_log_iff hy_pos hN_pos]
      have hlog_lo : Real.log ((1 / 2 : ℝ) * ((2 : ℝ) ^ as.sum / ((3 ^ k : ℕ) : ℝ)) * (M : ℝ)) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by positivity) hN_sand_lo
      have hlog_half : Real.log ((1 / 2 : ℝ) * ((2 : ℝ) ^ as.sum / ((3 ^ k : ℕ) : ℝ)) * (M : ℝ)) =
          Real.log (((2 : ℝ) ^ as.sum / ((3 ^ k : ℕ) : ℝ)) * (M : ℝ)) - Real.log 2 := by
        rw [mul_assoc, Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv]; ring
      have hn_lo_mul : Real.log (y / x) + (Real.log x) ^ ((4 : ℝ) / 5) * Real.log (4 / 3) ≤
          (n : ℝ) * Real.log (4 / 3) := by
        have h1 := mul_le_mul_of_nonneg_right hIy.1 (le_of_lt h43_pos)
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt h43_pos)] at h1
        exact h1
      rw [Real.log_div (ne_of_gt hy_pos) (ne_of_gt hx_pos)] at hn_lo_mul
      rw [hlog_half, hlog_main] at hlog_lo
      have hcomb : (k : ℝ) * Real.log (4 / 3) + (taoM0 x : ℝ) * Real.log (4 / 3) = (n : ℝ) * Real.log (4 / 3) := by
        rw [← add_mul, hkm0]
      linarith only [hlog_lo, hlogM_lo, hn_lo_mul, hcomb, htube_lo, hgap, hlog2_lt1]
    have hN_le_ya : (N : ℝ) ≤ y ^ taoAlpha := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hy_pos hN_ge_y
      rw [← Real.log_le_log_iff hN_pos (Real.rpow_pos_of_pos hy_pos _), Real.log_rpow hy_pos]
      have hlog_hi : Real.log (N : ℝ) ≤ Real.log (((2 : ℝ) ^ as.sum / ((3 ^ k : ℕ) : ℝ)) * (M : ℝ)) :=
        Real.log_le_log hN_pos hN_sand_hi
      have hn_hi_mul : (n : ℝ) * Real.log (4 / 3) ≤
          Real.log (y ^ taoAlpha / x) - (Real.log x) ^ ((4 : ℝ) / 5) * Real.log (4 / 3) := by
        have h1 := mul_le_mul_of_nonneg_right hIy.2.1 (le_of_lt h43_pos)
        rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt h43_pos)] at h1
        exact h1
      rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt hx_pos),
        Real.log_rpow hy_pos] at hn_hi_mul
      rw [hlog_main] at hlog_hi
      have hcomb : (k : ℝ) * Real.log (4 / 3) + (taoM0 x : ℝ) * Real.log (4 / 3) = (n : ℝ) * Real.log (4 / 3) := by
        rw [← add_mul, hkm0]
      linarith only [hlog_hi, hlogM_hi, hn_hi_mul, hcomb, htube_hi, hgap]
    refine ⟨N, ?_, hNeq⟩
    unfold logOddSet
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hN_ge_y, Nat.le_floor hN_le_ya⟩, hN_odd⟩

/-- **Exact Inversion Weight Approximation**:
under the hypotheses of `tao_affine_inversion_iff`,
`logOddProb y (y^α) (fun N => 2^as.sum * M = 3^k * N + syrAffineConst as)` equals
`(if (M : ZMod (3^k)) = syrWalkMod k as 0 then ((1/2)^as.sum * 3^k / M) / (((α - 1)/2) * log y) else 0)`
up to relative error `≤ 6 * x^(-1/2)`. -/
theorem tao_inversion_weight_approx {x y : ℝ} {E : ℕ → Prop} (hx : taoS4Threshold ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    {n : ℕ} (hn : n ∈ taoIy x y) {M : ℕ} (hM : M ∈ taoEPrime x E)
    (as : List ℕ) (hlen : as.length = n - taoM0 x) (hpos : ∀ a ∈ as, 1 ≤ a)
    (hsum_tube : |(as.sum : ℝ) - 2 * ((n - taoM0 x : ℕ) : ℝ)| < (Real.log x) ^ ((3 : ℝ) / 5)) :
    let k := n - taoM0 x
    let main : ℝ :=
      if (M : ZMod (3 ^ k)) = syrWalkMod k as 0 then
        ((1 / 2 : ℝ) ^ as.sum * ((3 ^ k : ℕ) : ℝ) / (M : ℝ)) / (((taoAlpha - 1) / 2) * Real.log y)
      else 0
    |logOddProb y (y ^ taoAlpha) (fun N => 2 ^ as.sum * M = 3 ^ k * N + syrAffineConst as) - main| ≤
      6 * x ^ (-(1 / 2 : ℝ)) * main := by
  intro k main
  have hx_pos := s4_x_pos hx
  have hL := s4_log_ge hx
  have hIy := taoIy_mem_bounds hx hy_lo hy_hi hn
  have hEp := taoEPrime_mem_bounds hx hM
  have ⟨hy_pos, hy_log_lo, _, _, _⟩ := s4_y_log_bounds hx hy_lo hy_hi
  have h3k_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have hiff := tao_affine_inversion_iff hx hy_lo hy_hi hn hM as hlen hpos hsum_tube
  by_cases hcong : (M : ZMod (3 ^ k)) = syrWalkMod k as 0
  · rcases hiff.mpr hcong with ⟨N₀, hN₀_mem, hN₀_eq⟩
    change 2 ^ as.sum * M = 3 ^ k * N₀ + syrAffineConst as at hN₀_eq
    have hflt_eq :
        (logOddSet y (y ^ taoAlpha)).filter (fun N => 2 ^ as.sum * M = 3 ^ k * N + syrAffineConst as) =
          {N₀} := by
      ext N
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hNeq⟩
        have hmul : 3 ^ k * N = 3 ^ k * N₀ := by omega
        exact Nat.eq_of_mul_eq_mul_left h3k_pos hmul
      · rintro rfl; exact ⟨hN₀_mem, hN₀_eq⟩
    have hprob_eq :
        logOddProb y (y ^ taoAlpha) (fun N => 2 ^ as.sum * M = 3 ^ k * N + syrAffineConst as) =
          ((1 : ℝ) / (N₀ : ℝ)) / logOddSum y (y ^ taoAlpha) := by
      unfold logOddProb
      rw [Finset.sum_congr (s₂ := {N₀}) (by
        rw [← hflt_eq]; ext N; simp) (fun _ _ => rfl), Finset.sum_singleton]
    have hmain_eq :
        main = ((1 / 2 : ℝ) ^ as.sum * ((3 ^ k : ℕ) : ℝ) / (M : ℝ)) / (((taoAlpha - 1) / 2) * Real.log y) := by
      dsimp only [main]; simp [hcong]
    -- Compare `1 / N₀` to `((1/2)^as.sum * 3^k / M)` (relative error `≤ 2 * x^(-1/2)`)
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hx_pos hEp.2.2.2.2.2.2.1
    have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by
      have h1 : ⌈y⌉₊ ≤ N₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hN₀_mem).1).1
      exact lt_of_lt_of_le hy_pos (le_trans (Nat.le_ceil y) (Nat.cast_le.mpr h1))
    set A0 : ℝ := (1 / 2 : ℝ) ^ as.sum * ((3 ^ k : ℕ) : ℝ) / (M : ℝ)
    have hA0_pos : 0 < A0 := by dsimp only [A0]; positivity
    have h3k_div_M : ((3 ^ k : ℕ) : ℝ) / (M : ℝ) ≤ x ^ (-(1 / 2 : ℝ)) := by
      have h1 : ((3 ^ k : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 50) :=
        le_trans (by exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.sub_le n (taoM0 x)))
          hIy.2.2.2.2.2.1
      have h2 : x ^ ((1 : ℝ) / 50) / x ≤ x ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x, ← Real.rpow_add hx_pos]
        exact Real.rpow_le_rpow_of_exponent_le (le_of_lt (s4_x_gt_one hx)) (by norm_num)
      calc
        ((3 ^ k : ℕ) : ℝ) / (M : ℝ) ≤ x ^ ((1 : ℝ) / 50) / x :=
          div_le_div₀ (by positivity) h1 hx_pos hEp.2.2.2.2.2.2.1
        _ ≤ x ^ (-(1 / 2 : ℝ)) := h2
    have hx_half_le : x ^ (-(1 / 2 : ℝ)) ≤ 1 / 10 := by
      rw [Real.rpow_def_of_pos hx_pos]
      have h1 : Real.exp (Real.log x * -(1 / 2 : ℝ)) ≤ Real.exp (-3) := by
        apply Real.exp_le_exp.mpr; norm_num at hL ⊢; linarith
      have h2 : Real.exp (-3 : ℝ) ≤ 1 / 10 := by
        rw [Real.exp_neg]
        have h3 : (10 : ℝ) ≤ Real.exp 3 := by
          have h := Real.add_one_le_exp (1 : ℝ)
          have he3 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
          have hgt : (27 / 10 : ℝ) ≤ Real.exp 1 := by
            have := Real.exp_one_gt_d9; linarith
          rw [he3]
          calc (10 : ℝ) ≤ (27 / 10 : ℝ) ^ (3 : ℕ) := by norm_num
            _ ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hgt 3
        rw [inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]
        linarith
      exact le_trans h1 h2
    have hN₀_ratio_le1 : (N₀ : ℝ) * A0 ≤ 1 := by
      have hcast : ((3 ^ k : ℕ) : ℝ) * (N₀ : ℝ) ≤ (2 : ℝ) ^ as.sum * (M : ℝ) := by
        have h1 : 3 ^ k * N₀ ≤ 2 ^ as.sum * M := by omega
        exact_mod_cast h1
      dsimp only [A0]
      have hrew : (N₀ : ℝ) * ((1 / 2 : ℝ) ^ as.sum * ((3 ^ k : ℕ) : ℝ) / (M : ℝ)) =
          (((3 ^ k : ℕ) : ℝ) * (N₀ : ℝ)) / ((2 : ℝ) ^ as.sum * (M : ℝ)) := by
        rw [one_div_pow]; field_simp [ne_of_gt hM_pos]
      rw [hrew, div_le_one (by positivity)]
      exact hcast
    have hN₀_ratio_ge : 1 - x ^ (-(1 / 2 : ℝ)) ≤ (N₀ : ℝ) * A0 := by
      have hcast : (2 : ℝ) ^ as.sum * (M : ℝ) - ((3 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ as.sum ≤
          ((3 ^ k : ℕ) : ℝ) * (N₀ : ℝ) := by
        have haff := syrAffineConst_le as
        rw [hlen] at haff
        have haffR : (syrAffineConst as : ℝ) ≤ ((3 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ as.sum := by
          exact_mod_cast haff
        have heqR : (2 : ℝ) ^ as.sum * (M : ℝ) =
            ((3 ^ k : ℕ) : ℝ) * (N₀ : ℝ) + (syrAffineConst as : ℝ) := by exact_mod_cast hN₀_eq
        linarith
      dsimp only [A0]
      have hrew : (N₀ : ℝ) * ((1 / 2 : ℝ) ^ as.sum * ((3 ^ k : ℕ) : ℝ) / (M : ℝ)) =
          (((3 ^ k : ℕ) : ℝ) * (N₀ : ℝ)) / ((2 : ℝ) ^ as.sum * (M : ℝ)) := by
        rw [one_div_pow]; field_simp [ne_of_gt hM_pos]
      rw [hrew, le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right h3k_div_M (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ as.sum * (M : ℝ))
      have hcancel : ((3 ^ k : ℕ) : ℝ) / (M : ℝ) * ((2 : ℝ) ^ as.sum * (M : ℝ)) =
          ((3 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ as.sum := by field_simp [ne_of_gt hM_pos]
      rw [hcancel] at hmul
      linarith
    have hinvN_lo : A0 ≤ (1 : ℝ) / (N₀ : ℝ) := by
      rw [le_div_iff₀ hN₀_pos]; linarith
    have hinvN_hi : (1 : ℝ) / (N₀ : ℝ) ≤ (1 + 2 * x ^ (-(1 / 2 : ℝ))) * A0 := by
      rw [div_le_iff₀ hN₀_pos]
      have h1 : (1 : ℝ) ≤ (1 + 2 * x ^ (-(1 / 2 : ℝ))) * (1 - x ^ (-(1 / 2 : ℝ))) := by
        have hpos_x : 0 ≤ x ^ (-(1 / 2 : ℝ)) := by positivity
        nlinarith only [hpos_x, hx_half_le]
      calc (1 : ℝ) ≤ (1 + 2 * x ^ (-(1 / 2 : ℝ))) * (1 - x ^ (-(1 / 2 : ℝ))) := h1
        _ ≤ (1 + 2 * x ^ (-(1 / 2 : ℝ))) * ((N₀ : ℝ) * A0) :=
            mul_le_mul_of_nonneg_left hN₀_ratio_ge (by positivity)
        _ = (1 + 2 * x ^ (-(1 / 2 : ℝ))) * A0 * (N₀ : ℝ) := by ring
    -- Compare `logOddSum y (y^α)` to `W = ((α - 1)/2) * log y` (relative error `≤ x^(-1/2)`)
    set W : ℝ := ((taoAlpha - 1) / 2) * Real.log y
    have hW_pos : 0 < W := by
      dsimp only [W]
      have h1 : 0 < taoAlpha - 1 := sub_pos.mpr taoAlpha_gt_one
      have h2 : 0 < Real.log y := by
        have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
        have hta := taoAlpha_pos
        nlinarith only [hta, hy_log_lo, hL_pos]
      positivity
    have hy_ge_x : x ≤ y := le_trans (by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ taoAlpha := Real.rpow_le_rpow_of_exponent_le (le_of_lt (s4_x_gt_one hx)) (le_of_lt taoAlpha_gt_one))
      hy_lo
    have hy_ge_2pow : (2 : ℝ) ^ (1001 : ℕ) ≤ y := le_trans taoS4Threshold_ge_two_pow (le_trans hx hy_ge_x)
    have hy_ge4 : 4 ≤ y := by
      have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ (1001 : ℕ) := by
        calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (1001 : ℕ) := pow_le_pow_right₀ (by norm_num) (by decide)
      exact le_trans h4_le hy_ge_2pow
    have h2y_le_ya : 2 * y ≤ y ^ taoAlpha := by
      have hpow : (2 : ℝ) ≤ y ^ ((1 : ℝ) / 1000) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ ((1001 : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = ((2 : ℝ) ^ (1001 : ℕ)) ^ ((1 : ℝ) / 1000) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ y ^ ((1 : ℝ) / 1000) := Real.rpow_le_rpow (by positivity) hy_ge_2pow (by norm_num)
      have hsplit : y ^ taoAlpha = y * y ^ ((1 : ℝ) / 1000) := by
        have : taoAlpha = 1 + (1 : ℝ) / 1000 := by unfold taoAlpha; norm_num
        rw [this, Real.rpow_add hy_pos, Real.rpow_one]
      rw [hsplit]
      have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt hy_pos)
      linarith
    have hS_approx := logOddSum_approx_sharp hy_ge4 h2y_le_ya
    have hlog_ya_y : (1 / 2 : ℝ) * Real.log (y ^ taoAlpha / y) = W := by
      rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hy_pos _)) (ne_of_gt hy_pos),
        Real.log_rpow hy_pos]
      dsimp only [W]; ring
    rw [hlog_ya_y] at hS_approx
    have h1_div_y : 1 / y ≤ x ^ (-(1 / 2 : ℝ)) * W := by
      have hW_ge1 : (1 : ℝ) ≤ W := by
        dsimp only [W]
        have h1 : taoAlpha - 1 = 1 / 1000 := by unfold taoAlpha; norm_num
        have h2 : taoAlpha = 1001 / 1000 := rfl
        rw [h1]; rw [h2] at hy_log_lo; norm_num at hL ⊢; linarith
      have h1y : 1 / y ≤ x ^ (-(1 / 2 : ℝ)) := by
        have h1 : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx_pos hy_ge_x
        have h2 : 1 / x ≤ x ^ (-(1 / 2 : ℝ)) := by
          rw [one_div, ← Real.rpow_neg_one x]
          exact Real.rpow_le_rpow_of_exponent_le (le_of_lt (s4_x_gt_one hx)) (by norm_num)
        linarith
      have hpos_x : 0 ≤ x ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith only [h1y, hW_ge1, hpos_x]
    set S := logOddSum y (y ^ taoAlpha)
    have hS_lo : (1 - x ^ (-(1 / 2 : ℝ))) * W ≤ S := by
      have := (abs_le.mp hS_approx).1; linarith
    have hS_hi : S ≤ (1 + x ^ (-(1 / 2 : ℝ))) * W := by
      have := (abs_le.mp hS_approx).2; linarith
    have h1mx_pos : 0 < (1 - x ^ (-(1 / 2 : ℝ))) * W :=
      mul_pos (by linarith) hW_pos
    have hS_pos : 0 < S := lt_of_lt_of_le h1mx_pos hS_lo
    -- Combine numerator and denominator bounds
    rw [hprob_eq, hmain_eq]
    change |((1 : ℝ) / (N₀ : ℝ)) / S - A0 / W| ≤ 6 * x ^ (-(1 / 2 : ℝ)) * (A0 / W)
    rw [abs_le]
    have hpos_x : 0 ≤ x ^ (-(1 / 2 : ℝ)) := by positivity
    constructor
    · -- Lower bound: `(1 / N₀) / S ≥ A0 / ((1 + δ) W) ≥ (1 - δ) (A0 / W) ≥ (1 - 6 δ) (A0 / W)`
      have h1 : A0 / ((1 + x ^ (-(1 / 2 : ℝ))) * W) ≤ ((1 : ℝ) / (N₀ : ℝ)) / S :=
        div_le_div₀ (by positivity) hinvN_lo hS_pos hS_hi
      have h2 : (1 - x ^ (-(1 / 2 : ℝ))) * (A0 / W) ≤ A0 / ((1 + x ^ (-(1 / 2 : ℝ))) * W) := by
        rw [le_div_iff₀ (by positivity)]
        have hrew : (1 - x ^ (-(1 / 2 : ℝ))) * (A0 / W) * ((1 + x ^ (-(1 / 2 : ℝ))) * W) =
            (1 - (x ^ (-(1 / 2 : ℝ))) ^ 2) * A0 := by field_simp [ne_of_gt hW_pos]; ring
        rw [hrew]
        have hsq : 0 ≤ (x ^ (-(1 / 2 : ℝ))) ^ 2 := sq_nonneg _
        nlinarith only [hsq, hA0_pos]
      have h3 : (1 - 6 * x ^ (-(1 / 2 : ℝ))) * (A0 / W) ≤ (1 - x ^ (-(1 / 2 : ℝ))) * (A0 / W) := by
        have hAW_nn : 0 ≤ A0 / W := by positivity
        nlinarith only [hpos_x, hAW_nn]
      linarith
    · -- Upper bound: `(1 / N₀) / S ≤ (1 + 2 δ) A0 / ((1 - δ) W) ≤ (1 + 6 δ) (A0 / W)`
      have h1 : ((1 : ℝ) / (N₀ : ℝ)) / S ≤ ((1 + 2 * x ^ (-(1 / 2 : ℝ))) * A0) / ((1 - x ^ (-(1 / 2 : ℝ))) * W) :=
        div_le_div₀ (by positivity) hinvN_hi h1mx_pos hS_lo
      have h2 : ((1 + 2 * x ^ (-(1 / 2 : ℝ))) * A0) / ((1 - x ^ (-(1 / 2 : ℝ))) * W) ≤
          (1 + 6 * x ^ (-(1 / 2 : ℝ))) * (A0 / W) := by
        rw [div_le_iff₀ h1mx_pos]
        have hrew : (1 + 6 * x ^ (-(1 / 2 : ℝ))) * (A0 / W) * ((1 - x ^ (-(1 / 2 : ℝ))) * W) =
            (1 + 6 * x ^ (-(1 / 2 : ℝ))) * (1 - x ^ (-(1 / 2 : ℝ))) * A0 := by
          field_simp [ne_of_gt hW_pos]
        rw [hrew]
        have hpoly : 1 + 2 * x ^ (-(1 / 2 : ℝ)) ≤ (1 + 6 * x ^ (-(1 / 2 : ℝ))) * (1 - x ^ (-(1 / 2 : ℝ))) := by
          nlinarith only [hpos_x, hx_half_le]
        exact mul_le_mul_of_nonneg_right hpoly (le_of_lt hA0_pos)
      linarith
  · -- Non-congruent case: filter is empty so both sides are `0`
    have hflt_empty :
        (logOddSet y (y ^ taoAlpha)).filter (fun N => 2 ^ as.sum * M = 3 ^ k * N + syrAffineConst as) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro N hN hEq
      exact hcong (hiff.mp ⟨N, hN, hEq⟩)
    have hprob0 : logOddProb y (y ^ taoAlpha) (fun N => 2 ^ as.sum * M = 3 ^ k * N + syrAffineConst as) = 0 := by
      unfold logOddProb
      rw [Finset.sum_congr (s₂ := ∅) (by rw [← hflt_empty]; ext N; simp) (fun _ _ => rfl),
        Finset.sum_empty, zero_div]
    have hmain0 : main = 0 := by dsimp only [main]; simp [hcong]
    rw [hprob0, hmain0]
    simp

end AffineInversion

/-!
## 3. Corrected Tao (2019), Lemma 4.2 (`loam`): Uniform Bound `taoCn x E n X ≤ 3`
-/

section Lemma42Loam

open scoped Classical

private theorem sum_linear_geom_fin_le (P : ℕ) :
    ∑ a : Fin P, ((a.val + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (a.val + 1) ≤ 2 := by
  have hclosed :
      ∑ a : Fin P, ((a.val + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (a.val + 1) =
        2 - ((P + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ P := by
    induction P with
    | zero => simp
    | succ P ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      push_cast
      rw [pow_succ]
      ring
  rw [hclosed]
  have hnn : (0 : ℝ) ≤ ((P + 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ P := by positivity
  linarith

private theorem sum_last_mul_geomTupleWeight_le {m P : ℕ} (hm : 1 ≤ m) :
    ∑ t : Fin m → Fin P,
      (((t ⟨m - 1, by omega⟩).val + 1 : ℕ) : ℝ) * geomTupleWeight t ≤ 2 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  let e : (Fin (m' + 1) → Fin P) ≃ (Fin m' → Fin P) × Fin P :=
    { toFun := fun t => (fun i => t i.castSucc, t (Fin.last m'))
      invFun := fun p => Fin.lastCases p.2 p.1
      left_inv := fun t => by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      right_inv := fun p => by
        apply Prod.ext
        · funext i; simp
        · simp }
  have hwt : ∀ t : Fin (m' + 1) → Fin P,
      geomTupleWeight t = geomTupleWeight (e t).1 * (1 / 2 : ℝ) ^ (((e t).2).val + 1) := by
    intro t
    unfold geomTupleWeight
    rw [Fin.sum_univ_castSucc, pow_add]
    rfl
  have hreidx :=
    Fintype.sum_equiv e
      (fun t => (((t ⟨m' + 1 - 1, by omega⟩).val + 1 : ℕ) : ℝ) * geomTupleWeight t)
      (fun p => geomTupleWeight p.1 * (((p.2.val + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (p.2.val + 1)))
      (fun t => by
        have hidx : (⟨m' + 1 - 1, by omega⟩ : Fin (m' + 1)) = Fin.last m' := by
          apply Fin.ext; simp [Fin.val_last]
        rw [hidx, hwt t]
        simp only [e, Equiv.coe_fn_mk]
        ring)
  rw [hreidx, Fintype.sum_prod_type]
  have hfac :
      ∑ t' : Fin m' → Fin P,
        ∑ a : Fin P, geomTupleWeight t' * (((a.val + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (a.val + 1)) =
      (∑ t' : Fin m' → Fin P, geomTupleWeight t') *
        (∑ a : Fin P, ((a.val + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (a.val + 1)) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfac, sum_geomTupleWeight m' P]
  have h1 : (1 - (1 / 2 : ℝ) ^ P) ^ m' ≤ 1 :=
    pow_le_one₀ (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := P)])
      (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ P by positivity])
  have h2 := sum_linear_geom_fin_le P
  have hnn1 : 0 ≤ (1 - (1 / 2 : ℝ) ^ P) ^ m' :=
    pow_nonneg (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := P)]) m'
  have hnn2 : 0 ≤ ∑ a : Fin P, ((a.val + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (a.val + 1) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith

private theorem syracuseStep_le_two_mul {u : ℕ} (hu : Odd u) :
    syracuseStep u ≤ 2 * u := by
  have hv := syracuseVal_pos_of_odd hu
  have hmul := syracuseVal_mul_syracuseStep u
  have h2 : 2 ≤ 2 ^ syracuseVal u := by
    calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ syracuseVal u := Nat.pow_le_pow_right (by decide) hv
  have hu1 : 1 ≤ u := by rcases hu with ⟨k, rfl⟩; omega
  have hle : 2 * syracuseStep u ≤ 3 * u + 1 := by
    calc 2 * syracuseStep u ≤ 2 ^ syracuseVal u * syracuseStep u := Nat.mul_le_mul_right _ h2
      _ = 3 * u + 1 := hmul
  omega

private theorem syracuseIter_le_pow_two_mul {u : ℕ} (hu : Odd u) :
    ∀ j : ℕ, syracuseIter j u ≤ 2 ^ j * u := by
  intro j
  induction j generalizing u with
  | zero => simp [syracuseIter_zero]
  | succ j ih =>
    rw [syracuseIter_succ, pow_succ]
    have hstep_odd : Odd (syracuseStep u) := Nat.odd_iff.mpr (syracuseStep_mod_two u)
    have h1 := ih hstep_odd
    have h2 := syracuseStep_le_two_mul hu
    calc
      syracuseIter j (syracuseStep u) ≤ 2 ^ j * syracuseStep u := h1
      _ ≤ 2 ^ j * (2 * u) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ j * 2 * u := by ring

private theorem syracuseVals_entry_lt {M m : ℕ} (hM : Odd M) :
    ∀ a ∈ syracuseVals m M, a < 4 * 2 ^ m * M + 1 := by
  induction m generalizing M with
  | zero => simp [syracuseVals]
  | succ m ih =>
    intro a ha
    simp only [syracuseVals, List.mem_cons] at ha
    rcases ha with rfl | hrest
    · have hmul := syracuseVal_mul_syracuseStep M
      have hstep_pos : 1 ≤ syracuseStep M := by
        have hodd := syracuseStep_mod_two M; omega
      have hlt : syracuseVal M < 2 ^ syracuseVal M := Nat.lt_two_pow_self
      have hle : 2 ^ syracuseVal M ≤ 3 * M + 1 := by
        calc 2 ^ syracuseVal M = 2 ^ syracuseVal M * 1 := (mul_one _).symm
          _ ≤ 2 ^ syracuseVal M * syracuseStep M := Nat.mul_le_mul_left _ hstep_pos
          _ = 3 * M + 1 := hmul
      have h2m : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have hM1 : 1 ≤ M := by rcases hM with ⟨k, rfl⟩; omega
      nlinarith
    · have hstep_odd : Odd (syracuseStep M) := Nat.odd_iff.mpr (syracuseStep_mod_two M)
      have h1 := ih hstep_odd a hrest
      have h2 := syracuseStep_le_two_mul hM
      have hpow : 4 * 2 ^ m * (2 * M) = 4 * 2 ^ (m + 1) * M := by rw [pow_succ]; ring
      calc a < 4 * 2 ^ m * syracuseStep M + 1 := h1
        _ ≤ 4 * 2 ^ m * (2 * M) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) 1
        _ = 4 * 2 ^ (m + 1) * M + 1 := by rw [hpow]

private theorem syracuseIter_succ_right (m M : ℕ) :
    syracuseIter (m + 1) M = syracuseStep (syracuseIter m M) :=
  Function.iterate_succ_apply' syracuseStep m M

private theorem syracuseVals_succ_right (m M : ℕ) :
    syracuseVals (m + 1) M = syracuseVals m M ++ [syracuseVal (syracuseIter m M)] := by
  induction m generalizing M with
  | zero => simp [syracuseVals, syracuseIter_zero]
  | succ m ih =>
    conv_lhs => rw [syracuseVals]
    rw [ih (syracuseStep M)]
    conv_rhs => rw [syracuseVals]
    rw [syracuseIter_succ, List.cons_append]

/-- **Corrected Tao (2019), Lemma 4.2 (`loam`)**:
for ALL `x ≥ taoS4Threshold`, ALL `y ∈ [x^α, x^(α^2)]`, ALL `n ∈ taoIy x y`, ALL predicates
`E : ℕ → Prop`, and ALL residues `X : ZMod (3^(n - taoM0 x))`,
`taoCn x E n X ≤ 3`. -/
theorem tao_lemma_4_2_loam {x y : ℝ} {E : ℕ → Prop} (hx : taoS4Threshold ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    {n : ℕ} (hn : n ∈ taoIy x y) (X : ZMod (3 ^ (n - taoM0 x))) :
    taoCn x E n X ≤ 3 := by
  let m₀ := taoM0 x
  let k := n - m₀
  have hx_pos := s4_x_pos hx
  have hL := s4_log_ge hx
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  have hm0 := taoM0_bounds hx
  have hIy := taoIy_mem_bounds hx hy_lo hy_hi hn
  have hm0_pos : 1 ≤ m₀ := hm0.1
  have hk_pos : 1 ≤ k := by omega
  have h3k_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have h3m0_pos : 0 < 3 ^ m₀ := Nat.pow_pos (by decide)
  -- Finite upper bound `P` covering all valuations in `syracuseVals m₀ M` for `M ∈ taoEPrime x E`
  let M_cap : ℕ := ⌊Real.exp ((Real.log x) ^ ((7 : ℝ) / 10)) * ((4 / 3 : ℝ) ^ m₀) * x⌋₊
  let P : ℕ := 4 * 2 ^ m₀ * M_cap + 1
  let S_X : Finset ℕ := (taoEPrime x E).filter (fun (M : ℕ) => (M : ZMod (3 ^ k)) = X)
  let asOf (t : Fin m₀ → Fin P) : List ℕ := List.ofFn (fun i => (t i).val + 1)
  let c_t (t : Fin m₀ → Fin P) : ℝ :=
    ((3 ^ k : ℕ) : ℝ) * ∑ M ∈ S_X.filter (fun M => syracuseVals m₀ M = asOf t), (1 : ℝ) / (M : ℝ)
  -- Partition `taoCn x E n X = ∑ t : Fin m₀ → Fin P, c_t t`
  have hpart : taoCn x E n X = ∑ t : Fin m₀ → Fin P, c_t t := by
    unfold taoCn
    dsimp only [c_t]
    rw [← Finset.mul_sum]
    congr 1
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m₀ → Fin P)))
        (fun t => S_X.filter (fun M => syracuseVals m₀ M = asOf t)) := by
      intro t₁ _ t₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro M h1 h2
      have heq : asOf t₁ = asOf t₂ :=
        (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
      apply hne
      funext i
      have hget := congrArg (fun l => l[i.val]?) heq
      simp only [asOf, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, Fin.eta] at hget
      exact Fin.ext (by omega)
    rw [← Finset.sum_biUnion hdisj]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext M
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · intro hM_in
      have hM_ep : M ∈ taoEPrime x E := hM_in.1
      have hM_sx : M ∈ S_X := Finset.mem_filter.mpr hM_in
      have hEp := taoEPrime_mem_bounds hx hM_ep
      have hM_le_cap : M ≤ M_cap := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_ep).1).2
      have hentry_lt : ∀ i : Fin m₀, (syracuseVals m₀ M).get ⟨i.val, by rw [syracuseVals_length]; exact i.isLt⟩ - 1 < P := by
        intro i
        have hmem : (syracuseVals m₀ M).get ⟨i.val, by rw [syracuseVals_length]; exact i.isLt⟩ ∈ syracuseVals m₀ M :=
          List.get_mem _ _
        have hlt := syracuseVals_entry_lt (m := m₀) hEp.1 _ hmem
        have hle_P : 4 * 2 ^ m₀ * M + 1 ≤ P := by
          dsimp only [P]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hM_le_cap) 1
        omega
      let t : Fin m₀ → Fin P := fun i =>
        ⟨(syracuseVals m₀ M).get ⟨i.val, by rw [syracuseVals_length]; exact i.isLt⟩ - 1, hentry_lt i⟩
      refine ⟨t, hM_sx, ?_⟩
      apply List.ext_get (by rw [syracuseVals_length]; exact List.length_ofFn.symm)
      intro i h1 h2
      simp only [asOf, List.get_eq_getElem, List.getElem_ofFn, t]
      have hmem : (syracuseVals m₀ M)[i]'h1 ∈ syracuseVals m₀ M := List.getElem_mem h1
      have hpos_i : 1 ≤ (syracuseVals m₀ M)[i]'h1 := syracuseVals_pos_of_odd hEp.1 _ hmem
      omega
    · rintro ⟨_, hM_sx, _⟩; exact Finset.mem_filter.mp hM_sx
  -- Per-tuple bound `c_t t`:
  -- Case 1 (`(2:ℝ)^S_t ≤ x^(1/2)`): `c_t t ≤ (1/2) * a_last * w_t + w_t`
  -- Case 2 (`x^(1/2) < (2:ℝ)^S_t`): `c_t t ≤ (1/2) * a_last * w_t + 8 * 3^n * w_t`
  let L_cut : ℕ := ⌊Real.log x / (2 * Real.log 2)⌋₊
  have hct_bound : ∀ t : Fin m₀ → Fin P,
      c_t t ≤
        (1 / 2 : ℝ) * (((t ⟨m₀ - 1, by omega⟩).val + 1 : ℕ) : ℝ) * geomTupleWeight t +
          geomTupleWeight t +
          if L_cut ≤ ∑ i : Fin m₀, ((t i).val + 1) then
            8 * ((3 ^ n : ℕ) : ℝ) * geomTupleWeight t
          else 0 := by
    intro t
    let F_t : Finset ℕ := S_X.filter (fun M => syracuseVals m₀ M = asOf t)
    by_cases hne : F_t.Nonempty
    · set S_t : ℕ := ∑ i : Fin m₀, ((t i).val + 1)
      set a_last : ℕ := (t ⟨m₀ - 1, by omega⟩).val + 1
      have ha_last_le : a_last ≤ S_t :=
        Finset.single_le_sum (f := fun i : Fin m₀ => (t i).val + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (⟨m₀ - 1, by omega⟩ : Fin m₀))
      set S_prev : ℕ := S_t - a_last
      have has_sum : (asOf t).sum = S_t := by
        dsimp only [asOf, S_t]; rw [List.sum_ofFn]
      have has_pos : ∀ a ∈ asOf t, 1 ≤ a := by
        intro a ha
        rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
        omega
      -- CRT congruence modulo `q = 2^(1 + S_t) * 3^k`
      obtain ⟨u, hu_lt, _, hu_iff⟩ := exists_unique_mod_of_syracuseVals (asOf t) has_pos
      rw [has_sum] at hu_lt
      rw [show (asOf t).length = m₀ from List.length_ofFn, has_sum] at hu_iff
      have hcop : Nat.Coprime (2 ^ (1 + S_t)) (3 ^ k) :=
        ((by decide : Nat.Coprime 2 3).pow_left (1 + S_t)).pow_right k
      let crt := Nat.chineseRemainder hcop u X.val
      let q : ℕ := 2 ^ (1 + S_t) * 3 ^ k
      let r : ℕ := crt.val % q
      have hq_pos : 1 ≤ q := Nat.mul_pos (Nat.two_pow_pos _) h3k_pos
      have hr_lt : r < q := Nat.mod_lt crt.val hq_pos
      have hmod_all : ∀ M ∈ F_t, M % q = r := by
        intro M hM_ft
        have hM_sx := (Finset.mem_filter.mp hM_ft).1
        have hM_vals := (Finset.mem_filter.mp hM_ft).2
        have hM_ep := (Finset.mem_filter.mp hM_sx).1
        have hM_X := (Finset.mem_filter.mp hM_sx).2
        have hM_odd := (taoEPrime_mem_bounds hx hM_ep).1
        have hM_mod2 : M % 2 ^ (1 + S_t) = u := (hu_iff M).mp ⟨hM_odd, hM_vals⟩
        have hM_mod3 : M % 3 ^ k = X.val := by
          have h1 : ((M : ℕ) : ZMod (3 ^ k)) = ((X.val : ℕ) : ZMod (3 ^ k)) := by
            rw [ZMod.natCast_zmod_val, hM_X]
          have h2 := (ZMod.natCast_eq_natCast_iff' M X.val (3 ^ k)).mp h1
          rwa [Nat.mod_eq_of_lt (ZMod.val_lt X)] at h2
        have hc2 : M ≡ crt.val [MOD 2 ^ (1 + S_t)] := by
          change M % 2 ^ (1 + S_t) = crt.val % 2 ^ (1 + S_t)
          have := crt.property.1
          change crt.val % 2 ^ (1 + S_t) = u % 2 ^ (1 + S_t) at this
          rw [this, Nat.mod_eq_of_lt hu_lt, hM_mod2]
        have hc3 : M ≡ crt.val [MOD 3 ^ k] := by
          change M % 3 ^ k = crt.val % 3 ^ k
          have := crt.property.2
          change crt.val % 3 ^ k = X.val % 3 ^ k at this
          rw [this, Nat.mod_eq_of_lt (ZMod.val_lt X), hM_mod3]
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hc2, hc3⟩
      -- Sharp interval bounds on every `M ∈ F_t`
      set M_hi : ℝ := (2 : ℝ) ^ S_t / ((3 ^ m₀ : ℕ) : ℝ) * x
      set M_lo1 : ℝ := (3 / 2 : ℝ) * ((2 : ℝ) ^ S_prev / ((3 ^ m₀ : ℕ) : ℝ)) * x
      set M_lo2 : ℝ := (2 : ℝ) ^ S_t / (8 * ((3 ^ m₀ : ℕ) : ℝ))
      set M_0 : ℝ := max x (max M_lo1 M_lo2)
      have hM_in_Icc : ∀ M ∈ F_t, M_0 ≤ (M : ℝ) ∧ (M : ℝ) ≤ M_hi := by
        intro M hM_ft
        have hM_sx := (Finset.mem_filter.mp hM_ft).1
        have hM_vals := (Finset.mem_filter.mp hM_ft).2
        have hM_ep := (Finset.mem_filter.mp hM_sx).1
        have hEp := taoEPrime_mem_bounds hx hM_ep
        have hreach : reachesLe x M := hEp.2.1
        have hfpt : firstPassageTime x M = m₀ := hEp.2.2.1
        have hiter_le : (syracuseIter m₀ M : ℝ) ≤ x := by
          have := firstPassageLoc_le hreach
          rwa [firstPassageLoc_eq_syracuseIter hreach, hfpt] at this
        have hprev_gt : x < (syracuseIter (m₀ - 1) M : ℝ) := by
          have hlt : m₀ - 1 < Nat.find hreach := by
            unfold firstPassageTime at hfpt
            simp only [hreach, ↓reduceDIte] at hfpt
            omega
          exact not_le.mp (Nat.find_min hreach hlt)
        -- Upper bound `M ≤ M_hi` from `3^m₀ * M ≤ 2^S_t * syracuseIter m₀ M ≤ 2^S_t * x`
        have hM_le_hi : (M : ℝ) ≤ M_hi := by
          have haff := syracuseIter_affine_eq m₀ M
          rw [hM_vals, has_sum] at haff
          have h1 : 3 ^ m₀ * M ≤ 2 ^ S_t * syracuseIter m₀ M := by omega
          have h1R : ((3 ^ m₀ : ℕ) : ℝ) * (M : ℝ) ≤ (2 : ℝ) ^ S_t * (syracuseIter m₀ M : ℝ) := by
            exact_mod_cast h1
          have h2R : (2 : ℝ) ^ S_t * (syracuseIter m₀ M : ℝ) ≤ (2 : ℝ) ^ S_t * x :=
            mul_le_mul_of_nonneg_left hiter_le (by positivity)
          dsimp only [M_hi]
          rw [div_mul_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr h3m0_pos)]
          linarith
        -- Relation of `syracuseVals (m₀ - 1) M` to `S_prev` and `a_last`
        have hsplit_vals :
            syracuseVals m₀ M =
              syracuseVals (m₀ - 1) M ++ [syracuseVal (syracuseIter (m₀ - 1) M)] := by
          have h1 := syracuseVals_succ_right (m₀ - 1) M
          rwa [Nat.sub_add_cancel hm0_pos] at h1
        have ha_last_eq : syracuseVal (syracuseIter (m₀ - 1) M) = a_last := by
          have hget := congrArg (fun l => l[m₀ - 1]?) (hsplit_vals.symm.trans hM_vals)
          have hlen_prev : (syracuseVals (m₀ - 1) M).length = m₀ - 1 := syracuseVals_length _ _
          have hlhs : (syracuseVals (m₀ - 1) M ++ [syracuseVal (syracuseIter (m₀ - 1) M)])[m₀ - 1]? =
              some (syracuseVal (syracuseIter (m₀ - 1) M)) := by
            rw [List.getElem?_append_right (le_of_eq hlen_prev), hlen_prev, Nat.sub_self]
            rfl
          have hrhs : (asOf t)[m₀ - 1]? = some a_last := by
            dsimp only [asOf, a_last]
            rw [List.getElem?_ofFn]
            simp [show m₀ - 1 < m₀ by omega]
          rw [hlhs, hrhs] at hget
          exact Option.some.inj hget
        have hS_prev_eq : (syracuseVals (m₀ - 1) M).sum = S_prev := by
          have hsum_split := congrArg List.sum hsplit_vals
          rw [hM_vals, has_sum, List.sum_append, List.sum_singleton, ha_last_eq] at hsum_split
          omega
        -- Lower bound from `(m₀ - 1)`-step affine identity:
        -- `(1/2) * 2^S_prev * syracuseIter (m₀ - 1) M ≤ 3^(m₀ - 1) * M`
        have h3m0_le_half_x : ((3 ^ (m₀ - 1) : ℕ) : ℝ) ≤ x / 2 := by
          have h1 : 3 ^ (m₀ - 1) ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : ((3 ^ (m₀ - 1) : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 50) :=
            le_trans (by exact_mod_cast h1) hIy.2.2.2.2.2.1
          have h3 : x ^ ((1 : ℝ) / 50) ≤ x / 2 := by
            have hpow : x ^ ((1 : ℝ) / 50) = Real.exp (Real.log x / 50) := by
              rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
            have hx2 : x / 2 = Real.exp (Real.log x - Real.log 2) := by
              rw [Real.exp_sub, Real.exp_log hx_pos, Real.exp_log (by norm_num)]
            rw [hpow, hx2]
            apply Real.exp_le_exp.mpr
            have := log_two_lt_070; norm_num at hL ⊢; linarith
          linarith
        have hprev_key :
            (1 / 2 : ℝ) * (2 : ℝ) ^ S_prev * (syracuseIter (m₀ - 1) M : ℝ) ≤
              ((3 ^ (m₀ - 1) : ℕ) : ℝ) * (M : ℝ) := by
          have haff_p := syracuseIter_affine_eq (m₀ - 1) M
          rw [hS_prev_eq] at haff_p
          have haff_lt_p := syrAffineConst_le (syracuseVals (m₀ - 1) M)
          rw [syracuseVals_length, hS_prev_eq] at haff_lt_p
          have haffR : (2 : ℝ) ^ S_prev * (syracuseIter (m₀ - 1) M : ℝ) ≤
              ((3 ^ (m₀ - 1) : ℕ) : ℝ) * (M : ℝ) + ((3 ^ (m₀ - 1) : ℕ) : ℝ) * (2 : ℝ) ^ S_prev := by
            have h1 : 2 ^ S_prev * syracuseIter (m₀ - 1) M ≤
                3 ^ (m₀ - 1) * M + 3 ^ (m₀ - 1) * 2 ^ S_prev := by omega
            exact_mod_cast h1
          have hhalf : ((3 ^ (m₀ - 1) : ℕ) : ℝ) * (2 : ℝ) ^ S_prev ≤
              (1 / 2 : ℝ) * (2 : ℝ) ^ S_prev * (syracuseIter (m₀ - 1) M : ℝ) := by
            have h1 : ((3 ^ (m₀ - 1) : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (syracuseIter (m₀ - 1) M : ℝ) := by
              linarith
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S_prev)
            linarith
          linarith
        have h3pow_eq : ((3 ^ m₀ : ℕ) : ℝ) = 3 * ((3 ^ (m₀ - 1) : ℕ) : ℝ) := by
          have : 3 ^ m₀ = 3 * 3 ^ (m₀ - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hm0_pos, pow_succ]
            ring
          exact_mod_cast this
        have hM_ge_lo1 : M_lo1 ≤ (M : ℝ) := by
          dsimp only [M_lo1]
          rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr h3m0_pos), h3pow_eq]
          have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ S_prev * x ≤ ((3 ^ (m₀ - 1) : ℕ) : ℝ) * (M : ℝ) := by
            have h2 := mul_le_mul_of_nonneg_left (le_of_lt hprev_gt)
              (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ S_prev)
            linarith
          linarith
        have hM_ge_lo2 : M_lo2 ≤ (M : ℝ) := by
          have hstep_pos : 1 ≤ syracuseIter m₀ M := by
            have hodd : syracuseIter m₀ M % 2 = 1 := by
              have h1 : syracuseIter m₀ M = syracuseStep (syracuseIter (m₀ - 1) M) := by
                conv_lhs => rw [← Nat.sub_add_cancel hm0_pos, syracuseIter_succ_right]
              rw [h1]; exact syracuseStep_mod_two _
            omega
          have h2a_le : 2 ^ a_last ≤ 4 * syracuseIter (m₀ - 1) M := by
            have hmul := syracuseVal_mul_syracuseStep (syracuseIter (m₀ - 1) M)
            rw [ha_last_eq] at hmul
            have h1 : syracuseStep (syracuseIter (m₀ - 1) M) = syracuseIter m₀ M := by
              conv_rhs => rw [← Nat.sub_add_cancel hm0_pos, syracuseIter_succ_right]
            rw [h1] at hmul
            have hprev1 : 1 ≤ syracuseIter (m₀ - 1) M := by
              have : (1 : ℝ) < (syracuseIter (m₀ - 1) M : ℝ) := lt_trans (s4_x_gt_one hx) hprev_gt
              exact_mod_cast le_of_lt this
            have hle : 2 ^ a_last ≤ 3 * syracuseIter (m₀ - 1) M + 1 := by
              calc 2 ^ a_last = 2 ^ a_last * 1 := (mul_one _).symm
                _ ≤ 2 ^ a_last * syracuseIter m₀ M := Nat.mul_le_mul_left _ hstep_pos
                _ = 3 * syracuseIter (m₀ - 1) M + 1 := hmul
            omega
          have h2S_eq : (2 : ℝ) ^ S_t = (2 : ℝ) ^ S_prev * (2 : ℝ) ^ a_last := by
            rw [← pow_add, Nat.sub_add_cancel ha_last_le]
          have h2aR : (2 : ℝ) ^ a_last ≤ 4 * (syracuseIter (m₀ - 1) M : ℝ) := by exact_mod_cast h2a_le
          dsimp only [M_lo2]
          rw [div_le_iff₀ (by positivity), h2S_eq, h3pow_eq]
          have h1 : (2 : ℝ) ^ S_prev * (2 : ℝ) ^ a_last ≤
              8 * ((1 / 2 : ℝ) * (2 : ℝ) ^ S_prev * (syracuseIter (m₀ - 1) M : ℝ)) := by
            have h2 := mul_le_mul_of_nonneg_left h2aR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ S_prev)
            linarith only [h2]
          have hM_nn : (0 : ℝ) ≤ ((3 ^ (m₀ - 1) : ℕ) : ℝ) * (M : ℝ) := by positivity
          linarith only [h1, hprev_key, hM_nn]
        exact ⟨max_le hEp.2.2.2.2.2.2.1 (max_le hM_ge_lo1 hM_ge_lo2), hM_le_hi⟩
      -- Apply `sum_inv_ap_Icc_le` on `[M_0, M_hi]`
      obtain ⟨M_wit, hM_wit⟩ := hne
      have hM0_le_hi : M_0 ≤ M_hi := le_trans (hM_in_Icc M_wit hM_wit).1 (hM_in_Icc M_wit hM_wit).2
      have hM0_ge1 : 1 ≤ M_0 := le_trans (le_of_lt (s4_x_gt_one hx)) (le_max_left _ _)
      have hsub_ap : F_t ⊆ (Finset.Icc ⌈M_0⌉₊ ⌊M_hi⌋₊).filter (fun M => M % q = r) := by
        intro M hM_ft
        have hb := hM_in_Icc M hM_ft
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hb.1, Nat.le_floor hb.2⟩, hmod_all M hM_ft⟩
      have hap := sum_inv_ap_Icc_le hM0_ge1 hM0_le_hi hq_pos hr_lt
      have hct_le : c_t t ≤ ((3 ^ k : ℕ) : ℝ) * (1 / M_0 + (1 / (q : ℝ)) * Real.log (M_hi / M_0)) := by
        dsimp only [c_t]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_ap (fun _ _ _ => by positivity)) hap
      -- Bound the integral term `3^k * (1/q) * log(M_hi / M_0) ≤ (1/2) * a_last * geomTupleWeight t`
      have hlog_le_alast : Real.log (M_hi / M_0) ≤ (a_last : ℝ) := by
        have hM0_ge_lo1 : M_lo1 ≤ M_0 := le_trans (le_max_left _ _) (le_max_right _ _)
        have hMlo1_pos : 0 < M_lo1 := by dsimp only [M_lo1]; positivity
        have hdiv_le : M_hi / M_0 ≤ (2 : ℝ) ^ a_last := by
          have h1 : M_hi / M_0 ≤ M_hi / M_lo1 := div_le_div_of_nonneg_left (by positivity) hMlo1_pos hM0_ge_lo1
          have h2 : M_hi / M_lo1 = (2 / 3 : ℝ) * (2 : ℝ) ^ a_last := by
            dsimp only [M_hi, M_lo1]
            have h2eq : (2 : ℝ) ^ S_t = (2 : ℝ) ^ S_prev * (2 : ℝ) ^ a_last := by
              rw [← pow_add, Nat.sub_add_cancel ha_last_le]
            rw [h2eq]
            have hne3 : ((3 ^ m₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h3m0_pos)
            have hne2 : (2 : ℝ) ^ S_prev ≠ 0 := by positivity
            field_simp [hne3, hne2, ne_of_gt hx_pos]
          have h3 : (2 / 3 : ℝ) * (2 : ℝ) ^ a_last ≤ (2 : ℝ) ^ a_last := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ a_last := by positivity
            linarith
          linarith
        have hM0_pos : 0 < M_0 := lt_of_lt_of_le hMlo1_pos hM0_ge_lo1
        have hlog1 : Real.log (M_hi / M_0) ≤ Real.log ((2 : ℝ) ^ a_last) :=
          Real.log_le_log (div_pos (by dsimp only [M_hi]; positivity) hM0_pos) hdiv_le
        rw [Real.log_pow] at hlog1
        have hlog2_lt1 : Real.log 2 < 1 := lt_trans log_two_lt_070 (by norm_num)
        have ha_nn : (0 : ℝ) ≤ (a_last : ℝ) := Nat.cast_nonneg _
        nlinarith only [hlog1, hlog2_lt1, ha_nn]
      have hint_term :
          ((3 ^ k : ℕ) : ℝ) * ((1 / (q : ℝ)) * Real.log (M_hi / M_0)) ≤
            (1 / 2 : ℝ) * (a_last : ℝ) * geomTupleWeight t := by
        have hq_eq : ((3 ^ k : ℕ) : ℝ) * (1 / (q : ℝ)) = (1 / 2 : ℝ) * geomTupleWeight t := by
          dsimp only [q]; unfold geomTupleWeight
          have hS : ∑ i : Fin m₀, ((t i).val + 1) = S_t := rfl
          rw [hS, one_div_pow]
          push_cast
          rw [pow_add, pow_one]
          have hne3 : ((3 ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h3k_pos)
          have hne2 : (2 : ℝ) ^ S_t ≠ 0 := by positivity
          field_simp [hne3, hne2]
        rw [← mul_assoc, hq_eq]
        have hnn : 0 ≤ (1 / 2 : ℝ) * geomTupleWeight t := mul_nonneg (by norm_num) (geomTupleWeight_nonneg t)
        have hmul := mul_le_mul_of_nonneg_left hlog_le_alast hnn
        linarith
      -- Bound the boundary term `3^k / M_0` by `geomTupleWeight t` (if `S_t < L_cut`)
      -- or `8 * 3^n * geomTupleWeight t` (if `L_cut ≤ S_t`)
      have hbdry_term :
          ((3 ^ k : ℕ) : ℝ) * (1 / M_0) ≤
            geomTupleWeight t +
              if L_cut ≤ S_t then 8 * ((3 ^ n : ℕ) : ℝ) * geomTupleWeight t else 0 := by
        by_cases hcut : L_cut ≤ S_t
        · simp only [hcut, ↓reduceIte]
          have hM0_ge_lo2 : M_lo2 ≤ M_0 := le_trans (le_max_right _ _) (le_max_right _ _)
          have hMlo2_pos : 0 < M_lo2 := by dsimp only [M_lo2]; positivity
          have h1 : ((3 ^ k : ℕ) : ℝ) * (1 / M_0) ≤ ((3 ^ k : ℕ) : ℝ) * (1 / M_lo2) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hMlo2_pos hM0_ge_lo2) (by positivity)
          have h2 : ((3 ^ k : ℕ) : ℝ) * (1 / M_lo2) = 8 * ((3 ^ n : ℕ) : ℝ) * geomTupleWeight t := by
            dsimp only [M_lo2]; unfold geomTupleWeight
            have hS : ∑ i : Fin m₀, ((t i).val + 1) = S_t := rfl
            rw [hS, one_div_pow]
            have h3n : ((3 ^ n : ℕ) : ℝ) = ((3 ^ k : ℕ) : ℝ) * ((3 ^ m₀ : ℕ) : ℝ) := by
              have : 3 ^ n = 3 ^ k * 3 ^ m₀ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
              exact_mod_cast this
            rw [h3n]
            have hne2 : (2 : ℝ) ^ S_t ≠ 0 := by positivity
            field_simp [hne2]
          linarith [geomTupleWeight_nonneg t]
        · simp only [hcut, ↓reduceIte, add_zero]
          have hSt_le : (S_t : ℝ) ≤ Real.log x / (2 * Real.log 2) := by
            have hlt : S_t < L_cut := not_le.mp hcut
            exact le_trans (by exact_mod_cast le_of_lt hlt) (Nat.floor_le (by positivity))
          have h2S_le : (2 : ℝ) ^ S_t ≤ x ^ ((1 : ℝ) / 2) := by
            have h1 : (2 : ℝ) ^ S_t = Real.exp ((S_t : ℝ) * Real.log 2) := by
              rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
            have h2 : x ^ ((1 : ℝ) / 2) = Real.exp (Real.log x / 2) := by
              rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
            rw [h1, h2]
            apply Real.exp_le_exp.mpr
            have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have hmul := mul_le_mul_of_nonneg_right hSt_le (le_of_lt hlog2_pos)
            have hdiv : Real.log x / (2 * Real.log 2) * Real.log 2 = Real.log x / 2 := by
              field_simp [ne_of_gt hlog2_pos]
            linarith
          have h3k_2S : ((3 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ S_t ≤ x := by
            have h3k : ((3 ^ k : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 50) :=
              le_trans (by exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.sub_le n m₀))
                hIy.2.2.2.2.2.1
            calc
              ((3 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ S_t
                  ≤ x ^ ((1 : ℝ) / 50) * x ^ ((1 : ℝ) / 2) :=
                    mul_le_mul h3k h2S_le (by positivity) (by positivity)
              _ = x ^ ((1 : ℝ) / 50 + (1 : ℝ) / 2) := (Real.rpow_add hx_pos _ _).symm
              _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt (s4_x_gt_one hx)) (by norm_num)
              _ = x := Real.rpow_one x
          have hM0_ge_x : x ≤ M_0 := le_max_left _ _
          have h1 : ((3 ^ k : ℕ) : ℝ) * (1 / M_0) ≤ ((3 ^ k : ℕ) : ℝ) / x := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_left (by positivity) hx_pos hM0_ge_x
          have h2 : ((3 ^ k : ℕ) : ℝ) / x ≤ geomTupleWeight t := by
            unfold geomTupleWeight
            have hS : ∑ i : Fin m₀, ((t i).val + 1) = S_t := rfl
            rw [hS, one_div_pow, div_le_div_iff₀ hx_pos (by positivity)]
            linarith
          exact le_trans h1 h2
      linarith
    · -- Empty `F_t`: `c_t t = 0`
      have h0 : c_t t = 0 := by
        dsimp only [c_t]
        change ((3 ^ k : ℕ) : ℝ) * ∑ M ∈ F_t, (1 : ℝ) / (M : ℝ) = 0
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
      rw [h0]
      have hw := geomTupleWeight_nonneg t
      split_ifs <;> positivity
  -- Sum `hct_bound` over all `t : Fin m₀ → Fin P`
  rw [hpart]
  refine le_trans (Finset.sum_le_sum (fun t _ => hct_bound t)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- Term 1: `(1/2) * ∑ a_last * w_t ≤ (1/2) * 2 = 1`
  have hterm1 :
      (1 / 2 : ℝ) * ∑ t : Fin m₀ → Fin P,
        (((t ⟨m₀ - 1, by omega⟩).val + 1 : ℕ) : ℝ) * geomTupleWeight t ≤ 1 := by
    have h := sum_last_mul_geomTupleWeight_le (P := P) hm0_pos
    linarith
  -- Term 2: `∑ w_t = (1 - (1/2)^P)^m₀ ≤ 1`
  have hterm2 : ∑ t : Fin m₀ → Fin P, geomTupleWeight t ≤ 1 := by
    rw [sum_geomTupleWeight]
    exact pow_le_one₀ (by linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (n := P)])
      (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ P by positivity])
  -- Term 3: `8 * 3^n * ∑_{L_cut ≤ S_t} w_t ≤ 8 * 3^(n + m₀) * (2/3)^L_cut ≤ 1`
  have hterm3 :
      ∑ t : Fin m₀ → Fin P,
        (if L_cut ≤ ∑ i : Fin m₀, ((t i).val + 1) then
          8 * ((3 ^ n : ℕ) : ℝ) * geomTupleWeight t
        else 0) ≤ 1 := by
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hch := geomTrunc_upper_three_halves m₀ P L_cut
    have h1 :
        8 * ((3 ^ n : ℕ) : ℝ) *
          ∑ t ∈ Finset.univ.filter (fun t : Fin m₀ → Fin P => L_cut ≤ ∑ i : Fin m₀, ((t i).val + 1)),
            geomTupleWeight t ≤
        8 * ((3 ^ (n + m₀) : ℕ) : ℝ) * (2 / 3 : ℝ) ^ L_cut := by
      have h3nm : ((3 ^ (n + m₀) : ℕ) : ℝ) = ((3 ^ n : ℕ) : ℝ) * (3 : ℝ) ^ m₀ := by
        push_cast [pow_add]; ring
      rw [h3nm]
      have hmul := mul_le_mul_of_nonneg_left hch (by positivity : (0 : ℝ) ≤ 8 * ((3 ^ n : ℕ) : ℝ))
      linarith
    refine le_trans h1 ?_
    have h23_le : (2 / 3 : ℝ) ^ L_cut ≤ (3 / 2 : ℝ) * Real.exp (-(5 / 21 : ℝ) * Real.log x) := by
      have hlog2 := log_two_lt_070
      have hlog32 := log_three_halves_gt_third
      have hLcut_gt : Real.log x / (2 * Real.log 2) - 1 < (L_cut : ℝ) := by
        dsimp only [L_cut]; exact Nat.sub_one_lt_floor _
      have hLcut_ge : (5 / 7 : ℝ) * Real.log x - 1 ≤ (L_cut : ℝ) := by
        have h1' : (5 / 7 : ℝ) * Real.log x ≤ Real.log x / (2 * Real.log 2) := by
          rw [le_div_iff₀ (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])]
          nlinarith only [hlog2, hL_pos]
        linarith only [h1', hLcut_gt]
      have hrew : (2 / 3 : ℝ) ^ L_cut = Real.exp (-((L_cut : ℝ) * Real.log (3 / 2))) := by
        have hinv : (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ := by norm_num
        rw [hinv, inv_pow, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hrhs : (3 / 2 : ℝ) * Real.exp (-(5 / 21 : ℝ) * Real.log x) =
          Real.exp (Real.log (3 / 2) - (5 / 21 : ℝ) * Real.log x) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num), neg_mul]
      rw [hrew, hrhs]
      apply Real.exp_le_exp.mpr
      have hprod : (5 / 21 : ℝ) * Real.log x ≤ ((5 / 7 : ℝ) * Real.log x) * Real.log (3 / 2) := by
        nlinarith only [hlog32, hL_pos]
      have hmul32 : ((5 / 7 : ℝ) * Real.log x - 1) * Real.log (3 / 2) ≤ (L_cut : ℝ) * Real.log (3 / 2) :=
        mul_le_mul_of_nonneg_right hLcut_ge (by linarith only [hlog32])
      linarith only [hprod, hmul32]
    have h3nm_exp : ((3 ^ (n + m₀) : ℕ) : ℝ) ≤ Real.exp (Real.log x / 40) := by
      have h := hIy.2.2.2.2.2.2
      rwa [Real.rpow_def_of_pos hx_pos, show Real.log x * ((1 : ℝ) / 40) = Real.log x / 40 by ring] at h
    calc
      8 * ((3 ^ (n + m₀) : ℕ) : ℝ) * (2 / 3 : ℝ) ^ L_cut
          ≤ 8 * Real.exp (Real.log x / 40) * ((3 / 2 : ℝ) * Real.exp (-(5 / 21 : ℝ) * Real.log x)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3nm_exp (by norm_num)) h23_le (by positivity) (by positivity)
      _ = 12 * Real.exp (Real.log x / 40 + (-(5 / 21 : ℝ) * Real.log x)) := by
            rw [Real.exp_add]; ring
      _ ≤ 12 * Real.exp (-12) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Real.exp_le_exp.mpr
            norm_num at hL ⊢; linarith
      _ ≤ 1 := by
            rw [Real.exp_neg]
            have h12 : (12 : ℝ) ≤ Real.exp 12 := by
              have := Real.add_one_le_exp (12 : ℝ); linarith
            have hpos := Real.exp_pos (12 : ℝ)
            rw [mul_inv_le_iff₀ hpos]
            linarith
  have hsplit_sum1 :
      ∑ t : Fin m₀ → Fin P,
        (1 / 2 : ℝ) * (((t ⟨m₀ - 1, by omega⟩).val + 1 : ℕ) : ℝ) * geomTupleWeight t =
      (1 / 2 : ℝ) * ∑ t : Fin m₀ → Fin P,
        (((t ⟨m₀ - 1, by omega⟩).val + 1 : ℕ) : ℝ) * geomTupleWeight t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro t _; ring
  linarith

end Lemma42Loam

/-!
## 4. `Prop 1.14` Oscillation Replacement (`\eqref{zeno}`) and Triple-Sum Approximation
-/

/-- Finite set of truncated tuples `t : Fin k → Fin (syrPeriod k)` whose prefix sums stay
within `(Real.log x)^(3/5)` of `2 * j` for every `j ≤ k`. -/
noncomputable def taoGoodTuples (x : ℝ) (k : ℕ) : Finset (Fin k → Fin (syrPeriod k)) :=
  letI := Classical.decPred
    (fun t : Fin k → Fin (syrPeriod k) =>
      ∀ j ≤ k, |((tupleSliceSum t 0 j : ℕ) : ℝ) - 2 * (j : ℝ)| < (Real.log x) ^ ((3 : ℝ) / 5))
  Finset.univ.filter (fun t =>
    ∀ j ≤ k, |((tupleSliceSum t 0 j : ℕ) : ℝ) - 2 * (j : ℝ)| < (Real.log x) ^ ((3 : ℝ) / 5))

section Prop114Replacement

open scoped Classical

theorem taoCn_nonneg (x : ℝ) (E : ℕ → Prop) (n : ℕ) (X : ZMod (3 ^ (n - taoM0 x))) :
    0 ≤ taoCn x E n X := by
  unfold taoCn
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))

theorem tupleSliceSum_eq_take_ofFn {k P : ℕ} (t : Fin k → Fin P) {j : ℕ} (hj : j ≤ k) :
    tupleSliceSum t 0 j = ((List.ofFn (fun i : Fin k => (t i).val + 1)).take j).sum := by
  induction j with
  | zero =>
    rw [tupleSliceSum_zero_zero, List.take_zero, List.sum_nil]
  | succ j ih =>
    have hlt : j < k := by omega
    rw [tupleSliceSum_succ_right t hlt, ih (Nat.le_of_lt hlt)]
    have hlen : j < (List.ofFn (fun i : Fin k => (t i).val + 1)).length := by
      rw [List.length_ofFn]; exact hlt
    rw [List.take_succ_eq_append_getElem hlen, List.sum_append, List.sum_singleton]
    simp only [List.getElem_ofFn]

private theorem succ_le_three_pow (m : ℕ) : m + 1 ≤ 3 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

private theorem k_bounds_of_taoIy {x y : ℝ} (hx : taoS4Threshold ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    {n : ℕ} (hn : n ∈ taoIy x y) :
    (2 / 1000 : ℝ) * Real.log x ≤ ((n - taoM0 x : ℕ) : ℝ) ∧
    ((n - taoM0 x : ℕ) : ℝ) ≤ Real.log x ∧
    1 ≤ n - taoM0 x ∧
    2 * (n - taoM0 x) ≤ syrPeriod (n - taoM0 x) := by
  have hL := s4_log_ge hx
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  have h43_hi := log_four_thirds_le_third
  have h43_lo := log_four_thirds_gt_quarter
  have h43_pos : 0 < Real.log (4 / 3) := by linarith
  have ⟨_, _, _, hyx_lo, _⟩ := s4_y_log_bounds hx hy_lo hy_hi
  have hm0 := taoM0_bounds hx
  have hn0 := taoN0_bounds hx
  have hIy := taoIy_mem_bounds hx hy_lo hy_hi hn
  have hn_ge_3L : (3 / 1000 : ℝ) * Real.log x ≤ (n : ℝ) := by
    have h1 : (3 / 1000 : ℝ) * Real.log x ≤ Real.log (y / x) / Real.log (4 / 3) := by
      rw [le_div_iff₀ h43_pos]
      nlinarith only [hyx_lo, h43_hi, hL_pos]
    have hp : 0 ≤ (Real.log x) ^ ((4 : ℝ) / 5) := Real.rpow_nonneg (le_of_lt hL_pos) _
    linarith only [hIy.1, h1, hp]
  have hk_cast : ((n - taoM0 x : ℕ) : ℝ) = (n : ℝ) - (taoM0 x : ℝ) :=
    Nat.cast_sub (by omega)
  have hk_lo : (2 / 1000 : ℝ) * Real.log x ≤ ((n - taoM0 x : ℕ) : ℝ) := by
    rw [hk_cast]
    have hm0_le : (taoM0 x : ℝ) ≤ Real.log x / (10 : ℝ) ^ (5 : ℕ) := hm0.2.2
    norm_num at hm0_le
    linarith only [hn_ge_3L, hm0_le, hL_pos]
  have hk_hi : ((n - taoM0 x : ℕ) : ℝ) ≤ Real.log x := by
    have h1 : ((n - taoM0 x : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    have h2 : (n : ℝ) ≤ (taoN0 x : ℝ) := Nat.cast_le.mpr hIy.2.2.2.2.1
    linarith only [h1, h2, hn0.2, hL_pos]
  have hk_pos : 1 ≤ n - taoM0 x := by omega
  have hper : 2 * (n - taoM0 x) ≤ syrPeriod (n - taoM0 x) := by
    unfold syrPeriod
    have h1 := succ_le_three_pow (n - taoM0 x - 1)
    have h2 : n - taoM0 x - 1 + 1 = n - taoM0 x := Nat.sub_add_cancel hk_pos
    rw [h2] at h1
    omega
  exact ⟨hk_lo, hk_hi, hk_pos, hper⟩

/-- Every good-tube valuation list `as` of length `k = n - taoM0 x` (`n ∈ taoIy x y`) has all
entries strictly below `syrPeriod k`, so truncation to `Fin (syrPeriod k)` is lossless on the tube. -/
theorem goodTube_entry_lt_syrPeriod {x y : ℝ} (hx : taoS4Threshold ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    {n : ℕ} (hn : n ∈ taoIy x y)
    {as : List ℕ} (hlen : as.length = n - taoM0 x)
    (htube : ∀ j ≤ n - taoM0 x,
      |((as.take j).sum : ℝ) - 2 * (j : ℝ)| < (Real.log x) ^ ((3 : ℝ) / 5)) :
    ∀ a ∈ as, a < syrPeriod (n - taoM0 x) := by
  have hL := s4_log_ge hx
  have hhier := s4_log_hierarchy hx
  have ⟨hk_lo, _, _, hper⟩ := k_bounds_of_taoIy hx hy_lo hy_hi hn
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have htake := List.take_succ_eq_append_getElem hi
  have hsum_nat : (as.take (i + 1)).sum = (as.take i).sum + as[i] := by
    rw [htake, List.sum_append, List.sum_singleton]
  have hsum_R : ((as.take (i + 1)).sum : ℝ) = ((as.take i).sum : ℝ) + (as[i] : ℝ) := by
    exact_mod_cast hsum_nat
  have h1 := abs_lt.mp (htube i (by omega))
  have h2 := abs_lt.mp (htube (i + 1) (by omega))
  have h2' : ((as.take (i + 1)).sum : ℝ) - 2 * ((i : ℝ) + 1) < (Real.log x) ^ ((3 : ℝ) / 5) := by
    simpa [Nat.cast_add, Nat.cast_one] using h2.2
  have ha_lt : (as[i] : ℝ) < 2 + 2 * (Real.log x) ^ ((3 : ℝ) / 5) := by
    linarith only [hsum_R, h1.1, h2']
  have hper_R : (4 / 1000 : ℝ) * Real.log x ≤ (syrPeriod (n - taoM0 x) : ℝ) := by
    have hperR : ((2 * (n - taoM0 x) : ℕ) : ℝ) ≤ (syrPeriod (n - taoM0 x) : ℝ) :=
      Nat.cast_le.mpr hper
    push_cast at hperR
    linarith only [hk_lo, hperR]
  have hL35 : (Real.log x) ^ ((3 : ℝ) / 5) ≤ Real.log x / (10 : ℝ) ^ (12 : ℕ) := by
    have h1' := hhier.1
    have h2' := hhier.2.2.2
    norm_num at h1' h2' ⊢
    linarith only [h1', h2']
  have hstrict : (as[i] : ℝ) < (syrPeriod (n - taoM0 x) : ℝ) := by
    norm_num at hL hL35
    linarith only [ha_lt, hper_R, hL35, hL]
  exact_mod_cast hstrict

/-- Exact bijection between good-tube lists `as` of length `k = n - taoM0 x` (`n ∈ taoIy x y`)
and truncated tuples `t ∈ taoGoodTuples x k`. -/
theorem exists_unique_taoGoodTuples {x y : ℝ} (hx : taoS4Threshold ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    {n : ℕ} (hn : n ∈ taoIy x y)
    {as : List ℕ} (hlen : as.length = n - taoM0 x) (hpos : ∀ a ∈ as, 1 ≤ a)
    (htube : ∀ j ≤ n - taoM0 x,
      |((as.take j).sum : ℝ) - 2 * (j : ℝ)| < (Real.log x) ^ ((3 : ℝ) / 5)) :
    ∃! t : Fin (n - taoM0 x) → Fin (syrPeriod (n - taoM0 x)),
      t ∈ taoGoodTuples x (n - taoM0 x) ∧
        List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1) = as := by
  have hlt := goodTube_entry_lt_syrPeriod hx hy_lo hy_hi hn hlen htube
  let t0 : Fin (n - taoM0 x) → Fin (syrPeriod (n - taoM0 x)) := fun i =>
    ⟨as[i.val]'(by omega) - 1, by
      have ha_mem : as[i.val]'(by omega) ∈ as := List.getElem_mem (by omega)
      have ha_lt := hlt _ ha_mem
      have ha_pos := hpos _ ha_mem
      omega⟩
  have hofFn : List.ofFn (fun i : Fin (n - taoM0 x) => (t0 i).val + 1) = as := by
    apply List.ext_get (by rw [List.length_ofFn, hlen])
    intro i h1 h2
    simp only [List.get_eq_getElem, List.getElem_ofFn, t0]
    have ha_pos := hpos _ (List.getElem_mem h2)
    omega
  have ht0_mem : t0 ∈ taoGoodTuples x (n - taoM0 x) := by
    simp only [taoGoodTuples, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j hj
    rw [tupleSliceSum_eq_take_ofFn t0 hj, hofFn]
    exact htube j hj
  refine ⟨t0, ⟨ht0_mem, hofFn⟩, ?_⟩
  rintro t ⟨_, ht_eq⟩
  funext i
  have hget := congrArg (fun l => l[i.val]?) (ht_eq.trans hofFn.symm)
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, Fin.eta] at hget
  exact Fin.ext (by omega)

/-- Exact identity relating the scale-`m₀` averaged `syrMeasure` weighted by `taoCn` to the
`y`-independent quantity `taoZ x E`. -/
theorem sum_taoCn_mul_avg3_eq_taoZ {x : ℝ} {E : ℕ → Prop} {n : ℕ}
    (hmk : taoM0 x ≤ n - taoM0 x) :
    ∑ X : ZMod (3 ^ (n - taoM0 x)),
      taoCn x E n X * avg3 (taoM0 x) (n - taoM0 x) hmk (syrMeasure (n - taoM0 x)) X =
    taoZ x E := by
  let m₀ := taoM0 x
  let k := n - m₀
  have h3km_pos : 0 < 3 ^ (k - m₀) := Nat.pow_pos (by decide)
  have hpow_cancel : ((3 ^ k : ℕ) : ℝ) * (((3 ^ (k - m₀) : ℕ) : ℝ))⁻¹ = ((3 ^ m₀ : ℕ) : ℝ) := by
    have hpow : 3 ^ k = 3 ^ m₀ * 3 ^ (k - m₀) := by
      rw [← pow_add, Nat.add_sub_of_le hmk]
    have hne : ((3 ^ (k - m₀) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt h3km_pos)
    have hcast : ((3 ^ k : ℕ) : ℝ) = ((3 ^ m₀ : ℕ) : ℝ) * ((3 ^ (k - m₀) : ℕ) : ℝ) := by
      exact_mod_cast hpow
    rw [hcast, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hstep :
      ∑ X : ZMod (3 ^ k),
        taoCn x E n X * avg3 m₀ k hmk (syrMeasure k) X =
      ∑ X : ZMod (3 ^ k),
        ∑ M ∈ (taoEPrime x E).filter (fun (M : ℕ) => (M : ZMod (3 ^ k)) = X),
          ((3 ^ m₀ : ℕ) : ℝ) * syrMeasure m₀ (M : ZMod (3 ^ m₀)) / (M : ℝ) := by
    apply Finset.sum_congr rfl
    intro X _
    unfold taoCn
    rw [avg3_syrMeasure hmk X]
    have hpull :
        ((3 ^ k : ℕ) : ℝ) *
          (∑ M ∈ (taoEPrime x E).filter (fun (M : ℕ) => (M : ZMod (3 ^ k)) = X), (1 : ℝ) / (M : ℝ)) *
          ((((3 ^ (k - m₀) : ℕ) : ℝ))⁻¹ * syrMeasure m₀ (projThreePow m₀ k hmk X)) =
        (((3 ^ m₀ : ℕ) : ℝ) * syrMeasure m₀ (projThreePow m₀ k hmk X)) *
          ∑ M ∈ (taoEPrime x E).filter (fun (M : ℕ) => (M : ZMod (3 ^ k)) = X), (1 : ℝ) / (M : ℝ) := by
      rw [← hpow_cancel]; ring
    rw [hpull, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro M hM
    have hMX : (M : ZMod (3 ^ k)) = X := (Finset.mem_filter.mp hM).2
    have hproj : projThreePow m₀ k hmk X = (M : ZMod (3 ^ m₀)) := by
      rw [← hMX, map_natCast]
    rw [hproj]
    ring
  rw [hstep]
  unfold taoZ
  exact Finset.sum_fiberwise_of_maps_to (g := fun M : ℕ => (M : ZMod (3 ^ k)))
    (fun _ _ => Finset.mem_univ _) _

theorem taoZ_nonneg (x : ℝ) (E : ℕ → Prop) : 0 ≤ taoZ x E := by
  unfold taoZ
  exact Finset.sum_nonneg (fun M _ =>
    div_nonneg (mul_nonneg (by positivity) (syrMeasure_nonneg _ _)) (Nat.cast_nonneg _))

private theorem sum_avg3_syrMeasure_eq_one {m k : ℕ} (hmk : m ≤ k) :
    ∑ X : ZMod (3 ^ k), avg3 m k hmk (syrMeasure k) X = 1 := by
  have h1 :
      ∑ X : ZMod (3 ^ k), avg3 m k hmk (syrMeasure k) X =
        ∑ Z : ZMod (3 ^ m),
          ∑ X ∈ Finset.univ.filter (fun X : ZMod (3 ^ k) => projThreePow m k hmk X = Z),
            avg3 m k hmk (syrMeasure k) X :=
    (Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ m))))
      (g := projThreePow m k hmk) (fun _ _ => Finset.mem_univ _) _).symm
  rw [h1]
  have h2 :
      ∑ Z : ZMod (3 ^ m),
        ∑ X ∈ Finset.univ.filter (fun X : ZMod (3 ^ k) => projThreePow m k hmk X = Z),
          avg3 m k hmk (syrMeasure k) X =
      ∑ Z : ZMod (3 ^ m), syrMeasure m Z := by
    apply Finset.sum_congr rfl
    intro Z _
    have hconst :
        ∑ X ∈ Finset.univ.filter (fun X : ZMod (3 ^ k) => projThreePow m k hmk X = Z),
          avg3 m k hmk (syrMeasure k) X =
        ∑ _X ∈ Finset.univ.filter (fun X : ZMod (3 ^ k) => projThreePow m k hmk X = Z),
          ((((3 ^ (k - m) : ℕ) : ℝ))⁻¹ * syrMeasure m Z) := by
      apply Finset.sum_congr rfl
      intro X hX
      rw [avg3_syrMeasure hmk X, (Finset.mem_filter.mp hX).2]
    rw [hconst, Finset.sum_const, card_projThreePow_fiber hmk Z, nsmul_eq_mul, ← mul_assoc]
    have hne : ((3 ^ (k - m) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (Nat.pow_pos (by decide)))
    rw [mul_inv_cancel₀ hne, one_mul]
  rw [h2, syrMeasure_sum_eq_one]

/-- Uniform upper bound `taoZ x E ≤ 3` for ALL `x ≥ taoS4Threshold` and ALL `E : ℕ → Prop`
(immediate corollary of `sum_taoCn_mul_avg3_eq_taoZ` + `tao_lemma_4_2_loam`). -/
theorem taoZ_le_three {x : ℝ} {E : ℕ → Prop} (hx : taoS4Threshold ≤ x) :
    taoZ x E ≤ 3 := by
  let y : ℝ := x ^ taoAlpha
  have hx1 := s4_x_gt_one hx
  have hL := s4_log_ge hx
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  have hy_lo : x ^ taoAlpha ≤ y := le_rfl
  have hy_hi : y ≤ x ^ (taoAlpha ^ 2) := by
    apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hx1)
    have hta := taoAlpha_gt_one
    nlinarith only [hta]
  have hne_Iy : (taoIy x y).Nonempty := by
    apply Finset.card_pos.mp
    have hcard := taoIy_card_approx hx hy_lo hy_hi
    have ⟨_, hy_log_lo, _, _, _⟩ := s4_y_log_bounds hx hy_lo hy_hi
    have h43_hi := log_four_thirds_le_third
    have h43_pos : 0 < Real.log (4 / 3) := by linarith [log_four_thirds_gt_quarter]
    have hL45 := (s4_log_hierarchy hx).2.2.1
    have hmain : (3 / 1000 : ℝ) * Real.log x ≤ ((taoAlpha - 1) / Real.log (4 / 3)) * Real.log y := by
      have h1 : Real.log x ≤ Real.log y := by
        have := taoAlpha_gt_one; nlinarith only [this, hy_log_lo, hL_pos]
      have h2 : taoAlpha - 1 = 1 / 1000 := by unfold taoAlpha; norm_num
      rw [h2, show (1 / 1000 : ℝ) / Real.log (4 / 3) * Real.log y = (Real.log y / 1000) / Real.log (4 / 3) by ring,
        le_div_iff₀ h43_pos]
      nlinarith only [h1, h43_hi, hL_pos]
    have hpos_R : (0 : ℝ) < ((taoIy x y).card : ℝ) := by
      have hlo := (abs_le.mp hcard).1
      norm_num at hL hL45
      linarith only [hlo, hmain, hL, hL45]
    exact_mod_cast hpos_R
  obtain ⟨n, hn⟩ := hne_Iy
  have hmk : taoM0 x ≤ n - taoM0 x := (taoIy_mem_bounds hx hy_lo hy_hi hn).2.2.2.1
  rw [← sum_taoCn_mul_avg3_eq_taoZ (x := x) (E := E) (n := n) hmk]
  calc
    ∑ X : ZMod (3 ^ (n - taoM0 x)),
        taoCn x E n X * avg3 (taoM0 x) (n - taoM0 x) hmk (syrMeasure (n - taoM0 x)) X
        ≤ ∑ X : ZMod (3 ^ (n - taoM0 x)),
            3 * avg3 (taoM0 x) (n - taoM0 x) hmk (syrMeasure (n - taoM0 x)) X := by
          apply Finset.sum_le_sum
          intro X _
          have havg_nn : 0 ≤ avg3 (taoM0 x) (n - taoM0 x) hmk (syrMeasure (n - taoM0 x)) X := by
            rw [avg3_syrMeasure]
            exact mul_nonneg (by positivity) (syrMeasure_nonneg _ _)
          exact mul_le_mul_of_nonneg_right (tao_lemma_4_2_loam hx hy_lo hy_hi hn X) havg_nn
    _ = 3 * ∑ X : ZMod (3 ^ (n - taoM0 x)),
            avg3 (taoM0 x) (n - taoM0 x) hmk (syrMeasure (n - taoM0 x)) X := by
          rw [← Finset.mul_sum]
    _ = 3 := by rw [sum_avg3_syrMeasure_eq_one hmk, mul_one]

private theorem exp_neg_le_div_pow_six {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ (6 / u) ^ (6 : ℕ) := by
  have h1 : u / 6 ≤ Real.exp (u / 6) := by
    have := Real.add_one_le_exp (u / 6); linarith only [this]
  have h6 : (u / 6) ^ (6 : ℕ) ≤ Real.exp u := by
    have hpow := pow_le_pow_left₀ (by positivity) h1 6
    have hexp : (Real.exp (u / 6)) ^ (6 : ℕ) = Real.exp u := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rwa [hexp] at hpow
  rw [Real.exp_neg]
  have hinv : (Real.exp u)⁻¹ ≤ ((u / 6) ^ (6 : ℕ))⁻¹ :=
    inv_anti₀ (by positivity) h6
  have hrew : ((u / 6) ^ (6 : ℕ))⁻¹ = (6 / u) ^ (6 : ℕ) := by
    rw [← inv_pow, inv_div]
  rwa [hrew] at hinv

private theorem sum_geomTupleWeight_walkMod_eq_syrMeasure {k : ℕ} (hk : 1 ≤ k) (X : ZMod (3 ^ k)) :
    ∑ t ∈ Finset.univ.filter
        (fun t : Fin k → Fin (syrPeriod k) =>
          syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0 = X),
      geomTupleWeight t =
    (1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod k)) ^ k * syrMeasure k X := by
  let e : (Fin k → Fin (syrPeriod k)) ≃ (Fin k → Fin (syrPeriod k)) :=
    { toFun := fun t i => t i.rev
      invFun := fun t i => t i.rev
      left_inv := fun t => by funext i; simp
      right_inv := fun t => by funext i; simp }
  rw [Finset.sum_filter]
  have hreidx :=
    Fintype.sum_equiv e
      (fun t => if syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0 = X then geomTupleWeight t else 0)
      (fun s => if syrPrefixMod k s = X then geomTupleWeight s else 0)
      (fun t => by
        have hwalk : syrPrefixMod k (e t) =
            syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0 := by
          rw [syrPrefixMod_eq_syrWalkMod_rev]
          congr 1; apply congrArg List.ofFn; funext i; simp [e]
        have hwt : geomTupleWeight (e t) = geomTupleWeight t := by
          unfold geomTupleWeight
          congr 1
          exact Fintype.sum_equiv (Fin.revPerm (n := k))
            (fun i : Fin k => (t i.rev).val + 1)
            (fun i : Fin k => (t i).val + 1) (fun _ => rfl)
        rw [hwalk, hwt])
  rw [hreidx, ← Finset.sum_filter]
  exact sum_geomTupleWeight_eq_syrMeasure hk le_rfl X

private theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (g : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion g, f a ≤ ∑ i ∈ s, ∑ a ∈ g i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hui := Finset.sum_union_inter (s₁ := g i) (s₂ := s.biUnion g) (f := f)
    have hinter : 0 ≤ ∑ a ∈ g i ∩ s.biUnion g, f a := Finset.sum_nonneg (fun a _ => hf a)
    linarith only [hui, hinter, ih]

private theorem sum_geomTupleWeight_compl_taoGoodTuples_le {x y : ℝ} (hx : taoS4Threshold ≤ x)
    (hy_lo : x ^ taoAlpha ≤ y) (hy_hi : y ≤ x ^ (taoAlpha ^ 2))
    {n : ℕ} (hn : n ∈ taoIy x y) :
    let k := n - taoM0 x
    ∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k),
      geomTupleWeight t ≤
    4 * (72 : ℝ) ^ (6 : ℕ) * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
  intro k
  have hL := s4_log_ge hx
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  have ⟨_, hk_le_L, hk_pos, _⟩ := k_bounds_of_taoIy hx hy_lo hy_hi hn
  set L := Real.log x
  set lam : ℝ := L ^ ((3 : ℝ) / 5)
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hL_pos _
  -- Every `t ∉ taoGoodTuples x k` violates some slice `j ∈ Finset.Icc 1 k`
  let badSlice (j : ℕ) : Finset (Fin k → Fin (syrPeriod k)) :=
    Finset.univ.filter (fun t => lam ≤ |((tupleSliceSum t 0 j : ℕ) : ℝ) - 2 * (j : ℝ)|)
  have hsub :
      Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k) ⊆
        (Finset.Icc 1 k).biUnion badSlice := by
    intro t ht
    have hnot : t ∉ taoGoodTuples x k := (Finset.mem_filter.mp ht).2
    unfold taoGoodTuples at hnot
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    push Not at hnot
    obtain ⟨j, hj_le, hbad⟩ := hnot
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      rw [tupleSliceSum_zero_zero] at hbad
      simp only [Nat.cast_zero, mul_zero, sub_zero, abs_zero] at hbad
      linarith only [hbad, hlam_pos]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_pos, hj_le⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
  have hunion :
      ∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k),
        geomTupleWeight t ≤
      ∑ j ∈ Finset.Icc 1 k, ∑ t ∈ badSlice j, geomTupleWeight t :=
    le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => geomTupleWeight_nonneg t))
      (sum_biUnion_le_of_nonneg (Finset.Icc 1 k) badSlice geomTupleWeight_nonneg)
  -- Per-slice Chernoff bound `≤ 4 * 72^6 * L^(-6/5)`
  have hslice_le : ∀ j ∈ Finset.Icc 1 k,
      ∑ t ∈ badSlice j, geomTupleWeight t ≤ 4 * (72 : ℝ) ^ (6 : ℕ) * L ^ (-(6 / 5 : ℝ)) := by
    intro j hj
    have ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj
    have hch := geomTrunc_slice_chernoff (n := k) (P := syrPeriod k) (i := 0) (j := j)
      (by omega) hjk (le_of_lt hlam_pos)
    simp only [Nat.sub_zero] at hch
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hj_le_L : (j : ℝ) ≤ L := le_trans (Nat.cast_le.mpr hjk) hk_le_L
    have hlam_sq : lam ^ 2 = L ^ ((6 : ℝ) / 5) := by
      dsimp only [lam]; rw [sq, ← Real.rpow_add hL_pos]; congr 1; norm_num
    have hL65_div : L ^ ((6 : ℝ) / 5) / L = L ^ ((1 : ℝ) / 5) := by
      rw [div_eq_iff (ne_of_gt hL_pos)]
      conv_rhs => rhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL_pos]; congr 1; norm_num
    have harg1 : L ^ ((1 : ℝ) / 5) / 12 ≤ lam ^ 2 / (12 * (j : ℝ)) := by
      rw [hlam_sq, ← hL65_div, div_div, mul_comm L 12]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith only [hj_le_L])
    have harg2 : L ^ ((1 : ℝ) / 5) / 12 ≤ lam / 6 := by
      have hL1 : 1 ≤ L := by norm_num at hL; linarith only [hL]
      have hpow_le : L ^ ((1 : ℝ) / 5) ≤ L ^ ((3 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      dsimp only [lam]
      linarith only [hpow_le, Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 5)]
    have hexp_u : Real.exp (-(L ^ ((1 : ℝ) / 5) / 12)) ≤ (72 : ℝ) ^ (6 : ℕ) * L ^ (-(6 / 5 : ℝ)) := by
      have hu_pos : 0 < L ^ ((1 : ℝ) / 5) / 12 := by positivity
      have h1 := exp_neg_le_div_pow_six hu_pos
      have hrew : (6 / (L ^ ((1 : ℝ) / 5) / 12)) ^ (6 : ℕ) = (72 : ℝ) ^ (6 : ℕ) * L ^ (-(6 / 5 : ℝ)) := by
        rw [div_div_eq_mul_div, show (6 : ℝ) * 12 = 72 by norm_num, div_pow, div_eq_mul_inv]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos), ← Real.rpow_neg (le_of_lt hL_pos)]
        congr 1; norm_num
      rwa [hrew] at h1
    have he1 : Real.exp (-(lam ^ 2 / (12 * (j : ℝ)))) ≤ Real.exp (-(L ^ ((1 : ℝ) / 5) / 12)) :=
      Real.exp_le_exp.mpr (by linarith only [harg1])
    have he2 : Real.exp (-(lam / 6)) ≤ Real.exp (-(L ^ ((1 : ℝ) / 5) / 12)) :=
      Real.exp_le_exp.mpr (by linarith only [harg2])
    have hbound :
        2 * (Real.exp (-(lam ^ 2 / (12 * (j : ℝ)))) + Real.exp (-(lam / 6))) ≤
          4 * (72 : ℝ) ^ (6 : ℕ) * L ^ (-(6 / 5 : ℝ)) := by
      linarith only [he1, he2, hexp_u]
    exact le_trans hch hbound
  -- Sum over `j ∈ Finset.Icc 1 k` (`card = k ≤ L`)
  have hsum_le :
      ∑ j ∈ Finset.Icc 1 k, ∑ t ∈ badSlice j, geomTupleWeight t ≤
        ((Finset.Icc 1 k).card : ℝ) * (4 * (72 : ℝ) ^ (6 : ℕ) * L ^ (-(6 / 5 : ℝ))) := by
    calc
      ∑ j ∈ Finset.Icc 1 k, ∑ t ∈ badSlice j, geomTupleWeight t
          ≤ ∑ _j ∈ Finset.Icc 1 k, (4 * (72 : ℝ) ^ (6 : ℕ) * L ^ (-(6 / 5 : ℝ))) :=
            Finset.sum_le_sum hslice_le
      _ = ((Finset.Icc 1 k).card : ℝ) * (4 * (72 : ℝ) ^ (6 : ℕ) * L ^ (-(6 / 5 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((Finset.Icc 1 k).card : ℝ) ≤ L := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]; exact hk_le_L
  have hprod :
      ((Finset.Icc 1 k).card : ℝ) * (4 * (72 : ℝ) ^ (6 : ℕ) * L ^ (-(6 / 5 : ℝ))) ≤
        4 * (72 : ℝ) ^ (6 : ℕ) * L ^ (-(1 / 5 : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hcard_le (by positivity : (0 : ℝ) ≤ 4 * (72 : ℝ) ^ (6 : ℕ) * L ^ (-(6 / 5 : ℝ)))
    have h2 : L * (4 * (72 : ℝ) ^ (6 : ℕ) * L ^ (-(6 / 5 : ℝ))) =
        4 * (72 : ℝ) ^ (6 : ℕ) * L ^ (-(1 / 5 : ℝ)) := by
      have hLpow : L * L ^ (-(6 / 5 : ℝ)) = L ^ (-(1 / 5 : ℝ)) := by
        conv_lhs => lhs; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL_pos]; congr 1; norm_num
      calc L * (4 * (72 : ℝ) ^ (6 : ℕ) * L ^ (-(6 / 5 : ℝ)))
          = 4 * (72 : ℝ) ^ (6 : ℕ) * (L * L ^ (-(6 / 5 : ℝ))) := by ring
        _ = 4 * (72 : ℝ) ^ (6 : ℕ) * L ^ (-(1 / 5 : ℝ)) := by rw [hLpow]
    linarith only [h1, h2]
  exact le_trans (le_trans hunion hsum_le) hprod

/-- **Tao (2019), Section 4 Oscillation Replacement (`\eqref{zeno}`)**:
assuming `Prop114Decay`, there exists `C > 0` such that for all `x ≥ taoS4Threshold`,
`y ∈ [x^α, x^(α^2)]`, `n ∈ taoIy x y`, and `E : ℕ → Prop`, letting `k = n - taoM0 x`:
`|∑ t ∈ taoGoodTuples x k, geomTupleWeight t * taoCn x E n (syrWalkMod k (List.ofFn (fun i => (t i).val + 1)) 0) - taoZ x E| ≤ C * (Real.log x)^(-(1/5 : ℝ))`. -/
theorem tao_zeno_of_prop114 (h114 : Prop114Decay) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x y : ℝ), taoS4Threshold ≤ x → x ^ taoAlpha ≤ y → y ≤ x ^ (taoAlpha ^ 2) →
        ∀ n ∈ taoIy x y, ∀ E : ℕ → Prop,
          let k := n - taoM0 x
          |∑ t ∈ taoGoodTuples x k,
              geomTupleWeight t *
                taoCn x E n (syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0) -
            taoZ x E| ≤
            C * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := h114 1
  refine ⟨12 * (72 : ℝ) ^ (6 : ℕ) + 3 + 6 * (10 : ℝ) ^ (5 : ℕ) * C₁, by positivity, ?_⟩
  intro x y hx hy_lo hy_hi n hn E k
  let m₀ := taoM0 x
  have hL := s4_log_ge hx
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  have hm0 := taoM0_bounds hx
  have hIy := taoIy_mem_bounds hx hy_lo hy_hi hn
  have ⟨hk_lo, _, hk_pos, hper⟩ := k_bounds_of_taoIy hx hy_lo hy_hi hn
  have hmk : m₀ ≤ k := hIy.2.2.2.1
  have hCn_le : ∀ X : ZMod (3 ^ k), taoCn x E n X ≤ 3 :=
    fun X => tao_lemma_4_2_loam hx hy_lo hy_hi hn X
  have hCn_nn : ∀ X : ZMod (3 ^ k), 0 ≤ taoCn x E n X :=
    fun X => taoCn_nonneg x E n X
  let f (t : Fin k → Fin (syrPeriod k)) : ℝ :=
    geomTupleWeight t * taoCn x E n (syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0)
  -- Step A: Replace `taoGoodTuples x k` by all of `Fin k → Fin (syrPeriod k)`
  have hstepA :
      |∑ t ∈ taoGoodTuples x k, f t - ∑ t : Fin k → Fin (syrPeriod k), f t| ≤
        12 * (72 : ℝ) ^ (6 : ℕ) * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    have hsplit :
        ∑ t : Fin k → Fin (syrPeriod k), f t =
          ∑ t ∈ taoGoodTuples x k, f t +
          ∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k), f t := by
      have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k → Fin (syrPeriod k)))
        (fun t => t ∈ taoGoodTuples x k) f).symm
      rw [h1]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext t; simp
    have hdiff :
        ∑ t ∈ taoGoodTuples x k, f t - ∑ t : Fin k → Fin (syrPeriod k), f t =
          -∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k), f t := by
      linarith only [hsplit]
    rw [hdiff, abs_neg, abs_of_nonneg (Finset.sum_nonneg (fun t _ => mul_nonneg (geomTupleWeight_nonneg t) (hCn_nn _)))]
    calc
      ∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k), f t
          ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k),
              3 * geomTupleWeight t := by
            apply Finset.sum_le_sum; intro t _
            dsimp only [f]
            have h1 := mul_le_mul_of_nonneg_left
              (hCn_le (syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0))
              (geomTupleWeight_nonneg t)
            linarith only [h1]
      _ = 3 * ∑ t ∈ Finset.univ.filter (fun t : Fin k → Fin (syrPeriod k) => t ∉ taoGoodTuples x k),
              geomTupleWeight t := by rw [← Finset.mul_sum]
      _ ≤ 3 * (4 * (72 : ℝ) ^ (6 : ℕ) * (Real.log x) ^ (-(1 / 5 : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_geomTupleWeight_compl_taoGoodTuples_le hx hy_lo hy_hi hn) (by norm_num)
      _ = 12 * (72 : ℝ) ^ (6 : ℕ) * (Real.log x) ^ (-(1 / 5 : ℝ)) := by ring
  -- Step B: Group full tuple sum by `syrWalkMod` fiber and remove `(1 - 2^(-syrPeriod k))^k`
  have hfull_eq :
      ∑ t : Fin k → Fin (syrPeriod k), f t =
        (1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod k)) ^ k *
          ∑ X : ZMod (3 ^ k), taoCn x E n X * syrMeasure k X := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ k))))
      (g := fun t : Fin k → Fin (syrPeriod k) => syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0)
      (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X _
    have hterm :
        ∑ t ∈ Finset.univ.filter
            (fun t : Fin k → Fin (syrPeriod k) =>
              syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0 = X), f t =
        (∑ t ∈ Finset.univ.filter
            (fun t : Fin k → Fin (syrPeriod k) =>
              syrWalkMod k (List.ofFn (fun i : Fin k => (t i).val + 1)) 0 = X),
          geomTupleWeight t) * taoCn x E n X := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t ht
      dsimp only [f]
      rw [(Finset.mem_filter.mp ht).2]
    rw [hterm, sum_geomTupleWeight_walkMod_eq_syrMeasure hk_pos X]
    ring
  have hstepB :
      |∑ t : Fin k → Fin (syrPeriod k), f t -
          ∑ X : ZMod (3 ^ k), taoCn x E n X * syrMeasure k X| ≤
        3 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    rw [hfull_eq]
    set p : ℝ := (1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod k)) ^ k
    set S : ℝ := ∑ X : ZMod (3 ^ k), taoCn x E n X * syrMeasure k X
    have hp_le1 : p ≤ 1 := by
      dsimp only [p]
      have h1 : (1 : ℝ) / ((2 : ℝ) ^ syrPeriod k) ≤ 1 :=
        div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
      exact pow_le_one₀ (by linarith only [h1]) (by linarith only [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ syrPeriod k by positivity])
    have hp_ge : 1 - (k : ℝ) / ((2 : ℝ) ^ syrPeriod k) ≤ p := by
      dsimp only [p]
      have hbase : (-2 : ℝ) ≤ -((1 : ℝ) / ((2 : ℝ) ^ syrPeriod k)) := by
        have h1 : (1 : ℝ) / ((2 : ℝ) ^ syrPeriod k) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
        linarith only [h1]
      have hbern := one_add_mul_le_pow hbase k
      have hrew1 : 1 + -((1 : ℝ) / ((2 : ℝ) ^ syrPeriod k)) = 1 - (1 : ℝ) / ((2 : ℝ) ^ syrPeriod k) := by ring
      have hrew2 : 1 + (k : ℝ) * -((1 : ℝ) / ((2 : ℝ) ^ syrPeriod k)) =
          1 - (k : ℝ) / ((2 : ℝ) ^ syrPeriod k) := by ring
      rw [hrew1, hrew2] at hbern
      exact hbern
    have hS_nn : 0 ≤ S :=
      Finset.sum_nonneg (fun X _ => mul_nonneg (hCn_nn X) (syrMeasure_nonneg k X))
    have hS_le3 : S ≤ 3 := by
      calc S ≤ ∑ X : ZMod (3 ^ k), 3 * syrMeasure k X :=
              Finset.sum_le_sum (fun X _ => mul_le_mul_of_nonneg_right (hCn_le X) (syrMeasure_nonneg k X))
        _ = 3 * ∑ X : ZMod (3 ^ k), syrMeasure k X := by rw [← Finset.mul_sum]
        _ = 3 := by rw [syrMeasure_sum_eq_one, mul_one]
    have hk_div_le : (k : ℝ) / ((2 : ℝ) ^ syrPeriod k) ≤ (Real.log x) ^ (-(1 / 5 : ℝ)) := by
      have hk_sq_le : k * k ≤ 2 ^ syrPeriod k := by
        have h1 : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
        have h2 : k * k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul h1 h1
        have h3 : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
        have h4 : 2 ^ (2 * k) ≤ 2 ^ syrPeriod k := Nat.pow_le_pow_right (by decide) hper
        omega
      have hk_sq_R : (k : ℝ) * (k : ℝ) ≤ (2 : ℝ) ^ syrPeriod k := by exact_mod_cast hk_sq_le
      have hk_pos_R : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hdiv1 : (k : ℝ) / ((2 : ℝ) ^ syrPeriod k) ≤ 1 / (k : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hk_pos_R]
        linarith only [hk_sq_R]
      have hdiv2 : 1 / (k : ℝ) ≤ (Real.log x) ^ (-(1 / 5 : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hL_pos), one_div, inv_le_inv₀ hk_pos_R (Real.rpow_pos_of_pos hL_pos _)]
        have hL1 : 1 ≤ Real.log x := by norm_num at hL; linarith only [hL]
        have hpow_le : (Real.log x) ^ ((1 : ℝ) / 5) ≤ (Real.log x) ^ ((4 : ℝ) / 5) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
        have hL45 := (s4_log_hierarchy hx).2.2.1
        norm_num at hL45
        linarith only [hpow_le, hL45, hk_lo]
      exact le_trans hdiv1 hdiv2
    have hdiff_eq : p * S - S = -(1 - p) * S := by ring
    rw [hdiff_eq, abs_mul, abs_neg, abs_of_nonneg (by linarith only [hp_le1]), abs_of_nonneg hS_nn]
    have h1mp : 1 - p ≤ (Real.log x) ^ (-(1 / 5 : ℝ)) := by linarith only [hp_ge, hk_div_le]
    nlinarith only [h1mp, hS_le3, hS_nn, show 0 ≤ 1 - p by linarith only [hp_le1]]
  -- Step C: Replace `syrMeasure k` by `avg3 m₀ k hmk (syrMeasure k)` via `Prop114Decay` (`A = 1`)
  have hstepC :
      |∑ X : ZMod (3 ^ k), taoCn x E n X * syrMeasure k X - taoZ x E| ≤
        6 * (10 : ℝ) ^ (5 : ℕ) * C₁ * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    rw [← sum_taoCn_mul_avg3_eq_taoZ (x := x) (E := E) (n := n) hmk]
    have hsub :
        ∑ X : ZMod (3 ^ k), taoCn x E n X * syrMeasure k X -
          ∑ X : ZMod (3 ^ k), taoCn x E n X * avg3 m₀ k hmk (syrMeasure k) X =
        ∑ X : ZMod (3 ^ k), taoCn x E n X * (syrMeasure k X - avg3 m₀ k hmk (syrMeasure k) X) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro X _; ring
    rw [hsub]
    have hosc_bound :
        |∑ X : ZMod (3 ^ k), taoCn x E n X * (syrMeasure k X - avg3 m₀ k hmk (syrMeasure k) X)| ≤
          3 * osc3 m₀ k hmk (syrMeasure k) := by
      calc
        |∑ X : ZMod (3 ^ k), taoCn x E n X * (syrMeasure k X - avg3 m₀ k hmk (syrMeasure k) X)|
            ≤ ∑ X : ZMod (3 ^ k), |taoCn x E n X * (syrMeasure k X - avg3 m₀ k hmk (syrMeasure k) X)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ X : ZMod (3 ^ k), taoCn x E n X * |syrMeasure k X - avg3 m₀ k hmk (syrMeasure k) X| := by
              apply Finset.sum_congr rfl; intro X _
              rw [abs_mul, abs_of_nonneg (hCn_nn X)]
        _ ≤ ∑ X : ZMod (3 ^ k), 3 * |syrMeasure k X - avg3 m₀ k hmk (syrMeasure k) X| :=
              Finset.sum_le_sum (fun X _ => mul_le_mul_of_nonneg_right (hCn_le X) (abs_nonneg _))
        _ = 3 * osc3 m₀ k hmk (syrMeasure k) := by
              unfold osc3; rw [← Finset.mul_sum]
    have h114_inst := hC₁ m₀ k hm0.1 hmk
    have hm0_inv : (m₀ : ℝ) ^ (-((1 : ℕ) : ℝ)) ≤ 2 * (10 : ℝ) ^ (5 : ℕ) * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
      have hm0_pos_R : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm0.1
      rw [Nat.cast_one, Real.rpow_neg_one]
      have h1 : (m₀ : ℝ)⁻¹ ≤ (Real.log x / (2 * (10 : ℝ) ^ (5 : ℕ)))⁻¹ :=
        inv_anti₀ (by positivity) hm0.2.1
      have h2 : (Real.log x / (2 * (10 : ℝ) ^ (5 : ℕ)))⁻¹ = 2 * (10 : ℝ) ^ (5 : ℕ) * (Real.log x)⁻¹ := by
        rw [inv_div, div_eq_mul_inv]
      have h3 : (Real.log x)⁻¹ ≤ (Real.log x) ^ (-(1 / 5 : ℝ)) := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num at hL; linarith only [hL]) (by norm_num)
      rw [h2] at h1
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * (10 : ℝ) ^ (5 : ℕ))
      linarith only [h1, h4]
    have hmul : 3 * osc3 m₀ k hmk (syrMeasure k) ≤
        6 * (10 : ℝ) ^ (5 : ℕ) * C₁ * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
      calc 3 * osc3 m₀ k hmk (syrMeasure k)
          ≤ 3 * (C₁ * (m₀ : ℝ) ^ (-((1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left h114_inst (by norm_num)
        _ = 3 * C₁ * (m₀ : ℝ) ^ (-((1 : ℕ) : ℝ)) := by ring
        _ ≤ 3 * C₁ * (2 * (10 : ℝ) ^ (5 : ℕ) * (Real.log x) ^ (-(1 / 5 : ℝ))) :=
              mul_le_mul_of_nonneg_left hm0_inv (by positivity)
        _ = 6 * (10 : ℝ) ^ (5 : ℕ) * C₁ * (Real.log x) ^ (-(1 / 5 : ℝ)) := by ring
    exact le_trans hosc_bound hmul
  -- Combine Steps A + B + C by triangle inequality
  have htri :
      |∑ t ∈ taoGoodTuples x k, f t - taoZ x E| ≤
        |∑ t ∈ taoGoodTuples x k, f t - ∑ t : Fin k → Fin (syrPeriod k), f t| +
        |∑ t : Fin k → Fin (syrPeriod k), f t - ∑ X : ZMod (3 ^ k), taoCn x E n X * syrMeasure k X| +
        |∑ X : ZMod (3 ^ k), taoCn x E n X * syrMeasure k X - taoZ x E| := by
    have h1 := abs_sub_le (∑ t ∈ taoGoodTuples x k, f t) (∑ t : Fin k → Fin (syrPeriod k), f t) (taoZ x E)
    have h2 := abs_sub_le (∑ t : Fin k → Fin (syrPeriod k), f t)
      (∑ X : ZMod (3 ^ k), taoCn x E n X * syrMeasure k X) (taoZ x E)
    linarith only [h1, h2]
  change |∑ t ∈ taoGoodTuples x k, f t - taoZ x E| ≤ _
  linarith only [htri, hstepA, hstepB, hstepC]

/-- **Tao (2019), Section 4 Master Triple-Sum Approximation**:
assuming `Prop114Decay`, there exists `C > 0` such that for all `x ≥ taoS4Threshold`,
`y ∈ [x^α, x^(α^2)]`, and `E : ℕ → Prop`, the triple sum of `logOddProb y (y^α)` over
`n ∈ taoIy x y`, `t ∈ taoGoodTuples x (n - taoM0 x)`, and `M ∈ taoEPrime x E`
approximates the `y`-independent quantity `(2 / Real.log (4 / 3)) * taoZ x E` to within
`C * (Real.log x) ^ (-(1 / 5 : ℝ))`. -/
theorem tao_triple_sum_approx_of_prop114 (h114 : Prop114Decay) :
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
            C * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
  obtain ⟨C_z, hC_z_pos, hzeno⟩ := tao_zeno_of_prop114 h114
  refine ⟨162 + 9 * C_z + 18000, by positivity, ?_⟩
  intro x y hx hy_lo hy_hi E
  have hx_pos := s4_x_pos hx
  have hL := s4_log_ge hx
  have hL_pos : 0 < Real.log x := lt_of_lt_of_le (by positivity) hL
  have h43_lo := log_four_thirds_gt_quarter
  have h43_pos : 0 < Real.log (4 / 3) := by linarith only [h43_lo]
  have ⟨_, hy_log_lo, _, _, _⟩ := s4_y_log_bounds hx hy_lo hy_hi
  set W : ℝ := ((taoAlpha - 1) / 2) * Real.log y
  have hW_ge : Real.log x / 2000 ≤ W := by
    dsimp only [W]
    have hta1 : taoAlpha - 1 = 1 / 1000 := by unfold taoAlpha; norm_num
    have hta2 : taoAlpha = 1001 / 1000 := rfl
    rw [hta1]; rw [hta2] at hy_log_lo
    linarith only [hy_log_lo, hL_pos]
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hW_ge
  -- Auxiliary `I_y` cardinality ratio approximation: `|card(taoIy) / W - 2 / log(4/3)| ≤ 6000 * L^(-1/5)`
  have hcard_ratio :
      |((taoIy x y).card : ℝ) / W - 2 / Real.log (4 / 3 : ℝ)| ≤
        6000 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    have hcard := taoIy_card_approx hx hy_lo hy_hi
    have hmain_cancel :
        (((taoAlpha - 1) / Real.log (4 / 3 : ℝ)) * Real.log y) / W = 2 / Real.log (4 / 3 : ℝ) := by
      dsimp only [W]
      have hta_ne : taoAlpha - 1 ≠ 0 := ne_of_gt (sub_pos.mpr taoAlpha_gt_one)
      have hlogy_ne : Real.log y ≠ 0 := by
        have hta_pos := taoAlpha_pos
        exact ne_of_gt (lt_of_lt_of_le (mul_pos hta_pos hL_pos) hy_log_lo)
      field_simp [hta_ne, hlogy_ne, ne_of_gt h43_pos]
    rw [← hmain_cancel, ← sub_div, abs_div, abs_of_pos hW_pos]
    have hdiv_le :
        |((taoIy x y).card : ℝ) - ((taoAlpha - 1) / Real.log (4 / 3 : ℝ)) * Real.log y| / W ≤
          (2 * (Real.log x) ^ ((4 : ℝ) / 5) + 2) / (Real.log x / 2000) :=
      div_le_div₀ (by positivity) hcard (by positivity) hW_ge
    refine le_trans hdiv_le ?_
    have h2_le : (2 : ℝ) ≤ (Real.log x) ^ ((4 : ℝ) / 5) := by
      have h1 := (s4_log_hierarchy hx).2.1
      have h10 := s4_log_rpow_tenth_ge hx
      have hL1 : 1 ≤ Real.log x := by norm_num at hL; linarith only [hL]
      have hpow : (Real.log x) ^ ((1 : ℝ) / 10) ≤ (Real.log x) ^ ((4 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      linarith only [h10, hpow]
    have hrew : (3 * (Real.log x) ^ ((4 : ℝ) / 5)) / (Real.log x / 2000) =
        6000 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
      have hpow : (Real.log x) ^ ((4 : ℝ) / 5) / Real.log x = (Real.log x) ^ (-(1 / 5 : ℝ)) := by
        rw [div_eq_iff (ne_of_gt hL_pos)]
        conv_rhs => rhs; rw [← Real.rpow_one (Real.log x)]
        rw [← Real.rpow_add hL_pos]; congr 1; norm_num
      rw [show (3 * (Real.log x) ^ ((4 : ℝ) / 5)) / (Real.log x / 2000) =
        6000 * ((Real.log x) ^ ((4 : ℝ) / 5) / Real.log x) by ring, hpow]
    have hnum_le : 2 * (Real.log x) ^ ((4 : ℝ) / 5) + 2 ≤ 3 * (Real.log x) ^ ((4 : ℝ) / 5) := by
      linarith only [h2_le]
    have hstep := div_le_div_of_nonneg_right hnum_le (by positivity : (0 : ℝ) ≤ Real.log x / 2000)
    linarith only [hstep, hrew]
  have hcard_div_le9 : ((taoIy x y).card : ℝ) / W ≤ 9 := by
    have h1 := (abs_le.mp hcard_ratio).2
    have h2 : 2 / Real.log (4 / 3 : ℝ) ≤ 8 := by
      rw [div_le_iff₀ h43_pos]; linarith only [h43_lo]
    have h3 : 6000 * (Real.log x) ^ (-(1 / 5 : ℝ)) ≤ 1 := by
      have h10 := s4_log_rpow_tenth_ge hx
      have hL15 : (10 : ℝ) ^ (6 : ℕ) ≤ (Real.log x) ^ ((1 : ℝ) / 5) := by
        have hsq : (Real.log x) ^ ((1 : ℝ) / 5) =
            (Real.log x) ^ ((1 : ℝ) / 10) * (Real.log x) ^ ((1 : ℝ) / 10) := by
          rw [← Real.rpow_add hL_pos]; congr 1; norm_num
        rw [hsq]; norm_num; nlinarith only [h10]
      rw [Real.rpow_neg (le_of_lt hL_pos), mul_inv_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
      norm_num at hL15; linarith only [hL15]
    linarith only [h1, h2, h3]
  -- Define `S_n` and the main approximation `M_sum = (∑ n ∈ taoIy x y, S_n n) / W`
  let S_n (n : ℕ) : ℝ :=
    ∑ t ∈ taoGoodTuples x (n - taoM0 x),
      geomTupleWeight t *
        taoCn x E n (syrWalkMod (n - taoM0 x) (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) 0)
  let mainTerm (n : ℕ) (t : Fin (n - taoM0 x) → Fin (syrPeriod (n - taoM0 x))) (M : ℕ) : ℝ :=
    let k := n - taoM0 x
    let as := List.ofFn (fun i : Fin k => (t i).val + 1)
    if (M : ZMod (3 ^ k)) = syrWalkMod k as 0 then
      ((1 / 2 : ℝ) ^ as.sum * ((3 ^ k : ℕ) : ℝ) / (M : ℝ)) / W
    else 0
  have hmain_sum_M : ∀ n : ℕ, ∀ t : Fin (n - taoM0 x) → Fin (syrPeriod (n - taoM0 x)),
      ∑ M ∈ taoEPrime x E, mainTerm n t M =
        (geomTupleWeight t *
          taoCn x E n (syrWalkMod (n - taoM0 x) (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) 0)) / W := by
    intro n t
    let k := n - taoM0 x
    let as := List.ofFn (fun i : Fin k => (t i).val + 1)
    let X := syrWalkMod k as 0
    have hsum_as : as.sum = ∑ i : Fin k, ((t i).val + 1) := List.sum_ofFn
    dsimp only [mainTerm]
    rw [← Finset.sum_filter]
    unfold taoCn geomTupleWeight
    rw [hsum_as]
    have hfactor :
        ∑ M ∈ (taoEPrime x E).filter (fun M : ℕ => (M : ZMod (3 ^ k)) = X),
          ((1 / 2 : ℝ) ^ (∑ i : Fin k, ((t i).val + 1)) * ((3 ^ k : ℕ) : ℝ) / (M : ℝ)) / W =
        (((1 / 2 : ℝ) ^ (∑ i : Fin k, ((t i).val + 1)) * ((3 ^ k : ℕ) : ℝ)) / W) *
          ∑ M ∈ (taoEPrime x E).filter (fun M : ℕ => (M : ZMod (3 ^ k)) = X), (1 : ℝ) / (M : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro M _; ring
    rw [hfactor]
    ring
  have hMsum_eq :
      ∑ n ∈ taoIy x y, ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ taoEPrime x E, mainTerm n t M =
        (∑ n ∈ taoIy x y, S_n n) / W := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro n _
    dsimp only [S_n]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro t _
    exact hmain_sum_M n t
  -- Step 1: Replace `logOddProb` by `mainTerm` via `tao_inversion_weight_approx`
  have hSn_le3 : ∀ n ∈ taoIy x y, S_n n ≤ 3 := by
    intro n hn
    dsimp only [S_n]
    calc
      ∑ t ∈ taoGoodTuples x (n - taoM0 x),
          geomTupleWeight t *
            taoCn x E n (syrWalkMod (n - taoM0 x) (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)) 0)
          ≤ ∑ t ∈ taoGoodTuples x (n - taoM0 x), geomTupleWeight t * 3 :=
            Finset.sum_le_sum (fun t _ =>
              mul_le_mul_of_nonneg_left (tao_lemma_4_2_loam hx hy_lo hy_hi hn _) (geomTupleWeight_nonneg t))
      _ ≤ ∑ t : Fin (n - taoM0 x) → Fin (syrPeriod (n - taoM0 x)), geomTupleWeight t * 3 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun t _ _ => mul_nonneg (geomTupleWeight_nonneg t) (by norm_num))
      _ = (∑ t : Fin (n - taoM0 x) → Fin (syrPeriod (n - taoM0 x)), geomTupleWeight t) * 3 := by
            rw [← Finset.sum_mul]
      _ ≤ 1 * 3 := by
            apply mul_le_mul_of_nonneg_right _ (by norm_num)
            rw [sum_geomTupleWeight]
            have hle1 : (1 / 2 : ℝ) ^ syrPeriod (n - taoM0 x) ≤ 1 :=
              pow_le_one₀ (by norm_num) (by norm_num)
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ syrPeriod (n - taoM0 x) := by positivity
            exact pow_le_one₀ (by linarith only [hle1]) (by linarith only [hnn])
      _ = 3 := one_mul 3
  have hMsum_le27 : (∑ n ∈ taoIy x y, S_n n) / W ≤ 27 := by
    have h1 : ∑ n ∈ taoIy x y, S_n n ≤ ((taoIy x y).card : ℝ) * 3 := by
      calc ∑ n ∈ taoIy x y, S_n n ≤ ∑ _n ∈ taoIy x y, (3 : ℝ) := Finset.sum_le_sum hSn_le3
        _ = ((taoIy x y).card : ℝ) * 3 := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ n ∈ taoIy x y, S_n n) / W ≤ (((taoIy x y).card : ℝ) / W) * 3 := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h1 (le_of_lt hW_pos)
    linarith only [h2, hcard_div_le9]
  have hx_half_le_L : x ^ (-(1 / 2 : ℝ)) ≤ (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    have hL15_le : (Real.log x) ^ ((1 : ℝ) / 5) ≤ Real.log x / 2 := by
      have hL1 : 1 ≤ Real.log x := by norm_num at hL; linarith only [hL]
      have h1 : (Real.log x) ^ ((1 : ℝ) / 5) ≤ (Real.log x) ^ ((4 : ℝ) / 5) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      have h2 := (s4_log_hierarchy hx).2.2.1
      norm_num at h2
      linarith only [h1, h2, hL_pos]
    have hexp_ge : (Real.log x) ^ ((1 : ℝ) / 5) ≤ x ^ ((1 : ℝ) / 2) := by
      have h1 : Real.log x / 2 ≤ Real.exp (Real.log x / 2) := by
        have := Real.add_one_le_exp (Real.log x / 2); linarith only [this]
      have h2 : x ^ ((1 : ℝ) / 2) = Real.exp (Real.log x / 2) := by
        rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
      linarith only [hL15_le, h1, h2]
    rw [Real.rpow_neg (le_of_lt hx_pos), Real.rpow_neg (le_of_lt hL_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hL_pos _) hexp_ge
  have hstep1 :
      |∑ n ∈ taoIy x y,
          ∑ t ∈ taoGoodTuples x (n - taoM0 x),
            ∑ M ∈ taoEPrime x E,
              logOddProb y (y ^ taoAlpha)
                (fun N =>
                  2 ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * M =
                    3 ^ (n - taoM0 x) * N +
                      syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1))) -
        (∑ n ∈ taoIy x y, S_n n) / W| ≤
      162 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    rw [← hMsum_eq]
    have hsub :
        ∑ n ∈ taoIy x y,
          ∑ t ∈ taoGoodTuples x (n - taoM0 x),
            ∑ M ∈ taoEPrime x E,
              logOddProb y (y ^ taoAlpha)
                (fun N =>
                  2 ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * M =
                    3 ^ (n - taoM0 x) * N +
                      syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1))) -
        ∑ n ∈ taoIy x y, ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ taoEPrime x E, mainTerm n t M =
        ∑ n ∈ taoIy x y, ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ taoEPrime x E,
          (logOddProb y (y ^ taoAlpha)
            (fun N =>
              2 ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * M =
                3 ^ (n - taoM0 x) * N +
                  syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1))) -
            mainTerm n t M) := by
      simp_rw [← Finset.sum_sub_distrib]
    rw [hsub]
    have hpt : ∀ n ∈ taoIy x y, ∀ t ∈ taoGoodTuples x (n - taoM0 x), ∀ M ∈ taoEPrime x E,
        |logOddProb y (y ^ taoAlpha)
            (fun N =>
              2 ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * M =
                3 ^ (n - taoM0 x) * N +
                  syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1))) -
          mainTerm n t M| ≤
        6 * x ^ (-(1 / 2 : ℝ)) * mainTerm n t M := by
      intro n hn t ht M hM
      let k := n - taoM0 x
      let as := List.ofFn (fun i : Fin k => (t i).val + 1)
      have hlen : as.length = k := List.length_ofFn
      have hpos_as : ∀ a ∈ as, 1 ≤ a := by
        intro a ha; rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; omega
      have hsum_tube : |(as.sum : ℝ) - 2 * (k : ℝ)| < (Real.log x) ^ ((3 : ℝ) / 5) := by
        have ht_cond : ∀ j ≤ k, |((tupleSliceSum t 0 j : ℕ) : ℝ) - 2 * (j : ℝ)| < (Real.log x) ^ ((3 : ℝ) / 5) := by
          simpa [taoGoodTuples] using ht
        have htake_all : as.take k = as := List.take_of_length_le (le_of_eq hlen)
        have hslice := tupleSliceSum_eq_take_ofFn t (j := k) le_rfl
        rw [htake_all] at hslice
        rw [← hslice]
        exact ht_cond k le_rfl
      exact tao_inversion_weight_approx hx hy_lo hy_hi hn hM as hlen hpos_as hsum_tube
    let err (n : ℕ) (t : Fin (n - taoM0 x) → Fin (syrPeriod (n - taoM0 x))) (M : ℕ) : ℝ :=
      logOddProb y (y ^ taoAlpha)
        (fun N =>
          2 ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * M =
            3 ^ (n - taoM0 x) * N +
              syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1))) -
        mainTerm n t M
    have habs_le :
        |∑ n ∈ taoIy x y, ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ taoEPrime x E, err n t M| ≤
        6 * x ^ (-(1 / 2 : ℝ)) *
          ∑ n ∈ taoIy x y, ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ taoEPrime x E, mainTerm n t M := by
      calc
        |∑ n ∈ taoIy x y, ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ taoEPrime x E, err n t M|
            ≤ ∑ n ∈ taoIy x y,
                |∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ taoEPrime x E, err n t M| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ taoIy x y, ∑ t ∈ taoGoodTuples x (n - taoM0 x),
              |∑ M ∈ taoEPrime x E, err n t M| :=
            Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ n ∈ taoIy x y, ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ taoEPrime x E, |err n t M| :=
            Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ n ∈ taoIy x y, ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ taoEPrime x E,
              (6 * x ^ (-(1 / 2 : ℝ)) * mainTerm n t M) :=
            Finset.sum_le_sum (fun n hn => Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun M hM => hpt n hn t ht M hM)))
        _ = 6 * x ^ (-(1 / 2 : ℝ)) *
              ∑ n ∈ taoIy x y, ∑ t ∈ taoGoodTuples x (n - taoM0 x), ∑ M ∈ taoEPrime x E, mainTerm n t M := by
            simp_rw [← Finset.mul_sum]
    rw [hMsum_eq] at habs_le
    have hMsum_nn : 0 ≤ (∑ n ∈ taoIy x y, S_n n) / W := by
      apply div_nonneg _ (le_of_lt hW_pos)
      exact Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun t _ =>
        mul_nonneg (geomTupleWeight_nonneg t) (taoCn_nonneg x E n _)))
    have hx_nn : 0 ≤ x ^ (-(1 / 2 : ℝ)) := by positivity
    have hbound : 6 * x ^ (-(1 / 2 : ℝ)) * ((∑ n ∈ taoIy x y, S_n n) / W) ≤
        162 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
      nlinarith only [hMsum_le27, hMsum_nn, hx_half_le_L, hx_nn]
    exact le_trans habs_le hbound
  -- Step 2: Replace each `S_n n` by `taoZ x E` via `tao_zeno_of_prop114`
  have hstep2 :
      |(∑ n ∈ taoIy x y, S_n n) / W - (((taoIy x y).card : ℝ) / W) * taoZ x E| ≤
        9 * C_z * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    have hrew :
        (∑ n ∈ taoIy x y, S_n n) / W - (((taoIy x y).card : ℝ) / W) * taoZ x E =
          (∑ n ∈ taoIy x y, (S_n n - taoZ x E)) / W := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div, div_mul_eq_mul_div]
    rw [hrew, abs_div, abs_of_pos hW_pos]
    have hsum_abs :
        |∑ n ∈ taoIy x y, (S_n n - taoZ x E)| ≤
          ((taoIy x y).card : ℝ) * (C_z * (Real.log x) ^ (-(1 / 5 : ℝ))) := by
      calc
        |∑ n ∈ taoIy x y, (S_n n - taoZ x E)|
            ≤ ∑ n ∈ taoIy x y, |S_n n - taoZ x E| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ taoIy x y, (C_z * (Real.log x) ^ (-(1 / 5 : ℝ))) :=
              Finset.sum_le_sum (fun n hn => hzeno x y hx hy_lo hy_hi n hn E)
        _ = ((taoIy x y).card : ℝ) * (C_z * (Real.log x) ^ (-(1 / 5 : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hdiv := div_le_div_of_nonneg_right hsum_abs (le_of_lt hW_pos)
    rw [mul_div_right_comm] at hdiv
    have hmul : (((taoIy x y).card : ℝ) / W) * (C_z * (Real.log x) ^ (-(1 / 5 : ℝ))) ≤
        9 * (C_z * (Real.log x) ^ (-(1 / 5 : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard_div_le9 (by positivity)
    linarith only [hdiv, hmul]
  -- Step 3: Replace `card(taoIy x y) / W` by `2 / log(4/3)` using `hcard_ratio` and `0 ≤ taoZ x E ≤ 3`
  have hstep3 :
      |(((taoIy x y).card : ℝ) / W) * taoZ x E - (2 / Real.log (4 / 3 : ℝ)) * taoZ x E| ≤
        18000 * (Real.log x) ^ (-(1 / 5 : ℝ)) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (taoZ_nonneg x E)]
    have hZ3 := taoZ_le_three (E := E) hx
    have hZ_nn := taoZ_nonneg x E
    have hdiff_nn : 0 ≤ |((taoIy x y).card : ℝ) / W - 2 / Real.log (4 / 3 : ℝ)| := abs_nonneg _
    nlinarith only [hcard_ratio, hZ3, hZ_nn, hdiff_nn]
  -- Combine Steps 1 + 2 + 3 by triangle inequality
  set T_sum : ℝ :=
    ∑ n ∈ taoIy x y,
      ∑ t ∈ taoGoodTuples x (n - taoM0 x),
        ∑ M ∈ taoEPrime x E,
          logOddProb y (y ^ taoAlpha)
            (fun N =>
              2 ^ (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)).sum * M =
                3 ^ (n - taoM0 x) * N +
                  syrAffineConst (List.ofFn (fun i : Fin (n - taoM0 x) => (t i).val + 1)))
  have htri1 := abs_sub_le T_sum ((∑ n ∈ taoIy x y, S_n n) / W) ((2 / Real.log (4 / 3 : ℝ)) * taoZ x E)
  have htri2 := abs_sub_le ((∑ n ∈ taoIy x y, S_n n) / W)
    ((((taoIy x y).card : ℝ) / W) * taoZ x E) ((2 / Real.log (4 / 3 : ℝ)) * taoZ x E)
  linarith only [htri1, htri2, hstep1, hstep2, hstep3]

end Prop114Replacement

end
