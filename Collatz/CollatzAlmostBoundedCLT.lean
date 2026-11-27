module

public import Collatz.CollatzCLT
public import Collatz.LagariasWeissLaw
public import Collatz.Core

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-`ε`-Gap Lagarias–Weiss CLT for Almost-Bounded Collatz Orbits (Theorem 7.3 & Corollary 7.4)

This final capstone module of the Collatz Gaussian CLT pipeline eliminates the fixed `ε > 0`
barrier of `Collatz.CollatzCLT` (`n^ε` stopping times) and establishes the unconditional
**Zero-`ε`-Gap Lagarias–Weiss (1992) Central Limit Theorem** for every diverging threshold
`f : ℕ → ℝ` satisfying `f(n) → ∞` and `log(f n) = o(√(log n))`:

1. **Section 1 — Deterministic Orbit Bridges & Uniform `mod 3^{m₀}` Phase-3 Timed Descent**:
   - Exact deterministic orbit inequalities `compIter_syr_bridge` and `collatzIter_syr_bridge`
     linking compressed/standard Collatz stopping times directly to Syracuse hits.
   - Uniform `mod 3^{m₀}` Phase-3 timed-descent tail (`probDyadicOddMod3_phase3_timed_descent_tail`)
     combining `TaoShiftedMixing.sum_osc3_two_tier_decoupled`,
     `TaoShiftedMixing.syr_pushforward_dyadicOddMod3_two_sided`, and
     `LagariasWeissLaw.tao_timed_cutoff_quant_natDensity`.
2. **Section 2 — Universal Early-Drop Exclusion & Sublinear-Overshoot Timed Descent**:
   - `probDyadicOddMod3_no_early_drop`: uniform union bound ruling out early drops to any target
     `B` below the deterministic drift margin via `tv_base_dyadicOddMod3` and
     `dynamic_pushforward_transfer_general`.
   - `probDyadicOddMod3_sublinear_timed_descent`: uniform `≥ 1 - η` joint hitting bound to `≤ N₀`
     within `μ log M + (log M)^(3/4)` steps simultaneously for Syracuse, compressed, and standard
     Collatz across ALL `dyadicOddMod3 Y m' Z'`.
3. **Section 3 — Dyadic Zero-`ε`-Gap CLT (`dyadicOddMod3 X 0 0`)**:
   - Two-phase macro-to-micro pushforward (`L_1 = (log X)^(3/5)`) delivering matching lower and
     upper `gaussianCDF t` limits for Syracuse, compressed, and standard Collatz.
4. **Section 4 — Theorem 7.3 (Unconditional Almost-Bounded Lagarias–Weiss CLT)**:
   - `lagarias_weiss_almost_bounded_syracuse_clt` (`probOddIcc X`).
   - `lagarias_weiss_almost_bounded_compressed_clt_odd_Icc` (`probOddIcc X`) and
     `lagarias_weiss_almost_bounded_compressed_clt` (ALL positive integers `[1, X]`, `probIcc X`).
   - `lagarias_weiss_almost_bounded_standard_clt_odd_Icc` (`probOddIcc X`) and
     `lagarias_weiss_almost_bounded_standard_clt` (ALL positive integers `[1, X]`, `probIcc X`).
5. **Section 5 — Corollary 7.4 (Conditional Full `ε = 0` Total Stopping-Time CLT)**:
   - `collatz_conjecture_implies_total_stopping_time_clt`: assuming `CollatzConjecture`, the exact
     total stopping time to `1` obeys the full `ε = 0` Lagarias–Weiss Gaussian CLT across ALL
     positive integers `[1, X]` (together with compressed and odd Syracuse counterparts).

Everything uses pure finite `Finset` sums on `ℕ`, `ℝ`, and `ZMod (3^m)` with zero measure-theoretic
machinery, zero infinite series, and strictly standard Lean foundations (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open scoped Classical

/-!
## 1. Elementary Helpers, Deterministic Orbit Bridges, and Phase-3 Timed Descent
-/

section Phase3TimedDescent

private theorem log_four_thirds_pos_ab : 0 < Real.log (4 / 3 : ℝ) :=
  Real.log_pos (by norm_num)

private theorem log_four_thirds_gt_quarter_ab : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := by
  have h1 : Real.exp (1 / 4 : ℝ) < (4 / 3 : ℝ) := by
    have hpow : Real.exp 1 < (4 / 3 : ℝ) ^ (4 : ℕ) := by
      have := Real.exp_one_lt_d9; norm_num; linarith
    have hlt : (Real.exp (1 / 4 : ℝ)) ^ (4 : ℕ) < (4 / 3 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]; norm_num; norm_num at hpow; exact hpow
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hge 4
    linarith
  have h2 := Real.log_lt_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

private theorem log_four_thirds_lt_one_ab : Real.log (4 / 3 : ℝ) < 1 := by
  have h1 : (4 / 3 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 := Real.log_lt_log (by norm_num) h1
  rwa [Real.log_exp] at h2

private theorem log_two_pos_ab : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem log_two_lt_one_ab : Real.log 2 < 1 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 := Real.log_lt_log (by norm_num) h1
  rwa [Real.log_exp] at h2

private theorem log_two_gt_half_ab : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by linarith [Real.exp_one_lt_d9]
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h2; linarith

private theorem log_four_thirds_eq_ab : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num),
    show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]

private theorem tvBeta_bounds_ab : (1 / 5 : ℝ) < tvBeta ∧ tvBeta < 2 / 5 := by
  unfold tvBeta
  constructor
  · rw [lt_div_iff₀ log_two_pos_ab]; linarith only [log_two_lt_one_ab]
  · rw [div_lt_iff₀ log_two_pos_ab]; linarith only [log_two_gt_half_ab]

private theorem three_pow_le_rpow_tenth_ab {X m₀ : ℕ} (hlogX : 400 ≤ Real.log (X : ℝ))
    (hm₀ : m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊) :
    ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 10 : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by
    rcases Nat.eq_zero_or_pos X with rfl | hp
    · simp at hlogX; linarith
    · exact hp)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.rpow_def_of_pos hX_pos]
  apply Real.exp_le_exp.mpr
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    have h1 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h1; rwa [Real.log_exp] at this
  have hm₀_le : (m₀ : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) :=
    le_trans (Nat.cast_le.mpr hm₀) (Nat.floor_le (Real.sqrt_nonneg _))
  have hrt_le : 20 * Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
    have h1 : (20 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
      have := Real.sqrt_le_sqrt hlogX
      rwa [show (400 : ℝ) = 20 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at this
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log (X : ℝ)))
    rwa [Real.mul_self_sqrt (le_of_lt hlogX_pos)] at h2
  have h3 := mul_le_mul hlog3_le2 hm₀_le (Nat.cast_nonneg m₀) (by norm_num)
  linarith only [h3, hrt_le]

private theorem probDyadicOddMod3_const_prop_ab {X m₀ : ℕ} (hlogX : 400 ≤ Real.log (X : ℝ))
    (hm₀ : m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊) (Z₀ : ZMod (3 ^ m₀)) (P : Prop) :
    probDyadicOddMod3 X m₀ Z₀ (fun _ => P) = if P then 1 else 0 := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by
    rcases Nat.eq_zero_or_pos X with rfl | hp
    · simp at hlogX; linarith
    · exact hp)
  have h3 := three_pow_le_rpow_tenth_ab hlogX hm₀
  have h8 : (8 : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) := by
    rw [Real.rpow_def_of_pos hX_pos]
    have h1 : (8 : ℝ) ≤ Real.exp 360 := by have := Real.add_one_le_exp (360 : ℝ); linarith
    exact le_trans h1 (Real.exp_le_exp.mpr (by linarith only [hlogX]))
  have hX8 : 8 * 3 ^ m₀ ≤ X := by
    have hR : (8 : ℝ) * ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) := by
      calc (8 : ℝ) * ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) :=
            mul_le_mul h8 h3 (by positivity) (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hcast : ((8 * 3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) := by push_cast at hR ⊢; linarith only [hR]
    exact_mod_cast hcast
  have hpos := card_dyadicOddMod3_pos hX8 Z₀
  unfold probDyadicOddMod3
  split_ifs with hP
  · simp only [hP, Finset.filter_true]
    exact div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))
  · simp only [hP, Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]

private theorem syrSumProb_sum_le_one_ab (n L : ℕ) :
    ∑ S ∈ Finset.range L, syrSumProb n S ≤ 1 := by
  have h1 : ∑ S ∈ Finset.range L, syrSumProb n S = syrSumLawTrunc n (fun _ => True) L := by
    unfold syrSumLawTrunc; simp
  rw [h1]
  exact le_trans (syrSumLawTrunc_le_syrSumLaw n (fun _ => True) L) (syrSumLaw_le_one n _)

private theorem syrSumLaw_two_sided_chernoff_ab {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    syrSumLaw n (fun S => lam < |(S : ℝ) - 2 * (n : ℝ)|) ≤
      2 * Real.exp (-(lam ^ 2 / (12 * (n : ℝ)))) + 2 * Real.exp (-(lam / 6)) := by
  have hcompl : syrSumLaw n (fun S => lam < |(S : ℝ) - 2 * (n : ℝ)|) =
      1 - syrSumLaw n (fun S => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam) := by
    have h1 := syrSumLaw_add_compl n (fun S => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam)
    have h2 : syrSumLaw n (fun S => ¬ |(S : ℝ) - 2 * (n : ℝ)| ≤ lam) =
        syrSumLaw n (fun S => lam < |(S : ℝ) - 2 * (n : ℝ)|) := by
      apply syrSumLaw_congr; intro S; exact not_le
    linarith only [h1, h2]
  set M0 : ℕ := ⌊2 * (n : ℝ) + lam⌋₊ + 1
  have hM0_gt : 2 * (n : ℝ) + lam < (M0 : ℝ) := by
    have := Nat.lt_floor_add_one (2 * (n : ℝ) + lam); dsimp only [M0]; push_cast; exact this
  have hch := syrSumProb_two_sided_chernoff (M := M0) hn hlam hM0_gt
  have htr : ∑ S ∈ (Finset.range M0).filter (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam), syrSumProb n S ≤
      syrSumLaw n (fun S => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam) :=
    syrSumLawTrunc_le_syrSumLaw n (fun S => |(S : ℝ) - 2 * (n : ℝ)| ≤ lam) M0
  linarith only [hcompl, hch, htr]

private theorem syracuseCollatzSteps_eq_add_sum_ab (k n : ℕ) :
    syracuseCollatzSteps k n = k + (syracuseVals k n).sum := by
  induction k generalizing n with
  | zero => simp [syracuseCollatzSteps, syracuseVals]
  | succ k ih =>
    simp only [syracuseCollatzSteps, syracuseVals, List.sum_cons, ih (syracuseStep n)]
    omega

private theorem syracuseCollatzSteps_add_ab (a b n : ℕ) :
    syracuseCollatzSteps (a + b) n =
      syracuseCollatzSteps b n + syracuseCollatzSteps a (syracuseIter b n) := by
  rw [syracuseCollatzSteps_eq_add_sum_ab, syracuseCollatzSteps_eq_add_sum_ab,
    syracuseCollatzSteps_eq_add_sum_ab, Nat.add_comm a b, syracuseVals_sum_add]
  omega

private theorem syracuseStep_le_two_mul {m : ℕ} (hm : 1 ≤ m) (hodd : m % 2 = 1) :
    syracuseStep m ≤ 2 * m := by
  have hmul := syracuseVal_mul_syracuseStep m
  have hval : 1 ≤ syracuseVal m := syracuseVal_pos hodd
  have h2pow : 2 ≤ 2 ^ syracuseVal m := by
    have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) hval
    simpa using this
  nlinarith

private theorem syracuseIter_le_two_pow_mul {m : ℕ} (hm : 1 ≤ m) (hodd : m % 2 = 1) (k : ℕ) :
    syracuseIter k m ≤ 2 ^ k * m := by
  induction k with
  | zero => simp [syracuseIter_zero]
  | succ k ih =>
    rw [syracuseIter_succ', pow_succ', mul_assoc]
    have hodd_k : syracuseIter k m % 2 = 1 := syracuseIter_mod_two hodd k
    have hpos_k : 1 ≤ syracuseIter k m := syracuseIter_pos (by omega) k
    exact le_trans (syracuseStep_le_two_mul hpos_k hodd_k) (Nat.mul_le_mul_left 2 ih)

/-- Exact deterministic bridge from `compIter` to `syracuseIter`:
for every odd `N` and every step `r : ℕ`, there exists `j : ℕ` with `syracuseIter j N ≤ compIter r N`
and `(3 : ℝ)^j * N ≤ (2 : ℝ)^r * (compIter r N)`. -/
private theorem compIter_syr_bridge {N : ℕ} (hodd : N % 2 = 1) (r : ℕ) :
    ∃ j : ℕ, syracuseIter j N ≤ compIter r N ∧
      (3 : ℝ) ^ j * (N : ℝ) ≤ (2 : ℝ) ^ r * (compIter r N : ℝ) := by
  suffices hinv : ∃ j a : ℕ, compIter r N = 2 ^ a * syracuseIter j N ∧
      3 ^ j * N ≤ 2 ^ r * compIter r N by
    rcases hinv with ⟨j, a, hfac, hineq⟩
    refine ⟨j, ?_, by exact_mod_cast hineq⟩
    have h2pos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    nlinarith
  induction r with
  | zero => exact ⟨0, 0, by simp [compIter_zero, syracuseIter_zero], by simp [compIter_zero]⟩
  | succ r ih =>
    rcases ih with ⟨j, a, hfac, hineq⟩
    rw [compIter_succ']
    cases a with
    | zero =>
      simp only [pow_zero, one_mul] at hfac
      have hodd_r : compIter r N % 2 = 1 := by rw [hfac]; exact syracuseIter_mod_two hodd j
      rw [compStep_odd hodd_r, hfac]
      have hmul := syracuseVal_mul_syracuseStep (syracuseIter j N)
      have hval_pos : 1 ≤ syracuseVal (syracuseIter j N) :=
        syracuseVal_pos (syracuseIter_mod_two hodd j)
      have hdiv_eq : (3 * syracuseIter j N + 1) / 2 =
          2 ^ (syracuseVal (syracuseIter j N) - 1) * syracuseIter (j + 1) N := by
        rw [syracuseIter_succ', ← hmul]
        have hpow : 2 ^ syracuseVal (syracuseIter j N) =
            2 * 2 ^ (syracuseVal (syracuseIter j N) - 1) := by
          conv_lhs => rw [show syracuseVal (syracuseIter j N) =
            (syracuseVal (syracuseIter j N) - 1) + 1 by omega]
          rw [pow_succ']
        rw [hpow, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
      refine ⟨j + 1, syracuseVal (syracuseIter j N) - 1, hdiv_eq, ?_⟩
      have h2div : 3 * syracuseIter j N ≤ 2 * ((3 * syracuseIter j N + 1) / 2) := by
        have : (3 * syracuseIter j N + 1) % 2 = 0 := by
          have := syracuseIter_mod_two hodd j; omega
        omega
      calc 3 ^ (j + 1) * N = 3 * (3 ^ j * N) := by ring
        _ ≤ 3 * (2 ^ r * syracuseIter j N) := by rw [← hfac]; exact Nat.mul_le_mul_left 3 hineq
        _ = 2 ^ r * (3 * syracuseIter j N) := by ring
        _ ≤ 2 ^ r * (2 * ((3 * syracuseIter j N + 1) / 2)) := Nat.mul_le_mul_left _ h2div
        _ = 2 ^ (r + 1) * ((3 * syracuseIter j N + 1) / 2) := by rw [pow_succ]; ring
    | succ a =>
      have hev : compIter r N % 2 = 0 := by rw [hfac, pow_succ', mul_assoc]; omega
      rw [compStep_even hev, hfac, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
      refine ⟨j, a, rfl, ?_⟩
      calc 3 ^ j * N ≤ 2 ^ r * compIter r N := hineq
        _ = 2 ^ (r + 1) * (2 ^ a * syracuseIter j N) := by rw [hfac, pow_succ', pow_succ]; ring

/-- Exact deterministic bridge from `collatzIter` to `syracuseIter`:
for every odd `N` and every step `r : ℕ`, there exists `j : ℕ` with `syracuseIter j N ≤ collatzIter r N`
and `(6 : ℝ)^j * N ≤ (2 : ℝ)^r * (collatzIter r N)`. -/
private theorem collatzIter_syr_bridge {N : ℕ} (hodd : N % 2 = 1) (r : ℕ) :
    ∃ j : ℕ, syracuseIter j N ≤ collatzIter r N ∧
      (6 : ℝ) ^ j * (N : ℝ) ≤ (2 : ℝ) ^ r * (collatzIter r N : ℝ) := by
  suffices hinv : ∃ j a : ℕ, collatzIter r N = 2 ^ a * syracuseIter j N ∧
      6 ^ j * N ≤ 2 ^ r * collatzIter r N by
    rcases hinv with ⟨j, a, hfac, hineq⟩
    refine ⟨j, ?_, by exact_mod_cast hineq⟩
    have h2pos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    nlinarith
  induction r with
  | zero => exact ⟨0, 0, by simp [collatzIter_zero, syracuseIter_zero], by simp [collatzIter_zero]⟩
  | succ r ih =>
    rcases ih with ⟨j, a, hfac, hineq⟩
    rw [collatzIter_succ']
    cases a with
    | zero =>
      simp only [pow_zero, one_mul] at hfac
      have hodd_r : collatzIter r N % 2 = 1 := by rw [hfac]; exact syracuseIter_mod_two hodd j
      rw [collatzStep_odd hodd_r, hfac]
      refine ⟨j + 1, syracuseVal (syracuseIter j N), ?_, ?_⟩
      · rw [syracuseIter_succ', syracuseVal_mul_syracuseStep]
      · calc 6 ^ (j + 1) * N = 2 * 3 * (6 ^ j * N) := by ring
          _ ≤ 2 * 3 * (2 ^ r * syracuseIter j N) := by
              rw [← hfac]; exact Nat.mul_le_mul_left 6 hineq
          _ ≤ 2 ^ (r + 1) * (3 * syracuseIter j N + 1) := by
              rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n := r)]
    | succ a =>
      have hev : collatzIter r N % 2 = 0 := by rw [hfac, pow_succ', mul_assoc]; omega
      rw [collatzStep_even hev, hfac, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
      refine ⟨j, a, rfl, ?_⟩
      calc 6 ^ j * N ≤ 2 ^ r * collatzIter r N := hineq
        _ = 2 ^ (r + 1) * (2 ^ a * syracuseIter j N) := by rw [hfac, pow_succ', pow_succ]; ring

private theorem probDyadicOddMod3_le_mul_natRatio {W m₁ : ℕ} (hW : 8 * 3 ^ m₁ ≤ W)
    (Z₁ : ZMod (3 ^ m₁)) (E : ℕ → Prop) :
    probDyadicOddMod3 W m₁ Z₁ E ≤ 8 * ((3 ^ m₁ : ℕ) : ℝ) * natRatio E W := by
  unfold probDyadicOddMod3 natRatio
  have hW_pos_nat : 1 ≤ W := by
    have : 1 ≤ 3 ^ m₁ := Nat.one_le_pow m₁ 3 (by decide)
    omega
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW_pos_nat
  have h3_pos : (0 : ℝ) < ((3 ^ m₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
  have hcard_lo : (W : ℝ) / (8 * ((3 ^ m₁ : ℕ) : ℝ)) ≤ ((dyadicOddMod3 W m₁ Z₁).card : ℝ) := by
    have happ := (abs_le.mp (card_dyadicOddMod3_approx W m₁ Z₁)).1
    have h8 : (1 : ℝ) ≤ (W : ℝ) / (8 * ((3 ^ m₁ : ℕ) : ℝ)) := by
      rw [one_le_div (by positivity)]
      exact_mod_cast hW
    linarith only [happ, h8,
      show (W : ℝ) / (4 * ((3 ^ m₁ : ℕ) : ℝ)) = 2 * ((W : ℝ) / (8 * ((3 ^ m₁ : ℕ) : ℝ))) by ring]
  have hsub : (dyadicOddMod3 W m₁ Z₁).filter E ⊆ (Finset.Icc 1 W).filter E := by
    intro N hN
    simp only [Finset.mem_filter, dyadicOddMod3, Finset.mem_Ioc, Finset.mem_Icc] at hN ⊢
    exact ⟨⟨by omega, hN.1.1.2⟩, hN.2⟩
  have hnum_le : (((dyadicOddMod3 W m₁ Z₁).filter E).card : ℝ) ≤
      (((Finset.Icc 1 W).filter E).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
  calc (((dyadicOddMod3 W m₁ Z₁).filter E).card : ℝ) / ((dyadicOddMod3 W m₁ Z₁).card : ℝ)
      ≤ (((Finset.Icc 1 W).filter E).card : ℝ) / ((W : ℝ) / (8 * ((3 ^ m₁ : ℕ) : ℝ))) :=
        div_le_div₀ (Nat.cast_nonneg _) hnum_le (by positivity) hcard_lo
    _ = 8 * ((3 ^ m₁ : ℕ) : ℝ) * ((((Finset.Icc 1 W).filter E).card : ℝ) / (W : ℝ)) := by
        field_simp [ne_of_gt hW_pos, ne_of_gt h3_pos]

private theorem eventually_natRatio_lt_of_upperNatDensity_le {E : ℕ → Prop} {δ δ' : ℝ}
    (hle : upperNatDensity E ≤ δ) (hlt : δ < δ') :
    ∃ W₀ : ℕ, ∀ W : ℕ, W₀ ≤ W → natRatio E W < δ' := by
  have hbd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (natRatio E) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun n => natRatio_nonneg E n)
  have hbd' : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (natRatio E) :=
    ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall (fun n => natRatio_le_one E n))⟩
  have hev := Filter.eventually_lt_of_limsup_lt (lt_of_le_of_lt hle hlt) hbd'
  exact Filter.eventually_atTop.mp hev

private theorem probDyadicOddMod3_le_add_ab {X m₀ : ℕ} {Z₀ : ZMod (3 ^ m₀)} {P Q R : ℕ → Prop}
    (h : ∀ N ∈ dyadicOddMod3 X m₀ Z₀, P N → Q N ∨ R N) :
    probDyadicOddMod3 X m₀ Z₀ P ≤
      probDyadicOddMod3 X m₀ Z₀ Q + probDyadicOddMod3 X m₀ Z₀ R := by
  unfold probDyadicOddMod3; rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add]; apply Nat.cast_le.mpr
  have hsub : (dyadicOddMod3 X m₀ Z₀).filter P ⊆
      (dyadicOddMod3 X m₀ Z₀).filter Q ∪ (dyadicOddMod3 X m₀ Z₀).filter R := by
    intro N hN; simp only [Finset.mem_union, Finset.mem_filter] at hN ⊢
    rcases h N hN.1 hN.2 with hQ | hR
    · exact Or.inl ⟨hN.1, hQ⟩
    · exact Or.inr ⟨hN.1, hR⟩
  convert le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem probDyadicOddMod3_exists_le_sum_ab {X m₀ : ℕ} {Z₀ : ZMod (3 ^ m₀)}
    {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop) :
    probDyadicOddMod3 X m₀ Z₀ (fun N => ∃ j ∈ s, P j N) ≤
      ∑ j ∈ s, probDyadicOddMod3 X m₀ Z₀ (P j) := by
  unfold probDyadicOddMod3; rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]; apply Nat.cast_le.mpr
  have hsub : (dyadicOddMod3 X m₀ Z₀).filter (fun N => ∃ j ∈ s, P j N) ⊆
      s.biUnion (fun j => (dyadicOddMod3 X m₀ Z₀).filter (P j)) := by
    intro N hN; simp only [Finset.mem_filter, Finset.mem_biUnion] at hN ⊢
    rcases hN.2 with ⟨j, hj, hP⟩; exact ⟨j, hj, hN.1, hP⟩
  convert le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le

/-- **Uniform `mod 3^{m₀}` Phase-3 Timed-Descent Tail (`probDyadicOddMod3_phase3_timed_descent_tail`)**:
For EVERY `η > 0`, there exist `N₀ ≥ 3` and `L_3 ≥ 400` such that for ALL `Y m₀ : ℕ` with
`L_3 ≤ Real.log (Y : ℝ)` and `m₀ ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊`, and ALL `Z₀ : ZMod (3 ^ m₀)`:
`probDyadicOddMod3 Y m₀ Z₀ (fun M => ¬ JointTimedDescent N₀ 10 26 M) ≤ η`. -/
private theorem probDyadicOddMod3_phase3_timed_descent_tail {η : ℝ} (hη : 0 < η) :
    ∃ (N₀ : ℕ) (L_3 : ℝ), 3 ≤ N₀ ∧ 400 ≤ L_3 ∧
      ∀ {Y m₀ : ℕ}, L_3 ≤ Real.log (Y : ℝ) →
        m₀ ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ →
        ∀ Z₀ : ZMod (3 ^ m₀),
          probDyadicOddMod3 Y m₀ Z₀ (fun M => ¬ JointTimedDescent N₀ 10 26 M) ≤ η := by
  obtain ⟨C_osc, hCosc_pos, hosc⟩ := sum_osc3_two_tier_decoupled 1
  -- Pick fixed `m₁ ≥ 1` so `2 * C_osc / m₁ ≤ η / 8`.
  set m₁ : ℕ := max 1 (⌈16 * C_osc / η⌉₊ + 1)
  have hm₁_ge1 : 1 ≤ m₁ := le_max_left _ _
  have hm₁_osc : 2 * C_osc * (m₁ : ℝ) ^ (-(1 : ℝ)) ≤ η / 8 := by
    have h1 : 16 * C_osc / η ≤ (m₁ : ℝ) := by
      have hc := Nat.le_ceil (16 * C_osc / η)
      have hle : (⌈16 * C_osc / η⌉₊ : ℝ) + 1 ≤ (m₁ : ℝ) := by
        exact_mod_cast le_max_right 1 (⌈16 * C_osc / η⌉₊ + 1)
      linarith only [hc, hle]
    have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm₁_ge1
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hm₁_pos]
    have := (div_le_iff₀ hη).mp h1
    linarith only [this]
  -- Pick fixed `N₀ ≥ 3` via `tao_timed_cutoff_quant_natDensity` (`η_lw = 1/20`, `δ = 1`).
  obtain ⟨K_nd, hKnd_pos, hnd⟩ := tao_timed_cutoff_quant_natDensity (η := 1 / 20) (by norm_num)
  obtain ⟨N_star, hNstar_3, hNstar_bd⟩ := hnd 1 one_pos
  set δ_target : ℝ := η / (64 * ((3 ^ m₁ : ℕ) : ℝ))
  have hδ_pos : 0 < δ_target := by
    have : (0 : ℝ) < ((3 ^ m₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by positivity))
    positivity
  set N₀ : ℕ := max N_star (⌈Real.exp ((2 * K_nd / δ_target) ^ (20 : ℕ))⌉₊ + 1)
  have hN₀_ge : N_star ≤ N₀ := le_max_left _ _
  have hN₀_3 : 3 ≤ N₀ := le_trans hNstar_3 hN₀_ge
  set C₀ : ℝ := 1 / Real.log (4 / 3 : ℝ) + 1 / 2
  set C₁ : ℝ := 3 / Real.log (4 / 3 : ℝ) + 1 / 2
  set B_out : ℕ → Prop := fun M => Odd M ∧ ¬ JointTimedDescent N₀ C₀ C₁ M
  have hup_B : upperNatDensity B_out ≤ δ_target / 2 := by
    have h1 := hNstar_bd N₀ hN₀_ge
    have hlogN₀_ge : (2 * K_nd / δ_target) ^ (20 : ℕ) ≤ Real.log (N₀ : ℝ) := by
      have h2 : Real.exp ((2 * K_nd / δ_target) ^ (20 : ℕ)) ≤ (N₀ : ℝ) := by
        have hc := Nat.le_ceil (Real.exp ((2 * K_nd / δ_target) ^ (20 : ℕ)))
        have hle : (⌈Real.exp ((2 * K_nd / δ_target) ^ (20 : ℕ))⌉₊ : ℝ) + 1 ≤ (N₀ : ℝ) := by
          exact_mod_cast le_max_right N_star _
        linarith only [hc, hle]
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at h3
    have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N₀ by omega))
    have hrpow_le : (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + 1 / 20) ≤ δ_target / (2 * K_nd) := by
      rw [show -(1 / 10 : ℝ) + 1 / 20 = -(1 / 20 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hlogN₀_pos),
        inv_eq_one_div, div_le_iff₀ (Real.rpow_pos_of_pos hlogN₀_pos _)]
      have hbase : 2 * K_nd / δ_target ≤ (Real.log (N₀ : ℝ)) ^ (1 / 20 : ℝ) := by
        have h2 := Real.rpow_le_rpow (by positivity) hlogN₀_ge (by norm_num : (0 : ℝ) ≤ 1 / 20)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
        norm_num at h2; exact h2
      have h3 := mul_le_mul_of_nonneg_left hbase (show 0 ≤ δ_target / (2 * K_nd) by positivity)
      have hrew : δ_target / (2 * K_nd) * (2 * K_nd / δ_target) = 1 := by
        field_simp [ne_of_gt hKnd_pos, ne_of_gt hδ_pos]
      linarith only [h3, hrew]
    have hmul := mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hKnd_pos)
    have hrew : K_nd * (δ_target / (2 * K_nd)) = δ_target / 2 := by field_simp [ne_of_gt hKnd_pos]
    exact le_trans h1 (by linarith only [hmul, hrew])
  obtain ⟨W₀, hW₀⟩ := eventually_natRatio_lt_of_upperNatDensity_le hup_B (δ' := δ_target) (by linarith only [hδ_pos])
  set W_req : ℕ := max (max W₀ (8 * 3 ^ m₁)) 16
  -- Choose `L_3` large enough so all 4 error terms are `≤ η / 4` each.
  set L_3 : ℝ := max (max 1000 (2 * Real.log (W_req : ℝ) + 20))
    (max (50 * (m₁ : ℝ) + 50)
      (max (1000 * C_osc / η + 100)
        (max (100 * Real.log (1000 / η + 2) + 600) (600 * Real.log (16 / η + 2) + 1200))))
  refine ⟨N₀, L_3, hN₀_3, le_trans (by norm_num : (400 : ℝ) ≤ 1000)
    (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro Y m₀ hlogY_ge hm₀ Z₀
  have hlogY_1000 : 1000 ≤ Real.log (Y : ℝ) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogY_ge)
  have hlogY_400 : 400 ≤ Real.log (Y : ℝ) := by linarith only [hlogY_1000]
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith only [hlogY_1000]
  have hY_ge4 : 4 ≤ Y := by
    by_contra hlt; push Not at hlt
    have h1 : Real.log (Y : ℝ) ≤ Real.log 4 := by
      rcases eq_or_lt_of_le (Nat.zero_le Y) with rfl | hp
      · simp; positivity
      · exact Real.log_le_log (Nat.cast_pos.mpr hp) (by exact_mod_cast (show Y ≤ 4 by omega))
    have h2 : Real.log 4 < 4 := by
      have := Real.log_lt_log (by norm_num : (0 : ℝ) < 4) (show (4 : ℝ) < Real.exp 4 by
        have := Real.add_one_le_exp (4 : ℝ); linarith)
      rwa [Real.log_exp] at this
    linarith only [h1, h2, hlogY_1000]
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  set n₀ : ℕ := ⌊(1 / 50 : ℝ) * Real.log (Y : ℝ)⌋₊
  have hn₀_lo : (1 / 50 : ℝ) * Real.log (Y : ℝ) - 1 ≤ (n₀ : ℝ) := by
    have := Nat.lt_floor_add_one ((1 / 50 : ℝ) * Real.log (Y : ℝ))
    dsimp only [n₀]; linarith only [this]
  have hn₀_hi : (n₀ : ℝ) ≤ (1 / 50 : ℝ) * Real.log (Y : ℝ) :=
    Nat.floor_le (by positivity)
  have hn₀_ge10 : (10 : ℝ) ≤ (n₀ : ℝ) := by linarith only [hn₀_lo, hlogY_1000]
  have hn₀_ge_m1 : m₁ ≤ n₀ := by
    have h1 : 50 * (m₁ : ℝ) + 50 ≤ Real.log (Y : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlogY_ge)
    have hR : (m₁ : ℝ) ≤ (n₀ : ℝ) := by linarith only [hn₀_lo, h1]
    exact_mod_cast hR
  have hm₀_sq : m₀ ^ 2 ≤ 100 * n₀ := by
    have hm₀_R : (m₀ : ℝ) ≤ Real.sqrt (Real.log (Y : ℝ)) :=
      le_trans (Nat.cast_le.mpr hm₀) (Nat.floor_le (Real.sqrt_nonneg _))
    have hsq : (m₀ : ℝ) ^ 2 ≤ Real.log (Y : ℝ) := by
      have h := pow_le_pow_left₀ (Nat.cast_nonneg m₀) hm₀_R 2
      rwa [Real.sq_sqrt (le_of_lt hlogY_pos)] at h
    have hR : ((m₀ ^ 2 : ℕ) : ℝ) ≤ ((100 * n₀ : ℕ) : ℝ) := by
      push_cast; linarith only [hsq, hn₀_lo, hlogY_1000]
    exact_mod_cast hR
  -- Pointwise implication: if `S_{n₀} M ≤ 3 n₀` and `JointTimedDescent N₀ C₀ C₁ (S^{n₀} M)`,
  -- then `JointTimedDescent N₀ 10 26 M`!
  have hpw_desc : ∀ M ∈ dyadicOddMod3 Y m₀ Z₀,
      ¬ JointTimedDescent N₀ 10 26 M →
      3 * n₀ < (syracuseVals n₀ M).sum ∨
      ∃ S₀ ∈ Finset.range (3 * n₀ + 1),
        (syracuseVals n₀ M).sum = S₀ ∧ B_out (syracuseIter n₀ M) := by
    intro M hM hnot
    by_cases hS : 3 * n₀ < (syracuseVals n₀ M).sum
    · exact Or.inl hS
    · right
      push Not at hS
      refine ⟨(syracuseVals n₀ M).sum, Finset.mem_range.mpr (by omega), rfl, ?_⟩
      have hModd : Odd M := (Finset.mem_filter.mp hM).2.1
      have hMmod : M % 2 = 1 := Nat.odd_iff.mp hModd
      refine ⟨syracuseIter_odd hModd n₀, fun hJ => hnot ?_⟩
      rcases hJ with ⟨k, hk_N₀, hk_syr, hk_col⟩
      have hM_gt : Y / 2 < M := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hM).1).1
      have hM_le : M ≤ Y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hM).1).2
      have hM1 : 1 ≤ M := by omega
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
      have hlogM_ge : (1 / 2 : ℝ) * Real.log (Y : ℝ) ≤ Real.log (M : ℝ) := by
        have h1 : (Y : ℝ) / 3 ≤ (M : ℝ) := by
          have : Y ≤ 2 * (Y / 2) + 1 := by omega
          have hR : (Y : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (show Y ≤ 2 * M by omega)
          linarith only [hR, hY_pos]
        have h2 := Real.log_le_log (by positivity) h1
        rw [Real.log_div (ne_of_gt hY_pos) (by norm_num)] at h2
        have hlog3 : Real.log 3 < 2 := by
          have := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (show (3 : ℝ) < Real.exp 2 by
            have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
            simp [Finset.sum_range_succ, Nat.factorial] at h2; linarith)
          rwa [Real.log_exp] at this
        linarith only [h2, hlog3, hlogY_1000]
      have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hlogM_ge, hlogY_1000]
      have hmaxM : max (1 : ℝ) (M : ℝ) = (M : ℝ) := max_eq_right (by exact_mod_cast hM1)
      have hSiter_pos : 1 ≤ syracuseIter n₀ M := syracuseIter_pos (by omega) n₀
      have hmaxS : max (1 : ℝ) (syracuseIter n₀ M : ℝ) = (syracuseIter n₀ M : ℝ) :=
        max_eq_right (by exact_mod_cast hSiter_pos)
      rw [hmaxS] at hk_syr hk_col
      have hlogS_le : Real.log (syracuseIter n₀ M : ℝ) ≤ 2 * Real.log (M : ℝ) := by
        have hle := syracuseIter_le_two_pow_mul hM1 hMmod n₀
        have hR : (syracuseIter n₀ M : ℝ) ≤ (2 : ℝ) ^ n₀ * (M : ℝ) := by exact_mod_cast hle
        have h1 := Real.log_le_log (Nat.cast_pos.mpr hSiter_pos) hR
        rw [Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow] at h1
        have h2 := mul_le_mul_of_nonneg_right hn₀_hi (le_of_lt log_two_pos_ab)
        have h2' := mul_le_mul_of_nonneg_left (le_of_lt log_two_lt_one_ab) (show 0 ≤ (1 / 50 : ℝ) * Real.log (Y : ℝ) by positivity)
        linarith only [h1, h2, h2', hlogM_ge, hlogY_pos]
      have hC0_le : C₀ ≤ 9 / 2 := by
        dsimp only [C₀]
        have h1 : 1 / Real.log (4 / 3 : ℝ) ≤ 4 := by
          rw [div_le_iff₀ log_four_thirds_pos_ab]; linarith only [log_four_thirds_gt_quarter_ab]
        linarith only [h1]
      have hC1_le : C₁ ≤ 25 / 2 := by
        dsimp only [C₁]
        have h1 : 3 / Real.log (4 / 3 : ℝ) ≤ 12 := by
          rw [div_le_iff₀ log_four_thirds_pos_ab]; linarith only [log_four_thirds_gt_quarter_ab]
        linarith only [h1]
      have hn₀_le_logM : (n₀ : ℝ) ≤ (1 / 25 : ℝ) * Real.log (M : ℝ) := by
        linarith only [hn₀_hi, hlogM_ge]
      refine ⟨k + n₀, by rwa [syracuseIter_add], ?_, ?_⟩
      · rw [hmaxM, Nat.cast_add]
        have h1 := mul_le_mul_of_nonneg_left hlogS_le (show 0 ≤ C₀ by dsimp only [C₀]; have := log_four_thirds_pos_ab; positivity)
        have h2 := mul_le_mul_of_nonneg_right hC0_le (show 0 ≤ 2 * Real.log (M : ℝ) by positivity)
        linarith only [hk_syr, h1, h2, hn₀_le_logM, hlogM_pos,
          show C₀ * (2 * Real.log (M : ℝ)) = C₀ * (2 * Real.log (M : ℝ)) by rfl]
      · rw [hmaxM, syracuseCollatzSteps_add_ab, syracuseCollatzSteps_eq_add_sum_ab, Nat.cast_add, Nat.cast_add]
        have hS_R : ((syracuseVals n₀ M).sum : ℝ) ≤ 3 * (n₀ : ℝ) := by exact_mod_cast hS
        have h1 := mul_le_mul_of_nonneg_left hlogS_le (show 0 ≤ C₁ by dsimp only [C₁]; have := log_four_thirds_pos_ab; positivity)
        have h2 := mul_le_mul_of_nonneg_right hC1_le (show 0 ≤ 2 * Real.log (M : ℝ) by positivity)
        linarith only [hk_col, hS_R, h1, h2, hn₀_le_logM, hlogM_pos]
  -- Split into Event A (`3 * n₀ < S_{n₀}`) and Event B (`∃ S₀ ≤ 3 * n₀, S_{n₀} = S₀ ∧ B_out (S^{n₀} M)`).
  have hsplit := probDyadicOddMod3_le_add_ab hpw_desc
  -- Event A: `tv_base_dyadicOddMod3` + Chernoff!
  have hEventA : probDyadicOddMod3 Y m₀ Z₀ (fun M => 3 * n₀ < (syracuseVals n₀ M).sum) ≤ η / 4 := by
    have hn₀_tv : n₀ ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ := by
      apply Nat.le_floor
      have h1 : (1 / 50 : ℝ) * Real.log (Y : ℝ) ≤ (1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2 := by
        rw [le_div_iff₀ log_two_pos_ab]
        have := mul_le_mul_of_nonneg_left (le_of_lt log_two_lt_one_ab) (show 0 ≤ (1 / 50 : ℝ) * Real.log (Y : ℝ) by positivity)
        linarith only [this, hlogY_pos]
      exact le_trans hn₀_hi h1
    have htv := (abs_le.mp (tv_base_dyadicOddMod3 hlogY_400 hn₀_tv hm₀ Z₀ (fun S => 3 * n₀ < S))).2
    have hch : syrSumLaw n₀ (fun S => 3 * n₀ < S) ≤ 4 * Real.exp (-((n₀ : ℝ) / 12)) := by
      have hmono : syrSumLaw n₀ (fun S => 3 * n₀ < S) ≤
          syrSumLaw n₀ (fun S => (n₀ : ℝ) < |(S : ℝ) - 2 * (n₀ : ℝ)|) := by
        apply syrSumLaw_mono; intro S hS
        have hSR : 3 * (n₀ : ℝ) < (S : ℝ) := by exact_mod_cast hS
        linarith only [hSR, le_abs_self ((S : ℝ) - 2 * (n₀ : ℝ))]
      have hn₀_1 : 1 ≤ n₀ := by exact_mod_cast (show (1 : ℝ) ≤ (n₀ : ℝ) by linarith only [hn₀_ge10])
      have h2 := syrSumLaw_two_sided_chernoff_ab hn₀_1 (Nat.cast_nonneg n₀)
      have hrew1 : (n₀ : ℝ) ^ 2 / (12 * (n₀ : ℝ)) = (n₀ : ℝ) / 12 := by
        have : (n₀ : ℝ) ≠ 0 := by linarith only [hn₀_ge10]
        field_simp [this]
      have hexp_cmp : Real.exp (-((n₀ : ℝ) / 6)) ≤ Real.exp (-((n₀ : ℝ) / 12)) :=
        Real.exp_le_exp.mpr (by linarith only [hn₀_ge10])
      rw [hrew1] at h2; linarith only [hmono, h2, hexp_cmp]
    have hch_le : 4 * Real.exp (-((n₀ : ℝ) / 12)) ≤ η / 8 := by
      have hL_ch : 600 * Real.log (16 / η + 2) + 1200 ≤ Real.log (Y : ℝ) :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogY_ge)))
      have h1 : Real.log (32 / η) ≤ (n₀ : ℝ) / 12 := by
        have hlt2 : 32 / η ≤ 2 * (16 / η + 2) := by
          linarith only [show 2 * (16 / η + 2) = 32 / η + 4 by ring]
        have h4 := Real.log_le_log (by positivity) hlt2
        rw [Real.log_mul (by norm_num) (by positivity)] at h4
        linarith only [h4, log_two_lt_one_ab, hn₀_lo, hL_ch]
      have h2 := Real.exp_le_exp.mpr (show -((n₀ : ℝ) / 12) ≤ -Real.log (32 / η) by linarith only [h1])
      rw [Real.exp_neg (Real.log (32 / η)), Real.exp_log (by positivity), inv_div] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [h3, show (4 : ℝ) * (η / 32) = η / 8 by ring]
    have hY_le : 34 * (Y : ℝ) ^ (-(1 / 100 : ℝ)) ≤ η / 8 := by
      have hL_y : 100 * Real.log (1000 / η + 2) + 600 ≤ Real.log (Y : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogY_ge)))
      rw [Real.rpow_def_of_pos hY_pos]
      have hlog1000_nn : 0 ≤ Real.log (1000 / η + 2) := Real.log_nonneg (by linarith only [show (0 : ℝ) < 1000 / η by positivity])
      have h1 : Real.log (1000 / η + 2) ≤ Real.log (Y : ℝ) * (1 / 100 : ℝ) := by linarith only [hL_y, hlog1000_nn]
      have h2 := Real.exp_le_exp.mpr (show Real.log (Y : ℝ) * (-(1 / 100 : ℝ)) ≤ -Real.log (1000 / η + 2) by linarith only [h1])
      rw [Real.exp_neg (Real.log (1000 / η + 2)), Real.exp_log (by positivity)] at h2
      have h3 : 34 * (1000 / η + 2)⁻¹ ≤ η / 8 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have : 1000 / η * η = 1000 := div_mul_cancel₀ 1000 (ne_of_gt hη)
        nlinarith only [this, hη]
      linarith only [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 34), h3]
    linarith only [htv, hch, hch_le, hY_le]
  -- Event B: sum `syr_pushforward_dyadicOddMod3_two_sided` over `S₀ < 3 * n₀ + 1`!
  have hEventB : probDyadicOddMod3 Y m₀ Z₀ (fun M => ∃ S₀ ∈ Finset.range (3 * n₀ + 1),
      (syracuseVals n₀ M).sum = S₀ ∧ B_out (syracuseIter n₀ M)) ≤ (3 / 4 : ℝ) * η := by
    have hsum_le := probDyadicOddMod3_exists_le_sum_ab (X := Y) (m₀ := m₀) (Z₀ := Z₀)
      (Finset.range (3 * n₀ + 1)) (fun S₀ M => (syracuseVals n₀ M).sum = S₀ ∧ B_out (syracuseIter n₀ M))
    have h3m0_le : ((3 ^ m₀ : ℕ) : ℝ) ≤ (Y : ℝ) ^ (1 / 10 : ℝ) :=
      three_pow_le_rpow_tenth_ab hlogY_400 hm₀
    have hper_S : ∀ S₀ ∈ Finset.range (3 * n₀ + 1),
        probDyadicOddMod3 Y m₀ Z₀ (fun M => (syracuseVals n₀ M).sum = S₀ ∧ B_out (syracuseIter n₀ M)) ≤
          (η / 8) * syrSumProb n₀ S₀ +
          2 * osc3 m₁ (n₀ + m₀) (le_trans hm₁_ge1 (le_trans hn₀_ge_m1 (Nat.le_add_right n₀ m₀)) |> fun _ =>
              le_trans hn₀_ge_m1 (Nat.le_add_right n₀ m₀))
            (syrSumWeightLifted n₀ (n₀ + m₀) S₀) +
          48 * syrSumProb n₀ S₀ * (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by
      intro S₀ hS₀
      have hS₀_le : S₀ ≤ 3 * n₀ := by have := Finset.mem_range.mp hS₀; omega
      have h2S0_le : ((2 ^ S₀ : ℕ) : ℝ) ≤ (Y : ℝ) ^ (3 / 50 : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_def_of_pos hY_pos]
        apply Real.exp_le_exp.mpr
        have hS_R : (S₀ : ℝ) ≤ (3 / 50 : ℝ) * Real.log (Y : ℝ) := by
          have : (S₀ : ℝ) ≤ 3 * (n₀ : ℝ) := by exact_mod_cast hS₀_le
          linarith only [this, hn₀_hi]
        have hmul := mul_le_mul_of_nonneg_left hS_R (le_of_lt log_two_pos_ab)
        have h2 := mul_le_mul_of_nonneg_right (le_of_lt log_two_lt_one_ab) (show 0 ≤ (3 / 50 : ℝ) * Real.log (Y : ℝ) by positivity)
        linarith only [hmul, h2]
      have hprod_le : ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) ≤ (Y : ℝ) ^ (1 / 10 : ℝ) * (Y : ℝ) ^ (3 / 50 : ℝ) :=
          mul_le_mul h3m0_le h2S0_le (by positivity) (by positivity)
        rw [← Real.rpow_add hY_pos] at h1
        exact le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y by omega)) (by norm_num))
      have hY_8 : 8 * 3 ^ m₀ * 2 ^ S₀ ≤ Y := by
        have h8_le : (8 : ℝ) ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_def_of_pos hY_pos]
          have h1 : (8 : ℝ) ≤ Real.exp 500 := by have := Real.add_one_le_exp (500 : ℝ); linarith
          exact le_trans h1 (Real.exp_le_exp.mpr (by linarith only [hlogY_1000]))
        have hR : (8 : ℝ) * (((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ)) ≤ (Y : ℝ) := by
          calc (8 : ℝ) * (((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ))
              ≤ (Y : ℝ) ^ (1 / 2 : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) :=
                mul_le_mul h8_le hprod_le (by positivity) (by positivity)
            _ = (Y : ℝ) := by rw [← Real.rpow_add hY_pos]; norm_num
        have hcast : ((8 * 3 ^ m₀ * 2 ^ S₀ : ℕ) : ℝ) ≤ (Y : ℝ) := by push_cast at hR ⊢; linarith only [hR]
        exact_mod_cast hcast
      have hpf := (abs_le.mp (syr_pushforward_dyadicOddMod3_two_sided hm₁_ge1 hn₀_ge_m1 hY_8 Z₀ B_out)).2
      -- Lower bound `W := ⌊targetScale n₀ S₀ Y⌋₊ ≥ W_req`!
      set W : ℕ := ⌊targetScale n₀ S₀ Y⌋₊
      have hW_ge : W_req ≤ W := by
        have hts_ge : (Y : ℝ) ^ (1 / 2 : ℝ) ≤ targetScale n₀ S₀ Y := by
          unfold targetScale
          have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ n₀ := one_le_pow₀ (by norm_num)
          have h1 : (Y : ℝ) / (Y : ℝ) ^ (3 / 50 : ℝ) ≤ ((3 ^ n₀ : ℕ) : ℝ) * (Y : ℝ) / ((2 ^ S₀ : ℕ) : ℝ) := by
            have hnum : (Y : ℝ) ≤ ((3 ^ n₀ : ℕ) : ℝ) * (Y : ℝ) := by push_cast; nlinarith only [h3ge, hY_pos]
            exact div_le_div₀ (by positivity) hnum (by positivity) h2S0_le
          have hdiv : (Y : ℝ) / (Y : ℝ) ^ (3 / 50 : ℝ) = (Y : ℝ) ^ (47 / 50 : ℝ) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hY_pos)]
            conv_lhs => arg 1; rw [← Real.rpow_one (Y : ℝ)]
            rw [← Real.rpow_add hY_pos]; norm_num
          have h2 : (Y : ℝ) ^ (1 / 2 : ℝ) ≤ (Y : ℝ) ^ (47 / 50 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y by omega)) (by norm_num)
          push_cast at h1 ⊢
          linarith only [h1, hdiv, h2,
            show (3 : ℝ) ^ n₀ / (2 : ℝ) ^ S₀ * (Y : ℝ) = (3 : ℝ) ^ n₀ * (Y : ℝ) / (2 : ℝ) ^ S₀ by ring]
        have hWreq_le : (W_req : ℝ) + 1 ≤ (Y : ℝ) ^ (1 / 2 : ℝ) := by
          have hL_w : 2 * Real.log (W_req : ℝ) + 20 ≤ Real.log (Y : ℝ) :=
            le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogY_ge)
          have hWreq_pos : (0 : ℝ) < (W_req : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (le_max_right _ _))
          have h1 : (W_req : ℝ) + 1 ≤ 2 * (W_req : ℝ) := by
            have : (1 : ℝ) ≤ (W_req : ℝ) := by exact_mod_cast (le_trans (by omega : 1 ≤ 16) (le_max_right _ _))
            linarith only [this]
          have h2 : Real.log (2 * (W_req : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (Y : ℝ) := by
            rw [Real.log_mul (by norm_num) (ne_of_gt hWreq_pos)]; linarith only [hL_w, log_two_lt_one_ab]
          have h3 := Real.exp_le_exp.mpr h2
          rw [Real.exp_log (by positivity), show (1 / 2 : ℝ) * Real.log (Y : ℝ) = Real.log (Y : ℝ) * (1 / 2 : ℝ) by ring,
            ← Real.rpow_def_of_pos hY_pos] at h3
          linarith only [h1, h3]
        have hfl := Nat.lt_floor_add_one (targetScale n₀ S₀ Y)
        have hR : (W_req : ℝ) ≤ (W : ℝ) := by dsimp only [W]; linarith only [hts_ge, hWreq_le, hfl]
        exact_mod_cast hR
      have hW_8 : 8 * 3 ^ m₁ ≤ W := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hW_ge
      have hW_W0 : W₀ ≤ W := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hW_ge
      -- Uniform bound on `probDyadicOddMod3 W m₁ Z₁ B_out ≤ η / 8`!
      have hZ1_bd : ∀ Z₁ : ZMod (3 ^ m₁), probDyadicOddMod3 W m₁ Z₁ B_out ≤ η / 8 := by
        intro Z₁
        have h1 := probDyadicOddMod3_le_mul_natRatio hW_8 Z₁ B_out
        have h2 := hW₀ W hW_W0
        have h3 := mul_le_mul_of_nonneg_left (le_of_lt h2) (show 0 ≤ 8 * ((3 ^ m₁ : ℕ) : ℝ) by positivity)
        have hrew : 8 * ((3 ^ m₁ : ℕ) : ℝ) * δ_target = η / 8 := by
          dsimp only [δ_target]
          have h3ne : ((3 ^ m₁ : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [h3ne]; ring
        linarith only [h1, h3, hrew]
      have hconv_le :
          ∑ Z₁ : ZMod (3 ^ m₁), projPush3 m₁ n₀ hn₀_ge_m1 (syrSumWeight n₀ S₀) Z₁ *
            probDyadicOddMod3 W m₁ Z₁ B_out ≤ (η / 8) * syrSumProb n₀ S₀ := by
        have h1 : ∑ Z₁ : ZMod (3 ^ m₁), projPush3 m₁ n₀ hn₀_ge_m1 (syrSumWeight n₀ S₀) Z₁ *
            probDyadicOddMod3 W m₁ Z₁ B_out ≤
            ∑ Z₁ : ZMod (3 ^ m₁), projPush3 m₁ n₀ hn₀_ge_m1 (syrSumWeight n₀ S₀) Z₁ * (η / 8) := by
          apply Finset.sum_le_sum; intro Z₁ _
          apply mul_le_mul_of_nonneg_left (hZ1_bd Z₁)
          exact Finset.sum_nonneg fun _ _ => syrSumWeight_nonneg n₀ S₀ _
        rw [← Finset.sum_mul] at h1
        have hsum_q : ∑ Z₁ : ZMod (3 ^ m₁), projPush3 m₁ n₀ hn₀_ge_m1 (syrSumWeight n₀ S₀) Z₁ =
            syrSumProb n₀ S₀ := by
          unfold projPush3
          rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := projThreePow m₁ n₀ hn₀_ge_m1) (f := syrSumWeight n₀ S₀) (fun _ _ => Finset.mem_univ _)]
          exact sum_syrSumWeight_eq_syrSumProb n₀ S₀
        rw [hsum_q, mul_comm] at h1; exact h1
      have htail_err : 48 * syrSumProb n₀ S₀ * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (Y : ℝ) ≤
          48 * syrSumProb n₀ S₀ * (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hprod_le (show 0 ≤ 48 * syrSumProb n₀ S₀ by
          exact mul_nonneg (by norm_num) (syrSumProb_nonneg n₀ S₀))
        have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hY_pos)
        have hdiv_rpow : (Y : ℝ) ^ (1 / 2 : ℝ) / (Y : ℝ) = (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_mul_inv, show (Y : ℝ)⁻¹ = (Y : ℝ) ^ (-(1 : ℝ)) from (Real.rpow_neg_one _).symm,
            ← Real.rpow_add hY_pos]; norm_num
        rw [show 48 * syrSumProb n₀ S₀ * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (Y : ℝ) =
            48 * syrSumProb n₀ S₀ * (((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ)) / (Y : ℝ) by ring]
        rw [show 48 * syrSumProb n₀ S₀ * (Y : ℝ) ^ (1 / 2 : ℝ) / (Y : ℝ) =
            48 * syrSumProb n₀ S₀ * ((Y : ℝ) ^ (1 / 2 : ℝ) / (Y : ℝ)) by ring, hdiv_rpow] at h2
        exact h2
      linarith only [hpf, hconv_le, htail_err]
    have hsum_all := Finset.sum_le_sum hper_S
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
    have hsum_p_le1 : ∑ S₀ ∈ Finset.range (3 * n₀ + 1), syrSumProb n₀ S₀ ≤ 1 :=
      syrSumProb_sum_le_one_ab n₀ (3 * n₀ + 1)
    have hterm1 : (η / 8) * ∑ S₀ ∈ Finset.range (3 * n₀ + 1), syrSumProb n₀ S₀ ≤ η / 8 := by
      have := mul_le_mul_of_nonneg_left hsum_p_le1 (show 0 ≤ η / 8 by positivity); linarith only [this]
    have hterm2 : 2 * ∑ S₀ ∈ Finset.range (3 * n₀ + 1),
        osc3 m₁ (n₀ + m₀) (le_trans hn₀_ge_m1 (Nat.le_add_right n₀ m₀)) (syrSumWeightLifted n₀ (n₀ + m₀) S₀) ≤
        η / 4 := by
      have hosc_bd := hosc n₀ m₀ m₁ (3 * n₀ + 1) hm₁_ge1 hn₀_ge_m1 hm₀_sq
      rw [Nat.cast_one] at hosc_bd
      have hn₀_osc : 2 * C_osc * (n₀ : ℝ) ^ (-(1 : ℝ)) ≤ η / 8 := by
        have hL_osc : 1000 * C_osc / η + 100 ≤ Real.log (Y : ℝ) :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogY_ge))
        have h1 : 16 * C_osc / η ≤ (n₀ : ℝ) := by
          have hnn : 0 ≤ C_osc / η := by positivity
          rw [mul_div_assoc] at hL_osc ⊢
          linarith only [hn₀_lo, hL_osc, hnn]
        have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by linarith only [hn₀_ge10]
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hn₀_pos]
        have := (div_le_iff₀ hη).mp h1
        linarith only [this]
      linarith only [mul_le_mul_of_nonneg_left hosc_bd (by norm_num : (0 : ℝ) ≤ 2), hm₁_osc, hn₀_osc,
        show 2 * (C_osc * ((n₀ : ℝ) ^ (-(1 : ℝ)) + (m₁ : ℝ) ^ (-(1 : ℝ)))) =
          2 * C_osc * (n₀ : ℝ) ^ (-(1 : ℝ)) + 2 * C_osc * (m₁ : ℝ) ^ (-(1 : ℝ)) by ring]
    have hterm3 : ∑ S₀ ∈ Finset.range (3 * n₀ + 1), 48 * syrSumProb n₀ S₀ * (Y : ℝ) ^ (-(1 / 2 : ℝ)) ≤ η / 8 := by
      have hrew : ∑ S₀ ∈ Finset.range (3 * n₀ + 1), 48 * syrSumProb n₀ S₀ * (Y : ℝ) ^ (-(1 / 2 : ℝ)) =
          (48 * (Y : ℝ) ^ (-(1 / 2 : ℝ))) * ∑ S₀ ∈ Finset.range (3 * n₀ + 1), syrSumProb n₀ S₀ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
      rw [hrew]
      have h48_le : 48 * (Y : ℝ) ^ (-(1 / 2 : ℝ)) ≤ η / 8 := by
        have hL_y : 100 * Real.log (1000 / η + 2) + 600 ≤ Real.log (Y : ℝ) :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogY_ge)))
        rw [Real.rpow_def_of_pos hY_pos]
        have hlog1000_nn : 0 ≤ Real.log (1000 / η + 2) := Real.log_nonneg (by linarith only [show (0 : ℝ) < 1000 / η by positivity])
        have h1 : Real.log (1000 / η + 2) ≤ Real.log (Y : ℝ) * (1 / 2 : ℝ) := by linarith only [hL_y, hlog1000_nn, hlogY_pos]
        have h2 := Real.exp_le_exp.mpr (show Real.log (Y : ℝ) * (-(1 / 2 : ℝ)) ≤ -Real.log (1000 / η + 2) by linarith only [h1])
        rw [Real.exp_neg (Real.log (1000 / η + 2)), Real.exp_log (by positivity)] at h2
        have h3 : 48 * (1000 / η + 2)⁻¹ ≤ η / 8 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          have : 1000 / η * η = 1000 := div_mul_cancel₀ 1000 (ne_of_gt hη)
          nlinarith only [this, hη]
        linarith only [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 48), h3]
      have hnn_sum : 0 ≤ ∑ S₀ ∈ Finset.range (3 * n₀ + 1), syrSumProb n₀ S₀ :=
        Finset.sum_nonneg fun _ _ => syrSumProb_nonneg n₀ _
      have := mul_le_mul h48_le hsum_p_le1 hnn_sum (by positivity)
      linarith only [this]
    linarith only [hsum_le, hsum_all, hterm1, hterm2, hterm3, hη]
  linarith only [hsplit, hEventA, hEventB]

end Phase3TimedDescent

/-!
## 2. Universal Early-Drop Exclusion & Sublinear-Overshoot Timed Descent
-/

section SublinearTimedDescent

/-- Elementary growth bound: for any `c > 0`, `√(L * log L) ≤ c * L^(3/5)` for all large `L`. -/
private theorem sqrt_mul_log_le_rpow_three_fifths {c : ℝ} (hc : 0 < c) :
    ∃ L₀ : ℝ, 400 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      Real.sqrt (L * Real.log L) ≤ c * L ^ ((3 / 5 : ℝ)) := by
  -- Use `log L ≤ (1 / α) * L^α` with `α = 1 / 10`, giving `√(L * log L) ≤ √10 * L^(11/20) ≤ c * L^(3/5)`!
  set L₀ : ℝ := max 400 ((Real.sqrt 10 / c) ^ (20 : ℕ) + 1)
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL400 : 400 ≤ L := le_trans (le_max_left _ _) hL
  have hL_pos : 0 < L := by linarith only [hL400]
  have hlog_le : Real.log L ≤ 10 * L ^ ((1 / 10 : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1 / 10 : ℝ))
    rw [Real.log_rpow hL_pos] at h1; linarith only [h1]
  have hrt_le : Real.sqrt (L * Real.log L) ≤ Real.sqrt 10 * L ^ ((11 / 20 : ℝ)) := by
    have hmul : L * Real.log L ≤ 10 * L ^ ((11 / 10 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hL_pos)
      have h2 : L * (10 * L ^ ((1 / 10 : ℝ))) = 10 * (L ^ (1 : ℝ) * L ^ ((1 / 10 : ℝ))) := by
        rw [Real.rpow_one]; ring
      rw [h2, ← Real.rpow_add hL_pos] at h1
      norm_num at h1; exact h1
    have h3 := Real.sqrt_le_sqrt hmul
    have h4 : Real.sqrt (10 * L ^ ((11 / 10 : ℝ))) = Real.sqrt 10 * L ^ ((11 / 20 : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num)]; congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hL_pos)]; norm_num
    linarith only [h3, h4]
  have hpow_cmp : Real.sqrt 10 / c ≤ L ^ ((1 / 20 : ℝ)) := by
    have h1 : (Real.sqrt 10 / c) ^ (20 : ℕ) ≤ L := by
      have := le_trans (le_max_right 400 _) hL; linarith only [this]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2; exact h2
  have h4 := mul_le_mul_of_nonneg_left hpow_cmp (show 0 ≤ c * L ^ ((11 / 20 : ℝ)) by positivity)
  have hrewL : c * L ^ ((11 / 20 : ℝ)) * (Real.sqrt 10 / c) = Real.sqrt 10 * L ^ ((11 / 20 : ℝ)) := by
    field_simp [ne_of_gt hc]
  have hrewR : c * L ^ ((11 / 20 : ℝ)) * L ^ ((1 / 20 : ℝ)) = c * L ^ ((3 / 5 : ℝ)) := by
    rw [mul_assoc, ← Real.rpow_add hL_pos]; norm_num
  linarith only [hrt_le, h4, hrewL, hrewR]

/-- **Universal Early-Drop Exclusion (`probDyadicOddMod3_no_early_drop`)**:
Rules out hitting `syracuseIter j M ≤ B` at ANY `j ≤ m` on `dyadicOddMod3 Y m' Z'` whenever
`L_gap := Real.log Y - m * Real.log(4/3) - Real.log B` is large enough relative to `√(m)` and
the `dynamic_pushforward_transfer_general` slack!
Works simultaneously for:
1. Phase-2 sublinear descent (`L_gap = L_Y^(3/5)`),
2. Phase-1 early-drop & log-linearity (`L_gap = L^(3/5)`), and
3. Upper-bound tail exclusion across ALL `L_cur_up ≤ log Y ≤ L` (`m ≤ 4 L^(3/5)`, `L_gap = c_δ √L`). -/
private theorem probDyadicOddMod3_no_early_drop :
    let ρ : ℝ := (1 / 5 : ℝ) * tvBeta
    ∃ (D_2 L_0 C_2 : ℝ), 0 < D_2 ∧ 400 ≤ L_0 ∧ 0 < C_2 ∧
      ∀ {Y m m' : ℕ} {Z' : ZMod (3 ^ m')} {B L_slack : ℝ},
        400 ≤ Real.log (Y : ℝ) →
        1 ≤ m →
        0 < B →
        Real.log B + 2 ≤ Real.log (Y : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ) →
        m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊ →
        (m ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ ∨
          (L_0 ≤ L_slack ∧
            L_slack + D_2 * Real.sqrt (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) ≤
              Real.log (Y : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) →
        let gap : ℝ := Real.log (Y : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ) - Real.log B - 2
        probDyadicOddMod3 Y m' Z' (fun M => ∃ j ≤ m, (syracuseIter j M : ℝ) ≤ B) ≤
          (m : ℝ) * (
            (if m ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ then 0 else C_2 * L_slack ^ (-(2 : ℝ))) +
            34 * (Y : ℝ) ^ (-(1 / 100 : ℝ)) +
            2 * Real.exp (-(gap ^ 2 / (12 * (m : ℝ)))) +
            2 * Real.exp (-(gap / 6))) := by
  set ρ : ℝ := (1 / 5 : ℝ) * tvBeta
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  have hρ0 : 0 < ρ := by positivity
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := by dsimp only [ρ]; linarith
  obtain ⟨D_2, L_0, C_2, hD2_pos, hL0_400, hC2_pos, hdyn⟩ :=
    dynamic_pushforward_transfer_general 2 (by omega) hρ0 hρle
  refine ⟨D_2, L_0, C_2, hD2_pos, hL0_400, hC2_pos, ?_⟩
  intro Y m m' Z' B L_slack hlogY_400 hm1 hB_pos hgap_nn hm' hbranch
  set gap : ℝ := Real.log (Y : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ) - Real.log B - 2
  have hgap_ge0 : 0 ≤ gap := by dsimp only [gap]; linarith only [hgap_nn]
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith only [hlogY_400]
  have hY_ge4 : 4 ≤ Y := by
    by_contra hlt; push Not at hlt
    have h1 : Real.log (Y : ℝ) ≤ Real.log 4 := by
      rcases eq_or_lt_of_le (Nat.zero_le Y) with rfl | hp
      · simp; positivity
      · exact Real.log_le_log (Nat.cast_pos.mpr hp) (by exact_mod_cast (show Y ≤ 4 by omega))
    have h2 : Real.log 4 < 4 := by
      have := Real.log_lt_log (by norm_num : (0 : ℝ) < 4) (show (4 : ℝ) < Real.exp 4 by
        have := Real.add_one_le_exp (4 : ℝ); linarith)
      rwa [Real.log_exp] at this
    linarith only [h1, h2, hlogY_400]
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm'_sqrt : m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ :=
    le_trans hm' (Nat.floor_mono (Real.sqrt_le_sqrt (by
      have := mul_le_mul_of_nonneg_right (min_le_left 1 (100 * ρ)) (le_of_lt hlogY_pos)
      linarith only [this])))
  -- Notice `j = 0` is impossible because `M > Y / 2 ≥ exp(log Y - 2) ≥ B`!
  have hpw : ∀ M ∈ dyadicOddMod3 Y m' Z',
      (∃ j ≤ m, (syracuseIter j M : ℝ) ≤ B) →
      ∃ j ∈ Finset.Icc 1 m, gap < |((syracuseVals j M).sum : ℝ) - 2 * (j : ℝ)| := by
    intro M hM ⟨j, hjm, hjB⟩
    have hModd : Odd M := (Finset.mem_filter.mp hM).2.1
    have hM_gt : Y / 2 < M := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hM).1).1
    have hM1 : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hlogM_ge : Real.log (Y : ℝ) - 1 < Real.log (M : ℝ) := by
      have h1 : (Y : ℝ) / 2 < (M : ℝ) := by
        have : Y / 2 + 1 ≤ M := by omega
        have hnat : Y < 2 * M := by omega
        have hR : (Y : ℝ) < 2 * (M : ℝ) := by exact_mod_cast hnat
        linarith only [hR]
      have h2 := Real.log_lt_log (by positivity) h1
      rw [Real.log_div (ne_of_gt hY_pos) (by norm_num)] at h2
      linarith only [h2, log_two_lt_one_ab]
    have hj1 : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0; rw [syracuseIter_zero] at hjB
      have hlogM_le : Real.log (M : ℝ) ≤ Real.log B := Real.log_le_log hM_pos hjB
      have hmnn : 0 ≤ (m : ℝ) * Real.log (4 / 3 : ℝ) :=
        mul_nonneg (Nat.cast_nonneg m) (le_of_lt log_four_thirds_pos_ab)
      linarith only [hlogM_ge, hlogM_le, hgap_nn, hmnn]
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjm⟩, ?_⟩
    have hlin := log_syracuseIter_ge_linear (k := j) hModd
    have hlog_le : Real.log (syracuseIter j M : ℝ) ≤ Real.log B :=
      Real.log_le_log (Nat.cast_pos.mpr (syracuseIter_pos (by omega) j)) hjB
    have hmul43 : (j : ℝ) * Real.log (4 / 3 : ℝ) = 2 * (j : ℝ) * Real.log 2 - (j : ℝ) * Real.log 3 := by
      rw [log_four_thirds_eq_ab]; ring
    have hj43_le : (j : ℝ) * Real.log (4 / 3 : ℝ) ≤ (m : ℝ) * Real.log (4 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjm) (le_of_lt log_four_thirds_pos_ab)
    have hS_log2 : gap + 1 < (((syracuseVals j M).sum : ℝ) - 2 * (j : ℝ)) * Real.log 2 := by
      dsimp only [gap]
      linarith only [hlin, hlog_le, hlogM_ge, hmul43, hj43_le,
        show (((syracuseVals j M).sum : ℝ) - 2 * (j : ℝ)) * Real.log 2 =
          ((syracuseVals j M).sum : ℝ) * Real.log 2 - 2 * (j : ℝ) * Real.log 2 by ring]
    have hS_gt : gap < ((syracuseVals j M).sum : ℝ) - 2 * (j : ℝ) := by
      have h1 : gap < (((syracuseVals j M).sum : ℝ) - 2 * (j : ℝ)) * Real.log 2 := by linarith only [hS_log2]
      have hpos_diff : 0 < ((syracuseVals j M).sum : ℝ) - 2 * (j : ℝ) := by
        by_contra hle; push Not at hle
        have := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt log_two_pos_ab)
        linarith only [h1, this, hgap_ge0]
      have h2 := mul_lt_mul_of_pos_left log_two_lt_one_ab hpos_diff
      linarith only [h1, h2]
    exact lt_of_lt_of_le hS_gt (le_abs_self _)
  have hmono := probDyadicOddMod3_mono (X := Y) (m₀ := m') (Z₀ := Z') hpw
  have hunion := probDyadicOddMod3_exists_le_sum_ab (X := Y) (m₀ := m') (Z₀ := Z')
    (Finset.Icc 1 m) (fun j M => gap < |((syracuseVals j M).sum : ℝ) - 2 * (j : ℝ)|)
  have hper_j : ∀ j ∈ Finset.Icc 1 m,
      probDyadicOddMod3 Y m' Z' (fun M => gap < |((syracuseVals j M).sum : ℝ) - 2 * (j : ℝ)|) ≤
        (if m ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ then 0 else C_2 * L_slack ^ (-(2 : ℝ))) +
        34 * (Y : ℝ) ^ (-(1 / 100 : ℝ)) +
        2 * Real.exp (-(gap ^ 2 / (12 * (m : ℝ)))) +
        2 * Real.exp (-(gap / 6)) := by
    intro j hj
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    have hch : syrSumLaw j (fun S => gap < |(S : ℝ) - 2 * (j : ℝ)|) ≤
        2 * Real.exp (-(gap ^ 2 / (12 * (m : ℝ)))) + 2 * Real.exp (-(gap / 6)) := by
      have h1 := syrSumLaw_two_sided_chernoff_ab hj1 hgap_ge0
      have h2 : Real.exp (-(gap ^ 2 / (12 * (j : ℝ)))) ≤ Real.exp (-(gap ^ 2 / (12 * (m : ℝ)))) := by
        apply Real.exp_le_exp.mpr
        have hdiv : gap ^ 2 / (12 * (m : ℝ)) ≤ gap ^ 2 / (12 * (j : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg gap) (by positivity)
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hjm) (by norm_num))
        linarith only [hdiv]
      linarith only [h1, h2]
    by_cases hj_base : j ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊
    · have htv := (abs_le.mp (tv_base_dyadicOddMod3 hlogY_400 hj_base hm'_sqrt Z'
        (fun S => gap < |(S : ℝ) - 2 * (j : ℝ)|))).2
      have hif_nn : 0 ≤ (if m ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ then (0 : ℝ) else C_2 * L_slack ^ (-(2 : ℝ))) := by
        split_ifs with h
        · exact le_rfl
        · rcases hbranch with hm_small | ⟨hL0_le, _⟩
          · exact absurd hm_small h
          · have : 0 < L_slack := by linarith only [hL0_400, hL0_le]
            positivity
      linarith only [htv, hch, hif_nn]
    · -- `j > ⌊(1/5) log Y / log 2⌋₊`, so `m > ⌊(1/5) log Y / log 2⌋₊`, hence `hbranch` gives `L_slack`!
      have hm_big : ¬ m ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ := fun h => hj_base (le_trans hjm h)
      rcases hbranch with hm_small | ⟨hL0_le, hslack_m⟩
      · exact absurd hm_small hm_big
      · simp only [hm_big, ↓reduceIte]
        have hj_ge_ρ : ρ * Real.log (Y : ℝ) ≤ (j : ℝ) := by
          have hj_gt : (1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2 < (j : ℝ) := by
            have h1 : ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ + 1 ≤ j := by omega
            have h2 := Nat.lt_floor_add_one ((1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2)
            have h3 : ((⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast h1
            linarith only [h2, h3]
          have hρ_lt : ρ ≤ (1 / 5 : ℝ) / Real.log 2 := by
            have htb : tvBeta ≤ 1 := by
              have h1 := tvBeta_bounds_ab.2; linarith only [h1]
            have h1 : (1 / 5 : ℝ) * tvBeta ≤ (1 / 5 : ℝ) := by linarith only [htb]
            have h2 : (1 / 5 : ℝ) ≤ (1 / 5 : ℝ) / Real.log 2 :=
              (le_div_iff₀ log_two_pos_ab).mpr (by linarith only [log_two_lt_one_ab])
            dsimp only [ρ]; linarith only [h1, h2]
          have hmul := mul_le_mul_of_nonneg_right hρ_lt (le_of_lt hlogY_pos)
          rw [div_mul_eq_mul_div] at hmul
          linarith only [hj_gt, hmul]
        have hslack_j : L_slack + D_2 * Real.sqrt (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) ≤
            Real.log (Y : ℝ) - (j : ℝ) * Real.log (4 / 3 : ℝ) := by
          have hj43 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjm) (le_of_lt log_four_thirds_pos_ab)
          linarith only [hslack_m, hj43]
        let Q : ℕ → Prop := fun S => gap < |(S : ℝ) - 2 * (j : ℝ)|
        let v : ℕ → ℝ := fun S => if Q S then 1 else 0
        have hdyn_j := hdyn hL0_le hslack_j (Or.inr hj_ge_ρ) hm' Z'
          (fun S _ => Q S) v 0 (fun S => by dsimp only [v]; split_ifs <;> norm_num) le_rfl
          (fun W mW ZW S hW_lo _ hmW => by
            have hlogW_400 : 400 ≤ Real.log (W : ℝ) := le_trans hL0_400 (le_trans hL0_le hW_lo)
            have hmW_sqrt : mW ≤ ⌊Real.sqrt (Real.log (W : ℝ))⌋₊ :=
              le_trans hmW (Nat.floor_mono (Real.sqrt_le_sqrt (by
                have := mul_le_mul_of_nonneg_right (min_le_left 1 (100 * ρ)) (show 0 ≤ Real.log (W : ℝ) by linarith only [hlogW_400])
                linarith only [this])))
            rw [probDyadicOddMod3_const_prop_ab hlogW_400 hmW_sqrt ZW (Q S)]
            dsimp only [v]; rw [sub_self, abs_zero])
        rw [add_zero, show syrSumExp j v = syrSumLaw j Q from by convert syrSumExp_indicator j Q,
          show -((2 : ℕ) : ℝ) = -(2 : ℝ) by norm_num] at hdyn_j
        have htv := (abs_le.mp hdyn_j).2
        dsimp only [Q] at htv
        have h34_nn : 0 ≤ 34 * (Y : ℝ) ^ (-(1 / 100 : ℝ)) := by positivity
        linarith only [htv, hch, h34_nn]
  have hsum_le := Finset.sum_le_sum hper_j
  rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul] at hsum_le
  exact le_trans hmono (le_trans hunion hsum_le)

private theorem probDyadicOddMod3_add_compl_ab {X m₀ : ℕ} (hlogX : 400 ≤ Real.log (X : ℝ))
    (hm₀ : m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊) (Z₀ : ZMod (3 ^ m₀)) (P : ℕ → Prop) :
    probDyadicOddMod3 X m₀ Z₀ P + probDyadicOddMod3 X m₀ Z₀ (fun N => ¬ P N) = 1 := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by
    rcases Nat.eq_zero_or_pos X with rfl | hp
    · simp at hlogX; linarith
    · exact hp)
  have h3 := three_pow_le_rpow_tenth_ab hlogX hm₀
  have h8 : (8 : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) := by
    rw [Real.rpow_def_of_pos hX_pos]
    have h1 : (8 : ℝ) ≤ Real.exp 360 := by have := Real.add_one_le_exp (360 : ℝ); linarith
    exact le_trans h1 (Real.exp_le_exp.mpr (by linarith only [hlogX]))
  have hX8 : 8 * 3 ^ m₀ ≤ X := by
    have hR : (8 : ℝ) * ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) := by
      calc (8 : ℝ) * ((3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) * (X : ℝ) ^ (1 / 10 : ℝ) :=
            mul_le_mul h8 h3 (by positivity) (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
    have hcast : ((8 * 3 ^ m₀ : ℕ) : ℝ) ≤ (X : ℝ) := by push_cast at hR ⊢; linarith only [hR]
    exact_mod_cast hcast
  have hpos := card_dyadicOddMod3_pos hX8 Z₀
  unfold probDyadicOddMod3; rw [← add_div, ← Nat.cast_add,
    div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos))]
  exact_mod_cast (by
    convert Finset.card_filter_add_card_filter_not (s := dyadicOddMod3 X m₀ Z₀) (p := P))

/-- Factored early-drop exclusion at horizon `m = ⌊syrMu * (log Y - (log Y)^(3/5))⌋₊` and target
`B = exp((log Y)^(3/5) / 4)`: probability `≤ η` on `dyadicOddMod3 Y m' Z'`!
Reused in BOTH Phase 2 (`probDyadicOddMod3_sublinear_timed_descent`) and Phase 1 (Section 3). -/
private theorem probDyadicOddMod3_early_drop_three_fifths {η : ℝ} (hη : 0 < η) :
    let ρ : ℝ := (1 / 5 : ℝ) * tvBeta
    ∃ L_ed : ℝ, 10000 ≤ L_ed ∧
      ∀ {Y m' : ℕ}, L_ed ≤ Real.log (Y : ℝ) →
        m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊ →
        ∀ Z' : ZMod (3 ^ m'),
          let L_Y := Real.log (Y : ℝ)
          let L_1 := L_Y ^ ((3 / 5 : ℝ))
          let m_Y := ⌊syrMu * (L_Y - L_1)⌋₊
          probDyadicOddMod3 Y m' Z' (fun M => ∃ j ≤ m_Y, (syracuseIter j M : ℝ) ≤ Real.exp (L_1 / 4)) ≤ η := by
  set ρ : ℝ := (1 / 5 : ℝ) * tvBeta
  obtain ⟨D_2, L_02, C_2, hD2_pos, hL02_400, hC2_pos, hno_early⟩ := probDyadicOddMod3_no_early_drop
  obtain ⟨L_rt, hLrt_400, hrt_bd⟩ := sqrt_mul_log_le_rpow_three_fifths
    (c := (1 / 4 : ℝ) / (D_2 + 1)) (by positivity)
  have hlog200_nn : 0 ≤ Real.log (200 / η + 2) :=
    Real.log_nonneg (by linarith only [show (0 : ℝ) < 200 / η by positivity])
  set L_ed : ℝ := max (max L_rt ((2 * L_02 + 40) ^ (2 : ℕ)))
    (max ((100 * (C_2 + 1) / η + 2) ^ (5 : ℕ) + 1)
      ((4000 * (Real.log (200 / η + 2) + 20)) ^ (5 : ℕ) + 10000))
  refine ⟨L_ed, le_trans (by linarith only [show (0 : ℝ) ≤ (4000 * (Real.log (200 / η + 2) + 20)) ^ (5 : ℕ) by positivity])
    (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro Y m' hlogY_ge hm' Z'
  set L_Y : ℝ := Real.log (Y : ℝ)
  set L_1 : ℝ := L_Y ^ ((3 / 5 : ℝ))
  set m_Y : ℕ := ⌊syrMu * (L_Y - L_1)⌋₊
  have hLrt_le : L_rt ≤ L_Y := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogY_ge)
  have hlogY_10000 : 10000 ≤ L_Y :=
    le_trans (by linarith only [show (0 : ℝ) ≤ (4000 * (Real.log (200 / η + 2) + 20)) ^ (5 : ℕ) by positivity])
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogY_ge))
  have hlogY_400 : 400 ≤ L_Y := by linarith only [hlogY_10000]
  have hlogY_pos : 0 < L_Y := by linarith only [hlogY_10000]
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by
    rcases Nat.eq_zero_or_pos Y with rfl | hp
    · dsimp only [L_Y] at hlogY_400; simp at hlogY_400; linarith
    · exact hp)
  have hL1_pos : 0 < L_1 := Real.rpow_pos_of_pos hlogY_pos _
  have hL1_ge_sqrt : Real.sqrt L_Y ≤ L_1 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogY_10000]) (by norm_num)
  have hL1_ge_L02 : 2 * L_02 + 40 ≤ L_1 := by
    have h1 : (2 * L_02 + 40) ^ (2 : ℕ) ≤ L_Y :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogY_ge)
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by linarith only [hL02_400])] at h2
    exact le_trans h2 hL1_ge_sqrt
  have hL1_le_half : L_1 ≤ (1 / 2 : ℝ) * L_Y := by
    have h1 : (2 : ℝ) ≤ L_Y ^ ((2 / 5 : ℝ)) := by
      have h2 : (2 : ℝ) ^ (5 : ℕ) ≤ L_Y ^ (2 : ℕ) := by nlinarith only [hlogY_10000]
      have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h3
      norm_num at h3; exact h3
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hL1_pos)
    have hrew : L_1 * L_Y ^ ((2 / 5 : ℝ)) = L_Y := by
      dsimp only [L_1]; rw [← Real.rpow_add hlogY_pos]; norm_num
    linarith only [hmul, hrew]
  have hmY_hi : (m_Y : ℝ) ≤ syrMu * (L_Y - L_1) :=
    Nat.floor_le (mul_nonneg (le_of_lt syrMu_pos) (by linarith only [hL1_le_half, hlogY_pos]))
  have hmY_lo : syrMu * (L_Y - L_1) - 1 ≤ (m_Y : ℝ) := by
    have := Nat.lt_floor_add_one (syrMu * (L_Y - L_1)); dsimp only [m_Y]; linarith only [this]
  have hmY_le_4L : (m_Y : ℝ) ≤ 4 * L_Y := by
    have hsyr4 : syrMu ≤ 4 := by
      unfold syrMu; rw [div_le_iff₀ log_four_thirds_pos_ab]; linarith only [log_four_thirds_gt_quarter_ab]
    have h1 := mul_le_mul_of_nonneg_right hsyr4 (show 0 ≤ L_Y - L_1 by linarith only [hL1_le_half, hlogY_pos])
    linarith only [hmY_hi, h1, hL1_pos]
  have hmY_1 : 1 ≤ m_Y := by
    have h1 : (1 : ℝ) ≤ (m_Y : ℝ) := by
      have hsyr1 : (1 : ℝ) ≤ syrMu := by
        unfold syrMu; rw [one_le_div log_four_thirds_pos_ab]; exact le_of_lt log_four_thirds_lt_one_ab
      have h2 := mul_le_mul_of_nonneg_right hsyr1 (show 0 ≤ L_Y - L_1 by linarith only [hL1_le_half, hlogY_pos])
      linarith only [hmY_lo, h2, hL1_le_half, hlogY_10000]
    exact_mod_cast h1
  have hdrift_lo : L_1 ≤ L_Y - (m_Y : ℝ) * Real.log (4 / 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hmY_hi (le_of_lt log_four_thirds_pos_ab)
    have hrew : syrMu * (L_Y - L_1) * Real.log (4 / 3 : ℝ) = L_Y - L_1 := by
      unfold syrMu; field_simp [ne_of_gt log_four_thirds_pos_ab]
    linarith only [h1, hrew]
  have hrt_Y : D_2 * Real.sqrt (L_Y * Real.log L_Y) ≤ (1 / 4 : ℝ) * L_1 := by
    have h1 := hrt_bd L_Y hLrt_le
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D_2 + 1 by positivity)
    have hrew : (D_2 + 1) * ((1 / 4 : ℝ) / (D_2 + 1) * L_1) = (1 / 4 : ℝ) * L_1 := by
      field_simp [show D_2 + 1 ≠ 0 by positivity]
    have hnn : 0 ≤ Real.sqrt (L_Y * Real.log L_Y) := Real.sqrt_nonneg _
    linarith only [h2, hrew, hnn]
  have hL_fifth : 4000 * (Real.log (200 / η + 2) + 20) ≤ L_Y ^ ((1 / 5 : ℝ)) := by
    have h1 : (4000 * (Real.log (200 / η + 2) + 20)) ^ (5 : ℕ) ≤ L_Y := by
      have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogY_ge)
      linarith only [this]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2; exact h2
  have hne := hno_early (Y := Y) (m := m_Y) (m' := m') (Z' := Z') (B := Real.exp (L_1 / 4)) (L_slack := L_1 / 2)
    hlogY_400 hmY_1 (Real.exp_pos _) (by rw [Real.log_exp]; linarith only [hdrift_lo, hL1_ge_L02, hL02_400])
    hm' (Or.inr ⟨by linarith only [hL1_ge_L02], by linarith only [hdrift_lo, hrt_Y, hL1_pos]⟩)
  set gap : ℝ := L_Y - (m_Y : ℝ) * Real.log (4 / 3 : ℝ) - Real.log (Real.exp (L_1 / 4)) - 2
  have hgap_ge : L_1 / 2 ≤ gap := by
    dsimp only [gap]; rw [Real.log_exp]; linarith only [hdrift_lo, hL1_ge_L02, hL02_400]
  have hif_le : (if m_Y ≤ ⌊(1 / 5 : ℝ) * L_Y / Real.log 2⌋₊ then (0 : ℝ) else C_2 * (L_1 / 2) ^ (-(2 : ℝ))) ≤
      4 * C_2 * L_1 ^ (-(2 : ℝ)) := by
    split_ifs
    · positivity
    · rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hL1_pos),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
      have hrew : C_2 * ((L_1 / 2) ^ (2 : ℕ))⁻¹ = 4 * C_2 * (L_1 ^ (2 : ℕ))⁻¹ := by
        field_simp [ne_of_gt hL1_pos]; ring
      linarith only [hrew]
  -- Term 1: `(m_Y : ℝ) * (4 * C_2 * L_1^(-2)) ≤ η / 4`.
  have ht1 : (m_Y : ℝ) * (4 * C_2 * L_1 ^ (-(2 : ℝ))) ≤ η / 4 := by
    have h1 : (m_Y : ℝ) * (4 * C_2 * L_1 ^ (-(2 : ℝ))) ≤ (4 * L_Y) * (4 * C_2 * L_1 ^ (-(2 : ℝ))) :=
      mul_le_mul_of_nonneg_right hmY_le_4L (by positivity)
    have hrew : (4 * L_Y) * (4 * C_2 * L_1 ^ (-(2 : ℝ))) = 16 * C_2 * L_Y ^ (-(1 / 5 : ℝ)) := by
      dsimp only [L_1]
      rw [← Real.rpow_mul (le_of_lt hlogY_pos), show (3 / 5 : ℝ) * -(2 : ℝ) = -(6 / 5 : ℝ) by norm_num]
      have hmul : L_Y * L_Y ^ (-(6 / 5 : ℝ)) = L_Y ^ (-(1 / 5 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one L_Y]
        rw [← Real.rpow_add hlogY_pos]; norm_num
      rw [show (4 * L_Y) * (4 * C_2 * L_Y ^ (-(6 / 5 : ℝ))) = 16 * C_2 * (L_Y * L_Y ^ (-(6 / 5 : ℝ))) by ring, hmul]
    have hL2 : (100 * (C_2 + 1) / η + 2) ^ (5 : ℕ) ≤ L_Y := by
      have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlogY_ge)
      linarith only [this]
    have h5 := Real.rpow_le_rpow (by positivity) hL2 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h5; norm_num at h5
    have hinv : 16 * C_2 * L_Y ^ (-(1 / 5 : ℝ)) ≤ η / 4 := by
      rw [Real.rpow_neg (le_of_lt hlogY_pos), ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hlogY_pos _)]
      have h3 : (16 * C_2) ≤ (η / 4) * (100 * (C_2 + 1) / η + 2) := by
        have : (η / 4) * (100 * (C_2 + 1) / η) = 25 * (C_2 + 1) := by field_simp [ne_of_gt hη]; ring
        nlinarith only [this, hC2_pos, hη]
      have h4 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ η / 4 by positivity)
      linarith only [h3, h4]
    linarith only [h1, hrew, hinv]
  -- Term 2: `(m_Y : ℝ) * (34 * Y^(-1/100)) ≤ η / 4`.
  have ht2 : (m_Y : ℝ) * (34 * (Y : ℝ) ^ (-(1 / 100 : ℝ))) ≤ η / 4 := by
    have h1 : (m_Y : ℝ) * (34 * (Y : ℝ) ^ (-(1 / 100 : ℝ))) ≤ 136 * L_Y * Real.exp (-(L_Y / 100)) := by
      rw [Real.rpow_def_of_pos hY_pos, show L_Y * (-(1 / 100 : ℝ)) = -(L_Y / 100) by ring]
      have := mul_le_mul_of_nonneg_right hmY_le_4L (show 0 ≤ 34 * Real.exp (-(L_Y / 100)) by positivity)
      linarith only [this]
    have h2 : L_Y * Real.exp (-(L_Y / 200)) ≤ 200 := by
      have hge : L_Y / 200 ≤ Real.exp (L_Y / 200) := by linarith only [Real.add_one_le_exp (L_Y / 200)]
      have hmul := mul_le_mul_of_nonneg_right hge (show 0 ≤ Real.exp (-(L_Y / 200)) by positivity)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith only [hmul]
    have hsplit_e : Real.exp (-(L_Y / 100)) = Real.exp (-(L_Y / 200)) * Real.exp (-(L_Y / 200)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3' : Real.exp (-(L_Y / 200)) ≤ (200 / η + 2)⁻¹ * Real.exp (-200) := by
      rw [← Real.exp_log (show (0 : ℝ) < 200 / η + 2 by positivity), ← Real.exp_neg, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hL_fifth_le : L_Y ^ ((1 / 5 : ℝ)) ≤ L_Y := by
        conv_rhs => rw [show L_Y = L_Y ^ (1 : ℝ) from (Real.rpow_one _).symm]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogY_10000]) (by norm_num)
      linarith only [hL_fifth, hL_fifth_le, hlog200_nn]
    have hexp200 : Real.exp (-200) ≤ (1 / 1000000 : ℝ) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      have hge := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 200) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hge; linarith only [hge]
    have h4 : 136 * (L_Y * Real.exp (-(L_Y / 200))) * Real.exp (-(L_Y / 200)) ≤
        136 * 200 * ((200 / η + 2)⁻¹ * (1 / 1000000 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num))
        (le_trans h3' (mul_le_mul_of_nonneg_left hexp200 (by positivity))) (by positivity) (by positivity)
    have h5 : 136 * 200 * ((200 / η + 2)⁻¹ * (1 / 1000000 : ℝ)) ≤ η / 4 := by
      have hinv : (200 / η + 2)⁻¹ ≤ η / 200 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have : (200 / η) * (η / 200) = 1 := by field_simp [ne_of_gt hη]
        nlinarith only [this, hη]
      linarith only [mul_le_mul_of_nonneg_right hinv (by norm_num : (0 : ℝ) ≤ 136 * 200 * (1 / 1000000 : ℝ)), hη]
    rw [hsplit_e] at h1
    linarith only [h1, h4, h5,
      show 136 * L_Y * (Real.exp (-(L_Y / 200)) * Real.exp (-(L_Y / 200))) =
        136 * (L_Y * Real.exp (-(L_Y / 200))) * Real.exp (-(L_Y / 200)) by ring]
  -- Terms 3 & 4: `(m_Y : ℝ) * 4 * exp(-L_Y^(1/5) / 200) ≤ η / 2`.
  have hexp_cmp1 : gap ^ 2 / (12 * (m_Y : ℝ)) ≥ L_Y ^ ((1 / 5 : ℝ)) / 200 := by
    have h1 : (L_1 / 2) ^ 2 ≤ gap ^ 2 := pow_le_pow_left₀ (by positivity) hgap_ge 2
    have h2 : (L_1 / 2) ^ 2 / (12 * (4 * L_Y)) ≤ gap ^ 2 / (12 * (m_Y : ℝ)) :=
      div_le_div₀ (by positivity) h1 (by positivity) (mul_le_mul_of_nonneg_left hmY_le_4L (by norm_num))
    have hrew : (L_1 / 2) ^ 2 / (12 * (4 * L_Y)) = L_Y ^ ((1 / 5 : ℝ)) / 192 := by
      dsimp only [L_1]
      have hsq : (L_Y ^ ((3 / 5 : ℝ))) ^ (2 : ℕ) = L_Y ^ ((6 / 5 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlogY_pos)]; norm_num
      have hdiv : L_Y ^ ((6 / 5 : ℝ)) / L_Y = L_Y ^ ((1 / 5 : ℝ)) := by
        rw [div_eq_mul_inv, show L_Y⁻¹ = L_Y ^ (-(1 : ℝ)) from (Real.rpow_neg_one _).symm,
          ← Real.rpow_add hlogY_pos]; norm_num
      rw [div_pow, hsq]; field_simp [ne_of_gt hlogY_pos]
      linarith only [show L_Y ^ ((6 / 5 : ℝ)) = L_Y ^ ((1 / 5 : ℝ)) * L_Y from (div_eq_iff (ne_of_gt hlogY_pos)).mp hdiv]
    linarith only [h2, hrew, Real.rpow_pos_of_pos hlogY_pos (1 / 5 : ℝ)]
  have hexp_cmp2 : gap / 6 ≥ L_Y ^ ((1 / 5 : ℝ)) / 200 := by
    have h1 : L_Y ^ ((1 / 5 : ℝ)) ≤ L_1 :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogY_10000]) (by norm_num)
    linarith only [hgap_ge, h1, Real.rpow_pos_of_pos hlogY_pos (1 / 5 : ℝ)]
  have ht34 : (m_Y : ℝ) * (2 * Real.exp (-(gap ^ 2 / (12 * (m_Y : ℝ)))) + 2 * Real.exp (-(gap / 6))) ≤ η / 2 := by
    have he1 : Real.exp (-(gap ^ 2 / (12 * (m_Y : ℝ)))) ≤ Real.exp (-(L_Y ^ ((1 / 5 : ℝ)) / 200)) :=
      Real.exp_le_exp.mpr (by linarith only [hexp_cmp1])
    have he2 : Real.exp (-(gap / 6)) ≤ Real.exp (-(L_Y ^ ((1 / 5 : ℝ)) / 200)) :=
      Real.exp_le_exp.mpr (by linarith only [hexp_cmp2])
    set u : ℝ := L_Y ^ ((1 / 5 : ℝ)) / 400
    have hu_ge : 10 * (Real.log (200 / η + 2) + 20) ≤ u := by dsimp only [u]; linarith only [hL_fifth]
    have hu_pos : 0 < u := by linarith only [hu_ge, hlog200_nn]
    have hL_exp : L_Y * Real.exp (-u) ≤ 120 * (400 : ℝ) ^ (5 : ℕ) := by
      have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hu_pos) 6
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have hu5 : u ^ (5 : ℕ) / 120 ≤ Real.exp u := by
        have : 0 ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 := by positivity
        linarith only [hsum, this]
      have hLY_eq : L_Y = (400 : ℝ) ^ (5 : ℕ) * u ^ (5 : ℕ) := by
        dsimp only [u]; rw [div_pow, ← Real.rpow_natCast (L_Y ^ ((1 / 5 : ℝ))),
          ← Real.rpow_mul (le_of_lt hlogY_pos)]
        norm_num; field_simp
      have h1 : L_Y ≤ 120 * (400 : ℝ) ^ (5 : ℕ) * Real.exp u := by
        rw [hLY_eq]; linarith only [mul_le_mul_of_nonneg_left hu5 (by positivity : (0 : ℝ) ≤ 120 * (400 : ℝ) ^ (5 : ℕ))]
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ Real.exp (-u) by positivity)
      rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
    have hexp_u : Real.exp (-u) ≤ (200 / η + 2)⁻¹ * Real.exp (-200) := by
      rw [← Real.exp_log (show (0 : ℝ) < 200 / η + 2 by positivity), ← Real.exp_neg, ← Real.exp_add]
      apply Real.exp_le_exp.mpr; linarith only [hu_ge, hlog200_nn]
    have hexp200 : Real.exp (-200) ≤ (1 : ℝ) / ((10 : ℝ) ^ (20 : ℕ)) := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply div_le_div_of_nonneg_left zero_le_one (by positivity)
      have h1 : (10 : ℝ) ^ (20 : ℕ) = ((10 : ℝ) ^ (2 : ℕ)) ^ (10 : ℕ) := by norm_num
      have h2 : (10 : ℝ) ^ (2 : ℕ) ≤ Real.exp 20 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 20) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
      have h3 := pow_le_pow_left₀ (by positivity) h2 10
      rw [← Real.exp_nat_mul] at h3; norm_num at h3; linarith only [h1, h3]
    have hsplit_2u : Real.exp (-(L_Y ^ ((1 / 5 : ℝ)) / 200)) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
    have hbd1 : (m_Y : ℝ) * (2 * Real.exp (-(gap ^ 2 / (12 * (m_Y : ℝ)))) + 2 * Real.exp (-(gap / 6))) ≤
        16 * (L_Y * Real.exp (-u)) * Real.exp (-u) := by
      have h1 := mul_le_mul hmY_le_4L (show 2 * Real.exp (-(gap ^ 2 / (12 * (m_Y : ℝ)))) + 2 * Real.exp (-(gap / 6)) ≤
        4 * Real.exp (-(L_Y ^ ((1 / 5 : ℝ)) / 200)) by linarith only [he1, he2]) (by positivity) (by positivity)
      rw [hsplit_2u] at h1
      linarith only [h1, show 4 * L_Y * (4 * (Real.exp (-u) * Real.exp (-u))) =
        16 * (L_Y * Real.exp (-u)) * Real.exp (-u) by ring]
    have hbd2 : 16 * (L_Y * Real.exp (-u)) * Real.exp (-u) ≤
        16 * (120 * (400 : ℝ) ^ (5 : ℕ)) * ((200 / η + 2)⁻¹ * ((1 : ℝ) / (10 : ℝ) ^ (20 : ℕ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL_exp (by norm_num))
        (le_trans hexp_u (mul_le_mul_of_nonneg_left hexp200 (by positivity))) (by positivity) (by positivity)
    have hinv : (200 / η + 2)⁻¹ ≤ η / 200 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity), mul_add]
      have : (η / 200) * (200 / η) = 1 := by field_simp [ne_of_gt hη]
      rw [this]; linarith only [hη]
    have hconst : 16 * (120 * (400 : ℝ) ^ (5 : ℕ)) * ((1 : ℝ) / (10 : ℝ) ^ (20 : ℕ)) ≤ 100 := by norm_num
    have hbd3 : 16 * (120 * (400 : ℝ) ^ (5 : ℕ)) * ((200 / η + 2)⁻¹ * ((1 : ℝ) / (10 : ℝ) ^ (20 : ℕ))) ≤ η / 2 := by
      have hrew : 16 * (120 * (400 : ℝ) ^ (5 : ℕ)) * ((200 / η + 2)⁻¹ * ((1 : ℝ) / (10 : ℝ) ^ (20 : ℕ))) =
          (16 * (120 * (400 : ℝ) ^ (5 : ℕ)) * ((1 : ℝ) / (10 : ℝ) ^ (20 : ℕ))) * (200 / η + 2)⁻¹ := by ring
      rw [hrew]
      have hm := mul_le_mul hconst hinv (by positivity) (by norm_num)
      linarith only [hm, show (100 : ℝ) * (η / 200) = η / 2 by ring]
    linarith only [hbd1, hbd2, hbd3]
  have hmul_if := mul_le_mul_of_nonneg_left hif_le (Nat.cast_nonneg m_Y)
  linarith only [hne, hmul_if, ht1, ht2, ht34,
    show (m_Y : ℝ) * ((if m_Y ≤ ⌊(1 / 5 : ℝ) * L_Y / Real.log 2⌋₊ then (0 : ℝ) else C_2 * (L_1 / 2) ^ (-(2 : ℝ))) +
      34 * (Y : ℝ) ^ (-(1 / 100 : ℝ)) + 2 * Real.exp (-(gap ^ 2 / (12 * (m_Y : ℝ)))) + 2 * Real.exp (-(gap / 6))) =
      (m_Y : ℝ) * (if m_Y ≤ ⌊(1 / 5 : ℝ) * L_Y / Real.log 2⌋₊ then (0 : ℝ) else C_2 * (L_1 / 2) ^ (-(2 : ℝ))) +
      (m_Y : ℝ) * (34 * (Y : ℝ) ^ (-(1 / 100 : ℝ))) +
      (m_Y : ℝ) * (2 * Real.exp (-(gap ^ 2 / (12 * (m_Y : ℝ)))) + 2 * Real.exp (-(gap / 6))) by ring]

/-- Factored pointwise assembly for `probDyadicOddMod3_sublinear_timed_descent`. -/
private theorem sublinear_pointwise_finish {Y M m_Y N₀ : ℕ}
    (hModd : Odd M) (hM_gt : Y / 2 < M) (hM_le : M ≤ Y) (hlogY_10000 : 10000 ≤ Real.log (Y : ℝ))
    (hL1_20 : 20 ≤ (Real.log (Y : ℝ)) ^ ((3 / 5 : ℝ)))
    (hL1_le_half : (Real.log (Y : ℝ)) ^ ((3 / 5 : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (Y : ℝ))
    (hL1_100 : 100 * (Real.log (Y : ℝ)) ^ ((3 / 5 : ℝ)) ≤ (Real.log (Y : ℝ) / 2) ^ ((3 / 4 : ℝ)))
    (hL_fifth64 : 64 ≤ (Real.log (Y : ℝ)) ^ ((1 / 5 : ℝ)))
    (hmY_hi : (m_Y : ℝ) ≤ syrMu * (Real.log (Y : ℝ) - (Real.log (Y : ℝ)) ^ ((3 / 5 : ℝ))))
    (hmY_le_4L : (m_Y : ℝ) ≤ 4 * Real.log (Y : ℝ))
    (hdrift_hi : Real.log (Y : ℝ) - (m_Y : ℝ) * Real.log (4 / 3 : ℝ) ≤ (Real.log (Y : ℝ)) ^ ((3 / 5 : ℝ)) + 1)
    (hS_bd : |((syracuseVals m_Y M).sum : ℝ) - 2 * (m_Y : ℝ)| ≤ (Real.log (Y : ℝ)) ^ ((3 / 5 : ℝ)) / 4)
    (hno_early : ∀ j ≤ m_Y, Real.exp ((Real.log (Y : ℝ)) ^ ((3 / 5 : ℝ)) / 4) < (syracuseIter j M : ℝ))
    (hJ : JointTimedDescent N₀ 10 26 (syracuseIter m_Y M)) :
    ∃ k : ℕ, syracuseIter k M ≤ N₀ ∧
      (k : ℝ) ≤ syrMu * Real.log (M : ℝ) + (Real.log (M : ℝ)) ^ ((3 / 4 : ℝ)) ∧
      ((syracuseVals k M).sum : ℝ) ≤ compMu * Real.log (M : ℝ) + (Real.log (M : ℝ)) ^ ((3 / 4 : ℝ)) ∧
      (syracuseCollatzSteps k M : ℝ) ≤ collatzMu * Real.log (M : ℝ) + (Real.log (M : ℝ)) ^ ((3 / 4 : ℝ)) := by
  set L_Y : ℝ := Real.log (Y : ℝ)
  set L_1 : ℝ := L_Y ^ ((3 / 5 : ℝ))
  have hlogY_pos : 0 < L_Y := by linarith only [hlogY_10000]
  have hL1_pos : 0 < L_1 := Real.rpow_pos_of_pos hlogY_pos _
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by
    rcases Nat.eq_zero_or_pos Y with rfl | hp
    · dsimp only [L_Y] at hlogY_10000; simp at hlogY_10000; linarith
    · exact hp)
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hlogM_le : Real.log (M : ℝ) ≤ L_Y := Real.log_le_log hM_pos (by exact_mod_cast hM_le)
  have hlogM_ge_sub1 : L_Y - 1 ≤ Real.log (M : ℝ) := by
    have h1 : (Y : ℝ) / 2 < (M : ℝ) := by
      have : Y < 2 * M := by omega
      have hR : (Y : ℝ) < 2 * (M : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_div (ne_of_gt hY_pos) (by norm_num)] at h2
    linarith only [h2, log_two_lt_one_ab]
  have hlogM_rpow : 100 * L_1 ≤ (Real.log (M : ℝ)) ^ ((3 / 4 : ℝ)) :=
    le_trans hL1_100 (Real.rpow_le_rpow (by positivity) (by linarith only [hlogM_ge_sub1, hlogY_10000]) (by norm_num))
  rcases hJ with ⟨k₂, hk₂_N₀, hk₂_syr, hk₂_col⟩
  set M' : ℕ := syracuseIter m_Y M
  have hM'_pos : 1 ≤ M' := syracuseIter_pos (by omega) m_Y
  have hmaxM' : max (1 : ℝ) (M' : ℝ) = (M' : ℝ) := max_eq_right (by exact_mod_cast hM'_pos)
  rw [hmaxM'] at hk₂_syr hk₂_col
  have hlogM'_le : Real.log (M' : ℝ) ≤ 2 * L_1 := by
    have hap := (log_syracuseIter_approx (k := m_Y) hModd (Real.exp_pos (L_1 / 4))
      (fun j hj => le_of_lt (hno_early j (le_of_lt hj)))).2
    have herr1 : (m_Y : ℝ) / (3 * Real.exp (L_1 / 4)) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ L_1 / 4 by positivity) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have hsq : (L_1 / 4) ^ 2 / 2 ≤ Real.exp (L_1 / 4) := by
        have : 0 ≤ 1 + L_1 / 4 := by positivity
        linarith only [hsum, this]
      have hL1_sq : L_Y ≤ L_1 ^ 2 / 64 := by
        have h2' := mul_le_mul_of_nonneg_left hL_fifth64 (le_of_lt hlogY_pos)
        have hrew : L_Y * L_Y ^ ((1 / 5 : ℝ)) = L_1 ^ (2 : ℕ) := by
          dsimp only [L_1]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlogY_pos)]
          conv_lhs => arg 1; rw [← Real.rpow_one L_Y]
          rw [← Real.rpow_add hlogY_pos]; norm_num
        linarith only [h2', hrew]
      have h3eq : 3 * ((L_1 / 4) ^ 2 / 2) = 6 * (L_1 ^ 2 / 64) := by ring
      linarith only [hsq, hL1_sq, h3eq, hmY_le_4L, hlogY_pos]
    have hmul43 : (m_Y : ℝ) * Real.log (4 / 3 : ℝ) = 2 * (m_Y : ℝ) * Real.log 2 - (m_Y : ℝ) * Real.log 3 := by
      rw [log_four_thirds_eq_ab]; ring
    have hS_lo := (abs_le.mp hS_bd).1
    have hS_log2 : -(((syracuseVals m_Y M).sum : ℝ) - 2 * (m_Y : ℝ)) * Real.log 2 ≤ L_1 / 4 := by
      have h1 : -(((syracuseVals m_Y M).sum : ℝ) - 2 * (m_Y : ℝ)) ≤ L_1 / 4 := by linarith only [hS_lo]
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt log_two_pos_ab)
      have h3 := mul_le_mul_of_nonneg_left (le_of_lt log_two_lt_one_ab) (show 0 ≤ L_1 / 4 by positivity)
      linarith only [h2, h3]
    linarith only [hap, herr1, hlogM_le, hdrift_hi, hmul43, hS_log2, hL1_20,
      show -(((syracuseVals m_Y M).sum : ℝ) - 2 * (m_Y : ℝ)) * Real.log 2 =
        2 * (m_Y : ℝ) * Real.log 2 - ((syracuseVals m_Y M).sum : ℝ) * Real.log 2 by ring]
  have hS_up := (abs_le.mp hS_bd).2
  have hsyr4 : syrMu ≤ 4 := by
    unfold syrMu; rw [div_le_iff₀ log_four_thirds_pos_ab]; linarith only [log_four_thirds_gt_quarter_ab]
  refine ⟨k₂ + m_Y, by rwa [syracuseIter_add], ?_, ?_, ?_⟩
  · rw [Nat.cast_add]
    have h1 : (m_Y : ℝ) ≤ syrMu * Real.log (M : ℝ) + syrMu := by
      have := mul_le_mul_of_nonneg_left (show L_Y - L_1 ≤ Real.log (M : ℝ) + 1 by linarith only [hlogM_ge_sub1, hL1_pos]) (le_of_lt syrMu_pos)
      linarith only [hmY_hi, this]
    linarith only [h1, hk₂_syr, hlogM'_le, hsyr4, hL1_20, hlogM_rpow]
  · rw [Nat.add_comm k₂ m_Y, syracuseVals_sum_add, Nat.cast_add]
    have hval_le_col : ((syracuseVals k₂ M').sum : ℝ) ≤ (syracuseCollatzSteps k₂ M' : ℝ) := by
      rw [syracuseCollatzSteps_eq_add_sum_ab, Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) k₂]
    have hcomp_eq : 2 * syrMu = compMu := by unfold syrMu compMu; ring
    have h2mY : 2 * (m_Y : ℝ) ≤ compMu * Real.log (M : ℝ) + compMu := by
      have := mul_le_mul_of_nonneg_left (show L_Y - L_1 ≤ Real.log (M : ℝ) + 1 by linarith only [hlogM_ge_sub1, hL1_pos]) (le_of_lt compMu_pos)
      have h2 : 2 * (m_Y : ℝ) ≤ compMu * (L_Y - L_1) := by
        have hm := mul_le_mul_of_nonneg_left hmY_hi (by norm_num : (0 : ℝ) ≤ 2)
        rw [← hcomp_eq]; linarith only [hm]
      linarith only [h2, this]
    have hcomp8 : compMu ≤ 8 := by linarith only [hsyr4, hcomp_eq]
    linarith only [hS_up, h2mY, hval_le_col, hk₂_col, hlogM'_le, hcomp8, hL1_20, hlogM_rpow]
  · rw [syracuseCollatzSteps_add_ab, syracuseCollatzSteps_eq_add_sum_ab, Nat.cast_add, Nat.cast_add]
    have hcol_eq : 3 * syrMu = collatzMu := by unfold syrMu collatzMu; ring
    have h3mY : 3 * (m_Y : ℝ) ≤ collatzMu * Real.log (M : ℝ) + collatzMu := by
      have := mul_le_mul_of_nonneg_left (show L_Y - L_1 ≤ Real.log (M : ℝ) + 1 by linarith only [hlogM_ge_sub1, hL1_pos]) (le_of_lt collatzMu_pos)
      have h2 : 3 * (m_Y : ℝ) ≤ collatzMu * (L_Y - L_1) := by
        have hm := mul_le_mul_of_nonneg_left hmY_hi (by norm_num : (0 : ℝ) ≤ 3)
        rw [← hcol_eq]; linarith only [hm]
      linarith only [h2, this]
    have hcol12 : collatzMu ≤ 12 := by linarith only [hsyr4, hcol_eq]
    linarith only [hS_up, h3mY, hk₂_col, hlogM'_le, hcol12, hL1_20, hlogM_rpow]

/-- **Sublinear-Overshoot Joint Timed Descent (`probDyadicOddMod3_sublinear_timed_descent`)**:
For EVERY `η > 0`, there exist `N₀ ≥ 3` and `L_sub ≥ 400` such that for ALL `Y m' : ℕ` with
`L_sub ≤ Real.log (Y : ℝ)` and `m' ≤ ⌊Real.sqrt (min 1 (20 * tvBeta) * Real.log (Y : ℝ))⌋₊`,
and ALL `Z' : ZMod (3 ^ m')`, with probability `≥ 1 - η` on `dyadicOddMod3 Y m' Z'`, there exists
`k : ℕ` hitting `syracuseIter k M ≤ N₀` within `μ log M + (log M)^(3/4)` simultaneously for
Syracuse, Compressed Collatz, and Standard Collatz! -/
private theorem probDyadicOddMod3_sublinear_timed_descent {η : ℝ} (hη : 0 < η) :
    let ρ : ℝ := (1 / 5 : ℝ) * tvBeta
    ∃ (N₀ : ℕ) (L_sub : ℝ), 3 ≤ N₀ ∧ 400 ≤ L_sub ∧
      ∀ {Y m' : ℕ}, L_sub ≤ Real.log (Y : ℝ) →
        m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊ →
        ∀ Z' : ZMod (3 ^ m'),
          1 - η ≤ probDyadicOddMod3 Y m' Z' (fun M =>
            ∃ k : ℕ, syracuseIter k M ≤ N₀ ∧
              (k : ℝ) ≤ syrMu * Real.log (M : ℝ) + (Real.log (M : ℝ)) ^ ((3 / 4 : ℝ)) ∧
              ((syracuseVals k M).sum : ℝ) ≤ compMu * Real.log (M : ℝ) + (Real.log (M : ℝ)) ^ ((3 / 4 : ℝ)) ∧
              (syracuseCollatzSteps k M : ℝ) ≤ collatzMu * Real.log (M : ℝ) + (Real.log (M : ℝ)) ^ ((3 / 4 : ℝ))) := by
  set ρ : ℝ := (1 / 5 : ℝ) * tvBeta
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  have hρ0 : 0 < ρ := by positivity
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := by dsimp only [ρ]; linarith
  obtain ⟨N₀, L_3, hN₀_3, hL3_400, hphase3⟩ := probDyadicOddMod3_phase3_timed_descent_tail (η := η / 4) (by positivity)
  obtain ⟨D_1, L_01, C_1, hD1_pos, hL01_400, hC1_pos, hdyn1⟩ :=
    dynamic_pushforward_transfer_general 1 (by omega) hρ0 hρle
  obtain ⟨L_ed, hLed_10000, hed⟩ := probDyadicOddMod3_early_drop_three_fifths (η := η / 4) (by positivity)
  obtain ⟨L_rt, hLrt_400, hrt_bd⟩ := sqrt_mul_log_le_rpow_three_fifths
    (c := (1 / 4 : ℝ) / (D_1 + 1)) (by positivity)
  have hlog800_nn : 0 ≤ Real.log (800 / η + 2) :=
    Real.log_nonneg (by linarith only [show (0 : ℝ) < 800 / η by positivity])
  set L_pow_min : ℝ := max ((2 * max L_3 L_01 + 40) ^ (2 : ℕ)) ((200 * (2 : ℝ) ^ ((3 / 4 : ℝ))) ^ (20 : ℕ) + 1)
  set L_err1 : ℝ := (16 * C_1 / η + 2) ^ (2 : ℕ)
  set L_exp_min : ℝ := (4000 * (Real.log (800 / η + 2) + 20)) ^ (5 : ℕ) + 10000
  set L_sub : ℝ := max (max (max L_rt L_ed) L_pow_min) (max L_err1 L_exp_min)
  refine ⟨N₀, L_sub, hN₀_3, le_trans hLrt_400 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))), ?_⟩
  intro Y m' hlogY_ge hm' Z'
  set L_Y : ℝ := Real.log (Y : ℝ)
  set L_1 : ℝ := L_Y ^ ((3 / 5 : ℝ))
  set m_Y : ℕ := ⌊syrMu * (L_Y - L_1)⌋₊
  have hLrt_le : L_rt ≤ L_Y := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogY_ge))
  have hLed_le : L_ed ≤ L_Y := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogY_ge))
  have hLpow_le : L_pow_min ≤ L_Y := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogY_ge)
  have hLerr1_le : L_err1 ≤ L_Y := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlogY_ge)
  have hLexp_le : L_exp_min ≤ L_Y := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogY_ge)
  have hlogY_10000 : 10000 ≤ L_Y := le_trans hLed_10000 hLed_le
  have hlogY_pos : 0 < L_Y := by linarith only [hlogY_10000]
  have hL1_pos : 0 < L_1 := Real.rpow_pos_of_pos hlogY_pos _
  have hL1_ge_sqrt : Real.sqrt L_Y ≤ L_1 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogY_10000]) (by norm_num)
  have hL1_ge_req : 2 * max L_3 L_01 + 40 ≤ L_1 := by
    have h1 : (2 * max L_3 L_01 + 40) ^ (2 : ℕ) ≤ L_Y := le_trans (le_max_left _ _) hLpow_le
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by have : (400 : ℝ) ≤ max L_3 L_01 := le_trans hL3_400 (le_max_left _ _); linarith only [this])] at h2
    exact le_trans h2 hL1_ge_sqrt
  have hL1_le_half : L_1 ≤ (1 / 2 : ℝ) * L_Y := by
    have h1 : (2 : ℝ) ≤ L_Y ^ ((2 / 5 : ℝ)) := by
      have h2 : (2 : ℝ) ^ (5 : ℕ) ≤ L_Y ^ (2 : ℕ) := by nlinarith only [hlogY_10000]
      have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h3
      norm_num at h3; exact h3
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hL1_pos)
    have hrew : L_1 * L_Y ^ ((2 / 5 : ℝ)) = L_Y := by dsimp only [L_1]; rw [← Real.rpow_add hlogY_pos]; norm_num
    linarith only [hmul, hrew]
  have hL1_100 : 100 * L_1 ≤ (L_Y / 2) ^ ((3 / 4 : ℝ)) := by
    have h1 : (200 * (2 : ℝ) ^ ((3 / 4 : ℝ))) ^ (20 : ℕ) ≤ L_Y := by
      have := le_trans (le_max_right _ _) hLpow_le; linarith only [this]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2
    have h3 : (200 * (2 : ℝ) ^ ((3 / 4 : ℝ))) ≤ L_Y ^ ((3 / 20 : ℝ)) :=
      le_trans h2 (Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogY_10000]) (by norm_num))
    have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hL1_pos)
    have hrew1 : L_1 * L_Y ^ ((3 / 20 : ℝ)) = L_Y ^ ((3 / 4 : ℝ)) := by dsimp only [L_1]; rw [← Real.rpow_add hlogY_pos]; norm_num
    have hdiv : (L_Y / 2) ^ ((3 / 4 : ℝ)) = L_Y ^ ((3 / 4 : ℝ)) / (2 : ℝ) ^ ((3 / 4 : ℝ)) :=
      Real.div_rpow (le_of_lt hlogY_pos) (by norm_num) _
    rw [hdiv, le_div_iff₀ (by positivity)]
    have hrew2 : 100 * L_1 * (2 : ℝ) ^ ((3 / 4 : ℝ)) ≤ L_1 * (200 * (2 : ℝ) ^ ((3 / 4 : ℝ))) := by
      have : 0 ≤ L_1 * (2 : ℝ) ^ ((3 / 4 : ℝ)) := by positivity
      linarith only [this]
    linarith only [h4, hrew1, hrew2]
  have hL_fifth : 4000 * (Real.log (800 / η + 2) + 20) ≤ L_Y ^ ((1 / 5 : ℝ)) := by
    have h1 : (4000 * (Real.log (800 / η + 2) + 20)) ^ (5 : ℕ) ≤ L_Y := by dsimp only [L_exp_min] at hLexp_le; linarith only [hLexp_le]
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
  have hmY_hi : (m_Y : ℝ) ≤ syrMu * (L_Y - L_1) :=
    Nat.floor_le (mul_nonneg (le_of_lt syrMu_pos) (by linarith only [hL1_le_half, hlogY_pos]))
  have hmY_lo : syrMu * (L_Y - L_1) - 1 ≤ (m_Y : ℝ) := by
    have := Nat.lt_floor_add_one (syrMu * (L_Y - L_1)); dsimp only [m_Y]; linarith only [this]
  have hmY_le_4L : (m_Y : ℝ) ≤ 4 * L_Y := by
    have hsyr4 : syrMu ≤ 4 := by
      unfold syrMu; rw [div_le_iff₀ log_four_thirds_pos_ab]; linarith only [log_four_thirds_gt_quarter_ab]
    have h1 := mul_le_mul_of_nonneg_right hsyr4 (show 0 ≤ L_Y - L_1 by linarith only [hL1_le_half, hlogY_pos])
    linarith only [hmY_hi, h1, hL1_pos]
  have hmY_ge_ρ : ρ * L_Y ≤ (m_Y : ℝ) := by
    have hsyr1 : (1 : ℝ) ≤ syrMu := by unfold syrMu; rw [one_le_div log_four_thirds_pos_ab]; exact le_of_lt log_four_thirds_lt_one_ab
    have hρ_le_qtr : ρ ≤ 1 / 4 := by have htb := tvBeta_bounds_ab.2; dsimp only [ρ]; linarith only [htb]
    have h1 := mul_le_mul_of_nonneg_right hsyr1 (show 0 ≤ L_Y - L_1 by linarith only [hL1_le_half, hlogY_pos])
    have h2 := mul_le_mul_of_nonneg_right hρ_le_qtr (le_of_lt hlogY_pos)
    linarith only [hmY_lo, h1, h2, hL1_le_half, hlogY_10000]
  have hmY_1 : 1 ≤ m_Y := by
    have h1 : (1 : ℝ) ≤ (m_Y : ℝ) := by
      have hsyr1 : (1 : ℝ) ≤ syrMu := by unfold syrMu; rw [one_le_div log_four_thirds_pos_ab]; exact le_of_lt log_four_thirds_lt_one_ab
      have h2 := mul_le_mul_of_nonneg_right hsyr1 (show 0 ≤ L_Y - L_1 by linarith only [hL1_le_half, hlogY_pos])
      linarith only [hmY_lo, h2, hL1_le_half, hlogY_10000]
    exact_mod_cast h1
  have hdrift_lo : L_1 ≤ L_Y - (m_Y : ℝ) * Real.log (4 / 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hmY_hi (le_of_lt log_four_thirds_pos_ab)
    have hrew : syrMu * (L_Y - L_1) * Real.log (4 / 3 : ℝ) = L_Y - L_1 := by
      unfold syrMu; field_simp [ne_of_gt log_four_thirds_pos_ab]
    linarith only [h1, hrew]
  have hdrift_hi : L_Y - (m_Y : ℝ) * Real.log (4 / 3 : ℝ) ≤ L_1 + 1 := by
    have h1 := mul_le_mul_of_nonneg_right hmY_lo (le_of_lt log_four_thirds_pos_ab)
    have hrew : (syrMu * (L_Y - L_1) - 1) * Real.log (4 / 3 : ℝ) = L_Y - L_1 - Real.log (4 / 3 : ℝ) := by
      unfold syrMu; field_simp [ne_of_gt log_four_thirds_pos_ab]
    linarith only [h1, hrew, log_four_thirds_lt_one_ab]
  have hEarly : probDyadicOddMod3 Y m' Z' (fun M => ∃ j ≤ m_Y, (syracuseIter j M : ℝ) ≤ Real.exp (L_1 / 4)) ≤ η / 4 :=
    hed hLed_le hm' Z'
  -- Pushforward `G S M' :≡ |S - 2 m_Y| ≤ L_1 / 4 ∧ JointTimedDescent N₀ 10 26 M'`!
  let G : ℕ → ℕ → Prop := fun S M' => |(S : ℝ) - 2 * (m_Y : ℝ)| ≤ L_1 / 4 ∧ JointTimedDescent N₀ 10 26 M'
  let v : ℕ → ℝ := fun S => if |(S : ℝ) - 2 * (m_Y : ℝ)| ≤ L_1 / 4 then 1 else 0
  have hLcur1 : L_01 ≤ L_1 / 2 := by have := le_max_right L_3 L_01; linarith only [hL1_ge_req, this]
  have hslack1 : L_1 / 2 + D_1 * Real.sqrt (L_Y * Real.log L_Y) ≤ L_Y - (m_Y : ℝ) * Real.log (4 / 3 : ℝ) := by
    have h1 := hrt_bd L_Y hLrt_le
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D_1 + 1 by positivity)
    have hrew : (D_1 + 1) * ((1 / 4 : ℝ) / (D_1 + 1) * L_1) = (1 / 4 : ℝ) * L_1 := by
      field_simp [show D_1 + 1 ≠ 0 by positivity]
    have hnn : 0 ≤ Real.sqrt (L_Y * Real.log L_Y) := Real.sqrt_nonneg _
    linarith only [hdrift_lo, h2, hrew, hnn, hL1_pos]
  have hdyn_bd := hdyn1 hLcur1 hslack1 (Or.inr hmY_ge_ρ) hm' Z' G v (η / 4)
    (fun S => by dsimp only [v]; split_ifs <;> norm_num) (by positivity)
    (fun W mW ZW S hW_lo _ hmW => by
      have hlogW_L3 : L_3 ≤ Real.log (W : ℝ) := by
        have := le_max_left L_3 L_01; linarith only [hW_lo, hL1_ge_req, this]
      have hmW_sqrt : mW ≤ ⌊Real.sqrt (Real.log (W : ℝ))⌋₊ :=
        le_trans hmW (Nat.floor_mono (Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_right (min_le_left 1 (100 * ρ)) (show 0 ≤ Real.log (W : ℝ) by linarith only [hlogW_L3, hL3_400])
          linarith only [this])))
      by_cases hS : |(S : ℝ) - 2 * (m_Y : ℝ)| ≤ L_1 / 4
      · dsimp only [G, v]; simp only [hS, true_and, ↓reduceIte]
        have hph := hphase3 hlogW_L3 hmW_sqrt ZW
        have hle1 := probDyadicOddMod3_le_one W mW ZW (fun M' => JointTimedDescent N₀ 10 26 M')
        have hsum1 := probDyadicOddMod3_add_compl_ab (le_trans hL3_400 hlogW_L3) hmW_sqrt ZW
          (fun M' => JointTimedDescent N₀ 10 26 M')
        rw [abs_le]; constructor <;> linarith only [hph, hle1, hsum1]
      · dsimp only [G, v]; simp only [hS, false_and, ↓reduceIte, sub_zero]
        rw [probDyadicOddMod3_const_prop_ab (le_trans hL3_400 hlogW_L3) hmW_sqrt ZW False]
        simp only [↓reduceIte, abs_zero]; positivity)
  have hv_exp : syrSumExp m_Y v = 1 - syrSumLaw m_Y (fun S => L_1 / 4 < |(S : ℝ) - 2 * (m_Y : ℝ)|) := by
    have h1 : syrSumExp m_Y v = syrSumLaw m_Y (fun S => |(S : ℝ) - 2 * (m_Y : ℝ)| ≤ L_1 / 4) := by
      convert syrSumExp_indicator m_Y (fun S => |(S : ℝ) - 2 * (m_Y : ℝ)| ≤ L_1 / 4)
    rw [h1]
    have hcompl := syrSumLaw_add_compl m_Y (fun S => |(S : ℝ) - 2 * (m_Y : ℝ)| ≤ L_1 / 4)
    have heq : syrSumLaw m_Y (fun S => ¬ |(S : ℝ) - 2 * (m_Y : ℝ)| ≤ L_1 / 4) =
        syrSumLaw m_Y (fun S => L_1 / 4 < |(S : ℝ) - 2 * (m_Y : ℝ)|) := by
      apply syrSumLaw_congr; intro S; exact not_le
    linarith only [hcompl, heq]
  have hch_v : syrSumLaw m_Y (fun S => L_1 / 4 < |(S : ℝ) - 2 * (m_Y : ℝ)|) ≤ η / 4 := by
    have h1 := syrSumLaw_two_sided_chernoff_ab hmY_1 (by positivity : 0 ≤ L_1 / 4)
    have he1 : (L_1 / 4) ^ 2 / (12 * (m_Y : ℝ)) ≥ L_Y ^ ((1 / 5 : ℝ)) / 800 := by
      have h2 : (L_1 / 4) ^ 2 / (12 * (4 * L_Y)) ≤ (L_1 / 4) ^ 2 / (12 * (m_Y : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (mul_le_mul_of_nonneg_left hmY_le_4L (by norm_num))
      have hrew : (L_1 / 4) ^ 2 / (12 * (4 * L_Y)) = L_Y ^ ((1 / 5 : ℝ)) / 768 := by
        dsimp only [L_1]
        have hsq : (L_Y ^ ((3 / 5 : ℝ))) ^ (2 : ℕ) = L_Y ^ ((6 / 5 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hlogY_pos)]; norm_num
        have hdiv : L_Y ^ ((6 / 5 : ℝ)) / L_Y = L_Y ^ ((1 / 5 : ℝ)) := by
          rw [div_eq_mul_inv, show L_Y⁻¹ = L_Y ^ (-(1 : ℝ)) from (Real.rpow_neg_one _).symm,
            ← Real.rpow_add hlogY_pos]; norm_num
        rw [div_pow, hsq]; field_simp [ne_of_gt hlogY_pos]
        linarith only [show L_Y ^ ((6 / 5 : ℝ)) = L_Y ^ ((1 / 5 : ℝ)) * L_Y from (div_eq_iff (ne_of_gt hlogY_pos)).mp hdiv]
      linarith only [h2, hrew, Real.rpow_pos_of_pos hlogY_pos (1 / 5 : ℝ)]
    have he2 : (L_1 / 4) / 6 ≥ L_Y ^ ((1 / 5 : ℝ)) / 800 := by
      have h1' : L_Y ^ ((1 / 5 : ℝ)) ≤ L_1 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogY_10000]) (by norm_num)
      linarith only [h1', Real.rpow_pos_of_pos hlogY_pos (1 / 5 : ℝ)]
    have hexp_le : Real.exp (-(L_Y ^ ((1 / 5 : ℝ)) / 800)) ≤ η / 16 := by
      have hlog_le : Real.log (800 / η + 2) ≤ L_Y ^ ((1 / 5 : ℝ)) / 800 := by linarith only [hL_fifth, hlog800_nn]
      have h2 := Real.exp_le_exp.mpr (show -(L_Y ^ ((1 / 5 : ℝ)) / 800) ≤ -Real.log (800 / η + 2) by linarith only [hlog_le])
      rw [Real.exp_neg (Real.log (800 / η + 2)), Real.exp_log (by positivity)] at h2
      have hinv : (800 / η + 2)⁻¹ ≤ η / 16 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have : (800 / η) * (η / 16) = 50 := by field_simp [ne_of_gt hη]; norm_num
        nlinarith only [this, hη]
      exact le_trans h2 hinv
    linarith only [h1, Real.exp_le_exp.mpr (show -((L_1 / 4) ^ 2 / (12 * (m_Y : ℝ))) ≤ -(L_Y ^ ((1 / 5 : ℝ)) / 800) by linarith only [he1]),
      Real.exp_le_exp.mpr (show -((L_1 / 4) / 6) ≤ -(L_Y ^ ((1 / 5 : ℝ)) / 800) by linarith only [he2]), hexp_le]
  have hC1_le : C_1 * (L_1 / 2) ^ (-(1 : ℝ)) ≤ η / 4 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h2 := Real.sqrt_le_sqrt hLerr1_le
    rw [Real.sqrt_sq (by positivity)] at h2
    have h3 : 16 * C_1 / η + 2 ≤ L_1 := le_trans h2 hL1_ge_sqrt
    have h4 : C_1 ≤ (η / 4) * ((16 * C_1 / η + 2) / 2) := by
      have : (η / 4) * ((16 * C_1 / η) / 2) = 2 * C_1 := by field_simp [ne_of_gt hη]; ring
      nlinarith only [this, hC1_pos, hη]
    have h5 := mul_le_mul_of_nonneg_left (show (16 * C_1 / η + 2) / 2 ≤ L_1 / 2 by linarith only [h3]) (show 0 ≤ η / 4 by positivity)
    linarith only [h4, h5]
  have hG_ge : 1 - (3 / 4 : ℝ) * η ≤ probDyadicOddMod3 Y m' Z' (fun M => G (syracuseVals m_Y M).sum (syracuseIter m_Y M)) := by
    have hlo := (abs_le.mp hdyn_bd).1
    rw [Nat.cast_one, hv_exp] at hlo
    linarith only [hlo, hch_v, hC1_le]
  have hL1_20 : 20 ≤ L_1 := by
    have := le_trans hL3_400 (le_max_left L_3 L_01); linarith only [hL1_ge_req, this]
  have hsub_add := probDyadicOddMod3_le_add_ab (X := Y) (m₀ := m') (Z₀ := Z')
    (P := fun M => G (syracuseVals m_Y M).sum (syracuseIter m_Y M))
    (Q := fun M => ∃ k : ℕ, syracuseIter k M ≤ N₀ ∧
      (k : ℝ) ≤ syrMu * Real.log (M : ℝ) + (Real.log (M : ℝ)) ^ ((3 / 4 : ℝ)) ∧
      ((syracuseVals k M).sum : ℝ) ≤ compMu * Real.log (M : ℝ) + (Real.log (M : ℝ)) ^ ((3 / 4 : ℝ)) ∧
      (syracuseCollatzSteps k M : ℝ) ≤ collatzMu * Real.log (M : ℝ) + (Real.log (M : ℝ)) ^ ((3 / 4 : ℝ)))
    (R := fun M => ∃ j ≤ m_Y, (syracuseIter j M : ℝ) ≤ Real.exp (L_1 / 4))
    (fun M hM hGM => by
      by_cases hearly : ∃ j ≤ m_Y, (syracuseIter j M : ℝ) ≤ Real.exp (L_1 / 4)
      · exact Or.inr hearly
      · left; push Not at hearly
        exact sublinear_pointwise_finish (Finset.mem_filter.mp hM).2.1
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hM).1).1
          (Finset.mem_Ioc.mp (Finset.mem_filter.mp hM).1).2
          hlogY_10000 hL1_20 hL1_le_half hL1_100 (by linarith only [hL_fifth, hlog800_nn])
          hmY_hi hmY_le_4L hdrift_hi hGM.1 hearly hGM.2)
  linarith only [hG_ge, hEarly, hsub_add]

end SublinearTimedDescent


/-!
## 3. Dyadic Zero-`ε`-Gap Lagarias–Weiss CLT (`dyadicOddMod3 X 0 0`)
-/

section DyadicZeroEpsCLT

private theorem gaussianCDF_lipschitz_one (x y : ℝ) :
    |gaussianCDF x - gaussianCDF y| ≤ |x - y| := by
  have h1 := gaussianCDF_lipschitz x y
  have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    have := Real.sqrt_le_sqrt h2; rwa [Real.sqrt_one] at this
  have hinv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by linarith only [hpi])]; exact hpi
  have h2 := mul_le_mul_of_nonneg_right hinv (abs_nonneg (x - y))
  linarith only [h1, h2]

private theorem log_six_eq_ab : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

private theorem syrMu_comp_ident_ab :
    compMu * Real.log 2 - 1 = syrMu * Real.log 3 := by
  unfold compMu syrMu
  have h43 : Real.log (4 / 3 : ℝ) ≠ 0 := ne_of_gt log_four_thirds_pos_ab
  have heq : 2 * Real.log 2 - Real.log (4 / 3 : ℝ) = Real.log 3 := by linarith only [log_four_thirds_eq_ab]
  field_simp [h43]; linarith only [heq]

private theorem syrSigma_comp_ident_ab :
    compSigma * Real.log 2 = syrSigma * Real.log 3 := by
  unfold compSigma syrSigma
  have h43 : Real.log (4 / 3 : ℝ) ≠ 0 := ne_of_gt log_four_thirds_pos_ab
  have hrt : Real.sqrt (Real.log (4 / 3 : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr log_four_thirds_pos_ab)
  field_simp [h43, hrt]

private theorem syrMu_collatz_ident_ab :
    collatzMu * Real.log 2 - 1 = syrMu * Real.log 6 := by
  unfold collatzMu syrMu
  have h43 : Real.log (4 / 3 : ℝ) ≠ 0 := ne_of_gt log_four_thirds_pos_ab
  have heq : 3 * Real.log 2 - Real.log (4 / 3 : ℝ) = Real.log 6 := by
    linarith only [log_four_thirds_eq_ab, log_six_eq_ab]
  field_simp [h43]; linarith only [heq]

private theorem syrSigma_collatz_ident_ab :
    collatzSigma * Real.log 2 = syrSigma * Real.log 6 := by
  unfold collatzSigma syrSigma
  have h43 : Real.log (4 / 3 : ℝ) ≠ 0 := ne_of_gt log_four_thirds_pos_ab
  have hrt : Real.sqrt (Real.log (4 / 3 : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr log_four_thirds_pos_ab)
  field_simp [h43, hrt]

private theorem sqrt_two_syrMu_mul_syr {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (2 * (syrMu * x)) * (Real.log 2 / Real.log (4 / 3 : ℝ)) = syrSigma * Real.sqrt x := by
  have h43 : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_ab
  have hrt43 : 0 < Real.sqrt (Real.log (4 / 3 : ℝ)) := Real.sqrt_pos.mpr h43
  unfold syrSigma syrMu
  have h1 : Real.sqrt (2 * (1 / Real.log (4 / 3 : ℝ) * x)) =
      Real.sqrt 2 * Real.sqrt x / Real.sqrt (Real.log (4 / 3 : ℝ)) := by
    rw [show 2 * (1 / Real.log (4 / 3 : ℝ) * x) = (2 * x) / Real.log (4 / 3 : ℝ) by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
  rw [h1]; field_simp [ne_of_gt h43, ne_of_gt hrt43]

private theorem sqrt_two_syrMu_mul_comp {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (2 * (syrMu * x)) * (Real.log 3 / Real.log (4 / 3 : ℝ)) = compSigma * Real.sqrt x := by
  have h1 := sqrt_two_syrMu_mul_syr hx
  have h2 := syrSigma_comp_ident_ab
  have hl2 : Real.log 2 ≠ 0 := ne_of_gt log_two_pos_ab
  have h43 : Real.log (4 / 3 : ℝ) ≠ 0 := ne_of_gt log_four_thirds_pos_ab
  have hmul : Real.sqrt (2 * (syrMu * x)) * (Real.log 2 / Real.log (4 / 3 : ℝ)) * Real.log 3 =
      syrSigma * Real.sqrt x * Real.log 3 := by rw [h1]
  have hmul2 : compSigma * Real.sqrt x * Real.log 2 = syrSigma * Real.sqrt x * Real.log 3 := by
    calc compSigma * Real.sqrt x * Real.log 2 = (compSigma * Real.log 2) * Real.sqrt x := by ring
      _ = (syrSigma * Real.log 3) * Real.sqrt x := by rw [h2]
      _ = syrSigma * Real.sqrt x * Real.log 3 := by ring
  have hmul3 : Real.sqrt (2 * (syrMu * x)) * (Real.log 3 / Real.log (4 / 3 : ℝ)) * Real.log 2 =
      compSigma * Real.sqrt x * Real.log 2 := by
    rw [hmul2, ← hmul]; ring
  exact mul_right_cancel₀ hl2 hmul3

private theorem sqrt_two_syrMu_mul_collatz {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (2 * (syrMu * x)) * (Real.log 6 / Real.log (4 / 3 : ℝ)) = collatzSigma * Real.sqrt x := by
  have h1 := sqrt_two_syrMu_mul_syr hx
  have h2 := syrSigma_collatz_ident_ab
  have hl2 : Real.log 2 ≠ 0 := ne_of_gt log_two_pos_ab
  have hmul : Real.sqrt (2 * (syrMu * x)) * (Real.log 2 / Real.log (4 / 3 : ℝ)) * Real.log 6 =
      syrSigma * Real.sqrt x * Real.log 6 := by rw [h1]
  have hmul2 : collatzSigma * Real.sqrt x * Real.log 2 = syrSigma * Real.sqrt x * Real.log 6 := by
    calc collatzSigma * Real.sqrt x * Real.log 2 = (collatzSigma * Real.log 2) * Real.sqrt x := by ring
      _ = (syrSigma * Real.log 6) * Real.sqrt x := by rw [h2]
      _ = syrSigma * Real.sqrt x * Real.log 6 := by ring
  have hmul3 : Real.sqrt (2 * (syrMu * x)) * (Real.log 6 / Real.log (4 / 3 : ℝ)) * Real.log 2 =
      collatzSigma * Real.sqrt x * Real.log 2 := by
    rw [hmul2, ← hmul]; ring
  exact mul_right_cancel₀ hl2 hmul3

/-- Two-sided Berry–Esseen bound for the upper tail `2 m - u √(2 m) ≤ S` of `syrSumLaw m`. -/
private theorem syrSumLaw_ge_berry_esseen_ab :
    ∃ C_BE : ℝ, 0 < C_BE ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ u : ℝ,
        |syrSumLaw m (fun S => 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ)) ≤ (S : ℝ)) - gaussianCDF u| ≤
          C_BE / Real.sqrt (m : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hBE⟩ := syrSumLaw_berry_esseen
  refine ⟨C₀ + 1, by positivity, fun {m} hm u => ?_⟩
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hrt2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hlo : gaussianCDF u - (C₀ + 1) / Real.sqrt (m : ℝ) ≤
      syrSumLaw m (fun S => 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ)) ≤ (S : ℝ)) := by
    have hcompl := syrSumLaw_add_compl m (fun S => 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ)) ≤ (S : ℝ))
    have hmono : syrSumLaw m (fun S => ¬ (2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ)) ≤ (S : ℝ))) ≤
        syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + (-u) * Real.sqrt (2 * (m : ℝ))) := by
      apply syrSumLaw_mono; intro S hS; push Not at hS; linarith only [hS]
    have hbe := (abs_le.mp (hBE hm (-u))).2
    have hneg := gaussianCDF_neg u
    have hinv_nn : 0 ≤ 1 / Real.sqrt (m : ℝ) := by positivity
    linarith only [hcompl, hmono, hbe, hneg, hinv_nn,
      show (C₀ + 1) / Real.sqrt (m : ℝ) = C₀ / Real.sqrt (m : ℝ) + 1 / Real.sqrt (m : ℝ) by ring]
  have hhi : syrSumLaw m (fun S => 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ)) ≤ (S : ℝ)) ≤
      gaussianCDF u + (C₀ + 1) / Real.sqrt (m : ℝ) := by
    set u' : ℝ := u + 1 / Real.sqrt (m : ℝ)
    have hcompl := syrSumLaw_add_compl m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + (-u') * Real.sqrt (2 * (m : ℝ)))
    have hmono : syrSumLaw m (fun S => 2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ)) ≤ (S : ℝ)) ≤
        syrSumLaw m (fun S => ¬ ((S : ℝ) ≤ 2 * (m : ℝ) + (-u') * Real.sqrt (2 * (m : ℝ)))) := by
      apply syrSumLaw_mono; intro S hS; push Not
      have hdiff : (1 / Real.sqrt (m : ℝ)) * Real.sqrt (2 * (m : ℝ)) > 0 := by positivity
      dsimp only [u']
      linarith only [hS, hdiff,
        show 2 * (m : ℝ) + -(u + 1 / Real.sqrt (m : ℝ)) * Real.sqrt (2 * (m : ℝ)) =
          2 * (m : ℝ) - u * Real.sqrt (2 * (m : ℝ)) - (1 / Real.sqrt (m : ℝ)) * Real.sqrt (2 * (m : ℝ)) by ring]
    have hbe := (abs_le.mp (hBE hm (-u'))).1
    have hneg := gaussianCDF_neg u'
    have hlip := (abs_le.mp (gaussianCDF_lipschitz_one u' u)).2
    have habs : |u' - u| = 1 / Real.sqrt (m : ℝ) := by
      dsimp only [u']; rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    rw [habs] at hlip
    linarith only [hcompl, hmono, hbe, hneg, hlip,
      show (C₀ + 1) / Real.sqrt (m : ℝ) = C₀ / Real.sqrt (m : ℝ) + 1 / Real.sqrt (m : ℝ) by ring]
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Factored deterministic pointwise assembly for the Phase-1 LOWER BOUND (`joint_almost_bounded_clt_dyadic_lower`). -/
private theorem phase1_lower_pointwise_ab {X N m₁ N₀ : ℕ} {t δ : ℝ} {f : ℕ → ℝ}
    (hModd : Odd N) (hN_gt : X / 2 < N) (hN_le : N ≤ X) (hN_f : (N₀ : ℝ) ≤ f N)
    (hδ : 0 < δ) (hlogX_10000 : 10000 ≤ Real.log (X : ℝ))
    (hL1_20 : 20 ≤ (Real.log (X : ℝ)) ^ ((3 / 5 : ℝ)))
    (hL1_le_half : (Real.log (X : ℝ)) ^ ((3 / 5 : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (X : ℝ))
    (hL_fifth64 : 64 ≤ (Real.log (X : ℝ)) ^ ((1 / 5 : ℝ)))
    (hm1_hi : (m₁ : ℝ) ≤ syrMu * (Real.log (X : ℝ) - (Real.log (X : ℝ)) ^ ((3 / 5 : ℝ))))
    (hm1_lo : syrMu * (Real.log (X : ℝ) - (Real.log (X : ℝ)) ^ ((3 / 5 : ℝ))) - 1 ≤ (m₁ : ℝ))
    (hm1_le_4L : (m₁ : ℝ) ≤ 4 * Real.log (X : ℝ))
    (hdrift_hi : Real.log (X : ℝ) - (m₁ : ℝ) * Real.log (4 / 3 : ℝ) ≤ (Real.log (X : ℝ)) ^ ((3 / 5 : ℝ)) + 1)
    (hsmall_fluct : (|t| + δ + 1) * 4 * Real.sqrt (Real.log (X : ℝ)) + 4 ≤ (Real.log (X : ℝ)) ^ ((3 / 5 : ℝ)))
    (hsmall_err : (2 * (Real.log (X : ℝ)) ^ ((3 / 5 : ℝ))) ^ ((3 / 4 : ℝ)) +
        (|t| + δ + 1) * 200 * (Real.log (X : ℝ)) ^ ((1 / 10 : ℝ)) + 100 ≤
        (δ / 2) * min syrSigma (min compSigma collatzSigma) * Real.sqrt (Real.log (X : ℝ) / 2))
    (hS_ge : 2 * (m₁ : ℝ) - (t - δ / 2) * Real.sqrt (2 * (m₁ : ℝ)) ≤ ((syracuseVals m₁ N).sum : ℝ))
    (hno_early : ∀ j ≤ m₁, Real.exp ((Real.log (X : ℝ)) ^ ((3 / 5 : ℝ)) / 4) < (syracuseIter j N : ℝ))
    (hsub : ∃ k : ℕ, syracuseIter k (syracuseIter m₁ N) ≤ N₀ ∧
      (k : ℝ) ≤ syrMu * Real.log (syracuseIter m₁ N : ℝ) + (Real.log (syracuseIter m₁ N : ℝ)) ^ ((3 / 4 : ℝ)) ∧
      ((syracuseVals k (syracuseIter m₁ N)).sum : ℝ) ≤
        compMu * Real.log (syracuseIter m₁ N : ℝ) + (Real.log (syracuseIter m₁ N : ℝ)) ^ ((3 / 4 : ℝ)) ∧
      (syracuseCollatzSteps k (syracuseIter m₁ N) : ℝ) ≤
        collatzMu * Real.log (syracuseIter m₁ N : ℝ) + (Real.log (syracuseIter m₁ N : ℝ)) ^ ((3 / 4 : ℝ))) :
    (∃ j : ℕ, (j : ℝ) ≤ syrMu * Real.log (N : ℝ) + t * syrSigma * Real.sqrt (Real.log (N : ℝ)) ∧
      (syracuseIter j N : ℝ) ≤ f N) ∧
    (∃ k : ℕ, (k : ℝ) ≤ compMu * Real.log (N : ℝ) + t * compSigma * Real.sqrt (Real.log (N : ℝ)) ∧
      (compIter k N : ℝ) ≤ f N) ∧
    (∃ k : ℕ, (k : ℝ) ≤ collatzMu * Real.log (N : ℝ) + t * collatzSigma * Real.sqrt (Real.log (N : ℝ)) ∧
      (collatzIter k N : ℝ) ≤ f N) := by
  set L : ℝ := Real.log (X : ℝ)
  set L_1 : ℝ := L ^ ((3 / 5 : ℝ))
  have hL_pos : 0 < L := by linarith only [hlogX_10000]
  have hL1_pos : 0 < L_1 := Real.rpow_pos_of_pos hL_pos _
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by
    rcases Nat.eq_zero_or_pos X with rfl | hp
    · dsimp only [L] at hlogX_10000; simp at hlogX_10000; linarith
    · exact hp)
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNmod : N % 2 = 1 := Nat.odd_iff.mp hModd
  have hlogN_le : Real.log (N : ℝ) ≤ L := Real.log_le_log hN_pos (by exact_mod_cast hN_le)
  have hlogN_ge_sub1 : L - 1 ≤ Real.log (N : ℝ) := by
    have h1 : (X : ℝ) / 2 < (N : ℝ) := by
      have : X < 2 * N := by omega
      have hR : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_div (ne_of_gt hX_pos) (by norm_num)] at h2
    linarith only [h2, log_two_lt_one_ab]
  have hlogN_half : L / 2 ≤ Real.log (N : ℝ) := by linarith only [hlogN_ge_sub1, hlogX_10000]
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_half, hlogX_10000]
  -- Bound `log M ≤ log N + m₁ log 3 - S log 2 + 1` via `log_syracuseIter_approx`, and `log M ≤ 2 * L_1`!
  set M : ℕ := syracuseIter m₁ N
  set S : ℕ := (syracuseVals m₁ N).sum
  have hM1 : 1 ≤ M := syracuseIter_pos (by omega) m₁
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  have hlogM_lin : Real.log (M : ℝ) ≤ Real.log (N : ℝ) + (m₁ : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 + 1 := by
    have hap := (log_syracuseIter_approx (k := m₁) hModd (Real.exp_pos (L_1 / 4))
      (fun j hj => le_of_lt (hno_early j (le_of_lt hj)))).2
    have herr1 : (m₁ : ℝ) / (3 * Real.exp (L_1 / 4)) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ L_1 / 4 by positivity) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have hsq : (L_1 / 4) ^ 2 / 2 ≤ Real.exp (L_1 / 4) := by
        have : 0 ≤ 1 + L_1 / 4 := by positivity
        linarith only [hsum, this]
      have hL1_sq : L ≤ L_1 ^ 2 / 64 := by
        have h2' := mul_le_mul_of_nonneg_left hL_fifth64 (le_of_lt hL_pos)
        have hrew : L * L ^ ((1 / 5 : ℝ)) = L_1 ^ (2 : ℕ) := by
          dsimp only [L_1]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL_pos)]
          conv_lhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos]; norm_num
        linarith only [h2', hrew]
      have h3eq : 3 * ((L_1 / 4) ^ 2 / 2) = 6 * (L_1 ^ 2 / 64) := by ring
      linarith only [hsq, hL1_sq, h3eq, hm1_le_4L, hL_pos]
    linarith only [hap, herr1]
  have hrt2m1_le : Real.sqrt (2 * (m₁ : ℝ)) ≤ 4 * Real.sqrt L := by
    have h1 : 2 * (m₁ : ℝ) ≤ 16 * L := by linarith only [hm1_le_4L, hL_pos]
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at h2
    exact h2
  have hlogM_le_2L1 : Real.log (M : ℝ) ≤ 2 * L_1 := by
    have hmul43 : (m₁ : ℝ) * Real.log (4 / 3 : ℝ) = 2 * (m₁ : ℝ) * Real.log 2 - (m₁ : ℝ) * Real.log 3 := by
      rw [log_four_thirds_eq_ab]; ring
    have hdev : -(((S : ℝ) - 2 * (m₁ : ℝ))) * Real.log 2 ≤ (|t| + δ + 1) * 4 * Real.sqrt L := by
      have h1 : -(((S : ℝ) - 2 * (m₁ : ℝ))) ≤ (t - δ / 2) * Real.sqrt (2 * (m₁ : ℝ)) := by linarith only [hS_ge]
      have h2 : (t - δ / 2) * Real.sqrt (2 * (m₁ : ℝ)) ≤ (|t| + δ + 1) * (4 * Real.sqrt L) := by
        have ha : t - δ / 2 ≤ |t| + δ + 1 := by linarith only [le_abs_self t, hδ]
        have hb := mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg (2 * (m₁ : ℝ)))
        have hc := mul_le_mul_of_nonneg_left hrt2m1_le (show 0 ≤ |t| + δ + 1 by positivity)
        linarith only [hb, hc]
      have h3 := mul_le_mul_of_nonneg_right (le_trans h1 h2) (le_of_lt log_two_pos_ab)
      have h4 := mul_le_mul_of_nonneg_left (le_of_lt log_two_lt_one_ab) (show 0 ≤ (|t| + δ + 1) * (4 * Real.sqrt L) by positivity)
      linarith only [h3, h4]
    linarith only [hlogM_lin, hlogN_le, hdrift_hi, hmul43, hdev, hsmall_fluct,
      show -(((S : ℝ) - 2 * (m₁ : ℝ))) * Real.log 2 = 2 * (m₁ : ℝ) * Real.log 2 - (S : ℝ) * Real.log 2 by ring]
  have hlogM_rpow : (Real.log (M : ℝ)) ^ ((3 / 4 : ℝ)) ≤ (2 * L_1) ^ ((3 / 4 : ℝ)) :=
    Real.rpow_le_rpow hlogM_nn hlogM_le_2L1 (by norm_num)
  -- Bound `|√(2 m₁) - √(2 syrMu log N)| ≤ 10 * L^(1/10)`!
  have hrt_diff : |Real.sqrt (2 * (m₁ : ℝ)) - Real.sqrt (2 * (syrMu * Real.log (N : ℝ)))| ≤ 10 * L ^ ((1 / 10 : ℝ)) := by
    have hsyr1 : (1 : ℝ) ≤ syrMu := by unfold syrMu; rw [one_le_div log_four_thirds_pos_ab]; exact le_of_lt log_four_thirds_lt_one_ab
    have hsyr4 : syrMu ≤ 4 := by unfold syrMu; rw [div_le_iff₀ log_four_thirds_pos_ab]; linarith only [log_four_thirds_gt_quarter_ab]
    have h2syrN_ge : L ≤ 2 * (syrMu * Real.log (N : ℝ)) := by
      have := mul_le_mul hsyr1 hlogN_half (by positivity) (by positivity)
      linarith only [this]
    have hsum_ge : Real.sqrt L ≤ Real.sqrt (2 * (m₁ : ℝ)) + Real.sqrt (2 * (syrMu * Real.log (N : ℝ))) :=
      le_trans (Real.sqrt_le_sqrt h2syrN_ge) (le_add_of_nonneg_left (Real.sqrt_nonneg _))
    have hsum_pos : 0 < Real.sqrt (2 * (m₁ : ℝ)) + Real.sqrt (2 * (syrMu * Real.log (N : ℝ))) :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr hL_pos) hsum_ge
    have hdiff_sq : |2 * (m₁ : ℝ) - 2 * (syrMu * Real.log (N : ℝ))| ≤ 10 * L_1 := by
      have h1 : syrMu * (L - L_1) ≤ syrMu * Real.log (N : ℝ) + syrMu := by
        have := mul_le_mul_of_nonneg_left (show L - L_1 ≤ Real.log (N : ℝ) + 1 by linarith only [hlogN_ge_sub1, hL1_pos]) (le_of_lt syrMu_pos)
        linarith only [this]
      have h2 : syrMu * Real.log (N : ℝ) - syrMu * L_1 ≤ syrMu * (L - L_1) := by
        have := mul_le_mul_of_nonneg_left hlogN_le (le_of_lt syrMu_pos); linarith only [this]
      have h3 : syrMu * L_1 ≤ 4 * L_1 := mul_le_mul_of_nonneg_right hsyr4 (le_of_lt hL1_pos)
      exact abs_le.mpr ⟨by linarith only [hm1_lo, h2, h3, hL1_20], by linarith only [hm1_hi, h1, hsyr4, hL1_20]⟩
    have hconj : |Real.sqrt (2 * (m₁ : ℝ)) - Real.sqrt (2 * (syrMu * Real.log (N : ℝ)))| =
        |2 * (m₁ : ℝ) - 2 * (syrMu * Real.log (N : ℝ))| /
          (Real.sqrt (2 * (m₁ : ℝ)) + Real.sqrt (2 * (syrMu * Real.log (N : ℝ)))) := by
      rw [eq_div_iff (ne_of_gt hsum_pos), ← abs_of_pos hsum_pos, ← abs_mul]
      congr 1
      have h1 := Real.sq_sqrt (show 0 ≤ 2 * (m₁ : ℝ) by positivity)
      have h2 := Real.sq_sqrt (show 0 ≤ 2 * (syrMu * Real.log (N : ℝ)) by have := syrMu_pos; positivity)
      linarith only [h1, h2,
        show (Real.sqrt (2 * (m₁ : ℝ)) - Real.sqrt (2 * (syrMu * Real.log (N : ℝ)))) *
          (Real.sqrt (2 * (m₁ : ℝ)) + Real.sqrt (2 * (syrMu * Real.log (N : ℝ)))) =
          Real.sqrt (2 * (m₁ : ℝ)) ^ 2 - Real.sqrt (2 * (syrMu * Real.log (N : ℝ))) ^ 2 by ring]
    rw [hconj]
    calc |2 * (m₁ : ℝ) - 2 * (syrMu * Real.log (N : ℝ))| /
            (Real.sqrt (2 * (m₁ : ℝ)) + Real.sqrt (2 * (syrMu * Real.log (N : ℝ))))
        ≤ (10 * L_1) / Real.sqrt L := div_le_div₀ (by positivity) hdiff_sq (Real.sqrt_pos.mpr hL_pos) hsum_ge
      _ = 10 * L ^ ((1 / 10 : ℝ)) := by
          dsimp only [L_1]; rw [Real.sqrt_eq_rpow, mul_div_assoc, div_eq_mul_inv,
            ← Real.rpow_neg (le_of_lt hL_pos), ← Real.rpow_add hL_pos]; norm_num
  have hdev_S_bound : ∀ {b_log σ : ℝ}, 0 < b_log → b_log ≤ 2 →
      Real.sqrt (2 * (syrMu * Real.log (N : ℝ))) * (b_log / Real.log (4 / 3 : ℝ)) = σ * Real.sqrt (Real.log (N : ℝ)) →
      -(((S : ℝ) - 2 * (m₁ : ℝ))) * (b_log / Real.log (4 / 3 : ℝ)) ≤
        (t - δ / 2) * σ * Real.sqrt (Real.log (N : ℝ)) + (|t| + δ + 1) * 200 * L ^ ((1 / 10 : ℝ)) := by
    intro b_log σ hb0 hb2 hid
    have hrat_pos : 0 < b_log / Real.log (4 / 3 : ℝ) := div_pos hb0 log_four_thirds_pos_ab
    have hrat_le8 : b_log / Real.log (4 / 3 : ℝ) ≤ 8 := by
      rw [div_le_iff₀ log_four_thirds_pos_ab]; linarith only [hb2, log_four_thirds_gt_quarter_ab]
    have h1 : -(((S : ℝ) - 2 * (m₁ : ℝ))) * (b_log / Real.log (4 / 3 : ℝ)) ≤
        (t - δ / 2) * Real.sqrt (2 * (m₁ : ℝ)) * (b_log / Real.log (4 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith only [hS_ge]) (le_of_lt hrat_pos)
    have h2 : |(t - δ / 2) * (Real.sqrt (2 * (m₁ : ℝ)) - Real.sqrt (2 * (syrMu * Real.log (N : ℝ)))) *
        (b_log / Real.log (4 / 3 : ℝ))| ≤ (|t| + δ + 1) * 200 * L ^ ((1 / 10 : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_pos hrat_pos]
      have ht_bd : |t - δ / 2| ≤ |t| + δ + 1 := by
        have := abs_sub_le t 0 (δ / 2)
        rw [sub_zero, zero_sub, abs_neg, abs_of_pos (show 0 < δ / 2 by positivity)] at this
        linarith only [this, hδ]
      have hm1 := mul_le_mul ht_bd hrt_diff (abs_nonneg _) (by positivity)
      have hm2 := mul_le_mul hm1 hrat_le8 (le_of_lt hrat_pos) (by positivity)
      linarith only [hm2,
        show (|t| + δ + 1) * (10 * L ^ ((1 / 10 : ℝ))) * 8 = 80 * ((|t| + δ + 1) * L ^ ((1 / 10 : ℝ))) by ring,
        show (|t| + δ + 1) * 200 * L ^ ((1 / 10 : ℝ)) = 200 * ((|t| + δ + 1) * L ^ ((1 / 10 : ℝ))) by ring,
        show 0 ≤ (|t| + δ + 1) * L ^ ((1 / 10 : ℝ)) by positivity]
    have hrew : (t - δ / 2) * Real.sqrt (2 * (m₁ : ℝ)) * (b_log / Real.log (4 / 3 : ℝ)) =
        (t - δ / 2) * (Real.sqrt (2 * (syrMu * Real.log (N : ℝ))) * (b_log / Real.log (4 / 3 : ℝ))) +
        (t - δ / 2) * (Real.sqrt (2 * (m₁ : ℝ)) - Real.sqrt (2 * (syrMu * Real.log (N : ℝ)))) *
          (b_log / Real.log (4 / 3 : ℝ)) := by ring
    rw [hrew, hid] at h1
    linarith only [h1, (abs_le.mp h2).2,
      show (t - δ / 2) * (σ * Real.sqrt (Real.log (N : ℝ))) = (t - δ / 2) * σ * Real.sqrt (Real.log (N : ℝ)) by ring]
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    have h1 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h1; rwa [Real.log_exp] at this
  have hlog6_le2 : Real.log 6 ≤ 2 := by
    have h1 : (6 : ℝ) ≤ Real.exp 2 := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [Real.exp_one_gt_d9, h2]
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 6) h1; rwa [Real.log_exp] at this
  have hrtN_ge : Real.sqrt (L / 2) ≤ Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_le_sqrt hlogN_half
  have hsyr4 : syrMu ≤ 4 := by unfold syrMu; rw [div_le_iff₀ log_four_thirds_pos_ab]; linarith only [log_four_thirds_gt_quarter_ab]
  rcases hsub with ⟨k, hk_N₀, hk_syr, hk_comp, hk_col⟩
  have hN₀_f : (syracuseIter (k + m₁) N : ℝ) ≤ f N := by
    rw [syracuseIter_add]; exact le_trans (Nat.cast_le.mpr hk_N₀) hN_f
  refine ⟨⟨k + m₁, ?_, hN₀_f⟩, ⟨(syracuseVals (k + m₁) N).sum, ?_, by rwa [compIter_syracuseVals_eq hNmod]⟩,
    ⟨syracuseCollatzSteps (k + m₁) N, ?_, by rwa [collatzIter_syracuseCollatzSteps hNmod]⟩⟩
  · -- Syracuse!
    rw [Nat.cast_add]
    have hlin_syr : (m₁ : ℝ) + syrMu * Real.log (M : ℝ) ≤
        syrMu * Real.log (N : ℝ) - ((S : ℝ) - 2 * (m₁ : ℝ)) * (Real.log 2 / Real.log (4 / 3 : ℝ)) + syrMu := by
      have h1 := mul_le_mul_of_nonneg_left hlogM_lin (le_of_lt syrMu_pos)
      have hcancel : (m₁ : ℝ) + syrMu * ((m₁ : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) =
          -((S : ℝ) - 2 * (m₁ : ℝ)) * (Real.log 2 / Real.log (4 / 3 : ℝ)) := by
        unfold syrMu; have h43 := ne_of_gt log_four_thirds_pos_ab
        have heq := log_four_thirds_eq_ab; field_simp [h43]; nlinarith only [heq]
      linarith only [h1, hcancel]
    have hdev := hdev_S_bound log_two_pos_ab (by linarith only [log_two_lt_one_ab])
      (sqrt_two_syrMu_mul_syr (le_of_lt hlogN_pos))
    have hmin_syr : (δ / 2) * min syrSigma (min compSigma collatzSigma) * Real.sqrt (L / 2) ≤
        (δ / 2) * syrSigma * Real.sqrt (Real.log (N : ℝ)) := by
      have h1 : min syrSigma (min compSigma collatzSigma) ≤ syrSigma := min_le_left _ _
      have h2 := mul_le_mul h1 hrtN_ge (Real.sqrt_nonneg _) (le_of_lt syrSigma_pos)
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ δ / 2 by positivity)
      linarith only [h3]
    linarith only [hk_syr, hlin_syr, hdev, hlogM_rpow, hsmall_err, hmin_syr, hsyr4]
  · -- Compressed Collatz!
    rw [Nat.add_comm k m₁, syracuseVals_sum_add, Nat.cast_add]
    have hlin_comp : (S : ℝ) + compMu * Real.log (M : ℝ) ≤
        compMu * Real.log (N : ℝ) - ((S : ℝ) - 2 * (m₁ : ℝ)) * (Real.log 3 / Real.log (4 / 3 : ℝ)) + compMu := by
      have h1 := mul_le_mul_of_nonneg_left hlogM_lin (le_of_lt compMu_pos)
      have hcancel : (S : ℝ) + compMu * ((m₁ : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) =
          -((S : ℝ) - 2 * (m₁ : ℝ)) * (Real.log 3 / Real.log (4 / 3 : ℝ)) := by
        unfold compMu; have h43 := ne_of_gt log_four_thirds_pos_ab
        have heq := log_four_thirds_eq_ab; field_simp [h43]; nlinarith only [heq]
      linarith only [h1, hcancel]
    have hdev := hdev_S_bound (Real.log_pos (by norm_num)) hlog3_le2
      (sqrt_two_syrMu_mul_comp (le_of_lt hlogN_pos))
    have hmin_comp : (δ / 2) * min syrSigma (min compSigma collatzSigma) * Real.sqrt (L / 2) ≤
        (δ / 2) * compSigma * Real.sqrt (Real.log (N : ℝ)) := by
      have h1 : min syrSigma (min compSigma collatzSigma) ≤ compSigma := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 := mul_le_mul h1 hrtN_ge (Real.sqrt_nonneg _) (le_of_lt compSigma_pos)
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ δ / 2 by positivity)
      linarith only [h3]
    have hcomp8 : compMu ≤ 8 := by
      unfold compMu; rw [div_le_iff₀ log_four_thirds_pos_ab]; linarith only [log_four_thirds_gt_quarter_ab]
    linarith only [hk_comp, hlin_comp, hdev, hlogM_rpow, hsmall_err, hmin_comp, hcomp8]
  · -- Standard Collatz!
    rw [syracuseCollatzSteps_add_ab, syracuseCollatzSteps_eq_add_sum_ab, Nat.cast_add, Nat.cast_add]
    have hlin_col : (m₁ : ℝ) + (S : ℝ) + collatzMu * Real.log (M : ℝ) ≤
        collatzMu * Real.log (N : ℝ) - ((S : ℝ) - 2 * (m₁ : ℝ)) * (Real.log 6 / Real.log (4 / 3 : ℝ)) + collatzMu := by
      have h1 := mul_le_mul_of_nonneg_left hlogM_lin (le_of_lt collatzMu_pos)
      have hcancel : (m₁ : ℝ) + (S : ℝ) + collatzMu * ((m₁ : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2) =
          -((S : ℝ) - 2 * (m₁ : ℝ)) * (Real.log 6 / Real.log (4 / 3 : ℝ)) := by
        unfold collatzMu; have h43 := ne_of_gt log_four_thirds_pos_ab
        have heq := log_four_thirds_eq_ab; have h6 := log_six_eq_ab
        field_simp [h43]; nlinarith only [heq, h6]
      linarith only [h1, hcancel]
    have hdev := hdev_S_bound (Real.log_pos (by norm_num)) hlog6_le2
      (sqrt_two_syrMu_mul_collatz (le_of_lt hlogN_pos))
    have hmin_col : (δ / 2) * min syrSigma (min compSigma collatzSigma) * Real.sqrt (L / 2) ≤
        (δ / 2) * collatzSigma * Real.sqrt (Real.log (N : ℝ)) := by
      have h1 : min syrSigma (min compSigma collatzSigma) ≤ collatzSigma := le_trans (min_le_right _ _) (min_le_right _ _)
      have h2 := mul_le_mul h1 hrtN_ge (Real.sqrt_nonneg _) (le_of_lt collatzSigma_pos)
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ δ / 2 by positivity)
      linarith only [h3]
    have hcol12 : collatzMu ≤ 12 := by
      unfold collatzMu; rw [div_le_iff₀ log_four_thirds_pos_ab]; linarith only [log_four_thirds_gt_quarter_ab]
    linarith only [hk_col, hlin_col, hdev, hlogM_rpow, hsmall_err, hmin_col, hcol12]

/-- Factored algebraic smallness checks for `joint_almost_bounded_clt_dyadic_lower`. -/
private theorem phase1_lower_smallness_ab {t δ σ_min L : ℝ} (hδ : 0 < δ) (hσ : 0 < σ_min)
    (hL_10000 : 10000 ≤ L)
    (hL1 : ((|t| + δ + 1) * 4 + 4) ^ (10 : ℕ) ≤ L)
    (hL2 : (2 * ((2 : ℝ) ^ ((3 / 4 : ℝ)) + (|t| + δ + 1) * 200 + 100) /
      ((δ / 2) * σ_min * Real.sqrt (1 / 2 : ℝ))) ^ (20 : ℕ) ≤ L) :
    (|t| + δ + 1) * 4 * Real.sqrt L + 4 ≤ L ^ ((3 / 5 : ℝ)) ∧
      (2 * L ^ ((3 / 5 : ℝ))) ^ ((3 / 4 : ℝ)) + (|t| + δ + 1) * 200 * L ^ ((1 / 10 : ℝ)) + 100 ≤
        (δ / 2) * σ_min * Real.sqrt (L / 2) := by
  have hL_pos : 0 < L := by linarith only [hL_10000]
  set L_1 : ℝ := L ^ ((3 / 5 : ℝ))
  have hL1_pos : 0 < L_1 := Real.rpow_pos_of_pos hL_pos _
  set C_err : ℝ := (2 : ℝ) ^ ((3 / 4 : ℝ)) + (|t| + δ + 1) * 200 + 100
  have hCerr_pos : 0 < C_err := by positivity
  constructor
  · have h2 := Real.rpow_le_rpow (by positivity) hL1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg L)
    have hrew : L ^ ((1 / 10 : ℝ)) * Real.sqrt L = L_1 := by
      dsimp only [L_1]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; norm_num
    have hrt1 : (1 : ℝ) ≤ Real.sqrt L := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ L by linarith only [hL_10000]); rwa [Real.sqrt_one] at this
    linarith only [h3, hrew, hrt1]
  · have h2 := Real.rpow_le_rpow (by positivity) hL2 (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((20 : ℕ) : ℝ) * (1 / 20 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hL920 : (2 * L_1) ^ ((3 / 4 : ℝ)) = (2 : ℝ) ^ ((3 / 4 : ℝ)) * L ^ ((9 / 20 : ℝ)) := by
      dsimp only [L_1]; rw [Real.mul_rpow (by norm_num) (le_of_lt hL1_pos), ← Real.rpow_mul (le_of_lt hL_pos)]; norm_num
    have hL10_le : L ^ ((1 / 10 : ℝ)) ≤ L ^ ((9 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_10000]) (by norm_num)
    have h1_le : (1 : ℝ) ≤ L ^ ((9 / 20 : ℝ)) := Real.one_le_rpow (by linarith only [hL_10000]) (by norm_num)
    have hlhs : (2 * L_1) ^ ((3 / 4 : ℝ)) + (|t| + δ + 1) * 200 * L ^ ((1 / 10 : ℝ)) + 100 ≤
        C_err * L ^ ((9 / 20 : ℝ)) := by
      rw [hL920]; dsimp only [C_err]
      have hm := mul_le_mul_of_nonneg_left hL10_le (show 0 ≤ (|t| + δ + 1) * 200 by positivity)
      linarith only [hm, h1_le]
    have hrhs : C_err * L ^ ((9 / 20 : ℝ)) ≤ (δ / 2) * σ_min * Real.sqrt (L / 2) := by
      have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (δ / 2) * σ_min * Real.sqrt (1 / 2 : ℝ) * L ^ ((9 / 20 : ℝ)) by positivity)
      have hrewL : (δ / 2) * σ_min * Real.sqrt (1 / 2 : ℝ) * L ^ ((9 / 20 : ℝ)) *
          (2 * C_err / ((δ / 2) * σ_min * Real.sqrt (1 / 2 : ℝ))) = 2 * (C_err * L ^ ((9 / 20 : ℝ))) := by
        field_simp [ne_of_gt hδ, ne_of_gt hσ, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))]
      have hrewR : (δ / 2) * σ_min * Real.sqrt (1 / 2 : ℝ) * L ^ ((9 / 20 : ℝ)) * L ^ ((1 / 20 : ℝ)) =
          (δ / 2) * σ_min * Real.sqrt (L / 2) := by
        rw [mul_assoc ((δ / 2) * σ_min * Real.sqrt (1 / 2 : ℝ)), ← Real.rpow_add hL_pos,
          show (9 / 20 : ℝ) + 1 / 20 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
          mul_assoc, ← Real.sqrt_mul (by norm_num), show (1 / 2 : ℝ) * L = L / 2 by ring]
      linarith only [hmul, hrewL, hrewR, show 0 ≤ C_err * L ^ ((9 / 20 : ℝ)) by positivity]
    exact le_trans hlhs hrhs

/-- Factored Berry–Esseen + `C_1` tail bounds for `joint_almost_bounded_clt_dyadic_lower`. -/
private theorem phase1_lower_be_c1_ab {t δ η C_BE C_1 L : ℝ} {m₁ : ℕ}
    (hδ : 0 < δ) (hδ_le : δ ≤ η / 8) (hη : 0 < η) (hCBE : 0 < C_BE) (hC1 : 0 < C_1)
    (hL_10000 : 10000 ≤ L) (hm1_1 : 1 ≤ m₁) (hm1_ge_halfL : (1 / 4 : ℝ) * L ≤ (m₁ : ℝ))
    (hL_CBE : (16 * C_BE / η + 2) ^ (2 : ℕ) ≤ L)
    (hL_C1 : (16 * C_1 / η + 2) ^ (2 : ℕ) ≤ L)
    (hbe_raw : |syrSumLaw m₁ (fun S => 2 * (m₁ : ℝ) - (t - δ / 2) * Real.sqrt (2 * (m₁ : ℝ)) ≤ (S : ℝ)) -
        gaussianCDF (t - δ / 2)| ≤ C_BE / Real.sqrt (m₁ : ℝ)) :
    gaussianCDF t - (3 / 8 : ℝ) * η ≤
        syrSumLaw m₁ (fun S => 2 * (m₁ : ℝ) - (t - δ / 2) * Real.sqrt (2 * (m₁ : ℝ)) ≤ (S : ℝ)) ∧
      C_1 * (L ^ ((3 / 5 : ℝ)) / 2) ^ (-(1 : ℝ)) ≤ η / 4 := by
  have hL_pos : 0 < L := by linarith only [hL_10000]
  have hL1_ge_sqrt : Real.sqrt L ≤ L ^ ((3 / 5 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_10000]) (by norm_num)
  constructor
  · have hbe := (abs_le.mp hbe_raw).1
    have hlip := (abs_le.mp (gaussianCDF_lipschitz_one (t - δ / 2) t)).1
    rw [show t - δ / 2 - t = -(δ / 2) by ring, abs_neg, abs_of_pos (show 0 < δ / 2 by positivity)] at hlip
    have hCBE_le : C_BE / Real.sqrt (m₁ : ℝ) ≤ η / 4 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm1_1))]
      have h2 := Real.sqrt_le_sqrt hL_CBE; rw [Real.sqrt_sq (by positivity)] at h2
      have hrtm : Real.sqrt L / 2 ≤ Real.sqrt (m₁ : ℝ) := by
        have := Real.sqrt_le_sqrt hm1_ge_halfL
        rwa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
          Real.sqrt_sq (by norm_num), show (1 / 2 : ℝ) * Real.sqrt L = Real.sqrt L / 2 by ring] at this
      have h3 : C_BE ≤ (η / 4) * ((16 * C_BE / η + 2) / 2) := by
        have : (η / 4) * ((16 * C_BE / η) / 2) = 2 * C_BE := by field_simp [ne_of_gt hη]; ring
        nlinarith only [this, hCBE, hη]
      have h4 := mul_le_mul_of_nonneg_left (le_trans (show (16 * C_BE / η + 2) / 2 ≤ Real.sqrt L / 2 by linarith only [h2]) hrtm)
        (show 0 ≤ η / 4 by positivity)
      linarith only [h3, h4]
    linarith only [hbe, hlip, hCBE_le, hδ_le, hη]
  · rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h2 := Real.sqrt_le_sqrt hL_C1; rw [Real.sqrt_sq (by positivity)] at h2
    have h3 : 16 * C_1 / η + 2 ≤ L ^ ((3 / 5 : ℝ)) := le_trans h2 hL1_ge_sqrt
    have h4 : C_1 ≤ (η / 4) * ((16 * C_1 / η + 2) / 2) := by
      have : (η / 4) * ((16 * C_1 / η) / 2) = 2 * C_1 := by field_simp [ne_of_gt hη]; ring
      nlinarith only [this, hC1, hη]
    have h5 := mul_le_mul_of_nonneg_left (show (16 * C_1 / η + 2) / 2 ≤ L ^ ((3 / 5 : ℝ)) / 2 by linarith only [h3])
      (show 0 ≤ η / 4 by positivity)
    linarith only [h4, h5]

/-- **Unified Dyadic Lower Bound (`joint_almost_bounded_clt_dyadic_lower`)**:
For EVERY diverging `f : ℕ → ℝ` (`Tendsto f atTop atTop`), EVERY `t : ℝ`, and EVERY `η > 0`,
for all sufficiently large `X`, on `dyadicOddMod3 X 0 0` all three stopping times (Syracuse,
Compressed, Standard Collatz) hit `≤ f N` within `μ log N + t σ √(log N)` with probability
`≥ gaussianCDF t - η`! -/
private theorem joint_almost_bounded_clt_dyadic_lower {f : ℕ → ℝ}
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop) (t : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      gaussianCDF t - η ≤ probDyadicOddMod3 X 0 0 (fun N =>
        (∃ j : ℕ, (j : ℝ) ≤ syrMu * Real.log (N : ℝ) + t * syrSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          (syracuseIter j N : ℝ) ≤ f N) ∧
        (∃ k : ℕ, (k : ℝ) ≤ compMu * Real.log (N : ℝ) + t * compSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          (compIter k N : ℝ) ≤ f N) ∧
        (∃ k : ℕ, (k : ℝ) ≤ collatzMu * Real.log (N : ℝ) + t * collatzSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          (collatzIter k N : ℝ) ≤ f N)) := by
  set ρ : ℝ := (1 / 5 : ℝ) * tvBeta
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  have hρ0 : 0 < ρ := by positivity
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := by dsimp only [ρ]; linarith
  set δ : ℝ := min η 1 / 8
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ η / 8 := by dsimp only [δ]; linarith [min_le_left η 1]
  obtain ⟨N₀, L_sub, hN₀_3, hLsub_400, hsub_desc⟩ := probDyadicOddMod3_sublinear_timed_descent (η := η / 8) (by positivity)
  obtain ⟨D_1, L_01, C_1, hD1_pos, hL01_400, hC1_pos, hdyn1⟩ :=
    dynamic_pushforward_transfer_general 1 (by omega) hρ0 hρle
  obtain ⟨L_ed, hLed_10000, hed⟩ := probDyadicOddMod3_early_drop_three_fifths (η := η / 4) (by positivity)
  obtain ⟨C_BE, hCBE_pos, hBE⟩ := syrSumLaw_ge_berry_esseen_ab
  obtain ⟨L_rt, hLrt_400, hrt_bd⟩ := sqrt_mul_log_le_rpow_three_fifths
    (c := (1 / 4 : ℝ) / (D_1 + 1)) (by positivity)
  obtain ⟨N_f, hNf⟩ := Filter.eventually_atTop.mp (hf_top.eventually_ge_atTop (N₀ : ℝ))
  set σ_min : ℝ := min syrSigma (min compSigma collatzSigma)
  have hσmin_pos : 0 < σ_min := lt_min syrSigma_pos (lt_min compSigma_pos collatzSigma_pos)
  set C_err : ℝ := (2 : ℝ) ^ ((3 / 4 : ℝ)) + (|t| + δ + 1) * 200 + 100
  have hCerr_pos : 0 < C_err := by positivity
  set L_req1 : ℝ := max (max L_rt L_ed) (max ((2 * max L_sub L_01 + 40) ^ (2 : ℕ)) ((16 * C_1 / η + 2) ^ (2 : ℕ)))
  set L_req2 : ℝ := max ((16 * C_BE / η + 2) ^ (2 : ℕ)) ((64 : ℝ) ^ (5 : ℕ))
  set L_req3 : ℝ := max (((|t| + δ + 1) * 4 + 4) ^ (10 : ℕ))
    ((2 * C_err / ((δ / 2) * σ_min * Real.sqrt (1 / 2 : ℝ))) ^ (20 : ℕ))
  set L_min : ℝ := max (max L_req1 L_req2) (max L_req3 10000)
  set X₀ : ℕ := max (2 * N_f + 4) (⌈Real.exp L_min⌉₊ + 1)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX_Nf : 2 * N_f + 4 ≤ X := le_trans (le_max_left _ _) hX
  have hlogX_ge : L_min ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_min ≤ (X : ℝ) := by
      have hc := Nat.le_ceil (Real.exp L_min)
      have hle : (⌈Real.exp L_min⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hX
      linarith only [hc, hle]
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  set L : ℝ := Real.log (X : ℝ)
  set L_1 : ℝ := L ^ ((3 / 5 : ℝ))
  set m₁ : ℕ := ⌊syrMu * (L - L_1)⌋₊
  have hL_10000 : 10000 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogX_ge)
  have hL_pos : 0 < L := by linarith only [hL_10000]
  have hL1_pos : 0 < L_1 := Real.rpow_pos_of_pos hL_pos _
  have hL1_ge_sqrt : Real.sqrt L ≤ L_1 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_10000]) (by norm_num)
  have hLreq1 : L_req1 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogX_ge)
  have hLreq2 : L_req2 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogX_ge)
  have hLreq3 : L_req3 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlogX_ge)
  have hL1_ge_req : 2 * max L_sub L_01 + 40 ≤ L_1 := by
    have h1 : (2 * max L_sub L_01 + 40) ^ (2 : ℕ) ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hLreq1)
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by have : (400 : ℝ) ≤ max L_sub L_01 := le_trans hLsub_400 (le_max_left _ _); linarith only [this])] at h2
    exact le_trans h2 hL1_ge_sqrt
  have hL1_le_half : L_1 ≤ (1 / 2 : ℝ) * L := by
    have h1 : (2 : ℝ) ≤ L ^ ((2 / 5 : ℝ)) := by
      have h2 : (2 : ℝ) ^ (5 : ℕ) ≤ L ^ (2 : ℕ) := by nlinarith only [hL_10000]
      have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h3
      norm_num at h3; exact h3
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hL1_pos)
    have hrew : L_1 * L ^ ((2 / 5 : ℝ)) = L := by dsimp only [L_1]; rw [← Real.rpow_add hL_pos]; norm_num
    linarith only [hmul, hrew]
  have hm1_hi : (m₁ : ℝ) ≤ syrMu * (L - L_1) :=
    Nat.floor_le (mul_nonneg (le_of_lt syrMu_pos) (by linarith only [hL1_le_half, hL_pos]))
  have hm1_lo : syrMu * (L - L_1) - 1 ≤ (m₁ : ℝ) := by
    have := Nat.lt_floor_add_one (syrMu * (L - L_1)); dsimp only [m₁]; linarith only [this]
  have hm1_le_4L : (m₁ : ℝ) ≤ 4 * L := by
    have hsyr4 : syrMu ≤ 4 := by unfold syrMu; rw [div_le_iff₀ log_four_thirds_pos_ab]; linarith only [log_four_thirds_gt_quarter_ab]
    have h1 := mul_le_mul_of_nonneg_right hsyr4 (show 0 ≤ L - L_1 by linarith only [hL1_le_half, hL_pos])
    linarith only [hm1_hi, h1, hL1_pos]
  have hm1_ge_halfL : (1 / 4 : ℝ) * L ≤ (m₁ : ℝ) := by
    have hsyr1 : (1 : ℝ) ≤ syrMu := by unfold syrMu; rw [one_le_div log_four_thirds_pos_ab]; exact le_of_lt log_four_thirds_lt_one_ab
    have h1 := mul_le_mul_of_nonneg_right hsyr1 (show 0 ≤ L - L_1 by linarith only [hL1_le_half, hL_pos])
    linarith only [hm1_lo, h1, hL1_le_half, hL_10000]
  have hm1_ge_ρ : ρ * L ≤ (m₁ : ℝ) := by
    have hρ_le_qtr : ρ ≤ 1 / 4 := by have htb := tvBeta_bounds_ab.2; dsimp only [ρ]; linarith only [htb]
    have h1 := mul_le_mul_of_nonneg_right hρ_le_qtr (le_of_lt hL_pos)
    linarith only [hm1_ge_halfL, h1]
  have hm1_1 : 1 ≤ m₁ := by exact_mod_cast (show (1 : ℝ) ≤ (m₁ : ℝ) by linarith only [hm1_ge_halfL, hL_10000])
  have hdrift_lo : L_1 ≤ L - (m₁ : ℝ) * Real.log (4 / 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hm1_hi (le_of_lt log_four_thirds_pos_ab)
    have hrew : syrMu * (L - L_1) * Real.log (4 / 3 : ℝ) = L - L_1 := by unfold syrMu; field_simp [ne_of_gt log_four_thirds_pos_ab]
    linarith only [h1, hrew]
  have hdrift_hi : L - (m₁ : ℝ) * Real.log (4 / 3 : ℝ) ≤ L_1 + 1 := by
    have h1 := mul_le_mul_of_nonneg_right hm1_lo (le_of_lt log_four_thirds_pos_ab)
    have hrew : (syrMu * (L - L_1) - 1) * Real.log (4 / 3 : ℝ) = L - L_1 - Real.log (4 / 3 : ℝ) := by
      unfold syrMu; field_simp [ne_of_gt log_four_thirds_pos_ab]
    linarith only [h1, hrew, log_four_thirds_lt_one_ab]
  -- Apply `dynamic_pushforward_transfer_general 1` at `X`, `m₁`, `L_cur = L_1 / 2`!
  set SubT : ℕ → Prop := fun M =>
    ∃ k : ℕ, syracuseIter k M ≤ N₀ ∧
      (k : ℝ) ≤ syrMu * Real.log (M : ℝ) + (Real.log (M : ℝ)) ^ ((3 / 4 : ℝ)) ∧
      ((syracuseVals k M).sum : ℝ) ≤ compMu * Real.log (M : ℝ) + (Real.log (M : ℝ)) ^ ((3 / 4 : ℝ)) ∧
      (syracuseCollatzSteps k M : ℝ) ≤ collatzMu * Real.log (M : ℝ) + (Real.log (M : ℝ)) ^ ((3 / 4 : ℝ))
  set S_lo : ℝ := 2 * (m₁ : ℝ) - (t - δ / 2) * Real.sqrt (2 * (m₁ : ℝ))
  let G : ℕ → ℕ → Prop := fun S M => S_lo ≤ (S : ℝ) ∧ SubT M
  let v : ℕ → ℝ := fun S => if S_lo ≤ (S : ℝ) then 1 else 0
  have hLcur1 : L_01 ≤ L_1 / 2 := by have := le_max_right L_sub L_01; linarith only [hL1_ge_req, this]
  have hslack1 : L_1 / 2 + D_1 * Real.sqrt (L * Real.log L) ≤ L - (m₁ : ℝ) * Real.log (4 / 3 : ℝ) := by
    have h1 := hrt_bd L (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLreq1))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D_1 + 1 by positivity)
    have hrew : (D_1 + 1) * ((1 / 4 : ℝ) / (D_1 + 1) * L_1) = (1 / 4 : ℝ) * L_1 := by
      field_simp [show D_1 + 1 ≠ 0 by positivity]
    have hnn : 0 ≤ Real.sqrt (L * Real.log L) := Real.sqrt_nonneg _
    linarith only [hdrift_lo, h2, hrew, hnn, hL1_pos]
  have hdyn_bd := hdyn1 hLcur1 hslack1 (Or.inr hm1_ge_ρ) (Nat.zero_le _) (0 : ZMod (3 ^ 0)) G v (η / 8)
    (fun S => by dsimp only [v]; split_ifs <;> norm_num) (by positivity)
    (fun Y m' Z' S hY_lo _ hm' => by
      have hlogY_sub : L_sub ≤ Real.log (Y : ℝ) := by have := le_max_left L_sub L_01; linarith only [hY_lo, hL1_ge_req, this]
      have hm'_sqrt : m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ :=
        le_trans hm' (Nat.floor_mono (Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_right (min_le_left 1 (100 * ρ)) (show 0 ≤ Real.log (Y : ℝ) by linarith only [hlogY_sub, hLsub_400])
          linarith only [this])))
      by_cases hS : S_lo ≤ (S : ℝ)
      · dsimp only [G, v]; simp only [hS, true_and, ↓reduceIte]
        have hlo := hsub_desc hlogY_sub hm' Z'
        have hle1 := probDyadicOddMod3_le_one Y m' Z' SubT
        rw [abs_le]; constructor <;> linarith only [hlo, hle1]
      · dsimp only [G, v]; simp only [hS, false_and, ↓reduceIte, sub_zero]
        rw [probDyadicOddMod3_const_prop_ab (le_trans hLsub_400 hlogY_sub) hm'_sqrt Z' False]
        simp only [↓reduceIte, abs_zero]; positivity)
  -- Lower bound `syrSumExp m₁ v = syrSumLaw m₁ (S_lo ≤ ·)` and `C_1` error via `phase1_lower_be_c1_ab`!
  have hv_eq : syrSumExp m₁ v = syrSumLaw m₁ (fun S => S_lo ≤ (S : ℝ)) := by
    convert syrSumExp_indicator m₁ (fun S => S_lo ≤ (S : ℝ))
  obtain ⟨hv_ge_law, hC1_le⟩ := phase1_lower_be_c1_ab hδ_pos hδ_le hη hCBE_pos hC1_pos hL_10000
    hm1_1 hm1_ge_halfL (le_trans (le_max_left _ _) hLreq2)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLreq1)) (hBE hm1_1 (t - δ / 2))
  have hv_ge : gaussianCDF t - (3 / 8 : ℝ) * η ≤ syrSumExp m₁ v := by
    rw [hv_eq]; exact hv_ge_law
  have hG_ge : gaussianCDF t - (3 / 4 : ℝ) * η ≤ probDyadicOddMod3 X 0 0 (fun N => G (syracuseVals m₁ N).sum (syracuseIter m₁ N)) := by
    have hlo := (abs_le.mp hdyn_bd).1
    rw [Nat.cast_one] at hlo
    linarith only [hlo, hv_ge, hC1_le]
  have hEarly : probDyadicOddMod3 X 0 0 (fun N => ∃ j ≤ m₁, (syracuseIter j N : ℝ) ≤ Real.exp (L_1 / 4)) ≤ η / 4 :=
    hed (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLreq1)) (Nat.zero_le _) (0 : ZMod (3 ^ 0))
  -- Check the 3 smallness conditions for `phase1_lower_pointwise_ab`:
  have hL_fifth64 : 64 ≤ L ^ ((1 / 5 : ℝ)) := by
    have h1 : (64 : ℝ) ^ (5 : ℕ) ≤ L := le_trans (le_max_right _ _) hLreq2
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
  obtain ⟨hsmall_fluct, hsmall_err⟩ := phase1_lower_smallness_ab hδ_pos hσmin_pos hL_10000
    (le_trans (le_max_left _ _) hLreq3)
    (le_trans (le_max_right _ _) hLreq3)
  have hL1_20 : 20 ≤ L_1 := by have := le_trans hLsub_400 (le_max_left L_sub L_01); linarith only [hL1_ge_req, this]
  have hsub_add := probDyadicOddMod3_le_add_ab (X := X) (m₀ := 0) (Z₀ := (0 : ZMod (3 ^ 0)))
    (P := fun N => G (syracuseVals m₁ N).sum (syracuseIter m₁ N))
    (Q := fun N =>
      (∃ j : ℕ, (j : ℝ) ≤ syrMu * Real.log (N : ℝ) + t * syrSigma * Real.sqrt (Real.log (N : ℝ)) ∧
        (syracuseIter j N : ℝ) ≤ f N) ∧
      (∃ k : ℕ, (k : ℝ) ≤ compMu * Real.log (N : ℝ) + t * compSigma * Real.sqrt (Real.log (N : ℝ)) ∧
        (compIter k N : ℝ) ≤ f N) ∧
      (∃ k : ℕ, (k : ℝ) ≤ collatzMu * Real.log (N : ℝ) + t * collatzSigma * Real.sqrt (Real.log (N : ℝ)) ∧
        (collatzIter k N : ℝ) ≤ f N))
    (R := fun N => ∃ j ≤ m₁, (syracuseIter j N : ℝ) ≤ Real.exp (L_1 / 4))
    (fun N hN hGN => by
      by_cases hearly : ∃ j ≤ m₁, (syracuseIter j N : ℝ) ≤ Real.exp (L_1 / 4)
      · exact Or.inr hearly
      · left; push Not at hearly
        have hNgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).1
        have hNle := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).2
        exact phase1_lower_pointwise_ab (Finset.mem_filter.mp hN).2.1 hNgt hNle
          (hNf N (by omega)) hδ_pos hL_10000 hL1_20 hL1_le_half hL_fifth64
          hm1_hi hm1_lo hm1_le_4L hdrift_hi hsmall_fluct hsmall_err hGN.1 hearly hGN.2)
  linarith only [hG_ge, hEarly, hsub_add]

/-- Factored 4-term numerical tail bound for `phase1_upper_G_up_tail_ab`. -/
private theorem phase1_upper_tail_terms_ab {C_2 c_gap η L gap : ℝ} {Y k_max : ℕ}
    (hC2 : 0 < C_2) (hcgap : 0 < c_gap) (hη : 0 < η) (hL_10000 : 10000 ≤ L)
    (hY_pos : (0 : ℝ) < (Y : ℝ))
    (hlogY_lo : L ^ ((3 / 5 : ℝ)) / 2 ≤ Real.log (Y : ℝ))
    (hkmax_1 : 1 ≤ k_max) (hkmax_le_5L1 : (k_max : ℝ) ≤ 5 * L ^ ((3 / 5 : ℝ)))
    (hgap_ge : c_gap * Real.sqrt L ≤ gap)
    (hL_C2 : (40 * C_2 / (η * c_gap ^ 2) + 2) ^ (5 : ℕ) ≤ L)
    (hL_exp : (400 * (Real.log (200 / η + 2) + 20) / min (c_gap ^ 2 / 60) (c_gap / 6) + 100) ^ (5 : ℕ) ≤ L)
    (hL_Y : (4000 * (Real.log (200 / η + 2) + 20)) ^ (5 : ℕ) ≤ L) :
    (k_max : ℝ) *
      ((if k_max ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ then (0 : ℝ)
        else C_2 * (c_gap * Real.sqrt L) ^ (-(2 : ℝ))) +
        34 * (Y : ℝ) ^ (-(1 / 100 : ℝ)) +
        2 * Real.exp (-(gap ^ 2 / (12 * (k_max : ℝ)))) +
        2 * Real.exp (-(gap / 6))) ≤ η := by
  have hL_pos : 0 < L := by linarith only [hL_10000]
  set L_1 : ℝ := L ^ ((3 / 5 : ℝ))
  have hL1_pos : 0 < L_1 := Real.rpow_pos_of_pos hL_pos _
  set L_slack : ℝ := c_gap * Real.sqrt L
  have hLslack_pos : 0 < L_slack := by dsimp only [L_slack]; positivity
  set c_exp : ℝ := min (c_gap ^ 2 / 60) (c_gap / 6)
  have hcexp_pos : 0 < c_exp := lt_min (by positivity) (by positivity)
  have hlog200_nn : 0 ≤ Real.log (200 / η + 2) :=
    Real.log_nonneg (by linarith only [show (0 : ℝ) < 200 / η by positivity])
  have hif_le : (if k_max ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ then (0 : ℝ) else C_2 * L_slack ^ (-(2 : ℝ))) ≤
      C_2 * L_slack ^ (-(2 : ℝ)) := by
    split_ifs
    · positivity
    · exact le_rfl
  -- Term 1: `k_max * C_2 * L_slack^(-2) ≤ η / 4`.
  have ht1 : (k_max : ℝ) * (C_2 * L_slack ^ (-(2 : ℝ))) ≤ η / 4 := by
    have h1 : (k_max : ℝ) * (C_2 * L_slack ^ (-(2 : ℝ))) ≤ (5 * L_1) * (C_2 * L_slack ^ (-(2 : ℝ))) :=
      mul_le_mul_of_nonneg_right hkmax_le_5L1 (by positivity)
    have hrew : (5 * L_1) * (C_2 * L_slack ^ (-(2 : ℝ))) = (5 * C_2 / c_gap ^ 2) * L ^ (-(2 / 5 : ℝ)) := by
      dsimp only [L_slack, L_1]
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        mul_pow, Real.sq_sqrt (le_of_lt hL_pos), Real.rpow_neg (le_of_lt hL_pos)]
      field_simp [ne_of_gt hcgap, ne_of_gt hL_pos, ne_of_gt (Real.rpow_pos_of_pos hL_pos (2 / 5 : ℝ))]
      have hmul : L ^ ((3 / 5 : ℝ)) * L ^ ((2 / 5 : ℝ)) = L := by rw [← Real.rpow_add hL_pos]; norm_num
      exact hmul
    have hL5 : 40 * C_2 / (η * c_gap ^ 2) + 2 ≤ L ^ ((1 / 5 : ℝ)) := by
      have h2' := Real.rpow_le_rpow (by positivity) hL_C2 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2'; norm_num at h2'; exact h2'
    have hL25 : 40 * C_2 / (η * c_gap ^ 2) + 2 ≤ L ^ ((2 / 5 : ℝ)) :=
      le_trans hL5 (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_10000]) (by norm_num))
    have hinv : (5 * C_2 / c_gap ^ 2) * L ^ (-(2 / 5 : ℝ)) ≤ η / 4 := by
      rw [Real.rpow_neg (le_of_lt hL_pos), ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
      have h3 : 5 * C_2 / c_gap ^ 2 ≤ (η / 4) * (40 * C_2 / (η * c_gap ^ 2) + 2) := by
        have : (η / 4) * (40 * C_2 / (η * c_gap ^ 2)) = 10 * C_2 / c_gap ^ 2 := by
          field_simp [ne_of_gt hη, ne_of_gt hcgap]; ring
        have hpos : 0 ≤ 5 * C_2 / c_gap ^ 2 := by positivity
        linarith only [this, hpos, hη,
          show 10 * C_2 / c_gap ^ 2 = 2 * (5 * C_2 / c_gap ^ 2) by ring,
          show (η / 4) * (40 * C_2 / (η * c_gap ^ 2) + 2) = (η / 4) * (40 * C_2 / (η * c_gap ^ 2)) + η / 2 by ring]
      have h4 := mul_le_mul_of_nonneg_left hL25 (show 0 ≤ η / 4 by positivity)
      linarith only [h3, h4]
    linarith only [h1, hrew, hinv]
  -- Term 2: `k_max * 34 * Y^(-1/100) ≤ η / 4`.
  have hL_fifth : 4000 * (Real.log (200 / η + 2) + 20) ≤ L ^ ((1 / 5 : ℝ)) := by
    have h2 := Real.rpow_le_rpow (by positivity) hL_Y (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
  have ht2 : (k_max : ℝ) * (34 * (Y : ℝ) ^ (-(1 / 100 : ℝ))) ≤ η / 4 := by
    have hY_rpow : (Y : ℝ) ^ (-(1 / 100 : ℝ)) ≤ Real.exp (-(L_1 / 200)) := by
      rw [Real.rpow_def_of_pos hY_pos]; apply Real.exp_le_exp.mpr; linarith only [hlogY_lo]
    have h1 : (k_max : ℝ) * (34 * (Y : ℝ) ^ (-(1 / 100 : ℝ))) ≤ 170 * L_1 * Real.exp (-(L_1 / 200)) := by
      have := mul_le_mul hkmax_le_5L1 (mul_le_mul_of_nonneg_left hY_rpow (by norm_num : (0 : ℝ) ≤ 34)) (by positivity) (by positivity)
      linarith only [this]
    have h2 : L_1 * Real.exp (-(L_1 / 400)) ≤ 400 := by
      have hge : L_1 / 400 ≤ Real.exp (L_1 / 400) := by linarith only [Real.add_one_le_exp (L_1 / 400)]
      have hmul := mul_le_mul_of_nonneg_right hge (show 0 ≤ Real.exp (-(L_1 / 400)) by positivity)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith only [hmul]
    have hsplit_e : Real.exp (-(L_1 / 200)) = Real.exp (-(L_1 / 400)) * Real.exp (-(L_1 / 400)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3' : Real.exp (-(L_1 / 400)) ≤ (200 / η + 2)⁻¹ * Real.exp (-200) := by
      rw [← Real.exp_log (show (0 : ℝ) < 200 / η + 2 by positivity), ← Real.exp_neg, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hle : L ^ ((1 / 5 : ℝ)) ≤ L_1 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_10000]) (by norm_num)
      linarith only [hL_fifth, hle, hlog200_nn]
    have hexp200 : Real.exp (-200) ≤ (1 / 1000000 : ℝ) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      have hge := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 200) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hge; linarith only [hge]
    have h4 : 170 * (L_1 * Real.exp (-(L_1 / 400))) * Real.exp (-(L_1 / 400)) ≤
        170 * 400 * ((200 / η + 2)⁻¹ * (1 / 1000000 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num))
        (le_trans h3' (mul_le_mul_of_nonneg_left hexp200 (by positivity))) (by positivity) (by positivity)
    have hinv : (200 / η + 2)⁻¹ ≤ η / 200 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity), mul_add]
      have : (η / 200) * (200 / η) = 1 := by field_simp [ne_of_gt hη]
      rw [this]; linarith only [hη]
    have h5 : 170 * 400 * ((200 / η + 2)⁻¹ * (1 / 1000000 : ℝ)) ≤ η / 4 := by
      linarith only [mul_le_mul_of_nonneg_right hinv (by norm_num : (0 : ℝ) ≤ 170 * 400 * (1 / 1000000 : ℝ)), hη]
    rw [hsplit_e] at h1
    linarith only [h1, h4, h5,
      show 170 * L_1 * (Real.exp (-(L_1 / 400)) * Real.exp (-(L_1 / 400))) =
        170 * (L_1 * Real.exp (-(L_1 / 400))) * Real.exp (-(L_1 / 400)) by ring]
  -- Terms 3 & 4: `k_max * 4 * exp(-c_exp * L^(2/5)) ≤ η / 2`.
  have hexp_cmp1 : c_exp * L ^ ((2 / 5 : ℝ)) ≤ gap ^ 2 / (12 * (k_max : ℝ)) := by
    have h1 : (c_gap * Real.sqrt L) ^ 2 ≤ gap ^ 2 := pow_le_pow_left₀ (by positivity) hgap_ge 2
    have h2 : (c_gap * Real.sqrt L) ^ 2 / (12 * (5 * L_1)) ≤ gap ^ 2 / (12 * (k_max : ℝ)) :=
      div_le_div₀ (by positivity) h1 (by positivity) (mul_le_mul_of_nonneg_left hkmax_le_5L1 (by norm_num))
    have hrew : (c_gap * Real.sqrt L) ^ 2 / (12 * (5 * L_1)) = (c_gap ^ 2 / 60) * L ^ ((2 / 5 : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hL_pos)]; dsimp only [L_1]
      have hdiv : L / L ^ ((3 / 5 : ℝ)) = L ^ ((2 / 5 : ℝ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hL_pos)]
        conv_lhs => arg 1; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL_pos]; norm_num
      field_simp [ne_of_gt hL1_pos]; rw [← hdiv]; field_simp [ne_of_gt hL1_pos]; ring
    have hmin := mul_le_mul_of_nonneg_right (min_le_left (c_gap ^ 2 / 60) (c_gap / 6)) (by positivity : 0 ≤ L ^ ((2 / 5 : ℝ)))
    linarith only [h2, hrew, hmin]
  have hexp_cmp2 : c_exp * L ^ ((2 / 5 : ℝ)) ≤ gap / 6 := by
    have h1 : L ^ ((2 / 5 : ℝ)) ≤ Real.sqrt L := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_10000]) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c_gap / 6 by positivity)
    have hmin := mul_le_mul_of_nonneg_right (min_le_right (c_gap ^ 2 / 60) (c_gap / 6)) (by positivity : 0 ≤ L ^ ((2 / 5 : ℝ)))
    linarith only [hgap_ge, h2, hmin]
  have ht34 : (k_max : ℝ) * (2 * Real.exp (-(gap ^ 2 / (12 * (k_max : ℝ)))) + 2 * Real.exp (-(gap / 6))) ≤ η / 2 := by
    have he1 : Real.exp (-(gap ^ 2 / (12 * (k_max : ℝ)))) ≤ Real.exp (-(c_exp * L ^ ((2 / 5 : ℝ)))) :=
      Real.exp_le_exp.mpr (by linarith only [hexp_cmp1])
    have he2 : Real.exp (-(gap / 6)) ≤ Real.exp (-(c_exp * L ^ ((2 / 5 : ℝ)))) :=
      Real.exp_le_exp.mpr (by linarith only [hexp_cmp2])
    set u : ℝ := (c_exp / 2) * L ^ ((2 / 5 : ℝ))
    have hL5_u : 400 * (Real.log (200 / η + 2) + 20) / c_exp + 100 ≤ L ^ ((1 / 5 : ℝ)) := by
      have h2 := Real.rpow_le_rpow (by positivity) hL_exp (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
    have hu_ge : 200 * (Real.log (200 / η + 2) + 20) ≤ u := by
      have h3 : 400 * (Real.log (200 / η + 2) + 20) / c_exp ≤ L ^ ((2 / 5 : ℝ)) :=
        le_trans (le_trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 100)) hL5_u)
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_10000]) (by norm_num))
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ c_exp / 2 by positivity)
      have hrew : (c_exp / 2) * (400 * (Real.log (200 / η + 2) + 20) / c_exp) = 200 * (Real.log (200 / η + 2) + 20) := by
        field_simp [ne_of_gt hcexp_pos]; ring
      dsimp only [u]; linarith only [h4, hrew]
    have hL1_le_expu : L_1 * Real.exp (-u) ≤ 1 := by
      have h1 : 100 ≤ (c_exp / 2) * L ^ ((1 / 5 : ℝ)) := by
        have h3' : 200 / c_exp ≤ L ^ ((1 / 5 : ℝ)) := by
          have h4' : 200 / c_exp ≤ 400 * (Real.log (200 / η + 2) + 20) / c_exp := by
            rw [div_le_div_iff_of_pos_right hcexp_pos]; linarith only [hlog200_nn]
          exact le_trans h4' (le_trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 100)) hL5_u)
        have h4' := mul_le_mul_of_nonneg_left h3' (show 0 ≤ c_exp / 2 by positivity)
        have hrew : (c_exp / 2) * (200 / c_exp) = 100 := by field_simp [ne_of_gt hcexp_pos]; ring
        linarith only [h4', hrew]
      have hu_ge_100 : 100 * L ^ ((1 / 5 : ℝ)) ≤ u := by
        have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ L ^ ((1 / 5 : ℝ)))
        have hrew : (c_exp / 2) * L ^ ((1 / 5 : ℝ)) * L ^ ((1 / 5 : ℝ)) = u := by
          dsimp only [u]; rw [mul_assoc, ← Real.rpow_add hL_pos]; norm_num
        linarith only [hmul, hrew]
      have hu_pos : 0 < u := by linarith only [hu_ge, hlog200_nn]
      have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hu_pos) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      have hu3 : u ^ (3 : ℕ) / 6 ≤ Real.exp u := by
        have : 0 ≤ 1 + u + u ^ 2 / 2 := by positivity
        linarith only [hsum, this]
      have hL1_u3 : L_1 ≤ u ^ (3 : ℕ) / 6 := by
        have h3 := pow_le_pow_left₀ (by positivity) hu_ge_100 3
        rw [mul_pow, ← Real.rpow_natCast (L ^ ((1 / 5 : ℝ))), ← Real.rpow_mul (le_of_lt hL_pos)] at h3
        norm_num at h3; dsimp only [L_1]; linarith only [h3, hL1_pos]
      have h2 := mul_le_mul_of_nonneg_right (le_trans hL1_u3 hu3) (show 0 ≤ Real.exp (-u) by positivity)
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
    have hexp_u : Real.exp (-u) ≤ (200 / η + 2)⁻¹ * Real.exp (-200) := by
      rw [← Real.exp_log (show (0 : ℝ) < 200 / η + 2 by positivity), ← Real.exp_neg, ← Real.exp_add]
      apply Real.exp_le_exp.mpr; linarith only [hu_ge, hlog200_nn]
    have hexp200 : Real.exp (-200) ≤ (1 / 1000 : ℝ) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
      have hge := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 200) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hge; linarith only [hge]
    have hsplit_2u : Real.exp (-(c_exp * L ^ ((2 / 5 : ℝ)))) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
    have hbd1 : (k_max : ℝ) * (2 * Real.exp (-(gap ^ 2 / (12 * (k_max : ℝ)))) + 2 * Real.exp (-(gap / 6))) ≤
        20 * (L_1 * Real.exp (-u)) * Real.exp (-u) := by
      have h1 := mul_le_mul hkmax_le_5L1 (show 2 * Real.exp (-(gap ^ 2 / (12 * (k_max : ℝ)))) + 2 * Real.exp (-(gap / 6)) ≤
        4 * Real.exp (-(c_exp * L ^ ((2 / 5 : ℝ)))) by linarith only [he1, he2]) (by positivity) (by positivity)
      rw [hsplit_2u] at h1
      linarith only [h1, show 5 * L_1 * (4 * (Real.exp (-u) * Real.exp (-u))) = 20 * (L_1 * Real.exp (-u)) * Real.exp (-u) by ring]
    have hinv : (200 / η + 2)⁻¹ ≤ η / 200 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity), mul_add]
      have : (η / 200) * (200 / η) = 1 := by field_simp [ne_of_gt hη]
      rw [this]; linarith only [hη]
    have hbd2 : 20 * (L_1 * Real.exp (-u)) * Real.exp (-u) ≤ 20 * 1 * ((η / 200) * (1 / 1000 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL1_le_expu (by norm_num))
        (le_trans hexp_u (mul_le_mul hinv hexp200 (by positivity) (by positivity))) (by positivity) (by positivity)
    linarith only [hbd1, hbd2, hη]
  have hmul_if := mul_le_mul_of_nonneg_left hif_le (Nat.cast_nonneg k_max)
  have h1_if : (k_max : ℝ) * (if k_max ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ then (0 : ℝ) else C_2 * L_slack ^ (-(2 : ℝ))) ≤ η / 4 :=
    le_trans hmul_if ht1
  have hdist : (k_max : ℝ) * ((if k_max ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ then (0 : ℝ) else C_2 * L_slack ^ (-(2 : ℝ))) +
      34 * (Y : ℝ) ^ (-(1 / 100 : ℝ)) + 2 * Real.exp (-(gap ^ 2 / (12 * (k_max : ℝ)))) + 2 * Real.exp (-(gap / 6))) =
      (k_max : ℝ) * (if k_max ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ then (0 : ℝ) else C_2 * L_slack ^ (-(2 : ℝ))) +
      (k_max : ℝ) * (34 * (Y : ℝ) ^ (-(1 / 100 : ℝ))) +
      (k_max : ℝ) * (2 * Real.exp (-(gap ^ 2 / (12 * (k_max : ℝ)))) + 2 * Real.exp (-(gap / 6))) := by ring
  rw [hdist]
  exact le_trans (add_le_add (add_le_add h1_if ht2) ht34) (by linarith only [hη])

/-- Factored Phase-2 upper-bound tail (`G_up`): uniformly over ALL `Y` with `L_1 / 2 ≤ log Y ≤ L`,
the event `L_cur_up ≤ Real.log M ∧ ∃ k ≤ k_max, syracuseIter k M ≤ B_X` has probability `≤ η`! -/
private theorem phase1_upper_G_up_tail_ab {t δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    let ρ : ℝ := (1 / 5 : ℝ) * tvBeta
    ∃ L_up : ℝ, 10000 ≤ L_up ∧
      ∀ {X Y m' : ℕ}, L_up ≤ Real.log (X : ℝ) →
        (Real.log (X : ℝ)) ^ ((3 / 5 : ℝ)) / 2 ≤ Real.log (Y : ℝ) →
        Real.log (Y : ℝ) ≤ Real.log (X : ℝ) →
        m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊ →
        ∀ Z' : ZMod (3 ^ m'),
          let L := Real.log (X : ℝ)
          let L_1 := L ^ ((3 / 5 : ℝ))
          let L_cur_up := L_1 + (t + δ / 3) * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L
          let k_max := ⌊syrMu * L_1 + t * syrSigma * Real.sqrt L⌋₊ + 10
          let B_X := Real.exp ((δ / 16) * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L)
          probDyadicOddMod3 Y m' Z' (fun M => L_cur_up ≤ Real.log (M : ℝ) ∧
            ∃ k ≤ k_max, (syracuseIter k M : ℝ) ≤ B_X) ≤ η := by
  set ρ : ℝ := (1 / 5 : ℝ) * tvBeta
  obtain ⟨D_2, L_02, C_2, hD2_pos, hL02_400, hC2_pos, hno_early⟩ := probDyadicOddMod3_no_early_drop
  set c_gap : ℝ := (δ / 8) * syrSigma * Real.log (4 / 3 : ℝ)
  have hcgap_pos : 0 < c_gap := by have := syrSigma_pos; have := log_four_thirds_pos_ab; positivity
  obtain ⟨L_rt, hLrt_400, hrt_bd⟩ := sqrt_mul_log_le_rpow_three_fifths (c := 1) one_pos
  have hlog200_nn : 0 ≤ Real.log (200 / η + 2) :=
    Real.log_nonneg (by linarith only [show (0 : ℝ) < 200 / η by positivity])
  set c_exp : ℝ := min (c_gap ^ 2 / 60) (c_gap / 6)
  have hcexp_pos : 0 < c_exp := lt_min (by positivity) (by positivity)
  set L_req1 : ℝ := max (max L_rt ((2 * L_02 + 100) ^ (2 : ℕ)))
    (max ((2 * L_02 / c_gap + 2) ^ (2 : ℕ)) (((|t| + 1) * syrSigma + 20) ^ (10 : ℕ) + 1))
  set L_req2 : ℝ := max ((40 * C_2 / (η * c_gap ^ 2) + 2) ^ (5 : ℕ))
    ((40 * D_2 * 5 / c_gap + 2) ^ (10 : ℕ) + 1)
  set L_req3 : ℝ := max ((400 * (Real.log (200 / η + 2) + 20) / c_exp + 100) ^ (5 : ℕ))
    ((4000 * (Real.log (200 / η + 2) + 20)) ^ (5 : ℕ) + 10000)
  set L_up : ℝ := max (max L_req1 L_req2) (max L_req3 ((100 / c_gap + 10) ^ (2 : ℕ)))
  refine ⟨L_up, le_trans (le_add_of_nonneg_left (show (0 : ℝ) ≤ (4000 * (Real.log (200 / η + 2) + 20)) ^ (5 : ℕ) by positivity))
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))), ?_⟩
  intro X Y m' hlogX_ge hlogY_lo hlogY_hi hm' Z'
  dsimp only
  set L : ℝ := Real.log (X : ℝ)
  set L_1 : ℝ := L ^ ((3 / 5 : ℝ))
  set L_cur_up : ℝ := L_1 + (t + δ / 3) * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L
  set k_max : ℕ := ⌊syrMu * L_1 + t * syrSigma * Real.sqrt L⌋₊ + 10
  set B_X : ℝ := Real.exp ((δ / 16) * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L)
  have hLreq1 : L_req1 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogX_ge)
  have hLreq2 : L_req2 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogX_ge)
  have hLreq3 : L_req3 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlogX_ge)
  have hLreq4 : (100 / c_gap + 10) ^ (2 : ℕ) ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlogX_ge)
  have hL_10000 : 10000 ≤ L :=
    le_trans (le_add_of_nonneg_left (show (0 : ℝ) ≤ (4000 * (Real.log (200 / η + 2) + 20)) ^ (5 : ℕ) by positivity))
      (le_trans (le_max_right _ _) hLreq3)
  have hL_pos : 0 < L := by linarith only [hL_10000]
  have hL1_pos : 0 < L_1 := Real.rpow_pos_of_pos hL_pos _
  have hL1_ge_sqrt : Real.sqrt L ≤ L_1 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_10000]) (by norm_num)
  have hL1_ge_L02 : 2 * L_02 + 100 ≤ L_1 := by
    have h1 : (2 * L_02 + 100) ^ (2 : ℕ) ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLreq1)
    have h2 := Real.sqrt_le_sqrt h1; rw [Real.sqrt_sq (by linarith only [hL02_400])] at h2
    exact le_trans h2 hL1_ge_sqrt
  have hlogY_400 : 400 ≤ Real.log (Y : ℝ) := by linarith only [hlogY_lo, hL1_ge_L02, hL02_400]
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by
    rcases Nat.eq_zero_or_pos Y with rfl | hp
    · simp at hlogY_400; linarith
    · exact hp)
  -- Case 1: `Real.log (Y : ℝ) < L_cur_up` → event is identically FALSE on `dyadicOddMod3 Y m' Z'`!
  by_cases hY_lt : Real.log (Y : ℝ) < L_cur_up
  · have hzero : probDyadicOddMod3 Y m' Z' (fun M => L_cur_up ≤ Real.log (M : ℝ) ∧
        ∃ k ≤ k_max, (syracuseIter k M : ℝ) ≤ B_X) = 0 := by
      have hcongr := probDyadicOddMod3_congr Y m' Z'
        (E := fun M => L_cur_up ≤ Real.log (M : ℝ) ∧ ∃ k ≤ k_max, (syracuseIter k M : ℝ) ≤ B_X)
        (F := fun _ => False) (fun M hM => by
          simp only [iff_false, not_and]; intro hge _
          have hM_le : M ≤ Y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hM).1).2
          have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by
            have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hM).1).1; omega)
          have := Real.log_le_log hM_pos (by exact_mod_cast hM_le : (M : ℝ) ≤ (Y : ℝ))
          linarith only [hge, this, hY_lt])
      rw [hcongr]
      have hm'_sqrt : m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ :=
        le_trans hm' (Nat.floor_mono (Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_right (min_le_left 1 (100 * ρ)) (by linarith only [hlogY_400] : 0 ≤ Real.log (Y : ℝ))
          linarith only [this])))
      rw [probDyadicOddMod3_const_prop_ab hlogY_400 hm'_sqrt Z' False]; simp
    rw [hzero]; positivity
  -- Case 2: `L_cur_up ≤ Real.log (Y : ℝ) ≤ L` → apply `probDyadicOddMod3_no_early_drop`!
  push Not at hY_lt
  have hmono : probDyadicOddMod3 Y m' Z' (fun M => L_cur_up ≤ Real.log (M : ℝ) ∧
      ∃ k ≤ k_max, (syracuseIter k M : ℝ) ≤ B_X) ≤
      probDyadicOddMod3 Y m' Z' (fun M => ∃ k ≤ k_max, (syracuseIter k M : ℝ) ≤ B_X) :=
    probDyadicOddMod3_mono Y m' Z' (fun _ _ h => h.2)
  have hkmax_1 : 1 ≤ k_max := by dsimp only [k_max]; omega
  have hsmall_t : ((|t| + 1) * syrSigma + 20) * Real.sqrt L ≤ L_1 := by
    have hnn_t : 0 ≤ (|t| + 1) * syrSigma + 20 := by have := syrSigma_pos; positivity
    have h1 : ((|t| + 1) * syrSigma + 20) ^ (10 : ℕ) ≤ L :=
      le_trans (le_add_of_nonneg_right zero_le_one) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLreq1))
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn_t] at h2; norm_num at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg L)
    have hrew : L ^ ((1 / 10 : ℝ)) * Real.sqrt L = L_1 := by
      dsimp only [L_1]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; norm_num
    linarith only [h3, hrew]
  have hsyr1 : (1 : ℝ) ≤ syrMu := by unfold syrMu; rw [one_le_div log_four_thirds_pos_ab]; exact le_of_lt log_four_thirds_lt_one_ab
  have hsyr4 : syrMu ≤ 4 := by unfold syrMu; rw [div_le_iff₀ log_four_thirds_pos_ab]; linarith only [log_four_thirds_gt_quarter_ab]
  have harg_nn : 0 ≤ syrMu * L_1 + t * syrSigma * Real.sqrt L := by
    have h1 : -((|t| + 1) * syrSigma * Real.sqrt L) ≤ t * syrSigma * Real.sqrt L := by
      have := mul_le_mul_of_nonneg_right (show -(|t| + 1) ≤ t by linarith only [neg_le_abs t])
        (show 0 ≤ syrSigma * Real.sqrt L by have := syrSigma_pos; positivity)
      linarith only [this]
    have h2 : L_1 ≤ syrMu * L_1 := by nlinarith only [hsyr1, hL1_pos]
    have h3 : 0 ≤ 20 * Real.sqrt L := by positivity
    linarith only [h1, h2, hsmall_t, h3]
  have hkmax_hi : (k_max : ℝ) ≤ syrMu * L_1 + t * syrSigma * Real.sqrt L + 10 := by
    have hfl := Nat.floor_le harg_nn
    have hcast : (k_max : ℝ) = (⌊syrMu * L_1 + t * syrSigma * Real.sqrt L⌋₊ : ℝ) + 10 := by push_cast [k_max]; rfl
    linarith only [hfl, hcast]
  have hkmax_le_5L1 : (k_max : ℝ) ≤ 5 * L_1 := by
    have hrt1 : (1 : ℝ) ≤ Real.sqrt L := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ L by linarith only [hL_10000]); rwa [Real.sqrt_one] at this
    have h1 : t * syrSigma * Real.sqrt L ≤ (|t| + 1) * syrSigma * Real.sqrt L := by
      have := mul_le_mul_of_nonneg_right (show t ≤ |t| + 1 by linarith only [le_abs_self t])
        (show 0 ≤ syrSigma * Real.sqrt L by have := syrSigma_pos; positivity)
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_right hsyr4 (le_of_lt hL1_pos)
    linarith only [hkmax_hi, h1, h2, hsmall_t, hrt1]
  have hcgap_rt_ge : 100 ≤ c_gap * Real.sqrt L := by
    have h2 := Real.sqrt_le_sqrt hLreq4; rw [Real.sqrt_sq (by positivity)] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hcgap_pos)
    have hrew : c_gap * (100 / c_gap + 10) = 100 + 10 * c_gap := by field_simp [ne_of_gt hcgap_pos]
    linarith only [h3, hrew, hcgap_pos]
  have hdrift_Y : 2 * c_gap * Real.sqrt L ≤ Real.log (Y : ℝ) - (k_max : ℝ) * Real.log (4 / 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hkmax_hi (le_of_lt log_four_thirds_pos_ab)
    have hsyr_mul : syrMu * L_1 * Real.log (4 / 3 : ℝ) = L_1 := by unfold syrMu; field_simp [ne_of_gt log_four_thirds_pos_ab]
    have hrew : (syrMu * L_1 + t * syrSigma * Real.sqrt L + 10) * Real.log (4 / 3 : ℝ) =
        L_1 + t * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L + 10 * Real.log (4 / 3 : ℝ) := by
      linarith only [hsyr_mul, show (syrMu * L_1 + t * syrSigma * Real.sqrt L + 10) * Real.log (4 / 3 : ℝ) =
        syrMu * L_1 * Real.log (4 / 3 : ℝ) + t * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L + 10 * Real.log (4 / 3 : ℝ) by ring]
    have hc_eq : (δ / 3) * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L = (8 / 3 : ℝ) * (c_gap * Real.sqrt L) := by
      dsimp only [c_gap]; ring
    have hcur_eq : L_cur_up = L_1 + t * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L + (8 / 3 : ℝ) * (c_gap * Real.sqrt L) := by
      dsimp only [L_cur_up]; linarith only [hc_eq,
        show (t + δ / 3) * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L =
          t * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L + (δ / 3) * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L by ring]
    linarith only [hY_lt, h1, hrew, hcur_eq, log_four_thirds_lt_one_ab, hcgap_rt_ge]
  set L_slack : ℝ := c_gap * Real.sqrt L
  have hLslack_ge : L_02 ≤ L_slack := by
    have h1 : (2 * L_02 / c_gap + 2) ^ (2 : ℕ) ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hLreq1)
    have h2 := Real.sqrt_le_sqrt h1; rw [Real.sqrt_sq (by linarith only [hL02_400, hcgap_pos, div_pos (by linarith only [hL02_400] : (0 : ℝ) < 2 * L_02) hcgap_pos])] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hcgap_pos)
    have hrew : c_gap * (2 * L_02 / c_gap + 2) = 2 * L_02 + 2 * c_gap := by field_simp [ne_of_gt hcgap_pos]
    dsimp only [L_slack]; linarith only [h3, hrew, hL02_400, hcgap_pos]
  have hbranch : k_max ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ ∨
      (L_02 ≤ L_slack ∧ L_slack + D_2 * Real.sqrt (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) ≤
        Real.log (Y : ℝ) - (k_max : ℝ) * Real.log (4 / 3 : ℝ)) := by
    by_cases hkb : k_max ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊
    · exact Or.inl hkb
    · right
      refine ⟨hLslack_ge, ?_⟩
      have hlogY_le_36L1 : Real.log (Y : ℝ) ≤ 36 * L_1 := by
        have h1 : (1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2 < (k_max : ℝ) + 1 := by
          have hlt := Nat.lt_floor_add_one ((1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2)
          have hge : (⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ : ℝ) + 1 ≤ (k_max : ℝ) := by
            exact_mod_cast (show ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ + 1 ≤ k_max by omega)
          linarith only [hlt, hge]
        have h2 : (1 / 5 : ℝ) * Real.log (Y : ℝ) < ((k_max : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ log_two_pos_ab).mp h1
        have h3 := mul_lt_mul_of_pos_left log_two_lt_one_ab (show (0 : ℝ) < (k_max : ℝ) + 1 by positivity)
        have hL1_10 : 10 ≤ L_1 := by linarith only [hL1_ge_L02, hL02_400]
        linarith only [h2, h3, hkmax_le_5L1, hL1_10]
      have hrt_le : D_2 * Real.sqrt (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) ≤ c_gap * Real.sqrt L := by
        have hloglog : Real.log (Real.log (Y : ℝ)) ≤ Real.log L := Real.log_le_log (by linarith only [hlogY_400]) hlogY_hi
        have hrt1 : Real.sqrt (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) ≤ 6 * Real.sqrt (L_1 * Real.log L) := by
          have hprod : Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ)) ≤ 36 * (L_1 * Real.log L) := by
            have := mul_le_mul hlogY_le_36L1 hloglog (Real.log_nonneg (by linarith only [hlogY_400])) (by positivity)
            linarith only [this]
          have h2 := Real.sqrt_le_sqrt hprod
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 36), show (36 : ℝ) = 6 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at h2
          exact h2
        have hlogL_le : Real.log L ≤ 10 * L ^ ((1 / 10 : ℝ)) := by
          have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1 / 10 : ℝ))
          rw [Real.log_rpow hL_pos] at h1; linarith only [h1]
        have hrt2 : Real.sqrt (L_1 * Real.log L) ≤ 4 * L ^ ((7 / 20 : ℝ)) := by
          have hmul : L_1 * Real.log L ≤ 16 * L ^ ((7 / 10 : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hlogL_le (le_of_lt hL1_pos)
            have hrew : L_1 * (10 * L ^ ((1 / 10 : ℝ))) = 10 * L ^ ((7 / 10 : ℝ)) := by
              dsimp only [L_1]; rw [mul_left_comm, ← Real.rpow_add hL_pos]; norm_num
            have : 0 ≤ L ^ ((7 / 10 : ℝ)) := by positivity
            linarith only [h1, hrew, this]
          have h2 := Real.sqrt_le_sqrt hmul
          have h3 : Real.sqrt (16 * L ^ ((7 / 10 : ℝ))) = 4 * L ^ ((7 / 20 : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hL_pos)]; norm_num
          linarith only [h2, h3]
        have hL10 : 40 * D_2 * 5 / c_gap ≤ L ^ ((1 / 10 : ℝ)) := by
          have h1 : (40 * D_2 * 5 / c_gap + 2) ^ (10 : ℕ) ≤ L :=
            le_trans (le_add_of_nonneg_right zero_le_one) (le_trans (le_max_right _ _) hLreq2)
          have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2
          exact le_trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2)) h2
        have hL15 : 40 * D_2 * 5 / c_gap ≤ L ^ ((3 / 20 : ℝ)) :=
          le_trans hL10 (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_10000]) (by norm_num))
        have hmul := mul_le_mul_of_nonneg_left hL15 (show 0 ≤ c_gap * L ^ ((7 / 20 : ℝ)) by positivity)
        have hrewL : c_gap * L ^ ((7 / 20 : ℝ)) * (40 * D_2 * 5 / c_gap) = 200 * D_2 * L ^ ((7 / 20 : ℝ)) := by
          field_simp [ne_of_gt hcgap_pos]; ring
        have hrewR : c_gap * L ^ ((7 / 20 : ℝ)) * L ^ ((3 / 20 : ℝ)) = c_gap * Real.sqrt L := by
          rw [mul_assoc, ← Real.rpow_add hL_pos, show (7 / 20 : ℝ) + 3 / 20 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        have hcomb : D_2 * Real.sqrt (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) ≤ 24 * D_2 * L ^ ((7 / 20 : ℝ)) := by
          have := mul_le_mul_of_nonneg_left
            (le_trans hrt1 (show 6 * Real.sqrt (L_1 * Real.log L) ≤ 24 * L ^ ((7 / 20 : ℝ)) by linarith only [hrt2]))
            (le_of_lt hD2_pos)
          linarith only [this]
        have hnn : 0 ≤ D_2 * L ^ ((7 / 20 : ℝ)) := by positivity
        linarith only [hcomb, hmul, hrewL, hrewR, hnn]
      dsimp only [L_slack]; linarith only [hdrift_Y, hrt_le]
  have hne := hno_early (Y := Y) (m := k_max) (m' := m') (Z' := Z') (B := B_X) (L_slack := L_slack)
    hlogY_400 hkmax_1 (Real.exp_pos _) (by
      rw [Real.log_exp]
      have hBX_eq : (δ / 16) * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L = (1 / 2 : ℝ) * (c_gap * Real.sqrt L) := by
        dsimp only [c_gap]; ring
      linarith only [hdrift_Y, hBX_eq, hcgap_rt_ge])
    hm' hbranch
  have hgap_ge : c_gap * Real.sqrt L ≤ Real.log (Y : ℝ) - (k_max : ℝ) * Real.log (4 / 3 : ℝ) - Real.log B_X - 2 := by
    dsimp only [B_X]; rw [Real.log_exp]
    have hBX_eq : (δ / 16) * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L = (1 / 2 : ℝ) * (c_gap * Real.sqrt L) := by
      dsimp only [c_gap]; ring
    linarith only [hdrift_Y, hBX_eq, hcgap_rt_ge]
  have hcomb := phase1_upper_tail_terms_ab hC2_pos hcgap_pos hη hL_10000 hY_pos hlogY_lo
    hkmax_1 hkmax_le_5L1 hgap_ge
    (le_trans (le_max_left _ _) hLreq2)
    (le_trans (le_max_left _ _) hLreq3)
    (le_trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 10000)) (le_trans (le_max_right _ _) hLreq3))
  exact le_trans hmono (le_trans hne hcomb)

/-- **Dyadic Syracuse Upper Bound (`syr_almost_bounded_clt_dyadic_upper`)**:
For EVERY `f : ℕ → ℝ` with `log(f n) / √(log n) → 0`, EVERY `t : ℝ`, and EVERY `η > 0`,
for all sufficiently large `X`, `probDyadicOddMod3 X 0 0 (SyrHit t f) ≤ gaussianCDF t + η`. -/
private theorem syr_almost_bounded_clt_dyadic_upper {f : ℕ → ℝ}
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (t : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      probDyadicOddMod3 X 0 0 (fun N =>
        ∃ j : ℕ, (j : ℝ) ≤ syrMu * Real.log (N : ℝ) + t * syrSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          (syracuseIter j N : ℝ) ≤ f N) ≤ gaussianCDF t + η := by
  set ρ : ℝ := (1 / 5 : ℝ) * tvBeta
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  have hρ0 : 0 < ρ := by positivity
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := by dsimp only [ρ]; linarith
  set δ : ℝ := min η 1 / 8
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ η / 8 := by dsimp only [δ]; linarith [min_le_left η 1]
  set c_f : ℝ := (δ / 16) * syrSigma * Real.log (4 / 3 : ℝ)
  have hcf_pos : 0 < c_f := by have := syrSigma_pos; have := log_four_thirds_pos_ab; positivity
  obtain ⟨N_f, hNf⟩ := Metric.tendsto_atTop.mp hf_slow c_f hcf_pos
  obtain ⟨D_1, L_01, C_1, hD1_pos, hL01_400, hC1_pos, hdyn1⟩ :=
    dynamic_pushforward_transfer_general 1 (by omega) hρ0 hρle
  obtain ⟨L_ed, hLed_10000, hed⟩ := probDyadicOddMod3_early_drop_three_fifths (η := η / 8) (by positivity)
  obtain ⟨L_up, hLup_10000, hup_tail⟩ := phase1_upper_G_up_tail_ab (t := t) (δ := δ) (η := η / 8) hδ_pos (by positivity)
  obtain ⟨C_BE, hCBE_pos, hBE⟩ := syrSumLaw_ge_berry_esseen_ab
  obtain ⟨L_rt, hLrt_400, hrt_bd⟩ := sqrt_mul_log_le_rpow_three_fifths (c := (1 / 4 : ℝ) / (D_1 + 1)) (by positivity)
  set L_req1 : ℝ := max (max L_rt L_ed) (max L_up (max ((2 * L_01 + 40) ^ (2 : ℕ)) ((16 * C_1 / η + 2) ^ (2 : ℕ))))
  set L_req2 : ℝ := max ((16 * C_BE / η + 2) ^ (2 : ℕ)) ((4 * c_f + 4) ^ (10 : ℕ) + 1)
  set L_req3 : ℝ := (((|t| + δ + 1) * 100 + 20) / ((δ / 6) * syrSigma * Real.log (4 / 3 : ℝ))) ^ (5 : ℕ) + 10000
  set L_min : ℝ := max (max L_req1 L_req2) L_req3
  set X₀ : ℕ := max (2 * N_f + 4) (⌈Real.exp L_min⌉₊ + 1)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX_Nf : 2 * N_f + 4 ≤ X := le_trans (le_max_left _ _) hX
  have hlogX_ge : L_min ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_min ≤ (X : ℝ) := by
      have hc := Nat.le_ceil (Real.exp L_min)
      have hle : (⌈Real.exp L_min⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hX
      linarith only [hc, hle]
    have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
  set L : ℝ := Real.log (X : ℝ)
  set L_1 : ℝ := L ^ ((3 / 5 : ℝ))
  set m₁ : ℕ := ⌊syrMu * (L - L_1)⌋₊
  set L_cur_up : ℝ := L_1 + (t + δ / 3) * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L
  set k_max : ℕ := ⌊syrMu * L_1 + t * syrSigma * Real.sqrt L⌋₊ + 10
  set B_X : ℝ := Real.exp (c_f * Real.sqrt L)
  set S_hi : ℝ := 2 * (m₁ : ℝ) - (t + δ / 2) * Real.sqrt (2 * (m₁ : ℝ))
  have hLreq1 : L_req1 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogX_ge)
  have hLreq2 : L_req2 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogX_ge)
  have hLreq3 : L_req3 ≤ L := le_trans (le_max_right _ _) hlogX_ge
  have hL_10000 : 10000 ≤ L := by
    have hLup_le : L_up ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hLreq1)
    exact le_trans hLup_10000 hLup_le
  have hL_pos : 0 < L := by linarith only [hL_10000]
  have hL1_pos : 0 < L_1 := Real.rpow_pos_of_pos hL_pos _
  have hL1_ge_sqrt : Real.sqrt L ≤ L_1 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_10000]) (by norm_num)
  have hL1_ge_L01 : 2 * L_01 + 40 ≤ L_1 := by
    have h1 : (2 * L_01 + 40) ^ (2 : ℕ) ≤ L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLreq1))
    have h2 := Real.sqrt_le_sqrt h1; rw [Real.sqrt_sq (by linarith only [hL01_400])] at h2
    exact le_trans h2 hL1_ge_sqrt
  have hL1_le_half : L_1 ≤ (1 / 2 : ℝ) * L := by
    have h1 : (2 : ℝ) ≤ L ^ ((2 / 5 : ℝ)) := by
      have h2 : (2 : ℝ) ^ (5 : ℕ) ≤ L ^ (2 : ℕ) := by nlinarith only [hL_10000]
      have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 5)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h3
      norm_num at h3; exact h3
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hL1_pos)
    have hrew : L_1 * L ^ ((2 / 5 : ℝ)) = L := by dsimp only [L_1]; rw [← Real.rpow_add hL_pos]; norm_num
    linarith only [hmul, hrew]
  have hm1_hi : (m₁ : ℝ) ≤ syrMu * (L - L_1) :=
    Nat.floor_le (mul_nonneg (le_of_lt syrMu_pos) (by linarith only [hL1_le_half, hL_pos]))
  have hm1_lo : syrMu * (L - L_1) - 1 ≤ (m₁ : ℝ) := by
    have := Nat.lt_floor_add_one (syrMu * (L - L_1)); dsimp only [m₁]; linarith only [this]
  have hm1_ge_halfL : (1 / 4 : ℝ) * L ≤ (m₁ : ℝ) := by
    have hsyr1 : (1 : ℝ) ≤ syrMu := by unfold syrMu; rw [one_le_div log_four_thirds_pos_ab]; exact le_of_lt log_four_thirds_lt_one_ab
    have h1 := mul_le_mul_of_nonneg_right hsyr1 (show 0 ≤ L - L_1 by linarith only [hL1_le_half, hL_pos])
    linarith only [hm1_lo, h1, hL1_le_half, hL_10000]
  have hm1_ge_ρ : ρ * L ≤ (m₁ : ℝ) := by
    have hρ_le_qtr : ρ ≤ 1 / 4 := by have htb := tvBeta_bounds_ab.2; dsimp only [ρ]; linarith only [htb]
    have h1 := mul_le_mul_of_nonneg_right hρ_le_qtr (le_of_lt hL_pos)
    linarith only [hm1_ge_halfL, h1]
  have hm1_1 : 1 ≤ m₁ := by exact_mod_cast (show (1 : ℝ) ≤ (m₁ : ℝ) by linarith only [hm1_ge_halfL, hL_10000])
  have hdrift_lo : L_1 ≤ L - (m₁ : ℝ) * Real.log (4 / 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hm1_hi (le_of_lt log_four_thirds_pos_ab)
    have hrew : syrMu * (L - L_1) * Real.log (4 / 3 : ℝ) = L - L_1 := by unfold syrMu; field_simp [ne_of_gt log_four_thirds_pos_ab]
    linarith only [h1, hrew]
  -- Bound `f N ≤ B_X ≤ exp(L_1 / 4)` for all `N ∈ dyadicOddMod3 X 0 0`!
  have hBX_le_expL1 : B_X ≤ Real.exp (L_1 / 4) := by
    apply Real.exp_le_exp.mpr
    have h1 : (4 * c_f + 4) ^ (10 : ℕ) ≤ L :=
      le_trans (le_add_of_nonneg_right zero_le_one) (le_trans (le_max_right _ _) hLreq2)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg L)
    have hrew : L ^ ((1 / 10 : ℝ)) * Real.sqrt L = L_1 := by
      dsimp only [L_1]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]; norm_num
    linarith only [h3, hrew, Real.sqrt_nonneg L]
  have hf_le_BX : ∀ N ∈ dyadicOddMod3 X 0 0, f N ≤ B_X := by
    intro N hN
    have hNgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).1
    have hNle := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).2
    have hN_ge : N_f ≤ N := by omega
    have hdist := hNf N hN_ge
    rw [Real.dist_eq, sub_zero] at hdist
    have hlogN_le : Real.log (N : ℝ) ≤ L := Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hNle)
    have hlogN_pos : 0 < Real.log (N : ℝ) := by
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (X : ℝ) / 2 < (N : ℝ) := by
        have : X < 2 * N := by omega
        have hR : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast this
        linarith only [hR]
      have h2 := Real.log_lt_log (by positivity) h1
      rw [Real.log_div (ne_of_gt hX_pos) (by norm_num)] at h2
      linarith only [h2, log_two_lt_one_ab, hL_10000]
    by_cases hfpos : 0 < f N
    · have hlogf_le : Real.log (f N) ≤ c_f * Real.sqrt (Real.log (N : ℝ)) := by
        have h1 := (abs_lt.mp hdist).2
        exact le_of_lt ((div_lt_iff₀ (Real.sqrt_pos.mpr hlogN_pos)).mp h1)
      have h2 := le_trans hlogf_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlogN_le) (le_of_lt hcf_pos))
      have h3 := Real.exp_le_exp.mpr h2
      rwa [Real.exp_log hfpos] at h3
    · push Not at hfpos; exact le_trans hfpos (le_of_lt (Real.exp_pos _))
  -- Pointwise decomposition of `SyrHit t f`:
  -- Either `∃ j ≤ m₁, S^j N ≤ exp(L_1 / 4)`, OR `S_hi ≤ S_{m₁} N`, OR `G_up (S^{m₁} N)`!
  set G_up : ℕ → Prop := fun M => L_cur_up ≤ Real.log (M : ℝ) ∧ ∃ k ≤ k_max, (syracuseIter k M : ℝ) ≤ B_X
  have hpw_up : ∀ N ∈ dyadicOddMod3 X 0 0,
      (∃ j : ℕ, (j : ℝ) ≤ syrMu * Real.log (N : ℝ) + t * syrSigma * Real.sqrt (Real.log (N : ℝ)) ∧
        (syracuseIter j N : ℝ) ≤ f N) →
      (∃ j ≤ m₁, (syracuseIter j N : ℝ) ≤ Real.exp (L_1 / 4)) ∨
      (S_hi ≤ ((syracuseVals m₁ N).sum : ℝ) ∨ G_up (syracuseIter m₁ N)) := by
    intro N hN ⟨j, hjle, hjf⟩
    have hjB : (syracuseIter j N : ℝ) ≤ B_X := le_trans hjf (hf_le_BX N hN)
    by_cases hjm : j ≤ m₁
    · exact Or.inl ⟨j, hjm, le_trans hjB hBX_le_expL1⟩
    · right
      by_cases hS : S_hi ≤ ((syracuseVals m₁ N).sum : ℝ)
      · exact Or.inl hS
      · right; push Not at hjm hS
        have hModd : Odd N := (Finset.mem_filter.mp hN).2.1
        have hNgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).1
        have hNle := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).2
        have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlogN_le : Real.log (N : ℝ) ≤ L := Real.log_le_log hN_pos (by exact_mod_cast hNle)
        have hlogN_ge_sub1 : L - 1 ≤ Real.log (N : ℝ) := by
          have h1 : (X : ℝ) / 2 < (N : ℝ) := by
            have : X < 2 * N := by omega
            have hR : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast this
            linarith only [hR]
          have h2 := Real.log_lt_log (by positivity) h1
          rw [Real.log_div (ne_of_gt hX_pos) (by norm_num)] at h2
          linarith only [h2, log_two_lt_one_ab]
        have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge_sub1, hL_10000]
        constructor
        · -- `L_cur_up ≤ Real.log (syracuseIter m₁ N)` from `log_syracuseIter_ge_linear` and `S < S_hi`!
          have hlin := log_syracuseIter_ge_linear (k := m₁) hModd
          have hmul43 : (m₁ : ℝ) * Real.log (4 / 3 : ℝ) = 2 * (m₁ : ℝ) * Real.log 2 - (m₁ : ℝ) * Real.log 3 := by
            rw [log_four_thirds_eq_ab]; ring
          -- Bound `|√(2 m₁) - √(2 syrMu L)| ≤ 10 * L^(1/10)`:
          have hrt_diff : |Real.sqrt (2 * (m₁ : ℝ)) - Real.sqrt (2 * (syrMu * L))| ≤ 10 * L ^ ((1 / 10 : ℝ)) := by
            have hsyr1 : (1 : ℝ) ≤ syrMu := by unfold syrMu; rw [one_le_div log_four_thirds_pos_ab]; exact le_of_lt log_four_thirds_lt_one_ab
            have hsyr4 : syrMu ≤ 4 := by unfold syrMu; rw [div_le_iff₀ log_four_thirds_pos_ab]; linarith only [log_four_thirds_gt_quarter_ab]
            have hsum_ge : Real.sqrt L ≤ Real.sqrt (2 * (m₁ : ℝ)) + Real.sqrt (2 * (syrMu * L)) :=
              le_trans (Real.sqrt_le_sqrt (by nlinarith only [hsyr1, hL_pos])) (le_add_of_nonneg_left (Real.sqrt_nonneg _))
            have hsum_pos : 0 < Real.sqrt (2 * (m₁ : ℝ)) + Real.sqrt (2 * (syrMu * L)) :=
              lt_of_lt_of_le (Real.sqrt_pos.mpr hL_pos) hsum_ge
            have hdiff_sq : |2 * (m₁ : ℝ) - 2 * (syrMu * L)| ≤ 10 * L_1 := by
              have h3 : syrMu * L_1 ≤ 4 * L_1 := mul_le_mul_of_nonneg_right hsyr4 (le_of_lt hL1_pos)
              have hL1_20 : 20 ≤ L_1 := by linarith only [hL1_ge_L01, hL01_400]
              have hexp : syrMu * (L - L_1) = syrMu * L - syrMu * L_1 := by ring
              have hnn_mu : 0 ≤ syrMu * L_1 := by have := syrMu_pos; positivity
              exact abs_le.mpr ⟨by linarith only [hm1_lo, hexp, h3, hL1_20], by linarith only [hm1_hi, hexp, hnn_mu, hL1_pos]⟩
            have hconj : |Real.sqrt (2 * (m₁ : ℝ)) - Real.sqrt (2 * (syrMu * L))| =
                |2 * (m₁ : ℝ) - 2 * (syrMu * L)| / (Real.sqrt (2 * (m₁ : ℝ)) + Real.sqrt (2 * (syrMu * L))) := by
              rw [eq_div_iff (ne_of_gt hsum_pos), ← abs_of_pos hsum_pos, ← abs_mul]
              congr 1
              have h1 := Real.sq_sqrt (show 0 ≤ 2 * (m₁ : ℝ) by positivity)
              have h2 := Real.sq_sqrt (show 0 ≤ 2 * (syrMu * L) by have := syrMu_pos; positivity)
              linarith only [h1, h2,
                show (Real.sqrt (2 * (m₁ : ℝ)) - Real.sqrt (2 * (syrMu * L))) *
                  (Real.sqrt (2 * (m₁ : ℝ)) + Real.sqrt (2 * (syrMu * L))) =
                  Real.sqrt (2 * (m₁ : ℝ)) ^ 2 - Real.sqrt (2 * (syrMu * L)) ^ 2 by ring]
            rw [hconj]
            calc _ ≤ (10 * L_1) / Real.sqrt L := div_le_div₀ (by positivity) hdiff_sq (Real.sqrt_pos.mpr hL_pos) hsum_ge
              _ = 10 * L ^ ((1 / 10 : ℝ)) := by
                  dsimp only [L_1]; rw [Real.sqrt_eq_rpow, mul_div_assoc, div_eq_mul_inv,
                    ← Real.rpow_neg (le_of_lt hL_pos), ← Real.rpow_add hL_pos]; norm_num
          have h2syrL : Real.sqrt (2 * (syrMu * L)) * Real.log 2 = syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L := by
            have h1 := sqrt_two_syrMu_mul_syr (le_of_lt hL_pos)
            have h2 := congrArg (· * Real.log (4 / 3 : ℝ)) h1
            have h43 := ne_of_gt log_four_thirds_pos_ab
            have hrewL : Real.sqrt (2 * (syrMu * L)) * (Real.log 2 / Real.log (4 / 3 : ℝ)) * Real.log (4 / 3 : ℝ) =
                Real.sqrt (2 * (syrMu * L)) * Real.log 2 := by field_simp [h43]
            linarith only [h2, hrewL,
              show syrSigma * Real.sqrt L * Real.log (4 / 3 : ℝ) = syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L by ring]
          have hS_log2 : (t + δ / 2) * Real.sqrt (2 * (m₁ : ℝ)) * Real.log 2 <
              -(((syracuseVals m₁ N).sum : ℝ) - 2 * (m₁ : ℝ)) * Real.log 2 := by
            have h1 : (t + δ / 2) * Real.sqrt (2 * (m₁ : ℝ)) < -(((syracuseVals m₁ N).sum : ℝ) - 2 * (m₁ : ℝ)) := by
              dsimp only [S_hi] at hS; linarith only [hS]
            exact mul_lt_mul_of_pos_right h1 log_two_pos_ab
          have hdiff_mul : |(t + δ / 2) * (Real.sqrt (2 * (m₁ : ℝ)) - Real.sqrt (2 * (syrMu * L))) * Real.log 2| ≤
              (|t| + δ + 1) * 10 * L ^ ((1 / 10 : ℝ)) := by
            rw [abs_mul, abs_mul, abs_of_pos log_two_pos_ab]
            have ht_bd : |t + δ / 2| ≤ |t| + δ + 1 := by
              have := abs_add_le t (δ / 2)
              rw [abs_of_pos (show 0 < δ / 2 by positivity)] at this
              linarith only [this, hδ_pos]
            have hm1 := mul_le_mul ht_bd hrt_diff (abs_nonneg _) (by positivity)
            have hm2 := mul_le_mul hm1 (le_of_lt log_two_lt_one_ab) (le_of_lt log_two_pos_ab) (by positivity)
            linarith only [hm2,
              show (|t| + δ + 1) * (10 * L ^ ((1 / 10 : ℝ))) * 1 = (|t| + δ + 1) * 10 * L ^ ((1 / 10 : ℝ)) by ring]
          have hgap_err : (|t| + δ + 1) * 10 * L ^ ((1 / 10 : ℝ)) + 2 ≤ (δ / 6) * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L := by
            have hnn_req3 : 0 ≤ ((|t| + δ + 1) * 100 + 20) / ((δ / 6) * syrSigma * Real.log (4 / 3 : ℝ)) := by
              have := syrSigma_pos; have := log_four_thirds_pos_ab; positivity
            have h1 : (((|t| + δ + 1) * 100 + 20) / ((δ / 6) * syrSigma * Real.log (4 / 3 : ℝ))) ^ (5 : ℕ) ≤ L :=
              le_trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 10000)) hLreq3
            have h2 := Real.rpow_le_rpow (pow_nonneg hnn_req3 5) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnn_req3] at h2; norm_num at h2
            have h3 : (((|t| + δ + 1) * 100 + 20) / ((δ / 6) * syrSigma * Real.log (4 / 3 : ℝ))) ≤ L ^ ((2 / 5 : ℝ)) :=
              le_trans h2 (Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_10000]) (by norm_num))
            have h4 := mul_le_mul_of_nonneg_left h3
              (show 0 ≤ (δ / 6) * syrSigma * Real.log (4 / 3 : ℝ) * L ^ ((1 / 10 : ℝ)) by have := syrSigma_pos; have := log_four_thirds_pos_ab; positivity)
            have hrewL : (δ / 6) * syrSigma * Real.log (4 / 3 : ℝ) * L ^ ((1 / 10 : ℝ)) *
                (((|t| + δ + 1) * 100 + 20) / ((δ / 6) * syrSigma * Real.log (4 / 3 : ℝ))) =
                ((|t| + δ + 1) * 100 + 20) * L ^ ((1 / 10 : ℝ)) := by
              field_simp [ne_of_gt hδ_pos, ne_of_gt syrSigma_pos, ne_of_gt log_four_thirds_pos_ab]
            have hrewR : (δ / 6) * syrSigma * Real.log (4 / 3 : ℝ) * L ^ ((1 / 10 : ℝ)) * L ^ ((2 / 5 : ℝ)) =
                (δ / 6) * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L := by
              rw [mul_assoc ((δ / 6) * syrSigma * Real.log (4 / 3 : ℝ)), ← Real.rpow_add hL_pos,
                show (1 / 10 : ℝ) + 2 / 5 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
            have h10_ge1 : (1 : ℝ) ≤ L ^ ((1 / 10 : ℝ)) := Real.one_le_rpow (by linarith only [hL_10000]) (by norm_num)
            have hnn : 0 ≤ (|t| + δ + 1) * L ^ ((1 / 10 : ℝ)) := by positivity
            linarith only [h4, hrewL, hrewR, h10_ge1, hnn]
          have hrew_t : (t + δ / 2) * Real.sqrt (2 * (m₁ : ℝ)) * Real.log 2 =
              (t + δ / 2) * (Real.sqrt (2 * (syrMu * L)) * Real.log 2) +
              (t + δ / 2) * (Real.sqrt (2 * (m₁ : ℝ)) - Real.sqrt (2 * (syrMu * L))) * Real.log 2 := by ring
          rw [hrew_t, h2syrL] at hS_log2
          dsimp only [L_cur_up]
          linarith only [hlin, hlogN_ge_sub1, hdrift_lo, hmul43, hS_log2, (abs_le.mp hdiff_mul).1, hgap_err,
            show -(((syracuseVals m₁ N).sum : ℝ) - 2 * (m₁ : ℝ)) * Real.log 2 =
              2 * (m₁ : ℝ) * Real.log 2 - ((syracuseVals m₁ N).sum : ℝ) * Real.log 2 by ring,
            show (t + δ / 2) * (syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L) =
              (t + δ / 3) * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L +
              (δ / 6) * syrSigma * Real.log (4 / 3 : ℝ) * Real.sqrt L by ring]
        · -- `∃ k ≤ k_max, syracuseIter k (syracuseIter m₁ N) ≤ B_X` with `k = j - m₁`!
          refine ⟨j - m₁, ?_, ?_⟩
          · have hsub : (j - m₁ : ℕ) ≤ k_max := by
              have hfl := Nat.lt_floor_add_one (syrMu * L_1 + t * syrSigma * Real.sqrt L)
              have hR : ((j - m₁ : ℕ) : ℝ) ≤ (k_max : ℝ) := by
                dsimp only [k_max]; push_cast
                -- Tight `1 / √L` bound:
                have hsum_ge : Real.sqrt L ≤ Real.sqrt L + Real.sqrt (Real.log (N : ℝ)) :=
                  le_add_of_nonneg_right (Real.sqrt_nonneg _)
                have hrt_inv : Real.sqrt L - Real.sqrt (Real.log (N : ℝ)) ≤ 1 / Real.sqrt L := by
                  rw [le_div_iff₀ (Real.sqrt_pos.mpr hL_pos)]
                  have hge0 : 0 ≤ Real.sqrt L - Real.sqrt (Real.log (N : ℝ)) := sub_nonneg.mpr (Real.sqrt_le_sqrt hlogN_le)
                  have hsq : (Real.sqrt L - Real.sqrt (Real.log (N : ℝ))) * (Real.sqrt L + Real.sqrt (Real.log (N : ℝ))) =
                      L - Real.log (N : ℝ) := by
                    have a := Real.sq_sqrt (le_of_lt hL_pos); have b := Real.sq_sqrt (le_of_lt hlogN_pos)
                    linarith only [a, b, show (Real.sqrt L - Real.sqrt (Real.log (N : ℝ))) * (Real.sqrt L + Real.sqrt (Real.log (N : ℝ))) =
                      Real.sqrt L ^ 2 - Real.sqrt (Real.log (N : ℝ)) ^ 2 by ring]
                  have hmul := mul_le_mul_of_nonneg_left hsum_ge hge0
                  linarith only [hmul, hsq, hlogN_ge_sub1]
                have htsig_div : |t| * syrSigma / Real.sqrt L ≤ 1 := by
                  rw [div_le_one (Real.sqrt_pos.mpr hL_pos)]
                  have h1 : (|t| + 1) * syrSigma ≤ L ^ ((1 / 5 : ℝ)) := by
                    have hnn_req3 : 0 ≤ ((|t| + δ + 1) * 100 + 20) / ((δ / 6) * syrSigma * Real.log (4 / 3 : ℝ)) := by
                      have := syrSigma_pos; have := log_four_thirds_pos_ab; positivity
                    have h2 : (((|t| + δ + 1) * 100 + 20) / ((δ / 6) * syrSigma * Real.log (4 / 3 : ℝ))) ^ (5 : ℕ) ≤ L :=
                      le_trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 10000)) hLreq3
                    have h3 := Real.rpow_le_rpow (pow_nonneg hnn_req3 5) h2 (by norm_num : (0 : ℝ) ≤ 1 / 5)
                    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn_req3] at h3; norm_num at h3
                    have hsig16 : syrSigma ≤ 16 := by
                      unfold syrSigma
                      have h43 := log_four_thirds_gt_quarter_ab
                      have hrt2 : Real.sqrt 2 ≤ 2 := by
                        have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ (2 : ℕ) by norm_num); rwa [Real.sqrt_sq (by norm_num)] at this
                      have hrt43 : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (4 / 3 : ℝ)) := by
                        have := Real.sqrt_le_sqrt (le_of_lt h43); rwa [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at this
                      rw [div_le_iff₀ (mul_pos log_four_thirds_pos_ab (Real.sqrt_pos.mpr log_four_thirds_pos_ab))]
                      have hprod : (1 / 8 : ℝ) ≤ Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ)) := by nlinarith only [h43, hrt43]
                      have hnum : Real.sqrt 2 * Real.log 2 ≤ 2 := by nlinarith only [hrt2, log_two_lt_one_ab, log_two_pos_ab]
                      linarith only [hprod, hnum]
                    have h4 : (|t| + 1) * syrSigma ≤ (((|t| + δ + 1) * 100 + 20) / ((δ / 6) * syrSigma * Real.log (4 / 3 : ℝ))) := by
                      rw [le_div_iff₀ (by have := syrSigma_pos; have := log_four_thirds_pos_ab; positivity)]
                      have hδ1 : δ ≤ 1 / 8 := by dsimp only [δ]; linarith [min_le_right η 1]
                      have hprod : (δ / 6) * syrSigma * Real.log (4 / 3 : ℝ) ≤ 1 := by
                        have h1' : (δ / 6) * syrSigma ≤ 1 := by nlinarith only [hδ1, hsig16, syrSigma_pos]
                        nlinarith only [h1', log_four_thirds_lt_one_ab, log_four_thirds_pos_ab]
                      have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (|t| + 1) * syrSigma by have := syrSigma_pos; positivity)
                      have h16 : (|t| + 1) * syrSigma ≤ (|t| + 1) * 16 := mul_le_mul_of_nonneg_left hsig16 (by positivity)
                      linarith only [hmul, h16, hδ_pos, abs_nonneg t]
                    exact le_trans h4 h3
                  have h2 : L ^ ((1 / 5 : ℝ)) ≤ Real.sqrt L := by
                    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_10000]) (by norm_num)
                  have h3 : |t| * syrSigma ≤ (|t| + 1) * syrSigma := by linarith only [syrSigma_pos]
                  linarith only [h1, h2, h3]
                have h2 : t * syrSigma * Real.sqrt (Real.log (N : ℝ)) ≤ t * syrSigma * Real.sqrt L + 1 := by
                  have ha : |t * syrSigma * (Real.sqrt (Real.log (N : ℝ)) - Real.sqrt L)| ≤ 1 := by
                    rw [abs_mul, abs_mul, abs_of_pos syrSigma_pos]
                    have habs : |Real.sqrt (Real.log (N : ℝ)) - Real.sqrt L| ≤ 1 / Real.sqrt L := by
                      rw [abs_le]; constructor <;> linarith only [hrt_inv, Real.sqrt_le_sqrt hlogN_le, Real.sqrt_pos.mpr hL_pos]
                    have hm := mul_le_mul_of_nonneg_left habs (show 0 ≤ |t| * syrSigma by have := syrSigma_pos; positivity)
                    linarith only [hm, htsig_div, show |t| * syrSigma * (1 / Real.sqrt L) = |t| * syrSigma / Real.sqrt L by ring]
                  linarith only [(abs_le.mp ha).2,
                    show t * syrSigma * Real.sqrt (Real.log (N : ℝ)) - t * syrSigma * Real.sqrt L =
                      t * syrSigma * (Real.sqrt (Real.log (N : ℝ)) - Real.sqrt L) by ring]
                have h1 := mul_le_mul_of_nonneg_left hlogN_le (le_of_lt syrMu_pos)
                rw [Nat.cast_sub (le_of_lt hjm)]
                linarith only [hjle, hm1_lo, h1, h2, hfl]
              exact_mod_cast hR
            exact hsub
          · rw [← syracuseIter_add, show j - m₁ + m₁ = j by omega]; exact hjB
  -- Bound the 3 terms of `hpw_up`!
  have hu1 := probDyadicOddMod3_le_add_ab hpw_up
  have hu2 := probDyadicOddMod3_le_add_ab (X := X) (m₀ := 0) (Z₀ := (0 : ZMod (3 ^ 0)))
    (P := fun N => S_hi ≤ ((syracuseVals m₁ N).sum : ℝ) ∨ G_up (syracuseIter m₁ N))
    (Q := fun N => S_hi ≤ ((syracuseVals m₁ N).sum : ℝ)) (R := fun N => G_up (syracuseIter m₁ N)) (fun _ _ h => h)
  -- Term A (`early drop`): `≤ η / 8`.
  have hTermA : probDyadicOddMod3 X 0 0 (fun N => ∃ j ≤ m₁, (syracuseIter j N : ℝ) ≤ Real.exp (L_1 / 4)) ≤ η / 8 :=
    hed (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hLreq1)) (Nat.zero_le _) (0 : ZMod (3 ^ 0))
  -- Common `dynamic_pushforward_transfer_general 1` slack at `X`:
  have hLcur1 : L_01 ≤ L_1 / 2 := by linarith only [hL1_ge_L01]
  have hslack1 : L_1 / 2 + D_1 * Real.sqrt (L * Real.log L) ≤ L - (m₁ : ℝ) * Real.log (4 / 3 : ℝ) := by
    have h1 := hrt_bd L (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hLreq1))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D_1 + 1 by positivity)
    have hrew : (D_1 + 1) * ((1 / 4 : ℝ) / (D_1 + 1) * L_1) = (1 / 4 : ℝ) * L_1 := by
      field_simp [show D_1 + 1 ≠ 0 by positivity]
    have hnn : 0 ≤ Real.sqrt (L * Real.log L) := Real.sqrt_nonneg _
    linarith only [hdrift_lo, h2, hrew, hnn, hL1_pos]
  have hC1_le : C_1 * (L_1 / 2) ^ (-(1 : ℝ)) ≤ η / 4 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h1 : (16 * C_1 / η + 2) ^ (2 : ℕ) ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLreq1))
    have h2 := Real.sqrt_le_sqrt h1; rw [Real.sqrt_sq (by positivity)] at h2
    have h3 : 16 * C_1 / η + 2 ≤ L_1 := le_trans h2 hL1_ge_sqrt
    have h4 : C_1 ≤ (η / 4) * ((16 * C_1 / η + 2) / 2) := by
      have : (η / 4) * ((16 * C_1 / η) / 2) = 2 * C_1 := by field_simp [ne_of_gt hη]; ring
      nlinarith only [this, hC1_pos, hη]
    have h5 := mul_le_mul_of_nonneg_left (show (16 * C_1 / η + 2) / 2 ≤ L_1 / 2 by linarith only [h3]) (show 0 ≤ η / 4 by positivity)
    linarith only [h4, h5]
  -- Term B (`S_hi ≤ S_{m₁}`): `≤ gaussianCDF t + (5 / 8) * η` via `hdyn1` + `hBE`!
  have hTermB : probDyadicOddMod3 X 0 0 (fun N => S_hi ≤ ((syracuseVals m₁ N).sum : ℝ)) ≤ gaussianCDF t + (5 / 8 : ℝ) * η := by
    let vB : ℕ → ℝ := fun S => if S_hi ≤ (S : ℝ) then 1 else 0
    have hdynB := hdyn1 hLcur1 hslack1 (Or.inr hm1_ge_ρ) (Nat.zero_le _) (0 : ZMod (3 ^ 0))
      (fun S _ => S_hi ≤ (S : ℝ)) vB 0 (fun S => by dsimp only [vB]; split_ifs <;> norm_num) le_rfl
      (fun Y m' Z' S hY_lo _ hm' => by
        have hlogY_400 : 400 ≤ Real.log (Y : ℝ) := by linarith only [hY_lo, hL1_ge_L01, hL01_400]
        have hm'_sqrt : m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ :=
          le_trans hm' (Nat.floor_mono (Real.sqrt_le_sqrt (by
            have := mul_le_mul_of_nonneg_right (min_le_left 1 (100 * ρ)) (by linarith only [hlogY_400] : 0 ≤ Real.log (Y : ℝ))
            linarith only [this])))
        rw [probDyadicOddMod3_const_prop_ab hlogY_400 hm'_sqrt Z' (S_hi ≤ (S : ℝ))]
        dsimp only [vB]; rw [sub_self, abs_zero])
    rw [add_zero, Nat.cast_one, show syrSumExp m₁ vB = syrSumLaw m₁ (fun S => S_hi ≤ (S : ℝ)) from by
      convert syrSumExp_indicator m₁ (fun S => S_hi ≤ (S : ℝ))] at hdynB
    have hbe := (abs_le.mp (hBE hm1_1 (t + δ / 2))).2
    have hlip := (abs_le.mp (gaussianCDF_lipschitz_one (t + δ / 2) t)).2
    rw [add_sub_cancel_left, abs_of_pos (by positivity)] at hlip
    have hCBE_le : C_BE / Real.sqrt (m₁ : ℝ) ≤ η / 4 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm1_1))]
      have h1 : (16 * C_BE / η + 2) ^ (2 : ℕ) ≤ L := le_trans (le_max_left _ _) hLreq2
      have h2 := Real.sqrt_le_sqrt h1; rw [Real.sqrt_sq (by positivity)] at h2
      have hrtm : Real.sqrt L / 2 ≤ Real.sqrt (m₁ : ℝ) := by
        have := Real.sqrt_le_sqrt hm1_ge_halfL
        rwa [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num,
          Real.sqrt_sq (by norm_num), show (1 / 2 : ℝ) * Real.sqrt L = Real.sqrt L / 2 by ring] at this
      have h3 : C_BE ≤ (η / 4) * ((16 * C_BE / η + 2) / 2) := by
        have : (η / 4) * ((16 * C_BE / η) / 2) = 2 * C_BE := by field_simp [ne_of_gt hη]; ring
        nlinarith only [this, hCBE_pos, hη]
      have h4 := mul_le_mul_of_nonneg_left (le_trans (show (16 * C_BE / η + 2) / 2 ≤ Real.sqrt L / 2 by linarith only [h2]) hrtm)
        (show 0 ≤ η / 4 by positivity)
      linarith only [h3, h4]
    dsimp only [S_hi] at hdynB ⊢
    linarith only [(abs_le.mp hdynB).2, hbe, hlip, hCBE_le, hC1_le, hδ_le, hη]
  -- Term C (`G_up (S^{m₁} N)`): `≤ η / 4` via `hdyn1` with `v ≡ 0` + `hup_tail`!
  have hC1_le8 : C_1 * (L_1 / 2) ^ (-(1 : ℝ)) ≤ η / 8 := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h1 : (16 * C_1 / η + 2) ^ (2 : ℕ) ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLreq1))
    have h2 := Real.sqrt_le_sqrt h1; rw [Real.sqrt_sq (by positivity)] at h2
    have h3 : 16 * C_1 / η + 2 ≤ L_1 := le_trans h2 hL1_ge_sqrt
    have h4 : C_1 ≤ (η / 8) * ((16 * C_1 / η + 2) / 2) := by
      have : (η / 8) * ((16 * C_1 / η) / 2) = C_1 := by field_simp [ne_of_gt hη]; ring
      nlinarith only [this, hC1_pos, hη]
    have h5 := mul_le_mul_of_nonneg_left (show (16 * C_1 / η + 2) / 2 ≤ L_1 / 2 by linarith only [h3]) (show 0 ≤ η / 8 by positivity)
    linarith only [h4, h5]
  have hTermC' : probDyadicOddMod3 X 0 0 (fun N => G_up (syracuseIter m₁ N)) ≤ η / 4 := by
    have hLup_le : L_up ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hLreq1)
    have hdynC := hdyn1 hLcur1 hslack1 (Or.inr hm1_ge_ρ) (Nat.zero_le _) (0 : ZMod (3 ^ 0))
      (fun _ M => G_up M) (fun _ => 0) (η / 8) (fun _ => ⟨le_rfl, zero_le_one⟩) (by positivity)
      (fun Y m' Z' _ hY_lo hY_hi hm' => by
        rw [sub_zero, abs_of_nonneg (probDyadicOddMod3_nonneg _ _ _ _)]
        exact hup_tail hLup_le hY_lo hY_hi hm' Z')
    have hzero_exp : syrSumExp m₁ (fun _ => (0 : ℝ)) = 0 := by
      unfold syrSumExp
      have htrunc : syrSumExpTrunc m₁ (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
        funext L; unfold syrSumExpTrunc; simp
      rw [htrunc, Set.range_const, csSup_singleton]
    rw [Nat.cast_one, hzero_exp] at hdynC
    linarith only [(abs_le.mp hdynC).2, hC1_le8]
  linarith only [hu1, hu2, hTermA, hTermB, hTermC']

/-- **Dyadic Compressed Collatz Upper Bound** (15 lines directly from `syr_almost_bounded_clt_dyadic_upper`
+ deterministic `compIter_syr_bridge`!). -/
private theorem comp_almost_bounded_clt_dyadic_upper {f : ℕ → ℝ}
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (t : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      probDyadicOddMod3 X 0 0 (fun N =>
        ∃ k : ℕ, (k : ℝ) ≤ compMu * Real.log (N : ℝ) + t * compSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          (compIter k N : ℝ) ≤ f N) ≤ gaussianCDF t + η := by
  set δ : ℝ := η / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨X₁, hX₁⟩ := syr_almost_bounded_clt_dyadic_upper hf_slow (t + δ) (η := η / 2) (by positivity)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨N_f, hNf⟩ := Metric.tendsto_atTop.mp hf_slow (δ * syrSigma * Real.log 3) (by have := syrSigma_pos; positivity)
  refine ⟨max X₁ (2 * N_f + 4), fun X hX => ?_⟩
  have h1 := hX₁ X (le_trans (le_max_left _ _) hX)
  have hX_Nf : 2 * N_f + 4 ≤ X := le_trans (le_max_right _ _) hX
  have hmono : probDyadicOddMod3 X 0 0 (fun N =>
      ∃ k : ℕ, (k : ℝ) ≤ compMu * Real.log (N : ℝ) + t * compSigma * Real.sqrt (Real.log (N : ℝ)) ∧
        (compIter k N : ℝ) ≤ f N) ≤
      probDyadicOddMod3 X 0 0 (fun N =>
        ∃ j : ℕ, (j : ℝ) ≤ syrMu * Real.log (N : ℝ) + (t + δ) * syrSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          (syracuseIter j N : ℝ) ≤ f N) := by
    apply probDyadicOddMod3_mono
    intro N hN ⟨r, hr_le, hrf⟩
    have hModd : Odd N := (Finset.mem_filter.mp hN).2.1
    have hNgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).1
    have hN1 : 1 ≤ N := by omega
    have hN2 : 2 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    obtain ⟨j, hj_le_comp, hpow_ineq⟩ := compIter_syr_bridge (Nat.odd_iff.mp hModd) r
    refine ⟨j, ?_, le_trans (Nat.cast_le.mpr hj_le_comp) hrf⟩
    have hcomp_pos : (0 : ℝ) < (compIter r N : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr (syracuseIter_pos (by omega) j)) (Nat.cast_le.mpr hj_le_comp)
    have hf_pos : 0 < f N := lt_of_lt_of_le hcomp_pos hrf
    have hpow_f : (3 : ℝ) ^ j * (N : ℝ) ≤ (2 : ℝ) ^ r * f N :=
      le_trans hpow_ineq (mul_le_mul_of_nonneg_left hrf (by positivity))
    have hlog_ineq := Real.log_le_log (by positivity) hpow_f
    rw [Real.log_mul (by positivity) (ne_of_gt hN_pos), Real.log_mul (by positivity) (ne_of_gt hf_pos),
      Real.log_pow, Real.log_pow] at hlog_ineq
    have hdist := hNf N (by omega)
    rw [Real.dist_eq, sub_zero] at hdist
    have hlogf_le : Real.log (f N) ≤ δ * syrSigma * Real.log 3 * Real.sqrt (Real.log (N : ℝ)) :=
      le_of_lt ((div_lt_iff₀ (Real.sqrt_pos.mpr hlogN_pos)).mp (abs_lt.mp hdist).2)
    have hmul_r := mul_le_mul_of_nonneg_right hr_le (le_of_lt log_two_pos_ab)
    have hj_log3 : (j : ℝ) * Real.log 3 ≤
        (syrMu * Real.log (N : ℝ) + (t + δ) * syrSigma * Real.sqrt (Real.log (N : ℝ))) * Real.log 3 := by
      have hid1 := syrMu_comp_ident_ab
      have hid2 := syrSigma_comp_ident_ab
      have hrew1 : (compMu * Real.log (N : ℝ) + t * compSigma * Real.sqrt (Real.log (N : ℝ))) * Real.log 2 - Real.log (N : ℝ) =
          (compMu * Real.log 2 - 1) * Real.log (N : ℝ) + t * (compSigma * Real.log 2) * Real.sqrt (Real.log (N : ℝ)) := by ring
      rw [hid1, hid2] at hrew1
      linarith only [hlog_ineq, hmul_r, hlogf_le, hrew1,
        show (syrMu * Real.log (N : ℝ) + (t + δ) * syrSigma * Real.sqrt (Real.log (N : ℝ))) * Real.log 3 =
          syrMu * Real.log 3 * Real.log (N : ℝ) + t * (syrSigma * Real.log 3) * Real.sqrt (Real.log (N : ℝ)) +
          δ * syrSigma * Real.log 3 * Real.sqrt (Real.log (N : ℝ)) by ring]
    exact le_of_mul_le_mul_right hj_log3 hlog3_pos
  have hlip := (abs_le.mp (gaussianCDF_lipschitz_one (t + δ) t)).2
  rw [add_sub_cancel_left, abs_of_pos hδ] at hlip
  dsimp only [δ] at hlip
  linarith only [hmono, h1, hlip]

/-- **Dyadic Standard Collatz Upper Bound** (15 lines directly from `syr_almost_bounded_clt_dyadic_upper`
+ deterministic `collatzIter_syr_bridge`!). -/
private theorem collatz_almost_bounded_clt_dyadic_upper {f : ℕ → ℝ}
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (t : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      probDyadicOddMod3 X 0 0 (fun N =>
        ∃ k : ℕ, (k : ℝ) ≤ collatzMu * Real.log (N : ℝ) + t * collatzSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          (collatzIter k N : ℝ) ≤ f N) ≤ gaussianCDF t + η := by
  set δ : ℝ := η / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨X₁, hX₁⟩ := syr_almost_bounded_clt_dyadic_upper hf_slow (t + δ) (η := η / 2) (by positivity)
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  obtain ⟨N_f, hNf⟩ := Metric.tendsto_atTop.mp hf_slow (δ * syrSigma * Real.log 6) (by have := syrSigma_pos; positivity)
  refine ⟨max X₁ (2 * N_f + 4), fun X hX => ?_⟩
  have h1 := hX₁ X (le_trans (le_max_left _ _) hX)
  have hX_Nf : 2 * N_f + 4 ≤ X := le_trans (le_max_right _ _) hX
  have hmono : probDyadicOddMod3 X 0 0 (fun N =>
      ∃ k : ℕ, (k : ℝ) ≤ collatzMu * Real.log (N : ℝ) + t * collatzSigma * Real.sqrt (Real.log (N : ℝ)) ∧
        (collatzIter k N : ℝ) ≤ f N) ≤
      probDyadicOddMod3 X 0 0 (fun N =>
        ∃ j : ℕ, (j : ℝ) ≤ syrMu * Real.log (N : ℝ) + (t + δ) * syrSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          (syracuseIter j N : ℝ) ≤ f N) := by
    apply probDyadicOddMod3_mono
    intro N hN ⟨r, hr_le, hrf⟩
    have hModd : Odd N := (Finset.mem_filter.mp hN).2.1
    have hNgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).1
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    obtain ⟨j, hj_le_col, hpow_ineq⟩ := collatzIter_syr_bridge (Nat.odd_iff.mp hModd) r
    refine ⟨j, ?_, le_trans (Nat.cast_le.mpr hj_le_col) hrf⟩
    have hcol_pos : (0 : ℝ) < (collatzIter r N : ℝ) :=
      lt_of_lt_of_le (Nat.cast_pos.mpr (syracuseIter_pos (by omega) j)) (Nat.cast_le.mpr hj_le_col)
    have hf_pos : 0 < f N := lt_of_lt_of_le hcol_pos hrf
    have hpow_f : (6 : ℝ) ^ j * (N : ℝ) ≤ (2 : ℝ) ^ r * f N :=
      le_trans hpow_ineq (mul_le_mul_of_nonneg_left hrf (by positivity))
    have hlog_ineq := Real.log_le_log (by positivity) hpow_f
    rw [Real.log_mul (by positivity) (ne_of_gt hN_pos), Real.log_mul (by positivity) (ne_of_gt hf_pos),
      Real.log_pow, Real.log_pow] at hlog_ineq
    have hdist := hNf N (by omega)
    rw [Real.dist_eq, sub_zero] at hdist
    have hlogf_le : Real.log (f N) ≤ δ * syrSigma * Real.log 6 * Real.sqrt (Real.log (N : ℝ)) :=
      le_of_lt ((div_lt_iff₀ (Real.sqrt_pos.mpr hlogN_pos)).mp (abs_lt.mp hdist).2)
    have hmul_r := mul_le_mul_of_nonneg_right hr_le (le_of_lt log_two_pos_ab)
    have hj_log6 : (j : ℝ) * Real.log 6 ≤
        (syrMu * Real.log (N : ℝ) + (t + δ) * syrSigma * Real.sqrt (Real.log (N : ℝ))) * Real.log 6 := by
      have hid1 := syrMu_collatz_ident_ab
      have hid2 := syrSigma_collatz_ident_ab
      have hrew1 : (collatzMu * Real.log (N : ℝ) + t * collatzSigma * Real.sqrt (Real.log (N : ℝ))) * Real.log 2 - Real.log (N : ℝ) =
          (collatzMu * Real.log 2 - 1) * Real.log (N : ℝ) + t * (collatzSigma * Real.log 2) * Real.sqrt (Real.log (N : ℝ)) := by ring
      rw [hid1, hid2] at hrew1
      linarith only [hlog_ineq, hmul_r, hlogf_le, hrew1,
        show (syrMu * Real.log (N : ℝ) + (t + δ) * syrSigma * Real.sqrt (Real.log (N : ℝ))) * Real.log 6 =
          syrMu * Real.log 6 * Real.log (N : ℝ) + t * (syrSigma * Real.log 6) * Real.sqrt (Real.log (N : ℝ)) +
          δ * syrSigma * Real.log 6 * Real.sqrt (Real.log (N : ℝ)) by ring]
    exact le_of_mul_le_mul_right hj_log6 hlog6_pos
  have hlip := (abs_le.mp (gaussianCDF_lipschitz_one (t + δ) t)).2
  rw [add_sub_cancel_left, abs_of_pos hδ] at hlip
  dsimp only [δ] at hlip
  linarith only [hmono, h1, hlip]

private theorem syr_almost_bounded_clt_dyadic {f : ℕ → ℝ}
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (t : ℝ) :
    Filter.Tendsto (fun X : ℕ =>
      probDyadicOddMod3 X 0 0 (fun N =>
        ∃ j : ℕ, (j : ℝ) ≤ syrMu * Real.log (N : ℝ) + t * syrSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          (syracuseIter j N : ℝ) ≤ f N))
      Filter.atTop (nhds (gaussianCDF t)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨X₁, hlo⟩ := joint_almost_bounded_clt_dyadic_lower hf_top t (η := ε / 2) (by positivity)
  obtain ⟨X₂, hhi⟩ := syr_almost_bounded_clt_dyadic_upper hf_slow t (η := ε / 2) (by positivity)
  refine ⟨max X₁ X₂, fun X hX => ?_⟩
  rw [Real.dist_eq]
  have h1 := le_trans (hlo X (le_trans (le_max_left _ _) hX)) (probDyadicOddMod3_mono X 0 0 (fun _ _ h => h.1))
  have h2 := hhi X (le_trans (le_max_right _ _) hX)
  rw [abs_lt]; constructor <;> linarith only [h1, h2, hε]

private theorem comp_almost_bounded_clt_dyadic {f : ℕ → ℝ}
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (t : ℝ) :
    Filter.Tendsto (fun X : ℕ =>
      probDyadicOddMod3 X 0 0 (fun N =>
        ∃ k : ℕ, (k : ℝ) ≤ compMu * Real.log (N : ℝ) + t * compSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          (compIter k N : ℝ) ≤ f N))
      Filter.atTop (nhds (gaussianCDF t)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨X₁, hlo⟩ := joint_almost_bounded_clt_dyadic_lower hf_top t (η := ε / 2) (by positivity)
  obtain ⟨X₂, hhi⟩ := comp_almost_bounded_clt_dyadic_upper hf_slow t (η := ε / 2) (by positivity)
  refine ⟨max X₁ X₂, fun X hX => ?_⟩
  rw [Real.dist_eq]
  have h1 := le_trans (hlo X (le_trans (le_max_left _ _) hX)) (probDyadicOddMod3_mono X 0 0 (fun _ _ h => h.2.1))
  have h2 := hhi X (le_trans (le_max_right _ _) hX)
  rw [abs_lt]; constructor <;> linarith only [h1, h2, hε]

private theorem collatz_almost_bounded_clt_dyadic {f : ℕ → ℝ}
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (t : ℝ) :
    Filter.Tendsto (fun X : ℕ =>
      probDyadicOddMod3 X 0 0 (fun N =>
        ∃ k : ℕ, (k : ℝ) ≤ collatzMu * Real.log (N : ℝ) + t * collatzSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          (collatzIter k N : ℝ) ≤ f N))
      Filter.atTop (nhds (gaussianCDF t)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨X₁, hlo⟩ := joint_almost_bounded_clt_dyadic_lower hf_top t (η := ε / 2) (by positivity)
  obtain ⟨X₂, hhi⟩ := collatz_almost_bounded_clt_dyadic_upper hf_slow t (η := ε / 2) (by positivity)
  refine ⟨max X₁ X₂, fun X hX => ?_⟩
  rw [Real.dist_eq]
  have h1 := le_trans (hlo X (le_trans (le_max_left _ _) hX)) (probDyadicOddMod3_mono X 0 0 (fun _ _ h => h.2.2))
  have h2 := hhi X (le_trans (le_max_right _ _) hX)
  rw [abs_lt]; constructor <;> linarith only [h1, h2, hε]

end DyadicZeroEpsCLT


/-! ### Section 4: Theorem 7.3 — Zero-`ε`-Gap Lagarias–Weiss CLT on `oddIcc X` and ALL `[1, X]` -/

section Theorem73AlmostBoundedCLT

/-- Universal dyadic-to-`oddIcc` `Filter.Tendsto` lift via `probOddIcc_sub_le_of_dyadic`. -/
private theorem tendsto_probOddIcc_of_tendsto_dyadic {P : ℕ → Prop} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hdyad : Filter.Tendsto (fun X : ℕ => probDyadicOddMod3 X 0 0 P) Filter.atTop (nhds p)) :
    Filter.Tendsto (fun X : ℕ => probOddIcc X P) Filter.atTop (nhds p) := by
  rw [Metric.tendsto_atTop] at hdyad ⊢
  intro ε hε
  set K : ℕ := ⌈8 / ε⌉₊ + 4
  have h2K_gt : 8 / ε < (2 : ℝ) ^ K := by
    have hc : 8 / ε ≤ (⌈8 / ε⌉₊ : ℝ) := Nat.le_ceil (8 / ε)
    have hlt : (K : ℝ) < (2 : ℝ) ^ K := by
      have := Nat.lt_two_pow_self (n := K)
      exact_mod_cast this
    have hK_ge : (⌈8 / ε⌉₊ : ℝ) + 4 = (K : ℝ) := by dsimp only [K]; push_cast; rfl
    linarith only [hc, hlt, hK_ge]
  obtain ⟨X₁, hX₁⟩ := hdyad (ε / 2) (by positivity)
  set X₀ : ℕ := max 4 ((X₁ + 1) * 2 ^ K)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX4 : 4 ≤ X := le_trans (le_max_left _ _) hX
  have hX_divK : X₁ + 1 ≤ X / 2 ^ K := by
    have hmul : (X₁ + 1) * 2 ^ K ≤ X := le_trans (le_max_right _ _) hX
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos K)).mpr hmul
  have hshells : ∀ k < K, |probDyadicOddMod3 (X / 2 ^ k) 0 0 P - p| ≤ ε / 2 := by
    intro k hk
    have hpow : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (le_of_lt hk)
    have hge : X₁ ≤ X / 2 ^ k := le_trans (by omega : X₁ ≤ X / 2 ^ K)
      (Nat.div_le_div_left hpow (Nat.two_pow_pos k))
    have hd := hX₁ (X / 2 ^ k) hge
    rw [Real.dist_eq] at hd
    exact le_of_lt hd
  have hlift := probOddIcc_sub_le_of_dyadic (X := X) (K := K) (by omega) P hp0 hp1 (by positivity) hshells
  have hcore_le : ((oddIcc (X / 2 ^ K)).card : ℝ) / ((oddIcc X).card : ℝ) < ε / 2 := by
    rw [oddIcc_card_eq, oddIcc_card_eq]
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum_nat : (X / 2 ^ K + 1) / 2 ≤ X / 2 ^ K := by omega
    have hnum1 : (((X / 2 ^ K + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K := by
      have h1 : (((X / 2 ^ K + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ K : ℕ) : ℝ) := Nat.cast_le.mpr hnum_nat
      have h2 : ((X / 2 ^ K : ℕ) : ℝ) * (2 : ℝ) ^ K ≤ (X : ℝ) := by
        have hnat : X / 2 ^ K * 2 ^ K ≤ X := by rw [mul_comm]; exact Nat.mul_div_le X (2 ^ K)
        exact_mod_cast hnat
      exact le_trans h1 ((le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ K by positivity)).mpr h2)
    have hden_ge : (X : ℝ) / 2 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
      have hnat : X ≤ 2 * ((X + 1) / 2) := by omega
      have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hrat : (((X / 2 ^ K + 1) / 2 : ℕ) : ℝ) / (((X + 1) / 2 : ℕ) : ℝ) ≤ 2 / (2 : ℝ) ^ K := by
      calc (((X / 2 ^ K + 1) / 2 : ℕ) : ℝ) / (((X + 1) / 2 : ℕ) : ℝ)
          ≤ ((X : ℝ) / (2 : ℝ) ^ K) / ((X : ℝ) / 2) :=
            div_le_div₀ (by positivity) hnum1 (by positivity) hden_ge
        _ = 2 / (2 : ℝ) ^ K := by field_simp [ne_of_gt hX_pos]
    have h2K_lt : 2 / (2 : ℝ) ^ K < ε / 2 := by
      rw [div_lt_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ K by positivity)]
      have h1 := (div_lt_iff₀ hε).mp h2K_gt
      linarith only [h1]
    exact lt_of_le_of_lt hrat h2K_lt
  rw [Real.dist_eq]
  linarith only [hlift, hcore_le]

/-- **Theorem 7.3 (Syracuse Zero-`ε`-Gap Lagarias–Weiss CLT on `oddIcc X`)**:
For EVERY function `f : ℕ → ℝ` satisfying `f(n) → ∞` and `log(f n) / √(log n) → 0`
(for example `f(n) = log log log n`), and EVERY `t : ℝ`, the Syracuse stopping time to `f(N)`
obeys the full `ε = 0` Lagarias–Weiss (1992) Gaussian CLT on odd integers `N ∈ [1, X]`. -/
theorem lagarias_weiss_almost_bounded_syracuse_clt {f : ℕ → ℝ}
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (t : ℝ) :
    Filter.Tendsto (fun X : ℕ =>
      probOddIcc X (fun N =>
        ∃ j : ℕ, (j : ℝ) ≤ syrMu * Real.log (N : ℝ) + t * syrSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          (syracuseIter j N : ℝ) ≤ f N))
      Filter.atTop (nhds (gaussianCDF t)) :=
  tendsto_probOddIcc_of_tendsto_dyadic
    (le_of_lt (gaussianCDF_pos_and_lt_one t).1) (le_of_lt (gaussianCDF_pos_and_lt_one t).2)
    (syr_almost_bounded_clt_dyadic hf_top hf_slow t)

/-- **Theorem 7.3 (Compressed Collatz Zero-`ε`-Gap Lagarias–Weiss CLT on `oddIcc X`)**:
For EVERY `f : ℕ → ℝ` with `f(n) → ∞` and `log(f n) / √(log n) → 0`, and EVERY `t : ℝ`,
the compressed Collatz stopping time to `f(N)` obeys the full `ε = 0` Gaussian CLT on odd integers. -/
theorem lagarias_weiss_almost_bounded_compressed_clt_odd_Icc {f : ℕ → ℝ}
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (t : ℝ) :
    Filter.Tendsto (fun X : ℕ =>
      probOddIcc X (fun N =>
        ∃ k : ℕ, (k : ℝ) ≤ compMu * Real.log (N : ℝ) + t * compSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          (compIter k N : ℝ) ≤ f N))
      Filter.atTop (nhds (gaussianCDF t)) :=
  tendsto_probOddIcc_of_tendsto_dyadic
    (le_of_lt (gaussianCDF_pos_and_lt_one t).1) (le_of_lt (gaussianCDF_pos_and_lt_one t).2)
    (comp_almost_bounded_clt_dyadic hf_top hf_slow t)

/-- **Theorem 7.3 (Standard Collatz Zero-`ε`-Gap Lagarias–Weiss CLT on `oddIcc X`)**:
For EVERY `f : ℕ → ℝ` with `f(n) → ∞` and `log(f n) / √(log n) → 0`, and EVERY `t : ℝ`,
the standard Collatz stopping time to `f(N)` obeys the full `ε = 0` Gaussian CLT on odd integers. -/
theorem lagarias_weiss_almost_bounded_standard_clt_odd_Icc {f : ℕ → ℝ}
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (t : ℝ) :
    Filter.Tendsto (fun X : ℕ =>
      probOddIcc X (fun N =>
        ∃ k : ℕ, (k : ℝ) ≤ collatzMu * Real.log (N : ℝ) + t * collatzSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          (collatzIter k N : ℝ) ≤ f N))
      Filter.atTop (nhds (gaussianCDF t)) :=
  tendsto_probOddIcc_of_tendsto_dyadic
    (le_of_lt (gaussianCDF_pos_and_lt_one t).1) (le_of_lt (gaussianCDF_pos_and_lt_one t).2)
    (collatz_almost_bounded_clt_dyadic hf_top hf_slow t)

private theorem twoVal_two_pow_mul_odd_ab {M : ℕ} (hModd : Odd M) (v : ℕ) :
    twoVal (2 ^ v * M) = v := by
  have hMpos : 0 < M := by rcases hModd with ⟨k, rfl⟩; omega
  induction v with
  | zero => simpa using twoVal_odd (Nat.odd_iff.mp hModd)
  | succ v ih =>
      have hne : 2 ^ (v + 1) * M ≠ 0 := by positivity
      have hev : (2 ^ (v + 1) * M) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      rw [twoVal_even hne hev, show 2 ^ (v + 1) * M / 2 = 2 ^ v * M by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)], ih]

/-- Exact `2^v`-factorization lifting from `oddIcc (X / 2^v)` to all positive integers `[1, X]`. -/
private theorem probIcc_sub_le_of_oddIcc_pow_two_ab {X K : ℕ} (hX1 : 1 ≤ X) (P : ℕ → Prop) {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hshells : ∀ v < K, |probOddIcc (X / 2 ^ v) (fun M => P (2 ^ v * M)) - p| ≤ ε) :
    |probIcc X P - p| ≤ ε + 1 / (2 : ℝ) ^ K := by
  classical
  let S_v : ℕ → Finset ℕ := fun v => (oddIcc (X / 2 ^ v)).image (fun M => 2 ^ v * M)
  let S_hi : Finset ℕ := (Finset.Icc 1 X).filter (fun n => K ≤ twoVal n)
  have hinj : ∀ v, Set.InjOn (fun M : ℕ => 2 ^ v * M) ↑(oddIcc (X / 2 ^ v)) := by
    intro v M₁ _ M₂ _ hEq
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hEq
  have hS_v_mem : ∀ v n, n ∈ S_v v ↔ n ∈ Finset.Icc 1 X ∧ twoVal n = v := by
    intro v n
    constructor
    · intro hn
      rcases Finset.mem_image.mp hn with ⟨M, hM, rfl⟩
      rcases Finset.mem_filter.mp hM with ⟨hMIcc, hModd⟩
      rcases Finset.mem_Icc.mp hMIcc with ⟨hM1, hMle⟩
      have h2pos : 0 < 2 ^ v := Nat.two_pow_pos v
      have hprod_pos : 1 ≤ 2 ^ v * M := by nlinarith
      have hprod_le : 2 ^ v * M ≤ X := le_trans (Nat.mul_le_mul_left (2 ^ v) hMle) (Nat.mul_div_le X (2 ^ v))
      exact ⟨Finset.mem_Icc.mpr ⟨hprod_pos, hprod_le⟩, twoVal_two_pow_mul_odd_ab hModd v⟩
    · rintro ⟨hnIcc, htv⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
      refine Finset.mem_image.mpr ⟨stripTwos n, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨stripTwos_pos hn1, ?_⟩,
          Nat.odd_iff.mpr (stripTwos_mod_two hn1)⟩
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos v), mul_comm, ← htv, twoVal_mul_stripTwos]
        exact hnX
      · rw [← htv, twoVal_mul_stripTwos]
  have hpart : Finset.Icc 1 X = S_hi ∪ (Finset.range K).biUnion S_v := by
    ext n
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, S_hi, Finset.mem_filter]
    constructor
    · intro hn
      by_cases hK : K ≤ twoVal n
      · exact Or.inl ⟨hn, hK⟩
      · exact Or.inr ⟨twoVal n, not_le.mp hK, (hS_v_mem (twoVal n) n).mpr ⟨hn, rfl⟩⟩
    · rintro (⟨hn, _⟩ | ⟨v, _, hnv⟩)
      · exact hn
      · exact ((hS_v_mem v n).mp hnv).1
  have hdisj : Disjoint S_hi ((Finset.range K).biUnion S_v) := by
    rw [Finset.disjoint_left]
    intro n hhi hbi
    have hge : K ≤ twoVal n := (Finset.mem_filter.mp hhi).2
    rcases Finset.mem_biUnion.mp hbi with ⟨v, hv, hnv⟩
    have hlt : v < K := Finset.mem_range.mp hv
    have heq : twoVal n = v := ((hS_v_mem v n).mp hnv).2
    omega
  have hpair : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S_v := by
    intro v₁ _ v₂ _ hne
    show Disjoint (S_v v₁) (S_v v₂)
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    exact hne (((hS_v_mem v₁ n).mp hn₁).2.symm.trans ((hS_v_mem v₂ n).mp hn₂).2)
  have hcard_Sv : ∀ v, (S_v v).card = (oddIcc (X / 2 ^ v)).card := fun v =>
    Finset.card_image_of_injOn (hinj v)
  have hcard_Sv_P : ∀ v, ((S_v v).filter P).card =
      ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card := by
    intro v
    have hfilt : (S_v v).filter P = ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).image (fun M => 2 ^ v * M) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_image, S_v]
      constructor
      · rintro ⟨⟨M, hM, rfl⟩, hp⟩; exact ⟨M, ⟨hM, hp⟩, rfl⟩
      · rintro ⟨M, ⟨hM, hp⟩, rfl⟩; exact ⟨⟨M, hM, rfl⟩, hp⟩
    rw [hfilt]
    exact Finset.card_image_of_injOn ((hinj v).mono (fun M hM => (Finset.mem_filter.mp hM).1))
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hcard_total : (X : ℝ) = (S_hi.card : ℝ) + ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
    have hnat : X = S_hi.card + ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card := by
      calc X = (Finset.Icc 1 X).card := by rw [Nat.card_Icc]; omega
        _ = S_hi.card + ∑ v ∈ Finset.range K, (S_v v).card := by
              rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
        _ = S_hi.card + ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card := by
              congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv v
    exact_mod_cast hnat
  have hcard_P : (((Finset.Icc 1 X).filter P).card : ℝ) =
      ((S_hi.filter P).card : ℝ) +
        ∑ v ∈ Finset.range K, (((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) := by
    have hpartP : (Finset.Icc 1 X).filter P = S_hi.filter P ∪ (Finset.range K).biUnion (fun v => (S_v v).filter P) := by
      rw [hpart, Finset.filter_union, Finset.filter_biUnion]
    have hdisjP : Disjoint (S_hi.filter P) ((Finset.range K).biUnion (fun v => (S_v v).filter P)) := by
      rw [← Finset.filter_biUnion]; exact Finset.disjoint_filter_filter hdisj
    have hpairP : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun v => (S_v v).filter P) := by
      intro v₁ hv₁ v₂ hv₂ hne
      exact Finset.disjoint_filter_filter (hpair hv₁ hv₂ hne)
    have hnat : ((Finset.Icc 1 X).filter P).card =
        (S_hi.filter P).card + ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card := by
      rw [hpartP, Finset.card_union_of_disjoint hdisjP, Finset.card_biUnion hpairP]
      congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv_P v
    exact_mod_cast hnat
  have hShi_le : (S_hi.card : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K := by
    have hsub : S_hi ⊆ (Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hK⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
      have hdvd : 2 ^ K ∣ n := by
        rw [← twoVal_mul_stripTwos n]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hK) _
      refine Finset.mem_image.mpr ⟨n / 2 ^ K, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnX⟩,
        Nat.mul_div_cancel' hdvd⟩
      rcases hdvd with ⟨q, hq⟩
      have hqpos : 1 ≤ q := by
        by_contra h0; have : q = 0 := by omega
        rw [this, mul_zero] at hq; omega
      rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos K)]; exact hqpos
    have hnat : S_hi.card ≤ X / 2 ^ K := by
      calc S_hi.card ≤ ((Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / 2 ^ K)).card := Finset.card_image_le
        _ = X / 2 ^ K := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have h1 : (S_hi.card : ℝ) ≤ ((X / 2 ^ K : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    have h2 : ((X / 2 ^ K : ℕ) : ℝ) * (2 : ℝ) ^ K ≤ (X : ℝ) := by
      exact_mod_cast (show X / 2 ^ K * 2 ^ K ≤ X by rw [mul_comm]; exact Nat.mul_div_le X (2 ^ K))
    rw [le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ K by positivity)]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity]
  have hnum : |(((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ)| ≤ ε * (X : ℝ) + (S_hi.card : ℝ) := by
    have hsplit : (((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ) =
        (((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ)) +
          ∑ v ∈ Finset.range K,
            ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
              p * ((oddIcc (X / 2 ^ v)).card : ℝ)) := by
      rw [hcard_P, hcard_total, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    have hcore : |((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ)| ≤ (S_hi.card : ℝ) := by
      have hle : ((S_hi.filter P).card : ℝ) ≤ (S_hi.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
      exact abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (S_hi.filter P).card, Nat.cast_nonneg (α := ℝ) S_hi.card],
        by nlinarith [Nat.cast_nonneg (α := ℝ) S_hi.card]⟩
    have hsum_le :
        |∑ v ∈ Finset.range K,
            ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
              p * ((oddIcc (X / 2 ^ v)).card : ℝ))| ≤
          ε * ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
      calc |∑ v ∈ Finset.range K,
              ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
                p * ((oddIcc (X / 2 ^ v)).card : ℝ))|
          ≤ ∑ v ∈ Finset.range K,
              |(((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
                p * ((oddIcc (X / 2 ^ v)).card : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ Finset.range K, ε * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
              apply Finset.sum_le_sum; intro v hv
              have hvK : v < K := Finset.mem_range.mp hv
              by_cases hc : (oddIcc (X / 2 ^ v)).card = 0
              · have hf0 : ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card = 0 :=
                  Nat.eq_zero_of_le_zero (hc ▸ Finset.card_filter_le _ _)
                rw [hc, hf0]; simp
              · have hc_pos : (0 : ℝ) < ((oddIcc (X / 2 ^ v)).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
                have hsh := hshells v hvK
                unfold probOddIcc at hsh
                have heq : (((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
                    p * ((oddIcc (X / 2 ^ v)).card : ℝ) =
                    ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) /
                      ((oddIcc (X / 2 ^ v)).card : ℝ) - p) * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
                  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hc_pos)]
                rw [heq, abs_mul, abs_of_pos hc_pos]
                exact mul_le_mul_of_nonneg_right hsh (le_of_lt hc_pos)
        _ = ε * ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by rw [Finset.mul_sum]
    have hsum_le_X : ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) S_hi.card]
    have htri := abs_add_le
      (((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ))
      (∑ v ∈ Finset.range K,
        ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
          p * ((oddIcc (X / 2 ^ v)).card : ℝ)))
    nlinarith
  unfold probIcc
  have hdiv : |(((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) - p| =
      |(((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ)| / (X : ℝ) := by
    rw [show (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) - p =
      ((((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ)) / (X : ℝ) by
        rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hX_pos)],
      abs_div, abs_of_pos hX_pos]
  rw [hdiv, div_le_iff₀ hX_pos]
  have hmul_S : (S_hi.card : ℝ) ≤ (1 / (2 : ℝ) ^ K) * (X : ℝ) := by
    linarith only [hShi_le, show (1 / (2 : ℝ) ^ K) * (X : ℝ) = (X : ℝ) / (2 : ℝ) ^ K by ring]
  linarith only [hnum, hmul_S]

private theorem probOddIcc_le_add_ab {X : ℕ} {P Q R : ℕ → Prop}
    (h : ∀ M ∈ oddIcc X, P M → Q M ∨ R M) :
    probOddIcc X P ≤ probOddIcc X Q + probOddIcc X R := by
  classical
  unfold probOddIcc
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (oddIcc X).filter P ⊆ (oddIcc X).filter Q ∪ (oddIcc X).filter R := by
    intro M hM
    rcases Finset.mem_filter.mp hM with ⟨hMI, hP⟩
    rcases h M hMI hP with hQ | hR
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hMI, hQ⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hMI, hR⟩)
  exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem probIcc_le_add_ab {X : ℕ} {P Q R : ℕ → Prop}
    (h : ∀ n ∈ Finset.Icc 1 X, P n → Q n ∨ R n) :
    probIcc X P ≤ probIcc X Q + probIcc X R := by
  classical
  unfold probIcc
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (Finset.Icc 1 X).filter P ⊆ (Finset.Icc 1 X).filter Q ∪ (Finset.Icc 1 X).filter R := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hP⟩
    rcases h n hnI hP with hQ | hR
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnI, hQ⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnI, hR⟩)
  exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem probOddIcc_lt_cut_ab {X M₀ : ℕ} (hX1 : 1 ≤ X) :
    probOddIcc X (fun M => M < M₀) ≤ 2 * (M₀ : ℝ) / (X : ℝ) := by
  unfold probOddIcc
  rw [oddIcc_card_eq]
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hsub : (oddIcc X).filter (fun M => M < M₀) ⊆ Finset.range M₀ := by
    intro M hM; exact Finset.mem_range.mpr (Finset.mem_filter.mp hM).2
  have hcard : (((oddIcc X).filter (fun M => M < M₀)).card : ℝ) ≤ (M₀ : ℝ) := by
    have := le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
    exact_mod_cast this
  have hden : (X : ℝ) / 2 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
    have hnat : X ≤ 2 * ((X + 1) / 2) := by omega
    have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have h1 : (((oddIcc X).filter (fun M => M < M₀)).card : ℝ) / (((X + 1) / 2 : ℕ) : ℝ) ≤
      (M₀ : ℝ) / ((X : ℝ) / 2) := div_le_div₀ (Nat.cast_nonneg _) hcard (by positivity) hden
  have h2 : (M₀ : ℝ) / ((X : ℝ) / 2) = 2 * (M₀ : ℝ) / (X : ℝ) := by ring
  convert le_trans h1 (le_of_eq h2)

private theorem probIcc_lt_cut_ab {X N₀ : ℕ} :
    probIcc X (fun n => n < N₀) ≤ (N₀ : ℝ) / (X : ℝ) := by
  unfold probIcc
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : (Finset.Icc 1 X).filter (fun n => n < N₀) ⊆ Finset.range N₀ := by
    intro n hn; exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
  have hnat : ((Finset.Icc 1 X).filter (fun n => n < N₀)).card ≤ N₀ :=
    le_trans (Finset.card_le_card hsub) (by rw [Finset.card_range])
  convert Nat.cast_le (α := ℝ).mpr hnat

private theorem compIter_two_pow_mul_ab (v M : ℕ) : compIter v (2 ^ v * M) = M := by
  induction v with
  | zero => simp [compIter_zero]
  | succ v ih =>
      rw [compIter_succ, pow_succ', mul_assoc,
        compStep_even (by omega : (2 * (2 ^ v * M)) % 2 = 0),
        Nat.mul_div_cancel_left _ (by norm_num), ih]

private theorem compIter_two_pow_mul_ge_ab (v M : ℕ) {t : ℕ} (ht : t ≤ v) :
    M ≤ compIter t (2 ^ v * M) := by
  induction v generalizing t with
  | zero =>
      have ht0 : t = 0 := by omega
      subst ht0; simp [compIter_zero]
  | succ v ih =>
      cases t with
      | zero => simp only [compIter_zero]; exact Nat.le_mul_of_pos_left M (Nat.two_pow_pos (v + 1))
      | succ t =>
          rw [compIter_succ, pow_succ', mul_assoc,
            compStep_even (by omega : (2 * (2 ^ v * M)) % 2 = 0),
            Nat.mul_div_cancel_left _ (by norm_num)]
          exact ih (by omega)

private theorem collatzIter_two_pow_mul_ab (v M : ℕ) : collatzIter v (2 ^ v * M) = M := by
  induction v with
  | zero => simp [collatzIter_zero]
  | succ v ih =>
      rw [collatzIter_succ, pow_succ', mul_assoc,
        collatzStep_even (by omega : (2 * (2 ^ v * M)) % 2 = 0),
        Nat.mul_div_cancel_left _ (by norm_num), ih]

private theorem collatzIter_two_pow_mul_ge_ab (v M : ℕ) {t : ℕ} (ht : t ≤ v) :
    M ≤ collatzIter t (2 ^ v * M) := by
  induction v generalizing t with
  | zero =>
      have ht0 : t = 0 := by omega
      subst ht0; simp [collatzIter_zero]
  | succ v ih =>
      cases t with
      | zero => simp only [collatzIter_zero]; exact Nat.le_mul_of_pos_left M (Nat.two_pow_pos (v + 1))
      | succ t =>
          rw [collatzIter_succ, pow_succ', mul_assoc,
            collatzStep_even (by omega : (2 * (2 ^ v * M)) % 2 = 0),
            Nat.mul_div_cancel_left _ (by norm_num)]
          exact ih (by omega)

/-- For fixed `v : ℕ`, the `2^v`-rescaled cutoff `M ↦ f (2^v * M)` inherits both `f → ∞`
and `log f(n) / √(log n) → 0`. -/
private theorem tendsto_f_pow_two_mul_ab {f : ℕ → ℝ}
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (v : ℕ) :
    Filter.Tendsto (fun M : ℕ => f (2 ^ v * M)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun M : ℕ => Real.log (f (2 ^ v * M)) / Real.sqrt (Real.log (M : ℝ))) Filter.atTop (nhds 0) := by
  have hmul_top : Filter.Tendsto (fun M : ℕ => 2 ^ v * M) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B; refine ⟨B, fun M hM => le_trans hM (Nat.le_mul_of_pos_left M (Nat.two_pow_pos v))⟩
  refine ⟨hf_top.comp hmul_top, ?_⟩
  rw [Metric.tendsto_atTop] at hf_slow ⊢
  intro ε hε
  set c : ℝ := Real.sqrt ((v : ℝ) + 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨N₁, hN₁⟩ := hf_slow (ε / c) (by positivity)
  refine ⟨max N₁ 4, fun M hM => ?_⟩
  have hM4 : 4 ≤ M := le_trans (le_max_right _ _) hM
  have hMN1 : N₁ ≤ 2 ^ v * M := le_trans (le_trans (le_max_left _ _) hM) (Nat.le_mul_of_pos_left M (Nat.two_pow_pos v))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogM_ge1 : (1 : ℝ) ≤ Real.log (M : ℝ) := by
    have h1 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.exp 1 ≤ (M : ℝ) := le_trans h1 (by exact_mod_cast hM4)
    have h3 := Real.log_le_log (Real.exp_pos 1) h2; rwa [Real.log_exp] at h3
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hlogM_ge1]
  have hlog_mul : Real.log ((2 ^ v * M : ℕ) : ℝ) = Real.log (M : ℝ) + (v : ℝ) * Real.log 2 := by
    push_cast; rw [Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow]; ring
  have hlog_le : Real.log ((2 ^ v * M : ℕ) : ℝ) ≤ ((v : ℝ) + 2) * Real.log (M : ℝ) := by
    rw [hlog_mul]
    have hv1 : (v : ℝ) * Real.log 2 ≤ (v : ℝ) * 1 := mul_le_mul_of_nonneg_left (le_of_lt log_two_lt_one_ab) (Nat.cast_nonneg v)
    have hv2 : (v : ℝ) * 1 ≤ (v : ℝ) * Real.log (M : ℝ) := mul_le_mul_of_nonneg_left hlogM_ge1 (Nat.cast_nonneg v)
    linarith only [hv1, hv2, hlogM_pos]
  have hrt_le : Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) ≤ c * Real.sqrt (Real.log (M : ℝ)) := by
    have h1 := Real.sqrt_le_sqrt hlog_le
    rwa [Real.sqrt_mul (by positivity)] at h1
  have hlog2vM_pos : 0 < Real.log ((2 ^ v * M : ℕ) : ℝ) := by
    rw [hlog_mul]; have := log_two_pos_ab; positivity
  have hdist := hN₁ (2 ^ v * M) hMN1
  rw [Real.dist_eq, sub_zero] at hdist ⊢
  have hrew : |Real.log (f (2 ^ v * M)) / Real.sqrt (Real.log (M : ℝ))| =
      |Real.log (f (2 ^ v * M)) / Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ))| *
        (Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) / Real.sqrt (Real.log (M : ℝ))) := by
    rw [abs_div, abs_div, abs_of_pos (Real.sqrt_pos.mpr hlogM_pos),
      abs_of_pos (Real.sqrt_pos.mpr hlog2vM_pos)]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hlogM_pos), ne_of_gt (Real.sqrt_pos.mpr hlog2vM_pos)]
  rw [hrew]
  have hrat_le : Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) / Real.sqrt (Real.log (M : ℝ)) ≤ c :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hlogM_pos)).mpr hrt_le
  calc |Real.log (f (2 ^ v * M)) / Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ))| *
          (Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) / Real.sqrt (Real.log (M : ℝ)))
      ≤ |Real.log (f (2 ^ v * M)) / Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ))| * c :=
        mul_le_mul_of_nonneg_left hrat_le (abs_nonneg _)
    _ < (ε / c) * c := mul_lt_mul_of_pos_right hdist hc_pos
    _ = ε := div_mul_cancel₀ ε (ne_of_gt hc_pos)

/-- Generic `2^v`-shell lift of an `oddIcc` almost-bounded CLT to ALL positive integers `[1, X]`. -/
private theorem tendsto_probIcc_of_tendsto_oddIcc_ab (F : ℕ → ℕ → ℕ) {μ σ : ℝ}
    (hμ : 0 < μ) (hσ : 0 < σ)
    (hF_add : ∀ a b n, F (a + b) n = F a (F b n))
    (hF_pow : ∀ v M, F v (2 ^ v * M) = M)
    (hF_ge : ∀ v M t, t ≤ v → M ≤ F t (2 ^ v * M))
    (h_odd : ∀ {g : ℕ → ℝ},
      Filter.Tendsto g Filter.atTop Filter.atTop →
      Filter.Tendsto (fun n : ℕ => Real.log (g n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0) →
      ∀ u : ℝ,
        Filter.Tendsto (fun X : ℕ =>
          probOddIcc X (fun M =>
            ∃ k : ℕ, (k : ℝ) ≤ μ * Real.log (M : ℝ) + u * σ * Real.sqrt (Real.log (M : ℝ)) ∧
              (F k M : ℝ) ≤ g M))
          Filter.atTop (nhds (gaussianCDF u)))
    {f : ℕ → ℝ}
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (t : ℝ) :
    Filter.Tendsto (fun X : ℕ =>
      probIcc X (fun n =>
        ∃ k : ℕ, (k : ℝ) ≤ μ * Real.log (n : ℝ) + t * σ * Real.sqrt (Real.log (n : ℝ)) ∧
          (F k n : ℝ) ≤ f n))
      Filter.atTop (nhds (gaussianCDF t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K₂ : ℕ := ⌈4 / ε⌉₊ + 4
  have h2K_inv : 1 / (2 : ℝ) ^ K₂ < ε / 4 := by
    have hc : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil (4 / ε)
    have hlt : (K₂ : ℝ) < (2 : ℝ) ^ K₂ := by exact_mod_cast Nat.lt_two_pow_self (n := K₂)
    have hK_ge : (⌈4 / ε⌉₊ : ℝ) + 4 = (K₂ : ℝ) := by dsimp only [K₂]; push_cast; rfl
    rw [div_lt_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ K₂ by positivity)]
    have h4 : 4 / ε < (2 : ℝ) ^ K₂ := by linarith only [hc, hlt, hK_ge]
    have h5 := (div_lt_iff₀ hε).mp h4
    linarith only [h5]
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  set E_all : ℕ → Prop := fun n =>
    ∃ k : ℕ, (k : ℝ) ≤ μ * Real.log (n : ℝ) + t * σ * Real.sqrt (Real.log (n : ℝ)) ∧ (F k n : ℝ) ≤ f n
  -- For each fixed `v : ℕ`, obtain threshold `X_v` so `|probOddIcc Y (E_all (2^v * ·)) - Φ(t)| ≤ ε / 2` for `Y ≥ X_v`.
  have hshell_ex : ∀ v : ℕ, ∃ X_v : ℕ, ∀ Y : ℕ, X_v ≤ Y →
      |probOddIcc Y (fun M => E_all (2 ^ v * M)) - gaussianCDF t| ≤ ε / 2 := by
    intro v
    set f_v : ℕ → ℝ := fun M => f (2 ^ v * M)
    obtain ⟨hfv_top, hfv_slow⟩ := tendsto_f_pow_two_mul_ab hf_top hf_slow v
    obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hfv_slow) (1 / 2 : ℝ) (by norm_num)
    set L_v : ℝ := ((μ * (v : ℝ) + (v : ℝ) + |t| * σ * (v : ℝ) + 4) / (δ * σ)) ^ (2 : ℕ) + 16
    set M_v : ℕ := max M₁ (max 16 (⌈Real.exp L_v⌉₊ + 1))
    obtain ⟨Y_up, hY_up⟩ := Metric.tendsto_atTop.mp (h_odd hfv_top hfv_slow (t + δ)) (ε / 8) (by positivity)
    obtain ⟨Y_lo, hY_lo⟩ := Metric.tendsto_atTop.mp (h_odd hfv_top hfv_slow (t - δ)) (ε / 8) (by positivity)
    set X_v : ℕ := max (max Y_up Y_lo) (max 4 (⌈16 * (M_v : ℝ) / ε⌉₊ + 1))
    refine ⟨X_v, fun Y hY => ?_⟩
    have hY4 : 4 ≤ Y := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hY)
    have hsmall : probOddIcc Y (fun M => M < M_v) ≤ ε / 8 := by
      have h1 := probOddIcc_lt_cut_ab (X := Y) (M₀ := M_v) (by omega)
      have h2 : 16 * (M_v : ℝ) / ε ≤ (Y : ℝ) := by
        have hc := Nat.le_ceil (16 * (M_v : ℝ) / ε)
        have hle : (⌈16 * (M_v : ℝ) / ε⌉₊ : ℝ) + 1 ≤ (Y : ℝ) := by
          exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hY)
        linarith only [hc, hle]
      have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
      have h3 : 2 * (M_v : ℝ) / (Y : ℝ) ≤ ε / 8 := by
        rw [div_le_iff₀ hY_pos]
        have h4 := (div_le_iff₀ hε).mp h2
        linarith only [h4]
      exact le_trans h1 h3
    -- Pointwise sandwich for all `M ≥ M_v`!
    set E_odd : ℝ → ℕ → Prop := fun u M =>
      ∃ k : ℕ, (k : ℝ) ≤ μ * Real.log (M : ℝ) + u * σ * Real.sqrt (Real.log (M : ℝ)) ∧ (F k M : ℝ) ≤ f_v M
    have hpw : ∀ M : ℕ, M_v ≤ M →
        (E_all (2 ^ v * M) → E_odd (t + δ) M) ∧ (E_odd (t - δ) M → E_all (2 ^ v * M)) := by
      intro M hM
      have hMM1 : M₁ ≤ M := le_trans (le_max_left _ _) hM
      have hM16 : 16 ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM)
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlogM_ge : L_v ≤ Real.log (M : ℝ) := by
        have h1 : Real.exp L_v ≤ (M : ℝ) := by
          have hc := Nat.le_ceil (Real.exp L_v)
          have hle : (⌈Real.exp L_v⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by
            exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM)
          linarith only [hc, hle]
        have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
      have hlogM_16 : 16 ≤ Real.log (M : ℝ) := by dsimp only [L_v] at hlogM_ge; linarith [sq_nonneg ((μ * (v : ℝ) + (v : ℝ) + |t| * σ * (v : ℝ) + 4) / (δ * σ))]
      have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hlogM_16]
      have hrtM_ge4 : 4 ≤ Real.sqrt (Real.log (M : ℝ)) := by
        have := Real.sqrt_le_sqrt hlogM_16
        rwa [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)] at this
      have hlog_mul : Real.log ((2 ^ v * M : ℕ) : ℝ) = Real.log (M : ℝ) + (v : ℝ) * Real.log 2 := by
        push_cast; rw [Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow]; ring
      have hrt_diff : 0 ≤ Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) - Real.sqrt (Real.log (M : ℝ)) ∧
          Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) - Real.sqrt (Real.log (M : ℝ)) ≤ (v : ℝ) := by
        have hge : Real.log (M : ℝ) ≤ Real.log ((2 ^ v * M : ℕ) : ℝ) := by
          rw [hlog_mul]; have := log_two_pos_ab; linarith [mul_nonneg (Nat.cast_nonneg v) (le_of_lt log_two_pos_ab)]
        have h0 : 0 ≤ Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) - Real.sqrt (Real.log (M : ℝ)) :=
          sub_nonneg.mpr (Real.sqrt_le_sqrt hge)
        refine ⟨h0, ?_⟩
        have hsum_ge : 1 ≤ Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) + Real.sqrt (Real.log (M : ℝ)) := by
          linarith only [hrtM_ge4, Real.sqrt_nonneg (Real.log ((2 ^ v * M : ℕ) : ℝ))]
        have hsq : (Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) - Real.sqrt (Real.log (M : ℝ))) *
            (Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) + Real.sqrt (Real.log (M : ℝ))) = (v : ℝ) * Real.log 2 := by
          have a := Real.sq_sqrt (le_trans (le_of_lt hlogM_pos) hge)
          have b := Real.sq_sqrt (le_of_lt hlogM_pos)
          linarith only [a, b, hlog_mul,
            show (Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) - Real.sqrt (Real.log (M : ℝ))) *
              (Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) + Real.sqrt (Real.log (M : ℝ))) =
              Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) ^ 2 - Real.sqrt (Real.log (M : ℝ)) ^ 2 by ring]
        have hv1 : (v : ℝ) * Real.log 2 ≤ (v : ℝ) := by
          have := mul_le_mul_of_nonneg_left (le_of_lt log_two_lt_one_ab) (Nat.cast_nonneg v); linarith only [this]
        nlinarith only [h0, hsum_ge, hsq, hv1]
      have hshift_le : μ * (v : ℝ) + (v : ℝ) + |t| * σ * (v : ℝ) ≤ δ * σ * Real.sqrt (Real.log (M : ℝ)) := by
        have h1 : ((μ * (v : ℝ) + (v : ℝ) + |t| * σ * (v : ℝ) + 4) / (δ * σ)) ^ (2 : ℕ) ≤ Real.log (M : ℝ) := by
          dsimp only [L_v] at hlogM_ge; linarith only [hlogM_ge]
        have h2 := Real.sqrt_le_sqrt h1; rw [Real.sqrt_sq (by positivity)] at h2
        have h3 := (div_le_iff₀ (mul_pos hδ hσ)).mp h2
        linarith only [h3]
      have hfv_lt_M : f_v M < (M : ℝ) := by
        by_cases hfpos : 0 < f_v M
        · have hdist := hM₁ M hMM1
          rw [Real.dist_eq, sub_zero] at hdist
          have hlogfv : Real.log (f_v M) < (1 / 2 : ℝ) * Real.sqrt (Real.log (M : ℝ)) :=
            (div_lt_iff₀ (Real.sqrt_pos.mpr hlogM_pos)).mp (abs_lt.mp hdist).2
          have hrt_le : Real.sqrt (Real.log (M : ℝ)) ≤ Real.log (M : ℝ) := by
            have := Real.sqrt_le_sqrt (show Real.log (M : ℝ) ≤ Real.log (M : ℝ) ^ (2 : ℕ) by nlinarith only [hlogM_16])
            rwa [Real.sqrt_sq (le_of_lt hlogM_pos)] at this
          have hlog_lt : Real.log (f_v M) < Real.log (M : ℝ) := by linarith only [hlogfv, hrt_le, hlogM_16]
          have hexp := Real.exp_lt_exp.mpr hlog_lt
          rwa [Real.exp_log hfpos, Real.exp_log hM_pos] at hexp
        · push Not at hfpos; linarith only [hfpos, hM_pos]
      have ht_term : |t * σ * (Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) - Real.sqrt (Real.log (M : ℝ)))| ≤
          |t| * σ * (v : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos hσ, abs_of_nonneg hrt_diff.1]
        exact mul_le_mul_of_nonneg_left hrt_diff.2 (by positivity)
      have hv_log2 : (v : ℝ) * Real.log 2 ≤ (v : ℝ) := by
        have := mul_le_mul_of_nonneg_left (le_of_lt log_two_lt_one_ab) (Nat.cast_nonneg v); linarith only [this]
      constructor
      · rintro ⟨k, hkle, hkf⟩
        have hkv : v ≤ k := by
          by_contra hlt; push Not at hlt
          have hgeM : (M : ℝ) ≤ (F k (2 ^ v * M) : ℝ) := Nat.cast_le.mpr (hF_ge v M k (le_of_lt hlt))
          linarith only [hgeM, hkf, hfv_lt_M]
        refine ⟨k - v, ?_, ?_⟩
        · rw [Nat.cast_sub hkv]
          have hμv : μ * ((v : ℝ) * Real.log 2) ≤ μ * (v : ℝ) := mul_le_mul_of_nonneg_left hv_log2 (le_of_lt hμ)
          rw [hlog_mul] at hkle
          linarith only [hkle, hμv, (abs_le.mp ht_term).2, hshift_le,
            show t * σ * Real.sqrt (Real.log (M : ℝ) + (v : ℝ) * Real.log 2) =
              t * σ * Real.sqrt (Real.log (M : ℝ)) +
              t * σ * (Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) - Real.sqrt (Real.log (M : ℝ))) by
                rw [hlog_mul]; ring,
            show (t + δ) * σ * Real.sqrt (Real.log (M : ℝ)) =
              t * σ * Real.sqrt (Real.log (M : ℝ)) + δ * σ * Real.sqrt (Real.log (M : ℝ)) by ring,
            show 0 ≤ (v : ℝ) from Nat.cast_nonneg v]
        · have hEq : F (k - v) M = F k (2 ^ v * M) :=
            calc F (k - v) M = F (k - v) (F v (2 ^ v * M)) := by rw [hF_pow]
              _ = F (k - v + v) (2 ^ v * M) := (hF_add _ _ _).symm
              _ = F k (2 ^ v * M) := by rw [Nat.sub_add_cancel hkv]
          rw [hEq]; exact hkf
      · rintro ⟨k', hk'le, hk'f⟩
        refine ⟨k' + v, ?_, ?_⟩
        · rw [Nat.cast_add, hlog_mul]
          have hμv_nn : 0 ≤ μ * ((v : ℝ) * Real.log 2) := by have := log_two_pos_ab; positivity
          have hμ_nn : 0 ≤ μ * (v : ℝ) := by positivity
          linarith only [hk'le, hμv_nn, hμ_nn, (abs_le.mp ht_term).1, hshift_le,
            show t * σ * Real.sqrt (Real.log (M : ℝ) + (v : ℝ) * Real.log 2) =
              t * σ * Real.sqrt (Real.log (M : ℝ)) +
              t * σ * (Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ)) - Real.sqrt (Real.log (M : ℝ))) by
                rw [hlog_mul]; ring,
            show (t - δ) * σ * Real.sqrt (Real.log (M : ℝ)) =
              t * σ * Real.sqrt (Real.log (M : ℝ)) - δ * σ * Real.sqrt (Real.log (M : ℝ)) by ring]
        · rw [hF_add, hF_pow]; exact hk'f
    have hup_v : probOddIcc Y (fun M => E_all (2 ^ v * M)) ≤
        probOddIcc Y (E_odd (t + δ)) + probOddIcc Y (fun M => M < M_v) := by
      apply probOddIcc_le_add_ab; intro M _ hE
      by_cases hlt : M < M_v
      · exact Or.inr hlt
      · exact Or.inl ((hpw M (not_lt.mp hlt)).1 hE)
    have hlo_v : probOddIcc Y (E_odd (t - δ)) ≤
        probOddIcc Y (fun M => E_all (2 ^ v * M)) + probOddIcc Y (fun M => M < M_v) := by
      apply probOddIcc_le_add_ab; intro M _ hE
      by_cases hlt : M < M_v
      · exact Or.inr hlt
      · exact Or.inl ((hpw M (not_lt.mp hlt)).2 hE)
    have hY_up_d := hY_up Y (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hY))
    have hY_lo_d := hY_lo Y (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hY))
    rw [Real.dist_eq] at hY_up_d hY_lo_d
    have hlip_up := (abs_le.mp (gaussianCDF_lipschitz_one (t + δ) t)).2
    rw [add_sub_cancel_left, abs_of_pos hδ] at hlip_up
    have hlip_lo := (abs_le.mp (gaussianCDF_lipschitz_one (t - δ) t)).1
    rw [show t - δ - t = -δ by ring, abs_neg, abs_of_pos hδ] at hlip_lo
    have hδ_eq : δ = ε / 4 := rfl
    exact abs_le.mpr ⟨by linarith only [hlo_v, (abs_lt.mp hY_lo_d).1, hlip_lo, hsmall, hδ_eq],
      by linarith only [hup_v, (abs_lt.mp hY_up_d).2, hlip_up, hsmall, hδ_eq]⟩
  choose X_of hX_of using hshell_ex
  set X_max : ℕ := (Finset.range K₂).sup X_of
  set X₀ : ℕ := max 4 ((X_max + 1) * 2 ^ K₂)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX4 : 4 ≤ X := le_trans (le_max_left _ _) hX
  have hshells : ∀ v < K₂, |probOddIcc (X / 2 ^ v) (fun M => E_all (2 ^ v * M)) - gaussianCDF t| ≤ ε / 2 := by
    intro v hv
    have hv_le : X_of v ≤ X_max := Finset.le_sup (f := X_of) (Finset.mem_range.mpr hv)
    have hpow : 2 ^ v ≤ 2 ^ K₂ := Nat.pow_le_pow_right (by norm_num) (le_of_lt hv)
    have hdivK : X_max + 1 ≤ X / 2 ^ K₂ :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos K₂)).mpr (le_trans (le_max_right _ _) hX)
    have hge : X_of v ≤ X / 2 ^ v :=
      le_trans hv_le (le_trans (by omega : X_max ≤ X / 2 ^ K₂) (Nat.div_le_div_left hpow (Nat.two_pow_pos v)))
    exact hX_of v (X / 2 ^ v) hge
  have hq := gaussianCDF_pos_and_lt_one t
  have hlift := probIcc_sub_le_of_oddIcc_pow_two_ab (X := X) (K := K₂) (by omega) E_all
    (le_of_lt hq.1) (le_of_lt hq.2) (by positivity) hshells
  rw [Real.dist_eq]
  dsimp only [δ] at h2K_inv
  linarith only [hlift, h2K_inv, hε]

/-- **Theorem 7.3 (Compressed Collatz Zero-`ε`-Gap Lagarias–Weiss CLT on ALL `[1, X]`)**:
For EVERY function `f : ℕ → ℝ` satisfying `f(n) → ∞` and `log(f n) / √(log n) → 0`
(for example `f(n) = log log log n`), and EVERY `t : ℝ`, across ALL positive integers `n ∈ [1, X]`,
the compressed Collatz stopping time to `f(n)` obeys the full `ε = 0` Gaussian CLT:
$$\lim_{X \to \infty} \frac{1}{X} \#\left\{n \in [1, X] : \exists k \le \frac{2}{\log(4/3)}\log n + t \frac{\sqrt{2}\log 3}{(\log(4/3))^{3/2}}\sqrt{\log n},\; T_{\mathrm{comp}}^k(n) \le f(n)\right\} = \Phi(t).$$ -/
theorem lagarias_weiss_almost_bounded_compressed_clt {f : ℕ → ℝ}
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (t : ℝ) :
    Filter.Tendsto (fun X : ℕ =>
      probIcc X (fun n =>
        ∃ k : ℕ, (k : ℝ) ≤ compMu * Real.log (n : ℝ) + t * compSigma * Real.sqrt (Real.log (n : ℝ)) ∧
          (compIter k n : ℝ) ≤ f n))
      Filter.atTop (nhds (gaussianCDF t)) :=
  tendsto_probIcc_of_tendsto_oddIcc_ab compIter compMu_pos compSigma_pos
    compIter_add compIter_two_pow_mul_ab (fun v M _ ht => compIter_two_pow_mul_ge_ab v M ht)
    (fun hgt hgs u => lagarias_weiss_almost_bounded_compressed_clt_odd_Icc hgt hgs u)
    hf_top hf_slow t

/-- **Theorem 7.3 (Standard Collatz Zero-`ε`-Gap Lagarias–Weiss CLT on ALL `[1, X]`)**:
For EVERY function `f : ℕ → ℝ` satisfying `f(n) → ∞` and `log(f n) / √(log n) → 0`
(for example `f(n) = log log log n`), and EVERY `t : ℝ`, across ALL positive integers `n ∈ [1, X]`,
the standard Collatz stopping time to `f(n)` obeys the full `ε = 0` Lagarias–Weiss (1992) Gaussian CLT:
$$\lim_{X \to \infty} \frac{1}{X} \#\left\{n \in [1, X] : \exists k \le \frac{3}{\log(4/3)}\log n + t \frac{\sqrt{2}\log 6}{(\log(4/3))^{3/2}}\sqrt{\log n},\; T^k(n) \le f(n)\right\} = \Phi(t).$$ -/
theorem lagarias_weiss_almost_bounded_standard_clt {f : ℕ → ℝ}
    (hf_top : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_slow : Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0))
    (t : ℝ) :
    Filter.Tendsto (fun X : ℕ =>
      probIcc X (fun n =>
        ∃ k : ℕ, (k : ℝ) ≤ collatzMu * Real.log (n : ℝ) + t * collatzSigma * Real.sqrt (Real.log (n : ℝ)) ∧
          (collatzIter k n : ℝ) ≤ f n))
      Filter.atTop (nhds (gaussianCDF t)) :=
  tendsto_probIcc_of_tendsto_oddIcc_ab collatzIter collatzMu_pos collatzSigma_pos
    collatzIter_add collatzIter_two_pow_mul_ab (fun v M _ ht => collatzIter_two_pow_mul_ge_ab v M ht)
    (fun hgt hgs u => lagarias_weiss_almost_bounded_standard_clt_odd_Icc hgt hgs u)
    hf_top hf_slow t

end Theorem73AlmostBoundedCLT

/-! ### Section 5: Corollary 7.4 — Conditional Proof of the Full `ε = 0` Total-Stopping-Time Lagarias–Weiss Conjecture -/

section Corollary74ConditionalTotalStoppingTime

/-- Universal slowly diverging cutoff construction for Corollary 7.4:
for ANY function `stopOne : ℕ → ℕ`, constructs `f_nat : ℕ → ℕ` with:
1. `1 ≤ f_nat n` for all `n`,
2. `f_nat n → ∞`,
3. `log (f_nat n) / √(log n) → 0`,
4. `max_{1 ≤ m ≤ f_nat n} stopOne m = o(√(log n))`. -/
private theorem slow_cutoff_of_hitting_ab (stopOne : ℕ → ℕ) :
    ∃ f_nat : ℕ → ℕ,
      (∀ n, 1 ≤ f_nat n) ∧
      Filter.Tendsto (fun n : ℕ => (f_nat n : ℝ)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n : ℕ => Real.log (f_nat n : ℝ) / Real.sqrt (Real.log (n : ℝ))) Filter.atTop (nhds 0) ∧
      ∀ c : ℝ, 0 < c →
        ∃ N_c : ℕ, ∀ n : ℕ, N_c ≤ n → ∀ m : ℕ, 1 ≤ m → m ≤ f_nat n →
          (stopOne m : ℝ) ≤ c * Real.sqrt (Real.log (n : ℝ)) := by
  let maxStop : ℕ → ℕ := fun M => (Finset.Icc 1 M).sup stopOne
  let S_cut : ℕ → Finset ℕ := fun n =>
    (Finset.Icc 1 n).filter (fun M => maxStop M ≤ Nat.log 2 (Nat.log 2 n + 1) ∧ M ≤ Nat.log 2 n + 1)
  let f_nat : ℕ → ℕ := fun n => max 1 ((S_cut n).sup id)
  have hf_ge1 : ∀ n, 1 ≤ f_nat n := fun n => le_max_left 1 _
  have hf_le_log : ∀ n, f_nat n ≤ Nat.log 2 n + 1 := by
    intro n
    apply max_le (by omega)
    exact Finset.sup_le fun M hM => (Finset.mem_filter.mp hM).2.2
  have hnatlog_le : ∀ {k : ℕ}, 2 ≤ k → (Nat.log 2 k : ℝ) ≤ 2 * Real.log (k : ℝ) := by
    intro k hk
    have hpow : (2 : ℝ) ^ (Nat.log 2 k) ≤ (k : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hmul := mul_le_mul_of_nonneg_left hlog2_half (Nat.cast_nonneg (Nat.log 2 k))
    linarith only [hlog, hmul]
  have hlog3_rpow : ∀ {L : ℝ}, 16 ≤ L → Real.log (3 * L) ≤ 6 * L ^ ((1 / 4 : ℝ)) := by
    intro L hL16
    have hL_pos : 0 < L := by linarith only [hL16]
    have hlogL : Real.log L ≤ 4 * L ^ ((1 / 4 : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hL_pos] at h1; linarith only [h1]
    have hlog3_le2 : Real.log 3 ≤ 2 := by
      have h1 : (3 : ℝ) ≤ Real.exp 2 := by
        have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
        simp [Finset.sum_range_succ, Nat.factorial] at this; linarith only [this]
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) h1; rwa [Real.log_exp] at this
    have h1_le : (1 : ℝ) ≤ L ^ ((1 / 4 : ℝ)) := Real.one_le_rpow (by linarith only [hL16]) (by norm_num)
    rw [Real.log_mul (by norm_num) (ne_of_gt hL_pos)]
    linarith only [hlogL, hlog3_le2, h1_le]
  refine ⟨f_nat, hf_ge1, ?_, ?_, ?_⟩
  · -- `f_nat n → ∞`:
    rw [Filter.tendsto_atTop_atTop]
    intro B_R
    set B : ℕ := max 1 ⌈B_R⌉₊
    set T : ℕ := maxStop B
    set N₀ : ℕ := 2 ^ (2 ^ (T + 1) + B)
    refine ⟨N₀, fun n hn => ?_⟩
    have hB_mem : B ∈ S_cut n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_max_left 1 _, ?_⟩, ?_, ?_⟩
      · calc B ≤ 2 ^ B := le_of_lt Nat.lt_two_pow_self
          _ ≤ 2 ^ (2 ^ (T + 1) + B) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left B _)
          _ ≤ n := hn
      · have h1 : 2 ^ (2 ^ (T + 1)) ≤ n :=
          le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ B)) hn
        have h2 : 2 ^ (T + 1) ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h1
        have h3 : T + 1 ≤ Nat.log 2 (Nat.log 2 n + 1) :=
          Nat.le_log_of_pow_le (by norm_num) (le_trans h2 (Nat.le_succ _))
        dsimp only [T] at h3; omega
      · have h1 : 2 ^ B ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left B _)) hn
        have h2 : B ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h1
        omega
    have hB_le : B ≤ f_nat n := le_trans (Finset.le_sup (f := id) hB_mem) (le_max_right 1 _)
    have hBR : B_R ≤ (B : ℝ) := le_trans (Nat.le_ceil B_R) (by exact_mod_cast le_max_right 1 ⌈B_R⌉₊)
    exact le_trans hBR (Nat.cast_le.mpr hB_le)
  · -- `log (f_nat n) / √(log n) → 0`:
    rw [Metric.tendsto_atTop]
    intro ε hε
    set L_min : ℝ := max 16 ((12 / ε) ^ (4 : ℕ) + 1)
    set N₀ : ℕ := max 4 (⌈Real.exp L_min⌉₊ + 1)
    refine ⟨N₀, fun n hn => ?_⟩
    have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
    have hlog_ge : L_min ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp L_min ≤ (n : ℝ) := by
        have hc := Nat.le_ceil (Real.exp L_min)
        have hle : (⌈Real.exp L_min⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
        linarith only [hc, hle]
      have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
    set L : ℝ := Real.log (n : ℝ)
    have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hlog_ge
    have hL_pos : 0 < L := by linarith only [hL16]
    have hf_le3L : (f_nat n : ℝ) ≤ 3 * L := by
      have h1 : (f_nat n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hf_le_log n
      have h2 := hnatlog_le (show 2 ≤ n by omega)
      linarith only [h1, h2, hL16]
    have hlogf_nn : 0 ≤ Real.log (f_nat n : ℝ) := Real.log_nonneg (by exact_mod_cast hf_ge1 n)
    have hlogf_le : Real.log (f_nat n : ℝ) ≤ 6 * L ^ ((1 / 4 : ℝ)) :=
      le_trans (Real.log_le_log (Nat.cast_pos.mpr (hf_ge1 n)) hf_le3L) (hlog3_rpow hL16)
    have hL4_gt : 12 / ε < L ^ ((1 / 4 : ℝ)) := by
      have h1 : (12 / ε) ^ (4 : ℕ) < L := by
        have := le_trans (le_max_right _ _) hlog_ge; linarith only [this]
      have h2 := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlogf_nn (Real.sqrt_nonneg L))]
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hL_pos)]
    have hrt_eq : L ^ ((1 / 4 : ℝ)) * L ^ ((1 / 4 : ℝ)) = Real.sqrt L := by
      rw [← Real.rpow_add hL_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have h12 : 12 < ε * L ^ ((1 / 4 : ℝ)) := by
      have := (div_lt_iff₀ hε).mp hL4_gt; linarith only [this]
    have hmul := mul_lt_mul_of_pos_right h12 (Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ))
    have hrew : ε * L ^ ((1 / 4 : ℝ)) * L ^ ((1 / 4 : ℝ)) = ε * Real.sqrt L := by
      rw [mul_assoc, hrt_eq]
    have hpos4 : 0 < L ^ ((1 / 4 : ℝ)) := Real.rpow_pos_of_pos hL_pos _
    linarith only [hlogf_le, hmul, hrew, hpos4]
  · -- `max_{1 ≤ m ≤ f_nat n} stopOne m ≤ c * √(log n)` for large `n`:
    intro c hc
    set L_min : ℝ := max 16 ((24 / c) ^ (4 : ℕ) + 1)
    set N_c : ℕ := max (2 ^ (2 ^ (maxStop 1 + 1) + 1)) (max 4 (⌈Real.exp L_min⌉₊ + 1))
    refine ⟨N_c, fun n hn m hm1 hmf => ?_⟩
    have hn4 : 4 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn_pow : 2 ^ (2 ^ (maxStop 1 + 1) + 1) ≤ n := le_trans (le_max_left _ _) hn
    have h1_mem : 1 ∈ S_cut n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_, by omega⟩
      have h1 : 2 ^ (2 ^ (maxStop 1 + 1)) ≤ n :=
        le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn_pow
      have h2 : 2 ^ (maxStop 1 + 1) ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h1
      have h3 : maxStop 1 + 1 ≤ Nat.log 2 (Nat.log 2 n + 1) :=
        Nat.le_log_of_pow_le (by norm_num) (by omega)
      omega
    obtain ⟨Mstar, hMstar_mem, hMstar_eq⟩ := Finset.exists_mem_eq_sup (S_cut n) ⟨1, h1_mem⟩ id
    have hMstar_ge1 : 1 ≤ Mstar := (Finset.mem_Icc.mp (Finset.mem_filter.mp hMstar_mem).1).1
    have hf_eq : f_nat n = Mstar := by
      dsimp only [f_nat]; rw [hMstar_eq]; exact max_eq_right hMstar_ge1
    have hstop_le : stopOne m ≤ Nat.log 2 (Nat.log 2 n + 1) := by
      have hm_in : m ∈ Finset.Icc 1 Mstar := Finset.mem_Icc.mpr ⟨hm1, hf_eq ▸ hmf⟩
      exact le_trans (Finset.le_sup (f := stopOne) hm_in) (Finset.mem_filter.mp hMstar_mem).2.1
    have hlog_ge : L_min ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp L_min ≤ (n : ℝ) := by
        have hc' := Nat.le_ceil (Real.exp L_min)
        have hle : (⌈Real.exp L_min⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
        linarith only [hc', hle]
      have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
    set L : ℝ := Real.log (n : ℝ)
    have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hlog_ge
    have hL_pos : 0 < L := by linarith only [hL16]
    have hlog2n_ge2 : 2 ≤ Nat.log 2 n + 1 := by
      have : 2 ^ 1 ≤ n := by omega
      have := Nat.le_log_of_pow_le (by norm_num) this
      omega
    have hstop_R : (stopOne m : ℝ) ≤ 12 * L ^ ((1 / 4 : ℝ)) := by
      have h1 : (stopOne m : ℝ) ≤ (Nat.log 2 (Nat.log 2 n + 1) : ℝ) := Nat.cast_le.mpr hstop_le
      have h2 := hnatlog_le hlog2n_ge2
      have h3 : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * L := by
        push_cast; linarith only [hnatlog_le (show 2 ≤ n by omega), hL16]
      have h4 : Real.log ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ Real.log (3 * L) :=
        Real.log_le_log (by positivity) h3
      have h5 := hlog3_rpow hL16
      linarith only [h1, h2, h4, h5]
    have hL4_gt : 24 / c ≤ L ^ ((1 / 4 : ℝ)) := by
      have h1 : (24 / c) ^ (4 : ℕ) ≤ L := by
        have := le_trans (le_max_right _ _) hlog_ge; linarith only [this]
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
    have h24 : 24 ≤ c * L ^ ((1 / 4 : ℝ)) := by
      have := (div_le_iff₀ hc).mp hL4_gt; linarith only [this]
    have hmul := mul_le_mul_of_nonneg_right h24 (le_of_lt (Real.rpow_pos_of_pos hL_pos (1 / 4 : ℝ)))
    have hrew : c * L ^ ((1 / 4 : ℝ)) * L ^ ((1 / 4 : ℝ)) = c * Real.sqrt L := by
      rw [mul_assoc, ← Real.rpow_add hL_pos, show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hpos4 : 0 ≤ L ^ ((1 / 4 : ℝ)) := le_of_lt (Real.rpow_pos_of_pos hL_pos _)
    linarith only [hstop_R, hmul, hrew, hpos4]

/-- **Corollary 7.4 (Conditional Proof of the Full `ε = 0` Lagarias–Weiss 1992 Conjecture — Standard Collatz)**:
Assuming `CollatzConjecture`, for EVERY `t : ℝ`, the total stopping time `τ₁(n) = inf{k : T^k(n) = 1}`
across ALL positive integers `n ∈ [1, X]` converges in distribution to the standard Gaussian `Φ(t)`
with mean `(3 / log(4/3)) log n` and standard deviation `(√2 log 6 / (log(4/3))^(3/2)) √(log n)`. -/
theorem collatz_conjecture_implies_lagarias_weiss_clt (hCC : CollatzConjecture) (t : ℝ) :
    Filter.Tendsto (fun X : ℕ =>
      probIcc X (fun n =>
        ∃ k : ℕ, (k : ℝ) ≤ collatzMu * Real.log (n : ℝ) + t * collatzSigma * Real.sqrt (Real.log (n : ℝ)) ∧
          collatzIter k n = 1))
      Filter.atTop (nhds (gaussianCDF t)) := by
  classical
  let stopOne : ℕ → ℕ := fun m => if h : ∃ k, collatzIter k m = 1 then Nat.find h else 0
  have hstop_spec : ∀ {m : ℕ}, 1 ≤ m → collatzIter (stopOne m) m = 1 := by
    intro m hm
    have hex : ∃ k, collatzIter k m = 1 := hCC m (by omega)
    dsimp only [stopOne]; simp only [hex, ↓reduceDIte]; exact Nat.find_spec hex
  obtain ⟨f_nat, hf_ge1, hf_top, hf_slow, hf_stop⟩ := slow_cutoff_of_hitting_ab stopOne
  set f : ℕ → ℝ := fun n => (f_nat n : ℝ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨N_δ, hN_δ⟩ := hf_stop (δ * collatzSigma) (mul_pos hδ collatzSigma_pos)
  obtain ⟨X_hi, hX_hi⟩ := Metric.tendsto_atTop.mp
    (lagarias_weiss_almost_bounded_standard_clt hf_top hf_slow t) (ε / 2) (by positivity)
  obtain ⟨X_lo, hX_lo⟩ := Metric.tendsto_atTop.mp
    (lagarias_weiss_almost_bounded_standard_clt hf_top hf_slow (t - δ)) (ε / 4) (by positivity)
  set X₀ : ℕ := max (max X_hi X_lo) (max 4 (⌈4 * (N_δ : ℝ) / ε⌉₊ + 1))
  refine ⟨X₀, fun X hX => ?_⟩
  have hX4 : 4 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hup : probIcc X (fun n => ∃ k : ℕ,
      (k : ℝ) ≤ collatzMu * Real.log (n : ℝ) + t * collatzSigma * Real.sqrt (Real.log (n : ℝ)) ∧
      collatzIter k n = 1) ≤
      probIcc X (fun n => ∃ k : ℕ,
        (k : ℝ) ≤ collatzMu * Real.log (n : ℝ) + t * collatzSigma * Real.sqrt (Real.log (n : ℝ)) ∧
        (collatzIter k n : ℝ) ≤ f n) := by
    apply probIcc_mono; intro n _ ⟨k, hkle, hk1⟩
    exact ⟨k, hkle, by dsimp only [f]; rw [hk1]; exact_mod_cast hf_ge1 n⟩
  have hlo : probIcc X (fun n => ∃ k : ℕ,
      (k : ℝ) ≤ collatzMu * Real.log (n : ℝ) + (t - δ) * collatzSigma * Real.sqrt (Real.log (n : ℝ)) ∧
      (collatzIter k n : ℝ) ≤ f n) ≤
      probIcc X (fun n => ∃ k : ℕ,
        (k : ℝ) ≤ collatzMu * Real.log (n : ℝ) + t * collatzSigma * Real.sqrt (Real.log (n : ℝ)) ∧
        collatzIter k n = 1) + probIcc X (fun n => n < N_δ) := by
    apply probIcc_le_add_ab; intro n hn ⟨k, hkle, hkf⟩
    by_cases hlt : n < N_δ
    · exact Or.inr hlt
    · left
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      set m : ℕ := collatzIter k n
      have hm1 : 1 ≤ m := collatzIter_pos (by omega) k
      have hmf : m ≤ f_nat n := by dsimp only [f] at hkf; exact_mod_cast hkf
      have hs_le := hN_δ n (not_lt.mp hlt) m hm1 hmf
      refine ⟨stopOne m + k, ?_, by rw [collatzIter_add]; exact hstop_spec hm1⟩
      rw [Nat.cast_add]
      linarith only [hkle, hs_le,
        show (t - δ) * collatzSigma * Real.sqrt (Real.log (n : ℝ)) + δ * collatzSigma * Real.sqrt (Real.log (n : ℝ)) =
          t * collatzSigma * Real.sqrt (Real.log (n : ℝ)) by ring]
  have hsmall : probIcc X (fun n => n < N_δ) ≤ ε / 4 := by
    have h1 := probIcc_lt_cut_ab (X := X) (N₀ := N_δ)
    have h2 : 4 * (N_δ : ℝ) / ε ≤ (X : ℝ) := by
      have hc := Nat.le_ceil (4 * (N_δ : ℝ) / ε)
      have hle : (⌈4 * (N_δ : ℝ) / ε⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
      linarith only [hc, hle]
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3 : (N_δ : ℝ) / (X : ℝ) ≤ ε / 4 := by
      rw [div_le_iff₀ hX_pos]; have h4 := (div_le_iff₀ hε).mp h2; linarith only [h4]
    exact le_trans h1 h3
  have hd_hi := hX_hi X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hd_lo := hX_lo X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  rw [Real.dist_eq] at hd_hi hd_lo ⊢
  have hlip := (abs_le.mp (gaussianCDF_lipschitz_one (t - δ) t)).1
  rw [show t - δ - t = -δ by ring, abs_neg, abs_of_pos hδ] at hlip
  have hδ_eq : δ = ε / 4 := rfl
  exact abs_lt.mpr ⟨by linarith only [hlo, (abs_lt.mp hd_lo).1, hlip, hsmall, hδ_eq, hε],
    by linarith only [hup, (abs_lt.mp hd_hi).2, hε]⟩

/-- **Corollary 7.4 (Conditional Proof of the Full `ε = 0` Lagarias–Weiss Conjecture — Compressed Collatz)**:
Assuming `CollatzConjecture`, for EVERY `t : ℝ`, the compressed total stopping time to `1`
across ALL positive integers `n ∈ [1, X]` converges in distribution to `Φ(t)`. -/
theorem collatz_conjecture_implies_compressed_lagarias_weiss_clt (hCC : CollatzConjecture) (t : ℝ) :
    Filter.Tendsto (fun X : ℕ =>
      probIcc X (fun n =>
        ∃ k : ℕ, (k : ℝ) ≤ compMu * Real.log (n : ℝ) + t * compSigma * Real.sqrt (Real.log (n : ℝ)) ∧
          compIter k n = 1))
      Filter.atTop (nhds (gaussianCDF t)) := by
  classical
  have hComp : CompConjecture := collatzConjecture_iff_compConjecture.mp hCC
  let stopOne : ℕ → ℕ := fun m => if h : ∃ k, compIter k m = 1 then Nat.find h else 0
  have hstop_spec : ∀ {m : ℕ}, 1 ≤ m → compIter (stopOne m) m = 1 := by
    intro m hm
    have hex : ∃ k, compIter k m = 1 := hComp m (by omega)
    dsimp only [stopOne]; simp only [hex, ↓reduceDIte]; exact Nat.find_spec hex
  obtain ⟨f_nat, hf_ge1, hf_top, hf_slow, hf_stop⟩ := slow_cutoff_of_hitting_ab stopOne
  set f : ℕ → ℝ := fun n => (f_nat n : ℝ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨N_δ, hN_δ⟩ := hf_stop (δ * compSigma) (mul_pos hδ compSigma_pos)
  obtain ⟨X_hi, hX_hi⟩ := Metric.tendsto_atTop.mp
    (lagarias_weiss_almost_bounded_compressed_clt hf_top hf_slow t) (ε / 2) (by positivity)
  obtain ⟨X_lo, hX_lo⟩ := Metric.tendsto_atTop.mp
    (lagarias_weiss_almost_bounded_compressed_clt hf_top hf_slow (t - δ)) (ε / 4) (by positivity)
  set X₀ : ℕ := max (max X_hi X_lo) (max 4 (⌈4 * (N_δ : ℝ) / ε⌉₊ + 1))
  refine ⟨X₀, fun X hX => ?_⟩
  have hX4 : 4 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hup : probIcc X (fun n => ∃ k : ℕ,
      (k : ℝ) ≤ compMu * Real.log (n : ℝ) + t * compSigma * Real.sqrt (Real.log (n : ℝ)) ∧
      compIter k n = 1) ≤
      probIcc X (fun n => ∃ k : ℕ,
        (k : ℝ) ≤ compMu * Real.log (n : ℝ) + t * compSigma * Real.sqrt (Real.log (n : ℝ)) ∧
        (compIter k n : ℝ) ≤ f n) := by
    apply probIcc_mono; intro n _ ⟨k, hkle, hk1⟩
    exact ⟨k, hkle, by dsimp only [f]; rw [hk1]; exact_mod_cast hf_ge1 n⟩
  have hlo : probIcc X (fun n => ∃ k : ℕ,
      (k : ℝ) ≤ compMu * Real.log (n : ℝ) + (t - δ) * compSigma * Real.sqrt (Real.log (n : ℝ)) ∧
      (compIter k n : ℝ) ≤ f n) ≤
      probIcc X (fun n => ∃ k : ℕ,
        (k : ℝ) ≤ compMu * Real.log (n : ℝ) + t * compSigma * Real.sqrt (Real.log (n : ℝ)) ∧
        compIter k n = 1) + probIcc X (fun n => n < N_δ) := by
    apply probIcc_le_add_ab; intro n hn ⟨k, hkle, hkf⟩
    by_cases hlt : n < N_δ
    · exact Or.inr hlt
    · left
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      set m : ℕ := compIter k n
      have hm1 : 1 ≤ m := by
        have hpos : ∀ r x, 0 < x → 0 < compIter r x := by
          intro r; induction r with
          | zero => intro x hx; simpa [compIter_zero] using hx
          | succ r ih => intro x hx; rw [compIter_succ]; exact ih _ (compStep_pos hx)
        exact hpos k n (by omega)
      have hmf : m ≤ f_nat n := by dsimp only [f] at hkf; exact_mod_cast hkf
      have hs_le := hN_δ n (not_lt.mp hlt) m hm1 hmf
      refine ⟨stopOne m + k, ?_, by rw [compIter_add]; exact hstop_spec hm1⟩
      rw [Nat.cast_add]
      linarith only [hkle, hs_le,
        show (t - δ) * compSigma * Real.sqrt (Real.log (n : ℝ)) + δ * compSigma * Real.sqrt (Real.log (n : ℝ)) =
          t * compSigma * Real.sqrt (Real.log (n : ℝ)) by ring]
  have hsmall : probIcc X (fun n => n < N_δ) ≤ ε / 4 := by
    have h1 := probIcc_lt_cut_ab (X := X) (N₀ := N_δ)
    have h2 : 4 * (N_δ : ℝ) / ε ≤ (X : ℝ) := by
      have hc := Nat.le_ceil (4 * (N_δ : ℝ) / ε)
      have hle : (⌈4 * (N_δ : ℝ) / ε⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
      linarith only [hc, hle]
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3 : (N_δ : ℝ) / (X : ℝ) ≤ ε / 4 := by
      rw [div_le_iff₀ hX_pos]; have h4 := (div_le_iff₀ hε).mp h2; linarith only [h4]
    exact le_trans h1 h3
  have hd_hi := hX_hi X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hd_lo := hX_lo X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  rw [Real.dist_eq] at hd_hi hd_lo ⊢
  have hlip := (abs_le.mp (gaussianCDF_lipschitz_one (t - δ) t)).1
  rw [show t - δ - t = -δ by ring, abs_neg, abs_of_pos hδ] at hlip
  have hδ_eq : δ = ε / 4 := rfl
  exact abs_lt.mpr ⟨by linarith only [hlo, (abs_lt.mp hd_lo).1, hlip, hsmall, hδ_eq, hε],
    by linarith only [hup, (abs_lt.mp hd_hi).2, hε]⟩

/-- **Corollary 7.4 (Conditional Proof of the Full `ε = 0` Lagarias–Weiss Conjecture — Syracuse)**:
Assuming `CollatzConjecture`, for EVERY `t : ℝ`, the Syracuse total stopping time to `1`
across odd integers `N ∈ [1, X]` converges in distribution to `Φ(t)`. -/
theorem collatz_conjecture_implies_syracuse_lagarias_weiss_clt (hCC : CollatzConjecture) (t : ℝ) :
    Filter.Tendsto (fun X : ℕ =>
      probOddIcc X (fun N =>
        ∃ j : ℕ, (j : ℝ) ≤ syrMu * Real.log (N : ℝ) + t * syrSigma * Real.sqrt (Real.log (N : ℝ)) ∧
          syracuseIter j N = 1))
      Filter.atTop (nhds (gaussianCDF t)) := by
  classical
  have hSyr : SyracuseConjecture := collatzConjecture_iff_syracuseConjecture.mp hCC
  let stopOne : ℕ → ℕ := fun m => if h : ∃ j, syracuseIter j m = 1 then Nat.find h else 0
  have hstop_spec : ∀ {m : ℕ}, m % 2 = 1 → syracuseIter (stopOne m) m = 1 := by
    intro m hm
    have hex : ∃ j, syracuseIter j m = 1 := hSyr m hm
    dsimp only [stopOne]; simp only [hex, ↓reduceDIte]; exact Nat.find_spec hex
  obtain ⟨f_nat, hf_ge1, hf_top, hf_slow, hf_stop⟩ := slow_cutoff_of_hitting_ab stopOne
  set f : ℕ → ℝ := fun n => (f_nat n : ℝ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨N_δ, hN_δ⟩ := hf_stop (δ * syrSigma) (mul_pos hδ syrSigma_pos)
  obtain ⟨X_hi, hX_hi⟩ := Metric.tendsto_atTop.mp
    (lagarias_weiss_almost_bounded_syracuse_clt hf_top hf_slow t) (ε / 2) (by positivity)
  obtain ⟨X_lo, hX_lo⟩ := Metric.tendsto_atTop.mp
    (lagarias_weiss_almost_bounded_syracuse_clt hf_top hf_slow (t - δ)) (ε / 4) (by positivity)
  set X₀ : ℕ := max (max X_hi X_lo) (max 4 (⌈8 * (N_δ : ℝ) / ε⌉₊ + 1))
  refine ⟨X₀, fun X hX => ?_⟩
  have hX4 : 4 ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
  have hup : probOddIcc X (fun N => ∃ j : ℕ,
      (j : ℝ) ≤ syrMu * Real.log (N : ℝ) + t * syrSigma * Real.sqrt (Real.log (N : ℝ)) ∧
      syracuseIter j N = 1) ≤
      probOddIcc X (fun N => ∃ j : ℕ,
        (j : ℝ) ≤ syrMu * Real.log (N : ℝ) + t * syrSigma * Real.sqrt (Real.log (N : ℝ)) ∧
        (syracuseIter j N : ℝ) ≤ f N) := by
    apply probOddIcc_mono; intro N _ ⟨j, hjle, hj1⟩
    exact ⟨j, hjle, by dsimp only [f]; rw [hj1]; exact_mod_cast hf_ge1 N⟩
  have hlo : probOddIcc X (fun N => ∃ j : ℕ,
      (j : ℝ) ≤ syrMu * Real.log (N : ℝ) + (t - δ) * syrSigma * Real.sqrt (Real.log (N : ℝ)) ∧
      (syracuseIter j N : ℝ) ≤ f N) ≤
      probOddIcc X (fun N => ∃ j : ℕ,
        (j : ℝ) ≤ syrMu * Real.log (N : ℝ) + t * syrSigma * Real.sqrt (Real.log (N : ℝ)) ∧
        syracuseIter j N = 1) + probOddIcc X (fun N => N < N_δ) := by
    apply probOddIcc_le_add_ab; intro N hN ⟨j, hjle, hjf⟩
    by_cases hlt : N < N_δ
    · exact Or.inr hlt
    · left
      have hNodd : Odd N := (Finset.mem_filter.mp hN).2
      set m : ℕ := syracuseIter j N
      have hmodd : m % 2 = 1 := Nat.odd_iff.mp (syracuseIter_odd hNodd j)
      have hm1 : 1 ≤ m := by omega
      have hmf : m ≤ f_nat N := by dsimp only [f] at hjf; exact_mod_cast hjf
      have hs_le := hN_δ N (not_lt.mp hlt) m hm1 hmf
      refine ⟨stopOne m + j, ?_, by rw [syracuseIter_add]; exact hstop_spec hmodd⟩
      rw [Nat.cast_add]
      linarith only [hjle, hs_le,
        show (t - δ) * syrSigma * Real.sqrt (Real.log (N : ℝ)) + δ * syrSigma * Real.sqrt (Real.log (N : ℝ)) =
          t * syrSigma * Real.sqrt (Real.log (N : ℝ)) by ring]
  have hsmall : probOddIcc X (fun N => N < N_δ) ≤ ε / 4 := by
    have h1 := probOddIcc_lt_cut_ab (X := X) (M₀ := N_δ) (by omega)
    have h2 : 8 * (N_δ : ℝ) / ε ≤ (X : ℝ) := by
      have hc := Nat.le_ceil (8 * (N_δ : ℝ) / ε)
      have hle : (⌈8 * (N_δ : ℝ) / ε⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)
      linarith only [hc, hle]
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have h3 : 2 * (N_δ : ℝ) / (X : ℝ) ≤ ε / 4 := by
      rw [div_le_iff₀ hX_pos]; have h4 := (div_le_iff₀ hε).mp h2; linarith only [h4]
    exact le_trans h1 h3
  have hd_hi := hX_hi X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
  have hd_lo := hX_lo X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
  rw [Real.dist_eq] at hd_hi hd_lo ⊢
  have hlip := (abs_le.mp (gaussianCDF_lipschitz_one (t - δ) t)).1
  rw [show t - δ - t = -δ by ring, abs_neg, abs_of_pos hδ] at hlip
  have hδ_eq : δ = ε / 4 := rfl
  exact abs_lt.mpr ⟨by linarith only [hlo, (abs_lt.mp hd_lo).1, hlip, hsmall, hδ_eq, hε],
    by linarith only [hup, (abs_lt.mp hd_hi).2, hε]⟩

end Corollary74ConditionalTotalStoppingTime
