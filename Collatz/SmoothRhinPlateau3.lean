module

public import Collatz.CycleAmplitudeStrip
public import Collatz.RhinIntegral
public import Collatz.SmoothChebyshevLcm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth-27720 Rhin Upgrade (`κ = 289 / 25 = 11.56`) & Plateau III Cycle Elimination (`C = 541 / 250 = 2.164`)

This module upgrades the zero-PNT Diophantine linear-form exponent for `{1, log 2, log 3}` from
Chebyshev-30 (`α = 1.08`, `κ = 133 / 10 = 13.3`) to Smooth-27720 (`α = 1046 / 1000 = 1.046`,
`κ = 289 / 25 = 11.56`) via `Collatz.SmoothChebyshevLcm.smooth27720_lcm_le_exp`, and pairs it
with an exact 46-cell closed-form multiplicative-strip certificate at **Plateau III**
(`C = 541 / 250 = 2.164 < 3^{19} / 2^{29} ≈ 2.164881`) plus a 335-digit Machin-bracketed
giant-step continued fraction push (`CF #317`, `k ≥ 1.36 × 10^{161}`):

1. **Smooth-27720 Effective Rhin-11.56 Measures (Parameterized & 100% Unconditional)**:
   - `smooth_rhin_linear_form_log2_log3`:
     `(5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (k : ℝ) ^ (-(289 / 25 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|`
     (for all `k ≥ 1, S ≥ 1`).
   - `smooth_rhin_linear_independence_1_log2_log3`:
     `(10 : ℝ) ^ (-32 : ℤ) * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(289 / 25 : ℝ)) ≤ |u0 + u1 * Real.log 2 + u2 * Real.log 3|`
     (for all integers `u0, u1, u2` with `u1 ≠ 0 ∨ u2 ≠ 0`).
   - `smooth_two_pow_sub_three_pow_poly_lower`:
     `(5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (3 : ℝ) ^ k * (k : ℝ) ^ (-(289 / 25 : ℝ)) < (2 : ℝ) ^ S - (3 : ℝ) ^ k`.
   - `syracuse_cycle_period_poly_lower_sharp`:
     `(1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((25 : ℝ) / 314) < (k : ℝ)`
     (and immediate corollary `syracuse_cycle_period_poly_lower_5_63` with exponent `5 / 63`).
2. **Plateau III — Exact 46-Cell Closed-Form Certificate (`C = 541 / 250 = 2.164`)**:
   - Minimal 47-breakpoint rational partition `p46Q` of `[1, 197 / 91)` with closed-form weights
     `w i = 2^(a46Exp i) * ρ^(b46Exp i)` at `ρ = 10883 / 10000` (`45/46` exact equalities + ONE
     check `32 ≤ ρ^41`).
   - Unconditional `syracuse_cycle_strip_2164_exact` and pure-power period law
     `syracuse_cycle_strip_2164_period_le`:
     `(k : ℝ) ≤ 13000 * (syrCycleMin n₀ k : ℝ) ^ (Real.log ((2721 : ℝ) / 2500) / Real.log 3)`.
3. **Certified 335-Digit `Real.log 2, Real.log 3` Brackets & 1-Step Giant CF `#317`**:
   - Certified 335-digit brackets via `2 = (16/15)^7 * (25/24)^5 * (81/80)^3` and
     `3 = (16/15)^11 * (25/24)^8 * (81/80)^5` using `atanhInvLoBlock` / `atanhInvHiBlock`
     (`a = 31, 49, 161`, all exponents `≤ 241 < 256`).
   - `cf_step_to_1e161`: pushes `k ≥ 9.475 × 10^68` (`cf_step_to_9e68`) in ONE step to
     `k ≥ 1.362 × 10^{161}` under `2^900 * (S log 2 - k log 3) ≤ 1`.
4. **Unconditional Plateau III Elimination (`no_nontrivial_cycle_amplitude_le_2164`)**:
   - Rules out ALL nontrivial positive odd Syracuse cycles (arbitrary period, arbitrary wave count)
     satisfying `250 * syrCycleMax n₀ k ≤ 541 * syrCycleMin n₀ k` (`n_max ≤ 2.164 * n_min`).
-/

@[expose] public section

open Polynomial

/-!
## 1. Smooth-27720 (`α = 1046 / 1000`, `κ = 289 / 25`) Linear-Form Measures
-/

/-- Rational upper bound on `Real.exp (1046 / 1000)`. -/
def smoothExp1046Rat : ℚ := 284625 / 100000

/-- Rational upper bound on `Real.exp (10460 / 1000)`. -/
def smoothExp10460Rat : ℚ := 34891552 / 1000

section SmoothRhinEngine

private def lcmIccS (N : ℕ) : ℕ :=
  (Finset.Icc 1 N).lcm id

private theorem lcmIccS_pos (N : ℕ) : 0 < lcmIccS N := by
  exact lcmUpTo_pos N

/-- `Real.exp (1046 / 1000) < 284625 / 100000` via `Real.exp_one_lt_d9` and `Real.exp_bound'` (`n = 6`). -/
private theorem exp_1046_lt : Real.exp (1046 / 1000 : ℝ) < (smoothExp1046Rat : ℝ) := by
  have he1 : Real.exp 1 < (27182818286 / 10 ^ 10 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have he2 : Real.exp (23 / 500 : ℝ) ≤
      ∑ m ∈ Finset.range 6, (23 / 500 : ℝ) ^ m / (m.factorial : ℝ) +
        (23 / 500 : ℝ) ^ 6 * ((6 : ℝ) + 1) / (((6 : ℕ).factorial : ℝ) * 6) :=
    Real.exp_bound' (by norm_num) (by norm_num) (by norm_num : 0 < 6)
  have he2_num : Real.exp (23 / 500 : ℝ) ≤ (104707442 / 10 ^ 8 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at he2
    norm_num at he2
    linarith
  have hsplit : Real.exp (1046 / 1000 : ℝ) = Real.exp 1 * Real.exp (23 / 500 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  have hmul : Real.exp 1 * Real.exp (23 / 500 : ℝ) <
      (27182818286 / 10 ^ 10 : ℝ) * (104707442 / 10 ^ 8 : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right he1 (Real.exp_pos (23 / 500 : ℝ))
    have h2 := mul_le_mul_of_nonneg_left he2_num (by norm_num : (0 : ℝ) ≤ 27182818286 / 10 ^ 10)
    linarith
  have hnum : (27182818286 / 10 ^ 10 : ℝ) * (104707442 / 10 ^ 8 : ℝ) < (smoothExp1046Rat : ℝ) := by
    unfold smoothExp1046Rat; push_cast; norm_num
  linarith

/-- `Real.exp (10460 / 1000) < 34891552 / 1000` via `(Real.exp 1)^10` and `Real.exp_bound'` (`n = 10`). -/
private theorem exp_10460_lt : Real.exp (10460 / 1000 : ℝ) < (smoothExp10460Rat : ℝ) := by
  have he1 : Real.exp 1 < (27182818286 / 10 ^ 10 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have he10 : (Real.exp 1) ^ 10 < (27182818286 / 10 ^ 10 : ℝ) ^ 10 :=
    pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
  have he2 : Real.exp (23 / 50 : ℝ) ≤
      ∑ m ∈ Finset.range 10, (23 / 50 : ℝ) ^ m / (m.factorial : ℝ) +
        (23 / 50 : ℝ) ^ 10 * ((10 : ℝ) + 1) / (((10 : ℕ).factorial : ℝ) * 10) :=
    Real.exp_bound' (by norm_num) (by norm_num) (by norm_num : 0 < 10)
  have he2_num : Real.exp (23 / 50 : ℝ) ≤ (158407399 / 10 ^ 8 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at he2
    norm_num at he2
    linarith
  have hsplit : Real.exp (10460 / 1000 : ℝ) = (Real.exp 1) ^ 10 * Real.exp (23 / 50 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  have hmul : (Real.exp 1) ^ 10 * Real.exp (23 / 50 : ℝ) <
      (27182818286 / 10 ^ 10 : ℝ) ^ 10 * (158407399 / 10 ^ 8 : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right he10 (Real.exp_pos (23 / 50 : ℝ))
    have h2 := mul_le_mul_of_nonneg_left he2_num (by positivity : (0 : ℝ) ≤ (27182818286 / 10 ^ 10 : ℝ) ^ 10)
    linarith
  have hnum : (27182818286 / 10 ^ 10 : ℝ) ^ 10 * (158407399 / 10 ^ 8 : ℝ) < (smoothExp10460Rat : ℝ) := by
    unfold smoothExp10460Rat; push_cast; norm_num
  linarith

/-! ### Computable Kernel Evaluator for the 21 Base Integrals (`s = 0..6, j = 0..2`) -/

private noncomputable def sListToPoly (l : List ℤ) : ℤ[X] :=
  match l with
  | [] => 0
  | a :: t => C a + X * sListToPoly t

private theorem sListToPoly_coeff (l : List ℤ) (k : ℕ) :
    (sListToPoly l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [sListToPoly]
  | cons a t ih =>
    cases k with
    | zero => simp [sListToPoly]
    | succ k =>
      rw [sListToPoly, coeff_add, coeff_C, ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero k)),
          zero_add, coeff_X_mul, ih, List.getD_cons_succ]

private def sListAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: sListAdd xs ys

private theorem sListAdd_toPoly (p q : List ℤ) :
    sListToPoly (sListAdd p q) = sListToPoly p + sListToPoly q := by
  induction p generalizing q with
  | nil => simp [sListAdd, sListToPoly]
  | cons x xs ih =>
    cases q with
    | nil => simp [sListAdd, sListToPoly]
    | cons y ys =>
      simp only [sListAdd, sListToPoly, ih, map_add]; ring

private def sListScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (c * x) :: sListScale c xs

private theorem sListScale_toPoly (c : ℤ) (q : List ℤ) :
    sListToPoly (sListScale c q) = C c * sListToPoly q := by
  induction q with
  | nil => simp [sListScale, sListToPoly]
  | cons x xs ih =>
    simp only [sListScale, sListToPoly, ih, map_mul]; ring

private def sListMulPoly : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: t, q => sListAdd (sListScale a q) (0 :: sListMulPoly t q)

private theorem sListMulPoly_toPoly (p q : List ℤ) :
    sListToPoly (sListMulPoly p q) = sListToPoly p * sListToPoly q := by
  induction p with
  | nil => simp [sListMulPoly, sListToPoly]
  | cons a t ih =>
    simp only [sListMulPoly, sListAdd_toPoly, sListScale_toPoly, sListToPoly, ih, map_zero, zero_add]
    ring

private def sBaseLcm29 : ℕ := 2329089562800

private theorem dvd_sBaseLcm29 {k : ℕ} (hk1 : 1 ≤ k) (hk29 : k ≤ 29) : k ∣ sBaseLcm29 := by
  unfold sBaseLcm29; interval_cases k <;> decide

private theorem sBaseLcm29_pos : 0 < sBaseLcm29 := by
  unfold sBaseLcm29; omega

private def sListSumIdx (f : ℕ → ℤ → ℤ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | k, ck :: rest => f k ck + sListSumIdx f (k + 1) rest

private theorem sListSumIdx_eq_finset (f : ℕ → ℤ → ℤ) (k : ℕ) (l : List ℤ) :
    sListSumIdx f k l = ∑ i ∈ Finset.range l.length, f (k + i) (l.getD i 0) := by
  induction l generalizing k with
  | nil => simp [sListSumIdx]
  | cons a t ih =>
    simp only [sListSumIdx, List.length_cons, Finset.sum_range_succ', add_zero, List.getD_cons_zero,
      List.getD_cons_succ, ih (k + 1)]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show k + 1 + i = k + (i + 1) by omega]

private def sRhinNum1List (cs : List ℤ) (D : ℕ) : ℤ :=
  let K := sBaseLcm29 * 12 ^ D
  sListSumIdx (fun k ck =>
    if k = D then 0
    else if k < D then
      let r := D - k
      ck * ((K / (r * 6 ^ r) : ℕ) : ℤ) * (((3 ^ r : ℕ) : ℤ) - ((2 ^ r : ℕ) : ℤ))
    else
      let p := k - D
      ck * ((K / p : ℕ) : ℤ) * (((3 ^ p : ℕ) : ℤ) - ((2 ^ p : ℕ) : ℤ))) 0 cs

private def sRhinNum2List (cs : List ℤ) (D : ℕ) : ℤ :=
  let K := sBaseLcm29 * 12 ^ D
  sListSumIdx (fun k ck =>
    if k = D then 0
    else if k < D then
      let r := D - k
      ck * ((K / (r * 12 ^ r) : ℕ) : ℤ) * (((4 ^ r : ℕ) : ℤ) - ((3 ^ r : ℕ) : ℤ))
    else
      let p := k - D
      ck * ((K / p : ℕ) : ℤ) * (((4 ^ p : ℕ) : ℤ) - ((3 ^ p : ℕ) : ℤ))) 0 cs

private theorem sRhinNum1List_eq {cs : List ℤ} {a b c D : ℕ}
    (hpoly : sListToPoly cs = rhinPoly a b c) (hlen : cs.length = a + b + c + 1)
    (hDM : D ≤ a + b + c - D) (hM29 : a + b + c - D ≤ 29) :
    (sRhinNum1List cs D : ℝ) = ((sBaseLcm29 * 12 ^ D : ℕ) : ℝ) * (rhinP1 a b c D : ℝ) := by
  set K := sBaseLcm29 * 12 ^ D
  have hcoeff : ∀ k, cs.getD k 0 = (rhinPoly a b c).coeff k := fun k => by
    rw [← sListToPoly_coeff, hpoly]
  unfold sRhinNum1List
  rw [sListSumIdx_eq_finset, hlen]
  unfold rhinP1
  simp only [zero_add]
  rw [Int.cast_sum, Rat.cast_sum, Finset.mul_sum]
  have hDmem : D ∈ Finset.range (a + b + c + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hDmem]
  simp only [↓reduceIte, Int.cast_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_erase, Finset.mem_range] at hk
  rcases hk with ⟨hkD, hklt⟩
  simp only [hkD, ↓reduceIte, hcoeff]
  by_cases hlt : k < D
  · simp only [hlt, ↓reduceIte]
    set r := D - k
    have hr1 : 1 ≤ r := by omega
    have hr29 : r ≤ 29 := by omega
    have h6r : 6 ^ r ∣ 12 ^ D := by
      have h1 : 6 ^ r ∣ 12 ^ r := by
        rw [show (12 : ℕ) = 6 * 2 by norm_num, mul_pow]; exact dvd_mul_right _ _
      exact dvd_trans h1 (pow_dvd_pow 12 (by omega : r ≤ D))
    have hdvd : r * 6 ^ r ∣ K := mul_dvd_mul (dvd_sBaseLcm29 hr1 hr29) h6r
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h6eq : ((K / (r * 6 ^ r) : ℕ) : ℝ) = (K : ℝ) / ((r : ℝ) * (2 : ℝ) ^ r * (3 : ℝ) ^ r) := by
      have hmul : ((K / (r * 6 ^ r) : ℕ) : ℝ) * ((r : ℝ) * (6 : ℝ) ^ r) = (K : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have h6pow : (6 : ℝ) ^ r = (2 : ℝ) ^ r * (3 : ℝ) ^ r := by rw [← mul_pow]; norm_num
      rw [eq_div_iff (by positivity : (r : ℝ) * (2 : ℝ) ^ r * (3 : ℝ) ^ r ≠ 0)]
      rw [h6pow] at hmul; linarith
    have hkd : ((k : ℤ) - (D : ℤ)) = -(r : ℤ) := by omega
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, h6eq]
    rw [hkd, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_zpow, Rat.cast_zpow,
        Rat.cast_intCast, Rat.cast_intCast, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    push_cast; field_simp [hrR]; ring
  · simp only [hlt, ↓reduceIte]
    set p := k - D
    have hp1 : 1 ≤ p := by omega
    have hp29 : p ≤ 29 := by omega
    have hdvd : p ∣ K := dvd_trans (dvd_sBaseLcm29 hp1 hp29) (dvd_mul_right _ _)
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpeq : ((K / p : ℕ) : ℝ) = (K : ℝ) / (p : ℝ) := by
      have hmul : ((K / p : ℕ) : ℝ) * (p : ℝ) = (K : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
      rw [eq_div_iff hpR]; linarith
    have hkd : ((k : ℤ) - (D : ℤ)) = (p : ℤ) := by omega
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hpeq]
    rw [hkd, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_zpow, Rat.cast_zpow,
        Rat.cast_intCast, Rat.cast_intCast, zpow_natCast, zpow_natCast]
    push_cast; field_simp [hpR]

private theorem sRhinNum2List_eq {cs : List ℤ} {a b c D : ℕ}
    (hpoly : sListToPoly cs = rhinPoly a b c) (hlen : cs.length = a + b + c + 1)
    (hDM : D ≤ a + b + c - D) (hM29 : a + b + c - D ≤ 29) :
    (sRhinNum2List cs D : ℝ) = ((sBaseLcm29 * 12 ^ D : ℕ) : ℝ) * (rhinP2 a b c D : ℝ) := by
  set K := sBaseLcm29 * 12 ^ D
  have hcoeff : ∀ k, cs.getD k 0 = (rhinPoly a b c).coeff k := fun k => by
    rw [← sListToPoly_coeff, hpoly]
  unfold sRhinNum2List
  rw [sListSumIdx_eq_finset, hlen]
  unfold rhinP2
  simp only [zero_add]
  rw [Int.cast_sum, Rat.cast_sum, Finset.mul_sum]
  have hDmem : D ∈ Finset.range (a + b + c + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hDmem]
  simp only [↓reduceIte, Int.cast_zero, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_erase, Finset.mem_range] at hk
  rcases hk with ⟨hkD, hklt⟩
  simp only [hkD, ↓reduceIte, hcoeff]
  by_cases hlt : k < D
  · simp only [hlt, ↓reduceIte]
    set r := D - k
    have hr1 : 1 ≤ r := by omega
    have hr29 : r ≤ 29 := by omega
    have hdvd : r * 12 ^ r ∣ K := mul_dvd_mul (dvd_sBaseLcm29 hr1 hr29) (pow_dvd_pow 12 (by omega : r ≤ D))
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h12eq : ((K / (r * 12 ^ r) : ℕ) : ℝ) = (K : ℝ) / ((r : ℝ) * (3 : ℝ) ^ r * (4 : ℝ) ^ r) := by
      have hmul : ((K / (r * 12 ^ r) : ℕ) : ℝ) * ((r : ℝ) * (12 : ℝ) ^ r) = (K : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have h12pow : (12 : ℝ) ^ r = (3 : ℝ) ^ r * (4 : ℝ) ^ r := by rw [← mul_pow]; norm_num
      rw [eq_div_iff (by positivity : (r : ℝ) * (3 : ℝ) ^ r * (4 : ℝ) ^ r ≠ 0)]
      rw [h12pow] at hmul; linarith
    have hkd : ((k : ℤ) - (D : ℤ)) = -(r : ℤ) := by omega
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, h12eq]
    rw [hkd, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_zpow, Rat.cast_zpow,
        Rat.cast_intCast, Rat.cast_intCast, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    push_cast; field_simp [hrR]; ring
  · simp only [hlt, ↓reduceIte]
    set p := k - D
    have hp1 : 1 ≤ p := by omega
    have hp29 : p ≤ 29 := by omega
    have hdvd : p ∣ K := dvd_trans (dvd_sBaseLcm29 hp1 hp29) (dvd_mul_right _ _)
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpeq : ((K / p : ℕ) : ℝ) = (K : ℝ) / (p : ℝ) := by
      have hmul : ((K / p : ℕ) : ℝ) * (p : ℝ) = (K : ℝ) := by exact_mod_cast Nat.div_mul_cancel hdvd
      rw [eq_div_iff hpR]; linarith
    have hkd : ((k : ℤ) - (D : ℤ)) = (p : ℤ) := by omega
    rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, hpeq]
    rw [hkd, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_zpow, Rat.cast_zpow,
        Rat.cast_intCast, Rat.cast_intCast, zpow_natCast, zpow_natCast]
    push_cast; field_simp [hpR]

private theorem sInt_natAbs_cast_eq_abs (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private def sCheckBaseInt1List (cs : List ℤ) (D num e10 : ℕ) : Bool :=
  let K_nat := Nat.mul sBaseLcm29 (Nat.pow 12 D)
  let K : ℤ := Int.ofNat K_nat
  let q : ℤ := cs.getD D 0
  let n1 : ℤ := sRhinNum1List cs D
  let s50 : ℤ := Int.ofNat (Nat.pow 10 50)
  let d32Lo : ℤ := Int.sub (Int.ofNat log3NumLo) (Int.ofNat log2NumHi)
  let b1 := Nat.add (Int.add (Int.mul (Int.mul K q) d32Lo) (Int.mul s50 n1)).natAbs
    (Nat.mul 2 (Nat.mul K_nat q.natAbs))
  let rhs : ℕ := Nat.mul (Nat.mul num K_nat) (Nat.pow 10 50)
  Nat.ble (Nat.mul b1 (Nat.pow 10 e10)) rhs

private def sCheckBaseInt2List (cs : List ℤ) (D num e10 : ℕ) : Bool :=
  let K_nat := Nat.mul sBaseLcm29 (Nat.pow 12 D)
  let K : ℤ := Int.ofNat K_nat
  let q : ℤ := cs.getD D 0
  let n2 : ℤ := sRhinNum2List cs D
  let s50 : ℤ := Int.ofNat (Nat.pow 10 50)
  let d43Lo : ℤ := Int.sub (Int.mul 2 (Int.ofNat log2NumLo)) (Int.ofNat log3NumHi)
  let b2 := Nat.add (Int.add (Int.mul (Int.mul K q) d43Lo) (Int.mul s50 n2)).natAbs
    (Nat.mul 3 (Nat.mul K_nat q.natAbs))
  let rhs : ℕ := Nat.mul (Nat.mul num K_nat) (Nat.pow 10 50)
  Nat.ble (Nat.mul b2 (Nat.pow 10 e10)) rhs

private theorem sBaseIntBoundList_sound {cs : List ℤ} {a b c D num e10 : ℕ}
    (hpoly : sListToPoly cs = rhinPoly a b c) (hlen : cs.length = a + b + c + 1)
    (hDM : D ≤ a + b + c - D) (hM29 : a + b + c - D ≤ 29)
    (hchk1 : sCheckBaseInt1List cs D num e10 = true)
    (hchk2 : sCheckBaseInt2List cs D num e10 = true) :
    |rhinInt1 a b c D| ≤ (num : ℝ) / (10 : ℝ) ^ e10 ∧
    |rhinInt2 a b c D| ≤ (num : ℝ) / (10 : ℝ) ^ e10 := by
  unfold sCheckBaseInt1List at hchk1
  unfold sCheckBaseInt2List at hchk2
  have hb1 := Nat.le_of_ble_eq_true hchk1
  have hb2 := Nat.le_of_ble_eq_true hchk2
  set K_nat := sBaseLcm29 * 12 ^ D
  have hK_pos : (0 : ℝ) < (K_nat : ℝ) := by
    have : 0 < K_nat := Nat.mul_pos sBaseLcm29_pos (by positivity)
    exact_mod_cast this
  have h50_pos : (0 : ℝ) < (10 : ℝ) ^ 50 := by positivity
  have hE_pos : (0 : ℝ) < (10 : ℝ) ^ e10 := by positivity
  set q := rhinQ a b c D
  have hq_eq : cs.getD D 0 = q := by rw [← sListToPoly_coeff, hpoly]; rfl
  have hd32_lo : ((log3NumLo : ℝ) - (log2NumHi : ℝ)) < (10 : ℝ) ^ 50 * (Real.log 3 - Real.log 2) := by
    have h2 := log2_lt_hi; have h3 := log3_gt_lo
    have hsub : ((log3NumLo : ℝ) - (log2NumHi : ℝ)) / (10 : ℝ) ^ 50 < Real.log 3 - Real.log 2 := by
      rw [sub_div]; linarith
    linarith [(div_lt_iff₀ h50_pos).mp hsub]
  have hd32_hi : (10 : ℝ) ^ 50 * (Real.log 3 - Real.log 2) < ((log3NumHi : ℝ) - (log2NumLo : ℝ)) := by
    have h2 := log2_gt_lo; have h3 := log3_lt_hi
    have hsub : Real.log 3 - Real.log 2 < ((log3NumHi : ℝ) - (log2NumLo : ℝ)) / (10 : ℝ) ^ 50 := by
      rw [sub_div]; linarith
    linarith [(lt_div_iff₀ h50_pos).mp hsub]
  have hd32_w : ((log3NumHi : ℝ) - (log2NumLo : ℝ)) = ((log3NumLo : ℝ) - (log2NumHi : ℝ)) + 2 := by
    have hw : (log3NumHi : ℤ) - (log2NumLo : ℤ) = ((log3NumLo : ℤ) - (log2NumHi : ℤ)) + 2 := rfl
    exact_mod_cast hw
  have hd43_lo : (2 * (log2NumLo : ℝ) - (log3NumHi : ℝ)) < (10 : ℝ) ^ 50 * (2 * Real.log 2 - Real.log 3) := by
    have h2 := log2_gt_lo; have h3 := log3_lt_hi
    have hsub : (2 * (log2NumLo : ℝ) - (log3NumHi : ℝ)) / (10 : ℝ) ^ 50 < 2 * Real.log 2 - Real.log 3 := by
      rw [sub_div, mul_div_assoc]; linarith
    linarith [(div_lt_iff₀ h50_pos).mp hsub]
  have hd43_hi : (10 : ℝ) ^ 50 * (2 * Real.log 2 - Real.log 3) < (2 * (log2NumHi : ℝ) - (log3NumLo : ℝ)) := by
    have h2 := log2_lt_hi; have h3 := log3_gt_lo
    have hsub : 2 * Real.log 2 - Real.log 3 < (2 * (log2NumHi : ℝ) - (log3NumLo : ℝ)) / (10 : ℝ) ^ 50 := by
      rw [sub_div, mul_div_assoc]; linarith
    linarith [(lt_div_iff₀ h50_pos).mp hsub]
  have hd43_w : (2 * (log2NumHi : ℝ) - (log3NumLo : ℝ)) = (2 * (log2NumLo : ℝ) - (log3NumHi : ℝ)) + 3 := by
    have hw : 2 * (log2NumHi : ℤ) - (log3NumLo : ℤ) = (2 * (log2NumLo : ℤ) - (log3NumHi : ℤ)) + 3 := rfl
    exact_mod_cast hw
  constructor
  · set zLo : ℤ := (K_nat : ℤ) * q * ((log3NumLo : ℤ) - (log2NumHi : ℤ)) + ((10 ^ 50 : ℕ) : ℤ) * sRhinNum1List cs D
    set δ : ℝ := (10 : ℝ) ^ 50 * (Real.log 3 - Real.log 2) - ((log3NumLo : ℝ) - (log2NumHi : ℝ))
    have hδ_abs : |δ| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have hval : (10 : ℝ) ^ 50 * (K_nat : ℝ) * rhinInt1 a b c D =
        (zLo : ℝ) + (K_nat : ℝ) * (q : ℝ) * δ := by
      dsimp only [zLo, δ]; push_cast
      rw [rhinInt1_eq, sRhinNum1List_eq hpoly hlen hDM hM29]
      dsimp only [K_nat, q]; push_cast; ring
    have hbound_R : |(10 : ℝ) ^ 50 * (K_nat : ℝ) * rhinInt1 a b c D| ≤
        ((zLo.natAbs + 2 * (K_nat * q.natAbs) : ℕ) : ℝ) := by
      rw [hval]
      calc |(zLo : ℝ) + (K_nat : ℝ) * (q : ℝ) * δ|
          ≤ |(zLo : ℝ)| + |(K_nat : ℝ) * (q : ℝ) * δ| := abs_add_le _ _
        _ = |(zLo : ℝ)| + (K_nat : ℝ) * |(q : ℝ)| * |δ| := by rw [abs_mul, abs_mul, abs_of_pos hK_pos]
        _ ≤ |(zLo : ℝ)| + (K_nat : ℝ) * |(q : ℝ)| * 2 := by
            have hnn : 0 ≤ (K_nat : ℝ) * |(q : ℝ)| := mul_nonneg (le_of_lt hK_pos) (abs_nonneg _)
            linarith [mul_le_mul_of_nonneg_left hδ_abs hnn]
        _ = ((zLo.natAbs + 2 * (K_nat * q.natAbs) : ℕ) : ℝ) := by
            push_cast [sInt_natAbs_cast_eq_abs]; ring
    rw [abs_mul, abs_mul, abs_of_pos h50_pos, abs_of_pos hK_pos] at hbound_R
    rw [le_div_iff₀ hE_pos]
    have hb1R : ((zLo.natAbs + 2 * (K_nat * q.natAbs) : ℕ) : ℝ) * (10 : ℝ) ^ e10 ≤
        (num : ℝ) * (K_nat : ℝ) * (10 : ℝ) ^ 50 := by
      have hb1' : (zLo.natAbs + 2 * (K_nat * q.natAbs)) * 10 ^ e10 ≤ num * K_nat * 10 ^ 50 := by
        rw [hq_eq] at hb1; exact hb1
      exact_mod_cast hb1'
    have hmul := mul_le_mul_of_nonneg_right hbound_R (le_of_lt hE_pos)
    have hfin : ((10 : ℝ) ^ 50 * (K_nat : ℝ)) * (|rhinInt1 a b c D| * (10 : ℝ) ^ e10) ≤
        ((10 : ℝ) ^ 50 * (K_nat : ℝ)) * (num : ℝ) := by linarith
    exact le_of_mul_le_mul_left hfin (mul_pos h50_pos hK_pos)
  · set zLo : ℤ := (K_nat : ℤ) * q * (2 * (log2NumLo : ℤ) - (log3NumHi : ℤ)) + ((10 ^ 50 : ℕ) : ℤ) * sRhinNum2List cs D
    set δ : ℝ := (10 : ℝ) ^ 50 * (2 * Real.log 2 - Real.log 3) - (2 * (log2NumLo : ℝ) - (log3NumHi : ℝ))
    have hδ_abs : |δ| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    have hval : (10 : ℝ) ^ 50 * (K_nat : ℝ) * rhinInt2 a b c D =
        (zLo : ℝ) + (K_nat : ℝ) * (q : ℝ) * δ := by
      dsimp only [zLo, δ]; push_cast
      rw [rhinInt2_eq, sRhinNum2List_eq hpoly hlen hDM hM29]
      dsimp only [K_nat, q]; push_cast; ring
    have hbound_R : |(10 : ℝ) ^ 50 * (K_nat : ℝ) * rhinInt2 a b c D| ≤
        ((zLo.natAbs + 3 * (K_nat * q.natAbs) : ℕ) : ℝ) := by
      rw [hval]
      calc |(zLo : ℝ) + (K_nat : ℝ) * (q : ℝ) * δ|
          ≤ |(zLo : ℝ)| + |(K_nat : ℝ) * (q : ℝ) * δ| := abs_add_le _ _
        _ = |(zLo : ℝ)| + (K_nat : ℝ) * |(q : ℝ)| * |δ| := by rw [abs_mul, abs_mul, abs_of_pos hK_pos]
        _ ≤ |(zLo : ℝ)| + (K_nat : ℝ) * |(q : ℝ)| * 3 := by
            have hnn : 0 ≤ (K_nat : ℝ) * |(q : ℝ)| := mul_nonneg (le_of_lt hK_pos) (abs_nonneg _)
            linarith [mul_le_mul_of_nonneg_left hδ_abs hnn]
        _ = ((zLo.natAbs + 3 * (K_nat * q.natAbs) : ℕ) : ℝ) := by
            push_cast [sInt_natAbs_cast_eq_abs]; ring
    rw [abs_mul, abs_mul, abs_of_pos h50_pos, abs_of_pos hK_pos] at hbound_R
    rw [le_div_iff₀ hE_pos]
    have hb2R : ((zLo.natAbs + 3 * (K_nat * q.natAbs) : ℕ) : ℝ) * (10 : ℝ) ^ e10 ≤
        (num : ℝ) * (K_nat : ℝ) * (10 : ℝ) ^ 50 := by
      have hb2' : (zLo.natAbs + 3 * (K_nat * q.natAbs)) * 10 ^ e10 ≤ num * K_nat * 10 ^ 50 := by
        rw [hq_eq] at hb2; exact hb2
      exact_mod_cast hb2'
    have hmul := mul_le_mul_of_nonneg_right hbound_R (le_of_lt hE_pos)
    have hfin : ((10 : ℝ) ^ 50 * (K_nat : ℝ)) * (|rhinInt2 a b c D| * (10 : ℝ) ^ e10) ≤
        ((10 : ℝ) ^ 50 * (K_nat : ℝ)) * (num : ℝ) := by linarith
    exact le_of_mul_le_mul_left hfin (mul_pos h50_pos hK_pos)

private def sOdd7Tuple : Fin 7 → ℕ × ℕ × ℕ × ℕ
  | ⟨0, _⟩ => (6, 7, 4, 7)
  | ⟨1, _⟩ => (8, 9, 5, 9)
  | ⟨2, _⟩ => (10, 11, 6, 11)
  | ⟨3, _⟩ => (10, 13, 8, 13)
  | ⟨4, _⟩ => (12, 15, 9, 15)
  | ⟨5, _⟩ => (14, 17, 10, 17)
  | ⟨6, _⟩ => (16, 19, 11, 19)

private def sOdd7IntBoundSpec : Fin 7 → Fin 3 → ℕ × ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => (2172, 10)
  | ⟨0, _⟩, ⟨1, _⟩ => (5626, 10)
  | ⟨0, _⟩, ⟨2, _⟩ => (2052, 9)
  | ⟨1, _⟩, ⟨0, _⟩ => (4204, 12)
  | ⟨1, _⟩, ⟨1, _⟩ => (1537, 11)
  | ⟨1, _⟩, ⟨2, _⟩ => (5616, 11)
  | ⟨2, _⟩, ⟨0, _⟩ => (1177, 13)
  | ⟨2, _⟩, ⟨1, _⟩ => (4304, 13)
  | ⟨2, _⟩, ⟨2, _⟩ => (1579, 12)
  | ⟨3, _⟩, ⟨0, _⟩ => (8167, 15)
  | ⟨3, _⟩, ⟨1, _⟩ => (1917, 14)
  | ⟨3, _⟩, ⟨2, _⟩ => (4500, 14)
  | ⟨4, _⟩, ⟨0, _⟩ => (1168, 16)
  | ⟨4, _⟩, ⟨1, _⟩ => (2745, 16)
  | ⟨4, _⟩, ⟨2, _⟩ => (6468, 16)
  | ⟨5, _⟩, ⟨0, _⟩ => (1698, 18)
  | ⟨5, _⟩, ⟨1, _⟩ => (4006, 18)
  | ⟨5, _⟩, ⟨2, _⟩ => (9466, 18)
  | ⟨6, _⟩, ⟨0, _⟩ => (2506, 20)
  | ⟨6, _⟩, ⟨1, _⟩ => (5927, 20)
  | ⟨6, _⟩, ⟨2, _⟩ => (1406, 19)

private def sCoeffsStepA : List ℤ := [-144, 276, -208, 77, -14, 1]
private def sCoeffsStepB : List ℤ := [144, -168, 73, -14, 1]
private def sCoeffsP2_6 : List ℤ := [64, -192, 240, -160, 60, -12, 1]
private def sCoeffsP3_7 : List ℤ := [-2187, 5103, -5103, 2835, -945, 189, -21, 1]
private def sCoeffsP4_4 : List ℤ := [256, -256, 96, -16, 1]
private def sCoeffsS0_23 : List ℤ :=
  [-139968, 746496, -1831248, 2735856, -2777220, 2022840, -1087635, 437095,
   -131295, 29115, -4633, 501, -33, 1]
private def sCoeffsS0 : List ℤ :=
  [-35831808, 226934784, -673339392, 1243081728, -1599231168, 1521504000,
   -1108499664, 631694896, -285063460, 102451080, -29324963, 6647159,
   -1178607, 160043, -16073, 1125, -49, 1]
private def sCoeffsS1 : List ℤ :=
  [5159780352, -42568187904, 167047888896, -414806925312, 731410062336,
   -974105429760, 1017570117888, -854600087808, 586752985728, -333077770144,
   157473498720, -62262819952, 20615244092, -5708351527, 1316468441,
   -251025020, 39131708, -4904498, 482158, -35804, 1888, -63, 1]
private def sCoeffsS2 : List ℤ :=
  [-743008370688, 7553918435328, -36876950175744, 115088900751360,
   -257905708646400, 441884001411072, -601837860436992, 668818614214656,
   -617677304590080, 480385626382080, -317674563248256, 179870659158016,
   -87623751378848, 36837777708480, -13384991136620, 4203356783344,
   -1139162612019, 265620038707, -53030303705, 9002327205, -1286957918,
   152898238, -14821854, 1142170, -67295, 2847, -77, 1]
private def sCoeffsS3 : List ℤ :=
  [-106993205379072, 1212589660962816, -6633578733502464, 23329967500689408,
   -59271872600604672, 115884776231534592, -181376402431868928, 233401941925134336,
   -251685504589335552, 230636690255351808, -181505664034456320, 123655153148828928,
   -73369410128162688, 38083817852060416, -17348583020814304, 6949722838934624,
   -2450660348003356, 760701303198272, -207651387017119, 49747322317181,
   -10426768235014, 1903440453038, -300832063549, 40835853383, -4711103632,
   455498132, -36214153, 2305211, -112942, 3998, -91, 1]
private def sCoeffsS4 : List ℤ :=
  [15407021574586368, -204143035863269376, 1312164670768939008, -5450840176840409088,
   16448872370015305728, -38426946666189815808, 72321439880501526528, -112670987478564077568,
   148164204291767451648, -166872128310951211008, 162770231024533647360, -138703124342817073152,
   103963219602537047040, -68910834119843416320, 40563329768021341440, -21272525503766488576,
   9962804731539573312, -4173849346867589136, 1565685350539312976, -526046817857796936,
   158256172142193276, -42588961893172311, 10235801714933331, -2191800680212311,
   416809156166211, -70098717307923, 10370291931135, -1340359658643, 150049706103,
   -14387798853, 1164606009, -78040485, 4213449, -176129, 5349, -105, 1]
private def sCoeffsS5 : List ℤ :=
  [-2218611106740436992, 33648935118896627712, -248499850976503529472, 1190726526718049255424,
   -4161934473673612197888, 11311053940011231608832, -24879779217667132489728,
   45522331610136843386880, -70670307403896186470400, 94481649253341409443840,
   -110040368314885654560768, 112665595351861289484288, -102145097721992397262848,
   82484940376397803401216, -59610655318050898762752, 38701958066663020480512,
   -22643355938135967211776, 11967545006055272859904, -5724486409035508735808,
   2481555213818131006976, -975778554883529763504, 348183719717496840016,
   -112744841964510493780, 33115270700549365160, -8814987556555435815, 2123686454574847953,
   -462195710776228968, 90651061826589768, -15973297244389716, 2518984048091532,
   -353839572677472, 44014485771816, -4813300016154, 458574248118, -37627179576,
   2619734648, -151732420, 7113244, -259308, 6896, -119, 1]
private def sCoeffsS6 : List ℤ :=
  [319479999370622926848, -5457783322581475000320, 45532555743633988386816,
   -247220390276863579127808, 982269083145943891574784, -3044764591880850628411392,
   7665420054717358078427136, -16112121661156067521855488, 28846090830372596638285824,
   -44657267000259173906644992, 60487019668244058076348416, -72350976522131068806955008,
   77002988626348809233301504, -73370843975855204866916352, 62906255883614601654829056,
   -48735021655506624411746304, 34235437360087545586827264, -21869854720144875351834624,
   12734271385666812710418432, -6771528036430910691744256, 3293324430663240832576000,
   -1466591260779988969048064, 598486009497241312455936, -223909597192844482212928,
   76812701450548594625024, -24158427182978139888240, 6962698406740910526196,
   -1837459225255806659759, 443505509203375279367, -97762452252680351661,
   19643196488661345369, -3589200954179656284, 594678739343355324, -89034239550561732,
   11995004679705516, -1446812261687586, 155282252686194, -14718439578998,
   1220635269134, -87538977772, 5347564812, -272751908, 11299576, -365223, 8639, -133, 1]

private theorem sCoeffsStepA_toPoly :
    sListToPoly sCoeffsStepA = (X - C (2 : ℤ)) ^ 2 * (X - C 3) ^ 2 * (X - C 4) := by
  simp only [sCoeffsStepA, sListToPoly, map_neg, map_one, map_ofNat, mul_zero, add_zero]; ring

private theorem sCoeffsStepB_toPoly :
    sListToPoly sCoeffsStepB = (X - C (3 : ℤ)) ^ 2 * (X - C 4) ^ 2 := by
  simp only [sCoeffsStepB, sListToPoly, map_neg, map_one, map_ofNat, mul_zero, add_zero]; ring

private theorem sCoeffsP2_6_toPoly : sListToPoly sCoeffsP2_6 = (X - C (2 : ℤ)) ^ 6 := by
  simp only [sCoeffsP2_6, sListToPoly, map_neg, map_one, map_ofNat, mul_zero, add_zero]; ring

private theorem sCoeffsP3_7_toPoly : sListToPoly sCoeffsP3_7 = (X - C (3 : ℤ)) ^ 7 := by
  simp only [sCoeffsP3_7, sListToPoly, map_neg, map_one, map_ofNat, mul_zero, add_zero]; ring

private theorem sCoeffsP4_4_toPoly : sListToPoly sCoeffsP4_4 = (X - C (4 : ℤ)) ^ 4 := by
  simp only [sCoeffsP4_4, sListToPoly, map_neg, map_one, map_ofNat, mul_zero, add_zero]; ring

private theorem sCoeffsS0_toPoly : sListToPoly sCoeffsS0 = rhinPoly 6 7 4 := by
  have h23 : sListMulPoly sCoeffsP2_6 sCoeffsP3_7 = sCoeffsS0_23 := rfl
  have h0 : sListMulPoly sCoeffsP4_4 sCoeffsS0_23 = sCoeffsS0 := rfl
  rw [← h0, sListMulPoly_toPoly, ← h23, sListMulPoly_toPoly,
      sCoeffsP2_6_toPoly, sCoeffsP3_7_toPoly, sCoeffsP4_4_toPoly]
  unfold rhinPoly; ring

private theorem sCoeffsS1_toPoly : sListToPoly sCoeffsS1 = rhinPoly 8 9 5 := by
  have h : sListMulPoly sCoeffsStepA sCoeffsS0 = sCoeffsS1 := rfl
  rw [← h, sListMulPoly_toPoly, sCoeffsStepA_toPoly, sCoeffsS0_toPoly]; unfold rhinPoly; ring

private theorem sCoeffsS2_toPoly : sListToPoly sCoeffsS2 = rhinPoly 10 11 6 := by
  have h : sListMulPoly sCoeffsStepA sCoeffsS1 = sCoeffsS2 := rfl
  rw [← h, sListMulPoly_toPoly, sCoeffsStepA_toPoly, sCoeffsS1_toPoly]; unfold rhinPoly; ring

private theorem sCoeffsS3_toPoly : sListToPoly sCoeffsS3 = rhinPoly 10 13 8 := by
  have h : sListMulPoly sCoeffsStepB sCoeffsS2 = sCoeffsS3 := rfl
  rw [← h, sListMulPoly_toPoly, sCoeffsStepB_toPoly, sCoeffsS2_toPoly]; unfold rhinPoly; ring

private theorem sCoeffsS4_toPoly : sListToPoly sCoeffsS4 = rhinPoly 12 15 9 := by
  have h : sListMulPoly sCoeffsStepA sCoeffsS3 = sCoeffsS4 := rfl
  rw [← h, sListMulPoly_toPoly, sCoeffsStepA_toPoly, sCoeffsS3_toPoly]; unfold rhinPoly; ring

private theorem sCoeffsS5_toPoly : sListToPoly sCoeffsS5 = rhinPoly 14 17 10 := by
  have h : sListMulPoly sCoeffsStepA sCoeffsS4 = sCoeffsS5 := rfl
  rw [← h, sListMulPoly_toPoly, sCoeffsStepA_toPoly, sCoeffsS4_toPoly]; unfold rhinPoly; ring

private theorem sCoeffsS6_toPoly : sListToPoly sCoeffsS6 = rhinPoly 16 19 11 := by
  have h : sListMulPoly sCoeffsStepA sCoeffsS5 = sCoeffsS6 := rfl
  rw [← h, sListMulPoly_toPoly, sCoeffsStepA_toPoly, sCoeffsS5_toPoly]; unfold rhinPoly; ring

private theorem sChk1_s0_j0 : sCheckBaseInt1List sCoeffsS0 7 2172 10 = true := rfl
private theorem sChk2_s0_j0 : sCheckBaseInt2List sCoeffsS0 7 2172 10 = true := rfl
private theorem sChk1_s0_j1 : sCheckBaseInt1List sCoeffsS0 6 5626 10 = true := rfl
private theorem sChk2_s0_j1 : sCheckBaseInt2List sCoeffsS0 6 5626 10 = true := rfl
private theorem sChk1_s0_j2 : sCheckBaseInt1List sCoeffsS0 5 2052 9 = true := rfl
private theorem sChk2_s0_j2 : sCheckBaseInt2List sCoeffsS0 5 2052 9 = true := rfl
private theorem sChk1_s1_j0 : sCheckBaseInt1List sCoeffsS1 9 4204 12 = true := rfl
private theorem sChk2_s1_j0 : sCheckBaseInt2List sCoeffsS1 9 4204 12 = true := rfl
private theorem sChk1_s1_j1 : sCheckBaseInt1List sCoeffsS1 8 1537 11 = true := rfl
private theorem sChk2_s1_j1 : sCheckBaseInt2List sCoeffsS1 8 1537 11 = true := rfl
private theorem sChk1_s1_j2 : sCheckBaseInt1List sCoeffsS1 7 5616 11 = true := rfl
private theorem sChk2_s1_j2 : sCheckBaseInt2List sCoeffsS1 7 5616 11 = true := rfl
private theorem sChk1_s2_j0 : sCheckBaseInt1List sCoeffsS2 11 1177 13 = true := rfl
private theorem sChk2_s2_j0 : sCheckBaseInt2List sCoeffsS2 11 1177 13 = true := rfl
private theorem sChk1_s2_j1 : sCheckBaseInt1List sCoeffsS2 10 4304 13 = true := rfl
private theorem sChk2_s2_j1 : sCheckBaseInt2List sCoeffsS2 10 4304 13 = true := rfl
private theorem sChk1_s2_j2 : sCheckBaseInt1List sCoeffsS2 9 1579 12 = true := rfl
private theorem sChk2_s2_j2 : sCheckBaseInt2List sCoeffsS2 9 1579 12 = true := rfl
private theorem sChk1_s3_j0 : sCheckBaseInt1List sCoeffsS3 13 8167 15 = true := rfl
private theorem sChk2_s3_j0 : sCheckBaseInt2List sCoeffsS3 13 8167 15 = true := rfl
private theorem sChk1_s3_j1 : sCheckBaseInt1List sCoeffsS3 12 1917 14 = true := rfl
private theorem sChk2_s3_j1 : sCheckBaseInt2List sCoeffsS3 12 1917 14 = true := rfl
private theorem sChk1_s3_j2 : sCheckBaseInt1List sCoeffsS3 11 4500 14 = true := rfl
private theorem sChk2_s3_j2 : sCheckBaseInt2List sCoeffsS3 11 4500 14 = true := rfl
private theorem sChk1_s4_j0 : sCheckBaseInt1List sCoeffsS4 15 1168 16 = true := rfl
private theorem sChk2_s4_j0 : sCheckBaseInt2List sCoeffsS4 15 1168 16 = true := rfl
private theorem sChk1_s4_j1 : sCheckBaseInt1List sCoeffsS4 14 2745 16 = true := rfl
private theorem sChk2_s4_j1 : sCheckBaseInt2List sCoeffsS4 14 2745 16 = true := rfl
private theorem sChk1_s4_j2 : sCheckBaseInt1List sCoeffsS4 13 6468 16 = true := rfl
private theorem sChk2_s4_j2 : sCheckBaseInt2List sCoeffsS4 13 6468 16 = true := rfl
private theorem sChk1_s5_j0 : sCheckBaseInt1List sCoeffsS5 17 1698 18 = true := rfl
private theorem sChk2_s5_j0 : sCheckBaseInt2List sCoeffsS5 17 1698 18 = true := rfl
private theorem sChk1_s5_j1 : sCheckBaseInt1List sCoeffsS5 16 4006 18 = true := rfl
private theorem sChk2_s5_j1 : sCheckBaseInt2List sCoeffsS5 16 4006 18 = true := rfl
private theorem sChk1_s5_j2 : sCheckBaseInt1List sCoeffsS5 15 9466 18 = true := rfl
private theorem sChk2_s5_j2 : sCheckBaseInt2List sCoeffsS5 15 9466 18 = true := rfl
private theorem sChk1_s6_j0 : sCheckBaseInt1List sCoeffsS6 19 2506 20 = true := rfl
private theorem sChk2_s6_j0 : sCheckBaseInt2List sCoeffsS6 19 2506 20 = true := rfl
private theorem sChk1_s6_j1 : sCheckBaseInt1List sCoeffsS6 18 5927 20 = true := rfl
private theorem sChk2_s6_j1 : sCheckBaseInt2List sCoeffsS6 18 5927 20 = true := rfl
private theorem sChk1_s6_j2 : sCheckBaseInt1List sCoeffsS6 17 1406 19 = true := rfl
private theorem sChk2_s6_j2 : sCheckBaseInt2List sCoeffsS6 17 1406 19 = true := rfl

private theorem sOdd7_base_int_bound (s : Fin 7) (j : Fin 3) :
    let t := sOdd7Tuple s
    let bnd := sOdd7IntBoundSpec s j
    |rhinInt1 t.1 t.2.1 t.2.2.1 (t.2.2.2 - j.1)| ≤ (bnd.1 : ℝ) / (10 : ℝ) ^ bnd.2 ∧
    |rhinInt2 t.1 t.2.1 t.2.2.1 (t.2.2.2 - j.1)| ≤ (bnd.1 : ℝ) / (10 : ℝ) ^ bnd.2 := by
  fin_cases s <;> fin_cases j <;> dsimp only [sOdd7Tuple, sOdd7IntBoundSpec]
  · exact sBaseIntBoundList_sound sCoeffsS0_toPoly rfl (by omega) (by omega) sChk1_s0_j0 sChk2_s0_j0
  · exact sBaseIntBoundList_sound sCoeffsS0_toPoly rfl (by omega) (by omega) sChk1_s0_j1 sChk2_s0_j1
  · exact sBaseIntBoundList_sound sCoeffsS0_toPoly rfl (by omega) (by omega) sChk1_s0_j2 sChk2_s0_j2
  · exact sBaseIntBoundList_sound sCoeffsS1_toPoly rfl (by omega) (by omega) sChk1_s1_j0 sChk2_s1_j0
  · exact sBaseIntBoundList_sound sCoeffsS1_toPoly rfl (by omega) (by omega) sChk1_s1_j1 sChk2_s1_j1
  · exact sBaseIntBoundList_sound sCoeffsS1_toPoly rfl (by omega) (by omega) sChk1_s1_j2 sChk2_s1_j2
  · exact sBaseIntBoundList_sound sCoeffsS2_toPoly rfl (by omega) (by omega) sChk1_s2_j0 sChk2_s2_j0
  · exact sBaseIntBoundList_sound sCoeffsS2_toPoly rfl (by omega) (by omega) sChk1_s2_j1 sChk2_s2_j1
  · exact sBaseIntBoundList_sound sCoeffsS2_toPoly rfl (by omega) (by omega) sChk1_s2_j2 sChk2_s2_j2
  · exact sBaseIntBoundList_sound sCoeffsS3_toPoly rfl (by omega) (by omega) sChk1_s3_j0 sChk2_s3_j0
  · exact sBaseIntBoundList_sound sCoeffsS3_toPoly rfl (by omega) (by omega) sChk1_s3_j1 sChk2_s3_j1
  · exact sBaseIntBoundList_sound sCoeffsS3_toPoly rfl (by omega) (by omega) sChk1_s3_j2 sChk2_s3_j2
  · exact sBaseIntBoundList_sound sCoeffsS4_toPoly rfl (by omega) (by omega) sChk1_s4_j0 sChk2_s4_j0
  · exact sBaseIntBoundList_sound sCoeffsS4_toPoly rfl (by omega) (by omega) sChk1_s4_j1 sChk2_s4_j1
  · exact sBaseIntBoundList_sound sCoeffsS4_toPoly rfl (by omega) (by omega) sChk1_s4_j2 sChk2_s4_j2
  · exact sBaseIntBoundList_sound sCoeffsS5_toPoly rfl (by omega) (by omega) sChk1_s5_j0 sChk2_s5_j0
  · exact sBaseIntBoundList_sound sCoeffsS5_toPoly rfl (by omega) (by omega) sChk1_s5_j1 sChk2_s5_j1
  · exact sBaseIntBoundList_sound sCoeffsS5_toPoly rfl (by omega) (by omega) sChk1_s5_j2 sChk2_s5_j2
  · exact sBaseIntBoundList_sound sCoeffsS6_toPoly rfl (by omega) (by omega) sChk1_s6_j0 sChk2_s6_j0
  · exact sBaseIntBoundList_sound sCoeffsS6_toPoly rfl (by omega) (by omega) sChk1_s6_j1 sChk2_s6_j1
  · exact sBaseIntBoundList_sound sCoeffsS6_toPoly rfl (by omega) (by omega) sChk1_s6_j2 sChk2_s6_j2

private theorem sOdd7Tuple_props (s : Fin 7) (j : Fin 3) :
    let t := sOdd7Tuple s
    t.2.1 = t.2.2.2 ∧ 7 ≤ t.2.2.2 ∧ t.2.2.2 - j.1 ≤ t.1 + t.2.1 + t.2.2.1 ∧
      Odd t.2.1 ∧ 2 ≤ t.2.2.2 ∧ t.2.2.2 ≤ t.1 + t.2.2.1 ∧ 2 * t.2.2.2 ≤ t.1 + 2 * t.2.2.1 := by
  fin_cases s <;> fin_cases j <;> dsimp only [sOdd7Tuple] <;>
    refine ⟨rfl, by omega, by omega, by decide, by omega, by omega, by omega⟩

/-! ### Smooth-27720 (`α = 1046 / 1000`, `κ = 289 / 25`) Envelopes & Pure-Kernel `Nat.ble` Checks -/

private def sEBaseRat : ℚ := smoothExp10460Rat * rhinMRat
private def sQBaseRat : ℚ := smoothExp10460Rat * rhinQRat

/-- Key pure-rational exponent inequality: `sQBaseRat ^ 25 * sEBaseRat ^ 289 < 1` (`κ = 289 / 25 = 11.56`)! -/
private theorem sQBase_pow25_mul_sEBase_pow289_lt_one :
    sQBaseRat ^ 25 * sEBaseRat ^ 289 < 1 := by
  have hQ : sQBaseRat = (112804387616000 : ℚ) := by
    unfold sQBaseRat smoothExp10460Rat rhinQRat; norm_num
  have hE : sEBaseRat = (949704431 : ℚ) / (15625000000 : ℚ) := by
    unfold sEBaseRat smoothExp10460Rat rhinMRat; norm_num
  rw [hQ, hE, div_pow, mul_div_assoc', div_lt_one (by positivity)]
  have hnat : 112804387616000 ^ 25 * (949704431 ^ 200 * 949704431 ^ 89) + 1 ≤
      15625000000 ^ 200 * 15625000000 ^ 89 :=
    Nat.le_of_ble_eq_true rfl
  have hlt := Nat.lt_of_succ_le hnat
  have hQ : ((112804387616000 ^ 25 * (949704431 ^ 200 * 949704431 ^ 89) : ℕ) : ℚ) <
      ((15625000000 ^ 200 * 15625000000 ^ 89 : ℕ) : ℚ) := Nat.cast_lt.mpr hlt
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hQ
  rw [← pow_add (949704431 : ℚ) 200 89, ← pow_add (15625000000 : ℚ) 200 89] at hQ
  exact hQ

private theorem sEBaseRat_pos : (0 : ℚ) < sEBaseRat := by
  unfold sEBaseRat smoothExp10460Rat rhinMRat; norm_num

private theorem sEBaseRat_lt_one : sEBaseRat < (1 : ℚ) := by
  unfold sEBaseRat smoothExp10460Rat rhinMRat; norm_num

private theorem sQBaseRat_pos : (0 : ℚ) < sQBaseRat := by
  unfold sQBaseRat smoothExp10460Rat rhinQRat; norm_num

private def sE0HomRat : Fin 7 → ℚ
  | ⟨0, _⟩ => 5588 / 10 ^ 5
  | ⟨1, _⟩ => 3520 / 10 ^ 5
  | ⟨2, _⟩ => 2273 / 10 ^ 5
  | ⟨3, _⟩ => 8200 / 10 ^ 6
  | ⟨4, _⟩ => 2708 / 10 ^ 6
  | ⟨5, _⟩ => 9111 / 10 ^ 7
  | ⟨6, _⟩ => 3108 / 10 ^ 7

private def sQ0HomRat : Fin 7 → ℚ
  | ⟨0, _⟩ => 6208 * 10 ^ 11
  | ⟨1, _⟩ => 8555 * 10 ^ 15
  | ⟨2, _⟩ => 1180 * 10 ^ 20
  | ⟨3, _⟩ => 2190 * 10 ^ 23
  | ⟨4, _⟩ => 3018 * 10 ^ 27
  | ⟨5, _⟩ => 4159 * 10 ^ 31
  | ⟨6, _⟩ => 5732 * 10 ^ 35

private def sE03tRat : Fin 7 → ℚ
  | ⟨0, _⟩ => 5801 / 10 ^ 4
  | ⟨1, _⟩ => 3661 / 10 ^ 4
  | ⟨2, _⟩ => 2373 / 10 ^ 4
  | ⟨3, _⟩ => 5479 / 10 ^ 5
  | ⟨4, _⟩ => 1816 / 10 ^ 5
  | ⟨5, _⟩ => 6128 / 10 ^ 6
  | ⟨6, _⟩ => 2099 / 10 ^ 6

private def sQ03tRat : Fin 7 → ℚ
  | ⟨0, _⟩ => 3416 * 10 ^ 12
  | ⟨1, _⟩ => 4708 * 10 ^ 16
  | ⟨2, _⟩ => 6488 * 10 ^ 20
  | ⟨3, _⟩ => 1205 * 10 ^ 24
  | ⟨4, _⟩ => 1661 * 10 ^ 28
  | ⟨5, _⟩ => 2289 * 10 ^ 32
  | ⟨6, _⟩ => 3154 * 10 ^ 36

private theorem sE0HomRat_ge_raw (s : Fin 7) (j : Fin 2) :
    let t := sOdd7Tuple s
    let b := sOdd7IntBoundSpec s ⟨j.1, by omega⟩
    smoothExp1046Rat ^ (t.1 + t.2.2.1 + j.1) * ((b.1 : ℚ) / 10 ^ b.2) ≤ sE0HomRat s := by
  fin_cases s <;> fin_cases j <;>
    (simp only [sE0HomRat, sOdd7Tuple, sOdd7IntBoundSpec, smoothExp1046Rat]; norm_num)

private theorem sQ0HomRat_ge_raw (s : Fin 7) :
    let t := sOdd7Tuple s
    let ts : ℚ := 29 / 15
    smoothExp1046Rat ^ (t.1 + t.2.2.1 + 1) * ts *
      ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2) ≤ sQ0HomRat s := by
  fin_cases s <;> (simp only [sQ0HomRat, sOdd7Tuple, smoothExp1046Rat]; norm_num)

private theorem sE03tRat_ge_raw (s : Fin 7) (j : Fin 3) :
    let t := sOdd7Tuple s
    let b := sOdd7IntBoundSpec s j
    smoothExp1046Rat ^ (t.1 + t.2.2.1 + j.1) * ((b.1 : ℚ) / 10 ^ b.2) ≤ sE03tRat s := by
  fin_cases s <;> fin_cases j <;>
    (simp only [sE03tRat, sOdd7Tuple, sOdd7IntBoundSpec, smoothExp1046Rat]; norm_num)

private theorem sQ03tRat_ge_raw (s : Fin 7) :
    let t := sOdd7Tuple s
    let ts : ℚ := 29 / 15
    smoothExp1046Rat ^ (t.1 + t.2.2.1 + 2) * ts ^ 2 *
      ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2) ≤ sQ03tRat s := by
  fin_cases s <;> (simp only [sQ03tRat, sOdd7Tuple, smoothExp1046Rat]; norm_num)

private def sEpsHomRat (m : ℕ) : ℚ :=
  sE0HomRat ⟨m % 7, Nat.mod_lt m (by omega)⟩ * sEBaseRat ^ (2 * (m / 7))

private def sQHomRat (m : ℕ) : ℚ :=
  sQ0HomRat ⟨m % 7, Nat.mod_lt m (by omega)⟩ * sQBaseRat ^ (2 * (m / 7))

private def sEps3tRat (m : ℕ) : ℚ :=
  sE03tRat ⟨m % 7, Nat.mod_lt m (by omega)⟩ * sEBaseRat ^ (2 * (m / 7))

private def sQ3tRat (m : ℕ) : ℚ :=
  sQ03tRat ⟨m % 7, Nat.mod_lt m (by omega)⟩ * sQBaseRat ^ (2 * (m / 7))

private theorem sE0HomRat_pos (s : Fin 7) : (0 : ℚ) < sE0HomRat s := by
  fin_cases s <;> (unfold sE0HomRat; norm_num)

private theorem sQ0HomRat_pos (s : Fin 7) : (0 : ℚ) < sQ0HomRat s := by
  fin_cases s <;> (unfold sQ0HomRat; norm_num)

private theorem sE03tRat_pos (s : Fin 7) : (0 : ℚ) < sE03tRat s := by
  fin_cases s <;> (unfold sE03tRat; norm_num)

private theorem sQ03tRat_pos (s : Fin 7) : (0 : ℚ) < sQ03tRat s := by
  fin_cases s <;> (unfold sQ03tRat; norm_num)

/-- Pure-`ℕ` check of `(a * 10^ea)^25 * (b / 10^eb)^289 < (c * 10^t10)^25` (with exponents `≤ 200`). -/
private theorem pow25_pow289_lt_pow25 {a ea b eb c t10 : ℕ}
    (h : a ^ 25 * (b ^ 200 * b ^ 89) * (10 ^ ea) ^ 25 + 1 ≤
      c ^ 25 * (10 ^ 25) ^ t10 * ((10 ^ eb) ^ 200 * (10 ^ eb) ^ 89)) :
    ((a : ℚ) * (10 : ℚ) ^ ea) ^ 25 * ((b : ℚ) / (10 : ℚ) ^ eb) ^ 289 < ((c : ℚ) * (10 : ℚ) ^ t10) ^ 25 := by
  have hlt := Nat.lt_of_succ_le h
  have hQ : ((a ^ 25 * (b ^ 200 * b ^ 89) * (10 ^ ea) ^ 25 : ℕ) : ℚ) <
      ((c ^ 25 * (10 ^ 25) ^ t10 * ((10 ^ eb) ^ 200 * (10 ^ eb) ^ 89) : ℕ) : ℚ) := Nat.cast_lt.mpr hlt
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hQ
  rw [← pow_add (b : ℚ) 200 89, ← pow_add ((10 : ℚ) ^ eb) 200 89] at hQ
  rw [mul_pow, mul_pow, div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
  have hcomm : ((10 : ℚ) ^ t10) ^ 25 = ((10 : ℚ) ^ 25) ^ t10 := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [hcomm]
  rw [mul_right_comm ((a : ℚ) ^ 25)] at hQ
  exact hQ

private theorem pow_factor_split {c1 c2 A B C D : ℚ} {p q k : ℕ} :
    (c1 * (A * C ^ k)) ^ p * (c2 * (B * D ^ k)) ^ q =
    ((c1 * A) ^ p * (c2 * B) ^ q) * (C ^ p * D ^ q) ^ k := by
  simp only [mul_pow, ← pow_mul, mul_comm k p, mul_comm k q]; ring

private theorem sHom_step_wrap :
    (2 * (sQ0HomRat 0 * sQBaseRat ^ 2)) ^ 25 *
      (2 * sE0HomRat 6) ^ 289 < ((2 : ℚ) * (10 : ℚ) ^ 11) ^ 25 := by
  have hQ : 2 * (sQ0HomRat 0 * sQBaseRat ^ 2) =
      ((2 * 6208 * 112804387616000 ^ 2 : ℕ) : ℚ) * (10 : ℚ) ^ 11 := by
    unfold sQ0HomRat sQBaseRat smoothExp10460Rat rhinQRat; push_cast; norm_num
  have hE : 2 * sE0HomRat 6 = ((6216 : ℕ) : ℚ) / (10 : ℚ) ^ 7 := by
    unfold sE0HomRat; push_cast; norm_num
  rw [hQ, hE]
  exact pow25_pow289_lt_pow25 (a := 2 * 6208 * 112804387616000 ^ 2) (ea := 11)
    (b := 6216) (eb := 7) (c := 2) (t10 := 11) (Nat.le_of_ble_eq_true rfl)

private theorem sHom_step_direct (s : Fin 7) (hs : s.1 ≠ 0) :
    (2 * sQ0HomRat s) ^ 25 * (2 * sE0HomRat ⟨s.1 - 1, by omega⟩) ^ 289 < ((2 : ℚ) * (10 : ℚ) ^ 11) ^ 25 := by
  fin_cases s <;> dsimp only
  · exact absurd rfl hs
  · have hQ : 2 * sQ0HomRat ⟨1, by omega⟩ = ((17110 : ℕ) : ℚ) * 10 ^ 15 := by unfold sQ0HomRat; push_cast; norm_num
    have hE : 2 * sE0HomRat ⟨0, by omega⟩ = ((11176 : ℕ) : ℚ) / 10 ^ 5 := by unfold sE0HomRat; push_cast; norm_num
    rw [hQ, hE]; exact pow25_pow289_lt_pow25 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * sQ0HomRat ⟨2, by omega⟩ = ((2360 : ℕ) : ℚ) * 10 ^ 20 := by unfold sQ0HomRat; push_cast; norm_num
    have hE : 2 * sE0HomRat ⟨1, by omega⟩ = ((7040 : ℕ) : ℚ) / 10 ^ 5 := by unfold sE0HomRat; push_cast; norm_num
    rw [hQ, hE]; exact pow25_pow289_lt_pow25 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * sQ0HomRat ⟨3, by omega⟩ = ((4380 : ℕ) : ℚ) * 10 ^ 23 := by unfold sQ0HomRat; push_cast; norm_num
    have hE : 2 * sE0HomRat ⟨2, by omega⟩ = ((4546 : ℕ) : ℚ) / 10 ^ 5 := by unfold sE0HomRat; push_cast; norm_num
    rw [hQ, hE]; exact pow25_pow289_lt_pow25 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * sQ0HomRat ⟨4, by omega⟩ = ((6036 : ℕ) : ℚ) * 10 ^ 27 := by unfold sQ0HomRat; push_cast; norm_num
    have hE : 2 * sE0HomRat ⟨3, by omega⟩ = ((16400 : ℕ) : ℚ) / 10 ^ 6 := by unfold sE0HomRat; push_cast; norm_num
    rw [hQ, hE]; exact pow25_pow289_lt_pow25 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * sQ0HomRat ⟨5, by omega⟩ = ((8318 : ℕ) : ℚ) * 10 ^ 31 := by unfold sQ0HomRat; push_cast; norm_num
    have hE : 2 * sE0HomRat ⟨4, by omega⟩ = ((5416 : ℕ) : ℚ) / 10 ^ 6 := by unfold sE0HomRat; push_cast; norm_num
    rw [hQ, hE]; exact pow25_pow289_lt_pow25 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * sQ0HomRat ⟨6, by omega⟩ = ((11464 : ℕ) : ℚ) * 10 ^ 35 := by unfold sQ0HomRat; push_cast; norm_num
    have hE : 2 * sE0HomRat ⟨5, by omega⟩ = ((18222 : ℕ) : ℚ) / 10 ^ 7 := by unfold sE0HomRat; push_cast; norm_num
    rw [hQ, hE]; exact pow25_pow289_lt_pow25 (Nat.le_of_ble_eq_true rfl)

private theorem sInhom_step_wrap :
    (2 * (sQ03tRat 0 * sQBaseRat ^ 2)) ^ 25 *
      (10 * sE03tRat 6) ^ 289 < ((1 : ℚ) * (10 : ℚ) ^ 32) ^ 25 := by
  have hQ : 2 * (sQ03tRat 0 * sQBaseRat ^ 2) =
      ((2 * 3416 * 112804387616000 ^ 2 : ℕ) : ℚ) * (10 : ℚ) ^ 12 := by
    unfold sQ03tRat sQBaseRat smoothExp10460Rat rhinQRat; push_cast; norm_num
  have hE : 10 * sE03tRat 6 = ((20990 : ℕ) : ℚ) / (10 : ℚ) ^ 6 := by
    unfold sE03tRat; push_cast; norm_num
  rw [hQ, hE]
  exact pow25_pow289_lt_pow25 (a := 2 * 3416 * 112804387616000 ^ 2) (ea := 12)
    (b := 20990) (eb := 6) (c := 1) (t10 := 32) (Nat.le_of_ble_eq_true rfl)

private theorem sInhom_step_direct (s : Fin 7) (hs : s.1 ≠ 0) :
    (2 * sQ03tRat s) ^ 25 * (10 * sE03tRat ⟨s.1 - 1, by omega⟩) ^ 289 < ((1 : ℚ) * (10 : ℚ) ^ 32) ^ 25 := by
  fin_cases s <;> dsimp only
  · exact absurd rfl hs
  · have hQ : 2 * sQ03tRat ⟨1, by omega⟩ = ((9416 : ℕ) : ℚ) * 10 ^ 16 := by unfold sQ03tRat; push_cast; norm_num
    have hE : 10 * sE03tRat ⟨0, by omega⟩ = ((58010 : ℕ) : ℚ) / 10 ^ 4 := by unfold sE03tRat; push_cast; norm_num
    rw [hQ, hE]; exact pow25_pow289_lt_pow25 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * sQ03tRat ⟨2, by omega⟩ = ((12976 : ℕ) : ℚ) * 10 ^ 20 := by unfold sQ03tRat; push_cast; norm_num
    have hE : 10 * sE03tRat ⟨1, by omega⟩ = ((36610 : ℕ) : ℚ) / 10 ^ 4 := by unfold sE03tRat; push_cast; norm_num
    rw [hQ, hE]; exact pow25_pow289_lt_pow25 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * sQ03tRat ⟨3, by omega⟩ = ((2410 : ℕ) : ℚ) * 10 ^ 24 := by unfold sQ03tRat; push_cast; norm_num
    have hE : 10 * sE03tRat ⟨2, by omega⟩ = ((23730 : ℕ) : ℚ) / 10 ^ 4 := by unfold sE03tRat; push_cast; norm_num
    rw [hQ, hE]; exact pow25_pow289_lt_pow25 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * sQ03tRat ⟨4, by omega⟩ = ((3322 : ℕ) : ℚ) * 10 ^ 28 := by unfold sQ03tRat; push_cast; norm_num
    have hE : 10 * sE03tRat ⟨3, by omega⟩ = ((54790 : ℕ) : ℚ) / 10 ^ 5 := by unfold sE03tRat; push_cast; norm_num
    rw [hQ, hE]; exact pow25_pow289_lt_pow25 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * sQ03tRat ⟨5, by omega⟩ = ((4578 : ℕ) : ℚ) * 10 ^ 32 := by unfold sQ03tRat; push_cast; norm_num
    have hE : 10 * sE03tRat ⟨4, by omega⟩ = ((18160 : ℕ) : ℚ) / 10 ^ 5 := by unfold sE03tRat; push_cast; norm_num
    rw [hQ, hE]; exact pow25_pow289_lt_pow25 (Nat.le_of_ble_eq_true rfl)
  · have hQ : 2 * sQ03tRat ⟨6, by omega⟩ = ((6308 : ℕ) : ℚ) * 10 ^ 36 := by unfold sQ03tRat; push_cast; norm_num
    have hE : 10 * sE03tRat ⟨5, by omega⟩ = ((61280 : ℕ) : ℚ) / 10 ^ 6 := by unfold sE03tRat; push_cast; norm_num
    rw [hQ, hE]; exact pow25_pow289_lt_pow25 (Nat.le_of_ble_eq_true rfl)

private theorem sHom_envelope_bound {m : ℕ} (hm : 1 ≤ m) :
    (2 * (sQHomRat m : ℝ)) * (2 * (sEpsHomRat (m - 1) : ℝ)) ^ ((289 : ℝ) / 25) ≤ 2 * (10 : ℝ) ^ 11 := by
  set N := m / 7
  set s : Fin 7 := ⟨m % 7, Nat.mod_lt m (by omega)⟩
  have hQ_pos : (0 : ℝ) < (sQHomRat m : ℝ) := by
    unfold sQHomRat; exact_mod_cast mul_pos (sQ0HomRat_pos _) (pow_pos sQBaseRat_pos _)
  have hE_pos : (0 : ℝ) < (sEpsHomRat (m - 1) : ℝ) := by
    unfold sEpsHomRat; exact_mod_cast mul_pos (sE0HomRat_pos _) (pow_pos sEBaseRat_pos _)
  suffices h25 : ((2 * (sQHomRat m : ℝ)) * (2 * (sEpsHomRat (m - 1) : ℝ)) ^ ((289 : ℝ) / 25)) ^ 25 ≤
      (2 * (10 : ℝ) ^ 11) ^ 25 by
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 25 ≠ 0)]
  rw [mul_pow, ← Real.rpow_natCast (_ ^ ((289 : ℝ) / 25)) 25, ← Real.rpow_mul (by positivity),
      show ((289 : ℝ) / 25) * (25 : ℕ) = ((289 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  suffices hQrat : (2 * sQHomRat m) ^ 25 * (2 * sEpsHomRat (m - 1)) ^ 289 ≤ ((2 : ℚ) * (10 : ℚ) ^ 11) ^ 25 by
    exact_mod_cast hQrat
  have hbase_le : (sQBaseRat ^ 25 * sEBaseRat ^ 289) ≤ 1 := le_of_lt sQBase_pow25_mul_sEBase_pow289_lt_one
  have hbase_nn : (0 : ℚ) ≤ sQBaseRat ^ 25 * sEBaseRat ^ 289 :=
    mul_nonneg (pow_nonneg (le_of_lt sQBaseRat_pos) _) (pow_nonneg (le_of_lt sEBaseRat_pos) _)
  by_cases hs0 : s.1 = 0
  · have hN1 : 1 ≤ N := by dsimp only [N, s] at *; omega
    have hdiv : (m - 1) / 7 = N - 1 := by dsimp only [N, s] at *; omega
    have hmod : (m - 1) % 7 = 6 := by dsimp only [N, s] at *; omega
    have hs_eq : s = 0 := Fin.ext hs0
    have hQm : sQHomRat m = (sQ0HomRat 0 * sQBaseRat ^ 2) * sQBaseRat ^ (2 * (N - 1)) := by
      unfold sQHomRat
      have : 2 * (m / 7) = 2 + 2 * (N - 1) := by dsimp only [N]; omega
      rw [this, pow_add]; change sQ0HomRat s * _ = _; rw [hs_eq]; ring
    have hEm : sEpsHomRat (m - 1) = sE0HomRat 6 * sEBaseRat ^ (2 * (N - 1)) := by
      unfold sEpsHomRat; simp only [hdiv, hmod]; rfl
    have hstep := le_of_lt sHom_step_wrap
    rw [hQm, hEm]
    rw [pow_factor_split]
    have hpow1 : (sQBaseRat ^ 25 * sEBaseRat ^ 289) ^ (2 * (N - 1)) ≤ 1 := pow_le_one₀ hbase_nn hbase_le
    have hnn : (0 : ℚ) ≤ (2 * (sQ0HomRat 0 * sQBaseRat ^ 2)) ^ 25 * (2 * sE0HomRat 6) ^ 289 :=
      mul_nonneg (pow_nonneg (by nlinarith [sQ0HomRat_pos 0, sQBaseRat_pos]) _)
        (pow_nonneg (by nlinarith [sE0HomRat_pos 6]) _)
    exact le_trans (mul_le_of_le_one_right hnn hpow1) hstep
  · have hdiv : (m - 1) / 7 = N := by dsimp only [N, s] at *; omega
    have hmod : (m - 1) % 7 = s.1 - 1 := by dsimp only [N, s] at *; omega
    have hQm : sQHomRat m = sQ0HomRat s * sQBaseRat ^ (2 * N) := by unfold sQHomRat; rfl
    have hEm : sEpsHomRat (m - 1) = sE0HomRat ⟨s.1 - 1, by omega⟩ * sEBaseRat ^ (2 * N) := by
      unfold sEpsHomRat; simp only [hdiv, hmod]
    have hstep0 := le_of_lt (sHom_step_direct s hs0)
    rw [hQm, hEm]
    rw [pow_factor_split]
    have hpow1 : (sQBaseRat ^ 25 * sEBaseRat ^ 289) ^ (2 * N) ≤ 1 := pow_le_one₀ hbase_nn hbase_le
    have hnn : (0 : ℚ) ≤ (2 * sQ0HomRat s) ^ 25 * (2 * sE0HomRat ⟨s.1 - 1, by omega⟩) ^ 289 :=
      mul_nonneg (pow_nonneg (by linarith [sQ0HomRat_pos s]) _)
        (pow_nonneg (by linarith [sE0HomRat_pos ⟨s.1 - 1, by omega⟩]) _)
    exact le_trans (mul_le_of_le_one_right hnn hpow1) hstep0

private theorem sInhom_envelope_bound {m : ℕ} (hm : 1 ≤ m) :
    (2 * (sQ3tRat m : ℝ)) * (10 * (sEps3tRat (m - 1) : ℝ)) ^ ((289 : ℝ) / 25) ≤ (10 : ℝ) ^ 32 := by
  set N := m / 7
  set s : Fin 7 := ⟨m % 7, Nat.mod_lt m (by omega)⟩
  have hQ_pos : (0 : ℝ) < (sQ3tRat m : ℝ) := by
    unfold sQ3tRat; exact_mod_cast mul_pos (sQ03tRat_pos _) (pow_pos sQBaseRat_pos _)
  have hE_pos : (0 : ℝ) < (sEps3tRat (m - 1) : ℝ) := by
    unfold sEps3tRat; exact_mod_cast mul_pos (sE03tRat_pos _) (pow_pos sEBaseRat_pos _)
  suffices h25 : ((2 * (sQ3tRat m : ℝ)) * (10 * (sEps3tRat (m - 1) : ℝ)) ^ ((289 : ℝ) / 25)) ^ 25 ≤
      ((10 : ℝ) ^ 32) ^ 25 by
    by_contra hlt; push Not at hlt
    linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 25 ≠ 0)]
  rw [mul_pow, ← Real.rpow_natCast (_ ^ ((289 : ℝ) / 25)) 25, ← Real.rpow_mul (by positivity),
      show ((289 : ℝ) / 25) * (25 : ℕ) = ((289 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  suffices hQrat : (2 * sQ3tRat m) ^ 25 * (10 * sEps3tRat (m - 1)) ^ 289 ≤ ((1 : ℚ) * (10 : ℚ) ^ 32) ^ 25 by
    have hR : (((2 * sQ3tRat m) ^ 25 * (10 * sEps3tRat (m - 1)) ^ 289 : ℚ) : ℝ) ≤
        ((((1 : ℚ) * (10 : ℚ) ^ 32) ^ 25 : ℚ) : ℝ) := Rat.cast_le.mpr hQrat
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, one_mul] using hR
  have hbase_le : (sQBaseRat ^ 25 * sEBaseRat ^ 289) ≤ 1 := le_of_lt sQBase_pow25_mul_sEBase_pow289_lt_one
  have hbase_nn : (0 : ℚ) ≤ sQBaseRat ^ 25 * sEBaseRat ^ 289 :=
    mul_nonneg (pow_nonneg (le_of_lt sQBaseRat_pos) _) (pow_nonneg (le_of_lt sEBaseRat_pos) _)
  by_cases hs0 : s.1 = 0
  · have hN1 : 1 ≤ N := by dsimp only [N, s] at *; omega
    have hdiv : (m - 1) / 7 = N - 1 := by dsimp only [N, s] at *; omega
    have hmod : (m - 1) % 7 = 6 := by dsimp only [N, s] at *; omega
    have hs_eq : s = 0 := Fin.ext hs0
    have hQm : sQ3tRat m = (sQ03tRat 0 * sQBaseRat ^ 2) * sQBaseRat ^ (2 * (N - 1)) := by
      unfold sQ3tRat
      have : 2 * (m / 7) = 2 + 2 * (N - 1) := by dsimp only [N]; omega
      rw [this, pow_add]; change sQ03tRat s * _ = _; rw [hs_eq]; ring
    have hEm : sEps3tRat (m - 1) = sE03tRat 6 * sEBaseRat ^ (2 * (N - 1)) := by
      unfold sEps3tRat; simp only [hdiv, hmod]; rfl
    have hstep := le_of_lt sInhom_step_wrap
    rw [hQm, hEm]
    rw [pow_factor_split]
    have hpow1 : (sQBaseRat ^ 25 * sEBaseRat ^ 289) ^ (2 * (N - 1)) ≤ 1 := pow_le_one₀ hbase_nn hbase_le
    have hnn : (0 : ℚ) ≤ (2 * (sQ03tRat 0 * sQBaseRat ^ 2)) ^ 25 * (10 * sE03tRat 6) ^ 289 :=
      mul_nonneg (pow_nonneg (by nlinarith [sQ03tRat_pos 0, sQBaseRat_pos]) _)
        (pow_nonneg (by nlinarith [sE03tRat_pos 6]) _)
    exact le_trans (mul_le_of_le_one_right hnn hpow1) hstep
  · have hdiv : (m - 1) / 7 = N := by dsimp only [N, s] at *; omega
    have hmod : (m - 1) % 7 = s.1 - 1 := by dsimp only [N, s] at *; omega
    have hQm : sQ3tRat m = sQ03tRat s * sQBaseRat ^ (2 * N) := by unfold sQ3tRat; rfl
    have hEm : sEps3tRat (m - 1) = sE03tRat ⟨s.1 - 1, by omega⟩ * sEBaseRat ^ (2 * N) := by
      unfold sEps3tRat; simp only [hdiv, hmod]
    have hstep0 := le_of_lt (sInhom_step_direct s hs0)
    rw [hQm, hEm]
    rw [pow_factor_split]
    have hpow1 : (sQBaseRat ^ 25 * sEBaseRat ^ 289) ^ (2 * N) ≤ 1 := pow_le_one₀ hbase_nn hbase_le
    have hnn : (0 : ℚ) ≤ (2 * sQ03tRat s) ^ 25 * (10 * sE03tRat ⟨s.1 - 1, by omega⟩) ^ 289 :=
      mul_nonneg (pow_nonneg (by linarith [sQ03tRat_pos s]) _)
        (pow_nonneg (by linarith [sE03tRat_pos ⟨s.1 - 1, by omega⟩]) _)
    exact le_trans (mul_le_of_le_one_right hnn hpow1) hstep0

private theorem sStep_envelope_bounds
    (hSmoothLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * N))
    (m : ℕ) (j : Fin 3) :
    let N := m / 7
    let s : Fin 7 := ⟨m % 7, Nat.mod_lt m (by omega)⟩
    let t := sOdd7Tuple s
    let a := 12 * N + t.1
    let b := 14 * N + t.2.1
    let c := 8 * N + t.2.2.1
    let D := 14 * N + t.2.2.2 - j.1
    let M := a + b + c - D
    (j.1 ≤ 1 →
      ((lcmIccS M : ℝ) * |rhinInt1 a b c D| ≤ (sEpsHomRat m : ℝ)) ∧
      ((lcmIccS M : ℝ) * |rhinInt2 a b c D| ≤ (sEpsHomRat m : ℝ)) ∧
      ((lcmIccS M : ℝ) * |(rhinQ a b c D : ℝ)| ≤ (sQHomRat m : ℝ))) ∧
    ((lcmIccS M : ℝ) * |rhinInt1 a b c D| ≤ (sEps3tRat m : ℝ)) ∧
    ((lcmIccS M : ℝ) * |rhinInt2 a b c D| ≤ (sEps3tRat m : ℝ)) ∧
    ((lcmIccS M : ℝ) * |(rhinQ a b c D : ℝ)| ≤ (sQ3tRat m : ℝ)) := by
  intro N s t a b c D M
  have hp := sOdd7Tuple_props s j
  change t.2.1 = t.2.2.2 ∧ 7 ≤ t.2.2.2 ∧ t.2.2.2 - j.1 ≤ t.1 + t.2.1 + t.2.2.1 ∧
    Odd t.2.1 ∧ 2 ≤ t.2.2.2 ∧ t.2.2.2 ≤ t.1 + t.2.2.1 ∧ 2 * t.2.2.2 ≤ t.1 + 2 * t.2.2.1 at hp
  have hbd : t.2.1 = t.2.2.2 := hp.1
  have hd7 : 7 ≤ t.2.2.2 := hp.2.1
  have hD0le : t.2.2.2 - j.1 ≤ t.1 + t.2.1 + t.2.2.1 := hp.2.2.1
  have hj2 : j.1 ≤ 2 := by have := j.isLt; omega
  have hMeq : M = 20 * N + (t.1 + t.2.2.1 + j.1) := by dsimp only [M, a, b, c, D]; omega
  have hDeq : D = 14 * N + (t.2.2.2 - j.1) := by dsimp only [D]; omega
  have hM1 : 1 ≤ M := by omega
  have hlcm_exp : (lcmIccS M : ℝ) ≤
      (smoothExp10460Rat : ℝ) ^ (2 * N) * (smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) := by
    have h1 := hSmoothLcm M hM1
    change (lcmIccS M : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * M) at h1
    have hsplit : (1046 / 1000 : ℝ) * (M : ℝ) =
        ((2 * N : ℕ) : ℝ) * (10460 / 1000 : ℝ) + ((t.1 + t.2.2.1 + j.1 : ℕ) : ℝ) * (1046 / 1000 : ℝ) := by
      rw [hMeq]; push_cast; ring
    rw [hsplit, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul] at h1
    have he1 : (Real.exp (10460 / 1000 : ℝ)) ^ (2 * N) ≤ (smoothExp10460Rat : ℝ) ^ (2 * N) :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (le_of_lt exp_10460_lt) _
    have he2 : (Real.exp (1046 / 1000 : ℝ)) ^ (t.1 + t.2.2.1 + j.1) ≤
        (smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) (le_of_lt exp_1046_lt) _
    exact le_trans h1 (mul_le_mul he1 he2 (by positivity) (by unfold smoothExp10460Rat; push_cast; positivity))
  have hI_base := sOdd7_base_int_bound s j
  have hI1_le : |rhinInt1 a b c D| ≤
      (rhinMRat : ℝ) ^ (2 * N) * ((sOdd7IntBoundSpec s j).1 : ℝ) / (10 : ℝ) ^ (sOdd7IntBoundSpec s j).2 := by
    rw [hDeq, mul_div_assoc]
    exact le_trans (rhinInt1_step_le N t.1 t.2.1 t.2.2.1 (t.2.2.2 - j.1) hD0le)
      (mul_le_mul_of_nonneg_left hI_base.1 (by unfold rhinMRat; push_cast; positivity))
  have hI2_le : |rhinInt2 a b c D| ≤
      (rhinMRat : ℝ) ^ (2 * N) * ((sOdd7IntBoundSpec s j).1 : ℝ) / (10 : ℝ) ^ (sOdd7IntBoundSpec s j).2 := by
    rw [hDeq, mul_div_assoc]
    exact le_trans (rhinInt2_step_le N t.1 t.2.1 t.2.2.1 (t.2.2.2 - j.1) hD0le)
      (mul_le_mul_of_nonneg_left hI_base.2 (by unfold rhinMRat; push_cast; positivity))
  set ts : ℝ := 29 / 15
  have hts_pos : 0 < ts := by dsimp only [ts]; norm_num
  have hQ0_le : ((ts + 2) ^ 6 * (ts + 3) ^ 7 * (ts + 4) ^ 4 / ts ^ 7) ≤ (rhinQRat : ℝ) := by
    dsimp only [ts, rhinQRat]; push_cast; norm_num
  have hq_le : |(rhinQ a b c D : ℝ)| ≤ (rhinQRat : ℝ) ^ (2 * N) * ts ^ j.1 *
      ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2) := by
    have hraw := rhinQ_abs_le a b c D (by omega) hts_pos
    have hrew : (ts + 2) ^ a * (ts + 3) ^ b * (ts + 4) ^ c / ts ^ D =
        ((ts + 2) ^ 6 * (ts + 3) ^ 7 * (ts + 4) ^ 4 / ts ^ 7) ^ (2 * N) * ts ^ j.1 *
          ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2) := by
      dsimp only [a, b, c]
      rw [hDeq, pow_add (ts + 2), pow_add (ts + 3), pow_add (ts + 4), pow_add ts]
      conv_rhs => rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      have h6 : 6 * (2 * N) = 12 * N := by omega
      have h7 : 7 * (2 * N) = 14 * N := by omega
      have h4 : 4 * (2 * N) = 8 * N := by omega
      have htj : ts ^ t.2.2.2 = ts ^ (t.2.2.2 - j.1) * ts ^ j.1 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [h6, h7, h4, htj]
      have hne1 : ts ^ (14 * N) ≠ 0 := pow_ne_zero _ (ne_of_gt hts_pos)
      have hne2 : ts ^ (t.2.2.2 - j.1) ≠ 0 := pow_ne_zero _ (ne_of_gt hts_pos)
      have hne3 : ts ^ j.1 ≠ 0 := pow_ne_zero _ (ne_of_gt hts_pos)
      field_simp [hne1, hne2, hne3]
    rw [hrew] at hraw
    have hpow := pow_le_pow_left₀ (by positivity) hQ0_le (2 * N)
    exact le_trans hraw (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity))
  have hlcm_I1 : (lcmIccS M : ℝ) * |rhinInt1 a b c D| ≤
      ((smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) *
        (((sOdd7IntBoundSpec s j).1 : ℝ) / (10 : ℝ) ^ (sOdd7IntBoundSpec s j).2)) *
      (sEBaseRat : ℝ) ^ (2 * N) := by
    have hmul := mul_le_mul hlcm_exp hI1_le (abs_nonneg _) (by unfold smoothExp10460Rat smoothExp1046Rat; push_cast; positivity)
    convert hmul using 1
    unfold sEBaseRat; push_cast; rw [mul_pow]; ring
  have hlcm_I2 : (lcmIccS M : ℝ) * |rhinInt2 a b c D| ≤
      ((smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) *
        (((sOdd7IntBoundSpec s j).1 : ℝ) / (10 : ℝ) ^ (sOdd7IntBoundSpec s j).2)) *
      (sEBaseRat : ℝ) ^ (2 * N) := by
    have hmul := mul_le_mul hlcm_exp hI2_le (abs_nonneg _) (by unfold smoothExp10460Rat smoothExp1046Rat; push_cast; positivity)
    convert hmul using 1
    unfold sEBaseRat; push_cast; rw [mul_pow]; ring
  have hlcm_q : (lcmIccS M : ℝ) * |(rhinQ a b c D : ℝ)| ≤
      ((smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) * ts ^ j.1 *
        ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2)) *
      (sQBaseRat : ℝ) ^ (2 * N) := by
    have hmul := mul_le_mul hlcm_exp hq_le (abs_nonneg _) (by unfold smoothExp10460Rat smoothExp1046Rat; push_cast; positivity)
    convert hmul using 1
    unfold sQBaseRat; push_cast; rw [mul_pow]; ring
  have he1046_ge1 : (1 : ℝ) ≤ (smoothExp1046Rat : ℝ) := by unfold smoothExp1046Rat; push_cast; norm_num
  have hts_ge1 : (1 : ℝ) ≤ ts := by dsimp only [ts]; norm_num
  have hEb_nn : (0 : ℝ) ≤ (sEBaseRat : ℝ) ^ (2 * N) := by exact_mod_cast pow_nonneg (le_of_lt sEBaseRat_pos) _
  have hQb_nn : (0 : ℝ) ≤ (sQBaseRat : ℝ) ^ (2 * N) := by exact_mod_cast pow_nonneg (le_of_lt sQBaseRat_pos) _
  have hj_e3 : ((smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) *
      (((sOdd7IntBoundSpec s j).1 : ℝ) / (10 : ℝ) ^ (sOdd7IntBoundSpec s j).2)) ≤ (sE03tRat s : ℝ) := by
    have hR : (((smoothExp1046Rat ^ (t.1 + t.2.2.1 + j.1) *
        (((sOdd7IntBoundSpec s j).1 : ℚ) / 10 ^ (sOdd7IntBoundSpec s j).2)) : ℚ) : ℝ) ≤ (sE03tRat s : ℝ) :=
      Rat.cast_le.mpr (sE03tRat_ge_raw s j)
    push_cast at hR; exact hR
  have hj_q3 : ((smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) * ts ^ j.1 *
      ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2)) ≤ (sQ03tRat s : ℝ) := by
    have h1 : (smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) ≤ (smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + 2) :=
      pow_le_pow_right₀ he1046_ge1 (by omega)
    have h2 : ts ^ j.1 ≤ ts ^ 2 := pow_le_pow_right₀ hts_ge1 (by omega)
    have h3 : (smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) * ts ^ j.1 ≤
        (smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + 2) * ts ^ 2 :=
      mul_le_mul h1 h2 (by positivity) (by unfold smoothExp1046Rat; push_cast; positivity)
    have hraw : (smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + 2) * ts ^ 2 *
        ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2) ≤ (sQ03tRat s : ℝ) := by
      have hR : (((smoothExp1046Rat ^ (t.1 + t.2.2.1 + 2) * ((29 / 15 : ℚ)) ^ 2 *
          ((((29 / 15 : ℚ)) + 2) ^ t.1 * (((29 / 15 : ℚ)) + 3) ^ t.2.1 *
            (((29 / 15 : ℚ)) + 4) ^ t.2.2.1 / ((29 / 15 : ℚ)) ^ t.2.2.2)) : ℚ) : ℝ) ≤ (sQ03tRat s : ℝ) :=
        Rat.cast_le.mpr (sQ03tRat_ge_raw s)
      push_cast at hR; dsimp only [ts]; exact hR
    exact le_trans (mul_le_mul_of_nonneg_right h3 (by positivity)) hraw
  refine ⟨fun hj1 => ?_, ?_, ?_, ?_⟩
  · have hj_eh : ((smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) *
        (((sOdd7IntBoundSpec s j).1 : ℝ) / (10 : ℝ) ^ (sOdd7IntBoundSpec s j).2)) ≤ (sE0HomRat s : ℝ) := by
      have hR : (((smoothExp1046Rat ^ (t.1 + t.2.2.1 + j.1) *
          (((sOdd7IntBoundSpec s j).1 : ℚ) / 10 ^ (sOdd7IntBoundSpec s j).2)) : ℚ) : ℝ) ≤ (sE0HomRat s : ℝ) :=
        Rat.cast_le.mpr (sE0HomRat_ge_raw s ⟨j.1, by omega⟩)
      push_cast at hR; exact hR
    have hj_qh : ((smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) * ts ^ j.1 *
        ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2)) ≤ (sQ0HomRat s : ℝ) := by
      have h1 : (smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) ≤ (smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + 1) :=
        pow_le_pow_right₀ he1046_ge1 (by omega)
      have h2 : ts ^ j.1 ≤ ts := by
        have hcase : j.1 = 0 ∨ j.1 = 1 := by omega
        rcases hcase with hj0 | hj1'
        · rw [hj0, pow_zero]; exact hts_ge1
        · rw [hj1', pow_one]
      have h3 : (smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + j.1) * ts ^ j.1 ≤
          (smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + 1) * ts :=
        mul_le_mul h1 h2 (by positivity) (by unfold smoothExp1046Rat; push_cast; positivity)
      have hraw : (smoothExp1046Rat : ℝ) ^ (t.1 + t.2.2.1 + 1) * ts *
          ((ts + 2) ^ t.1 * (ts + 3) ^ t.2.1 * (ts + 4) ^ t.2.2.1 / ts ^ t.2.2.2) ≤ (sQ0HomRat s : ℝ) := by
        have hR : (((smoothExp1046Rat ^ (t.1 + t.2.2.1 + 1) * ((29 / 15 : ℚ)) *
            ((((29 / 15 : ℚ)) + 2) ^ t.1 * (((29 / 15 : ℚ)) + 3) ^ t.2.1 *
              (((29 / 15 : ℚ)) + 4) ^ t.2.2.1 / ((29 / 15 : ℚ)) ^ t.2.2.2)) : ℚ) : ℝ) ≤ (sQ0HomRat s : ℝ) :=
          Rat.cast_le.mpr (sQ0HomRat_ge_raw s)
        push_cast at hR; dsimp only [ts]; exact hR
      exact le_trans (mul_le_mul_of_nonneg_right h3 (by positivity)) hraw
    refine ⟨?_, ?_, ?_⟩
    · unfold sEpsHomRat; push_cast; exact le_trans hlcm_I1 (mul_le_mul_of_nonneg_right hj_eh hEb_nn)
    · unfold sEpsHomRat; push_cast; exact le_trans hlcm_I2 (mul_le_mul_of_nonneg_right hj_eh hEb_nn)
    · unfold sQHomRat; push_cast; exact le_trans hlcm_q (mul_le_mul_of_nonneg_right hj_qh hQb_nn)
  · unfold sEps3tRat; push_cast; exact le_trans hlcm_I1 (mul_le_mul_of_nonneg_right hj_e3 hEb_nn)
  · unfold sEps3tRat; push_cast; exact le_trans hlcm_I2 (mul_le_mul_of_nonneg_right hj_e3 hEb_nn)
  · unfold sQ3tRat; push_cast; exact le_trans hlcm_q (mul_le_mul_of_nonneg_right hj_q3 hQb_nn)

private theorem sExists_epsHom_lt (C : ℝ) (hC : 0 < C) :
    ∃ m : ℕ, C * (sEpsHomRat m : ℝ) < 1 := by
  have hlt1 : (sEBaseRat : ℝ) < 1 := by exact_mod_cast sEBaseRat_lt_one
  have hpos : (0 : ℝ) < (sEBaseRat : ℝ) := by exact_mod_cast sEBaseRat_pos
  have hE0_pos : (0 : ℝ) < (sE0HomRat 0 : ℝ) := by exact_mod_cast sE0HomRat_pos 0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos one_pos (mul_pos hC hE0_pos)) hlt1
  refine ⟨7 * N, ?_⟩
  have hdiv : (7 * N) / 7 = N := Nat.mul_div_right N (by omega)
  have hmod : (7 * N) % 7 = 0 := Nat.mul_mod_right 7 N
  unfold sEpsHomRat; simp only [hdiv, hmod]; push_cast
  have hpow : (sEBaseRat : ℝ) ^ (2 * N) ≤ (sEBaseRat : ℝ) ^ N :=
    pow_le_pow_of_le_one (le_of_lt hpos) (le_of_lt hlt1) (by omega)
  have hlt : (sEBaseRat : ℝ) ^ (2 * N) < 1 / (C * (sE0HomRat 0 : ℝ)) := lt_of_le_of_lt hpow hN
  rw [lt_div_iff₀ (mul_pos hC hE0_pos)] at hlt; linarith

private theorem sExists_eps3t_lt (C : ℝ) (hC : 0 < C) :
    ∃ m : ℕ, C * (sEps3tRat m : ℝ) < 1 := by
  have hlt1 : (sEBaseRat : ℝ) < 1 := by exact_mod_cast sEBaseRat_lt_one
  have hpos : (0 : ℝ) < (sEBaseRat : ℝ) := by exact_mod_cast sEBaseRat_pos
  have hE0_pos : (0 : ℝ) < (sE03tRat 0 : ℝ) := by exact_mod_cast sE03tRat_pos 0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos one_pos (mul_pos hC hE0_pos)) hlt1
  refine ⟨7 * N, ?_⟩
  have hdiv : (7 * N) / 7 = N := Nat.mul_div_right N (by omega)
  have hmod : (7 * N) % 7 = 0 := Nat.mul_mod_right 7 N
  unfold sEps3tRat; simp only [hdiv, hmod]; push_cast
  have hpow : (sEBaseRat : ℝ) ^ (2 * N) ≤ (sEBaseRat : ℝ) ^ N :=
    pow_le_pow_of_le_one (le_of_lt hpos) (le_of_lt hlt1) (by omega)
  have hlt : (sEBaseRat : ℝ) ^ (2 * N) < 1 / (C * (sE03tRat 0 : ℝ)) := lt_of_le_of_lt hpow hN
  rw [lt_div_iff₀ (mul_pos hC hE0_pos)] at hlt; linarith

/-- Small-`k` check (`1 ≤ k ≤ 8`): `|S * log 2 - k * log 3| ≥ 1 / 25` for all `S : ℕ`. -/
private theorem sLog2_log3_small_k {k S : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    (1 / 25 : ℝ) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  have h2lo : (693 / 1000 : ℝ) < Real.log 2 := by
    have h := log2_gt_lo; unfold log2NumLo at h; linarith
  have h2hi : Real.log 2 < (694 / 1000 : ℝ) := by
    have h := log2_lt_hi; unfold log2NumHi at h; linarith
  have h3lo : (1098 / 1000 : ℝ) < Real.log 3 := by
    have h := log3_gt_lo; unfold log3NumLo at h; linarith
  have h3hi : Real.log 3 < (1099 / 1000 : ℝ) := by
    have h := log3_lt_hi; unfold log3NumHi at h; linarith
  by_cases hSbig : 14 ≤ S
  · have hSR : (14 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hSbig
    have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
    have hdiff : (1 / 25 : ℝ) ≤ (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by nlinarith
    exact le_trans hdiff (le_abs_self _)
  · push Not at hSbig
    interval_cases k <;> interval_cases S <;>
      (rw [le_abs]; first | (left; push_cast; linarith) | (right; push_cast; linarith))

/-- **Smooth-27720 Effective Rhin-11.56 Linear Form Measure (`κ = 289 / 25`, Parameterized by `hSmoothLcm`)**:
for ALL `k ≥ 1, S ≥ 1`,
`(5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (k : ℝ) ^ (-(289 / 25 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|`. -/
theorem smooth_rhin_linear_form_log2_log3_of_lcm
    (hSmoothLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * N))
    (k S : ℕ) (hk : 1 ≤ k) (_hS : 1 ≤ S) :
    (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (k : ℝ) ^ (-(289 / 25 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  by_cases hk8 : k ≤ 8
  · have hsmall := sLog2_log3_small_k (S := S) hk hk8
    have hkp : (k : ℝ) ^ (-(289 / 25 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num : (-(289 / 25 : ℝ)) ≤ 0)
      simpa using this
    have h10 : (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ 1 / 25 := by norm_num
    nlinarith [Real.rpow_pos_of_pos hk_pos (-(289 / 25 : ℝ))]
  push Not at hk8
  set L : ℝ := (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3
  by_cases hLbig : (1 / 2 : ℝ) ≤ |L|
  · have hkp : (k : ℝ) ^ (-(289 / 25 : ℝ)) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num : (-(289 / 25 : ℝ)) ≤ 0)
      simpa using this
    have h10 : (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) ≤ 1 / 2 := by norm_num
    nlinarith [Real.rpow_pos_of_pos hk_pos (-(289 / 25 : ℝ))]
  push Not at hLbig
  have h2lo : (693 / 1000 : ℝ) < Real.log 2 := by
    have h := log2_gt_lo; unfold log2NumLo at h; linarith
  have h2hi : Real.log 2 < (694 / 1000 : ℝ) := by
    have h := log2_lt_hi; unfold log2NumHi at h; linarith
  have h3lo : (1098 / 1000 : ℝ) < Real.log 3 := by
    have h := log3_gt_lo; unfold log3NumLo at h; linarith
  have h3hi : Real.log 3 < (1099 / 1000 : ℝ) := by
    have h := log3_lt_hi; unfold log3NumHi at h; linarith
  have hL_abs := abs_lt.mp hLbig
  have hk_lt_S : k < S := by
    have hR : (k : ℝ) < (S : ℝ) := by
      have hk9 : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
      nlinarith
    exact_mod_cast hR
  have hS_lt_2k : S < 2 * k := by
    have hR : (S : ℝ) < 2 * (k : ℝ) := by
      have hk9 : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
      nlinarith
    exact_mod_cast hR
  set v1 : ℤ := (S : ℤ) - 2 * (k : ℤ)
  set v2 : ℤ := (S : ℤ) - (k : ℤ)
  have hv1_neg : v1 < 0 := by dsimp only [v1]; omega
  have hv2_pos : 0 < v2 := by dsimp only [v2]; omega
  have hopp : v1 * v2 < 0 := mul_neg_of_neg_of_pos hv1_neg hv2_pos
  have hv_sum : |(v1 : ℝ)| + |(v2 : ℝ)| = (k : ℝ) := by
    have hv1R : (v1 : ℝ) < 0 := by exact_mod_cast hv1_neg
    have hv2R : (0 : ℝ) < (v2 : ℝ) := by exact_mod_cast hv2_pos
    rw [abs_of_neg hv1R, abs_of_pos hv2R]; dsimp only [v1, v2]; push_cast; ring
  have hL_basis : L = (v1 : ℝ) * (Real.log 3 - Real.log 2) + (v2 : ℝ) * (2 * Real.log 2 - Real.log 3) := by
    dsimp only [L, v1, v2]; push_cast; ring
  classical
  have hex := sExists_epsHom_lt (2 * (k : ℝ)) (by positivity)
  set m := Nat.find hex
  have hm_lt : 2 * (k : ℝ) * (sEpsHomRat m : ℝ) < 1 := Nat.find_spec hex
  have hm_ge1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq0 : m = 0 := by omega
    rw [hm_eq0] at hm_lt
    have h0 : 1 < 2 * (9 : ℝ) * (sEpsHomRat 0 : ℝ) := by
      unfold sEpsHomRat sE0HomRat; push_cast; norm_num
    have hk9 : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
    have hE0_pos : (0 : ℝ) < (sEpsHomRat 0 : ℝ) := by
      unfold sEpsHomRat; exact_mod_cast mul_pos (sE0HomRat_pos _) (pow_pos sEBaseRat_pos _)
    nlinarith
  have hm_prev : 1 ≤ 2 * (k : ℝ) * (sEpsHomRat (m - 1) : ℝ) := by
    by_contra hlt; push Not at hlt
    exact Nat.find_min hex (show m - 1 < m by omega) hlt
  set N := m / 7
  set s : Fin 7 := ⟨m % 7, Nat.mod_lt m (by omega)⟩
  set t := sOdd7Tuple s
  set a := 12 * N + t.1
  set b := 14 * N + t.2.1
  set c := 8 * N + t.2.2.1
  set d := 14 * N + t.2.2.2
  have hp := sOdd7Tuple_props s 0
  change t.2.1 = t.2.2.2 ∧ 7 ≤ t.2.2.2 ∧ t.2.2.2 - 0 ≤ t.1 + t.2.1 + t.2.2.1 ∧
    Odd t.2.1 ∧ 2 ≤ t.2.2.2 ∧ t.2.2.2 ≤ t.1 + t.2.2.1 ∧ 2 * t.2.2.2 ≤ t.1 + 2 * t.2.2.1 at hp
  have hb_odd : Odd b := by
    rcases hp.2.2.2.1 with ⟨u, hu⟩; exact ⟨7 * N + u, by dsimp only [b]; omega⟩
  have hd_props : 2 ≤ d ∧ d ≤ a + b + c ∧ d ≤ b ∧ d ≤ a + c ∧ 2 * d ≤ a + 2 * c := by
    dsimp only [a, b, c, d]; omega
  rcases exists_nonzero_hom_odd_b hb_odd (by omega) hd_props.2.1 hopp with ⟨j, hj_ne⟩
  set D := d - j.1
  set M := a + b + c - D
  have hD_props : D ≤ b ∧ D ≤ a + c ∧ 2 * D ≤ a + 2 * c := by omega
  rcases lcm_mul_rhinP1_int hD_props.1 hD_props.2.1 with ⟨z1, hz1⟩
  rcases lcm_mul_rhinP2_int hD_props.1 hD_props.2.1 hD_props.2.2 with ⟨z2, hz2⟩
  change ((lcmIccS M : ℕ) : ℚ) * rhinP1 a b c D = z1 at hz1
  change ((lcmIccS M : ℕ) : ℚ) * rhinP2 a b c D = z2 at hz2
  set Iint : ℤ := v1 * z1 + v2 * z2
  have hIint_ne : Iint ≠ 0 := by
    intro h0
    have hq0 : ((lcmIccS M : ℕ) : ℚ) * ((v1 : ℚ) * rhinP1 a b c D + (v2 : ℚ) * rhinP2 a b c D) = 0 := by
      have : ((lcmIccS M : ℕ) : ℚ) * ((v1 : ℚ) * rhinP1 a b c D + (v2 : ℚ) * rhinP2 a b c D) =
          (v1 : ℚ) * (((lcmIccS M : ℕ) : ℚ) * rhinP1 a b c D) +
          (v2 : ℚ) * (((lcmIccS M : ℕ) : ℚ) * rhinP2 a b c D) := by ring
      rw [this, hz1, hz2]; exact_mod_cast h0
    have hL_ne : ((lcmIccS M : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lcmIccS_pos M).ne'
    exact hj_ne ((mul_eq_zero.mp hq0).resolve_left hL_ne)
  have hIint_ge1 : (1 : ℝ) ≤ |(Iint : ℝ)| := by
    have : (1 : ℤ) ≤ |Iint| := Int.one_le_abs hIint_ne; exact_mod_cast this
  have hident : (lcmIccS M : ℝ) * (rhinQ a b c D : ℝ) * L =
      (lcmIccS M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D) - (Iint : ℝ) := by
    have hP1 : (lcmIccS M : ℝ) * (rhinP1 a b c D : ℝ) = (z1 : ℝ) := by exact_mod_cast hz1
    have hP2 : (lcmIccS M : ℝ) * (rhinP2 a b c D : ℝ) = (z2 : ℝ) := by exact_mod_cast hz2
    rw [hL_basis, rhinInt1_eq, rhinInt2_eq]; dsimp only [Iint]; push_cast
    calc (lcmIccS M : ℝ) * (rhinQ a b c D : ℝ) *
          ((v1 : ℝ) * (Real.log 3 - Real.log 2) + (v2 : ℝ) * (2 * Real.log 2 - Real.log 3))
        = (lcmIccS M : ℝ) * ((v1 : ℝ) * ((rhinQ a b c D : ℝ) * (Real.log 3 - Real.log 2) + (rhinP1 a b c D : ℝ)) +
            (v2 : ℝ) * ((rhinQ a b c D : ℝ) * (2 * Real.log 2 - Real.log 3) + (rhinP2 a b c D : ℝ))) -
          ((v1 : ℝ) * ((lcmIccS M : ℝ) * (rhinP1 a b c D : ℝ)) +
           (v2 : ℝ) * ((lcmIccS M : ℝ) * (rhinP2 a b c D : ℝ))) := by ring
      _ = _ := by rw [hP1, hP2]
  have hj_lt3 : j.1 < 3 := by have := j.isLt; omega
  have hj_le1 : j.1 ≤ 1 := by have := j.isLt; omega
  rcases (sStep_envelope_bounds hSmoothLcm m ⟨j.1, hj_lt3⟩).1 hj_le1 with ⟨hE1, hE2, hQ⟩
  have hIerr : |(lcmIccS M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D)| ≤
      (k : ℝ) * (sEpsHomRat m : ℝ) := by
    have hlcm_nn : (0 : ℝ) ≤ (lcmIccS M : ℝ) := Nat.cast_nonneg _
    calc |(lcmIccS M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D)|
        = |(v1 : ℝ) * ((lcmIccS M : ℝ) * rhinInt1 a b c D) +
           (v2 : ℝ) * ((lcmIccS M : ℝ) * rhinInt2 a b c D)| := by congr 1; ring
      _ ≤ |(v1 : ℝ) * ((lcmIccS M : ℝ) * rhinInt1 a b c D)| +
          |(v2 : ℝ) * ((lcmIccS M : ℝ) * rhinInt2 a b c D)| := abs_add_le _ _
      _ = |(v1 : ℝ)| * ((lcmIccS M : ℝ) * |rhinInt1 a b c D|) +
          |(v2 : ℝ)| * ((lcmIccS M : ℝ) * |rhinInt2 a b c D|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hlcm_nn]
      _ ≤ |(v1 : ℝ)| * (sEpsHomRat m : ℝ) + |(v2 : ℝ)| * (sEpsHomRat m : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hE1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hE2 (abs_nonneg _))
      _ = (|(v1 : ℝ)| + |(v2 : ℝ)|) * (sEpsHomRat m : ℝ) := by ring
      _ = (k : ℝ) * (sEpsHomRat m : ℝ) := by rw [hv_sum]
  have hQL : (1 / 2 : ℝ) ≤ (sQHomRat m : ℝ) * |L| := by
    have htri : |(Iint : ℝ)| - |(lcmIccS M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D)| ≤
        |(lcmIccS M : ℝ) * (rhinQ a b c D : ℝ) * L| := by
      have h4 : |(Iint : ℝ)| = |((lcmIccS M : ℝ) * (rhinQ a b c D : ℝ) * L) -
          ((lcmIccS M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D))| := by
        rw [← abs_neg]; congr 1; linarith
      linarith [abs_sub ((lcmIccS M : ℝ) * (rhinQ a b c D : ℝ) * L)
        ((lcmIccS M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D))]
    have hq_mul : |(lcmIccS M : ℝ) * (rhinQ a b c D : ℝ) * L| ≤ (sQHomRat m : ℝ) * |L| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right hQ (abs_nonneg _)
    linarith
  have h1le : (1 : ℝ) ≤ (2 * (k : ℝ) * (sEpsHomRat (m - 1) : ℝ)) ^ ((289 : ℝ) / 25) :=
    Real.one_le_rpow hm_prev (by norm_num)
  have hEm_pos : (0 : ℝ) < (sEpsHomRat (m - 1) : ℝ) := by
    unfold sEpsHomRat; exact_mod_cast mul_pos (sE0HomRat_pos _) (pow_pos sEBaseRat_pos _)
  have hsplit : (2 * (k : ℝ) * (sEpsHomRat (m - 1) : ℝ)) ^ ((289 : ℝ) / 25) =
      (2 * (sEpsHomRat (m - 1) : ℝ)) ^ ((289 : ℝ) / 25) * (k : ℝ) ^ ((289 : ℝ) / 25) := by
    rw [show 2 * (k : ℝ) * (sEpsHomRat (m - 1) : ℝ) = (2 * (sEpsHomRat (m - 1) : ℝ)) * (k : ℝ) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
  have hQm_le : 2 * (sQHomRat m : ℝ) ≤ 2 * (10 : ℝ) ^ 11 * (k : ℝ) ^ ((289 : ℝ) / 25) := by
    have hQm_pos : (0 : ℝ) < (sQHomRat m : ℝ) := by
      unfold sQHomRat; exact_mod_cast mul_pos (sQ0HomRat_pos _) (pow_pos sQBaseRat_pos _)
    have h1 := mul_le_mul_of_nonneg_left h1le (show 0 ≤ 2 * (sQHomRat m : ℝ) by positivity)
    rw [mul_one, hsplit, ← mul_assoc] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (sHom_envelope_bound hm_ge1) (by positivity))
  have hfinal : (1 : ℝ) ≤ (2 * (10 : ℝ) ^ 11 * (k : ℝ) ^ ((289 : ℝ) / 25)) * |L| := by
    have h2QL : (1 : ℝ) ≤ (2 * (sQHomRat m : ℝ)) * |L| := by linarith
    exact le_trans h2QL (mul_le_mul_of_nonneg_right hQm_le (abs_nonneg _))
  have hprod_eq : (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (k : ℝ) ^ (-(289 / 25 : ℝ)) *
      (2 * (10 : ℝ) ^ 11 * (k : ℝ) ^ ((289 : ℝ) / 25)) = 1 := by
    have h10 : (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (2 * (10 : ℝ) ^ (11 : ℕ)) = 1 := by norm_num
    have hk1 : (k : ℝ) ^ (-(289 / 25 : ℝ)) * (k : ℝ) ^ ((289 : ℝ) / 25) = 1 := by
      rw [← Real.rpow_add hk_pos]; norm_num
    calc (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (k : ℝ) ^ (-(289 / 25 : ℝ)) *
          (2 * (10 : ℝ) ^ 11 * (k : ℝ) ^ ((289 : ℝ) / 25))
        = ((5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (2 * (10 : ℝ) ^ (11 : ℕ))) *
          ((k : ℝ) ^ (-(289 / 25 : ℝ)) * (k : ℝ) ^ ((289 : ℝ) / 25)) := by ring
      _ = 1 * 1 := by rw [h10, hk1]
      _ = 1 := by ring
  have hmul := mul_le_mul_of_nonneg_left hfinal (by positivity :
    0 ≤ (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (k : ℝ) ^ (-(289 / 25 : ℝ)))
  rw [mul_one, ← mul_assoc, hprod_eq, one_mul] at hmul
  exact hmul

/-- **Smooth-27720 Full 3-Term Linear Independence Measure for `{1, log 2, log 3}` (`κ = 289 / 25`)**:
for ALL integers `u0, u1, u2` with `u1 ≠ 0 ∨ u2 ≠ 0`,
`(10 : ℝ) ^ (-32 : ℤ) * H ^ (-(289 / 25 : ℝ)) ≤ |u0 + u1 * Real.log 2 + u2 * Real.log 3|`
where `H = max |u1| |u2|`. -/
theorem smooth_rhin_linear_independence_1_log2_log3_of_lcm
    (hSmoothLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * N))
    (u0 u1 u2 : ℤ) (h12 : u1 ≠ 0 ∨ u2 ≠ 0) :
    (10 : ℝ) ^ (-32 : ℤ) * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(289 / 25 : ℝ)) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| := by
  set H : ℕ := max u1.natAbs u2.natAbs
  have hH_pos_nat : 1 ≤ H := by
    dsimp only [H]
    rcases h12 with h1 | h2
    · exact le_trans (Int.natAbs_pos.mpr h1) (le_max_left _ _)
    · exact le_trans (Int.natAbs_pos.mpr h2) (le_max_right _ _)
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos_nat
  set v1 : ℤ := u1 + 2 * u2
  set v2 : ℤ := u1 + u2
  have hv_ne : u0 ≠ 0 ∨ (-v1) ≠ 0 ∨ (-v2) ≠ 0 := by
    by_contra hall; push Not at hall
    rcases hall with ⟨_, h1, h2⟩
    have hv10 : u1 + 2 * u2 = 0 := by dsimp only [v1] at h1; omega
    have hv20 : u1 + u2 = 0 := by dsimp only [v2] at h2; omega
    have : u1 = 0 ∧ u2 = 0 := by omega
    rcases h12 with h | h <;> [exact h this.1; exact h this.2]
  have hv_sum : |(v1 : ℝ)| + |(v2 : ℝ)| ≤ 5 * (H : ℝ) := by
    have hu1 : |(u1 : ℝ)| ≤ (H : ℝ) := by
      have : u1.natAbs ≤ H := le_max_left _ _
      rw [← sInt_natAbs_cast_eq_abs]; exact_mod_cast this
    have hu2 : |(u2 : ℝ)| ≤ (H : ℝ) := by
      have : u2.natAbs ≤ H := le_max_right _ _
      rw [← sInt_natAbs_cast_eq_abs]; exact_mod_cast this
    have h1 : |(v1 : ℝ)| ≤ |(u1 : ℝ)| + 2 * |(u2 : ℝ)| := by
      dsimp only [v1]; push_cast
      calc |(u1 : ℝ) + 2 * (u2 : ℝ)| ≤ |(u1 : ℝ)| + |2 * (u2 : ℝ)| := abs_add_le _ _
        _ = |(u1 : ℝ)| + 2 * |(u2 : ℝ)| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : |(v2 : ℝ)| ≤ |(u1 : ℝ)| + |(u2 : ℝ)| := by
      dsimp only [v2]; push_cast; exact abs_add_le _ _
    linarith
  set L : ℝ := (u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3
  have hL_basis : L = (u0 : ℝ) + (v1 : ℝ) * (Real.log 3 - Real.log 2) +
      (v2 : ℝ) * (2 * Real.log 2 - Real.log 3) := by
    dsimp only [L, v1, v2]; push_cast; ring
  classical
  have hex := sExists_eps3t_lt (10 * (H : ℝ)) (by positivity)
  set m := Nat.find hex
  have hm_lt : 10 * (H : ℝ) * (sEps3tRat m : ℝ) < 1 := Nat.find_spec hex
  have hm_ge1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq0 : m = 0 := by omega
    rw [hm_eq0] at hm_lt
    have h0 : 1 < 10 * (1 : ℝ) * (sEps3tRat 0 : ℝ) := by
      unfold sEps3tRat sE03tRat; push_cast; norm_num
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pos_nat
    have hE0_pos : (0 : ℝ) < (sEps3tRat 0 : ℝ) := by
      unfold sEps3tRat; exact_mod_cast mul_pos (sE03tRat_pos _) (pow_pos sEBaseRat_pos _)
    nlinarith
  have hm_prev : 1 ≤ 10 * (H : ℝ) * (sEps3tRat (m - 1) : ℝ) := by
    by_contra hlt; push Not at hlt
    exact Nat.find_min hex (show m - 1 < m by omega) hlt
  set N := m / 7
  set s : Fin 7 := ⟨m % 7, Nat.mod_lt m (by omega)⟩
  set t := sOdd7Tuple s
  set a := 12 * N + t.1
  set b := 14 * N + t.2.1
  set c := 8 * N + t.2.2.1
  set d := 14 * N + t.2.2.2
  have hp := sOdd7Tuple_props s 0
  change t.2.1 = t.2.2.2 ∧ 7 ≤ t.2.2.2 ∧ t.2.2.2 - 0 ≤ t.1 + t.2.1 + t.2.2.1 ∧
    Odd t.2.1 ∧ 2 ≤ t.2.2.2 ∧ t.2.2.2 ≤ t.1 + t.2.2.1 ∧ 2 * t.2.2.2 ≤ t.1 + 2 * t.2.2.1 at hp
  have hd_props : 2 ≤ d ∧ d ≤ a + b + c ∧ d ≤ b ∧ d ≤ a + c ∧ 2 * d ≤ a + 2 * c := by
    dsimp only [a, b, c, d]; omega
  rcases exists_nonzero_inhom hd_props.1 hd_props.2.1 hv_ne with ⟨j, hj_ne⟩
  set D := d - j.1
  set M := a + b + c - D
  have hD_props : D ≤ b ∧ D ≤ a + c ∧ 2 * D ≤ a + 2 * c := by omega
  rcases lcm_mul_rhinP1_int hD_props.1 hD_props.2.1 with ⟨z1, hz1⟩
  rcases lcm_mul_rhinP2_int hD_props.1 hD_props.2.1 hD_props.2.2 with ⟨z2, hz2⟩
  change ((lcmIccS M : ℕ) : ℚ) * rhinP1 a b c D = z1 at hz1
  change ((lcmIccS M : ℕ) : ℚ) * rhinP2 a b c D = z2 at hz2
  set Iint : ℤ := u0 * ((lcmIccS M : ℤ) * rhinQ a b c D) - v1 * z1 - v2 * z2
  have hIint_ne : Iint ≠ 0 := by
    intro h0
    have hq0 : ((lcmIccS M : ℕ) : ℚ) * ((u0 : ℚ) * (rhinQ a b c D : ℚ) +
        ((-v1 : ℤ) : ℚ) * rhinP1 a b c D + ((-v2 : ℤ) : ℚ) * rhinP2 a b c D) = 0 := by
      have : ((lcmIccS M : ℕ) : ℚ) * ((u0 : ℚ) * (rhinQ a b c D : ℚ) +
          ((-v1 : ℤ) : ℚ) * rhinP1 a b c D + ((-v2 : ℤ) : ℚ) * rhinP2 a b c D) =
          (u0 : ℚ) * (((lcmIccS M : ℕ) : ℚ) * (rhinQ a b c D : ℚ)) -
          (v1 : ℚ) * (((lcmIccS M : ℕ) : ℚ) * rhinP1 a b c D) -
          (v2 : ℚ) * (((lcmIccS M : ℕ) : ℚ) * rhinP2 a b c D) := by push_cast; ring
      rw [this, hz1, hz2]; exact_mod_cast h0
    have hL_ne : ((lcmIccS M : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lcmIccS_pos M).ne'
    exact hj_ne ((mul_eq_zero.mp hq0).resolve_left hL_ne)
  have hIint_ge1 : (1 : ℝ) ≤ |(Iint : ℝ)| := by
    have : (1 : ℤ) ≤ |Iint| := Int.one_le_abs hIint_ne; exact_mod_cast this
  have hident : (lcmIccS M : ℝ) * (rhinQ a b c D : ℝ) * L =
      (Iint : ℝ) + (lcmIccS M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D) := by
    have hP1 : (lcmIccS M : ℝ) * (rhinP1 a b c D : ℝ) = (z1 : ℝ) := by exact_mod_cast hz1
    have hP2 : (lcmIccS M : ℝ) * (rhinP2 a b c D : ℝ) = (z2 : ℝ) := by exact_mod_cast hz2
    rw [hL_basis, rhinInt1_eq, rhinInt2_eq]; dsimp only [Iint]; push_cast
    calc (lcmIccS M : ℝ) * (rhinQ a b c D : ℝ) *
          ((u0 : ℝ) + (v1 : ℝ) * (Real.log 3 - Real.log 2) + (v2 : ℝ) * (2 * Real.log 2 - Real.log 3))
        = (u0 : ℝ) * ((lcmIccS M : ℝ) * (rhinQ a b c D : ℝ)) -
            (v1 : ℝ) * ((lcmIccS M : ℝ) * (rhinP1 a b c D : ℝ)) -
            (v2 : ℝ) * ((lcmIccS M : ℝ) * (rhinP2 a b c D : ℝ)) +
          (lcmIccS M : ℝ) *
            ((v1 : ℝ) * ((rhinQ a b c D : ℝ) * (Real.log 3 - Real.log 2) + (rhinP1 a b c D : ℝ)) +
             (v2 : ℝ) * ((rhinQ a b c D : ℝ) * (2 * Real.log 2 - Real.log 3) + (rhinP2 a b c D : ℝ))) := by ring
      _ = _ := by rw [hP1, hP2]
  rcases (sStep_envelope_bounds hSmoothLcm m j).2 with ⟨hE1, hE2, hQ⟩
  have hIerr : |(lcmIccS M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D)| ≤
      5 * (H : ℝ) * (sEps3tRat m : ℝ) := by
    have hlcm_nn : (0 : ℝ) ≤ (lcmIccS M : ℝ) := Nat.cast_nonneg _
    have hE_nn : (0 : ℝ) ≤ (sEps3tRat m : ℝ) := by
      unfold sEps3tRat; exact_mod_cast mul_nonneg (le_of_lt (sE03tRat_pos _)) (pow_nonneg (le_of_lt sEBaseRat_pos) _)
    calc |(lcmIccS M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D)|
        = |(v1 : ℝ) * ((lcmIccS M : ℝ) * rhinInt1 a b c D) +
           (v2 : ℝ) * ((lcmIccS M : ℝ) * rhinInt2 a b c D)| := by congr 1; ring
      _ ≤ |(v1 : ℝ) * ((lcmIccS M : ℝ) * rhinInt1 a b c D)| +
          |(v2 : ℝ) * ((lcmIccS M : ℝ) * rhinInt2 a b c D)| := abs_add_le _ _
      _ = |(v1 : ℝ)| * ((lcmIccS M : ℝ) * |rhinInt1 a b c D|) +
          |(v2 : ℝ)| * ((lcmIccS M : ℝ) * |rhinInt2 a b c D|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hlcm_nn]
      _ ≤ |(v1 : ℝ)| * (sEps3tRat m : ℝ) + |(v2 : ℝ)| * (sEps3tRat m : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left hE1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hE2 (abs_nonneg _))
      _ = (|(v1 : ℝ)| + |(v2 : ℝ)|) * (sEps3tRat m : ℝ) := by ring
      _ ≤ (5 * (H : ℝ)) * (sEps3tRat m : ℝ) := mul_le_mul_of_nonneg_right hv_sum hE_nn
  have hQL : (1 / 2 : ℝ) ≤ (sQ3tRat m : ℝ) * |L| := by
    have htri : |(Iint : ℝ)| - |(lcmIccS M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D)| ≤
        |(lcmIccS M : ℝ) * (rhinQ a b c D : ℝ) * L| := by
      have heq : (lcmIccS M : ℝ) * (rhinQ a b c D : ℝ) * L -
          (lcmIccS M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D) = (Iint : ℝ) := by
        linarith
      have hsub : |(Iint : ℝ)| ≤ |(lcmIccS M : ℝ) * (rhinQ a b c D : ℝ) * L| +
          |(lcmIccS M : ℝ) * ((v1 : ℝ) * rhinInt1 a b c D + (v2 : ℝ) * rhinInt2 a b c D)| := by
        rw [← heq]; exact abs_sub _ _
      linarith
    have hq_mul : |(lcmIccS M : ℝ) * (rhinQ a b c D : ℝ) * L| ≤ (sQ3tRat m : ℝ) * |L| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_right hQ (abs_nonneg _)
    linarith
  have h1le : (1 : ℝ) ≤ (10 * (H : ℝ) * (sEps3tRat (m - 1) : ℝ)) ^ ((289 : ℝ) / 25) :=
    Real.one_le_rpow hm_prev (by norm_num)
  have hEm_pos : (0 : ℝ) < (sEps3tRat (m - 1) : ℝ) := by
    unfold sEps3tRat; exact_mod_cast mul_pos (sE03tRat_pos _) (pow_pos sEBaseRat_pos _)
  have hsplit : (10 * (H : ℝ) * (sEps3tRat (m - 1) : ℝ)) ^ ((289 : ℝ) / 25) =
      (10 * (sEps3tRat (m - 1) : ℝ)) ^ ((289 : ℝ) / 25) * (H : ℝ) ^ ((289 : ℝ) / 25) := by
    rw [show 10 * (H : ℝ) * (sEps3tRat (m - 1) : ℝ) = (10 * (sEps3tRat (m - 1) : ℝ)) * (H : ℝ) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
  have hQm_le : 2 * (sQ3tRat m : ℝ) ≤ (10 : ℝ) ^ 32 * (H : ℝ) ^ ((289 : ℝ) / 25) := by
    have hQm_pos : (0 : ℝ) < (sQ3tRat m : ℝ) := by
      unfold sQ3tRat; exact_mod_cast mul_pos (sQ03tRat_pos _) (pow_pos sQBaseRat_pos _)
    have h1 := mul_le_mul_of_nonneg_left h1le (show 0 ≤ 2 * (sQ3tRat m : ℝ) by positivity)
    rw [mul_one, hsplit, ← mul_assoc] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right (sInhom_envelope_bound hm_ge1) (by positivity))
  have hfinal : (1 : ℝ) ≤ ((10 : ℝ) ^ 32 * (H : ℝ) ^ ((289 : ℝ) / 25)) * |L| := by
    have h2QL : (1 : ℝ) ≤ (2 * (sQ3tRat m : ℝ)) * |L| := by linarith
    exact le_trans h2QL (mul_le_mul_of_nonneg_right hQm_le (abs_nonneg _))
  have hprod_eq : (10 : ℝ) ^ (-32 : ℤ) * (H : ℝ) ^ (-(289 / 25 : ℝ)) *
      ((10 : ℝ) ^ 32 * (H : ℝ) ^ ((289 : ℝ) / 25)) = 1 := by
    have h10 : (10 : ℝ) ^ (-32 : ℤ) * (10 : ℝ) ^ (32 : ℕ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    have hH1 : (H : ℝ) ^ (-(289 / 25 : ℝ)) * (H : ℝ) ^ ((289 : ℝ) / 25) = 1 := by
      rw [← Real.rpow_add hH_pos]; norm_num
    calc (10 : ℝ) ^ (-32 : ℤ) * (H : ℝ) ^ (-(289 / 25 : ℝ)) *
          ((10 : ℝ) ^ 32 * (H : ℝ) ^ ((289 : ℝ) / 25))
        = ((10 : ℝ) ^ (-32 : ℤ) * (10 : ℝ) ^ (32 : ℕ)) *
          ((H : ℝ) ^ (-(289 / 25 : ℝ)) * (H : ℝ) ^ ((289 : ℝ) / 25)) := by ring
      _ = 1 * 1 := by rw [h10, hH1]
      _ = 1 := by ring
  have hmul := mul_le_mul_of_nonneg_left hfinal (by positivity :
    0 ≤ (10 : ℝ) ^ (-32 : ℤ) * (H : ℝ) ^ (-(289 / 25 : ℝ)))
  rw [mul_one, ← mul_assoc, hprod_eq, one_mul] at hmul
  exact hmul

/-- **Smooth-27720 Polynomial Lower Bound on `2^S - 3^k` (`κ = 289 / 25`)**:
for ALL `k ≥ 1` and `3^k < 2^S`,
`(5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (3 : ℝ) ^ k * (k : ℝ) ^ (-(289 / 25 : ℝ)) < (2 : ℝ) ^ S - (3 : ℝ) ^ k`. -/
theorem smooth_two_pow_sub_three_pow_poly_lower_of_lcm
    (hSmoothLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * N))
    (k S : ℕ) (hk : 1 ≤ k) (hpow : 3 ^ k < 2 ^ S) :
    (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (3 : ℝ) ^ k * (k : ℝ) ^ (-(289 / 25 : ℝ)) < (2 : ℝ) ^ S - (3 : ℝ) ^ k := by
  have hS1 : 1 ≤ S := by
    by_contra h0; have hS0 : S = 0 := by omega
    rw [hS0, pow_zero] at hpow
    have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num); omega
  set u := (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3
  have hu_pos : 0 < u := real_log_sub_pos_of_pow_lt hpow
  have hrhin := smooth_rhin_linear_form_log2_log3_of_lcm hSmoothLcm k S hk hS1
  rw [abs_of_pos hu_pos] at hrhin
  have hexp_eq : Real.exp u = (2 : ℝ) ^ S / (3 : ℝ) ^ k := by
    dsimp only [u]
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have hexp_gt : 1 + u < Real.exp u := by
    have := Real.add_one_lt_exp (ne_of_gt hu_pos); linarith
  rw [hexp_eq, lt_div_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ k)] at hexp_gt
  have h1 : (3 : ℝ) ^ k * u < (2 : ℝ) ^ S - (3 : ℝ) ^ k := by linarith
  have h2 : (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (3 : ℝ) ^ k * (k : ℝ) ^ (-(289 / 25 : ℝ)) ≤ (3 : ℝ) ^ k * u := by
    have := mul_le_mul_of_nonneg_left hrhin (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ k); linarith
  linarith

/-- **Sharp Universal Polynomial Cycle-Period Lower Bound (`25 / 314 ≈ 0.07962`, Parameterized by `hSmoothLcm`)**:
EVERY nontrivial positive odd Syracuse cycle satisfies
`(1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((25 : ℝ) / 314) < (k : ℝ)`! -/
theorem syracuse_cycle_period_poly_lower_sharp_of_lcm
    (hSmoothLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * N))
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((25 : ℝ) / 314) < (k : ℝ) := by
  set S := syracuseExpSum k n₀
  set nmin := syrCycleMin n₀ k
  have hpow : 3 ^ k < 2 ^ S := syracuse_cycle_pow_lt hk hcyc
  have hS1 : 1 ≤ S := by
    by_contra h0; have hS0 : S = 0 := by omega
    rw [hS0, pow_zero] at hpow
    have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num); omega
  have hgap_pos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := real_log_sub_pos_of_pow_lt hpow
  have hgap_lt : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 < (k : ℝ) / (3 * (nmin : ℝ)) :=
    syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hrhin := smooth_rhin_linear_form_log2_log3_of_lcm hSmoothLcm k S hk hS1
  rw [abs_of_pos hgap_pos] at hrhin
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by
    rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj⟩
    have hodd_j := syracuseIter_odd hodd j
    have hpos_j : 0 < syracuseIter j n₀ := by rcases hodd_j with ⟨m, hm⟩; omega
    dsimp only [nmin]; rw [← hj]; exact_mod_cast hpos_j
  have h3nmin : 3 * (nmin : ℝ) < 2 * (10 : ℝ) ^ 11 * (k : ℝ) ^ ((314 : ℝ) / 25) := by
    have hlt := lt_of_le_of_lt hrhin hgap_lt
    rw [lt_div_iff₀ (by positivity)] at hlt
    have hmul := mul_lt_mul_of_pos_right hlt (by positivity : (0 : ℝ) < 2 * (10 : ℝ) ^ 11 * (k : ℝ) ^ ((289 : ℝ) / 25))
    have hlhs : (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (k : ℝ) ^ (-(289 / 25 : ℝ)) * (3 * (nmin : ℝ)) *
        (2 * (10 : ℝ) ^ 11 * (k : ℝ) ^ ((289 : ℝ) / 25)) = 3 * (nmin : ℝ) := by
      have h10 : (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (2 * (10 : ℝ) ^ (11 : ℕ)) = 1 := by norm_num
      have hk1 : (k : ℝ) ^ (-(289 / 25 : ℝ)) * (k : ℝ) ^ ((289 : ℝ) / 25) = 1 := by
        rw [← Real.rpow_add hk_pos]; norm_num
      calc (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (k : ℝ) ^ (-(289 / 25 : ℝ)) * (3 * (nmin : ℝ)) *
            (2 * (10 : ℝ) ^ 11 * (k : ℝ) ^ ((289 : ℝ) / 25))
          = ((5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (2 * (10 : ℝ) ^ (11 : ℕ))) *
            ((k : ℝ) ^ (-(289 / 25 : ℝ)) * (k : ℝ) ^ ((289 : ℝ) / 25)) * (3 * (nmin : ℝ)) := by ring
        _ = 1 * 1 * (3 * (nmin : ℝ)) := by rw [h10, hk1]
        _ = 3 * (nmin : ℝ) := by ring
    have hrhs : (k : ℝ) * (2 * (10 : ℝ) ^ 11 * (k : ℝ) ^ ((289 : ℝ) / 25)) =
        2 * (10 : ℝ) ^ 11 * (k : ℝ) ^ ((314 : ℝ) / 25) := by
      have h1 : (k : ℝ) * (k : ℝ) ^ ((289 : ℝ) / 25) = (k : ℝ) ^ ((314 : ℝ) / 25) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (k : ℝ)]
        rw [← Real.rpow_add hk_pos]; congr 1; norm_num
      linarith
    linarith
  have h25 : (3 : ℝ) ^ 25 * (nmin : ℝ) ^ 25 < (2 * (10 : ℝ) ^ 11) ^ 25 * (k : ℝ) ^ 314 := by
    have hpow25 := pow_lt_pow_left₀ h3nmin (by positivity) (by norm_num : 25 ≠ 0)
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ ((314 : ℝ) / 25)) 25,
        ← Real.rpow_mul (le_of_lt hk_pos),
        show ((314 : ℝ) / 25) * (25 : ℕ) = ((314 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow25
    exact hpow25
  have hconst : (2 * (10 : ℝ) ^ 11) ^ 25 ≤ (3 : ℝ) ^ 25 * (8 : ℝ) ^ 314 := by
    have hnat : (2 * 10 ^ 11) ^ 25 ≤ 3 ^ 25 * (8 ^ 200 * 8 ^ 114) := Nat.le_of_ble_eq_true rfl
    have hR : (((2 * 10 ^ 11) ^ 25 : ℕ) : ℝ) ≤ ((3 ^ 25 * (8 ^ 200 * 8 ^ 114) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
    rw [← pow_add (8 : ℝ) 200 114] at hR
    exact hR
  have hpow314 : (nmin : ℝ) ^ 25 < (8 : ℝ) ^ 314 * (k : ℝ) ^ 314 := by
    have h1 : (3 : ℝ) ^ 25 * (nmin : ℝ) ^ 25 < (3 : ℝ) ^ 25 * ((8 : ℝ) ^ 314 * (k : ℝ) ^ 314) := by
      have hle := mul_le_mul_of_nonneg_right hconst (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 314)
      rw [mul_assoc] at hle
      exact lt_of_lt_of_le h25 hle
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  by_contra hle; push Not at hle
  have h314 := pow_le_pow_left₀ (by positivity) hle 314
  rw [mul_pow, ← Real.rpow_natCast ((nmin : ℝ) ^ ((25 : ℝ) / 314)) 314,
      ← Real.rpow_mul (le_of_lt hnmin_pos),
      show ((25 : ℝ) / 314) * (314 : ℕ) = ((25 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h314
  have hmul := mul_le_mul_of_nonneg_left h314 (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ 314)
  have hlhs : (8 : ℝ) ^ 314 * ((1 / 8 : ℝ) ^ 314 * (nmin : ℝ) ^ 25) = (nmin : ℝ) ^ 25 := by
    rw [← mul_assoc, ← mul_pow, show (8 : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, one_pow, one_mul]
  rw [hlhs] at hmul
  exact not_le_of_gt hpow314 hmul

/-- Immediate `5 / 63` universal polynomial cycle-period corollary (`5 / 63 < 25 / 314`). -/
theorem syracuse_cycle_period_poly_lower_5_63_of_lcm
    (hSmoothLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * N))
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((5 : ℝ) / 63) < (k : ℝ) := by
  have hsharp := syracuse_cycle_period_poly_lower_sharp_of_lcm hSmoothLcm hn hodd hk hcyc
  have hnmin_ge1 : (1 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by
    rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj⟩
    have hodd_j := syracuseIter_odd hodd j
    have hpos_j : 1 ≤ syracuseIter j n₀ := by rcases hodd_j with ⟨m, hm⟩; omega
    rw [← hj]; exact_mod_cast hpos_j
  have hmono := Real.rpow_le_rpow_of_exponent_le hnmin_ge1 (by norm_num : (5 : ℝ) / 63 ≤ 25 / 314)
  linarith

end SmoothRhinEngine

/-!
## 2. Plateau III — Exact 46-Cell Closed-Form Multiplicative-Strip Certificate (`C = 541 / 250 = 2.164`)
-/

section Strip2164

private theorem strictMono_of_step46 {M : ℕ} {p : Fin (M + 1) → ℝ}
    (hstep : ∀ i : Fin M, p i.castSucc < p i.succ) : StrictMono p := by
  intro a b hab
  have hind : ∀ d : ℕ, ∀ (a b : Fin (M + 1)), b.val = a.val + d → 0 < d → p a < p b := by
    intro d
    induction d with
    | zero => intro _ _ _ h0; omega
    | succ d ih =>
      intro a b hEq _
      cases d with
      | zero =>
        have hstep_a := hstep ⟨a.val, by omega⟩
        have hb : (⟨a.val, by omega⟩ : Fin M).succ = b := Fin.ext (by dsimp only [Fin.val_succ]; omega)
        have ha : (⟨a.val, by omega⟩ : Fin M).castSucc = a := Fin.ext rfl
        rwa [ha, hb] at hstep_a
      | succ d' =>
        let c : Fin (M + 1) := ⟨a.val + (d' + 1), by omega⟩
        have hc_val : c.val = a.val + (d' + 1) := rfl
        have h1 : p a < p c := ih a c hc_val (by omega)
        have hstep_c := hstep ⟨c.val, by omega⟩
        have hb : (⟨c.val, by omega⟩ : Fin M).succ = b := Fin.ext (by dsimp only [Fin.val_succ]; omega)
        have hc : (⟨c.val, by omega⟩ : Fin M).castSucc = c := Fin.ext rfl
        rw [hc, hb] at hstep_c
        exact lt_trans h1 hstep_c
  exact hind (b.val - a.val) a b (by omega) (by omega)

private theorem superharmonic_of_cell_ranges46 {M : ℕ}
    (pQ : Fin (M + 1) → ℚ) (v : Fin M → ℝ) (C'Q : ℚ) (C' ρ : ℝ)
    (hC' : (C'Q : ℝ) = C')
    (hpQ0 : pQ ⟨0, Nat.zero_lt_succ M⟩ = 1)
    (hpQM : pQ ⟨M, Nat.lt_succ_self M⟩ = C'Q)
    (hpQ_step : ∀ i : Fin M, pQ i.castSucc < pQ i.succ)
    (uRange dRange : Fin M → Option (Fin M × Fin M))
    (uVal dVal : Fin M → ℝ)
    (hu_none : ∀ i : Fin M, uRange i = none → C'Q ≤ (3 / 2 : ℚ) * pQ i.castSucc)
    (hu_some : ∀ (i lo hi : Fin M), uRange i = some (lo, hi) →
      pQ lo.castSucc ≤ (3 / 2 : ℚ) * pQ i.castSucc ∧
      (C'Q ≤ pQ hi.succ ∨ (3 / 2 : ℚ) * pQ i.succ ≤ pQ hi.succ))
    (hd_none : ∀ i : Fin M, dRange i = none → (3 / 4 : ℚ) * pQ i.succ ≤ 1)
    (hd_some : ∀ (i lo hi : Fin M), dRange i = some (lo, hi) →
      (pQ lo.castSucc ≤ 1 ∨ pQ lo.castSucc ≤ (3 / 4 : ℚ) * pQ i.castSucc) ∧
      (3 / 4 : ℚ) * pQ i.succ ≤ pQ hi.succ)
    (hu_val : ∀ (i lo hi j : Fin M), uRange i = some (lo, hi) →
      lo.val ≤ j.val → j.val ≤ hi.val → v j ≤ uVal i)
    (hd_val : ∀ (i lo hi k : Fin M), dRange i = some (lo, hi) →
      lo.val ≤ k.val → k.val ≤ hi.val → v k ≤ dVal i)
    (hstep_both : ∀ i : Fin M, (uRange i).isSome → (dRange i).isSome → uVal i + dVal i ≤ ρ * v i)
    (hstep_u : ∀ i : Fin M, (uRange i).isSome → uVal i ≤ ρ * v i)
    (hstep_d : ∀ i : Fin M, (dRange i).isSome → dVal i ≤ ρ * v i) :
    ∀ (i : Fin M) (x : ℝ), (pQ i.castSucc : ℝ) ≤ x → x < (pQ i.succ : ℝ) →
      (∀ (ju : Fin M), (pQ ju.castSucc : ℝ) ≤ (3 / 2 : ℝ) * x → (3 / 2 : ℝ) * x < (pQ ju.succ : ℝ) →
        ∀ (jd : Fin M), (pQ jd.castSucc : ℝ) ≤ (3 / 4 : ℝ) * x → (3 / 4 : ℝ) * x < (pQ jd.succ : ℝ) →
          v ju + v jd ≤ ρ * v i) ∧
      (∀ (ju : Fin M), (pQ ju.castSucc : ℝ) ≤ (3 / 2 : ℝ) * x → (3 / 2 : ℝ) * x < (pQ ju.succ : ℝ) →
        (3 / 4 : ℝ) * x < 1 → v ju ≤ ρ * v i) ∧
      (∀ (jd : Fin M), (pQ jd.castSucc : ℝ) ≤ (3 / 4 : ℝ) * x → (3 / 4 : ℝ) * x < (pQ jd.succ : ℝ) →
        C' ≤ (3 / 2 : ℝ) * x → v jd ≤ ρ * v i) := by
  subst hC'
  intro i x hxi_lo hxi_hi
  let p : Fin (M + 1) → ℝ := fun idx => (pQ idx : ℝ)
  have hp_mono : StrictMono p := strictMono_of_step46 (fun j => Rat.cast_lt.mpr (hpQ_step j))
  have hp_le_C' : ∀ j : Fin M, p j.succ ≤ (C'Q : ℝ) := fun j => by
    have h1 : p j.succ ≤ p ⟨M, Nat.lt_succ_self M⟩ := hp_mono.monotone (by
      show j.succ.val ≤ M; have := j.isLt; simp only [Fin.val_succ]; omega)
    simp only [p, hpQM] at h1; exact h1
  have hp_ge_1 : ∀ k : Fin M, (1 : ℝ) ≤ p k.castSucc := fun k => by
    have h1 : p ⟨0, Nat.zero_lt_succ M⟩ ≤ p k.castSucc := hp_mono.monotone (Fin.zero_le _)
    simp only [p, hpQ0, Rat.cast_one] at h1; exact h1
  have hju_bound : ∀ (ju : Fin M), p ju.castSucc ≤ (3 / 2 : ℝ) * x → (3 / 2 : ℝ) * x < p ju.succ →
      (uRange i).isSome ∧ v ju ≤ uVal i := by
    intro ju hlo hhi
    cases huR : uRange i with
    | none =>
      exfalso
      have hC'R : (C'Q : ℝ) ≤ (3 / 2 : ℝ) * p i.castSucc := by
        have := Rat.cast_le (K := ℝ).mpr (hu_none i huR); push_cast at this; exact this
      have hjuC' := hp_le_C' ju; linarith
    | some p_uh =>
      rcases p_uh with ⟨lo, hi⟩
      have hgu := hu_some i lo hi huR
      have hloR : p lo.castSucc ≤ (3 / 2 : ℝ) * p i.castSucc := by
        have := Rat.cast_le (K := ℝ).mpr hgu.1; push_cast at this; exact this
      have hlo_lt : p lo.castSucc < p ju.succ := by linarith
      have hlo_le : lo.val ≤ ju.val := by
        have hlt : lo.castSucc.val < ju.succ.val := hp_mono.lt_iff_lt.mp hlo_lt
        simp only [Fin.val_castSucc, Fin.val_succ] at hlt; omega
      have hhi_lt : p ju.castSucc < p hi.succ := by
        rcases hgu.2 with hC | hU
        · have hR : (C'Q : ℝ) ≤ p hi.succ := Rat.cast_le (K := ℝ).mpr hC
          have hlt1 : (3 / 2 : ℝ) * x < (C'Q : ℝ) := lt_of_lt_of_le hhi (hp_le_C' ju); linarith
        · have hR : (3 / 2 : ℝ) * p i.succ ≤ p hi.succ := by
            have := Rat.cast_le (K := ℝ).mpr hU; push_cast at this; exact this
          linarith
      have hhi_le : ju.val ≤ hi.val := by
        have hlt : ju.castSucc.val < hi.succ.val := hp_mono.lt_iff_lt.mp hhi_lt
        simp only [Fin.val_castSucc, Fin.val_succ] at hlt; omega
      exact ⟨rfl, hu_val i lo hi ju huR hlo_le hhi_le⟩
  have hjd_bound : ∀ (jd : Fin M), p jd.castSucc ≤ (3 / 4 : ℝ) * x → (3 / 4 : ℝ) * x < p jd.succ →
      (dRange i).isSome ∧ v jd ≤ dVal i := by
    intro jd hlo hhi
    cases hdR : dRange i with
    | none =>
      exfalso
      have h1R : (3 / 4 : ℝ) * p i.succ ≤ 1 := by
        have := Rat.cast_le (K := ℝ).mpr (hd_none i hdR); push_cast at this; exact this
      have hjd1 := hp_ge_1 jd; linarith
    | some p_dh =>
      rcases p_dh with ⟨lo, hi⟩
      have hgd := hd_some i lo hi hdR
      have hhiR : (3 / 4 : ℝ) * p i.succ ≤ p hi.succ := by
        have := Rat.cast_le (K := ℝ).mpr hgd.2; push_cast at this; exact this
      have hlo_lt : p lo.castSucc < p jd.succ := by
        rcases hgd.1 with h1 | hD
        · have hR : p lo.castSucc ≤ 1 := by
            have := Rat.cast_le (K := ℝ).mpr h1; push_cast at this; exact this
          have hjd1 := hp_ge_1 jd; linarith
        · have hR : p lo.castSucc ≤ (3 / 4 : ℝ) * p i.castSucc := by
            have := Rat.cast_le (K := ℝ).mpr hD; push_cast at this; exact this
          linarith
      have hlo_le : lo.val ≤ jd.val := by
        have hlt : lo.castSucc.val < jd.succ.val := hp_mono.lt_iff_lt.mp hlo_lt
        simp only [Fin.val_castSucc, Fin.val_succ] at hlt; omega
      have hhi_lt : p jd.castSucc < p hi.succ := by linarith
      have hhi_le : jd.val ≤ hi.val := by
        have hlt : jd.castSucc.val < hi.succ.val := hp_mono.lt_iff_lt.mp hhi_lt
        simp only [Fin.val_castSucc, Fin.val_succ] at hlt; omega
      exact ⟨rfl, hd_val i lo hi jd hdR hlo_le hhi_le⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ju hulo huhi jd hdlo hdhi
    rcases hju_bound ju hulo huhi with ⟨huS, hvu⟩
    rcases hjd_bound jd hdlo hdhi with ⟨hdS, hvd⟩
    linarith [hstep_both i huS hdS]
  · intro ju hulo huhi _
    rcases hju_bound ju hulo huhi with ⟨huS, hvu⟩
    exact le_trans hvu (hstep_u i huS)
  · intro jd hdlo hdhi _
    rcases hjd_bound jd hdlo hdhi with ⟨hdS, hvd⟩
    exact le_trans hvd (hstep_d i hdS)

private theorem nat_succ_le_const_mul_pow46 {q a : ℝ} (hq : 1 < q) (ha_pos : 0 < a)
    (ha_le : a ≤ Real.log q) (r : ℕ) :
    ((r + 1 : ℕ) : ℝ) ≤ (q / ((65 / 24 : ℝ) * a)) * q ^ r := by
  have hq_pos : 0 < q := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq
  have hexp1 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum; linarith
  have h1 : Real.log q * ((r + 1 : ℕ) : ℝ) ≤ Real.exp (Real.log q * ((r + 1 : ℕ) : ℝ) - 1) := by
    linarith [Real.add_one_le_exp (Real.log q * ((r + 1 : ℕ) : ℝ) - 1)]
  have h2 : Real.exp (Real.log q * ((r + 1 : ℕ) : ℝ) - 1) = (q / Real.exp 1) * q ^ r := by
    have harg : Real.log q * ((r + 1 : ℕ) : ℝ) - 1 = (Real.log q - 1) + (r : ℝ) * Real.log q := by
      push_cast; ring
    rw [harg, Real.exp_add, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hq_pos]
  have h3 : ((r + 1 : ℕ) : ℝ) ≤ (q / (Real.exp 1 * Real.log q)) * q ^ r := by
    rw [h2] at h1
    have hdiv := (le_div_iff₀' hlogq_pos).mpr h1
    have hrew : ((q / Real.exp 1) * q ^ r) / Real.log q = (q / (Real.exp 1 * Real.log q)) * q ^ r := by
      field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt hlogq_pos]
    rwa [hrew] at hdiv
  have h4 : q / (Real.exp 1 * Real.log q) ≤ q / ((65 / 24 : ℝ) * a) := by
    apply div_le_div_of_nonneg_left (le_of_lt hq_pos) (by positivity)
    exact mul_le_mul hexp1 ha_le (le_of_lt ha_pos) (le_of_lt (Real.exp_pos 1))
  exact le_trans h3 (mul_le_mul_of_nonneg_right h4 (by positivity))

/-- Exact 47 rational breakpoints partitioning `[1, 197 / 91)` into 46 cells (`Plateau III`). -/
private def p46Q (i : Fin 47) : ℚ :=
  match i.val with
  | 0  => 1
  | 1  => 531441 / 524288
  | 2  => 47871 / 46592
  | 3  => 256 / 243
  | 4  => 2187 / 2048
  | 5  => 197 / 182
  | 6  => 65536 / 59049
  | 7  => 9 / 8
  | 8  => 4782969 / 4194304
  | 9  => 16777216 / 14348907
  | 10 => 32 / 27
  | 11 => 19683 / 16384
  | 12 => 1773 / 1456
  | 13 => 8192 / 6561
  | 14 => 81 / 64
  | 15 => 43046721 / 33554432
  | 16 => 2097152 / 1594323
  | 17 => 4 / 3
  | 18 => 177147 / 131072
  | 19 => 15957 / 11648
  | 20 => 1024 / 729
  | 21 => 729 / 512
  | 22 => 394 / 273
  | 23 => 262144 / 177147
  | 24 => 3 / 2
  | 25 => 1594323 / 1048576
  | 26 => 67108864 / 43046721
  | 27 => 128 / 81
  | 28 => 6561 / 4096
  | 29 => 591 / 364
  | 30 => 32768 / 19683
  | 31 => 27 / 16
  | 32 => 14348907 / 8388608
  | 33 => 8388608 / 4782969
  | 34 => 16 / 9
  | 35 => 59049 / 32768
  | 36 => 5319 / 2912
  | 37 => 4096 / 2187
  | 38 => 243 / 128
  | 39 => 1576 / 819
  | 40 => 1048576 / 531441
  | 41 => 2
  | 42 => 531441 / 262144
  | 43 => 47871 / 23296
  | 44 => 512 / 243
  | 45 => 2187 / 1024
  | _  => 197 / 91

private def a46Exp (i : Fin 46) : ℕ :=
  match i.val with
  | 0  => 4 | 1  => 2 | 2  => 1 | 3  => 0 | 4  => 3 | 5  => 2 | 6  => 1 | 7  => 4
  | 8  => 2 | 9  => 1 | 10 => 0 | 11 => 3 | 12 => 2 | 13 => 1 | 14 => 4 | 15 => 2
  | 16 => 1 | 17 => 0 | 18 => 3 | 19 => 2 | 20 => 1 | 21 => 4 | 22 => 2 | 23 => 1
  | 24 => 4 | 25 => 2 | 26 => 1 | 27 => 0 | 28 => 3 | 29 => 2 | 30 => 1 | 31 => 4
  | 32 => 2 | 33 => 1 | 34 => 0 | 35 => 3 | 36 => 2 | 37 => 1 | 38 => 4 | 39 => 2
  | 40 => 1 | 41 => 4 | 42 => 2 | 43 => 1 | 44 => 0 | _  => 3

private def b46Exp (i : Fin 46) : ℕ :=
  match i.val with
  | 0  => 0  | 1  => 12 | 2  => 24 | 3  => 36 | 4  => 7  | 5  => 19 | 6  => 31 | 7  => 2
  | 8  => 14 | 9  => 26 | 10 => 38 | 11 => 9  | 12 => 21 | 13 => 33 | 14 => 4  | 15 => 16
  | 16 => 28 | 17 => 40 | 18 => 11 | 19 => 23 | 20 => 35 | 21 => 6  | 22 => 18 | 23 => 30
  | 24 => 1  | 25 => 13 | 26 => 25 | 27 => 37 | 28 => 8  | 29 => 20 | 30 => 32 | 31 => 3
  | 32 => 15 | 33 => 27 | 34 => 39 | 35 => 10 | 36 => 22 | 37 => 34 | 38 => 5  | 39 => 17
  | 40 => 29 | 41 => 0  | 42 => 12 | 43 => 24 | 44 => 36 | _  => 7

private def u46Range (i : Fin 46) : Option (Fin 46 × Fin 46) :=
  match i.val with
  | 0  => some (24, 24) | 1  => some (25, 25) | 2  => some (25, 26) | 3  => some (27, 27)
  | 4  => some (28, 28) | 5  => some (29, 29) | 6  => some (30, 30) | 7  => some (31, 31)
  | 8  => some (32, 32) | 9  => some (33, 33) | 10 => some (34, 34) | 11 => some (35, 35)
  | 12 => some (36, 36) | 13 => some (37, 37) | 14 => some (38, 39) | 15 => some (39, 39)
  | 16 => some (40, 40) | 17 => some (41, 41) | 18 => some (42, 42) | 19 => some (43, 43)
  | 20 => some (44, 44) | 21 => some (45, 45)
  | _  => none

private def d46Range (i : Fin 46) : Option (Fin 46 × Fin 46) :=
  match i.val with
  | 17 => some (0, 0)   | 18 => some (1, 1)   | 19 => some (2, 2)   | 20 => some (3, 3)
  | 21 => some (4, 4)   | 22 => some (5, 5)   | 23 => some (6, 6)   | 24 => some (7, 7)
  | 25 => some (8, 8)   | 26 => some (9, 9)   | 27 => some (10, 10) | 28 => some (11, 11)
  | 29 => some (12, 12) | 30 => some (13, 13) | 31 => some (14, 14) | 32 => some (15, 15)
  | 33 => some (16, 16) | 34 => some (17, 17) | 35 => some (18, 18) | 36 => some (19, 19)
  | 37 => some (20, 20) | 38 => some (21, 21) | 39 => some (22, 22) | 40 => some (23, 23)
  | 41 => some (24, 24) | 42 => some (25, 25) | 43 => some (25, 26) | 44 => some (27, 27)
  | 45 => some (28, 28)
  | _  => none

private theorem p46Q_step : ∀ i : Fin 46, p46Q i.castSucc < p46Q i.succ := by
  intro i; fin_cases i <;> norm_num [p46Q]

private theorem u46_none : ∀ i : Fin 46, u46Range i = none → (197 / 91 : ℚ) ≤ (3 / 2 : ℚ) * p46Q i.castSucc := by
  intro i h; fin_cases i <;> simp [u46Range] at h <;> norm_num [p46Q]

private theorem u46_some : ∀ (i lo hi : Fin 46), u46Range i = some (lo, hi) →
    p46Q lo.castSucc ≤ (3 / 2 : ℚ) * p46Q i.castSucc ∧
    ((197 / 91 : ℚ) ≤ p46Q hi.succ ∨ (3 / 2 : ℚ) * p46Q i.succ ≤ p46Q hi.succ) := by
  intro i lo hi h; fin_cases i <;> simp [u46Range] at h <;> rcases h with ⟨rfl, rfl⟩ <;> norm_num [p46Q]

private theorem d46_none : ∀ i : Fin 46, d46Range i = none → (3 / 4 : ℚ) * p46Q i.succ ≤ 1 := by
  intro i h; fin_cases i <;> simp [d46Range] at h <;> norm_num [p46Q]

private theorem d46Range_none_lt17 : ∀ i : Fin 46, i.val < 17 → d46Range i = none := by
  decide

private theorem d46_some_lo : ∀ (i lo hi : Fin 46), 17 ≤ i.val → i.val < 27 → d46Range i = some (lo, hi) →
    (p46Q lo.castSucc ≤ 1 ∨ p46Q lo.castSucc ≤ (3 / 4 : ℚ) * p46Q i.castSucc) ∧
    (3 / 4 : ℚ) * p46Q i.succ ≤ p46Q hi.succ := by
  intro i lo hi hge hlt h
  fin_cases i <;> first
    | exact absurd hge (by decide)
    | exact absurd hlt (by decide)
    | (simp [d46Range] at h; rcases h with ⟨rfl, rfl⟩; norm_num [p46Q])

private theorem d46_some_mid : ∀ (i lo hi : Fin 46), 27 ≤ i.val → i.val < 37 → d46Range i = some (lo, hi) →
    (p46Q lo.castSucc ≤ 1 ∨ p46Q lo.castSucc ≤ (3 / 4 : ℚ) * p46Q i.castSucc) ∧
    (3 / 4 : ℚ) * p46Q i.succ ≤ p46Q hi.succ := by
  intro i lo hi hge hlt h
  fin_cases i <;> first
    | exact absurd hge (by decide)
    | exact absurd hlt (by decide)
    | (simp [d46Range] at h; rcases h with ⟨rfl, rfl⟩; norm_num [p46Q])

private theorem d46_some_hi : ∀ (i lo hi : Fin 46), 37 ≤ i.val → d46Range i = some (lo, hi) →
    (p46Q lo.castSucc ≤ 1 ∨ p46Q lo.castSucc ≤ (3 / 4 : ℚ) * p46Q i.castSucc) ∧
    (3 / 4 : ℚ) * p46Q i.succ ≤ p46Q hi.succ := by
  intro i lo hi hge h
  fin_cases i <;> first
    | exact absurd hge (by decide)
    | (simp [d46Range] at h; rcases h with ⟨rfl, rfl⟩; norm_num [p46Q])

private theorem d46_some : ∀ (i lo hi : Fin 46), d46Range i = some (lo, hi) →
    (p46Q lo.castSucc ≤ 1 ∨ p46Q lo.castSucc ≤ (3 / 4 : ℚ) * p46Q i.castSucc) ∧
    (3 / 4 : ℚ) * p46Q i.succ ≤ p46Q hi.succ := by
  intro i lo hi h
  by_cases h17 : i.val < 17
  · rw [d46Range_none_lt17 i h17] at h; cases h
  · by_cases h27 : i.val < 27
    · exact d46_some_lo i lo hi (by omega) h27 h
    · by_cases h37 : i.val < 37
      · exact d46_some_mid i lo hi (by omega) h37 h
      · exact d46_some_hi i lo hi (by omega) h

private theorem u46_check : ∀ (i lo hi : Fin 46), u46Range i = some (lo, hi) →
    lo = hi ∨ (i = 2 ∧ lo = 25 ∧ hi = 26) ∨ (i = 14 ∧ lo = 38 ∧ hi = 39) := by
  intro i lo hi h; fin_cases i <;> simp [u46Range] at h <;> rcases h with ⟨rfl, rfl⟩ <;> decide

private theorem d46_check : ∀ (i lo hi : Fin 46), d46Range i = some (lo, hi) →
    lo = hi ∨ (i = 43 ∧ lo = 25 ∧ hi = 26) := by
  intro i lo hi h; fin_cases i <;> simp [d46Range] at h <;> rcases h with ⟨rfl, rfl⟩ <;> decide

private theorem both46_only : ∀ i : Fin 46, (u46Range i).isSome → (d46Range i).isSome →
    i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 := by
  decide

private theorem a46_b46_lb : ∀ i : Fin 46,
    (a46Exp i = 0 ∧ 36 ≤ b46Exp i) ∨
    (a46Exp i = 1 ∧ 24 ≤ b46Exp i) ∨
    (a46Exp i = 2 ∧ 12 ≤ b46Exp i) ∨
    (a46Exp i = 3 ∧ 7 ≤ b46Exp i) ∨
    (a46Exp i = 4) := by
  decide

private theorem u46_exp_step : ∀ (i lo hi : Fin 46),
    i ≠ 17 → i ≠ 18 → i ≠ 19 → i ≠ 20 → i ≠ 21 → u46Range i = some (lo, hi) →
    let tgt : Fin 46 := if lo = hi then lo else if i = 2 then 26 else 38
    a46Exp tgt = a46Exp i ∧ b46Exp tgt = b46Exp i + 1 := by
  intro i lo hi h17 h18 h19 h20 h21 h
  fin_cases i <;> simp [u46Range] at h
  all_goals first | exact absurd rfl h17 | exact absurd rfl h18 | exact absurd rfl h19
                  | exact absurd rfl h20 | exact absurd rfl h21
                  | (rcases h with ⟨rfl, rfl⟩; decide)

private theorem d46_exp_step : ∀ (i lo hi : Fin 46),
    i ≠ 17 → i ≠ 18 → i ≠ 19 → i ≠ 20 → i ≠ 21 → d46Range i = some (lo, hi) →
    let tgt : Fin 46 := if lo = hi then lo else 26
    a46Exp tgt = a46Exp i ∧ b46Exp tgt = b46Exp i + 1 := by
  intro i lo hi h17 h18 h19 h20 h21 h
  fin_cases i <;> simp [d46Range] at h
  all_goals first | exact absurd rfl h17 | exact absurd rfl h18 | exact absurd rfl h19
                  | exact absurd rfl h20 | exact absurd rfl h21
                  | (rcases h with ⟨rfl, rfl⟩; decide)

/-- **46-Cell Plateau III Strip Word Bound**:
for EVERY `r : ℕ`, `(validStripWords (197 / 91 : ℝ) r).card ≤ (r + 1) * 3 * (10883 / 10000) ^ r`. -/
private theorem validStripWords_197_91_card_le (r : ℕ) :
    ((validStripWords (197 / 91 : ℝ) r).card : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * 3 * (10883 / 10000 : ℝ) ^ r := by
  let ρ : ℝ := 10883 / 10000
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; norm_num
  have hρ_ge1 : 1 ≤ ρ := by dsimp only [ρ]; norm_num
  have hden_pos : 0 < 4 * ρ ^ 12 := by positivity
  have hρ5 : ρ ^ 5 ≤ 2 := by dsimp only [ρ]; norm_num
  have hρ5_lo : (4 : ℝ) ≤ 3 * ρ ^ 5 := by dsimp only [ρ]; norm_num
  have hρ12_lo : (2 : ℝ) ≤ ρ ^ 12 := by dsimp only [ρ]; norm_num
  have hρ12_hi : ρ ^ 12 ≤ 4 := by dsimp only [ρ]; norm_num
  have hρ24_lo : (4 : ℝ) ≤ ρ ^ 24 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (ρ ^ 12) ^ 2 := pow_le_pow_left₀ (by norm_num) hρ12_lo 2
      _ = ρ ^ 24 := by ring
  have hρ41 : (32 : ℝ) ≤ ρ ^ 41 := by
    have hnat : 32 * 10000 ^ 41 ≤ 10883 ^ 41 := Nat.le_of_ble_eq_true rfl
    have hR : ((32 * 10000 ^ 41 : ℕ) : ℝ) ≤ ((10883 ^ 41 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hR
    dsimp only [ρ]; rw [div_pow, le_div_iff₀ (by positivity)]; exact hR
  let w : Fin 46 → ℝ := fun i => (2 : ℝ) ^ (a46Exp i) * ρ ^ (b46Exp i)
  let v : Fin 46 → ℝ := fun i => w i / (4 * ρ ^ 12)
  have hw_ge_min : ∀ i : Fin 46, 4 * ρ ^ 12 ≤ w i := by
    intro i
    rcases a46_b46_lb i with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ha
    · dsimp only [w]; rw [ha, pow_zero, one_mul]
      calc 4 * ρ ^ 12 ≤ ρ ^ 24 * ρ ^ 12 := mul_le_mul_of_nonneg_right hρ24_lo (by positivity)
        _ = ρ ^ 36 := by ring
        _ ≤ ρ ^ b46Exp i := pow_le_pow_right₀ hρ_ge1 hb
    · dsimp only [w]; rw [ha, pow_one]
      calc 4 * ρ ^ 12 = 2 * (2 * ρ ^ 12) := by ring
        _ ≤ 2 * (ρ ^ 12 * ρ ^ 12) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ12_lo (by positivity)) (by norm_num)
        _ = 2 * ρ ^ 24 := by ring
        _ ≤ 2 * ρ ^ b46Exp i := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ_ge1 hb) (by norm_num)
    · dsimp only [w]; rw [ha]
      have h1 := pow_le_pow_right₀ hρ_ge1 hb
      have : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [this]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    · dsimp only [w]; rw [ha]
      calc 4 * ρ ^ 12 = 4 * (ρ ^ 5 * ρ ^ 7) := by ring
        _ ≤ 4 * (2 * ρ ^ 7) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ5 (by positivity)) (by norm_num)
        _ = (2 : ℝ) ^ 3 * ρ ^ 7 := by ring
        _ ≤ (2 : ℝ) ^ 3 * ρ ^ b46Exp i := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ_ge1 hb) (by norm_num)
    · dsimp only [w]; rw [ha]
      have hb0 : 1 ≤ ρ ^ b46Exp i := one_le_pow₀ hρ_ge1
      calc 4 * ρ ^ 12 ≤ 4 * 4 := mul_le_mul_of_nonneg_left hρ12_hi (by norm_num)
        _ = (2 : ℝ) ^ 4 * 1 := by norm_num
        _ ≤ (2 : ℝ) ^ 4 * ρ ^ b46Exp i := mul_le_mul_of_nonneg_left hb0 (by norm_num)
  have hv1 : ∀ i : Fin 46, 1 ≤ v i := fun i => (one_le_div hden_pos).mpr (hw_ge_min i)
  have hv_nn : ∀ i : Fin 46, 0 ≤ v i := fun i => by linarith [hv1 i]
  have hw_step : ∀ i j : Fin 46, a46Exp j = a46Exp i → b46Exp j = b46Exp i + 1 → v j = ρ * v i := by
    intro i j ha hb; dsimp only [v, w]; rw [ha, hb, pow_succ']; ring
  -- Multi-child comparisons: `w 25 ≤ w 26` (`2 ≤ ρ^12`) and `w 39 ≤ w 38` (`ρ^12 ≤ 4`)!
  have hw25_le_26 : w 25 ≤ w 26 := by
    change (2 : ℝ) ^ (a46Exp 25) * ρ ^ (b46Exp 25) ≤ (2 : ℝ) ^ (a46Exp 26) * ρ ^ (b46Exp 26)
    have ha25 : a46Exp 25 = 2 := by decide
    have hb25 : b46Exp 25 = 13 := by decide
    have ha26 : a46Exp 26 = 1 := by decide
    have hb26 : b46Exp 26 = 25 := by decide
    rw [ha25, hb25, ha26, hb26]
    calc (2 : ℝ) ^ 2 * ρ ^ 13 = 2 * (2 * ρ ^ 13) := by ring
      _ ≤ 2 * (ρ ^ 12 * ρ ^ 13) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ12_lo (by positivity)) (by norm_num)
      _ = (2 : ℝ) ^ 1 * ρ ^ 25 := by ring
  have hw39_le_38 : w 39 ≤ w 38 := by
    change (2 : ℝ) ^ (a46Exp 39) * ρ ^ (b46Exp 39) ≤ (2 : ℝ) ^ (a46Exp 38) * ρ ^ (b46Exp 38)
    have ha39 : a46Exp 39 = 2 := by decide
    have hb39 : b46Exp 39 = 17 := by decide
    have ha38 : a46Exp 38 = 4 := by decide
    have hb38 : b46Exp 38 = 5 := by decide
    rw [ha39, hb39, ha38, hb38]
    calc (2 : ℝ) ^ 2 * ρ ^ 17 = 4 * (ρ ^ 12 * ρ ^ 5) := by ring
      _ ≤ 4 * (4 * ρ ^ 5) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρ12_hi (by positivity)) (by norm_num)
      _ = (2 : ℝ) ^ 4 * ρ ^ 5 := by ring
  let uVal : Fin 46 → ℝ := fun i =>
    match u46Range i with
    | none => 0
    | some (lo, hi) => if lo = hi then v lo else if i = 2 then v 26 else v 38
  let dVal : Fin 46 → ℝ := fun i =>
    match d46Range i with
    | none => 0
    | some (lo, hi) => if lo = hi then v lo else v 26
  have huVal_nn : ∀ i : Fin 46, 0 ≤ uVal i := fun i => by
    dsimp only [uVal]
    cases u46Range i with
    | none => exact le_rfl
    | some p => rcases p with ⟨lo, hi⟩; dsimp only; split_ifs <;> exact hv_nn _
  have hdVal_nn : ∀ i : Fin 46, 0 ≤ dVal i := fun i => by
    dsimp only [dVal]
    cases d46Range i with
    | none => exact le_rfl
    | some p => rcases p with ⟨lo, hi⟩; dsimp only; split_ifs <;> exact hv_nn _
  have hu_val : ∀ (i lo hi j : Fin 46), u46Range i = some (lo, hi) →
      lo.val ≤ j.val → j.val ≤ hi.val → v j ≤ uVal i := by
    intro i lo hi j huR h1 h2
    dsimp only [uVal]; rw [huR]
    rcases u46_check i lo hi huR with rfl | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hj : j = lo := Fin.ext (le_antisymm h2 h1)
      subst hj; simp
    · simp only [show (25 : Fin 46) ≠ (26 : Fin 46) by decide, ↓reduceIte]
      have h2526 : ∀ j : Fin 46, 25 ≤ j.val → j.val ≤ 26 → j = 25 ∨ j = 26 := by decide
      rcases h2526 j h1 h2 with rfl | rfl
      · exact div_le_div_of_nonneg_right hw25_le_26 (le_of_lt hden_pos)
      · exact le_rfl
    · simp only [show (38 : Fin 46) ≠ (39 : Fin 46) by decide,
        show (14 : Fin 46) ≠ (2 : Fin 46) by decide, ↓reduceIte]
      have h3839 : ∀ j : Fin 46, 38 ≤ j.val → j.val ≤ 39 → j = 38 ∨ j = 39 := by decide
      rcases h3839 j h1 h2 with rfl | rfl
      · exact le_rfl
      · exact div_le_div_of_nonneg_right hw39_le_38 (le_of_lt hden_pos)
  have hd_val : ∀ (i lo hi k : Fin 46), d46Range i = some (lo, hi) →
      lo.val ≤ k.val → k.val ≤ hi.val → v k ≤ dVal i := by
    intro i lo hi k hdR h1 h2
    dsimp only [dVal]; rw [hdR]
    rcases d46_check i lo hi hdR with rfl | ⟨rfl, rfl, rfl⟩
    · have hk : k = lo := Fin.ext (le_antisymm h2 h1)
      subst hk; simp
    · simp only [show (25 : Fin 46) ≠ (26 : Fin 46) by decide, ↓reduceIte]
      have h2526 : ∀ k : Fin 46, 25 ≤ k.val → k.val ≤ 26 → k = 25 ∨ k = 26 := by decide
      rcases h2526 k h1 h2 with rfl | rfl
      · exact div_le_div_of_nonneg_right hw25_le_26 (le_of_lt hden_pos)
      · exact le_rfl
  have hstep_both : ∀ i : Fin 46, (u46Range i).isSome → (d46Range i).isSome →
      uVal i + dVal i ≤ ρ * v i := by
    intro i hu hd
    rcases both46_only i hu hd with rfl | rfl | rfl | rfl | rfl
    · -- Cell 17: `v 41 + v 0 = (16 + 16) / (4 ρ^12) = 32 / (4 ρ^12) ≤ ρ^41 / (4 ρ^12) = ρ * v 17`!
      change (if (41 : Fin 46) = 41 then v 41 else if (17 : Fin 46) = 2 then v 26 else v 38) +
        (if (0 : Fin 46) = 0 then v 0 else v 26) ≤ ρ * v 17
      simp only [↓reduceIte, v, w]
      have ha41 : a46Exp 41 = 4 := by decide
      have hb41 : b46Exp 41 = 0 := by decide
      have ha0 : a46Exp 0 = 4 := by decide
      have hb0 : b46Exp 0 = 0 := by decide
      have ha17 : a46Exp 17 = 0 := by decide
      have hb17 : b46Exp 17 = 40 := by decide
      rw [ha41, hb41, ha0, hb0, ha17, hb17, ← add_div, mul_div_assoc']
      apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
      have h1 : (2 : ℝ) ^ 4 * ρ ^ 0 + (2 : ℝ) ^ 4 * ρ ^ 0 = 32 := by ring
      have h2 : ρ * ((2 : ℝ) ^ 0 * ρ ^ 40) = ρ ^ 41 := by ring
      rw [h1, h2]; exact hρ41
    · -- Cell 18: `v 42 + v 1 = ρ * v 18` (EXACT!)
      change (if (42 : Fin 46) = 42 then v 42 else if (18 : Fin 46) = 2 then v 26 else v 38) +
        (if (1 : Fin 46) = 1 then v 1 else v 26) ≤ ρ * v 18
      simp only [↓reduceIte, v, w]
      have ha42 : a46Exp 42 = 2 := by decide
      have hb42 : b46Exp 42 = 12 := by decide
      have ha1 : a46Exp 1 = 2 := by decide
      have hb1 : b46Exp 1 = 12 := by decide
      have ha18 : a46Exp 18 = 3 := by decide
      have hb18 : b46Exp 18 = 11 := by decide
      rw [ha42, hb42, ha1, hb1, ha18, hb18]; ring_nf; exact le_rfl
    · -- Cell 19: `v 43 + v 2 = ρ * v 19` (EXACT!)
      change (if (43 : Fin 46) = 43 then v 43 else if (19 : Fin 46) = 2 then v 26 else v 38) +
        (if (2 : Fin 46) = 2 then v 2 else v 26) ≤ ρ * v 19
      simp only [↓reduceIte, v, w]
      have ha43 : a46Exp 43 = 1 := by decide
      have hb43 : b46Exp 43 = 24 := by decide
      have ha2 : a46Exp 2 = 1 := by decide
      have hb2 : b46Exp 2 = 24 := by decide
      have ha19 : a46Exp 19 = 2 := by decide
      have hb19 : b46Exp 19 = 23 := by decide
      rw [ha43, hb43, ha2, hb2, ha19, hb19]; ring_nf; exact le_rfl
    · -- Cell 20: `v 44 + v 3 = ρ * v 20` (EXACT!)
      change (if (44 : Fin 46) = 44 then v 44 else if (20 : Fin 46) = 2 then v 26 else v 38) +
        (if (3 : Fin 46) = 3 then v 3 else v 26) ≤ ρ * v 20
      simp only [↓reduceIte, v, w]
      have ha44 : a46Exp 44 = 0 := by decide
      have hb44 : b46Exp 44 = 36 := by decide
      have ha3 : a46Exp 3 = 0 := by decide
      have hb3 : b46Exp 3 = 36 := by decide
      have ha20 : a46Exp 20 = 1 := by decide
      have hb20 : b46Exp 20 = 35 := by decide
      rw [ha44, hb44, ha3, hb3, ha20, hb20]; ring_nf; exact le_rfl
    · -- Cell 21: `v 45 + v 4 = ρ * v 21` (EXACT!)
      change (if (45 : Fin 46) = 45 then v 45 else if (21 : Fin 46) = 2 then v 26 else v 38) +
        (if (4 : Fin 46) = 4 then v 4 else v 26) ≤ ρ * v 21
      simp only [↓reduceIte, v, w]
      have ha45 : a46Exp 45 = 3 := by decide
      have hb45 : b46Exp 45 = 7 := by decide
      have ha4 : a46Exp 4 = 3 := by decide
      have hb4 : b46Exp 4 = 7 := by decide
      have ha21 : a46Exp 21 = 4 := by decide
      have hb21 : b46Exp 21 = 6 := by decide
      rw [ha45, hb45, ha4, hb4, ha21, hb21]; ring_nf; exact le_rfl
  have hstep_u : ∀ i : Fin 46, (u46Range i).isSome → uVal i ≤ ρ * v i := by
    intro i hu
    by_cases hbr : i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21
    · have hd : (d46Range i).isSome := by rcases hbr with rfl | rfl | rfl | rfl | rfl <;> decide
      linarith [hstep_both i hu hd, hdVal_nn i]
    · push Not at hbr
      dsimp only [uVal]
      cases huR : u46Range i with
      | none => simp [huR] at hu
      | some p_uh =>
        rcases p_uh with ⟨lo, hi⟩
        have he := u46_exp_step i lo hi hbr.1 hbr.2.1 hbr.2.2.1 hbr.2.2.2.1 hbr.2.2.2.2 huR
        by_cases hEq : lo = hi
        · subst hEq; simp only [↓reduceIte] at he ⊢; exact le_of_eq (hw_step i lo he.1 he.2)
        · by_cases h2 : i = 2
          · subst h2; simp only [hEq, ↓reduceIte] at he ⊢; exact le_of_eq (hw_step 2 26 he.1 he.2)
          · simp only [hEq, h2, ↓reduceIte] at he ⊢; exact le_of_eq (hw_step i 38 he.1 he.2)
  have hstep_d : ∀ i : Fin 46, (d46Range i).isSome → dVal i ≤ ρ * v i := by
    intro i hd
    by_cases hbr : i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21
    · have hu : (u46Range i).isSome := by rcases hbr with rfl | rfl | rfl | rfl | rfl <;> decide
      linarith [hstep_both i hu hd, huVal_nn i]
    · push Not at hbr
      dsimp only [dVal]
      cases hdR : d46Range i with
      | none => simp [hdR] at hd
      | some p_dh =>
        rcases p_dh with ⟨lo, hi⟩
        have he := d46_exp_step i lo hi hbr.1 hbr.2.1 hbr.2.2.1 hbr.2.2.2.1 hbr.2.2.2.2 hdR
        by_cases hEq : lo = hi
        · subst hEq; simp only [↓reduceIte] at he ⊢; exact le_of_eq (hw_step i lo he.1 he.2)
        · simp only [hEq, ↓reduceIte] at he ⊢; exact le_of_eq (hw_step i 26 he.1 he.2)
  have hsuper := superharmonic_of_cell_ranges46 p46Q v (197 / 91 : ℚ) (197 / 91 : ℝ) ρ (by norm_num)
    rfl rfl p46Q_step u46Range d46Range uVal dVal u46_none u46_some d46_none d46_some
    hu_val hd_val hstep_both hstep_u hstep_d
  have hmain := validStripWords_card_le (M := 46) (by decide)
    (p := fun idx => (p46Q idx : ℝ)) (v := v) (C' := (197 / 91 : ℝ)) (ρ := ρ)
    (by simp [p46Q]) (by simp [p46Q]) (fun i => Rat.cast_lt.mpr (p46Q_step i))
    hρ_pos hv1 hsuper (i₁ := 29)
    (by norm_num [p46Q]) (by norm_num [p46Q])
    (by
      change ρ ≤ (2 : ℝ) ^ (a46Exp 29) * ρ ^ (b46Exp 29) / (4 * ρ ^ 12)
      have ha29 : a46Exp 29 = 2 := by decide
      have hb29 : b46Exp 29 = 20 := by decide
      rw [ha29, hb29, le_div_iff₀ hden_pos]
      have h1 : ρ * (4 * ρ ^ 12) = 4 * ρ ^ 13 := by ring
      have h2 : (2 : ℝ) ^ 2 * ρ ^ 20 = 4 * ρ ^ 20 := by norm_num
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ_ge1 (by decide)) (by norm_num))
    r
  have hvprod : v ⟨0, by decide⟩ * (v 29 / ρ) ≤ 3 := by
    change ((2 : ℝ) ^ (a46Exp ⟨0, by decide⟩) * ρ ^ (b46Exp ⟨0, by decide⟩) / (4 * ρ ^ 12)) *
        (((2 : ℝ) ^ (a46Exp 29) * ρ ^ (b46Exp 29) / (4 * ρ ^ 12)) / ρ) ≤ 3
    have ha0 : a46Exp ⟨0, by decide⟩ = 4 := by decide
    have hb0 : b46Exp ⟨0, by decide⟩ = 0 := by decide
    have ha29 : a46Exp 29 = 2 := by decide
    have hb29 : b46Exp 29 = 20 := by decide
    rw [ha0, hb0, ha29, hb29]
    have hrew : ((2 : ℝ) ^ 4 * ρ ^ 0 / (4 * ρ ^ 12)) *
        (((2 : ℝ) ^ 2 * ρ ^ 20 / (4 * ρ ^ 12)) / ρ) = 4 / ρ ^ 5 := by
      field_simp [ne_of_gt hρ_pos, ne_of_gt hden_pos]; ring
    rw [hrew, div_le_iff₀ (by positivity)]
    exact hρ5_lo
  calc
    ((validStripWords (197 / 91 : ℝ) r).card : ℝ)
        ≤ ((r + 1 : ℕ) : ℝ) * (v ⟨0, by decide⟩ * (v 29 / ρ)) * ρ ^ r := hmain
    _ ≤ ((r + 1 : ℕ) : ℝ) * 3 * ρ ^ r := by
          have := mul_le_mul_of_nonneg_left hvprod (Nat.cast_nonneg (r + 1))
          exact mul_le_mul_of_nonneg_right this (by positivity)

/-- **Plateau III Exact Multiplicative-Strip Bound (`C = 541 / 250 = 2.164 < 3^{19} / 2^{29}`)**:
every primitive nontrivial odd Syracuse cycle with `250 * syrCycleMax n₀ k ≤ 541 * syrCycleMin n₀ k`
has `r ≥ 1` with `3^(r - 1) ≤ nmin`, `3^r ≤ 2 * nmin`, and
`(k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * 3 * (10883 / 10000 : ℝ) ^ r`. -/
theorem syracuse_cycle_strip_2164_exact {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : 250 * syrCycleMax n₀ k ≤ 541 * syrCycleMin n₀ k) :
    ∃ r : ℕ, 1 ≤ r ∧ 3 ^ (r - 1) ≤ syrCycleMin n₀ k ∧ 3 ^ r ≤ 2 * syrCycleMin n₀ k ∧
      (k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * 3 * (10883 / 10000 : ℝ) ^ r := by
  have hampR : (syrCycleMax n₀ k : ℝ) ≤ (541 / 250 : ℝ) * (syrCycleMin n₀ k : ℝ) := by
    have hR : 250 * (syrCycleMax n₀ k : ℝ) ≤ 541 * (syrCycleMin n₀ k : ℝ) := by exact_mod_cast hamp
    linarith
  obtain ⟨r, hr1, h3prev, h3le, hk_le⟩ := syracuse_cycle_period_le_validStripWords
    (C := 541 / 250) (C' := 197 / 91) hn hodd hk hcyc hprim (by norm_num) hampR (by norm_num)
  refine ⟨r, hr1, h3prev, h3le, ?_⟩
  exact le_trans (by exact_mod_cast hk_le) (validStripWords_197_91_card_le r)

/-- **Plateau III Pure-Power Period Law (`C = 541 / 250 = 2.164 < 3^{19} / 2^{29}`)**:
every primitive nontrivial odd Syracuse cycle with `250 * syrCycleMax n₀ k ≤ 541 * syrCycleMin n₀ k`
satisfies `(k : ℝ) ≤ 13000 * (syrCycleMin n₀ k : ℝ) ^ (Real.log ((2721 : ℝ) / 2500) / Real.log 3)`! -/
theorem syracuse_cycle_strip_2164_period_le {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : 250 * syrCycleMax n₀ k ≤ 541 * syrCycleMin n₀ k) :
    (k : ℝ) ≤ 13000 * (syrCycleMin n₀ k : ℝ) ^ (Real.log ((2721 : ℝ) / 2500) / Real.log 3) := by
  set nmin := syrCycleMin n₀ k
  obtain ⟨r, _, _, h3le, hk_le⟩ := syracuse_cycle_strip_2164_exact hn hodd hk hcyc hprim hamp
  have hlog_q : (1 / 10884 : ℝ) ≤ Real.log ((10884 : ℝ) / 10883) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10883 / 10884)
    rw [show Real.log ((10883 : ℝ) / 10884) = -Real.log ((10884 : ℝ) / 10883) by
      rw [← Real.log_inv]; norm_num] at h
    linarith
  have hsucc := nat_succ_le_const_mul_pow46 (q := 10884 / 10883) (a := 1 / 10884)
    (by norm_num) (by norm_num) hlog_q r
  have hconst4020 : ((10884 / 10883 : ℝ) / ((65 / 24 : ℝ) * (1 / 10884 : ℝ))) ≤ 4020 := by norm_num
  have hk_12060 : (k : ℝ) ≤ 12060 * ((2721 / 2500 : ℝ) ^ r) := by
    have hr_le : ((r + 1 : ℕ) : ℝ) ≤ 4020 * (10884 / 10883 : ℝ) ^ r :=
      le_trans hsucc (mul_le_mul_of_nonneg_right hconst4020 (by positivity))
    calc
      (k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * 3 * (10883 / 10000 : ℝ) ^ r := hk_le
      _ ≤ (4020 * (10884 / 10883 : ℝ) ^ r) * 3 * (10883 / 10000 : ℝ) ^ r := by
            have := mul_le_mul_of_nonneg_right hr_le (by norm_num : (0 : ℝ) ≤ 3)
            exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = 12060 * ((10884 / 10883 : ℝ) * (10883 / 10000 : ℝ)) ^ r := by rw [mul_pow]; ring
      _ = 12060 * ((2721 / 2500 : ℝ) ^ r) := by congr 2; norm_num
  have h2721_eq : ((2721 / 2500 : ℝ) ^ r) =
      ((3 : ℝ) ^ r) ^ (Real.log ((2721 : ℝ) / 2500) / Real.log 3) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2721 / 2500),
      Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ r), Real.log_pow]
    congr 1; field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  have h3r_R : (3 : ℝ) ^ r ≤ 2 * (nmin : ℝ) := by exact_mod_cast h3le
  have hpow_le : ((2721 / 2500 : ℝ) ^ r) ≤
      (2 * (nmin : ℝ)) ^ (Real.log ((2721 : ℝ) / 2500) / Real.log 3) := by
    rw [h2721_eq]
    exact Real.rpow_le_rpow (by positivity) h3r_R
      (div_nonneg (Real.log_nonneg (by norm_num)) (le_of_lt (Real.log_pos (by norm_num))))
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hpow_le
  have h2exp : (2 : ℝ) ^ (Real.log ((2721 : ℝ) / 2500) / Real.log 3) ≤ 13000 / 12060 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog_c : (940 / 13000 : ℝ) ≤ Real.log ((13000 : ℝ) / 12060) := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12060 / 13000)
      rw [show Real.log ((12060 : ℝ) / 13000) = -Real.log ((13000 : ℝ) / 12060) by
        rw [← Real.log_inv]; norm_num] at h
      linarith
    have hlog2_le : Real.log 2 < 7 / 10 := by
      have h := log2_lt_hi; unfold log2NumHi at h; norm_num at h; linarith
    have hlog3_ge : (109 / 100 : ℝ) < Real.log 3 := by
      have h := log3_gt_lo; unfold log3NumLo at h; norm_num at h; linarith
    have h1 : Real.log ((2721 : ℝ) / 2500) ≤ 221 / 2500 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2721 / 2500)]
    have h2 : Real.log 2 * Real.log ((2721 : ℝ) / 2500) ≤ (7 / 10 : ℝ) * (221 / 2500) :=
      mul_le_mul (le_of_lt hlog2_le) h1 (Real.log_nonneg (by norm_num)) (by norm_num)
    have h3 : Real.log 2 * (Real.log ((2721 : ℝ) / 2500) / Real.log 3) ≤ Real.log ((13000 : ℝ) / 12060) := by
      have hdiv : Real.log 2 * (Real.log ((2721 : ℝ) / 2500) / Real.log 3) ≤ 940 / 13000 := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; linarith
      linarith
    have := Real.exp_le_exp.mpr h3
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 13000 / 12060)] at this
  calc
    (k : ℝ) ≤ 12060 * ((2721 / 2500 : ℝ) ^ r) := hk_12060
    _ ≤ 12060 * ((2 : ℝ) ^ (Real.log ((2721 : ℝ) / 2500) / Real.log 3) *
          (nmin : ℝ) ^ (Real.log ((2721 : ℝ) / 2500) / Real.log 3)) :=
          mul_le_mul_of_nonneg_left hpow_le (by norm_num)
    _ ≤ 12060 * ((13000 / 12060 : ℝ) * (nmin : ℝ) ^ (Real.log ((2721 : ℝ) / 2500) / Real.log 3)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2exp (Real.rpow_nonneg (Nat.cast_nonneg nmin) _)) (by norm_num)
    _ = 13000 * (nmin : ℝ) ^ (Real.log ((2721 : ℝ) / 2500) / Real.log 3) := by ring

end Strip2164

/-!
## 3. Certified 335-Digit `Real.log 2, Real.log 3` Brackets & 1-Step Giant CF `#317`
-/

section HighPrecisionCF335

private theorem atanhInvLoBlock_add335 (D a m n : ℕ) :
    atanhInvLoBlock D a 0 m + atanhInvLoBlock D a m n = atanhInvLoBlock D a 0 (m + n) := by
  induction n with
  | zero => simp [atanhInvLoBlock]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    dsimp only [atanhInvLoBlock]; simp only [Nat.zero_add]; rw [← ih]; ring

private theorem atanhInvHiBlock_add335 (D a m n : ℕ) :
    atanhInvHiBlock D a 0 m + atanhInvHiBlock D a m n = atanhInvHiBlock D a 0 (m + n) := by
  induction n with
  | zero => simp [atanhInvHiBlock]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    dsimp only [atanhInvHiBlock]; simp only [Nat.zero_add]; rw [← ih]; ring

private theorem atanhInvLoBlock_le335 (D a N : ℕ) (hD : 0 < D) (ha : 1 < a) :
    (atanhInvLoBlock D a 0 N : ℝ) / (D : ℝ) ≤ atanhPoly N (1 / (a : ℝ)) := by
  induction N with
  | zero => simp [atanhInvLoBlock, atanhPoly]
  | succ N ih =>
    unfold atanhInvLoBlock atanhPoly
    simp only [Nat.zero_add]
    rw [Finset.sum_range_succ, mul_add]
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hterm :
        (((2 * D) / ((2 * N + 1) * a ^ (2 * N + 1)) : ℕ) : ℝ) / (D : ℝ) ≤
          2 * ((1 / (a : ℝ)) ^ (2 * N + 1) / (2 * N + 1 : ℝ)) := by
      let den := (2 * N + 1) * a ^ (2 * N + 1)
      have hden_pos : (0 : ℝ) < (den : ℝ) := by
        dsimp only [den]; exact Nat.cast_pos.mpr (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
      have hreal : (((2 * D) / den : ℕ) : ℝ) * (den : ℝ) ≤ 2 * (D : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (2 * D) den
      have hrhs : 2 * ((1 / (a : ℝ)) ^ (2 * N + 1) / (2 * N + 1 : ℝ)) = 2 / (den : ℝ) := by
        dsimp only [den]; push_cast
        have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2N_ne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        rw [one_div_pow]; field_simp [ha_ne, h2N_ne]
      rw [hrhs, div_le_div_iff₀ hD_pos hden_pos]; linarith
    rw [Nat.cast_add, add_div]; unfold atanhPoly at ih; linarith

private theorem atanhPoly_le_atanhInvHiBlock335 (D a N : ℕ) (hD : 0 < D) (ha : 1 < a) :
    atanhPoly N (1 / (a : ℝ)) ≤ (atanhInvHiBlock D a 0 N : ℝ) / (D : ℝ) := by
  induction N with
  | zero => simp [atanhInvHiBlock, atanhPoly]
  | succ N ih =>
    unfold atanhInvHiBlock atanhPoly
    rw [Finset.sum_range_succ, mul_add]
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hterm :
        2 * ((1 / (a : ℝ)) ^ (2 * N + 1) / (2 * N + 1 : ℝ)) ≤
          (((2 * D) / ((2 * (0 + N) + 1) * a ^ (2 * (0 + N) + 1)) + 1 : ℕ) : ℝ) / (D : ℝ) := by
      simp only [Nat.zero_add]
      let den := (2 * N + 1) * a ^ (2 * N + 1)
      have hden_pos_N : 0 < den := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos_N
      have hnat : 2 * D < ((2 * D) / den + 1) * den := by
        have hdm := Nat.div_add_mod (2 * D) den
        have hmlt := Nat.mod_lt (2 * D) hden_pos_N
        have hexp : ((2 * D) / den + 1) * den = den * ((2 * D) / den) + den := by ring
        omega
      have hreal : 2 * (D : ℝ) < (((2 * D) / den + 1 : ℕ) : ℝ) * (den : ℝ) := by exact_mod_cast hnat
      have hlhs : 2 * ((1 / (a : ℝ)) ^ (2 * N + 1) / (2 * N + 1 : ℝ)) = 2 / (den : ℝ) := by
        dsimp only [den]; push_cast
        have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2N_ne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        rw [one_div_pow]; field_simp [ha_ne, h2N_ne]
      rw [hlhs, div_le_div_iff₀ hden_pos hD_pos]; linarith
    rw [Nat.cast_add, add_div]; unfold atanhPoly at ih; linarith

private theorem atanhTail_le_atanhInvTailHiNum335 (D a N : ℕ) (hD : 0 < D) (ha : 1 < a) :
    2 * (1 / (a : ℝ)) ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - (1 / (a : ℝ)) ^ 2)) ≤
      (atanhInvTailHiNum D a N : ℝ) / (D : ℝ) := by
  let den := (2 * N + 1) * a ^ (2 * N + 1) * (a * a - 1)
  have ha2_ge : 1 < a * a := by nlinarith
  have hden_pos_N : 0 < den :=
    Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pow_pos (by omega))) (by omega)
  have hden_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos_N
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hnat : 2 * a * a * D < (atanhInvTailHiNum D a N) * den := by
    change 2 * a * a * D < ((2 * a * a * D) / den + 1) * den
    have hdm := Nat.div_add_mod (2 * a * a * D) den
    have hmlt := Nat.mod_lt (2 * a * a * D) hden_pos_N
    have hexp : ((2 * a * a * D) / den + 1) * den = den * ((2 * a * a * D) / den) + den := by ring
    omega
  have hreal : 2 * (a : ℝ) * (a : ℝ) * (D : ℝ) < (atanhInvTailHiNum D a N : ℝ) * (den : ℝ) := by
    exact_mod_cast hnat
  have hlhs :
      2 * (1 / (a : ℝ)) ^ (2 * N + 1) / ((2 * N + 1 : ℝ) * (1 - (1 / (a : ℝ)) ^ 2)) =
        (2 * (a : ℝ) * (a : ℝ)) / (den : ℝ) := by
    have ha_ne : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2N_ne : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
    have hsub_cast : ((a * a - 1 : ℕ) : ℝ) = (a : ℝ) * (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have ha2_ne : (a : ℝ) * (a : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (a : ℝ) * (a : ℝ) := by exact_mod_cast ha2_ge
      linarith
    dsimp only [den]
    rw [Nat.cast_mul, Nat.cast_mul, hsub_cast]; push_cast
    rw [one_div_pow, one_div_pow]; field_simp [ha_ne, h2N_ne, ha2_ne]
  rw [hlhs, div_le_div_iff₀ hden_pos hD_pos]; linarith

/-- Certified 335-digit lower numerator for `Real.log 2` (denominator `10^335`). -/
def log2NumLo335 : ℕ :=
  69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072757082837143519030703862389167347112335011536449795523912047517268157493206515552473413952588295045300709532636664265410423915781495204374043038550080194417064167151864471283

/-- Certified 335-digit upper numerator for `Real.log 2` (denominator `10^335`). -/
def log2NumHi335 : ℕ :=
  69314718055994530941723212145817656807550013436025525412068000949339362196969471560586332699641868754200148102057068573368552023575813055703267075163507596193072757082837143519030703862389167347112335011536449795523912047517268157493206515552473413952588295045300709532636664265410423915781495204374043038550080194417064167151864471284

/-- Certified 335-digit lower numerator for `Real.log 3` (denominator `10^335`). -/
def log3NumLo335 : ℕ :=
  109861228866810969139524523692252570464749055782274945173469433363749429321860896687361575481373208878797002906595786574236800422593051982105280187076727741060316276918338136717937369884436095990374257031679591152114559191775067134705494016677558022220317025294689756069010652150564286813803631737329857778236699165479213181814902003010

/-- Certified 335-digit upper numerator for `Real.log 3` (denominator `10^335`). -/
def log3NumHi335 : ℕ :=
  109861228866810969139524523692252570464749055782274945173469433363749429321860896687361575481373208878797002906595786574236800422593051982105280187076727741060316276918338136717937369884436095990374257031679591152114559191775067134705494016677558022220317025294689756069010652150564286813803631737329857778236699165479213181814902003011

private def D342 : ℕ := 10 ^ 171 * 10 ^ 171

private def l16Lo342 : ℕ :=
  atanhInvLoBlock D342 31 0 40 + atanhInvLoBlock D342 31 40 40 +
  atanhInvLoBlock D342 31 80 40

private def l16Hi342 : ℕ :=
  atanhInvHiBlock D342 31 0 40 + atanhInvHiBlock D342 31 40 40 +
  atanhInvHiBlock D342 31 80 40 + atanhInvTailHiNum D342 31 120

private def l25Lo342 : ℕ :=
  atanhInvLoBlock D342 49 0 35 + atanhInvLoBlock D342 49 35 35 +
  atanhInvLoBlock D342 49 70 35

private def l25Hi342 : ℕ :=
  atanhInvHiBlock D342 49 0 35 + atanhInvHiBlock D342 49 35 35 +
  atanhInvHiBlock D342 49 70 35 + atanhInvTailHiNum D342 49 105

private def l81Lo342 : ℕ :=
  atanhInvLoBlock D342 161 0 40 + atanhInvLoBlock D342 161 40 40

private def l81Hi342 : ℕ :=
  atanhInvHiBlock D342 161 0 40 + atanhInvHiBlock D342 161 40 40 +
  atanhInvTailHiNum D342 161 80

private theorem log2_fixed_lo_335 :
    log2NumLo335 * 10 ^ 7 ≤ 7 * l16Lo342 + 5 * l25Lo342 + 3 * l81Lo342 :=
  Nat.le_of_ble_eq_true rfl
private theorem log2_fixed_hi_335 :
    7 * l16Hi342 + 5 * l25Hi342 + 3 * l81Hi342 ≤ log2NumHi335 * 10 ^ 7 :=
  Nat.le_of_ble_eq_true rfl
private theorem log3_fixed_lo_335 :
    log3NumLo335 * 10 ^ 7 ≤ 11 * l16Lo342 + 8 * l25Lo342 + 5 * l81Lo342 :=
  Nat.le_of_ble_eq_true rfl
private theorem log3_fixed_hi_335 :
    11 * l16Hi342 + 8 * l25Hi342 + 5 * l81Hi342 ≤ log3NumHi335 * 10 ^ 7 :=
  Nat.le_of_ble_eq_true rfl

private theorem div_pow10_335_le_342 {a b : ℕ} (h : a * 10 ^ 7 ≤ b) :
    (a : ℝ) / ((10 : ℝ) ^ 335) ≤ (b : ℝ) / ((D342 : ℕ) : ℝ) := by
  have hcast : (a : ℝ) * (10 : ℝ) ^ 7 ≤ (b : ℝ) := by
    have := Nat.cast_le (α := ℝ).mpr h
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this; exact this
  have h342 : ((D342 : ℕ) : ℝ) = (10 : ℝ) ^ 7 * (10 : ℝ) ^ 335 := by
    dsimp only [D342]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, ← pow_add]
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ 335 := pow_pos (by norm_num) 335
  rw [h342, div_le_div_iff₀ h10_pos (mul_pos (by norm_num) h10_pos), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcast (le_of_lt h10_pos)

private theorem div_pow10_342_le_335 {a b : ℕ} (h : a ≤ b * 10 ^ 7) :
    (a : ℝ) / ((D342 : ℕ) : ℝ) ≤ (b : ℝ) / ((10 : ℝ) ^ 335) := by
  have hcast : (a : ℝ) ≤ (b : ℝ) * (10 : ℝ) ^ 7 := by
    have := Nat.cast_le (α := ℝ).mpr h
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this; exact this
  have h342 : ((D342 : ℕ) : ℝ) = (10 : ℝ) ^ 7 * (10 : ℝ) ^ 335 := by
    dsimp only [D342]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, ← pow_add]
  have h10_pos : (0 : ℝ) < (10 : ℝ) ^ 335 := pow_pos (by norm_num) 335
  rw [h342, div_le_div_iff₀ (mul_pos (by norm_num) h10_pos) h10_pos, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcast (le_of_lt h10_pos)

private theorem log1615_bounds_342 :
    (l16Lo342 : ℝ) / (D342 : ℝ) < Real.log ((16 : ℝ) / 15) ∧
    Real.log ((16 : ℝ) / 15) < (l16Hi342 : ℝ) / (D342 : ℝ) := by
  have hD : 0 < D342 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hdiv : ((1 : ℝ) + 1 / 31) / (1 - 1 / 31) = 16 / 15 := by norm_num
  constructor
  · have h1 := atanhInvLoBlock_le335 D342 31 120 hD (by decide)
    have h2 := atanhPoly_lt_log_div 120 (x := 1 / (31 : ℝ)) (by norm_num) (by norm_num)
    rw [hdiv] at h2
    have hEq : l16Lo342 = atanhInvLoBlock D342 31 0 120 := by
      unfold l16Lo342
      rw [atanhInvLoBlock_add335 D342 31 40 40, atanhInvLoBlock_add335 D342 31 80 40]
    rw [hEq]; simp only [Nat.cast_ofNat] at h1; exact lt_of_le_of_lt h1 h2
  · have h1 := log_div_lt_atanhPoly_add_tail 120 (x := 1 / (31 : ℝ)) (by norm_num) (by norm_num)
    rw [hdiv] at h1
    have h2 := atanhPoly_le_atanhInvHiBlock335 D342 31 120 hD (by decide)
    have h3 := atanhTail_le_atanhInvTailHiNum335 D342 31 120 hD (by decide)
    have hEq : l16Hi342 = atanhInvHiBlock D342 31 0 120 + atanhInvTailHiNum D342 31 120 := by
      unfold l16Hi342
      rw [atanhInvHiBlock_add335 D342 31 40 40, atanhInvHiBlock_add335 D342 31 80 40]
    rw [hEq, Nat.cast_add, add_div]
    simp only [Nat.cast_ofNat] at h2 h3
    exact lt_of_lt_of_le h1 (add_le_add h2 h3)

private theorem log2524_bounds_342 :
    (l25Lo342 : ℝ) / (D342 : ℝ) < Real.log ((25 : ℝ) / 24) ∧
    Real.log ((25 : ℝ) / 24) < (l25Hi342 : ℝ) / (D342 : ℝ) := by
  have hD : 0 < D342 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hdiv : ((1 : ℝ) + 1 / 49) / (1 - 1 / 49) = 25 / 24 := by norm_num
  constructor
  · have h1 := atanhInvLoBlock_le335 D342 49 105 hD (by decide)
    have h2 := atanhPoly_lt_log_div 105 (x := 1 / (49 : ℝ)) (by norm_num) (by norm_num)
    rw [hdiv] at h2
    have hEq : l25Lo342 = atanhInvLoBlock D342 49 0 105 := by
      unfold l25Lo342
      rw [atanhInvLoBlock_add335 D342 49 35 35, atanhInvLoBlock_add335 D342 49 70 35]
    rw [hEq]; simp only [Nat.cast_ofNat] at h1; exact lt_of_le_of_lt h1 h2
  · have h1 := log_div_lt_atanhPoly_add_tail 105 (x := 1 / (49 : ℝ)) (by norm_num) (by norm_num)
    rw [hdiv] at h1
    have h2 := atanhPoly_le_atanhInvHiBlock335 D342 49 105 hD (by decide)
    have h3 := atanhTail_le_atanhInvTailHiNum335 D342 49 105 hD (by decide)
    have hEq : l25Hi342 = atanhInvHiBlock D342 49 0 105 + atanhInvTailHiNum D342 49 105 := by
      unfold l25Hi342
      rw [atanhInvHiBlock_add335 D342 49 35 35, atanhInvHiBlock_add335 D342 49 70 35]
    rw [hEq, Nat.cast_add, add_div]
    simp only [Nat.cast_ofNat] at h2 h3
    exact lt_of_lt_of_le h1 (add_le_add h2 h3)

private theorem log8180_bounds_342 :
    (l81Lo342 : ℝ) / (D342 : ℝ) < Real.log ((81 : ℝ) / 80) ∧
    Real.log ((81 : ℝ) / 80) < (l81Hi342 : ℝ) / (D342 : ℝ) := by
  have hD : 0 < D342 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have hdiv : ((1 : ℝ) + 1 / 161) / (1 - 1 / 161) = 81 / 80 := by norm_num
  constructor
  · have h1 := atanhInvLoBlock_le335 D342 161 80 hD (by decide)
    have h2 := atanhPoly_lt_log_div 80 (x := 1 / (161 : ℝ)) (by norm_num) (by norm_num)
    rw [hdiv] at h2
    have hEq : l81Lo342 = atanhInvLoBlock D342 161 0 80 := by
      unfold l81Lo342
      rw [atanhInvLoBlock_add335 D342 161 40 40]
    rw [hEq]; simp only [Nat.cast_ofNat] at h1; exact lt_of_le_of_lt h1 h2
  · have h1 := log_div_lt_atanhPoly_add_tail 80 (x := 1 / (161 : ℝ)) (by norm_num) (by norm_num)
    rw [hdiv] at h1
    have h2 := atanhPoly_le_atanhInvHiBlock335 D342 161 80 hD (by decide)
    have h3 := atanhTail_le_atanhInvTailHiNum335 D342 161 80 hD (by decide)
    have hEq : l81Hi342 = atanhInvHiBlock D342 161 0 80 + atanhInvTailHiNum D342 161 80 := by
      unfold l81Hi342
      rw [atanhInvHiBlock_add335 D342 161 40 40]
    rw [hEq, Nat.cast_add, add_div]
    simp only [Nat.cast_ofNat] at h2 h3
    exact lt_of_lt_of_le h1 (add_le_add h2 h3)

private theorem log2_machin_eq335 :
    Real.log 2 = 7 * Real.log ((16 : ℝ) / 15) + 5 * Real.log ((25 : ℝ) / 24) + 3 * Real.log ((81 : ℝ) / 80) := by
  have h : (2 : ℝ) = ((16 : ℝ) / 15) ^ 7 * ((25 : ℝ) / 24) ^ 5 * ((81 : ℝ) / 80) ^ 3 := by norm_num
  conv_lhs => rw [h]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring

private theorem log3_machin_eq335 :
    Real.log 3 = 11 * Real.log ((16 : ℝ) / 15) + 8 * Real.log ((25 : ℝ) / 24) + 5 * Real.log ((81 : ℝ) / 80) := by
  have h : (3 : ℝ) = ((16 : ℝ) / 15) ^ 11 * ((25 : ℝ) / 24) ^ 8 * ((81 : ℝ) / 80) ^ 5 := by norm_num
  conv_lhs => rw [h]
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]; push_cast; ring

/-- Certified 335-digit lower bound on `Real.log 2`. -/
theorem log2_gt_lo335 : (log2NumLo335 : ℝ) / ((10 : ℝ) ^ 335) < Real.log 2 := by
  rw [log2_machin_eq335]
  have h1 := div_pow10_335_le_342 log2_fixed_lo_335
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1
  rw [add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc] at h1
  exact lt_of_le_of_lt h1 (add_lt_add
    (add_lt_add (mul_lt_mul_of_pos_left log1615_bounds_342.1 (by norm_num))
      (mul_lt_mul_of_pos_left log2524_bounds_342.1 (by norm_num)))
    (mul_lt_mul_of_pos_left log8180_bounds_342.1 (by norm_num)))

/-- Certified 335-digit upper bound on `Real.log 2`. -/
theorem log2_lt_hi335 : Real.log 2 < (log2NumHi335 : ℝ) / ((10 : ℝ) ^ 335) := by
  rw [log2_machin_eq335]
  have h1 := div_pow10_342_le_335 log2_fixed_hi_335
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1
  rw [add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc] at h1
  exact lt_of_lt_of_le (add_lt_add
    (add_lt_add (mul_lt_mul_of_pos_left log1615_bounds_342.2 (by norm_num))
      (mul_lt_mul_of_pos_left log2524_bounds_342.2 (by norm_num)))
    (mul_lt_mul_of_pos_left log8180_bounds_342.2 (by norm_num))) h1

/-- Certified 335-digit lower bound on `Real.log 3`. -/
theorem log3_gt_lo335 : (log3NumLo335 : ℝ) / ((10 : ℝ) ^ 335) < Real.log 3 := by
  rw [log3_machin_eq335]
  have h1 := div_pow10_335_le_342 log3_fixed_lo_335
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1
  rw [add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc] at h1
  exact lt_of_le_of_lt h1 (add_lt_add
    (add_lt_add (mul_lt_mul_of_pos_left log1615_bounds_342.1 (by norm_num))
      (mul_lt_mul_of_pos_left log2524_bounds_342.1 (by norm_num)))
    (mul_lt_mul_of_pos_left log8180_bounds_342.1 (by norm_num)))

/-- Certified 335-digit upper bound on `Real.log 3`. -/
theorem log3_lt_hi335 : Real.log 3 < (log3NumHi335 : ℝ) / ((10 : ℝ) ^ 335) := by
  rw [log3_machin_eq335]
  have h1 := div_pow10_342_le_335 log3_fixed_hi_335
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1
  rw [add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc] at h1
  exact lt_of_lt_of_le (add_lt_add
    (add_lt_add (mul_lt_mul_of_pos_left log1615_bounds_342.2 (by norm_num))
      (mul_lt_mul_of_pos_left log2524_bounds_342.2 (by norm_num)))
    (mul_lt_mul_of_pos_left log8180_bounds_342.2 (by norm_num))) h1

/-- Tighter CF `#23` push (`e = 68` instead of `80`, using existing 50-digit `Log23CF`):
`16266 ≤ k` and `2^68 * Λ ≤ 1` forces `202,998,658,633 ≤ k`. -/
theorem cf_step_to_2e11_e68 {k S : ℕ} (hk : 16266 ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hexp : (2 : ℝ) ^ 68 * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤ 1) :
    202998658633 ≤ k := by
  exact real_farey_push_of_nat_certs
    (p₀ := 103768467013) (q₀ := 65470613321)
    (p₁ := 217976794617) (q₁ := 137528045312)
    (c := 89800000000000000000000000000000000000) (e := 68) (k₀ := 16266)
    (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl)
    (Nat.le_of_ble_eq_true rfl)
    hk hpos hexp

private def p0_317 : ℕ :=
  69369961826663408274800560092086981131572862613245883640518510471260059307104722637163152171091100788025990262606750645300936487090910095438183700777072715584102
private def q0_317 : ℕ :=
  43767572920558153594115175180239500669678849810729512346796445265513356284839874893435796354973615467806883000977935443617598936265265094444997123411937586853811
private def p1_317 : ℕ :=
  146542348629352644218496213039694832066019139931794611747862301031567721127158636298343830036333818533576528362821868961334189028934609648583570741222226853617523
private def q1_317 : ℕ :=
  92457927908500067340947955846935058463260262268846044730974842102276864894079615043849361315606815420855276353276159055917898571258708933698085944542844805409276
private def c317 : ℕ :=
  327000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem cf317_unimod : p1_317 * q0_317 = p0_317 * q1_317 + 1 := rfl
private theorem cf317_low_nat : p0_317 * log2NumHi335 ≤ q0_317 * log3NumLo335 :=
  Nat.le_of_ble_eq_true rfl
private theorem cf317_gap_nat : q1_317 * log3NumHi335 + c317 ≤ p1_317 * log2NumLo335 :=
  Nat.le_of_ble_eq_true rfl
private theorem cf317_dom_nat :
    q1_317 * (10 ^ 170 * 10 ^ 165) ≤
      947536599007220656057615169807932347037770692536181482182292692607829 * c317 *
        (2 ^ 180 * 2 ^ 180 * 2 ^ 180 * 2 ^ 180 * 2 ^ 180) :=
  Nat.le_of_ble_eq_true rfl

/-- **1-Step Giant CF `#317` Push (`k ≥ 9.475 × 10^68 → k ≥ 1.362 × 10^{161}`)**:
certified via 335-digit `Real.log 2, Real.log 3` brackets and `Log23CF.real_farey_sandwich_step`. -/
theorem cf_step_to_1e161 {k S : ℕ}
    (hk : 947536599007220656057615169807932347037770692536181482182292692607829 ≤ k)
    (hpos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3)
    (hexp : (2 : ℝ) ^ 900 * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤ 1) :
    136225500829058220935063131027174559132939112079575557077771287367790221178919489937285157670580430888662159354254094499535497507523974028143083067954782392263087 ≤ k := by
  set S335 : ℝ := (10 : ℝ) ^ 335
  set P900 : ℝ := (2 : ℝ) ^ 900
  have h10_pos : (0 : ℝ) < S335 := pow_pos (by norm_num) 335
  have h2_900_pos : (0 : ℝ) < P900 := pow_pos (by norm_num) 900
  have hlow : (p0_317 : ℝ) * Real.log 2 < (q0_317 : ℝ) * Real.log 3 := by
    have hp2 : (p0_317 : ℝ) * Real.log 2 ≤ (p0_317 : ℝ) * ((log2NumHi335 : ℝ) / S335) :=
      mul_le_mul_of_nonneg_left (le_of_lt log2_lt_hi335) (Nat.cast_nonneg _)
    have hq0_pos : (0 : ℝ) < (q0_317 : ℝ) := Nat.cast_pos.mpr (by unfold q0_317; omega)
    have hq3 : (q0_317 : ℝ) * ((log3NumLo335 : ℝ) / S335) < (q0_317 : ℝ) * Real.log 3 :=
      mul_lt_mul_of_pos_left log3_gt_lo335 hq0_pos
    have hmid : (p0_317 : ℝ) * ((log2NumHi335 : ℝ) / S335) ≤
        (q0_317 : ℝ) * ((log3NumLo335 : ℝ) / S335) := by
      have hcast : ((p0_317 * log2NumHi335 : ℕ) : ℝ) ≤ ((q0_317 * log3NumLo335 : ℕ) : ℝ) :=
        Nat.cast_le.mpr cf317_low_nat
      push_cast at hcast
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right hcast (le_of_lt h10_pos)
    exact lt_of_le_of_lt (le_trans hp2 hmid) hq3
  have hgap : (c317 : ℝ) / S335 < (p1_317 : ℝ) * Real.log 2 - (q1_317 : ℝ) * Real.log 3 := by
    have hp1_pos : (0 : ℝ) < (p1_317 : ℝ) := Nat.cast_pos.mpr (by unfold p1_317; omega)
    have hp2 : (p1_317 : ℝ) * ((log2NumLo335 : ℝ) / S335) < (p1_317 : ℝ) * Real.log 2 :=
      mul_lt_mul_of_pos_left log2_gt_lo335 hp1_pos
    have hq3 : (q1_317 : ℝ) * Real.log 3 ≤ (q1_317 : ℝ) * ((log3NumHi335 : ℝ) / S335) :=
      mul_le_mul_of_nonneg_left (le_of_lt log3_lt_hi335) (Nat.cast_nonneg _)
    have hcast : ((q1_317 * log3NumHi335 + c317 : ℕ) : ℝ) ≤ ((p1_317 * log2NumLo335 : ℕ) : ℝ) :=
      Nat.cast_le.mpr cf317_gap_nat
    simp only [Nat.cast_add, Nat.cast_mul] at hcast
    have hdiv := div_le_div_of_nonneg_right hcast (le_of_lt h10_pos)
    rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
    have hlt : (q1_317 : ℝ) * Real.log 3 + (c317 : ℝ) / S335 < (p1_317 : ℝ) * Real.log 2 :=
      lt_of_le_of_lt (le_trans (add_le_add hq3 le_rfl) hdiv) hp2
    exact lt_sub_iff_add_lt'.mpr hlt
  have hk_pos : 0 < k := by omega
  have hΛ_le : (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 ≤ 1 / P900 :=
    (le_div_iff₀' h2_900_pos).mpr hexp
  have hbound : (q1_317 : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) <
      (k : ℝ) * ((p1_317 : ℝ) * Real.log 2 - (q1_317 : ℝ) * Real.log 3) := by
    have h1 : (q1_317 : ℝ) * ((S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) ≤
        (q1_317 : ℝ) / P900 := by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hΛ_le (Nat.cast_nonneg _)
    have h2 : (q1_317 : ℝ) / P900 ≤ (k : ℝ) * ((c317 : ℝ) / S335) := by
      rw [← mul_div_assoc, div_le_div_iff₀ h2_900_pos h10_pos]
      have hdom' : q1_317 * (10 ^ 170 * 10 ^ 165) ≤
          k * c317 * (2 ^ 180 * 2 ^ 180 * 2 ^ 180 * 2 ^ 180 * 2 ^ 180) :=
        le_trans cf317_dom_nat (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk))
      have hcast : ((q1_317 * (10 ^ 170 * 10 ^ 165) : ℕ) : ℝ) ≤
          ((k * c317 * (2 ^ 180 * 2 ^ 180 * 2 ^ 180 * 2 ^ 180 * 2 ^ 180) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hdom'
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
      have h335 : (10 : ℝ) ^ 170 * (10 : ℝ) ^ 165 = S335 := by
        dsimp only [S335]; rw [← pow_add]
      have h900 : (2 : ℝ) ^ 180 * (2 : ℝ) ^ 180 * (2 : ℝ) ^ 180 * (2 : ℝ) ^ 180 * (2 : ℝ) ^ 180 = P900 := by
        dsimp only [P900]; rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
      rw [h335, h900] at hcast
      exact hcast
    have h3 : (k : ℝ) * ((c317 : ℝ) / S335) <
        (k : ℝ) * ((p1_317 : ℝ) * Real.log 2 - (q1_317 : ℝ) * Real.log 3) :=
      mul_lt_mul_of_pos_left hgap (Nat.cast_pos.mpr hk_pos)
    exact lt_of_le_of_lt (le_trans h1 h2) h3
  have hres := (real_farey_sandwich_step cf317_unimod hlow hk_pos hpos hbound).2.1
  have hsum : 136225500829058220935063131027174559132939112079575557077771287367790221178919489937285157670580430888662159354254094499535497507523974028143083067954782392263087 ≤ q1_317 + q0_317 :=
    Nat.le_of_ble_eq_true rfl
  exact le_trans hsum hres

end HighPrecisionCF335

/-!
## 4. Plateau III Elimination (`C = 541 / 250 = 2.164 < 3^{19} / 2^{29}`)
-/

section Rhin1156Elimination

private theorem syrCycleMin_max_primitive46 {n₀ k : ℕ} (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ k₀ ≤ k ∧ syracuseIter k₀ n₀ = n₀ ∧
      (∀ i < k₀, ∀ j < k₀, syracuseIter i n₀ = syracuseIter j n₀ → i = j) ∧
      syrCycleMin n₀ k₀ = syrCycleMin n₀ k ∧ syrCycleMax n₀ k₀ = syrCycleMax n₀ k := by
  obtain ⟨k₀, hk₀, hk₀_le, hcyc₀, hprim₀, horb₀⟩ := exists_primitive_period hk hcyc
  have hset : (Finset.range k₀).image (fun j => syracuseIter j n₀) =
      (Finset.range k).image (fun j => syracuseIter j n₀) := by
    ext y; simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, lt_of_lt_of_le hj hk₀_le, rfl⟩
    · rintro ⟨j, _, rfl⟩; rcases horb₀ j with ⟨i, hi, heq⟩; exact ⟨i, hi, heq⟩
  refine ⟨k₀, hk₀, hk₀_le, hcyc₀, hprim₀, ?_, ?_⟩
  · unfold syrCycleMin; simp only [hk₀, hk, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · exact Finset.le_min' _ _ _ (fun y hy => Finset.min'_le _ _ (hset.symm ▸ hy))
    · exact Finset.le_min' _ _ _ (fun y hy => Finset.min'_le _ _ (hset ▸ hy))
  · unfold syrCycleMax; simp only [hk₀, hk, ↓reduceDIte]
    refine le_antisymm ?_ ?_
    · exact Finset.max'_le _ _ _ (fun y hy => Finset.le_max' _ _ (hset ▸ hy))
    · exact Finset.max'_le _ _ _ (fun y hy => Finset.le_max' _ _ (hset.symm ▸ hy))

private theorem antitone_gap_bound3 {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 2 / 5) :
    ∀ {r₀ r : ℕ}, 1 ≤ r₀ → r₀ ≤ r →
      3 * ((r + 1 : ℕ) : ℝ) * q ^ r ≤ 3 * ((r₀ + 1 : ℕ) : ℝ) * q ^ r₀ := by
  intro r₀ r hr₀ hle
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine le_trans ?_ ih
    have hm1 : 1 ≤ m := le_trans hr₀ hm
    rw [pow_succ]
    have hqm : 0 ≤ q ^ m := by positivity
    have hlin : ((m + 2 : ℕ) : ℝ) * q ≤ ((m + 1 : ℕ) : ℝ) := by
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      push_cast; nlinarith
    nlinarith

private theorem log_2721_2500_div_log_3_lt :
    Real.log ((2721 : ℝ) / 2500) / Real.log 3 < 241 / 3125 := by
  have h2721 : Real.log ((2721 : ℝ) / 2500) < 8471 / 100000 := by
    have h := log_div_lt_atanhPoly_add_tail 2 (x := 221 / (5221 : ℝ)) (by norm_num) (by norm_num)
    have hdiv : ((1 : ℝ) + 221 / 5221) / (1 - 221 / 5221) = 2721 / 2500 := by norm_num
    rw [hdiv] at h
    unfold atanhPoly at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h
    norm_num at h; linarith
  have hlog3 : (1098612 / 1000000 : ℝ) < Real.log 3 := by
    have h := log3_gt_lo; unfold log3NumLo at h; norm_num at h; linarith
  rw [div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))]
  linarith

private theorem pow_cancel_div {a b c : ℝ} (ha : a ≠ 0) :
    a * (c * (1 / (a * b))) = c / b := by
  by_cases hb : b = 0
  · subst hb; simp
  · field_simp [ha, hb]

/-- **Plateau III Elimination under Smooth-Rhin-11.56 (`C = 541 / 250 = 2.164 < 3^{19} / 2^{29}`)**:
given `(10 : ℝ) ^ (-12 : ℤ) * (k : ℝ) ^ (-(289 / 25 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|`,
NO nontrivial positive odd Syracuse cycle (arbitrary period `k`, arbitrary wave count `m`)
satisfies `250 * syrCycleMax n₀ k ≤ 541 * syrCycleMin n₀ k`!
Bootstraps `2966 → 16266 → 2.03 × 10^{11} → 3.473 × 10^{24} → 9.475 × 10^{68} → 1.362 × 10^{161}`
via `cf_step_to_16266` → `cf_step_to_2e11_e68` → `cf_step_to_3e24` → `cf_step_to_9e68` → `cf_step_to_1e161`. -/
theorem no_nontrivial_cycle_amplitude_le_2164_of_rhin1156
    (hRhin1156 : ∀ k S : ℕ, 1 ≤ k → 1 ≤ S →
      (10 : ℝ) ^ (-12 : ℤ) * (k : ℝ) ^ (-(289 / 25 : ℝ)) ≤
        |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|)
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hamp : 250 * syrCycleMax n₀ k ≤ 541 * syrCycleMin n₀ k) : False := by
  obtain ⟨k₀, hk₀, _, hcyc₀, hprim₀, hmin_eq, hmax_eq⟩ := syrCycleMin_max_primitive46 hk hcyc
  rw [← hmin_eq, ← hmax_eq] at hamp
  set nmin := syrCycleMin n₀ k₀
  set S := syracuseExpSum k₀ n₀
  have hk2966 : 2966 ≤ k₀ := by
    by_contra hlt
    have := no_nontrivial_syracuse_cycle_lt_2966 (by omega) hodd hk₀ (by omega) hcyc₀
    omega
  have hpow : 3 ^ k₀ < 2 ^ S := syracuse_cycle_pow_lt hk₀ hcyc₀
  have hS_pos : 1 ≤ S := by
    by_contra h0; have hS0 : S = 0 := by omega
    rw [hS0, pow_zero] at hpow
    have : 1 ≤ 3 ^ k₀ := Nat.one_le_pow _ _ (by decide); omega
  have hΛ_pos : 0 < (S : ℝ) * Real.log 2 - (k₀ : ℝ) * Real.log 3 := real_log_sub_pos_of_pow_lt hpow
  have hgap : (S : ℝ) * Real.log 2 - (k₀ : ℝ) * Real.log 3 < (k₀ : ℝ) / (3 * (nmin : ℝ)) :=
    syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk₀ hcyc₀
  obtain ⟨r, hr1, h3prev, _, hk_strip⟩ := syracuse_cycle_strip_2164_exact hn hodd hk₀ hcyc₀ hprim₀ hamp
  have hΛ_r : (S : ℝ) * Real.log 2 - (k₀ : ℝ) * Real.log 3 ≤
      3 * ((r + 1 : ℕ) : ℝ) * (10883 / 30000 : ℝ) ^ r := by
    have h3r_n : (3 : ℝ) ^ r ≤ 3 * (nmin : ℝ) := by
      have hnat : 3 ^ r ≤ 3 * nmin := by rw [show r = (r - 1) + 1 by omega, pow_succ']; omega
      exact_mod_cast hnat
    have h3r_pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
    calc
      (S : ℝ) * Real.log 2 - (k₀ : ℝ) * Real.log 3
          ≤ (k₀ : ℝ) / (3 * (nmin : ℝ)) := le_of_lt hgap
      _ ≤ (k₀ : ℝ) / (3 : ℝ) ^ r := div_le_div_of_nonneg_left (Nat.cast_nonneg k₀) h3r_pos h3r_n
      _ ≤ (((r + 1 : ℕ) : ℝ) * 3 * (10883 / 10000 : ℝ) ^ r) / (3 : ℝ) ^ r :=
            div_le_div_of_nonneg_right hk_strip (le_of_lt h3r_pos)
      _ = 3 * ((r + 1 : ℕ) : ℝ) * (10883 / 30000 : ℝ) ^ r := by
            rw [mul_div_assoc, ← div_pow, show ((10883 / 10000 : ℝ) / 3) = 10883 / 30000 by norm_num]; ring
  have hrho10 : (10883 / 10000 : ℝ) ^ 10 ≤ 2331 / 1000 := by norm_num
  have hqg10 : (10883 / 30000 : ℝ) ^ 10 ≤ 1 / (2 : ℝ) ^ 14 := by norm_num
  -- Step 1 (`k₀ ≥ 2966 ⇒ r ≥ 38 ⇒ 2^29 * Λ ≤ 1 ⇒ k₀ ≥ 16266`)
  have hk16266 : 16266 ≤ k₀ := by
    have hr38 : 38 ≤ r := by
      by_contra hlt
      have hle : r ≤ 37 := by omega
      have h7 : (10883 / 10000 : ℝ) ^ 7 ≤ 91 / 50 := by norm_num
      have h37 : (10883 / 10000 : ℝ) ^ 37 ≤ (2331 / 1000 : ℝ) ^ 3 * (91 / 50 : ℝ) := by
        rw [show (37 : ℕ) = 10 * 3 + 7 by decide, pow_add, pow_mul]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hrho10 3) h7 (by positivity) (by positivity)
      have h1 : ((r + 1 : ℕ) : ℝ) * 3 * (10883 / 10000 : ℝ) ^ r ≤
          38 * 3 * ((2331 / 1000 : ℝ) ^ 3 * (91 / 50 : ℝ)) := by
        have ha : ((r + 1 : ℕ) : ℝ) ≤ 38 := by exact_mod_cast (by omega : r + 1 ≤ 38)
        have hb : (10883 / 10000 : ℝ) ^ r ≤ (2331 / 1000 : ℝ) ^ 3 * (91 / 50 : ℝ) :=
          le_trans (pow_le_pow_right₀ (by norm_num) hle) h37
        exact mul_le_mul (by linarith) hb (by positivity) (by norm_num)
      have hnum : (38 : ℝ) * 3 * ((2331 / 1000 : ℝ) ^ 3 * (91 / 50 : ℝ)) < 2966 := by norm_num
      have hkR : (2966 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk2966
      exact lt_irrefl _ (lt_of_le_of_lt (le_trans hkR (le_trans hk_strip h1)) hnum)
    apply cf_step_to_16266 (by omega) hΛ_pos
    have h2 := antitone_gap_bound3 (q := 10883 / 30000) (by norm_num) (by norm_num) (by omega : 1 ≤ 38) hr38
    have h8 : (10883 / 30000 : ℝ) ^ 8 ≤ 1 / (2 : ℝ) ^ 11 := by norm_num
    have h38 : (10883 / 30000 : ℝ) ^ 38 ≤ 1 / (2 : ℝ) ^ 53 := by
      rw [show (38 : ℕ) = 10 * 3 + 8 by decide, pow_add, pow_mul]
      calc ((10883 / 30000 : ℝ) ^ 10) ^ 3 * (10883 / 30000 : ℝ) ^ 8
          ≤ (1 / (2 : ℝ) ^ 14) ^ 3 * (1 / (2 : ℝ) ^ 11) :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hqg10 3) h8 (by positivity) (by positivity)
        _ = 1 / (2 : ℝ) ^ 53 := by rw [one_div_pow, ← pow_mul, one_div_mul_one_div, ← pow_add]
    have hprod : (2 : ℝ) ^ 29 * (3 * ((38 + 1 : ℕ) : ℝ) * (10883 / 30000 : ℝ) ^ 38) ≤ 1 := by
      have hstep : (2 : ℝ) ^ 29 * (3 * ((38 + 1 : ℕ) : ℝ) * (10883 / 30000 : ℝ) ^ 38) ≤
          (2 : ℝ) ^ 29 * (3 * 39 * (1 / (2 : ℝ) ^ 53)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h39 : ((38 + 1 : ℕ) : ℝ) = 39 := by norm_num
        rw [h39]; exact mul_le_mul_of_nonneg_left h38 (by norm_num : (0 : ℝ) ≤ 3 * 39)
      have hnum : (2 : ℝ) ^ 29 * (3 * 39 * (1 / (2 : ℝ) ^ 53)) ≤ 1 := by norm_num
      exact le_trans hstep hnum
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans hΛ_r h2) (by positivity)) hprod
  -- Step 2 (`k₀ ≥ 16266 ⇒ r ≥ 55 ⇒ 2^68 * Λ ≤ 1 ⇒ k₀ ≥ 202,998,658,633` via `cf_step_to_2e11_e68`)
  have hk2e11 : 202998658633 ≤ k₀ := by
    have hr55 : 55 ≤ r := by
      by_contra hlt
      have hle : r ≤ 54 := by omega
      have h4 : (10883 / 10000 : ℝ) ^ 4 ≤ 1403 / 1000 := by norm_num
      have h54 : (10883 / 10000 : ℝ) ^ 54 ≤ (2331 / 1000 : ℝ) ^ 5 * (1403 / 1000 : ℝ) := by
        rw [show (54 : ℕ) = 10 * 5 + 4 by decide, pow_add, pow_mul]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hrho10 5) h4 (by positivity) (by positivity)
      have h1 : ((r + 1 : ℕ) : ℝ) * 3 * (10883 / 10000 : ℝ) ^ r ≤
          55 * 3 * ((2331 / 1000 : ℝ) ^ 5 * (1403 / 1000 : ℝ)) := by
        have ha : ((r + 1 : ℕ) : ℝ) ≤ 55 := by exact_mod_cast (by omega : r + 1 ≤ 55)
        have hb : (10883 / 10000 : ℝ) ^ r ≤ (2331 / 1000 : ℝ) ^ 5 * (1403 / 1000 : ℝ) :=
          le_trans (pow_le_pow_right₀ (by norm_num) hle) h54
        exact mul_le_mul (by linarith only [ha]) hb (by positivity) (by norm_num)
      have hnum : (55 : ℝ) * 3 * ((2331 / 1000 : ℝ) ^ 5 * (1403 / 1000 : ℝ)) < 16266 := by norm_num
      have hkR : (16266 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk16266
      exact lt_irrefl _ (lt_of_le_of_lt (le_trans hkR (le_trans hk_strip h1)) hnum)
    apply cf_step_to_2e11_e68 hk16266 hΛ_pos
    have h2 := antitone_gap_bound3 (q := 10883 / 30000) (by norm_num) (by norm_num) (by omega : 1 ≤ 55) hr55
    have h5 : (10883 / 30000 : ℝ) ^ 5 ≤ 1 / (2 : ℝ) ^ 7 := by norm_num
    have h55 : (10883 / 30000 : ℝ) ^ 55 ≤ 1 / (2 : ℝ) ^ 77 := by
      rw [show (55 : ℕ) = 5 * 11 by decide, pow_mul]
      calc ((10883 / 30000 : ℝ) ^ 5) ^ 11 ≤ (1 / (2 : ℝ) ^ 7) ^ 11 := pow_le_pow_left₀ (by positivity) h5 11
        _ = 1 / (2 : ℝ) ^ 77 := by rw [one_div_pow, ← pow_mul]
    have hprod : (2 : ℝ) ^ 68 * (3 * ((55 + 1 : ℕ) : ℝ) * (10883 / 30000 : ℝ) ^ 55) ≤ 1 := by
      have hstep : (2 : ℝ) ^ 68 * (3 * ((55 + 1 : ℕ) : ℝ) * (10883 / 30000 : ℝ) ^ 55) ≤
          (2 : ℝ) ^ 68 * (3 * 56 * (1 / (2 : ℝ) ^ 77)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h56 : ((55 + 1 : ℕ) : ℝ) = 56 := by norm_num
        rw [h56]; exact mul_le_mul_of_nonneg_left h55 (by norm_num : (0 : ℝ) ≤ 3 * 56)
      have hnum : (2 : ℝ) ^ 68 * (3 * 56 * (1 / (2 : ℝ) ^ 77)) ≤ 1 := by norm_num
      exact le_trans hstep hnum
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans hΛ_r h2) (by positivity)) hprod
  -- Step 3 (`k₀ ≥ 2.03e11 ⇒ r ≥ 230 ⇒ 2^149 * Λ ≤ 1 ⇒ k₀ ≥ 3.473e24`)
  have hk3e24 : 3473229337418774934657366 ≤ k₀ := by
    have hr230 : 230 ≤ r := by
      by_contra hlt
      have hle : r ≤ 230 := by omega
      have h230 : (10883 / 10000 : ℝ) ^ 230 ≤ (2331 / 1000 : ℝ) ^ 23 := by
        rw [show (230 : ℕ) = 10 * 23 by decide, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hrho10 23
      have h1 : ((r + 1 : ℕ) : ℝ) * 3 * (10883 / 10000 : ℝ) ^ r ≤
          230 * 3 * (2331 / 1000 : ℝ) ^ 23 := by
        have ha : ((r + 1 : ℕ) : ℝ) ≤ 230 := by exact_mod_cast (by omega : r + 1 ≤ 230)
        have hb : (10883 / 10000 : ℝ) ^ r ≤ (2331 / 1000 : ℝ) ^ 23 :=
          le_trans (pow_le_pow_right₀ (by norm_num) hle) h230
        exact mul_le_mul (by linarith only [ha]) hb (by positivity) (by norm_num)
      have hnum : (230 : ℝ) * 3 * (2331 / 1000 : ℝ) ^ 23 < 202998658633 := by norm_num
      have hkR : (202998658633 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk2e11
      exact lt_irrefl _ (lt_of_le_of_lt (le_trans hkR (le_trans hk_strip h1)) hnum)
    apply cf_step_to_3e24 hk16266 hΛ_pos
    have h2 := antitone_gap_bound3 (q := 10883 / 30000) (by norm_num) (by norm_num) (by omega : 1 ≤ 230) hr230
    have h230 : (10883 / 30000 : ℝ) ^ 230 ≤ 1 / (2 : ℝ) ^ 322 := by
      rw [show (230 : ℕ) = 10 * 23 by decide, pow_mul]
      calc ((10883 / 30000 : ℝ) ^ 10) ^ 23 ≤ (1 / (2 : ℝ) ^ 14) ^ 23 := pow_le_pow_left₀ (by positivity) hqg10 23
        _ = 1 / (2 : ℝ) ^ 322 := by rw [one_div_pow, ← pow_mul]
    have hprod : (2 : ℝ) ^ 149 * (3 * ((230 + 1 : ℕ) : ℝ) * (10883 / 30000 : ℝ) ^ 230) ≤ 1 := by
      have hstep : (2 : ℝ) ^ 149 * (3 * ((230 + 1 : ℕ) : ℝ) * (10883 / 30000 : ℝ) ^ 230) ≤
          (2 : ℝ) ^ 149 * (3 * 231 * (1 / (2 : ℝ) ^ 322)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h231 : ((230 + 1 : ℕ) : ℝ) = 231 := by norm_num
        rw [h231]; exact mul_le_mul_of_nonneg_left h230 (by norm_num : (0 : ℝ) ≤ 3 * 231)
      have hnum : (2 : ℝ) ^ 149 * (3 * 231 * (1 / (2 : ℝ) ^ 322)) ≤ 1 := by
        have hpow : (2 : ℝ) ^ 322 = (2 : ℝ) ^ 149 * (2 : ℝ) ^ 173 := by rw [← pow_add]
        have hpos149 : (0 : ℝ) < (2 : ℝ) ^ 149 := pow_pos (by norm_num) 149
        have hpos173 : (0 : ℝ) < (2 : ℝ) ^ 173 := pow_pos (by norm_num) 173
        rw [hpow, pow_cancel_div (ne_of_gt hpos149), div_le_one hpos173]; norm_num
      exact le_trans hstep hnum
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans hΛ_r h2) (by positivity)) hprod
  -- Step 4 (`k₀ ≥ 3.473e24 ⇒ r ≥ 570 ⇒ 2^600 * Λ ≤ 1 ⇒ k₀ ≥ 9.475e68` via `cf_step_to_9e68`)
  have hk9e68 : 947536599007220656057615169807932347037770692536181482182292692607829 ≤ k₀ := by
    have hr570 : 570 ≤ r := by
      by_contra hlt
      have hle : r ≤ 570 := by omega
      have h19 : (2331 / 1000 : ℝ) ^ 19 ≤ 9650000 := by norm_num
      have h570 : (10883 / 10000 : ℝ) ^ 570 ≤ (9650000 : ℝ) ^ 3 := by
        rw [show (570 : ℕ) = 10 * (19 * 3) by decide, pow_mul, pow_mul]
        calc (((10883 / 10000 : ℝ) ^ 10) ^ 19) ^ 3 ≤ ((2331 / 1000 : ℝ) ^ 19) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hrho10 19) 3
          _ ≤ (9650000 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h19 3
      have h1 : ((r + 1 : ℕ) : ℝ) * 3 * (10883 / 10000 : ℝ) ^ r ≤
          571 * 3 * (9650000 : ℝ) ^ 3 := by
        have ha : ((r + 1 : ℕ) : ℝ) ≤ 571 := by exact_mod_cast (by omega : r + 1 ≤ 571)
        have hb : (10883 / 10000 : ℝ) ^ r ≤ (9650000 : ℝ) ^ 3 :=
          le_trans (pow_le_pow_right₀ (by norm_num) hle) h570
        exact mul_le_mul (by linarith only [ha]) hb (by positivity) (by norm_num)
      have hnum : (571 : ℝ) * 3 * (9650000 : ℝ) ^ 3 < 3473229337418774934657366 := by norm_num
      have hkR : (3473229337418774934657366 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk3e24
      exact lt_irrefl _ (lt_of_le_of_lt (le_trans hkR (le_trans hk_strip h1)) hnum)
    apply cf_step_to_9e68 hk3e24 hΛ_pos
    have h2 := antitone_gap_bound3 (q := 10883 / 30000) (by norm_num) (by norm_num) (by omega : 1 ≤ 570) hr570
    have h570 : (10883 / 30000 : ℝ) ^ 570 ≤ 1 / (2 : ℝ) ^ 798 := by
      rw [show (570 : ℕ) = 10 * 57 by decide, pow_mul]
      calc ((10883 / 30000 : ℝ) ^ 10) ^ 57 ≤ (1 / (2 : ℝ) ^ 14) ^ 57 := pow_le_pow_left₀ (by positivity) hqg10 57
        _ = 1 / (2 : ℝ) ^ 798 := by rw [one_div_pow, ← pow_mul]
    have h2_600_pos : (0 : ℝ) < (2 : ℝ) ^ 600 := pow_pos (by norm_num) 600
    have hprod : (2 : ℝ) ^ 600 * (3 * ((570 + 1 : ℕ) : ℝ) * (10883 / 30000 : ℝ) ^ 570) ≤ 1 := by
      have hstep : (2 : ℝ) ^ 600 * (3 * ((570 + 1 : ℕ) : ℝ) * (10883 / 30000 : ℝ) ^ 570) ≤
          (2 : ℝ) ^ 600 * (3 * 571 * (1 / (2 : ℝ) ^ 798)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt h2_600_pos)
        have h571 : ((570 + 1 : ℕ) : ℝ) = 571 := by norm_num
        rw [h571]; exact mul_le_mul_of_nonneg_left h570 (by norm_num : (0 : ℝ) ≤ 3 * 571)
      have hnum : (2 : ℝ) ^ 600 * (3 * 571 * (1 / (2 : ℝ) ^ 798)) ≤ 1 := by
        have hpow : (2 : ℝ) ^ 798 = (2 : ℝ) ^ 600 * (2 : ℝ) ^ 198 := by rw [← pow_add]
        have hpos198 : (0 : ℝ) < (2 : ℝ) ^ 198 := pow_pos (by norm_num) 198
        rw [hpow, pow_cancel_div (ne_of_gt h2_600_pos), div_le_one hpos198]; norm_num
      exact le_trans hstep hnum
    exact le_trans (mul_le_mul_of_nonneg_left (le_trans hΛ_r h2) (le_of_lt h2_600_pos)) hprod
  -- Step 5 (`k₀ ≥ 9.475e68 ⇒ r ≥ 1760 ⇒ 2^900 * Λ ≤ 1 ⇒ k₀ ≥ 1.362e161` via `cf_step_to_1e161`!)
  have hk1e161 : 10 ^ 161 ≤ k₀ := by
    have hr1760 : 1760 ≤ r := by
      by_contra hlt
      have hle : r ≤ 1760 := by omega
      have h11 : (2331 / 1000 : ℝ) ^ 11 ≤ 11100 := by norm_num
      have h1760 : (10883 / 10000 : ℝ) ^ 1760 ≤ (11100 : ℝ) ^ 16 := by
        rw [show (1760 : ℕ) = 10 * (11 * 16) by decide, pow_mul, pow_mul]
        calc (((10883 / 10000 : ℝ) ^ 10) ^ 11) ^ 16 ≤ ((2331 / 1000 : ℝ) ^ 11) ^ 16 :=
              pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hrho10 11) 16
          _ ≤ (11100 : ℝ) ^ 16 := pow_le_pow_left₀ (by positivity) h11 16
      have h1 : ((r + 1 : ℕ) : ℝ) * 3 * (10883 / 10000 : ℝ) ^ r ≤
          1761 * 3 * (11100 : ℝ) ^ 16 := by
        have ha : ((r + 1 : ℕ) : ℝ) ≤ 1761 := by exact_mod_cast (by omega : r + 1 ≤ 1761)
        have hb : (10883 / 10000 : ℝ) ^ r ≤ (11100 : ℝ) ^ 16 :=
          le_trans (pow_le_pow_right₀ (by norm_num) hle) h1760
        exact mul_le_mul (by linarith only [ha]) hb (by positivity) (by norm_num)
      have hnum : (1761 : ℝ) * 3 * (11100 : ℝ) ^ 16 <
          947536599007220656057615169807932347037770692536181482182292692607829 := by norm_num
      have hkR : (947536599007220656057615169807932347037770692536181482182292692607829 : ℝ) ≤ (k₀ : ℝ) := by
        exact_mod_cast hk9e68
      exact lt_irrefl _ (lt_of_le_of_lt (le_trans hkR (le_trans hk_strip h1)) hnum)
    have hbig := cf_step_to_1e161 hk9e68 hΛ_pos (by
      have h2 := antitone_gap_bound3 (q := 10883 / 30000) (by norm_num) (by norm_num) (by omega : 1 ≤ 1760) hr1760
      have h1760 : (10883 / 30000 : ℝ) ^ 1760 ≤ 1 / (2 : ℝ) ^ 2464 := by
        rw [show (1760 : ℕ) = 10 * 176 by decide, pow_mul]
        calc ((10883 / 30000 : ℝ) ^ 10) ^ 176 ≤ (1 / (2 : ℝ) ^ 14) ^ 176 := pow_le_pow_left₀ (by positivity) hqg10 176
          _ = 1 / (2 : ℝ) ^ 2464 := by rw [one_div_pow, ← pow_mul]
      have h2_900_pos : (0 : ℝ) < (2 : ℝ) ^ 900 := pow_pos (by norm_num) 900
      have hprod : (2 : ℝ) ^ 900 * (3 * ((1760 + 1 : ℕ) : ℝ) * (10883 / 30000 : ℝ) ^ 1760) ≤ 1 := by
        have hstep : (2 : ℝ) ^ 900 * (3 * ((1760 + 1 : ℕ) : ℝ) * (10883 / 30000 : ℝ) ^ 1760) ≤
            (2 : ℝ) ^ 900 * (3 * 1761 * (1 / (2 : ℝ) ^ 2464)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt h2_900_pos)
          have h1761 : ((1760 + 1 : ℕ) : ℝ) = 1761 := by norm_num
          rw [h1761]; exact mul_le_mul_of_nonneg_left h1760 (by norm_num : (0 : ℝ) ≤ 3 * 1761)
        have hnum : (2 : ℝ) ^ 900 * (3 * 1761 * (1 / (2 : ℝ) ^ 2464)) ≤ 1 := by
          have hpow : (2 : ℝ) ^ 2464 = (2 : ℝ) ^ 900 * (2 : ℝ) ^ 1564 := by rw [← pow_add]
          have hpos1564 : (0 : ℝ) < (2 : ℝ) ^ 1564 := pow_pos (by norm_num) 1564
          rw [hpow, pow_cancel_div (ne_of_gt h2_900_pos), div_le_one hpos1564]
          have h13 : (3 * 1761 : ℝ) ≤ (2 : ℝ) ^ 13 := by norm_num
          exact le_trans h13 (pow_le_pow_right₀ (by norm_num) (by decide : 13 ≤ 1564))
        exact le_trans hstep hnum
      exact le_trans (mul_le_mul_of_nonneg_left (le_trans hΛ_r h2) (le_of_lt h2_900_pos)) hprod)
    have h10_161 : 10 ^ 161 ≤
        136225500829058220935063131027174559132939112079575557077771287367790221178919489937285157670580430888662159354254094499535497507523974028143083067954782392263087 :=
      Nat.le_of_ble_eq_true rfl
    exact le_trans h10_161 hbig
  -- Final contradiction combining `syracuse_cycle_strip_2164_period_le` + `hRhin1156` at `k₀ ≥ 10^161`!
  have hper := syracuse_cycle_strip_2164_period_le hn hodd hk₀ hcyc₀ hprim₀ hamp
  have hr1156 := hRhin1156 k₀ S (by omega) hS_pos
  rw [abs_of_pos hΛ_pos] at hr1156
  have hk_pos : (0 : ℝ) < (k₀ : ℝ) := by positivity
  have hnmin_ge1 : (1 : ℝ) ≤ (nmin : ℝ) := by
    rcases exists_syrCycleMin hk₀ (n₀ := n₀) with ⟨j, _, hj⟩
    have hodd_j := syracuseIter_odd hodd j
    have hpos_j : 1 ≤ syracuseIter j n₀ := by rcases hodd_j with ⟨m, hm⟩; omega
    dsimp only [nmin]; rw [← hj]; exact_mod_cast hpos_j
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by linarith
  -- From `10^(-12) * k₀^(-289/25) < k₀ / (3 * nmin)`: `nmin < (10^12 / 3) * k₀^(314/25)`
  have hnmin_lt : (nmin : ℝ) < ((10 : ℝ) ^ 12 / 3) * (k₀ : ℝ) ^ ((314 : ℝ) / 25) := by
    have hlt : (10 : ℝ) ^ (-12 : ℤ) * (k₀ : ℝ) ^ (-(289 / 25 : ℝ)) < (k₀ : ℝ) / (3 * (nmin : ℝ)) :=
      lt_of_le_of_lt hr1156 hgap
    rw [lt_div_iff₀ (by positivity)] at hlt
    have h10 : (10 : ℝ) ^ (-12 : ℤ) = ((10 : ℝ) ^ 12)⁻¹ := by norm_num
    rw [h10] at hlt
    have hpow_k : (k₀ : ℝ) ^ (-(289 / 25 : ℝ)) * (k₀ : ℝ) ^ ((314 : ℝ) / 25) = (k₀ : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hmul := mul_lt_mul_of_pos_right hlt
      (show (0 : ℝ) < ((10 : ℝ) ^ 12 / 3) * (k₀ : ℝ) ^ ((314 : ℝ) / 25) by positivity)
    have hleft :
        ((10 : ℝ) ^ 12)⁻¹ * (k₀ : ℝ) ^ (-(289 / 25 : ℝ)) * (3 * (nmin : ℝ)) *
          (((10 : ℝ) ^ 12 / 3) * (k₀ : ℝ) ^ ((314 : ℝ) / 25)) = (k₀ : ℝ) * (nmin : ℝ) := by
      have h10ne : (10 : ℝ) ^ 12 ≠ 0 := by positivity
      calc
        _ = (((10 : ℝ) ^ 12)⁻¹ * (10 : ℝ) ^ 12) *
              ((k₀ : ℝ) ^ (-(289 / 25 : ℝ)) * (k₀ : ℝ) ^ ((314 : ℝ) / 25)) * (nmin : ℝ) := by ring
        _ = 1 * (k₀ : ℝ) * (nmin : ℝ) := by rw [inv_mul_cancel₀ h10ne, hpow_k]
        _ = (k₀ : ℝ) * (nmin : ℝ) := by ring
    rw [hleft] at hmul
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hk_pos)
  have hper_rat : (k₀ : ℝ) ≤ 13000 * (nmin : ℝ) ^ ((241 : ℝ) / 3125) := by
    have hmono := Real.rpow_le_rpow_of_exponent_le hnmin_ge1 (le_of_lt log_2721_2500_div_log_3_lt)
    linarith [mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 13000)]
  -- Plug `hnmin_lt` into `hper_rat`: `k₀^(2451/78125) < 13000 * (10^12 / 3)^(241/3125)`!
  have hcomb : (k₀ : ℝ) ^ ((2451 : ℝ) / 78125) < 13000 * ((10 : ℝ) ^ 12 / 3) ^ ((241 : ℝ) / 3125) := by
    have h1 := Real.rpow_lt_rpow (le_of_lt hnmin_pos) hnmin_lt (by norm_num : (0 : ℝ) < 241 / 3125)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hk_pos)] at h1
    have h2 : (k₀ : ℝ) < 13000 * ((10 : ℝ) ^ 12 / 3) ^ ((241 : ℝ) / 3125) *
        (k₀ : ℝ) ^ ((314 : ℝ) / 25 * ((241 : ℝ) / 3125)) := by
      have := mul_lt_mul_of_pos_left h1 (by norm_num : (0 : ℝ) < 13000)
      linarith
    have hsplit : (k₀ : ℝ) = (k₀ : ℝ) ^ ((2451 : ℝ) / 78125) *
        (k₀ : ℝ) ^ ((314 : ℝ) / 25 * ((241 : ℝ) / 3125)) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    conv_lhs at h2 => rw [hsplit]
    exact lt_of_mul_lt_mul_right h2 (by positivity)
  -- Compare `10^(394611/78125)` (`5.05102`) vs `10^(78353/15625)` (`5.01459`)!
  have hlhs_ge : (10 : ℝ) ^ ((394611 : ℝ) / 78125) ≤ (k₀ : ℝ) ^ ((2451 : ℝ) / 78125) := by
    have hk_R : (10 : ℝ) ^ 161 ≤ (k₀ : ℝ) := by exact_mod_cast hk1e161
    have h1 := Real.rpow_le_rpow (by positivity) hk_R (by norm_num : (0 : ℝ) ≤ 2451 / 78125)
    rw [← Real.rpow_natCast (10 : ℝ) 161, ← Real.rpow_mul (by norm_num)] at h1
    have ha : ((161 : ℕ) : ℝ) * ((2451 : ℝ) / 78125) = 394611 / 78125 := by norm_num
    rwa [ha] at h1
  have hrhs_lt : 13000 * ((10 : ℝ) ^ 12 / 3) ^ ((241 : ℝ) / 3125) < (10 : ℝ) ^ ((78353 : ℝ) / 15625) := by
    have h13k : (13000 : ℝ) < (10 : ℝ) ^ ((103 : ℝ) / 25) := by
      have h25 : (13000 : ℝ) ^ 25 < (10 : ℝ) ^ 103 := by
        have hnat : 13000 ^ 25 + 1 ≤ 10 ^ 103 := Nat.le_of_ble_eq_true rfl
        have hlt : 13000 ^ 25 < 10 ^ 103 := by omega
        exact_mod_cast hlt
      have h1 := Real.rpow_lt_rpow (by positivity) h25 (by norm_num : (0 : ℝ) < 1 / 25)
      rw [← Real.rpow_natCast (13000 : ℝ) 25, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (10 : ℝ) 103, ← Real.rpow_mul (by norm_num)] at h1
      have ha : ((25 : ℕ) : ℝ) * (1 / 25 : ℝ) = 1 := by norm_num
      have hb : ((103 : ℕ) : ℝ) * (1 / 25 : ℝ) = 103 / 25 := by norm_num
      rwa [ha, hb, Real.rpow_one] at h1
    have h103 : ((10 : ℝ) ^ 12 / 3) < (10 : ℝ) ^ ((58 : ℝ) / 5) := by
      have h5 : ((10 : ℝ) ^ 12 / 3) ^ 5 < (10 : ℝ) ^ 58 := by norm_num
      have h1 := Real.rpow_lt_rpow (by positivity) h5 (by norm_num : (0 : ℝ) < 1 / 5)
      rw [← Real.rpow_natCast ((10 : ℝ) ^ 12 / 3) 5, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (10 : ℝ) 58, ← Real.rpow_mul (by norm_num)] at h1
      have ha : ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 := by norm_num
      have hb : ((58 : ℕ) : ℝ) * (1 / 5 : ℝ) = 58 / 5 := by norm_num
      rwa [ha, hb, Real.rpow_one] at h1
    have hpow := Real.rpow_lt_rpow (by positivity) h103 (by norm_num : (0 : ℝ) < 241 / 3125)
    rw [← Real.rpow_mul (by norm_num)] at hpow
    have hmul := mul_lt_mul'' h13k hpow (by positivity) (by positivity)
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 10)] at hmul
    have hexp : (103 : ℝ) / 25 + (58 : ℝ) / 5 * ((241 : ℝ) / 3125) = 78353 / 15625 := by norm_num
    rwa [hexp] at hmul
  have hcontra : (10 : ℝ) ^ ((78353 : ℝ) / 15625) < (10 : ℝ) ^ ((394611 : ℝ) / 78125) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  linarith

/-- **Plateau III Elimination (`C = 541 / 250 = 2.164`, Parameterized by `hSmoothLcm`)**:
given `∀ N ≥ 1, lcm(1..N) ≤ exp((1046/1000) * N)`, NO nontrivial positive odd Syracuse cycle
satisfies `250 * syrCycleMax n₀ k ≤ 541 * syrCycleMin n₀ k` (`n_max ≤ 2.164 * n_min`)! -/
theorem no_nontrivial_cycle_amplitude_le_2164_of_lcm
    (hSmoothLcm : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * N))
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hamp : 250 * syrCycleMax n₀ k ≤ 541 * syrCycleMin n₀ k) : False := by
  refine no_nontrivial_cycle_amplitude_le_2164_of_rhin1156 ?_ hn hodd hk hcyc hamp
  intro k' S' hk' hS'
  have h5 := smooth_rhin_linear_form_log2_log3_of_lcm hSmoothLcm k' S' hk' hS'
  have hnn : (0 : ℝ) ≤ (10 : ℝ) ^ (-12 : ℤ) * (k' : ℝ) ^ (-(289 / 25 : ℝ)) := by positivity
  linarith

end Rhin1156Elimination

/-!
## 5. Unconditional Smooth-27720 Rhin-11.56 & Plateau III Headlines
-/

section UnconditionalHeadlines

/-- **Unconditional Smooth-27720 Linear Form Lower Bound (`κ = 289 / 25 = 11.56`)**:
for ALL positive integers `k ≥ 1, S ≥ 1`,
`(5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (k : ℝ) ^ (-(289 / 25 : ℝ)) ≤ |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3|`. -/
theorem smooth_rhin_linear_form_log2_log3 (k S : ℕ) (hk : 1 ≤ k) (hS : 1 ≤ S) :
    (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (k : ℝ) ^ (-(289 / 25 : ℝ)) ≤
      |(S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3| :=
  smooth_rhin_linear_form_log2_log3_of_lcm smooth27720_lcm_le_exp k S hk hS

/-- **Unconditional Smooth-27720 Linear-Independence Measure for `{1, log 2, log 3}` (`κ = 289 / 25`)**:
for ALL integers `u0, u1, u2` with `u1 ≠ 0 ∨ u2 ≠ 0`,
`(10 : ℝ) ^ (-32 : ℤ) * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(289 / 25 : ℝ)) ≤ |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3|`. -/
theorem smooth_rhin_linear_independence_1_log2_log3 (u0 u1 u2 : ℤ) (h : u1 ≠ 0 ∨ u2 ≠ 0) :
    (10 : ℝ) ^ (-32 : ℤ) * ((max u1.natAbs u2.natAbs : ℕ) : ℝ) ^ (-(289 / 25 : ℝ)) ≤
      |(u0 : ℝ) + (u1 : ℝ) * Real.log 2 + (u2 : ℝ) * Real.log 3| :=
  smooth_rhin_linear_independence_1_log2_log3_of_lcm smooth27720_lcm_le_exp u0 u1 u2 h

/-- **Unconditional Smooth-27720 Polynomial Lower Bound on `2^S - 3^k` (`κ = 289 / 25`)**:
for ALL `k ≥ 1` and `3^k < 2^S`,
`(5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (3 : ℝ) ^ k * (k : ℝ) ^ (-(289 / 25 : ℝ)) < (2 : ℝ) ^ S - (3 : ℝ) ^ k`. -/
theorem smooth_two_pow_sub_three_pow_poly_lower (k S : ℕ) (hk : 1 ≤ k) (hpow : 3 ^ k < 2 ^ S) :
    (5 : ℝ) * (10 : ℝ) ^ (-12 : ℤ) * (3 : ℝ) ^ k * (k : ℝ) ^ (-(289 / 25 : ℝ)) <
      (2 : ℝ) ^ S - (3 : ℝ) ^ k :=
  smooth_two_pow_sub_three_pow_poly_lower_of_lcm smooth27720_lcm_le_exp k S hk hpow

/-- **Unconditional Sharp Universal Polynomial Cycle-Period Lower Bound (`25 / 314 ≈ 0.07962`)**:
EVERY nontrivial positive odd Syracuse cycle satisfies
`(1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((25 : ℝ) / 314) < (k : ℝ)`. -/
theorem syracuse_cycle_period_poly_lower_sharp
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((25 : ℝ) / 314) < (k : ℝ) :=
  syracuse_cycle_period_poly_lower_sharp_of_lcm smooth27720_lcm_le_exp hn hodd hk hcyc

/-- **Unconditional `5 / 63` Universal Polynomial Cycle-Period Lower Bound**:
EVERY nontrivial positive odd Syracuse cycle satisfies
`(1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((5 : ℝ) / 63) < (k : ℝ)`. -/
theorem syracuse_cycle_period_poly_lower_5_63
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((5 : ℝ) / 63) < (k : ℝ) :=
  syracuse_cycle_period_poly_lower_5_63_of_lcm smooth27720_lcm_le_exp hn hodd hk hcyc

/-- **Unconditional Plateau III Cycle Elimination (`C = 541 / 250 = 2.164 < 3^{19} / 2^{29}`)**:
NO nontrivial positive odd Syracuse cycle (of arbitrary odd length `k` and arbitrary wave count `m`)
satisfies `250 * syrCycleMax n₀ k ≤ 541 * syrCycleMin n₀ k` (`n_max ≤ 2.164 * n_min`)! -/
theorem no_nontrivial_cycle_amplitude_le_2164
    {n₀ k : ℕ} (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hamp : 250 * syrCycleMax n₀ k ≤ 541 * syrCycleMin n₀ k) : False :=
  no_nontrivial_cycle_amplitude_le_2164_of_lcm smooth27720_lcm_le_exp hn hodd hk hcyc hamp

end UnconditionalHeadlines

end
